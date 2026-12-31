import OMAStatements.S_mo_244620_c2

open TensorProduct OMA.S_mo_244620_c2

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem pure_zero {W : Type} [AddCommGroup W] [Module K W] (x : V) (y : W) :
    x ⊗ₜ[K] y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
    exact Or.inr (by
      simpa [hf] using congrArg (fun t => TensorProduct.lid K W (TensorProduct.map f LinearMap.id t)) h)
  · rintro (rfl | rfl) <;> simp

private theorem twist_apply (A B : Module.End K V) (x y : V) :
    twist A B (x ⊗ₜ[K] y) = A y ⊗ₜ[K] B x := by
  simp [twist, T, Module.End.mul_apply]

private theorem yb (A B : Module.End K V) :
    YangBaxter (twist A B) ↔ A * B = B * A ∨ A ^ 2 = 0 ∨ B ^ 2 = 0 := by
  have hleft (x y z : V) :
      ((twist A B).rTensor V *
        ((TensorProduct.assoc K V V V).symm.toLinearMap ∘ₗ
          (twist A B).lTensor V ∘ₗ (TensorProduct.assoc K V V V).toLinearMap) *
        (twist A B).rTensor V) ((x ⊗ₜ[K] y) ⊗ₜ[K] z) =
      ((A ^ 2) z ⊗ₜ[K] (B * A) y) ⊗ₜ[K] (B ^ 2) x := by
    simp [Module.End.mul_apply, twist_apply, pow_two]
  have hright (x y z : V) :
      (((TensorProduct.assoc K V V V).symm.toLinearMap ∘ₗ
          (twist A B).lTensor V ∘ₗ (TensorProduct.assoc K V V V).toLinearMap) *
        (twist A B).rTensor V *
        ((TensorProduct.assoc K V V V).symm.toLinearMap ∘ₗ
          (twist A B).lTensor V ∘ₗ (TensorProduct.assoc K V V V).toLinearMap))
        ((x ⊗ₜ[K] y) ⊗ₜ[K] z) =
      ((A ^ 2) z ⊗ₜ[K] (A * B) y) ⊗ₜ[K] (B ^ 2) x := by
    simp [Module.End.mul_apply, twist_apply, pow_two]
  unfold YangBaxter
  dsimp only
  constructor
  · intro h
    by_cases ha : A ^ 2 = 0
    · exact Or.inr (Or.inl ha)
    by_cases hb : B ^ 2 = 0
    · exact Or.inr (Or.inr hb)
    obtain ⟨z, hz⟩ : ∃ z, (A ^ 2) z ≠ 0 := by
      by_contra! hh
      exact ha (LinearMap.ext hh)
    obtain ⟨x, hx⟩ : ∃ x, (B ^ 2) x ≠ 0 := by
      by_contra! hh
      exact hb (LinearMap.ext hh)
    left
    ext y
    have hy := DFunLike.congr_fun h ((x ⊗ₜ[K] y) ⊗ₜ[K] z)
    rw [hleft, hright] at hy
    have ht : ((A ^ 2) z ⊗ₜ[K] ((A * B) y - (B * A) y)) ⊗ₜ[K] (B ^ 2) x = 0 := by
      rw [tmul_sub, sub_tmul, ← hy, sub_self]
    simpa [pure_zero, hx, hz, sub_eq_zero] using ht
  · intro h
    apply TensorProduct.ext'
    intro w z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [hleft, hright]
      rcases h with h | h | h
      · rw [h]
      · simp [h]
      · simp [h]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

private theorem even_apply (A B : Module.End K V) (h : A * B = B * A) (j : ℕ) (x y : V) :
    (twist A B ^ (2*j)) (x ⊗ₜ[K] y) =
      ((A*B)^j) x ⊗ₜ[K] ((A*B)^j) y := by
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, pow_two, Module.End.mul_apply, Module.End.mul_apply,
      twist_apply, twist_apply, ih, pow_succ]
    change ((A*B)^j) ((A*B) x) ⊗ₜ[K] ((A*B)^j) ((B*A) y) = _
    rw [← h]
    rfl

private theorem step (L : Module.End K (V ⊗[K] V)) (n : ℕ)
    (h : L ^ (n+1) = T * L^n) : PartiallyPermutative L := by
  refine ⟨n, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, pow_succ, ih, mul_assoc, ← pow_succ, h, ← mul_assoc, ← pow_succ]

private theorem scalar_maps (P F G : Module.End K V)
    (h : ∀ x y, F x ⊗ₜ[K] G y = P x ⊗ₜ[K] P y) (hp : P ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ F = c • P ∧ c • G = P := by
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra! hh
    exact hp (LinearMap.ext hh)
  obtain ⟨f, hf⟩ : ∃ f : V →ₗ[K] K, f (P x) = 1 := by
    exact Module.Projective.exists_dual_eq_one K hx
  let c := f (F x)
  have hg (y : V) : c • G y = P y := by
    simpa [c, hf] using congrArg (fun t => TensorProduct.lid K V (TensorProduct.map f LinearMap.id t)) (h x y)
  have hc : c ≠ 0 := by
    intro he
    exact hx (by simpa [he] using (hg x).symm)
  refine ⟨c, hc, LinearMap.ext fun y => ?_, LinearMap.ext hg⟩
  have he := congrArg (fun t => TensorProduct.rid K V (TensorProduct.map LinearMap.id f t)) (h y x)
  have hk : c * f (G x) = 1 := by
    simpa [hf] using congrArg f (hg x)
  have he' : f (G x) • F y = P y := by simpa [hf] using he
  simpa [smul_smul, hk] using congrArg (fun v => c • v) he'

private theorem pp (A B : Module.End K V) (h : A * B = B * A) :
    PartiallyPermutative (twist A B) ↔
      ∃ (j : ℕ) (c : K), c ≠ 0 ∧ (A * B) ^ j * A = c • (A * B) ^ j ∧
        c • ((A * B) ^ j * B) = (A * B) ^ j := by
  have ht (j : ℕ) :
      twist A B ^ (2*j+1) = T * twist A B ^ (2*j) ↔
        ∀ x y : V, ((A*B)^j * A) x ⊗ₜ[K] ((A*B)^j * B) y =
          ((A*B)^j) x ⊗ₜ[K] ((A*B)^j) y := by
    have hl (x y : V) :
        (twist A B ^ (2*j+1)) (y ⊗ₜ[K] x) =
          ((A*B)^j * A) x ⊗ₜ[K] ((A*B)^j * B) y := by
      rw [pow_succ, Module.End.mul_apply, twist_apply, even_apply A B h]
      rfl
    have hr (x y : V) :
        ((T : Module.End K (V ⊗[K] V)) * twist A B ^ (2*j)) (y ⊗ₜ[K] x) =
          ((A*B)^j) x ⊗ₜ[K] ((A*B)^j) y := by
      simp [Module.End.mul_apply, even_apply A B h, T]
    constructor
    · intro he x y
      rw [← hl, ← hr, he]
    · intro he
      apply TensorProduct.ext'
      intro y x
      rw [hl, hr, he]
  constructor
  · rintro ⟨n, hn⟩
    have he : twist A B ^ (2*n+1) = T * twist A B ^ (2*n) := by
      rw [two_mul, Nat.add_assoc, hn (n+1), hn n, pow_succ', mul_assoc]
    by_cases hp : (A*B)^n = 0
    · exact ⟨n, 1, one_ne_zero, by simp [hp], by simp [hp]⟩
    · exact ⟨n, scalar_maps _ _ _ ((ht n).mp he) hp⟩
  · rintro ⟨j,c,hc,ha,hb⟩
    apply step _ (2*j)
    apply (ht j).mpr
    intro x y
    have hby := DFunLike.congr_fun hb y
    rw [ha, LinearMap.smul_apply, smul_tmul]
    exact congrArg (fun v => ((A*B)^j) x ⊗ₜ[K] v) hby

end

theorem OMA.solution : type_of% @OMA.S_mo_244620_c2.main := by
  refine ⟨fun K V _ _ _ A B => ⟨yb A B, pp A B⟩, ?_⟩
  intro K _ c hc
  let sc (d : K) : K →ₗ[K] K := d • LinearMap.id
  let p : K × K × K →ₗ[K] K := LinearMap.fst K K (K × K)
  let q : K × K × K →ₗ[K] K := LinearMap.fst K K K ∘ₗ LinearMap.snd K K (K × K)
  let M (d : K) : Module.End K (K × K × K) :=
    (sc d ∘ₗ p).prod ((0 : K × K × K →ₗ[K] K).prod q)
  let A := M c
  let B := M c⁻¹
  have ha (x y z : K) : A (x,y,z) = (c*x,0,y) := rfl
  have hb (x y z : K) : B (x,y,z) = (c⁻¹*x,0,y) := rfl
  have hab (x y z : K) : (A*B) (x,y,z) = (x,0,0) := by
    simp [Module.End.mul_apply, ha, hb, ← mul_assoc, hc]
  have hba (x y z : K) : (B*A) (x,y,z) = (x,0,0) := by
    simp [Module.End.mul_apply, ha, hb, ← mul_assoc, hc]
  have hcomm : A*B = B*A := by
    apply LinearMap.ext
    rintro ⟨x,y,z⟩
    rw [hab,hba]
  refine ⟨A,B,ha,hb,(yb A B).mpr (Or.inl hcomm),(pp A B hcomm).mpr ?_,?_,?_,?_⟩
  · refine ⟨1,c,hc,?_ ,?_⟩
    · apply LinearMap.ext
      rintro ⟨x,y,z⟩
      simp [pow_one, Module.End.mul_apply, ha, hab]
    · apply LinearMap.ext
      rintro ⟨x,y,z⟩
      simp [pow_one, Module.End.mul_apply, hb, hab, ← mul_assoc, hc]
  · let e : K × K × K := (1,0,0)
    have he : e ≠ 0 := by simp [e, Prod.mk_eq_zero]
    have hf : twist A B (e ⊗ₜ[K] e) = e ⊗ₜ[K] e := by
      rw [twist_apply]
      have hae : A e = c • e := by simp [e,ha]
      have hbe : B e = c⁻¹ • e := by simp [e,hb]
      rw [hae,hbe]
      rw [smul_tmul_smul, mul_inv_cancel₀ hc, one_smul]
    have hp (n : ℕ) : (twist A B ^ n) (e ⊗ₜ[K] e) = e ⊗ₜ[K] e := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Module.End.mul_apply, hf, ih]
    intro n hn
    simpa [hn, pure_zero, he] using (hp n).symm
  · intro hi
    let e : K × K × K := (1,0,0)
    let f : K × K × K := (0,0,1)
    have he : e ≠ 0 := by simp [e, Prod.mk_eq_zero]
    have hf : f ≠ 0 := by simp [f, Prod.mk_eq_zero]
    have hz : twist A B (f ⊗ₜ[K] e) = twist A B 0 := by
      have hbf : B f = 0 := by simp [f,hb]
      simp [twist_apply,hbf]
    simpa [pure_zero, he, hf] using hi hz
  · intro he
    let e : K × K × K := (1,0,0)
    let f : K × K × K := (0,1,0)
    have hl := DFunLike.congr_fun he (f ⊗ₜ[K] e)
    change (twist A B ^ (2*1)) (f ⊗ₜ[K] e) = _ at hl
    rw [even_apply A B hcomm 1 f e] at hl
    simp [e,f,pow_one,hab,Module.End.mul_apply,twist_apply,T,ha,hb,
      pure_zero,Prod.mk_eq_zero,hc] at hl
    have hz : ((0,0,1) : K × K × K) ⊗ₜ[K] ((c,0,0) : K × K × K) = 0 := by
      change (0 : K × K × K) ⊗ₜ[K] _ = _ at hl
      simpa only [zero_tmul] using hl.symm
    rcases (pure_zero _ _).mp hz with h | h
    · exact one_ne_zero (congrArg (fun t : K × K × K => t.2.2) h)
    · exact hc (congrArg Prod.fst h)
