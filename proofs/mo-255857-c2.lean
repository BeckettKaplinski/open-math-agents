import OMAStatements.S_mo_255857_c2

open OMA.S_mo_255857_c2
open Finset
open scoped ContDiff

noncomputable section
namespace WeylInverse

variable {d : ℕ}

/- 按第一块的大小重排有序分拆的有限和。 -/
def prepend (n : ℕ) (p : Σ i : Fin (n+1), Composition (n - i.val)) :
    Composition (n+1) where
  blocks := (p.1.val + 1) :: p.2.blocks
  blocks_pos := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.succ_pos _
    · exact p.2.blocks_pos h
  blocks_sum := by
    rw [List.sum_cons, Composition.blocks_sum]
    have := p.1.isLt
    omega

theorem prepend_bijective (n : ℕ) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨i, p⟩ ⟨j, q⟩ he
    have hb := congrArg Composition.blocks he
    change (i.val + 1) :: p.blocks = (j.val + 1) :: q.blocks at hb
    obtain ⟨hij, hpq⟩ := List.cons.inj hb
    have : i = j := Fin.ext (Nat.succ.inj hij)
    subst j
    have : p = q := Composition.ext hpq
    subst q
    rfl
  · rintro ⟨_ | ⟨k, l⟩, hp, hs⟩
    · simp at hs
    · have hk : 0 < k := hp List.mem_cons_self
      rw [List.sum_cons] at hs
      let i : Fin (n+1) := ⟨k-1, by omega⟩
      let p : Composition (n - i.val) :=
        ⟨l, fun h => hp (List.mem_cons_of_mem _ h), by dsimp [i]; omega⟩
      refine ⟨⟨i,p⟩, Composition.ext ?_⟩
      change (k - 1 + 1) :: l = k :: l
      rw [Nat.sub_add_cancel hk]

theorem coeff_zero (a u : Sm (Phase d)) : coeff a u 0 = u := by
  let e := Composition.ones 0
  unfold coeff
  rw [Finset.sum_eq_single e]
  · simp [show e.blocks = [] from e.blocks_eq_nil.mpr rfl]
  · intro b _ h
    exact (h (Composition.ext ((b.blocks_eq_nil.mpr rfl).trans
      (e.blocks_eq_nil.mpr rfl).symm))).elim
  · simp

theorem coeff_succ (a u : Sm (Phase d)) (n : ℕ) :
    coeff a u (n+1) = ∑ i ∈ range (n+1), factor a u (i+1) (coeff a u (n-i)) := by
  let e := Equiv.ofBijective (prepend n) (prepend_bijective n)
  unfold coeff
  rw [← e.sum_comp, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (((i.val + 1) :: p.blocks).map (factor a u)).prod u = _
  rw [List.map_cons, List.prod_cons]
  rfl

theorem moyal_zero (a b : Sm (Phase d)) : moyal a 0 b = times a b := by
  simp only [moyal, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
  rfl

theorem cancel (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0) (n : ℕ) :
    (∑ k ∈ range (n + 1), moyal a k (coeff a (recip a ha) (n-k))) =
      if n = 0 then constS 1 else 0 := by
  cases n with
  | zero =>
    rw [sum_range_one, coeff_zero, moyal_zero, if_pos rfl]
    apply Subtype.ext
    funext z
    exact mul_inv_cancel₀ (ha z)
  | succ n =>
    rw [sum_range_succ', if_neg (Nat.succ_ne_zero _), Nat.sub_zero, moyal_zero,
      coeff_succ, map_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [Nat.succ_sub_succ_eq_sub]
    let b := moyal a (i+1) (coeff a (recip a ha) (n-i))
    apply Subtype.ext
    funext z
    change b.val z + a.val z * (-((a.val z)⁻¹ * b.val z)) = 0
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (ha z), one_mul, add_neg_cancel]

section SymbolBounds
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem diff (f : Sm E) : Differentiable ℝ f.val :=
  (show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp)

theorem D_times (v : E) (f g : Sm E) :
    D v (times f g) = times f (D v g) + times g (D v f) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (f.val * g.val) z v = _
  rw [fderiv_mul (diff f z) (diff g z)]
  rfl

theorem D_recip (v : E) (a : Sm E) (ha : ∀ z, a.val z ≠ 0) :
    D v (recip a ha) = -(times (recip a ha) (times (recip a ha) (D v a))) := by
  have h : times a (recip a ha) = constS 1 := by
    apply Subtype.ext
    funext z
    exact mul_inv_cancel₀ (ha z)
  have hd := congrArg (D v) h
  rw [D_times] at hd
  apply Subtype.ext
  funext z
  have hz := congrArg (fun b : Sm E => b.val z) hd
  change a.val z * (D v (recip a ha)).val z + (a.val z)⁻¹ * (D v a).val z =
    fderiv ℝ (fun _ : E => (1 : ℂ)) z v at hz
  simp [fderiv_fun_const] at hz
  change (D v (recip a ha)).val z = -((a.val z)⁻¹ * ((a.val z)⁻¹ * (D v a).val z))
  rw [← mul_neg, ← eq_neg_of_add_eq_zero_left hz, inv_mul_cancel_left₀ (ha z)]

theorem jet_pull (L : E →L[ℝ] F) (vs : List E) (f : Sm F) :
    jet vs (pull L f) = pull L (jet (vs.map L) f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    have h : D v (pull L f) = pull L (D (L v) f) := by
      apply Subtype.ext
      funext z
      change fderiv ℝ (f.val ∘ L) z v = _
      rw [fderiv_comp z (diff f (L z)) (L.differentiable z), L.fderiv]
      rfl
    change jet vs (D v (pull L f)) = pull L (jet (vs.map L) (D (L v) f))
    rw [h, ih]

def Bdd (f : Sm E) : Prop := ∃ C : ℝ, ∀ z, ‖f.val z‖ ≤ C

theorem Bdd.add {f g : Sm E} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨C+B, fun z => (norm_add_le (f.val z) (g.val z)).trans (add_le_add (hC z) (hB z))⟩

theorem Bdd.mul {f g : Sm E} (hf : Bdd f) (hg : Bdd g) : Bdd (times f g) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨C*B, fun z => ?_⟩
  change ‖f.val z * g.val z‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hC z) (hB z) (norm_nonneg _) ((norm_nonneg _).trans (hC z))

theorem Bdd.smul (c : ℂ) {f : Sm E} (hf : Bdd f) : Bdd (c • f) :=
  Bdd.mul (f := constS c) ⟨‖c‖, fun _ => le_rfl⟩ hf

def UpTo (n : ℕ) (f : Sm E) := ∀ vs : List E, vs.length ≤ n → Bdd (jet vs f)

theorem UpTo.down {f : Sm E} {n : ℕ} (hf : UpTo (n+1) f) : UpTo n f :=
  fun vs hv => hf vs (by omega)

theorem UpTo.der {f : Sm E} {n : ℕ} (hf : UpTo (n+1) f) (v : E) : UpTo n (D v f) :=
  fun vs hv => hf (v :: vs) (by simpa)

theorem UpTo.mul {n : ℕ} {f g : Sm E} (hf : UpTo n f) (hg : UpTo n g) :
    UpTo n (times f g) := by
  induction n generalizing f g with
  | zero =>
    rintro (_ | ⟨v,vs⟩) hv
    · exact Bdd.mul (hf [] le_rfl) (hg [] le_rfl)
    · simp at hv
  | succ n ih =>
    rintro (_ | ⟨v,vs⟩) hv
    · exact Bdd.mul (hf [] (Nat.zero_le _)) (hg [] (Nat.zero_le _))
    · have h : vs.length ≤ n := by simpa using hv
      change Bdd (jet vs (D v (times f g)))
      rw [D_times, map_add]
      exact (ih hf.down (hg.der v) vs h).add (ih hg.down (hf.der v) vs h)

theorem upTo {f : Sm E} (hf : S0 f) (n : ℕ) : UpTo n f := fun vs _ => hf vs

theorem sym_recip {a : Sm E} (ha : ∀ z, a.val z ≠ 0) (hs : S0 a)
    (he : ∃ δ : ℝ, 0 < δ ∧ ∀ z, δ ≤ ‖a.val z‖) : S0 (recip a ha) := by
  obtain ⟨δ,hδ,hlo⟩ := he
  have hb : Bdd (recip a ha) := by
    refine ⟨δ⁻¹, fun z => ?_⟩
    change ‖(a.val z)⁻¹‖ ≤ _
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hδ (hlo z)
  have hu : ∀ n, UpTo n (recip a ha) := by
    intro n
    induction n with
    | zero =>
      rintro (_ | ⟨v,vs⟩) hv
      · exact hb
      · simp at hv
    | succ n ih =>
      rintro (_ | ⟨v,vs⟩) hv
      · exact hb
      · change Bdd (jet vs (D v (recip a ha)))
        rw [D_recip, map_neg, ← neg_one_smul ℂ]
        exact Bdd.smul _ ((ih.mul (ih.mul ((upTo hs (n+1)).der v))) vs (by simpa using hv))
  exact fun vs => hu vs.length vs le_rfl

theorem sym_zero : S0 (0 : Sm E) := by
  intro vs
  rw [map_zero]
  exact ⟨0, fun _ => (norm_zero : ‖(0:ℂ)‖ = 0).le⟩

theorem sym_add {f g : Sm E} (hf : S0 f) (hg : S0 g) : S0 (f + g) := by
  intro vs
  rw [map_add]
  exact Bdd.add (hf vs) (hg vs)

theorem sym_smul (c : ℂ) {f : Sm E} (hf : S0 f) : S0 (c • f) := by
  intro vs
  rw [map_smul]
  exact Bdd.smul c (hf vs)

theorem sym_neg {f : Sm E} (hf : S0 f) : S0 (-f) := by
  rw [← neg_one_smul ℂ]
  exact sym_smul _ hf

theorem sym_sum {ι : Type} (s : Finset ι) (f : ι → Sm E) (hf : ∀ i, S0 (f i)) :
    S0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact sym_zero
  | @insert i s hi ih => rw [sum_insert hi]; exact sym_add (hf i) ih

theorem sym_times {f g : Sm E} (hf : S0 f) (hg : S0 g) : S0 (times f g) :=
  fun vs => ((upTo hf vs.length).mul (upTo hg vs.length)) vs le_rfl

theorem sym_D (v : E) {f : Sm E} (hf : S0 f) : S0 (D v f) :=
  fun vs => hf (v :: vs)

theorem sym_pull (L : E →L[ℝ] F) {f : Sm F} (hf : S0 f) : S0 (pull L f) := by
  intro vs
  rw [jet_pull]
  obtain ⟨C,hC⟩ := hf (vs.map L)
  exact ⟨C, fun z => hC (L z)⟩

end SymbolBounds

theorem sym_tensor {a b : Sm (Phase d)} (ha : S0 a) (hb : S0 b) : S0 (tensor a b) := by
  unfold tensor
  rw [LinearMap.comp_apply]
  apply sym_times
  · exact sym_pull _ ha
  · exact sym_pull _ hb

theorem sym_gen {f : Sm (DoublePhase d)} (hf : S0 f) : S0 (generator d f) := by
  unfold generator
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  apply sym_smul
  apply sym_sum
  intro j
  rw [LinearMap.sub_apply, sub_eq_add_neg, LinearMap.comp_apply, LinearMap.comp_apply]
  exact sym_add (sym_D _ (sym_D _ hf)) (sym_neg (sym_D _ (sym_D _ hf)))

theorem sym_pow {f : Sm (DoublePhase d)} (hf : S0 f) (k : ℕ) :
    S0 ((generator d ^ k) f) := by
  induction k with
  | zero => rw [pow_zero]; exact hf
  | succ k ih => rw [pow_succ']; exact sym_gen ih

theorem sym_moyal {a b : Sm (Phase d)} (ha : S0 a) (hb : S0 b) (k : ℕ) :
    S0 (moyal a k b) := by
  unfold moyal
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact sym_smul _ (sym_pull _ (sym_pow (sym_tensor ha hb) k))

theorem sym_coeff {a u : Sm (Phase d)} (ha : S0 a) (hu : S0 u) (n : ℕ) :
    S0 (coeff a u n) := by
  have h : ∀ l : List ℕ, S0 ((l.map (factor a u)).prod u) := by
    intro l
    induction l with
    | nil => exact hu
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons]
      exact sym_neg (sym_times hu (sym_moyal ha ih k))
  exact sym_sum _ _ fun p => h p.blocks

/- 固定一个相空间导数和一点后，在复数值函数上使用 Taylor 估计。
   常数由双相空间上的一致界给出，与点的选择无关。 -/
def obs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vs : List E) (z : E) : Sm E →ₗ[ℂ] ℂ where
  toFun f := (jet vs f).val z
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

def traceAt (U : Evolution d) (vs : List (Phase d)) (z : Phase d)
    (f : Sm (DoublePhase d)) (t : ℝ) : ℂ :=
  obs vs z (pull (diagonal d) (U t f))

theorem traceAt_eq (U : Evolution d) (vs : List (Phase d)) (z : Phase d)
    (f : Sm (DoublePhase d)) (t : ℝ) :
    traceAt U vs z f t = (jet (vs.map (diagonal d)) (U t f)).val (diagonal d z) := by
  change (jet vs (pull (diagonal d) (U t f))).val z = _
  rw [jet_pull]
  rfl

variable {U : Evolution d}

theorem trace_deriv (hU : WeylEvolution U) (vs : List (Phase d)) (z : Phase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) (t : ℝ) :
    HasDerivAt (traceAt U vs z f) (traceAt U vs z (generator d f) t) t := by
  have he : traceAt U vs z f = fun s =>
      (jet (vs.map (diagonal d)) (U s f)).val (diagonal d z) :=
    funext (traceAt_eq U vs z f)
  rw [he, traceAt_eq]
  exact hU.2.2.1 _ hf _ _ _

theorem trace_iter (hU : WeylEvolution U) (vs : List (Phase d)) (z : Phase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) (k : ℕ) :
    iteratedDeriv k (traceAt U vs z f) = traceAt U vs z ((generator d ^ k) f) := by
  induction k with
  | zero => rw [iteratedDeriv_zero, pow_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, pow_succ']
    funext t
    exact (trace_deriv hU vs z (sym_pow hf k) t).deriv

theorem trace_smooth (hU : WeylEvolution U) (vs : List (Phase d)) (z : Phase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) (k : ℕ) :
    ContDiff ℝ k (traceAt U vs z f) := by
  have hd (m : ℕ) : Differentiable ℝ (iteratedDeriv m (traceAt U vs z f)) := by
    rw [trace_iter hU vs z hf]
    exact fun t => (trace_deriv hU vs z (sym_pow hf m) t).differentiableAt
  exact contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m _ => (hd m).continuous, fun m _ => hd m⟩

theorem trace_within (hU : WeylEvolution U) (vs : List (Phase d)) (z : Phase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    iteratedDerivWithin k (traceAt U vs z f) (Set.Icc 0 1) t =
      traceAt U vs z ((generator d ^ k) f) t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (trace_smooth hU vs z hf k).contDiffAt ht, trace_iter hU vs z hf]

def expansion (a b : Sm (Phase d)) (n : ℕ) (h : ℝ) : Sm (Phase d) :=
  ∑ k ∈ range (n+1), (h:ℂ)^k • moyal a k b

theorem trace_poly (hU : WeylEvolution U) {a b : Sm (Phase d)}
    (ha : S0 a) (hb : S0 b) (vs : List (Phase d)) (z : Phase d) (n : ℕ) (h : ℝ) :
    taylorWithinEval (traceAt U vs z (tensor a b)) n (Set.Icc 0 1) 0 h =
      obs vs z (expansion a b n h) := by
  rw [taylor_within_apply, expansion, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [trace_within hU vs z (sym_tensor ha hb) k (Set.left_mem_Icc.mpr zero_le_one)]
  unfold traceAt moyal
  rw [hU.1 _ (sym_pow (sym_tensor ha hb) k), LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_smul, map_smul, sub_zero]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow, smul_eq_mul]
  ring

theorem sharp_error (hU : WeylEvolution U) {a b : Sm (Phase d)}
    (ha : S0 a) (hb : S0 b) (vs : List (Phase d)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ z : Phase d,
      ‖obs vs z (sharp U h a b - expansion a b n h)‖ ≤ C * h ^ (n+1) := by
  have hf := sym_tensor ha hb
  obtain ⟨B,hB⟩ := hU.2.2.2 _ (sym_pow hf (n+1)) (vs.map (diagonal d))
  have hB0 := (norm_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr zero_le_one) 0)
  refine ⟨B / n.factorial, by positivity, ?_⟩
  intro h hh z
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedDerivWithin (n+1) (traceAt U vs z (tensor a b)) (Set.Icc 0 1) t‖ ≤ B := by
    intro t ht
    rw [trace_within hU vs z hf (n+1) ht, traceAt_eq]
    exact hB t ht _
  have hc := (trace_smooth hU vs z hf (n+1)).contDiffOn (s := Set.Icc 0 1)
  rw [Nat.cast_add, Nat.cast_one] at hc
  have hr := taylor_mean_remainder_bound (n := n) zero_le_one hc hh hd
  rw [trace_poly hU ha hb, sub_zero, mul_div_right_comm] at hr
  rw [map_sub]
  exact hr

theorem flow_sum (hU : WeylEvolution U) (t : ℝ) (s : Finset ℕ) (c : ℕ → ℂ)
    (f : ℕ → Sm (DoublePhase d)) (hf : ∀ i, S0 (f i)) :
    U t (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • U t (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    have he := hU.2.1 t 1 0 0 sym_zero sym_zero
    rw [one_smul, zero_add, one_smul] at he
    exact add_left_cancel ((add_zero (U t 0)).trans he).symm
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, hU.2.1 _ _ _ _ (hf i)
      (sym_sum s _ fun j => sym_smul (c j) (hf j)), ih]

theorem sharp_sum (hU : WeylEvolution U) {a u : Sm (Phase d)}
    (ha : S0 a) (hu : S0 u) (N : ℕ) (h : ℝ) :
    sharp U h a (truncation a u N h) =
      ∑ i ∈ range (N+1), (h:ℂ)^i • sharp U h a (coeff a u i) := by
  unfold sharp truncation
  rw [map_sum]
  simp_rw [map_smul]
  rw [flow_sum hU h _ _ _ (fun i => sym_tensor ha (sym_coeff ha hu i)), map_sum]
  simp_rw [map_smul]

/- Taylor 多项式求和后按总次数整理。 -/
theorem collect (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0) (N : ℕ) (h : ℝ) :
    (∑ i ∈ range (N+1), (h:ℂ)^i • expansion a (coeff a (recip a ha) i) (N-i) h) =
      constS 1 := by
  let b := coeff a (recip a ha)
  let F := fun (i k : ℕ) => (h:ℂ)^i • ((h:ℂ)^k • moyal a k (b i))
  have hdiag (m : ℕ) : ∑ i ∈ range (m+1), F i (m-i) =
      (h:ℂ)^m • (if m = 0 then constS 1 else (0 : Sm (Phase d))) := by
    rw [← cancel a ha m, Finset.smul_sum]
    rw [← sum_range_reflect (fun i => F i (m-i)) (m+1)]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    change F (m-i) (m-(m-i)) = _
    rw [show m - (m-i) = i by omega]
    unfold F
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]
  calc
    _ = ∑ i ∈ range (N+1), ∑ k ∈ range (N+1-i), F i k := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [expansion, Finset.smul_sum, show N+1-i = N-i+1 by omega]
    _ = ∑ m ∈ range (N+1), ∑ i ∈ range (m+1), F i (m-i) :=
      (sum_range_diag_flip (N+1) F).symm
    _ = constS 1 := by
      simp_rw [hdiag]
      simp [smul_ite]

theorem remainder (hU : WeylEvolution U) (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0)
    (hs : S0 a) (hu : S0 (recip a ha)) (N : ℕ) (vs : List (Phase d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ z : Phase d,
      ‖obs vs z (sharp U h a (truncation a (recip a ha) N h) - constS 1)‖ ≤
        C * h ^ (N+1) := by
  choose C hC hbound using
    fun i : ℕ => sharp_error hU hs (sym_coeff hs hu i) vs (N-i)
  refine ⟨∑ i ∈ range (N+1), C i, sum_nonneg (fun i _ => hC i), ?_⟩
  intro h hh z
  rw [sharp_sum hU hs hu, ← collect a ha N h, ← sum_sub_distrib, map_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [map_sub, map_smul, map_smul, ← smul_sub, ← map_sub, norm_smul, norm_pow,
    Complex.norm_real,
    Real.norm_of_nonneg hh.1]
  apply (mul_le_mul_of_nonneg_left (hbound i h hh z) (pow_nonneg hh.1 i)).trans
  rw [mul_left_comm, ← pow_add, show i + (N-i+1) = N+1 by omega]

end WeylInverse

open WeylInverse

theorem OMA.solution : type_of% @OMA.S_mo_255857_c2.main := by
  intro d _ a ha
  refine ⟨WeylInverse.cancel a ha, ?_⟩
  intro hs he
  have hu := sym_recip ha hs he
  exact ⟨sym_coeff hs hu, fun _ hU => remainder hU a ha hs hu⟩

end
