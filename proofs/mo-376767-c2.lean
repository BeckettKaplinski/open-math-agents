import OMAStatements.S_mo_376767_c2

open OMA.S_mo_376767_c2

section

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul G A]

private theorem sh_mul {X : Type} [MulAction G X] (g h : G) (f : X → A) :
    shift g (shift h f) = shift (g * h) f := by
  funext x
  simp [shift, mul_smul]

variable (N : Subgroup G) [N.Normal]

private theorem sh_eq {X : Type} [MulAction G X] (f : X → A)
    (hf : ∀ n ∈ N, shift n f = f) {g h : G}
    (hh : QuotientGroup.mk' N g = QuotientGroup.mk' N h) :
    shift g f = shift h f := by
  have hn : h⁻¹ * g ∈ N := by
    apply (QuotientGroup.eq_one_iff (h⁻¹ * g)).mp
    change QuotientGroup.mk' N (h⁻¹ * g) = 1
    rw [map_mul, map_inv, hh, inv_mul_cancel]
  calc
    shift g f = shift (h * (h⁻¹ * g)) f := by simp
    _ = shift h f := by rw [← sh_mul, hf _ hn]

private theorem avg_perm [Fintype (G ⧸ N)] {X : Type} [MulAction G X]
    (s : G ⧸ N → G) (hs : ∀ q, QuotientGroup.mk' N (s q) = q)
    (f : X → A) (hf : ∀ n ∈ N, shift n f = f)
    (e : (G ⧸ N) ≃ (G ⧸ N)) (r : G ⧸ N → G)
    (hr : ∀ q, QuotientGroup.mk' N (r q) = e q) :
    (∑ q, shift (r q) f) = ∑ q, shift (s q) f := by
  calc
    _ = ∑ q, shift (s (e q)) f := Finset.sum_congr rfl fun q _ =>
      sh_eq N f hf ((hr q).trans (hs (e q)).symm)
    _ = _ := e.sum_comp (fun q => shift (s q) f)

private theorem avg_invariant [Fintype (G ⧸ N)] {X : Type} [MulAction G X]
    (s : G ⧸ N → G) (hs : ∀ q, QuotientGroup.mk' N (s q) = q)
    (f : X → A) (hf : ∀ n ∈ N, shift n f = f) (g : G) :
    shift g (∑ q, shift (s q) f) = ∑ q, shift (s q) f := by
  calc
    _ = ∑ q, shift (g * s q) f := by
      funext x
      simp only [shift, Finset.sum_apply, mul_inv_rev, mul_smul]
      exact map_sum (DistribSMul.toAddMonoidHom A g) _ _
    _ = _ := avg_perm N s hs f hf (Equiv.mulLeft (QuotientGroup.mk' N g))
      (fun q => g * s q) (fun q => by
        change QuotientGroup.mk' N (g * s q) = QuotientGroup.mk' N g * q
        rw [map_mul, hs])

private theorem delta_avg [Fintype (G ⧸ N)] (s : G ⧸ N → G) (b : G → A) :
    (∑ q, shift (s q) (delta b)) = delta (∑ q, shift (s q) b) := by
  funext p
  simp [delta, shift, Finset.sum_apply, smul_sub, Finset.sum_sub_distrib]

end

theorem OMA.solution : type_of% @OMA.S_mo_376767_c2.main := by
  classical
  intro G A _ _ _ _ _ _ _ _ _ _ _ N _ hN
  letI : DiscreteTopology (G ⧸ N) :=
    QuotientGroup.discreteTopology_iff.mpr hN
  letI : Finite (G ⧸ N) := finite_of_compact_of_discrete
  refine ⟨inferInstance, ?_⟩
  letI F₀ : Fintype (G ⧸ N) := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  let U : Z N A →+ Z (⊤ : Subgroup G) A :=
    { toFun := fun f => ⟨∑ q, shift (s q) f.val,
        by
          refine ⟨?_, ?_, ?_⟩
          · simpa only [← Finset.sum_apply] using
              (continuous_finsetSum Finset.univ (f := fun q p => shift (s q) f.val p)
                (fun q _ => (f.property.1.comp (continuous_const_smul (s q)⁻¹)).const_smul (s q)))
          · intro x y z
            simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro q _
            change s q • f.val ((s q)⁻¹ • x, (s q)⁻¹ • z) =
              s q • f.val ((s q)⁻¹ • x, (s q)⁻¹ • y) +
                s q • f.val ((s q)⁻¹ • y, (s q)⁻¹ • z)
            rw [f.property.2.1, smul_add]
          · exact fun g _ => avg_invariant N s hs f.val f.property.2.2 g⟩
      map_zero' := by apply Subtype.ext; funext p; simp [shift]
      map_add' := by
        intro f k
        apply Subtype.ext
        funext p
        simp [Finset.sum_apply, shift, smul_add, Finset.sum_add_distrib] }
  have hD : D N A ≤ U.ker := by
    apply (AddSubgroup.closure_le U.ker).mpr
    rintro w ⟨g, f, k, hk, rfl⟩
    change U (k - f) = 0
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    change (∑ q, shift (s q) k.val) = ∑ q, shift (s q) f.val
    simp only [hk, sh_mul]
    exact avg_perm N s hs f.val f.property.2.2 (Equiv.mulRight (QuotientGroup.mk' N g))
      (fun q => s q * g) (fun q => by
        change QuotientGroup.mk' N (s q * g) = q * QuotientGroup.mk' N g
        rw [map_mul, hs])
  let T := QuotientAddGroup.lift (D N A) U hD
  have hT (f : Z N A) : T (QuotientAddGroup.mk' (D N A) f) = U f := rfl
  refine ⟨T, ?_, ?_⟩
  · intro F r hr f
    have hF : F = F₀ := Subsingleton.elim _ _
    subst F
    rw [hT]
    change (∑ q, shift (s q) f.val) = ∑ q, shift (r q) f.val
    exact (avg_perm N s hs f.val f.property.2.2 (Equiv.refl _) r hr).symm
  have hB : (B N A).map U = B (⊤ : Subgroup G) A := by
    ext y
    constructor
    · rintro ⟨f, ⟨b, hb, eb, hf⟩, rfl⟩
      refine ⟨∑ q, shift (s q) b, ?_, fun g _ => avg_invariant N s hs b eb g, ?_⟩
      · simpa only [← Finset.sum_apply] using
          (continuous_finsetSum Finset.univ (f := fun q x => shift (s q) b x)
            (fun q _ => (hb.comp (continuous_const_smul (s q)⁻¹)).const_smul (s q)))
      · change (∑ q, shift (s q) f.val) = _
        rw [hf, delta_avg]
    · rintro ⟨c, hc, ec, hy⟩
      let b : G → A := fun x => if x ∈ N then x • c 1 else 0
      have hb : Continuous b :=
        Continuous.if (by
          have hcl : IsClopen (N : Set G) := ⟨N.isClosed_of_isOpen hN, hN⟩
          simp [hcl.frontier_eq]) (continuous_id.smul continuous_const) continuous_const
      have eb : ∀ n ∈ N, shift n b = b := by
        intro n hn
        funext x
        have hx : n⁻¹ * x ∈ N ↔ x ∈ N := N.mul_mem_cancel_left (N.inv_mem hn)
        simp only [shift, b, smul_eq_mul, hx]
        split <;> simp [mul_smul, ← mul_assoc]
      have eδ : ∀ n ∈ N, shift n (delta b) = delta b := by
        intro n hn
        funext p
        simpa [shift, delta, smul_sub] using
          congrArg₂ (· - ·) (congrFun (eb n hn) p.2) (congrFun (eb n hn) p.1)
      let f : Z N A := ⟨delta b, (hb.comp continuous_snd).sub (hb.comp continuous_fst),
        fun x y z => by simp [delta], eδ⟩
      refine ⟨f, ⟨b, hb, eb, rfl⟩, Subtype.ext ?_⟩
      change (∑ q, shift (s q) (delta b)) = y.val
      rw [delta_avg, hy]
      congr 1
      funext x
      simp only [Finset.sum_apply]
      have hx (q : G ⧸ N) : (s q)⁻¹ * x ∈ N ↔ q = QuotientGroup.mk' N x := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' N ((s q)⁻¹ * x) = 1 ↔ _
        rw [map_mul, map_inv, hs, inv_mul_eq_one]
      rw [Finset.sum_eq_single (QuotientGroup.mk' N x)]
      · have hcx := congrFun (ec x (Subgroup.mem_top x)) x
        simpa [shift, b, smul_eq_mul, hx, mul_smul, ← mul_assoc] using hcx
      · intro q _ hq
        have hn : (s q)⁻¹ * x ∉ N := fun h => hq ((hx q).mp h)
        simp [shift, b, smul_eq_mul, hn]
      · simp
  have hJ : (J N A).map T = B (⊤ : Subgroup G) A := by
    rw [AddSubgroup.map_map]
    exact hB
  refine ⟨hJ, ?_⟩
  have hle : B (⊤ : Subgroup G) A ≤ T.range := by
    rw [← hJ]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let cor := QuotientAddGroup.map (J N A) (B (⊤ : Subgroup G) A) T
    (fun x hx => show T x ∈ B (⊤ : Subgroup G) A from hJ ▸ ⟨x, hx, rfl⟩)
  let π := QuotientAddGroup.map (B (⊤ : Subgroup G) A) T.range
    (AddMonoidHom.id _) hle
  refine ⟨cor, π, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := (QuotientAddGroup.mk'_surjective (J N A)) y
    change (↑(T x) : Z (⊤ : Subgroup G) A ⧸ B ⊤ A) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, ← hJ]
    constructor
    · rintro ⟨j, hj, hjx⟩
      refine ⟨⟨x - j, by simp [AddMonoidHom.mem_ker, hjx]⟩, ?_⟩
      have hj0 : QuotientAddGroup.mk' (J N A) j = 0 :=
        (QuotientAddGroup.eq_zero_iff j).mpr hj
      change QuotientAddGroup.mk' (J N A) (x - j) = _
      rw [map_sub, hj0, sub_zero]
    · rintro ⟨⟨k, hk⟩, he⟩
      have hz : QuotientAddGroup.mk' (J N A) (x - k) = 0 := by
        change QuotientAddGroup.mk' (J N A) k = _ at he
        rw [map_sub, ← he, sub_self]
      exact ⟨x - k, (QuotientAddGroup.eq_zero_iff _).mp hz,
        by change T k = 0 at hk; simp [hk]⟩
  · intro y
    obtain ⟨z, rfl⟩ := (QuotientAddGroup.mk'_surjective (B (⊤ : Subgroup G) A)) y
    change (↑z : Z (⊤ : Subgroup G) A ⧸ T.range) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨QuotientAddGroup.mk' (J N A) x, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨u, rfl⟩ := (QuotientAddGroup.mk'_surjective (J N A)) x
      change QuotientAddGroup.mk' (B (⊤ : Subgroup G) A) (T u) = _ at hx
      have hz : QuotientAddGroup.mk' (B (⊤ : Subgroup G) A) (z - T u) = 0 := by
        rw [map_sub, hx, sub_self]
      simpa using T.range.add_mem (hle ((QuotientAddGroup.eq_zero_iff _).mp hz)) ⟨u, rfl⟩
  · intro y
    obtain ⟨z, rfl⟩ := (QuotientAddGroup.mk'_surjective T.range) y
    exact ⟨QuotientAddGroup.mk' (B (⊤ : Subgroup G) A) z, rfl⟩
