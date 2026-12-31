import OMAStatements.S_mo_168099

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/168099
-- The surplus argument, certificate sizes and range split come from
-- @mahdip72, sections 1 and 7 of the proof notes in
-- https://github.com/lefttosolve2/open-math-agents/pull/260662

namespace OMA.R_mo_168099_R2

open OMA.S_mo_168099 Finset

/- Write q for the surplus of the actual dimension over the depth.
The leaf test is in dimension d + q - 1. Restricting to a child
subtree frees a coordinate, so at fixed q it suffices to realize
the last feasible depth. For q ≤ 14 even that construction can
be obtained by concatenating a short list of finite trees. -/

/-- Five finite tree certificates. -/
def H1 : Prop :=
  AdmitsMonotoneEmbedding 7 10 ∧ AdmitsMonotoneEmbedding 10 14 ∧
  AdmitsMonotoneEmbedding 13 18 ∧ AdmitsMonotoneEmbedding 16 22 ∧
  AdmitsMonotoneEmbedding 20 27

/-- Intermediate surpluses. Only the endpoint at each surplus is needed. -/
def H2 : Prop :=
  ∀ q d : ℕ, 15 ≤ q → q < 300 →
    SatisfiesLeafCount d (d + q - 1) →
    ¬ SatisfiesLeafCount (d + 1) (d + q) → AdmitsMonotoneEmbedding d (d + q)

/-- Large surpluses. Again only the endpoint is needed. -/
def H3 : Prop :=
  ∀ q d : ℕ, 300 ≤ q →
    SatisfiesLeafCount d (d + q - 1) →
    ¬ SatisfiesLeafCount (d + 1) (d + q) → AdmitsMonotoneEmbedding d (d + q)

/-- Split each word after d bits. Before the split only the first
block changes, and afterwards only the second block changes. -/
theorem concatenate {d n e k : ℕ} (hd : AdmitsMonotoneEmbedding d n)
    (he : AdmitsMonotoneEmbedding e k) : AdmitsMonotoneEmbedding (d + e) (n + k) := by
  obtain ⟨f, hf⟩ := hd
  obtain ⟨g, hg⟩ := he
  let L : TreeVertex (d + e) → TreeVertex d :=
    fun v => ⟨v.val.take d, by simp⟩
  let R : TreeVertex (d + e) → TreeVertex e :=
    fun v => ⟨v.val.drop d, by rw [List.length_drop]; have := v.property; omega⟩
  let F := fun v => ((f (L v)).disjSum (g (R v))).map finSumFinEquiv.toEmbedding
  have inj : Function.Injective F := by
    intro v u h
    have eq := Finset.map_injective finSumFinEquiv.toEmbedding h
    have left := f.injective (by simpa using congrArg Finset.toLeft eq : f (L v) = f (L u))
    have right := g.injective (by simpa using congrArg Finset.toRight eq : g (R v) = g (R u))
    apply Subtype.ext
    have join (x : TreeVertex (d + e)) : (L x).val ++ (R x).val = x.val :=
      List.take_append_drop d x.val
    exact (join v).symm.trans ((congrArg₂ List.append (congrArg Subtype.val left)
      (congrArg Subtype.val right)).trans (join u))
  refine ⟨⟨F, inj⟩, ?_⟩
  intro v b hv
  let u : TreeVertex (d + e) := ⟨v.val ++ [b], by simpa using Nat.succ_le_of_lt hv⟩
  change F v ⊂ F u
  unfold F
  apply Finset.map_ssubset_map.mpr
  by_cases h : v.val.length < d
  · have hl : (L v).val.length < d := by simp [L, List.take_of_length_le h.le, h]
    have lu : L u = ⟨(L v).val ++ [b], by simpa using Nat.succ_le_of_lt hl⟩ := by
      apply Subtype.ext
      change (v.val ++ [b]).take d = v.val.take d ++ [b]
      rw [List.take_of_length_le (by simp; omega), List.take_of_length_le h.le]
    have ru : R u = R v := by
      apply Subtype.ext
      change (v.val ++ [b]).drop d = v.val.drop d
      rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le h.le]
    rw [lu, ru]
    exact Finset.disjSum_ssubset_disjSum_of_ssubset_of_subset (hf _ b hl) Subset.rfl
  · have hdv : d ≤ v.val.length := by omega
    have hr : (R v).val.length < e := by simp only [R, List.length_drop]; omega
    have lu : L u = L v := Subtype.ext (List.take_append_of_le_length hdv)
    have ru : R u = ⟨(R v).val ++ [b], by simpa using Nat.succ_le_of_lt hr⟩ :=
      Subtype.ext (List.drop_append_of_le_length hdv)
    rw [lu, ru]
    exact Finset.disjSum_ssubset_disjSum_of_subset_of_ssubset Subset.rfl (hg _ b hr)

/-- Moving into the left subtree saves one coordinate. Every label
there contains a fixed bit gained on the first edge, even if the
edge gained several bits. Project away just that one bit. -/
theorem drop_level {d n : ℕ} (h : AdmitsMonotoneEmbedding (d + 1) (n + 1)) :
    AdmitsMonotoneEmbedding d n := by
  obtain ⟨f, hf⟩ := h
  let root : TreeVertex (d + 1) := ⟨[], by simp⟩
  let sub : TreeVertex d → TreeVertex (d + 1) :=
    fun v => ⟨false :: v.val, by simp [v.property]⟩
  have step (v : TreeVertex d) (b : Bool) (hv : v.val.length < d) :
      f (sub v) ⊂ f (sub ⟨v.val ++ [b], by simpa using Nat.succ_le_of_lt hv⟩) :=
    hf (sub v) b (by simpa [sub] using hv)
  have first := hf root false (by simp [root])
  obtain ⟨x, hx, _⟩ := Finset.exists_of_ssubset first
  have shared (v : TreeVertex d) : x ∈ f (sub v) := by
    rcases v with ⟨l, hl⟩
    induction l using List.reverseRecOn with
    | nil => exact hx
    | append_singleton l b ih =>
      have lt : l.length < d := by simpa using hl
      exact (step ⟨l, lt.le⟩ b lt).1 (ih lt.le)
  let F := fun v => univ.filter (fun i : Fin n => x.succAbove i ∈ f (sub v))
  have sub_iff (v u : TreeVertex d) : F v ⊆ F u ↔ f (sub v) ⊆ f (sub u) := by
    constructor
    · intro inc y hy
      by_cases ey : y = x
      · exact ey.symm ▸ shared u
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ey
      exact (mem_filter.mp (inc (mem_filter.mpr ⟨mem_univ i, hy⟩))).2
    · intro inc i hi
      exact mem_filter.mpr ⟨mem_univ i, inc (mem_filter.mp hi).2⟩
  have inj : Function.Injective F := by
    intro v u eq
    have e := f.injective (Subset.antisymm ((sub_iff v u).mp eq.subset)
      ((sub_iff u v).mp eq.symm.subset))
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val e)).2
  refine ⟨⟨F, inj⟩, ?_⟩
  intro v b hv
  have hs := step v b hv
  exact ⟨(sub_iff _ _).mpr hs.1, fun back => hs.2 ((sub_iff _ _).mp back)⟩

theorem shrink {d D q : ℕ} (le : d ≤ D) (h : AdmitsMonotoneEmbedding D (D + q)) :
    AdmitsMonotoneEmbedding d (d + q) := by
  induction D, le using Nat.le_induction with
  | base => exact h
  | succ D _ ih =>
    rw [Nat.succ_add] at h
    exact ih (drop_level h)

private theorem one_level : AdmitsMonotoneEmbedding 1 2 := by
  let F : TreeVertex 1 → Finset (Fin 2) := fun v =>
    match v.val with
    | [] => ∅
    | b :: _ => {if b then 1 else 0}
  have cases1 (v : TreeVertex 1) : v.val = [] ∨ v.val = [false] ∨ v.val = [true] := by
    rcases v with ⟨_ | ⟨b, _ | ⟨c, l⟩⟩, h⟩
    · exact .inl rfl
    · cases b <;> simp
    · simp at h
  have inj : Function.Injective F := by
    intro u v e
    apply Subtype.ext
    rcases cases1 u with hu | hu | hu <;> rcases cases1 v with hv | hv | hv <;>
      simp [F, hu, hv] at e ⊢
  refine ⟨⟨F, inj⟩, ?_⟩
  intro v b hv
  have he : v.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  change F v ⊂ F _
  simp [F, he, Finset.ssubset_iff_subset_ne]

/-- The diagonal binomial tail grows by at most a factor of two. -/
theorem count_back {d n : ℕ} (h : SatisfiesLeafCount (d + 1) (n + 1)) :
    SatisfiesLeafCount d n := by
  have shift : Icc (d + 1) (n + 1) = (Icc d n).image Nat.succ := by
    ext i
    cases i <;> simp
  unfold SatisfiesLeafCount at *
  have le : (∑ i ∈ Icc d n, n.choose i.succ) ≤ ∑ i ∈ Icc d n, n.choose i := by
    rw [← sum_image (f := n.choose) (Nat.succ_injective.injOn), ← shift]
    calc
      _ = ∑ i ∈ Icc (d + 1) n, n.choose i := by
        symm
        apply sum_subset (by intro i hi; simp at hi ⊢; omega)
        intro i hi hout
        have eq : i = n + 1 := by simp at hi hout; omega
        rw [eq, Nat.choose_succ_self]
      _ ≤ _ := sum_le_sum_of_subset (by intro i hi; simp at hi ⊢; omega)
  rw [shift, sum_image Nat.succ_injective.injOn, pow_succ] at h
  simp only [Nat.choose_succ_succ, sum_add_distrib] at h
  omega

/-- Weight the rank i by 2^i to bound the tail by the binomial
expansion of 3^n. This makes the set of feasible depths bounded. -/
theorem weighted_bound {d n : ℕ} (h : SatisfiesLeafCount d n) : 4 ^ d ≤ 3 ^ n := by
  calc
    (4 : ℕ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
    _ ≤ 2 ^ d * ∑ i ∈ Icc d n, n.choose i := Nat.mul_le_mul_left _ h
    _ = ∑ i ∈ Icc d n, 2 ^ d * n.choose i := mul_sum _ _ _
    _ ≤ ∑ i ∈ Icc d n, 2 ^ i * n.choose i :=
      sum_le_sum fun i hi => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (mem_Icc.mp hi).1)
    _ ≤ ∑ i ∈ range (n + 1), 2 ^ i * n.choose i :=
      sum_le_sum_of_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))
    _ = 3 ^ n := by simpa using (add_pow (2 : ℕ) 1 n).symm

theorem endpoint {d r : ℕ} (h : SatisfiesLeafCount d (d + r)) :
    ∃ D : ℕ, d ≤ D ∧ SatisfiesLeafCount D (D + r) ∧
      ¬ SatisfiesLeafCount (D + 1) (D + 1 + r) := by
  classical
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((3 : ℚ) ^ r) (show (1 : ℚ) < 4 / 3 by norm_num)
  let P := fun i : ℕ => SatisfiesLeafCount i (i + r)
  have bound (i : ℕ) (hi : P i) : i < k := by
    by_contra! hki
    have le : (4 : ℚ) ^ i ≤ 3 ^ (i + r) := by exact_mod_cast weighted_bound hi
    have lt := hk.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4 / 3) hki)
    rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add, add_comm r] at lt
    exact lt.not_ge le
  let D := Nat.findGreatest P k
  have hd : P D := Nat.findGreatest_spec (bound d h).le h
  refine ⟨D, ?_, hd, Nat.findGreatest_is_greatest (P := P) (n := k) (Nat.lt_succ_self D) (bound D hd)⟩
  exact le_of_not_gt fun hlt => Nat.findGreatest_is_greatest (P := P) (n := k) hlt (bound d h).le h

/-- A construction at depth D covers every feasible depth of the
same surplus if the next depth fails. For the finite checks express
the coefficients by factorials to avoid branching Pascal recursion. -/
private theorem cover {r d : ℕ} (h : SatisfiesLeafCount d (d + r)) (D : ℕ)
    (tree : AdmitsMonotoneEmbedding D (D + (r + 1)))
    (test : (∑ i ∈ Icc (D + 1) (D + 1 + r),
      (D + 1 + r).factorial / (i.factorial * (D + 1 + r - i).factorial)) < 2 ^ (D + 1)) :
    AdmitsMonotoneEmbedding d (d + (r + 1)) := by
  refine shrink ?_ tree
  by_contra! hlt
  have lower (x y : ℕ) (hxy : x ≤ y) (hy : SatisfiesLeafCount y (y + r)) :
      SatisfiesLeafCount x (x + r) := by
    induction y, hxy using Nat.le_induction with
    | base => exact hy
    | succ y _ ih =>
      rw [Nat.succ_add] at hy
      exact ih (count_back hy)
  have hc := lower (D + 1) d hlt h
  apply test.not_ge
  refine le_trans hc (le_of_eq ?_)
  exact sum_congr rfl fun i hi => Nat.choose_eq_factorial_div_factorial (mem_Icc.mp hi).2

set_option maxHeartbeats 800000 in
private theorem small_surplus (small : H1) {r d : ℕ} (hr : r ≤ 13)
    (h : SatisfiesLeafCount d (d + r)) : AdmitsMonotoneEmbedding d (d + (r + 1)) := by
  obtain ⟨t7, t10, t13, t16, t20⟩ := small
  have one := one_level
  have two := concatenate one one
  interval_cases r
  · exact cover h 1 one (by decide +kernel)
  · exact cover h 2 two (by decide +kernel)
  · exact cover h 7 t7 (by decide +kernel)
  · exact cover h 10 t10 (by decide +kernel)
  · exact cover h 13 t13 (by decide +kernel)
  · exact cover h 16 t16 (by decide +kernel)
  · exact cover h 20 t20 (by decide +kernel)
  · exact cover h 21 (concatenate t20 one) (by decide +kernel)
  · exact cover h 23 (concatenate t7 t16) (by decide +kernel)
  · exact cover h 27 (concatenate t20 t7) (by decide +kernel)
  · exact cover h 30 (concatenate t20 t10) (by decide +kernel)
  · exact cover h 33 (concatenate t20 t13) (by decide +kernel)
  · exact cover h 36 (concatenate t20 t16) (by decide +kernel)
  · exact cover h 40 (concatenate t20 t20) (by decide +kernel)

private theorem sufficient (small : H1) (middle : H2) (large : H3) {r d : ℕ}
    (h : SatisfiesLeafCount d (d + r)) : AdmitsMonotoneEmbedding d (d + (r + 1)) := by
  by_cases hr : r ≤ 13
  · exact small_surplus small hr h
  obtain ⟨D, le, ok, fail⟩ := endpoint h
  apply shrink le
  have good : SatisfiesLeafCount D (D + (r + 1) - 1) := by
    rwa [show D + (r + 1) - 1 = D + r by omega]
  rw [show D + 1 + r = D + (r + 1) by omega] at fail
  by_cases mid : r + 1 < 300
  · exact middle (r + 1) D (by omega) mid good fail
  · exact large (r + 1) D (by omega) good fail

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_168099.main := by
  classical
  intro small middle large d
  have ex : ∃ n, SatisfiesLeafCount d n := by
    refine ⟨2 ^ d + 1, ?_⟩
    unfold SatisfiesLeafCount
    have place : 2 ^ d ∈ Icc d (2 ^ d + 1) :=
      mem_Icc.mpr ⟨Nat.lt_two_pow_self.le, Nat.le_succ _⟩
    have t := single_le_sum (f := Nat.choose (2 ^ d + 1)) (fun _ _ => Nat.zero_le _) place
    rw [Nat.choose_succ_self_right] at t
    exact (Nat.le_succ _).trans t
  let n := Nat.find ex
  have ok : SatisfiesLeafCount d n := Nat.find_spec ex
  refine ⟨n, ⟨ok, fun _ hm => Nat.find_min' ex hm⟩, ?_⟩
  have le : d ≤ n := by
    by_contra! lt
    unfold SatisfiesLeafCount at ok
    rw [Icc_eq_empty_of_lt lt, sum_empty] at ok
    exact (Nat.two_pow_pos d).not_ge ok
  have eq : n = d + (n - d) := by omega
  have h := sufficient small middle large (d := d) (r := n - d) (by rwa [← eq])
  rwa [← Nat.add_assoc, ← eq] at h

end OMA.R_mo_168099_R2
