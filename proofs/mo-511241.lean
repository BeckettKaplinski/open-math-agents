import OMAStatements.S_mo_511241
import Mathlib

-- Problem: mo-511241
-- Upstream: https://mathoverflow.net/questions/511241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- With c i the wedge by e_i, the Koszul differential satisfies d (c i) + (c i) d = x_i; this gives the null homotopy,
-- and it makes d^2 commute with every c i, so d^2 = 0 follows by induction from the top set.
open OMA.S_mo_511241 MvPolynomial Filter Topology
variable {n : ℕ} (x : Fin (n + 1) → ℂ)

noncomputable def two : ℂˣ := .mk0 2 two_ne_zero

lemma inj {a b : ℤ} (h : (2 : ℂ) ^ a = 2 ^ b) : a = b :=
  zpow_right_injective₀ two_pos (by simp : (2 : ℝ) ≠ 1) (by simpa using congrArg norm h)

lemma W {w : ℤ} {f} : f ∈ equivariantPoly n w ↔ ∀ d ∈ f.support, (d.degree : ℤ) = w := by
  have E (t : ℂˣ) y : eval (gmAction n t y) f = ∑ d ∈ f.support, t ^ d.degree * (coeff d f * ∏ i, y i ^ d i) := by
    simp [eval_eq', gmAction, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_left_comm]
  refine ⟨fun h d hd => ?_, fun h t y => ?_⟩
  · have e : ∑ b ∈ f.support, monomial b ((2 ^ b.degree - 2 ^ w) * coeff b f) = 0 := MvPolynomial.funext fun y => by
      have := h two y
      rw [E, eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      simpa [two, eval_monomial, Finsupp.prod_fintype, sub_mul, mul_assoc] using this
    have := congrArg (coeff d) e
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', hd, if_true, coeff_zero] at this
    exact inj (by simpa using sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mem_support_iff.1 hd)))
  · rw [E, eval_eq', Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => by rw [← h d hd, zpow_natCast]

lemma neg {w : ℤ} (hw : w < 0) : equivariantPoly n w = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun f hf => by
    ext d
    by_contra h
    have := W.1 hf d (mem_support_iff.2 h)
    omega

lemma dim (n k : ℕ) : Module.finrank ℂ (equivariantPoly n k) = (k + n).choose n := by
  let e : _ ≃ {d : Fin (n + 1) →₀ ℕ | d.degree = k} := Sym.equivNatSum (Fin (n + 1)) k
  let _ := Fintype.ofEquiv _ e
  have : equivariantPoly n k = homogeneousSubmodule _ ℂ k := by
    ext f
    simp [W, IsHomogeneous, IsWeightedHomogeneous, Finsupp.degree_eq_weight_one]
    rfl
  rw [this, homogeneousSubmodule_eq_finsupp_supported, (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self, ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_fin, show n + 1 + k - 1 = k + n by omega, Nat.choose_symm_add]

abbrev V (n) := Finset (Fin (n + 1)) → ℂ

def c (i : Fin (n + 1)) : V n →ₗ[ℂ] V n := .pi fun S => if i ∈ S then (-1) ^ (S.filter (· < i)).card • .proj (S.erase i) else 0

lemma pw (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by simp [← mul_pow]

lemma key (i v) : koszulDiff n x (c i v) + c i (koszulDiff n x v) = x i • v := by
  ext S
  by_cases h : i ∈ S
  · obtain ⟨T, ht, rfl⟩ : ∃ T, i ∉ T ∧ insert i T = S := ⟨_, S.notMem_erase i, S.insert_erase h⟩
    simp [koszulDiff, c, ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · simp [ht, Finset.filter_insert]
      linear_combination x i * v (insert i T) * pw _
    · intro j _ hj
      by_cases k : j ∈ T <;> rcases lt_or_gt_of_ne hj with g | g <;>
        simp [hj, k, ht, g, g.not_gt, Finset.filter_insert, Finset.erase_insert_of_ne, pow_succ] <;> ring
    · simp
  · simp [koszulDiff, c, h]
    rw [Finset.sum_eq_single i]
    · simp [h, Finset.filter_insert]
      linear_combination x i * v S * pw _
    · intro j _ hj
      simp [hj.symm]
    · simp

lemma sq0 (S v) : koszulDiff n x (koszulDiff n x v) Sᶜ = 0 := by
  induction S using Finset.induction_on generalizing v with
  | empty => simp [koszulDiff]
  | insert i S h k =>
    have := k (c i v)
    rw [eq_sub_of_add_eq (key ..), map_sub, map_smul, eq_sub_of_add_eq (key ..), sub_sub_cancel] at this
    simpa [c, h, Finset.compl_insert] using this

lemma fixed (a : ℤ) (ha : a ≠ 0) : fixedLocus n a = {0} := by
  ext y
  refine ⟨fun h => ?_, ?_⟩
  · have e := h two
    have : ((2 : ℂ) ^ a - 1) • y = 0 := by simpa [sub_smul, sub_eq_zero, onePSAction, gmAction, two] using e
    exact (smul_eq_zero.1 this).resolve_left fun h => ha (inj (by simpa using sub_eq_zero.1 h))
  · rintro rfl t
    simp [onePSAction, gmAction]

lemma pos (a : ℤ) (ha : 0 < a) : contractingLocus n a 0 = .univ :=
  Set.eq_univ_of_forall fun y => by
    simpa [contractingLocus, zero_zpow _ ha.ne'] using ((continuousAt_zpow₀ (0 : ℂ) a (.inr ha.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).smul_const y

lemma ng (a : ℤ) (ha : a < 0) : contractingLocus n a 0 = {0} := by
  ext y
  refine ⟨fun h => ?_, ?_⟩
  · by_contra k
    have := tendsto_norm_atTop_iff_cobounded.2 (tendsto_zpow_nhdsNE_zero_cobounded (α := ℂ) ha)
    exact not_tendsto_nhds_of_tendsto_atTop (this.atTop_mul_const (norm_pos_iff.2 k)) 0 (by simpa [norm_smul] using h.norm)
  · rintro rfl
    simp [contractingLocus]

lemma sl {a : ℤ} (ha : a ≠ 0) (c : ℤ) : hilbertMumfordSlope a c = if a < 0 then (c : ℚ) else -c := by
  unfold hilbertMumfordSlope
  split_ifs with h
  · rw [abs_of_neg (by simpa)]
    simp [ha]
  · rw [abs_of_nonneg (by simpa using h)]
    simp [ha, neg_div]

theorem OMA.solution : type_of% @OMA.S_mo_511241.main := by
  intro n
  have u : unstableLocus n 1 = {0} := by
    ext y
    refine ⟨fun ⟨a, ha, ⟨z, hz, hy⟩, hp⟩ => ?_, ?_⟩
    · rw [fixed a ha] at hz
      rw [sl ha] at hp
      split_ifs at hp with h
      · rwa [← ng a h, ← hz]
      · norm_num at hp
    · rintro rfl
      exact ⟨-1, by simp, ⟨0, by simp [fixed], by simp [ng]⟩, by simp [sl]⟩
  have w : unstableLocus n (-1) = .univ := Set.eq_univ_of_forall fun y => ⟨1, by simp, ⟨0, by simp [fixed], by simp [pos]⟩, by simp [sl]⟩
  refine ⟨fixed, fun a c z w => ⟨fun h => inj ?_, ?_⟩, pos, ng, ⟨by simp [sl], by simp [sl], fun a ha => ?_, u, by rw [semistableLocus, u], ?_⟩,
    ⟨by simp [sl], by simp [sl], fun a ha => ?_, w, by simp [semistableLocus, w], ?_⟩, fun t => by simp [normalActionMap, LinearMap.det_smul, -neg_add_rev]; norm_cast, ⟨by ext; simp, by simp⟩, ⟨fun x => ?_, fun x hx => ?_, ?_⟩,
    fun i j => ⟨fun h => neg (by omega), ?_, fun h => by rw [← Nat.cast_sub h, dim]⟩⟩
  · simpa [linearizedAction, zpow_mul, two] using (h two 1).symm
  · rintro rfl t y
    simp [linearizedAction, zpow_mul]
  · rw [sl ha]
    split_ifs <;> simp [sl]
  · rw [semistableLocus, u]
    ext y
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨m, f, hm, hf, hn⟩ rfl
      have := hf two 0
      simp [two, gmAction] at this hn
      have := inj (a := m) (b := 0)
      simp_all
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨1, X i, one_pos, fun t z => by simp [gmAction], by simpa using hi⟩
  · rw [sl ha]
    split_ifs <;> simp [sl]
  · rw [semistableLocus, w, Set.compl_univ]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro y ⟨m, f, hm, hf, hn⟩
    rw [neg (by simp [hm]), Submodule.mem_bot] at hf
    simp [hf] at hn
  · exact LinearMap.ext fun v => funext fun S => compl_compl S ▸ sq0 x _ v
  · rw [semistableLocus, u] at hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨(x i)⁻¹ • c i, LinearMap.ext fun v => by simp [← smul_add, key, show x i ≠ 0 from hi]⟩
  · ext
    simp [koszulDiff]
  · rintro rfl
    rw [sub_self]
    simpa using dim n 0
