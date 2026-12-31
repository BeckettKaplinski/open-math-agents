import OMAReductions.R_lennard_jones_space_ground_state_hcp_R4

-- Reduction lennard-jones-space-ground-state-hcp.R4.H2.R1 of step lennard-jones-space-ground-state-hcp.R4.H2
-- Credit: @0thomas

/-
A finite transfer criterion and an explicit layer comparison for the 12–6 potential.

The only configurations in the three hypotheses are finite sets of rational
displacements and finite sequences of layer registries. No limiting assertion
or real-valued lattice sum is assumed. The local comparison H1 is the main
geometric difficulty. A transfer is evaluated at both ends of a directed
bond, so only its net value enters the inequality. The two evaluations cancel
globally. Allowing an arbitrarily small error and any larger finite window
lets the range of the local test grow with the requested accuracy.

The reference stack is allowed to use arbitrary periods, with successive
layers in different registries. Its squared layer spacing is g and a is a
trial inverse sixth power of the basal spacing. The factors 1/2 in the
directed binding scores avoid double counting. Diagonal weights are zero.
The two possible nonzero shifts give the same sum on a symmetric square by
reversing both horizontal indices.

H2 and H3 concern only explicit rational sums over squares. A defect means
a pair of layers two steps apart in different registries. At lag k there
are at most floor(k/2) times as many deviations from alternating stacking
as there are defects. Thus H2 pays for all longer-lag losses in H3. A
finite alternating panel is bounded by the full optimized HCP score at
axial ratio 2√g. Finally two separated copies give a strict gain, sufficient
to absorb both rational approximations and produce the requested witness.
-/

namespace OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1

open OMA.S_lennard_jones_space_ground_state_hcp
open Finset
open Filter Topology

/-- Finite local comparisons. Enlarge an arbitrary displacement set to a
    finite window W. For a rooted occupation P in W + W, the transfer paid to
    z can inspect the window at 0 and the reverse payment can inspect the
    window at z. For fixed choices this is a finite rational linear system.
    Its comparator may use any periodic stack of the three registries. -/
def H1 : Prop :=
  ∀ V : Finset (Fin 3 → ℚ), ∀ ε : ℚ, 0 < ε →
    ∃ W : Finset (Fin 3 → ℚ), insert 0 V ⊆ W ∧
    ∃ T : Finset (Fin 3 → ℚ) → (Fin 3 → ℚ) → ℚ,
    ∃ g a : ℚ, 33/50 ≤ g ∧ g ≤ 67/100 ∧ 59/50 ≤ a ∧ a ≤ 6/5 ∧
    ∃ M D p : ℕ, 16 ≤ M ∧ 2 ≤ D ∧ 0 < p ∧
    ∃ σ : Equiv.Perm (Fin p), ∃ c : Fin p → Fin 3, (∀ i, c (σ i) ≠ c i) ∧
    let S := (Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)
    let L (k : ℕ) (b : Bool) : ℚ := ∑ u ∈ S,
      let i := (u.1 : ℚ)
      let j := (u.2 : ℚ)
      let r := i^2 + i*j + j^2 + (if b then i+j+1/3 else 0) + g * (k : ℚ)^2
      a * (r^3)⁻¹ - a^2/2 * (r^6)⁻¹
    let F (z : Fin 3 → ℚ) := let s := ∑ i, z i ^ 2
      (s ^ 3)⁻¹ - (s ^ 6)⁻¹ / 2
    let B := L 0 false + 2 *
      ((∑ k ∈ Ico 1 (D + 1), ∑ i, L k (decide (c (σ^[k] i) ≠ c i))) / (p : ℚ))
    ∀ P ⊆ W.biUnion (fun u => W.image (fun v => u + v)), 0 ∈ P →
      ∑ z ∈ P ∩ W, F z ≤ B + ε + ∑ z ∈ P ∩ W, (T (P ∩ W) z -
        T ((P.image (fun v => v - z)) ∩ W) (-z))

/-- Aligned layers two steps apart have a uniform binding advantage. -/
def H2 : Prop :=
  ∀ g a : ℚ, 33/50 ≤ g → g ≤ 67/100 → 59/50 ≤ a → a ≤ 6/5 →
    ∀ M : ℕ, 16 ≤ M →
    let S := (Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)
    let L (k : ℕ) (b : Bool) : ℚ := ∑ u ∈ S,
      let i := (u.1 : ℚ)
      let j := (u.2 : ℚ)
      let r := i^2 + i*j + j^2 + (if b then i+j+1/3 else 0) + g * (k : ℚ)^2
      a * (r^3)⁻¹ - a^2/2 * (r^6)⁻¹
    1/3000 ≤ L 2 false - L 2 true

/-- Total cost of all more distant layers per two-step defect. -/
def H3 : Prop :=
  ∀ g a : ℚ, 33/50 ≤ g → g ≤ 67/100 → 59/50 ≤ a → a ≤ 6/5 →
    ∀ M D : ℕ, 16 ≤ M → 2 ≤ D →
    let S := (Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)
    let L (k : ℕ) (b : Bool) : ℚ := ∑ u ∈ S,
      let i := (u.1 : ℚ)
      let j := (u.2 : ℚ)
      let r := i^2 + i*j + j^2 + (if b then i+j+1/3 else 0) + g * (k : ℚ)^2
      a * (r^3)⁻¹ - a^2/2 * (r^6)⁻¹
    ∑ k ∈ Ico 3 (D + 1), ((k / 2 : ℕ) : ℚ) * |L k false - L k true| ≤ 1/3000

lemma transfer_cancel {ι : Type} (s : Finset ι) (T : ι → ι → ℚ) :
    (∑ i ∈ s, ∑ j ∈ s, (T i j - T j i)) = 0 := by
  simp only [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

lemma scaled_score {a u v : ℝ} (hv : 0 < v) :
    a * u - a ^ 2 / 2 * v ≤ u ^ 2 / (2 * v) := by
  apply (le_div_iff₀ (by positivity : 0 < 2 * v)).mpr
  nlinarith [sq_nonneg (u - a * v)]

/- Strict improvement gives an actual witness even if the HCP supremum
    is not attained. Adapted from the planar strict energy comparison. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7b65c3c158e386ee493a3429c0543e19c02ea56/reductions/lennard-jones-plane-ground-state-triangular.R1.lean#L394-L437 (via LTS Wiki)
lemma double_improves {N : ℕ} (hN : 0 < N) (x : Fin N → E3) (hx : Function.Injective x) :
    ∃ y : Fin (N + N) → E3, Function.Injective y ∧ energy y < 2 * energy x := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun p : Fin N × Fin N => dist (x p.1) (x p.2))).bddAbove
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E3 (B + 1)
  have far (i j : Fin N) : 1 < dist (x i) (x j + v) := by
    have hle : dist (x i) (x j) ≤ B := hB (Set.mem_range_self (f := fun p : Fin N × Fin N =>
      dist (x p.1) (x p.2)) (i,j))
    have ht := dist_triangle (x j) (x i) (x j + v)
    rw [dist_comm (x j) (x i), dist_self_add_right] at ht
    linarith
  let y : Fin (N + N) → E3 :=
    (Sum.elim x (fun j => x j + v)) ∘ finSumFinEquiv.symm
  have hy : Function.Injective y := by
    refine (hx.sumElim (g := fun j => x j + v) ?_ ?_).comp finSumFinEquiv.symm.injective
    · exact fun _ _ he => hx (add_right_cancel he)
    · exact fun i j => dist_ne_zero.mp (show dist (x i) (x j + v) ≠ 0 by linarith [far i j])
  have hneg (i j : Fin N) :
      (dist (x i) (x j + v) ^ 12)⁻¹ - 2 * (dist (x i) (x j + v) ^ 6)⁻¹ < 0 := by
    have hd := far i j
    have hp : 0 < (dist (x i) (x j + v) ^ 6)⁻¹ := by positivity
    have hle := inv_le_one_of_one_le₀ (one_le_pow₀ hd.le (n := 6))
    rw [show (12:ℕ) = 6*2 from rfl, pow_mul, ← inv_pow]
    nlinarith
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have cross : (∑ i, ∑ j, ((dist (x i) (x j + v) ^ 12)⁻¹ -
      2 * (dist (x i) (x j + v) ^ 6)⁻¹)) < 0 :=
    Finset.sum_neg (fun i _ => Finset.sum_neg (fun j _ => hneg i j) hn) hn
  have hcast (i j : Fin N) : Fin.castAdd N i < Fin.castAdd N j ↔ i < j := Iff.rfl
  have hlr (i j : Fin N) : Fin.castAdd N i < Fin.natAdd N j := by
    change i.val < N + j.val
    omega
  have hrl (i j : Fin N) : ¬ Fin.natAdd N i < Fin.castAdd N j := (hlr j i).not_gt
  have he : energy y < energy x + energy x := by
    simp only [energy, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_add,
      y, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inl, Sum.elim_inr, hcast, hlr, hrl, Fin.natAdd_lt_natAdd_iff, if_true, if_false,
      dist_add_right, Finset.sum_const_zero, Finset.sum_add_distrib]
    rw [add_zero, ← add_assoc]
    exact add_lt_add_left (add_lt_of_neg_right _ cross) _
  exact ⟨y, hy, by rw [two_mul]; exact he⟩

lemma rat_seq (x : ℝ) : ∃ f : ℕ → ℚ, Tendsto (fun n => (f n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨g, hg, ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose f hf using hg
  exact ⟨f, (show (fun n => (f n : ℝ)) = g from funext hf).symm ▸ ht⟩

/-- Only the finitely many off-diagonal distances need to stay away from zero. -/
lemma grid_approx {n : ℕ} (x : Fin n → E3) (hx : Function.Injective x) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Fin n → Fin 3 → ℚ, Function.Injective y ∧
      energy (fun i => (WithLp.toLp 2 (fun j => (y i j : ℝ)) : E3)) < energy x + ε := by
  choose q hq using fun (i : Fin n) (j : Fin 3) => rat_seq (x i j)
  let y (k : ℕ) (i : Fin n) (j : Fin 3) : ℚ := q i j k
  let z (k : ℕ) (i : Fin n) : E3 := WithLp.toLp 2 (fun j => (y k i j : ℝ))
  have hz (i : Fin n) : Tendsto (fun k => z k i) atTop (𝓝 (x i)) := by
    have hu : Tendsto (fun k j => (y k i j : ℝ)) atTop (𝓝 (x i).ofLp) :=
      tendsto_pi_nhds.mpr (fun j => hq i j)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp hu
  have he : Tendsto (fun k => energy (z k)) atTop (𝓝 (energy x)) := by
    unfold energy
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
    have hne : dist (x i) (x j) ≠ 0 :=
      dist_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)
    have hd := (hz i).dist (hz j)
    exact ((hd.pow 12).inv₀ (pow_ne_zero _ hne)).sub
      (((hd.pow 6).inv₀ (pow_ne_zero _ hne)).const_mul 2)
  have hi : ∀ᶠ k in atTop, ∀ i j, y k i = y k j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [((hz i).dist (hz j)).eventually_ne (dist_ne_zero.mpr (hx.ne hij))]
      with k hk h
    have heq : z k i = z k j := by unfold z; rw [h]
    exact (dist_ne_zero.mp hk heq).elim
  obtain ⟨k, hk, hlt⟩ := (hi.and (he.eventually_lt_const (lt_add_of_pos_right _ hε))).exists
  exact ⟨y k, fun {i j} => hk i j, hlt⟩

/-- A row of locally computed transfers can use the patterns around both endpoints.
    When the window contains all displacements, these are the two re-rootings of
    the same point set. No restriction on the signs of the transfers is needed. -/
lemma sum_window {G : Type} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (x : Fin n → G) (hx : Function.Injective x) (F : G → ℚ)
    (b : ℚ) (W : Finset G) (h0 : 0 ∈ W) (hw : ∀ i j, x j - x i ∈ W)
    (T : Finset G → G → ℚ)
    (h : ∀ P ⊆ W.biUnion (fun u => W.image (fun v => u + v)), 0 ∈ P →
      ∑ z ∈ P ∩ W, F z ≤ b + ∑ z ∈ P ∩ W, (T (P ∩ W) z -
        T ((P.image (fun v => v - z)) ∩ W) (-z))) :
    (∑ i, ∑ j, F (x j - x i)) ≤ n * b := by
  let R (i : Fin n) := univ.image (fun j => x j - x i)
  have hR (i : Fin n) : R i ⊆ W := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hw i j
  have he (i : Fin n) : R i ∩ W = R i := Finset.inter_eq_left.mpr (hR i)
  have translate (i j : Fin n) :
      (R i).image (fun v => v - (x j - x i)) = R j := by
    unfold R
    rw [Finset.image_image]
    simp only [Function.comp_def, sub_sub_sub_cancel_right]
  let K (i j : Fin n) := T (R i) (x j - x i)
  have row (i : Fin n) :
      ∑ j, F (x j - x i) ≤ b + ∑ j, (K i j - K j i) := by
    have incl : R i ⊆ W.biUnion (fun u => W.image (fun v => u + v)) := by
      intro z hz
      exact mem_biUnion.mpr ⟨0, h0, mem_image.mpr ⟨z, hR i hz, zero_add _⟩⟩
    have contains : 0 ∈ R i := mem_image.mpr ⟨i, mem_univ _, sub_self _⟩
    have hi := h _ incl contains
    have hinj : Set.InjOn (fun j => x j - x i) (↑(univ : Finset (Fin n))) :=
      fun j _ k _ h' => hx (sub_left_inj.mp h')
    rw [he i, Finset.sum_image hinj, Finset.sum_image hinj] at hi
    simp only [translate, he, neg_sub] at hi
    exact hi
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => row i)
  rw [Finset.sum_add_distrib, transfer_cancel univ K, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs

lemma sum_symm {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  let A (i j : Fin n) : ℝ := if i < j then f i j else 0
  have split (i j : Fin n) : f i j = A i j + A j i := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [A, hij, hij.not_gt]
    · simp [A, hd]
    · simp [A, hij, hij.not_gt, hs j i]
  calc
    _ = ∑ i, ∑ j, (A i j + A j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
    _ = (∑ i, ∑ j, A i j) + ∑ j, ∑ i, A i j := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      rw [Finset.sum_comm (f := fun j i => A i j), two_mul]
      simp only [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, A]

/-- The diagonal has weight zero under totalized division. A directed bond
    carries half the negative of the unordered pair potential. -/
lemma grid_binding {n : ℕ} (x : Fin n → Fin 3 → ℚ) :
    let F (z : Fin 3 → ℚ) := let s := ∑ i, z i ^ 2
      (s ^ 3)⁻¹ - (s ^ 6)⁻¹ / 2
    let y (i : Fin n) : E3 := WithLp.toLp 2 (fun j => (x i j : ℝ))
    ((∑ i, ∑ j, F (x j - x i) : ℚ) : ℝ) = -energy y := by
  intro F y
  let V (i j : Fin n) := (dist (y i) (y j) ^ 12)⁻¹ - 2 * (dist (y i) (y j) ^ 6)⁻¹
  have h (i j : Fin n) : (F (x j - x i) : ℝ) = -(1 / 2) * V i j := by
    have hr : ((∑ k, (x j - x i) k ^ 2 : ℚ) : ℝ) = dist (y i) (y j) ^ 2 := by
      rw [dist_comm, EuclideanSpace.dist_sq_eq]
      simp [y, Pi.sub_apply, Real.dist_eq, sq_abs]
    change (((((∑ k, (x j - x i) k ^ 2 : ℚ) ^ 3)⁻¹ -
      ((∑ k, (x j - x i) k ^ 2 : ℚ) ^ 6)⁻¹ / 2) : ℚ) : ℝ) = _
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_inv, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_pow, hr, ← pow_mul, ← pow_mul]
    norm_num [V]
    ring
  have hs : ∀ i j, V i j = V j i := by
    intro i j
    unfold V
    rw [dist_comm]
  have hd : ∀ i, V i i = 0 := by simp [V]
  simp only [Rat.cast_sum, h, ← Finset.mul_sum, sum_symm V hs hd]
  change -(1 / 2 : ℝ) * (2 * energy y) = -energy y
  ring

/-- If a lag differs from alternating stacking, at least one of the
    disjoint two-step comparisons along the orbit is defective. -/
lemma defect_count {p : ℕ} (σ : Equiv.Perm (Fin p)) (c : Fin p → Fin 3)
    (hc : ∀ i, c (σ i) ≠ c i) (k : ℕ) :
    let D (j : ℕ) (i : Fin p) :=
      if decide (c (σ^[j] i) ≠ c i) = decide (j % 2 = 1) then (0 : ℚ) else 1
    ∑ i, D k i ≤ ((k / 2 : ℕ) : ℚ) * ∑ i, D 2 i := by
  intro D
  have two (i : Fin p) : D 2 i = if c (σ (σ i)) = c i then 0 else 1 := by
    by_cases h : c (σ (σ i)) = c i <;> simp [D, Function.iterate_succ_apply, h]
  have step (j : ℕ) (i : Fin p) :
      D (j + 2) i ≤ D 2 i + D j ((σ.trans σ) i) := by
    rw [two]
    by_cases h : c (σ (σ i)) = c i
    · simp [D, Function.iterate_succ_apply, h]
      exact le_rfl
    · rw [if_neg h]
      have h₁ : D (j + 2) i ≤ 1 := by unfold D; split <;> norm_num
      have h₂ : 0 ≤ D j ((σ.trans σ) i) := by unfold D; split <;> norm_num
      exact h₁.trans (le_add_of_nonneg_right h₂)
  induction k using Nat.twoStepInduction with
  | zero => simp [D]
  | one => simp [D, hc]
  | more k ih _ =>
    have h := Finset.sum_le_sum (s := univ) (fun i _ => step k i)
    rw [Finset.sum_add_distrib, (σ.trans σ).sum_comp (D k)] at h
    rw [Nat.add_div_right _ (by decide : 0 < 2), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact h.trans ((add_le_add_right ih _).trans_eq (add_comm _ _))

/-- The potential loss at a remote lag depends only on the gap between
    the two layer sums and on the number of two-step defects. -/
lemma lag_upper {p : ℕ} (σ : Equiv.Perm (Fin p)) (c : Fin p → Fin 3)
    (hc : ∀ i, c (σ i) ≠ c i) (L : ℕ → Bool → ℚ) (k : ℕ) :
    let bad := ∑ i, if c (σ (σ i)) = c i then (0 : ℚ) else 1
    ∑ i, L k (decide (c (σ^[k] i) ≠ c i)) ≤
      p * L k (decide (k % 2 = 1)) +
        ((k / 2 : ℕ) : ℚ) * |L k false - L k true| * bad := by
  intro bad
  let D (j : ℕ) (i : Fin p) :=
    if decide (c (σ^[j] i) ≠ c i) = decide (j % 2 = 1) then (0 : ℚ) else 1
  have hb : ∑ i, D 2 i = bad := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c (σ (σ i)) = c i <;> simp [D, Function.iterate_succ_apply, h]
  have hm (a b : Bool) : L k a ≤ L k b +
      (if a = b then (0 : ℚ) else 1) * |L k false - L k true| := by
    cases a <;> cases b <;> simp <;>
      linarith [le_abs_self (L k false - L k true), neg_le_abs (L k false - L k true)]
  have he (i : Fin p) : L k (decide (c (σ^[k] i) ≠ c i)) ≤
      L k (decide (k % 2 = 1)) + D k i * |L k false - L k true| := hm _ _
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at hs
  have hd : ∑ i, D k i ≤ ((k / 2 : ℕ) : ℚ) * bad := by
    rw [← hb]
    exact defect_count σ c hc k
  apply hs.trans
  rw [mul_right_comm _ |L k false - L k true| bad]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) _

lemma split_lags (D : ℕ) (hD : 2 ≤ D) (f : ℕ → ℚ) :
    ∑ k ∈ Ico 1 (D + 1), f k = f 1 + f 2 + ∑ k ∈ Ico 3 (D + 1), f k := by
  rw [← Finset.sum_Ico_consecutive f (by decide : 1 ≤ 3) (by omega : 3 ≤ D + 1)]
  have he : Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  rw [he, sum_pair (by decide : (1 : ℕ) ≠ 2)]

/-- A second-layer gain paying for the weighted tail rules out every
    periodic registry sequence, including sequences of unbounded period. -/
lemma stacking_bound {p D : ℕ} (hp : 0 < p) (hD : 2 ≤ D)
    (σ : Equiv.Perm (Fin p)) (c : Fin p → Fin 3) (hc : ∀ i, c (σ i) ≠ c i)
    (L : ℕ → Bool → ℚ)
    (hgap : ∑ k ∈ Ico 3 (D + 1), ((k / 2 : ℕ) : ℚ) * |L k false - L k true| ≤
      L 2 false - L 2 true) :
    (∑ k ∈ Ico 1 (D + 1), ∑ i, L k (decide (c (σ^[k] i) ≠ c i))) / p ≤
       ∑ k ∈ Ico 1 (D + 1), L k (decide (k % 2 = 1)) := by
  let bad := ∑ i, if c (σ (σ i)) = c i then (0 : ℚ) else 1
  let A (k : ℕ) := ∑ i, L k (decide (c (σ^[k] i) ≠ c i))
  let B (k : ℕ) := L k (decide (k % 2 = 1))
  let J (k : ℕ) := ((k / 2 : ℕ) : ℚ) * |L k false - L k true|
  have hn : 0 ≤ bad := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have ha : A 1 = p * B 1 := by simp [A, B, hc]
  have hb : A 2 = p * B 2 - (L 2 false - L 2 true) * bad := by
    have hh (i : Fin p) : L 2 (decide (c (σ^[2] i) ≠ c i)) =
        B 2 - (L 2 false - L 2 true) * (if c (σ (σ i)) = c i then 0 else 1) := by
      by_cases h : c (σ (σ i)) = c i <;>
        simp [B, Function.iterate_succ_apply, h]
    unfold A bad
    simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have tail : ∑ k ∈ Ico 3 (D + 1), A k ≤
      p * (∑ k ∈ Ico 3 (D + 1), B k) + (L 2 false - L 2 true) * bad := by
    calc
      _ ≤ ∑ k ∈ Ico 3 (D + 1), (p * B k + J k * bad) :=
        Finset.sum_le_sum fun k _ => lag_upper σ c hc L k
      _ = p * (∑ k ∈ Ico 3 (D + 1), B k) + (∑ k ∈ Ico 3 (D + 1), J k) * bad := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hgap hn) _
  change (∑ k ∈ Ico 1 (D + 1), A k) / p ≤ ∑ k ∈ Ico 1 (D + 1), B k
  rw [div_le_iff₀ (by exact_mod_cast hp : 0 < (p : ℚ)),
      split_lags D hD A, split_lags D hD B, ha, hb]
  linarith

/-- Uniform separation and a quadratic bound in integer layer coordinates.
    The extra third of a unit on odd layers is essential at small height. -/
lemma radius_lower (g : ℝ) (hg : 33 / 50 ≤ g) (z i j : ℤ)
    (hp : (z, i, j) ≠ ((0, 0, 0) : ℤ × ℤ × ℤ)) :
    let r := (i : ℝ)^2 + (i : ℝ) * j + (j : ℝ)^2 +
      (if z % 2 = 1 then (i : ℝ) + j + 1/3 else 0) + g * (z : ℝ)^2
    9 / 10 ≤ r ∧ (z : ℝ)^2 + (i : ℝ)^2 + (j : ℝ)^2 ≤ 3 * r := by
  intro r
  have hz := mul_le_mul_of_nonneg_right hg (sq_nonneg (z : ℝ))
  have unit (a : ℤ) (ha : a ≠ 0) : 1 ≤ (a : ℝ)^2 := by
    have hu : 1 ≤ a^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero ha)
    exact_mod_cast hu
  by_cases ho : z % 2 = 1
  · have hu := unit z (by omega)
    have hq : 0 ≤ i^2 + i*j + j^2 + i + j := by
      have hh : 0 ≤ 12 * (i^2 + i*j + j^2 + i + j) + 4 := by
        nlinarith [sq_nonneg (2*i+j+1), sq_nonneg (3*j+1)]
      omega
    have hq' : 0 ≤ (i : ℝ)^2 + (i : ℝ)*j + (j : ℝ)^2 + i + j := by
      exact_mod_cast hq
    unfold r
    rw [if_pos ho]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg ((i : ℝ) + j + 1), sq_nonneg (i : ℝ), sq_nonneg (j : ℝ)]
  · unfold r
    rw [if_neg ho]
    constructor
    · by_cases hi : i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hi
        have hne : z ≠ 0 := by intro h; exact hp (by rw [h])
        have hzz : 4 ≤ (z : ℝ)^2 := by
          have hd : 4 ≤ z^2 := by
            rcases (show z ≤ -2 ∨ 2 ≤ z by omega) with h | h <;> nlinarith
          exact_mod_cast hd
        push_cast
        nlinarith
      · have hb : 1 ≤ i^2 + i*j + j^2 := by
          have hpos : 0 < i^2 + j^2 := by
            by_cases h : i = 0
            · have hj : j ≠ 0 := fun h' => hi ⟨h, h'⟩
              exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hj)
            · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
          refine Int.add_one_le_of_lt (a := 0) ?_
          nlinarith [sq_nonneg (i+j)]
        have hb' : 1 ≤ (i : ℝ)^2 + (i : ℝ)*j + (j : ℝ)^2 := by exact_mod_cast hb
        nlinarith [sq_nonneg (z : ℝ)]
    · nlinarith [sq_nonneg ((i : ℝ) + j), sq_nonneg (i : ℝ), sq_nonneg (j : ℝ),
        sq_nonneg (z : ℝ)]

lemma summable_coord : Summable (fun z : ℤ => (1 + (z : ℝ)^2)⁻¹) := by
  have hn : Summable (fun n : ℕ => (1 + (n : ℝ)^2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have ht := (summable_nat_add_iff 1).mpr hs
    refine ht.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hn

lemma summable_cube (r : ℤ × ℤ × ℤ → ℝ) (h0 : r (0, 0, 0) = 0)
    (hr : ∀ p : ℤ × ℤ × ℤ, p ≠ (0, 0, 0) →
      9 / 10 ≤ r p ∧ (p.1 : ℝ)^2 + (p.2.1 : ℝ)^2 + (p.2.2 : ℝ)^2 ≤ 3 * r p) :
    Summable (fun p => (r p ^ 3)⁻¹) := by
  let f (z : ℤ) := (1 + (z : ℝ) ^ 2)⁻¹
  have hf : 0 ≤ f := fun _ => by unfold f; positivity
  have hh : Summable (fun p : ℤ × ℤ × ℤ => f p.1 * (f p.2.1 * f p.2.2)) :=
    summable_coord.mul_of_nonneg (summable_coord.mul_of_nonneg summable_coord hf hf)
      hf (fun p => mul_nonneg (hf p.1) (hf p.2))
  refine (hh.mul_left 125).of_nonneg_of_le ?_ ?_
  · intro p
    have hn : 0 ≤ r p := by
      by_cases h : p = (0, 0, 0)
      · rw [h, h0]
      · linarith [(hr p h).1]
    positivity
  intro p
  by_cases h : p = (0, 0, 0)
  · rw [h, h0]
    norm_num [f]
  obtain ⟨hl, hu⟩ := hr p h
  have hp : 0 < r p := by linarith
  have h₁ : 1 + (p.1 : ℝ) ^ 2 ≤ 5 * r p := by
    linarith [sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
  have h₂ : 1 + (p.2.1 : ℝ) ^ 2 ≤ 5 * r p := by
    linarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
  have h₃ : 1 + (p.2.2 : ℝ) ^ 2 ≤ 5 * r p := by
    linarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ)]
  unfold f
  rw [← mul_inv, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀
    (by positivity) (by positivity), one_mul]
  have hprod := mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity))
    (by positivity) (by positivity)
  exact hprod.trans_eq (by ring)

/-- Every retained half-bond is nonnegative. At any allowed trial scale the
    binding of a finite panel is bounded by the optimized complete sum. -/
lemma panel_bound (r : ℤ × ℤ × ℤ → ℝ) (h0 : r (0, 0, 0) = 0)
    (hr : ∀ p : ℤ × ℤ × ℤ, p ≠ (0, 0, 0) →
      9 / 10 ≤ r p ∧ (p.1 : ℝ)^2 + (p.2.1 : ℝ)^2 + (p.2.2 : ℝ)^2 ≤ 3 * r p)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 6/5) (S : Finset (ℤ × ℤ × ℤ)) :
    ∑ p ∈ S, (a * (r p ^ 3)⁻¹ - a ^ 2 / 2 * (r p ^ 6)⁻¹) ≤
      (∑' p, (r p ^ 3)⁻¹) ^ 2 / (2 * ∑' p, (r p ^ 6)⁻¹) := by
  have h₃ := summable_cube r h0 hr
  have hb (p : ℤ × ℤ × ℤ) : 0 ≤ (r p ^ 3)⁻¹ ∧ (r p ^ 3)⁻¹ ≤ 5/3 := by
    by_cases h : p = (0, 0, 0)
    · rw [h, h0]; norm_num
    have hl := (hr p h).1
    have hp : 0 < r p := by linarith
    refine ⟨by positivity, ?_⟩
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/10) hl 3]
  have hs (p : ℤ × ℤ × ℤ) : (r p ^ 6)⁻¹ = ((r p ^ 3)⁻¹)^2 := by
    rw [inv_pow, ← pow_mul]
  have h₆ : Summable (fun p => (r p ^ 6)⁻¹) := by
    refine (h₃.mul_left (5/3)).of_nonneg_of_le (fun p => by rw [hs]; positivity) fun p => ?_
    rw [hs, sq]
    exact mul_le_mul_of_nonneg_right (hb p).2 (hb p).1
  have hn (p : ℤ × ℤ × ℤ) : 0 ≤ a * (r p ^ 3)⁻¹ - a ^ 2 / 2 * (r p ^ 6)⁻¹ := by
    rw [hs]
    have hx : a * (r p ^ 3)⁻¹ ≤ 2 :=
      (mul_le_mul ha' (hb p).2 (hb p).1 (by norm_num)).trans (by norm_num)
    nlinarith [mul_nonneg (mul_nonneg ha (hb p).1) (sub_nonneg.mpr hx)]
  have hv : 0 < ∑' p, (r p ^ 6)⁻¹ := by
    refine h₆.tsum_pos (fun p => by rw [hs]; positivity) (0, 1, 0) ?_
    have hp : 0 < r (0, 1, 0) := by linarith [(hr (0, 1, 0) (by decide)).1]
    positivity
  have hle := ((h₃.mul_left a).sub (h₆.mul_left (a ^ 2 / 2))).sum_le_tsum S
    (fun p _ => hn p)
  rw [Summable.tsum_sub (h₃.mul_left a) (h₆.mul_left (a ^ 2 / 2)), tsum_mul_left, tsum_mul_left] at hle
  exact hle.trans (scaled_score hv)

/-- Enumerate both HCP cosets by an integer layer, including negative layers. -/
lemma lattice_layers (g : ℝ) (hg : 0 < g) (r : ℤ × ℤ × ℤ → ℝ)
    (hr : ∀ z i j : ℤ, r (z, i, j) =
      (i : ℝ)^2 + (i : ℝ)*j + (j : ℝ)^2 +
        (if z % 2 = 1 then (i : ℝ) + j + 1/3 else 0) + g * (z : ℝ)^2)
    (s : ℕ) (hs : 0 < s) :
    latticeSum ((2 * s : ℕ) : ℝ) (2 * Real.sqrt g) = ∑' p, (r p ^ s)⁻¹ := by
  let e : ((ℤ × ℤ × ℤ) × Bool) ≃ (ℤ × ℤ × ℤ) :=
    { toFun := fun q => (2 * q.1.2.2 + (if q.2 then 1 else 0), q.1.1, q.1.2.1)
      invFun := fun p => ((p.2.1, p.2.2, p.1 / 2), decide (p.1 % 2 = 1))
      left_inv := by
        rintro ⟨⟨i, j, k⟩, t⟩
        cases t <;> simp
        omega
      right_inv := by
        rintro ⟨z, i, j⟩
        simp
        split <;> omega }
  have hn (q : (ℤ × ℤ × ℤ) × Bool) :
      ‖hcpPoint (2 * Real.sqrt g) q.1 q.2‖ ^ 2 = r (e q) := by
    rcases q with ⟨⟨i,j,k⟩,t⟩
    change ‖hcpPoint (2 * Real.sqrt g) (i,j,k) t‖ ^ 2 =
      r (2*k + (if t then 1 else 0), i, j)
    rw [hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h₃ : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    have hg' := Real.sq_sqrt hg.le
    have ho : (2 * k + 1) % 2 = 1 := by omega
    simp only [Real.norm_eq_abs, sq_abs]
    cases t <;> simp [hcpPoint, ho] <;>
      field_simp [hne] <;> rw [h₃, hg'] <;> ring
  unfold latticeSum
  rw [← e.tsum_eq]
  refine tsum_congr fun q => ?_
  by_cases h : q = ((0, 0, 0), false)
  · subst q
    change (if ((0, 0, 0), false) = ((0, 0, 0), false) then (0 : ℝ) else _) =
      (r (0, 0, 0) ^ s)⁻¹
    simp [hr, hs.ne']
  · rw [if_neg h, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, pow_mul, hn]

lemma pair_layers (D : ℕ) (f : ℤ → ℝ) (hf : ∀ z, f (-z) = f z) :
    ∃ Z : Finset ℤ, ∑ z ∈ Z, f z = f 0 + 2 * ∑ k ∈ Ico 1 (D + 1), f k := by
  let V := Ico 1 (D + 1)
  let A := V.image (fun k : ℕ => (k : ℤ))
  let B := V.image (fun k : ℕ => -(k : ℤ))
  have ha (z : ℤ) (hz : z ∈ A) : 0 < z := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have := (mem_Ico.mp hk).1
    omega
  have hb (z : ℤ) (hz : z ∈ B) : z < 0 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have := (mem_Ico.mp hk).1
    omega
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun {z} hz h =>
    (ha z hz).not_gt (hb z h)
  have hn : (0 : ℤ) ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact lt_irrefl _ (ha _ h)
    · exact lt_irrefl _ (hb _ h)
  refine ⟨insert 0 (A ∪ B), ?_⟩
  rw [Finset.sum_insert hn, Finset.sum_union hdis, two_mul]
  unfold A B
  rw [Finset.sum_image (by intro i _ j _ h; simpa using h),
      Finset.sum_image (by intro i _ j _ h; simpa using h)]
  simp only [hf, V]

/-- Lift the alternating rational panel to the two-coset infinite sum. -/
lemma alternating_panel (g a : ℚ) (hg : 33/50 ≤ g) (ha : 0 ≤ a) (ha' : a ≤ 6/5)
    (S : Finset (ℤ × ℤ)) (D : ℕ) :
    let L (k : ℕ) (b : Bool) := ∑ u ∈ S,
      let i := (u.1 : ℚ)
      let j := (u.2 : ℚ)
      let r := i^2 + i*j + j^2 + (if b then i+j+1/3 else 0) + g * (k : ℚ)^2
      a * (r^3)⁻¹ - a^2/2 * (r^6)⁻¹
    ∃ γ : ℝ, 0 < γ ∧
      ((L 0 false + 2 * ∑ k ∈ Ico 1 (D + 1), L k (decide (k % 2 = 1)) : ℚ) : ℝ) ≤
        latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ) := by
  intro L
  have hgr : (33/50 : ℝ) ≤ (g : ℝ) := by
    simpa using (show ((33/50 : ℚ) : ℝ) ≤ (g : ℝ) from Rat.cast_le.mpr hg)
  have hgp : 0 < (g : ℝ) := by linarith
  let r (p : ℤ × ℤ × ℤ) : ℝ :=
    (p.2.1 : ℝ)^2 + (p.2.1 : ℝ)*p.2.2 + (p.2.2 : ℝ)^2 +
      (if p.1 % 2 = 1 then (p.2.1 : ℝ) + p.2.2 + 1/3 else 0) + (g : ℝ) * (p.1 : ℝ)^2
  let F (p : ℤ × ℤ × ℤ) := (a : ℝ) * (r p ^ 3)⁻¹ - (a : ℝ)^2/2 * (r p ^ 6)⁻¹
  let B (z : ℤ) := ∑ u ∈ S, F (z, u)
  have hB (z : ℤ) : B (-z) = B z := by simp [B, F, r, Int.neg_emod_two]
  have hL (k : ℕ) : B k = (L k (decide (k % 2 = 1)) : ℝ) := by
    have hk : (k : ℤ) % 2 = 1 ↔ k % 2 = 1 := by omega
    unfold B L
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : k % 2 = 1 <;> simp [F, r, hk, h]
  obtain ⟨Z, hZ⟩ := pair_layers D B hB
  have hS : ∑ p ∈ Z ×ˢ S, F p =
      ((L 0 false + 2 * ∑ k ∈ Ico 1 (D + 1), L k (decide (k % 2 = 1)) : ℚ) : ℝ) := by
    rw [Finset.sum_product]
    change ∑ z ∈ Z, B z = _
    rw [hZ]
    have hz : B 0 = (L 0 false : ℝ) := by simpa using hL 0
    simp only [hz, hL, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum]
  have h₃ := lattice_layers (g : ℝ) hgp r (fun _ _ _ => rfl) 3 (by decide)
  have h₆ := lattice_layers (g : ℝ) hgp r (fun _ _ _ => rfl) 6 (by decide)
  norm_num at h₃ h₆
  refine ⟨2 * Real.sqrt g, by positivity, ?_⟩
  rw [← hS, h₃, h₆]
  exact panel_bound r (by norm_num [r]) (fun p hp => radius_lower g hgr _ _ _ hp)
    a (by exact_mod_cast ha)
    (by simpa using (show (a : ℝ) ≤ ((6/5 : ℚ) : ℝ) from Rat.cast_le.mpr ha')) _

lemma grid_bound (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {n : ℕ} (x : Fin n → Fin 3 → ℚ) (hx : Function.Injective x) (ε : ℚ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧
      -energy (fun i => (WithLp.toLp 2 (fun j => (x i j : ℝ)) : E3)) ≤
        n * (latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ) + (ε : ℝ)) := by
  let V := (univ : Finset (Fin n)).biUnion fun i => univ.image fun j => x j - x i
  obtain ⟨W, hw, T, g, a, hg, hg', ha, ha', M, D, p, hm, hd, hp, σ, c, hc, h⟩ :=
    h₁ V ε hε
  let S := (Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)
  let L (k : ℕ) (b : Bool) : ℚ := ∑ u ∈ S,
    let i := (u.1 : ℚ)
    let j := (u.2 : ℚ)
    let r := i^2 + i*j + j^2 + (if b then i+j+1/3 else 0) + g * (k : ℚ)^2
    a * (r^3)⁻¹ - a^2/2 * (r^6)⁻¹
  let F (z : Fin 3 → ℚ) := let s := ∑ i, z i ^ 2
    (s ^ 3)⁻¹ - (s ^ 6)⁻¹ / 2
  let B := L 0 false + 2 *
    ((∑ k ∈ Ico 1 (D + 1), ∑ i, L k (decide (c (σ^[k] i) ≠ c i))) / (p : ℚ))
  have h0 := hw (Finset.mem_insert_self 0 V)
  have incl (i j : Fin n) : x j - x i ∈ W :=
    hw (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i, mem_univ _, Finset.mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩))
  have row := sum_window x hx F (B + ε) W h0 incl T h
  have ub : B ≤ L 0 false + 2 * ∑ k ∈ Ico 1 (D + 1), L k (decide (k % 2 = 1)) := by
    have hg₁ := h₂ g a hg hg' ha ha' M hm
    have hg₂ := h₃ g a hg hg' ha ha' M D hm hd
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (stacking_bound hp hd σ c hc L (hg₂.trans hg₁)) (by norm_num)) _
  obtain ⟨γ, hγ, hal⟩ := alternating_panel g a hg (by linarith) ha' S D
  refine ⟨γ, hγ, ?_⟩
  have realrow :
      ((∑ i, ∑ j, F (x j - x i) : ℚ) : ℝ) ≤ (n : ℝ) * ((B : ℝ) + (ε : ℝ)) := by
    rw [← Rat.cast_add, ← Rat.cast_natCast, ← Rat.cast_mul]
    exact Rat.cast_le.mpr row
  have hb : (B : ℝ) ≤ latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ) :=
    (Rat.cast_le.mpr ub).trans hal
  rw [← grid_binding x]
  exact realrow.trans (mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity))

/-- One strict improvement absorbs both approximation errors. There is
    no need to know that the HCP optimum is attained. -/
lemma finite_witness (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {n : ℕ} (hn : 0 < n) (x : Fin n → E3) (hx : Function.Injective x) :
    ∃ γ : ℝ, 0 < γ ∧ -energy x < n * (latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ)) := by
  obtain ⟨y, hy, hgain⟩ := double_improves hn x hx
  have hm : 0 < ((n + n : ℕ) : ℝ) + 1 := by positivity
  obtain ⟨ε, hε, hb⟩ := exists_rat_btwn (div_pos (sub_pos.mpr hgain) hm)
  rw [lt_div_iff₀ hm] at hb
  obtain ⟨z, hz, hz'⟩ := grid_approx y hy ε hε
  obtain ⟨γ, hγ, hu⟩ := grid_bound h₁ h₂ h₃ z hz ε (by exact_mod_cast hε)
  refine ⟨γ, hγ, ?_⟩
  rw [Nat.cast_add] at hb hu
  linarith only [hb, hz', hu]

theorem main : H1 → H2 → H3 → OMA.R_lennard_jones_space_ground_state_hcp_R4.H2 := by
  intro h₁ h₂ h₃ n hn x hx he
  obtain ⟨γ, hγ, hlt⟩ := finite_witness h₁ h₂ h₃ (by omega : 0 < n) x hx
  refine ⟨γ, hγ, ?_⟩
  simp only [energy, Finset.sum_sub_distrib, ← Finset.mul_sum, he] at hlt
  linarith

end OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1
