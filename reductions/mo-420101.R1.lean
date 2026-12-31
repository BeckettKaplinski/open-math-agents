import OMAStatements.S_mo_420101

-- Reduction mo-420101.R1 of A conjecture about homotopy $S^1\times B^3$'s
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_420101_R1

open OMA.S_mo_420101 Set Filter
open scoped Manifold ContDiff Topology unitInterval

universe u

/- We use the co-core description in Hartman's edit to MathOverflow 420101.
The marked circle is in the straight part of the tube wall. In product coordinates
upstairs it winds k times over the meridian. We test only the lift from the
next point on this circle, then use the order of lifted angles to separate
the entire orbit of a ball. This does not require a fibration of the quotient. -/

section
variable {Y : Type u} {e : Y → Circle × E 3}

lemma choose_point (hr : range e = StandardS1B3Set)
    (z : Circle) (v : E 3) (hv : ‖v‖ ≤ 1) : ∃ y, e y = (z, v) := by
  change (z, v) ∈ range e
  rw [hr]
  exact hv

lemma ball_bound (hr : range e = StandardS1B3Set) (y : Y) : ‖(e y).2‖ ≤ 1 := by
  have h : e y ∈ range e := mem_range_self y
  rw [hr] at h
  exact h

variable [TopologicalSpace Y]

-- Follow a backward angular ray in the target, keeping the ball coordinate fixed.
-- Its inverse height eventually becomes negative, since the displacement is bounded.
-- It cannot vanish on this ray, by the strict inequality on the zero slice.
lemma positive_advance [CompactSpace Y] (he : Topology.IsEmbedding e)
    (hr : range e = StandardS1B3Set) (a : Y ≃ₜ Y) (d : Y → ℝ)
    (hd : Continuous d) (hl : ∀ y, (e (a y)).1 = (e y).1 * Circle.exp (d y))
    (hp : ∀ y, (e y).1 = 1 → 0 < d y) (y : Y) (t : ℝ)
    (ht : 0 ≤ t) (hy : (e y).1 = Circle.exp t) : 0 < t + d y := by
  by_contra! h
  have h0 : (e (a y)).1 = Circle.exp (t + d y) := by rw [hl, hy, Circle.exp_add]
  choose w hw using fun s : ℝ => choose_point hr (Circle.exp s) _ (ball_bound hr (a y))
  have cw : Continuous w := he.continuous_iff.mpr (by
    change Continuous (fun s => e (w s))
    simp_rw [hw]
    fun_prop)
  have hw0 : a.symm (w (t + d y)) = y := by
    have hw' : w (t + d y) = a y := he.injective (by rw [hw, ← h0])
    rw [hw', a.symm_apply_apply]
  let F := fun s : ℝ => s - d (a.symm (w s))
  have cF : Continuous F := continuous_id.sub (hd.comp (a.symm.continuous.comp cw))
  obtain ⟨L, hL⟩ := isCompact_univ.bddBelow_image hd.continuousOn
  have hL' : F (min L (t + d y)) ≤ 0 := by
    apply sub_nonpos.mpr
    exact (min_le_left _ _).trans (hL (mem_image_of_mem _ (mem_univ _)))
  have hR : 0 ≤ F (t + d y) := by dsimp [F]; rw [hw0]; linarith
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (min_le_right L (t + d y))
    cF.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hL', hR⟩)
  have hds : s = d (a.symm (w s)) := sub_eq_zero.mp hz
  have hone : (e (a.symm (w s))).1 = 1 := by
    have hx := hl (a.symm (w s))
    rw [a.apply_symm_apply, hw, ← hds] at hx
    exact mul_right_cancel (hx.symm.trans (one_mul _).symm)
  exact (hp _ hone).not_ge (hds ▸ hs.2.trans h)

-- Deform the product onto the marked circle by straight lines in the closed ball.
lemma radial (he : Topology.IsEmbedding e) (hr : range e = StandardS1B3Set)
    {q : E 3} (hq : ‖q‖ ≤ 1) :
    ∃ R : I × Y → Y, Continuous R ∧
      (∀ y, (e (R (0, y))).2 = q) ∧ (∀ y, R (1, y) = y) ∧
      (∀ t y, (e (R (t, y))).1 = (e y).1) ∧
      (∀ t y, (e y).2 = q → R (t, y) = y) ∧
      ∀ t y, (e (R (t, y))).2 = (1 - (t : ℝ)) • q + (t : ℝ) • (e y).2 := by
  let b : I × Y → E 3 := fun x => (1 - (x.1 : ℝ)) • q + (x.1 : ℝ) • (e x.2).2
  have hb (x : I × Y) : ‖b x‖ ≤ 1 := by
    have h := norm_add_le ((1 - (x.1 : ℝ)) • q) ((x.1 : ℝ) • (e x.2).2)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr x.1.2.2),
      Real.norm_of_nonneg x.1.2.1] at h
    unfold b
    exact h.trans (by
      nlinarith [x.1.2.1, x.1.2.2, ball_bound hr x.2])
  choose R hR using fun x : I × Y => choose_point hr (e x.2).1 (b x) (hb x)
  refine ⟨R, he.continuous_iff.mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun x => e (R x))
    simp_rw [hR]
    have ce := he.continuous
    unfold b
    fun_prop
  · intro y
    simp [hR, b]
  · intro y
    apply he.injective
    simp [hR, b]
  · intros
    rw [hR]
  · intro t y hy
    apply he.injective
    rw [hR]
    apply Prod.ext
    · rfl
    · simp [b, hy, ← add_smul]
  · intro t y
    rw [hR]

-- Lift the quotient of the two circle coordinates, starting with the known rotation.
lemma angular_lift (he : Topology.IsEmbedding e) (hr : range e = StandardS1B3Set)
    (a : Y ≃ₜ Y) {q : E 3} (hq : ‖q‖ ≤ 1) (r : ℝ)
    (ha : ∀ y, (e y).2 = q → (e (a y)).1 = (e y).1 * Circle.exp r) :
    ∃ d : Y → ℝ, Continuous d ∧
      (∀ y, (e (a y)).1 = (e y).1 * Circle.exp (d y)) ∧
      (∀ y, (e y).2 = q → d y = r) := by
  obtain ⟨R, cR, h0, h1, _, hqR, _⟩ := radial he hr hq
  let H : C(I × Y, Circle) := ⟨fun x => (e (a (R x))).1 / (e (R x)).1, by
    have ce := he.continuous
    fun_prop⟩
  let f : C(Y, ℝ) := ⟨fun _ => r, continuous_const⟩
  have h (y : Y) (hy : (e y).2 = q) : (e (a y)).1 / (e y).1 = Circle.exp r := by
    rw [ha y hy, mul_div_cancel_left]
  have hH : ∀ y, H (0, y) = Circle.exp (f y) := fun y => h _ (h0 y)
  let L := Circle.isCoveringMap_exp.liftHomotopy H f hH
  have hl (x : I × Y) : Circle.exp (L x) = (e (a (R x))).1 / (e (R x)).1 :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f hH) x
  refine ⟨fun y => L (1, y), by fun_prop, ?_, ?_⟩
  · intro y
    rw [hl, h1, mul_div_cancel]
  · intro y hy
    have hc : Continuous (fun t : I => L (t, y)) := by fun_prop
    have heq : Circle.exp ∘ (fun t : I => L (t, y)) = Circle.exp ∘ (fun _ : I => r) := by
      funext t
      simp only [Function.comp_apply, hl, hqR t y hy, h y hy]
    exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq 0
      (Circle.isCoveringMap_exp.liftHomotopy_zero H f hH y)) 1

lemma full_turn {s : ℝ} (hs : 0 < s) (he : Circle.exp s = 1) :
    2 * Real.pi ≤ s := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp he
  have hmpos : (0 : ℝ) < m := by
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  rw [hm]
  exact le_mul_of_one_le_left (by positivity) hm1

lemma primitive_rotation {k : ℕ} (hk : 1 < k) :
    let w := Circle.exp (2 * Real.pi / k)
    w ^ k = 1 ∧ ∀ n : ℕ, n < k → w ^ n = 1 → n = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have heq : (k : ℝ) * (2 * Real.pi / k) = 2 * Real.pi := by field_simp
  dsimp only
  constructor
  · rw [← Circle.exp_nsmul, nsmul_eq_mul, heq, Circle.exp_two_pi]
  intro n hn h
  by_contra hn'
  rw [← Circle.exp_nsmul, nsmul_eq_mul] at h
  have hlt := mul_lt_mul_of_pos_right (show (n : ℝ) < k by exact_mod_cast hn)
    (show 0 < 2 * Real.pi / k by positivity)
  rw [heq] at hlt
  exact (full_turn (by positivity) h).not_gt hlt

lemma cyclic_step {k : ℕ} [NeZero k] (j : ZMod k)
    (h : ∀ n : ℕ, n < k → n • j = 0 → n = 0) (g : ZMod k) :
    ∃ n < k, n • j = g := by
  have h0 (x : ZMod k) (hx : x * j = 0) : x = 0 := by
    have hv := h x.val x.val_lt (by rwa [nsmul_eq_mul, ZMod.natCast_zmod_val])
    rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]
  have hi : Function.Injective (fun x : ZMod k => x * j) := by
    intro x y hxy
    exact sub_eq_zero.mp (h0 _ (by rw [sub_mul, sub_eq_zero]; exact hxy))
  obtain ⟨x, rfl⟩ := Finite.surjective_of_injective hi g
  exact ⟨x.val, x.val_lt, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]⟩

lemma angle_sum {Y : Type u} {e : Y → Circle × E 3} (a : Y → Y) (d : Y → ℝ)
    (hl : ∀ y, (e (a y)).1 = (e y).1 * Circle.exp (d y)) (y : Y) (n : ℕ) :
    (e (a^[n] y)).1 = (e y).1 * Circle.exp (∑ i ∈ Finset.range n, d (a^[i] y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hl, ih, Finset.sum_range_succ, Circle.exp_add, mul_assoc]

-- Every orbit makes one turn. Compare its sum with the sum on the marked circle.
lemma period_sum (he : Topology.IsEmbedding e) (hr : range e = StandardS1B3Set)
    {q : E 3} (hq : ‖q‖ ≤ 1) {k : ℕ} (hk : 1 < k) (a : Y ≃ₜ Y)
    (hper : ∀ y, a^[k] y = y) (ha : ∀ y, (e y).2 = q → (e (a y)).2 = q)
    (d : Y → ℝ) (hd : Continuous d)
    (hl : ∀ y, (e (a y)).1 = (e y).1 * Circle.exp (d y))
    (hm : ∀ y, (e y).2 = q → d y = 2 * Real.pi / k) (y : Y) :
    ∑ i ∈ Finset.range k, d (a^[i] y) = 2 * Real.pi := by
  obtain ⟨R, cR, h0, h1, _, _⟩ := radial he hr hq
  let S := fun z : Y => ∑ i ∈ Finset.range k, d (a^[i] z)
  have cS : Continuous S := continuous_finsetSum _ fun i _ => hd.comp (a.continuous.iterate i)
  have hp (z : Y) : Circle.exp (S z) = 1 := by
    have h := angle_sum a d hl z k
    rw [hper] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hq' (i : ℕ) : (e (a^[i] (R (0, y)))).2 = q := by
    induction i with
    | zero => exact h0 y
    | succ i ih => rw [Function.iterate_succ_apply']; exact ha _ ih
  have hstart : S (R (0, y)) = 2 * Real.pi := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    unfold S
    simp_rw [fun i => hm _ (hq' i)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hc : Continuous (fun t : I => S (R (t, y))) := by fun_prop
  have heq : Circle.exp ∘ (fun t : I => S (R (t, y))) =
      Circle.exp ∘ (fun _ : I => 2 * Real.pi) := by
    funext t
    simp only [Function.comp_apply, hp, Circle.exp_two_pi]
  have hf := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq 0 hstart) 1
  simpa only [h1] using hf

-- A sign change on the slice would give an intersection with the next sheet.
lemma positive_slice (he : Topology.IsEmbedding e) (hr : range e = StandardS1B3Set)
    {q : E 3} (hq : ‖q‖ ≤ 1) (a : Y ≃ₜ Y) (d : Y → ℝ) (hd : Continuous d)
    (hl : ∀ y, (e (a y)).1 = (e y).1 * Circle.exp (d y))
    (hm : ∀ y, (e y).2 = q → 0 < d y)
    (hsep : ∀ y, (e y).1 = 1 → (e (a y)).1 ≠ 1)
    (y : Y) (hy : (e y).1 = 1) : 0 < d y := by
  obtain ⟨R, cR, h0, h1, hfst, _⟩ := radial he hr hq
  by_contra! h
  have hc : Continuous (fun t : I => d (R (t, y))) := by fun_prop
  have hR : d (R (1, y)) ≤ 0 := by rwa [h1]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show (0 : I) ≤ 1 from zero_le_one)
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hR, (hm _ (h0 y)).le⟩)
  apply hsep _ ((hfst t y).trans hy)
  change d (R (t, y)) = 0 at ht
  rw [hl, ht, Circle.exp_zero, hfst, hy, one_mul]

lemma positive_sum [CompactSpace Y] (he : Topology.IsEmbedding e)
    (hr : range e = StandardS1B3Set) (a : Y ≃ₜ Y) (d : Y → ℝ)
    (hd : Continuous d) (hl : ∀ y, (e (a y)).1 = (e y).1 * Circle.exp (d y))
    (hp : ∀ y, (e y).1 = 1 → 0 < d y) (y : Y) (hy : (e y).1 = 1)
    (n : ℕ) (hn : n ≠ 0) : 0 < ∑ i ∈ Finset.range n, d (a^[i] y) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply positive_advance he hr a d hd hl hp
    · by_cases h : n = 0
      · simp [h]
      · exact (ih h).le
    · rw [angle_sum a d hl y n, hy, one_mul]

-- A first return before k steps would split one turn into two positive parts,
-- with the first already an integral number of turns.
lemma slice_injective [CompactSpace Y] {X : Type u} (p : Y → X)
    (he : Topology.IsEmbedding e) (hr : range e = StandardS1B3Set)
    {k : ℕ} (hk : 1 < k) (a : Y ≃ₜ Y) (q : E 3)
    (horb : ∀ y z, p y = p z → ∃ i < k, a^[i] y = z)
    (hper : ∀ y, a^[k] y = y) (hq : ‖q‖ ≤ 1)
    (ha : ∀ y, (e y).2 = q →
      (e (a y)).2 = q ∧ (e (a y)).1 = (e y).1 * Circle.exp (2 * Real.pi / k))
    (hsep : ∀ y, (e y).1 = 1 → (e (a y)).1 ≠ 1) :
    InjOn p {y | (e y).1 = 1} := by
  obtain ⟨d, hd, hl, hm⟩ := angular_lift he hr a hq (2 * Real.pi / k) (fun y h => (ha y h).2)
  have hpos := positive_slice he hr hq a d hd hl (fun y h => by rw [hm y h]; positivity) hsep
  have hsum := positive_sum he hr a d hd hl hpos
  intro y hy z hz h
  change (e y).1 = 1 at hy
  change (e z).1 = 1 at hz
  obtain ⟨n, hn, rfl⟩ := horb y z h
  by_cases h0 : n = 0
  · simp [h0]
  have hleft := hsum y hy n h0
  have hright := hsum _ hz (k - n) (by omega)
  have hwhole := period_sum he hr hq hk a hper (fun w hw => (ha w hw).1) d hd hl hm y
  have hsplit := Finset.sum_range_add (fun i => d (a^[i] y)) n (k - n)
  rw [Nat.add_sub_of_le hn.le, hwhole] at hsplit
  have htail : (∑ i ∈ Finset.range (k - n), d (a^[n+i] y)) =
      ∑ i ∈ Finset.range (k - n), d (a^[i] (a^[n] y)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm n i, Function.iterate_add_apply]
  rw [htail] at hsplit
  rw [angle_sum a d hl, hy, one_mul] at hz
  exfalso
  linarith [full_turn hleft hz]

lemma adjacent_slice {X : Type u} (p : Y → X) (he : Topology.IsEmbedding e)
    (hr : range e = StandardS1B3Set) {q : E 3} (hq : ‖q‖ ≤ 1) {w : Circle}
    (a : Y ≃ₜ Y) (hfix : ∀ y, p (a y) = p y)
    (ha : ∀ y, (e y).2 = q → (e (a y)).2 = q ∧ (e (a y)).1 = (e y).1 * w)
    (hpath : ∀ (v : E 3) (g l : I → Y), Continuous g → Continuous l →
        (∀ t, e (g t) = (1, (1 - (t : ℝ)) • q + (t : ℝ) • v)) →
        e (l 0) = (w, q) → (∀ t, p (l t) = p (g t)) → (e (l 1)).1 ≠ 1)
    (y : Y) (hy : (e y).1 = 1) : (e (a y)).1 ≠ 1 := by
  obtain ⟨R, cR, h0, h1, hfst, _, hsnd⟩ := radial he hr hq
  let g : I → Y := fun t => R (t, y)
  have cg : Continuous g := by unfold g; fun_prop
  have hm := ha _ (h0 y)
  have hw : e (a (g 0)) = (w, q) := Prod.ext
    (hm.2.trans (by rw [hfst, hy, one_mul])) hm.1
  have h := hpath (e y).2 g (a ∘ g) cg (a.continuous.comp cg)
    (fun t => Prod.ext ((hfst t y).trans hy) (hsnd t y)) hw (fun t => hfix _)
  simpa only [g, Function.comp_apply, h1] using h

variable {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  {p : Y → X}

-- Identify the element rotating the marked circle by one step. Uniqueness of
-- lifts determines its restriction to the whole circle, hence its exact order.
lemma marked_generator {k : ℕ} (hk : 1 < k)
    (hp : IsSmoothCyclicCover k p) (he : Topology.IsEmbedding e)
    (hr : range e = StandardS1B3Set) {q : E 3} (hq : ‖q‖ ≤ 1)
    {b : X → E 4} (hb : Function.Injective b) (m : Circle → E 4)
    (hmark : ∀ y z, b (p y) = m z ↔ (e y).2 = q ∧ (e y).1 ^ k = z) :
    ∃ a : Y ≃ₜ Y, (∀ y, p (a y) = p y) ∧
      (∀ y z, p y = p z → ∃ i < k, a^[i] y = z) ∧
      (∀ y, a^[k] y = y) ∧
      (∀ y, (e y).2 = q →
        (e (a y)).2 = q ∧ (e (a y)).1 = (e y).1 * Circle.exp (2 * Real.pi / k)) := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨hc, _, _, act, hid, hadd, hsm, hfix, _, htrans⟩ := hp
  let w := Circle.exp (2 * Real.pi / k)
  obtain ⟨hw, hw'⟩ := primitive_rotation hk
  choose f hf using fun z : Circle => choose_point hr z q hq
  have cf : Continuous f := he.continuous_iff.mpr (by
    change Continuous (fun z => e (f z))
    simp_rw [hf]
    fun_prop)
  have hm (z : Circle) : b (p (f z)) = m (z ^ k) :=
    (hmark _ _).mpr (by simp [hf])
  have hproj (z : Circle) : p (f (z * w)) = p (f z) := by
    apply hb
    rw [hm, hm, mul_pow, show w ^ k = 1 from hw, mul_one]
  obtain ⟨j, hj⟩ := htrans _ _ (hproj 1).symm
  let a : Y ≃ₜ Y := {
    toFun := act j
    invFun := act (-j)
    left_inv := fun y => by rw [← hadd, neg_add_cancel, hid]
    right_inv := fun y => by rw [← hadd, add_neg_cancel, hid]
    continuous_toFun := (hsm _).continuous
    continuous_invFun := (hsm _).continuous }
  have hfwd : ∀ z, a (f z) = f (z * w) := by
    have heq : p ∘ (a ∘ f) = p ∘ (fun z => f (z * w)) :=
      funext fun z => (hfix j _).trans (hproj z).symm
    exact congrFun (hc.eq_of_comp_eq (a.continuous.comp cf) (by fun_prop) heq 1 hj)
  have hiter (n : ℕ) (y : Y) : a^[n] y = act (n • j) y := by
    induction n generalizing y with
    | zero => simp [hid]
    | succ n ih => rw [Function.iterate_succ_apply, ih, succ_nsmul, hadd]; rfl
  have hrot (n : ℕ) : a^[n] (f 1) = f (w ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfwd, pow_succ]
  have hjprim (n : ℕ) (hn : n < k) (hz : n • j = 0) : n = 0 := by
    have hx := hrot n
    rw [hiter, hz, hid] at hx
    have hy := congrArg (fun y => (e y).1) hx.symm
    apply hw' n hn
    simpa only [hf] using hy
  refine ⟨a, hfix j, ?_, ?_, ?_⟩
  · intro y z hyz
    obtain ⟨g, hg⟩ := htrans y z hyz
    obtain ⟨n, hn, hng⟩ := cyclic_step j hjprim g
    exact ⟨n, hn, by rw [hiter, hng, hg]⟩
  · intro y
    rw [hiter, nsmul_eq_mul, ZMod.natCast_self, zero_mul, hid]
  · intro y hy
    have hfy : f (e y).1 = y := he.injective (by rw [hf, ← hy])
    have hh := hfwd (e y).1
    rw [hfy] at hh
    rw [hh, hf]
    exact ⟨rfl, rfl⟩

-- Near a pair of equal points use local injectivity. Near distinct projected
-- points use Hausdorff separation. Compactness then gives one common neighborhood.
lemma injective_thickening [T2Space X] (hp : IsSmoothLocalDiffeomorph p) {B : Set Y}
    (hB : IsCompact B) (hi : InjOn p B) :
    ∃ U, IsOpen U ∧ B ⊆ U ∧ InjOn p U := by
  let G : Set (Y × Y) := {w | p w.1 = p w.2 → w.1 = w.2}
  have ho : IsOpen G := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro ⟨y, z⟩ h
    by_cases heq : p y = p z
    · have h' : y = z := h heq
      subst z
      obtain ⟨U, V, s, hU, _, hy, _, _, _, hs, _, _⟩ := hp.2 y
      filter_upwards [(hU.prod hU).mem_nhds (show (y, y) ∈ U ×ˢ U from ⟨hy, hy⟩)] with w hw
      exact fun hw' => hs.injOn hw.1 hw.2 hw'
    · have ht : IsOpen {w : Y × Y | p w.1 ≠ p w.2} :=
        isOpen_ne_fun (hp.1.continuous.comp continuous_fst) (hp.1.continuous.comp continuous_snd)
      filter_upwards [ht.mem_nhds (show (y, z) ∈ _ from heq)] with w hw
      exact fun h' => (hw h').elim
  have hsub : B ×ˢ B ⊆ G := fun _ hw => fun h => hi hw.1 hw.2 h
  obtain ⟨U, V, hU, hV, hu, hv, h⟩ := generalized_tube_lemma hB hB ho hsub
  refine ⟨U ∩ V, hU.inter hV, fun y hy => ⟨hu hy, hv hy⟩, ?_⟩
  exact fun y hy z hz => h (show (y, z) ∈ U ×ˢ V from ⟨hy.1, hz.2⟩)

lemma smooth_section (hp : IsSmoothLocalDiffeomorph p) (hs : Function.Surjective p)
    (ho : IsOpenMap p) {U : Set Y} (hU : IsOpen U) (hi : InjOn p U) :
    ∃ s : X → Y, (∀ x, p (s x) = x) ∧ (∀ y ∈ U, s (p y) = y) ∧
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ s (p '' U) := by
  have pick (x : X) : ∃ y, p y = x ∧ (x ∈ p '' U → y ∈ U) := by
    by_cases hx : x ∈ p '' U
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, rfl, fun _ => hy⟩
    · obtain ⟨y, rfl⟩ := hs x
      exact ⟨y, rfl, fun h => (hx h).elim⟩
  choose s h using pick
  have hinv : ∀ y ∈ U, s (p y) = y :=
    fun y hy => hi ((h _).2 (mem_image_of_mem p hy)) hy (h _).1
  refine ⟨s, fun x => (h x).1, hinv, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨W, V, q, hW, hV, hw, hv, _, _, hl, _, hq⟩ := hp.2 y
  have hlocal : s =ᶠ[𝓝 (p y)] q := by
    filter_upwards [(ho _ (hU.inter hW)).mem_nhds
      (mem_image_of_mem p (show y ∈ U ∩ W from ⟨hy, hw⟩))] with z hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact (hinv t ht.1).trans (hl ht.2).symm
  exact ((hq.contMDiffAt (hV.mem_nhds hv)).congr_of_eventuallyEq hlocal).contMDiffWithinAt

-- The section has injective differential because projection is a smooth left inverse.
lemma section_chart (hp : IsSmoothLocalDiffeomorph p)
    (he : Topology.IsEmbedding e) (hsm : ContMDiff (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ e)
    (hi : ∀ y, Function.Injective (mfderiv (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) e y))
    {V : Set X} (hV : IsOpen V) {s : X → Y} (hs : ∀ x, p (s x) = x)
    (hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ s V) :
    ContMDiffOn (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ (e ∘ s) V ∧
    Topology.IsEmbedding (V.domRestrict (e ∘ s)) ∧
    ∀ x ∈ V, Function.Injective (mfderiv (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) (e ∘ s) x) := by
  refine ⟨fun x hx => ((hsm _).comp x (hd.contMDiffAt (hV.mem_nhds hx))).contMDiffWithinAt, ?_, ?_⟩
  · have h : p ∘ (V.domRestrict s) = (Subtype.val : V → X) := funext fun x => hs x
    have ht : Topology.IsEmbedding (p ∘ V.domRestrict s) := by
      rw [h]
      exact Topology.IsEmbedding.subtypeVal
    exact he.comp (Topology.IsEmbedding.of_comp hd.continuousOn.domRestrict hp.1.continuous ht)
  · intro x hx
    have ds := (hd.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    have hps : p ∘ s = id := funext hs
    have hinj : Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (p ∘ s) x) := by
      rw [hps, mfderiv_id]
      exact fun _ _ h => h
    rw [mfderiv_comp x ((hp.1 _).mdifferentiableAt (by simp)) ds] at hinj
    rw [mfderiv_comp x ((hsm _).mdifferentiableAt (by simp)) ds]
    intro u v h
    apply hinj
    exact congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) p (s x)) (hi _ h)

end

-- Transfer the smooth structure along the given topological embeddings.
section
variable {M L : Type u} [TopologicalSpace M] [TopologicalSpace L]
  [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) L]
  {N K : Type} [TopologicalSpace N] [TopologicalSpace K]

lemma transport_atlas [IsManifold (𝓡∂ 4) ∞ M] (h : M ≃ₜ N) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 4) N, IsManifold (𝓡∂ 4) ∞ N ∧
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ h ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ h.symm := by
  let C (x : M) := h.symm.transOpenPartialHomeomorph (chartAt (EuclideanHalfSpace 4) x)
  let cs : ChartedSpace (EuclideanHalfSpace 4) N := {
    atlas := range C
    chartAt := fun y => C (h.symm y)
    mem_chart_source := fun y => mem_chart_source _ (h.symm y)
    chart_mem_atlas := fun y => ⟨h.symm y, rfl⟩ }
  refine ⟨cs, ?_, ?_, ?_⟩
  · refine { compatible := ?_ }
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have heq : (C x).symm.trans (C y) = (chartAt (EuclideanHalfSpace 4) x).symm.trans
        (chartAt (EuclideanHalfSpace 4) y) := by
      apply OpenPartialHomeomorph.ext
      · intro v
        change chartAt _ y (h.symm (h ((chartAt _ x).symm v))) = _
        rw [h.symm_apply_apply]
        rfl
      · intro v
        change chartAt _ x (h.symm (h ((chartAt _ y).symm v))) = _
        rw [h.symm_apply_apply]
        rfl
      · ext v
        change (_ ∧ h.symm (h ((chartAt (EuclideanHalfSpace 4) x).symm v)) ∈
          (chartAt _ y).source) ↔ _
        rw [h.symm_apply_apply]
        rfl
    rw [heq]
    exact HasGroupoid.compatible (chart_mem_atlas _ x) (chart_mem_atlas _ y)
  · intro x
    refine contMDiffAt_iff.mpr ⟨h.continuous.continuousAt, ?_⟩
    have hc := (contMDiffAt_iff.mp
      (show ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ id x from contMDiff_id x)).2
    change ContDiffWithinAt ℝ ∞ (fun z => extChartAt (𝓡∂ 4) (h.symm (h x))
      (h.symm (h ((extChartAt (𝓡∂ 4) x).symm z)))) _ _
    simp only [h.symm_apply_apply]
    exact hc
  · intro y
    refine contMDiffAt_iff.mpr ⟨h.symm.continuous.continuousAt, ?_⟩
    have hc := (contMDiffAt_iff.mp
      (show ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ id (h.symm y) from contMDiff_id _)).2
    change ContDiffWithinAt ℝ ∞ (fun z => extChartAt (𝓡∂ 4) (h.symm y)
      (h.symm (h ((extChartAt (𝓡∂ 4) (h.symm y)).symm z)))) _
      (extChartAt (𝓡∂ 4) (h.symm y) (h.symm y))
    simp only [h.symm_apply_apply]
    exact hc

variable [ChartedSpace (EuclideanHalfSpace 4) N] [ChartedSpace (EuclideanHalfSpace 4) K]

lemma transfer_cover {k : ℕ} {p : L → M} (hp : IsSmoothCyclicCover k p)
    (a : M ≃ₜ N) (b : L ≃ₜ K)
    (ha : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ a)
    (hai : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ a.symm)
    (hb : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ b)
    (hbi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ b.symm) :
    IsSmoothCyclicCover k (a ∘ p ∘ b.symm) := by
  obtain ⟨hc, hs, ⟨hd, hloc⟩, act, hid, hadd, hsm, hfix, hfree, htr⟩ := hp
  refine ⟨(hc.comp_homeomorph b.symm).homeomorph_comp a,
    a.surjective.comp (hs.comp b.symm.surjective), ⟨ha.comp (hd.comp hbi), ?_⟩,
    fun i => b ∘ act i ∘ b.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨U, V, s, hu, hv, hy, hpy, hpu, hsv, hl, hr, hds⟩ := hloc (b.symm y)
    refine ⟨b.symm ⁻¹' U, a.symm ⁻¹' V, b ∘ s ∘ a.symm,
      hu.preimage b.symm.continuous, hv.preimage a.symm.continuous, hy,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mem_preimage, Function.comp_apply, Homeomorph.symm_apply_apply] using hpy
    · intro z hz
      simpa only [mem_preimage, Function.comp_apply, Homeomorph.symm_apply_apply] using hpu hz
    · intro z hz
      simpa only [mem_preimage, Function.comp_apply, Homeomorph.symm_apply_apply] using hsv hz
    · intro z hz
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [hl hz, b.apply_symm_apply]
    · intro z hz
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [hr hz, a.apply_symm_apply]
    · intro z hz
      exact ((hb _).comp z ((hds.contMDiffAt (hv.mem_nhds hz)).comp z
        (hai z))).contMDiffWithinAt
  · intro y
    simp [hid]
  · intro i j y
    simp [hadd]
  · exact fun i => hb.comp ((hsm i).comp hbi)
  · intro i y
    simp [hfix]
  · intro i y heq
    apply hfree i (b.symm y)
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using congrArg b.symm heq
  · intro y z heq
    obtain ⟨i, hi⟩ := htr (b.symm y) (b.symm z) (a.injective heq)
    exact ⟨i, by simp [hi]⟩

end

section
variable {M : Type u} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N]

lemma transfer_deriv (a : M ≃ₜ N)
    (ha : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ a)
    (hai : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ a.symm) (x : M) :
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) a x) := by
  have hid : a.symm ∘ a = id := funext a.symm_apply_apply
  have h : Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (a.symm ∘ a) x) := by
    rw [hid, mfderiv_id]
    exact fun _ _ e => e
  rw [mfderiv_comp x ((hai _).mdifferentiableAt (by simp))
    ((ha _).mdifferentiableAt (by simp))] at h
  exact fun _ _ e => h (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) a.symm (a x)) e)

lemma transfer_product (a : M ≃ₜ N)
    (ha : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ a)
    (hai : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ a.symm)
    (h : DiffeomorphicToStandardS1B3 N) : DiffeomorphicToStandardS1B3 M := by
  obtain ⟨e, hsm, he, hi, hr⟩ := h
  refine ⟨e ∘ a, hsm.comp ha, he.comp a.isEmbedding, ?_, ?_⟩
  · intro x
    rw [mfderiv_comp x ((hsm _).mdifferentiableAt (by simp))
      ((ha _).mdifferentiableAt (by simp))]
    exact (hi _).comp (transfer_deriv a ha hai x)
  · rw [range_comp, a.surjective.range_eq, image_univ, hr]

end

-- Both manifolds can be represented in Type by the ranges of the supplied
-- embeddings. Transport charts, the covering and the conclusion in both directions.
lemma transfer_goal
    (small : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X],
      Nonempty (ContinuousMap.HomotopyEquiv X StandardS1B3) →
      BecomesB4AfterTwoHandle X → HasStandardCyclicCover X → DiffeomorphicToStandardS1B3 X)
    (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (hX : Nonempty (ContinuousMap.HomotopyEquiv X StandardS1B3))
    (hh : BecomesB4AfterTwoHandle X) (hc : HasStandardCyclicCover X) :
    DiffeomorphicToStandardS1B3 X := by
  obtain ⟨U, T, ht, f, hf, ef, hfi, hfr⟩ := hh
  obtain ⟨k, hk, Y, tY, hY, sY, cY, aY, mY, p, hstd, hp⟩ := hc
  obtain ⟨g, hg, eg, hgi, hgr⟩ := hstd
  let a : X ≃ₜ range f := ef.toHomeomorph
  let b : Y ≃ₜ range g := eg.toHomeomorph
  obtain ⟨ca, ma, ha, hai⟩ := transport_atlas a
  obtain ⟨cb, mb, hb, hbi⟩ := transport_atlas b
  let _ : CompactSpace (range f) := a.compactSpace
  let _ : CompactSpace (range g) := b.compactSpace
  have hstd' : DiffeomorphicToStandardS1B3 (range g) :=
    transfer_product b.symm hbi hb ⟨g, hg, eg, hgi, hgr⟩
  have hp' := transfer_cover hp a b ha hai hb hbi
  refine transfer_product a ha hai (small (range f)
    ⟨a.symm.toHomotopyEquiv.trans hX.some⟩ ?_
    ⟨k, hk, range g, inferInstance, inferInstance, inferInstance, inferInstance,
      cb, mb, _, hstd', hp'⟩)
  refine ⟨U, T, ht, f ∘ a.symm, hf.comp hai, ef.comp a.symm.isEmbedding, ?_, ?_⟩
  · intro x
    rw [mfderiv_comp x ((hf _).mdifferentiableAt (by simp))
      ((hai _).mdifferentiableAt (by simp))]
    exact (hfi _).comp (transfer_deriv a.symm hai ha x)
  · rw [range_comp, a.symm.surjective.range_eq, image_univ, hfr]

-- Choose product coordinates upstairs marking the meridian. Lift each projected
-- radial segment from the adjacent sheet. Only its endpoint has to avoid the slice.
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X],
    Nonempty (ContinuousMap.HomotopyEquiv X StandardS1B3) →
    ∀ (U : Set (E 2 × E 2)) (T : E 2 × E 2 → E 4) (b : X → E 4),
    IsProperDiskTube U T →
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ b → Topology.IsEmbedding b →
    (∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) b x)) →
    range b = roundedExterior T →
    ∀ (k : ℕ), 1 < k →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
      [CompactSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
      (p : Y → X), DiffeomorphicToStandardS1B3 Y → IsSmoothCyclicCover k p →
    ∃ (e : Y → Circle × E 3) (q : E 3),
      ContMDiff (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ e ∧ Topology.IsEmbedding e ∧
      (∀ y, Function.Injective (mfderiv (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) e y)) ∧
      range e = StandardS1B3Set ∧
      ‖q‖ ≤ 1 ∧
      (∀ y (z : Circle), b (p y) = T (WithLp.toLp 2 ![(z : ℂ).re / 2, (z : ℂ).im / 2], 0) ↔
        (e y).2 = q ∧ (e y).1 ^ k = z) ∧
      ∀ (v : E 3) (g l : I → Y), Continuous g → Continuous l →
        (∀ t, e (g t) = (1, (1 - (t : ℝ)) • q + (t : ℝ) • v)) →
        e (l 0) = (Circle.exp (2 * Real.pi / k), q) →
        (∀ t, p (l t) = p (g t)) → (e (l 1)).1 ≠ 1

-- Local handle cancellation. The chart contains a full belt ball. On the
-- attaching circle its angular coordinate is a local kth root, so the circle
-- meets the belt sphere once and transversely.
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X],
    Nonempty (ContinuousMap.HomotopyEquiv X StandardS1B3) →
    ∀ (U : Set (E 2 × E 2)) (T : E 2 × E 2 → E 4) (b : X → E 4),
    IsProperDiskTube U T →
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ b → Topology.IsEmbedding b →
    (∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) b x)) →
    range b = roundedExterior T →
    ∀ (k : ℕ), 1 < k →
    ∀ (V : Set X) (c : X → Circle × E 3), IsOpen V →
    ContMDiffOn (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ c V →
    Topology.IsEmbedding (V.domRestrict c) →
    (∀ x ∈ V, Function.Injective (mfderiv (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) c x)) →
    (∃ W, IsOpen W ∧ c '' V = W ∩ StandardS1B3Set) →
    (∀ v ∈ UnitBall 3, (1, v) ∈ c '' V) →
    (∀ x ∈ V, ∀ z : Circle, b x = T (WithLp.toLp 2 ![(z : ℂ).re / 2, (z : ℂ).im / 2], 0) → (c x).1 ^ k = z) →
    (∃ x ∈ V, (c x).1 = 1 ∧ b x = T (WithLp.toLp 2 ![1 / 2, 0], 0)) →
    DiffeomorphicToStandardS1B3 X

theorem main : H1 → H2 → type_of% @OMA.S_mo_420101.main := by
  intro h₁ h₂
  refine transfer_goal ?_
  intro X _ _ _ _ _ _ hX hhandle hcover
  obtain ⟨U, T, ht, b, hb, heb, hdb, hrb⟩ := hhandle
  obtain ⟨k, hk, Y, tY, hY, sY, cY, aY, mY, p, hstd, hcyc⟩ := hcover
  obtain ⟨e, q, hsm, he, hi, hr, hq, hmark, hpath⟩ :=
    h₁ X hX U T b ht hb heb hdb hrb k hk Y p hstd hcyc
  obtain ⟨a, hfix, horb, hper, ha⟩ :=
    marked_generator hk hcyc he hr hq heb.injective
      (fun z => T (WithLp.toLp 2 ![(z : ℂ).re / 2, (z : ℂ).im / 2], 0)) hmark
  have hsep := adjacent_slice p he hr hq a hfix ha hpath
  obtain ⟨hc, hs, hp, _⟩ := hcyc
  have hB : IsCompact {y | (e y).1 = 1} :=
    (isClosed_eq he.continuous.fst continuous_const).isCompact
  have hslice := slice_injective p he hr hk a q horb hper hq ha hsep
  obtain ⟨D, hD, hBD, hinj⟩ := injective_thickening hp hB hslice
  obtain ⟨s, hps, hsp, hsmooth⟩ := smooth_section hp hs hc.isOpenMap hD hinj
  have hV := hc.isOpenMap _ hD
  obtain ⟨h1, h2, h3⟩ := section_chart hp he hsm hi hV hps hsmooth
  refine h₂ X hX U T b ht hb heb hdb hrb k hk _ (e ∘ s) hV h1 h2 h3 ?_ ?_ ?_ ?_
  · obtain ⟨W, hW, hpre⟩ := he.isInducing.isOpen_iff.mp hD
    have himg : (e ∘ s) '' (p '' D) = e '' D := by
      ext w
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, by rw [Function.comp_apply, hsp _ hy]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨p y, mem_image_of_mem p hy, by rw [Function.comp_apply, hsp _ hy]⟩
    exact ⟨W, hW, by rw [himg, ← hpre, image_preimage_eq_inter_range, hr]⟩
  · intro v hv
    have hv' : ‖v‖ ≤ 1 := by simpa [UnitBall, Metric.mem_closedBall] using hv
    obtain ⟨y, hy⟩ := choose_point hr 1 v hv'
    have hyD : y ∈ D := hBD (show (e y).1 = 1 by rw [hy])
    exact ⟨p y, mem_image_of_mem p hyD, by rw [Function.comp_apply, hsp _ hyD, hy]⟩
  · intro x _ z hz
    exact ((hmark (s x) z).mp (by rwa [hps])).2
  · obtain ⟨y, hy⟩ := choose_point hr 1 q hq
    have hyD : y ∈ D := hBD (show (e y).1 = 1 by rw [hy])
    refine ⟨p y, mem_image_of_mem p hyD, by rw [Function.comp_apply, hsp _ hyD, hy], ?_⟩
    have h := (hmark y 1).mpr (by simp [hy])
    simpa using h

end OMA.R_mo_420101_R1
