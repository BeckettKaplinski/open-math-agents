import OMAReductions.R_mo_237867_R1
import Mathlib

-- Step mo-237867.R1.H1: hypothesis H1 of reduction mo-237867.R1
-- Credit: @Qwert-ly

/-!
# Axes for a geometric action on a proper CAT(0) space

Source: https://mathoverflow.net/questions/237867
Credit: @winsid96
The displacement estimates cited below are from @Aryan-Poonacha.

We follow the semisimplicity and axis arguments of Bridson and Haefliger,
II.6.10(2) and II.6.8(1). A compact fundamental set sees only finitely many
conjugates with bounded displacement. The minimum is therefore attained,
and torsion freeness excludes a fixed point.

To construct a segment, minimize the gap between two points bracketing a
prescribed distance on a shortest chain. A midpoint halves any positive gap.
The CN inequality gives uniqueness and controls the distance between midpoints.
Translating the segment gives a path with speed at most one. Minimality forces
equality over one period, and the midpoint estimate doubles this interval
indefinitely.
-/

open OMA.S_mo_237867

namespace OMA.MO237867Axis

variable {X : Type} [MetricSpace X]

private lemma splitDist [ProperSpace X] (cat : CATZero X) (x y : X) (t : ℝ)
    (ht : 0 ≤ t) (hy : t ≤ dist x y) :
    ∃ z : X, dist x z = t ∧ dist z y = dist x y - t := by
  let S : Set (X × X) := {p | dist x p.1 ≤ t ∧ dist p.2 y ≤ dist x y - t ∧
    dist x p.1 + dist p.1 p.2 + dist p.2 y ≤ dist x y}
  have closed : IsClosed S := by
    have hx : Continuous (fun p : X × X => dist x p.1) := continuous_const.dist continuous_fst
    have hy' : Continuous (fun p : X × X => dist p.2 y) := continuous_snd.dist continuous_const
    have hgap : Continuous (fun p : X × X => dist p.1 p.2) := continuous_fst.dist continuous_snd
    simp only [S, Set.ofPred_and]
    exact (isClosed_le hx continuous_const).inter
      ((isClosed_le hy' continuous_const).inter
        (isClosed_le ((hx.add hgap).add hy') continuous_const))
  have compact : IsCompact S := by
    apply ((isCompact_closedBall x t).prod
      (isCompact_closedBall y (dist x y - t))).of_isClosed_subset closed
    intro p hp
    exact ⟨Metric.mem_closedBall.mpr ((dist_comm p.1 x).le.trans hp.1),
      Metric.mem_closedBall.mpr hp.2.1⟩
  have hinit : (x, y) ∈ S := by
    change dist x x ≤ t ∧ dist y y ≤ dist x y - t ∧
      dist x x + dist x y + dist y y ≤ dist x y
    rw [dist_self, dist_self, zero_add, add_zero]
    exact ⟨ht, sub_nonneg.mpr hy, le_rfl⟩
  obtain ⟨⟨u, v⟩, hp, best⟩ := compact.exists_isMinOn ⟨(x, y), hinit⟩
    (f := fun p : X × X => dist p.1 p.2) (continuous_fst.dist continuous_snd).continuousOn
  have bound (a b : X) (ha : dist x a ≤ t) (hb : dist b y ≤ dist x y - t)
      (hab : dist x a + dist a b + dist b y ≤ dist x y) : dist u v ≤ dist a b :=
    isMinOn_iff.mp best (a, b) ⟨ha, hb, hab⟩
  change dist x u ≤ t ∧ dist v y ≤ dist x y - t ∧
    dist x u + dist u v + dist v y ≤ dist x y at hp
  obtain ⟨hu, hv, huv⟩ := hp
  have eq : u = v := by
    obtain ⟨m, hm, hm', _⟩ := cat u v
    rw [dist_comm v m] at hm'
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    have left := dist_triangle x u m
    have right := dist_triangle m v y
    rcases le_total (dist x m) t with h | h
    · have hb := bound m v h hv (by linarith only [left, hm, hm', huv])
      linarith only [hb, hm']
    · have hb := bound u m hu (by linarith only [h, left, right, hm, hm', huv])
        (by linarith only [right, hm, hm', huv])
      linarith only [hb, hm]
  subst v
  exact ⟨u, by linarith only [hu, hv, dist_triangle x u y],
    by linarith only [hu, hv, dist_triangle x u y]⟩

private lemma uniquePoint (cat : CATZero X) (x y u v : X)
    (hu : dist x u + dist u y = dist x y)
    (hx : dist x u = dist x v) (hy : dist u y = dist v y) : u = v := by
  by_contra h
  obtain ⟨m, _, _, cn⟩ := cat u v
  have h₁ := cn x
  have h₂ := cn y
  rw [← hx] at h₁
  rw [dist_comm y u, dist_comm y v, ← hy] at h₂
  have pos := sq_pos_of_pos (dist_pos.mpr h)
  have a : dist x m < dist x u := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    linarith only [h₁, pos]
  have b : dist y m < dist u y := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    linarith only [h₂, pos]
  linarith only [hu, a, b, dist_triangle_right x y m]

private lemma segment [ProperSpace X] (cat : CATZero X) (x y : X) :
    ∃ γ : ℝ → X, (∀ t, 0 ≤ t → t ≤ dist x y →
      dist x (γ t) = t ∧ dist (γ t) y = dist x y - t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ dist x y → dist (γ s) (γ t) = t - s := by
  have pick (t : ℝ) : ∃ z : X, 0 ≤ t → t ≤ dist x y →
      dist x z = t ∧ dist z y = dist x y - t := by
    by_cases h : 0 ≤ t ∧ t ≤ dist x y
    · obtain ⟨z, hz⟩ := splitDist cat x y t h.1 h.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨x, fun ha hb => (h ⟨ha, hb⟩).elim⟩
  choose γ hγ using pick
  refine ⟨γ, hγ, fun s t hs hst ht => ?_⟩
  obtain ⟨hxs, hsy⟩ := hγ s hs (hst.trans ht)
  obtain ⟨hxt, hty⟩ := hγ t (hs.trans hst) ht
  obtain ⟨z, hxz, hzt⟩ := splitDist cat x (γ t) s hs (hst.trans hxt.ge)
  have e : γ s = z := by
    apply uniquePoint cat x y
    · linarith only [hxs, hsy]
    · exact hxs.trans hxz.symm
    · linarith only [hsy, hxz, hzt, hxt, hty, dist_triangle x z y, dist_triangle z (γ t) y]
  rw [e, hzt, hxt]

private lemma cnHalf (cat : CATZero X) (x y p : X)
    (hx : dist x p ≤ dist x y / 2) (hy : dist y p ≤ dist x y / 2) (z : X) :
    dist z p ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨m, hm, hm', cn⟩ := cat x y
  have e : p = m := by
    apply uniquePoint cat x y
    · linarith only [hx, hy, dist_triangle_right x y p, dist_comm p y]
    · linarith only [hx, hy, hm, dist_triangle_right x y p]
    · rw [dist_comm p y, dist_comm m y]
      linarith only [hx, hy, hm', dist_triangle_right x y p]
  rw [e]
  exact cn z

private lemma halfBound (cat : CATZero X) (x y z p q : X)
    (hp : dist x p ≤ dist x y / 2) (hp' : dist y p ≤ dist x y / 2)
    (hq : dist x q ≤ dist x z / 2) (hq' : dist z q ≤ dist x z / 2) :
    dist p q ≤ dist y z / 2 := by
  have a := cnHalf cat x y p hp hp' q
  have b := cnHalf cat x z q hq hq' y
  rw [dist_comm q p, dist_comm q x, dist_comm q y] at a
  rw [dist_comm y x] at b
  have c : dist x q ^ 2 ≤ (dist x z / 2) ^ 2 :=
    (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).mpr hq
  apply (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).mp
  rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at c ⊢
  linarith only [a, b, c]

private lemma pathIsometry (cat : CATZero X) (a : ℝ → X) (L : ℝ) (pos : 0 < L)
    (lip : ∀ s t, s ≤ t → dist (a s) (a t) ≤ t - s)
    (step : ∀ t, L ≤ dist (a t) (a (t + L))) : Isometry a := by
  have hdouble (D : ℝ) (hd : 0 ≤ D) (h : ∀ t, D ≤ dist (a t) (a (t + D))) (t : ℝ) :
      2 * D ≤ dist (a t) (a (t + 2 * D)) := by
    have left (u : ℝ) : dist (a u) (a (u + D / 2)) ≤ D / 2 := by
      linarith only [lip u (u + D / 2) (by linarith only [hd])]
    have right (u : ℝ) : dist (a (u + D)) (a (u + D / 2)) ≤ D / 2 := by
      rw [dist_comm]
      linarith only [lip (u + D / 2) (u + D) (by linarith only [hd])]
    have back : D ≤ dist (a (t + D)) (a t) := by rw [dist_comm]; exact h t
    have fwd := h (t + D)
    have b := halfBound cat (a (t + D)) (a t) (a (t + D + D))
      (a (t + D / 2)) (a (t + D + D / 2))
      ((right t).trans (by linarith only [back]))
      ((left t).trans (by linarith only [back]))
      ((left (t + D)).trans (by linarith only [fwd]))
      ((right (t + D)).trans (by linarith only [fwd]))
    rw [show t + D + D / 2 = t + D / 2 + D by ring,
      show t + D + D = t + 2 * D by ring] at b
    linarith only [b, h (t + D / 2)]
  have powers (n : ℕ) : ∀ t, 2 ^ n * L ≤ dist (a t) (a (t + 2 ^ n * L)) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using step
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hdouble (2 ^ n * L) (by positivity) ih
  have ordered (s t : ℝ) (hst : s ≤ t) : dist (a s) (a t) = dist s t := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t - s) / L) (by norm_num : (1 : ℝ) < 2)
    have ht : t ≤ s + 2 ^ n * L := by linarith only [(div_lt_iff₀ pos).mp hn]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith only [powers n s, lip s t hst, lip t _ ht,
      dist_triangle (a s) (a t) (a (s + 2 ^ n * L))]
  apply Isometry.of_dist_eq
  intro s t
  rcases le_total s t with h | h
  · exact ordered s t h
  · rw [dist_comm, ordered t s h, dist_comm t s]

variable {G : Type} [Group G] [MulAction G X]

private lemma minDisplacement [ProperSpace X] [Nonempty X] (geo : Geometric G X) (r : G) :
    ∃ x : X, ∀ y : X, dist x (r • x) ≤ dist y (r • y) := by
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨iso, proper, K, hK, cover⟩ := geo
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall o
  let B := Metric.closedBall o (R + dist o (r • o))
  let F := {u : G | ∃ z ∈ B, u • z ∈ B} ∩ Set.range (fun g : G => g⁻¹ * r * g)
  have fin : F.Finite := (proper B (isCompact_closedBall _ _)).inter_of_left _
  let D := ⋃ u ∈ F, (fun z : X => dist z (u • z)) '' K
  have compact : IsCompact D :=
    fin.isCompact_biUnion fun u _ => hK.image (continuous_id.dist (iso u).continuous)
  have conjDist (g : G) (z : X) :
      dist z ((g⁻¹ * r * g) • z) = dist (g • z) (r • g • z) := by
    rw [← (iso g).dist_eq]
    simp [mul_smul]
  have mem (y : X) (hy : dist y (r • y) ≤ dist o (r • o)) : dist y (r • y) ∈ D := by
    obtain ⟨g, z, hz, rfl⟩ := cover y
    let u := g⁻¹ * r * g
    have e : dist z (u • z) = dist (g • z) (r • g • z) := conjDist g z
    have dz : dist z o ≤ R := hR hz
    have hzB : z ∈ B := Metric.mem_closedBall.mpr (dz.trans (le_add_of_nonneg_right dist_nonneg))
    have huB : u • z ∈ B := by
      apply Metric.mem_closedBall.mpr
      linarith only [dz, e, hy, dist_triangle_left (u • z) o z]
    exact Set.mem_iUnion₂.mpr ⟨u, ⟨⟨z, hzB, huB⟩, g, rfl⟩, z, hz, e⟩
  obtain ⟨d, hd, low⟩ := compact.exists_isLeast ⟨_, mem o le_rfl⟩
  obtain ⟨u, hu, z, _, ez⟩ := Set.mem_iUnion₂.mp hd
  change dist z (u • z) = d at ez
  obtain ⟨g, rfl⟩ := hu.2
  refine ⟨g • z, fun y => ?_⟩
  rw [← conjDist, ez]
  rcases le_total (dist y (r • y)) (dist o (r • o)) with h | h
  · exact low (mem y h)
  · exact (low (mem o le_rfl)).trans h

private lemma movesPoint [IsMulTorsionFree G] (geo : Geometric G X) {r : G} (hr : r ≠ 1) (x : X) :
    0 < dist x (r • x) := by
  apply dist_pos.mpr
  intro e
  have fixes (n : ℕ) : r ^ n • x = x := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, ← e, ih]
  refine Set.infinite_range_of_injective (IsMulTorsionFree.pow_right_injective hr) ?_
  apply (geo.2.1 {x} isCompact_singleton).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨x, rfl, fixes n⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/proofs/mo-365576.lean#L464-L475 (via LTS Wiki)
private lemma orbitBound (iso : ∀ g : G, Isometry (fun z : X => g • z))
    (r : G) (x : X) (i j : ℤ) (h : i ≤ j) :
    dist (r ^ i • x) (r ^ j • x) ≤ ((j : ℝ) - i) * dist x (r • x) := by
  have e : i + ((j - i).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr h), add_comm, sub_add_cancel]
  have he : ((j - i).toNat : ℝ) = (j : ℝ) - i := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]
  have ep : r ^ j = r ^ i * r ^ (j - i).toNat := by
    rw [← zpow_natCast, ← zpow_add, e]
  rw [ep, mul_smul, (iso (r ^ i)).dist_eq, ← he]
  exact OMA.R_mo_237867_R1.dist_pow_le iso r x _

private lemma buildAxis [ProperSpace X] (cat : CATZero X) (geo : Geometric G X)
    (r : G) (x : X) (pos : 0 < dist x (r • x))
    (least : ∀ y : X, dist x (r • x) ≤ dist y (r • y)) :
    ∃ a : ℝ → X, IsAxis r a := by
  obtain ⟨γ, ends, along⟩ := segment cat x (r • x)
  let L := dist x (r • x)
  change 0 < L at pos
  let k (t : ℝ) := ⌊t / L⌋
  let u (t : ℝ) := t - (k t : ℝ) * L
  let a (t : ℝ) := r ^ k t • γ (u t)
  have bounds (t : ℝ) : 0 ≤ u t ∧ u t ≤ L := by
    have lo : (k t : ℝ) * L ≤ t := (le_div_iff₀ pos).mp (Int.floor_le (t / L))
    have hi : t < ((k t : ℝ) + 1) * L := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (t / L))
    unfold u
    exact ⟨sub_nonneg.mpr lo, by linarith only [hi]⟩
  have shift (t : ℝ) : r • a t = a (t + L) := by
    have ek : k (t + L) = k t + 1 := by
      unfold k
      rw [add_div, div_self pos.ne', Int.floor_add_one]
    have eu : u (t + L) = u t := by
      unfold u
      rw [ek, Int.cast_add, Int.cast_one]
      ring
    unfold a
    rw [eu, ek, add_comm (k t) 1, zpow_one_add, mul_smul]
  have lip (s t : ℝ) (hst : s ≤ t) : dist (a s) (a t) ≤ t - s := by
    have mono : k s ≤ k t := Int.floor_mono (div_le_div_of_nonneg_right hst pos.le)
    rcases mono.eq_or_lt with eq | lt
    · have diff : u t - u s = t - s := by
        unfold u
        rw [eq]
        ring
      have ord : u s ≤ u t := sub_nonneg.mp ((sub_nonneg.mpr hst).trans diff.ge)
      unfold a
      apply le_of_eq
      rw [eq, (geo.1 (r ^ k t)).dist_eq, along _ _ (bounds s).1 ord (bounds t).2, diff]
    · have left : dist (a s) (r ^ (k s + 1) • x) = L - u s := by
        unfold a
        rw [zpow_add_one, mul_smul, (geo.1 (r ^ k s)).dist_eq]
        exact (ends _ (bounds s).1 (bounds s).2).2
      have right : dist (r ^ k t • x) (a t) = u t := by
        unfold a
        rw [(geo.1 (r ^ k t)).dist_eq]
        exact (ends _ (bounds t).1 (bounds t).2).1
      have mid := orbitBound geo.1 r x (k s + 1) (k t) (Int.add_one_le_iff.mpr lt)
      rw [Int.cast_add, Int.cast_one] at mid
      have tri := dist_triangle4 (a s) (r ^ (k s + 1) • x) (r ^ k t • x) (a t)
      rw [left, right] at tri
      change dist (r ^ (k s + 1) • x) (r ^ k t • x) ≤
        ((k t : ℝ) - ((k s : ℝ) + 1)) * L at mid
      unfold u at tri
      linarith only [tri, mid]
  refine ⟨a, pathIsometry cat a L pos lip ?_, L, pos, shift⟩
  intro t
  rw [← shift]
  exact least (a t)

end OMA.MO237867Axis

open OMA.MO237867Axis in
theorem OMA.solution : OMA.R_mo_237867_R1.H1 := by
  intro G X _ _ _ _ _ _ cat geo r hr
  obtain ⟨x, hx⟩ := minDisplacement geo r
  exact buildAxis cat geo r x (movesPoint geo hr x) hx
