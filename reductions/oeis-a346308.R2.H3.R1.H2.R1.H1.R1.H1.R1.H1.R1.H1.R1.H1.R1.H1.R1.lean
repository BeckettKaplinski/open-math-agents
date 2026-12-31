import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Real
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1 (round_nearest)
open scoped Classical

/-!
## Points and pairs in a fixed square at each doubling

Put A = 2^k and fix the radius at the least distance up to A.
Let T contain all points in (A, 2A] strictly inside this square.
It contains every true record in the block. Even points that do
not set records must lie in different quadrants. Indeed their
difference has denominator at most A, so its distance must be
at least the fixed radius.

For q in T, let b count earlier points of T of no greater distance.
A record has b = 0. Since T has at most four points, b ranges from
zero to three. For each of these four values we have

  indicator(b = 0) + b = 1 + min(2, binomial(b, 2)).

Thus the first estimate counts points minus ordered pairs using
just the square fixed at the start of each block. The second only
involves configurations with at least three points. Capping the
overlap at two accounts for the case of three predecessors.

The last estimate places every denominator after 2^(n - n/100000).
The blocks before 2^n then cost at most 4*(n/100000). Together
the three allowances give 57972 + 3764 + 4 = 61740 per 100000.
The three estimates are left open for this particular pair.
-/

-- The lemmas scaled_root_bin through stride_bin are from the parent
-- reduction https://github.com/lefttosolve2/open-math-agents/pull/419650
-- Credit: @MonMothma1ABY
private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

-- root_bounds and fixed_stride from the imported reduction
-- reductions/oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.lean
-- Credit: @MonMothma1ABY
private lemma root_bounds {d : ℕ} (hd : 0 < d) (y : ℕ) :
    let z := Nat.sqrt (y^2 / d)
    z^2*d ≤ y^2 ∧ y^2 < (z+1)^2*d ∧ z ≤ y := by
  intro z
  have h : z^2*d ≤ y^2 := (Nat.le_div_iff_mul_le hd).mp (by
    rw [sq]
    exact Nat.sqrt_le _)
  refine ⟨h,(Nat.div_lt_iff_lt_mul hd).mp ?_, ?_⟩
  · rw [sq (z+1)]
    exact Nat.lt_succ_sqrt _
  · by_contra! hl
    have h1 : y^2 < z^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl
    exact h1.not_ge (le_trans (Nat.le_mul_of_pos_right _ hd) h)

private lemma fixed_stride (M H q d : ℕ) (hM : 0 < M) (hH : 0 < H)
    (hq : 0 < q) (h : q ≤ H) (hd : 0 < d) (hd' : d ≤ 3) :
    let L := 16*M*H^2
    let A := Nat.sqrt ((M*L)^2/d)
    q*(A+1) / L = Nat.sqrt ((M*q)^2/d) := by
  intro L A
  let B := Nat.sqrt ((M*q)^2/d)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : A^2*d ≤ (M*L)^2 ∧ (M*L)^2 < (A+1)^2*d ∧ A ≤ M*L := root_bounds hd _
  have hB : B^2*d ≤ (M*q)^2 ∧ (M*q)^2 < (B+1)^2*d ∧ B ≤ M*q := root_bounds hd _
  have hlow : (B*L)^2*d < (q*(A+1))^2*d := by
    calc
      _ = B^2*d * L^2 := by ring
      _ ≤ (M*q)^2 * L^2 := Nat.mul_le_mul_right _ hB.1
      _ = (M*L)^2 * q^2 := by ring
      _ < (A+1)^2*d * q^2 := Nat.mul_lt_mul_of_pos_right hA.2.1 (by positivity)
      _ = _ := by ring
  have he : (2*A+1)*d*q^2 < L^2 := by
    calc
      _ ≤ (3*(M*L))*3*H^2 := by
        have hsmall : 2*A+1 ≤ 3*(M*L) := by
          have h₁ := hA.2.2
          have h₂ : 0 < M*L := by positivity
          omega
        gcongr
      _ = 9*M*H^2*L := by ring
      _ < 16*M*H^2*L := by gcongr; norm_num
      _ = L^2 := (sq L).symm
  have hhigh : (q*(A+1))^2*d < ((B+1)*L)^2*d := by
    calc
      _ = A^2*d*q^2 + (2*A+1)*d*q^2 := by ring
      _ < (M*L)^2*q^2 + L^2 := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hA.1) he
      _ = ((M*q)^2+1)*L^2 := by ring
      _ ≤ (B+1)^2*d*L^2 := Nat.mul_le_mul_right _ hB.2.1
      _ = _ := by ring
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hL]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_mul_lt_mul_right hhigh (by omega))
  · apply (Nat.le_div_iff_mul_le hL).mpr
    exact ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_right hlow (by omega))).le

-- joint_bin from the same reduction, adapted to any positive integral scale.
-- Credit: @MonMothma1ABY
private lemma joint_bin (M q : ℕ) (hm : 0 < M) (hq : 0 < q) :
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < M * D ∧ M * D < v + 1 := by
  intro e v u D
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma stride_bin (M : ℕ) (hm : 0 < M) :
    let L := 16*M*M^2
    let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
    let V := fun q : ℕ =>
      let e := fun d : ℕ =>
        let r := q*A d/L % M
        min r (M-1-r)
      max (e 2) (e 3)
    let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
    let D := fun q => max |u (1/√2) q| |u (1/√3) q|
    ∀ q, 0 < q → q ≤ M → (V q:ℝ) < M * D q ∧ M * D q < V q+1 := by
  intro L A V u D q hq h
  have h₂ : q*A 2/L = Nat.sqrt ((M*q)^2/2) :=
    fixed_stride M M q 2 hm hm hq h (by decide) (by decide)
  have h₃ : q*A 3/L = Nat.sqrt ((M*q)^2/3) :=
    fixed_stride M M q 3 hm hm hq h (by decide) (by decide)
  dsimp only [V]
  rw [h₂,h₃]
  exact joint_bin M q hm hq

-- Strict improvement after binning implies strict improvement before binning.
private lemma to_true_records (V : ℕ → ℕ) (D : ℕ → ℝ) (n M q : ℕ)
    (hM : M = 2^(n+n)) (hq : q ∈ Ioc 0 M)
    (hbin : ∀ i, 0 < i → i ≤ M → (V i : ℝ) < M * D i ∧ M * D i < V i + 1)
    (hlo : 2^n ≤ V q) (hhi : 2^(n/2)*V q < M)
    (hrec : V q < (insert M ((Ico 1 q).image V)).min' (insert_nonempty _ _)) :
    1 < (2:ℝ)^n * D q ∧ (2:ℝ)^(n/2)*D q < 1 ∧
      ∀ i, 0 < i → i < q → D q < D i := by
  obtain ⟨hq0,hqm⟩ := mem_Ioc.mp hq
  obtain ⟨hl,hu⟩ := hbin q hq0 hqm
  have hp : 0 < (M : ℝ) := by exact_mod_cast hq0.trans_le hqm
  have he : (M:ℝ) = (2:ℝ)^n * 2^n := by rw [hM,pow_add]; push_cast; rfl
  refine ⟨?_,?_,?_⟩
  · have hh : (2:ℝ)^n ≤ V q := by exact_mod_cast hlo
    rw [he,mul_assoc] at hl
    exact lt_of_mul_lt_mul_left (by simpa using hh.trans_lt hl : (2:ℝ)^n * 1 < 2^n * (2^n * D q)) (by positivity)
  · have hd : 2^(n/2) ∣ M := by rw [hM]; exact pow_dvd_pow _ (by omega)
    obtain ⟨k,hk⟩ := hd
    rw [hk] at hhi
    have hv : V q + 1 ≤ k := Nat.lt_of_mul_lt_mul_left hhi
    have hx : (2:ℝ)^(n/2)*((V q:ℝ)+1) ≤ M := by exact_mod_cast (show 2^(n/2)*(V q+1) ≤ M by rw [hk]; gcongr)
    have hh := (mul_lt_mul_of_pos_left hu (by positivity : 0 < (2:ℝ)^(n/2))).trans_le hx
    rw [mul_left_comm] at hh
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) hp.le
  · intro i hi hiq
    have hv := hrec.trans_le (min'_le _ (V i) (mem_insert_of_mem (mem_image_of_mem V (mem_Ico.mpr ⟨hi,hiq⟩))))
    apply lt_of_mul_lt_mul_left _ hp.le
    exact (hu.trans_le (by exact_mod_cast Nat.succ_le_of_lt hv : (V q:ℝ) + 1 ≤ V i)).trans (hbin i hi (hiq.le.trans hqm)).1

-- Use the difference of the two nearest integers as a competitor.
private lemma error_diff (a : ℝ) (i j : ℕ) (hij : i < j) :
    let u := fun q : ℕ => q*a - ⌊q*a+1/2⌋
    |u (j-i)| ≤ |u j - u i| := by
  intro u
  let z := ⌊j*a+1/2⌋ - ⌊i*a+1/2⌋
  have h := round_nearest ((j-i:ℕ)*a) z
  have e : ((j-i:ℕ):ℝ)*a - z = u j - u i := by
    dsimp only [u,z]
    rw [Nat.cast_sub hij.le, Int.cast_sub]
    ring
  rw [e] at h
  exact h

private lemma bounded_sign {x y r : ℝ} (hx : |x| < r) (hy : |y| < r)
    (hs : decide (0 ≤ x) = decide (0 ≤ y)) : |x-y| < r := by
  rw [abs_lt] at hx hy ⊢
  by_cases ha : 0 ≤ x
  · have hb : 0 ≤ y := of_decide_eq_true (hs.symm.trans (decide_eq_true ha))
    constructor <;> linarith
  · have hb : ¬ 0 ≤ y := of_decide_eq_false (hs.symm.trans (decide_eq_false ha))
    constructor <;> linarith

-- Strengthen the sign argument of pack in the imported R2.H3.R1.H2.R1
-- (credit @MonMothma1ABY) to all points inside the starting square.
private lemma candidate_bound (x y : ℕ → ℝ) (D : ℕ → ℝ)
    (hd : ∀ q, D q = max |x q| |y q|)
    (dx : ∀ i j, i < j → |x (j-i)| ≤ |x j - x i|)
    (dy : ∀ i j, i < j → |y (j-i)| ≤ |y j - y i|)
    (S : Finset ℕ) (lo : ℕ)
    (hr : ∀ q ∈ S, lo < q ∧ q ≤ 2*lo ∧ ∀ i, 0 < i → i ≤ lo → D q < D i) :
    S.card ≤ 4 := by
  let sig := fun q => (decide (0 ≤ x q),decide (0 ≤ y q))
  have sep (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) (hs : sig j = sig i) : False := by
    obtain ⟨hlo,_,hri⟩ := hr i hi
    obtain ⟨_,hhi,hrj⟩ := hr j hj
    have hdi := hri (j-i) (by omega) (by omega)
    have hdj := hrj (j-i) (by omega) (by omega)
    rw [hd i, max_lt_iff] at hdi
    rw [hd j, max_lt_iff] at hdj
    have he : max |x (j-i)| |y (j-i)| < D (j-i) := max_lt
      ((dx i j hij).trans_lt (bounded_sign hdj.1 hdi.1 (congrArg Prod.fst hs)))
      ((dy i j hij).trans_lt (bounded_sign hdj.2 hdi.2 (congrArg Prod.snd hs)))
    exact (hd (j-i)).symm.not_lt he
  have h : S.card ≤ (univ : Finset (Bool × Bool)).card := by
    apply card_le_card_of_injOn sig (by intro a _; exact mem_univ _)
    intro i hi j hj he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (sep i j hi hj hij he.symm).elim
    · exact hij
    · exact (sep j i hj hi hij he).elim
  simpa using h

private lemma predecessor_bound (T : Finset ℕ) (D : ℕ → ℝ) (ht : T.card ≤ 4)
    (q : ℕ) (hq : q ∈ T) :
    (T.filter (fun i => i < q ∧ D i ≤ D q)).card ≤ 3 := by
  have hs : T.filter (fun i => i < q ∧ D i ≤ D q) ⊆ T.erase q := by
    intro i hi
    obtain ⟨hm,he,_⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨he.ne,hm⟩
  apply (card_le_card hs).trans
  rw [card_erase_of_mem hq]
  omega

private lemma overlap_cost (t : ℕ) (ht : t ≤ 3) :
    (if t = 0 then 1 else 0) + t = 1 + min 2 (t.choose 2) := by
  interval_cases t <;> decide

-- Count the zero-predecessor points without updating the square inside the block.
private lemma count_one_block (S T : Finset ℕ) (D : ℕ → ℝ)
    (hs : S ⊆ T) (ht : T.card ≤ 4)
    (hr : ∀ q ∈ S, ∀ i ∈ T, i < q → D q < D i) :
    let b := fun q => (T.filter (fun i => i < q ∧ D i ≤ D q)).card
    S.card + (∑ q ∈ T, b q) ≤ T.card + ∑ q ∈ T, min 2 ((b q).choose 2) := by
  intro b
  have h : S ⊆ T.filter (fun q => b q = 0) := by
    intro q hq
    refine mem_filter.mpr ⟨hs hq,card_eq_zero.mpr ?_⟩
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hl,hv⟩ := mem_filter.mp hi
    exact (hr q hq i hi hl).not_ge hv
  apply (Nat.add_le_add_right (card_le_card h) _).trans
  have e : (T.filter fun q => b q = 0).card = ∑ q ∈ T, if b q = 0 then 1 else 0 := by
    simp only [sum_boole,Nat.cast_id]
  rw [e,card_eq_sum_ones T,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun q hq => (overlap_cost _ (predecessor_bound T D ht q hq)).le

private lemma sum_blocks {S : Finset ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ q ∈ S, 2^a < q ∧ q ≤ 2^b) :
    S.card ≤ ∑ k ∈ Ico a b, (S.filter (fun q => 2^k < q ∧ q ≤ 2^(k+1))).card := by
  induction b, hab using Nat.le_induction generalizing S with
  | base =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun q hq => (h q hq).2.not_gt (h q hq).1
    simp [he]
  | succ b hb ih =>
    let T := S.filter (fun q => q ≤ 2^b)
    let U := S.filter (fun q => 2^b < q ∧ q ≤ 2^(b+1))
    have he : S ⊆ T ∪ U := by
      intro q hq
      rcases le_or_gt q (2^b) with hl|hl
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,hl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq,hl,(h q hq).2⟩)
    rw [sum_Ico_succ_top hb]
    apply (card_le_card he).trans
    apply (card_union_le T U).trans
    refine Nat.add_le_add ?_ le_rfl
    apply (ih (S:=T) ?_).trans
    · apply sum_le_sum
      intro k hk
      exact card_le_card (filter_subset_filter _ (filter_subset _ _))
    · intro q hq
      obtain ⟨hs,hq⟩ := mem_filter.mp hq
      exact ⟨(h q hs).1,hq⟩

-- At most four points per block suffice up to the central range.
private lemma early_count (D : ℕ → ℝ) (S : Finset ℕ) (n m : ℕ) (hm : m ≤ n)
    (hS : ∀ q ∈ S, 2^m < q ∧ q ≤ 2^(n+n) ∧ ∀ i, 0 < i → i < q → D q < D i)
    (hp : ∀ k : ℕ, ((Ioc (2^k) (2^(k+1))).filter (fun q =>
      ∀ i, 0 < i → i ≤ 2^k → D q < D i)).card ≤ 4) :
    let G := fun k : ℕ => S.filter (fun q => 2^k < q ∧ q ≤ 2^(k+1))
    S.card ≤ 4*(n-m) + ∑ k ∈ Ico n (n+n), (G k).card := by
  intro G
  have h : S.card ≤ ∑ k ∈ Ico m (n+n), (G k).card :=
    sum_blocks (by omega) (by intro q hq; exact ⟨(hS q hq).1,(hS q hq).2.1⟩)
  apply h.trans
  rw [← sum_Ico_consecutive _ hm (Nat.le_add_right n n)]
  apply Nat.add_le_add_right
  have hG (k : ℕ) (_ : k ∈ Ico m n) : (G k).card ≤ 4 := by
    apply le_trans _ (hp k)
    apply card_le_card
    intro q hq
    obtain ⟨hq,hl,hu⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,fun i hi hi' =>
      (hS q hq).2.2 i hi (hi'.trans_lt hl)⟩
  have e := sum_le_card_nsmul (Ico m n) (fun k => (G k).card) 4 hG
  simpa [Nat.card_Ico,mul_comm] using e

private lemma aggregate (D : ℕ → ℝ) (S : Finset ℕ) (n m : ℕ) (hm : m ≤ n)
    (hS : ∀ q ∈ S, 2^m < q ∧ q ≤ 2^(n+n) ∧ ∀ i, 0 < i → i < q → D q < D i) :
    let T := fun k : ℕ => (Ioc (2^k) (2^(k+1))).filter (fun q =>
      ∀ i, 0 < i → i ≤ 2^k → D q < D i)
    let b := fun k q => ((T k).filter (fun i => i < q ∧ D i ≤ D q)).card
    let W := Ico n (n+n)
    (∀ k, (T k).card ≤ 4) →
    S.card + (∑ k ∈ W, ∑ q ∈ T k, b k q) ≤
      4*(n-m) + (∑ k ∈ W, (T k).card) + ∑ k ∈ W, ∑ q ∈ T k, min 2 ((b k q).choose 2) := by
  intro T b W hp
  let G := fun k : ℕ => S.filter (fun q => 2^k < q ∧ q ≤ 2^(k+1))
  have h (k : ℕ) (_ : k ∈ W) :
      (G k).card + (∑ q ∈ T k, b k q) ≤
        (T k).card + ∑ q ∈ T k, min 2 ((b k q).choose 2) := by
    refine count_one_block (G k) (T k) D ?_ (hp k) ?_
    · intro q hq
      obtain ⟨hq,hl,hu⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,fun i hi hi' =>
        (hS q hq).2.2 i hi (hi'.trans_lt hl)⟩
    · intro q hq i hi hil
      exact (hS q (mem_filter.mp hq).1).2.2 i
        ((show 0 < (2:ℕ)^k by positivity).trans (mem_Ioc.mp (mem_filter.mp hi).1).1) hil
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib] at hh
  have he : S.card ≤ 4*(n-m) + ∑ k ∈ W, (G k).card := early_count D S n m hm hS hp
  exact (Nat.add_le_add_right he _).trans (by rw [add_assoc,add_assoc]; exact Nat.add_le_add_left hh _)

private lemma packing_all (a b : ℝ) :
    let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
    let D := fun q => max |u a q| |u b q|
    let T := fun k : ℕ => (Ioc (2^k) (2^(k+1))).filter (fun q =>
      ∀ i, 0 < i → i ≤ 2^k → D q < D i)
    ∀ k, (T k).card ≤ 4 := by
  intro u D T k
  refine candidate_bound (u a) (u b) D (fun _ => rfl) (error_diff a) (error_diff b)
    (T k) (2^k) ?_
  intro q hq
  obtain ⟨hq,hr⟩ := mem_filter.mp hq
  rw [mem_Ioc,pow_succ,mul_comm] at hq
  exact ⟨hq.1,hq.2,hr⟩

private lemma total_bound (n s a p c : ℕ)
    (h : s + p ≤ 4 * (n-(n-n/100000)) + a + c)
    (ha : 100000*a ≤ 57972*n + 100000*p) (hc : 100000*c ≤ 3764*n) :
    10000*s ≤ 6174*n := by
  rw [Nat.sub_sub_self (Nat.div_le_self _ _)] at h
  have hh := Nat.mul_div_le n 100000
  omega

/-- Point and pair counts in the squares fixed at the left endpoints. -/
def H1 : Prop :=
  let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
  let D := fun q => max |u (1/√2) q| |u (1/√3) q|
  let T := fun k : ℕ => (Ioc (2^k) (2^(k+1))).filter (fun q =>
    ∀ i, 0 < i → i ≤ 2^k → D q < D i)
  let b := fun k q => ((T k).filter (fun i => i < q ∧ D i ≤ D q)).card
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    100000 * (∑ k ∈ Ico n (n+n), (T k).card) ≤
      57972 * n + 100000 * ∑ k ∈ Ico n (n+n), ∑ q ∈ T k, b k q

/-- Count pairs of predecessors with a common later endpoint, capped at two. -/
def H2 : Prop :=
  let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
  let D := fun q => max |u (1/√2) q| |u (1/√3) q|
  let T := fun k : ℕ => (Ioc (2^k) (2^(k+1))).filter (fun q =>
    ∀ i, 0 < i → i ≤ 2^k → D q < D i)
  let b := fun k q => ((T k).filter (fun i => i < q ∧ D i ≤ D q)).card
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    100000 * (∑ k ∈ Ico n (n+n), ∑ q ∈ T k, min 2 ((b k q).choose 2)) ≤ 3764 * n

/-- Exclude simultaneous approximations slightly beyond the Dirichlet exponent. -/
def H3 : Prop :=
  let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
  let D := fun q => max |u (1/√2) q| |u (1/√3) q|
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    ∀ q ∈ Ioc 0 (2^(n-n/100000)), 1 ≤ (2:ℝ)^(n/2) * D q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃
  let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
  let D := fun q => max |u (1/√2) q| |u (1/√3) q|
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨c,hc⟩ := h₃
  refine ⟨a+b+c,?_⟩
  intro n hn M L A V p S
  have hbin : ∀ q, 0 < q → q ≤ M → (V q:ℝ) < M*D q ∧ M*D q < V q + 1 :=
    stride_bin M (by dsimp only [M]; positivity)
  let m := n - n/100000
  have hs (q : ℕ) (hq : q ∈ S) :
      2^m < q ∧ q ≤ 2^(n+n) ∧ ∀ i, 0 < i → i < q → D q < D i := by
    obtain ⟨hq,hl,hu,hr⟩ := mem_filter.mp hq
    obtain ⟨_,hd,he⟩ := to_true_records V D n M q rfl hq hbin hl hu hr
    refine ⟨?_,(mem_Ioc.mp hq).2,he⟩
    exact lt_of_not_ge fun h => hd.not_ge
      (hc n (by omega) q (mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1,h⟩))
  have h := aggregate D S n m (Nat.sub_le _ _) hs (packing_all (1/√2) (1/√3))
  exact total_bound n S.card _ _ _ h (ha n (by omega)) (hb n (by omega))

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
