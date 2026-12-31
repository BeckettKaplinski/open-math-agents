import OMAStatements.S_mo_464361_c2

-- Reduction mo-464361-c2.R1 of Roland Bacher's prime energy question.
-- Credit: @scottypotty62-sketch with OpenAI Codex
-- Source: https://mathoverflow.net/questions/464361
-- H1 is a short-distance estimate at any fixed positive integer scale.
-- H2 follows from standard prime counting estimates. The proof yields
-- an eventual surplus of at least c*x/(log x)^2 for some c > 0.

namespace OMA.R_mo_464361_c2_R1

open Filter Finset OMA.S_mo_464361_c2
open Real (log)
open scoped Topology

/-- One weighted short-gap lower bound at any fixed integer scale a.
    All pairs of primes separated by less than a log x contribute. -/
def H1 : Prop :=
  ∃ (a : ℕ) (δ : ℝ), 0 < a ∧ 0 < δ ∧
    ∀ᶠ x : ℝ in atTop,
      let ps := (range (Nat.floor x + 1)).filter Nat.Prime
      x * (log (a * log x) - 5/2 + 1/a + δ) ≤
        ∑ p ∈ ps, ∑ q ∈ ps.filter (· < p),
          (max 0 (log x - ((p : ℝ) - q) / a)) ^ 2 / ((p : ℝ) - q)

/-- A standard two-sided prime count. For example, Dusart's Theorem 6.9
    (arXiv:1002.0442) implies this, with a sharper upper bound. -/
def H2 : Prop :=
  ∀ᶠ x : ℝ in atTop,
    let n : ℝ := Nat.primeCounting (Nat.floor x)
    x * (log x + 1) ≤ n * log x ^ 2 ∧ n * log x ^ 2 ≤ x * (log x + 2)

/-- On any fixed terminal fraction of [0,x], log y can be replaced by log x
    for a count with fixed relative precision. -/
lemma uniformCounts (h2 : H2) (Q : ℝ) (hQ : 3 ≤ Q) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x/Q ≤ y → y ≤ x →
      y ≤ (Nat.primeCounting (Nat.floor y) : ℝ) * log x ∧
      (Nat.primeCounting (Nat.floor y) : ℝ) * log x ≤ y * (1 + 3/Q) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h2
  have hq : 0 < Q := by linarith
  filter_upwards [eventually_ge_atTop (Y*Q), eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*Q^2))]
    with x hx hx' hL
  intro y hy hyx
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlog : log x ≤ log y + Q := by
    have h := Real.log_le_log hx' ((div_le_iff₀ hq).mp hy)
    rw [Real.log_mul hy'.ne' hq.ne'] at h
    linarith [Real.log_le_sub_one_of_pos hq]
  have hlarge : 2*Q ≤ log y := by nlinarith
  have hlo : 0 < log y := by linarith
  have hr : log x ≤ log y * (1 + 1/Q) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hlog hq.le]
  have hc := hY y (((le_div_iff₀ hq).mpr hx).trans hy)
  let m : ℝ := Nat.primeCounting (Nat.floor y)
  change y*(log y+1) ≤ m*log y^2 ∧ m*log y^2 ≤ y*(log y+2) at hc
  have hm : 0 ≤ m := Nat.cast_nonneg _
  constructor
  · have h : y ≤ m*log y := by
      apply le_of_mul_le_mul_right _ hlo
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hy' hyx) hm)
  · have h : m*log y ≤ y*(1+1/Q) := by
      apply le_of_mul_le_mul_right _ hlo
      have hxtra : 2*y ≤ y*(1/Q)*log y := by
        field_simp
        linarith
      linarith
    calc
      m*log x ≤ m*log y*(1+1/Q) := by linarith [mul_le_mul_of_nonneg_left hr hm]
      _ ≤ y*(1+1/Q)*(1+1/Q) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by field_simp; linarith

lemma nearCounts (h2 : H2) (Q : ℝ) (hQ : 3 ≤ Q) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ x →
      |(Nat.primeCounting (Nat.floor y) : ℝ) * log x - y| ≤ 3*x/Q := by
  have hq : 0 < Q := by linarith
  filter_upwards [uniformCounts h2 Q hQ, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with x h hx hL
  intro y hy hyx
  rw [abs_le]
  have hdiv : x/Q ≤ x := by field_simp; linarith
  by_cases hs : x/Q ≤ y
  · obtain ⟨a,b⟩ := h y hs hyx
    have h0 : 0 ≤ x/Q := by positivity
    have hh := div_le_div_of_nonneg_right hyx hq.le
    simp only [div_eq_mul_inv] at b h0 hh ⊢
    constructor <;> linarith
  · have hb := (h _ le_rfl hdiv).2
    have he : (Nat.primeCounting (Nat.floor y) : ℝ) ≤
        Nat.primeCounting (Nat.floor (x/Q)) := by
      exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono (le_of_not_ge hs))
    have hu : x/Q * (1+3/Q) ≤ 2*x/Q := by field_simp; linarith
    have h0 : 0 ≤ x/Q := by positivity
    simp only [div_eq_mul_inv] at hs hu hb h0 he ⊢
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (Nat.floor y))) hL.le]
    · linarith [mul_le_mul_of_nonneg_right he hL.le]

lemma position (x n i y L Q : ℝ) (hq : 0 < Q) (hx : Q ≤ x) (hn : 0 < n)
    (hi : 0 ≤ i) (hin : i ≤ n)
    (hy : |i*L-(y-1)| ≤ 3*x/Q) (hc : |n*L-x| ≤ 3*x/Q) :
    |y - x*i/n| ≤ 10*x/Q := by
  have hb : |(n*L-x)*(i/n)| ≤ 3*x/Q := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hi hn.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hn).mpr hin)).trans hc
  have hx' : 1 ≤ x/Q := (one_le_div hq).mpr hx
  rw [show y - x*i/n = (n*L-x)*(i/n) - (i*L-(y-1)) + 1 by field_simp; ring, abs_le]
  simp only [div_eq_mul_inv] at hy hb hx' ⊢
  constructor <;> linarith [abs_le.mp hy, abs_le.mp hb]

lemma primeImage (m : ℕ) :
    (range (Nat.primeCounting m)).image (Nat.nth Nat.Prime) =
      (range (m + 1)).filter Nat.Prime := by
  ext a
  simp only [mem_image, mem_range, mem_filter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Nat.nth_lt_of_lt_count hi, Nat.prime_nth_prime i⟩
  · exact fun h => ⟨Nat.count Nat.Prime a, Nat.count_strict_mono h.2 h.1, Nat.nth_count h.2⟩

lemma quantiles (h2 : H2) (a m : ℕ) (ha : 0 < a) (hm : 0 < m) :
  ∀ᶠ x : ℝ in atTop, ∃ (n : ℕ) (p : ℕ → ℕ),
    m*a ≤ n ∧ StrictMonoOn p (Set.Iio n) ∧
    (range n).image p = (range (Nat.floor x + 1)).filter Nat.Prime ∧
    x * (log x + 1) ≤ n * log x ^ 2 ∧
    ∀ i < n, (p i : ℝ) ≤ x ∧ |(p i : ℝ) - x * i / n| ≤ x / (2*(m:ℝ)^3) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Nat.tendsto_primeCounting.eventually
    (eventually_ge_atTop (m*a)))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let Q := 20*(m:ℝ)^3
  have hQ : 3 ≤ Q := by
    have h := pow_le_pow_left₀ zero_le_one hm' 3
    unfold Q
    linarith
  filter_upwards [h2, nearCounts h2 Q hQ, eventually_ge_atTop (M:ℝ),
    eventually_ge_atTop Q] with x hc he hM' hx
  have hx' : 0 ≤ x := by linarith
  let n := Nat.primeCounting (Nat.floor x)
  have hn : m*a ≤ n := hM _ (Nat.le_floor hM')
  refine ⟨n, Nat.nth Nat.Prime, hn,
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).strictMonoOn _,
    primeImage _, hc.1, ?_⟩
  intro i hi
  have hle : Nat.nth Nat.Prime i ≤ Nat.floor x := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hi)
  have hi' : 1 ≤ Nat.nth Nat.Prime i := (Nat.prime_nth_prime i).one_lt.le
  have hq : (Nat.nth Nat.Prime i : ℝ) ≤ x := (Nat.le_floor_iff hx').mp hle
  have hlow : ((Nat.nth Nat.Prime i - 1 : ℕ) : ℝ) ≤ x :=
    (Nat.le_floor_iff hx').mp ((Nat.sub_le _ _).trans hle)
  have hpos := he _ (Nat.cast_nonneg _) hlow
  rw [Nat.floor_natCast, Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq,
      Nat.cast_sub hi', Nat.cast_one] at hpos
  rw [show x / (2*(m:ℝ)^3) = 10*x/Q by unfold Q; ring]
  refine ⟨hq, position _ _ _ _ _ Q (by linarith) hx ?_ (Nat.cast_nonneg i) ?_ hpos
    (he x hx' le_rfl)⟩
  · exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hm ha) hn)
  · exact_mod_cast hi.le

/-- Regroup ordered pairs by rank gap r + 1. -/
lemma byGap (F : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range j, F i j) =
      ∑ r ∈ range n, ∑ i ∈ range (n-r-1), F i (i+r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih,
        sum_range_succ (f := fun r => ∑ i ∈ range (n+1-r-1), F i (i+r+1)) n]
    rw [show n + 1 - n - 1 = 0 by omega, range_zero, sum_empty, add_zero,
        ← sum_range_reflect (fun i => F i n) n, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have := mem_range.mp hr
    rw [show n+1-r-1 = n-r-1+1 by omega, sum_range_succ,
        show n-1-r = n-r-1 by omega, show n-r-1+r+1 = n by omega]

lemma byIndex (F : ℕ → ℕ → ℝ) (n : ℕ) (p : ℕ → ℕ) (hp : StrictMonoOn p (Set.Iio n)) :
    (∑ a ∈ (range n).image p, ∑ b ∈ ((range n).image p).filter (· < a), F a b) =
      ∑ r ∈ range n, ∑ i ∈ range (n-r-1), F (p (i+r+1)) (p i) := by
  have inj : Set.InjOn p (range n : Set ℕ) := fun _ hi _ hj =>
    hp.injOn (mem_range.mp hi) (mem_range.mp hj)
  rw [← byGap (fun i j => F (p j) (p i)) n, sum_image inj]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have e : ((range n).image p).filter (· < p j) = (range j).image p := by
    rw [filter_image]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · exact fun h => (hp.lt_iff_lt h.1 hj').mp h.2
    · exact fun h => ⟨h.trans hj', hp (h.trans hj') hj' h⟩
  rw [e, sum_image (inj.mono (by exact_mod_cast range_mono hj'.le))]

/-- The tangent at u times L retains a surplus for each pair closer than aL. -/
lemma tangent (L d u a : ℝ) (ha : 0 < a) (hd : 0 < d) (hu : a ≤ u) :
    (max 0 (L - d/a))^2 / d + 2*L/u ≤ L^2 * (1/d) + d/u^2 := by
  have hu' : 0 < u := ha.trans_le hu
  have hs : (max 0 (L-d/a))^2 ≤ (L-d/u)^2 := by
    rcases le_total (L-d/a) 0 with h | h
    · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_right h]
      have ht := div_le_div_of_nonneg_left hd.le ha hu
      exact pow_le_pow_left₀ h (by linarith) _
  calc
    _ ≤ (L-d/u)^2 / d + 2*L/u :=
      add_le_add_left (div_le_div_of_nonneg_right hs hd.le) _
    _ = _ := by field_simp; ring

lemma telescoping (n k : ℕ) (hk : k ≤ n) (p : ℕ → ℝ) (x : ℝ)
    (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ x) :
    ∑ i ∈ range (n-k), (p (i+k) - p i) ≤ k*x := by
  have a := sum_range_add p k (n-k)
  have b := sum_range_add p (n-k) k
  rw [Nat.add_sub_of_le hk] at a
  rw [Nat.sub_add_cancel hk] at b
  have lower : 0 ≤ ∑ i ∈ range k, p i :=
    sum_nonneg fun i hi => (hp i (lt_of_lt_of_le (mem_range.mp hi) hk)).1
  have upper : ∑ i ∈ range k, p (n-k+i) ≤ k*x := by
    calc
      _ ≤ ∑ _i ∈ range k, x := sum_le_sum fun i hi => (hp _ (by
          have := mem_range.mp hi
          omega)).2
      _ = _ := by simp
  rw [sum_sub_distrib]
  simp_rw [Nat.add_comm k] at a
  linarith

lemma rankMoment (n k m : ℕ) (hm : 0 < (m:ℝ)) (hk : k ≤ n) (p : ℕ → ℝ) (x u : ℝ)
    (hn : 0 < (n:ℝ)) (hx : 0 < x) (hu : (k:ℝ) ≤ u)
    (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ x ∧ |p i - x * i / n| ≤ x / (2*(m:ℝ)^3)) :
    (n:ℝ) * ∑ i ∈ range (n-k), (p (i+k) - p i) ≤
      x * (n-k) * k + x * u^2 * (if m*k ≤ n then (1:ℝ) else 1/m) := by
  have hku := pow_le_pow_left₀ (Nat.cast_nonneg k) hu 2
  split
  next =>
    have h := telescoping n k hk p x (fun i hi => ⟨(hp i hi).1, (hp i hi).2.1⟩)
    linarith [mul_le_mul_of_nonneg_left h hn.le, mul_le_mul_of_nonneg_left hku hx.le]
  next h =>
    have h' : (n:ℝ) ≤ m*k := by exact_mod_cast (le_of_not_ge h)
    have hsq : (n:ℝ)^2 ≤ (m:ℝ)^2*u^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hn.le (h'.trans (mul_le_mul_of_nonneg_left hu hm.le)) 2
    have each : ∀ i ∈ range (n-k),
        (n:ℝ) * (p (i+k)-p i) ≤ x*k + n*x/(m:ℝ)^3 := by
      intro i hi
      have hi' := mem_range.mp hi
      have lo := (abs_le.mp (hp i (by omega)).2.2).1
      have hi'' := (abs_le.mp (hp (i+k) (by omega)).2.2).2
      push_cast at hi''
      have hi₁ := mul_le_mul_of_nonneg_left lo hn.le
      have hi₂ := mul_le_mul_of_nonneg_left hi'' hn.le
      field_simp at hi₁ hi₂ ⊢
      linarith
    rw [mul_sum]
    refine (sum_le_sum each).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp
    linarith [show 0 ≤ (k:ℝ)*n by positivity]

/-- Contribution of all pairs at a fixed rank gap k. -/
lemma block (n k m : ℕ) (hm : 0 < (m:ℝ)) (hk : k ≤ n) (p : ℕ → ℝ) (x u L a : ℝ) (ha : 0 < a)
    (hn : 0 < (n:ℝ)) (hx : 0 < x) (hu : (k:ℝ) ≤ u) (hu' : a ≤ u)
    (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ x ∧ |p i - x * i / n| ≤ x / (2*(m:ℝ)^3))
    (hg : ∀ i < n-k, p i < p (i+k)) :
    (∑ i ∈ range (n-k), (max 0 (L - (p (i+k)-p i)/a))^2 / (p (i+k)-p i)) +
      (2*L - x/n) * (((n:ℝ)-k)/u) + x/n * (((n:ℝ)-k)*(u-k)/u^2) ≤
    L^2 * (∑ i ∈ range (n-k), 1 / (p (i+k)-p i)) +
      x/n * (if m*k ≤ n then (1:ℝ) else 1/m) := by
  let d := fun i => p (i+k)-p i
  have hs := sum_le_sum (s := range (n-k)) fun i hi =>
    tangent L (d i) u a ha (sub_pos.mpr (hg i (mem_range.mp hi))) hu'
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, ← sum_div,
    card_range, nsmul_eq_mul, Nat.cast_sub hk] at hs
  have hm := rankMoment n k m hm hk p x u hn hx hu hp
  have hpos : 0 < u := by linarith
  have hv : (∑ i ∈ range (n-k), d i) / u^2 ≤
      x/n * (((n:ℝ)-k)*k/u^2) + x/n * (if m*k ≤ n then (1:ℝ) else 1/m) := by
    field_simp
    dsimp [d]
    linarith
  dsimp [d] at hs hv
  have he : (2*L - x/n) * (((n:ℝ)-k)/u) + x/n * (((n:ℝ)-k)*(u-k)/u^2) =
      ((n:ℝ)-k)*(2*L/u) - x/n * (((n:ℝ)-k)*k/u^2) := by field_simp; ring
  rw [add_assoc, he]
  linarith only [hs, hv]

lemma errors (n m : ℕ) (hm : 0 < m) :
    (∑ r ∈ range n, if m*(r+1) ≤ n then (1:ℝ) else 1/m) ≤ (n:ℝ)*(2/m) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h : (range n).filter (fun r => m*(r+1) ≤ n) = range (n/m) := by
    ext r
    simp only [mem_filter, mem_range]
    rw [Nat.mul_comm m (r+1), ← Nat.le_div_iff_mul_le hm]
    have := Nat.div_le_self n m
    omega
  calc
    _ ≤ ∑ r ∈ range n, ((if m*(r+1) ≤ n then (1:ℝ) else 0) + 1/m) :=
      sum_le_sum fun r _ => by split <;> simp
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, h, sum_const, sum_const, card_range, card_range,
        nsmul_eq_mul, nsmul_eq_mul]
      have : (↑(n/m : ℕ) : ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
      field_simp
      linarith

lemma bonus (n a m : ℕ) (ha : 0 < a) (hm : 0 < m) (hn : m*a ≤ n) :
    (n:ℝ)*(1/2 - 1/(2*(a:ℝ)) - 1/m) ≤ ∑ r ∈ range n,
      ((n:ℝ)-(r+1))*(max (a:ℝ) ((r:ℝ)+1)-(r+1))/(max (a:ℝ) ((r:ℝ)+1))^2 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h : (m:ℝ)*a ≤ n := by exact_mod_cast hn
  have han : a ≤ n := (Nat.le_mul_of_pos_left a hm).trans hn
  have s : (∑ r ∈ range a, ((a:ℝ)-(r+1))) = (a:ℝ)*(a-1)/2 := by
    have s' : ∀ k : ℕ, (∑ r ∈ range k, (r:ℝ)) = (k:ℝ)*(k-1)/2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [sum_sub_distrib, sum_add_distrib, s']
    simp
    ring
  calc
    _ ≤ ∑ r ∈ range a, (((n:ℝ)-a)/(a:ℝ)^2 * ((a:ℝ)-(r+1))) := by
      rw [← mul_sum, s]
      field_simp
      linarith [mul_le_mul_of_nonneg_left h ha'.le,
        show 0 ≤ (a:ℝ)*m by positivity, show 0 ≤ (a:ℝ)*n by positivity]
    _ ≤ ∑ r ∈ range a,
        ((n:ℝ)-(r+1))*(max (a:ℝ) ((r:ℝ)+1)-(r+1))/(max (a:ℝ) ((r:ℝ)+1))^2 := by
      apply sum_le_sum
      intro r hr
      have hr' : (r:ℝ)+1 ≤ a := by exact_mod_cast mem_range.mp hr
      rw [max_eq_left hr', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (sq_nonneg _)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono han)
      intro r hr _
      have hr' : (r:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hr
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr')
        (sub_nonneg.mpr (le_max_right _ _))) (sq_nonneg _)

/-- The deterministic bound for a list of points at coarse uniform quantiles. -/
lemma layers (n a m : ℕ) (ha : 0 < a) (hm : 0 < m) (p : ℕ → ℝ) (x L : ℝ) (hn : m*a ≤ n) (hx : 0 < x)
    (hmono : StrictMonoOn p (Set.Iio n))
    (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ x ∧ |p i - x * i / n| ≤ x / (2*(m:ℝ)^3)) :
    (∑ r ∈ range n, ∑ i ∈ range (n-r-1),
        (max 0 (L - (p (i+r+1)-p i)/a))^2 / (p (i+r+1)-p i)) +
      (2*L - x/n) * (∑ r ∈ range n, (((n:ℝ)-(r+1))/max (a:ℝ) ((r:ℝ)+1))) + x * (1/2 - 1/(2*(a:ℝ)) - 3/m) ≤
    L^2 * ∑ r ∈ range n, ∑ i ∈ range (n-r-1), 1 / (p (i+r+1)-p i) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hm ha) hn)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs := sum_le_sum (s := range n) (fun r hr =>
    block n (r+1) m hm' (mem_range.mp hr) p x (max (a:ℝ) ((r:ℝ)+1)) L a ha' hn' hx
      (by push_cast; exact le_max_right _ _) (le_max_left _ _) hp
      (fun i hi => hmono (show i < n by omega) (show i+(r+1) < n by omega) (by omega)))
  simp only [Nat.cast_add_one, Nat.sub_add_eq, ← Nat.add_assoc, sum_add_distrib, ← mul_sum] at hs
  have hxn : 0 ≤ x/(n:ℝ) := by positivity
  have hbonus := mul_le_mul_of_nonneg_left (bonus n a m ha hm hn) hxn
  have herr := mul_le_mul_of_nonneg_left (errors n m hm) hxn
  rw [← mul_assoc, div_mul_cancel₀ _ hn'.ne'] at hbonus
  rw [← mul_assoc, div_mul_cancel₀ _ hn'.ne'] at herr
  simp only [div_eq_mul_inv] at hs hbonus herr ⊢
  linarith only [hs,hbonus,herr]

-- ANALYSIS
/-- The elementary trapezoid estimate for the reciprocal function. -/
lemma logTrap (x : ℝ) (hx : 1 ≤ x) : log x ≤ (x-1/x)/2 := by
  have hpos : 0 < x := by linarith
  have h := Real.sum_le_exp_of_nonneg (Real.log_nonneg hx) 3
  rw [Real.exp_log hpos] at h
  norm_num [sum_range_succ, Nat.factorial] at h
  have ht : 1 + (log x)^2 / 2 ≤ x - log x := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (log x)^2/2) ht 2
  field_simp
  nlinarith [sq_nonneg ((log x)^2)]

lemma logStep (y a : ℝ) (hy : 0 < y) (ha : 0 < a) :
    log ((y+1)/a) + 1/(2*(y+1)) ≤ log (y/a) + 1/(2*y) + 1/(y+1) := by
  have h := logTrap ((y+1)/y) ((one_le_div hy).mpr (by linarith))
  have he : (((y+1)/y)-1/((y+1)/y))/2 = 1/(2*y)+1/(2*(y+1)) := by
    field_simp
    ring
  rw [he, Real.log_div (by positivity) hy.ne'] at h
  rw [Real.log_div (by positivity) ha.ne', Real.log_div hy.ne' ha.ne']
  have e : 1/(y+1) = 2*(1/(2*(y+1))) := by field_simp
  linarith

lemma cappedHarmonic (n a : ℕ) (ha : 0 < a) (hn : a ≤ n) :
    log ((n:ℝ)/a) + 1 - 1/(2*(a:ℝ)) + 1/(2*(n:ℝ)) ≤
      ∑ r ∈ range n, 1 / max (a:ℝ) ((r:ℝ)+1) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  induction n, hn using Nat.le_induction with
  | base =>
    calc
      _ = ∑ _r ∈ range a, (1:ℝ)/a := by
        rw [div_self ha'.ne', Real.log_one, sum_const, card_range, nsmul_eq_mul]
        field_simp
        ring
      _ ≤ ∑ r ∈ range a, 1 / max (a:ℝ) ((r:ℝ)+1) := by
        apply le_of_eq
        apply sum_congr rfl
        intro r hr
        rw [max_eq_left (by exact_mod_cast mem_range.mp hr : (r:ℝ)+1 ≤ a)]
  | succ n hn ih =>
    have hn' : (a:ℝ) ≤ n := by exact_mod_cast hn
    rw [sum_range_succ, max_eq_right (by linarith : (a:ℝ) ≤ (n:ℝ)+1)]
    push_cast
    linarith [logStep n a (by linarith) ha']

lemma rankSum (n a : ℕ) (ha : 0 < a) (hn : a ≤ n) :
    (n:ℝ)*(log (n/a:ℝ)-1/(2*(a:ℝ))) ≤
      ∑ r ∈ range n, (((n:ℝ)-(r+1))/max (a:ℝ) ((r:ℝ)+1)) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn' : (a:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)*(∑ r ∈ range n, 1 / max (a:ℝ) ((r:ℝ)+1)) - n := by
      have h := cappedHarmonic n a ha hn
      have h' : 0 ≤ 1/(2*(n:ℝ)) := by positivity
      linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n),
        mul_nonneg (Nat.cast_nonneg n) h']
    _ = ∑ r ∈ range n, ((n:ℝ)*(1/max (a:ℝ) ((r:ℝ)+1))-1) := by
      rw [sum_sub_distrib, ← mul_sum]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      have h := le_max_right (a:ℝ) ((r:ℝ)+1)
      have hu : 0 < max (a:ℝ) ((r:ℝ)+1) := by positivity
      field_simp
      linarith

lemma scale (x n a m s w e : ℝ)
    (hx : 0 < x) (hn : 0 < n) (ha : 0 < a) (hm : 1 ≤ m) (hL : 0 < log x)
    (hb : log (a * log x) + 1/(2*a) ≤ log x / (2*m))
    (hc : x*(log x + 1) ≤ n * log x ^ 2)
    (hw : n*(log (n/a)-1/(2*a)) ≤ w)
    (he : s + (2*log x - x/n)*w + x*(1/2 - 1/(2*a) - 3/m) ≤ log x ^ 2 * e) :
    s + x*(log x - log (a*log x) + 5/2 - 1/a - 4/m) ≤ log x ^ 2 * e := by
  have hmpos : 0 < m := by linarith
  have hN : x ≤ n * log x := by
    apply le_of_mul_le_mul_right _ hL
    linarith
  have hlink : log x ≤ log (n/a) + log (a * log x) := by
    rw [← Real.log_mul (by positivity) (by positivity),
      show n/a*(a*log x)=n*log x by field_simp]
    exact Real.log_le_log hx hN
  have hA : (1-1/(2*m))*log x ≤ log (n/a)-1/(2*a) := by
    rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  have hnonneg : 0 ≤ 2*log x-x/n := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hn]
    nlinarith
  have ht := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hN)
  have hv := mul_le_mul_of_nonneg_left hw hnonneg
  rw [← mul_assoc, show (2*log x-x/n)*n = 2*n*log x-x by field_simp] at hv
  have hp : x ≤ (n*log x-x)*log x := by linarith
  have hm' : 0 ≤ 1-1/(2*m) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq := mul_le_mul_of_nonneg_left hp hm'
  have hxl := mul_le_mul_of_nonneg_left hlink hx.le
  rw [show 1/a = 2*(1/(2*a)) by field_simp,
    show 4/m = 3/m + 2*(1/(2*m)) by field_simp; ring]
  linarith only [he, ht, hv, hq, hxl]

lemma smallLog (a m : ℝ) (ha : 0 < a) (hm : 0 < m) :
    ∀ᶠ x : ℝ in atTop, log (a * log x) + 1/(2*a) ≤ log x / (2*m) := by
  have h : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [(h.comp Real.tendsto_log_atTop).eventually
      (gt_mem_nhds (show 0 < (1:ℝ)/(4*m) by positivity)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*m*(log a + 1/(2*a))))]
    with x ht hx hg
  change log (log x) / log x < 1/(4*m) at ht
  rw [Real.log_mul ha.ne' hx.ne']
  have hh := (div_lt_iff₀ hx).mp ht
  have hs : log a + 1/(2*a) ≤ log x/(4*m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [show log x/(2*m) = log x/(4*m) + 1/(4*m)*log x by field_simp; ring]
  linarith

/-- Any fixed cutoff a and precision m are allowed. This estimate uses no
    information about simultaneous primality of two numbers. -/
lemma transfer (h2 : H2) (a m : ℕ) (ha : 0 < a) (hm : 0 < m) :
    ∀ᶠ x : ℝ in atTop,
      let ps := (range (Nat.floor x + 1)).filter Nat.Prime
      (∑ p ∈ ps, ∑ q ∈ ps.filter (· < p),
        (max 0 (log x - ((p : ℝ) - q) / a)) ^ 2 / ((p : ℝ) - q)) +
      x*(log x - log (a*log x) + 5/2 - 1/a - 4/m) ≤ log x ^ 2 * energy x := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  filter_upwards [quantiles h2 a m ha hm, smallLog a m ha' hm', eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with x hd hb hx hL
  obtain ⟨n,p,hn,hmono,hpr,hc,hp⟩ := hd
  have hn' : (0:ℝ) < n := by exact_mod_cast (Nat.mul_pos hm ha).trans_le hn
  have han : a ≤ n := (Nat.le_mul_of_pos_left a hm).trans hn
  refine scale x n a m _ _ (energy x) hx hn' ha' (by exact_mod_cast hm) hL hb hc
    (rankSum n a ha han) ?_
  dsimp only [energy]
  rw [← hpr,
    byIndex (fun p q => (max 0 (log x - ((p:ℝ)-q)/a))^2 / ((p:ℝ)-q)) n p hmono,
    byIndex (fun p q => 1 / ((p:ℝ)-q)) n p hmono]
  refine layers n a m ha hm (fun i => (p i : ℝ)) x (log x) hn hx ?_ ?_
  · intro i hi j hj h
    exact Nat.cast_lt.mpr (hmono hi hj h)
  · exact fun i hi => ⟨Nat.cast_nonneg _, hp i hi⟩

lemma quantitative (h1 : H1) (h2 : H2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, x*(log x+c) ≤ log x ^ 2 * energy x := by
  obtain ⟨a,δ,ha,hδ,hs⟩ := h1
  obtain ⟨m,hm⟩ := exists_nat_gt (8/δ)
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
  have ht : 4/(m:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ hm']
    linarith [(div_lt_iff₀ hδ).mp hm]
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [hs, transfer h2 a m ha (by exact_mod_cast hm'), eventually_gt_atTop 0]
    with x h h' hx
  dsimp only at h h'
  linarith only [h, h', mul_le_mul_of_nonneg_left ht hx.le]

theorem main : H1 → H2 → type_of% @OMA.S_mo_464361_c2.main := by
  intro h1 h2
  obtain ⟨c,hc,he⟩ := quantitative h1 h2
  apply tendsto_atTop.2
  intro b
  have h : Tendsto (fun x : ℝ => log x ^ 4 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have ht : Tendsto (fun x : ℝ => (b/c)^2 * (log x ^ 4 / x)) atTop (𝓝 0) := by
    simpa using h.const_mul ((b/c)^2)
  filter_upwards [he, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds zero_lt_one)] with x hE hx hL hb
  rw [← mul_div_assoc, div_lt_iff₀ hx, one_mul] at hb
  have ha : b/c * log x^2 ≤ Real.sqrt x := by
    nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at ha
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hx)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < log x ^ 2 by positivity)
  have hr : log x ^ 2 * (x/log x) = x*log x := by field_simp
  have hs : Real.sqrt x * c * Real.sqrt x = x*c := by
    rw [mul_right_comm, Real.mul_self_sqrt hx.le]
  linarith [mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg x)]

end OMA.R_mo_464361_c2_R1
