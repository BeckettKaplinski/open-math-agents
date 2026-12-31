import OMAReductions.R_oeis_a284670_R1_H2_R2

/-! Uniform short-interval bounds for decimal digit omissions in powers of five. -/

namespace OMA.R_oeis_a284670_R1_H2_R2_H2_R1

open Nat Finset

lemma gap {r k l : ℕ} (kl : k < l)
    (eq : 5^k ≡ 5^l [MOD 2^(r+2)]) : 2^r ≤ l-k := by
  let j := l-k
  have cp : (2^(r+2)).Coprime (5^k) :=
    ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  have h : 1 ≡ 5^j [MOD 2^(r+2)] := by
    apply Nat.ModEq.cancel_left_of_coprime cp
    rw [mul_one, ← pow_add, show k+j=l by unfold j; omega]
    exact eq
  have dv : (2:ℤ)^(r+2) ∣ 5^j - 1^j := by
    simpa using h.dvd
  rw [pow_dvd_iff_le_emultiplicity, Int.two_pow_sub_pow' j (by decide) (by decide),
    show (5:ℤ)-1 = 2^2 by decide,
    emultiplicity_pow_self (by decide) Int.prime_two.not_isUnit,
    add_comm r 2, ENat.natCast_add, ENat.add_le_add_iff_left (by simp)] at dv
  rw [← pow_dvd_iff_le_emultiplicity] at dv
  have dvd : 2^r ∣ j := by exact_mod_cast dv
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt kl) dvd

lemma grid (r k : ℕ) :
    5^k % 10^(r+2) ≡ 5^k [MOD 4*5^(r+2)] := by
  apply (Nat.mod_modEq ..).of_dvd
  rw [show (10:ℕ) = 2*5 by decide, mul_pow]
  exact mul_dvd_mul (show 4 ∣ 2^(r+2) from
    pow_dvd_pow 2 (show 2 ≤ r+2 by omega)) (dvd_refl _)

lemma space {r k l : ℕ} (hk : r+2 ≤ k) (hl : r+2 ≤ l) :
    5^k % 10^(r+2) ≡ 5^l % 10^(r+2) [MOD 4*5^(r+2)] := by
  refine (grid r k).trans (Nat.ModEq.trans ?_ (grid r l).symm)
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 4 5 by decide).pow_right _)]
  constructor
  · have g : 5 ≡ 1 [MOD 4] := by decide
    have a := g.pow k
    have b := g.pow l
    rw [one_pow] at a b
    exact a.trans b.symm
  · exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 5 hk)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 5 hl)).symm

lemma suffix_injective {r s k l : ℕ} (ks : s ≤ k) (ls : s ≤ l)
    (ke : k < s + 2^r) (le : l < s + 2^r)
    (he : 5^k % 10^(r+2) = 5^l % 10^(r+2)) : k = l := by
  have eq : 5^k ≡ 5^l [MOD 2^(r+2)] := by
    apply Nat.ModEq.of_dvd _ (show 5^k ≡ 5^l [MOD 10^(r+2)] from he)
    exact pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _
  rcases lt_trichotomy k l with h|h|h
  · have := gap h eq; omega
  · exact h
  · have := gap h eq.symm; omega

lemma read_block {x y t n : ℕ}
    (h : ∀ i < n, x / 10^(t+i) % 10 = y / 10^(t+i) % 10) :
    x / 10^t % 10^n = y / 10^t % 10^n := by
  induction n generalizing t with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have low := h 0 (by omega)
    have high := ih (t := t+1) (by
      intro i hi
      rw [show t+1+i = t+(i+1) by omega]
      exact h (i+1) (by omega))
    rw [add_zero] at low
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at high
    rw [Nat.pow_succ']
    have a := Nat.div_add_mod (x / 10^t % (10 * 10^n)) 10
    have b := Nat.div_add_mod (y / 10^t % (10 * 10^n)) 10
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right ..)] at a b
    omega

/-- A block of n digits at the upper end of the last r+2 digits
determines the exponent inside an interval of length 2^r. -/
lemma separate {s r n k l : ℕ} (start : r+2 ≤ s) (len : n ≤ r+2)
    (wide : 2^r ≤ 10^n) (hk : k ∈ Ico s (s+2^r)) (hl : l ∈ Ico s (s+2^r))
    (h : ∀ i < n, 5^k / 10^(r+2-n+i) % 10 = 5^l / 10^(r+2-n+i) % 10) :
    k = l := by
  obtain ⟨ks,ke⟩ := mem_Ico.mp hk
  obtain ⟨ls,le⟩ := mem_Ico.mp hl
  apply suffix_injective ks ls ke le
  apply (space (start.trans ks) (start.trans ls)).eq_of_abs_lt
  have ht : 10^(r+2-n) * 10^n = (10:ℕ)^(r+2) := by
    rw [← pow_add, Nat.sub_add_cancel len]
  have bound : 10^(r+2-n) ≤ 4 * 5^(r+2) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^r)
    refine (Nat.mul_le_mul_left _ wide).trans ?_
    rw [ht, show (10:ℕ) = 2*5 by decide, mul_pow, pow_add 2 r 2]
    exact le_of_eq (by ring)
  have eq := read_block h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ht] at eq
  have a := Nat.div_add_mod (5^k % 10^(r+2)) (10^(r+2-n))
  have b := Nat.div_add_mod (5^l % 10^(r+2)) (10^(r+2-n))
  rw [eq] at a
  have x := Nat.mod_lt (5^k % 10^(r+2)) (by positivity : 0 < (10:ℕ)^(r+2-n))
  have y := Nat.mod_lt (5^l % 10^(r+2)) (by positivity : 0 < (10:ℕ)^(r+2-n))
  rw [abs_lt]
  omega

lemma count_omit {s r n d : ℕ} (start : r+2 ≤ s) (len : n ≤ r+2)
    (wide : 2^r ≤ 10^n) (hd : d < 10) :
    #((Ico s (s+2^r)).filter fun k =>
      ∀ i : Fin (r+2), 5^k / 10^i.val % 10 ≠ d) ≤ 9^n := by
  let S := (Ico s (s+2^r)).filter fun k =>
    ∀ i : Fin (r+2), 5^k / 10^i.val % 10 ≠ d
  let D := (range 10).erase d
  let f : ↥S → Fin n → ↥D := fun k i =>
    ⟨5^k.val / 10^(r+2-n+i.val) % 10,
      mem_erase.mpr ⟨(mem_filter.mp k.property).2 ⟨r+2-n+i.val,by omega⟩,
        mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply separate start len wide (mem_filter.mp a.property).1 (mem_filter.mp b.property).1
    intro i hi
    exact congrArg Subtype.val (congrFun eq ⟨i,hi⟩)
  have h := Fintype.card_le_of_injective f inj
  have c : #D = 9 := by
    unfold D
    rw [card_erase_of_mem (mem_range.mpr hd),card_range]
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, c, Fintype.card_fin] at h
  exact h

lemma decimal_split {x m d : ℕ} (big : 10^m ≤ x) :
    d ∈ Nat.digits 10 x ↔ (∃ i : Fin m, x / 10^i.val % 10 = d) ∨
      d ∈ Nat.digits 10 (x / 10^m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have nz : x ≠ 0 := by exact (lt_of_lt_of_le (by positivity) big).ne'
    have sm : 10^m ≤ x/10 := by
      rw [Nat.le_div_iff_mul_le (by decide), ← pow_succ]
      exact big
    rw [digits_eq_cons_digits_div (by decide) nz, List.mem_cons, ih sm,
      Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rw [Fin.exists_fin_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, Nat.div_one,
      Nat.div_div_eq_div_mul, Nat.pow_succ']
    tauto

lemma long_enough {m k : ℕ} (h : 2*m ≤ k) : 10^m ≤ 5^k := by
  calc
    10^m ≤ (5^2)^m := Nat.pow_le_pow_left (by decide) _
    _ = 5^(2*m) := (pow_mul ..).symm
    _ ≤ 5^k := Nat.pow_le_pow_right (by decide) h

lemma fit {r : ℕ} (hr : 19 ≤ r) : 2*(r+2) ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ]; omega

lemma all_ten (k : ℕ) : OMA.S_oeis_a284670.P k ↔
    ∀ d < 10, d ∈ Nat.digits 10 (5^k) := by
  unfold OMA.S_oeis_a284670.P
  constructor
  · intro h d hd
    rw [← List.mem_toFinset, h, mem_range]
    exact hd
  · intro h
    ext d
    rw [List.mem_toFinset, mem_range]
    exact ⟨digits_lt_base (by decide),h d⟩

/-- In a dyadic interval only these exceptional ranks need inspection. -/
def H1 : Prop :=
  ∀ r : ℕ, 19 ≤ r → ∀ d < 10,
    #((Ico (2^r) (2^r + 2^r)).filter fun k =>
      ∀ i : Fin (r+2), 5^k / 10^i.val % 10 ≠ d) ≤ 9^(Nat.log 10 (2^r)+1)

theorem sparse : H1 := by
  intro r hr d hd
  have len : Nat.log 10 (2^r) ≤ r := by
    have e := Nat.log_mono_right (b := 10) (Nat.pow_le_pow_left (by decide : 2 ≤ 10) r)
    rwa [Nat.log_pow (by decide)] at e
  have := fit hr
  exact count_omit (by omega) (by omega) (Nat.lt_pow_succ_log_self (by decide) _).le hd

/-- Check only the digits strictly above the suffix at each of the listed ranks. -/
def H2 : Prop :=
  ∀ r : ℕ, 19 ≤ r → ∀ d < 10,
    let S := (Ico (2^r) (2^r + 2^r)).filter fun k =>
      ∀ i : Fin (r+2), 5^k / 10^i.val % 10 ≠ d
    ∀ i : Fin S.card, i.val < 9^(Nat.log 10 (2^r)+1) →
      let k := S.orderEmbOfFin rfl i
      1000000 < k → d ∈ Nat.digits 10 (5^k / 10^(r+2))

theorem main : H1 → H2 → OMA.R_oeis_a284670_R1_H2_R2.H2 := by
  intro count check k hk
  let r := Nat.log 2 k
  have hr : 19 ≤ r := Nat.le_log_of_pow_le (by decide)
    (le_trans (by decide : 2^19 ≤ 1000000) hk.le)
  have lo : 2^r ≤ k := Nat.pow_log_le_self _ (by omega)
  have hi : k < 2^r + 2^r := by
    have a : k < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) k
    rwa [pow_succ, mul_two] at a
  rw [all_ten]
  intro d hd
  rw [decimal_split (long_enough ((fit hr).trans lo))]
  apply or_iff_not_imp_left.mpr
  intro miss
  let S := (Ico (2^r) (2^r + 2^r)).filter fun x =>
    ∀ i : Fin (r+2), 5^x / 10^i.val % 10 ≠ d
  have mem : k ∈ S :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,fun i e => miss ⟨i,e⟩⟩
  have ex : k ∈ Set.range (S.orderEmbOfFin (k := S.card) rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact mem
  obtain ⟨i,hi'⟩ := ex
  have out := check r hr d hd i (lt_of_lt_of_le i.isLt (count r hr d hd))
  change 1000000 < S.orderEmbOfFin rfl i →
    d ∈ Nat.digits 10 (5^(S.orderEmbOfFin rfl i) / 10^(r+2)) at out
  rw [hi'] at out
  exact out hk

theorem exact_split : OMA.R_oeis_a284670_R1_H2_R2.H2 ↔ H2 := by
  refine ⟨?_, main sparse⟩
  intro h r hr d hd S i _ k hk
  have a : k ∈ S := S.orderEmbOfFin_mem rfl i
  obtain ⟨hi,miss⟩ := mem_filter.mp a
  have lo := (mem_Ico.mp hi).1
  have digit := (all_ten k).mp (h k hk) d hd
  rw [decimal_split (long_enough ((fit hr).trans lo))] at digit
  exact digit.resolve_left fun ⟨j,e⟩ => miss j e

/-- Local uniform bound for a dyadic interval. -/
theorem local_bound {s r n : ℕ} (hs : 2*(r+2) ≤ s)
    (hn : n ≤ r+2) (hw : 2^r ≤ 10^n) :
    #((Ico s (s+2^r)).filter fun k => (Nat.digits 10 (5^k)).toFinset ≠ range 10)
      ≤ 10*9^n := by
  let B := fun d : ℕ => (Ico s (s+2^r)).filter fun k =>
    ∀ i : Fin (r+2), 5^k / 10^i.val % 10 ≠ d
  refine le_trans (b := #((range 10).biUnion B)) (card_le_card ?_) ?_
  · intro k hk
    obtain ⟨hi,h⟩ := mem_filter.mp hk
    change ¬OMA.S_oeis_a284670.P k at h
    rw [all_ten] at h
    push Not at h
    obtain ⟨d,hd,miss⟩ := h
    rw [decimal_split (long_enough (hs.trans (mem_Ico.mp hi).1))] at miss
    exact mem_biUnion.mpr ⟨d, mem_range.mpr hd, mem_filter.mpr ⟨hi,
      fun i e => miss (.inl ⟨i,e⟩)⟩⟩
  · apply card_biUnion_le.trans
    have bound := sum_le_card_nsmul (range 10) (fun d => #(B d)) (9^n) (fun d hd =>
      count_omit (by omega : r+2 ≤ s) hn hw (mem_range.mp hd))
    simpa only [card_range, smul_eq_mul] using bound

/-- The number of exceptions in any interval of length at most 10^n
is O(9^n), with constants independent of the location. -/
theorem interval (s m n : ℕ) (hm : m ≤ 10^n) :
    #((Ico s (s+m)).filter fun k => (Nat.digits 10 (5^k)).toFinset ≠ range 10)
      ≤ 8*n + 4 + 20*9^n := by
  let r := Nat.log 2 (10^n)
  have pos : (10:ℕ)^n ≠ 0 := by positivity
  have hw : 2^r ≤ 10^n := Nat.pow_log_le_self _ pos
  have hn : n ≤ r := Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left (by decide) _)
  have hr : r ≤ 4*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact hw.trans (Nat.pow_le_pow_left (by decide) _)
  have span : m ≤ 2^r + 2^r := by
    have g := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (10^n)
    rw [pow_succ, mul_two] at g
    exact hm.trans g.le
  let t := max s (2*(r+2))
  let B := fun a : ℕ => (Ico a (a+2^r)).filter fun k =>
    (Nat.digits 10 (5^k)).toFinset ≠ range 10
  have L : #(B t) ≤ 10*9^n := local_bound (le_max_right ..) (by omega) hw
  have R : #(B (t+2^r)) ≤ 10*9^n :=
    local_bound ((le_max_right ..).trans (Nat.le_add_right ..)) (by omega) hw
  refine le_trans (b := #(range (2*(r+2)) ∪ (B t ∪ B (t+2^r)))) (card_le_card ?_) ?_
  · intro k hk
    obtain ⟨hi,h⟩ := mem_filter.mp hk
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [mem_union, mem_range, mem_union]
    by_cases h0 : k < 2*(r+2)
    · exact Or.inl h0
    have ht : t ≤ k := max_le a (by omega)
    have ts : s ≤ t := le_max_left ..
    by_cases small : k < t + 2^r
    · exact .inr (.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,small⟩,h⟩))
    · exact .inr (.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h⟩))
  · apply (card_union_le ..).trans
    rw [card_range]
    have := card_union_le (B t) (B (t+2^r))
    omega

/-- The exceptions have upper Banach density zero. -/
theorem uniform_density (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s m : ℕ, N ≤ m →
      (#((Ico s (s+m)).filter fun k =>
        (Nat.digits 10 (5^k)).toFinset ≠ range 10) : ℝ) ≤ ε*m := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε/288 by positivity)
    (show (9:ℝ)/10 < 1 by norm_num)
  refine ⟨10^j, ?_⟩
  intro s m hm
  let n := Nat.log 10 m
  have pos : m ≠ 0 := (lt_of_lt_of_le (by positivity) hm).ne'
  have mn : m ≤ 10^(n+1) := (Nat.lt_pow_succ_log_self (by decide) m).le
  have nm : 10^n ≤ m := Nat.pow_log_le_self _ pos
  have jn : j ≤ n := Nat.le_log_of_pow_le (by decide) hm
  have est : 8*(n+1)+4+20*9^(n+1) ≤ 288*9^n := by
    have a := (Nat.lt_two_pow_self (n := n)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 9) n)
    rw [pow_succ]
    omega
  have e : (9:ℝ)^n / 10^n < ε/288 := by
    rw [← div_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) jn) hj
  have h := (div_lt_div_iff₀ (by positivity : (0:ℝ) < 10^n) (by norm_num : (0:ℝ)<288)).mp e
  have g : (10:ℝ)^n ≤ m := by exact_mod_cast nm
  calc
    _ ≤ 288*(9:ℝ)^n := by exact_mod_cast (interval s m (n+1) mn).trans est
    _ ≤ ε*10^n := by linarith
    _ ≤ ε*m := mul_le_mul_of_nonneg_left g hε.le

open OMA.S_oeis_a284670

lemma slack (t : ℕ) (ht : 36 ≤ t) :
    10 * (8*t + 4 + 20*9^t) ≤ 9 * 10^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ, pow_succ]
    omega

set_option maxRecDepth 4096 in
/-- A two-sided quantitative bound for the original one-indexed sequence,
without assuming the conjecture. The left inequality is the predicted
value, and the possible excess is sublinear. -/
theorem sequence_bounds (n : ℕ) (hn : 25 < n) :
    let t := max 36 (Nat.log 10 n + 2)
    n + 40 ≤ a n ∧ a n < n + (8*t + 4 + 20*9^t) := by
  intro t
  let : DecidablePred P := fun k =>
    inferInstanceAs (Decidable ((Nat.digits 10 (5^k)).toFinset = range 10))
  let cost := 8*t + 4 + 20*9^t
  have size : n + cost ≤ 10^t := by
    have h : 10*n ≤ 10^t := by
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 10)
        (show Nat.log 10 n + 2 ≤ t from le_max_right ..))
      rw [show Nat.log 10 n + 2 = (Nat.log 10 n + 1)+1 by omega, Nat.pow_succ']
      exact Nat.mul_le_mul_left 10 (Nat.lt_pow_succ_log_self (by decide) n).le
    have g := slack t (le_max_left ..)
    unfold cost
    omega
  have many : n-1 < Nat.count P (n+cost) := by
    have h := interval 0 (n+cost) t size
    rw [zero_add,Nat.Ico_zero_eq_range] at h
    have h' := Finset.card_filter_add_card_filter_not (s := range (n+cost)) P
    rw [card_range, ← Nat.count_eq_card_filter_range] at h'
    change #((range (n+cost)).filter fun k => ¬ P k) ≤ cost at h
    omega
  have idx : Nat.count P (a n) = n-1 :=
    Nat.count_nth fun hf => many.trans_le (Nat.count_le_card hf _)
  have ini : Nat.count P 66 = 25 := by decide +kernel
  have big : 66 ≤ a n := by
    by_contra! g
    have h := Nat.count_monotone P g.le
    have eq : Nat.count P (a n) = Nat.count P 66 := by omega
    have y : P (a n) := by
      by_cases inf : (Set.ofPred P).Finite
      · exact Nat.nth_mem_of_lt_card inf (many.trans_le (Nat.count_le_card inf _))
      · exact Nat.nth_mem_of_infinite inf _
    have yi := Nat.nth_count y
    have z : P 66 := by
      change (Nat.digits 10 (5^66)).toFinset = range 10
      decide +kernel
    rw [eq, Nat.nth_count z] at yi
    omega
  have num := Nat.count_add P 66 (a n - 66)
  rw [Nat.add_sub_of_le big,idx,ini] at num
  have upper := Nat.count_le (fun k => P (66+k)) (n := a n-66)
  exact ⟨by omega, Nat.nth_lt_of_lt_count many⟩

/-- In particular the proposed affine formula holds to leading order. -/
theorem asymptotic :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ε/2000 by positivity)
    (show (9:ℝ)/10 < 1 by norm_num)
  refine ⟨max 26 (10^(max 36 j)), ?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := max_le_iff.mp hn
  let u := Nat.log 10 n
  have hu : max 36 j ≤ u := Nat.le_log_of_pow_le (by decide) hi
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have nm : (10:ℝ)^u ≤ n := by
    exact_mod_cast (Nat.pow_log_le_self 10 (show n ≠ 0 by omega))
  have e : (9:ℝ)^u / 10^u < ε/2000 := by
    rw [← div_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((le_max_right ..).trans hu)) hj
  have g := (div_lt_div_iff₀ (by positivity : (0:ℝ) < 10^u) (by norm_num : (0:ℝ)<2000)).mp e
  obtain ⟨lower,upper⟩ := sequence_bounds n (by omega)
  have est : a n < n + 2000*9^u := by
    have ub := (Nat.lt_two_pow_self (n := u)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 9) u)
    rw [show max 36 (Nat.log 10 n+2) = u+2 by change max 36 (u+2) = u+2; omega,
      pow_add, show (9:ℕ)^2 = 81 by decide] at upper
    omega
  have ra : (n:ℝ) ≤ a n := by exact_mod_cast (show n ≤ a n by omega)
  have rb : (a n:ℝ) < n + 2000*(9:ℝ)^u := by exact_mod_cast est
  change dist ((a n:ℝ) / n) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    rw [lt_div_iff₀ np]
    linarith [mul_pos he np]
  · apply sub_lt_iff_lt_add.mpr
    rw [div_lt_iff₀ np]
    linarith [mul_le_mul_of_nonneg_left nm he.le]

end OMA.R_oeis_a284670_R1_H2_R2_H2_R1
