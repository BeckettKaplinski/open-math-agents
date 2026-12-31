import OMAReductions.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Five interior representations with an optimal bound on the index prime

For every n in [4001, 262144], there are five strictly increasing choices
of p in [13, 10039] with p+3 ≤ n that satisfy all three prime conditions.
There is no restriction on the primality of 2*n+1. Both constants are
best possible. The reverse checks are at 4395 and 78294.

For the indexed prime, adapt the factorial gcd and block count idea of
the preceding H1 through 10000 (main blob b2e17ca1). We count only odd
candidates after 2. The positive table and the exclusions in the reverse
checks use the same verified ranks. The other prime, 2*(n-p)+1, uses a
separate bit sieve. At a fixed n, imagine the product with one factor T
for every successful p and 1 otherwise. Its order at zero counts distinct
p. We keep the five threshold sets of that order, always reading the
previous layer before inserting p.
-/

namespace OMA.IndexedLayers

private def test (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.gcd (min 396 (n-1)).factorial == 1)

private theorem prime_passes {n : ℕ} (h : n.Prime) : test n = true := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h.two_le, h.coprime_factorial_of_lt (by have := h.two_le; omega)⟩

private theorem test_iff (n : ℕ) (hn : n ≤ 156589) : test n = true ↔ n.Prime := by
  refine ⟨fun h => ?_, prime_passes⟩
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h₂, e⟩ := h
  by_contra hnp
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  rw [pow_two] at hs
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle : n.minFac ≤ 396 := by
    by_contra! hlt
    have := Nat.mul_le_mul hlt hlt
    omega
  have hlt : n.minFac < n := by
    have := Nat.mul_le_mul_left n.minFac hp.two_le
    omega
  have hd := Nat.dvd_factorial hp.pos (show n.minFac ≤ min 396 (n-1) by omega)
  exact hp.not_dvd_one (e ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)

private def subtotal (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => subtotal a k + if test (2*(a+k)+3) then 1 else 0

private theorem subtotal_ok (a k : ℕ) (h : 2*(a+k)+3 ≤ 105251) :
    Nat.count Nat.Prime (2*a+3) + subtotal a k = Nat.count Nat.Prime (2*(a+k)+3) := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih =>
    have he : ¬ (2*(a+k)+3+1).Prime := fun hp => by
      have := hp.eq_two_or_odd
      omega
    rw [subtotal, ← Nat.add_assoc, ih (by omega),
      show 2*(a+(k+1))+3 = 2*(a+k)+3+1+1 by omega,
      Nat.count_succ Nat.Prime (n := 2*(a+k)+3+1), Nat.count_succ Nat.Prime (n := 2*(a+k)+3)]
    simp only [he, if_false, Nat.add_zero, test_iff (2*(a+k)+3) (by omega)]

private def blocks : ℕ → ℕ
  | 0 => 1
  | j+1 => blocks j + subtotal (j*128) 128

private theorem blocks_ok (j : ℕ) (h : 2*(j*128)+3 ≤ 105251) :
    blocks j = Nat.count Nat.Prime (2*(j*128)+3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [blocks, ih (by omega), subtotal_ok _ _ (by omega), Nat.succ_mul j 128]

private def below (m : ℕ) : ℕ :=
  let j := (m-3)/2
  blocks (j/128) + subtotal (j/128*128) (j%128)

private theorem below_ok {m : ℕ} (lo : 3 ≤ m) (hi : m ≤ 105251) (ho : m % 2 = 1) :
    below m = Nat.count Nat.Prime m := by
  unfold below
  dsimp only
  rw [blocks_ok _ (by omega), subtotal_ok _ _ (by omega)]
  congr 1
  omega

private def ranked (p m : ℕ) : Bool :=
  decide (3 ≤ m) && decide (m ≤ 105251) && test m && (below m == p+1)

private theorem ranked_ok {p m : ℕ} (h : ranked p m = true) :
    Nat.nth Nat.Prime (p+1) = m ∧ m ≤ 105251 := by
  simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨lo, hi⟩, ht⟩, hc⟩ := h
  have hm := (test_iff m (by omega)).mp ht
  rw [below_ok lo hi (hm.eq_two_or_odd.resolve_left (by omega))] at hc
  rw [← hc]
  exact ⟨Nat.nth_count hm, hi⟩

private def table : List (ℕ × ℕ) :=
  [
    (31, 137), (41, 191), (43, 197), (47, 227), (67, 347), (79, 419),
    (107, 599), (199, 1229), (223, 1427), (251, 1607), (263, 1697), (311, 2081),
    (313, 2087), (461, 3299), (467, 3329), (499, 3581), (577, 4229), (599, 4421),
    (641, 4787), (727, 5519), (743, 5657), (797, 6131), (911, 7127), (919, 7211),
    (929, 7307), (1163, 9419), (1187, 9629), (1277, 10457), (1303, 10709), (1429, 11939),
    (1433, 11969), (1447, 12107), (1613, 13679), (1619, 13709), (1621, 13721), (1637, 13877),
    (1783, 15287), (1789, 15329), (1823, 15647), (1831, 15731), (1867, 16067), (1879, 16187),
    (1997, 17387), (2029, 17681), (2039, 17789), (2089, 18251), (2309, 20477), (2341, 20807),
    (2357, 20981), (2381, 21191), (2423, 21599), (2447, 21839), (2467, 22037), (2521, 22571),
    (2539, 22739), (2689, 24179), (2789, 25307), (2857, 25997), (2971, 27107), (3089, 28409),
    (3163, 29129), (3217, 29669), (3271, 30269), (3373, 31319), (3433, 32027), (3491, 32561),
    (3671, 34367), (3733, 35051), (3833, 36107), (3863, 36467), (3947, 37307), (3989, 37691),
    (4013, 37991), (4139, 39341), (4349, 41609), (4397, 42071), (4703, 45341), (4723, 45587),
    (4783, 46271), (4787, 46307), (4831, 46769), (4969, 48311), (5051, 49169), (5099, 49667),
    (5261, 51437), (5323, 52067), (5333, 52181), (5413, 53087), (5431, 53267), (5531, 54401),
    (5581, 54917), (5737, 56597), (5801, 57221), (5813, 57347), (5827, 57527), (6007, 59441),
    (6073, 60167), (6079, 60257), (6113, 60659), (6173, 61379), (6317, 62987), (6427, 64187),
    (6473, 64781), (6481, 64877), (6547, 65579), (6599, 66107), (6659, 66851), (6701, 67271),
    (6763, 67931), (6793, 68279), (6803, 68447), (6827, 68711), (6841, 68879), (6899, 69497),
    (6911, 69737), (7027, 70979), (7151, 72269), (7243, 73361), (7457, 75707), (7487, 76079),
    (7603, 77417), (7723, 78779), (7951, 81281), (8017, 82007), (8081, 82721), (8161, 83639),
    (8167, 83717), (8219, 84347), (8273, 84977), (8293, 85199), (8363, 86027), (8461, 87149),
    (8467, 87221), (8537, 87959), (8581, 88607), (8597, 88799), (8681, 89657), (8747, 90371),
    (8831, 91367), (8929, 92459), (9049, 93809), (9151, 94949), (9173, 95189), (9277, 96329),
    (9319, 96821), (9377, 97547), (9439, 98321), (9473, 98711), (9491, 98897), (9547, 99527),
    (9697, 101279), (9749, 101837), (9811, 102497), (9833, 102761), (9871, 103289), (9883, 103421),
    (9929, 103991), (10009, 104849), (10039, 105251)]

/- For each candidate that passes the p and q tests at a critical
target but fails the indexed test, supply the prime at index p+1. -/
private def exclusions : List (ℕ × ℕ) :=
  [
    (19, 73), (61, 307), (97, 523), (109, 607), (127, 727), (139, 811),
    (181, 1093), (211, 1303), (229, 1453), (277, 1801), (337, 2281), (349, 2371),
    (421, 2927), (433, 3037), (457, 3253), (463, 3307), (487, 3499), (571, 4159),
    (601, 4441), (607, 4483), (631, 4679), (643, 4793), (709, 5393), (751, 5717),
    (769, 5861), (823, 6337), (853, 6619), (859, 6679), (883, 6871), (907, 7079),
    (937, 7393), (967, 7639), (1009, 8039), (1033, 8243), (1051, 8423), (1069, 8599),
    (1171, 9467), (1201, 9749), (1231, 10039), (1237, 10093), (1297, 10651), (1321, 10883),
    (1381, 11471), (1423, 11897), (1471, 12329), (1483, 12437), (1489, 12491), (1549, 13009),
    (1567, 13183), (1609, 13627), (1657, 14071), (1699, 14533), (1741, 14879), (1747, 14939),
    (1759, 15077), (1777, 15241), (1801, 15439), (1873, 16103), (1933, 16741), (1951, 16931),
    (1987, 17299), (1999, 17393), (2011, 17491), (2083, 18199), (2113, 18457), (2137, 18743),
    (2161, 19037), (2179, 19231), (2203, 19447), (2221, 19597), (2239, 19801), (2251, 19927),
    (2269, 20089), (2281, 20177), (2287, 20249), (2293, 20327), (2311, 20483), (2371, 21107),
    (2389, 21283), (2437, 21739), (2473, 22079), (2557, 22937), (2617, 23557), (2671, 24029),
    (2713, 24469), (2731, 24683), (2749, 24889), (2767, 25087), (2791, 25321), (2851, 25933),
    (2917, 26627), (3001, 27481), (3019, 27697), (3049, 27953), (3067, 28123), (3079, 28289),
    (3121, 28663), (3187, 29347), (3229, 29833), (3253, 30103), (3259, 30139), (3319, 30809),
    (3331, 30911), (3361, 31219), (3457, 32251), (3529, 32941), (3541, 33049), (3547, 33107),
    (3583, 33487), (3691, 34583), (3709, 34747), (3739, 35089), (3847, 36269), (3889, 36697),
    (3907, 36871), (3919, 36973), (3931, 37097), (3967, 37501), (4057, 38501), (4093, 38867),
    (4099, 38923), (4111, 39079), (4129, 39229), (4201, 39989), (4219, 40177), (4261, 40699),
    (4297, 41077), (4327, 41381), (4339, 41513), (4363, 41737), (4423, 42331), (4519, 43321),
    (4621, 44491), (4639, 44647), (4663, 44893), (4789, 46327), (4801, 46471), (4993, 48541),
    (5023, 48859), (5443, 53401), (5521, 54293), (5563, 54679), (5569, 54767), (5641, 55621),
    (5653, 55717), (5749, 56713), (5779, 56993), (5791, 57131), (5851, 57781), (6091, 60397),
    (6133, 60889), (6211, 61751), (6379, 63649), (6451, 64499), (6469, 64709), (6553, 65629),
    (6673, 66977), (6991, 70583), (7159, 72353), (7219, 73019), (7309, 74101), (7369, 74747),
    (7393, 75013), (7411, 75223), (7459, 75721), (7573, 77081), (7639, 77731), (7741, 78941),
    (7879, 80527), (7963, 81401), (7993, 81737), (8089, 82787), (8191, 84047), (8209, 84223),
    (8233, 84467), (8311, 85411), (8353, 85853), (8443, 86939), (8521, 87751), (8539, 87973),
    (8623, 89051), (8761, 90523), (8863, 91753), (8971, 92863), (9001, 93229), (9013, 93323),
    (9091, 94291), (9109, 94463), (9133, 94747), (9199, 95443), (9241, 95911), (9433, 98251),
    (9511, 99089), (9601, 100153), (9613, 100297), (9643, 100621), (9721, 101527), (9931, 103997),
    (9949, 104179)]

private def valid (w : ℕ × ℕ) : Bool :=
  decide (13 ≤ w.1) && decide (w.1 ≤ 10039) && test w.1 &&
    ranked w.1 w.2 && test (w.2+2)

private def excluded (w : ℕ × ℕ) : Bool :=
  ranked w.1 w.2 && !(test (w.2+2))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem indices : table.all valid = true ∧ exclusions.all excluded = true := by
  decide +kernel

private def shifts := table.map Prod.fst

set_option maxRecDepth 4096 in
private theorem sorted : shifts.Pairwise (· < ·) := by decide +kernel

private def Eligible (p : ℕ) : Prop :=
  13 ≤ p ∧ p ≤ 10039 ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime

private theorem eligible {p : ℕ} (hp : p ∈ shifts) : Eligible p := by
  obtain ⟨⟨p,m⟩, hw, rfl⟩ := List.mem_map.mp hp
  have v := List.all_eq_true.mp indices.1 (p,m) hw
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨lo, hi⟩, h⟩, hr⟩, ht⟩ := v
  obtain ⟨he, hm⟩ := ranked_ok hr
  change Eligible p
  unfold Eligible
  rw [he]
  exact ⟨lo, hi, (test_iff p (by omega)).mp h, (test_iff (m+2) (by omega)).mp ht⟩

private theorem exclusion {p m : ℕ} (hw : (p,m) ∈ exclusions) :
    ¬ (Nat.nth Nat.Prime (p+1)+2).Prime := by
  have v := List.all_eq_true.mp indices.2 (p,m) hw
  simp only [excluded, Bool.and_eq_true, Bool.not_eq_true'] at v
  rw [(ranked_ok v.1).1]
  intro hp
  have := prime_passes hp
  simp [this] at v

/- Bit j denotes the odd integer 2*j+1. First mark each odd multiple
starting with 3*s, so that the prime s itself survives. A doubling
pass only needs to materialize shifts within the range of interest. -/
private def stripes (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let v := stripes s k
    if s * 2^k ≤ 262144 then v ||| (v <<< (s * 2^k)) else v

private theorem stripe {s t k : ℕ} (h : t < 2^k) (hb : s*t ≤ 262144) :
    (stripes s k).testBit (s*t) = true := by
  induction k generalizing t with
  | zero =>
    have ht : t = 0 := by simpa using h
    simp [stripes, ht]
  | succ k ih =>
    rw [stripes]
    by_cases ht : t < 2^k
    · have hv := ih ht hb
      split
      · simp only [Nat.testBit_or, hv, Bool.true_or]
      · exact hv
    · have hle := Nat.mul_le_mul_left s (Nat.le_of_not_lt ht)
      rw [if_pos (hle.trans hb), Nat.testBit_or, Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ← Nat.mul_sub]
      rw [pow_succ] at h
      exact ⟨hle, ih (by omega) ((Nat.mul_le_mul_left s (Nat.sub_le t _)).trans hb)⟩

private def mark (d : ℕ) := stripes (2*d+3) 19 <<< (3*d+4)

private def sift : ℕ → ℕ
  | 0 => ((1 <<< 262142) - 1) <<< 3
  | d+1 => let v := sift d; v ^^^ (v &&& mark d)

private def odds := sift 361

private theorem survives {j r : ℕ} (h : (sift r).testBit j = true) :
    3 ≤ j ∧ ∀ d < r, (mark d).testBit j ≠ true := by
  induction r with
  | zero =>
    rw [sift, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun _ hd => by omega⟩
  | succ r ih =>
    simp only [sift, Nat.testBit_xor, Nat.testBit_and] at h
    have keep : (sift r).testBit j = true ∧ (mark r).testBit j ≠ true := by
      simp at h
      exact ⟨h.1, by simp [h.2]⟩
    obtain ⟨hj, he⟩ := ih keep.1
    refine ⟨hj, fun d hd => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hlt
    · exact keep.2
    · exact he d hlt

private theorem odd_sound {j : ℕ} (hb : j ≤ 262144) (h : odds.testBit j = true) :
    3 ≤ j ∧ (2*j+1).Prime := by
  obtain ⟨h₃, he⟩ := survives (r := 361) h
  refine ⟨h₃, ?_⟩
  by_contra hnp
  let s := (2*j+1).minFac
  have hs : s.Prime := Nat.minFac_prime (by omega)
  have hlo := hs.two_le
  have hsq : s*s ≤ 2*j+1 := by
    rw [← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hnp
  have hs' : s ≤ 724 := by
    by_contra! hlt
    have := Nat.mul_le_mul hlt hlt
    omega
  obtain ⟨u, hu⟩ : s ∣ 2*j+1 := Nat.minFac_dvd _
  have hu' : 2 ≤ u := by
    by_contra! hv
    have := Nat.mul_le_mul_left s (show u ≤ 1 by omega)
    have := Nat.mul_le_mul_left s hlo
    omega
  have ho : Odd (s*u) := hu ▸ (show Odd (2*j+1) from ⟨j, rfl⟩)
  have ⟨os, ou⟩ := Nat.odd_mul.mp ho
  rw [Nat.odd_iff] at os ou
  let d := (s-3)/2
  let t := (u-3)/2
  have ds : s = 2*d+3 := by dsimp [d]; omega
  have tu : u = 2*t+3 := by dsimp [t]; omega
  have hj : j = 3*d+4 + (2*d+3)*t := by
    rw [ds, tu, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at hu
    omega
  apply he d (by omega)
  rw [mark, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    show j-(3*d+4) = (2*d+3)*t by omega]
  have ht := Nat.mul_le_mul_right t (show 1 ≤ 2*d+3 by omega)
  rw [one_mul] at ht
  exact ⟨by omega, stripe (by norm_num; omega) (by omega)⟩

private structure Layers where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  five : ℕ

private def includePrime (p : ℕ) (v : Layers) : Layers :=
  let hit := odds <<< p
  ⟨v.one ||| hit, v.two ||| (hit &&& v.one),
   v.three ||| (hit &&& v.two), v.four ||| (hit &&& v.three),
   v.five ||| (hit &&& v.four)⟩

private def levels (ps : List ℕ) : Layers :=
  ps.foldr includePrime ⟨0, 0, 0, 0, 0⟩

private def full (v lo len : ℕ) : Prop :=
  ((v >>> lo) &&& ((1 <<< len) - 1)) = ((1 <<< len) - 1)

/-- A representation with both summands away from the exceptional ends. -/
def Good (n p : ℕ) : Prop :=
  13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
    (2*n+1-2*p).Prime

private theorem hit_good {n p : ℕ} (hn : n ≤ 262144) (hp : Eligible p)
    (h : (odds <<< p).testBit n = true) : Good n p ∧ p ≤ 10039 := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₃, hq⟩ := odd_sound (j := n-p) (by omega) h.2
  rw [show 2*(n-p)+1 = 2*n+1-2*p by omega] at hq
  exact ⟨⟨hp.1, by omega, hp.2.2.1, hp.2.2.2, hq⟩, hp.2.1⟩

private theorem bit_full {v lo len n : ℕ} (hv : full v lo len)
    (hl : lo ≤ n) (hu : n < lo + len) : v.testBit n = true := by
  unfold full at hv
  have e := congrArg (fun a : ℕ => a.testBit (n - lo)) hv
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_of_le hl, Nat.shiftLeft_eq,
    one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true (show n - lo < len by omega),
    Bool.and_true] at e
  exact e

/-- At least k strictly increasing prime shifts, all at least b. -/
private def Witnesses (n : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, b => ∃ p, b ≤ p ∧ (Good n p ∧ p ≤ 10039) ∧ Witnesses n k (p+1)

private theorem weaken {n k b p : ℕ} (hb : b ≤ p) (h : Witnesses n k (p+1)) :
    Witnesses n k b := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨q, hq, e⟩ := h
    exact ⟨q, by omega, e⟩

private theorem next_layer {n k b p v w : ℕ} (hb : b ≤ p) (hn : n ≤ 262144)
    (hp : Eligible p)
    (hv : v.testBit n = true → Witnesses n (k+1) (p+1))
    (hw : w.testBit n = true → Witnesses n k (p+1))
    (h : (v ||| ((odds <<< p) &&& w)).testBit n = true) :
    Witnesses n (k+1) b := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
  rcases h with h | ⟨h₁, h₂⟩
  · exact weaken hb (hv h)
  · exact ⟨p, hb, hit_good hn hp h₁, hw h₂⟩

private theorem sound (n b : ℕ) (hn : n ≤ 262144) (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Eligible p) (hb : ∀ p ∈ ps, b ≤ p) :
    ((levels ps).one.testBit n = true → Witnesses n 1 b) ∧
    ((levels ps).two.testBit n = true → Witnesses n 2 b) ∧
    ((levels ps).three.testBit n = true → Witnesses n 3 b) ∧
    ((levels ps).four.testBit n = true → Witnesses n 4 b) ∧
    ((levels ps).five.testBit n = true → Witnesses n 5 b) := by
  induction ps generalizing b with
  | nil => simp [levels]
  | cons p ps ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
    have hbp := hb p List.mem_cons_self
    have hpp := hp p List.mem_cons_self
    obtain ⟨a, c, d, e, f⟩ := ih (p+1) hs
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun q hq => hlt q hq)
    refine ⟨?_, next_layer (k := 1) hbp hn hpp c a, next_layer (k := 2) hbp hn hpp d c,
      next_layer (k := 3) hbp hn hpp e d, next_layer (k := 4) hbp hn hpp f e⟩
    intro h
    change ((levels ps).one ||| (odds <<< p)).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact weaken hbp (a h)
    · exact ⟨p, hbp, hit_good hn hpp h, trivial⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem certificate : full (levels shifts).five 4001 258144 := by
  unfold full
  decide +kernel

/-- Five different interior choices, uniformly bounded for both branches. -/
theorem five (n : ℕ) (lo : 4000 < n) (hi : n ≤ 262144) :
    ∃ a b c d e : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e ≤ 10039 ∧
      Good n a ∧ Good n b ∧ Good n c ∧ Good n d ∧ Good n e := by
  have h := (sound n 0 hi shifts sorted (fun _ h => eligible h)
    (fun _ _ => Nat.zero_le _)).2.2.2.2 (bit_full certificate lo (by omega))
  obtain ⟨a, _, ha, b, hab, hb, c, hbc, hc, d, hcd, hd, e, hde, he, _⟩ := h
  exact ⟨a, b, c, d, e, hab, hbc, hcd, hde, he.2, ha.1, hb.1, hc.1, hd.1, he.1⟩

/- The reverse tests need only that primes pass the gcd test.
The bound 396 also sieves all composites up to 156589. -/
private def audit (n : ℕ) (xs : List ℕ) (p : ℕ) : Bool :=
  !(test p && test (2*n+1-2*p)) || xs.contains p || (exclusions.map Prod.fst).contains p

private def sweep (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => sweep f a k && f (a+k)

private theorem sweep_ok {f : ℕ → Bool} {a k i : ℕ}
    (h : sweep f a k = true) (hi : i < k) : f (a+i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | ht
    · exact he.symm ▸ h.2
    · exact ih h.1 ht

private def scan (f : ℕ → Bool) (k : ℕ) : Bool :=
  sweep (fun j => sweep f (13+100*j) 100) 0 (k/100) &&
    sweep f (13+100*(k/100)) (k%100)

private theorem scan_ok {f : ℕ → Bool} {k p : ℕ}
    (h : scan f k = true) (lo : 13 ≤ p) (hi : p < 13+k) : f p = true := by
  rw [scan, Bool.and_eq_true] at h
  by_cases hb : (p-13)/100 < k/100
  · have ha := sweep_ok h.1 hb
    have := sweep_ok ha (i := (p-13)%100) (by omega)
    rwa [show 13+100*(0+(p-13)/100)+(p-13)%100 = p by omega] at this
  · have := sweep_ok h.2 (i := (p-13)%100) (by omega)
    rwa [show 13+100*(k/100)+(p-13)%100 = p by omega] at this

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem checked :
    scan (audit 4395 [499,1447,2029,2689,3217]) 4380 = true ∧
    scan (audit 78294 [2029,6763,6841,8929]) 10026 = true := by
  decide +kernel

private theorem reverse_ok {p n : ℕ} {xs : List ℕ} (h : audit n xs p = true)
    (hp : p.Prime) (ht : (Nat.nth Nat.Prime (p+1)+2).Prime)
    (hq : (2*n+1-2*p).Prime) : p ∈ xs := by
  simp only [audit, prime_passes hp, prime_passes hq, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h
  rcases h with h | ⟨⟨p,m⟩, hw, rfl⟩
  · exact h
  · exact False.elim (exclusion hw ht)

/-- Even without the upper bound on p, the five choices at 4395 are exhaustive. -/
theorem sharp_count {p : ℕ} (h : Good 4395 p) :
    p ∈ [499,1447,2029,2689,3217] := by
  obtain ⟨lo, hi, hp, ht, hq⟩ := h
  exact reverse_ok (scan_ok checked.1 lo (by omega)) hp ht hq

/-- A ceiling smaller than 10039 leaves at most four choices at 78294. -/
theorem sharp_cutoff {p : ℕ} (h : Good 78294 p) (hb : p < 10039) :
    p ∈ [2029,6763,6841,8929] := by
  obtain ⟨lo, _, hp, ht, hq⟩ := h
  exact reverse_ok (scan_ok checked.2 lo (by omega)) hp ht hq

/-- The single remaining hypothesis for the full open branch can start
above 2^18, without a separate case for composite targets below it. -/
theorem tail_suffices
    (ht : ∀ n : ℕ, 262144 < n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (Nat.nth Nat.Prime (p+1)+2).Prime ∧
        2*n+1 = 2*p+q) :
    OMA.R_OeisA236566_conjecture_2_R1.H2 := by
  intro n hn
  by_cases hi : n ≤ 262144
  · obtain ⟨p, _, _, _, _, _, _, _, _, _, h, _⟩ := five n hn hi
    obtain ⟨_, room, hp, ht', hq⟩ := h
    exact ⟨p, 2*n+1-2*p, hp, hq, ht', by omega⟩
  · exact ht n (Nat.lt_of_not_ge hi)

end OMA.IndexedLayers

theorem OMA.solution : OMA.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  obtain ⟨p, _, _, _, _, _, _, _, _, _, h, _⟩ :=
    OMA.IndexedLayers.five n (by omega) (by omega)
  obtain ⟨hp, room, pp, pt, pq⟩ := h
  exact ⟨p, hp, room, pp, pt, (OMA.IndexedTwinTail.sieve_iff n p room).mp pq⟩
