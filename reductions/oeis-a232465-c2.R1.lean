import OMAStatements.S_oeis_a232465_c2
import Mathlib.Tactic

-- Reduction oeis-a232465-c2.R1 of A232465: a(n) = |{0 < k <= n/2: prime(k) + prime(n-k) - 1 is prime}|.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a232465_c2_R1

open OMA.S_oeis_a232465_c2

private lemma excluded (n : ℕ) (hn : n ∈ ({1, 3, 6} : Finset ℕ)) :
    ¬ ∃ k, Represents n k := by
  rintro ⟨k,hk,hb,h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hku : k ≤ 3 := by omega
  rcases hn with rfl | rfl | rfl <;> interval_cases k <;>
    first | omega | norm_num [prime] at h

-- Recover one-based prime indices from a table checked by trial division.
private lemma table_entry (m i : ℕ)
    (hi : i < ((List.range m).filter fun a => decide (Nat.Prime a)).length) :
    ((List.range m).filter fun a => decide (Nat.Prime a)).getD i 0 = Nat.nth Nat.Prime i := by
  induction m with
  | zero => simp at hi
  | succ m ih =>
    rw [List.range_succ, List.filter_append] at hi ⊢
    by_cases h : Nat.Prime m
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.filter_nil,
        List.length_append, List.length_cons, List.length_nil] at hi ⊢
      by_cases hlt : i < ((List.range m).filter fun a => decide (Nat.Prime a)).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact ih hlt
      · have he : i = ((List.range m).filter fun a => decide (Nat.Prime a)).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), he, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        simpa only [Nat.count, List.countP_eq_length_filter] using (Nat.nth_count h).symm
    · simp [h] at hi ⊢
      exact ih hi

private lemma trial (v : ℕ) :
    (fun v : ℕ => decide (2 ≤ v ∧ v < 4096) &&
      ((List.range 64).all fun i => decide (v < (i+2)*(i+2) ∨ v % (i+2) ≠ 0))) v = true ↔ v < 4096 ∧ v.Prime := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨⟨hv,hv'⟩,hf⟩
    refine ⟨hv', hv, ?_⟩
    intro d hd hs hdiv
    have hsq := Nat.le_sqrt.mp hs
    have hlt : d < 64 := by nlinarith
    have hh := hf (d-2) (by omega)
    rw [Nat.sub_add_cancel hd] at hh
    exact hh.elim (not_lt_of_ge hsq) (fun h => h (Nat.mod_eq_zero_of_dvd hdiv))
  · rintro ⟨hv',hv,hf⟩
    refine ⟨⟨hv,hv'⟩, ?_⟩
    intro i _
    by_cases h : v < (i+2)*(i+2)
    · exact Or.inl h
    exact Or.inr fun he => hf _ (by omega : 2 ≤ i+2)
      (Nat.le_sqrt.mpr (le_of_not_gt h)) (Nat.dvd_of_mod_eq_zero he)

private lemma prefix_core (m top : ℕ) (P W : List ℕ) (B : ℕ → Bool)
    (hB : ∀ v, B v = true ↔ v < 4096 ∧ v.Prime) (hm : m < 4096)
    (hp : P = (List.range m).filter B)
    (hlen : top ≤ P.length)
    (hw : ((List.range top).all fun n =>
      let i := W.getD n 0 / 100
      let j := W.getD n 0 % 100
      let hit := fun k => decide (0 < k ∧ 2*k ≤ n) && B
        (P.getD (k-1) 0 + P.getD (n-k-1) 0 - 1)
      decide (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 6) ||
        (hit i && (decide (n ∈ ({2,4,5,8,10,12,14,35} : Finset ℕ)) ||
           (decide (i ≠ j) && hit j)))) = true)
    (n : ℕ) (hpos : 0 < n) (htop : n < top) (hne : n ∉ ({1,3,6} : Finset ℕ)) :
    ∃ i, Represents n i ∧
      (n ∈ ({2,4,5,8,10,12,14,35} : Finset ℕ) ∨ ∃ j, i ≠ j ∧ Represents n j) := by
  have heq : (List.range m).filter B = (List.range m).filter fun x => decide (Nat.Prime x) := by
    apply List.filter_congr
    intro x hx
    have hh := (List.mem_range.mp hx).trans hm
    apply Bool.eq_iff_iff.mpr
    simp only [hB, hh, true_and, decide_eq_true_eq]
  rw [heq] at hp
  have eq (r : ℕ) (hr : r < top) : P.getD r 0 = Nat.nth Nat.Prime r := by
    have h := hr.trans_le hlen
    rw [hp] at h ⊢
    exact table_entry _ _ h
  have toRep (k : ℕ) (h : (0 < k ∧ 2*k ≤ n) ∧ B
      (P.getD (k-1) 0 + P.getD (n-k-1) 0 - 1) = true) : Represents n k := by
    obtain ⟨⟨hk,hb⟩,hs⟩ := h
    rw [eq (k-1) (by omega), eq (n-k-1) (by omega)] at hs
    exact ⟨hk,hb,((hB _).mp hs).2⟩
  have h := List.all_eq_true.mp hw n (List.mem_range.mpr htop)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hi, hj⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hne
    omega
  · refine ⟨_, toRep _ hi, ?_⟩
    rcases hj with hs | ⟨hd,hj⟩
    · exact Or.inl hs
    · exact Or.inr ⟨_,hd,toRep _ hj⟩

-- Each certificate entry 100*i+j specifies the two indices to check.
-- The small exceptions to multiplicity use i=j.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
private lemma prefix_result (n : ℕ) (hpos : 0 < n) (htop : n < 400)
    (hne : n ∉ ({1,3,6} : Finset ℕ)) :
    ∃ i, Represents n i ∧
      (n ∈ ({2,4,5,8,10,12,14,35} : Finset ℕ) ∨ ∃ j, i ≠ j ∧ Represents n j) := by
  refine prefix_core 2742 400
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
      59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
      137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
      227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
      313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
      419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
      509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
      617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
      727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
      829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
      947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
      1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
      1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
      1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
      1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
      1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
      1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
      1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
      1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
      2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
      2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
      2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
      2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
      2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
      2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
    [0, 0, 101, 0, 202, 202, 0, 203, 404, 203, 404, 304, 202, 405, 606, 203,
      405, 304, 708, 204, 409, 607, 203, 405, 608, 304, 506, 405, 203, 414, 203, 406,
      304, 1112, 311, 202, 405, 206, 809, 506, 406, 304, 506, 204, 407, 206, 809, 203,
      406, 708, 811, 203, 406, 304, 207, 405, 608, 1011, 405, 204, 406, 612, 203, 405,
      608, 1112, 203, 409, 304, 1618, 811, 204, 1112, 304, 607, 405, 912, 409, 304, 506,
      405, 307, 911, 206, 608, 205, 611, 506, 304, 506, 405, 203, 410, 304, 809, 810,
      314, 607, 306, 611, 204, 1416, 809, 611, 408, 1112, 204, 407, 607, 409, 910, 204,
      407, 607, 409, 203, 405, 607, 208, 1314, 304, 611, 204, 409, 607, 308, 1115, 405,
      708, 1114, 508, 1617, 508, 408, 304, 506, 712, 304, 508, 308, 608, 607, 209, 511,
      208, 611, 203, 406, 708, 812, 203, 410, 304, 1417, 203, 410, 304, 810, 308, 1011,
      1417, 616, 305, 1011, 405, 408, 306, 1011, 405, 418, 607, 411, 311, 211, 405, 206,
      937, 506, 204, 1416, 205, 607, 506, 406, 203, 408, 304, 1819, 405, 409, 607, 414,
      204, 612, 1115, 1214, 506, 1822, 405, 408, 607, 310, 912, 204, 407, 607, 408, 1011,
      211, 506, 304, 218, 405, 608, 203, 405, 304, 207, 1415, 1416, 406, 811, 411, 418,
      620, 2125, 2223, 203, 431, 304, 1317, 405, 203, 411, 608, 406, 212, 1114, 203, 406,
      304, 809, 405, 1011, 1314, 610, 608, 304, 506, 405, 307, 914, 306, 608, 306, 211,
      405, 304, 206, 405, 608, 411, 811, 514, 203, 405, 617, 203, 422, 1112, 211, 506,
      1112, 610, 506, 409, 413, 406, 617, 203, 405, 612, 818, 1112, 506, 1112, 610, 918,
      203, 405, 203, 406, 812, 1120, 506, 413, 204, 610, 208, 1011, 1213, 818, 407, 822,
      203, 405, 304, 708, 1314, 204, 1521, 508, 607, 506, 1114, 204, 1213, 203, 406, 812,
      208, 506, 212, 611, 1011, 203, 405, 608, 1118, 506, 911, 314, 811, 405, 208, 2731,
      304, 1021, 207, 608, 304, 1112, 711, 406, 304, 205, 711, 1011, 206, 408, 1112, 304,
      506, 405, 708, 203, 405, 613, 304, 506, 405, 708, 412, 406, 306, 810, 405, 1113,
      818, 304, 508, 1416, 811, 1214, 305, 218, 405, 608, 408, 208, 1112, 1213, 638, 315,
      910, 607, 217, 607, 304, 620, 714, 406, 203, 405, 304, 708, 405, 203, 412, 608]
    (fun v : ℕ => decide (2 ≤ v ∧ v < 4096) &&
      ((List.range 64).all fun i => decide (v < (i+2)*(i+2) ∨ v % (i+2) ≠ 0))) trial (by decide)
    ?_ ?_ ?_ n hpos htop hne
  · decide +kernel
  · decide +kernel
  · decide +kernel

-- If m has no factor d with 2 ≤ d and d^3 ≤ m, its least factor a
-- leaves a cofactor b below a^2. A composite b would have a prime
-- divisor below a, contrary to the choice of a.
private lemma surviving_product {m : ℕ} (hm : 2 ≤ m) (hr : m < m.minFac ^ 3)
    (hc : ¬m.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a ^ 2 ∧ m = a * b := by
  let a := m.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have ha0 := ha.pos
  obtain ⟨b, hab⟩ : a ∣ m := Nat.minFac_dvd _
  have hs : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
  have hle : a ≤ b := Nat.le_of_mul_le_mul_left (by rw [← hab, ← pow_two]; exact hs) ha0
  have hlt : b < a ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left
    show a * b < a * a ^ 2
    rw [← hab, ← pow_succ']
    exact hr
  refine ⟨a, b, ha, ?_, hle, hlt, hab⟩
  by_contra hn
  have hb := ha.two_le.trans hle
  have hmb : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : b.minFac ∣ m := (Nat.minFac_dvd b).trans (by rw [hab]; exact dvd_mul_left _ _)
  have ham : a ≤ b.minFac := Nat.minFac_le_of_dvd hmb.two_le hdiv
  exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left ham 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

-- After removing the composite survivors there are two distinct primes.
-- Pulling them back along the image map gives two different witnesses.
private lemma two_values (A : Finset ℕ) (x w t : ℕ)
    (lower : t + 2 ≤ (A.filter fun v => x ≤ v ∧ v < x+w ∧ v < v.minFac ^ 3).card)
    (hA : ∀ v ∈ A, 2 ≤ v)
    (upper : ∀ S : Finset ℕ, (∀ v ∈ S, x ≤ v ∧ v < x+w ∧
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a ^ 2 ∧ v = a * b) → S.card ≤ t) :
    ∃ u ∈ A, ∃ v ∈ A, u.Prime ∧ v.Prime ∧ u ≠ v := by
  let R := A.filter fun v => x ≤ v ∧ v < x+w ∧ v < v.minFac ^ 3
  have hR : t + 2 ≤ R.card := lower
  have bad : (R.filter fun v => ¬ v.Prime).card ≤ t := by
    apply upper
    intro v hv
    obtain ⟨hR',hc⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha,hx,hy,hr⟩ := Finset.mem_filter.mp hR'
    exact ⟨hx,hy,surviving_product (hA _ ha) hr hc⟩
  have part := Finset.card_filter_add_card_filter_not (s := R) Nat.Prime
  have many : 1 < (R.filter Nat.Prime).card := by omega
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp many
  obtain ⟨hu,pu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,pv⟩ := Finset.mem_filter.mp hv
  exact ⟨u,(Finset.mem_filter.mp hu).1,v,(Finset.mem_filter.mp hv).1,pu,pv,hne⟩

-- Count distinct values. Multiple visits to one product must cost just one
-- element when the product estimate is applied. The strict cubic cutoff
-- allows both primes and composites here.
def H1 : Prop :=
  ∀ n : ℕ, 400 ≤ n →
    let w := n / 2
    let h := Nat.log2 w
    let values := (Finset.Icc 2 w).image fun k => prime k + prime (n - k) - 1
    ∃ x : ℕ, w * h ≤ x ∧ x ≤ 2 * (w * h) ∧
      7 * w / (6 * (h + 4)) + 2 ≤
        (values.filter fun v => x ≤ v ∧ v < x + w ∧ v < v.minFac ^ 3).card

-- This estimate concerns ordinary intervals and products of two primes.
-- It involves neither prime indices nor a prescribed sum.
def H2 : Prop :=
  ∀ w : ℕ, 200 ≤ w →
    let h := Nat.log2 w
    ∀ x : ℕ, w * h ≤ x → x ≤ 2 * (w * h) →
    ∀ S : Finset ℕ, (∀ v ∈ S, x ≤ v ∧ v < x + w ∧
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a ^ 2 ∧ v = a * b) →
      S.card ≤ 7 * w / (6 * (h + 4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232465_c2.main := by
  intro lower upper n hn
  by_cases he : n ∈ ({1,3,6} : Finset ℕ)
  · have h0 := excluded n he
    exact ⟨⟨fun h => (h0 h).elim, fun h => (h he).elim⟩, fun h => (h0 h.exists).elim⟩
  have key : ∃ i, Represents n i ∧
      (n ∈ ({2,4,5,8,10,12,14,35} : Finset ℕ) ∨ ∃ j, i ≠ j ∧ Represents n j) := by
    by_cases h : n < 400
    · exact prefix_result n hn h he
    · have hn400 : 400 ≤ n := by omega
      let f := fun k => prime k + prime (n-k) - 1
      let A := (Finset.Icc 2 (n/2)).image f
      have ha : ∀ v ∈ A, 2 ≤ v := by
        intro v hv
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
        have h1 : 2 ≤ prime k := (Nat.prime_nth_prime _).two_le
        have h2 : 2 ≤ prime (n-k) := (Nat.prime_nth_prime _).two_le
        unfold f
        omega
      obtain ⟨x,hx,hy,hl⟩ := lower n hn400
      obtain ⟨u,hu,v,hv,pu,pv,huv⟩ :=
        two_values A x (n/2) _ hl ha (upper (n/2) (by omega) x hx hy)
      obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hu
      obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hv
      obtain ⟨hil,hir⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hjl,hjr⟩ := Finset.mem_Icc.mp hj
      refine ⟨i,⟨by omega,by omega,?_⟩, Or.inr ⟨j, ?_, ⟨by omega, by omega, ?_⟩⟩⟩
      · change (f i).Prime
        rwa [ei]
      · intro he
        exact huv (ei.symm.trans ((congrArg f he).trans ej))
      · change (f j).Prime
        rwa [ej]
  obtain ⟨i,hi,hs⟩ := key
  refine ⟨⟨fun _ => he,fun _ => ⟨i,hi⟩⟩, ?_⟩
  rintro ⟨k,_,hu⟩
  rcases hs with hs | ⟨j,hij,hj⟩
  · exact hs
  · exact (hij ((hu i hi).trans (hu j hj).symm)).elim

end OMA.R_oeis_a232465_c2_R1
