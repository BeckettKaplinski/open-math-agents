import OMAReductions.R_oeis_a334126_R1

-- Credit: @Jinxboy
-- Source: https://oeis.org/A334126 (Jinyuan Wang, OEIS Foundation, CC BY-SA 4.0)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419622 (parity split by @adavidzh)
-- The least-unused argument in #421228 by @kkvirani and its formalization
-- in #421331 by @charlesbreeze motivate the quantitative exception count below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421228
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421331
-- The related split by @para1lel counts prefixes ordered by time.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/258028

/-!
# A334126, odd values. Growth of the range and long suffixes

Count distinct values x through scale t^6, regardless of when they occur.
R counts all values seen. U counts those seen at the end of a prefix where
m has appeared or every suffix of length at least two passes the test for m.
This omits the shortest suffix, consisting of x alone.

If m is missing, U is at most m + 16 t^3. Each such x
either gives a perfect power m+x or forces a distinct next choice below m.
The proof counts squares separately from powers of exponent at least three.
It assumes no bound on the time of first occurrence or the growth of a(n).

Unconditionally, for each integer u at least 100, more than u^10 distinct
values occur up to u^18 or more than u^13 occur up to u^24. Indeed, if
the first estimate fails, a suffix of length at least 2 u^10 has sum
at least u^28. Squares this far out are spaced widely enough that one
can keep choosing within u^24 through the first u^13 + 1 terms.
In particular R/t^3 is unbounded. The same counting argument proves
that the candidate set is nonempty at every step.

We prove both directions of the criterion. The two comparisons for
long suffixes, first for squares and then for all powers, remain open.
-/

namespace OMA.R_oeis_a334126_R1_H2_R1

open OMA.S_oeis_a334126 Finset
open scoped Classical

lemma next_choice (n : ℕ) :
    a (n + 2) = sInf {u : ℕ | 0 < u ∧ u ∉ terms n ∧
      ∀ j, j < (terms n).length → ¬ IsPerfPow (u + ((terms n).drop j).sum)} := by
  change (terms (n + 1)).getLastD 0 = _
  rw [terms]
  exact List.getLastD_concat

lemma terms_next (n : ℕ) : terms (n+1) = terms n ++ [a (n+2)] := by
  rw [next_choice, terms]

lemma last_drop (n : ℕ) : ((terms n).drop ((terms n).length - 1)).sum = a (n+1) := by
  cases n with
  | zero => simp [terms, a]
  | succ k =>
    rw [terms_next, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.drop_left, List.sum_singleton]

lemma seen_iff (n x : ℕ) :
    x ∈ terms n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = x := by
  induction n with
  | zero =>
    rw [terms, List.mem_singleton]
    have one : a 1 = 1 := by simp [a, terms]
    constructor
    · exact fun e => ⟨1, le_rfl, le_rfl, one.trans e.symm⟩
    · rintro ⟨i, hi, hi', rfl⟩
      rwa [show i = 1 by omega]
  | succ n ih =>
    rw [terms_next, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, hi', e⟩ | e)
      · exact ⟨i, hi, by omega, e⟩
      · exact ⟨n+2, by omega, le_rfl, e.symm⟩
    · rintro ⟨i, hi, hi', e⟩
      rcases Nat.lt_or_eq_of_le hi' with h | rfl
      · exact Or.inl ⟨i, hi, by omega, e⟩
      · exact Or.inr e.symm

/-- If m never occurs, every prefix that passes all its power tests forces
a fresh smaller choice. Distinct last values thus inject into the range below m. -/
theorem few_free (m : ℕ) (hm : 1 ≤ m) (miss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = m)
    (s : Finset ℕ) (hs : ∀ x ∈ s, ∃ n : ℕ, a (n+1) = x ∧
      ∀ j, j < (terms n).length → ¬ IsPerfPow (m + ((terms n).drop j).sum)) :
    s.card ≤ m := by
  classical
  choose! k val free using hs
  have choice (x : ℕ) (hx : x ∈ s) :
      a (k x + 2) < m ∧ a (k x + 2) ∉ terms (k x) := by
    let S := {u : ℕ | 0 < u ∧ u ∉ terms (k x) ∧
      ∀ j, j < (terms (k x)).length → ¬ IsPerfPow (u + ((terms (k x)).drop j).sum)}
    have hmS : m ∈ S := by
      refine ⟨hm, ?_, free x hx⟩
      intro h
      obtain ⟨i, hi, _, e⟩ := (seen_iff _ _).mp h
      exact miss ⟨i, hi, e⟩
    have he : a (k x + 2) = sInf S := next_choice _
    have hf : a (k x + 2) ∈ S := he.symm ▸ Nat.sInf_mem ⟨m, hmS⟩
    exact ⟨lt_of_le_of_ne (he.trans_le (Nat.sInf_le hmS))
      (fun e => miss ⟨_, by omega, e⟩), hf.2.1⟩
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range m)
    (fun x => a (k x + 2)) ?_ ?_) (Finset.card_range m).le
  · intro x hx
    exact Finset.mem_range.mpr (choice x hx).1
  · intro x hx y hy he
    change a (k x + 2) = a (k y + 2) at he
    rcases lt_trichotomy (k x) (k y) with h | h | h
    · exact False.elim ((choice y hy).2 ((seen_iff _ _).mpr
        ⟨k x + 2, by omega, by omega, he⟩))
    · exact (val x hx).symm.trans ((congrArg (fun n => a (n+1)) h).trans (val y hy))
    · exact False.elim ((choice x hx).2 ((seen_iff _ _).mpr
        ⟨k y + 2, by omega, by omega, he.symm⟩))

/-- Squares cost at most 2t³ choices. For higher powers, count base-exponent pairs. -/
theorem power_bound (m t : ℕ) (ht : 0 < t) (hm : m ≤ t^6) (s : Finset ℕ)
    (h : ∀ x ∈ s, x ≤ t^6 ∧ ∃ b e : ℕ, 2 ≤ e ∧ b ^ e = m + x) :
    s.card ≤ 16 * t^3 := by
  have ht6 : 0 < t^6 := by positivity
  have hlog : 2 * t^6 < 2 ^ (7 * t) := by
    have lt : t < 2^t := Nat.lt_two_pow_self
    calc
      2 * t^6 < 2 * (2^t)^6 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by decide)
      _ ≤ (2^t) * (2^t)^6 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (7 * t) := by rw [Nat.mul_comm 7 t, pow_mul]; ring
  let A := (range (2 * t^3)).image (fun b => b^2 - m)
  let B := ((range (2 * t^2)) ×ˢ (range (7 * t))).image (fun p => p.1 ^ p.2 - m)
  have cover : s ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hx0, b, e, he, hp⟩ := h x hx
    have split : b^2 = m + x ∨ (2 ≤ b ∧ 3 ≤ e) := by
      by_cases he' : e = 2
      · exact .inl (by rw [← he', hp])
      by_cases hb : 2 ≤ b
      · exact .inr ⟨hb, by omega⟩
      left
      rw [← hp]
      interval_cases b
      · simp [zero_pow (show e ≠ 0 by omega)]
      · simp
    rcases split with hs | ⟨hb, he3⟩
    · have hbase : b < 2 * t^3 := by
        by_contra! hge
        have large : 4 * t^6 ≤ b^2 := calc
          4 * t^6 = (2 * t^3)^2 := by ring
          _ ≤ b^2 := Nat.pow_le_pow_left hge _
        omega
      exact mem_union.mpr (.inl (mem_image.mpr
        ⟨b, mem_range.mpr hbase, show b^2 - m = x by rw [hs, Nat.add_sub_cancel_left]⟩))
    · have hbase : b < 2 * t^2 := by
        by_contra! hge
        have large : 8 * t^6 ≤ b^e := calc
          8 * t^6 = (2 * t^2)^3 := by ring
          _ ≤ b^3 := Nat.pow_le_pow_left hge _
          _ ≤ b^e := Nat.pow_le_pow_right (by omega) he3
        omega
      have hexp : e < 7 * t := by
        by_contra! hge
        have large : 2 ^ (7 * t) ≤ b^e := calc
          2 ^ (7 * t) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
          _ ≤ b^e := Nat.pow_le_pow_left hb e
        omega
      exact mem_union.mpr (.inr (mem_image.mpr
        ⟨(b, e), mem_product.mpr ⟨mem_range.mpr hbase, mem_range.mpr hexp⟩,
          show b^e - m = x by rw [hp, Nat.add_sub_cancel_left]⟩))
  calc
    s.card ≤ (A ∪ B).card := card_le_card cover
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ (range (2 * t^3)).card + ((range (2 * t^2)) ×ˢ (range (7 * t))).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = 16 * t^3 := by rw [card_product, card_range, card_range, card_range]; ring

/-- Count short obstructions by value. All remaining witnesses force smaller choices. -/
theorem missing_bound (m t : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (miss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = m) :
    ((range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x ∧
        (m ∈ terms n ∨ ∀ j, j + 1 < (terms n).length →
          ¬ IsPerfPow (m + ((terms n).drop j).sum)))).card ≤ m + 16 * t^3 := by
  let U := (range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x ∧
        (m ∈ terms n ∨ ∀ j, j + 1 < (terms n).length →
          ¬ IsPerfPow (m + ((terms n).drop j).sum)))
  change U.card ≤ _
  by_cases hmt : m ≤ t^6
  · let P := U.filter (fun x => IsPerfPow (m + x))
    let F := U.filter (fun x => ¬ IsPerfPow (m + x))
    have cover : U ⊆ F ∪ P := by
      intro x hx
      by_cases h : IsPerfPow (m+x)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    have small : P.card ≤ 16 * t^3 := by
      exact power_bound m t ht hmt P (by
        intro x hx
        obtain ⟨hxU, hp⟩ := mem_filter.mp hx
        exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hxU).1), hp⟩)
    have free : F.card ≤ m := by
      refine few_free m hm miss F ?_
      intro x hx
      obtain ⟨hxU, hp⟩ := mem_filter.mp hx
      obtain ⟨n, ha, h⟩ := (mem_filter.mp hxU).2
      refine ⟨n, ha, ?_⟩
      rcases h with seen | long
      · obtain ⟨i, hi, _, he⟩ := (seen_iff _ _).mp seen
        exact False.elim (miss ⟨i, hi, he⟩)
      intro j hj
      by_cases hj' : j + 1 < (terms n).length
      · exact long j hj'
      · rw [show j = (terms n).length - 1 by omega, last_drop, ha]
        exact hp
    exact (card_le_card cover).trans
      ((card_union_le F P).trans (Nat.add_le_add free small))
  · have b : U.card ≤ t^6 + 1 := (card_le_card (filter_subset _ _)).trans (card_range _).le
    omega

-- Count powers in a shifted interval by the distance of each base from
-- the first base whose power reaches the left endpoint.
theorem shifted (u d : ℕ) (hu : 100 ≤ u) (hd : d ≤ u^37) (s : Finset ℕ)
    (h : ∀ x ∈ s, x ≤ u^24 ∧ ∃ b e : ℕ, 2 ≤ e ∧ b ^ e = d + x) :
    s.card ≤ (if d < u^28 then 3 * u^12 else 3 * u^10) := by
  have hu0 : 0 < u := by omega
  have hlog : 2 * u^37 < 2 ^ (38 * u) := by
    have lt : u < 2^u := Nat.lt_two_pow_self
    calc
      2 * u^37 < 2 * (2^u)^37 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by decide)
      _ ≤ (2^u) * (2^u)^37 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (38 * u) := by rw [Nat.mul_comm 38 u, pow_mul]; ring
  let a (e : ℕ) := sInf {b : ℕ | d ≤ b^e}
  have dist (b e x : ℕ) (he : 2 ≤ e) (hx : x ≤ u^24) (hp : b^e = d + x) :
      ∃ n : ℕ, (a e + n)^e = d + x ∧ d ≤ (a e)^e ∧ n^e ≤ u^24 := by
    have hb : b ∈ {c : ℕ | d ≤ c^e} := show d ≤ b^e by omega
    have hlo : a e ≤ b := Nat.sInf_le hb
    have hhi : d ≤ (a e)^e := Nat.sInf_mem (s := {c : ℕ | d ≤ c^e}) ⟨b, hb⟩
    refine ⟨b - a e, by rw [Nat.add_sub_of_le hlo, hp], hhi, ?_⟩
    have hsum : (a e)^e + (b - a e)^e ≤ (a e + (b - a e))^e :=
      pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
    rw [Nat.add_sub_of_le hlo, hp] at hsum
    omega
  let w := if d < u^28 then u^12 else u^10
  let A := (range (2 * w)).image (fun n => (a 2 + n)^2 - d)
  let B := ((range (2 * u^8)) ×ˢ (range (38 * u))).image
    (fun p => (a p.2 + p.1) ^ p.2 - d)
  have cover : s ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hx0, b, e, he, hp⟩ := h x hx
    have cases' : b^2 = d + x ∨ (2 ≤ b ∧ 3 ≤ e) := by
      by_cases he' : e = 2
      · exact .inl (by rw [← he', hp])
      by_cases hb : 2 ≤ b
      · exact .inr ⟨hb, by omega⟩
      left
      rw [← hp]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · rw [Nat.zero_pow (by decide : 0 < 2), Nat.zero_pow (by omega : 0 < e)]
      · rw [Nat.one_pow, Nat.one_pow]
    rcases cases' with hs | ⟨hb, he3⟩
    · obtain ⟨n, hn, hstart, hsq⟩ := dist b 2 x le_rfl hx0 hs
      have hbase : n < 2 * w := by
        unfold w
        split
        · have hn' : n ≤ u^12 := by
            by_contra! hgt
            have large : u^24 < n^2 := calc
              u^24 = (u^12)^2 := by ring
              _ < n^2 := Nat.pow_lt_pow_left hgt (by decide)
            omega
          have : 0 < u^12 := Nat.pow_pos hu0
          omega
        · have hmin : u^14 ≤ a 2 := by
            by_contra! hlt
            have small : (a 2)^2 < u^28 := calc
              (a 2)^2 < (u^14)^2 := Nat.pow_lt_pow_left hlt (by decide)
              _ = u^28 := by ring
            omega
          have hn' : n ≤ u^10 := by
            by_contra! hgt
            have big : u^24 < a 2 * n := calc
              u^24 = u^14 * u^10 := by ring
              _ < u^14 * n := Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos hu0)
              _ ≤ a 2 * n := Nat.mul_le_mul_right n hmin
            have hcross : (a 2)^2 + a 2 * n ≤ d + x := calc
              _ ≤ (a 2)^2 + a 2 * n + (a 2 * n + n^2) := Nat.le_add_right _ _
              _ = (a 2 + n)^2 := by ring
              _ = d + x := hn
            omega
          have : 0 < u^10 := Nat.pow_pos hu0
          omega
      exact mem_union.mpr (.inl (mem_image.mpr
        ⟨n, mem_range.mpr hbase, show (a 2 + n)^2 - d = x by rw [hn, Nat.add_sub_cancel_left]⟩))
    · obtain ⟨n, hn, _, hpow⟩ := dist b e x he hx0 hp
      have hbase : n < 2 * u^8 := by
        have hn' : n ≤ u^8 := by
          by_contra! hgt
          have big : u^24 < n^e := calc
            u^24 = (u^8)^3 := by ring
            _ < n^3 := Nat.pow_lt_pow_left hgt (by decide)
            _ ≤ n^e := Nat.pow_le_pow_right (by omega) he3
          omega
        have : 0 < u^8 := Nat.pow_pos hu0
        omega
      have hexp : e < 38 * u := by
        by_contra! hge
        have big : 2 ^ (38 * u) ≤ b^e := calc
          2 ^ (38 * u) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
          _ ≤ b^e := Nat.pow_le_pow_left hb e
        have hx1 : x ≤ u^37 := hx0.trans (Nat.pow_le_pow_right hu0 (by decide))
        omega
      exact mem_union.mpr (.inr (mem_image.mpr
        ⟨(n, e), mem_product.mpr ⟨mem_range.mpr hbase, mem_range.mpr hexp⟩,
          show (a e + n)^e - d = x by rw [hn, Nat.add_sub_cancel_left]⟩))
  have hsize : 76 * u^9 ≤ u^10 := calc
    76 * u^9 ≤ u * u^9 := Nat.mul_le_mul_right _ (by omega)
    _ = u^10 := by ring
  calc
    s.card ≤ (A ∪ B).card := card_le_card cover
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ (range (2 * w)).card + ((range (2 * u^8)) ×ˢ (range (38 * u))).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = 2 * w + 76 * u^9 := by rw [card_product, card_range, card_range, card_range]; ring
    _ ≤ 2 * w + u^10 := Nat.add_le_add_left hsize _
    _ ≤ if d < u^28 then 3 * u^12 else 3 * u^10 := by
      unfold w
      split
      · have : u^10 ≤ u^12 := Nat.pow_le_pow_right hu0 (by decide)
        omega
      · omega

theorem count_forbidden (u : ℕ) (hu : 100 ≤ u) (l : List ℕ) (hlen : l.length ≤ u^13)
    (s : ℕ → Finset ℕ)
    (hs : ∀ j, j < l.length →
      (s j).card ≤ (if j + 2 * u^10 ≤ l.length then 3 * u^10 else 3 * u^12)) :
    ∃ x : ℕ, 0 < x ∧ x ≤ u^24 ∧ x ∉ l ∧ ∀ j, j < l.length → x ∉ s j := by
  have hu0 : 0 < u := by omega
  let k := l.length - 2 * u^10
  let A := (range k).biUnion s
  let B := (Ico k l.length).biUnion s
  have hA : A.card ≤ u^13 * (3 * u^10) := by
    refine (card_biUnion_le_card_mul (range k) s (3 * u^10) ?_).trans ?_
    · intro j hj
      have h := mem_range.mp hj
      dsimp [k] at h
      exact (hs j (by omega)).trans (by rw [if_pos (by omega)])
    · rw [card_range]
      exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hlen)
  have hB : B.card ≤ 2 * u^10 * (3 * u^12) := by
    refine (card_biUnion_le_card_mul (Ico k l.length) s (3 * u^12) ?_).trans ?_
    · intro j hj
      refine (hs j (mem_Ico.mp hj).2).trans ?_
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu0 (by decide))
      · exact le_rfl
    · rw [Nat.card_Ico]
      exact Nat.mul_le_mul_right _ (by dsimp [k]; omega)
  have room : (l.toFinset ∪ (A ∪ B)).card < (Icc 1 (u^24)).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add (l.toFinset_card_le.trans hlen)
      ((card_union_le _ _).trans (Nat.add_le_add hA hB))) ?_
    have hmul : 100 * u^23 ≤ u^24 := by
      rw [pow_succ, mul_comm 100]
      exact Nat.mul_le_mul_left _ hu
    have h13 : u^13 ≤ u^23 := Nat.pow_le_pow_right hu0 (by decide)
    have h22 : u^22 ≤ u^23 := Nat.pow_le_pow_right hu0 (by decide)
    have hp : 0 < u^23 := by positivity
    linarith only [hmul, h13, h22, hp]
  obtain ⟨x, hx, hfree⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
  refine ⟨x, hx1, hx2, fun h => hfree (mem_union.mpr (.inl (List.mem_toFinset.mpr h))), ?_⟩
  intro j hj h
  apply hfree
  refine mem_union.mpr (.inr (mem_union.mpr ?_))
  rcases lt_or_ge j k with hlt | hge
  · exact .inl (mem_biUnion.mpr ⟨j, mem_range.mpr hlt, h⟩)
  · exact .inr (mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨hge, hj⟩, h⟩)

theorem prefix_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms_next, List.length_append, ih, List.length_singleton]

/-- If the range below the cutoff is sparse, every sufficiently long suffix
contains at least as many entries above the cutoff as below it. -/
theorem suffix_size (u n j : ℕ) (_hu : 100 ≤ u)
    (hj : j + 2 * u^10 ≤ (terms n).length) (hn : (terms n).Nodup)
    (hs : ((Finset.range (u^18 + 1)).filter (fun x => ∃ k : ℕ, a (k+1) = x)).card ≤ u^10) :
    u^28 ≤ ((terms n).drop j).sum := by
  let t := ((terms n).drop j).toFinset
  have nd : ((terms n).drop j).Nodup := hn.sublist (List.drop_sublist _ _)
  have hlen : 2 * u^10 ≤ t.card := by
    dsimp [t]
    rw [List.toFinset_card_of_nodup nd, List.length_drop]
    omega
  have small : (t.filter (fun x => x ≤ u^18)).card ≤ u^10 := by
    refine le_trans (Finset.card_le_card ?_) hs
    intro x hx
    obtain ⟨hx, hxle⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi, _, he⟩ := (seen_iff n x).mp
      (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hxle),
      i - 1, by rwa [Nat.sub_add_cancel hi]⟩
  let big := t.filter (fun x => ¬ x ≤ u^18)
  have large : u^10 ≤ big.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := t) (fun x => x ≤ u^18)
    dsimp [big]
    omega
  calc
    u^28 = u^10 * u^18 := pow_add u 10 18
    _ ≤ big.card * u^18 := Nat.mul_le_mul_right _ large
    _ = ∑ _x ∈ big, u^18 := by rw [Finset.sum_const]; rfl
    _ ≤ ∑ x ∈ big, x := Finset.sum_le_sum fun _ hx =>
      (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
    _ ≤ ∑ x ∈ t, x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = ((terms n).drop j).sum := by simpa [t] using List.sum_toFinset id nd

/-- The prefix can be extended within the same scale when its long
suffixes have large sums. Squares there are widely spaced. -/
theorem extend_prefix (u n : ℕ) (hu : 100 ≤ u)
    (hs : ∀ j, j + 2 * u^10 ≤ (terms n).length → u^28 ≤ ((terms n).drop j).sum)
    (hlen : (terms n).length ≤ u^13)
    (hmax : ∀ x ∈ terms n, x ≤ u^24) :
    a (n+2) ≤ u^24 ∧ a (n+2) ∉ terms n ∧ 0 < a (n+2) ∧
    ∀ j, j < (terms n).length → ¬ IsPerfPow (a (n+2) + ((terms n).drop j).sum) := by
  let B := fun j : ℕ => (range (u^24 + 1)).filter (fun x =>
    IsPerfPow (x + ((terms n).drop j).sum))
  have maxsum (l : List ℕ) (h : ∀ x ∈ l, x ≤ u^24) : l.sum ≤ l.length * u^24 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons, List.length_cons, add_mul, one_mul, add_comm]
      exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h _ (by simp))
  have bound (j : ℕ) (hj : j < (terms n).length) :
      (B j).card ≤ (if j + 2 * u^10 ≤ (terms n).length then 3 * u^10 else 3 * u^12) := by
    let d := ((terms n).drop j).sum
    have le : d ≤ u^37 := by
      calc
        d ≤ ((terms n).drop j).length * u^24 :=
          maxsum _ (fun x hx => hmax x (List.mem_of_mem_drop hx))
        _ ≤ u^13 * u^24 := Nat.mul_le_mul_right _ (by rw [List.length_drop]; omega)
        _ = u^37 := by ring
    have b := shifted u d hu le (B j) (by
      intro x hx
      obtain ⟨hr, hp⟩ := mem_filter.mp hx
      refine ⟨Nat.le_of_lt_succ (mem_range.mp hr), ?_⟩
      rw [Nat.add_comm]
      exact hp)
    by_cases h : j + 2 * u^10 ≤ (terms n).length
    · have hd : u^28 ≤ d := hs j h
      rw [if_pos h]
      rwa [if_neg (not_lt.mpr hd)] at b
    · rw [if_neg h]
      split at b
      · exact b
      · exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨x, pos, small, fresh, free⟩ := count_forbidden u hu (terms n) hlen B bound
  let S := {y : ℕ | 0 < y ∧ y ∉ terms n ∧
    ∀ j, j < (terms n).length → ¬ IsPerfPow (y + ((terms n).drop j).sum)}
  have hx : x ∈ S := ⟨pos, fresh, fun j hj hp =>
    free j hj (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small), hp⟩)⟩
  have hi : sInf S ∈ S := Nat.sInf_mem ⟨x, hx⟩
  rw [next_choice]
  exact ⟨(Nat.sInf_le hx).trans small, hi.2.1, hi.1, hi.2.2⟩

/-- The minimum in the original definition is always attained.
Take u so large that there are no long suffixes to check. -/
theorem greedy_valid (n : ℕ) :
    a (n+2) ∉ terms n ∧ 0 < a (n+2) ∧
    ∀ j, j < (terms n).length → ¬ IsPerfPow (a (n+2) + ((terms n).drop j).sum) := by
  let M := (terms n).toFinset.sup id
  obtain ⟨u, hu, hl, hm⟩ : ∃ u : ℕ, 100 ≤ u ∧ (terms n).length ≤ u ∧ M ≤ u :=
    ⟨100 + (terms n).length + M, by omega, by omega, by omega⟩
  have p (k : ℕ) (hk : 1 ≤ k) : u ≤ u^k :=
    (pow_one u).symm.le.trans (Nat.pow_le_pow_right (by omega) hk)
  refine (extend_prefix u n hu ?_ (hl.trans (p 13 (by decide))) ?_).2
  · have h := p 10 (by decide)
    intro j hj
    omega
  · intro x hx
    have h : x ≤ M := Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)
    exact (h.trans hm).trans (p 24 (by decide))

/-- If the first range is sparse, the first u^13 + 1 positions
already supply the lower bound for the second range. -/
theorem two_scales (u : ℕ) (hu : 100 ≤ u) :
    u^10 < ((range (u^18 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x)).card ∨
    u^13 < ((range (u^24 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x)).card := by
  by_cases small : u^10 < ((range (u^18 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x)).card
  · exact .inl small
  right
  have aux (n : ℕ) (h : n ≤ u^13) :
      (terms n).Nodup ∧ ∀ x ∈ terms n, x ≤ u^24 := by
    induction n with
    | zero =>
      rw [terms]
      exact ⟨by simp, by simp; exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
    | succ n ih =>
      obtain ⟨hn, hmax⟩ := ih (by omega)
      obtain ⟨ha, fresh, _⟩ := extend_prefix u n hu
        (fun j hj => suffix_size u n j hu hj hn (le_of_not_gt small))
        (by rwa [prefix_length]) hmax
      rw [terms_next]
      refine ⟨?_, ?_⟩
      · simp [List.nodup_append, hn]
        exact fun x hx e => fresh (e ▸ hx)
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hmax x h
        · rwa [List.mem_singleton.mp h]
  obtain ⟨nd, mx⟩ := aux (u^13) le_rfl
  have sub : (terms (u^13)).toFinset ⊆ (range (u^24 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x) := by
    intro x hx
    have h := List.mem_toFinset.mp hx
    obtain ⟨i, hi, _, he⟩ := (seen_iff _ _).mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mx x h)), i-1, by
      rwa [Nat.sub_add_cancel hi]⟩
  have b := card_le_card sub
  rw [List.toFinset_card_of_nodup nd, prefix_length] at b
  exact b

/-- The range exceeds every constant multiple of the square-root scale. -/
theorem range_growth (C : ℕ) : ∃ t : ℕ, 1 ≤ t ∧ C * t^3 <
    ((range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x)).card := by
  obtain ⟨u, hu, le⟩ : ∃ u : ℕ, 100 ≤ u ∧ C ≤ u := ⟨C + 100, by omega, by omega⟩
  have up : 0 < u := by omega
  rcases two_scales u hu with h | h
  · refine ⟨u^3, ?_, ?_⟩
    · exact Nat.pow_pos up
    · rw [show (u^3)^6 = u^18 by ring]
      exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ le).trans_eq
        (show u * (u^3)^3 = u^10 by ring)) h
  · refine ⟨u^4, ?_, ?_⟩
    · exact Nat.pow_pos up
    · rw [show (u^4)^6 = u^24 by ring]
      exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ le).trans_eq
        (show u * (u^4)^3 = u^13 by ring)) h

/-- R counts all observed values. S discounts those blocked by a square
from a suffix of length at least two while m is still pending.
The first remaining estimate asks that R be at most a fixed multiple of 1+S. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 2 ≠ 0 → 1 ≤ m → ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t →
    ((range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x)).card ≤
      C * (1 + ((range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x ∧
        (m ∈ terms n ∨ ∀ j, j + 1 < (terms n).length →
          ∀ b : ℕ, b^2 ≠ m + ((terms n).drop j).sum))).card)

/-- U imposes the other perfect-power tests on the same long suffixes.
The second estimate compares S to 1+U. Constants may depend on m. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2 ≠ 0 → 1 ≤ m → ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t →
    ((range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x ∧
        (m ∈ terms n ∨ ∀ j, j + 1 < (terms n).length →
          ∀ b : ℕ, b^2 ≠ m + ((terms n).drop j).sum))).card ≤
      C * (1 + ((range (t^6 + 1)).filter (fun x => ∃ n : ℕ, a (n+1) = x ∧
        (m ∈ terms n ∨ ∀ j, j + 1 < (terms n).length →
          ¬ IsPerfPow (m + ((terms n).drop j).sum)))).card)

theorem main : H1 → H2 → OMA.R_oeis_a334126_R1.H2 := by
  intro squares powers m odd hm
  by_contra miss
  obtain ⟨C, hC⟩ := squares m odd hm
  obtain ⟨D, hD⟩ := powers m odd hm
  obtain ⟨t, ht, many⟩ := range_growth (C * (1 + D * (m + 17)))
  have b := missing_bound m t hm ht miss
  have one : 1 ≤ t^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have small : 1 + (m + 16 * t^3) ≤ (m + 17) * t^3 := by
    nlinarith [Nat.mul_le_mul_left m one]
  have h := (hD t ht).trans (Nat.mul_le_mul_left D ((Nat.add_le_add_left b 1).trans small))
  apply many.not_ge
  rw [mul_assoc, add_mul, one_mul, mul_assoc]
  exact (hC t ht).trans (Nat.mul_le_mul_left C (Nat.add_le_add one h))

/-- Once m occurs, only finitely many prefixes can lose values in either comparison. -/
theorem necessary (allOdd : OMA.R_oeis_a334126_R1.H2) : H1 ∧ H2 := by
  have estimate (m i t : ℕ) (hi : 1 ≤ i) (he : a i = m) (V W : Finset ℕ)
      (hv : ∀ x ∈ V, x < t^6+1 ∧ ∃ n : ℕ, a (n+1) = x)
      (hw : ∀ n : ℕ, m ∈ terms n → a (n+1) < t^6+1 → a (n+1) ∈ W) :
      V.card ≤ (i+1)*(1+W.card) := by
    let E := (range i).image (fun n => a (n+1))
    have inc : V ⊆ E ∪ W := by
      intro x hx
      obtain ⟨b, n, rfl⟩ := hv x hx
      by_cases h : n < i
      · exact mem_union_left _ (mem_image.mpr ⟨n, mem_range.mpr h, rfl⟩)
      · exact mem_union_right _ (hw n ((seen_iff _ _).mpr ⟨i, hi, by omega, he⟩) b)
    have small : E.card ≤ i := card_image_le.trans (card_range i).le
    refine (card_le_card inc).trans ((card_union_le E W).trans ?_)
    rw [add_mul, one_mul, mul_add, mul_one]
    omega
  constructor
  · intro m odd hm
    obtain ⟨i, hi, he⟩ := allOdd m odd hm
    refine ⟨i+1, ?_⟩
    intro t _
    refine estimate m i t hi he _ _ ?_ ?_
    · intro x hx
      obtain ⟨b, h⟩ := mem_filter.mp hx
      exact ⟨mem_range.mp b, h⟩
    · intro n h b
      exact mem_filter.mpr ⟨mem_range.mpr b, n, rfl, .inl h⟩
  · intro m odd hm
    obtain ⟨i, hi, he⟩ := allOdd m odd hm
    refine ⟨i+1, ?_⟩
    intro t _
    refine estimate m i t hi he _ _ ?_ ?_
    · intro x hx
      obtain ⟨b, n, h, _⟩ := mem_filter.mp hx
      exact ⟨mem_range.mp b, n, h⟩
    · intro n h b
      exact mem_filter.mpr ⟨mem_range.mpr b, n, rfl, .inl h⟩

end OMA.R_oeis_a334126_R1_H2_R1
