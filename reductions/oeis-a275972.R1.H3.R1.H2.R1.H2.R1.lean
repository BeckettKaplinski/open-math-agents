import OMAReductions.R_oeis_a275972_R1_H3_R1_H2_R1

/-!
# A275972, exactly six parts

Source: https://oeis.org/A275972
Based on @Value-DD, Left to Solve note 733239, and the previously merged
identity compare_size. For a positive ordered six-tuple, consider the 301
signed equality planes up to sign. Let P be the composition count minus
plane incidences plus rank-two incidences with weight h - 1 for a flat
containing h planes. Then P - 720 D6 is nonnegative and bounded above by
weighted rank-three incidences.

H1 gives the initial counts before seven parts become possible. H2 covers
the remaining finite interval. It can be checked by enumerating four
strict parts and checking x, y, y-x, x+y against positive differences of
subset sums for the last two parts x < y. H3 gives single-total bounds
from the rank argument, with p = 60480 P and e = 60480 times the upper
bound on rank-three incidences for odd totals. It does not compare neighbors.
The proof below checks both directions and both strict thresholds.

Reproduction code and computations:
https://github.com/SebastianMontemayorTrujillo/aimathproofs/tree/main/oeis/A275972/Six
-/

namespace OMA.R_oeis_a275972_R1_H3_R1_H2_R1_H2_R1
open Finset

/- The rank-two upper bound at even n and the lower bounds at odd n
    imply both strict inequalities for six parts from 666 onward. -/
set_option maxHeartbeats 8000000 in
theorem rank_comparison (f : ℕ → ℕ)
    (hb : ∀ n : ℕ, 665 ≤ n →
      let x : ℤ := n
      let p : ℤ :=
        if n % 12 = 0 then 504*x^5 - 164430*x^4 + 22027565*x^3 - 267957900*x^2 + 1178212896*x - 1898588160 else
        if n % 12 = 1 then 504*x^5 - 144585*x^4 + 16130590*x^3 - 160324500*x^2 + 485180346*x - 340842355 else
        if n % 12 = 2 then 504*x^5 - 164430*x^4 + 21507640*x^3 - 249446400*x^2 + 964777296*x - 1101215360 else
        if n % 12 = 3 then 504*x^5 - 144585*x^4 + 16343390*x^3 - 167466600*x^2 + 561855546*x - 608049855 else
        if n % 12 = 4 then 504*x^5 - 164430*x^4 + 21814765*x^3 - 259625100*x^2 + 1077043296*x - 1508738560 else
        if n % 12 = 5 then 504*x^5 - 144585*x^4 + 16130590*x^3 - 160862100*x^2 + 493647546*x - 374218355 else
        if n % 12 = 6 then 504*x^5 - 164430*x^4 + 21720440*x^3 - 257241600*x^2 + 1057479696*x - 1457688960 else
        if n % 12 = 7 then 504*x^5 - 144585*x^4 + 16130590*x^3 - 159133800*x^2 + 460685946*x - 218200255 else
        if n % 12 = 8 then 504*x^5 - 164430*x^4 + 21814765*x^3 - 260162700*x^2 + 1085510496*x - 1542114560 else
        if n % 12 = 9 then 504*x^5 - 144585*x^4 + 16343390*x^3 - 168657300*x^2 + 586349946*x - 730691955 else
        if n % 12 = 10 then 504*x^5 - 164430*x^4 + 21507640*x^3 - 248908800*x^2 + 956310096*x - 1067839360 else
                            504*x^5 - 144585*x^4 + 16130590*x^3 - 159671400*x^2 + 469153146*x - 251576255
      let e : ℤ := if n % 3 = 0 then 4561776360*x^2 + 37729851840*x + 59947296480
                    else 4114526760*x^2 + 35386826400*x + 57339459360
      43545600 * (f n : ℤ) ≤ p ∧ (Odd n → p ≤ 43545600 * (f n : ℤ) + e))
    (n : ℕ) (he : Even n) (hn : 666 ≤ n) :
    f n < f (n-1) ∧ f n < f (n+1) := by
  have hn2 := Nat.even_iff.mp he
  have h0 := (hb n (by omega)).1
  have hl := (hb (n-1) (by omega)).2 (Nat.odd_iff.mpr (by omega))
  have hr := (hb (n+1) (by omega)).2 (Nat.odd_iff.mpr (by omega))
  obtain ⟨r,hr5,hlo,hm,hm',hl3,hp,hp3⟩ :
      ∃ r : ℕ, r ≤ 5 ∧ 666 + 2*r ≤ n ∧ n % 12 = (666+2*r) % 12 ∧
        (n-1) % 12 = (665+2*r) % 12 ∧ (n-1) % 3 = (665+2*r) % 3 ∧
        (n+1) % 12 = (667+2*r) % 12 ∧ (n+1) % 3 = (667+2*r) % 3 := by
    refine ⟨((n-666) % 12)/2, ?_⟩
    omega
  rw [hm] at h0
  rw [hm',hl3,Nat.cast_sub (by omega : 1 ≤ n)] at hl
  rw [hp,hp3,Nat.cast_add] at hr
  have gap (a b : ℕ) (p q e : ℤ) (ha : 43545600 * (a : ℤ) ≤ p)
      (hb' : q ≤ 43545600 * (b : ℤ) + e) (hg : 0 < q - p - e) : a < b := by omega
  obtain ⟨y,hy,hy'⟩ : ∃ y : ℤ, 0 ≤ y ∧ (n : ℤ) = 666 + 2*(r : ℤ) + y :=
    ⟨(n : ℤ) - (666 + 2*(r : ℤ)), by omega, by omega⟩
  refine ⟨gap _ _ _ _ _ h0 hl ?_, gap _ _ _ _ _ h0 hr ?_⟩
  all_goals
    rw [hy']
    interval_cases r <;> norm_num <;> linarith only [hy, pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4]

/-- Exact six-part counts in the range where the six-plus tail is just six. -/
def H1 : Prop :=
  let f := fun n : ℕ => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
    A.sum id = B.sum id → A = B)).filter (fun s => s.card = 6)).card
  let t : List ℕ := [
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3,
      2, 7, 5, 11, 7, 21, 16, 30, 20, 51, 34, 67, 45, 101, 75, 138, 96, 201, 145, 261, 178, 361, 272, 469,
      317, 614, 435, 782, 552, 1026, 746, 1261, 893, 1619, 1156, 1955, 1384, 2454, 1788, 3001, 2151, 3648,
      2648, 4348, 3103, 5259, 3930, 6232, 4486, 7395, 5515, 8694, 6368, 10389, 7689, 11942, 8829, 14055,
      10525, 15974, 11880]
  ∀ n : ℕ, n ≤ 126 → f n = t.getD n 0

/-- After the initial table and below the rank bound, both gaps are positive. -/
def H2 : Prop :=
  let f := fun n : ℕ => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
    A.sum id = B.sum id → A = B)).filter (fun s => s.card = 6)).card
  f 126 < f 127 ∧ ∀ n : ℕ, Even n → 128 ≤ n → n ≤ 664 → f n < f (n-1) ∧ f n < f (n+1)

/-- The incidence bounds at a single total. -/
def H3 : Prop :=
  let f := fun n : ℕ => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
    A.sum id = B.sum id → A = B)).filter (fun s => s.card = 6)).card
  ∀ n : ℕ, 665 ≤ n →
    let x : ℤ := n
    let p : ℤ :=
      if n % 12 = 0 then 504*x^5 - 164430*x^4 + 22027565*x^3 - 267957900*x^2 + 1178212896*x - 1898588160 else
      if n % 12 = 1 then 504*x^5 - 144585*x^4 + 16130590*x^3 - 160324500*x^2 + 485180346*x - 340842355 else
      if n % 12 = 2 then 504*x^5 - 164430*x^4 + 21507640*x^3 - 249446400*x^2 + 964777296*x - 1101215360 else
      if n % 12 = 3 then 504*x^5 - 144585*x^4 + 16343390*x^3 - 167466600*x^2 + 561855546*x - 608049855 else
      if n % 12 = 4 then 504*x^5 - 164430*x^4 + 21814765*x^3 - 259625100*x^2 + 1077043296*x - 1508738560 else
      if n % 12 = 5 then 504*x^5 - 144585*x^4 + 16130590*x^3 - 160862100*x^2 + 493647546*x - 374218355 else
      if n % 12 = 6 then 504*x^5 - 164430*x^4 + 21720440*x^3 - 257241600*x^2 + 1057479696*x - 1457688960 else
      if n % 12 = 7 then 504*x^5 - 144585*x^4 + 16130590*x^3 - 159133800*x^2 + 460685946*x - 218200255 else
      if n % 12 = 8 then 504*x^5 - 164430*x^4 + 21814765*x^3 - 260162700*x^2 + 1085510496*x - 1542114560 else
      if n % 12 = 9 then 504*x^5 - 144585*x^4 + 16343390*x^3 - 168657300*x^2 + 586349946*x - 730691955 else
      if n % 12 = 10 then 504*x^5 - 164430*x^4 + 21507640*x^3 - 248908800*x^2 + 956310096*x - 1067839360 else
                          504*x^5 - 144585*x^4 + 16130590*x^3 - 159671400*x^2 + 469153146*x - 251576255
    let e : ℤ := if n % 3 = 0 then 4561776360*x^2 + 37729851840*x + 59947296480
                  else 4114526760*x^2 + 35386826400*x + 57339459360
    43545600 * (f n : ℤ) ≤ p ∧ (Odd n → p ≤ 43545600 * (f n : ℤ) + e)

theorem both (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (he : Even n) (hp : 0 < n) :
  let f := fun n : ℕ => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
    A.sum id = B.sum id → A = B)).filter (fun s => s.card = 6)).card
  (f n ≤ f (n-1) ∧ (f n < f (n-1) ↔ 66 ≤ n)) ∧
  (f n ≤ f (n+1) ∧ (f n < f (n+1) ↔ 62 ≤ n)) := by
  intro f
  have hm := Nat.even_iff.mp he
  by_cases hn : 128 ≤ n
  · have hh : f n < f (n-1) ∧ f n < f (n+1) := by
      by_cases hr : 666 ≤ n
      · exact rank_comparison f h₃ n he hr
      exact h₂.2 n he hn (by omega)
    exact ⟨⟨hh.1.le,by omega⟩, hh.2.le, by omega⟩
  let t : List ℕ := [
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3,
      2, 7, 5, 11, 7, 21, 16, 30, 20, 51, 34, 67, 45, 101, 75, 138, 96, 201, 145, 261, 178, 361, 272, 469,
      317, 614, 435, 782, 552, 1026, 746, 1261, 893, 1619, 1156, 1955, 1384, 2454, 1788, 3001, 2151, 3648,
      2648, 4348, 3103, 5259, 3930, 6232, 4486, 7395, 5515, 8694, 6368, 10389, 7689, 11942, 8829, 14055,
      10525, 15974, 11880]
  have hf : ∀ m : ℕ, m ≤ 126 → f m = t.getD m 0 := h₁
  have ht : ∀ i : Fin 63,
      let m := 2*i.val+2
      (t.getD m 0 ≤ t.getD (m-1) 0 ∧ (t.getD m 0 < t.getD (m-1) 0 ↔ 66 ≤ m)) := by
    unfold t
    decide +kernel
  have htp : ∀ i : Fin 62,
      let m := 2*i.val+2
      t.getD m 0 ≤ t.getD (m+1) 0 ∧ (t.getD m 0 < t.getD (m+1) 0 ↔ 62 ≤ m) := by
    unfold t
    decide +kernel
  let i : Fin 63 := ⟨n/2-1,by omega⟩
  have eq : n = 2*i.val+2 := by unfold i; simp; omega
  constructor
  · rw [hf n (by omega),hf (n-1) (by omega),eq]
    exact ht i
  · by_cases e : n = 126
    · rw [e]
      exact ⟨h₂.1.le, iff_of_true h₂.1 (by decide)⟩
    rw [hf n (by omega),hf (n+1) (by omega),eq]
    exact htp ⟨i.val,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275972_R1_H3_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ m hm
  exact (OMA.R_oeis_a275972_R1_H3_R1_H2_R1.compare_size 5 m hm).mp
    (both h₁ h₂ h₃ (2*m) (even_two_mul m) (by omega)).1.1

end OMA.R_oeis_a275972_R1_H3_R1_H2_R1_H2_R1
