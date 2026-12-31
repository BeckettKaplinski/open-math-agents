import OMAReductions.R_oeis_a364969_R1_H2_R2

/-!
# A364969: remove short prefix replays from the mode test

Credit: @qtyan0721 with OpenAI Codex (GPT-6).
Source: https://oeis.org/A364969
Target: H1 of @anywheredoor's #161618. The gain lemma reuses our
#423084. Rank charging is also used by @NIGHTPURI in #329800.

At time n+2, look back at positions i = 1,...,n. For any selected
label w, its occurrences see exactly the ranks 1,...,D_w(n). Even
occurrences generate the lookup of this rank two steps later. Remove
these outputs, leaving the odd terms, the seed at 2 and the outputs
from unselected labels. Reinstating the entire prefix for each w
introduces an error only for its odd visits. The identity is exact and
holds for every finite set of labels, selected afresh at each time.

Use shorter instances of the mode test on the reinstated prefixes.
H1 bounds the extra twos introduced by completing the ranks. H2 is
a frequency comparison just on the residual terms. Other labels'
errors can only help. The fourth-power cutoff and the split 1:9
are experimental. Neither estimate is proved here.
-/

namespace OMA.R_oeis_a364969_R1_H2_R2_H1_R1
open OMA.S_oeis_a364969 Finset
open OMA.R_oeis_a364969_R1_H2_R2
  (cnt_succ pre_length bounds even_step odd_step)

/-- At most one extra two per ten retained twos. -/
def H1 : Prop :=
  ∀ n : ℕ, 80 ≤ n →
    let W := (Icc 1 (n+2)).filter fun w => 4 * w^4 ≤ n+2 ∧ 20 ≤ (pre n).count w
    10 * (∑ j ∈ range n, if (j+1)%2=1 ∧ a (j+1) ∈ W ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ≤
      ∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=2 then 1 else 0

/-- On the retained positions, a rival has at most nine tenths as
many visits as two. Both initial terms go to label 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 ≤ n → ∀ x : ℕ, x ≠ 2 →
    let W := (Icc 1 (n+2)).filter fun w => 4 * w^4 ≤ n+2 ∧ 20 ≤ (pre n).count w
    10 * ((if x=1 then 2 else 0) +
      ∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=x then 1 else 0) ≤
    9 * (∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=2 then 1 else 0)

lemma gain (W : Finset ℕ) (n b : ℕ) :
    (∑ w ∈ W, (pre ((pre (n+1)).count w)).count b) =
      (∑ w ∈ W, (pre ((pre n).count w)).count b) +
      if a (n+1) ∈ W ∧ a ((pre (n+1)).count (a (n+1))) = b then 1 else 0 := by
  classical
  let z := a (n+1)
  let c : ℕ := if a ((pre (n+1)).count z) = b then 1 else 0
  have single (w : ℕ) :
      (pre ((pre (n+1)).count w)).count b =
      (pre ((pre n).count w)).count b + if z = w then c else 0 := by
    by_cases he : z = w
    · subst w
      unfold c z
      rw [cnt_succ n,if_pos rfl,cnt_succ,if_pos rfl]
    · have neq : a (n+1) ≠ w := he
      rw [cnt_succ n,if_neg neq,if_neg he]
      simp
  simp_rw [single]
  rw [sum_add_distrib,sum_ite_eq]
  unfold c z
  by_cases h : a (n+1) ∈ W <;> simp [h]

lemma local_balance (W : Finset ℕ) (n x : ℕ) :
    (if ((n+1)%2=1 ∨ a (n+1) ∉ W) ∧ a (n+3)=x then 1 else 0) +
    (if a (n+1) ∈ W ∧ a ((pre (n+1)).count (a (n+1))) = x then 1 else 0) =
    (if a (n+3) = x then 1 else 0) +
    (if (n+1)%2=1 ∧ a (n+1) ∈ W ∧
      a ((pre (n+1)).count (a (n+1))) = x then 1 else 0) := by
  by_cases odd : (n+1)%2=1
  · simp [odd]
  by_cases h : a (n+1) ∈ W
  · have rank := odd_step (m:=n+1) (by omega) (by omega)
    have b := bounds (n+2) (by omega)
    have lookup := even_step (m:=n+2) (by omega) (by omega) b.1 b.2
    rw [rank] at lookup
    simp [odd,h,lookup]
  · simp [odd,h]

/-- Retained hits plus prefix counts equal actual hits plus overcount. -/
theorem replay (W : Finset ℕ) (n x : ℕ) :
    ((if x=1 then 2 else 0) +
    ∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=x then 1 else 0) +
    (∑ w ∈ W, (pre ((pre n).count w)).count x) =
    (pre (n+2)).count x +
    (∑ j ∈ range n, if (j+1)%2=1 ∧ a (j+1) ∈ W ∧
      a ((pre (j+1)).count (a (j+1))) = x then 1 else 0) := by
  induction n with
  | zero =>
    have e : pre 2 = [1,1] := by decide
    change _ = (pre 2).count x + _
    rw [e]
    have z : pre 0 = [] := rfl
    by_cases h : x=1
    · subst x
      simp [z]
    · simp [z,h,Ne.symm h]
  | succ n ih =>
    rw [sum_range_succ, gain, show n+1+2=n+2+1 by omega, cnt_succ (n+2), sum_range_succ,
      show n+2+1=n+3 by omega]
    have step := local_balance W n x
    omega

lemma mono (x : ℕ) {i j : ℕ} (h : i ≤ j) : (pre i).count x ≤ (pre j).count x := by
  have m : Monotone (fun n => (pre n).count x) := by
    apply monotone_nat_of_le_succ
    intro n
    change (pre n).count x ≤ (pre (n+1)).count x
    rw [cnt_succ]
    omega
  exact m h

lemma block {n x : ℕ} (ne : x ≠ 2) (l u k : ℕ) (lo : l ≤ n) (hi : n ≤ u)
    (base : (pre l).count 2 = k)
    (check : (pre u).all (fun y => decide (y=2 ∨ (pre u).count y ≤ k)) = true) :
    (pre n).count x ≤ (pre n).count 2 := by
  have bound : (pre u).count x ≤ k := by
    by_contra! fail
    simp only [List.all_eq_true,decide_eq_true_eq] at check
    exact fail.not_ge ((check x (List.count_pos_iff.mp (by omega))).resolve_left ne)
  exact ((mono x hi).trans bound).trans (base.ge.trans (mono 2 lo))

lemma small {t x : ℕ} (ge : 20 ≤ t) (lt : t < 82) (ne : x ≠ 2) :
    (pre t).count x ≤ (pre t).count 2 := by
  by_cases a : t ≤ 25
  · exact block ne 20 25 6 ge a (by decide +kernel) (by decide +kernel)
  by_cases b : t ≤ 33
  · exact block ne 26 33 8 (by omega) b (by decide +kernel) (by decide +kernel)
  by_cases c : t ≤ 51
  · exact block ne 34 51 10 (by omega) c (by decide +kernel) (by decide +kernel)
  by_cases d : t ≤ 75
  · exact block ne 52 75 14 (by omega) d (by decide +kernel) (by decide +kernel)
  exact block ne 76 81 17 (by omega) (by omega) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R2.H1 := by
  intro charge margin t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ge x
    by_cases eq : x=2
    · subst x
      exact le_rfl
    by_cases early : t < 82
    · exact small ge early eq
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=n+2 := ⟨t-2,by omega⟩
    let W := (Icc 1 (n+2)).filter fun w => 4 * w^4 ≤ n+2 ∧ 20 ≤ (pre n).count w
    have prefixes :
        (∑ w ∈ W, (pre ((pre n).count w)).count x) ≤
        (∑ w ∈ W, (pre ((pre n).count w)).count 2) := by
      apply sum_le_sum
      intro w hw
      have cap := List.count_le_length (l:=pre n) (a:=w)
      rw [pre_length] at cap
      exact ih _ (by omega : (pre n).count w < n+2) (mem_filter.mp hw).2.2 x
    have h := charge n (by omega)
    have k := margin n (by omega) x eq
    have first := replay W n 2
    have other := replay W n x
    rw [if_neg (by decide : (2:ℕ) ≠ 1),zero_add] at first
    dsimp only at h k
    unfold W at prefixes first other
    omega

end OMA.R_oeis_a364969_R1_H2_R2_H1_R1

