import OMAReductions.R_oeis_a384537_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio

namespace DavisPrefix
open OMA.S_oeis_a384537

-- Only bases at most the largest token in the tail can give a tail
-- width greater than one. Compute the token list just once per n.
private def bound (ts : List ℕ) := ts.foldr max 0

private lemma below {t : ℕ} {ts : List ℕ} (h : t ∈ ts) : t ≤ bound ts := by
  induction ts with
  | nil => simp at h
  | cons x xs ih =>
    change t ≤ max x (bound xs)
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private def tokens (n : ℕ) : List ℕ :=
  n.primeFactorsList.dedup.flatMap fun p =>
    let e := n.primeFactorsList.count p
    if 1 < e then [p, e] else [p]

private lemma tokens_eq (n : ℕ) : tokens n = factorTokens n := by
  have h : (n.primeFactors.sort (· ≤ ·)) = n.primeFactorsList.dedup := by
    have hs := (List.toFinset_sort (· ≤ ·) (List.nodup_dedup n.primeFactorsList)).mpr
      ((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _))
    have ht : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
      rw [← Nat.toFinset_factors]
      ext; simp
    rwa [ht] at hs
  simp only [tokens, factorTokens, h, Nat.primeFactorsList_count_eq]

private def short (n : ℕ) : Bool :=
  let ts := tokens n
  (List.range (bound ts.tail + 1)).all fun b =>
    decide (b < 2 ∨ concatenate b ts ≠ n)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 513).all short = true := by decide +kernel

-- In fact every tail token fits in a single digit in any Davis base.
theorem narrow {n b : ℕ} (hn : n ≤ 512) (hb : IsDavisIn n b) :
    ∀ t ∈ (factorTokens n).tail, t < b := by
  intro t ht
  by_contra! le
  have h := List.all_eq_true.mp checked n (List.mem_range.mpr (by omega))
  unfold short at h
  rw [tokens_eq] at h
  have v := List.all_eq_true.mp h b (List.mem_range.mpr (Nat.lt_succ_of_le (le.trans (below ht))))
  exact ((of_decide_eq_true v).resolve_left (not_lt_of_ge hb.1)) hb.2.2.2

end DavisPrefix

theorem OMA.solution : OMA.R_oeis_a384537_R1_H1_R1.H1 := by
  intro n b c hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hc hw
  obtain ⟨t, ht, ne⟩ := hw
  apply ne
  by_cases h : t = 0
  · simp [h]
  · rw [Nat.digits_of_lt b t h (DavisPrefix.narrow (by omega) hb t ht),
      Nat.digits_of_lt c t h (DavisPrefix.narrow (by omega) hc t ht)]
