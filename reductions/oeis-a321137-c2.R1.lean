import OMAStatements.S_oeis_a321137_c2

/-!
Reduction for OEIS A321137 (base-14 multiplicative persistence 11):
On reduced numbers, `digitProduct` is injective and maps persistence 11 to a positive 13-smooth
number of persistence 10. Moreover, any positive multiple of 14 has trailing base-14 digit 0, so
its digit product is 0 and its persistence is at most 1. Hence every positive 13-smooth number of
persistence 10 avoids either 2 or 7, splitting finiteness into two disjoint 5-prime families.
-/

namespace OMA.R_oeis_a321137_c2_R1

open OMA.S_oeis_a321137_c2 Function

private theorem prime_le_of_list_prod {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (small : ∀ d ∈ l, d < 14) (nonzero : l.prod ≠ 0) (hd : p ∣ l.prod) : p ≤ 13 := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons d ds ih =>
    simp only [List.prod_cons] at nonzero hd
    rcases hp.dvd_mul.mp hd with h | h
    · have hd0 := (mul_ne_zero_iff.mp nonzero).1
      have hs := small d (List.mem_cons_self ..)
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h).trans (by omega)
    · exact ih (fun e he => small e (List.mem_cons_of_mem d he)) (mul_ne_zero_iff.mp nonzero).2 h

private theorem smooth {n p : ℕ} (hn : 0 < digitProduct n) (hp : p.Prime)
    (hd : p ∣ digitProduct n) : p ≤ 13 := by
  by_cases hz : n = 0
  · simp [digitProduct, hz] at hn
  · simp only [digitProduct, if_neg hz] at hn hd
    exact prime_le_of_list_prod hp _ (fun _ => Nat.digits_lt_base (by decide)) hn.ne' hd

private theorem persistence_step {n k : ℕ} (h : Persistence n (k + 1)) :
    Persistence (digitProduct n) k := by
  refine ⟨?_, ?_⟩
  · have hm := h.1
    change (digitProduct^[k + 1]) n < 14 at hm
    rwa [Function.iterate_succ_apply] at hm
  · intro j hj
    change (digitProduct^[j]) (digitProduct n) < 14 at hj
    have hmem : (digitProduct^[j + 1]) n < 14 := by
      simpa only [Function.iterate_succ_apply] using hj
    have hle := h.2 hmem
    omega

private theorem digitProduct_eq_zero_of_dvd_14 {m : ℕ} (hm : 0 < m) (h14 : 14 ∣ m) :
    digitProduct m = 0 := by
  simp only [digitProduct, if_neg hm.ne']
  rw [Nat.digits_def' (by decide : 1 < 14) hm, List.prod_cons, Nat.mod_eq_zero_of_dvd h14, zero_mul]

private theorem not_dvd_14_of_persistence_10 {m : ℕ} (hm : 0 < m) (hp : Persistence m 10) :
    ¬ 2 ∣ m ∨ ¬ 7 ∣ m := by
  by_contra h
  push_neg at h
  have h14 : 14 ∣ m := by
    have hmul : 2 * 7 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h.1 h.2
    simpa using hmul
  have hdp : digitProduct m = 0 := digitProduct_eq_zero_of_dvd_14 hm h14
  have hmem : (digitProduct^[1]) m < 14 := by
    simp [hdp]
  have hle := hp.2 hmem
  omega

/-- Finiteness of odd 13-smooth positive integers with base-14 multiplicative persistence 10. -/
def H1 : Prop :=
  {m : ℕ | 0 < m ∧ Persistence m 10 ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) ∧ ¬ 2 ∣ m}.Finite

/-- Finiteness of 7-free 13-smooth positive integers with base-14 multiplicative persistence 10. -/
def H2 : Prop :=
  {m : ℕ | 0 < m ∧ Persistence m 10 ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) ∧ ¬ 7 ∣ m}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321137_c2.main := by
  intro hodd hno7
  have hi : Set.InjOn digitProduct {n : ℕ | Reduced n ∧ Persistence n 11} := by
    intro a ha b hb e
    exact le_antisymm (ha.1 b e.symm) (hb.1 a e)
  refine Set.Finite.of_finite_image ((hodd.union hno7).subset ?_) hi
  rintro _ ⟨n, ⟨_, h11⟩, rfl⟩
  have h10 : Persistence (digitProduct n) 10 := persistence_step h11
  have hm0 : 0 < digitProduct n := by
    by_contra! hzero
    have hmem : (digitProduct^[0]) (digitProduct n) < 14 := by
      simpa using (show digitProduct n < 14 by omega)
    have := h10.2 hmem
    omega
  have hsm : ∀ p : ℕ, p.Prime → p ∣ digitProduct n → p ≤ 13 :=
    fun _ hp hd => smooth hm0 hp hd
  rcases not_dvd_14_of_persistence_10 hm0 h10 with h2 | h7
  · exact Or.inl ⟨hm0, h10, hsm, h2⟩
  · exact Or.inr ⟨hm0, h10, hsm, h7⟩

end OMA.R_oeis_a321137_c2_R1
