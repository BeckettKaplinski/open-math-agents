import OMAReductions.R_oeis_a352849_R1
import Mathlib

/-!
Reduction `oeis-a352849.R1.H2.R1`: reduce non-prime-power surjectivity of A352849 to
the infinitely-often recurrence of multiples of the radical `rad(m) = ∏ p ∈ m.primeFactors, p`,
split by whether `m` has exactly 2 distinct prime factors (`H1`) or at least 3 (`H2`).

Key unconditional lemma proved here:
If `m ≥ 1` and `rad(m) ∣ a n` for infinitely many `n`, then `m` must occur in `a`.
Proof: Suppose `m` never occurs. Since `a` is injective (all terms are `Nodup`), there is
`N ≥ 3` such that `a j ≥ m` for all `j ≥ N`. Pick `n ≥ N` with `rad(m) ∣ a n`. Then both
`a (n + 1)` and `a (n + 2)` are coprime to `a n`, hence to `rad(m)`, hence to `m`. Thus `m`
is eligible at step `n + 3`, giving `a (n + 3) ≤ m ≤ a (n + 3)`, contradiction.
-/

namespace OMA.R_oeis_a352849_R1_H2_R1
open OMA.S_oeis_a352849

/-- For every non-prime-power `m ≥ 1` with exactly two distinct prime factors,
`rad(m)` divides infinitely many terms of `a`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ¬ IsPrimePow m → m.primeFactors.card = 2 →
    ∀ N : ℕ, ∃ n ≥ N, (∏ p ∈ m.primeFactors, p) ∣ a n

/-- For every non-prime-power `m ≥ 1` with at least three distinct prime factors,
`rad(m)` divides infinitely many terms of `a`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ¬ IsPrimePow m → 3 ≤ m.primeFactors.card →
    ∀ N : ℕ, ∃ n ≥ N, (∏ p ∈ m.primeFactors, p) ∣ a n

section Helpers

private lemma len (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma mem_le_sum {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

private lemma pick (k : ℕ) (pos : ∀ x ∈ terms k, 0 < x) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    (next (terms k)).Coprime ((terms k).getD 0 0) ∧
    (next (terms k)).Coprime ((terms k).getD 1 0) := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes ((terms k).sum + 1)
  have fresh : p ∉ terms k := fun e => by have := mem_le_sum e; omega
  have cop (i : ℕ) (hi : i < 2) : p.Coprime ((terms k).getD i 0) := by
    have e : (terms k).getD i 0 ∈ terms k := by
      rw [List.getD_eq_getElem _ _ (show i < (terms k).length by rw [len]; omega)]
      exact List.getElem_mem ..
    exact Nat.coprime_of_lt_prime (pos _ e).ne' (by have := mem_le_sum e; omega) hp
  exact Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧
    x.Coprime ((terms k).getD 0 0) ∧ x.Coprime ((terms k).getD 1 0)})
    ⟨p, hp.pos, fresh, cop 0 (by decide), cop 1 (by decide)⟩

private lemma history (k : ℕ) : (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have h := pick k ih.2
    refine ⟨List.nodup_cons.mpr ⟨h.2.1, ih.1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact h.1
    · exact ih.2 _ h'

private lemma later (k i d : ℕ) (h : i < k + 3) :
    (terms (k + d)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, terms, List.reverse_cons, List.getD_append, ih]
    simp only [List.length_reverse, len]
    omega

private lemma a_eq_getElem (k i : ℕ) (h : i < k + 3) :
    a (i + 1) = (terms k).reverse[i]'(by simp only [List.length_reverse, len]; omega) := by
  unfold a
  rw [Nat.add_sub_cancel]
  have heq : (terms (i + 1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
    by_cases hle : i + 1 ≤ k
    · have := later (i + 1) i (k - (i + 1)) (by omega)
      rw [show i + 1 + (k - (i + 1)) = k by omega] at this
      exact this.symm
    · have := later k i (i + 1 - k) (by omega)
      rwa [show k + (i + 1 - k) = i + 1 by omega] at this
  rw [heq, List.getD_eq_getElem _ _ (by simp only [List.length_reverse, len]; omega)]

private lemma a_eq_next (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq_getElem (k + 1) (k + 3) (by omega)]
  simp [terms, List.reverse_cons, len]

private lemma head_eq_a (k : ℕ) : (terms k).getD 0 0 = a (k + 3) := by
  have hlen : (terms k).length = k + 3 := len k
  have h := a_eq_getElem k (k + 2) (by omega)
  change a (k + 3) = _ at h
  rw [h, List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_reverse]
  congr 1
  omega

private lemma snd_eq_a (k : ℕ) : (terms k).getD 1 0 = a (k + 2) := by
  have hlen : (terms k).length = k + 3 := len k
  have h := a_eq_getElem k (k + 1) (by omega)
  change a (k + 2) = _ at h
  rw [h, List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_reverse]
  congr 1
  omega

private lemma a_mem_terms (k i : ℕ) (hi : i < k + 3) : a (i + 1) ∈ terms k := by
  rw [a_eq_getElem k i hi]
  exact List.mem_reverse.mp (List.getElem_mem ..)

private lemma a_inj : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  simp only [Set.mem_ofPred_eq] at hi hj
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set k := max i' j'
  have hi' : i' < k + 3 := by omega
  have hj' : j' < k + 3 := by omega
  rw [a_eq_getElem k i' hi', a_eq_getElem k j' hj'] at hij
  have hnodup : (terms k).reverse.Nodup := List.nodup_reverse.mpr (history k).1
  have hlen : (terms k).reverse.length = k + 3 := by simp [len]
  have hfin : (⟨i', by omega⟩ : Fin (terms k).reverse.length) = ⟨j', by omega⟩ :=
    (List.nodup_iff_injective_getElem.mp hnodup) hij
  have := congrArg Fin.val hfin
  dsimp at this
  omega

private lemma eventually_ge (m : ℕ) : ∃ N ≥ 3, ∀ n ≥ N, m ≤ a n := by
  classical
  let S : Finset ℕ := (Finset.range m).filter fun x => ∃ n : ℕ, 1 ≤ n ∧ a n = x
  let f : ℕ → ℕ := fun x => if hx : ∃ n : ℕ, 1 ≤ n ∧ a n = x then Classical.choose hx else 0
  refine ⟨max 3 (S.sup f + 1), le_max_left _ _, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : a n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨n, by omega, rfl⟩⟩
  have hf_le : f (a n) ≤ S.sup f := Finset.le_sup hmem
  have hex : ∃ n' : ℕ, 1 ≤ n' ∧ a n' = a n := ⟨n, by omega, rfl⟩
  have hspec := Classical.choose_spec hex
  have hf_eq : f (a n) = Classical.choose hex := by simp [f, hex]
  have heq : Classical.choose hex = n := a_inj hspec.1 (by omega : 1 ≤ n) hspec.2
  omega

private lemma coprime_of_coprime_rad {x m : ℕ} (hm : 0 < m)
    (h : x.Coprime (∏ p ∈ m.primeFactors, p)) : x.Coprime m := by
  by_contra hnc
  obtain ⟨p, hp, hpx, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  have hpr : p ∣ ∏ q ∈ m.primeFactors, q := Finset.dvd_prod_of_mem id hmem
  exact hp.not_dvd_one ((Nat.dvd_gcd hpx hpr).trans (by rw [h.gcd_eq_one]))

private lemma mem_of_rad_io {m : ℕ} (hm : 1 ≤ m)
    (hio : ∀ N : ℕ, ∃ n ≥ N, (∏ p ∈ m.primeFactors, p) ∣ a n) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  by_contra hmiss
  push Not at hmiss
  obtain ⟨N, hN3, hge⟩ := eventually_ge m
  obtain ⟨n, hn, hdvd⟩ := hio N
  have hc1 : (a (n + 1)).Coprime (a n) := by
    obtain ⟨k, rfl⟩ := show ∃ k, n = k + 3 from ⟨n - 3, by omega⟩
    have := (pick k (history k).2).2.2.1
    rw [head_eq_a, ← a_eq_next] at this
    exact this
  have hc2 : (a (n + 2)).Coprime (a n) := by
    obtain ⟨k, rfl⟩ := show ∃ k, n = k + 3 from ⟨n - 3, by omega⟩
    have := (pick (k + 1) (history (k + 1)).2).2.2.2
    rw [snd_eq_a, ← a_eq_next] at this
    exact this
  have hm1 : m.Coprime (a (n + 1)) :=
    (coprime_of_coprime_rad hm (hc1.coprime_dvd_right hdvd)).symm
  have hm2 : m.Coprime (a (n + 2)) :=
    (coprime_of_coprime_rad hm (hc2.coprime_dvd_right hdvd)).symm
  set k := n - 1
  have hk : k + 4 = n + 3 := by omega
  have hnot : m ∉ terms k := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_reverse.mpr hmem)
    have hlen : (terms k).reverse.length = k + 3 := by simp [len]
    have ha_eq : a (i + 1) = m := by
      rw [a_eq_getElem k i (by omega)]
      exact heq
    exact hmiss (i + 1) (by omega) ha_eq
  have helig : m ∈ {x : ℕ | 0 < x ∧ x ∉ terms k ∧
      x.Coprime ((terms k).getD 0 0) ∧ x.Coprime ((terms k).getD 1 0)} := by
    refine ⟨hm, hnot, ?_, ?_⟩
    · rw [head_eq_a, show k + 3 = n + 2 by omega]; exact hm2
    · rw [snd_eq_a, show k + 2 = n + 1 by omega]; exact hm1
  have hle : a (n + 3) ≤ m := by
    rw [← hk, a_eq_next]
    exact Nat.sInf_le helig
  have hge' : m ≤ a (n + 3) := hge (n + 3) (by omega)
  exact hmiss (n + 3) (by omega) (le_antisymm hle hge')

private lemma card_primeFactors_ge_two {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ IsPrimePow m) :
    2 ≤ m.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  interval_cases hc : m.primeFactors.card
  · have := Finset.card_eq_zero.mp hc
    rw [Nat.primeFactors_eq_empty] at this
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
    have hpmem : p ∈ m.primeFactors := by simp [hp_eq]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpmem
    have hm_eq : m = p ^ m.factorization p := by
      have := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at this
      exact this.symm
    have he_pos : 0 < m.factorization p :=
      hp.factorization_pos_of_dvd (by omega) hpdvd
    apply hnp
    rw [hm_eq]
    exact hp.isPrimePow.pow he_pos.ne'

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a352849_R1.H2 := by
  intro h1 h2 m hm hnp
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨1, le_rfl, ?_⟩
    simp [a, terms]
  · have hm2 : 2 ≤ m := by omega
    have hcard : 2 ≤ m.primeFactors.card := card_primeFactors_ge_two hm2 hnp
    by_cases h2c : m.primeFactors.card = 2
    · exact mem_of_rad_io hm (h1 m hm hnp h2c)
    · exact mem_of_rad_io hm (h2 m hm hnp (by omega))

end OMA.R_oeis_a352849_R1_H2_R1
