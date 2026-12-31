import OMAStatements.S_oeis_a255348_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a255348_c2

lemma pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => simp [pre]
  | succ n ih => simp [pre, ih]

lemma mem_pre (n x : ℕ) : x ∈ pre n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h.symm⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · exact Or.inl ⟨i, h1, h⟩
      · subst h1; exact Or.inr h.symm

def Cmp (x y : ℕ) : Prop := x.primeFactors ⊆ y.primeFactors ∨ y.primeFactors ⊆ x.primeFactors

lemma a_zero : a 0 = 1 := by simp [a, next, pre]
lemma a_one : a 1 = 2 := by simp [a, next, pre]

lemma a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = sInf {m : ℕ | 0 < m ∧ m ∉ pre (n+1) ∧ Cmp m (a n)} := by
  have h1 : ¬ (pre (n+1)).length < 2 := by rw [pre_length]; omega
  have h2 : (pre (n+1)).getLastD 0 = a n := by simp [pre, a]
  conv_lhs => rw [a, next, if_neg h1, h2]
  rfl

lemma bdd (N : ℕ) : ∃ B, ∀ i < N, a i ≤ B :=
  ⟨(Finset.range N).sup a, fun i hi => Finset.le_sup (f := a) (Finset.mem_range.mpr hi)⟩

lemma a_spec (n : ℕ) (hn : 1 ≤ n) :
    0 < a (n+1) ∧ a (n+1) ∉ pre (n+1) ∧ Cmp (a (n+1)) (a n) := by
  rw [a_succ n hn]
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ pre (n+1) ∧ Cmp m (a n)})
  obtain ⟨B, hB⟩ := bdd (n+1)
  have key : ∀ m, B < m → m ∉ pre (n+1) := by
    intro m hm h
    obtain ⟨i, hi, h⟩ := (mem_pre _ _).1 h
    have := hB i hi
    omega
  rcases Nat.eq_zero_or_pos (a n) with h0 | h0
  · exact ⟨B+1, by omega, key _ (by omega), Or.inr (by simp [h0])⟩
  · have h3 : B + 1 ≤ a n * (B+1) := Nat.le_mul_of_pos_left _ h0
    exact ⟨a n * (B+1), by omega, key _ (by omega),
      Or.inr (Nat.primeFactors_mono (Dvd.intro _ rfl) (by omega))⟩

lemma a_le (n : ℕ) (hn : 1 ≤ n) (c : ℕ) (hc : 0 < c) (hu : ∀ i, a i ≠ c) (h : Cmp c (a n)) :
    a (n+1) ≤ c := by
  rw [a_succ n hn]
  refine Nat.sInf_le ⟨hc, ?_, h⟩
  rw [mem_pre]
  rintro ⟨i, _, h⟩
  exact hu i h

lemma a_pos (n : ℕ) : 0 < a n := by
  rcases n with _ | _ | n
  · simp [a_zero]
  · simp [a_one]
  · exact (a_spec (n+1) (by omega)).1

lemma a_inj : Function.Injective a := by
  have key : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij h
    rcases j with _ | _ | j
    · omega
    · have : i = 0 := by omega
      subst this
      simp [a_zero, a_one] at h
    · exact (a_spec (j+1) (by omega)).2.1 ((mem_pre _ _).2 ⟨i, hij, h⟩)
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key _ _ h1)
  · exact h1
  · exact absurd h.symm (key _ _ h1)

lemma ev_not_cmp (c : ℕ) (hc : 0 < c) (hu : ∀ i, a i ≠ c) :
    ∃ N, ∀ n, N ≤ n → ¬ Cmp c (a n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (a_inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop c))
  refine ⟨N+1, fun n hn h => ?_⟩
  have h1 := a_le n (by omega) c hc hu h
  have h2 := hN (n+1) (by omega)
  omega

lemma ev_prime (m : ℕ) (hm : 0 < m) (hu : ∀ i, a i ≠ m) (p : ℕ) (hp : p.Prime) :
    ∃ N, ∀ n, N ≤ n → ¬ p ∣ a n := by
  obtain ⟨N, hN⟩ := ev_not_cmp m hm hu
  obtain ⟨B, hB⟩ := bdd N
  have hmp : 0 < m * p := Nat.mul_pos hm hp.pos
  have hc : B + 1 ≤ m * p * (B+1) := Nat.le_mul_of_pos_left _ hmp
  obtain ⟨N1, hN1⟩ := ev_not_cmp (m * p * (B+1)) (by omega) (by
    intro i hi
    rcases lt_or_ge i N with h | h
    · have := hB i h; omega
    · apply hN i h
      left
      rw [hi]
      exact Nat.primeFactors_mono ⟨p * (B+1), by ring⟩ (by omega))
  obtain ⟨B1, hB1⟩ := bdd N1
  have hlt : B1 + 1 < p ^ (B1+1) := Nat.lt_pow_self hp.one_lt
  have hpf : (p ^ (B1+1)).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  obtain ⟨N2, hN2⟩ := ev_not_cmp (p ^ (B1+1)) (by omega) (by
    intro i hi
    rcases lt_or_ge i N1 with h | h
    · have := hB1 i h; omega
    · apply hN1 i h
      right
      rw [hi, hpf, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨hp, ⟨m * (B+1), by ring⟩, by omega⟩)
  refine ⟨N2, fun n hn h => hN2 n hn (Or.inl ?_)⟩
  rw [hpf, Finset.singleton_subset_iff, Nat.mem_primeFactors]
  exact ⟨hp, h, (a_pos n).ne'⟩

lemma ev_primes (m : ℕ) (hm : 0 < m) (hu : ∀ i, a i ≠ m) (B : ℕ) :
    ∃ N, ∀ n, N ≤ n → ∀ p, p.Prime → p ≤ B → ¬ p ∣ a n := by
  induction B with
  | zero => exact ⟨0, fun n _ p hp h => absurd hp.pos (by omega)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hB : (B+1).Prime
    · obtain ⟨N1, hN1⟩ := ev_prime m hm hu (B+1) hB
      refine ⟨max N N1, fun n hn p hp h => ?_⟩
      rcases Nat.lt_or_ge B p with h1 | h1
      · have : p = B+1 := by omega
        subst this
        exact hN1 n (le_trans (le_max_right _ _) hn)
      · exact hN n (le_trans (le_max_left _ _) hn) p hp h1
    · refine ⟨N, fun n hn p hp h => ?_⟩
      have : p ≠ B+1 := by rintro rfl; exact hB hp
      exact hN n hn p hp (by omega)

lemma surj (m : ℕ) (hm : 0 < m) : ∃ n, a n = m := by
  by_contra hcon
  have hu : ∀ i, a i ≠ m := fun i h => hcon ⟨i, h⟩
  obtain ⟨N, hN⟩ := ev_prime m hm hu 2 Nat.prime_two
  obtain ⟨B, hB⟩ := bdd N
  obtain ⟨N1, hN1⟩ := ev_primes m hm hu B
  have ne1 : ∀ n, 1 ≤ n → a n ≠ 1 := by
    intro n hn h
    have := a_inj (h.trans a_zero.symm)
    omega
  have step : ∀ n, N + N1 + 1 ≤ n → (a (n+1)).primeFactors ⊆ (a n).primeFactors := by
    intro n hn
    rcases (a_spec n (by omega)).2.2 with h | h
    · exact h
    set r := ∏ p ∈ (a n).primeFactors, p with hr
    have hrpos : 0 < r := Nat.pos_of_ne_zero
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    have hrd : r ∣ a n := Nat.prod_primeFactors_dvd _
    have hry : r ∣ a (n+1) :=
      (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd _)
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne1 n (by omega))
    have hqB : B < q := by
      by_contra hh
      exact hN1 n (by omega) q hq (by omega) hqd
    have hqr : q ∣ r := Finset.dvd_prod_of_mem (fun p => p)
      (Nat.mem_primeFactors.2 ⟨hq, hqd, (a_pos n).ne'⟩)
    have hqr' := Nat.le_of_dvd hrpos hqr
    have hle : a (n+1) ≤ 2 * r := by
      apply a_le n (by omega) _ (by omega)
      · intro i hi
        rcases lt_or_ge i N with h1 | h1
        · have := hB i h1; omega
        · exact hN i h1 ⟨r, hi⟩
      · right
        intro p hp
        exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
          (Finset.dvd_prod_of_mem (fun p => p) hp).trans (Dvd.intro_left _ rfl), by omega⟩
    obtain ⟨k, hk⟩ := hry
    have hk2 : k ≤ 2 := by
      by_contra hh
      have : r * 3 ≤ r * k := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpos := a_pos (n+1)
    have h2 := hN (n+1) (by omega)
    interval_cases k
    · omega
    · rw [hk, mul_one]
      exact Nat.primeFactors_mono hrd (a_pos n).ne'
    · exact absurd ⟨r, by rw [hk]; ring⟩ h2
  have sub : ∀ k, (a (N + N1 + 1 + k)).primeFactors ⊆ (a (N + N1 + 1)).primeFactors := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact (step (N + N1 + 1 + k) (by omega)).trans ih
  obtain ⟨N2, hN2⟩ := ev_primes m hm hu (a (N + N1 + 1))
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne1 (N + N1 + 1 + N2) (by omega))
  have h1 := sub N2 (Nat.mem_primeFactors.2 ⟨hq, hqd, (a_pos _).ne'⟩)
  exact hN2 _ (by omega) q hq (Nat.le_of_mem_primeFactors h1) hqd

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a255348_c2.main := by
  exact ⟨OMA_Helpers.a_pos, OMA_Helpers.a_inj, OMA_Helpers.surj⟩
