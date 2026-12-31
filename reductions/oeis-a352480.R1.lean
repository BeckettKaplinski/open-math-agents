import OMAStatements.S_oeis_a352480

-- Reduction oeis-a352480.R1 of A352480: First of four consecutive primes p,q,r,s such that p+q+r+s is divisible by A001414(q+r).
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a352480_R1

open OMA.S_oeis_a352480 Finset

lemma middle_sum {x : ℕ} (hx : x.Prime) (h : 2 < x) : sopfr (4*x) = x+4 := by
  have hne : 2 ≠ x := ne_of_lt h
  have hn : (2:ℕ)^2 ≠ 0 := by decide
  unfold sopfr
  rw [show (4:ℕ) = 2^2 by decide, Nat.primeFactors_mul hn hx.ne_zero,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, hx.primeFactors,
    Nat.factorization_mul hn hx.ne_zero, Nat.factorization_pow, Nat.prime_two.factorization,
    hx.factorization]
  simp [hne, hne.symm, Finsupp.single_apply]
  omega

/-- The gcd at every other offset is a nontrivial proper divisor throughout the progression. -/
lemma covered (n i : ℕ) (hi : i < 42) (h0 : i ≠ 0) (h2 : i ≠ 2) (h8 : i ≠ 8) :
    ¬ (12939386460*n + 1967044769 + i).Prime := by
  have table : ∀ j : Fin 42, j.val ≠ 0 → j.val ≠ 2 → j.val ≠ 8 →
      1 < Nat.gcd 12939386460 (1967044769+j.val) ∧
      Nat.gcd 12939386460 (1967044769+j.val) < 1967044769 := by decide
  obtain ⟨hl,hu⟩ := table ⟨i,hi⟩ h0 h2 h8
  change 1 < Nat.gcd 12939386460 (1967044769+i) at hl
  change Nat.gcd 12939386460 (1967044769+i) < 1967044769 at hu
  rw [Nat.add_assoc]
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ (dvd_add (dvd_mul_of_dvd_left
    (Nat.gcd_dvd_left 12939386460 (1967044769+i)) n) (Nat.gcd_dvd_right _ _)) with e|e <;> omega

/-- Two coprime products certify local admissibility at every prime. -/
lemma admissible :
    let L := fun n : ℕ =>
    ![6469693230*n + 983522387, 12939386460*n + 1967044769,
      12939386460*n + 1967044771, 12939386460*n + 1967044777, 12939386460*n + 1967044811]
    ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i : Fin 5, L n i := by
  intro L p hp
  have h : Nat.gcd (∏ i : Fin 5, L 0 i) (∏ i : Fin 5, L 1 i) = 1 := by decide
  by_contra! hf
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd (hf 0) (hf 1))

/-- A union bound with no independence assumption. -/
lemma simultaneous (R : Finset ℕ) (L : ℕ → Fin 5 → ℕ)
    (hne : R.Nonempty)
    (h : ∀ i : Fin 5, 6 * (R.filter (fun n => ¬ (L n i).Prime)).card ≤ R.card) :
    ∃ n ∈ R, ∀ i : Fin 5, (L n i).Prime := by
  let B := fun i : Fin 5 => R.filter (fun n => ¬ (L n i).Prime)
  by_contra! hf
  have sub : R ⊆ univ.biUnion B := by
    intro n hn
    obtain ⟨i,hi⟩ := hf n hn
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hn,hi⟩⟩
  have he : 6*R.card ≤ 5*R.card := by
    calc
      _ ≤ 6 * ∑ i : Fin 5, (B i).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ i : Fin 5, 6*(B i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : Fin 5, R.card := sum_le_sum (fun i _ => h i)
      _ = _ := by simp
  have := card_pos.mpr hne
  omega

lemma good_term (n : ℕ) :
    let L := fun n : ℕ =>
    ![6469693230*n + 983522387, 12939386460*n + 1967044769,
      12939386460*n + 1967044771, 12939386460*n + 1967044777, 12939386460*n + 1967044811]
    (∀ i : Fin 5, (L n i).Prime) → 12939386460*n + 1967044769 ∈ a352480Set := by
  intro L h
  let p := 12939386460*n + 1967044769
  let x := 6469693230*n + 983522387
  have hx : x.Prime := h 0
  have hp : p.Prime := h 1
  have hq : (p+2).Prime := by unfold p; rw [Nat.add_assoc]; exact h 2
  have hr : (p+8).Prime := by unfold p; rw [Nat.add_assoc]; exact h 3
  have hs : (p+42).Prime := by unfold p; rw [Nat.add_assoc]; exact h 4
  have ex (m : ℕ) (lo : p < m) (hi : m < p+42) (h2 : m ≠ p+2) (h8 : m ≠ p+8) : ¬ m.Prime := by
    have hc := covered n (m-p) (by omega) (by omega) (by omega) (by omega)
    change ¬ (p+(m-p)).Prime at hc
    rwa [Nat.add_sub_of_le lo.le] at hc
  refine ⟨hp,p+2,p+8,p+42,⟨hq,by omega,?_⟩,⟨hr,by omega,?_⟩,⟨hs,by omega,?_⟩,?_⟩
  · intro m a b; exact ex m a (by omega) (by omega) (by omega)
  · intro m a b; exact ex m (by omega) (by omega) (by omega) (by omega)
  · intro m a b; exact ex m (by omega) b (by omega) (by omega)
  · change sopfr (p+2+(p+8)) ∣ p+(p+2)+(p+8)+(p+42)
    rw [show p+2+(p+8) = 4*x by unfold x p; omega, middle_sum hx (by unfold x; omega)]
    exact ⟨8,by unfold p x; omega⟩

open scoped Classical

/-- Sieve nonemptiness in arbitrarily large dyadic intervals. All five values
have no prime factor at most their own 6/13 power. -/
def H1 : Prop :=
  let L := fun n : ℕ =>
    ![6469693230*n + 983522387, 12939386460*n + 1967044769,
      12939386460*n + 1967044771, 12939386460*n + 1967044777, 12939386460*n + 1967044811]
  let R := fun X : ℕ => (Ico X (2*X)).filter (fun n =>
    ∀ i : Fin 5, ∀ p : ℕ, p.Prime → p ∣ L n i → (L n i)^6 < p^13)
  (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i : Fin 5, L n i) →
    ∀ B : ℕ, ∃ X > B, (R X).Nonempty

/-- Five marginal estimates on rough inputs, allowing up to one sixth composite
values for each individual form. Empty intervals are allowed. -/
def H2 : Prop :=
  let L := fun n : ℕ =>
    ![6469693230*n + 983522387, 12939386460*n + 1967044769,
      12939386460*n + 1967044771, 12939386460*n + 1967044777, 12939386460*n + 1967044811]
  let R := fun X : ℕ => (Ico X (2*X)).filter (fun n =>
    ∀ i : Fin 5, ∀ p : ℕ, p.Prime → p ∣ L n i → (L n i)^6 < p^13)
  ∃ N : ℕ, ∀ X > N, ∀ i : Fin 5,
    6 * ((R X).filter (fun n => ¬ (L n i).Prime)).card ≤ (R X).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352480.main := by
  intro h₁ h₂
  let L := fun n : ℕ =>
    ![6469693230*n + 983522387, 12939386460*n + 1967044769,
      12939386460*n + 1967044771, 12939386460*n + 1967044777, 12939386460*n + 1967044811]
  let R := fun X : ℕ => (Ico X (2*X)).filter (fun n =>
    ∀ i : Fin 5, ∀ p : ℕ, p.Prime → p ∣ L n i → (L n i)^6 < p^13)
  obtain ⟨N,hN⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨X,hX,hr⟩ := h₁ admissible (B+N)
  obtain ⟨n,hn,hp⟩ := simultaneous (R X) L hr (hN X (by omega))
  have hl : X ≤ n := (mem_Ico.mp (mem_filter.mp hn).1).1
  exact ⟨_,good_term n hp,by omega⟩

end OMA.R_oeis_a352480_R1
