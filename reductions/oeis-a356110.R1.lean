import OMAStatements.S_oeis_a356110

-- Reduction oeis-a356110.R1 of A356110: Numbers k such that k^2 + {1,3,7,13,31} are prime.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a356110_R1

open OMA.S_oeis_a356110 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7c49deb0fa20f02c6520c7a98a7ccc3a61b5187/reductions/BatemanHornConjecture.bateman_horn_conjecture.R1.H3.R1.H2.R1.H1.R1.lean#L76-L115 (via LTS Wiki)
private lemma prime_or_semiprime_of_cube_minFac {m : ℕ} (hm : 2 ≤ m) (hs : m < m.minFac ^ 3) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  have hne : m ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hne
  have hpr : ∀ p ∈ m.primeFactorsList, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  have hmin : ∀ p ∈ m.primeFactorsList, m.minFac ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (hpr p hp).two_le ((Nat.mem_primeFactorsList hne).mp hp).2
  match h : m.primeFactorsList with
  | [] =>
    have := (Nat.primeFactorsList_eq_nil m).mp h
    omega
  | [a] =>
    left
    have ha : a = m := by simpa [h] using hprod
    rw [← ha]
    exact hpr a (by simp [h])
  | [a, b] =>
    right
    refine ⟨a, b, hpr a (by simp [h]), hpr b (by simp [h]), ?_⟩
    simpa [h] using hprod.symm
  | a :: b :: c :: rest =>
    exfalso
    have ha : m.minFac ≤ a := hmin a (by simp [h])
    have hb : m.minFac ≤ b := hmin b (by simp [h])
    have hc : m.minFac ≤ c := hmin c (by simp [h])
    have hrest_pos : 1 ≤ rest.prod := by
      have hne0 : rest.prod ≠ 0 := by
        intro h0
        rw [h, List.prod_cons, List.prod_cons, List.prod_cons, h0, mul_zero, mul_zero, mul_zero] at hprod
        exact hne hprod.symm
      omega
    have hm_ge : m.minFac ^ 3 ≤ m := by
      calc
        m.minFac ^ 3 = m.minFac * (m.minFac * m.minFac) := by ring
        _ ≤ a * (b * c) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
        _ = a * (b * (c * 1)) := by ring
        _ ≤ a * (b * (c * rest.prod)) :=
          Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (Nat.mul_le_mul_left c hrest_pos))
        _ = m := by simpa [h] using hprod
    omega

/-- On the sifted set the negative Liouville function detects primality. -/
lemma detect {m : ℕ} (hm : 2 ≤ m) (hr : m < m.minFac^3)
    (h : ¬ m.Prime) : (-1 : ℤ)^(m.primeFactorsList.length+1) = -1 := by
  obtain hp|⟨p,q,hp,hq,rfl⟩ := prime_or_semiprime_of_cube_minFac hm hr
  · exact False.elim (h hp)
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  norm_num

/-- The empty product cancels the worst possible full correlation, so a
strictly positive sum over proper nonempty subsets forces a hit. -/
lemma parity_bound (A : Finset ℕ) (ha : A.Nonempty) (f : ℕ → ℤ)
    (hf : ∀ i ∈ A, |f i| = 1) (hit : ∃ i ∈ A, f i = -1) :
    (∑ B ∈ (A.powerset.erase ∅).erase A, ∏ i ∈ B, f i) ≤ 0 := by
  have h0 : (∅ : Finset ℕ) ∈ A.powerset := mem_powerset.mpr (empty_subset _)
  have hA : A ∈ A.powerset.erase ∅ :=
    mem_erase.mpr ⟨ha.ne_empty,mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨i,hi,he⟩ := hit
  have hz : (∏ j ∈ A, (1+f j)) = 0 := prod_eq_zero hi (by rw [he]; norm_num)
  have hab : |∏ j ∈ A, f j| = 1 := by
    rw [Finset.abs_prod]
    exact prod_eq_one hf
  rw [sum_erase_eq_sub hA, sum_erase_eq_sub h0, prod_empty, ← Finset.prod_one_add, hz]
  have hb := (abs_le.mp hab.le).1
  linarith

lemma local_condition :
    let A : Finset ℕ := {1,3,7,13,31}
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ ∏ i ∈ A, (k^2+i) := by
  intro A p hp
  have hg : Nat.gcd (∏ i ∈ A, (4^2+i)) (∏ i ∈ A, (10^2+i)) = 1 := by decide
  by_contra! h
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (h 4) (h 10))

/-- Infinitely many dyadic intervals survive the simultaneous cube-root sieve. -/
def H1 : Prop :=
  let A : Finset ℕ := {1,3,7,13,31}
  let R := fun X : ℕ => (Ico X (2*X)).filter
    (fun k => ∀ i ∈ A, k^2+i < (k^2+i).minFac^3)
  (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ ∏ i ∈ A, (k^2+i)) →
    ∀ N : ℕ, ∃ X > N, (R X).Nonempty

/-- Positive single-coordinate biases on nonempty large blocks. -/
def H2 : Prop :=
  let A : Finset ℕ := {1,3,7,13,31}
  let R := fun X : ℕ => (Ico X (2*X)).filter
    (fun k => ∀ i ∈ A, k^2+i < (k^2+i).minFac^3)
  let f := fun k i : ℕ => (-1 : ℤ)^((k^2+i).primeFactorsList.length+1)
  ∃ N : ℕ, ∀ X > N, (R X).Nonempty → ∀ i ∈ A, 0 < ∑ k ∈ R X, f k i

/-- Nonnegative signed correlations of orders two, three and four. -/
def H3 : Prop :=
  let A : Finset ℕ := {1,3,7,13,31}
  let R := fun X : ℕ => (Ico X (2*X)).filter
    (fun k => ∀ i ∈ A, k^2+i < (k^2+i).minFac^3)
  let f := fun k i : ℕ => (-1 : ℤ)^((k^2+i).primeFactorsList.length+1)
  ∃ N : ℕ, ∀ X > N, ∀ B : Finset ℕ, B ⊆ A → 2 ≤ B.card → B.card ≤ 4 →
    0 ≤ ∑ k ∈ R X, ∏ i ∈ B, f k i

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a356110.main := by
  intro h₁ h₂ h₃
  let A : Finset ℕ := {1,3,7,13,31}
  let R := fun X : ℕ => (Ico X (2*X)).filter
    (fun k => ∀ i ∈ A, k^2+i < (k^2+i).minFac^3)
  let f := fun k i : ℕ => (-1 : ℤ)^((k^2+i).primeFactorsList.length+1)
  let C := (A.powerset.erase ∅).erase A
  obtain ⟨N,hN⟩ := h₂
  obtain ⟨M,hM⟩ := h₃
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨X,hX,hR⟩ := h₁ local_condition (N+M+b+2)
  have hp (i : ℕ) (hi : i ∈ A) : 0 < ∑ k ∈ R X, f k i := hN X (by omega) hR i hi
  have hsum : 0 < ∑ B ∈ C, ∑ k ∈ R X, ∏ i ∈ B, f k i := by
    apply Finset.sum_pos'
    · intro B hB
      obtain ⟨hne,hB⟩ := mem_erase.mp hB
      obtain ⟨hn,hB⟩ := mem_erase.mp hB
      have hb : B ⊆ A := mem_powerset.mp hB
      have hu := card_lt_card (show B ⊂ A from ⟨hb,fun ha => hne (Subset.antisymm hb ha)⟩)
      have ha : A.card = 5 := by decide
      have hl := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      by_cases he : B.card = 1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp he
        simpa using (hp i (hb (mem_singleton_self _))).le
      · exact hM X (by omega) B hb (by omega) (by omega)
    · refine ⟨{1},by decide,?_⟩
      simpa using hp 1 (by decide)
  rw [sum_comm] at hsum
  by_contra! h
  refine hsum.not_ge (sum_nonpos fun k hk => ?_)
  obtain ⟨hI,hrough⟩ := mem_filter.mp hk
  have hl : X ≤ k := (mem_Ico.mp hI).1
  apply parity_bound A (by decide) (f k)
  · intro i _
    simp [f,abs_pow]
  · by_contra! hh
    have primes (i : ℕ) (hi : i ∈ A) : (k^2+i).Prime := by
      by_contra hc
      have h2 : 2 ≤ k := by omega
      exact hh i hi (detect (by nlinarith) (hrough i hi) hc)
    have hs : k ∈ S := ⟨primes 1 (by decide),primes 3 (by decide),primes 7 (by decide),
        primes 13 (by decide),primes 31 (by decide)⟩
    exact (not_le_of_gt (show b < k by omega)) (h k hs)

end OMA.R_oeis_a356110_R1
