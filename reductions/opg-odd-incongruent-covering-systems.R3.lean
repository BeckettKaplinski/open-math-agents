import OMAStatements.S_opg_odd_incongruent_covering_systems

/-
Reduction opg-odd-incongruent-covering-systems.R3 of Odd incongruent covering systems
Credit: @granaria

Strategy (Minimal Subsystem + Erdős 1950 Covering Density + Euler-Product Obstruction):
- H1: Finite Euler-product reciprocal upper bound: for any nonempty finite set P of primes
  and any finite set S of P-smooth integers > 1, (∑ m ∈ S, 1/m) + 1 < ∏ p ∈ P, p/(p - 1).
- H2: No minimal (irredundant) odd incongruent covering system satisfies
  2 < ∏ p ∈ P, p/(p - 1), where P is the set of prime factors of its moduli.
- main: Unconditionally extracts a minimal (irredundant) subsystem of minimal cardinality
  via Nat.find, proves Erdős's (1950) covering density bound 1 ≤ ∑ i, 1/(n i) by counting
  covered residues in Finset.range (∏ i, n i), proves P.Nonempty, applies H1 to obtain
  2 < ∏ p ∈ P, p/(p - 1), and invokes H2.
-/

namespace OMA.R_opg_odd_incongruent_covering_systems_R3

private lemma covering_density {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hc : OMA.S_opg_odd_incongruent_covering_systems.Covers a n) :
    1 ≤ ∑ i, (1 : ℚ) / (n i : ℚ) := by
  let L := ∏ i, n i
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  have hd (i) : n i ∣ L := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  let A (i : Fin k) := (Finset.range L).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]
  have hsub : Finset.range L ⊆ Finset.univ.biUnion A := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hcard (i) : (A i).card ≤ L / n i := by
    apply le_trans _ (Finset.card_range (L / n i)).le
    apply Finset.card_le_card_of_injOn (fun x => x / n i)
    · intro x hx
      apply Finset.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul (hn i), Nat.div_mul_cancel (hd i)]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · intro x hx y hy hq
      have hr : x % n i = y % n i := Int.natCast_modEq_iff.mp
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      change x / n i = y / n i at hq
      exact (Nat.mod_add_div x (n i)).symm.trans (by rw [hr, hq, Nat.mod_add_div])
  have count : L ≤ ∑ i, L / n i :=
    (Finset.card_range L).symm.le.trans ((Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hcard i)))
  apply (mul_le_mul_iff_right₀ (show (0 : ℚ) < L by exact_mod_cast hL)).mp
  rw [mul_one, Finset.mul_sum]
  have hcast : (L : ℚ) ≤ ∑ i, ((L / n i : ℕ) : ℚ) := by exact_mod_cast count
  refine hcast.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Nat.cast_div_charZero (hd i), mul_one_div]

def H1 : Prop :=
  ∀ (P S : Finset ℕ),
    (∀ p ∈ P, p.Prime) → P.Nonempty →
    (∀ m ∈ S, 1 < m ∧ m.primeFactors ⊆ P) →
    (∑ m ∈ S, (1 : ℚ) / (m : ℚ)) + 1 <
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1))

def H2 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    (∀ i, Odd (n i) ∧ 1 < n i) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    (∀ j : Fin k, ∃ x : ℤ, ∀ i : Fin k, i ≠ j → ¬ x ≡ a i [ZMOD (n i : ℤ)]) ∧
    (2 : ℚ) < ∏ p ∈ Finset.univ.biUnion (fun i => (n i).primeFactors),
      ((p : ℚ) / ((p : ℚ) - 1))

theorem main : H1 → H2 → type_of% @OMA.S_opg_odd_incongruent_covering_systems.main := by
  classical
  intro h1 h2 hex
  let C (k : ℕ) := ∃ (a : Fin k → ℤ) (n : Fin k → ℕ),
    (∀ i, Odd (n i) ∧ 1 < n i) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n
  change ∃ k, C k at hex
  obtain ⟨k, ⟨a, n, hodd, hinj, hcov⟩, hmin⟩ : ∃ k, C k ∧ ∀ m < k, ¬ C m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min hex⟩
  refine h2 ⟨k, a, n, hodd, hinj, hcov, ?_, ?_⟩
  · intro j
    cases k with
    | zero => exact Fin.elim0 j
    | succ m =>
      by_contra! h
      refine hmin m (Nat.lt_succ_self m) ⟨a ∘ j.succAbove, n ∘ j.succAbove,
        fun i => hodd (j.succAbove i), hinj.comp Fin.succAbove_right_injective, ?_⟩
      intro x
      obtain ⟨i, hij, hi⟩ := h x
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hij
      exact ⟨t, hi⟩
  · let P := Finset.univ.biUnion fun i => (n i).primeFactors
    let S := Finset.univ.image n
    have hp (p) (hp : p ∈ P) : p.Prime := by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact Nat.prime_of_mem_primeFactors hi
    have hsub (i) : (n i).primeFactors ⊆ P :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
    obtain ⟨i₀, _⟩ := hcov 0
    have hne : P.Nonempty := (Nat.nonempty_primeFactors.mpr (hodd i₀).2).mono (hsub i₀)
    have hs (m) (hm : m ∈ S) : 1 < m ∧ m.primeFactors ⊆ P := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨(hodd i).2, hsub i⟩
    apply lt_of_le_of_lt _ (h1 P S hp hne hs)
    rw [show (2 : ℚ) = 1 + 1 by norm_num, Finset.sum_image hinj.injOn]
    exact add_le_add (covering_density a n (fun i => Nat.zero_lt_of_lt (hodd i).2) hcov) le_rfl

end OMA.R_opg_odd_incongruent_covering_systems_R3
