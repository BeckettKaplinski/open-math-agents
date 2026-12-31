import OMAReductions.R_oeis_a397128_R1

-- Step oeis-a397128.R1.H1: hypothesis H1 of reduction oeis-a397128.R1
-- Credit: @PythonProgrammer77

/-!
# Existence of the lexicographically least valid sequence for A397128

We follow the idea in the reduction by @perturbedmuffin. Pair adjacent primes
and swap their exponents to obtain one infinite witness. Then take successive
minima over valid extensions. Every defining condition on the limiting sequence
can be checked on a finite prefix of a single valid extension.
-/

namespace PairedPrimeSequence

open OMA.S_oeis_a397128

noncomputable def pr : ℕ → ℕ := Nat.nth Nat.Prime

lemma hp (n : ℕ) : (pr n).Prime :=
  Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime n

lemma inj : Function.Injective pr :=
  Nat.nth_injective (p := Nat.Prime) Nat.infinite_setOfPred_prime

def mate (n : ℕ) := 2 * (n / 2) + (1 - n % 2)

noncomputable def witness (n : ℕ) := pr n ^ 2 * pr (mate n)

lemma mate_ne (n : ℕ) : pr (mate n) ≠ pr n := by
  intro h
  have h' := inj h
  unfold mate at h'
  omega

lemma divides {p : ℕ} (h : p.Prime) (n : ℕ) :
    p ∣ witness n ↔ p = pr n ∨ p = pr (mate n) := by
  unfold witness
  rw [h.dvd_mul, Nat.prime_dvd_prime_iff_eq h (hp (mate n))]
  have he : p ∣ pr n ^ 2 ↔ p = pr n := by
    rw [← Nat.prime_dvd_prime_iff_eq h (hp n)]
    exact ⟨h.dvd_of_dvd_pow, fun hd => dvd_pow hd (by decide)⟩
  rw [he]

lemma squared {p : ℕ} (h : p.Prime) {n : ℕ} (hd : p ^ 2 ∣ witness n) :
    p = pr n := by
  rcases (divides h n).mp ((dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd) with he | he
  · exact he
  · subst p
    unfold witness at hd
    rw [pow_two (pr (mate n))] at hd
    have hm := Nat.dvd_of_mul_dvd_mul_right (hp (mate n)).pos hd
    exact (Nat.prime_dvd_prime_iff_eq (hp (mate n)) (hp n)).mp
      ((hp (mate n)).dvd_of_dvd_pow hm)

lemma in_block (i n : ℕ) : pr i ∣ witness n ↔ i / 2 = n / 2 := by
  rw [divides (hp i), inj.eq_iff, inj.eq_iff]
  unfold mate
  omega

lemma valid_witness : Valid witness := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hd : pr i ^ 2 ∣ witness j := by
      rw [← hij]
      exact dvd_mul_right _ _
    exact inj (squared (hp i) hd)
  · intro n
    refine ⟨mul_pos (pow_pos (hp n).pos _) (hp (mate n)).pos, ?_, ?_⟩
    · intro h
      have hu := h (pr n) (by rw [← pow_two]; exact dvd_mul_right _ _)
      exact (hp n).ne_one (Nat.isUnit_iff.mp hu)
    · intro h
      exact mate_ne n (squared (hp (mate n)) (n := n)
        (h _ (hp (mate n)) (dvd_mul_left _ _)))
  · intro p h n hd prev
    obtain ⟨i, rfl⟩ : ∃ i, p = pr i := by
      rcases (divides h n).mp hd with e | e
      · exact ⟨n, e⟩
      · exact ⟨mate n, e⟩
    simp only [in_block] at hd prev ⊢
    omega

abbrev Candidate := {a : ℕ → ℕ // Valid a}

def Agrees (n : ℕ) (a b : Candidate) : Prop := ∀ i < n, a.val i = b.val i

lemma best (n : ℕ) (a : Candidate) :
    ∃ c : Candidate, Agrees n a c ∧ ∀ d : Candidate, Agrees n a d → c.val n ≤ d.val n := by
  classical
  have hex : ∃ k : ℕ, ∃ c : Candidate, Agrees n a c ∧ c.val n = k :=
    ⟨a.val n, a, fun _ _ => rfl, rfl⟩
  obtain ⟨c, hc, he⟩ := Nat.find_spec hex
  refine ⟨c, hc, ?_⟩
  intro d hd
  rw [he]
  exact Nat.find_min' hex ⟨d, hd, rfl⟩

noncomputable def stage : ℕ → Candidate
  | 0 => ⟨witness, valid_witness⟩
  | n + 1 => (best n (stage n)).choose

lemma stage_spec (n : ℕ) :
    Agrees n (stage n) (stage (n+1)) ∧
      ∀ d : Candidate, Agrees n (stage n) d → (stage (n+1)).val n ≤ d.val n := by
  rw [show stage (n+1) = (best n (stage n)).choose by rw [stage]]
  exact (best n (stage n)).choose_spec

noncomputable def first (i : ℕ) : ℕ := (stage (i+1)).val i

lemma stable (i m : ℕ) (him : i < m) : first i = (stage m).val i := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases h : i = m
      · subst i
        rfl
      · exact (ih (by omega)).trans ((stage_spec m).1 i (by omega))

lemma valid_first : Valid first := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    let m := i + j + 1
    rw [stable i m (by unfold m; omega), stable j m (by unfold m; omega)] at hij
    exact (stage m).property.1 hij
  · intro n
    exact (stage (n+1)).property.2.1 n
  · intro p hp' n hd hprev
    rw [stable n (n+3) (by omega)] at hd
    rw [stable (n-1) (n+3) (by omega)] at hprev
    rw [stable (n+1) (n+3) (by omega), stable (n+2) (n+3) (by omega)]
    exact (stage (n+3)).property.2.2 p hp' n hd hprev

lemma least : IsLexLeast first := by
  classical
  refine ⟨valid_first, ?_⟩
  intro b hb
  by_cases he : b = first
  · exact Or.inl he
  right
  have hx : ∃ i, first i ≠ b i := by
    by_contra! h
    exact he (funext h).symm
  let i := Nat.find hx
  have hprev : ∀ j < i, first j = b j :=
    fun _ hj => not_not.mp (Nat.find_min hx hj)
  have hag : Agrees i (stage i) ⟨b, hb⟩ :=
    fun j hj => (stable j i hj).symm.trans (hprev j hj)
  exact ⟨i, hprev, lt_of_le_of_ne ((stage_spec i).2 ⟨b, hb⟩ hag) (Nat.find_spec hx)⟩

end PairedPrimeSequence

theorem OMA.solution : OMA.R_oeis_a397128_R1.H1 :=
  ⟨PairedPrimeSequence.first, PairedPrimeSequence.least⟩
