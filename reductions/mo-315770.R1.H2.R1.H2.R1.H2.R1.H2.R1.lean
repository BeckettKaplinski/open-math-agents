import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-315770.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mo-315770.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @lb7932

/-!
# MathOverflow 315770, step R1.H2.R1.H2.R1.H2.R1.H2: a large private prime power of `n / p + 1`

Fix a prime `p ∣ n` and put `m = n / p`. Every divisor of `n` is either a divisor `d` of `m`
(when `p ∤ d`) or `p d'` with `d' ∣ m`.

Key lemma (`sq_le_of_clash`): if `d ∣ m`, `d ≠ m`, and `Q ∣ d + 1`, `Q ∣ m + 1`, then
`Q ^ 2 ≤ m + 1`. Indeed with `m = d e` (`e ≥ 2`), `Q ∣ e (d + 1) - (d e + 1) = e - 1`, so
`Q ≤ min (d + 1) (e - 1)`, and `min (d + 1) (e - 1) ^ 2 ≤ d e + 1`.

Proved here (`witness_of_large`): if some prime power `Q = ℓ ^ a` divides `m + 1`, satisfies
`m + 1 < Q ^ 2`, and divides no `p d' + 1` with `d' ∣ m`, then `d₀ = m` is a witness for `Q`.
Divisors of `m` cannot clash by the key lemma; the rest are excluded by assumption.
The square, squarefree and coverage hypotheses of the step are not needed for this part.

Open: the residual case where no prime `p ∣ n` and prime power `Q` have this property.
`H1` is the residual case with exactly four prime factors, `H2` with at least five.
Numerically, among the 415 instances of the step with `n ≤ 5 · 10 ^ 6`, all but two
(`n = 1743455 = 5 · 7 · 109 · 457` and `n = 3160079 = 13 · 17 · 79 · 181`, both with four primes)
have such `p` and `Q`, and these two still have witnesses. No residual instance with five or
more primes was found up to `5 · 10 ^ 6`.
-/

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Residual case, `n` a product of four distinct primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q * r) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ (n).divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1) →
    (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ n / p + 1 ∧
      n / p + 1 < (ℓ ^ a) ^ 2 ∧ ∀ d ∈ (n / p).divisors, ¬ ℓ ^ a ∣ p * d + 1) →
    (∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- Residual case, `n` not a product of four distinct primes (so at least five). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → Squarefree n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p * r) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q * r) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n + 1 →
      ∃ e ∈ (n).divisors, 1 < e ∧ ℓ ^ (n + 1).factorization ℓ ∣ e - 1) →
    (¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ n / p + 1 ∧
      n / p + 1 < (ℓ ^ a) ^ 2 ∧ ∀ d ∈ (n / p).divisors, ¬ ℓ ^ a ∣ p * d + 1) →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- A clash `Q ∣ d + 1`, `Q ∣ m + 1` between `m` and a proper divisor `d` forces `Q² ≤ m + 1`. -/
lemma sq_le_of_clash {m d Q : ℕ} (hm : 0 < m) (hd : d ∣ m) (hne : d ≠ m)
    (h1 : Q ∣ d + 1) (h2 : Q ∣ m + 1) : Q ^ 2 ≤ m + 1 := by
  obtain ⟨e, rfl⟩ := hd
  have he0 : e ≠ 0 := by rintro rfl; simp at hm
  have he1 : e ≠ 1 := by rintro rfl; exact hne (by ring)
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  have hf : 1 ≤ f := by omega
  have hQf : Q ∣ f := by
    have h3 : Q ∣ (f + 1) * (d + 1) := Dvd.dvd.mul_left h1 _
    have h4 := Nat.dvd_sub h3 h2
    have : (f + 1) * (d + 1) - (d * (f + 1) + 1) = f := by
      rw [show (f + 1) * (d + 1) = d * (f + 1) + 1 + f by ring]; omega
    rwa [this] at h4
  have hQ1 : Q ≤ f := Nat.le_of_dvd (by omega) hQf
  have hQ2 : Q ≤ d + 1 := Nat.le_of_dvd (by omega) h1
  have hsq : Q ^ 2 = Q * Q := by ring
  rcases le_or_gt f (d + 1) with h | h
  · nlinarith [Nat.mul_le_mul hQ2 hQ1, Nat.mul_le_mul_left Q hQ1]
  · nlinarith [Nat.mul_le_mul hQ2 hQ2]

/-- A large prime power of `n / p + 1` that divides no `p d' + 1` (`d' ∣ n / p`) gives a witness. -/
lemma witness_of_large {n p ℓ a : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hℓ : ℓ.Prime)
    (hdvd : ℓ ^ a ∣ n / p + 1) (hbig : n / p + 1 < (ℓ ^ a) ^ 2)
    (hno : ∀ d ∈ (n / p).divisors, ¬ ℓ ^ a ∣ p * d + 1) :
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1 := by
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hn
    · exact h
  have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
  rw [hdiv] at hdvd hbig hno
  refine ⟨m, Nat.mem_divisors.2 ⟨Dvd.intro_left p rfl, hn.ne'⟩, ℓ, a, hℓ, hdvd, ?_⟩
  intro d hd hne hQ
  have hdn : d ∣ p * m := (Nat.mem_divisors.1 hd).1
  by_cases hpd : p ∣ d
  · obtain ⟨d', rfl⟩ := hpd
    have hd' : d' ∣ m := Nat.dvd_of_mul_dvd_mul_left hp.pos hdn
    exact hno d' (Nat.mem_divisors.2 ⟨hd', hm.ne'⟩) hQ
  · have hcop : Nat.Coprime d p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)
    have hdm : d ∣ m := hcop.dvd_of_dvd_mul_left hdn
    have := sq_le_of_clash hm hdm hne hQ hdvd
    omega

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hpp hsq hsf hpr hpqr hcov
  by_cases hg : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ^ a ∣ n / p + 1 ∧
      n / p + 1 < (ℓ ^ a) ^ 2 ∧ ∀ d ∈ (n / p).divisors, ¬ ℓ ^ a ∣ p * d + 1
  · obtain ⟨p, hp, hpn, ℓ, a, hℓ, hdvd, hbig, hno⟩ := hg
    exact witness_of_large (by omega) hp hpn hℓ hdvd hbig hno
  · by_cases h4 : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p < q ∧ q < r ∧
        r < s ∧ n = p * q * r * s
    · exact h1 n hlo hpp hsq hsf hpr hpqr hcov hg h4
    · exact h2 n hlo hpp hsq hsf hpr hpqr hcov hg h4

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1
