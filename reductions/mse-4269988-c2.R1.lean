import OMAStatements.S_mse_4269988_c2
import Mathlib

-- Reduction of the corrected Cases 3 and 4 question by Jose Arnaldo B. Dris.
-- Credit: @JJYYY-JJY
-- Source: https://math.stackexchange.com/questions/4269988
-- Related gcd formulation: https://arxiv.org/abs/2202.08116

/-!
Write u = σ(m²), g = gcd(m²,u), and a = u/g. For a perfect number
p^k m² in Euler form, the numerator a recovers the *entire* special
prime power. Also p*u = 2*(p-1)*m² + g. Thus the two open tests below
use just the square m². Neither requires a search over the special prime,
its exponent, or the factors of the difference m² - p^k.

The split is between a prime numerator and a higher prime power. We prove
the converse arithmetic criterion as well, to explain why the gcd tests
are pertinent. No existence or nonexistence of odd perfect numbers is
assumed. The automatic case split for p^k < m was observed in the
MathOverflow cross-post 406701 and in the team's note 3408465.
-/

namespace OMA.R_mse_4269988_c2_R1

open ArithmeticFunction Finset

/-- The deficiency of m² is exactly g. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m →
    let u := (m ^ 2).divisors.sum id
    let g := Nat.gcd (m ^ 2) u
    let a := u / g
    a.Prime → a % 4 = 1 → a.Coprime m → u + g = 2 * m ^ 2 → g < 2 * m

/-- The numerator is a proper prime power. Its base is determined by m. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m →
    let u := (m ^ 2).divisors.sum id
    let g := Nat.gcd (m ^ 2) u
    let a := u / g
    let p := a.minFac
    IsPrimePow a → p ^ 5 ∣ a → p % 4 = 1 → p.Coprime m →
    p * u = 2 * (p - 1) * m ^ 2 + g → p * g < 2 * (p - 1) * m

lemma sigma_geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ k) * (p - 1) + 1 = p * p ^ k := by
  rw [sigma_one_apply_prime_pow hp, ← pow_succ']
  simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (k + 1)

lemma sigma_even {p k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hk : k % 4 = 1) :
    2 ∣ sigma 1 (p ^ k) := by
  have pow_mod (i : ℕ) : p ^ i % 2 = 1 := by
    rw [Nat.pow_mod, show p % 2 = 1 by omega, one_pow]
    decide
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero, sum_nat_mod]
  simp only [pow_mod, sum_const, card_range, smul_eq_mul, mul_one]
  omega

lemma product_eq {p k m : ℕ} (hc : p.Coprime m) :
    (p ^ k * m ^ 2).divisors.sum id = sigma 1 (p ^ k) * (m ^ 2).divisors.sum id := by
  simpa only [sigma_one_apply, id_eq] using
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hc.pow k 2)

lemma reduced {p k m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hk : k % 4 = 1)
    (hc : p.Coprime m)
    (perfect : (p ^ k * m ^ 2).divisors.sum id = 2 * (p ^ k * m ^ 2)) :
    let u := (m ^ 2).divisors.sum id
    let g := Nat.gcd (m ^ 2) u
    u = p ^ k * g ∧ sigma 1 (p ^ k) * g = 2 * m ^ 2 ∧
      p * u = 2 * (p - 1) * m ^ 2 + g := by
  let u := (m ^ 2).divisors.sum id
  have hpw : p.Coprime (sigma 1 (p ^ k)) := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_succ, hp.coprime_iff_not_dvd]
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).mp h)
  obtain ⟨w,hw⟩ := sigma_even hp hp4 hk
  have cop : (p ^ k).Coprime w :=
    (hpw.of_dvd_right (by rw [hw]; exact dvd_mul_left _ _)).pow_left k
  rw [product_eq hc, hw, mul_assoc] at perfect
  have prod : w * u = p ^ k * m ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) perfect
  obtain ⟨d,hd⟩ := cop.dvd_of_dvd_mul_left (show p ^ k ∣ w * u by rw [prod]; exact dvd_mul_right _ _)
  have ppos : 0 < p ^ k := pow_pos hp.pos _
  have md : m ^ 2 = w * d := by
    apply Nat.mul_left_cancel ppos
    rw [← prod, hd]
    ring
  have gd : Nat.gcd (m ^ 2) u = d := by
    rw [md, hd, Nat.gcd_mul_right, cop.symm.gcd_eq_one, one_mul]
  change u = p ^ k * Nat.gcd (m ^ 2) u ∧ _
  unfold u at *
  rw [gd]
  refine ⟨hd, by rw [hw, md, mul_assoc], ?_⟩
  rw [hd, ← mul_assoc, ← sigma_geometric hp k, hw, md]
  ring

/-- Conversely, the two arithmetic identities recover the original divisor sum. -/
lemma reconstruct {p k m d : ℕ} (hp : p.Prime) (hc : p.Coprime m)
    (hu : (m ^ 2).divisors.sum id = p ^ k * d)
    (h : p * (m ^ 2).divisors.sum id = 2 * (p - 1) * m ^ 2 + d) :
    (p ^ k * m ^ 2).divisors.sum id = 2 * (p ^ k * m ^ 2) := by
  rw [hu, ← mul_assoc, ← sigma_geometric hp k, add_mul, one_mul] at h
  have hd : sigma 1 (p ^ k) * d = 2 * m ^ 2 := by
    apply Nat.mul_left_cancel (show 0 < p - 1 by have := hp.one_lt; omega)
    calc
      _ = sigma 1 (p ^ k) * (p - 1) * d := by ring
      _ = 2 * (p - 1) * m ^ 2 := Nat.add_right_cancel h
      _ = _ := by ring
  rw [product_eq hc, hu, mul_left_comm, hd]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mse_4269988_c2.main := by
  intro h₁ h₂ p k m _ _ hp hp4 hk hc ho perfect _ _ _
  by_contra! short
  have hm : Odd m := (Nat.odd_mul.mp (by simpa only [sq] using (Nat.odd_mul.mp ho).2)).1
  have pk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have m1 := pk.trans short
  let u := (m ^ 2).divisors.sum id
  let g := Nat.gcd (m ^ 2) u
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  obtain ⟨hu,hs,he⟩ := reduced hp hp4 hk hc perfect
  have ha : u / g = p ^ k := by
    change u = p ^ k * g at hu
    rw [hu, Nat.mul_div_cancel _ gp]
  change u = p ^ k * g at hu
  change p * u = 2 * (p - 1) * m ^ 2 + g at he
  by_cases h : k = 1
  · subst k
    rw [pow_one] at hu ha short
    have sum : u + g = 2 * m ^ 2 := by
      rw [sigma_one_apply_prime_pow hp, geom_sum_two, add_mul, one_mul] at hs
      rw [hu]
      exact hs
    have bound := h₁ m hm m1
    change (u/g).Prime → u/g % 4 = 1 → (u/g).Coprime m → u + g = 2 * m ^ 2 → g < 2 * m at bound
    rw [ha] at bound
    have small := bound hp hp4 hc sum
    nlinarith [Nat.mul_le_mul_right g (Nat.succ_le_of_lt short), Nat.mul_lt_mul_of_pos_left small (by omega : 0 < m)]
  · have bound := h₂ m hm m1
    dsimp only at bound
    change (m ^ 2).divisors.sum id / Nat.gcd (m ^ 2) ((m ^ 2).divisors.sum id) = p ^ k at ha
    rw [ha, hp.pow_minFac (by omega : k ≠ 0)] at bound
    have pp : IsPrimePow (p ^ k) := (isPrimePow_nat_iff _).mpr ⟨p,k,hp,by omega,rfl⟩
    have small : p * g < 2 * (p - 1) * m :=
      bound pp (pow_dvd_pow _ (by omega)) hp4 hc he
    have lt := Nat.mul_lt_mul_of_pos_right small (by omega : 0 < m)
    have cmp := Nat.mul_le_mul_left (p * g) short.le
    rw [hu] at he
    nlinarith only [lt, cmp, he, gp]

end OMA.R_mse_4269988_c2_R1
