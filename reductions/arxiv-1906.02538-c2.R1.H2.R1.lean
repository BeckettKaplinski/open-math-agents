import OMAReductions.R_arxiv_1906_02538_c2_R1

-- Hejda and Kala, arXiv:1906.02538, Conjecture 2. Rank two of R1 by @para1lel.
-- Mathematical argument and Lean: Astra (OpenAI Codex). Computing: @JohnnyHBomb.
--
-- H1 isolates <1,2,p>, containing the candidate p=101, l=98.
-- H2 concerns squarefree <a,b,pd> with ab at least 179 and less than
-- 15p, 10p or 4p according as d is 1, 2 or 3. Every odd prime factor
-- of ab below 179 forces d=1 and lies on a short explicit list.
-- We prove the converse as well. Both finiteness statements are open.
--
-- Put S = {s >= 0 | l + ps is represented by <a,b>}. Each t >= 0
-- must be s + d*z^2. First, the t up to 15 force d <= 3.
-- Second, a large ab puts representations of all early binary shifts
-- on one line in the plane of pairs of squares. This fails mod 8.
-- Third, the SAME z must work simultaneously at different primes.
-- The dyadic tests and the ramified and inert tests on s are combined
-- before forming the union of the translates by d*z^2. This rules out
-- all ab below 179 except 2, with d=1 and p congruent to 5 or 7 mod 8.
--
-- The finite parts are small tables checked by the Lean kernel.
-- No numerical census of primes is needed in this reduction.

namespace OMA.R_arxiv_1906_02538_c2_R1_H2_R1

open OMA.S_arxiv_1906_02538_c2

/-- The single small-product family, including the case at 101. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ 11 ≤ p ∧ (p%8 = 5 ∨ p%8 = 7) ∧
    ∃ l : ℕ, 0 < l ∧ l < p ∧ IsUniversal p l 1 2 p}.Finite

/-- The large-product family. Only three multipliers are needed.
Every odd prime divisor below 179 forces d = 1 and obeys the indicated tests. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 11 ≤ p ∧
    ∃ l a b d : ℕ, 0 < l ∧ l < p ∧ 0 < a ∧ a ≤ l ∧ a ≤ b ∧ b < 3*p ∧
      0 < d ∧ d ≤ 3 ∧ Squarefree (a*b*(p*d)) ∧ jacobiSym (-((a : ℤ)*b)) p = -1 ∧
      179 ≤ a*b ∧ a*b < (if d = 1 then 15 else if d = 2 then 10 else 4)*p ∧
      (∀ q : ℕ, q.Prime → 2 < q → q < 179 → q ∣ a*b →
        d = 1 ∧
        (a*b%4 = 2 ∧ q ∈ ([83,137] : List ℕ) ∨
         a*b%4 = 3 ∧ q ∈ ([3,31,79,101,107,109,127,137,149] : List ℕ)) ∧
        (q ∈ ([31,79,83,127] : List ℕ) → a*b%3 ≠ 1) ∧
        (q = 107 → a*b%5 ≠ 2)) ∧
      IsUniversal p l a b (p*d)}.Finite

-- 1. Local universality, odd prime obstructions and quadratic reciprocity.

theorem local_integer {p l a b c m : ℕ} (hu : IsUniversal p l a b c)
    (hm : 0 < m) (co : p.Coprime m) (n : ℤ) :
    ∃ x y z k : ℤ, (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2 =
      n + (m : ℤ) * k := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime p co
  let t : ZMod m := ↑u⁻¹ * ((n : ZMod m) - l)
  have he : (p : ZMod m) * (t.val : ZMod m) + l = n := by
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p co]
    change (u : ZMod m) * (↑u⁻¹ * ((n : ZMod m) - l)) + l = n
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hd : (m : ℤ) ∣ (p : ℤ) * t.val + l - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr he
  obtain ⟨k, hk⟩ := hd
  obtain ⟨x,y,z,h⟩ := hu t.val
  exact ⟨x,y,z,k,by linarith⟩

theorem no_scaled_square {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (a : ZMod q)
    (h : ∀ n : ZMod q, ∃ x : ZMod q, a * x ^ 2 = n) : False := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact (2 < q) := ⟨hq2⟩
  have hi : Function.Injective (fun x : ZMod q ↦ a * x ^ 2) :=
    Finite.injective_iff_surjective.mpr h
  exact ZMod.neg_one_ne_one (hi (by simp))

theorem not_two_factors {p l a b c q : ℕ} (hu : IsUniversal p l a b c)
    (hq : q.Prime) (hq2 : 2 < q) (co : p.Coprime q) (ha : q ∣ a) (hb : q ∣ b) :
    False := by
  let : NeZero q := ⟨hq.ne_zero⟩
  apply no_scaled_square hq hq2 (c : ZMod q)
  intro n
  obtain ⟨x,y,z,k,h⟩ := local_integer hu hq.pos co (n.val : ℤ)
  have he := congrArg (Int.castRingHom (ZMod q)) h
  simp [(ZMod.natCast_eq_zero_iff a q).mpr ha,
    (ZMod.natCast_eq_zero_iff b q).mpr hb] at he
  exact ⟨(z : ZMod q),he⟩

theorem anisotropic_pair {F : Type} [Field F] {b c y z : F}
    (hb : b ≠ 0) (h : ¬ IsSquare (-(b * c))) (he : b * y ^ 2 + c * z ^ 2 = 0) :
    y = 0 ∧ z = 0 := by
  by_cases hz : z = 0
  · rw [hz] at he
    simp [hb] at he
    exact ⟨he,hz⟩
  exfalso
  apply h
  refine ⟨b * y / z, ?_⟩
  rw [← sq]
  field_simp
  linear_combination -he

theorem local_jacobi {p l a b c q : ℕ} (hu : IsUniversal p l a b c)
    (hq : q.Prime) (hq2 : 2 < q) (co : p.Coprime q) (ha : q ∣ a) :
    jacobiSym (-((b : ℤ) * c)) q = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hb : (b : ZMod q) ≠ 0 := fun h =>
    not_two_factors hu hq hq2 co ha ((ZMod.natCast_eq_zero_iff b q).mp h)
  have hc : (c : ZMod q) ≠ 0 := by
    intro h
    have hv : IsUniversal p l a c b := by
      intro t
      obtain ⟨x,y,z,e⟩ := hu t
      exact ⟨x,z,y,by linarith⟩
    exact not_two_factors hv hq hq2 co ha ((ZMod.natCast_eq_zero_iff c q).mp h)
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff q (by simp [hb,hc])]
  push_cast
  by_contra bad
  obtain ⟨d,rfl⟩ := ha
  apply no_scaled_square hq hq2 (d : ZMod q)
  intro n
  obtain ⟨x,y,z,k,h⟩ := local_integer hu (pow_pos hq.pos 2) (co.pow_right 2)
    ((q : ℤ) * n.val)
  have he := congrArg (Int.castRingHom (ZMod q)) h
  simp at he
  obtain ⟨hy,hz⟩ := anisotropic_pair hb bad he
  obtain ⟨u,hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy
  obtain ⟨v,hv'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hz
  rw [hu',hv'] at h
  push_cast at h
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hh : (d : ℤ) * x ^ 2 = n.val + (q : ℤ) * (k - b * u ^ 2 - c * v ^ 2) := by
    apply mul_left_cancel₀ hq0
    linear_combination h
  have hcast := congrArg (Int.castRingHom (ZMod q)) hh
  simp at hcast
  exact ⟨x,hcast⟩

theorem odd_symbol {n : ℕ} {z : ℤ} (hn : Odd n)
    (h : ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → jacobiSym z q = 1) :
    jacobiSym z n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime h1
    have hd : q ∣ n := Nat.minFac_dvd n
    have ho := Nat.odd_iff.mp (Odd.of_dvd_nat hn hd)
    have h2 := hq.two_le
    have hq1 := h q hq (by omega) hd
    obtain ⟨r,hr⟩ := hd
    have hdr : r ∣ n := ⟨q,by rw [mul_comm,← hr]⟩
    have hor := Odd.of_dvd_nat hn hdr
    have hrp : 0 < r := by have := Nat.odd_iff.mp hor; omega
    have hlt : r < n := by nlinarith
    have hh := ih r hlt hor (fun t ht ht2 htr => h t ht ht2 (htr.trans hdr))
    rw [hr,jacobiSym.mul_right' z hq.ne_zero hrp.ne',hq1,hh,mul_one]

theorem sign_neg {a : ℕ} (ha : Odd a) :
    jacobiSym (-1) a = (if a % 4 = 1 then (1 : ℤ) else -1) := by
  rw [jacobiSym.at_neg_one ha, ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp ha]
  simp

theorem sign_scale {a k : ℕ} (ha : Odd a) (hk : k = 1 ∨ k = 2) :
    jacobiSym (k : ℤ) a = (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) := by
  rcases hk with rfl | rfl
  · simp
  · rw [Nat.cast_ofNat, jacobiSym.at_two ha, ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp ha]
    simp

theorem sign_flip {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    jacobiSym (a : ℤ) b = (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (b : ℤ) a := by
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ha) (Nat.odd_iff.mp hb)]
  split <;> simp

theorem sign_product {a b c k : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (hk : k = 1 ∨ k = 2)
    (ja : jacobiSym (-((b : ℤ) * ↑(k * c))) a = 1)
    (jb : jacobiSym (-((a : ℤ) * ↑(k * c))) b = 1)
    (jc : jacobiSym (-((a : ℤ) * b)) c = 1) :
    (if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if c % 4 = 1 then (1 : ℤ) else -1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if k = 2 then (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if a % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) *
      (if b % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) = 1 := by
  have e : jacobiSym (-((b : ℤ) * ↑(k * c))) a *
      jacobiSym (-((a : ℤ) * ↑(k * c))) b * jacobiSym (-((a : ℤ) * b)) c =
      ((if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if c % 4 = 1 then (1 : ℤ) else -1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if k = 2 then (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if a % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) *
      (if b % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1)) *
      (jacobiSym (b : ℤ) a * jacobiSym (c : ℤ) a * jacobiSym (c : ℤ) b) ^ 2 := by
    have hneg (z : ℤ) (n : ℕ) : jacobiSym (-z) n = jacobiSym (-1) n * jacobiSym z n := by
      rw [← jacobiSym.mul_left, neg_one_mul]
    rw [hneg _ a, hneg _ b, hneg _ c]
    simp only [Nat.cast_mul, jacobiSym.mul_left, sign_neg ha, sign_neg hb,
      sign_neg hc, sign_scale ha hk, sign_scale hb hk, sign_flip ha hb, sign_flip ha hc,
      sign_flip hb hc]
    ring
  rw [ja,jb,jc,one_mul,one_mul] at e
  generalize (jacobiSym (b : ℤ) a * jacobiSym (c : ℤ) a * jacobiSym (c : ℤ) b) = w at e
  generalize (if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if c % 4 = 1 then (1 : ℤ) else -1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if k = 2 then (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if a % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) *
      (if b % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) = m at *
  have hpos : 0 < m := by
    by_contra! hm
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg w)]
  have hw : 1 ≤ w ^ 2 := by
    have hw0 : w ≠ 0 := by intro hw; simp [hw] at e
    rcases lt_or_gt_of_ne hw0 with h | h <;> nlinarith
  nlinarith

-- The dyadic sign test for the product of the odd local conditions.

set_option maxHeartbeats 1600000 in
theorem normalize_sign_table :
    ∀ i j h : Fin 4, ∀ e : Fin 2,
    let a : ℕ := 2 * i.val + 1
    let b : ℕ := 2 * j.val + 1
    let c : ℕ := 2 * h.val + 1
    let k : ℕ := e.val + 1
    (if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if c % 4 = 1 then (1 : ℤ) else -1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if k = 2 then (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if a % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) *
      (if b % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) =
    (if (a * b) % 4 = 1 then (1 : ℤ) else -1) *
      (if (a * c) % 4 = 1 then (1 : ℤ) else -1) *
      (if (a * b) % 4 = 3 ∧ (a * c) % 4 = 3 then (-1 : ℤ) else 1) *
      (if k = 2 then (if (a * b) % 8 = 1 ∨ (a * b) % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem obstruction_table :
    ∀ i j : Fin 8, ∀ e : Fin 2,
    let a : ℕ := 2 * i.val + 1
    let b : ℕ := 2 * j.val + 1
    let k : ℕ := e.val + 1
    (if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) = 1 →
    ∀ x y z : Fin 4,
    (x.val ^ 2 + a * y.val ^ 2 + k * b * z.val ^ 2 + k * a * b) % 16 ≠ 0 := by
  decide +kernel

theorem normalize_sign {a b c k : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (hk : k = 1 ∨ k = 2)
    (h : (if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if c % 4 = 1 then (1 : ℤ) else -1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if k = 2 then (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if a % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) *
      (if b % 4 = 3 ∧ c % 4 = 3 then (-1 : ℤ) else 1) = 1) :
    (if (a * b) % 4 = 1 then (1 : ℤ) else -1) *
      (if (a * c) % 4 = 1 then (1 : ℤ) else -1) *
      (if (a * b) % 4 = 3 ∧ (a * c) % 4 = 3 then (-1 : ℤ) else 1) *
      (if k = 2 then (if (a * b) % 8 = 1 ∨ (a * b) % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) = 1 := by
  have rep (n : ℕ) (hn : Odd n) : ∃ i : Fin 4, 2 * i.val + 1 = n % 8 := by
    have := Nat.odd_iff.mp hn
    exact ⟨⟨n % 8 / 2,by omega⟩,by simp; omega⟩
  obtain ⟨i,hi⟩ := rep a ha
  obtain ⟨j,hj⟩ := rep b hb
  obtain ⟨u,hu⟩ := rep c hc
  let e : Fin 2 := ⟨k-1,by omega⟩
  have he : e.val + 1 = k := by simp [e]; omega
  have r := normalize_sign_table i j u e
  have hab := (Nat.mod_modEq a 8).mul (Nat.mod_modEq b 8)
  have hac := (Nat.mod_modEq a 8).mul (Nat.mod_modEq c 8)
  have h4 : 4 ∣ 8 := by decide
  have hab4 := hab.of_dvd h4
  have hac4 := hac.of_dvd h4
  unfold Nat.ModEq at hab hac hab4 hac4
  simp only [hi,hj,hu,he,Nat.mod_mod_of_dvd _ h4,Nat.mod_mod,hab,hab4,hac4] at r
  exact r.symm.trans h

theorem reduce_square (x : ZMod 16) :
    ∃ u : Fin 4, (↑u.val : ZMod 16) ^ 2 = x ^ 2 := by
  have table : ∀ n : Fin 16, ∃ u : Fin 4, u.val ^ 2 % 16 = n.val ^ 2 % 16 := by decide +kernel
  obtain ⟨u,hu⟩ := table ⟨x.val,x.val_lt⟩
  have r := (ZMod.natCast_eq_natCast_iff (u.val ^ 2) (x.val ^ 2) 16).mpr hu
  push_cast at r
  exact ⟨u,by simpa using r⟩

theorem obstruction_sixteen {a b k : ℕ} (ha : Odd a) (hb : Odd b) (hk : k = 1 ∨ k = 2)
    (h : (if a % 4 = 1 then (1 : ℤ) else -1) *
      (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) *
      (if k = 2 then (if a % 8 = 1 ∨ a % 8 = 7 then (1 : ℤ) else -1) else (1 : ℤ)) = 1)
    (x y z : ZMod 16) (he : x ^ 2 + a * y ^ 2 + k * b * z ^ 2 + k * a * b = 0) :
    False := by
  have rep (n : ℕ) (hn : Odd n) : ∃ i : Fin 8, 2 * i.val + 1 = n % 16 := by
    have := Nat.odd_iff.mp hn
    exact ⟨⟨n % 16 / 2,by omega⟩,by simp; omega⟩
  obtain ⟨i,hi⟩ := rep a ha
  obtain ⟨j,hj⟩ := rep b hb
  let e : Fin 2 := ⟨k-1,by omega⟩
  have he' : e.val + 1 = k := by simp [e]; omega
  obtain ⟨u,hu⟩ := reduce_square x
  obtain ⟨v,hv⟩ := reduce_square y
  obtain ⟨w,hw⟩ := reduce_square z
  have r := obstruction_table i j e
  simp only [hi,hj,he',Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16),
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] at r
  apply r h u v w
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_mod, ZMod.natCast_mod, hu,hv,hw]
  exact he

theorem cannot_have_all_signs {p l a b c k : ℕ} (hu : IsUniversal p l a b (k*c))
    (hp : Odd p) (ha : Odd a) (hb : Odd b) (hc : Odd c) (hk : k = 1 ∨ k = 2)
    (ja : jacobiSym (-((b : ℤ) * ↑(k*c))) a = 1)
    (jb : jacobiSym (-((a : ℤ) * ↑(k*c))) b = 1)
    (jc : jacobiSym (-((a : ℤ) * b)) c = 1) : False := by
  have sign := normalize_sign ha hb hc hk (sign_product ha hb hc hk ja jb jc)
  have co : p.Coprime 16 := hp.coprime_two_right.pow_right 4
  obtain ⟨x,y,z,t,he⟩ := local_integer hu (by decide) co (-((k : ℤ)*a*b*c))
  have hh := congrArg (Int.castRingHom (ZMod 16)) he
  simp only [map_add,map_mul,map_pow,map_neg,Int.coe_castRingHom, Int.cast_natCast,
    Nat.cast_mul, ZMod.natCast_self,zero_mul,add_zero] at hh
  apply obstruction_sixteen (ha.mul hb) (ha.mul hc) hk sign
    ((a : ZMod 16) * x) y z
  push_cast
  linear_combination (a : ZMod 16) * hh

-- 2. Permutations, squarefree normalization and the determinant condition.

theorem swap_first {p l a b c : ℕ} (hu : IsUniversal p l a b c) :
    IsUniversal p l b a c := by
  intro t
  obtain ⟨x,y,z,h⟩ := hu t
  exact ⟨y,x,z,by linarith⟩

theorem swap_last {p l a b c : ℕ} (hu : IsUniversal p l a b c) :
    IsUniversal p l a c b := by
  intro t
  obtain ⟨x,y,z,h⟩ := hu t
  exact ⟨x,z,y,by linarith⟩

theorem rotate {p l a b c : ℕ} (hu : IsUniversal p l a b c) :
    IsUniversal p l b c a := swap_last (swap_first hu)

theorem nat_rep {p l a b c : ℕ} (hu : IsUniversal p l a b c) (t : ℕ) :
    ∃ x y z : ℕ, a*x^2 + b*y^2 + c*z^2 = p*t + l := by
  obtain ⟨x,y,z,h⟩ := hu t
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast
  simpa only [sq_abs] using h

theorem sf_decompose (n : ℕ) (hn : 0 < n) : ∃ a x : ℕ, Squarefree a ∧ n = a*x^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨n,1,h,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨q,hq,m,hm⟩ := h
    have hq2 := hq.two_le
    have hm0 : m ≠ 0 := by intro he; simp [he] at hm; omega
    have hm1 : m < n := by nlinarith [Nat.mul_le_mul_right m (show 4 ≤ q*q by nlinarith)]
    obtain ⟨a,x,ha,hx⟩ := ih m hm1 (Nat.pos_of_ne_zero hm0)
    exact ⟨a,q*x,ha,by rw [hm,hx]; ring⟩

theorem sf_reduce {p l a b c : ℕ} (hu : IsUniversal p l a b c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ u v w : ℕ, Squarefree u ∧ Squarefree v ∧ Squarefree w ∧ IsUniversal p l u v w := by
  obtain ⟨u,i,hsu,rfl⟩ := sf_decompose a ha
  obtain ⟨v,j,hsv,rfl⟩ := sf_decompose b hb
  obtain ⟨w,k,hsw,rfl⟩ := sf_decompose c hc
  refine ⟨u,v,w,hsu,hsv,hsw,?_⟩
  intro t
  obtain ⟨x,y,z,h⟩ := hu t
  refine ⟨i*x,j*y,k*z,?_⟩
  push_cast at h
  linear_combination h

theorem even_sf {a : ℕ} (ha : Squarefree a) (he : ¬ Odd a) :
    ∃ d : ℕ, a = 2*d ∧ Odd d := by
  obtain ⟨d,rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
  exact ⟨d,rfl,Nat.coprime_two_right.mp (Nat.squarefree_mul_iff.mp ha).1.symm⟩

set_option maxHeartbeats 800000 in
theorem not_two_even {p l a b c : ℕ} (hu : IsUniversal p l a b c) (hp : Odd p)
    (ha : Squarefree a) (hb : Squarefree b) (haa : ¬ Odd a) (hbb : ¬ Odd b) : False := by
  have tab : ∀ i j : Fin 2, ∀ k : Fin 8, ∃ t : Fin 8, ∀ x y z : Fin 4,
      ((4*i.val+2)*x.val^2 + (4*j.val+2)*y.val^2 + k.val*z.val^2) % 8 ≠ t.val := by
    decide +kernel
  have rep (n : ℕ) (hn : Squarefree n) (hh : ¬ Odd n) :
      ∃ i : Fin 2, 4*i.val+2 = n % 8 := by
    obtain ⟨d,rfl,hd⟩ := even_sf hn hh
    have := Nat.odd_iff.mp hd
    exact ⟨⟨d % 4 / 2,by omega⟩,by simp; omega⟩
  have sq8 (x : ZMod 8) : ∃ r : Fin 4, (↑r.val : ZMod 8) ^ 2 = x ^ 2 := by
    have table : ∀ n : Fin 8, ∃ u : Fin 4, u.val ^ 2 % 8 = n.val ^ 2 % 8 := by decide +kernel
    obtain ⟨u,hu⟩ := table ⟨x.val,x.val_lt⟩
    have r := (ZMod.natCast_eq_natCast_iff (u.val ^ 2) (x.val ^ 2) 8).mpr hu
    push_cast at r
    exact ⟨u,by simpa using r⟩
  obtain ⟨i,hi⟩ := rep a ha haa
  obtain ⟨j,hj⟩ := rep b hb hbb
  obtain ⟨t,ht⟩ := tab i j ⟨c%8,by omega⟩
  have co : p.Coprime 8 := hp.coprime_two_right.pow_right 3
  obtain ⟨x,y,z,m,he⟩ := local_integer hu (by decide) co t.val
  have hh := congrArg (Int.castRingHom (ZMod 8)) he
  simp [show (8 : ZMod 8) = 0 by decide] at hh
  obtain ⟨u,hu'⟩ := sq8 x
  obtain ⟨v,hv⟩ := sq8 y
  obtain ⟨w,hw⟩ := sq8 z
  apply ht u v w
  rw [hi,hj]
  change (a%8*u.val^2 + b%8*v.val^2 + c%8*w.val^2) % 8 = t.val
  nth_rw 1 [← Nat.mod_eq_of_lt t.isLt]
  apply (ZMod.natCast_eq_natCast_iff _ _ 8).mp
  push_cast
  simp only [ZMod.natCast_mod,hu',hv,hw]
  exact hh

theorem odd_factor_symbol {p l a b c n : ℕ} (hu : IsUniversal p l a b c)
    (hp : p.Prime) (hn : Odd n) (hdiv : n ∣ a)
    (ha : p ∣ a → jacobiSym (-((b : ℤ) * c)) p = 1) :
    jacobiSym (-((b : ℤ) * c)) n = 1 := by
  apply odd_symbol hn
  intro q hq hq2 hd
  by_cases he : p = q
  · subst q
    exact ha (hd.trans hdiv)
  exact local_jacobi hu hq hq2 ((Nat.coprime_primes hp hq).mpr he) (hd.trans hdiv)

theorem force_odd {p l a b c : ℕ} (hu : IsUniversal p l a b c)
    (hp : p.Prime) (ho : Odd p) (h1 : Odd a) (h2 : Odd b) (h3 : Squarefree c)
    (ha : p ∣ a → jacobiSym (-((b : ℤ) * c)) p = 1)
    (hb : p ∣ b → jacobiSym (-((a : ℤ) * c)) p = 1)
    (hc : p ∣ c → jacobiSym (-((a : ℤ) * b)) p = 1) : False := by
  have d : ∃ k r : ℕ, (k = 1 ∨ k = 2) ∧ Odd r ∧ c = k*r := by
    by_cases h : Odd c
    · exact ⟨1,c,Or.inl rfl,h,(one_mul c).symm⟩
    obtain ⟨r,he,hr⟩ := even_sf h3 h
    exact ⟨2,r,Or.inr rfl,hr,he⟩
  obtain ⟨k,r,hk,hr,rfl⟩ := d
  exact cannot_have_all_signs hu ho h1 h2 hr hk
    (odd_factor_symbol hu hp h1 (dvd_refl _) ha)
    (odd_factor_symbol (swap_first hu) hp h2 (dvd_refl _) hb)
    (odd_factor_symbol (rotate (rotate hu)) hp hr (dvd_mul_left _ _) hc)

theorem reciprocity_obstruction {p l a b c : ℕ} (hu : IsUniversal p l a b c)
    (hp : p.Prime) (ho : Odd p)
    (h1 : Squarefree a) (h2 : Squarefree b) (h3 : Squarefree c)
    (ha : p ∣ a → jacobiSym (-((b : ℤ) * c)) p = 1)
    (hb : p ∣ b → jacobiSym (-((a : ℤ) * c)) p = 1)
    (hc : p ∣ c → jacobiSym (-((a : ℤ) * b)) p = 1) : False := by
  by_cases h : Odd a
  · by_cases hh : Odd b
    · exact force_odd hu hp ho h hh h3 ha hb hc
    have h' : Odd c := by
      by_contra hn
      exact not_two_even (rotate hu) ho h2 h3 hh hn
    exact force_odd (swap_last hu) hp ho h h' h2 (by rwa [mul_comm (c : ℤ) (b : ℤ)]) hc hb
  have hh : Odd b := by
    by_contra hn
    exact not_two_even hu ho h1 h2 h hn
  have h' : Odd c := by
    by_contra hn
    exact not_two_even (swap_last hu) ho h1 h3 h hn
  exact force_odd (rotate hu) hp ho hh h' h1 (by rwa [mul_comm (c : ℤ) (a : ℤ)])
    (by rwa [mul_comm (b : ℤ) (a : ℤ)]) ha

theorem forced_prime {p l a b c : ℕ} (hu : IsUniversal p l a b c)
    (hp : p.Prime) (ho : Odd p) (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < c) :
    p ∣ a ∨ p ∣ b ∨ p ∣ c := by
  by_contra! h
  obtain ⟨u,i,hsu,rfl⟩ := sf_decompose a h1
  obtain ⟨v,j,hsv,rfl⟩ := sf_decompose b h2
  obtain ⟨w,k,hsw,rfl⟩ := sf_decompose c h3
  have hv : IsUniversal p l u v w := by
    intro t
    obtain ⟨x,y,z,he⟩ := hu t
    refine ⟨i*x,j*y,k*z,?_⟩
    push_cast at he
    linear_combination he
  exact reciprocity_obstruction hv hp ho hsu hsv hsw
    (fun he => (h.1 (dvd_mul_of_dvd_left he _)).elim)
    (fun he => (h.2.1 (dvd_mul_of_dvd_left he _)).elim)
    (fun he => (h.2.2 (dvd_mul_of_dvd_left he _)).elim)

theorem coprime_pair {p l a b c : ℕ} (hu : IsUniversal p l a b c)
    (hp : p.Prime) (ho : Odd p) (h1 : Squarefree a) (h2 : Squarefree b)
    (ha : ¬ p ∣ a) : Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro q hq hqa hqb
  by_cases h : q = 2
  · subst q
    exact not_two_even hu ho h1 h2
      (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hqa))
      (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hqb))
  have h2' := hq.two_le
  have hn : p ≠ q := fun he => ha (he ▸ hqa)
  exact not_two_factors hu hq (by omega) ((Nat.coprime_primes hp hq).mpr hn) hqa hqb

-- 3. Excluding rank one for primes at least eleven.

theorem small_square_unique {p a x u : ℕ} (hp : p.Prime) (ha : ¬p ∣ a)
    (he : (a : ZMod p) * x ^ 2 = (a : ZMod p) * u ^ 2) (hs : x+u < p) :
    x = u := by
  let : Fact p.Prime := ⟨hp⟩
  have hana : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hana he) with e | e
  · have hh := (ZMod.natCast_eq_natCast_iff x u p).mp e
    unfold Nat.ModEq at hh
    rwa [Nat.mod_eq_of_lt (show x < p by omega), Nat.mod_eq_of_lt (show u < p by omega)] at hh
  have hd : p ∣ x+u := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,e,neg_add_cancel]
  have := Nat.eq_zero_of_dvd_of_lt hd hs
  omega

theorem binary_three {d e : ℕ} (hd : 0 < d) (he : d ≤ e)
    (h : ∀ t : ℕ, t ≤ 3 → ∃ y z : ℕ, d*y^2 + e*z^2 = t) : d = 1 ∧ e = 2 := by
  obtain ⟨x,y,h1⟩ := h 1 (by decide)
  have hd' : d = 1 := by
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at h1
      have he' := Nat.dvd_one.mp (show e ∣ 1 from ⟨y^2,h1.symm⟩)
      omega
    have := Nat.le_mul_of_pos_right d (pow_pos (Nat.pos_of_ne_zero hx) 2)
    omega
  subst d
  obtain ⟨u,v,h2⟩ := h 2 (by decide)
  rw [one_mul] at h2
  have hv : v ≠ 0 := by
    intro hv
    simp [hv] at h2
    rcases le_or_gt u 1 with hu | hu <;> nlinarith
  have := Nat.le_mul_of_pos_right e (pow_pos (Nat.pos_of_ne_zero hv) 2)
  have he' : e ≤ 2 := by omega
  refine ⟨rfl,?_⟩
  by_contra hn
  have he1 : e = 1 := by omega
  subst e
  obtain ⟨i,j,h3⟩ := h 3 (by decide)
  simp only [one_mul] at h3
  have hi : i ≤ 1 := by nlinarith
  have hj : j ≤ 1 := by nlinarith
  nlinarith

theorem binary_five (y z : ℕ) : y^2 + 2*z^2 ≠ 5 := by
  intro h
  have hy : y ≤ 2 := by nlinarith
  have hz : z ≤ 1 := by nlinarith
  interval_cases y <;> interval_cases z <;> norm_num at h

theorem rank_one_lift {a p d e u t : ℕ} (hu : IsUniversal p (a*u^2) a (p*d) (p*e))
    (hp : p.Prime) (h11 : 11 ≤ p) (ha : 0 < a) (hau : 0 < a*u^2) (hl : a*u^2 < p)
    (ht : t ≤ 5) :
    (∃ y z : ℕ, d*y^2 + e*z^2 = t) ∨ (p = 11 ∧ a = 1 ∧ u = 3 ∧ 3 < t) := by
  obtain ⟨x,y,z,h⟩ := nat_rep hu t
  have hpa : ¬p ∣ a := fun hd =>
    (Nat.not_le_of_lt hl) (Nat.le_of_dvd hau (dvd_mul_of_dvd_left hd _))
  have hx : x^2 < p*(t+1) := by
    have := Nat.le_mul_of_pos_left (x^2) ha
    rw [mul_add,mul_one]
    omega
  have hub : u^2 < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) hl
  by_cases hs : x+u < p
  · left
    have he : (a : ZMod p) * x^2 = (a : ZMod p) * u^2 := by
      have hh := congrArg (Nat.castRingHom (ZMod p)) h
      simpa using hh
    have hxu := small_square_unique hp hpa he hs
    subst x
    refine ⟨y,z,Nat.mul_left_cancel hp.pos ?_⟩
    linear_combination h
  right
  have hsq := Nat.mul_self_le_mul_self (le_of_not_gt hs)
  have haux := show 2*(x+u)^2 ≤ 3*x^2+6*u^2 by nlinarith [sq_nonneg ((x : ℤ)-2*u)]
  have ht' : 3 < t := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left p hn]
  have hp' : p ≤ 11 := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left p ht]
  have hep : p = 11 := by omega
  subst p
  have hxx : x ≤ 8 := by nlinarith
  have huu : u ≤ 3 := by nlinarith
  have hu3 : u = 3 := by omega
  subst u
  exact ⟨rfl,by norm_num at hl; omega,rfl,ht'⟩

theorem rank_one_ordered {p l a d e : ℕ} (hu : IsUniversal p l a (p*d) (p*e))
    (hp : p.Prime) (h11 : 11 ≤ p) (hl0 : 0 < l) (hl : l < p) (ha : 0 < a)
    (hd : 0 < d) (he : d ≤ e) : False := by
  obtain ⟨u,y,z,h⟩ := nat_rep hu 0
  have hy : y = 0 := by
    by_contra hn
    have := Nat.le_mul_of_pos_right (p*d) (pow_pos (Nat.pos_of_ne_zero hn) 2)
    have := Nat.le_mul_of_pos_right p hd
    simp only [mul_zero,zero_add] at h
    omega
  have hz : z = 0 := by
    by_contra hn
    have := Nat.le_mul_of_pos_right (p*e) (pow_pos (Nat.pos_of_ne_zero hn) 2)
    have := Nat.le_mul_of_pos_right p (hd.trans_le he)
    simp only [mul_zero,zero_add] at h
    omega
  simp [hy,hz] at h
  subst l
  obtain ⟨rfl,rfl⟩ := binary_three hd he fun t ht =>
    (rank_one_lift hu hp h11 ha hl0 hl (show t ≤ 5 by omega)).resolve_right (by omega)
  rcases rank_one_lift hu hp h11 ha hl0 hl (show 5 ≤ 5 by decide) with ⟨v,w,hw⟩ | ⟨rfl,rfl,rfl,_⟩
  · exact binary_five v w (by simpa using hw)
  obtain ⟨x,v,w,h10⟩ := nat_rep hu 10
  norm_num at h10
  have tab : ∀ i : Fin 11, ∀ j : Fin 4, ∀ k : Fin 3,
      i.val^2 + 11*j.val^2 + 22*k.val^2 ≠ 119 := by decide +kernel
  apply tab ⟨x,by nlinarith⟩ ⟨v,by nlinarith⟩ ⟨w,by nlinarith⟩
  exact h10

theorem no_rank_one {p l a b c : ℕ} (hu : IsUniversal p l a b c)
    (hp : p.Prime) (h11 : 11 ≤ p) (hl0 : 0 < l) (hl : l < p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : p ∣ b) (he : p ∣ c) : False := by
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨e,rfl⟩ := he
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hb)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at hc)
  rcases le_total d e with h | h
  · exact rank_one_ordered hu hp h11 hl0 hl ha hd0 h
  · exact rank_one_ordered (swap_last hu) hp h11 hl0 hl ha he0 h

-- 4. Use binary shifts s with t = s + d*z^2. First bound d.

set_option maxHeartbeats 1200000 in
theorem six_table : ∀ a b c : ZMod 8, ∃ t : Fin 6,
    ∀ x y : ZMod 8, a*x^2 + b*y^2 ≠ c + t.val := by
  decide +kernel

theorem three_table : ∀ a c : ZMod 8, ∃ t : Fin 3,
    ∀ x : ZMod 8, a*x^2 ≠ c + t.val := by
  decide +kernel

theorem diff_table : ∀ x y : ZMod 8, (x^2 - y^2)^2 = 1 ∨ 2*(x^2 - y^2) = 0 := by
  decide +kernel

theorem odd_unit_eight {p : ℕ} (ho : Odd p) : (p : ZMod 8)^2 = 1 := by
  have tab : ∀ x : Fin 8, x.val % 2 = 1 → (x.val : ZMod 8)^2 = 1 := by decide +kernel
  have hh := tab ⟨p % 8,by omega⟩ (by have := Nat.odd_iff.mp ho; simp; omega)
  simpa [ZMod.natCast_mod] using hh

theorem no_six {a b c w : ZMod 8} (hw : w^2 = 1)
    (h : ∀ t : ℕ, t ≤ 5 → ∃ x y : ZMod 8, a*x^2 + b*y^2 = c + w*t) : False := by
  obtain ⟨t,ht⟩ := six_table (w*a) (w*b) (w*c)
  obtain ⟨x,y,he⟩ := h t.val (by omega)
  apply ht x y
  linear_combination w*he + (t.val : ZMod 8)*hw

theorem no_three {a c w : ZMod 8} (hw : w^2 = 1)
    (h : ∀ t : ℕ, t ≤ 2 → ∃ x : ZMod 8, a*x^2 = c + w*t) : False := by
  obtain ⟨t,ht⟩ := three_table (w*a) (w*c)
  obtain ⟨x,he⟩ := h t.val (by omega)
  apply ht x
  linear_combination w*he + (t.val : ZMod 8)*hw

theorem shifted_rep {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (_hp : 0 < p) (hl : l < p) (t : ℕ) :
    ∃ s x y z : ℕ, t = s + d*z^2 ∧ a*x^2 + b*y^2 = p*s+l := by
  obtain ⟨x,y,z,h⟩ := nat_rep hu t
  have hd : d*z^2 ≤ t := by
    by_contra! hn
    have := Nat.mul_le_mul_left p hn
    rw [mul_assoc p d] at h
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨s,he⟩ := Nat.exists_eq_add_of_le hd
  exact ⟨s,x,y,z,by omega,by rw [he] at h; nlinarith⟩

theorem first_binary {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : 0 < p) (hl : l < p) {t : ℕ} (h : t < d) :
    ∃ x y : ℕ, a*x^2 + b*y^2 = p*t+l := by
  obtain ⟨s,x,y,z,ht,hs⟩ := shifted_rep hu hp hl t
  have hz : z = 0 := by
    by_contra hn
    have := Nat.le_mul_of_pos_right d (pow_pos (Nat.pos_of_ne_zero hn) 2)
    omega
  simp [hz] at ht
  exact ⟨x,y,by rw [ht]; exact hs⟩

theorem next_binary {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : 0 < p) (hl : l < p) (hd : 0 < d) :
    ∃ r x y : ℕ, 1 ≤ r ∧ r ≤ 2 ∧ (2 ≤ d → r = 1) ∧ a*x^2 + b*y^2 = p*r+l := by
  by_cases h : 2 ≤ d
  · obtain ⟨x,y,he⟩ := first_binary hu hp hl (show 1 < d from h)
    exact ⟨1,x,y,le_rfl,by decide,fun _ => rfl,he⟩
  have he : d = 1 := by omega
  subst d
  obtain ⟨s,x,y,z,ht,hs⟩ := shifted_rep hu hp hl 2
  have hz : z ≤ 1 := by nlinarith
  exact ⟨s,x,y,by nlinarith,by omega,by omega,hs⟩

theorem d_le_five {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (ho : Odd p) (hl : l < p) : d ≤ 5 := by
  by_contra! hn
  apply no_six (a := a) (b := b) (c := l) (odd_unit_eight ho)
  intro t ht
  obtain ⟨x,y,he⟩ := first_binary hu (by omega) hl (ht.trans_lt hn)
  refine ⟨x,y,?_⟩
  have hh := congrArg (Nat.castRingHom (ZMod 8)) he
  simpa [add_comm] using hh

set_option maxHeartbeats 1800000 in
theorem last_multipliers_table :
    ∀ i : Fin 8, ∀ j : Fin 4, ∀ l : Fin 16, ∀ k : Fin 2,
      let a : ℕ := 2*i.val + 1
      let b : ℕ := 4*j.val + 2
      let d : ℕ := 4 + k.val
      ∃ t : Fin 16, ∀ x y z : Fin 4, d*z.val^2 ≤ t.val →
        (a*x.val^2 + b*y.val^2 + d*z.val^2) % 16 ≠ (l.val + t.val) % 16 := by
  decide +kernel

theorem normalized_sixteen {p l a b d : ℕ}
    (hu : IsUniversal p l a b (p*d)) (hp : Odd p) (hl : l < p) :
    ∃ A B L : Fin 16, ∀ t : ℕ, ∃ x y : Fin 4, ∃ n : ℕ, d*n^2 ≤ t ∧
      (A.val*x.val^2 + B.val*y.val^2 + d*n^2) % 16 = (L.val + t) % 16 := by
  let u := ZMod.unitOfCoprime p (show p.Coprime 16 from hp.coprime_two_right.pow_right 4)
  let f (n : ℕ) := (↑u⁻¹ : ZMod 16) * n
  let g (n : ℕ) : Fin 16 := ⟨(f n).val,(f n).val_lt⟩
  have gg (n : ℕ) : (↑(g n).val : ZMod 16) = f n := ZMod.natCast_zmod_val (f n)
  have hfp : f p = 1 := by
    change (↑u⁻¹ : ZMod 16) * (u : ZMod 16) = 1
    rw [Units.inv_mul]
  refine ⟨g a,g b,g l,?_⟩
  intro t
  obtain ⟨s,i,j,n,he,hs⟩ := shifted_rep hu (by omega) hl t
  obtain ⟨x,hx⟩ := reduce_square i
  obtain ⟨y,hy⟩ := reduce_square j
  refine ⟨x,y,n,by omega,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ 16).mp
  push_cast
  rw [hx,hy,gg,gg,gg,he]
  push_cast
  have h := congrArg (Nat.castRingHom (ZMod 16)) hs
  simp at h
  unfold f at hfp ⊢
  linear_combination (↑u⁻¹ : ZMod 16)*h + (s : ZMod 16)*hfp

theorem small_parity {a b l : Fin 16}
    (h : ∀ t : Fin 4, ∃ x y : Fin 4,
      (a.val*x.val^2 + b.val*y.val^2) % 4 = (l.val+t.val) % 4) :
    (a.val % 2 = 1 ∧ b.val % 4 = 2) ∨ (b.val % 2 = 1 ∧ a.val % 4 = 2) := by
  have tab : ∀ u v w : Fin 4,
      (∀ t : Fin 4, ∃ x y : Fin 4, (u.val*x.val^2+v.val*y.val^2) % 4 = (w.val+t.val) % 4) →
      (u.val % 2 = 1 ∧ v.val = 2) ∨ (v.val % 2 = 1 ∧ u.val = 2) := by decide +kernel
  have r := tab ⟨a.val%4,by omega⟩ ⟨b.val%4,by omega⟩ ⟨l.val%4,by omega⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at r
  apply r
  intro t
  obtain ⟨x,y,he⟩ := h t
  refine ⟨x,y,?_⟩
  have h1 := ((Nat.mod_modEq a.val 4).mul (Nat.ModEq.refl (x.val^2))).add
    ((Nat.mod_modEq b.val 4).mul (Nat.ModEq.refl (y.val^2)))
  have h2 := (Nat.mod_modEq l.val 4).add_right t.val
  unfold Nat.ModEq at h1 h2
  exact (h1.trans he).trans h2.symm

theorem last_multipliers_aux {a b l : Fin 16} {d : ℕ} (hd : d = 4 ∨ d = 5)
    (ha : a.val % 2 = 1) (hb : b.val % 4 = 2)
    (h : ∀ t : ℕ, ∃ x y : Fin 4, ∃ n : ℕ, d*n^2 ≤ t ∧
      (a.val*x.val^2 + b.val*y.val^2 + d*n^2) % 16 = (l.val + t) % 16) : False := by
  have r := last_multipliers_table ⟨a.val/2,by omega⟩ ⟨b.val/4,by omega⟩ l ⟨d-4,by omega⟩
  simp only [show 2*(a.val/2)+1 = a.val by omega, show 4*(b.val/4)+2 = b.val by omega,
    show 4+(d-4)=d by omega] at r
  obtain ⟨t,ht⟩ := r
  obtain ⟨x,y,n,hn,he⟩ := h t.val
  have h4 : 4*n^2 ≤ t.val := (Nat.mul_le_mul_right _ (show 4 ≤ d by omega)).trans hn
  have ht16 := t.isLt
  have hn4 : n < 4 := by nlinarith
  exact ht x y ⟨n,hn4⟩ hn he

theorem d_le_three {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (ho : Odd p) (hl : l < p) : d ≤ 3 := by
  have h5 := d_le_five hu ho hl
  by_contra! hn
  obtain ⟨A,B,L,h⟩ := normalized_sixteen hu ho hl
  have h4 (t : Fin 4) : ∃ x y : Fin 4,
      (A.val*x.val^2 + B.val*y.val^2) % 4 = (L.val+t.val) % 4 := by
    obtain ⟨x,y,n,hn',he⟩ := h t.val
    have hn0 : n = 0 := by
      by_contra hg
      have := Nat.le_mul_of_pos_right d (pow_pos (Nat.pos_of_ne_zero hg) 2)
      omega
    subst n
    simp at he
    exact ⟨x,y,(Nat.ModEq.of_dvd (show 4 ∣ 16 by decide) he)⟩
  rcases small_parity h4 with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact last_multipliers_aux (by omega) ha hb h
  apply last_multipliers_aux (l := L) (d := d) (by omega) hb ha
  intro t
  obtain ⟨x,y,n,hd,he⟩ := h t
  exact ⟨y,x,n,hd,by rw [add_comm (B.val * y.val^2)]; exact he⟩

-- 5. Two decompositions below ab force collinearity. The line cannot cover.

theorem small_segment_unique {a b m x y u v : ℕ} (co : Nat.Coprime a b) (_ha : 0 < a)
    (hm : m < a*b) (h1 : a*x+b*y = m) (h2 : a*u+b*v = m) : x = u := by
  have he : a*x ≡ a*u [MOD b] := by
    have hh : (a*x+b*y) % b = (a*u+b*v) % b := by rw [h1,h2]
    unfold Nat.ModEq
    simpa only [Nat.add_mul_mod_self_left] using hh
  apply (Nat.ModEq.cancel_left_of_coprime co.symm he).eq_of_lt_of_lt
  · exact Nat.lt_of_mul_lt_mul_left (show a*x < a*b by omega)
  · exact Nat.lt_of_mul_lt_mul_left (show a*u < a*b by omega)

theorem collinear_ordered {p l a b r s x y u v i j : ℕ}
    (co : Nat.Coprime a b) (ha : 0 < a) (hrs : r ≤ s)
    (bound : s * (p*r + l) < a*b)
    (h0 : a*x^2 + b*y^2 = l) (hr : a*u^2 + b*v^2 = p*r+l)
    (hs : a*i^2 + b*j^2 = p*s+l) :
    r*i^2 + s*x^2 = s*u^2 + r*x^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hrs
  have e1 : a*(r*i^2+n*x^2) + b*(r*j^2+n*y^2) = (r+n)*(p*r+l) := by
    linear_combination r*hs + n*h0
  have e2 : a*((r+n)*u^2) + b*((r+n)*v^2) = (r+n)*(p*r+l) := by
    linear_combination (r+n)*hr
  have h := small_segment_unique co ha bound e1 e2
  linear_combination h

theorem collinear {p l a b r s x y u v i j : ℕ}
    (co : Nat.Coprime a b) (ha : 0 < a)
    (b1 : s * (p*r + l) < a*b) (b2 : r * (p*s + l) < a*b)
    (h0 : a*x^2 + b*y^2 = l) (hr : a*u^2 + b*v^2 = p*r+l)
    (hs : a*i^2 + b*j^2 = p*s+l) :
    r*i^2 + s*x^2 = s*u^2 + r*x^2 := by
  rcases le_total r s with h | h
  · exact collinear_ordered co ha h b1 h0 hr hs
  · exact (collinear_ordered co ha h b2 h0 hs hr).symm

theorem unit_difference {p l a b r x y u v : ℕ} (hp : Odd p)
    (hr0 : 1 ≤ r) (hr1 : r ≤ 2)
    (h0 : a*x^2 + b*y^2 = l) (hr : a*u^2 + b*v^2 = p*r+l) :
    ((u : ZMod 8)^2 - x^2)^2 = 1 ∨ ((v : ZMod 8)^2 - y^2)^2 = 1 := by
  rcases diff_table u x with h | h
  · exact Or.inl h
  rcases diff_table v y with h' | h'
  · exact Or.inr h'
  have hh0 := congrArg (Nat.castRingHom (ZMod 8)) h0
  have hhr := congrArg (Nat.castRingHom (ZMod 8)) hr
  simp at hh0 hhr
  have hn : 2*(p : ZMod 8)*r = 0 := by
    linear_combination (a : ZMod 8)*h + (b : ZMod 8)*h' + 2*hh0 - 2*hhr
  have he : 2*(r : ZMod 8) = 0 := by
    linear_combination (p : ZMod 8)*hn - 2*(r : ZMod 8)*(odd_unit_eight hp)
  exfalso
  interval_cases r <;> revert he <;> decide +kernel

theorem line_cover {p l a b d r x y u v m : ℕ} (hu : IsUniversal p l a b (p*d))
    (hl : l < p) (co : Nat.Coprime a b) (ha : 0 < a)
    (hb : ∀ s : ℕ, s ≤ m → s * (p*r+l) < a*b ∧ r * (p*s+l) < a*b)
    (h0 : a*x^2 + b*y^2 = l) (hr : a*u^2 + b*v^2 = p*r+l) (t : ℕ) (ht : t ≤ m) :
    ∃ i z : ZMod 8, ∃ n : ℕ, d*n^2 ≤ t ∧ z = n ∧
      r*i^2 + ((u : ZMod 8)^2-x^2) * d * z^2 =
      r*(x : ZMod 8)^2 + ((u : ZMod 8)^2-x^2)*t := by
  obtain ⟨s,i,j,n,he,hs⟩ := shifted_rep hu (by omega) hl t
  obtain ⟨h1,h2⟩ := hb s (by omega)
  have hcol := collinear co ha h1 h2 h0 hr hs
  have eq := congrArg (Nat.castRingHom (ZMod 8)) hcol
  simp at eq
  refine ⟨i,n,n,by omega,rfl,?_⟩
  rw [he]
  push_cast
  linear_combination eq

theorem no_line {p l a b d r x y u v m : ℕ} (hu : IsUniversal p l a b (p*d))
    (hl : l < p) (co : Nat.Coprime a b) (ha : 0 < a)
    (hb : ∀ s : ℕ, s ≤ m → s * (p*r+l) < a*b ∧ r * (p*s+l) < a*b)
    (hm : m = 5 ∨ (m = 2 ∧ 3 ≤ d))
    (h0 : a*x^2 + b*y^2 = l) (hr : a*u^2 + b*v^2 = p*r+l)
    (hw : ((u : ZMod 8)^2-x^2)^2 = 1) : False := by
  have h := line_cover hu hl co ha hb h0 hr
  rcases hm with rfl | ⟨rfl,hd⟩
  · apply no_six (a := r) (b := ((u : ZMod 8)^2-x^2) * d) (c := r*(x : ZMod 8)^2) hw
    intro t ht
    obtain ⟨i,z,_,_,_,he⟩ := h t ht
    exact ⟨i,z,he⟩
  apply no_three (a := r) (c := r*(x : ZMod 8)^2) hw
  intro t ht
  obtain ⟨i,z,n,hn,rfl,he⟩ := h t ht
  have hn0 : n = 0 := by
    by_contra hn'
    have := Nat.le_mul_of_pos_right d (pow_pos (Nat.pos_of_ne_zero hn') 2)
    omega
  exact ⟨i,by simpa [hn0] using he⟩

theorem area_estimate {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : Odd p) (hl : l < p) (co : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) :
    a*b < (if d = 1 then 15 else if d = 2 then 10 else 4) * p := by
  by_contra! hg
  obtain ⟨x,y,h0⟩ := first_binary hu (by omega) hl hd
  simp only [mul_zero,zero_add] at h0
  obtain ⟨r,u,v,hr0,hr1,hr2,hr⟩ := next_binary hu (by omega) hl hd
  let m := if 3 ≤ d then 2 else 5
  have hm : m = 5 ∨ (m = 2 ∧ 3 ≤ d) := by unfold m; split <;> omega
  have hmax : m*(r+1)*p ≤ a*b := by
    have hmr : m * (r+1) ≤ (if d = 1 then 15 else if d = 2 then 10 else 4) := by
      unfold m
      split_ifs <;> omega
    exact (Nat.mul_le_mul_right p hmr).trans hg
  have bound (s : ℕ) (hs : s ≤ m) :
      s*(p*r+l) < a*b ∧ r*(p*s+l) < a*b := by
    have hm0 : 0 < m := by omega
    have hm2 : 2 ≤ m := by omega
    constructor
    · apply lt_of_lt_of_le _ hmax
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) (by nlinarith)
    · apply lt_of_lt_of_le _ hmax
      calc
        r*(p*s+l) ≤ r*(p*m+l) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
        _ < m*(r+1)*p := by nlinarith [Nat.mul_le_mul_right p (show r ≤ m by omega)]
  rcases unit_difference hp hr0 hr1 h0 hr with hw | hw
  · exact no_line hu hl co ha bound hm h0 hr hw
  · have bd (s : ℕ) (hs : s ≤ m) :
        s*(p*r+l) < b*a ∧ r*(p*s+l) < b*a := by rw [mul_comm b a]; exact bound s hs
    exact no_line (swap_first hu) hl co.symm hb bd hm (by rw [add_comm]; exact h0)
      (by rw [add_comm]; exact hr) hw

-- 6. Structural bounds for a normalized universal progression.

theorem binary_size {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : p.Prime) (h11 : 11 ≤ p) (hl0 : 0 < l) (hl : l < p)
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    a ≤ l ∧ b < 3*p := by
  obtain ⟨x,y,h0⟩ := first_binary hu hp.pos hl hd
  simp only [mul_zero,zero_add] at h0
  have hal : a ≤ l := by
    by_cases hx : x = 0
    · simp [hx] at h0
      have hy : y ≠ 0 := by intro hy; simp [hy] at h0; omega
      have := Nat.le_mul_of_pos_right b (pow_pos (Nat.pos_of_ne_zero hy) 2)
      omega
    have := Nat.le_mul_of_pos_right a (pow_pos (Nat.pos_of_ne_zero hx) 2)
    omega
  refine ⟨hal,?_⟩
  obtain ⟨r,u,v,hr1,hr2,_,hr⟩ := next_binary hu hp.pos hl hd
  have hm : p*r+l < 3*p := by nlinarith
  by_contra! hg
  have hy : y = 0 := by
    by_contra hy
    have := Nat.le_mul_of_pos_right b (pow_pos (Nat.pos_of_ne_zero hy) 2)
    omega
  have hv : v = 0 := by
    by_contra hv
    have := Nat.le_mul_of_pos_right b (pow_pos (Nat.pos_of_ne_zero hv) 2)
    omega
  simp [hy] at h0
  simp [hv] at hr
  have hx2 : x^2 < p := by have := Nat.le_mul_of_pos_left (x^2) ha; omega
  have hu2 : u^2 < 3*p := by have := Nat.le_mul_of_pos_left (u^2) ha; omega
  have hxu : x+u < p := by
    by_contra! ht
    have := Nat.mul_self_le_mul_self ht
    nlinarith [sq_nonneg ((x : ℤ)-u)]
  have hpa : ¬p ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  have he : (a : ZMod p)*x^2 = (a : ZMod p)*u^2 := by
    have h0' := congrArg (Nat.castRingHom (ZMod p)) h0
    have hr' := congrArg (Nat.castRingHom (ZMod p)) hr
    simp at h0' hr'
    exact h0'.trans hr'.symm
  have hx := small_square_unique hp hpa he hxu
  subst x
  nlinarith

theorem normal_data {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : p.Prime) (h11 : 11 ≤ p) (hl0 : 0 < l) (hl : l < p) (hab : a ≤ b)
    (hsa : Squarefree a) (hsb : Squarefree b) (hsc : Squarefree (p*d)) :
    a ≤ l ∧ b < 3*p ∧ d ≤ 3 ∧ Squarefree (a*b*(p*d)) ∧
    jacobiSym (-((a : ℤ)*b)) p = -1 ∧
    a*b < (if d = 1 then 15 else if d = 2 then 10 else 4) * p := by
  have ho := hp.odd_of_ne_two (by omega)
  have ha := Nat.pos_of_ne_zero hsa.ne_zero
  have hb := Nat.pos_of_ne_zero hsb.ne_zero
  have hc := Nat.pos_of_ne_zero hsc.ne_zero
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have hpc : p ∣ p*d := dvd_mul_right p d
  have hpa : ¬ p ∣ a := fun h => no_rank_one (swap_first hu) hp h11 hl0 hl hb ha hc h hpc
  have hpb : ¬ p ∣ b := fun h => no_rank_one hu hp h11 hl0 hl ha hb hc h hpc
  have co := coprime_pair hu hp ho hsa hsb hpa
  have co1 := coprime_pair (swap_last hu) hp ho hsa hsc hpa
  have co2 := coprime_pair (rotate hu) hp ho hsb hsc hpb
  have hsf := Nat.squarefree_mul_iff.mpr (show (a*b).Coprime (p*d) ∧ Squarefree (a*b) ∧
      Squarefree (p*d) from ⟨Nat.coprime_mul_iff_left.mpr ⟨co1,co2⟩,
      Nat.squarefree_mul_iff.mpr ⟨co,hsa,hsb⟩,hsc⟩)
  obtain ⟨ha',hb'⟩ := binary_size hu hp h11 hl0 hl ha hab hd
  refine ⟨ha',hb',d_le_three hu ho hl,hsf,?_,area_estimate hu ho hl co ha hb hd⟩
  have hneq : jacobiSym (-((a : ℤ)*b)) p ≠ 1 := fun h =>
    reciprocity_obstruction hu hp ho hsa hsb hsc
      (fun h' => (hpa h').elim) (fun h' => (hpb h').elim) (fun _ => h)
  have hcop := (hp.coprime_iff_not_dvd.mpr
    (show ¬p ∣ a*b from fun h => (hp.dvd_mul.mp h).elim hpa hpb)).symm
  have hg : Int.gcd (-((a : ℤ)*b)) p = 1 := by
    simpa [Int.gcd,Int.natAbs_mul] using hcop.gcd_eq_one
  exact (jacobiSym.eq_one_or_neg_one hg).resolve_left hneq

theorem normalized_form {p l : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (hl0 : 0 < l) (hl : l < p)
    (h : ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ IsUniversal p l a b c) :
    ∃ a b d : ℕ, 0 < a ∧ a ≤ b ∧ 0 < d ∧ a ≤ l ∧ b < 3*p ∧ d ≤ 3 ∧
      Squarefree (a*b*(p*d)) ∧ jacobiSym (-((a : ℤ)*b)) p = -1 ∧
      a*b < (if d = 1 then 15 else if d = 2 then 10 else 4) * p ∧
      IsUniversal p l a b (p*d) := by
  obtain ⟨u,v,w,hu,hv,hw,h0⟩ := h
  obtain ⟨i,j,k,hi,hj,hk,h1⟩ := sf_reduce h0 hu hv hw
  have hex : ∃ a b c : ℕ, Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
      p ∣ c ∧ IsUniversal p l a b c := by
    rcases forced_prime h1 hp (hp.odd_of_ne_two (by omega)) (Nat.pos_of_ne_zero hi.ne_zero)
        (Nat.pos_of_ne_zero hj.ne_zero) (Nat.pos_of_ne_zero hk.ne_zero) with h | h | h
    · exact ⟨j,k,i,hj,hk,hi,h,rotate h1⟩
    · exact ⟨i,k,j,hi,hk,hj,h,swap_last h1⟩
    · exact ⟨i,j,k,hi,hj,hk,h,h1⟩
  obtain ⟨a,b,c,hsa,hsb,hsc,⟨d,rfl⟩,he⟩ := hex
  have hd := Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp hsc).2.2.ne_zero
  rcases le_total a b with hab | hba
  · obtain ⟨e1,e2,e3,e4,e5,e6⟩ := normal_data he hp h11 hl0 hl hab hsa hsb hsc
    exact ⟨a,b,d,Nat.pos_of_ne_zero hsa.ne_zero,hab,hd,e1,e2,e3,e4,e5,e6,he⟩
  · obtain ⟨e1,e2,e3,e4,e5,e6⟩ := normal_data (swap_first he) hp h11 hl0 hl hba hsb hsa hsc
    exact ⟨b,a,d,Nat.pos_of_ne_zero hsb.ne_zero,hba,hd,e1,e2,e3,e4,e5,e6,swap_first he⟩

-- 7. The local restrictions act on the same binary shifts at all places.

theorem ratio {m p l : ℕ} (hm : 0 < m) (co : p.Coprime m) :
    ∃ L : Fin m, (l : ZMod m) = (p : ZMod m) * L.val := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime p co
  let r := (↑u⁻¹ : ZMod m) * l
  refine ⟨⟨r.val,r.val_lt⟩,?_⟩
  change (l : ZMod m) = (u : ZMod m) * (r.val : ZMod m)
  rw [ZMod.natCast_zmod_val]
  unfold r
  rw [← mul_assoc,Units.mul_inv,one_mul]

theorem mul_rep {p l a b s x y m : ℕ} {L : Fin m}
    (hr : (l : ZMod m) = (p : ZMod m)*L.val)
    (he : a*x^2+b*y^2 = p*s+l) :
    ((a*x : ℕ) : ZMod m)^2 + (↑(a*b) : ZMod m) * (y : ZMod m)^2 =
    (↑(a*p) : ZMod m)*↑(L.val + s) := by
  have h := congrArg (Nat.castRingHom (ZMod m)) he
  simp at h
  push_cast
  linear_combination (a : ZMod m)*h + (a : ZMod m)*hr

set_option maxHeartbeats 900000 in
theorem filter_4 {p l a b : ℕ} (co : p.Coprime 4)
    (ha : Odd a) (hp : Odd p) (hab : a*b % 4 = 3) :
    ∃ L : Fin 4, ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
      Nat.testBit 11 ((L.val+s) % 4) = true := by
  have image : ∀ c : ZMod 4, c.val % 4 = 3 →
      ∀ x y : ZMod 4, Nat.testBit 11 (x^2+c*y^2).val = true := by decide +kernel
  have scale : ∀ q : ZMod 4, q.val % 2 ≠ 0 → ∀ n : ZMod 4,
      Nat.testBit 11 (q*n).val = true →
      Nat.testBit 11 n.val = true := by decide +kernel
  obtain ⟨L,hr⟩ := ratio (l := l) (by decide) co
  have hq : ((↑(a*p) : ZMod 4).val % 2) ≠ 0 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
    have hh := Nat.odd_iff.mp (ha.mul hp)
    omega
  have hc : ((↑(a*b) : ZMod 4).val % 4) = 3 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
    exact hab
  have hs := scale _ hq
  refine ⟨L,?_⟩
  intro s x y he
  have r := image _ hc (↑(a*x)) y
  rw [mul_rep hr he] at r
  have hh := hs _ r
  rw [ZMod.val_natCast] at hh
  exact hh

set_option maxHeartbeats 900000 in
theorem filter_16 {p l a b : ℕ} (co : p.Coprime 16)
    (ha : Odd a) (hp : Odd p) (hab : a*b % 8 = 1) :
    ∃ L : Fin 16, ∃ e : Fin 2, (l : ZMod 16) = (p : ZMod 16)*L.val ∧ ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
      Nat.testBit 10039 (((2*e.val+1)*(L.val+s)) % 16) = true := by
  have image : ∀ c : ZMod 16, c.val % 8 = 1 →
      ∀ x y : ZMod 16, Nat.testBit 10039 (x^2+c*y^2).val = true := by decide +kernel
  have scale : ∀ q : ZMod 16, q.val % 2 ≠ 0 → ∃ e : Fin 2, ∀ n : ZMod 16,
      Nat.testBit 10039 (q*n).val = true →
      Nat.testBit 10039 (((2*e.val+1)*n.val) % 16) = true := by decide +kernel
  obtain ⟨L,hr⟩ := ratio (l := l) (by decide) co
  have hq : ((↑(a*p) : ZMod 16).val % 2) ≠ 0 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]
    have hh := Nat.odd_iff.mp (ha.mul hp)
    omega
  have hc : ((↑(a*b) : ZMod 16).val % 8) = 1 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)]
    exact hab
  obtain ⟨e,hs⟩ := scale _ hq
  refine ⟨L,e,hr,?_⟩
  intro s x y he
  have r := image _ hc (↑(a*x)) y
  rw [mul_rep hr he] at r
  have hh := hs _ r
  rw [ZMod.val_natCast] at hh
  simpa only [Nat.mul_mod_mod] using hh

set_option maxHeartbeats 900000 in
theorem filter_27 {p l a b : ℕ} (co : p.Coprime 27)
    (ha : ¬3 ∣ a) (hp : ¬3 ∣ p) (hab : a*b % 9 = 3) :
    ∃ L : Fin 27, ∃ e : Fin 2, ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
      Nat.testBit 40449691 (((1*e.val+1)*(L.val+s)) % 27) = true := by
  have image : ∀ c : ZMod 27, c.val % 9 = 3 →
      ∀ x y : ZMod 27, Nat.testBit 40449691 (x^2+c*y^2).val = true := by decide +kernel
  have scale : ∀ q : ZMod 27, q.val % 3 ≠ 0 → ∃ e : Fin 2, ∀ n : ZMod 27,
      Nat.testBit 40449691 (q*n).val = true →
      Nat.testBit 40449691 (((1*e.val+1)*n.val) % 27) = true := by decide +kernel
  obtain ⟨L,hr⟩ := ratio (l := l) (by decide) co
  have hq : ((↑(a*p) : ZMod 27).val % 3) ≠ 0 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
    exact by intro heq; exact (show ¬3 ∣ a*p from fun h => (Nat.prime_three.dvd_mul.mp h).elim ha hp) (Nat.dvd_iff_mod_eq_zero.mpr heq)
  have hc : ((↑(a*b) : ZMod 27).val % 9) = 3 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)]
    exact hab
  obtain ⟨e,hs⟩ := scale _ hq
  refine ⟨L,e,?_⟩
  intro s x y he
  have r := image _ hc (↑(a*x)) y
  rw [mul_rep hr he] at r
  have hh := hs _ r
  rw [ZMod.val_natCast] at hh
  simpa only [Nat.mul_mod_mod] using hh

theorem inert_filter {p l a b q : ℕ}
    (hq : q.Prime) (co : p.Coprime q) (hj : jacobiSym (-((a : ℤ)*b)) q = -1) :
    ∃ L : Fin (q^2), (l : ZMod (q^2)) = (p : ZMod (q^2))*L.val ∧ ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
      ((L.val + s) % q = 0 → (L.val + s) % (q^2) = 0) := by
  let : Fact q.Prime := ⟨hq⟩
  have hn := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hj
  push_cast at hn
  have ha : (a : ZMod q) ≠ 0 := by
    intro h
    apply hn
    exact ⟨0,by simp [h]⟩
  obtain ⟨L,hr⟩ := ratio (l := l) (pow_pos hq.pos 2) (co.pow_right 2)
  refine ⟨L,hr,?_⟩
  intro s x y he hs
  have hL := (ZMod.natCast_eq_natCast_iff l (p*L.val) (q^2)).mp (by rw [Nat.cast_mul,hr])
  have hmod : a*x^2+b*y^2 ≡ p*(L.val+s) [MOD q^2] := by
    rw [he, mul_add, add_comm (p*s)]
    exact hL.add_right _
  have hval : (a : ZMod q)*x^2 + (b : ZMod q)*y^2 = 0 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ q).mpr
      (hmod.of_dvd (show q ∣ q^2 from dvd_pow_self _ (by decide)))
    rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hs),
      mul_zero] at hh
    push_cast at hh
    exact hh
  obtain ⟨hx,hy⟩ := anisotropic_pair ha hn hval
  have dx := (ZMod.natCast_eq_zero_iff x q).mp hx
  have dy := (ZMod.natCast_eq_zero_iff y q).mp hy
  have hd : q^2 ∣ a*x^2+b*y^2 :=
    dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) a)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dy 2) b)
  have hd' : q^2 ∣ p*(L.val+s) := Nat.dvd_iff_mod_eq_zero.mpr
    (Eq.trans (show p*(L.val+s) % q^2 = (a*x^2+b*y^2) % q^2 from hmod.symm)
      (Nat.dvd_iff_mod_eq_zero.mp hd))
  exact Nat.dvd_iff_mod_eq_zero.mp ((co.pow_right 2).symm.dvd_of_dvd_mul_left hd')

-- Excluding the products 1 and 3 for every positive multiplier d.

set_option maxHeartbeats 1400000 in
theorem obstruction_16_9 :
    ∀ v : Fin 16, ∀ e : Fin 2, ∀ w : Fin 9, ∀ k : Fin 3,
      (∀ t : Fin 61, ∃ z : Fin 8, (k.val+1)*z.val^2 ≤ t.val ∧
        let s := t.val - (k.val+1)*z.val^2
        Nat.testBit 10039 (((2*e.val+1)*(v.val+s)) % 16) = true ∧
        ((w.val+s) % 3 = 0 → (w.val+s) % 9 = 0)) →
      e.val = 1 ∧ k.val = 0 ∧
        ((v.val = 12 ∧ w.val = 0) ∨ (v.val = 11 ∧ w.val = 8)) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem obstruction_16_9_49 :
    ∀ j : Fin 2, ∀ u : Fin 49, ∃ t : Fin 219, ∀ z : Fin 15, z.val^2 ≤ t.val →
      let s := t.val - z.val^2
      Nat.testBit 10039 ((3*((12-j.val)+s)) % 16) = true →
      ((8*j.val+s) % 3 = 0 → (8*j.val+s) % 9 = 0) →
      ((u.val+s) % 7 = 0 → (u.val+s) % 49 = 0) → False := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem obstruction_4_27 : ∀ v : Fin 4, ∀ w : Fin 27, ∀ e : Fin 2, ∀ k : Fin 3,
    ∃ t : Fin 20, ∀ z : Fin 5, (k.val+1)*z.val^2 ≤ t.val →
      let s := t.val - (k.val+1)*z.val^2
      Nat.testBit 11 ((v.val+s) % 4) = true →
      Nat.testBit 40449691 (((1*e.val+1)*(w.val+s)) % 27) = true → False := by
  decide +kernel

theorem rule_out_4_27 {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (ho : Odd p) (hp : ¬3 ∣ p) (hl : l < p) (hd : 0 < d)
    (ha : Odd a) (h3 : ¬3 ∣ a) (hab4 : a*b%4 = 3) (hab9 : a*b%9 = 3) : False := by
  have hd3 := d_le_three hu ho hl
  have co4 : p.Coprime 4 := ho.coprime_two_right.pow_right 2
  have co27 : p.Coprime 27 := (Nat.prime_three.coprime_iff_not_dvd.mpr hp).symm.pow_right 3
  obtain ⟨v,hv⟩ := filter_4 (l := l) co4 ha ho hab4
  obtain ⟨w,e,hw⟩ := filter_27 (l := l) co27 h3 hp hab9
  obtain ⟨t,ht⟩ := obstruction_4_27 v w e ⟨d-1,by omega⟩
  obtain ⟨s,x,y,z,he,hs⟩ := shifted_rep hu (by omega) hl t.val
  have hz : z < 5 := by
    have := Nat.le_mul_of_pos_left (z^2) hd
    have hh := t.isLt
    nlinarith
  have H := ht ⟨z,hz⟩
  simp only [show d-1+1=d by omega, show t.val - d*z^2 = s by omega] at H
  exact H (by omega) (hv s x y hs) (hw s x y hs)

theorem no_one_three {p l d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hl : l < p) (hd : 0 < d) :
    ¬IsUniversal p l 1 3 (p*d) := by
  intro hu
  have h3 : ¬ 3 ∣ p := fun h => by rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  exact rule_out_4_27 hu (hp.odd_of_ne_two (by omega)) h3 hl hd (by decide)
    (by decide) (by decide) (by decide)

theorem rule_out_16_9_49 {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : p.Prime) (hp5 : 5 ≤ p) (hl : l < p) (hd : 0 < d)
    (ha : Odd a) (hab : a*b % 8 = 1)
    (h3 : jacobiSym (-((a : ℤ)*b)) 3 = -1) (h7 : jacobiSym (-((a : ℤ)*b)) 7 = -1) :
    False := by
  have ho := hp.odd_of_ne_two (by omega)
  have hd3 := d_le_three hu ho hl
  have co16 : p.Coprime 16 := ho.coprime_two_right.pow_right 4
  have co3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  obtain ⟨v,e,hv0,hv⟩ := filter_16 (l := l) co16 ha ho hab
  obtain ⟨w,hw0,hw⟩ := inert_filter (l := l) Nat.prime_three co3 h3
  let k : Fin 3 := ⟨d-1,by omega⟩
  have hk : k.val+1=d := by simp [k]; omega
  have h := obstruction_16_9 v e w k
  rw [hk] at h
  have hx : e.val = 1 ∧ k.val = 0 ∧
      ((v.val = 12 ∧ w.val = 0) ∨ (v.val = 11 ∧ w.val = 8)) := by
    apply h
    intro t
    obtain ⟨s,x,y,z,he,hs⟩ := shifted_rep hu hp.pos hl t.val
    have hz : z < 8 := by
      have := Nat.le_mul_of_pos_left (z^2) hd
      have hh := t.isLt
      nlinarith
    refine ⟨⟨z,hz⟩,by simpa using (show d*z^2 ≤ t.val by omega),?_⟩
    simp only [show t.val - d*z^2=s by omega]
    exact ⟨hv s x y hs,hw s x y hs⟩
  obtain ⟨he,hk0,hr⟩ := hx
  have hd1 : d = 1 := by omega
  rw [hd1] at hu
  have hne : p ≠ 7 := by
    intro h7p
    rw [h7p] at hv0 hw0
    have h1 := (ZMod.natCast_eq_natCast_iff l (7*v.val) 16).mp (by push_cast; exact hv0)
    have h2 := (ZMod.natCast_eq_natCast_iff l (7*w.val) 9).mp (by push_cast; exact hw0)
    unfold Nat.ModEq at h1 h2
    omega
  have co7 : p.Coprime 7 := (Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr hne
  obtain ⟨u,_,hu7⟩ := inert_filter (l := l) (by decide : Nat.Prime 7) co7 h7
  have hj : ∃ j : Fin 2, v.val = 12-j.val ∧ w.val = 8*j.val := by
    rcases hr with ⟨hv1,hw1⟩ | ⟨hv1,hw1⟩
    · exact ⟨0,hv1,hw1⟩
    · exact ⟨1,hv1,hw1⟩
  obtain ⟨j,hv1,hw1⟩ := hj
  obtain ⟨t,ht⟩ := obstruction_16_9_49 j u
  obtain ⟨s,x,y,z,heq,hs⟩ := shifted_rep hu hp.pos hl t.val
  rw [one_mul] at heq
  have hz : z < 15 := by have hh := t.isLt; nlinarith
  have H := ht ⟨z,hz⟩ (show z^2 ≤ t.val by omega)
  simp only [show t.val-z^2=s by omega,← hv1,← hw1] at H
  have he' : 2*e.val+1=3 := by omega
  apply H _ (hw s x y hs) (hu7 s x y hs)
  rw [← he']
  exact hv s x y hs

theorem no_one_one {p l d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hl : l < p) (hd : 0 < d) :
    ¬IsUniversal p l 1 1 (p*d) := by
  intro hu
  exact rule_out_16_9_49 hu hp h5 hl hd (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)

-- 8. Dyadic shift sets. The i-th bit records whether s = i mod 16 is allowed.

set_option maxHeartbeats 1600000 in
theorem raw_rows : ∀ a b : Fin 16, a.val*b.val%4 ≠ 0 →
    ∃ f ∈ (
    [(1,10039), (1,25459), (1,55753), (1,40333), (2,7007),
     (2,38867), (2,24347), (2,54167), (2,31037), (2,45557),
     (2,15737), (2,62897), (3,48059)] : List (ℕ × ℕ)), f.1 = a.val*b.val%4 ∧
      ∀ x y : Fin 4, Nat.testBit f.2 ((a.val*x.val^2+b.val*y.val^2)%16) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem surviving_rows : ∀ f ∈ (
    [(1,10039), (1,25459), (1,55753), (1,40333), (2,7007),
     (2,38867), (2,24347), (2,54167), (2,31037), (2,45557),
     (2,15737), (2,62897), (3,48059)] : List (ℕ × ℕ)),
    ∀ L : Fin 16, ∀ k : Fin 3,
      (∀ t : Fin 16, ∃ z : Fin 4, (k.val+1)*z.val^2 ≤ t.val ∧
        Nat.testBit f.2 ((L.val+(t.val-(k.val+1)*z.val^2))%16) = true) →
      ∃ r ∈ (
    [(1,1,10087), (1,1,14651), (1,1,40093), (1,1,6971), (1,1,36253),
     (1,1,25447), (1,2,14717), (1,2,20063), (1,2,42799), (1,2,54167),
     (1,2,59851), (1,2,62693), (1,2,12199), (1,2,45557), (1,2,27773),
     (1,2,23327), (1,2,44431), (1,2,54983), (1,2,8027), (1,2,36781),
     (1,2,25579), (1,3,48059), (1,3,56797), (1,3,30583), (2,1,25459),
     (2,1,13879), (2,1,7067), (2,1,10087), (2,1,37811), (2,1,14651),
     (2,3,48059), (2,3,30583), (3,2,10159), (3,2,37847), (3,3,30583)] : List (ℕ × ℕ × ℕ)), r.1 = k.val+1 ∧ r.2.1 = f.1 ∧
        ∀ s : Fin 16, Nat.testBit f.2 ((L.val+s.val)%16) = true →
                      Nat.testBit r.2.2 s.val = true := by
  decide +kernel

theorem normalize_binary {p l a b : ℕ} (ho : Odd p) :
    ∃ A B L : Fin 16, A.val * B.val % 4 = a*b%4 ∧
      ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
        ∃ i j : Fin 4, (A.val*i.val^2+B.val*j.val^2) % 16 = (L.val+s)%16 := by
  have co : p.Coprime 16 := ho.coprime_two_right.pow_right 4
  obtain ⟨A,hA⟩ := ratio (l := a) (by decide) co
  obtain ⟨B,hB⟩ := ratio (l := b) (by decide) co
  obtain ⟨L,hL⟩ := ratio (l := l) (by decide) co
  have hp : p*p ≡ 1 [MOD 4] := by
    have h : ∀ n : Fin 4, n.val%2=1 → n.val*n.val % 4 = 1 := by decide
    have hh := h ⟨p%4,by omega⟩ (by have := Nat.odd_iff.mp ho; simp; omega)
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    exact hh
  refine ⟨A,B,L,?_,?_⟩
  · have m : (p*p)*(A.val*B.val) ≡ a*b [MOD 16] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [hA,hB]
      ring
    have n := (hp.symm.mul_right (A.val*B.val)).trans
      (m.of_dvd (show 4 ∣ 16 by decide))
    rw [one_mul] at n
    exact n
  intro s x y he
  obtain ⟨i,hi⟩ := reduce_square x
  obtain ⟨j,hj⟩ := reduce_square y
  refine ⟨i,j,?_⟩
  change A.val*i.val^2+B.val*j.val^2 ≡ L.val+s [MOD 16]
  apply Nat.ModEq.cancel_left_of_coprime co.symm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [hi,hj]
  have h := congrArg (Nat.castRingHom (ZMod 16)) he
  simp at h
  rw [hA,hB,hL] at h
  linear_combination h

-- If q divides ab then L+s is in -d times the squares mod q, L = l/p.

theorem selects_row {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (ho : Odd p) (hl : l < p) (hd : 0 < d) (hd3 : d ≤ 3) (hab : a*b % 4 ≠ 0) :
    ∃ r ∈ (
    [(1,1,10087), (1,1,14651), (1,1,40093), (1,1,6971), (1,1,36253),
     (1,1,25447), (1,2,14717), (1,2,20063), (1,2,42799), (1,2,54167),
     (1,2,59851), (1,2,62693), (1,2,12199), (1,2,45557), (1,2,27773),
     (1,2,23327), (1,2,44431), (1,2,54983), (1,2,8027), (1,2,36781),
     (1,2,25579), (1,3,48059), (1,3,56797), (1,3,30583), (2,1,25459),
     (2,1,13879), (2,1,7067), (2,1,10087), (2,1,37811), (2,1,14651),
     (2,3,48059), (2,3,30583), (3,2,10159), (3,2,37847), (3,3,30583)] : List (ℕ × ℕ × ℕ)), r.1 = d ∧ r.2.1 = a*b%4 ∧
      ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l → Nat.testBit r.2.2 (s%16) = true := by
  obtain ⟨A,B,L,hAB,h⟩ := normalize_binary (l := l) (a := a) (b := b) ho
  obtain ⟨f,hf,hf1,hf2⟩ := raw_rows A B (by omega)
  have get (s x y : ℕ) (hxy : a*x^2+b*y^2 = p*s+l) :
      Nat.testBit f.2 ((L.val+s)%16) = true := by
    obtain ⟨i,j,he⟩ := h s x y hxy
    rw [← he]
    exact hf2 i j
  have r := surviving_rows f hf L ⟨d-1,by omega⟩
  simp only [show d-1+1=d by omega] at r
  have hpre (t : Fin 16) : ∃ z : Fin 4, d*z.val^2 ≤ t.val ∧
      Nat.testBit f.2 ((L.val+(t.val-d*z.val^2))%16) = true := by
    obtain ⟨s,x,y,z,he,hs⟩ := shifted_rep hu (by omega) hl t.val
    have hz : z < 4 := by
      have := Nat.le_mul_of_pos_left (z^2) hd
      have ht := t.isLt
      nlinarith
    refine ⟨⟨z,hz⟩,show d*z^2≤t.val by omega,?_⟩
    simp only [show t.val-d*z^2=s by omega]
    exact get s x y hs
  obtain ⟨row,hr,h1,h2,h3⟩ := r hpre
  refine ⟨row,hr,h1,h2.trans (hf1.trans hAB),?_⟩
  intro s x y hxy
  apply h3 ⟨s%16,by omega⟩
  simp only [Nat.add_mod_mod]
  exact get s x y hxy

theorem ramified_side {p l a b d q : ℕ} (hu : IsUniversal p l a b (p*d))
    (hq : q.Prime) (h2 : 2 < q) (co : p.Coprime q) (hb : q ∣ b) :
    ∃ L : Fin q, ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
      ∃ z : Fin q, (L.val+s)%q = ((q-(d%q))*z.val^2)%q := by
  let : Fact q.Prime := ⟨hq⟩
  have hs := ZMod.isSquare_of_jacobiSym_eq_one (local_jacobi (swap_first hu) hq h2 co hb)
  push_cast at hs
  obtain ⟨u,hu'⟩ := hs
  have hc : (↑(p*d) : ZMod q) ≠ 0 := by
    intro hn
    exact not_two_factors (rotate hu) hq h2 co hb ((ZMod.natCast_eq_zero_iff _ _).mp hn)
  rw [Nat.cast_mul] at hc
  have hcp := left_ne_zero_of_mul hc
  have hcd := right_ne_zero_of_mul hc
  obtain ⟨L,hL⟩ := ratio (l := l) hq.pos co
  refine ⟨L,?_⟩
  intro s x y he
  have e := congrArg (Nat.castRingHom (ZMod q)) he
  simp [(ZMod.natCast_eq_zero_iff _ _).mpr hb, hL] at e
  let w : ZMod q := u*x/(p*d)
  refine ⟨⟨w.val,w.val_lt⟩, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  change (↑(L.val+s) : ZMod q) = ↑((q-(d%q))*w.val^2)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.mod_lt d hq.pos).le,Nat.cast_pow,
    ZMod.natCast_zmod_val,ZMod.natCast_mod,ZMod.natCast_self,zero_sub,Nat.cast_add]
  unfold w
  field_simp
  linear_combination -(p : ZMod q)*d*e - (x : ZMod q)^2*hu'

theorem ramified_shifts {p l a b d q : ℕ} (hu : IsUniversal p l a b (p*d))
    (hq : q.Prime) (h2 : 2 < q) (co : p.Coprime q) (hab : q ∣ a*b) :
    ∃ L : Fin q, ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
      ∃ z : Fin q, (L.val+s)%q = ((q-(d%q))*z.val^2)%q := by
  rcases hq.dvd_mul.mp hab with h | h
  · obtain ⟨L,hL⟩ := ramified_side (swap_first hu) hq h2 co h
    exact ⟨L,fun s x y he => hL s y x (by rw [add_comm];exact he)⟩
  · exact ramified_side hu hq h2 co h

-- 9. Coverage of all t below 512 as the union of shifted sets of bits.

theorem test_repeat {q w i n : ℕ} (hq : 0 < q) (hw : w < 2^q) (hi : i < q*n) :
    Nat.testBit (w*((2^(q*n)-1)/(2^q-1))) i = Nat.testBit w (i%q) := by
  have h2 : 2 ≤ 2^q := by
    have := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hq
    simpa using this
  rw [pow_mul, ← Nat.geomSum_eq h2]
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [geom_sum_succ, show w * (2^q*(∑ k ∈ Finset.range n, (2^q)^k)+1) =
      2^q * (w * (∑ k ∈ Finset.range n, (2^q)^k))+w by ring,
      Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      rw [Nat.mul_succ] at hi
      rw [ih (by omega), ← Nat.mod_eq_sub_mod (by omega : i ≥ q)]

theorem single_bit_shift {m z t d : ℕ} {L : List ℕ} (hz : z ∈ L)
    (hh : d*z^2 ≤ t) (hi : Nat.testBit m (t-d*z^2) = true) :
    Nat.testBit (L.foldr (fun x y => y ||| (m <<< (d*x^2))) 0) t = true := by
  induction L with
  | nil => simp at hz
  | cons a L ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hz with h | h
    · subst a
      right
      rw [Nat.testBit_shiftLeft,decide_eq_true hh,hi]
      rfl
    · exact Or.inl (ih h)

theorem full_cover {m d : ℕ} (hd : 0 < d)
    (h : ∀ t : ℕ, t < 512 → ∃ s z : ℕ, t = s + d*z^2 ∧ Nat.testBit m s = true) :
    (List.range 23).foldr (fun z u => u ||| (m <<< (d*z^2))) 0 &&& (2^512-1) = 2^512-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 512
  · obtain ⟨s,z,he,hs⟩ := h i hi
    have hz : z < 23 := by
      have := Nat.le_mul_of_pos_left (z^2) hd
      nlinarith
    have hh : d*z^2 ≤ i := by omega
    have hs' : Nat.testBit m (i-d*z^2) = true := by rwa [show i-d*z^2=s by omega]
    rw [single_bit_shift (List.mem_range.mpr hz) hh hs',Bool.true_and]
  simp [hi]

theorem binary_cover {p l a b d m : ℕ}
    (hu : IsUniversal p l a b (p*d)) (hl : l < p) (hd : 0 < d)
    (h : ∀ s x y : ℕ, s < 512 → a*x^2+b*y^2 = p*s+l → Nat.testBit m s = true) :
    (List.range 23).foldr (fun z u => u ||| (m <<< (d*z^2))) 0 &&& (2^512-1) = 2^512-1 := by
  apply full_cover hd
  intro t ht
  obtain ⟨s,x,y,z,he,hs⟩ := shifted_rep hu (by omega) hl t
  exact ⟨s,z,he,h s x y (by omega) hs⟩

theorem bit_witness {m d t : ℕ} (L : List ℕ)
    (h : Nat.testBit (L.foldr (fun x y => y ||| (m <<< (d*x^2))) 0) t = true) :
    ∃ z : ℕ, d*z^2 ≤ t ∧ Nat.testBit m (t-d*z^2) = true := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨a,h⟩

theorem bit_of_full {n a i : ℕ} (h : a &&& (2^n-1) = 2^n-1)
    (hi : i < n) : a.testBit i = true := by
  have he := congrArg (fun x : ℕ => Nat.testBit x i) h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true] at he
  exact he

theorem quick_sixteen {m d : ℕ} (hd : 0 < d)
    (h : (List.range 23).foldr (fun z u => u ||| (m <<< (d*z^2))) 0 &&& (2^512-1) =
      2^512-1) :
    m.testBit 0 = true ∧
      (m ||| (m <<< d) ||| (m <<< (4*d)) ||| (m <<< (9*d))) &&& 65535 = 65535 := by
  have get (i : ℕ) (hi : i < 16) :
      ∃ z : ℕ, d*z^2 ≤ i ∧ Nat.testBit m (i-d*z^2) = true := by
    have hi' : i < 512 := by omega
    exact bit_witness (List.range 23) (bit_of_full h hi')
  constructor
  · obtain ⟨z,_,hz⟩ := get 0 (by decide)
    simpa using hz
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show (65535 : ℕ)=2^16-1 by decide,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 16
  · rw [decide_eq_true hi,Bool.and_true]
    obtain ⟨z,hz,hm⟩ := get i hi
    have hz4 : z ≤ 3 := by
      have := Nat.le_mul_of_pos_left (z^2) hd
      nlinarith
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    interval_cases z
    · left; left; left; simpa using hm
    · left; left; right; simpa using And.intro hz hm
    · left; right; simpa [mul_comm] using And.intro hz hm
    · right; simpa [mul_comm] using And.intro hz hm
  simp [hi]

-- For each prime and d, the base mask contains -d times every square mod q.
-- The first and last tests below certify the masks and the 24 possibilities.

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem ramified_table :
    ∀ p ∈ (
    [(3,5,3,1),
     (5,19,13,13),
     (7,105,105,23),
     (11,1477,571,1477),
     (13,5659,2533,5659),
     (17,107287,107287,23785),
     (19,324877,199411,199411),
     (23,8047777,8047777,8047777),
     (29,332473075,204397837,204397837),
     (31,1843574857,1843574857,303908791),
     (37,96068509339,41370444133,96068509339),
     (41,1870503675703,1870503675703,328519579849),
     (43,5117392458157,3678700564051,3678700564051),
     (47,136111353015329,136111353015329,136111353015329),
     (53,5310023542746835,3697175711994157,3697175711994157),
     (59,420134283961986373,156326468341437115,420134283961986373),
     (61,1662926210933060155,642916798280633797,1662926210933060155),
     (67,85765845717156641197,61808106872519771731,61808106872519771731),
     (71,2341131200001827039361,2341131200001827039361,2341131200001827039361),
     (73,9059857384996697084767,9059857384996697084767,9059857384996697084767),
     (79,514530376159922758013129,514530376159922758013129,89932533647391829339959),
     (83,6760295319107447612563813,2911111237809585785085595,6760295319107447612563813),
     (89,526807005835216593886842679,526807005835216593886842679,92163013807473543562719433),
     (97,152076272278209298711361952607,152076272278209298711361952607,152076272278209298711361952607),
     (101,1550432784880709368503235994227,984868415575749434490170416525,984868415575749434490170416525),
     (103,8380836455856367035149074832489,8380836455856367035149074832489,1760368345969468176824550810519),
     (107,112179985842924846443223265477093,50079290986288516948354744811035,112179985842924846443223265477093),
     (109,473022961816146413042658758988475,176014145500707040523653282164037,473022961816146413042658758988475),
     (113,8586949319576899938239170417650583,8586949319576899938239170417650583,1797644397492755318821822240789609),
     (127,139350668167779336761820312993065358569,139350668167779336761820312993065358569,30790515292689894969866990722818747159),
     (131,1985662940215119874157143234197945468229,736595995152387833549853625256200223419,1985662940215119874157143234197945468229),
     (137,144045494737659012533968429665233398647703,144045494737659012533968429665233398647703,30179077125861480759279369339831925617769),
     (139,431914759906851671601308034168669432894733,264983527547230301571683161851591864167155,264983527547230301571683161851591864167155),
     (149,441852139177177952668163358831104772057793267,271771707175801987860979625893642796133580045,271771707175801987860979625893642796133580045),
     (151,2429473954415352412444717842260424133705789641,2429473954415352412444717842260424133705789641,425021430996567349671854096638566139059703607),
     (157,126304807362733370595828809000324029340048915995,56382897303629494179631795089211348116942651877,126304807362733370595828809000324029340048915995),
     (163,6794957443996417668050837669587491137536135149997,4897055654650805677578640992142773019711325193811,4897055654650805677578640992142773019711325193811),
     (167,181013339435974694075741208770661415061423339512865,181013339435974694075741208770661415061423339512865,181013339435974694075741208770661415061423339512865),
     (173,6959499201072490563778903106400207980707536372360787,5013122211942266142145683043211582516313863019698605,5013122211942266142145683043211582516313863019698605)] : List (ℕ × ℕ × ℕ × ℕ)), ∀ r ∈ (
    [(1,1,10087), (1,1,14651), (1,1,40093), (1,1,6971), (1,1,36253),
     (1,1,25447), (1,2,14717), (1,2,20063), (1,2,42799), (1,2,54167),
     (1,2,59851), (1,2,62693), (1,2,12199), (1,2,45557), (1,2,27773),
     (1,2,23327), (1,2,44431), (1,2,54983), (1,2,8027), (1,2,36781),
     (1,2,25579), (1,3,48059), (1,3,56797), (1,3,30583), (2,1,25459),
     (2,1,13879), (2,1,7067), (2,1,10087), (2,1,37811), (2,1,14651),
     (2,3,48059), (2,3,30583), (3,2,10159), (3,2,37847), (3,3,30583)] : List (ℕ × ℕ × ℕ)),
      let q := p.1
      let d := r.1
      let w := if d = 1 then p.2.1 else if d = 2 then p.2.2.1 else p.2.2.2
      w < 2^q ∧ (∀ x : Fin q, Nat.testBit w (((q-d%q)*x.val^2)%q) = true) ∧
      ∀ L : Fin q,
        let f := 2^512-1
        let m := r.2.2 * (f / 65535) &&& ((w*((2^(q*(512/q+2))-1)/(2^q-1))) >>> L.val)
        m.testBit 0 = true →
        (m ||| (m <<< d) ||| (m <<< (4*d)) ||| (m <<< (9*d))) &&& 65535 = 65535 →
        (List.range 23).foldr (fun z u => u ||| (m <<< (d*z^2))) 0 &&& f = f →
        (q,d,r.2.1,r.2.2,L.val) ∈ (
    [(3,1,3,30583,0), (31,1,3,56797,11), (79,1,3,30583,33),
     (83,1,2,20063,53), (101,1,3,48059,16), (101,1,3,48059,76),
     (101,1,3,56797,17), (101,1,3,56797,77), (101,1,3,30583,19),
     (101,1,3,30583,79), (107,1,3,56797,93), (107,1,3,30583,91),
     (109,1,3,30583,20), (127,1,3,48059,54), (127,1,3,56797,51),
     (127,1,3,56797,55), (127,1,3,30583,53), (137,1,2,23327,119),
     (137,1,2,44431,120), (137,1,2,54983,121), (137,1,3,48059,98),
     (137,1,3,56797,99), (137,1,3,30583,101), (149,1,3,56797,100)] : List (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  decide +kernel

-- 10. Rule out each small product using one factor and at most one inert prime.

set_option maxHeartbeats 1000000 in
theorem factor_test : ∀ D : Fin 179, 3 < D.val → D.val%4 ≠ 0 → D.val%9 ≠ 0 →
    ∃ q : Fin 179, q.val.Prime ∧ 2 < q.val ∧ q.val ∣ D.val ∧
      (¬ (D.val%4 = 2 ∧ q.val ∈ ([83,137] : List ℕ) ∨
      D.val%4 = 3 ∧ q.val ∈ ([3,31,79,101,107,109,127,137,149] : List ℕ)) ∨
        (q.val ∈ ([31,79,83,127] : List ℕ) ∧ D.val%3 = 1) ∨
        (q.val = 107 ∧ D.val%5 = 2)) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem inert_test :
    ∀ e ∈ (
    [(3,1,3,30583,0), (31,1,3,56797,11), (79,1,3,30583,33),
     (83,1,2,20063,53), (101,1,3,48059,16), (101,1,3,48059,76),
     (101,1,3,56797,17), (101,1,3,56797,77), (101,1,3,30583,19),
     (101,1,3,30583,79), (107,1,3,56797,93), (107,1,3,30583,91),
     (109,1,3,30583,20), (127,1,3,48059,54), (127,1,3,56797,51),
     (127,1,3,56797,55), (127,1,3,30583,53), (137,1,2,23327,119),
     (137,1,2,44431,120), (137,1,2,54983,121), (137,1,3,48059,98),
     (137,1,3,56797,99), (137,1,3,30583,101), (149,1,3,56797,100)] : List (ℕ × ℕ × ℕ × ℕ × ℕ)), e.1 ∈ ([31,79,83,127,107] : List ℕ) →
      let q := e.1
      let m := if q = 107 then 5 else 3
      let v := e.2.2.2.1
      let L := e.2.2.2.2
      e.2.1 = 1 ∧
      ∀ u : Fin (m^2), ∃ t : Fin 57, ∀ z : Fin 8, z.val^2 ≤ t.val →
        let s := t.val - z.val^2
        Nat.testBit v (s%16) = true →
        ((u.val+s)%m = 0 → (u.val+s)%(m^2) = 0) →
        (∃ j : Fin q, (L+s)%q = ((q-1%q)*j.val^2)%q) → False := by
  decide +kernel

-- Apply the tables to the actual binary shifts.

theorem prime_factor_menu : ∀ q : Fin 179, q.val.Prime → 2 < q.val →
    ∃ m ∈ (
    [(3,5,3,1),
     (5,19,13,13),
     (7,105,105,23),
     (11,1477,571,1477),
     (13,5659,2533,5659),
     (17,107287,107287,23785),
     (19,324877,199411,199411),
     (23,8047777,8047777,8047777),
     (29,332473075,204397837,204397837),
     (31,1843574857,1843574857,303908791),
     (37,96068509339,41370444133,96068509339),
     (41,1870503675703,1870503675703,328519579849),
     (43,5117392458157,3678700564051,3678700564051),
     (47,136111353015329,136111353015329,136111353015329),
     (53,5310023542746835,3697175711994157,3697175711994157),
     (59,420134283961986373,156326468341437115,420134283961986373),
     (61,1662926210933060155,642916798280633797,1662926210933060155),
     (67,85765845717156641197,61808106872519771731,61808106872519771731),
     (71,2341131200001827039361,2341131200001827039361,2341131200001827039361),
     (73,9059857384996697084767,9059857384996697084767,9059857384996697084767),
     (79,514530376159922758013129,514530376159922758013129,89932533647391829339959),
     (83,6760295319107447612563813,2911111237809585785085595,6760295319107447612563813),
     (89,526807005835216593886842679,526807005835216593886842679,92163013807473543562719433),
     (97,152076272278209298711361952607,152076272278209298711361952607,152076272278209298711361952607),
     (101,1550432784880709368503235994227,984868415575749434490170416525,984868415575749434490170416525),
     (103,8380836455856367035149074832489,8380836455856367035149074832489,1760368345969468176824550810519),
     (107,112179985842924846443223265477093,50079290986288516948354744811035,112179985842924846443223265477093),
     (109,473022961816146413042658758988475,176014145500707040523653282164037,473022961816146413042658758988475),
     (113,8586949319576899938239170417650583,8586949319576899938239170417650583,1797644397492755318821822240789609),
     (127,139350668167779336761820312993065358569,139350668167779336761820312993065358569,30790515292689894969866990722818747159),
     (131,1985662940215119874157143234197945468229,736595995152387833549853625256200223419,1985662940215119874157143234197945468229),
     (137,144045494737659012533968429665233398647703,144045494737659012533968429665233398647703,30179077125861480759279369339831925617769),
     (139,431914759906851671601308034168669432894733,264983527547230301571683161851591864167155,264983527547230301571683161851591864167155),
     (149,441852139177177952668163358831104772057793267,271771707175801987860979625893642796133580045,271771707175801987860979625893642796133580045),
     (151,2429473954415352412444717842260424133705789641,2429473954415352412444717842260424133705789641,425021430996567349671854096638566139059703607),
     (157,126304807362733370595828809000324029340048915995,56382897303629494179631795089211348116942651877,126304807362733370595828809000324029340048915995),
     (163,6794957443996417668050837669587491137536135149997,4897055654650805677578640992142773019711325193811,4897055654650805677578640992142773019711325193811),
     (167,181013339435974694075741208770661415061423339512865,181013339435974694075741208770661415061423339512865,181013339435974694075741208770661415061423339512865),
     (173,6959499201072490563778903106400207980707536372360787,5013122211942266142145683043211582516313863019698605,5013122211942266142145683043211582516313863019698605)] : List (ℕ × ℕ × ℕ × ℕ)), m.1 = q.val := by
  decide +kernel

theorem ramified_list {p l a b d q : ℕ} (hu : IsUniversal p l a b (p*d))
    (ho : Odd p) (hl : l < p) (hd : 0 < d) (hd3 : d ≤ 3)
    (hab : a*b%4 ≠ 0) (hq : q.Prime) (h2 : 2 < q) (h179 : q < 179)
    (co : p.Coprime q) (hdiv : q ∣ a*b) :
    ∃ v : ℕ, ∃ L : Fin q,
      (q,d,a*b%4,v,L.val) ∈ (
    [(3,1,3,30583,0), (31,1,3,56797,11), (79,1,3,30583,33),
     (83,1,2,20063,53), (101,1,3,48059,16), (101,1,3,48059,76),
     (101,1,3,56797,17), (101,1,3,56797,77), (101,1,3,30583,19),
     (101,1,3,30583,79), (107,1,3,56797,93), (107,1,3,30583,91),
     (109,1,3,30583,20), (127,1,3,48059,54), (127,1,3,56797,51),
     (127,1,3,56797,55), (127,1,3,30583,53), (137,1,2,23327,119),
     (137,1,2,44431,120), (137,1,2,54983,121), (137,1,3,48059,98),
     (137,1,3,56797,99), (137,1,3,30583,101), (149,1,3,56797,100)] : List (ℕ × ℕ × ℕ × ℕ × ℕ)) ∧
        ∀ s x y : ℕ, a*x^2+b*y^2 = p*s+l →
          Nat.testBit v (s%16) = true ∧
          ∃ j : Fin q, (L.val+s)%q = ((q-d%q)*j.val^2)%q := by
  obtain ⟨r,hr,h1,hc,hv⟩ := selects_row hu ho hl hd hd3 hab
  have hsmall : r.2.2 < 2^16 := by
    have tab : ∀ u ∈ (
    [(1,1,10087), (1,1,14651), (1,1,40093), (1,1,6971), (1,1,36253),
     (1,1,25447), (1,2,14717), (1,2,20063), (1,2,42799), (1,2,54167),
     (1,2,59851), (1,2,62693), (1,2,12199), (1,2,45557), (1,2,27773),
     (1,2,23327), (1,2,44431), (1,2,54983), (1,2,8027), (1,2,36781),
     (1,2,25579), (1,3,48059), (1,3,56797), (1,3,30583), (2,1,25459),
     (2,1,13879), (2,1,7067), (2,1,10087), (2,1,37811), (2,1,14651),
     (2,3,48059), (2,3,30583), (3,2,10159), (3,2,37847), (3,3,30583)] : List (ℕ × ℕ × ℕ)), u.2.2 < 2^16 := by decide +kernel
    exact tab r hr
  obtain ⟨m,hm,hq'⟩ := prime_factor_menu ⟨q,h179⟩ hq h2
  change m.1 = q at hq'
  have tab := ramified_table m hm r hr
  rw [hq',h1,hc] at tab
  obtain ⟨hw,hs,ht⟩ := tab
  obtain ⟨L,hL⟩ := ramified_shifts hu hq h2 co hdiv
  let w := if d = 1 then m.2.1 else if d = 2 then m.2.2.1 else m.2.2.2
  let f := 2^512-1
  let mask := r.2.2 * (f / 65535) &&& ((w*((2^(q*(512/q+2))-1)/(2^q-1))) >>> L.val)
  have hmask : (List.range 23).foldr (fun z u => u ||| (mask <<< (d*z^2))) 0 &&& f = f := by
    apply binary_cover hu hl hd
    intro s x y hss hxy
    obtain ⟨j,hj⟩ := hL s x y hxy
    unfold mask
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    constructor
    · have hrt := test_repeat (i := s) (n := 32) (by decide : 0 < 16) hsmall (by omega)
      rw [show 16*32=512 by decide,show 2^16-1=65535 by decide] at hrt
      exact hrt.trans (hv s x y hxy)
    · have hcnt : L.val+s < q*(512/q+2) := by
        have := Nat.div_add_mod 512 q
        have := Nat.mod_lt 512 hq.pos
        rw [mul_add]
        omega
      exact (test_repeat hq.pos hw hcnt).trans (by rw [hj];exact hs j)
  have hquick := quick_sixteen hd hmask
  exact ⟨r.2.2,L,ht L hquick.1 hquick.2 hmask,
    fun s x y he => ⟨hv s x y he,hL s x y he⟩⟩

theorem small_factor_filter {p l a b d q : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : p.Prime) (h11 : 11 ≤ p) (hl : l < p) (hd : 0 < d) (hd3 : d ≤ 3)
    (hsf : Squarefree (a*b*(p*d))) (hq : q.Prime) (h2 : 2 < q) (h179 : q < 179)
    (hdv : q ∣ a*b) :
    d = 1 ∧ (a*b%4 = 2 ∧ q ∈ ([83,137] : List ℕ) ∨
      a*b%4 = 3 ∧ q ∈ ([3,31,79,101,107,109,127,137,149] : List ℕ)) ∧
    (q ∈ ([31,79,83,127] : List ℕ) → a*b%3 ≠ 1) ∧
    (q = 107 → a*b%5 ≠ 2) := by
  obtain ⟨cop,habsf,_⟩ := Nat.squarefree_mul_iff.mp hsf
  have h4 : a*b%4 ≠ 0 := fun h =>
    Nat.squarefree_iff_prime_squarefree.mp habsf 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by
    rintro rfl
    exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp cop.symm).1) hdv)
  obtain ⟨v,L,hm,hr⟩ := ramified_list hu (hp.odd_of_ne_two (by omega)) hl hd hd3 h4 hq h2 h179 hc hdv
  have tab : ∀ e ∈ (
    [(3,1,3,30583,0), (31,1,3,56797,11), (79,1,3,30583,33),
     (83,1,2,20063,53), (101,1,3,48059,16), (101,1,3,48059,76),
     (101,1,3,56797,17), (101,1,3,56797,77), (101,1,3,30583,19),
     (101,1,3,30583,79), (107,1,3,56797,93), (107,1,3,30583,91),
     (109,1,3,30583,20), (127,1,3,48059,54), (127,1,3,56797,51),
     (127,1,3,56797,55), (127,1,3,30583,53), (137,1,2,23327,119),
     (137,1,2,44431,120), (137,1,2,54983,121), (137,1,3,48059,98),
     (137,1,3,56797,99), (137,1,3,30583,101), (149,1,3,56797,100)] : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      e.2.1 = 1 ∧ (e.2.2.1 = 2 ∧ e.1 ∈ ([83,137] : List ℕ) ∨
      e.2.2.1 = 3 ∧ e.1 ∈ ([3,31,79,101,107,109,127,137,149] : List ℕ)) := by decide +kernel
  obtain ⟨hd1,h4'⟩ := tab _ hm
  change d = 1 at hd1
  refine ⟨hd1,h4',?_⟩
  suffices ¬ ((q ∈ ([31,79,83,127] : List ℕ) ∧ a*b%3 = 1) ∨ (q = 107 ∧ a*b%5 = 2)) by
    exact ⟨fun h e => this (Or.inl ⟨h,e⟩),fun h e => this (Or.inr ⟨h,e⟩)⟩
  intro h
  have mem : q ∈ ([31,79,83,127,107] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  obtain ⟨_,ht⟩ := inert_test _ hm mem
  let m : ℕ := if q = 107 then 5 else 3
  have hmp : m.Prime := by unfold m; split <;> decide
  have cop' : p.Coprime m := (Nat.coprime_primes hp hmp).mpr (by unfold m;split <;> omega)
  have hj : jacobiSym (-((a : ℤ)*b)) m = -1 := by
    rw [← Nat.cast_mul]
    rcases h with ⟨hq',h3⟩|⟨h107,h5⟩
    · have hn : q ≠ 107 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq'
        omega
      rw [show m = 3 by exact if_neg hn]
      rw [jacobiSym.mod_left' (a₂ := -1) (by omega)]
      decide +kernel
    · rw [show m = 5 by exact if_pos h107]
      rw [jacobiSym.mod_left' (a₂ := -2) (by omega)]
      decide +kernel
  obtain ⟨u,_,hh⟩ := inert_filter (l:=l) hmp cop' hj
  obtain ⟨t,ht'⟩ := ht u
  obtain ⟨s,x,y,z,he,hxy⟩ := shifted_rep hu hp.pos hl t.val
  rw [hd1,one_mul] at he
  have hz : z < 8 := by
    have := t.isLt
    nlinarith
  obtain ⟨hv,hj'⟩ := hr s x y hxy
  rw [hd1] at hj'
  have H := ht' ⟨z,hz⟩ (show z^2 ≤ t.val by omega)
  simp only [show t.val-z^2=s by omega] at H
  exact H hv (hh s x y hxy) hj'

-- 11. At product two the dyadic test pins down d and p mod 8.

set_option maxHeartbeats 1200000 in
theorem two_coefficient {p l d : ℕ} (hu : IsUniversal p l 1 2 (p*d))
    (ho : Odd p) (hl : l < p) (hd : 0 < d) (hd3 : d ≤ 3) :
    d = 1 ∧ (p%8 = 5 ∨ p%8 = 7) := by
  have tab : ∀ c r : ZMod 16, c.val%2=1 → ∀ e : Fin 3,
      ((∀ t : Fin 16, ∃ z : Fin 4, (e.val+1)*z.val^2 ≤ t.val ∧
        ∃ x y : Fin 4, (x.val : ZMod 16)^2+2*(y.val : ZMod 16)^2 =
          c*↑(t.val-(e.val+1)*z.val^2 : ℕ)+r) →
        e.val+1=1 ∧ (c.val%8=5 ∨ c.val%8=7)) := by
    decide +kernel
  have ho' : (p : ZMod 16).val%2=1 := by
    rw [ZMod.val_natCast]
    obtain ⟨i,hi⟩ := ho
    omega
  have h := tab p l ho' ⟨d-1,by omega⟩
  simp only [show d-1+1=d by omega, ZMod.val_natCast] at h
  suffices d=1 ∧ (p%16%8=5 ∨ p%16%8=7) by omega
  apply h
  intro t
  obtain ⟨s,x,y,z,he,hxy⟩ := shifted_rep hu (by omega) hl t.val
  have hz : z < 4 := by
    have := Nat.le_mul_of_pos_left (z^2) hd
    have ht := t.isLt
    nlinarith
  obtain ⟨u,hu'⟩ := reduce_square x
  obtain ⟨v,hv⟩ := reduce_square y
  refine ⟨⟨z,hz⟩,by change d*z^2 ≤ t.val; omega,u,v,?_⟩
  simp only [hu',hv,show t.val-d*z^2=s by omega]
  have g := congrArg (Nat.castRingHom (ZMod 16)) hxy
  simpa using g

theorem small_classification {p l a b d : ℕ} (hu : IsUniversal p l a b (p*d))
    (hp : p.Prime) (h11 : 11 ≤ p) (hl : l < p) (hd : 0 < d) (hd3 : d ≤ 3)
    (ha : 0 < a) (hab : a ≤ b) (hsf : Squarefree (a*b*(p*d))) :
    (a=1 ∧ b=2 ∧ d=1 ∧ (p%8=5 ∨ p%8=7)) ∨ 179 ≤ a*b := by
  by_cases h179 : 179 ≤ a*b
  · exact Or.inr h179
  left
  have hs : a*b ≤ 3 := by
    by_contra! h3
    have hf := (Nat.squarefree_mul_iff.mp hsf).2.1
    have h4 : a*b%4 ≠ 0 := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp hf 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr h)
    have h9 : a*b%9 ≠ 0 := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp hf 3 Nat.prime_three (Nat.dvd_iff_mod_eq_zero.mpr h)
    obtain ⟨q,hq,h2,hdv,ht⟩ := factor_test ⟨a*b,by omega⟩ h3 h4 h9
    obtain ⟨_,hmenu,hr,hr'⟩ := small_factor_filter hu hp h11 hl hd hd3 hsf hq h2 q.isLt hdv
    rcases ht with h | ⟨hm,he⟩ | ⟨hm,he⟩
    · exact h hmenu
    · exact hr hm he
    · exact hr' hm he
  have ha1 : a = 1 := by
    by_contra hn
    have : 2 ≤ a := by omega
    nlinarith
  subst a
  rw [one_mul] at hs
  have hb : 1 ≤ b := by omega
  interval_cases b
  · exact (no_one_one hp (by omega) hl hd hu).elim
  · exact ⟨rfl,rfl,two_coefficient hu (hp.odd_of_ne_two (by omega)) hl hd hd3⟩
  · exact (no_one_three hp (by omega) hl hd hu).elim

-- 12. Two eliminated ranks, for use in the converse.

theorem rank_three_closed : OMA.R_arxiv_1906_02538_c2_R1.H3 := by
  unfold OMA.R_arxiv_1906_02538_c2_R1.H3
  refine (Set.finite_empty.subset ?_)
  rintro p ⟨hp,h7,l,a,b,c,_,hl,ha,hal,hab,_,hbc,hn,hc,_,_,_,_,hu⟩
  have hpa : ¬p ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  exact ((forced_prime hu hp (hp.odd_of_ne_two (by omega)) ha (by omega) (by omega)).elim
    hpa (fun he => he.elim hn hc)).elim

theorem rank_one_closed : OMA.R_arxiv_1906_02538_c2_R1.H1 := by
  unfold OMA.R_arxiv_1906_02538_c2_R1.H1
  refine (Set.finite_Iio 11).subset ?_
  rintro p ⟨hp,_,l,a,c,u,hl0,hl,ha,_,hc,_,_,_,hu⟩
  show p < 11
  by_contra! hn
  exact rank_one_ordered (d := 1) (by simpa using hu) hp hn hl0 hl ha (by decide) hc

theorem converse (h : OMA.R_arxiv_1906_02538_c2_R1.H2) : H1 ∧ H2 := by
  have hf := (OMA.R_arxiv_1906_02538_c2_R1.main rank_one_closed h rank_three_closed).image Prod.fst
  unfold H1 H2
  constructor
  · refine hf.subset ?_
    rintro p ⟨hp,_,_,l,hl0,hl,hu⟩
    exact ⟨(p,l),⟨hp,hl0,hl,1,2,p,by decide,by decide,hp.pos,hu⟩,rfl⟩
  · refine hf.subset ?_
    rintro p ⟨hp,_,l,a,b,d,hl0,hl,ha,_,hab,_,hd,_,_,_,_,_,_,hu⟩
    exact ⟨(p,l),⟨hp,hl0,hl,a,b,p*d,ha,by omega,Nat.mul_pos hp.pos hd,hu⟩,rfl⟩

theorem main : H1 → H2 → OMA.R_arxiv_1906_02538_c2_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_arxiv_1906_02538_c2_R1.H2
  refine ((Set.finite_Iio 11).union (h1.union h2)).subset ?_
  rintro p ⟨hp,_,l,u,v,w,hl0,hl,hu,_,huv,_,hvw,_,_,_,_,_,_,h⟩
  by_cases h11 : 11 ≤ p
  · right
    obtain ⟨a,b,d,ha,hab,hd,hal,hb,hd3,hsf,hj,hsize,he⟩ :=
      normalized_form hp h11 hl0 hl ⟨u,v,w,hu,by omega,by omega,h⟩
    rcases small_classification he hp h11 hl hd hd3 ha hab hsf with
        ⟨rfl,rfl,rfl,h8⟩ | h179
    · exact Or.inl ⟨hp,h11,h8,l,hl0,hl,by simpa using he⟩
    · exact Or.inr ⟨hp,h11,l,a,b,d,hl0,hl,ha,hal,hab,hb,hd,hd3,hsf,hj,h179,hsize,
        fun _ => small_factor_filter he hp h11 hl hd hd3 hsf,he⟩
  · exact Or.inl (show p < 11 by omega)

end OMA.R_arxiv_1906_02538_c2_R1_H2_R1
