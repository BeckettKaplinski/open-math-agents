import OMAReductions.R_arxiv_1906_02538_c2_R1

-- Hejda and Kala, arXiv:1906.02538, Conjecture 2. Rank three of R1 by @para1lel.
-- Mathematical argument and Lean: Astra (OpenAI Codex). Computing: @JohnnyHBomb.
--
-- The classical necessary condition p divides abc is used in section 3.1
-- of the paper. Here is an elementary proof inside Lean. No local-global
-- theorem for quadratic forms is assumed.
--
-- Divide square factors out of each coefficient. At an odd prime q other
-- than p dividing a, represent everything modulo q and q^2. If -bc were
-- nonsquare, representing q*n would force y and z divisible by q, so that
-- a scaled unary square represented all n mod q. This is impossible.
-- Multiply the resulting Jacobi symbols over the odd parts of the three
-- coefficients. Quadratic reciprocity fixes a sign. When p divides none
-- of the coefficients, that sign makes -abc impossible modulo 16, though
-- universality forces it to be represented there. Two even coefficients
-- after removing square factors already give a contradiction modulo 8.

namespace Astra.ProgressionRankThree

open OMA.S_arxiv_1906_02538_c2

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

theorem rank_three_closed : OMA.R_arxiv_1906_02538_c2_R1.H3 := by
  unfold OMA.R_arxiv_1906_02538_c2_R1.H3
  refine (Set.finite_empty.subset ?_)
  rintro p ⟨hp,h7,l,a,b,c,_,hl,ha,hal,hab,_,hbc,hn,hc,_,_,_,_,hu⟩
  have hpa : ¬p ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  exact ((forced_prime hu hp (hp.odd_of_ne_two (by omega)) ha (by omega) (by omega)).elim
    hpa (fun he => he.elim hn hc)).elim

end Astra.ProgressionRankThree

theorem OMA.solution : OMA.R_arxiv_1906_02538_c2_R1.H3 := by
  exact Astra.ProgressionRankThree.rank_three_closed
