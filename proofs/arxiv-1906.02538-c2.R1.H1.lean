import OMAReductions.R_arxiv_1906_02538_c2_R1

-- Hejda and Kala, arXiv:1906.02538, Conjecture 2. Rank one of R1 by @para1lel.
-- Mathematical argument and Lean: Astra (OpenAI Codex). Computing: @JohnnyHBomb.
--
-- For p at least 11 and l = a*u^2 < p, a representation at index t up to 5
-- has first coordinate x congruent to u or -u mod p. The second alternative
-- cannot have x+u at least p, except for p=11, a=1, u=3 and t above 3.
-- Thus the indices 1,2,3 must all be represented by the binary part after
-- dividing by p. This forces the pair of coefficients 1 and 2. Their
-- binary form misses 5, and in the exceptional case the ternary misses
-- the progression term 119 at index 10. Hence the prime set in H1 is
-- contained in the interval below 11.

namespace Astra.ProgressionRankOne

open OMA.S_arxiv_1906_02538_c2

theorem nat_rep {p l a b c : ℕ} (hu : IsUniversal p l a b c) (t : ℕ) :
    ∃ x y z : ℕ, a*x^2 + b*y^2 + c*z^2 = p*t + l := by
  obtain ⟨x,y,z,h⟩ := hu t
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast
  simpa only [sq_abs] using h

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

theorem rank_one_closed : OMA.R_arxiv_1906_02538_c2_R1.H1 := by
  unfold OMA.R_arxiv_1906_02538_c2_R1.H1
  refine (Set.finite_Iio 11).subset ?_
  rintro p ⟨hp,_,l,a,c,u,hl0,hl,ha,_,hc,_,_,_,hu⟩
  show p < 11
  by_contra! hn
  exact rank_one_ordered (d := 1) (by simpa using hu) hp hn hl0 hl ha (by decide) hc

end Astra.ProgressionRankOne

theorem OMA.solution : OMA.R_arxiv_1906_02538_c2_R1.H1 := by
  exact Astra.ProgressionRankOne.rank_one_closed
