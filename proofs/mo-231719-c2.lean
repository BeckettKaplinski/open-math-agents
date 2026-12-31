import OMAStatements.S_mo_231719_c2

open OMA.S_mo_231719_c2

private theorem quartic_center (w a b A B : ℂ) :
    ∃ u s p q : ℂ, ∀ z : ℂ,
      w * ((a*z+b)^4 + A*(a*z+b)^2 + B) =
      u * ((z+s)^4 + p*(z+s)^2) + q := by
  by_cases ha : a = 0
  · refine ⟨0, 0, 0, w * (b^4 + A*b^2 + B), ?_⟩
    intro z
    simp [ha]
  · refine ⟨w*a^4, b/a, A/a^2, w*B, ?_⟩
    intro z
    have he : a*z+b = a*(z+b/a) := by
      field_simp
      <;> ring
    rw [he]
    field_simp
    <;> ring

private theorem quartic_sum (w v a d b e A C B F : ℂ) :
    ¬ ∀ z : ℂ, z - 1/2 =
      w * ((a*z+b)^4 + A*(a*z+b)^2 + B) +
      v * ((d*z+e)^4 + C*(d*z+e)^2 + F) := by
  obtain ⟨u,s,p,q,hu⟩ := quartic_center w a b A B
  obtain ⟨x,t,r,l,hx⟩ := quartic_center v d e C F
  intro h
  simp only [hu, hx] at h
  have hfour : 24 * (u + x) = 0 := by
    linear_combination -(h 2) + 4*(h 1) - 6*(h 0) + 4*(h (-1)) - (h (-2))
  have hthree : 48 * (u*s + x*t) = 0 := by
    linear_combination -(h 2) + (h (-2)) + 2*(h 1) - 2*(h (-1))
  have hux : u + x = 0 := (mul_eq_zero.mp hfour).resolve_left (by norm_num)
  have hst : u*s + x*t = 0 := (mul_eq_zero.mp hthree).resolve_left (by norm_num)
  have he : x = -u := by linear_combination hux
  subst x
  by_cases hz : u = 0
  · simp only [hz, neg_zero, zero_mul, zero_add] at h
    have hf : (1 : ℂ) = 0 := by linear_combination h 1 - h 0
    norm_num at hf
  · have hh : u*(s-t) = 0 := by linear_combination hst
    have ht : s = t := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hz)
    subst t
    have hf : (2 : ℂ) = 0 := by linear_combination h (-s+1) - h (-s-1)
    norm_num at hf

private theorem moments (k : ℕ) (z : ℂ) :
    H 2 k 1 z = z - 1/2 ∧
    H 2 k 4 z = (z-1/2)^4 +
      (-12 * D 2 k 2) * (z-1/2)^2 +
      (24 * D 2 k 2 ^ 2 - 24 * D 2 k 4) := by
  have d1 : D 2 k 1 = 0 := by norm_num [D]
  have d3 : D 2 k 3 = 0 := by norm_num [D]
  have h0 : H 2 k 0 z = 1 := by rw [H]; simp
  have h1 : H 2 k 1 z = z - 1/2 := by
    rw [H]
    norm_num [Fin.sum_univ_succ, d1]
  have h2 : H 2 k 2 z = (z-1/2)^2 - 2 * D 2 k 2 := by
    rw [H]
    norm_num [Fin.sum_univ_succ, Nat.choose, d1, h0]
  refine ⟨h1, ?_⟩
  rw [H]
  norm_num [Fin.sum_univ_succ, Nat.choose, d1, d3, h0, h2]
  <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231719_c2.main) := by
  intro h
  have no (k l : ℕ) (f a b c : ℕ → ℂ)
      (hh : ∀ z : ℂ, H 2 0 1 z =
        f 4 * (c 0 * H 2 k 4 (a 0*z+b 0) + c 1 * H 2 l 4 (a 1*z+b 1))) :
      False := by
    apply quartic_sum (f 4*c 0) (f 4*c 1) (a 0) (a 1) (b 0-1/2) (b 1-1/2)
      (-12 * D 2 k 2) (-12 * D 2 l 2)
      (24 * D 2 k 2 ^ 2 - 24 * D 2 k 4) (24 * D 2 l 2 ^ 2 - 24 * D 2 l 4)
    intro z
    specialize hh z
    rw [(moments 0 z).1, (moments k _).2, (moments l _).2] at hh
    linear_combination hh
  rcases h 2 (by norm_num) 3 (by norm_num) with ⟨f,a,b,c,hf⟩ | ⟨k,_,f,a,b,c,hf⟩
  · apply no 0 1 f a b c
    intro z
    simpa [Finset.sum_range_succ, add_comm] using hf 4 (by norm_num) z
  · apply no k k f a b c
    intro z
    simpa [Finset.sum_range_succ, add_comm] using hf 4 (by norm_num) z
