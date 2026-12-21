import OMAReductions.R_oeis_a159082_R3

-- Credit: @para1lel
/-!
Use the norm x² + 35y², since 5040 = 35 · 12². A reduced basis
provides a short vector for the congruence 12x + m²y = 0 (mod q).
Cubing this vector and multiplying by m² + 12√(-35) produces a
multiple of q³ whose quotient has very small norm.
-/
namespace A159082Cube

private theorem short {q a : ℤ} (hq : 0 < q) (cop : IsCoprime q 12)
    (eq : a^2+5040=q^3) :
    ∃ x y r : ℤ, q ∣ 12*x+a*y ∧ x^2+35*y^2=q*r ∧ 0 < r ∧ r ≤ 6 := by
  -- Minimize the first norm over bases of determinant q.
  let P := fun n : ℤ => ∃ x y z w : ℤ,
    q ∣ 12*x+a*y ∧ q ∣ 12*z+a*w ∧ x*w-y*z=q ∧ x^2+35*y^2=n
  have init : P (q^2) := by
    obtain ⟨b,c,h⟩ := cop
    refine ⟨q,0,-a*c,1,⟨12,by ring⟩,⟨a*b,?_⟩,by ring,by ring⟩
    linear_combination -a * h
  have lower : ∀ n, P n → 0 ≤ n := by
    rintro n ⟨x,y,z,w,_,_,_,rfl⟩
    positivity
  obtain ⟨n,⟨x,y,z,w,hx,hz,det,hn⟩,least⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨0,lower⟩ ⟨_,init⟩
  have pos : 0 < n := by
    by_contra! hn'
    have h1 : x = 0 := by nlinarith [sq_nonneg y]
    have h2 : y = 0 := by nlinarith [sq_nonneg x]
    rw [h1,h2] at det
    linarith
  -- Subtract the nearest multiple of the first vector from the second.
  let b := x*z+35*y*w
  let t := (2*b+n)/(2*n)
  let u := z-t*x
  let v := w-t*y
  have red : (2*(x*u+35*y*v))^2 ≤ n^2 := by
    have e : 2*(x*u+35*y*v) = (2*b+n) % (2*n) - n := by
      have h : (2*b+n) % (2*n) + 2*n*t = 2*b+n := Int.emod_add_mul_ediv _ _
      dsimp [u,v,b]
      dsimp [b] at h
      linear_combination -h - 2*t*hn
    rw [e]
    have ha := Int.emod_nonneg (2*b+n) (show 2*n ≠ 0 by omega)
    have hb := Int.emod_lt_of_pos (2*b+n) (show 0 < 2*n by omega)
    exact sq_le_sq' (by omega) (by omega)
  have det' : x*v-y*u=q := by
    dsimp [u,v]
    linear_combination det
  have hmin : n ≤ u^2+35*v^2 := by
    refine least _ ⟨u,v,-x,-y,?_,?_,?_,rfl⟩
    · rw [show 12*u+a*v = (12*z+a*w) - t*(12*x+a*y) by dsimp [u,v]; ring]
      exact dvd_sub hz (dvd_mul_of_dvd_right hx t)
    · rw [show 12*(-x)+a*(-y) = -(12*x+a*y) by ring]
      exact dvd_neg.mpr hx
    · linear_combination det'
  have ident : 4*n*(u^2+35*v^2) = (2*(x*u+35*y*v))^2 + 140*q^2 := by
    rw [← hn,← det']
    ring
  have sub : n < 7*q := by
    by_contra! h
    have big := pow_le_pow_left₀ (show (0:ℤ) ≤ 7*q by omega) h 2
    nlinarith only [ident,red,big,mul_le_mul_of_nonneg_left hmin pos.le,pow_pos hq 2]
  have dv : q ∣ n := by
    apply cop.pow_right (n := 2) |>.dvd_of_dvd_mul_left
    rw [← hn,show 12^2*(x^2+35*y^2) = (12*x+a*y)*(12*x-a*y)+q^3*y^2 by
      rw [← eq]; ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 3 ≠ 0)) _)
  obtain ⟨r,er⟩ := dv
  have hr : r ≤ 6 := by
    by_contra! hr
    have := mul_le_mul_of_nonneg_left (show (7:ℤ) ≤ r by omega) hq.le
    nlinarith
  have hqr : 0 < q*r := er ▸ pos
  exact ⟨x,y,r,hx,hn.trans er,pos_of_mul_pos_right hqr hq.le,hr⟩

private theorem tiny {r c d : ℤ} (hr : 0 < r) (hr' : r ≤ 6)
    (e : c^2 + 35*d^2 = r^3) : d = 0 ∧ ¬ (3:ℤ) ∣ c := by
  have bd : c^2 + 35*d^2 ≤ 6^3 := e.le.trans (pow_le_pow_left₀ hr.le hr' _)
  have hc : c.natAbs < 15 := by
    have : |c| < 15 := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg d]
    rw [abs_lt] at this
    omega
  have hd : d.natAbs < 3 := by
    have : |d| < 3 := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg c]
    rw [abs_lt] at this
    omega
  have check : ∀ i : Fin 7, ∀ j : Fin 15, ∀ k : Fin 3,
      0 < i.val → j.val^2 + 35*k.val^2 = i.val^3 → k.val = 0 ∧ j.val%3 ≠ 0 := by decide +kernel
  have h : d.natAbs = 0 ∧ c.natAbs%3 ≠ 0 := by
    apply check ⟨r.natAbs,by omega⟩ ⟨c.natAbs,hc⟩ ⟨d.natAbs,hd⟩ (by change 0 < r.natAbs; omega)
    change c.natAbs^2 + 35*d.natAbs^2 = r.natAbs^3
    zify
    simpa [sq_abs,abs_of_pos hr] using e
  omega

private theorem cube {q a x y r : ℤ} (hq : 0 < q) (cop : IsCoprime q 12)
    (eq : a^2+5040=q^3) (hx : q ∣ 12*x+a*y) (hn : x^2+35*y^2=q*r)
    (hr : 0 < r) (hr' : r ≤ 6) :
    False := by
  -- A and B are the coordinates of the cube. Clear 12³ in the divisibility tests.
  let A := x^3-105*x*y^2
  let B := y*(3*x^2-35*y^2)
  obtain ⟨t,ht⟩ := hx
  have dc : q^3 ∣ a*A-420*B := by
    apply cop.pow (m := 3) (n := 3) |>.dvd_of_dvd_mul_left
    refine ⟨a*t^3-3*q^2*t^2*y+3*q*t*y^2*a-y^3*(a^2-5040),?_⟩
    calc
      _ = a*(12*x+a*y)^3 + (a^2+5040)*
          (-3*(12*x+a*y)^2*y+3*(12*x+a*y)*y^2*a-y^3*(a^2-5040)) := by
            dsimp [A,B]; ring
      _ = _ := by rw [ht,eq]; ring
  have dd : q^3 ∣ 12*A+a*B := by
    apply cop.pow (m := 3) (n := 3) |>.dvd_of_dvd_mul_left
    refine ⟨12*t^3-36*q*t*y^2+24*a*y^3,?_⟩
    calc
      _ = 12*(12*x+a*y)^3 + (a^2+5040)*(-36*(12*x+a*y)*y^2+24*a*y^3) := by
          dsimp [A,B]; ring
      _ = _ := by rw [ht,eq]; ring
  obtain ⟨c,hc⟩ := dc
  obtain ⟨d,hd⟩ := dd
  have e : c^2+35*d^2 = r^3 := by
    apply mul_left_cancel₀ (show q^6 ≠ 0 by positivity)
    calc
      _ = (q^3*c)^2 + 35*(q^3*d)^2 := by ring
      _ = (a^2+5040)*(x^2+35*y^2)^3 := by
          rw [← hc,← hd]; dsimp [A,B]; ring
      _ = _ := by rw [eq,hn]; ring
  obtain ⟨z,hnc⟩ := tiny hr hr' e
  rw [z] at hd
  have hB : B = -12*c := by
    apply mul_left_cancel₀ (show q^3 ≠ 0 by positivity)
    linear_combination -12*hc + a*hd - B*eq
  -- As B is divisible by 3, y is divisible by 3. Hence 9 divides B,
  -- contradicting the possible real coordinates of the quotient.
  dsimp [B] at hB
  have hy : (3:ℤ) ∣ y := by
    apply (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow (n := 3)
    exact ⟨12*y^3-y*x^2-4*c,by linarith only [hB]⟩
  obtain ⟨v,rfl⟩ := hy
  exact hnc ⟨-v*x^2+105*v^3-c,by linarith only [hB]⟩
end A159082Cube

theorem OMA.solution : OMA.R_oeis_a159082_R3.H3 := by
  refine (Set.finite_empty.subset ?_)
  rintro m ⟨q,hq,e⟩
  have h : 12 < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have h' : (12 : ℤ) < q := by exact_mod_cast h
  have heq : ((m : ℤ)^2)^2+5040 = (q : ℤ)^3 := by
    rw [← pow_mul]
    norm_num
    exact_mod_cast e
  have hp := Nat.prime_iff_prime_int.mp hq
  have cop : IsCoprime (q:ℤ) 12 :=
    hp.coprime_iff_not_dvd.mpr fun u => (not_le.mpr h') (Int.le_of_dvd (by decide) u)
  have hq0 : (0:ℤ) < q := by omega
  obtain ⟨x,y,r,hx,er,hr,hr'⟩ := A159082Cube.short hq0 cop heq
  exact (A159082Cube.cube hq0 cop heq hx er hr hr').elim
