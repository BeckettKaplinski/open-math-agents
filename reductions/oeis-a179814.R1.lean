import OMAStatements.S_oeis_a179814

-- Credit: @djinyus
-- Source: https://oeis.org/A179814
-- Cubic descent: Bennett and Ghadermarzi, sections 2 and 3 of
-- https://arxiv.org/abs/1311.7077. The quintic substitution below
-- uses the additional constraint that the Hessian represents x^5.

namespace OMA.R_oeis_a179814_R1

/- The determinant split is at the range of the published Mordell
tables. H1 asks for a filter on the integral points in that range.
H2 is a finite family of homogeneous degree-15 equations, with the
variables i,j still unbounded. Both parts remain hypotheses. -/

/-- Small distances. Only points with first coordinate a fifth power
at least 1024^5 matter. -/
def H1 : Prop :=
  ∀ d X Y : ℤ, 0 < d → d ≤ 10000000 → Y^2+d = X^3 →
    ∀ x : ℤ, 1024 ≤ x → X ≠ x^5

/-- Larger distances. The two reduced forms have equal determinant D.
For each determinant there are finitely many forms (4*D ≥ 3*A^2
and likewise for R). The bounds on a,b with a nonzero determine
finitely many cubics via the Hessian equations. The positive definite
seed equation bounds m,n. Only the last two variables vary freely. -/
def H2 : Prop :=
  ∀ A B C a b c e : ℤ,
    0 < A → -A ≤ 2*B → 2*B ≤ A → A ≤ C →
    A < 6330000 → C ≤ 1000000000 →
    let D := A*C-B^2
    10000000 < D → D < 30037885135088 →
    A=b^2-a*c → 2*B=b*c-a*e → C=c^2-b*e →
    a ≠ 0 → a^2 ≤ 2910^2 → b^2 ≤ 4000^2 →
    let F := fun m n => a*m^3+3*b*m^2*n+3*c*m*n^2+e*n^3
    (∀ i j : ℤ, IsCoprime i j → F i j ≠ 0) →
    ∀ R S T : ℤ, 0 < R → -R ≤ 2*S → 2*S ≤ R → R ≤ T →
    R*T-S^2 = D →
    ∀ m n : ℤ, A*m^2+2*B*m*n+C*n^2=R^5 →
    ∀ i j : ℤ, IsCoprime i j → 1024 ≤ R*i^2+2*S*i*j+T*j^2 →
    let t := R*i+S*j
    let U := t^5-10*D*t^3*j^2+5*D^2*t*j^4
    let V := 5*t^4*j-10*D*t^2*j^3+D^2*j^5
    let P := U*m-V*(B*m+C*n)
    let Q := U*n+V*(A*m+B*n)
    R^5 ∣ P → R^5 ∣ Q → F P Q ≠ R^15

-- Credit: @MonMothma1ABY (adapted for exponent 15)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/oeis-a179790.R1.lean#L54-L239 (via LTS Wiki)
-- Exclude a rational linear factor once the finite prefix has been checked.
lemma no_root (t y : ℤ) (ht : 1125899906842624 ≤ t)
    (hpos : 0 < t^3-y^2) (hsmall : t^3-y^2 < 30037885135088)
    (z : ℤ) : z^3-3*t*z-2*y ≠ 0 := by
  intro he
  have hid : 4*(t^3-y^2) = (4*t-z^2)*(z^2-t)^2 := by
    linear_combination (z^3-3*t*z+2*y) * he
  have hn : (z^2-t)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hid
    omega
  have h1 : 1 ≤ (z^2-t)^2 := by have := sq_nonneg (z^2-t); omega
  have h2 : 1 ≤ 4*t-z^2 := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show 4*t-z^2 ≤ 0 by omega) (sq_nonneg (z^2-t))
    omega
  by_cases h : z^2 ≤ 2*t
  · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*t-z^2 by omega)
    omega
  · have hh : 1125899906842624 ≤ z^2-t := by omega
    have : (1125899906842624:ℤ)^2 ≤ (z^2-t)^2 := by gcongr
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (z^2-t))
    linarith

lemma no_coprime_zero (t y : ℤ) (ht : 1125899906842624 ≤ t)
    (hpos : 0 < t^3-y^2) (hsmall : t^3-y^2 < 30037885135088)
    (u v : ℤ) (h : IsCoprime u v) :
    u^3-3*t*u*v^2-2*y*v^3 ≠ 0 := by
  intro he
  obtain ⟨r,s,hrs⟩ := h
  have hv : v ∣ 1 := by
    refine ⟨r^3*(3*t*u*v+2*y*v^2) + 3*(r*u)^2*s+3*r*u*s^2*v+s^3*v^2, ?_⟩
    calc
      (1:ℤ) = (r*u+s*v)^3 := by rw [hrs]; norm_num
      _ = _ := by linear_combination r^3 * he
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hv) with rfl|rfl
  · apply no_root t y ht hpos hsmall u
    simpa using he
  · apply no_root t y ht hpos hsmall (-u)
    linear_combination -he

-- Minimize on extendible columns, then center the other column modulo it.
lemma reduce_form (t y l : ℤ) (ht : 0 < t) (hpos : 0 < t*l-y^2) :
    ∃ u v r s : ℤ, u*s-v*r = 1 ∧
    let A := t*u^2+2*y*u*v+l*v^2
    let B := t*u*r+y*(u*s+v*r)+l*v*s
    let C := t*r^2+2*y*r*s+l*s^2
    0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C := by
  let Q (a b : ℤ) := t*a^2 + 2*y*a*b + l*b^2
  have qp (a b c e : ℤ) (hd : a*e-b*c = 1) : 0 < Q a b := by
    have hid : t * Q a b = (t*a+y*b)^2+(t*l-y^2)*b^2 := by unfold Q; ring
    have hq : 0 < t * Q a b := by
      rw [hid]
      by_cases hb : b = 0
      · have ha : a ≠ 0 := by intro h; simp [h,hb] at hd
        simp only [hb, mul_zero, add_zero]
        positivity
      · positivity
    exact pos_of_mul_pos_right hq ht.le
  let P (n : ℕ) := ∃ u v r s : ℤ, u*s-v*r=1 ∧ Q u v = n
  have hex : ∃ n, P n := by
    refine ⟨t.toNat, 1, 0, 0, 1, by norm_num, ?_⟩
    simp [Q, Int.toNat_of_nonneg ht.le]
  classical
  obtain ⟨u,v,r,s,det,heq⟩ := Nat.find_spec hex
  have minimal (a b c e : ℤ) (hd : a*e-b*c=1) : Q u v ≤ Q a b := by
    have hh := qp a b c e hd
    have hmin := Nat.find_min' hex (m := (Q a b).toNat)
      ⟨a,b,c,e,hd, (Int.toNat_of_nonneg hh.le).symm⟩
    omega
  let A := Q u v
  let B := t*u*r+y*(u*s+v*r)+l*v*s
  have ha : 0 < A := qp u v r s det
  let q := (2*B+A)/(2*A)
  have hlo := Int.emod_nonneg (2*B+A) (by omega : 2*A ≠ 0)
  have hhi := Int.emod_lt_of_pos (2*B+A) (by omega : 0 < 2*A)
  have hmod : (2*B+A)%(2*A) + 2*A*q = 2*B+A := Int.emod_add_mul_ediv _ _
  have hdet : u*(s-q*v)-v*(r-q*u)=1 := by linear_combination det
  have hmid : 2*(t*u*(r-q*u)+y*(u*(s-q*v)+v*(r-q*u))+l*v*(s-q*v)) =
      2*B-2*A*q := by unfold B A Q; ring
  refine ⟨u,v,r-q*u,s-q*v,hdet,ha,?_,?_,?_⟩
  · change -A ≤ _
    rw [hmid]; omega
  · change _ ≤ A
    rw [hmid]; omega
  · exact minimal (r-q*u) (s-q*v) (-u) (-v) (by linear_combination hdet)

-- The inverse first column gives the unit solution. The quadratic form
-- is the normalized Hessian of the transformed binary cubic.
lemma transform (t y u v r s : ℤ) (hd : u*s-v*r=1)
    (hn : ∀ i j : ℤ, IsCoprime i j → i^3-3*t*i*j^2-2*y*j^3 ≠ 0) :
    let A := t*u^2+2*y*u*v+t^2*v^2
    let B := t*u*r+y*(u*s+v*r)+t^2*v*s
    let C := t*r^2+2*y*r*s+t^2*s^2
    A*C-B^2=t^3-y^2 ∧
    ∃ a b c e m n : ℤ, A=b^2-a*c ∧ 2*B=b*c-a*e ∧ C=c^2-b*e ∧
      (∀ i j : ℤ, IsCoprime i j → a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3 ≠ 0) ∧
      (∀ i j, a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3 =
        (u*i+r*j)^3-3*t*(u*i+r*j)*(v*i+s*j)^2-2*y*(v*i+s*j)^3) ∧
      m=s ∧ n= -v ∧
      a*m^3+3*b*m^2*n+3*c*m*n^2+e*n^3=1 ∧ A*m^2+2*B*m*n+C*n^2=t := by
  intro A B C
  let a := u^3-3*t*u*v^2-2*y*v^3
  let b := u^2*r-t*(2*u*v*s+v^2*r)-2*y*v^2*s
  let c := u*r^2-t*(2*r*v*s+u*s^2)-2*y*v*s^2
  let e := r^3-3*t*r*s^2-2*y*s^3
  have form (i j : ℤ) :
      a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3 =
      (u*i+r*j)^3-3*t*(u*i+r*j)*(v*i+s*j)^2-2*y*(v*i+s*j)^3 := by
    unfold a b c e
    ring
  have hd2 : (u*s-v*r)^2=1 := by rw [hd]; norm_num
  constructor
  · calc
      A*C-B^2 = (t^3-y^2)*(u*s-v*r)^2 := by unfold A B C; ring
      _ = _ := by rw [hd2, mul_one]
  refine ⟨a,b,c,e,s,-v,?_,?_,?_,?_,form,rfl,rfl,?_,?_⟩
  · calc
      A = A*(u*s-v*r)^2 := by rw [hd2, mul_one]
      _ = _ := by unfold A a b c; ring
  · calc
      2*B = 2*B*(u*s-v*r)^2 := by rw [hd2, mul_one]
      _ = _ := by unfold B a b c e; ring
  · calc
      C = C*(u*s-v*r)^2 := by rw [hd2, mul_one]
      _ = _ := by unfold C b c e; ring
  · intro i j hij
    rw [form]
    apply hn
    obtain ⟨l,w,hw⟩ := hij
    refine ⟨l*s-w*v,w*u-l*r,?_⟩
    calc
      _ = (u*s-v*r)*(l*i+w*j) := by ring
      _ = 1 := by rw [hd, hw]; norm_num
  · rw [form, show u*s+r*(-v)=1 by linear_combination hd, show v*s+s*(-v)=0 by ring]
    ring
  · calc
      _ = t*(u*s-v*r)^2 := by unfold A B C; ring
      _ = _ := by rw [hd2, mul_one]

lemma jacobian (A B C a b c e : ℤ) (hA : A=b^2-a*c)
    (hB : 2*B=b*c-a*e) (hC : C=c^2-b*e) :
    (b*A-a*B)^2+(A*C-B^2)*a^2=A^3 := by
  rw [hA,hC]
  linear_combination -a*b*(b^2-a*c)*hB

lemma coeff_bounds (A B C a b : ℤ) (ha : 0 < A)
    (hl : -A ≤ 2*B) (hr : 2*B ≤ A) (hac : A ≤ C)
    (hk : 0 < A*C-B^2) (hm : A*C-B^2 < 30037885135088)
    (hn : a ≠ 0)
    (hj : (b*A-a*B)^2+(A*C-B^2)*a^2=A^3) :
    A < 6330000 ∧ C ≤ 1000000000 ∧ a^2 ≤ 2910^2 ∧ b^2 ≤ 4000^2 := by
  have hb : 4*B^2 ≤ A^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
  have hlow : 3*A^2 ≤ 4*(A*C-B^2) := by
    nlinarith only [hb,mul_le_mul_of_nonneg_left hac ha.le]
  have hA : A < 6330000 := by
    by_contra! hu
    have : (6330000:ℤ)^2 ≤ A^2 := by gcongr
    linarith
  have hmin : A*C-B^2 ≤ A^3 := by
    have h1 : 1 ≤ a^2 := by
      have hp := sq_pos_of_ne_zero hn
      omega
    nlinarith only [hj, sq_nonneg (b*A-a*B), mul_le_mul_of_nonneg_left h1 hk.le]
  have hC : C ≤ 1000000000 := by
    apply le_of_mul_le_mul_left _ ha
    by_cases ht : A ≤ 31500
    · have hsq : A^2 ≤ (31500:ℤ)^2 := by gcongr
      nlinarith only [ha,hb,hmin,mul_le_mul_of_nonneg_left ht ha.le,
        mul_le_mul_of_nonneg_left hsq ha.le]
    · nlinarith only [ht,hm,hb,ha,mul_le_mul_of_nonneg_left hA.le ha.le]
  have has : 3*a^2 ≤ 4*A := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    nlinarith only [hj,sq_nonneg (b*A-a*B),mul_le_mul_of_nonneg_right hlow (sq_nonneg a)]
  have haa : a^2 ≤ 2910^2 := by linarith
  have hab : (a*B)^2 ≤ (1455*A)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right haa (sq_nonneg B),hb]
  have hbA : (b*A-a*B)^2 ≤ (2520*A)^2 := by
    nlinarith only [hj, mul_nonneg hk.le (sq_nonneg a),
      mul_le_mul_of_nonneg_right hA.le (sq_nonneg A),sq_nonneg A]
  have hbb : b^2 ≤ 4000^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    nlinarith only [hab,hbA,sq_nonneg (1455*(b*A-a*B)-2520*(a*B)),sq_nonneg A]
  exact ⟨hA,hC,haa,hbb⟩

/- In the ring with w² = -D, put alpha = y + w. Then
(x*l + alpha*h)^5 = x^5*L + alpha*V. The integrality of L
comes from alpha² = 2*y*alpha - x^15. The norm is (x*R)^5. -/
set_option maxHeartbeats 1600000 in
lemma fifth_seed (x y l h : ℤ) (hx : 0 < x) :
    let D := x^15-y^2
    let R := x*l^2+2*y*l*h+x^14*h^2
    let t := x*l+y*h
    ∃ L V : ℤ,
      t^5-10*D*t^3*h^2+5*D^2*t*h^4 = x^5*L+y*V ∧
      5*t^4*h-10*D*t^2*h^3+D^2*h^5 = V ∧
      x^5*L^2+2*y*L*V+(x^5)^2*V^2 = R^5 := by
  intro D R t
  let L := l^5-10*x^13*l^3*h^2-20*y*x^12*l^2*h^3-
    5*x^11*(4*y^2-x^15)*l*h^4-x^10*(8*y^3-4*x^15*y)*h^5
  let V := 5*t^4*h-10*D*t^2*h^3+D^2*h^5
  have re : t^5-10*D*t^3*h^2+5*D^2*t*h^4 = x^5*L+y*V := by
    unfold L V t D
    ring
  have nor : t^2+D*h^2 = x*R := by unfold t D R; ring
  refine ⟨L,V,re,rfl,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 5 hx.ne')
  calc
    _ = (x^5*L+y*V)^2 + D*V^2 := by unfold D; ring
    _ = (t^2+D*h^2)^5 := by rw [← re]; unfold V; ring
    _ = _ := by rw [nor,mul_pow]

/- Change basis by the inverse Hessian reduction matrix. Multiplying
the seed by the conjugate fifth power gives the scaled unit vector. -/
set_option maxHeartbeats 1200000 in
lemma transport (T y u v r s L V : ℤ) (hd : u*s-v*r=1) :
    let A := T*u^2+2*y*u*v+T^2*v^2
    let B := T*u*r+y*(u*s+v*r)+T^2*v*s
    let C := T*r^2+2*y*r*s+T^2*s^2
    let K := T*L^2+2*y*L*V+T^2*V^2
    ∃ m n : ℤ, A*m^2+2*B*m*n+C*n^2=K ∧
      (T*L+y*V)*m+V*(B*m+C*n)=K*s ∧
      (T*L+y*V)*n-V*(A*m+B*n)=K*(-v) := by
  intro A B C K
  let m := s*L-r*V
  let n := u*V-v*L
  have e1 : A*m+B*n = u*(T*L+y*V)+v*(y*L+T^2*V) := by
    unfold A B m n
    linear_combination (u*(T*L+y*V)+v*(y*L+T^2*V))*hd
  have e2 : B*m+C*n = r*(T*L+y*V)+s*(y*L+T^2*V) := by
    unfold B C m n
    linear_combination (r*(T*L+y*V)+s*(y*L+T^2*V))*hd
  refine ⟨m,n,?_,?_,?_⟩
  · calc
      _ = m*(A*m+B*n)+n*(B*m+C*n) := by ring
      _ = (u*s-v*r)*K := by rw [e1,e2]; unfold m n K; ring
      _ = K := by rw [hd,one_mul]
  · rw [e2]; unfold m K; ring
  · rw [e1]; unfold n K; ring

/- Use the reduced form for (x,y,x^14) to recover the base x.
The vector (z,-h) gives the conjugate of the seed generator. -/
set_option maxHeartbeats 1400000 in
lemma pullback (x y u v r s l h w z : ℤ)
    (hx : 0 < x) (hd : u*s-v*r=1) (he : l*z-h*w=1) :
    let A := x^5*u^2+2*y*u*v+(x^5)^2*v^2
    let B := x^5*u*r+y*(u*s+v*r)+(x^5)^2*v*s
    let C := x^5*r^2+2*y*r*s+(x^5)^2*s^2
    let R := x*l^2+2*y*l*h+x^14*h^2
    let S := x*l*w+y*(l*z+h*w)+x^14*h*z
    let T := x*w^2+2*y*w*z+x^14*z^2
    let D := x^15-y^2
    R*T-S^2=D ∧ R*z^2+2*S*z*(-h)+T*(-h)^2=x ∧
    ∃ m n : ℤ, A*m^2+2*B*m*n+C*n^2=R^5 ∧
      let t := R*z+S*(-h)
      let U := t^5-10*D*t^3*(-h)^2+5*D^2*t*(-h)^4
      let V := 5*t^4*(-h)-10*D*t^2*(-h)^3+D^2*(-h)^5
      U*m-V*(B*m+C*n)=R^5*s ∧ U*n+V*(A*m+B*n)=R^5*(-v) := by
  intro A B C R S T D
  refine ⟨?_,?_,?_⟩
  · calc
      _ = D*(l*z-h*w)^2 := by unfold D R S T; ring
      _ = _ := by rw [he]; ring
  · calc
      _ = x*(l*z-h*w)^2 := by unfold R S T; ring
      _ = _ := by rw [he]; ring
  · obtain ⟨L,V,hr,hi,hk⟩ := fifth_seed x y l h hx
    obtain ⟨m,n,hm,hp,hq⟩ := transport (x^5) y u v r s L V hd
    rw [hk] at hm hp hq
    refine ⟨m,n,hm,?_⟩
    intro t U W
    have et : t=x*l+y*h := by
      unfold t R S
      linear_combination (x*l+y*h)*he
    have eu : U=x^5*L+y*V := by
      unfold U
      rw [et]
      unfold D
      linear_combination hr
    have ew : W= -V := by
      unfold W
      rw [et]
      unfold D
      linear_combination -hi
    simp only [eu,ew,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
    exact ⟨hp,hq⟩

-- Credit: @MonMothma1ABY (cubic descent portion and final record lookup, adapted)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/oeis-a179790.R1.lean#L355-L387 (via LTS Wiki)
set_option maxHeartbeats 2400000 in
lemma tail_gap (h1 : H1) (h2 : H2) (x y : ℤ) (hx : 1024 ≤ x)
    (hpos : 0 < x^15-y^2) (hsmall : x^15-y^2 < 30037885135088) : False := by
  have ht : 1125899906842624 ≤ x^5 := by
    calc
      _ = (1024:ℤ)^5 := by norm_num
      _ ≤ _ := by gcongr
  have heq : (x^5)^3=x^15 := by ring
  by_cases small : x^15-y^2 ≤ 10000000
  · exact h1 _ (x^5) y hpos small (by omega) x hx rfl
  have h0 : 0 < (x^5)^3-y^2 := by omega
  have hmin : 0 < x^5*(x^5)^2-y^2 := by rw [show x^5*(x^5)^2=x^15 by ring]; exact hpos
  have hn := no_coprime_zero _ y ht h0 (by omega)
  obtain ⟨u,v,r,s,hd,hA,hL,hR,hC⟩ := reduce_form (x^5) y ((x^5)^2) (by omega) hmin
  let A := x^5*u^2+2*y*u*v+(x^5)^2*v^2
  let B := x^5*u*r+y*(u*s+v*r)+(x^5)^2*v*s
  let C := x^5*r^2+2*y*r*s+(x^5)^2*s^2
  change 0 < A at hA
  change -A ≤ 2*B at hL
  change 2*B ≤ A at hR
  change A ≤ C at hC
  obtain ⟨hk,a,b,c,e,m,n,ha,hb,hc,hf,hform,hms,hnv,hunit,hval⟩ :=
    transform (x^5) y u v r s hd hn
  subst m n
  change A*C-B^2=(x^5)^3-y^2 at hk
  rw [heq] at hk
  change A=b^2-a*c at ha
  change 2*B=b*c-a*e at hb
  change C=c^2-b*e at hc
  change A*s^2+2*B*s*(-v)+C*(-v)^2=x^5 at hval
  have hkp : 0 < A*C-B^2 := hk.symm ▸ hpos
  have hkm : A*C-B^2 < 30037885135088 := hk.symm ▸ hsmall
  have han : a ≠ 0 := by simpa using hf 1 0 ⟨1,0,by norm_num⟩
  obtain ⟨hAb,hCb,hab,hbb⟩ := coeff_bounds A B C a b hA hL hR hC hkp hkm han
    (jacobian A B C a b c e ha hb hc)
  have hpos' : 0 < x*x^14-y^2 := by rw [show x*x^14=x^15 by ring]; exact hpos
  obtain ⟨l,h,w,z,he,hD,hE,hF,hG⟩ := reduce_form x y (x^14) (by omega) hpos'
  obtain ⟨det,hbase,M,N,seed,hPQ⟩ :=
    pullback x y u v r s l h w z (by omega) hd he
  have cop : IsCoprime z (-h) := ⟨l,w,by linear_combination he⟩
  have forbid := h2 A B C a b c e hA hL hR hC hAb hCb (by omega) hkm
    ha hb hc han hab hbb hf _ _ _ hD hE hF hG (det.trans hk.symm)
    M N seed z (-h) cop (hx.trans (le_of_eq hbase.symm))
  let R := x*l^2+2*y*l*h+x^14*h^2
  have aux (P Q : ℤ) (hp : P=R^5*s) (hq : Q=R^5*(-v))
      (bad : R^5 ∣ P → R^5 ∣ Q →
        a*P^3+3*b*P^2*Q+3*c*P*Q^2+e*Q^3 ≠ R^15) : False := by
    apply bad ⟨s,hp⟩ ⟨-v,hq⟩
    rw [hp,hq]
    linear_combination R^15*hunit
  rw [← hk] at hPQ
  exact aux _ _ hPQ.1 hPQ.2 forbid

-- Credit: @MonMothma1ABY (adapted for exponent 15)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/oeis-a179790.R1.lean#L437-L504 (via LTS Wiki)
-- Only a proposal for the largest admissible square is computed by
-- Newton iteration. Both bracketing inequalities are kernel checked at
-- every base, so no rounding or convergence assertion is needed.
lemma chain_sound {check : ℕ → ℕ → Bool} {p : ℕ × ℕ} {x y : ℕ}
    (hx : p.1 ≤ x)
    (ok : ∀ d, check d x = true → d ≤ x^15 - y^2)
    (L : List (ℕ × ℕ)) (hp : p ∈ L) {t : ℕ × ℕ} (ht : x < t.1)
    (h : (L ++ [t]).IsChain fun a b =>
      a.2 ≤ b.2 ∧ (List.range' a.1 (b.1 - a.1)).all (check a.2) = true) :
    p.2 ≤ x^15 - y^2 := by
  induction L generalizing p with
  | nil => simp at hp
  | cons a L ih =>
    obtain ⟨b, bs, hb⟩ : ∃ b bs, L ++ [t] = b :: bs := by
      cases L with
      | nil => exact ⟨t, [], rfl⟩
      | cons b bs => exact ⟨b, bs ++ [t], rfl⟩
    rw [List.cons_append, hb, List.isChain_cons_cons] at h
    have ht' := h.2
    rw [← hb] at ht'
    rcases List.mem_cons.mp hp with rfl | hp
    · by_cases hb' : x < b.1
      · apply ok
        apply List.all_eq_true.mp h.1.2 x
        rw [List.mem_range'_1]
        omega
      · have bl : b ∈ L := by
          have hh : b ∈ L ++ [t] := by rw [hb]; simp
          rcases List.mem_append.mp hh with h'|h'
          · exact h'
          · simp at h'
            subst b
            omega
        exact h.1.1.trans (ih (by omega) bl ht')
    · exact ih hx hp ht'

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
lemma finite_gap {p : ℕ × ℕ} (hp : p ∈ OMA.S_oeis_a179814.records) {x y : ℕ}
    (hx : p.1 ≤ x) (ht : x < 1024) (hy : y^2 < x^15) : p.2 ≤ x^15 - y^2 := by
  let guess : ℕ → ℕ := fun x =>
    let n := x^15
    let b := if x ≤ 4 then 2 else if x ≤ 16 then 4 else if x ≤ 64 then 8
      else if x ≤ 256 then 16 else 32
    let a := b * x^7
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    if a*a = n then a-1 else a
  let check : ℕ → ℕ → Bool := fun d x =>
    let k := guess x
    decide (x^15 ≤ (k+1)^2) && decide (d + k^2 ≤ x^15)
  have correct (d : ℕ) (h : check d x = true) : d ≤ x^15 - y^2 := by
    change (decide (x^15 ≤ (guess x+1)^2) && decide (d + (guess x)^2 ≤ x^15)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hyk : y ≤ guess x := by
      by_contra! hlt
      exact (not_le.mpr (hy.trans_le h.1)) (Nat.pow_le_pow_left hlt 2)
    have := (Nat.add_le_add_left (Nat.pow_le_pow_left hyk 2) d).trans h.2
    omega
  apply chain_sound (t := (1024, 30037885135088)) hx correct _ hp ht
  unfold check guess
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179814.main := by
  intro h1 h2 p hp x y hx _ hy
  by_cases hs : x < 1024
  · exact finite_gap hp hx hs hy
  have hm : p.2 ≤ 30037885135088 := by
    have hb : ∀ p ∈ OMA.S_oeis_a179814.records, p.2 ≤ 30037885135088 := by decide +kernel
    exact hb p hp
  by_contra! h
  have hlt : x^15 < y^2+30037885135088 := by omega
  have hgt : (y:ℤ)^2 < (x:ℤ)^15 := by exact_mod_cast hy
  have hlt' : (x:ℤ)^15 < (y:ℤ)^2+30037885135088 := by exact_mod_cast hlt
  exact tail_gap h1 h2 x y (by omega) (by linarith) (by linarith)

end OMA.R_oeis_a179814_R1
