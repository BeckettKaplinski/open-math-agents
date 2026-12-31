import FormalConjectures.Wikipedia.AmicableNumbers
/-! A finite reconstruction for opposite parity pairs with prescribed odd cofactors. -/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Nat
namespace OMA.R_AmicableNumbers_opposite_parity_amicable_R1

/-
Strip the full 2-part of the even member and one full prime power of the odd
member. Both stripped powers can be recovered by division after factoring a
single nonzero integer depending only on the two residual odd squares.
-/

lemma geometric {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (p - 1) * σ 1 (p ^ i) + 1 = p * p ^ i := by
  rw [sigma_one_apply_prime_pow hp, mul_comm]
  have h := geom_sum_mul_add (p - 1) (i + 1)
  rw [Nat.sub_add_cancel hp.one_lt.le, pow_succ'] at h
  exact h

lemma square_seed {n : ℕ} (h : Odd n) (s : Odd (σ 1 n)) : IsSquare n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at h
  | prime_pow p i hp =>
    by_cases hi : i = 0
    · simp [hi]
    have po : Odd p := Nat.not_even_iff_odd.mp fun he =>
      Nat.not_even_iff_odd.mpr h (Nat.even_pow.mpr ⟨he,hi⟩)
    rw [sigma_one_apply_prime_pow hp] at s
    have parity : ∀ j : ℕ, Odd (∑ k ∈ Finset.range (j+1), p ^ k) ↔ Even j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, Nat.odd_add, ih, Nat.even_add_one]
        simp [Nat.not_even_iff_odd.mpr (po.pow (n := j+1))]
    obtain ⟨m, hm⟩ := (parity i).mp s
    exact ⟨p^m, by rw [hm, pow_add]⟩
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at s
    rw [Nat.odd_mul] at h
    exact (ia h.1 s.1).mul (ib h.2 s.2)

lemma strip {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ¬p ∣ A ∧ A * p^k = n ∧
      σ 1 A * σ 1 (p^k) = σ 1 n := by
  let k := n.factorization p
  let A := n / p ^ k
  have e : A * p ^ k = n := (mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self n p)
  have pa : ¬p ∣ A := Nat.not_dvd_ordCompl hp hn
  have ha : A ≠ 0 := by intro he; apply hn; rw [← e, he, zero_mul]
  have hk : k ≠ 0 := by
    intro he
    rw [he, pow_zero, mul_one] at e
    apply pa; rw [e]; exact hd
  refine ⟨A,k,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hk,pa,e,?_⟩
  rw [← isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd pa),e]

lemma val_square {n : ℕ} (h : IsSquare n) (p : ℕ) : Even (n.factorization p) := by
  obtain ⟨x, rfl⟩ := h
  rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact even_two.mul_right _

lemma val_prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]

lemma unit_pred {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hd : p ∣ m) :
    (m-1).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  apply hp.not_dvd_one
  have g := Nat.dvd_sub hd h
  rwa [show m - (m-1) = 1 by omega] at g

lemma nonsingular {A B E p Y : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : 0 < A) (hb : 0 < B) (he : 0 < E) (hy : 1 < Y)
    (hpa : IsSquare A) (hpy : IsSquare Y) (hd : p ∣ Y) (hc : ¬p ∣ B)
    (h : p * (A*E) * Y = 2 * (p-1) * B * E * Y + (A*E + (p-1)*A*E)) :
    False := by
  have pp := hp.one_lt
  have ps : 0 < p - 1 := by omega
  have h' : 2 * (p-1) * B * Y = p * A * (Y-1) := by
    apply Nat.eq_of_mul_eq_mul_right he
    zify [pp.le,hy.le] at h ⊢
    linear_combination -h
  have hv := congrArg (fun x : ℕ => x.factorization p) h'
  have h2 : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.coprime_two_right.mpr ho |>
      hp.coprime_iff_not_dvd.mp)
  simp only [val_prod (by positivity : 0 < 2 * (p-1) * B) (by omega : 0 < Y),
    val_prod (by positivity : 0 < 2 * (p-1)) hb,
    val_prod (by decide : 0 < (2 : ℕ)) (by omega : 0 < p-1),
    val_prod (by positivity : 0 < p * A) (by omega : 0 < Y-1), val_prod hp.pos ha,
    h2, Nat.factorization_eq_zero_of_not_dvd hc, unit_pred hp pp (dvd_refl p),
    unit_pred hp hy hd, hp.factorization_self] at hv
  have aa := Nat.even_iff.mp (val_square hpa p)
  have yy := Nat.even_iff.mp (val_square hpy p)
  omega

/-- Invert the two geometric-series constraints without dividing until the
sign of the determinant has been checked. -/
def H1 : Prop :=
  ∀ A B E F C p X Y U V : ℕ, 0 < C → 1 < p → C + A = 2 * E →
    U + 1 = 2 * X → (p-1) * V + 1 = p * Y →
    (E * U = A * X + B * Y ∧ F * V = A * X + B * Y ↔
     C * X = B * Y + E ∧
     p * (C*F) * Y = 2 * (p-1) * B * E * Y + (C*F + (p-1)*A*E))

theorem eliminate : H1 := by
  intro A B E F C p X Y U V hc hp ha hu hv
  have ps : 0 < p-1 := by omega
  have step : E * U = A * X + B * Y ↔ C * X = B * Y + E := by
    zify at ha hu ⊢
    constructor
    · intro h
      linear_combination h - E * hu + X * ha
    · intro h
      linear_combination h + E * hu - X * ha
  rw [step, and_congr_right_iff]
  intro hx
  constructor
  · intro h
    zify [hp.le] at ha hv hx h ⊢
    linear_combination (p-1)*C*h - C*F*hv + (p-1)*A*hx + (p-1)*B*Y*ha
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ps hc)
    zify [hp.le] at ha hv hx h ⊢
    linear_combination h + C*F*hv - (p-1)*A*hx - (p-1)*B*Y*ha

lemma recover {a b r y : ℕ} (hr : 0 < r)
    (h : a*y = b*y + r) :
    b < a ∧ (a-b) ∣ r ∧ r / (a-b) = y := by
  have lt : b < a := by
    by_contra! he
    have := Nat.mul_le_mul_right y he
    omega
  have e : r = (a-b) * y := by rw [Nat.sub_mul]; omega
  rw [e]
  exact ⟨lt,dvd_mul_right ..,Nat.mul_div_cancel_left _ (by omega)⟩

lemma prime_list {p t a e : ℕ} (hp : p.Prime) (hne : t ≠ a*e)
    (hd : p ∣ t + (p-1)*a*e) : p ∈ (Nat.dist t (a*e)).primeFactors := by
  have g : p ∣ a*e + (p-1)*a*e := by
    rw [show a*e + (p-1)*a*e = p * (a*e) by
      zify [hp.one_lt.le]; ring]
    exact dvd_mul_right ..
  have eq : t ≡ a*e [MOD p] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl ((p-1)*a*e))
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr g).symm)
  rw [Nat.mem_primeFactors]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact ⟨hp,(Nat.modEq_iff_dvd' h.le).mp eq,by omega⟩
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h.le]
    exact ⟨hp,(Nat.modEq_iff_dvd' h.le).mp eq.symm,by omega⟩

/-- An inexpensive filter *before* factoring. If the slope is nonnegative
the two terms 1 and p of the proper divisor sum already force a large
ratio A/B. Otherwise the zero of the determinant bounds p. -/
lemma window {A B E T p j : ℕ} (hp : p.Prime) (he : 0 < E) (hj : 2 ≤ j)
    (lt : 2*(p-1)*B*E < p*T)
    (h : p*T*p^j = 2*(p-1)*B*E*p^j + (T + (p-1)*A*E)) :
    if 2*B*E ≤ T then 2*(p+1)*B ≤ A else p*(2*B*E-T) < 2*B*E := by
  have pp := hp.one_lt
  split
  next ge =>
    have v : T * σ 1 (p^j) = 2*B*E*p^j + A*E := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt pp)
      have hv := geometric hp j
      zify [pp.le] at hv h ⊢
      linear_combination T*hv + h
    have sm : p+1 ≤ ∑ i ∈ Finset.range j, p^i := by
      have sub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : ℕ => p^i) (Finset.range_mono hj) (fun _ _ _ => Nat.zero_le _)
      simpa [Finset.sum_range_succ, add_comm] using sub
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ] at v
    have hle := Nat.mul_le_mul ge (Nat.add_le_add_right sm (p^j))
    apply Nat.le_of_mul_le_mul_right _ he
    linarith
  next ng =>
    have hle := le_of_not_ge ng
    zify [hle,pp.le] at lt ⊢
    linarith

/-- Even if the determinant first becomes nonpositive very far out, only
two short intervals have to be searched. -/
lemma edges {p T U V j : ℕ} (hp : p.Prime) (hj : 2 ≤ j)
    (lt : (p-1)*V < p*T)
    (h : p*T*p^j = (p-1)*V*p^j + (T + (p-1)*U)) :
    if V ≤ T then (T-V)*p^2 ≤ U else
      p*V ≤ 2*(U+T) ∨ ((V-1)/(V-T)-p)*V ≤ 2*(U+T) := by
  have pp := hp.one_lt
  have pw := Nat.pow_le_pow_right hp.pos hj
  split
  next ge =>
    have v : T * σ 1 (p^j) = V*p^j + U := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt pp)
      have hv := geometric hp j
      zify [pp.le] at hv h ⊢
      linear_combination T*hv + h
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, mul_add] at v
    refine le_trans (Nat.mul_le_mul_left (T-V) pw) ?_
    rw [Nat.sub_mul]
    omega
  next ng =>
    let D := V-T
    let L := p*T-(p-1)*V
    let m := (V-1)/D
    have dt : D+T = V := Nat.sub_add_cancel (le_of_not_ge ng)
    have ld : L + p*D = V := by
      have l : L+(p-1)*V = p*T := Nat.sub_add_cancel lt.le
      zify [pp.le] at l dt ⊢
      linear_combination l + p*dt
    have lim : p*L ≤ U+T := by
      have h1 : L*p^j = T+(p-1)*U := by
        unfold L
        rw [Nat.sub_mul]
        omega
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      have h2 := Nat.mul_le_mul_left L pw
      have h3 := Nat.mul_le_mul_right T pp.le
      zify [pp.le] at h1 h2 h3 ⊢
      linarith
    by_cases le : V ≤ 2*L
    · left
      linarith [Nat.mul_le_mul_left p le]
    right
    change (m-p)*V ≤ 2*(U+T)
    have md : m*D ≤ V := (Nat.div_mul_le_self (V-1) D).trans (Nat.sub_le ..)
    have d : (m-p)*D ≤ L := by rw [Nat.sub_mul]; omega
    have big : V ≤ 2*p*D := by rw [mul_assoc]; omega
    linarith [Nat.mul_le_mul_left (m-p) big, Nat.mul_le_mul_left (2*p) d]

/-- Only A and B are unbounded searches. All prime candidates come from
one factorization. Both missing powers are then fixed. -/
def H2 : Prop :=
  ∃ A B : ℕ, Odd A ∧ Odd B ∧ IsSquare A ∧ IsSquare B ∧
    let E := σ 1 A
    let F := σ 1 B
    let C := 2*E - A
    ∃ p ∈ (Nat.dist (C*F) (A*E)).primeFactors, Odd p ∧ ¬p ∣ B ∧
      (∀ q ∈ B.primeFactors, q < p) ∧
      (if 2*B*E ≤ C*F then 2*(p+1)*B ≤ A else p*(2*B*E-C*F) < 2*B*E) ∧
      (if 2*B*E ≤ C*F then (C*F-2*B*E)*p^2 ≤ A*E else
        p*(2*B*E) ≤ 2*(A*E+C*F) ∨
        ((2*B*E-1)/(2*B*E-C*F)-p)*(2*B*E) ≤ 2*(A*E+C*F)) ∧
      let L := p*(C*F) - 2*(p-1)*B*E
      let R := C*F + (p-1)*A*E
      let Y := R / L
      let X := (B*Y + E) / C
      0 < L ∧ L ∣ R ∧ C ∣ B*Y + E ∧
      1 < Y ∧ p ^ Y.factorization p = Y ∧
      1 < X ∧ 2 ^ X.factorization 2 = X

lemma c_pos {A : ℕ} (ha : 0 < A) : A < 2 * σ 1 A := by
  have h : A ≤ σ 1 A := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self A ha.ne')
  omega

lemma orient {a b : ℕ} (h : IsAmicable a b) (ev : Even a) (od : Odd b) : H2 := by
  obtain ⟨sa,sb,_⟩ := (isAmicable_iff _ _).mp h
  have bp := od.pos
  have ap : a ≠ 0 := by
    intro z
    rw [z, ArithmeticFunction.map_zero] at sa
    omega
  have bt : 1 < b := by
    by_contra! he
    rw [show b = 1 by omega, sigma_one] at sb
    omega
  have hs : Odd (a+b) := by rw [add_comm]; exact od.add_even ev
  have nonempty := Nat.nonempty_primeFactors.mpr bt
  let p := b.primeFactors.max' nonempty
  have hm : p ∈ b.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hm
  have pd := Nat.dvd_of_mem_primeFactors hm
  have po := od.of_dvd_nat pd
  obtain ⟨A,k,ha,hk,ao,ax,ea⟩ := strip Nat.prime_two ap (even_iff_two_dvd.mp ev)
  obtain ⟨B,j,hb,hj,bo,by',fb⟩ := strip hp bp.ne' pd
  have aodd : Odd A := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ao)
  have bodd := od.of_dvd_nat (show B ∣ b from ⟨_,by'.symm⟩)
  have big : ∀ q ∈ B.primeFactors, q < p := by
    intro q hq
    have dvd := Nat.dvd_of_mem_primeFactors hq
    have hqb : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, dvd.trans ⟨_,by'.symm⟩, bp.ne'⟩
    exact lt_of_le_of_ne (Finset.le_max' _ _ hqb) (by rintro rfl; contradiction)
  rw [sa] at ea
  rw [sb] at fb
  have soa := Nat.odd_mul.mp (ea.symm ▸ hs : Odd (σ 1 A * σ 1 (2^k)))
  have sob := Nat.odd_mul.mp (fb.symm ▸ hs : Odd (σ 1 B * σ 1 (p^j)))
  have asq := square_seed aodd soa.1
  have ysq := square_seed (po.pow (n := j)) sob.2
  let E := σ 1 A
  let F := σ 1 B
  let C := 2*E - A
  have cl : A < 2*E := c_pos ha
  have cp : 0 < C := Nat.sub_pos_of_lt cl
  have cc : C + A = 2 * E := Nat.sub_add_cancel cl.le
  have ux : σ 1 (2^k) + 1 = 2 * 2^k := by simpa using geometric Nat.prime_two k
  obtain ⟨cx, dy⟩ := (eliminate A B E F C p (2^k) (p^j) _ _ cp hp.one_lt
    cc ux (geometric hp j)).mp ⟨ea.trans (congrArg₂ (· + ·) ax by').symm,
      fb.trans (congrArg₂ (· + ·) ax by').symm⟩
  have y1 := Nat.one_lt_pow hj.ne' hp.one_lt
  have py : p ∣ p^j := dvd_pow_self p hj.ne'
  have en : 0 < E := soa.1.pos
  have fn : 0 < F := sob.1.pos
  have ne : C*F ≠ A*E := by
    intro he
    rw [he] at dy
    exact nonsingular hp po ha hb en y1 asq ysq py bo dy
  obtain ⟨lt,dvd,yr⟩ := recover (by positivity : 0 < C*F + (p-1)*A*E) dy
  have mem := prime_list hp ne (by
    have mul := Nat.mul_div_cancel' dvd
    rw [yr] at mul
    exact py.trans ⟨_, mul.symm.trans (mul_comm ..)⟩)
  have j2 : 2 ≤ j := by
    have je := Nat.even_iff.mp (val_square ysq p)
    rw [Nat.factorization_pow_self hp] at je
    omega
  have eqv : 2*(p-1)*B*E = (p-1)*(2*B*E) := by ring
  have equ : (p-1)*A*E = (p-1)*(A*E) := by ring
  have edge := edges hp j2 (T := C*F) (U := A*E) (V := 2*B*E)
    (by rw [← eqv]; exact lt) (by rw [← eqv, ← equ]; exact dy)
  refine ⟨A,B,aodd,bodd,asq,square_seed bodd sob.1,p,mem,po,bo,big,window hp en j2 lt dy,edge,?_⟩
  let L := p*(C*F) - 2*(p-1)*B*E
  let R := C*F + (p-1)*A*E
  let Y := R / L
  let X := (B*Y+E) / C
  change 0 < L ∧ L ∣ R ∧ C ∣ B*Y+E ∧ 1 < Y ∧ p ^ Y.factorization p = Y ∧
    1 < X ∧ 2 ^ X.factorization 2 = X
  refine ⟨Nat.sub_pos_of_lt lt,dvd,?_⟩
  unfold X Y R L
  rw [yr, ← cx, Nat.mul_div_cancel_left _ cp]
  exact ⟨dvd_mul_right .., y1, by rw [Nat.factorization_pow_self hp],
    Nat.one_lt_pow hk.ne' (by decide), by rw [Nat.factorization_pow_self Nat.prime_two]⟩

theorem main : H1 → H2 → type_of% @AmicableNumbers.opposite_parity_amicable := by
  intro lin h
  obtain ⟨A,B,oa,ob,_,_,p,mem,op,hpB,_,_,_,h⟩ := h
  let E := σ 1 A
  let F := σ 1 B
  let C := 2*E - A
  let L := p*(C*F) - 2*(p-1)*B*E
  let R := C*F + (p-1)*A*E
  let Y := R / L
  let X := (B*Y + E) / C
  change 0 < L ∧ L ∣ R ∧ C ∣ B*Y+E ∧ 1 < Y ∧ p ^ Y.factorization p = Y ∧
    1 < X ∧ 2 ^ X.factorization 2 = X at h
  obtain ⟨lt,dvd,cd,y1,py,x1,tx⟩ := h
  have hp := Nat.prime_of_mem_primeFactors mem
  have cl : A < 2*E := c_pos oa.pos
  have cp : 0 < C := Nat.sub_pos_of_lt cl
  have cc : C + A = 2 * E := Nat.sub_add_cancel cl.le
  have ux : σ 1 X + 1 = 2*X := by
    have g := geometric Nat.prime_two (X.factorization 2)
    rw [tx] at g
    simpa using g
  have vy := geometric hp (Y.factorization p)
  rw [py] at vy
  have ly : L*Y = R := Nat.mul_div_cancel' dvd
  have dy : p * (C*F) * Y = 2 * (p-1) * B * E * Y + R := by
    have g : 2*(p-1)*B*E < p*(C*F) := by unfold L at lt; omega
    have eq : p*(C*F) = 2*(p-1)*B*E + L := (Nat.add_sub_of_le g.le).symm
    rw [eq, add_mul, ly]
  have cx : C * X = B*Y + E := Nat.mul_div_cancel' cd
  obtain ⟨s,t⟩ := (lin A B E F C p X Y _ _ cp hp.one_lt cc ux vy).mpr ⟨cx,dy⟩
  have ax : A.Coprime X := by
    rw [← tx]
    exact (Nat.coprime_two_right.mpr oa).pow_right _
  have byc : B.Coprime Y := by
    rw [← py]
    exact hp.coprime_pow_of_not_dvd hpB
  have ev : Even (A*X) := by
    have n : X.factorization 2 ≠ 0 := by
      intro z
      rw [z,pow_zero] at tx
      omega
    rw [← tx]
    exact Nat.even_mul.mpr (.inr (Nat.even_pow.mpr ⟨even_two,n⟩))
  have od : Odd (B*Y) := by
    rw [← py]
    exact ob.mul op.pow
  refine ⟨A*X,B*Y,?_,iff_of_true ev od⟩
  rw [isAmicable_iff, isMultiplicative_sigma.map_mul_of_coprime ax,
    isMultiplicative_sigma.map_mul_of_coprime byc]
  exact ⟨s,t,fun e => Nat.not_even_iff_odd.mpr od (e ▸ ev)⟩

/-- Completeness of the seed search, including both input orientations. -/
theorem exact_split : (type_of% @AmicableNumbers.opposite_parity_amicable) ↔ H2 := by
  refine ⟨?_,main eliminate⟩
  rintro ⟨a,b,h,par⟩
  by_cases ev : Even a
  · exact orient h ev (par.mp ev)
  · exact orient (AmicableNumbers.IsAmicable.symm h)
      (Nat.not_odd_iff_even.mp (mt par.mpr ev)) (Nat.not_even_iff_odd.mp ev)




end OMA.R_AmicableNumbers_opposite_parity_amicable_R1
