import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1

-- Step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H1.R1.H3
-- Credit: @0thomas
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400483
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423532
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423946

/- An integral dual certificate for the finite three-index array.
Each correction is a nonnegative multiple of a cross-cut norm square.
Every row is checked against the Johnson eigenvalues using a packed
integer dot product and a proved recurrence for the signed binomial sum.
The symmetrized residual vanishes on every orbit,
so the resulting mass inequality bounds the central entry. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace ScalarDual
open Finset

noncomputable def box4 (n₁ n₂ n₃ n₄ c : ℕ) (u : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (c+1), (n₁.choose a : ℝ) *
    ∑ b ∈ range (c-a+1), (n₂.choose b : ℝ) *
      ∑ t ∈ range (c-(a+b)+1), (n₃.choose t : ℝ) *
        (n₄.choose (c-(a+b+t)) * u (t+(c-(a+b+t))) (b+(c-(a+b+t))))

noncomputable def Lval (n c p : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (c+1), (p.choose a:ℝ) * ((n-p).choose (c-a) * u (c-a))

lemma posC {n p : ℕ} (h : p ≤ n) : (0:ℝ) < n.choose p := by
  exact_mod_cast Nat.choose_pos h

noncomputable def Kval (n c p q : ℕ) (u v : ℕ → ℝ) (b : ℕ) : ℝ :=
  box4 (p-b) b (q-p+b) (n-q-b) c (fun x y => u x*v y)

noncomputable def pieceR (n c p : ℕ) (u : ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (∑ b ∈ range (p+1), Kval n c p p u u b * (-1:ℝ)^b * F (n-p) p b)/(n.choose p:ℝ)^2

noncomputable def squareR (k c : ℕ) (h : ℝ) (u v : ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  let n := k+k
  let L := Kval n c c k u v
  (n.choose c:ℝ) * h^2 + 2*h * (Lval n c c u * F 0 0 c / (n.choose c:ℝ)) +
  2*h * (Lval n c k v * F 0 0 k / (n.choose k:ℝ)) +
  pieceR n c c u F + pieceR n c k v F +
  2*((L 0 + L c) * F 0 c k / ((n.choose c:ℝ)*(n.choose k:ℝ)))

abbrev Vec3Z := ℕ → ℕ → ℕ → ℤ
abbrev Vec3R := ℕ → ℕ → ℕ → ℝ

noncomputable def Mass3 (n : ℕ) (F : Vec3R) (G : Vec3Z) : ℝ :=
  ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), (G x y z:ℝ) * F x y z

def spot (a b t : ℕ) (w : ℤ) : Vec3Z := fun x y z =>
  if x=a ∧ y=b ∧ z=t then w else 0

def stripe (a b t : ℕ) (w : ℕ → ℤ) : Vec3Z := fun x y z =>
  if x=a ∧ y=b ∧ z≤t then w z else 0

theorem Mass3_add (n : ℕ) (F : Vec3R) (G H : Vec3Z) :
    Mass3 n F (G+H)=Mass3 n F G+Mass3 n F H := by
  simp only [Mass3,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

lemma spot_eq (n : ℕ) (F : Vec3R) (a b t : ℕ) (w : ℤ)
    (ha : a ≤ n) (hb : b ≤ n) (ht : t ≤ n) :
    Mass3 n F (spot a b t w) = w * F a b t := by
  have ha' := mem_range.mpr (Nat.lt_succ_of_le ha)
  have hb' := mem_range.mpr (Nat.lt_succ_of_le hb)
  have ht' := mem_range.mpr (Nat.lt_succ_of_le ht)
  unfold Mass3
  rw [sum_eq_single_of_mem a ha']
  · rw [sum_eq_single_of_mem b hb']
    · rw [sum_eq_single_of_mem t ht']
      · simp [spot]
      · intro z _ h
        simp [spot,h]
    · intro y _ h
      simp [spot,h]
  · intro x _ h
    simp [spot,h]

lemma stripe_eq (n : ℕ) (F : Vec3R) (a b t : ℕ) (w : ℕ → ℤ)
    (ha : a ≤ n) (hb : b ≤ n) (ht : t ≤ n) :
    Mass3 n F (stripe a b t w) = ∑ z ∈ range (t+1), (w z:ℝ) * F a b z := by
  have ha' := mem_range.mpr (Nat.lt_succ_of_le ha)
  have hb' := mem_range.mpr (Nat.lt_succ_of_le hb)
  unfold Mass3
  rw [sum_eq_single_of_mem a ha']
  · rw [sum_eq_single_of_mem b hb']
    · calc
        _ = ∑ z ∈ range (t+1), (stripe a b t w a b z:ℝ)*F a b z := by
          symm
          apply sum_subset (range_mono (Nat.succ_le_succ ht))
          intro z _ hz
          have h : ¬z ≤ t := by simpa using hz
          simp [stripe,h]
        _ = _ := by
          apply sum_congr rfl
          intro z hz
          simp [stripe,Nat.le_of_lt_succ (mem_range.mp hz)]
    · intro y _ h
      simp [stripe,h]
  · intro x _ h
    simp [stripe,h]

structure NormCode where
  c : ℕ
  h : ℤ
  u : ℕ → ℤ
  v : ℕ → ℤ
  a : ℕ
  b : ℕ
  origin : ℤ
  left : ℤ
  right : ℤ
  cross : ℤ
  small : ℕ → ℤ
  middle : ℕ → ℤ

def correction (k : ℕ) (g : NormCode) : Vec3Z :=
  spot 0 0 0 g.origin + spot 0 0 g.c g.left + spot 0 0 k g.right +
  stripe (k+k-g.c) g.c g.c g.small + stripe k k k g.middle + spot 0 g.c k g.cross

theorem correction_eq (k : ℕ) (g : NormCode) (F : Vec3R) (h0 : F 0 0 0=1)
    (hc : g.c ≤ k) :
    Mass3 (k+k) F (correction k g) = (g.origin:ℝ) +
    g.left*F 0 0 g.c + g.right*F 0 0 k +
    (∑ z ∈ range (g.c+1), (g.small z:ℝ)*F (k+k-g.c) g.c z) +
    (∑ z ∈ range (k+1), (g.middle z:ℝ)*F (k+k-k) k z) +
    g.cross*F 0 g.c k := by
  simp only [correction,Mass3_add]
  rw [spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    stripe_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    stripe_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    h0,mul_one,Nat.add_sub_cancel]

/- The integer checker uses only natural recursion, arithmetic and
Boolean tests. The equalities below connect it to the real inequality. -/
def fN (s : ℕ) : ℕ := Nat.rec 1 (fun i z => z*(i+1)) s

def binN (s j : ℕ) : ℕ := if s<j then 0 else fN s/(fN j*fN (s-j))

def addZ (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z+f i) n

def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i z => z && f i) n

lemma fN_eq (n : ℕ) : fN n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fN n * (n+1) = _
    rw [ih,Nat.factorial_succ,Nat.mul_comm]

lemma binN_eq (n j : ℕ) : binN n j=n.choose j := by
  unfold binN
  split
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  rw [fN_eq,fN_eq,fN_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

lemma addZ_eq (n : ℕ) (f : ℕ → ℤ) : addZ n f=∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addZ]
  | succ n ih =>
    change addZ n f + f n = _
    rw [ih,sum_range_succ]

lemma allN_ok {m : ℕ} {f : ℕ → Bool} (h : allN m f=true)
    (i : ℕ) (hi : i < m) : f i=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (allN m f && f m)=true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
    · exact ih h.1 g
    · exact g.symm ▸ h.2

def LZ (n c p : ℕ) (u : ℕ → ℤ) : ℤ :=
  addZ (c+1) fun a => (binN p a:ℤ)*((binN (n-p) (c-a):ℤ)*u (c-a))

def KZ (n c p q : ℕ) (u v : ℕ → ℤ) (x : ℕ) : ℤ :=
  addZ (c+1) fun a => (binN (p-x) a:ℤ)*
    addZ (c-a+1) fun b => (binN x b:ℤ)*
      addZ (c-(a+b)+1) fun t => (binN (q-p+x) t:ℤ)*
        let l := c-(a+b+t)
        (binN (n-q-x) l:ℤ)*(u (t+l)*v (b+l))

noncomputable def liftZ (u : ℕ → ℤ) : ℕ → ℝ := fun i => u i

lemma LZ_eq (n c p : ℕ) (u : ℕ → ℤ) :
    (LZ n c p u:ℝ) = Lval n c p (liftZ u) := by
  simp only [LZ,Lval,liftZ,addZ_eq,binN_eq,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

lemma KZ_eq (n c p q : ℕ) (u v : ℕ → ℤ) (b : ℕ) :
    (KZ n c p q u v b:ℝ) = Kval n c p q (liftZ u) (liftZ v) b := by
  simp only [KZ,Kval,box4,liftZ,addZ_eq,binN_eq,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

def testSide (n c p a b : ℕ) (u w : ℕ → ℤ) : Bool :=
  allN (p+1) fun i => decide (
    w i * b * (binN n p:ℤ)^2 = (a:ℤ)*KZ n c p p u u i*(-1:ℤ)^i)

def testNorm (k : ℕ) (g : NormCode) : Bool :=
  let n := k+k
  let c := g.c
  let A := (binN n c : ℤ)
  let B := (binN n k : ℤ)
  let X := KZ n c c k g.u g.v
  (decide (0<c ∧ c≤k ∧ 0<g.b) &&
    decide (g.origin * g.b = (g.a:ℤ)*A*g.h^2) &&
    decide (g.left * g.b * A = (g.a:ℤ)*2*g.h*LZ n c c g.u) &&
    decide (g.right * g.b * B = (g.a:ℤ)*2*g.h*LZ n c k g.v) &&
    decide (g.cross * g.b * (A*B) = (g.a:ℤ)*2*(X 0+X c))) &&
  (allN (c-1) (fun j => decide (X (j+1)=0)) &&
    testSide n c c g.a g.b g.u g.small && testSide n c k g.a g.b g.v g.middle)

set_option maxHeartbeats 1300000 in
lemma side_ok {n c p a b : ℕ} (u w : ℕ → ℤ) (F : Vec3R)
    (hp : p ≤ n) (hb : 0 < b) (h : testSide n c p a b u w=true) :
    (∑ i ∈ range (p+1), (w i:ℝ)*F (n-p) p i) =
      ((a:ℝ)/b)*pieceR n c p (liftZ u) F := by
  have B : (0:ℝ)<b := by exact_mod_cast hb
  have C := posC hp
  unfold pieceR
  rw [← mul_div_assoc, mul_sum, sum_div]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold testSide at h
  have he := of_decide_eq_true (allN_ok h i hi')
  have e := congrArg (fun z : ℤ => (z:ℝ)) he
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one,
    binN_eq,KZ_eq] at e
  field_simp
  linear_combination F (n-p) p i * e

lemma to_real_eq {a b : ℤ} (h : a=b) : (a:ℝ) = (b:ℝ) := congrArg _ h

set_option maxHeartbeats 3200000 in
theorem testNorm_scalar {k : ℕ} (g : NormCode) (h : testNorm k g=true)
    (F : Vec3R) (hnorm : F 0 0 0 = 1)
    (hSq : ∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      (∀ b, 0<b → b<c → Kval (k+k) c c k u v b=0) →
      0 ≤ squareR k c h u v F) :
    0 ≤ Mass3 (k+k) F (correction k g) := by
  simp only [testNorm,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc,hck,hb⟩,h0⟩,hl⟩,hr⟩,hm⟩,⟨⟨hz,hs⟩,ht⟩⟩ := h
  have B : (0:ℝ)<g.b := by exact_mod_cast hb
  have C := posC (show g.c ≤ k+k by omega)
  have M := posC (show k ≤ k+k by omega)
  let u := liftZ g.u
  let v := liftZ g.v
  have hK (b : ℕ) (h1 : 0<b) (h2 : b<g.c) : Kval (k+k) g.c g.c k u v b=0 := by
    have e := of_decide_eq_true (allN_ok hz (b-1) (by omega))
    rw [Nat.sub_add_cancel h1] at e
    unfold u v
    rw [← KZ_eq,e,Int.cast_zero]
  have e0 := to_real_eq h0
  have el := to_real_eq hl
  have er := to_real_eq hr
  have em := to_real_eq hm
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_add,Int.cast_ofNat,
    binN_eq,LZ_eq,KZ_eq] at e0 el er em
  have hsq := hSq g.c hc hck (g.h:ℝ) u v hK
  have he : Mass3 (k+k) F (correction k g) =
      ((g.a:ℝ)/g.b)*squareR k g.c (g.h:ℝ) u v F := by
    rw [correction_eq k g F hnorm hck,
      side_ok g.u g.small _ (by omega) hb hs,side_ok g.v g.middle _ (by omega) hb ht]
    unfold squareR u v
    simp only [mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl) rfl) ?_
    · field_simp
      linear_combination e0
    · field_simp
      linear_combination F 0 0 g.c * el
    · field_simp
      linear_combination F 0 0 k * er
    · field_simp
      linear_combination F 0 g.c k * em
  rw [he]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) B.le) hsq

/- Multiplication of signed numbers in a sufficiently large base computes
the dot product. The lower digits may borrow, so round before reducing. -/
set_option maxHeartbeats 2400000 in
theorem centre (m : ℕ) (g v : ℕ → ℤ) (B : ℤ)
    (hm : m ≤ 78) (hB : B = 2^608)
    (hg : ∀ i ≤ m, |g i| ≤ 2^328) (hv : ∀ i ≤ m, |v i| ≤ 2^241) :
    ((((∑ i ∈ range (m+1), g i * B^(m-i)) * (∑ i ∈ range (m+1), v i * B^i) +
      B^m / 2) / B^m + B / 2) % B - B / 2) =
      ∑ i ∈ range (m+1), g i * v i := by
  let R := range (m+1)
  let A : ℤ := 2^569
  have ha : 0 < A := pow_pos (by decide : (0:ℤ)<2) 569
  have hbig : 2 * 79 * 79 * A < B := by rw [hB]; unfold A; decide +kernel
  have hb : 1 < B := by omega
  have hb0 : 0 < B := by omega
  have hp : 0 < B^m := by positivity
  have hm' : (R.card:ℤ) ≤ 79 := by simp [R]; omega
  have hc (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) : |g i * v j| ≤ A := by
    rw [abs_mul]
    have h := mul_le_mul (hg i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (hv j (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _) (by positivity)
    rw [← pow_add] at h
    exact h
  let lo (i j : ℕ) := if j < i then g i * v j * B^(m-i+j) else 0
  let up (i j : ℕ) := if i < j then g i * v j * B^(j-i-1) else 0
  let l := ∑ i ∈ R, ∑ j ∈ R, lo i j
  let u := ∑ i ∈ R, ∑ j ∈ R, up i j
  let w := ∑ i ∈ R, g i * v i
  have hw : |w| ≤ 79*A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_card_nsmul R (fun i => |g i * v i|) A (fun i hi => hc i i hi hi)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm' ha.le)
  have hlo (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) : |lo i j| * B ≤ A * B^m := by
    dsimp [lo]
    split
    · have hmi := mem_range.mp hi
      rw [abs_mul,abs_of_pos (by positivity : 0 < B^(m-i+j)),mul_assoc,← pow_succ]
      exact mul_le_mul (hc i j hi hj) (pow_le_pow_right₀ hb.le (by omega)) (by positivity) ha.le
    · rw [abs_zero, zero_mul]
      positivity
  have hsize : |l| * B ≤ 79 * (79 * (A * B^m)) := by
    have row (i : ℕ) (hi : i ∈ R) : |∑ j ∈ R, lo i j| * B ≤ 79 * (A * B^m) := by
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hb0.le).trans ?_
      rw [sum_mul]
      have h := sum_le_card_nsmul R (fun j => |lo i j| * B) (A * B^m) (hlo i · hi ·)
      rw [nsmul_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right hm' (by positivity))
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hb0.le).trans ?_
    rw [sum_mul]
    have h := sum_le_card_nsmul R (fun i => |∑ j ∈ R, lo i j| * B) (79 * (A * B^m)) row
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm' (by positivity))
  have hl : 2*|l| < B^m := by
    apply lt_of_mul_lt_mul_right _ hb0.le
    calc
      2 * |l| * B = 2 * (|l| * B) := mul_assoc _ _ _
      _ ≤ 2 * (79 * (79 * (A * B^m))) := mul_le_mul_of_nonneg_left hsize (by decide)
      _ = (2 * 79 * 79 * A) * B^m := by simp only [mul_assoc]
      _ < B * B^m := mul_lt_mul_of_pos_right hbig hp
      _ = B^m * B := mul_comm _ _
  have hpart (i j : ℕ) (hi : i ∈ R) :
      (g i * B^(m-i)) * (v j * B^j) = lo i j +
        (if i=j then g i * v j else 0)*B^m + up i j * (B * B^m) := by
    have hmi := mem_range.mp hi
    rw [mul_mul_mul_comm,← pow_add]
    rcases lt_trichotomy i j with hij|hij|hij
    · simp only [lo,up,hij,not_lt.mpr hij.le,hij.ne,if_false,if_true]
      rw [show m-i+j=j-i-1+(1+m) by omega,pow_add,pow_add B 1 m,pow_one]
      ring
    · subst j
      simp [lo,up,show m-i+i=m by omega]
    · simp [lo,up,hij,not_lt.mpr hij.le,Ne.symm hij.ne]
  have hprod :
      (∑ i ∈ R,g i * B^(m-i)) * (∑ j ∈ R,v j * B^j) =
        l + w * B^m + u * (B * B^m) := by
    rw [sum_mul]
    dsimp [l,w,u]
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    simp_rw [hpart i _ hi,sum_add_distrib,← sum_mul]
    rw [sum_ite_eq,if_pos hi]
  have hz : (l + B^m/2) / B^m = 0 := by
    have := abs_lt.mp (show |l| < B^m by omega)
    have h := abs_le.mp (le_refl |l|)
    apply Int.ediv_eq_zero_of_lt <;> omega
  have hcent : (w+B/2)%B=w+B/2 := by
    have := abs_le.mp hw
    apply Int.emod_eq_of_lt <;> omega
  rw [hprod,show l+w*B^m+u*(B*B^m)+B^m/2=(l+B^m/2)+(w+u*B)*B^m by ring,
      Int.add_mul_ediv_right _ _ hp.ne',hz,zero_add,
      show w+u*B+B/2=(w+B/2)+u*B by ring,Int.add_mul_emod_self_right,hcent]
  ring



/-- Group the even and odd terms before subtracting. -/
theorem regroup (q : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range ((q+1)/2), f (j*2+0)) - (∑ j ∈ range (q/2), f (j*2+1)) =
      ∑ j ∈ range q, (-1:ℤ)^j*f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ (fun j => (-1:ℤ)^j*f j), ← ih]
    by_cases h : q%2=0
    · rw [show (q+1+1)/2=(q+1)/2+1 by omega,
          sum_range_succ, show (q+1)/2=q/2 by omega,
          show q/2*2+0=q by omega]
      have hq : (-1:ℤ)^q=1 := by
        conv_lhs => rw [show q=2*(q/2) by omega,pow_mul]
        norm_num
      rw [hq]
      ring
    · rw [show (q+1+1)/2=(q+1)/2 by omega]
      rw [show (∑ j ∈ range ((q+1)/2),f (j*2+1)) =
            (∑ j ∈ range (q/2),f (j*2+1))+f q by
            rw [show (q+1)/2=q/2+1 by omega,sum_range_succ,show q/2*2+1=q by omega]]
      have hq : (-1:ℤ)^q= -1 := by
        conv_lhs => rw [show q=2*(q/2)+1 by omega,pow_succ,pow_mul]
        norm_num
      rw [hq]
      ring

/- This reindexing follows FermionJoint.dual by @bigdog69-lab. -/
theorem gather (m i : ℕ) (hi : i ≤ m) (c g : ℕ → ℤ) :
    (∑ j ∈ range (i+1), c j *
      ∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
    ∑ b ∈ range (m+1), g b *
      ∑ j ∈ range (i+1), if j ≤ b then c j * ((m-i).choose (b-j):ℤ) else 0 := by
  have move (j : ℕ) (hj : j ≤ i) :
      (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
    let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
    have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
      rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
      simp [f]
    rw [e]
    apply sum_subset
    · intro b hb
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      have := mem_range.mp ht
      exact mem_range.mpr (by omega)
    · intro b hb hn
      by_cases h : j ≤ b
      · have hlt : m-i < b-j := by
          by_contra e'
          exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
        simp [f,h,Nat.choose_eq_zero_of_lt hlt]
      simp [f,h]
  simp_rw [mul_sum]
  rw [sum_comm (s:=range (m+1))]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,move j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
  apply sum_congr rfl
  intro b _
  split <;> ring

theorem poly_bound {m h i : ℕ} (hm : m+h ≤ 78) (hi : i ≤ m) (b : ℕ) :
    |∑ j ∈ range (i+1), if j ≤ b then
      (-1:ℤ)^j * (i.choose j : ℤ) * ((h+i).choose j:ℤ) * ((m-i).choose (b-j):ℤ)
      else 0| ≤ 2^241 := by
  have ch {u : ℕ} (hu : u ≤ 78) (w : ℕ) : |(u.choose w : ℤ)| ≤ 2^78 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.choose_le_two_pow u w).trans (Nat.pow_le_pow_right (by decide) hu)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=(range (i+1)).card • (2^234:ℤ))
  · apply sum_le_card_nsmul
    intro j _
    split
    · simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      have h1 := mul_le_mul (ch (u:=i) (by omega) j) (ch (u:=h+i) (by omega) j)
        (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 (ch (u:=m-i) (by omega) (b-j))
        (abs_nonneg _) (by positivity)
      rw [← pow_add,← pow_add] at h2
      exact h2
    · simp
  · rw [card_range,nsmul_eq_mul]
    have hcard : ((i+1:ℕ):ℤ) ≤ 79 := by omega
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (2:ℤ)^234)).trans
      (by decide +kernel)



/- The packed integer is evaluated in base 2^608. The exponent 608
allows both the coefficient bound and carry from all lower positions. -/
set_option maxHeartbeats 3200000 in
theorem value_correct (m h i : ℕ) (g : ℕ → ℤ)
    (hm : m+h ≤ 78) (hi : i ≤ m) (hg : ∀ j ≤ m, |g j| ≤ 2^328) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
  let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
  let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
  let radix (i : ℕ) : ℤ := ((1 <<< (608*i) : ℕ) : ℤ)
  let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
  let halfPoly (h i r : ℕ) : ℕ :=
    totalN ((i+2-r)/2) fun k =>
      let j := k*2+r
      (bin i j * bin (h+i) j) <<< (608*j)
  let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
  let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
  let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)
  let value (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    (((rev m g * block m h i + radix m / 2) / radix m + radix 1 / 2) % radix 1) - radix 1 / 2
  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    total (i+1) fun j =>
      ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
        total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)
  value m h i g = weight m h i g := by
  intro fac bin total radix totalN halfPoly poly rev block value weight
  have fac_eq (n : ℕ) : fac n=n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change fac n * (n+1) = _
      rw [ih,Nat.factorial_succ,Nat.mul_comm]

  have bin_eq (n j : ℕ) : bin n j=n.choose j := by
    unfold bin
    split
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

  have total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total n f + f n = _
      rw [ih,sum_range_succ]

  have totalN_eq (n : ℕ) (f : ℕ → ℕ) : totalN n f = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp [totalN]
    | succ n ih =>
      change totalN n f + f n = _
      rw [ih,sum_range_succ]
  let B : ℤ := 2^608
  let c (j : ℕ) := (-1:ℤ)^j * (i.choose j:ℤ) * ((h+i).choose j:ℤ)
  let v (b : ℕ) := ∑ j ∈ range (i+1),
     if j ≤ b then c j * ((m-i).choose (b-j):ℤ) else 0
  have rad (t : ℕ) : radix t = B^t := by
    simp only [radix, Nat.shiftLeft_eq,one_mul,pow_mul,Int.natCast_pow,Nat.cast_ofNat,B]
  have rev_eq : rev m g = ∑ b ∈ range (m+1), g b * B^(m-b) := by
    simp only [rev,total_eq,rad]
  let p (j : ℕ) := (i.choose j:ℤ) * ((h+i).choose j:ℤ) * B^j
  have half_eq (r : ℕ) :
      Int.ofNat (halfPoly h i r) = ∑ k ∈ range ((i+2-r)/2), p (k*2+r) := by
    change (↑(halfPoly h i r) : ℤ) = _
    simp only [halfPoly,totalN_eq,bin_eq,Nat.shiftLeft_eq,pow_mul, Nat.cast_sum,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,p,B]
  have poly_eq : poly h i = ∑ j ∈ range (i+1), c j * B^j := by
    unfold poly
    rw [half_eq,half_eq,show i+2-0=(i+1)+1 by omega,show i+2-1=i+1 by omega,
      regroup (i+1) p]
    apply sum_congr rfl
    intro j _
    simp only [c,p,mul_assoc]
  have factor : ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)=(B+1)^(m-i) := by
    simp only [Nat.shiftLeft_eq,one_mul,Int.natCast_pow,Int.natCast_add,Int.natCast_one,
      Nat.cast_ofNat,B]
  have block_eq : block m h i = ∑ b ∈ range (m+1), v b * B^b := by
    unfold block
    rw [poly_eq,factor]
    conv_rhs => enter [2,b]; rw [mul_comm]
    unfold v
    rw [← gather m i hi c (fun t => B^t)]
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [add_pow,mul_assoc,mul_sum]
    simp only [one_pow,mul_one,pow_add,← mul_assoc]
  have slow_eq : weight m h i g = ∑ b ∈ range (m+1), g b * v b := by
    simp only [weight,total_eq,bin_eq]
    exact gather m i hi c g
  unfold value
  rw [rev_eq,block_eq,rad,rad,pow_one,slow_eq]
  exact centre m g v B (by omega) rfl hg (fun b _ => poly_bound hm hi b)


def radixN (i : ℕ) : ℤ := ((1 <<< (608*i) : ℕ) : ℤ)

def sumN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q

def halfN (h i r : ℕ) : ℕ :=
  sumN ((i+2-r)/2) fun k =>
    let j := k*2+r
    (binN i j * binN (h+i) j) <<< (608*j)

def polyN (h i : ℕ) : ℤ := Int.ofNat (halfN h i 0) - Int.ofNat (halfN h i 1)

def revN (m : ℕ) (g : ℕ → ℤ) := addZ (m+1) fun j => g j * radixN (m-j)

def blockN (m h i : ℕ) : ℤ :=
  polyN h i * ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)

def valueN (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  (((revN m g * blockN m h i + radixN m / 2) / radixN m + radixN 1 / 2)
    % radixN 1) - radixN 1 / 2

def slowN (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  addZ (i+1) fun j =>
    ((-1:ℤ)^j * (binN i j:ℤ) * (binN (h+i) j:ℤ)) *
      addZ (m-i+1) fun t => g (j+t) * (binN (m-i) t:ℤ)

def fastRow (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  (allN (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 328))) &&
  (allN (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ valueN m (y-x) i g))

lemma fastRow_sound {m y x T : ℕ} (g : ℕ → ℤ)
    (hm : m+y ≤ 78) (ok : fastRow m y x g T=true)
    (i : ℕ) (hi : i < m+1) (he : ¬ (x=y ∧ i%2 ≠ x%2)) :
    (if x=m ∧ i=m then (T:ℤ) else 0) ≤ slowN m (y-x) i g := by
  unfold fastRow at ok
  rw [Bool.and_eq_true] at ok
  have hg (b : ℕ) (hb : b ≤ m) : |g b| ≤ 2^328 := by
    have e := of_decide_eq_true (allN_ok ok.1 b (Nat.lt_succ_of_le hb))
    rw [Nat.shiftLeft_eq,one_mul] at e
    rw [← Int.natCast_natAbs]
    exact_mod_cast e
  have hh : valueN m (y-x) i g = slowN m (y-x) i g :=
    value_correct m (y-x) i g (by omega) (by omega) hg
  have h := allN_ok ok.2 i hi
  rw [if_neg he,decide_eq_true_eq,hh] at h
  exact h

/- The following dual argument is adapted from FermionJoint.dual
by @bigdog69-lab in PR 400483, Apache 2.0. In this version the admissible
vectors can be corrected by any additional inequality with nonnegative
mass. The row test uses the fast integer dot product. -/
def entry (n : ℕ) (P : Vec3Z) (x y b : ℕ) : ℤ :=
  if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then P y x b else 0

def charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
  if n ≤ y+y then T y else 0

def origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
  (S:ℤ)*(binN n k:ℤ)-addZ (n+1) (fun y => (charge n T y:ℤ)*(binN n y:ℤ))

def baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
  (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

def excess (G : Vec3Z) (n k S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (x y b : ℕ) : ℤ :=
  entry n P x y b + G x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

def sum6 (G : Vec3Z) (x y z : ℕ) : ℤ :=
  G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

def lane (G : Vec3Z) (n k S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (y : ℕ) : Bool :=
  (allN (min y (n-y)+1) fun x => fastRow (n-y) y x (P y x) (charge n T y)) &&
  (allN (min y (n-y)+1) fun b => allN (b+1) fun x =>
    decide (sum6 (excess G n k S T P) x b y = 0))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
theorem norm_dual {n k : ℕ} (hn : n ≤ 78) (hk : k ≤ n) (D : Vec3R) (G : Vec3Z)
    (hG : 0 ≤ Mass3 n D G)
    (hzero : ∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → D x y z=0)
    (normD : D 0 0 0 = 1)
    (d12 : ∀ x y z, D x y z = D y x z) (d23 : ∀ x y z, D x y z = D x z y)
    (rows : ∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), D y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*D y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) 
    (S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (hS : 0<S)
    (h : ∀ y : Fin (n+1), lane G n k S T P y.val=true) :
    D k 0 0 ≤ (n.choose k:ℝ) := by
  have dP (x : ℕ) : D 0 0 x = D x 0 0 := by
    rw [d23 0 0 x,d12 0 x 0]
  have move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
      (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
    let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
    have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
      rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
      simp [f]
    rw [e]
    apply sum_subset
    · intro b hb
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      have := mem_range.mp ht
      exact mem_range.mpr (by omega)
    · intro b hb hn
      by_cases h : j ≤ b
      · have hlt : m-i < b-j := by
          by_contra e'
          exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
        simp [f,h,Nat.choose_eq_zero_of_lt hlt]
      simp [f,h]

  /- Compute all coefficients with two short one-dimensional sums. -/
  have weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
      slowN m (y-x.val) i.val g =
        ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
    unfold slowN AquilaGeneral.V
    simp_rw [addZ_eq,binN_eq,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ)]
    let C (j : ℕ) := (-1:ℤ)^j * (i.val.choose j:ℤ) * ((y-x.val+i.val).choose j:ℤ)
    let f (j b : ℕ) := g b * (if j ≤ b then C j * ((m-i.val).choose (b-j):ℤ) else 0)
    change _ = ∑ j : Fin (m+1),∑ b : Fin (m+1),f j.val b.val
    have hf (j : ℕ) : (∑ b : Fin (m+1),f j b.val) = ∑ b ∈ range (m+1),f j b :=
      Fin.sum_univ_eq_sum_range (f j) (m+1)
    simp_rw [hf]
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b ∈ range (m+1),f j b)]
    trans ∑ j ∈ range (i.val+1),∑ b ∈ range (m+1),f j b
    · apply sum_congr rfl
      intro j hj
      have hji : j ≤ i.val := by have := mem_range.mp hj; omega
      rw [← Finset.mul_sum,move_sum hji (by omega : i.val ≤ m) g,Finset.mul_sum]
      apply sum_congr rfl
      intro b hb
      dsimp [f,C]
      split <;> ring
    · apply sum_subset (range_mono (by omega))
      intro j _ hj
      have hlt : i.val < j := by simp at hj; omega
      simp [f,C,Nat.choose_eq_zero_of_lt hlt]

  have local_bound {m y : ℕ} (he : m+y=n) (x : Fin (m+1)) (hx : x.val ≤ y)
      (g : ℕ → ℤ) (T : ℕ) (ok : fastRow m y x.val g T=true) :
      (if x.val=m then (T:ℝ) * (2*D y 0 0 - ((m+y).choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (m+1),(g b:ℝ)*D y x.val b := by
    obtain ⟨u,hu,hw,hlast,hpar⟩ := rows m y he x hx
    let W (i : Fin (m+1)) : ℤ := slowN m (y-x.val) i.val g
    let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
    have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (W i:ℝ) := by
      by_cases e : x.val=y ∧ i.val%2 ≠ x.val%2
      · rw [hpar i e]
        simp
      apply mul_le_mul_of_nonneg_left _ (hu i)
      have h := fastRow_sound g (he ▸ hn : m+y ≤ 78) ok i.val i.isLt e
      dsimp [W,Q]
      by_cases he : x.val=m ∧ i=Fin.last m
      · have h' : x.val=m ∧ i.val=m := ⟨he.1,congrArg Fin.val he.2⟩
        rw [if_pos he]
        rw [if_pos h'] at h
        exact_mod_cast h
      · have h' : ¬ (x.val=m ∧ i.val=m) := fun hh => he ⟨hh.1,Fin.ext hh.2⟩
        rw [if_neg he]
        rw [if_neg h'] at h
        exact_mod_cast h
    have h2 : (∑ i,u i*Q i) ≤ ∑ i,u i*(W i:ℝ) := sum_le_sum fun i _=>h1 i
    refine le_trans ?_ (h2.trans_eq ?_)
    · by_cases e : x.val=m
      · simp only [Q, e, true_and, if_true, mul_ite, mul_zero, sum_ite_eq',mem_univ]
        rw [mul_comm (u _)]
        exact mul_le_mul_of_nonneg_left (hlast e) (by positivity)
      · simp [Q,e]
    · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*D y x.val b)]
      simp_rw [hw,W,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      ring

  let Mass (F : ℕ → ℕ → ℕ → ℤ) : ℝ :=
    ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ b ∈ range (n+1),
      (F x y b:ℝ)*D x y b

  let Reward (T : ℕ → ℕ) : ℝ :=
    ∑ y ∈ range (n+1), (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ))

  have one_line {x y S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (hy : y ≤ n) (h : lane G n k S T P y=true) :
      (if x=n-y then (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hy
    rw [Nat.add_sub_cancel]
    by_cases v : x ≤ y ∧ x ≤ m
    · have ok : fastRow m y x (P y x) (charge (m+y) T y)=true := by
        unfold lane at h
        rw [Nat.add_sub_cancel,Bool.and_eq_true] at h
        exact allN_ok (m:=min y m+1) (f:=fun c=>fastRow m y c (P y c) (charge (m+y) T y)) h.1 x (by omega)
      have hl := local_bound (m:=m) (y:=y) rfl (⟨x,by omega⟩ : Fin (m+1)) v.1 (P y x)
        (charge (m+y) T y) ok
      refine hl.trans_eq ?_
      calc
        _ = ∑ b ∈ range (m+1),(entry (m+y) P x y b:ℝ)*D x y b := by
          apply sum_congr rfl
          intro b hb
          have := mem_range.mp hb
          unfold entry
          rw [if_pos (by omega : x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y),d12 y x b]
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro b _ hb
          simp only [mem_range] at hb
          unfold entry
          rw [if_neg (by omega : ¬ (x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y))]
          simp
    · have he (b : ℕ) : entry (m+y) P x y b=0 := by
        exact if_neg (by omega)
      simp only [he,Int.cast_zero,zero_mul,sum_const_zero]
      split
      · unfold charge
        rw [if_neg (by omega)]
        simp
      exact le_rfl

  have mass_lower {S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ y : Fin (n+1), lane G n k S T P y.val=true) :
      Reward T ≤ Mass (entry n P) := by
    unfold Mass Reward
    rw [sum_comm (f:=fun x y => ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b)]
    apply sum_le_sum
    intro y hy
    have hy' := mem_range.mp hy
    have hl := sum_le_sum (s:=range (n+1)) (fun x _ =>
      one_line (x:=x) T P (Nat.le_of_lt_succ hy') (h ⟨y,hy'⟩))
    have mem : n-y ∈ range (n+1) := mem_range.mpr (by omega)
    simpa only [sum_ite_eq',mem,if_true] using hl

  let s12 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G y x b
  let s23 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G x b y

  have mass_add (F G : ℕ → ℕ → ℕ → ℤ) :
      Mass (F+G) = Mass F+Mass G := by
    simp only [Mass,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

  have mass12 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s12 G)=Mass G := by
    unfold Mass
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d12 y x b]

  have mass23 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s23 G)=Mass G := by
    unfold Mass
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d23 x b y]

  have mass_orbit (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (sum6 G)=6*Mass G := by
    change Mass (G+s12 G+s12 (s23 G)+s12 (s23 (s12 G))+s23 (s12 G)+s23 G) = _
    simp only [mass_add,mass12,mass23]
    ring

  have orbit_sorted {x y z S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ t : Fin (n+1), lane G n k S T P t.val=true)
      (hxy : x ≤ y) (hyz : y ≤ z) (hzn : y+z ≤ n) :
      sum6 (excess G n k S T P) x y z = 0 := by
    have ok := h ⟨z,by omega⟩
    unfold lane at ok
    rw [Bool.and_eq_true] at ok
    have h1 := allN_ok (m:=min z (n-z)+1) (f:=fun b=>allN (b+1) fun a=>
      decide (sum6 (excess G n k S T P) a b z=0)) ok.2 y (by omega)
    exact of_decide_eq_true (allN_ok (m:=y+1) (f:=fun a=>decide (sum6 (excess G n k S T P) a y z=0)) h1 x (by omega))

  have orbit_valid {x y z S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ t : Fin (n+1), lane G n k S T P t.val=true)
      (h1 : x+y ≤ n) (h2 : y+z ≤ n) (h3 : z+x ≤ n) :
      sum6 (excess G n k S T P) x y z = 0 := by
    have h12 (a b c : ℕ) : sum6 (excess G n k S T P) a b c = sum6 (excess G n k S T P) b a c := by
      unfold sum6; ring
    have h23 (a b c : ℕ) : sum6 (excess G n k S T P) a b c = sum6 (excess G n k S T P) a c b := by
      unfold sum6; ring
    rcases le_total x y with ha|ha
    · rcases le_total y z with hb|hb
      · exact orbit_sorted T P h ha hb h2
      rw [h23 x y z]
      rcases le_total x z with hc|hc
      · exact orbit_sorted T P h hc hb (by omega)
      rw [h12 x z y]
      exact orbit_sorted T P h hc ha (by omega)
    rw [h12 x y z]
    rcases le_total x z with hb|hb
    · exact orbit_sorted T P h ha hb (by omega)
    rw [h23 y x z]
    rcases le_total y z with hc|hc
    · exact orbit_sorted T P h hc hb h3
    rw [h12 y z x]
    exact orbit_sorted T P h hc ha (by omega)

  have mass_excess {S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ t : Fin (n+1), lane G n k S T P t.val=true) :
      Mass (excess G n k S T P)=0 := by
    have hz : Mass (sum6 (excess G n k S T P)) = 0 := by
      unfold Mass
      apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro y _
      apply sum_eq_zero
      intro z _
      by_cases hv : x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n
      · rw [orbit_valid T P h hv.1 hv.2.2 (by omega),Int.cast_zero,zero_mul]
      rw [hzero x y z hv,mul_zero]
    rw [mass_orbit] at hz
    linarith only [hz]

  let Principal (n k S : ℕ) (T : ℕ → ℕ) (x y b : ℕ) : ℤ :=
    if x=0 ∧ y=0 then baseline n k S T b else 0

  have mass_principal (k S : ℕ) (T : ℕ → ℕ) (hk : k ≤ n)
      :
      Mass (Principal n k S T) =
        Reward T + (S:ℝ) * ((n.choose k:ℝ) - D k 0 0) := by
    have z : 0 ∈ range (n+1) := by simp
    have mk : k ∈ range (n+1) := mem_range.mpr (by omega)
    have hs : Mass (Principal n k S T) =
        ∑ b ∈ range (n+1), (baseline n k S T b:ℝ)*D 0 0 b := by
      unfold Mass
      rw [sum_eq_single_of_mem 0 z]
      · rw [sum_eq_single_of_mem 0 z]
        · simp [Principal]
        · intro y _ hy
          simp [Principal,hy]
      · intro x _ hx
        simp [Principal,hx]
    rw [hs]
    simp only [baseline,Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_natCast,
      Int.cast_mul,Int.cast_ofNat,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_sub_distrib,sum_ite_eq',z,mk,if_true,normD,mul_one,dP]
    simp only [origin,addZ_eq,binN_eq,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_natCast,
      Reward,mul_sub,sum_sub_distrib,← mul_assoc]
    have aux (y : ℕ) : (2:ℝ) * (charge n T y:ℝ) = (charge n T y:ℝ) * 2 := mul_comm _ _
    simp_rw [aux]
    ring

  have hp := mass_excess T P h
  have hl := mass_lower T P h
  have hu : entry n P + G = excess G n k S T P + Principal n k S T := by
    funext x y b
    simp [excess,Principal]
  have hw := congrArg Mass hu
  rw [mass_add,mass_add,hp,zero_add,mass_principal k S T hk] at hw
  change 0 ≤ Mass G at hG
  have hpos : 0 < (S:ℝ) := by exact_mod_cast hS
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hl,hw,hG]

/- Each packet contains a header and integer payload. The first
coefficient is stored exactly. The other fields are signed integer
mantissas with shifts. Only the reconstructed integer values enter
the proof. The checker verifies each row and each orbit independently. -/

def digitsZ (w u j : ℕ) : ℤ :=
  (((u >>> (w*j)) % (1 <<< w):ℕ):ℤ)-((1 <<< (w-1):ℕ):ℤ)

def packet43 (k S : ℕ) (T : ℕ → ℕ) (G : Vec3Z)
    (packet : ℕ → ℕ × ℕ) : Vec3Z :=
  let codeAt (y x : ℕ) : ℕ := (packet y).1 >>> (43*x)
  let pos (y x : ℕ) : ℕ := codeAt y x % 131072
  let zw (y x : ℕ) : ℕ := (codeAt y x >>> 17) % 512
  let cw (y x : ℕ) : ℕ := (codeAt y x >>> 26) % 32
  let bi (y x : ℕ) : ℕ := (codeAt y x >>> 31) % 64
  let ew (y x : ℕ) : ℕ := (codeAt y x >>> 37) % 64
  let decode (a u : ℕ) : ℤ := ((a % (1 <<< u) : ℕ) : ℤ) - ((1 <<< (u-1) : ℕ) : ℤ)
  let read (q u : ℕ) : ℤ := decode (q >>> 9) u * ((1 <<< (q%512) : ℕ) : ℤ)
  let data (y x : ℕ) : ℕ := (packet y).2 >>> pos y x
  let first (y x : ℕ) : ℤ := decode (data y x) (zw y x)
  let more (y x : ℕ) : ℕ := data y x >>> zw y x
  let tail (y x : ℕ) : ℕ := more y x >>> (if bi y x=0 then 0 else ew y x+9)
  let field (y x b : ℕ) : ℤ :=
    read (tail y x >>> ((cw y x+9)*(b-(if x=0 then y else x)-1))) (cw y x) +
      (if 0<x ∧ b≤y ∧ bi y b=x then read (more y b) (ew y b) else 0)
  let fix (y x b : ℕ) : ℤ :=
    if y+x=k+k then G y x b
    else if b=0 ∧ (y=k ∨ x=0) then G 0 x y else 0
  fun y x b =>
    if b=0 then first y x
    else if y=0 then 2*(T b:ℤ)-(if b=k then (S:ℤ) else 0)-first b 0-fix b 0 0
    else if x=0 then
      if y<b then field y 0 b else -first y b-(if b<y then field b 0 y else 0)-fix y b 0
    else if x<b then field y x b
    else -(if b<x then field y b x else 0)-(if x<y then field x b y else 0)-fix y x b

/- The correction table vanishes away from the boundary. Testing that
condition first avoids unfolding most of the integer packet. -/
def screen (k : ℕ) (G : Vec3Z) (x y b : ℕ) : ℤ :=
  if x=0 then (if y=0 ∨ b=k then G x y b else 0)
  else if x+y=k+k then G x y b else 0

lemma screen_add {k : ℕ} (G H : Vec3Z)
    (hg : screen k G=G) (hh : screen k H=H) :
    screen k (G+H)=G+H := by
  calc
    _ = screen k G + screen k H := by
      funext x y b
      simp only [screen,Pi.add_apply]
      split_ifs <;> simp
    _ = _ := by rw [hg,hh]

lemma screen_single (k : ℕ) (g : NormCode) (hc : 0<g.c) (hk : g.c≤k) :
    screen k (correction k g)=correction k g := by
  funext x y b
  unfold screen
  split_ifs with hx hy hz
  · rfl
  · have h1 : x≠k+k-g.c := by omega
    have h2 : x≠k := by omega
    simp [correction,spot,stripe,h1,h2,not_or.mp hy |>.1,not_or.mp hy |>.2]
  · rfl
  · have h1 : ¬ (x=k+k-g.c ∧ y=g.c ∧ b≤g.c) := by omega
    have h2 : ¬ (x=k ∧ y=k ∧ b≤k) := by omega
    simp [correction,spot,stripe,h1,h2,hx]

def stepD (r s : ℕ) (a b : ℤ) : ℤ :=
  ((↑(r+s+1):ℤ)*a - ((↑((1 <<< 608 : ℕ)+1):ℤ)*s)*b) / (↑(r+1):ℤ)

def stackD (h i : ℕ) : ℤ × ℤ :=
  Nat.rec (1,1) (fun r z =>
    let w := stepD r (h+r) z.1 z.2
    (stepD (h+r) (r+1) w z.1, w)) i

def blockD (m h i : ℕ) : ℤ :=
  (stackD h i).1 * ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)

def valueD (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  (((revN m g * blockD m h i + radixN m / 2) / radixN m + radixN 1 / 2)
    % radixN 1) - radixN 1 / 2

def rowD (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  (allN (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 328))) &&
  (allN (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ valueD m (y-x) i g))
def delannoyP (z : ℤ) (r s : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), (r.choose j:ℤ)*(s.choose j:ℤ)*z^j

theorem delannoy_comm (z : ℤ) (r s : ℕ) : delannoyP z r s = delannoyP z s r := by
  have aux (r s n : ℕ) (h : r ≤ n) : delannoyP z r s =
      ∑ j ∈ range (n+1), (r.choose j:ℤ)*(s.choose j:ℤ)*z^j := by
    refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
    intro i _ ht
    have e : r < i := by simp at ht; omega
    rw [Nat.choose_eq_zero_of_lt e]
    simp
  rw [aux r s (r+s) (by omega),aux s r (r+s) (by omega)]
  exact sum_congr rfl fun j _ => by rw [mul_comm (r.choose j:ℤ)]

set_option maxHeartbeats 1300000 in
theorem delannoy_step (z : ℤ) (r s : ℕ) :
    (↑(r+1):ℤ) * delannoyP z (r+1) s =
    (↑(r+s+1):ℤ) * delannoyP z r s - (1-z)*s*delannoyP z r (s-1) := by
  cases s with
  | zero =>
    have h (r : ℕ) : delannoyP z r 0=1 := by
      unfold delannoyP
      rw [sum_range_succ']
      simp
    rw [h,h]
    simp
  | succ s =>
    have hh (t : ℕ) :
        delannoyP z r t =
        (∑ j ∈ range (r+1), (r.choose (j+1):ℤ)*(t.choose (j+1):ℤ)*z^(j+1))+1 := by
      let f (i : ℕ) := (r.choose i:ℤ)*(t.choose i:ℤ)*z^i
      have e := sum_range_succ' f (r+1)
      rw [sum_range_succ f (r+1)] at e
      simpa [f,Nat.choose_succ_self,delannoyP] using e
    have e1 : delannoyP z (r+1) (s+1) - delannoyP z r (s+1) =
        ∑ j ∈ range (r+1), (r.choose j:ℤ)*((s+1).choose (j+1):ℤ)*z^(j+1) := by
      rw [hh]
      unfold delannoyP
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,add_sub_add_right_eq_sub,
        ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ',Nat.cast_add]
      ring
    have e2 : delannoyP z r (s+1) - delannoyP z r s =
        ∑ j ∈ range (r+1), (r.choose (j+1):ℤ)*(s.choose j:ℤ)*z^(j+1) := by
      rw [hh,hh s,add_sub_add_right_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ',Nat.cast_add]
      ring
    have eq : (↑(r+1):ℤ) * (delannoyP z (r+1) (s+1) - delannoyP z r (s+1)) =
        (↑(s+1):ℤ) * ((delannoyP z r (s+1) - delannoyP z r s) + z*delannoyP z r s) := by
      rw [e1,e2]
      unfold delannoyP
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have u := congrArg (fun q : ℕ => (q:ℤ)) (Nat.add_one_mul_choose_eq r j)
      have v := congrArg (fun q : ℕ => (q:ℤ)) (Nat.add_one_mul_choose_eq s j)
      simp only [Nat.cast_mul] at u v
      rw [Nat.choose_succ_succ' r j] at u
      rw [Nat.cast_add (r.choose j) (r.choose (j+1))] at u
      rw [pow_succ]
      linear_combination
        ((↑((s+1).choose (j+1)):ℤ)*z^j*z)*u -
        (((↑(r.choose j):ℤ)+r.choose (j+1))*z^j*z)*v
    rw [Nat.succ_sub_one]
    push_cast at eq ⊢
    linear_combination eq

def Zbase : ℤ := -((1 <<< 608 : ℕ):ℤ)

lemma stepD_val (r s : ℕ) :
    stepD r s (delannoyP Zbase r s) (delannoyP Zbase r (s-1)) =
    delannoyP Zbase (r+1) s := by
  unfold stepD
  rw [show (↑((1 <<< 608 : ℕ)+1):ℤ) = 1-Zbase by
        unfold Zbase; rw [Nat.cast_add,Nat.cast_one]; ring,
      ← delannoy_step, Int.mul_ediv_cancel_left _ (by positivity)]

lemma stackD_val (h i : ℕ) :
    stackD h i = (delannoyP Zbase i (h+i),delannoyP Zbase i (h+i-1)) := by
  induction i with
  | zero =>
    change ((1,1) : ℤ × ℤ)=_
    simp [delannoyP]
  | succ i ih =>
    change (stepD (h+i) (i+1) (stepD i (h+i) (stackD h i).1 (stackD h i).2) (stackD h i).1,
      stepD i (h+i) (stackD h i).1 (stackD h i).2)=_
    rw [ih]
    dsimp only
    rw [stepD_val,delannoy_comm Zbase (i+1) (h+i),delannoy_comm Zbase i (h+i)]
    have he := stepD_val (h+i) (i+1)
    rw [Nat.add_sub_cancel] at he
    rw [he,delannoy_comm Zbase (h+i+1) (i+1),delannoy_comm Zbase (h+i) (i+1)]
    rw [← Nat.add_assoc,Nat.add_sub_cancel]

lemma polyD_eq (h i : ℕ) : polyN h i = delannoyP Zbase i (h+i) := by
  have sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ a ∈ range n, f a := by
    induction n with
    | zero => simp [sumN]
    | succ n ih =>
      change sumN n f + f n = _
      rw [ih,sum_range_succ]
  let p (j : ℕ) := (i.choose j:ℤ)*((h+i).choose j:ℤ)*(2^608:ℤ)^j
  have half_eq (r : ℕ) :
      Int.ofNat (halfN h i r) = ∑ k ∈ range ((i+2-r)/2), p (k*2+r) := by
    change (↑(halfN h i r) : ℤ) = _
    simp only [halfN,sumN_eq,binN_eq,Nat.shiftLeft_eq,pow_mul,Nat.cast_sum,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,p]
  unfold polyN delannoyP
  rw [half_eq,half_eq,show i+2-0=(i+1)+1 by omega,show i+2-1=i+1 by omega,
      regroup (i+1) p]
  apply sum_congr rfl
  intro j _
  rw [show Zbase=(-1:ℤ)*(2^608) by
        simp only [Zbase,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,neg_one_mul],
      mul_pow]
  unfold p
  ac_rfl

lemma blockD_eq (m h i : ℕ) : blockD m h i = blockN m h i := by
  simp only [blockD,stackD_val,←polyD_eq,blockN]

lemma valueD_eq (m h i : ℕ) (g : ℕ → ℤ) : valueD m h i g = valueN m h i g := by
  simp only [valueD,blockD_eq,valueN]

lemma rowD_eq (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) :
    rowD m y x g T = fastRow m y x g T := by
  simp only [rowD,valueD_eq,fastRow]

/- The two parts of the lane are checked on short consecutive intervals.
This bounds the size of the kernel's reduction work for a single theorem. -/
def squareCheck (G : Vec3Z) (n k S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (y b : ℕ) : Bool :=
  rowD (n-y) y b (P y b) (charge n T y) &&
    allN (b+1) fun x => decide (sum6 (excess G n k S T P) x b y=0)

def segmentCheck (f : ℕ → Bool) (a w : ℕ) : Bool :=
  allN w fun i => f (i+a)

lemma allN_intro {m : ℕ} {f : ℕ → Bool}
    (h : ∀ i, i < m → f i=true) : allN m f=true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (allN m f && f m)=true
    rw [Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)), h m (by omega)⟩

lemma segment_join {f : ℕ → Bool} {a p q : ℕ}
    (h : segmentCheck f a p=true) (e : segmentCheck f (p+a) q=true) :
    segmentCheck f a (p+q)=true := by
  unfold segmentCheck at h e ⊢
  apply allN_intro
  intro i hi
  by_cases lt : i < p
  · exact allN_ok h i lt
  have ha := allN_ok e (i-p) (by omega)
  change f (i-p+(p+a))=true at ha
  rwa [show i-p+(p+a)=i+a by omega] at ha

lemma lane_segment {G : Vec3Z} {n k S : ℕ} {T : ℕ → ℕ} {P : Vec3Z} {y : ℕ}
    (h : segmentCheck (squareCheck G n k S T P y) 0 (min y (n-y)+1)=true) :
    lane G n k S T P y=true := by
  unfold segmentCheck at h
  have e (i : ℕ) (hi : i < min y (n-y)+1) :
      fastRow (n-y) y i (P y i) (charge n T y)=true ∧
        (allN (i+1) fun x => decide (sum6 (excess G n k S T P) x i y=0))=true := by
    have r := allN_ok h i hi
    change squareCheck G n k S T P y i=true at r
    rwa [squareCheck,rowD_eq,Bool.and_eq_true] at r
  rw [lane,Bool.and_eq_true]
  exact ⟨allN_intro (fun i hi => (e i hi).1),allN_intro (fun i hi => (e i hi).2)⟩

namespace Cut37

def norm37by1 : NormCode :=
  ⟨1,
   7,
   (digitsZ 2 15),
   (digitsZ 5 264),
   1703626446940856566787534813366046622257778390254361614479046921828889837188171483217182757174,
   1,
   6177349496607545911171601233265285052306704443062315214101024138551554549644309798145504677512924,
   23850770257171991935025487387124652711608897463561062602706656905604457720634400765040558600436,
   (-8086254419135097564848257820153614125092398007876992175839697817272982749416),
   (-31221059533340145038024161467774571911553660262073328864245937518428504824),
   (digitsZ 305 623860787416941124054473853655191725278666986254664298425203953953788691110216162339380778584900282872642755062201634610407530569763722349928625430581384177083342275175273354901350847),
   (digitsZ 182 57269738772744961189426561984265018301948077982826650903595229892564510476138017940456055934933089230865749065775197411375130758873252366093550616372207574905204336308970121027386651667522792785180093961592463280059808955592523237550974041079513669686667862530231995518837558737433965713282462164781702585176382813674157563130223770251539211927798665273678808567785954390171674828487929965309391784333857790048231917368068609148724747264158066052443246960785202377612221120166089396133356295867897871497127260324951501224435060031973772808961085393803640359119348379952233627794253553436853492359253116625720785235937219402384133761856147736274558092074350878951729424324725985378671487074742342995649593927974224525840314668682862497589659576371836885235281190956577258207142348245740254466385663099013573066506547312857698295016745349393486106631211483501143949493228970419772555504842278624087827523368140578412241555560486378043279522679212011542697704330536490787945948455713870285867777821257321358698381138058069238616266431408048354294142684325554859734130465950481387189452085735795285750522405686319961983023353427127920024995708805208883332414586047362110531897473205463298303391785110859912889316608244673743975024821288113407101178144102433589879836195523531099940768146417466967527602540756402028034301027525946856316298993922321373634836341014103795944537250691705125882005037964929567605091464923583592807431724299406643603753957783360266659740923637998203519631536078021807363434371848657626334828160387865228494448901617609120664520563579038226576999619873361131757044135833451652275768186948334907380779861786939518328050875694110000401418603265837861288019518421323259390662372895235552890492359860810114923602681182588082719310680478265345036166209486130894757892611498267939215355975935056306588601714990921322312649625997340939514623445951864696620753356083063043317616367676278422453317384535173495445752706102373249733702602242972511309538353280224128951043383672205665305882628052271392758152038908217303799954789368624860002447710309983149993824894979068)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm37by1_valid : testNorm 37 norm37by1 = true := by decide +kernel

def norm37by5 : NormCode :=
  ⟨5,
   26409546240,
   (digitsZ 51 65187327458011344619797076988106070982356098934555734192193075830143784939097892664012995652),
   (digitsZ 42 550108659942163547854880215690016608640723725271308010207335429430670397440),
   2309068693784709442274129542195755106665348874560710345653524695953216,
   11,
   2358458646776654490146875582176724265351563401174915034857004589061557593741947959823395350118400,
   41830976457937599152271141387503176449284082719105398329523421253558579199353806231961600,
   (-3087262047471735127369987738229387638417603757234252042713892693481200025600),
   (-1011792775249898526935749807942632462786131244384486650586161636966400),
   (digitsZ 283 7044179198392865828021192948815442496318972249596004687888209313442280640859066433504069239372277063490871483155169837673096313705358249814614421077584676025189078480016191575385179398740331900689042574213106957921701750792605180118249442683662934659461562935988280168650033746038387240900631364114639197939669284104641072867948145383218790498467490464665033677890399551627599869421853298491851053902193571983560795247488658504072390904846925372034284467745312153846428912562773152416073499962855849847665112416),
   (digitsZ 189 5030236068827585135919095144786924401521708222432106583035725514291144790064380773669956346346465556022325658853424305294100078289146251617678527236710229201473760133899005054054785347073969699826345147590194903539265225343183189445165077061340088575065403553966437351488956095142391817166496393053727194671732012560030495998999593369384591866997732901557865544319379146467348576614552378224936044350494576983239746379738197439341605141916544518493414378503609570157732425256826756629275934114545387764510621030887978218515309981508376561460713109389003201687907336025621042872197713438456731606249591945290734420468439047770494625526489255801066336697159960036859361011338027190453320874767433529306018903755119208811238256260714527145084451423211383425572884063349813640869681586892336757095250748098363243328314379869999943504628622384853521779314408894741679262482355958957821994567003330572519832152593530043992410890308718945204495863576844326763364812793163925790812030542048021219258254770008004347648229352141717069277781715270806457562971997962678153049205878025067942239956427061009156143274347722774222674927571174850590411342061241129206397330805700272879969590183466378189085762497456025762192590672130061820363793164701140873082300464134284828527694955569738472294783223017934979736726028203132702834126782957975588552724961400590009870230175582835780669387061792073833131436616067891718732673829069228572164054658081954202544890318399169774923066334958611841767091128770545823522321458257355632427019072321140803523886271908092142888323928287697348936354817313051019160789930108216814717520228540653062135767951379086187608191433573047200927328065643983490527870506604224241243282668304602313804976482320034698697253031364254780113173580763469161867806114903548241970444011104825522460284818509272516950822804632401106105510487112054627944461644595663757766615458059549593738564431599470922203247000576831328243254966003234664923891969857295192384814320642747421115265963946856688421398166243503441399667711023866632322544971134430779604517023130074588428802721982383896581480571056992722258703829426702980243437552412170908931035989750293987328)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm37by5_valid : testNorm 37 norm37by5 = true := by decide +kernel

def norm37by7 : NormCode :=
  ⟨7,
   343539897372672,
   (digitsZ 70 1886986720132406354428064021434764988021471732925055569167233957436638511232614661331492173811181366688885182600054821036619088669448968263249119409163325017767961162224),
   (digitsZ 59 1980289160893051385782113049795242584918711959345220434720395093667342330048150386686977911154560513697011868356726947340753540115859369656320),
   134461423284568394521069456732530082275213086384905881082179,
   31,
   921215645728731094501061922019230833509625272025854552539014316431163376460474439062366699126784,
   146258908804580805093851963788100430310982875497259627494281044576411545040619952930816,
   (-1205886778842812732573961146732933396178433476391764722141740103888227270656),
   (-16732553867825344309114880055078490485615333425797903085685769764864),
   (digitsZ 272 5498258902262694776665391964137897460229378032156754974903221539645987210190275161642537699060977089021176161864207550778200550391543899054881723665982992555029426022325737240544980815581734866498994738613341289409650051507797239997771600649568966150647895448685060298813349768859437460151807436658200399354285239886594462016247294630669569943209489706974829055540181355462773352301336265585468356182458832967272483883231035905617128342252472968571252451510327261698123255497999870041205797201061616558174187483725912626205608931097467743051682728539483724416605658891242751661494855018308641937679891519600531038759527608005531248556054480585861935067632),
   (digitsZ 192 208039794125084530197271938296007787599180646240195987481602077861217597653545244979882950324771038736373627961379556424030025985520597746571463058331716762074051573309964507429936013337210085856907853679752428282864332717293882669526263086899021474199249933157079336032833879920123867487351715875532819203667032915781527730530404587904623555669549221878949631973114593802022862885692305234306514444933695785158429880663597962199836606691693496347228724409755421955474371306768164984563294680478376960334703130589056958755561295826847021618220674254346327120649534912657831452260912076791578061864186373998222458000872735984109682177196106107472744476984354999844871528200723495888847883835213556328794811911408254449172978114030866303724431176472445240110582131946582173253945377755435598466712939774045076583793501457636297612914919739860988400843139214485149970851711097472279461443014771511514516559113546729549425969057880135940249792458230682000388420525816803338302208451838603456072684091005574885912651438469859962082728484676797573599391360822651945756227210926077299185451546207718581683217014286197433725886559459694773226964171865877029527602929497496957250079928968662538511285653605868999523500191887932797751183030711399355565204249775491334048413340426667651239633087700164665796812270059093070751071079089982580722828131662703808540174733457556287204271915226799995720262024586697308200105795683422320562096966181965643463406850400499855232751539600550143908330451823663927547473863529315533730075036751079593728939061196371076864951833800321957501215668766317953730610069774499848101977133894096449574851449001609034702050218254689805444316313239013704170971970156263063410493955798373695263595677228711545256465944359513152877846568692365624677470859852092287825953929719035247492582250001982087291287836227582334653212330896333272031721027753921253151612821601174362837461086326569988250453021916398489727685673096135329087641650449254068506958564638937629082476998633742362050304809140590033309859967272174072287187098044785146083802716032403653792717171879534911455181008419993191957098697819852141426584889084223389624028234525965126800934563642839062686103960761038536704)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm37by7_valid : testNorm 37 norm37by7 = true := by decide +kernel

def extra37 : Vec3Z :=
  correction 37 norm37by1 + correction 37 norm37by5 + correction 37 norm37by7

theorem screen_extra : screen 37 extra37 = extra37 := by
  unfold extra37
  exact (screen_add _ _ (screen_add _ _ (screen_single 37 norm37by1 (by decide +kernel) (by decide +kernel))
    (screen_single 37 norm37by5 (by decide +kernel) (by decide +kernel)))
    (screen_single 37 norm37by7 (by decide +kernel) (by decide +kernel)))

def price : ℕ := 28948022309329048855892746252171976963317496166410141009864396001978282409984

def tax (y : ℕ) : ℕ :=
  if 37 ≤ y then (770534613194270092698880169371743564709874777438896484358291847020907894423650010376364656742435438557007494921612230344725568073968328243608531312049195738696056516931234657426395743410054401618570401428540540440767049119590506925530253555968472346120339790156857354498666193240927534104534507914070205534472002423316624962600901621206367712452614789885940060552965620468159681458343180397790400346395136436242995174922867732458153471097511232903575283333864358437057228088457385561348952587522010681609356731249115304876369122094004197656002813914007441493799226737297932896132377392291955277482934184493232782591724597927682673496898829479544604875968489886439384694194793174989365647779315832991600757397511783462005671810232021164339481686513644515475732109676441864883311394929574875817922139418170075970686815818078681687409514542199223605639911245652773394769381479935632569038513698035316574546834551807415077087034351542441805421190743689120348461883517058239092002702501029796826586463405478910157060200113125629986650343645109763467350525711389927691732235468914752025906193866818024161158821561234551388971473845465827145680845230392583204623413723467097399428564317766635645604875956359626672895434785457418241402055769980706714005250196881472288390330318846174945607493370509215887208386920519435344177825366394288093104476716207316397112179449696206730450204005946317147358443652863730287802252012575914275559866495651560808443550622614833554775139969628528701136304320073108020278965002471231021552938833025573558783313462257794438679091845176323534462866549182838272117567827174254205603758020985815305809388058666964690106926654413542665483616189354193005509915670927261187832116486200599678118377142170975719236333109906923236105844545053411431042966830306717904966026634493742821002669164411821560398547323643411934619033860308516030936061152492295624371585034961142883351719213367479403122813092453033646046508702076986919511981819845082846990776387074358931984380920327722373714164344621419054501562856700235867889608340166915616924372457202524349053038928178762213188850453904596325989956552857560556148012611458451978330349267242734494824527477926077638237407730963083210534660635695275082461852985456180318217340012434305673021596443766621951547922778742074109659143590633193080431324836111583976261312186175176382094441126381820588963847403160046500556833022566844892017600928195509311086625141354325673545168238128054043841027791234881837222294730170907144436156522032641278152802403074491828331518059717172107527659224381783973573250458301479853247675160851629298281586043759120507054255703407915459127070104520554031622503544808754916311668041556828944425516912800660275487658369542305221438670671810736841494709603685711556459853321511499402062206779816460235195976444080290671807718579050420978206229162472307511942791625143537821257330393950105643566255831983581400162746827769147770027656100156991348341138638418501447430310967273205773464110844438398897708196378123078637152694512832207859675318220366820426810833776261461374397717310112791103643449311153232042512490941845147183223424632664244680678888053130535100223775433695720067397331787997443702155873954723279850040725098406637519921300248441311359545131403598004818680500360126299297821708982488610564791639475316138231357161083300523968368386544239149755911193252886157543698612373173164990721610508007946391790714702742222153336249702235719763580433781384528650152184753050472952930879820584990234765038034350713646441867405982527713717369158559311515650477285120842585320200835732549486062668446593204360774860900671494677351350667933211618160148480 >>> (328*(y-37))) % (1 <<< 328) else 0

def data (y : ℕ) : ℕ × ℕ :=
  if y<37 then
    if y<18 then
      if y<9 then
        if y<4 then
          if y<2 then
            if y<1 then
              (42074112, 3421501348891081244927305226137158094352822412330739032159890584710773415204584016344137759832164)
            else
              (12751332960372457078784, 41730082438500545661772179542556133300173299598251297854241751000526582989340789790487869868657618261099164369404189206046348279594850299425159497587427842494395284021545307726455015271384253847812285353954618670969852138621004916058338482734245405158471702507100001071481262722084687400252611095340312436195266860434159906315771942489322237998282853629327556772259012652485436579724850342055553342127622814482243245441133963140179294225535715268635333945294822191914940332930238519985765432968053099896858259179117948782110304259414402701760802022497371931678805910028481373030476861781166187968526456090223991947608445643510391596376344268540187114128879200271909755810139320903988686421244141817505271895025511694287022418201550898845832775067709516850444506741089611543660435332378365620865387104370917660276398897049186863600655801778273005815958837380345086702104708522286303799446617976889887587126883399886575288486969443813002440358803678345648634469460430090813898581276251620798415721143879377838360227659298334346683309854424381349387106881828300512093577880607627459166919499228781361828433551220903707047053430267655702229754849042018391373623648275968575078002535916317625891195129431978233842397961458158043979177374275350811432347017033589287816145179104901742494962116460766209862084517557482791954640331445441654837735545500098057447791707745886904096978203161734337299192298149896053321423816190648594393580273580802341994642845981268392892432384)
          else
            if y<3 then
              (101655778295477793432582601971466240, 1749618264835810581595078163272780075520643016257831403583148789979672460367893190915444365178135170492249696775369826053355708150236313368125004075516755739065871706985531749246705789222771200209912583849181124491625883943534775336066391641179471928800621408448565672808199940012561794710878488758207941054329275707548679494502342013956412965998084607170556087754435216053561616711394466063638650234198169306123057778672931204723328381050891535724972672473303477900703536255379064332352248997284165604076559632711491787067856236830197717135007032175445559635246603988138915449947331620730869586171083353016686126837783954374145829865142997156711074898535919456448739442722598569074208422192435788292037845044845726589401405920671167704169805039589921037235526347395481492686260069919070199443964805798962623994188799888545195034629052637532204762754905153679481002787915929421924612187078669957413801470636847048883940368778243888969207811468902703990432572282029539841585484372579108559591788755771015441963924791962813903861586648876724468654073155707632728318292720085186376103419653825912163977137906070199751886753169423124581365139180007474034128126810875831642011190906798225307044169858442472035656555330266397043863107382313554187937197994670080977147052900660797168910543572450941077745187114927504572100575526618928913335480039358717927235827842406422148566116826218917218597187231489269906289064787457315151974011639940321182894805111723286386521892637573618678712934628709719940831143385549794404523308970107682166531335133816264618235561406595153468900941165508176155541903801663107669072262549693974827557433596340892165464731958696916772656896772334803365095653381129320526917919266517085698441198501355108268087907649356818233859918245303462957547138528684800264357325386148543539110524081331661477103150507033389268988665199760228510587447900980079047820316006040412715286880568870415133636427249392762256958843044364753562009380742793075034329238913122001860776369796201607599419952201728)
            else
              (938955128136534427709786264853521401583857827840, 27238324498469375440755827300471675414689500071745893923849641301876910594283802332194781138093337921191473157955843374770055503948545631358770442132358991210909428287589277902356658533683051248885556943636748084700370984716241522955363866498752996833615862000647895968263708610788382650268070530546527973003350991764319821713852777364377693028496248873005503608691061392584999523876750304013791314556120414263364631769827392553129843164846545660727599553681685689618975742015423867869888534648090738403309653895029976178659696297900475080692126289122804592355073835254270598497149942168418691626532077865832091653678707516236819384845987287555816709003697508709065044944199737886853927191440013276069565777429442992294073783361934665408654615838182418515918573045260208166677822476266762071086864126320597832724793266465200742486240424901785054094387795789333023174738094060419964783163115881841633513485328570923976318819174790303767936502463163215327420950960511979532852347559264756467497469119917491718911204098846978051640598796058106778820710706862746081062185970696504120728632563047214730879729205254144820700574089708654703069967135899829807064526666537583478964777892701749390491926354395077922438127339261961733945710592573482404385669305536541368327691596438473585805432895986197652600221983244519105395411809558714135706612541009364192826628626885929703837099259806399748183787330823149301661321055917976076004906081172782925717176363807325146240604264408239517923261878201825899595597331318013808920076255021220820221191855393464117217726148526936709729724539823947556601713766088780174434310458283523875327237692115733937053471341767307299784974467265481603507127008749988105903339528231942561297400276269029179107076259918720826272810260870103714080220643878124390365487351865689200097645195460987003089054079712290516481564921536188912243044946511331781851468536809894531243551228886208952971203767590396734733332112321737350800854341795026433734041204513369251648808194817510642219890317212481234824854000661989329718415048516644448444594201946755069999640069167349777679395997061881405969001011383526161434166430237192593309363193332223046383314172497876143357260790484295319556322713228370529233026170384886517178674195509597850916355084398134778809557103672466008154354722788492745564117233331413430593549125697149202406129908954257342765081555289727680885188790477708170188355122376919207860984230384368947714674241038600315018480571966359687116388954767276136835162282774447950799038772269407434411453848376574009819765161050874789085594559010485216209024610998711468652738855902484987900561903864904286841574858243044472603977930699271391714886106992287906643667058688)
        else
          if y<6 then
            if y<5 then
              (8253656769974875612861319427258216905519075914781113756155904, 3173592667016348084723525922678759993755994995351619964164879942487481929541311300942982775397079882574655961021838549472125886741221622588848322359043476502278385499967649368303019786271686053002978344005778683544688508846235321812607056751680337812464368646350095200165059253271570353320897822559118326421973179257168275583152640849980204045877725685423270777635142540100347755626183420142917594722489886856431632630956784253847779438542844647489698688983827931577735911710227250568567792312160416493255642501191284415134516377945538618457643711677430347722888283791088950859993252693791957332309593481564150977846198462011831314559511878033554833174494586887173373260954914559416573381146678238724892505157112945016445189059199474327339582075341036679045797336207017984618863242976264978476757964548386800911900637053589288142016909244158635994112721170504031373881389203299625231313301599876699600009885453990140477856332831415129927130975512095162908432071303147806091916704539083215338285343991157388977497169966315980101742146154533813674319931105544036591570177163819414351511810885805243339605163079715047782390439312946202838835423967913492890119893969571023391505949056240137062712864132316071963802255601839368093375340284114732759188469443225939180800411980417298634849460962515798582274938618505226447082917878659750020053896435060967781565802474665430836441077807553995199823766432700150479459919014458378145321121648329635971297458838846904684871913293388699379705546284745142251426199005910771989256455643804456274025900419413925193310436328263373837342986481430067984539461190081354049529978379124211699174391229915668526342203346937737678676367855907808004205604178018482669033385590780554277231417930080218311158855877370985169595562003699847554973542817839781696833324554000793844920776972803679995388234526013131941595689527062597684633054505234410304333709628537980171663500485727086686796689700280378137340754692915777302934328428557351919379378642163411081150587910757465568243996416834840783975871546983153628314313249657071990381597950453225122846443332863717899126993239439408709921093760836088942509071893062327311477982959185176902688968008815185363644142330310670330930525820679122970939470496561268001697555646836183788944777200947850627924973344430091592070174002059619712123863346511460952291926326160306778365469961197969175443533096717809587651670021831896474446679799898253889116363577466406128778815749876930260359001972180456834035916254340512252039020561965146421538075358506007230177577643629867673574731339288937760605313115553948059593354349416250219148059335462200593837759389341621163475567466400631902327695253849547843199349770141205338508109836888578190348920052769547975706157283984855267499641485420711023346995085457841232963798752780347241788525856489049139618729768640698502591718766806071064257997046717928255505811934537016688162885198048361414558671836290960997977015670330093676283163023873323556789788424146995965262443052485475069657789908814989204330088074946230287199798304675358050598430273290739881154593847869398670102144665236597705863725736977951807176720314487049985509581408603917515604551994041066133208131832164961873772457607335899150404932754661393277115967243084946137165768701079894841427520191266208992831661966897332985578701979648)
            else
              (72503403001626701506592893272504551296795778299149019570374272555080613888, 2434958013618223311678147126964092660638538993284990493374869128730986264741140846020378451215634228551756318278094655335785467120616055918470588273641377249453313814751752727538688354145504002123655445542958438667231292817630309787393745957688150283657353764845342823380094297134052080457067414184368755839099383114401147576680152118805612563297860298309443171961209869688156758776325998683463158151983670370351576807167392795187274491966072373196149293895339142618426201648848392700624793229494571422822151389343534079523873224499456361902626202017494459557363572958556045964916545175234341810307435962236604170603084490835565741853991405443627028053489687275724420033358085006362581230164799625444689119369416817131020190950799855138131963302603062256292290023773907057033829675469033220476503294828222057377497189608457424091950020722949730529039685614898504281306615090940155954941834113913138280426219290405958062234742466530231562935709846999259630297463275106417658796446615053079167810281086971677996271223551522029318024641712867543153996430574981835525717990520504576843707812183116526977079281694620293099486213600998322738535527667847410910405789156214620539681733646111453356504332091139463184662103752600116127690776621063619159985301952869872209901229040023906220627716136313718046728844460168447218351523570987560935840721405184401155314895425654522827076346779025260848889303939967426275174590855126687217933884909804693588317601629939480428729668979114634035112635030442660486098689651012337137495066583086108872977996620039828575423670139879419045837930448206503595455631931853141402176070799720163222976202642612726115914271889341880532252191563781973076340027138529184029513190612326757045444732527217041942113572736816231886229415872026252307747106577231795897046013326862057990155535077115916034166172132598275674499575926510468405615218438616794454590452986933722916992830420071763377355734065205332332760889863289982895730997615896481151473320074566466493920891166721735863693669306615619506610231989371112449777845916944356793336618204318215322385064760963608247572789548970930753617985933298814873550084707775825798940610388952041653536125906949940019737381682872138062592925381939182225022822184189419096214071266508479940713346050560019419363203682679312444699665147020415909657843368665766789637876184794304490945032623291830365319192039801347050500879465695864084794857105731076766012593135458166574682453818684796794342853549499344295611697902371265600755569990858523404855236749506676570725085995824152000956078918201709400140729172575174730893085461923489680737904281506934993032947841102488447100137073946443179134492595003713536738659600039059156051030408068989821638242423892389651602095010329347554180504437606569026076745927399136413135157048719022463535169180419168223291235496339531495154860507689128494493169321097518163532810177592553191565686666942909249883998285991986656788424041617512729316676218857655859747699097415355773750164020233998682925435098503754991650716002051294535882112461589220121607504133017024221057679010374758771869187451947544496130401313944525217860179766119706429306130784058755916878408883494923856230764433220679708265871790408744691390994218862133863125193609134738528466872172350175564115959349291632331107498273144784088114400486577678500328451357475011242218659238762917886990770049211298721331895187323124754383524528982108799174873621883080151801013113139048073380374716636106775837525371307231339783546521440025074987860268010679622972617469920251364621167403957933309867063708055714157137687030651595986308307384104605383315342793222092997696001864903289676446821709728689244976320901245257452815508291888910411589484948312588469771327924450823349878402204784225253257047481132427803067563022094858270537870612040368344147421864462223060739555328)
          else
            if y<7 then
              (637686615872248686969408266916957169086690955578121492778331230919923342748579868966912, 123376481955124546522052515223018588061196849512793540343898691019724401619245350112597486365611331605297622654706744689765159965682593842560974220558971236886707068740138260902120839844539766848234297313303183422617241442117807445348003218665835111676633819975612060881611642606722843593851021353936613862047045070368615233330856898050129881372325420584836879153251712163731415244239036028537627360694204222073823532299412385052015432004925125181228779670122984650833177030235828273765446733955632872620301826129760600306391876557272245256465114320300216812110597928092834734167700681434025526644990254477255333799986462006730360996667445850840206712765680239631153873500272349562864395645653256253058039428321166249149506532214530392979402778279997046445103241402880879508920071406696857023882589980810425678958471219585405687081774650158834648214120124687571548647075477390838339629390624986578033770477012055403954249291773840148555088265250503079238775825551722160738448880220882930987091259449274350781746021443483533049623755882157095859332927875837549618472643733265945630042752385785275458555050038195003076744090988241950682716357362872221988015379630429918747048128413346880914977185197933928268225581685955369894172261739930449544585477854298367021817999605551764640289088964547809843974795463262403556750245218507647840479450987003362131646801905104376431745252516962029234309860746548745400786665754381861117434749705006572032882030641816174818248350827672818446475410804735884826927100203637993874818493159487466614335074950035130637532023641216377039531993895596755943784090623137942836659916408033492259976820476963891360131868629700859351339318744921379879070979243832984564450732877562233349857001554643028949175848684695616909435377339858520325384074483231167930632990056519452069788290445174960053164106514936701326414008015625013608210209569585497811532826481806684795993430587933147428231360803008968919134900037235493513954090548493636706056472740481563232220932290099359782059524319676848884988046382016798498549232860594540541354249355002204010228641598659014750673241893631074938984664764193064513093629116961344358643685495689445480398123446582872199607244329553362220268767373745113778804036178182532220954116494253539022553033742675935616536762152111136043863595002735809330196972942887743539530159119837186336919416923257446291825418972794193959408136134889294379033195127288945813057311578538941082908292305412109667188706269558861264155201107550808783371083689608800947375872158254216241463990979701762037862906650701521785535478997760821473848792239259900658809144581330054729754374948341254422438934002047203375806548448266482017944945533575062422018763144625163180632248342331050926093118198710640046854385538181081394604163496220444630687786582608931996581404024192162331308058820259325044144532524876559924157674409828630450539454161736711905319698407634554048328581534938272460124893824115629715713431873504594921870921209754947874733679079024217921102783858890203849881623063353918115380843151467197222159550849504134100613402954178433966363529127811889424344436524415944548345204417967176530930098663727837641657872985219330510241623868356488590039143454550383154060108016209146494242124756409285678200386052064042559405527535515760014607106815004208092329904675161512321812287414438463870838537907012283761263548132690631960776202951855948343712286040854443716727635578126876231500848282830954042265022044308666983278418423990488056387345485034892568410952300202370938287016234153818397134466516408820182907909313158735378393279062255359250043873160474503731359678795664946568919977820369614164577742405953419589185857093459475680313689378582762106521590204777577322556279175600787356430730784423593921366453405432281075792222594441105989176721409791513887893754751694597848417852675336409730480333738672149072177524770476678526051602472238259795866521086854397484332172629712999663771326172431747488592049584332164866770707379231658393097200251951842849708356818939961786767626503450091786034531784170342052758473321576328660635499439640585643713094252340927957409225328369017541841178235896902159744627442812883984848708305607461699017653918877508565705094749395408244958679246189887488)
            else
              if y<8 then
                (5330410884408678327291713030771183324275666020075347356205344424689997341530295998145146326341255168, 7272991695197061809512086761057584056848571399025301503511859620776959388158390239649347863608275386177206376393847691664631362327961515987022793017087380435477241592108382270335917981100807027208640741825502267671529441613195859407127562311748098443552672899412938430299763437273447708039042402596230350889815657146039625034112606300167152061752954663429125323171943160747411064954736213729020226876412910633292818916188577309050949289870252383071859605286251684411072833022160716951772412858088835913912155259164933741318544106612227679195656206268637424086315435553487167286536558513486051002676076368717121758195099789843315626565733120511133827295594921298594736962271198299682410746713878383887433795022071989015854842111405422445144078550942530829833087789972480990857033508611495347718777588304897286167003912598392299280338775043786490955883016112270086121574468442001816061288428219031110918907274218474007658789697211361384397080139241090012475308617614710564410705027100185790037267253927285022417684869891418533020052275463127688058767812020580678635133045249910716864150642421231539705288816717439193726332343951598360214867785357102932486442403677371634872437263139050448600157985547788506187071618067903548472071926144237242361295810016111138247868729306999475179738095215425557962961911714931487802675014288526281181669746777476848034069710766234002201819077081034580810698790113872095665993046980827144336048639573668573103441489254982336454774648279121656194474180641086160487403185296075966705515226271454817773769314002007926844570009355921385519818347905974564317596142052505424585653424054142199532771934841353511684013228553109162017388728951588994391378833393782273187645021664665306552749481274671851435931077739807549955705453262533653096836004414350507848583841423209847500155273649318370003656089477370919892551941026991022272450147043102065110885712619303169859102653689062176032283860417661558543577348531204374489089763104491597726257993868845476958523076999848473947337810482911218991765608959453006589715733278414579991515456562538626283106488465554175993688162687482501047529847513298181649578066881915224974940790174783317993065170603073232645824067576933560428078376190305053309444750576513573514926013745159781971985537792725544605682326037117419720419481201444016763438674301476876834220461105544583558281754844348748832762947707891383110257526023167120132248613192437147083273611941533790417360393288501633442725177874140072779438209653285225193760635503744024564684639477475986403655962249739537763559943987038294350051961411861724912833266152572080858299405213006109486465221042291898889758730095036466521230159128766359254893362773201684847340867582292725489894820661092831551158718856809783827353230611095157048552934748342452025774327526944218803695037400095084296397131705550011462617366448669115347761580577761808924621064450499071245734160798272175607388350761460535834679853743152224346935664305386333826763119794977101879702227843571183036872254007346798290777312747215879077711971619945950749545933165776666924421904346753464050144669066112121547442180847388314727110063322443865546317166324346692203244456693221572087530411456013254019153926482442359268909974067952229020270700639192943475735625604566668293231088248466220465081904770646470964502795751115409527882737586564375668910507191407461944617184819195188916556570814258047694203523811194651319207502121586526105187676588787153814993370573316451429688576373077708457799139243132825904599963708218751568543693154585760412118420366495440083216410417963290898873422250258679183369066496967634926552618643711599718524554235602842474993260911294333066711985497459167882785584391065368677161357741979139556005535523154455089516604924979993568236023811812023283576812788741794575759748375396462384974175598802303235826738021844008504453431728268217595653355480986756627013296290313034697441345069844726806699365534118535430120492185497407321887540188384929446256595268929080685035153373937014221683083280298940594427432893462767741981247811192572750827036139433136389698195618006823164032543060194482254340486768791225527469632686306577720309222517345521983193604408277052211632489722785901881161017073507170097663408145834786975128537693015103102069929401019963232067480290545299471986528066313626856568893530739579657375825719937061502370328217770753317716344530176920275123312781869787487437892005224287706461945773727076536874006486259180281897437264768918037425101372853797607564066311358441984566255300858984267037407723343123331145680968313310092511466856670408547360968562861379214842551581175530709270860514074448930387463968939907712353342871270588416)
              else
                (44472537198453697169206552202144455309102064074537497005902580528164133022717886163188534652176639397413131124736, 1216648823667120001219237836401921304926345259578211165012979697214554760600612158580935390912071334091173315212412754393737969055676518696423317040988653292502249483881117063376031679208193751286217913303631106579432914992734674136996820866614282199693674698299015060703576026523232077286414150803931265444701104961493427535838796363535535800946765110787800969704410742853724222699656236624652376811823974037734106654677806380188905322257778439919314104696662741698210241533703142019365933087497830076111278424275220761362673277189872982184985945040855281641907260202007891925377374378182672546476350324458195287947642346051569534663199023244285699979283336885252881329263939543444631030954259564406297981311000974887007900362066291593820628678635486366611827187447301904015024485899515362042228133888195431867713968446565647690127138618815193420393990377666654681726262519008257331539184671583032426170467428768354587705254329281307416017980110713946928985816549985458334788727610886357650640145138672917572960443159371310816576352446314648421566208902182627636684021065652585021641301302515623234022745450070019486388764836447172770875269624965765551470532474085312060635836234839473786710376062501650241997972847236455173423611754933569101347526518116158602181558675638398054380348048418312646868523113803484740853788221220646534447913005961752516598709947367938075496558409733348985719216476113786334449757985098270936104076666488461923494057774542272639269901184040103374696543236767949034426604736327404575559513475351705162627161701926888594247013072169858414262473578416714744571797267822161984291111724011263175614291794925134238283291401403488503354895650217377131148326763755627741137252776477113753928687000596388105336035303530142293417880248053194180636255890484637470849434158596196186717262837267923466465065939381920585963705881950243405969946623358839389972384207043692684400244577259946691160198157922398059761769460834342876738850793129408736417024709609491272148523492828017761016670131080670861217174261713554095327858303422546699006788654903199063322735748953404303259420973693133306806585613879425159425142079142134241514487908603095354634189974085220166899100259089021066602696884887253695896160800972331788346548965403227201486383431973335186334460195757968078769024121327276742885028085730549091806476406818859558246306895036984964523715962387938029863585112947319864042404670740445289005489102929671427595670164880762613714194350167962769308963041081883827183812256359390740544684997062247905535720045659888577574135072082709355774822500656488933040558419476727654070681570237770388004959309303058886677926476884484748707233637225079115868951432519463764699672542261238274605216211542265807879970079769088169905880837603311669145521613755876431709542789633466992344088998340988715848172952698345520790851700133840828622404684496825039577561197967577404543021727470798168353562709449999145447967327084225922454306384022039898987933108040559904158306475008183325561508267100733335558461236086289544383184098325656694167976169145248168439753001460052658712782068388484325910079445444909607253942909331437952701045290749708200980411381495478250534124089538379179750642139955791770039324351795398235299330249399149046132686447120879466615564546168405577285120675571920793670601155475224770796359023633560819266600245309638240550716303415549453106357678980020347245747701986200340695041038081813885854650687788294212816223642583849409178235164702599384063087175424858674771108992204825609368476406566143836981909718178260237161187552124543262308564810577459292059342565524649402932491552262576585332286541436052360791921501591495918204444915921564632553560057816402199311024816686638226004732153135049103162273086621548434887588288301755011367680496312981791705238615470938237159247420127850520281655753548281340287976121507644366882499774645339632557929155182419666481495834276982666761340296043207976257054160315797613675371961235848528323058001035839732189161441861917773844572652887065283365782204139978666147158735067316485762507575182317400443836487607431000764228183090594877122797670708624978220180424587708825126461978094209744438703037582021969739846010585325060321517911395826082667742385040950864886560730435626986730707270572566389567372372777300841146943792643274979096653186719940923651320381022529199801963417136214774029645119614969848443222128194949224432784373239991979529055533342532275338434363820037813953669738885014765313791766631362737627870156309765199238684595973377859580379134467677841574775305015638890091339786161893003716315792834631184573238341358603867145019659627153595532890686373728721942418429273530426574887424415498931150981066168953159826454668724844387129487212523032891813311236947795128591046962709599808075915645934305869634163381735159753152005609600493955838181467067670963160335735273757762078528973469326730196169731759433540708802656677348546784354333997684505614215191324428422888395164613507615511098819762743422592250261036392238606735985218657897603153478515949568)
      else
        if y<13 then
          if y<11 then
            if y<10 then
              (411925691215146742986460637919358028493113424040430027538295723672918794754899142406998390032905222715109331776233463703011328, 139515612346678458866625668272626954781387919303736445167359928741495818079281728176046239283170858777315786328401913780982587451615830595289465590778216138885008976873761916110347706961415410794982070719218954565143767483130874509275095220431402095858746164553059301760338834091085370826042712140954457575321351048010408834870777487897526943866750960489210265912965454451323112843633598778983255085539800814149253757073273561036683155249274994709012055324365702744269005799527757513990912808623767622579213667788515480451704961184613354637787607679097021678477287991276469430752448746297510581612964166651644520499708089814374005587658910248582577912323931858976058904768650576496363678991523288849101120371596283207777385137208196431228895256913528555480389037162045545806727801599075824513367411162762809461934342180320013524689494309134578319141095212507374755122193948282098584065228820047743583449649420313544961994629212926795652805994421392995851045299419520550043530049329663658906569096380329150507230428529003316880617774503887946562410285761227840934367076608393072439263118289574300112152799865500978271435764129602520531764669797784479035362898158791874688576452470205451639093882927082265322534046991336274478266116700807987794629825310796080290012156315011362383160099088533332643091875872730589171529344681887719472492462584912252481380189538085409975872441717019833797774560778452466967641981924208796169554244420448730499643501464893951236913821144510478701139681923231046631015708092066737294841271458228530071624834143704572850857850784072512215289718980773165980052625114771315153624772171826899479910814455410607565755523295300195580100764784442062973499265018301715895314510720914689270406180027723735869711178273101842240138251151961477078791187843467901412884860915754800331640053234685816556640226128508490629940212202100509557866040844542551875675646290303194131738964323425215833529982950300756552001967745263694829480487506265221771195562420479318333327330572491019000438044376748714487025063220786472392144084035486546215596046771958760324682802949336842936061545149911982296454204380821147386521513340819581869843943310851362094858811881815970377495421458789152830229090304987240221165610300053850153701490477931589054902957716749034142142393765507845383916241334434028695546206627644958124757953040362676527399014946768540559113451454589927237457107058199709134447516619934410792658356811026636388491629068269110209450109159331766292005349359217973065577748990476686205512853990481287878598235768863589510892340282340078692352021064462014605548788314510215272814496073558672475010667479683281228472085863441109084359958929662468385800450407037992381770376617427556583211555487013382233412428192044025364012445230926176980928349426838470054835928601615422749968155948930370773737739269673842790867457072359583424341282744738254447022299593482369820162752363175711551637919549840058231502450800883099475610320749355407476067464521498125325807012079156386411868744567319445258483428881312353927931474524456294099159700957031542433757359680588695054286639648640937414207241676348999507904744271105579668702344935086375545816467778246982341209648262404995676669404491177076701976685454019037460848855842849468914601024596633597292793260360061410463153148955971595959672754318143583515648325551318330904244917453935965639810013854398399956650778227718253162039441173113556095420625808451253259209454934996009152611704071080466737621593846855436987277472949399649504870202061134020278986277109095884042270855191527645071932845902074954661175730847285961260537083205625424693826014054916574923714665083736028848808429640782379197608518991016602464327901369862518209607469222725806756880889323456468308664112178793691372306599346790070192786144811288137470902351710042073794969484880174849811061700929943130294525945077394459009081090461976930526491707756771231992947493457694442690975656585623722440989675866105649922290065322145318503170638188091255388605872455305740624826144112197237802771319498167485030410433146910536245699011071596644738215392749769697004642973613601088767522200862503299980372498815674589405928144424050511915729676020184096314671999781847539812052946974266493135808196628399634935408488910002843919344428456805281165172619545736121303315379760497143896991988137209650371428721554668155766947058285588894101056177327111666615875112914548223699008394915376493519302032648043177114111518329932022218784001453798446490420337856027828562417742569279597819197289332559630088960950012188482057496407395613266747253869589532195467187398451016073423725850376999868398242142599447927585705914374324563171818198169362444338047630207419156696214917946555981890022778332687858072302034918050724508092287502528422184304941157276742100906792171579216182335939107524948088755842608004158780950911599433309441788235375746565122333950723167493767080232846998816860211577074227006545058988890654355081162691968966008451289757791093302799606219988958718455820470750422974720517379584368564563325706670763471654197668479690845505479115084559868965692952254800398254773104283878987326961679919845195324223251553207693446266392914960456136320762063608467512666392757974023257972512556783410286112924523522752753933751894379691654817331340004175169752722214735618747098022198020281776845852513623679785219435602981050272280878824555046267641954536985304096651995614983365893889609922887014617816276958201213476623366046370706364904220094228617525652866961543508515806251057152)
            else
              (3436541502791049696339536786448215376772381341913960693949811600991280027234914681529756249123020459866547343603335223299126236617638936576, 1099328751901153782816743439192901845425791157002587001334502758311106183634831498490160331763682877919579015721282482449448629749242139539495118395757625921018203245716966554565635722059883339693110021615455948675078703524804814831047734353125331790681722253835367335588811236493129506874304792279788630515680893470273087229796752286990271464435402668701114845646840083442689691726995457857329077111938821073505898351171850891703683766450764702376953642599124934784146758968576880512859009779314139508431896703421327284516253449318358389933668827509394142902081812065903532544281675692370810812143413872171374171451924290246385263939193871020929202497714837910170227130698945791690062236853998671433226417395125243298275490709512731063054823383020261252613036144657538391859452659837952818606740900606588438221828541513556834185296271212762650716805906617827411701551784040622229393914397536057294030851242905895867121325295063111058421639039923289402675352248085522567607236610999865671752311567505429335425147476297479105790924080462514785930151535258915167282101696929794485797817959928895274385002799455742980207934098717702698301993770889070765347247444755589390229014943156759946727407522461404235115457211260437173969331171358255955350635224209364065764136498365422740718425454016097604789567757199251278779348134878398872493575787960784932231470374197035921609584195297427844837569587072172593966416880073240037042460882426467212699171192331547748460006855494698514744885418014839940478535714292850935339872072278273148457541689884264462576847458187543542583775089687467645790349059761271976589295910335761290301353382811902535180650048607814227785549875127595215660866304663417753047866849026588259783867164236174289649649871500914430784075932192951858022220683552727723457273456723097317084775465540811764113314370142163833840470776055833542168048896978708783550742970856516809081869289713326932804520774754982337045114189571733475382597143395255726066054316018369423348752035858855611040254751277692454939773432917406611289035896195180399149319896095764319159933088262352247791062268083141400217824541296182408904232723825709261129001483544715987639331488278771365316233549784210189228868787084928584282701978985594086416380426636952620416693581597266110577067101870135452610000556496641427379549262074254896640108791774511929421281058674131314402365919116096173712425938444355993351239759549965285072990917882122509181912193052547129387041907697408885121621046475783942839732986196213517632338514488223722122631514634180737991159809439840111076689999550836705740982316563671558857447083617446875334979108772442569554492136648707896982317956670860978319224379083301158697820440826203903265568989963058611864767502325165357667254707818029729050629094698971891499025589828511367919996395658759248118793394005643268059611240872920652962709824049069403410430063883262998098315409100698703246365328589628825307328325213595120776777424894227742511490685068334161351948494998160434240979410616018582944625209777344538079262078960483669560579227162064171457636045544787952350937125494477886074843127364903705723791923250893829225006607950790833470180298584253864480033296382532959581335473820614973681632280280507153259371697641542198944892978422566779062486699367597211629545894789134523446656244106426421879814527184790832033170466831813226815184987414695829920132946587612325654913973039342215102423966724713490328960391814698750950724453921735825028389769955814862795111291357309304217828254526567244135057858242387477607741460488676787927067319657226798614640806948692039048399615645365872755840508390627643693364875554140880573448914256108392005465532910077477597804158538273860449570636664044803659465982340546221265443223575542295988322525304623343686674818855165678260733181792995852267187002056674783812394363990794478910423489503195605906939234263040392133363572527891552302769828513402864940213963625231547350583911361885402699574095086970255456839474648670475170667504288521821188803875409706373517263406624564674023422594731854440994668007579655051583710183834998973297245806155184645062902498531211558634977388677769097721959028753516464151976775128922765893022731499625315475439006155743750841031734622429493217155484195150061511624278112950460528289014699515202642609622135299572771242754498347731390865134437021405233989260024345145921338466392919284868568959209842489601384055861966272605259624816841402692164616327989272526975132196923321948555663019525470970951002478090880560340007694771765897365753387557480500088501013184786160886101207769030884602493122039199659125204568230061749785016801970142747346751816659451201056303868361801260367349335801968297995643547092421484053463479052988916596917042960868088120885032162918885285660866197881231491639814166334198311716196815636267189098794926747673312709728230341461788095846090812953777728852258644673297329382919065156465995712886108456807794256015102702166273687027497176420588875519880681916320143502233217574807214443864108907676346374470285764440114760754021432225393954885025925128548889620602987828833360489151175859185593709357054775697396946837302356050855430147495751977702400995850591531662627575359303250541080947900068982396993721472429269435691517825943512238736586081979015203535693652146516516038025420215088133646435173102281903069027582682584010115680370110448659674814905078827324863282116268311865969128881642351935548125684934885973157802575014554567564555008055871144036764149168617707349698879758643337691025774008120938415699125638227015473217382430393262177102215205478566440187855208235451708999234365590320652000514167014306943895062106483277940353357296095100021641376859906815495986537708790556555085798779113646850048)
          else
            if y<12 then
              (16840700070900156558864440056324427163592194586648040228369231950901307676174025073549646025845403620761201121062452695530561144332744747453523044223025152, 514361345920173059422311461589504606986695483038710147461268003731747172561441560220185054213894594433589549269853257382801098712047801240700495217521496699853863319551245794819565186073857648170356666884035524005801691809969337913596118922499845912795478852574757366349749257005602326586523978908667574612948735864975481958338918426839165591285653451686573587007444777416818991844188733898218241824205895508211654740009135823419915800133608859729970564861238025894679004303401140556596643926925530538794267346352637580663029876585633528793623548133975484135124033314298110945058703582698265455687739752167218445466360663158415672861295520917532968478668860349418706626417707883701351083715898206268766057460749589735070726322992649935756113619776287969922658268545510672219612754001402673586525645164897987844090619245911323375196578607360937163932545343406223333574985314757561089158538334307395655660853845777308234282606471700330815954047694419452196369005126846056054824510282663815381037991790027539387563884514445997467311234726129193488025305552199627750938872459775370664383241673172938379521538805712031666060403435564979388495802734918414066157869744243417765846535497218430414002269812549249958199290495662571420269737720531513297722148596648145430417160070378779159733051376389381443604739810067361357159123836093479449251032315169882570456643531833881462931339777710962579702309781365632063066881394193610881817975720152568310845913428768383455906165490094088384699206173688606215238029864492503797536844165649585154964262459092260178725153055253243234451677309352812799197476385286107246001424135330199498633651453185535769128501343463426947631367601500852612308384872116183786659421064635223804364235850898890582011951410275183453585223674392093941980437117070017109238308537890018547629699591627323022670810745343118924819587929765830653060648554174978984918391229622012932930896849293867599665260716605415999709836368904420848768041929836148286084488409351154116397850651328374220203482319968826112986956249187095064099682943601716975929502870054248849878842113098184760572451933995180754179969874521966593303458192052088879749351790092838845694386762186541322944810665726614127734218350174251779370221823440817625187884482596973184840991034380578980126608984298483709222394866087481829555589736342210091275598354416475106481593415396318974624956847060689484591986689835168794806355843499603858562426215932771347257926518054532298454875806590412180319316056488368804130178217032009221151983812617927525072917876318648089893112964600798560238372586124990799137099917740758392463279792566012324378986128980310776821304168136622610405400498268738937749249260611914224178955663268042074567938683029571896671516253195743405602765574420271375125182070274854397824593777857064297973056097100708860196496459614643155954202098318934298476959282424045621481986747554307675969174245079675887837695332362025374687997098887903095969521440441435246094827740113360522120599928769612491132890223664181649015034856447332686406619675185715225196241512042112568849715146684024256527442921769193393147704410061798161313753169932695290636021138070874073728106479136843466584169196532437937646660076137471419252138081861312836421700192910892512308599844320512131096538542725617986852129009627765819202912446043336341319946721367431736858859145667509818222527477535289502065642029242321104094589335276017762895196034043930439906269302669734521239384328161550784707187760499955976764849622418396539656811274102617699304294440104173708650645506149141088244191671504582442206769787108843848800528725386677656747591206459048510889776454519755827783943993695773562859607855926630407312924073891076745321715428013781530489652429947925108676252717975574163569373501503156150293621769922638057806270596612124670144350746297250233531932988264052110577813627459210441102125896429574950726852883645582200577811839709639871492431276008876288676528935989013889297320587072922346817927952478719221523694429836920080618642964671972566603999727905106556352847111764173585269363640643570827950370184607394972871086442514395405505822727940372228522046804712772476973801863783816466846166608621973452114108725365779465952825768527029589553996177427646945445967523352673465622717360849284784679521282575651056247550632710751380750815345814142626878457925884347562874972475497116805301715586616483039986178735905390357077078677121873359161246612776228586468375548145137526066007764214503974297011441160161749009392204254816790694342056461662658837538428082354706099029188723187443846949395892699307105887017812516220701237015652139642968289448200471379669126245217491176144330965038895996437900901428225441695371493175948702619547038149882517041668902744830927916589413368630916817664942982282796672274515759341830887691719796659224285933546062957492014354100672245372132553794045649889402650904315172103615134541356018843214277567657776221155402419582349788763641233130984638386008105961133002906750467722873719673896827160089449179406116410181383938512960033036514123197338786789764007689421974401674285168892423768217151398245734896623718957604728274508147571939212934448707458270699145790477626331719159466814064985971274179230179248451304888968831485300658855126220141299662449669861210392393994474705909624176977348665337053140552973794875983284588005615556172662298280087224513398888570861800659919146829602488196800818401766954494598532609464936402073899248560170943201406987011988950541208173285160012667329919639413739310846362160293958960330594527868539978911119596036962433348363921332457924692206432023431259844235641145243174212203326170075570427607480495665111069495169241470184487184361214197191715044135820512965633524024089939089892204734147708202329194207514868569105245472008229643082100136336250624239299304213692742125729161351424412395138782337599135436974498665800485614320369256105978016272243762807195399020358900211480393300888223043611114169512495949783018348187253793894343806553002779649810803896276872814717761997580304861430602412115927742857532204130421691790110205439317229187789114847513883127638877805224287287529042916864071730862626925381290695395726084538368)
            else
              (236584496440758649981251462008615681673100500698325879257686590902955857108547786794425560167895193424009673704922574546493725092820668482831799777268371191385674874880, 547943837424420988257401977993476046665121928486883884056472017887915888647355993100177513096890401860878920792493784338729256287488264255812600434004837084136296859078541890932947396099150916753280312551303677483691405895192323927233983974471280953133352003292756447561773010492772832043480368305554881247953175693192865100950854118442249307063405872358861972825519346028026009812886007661159714795088988242196046716720881062307489454453383549225511188056118003615713901427107815810300217825752577497130449343863067487481519196225690716465647267845562284500873422778736776120825515344912371428351689753021319928107744280437320563818012866802438593100885560387073948930830588628044943937708836918837761084730110083244662096402291901563811482726439405025135781674699915060553032892295607025022027257918689349402209471954123289164235738987753028413555612084275902566690636449431394128348674504133593519190801811845073257140567608673450716089862362481962281573357150628602495738064417316600590575030302050957664478178810535474420519336641865136038464327695948363809048884278580851019285559479012613886861306113186873706103379072680119318182419557944594142608743482979271455811756491086366955709335813112901049460752292609474550652876705445266207959603625950360458717683566785634796066313365187798469123641253992293568408393872422101143129663595806587810202444514436883364610178118614562825181634527879936610166930714951079916301704492201466419441722122782550183583044065901364262301235488896897078375396850880752777475348643594909349472385601769346761205037937232513364124059956156151597211042051005398324283256998171472002196393128767186753164541858122200221699807518157187975430178457273293564649429099930463864075272930190390139017330314032451568218681783910506152340220940542876756853660826784162007930155731329883601244933528241497356980318693280514221726412623909670879567556965379247613656495346497630970861188441114446212284514183411658301133585976504840623848765175212542906607330984135603324827332001374655647231719537414702182995076274860708233215808524843484312766706546863292436854140229192788612198461840229150316692592021195093300726665421937983726414333432302926091079264265402082339913765502265995777841384609516397407096782944354343683389234879653232669357180931704550940337412941845323708377462243693779722868698618383476142543193951714813645565865254148590959109290855585517830107793656826530973981758467627167103149645147706475517243202724966193914172777804370541773234953682828973022387560946614780713495935954527025176901748223964207180987982899798939690374551004506054416865920687910375156875442812863806076675715355299443731434794466734343836323780943190767473739558760099427079918390510294150817247210184708768001154842071375612401694599433591445445008539911224715187187953892480728439385838425275360408252263424779695951579287196892803156666503915808898143212331360817759844041834058121335487320842209243431429098750133327904789972733994467781145945065163490231804236716965470126928528073445121228338885386617741380563559967074480259219887891905142328838665293501491622574919897501467128761789558502062723985188485422035050218549183640480981414745481408384747665759855120546044124296927832610565513391950014488789722304892142879635663403408982638518420153928695860193508454072440140846478000519332748502522116388646800409709984750605552549015850742001267948155394182569754352219250592831890841096377285364100685853140795461599464113584709331869729958154903934703443469315815165691476355865287289013541789296149973273964018431730916762333047606191455506339419762054441861029246129518447555970671302955484060720373489842636821748088901528121005646772217334635221194612567947042577259663637717096637331050244526393946239401209603239108452622672811709190159367885458210114136002048574675244833401400991254207040890824353630513055330639881622141595642266262730852134185895768031553369020796909292618287186656919478708835793648758769407578787838487511623010321094848652286745375545839107217680242902605802683962566034027091758596850697804478870732452996226051216973511000825941730897906045078809137144173704888421358497745995331066999350528739538466617742549245364760568403014561814161307273771801250560727633511610909321295217294873627732974804164452852519972122454283258943553831712258570394588564787500294475556835360271779162022358011391722727676304216035779297743069981408910477021147346586706861410149255557118234831333191506984771661284107736415708575841281657500211019860964554312443426466273667068606411148413111708298492948248904418786403191487426485122198735496983048893805422111499680432683368088914083782671957488245550540114945978354995727556926317944775732076018354200258923141567979662357260436099629745682525244708344654940632584719636303127265561521345632644796437548392967469362252267115336646600885249847815687574147863935130252756205517434204038562163206648109223068220686721264180059279704885239841668702130664992150985940668649305753782895955756873562867115623246626713271344506513904499634128309314095136694712087016722217492186831474793840731122749175485430564144613035630517607336940496485223397370644784009348231215950065035882313856668016736317715045013561382802298366765821923165798642273830677192059299836702268523024868627869246461589619736411275927480255703503268321116038150636785692113537847175475859339593217245979721392756483429750101110644253596692141986735983842806766374838487528248719107935089592631610370275965983585537378575636319741839984391434903050079436980466478169823925127110703608594767213534707811034455910214985287747700796836950472520928296442416762380509214864385192681237737383795281617113585810539765713053052690686597805385141748434366650321917861128595184994488364697792901586423807501422242388191427919278553540934421718296822415132785603670538450151945655498550994000057132188118795994170008232221961359553773256584365834288330058429026484204203006564761723551766821123044691245784318845600692669115422278162057568703738188427364242965323265821550815245730481737192660283891297026267487269379373891533803163202980636596556702419327819729530296555836768630528407176599595581732231866599168271875529707402099613085110119395442324344580265706730476730494862228097676519085238450218962539621669445487364560436099477758640807663040683579543081144096998772423392588041563449699855616228383497912932379795836792439561821395600550921596993645248454789280057987694592)
        else
          if y<15 then
            if y<14 then
              (1043639606352325958194370931418744241345081663649889283321769993434822935179544619730767679798464330365747157799750210088388765017407763316939208351841046467401168976947933106798592, 541093202199226098131528783699133409264283443073446293897131101533227894742897343533167344967899902713989865391434315203948693164437102234390815974030122581234502031276746060366541238188848502476821983203640844334735358943736036622386549191128184910443414730651418180857747074090903410934981898476314973614313210070860649263716057144714704079529869894013176561322547169814805886296702804900778828049691616613784828351728349771524689834001255954371611161325497231098652296677776432310563632633388043313888886773109757269734750038790509351158457057031841787515212502958649809215415057810834907628267132294709849212270706716810015011547338259442585872557299285257428262540622073550814381484411032457276356826855039380903155755794877829437187867293074365586708777933456720578966693770959309608013425444075582643604701473259528162510077787734934498907843799857087622312643567030585905365735156508834128555443360635516324205143375087666292860193160854559751782746139578302571061365140696611314662727833855644422227442064745443649543523704348723159358083308898508226861410117548923562905715334986096280897781554712198530678360246348543199242861860461178067861245872196620432595445356032944811980484471563400393148518478748051194791786241386680922011649185855136604725476046098766210889908535398392771927275003096338566518896054031423562058547580935586790115774858265805852152303206146987974200526154626248222975210010349406762356404065625195573549084109397938216636792262073951997125803603830620868146886918027171514085754726689817541180645228763209694612293286130909063445233836920050723664436970487548563251982160017376541569731850096429163130154849003385814315575248823457700153032839825687831600739230697617715628637855623346457209716445249011930845735476478115127814566504964649593184531016464810315090611766495652785054437080975978602239268221694933870311263243348266529244644909153255752365269463619655120908936279962126087436787237804236293105039255490602440466741751750026483326510875440836216935840692655269318269586720883278481296831642430825848420746849299852860813392440492064181780675342988379762330732780447067018796213791480637297288800338763372163166588360995060515970714975291351942532398430181253764412286777325636942062372071629051926267011113850853061686258917379804233217025423353276501458934513970176220150916934128444057189534993750985868503979514784660997963407591843435440964784129406735298303267401701880473032321788504668811310620046217953519183772837949081142644453592289315632198831017651703799587736104875632369121220573102183206374823002939164825836710457424250306738164180088844576372627656578294558197855227272635687576088883951670962521560911953371787532723617560816621130847970951361851175982050181520735827859731660397220091222028885208351263816684674068455459545593233813311874952067127176660898411150638086408004288338658939642313757723067317891630360471383791790164569146744318420632559651902450899192415080091659029525134894406245208703712524542192492470357917283595335156976450348297236817273642377956152563407024751949751928304426242496474875289734226887109056108871288627485334445726844161293388800297789630268999191676641378142408843027904286059319784907474474119415101437081530269382134939666615852110082891594275007610714662460982491229176330707623829100947332352282142868191392705961315969849942797342087874427115341257264835273898318618762029316447779409713831800847167889916123561060175674922559062811295917913136949623624669253305233073950399816689286569567729021564945942148094025944309592108885182058509720468891659884515481927265711825218924566849340424495771596735604179953825117201180479924516781244400116412777442933933316659452196508648574278987532258671787943205003708562338448294243623947342189705703645000872095681760581353076399855219687472142647415149584494409465313672406606509961286035750658652838094578599777785347819686966591215069835926103987937736470490160037689880190588043949664029529372178092952447062848964390612200862447478508789919274977252585367448171943458082480802038079370655060329997550197739539227773812479386405103786291367715067525294430975931648568601900481863657522046211741908564742362493775688231750186412715369385865657259151271402292792992718785893088823814920563172084397366227436703651657992564042597921033365503415547501898229147443963550684307781671138325830314147945869093845644745204061995897890392533376774595152671868327942434080728166901585474792478517679964901132651839547398517882083856771071598337449340771246670889289944405832381931777371475437344392725005942109689808703810786423108895960717931593587432380210051180749480390747657837531391110357516220974739868399011181427124657487748767704729574410441883522732859786898956230142442362107775966551194718417022146499806612316719282047427136971673575062380488339492574853647565341354798474477201250890447566305703409884528485924910279488399318899485752258357723507554799269702612141436063520364797059572163246361887749817254968763426645058451654350041773607869346116285650217317513718606049744429861401805204616231011384472350966971677327063523808966015284986857595394546905119394036972600465697395728541538668457573648198924184950564935384697418981011999124460042111708284036243421726364547116944711293678075195995844392092359164331131484158372407513983254899998890522243430648471233274621209690708154598948324124927721943435633594083598568640831686794008624134624992595378241655562186074297078117205257274322489087971961665709163287403909908772070630461215171384747251690760435115415497077260927639578384750302406464528247996307113047567099873713923524877766427416391352874537336492552667706837608339031642644978866696873842326659252904477593005437155160096562355661482288814603501493326722182272876722136400745249044354792086032273047817431431137165967685097110125153090883847412439039593625710233578428651113558141191453831581698053328940171717135709177030604218668497229100773683672618389537766551166737827938957749845654778922847007549673165399275376080759979065750377865017359256060080251439879975537049795231004258250745962536130227988075999244551434170374720050818257442813789510396382129308879778536288335555250305546068311740198607814921123942009731752535076615157591138555012321670488720650265585029612067203265602030714139871389248302923124655944640149367748586077781773664218797800599948027637053890316074467389795468318949402950953149413867254332908240755479350423187681141017881063079528378186425114254704006768791862639861691834694913492472456901428426648185051505639209829392412204947248160064109745118926025126672697437191475404837573746922338383475345290913244342293610209668669782099847530543553295661417036121981288733829587473828946689162156257917368844311441554343221694942840841307275984203741672751583199232)
            else
              (16023603298143614780132364956403866767312465091078583964867313353218811467508966897428334663602017138481335469111566773810965458193262417848688127086435756855784764139085511867802161324780027904, 21786310410213367332349040047400163960915281576830633560635635674037103068549411419518800395445095131951578536269175724812235292565194758576340383735678843679313892885418455601250832958406885505696510956917236193608356633245441568808974297646448506384912738811704439738058084710188379535685543995124921313258475127707850055542511533329026687350040859581015486860627511213555639819266575473978731342016288560408792293124009133415589050300400255028706908980642218421652865043942264027664311147281159453870292540145107861687824974118230772226640778840649078905216810016261712888088399705821219242351859913987692791692951177625693423317205229404353555460197697487768800835699459982878783550408196201754616264399291106934794760741251365448022448239588693403574574672786256385263256930911859856222733151903249922816311324725014030829409898212141263744030321465346978710218770357731565646279784124686563399882825771210441670761209422472828065379416899834152548009750257982060699144921471597505297828272728299393835421424524927136915077289072280261386875900496855313204933085603698789631826978453094118678991768801045178852403245367300016066031975982384726214195885995364273453343401323997074623461899581467695753168396099709473042799277806576357783619643800558642772279456901991219120220899851524500358939457575788607552150074587528287620180244155249269077793283212694758034239426227154717951597927837161219861976950222686239922631524303754541622776323665249031426655128700153304072158048182387052026337423950808066303048461498679482709516023409061599338427224362367355607602706388790669686628513461295370093777216634289084122565466347121268957844732778344040898114829036854798053991304863234296506505026330491138137871677217361795381007933678115292459787489580085874317962049392234231342571329135977158128692674956173821221183459253971475183176984236605034092480300813915602284483383115269723569690919807327503919629517415267745799816956032516406905832761068967220442369182804869730055873230571363317356550360818284962474005136377149936152747588277341611206213436795946075606215286502308544709817898800121871420864267263556239659447880787806743597833742699637310874119432981814391105587011003291301915006980847306957063315120713828051689126821245340209375162032154801166919701227299648483909502547766305454206495131460300045528024736581815788407547046626066530561593636691617579385700213601239252084609341859091400025533685947709826425343906658983332843989545088321419289218767616416941543575628959808114225866348946230713970930818069887986367907735961655420978153806782612682819362776641808092432720207641493560831071536703878076900556588238854189305486443982291943467449358439598968105590239516024155725695402185997676703612201884394040817470081106167907725184136070699466460785188785553782921345295380196132365179345939293988441890775813222719701691529186762314376011174453738355699433765276040417471555015334199323393717684947761859392445859041310648510549223912291075005909259665666408300981087710148742674677912064830581787364434530697945853689333719228657593844683639277605414462614227780146974273382435695967462930356373931603564764571059537902376817520858180475117307723013282308793512279461865365047041892714982127521828974817447173673635004543271613721324321110665337690918140667274275567371139485662665800759157718589100100593566808522275400127026590279253136608436741083549312100194923734222803166798290302792861308443716840309017446162686409627231856022994590573391731604684515061578975925620162644913962120089640999022740161933146524431430146401145128180857398273457607660069636842430495196465583933251830177388028107660421991306054006705608614204412481959378861350579565178060244873411122115345664613103605705545431417297541860407716627045332990686805435751457624242471455019215245938672033682817575558160957456728271073068231959944187987961427837480148941818772412116210272159361585935065540099048744927217678958839830393728052857138018933005897281152991468600046913296323022897172426052021243722097642094668659605644335035498889344510828075482550494434934127114929201710267697765532260383706527312176029268095227194356095383167587933788248597808399686296541219595050215271404026252913739209720979643085842834338441125338893395624718567192112848605880382156958742818752980428807739173197139651136460706123698080671712778432541354574574984879404962583738198989468878998802041910056881048263708926767458445444303800190100959775485552210806383989332372013782018388019855369560304052472732549805786492001634686689809902644144825233113597926496669510797302242648424546447225413278092874127671855134054042184966282912138486971775544807783503414768902541040765407119099036294139707510088476512232789223291931424304413413714356373168357624915726180202879485386581736046754444772533129945505366347174942495100584926598751604213590876279578902692240105151476491896131080166539648581556840942769077369472252194565256943497680727043955274114829329689181189034878127998261075341439024881277152110708743528929047460196485715519420360130534760377747740414015761518220985476301863360246698560874354583538685109545888150432729642126298183880603741163711604140575044870423354379522955069173315622393525825408034142722748134794806888901997894660506028077355953250040334912694393701193920785386557151000704927098970092785323227029738676893851976578965322565218028199221152620113569069590142452873498534356767416223548383973022796058181935465816168592096924949097305922043021610492561831015871853271296570823875464632808037400497217039914139377611425405653535921100948266335481922687025115862080149785666023836732317451096003279842185033512716064541134855961754025740569818752273506500052661193504524770643506007018457589594734581663654002671267685894318062508815403082689952027869999140302641899672664574626732457825115250887031604629738409136577574233254507936195798414047469679705373808041060435600235500560017945443866142684842722425934286144274127888822889451548213162405736801257034883145479982077022658590015060917974105893711526579343724892931214219406939665291415893238310557007976445437394746673231217424532097277681911533898071556364151886191445905641609488343673731078256622948518888389528784481077859965787156142093045240632206532870414968901764861862960944956176811112865690889489900791930683650100039892684108284122759568667859930447263210798854235449026019170041615235268215773597030953475772625509959888479407312430029663342675224267818211118491912550877436603676994490966593362492690676333222076423677183794406326761204734080392807495149010281672110702074623693252875319842260643646451573532409583832952104039118315008028052743892367138872402527640684694800771349143219286617392899233521165845561428991780408575463719628874642664727949185972527615985929292826391382543563636841757873706229700324063043932714915249728150465364562254880029194467077487622966246187190456507797210040421778996103469051084837543449283925981171063217150632476151516489658150599269035819094189576143819266282079862883529061277854284106675781632)
          else
            if y<16 then
              (161010835730221231839488056984031541345377929740656179107762748205475395529524435410247173384202147871972468346979528526457786808514299703327798360622833454425311104881935616131359696679254248407821207470080, 1800744107884642810859468019718223032370844803332252347224090517276472102229808791424467278910350249756766275365613845924180576705802817505443616247667387810416509246943487267358253354129681110108062885271014820127358031205607604991715561088093167812901810727810210120325808505992102999550397415033844036435594688902856218843850646120458453053702612150130767542002973810417205116719637117340307776251884464402003088353352246160463665922453431597602207430184003284335487783864560315803867056984102214853115173079673845801321665636428114961346132275671859914726953413607262463275488852415837270217154976021068981422456156909597292305743613744279951681551768197336554806934573616269102072247961813923146714216907699324461612168441078788589636879488016124654110458571496791034787844001922869998855588959108489811236490500215063132649327005653896312231738133834856831114996108299598255955244133421312408940289190425091243168058210200488465337711100420039372624035514246004678989069194508221835683702954755468788814991243903078373501310113011518444063031018471847124977426447161825528330469777883941759921288210335766622039382564429162343846081186653359979076832219047006995072635901382392022230395423322444718518296967685639096404261019764927825189876060332937376532722403680435327591554675767056857684479186555961899479459502717448225625566030041402733571678252475436806415858557497444445289600924919201905599324150817302670870451854759471263204200895445290882400244543365061903263386952507415264916604596333528925540002948829563727470867111635765339017753074818962245805255431983948417809155827642792484944269249668569781714747172880467790148083718623808256685808903502541177872339186180013008462035276675751169347967350961173526028995842212848071185940931636089019441665636937921163163537886985150094096862614202869234388424901666134621105275841997359277574976835922867184721251365200868580450890546047261312234579272642149980951990805959106656881960927742538404685134907309274299057434165266394567792677211148497796292669897729867342500467647467639123462872651885594980074209991814211287593170305983095974496133280978741617454917132945640139519564897553911891538167205399139124543384817259588547378645306343088392161026563399823669446629753453272445159197725632280033782924868773841865203367581529483905191132513633620709321305441096074552533037372882537932526303374063809207767045097625280951465443953580832158539666959560561314706755570622273450614881896218546800585449499971741682507078250130406725461565892467226623136624644183621072184466509124463586090609278811460571683899950196087971204707958800728967800405003492638655000351966238729898525131268974900003831805668196621298680521412106922633969250097457963295498898738918236456773197761733503759777398917153881854082604570959121482269003205179775238925479970397056126880225384739469951394801972772291678878262495917127507499153099221519322618493066549938955849090121161602382479570531673197336953098352537462234310953128963359193059641299673908235133465185777557889596789594320192841064299484468190419586072265673059028443375887143375191016065107791549642795732576153854147853144371376967844464216944885714990533403275485473333942280398930940051681493524995296616776690173782751543186877414116127117366115163266743998902603890496593844582774746664995655369330011439339756159894880029304685909274043285427291669011833413231384138360658881512173343918505801527748395327615239122891861365465251246377493460189901275428802827738899979700192691992709410080112945182236551043743879492770798510883898659642119471507439256526818431305750458881647870439665436684574206355820111154782070525653645482749785301357237306821424696723402704154082262920032732079468942724342079517893714879786172969214940317560980577673348484987648801481506596570806355749531552675146906459023058028362840121127048273907659470271819194774518566390296200957487564588655177366305398864712318491346804777019554257315370334748636438058709293454078929636728351920213664523555471643166112204026321654336843456355802361154385613330085319857757148669408426921480278073258242902354407008782840916569435011015727864673768896713614961053688996913422970659727323221569243309869119995730932934548698457998912587787174148304295011319471162715671223750273120838981758744927028281067420915810825309907223173877153805804338955301210522353400351105632767102597747330112739433020882471784818806481140534256763459977084243228436273549161241560169143392308406997886504811649982052491710450647595777846694098219625404512999748339400667224898729380823574852351889497411824041084947084796767627878699811568930100684365360738846211176415794271045194836089643247781155537588588530059644797498607460677313726815272106211067204646509327170022582521626669597862893309008271220669035775987244948662611293299008546772987832021119923497940696916306740712219442849188301257400488321191583561725832303292555852586974647433423283894080363809640982824321533140533204580369054719779509753117831196027023609042895335276577778870133728828893699587565092416827770078928551931691956421347053331333603839146188376342945320540369032046137889161769368332879392679662598712216506567951773753535852694756751366589669455214835124653240151658614715538407981386312957815564355004424204919037455605634224758783413563916824300970593863578099105584844280010426012245071088743733984031721244308473085591539605694448884782728815756251926146792260241236427564524399527195817988142834539749430125697894759014645353278803922319646216670727812700779090258497969148768084301644435254768900886561782830207226915912660143751919050982198593101356209479471034100961809148753704407147739915489108033594976897013804356999808220962714727906662160826247423538377385235724359436834264379626671904090695298751659067504116371758022492723652581735733728812862197757226891603779726707145035619827954652596706742615944138871771122434550517269001017665614176381095446336588421737219176405446184615160260600056978656809018144969808760918020306708298517626123234705692855148626693395370376402118916577496719093348728011950185046196344408848528630485752514669891377896505455515680372279686450637018846068250401828185846623265119000433548927947859947786036946536535841834002639710549229813096272654418153702536359204445589439389442432897435302232706709149034918943085777389832781598129508846508107867824138610086994327043290947205819365543932240223634221984501675860234082649418030478294134195263505868416580921628581403654586707455389088812553569187264222458742278156076126155870216423331184504215522803457037421056430807282408053101144582694305730288965584669187388437555489993636919114485193345169192751418842993488684886491801543462811043241649943046238585932258570057832049093144830279138749670280516515375011867932764893744599054874457500842057827003911004308635130895448895013534659321870309115729516404639327030597106587240568086118244210230514184537236345469721853450916549109000065453608032263837077006460161379496316637643666236612569215260694927362378761314080308308182305249846561925740180974890181366703765766517153482619497854072709391736808231833918274201044324383195390436753200887162442438103903371660400090037742355633667919312412914085745210078300935290650890725802860585793155966016491251196576290187163924611644218288371456740189107055292831656439026608693706744668806107589586493784224079442804719436897062048379376110304151839642603819734713663926438442043340018929067098112)
            else
              if y<17 then
                (1239764912580191782946816816759606919037258930838297817366238791598965489709900869411865110456543151906556498180979307007724797314869990374016522993645395185431366202482348904910967440042412353255297379422774478287273984, 260929673271257448142460295979994947344192129581470102976763596348824946376045146499721011509382195013228844051112858927131147214342108422081875720896824334822589989692830554424232234369109445137170723948869435012502201227277217383157888382188513638020720506453950093639213530599521357023593893764851323548312846955621341913132385602022142364538450439038180848977998967692572074317374842203003162388468006261335559591444123124030683243694763607990553674986682289396126927206549705047193402519058777613059471508272939069640764690369355624156379717395548148037226555306590270588878476241912766746217449798683640047666670407064335878015322039780318775147604844494306290036956718678373915352073847629189768800760087357855057362843877595775117966840057605854138793564479487363789378234389978633189041717863458670683194175192232284801920991162338209154413691319286018222144217859649879113367214095718003596949942422639216021660688766838733154897472283195197590632900133701409392013398306403124937906715095534813203630712092736422091537215043337276414737884191531516464049523386423722216259701283432507584247868560287151523088787724442368066405552772296192282570625779538083257731972491311778425631721840048756814725938976275762003425306574789561749474513701376580668741032954589346514798556879362518146462120033499767726366844946552319425196546692475538192324115536097230209812820543017228195107084262070506029696607737222171907643622789607400854566148044357911240730901379017894762251760977484262751325613973927334005794761223401198148016099792326911833635427530428866157887419005009260862036702042767066964780675228177385444327669184575481617715624366314569905503737454783991470315114779129854347375165029275721883353543339338038533994383421189110247112573212190516979107850359856518872992394691657683800337644810942820590191512684701924587897972523963874276882112691615285284651530586754641983869919594002491276952423783159776537250580566034832479720304182912578873697867766146096378888284052561093277248429369780777083402459311379865398091383919150071995981624778050064740140971593720622177006101207644227508558317442568404845350545381320286255387429429086582784177112733872175932473616959770058213088718293666623331708744571898581435417903667200427030242217850236636102059691444069479666853085992663868348635127349867977015856418958292149726369525491904008933865545894044913409948244683653142985478433750475659991187792479025042357765389855019924531224197510068437484777171211833117622352365239610084583227610745859493509306788636008995521426861583890620379131303499704570764142522200509993238452233465553876169227822532319204469168285736429131127351329478212866416269954254467799806266495235110360875421042249312146215588689009356955804680884418199990764966890528787371324947977538514307243258773284583926501393593511981274453805267895312625516821661186528910016957823015814418623000420488683508967344314403068273218617591927859692236204234769776379874062579987213270283271422732954707464170420401213401326132310995412029742931042650032723008881546615648364782921041853427368025842034262068688898295425907317598906284968725651332440133828594016021189839249961388358421323249916374833056234859986151777093424402231803937564374861395027817886201616771289698829277724746262560934811000676098336624804249323454908474520811191981845755341473476179800139606061421494025964703628180871128236754243724259391575892751020074207697737836993209671965953421263357226448632030077986618849866317790238791072607834481991970062899782831710617952111071887166525090111434333667417797277760102472755395986122631533405268690841277673644549275713425080140723660116651620710884161175339100010072560960886569106814549847990008632410496004532342340277518422201070650819953494645740112725423102873858596260821586258919999758207449331852963917783124506955348148107608969000420416461573983782310419037448098848529247912647327442943963607128355989916246860440226520983792854829002572660653404408436883719007775130774609188570186285951371373620153844349932354848437893415992984738066418592559829594794895629563433468926327922197549733989860438859495009200619930784444434787884799576357535546334375277030086712353815754548848732259320168308544397294801360293278931895425595094015383322890321340495264059233722168034004795246624308236747261180128021819791308863516987032440767449312498826041735613806384933435353197374117501233486365829957112619125867718150672544339227596007733214882636023837106490724845166917818987593046510310274312522738531248948331672915470493991119405467708239879930809408024932995696971396510704412312608482454624376544544847786920096485039809954987029301351146882669114771445003254871367833057029019610451894585277258589699074789899924730860173259805128207224192464077409836245558146561542605635772325456917820972143551455663225169592756598453687792855591718759323213689066598354658959009968301960431147346065467106768516486469143658461102000548043609580551724448439329740661105116199976269202968191105508389892215725018814071880642267859935032436047719188466665461756842856791414460772269905233802286293573783295017922747310850250805104893193720481635486670780878584905299420777600289331344440864416457464844710777151140648027709920827376412747516468056962192485925128178722386856642092341189613137368387771887030457832948185669295906328887467338958659868065881598752007610057817850831392987709994716521239484468842601536958529245298433863212003808060659291780336263612154556320658311443708971433908708427432291927440271022029577924816246056282943256161925260413046879558388923589791873356646497568081460260617096577137215928333591399490620302636442474908724541443362754854851205942132557879467074004545014232721547110818433650552605562596396339528738734275566581887523992760072258850466122821431546195612827338314573362622880198235997347586356975360789730250466627487190745169698894201016527383819174400259858025775870051869809455713242373361091646097960813558039110266667210370394349156504352118852937604449102735305689739951039723816959853638489690885289161269842981498380695050481255340123103872607711430160428012037799189871226289540134128800522168521352311682226685136146442167833134196285260878901200245410305473862881009442971985011733374561400859434287002840485340113125167778526134933300709759307645926999212586873737950953956934831470031315418300360223862552535817091767050575636579039440492873622827108036460638588695056089137548701100185606068636424983982051648100620384549502764314050189034099875015057103869002969475434555040882316963079693193826300511058234589597959171191536916653247957344598116825615141871458231802060783616778331829475137003774769673392116567679963721226348382397738525000914709458345900470746271744644839515269640227501425415159121073222559810805321269804944639159702167038789381990073942893866513428677260281082612431311714697391519814664005806081224521359389575970608402674729897355658293922139578191769002078174494200394442408512196694089317382714658813849398484728891795288978655963336447057531764228123788486468258260006752331044112262523833500031268825168022792120377345284360683518637228993299756361429062410526461853858405051559000490171133722350709618238656489413238202378075066679542411789809426306628739841175067426957674639711927460008792637314723325519576683396378533226770388053940291435619095370490854616289325159498394944263762652556156489232475123100041439387346281999623788868398809291094911698983037221666992284781115877308088244944335909007206292671125739363876433223094355669220803885123840818645986466810946106442849415431275887037791679546122630668166804310086872392044885721895301563233301982907820162397639891975191061835468680140697888372458678089633838579543328184869933023232)
              else
                (10929344124390040853512893100893189991610611925657055123051753031313999412730121034358667352028640216955006940839038467386262335738955234765095705601136396220575369638003478680784474458695542436856386340809296943708527458104525324288, 11063390229650292903386225175183765681863706992037868743991676883972580670663952373240463615244378396877625246497039582740354684038065587532059191797037836140881827206649663467769920019632898405623201267717292142129535219939782424410161151798564102394566162380127403017495455712052313368941203881827882705544813363042734742220530860107265085055715765262478037112462279960536938200342760466121302766131673269563220048230538999046294287724391842864976916533246388768693087813171879968083640986439723346422156222813680351052897708043621431521483993702635689824621967823187357102191340533036192202463552224735040402066252456319669999990682394332274237902853937112472840616354439532165739784881576009878959728479050421708071084957842022776381320343209818302497863401269403103128220787875531875167957576137016809256299662263785913438790438406608792929350517370383738192571355797209381233573968834512372167132166928288938153915968812903783224363318923878619532774343891095797210794371063540347343119028813981671558944256005448432826366801901847079906272068202562247342365033182777769321818635038069682395591135274438418924593568017781220420623199123397275188993209886115377790468136069278422631369152513298047239314446870869103277894199627834655536974120696676820953739192180901619310369284390253886945231001109275297182536518903764160063976059511200683546364626742669701704800842689260671869566465282547736062932114360731320445624704458843847845958168755160660154560755823603032441966356432961956707971204116609961561305367910654719277023814949842846229928482447562264356155733476701978754111655188706363961011521761242626534810302722229882679047025926426100519042351963677828822302098344081222049987544060189511649223634172136185513985506569850923921813469813189598368193400874687813827692946791694387084512622313048550172699111451932255244326993251154542543635678554451013899501028731128612649103914375127117332879144594419722465245996907870696628007365904239070060787112343625150850593605850579416361404249938183605893276806578299715049395891096975941710594680699226387758128216982892513934652465532908457588567243507643501507132953202807943648781752651707004522260377231019504157654570544411703269303214074873128296781259036604633446925220810813913629856957310883578647724702620922820800636524407659339856200833045218424305974667448795993117220221317175211092240058208177236442162955548086130308961024456088602723506207688117588667264381536525750040619387622789690117753075024917722908276653603823605330232443052240993473845269132698682856322297184553843256207699031162159023331555247922988081824361112378719392143907478917456127812651033585180712220221250795004022620993974797100794643432918563673733722311233831330401729778368339380710714177356773174516492774973398932055436822845347484075956548273656121917148003946878990165087162687166843062832924603173551964277604193976240446474263550448155602088492586875261395968535018115336279902294781911249880206366839943257961567128251590425702260125127282857456894711539276759579500756233214356061914887996737842324153129176281914479995828937926566431809160872013510045922494058216645157796509805017579568765585086941581443512775783315394530141774506641654269037638982493100886556638201446336783669236567570329992233982538706720009872252123493633130426318025681714557297183752462155004228360440395754052602539790533149387873590458996684205444379611191455318505909231576670749888598446900231927200237180473085982067625208404832944888528470842542416459173516128546837854858534372300861992897346731647240972227188868836668830672184607578207148244526772903807861046998340907649640750234617256720886828304834531806765876093704472427495567904213690647360085244287923307409544707879607879830180514957239831031083010229943090995105312343248883654389365808562133702306656206529595404452174245362978894820862997628415417238623851726217498600506644606488792306520733746712243156619838723222509427220243416206092269045300847338496059612216284957923808168009662351672265340109133618945674693813061800593956783267233675532015681021643310499315299147892398146532062630032105564239491846124530012484698327339532182168295796932251176391067308491196752758213907442805465163965264857738337163882338661856316172041001922033194879183333732302983458416737140880448233126049575341413809763068207756071904749972302857027981860740629485875262472477407795089064584586880123574447925169307804020672436813980044501881939614952786546276624694748221476278581524816149768257052879591853829814890507098984895449884902003116820952358478161087644025480846884235456920566996821365032777538848898717744713875308482015260017450831041478192346081749226071414905161979455288130725499234473345166244390173683965759621741083169561318024043405706813551714774715882615198748759666440255255687827233691972212833825677305230853822398620756505779365186745981151736152986638526957869504302357543415979536366295382793531448931600020819878213020268873609614509022967770853899617199857246079120137126998682717814887046599344660104673170956599409548540406311189683163298790389068098804806508295349040745532741594369440956555289157030320709331951453687186131623310855062726307552103583303241397893391739020372663224161933749711976847416879635239276334890631884044015767573765518553105516388729589929151212531140515643242494359709622296695679998571405771510335075489791224623143483010045270932562683722575793479270829231188259258676119085469863732757381138311552064157273482066226729203486958788970300738301710755910085666397074058201702610637754684984898787465292720063604245074414833079327690120241304490283604935632915910671329369220078373249766317185818457106890525118984769624229610003335674953287392625710952201215271255295322384139297498269666071096894107979881841871403666034732196459689116075617333451901979221058321376456825959548551048909932205211563699548134839476811173524870119236802194281678873530594929054825750903217342725176724906877330885430265020343974695251810384295443255628119628346095310204612095956839987189276998676262152152692048204424941105440691621666265545022006998007691890931676604927999692915821172737656876669367161977352965063277913031028323192580612465514843839826521579726575655012280083293850337153587004641892703548913588258882953037225368226157114641342363920697143223779267824739127221963528146718644842769027508054116587815975450305987947007192330632133738885349388651075412675953507598173821347741467337312597659713873225369900406832522994111184842283986652112814723453308188537883075012312097544426325254843097239247318922979391220001017882658536416893882080852213286892168586251821091132165102836232584071057572030151355261644603869744945483684708772978841289662735629467499661670060106054569525811537334335421717898316662818428369006393622679941487981276357852245600463964510179646770187257409285469939194586576872619979240139926074661943025727920971741280906362495266039160848067572919788408122249905586962792166886712473100345068123412808170460176597387636083164128922682203457783827926104669101388696357541482017039373903340104265184140138271293402835515568567060294587913622116666993189031738548046985997304802664821698513463879927533040084926739143709076838167160342301073328598180832464131116180515437542263241694195554126862057746256636552434265675941072854119104082323805586780621079687539407938085685461515045706650156085939507394204681442775293362135587375376858897976311113499509995072589021777370009088271931606547055563990131703219141419149926003835714464702419798581659273591343103556770010428304341836378195500376734371481226341451447653457202937957055451871405254739640626129166236988555169429257793252961418150312176184919609108972773421219680903618794409664979145138121269938440234381765445975561718610940101968471931901642469590892672893547796654001060431922576972268164436953755676653205636913831082706969715707837905125466201048702519831054430441907896063558862645937748917369432626375871294351958806952469184121557792458726605667131612131570225057264824661410260447809998696342915547254004474312191192858624)
    else
      if y<27 then
        if y<22 then
          if y<20 then
            if y<19 then
              (123454356780956022823355718230395048030018564874510900348010353835967908441351881339901710486660029072431604986333362240642959725364808821539575436607483480917281527282923247994468063388192859473562582937491256493134751355042648788948210678890496, 167666154029247876088957080640727633854743982907439946799138845541068905029386451890102970660392483256987007788580273856605372086043216824952007345930872058410705551708248815398856770806315038270007516636410020607916397612210089035308861382848361643251907303002394762224682255638722059504250945604748751536555936338197438832796015175875173766512855419254253620482065047989603358127001833223724542378153827748833862189802963519910382616614083922606963266821658169141810810702092929801818064163364627750143122197731567979476885282994382935031114297017162408261661035535538107816660050896152809860241529601761979456310403496152566921686543381889287443756494777048558651734050121577446839952794322177298945435313439623138779334941416778176744092151581465033153618661372876319244960012850300894958641860041021921483912977354038492857643434661926717777056451412432144800689346520199873313130656740873097308157832860569145173315029893629266624345109344726407896335928848776681416988473782586283623676380047909754567834744508749778461736945105693071753658331177561271810084183147225732715992649098414215516565717236313515038354024992636216993565471730361192424280614923291346237059207471005508202285701742687493005237896362244801351424995828706391340444549177015474381626070864410778359091085230833357958131266039579525772500309237430104477032969430879409754226101141550023674225421379479573660469325660356511434784282426033489410304775748470466481163471161429588946575571834210839420403585282183410672151704900363943054031511892444710419210919129160165801216057296770107553100495720801264774113040792682987609288672970384165852777881718778802305921349590728310286573227052970606981156884659642688945907027774770811168739592120210112560690689704199681903275001037635102700849767894010735007551028161774328756444195757735178924223478361407288480255984518466345144959384245558881532841743294880492696742732289026621465337242602425809931209609256181456746925252895413680372382659174488028168023637399301709637511808525081956648452437337146131798336642211836369093104827794360202537813760550277916985812632287083811949972969169175645416424044055674832633604170287941498071888712919450868988509323254838096544312770019590754463374172261023015899238295164437911995675565132747955387120886191220600424924431095143156866738937670466871276500529749282180719690225954677429816519754732104620437150797479056719084038149296961358556790348127609958416456229833171736173574661992914949172129645173778546754012858537730149715737666910890082587033142538219191810087024593651815933450180009286985859204838314573298729138860954488031159738017232678978751605854176057865256281518068562713848188766904018754020135936600962593011629193923895537724777274541233112978072447373884901994456979873725403949016149357547603573049282761189905425957941895740767986007666931457765263399541884694870936764392760630962401157304242292939689005538554246213659750787514715506198313847660975664098602991746166850666441162043119882994213795612674043821760009115615524434240218763156819749177444515588062475344592925166275837678244968295128697430219840536099710287984085057173927057376451389876861636651030596723138755653982546537295106390618572833662336128497926711184704552201902956820642783800189530396257174711836615159505820359547733302619237636184235612972501502710638696513452927315105562979058707985168695397626767446760163285111639334679954336042576092130724405138479173259630191168522195068447836662215501453909663060327450171224312854088067351710917580515286766131863285303474701889533043869748956943995924162444471856365720576280817071703712688687744070431863244930215407374438277625430456006756775494305452399146555495794525996905326128752965084052984955731703797686359939266589282733472059890398160098052102634954367594170966457514314606236511869959145597718053318059492718089729280278823243535660530282668742106870589700686902205590801706112106964877991155302038255849865453299960721737055679467756467805399187413684435365912040854248132952149128623907654022727244759132128482337963049477068911730798289773863531387401563907271078368395292758205312186921734210370949889289506771390360217322174662344268543151481800299919847518697033583730793420300616636494265163157518492348079792097087695526775421626231506196930697551093523307773042042312001454301819531935314939077382435176030424086532979306174526007246145578740687755918850405329255886126357192201048223332954756055595790768148375298096539483410271230446762481191888994166568326482265156627481949812126259625807184707018324437020723430924472690369324954914698968311214133064451438457149834684998618244556149074294008130620120506763827059059104917585485261650164326614127042977508401171576561658944077091471329880737479685493005231111075403677761457766242666688710938360298602701418816602286645698647848024766960018545036455497782301004519338706175391256670639039615784310241607344490190883638213254066428776774546512773117419494206156788892401291694457670590273606359032370199531267638245180929730588034469299603027109238918168743615332001445622442053450522939231428643948178672003556115543237487994566647526907642601403767571662209791649055337938127793543219778531941369431037594441757625112064124585728899631051359355887490043926524648669607839325609545583410192338568624946991128526118580904477759219508874404225820063769639030881194546032752365894727172844805101116865373573921930453959913518995465208895069313988627472326319563777953954870743221282207223842810714832481866258657030713495416197849980595190134762360425604324547756882081558743480705661885241737304636231453208325561628714524602010576639356836960001903072928596137665038775342363952138343138946918123258068882560463948172479314648719858540233345599555796185252962156436337657007785251512728937884472284327647181353444960139996998009305966283060666917789846650219836016506737036463262700380493369260809506838099679635043398445363850564501629770944878909228370532863061732778530074357170908961998311563866736825998788559773709589265456397055111096994630784635997352494938441425148040486814155143781289914936512256781416328481903022739186030912208374653634379104568550457535235171839927907655339440149792564320547597752429196335354070811123931312502210550148230124041676077819578665058318934645066669892278689463819077420679523043375247048020053116281598027690635737331152708474759314425381654891375818152881765774756219384393344650987792945817220822369392085769081172757825831323926410206847745045114960838003048604090619509721407271280445836172880610601474889797665153573288754995827197901976884649108248677215637786440604715010072193166936779063486704336735923390233639657248602672827878413803246451697847738359321587092073027253354400255339882855094754522410561450602133481654301593745915510911845107194819091959217050875349046700877414493182495333830977106993525852507426249448289039777935302199447269848405371539694545736094261263847889180228995810234785535748858160419274643244485565341485957947038217898398955647625570730531502761514631437437013882085544382647895032024292523964091147332627855834799751880457202712889370295134732561781844350032000162772436524063063276718593336206439566489824152085830001960055816466867655716167380081812486319995018226518654084366725024954598853858626796386177886120863723354536304888284717931324882795491332503789312409762995971938483813804446013007166155514470776424264312021354424490358221056899571480087869687114014342527764784993968953483006386626711618726142960081914082266868700430511793229477714129827735308365679477650490492694450267985063724862257177289191968847777821302464007588359035509243928152446808688009690884374514280893366811848441844805733709403712058372535909311520442399722002957796942041490035194880062855302587430923352899130484552568222336330094966037457248055928602817323900803271280974552942122703780362204264984383569891782272715579406531819494827522605268737090702814742277867224887184755766203951658472360357228342967450032532397966780874345051349255814344691546439785078039557414375220605724657490999332393103770931611327585722098892588015859983567930125485366528761213832481829181153069295532929880076299325551716156708059277505115867472642672514336875862925717242296428584929608607299207486070013781025449147684100572115234135830531372584440558881063405663568121029641607359409764956298568853901024225916454867176639168512)
            else
              (965678317877211285491540952949257215523112375599187117905632631671408423097966197128928772320638452479952919892215279026626741649875088123609023371835201980063761017476775518528139312401240612438971290804449852499181908949508056214979895212505429439473909760, 27594685462183490577073338807581305771097721080800909354020068011904817600184542138641902746711106919173454045023113674552004320006278297243561126516090566152942250819830624382704008633690179182958892189455713621722158230186218009876821200542290034714293773104579811897840628329294234885570003164791858303573524428747152192883624792908479631321121141283225499471294017398427450203829229237996518741808072139101186935213901951605094776948991247306413733034536370564655311234918190806562396609243130870898914953909488732686897862603305470250146682202105758260723674258234737413662677840677879853112521639064242348463619980249678001052426285841247215393277625038113433905594647752954036505645467888681358285703633753799841048086654355055237900458205510520130118794986436255955373326928706931984160074259932235384695457785324496448767526711420826529545226716621701790440657812374904715231114863964708266328050509928075042479548656289692197569848712404263959301355988226188326417924754889690693161948643434035388587385455339970690642860373493250875743006069174220719813798643175227425144603930481027672414685792089005935435494351356062563422058821143985984893303635477304160404926488978885211129924328707237688360156329134554925417416663408381761950408254396481204424819040949381738017975462069323731561595535301948872053055763400205702225632366162135686999446242942516610815928565557344564035655638006746164628813120904153351157920844972090058317107885109025595219921243460509889448196745027435332252618216335623780991485606682993718255069407424701419059325453540160746271969677240020958373067203901736912250611587189592780793136924263265438277708683238538828172021660451814599224784431417573202045309582208655212688990551965238801443168173172201756624696405242602416297893027662079583414571723638253173549792452715435297276507385771045754525649753031963991747603811141169100401027195130662682582504981533225951083613868150840497160696358360125465769680395415416055348844989792488445864121305019739729790447980596642481488587919047075352267931380885516875225525169237425505271461444450927986159982105741483371766159075274353767052996847928382980175419930420200498276962186272897634824817276912632804968546458734762279576731949210542238486165204294493942219819861597336802898801769814157461022172092486827352618977118632921565694866311281144357915954688516716139963468718442551093849985595393299447917915502612500808670593116438622853290892088686813127932680461208847217702121930089873185286835137695131488448800869038800137016391699761799762432951904920035443257871016673556517884955526429257697019321436386973645432099363096540267740953894492509081763152190603617982534436213470987375617490199888219583095325599488191401185500062287988675934894147689967486295210596039067374775482013486359494715601006310218551602913893921192674095905824546513976495134173292796541676989197654829407575499418366170916775036360710392829989967501902818788357907573897480600256595311519526249126253930546684949840000691914841985070946065128934768639847218694256193568383736703238353125230177370750604212944439193630343372087076203493237646802675514673991685591014384168510266439346868020732450627738470666273426369029138828691382327853195056515293723382814751486055473051134608466255939060755549682511189763314738365497146047313965135549347616621503089849249673219768269183738721867972543104114569367277066547234539174670411257253127995048085734313647128908365388534522063542149218767339416066616723901281533238004491749362906844291644646999110921349961061290227670409218482095035069497038551683875463116801518562381095826527200070700502961705838549829857278227636774281888671712003583607571949916343852563081155890278587343472190857562512451507572111793940028496711676982084370204335421029519951620204037504611141676200806494120967450077613669515279266410493952415638382505898614744948058492200583939224391758344855299378131250656396103909469781374577990002590358929867140772792751516634376916816113568257324726401766371356168415690902028330096897169075468500781975565097620018041666176597497955934965886677853526577334380047360465706210728477026661389966488111052159075837775181194424868139238459248470342484974284323165548227395308898348776008345203250965679119476625049738167572344531442899685002225200260900051648705570303402190974032182779902026823097264361560230845014255029912326922521717375783503290387620286919538428504127566167342413754547740789485690123284580630603436380297540225749656587996996891215702463986255858316666145438046036422610491104848657789380035108061817256316078972951893453013866809104297153488427184707172123149935213441668043854069138394335656239213641303467886453584033328497906503526189698554796384418939227307586213690958780303738818098080073587923671753141595631629683672171211001697865169713371107913541734021692813738989451522725494228069779687536513566588177228538621626846809974860494782034549263145881239055231708888002312035425027133937773771766424359159088995217269212659598224109610754550974191295949168561278318125438405888237374248980951663839274114239990246694834248542051290047438244999166087036494477391811554663077129378946661715566277843859742328847157631329477342593195455847423738839488489374270299781774727072127537597599839215434080341239926850082567784432905326586189969477804888725020751251392435643978360588521730095650453633003598484541703371526934250705768458454907901375816924235614703302872683519360154684253830261630927930006242579367776135908641141373007656680572141876336999420555667445347728403106462083521066770054355177844632243474891059374920334107129470300082893083774659276841540140136888045806699860968525781170631394614970095016394540825302043476914416099581466157540470693339908381787590564937754386267340453487322368533040907175462333725697462949185649666532033079303313827760167772879176046556923659171077949620785270417999594220453657980609174032117161629501389037438739940489157728112364263267763049183397036261803007655507540593461100430309992172140756221585520197958595997056947822512293491770116340179215842514981304628963086647353695913580592380556888086578700370188993367161256500503516546414521574902592892787305478356069882197521845508131503504788032806564682919527343773799352730085358679874165093249339960488060104175921777202851205746612783330765089357802997387484571365954857805973849970959335102511750636320417754074761322413845609834629994977829859333166674747149885377744168516612598479561007277801539398633693651695338079364237887891820514780880841006950978182376504349587733241709642882809476346772512963298806911491333724497772801469094989478798199081851283380458845299458755306885193181901849616719256071306306634464546445395644630974918809966820848090712639967742151279789562393245379523028507072195357181011801275368363897370765650923156848683240084613970411377553295840012228919792256738791713268714578527936755035204457661089136710089162164791160561989207782739389262110096176861522612709170905274913743438884084348923326815959963017548463217497754277203543463277050811771641549267224361745176562784291708097304633833257376388573606314174750953419594753886765359280384745191841311309004211996097798803420214713654689412125540899292976622545355162219120974127938933396325442861094419165805491885931408524766498998712014170764659103101699899645413363906927531931556413609135205590467309406646596463143813369030107648975494250507715482819581089027808625022445422458540560808145750105592833337774475530672550062273678383692089227837834225863205881691534869325575593665269552842735558147924920947006026770242776565393016794677960127487397297324142274518562752394293167157455692416686284017091258502722491294079090298288833245112407497244606775924681829425806153829921330066323243899491414977341844154601483751904888801489801660784032667000286063665508941249128806136055082904662156527233972618940515392832245983663270403404464164110764502547165684760841536853461998223203058728908996459352272360778252818657245313200782142683957923791146030893363388252280806181212027243519768657343981252835876956761532757945177209713730666352971731437488876123950205981433183845996908235115626362762114865538935778163794283479377702999830735028522901210752354434540896525535458572018096119350747106568698364855831944516449048740323501137101209733072699007307266129060505845718110337719046347905395723622034114693774007762693386702469656405533163308414218660215979188660784061070719322582266255916781888144306375132594527272960)
          else
            if y<21 then
              (11663960480302734076743435654349787056811107834040317152742271161802343825192190885482246042155464431436610713306186084413352704299490576341947832080070556931809915477913804198538369302624379987467807953869877074127677299390392021586907524232795773845323303860031177097216, 1668660009717963167376202492350596823756029565988190586973910205641737462369090068433195539905431289103442694513509350131433708030428462638518751975605713125677677978827353062783810129925208079509099644176015104808678246428378008837185791210601967983512889882162525945512142312689602552831446611265758141237119632032167723456971052216287804678455546581101011943786468845002892494954052583583887571480858177940497744066443798098187154045179519918001007739111793497029849807740643977439410160410478680305811087087718709982179646216664686344980694508260581041939613018748718265572402332811121922231762852480812015118808195941220627920307811065631720498147188530666001407163907606005246733810380710438115620911989893336197535510525042811754189304706456803645502682003164351325280314326654233407942508979361637673111692793064722934947378683908457093603010808975861129182207836877980333783327339370134176459128184193678316047053502782170937212375906450655790063468001932046196509167037449073286709566503380693996850911409009365091438892479091045219397553986846005026327782112371874858485766947191004348221803381183225050473734469995483354787721981900317021706175319766204665941062405335891985461857166016671296297765334578758995019743784605984028590535088851510223632903279551997856612492705754983445607635235904010434810349233595259367816299279902025802904739613754400935556977547287724914553839442435299145745610309066316106894814356450761546702361742381223511361738789331668261279198394956058244465587229076590546753032013506548419557258827338168333350648609675576137095997217662471439395053995672952441678898507944736328030260617220974237138847013422542788518914604829854145730196319561517240337770716483975340435459378550687197025130515433577834810895613735306952750335030002367424412735401893422232260548940948068541967682010851656438836900186420475876082538921244555091469444809308082021828464179672822053285450425656682802630693238607072868107128772441355889205206057140445524819903255017866096652070736006085619688272448040282722906569427186298821033750445318204223142326782972209764213525720000380886619575244990494998177464159580744537207524936984710672329328103635203022636481124389056187565447741923742452188907657731062105210528913115701461261229027157109342716069951737071613392421640466074431057950358460846649229690603238905867341372246355220717020687285848847070439975741840912013691592779920420225039846428439426177720918072590803065971884105361709289371593659447191586101268663087572307924736928201416977675998825870106897261362211860006138521566738648457436930810546835267303801587216649559213385037239727785056379538561800714798091819908154061455361992979577419142206483257238078397149266845588093099512297038568823370826193435249740290113562834664821414824160255880052856238480947018530806638476977779388307223591042560698337492750999564696874327826289371547982321854808340034867906455018523342361241790907660532098331429348043417890645686583881675868878480830407622146744832984520638383499787243837305668575477280906783874709103214776376686984943187660073839947952423936675911676824357279569674902017135665063457434851308440878674295408331094991795798751223983895718815009137277949946807979804956566362480515282745031213171238688977997315124986327964353300234892821030544887289578387708589646583232098665300324620089002780543829076390981803263330709038659773913272632578506694774577691576045897841824561908730965359521807261392035780035674671461312049921851056440526661755496687800065200139798263566334249158498989834453241798224802382376653917358648316577125870538164616714760080710141699376767069485004088505412183297664708876700410675273868774533880938372375078450220170078796168421121209262595041287408608388405649192792292561885002699723475183901756170539575047808243462604214952453140318152705815738671501964769093994922806313547606742965581570469971413972817434621246716470036021745116401624740350343936793372461446040111343674744584717319130382503266180276078557609108269948207791244546654903525241921198053438847493316837923961744829822980190990920283546883270656851560763627735015717150777299882344638363826614041410777787860796701135179356068758094937897742415378074573517555915492327648150006194823603495539026739137761989596106047323282288483411005962075834543660181160565362810129786346366586983436854845380406455738363722187192703462229531395907530444680875087383075082881880876158381215767432763117623686617388836847004194242456627860424460972877666688083407769982382103886865058176851679953554807962089236288532394369399305350930825976878190702018429496630182312940108025102289779540690529628177612703914636215076336481475470299455536606210218118840322036656078464267348160828585977193125881498308652509912588947822397879522547665315268049426526776190412455392333593293495007510341483101876717940569100088505279525135845451115553921452218514016939350091993958924384595638289758953265484000169041258931413181515647188336981917696615428990786498991709934031334523949347723530272359275399837673697013164868957085615124144549261619055786205067856775302280779861201444847172666682297687920334562220723172629167728590253113467114473973591235490851616419174953872984548670524100929082604097603868306216662917766783092073452248854709088399816658367056996500355937027006850408235730392168686002501909225553754154248914724618581665027571581302782030701910532789181958187202551070222576949467899149933860738463844811086730512248624846098234101928265739056892039600992838660457349388341293752930944793924397018142209193647557497715405346494324082427736004873181305569295903597453946825860084405620257822635110743752904602588973974217061834483978132653010069152844424062570207339636108983358769210480752005694183376911272724220244347370538415102244398965618210422149276258403754506984822496627890894560096975689609278513853178408805006971565028807239023148840071723798369571137686485183229396271932688761276717276735651338466972751176473479685388097133722758860633791842980383659607089464400567717777407589575038302450042887538445089637344700365998657384678935180843351214827161848438654229241983072968474758155756479183394457907455775251164199616569379306923050204067507959251649034860812358639515646116312113354464575108840810784784110906802191889455960035392806839862637311149523164558106774156047138111747178677823484057891204898499531193968847314665629250840786393265703347717287459571272758629042211336898844879809911032856264407963198650735872444906249980556795646112263846543721129476391773509164409943678425931092967334869973987647563921326891155666875931598514657965411284189217275527695950916393104284352034120159209429189318533474883714357773651017581795760994722539577005952856016798910940167700753994851391486898873385548975376671944395265086354205344940502425426430412906407391977837584538869910178853596995966055759188476394460725982439040453286688965590536310193915466693551280105200785983098511667664409949318126839251824299416567499981731228630323451161952580682435030974700946303239225888518634760704309173739242148552400307257434539413068673117677878295361588254310780900805029773043404047106258023096471308950651888764979736186209044108367512681801730996617933234552062041003195134280139532693583897873935340044852819443638076278982049612639619033923638490350954919407431169239851730247634553829938144508711512054631833043527788730281836296289610403741096072828880210989693057259964420804690257517963128962190358549566162962803501046149745498520377324888281949675519383280676976010980955798411838453986040645583977104785123789141853151897332751670425356993180370951702865510166789940977432513207433061440442392925796487677858553309473676326886873636269175227258560392319466665865411853569210216835287761478475385510786080956801407712377799053786713146229096099061365463733199075970097786917523909660356777563380888438241082534678079610357978392775747695833636919439958488606826683249767305495041730998485800884477018051147795838693041750315025571778734426764039748894613157658035856246688604916507567043071215418590920361553028006528232676803673693879725057386582679658722114842927312339796924017608348241500303778490938597247273506238278566418941921661133759142692375606589088429785069417169631277907465298259687058687173011194579189867197540771183642694681742629274643162641283353218754692955667988875635068381594261564671295215643740561096297637926398222231275941416758908040377418277105821685771298484539695372584895565906845357484009796134358538540448999142952391730274756029135825069664744387343581268104574886513473916736645365760)
            else
              (93453153644691102213007641930525759646305097310839279214070411805209805469367998611054474269586789925295351713924213165807242072787266551182781217891565169884883193064518503320896785061749831497885581247799057567487376398198251166005851485087035346507160940265735974983079297963786240, 9442754521246904368722216176521774940033968115914451557169132794994639973530696933056697662872796744335783107962576317232808245583858809269383713178452924715719196837420037958542985453703320792578446925934487654621752169155920402386354843450813038510439830939262834174424990594982508030751767622622921724452616069576971366026792185415489932786759598910815332749357496805884269440585663581909102904153486918610404324739623232827650176408151641591171859295600711927396896209909919381754648773232516153437687148601459210395035879333826569138549429935190818101708185624088570238715596897199177330856765074180755138939207968953755514520259944953856312150371317755862459557853270363104163188555877719433742189312228710286463887719537399223988550046260302445532125745355241492357531286862258115737135006159331837058071302621423450520276596329078878487608204334161770086192210193067232051376988529483318519772007432651091154812721631348708482903140965387700121560388285476784854875998163504618410459200291511456806870423134984526485989896416368340581370398630129267187962278488829252170079374952648792625486467645316626788449653285529956726497985415001248225323216124541887294705957069939055571305270811623017641077565591522991546397782230508038226654330801145728670181503092529733307821157420009597243898539259701096536394531388428117599371310888562717205536395413187414331661183105206283255709025256949984235414838259243140600643887387784578088110622026262799872998211713621014522654516940463038870169717989989711756983877441088752379099959910589888097158312173195416976671567051893228161044249039727114782877260173550099426407676181314717935096188295676314532307795036562284351863308510661312225523119331495071417257347814833770745475567224535663807147189879005533665918433286060430797476259024293082364752448030803566090897033127788092996467321676729444408099920866257397689771586135891760294607115987583848307351225120312843192475403295145001258013765544271947337827717143005307385233720918676819629816910345033715692122981068238478891371139065322408735604558059681654179958436096815222951061515037668127260637549562717443282698435122786662621307621933944937476698428978706751735701367472279405796234700871571556264700710285896896262094193979714408987732929149955761968032358387729863658313074039377135231093010449616403792116634699166491385547211364055155727387818088811339032471681148219329984583335363693878618687323596997191135340996652523434233582816877199544838607919144685223807991622698209700575030067769687285674555625282316811969214143229086043987290654650509000858959712662183814928191150214434598493682168394662042717046856059743331211277091930878929913667103339661083773275277339124548637332076479350571629721819694045116749253652370010640760297781661568712957676427058715021265530188055110364360759541701006531624719282445273951607201562685581834497138019941988353413708787543441126048399726697549321534684372372484568900021130351631569016959010156250195977182923087791183815037827083652584328137233025019188844751092692760969451690845566751940506848512934238279808231177358907627260602081401476523007242564243481348034307176432134237054632328800353283544550658787267548527063510466922520697628556477366400797677099827023156495698759101892662712626785002284550602512623962496082879138579686573775067914601359424770467258708437501524122712504359375212155946313292916814636154028372073578528148989125478299785854759332405211193028313986331882291069904195325018781556446384926135240542003852725117415931780668595812577297680608855380999316052257943493060690019562950366786392187174518023638355889775926679610872832954018308055992087738283285280486741898753603329194618638209627128055437794074985007793528412300330777081733882454511827612006569369767820927004106474209002991343005788965185865355059360656193280254880505553866771030746857010437223850365396920646652547838771420092934371120397513069596140933925536192746144032589619874684657284125705182697248369757965830071629213979246964331215995128640749397156603074773662482770300931131281912150244599190902814594321759903639409071130331423044091335575495422470339764224940140210653873888101910033993703124182680416377343600302936653991494625943445032605088201713837961146149681072643100203498394309449491088561691337012981692130427517281034741986347033011522588422866266903295247785844477638527934997553246562224685532038804457377306556748560368019725916551959917963304182374109909339602495872658153454198947094503481381772296590956071737589034533260647406943080965440081662936102783999821229466746073764216300054705557753396734795316880972766546438113674613500579312015524232301684297013948599432155200810833433223866864537514236762293696467699923411182322996198076118021664262604807608122929028486976839173739717850260012759535288749030695654744505928085507567301779969314274302650047302787481710239191622714642617883465443166712807155328725555190228385159586507148070817147337798135044917352551471260997912874275574787627943155833393444958637550820230063681875750116515912492945311988329311316186590315000775722080516716823832198519493144598938177366850466595089565564083195629781641796373651501178795574971905507627345619387426059952766964775659392438215260043038136283823777126176976279504543187289709462643321452581913745243444247606058851707513135680063692873143767536793435587739945011506604367097671656607449004918725485557933496651172013175118251198114694197468325842893684877443383718900027356757468638625588572424936389535270466779383130684533614629641813795467708522477238959788970038838291777249276971051696003561604648175846273224660001955296529357572756017886603141890736815386370652876309706129402554192543983361583497994279164556047281986921520163717873864520928061663930276651786079357746815675548531014674418181935274062747508630034954545447573865162062296366009767244697596859341261436612529272009952620062041871518758435224206807739078389598496685424310206770449209724690336098052043070426122989616638559771159543419003921340364795620656818597960443341356707648807367013319876494965171439503004815487186530540463555250425940876186523448697183351393561155391845126800013450287480106268077050614527494564413210948529188834223470814793038279476858431230037202555478342649747894601277998622844468029295454392380843931310268108905356838744305053467779166887225150006426053620212173420138801134076868118721219807847795998459994408325256180381448398091628767489504214758921544969270053457790111818372467682064257483963948973392950662430090162375459350334606435779521789599807218180262479005253741975647319664190577804088221237056159098674420283672148939759787908866277455335398576639014053548506086610259879265656181506889672062532924745648909125147109413132891496061876220239486119249880846500255448044945355895998376552638255521017230413814828757551080808283039127313026553482206780999045029900128369851489706312506617546424553756477074238891210644241112368025492787341277762973239642515941619787862083250412901075251050833784486482495733632805020376393832074882030439317499051285591817444912569305569027435109662389805394487950339629946171401321964726272029962368239186552715678703496981582383092676375488162250587926283018691239422753177300310937219430764876831704572947964184993205878756183721186248719378421623154487936110366398115399407278509278384296824751142404413600833024506921540440963472500604621054975786265612311392185877092984456353255972190026212378846062906359276403371398809842015874537889732228617970275912709802357917601457241329032111609220468158126028232608266326737734772746862707777613973929634541546339639701204991467989859541522056405258757823985347821427527318461070562328214341307224127823171424897043408972254894449686278811972131746879943455836960971068961931386895765943803467230385088164882304591314119923160687313216170440787817528286315583783804532033921318444358257591449374160997410136872570000361019051972800024568045873894023609963812009332033873778325674193722890963298158373672914372409932415521561194178665156067238879354616550879901604961383391634925492682100022060553449083220041812538583921325024246832063392789176513371395870929198267920157285671445590339704395172544633893816155887974986171602605760612810612513430424283759471503811661127319245855487855224109650815278431627298849009176153848445067318237945777172543033568241052637444879499853845607440580844017556993789738183659413055107107874891522222059049134416136936451298282210631897948187384891104515657568872241821845617928649988424084755322260608021610776476360392002216500422445205219352400354270577679968665113371039561162616284905472)
        else
          if y<24 then
            if y<23 then
              (494984161849124275609557847150110853567975226575249802449282101018533172384750342605397193475467358910878827769557438371845605783028388492140473573118406901859399427305287981087846133799115586634519234209704928444291394004872296939184255331817236290530515019687658161773955332878654677145138495488, 1125098657122604051784302764852517680341257236617249669605859375384661746341603494837506782086849896672375967221646919615688690562461954597880426275833511484144092692530178773623690703984278028701192872235759824301048268846874259715710183158020132469656053078230547071946023049678116259651733716444992796443395898160278274819641505948653718068977057555867347161246608703496247715321803786517244775951852436115766503221323158224948497517762045026637460721239246757526809879082818316888059576443894344112896524540759842727093138868180071486680479436895678116485220095480147851877343546339199725024683209919838762346326846911631875515995239405736867777250256919209811028570574596731956947671592148691256006173547323878278114453404750013090966763463596482785874518748119561396583047698494251512541097219370089882470777789044382687662996392313883259965871963140816684592658273134501611425806806395211801058863695631107902843031771946617764825773269590178663434537354210125071937727299368819592466986754860760378042918644089187324792357023032878123616784092397520123461709518186231855674913271802000702332346029364227500858624284312584136480475506984588372702889812015380319990126354364826665461826119578138433010619714386523518586962543687814696721420394925870019329052472422249507215726890061702234016160936438280034058307790287950494449564028683007783034102537660307933007299756202336771627447099099637476728675159496207319499703508898706751204104942832147242910569096896598731147537818520359391116551009407249907163596340861809799693109942368705318985366687530772927876326455639406143223577549839148890275754059418389998525117635824490503754538057986317456775472664038340321484882121317746151437310500042561758688292601196219741410380265604825508847849020368559228657168856725388686541284324261162393033505608541519855829576039358261103030553156155836127458522407591419125720500161310044023445741294784800007414977956880557675436014021118971919820234597383467067288920044140548846235052938462106490665515004497954984816910651540394542604930577967055493123990391565137922274290495502934666394008870536329253578881066235652171016828410480136336479807200593335902844926276463624759811593257574767208158365236728648473596938250392668316940886123606495153243564803066731291814816511453422774166544530258384851339526079981550282542391763003728388979529960093336944802961095114522744134967809859908227277298942951490830130237468202816163040374724665245961131374718337323365073696884325792652182845947571186533840601556295797898235669989058300591359533725313009481613909959051056747725019885925860725773009211688700044252167485387096973566745768934231006835451371520408083164958432552527156125631952904692021258616360485042278151389340386025610216476106549357656006497899912059920418388618566965007041319760233012982173638148523959933435157554457855631346054644569592209049122920467005937863923238155604732534670224818967183171319640568715417479436128909516743852917626069212996112647348332079804954457523634391372029581121172098155450393845748645483158056948036522824446801727086257548596246735373796475059389781881333485404722128855135049769955320653698876133285902092077573880646260788367422702063410482607482755075298356319733157659020761250799250504384339383874057165713692442067449498201757998250780949955201228018784463909708335010907123591036430431936425611618974773900935127499461866102298295202801239138371783230542667331350585764005901999319186621122572808412170748872937816867251387689768332906546482536624812580727349263551890978428368897501604994918528899862658378167482239306766931197780434179136744424318625051993184509391659857661343235590721552464325560564936336401733650061826675761899129842064208210474316063579031968061508732057561811396072704661046034124730717362148830598745726924039608879360859613731743920577888201694814656822382824823412251386590131684296475218193734762004716296811621922539048944879679912782806190382319398392932529345135509354743845025484523628055419034450522857305127619193316112007584258909120012110533814096919606254376050551813918432633329329717077935148052777973915735301904060635481173666942417899791390555109789243798595638161129458142217353025377323448603762589023147874456910903645985375254390629635212122292419287012505300590085397100186448254514883026705241894995376663047062021952795230000401014667103823192749759937106415201341623557788917775335346895289096979723481846129318624322770729780311691182233871917706029032183417297442454398006474095567747354536225534298207917462250941412327628758065814510771655329327995273682796511984366428226889831081728966904423829225423771900249234860796174098196604664216113528830625485490109447766849880238093115254711621100560724490709458848153632577600070551356227496196890252203208856203320222214844999850097031344645262656907012074354293889188417278570086144809488793887305182348748370807138948206939900065014246253260311298695256790001133680037161950448111038119299258436685922871218794693252953926444017947742111861347553306313082946163239698268973274568152537609302420852337669058085805205112555676728924776145859164441008766873009672246807987417165637435031560163751296890495449613652325258230385965803696454826528844953502341192352775474974755191259301071149370829787570976501211474403417881820679251307167170626235684638235747003385574504769859717515963798066044762422307526887782647284077337547516517302088733384877282485572400287301510980297936235275706288400652971897475376623658949545456592744264367154695389363624492325960559141176907524136969254111834873216659704292920662506521097661454098579248349047968037811203266560650079631303851230981185361205024695353093378183056199041613596508091654368136418456339295334964332824578551440189904521501111476313725595247702945253338889352885904767451245066048205213691460562533228180276638555805444483012450526005633171750437014677675693776161650745720672385440495103107895374268753103899251641667081363147261293847646483848097602363535482376242777891932976003694428437517238638649316701114431679511790760858100412551061556823278530906774114870430922339584756027167096408992682461097978804940637880599010591562432277324929648089449298790691636697503922978297192153354665072992445250937918598758210338662917106962572275187300660804964295542901586454776920054318068016342171288800814622769061263378580442582235668672891785115278970213919240185232071030482829535214650636131734695193824596033805955819740906202158591431716703375769955231436373489706536184248332937751420569802691904595354932379044249227581813428737227571260414451146458277330951317457004989849946791845104312397177606718876607512411572191297291013694387536183823083005981796139196939941559728381303601495324428351264862011206631176463855631882112516356807500961108175199972572883186840952923495745945177390736910523895052345391108721085669677931157475863489874781275284126040463662437309000308000359134501098508447256029957410162121393784156352098581928621002854360047773774131398069355338141611613243700616939366862633305107172659707111997238713001182900472112208470599587830447979433008666606773066379683807035899051109393259043692331966709231860328152233626248334513688775592268634575318267631724698151933478422952559263656297982736377825548093116825768463028707775858663204694589592718299356364537507497998032676402578942676760235499999462135008149743137828080835598866764152024073270164625004899026905875600254450414157904542867648289302878207477366370991693563690351520044605292491492243661427530449234406870851201204066644906373992115919432413100313696098484753735859546360632592150748474617331609872544830584516346954735349962731651138863855473937798011063435986310391952725377028559044175888804974894079302091611164768403945608725199770270821951504624049569608918000351628095145704992187557088061895564463920496845040646320293325782608456368466250541204859192756573174533810229597908716816039918350662476254724380107320611644162958942222005978652176288825725955858155718292183209682652876475927629477339651300184996191050685501043066800147066906097016190107432286348710106236115867457599948012918025290787087516580529170687527057404121794007294452710112059972025854565728047829327082553828815672748581373753919986782327157730801172499880929113661644942013340746027112311786459756633181903731778091600916896412461782487212449999583741208152020709612270724033875244961869625358675349875360804763106877853813298490777901820769973450128737529583033343445825429208193052023194548967782663209867826977243537309404794033593497269526639032945715065898332349435126076154450082812812861144124270462706170955818650132959693111547080993921889385885035680005622401124335005381607417385583278750264275759638407887439527936)
            else
              (9387466137804316390471797504071099621398986856294879140418919474974918787190318550327074734101346464196898854530127711181678398348370023205332895968335564443190553528326599052093146518218421555922984652952950007773598653504272054097780338704273673154360137438496655931477743110298206427352058473134084845207552, 1613924207221692423796434817415322483082169370216959717951731522045314395961902997353365019014414031176766228983480580846704631935333890666567838338339470927260593898577132288983390335018556097952405968097449659162649807162859383481784442706192000671312706406574899347857435966067054046990821527623137199233687295997550271968565211509020890829446961919778173259893946053701581799504847323860022099759078587657985964540605819689122178830909513406566950003008182634100587372088721538262220151692918915056220312033753304374268574131949943092520072182079633680687214178282168352782626344402329105464287979648930770062033559011040047906646439447461579947733963606960396422384241937641903103889711957792829540583376468447554192533847916004123871752341272747693834873199198323668329753657218249160462104269699323217853692949572325637307139029981871445861359323268495792460845170494959274486225149530630050649872579805133857402153860982461475369539738670211789190438998644534341369932744483905193644046928573203953747798067931400062161692351038863865292196356320896648252327984020045272935700020163097844461877973798363661660266242362069280218980914343447965505517653408045382588200133627130736200398765722228180013893856395847563734953489870158941639917557425624056201879952908968774787181505949101490440195658886817722908357089156481321920204453311597148393524503965368929496388720687689022296160871762141170116367436051792481865841457424654799276679558854418873532549702489029895984646025868970147577236599089938510230901697758023995462481481184980208905294404445248716146032650900808951966516373134091676870261541189832128833086020616203137972859304123061500921584773547950333540522571395939316479682116517683365947398650609751240766236926754440062167517828286809071294698578381003259592799332088135933068407738770823747500197999610399297709369421214182244878338782457769581645694591071502343492747109924390348749728461449949552165934401765332239657416343425992721388351423024718564312059313569850764084951949992573634958795790327195077283381398401103749389789076842029553460646911070442028727112593659567330045599694330490004358951778616901050502830944755115966601352007496132657561724389111114373498115204540914332677952807026969987685477826933243186711674456957840752548240505610326381504910495962631249705799385262334460971914313191261217681011026503905355092802548112583164257632219828874035407649837964041106258176755341272449346569099686349881141302385792571263311313951671939792949564177278747810477225542037736006790098929594913410831488330473329618485088486267541865651410962003825884640316898684754160202176200245549004881217623538665308535928167010031688628944771920998961282621713384491091635419429445875099610121542437615990871175924591633084299754102558746772988253677249639533747680396112435972633544457672249883943766568474561180934764650984306165570155439071064060774439180507673827392553754587360013974203061320130824636945639921606408008812112911617996076832549113269504144091297510908221952083900604183333991710568228303273791250876456743314459812070594650920738164103123145471844894296411704984959779546318429543905768562624385611385528351990492577265439388860549810422341872832361833480121974133096772601973957530784157112578201773134333265241536891223658554796800715994986495496248621150931967223630090389495699476471154565935471360578487738802159232452418198343162911345409752151947333260514244155845643508463306205501266553387625790096110775075621083197225444915562133237345664620289821580441766189919212042979496671813240323953695475705245672477376101389921473682344387428528065741923003533808701894831862516219392001350013973396227958708450632370279759430010984699328672473717249363873598040102021729105117248563720788667185158748498618201764292779103178604236791751067088510823609412968358506584176639862100513282946832320728715168289278330797980696345605721284808353959790930144921596988260889484713455718674050687475804456715120896149887383373982713092604889683002962059474097052391241569484760148073081709279189095755276235412528319022524687018173476702358168924866965281742416562752379866948261886988363282291865977540014740292170304383478542077386382791167742637415477129633574831618560426181326432642320091667452477225024213421066887780592402056161013035954712102325614088078620008587469301281090954098853667603955586232745625655308566841039411814230196945273468263604377223993308175518246148763729174982399042023126846960007325527318024727357062449436844337778538491400423191837218731579080504649704846098957958931888391272256423794868078421565619112939874793256982652999323610829550782844925833394983939966721248771246138915044770037242859347410860226176310495936686016253576018174816972087876172653166260665263838009381209723917219301029054819567805914733296098336021053706106283777406757352933647594921244960380995289979133376492466813820655818155677580999291313603263303165418312218589043733892269277847672370390982440290232080005451552491093032761505917740355556503173876021629286562646038541050238288399690077011875807083182260244023428726872276251143693456844956863076293213534383692679034069678732346839455199330583922503673354228780264271372608831889928471034811923953807506005200972551969437509743907148481380860548029302486610076467694272213587513439366937280078966271710122991659987279387219852295716250919164372316722965813420155772587538096634708648019151699756976588746702818623239090806185683561708532281804267011521587967038376939539459422720279352722868711113815768120426235742069550879332961169070017690332456680633496018258240491189732760162476642991813348435601462104116911120970877492635445719229752147829240161420897636242272913730916658250311368723967221045002790094291061227752387843789931056823006069558807839098631270271595692506366437283920483174572072483378753974651931304224846040025575585155127269097687858393727350473452815607837722999952414999275932052874260176048235741641680056073200012561660874314680842788468866059989745922832607163660873487050431118299551437084182256616443456198921728279113957866450401656136877771510994405479768254692948029140198199325733852966414586952991676144547261403363811049173298812187350642018781818083025908708628277798234824597462947483456697167050622401240799761357962276106225056453678098686134401559459760703851357424140599602379921625127028784423480176339195937310972381235067815346065023773840065257696348033240835993778782101798655205917120977896197412277576574331382418855903555616989682051091189151150009791468948337368246541031677654912333300665613955473080873433040845432234757589595874190967166757477628513409330438570192174209825939723036258808751308303406325589257643903290830927092631769411244030728368646528805976234523569685615226084742256124391066367292355337957736217081258614917285539830338348682503630626249105147766872206807513318603500088221028206570079217843319633180326168872033973126292853877391154633989465477341492889248569910102205545711240454414736491832737109315286546072860883297664691874829820148904654243941248926575394439444062507192120888325462092451458251791406205202879937400721099649102994039011661483463950897160682690710118374609849361315945791558980188841611223348808736592796805880848117518669842930731053243431806084381156533980038119614824753173143759497989863685803944902870724016867195137391072530316206997055435377536316544933149642695602759664814639908662241271338236377750061156768575325771265591277165664406776859039815966077826746312383765186014682756218238400379018461764783336572234480226167882681773637839802712341496388528218694869656269451926140755647608930982294087243756567639713987534307396684150146226472148322468345736593169448400229168273144572593902839358611109260041529263138590848695892424964864170531564642866590250791066375774130040233649436588162785593323337140550249272585204929184367187974192071759979279121277353007427680757633048657373971783516936912031086053621255705766474016843659681168380279214832638709831351574366529889248384447400615985175374620834082633585943214647363700379066562460110213840324712010559818795083962053915076957299856657620044103391472797001479211605405728906688055618063989436547530404622120011265941463294328098329173089723330430358226778001188497193989206596366865388701276162586575019357827175083022569125593250820962289000819660608882269397801875456483901477799070832731783910844584010973381015391324115736511696416101566028432156961691366557617014141911253761183962968199497173070673532987299785189531108021498362286051850064815770392352766760592067353290412800872448487255161453835286453134691191773105984121691101788905712099321279033450837290728334483831000098427050604338610176)
          else
            if y<25 then
              (88993824557460193809297918627072805254039409585731175491256608210942910602107600761653381094729267549118868540761081054254443217712214163140843920187639287770148267686649889129604787802344448229650623110313561627721583749247820516096028667652430366235624329635941175102846209067464153743297588921019098073301567107361669120, 220911473056652154508340458535863242378839259979031254660234474339888977392694312164809556837064997020446490439444456091886898576655082062824604382432202431983208668178632521890096321926332046160151133010676084433198136683030665264514387380622341300788104792838307326571133410290979146552163405661035222036239906017621544782811543081109585554330667014235862009763933402336876468242495700746930766708903859771303071906327138189749590114391935780534675569944219791336145796853880023105807289632590325440070025330100979613707822723247005498315595443100741373289314747169209799849575606981504488440149138106961052979664822197899559316803231067300540494836310011977945606467127627461132665175675458807876139027948340760820139890803978820812117204809576189398685740938360099694239014425906418995090283198691975129864610554243553326337912712894454968036048345567918032414333351880733761768376364464611194500859967734012414412545015680484281693756268349874110826425926771419119240478552028286498752079528681051040123365078235524328149868714456209630933982987574401975883931949158795004284053810500080035072872821445663445299105604607982074093916389408091675520496479799404060075208634544942264210939663878098574622372784400524133237711315178756569124577613589901642770297309072343626790083303876976012513247823763224091956835640229304764409670966660266965896900624711566116806148345375778780075116384540562504762293837934615736299205226133107262832568182575414033528833607843459619824983796596302855897007095791741969908630021243363017806696341845648769749662049306871804524206797517142910274298221693358056759284210437527839595174117583759650737693026096818750820365890858407184723055461341433156426874183832437096214760139421161101873396098855547822973689135356051588607603230375390209770271040689114666162626839396153746826442002334677310005415091348359834068929759945050296297698119933658651168324770963099284282087505527944805458118130213820557326515174789780319660500190294930966684377111208005947541301276906589347285022143521153029192551963985400067648461197022297181045335876830866121823831132945838891261061885559336949940973815462412619296491232467373700233958253919015836361382583736247177029285455988716186490914516683562622988823767811166913970337402242674979286162846996243187898703117014625806776802054832343954474441156852556004574434072993483336693703526000319955395377342131077467323212543111735799684239260168876044934962769866719976622230519704970331653535648418715461374748996538075409002039435939088744940877152496879131328545566768686929162439933509042900766410087096687166337564963543538614662544735577409072065522081022080062189941807097843309946023975342933076549901849751161345024106486192473507685891011341362959505990923999184925205476243762454082540531421063321601403733994074035225677470704709620804831762454058469120506623838132470601692823238675801785009716798389511678729905642457756114071963920048047370912943144056881640628362455905660312147240227650068507979885284360004532048324236927308363684172062274948642072918035526181559092485965629730597964484350749817663414757474724426599251553917104609943056044628652063499248553317503828918411262501882182554116100077837827582489131673214164477580054944925642249596959896423756382290387127953672585427169267511055401599288311756521230974439705613109986233251786530637485666626787522266827347594103355015086432197811039658482341012621611364110385031254137812924749397265820846936508411196386223552334049183923542967087334741203827775306774170903848502131169721817407070574472393008150244085456260139069786748162036400532058502953813216818430851336918732944040823975523573651593147044630696573076218715154110690090389656968953316774173991153721184389873810958728872822138165253513205640148017533434845887482245001674172795125678889000744619727206430823908014654936103314955210292251096740811288816604872528102933038864108693509096591093537526682128893715993997012472832300665664504409484326502582282203603960667579044843025880447686077282418534042339975772004531818343221784840281505664131071659386118953483791684863001946325057159583071934158170121918552297691593748793411948103951720881019841945298442162050902291255654417316146049554342807405480938252212674831454537765841597187619977031400125062451635515183091922666857933735164790197433564235624302315150497309285402666018442542969481412955780160609778632684570917877578036486483549711420785445838307430762213870230362951457004834814564542024360127812062161232301847055146986529345894603154705643024052172952380762462713261126981098251545840046971180585415469795125922098065418948872074577340973871486496988400434486845256576168399140723921476617404846331380482860542704748954410951022594711515152603089522148283657328657903781686958066080345043441745862257986988443730385293972782537848340545361085395429177147671739562032948680524749011307993003589115211991477567152244854171904976499422921638559623846555364987730510640566495154289755274295500212313944296062296078876999099076630805632251724626670177638850624707140200700944617458582070322697181284868614770535082490489161249469259586884107633289603660664627953422138006523275879082056673015799523744392100918458227129717168882737235471425107070970701104746204424435050618209725220822290381509285153546785326058053542680246386604445346111519835437124890926511202180394437581614500260897706623387198420214890068922784641780909888432152935338146019881146396067995962375901142114979683876549369097047881519001673913518012801794895269045756518654833022779652984923690191814729781374788777960424176808165300218046471530790420118578825484618978558003721089083186691499986646315577357337632679167042629824615400011269641291694733998160803768626955421190941001077306608087069737242303014711726112907269064186618821353058569480297792842769252251392286008149840796030114179116966074748790114765095800123951485945145942397965472378114762468715223817075733935600223562882406549627277494992969605911300211342435909514941332212700394101401229597575103724018876959042241805680661716691579847414041341457630049846078284322153041781063784508124889063201861234891596731759771594695074489647267076580112198056357871738882494956445611508260884666237265714637759121312794789018845907774105043371918967947965904060709082294713125510994134433530493743810199759916944896674852547377251480855661074594373984633707098651271621151533715669224744077437529684792801774925702490029970509168932922656717657562714087854984015492374621572927559791418786425461682333819738080440909323326563052691182642761731942798221233787252025870590461480216624903365576688212869724835846892989671054956658425850206590982288623410532546210037085539617087553370992849908670496962848416782463654203451312652664552668434937021001961254828200681209799210580909710451273559344589430888525418293531563447215904542107589019569935826310741016037174771239637309287892527708799322999061492125486708237817445829201460014269672935740697585282324231661059313049892026592313953094555226405152844464434758622063042282219129435328315454084183964824859266699003639807398146638314228425297355713457945720992946360144097517031523440537259700056126840427986414867215903421521185399437216770785281232403662329398506094820888771317268744378429426627482766406502659560557806622171825630032616820844658351222772358670148882083278268143122637649021359852332079554101675226544777851717326334102033216761764873372819646894863942325797968634197228520446314570925577476313692624148558263615909292367719673877896327852880839031763470307503530837128122827957226268365901725442358239022560921095254756168112172614567810487868059777269614269751569655880823055118160963354817223746227913908312201215202615533027471396379085056760765962865144955951079301828767953505987550403956467072250901950224506524270277080641112768488252908037507274153188295889388672768716883388312736365435446990139318759066234734199881858066113613164070926752322405749776616371361027693150086090536448189070955931561725981481693417545725075904757355530386813436656277284327184073127874319219278487318428549841205659889872643508629389608243259877327800491463363295368806771086596207859260273155245086794686867658163335328377100298627705183054683275661218207696562224132043331613850924021044935909211326121590770363864871678763772216482294948218860600464990576381035059944774304006150673986757985038609799189264829458758682780390648538537259842711803044211422446670713408159487612849672517058310395997048649126456335833356318080351667845918495816615043787992226775616942681909908900045418813463023633066939481090818207555412140189617124741887697657937894985442521635239983302451500561140787077551170592440320)
            else
              if y<26 then
                (727189164508901893356002489361960277911063032149425846089678794037091294966405152234625844089728785044398505984680925798798254281756062317001930601816997088661080092961429530840226507190517671686901991678296683470466210151681414059735863253490860798167461272080934016634975165811552316480704923211227314034126223330534164949997960429568, 766843631852855772511328279877723220513817362284306828112619688606561530500313882593392083341899506688308993960999091660879986692069869069221193679950914067119841133028068685889436665276512680429390105142964086655067682015875635456379718458442099975804584519511514624853976245563037897277300922232023541161210250472638791477879104855670221058619535597625311856341844206382279846248764720999312190300289818037097600697347053464855265442751502085319885001337570221555712387150167924547301993250072069292089120178165351375523045862604055597355505120163843388306334838081743824852313885264478929405469370588339038048951143876234378644467742669201398914786675770599264430668216658361403990557656824625514284524767722951935544996696330765299759653593841207076170230001964956427962274206028475108782896777039631615324462431096914267660490272407027069681347128147697406059413106938978550118489232594482221748943091252258004507502068037903292858402898049544606806714782341136524262683912696911121113561416378353162895278906164882839995814707210132736149364894086420856291580110772364212422411736388135278851289492449102654988893957882656041575631797396870390026778045631492919709883941606675528524556043208807304531507689329212974039635219013532804166823250995826009467658597083107912612203161601019381600691724198759758191316339468109742368033403811573358776756156540771612638001059106400091441504939089317830195440257618572398228862677294045129950108907461625343301069050811004916454357193206238114717072467304034211444475706644169529778185900641203878018810857335172608883779699013559714629738148470164647273795876079563609659759253813419794127216229063002271523133293645986280185909934236868958220605654339569888905957472579366506896178880526996084743691751927713398144724450071256748479702373119548251628914812881110550970744129573882192901592220964719759976213223493730044462471787488011714391924353404261824980876753651032159865122988744996586021629160402940151374921232169383600799898665474784455860682270823641629894097882777604970383003235920911095850918069414475820674821793977444738029194447617897435381390268790239170244652821523547929987200887491790381161635198573151728830914008335514260017781770037578603293501185799602652705362192839909006444842812426417159299923848993469099905634663664117186680821150515415050699803416267213111143201264663052914468866191958521630403104143786861315213126740660497574224241712194813845823113681264959167513923089508563134313999650166979809169254434129914996270452759868540551977428895085441913942701583489158008915456574148533838155052465022036689960756054317284892746435389435779253979245324441658008311754976881003211421519857722433154660261627408447297642931175076120486629877296774772928830382334977120473343891684456169041916558941460883580513822164957790852850079528153669478000759628033079957144824955843844971261127674839771054079595239855306971165060911671365796410520889305554211750284077914908360513670306975051620441121523526400514252220528365957191779248569947751824469695888284694532530503912995101643657892018958172281837343657722488191692260573978882230152126719595690145465547519859782395659519106932782508717340193182707611608542019144079184143374324921919444621832942570030526285244983142226160365170463229450998737765108058937312196874169035797154863612511985281389608475462417977947999291882625236077045499579945605588946602975875757363728633232094288735671739991696368672172885181234153150605952854255048629508117019620238434503287592424194741525062635905945121761639939750317857017180452728105013041440981629078069862363222687250232619705427679323857328622494543491378931295980893472585309626815134215973174065772542765236171807591488136069234614069292373404447510360649006606477595603934701092190870839544985846410306824664629856020664309564750068842885139581711704514609321751556965575772620105619296463973329674182832673710850987439671853185352460046065588167292965248875438463657700960033837475269257130693278679287137934512061708231355261908960741259379242631689468811870411149611515300735468552670541890236496765845179993260075601211079737832016221666972374196324304656425869988691683294558965989342866656505138973188634454891838286478540931411959038099940223062391422646418548528890413276843182525703789375928079962300967548592622553461529541499691323407750334956533668882697691244970500030305054002890369403615165289838904583543104894011875657857533245050520516451589264115911131959571934942266339420594117472510327460408537549494458957644810956635742676787453418519584997382039944299507205803302074221505619013481792751729156791672338208171703434174718050511454676645485557896431079711607937795938926181865420037053757676815646160253608919179132092676702742320160794650306256001419178602317248176671166247088811335289103608666095413636175568989780022853298272574006976673558974039125647019897831206870627096938429080903595194830869388471918828454390724580787619742957768251609593487502672838443833884632180709577412442475726323854230399703797761276196107044786573783886419596835615880605492975175610572334279777805727832279314502161640728289146156176799331455678507118575502972166043086724503138247101970394798440130267969280247098149135500292902731619250472171143412114673164090981496390342154602317980761316376465985929448292385600316532627880034403114419207661014659442016808892045745126722040668099765562136644102519362188495154556888771659672037530418848643636230466731551160281082797920496281976220138715195496705873015306525187750182728054222263805312143932185261187815081120190938284656709693181910698874489144704494590334935837091809781561653826418538135785746595039387004499376292720505532757314664620331035397073797473432930631318411784536649955050714189337653130337804499188208195882360828948950679293802834750400060661557206326013376945653584620126805748705829279237271278628560815047587232564679831414334657558335628121216297767568280861421103489873082345468335956063650543580471758231667907087662322116766540527292270045155090516898107500363076869525026368596951994447680930647560699372746496130457176497825835821389737710042934149582919853966953302699972239177248699362688731259218711194316227904387428005996793044402241314632390126045167829670786406610614240729592939409390332503552542629121121497047527748407918354651979766527491226319481826890824923836315938229930432065621581635820211178083005149499234424916187690222235883692415151683268625580528564903499565484478274517307460425752679246738777316073769580831037311265804723526677226240863646846848296793992581212360319024291326022260311570920622254911752865754316241853926971312459449142847933378903975017092076281643455596521533775389662233357634337997232738270554354705412062369810344339877847483643134725014878468191679776060779515616747355041938143102094803856445487155402859604208881729621120257564726071298903457466625218078916659643461737209676570058233575874638164735138257209493161518753556701763050173562398996707060307945878683715387809901587853258069984072931465881400414547352889167452936686010308509069961762994195605829514749292810414281146450806511218706458908886949925483039284905979413640910667670476789473981692486160440203647471372002201005218992449820311485369950749601907756220978347240799099472482651096471774574013283118846384594655231398609728766584653583505710269455424449140312693437444886452157197286859569726573525483438189968347746736346558652860959251936295965388100632460846122779267856152986866229216258476743388293253097438929489522718650224544277849088548158006481518648301071769685238088272062999022508723752830158522827401131262799023044854756596778594848057042538690609095052826206523131024082445470351251038280171435045350834864495457253843647274128448302627014865150162854461206784700653665044317768422639694263628053940516505825352410660225980943856179947872639107891727542547386747329474093263178969184434054513840556072604640694256387084462686117962298823277523376684777044950837081610064253898444584532761828399963556603171427403237679501174005523634072177739056106049069594746926085040337375192176800908168558181452712329280371720697511851018338316543501844548442934631893296858146366310299064888821762467413341691979051358065484061249338310419520812051860025547887389335929518153454282096455114179324401055985644467700064480788327228075240246683754326539077594448065942221192808292601439382594469815268522547641592016926733708558922225831176780075817502035592308530065023779774684575741253837410510667887307005625252745441435044919229354043816768874844174487867876238993951482733459410562183633454140923439440072453409288873136876181132576099667093772740666764374063465649596433627650366997285196747224565499260692555305221048628670450983492014507445319701337654755763723090001920)
              else
                (7374940418976298757812202358087618720010866873034240502809315877283474122103275992227395938152777957759955567936404823368661039842858428475523592962195424597001283115375670709135246937416846409144453829254700673929427825229505519646356026059626010012573179548018350180275530340481072890913928690030539892669615761172280752764951484774653451631722496, 22670444179270369301064024064465212211342467613995541478381765331615357765454792223959121385297804180587776159708768694456859142769980843705001376178047770600889130223305726790593517174898828373227006218209791160002894555298542923923299147602554145081153530839532729279431712346821964851433601429901691444012342580906103622197212805262882431903054288915769073108728949994599395021247782607663106441619888247636574619045796999300968674020194934826195558108162463464299792886581363799328538102687328531813453883514353405687318037466186804057947127614161858099333239390256763815318697023204516039137587567067572881403099397822265826780443810120996832323205012523473427436646902161642291440667770710604187334426756611799718471921809440379079993765051250248829506141105891289252086100359282878820296382308022955900058859306566659721857819740531436078126368182355200785245837277860913134790449722959208923223535918543067108140904601346716117863062865780677033566804667420359835056694424914005691178295117404623916992259307098191477196169246269915695395714816985786303420091569366658638324088947097942287236599582541314606645760589275627241923254708234446284106168941538481210678303712398750903190531640976105718523821804230140244356859003864567129959571912751299312206630186394128431849501734641063592356076758969487320153705461268056046707343031817421818579556132531327269786822086838620962402694859449009620720755009218307744989907057360174863726373396107912543806081023883335859033339686481836385204865638286180830017507722768568916741148186487547327763006427815998619119098070708254492725899293853441338802197533862455987538272973942364066925767575806595931699268083805491583720862992454764832717261207901233556118208247984945664924821378489533012806962913490494868772743716634522173412220883767585920385863282903318080940828073662457080549633677588209528406190573193522809108976273182248632138213862165278545740589064847090134149477509804462347444069596477888542880569537681326852490490327430288329483031445116942939439700191877242838499969446422543276649621143030471599156196295688878875402438702796375757686535485290715107727749332593480967093632227845724423748679688946500991509132164121189701087882095069874699991968009525809071771564071985668384555321290687702513202046390602350434378769107308381932344120686603352784916243370256972483085893673125366235252431502080493722719852629384863744687802308670009756821570790146213214625763784601447040098179371487955319886897277848859025049694652871180714728792679803211928817231364317952776183184853312606334022715472532273039797222463225604842731433283676903811750008107839967591420476442403052872205689234849945235990029296192751038696910396726026546624201721208221909608644618848116011599018214822942998777541804979094056038271210639180287295226379468521048446513527930871238532893238433880872297616130256869954549258610023357829143518399946581052602078763553174810075705841007302173424043566564774416901500048837634901885676242902524266706952824321729222070299776135574993282569259302268090440269917569342081702662831803708134787231528902976153390454247209835594470760883336802735270001008668626789224191068421629669475303878196086151553341524043309155096523583373600884015136575032000534251033965093741519462541265418437697884189564337166633798003332889965781570010785940045093786653643104454499646267566450833263101770643924775434400798935947728436627888407680773609132745752043610272904726355713720438479315484953003745788944481956306408451048227628374382231865128397726135842628128633087018619103424332926106725384935800432173074302438240011524389922365227131340063140113746680003704485299528462029134368543767411750858119981657657586139176628477798834816688722761937647121158966175264138164512833083742075975542946156599946227384812474963757207201032277135252685086743059949265849765691593074175683904287515628645918357176154514179995248503641892374150748083295331151931698357453989001982777839300326616738350912700527499083537902104335444008778578325422455816845190098193020843239085600443371341200124401866559851942133681976439133188844690223083460680790550134416522649998496855954392927961593674560423791306301916140605304135014560575295958630072085055891358559453918220150093309772659930702427194792203653089105982454461348113644738536732838669069086370989495996492908204460789119376531652775945712686270694091454894142125578847983918134561322288253800132238840705794375773869983311278097349351698434731619671444662061981238826573271072736795493569417358787371115558381631342786040215446384727090884627346783202264609947143504150475273084561323534140719422630313902762130502892204633528966218902412825864053389390326688278056754327356886854663114620953728885286186746727257934388015855885440508506698383674516223728785089490041006620614032481075267003121628479424730279934531694992888046654898376207188162546366651391534778840155437311782596040778631795634996436064990373974371456748111453435885474629170826474992938627678069519689630197588637577799435505416727997238405288259170193621581862203311894209241874068700630328520028433138113462116751013991679539150191929681461397426591206532225471860693031652467286001959102209185997355775255031222149732234387375175558921380114019293402411146200417457600698916471818573562776148719089304293478046797035690666334133213240796955085258994214919002782724329497460494786616299564608982148972486131468131642352727106620794077658012737542130266098506013006520614387763008418573987337840640315936600839881073560640943922859793551539792745467104752704034754464869965559338936413257951155399630726960611270096302396240033404826491214615092184043401216711078463309313564235724949377758532981612896627164180357659266420667373403303317054934665447337578994205482606969504631661231482585848120571095008378262949477834012860089424604150164010143602380090788371539688751202324880246632945597601018814978549610975978952912138108739041557342692796574449206351252437073102348617128525912081986547204674816921664261196932620358163686346307860755271508340214292171341244895035137235209879025064162662530238106452712290611132984892380573924039353876196921255863901905116323406238644874800917869790824839998947641722619623026778442616582316673469799029961760712732567815138463701778638995586885761902476542441549523355889894496875740348639434622872285891698809287800609581002428365239953450548484881428880315243026664074939419466622751002943285956735571089529388242035917995016131157498205584482470230237015193011036740988604710428743751375588277084603260227332680660302288272015254756350587233040787032132713225533242824871276254343222131663294924176136137804622570149397253153940784475045972857032194374101522277789896102977651586152783019095889133981017079528017842260353128985143389968208256248867458121738864711391294453270084236338653540579319861374140762599846378148150344712630942259371889015613582287380036907091930857472233313039251441430909482404525757787472294254277106062155586361960720756493528991176268091755866228151554384733440538109368689261244665453451678719211441526988685078323036656579041918403338817002147601555103609936722383439371934075903998721378914031232796629466925509649355691161478552672239080642625178527012566335813559186557599808614894133154716927741568568900056548900061051546842552765234909678642255792502936234012460915687935955715268351678375896290685419793168756999227546005251200335615653981115146596751543695193173159766035937494429562676421676285666915002416646894683021909774477969442927527067347967498587759331857273340950652376976475430089152806575979095048198963489342038157434704484222311391646641659630471388091680340972459840450020977552009191487602697942042957104768308881000619531736556872267449266834437891831369484921000875723044378224539020303847974645971597674821522972305932698826946099661715749502750190546844672357599918551358145567475040602924792777871902846345225035908295901313344977373848177203539615366540341602303675512827138270805545168796956983407546881089177880568436966777612775755003306216696617133337388303510637075266222401766644598606095756990697826608013861347546036037467264339952743688253186249151619036588515903209620918351824811680777956647609967738351955641172494029764859162581805329496441606792810213130497190133309452162843823911405225346559436322069059059428488883897154266776976805587072392387072182760412868438567405622839557544430952048531259275282245488790563578990450269880380694194659276482836427765928170252896564704590709602227626633012547010483244108600928694885989358248466774185754075678638080)
      else
        if y<32 then
          if y<29 then
            if y<28 then
              (69246732934307585095430270727144886589905367226490259426772580071028670803955674763998544855118016602483551881567201634182854416199527701863010779660456784231915664621991760845518092575281643476572707831739710567728165576466373380556900645279921063171056501442618682243702646865084808086713282963774597033250124638565881507114635883577827990344775601058340798464, 2990862211324569543795424887722062995349833153282768898181404880989698793891252030216115740296720890227062973016529652483586658650695613391589800670958844702761933074818911517130008760224837125205204536003691788191441142775762937399884287691202485195323376878830423903672728055187836728599888667584342759618857077702031580027703964934059762079809388832238525103560467919147809475975254632821186307765471553500667080662871486268249557458951942163342551878932503774685622948059528585656855296593770548599701845814155704074288580934397259499224145152620965805703791289929826103989678459761581906293016466488112425226033672000916414619060767168446080770118060801054341868778852043061020191608366105587251929535613700120234126144394954047094181647318577977051917271411512419262602904988626195491980152891933153973600658128563533680885238667717921590072815524535999061298365082589319179880300289769338834746173852712786431493903972567961574274771390427510805807893077523723778567106345983595989909720002512282509637645417832598464709734985132060593777987855145361124610327548817399505498681917730439500856006121006526778391276967349348347398425450240132279648009137008790729386593339611100058795669328013506348328776595965907067448878480273192694040247215507322096215978851772664454560194962263479222001305026310541783748707431696798263711328469072880826228021124278906128421217222145748864551109213295935140058795974776293761345695162345900638163370192926485488555745110403337750545098419059239513380145476344523162650757611335961051831577858424921362415287394690934380269061042649691839943805063663000536411020652549073057471951638034281903140208690235768552536017585334835742945669298089590121841734620828812142280512963371297147880020113628171253788234065642029806169837775290375911418841182560022767166488381684981422463447044488545041358445763389327853735440070309053148915456601668351613230352846677034963293281315609999515281253342732140736626864703537463007853185705392534298774279480257875319464968337063093526794981097394525575137683166290909053689708520396220913014150521362590881740006246907139438728615034401000436338608308179639177553332246007659293221078847984219915007887624336996194185583683897840490235792273373867770699295653623003790524038945050481425114184519995279738441622879627836920960287134941145235421754833538480689467721179820361223364003644790153138150916546902445673764110770948896559846290205618619568607306432143952137630422124834481631424103243719471364715943023286732091547013338465499672153167004761920676709226857701601782982141248950021860335988078216833891128566114153217621236885380070942961004455793251136089355753049879584576823160324998010506002560524909264042162910334055721197361595094824096953429074131467550936056119118994080592442583996413398052459600946020326505255080930473449621837318355116316054324233597518688803927853843578926234993686154174480521075628433334499780387855759318289770390152848252169044504411586588744463486487011163843349029607344815341236463976931178000029637505770997844863371262876006970644440692329638891011305262798406445381833205921719213635086050692305711190687300147580699663029438261314306007326122200490045210893533628155868301504827503614855194299743351366790081017223341814926120378421450202938377326057616965302884550018709515385484486111796186557054656708633524050302534188335295624212398371149293513866001255158041941396572424260148668618171503031952472652644073356915136025369206041737599719392650478268036266986807843552930943088009002105809802200937231017197830096884515737231307706901784256755032114871656554039895808007291355285807106449306399380843614700785197087434772644525736993773537000541349351609863706111921792600405581330288673333696176655378148595415544559168793931598691236433029700050334196819470480913670169842960810922823324370315699250068065226439784651488628472281497306081191985934356477791517457660089198238456559527283534852274902394893402664337339801310770843149260254500705813503944223243938449259491647041617135842765108915250828823951380983912936952057893042587502462030677220300894869449763802055924859627475492834623686561833723267364029741108411809668908807869462059908009122037371131457766199732016010238474337584683523359054811872140027772046659010908803259321116716201130999588914356138036985061172646464987699715451453632176030241156502149880993234909885481613822739933372905550221039916838370089910950251783606441080139935936847995280552339819085485474109296651090814645878598108776991742214591462298959336978655390694526741151082738734615068732602487223580054045005013550079221552337050324939150740443598764685802702876405219408500908314792909981044476112596690316884684741846364193308122324376259293081691257326890271252329590812518229997511291271418259612011569880466983811719668893131052725985222424999346363584900508677855190285510297838410432362188265175375564227662182450439194661978946564175990832966302607571541320115038356402920974548520753237591537421516194883608009051964385452536221992825864531870492617638113204581054198924633941884035636483866650723948055232888132329722551543694476775147905825608326307939938917439855589411734593775803088891155827671051356830262837795712520902366917125708552453008322769349973348155772686983203701492130725692221121856000108388386871797273342034498238086753581597251506136027784155171900818681146140932699323301055667320042018357147153497515709114981519298149028598975364209280382498817072822951678486574371062844146278868192032369116556985250037916933872094133513557566285012110563998401047269504920619424283102278805947933729973285331660804992923695111516695362377399705022374932639282410660569637703450079161038143492511773349790269428244132836150236797293937301401096720820921033592468569251224633708502913492169776693043207649856719626066697063680922659115697107599939376568788931168600909677143283042622135799971088418767730003670075347424463163058826534183481780307473181039734679824633409000052947671246741359424970928277795988559493161722127188559423949394395987098768053463216464481186380701486016784937697093587833628698114357007050666045864938986533532186179647946481083333297685566730501137790779381593349873429604687992825325084808095088619723227376589163348377018945240916576631460031334054104271334039749738030112215587223669068768844686075878062865288535541850900388221901100097963271407284705720676925842195312120481308220728732222345175566381912617481129829711243413491783664632942266307798970201621745382922292906044985993067040981909552417822250895941428043588796140749831998374131249756146114924898113851755120134963186479693254408553629839865728564462480169229510622558154125630612759896194853362099589258341517354807235221281237822773251603780363413144660450137538053468812068884281225809504511240128468279661235471239342381303279960522918763800289464655239299136248631238470496326620986676182923551690571870206247115235559337326039569699345303768199243548977332330718088855260781606185846392903242886410853965752618752740808556003027963784347334246858161498672802982568984853332094380397748937400174207379942475209722395836708962193187523473590004778132026510650420110196332722585706069744264406925561201261126998461780907379388004818444414962934010307933933672939664506873416913960861091386353967946048410688559066863572303112684059057105401842806198654328862243898400843734839814225110596074152033529368961001760821227495713230745208136769916139457705165381726003795190139515360140612970352807287659970870520573079885294185982738701544563658359841658202215403015185916178139374913906419171458879882994703464497226300505595155019319464640988130685064179291797920801766095700694319982076768546349267197308348856650167188142515580938675511199115357805367860870513947134915420046951338307743055257846673213341766121917349891922052545806674037490817611108949752557906870420838672070997916430026876115446762896547403007239235404453223708667093930871009826903521831909234953725019419123026982559095923835823963197768320475034669116199590395011485408811217791990873798503092879081336658999912528175005360194821833978707761079483876495706728689061539398318146343016019871620698695397835860148674009937188355593068387852114939232567363021399150235341128444726301463099037727747803542457636645656214423998544623802624647937519737342018079796684310918388673521799661485842452596613097003825170906403465479239707387096684497755621320569096726076792144793904338062601272777794072113005798955744802227345505109080728620969874127840441359769708334346919259216423180760105458126255879772899085741625559578986497178713644529803812044153572474927519223134932805200512898628632708112321412755439686254592)
            else
              (571218379359976210364913320159177576580678202721316667215192140153008749275990205113403508282465443838793152927336489045679941278787143144204542461445391422364057932385954062018678370833046539055880936190458875754815652950477230388218408593603995668070440871866554673326283365963048781664687010323752229736932411819060666438861032879780672621788489140753212911628848578560000, 30146410740797684459887554369780089040843465769920269783956773136649093454418665936256919275844191282579415197497221857338681527850508612441915540584319469255956489653040649563396079545815226233823114854036574615490659959055401923364647427978834855301963340186912718605099296889407436515092176592554904116896890171602106370624857956511618701283745722976460621990467454397919177086913459142882066541677223822660598588767901918312200577318626100433763205033567939360477196367282648945269556093852368426273956404519563015424569621730705102408462040293884615525346095183371576504115783658319504236175436184635109715762746326841530977114324964050560060902267853106539246712200158989361653055282053462956738179647845504918466938293950824481731202758208795770669377890016869999549794190413019951787833044600056949386848858301366321553492799621218467890596924057905500408958973903476342758681126934021819590299253066550590968231725365522637560007692070036698594589850107561409705787638689201890304314690171147193347692509628875431755459814818504373464680985661974389087571245906459343296909838436085234746676168405422650801613944471636553574170612072260467336064054602902709718768326552688791910250485995763957193184570025649048826050532979642984708861937171283204244558260350747574871435153858726149299402373968195286723508337195296456326931705351036576355113735909251305952918164691252038233369153182542945206347524265440505396631259845049137138776841112460163272891198605750004029827390942093219955437697909681447777292246041747423211598932391038720984274020609819364724604003825401807322116552198343220136662519584471072008312573928312665527173350681272775958523421987883140212808270552904275378513125821898433073551879552122083336367573503917915903500836952222850578460621359872318304506663439191179423331252437962210125422098209515929464881052778335814923123005505019791821001651376567646970629765682597214298304850330926168054784686041537596889867260886954566618344684285674215872569683435569032952829436413896682461910159889038094794647382931782572108438284348088151820529799007382374177992651994438234845883581286288833877006196529177998810002028041942364294086544207973482268479390983823520864272762200333613716397726270974477827009391370868239004480473334083641290656935537922218685618165448553090046854569323076693923724334132010207706462437400477163009080523665715684926615874453037759720510502032466118105725276545301291445861942059084205781727692633242873412714621779815963632492067486863317395981505264784768587762562644234089512364358258437978967521634596223595959483055399048215042810401980216388475175499945178387415046503201882868450011570389381633797629346361045839120083856280939263000859768656217471773093328931147028430900776129553606981535994404520626798021145411046940164111481006764246425842244599454713414854553446938807408173149095795302052769751746150087837962874916699239580019047241134411296602870746739289020766962078098639581336255448060990931850417877213577682239330048471273221894101184565202020823845942208820263662935160951674970224112205080018112967936458513758817163438457478600563645061237910510660125764082965574708996705534341537535872356002781405627416816432477847363974657513476290413643708424488828051403587783015023133918478144077152692408113834516428419269565743044443618160978018644407283319941073440220767140754676756839476587853871684397852167504735147865213513037017618767958187861769217196035882517818635106349903258414296589617398863169113406026815686435828710408577674715603862114455203502310388445521327565459628446256020269661804471196465982300379705442709269670970268194968385150719134028827662958881920082988940363421287192678032848849059548837904290503041008891178900202307486526902366249538243043825246761880953985603980013330889454149782604322583974216878272953037266087544565244803428263793247721916773928675192920918057437560910151140497850211576510242943922954638857770252177248179558480292019890392510476258663679437204670632969127118889365778776785936704978378367179230899721745233314498036474055516991852624250779995748079942700272133210346250894078549086995391527975152891312842526774896441586078797275084791002582260113848445867410644270883648910592098600932519817535879267714610501241832476491766636766563917696852198962200012864374125156252558988336404111952078383593182693940256111543058371763972508509763183798743766894685970141062425571936266286220159688863888752994250706301097225499597190786683342625839799181013408946918495226600164919181603340027311276223667357137879599105970817422425916017681452106028967717187095746314225221373581474303226427743309602500412394852573046340099917824592381625183997109599534416156212104233057174627407234553036847210504528682686244123425232742403359224081946759942652130843072157000508523990986151597648420976463499650776539926823056113210486324769009944651619406186846679713957747181071350820169329202721347017401130367059783078746312052304625109902999645881540385151123521428999712050207991857205818180296797605917426491094044422535454944523150868076447840234403138693379954781326525730296741081918591274573833591195018355796943150017324489607147559110220146290184932393295638960286250411874348842492674024533314927726017724994784860454887620736131512475705284832861255096367412292160871894992959743171897616732076653476723529426464305276506285158061519131791669941565335381304529270276773625691133449657913680435740802465350335052436507114737987226171886854880174272807072695273340069071699951869104785882129128456660134350516936258826917685875650569005180466836592452438035324445969795000763610040757885176414250592406177099192724582435580879225131418297510803597219065980600203493732318551254329125880702392462780640130400162621975805767480352956172647794675408338308311351072776183548066359114460751781009663777664138643938421935951880551139397053564418377509139161706999152464992764582946978839432863383368021445574347689105650327917656926480784922573458822970750906910289312334214850212805427546289744725183227156585907922601080004065380358880386537789212874375566706394736037287651535467854483247100925794703289810697036557994037883443363778028386778500998895688842511671680591140109360209061523437332239989080957502670768175540791671330961899710262848946982798530829317326270213304545194547184004204329991587434101535025891058919428511750937411985661732442273104742608676171599943176238065436386164996141782913828450268506753650430138781060899438823783516092845684900589211728885906426750627797994232875503251469827856133294660343626382120487944587974836257933409777177419129232756358777403807787762827386408432045902590192448365023114049266076145959258165094580837670316356496818146894325652840741714614301240443049071994548591358627578069202224816065041179271648283744274921641194280692572330101682702847324528037149566759760978569507874652716437138895112788635451816560923059021167501286099042503808991049145014540107716772730953425705367234946758939211401702974916983765577843702479234963450260177360295550105302015506274249113307640605525070392297685743467907090158438602420964511968879251150083723604592168561311947026724576740805090894754780769228465788244877041955649328849812677350761495921061110319458566736986801886093097709944414324285674417732477461531355105463098563245835018129105010671375714229593685800839649364629277328711100641350991763853103037587706489463061882305658810371496173297256315535239975537993707198923706130721191105072730613243163316951495700760072107986414822464482347097260469665838052649590352474049227857635591329437110903163823340501509981519011955206942976585232914610338207722394052717561325140252830253765559663120168754963746587101092672673430845651697070126282551022601235983579468205184532581242600816975236724040021279773200438416851673276187443742677425618966154296187334823875799953510865825073660325886922610241588342233979024413457821612347013964371577040743894178120034050292677327546990841501058152872536218089445555053235441278320462445191175215259242952987038189511182751150232021006403424663951137975406962828362622292301624554718102922560482342392095443040314517325545161202974812112569262817878653789533785529178584280327770162879877001224841185419058036259944645706319024031076505571343684946475642660135652797511437431911742844496030919995255174114091585903236064833147224753947449645961312629244511802531834360642475640790961251805414089731888109278241747876007201141114499201844774206528651793856554004751931278970674302937365123054516925570511305070453034806584723348947179931634549788459212332798105586939985920)
          else
            if y<30 then
              (6028692833951575168264045231723706918487526968623600734890823013947256872823140557978421185579515634073929107938845437104122222857758990310456058621757832471518349037939085131847412521123229139081492231244163663283984673231588104004828341021469006566751878528553759549714751115144411738291967732636301358676246774183476720032980527302295008069086232117170859033899666554464425069230424064, 82396310273646872086436949422638965350770344797657834870278740991019354534868282399972100227817371955300800185913560605342579601582681758032137872030231017439644750608583403246042268588119568286879283914025849632961865140337347893532257440133806128383393511192623065589250906023731790036366528268010955576663979900412982839204867826480590020918334075928068274686851316101846221211682624709869612806003615314148474196821283572177896188303707542053876532033604414685849322559454891016643609793290612496890078559304825740566438327755116477887777912284534958315714322391575700421500229577251864403227150707375476341339450433552064077417793821065240908057595820474354227558445522447752891267539693237747589188242305700647845063196919705632897610705566795449701437122290461853644815995947879655359706836650408249795718164286976502413384598857023117733709501241613750302802279084452267040594623918066483366351735236639938988982444429922139147618493557523414830874058843069408622658509954454138992809248497677655538455103356714770446269935915717025255503881726496392985851568568547758649498457202400599287670047145016748867287498924113783860858416140413016195916886885190756491553276137244116617563461248725671735356487957660787374451963613250818741906757382195270596200801163650100408506225938439655091994276481047069201335977376857396123653298881667710387512569162514819250638773446346421768707052013122658109165078527210754166488405162202852301312110509542075008918882865066566791227046466621564207374508657138721637769831541672310178441562451991337634184159726722514841195499401700073107700075480496106297457283762780959014432376619015687168834386331456525257077544322628444072098794932255027998529601309507371961204833741554190282387497906474232045899157627120386301397473761698250811215507866838673124436318742920924213512113751560933973069150007798384161249951947936327141491418173988946005058578430015254252203779408455507256964200554170587727240240959115832294346511290981554313253752140361193335443557461095253805212296836249697231738249780791672456452442505776899987707408702045289860723384735888105575726699685643441799238997489465619372018947636477036633384783184267164711836215037707050956416328595875783763671533090540337549512219320888796119978166346438439687973527246586513444392694569604805680810837868986202030273779980530701603823025665284834185014915953569200521353894448086890207795910783240088968079350190529579362154078794261009910260293139344510940661897470947606283988107676884939745355290742718972064748789361459103120601373781558517563466824956367306807789900088353971931295568552775403852619849872221703521754232074943081844964732958216696884994086130662762405850964901669481393082198310285932961728667748417123508232386361566764402614497540965176214801176268446905195650386231556597477828306216041786298844596003301573559968934263729819338186298423247667229058653236230241657830274577376526409936928188295911051232575686090122487629377838623183050475656664420973936759593763278709624524081055227033224131059264473701207084634630022121790656311703637679882886931069891536477057996006831228921529192536135862489783307447037529460893228997369525239782008128641174917553984189532084871892987453734473501242208342792820410125487612902267390304524581698050552992211796048769041240467363524955303940382122147067178426185998158376083811418139855608343945153364866020175764230054284422651578537163679933074688289374689825428651094014589411457898286377030425633360621088318901264003027179390766227116668984948810447464910421532108484749557504203713248333262013553660014337142668425867479534599872493146939919417806114355757613307296225958867589101939530970786739078405662912048625738229448376276482836107000645416797623220319124441840187183645086445148654115673874979794584143115113833686548377964037504176484865632302346821315285643888432345330558640870841489460518939714598556118490511391637419836295137870461083644176882410984248587762679142764968987389471941286540600817062282986256652824399172052897596671228900478191992814151406375660781098381275367987430634256044330198468508727286288740816552130789848112864412054630071508999775514140298802916144924886145173190924190109128993320606589451211242124749319987456395985045164638140523104890934780515844800003578289711787628848649426010826989339960719096825269723863847100010153451658332167675168491818865264102030872088421678203074521340442542141847614963608162719075862405058593064740022847014670260045957319235056379639247793581252409834149226211558273509354415131777960451740996718663843732439285696102677422827012301030974243139178482217485119320828265151173542880773820022862911034951200523652054832854395718929941685208493340015614525940465444875602718842506017290371515292053993547927087965627303540092562526729385127811666981689705938363630982538298845323093315726110645092855902980925229242680930470594847007992633899763596992365648912130884673441917210927746940361689542475371557652478130087476952806161398753601554812768067811749175157525165380606489360063888829645408477490453063689160254631199808252096319689281129713237329924406487541668780399651351324382207785397416695560053790990754864168021506778356627230463968420162271291564261078244833921583368669804795240987630437415113073731636577733422682899257069957064357658217750493725648989430942419513477428724291475781162145629312229551890287085509950255218056572877444277033326003802862069417253320897360044129466247188506520471339119799219834159234343628620440004148402252542976312178134448305703099396880764222855751609544035945603196810874040322247192006850163678636222955566521241055688912014653364887572525367730312059891044765636237077494419280711438942051753621258138648990045499170693748276921974824079123234813693835922565193375819876954841118556534188782868843003352837557815314351056219386848960116119667742217269473001370600147325519026171107937822609272064242404974885877543668153547866426046609648398224512032056590535996514122932023988873459386822750547950045512101218745764777708789720836648597038455506847217020369289556367976469221951367549968689557817363966912957748679918831520063662922998762881025525703514163635468333709888157780834079903388678219408044190702595131597574895216155867643499293616614826141119782759400573071999269081211244950818932259833690913946111060642342603511477533754664946969618459024897814686602554636668368254612096822085153113221308762642526489456030185080104161585875756786947656744942099641487638835645034039173168239856770652145653805544930946323213505066406158491040154014041596408959724475983340250362840526268806420547205397395262965306413926413252341459717084210652097549438297074011238654558031502259016096673751112662984554914828972220777538313423016013131023852113019032908707416116614747239134499419615943860449556415798870982863601636932669878855575617840601718172111675676318552373352941138481486068902320032428578360566363771536507620435068621010002843503715908825212264760082006486094959387373193230176997130525976705965582506515809301967552973268991676259413778790678585199775846962391619546408257111787382473182483207204903467237250041832276413711233726568100300036765023995964008220075387401062720551759096566600603369083679552469020628721494343739655933922627183407886077042933910022210690751721229989956730770047205645390635127361075281052950540671382428998121087474430040954446216270279457723483684407618644401179638388277787410510595957557976056201735512209377692879598092951161158976043042594234951473756428975683032771270407451124645309389782151736824817428714161507707406567486017660800266680597832978678025981473434775040937464002013205612150575025270222167115274286833493597602826987300970189102098908655726099996176849431005566761318650563314419300158212548178505159898792476662820406454506474774863710381544915344719282195702802354921530758561589131803803573443174293332558229137546691081717154565524063934284900434159825360233688874351103537155598093053566771520373601140341167370089148114243202200685432281594499495233861747192620065669043902500983288912708738665646016780828112053808308551432818460873601195897089705873265537992102136067098841962095825929932223318929899595152461483114499456474646786933610605761101219129047093114128304466419222065049126487991424064271873872635374418643985780091636929951792510323395287311692995634439585840696755086138842156183812436375827160577070811197991201299225332485169714630921831199189813709790354960181492039052730621618666286575213352136121578968059799391230690437011584881554789677276675222654944700759122869134244151928991712392544584078458880)
            else
              if y<31 then
                (58933870863295382887118946382725356322749841263790572455985396028016881622850930627246109210792163074360938558618993743048924454111077723157359498121293114391082232687531067954674351194087726719865722743884062306474904790855359782179068636499789107831663148333088421953784274449714639230022283679576663946268480177068691683987195303964999813715892765899938254388870163697721870950696290714895250620416, 145033835835813088610539530652754548820806522886733625329777637844586084762154437618803448484441358170074733333287704815054953780996799836085741085009402879924141108379491194838551517740399018530225523990792827294075265142105623706429801774705531625382117557556172867252022339632443814397066024029363917175411115864975883044532226440272612435935547865099266996782577444995869358763636258594341978737461674280963574655251532096042952998189947760811380336871574225611793980065965369380702996854270656016575493697452002914662578019796466618940779187795690448355644713173861538793080452201444439147058238248271068931948801021823743825023008350784600534150948884927298057828559946641965940623623898878715449741969038917608262537931111528042705539327743574812708529545038480510078284088483784379126380655238173021980188450584198304545293776440590708882422061133500046495558892934131191643223946216758313518739110408939707445524533799293889438519943298761969004490692044211991149017502995902845644370768885616398186868572112707956421014582546394887780439680188381201483337096395692651547352438080286275867933099861158107743339233861350522732625180077438767105520726243279432170548717026764498806182620098544345318427700861899980713996584846637679420781529867405530639454828605059056092275076159448077587676610197608803758562777487419149311969631082270050173315575870876809999512474374271502898203591148052605955721877217619784579924611021385267856254365844354416264298033715795221323499523937168357086952600520778981178969073768977870779822264974997758620158906399722661560957254188195128365911546809141220712365588079508691287663681516208252572013862497298007331976908046400910841431679118890678285554676716257250708956042312762005607210971442508267942532230012236512758171603848645948355383964041033989101366770647352674566044240708233460596473635645074282899715691277921141147352177359512041883083699326720848036063432708060496318563739806026920216767314878137947906782726784269048653947120636630428448847566803271439610344066157952078385251976480800838936230162867005693565399512406759527235162375538538950773806452044259558753029971675216362184005899633574615861707750674547581392522909831765536138594157228221042468278610318210299165952305399499992850320961913141039838003648407416572301761906658181351222040154635339259363892401538084618557096027986827101014334871767240175026892571771331629929828940956678513119558950464197626289206090812887519796757205367766465029735764814802204427859014030416573408369589979816868714085033971528663350757811189296206519543912941532257148147983293770905618070818155211898069819894897988410371308336355750678595336611848622226476018873177653174223448147720303982798887248163548338925531962157801468029002681889457334858853394295024451613718894430756684415873093569370516799443506508989985666699681883052423500959310532974132133611875371659352083436359674227698538818231611641856985464517586873525724490432417653792357873009243305956370248291759420244419796041438290454521133415577278416159899968417441899054162245714415204420489767537184395378533342995814770265755660453491135505572730660276346903508305263067173419590126521983759534379922472840669080211331406063210658886648107767360341856491512811362041988177893969772710661773842904125825931922499819027931993653919241866685185164909314641676671748092168139697331079471391943244719514599192244879397186932622564415895766243051656887566240683007033984243939368716001208203972390126363422618274112979824163282558986775596823797697026632088590388352562130419780737418250718456728783567819567844845935247629003836347185045352690395880388675361262321419256653131898149989013622632178146164288253326870044042196931810262696728075623379281119635642340254680321703973630054602581625513930751049923413920974767178538735670092835671321121287949634151781266282077439367685333614544450454186030277605773002828019212193866649385347650855359444769435579716097795174688591385814608287506264055827314051164302974095884726105399965242709646073660862125740561530970235602649986290699890482199537736065819192716648437925865410348069800563848529545739377646897256429361150336374405469653727270013595206995439241223910405419617128426030218631384613336591285449492751550358129197167043562137330524304092876952127876908402964319655527569394727280157396467632866958252891479398292176951946841686427751590325666442883928775211071312449040496194603691635737858438443193530896990711210813847613350506172288294773492665565595622162801569474903274335327130765844376674893358779347481101325607950468066182866188063558948758782430581000157058420182351051287116151316547687841721739243759451448414681541915151017170251414902533506109110389623581382816487720102314480301618744582110142608215938714687708589297485739572061679593241067643086944789527827210401969081388357752773092994825883529746580422625562310886844108563728371275603023732596898892395278168903029769488737246439391191298504291282618998375762538938209192111942471584930485945024900109915495036548397636766416720824893518666609206719978388475946489422167276032095060637942080014426022926244891719689411159351672608138839986748394692753920401001321692870557342976361527444929322141817471688847640013972192186680922495720110515471111085856612782093104846964848467217357165277145116676435302462814479928263479108699102176258784939451078351224528044340233296694619623787456886332142937980079050267958188577583768718509808348684513466141297420888034437322641404711850704003144123474161779556380799142075111040573662714005793640692740774846074958427261990818778265378147197899290004901426418818793823938698469064896458818576877242068832645598588370627455175440597899987177854996221606771043433622654501023707199374316713425300374443573761429293461665392080195331790320715052910837552882086443593583540838499330784454707995439402653393252073403795429436985434297163587574045112226327781790060230937849964901978107840397718990188168197611995855808024862969252761583625697055852183801125718321764981579635281929974749201652152359258147243713771095122914202406047091135905118499708689212799473949394578014856558811971149056192636374175227768297425100448035411203618877877401286373913205052057932612226046218215561208709882272478336975256770057179792420820958862787294327071196998543264939263618748159933270572248016059971027847907206640528221231375678415326978062273702359683129123464815200573657246867726588673380414570020361348084147610719921240674677124727953670836584550411743606342913848533623048430277120493429059814439777109047202713328205245210609539220721342808250949940596748466842458973064063868067858424855383546471654103292604562757083499572759794955274650342203566084341710738129327229419573946810882520856148421018238830925157659405571919574433974023111440468987056707847726485814984017225689331517113453307092782217824862326510414509174305425299088158874867433030098655161726497674508086169224462425303787225567342491662175844168537055406927879985361601421983070488591504816661266778322398901531187102218745476749502504351598844738794332280184469447975106730340268129581813533235640249235024838726959514286937232980031218347086690602874317433270233913626159860692306929093185570602827024695399479006705065789510393969428960804512169244745852441821169157514042152403155706700239276249558592634961889697546696681208307209436062053723985498005482183096229349049396324154756651825287220107846674119380569353204021421032237217163450744306936147721610348483770544927452596607268976825418257170385202282340043430511359291405363878068426152575880099333609996703006693157242930635303958721624093275363176177920362936267407643625320132704295296981054235842149770113839924322169966168180710671890511036478065976456626846856020739704133539956762191438234921360493974623062787653515816534158323845625538347382131003705548103423672517696667194209812469315778588081039844852381056057868580283504259453562779047375267755870877586481177201021734649946879316983345386565959456908170201502167186548667228388813843604202477412608663693317557269351163340565720533276047493794961578275358554236960904082318144880258763152392065820286006931579750980967457481020463057671501710452947531753352720666684127182952145283698821355931760062237636027856718774638490559837863381590734661044619069867360545262017314873649330062034936047063035732428669127980309906998242650981386682552089764669859686988551501453908466494622776024376904730921032215515202803505486819195098555231902631373751179422305197995382662730093133898954708302668800803027609750695996191701729280)
              else
                (569925345017556633874831068169339463664321797205212748306856277901573436769838601369799797358548286120893026417886786085636562691257789888921568195047573011660395543029459696800471328182690835813877313924905717114373704929098481935795938416560328969989151012813190153451450030882678399294270733038341916563608802903745345205450532742142215421733077953578881230548972413760461809963460770250639670064053215604637696, 3567197807657779250195626975701937028511986101209572951148312751107895081209132588206505565163422057804834237209269335695153520372954328400549084099061444013794385582500867311666771840032115271597835314483479438580994278371731820522611019392886709318844996459156861334892021632738756744021699781481151525167230706254633186892362159372219427570952290849714615551820523082124819709192680726160493810275670785348088362407724914972885651578987281166723285939492500245008197915493336932860148093438914636778037021665878872741366247523896452908665737957061591767168357002476117412153664048299564763969667395792344797902548841698517959022667084535009836586795767566655248203956713115120687881657539296580987756260952222550226191456570371917098842570263531231791761244884787075102368817106539702750221610994350597239241762480384199594786778079962812756559373597321312395901829884732888760355679391654329340054313854371144598139420589328253929169105796449164921255546404090148149567726428732316341834038958626492489971154034136537977399736932736641945218077858819724609633750542106384812234483780733155314136035787093618674153391841928256401674235230357038792085148660180346616942280273655039749035041294901293687724954391847004739039825749593248366104219190643548300453889231258385803820497461997771471631840897731667483432420879880822916325272052743432959804067132252674292085628883332402818832965719308518580232637657605734152014803314816972187831862511321684976496862732042374546492462224101195000184992465021788095867457807853731470772164776866040296323998914223308617732919797406808942989980850948804283556944325980742296861771823217345082022835032575367966479517883467645962687016370013206992325747029023075217938655364514271069615695133488438692908755913607031867857625142836667097665369595543579229608687646304849601915106028062160140482531001714212005577730096209727424007659560369686702534581471870196002411522918669981435612074507664659989033554888194344164462497876463363737636052958089026094071694839929574601911998759077591677103314892285793032150550078883876398577514215806783732203064829919550646838112126243505491940838442344712209163030049625931119425884113904400636721281393552722750372621147977730236976803666221533119840032151156777688798617604720979292761731170149219231053434902321350166272157650010229139628829138619469007901425540057410408274952759726061282515988175233784815306938328547714355912713317237183252775539050170140543570535285758475865442193093237504902024383985416964827376966108961572939590411975167939292923269668266878304902686093150693262685841136116066475317619705060019705191883067305276673054464533223089233441244140128523786995560978945701725669302437130282447111847810338669840550293806707321170785140826855032819148615515706878450154085332300797035575658169259513275165713980716837054208749691592513338503990606004991091088072171363466193878896722983945584390998931699107970116624824797366513343058788923920908731732208173337332921980124562478616654622078048630436500139549986837003467265968380109398921267510227014471380195489800248113778051950219693697537901459022737186313130954596646160139144999223367568200032310246553701027457314616339572676286184035608534745748438406024060523342648671801160877073985127985773711993572489634158191234947557613423542451511036151557885375791725010355854066853569617028862600802205799965539413404156925471428380320698009772269394077710613184757054351373368508855426106523098220841649397128311432757291163119482703893824741150085402097340630130989533505341022115322690666232515730713812598083102012022793574384054964206668187301003064733923899209570849132657974279585238666882337637966962603623027424740327544087259696752920725498323303333004802963253124601811944926259515909591890925281020553943815364619319168663395458045245089152036871592478607205763359030384566505165062084661010316245502857179038420731009030561211368051178083743593624482193701586833337536308265521702015243812332666023374592328914513498040095518746570342633720726552290130586941292337082285359241891018814779699154700064992532630595873146715623508811242483193199935091820117659502603510606594411293884973307255333410348982485018543074386213493561146150680902924239833941161409207146750768563632932880482376463051131299141151248626028202714472285258284121047438969374952061515181674638405918729934408742556922733477904530622998313882746013699030472547785132571972954735785358760946727351927421429830604922949593661959020091902021813968320506035286994821803983554371359911495833416006677669504722072887370870244380562811698560786743369766776860541519116726930655232166566550962384637078882843673245861866463788838841121563751615298986771011418063635829802938666862728458705612540339121324243894795576160933226177949905937728179805453060140498112729757162306833520241425374318922542350407553437483809021652083868179995186857109519735226151701329643615449540419942511174247270231871769148307230649291445900426290043806149825046006528348394292427431758229282357694956650707725182788394459891162324798301541077850413317159802966628571379483685216457592504722876568350625087214712203458323536827339911393164825994657540344826358381042139725635440772164791332493053756875562471986998655252638097835286190471047358052167480044684476313778560939335151598481298643075498024139273388843401952705284349391094424998361548211074043331590363078810772174135189800708064983360708780442320074053477985683670002405834763138239039359177477433626188594209513128172172246576089162208749164854012935746160129458150534114690186824968351519991199121552536155711633148224023015170930302396868931441586041052120620757681561981720080885909381238104733196147694964563278245076231507676226686051758269882743188554310212191764147139088503976496346497328123150460489233238451612987391408474732149035420307473831781441829763114104869434770109727904346214040900708268889048912434688438774269270947669304804376344451924873866438304533865913984326972543291126686880366522698497567785074960547229008310375387048285670310313366613917321430479734783423997082531610354176891985896816284443496977015437198263997822947650926729682537603959570413158310997342050592155113305867457460872380341199063389150043057474715494633235091884788561761023734426654173869264395990597764347051858694498649270851852464795459783537215976517000462555468923642735968135442118046494692959890686443230325217149536496250915989483062816964828187386203346970283646043772935574164537657724232693782461185886604970287730062384946339609729507920299384695879456065295278206625336354392623566325513856522852514975790999941700862212749689340538779499934925328881513638141831099501562046529407630934705295935290328756983860481207199003738988019478763532225554998097678957404567756974216170419585788050728659715656556279589500684099343679345970719020440605340886968479547083683048546003427576504559638236741736212170731219914084760654612147700552954547299281332232934801379901213883025164558748855926723469483684641312492971387047198978998345605778962694952990990788506677638953079947323882367812325743760485677618585198677789437574143336317881526319482832164026060482061362371497984526943518651373822261142746404444429823649303393199183665018701199051581574138826598428798271001083794276204020951149801873065512203364403273760646358567160879974759473952296159647814742442684224279014939601892180159727805771026722788298977282027214321893789709036153159807905499580083278397864852258799541166777529352196336543001821069702512136797314008937483828699041092417391895098354995352478098917281474469589220912666041142395954816574893654910208435740813597932510776286901251537392620773647779151027022220693863305525600204738803668768271538732813855935354356039000765108307015438883481726463491218614955021353711641822538469992536759907095468164199916810690134772914776780307342702161820317411714117970753247298735359713543831871743546933532035435696891733379982576169533363033116334133682106628135730675489660279017734924565833679818401229692180356842658699114641762533667714367570354625681005958489903805711294964248205923333626885458745088516298821894803089142520169012572772291156983663153091775600478226278721079272536079039312762803768796966440760181123876428397147237804063366562925253628768306753368227858837263723162019011425433444428107137481045333962411388136781674939539223329145512027528489428400140979607568450580163425120976183617636416503947412151328563003392)
        else
          if y<34 then
            if y<33 then
              (5470098477859482973085308518959773624845089680607113906154617190291017437153011245090634956564754324912604877126029270569870332049631767633387649600604459301602227105278251886827557152442643112145271869979701312950047627248841184797527391320239822809557589724431172402132171618416354648972037738590860435973003641259374856615517758211338398259591621739865785036138581668347661618359963349928773342217563701725623086124253708288, 107713103647567656062832163441133689264817530631306906879875998010884617640572901290182477702469395210054041512170699335691050874274050713471755455090025574796818704567916227698264577033793429278051532175242797806843025267692930705461986953527029197647074297449919451563859621505554759835059258942057719538034659910816604674136280250012429966756718630516142923511264346735589720040068355779869487628659447198043413911051601308690097741915724185411858537384490466256200209961442960642687960354065485111163838425713427718764301421922083787127411561370175515759123934585439497892070787051232267935063162336156782419235750230004110116590203538456241013003403020813156268653724265053215082275954410476422952323474455824963751526218026626745427747147359806104420856563023670953912097420755204966396388895416648735025887469919370391069913720504195347187719206453879394441526823407802409313700099142315039257766019228045955494785516340412688473235170657647049698845939760052667297295807592204782778695502274300092690123341425333103418238879687704679365555986791514759495587362407020962895858648504188671951176563811252187967884711803756205701630686966680369920128751956875589012203841152328913356977863620505693375878506949689082345181468638815119743873866098987365619155902240546630894516893274513507694774433153546017159352875290822840681034167483280735199975016755115226048720049278781090785886762618613184438976611189045621265121470589673101361254168516949406002972716312134616392274121083296463671747347189247087650225545715501161829903614011271571770732313628398249414088324596335051684653115124099575208684646348162555458600937758510525973899367144419235970857618441510179606057593293135594931138333279350773933128883003020364029935928204897737426649033431423176879807482220995639187923113025325209188382720356979654364607198759748213445656616171370100699126149313973176070799576524931947664602955605980252619730355435032641837556670694950307511111820037040679650010819817943291596991158924099501577537539688464386174731951872886016911678795774780887711750928311245880826539835363249957301599297509362153191699481788470117852618837105279527305201374091186154620071924150933684477293907898662045461325264193046725547499114337398550176641850703156345809443087143947220474055458142983027694791719551453553373773436462893039881549034233147736027762090543361675931111963825115765350182502853510298174801785034519196474490243856795323014766007552347280235096255900407417628570379900837437652352247510700535693692426974581140116013094781325951460659489252267477404983152845545877123723234743310944021509203796931250432938555395390628827646735246032367206016329021644999289403631719787241923433262919957484211653519849233667875378570357621292065784066115653018819335123259805174100856333702450794342629083210879203557945434570708635118286995235866455890604008089166465434594198652146533463016934064404002257651031955539544536877711328149516871809155880212622847191006199305522113942732808367579323634542593942349310175752509199278933612157477356154430793810016583791943195549213894783509684760155012508113656108355458355711268695747338633185963709457518573271140306651145405219846420160740232234565583599274255184546875600358332359701768713223191581570805750990725212794821448791771923003655150621334964403462106217065376882297939895055835505689330100765619091713607535552811036176261156268139628181338038840871953338227670697053727358510591501513862846019194011970192977748483049506798791697311213117695356917312070141693297074998343041721922191405134511461713907298964822624868548606897693631462326509768318530334703987707928814180915934185315703738169069235430884232447652168632346792435407852607385194986050265219630415744152587642736896297487156859629933116613620285805030468601919670203901371765112133164125395528314160941415051373312490224503890069316561868456524327905188105447927686088876879483958503201803674315560595863465919464026925717354360800091617257869515234869170453531751794904155428857386644411291273959052154678036204528555544015170105015536825302513939615055224731451615350407098036631987383237616699641030610629162895138537780688788763853181492635066417880316403025105552823674518085714000777484472600665094486679035437129021836914293075233595833484539039679763266078552812647142050126915530364619748545853625661038935821291376049299743069343252157622172112361298623819901398366905215305894042991204555436057315328120036580843241197855328161573031723280566345319363889614875088405748809827262741982254389443450627648228589207563073628683107865408715018369842413121639361468559351524394951231842833091651228828130453642907439633767333121960139886473871156564408978530135084089734985899116608812534161433056527230795136913537719870701077000283218794039851808859035746654249628185288743689556888291210481856247926004883855895409665641462819921428216562762213125588994712269031028091200898205389973824772588712899398181335875194316301456133172790333806480717724172204697103623370321197212877821293356424092364350410893508574572656906399252395326699696030840709775355304872721075129841767412535969301718531518265726544854933911418840864986606471446557310310128893644912263933004566974950922027338974448487953027072169501265748099333727773760597511341745335494570500197144424617729719439951103698961924018629031843432926403115369980232513688953039588210209526261080817310611252603322245186852861053116892538006574652309500836886390049335877803012070127153416938725655728457959097760442081922216179068441887309643375159941859269303123039156670163360707488021264387809230458114131096588907567843328864353933918192734281094590200233199518663335188661701627684272052681976860212417131854132092874894965324706423384352477472234139177213693200477391920940596598732390555591249924040346529885946780996771847474077104591122159507954315290410213133150264702903472650987682578221845888004600225030969209726438776240674672085387325461600054117906915328169897025642930742229393010478635775178222497082236876322747926771408071913088750464185824095057921720144945543825090052437789349479160797609555719833371718562529459988982676785898861047974017454770356749666498730957146129933964025916312952727846147570812532870705190961468684544884864732160769814970092574544262308050261324462223979554440301588440193694990965614484993213771176870498304606943078489839178388559007806496018334788394135571004144995234753754828955786823412918466620166149422536574155260609616581316906068041566883623483127563343515177839058858165246405081895804259465740929923223303067254998274368039037117181012711440224709526843111685653101800513792393501414628204407639656354821130985211654641937618566997739566078389037505561559421018168322838263657526584016496812750203312141015794413995323745335320064659794430653062510824192938881559455401501386409404350504667375535159873091788399728448518623553567398676286086281993580117059416291097319888261550197522602589335765480257004102578706275357462038218102175382184592203223463004170230514317619671019083456487444718378921038807712400029162611016196636223992138649909826309610090712447953221170610285884475653004813471503700369222729964405489404370314217923457204947830683737431829949892874098888934483025767008482871790647279385343221160520308566960395930883673040377813004805016111351116315510148012003665604092580203551734698743977395556320288406714540302675494377292914727601031445294300277300621406195707633903839459328642060950750443953533873426790184524706281896266731523704652488796398847766185289130920802021775034530653769034344751537191231483886698694248864733687427730387072816577628517156980910740806568442880953743578528661939403567109304477382867137600520628234086260174807778092378810258744637076579173627419594648328929120474075645465726033826023502512199720811688937176010880688497661892256767501870422841124326924045598205360956026098289700921918780456362529163945995837803689369284902836471823830722411182676969749109667523982412617811784132025468546554828800021573435145601634320124027230407806318291354690221563596235469901856304738268212853340516407235205885193253884477627462697053501693121119572237302175765389292383722124633435354907865577028355299542665182426221300236959491221965338315900903052248391480427147640693354087161611392342945807147837204448804337936064597961096688804058376716966075408508135558075922429416070651226263532523067747413105204664978909079603460283928009673361966370420640549133792992766835898322725970157047344078797051433725740831267920412093186048)
            else
              (48146651400762967902000511930920016302836642165985185050406946291862813912980731127864202185729622074945231284470009558789983696188090178928974031147911635933995726481707717770578907194018286403448900768190533311594050750441084265401610923023823771378935304063415781007893130777316244791112606741053245952550967996063160639886488630683762018033188667525924304411612003084836668135860852531234974972379862169687194035289607253182779212300288, 8961050239469051712200512066522668731047615386908657527304585423555417211664240726665947869304942048098940539622489012899023712948868514129639084085230374810940068928258000084959901681141909958018576742836432133760036951472792351292428846981315200429939275797015705067810857901679720425941334902903611188368948955515194319313643158460329272440355658093474350033968969357733578004495917067808384692747964764988194482328040350428864666411309678268885490335070498214534680496557272112273932697071805211104387690992900209956965097973040843712074056253872964219888096446550170344674603822391435443736017524850268327462010621386093870102836799386825223681262561601959497865927742252910578080995319822651971958244640001515015852627944478660208095410190941671068476944956152305308081619625110824301737218984494521600145356266881393557890548530858595507402182658473595210977714281208133062845854837948356836751216205154392378116460272419574174649793660477783430807585528342040254373365441026893627218845720089327485699952525636167529273512557451600301138277795757587714182907214670276241186737969269446068400665960771373134261315757988263830264570921067806938555172226870204315148265071360181987907269568706918937309408023010689679906594306388243042516677534326132650216761689842946414542876208297103535289428990803053591471911232838997343970841046194338529176711237640760607540049813722581041530926602534119042156637233918265021049703238329856006694967032077641619693916054137698986971167611909293324042080089387154962956015475279910867292901868088220350820138712570067620305894823156762058903747635901398205604270854200101745249297460697202828752701172662106301512308236986927468329016759545263079441109329174272075316798282406050570895373362064696633204260908487794506781821995976148281177103447784929057081017914223962021762188674612495575028667519836477928687150000589738515455297085829178000445200062354659424860190144917090698501615945013624405984014166790329300300771292594304237370592407144786940264308678800341539489210808576097664451023039200415776705227853891644831683842524775464672046611053941236808206343135788439979339457465761193114944884540431638806901344949867536546712129873444806864219194619693479347564924343179331840662501108385394532168528770841643548338725481561612063455814536448777303387687792505230846500734450747088467632803372146889776835585613612925102745018983569165872102342764005751662859544816466736860618235955864492417865845398120174916929997332092740998786021592309417269809080303612469065256562773104342046334634327528725466731549325585799375262835655333013057417289662684157012138305796839409765052122061516023807466372886907762592494094175467402178161954020328777459588777699557830987026067099831948476199526137953542520653765864948646197535658055483784983057555563826405023154970480746310396585529707638030413416752267357552081962174169411804647406667141575529453606656404861497514581460626956938653317591944280515236357915549472897952466444280517571860879642995144226594128264842630826258319053364906602473111119529337830095865667997996991316356585341383269789094964638008087920614496182604299881725557064841648290102881588760066716578617140927786082812426495419467003705199943890799039915777281121790486317454884848680968529205760089666180055287447557015148374877284396686108200395510592464499487540913267693358428803582638762523629588493132125552400595577338440388361094577706218210668564246018450404494662015645503472288005982027756513159023780703571713185111054287219296913166120527393977293255876299814667261371304918789417236356807618774953647185739529222455792758783041666311967159287197847825379440006952658159117897091922374826443074476128057893920708038647925483751405077457145055566552511166737252617862211185722334268958076212334675116776093489450859117379792740591409124227959052734856909586759782733930432447323050669179893566117395173893147500732697628906032399877286364883046479377677960062624313575084051263926399192335529264935990055778459427702113797304970068583180305780489862264599172507718985390052908387098579788389772322819615334730591804520160770061268511074451184392762523069876401589920740174492900417631749981589516571381510665530369961593974490357900952775806536550221928101110112925720376866980214596001980300354309239622725127378467556765936399268900753565264197148869557158482130320655325320711879547916939752659908929258713970902549255504027206995515833490536108490860448774275030407483207068830460435395152799718463129681152180178856811596272017959524305722278368795050388728946185461438198317153491390824102401875902387773493161309178612146646536164761907428529829695633355346030128516205467088265614385133276150702227263341493026616707745154204958149035170627092416677458510514289893958901700348631246873949589838030959154089921930036143638701891655204804564340129097772394913888968981131309069544794124916155741672853408954359032085581100429873890389603310451911073675551493410424131636511982825463210422485159199860659587871156399594062971997259472590073540085881030977461080208483419121998800036079269695804731990878559300216293107930218827792844493281072416428869618577791735675384021915439492913652461325846836023316642665739958389759220424610619497294597880885161036834121080021777077924307847743481942114598332888880735585338198173452572079383050493263320432204063736108009482971403360081604297277042490860416249334559038673490843508056454024693698136236832403172514713766758547943572406180195027722526478732898006778309133583866273647040959673032333331661829961315302515596274855705473697718930978547099130048209650251233341708451875206320839575828143628495691971992672839113443911182501384439644562947202203088552407503025671109599403047582070502457797952927778649087280973737489872773119053291905193428052215753614715671013201170934142706025827663842345771821806053017746626839806887029574310539029849338969410067292617324834277822409016896311561830750759623032708330012893901408622913730378821543346541733323613112172686511410265155299930229647963350364725982358255844740759556770574463894322268381941417077376986000036831808877118183525652902689263744590418052430005386351381235638766398772640228088311618453096993709359809126110164250785155011927462977765545292010035205926260485363654006221696412445451263185891191437636531392508013006830333956608826634951175583974958351888791340508596982563182557057979785723338517084319109681559908348094034382339813793532314096046053273385733621499579315570012675147623108579754598524331778618221014439061235792756802044789249121742881754863488363530783797669190583592667099641960535621148581600123567413061872885979100041356458511136372652976234944603560158909702262919346768789520699198743086014092890368014938519880403725798900928260854107211588510421176862623326413784893050615384605928342623564013153497950001858250811760700691754042448752368173602859333227276824977804285054933872603026257684635215009293402331097621967118594367625847742691667912978520648037794680861927277455757460025681066238652042120862196199282784022120431850891110512117095541235249442858796461485924152336135269967682120127860877996632303469389399536343057884342114810878744160005048414724023771616881816296960578810574305947251871542276291160493939716396096756421847870435473031011741783067244575543924438080487954663471256550270420327649539007077342959132324409980318216177610709449156860451058571043148033223267788077048761845441248720581901042609532011095060237981337450567160669541429864185588003293125481375618370275583898309206622303486960941930671362011152580357639325497052871041743036338962185656451016401922090183477867327282858487439861405742615372576728852294684158786737275437283502633132862774896711939656325143191680042876160519176954014196643331997818106304154928005211639605991444755977205503021412889014602802878375607836066297317129049404042300510069639310897286188801640642950578631428273332123660667495902888200426052328631263874974142050473984120640622168210367940077193169741322974170613793266275513474851544649902224791886079638850236023677283873493084586142790205036079518706159537714196437738842723645532560771287181497194756952475215598884289471973384113464804861213340017845153263845424575952334550294534172931813067695587328)
          else
            if y<35 then
              (511463133965447164849571387058519890214109171194032606247090235449613350240108238852531677086547342712733768325643974727989169952518340058668538604023271989638892104358084122977122333903884263106662335926684718631487699816367834669272216202333123852846861580865940582101492789120192962216219818270219773376446951523473990871534124240406302719040792753699742354267214588306043441638781178798007117667563945428246526009586983915911566199985362108804890624, 17964277067557868598083881315430271782428176611251007697643809266195760029504601486830721776964465058547381063394775722153357925988731662910684346205622399274758610251769032044506341397686350851871321674605780293941566829184614368782192347796823266154793430694440986154508264915703201435693002671189942522696219016755846502196667463766963677015199590559357566992590716411062579537083839993939357456378401000639018284599948162129682240195419806381487608385797068756197855734328787585581911535094843390810843790256119513466834594722895064924952783038777234448908131699365620728310493915598949794809016262699693678034272446628332188221588444952205733400571002070128260044127257840893064892011156678573820960579249780058080566576709951261786401040216807755084195933132982180742174156253571138175501236382476402919816120846825842261339623107379149236092466314311107378411584460018589787981436829586911849989926110475261708555400336259276630177122427859191010229049772223780212948990940412446855344546164479211769900123053419835012632730163317487643329251030403349603114221142421728437363068254632005075275040310616905870482477828624622204837560139536702157494434467016871435549856600203534240991056530795277330812995468729740822359471633557165661282672482793161779571498598375391902043416827919673426661691185306669528616305725001849841648641807378915231914115033541069664559411291725023311052588871908227039873697207869385179073349157025183372851724532693667523190075553558074578010656973198685624816635252553311447654755689227008377775107629820174776939053820667661418993748074700830472439313937440274352058029777399057743785907968019026150199063219615218057752119698056343169765728446912755095015816340734339435951058144911717536509477480693540425384357746871565958848721738299006383566203700995197865666746266728567294964307756324824344235766883747313449210470037681184767394868917380293833401526348249117872768445101285301380341957315149394544017217785588830036856732913580950876001124996559389678416466966645224398356368306426583655244274964035279188852835825472448135726862132648322639952553901744158733647488042098366187738272584489483860807654871726095257024137699421528134411508875473744109267203276834382224457759088338992513957784848812006115860764823677321783147412415466766892081585359106795382426013567528520008785795758798081147302516322559853699228836792074397302566964386490730632129260020906129873940075498653488666399395297085297510169480105720273918661342832225621737143575913814400499374717660595764788466848953927237001615886098809203650100373582788751029828841775020379894080284173997138446456158449922222994807776428547205043119674944409055860126652600168790559515538309904154020383798262283197819191075215251382961783703143307420765375425549922456428323324400957560107118889040725145561537182622813553954469193735287851846233090055114995454116946128586400294842024816419391713830869208268970472719367275680222437237640636788386584084562009170166223259562867897298534676229314284956434850964141743228763185959828985990371650074003408233666834555180527399556338854808285181469426875653150760822128122583772433355555469592304955540418084595446344853321757308132510616504111364975053241024059847571216586074448730393712271603773968753997321929087778565133605837627173137390485242257771629722280429519461825460421595656921077412251781513108541290644375431898043075791359261056826818146318449246937745641554045349111843481311366296131152624313413617232826191244049816763296206104946001500962020319009392190408020309162754772551225108171289704267964452932501227241219434079395309657406222612403219849978833994508954272866963086791815087904291263474555565000235133224422283109527313021263641209184886434252536025714295851905549620495480363457995530612948559695928433163174989945555622050116969383633774638582668375032325979033132000211792262909728253217567415739648919356259264500670973872799306657412272047278976291325876531967257971247658282796582357386589787832690187290360431820554648858337577368005222138360934431894347955151226765093889140506752513245268994314230389440095627066698587259364924511600139258964861888270159329910012304408446955459744858240735267668450691008606533228030797778729358726782390260298140212957244638277805973481839154617442642463091590562585292205210270993115228555260690142573679637558463015965913651242943174990057070266268419590542792685117031828575477983565287694624367093453774747581724412586113099239891897688803718016565411855380675846745934716605506672294151870548676023178126264401173416092772704350476295489099107132104924231381219650759852011653365715627737024117151163640540370677493764548859540357137864375089983687790868206363699255465259070207271398549960717823139266242821173715603958409798215544065089921700748706359003239979390789583294214037825400637295174346810974193903243570827657065402776897436230152697591105411949997839000790206492225345491716891539840068587889916636845600911274128724634148630065723844164239809699747709645893811459300353339140646252366798781219418212233615377219637946340319904979513713088205452752913034661044603777546855369227671289647583892559405978399601804618651459855328060876519603002807124813424931871764202582209473580546739421739451808606439805103527342662065156242074472811695860964097160208507267828755768271635988678576753752932431358597211378099888496471621449092624635385256271159895159777585396797350321327047212417128820922855360648183614130311745762123206412581374475804837984111408635776964246456698228796688238128398291968127180212796876605802004396133888755304189369402933495083024668902918001851502105689196783139247285880579435547992729722570136535808554106113565554831373346636622858992469934909686323087492461049893147074812880599950444500161008778505741470414194237401288382463683093449218073653181617395240858739223149905359146671509991195655284886848996128325571473922181727438172476368058310454659630237956579386036730473477963151167233185000214293668610689620024533802488770901326263665627233855276684298001345456631166144721014454204426531803689577837143395681578724044336251651169651931016713606548082560398212735498614639494989115051078109262363408811662060430393183676541836657630829119367899665962124092870764081934056511432565337621818711480821650300065600039546403175550313141219684451585599253271284405943411232686345938901975815277759745908413364856450465875148797749900468669374713739518249626876104979210580945657758048956331792181362665925492697744394953389708529403931055686321379979588005043290321273176108072075143373884105168159797513898319059516244805029674765806392965364981224962854613192886743810897285918458184356539351610665640809995876971901856452830209439775802588631246790722362362069081134434859977332620385327951910801984707856360466250740101454243864754680347321544221990304132884802058514067015244974769893411416097640098158020550332516901823174183855821704452767536042660175350278344229735773829326160967709976850335344309907245612531250364649965665122457784270723639065785164649551656618269369728744514542596455922905130253570108372253694102207093613746825601343982202194479741573735158336137708463713966594640702779394980799171646263840687667824121748036617575532098542495570100717339592264640780209270623750396172090747254629859320653920391724271268342301785279312507758807602839498154314364149149343906551782607375384810057291397471681606387727162130068359238903662134923500343359292942791528496173248996001491899627497191822761221092169919859407227122922420672423739312855164940286638951025856093732098732321095572427685999882330090496333830616946599200876170011007108227413540860701783824280931918777194618493266662752719864824545422145597103806988740965569771721820533057552370159262847778502214902056230874788806557248671981759986872797448086775602104852225782917213363242174378300201350054039481416003676953103313829248479175141586394790787014995135999314035637849809385335433392874719013567723317936244980870166465107212239727080235411474967679147511702527805373877516335899301450108994720969016684641510850833487884059093158053195938649446525781496076454049131929334751405641961033942388088039551281379024523546918446166312130693170938978547321221967172091011634697235431429343375132760710810332816932416014778368)
            else
              if y<36 then
                (4812218360165505222957851515840616578394276026759017336038660608119861843287567507011378032151992337410679366823408322408594124961726614590613966879284826661541476725512774410553075798380470191244580591351714833923344818757169070914243671458838155375248496232228783541344438482024797978770240899628818192150618943934553919264551602265819303060855650843494709830587518035534863595194858370420793273828174288173047338530362678757785654984552403810624895627104198066176, 596358148052277557542686436297890077763478186799745003576879482253583191184043427319128302810474853838805758512867224003369265142200465090749558218508012414030515166506396575575678568415454383442760205260623970156584899754444611286865255961730416456073611820827878079165529166506701705032632104005311549267598571493735858991412317140991793566725763678113068658887728976454297475239766355066545685149288934731564674284606697198841997472803278028941180336625385747464197674495616176671105627953412429748884210005453433194133295401994491447183066990587004823745402393615526755997867376863543281716916886446888349179103025453764103927484032393689814662558171511918191886769575261705034070340333984870129162741744641657333315165336350616400555996018591020873007255899835523213099509847222433489871380848331682222487384801832336099928758818767249772402031996668148384904025908595338942922735522082282360359361751631070948316032091450435542015026421647938801483158687247955123263535172257231953883264446654163476858544781521501549947279615020861222244514799551158990031865654610672713414440145162594397568828268122171209858113953395989692239364793812549000216057759607553723978619202002611186063261466175588847926103858488671072504348985541819381311730062812317453474519424044074646236236404782032269789871594589177132166630829598095077610594155175239153778577762302244641378981310564709688931495014310402112952770253528858969010883804207146576236992228010913968199598976500298663329810840654284678688755991195288369428977533010558250706197144850211736243140692425829750302364423760151894101972226153375744896433720765488415604466087041531471158171804171773495552801671890812810441402304649241545495913214150740415746948323775609604436384345505542373112292123799444629298432202275997570763330097991075740703927320121707388213259301658414831430475319983712253793896025121743128220160862165150691577171384092109677977285000760838822677129715391811512769818062513752396267760013677537131106180402902277226826699086606207758898338942894886729257534585094745225259425018454125518950450365021359294086941609072664473083174074861732999952988419238395485490686629300884935862271364446622128546223212928067602114274966759819666062745120698447370786463461531239436190102597252557413499954983747388489042040212728404500329058774048538289633282980509731430715932961998777447035382774478878877193187823556690916925696116027753767745927200564373217996078962976820637556458591326259096645340331713042935159268358932490334013523484715290773411939681498493561968545702578271292075759271313063595061652969607525645266770754326329937019569393853247802788241443178414312843043267036096389704651270945135079532258416654112552058532388404469192954342781285371439921169947426883694956343086948112749778299339877805295670020386769791716979362972374156077482075244401663300145989706982384930432129275228868617012831773115798837978320495905834224214638528702449711471541203441671454884063088111691277323402709327656749260099010931856155432590927714643621258132038036998905605038195317926517129846715065165107771506338243255567794331142544093487045890871752958790156829509183052984822224793590904749252427127274315544635099986848353723596089987632280737134681876882548972908681237850411589551579675607787727871199692171364483933874943226772000748379707323529078523735276460485925335092388297798790480739955750374194570881877286603714971368609581946899053767850742313582363720960318453097630682861155949646485874655767112359620118167630379480573132539125813370609013572452038400600614056519650330842704122648629153005415019400671522307618364021096589047617917205683822834429883105954695728958581492535953052426150955654474611608688342647757505817807538548919363313859900890414051772300611817818288057943603098932988508339122422438750910195228216824346586175287374735717760177275430600442479189420274143856082701047016272545271068301263474148116138450040941878196610980882290545514330657471946445040132292934325470153472711821797311093193926055990577281136251471812725614480712669086015894305684591561868040134463054282876807227320865101906140780589624502379465744791628252414966455115752032101889277650889485625708503212234777460686616563612139642199825977235752649952950148957919650446980065239853802717099348214884783736572172942571562051740771246721089972662280296736523590940665103247086430790358486720580631624313617284634953873550969014632940045431256418182821573498330096254719807230602667309953497445934221886896362516820863829188551037931872472152769007186144950933630641197539922370162303038523407255803152808533555272550376543814006967318373266783516092472416447222641422441734952870355869760106010583427528426763185821657513655326239971647608394007131198528074136443784375468214907536802275832763884740316211080479943393481337781050456032392655795900099687459033616408792524056526518175403768818512404922324653268137622409381289211678523110641667690902274217224131852088923088733575968076266031225679044922980171342402605910699139430996960808349686357831561497928555929890387294847677947472122222482811140215768635897915349379148903557462028758514354705751816155249967461880118110098470113628081958937813474625147211901243242195421531968549408187147916952968954733405661068278047968085539112845336442423890340010485753587944620154180993385988234577439572185288364631789669543029804095804431680116324841515436016764672548541416917141480716704943734768049051214354905243780849640313791452812751440076153609828641004167537833274588638838345970493633479779539637194565822626473910437688215990892558335859574543603628228957477659966419963829443976739516853776591307848149116621192984291592556935362802660473011012432303596186901875390150248588491526518846866258374300910594622751917923028424031280178390754973318222136763913813547949758306434817976165518996854769783345708372346180694202260919414475035808618905743473122296638837452795853371940560907776931278741583267756920969926171460876503328257215783648059906967987158358099934853784372032860352517100968967250361231111444024823540005296264196563919169251160653055246457717725334278137782813012706009187782753540864540661616336882411019869606669510662283599117457472183045398610035887697850600602156602966384469811621787500704063099128791242992258237005404458885049232931359179791573330101684787211755919837804619138699794072085516548743001296920308712594940815771685960670046347482250161560422522614288967568975199387636013672271770717117130524214499035425338482428381063424551279585181656271730416229526405369343042117858060440834551640897727653743494482334867690300319783400495041571824961385834961558604892703823589294624651354426871957793327206568444322413417483149852240665165875274702569873890971592945349964001375100656358828187338501483613532273109182832982710637529707214560883685282912110460426907620025019339126946813413405831021713575452882744549320604199684369682415575623850873294304874809804211243727103487011761109848694602724457199301975877794185543695234484363026056617267140642613539617012541558309176711911984574129834792932753090136676559131983207685617997583151923324660908379361193010232772142490965034543743758294627027812212599301197822787166328415743362462305349068731371935647705800435845765191909083401339287544848021528715089230541899737100533339463924161751766213650428067074517157898526805564937129285060861906324420640821155142287109951223784703828299289631144600983123914432219267495505842708647257360605440570338822288122255274465840818413652123002349656064768216249088173207156953093393269981256240440964137965158057973043431716141835319398420584181036083786606706934336238713392872237857100495434850231745587443053156459495494405546023177635302888991528883405980830013999927370702400666700816462723161616637485094023248314068405665108243481222274066840707606933937303520345945897377998209431724509053450318889599001720669177402968891340927757520112040424232646998044036893163522288594083753818322756567078478675531658877047305861816676028710816443096573216829253652292443105156874699410654866489726875072782378557247340742961840178755829290635701110027712833539647995904)
              else
                (49154893274345469828670133143950107122577585975415048157374229540279879700280028398282050538307124228679213110232622249236648035295270147147105542373088660410159364423810936276161909858396569018215273794033969918270080298779897833628373145978358680578834017313447368939195940931962209779968877126808316831960660616658799079548373592846004946646594079062110912799514290309068574171901877622471086657506985714053385254458649274329970724875617623260974736171647492413310783903105024, 353856146250674964129813286636375915313775233345578361866692378134882279706191740926174098976309644912027384981858733326199196741159180404306966867016137404075935582739150112661613468482429179347170332941753696608555595640993384540317359109045595284500770265411401374598886286439595789227572698413781932484796276440359808977159171471042111218227847494404001457117456017642322667979017591269963297530124773068705460633303750616443598012943019804941034462525095342922832471037443554831082396765467873723612229702701151946265631514601189617169059365224176010982121259578537382538567401028580695187171064718982894388224576874142892428377586910474050208611867705126270444417895930223131843629689782607084844211940277882609609058491822588911407061962132077452159845030945462347995404732655774628542806878744004727039872687602236362244710923950079438277590872514093472899393350872823572612713313808894601130791632463505147465580511381550550986928732857273833917209993733028832176664028952598059572927984864913466162784059166294827760836451430990805740522369837181950012684551595080445828565359193645117643767597635427642425015384483724147803794810918334504086524708765648342986876912445354653748463995275015884871512195506126734791212812576456105033842914273909636576613826571330015638971795594714784563968000185811208085581888424864372557000829218066577195867825427596997997733112636814557319113253785003965620811085742264018152947969740127621810026914563819824572968812594785436560503492550783778487798419211564692904963560630568033603638943172118372670564799387661370399637366838941481857065175375724894015404640442965564689836039680918497682815231963048365422160152825815321837242714560663693548558685608953667840434904038127723714728935720633463369053640433715552734764076309333968206448932599629764345481975985278755088730281605303327690009725853144352146439245426305870734743082606108391634530850378842346649913286256718045940404216459253275549054167504406058941049777850361798769916593089203676023319517388905219009905292654995017242691363079221652338613283361483514223963071338031543459151821137974192433044028983300578449876079288318096307890273540946224591138184721912366687164204688573289116867084626467597390916548134895661595919570708104904929509311741088212572410381434017772667665409739157971041163371506827227411476268806445168700181392073987097749933191285065873806909222212064580411374938279541035613062495939183222803849942914859229592202911241335627181875112766968477414415573482708872014564845465854267765491602180249608185304716709847017394217524239404363247082021732050782003188080919379826035977529640255431575356161364253963074039311571977758875598316302009197763143868157817011464312523398997325223947880831349187074649727633512138764783872616493210817724671419947623235377270878319064916866128016303551366314740133416637779078656680647912930792005395867437774490346292969527948789048947626523310749585146552986292611726218945172212082536785045523592122924156231352709780436835471646339462609576826438721011740998953479266729996580340710450437084017805435224628951249358392685569688019331731078603302515356346675763296820878503443582523320392362249895103155714316506732427723764552181626037110057778359306496761656212359490649057441526978957404244497413602587309651999378273543819138118355901544353110359483899281656154577683922524433027217106985788836103882544471438761836218306995182917790628421271104417929104770294917766210934691970778816555225121538591584045257354246293854958359346772805511945063347652970704958776604998547399520738647837394905458647137355319032527779355533683317938707853182079867276293097278595937767644587632871285236290837142013276836750048430679140543626140422281458929005120028154846406343068005906240657580434945073106979261017911058680151128778011331429820986179094182499186921924918186659911595876791291302911608561534643640968103163848703330271952114990630356193027867340932318487091944333987244841413876081818761799905635755601235573917461866001349875711161515663061229677961182555158980031162892590588263761554025435092525786830928223509701127671407790575185470394704824801347595404510432094481459457514302485402390608213992962784682130874962157006778979115682703245452432817766893904964198142387302323775071015392658703138611071302646440394549942800145489414684756580605807176422974109433596981120880002817786263897881573729403889196114171798679131169051895368127580515577339489419853809619911431097117006591387519739914896796883045105299798728017729681949351643694818440835109646205487147157196038325249486630606495598937032013844576260805887552582218085955495653242214043308669824973336926935582704985817502036165180046941465129962374051216430882301032683745505182424742848217908310702387661426872018297466492140764485240706912961625226709923607577929482615118300466657315071461158247471597184856748900842163963902989099208655788156759885986285932240171240075933781342489106873353434441928016197877688205291425983354060250739377986166557722023111471121658644730238845653509806546780290445645103425748554196031279102775822815701134914235993662542057592923134528636930478016511649960805687340837529546742701429745670283616531810991910066816541578322980299303888054005308281867210459638804774712859140620881581141159606820481604635721816249401823726556738607604285437339148514543053653522891466103766705003304034855990772658665333502129922051350456521074835469373571823708757663446351114950899505478730841597193060902158614394096822218915742161118844493018272711913187718892661444702403719417022870235239081768632185028626203472208283154912372824994827476272712931806432428487181139286389606987314020133697402078203682569956737462007732247987842211510731387046108865682669458629291139355661324030176456630617023005907387160800387181452375364098177404375830448115204567973508206540660085366174255507359461780828151844648573462642730047342343915836423322245631779989361329904496883410558192997136516697266739128511265550118084026870811792136488746169502763988821110886713901936336402464675287105973376365362032471696665586041003975809770817318406616685177366401475480743658036350782207738879188514181290035554526528932828068078470528649639606419782070798379979486673164446057025313630856723714962446376207397990643097999903330234346286728762266493748477168538167109723163626177008879469222291753707409102778624318989733065386291952971542346831409886014792983119113304273779462147672006629635481266579908849449737618775726941725332982031214161465965318236198725689225886641866125858617987320001062606559181837689036338203263593911940477095915153706096999535251352038487400712911148185381723079974669419659598468558690340322354163834318216204883149232922154860436576099739563002569668411683070803967267395305787597109829792664586724926598406939040790577781703605657923679776688533026939193084110799152242216250633004686055981649226688215022332099901051707846778514394260584242597421147498971397109725511121348594236672553517577253985794198256784122411939128923748611846912161618184374353966270539035821796248530609176153013067852379189056686339615980495389629810427786323830952178822231261028258640436442157626903310713564902787441190112320716264881311336226341675281454460558173661244043024721502124245974898412375592848935029087662072021627511431479586317232117305564747352570031522013549066553539058518061186851648196466306205096960445353549446248528178514517781943198336678361104163880159490908090257956843288931895415029061649538519772690592882819505484195288437165820726428762773226899193207695709958338928762760965664993314714623013943503291905760117358088010634030816926771162100766418668962295470459634658736210637585049086268021246165237569747776131218940588248025893681745964195029228177979685772801836229293951006481310305217438908363568982142336079597311416757089808010260857276122750389690492787202215304914610445778514399706991619744652939348018206670647146807822273697639519916284484126892176201270510227716658638360283613103871872900993311817731449738813425636556910092761872986917543165558289367727225310825897383762284790298125247883012734976)
  else
    if y<56 then
      if y<46 then
        if y<41 then
          if y<39 then
            if y<38 then
              (480770777347985386162267725998864011749931927806028506609423768992694250444726328130811561068458013157505589743841247127655292515606252878778632820849959158755962554145840719231404565709362890463041114852849287573315023105312413421679997548268789439159469924150881962389400415906609530275395783808308665397310511619059376385581979674821741472303153062684722768524885738601199186516433766207700500880140958805740392207064745782275593500927881854049544021419404911161962353624575450203836776448, 1041210969880031151373870066506296260619203736588558722439303455423891372567036453840307708758459117487061986539205663415531341063821124619177205730880098883288006005169357227177899011364218774721771607719634718469216756020076716039534632694560153572745983074471114793209938542073525716842483625628708761814389947307902104150234671760476545703311654144292020005270242025882016081630232430113720971902431606716994130068369992761467791537874036366749266088358429650571209109394675039753054809270525535121867115231669522051961140042783481778871195946922879495297371087207342720917226102527597321635897538944347208678550333063989124614084277262811076270631787585995618946626081097652753609526046840141615726660530975589671473800215789460923265182760109625672578483829803726220953389622488844324286264529120073129235297681347934124796385733240296547636916825097129148042526905864753625106719579981321132745417424848116989172400632269138402440134900298187551599052024716468098713959548286544621159883787749688834728120161881319795326283839722470845068114136016903115035735025380239059298027830729165896666301228029187252699525378601058639015496313855657173848280973335186335177058090862849301650674035230185143711350220805876703991060931664831017927244210862991893348969287535575681304737991700281954814158899078461043922795275552169829210312474829208728956290842192494077838922443859450458730001763980940202816815305822266568701755012193141014246852946475047406499197514560562338352148297855596951477356721813094963811480543521334736054836910139987633841719100736726816037678078219546803225947084108182803813262882331843617198074441958832718225010416760884096472474747029822428242410536489039882156030965449124093988786589470595571103082781710958372751353870330500941875978844877174286819036186865017020093658006018313148095425830932686103419963843581129680640719559079076554406380362142735048787619676693671401359730315365396028290088490286641842757915475121056123216089502083773549916442070457885098817814112215162006427391212914850788745186003044042389080863734269242061311048638592019505930849381424021273031094795461473606975183244116740807706033973911870746765393895028072549982886444291187999630601598544226663118295049284908669789375341108386856890148086727391096981901985074350508074777196477651253919380242712607062875620699171263569060604238509277137323690163120715995687754576426260286926791018538603122374027770942939129090907125586944144475121259765445494827537215736549287716285079809538222266700963377585569010951210340963999967244558153254078440841811780730621090672351642368991593277846470371776357376647507661447249021085001794241166803041556903521719235423025332028411737100701814347673626306952098732443759528215899943139568461279182974681718558479648683027931256561320897321637439972481433394933546498858885549562695735180368127115383100087942502608526041401247780690256280045217629029038421269498410511010689567366724491309852536887235882649337861096937884971176532563917119723662936176975406382292090187081546624230249771787850486571908774467320902922560231163972023080773618575365150811231943407301741690742002471860755035743858758020729459815123116432580028807013331087029195636962452819315033793428476695390839684396704039551736141608710863558663727290124142069137102803271625850027819682681269771131973604030144675787930215568365378024729922180348636846109180882121287931902089643085106801662211105902464212029430638779551881007912203245007308123889304257532098176409786249989412725421038481759354153411944523600744205821729066031774530800227952404668156846301228219759699789968346549183718018576141252898440556814395761326819883970592206792822235760382736066336592350112679879481064192488181728908857866506801998679816705050763896233067133573914622200648470730795104643845295169878502465167895819136819182513878304307596776772664219052360959863536910344041861856235223110416427532945155382997210336155542391268278466136122079530719765587566102504585620870008666539985045134848249965554539141371592786314838883918126865133545675989447491373813599372174132331554744969868314452089077436625527269847240704046727231159392109858202258266699039948601957839417036934201844272248141446439989072122035569355730500021515635977553986075362727528168193209291737109544705603465220708856700248919300425436940732463512596013865500541579031596036715588652425908363747491541784935266132227354053137066334413792946880076687858477509418061130523923703413215939070345569735971705111580423527589645771352550793331508745794930032291078096292017101206090601945425302929136599181745774617743719691539577076739165044602541060347005859641601892143001204019368298612763398034685668105629086160401327772914544712388450139102268248140934756874616453723845937276090535468939306994841359897792256897634435105239359274250845615925115095532492287389565230642291779597430505573367029126227852404336933457796652269952626102337258682512986502820227213877305620503010747176757212412573412439096253323380403380841052153372348259862658863612200367503764502438099268630957430862045698300634150056860488609343695898721645946316390801009526781245916564764871620683038255321950694985610656594480353733692068566587872401107062668092378235181152746210716320752896816107368378085358175173467485077377486223115180171339994879998083344370917637590117795201836455286452686907184557069782108197010102778241588378404920829608935561228287316721379229321759872910756460200269521526241679769037405248619978221160041844881228434895461968564984933276621489281264830902882757929771141397856266688076569238114571620113287916367495588139706437632321060231376463992200682596172966946604255079562142222400460457281057820771053997545666569545109799789031325203998074608677527239526214740070548997958289873883467013133500691986838759715654937450661056695524007050130929006181253476687813282360246560896805732973670092503002656308469365453389835456949440311746842670810703263968604534764669690959782783839933296222157083493762016226896516304831835116237642894932463379270563507139708257979352400543390836834956279359200159660336723328827609152371534207613195007854222473266055299122900508783644007579180579158437478463832330084724187872417343420987515645269301698782219441023439774594013320673707825015556958904013042183131083004552087257698477169181083195640894629465774900995424987858072394483029818368829353870197687211022312645467849404099611375102965796647154823133155958025433012183829349266010963162261862134301737089444081603481717265112600296144477963639953740463077656377897703395524038564671363490240290565160313717562951775825665078704907521394263995793211175009670446285836098667394230074666062128951751790843000282670197355046275150869821043238867548884349876962944235335865350036129734545602354476108975948996446692054122766440669453554600151154135963411847301688669441586934292487114414347907558251205879572496409602198074204257334535794080403170955767675701516075509391562265909322735486552779704807809292916392603137042116861063393304688013123990257885551730512360909556793087307901099426546347958251558777133468519795502481136927740010138392597432373768932505693693050886827881805522570114505138752075686949496593391136299072873179001360457644166796534416341082916884983886457116033281327472665791052660412890105796932874688052326240979042963853090540447593968195554990580032288707210087528122215413305733729179754928220777780242739476619558178750937150731486355820346307995441152413782080100751188301299901752133831496245599089119745758478822490713107482178074329223469307234717463993682639625172567738332988515379996428113738678558160580269719026416279211147117555157492101191765694359395125398261813916246486333895618006559908669891080385823488787297348663158135979053765965121576056408832286801504399775707139196069853860313093168890654800815676080682746809087837430567948876894466315351938136870542146193874167378620346715419432460516043873895453586266300689722403204370175802712803239760942696702747217470372941210134267738007550737509347211675465284802606168522421835332976752279501158765895873343428548306001946579288825499883891904718028548459046031994753055074886343042851572692208378848408683232093914323628072085164474841758078247052702432393500850467638195034599918358958235462855448592481767926348856190990908721854023101897363764920416859422720196326243437080399109081003469501710696364958113560897832557848127265792266348343326542431701966568042015241243760855136360808700441652737289738913869986283106838076207095219437265270881906658801998449858539282899334397902114767394385133041463322981946798180356641960945760757578260960227164679348553777500351985491161168410845124080318770598792617802481094359597641837203677708195378539148851598065324357564635533595841847809846441911025683522036231226429944804947320386664764039030902206970062586495658965496306806890666199506609349703341226642325473263547055962219269123246340330374181014929199900263270234086476186200099194276232)
            else
              (53300424023166516765477438182543713112810258515037845361641144522214075097122382303638298784750798637625523946627854246091774519825175718808870935787811184106266308092677482419922377534418474801013723477635083327256468448994674374301054079813506793933831547739269298988286421403120203884379593830687878862922442727653030169706261553649908427257264154361617277767297649559266119112313698411563325465092611028433769320729842604495447899355286512993598608959269406389408917839937536, 336236415799069017956359349529666670404321967132715196965105285699684888033184785241319108952519740726304289762336869418242010287975656519460079471105224237227276189184618784468241374005139155509779333523883947977223174163802242673742587492657971784901370745958842872264462675101411790549596643229497685197511666142594684171259212349689812213816716597573418704088287942082113451012988475572207143282767678033681544668225066452344228338896801230037817263008712328562667212707387455508549689765111020801238087104432578361288373510164045747537673921962794437563852983913029581132555789534659310418484789672336640389393495631806042398197503306953709715981674745751994063785854470581963200479515023799257491684129205929576745730994414380854036299059545290609806405796340067551180754838097925349668330716605298381348054416773131067527250899192098005712608438455358166065118617071847164456923513195470401034938219501666792528300977665526405612829739468983961093472289352258087774347651577552707445151281959495734447826639356746544400882976202392250416500184413301108721169846764705230665957663137508869390593323355872455340185769225137007483660183742309830855195526474931460080302651245442469513310184408608555071846460891734480688432172963050614593026988217687979553230666572288901628282336518149264102870192242940347555173078789803341397410874478248525115505779539633085487030058595369815457360118596411261745494632697774407598489994004607243283612072808051468472447450105647539475209304279933450203577949213457985400691621225273499392756326745404195417325653253819221562015609387933867181166914696709978238267654024164880237662595671862996356777191437690972042449520065065576652007006290340392395049525698684567322711258708173800293341686452491999385825696896283398642086879060293922233540650246337300760094152576102403128512732014574936894748360592417654846712685574839718584740656466384968631708178772123032195699192561668894434168012091345568809046640960232385959987339813410188176578597524094335384510872898153861805247100231580790619657301108867342288293572594305955327527750285091309229369703307848675711494603961841264563110104707094777564172484856488773923006564818372887105485921924418461930201976421292844593023959281282145151831427565339947965389889803474530672771185448516000385856882116199094203415953941415826933888489361647079314939234964181547605736627433433094355142169087570771775575548360838786537104886360505125599119036251847168218936480842513280321093805797376414988636408175738925361245787073732725830090127282586781199997608581955300537383876272521497238976963857018973492445278672473186652966311723849478607674025855660967088687860167465512729470023953954808792735917016957252854454635839817077690188236441965415743226635477802260145689188651725056626600328862261439480196341709640428617720949981250880218235511507139332728540376051432661368513962637431141090725661700253549121102277420923639932956138343405737121537695218183944682593142988292712792010051786056264956777928407761567269478027981832910601444024427377172223573707004443295056987572431431297812716354001882501144028822490561302866988236361433872592061213553336284570095501323772621751302156707208317524745734255103652141820327094142877488556048789914895974084442909038081439901409940770674473334321162117950059050628356459525370922289989363392160810375587157756845360138378490278939721466537257909811284527004121585405929050095020109180612310661274560791437342934574962696498262661558581786207881976870127986311571643179465409617094673645936821735936639612062937862885625373297536081053185444194424609033817517336432245894336623967494444023500972496234921770243837208226777523909742780471046690619640591200363778941487654143394882418295133488730848473118660292517573190080578704274934261996337536734852519949498110920079724671108449945200719237014657229816755641319517787392920482840347053621307681488958636234933713624144058084083327226618793471883818971192360462821527338140441306162705821246596291088867305147789022203615842682625487649681674032692855968739067474062833563259636554074175148158462348780322010631864191276021414803805157409821830869416039741727999519843197775784543691523858686440507307572581546337912545982819282290679107514436129342928542571056546573667619916924588248629328520860467968846120700598500781325804694684001181275806842090556652616458835516009726169165574731726437001805404537148056308573633926620866081700668813040117616183015361130660381207418864190377162344998136293126100550385673688998396600073805318488251856396583134976150282056956340090268417827972337703998732527515964196610114948687168548155439730436725346148803287018782097868204040248001731165091860342321738870465717384173813046051812808374806066892474886318291106054012538797635799396168935596463952975267345873110404806907822035579401285932765658024309217999681944221600079393103276541895628245101930650004607866925713290654552101877976497248459560106373032896693047018828641565428231627410157689290483558086566805922350374714516652585361962690294340281754512368946528710755432764486766765069384470413196461837140592489553910821014666395109805319336073460075078140116252118992371189057225435169981431627443959829625812220209509606903140729729880520233282118775485928030419893507933622293295459698124612212402068874008817282486764788262525374984417678827104818868939509628715642332657522885008208639803014899246071713271479056292089479146079155250424671464870808403898025448709329829349040369174516049695016166685148511923194586406889705153806909413764708852059486798444902932451244875166437094260298185640578903951195080487638842982391136724396485563818033465019762143139018134800153730643226564457101466643858265185226053757361989824250439808241394936310036614793599291332617280157591436249414816927764340461020190628086129203922161067852780938196188380737264455791051216040532020836257628780140404601929705259213556371194992060970226184911743347424988432964928848417543367234918738333732661766763025585544942733163028969084721191253212577830918675286460048865852245418871558228772620714836171604946514995647577079155271046600519776966144476694677932341515110313462857448706687932415764177083965987175026857678357279367285650151679062033175794332168565700131246152333010449750998034158205730236233765417356345979515779145188294237499366325723006965121638297513360871066399086887585972161754055451467502771059435582528609535374354643707089587576833174709554942408172834751680229744405028658486580718088229063543681487058436862989218765790651245672863785132776482393669271929293351217483791798120528000300007039936713554867719837900033035783906267879230667779879509538467836952755180333612165665393776493986213624034631610045530066656772791940650681068324498371772438675775381447939061329177523853401310754085531587893523881189150320086112156842666257746426825279497828495032809061722199915192708982143129993888377662702491315757287564131975180680780059641658228736159598487328404236176801697520222918664862418076406018578627113198257228400360424244607743554096284691813516421813097944654057595791291500217204181199313561989635024649940932054789380192833703846162226055104362769487210313360609734830199060709478302765475904473219771523829700413823796104621516089576462265783787180558848691953908519460808602149181614310371918505661631308142648)
          else
            if y<40 then
              (6213816356247758589794419464401534482585609901809156148474437314149475374032365919484504108542642257807019191071361987986987209850646001680429398046856421334957495925155487186719003080079311588538691692568131540213883887645561326880530350250066455082512459824100387039688584131927117716726414540234787428861276521905726893105575945764048056930383181863891800742611083185928146885320676483693792392028078428584919927469409976304197006680881461027642552742415652618240, 53063988127252306829634152248873862912197193820605024454374143527758691269441707842870601997040963614512542518327222645334777010295001458802870081987180636241088085650721793423352193916085932085598055186044644304504797427438075727411099078158566080466621824209450395891739301559425454986057419657431503481115781527076065911016753518238771488039888644237270395835691196901319189239897432956280539910525984845879640779698507010452169627347514872746994392642236240552137009610146172722202187471161167633483949997894842071577321114830151429900731465066643259286060338963645186264511213506040864469525821736782053369017838484992121512490242178435388970565841133096885954960783184002862306101706580293856746955691116850896724466375370415980702033097583023259831573263675952835384617129573463945102301797579018616310887452642064855893368490015838980807123402282107610404181486244669323871711775104370486211774944429569431745085182599618757842298287239445801800098795718498907228120918693576103567024778904901865294761474079792651475330691719562910983724574782421896938577186069773449235760051073318247822973079218471925555342463275209745106558532242223816891821835037597912273782289059059259741400628312768900551554857274705411898702294910738448866626178288653448637379297605011362007111470334276454500056329882314458932359154793125225275988494603283295758786205684742765508079363562106825908153287832040006281120398093968929723260365400292899402181470453734558661361323591933672135236452500162829198988903262000881931778526084650590800682245260690598899489927548175844898028362727510635542517673687900792058797564872602300832536173322535633772112209656859015505272776398509562841947889339481510186948771072016492611801155250455690559841572220327081305763796675355554472728230307394505927311811270181210256759507202589530850770289698669591093163224802615020961527386889330293743338879529993380929841662044551727435213008580865532233617517039270548170994892958604158690475213564658862973037474629693685619608678404450777874607938605722239730242358506950740336772681036761880152726579351598732277991835016692318352162058367058182960691133008906226606536834299461503966272376344754332603428947269868958689539175985501772452128584521362951787860242121493473478724221170247087470536727170961423731229878336495553149314680429314442678123945226740390487662644051733709522802186544174594087595611427890071575350920720258772250499791999323523485387552317975504378218814346048103503667079313880257231580438732892014714802045686912959183676034454852111058806949151293267683400633484750342952657148229187907520048209849548472294337253758677131992548424054570956203973942357653001021075980582644472069536355076211911872833782819036854917026306971189242532748317229753948971162654221577416087018037628312287612167640274025862964430789058691053939887724522700711553046641830995545362609986614700722663921227876037295994667313549697305333728093191064577430029478647138914437808257718919618637134163320981862791235929366252397758893742903719646750015201428602554235013378549388508692513628014616647601044097071941715828357733823973753733027173250216376410513057092499410634639275173631673982840752135111861200097797341638486623602266538803871209885944453222829711583380759609482220524004576848591567921007514227184506938613778772598947313003186400422275988353011365830971798045138444937541994194043733873473109217135459557411125069094909612593056790128525170047272741300726364509318369234624242575244646020076967942699156613869015597555961255770492470324765543137305374994602828810063906617474022303495789306029901965257502128595245124223420372974524976943824871344286200652018511684441689620370700441931566797610602895041462960651737111770071592794072474937624864149460861691557322856302631834693229234085401915033797746815851553633086501904512541372014629793633226488248448993189344652981554022165656641271885191791687386121813257933969588472888253794950645257656097507691671726895158469216809036111223185366460115627557643513483019955126719137771619025496451257632472358748755162464147166841743112132070581238687077528050340759569508695793652772271826839219276044235783905311668800319732666327190458096950082504059679104881263563863796786781044855920820832858860573794320630908974505391790207604152931789773482396707082960860156693666199288922732857953115453565029973762540038789693280798974611482749651679861586652884037965246573647712642253445007082219641445050992715643487663965967233658635622703016535295798819878672236860621153015222812223791550159337391601516861698943552633813035647775449666194268521947402676558197501435544843340886441342050835421286632179601041816495459535177571061503864890443951841056595420238123943185696998706080438122039008542069070603982266123530419963872825746466161235367770116207825974345634618459607168760623563803506814453426018319480571978107668427309497001712763611573406414798796608198335953005595396676526104828415925857181343251744068591447896882874789549650886953194296265852975184457472001226923979707211984913300147730582548087333286912231925049800133025559476551831770041946473425173306872523566864705554581702844238217468376534153752042439518057908101318578454365655551124964395383200073926546925501131847659878298844302884097164241339096942224018494187849713905806632740777039173809351915799555660869687919130456371520025597090761903606441418670398415493801287872773496424489899864182151121032340198175928613758299771931059710940294057566143907327096623193602365471920198100321903577555574661739454685603865297437886966037626029122475485005677573925890166500394518678968766519850682657118048686735913655777438922448354324078800838939613960484380223209334064980574056660020566158602423628874565010537924470212740229214081475395751059612146776667521900855755226018350764073503436538599854028772048999444024917809270691530225795933356537619653878442171420965411923387747289479187729873196138364656440493805873234099971493660144190293149040812059962992542967438872588495300208287836277520512670997135527199709113932918727603428252976127540975781403325382038013968493225297406380634247204921901346577337796542266299171752340379930437697672287003124291410888709452380030179531831688973585207791722158204370272120017679265297416971722854507482793349615689300910832890723988525487332062066895978056565958682363168119009354966876620663044142827412614037048556575646442562553045227892548331190435710097067603796750083427613192107866999100071873060005927867072496988151385802363355033452117618677245503106288959905067695747828950610903443000792263261016891881969168335341203568874391980781592058273064244668919239344215188272716024796241241137315842776698071526507533334661672888764944977511621461203435707846396213870862096954773999144950915209139760204760978235290474481648690648892582343011990111692955299714027468063294772828918262369568607318654221217791547300566779345119054582273503381422122309610458923233412119133010346259819741031037797710238536669046677873)
            else
              (688891817281418765987335402264706850670145203106687743106316166825350037998582658224261100606042567878565977508541313125700356802687244598493679757062797628011165029156591973236374883391637119989505033235564450743716617472407421434571969632790351599092804656681464755642614364262827502113407651732707927975858111419376753137062732567817623466168056480148214878092144419422067772076451218117425578533870242920511111546847441443997480127599641510305333248, 209266406674832357991800736354592578101708961061896019646644554484161336469838292072426956014105839192343529950178840585450247334922610065726283306615485086434734777734036180904858784201198559255853465146787823923390373942759665622024412042608768368718988593964133987238146677165720352933549001739124423135934403625565088349798737533966129559652662229279638090026718995976197469984514787685296693621123087325975078567207327420908066559589583599913481249132105869551986648795584327752002581401674873553787968398041814282853715293230802153928850138553675838057537751092197966726406889050065974745077640716255438119001224808624543265820917159058724321431370272742430319915815484879640351831754879508840965443601356777832287823588150146785845148718823185949321685253119000252675591690993374198625235468063115634303899882958330468716283316555119382741275469780227792887918252509509583799486548183283598489253658177081800511082055815829126126808919090938422660724470716425671139895530340129394068626258978452145756371051692147105192522560775353439899209714297770671736799678593434724153850024159117021304283499647916872940369651627592382073676308794752329101777530403734567679763097910869061811653651654638369609708554489947757486086435193045735982236198245136448997779298103859098893417213006532695267170815393025292820299250325154335556269618847053719377542287259779473128697989407630212134244298083966268621353130369034637989929329092366182996638099383065693141850913866341635915484338754804483944788004804812471062788111373497099366020186673193986236150262133253488544656708801139510825250184611113725039922932758738702870197395870398708091165140552672114471762027826916201909632099351985851180973706308042054431402015749344807906870677888936795880264435049346698863121059717077751487218297910567686504256184423366508235372777499919808079980676161124315567137036296134349872676624294519119132128703773053978276894115923983707905765562073872692810359990084436336524063491240664193540385827607366194513472359414319937913698908813011549118714913949319830062035980605765615446139570773874742058319082104193163347341222635414114476716911744821116523910883912140476098125374235311527304577495963930090134951670496887611102410088394631118844419819473800134676046119999252834657816635537892381454408334240185206920734590735568839285042356682503981976076175644891619538419609926204284644813278092629677837145099780363347041503239494635234403212575488569426808556500783033565070817166441330846129910504094152792038235205453791512619570518319869213511533699652706455335571646948317731378885487764349224126034575922318123430719097238908319764571683457721963171287877485281262840755686623397936513050781811617731229409199782367379644339234976130999223844644444324444162920863049324342059144461073891353501362208281583844476244805421224229507825885805660225210362795766666156921831393285496155785740039763344609916269031453461978456907840099399890291313704757235497797568843126684245725792093809349077716693968516804825134324505623397498581528705608267000078091191438064747472625442322688621721610905603321056163100908221545885252543753678111037701016469331218770699180474484701299841615225549468368512837537584591327438569600217096080747530393056527353262532242996859870543822819437403592213055117112487434347520118741091788821490199382753525084975383864963639613439292718805691466230379718697176986256405958834491813162731354166564090499720620291996865273538074453163612326250032240697347787950882985023469123600837296096941365786089743218160421031204962248536802628438838455420119523923478662649801315058905722987950747162353882306440265717197069218928772824960998927611084193680604672941081795504376598000589765106962565051770886241047438470835005222686812997125122222557339140928221605066545701958239756038074986020141714057638898627247342863011230701124316068704209670296565725151627283076228514425981877812969060401839452815678647172691095617728133900159290758429871105920066101428568076195809087871316646596148074688197655275442855835519338282871902415665758044597709465345112240256408950695307491921952643749559566349501806162376107369979725107719863247216716161611464625970419228982318260662423479499509371013719327742765264914474215948431010528321848735994871296750038658777218807715910369430361009220586720604324032263967285216710595243901503046593629804503031364174254033290833695939078545698662184614165887810529074317032066537534053084767060811397499404009432471669310508601266758893313197936722525360668190153821082796531406531896085343036789896851197277638884001967396694151491922509343182099939745312746522585151940329451805479021008714334016659141229692705124900502016712982492577138232817141347036530997671142306303092086750513915636297777123652815222427070131030034321046996102321505425889506080791544390019061522503424750420590763943377362344685748039578675983114960544455518155182540234324654509275310998613194389595179160165806451916826873488951128456486158009285905526585722591491317021415692817808814602442349050069430129142830427194633485154426585261024518923134412775977315019048209331487535392917296719430268489637050579277499358271690296026231818519477248347799353801341371480585921266779805755355436765129210514959298793377570745767235504835890120683134344474751008526126204435031968015255172971114731325421672908240423436092431206217354096056570930671907943737553251456343834759712055847230860120934411998905971642467942497991416893586293285050929314714807062209598774982826985288857796012555094267452631778640453728505171674189915663964274916829000953278153131445933922256155865621264008812137724888433990710890319209835791276858180114799529570463138536500852045574314391137231520932066782830404769312610422945626834381735381704648032664072342496241930971481868113774130842954132059972740742483674090588975468548382220827933268520266643978883683555737959365147892514581788244141409330563762836425579404322520405494190005648767874091357473058869721980436934018728926096860037862832043528322313628229230005967474913102292779577449480610095691730858199485833443073310632388103736162301215655571442189882877655143822550727823470636423833746916404936648111618747001150873962986362936142490183576392248955454807866994670184121614130106062309368062350120584638401168534095196201132091232255232952726670115663868793483294090843155602958996437259916151829190562048058501869129265990285107803140465412379810186941549957435686245736727221183743773643190607506722735785226100229488340338226366616140574551440487838051248437053549930409816496969345861710088322205293331492714639613364000491131664382033851201296567714598286124985513059127503760397515340100635737437432722774019579395619134841192095075707624982039)
        else
          if y<43 then
            if y<42 then
              (80311694027055879875870462367072777005522631831039142875867106478618545307150326849724584582614884438477942712197128538534127990405364318616337225623561915538419496153659273462719969452808579359026066004995656111572768754891742838254005876914608345743587268425448201872730415991607069563719298902293908236722357362040185490398950043736352487462540635612186857523521209636691884806834686640291283866371303789951605880217491579664131238789120, 7643609792954163898382928929818405443846694000875276507620305932128500125256470265660862224806525625498986894570131009299128924140161909739171695191683144765758785850150636637937361008714293016922207304206263505004386319706662918142669685834898152666997085579986583872199659052034404527046982366435539517797077381692272579862652652934753226420972802628335897928868468275826656072584984258250274938846572606874390006999648275717753477712794449584303490383576884196394286947708197632190829890194951302739531034764166439060999156332115386705287474034408137874673781855901931603528126833687463708612691641253331110103170145166899565602750146270833556751527582363152913341647175161814162429796265167141404333505578574588380388554959317345476983146701368153381166259283923598651202020642688874509115907293227435132302647183505779836884753032712019384393390372407645702892677925330523624418181047653845456033125418578323739644184689589494124299665508864014675284563484905418868606973263996971193041349612624746812637951801029685996889014228587508593637188694897913353476347260229052623374441685051528294872221762868039560126206517426263299969105982420074094495047295678510738030102900650004533804905714480321476221291545403333296866211905156312625906252864535594222434214195421285345402158267100886674141432753879168254553291333870907831311596092599553094576478988691904956422588290102445973261571783208015570752691342329685308025700993213608373094196658152775762786789414485062217074268257551785593869785083249184211410149417936000248575638364544081264002732064305437832680551524546159488168286492038477926595705566172103172213049039430343334449655318017714672892537892418965507120861175189656652055739529144902333677225030158473855885248556214338528275882207657443313254378031203758466684919484050262227275044661807068479978620978991173591842871544316516105301716321635073415754952930641895663857721082409811433730636840093000586739627583779211792543294684907846056226495864371190779396562967848642532538003299243673995266671318787580125434858228124996096548010400624030526482666984831633233079364520729856181594883402744841840250529002321829569543860184247132495970839946315853396679018433349316426735559350152191731895419581442079983089799238567854500461321385433998758182855125596304744392352509398044411765626276915700525428289813240665032028921119112306644779291687280114431079783329129125174247665026257679904536827881723318313075351482196706144553168752697472770258576324697709336518173871590987995574836375389575533279938656879844316376556236209210727635659509777637058724269646276359392880782950090622588421064083406693707719097147458821541471100526140822738811769795320878769587575588416925765635779509944428955047641820476541693986835941630602140562544558646067241420192344081125198033806483243236660389414860740036407551411507712339594189258093908710610742590769698777350973217952750195555959716600252816764756641908954313724808133775668901083911163599649003711434400134176036633947875541216265827347103167069094847469530748432604422111634921335867825020876853157653698752713575344793087165916883461393184493635785622759249996849194070903524511850617464865934142436077093660590170286644098317443159003340594054695865732722814135605721585684430884482906117372641374197414405540095448614324305713750670446486740811424562106979027309118749557946568871493229233577256099141007633151572571580103437956173397021649251117388575966247704301562883167992504066236579225006864908572801543050889044681004581100467231261658679719956304271972473271056357948473925882054342545132757090942856200505540546196276754369879351204298956702629095168148139839012073804155394729287899138975430391776158025597604040237850084719258366439495670053020408505219683222101224427134354327560038403708202999009730352511830325530821322270909906263662184914353753790464832152557300231646089270163835658695646598971447192004253212652937380544730748216283307582889826211490789181061757485095186763400674898106783875242776212767071495617330680872835488690407649472642216743089229515116753693376225451249699809091017874892014186375431853399077446072295173435870431912291508010660924960464344977390423436520372576370803923007496228833905404790854613227859802150422324375163299209623599648964444577576973023158633699377765420486057349242850642517643293619701144802274202076097045902915996851637096205301793448072956812295823793312939228913001807623965237236467882889238855458159300497407465976589723147342938532790280424647664692348851934378407188709170489214557245268900488292415548606434253251093378060982562885375640272314588792207466634699361074003187202027720744734142328320977143381989130062503293601560198992268494986631412127475844020017727365667363541031585235453868773891401706240046365971049436756247836741007018356505369537537591826437359130069618230545954252990272948946309916214889084556366500226714289247075022778470092513183061258526258200347900692102163431306028645097763404512526430314501819578919948137498590526564206879809920801262269170085741782697562140442309299844913731122544944647601803809096957178675518871289829357321273434217278756413848562287574962852349697634689204631709236866274172359931755440266886699674761663940826289927616262859904432904793848064333249937878599403819636549808278180367366224017349743947178698899984352088024726275086031316087463655449275926661357619215547841667977236726503769358173289659597540697760531361564203078179924329308196666016674042742483503606300634852531992301675000814677865566099354929741692360871517463827448575261243180592724526056224175105610565347701973410946356663396098952693630104017280070319139736062573109719466908594878745742382548895448228826805630429309206132439044330484801274086271808693348045368368324473371814650033163971099353123471094406612199048583432276011099678117219713727807545414725632779648957005245058925541139835585507739426278552956830486532671112416912192547399142525635046957619008976283639011600511217323716081715520775476139271656292583695869310602965132008007244904614694910444802170699147555297387616233565115687659211555803441308736503694349088026558068502533222071577441326574053965758125584157160653220276608854936018111456623656673765062217201439486623015101563602103874306814357953919088283248631397192310570131900365638256)
            else
              (8903718265846212093947861596496801895789367490527903752717119197537149625883074919778305924172544360728322315973590502780095940799672714256575913365669660193946233077150586427041326078071084896312350135850996215191885639907908862853659952157894293035784421914341585122786522976819812258715609374301801522412496794009431741642854013654019616964100525951822972647934071967342284096722061120960594573111290186145884627869367009280, 2124553134301411956695505492995198712003085907511500460957829030175127830780785090466726064659705359658460183935098216458279508915810843923953394150323216105631503225895274862594486226236330540175287327681864419664132470154191913161480575484117370160715769000488087412260681341407937434239873345529364352992509797477928306530301768609476899195741191718014982941417653215182158759902396812726812281118044987524586719064012986547183533440288677577848831612284219993755489714254968686565529367473037962262917600729543569622058300532443002171905812875287466479944199361413815237412837112423736757060900471039992474101938990270793072257313095178333195414074592886570043475635920282162267546119518062527723865891775499485682554631123198220107999373973674545716832014335856993430149797035010934292122979594942714335626512623276533724051533221654471840235202361064704459583346302611329180032281490847337988189786138412384192443614904439798720346584560032410413935207329874990044217713951116658427619236767399937539805023414653737251194859422759147526350856426301346240853410125247237850112833173318014548563027158387367783360172888329431282587716309408646061598994838147808835867448488098611703529179302858939727858585239420221540464019460429464737344129849496481652034612705454048986396272242836836136933014302455505716951876318722806924240652827134647662646809261712561303797884972694779441863494686302075729902415248933663590446300254996250881478334121317281071913845286211518385545660090485474065423171553778276308192742036233003075049519418703236871319648299483514521712692542900242136191635552323659915755434335909361787205042741127131419140854853166667664102036130156594570336468817963317347642224808933250759768075725210964763603771545111148717374603453073063942435459908278778100088081588213726216005086438209234290152876726276847337526174291091571098461300354177291668874736290997849835239753156004752079309059568903913444601019377351630740898417266614662781306673234304817723871450764521174793831530308429403097057216455411681371717943949370066395390585809662592811894298531225622084735810122512317583890482867436957721139619973387642657243723714107137083497675138514929781793370684010482933219316691113136543385983030007857371282756654043005384898330400023392036650601942357424711438404451521564433463462767519272503934815771045633924028595914023876502089245485410611553246089861827579274859880680198455942416872725201371698199265797070262760646732406205372132947569356997869860672620343524396228592495701075970572358576270743729369779588209793140160132977755013973472192494419836774749687832929198090803829556055081475689625285752882537931263555081090633461725095181996816125037745182156016072888140949118302192367023624042229780530465743747950451072617040716533558935294158633455096208014797569414954333846195564323622186260912532861578550707867324594291580256330809964762429711507182146251933004741823001564603839436250111144344002590851137232998633986059399734646295095503138659707664943814135280576016518544705240698863413509490485393405733830175623438198641102921439685230907772706002501274947762850577725283575346467892812083674465801591192831212258238192479926102337235698105914258972376054253881480549712840031466054057677268358720177965061856956557143116575317238444606119899500417382448720630491640510389722064086843864780688369259333727621537691929062969682103695119109744076915527753377827307351671902620542085880142558567687029953601544783848116956248642293573663619162040163141561354034139715925326804274967382333471693444147675571552193112184637423396883912590784427862637770220822972590743308993641275360176832913216484395596723820053087633898584289818591886416587061151680044380381925618239392430906607720779655839364798616986894262460023081196519009676905525626331135026201383188731523836251518520909459289554776825043783079031582834058677580264361636237201489538964742223946784024719196428364292775702578749077502300364720935335360823188837383163225344869811125976974508992434513296620063135254163542966877930814124322673024527466386849794382080367073305470265096876750427212018865292329995154990535948952174843430853505551248916310097758907768330113156217050634661165696090247521250559764461050965755943617389186610741383122098961988363958921491458580978755115204803460877784007184654209902220646566522161122032510354543166967634850849950204350440433486915665086827742312028604755036865907449010390396831646500434895737537034155042994531521683887037993950029983822150352079419776220360146073164630647999023709734128373338691888831500205088225228790195411283611476774733990947963800744556126652053007330942165249084897679439747157757144738093431479012471606990156421629849256712248424705596485998968062092195581121967786855342170812789520397720591508539321667339629656610745186699669418970732779399097749363739589121679931345678600840984808895812377025934600810955966645566053538824895401197926606617028813466971541584853135702902995272838754828500470755429033988533680753010279407414656490984170312511405815811889893956043711155641962245642596229509817459619521107630197803556921959211579740657904118274532418365229525190010863479934028285615608847556795423670168081247577036296930285949103452925117699097439262438394998851688506641476011874611817338436801739114735456604331940484022573615915189367015816147272580783132761784579906395163053547941876550642809291013851239376709242928119369184396987704647052728758566008570311509240474368459465638329039242380098759648696577388442741025199159946588776345037074017904810969430626941439514811091211178994216881796034016480772309485167001398345239034899363300373048523025145282149728791164954142587352746824865688506154483972742668392124680906086269036018839652593414735179368796758066421753116931690068899452099239841907008521927622345746655880808715584311589912047715784479045640601062563722078425752118024294246668830737950043639216565272069090712231998433535449886693402771089910218137196633497829968423971808390079592917487716497547129994710589338132447247491920849239824157565437171611058580438970679741820093)
          else
            if y<44 then
              (1012235524216311422739714477203864121058594926403840452900015690302596840779316873915381647857915608522818986854108326211184148846584686662270408979174680033049506537945640729952783460811613522809279426476364040662764093232735727541320650567674654417392157832113899908182228566727556539406486030637786537945274963204765195871240217242628116942762776136699731184995698279506883158698272056264381495324214343299235840, 94114874875105891480223825940292195764255286554519601170610534506833217124572650639718626365380510351211408242675257548580440451065947213941814063197569965351185673657233016067660406027806273223816017003704243151821760840690655694096269137504539456331061507053913146198139750280609348684477233861417941393427481069764174758815657979352863640442118969907931673845206190062688190451973428481088956892245235268304914413391493104386739526042312285689801395622363509338666452672011901153517546694824208724640535385920702729475871500315026503507136508484738211415788270271641857391939996519296186745645079659140440921591892343097663603824988916836771146302526391123376581356000606826399607685276553774978257919239928488614815592102595599762062695685014109817007293874058607350845414453374050029419519440391814941522541339681689515578951252190830782824800143999487548303961810161870015860950454428562242673861681023653017237304742402996460066443231568179946850980434936883458090187122391940235002952508253442671869591602826832237696357320325634139254392717351858263860272616326277232756406476574217103614138118361603213439905937685963439164725500671759199246640851599536387654982234313968940297720010015532627504878261554686798176993968948127638865619073568623823943448567738051951784047422843621461832073723748913685325444383198613029531034656457340261686143084149893999378442900438273681139649929810582629696847079882925871523832941121877434587201424458529053579215731358086355693778385213553547838838545555911370066128010812988695118574313450832596084654207325336464426450903928747517753971789773279310196467051945917198537230762642869433802555160140779992346956333436000028843215399918601890710039370869028290845934761196469410845465187108685934299241554090423519610327303176592413156798939519332448420687281294142440074428431388289883413128411496521473979484566132978367386075326306050117474233786667463572403411971589704152565793981890429972948809321986547660791228921791188137522436785345272114394333392466319455980858301543109875735250464030727029383476498360851493275706386066828763881415659102611212378465277364546408887318538657169126089446247482445311822916568354993923881730712739459220195343009941974843118049832730092494978525962369278897911365864645898716392420115782442152830028131384592241189225873357182548448457104216210026232407494727194194531604781097990419384015314438275666552566626034971176707313820944207219057815443759937069941631178310818423052415581267178777711160979110528501912542820251856238138039660550116710229651605816077016617794500116677500330653220437586080036334978901674143476786133639833112301476347553429822027783499292104593525993926679381270282812042513864022945704763537104150447176388510008530446690564744359498090442499216205098731093677984859374790329076631034019867392406013717359154657319970788971684919227061388296263437555291941154279156562342320921303487985873057461985072653298203625834164782479894263044039793817083928756459882265155736699868641559007398976247194773174926392188377426725250603343352263512612807214066974187954858387084309998296481534859930768166831466829449383133539150176554881337474813341472530236574716783511830067322162443138999519502547053017276038847826015715132099955893034252674469208383435481335014175906988906777454878114016977406345829783427796375704033527776860084829886389537065434067867908160892175854384952548424708623720084573045185538552164739038458692218087418213503925605482082804306507731014205113890914648863732351965983684611554756932023242036387223631366153293131894715131224979092003149492936601795107885436328759035426769556103810464130217549016684715307385205889594099732357067696239452799420567279515253517661814840767239371599548826110573143264611195562829493896709663507451221610577590757584185806490096050024622709113289327618623469678024980733578453539706303093920287764036283626183819064539360131776358495331620854113608063358510680491706125616137443320651043542587304661966822794253739074563513012248995128472643877991381706904529425880484808364300834564052799708421891438351162852633419795102537438661545244818613412775538651475757471919285965121329943778484290379492251128729039397902070228812515026217038648242835011467633388119021203064340456323259621711788023654260230923078823948387824960221678125523113906096855939924174294719163373902688034066320766080452546841989201362535066680478116771238909359544604435664230083983306312520776770352780190407057006527878370109392046953479746243446726351143863254965506670773572790986236640942116699951459231464689533227903358376606160509296291249071682917329175757588098611489428355233714230783446299443602915515452468684345048424685826191025278312884138474569638044760468092439947996020068049217850245380367713721865166077227089709566053036040146139591625629762850199560914553398956096567761215629846367696065989389850881824435484732614085601981905959938061480688645354786160480505557729755686467654689663719956010844974360987391713507267034321811502124069783349347615605843722637254253841283812674404497901371175806419982378180009806870279373123196148022153370718475769395614797070607090786962892233628772455135374694706764793194969629696652090230153556695767832849958686583429893238601777018980797333320163015343822060741547863303647535953995047554357023148716729251112427480307191521318799536171001233948680962806327295507850258113084506294962598259163832515137429404444388506299059508785813058508248045793794389360491398822853968162634911333628233737429642237257097097724233421573108351187201968236209244542191591117702928492526448543379461217788006465621627395577554285299768601405169218072941072266985523630825000388501273771942974962989461323)
            else
              if y<45 then
                (120937003504948267153372880337821318132642676136241152613671530091475654579120465557096833967458483999235988054514666811542259141076847224667665483991793801721721082570255225983778935942355270423621069464723601514369624326346846830069082176207330847128128252422278810526828395919924538617205752332447871759057208890050930888191365385610013126927394926271534985040595796841364775730604734803705513115648, 976861220457231751961977710582011025364035588987839352737663817187223621255191432724770821028699807640007171421079900222367319002886778831028288331661071897803217872680752175815394312653240394926009650566584685635770887707750315385895119292109737067834365524251434072575624149337302685825403457934242676186524228960027445195810069426504652661389344831285789982707554287249030051766621226630774447744003801601020655845873162062519021700954753072963693128138278179414699942601318821232860734198939023057831849461441644415345008120933892456405684808270828715600215003615783859935435307646964491916962711359538772345382329980865125316631361936234428485395167521740677501953698208481703026591423256332568097294904038974541708574622623068281246107040155230312613447591239582127245199302316074874987053886923065045142691589523910645621898554558008036323807776715196384774452862000236480921873414654500743879374343790989721622409003575877404006782893303870301320516993576470091246215323567056308731807636998850429883374047203367156990872184671774304678896705831517458232584762718762773651795988547338235407547211336178853569578045327037064075377726184387632866600419701103359136544000639623735482145434032906304220757986271013690919057341111277978367782871663356225720334853475161761180712103914093320615111104058127606777254728531426938360432702454237291977437878558740213799490995390071337235618821450881739442159217624464557039380694848876910259783375085444091104005949593786029390909114879723445111636341958821450195650571479559582827007143621504488503920187471512757917991141849739646190256683670874537742076096302406376358490207719364421904695166962797899385335804584134950524890061364128866468284510907909878685011796521692555927835149811901295613688491524581678631050344106932666055367734924693333224975699296899070400527155081589683439471786879877099921209065331913725014539379728661735391725785425657445661742259510259280059613135118894675896679494216987029741450856586123152065264866749720985196627978096262933924386701884030880330430060299076480676285377352307535738647161655832129541292394717041710889822760794389633521917515461358350988945801970545439689905341113593887148503445160507376040051881700049923961806777873556868893304409074516129982522425325597563897112089133616153762143318434191463105059879292636035657655633427636117176284991916581892396776572701868496290423901955415841973629042064490606460124298319382586352563401189473521031616479693092168556915392143666974389583219961636131428834355028969484254683385314672502585076864034656996373210138116157596553178060768615334710397192819754075345477236618001200410109356107746184658660694955224451777782935325339721801142051619568313056231556661445048686726547392670392728528642756947817377813745651528753367998785742480578819940356118354551975585881707565813187279594036770789358741962282817888505627576689276530078536256398888743185330411605417982037386889518322489530382214908401137016193554272574766149968010972889001677551198682375587421880040602946411526217963128955047603904034236975281602203146247374723599642874183217957382072295558195170169590121999041639706677357169979087672943981786828381241450641691462866419759506858105308372697669072386429906619494750365383735612385351661184188692207323689967344876758764856682308617734713926434654235555786544980097112819595358221612379486133500154692736333520681247653429397907795626144378767734078702544262798909189045739427335696982697750865311593905797170917561080416826107583220476656174864290084183582704932554401866977477545073345851770735113921608324064667257388355950810240426674442766286006906686343160167876283098919209268967974632915249351987894911672192630611711155765536127133724442216821919075185550528499505534399412306513636769186626438880560460271918312001903416655112569760602676867825654602843645797986344137355114684853768627176355211907604853943380382730796644186021680222256309153043859986650581591062104007676355075088306469410243056155467383982199163817348597745374766878835770687033732875578527824626065944908072452213115822266538098156016550669538449668917084545243021997653879974447761905096500976912212854101867975053418652589291675868031593221621184351233908298627099622010627607074591823795128769273745896542554789290667797543561707324398857523479611429597712120053726175546793800420847716361987312817757116836316961021068037260921398527704543019520248222015256229583910427917748411991544135227842744644531587447819531997447311165164568517918246681598122544903806185918000272377341324926398532988225793988879530170544999461011669556812470307033735606399229504866893644634467048480866101176101044100621828947588492003047209611384440044505620819849904484962245196763842989899384130535770583696181226123410228642270720454561940341721645153316225644322787017464602916629796811536123874950228749292306062978245462300109069987888473194944951634117568992697156523907927987412027671554925466699649479103032791737041094420388097913767419048665264682901695282788637416122963753088371792831124478691547674822236509456607821092605685920578999142753902021374806873067970445597790833763634837891747086734677324034261781559790961789611570624373455309693537532542763525433423278715209320765467925327069874393089881847809325207826740391844017400769902485722620157923213786850905631129305007642433700454154228599350552681956653026912175103665371335904559308948535595283602061635196216795272785706944846818441714349338790757908737451833422374339962462976857649340129216103771079176387797801932039506332379206789792113)
              else
                (11750622825094913940621593871500419374093322864009779167463285178811386261740827634125491204814002632575287284195861452316192039954332738938495851352321668192472160458651641600649002667290180725714074195506316832438197125623551827471426184367115297388269719594170286058233024254536138054706210842142070053294451344054425988337073934929940635014372837695220138319331083045810426182229295104, 401829029545921180351317762349030935657993376871197437326420736698628771030049686266006404501803306278659043216316438941629588937301882027499561820903074505458117071038739488042578211386566953767876482965910034761241660626350388588855944467742736178332102112771285422995888815120927646711716326155227356047611591903974265229809733634874239265996787765443747199690572041419603764495987296119418993853562068918893472191085130831356529310771788106405660423404726643549753388322375104956246510189414820424368291107575351155513511848362764232586840377104219652064858895204987640503779402502662090846849604074258945116023168843612305555474539849338954174804387729207246202463589081269260845462579414052387709883594957981867629963342188887050899053421096258969605808332214469645037091922296928299500868786526684068122323460667440168333969028873978493977798356030651249699570093142359297263413818403668852533576278561896353165143545779017073378929180227329431159301626175216154605928942006755351937163087776883933386386988773483746363823466788287022336026515047729519615752957324329948701662558310180504679828347592942599669665097224224494157363872973355227450928659475709466341673920805856344612664646496957317138920204207579286088167166881493795298790967069470320083350787003834142913966165553447248423774510119668230263014183608069494124622962998070582896359359225151955787068925703177962098038405815139717652445126419725164438108911990447754267098037988155406726800839991721464002820903189124232980585892585068105558416685810194732366610516069898508151615573261095358487595118769064658434811248751267763346067899931298464006389033501202614051367985725908170598813437907401697946767743056604581607176361127749162042970780536959352425401444129339185651025721292949725244809755387358563008667040660420620500061603604935292377481757280116683187321000822343326352850743263007105376549811462413716002980423382061681061925846605683455629103847708890228320110636477147350335713001817949703901396031085445358830480783692113997840730512912952701526581308024247014838051622832584985453133334417201290321266791663494962196706860171801656406763400304686032271914445493774760931362712016863994676548037157018540127167595235936487214156607586515114026133000409252543383861929887121590261836570679836792551248359223487975768904474223151650723705637845907031410666574336510487421792747609865790831332708481154043752927960774864511174016768804637467128840413229842946629781820692123141490922236024906605033582681950313230605883663791609913449310094457961139239856153715054135848962733967319180291556959529790115224100575954569797134012036730821457971610845277572020172532242279602034706113242837038500913220195702359869736158567373705780298017525644298300657988328129466996722793408348919018904974138536679703113031875618468551035058218739918625043132059281391274238641834816765240328269718465079847594007878789577825252565150137659813422185710379862613230586045693313765819423165151965850359856980409132490900849474975169506068777126427304835114967516790014824049195679887203858754762462881793522201462140377014728255704179877967316591155895843097066454923208652777770157297460235911876552154699723845436359499123844043418720713624058226251065173639329495756137874901436845398691456715830785692805538438067349306843112964156237750218035180812021635273096555736133741362902734031630480217837307598852356979145459737329675657172780472439504737046939071496080209737731903973554631105151682540500995498347077436997126058631901906848849657838411155536900781705866110572797622809974438565330222649681535868279110079413042864575317357101153131479463754600331013118884711642194877153072720365505179513382405538700685609739505418944352788048957527592072604850599744589369314101636270455081846440259204870724641502443896305549906235710162701439245524213977447590732160394919470464440266456877434065045699836883309624385634502871174709856036657562367726628669718114151904493909574840146296229593523336707571226914957912470223296160864093764571431258052901217596297608645151220555706158757170511017100106186566058044859830167753228755255871260280219666586405205330550840875560073639278628841737491756835701103383060369063242836632106933591533217642183607981693778766656330194467762850939373289989855504115289735965108137916564012040419265217823205039540759484813150435499325907902429648945262496947883480628307030618008310963572153879382327552187227286568059070114283122984069694443749539802635582460891737654565402197760336543025269109391618934192268835273413427252603457370417667417098835464059369509917425519403845871639546827293249694200222353506912542874652782596189564454399019026689539069155482710587010346516935668928962415241151983274501665306067400303699693265642570297339384084323212174200584826957020080540856600367614418979536806148635136137563666534264951029646864466441621713045671229111042098715439743777555000630485103863569582887866694820763062879994262809543881437056044440458211756996656779963785301128589543690556668699558334577950371618042032006388735149598222020050773019323728137385130657770067920118719170555309074122482059298515965719808550890291091964972621)
      else
        if y<51 then
          if y<48 then
            if y<47 then
              (1448891001746831711256840818248601822447725200798027208361807383691463695613923819043318442733167102991846007307005911949831119969084141502827016252793742639944340966471835811267433850546414920015899413242087735015433155930890401278262246041698890587102874201282245267541606516149141445567454864886404255925119767733597761520154535502225742373127380554496225254862861179551744, 31964908256175918158889216773953722709017385967347896041585136855339096615761298370944970272083943088913209547408948314039395318004525969598246811410613739325458123949879884821276373295637984665706959091370238816110504100394587028204650076319680541173971088771177026473038718168714143751906502522297199179587429743693099846309694286529064504011930757492989029284057829211781434477418676731675171148406429977980684101424941558276504980298974731708298400807022464562087131309354708190692656408167321492310485578985247545633189223808024309181662641101763847214033080957061769191221738326385360518561359864711903993469280458306991653686137509621473497785180195742149049122345084511058683795589269078892160457447702788883953034338116563608562395863554388744784394619088093880911418280015752964694216180294861170030980462159651304894430400216083443598453777517222158531861164246629819429214130130086983841768656672306642524374296564245745349332760932228749123153439927276814503042961792559561025939604950702308662945471608144727819002348036089927796270089355215415335280672434669999923752990888828897033412135031698221400025464005413881660035100299743393003279833750358348621484229869177845884477890660031877249164781969129474832831188374774990922009731440253920755483196159320736927270029840557541710050456483258581335301310839234565907087512328068378282861660172282396366972165492725534187219773132542900423160673676136442915882356502214768533986135039481309570969391215771365583045728311191952261864495104587066386027903472506851520669545672226168591371724944731772437919346385150023561051076992760056810110115454176437898349141007113397953507426889081282412394150353507878455371811837636676580171654491586584106540163046615415698170325162246209798678614551976697354607633639279403963429857509288452373888601599885500226112899002222161975643543170483063195699978227944903432614816523339045942110405499730164372705388257459020875037695990660625846052993760160945628869066703655425936529681072411720090855207964714986157947027159324498530378988947346214017262030164087537527751323043507599476644438650838321494567467537337584465306535679246042077665886094836089578999040602743179245217812893851622925264791747519494258440626187352494827939170962384238009675056322171424088246235402916452982393756935096800174209880437667448883868454498277494473796196586238692929997718646089420574326565348640875890269427333143712576487025482418174471281795318743598321940319857856700492112039395395426684095011853792660630444387250279738638183320993070443742604323077599387294750009987810103163117257602565168592443338004666978583556049511146228900768688195247318636912524312171025410981388409896272100083134451459062995372827621916488643099890600074250216521960265994281872629214077504062268244352967596543473609163833952494227957447271608026729280562215562573185331611931868049180077158085589003490402088003331596362839317726375224216757420945130537582075830782748183312134555496504468196204276553113662291304245974716124214851937954631502557701694660332626437925074790654314320293049624776898484705727001789485902593512034289306885266992583346276890180548656668465058044080682448586414542195719608418869560694241224808580571946572956310215426958941568076481687106345715318910534347449124729181582627753827638395410336169310922360049027766259041399992563453658660998652796354011012830573694505991772568854715626172612722435956192635910448901003349950898108769820267543199670078721804742182785511998739762124940181907267241227809971396780685400734029150789552231171154148379488185235308209636397121622060811928280440094753690179859489701473118440216285061809276089559838863548836940127508907698261105480924273084073794573739144455568059714177746498478781833410449812394093267772230171024678121406164915493909741612918278663930351758900569255527878683773152108470580699543060519164541375420024028764275530175354711744021527771962985902970072078519348122545734509298272361204604502030818169188179954557653196724283856602017284595389482428695983207816155743705680966040403653707764479926031205452065815287334846823430466023698828240367484991751018234438899206131985615496468562391518231475019478862229802432197712625075774516325439966146091024152200327790440279029009429379055067065534766607853919623335682298427639347350131090727155439986768853568446207085216228531438051746513899116865813480861415844133433415037505419679289148579853454265161295023431258758501202095690156956513041425937494061067995332804409209100058481567343540737901974992110125491105893395631433377963053204747535731616830143228215504626987078609103533277059820507852909885364331279290421851571871470149740894645012176886872922352066383718247752053815552220969295999971252811680705152702213466258422532368758963719910425027949574161261753022946719976265737615180050378250882475711305503586867408001547283641023018633024181531913391095578144568058168468860852933052582356007939014537657289371782741)
            else
              (164719852577551239037019782318685615856869828156883756116215046584205591213760815918686048426456590436730532143575648237302413416334911150181594341925255872708199234478884952134335369236840034993893643075289392226347697931669989487366214342629001816098615539680207187083656964358822766563336989176474805573645246830449117594612917964313383083896918679247186427904, 439831587909968297598319243003514024774821552355429108900151597242567070130565933870537931200765821455475971642474729932104150670459412265033062817112759327022888956403449089950752985493345318318228368405013145312760753806710948930325007611051798141030740827679201636365868993806093055593218549558333422030660638879403574419914701032352598238490803095611819596515793749006640387164753663215233015074704741673947726599305839522518462627738581265789363889873922582104031084444216674310707376720202207357004361667687518440062432564521977458412676263281914511382165748464324262170755778137118346976299432215437810797763287996031046101094058694290332795218093994079464259159689962725429023932837921001813579028350579943119502524570309648398529317600982157679010406451212235690444089844604354509200718990958367182455347951092362029337598167134569291495776086847377298191573503595704196945240066871597175000646191438385033220274326731748242038087678346369848762650190485624292401044753524202840477739267088833065323409486880038168524113769781511568949726003411445617472821701898557737641612953362258922109552267368213932728855853316983856851893221626793052428407583557255287524621987602441474154093659514668327703639089984307506405020417997320434660149375728388157001280738282655424878918985362493447446203136506712795761290218381183362716042600193199256835516071969252025756345095210306166550357623929179200578602262364302682170351555280315483325401773939579391079749230660985908819336117293866327150654920325320511717282945064728255538648646087072749759087154591790377968399677212646543526289872875346622470363057833437051209622072238595485359217565377178893581798726968452301729742389160111990551835755863154818805876461091439893059476705191170255073045819884738604693893985520780629740563565236461939684157688935484251704794085763168277104132118724306571759856104266851340529984074706688382812720661893388570295497976599793826143866085205170885094069220870532820124831956822126691681037586297424386425605604133900485365930695724051132423290140206191419755404841300959899709606433080565631709242608642202696313172252759241743726496518797154752211329698166857535904889533215334541096008683789656351537203532153790197877320463747579383975855204464155070816708189277979588988941233109491645220676805701401314079304569123361780020770674859207422030369394947713248056063749642669698403464559087460966989608428011450008352662291352208638562514791952624794465816247766909103749068535582799251503367016165483235732993189650684554849160050220129317395657049612681644999050656721327350325610534825538620859131454092974098542711999293410323556605762003703160955958900449677788348045762128883537630977218202880147518051448892200894481879779169050355913451792128617265674067728657856385345010799029984952635798206102223986992534346171536424149779879448306912503381846533139153101914231224526777514972351002363754496507905516861229720535851105969457896001409149239825195790222412686420967254573156817433882143752987404361611791863093497919995003077646918581153073311888997660246890613711532401318096504950141034726168442086167899440465723958921373995049110066355765071544989257862641891000999730921652400272068351750057183487699865578314929321989734940695819331589923015929694344416504145046099418958246725324775164177877132842373418117126214847833815050698220746307607181339077787670647417572208099232120995590878504914728801332424526760407084567293781121660669219428888611708168592561068831148244078128123138161804574425837288738843637277927626889490781533430019751532164788558519159670636973812819190834559925430396855025786334455148651502282301323155215340774246282195707953680880107000324832198521513202594510076897130510677773443707617727361363741508761471469315639952631030153519905123508391374314004111223871188747208798041332027205244024990518496232203245427776656183400750211449663994784870879448003161501825345085680477564880533765168183314541192812318125847407344102622536834378784905147025299735868316081670357900940697647137627343617209335035568197767996588610030176815986700178162726263229508921117868426903460447963974362832925957785437187456302358667729134747081087240108236346040976088389460483387854363954532724795571955013525045792506737843355298926014034814566050774090973286939686831829400496635277080658269421288885523655797220651952072430808059492493656275305535429066935214065148948012073383391169887868357303763122845318238568091952177953452414699088473243912309364043442133977119480975716753408338745232144197253899393770729052733097418832685657021451740419070526821767365405985302780694834902305322)
          else
            if y<49 then
              (18726479614169442315281672358060966724186482894248819135357930304170668799612391404071963923332121521702143885661400495839981734645920243601919180357286735825005268177041936732307576192102730006540140261766515721850530817736827499505662668166806664961590052018551790773114312348620977320615231676785266378119293539718247406146932239555723459336339456, 8965733429402496896713530106415955312148361625129101836308961283228356013827239933812291490423374693924794146975964980673643870858076258668064961326307133308938307291825857495334755016736414638066954609884698542011969114039808465377650419903880140624558194434458230619211822433573245303305668655385402798525013501553689987836460713484397186816233720508507767569569087433344224118492006127117782436474334827018616032553366056478970144707213864250747858147356021717236868974829735515722536794925621030512807661338511102207161190973172386411284412071949043828952435818947288726787016970051204113604101734235261583643604293434243902173053428603596436174518082935597903672836148647805558277559883804057057169810279440773797697700185444322258072192026290889652906490192233281626639281147435509593247007368968324007002161879168471129197649526493678599788814378744830469435430775700101364411692393925490804787798399885534241858558495096073033674143338713675057619455599718061664586142639997261263624389996126244724305339371014792031579668399573212532712546042040065374310010923519382752657261550884859420450384764115687183158170861098488725177652970712811857955773709094800300663892159562728660859585565069579088066720918867642458498983906101828050578713240906564419131519436854831277694961339289739629811162602025086570975096352408066607267633177133570582349283732029502155276072211459738406861970269646318898394274852757715145907541474671915543701440480686804352756189001335242362363536401629436009694640712326948127064962063279173624056362368055367727485844654075949564156532507420426896475905297898037736832213480770649002097326438457524129179783775126221086701118868820160993864827407504278668755319036633411637953469095130682613410940800935001440579545782061968835041340323955270341384575032989861193433227080614308847568855478049669695368508653993632792198602799666009928443067637440001958347576634697946184439862285531630984145260594819044025874818326384257904649598526165078900943706097779542886812796451795201471131919936944590857513944362878077930701707259608502721170678537813223366706553062498820004303600500556331391559820543586931014444423571797041028925376728908374423856629683133299049521747797995609531943104693212069381908260709328826117224665868133828598644465242972388002301075783710440919990298154098207447896196234239398555297527086596498890629496989570038236969369707852242067353537495313209530354476986230328806013317223398640404296171040423817774312160375495366171792479595600413440754759541372038714857921455641063609374772971646474830401480891887865167354845971496303265468006797573585811295987777119500039621086796167708632993023824302653513923555064432604296159442407479642751193413228133939750368543576245977253383767703107150870230421534045264228639962215064099618716916724074120993770951110666861123744403654490021535555640787912087406470026462875037467886599228875956571338341007290226386521195580257161956081981592488601501433091646892800839366941159894205252381999469253333938285199720480909354756166497514231524661166142077175523097256935644460338578866896512556117378887089409739265285459382873889180407457627332309869932266889071987396324045986558453016999782586230904363884042586260013402539265463771244101205041703814862460026692959768543533300356566171374253649412551781627453708215400789278932602889651711472777927718133323862752251318836789874647713404929818293446842150683039318776800902811196519419282246757709001630628545584205008109056697932782241177381545925056962223250391496880832315360083985401326502787568098626103474092946169463586972223464261795465765063152494410743981028618038956263361509931039315320557789755099121829300052201459648211764350725948235023792796748128916358095007157703679070572541226293118977443548252736523913026681403382913812535562744923132818461052781710775452813609865008338075815789620092038520389371256257552333956798609142773870892922425895791783735439238941549319633028322534888088498834399145831522216941372676603405507703787682637909520050790599506990460562168644454679846054087176513822477887377967893880948674082476057267815707560150377567327506293846556409538367765778704827921349178881482387622316872957736579081800163255326133880159569037038418897624320625337674888035456877638380086276318598700116900738135395546596594215304957432240738263049773642103550584860368510333398856946797140810062205438886055485262712770187576501942938816358082336427316182322)
            else
              if y<50 then
                (2073318287779591478059207532107495052165276654574887683003254973145255198757368169139716971349504796732742459515050143704848707991813394575540169149694834792165835125340079687826100430594080991671799137118445138354594755700244454469325388385987931377711184060156436441101426410026437507500770481478222731968109454627553278634666973724672, 17090659733204723318763043997972807654240083398904777682268116914132683030302299967866163934473294784094453178686890705093649745444782636965615125478486951131093156245681169940690555237453542655895939660195413781225875977053521237575736647178380780597850543466596247377795225156092087130967997179798173433602284246604498024223851558189529758945020276128248696274370744003916691887213917117421408103523244748345678182400424146520662261404645064440951300870470712813485890655895051063324399451011199143709925321203688078163574908198147528531674726272122801754482256928687980510799309583734530358381462513001953884895214002003200090189260647017442523763622815533261138692323092754333773057367980777699308861634445529443347159535534631396885415704201767361808611545762154403140732716833682188767506643845908173921970306098448572924046677476374896216597866199521486195074179123375119290339418422419977603869499874315702327715312692140295038639852038685233359390910041877691433437857891446751567471008961709515557656759564380875700798270147042451091027774926537269298827458334431226978064077703691490734248308071543109698333988714330176483190528204406739739062300917928029001310397697571120320923881739589625308119269351187248536999514165852680103117839148712659975110741955772821988604386382406482205944009740413194033243125861312942292373596654194067777439643109726259289650606359236204454537266968866452308543600663720544495600870400556032984020174726071118660764163044143920697922079640211656278523492807302082555592097032179333056947846163112715834216293821113571151129917996761617806032060028085260418108107139301554800200696148200649862776587060538805897412065007919419272891303316985082950052936534986383082148158513325625609370187970817023416331478071468872209280936188406594489608886851565694793875791451359231524697809556817269448832579997177009422931155102890041417199053600997356461892586217529901461454248100711787862022612507539273068892446722103128118756423034455542056264248185128911090146530147628237874093302056707893831804764758875479247940979873732869037637033020813860808571607635537117882048881888001460363293503475608623205764366014209433393898671808339138650462769215467915297893528056147460572604910603714473693305249257011853641237383874200202357402610240655387526939569441409744253492467235872472406348662169809035700139951386093746876344849964874206251519968250491855978568037568563099860756617319211144891419002573906991802855795133258760465337378156288513241060955156931920477263360109936953083350799233720004483429302030534723213449370524391074239167407794828932985132427007068969801496117599179104290821985277289561553622862417915560384536451393325844297687972324853601966303272248201017206786946875125329841355389572386257682625297923495998684957365868509378302945025212863234622476450870497543992622606423935582213382031922887302999428690448225436553620215288007776318408999137012011521025772151129987870932160510097321510217889516151281672941185968668396237748554079607843065208001105570456731476739889286792478430386263161842347743122646553406462242175385961986874226645261864421558565767100733011359927584519852462442998937648641240311101727622700143752756909694630314462543167641184727020929014864568995000463881682845937325772489474954344791394429990230773246897443139437851549409854836310705877271679410770137647802416725576112971390456492375053838772866513732021909696935223125275139694470307762666565940987489399365981102677600151036651032079081826620067429645547032134926078544052984498982560518238752254700351389962681510036660083748007979668708573917032453448551335379883108672058606516264193860249996817309520705368433117050512696951959366707363543515120518456205873329335419095794806230428995546566267159088040114268061210811578319558318983992663023645844537618601209741223671457554116080079557349892099047300672434624262608837562747070291801243792615693423890485932773328998637160214471866943024250801819635325812788314294267703839946534561732862648636970144276089675381076236349429301250775536965366458916439594457880434884205950908435706133115913018306564841954552987690716012688204212550)
              else
                (222960041710137086136344986349723234426762250700245692528026141590818009899521933932550711705357470041480782646535975329234739199503879148954761693994155676563329742367482898008399273365487298852418965319329397912227379601034081219088661725673019214845115576480852339790891430909673979793561919950857091403532259760815996928, 1048391098518712177480425692590083635188445172438501297681319189468633773714548557926025036483511920923481497313131798042307732211941296075329316163784002446285308483736768707317126377139389570458538494106556844397381052073052207181621358171425124407251919446389674326829643358125309327735038534413367990438114123857251351183935568175329878818583978140646844427760541535943652080650042339877585134632822344696934412141081569109648376132954223974960487520166484017073353371891443619517386307007295712921347380430522031219726717114550488637084438881121814459965647608741404602849499508265572943810907315359019986122184507840032143238283939488658969665210412749406533999964277946492216807415900219612513083605525350713956961305647854470909171130745766470145222218231234786773503114487194011414307324514166998923363540035694432748858151973493712566008615209602338485172356253663125249707265282495149761359345767021456645944210030300829623552115990471840255188861147179506602345132023273194418859304346073411329237777536361328985227071859033298855043988405968581036508539781949287347576237825333495835684435076689645510011891790417546598492225591944411594905044958856622736574284902667126878540110409815789511748339165157411765765870770852177208066314435940089630659437232821915678290113328239266452885569229714508241261774909280272592378166432068445468445758270689514979640804783018346929785475591380829232829840707443114019804867949499370824920680626976157539512051361203151525982894710545434692862488346403109371413486079847000686422515829727781912372753266243032228259413358619791896997308225888157213580384493127957841109547053927199606506121641411939767221990509946738716094567519870286001220109432124667064907364881898409592000597729338783764105846401169510396734771863115050880792007170911052647381459737386618548293720318747256407567113328006787190228500422126216923586041169922580128206395667342001716219927807603879852450890141464136077049640532972194361016443254932614241729258114520442093582518614601153826229665297982436024371268600298586822518143778835013663184667111501333471112267882902953474462017146999264863356013868928868844408942746376657299114961051903507601078832701910285139322666858069948815367689288510226236180373715334996058430840221904006686079216805338909553841563514923956242322056945524045761121396238440337667102657523142475988230520608273888379333698547461374645805315986031269768918582422832134309190303110219340567463552113562562710398025464194344854077700831408716445826348950016011954736686707095657568437091350276858651975234294114316430860476897207870521931946326494812407782084759495382305270372436769437787700901416730612366607460354864747338049760808633074881085990421849135439548396663282611508247843839344015677415006303018798742666919699821059871732649857338347988649120337506372566019135880083284655698945666281224472795301509626195733503032121975953039786486665259056737886787073366191252103048468453156250551598049441042280433511590620883367336993385618463571490886971862027590349279669422243540323966419920474992390718082878789796021232091283496428619251030740095415273391166193439348618140338412696584195906142522968503992288795659150996286074768880753789299435009038255968567151311525561900793223786590337880886189167471003278680684089599823854611330472512212025325446318692420319547575107061534543591498887326847233042295198765445655232856929301011066672407500118771023501932684316269722279593853672803750377189212540050278580652351579017644743566564363634841959545106702606273732645934606507038624658166846554332545926376717288246183071113800811625271665262396163658474123601602009287318968906122268927104248260539013857571425901539675705732385131090608096414520331598854210366868468202822803121546224112852032255670053349065339409346828747034957186705132015090412418437957496234764206211099038516371889019003251584858537179829533195967429631067727905540514526712608670675062048477360851552120085213739873439962550515868)
        else
          if y<53 then
            if y<52 then
              (23190391684684903676535142144854433588614483801405374583508781002768083256383703060677292096104546014775182092094858489799254834282198278324695403372490381449132957438290158008880867900158579669326882330732502799365649114512022799887870816805528295587554699270053141944298136621953616952784350181477006129758208, 3294208605956447745662693179742556901475506432873183629344734186048721328863906679172523960862308639549111486136557443456596475611922752780454115364106483985527354387637703861446443738516947025654376763284933957644579464292151565711279317213614663279206735235825013307660245716385070551152596765697467105516160165130171560566202808164973200880035569570718845361203272465550476527433601619553920216495257522140918199006730673961533317452947866518248845619073858099916030011146258555630047318804254356963456877706453728603613487037357086149752025953007848635773880476301046389549952250547754321917534368288275604911504190528384839964185642034066002410352791046279811931588594909257632812794852618178839072262025148475071738068541473420832864817110906684300378252581100160252418549320310859804953989922972382706253456519953489198539985782978519637179013555877363767512730051461856800164551432015927204461654069086085611090242856542923232779730766241236702731385889495586678212308127421874696474560914066271835348074511439878526634818908960688266824940891864124221810281378006408677409509375566577156048551207780020197262954911089471308956185902804159975310704548778248866385338970435034773377290213536429897461979349582904107263117975346740538615893287463881133265036470486730897471132024788939097942357551323335881052235823611671979181627638151124217742757253004471159421588212910051242599831980296769664326806313310356988674078276578481375353275033738856106061857059759245691449123814987810186565257165281540652347125221382052028169939796150908685755949505457067417599453620389781072174900925735336869888154548938306800081788913104856354749392548130964788004009916350415368158779304155944930374457807786734429969281433365724720234985913234756633613658277141809069468315807721224010818757337214682271598878153433351965633261713732799084393457990345378191729469786712250452784135542225888509928309900775562269477633170991651782337389795816344438012395950099803420300312139512053265512988533867976893854016623887541804563457951343863489795315671467747772791586044481156409152185322254648783011527952225163080664386227897864372648599218854831254540707563419602273767398764193708099351872455424869078623596823869522561786205866880487049636400681786445189794359799544807911864143909796090617011593473843392053735447697188054909428635919523764828081244502626039752362267255807890415584852056523339300532907707877576101336928735596243773849615882053987995818146464169445109063123711030667932812973286978523043688199027842347054689744578187787727042852516252228332546127882972811023390893073346204309293325072299067266230949710952489987999748311573021060499923369527067697377435391025154240113072447072509345745906135833129657878352762535853703703394937830502127231622277526081727261713842348697366210535311654242229973272064121361298261198268732656592683429426972472006194986181466040205720693808007210819916997567585548568278093503151855756293392736713822452010887698206578182817875459413332821858477448705928662302805891948273116854660569662311314410552463716347415466131428203174145938709134315064564516496827827796734205094649406554045455374753967569371371189842413997113088428312811360096188225357266027397045569996320434847158237390323380828383083293931735420211685584962603836356136741731105383155522160462841989691780548274772432465771197801511639523342758032731599057830141245909708012162356453898642134623966903852992353216708870759269769499209871346622896839401823009346115043445732452068941714062553044694440640545015102365500222142040948402994131755219244105909345255202068250931671562356252568464025273316422205634589941405515657626547108593368800686805654479)
            else
              (2963441084034505277439480578920932865837351690021506548710385139533505243570714481510574273923519835725687058680647568961704353044879366104560051908883779707652766793085516941559665229304871304166288287668448661055318415599790906517041426076523005643533401894761142763228726165044062604168244625408, 34449742019659143557311729781666508032108584874391205583612527834170751736959874536532588644022515985345061262898650518926835150937843467415350892619627204354249051497038758118716923948260748980081735460613093077432091518966675045059854667235071557179668231837625863671328778500812269644434277082202193614714796816758079995345699231869182290403662193377750846041494830742405638064528468225155988286917238844637612077030373334303914874628882414378294198655442899958367753109577073398527705324881484363882345768043894261756156795857622247666054961951456178230760901484708822901017401052369040981716068722553576928798235523576593957342780988509390743469811998271978237953666105950205389709478912356862944239915314850318901607121212762031173774112721967432704409092809076903888788488587158985479352806406808841929623765536372955671502319706406282972795552573997941255953947794201529744836783747148779220749657793945166000408249420276526966376129281111842659195630019603151664358534509665843066344120457756547378959167041073193767753312512815520472064111837136942519688312015866575153793418291872821361228605600795623627322133548979620386610679058793885148930817924523228721782717018759120155613677514653377487956153778189689886147239090868447732669624051336837902361707058648522218543735003294827858956622389273608979669955057215703554258952309025194976753894776813992170423050230450182281960405019469959169595129334259465803018588983355944440613251361617737641013711983089600903022197854784803098243281447627628066113520059847384572991619939872530729991334015520252899407164074706860425167033730563592322745462073532958706004708417432374499883127694164118664332516857492886821951948440004940347174378837128254081902485442513061859025567842939630235434152723807703475387865349189087165468981297584154484442317146437004301064657566196486922419118660231218850800963561066925330113410269628384404910327043417436670270081015339700839447959607977838525194794431369488373724709683871025143164718425171164695026262953358821914857194433968306034136387136640665974982443713331551566118653389679687379759880993159730097100439208990401008417210532756141566825413581618187685314807618499766538307353722689846796116625729210191960838398026181612375349770230312585839452294287660590924803304834956151899797182308632551641367283989790470248182654992539579658796212215745806842455028580562137616555805827912880874782275118218367041857823047077128828276724436653086741225046755072754810768568228909348507883015613152624858199071723085437783757993110385820998453975280690654331987910436473654901621360219592187673345254318734648947160460707066498159201506730810214865315470989628715917354002973320663822284401841385776513739097803340080811237550747830972105148327467713542820929990112691375928110281187549160310383943731115150528407890683194614203747782487973871635259108506860043874835465324587385188724310306365519296627950372554258990315636185978685672007844626228883604840640587533590333849975332097556829891384415466347478410998912246198458592168289154726718461883084077653859624043817169129351259182779396038769245652741403023154445149737558119938180415988150765156895856171221309264434644101026555997109289533183802931315233140706827323293498119418870319616779108596356893266563978102783898890897176813283975705829511586563191076515194983214498538612948568361069832933052461698593580514369728525431497226949188323862677590846168112919694357325519598977522600862070591412341655255853688438852335727328436769821262793025685200120289961171)
          else
            if y<54 then
              (318171335430583599359033701128445957154428149384420634449042453547982521864484243432177216359495296740293886005343946988212943219272060124557653176362035059062088860312786976278517887431260807851120130906046146988333015323054335807543635730290340924401591996760581813471669334801645568, 1734906398600014946294854654989045220678485863930479004544919077257339795902610653680755874322941821949553388986723998065948649350168657601759926704452767304615052445340546104201350392201447647424776429904692828256171224587109045093382979787618427746545450928398307063183994647456246926433969985857570472028002190087768521459849288647467930412386995402835121666066473024706183499230241106238890110229414926127239811318647449562930913681701299861508111249988873034524348390495595505596555533637314239233184101206561040079165067234574853573736720615744325616931519080082168752016608913396656349550792276324638492570167883570893636256808365734875032592308992784924996075807867662406331877072160259545105165102419623855240502385193166559347508268013808138488502090194057923459310571722929195727227248156269529238839748076236170176979839595804524495587607965984584847437607636597256625081712465972566578131819114087502529552472619246195143158592336459962597511645668227895697614432245752128935024948643733094471033192777947109517522898364346216742882746482290245999624551416852968525338236970387000625175297532083329761935302754317797669752912183153657658168212424540428747899446283729250885987103270060842432500720301652144710608948823758094104890537122015651451834484816270826320355618014811164896283109862921332752072147944644790857337863414319667824183809830117464901653910291780455559823604504296554322009478164640875011683265399803872888557455368524166686346408229119821357448435961999027466066899412546002472020437379631741135188477225615705848669654385535568861719018115346324260687079795908355722006777806515851664267379433331898254126752130677277619720234107395811153161987259017521460735895222017915219880135323545808961920087188277361543007315434872143950367731913575539852819118984108788839389817525917394991836465376163660084655025557519935608797569239336612665196691728034454592714296225796184819597514395042848032901767990235044928074712447116465495332763251043679891315530684371284780179406410706161346357128152469292103670489131665312632204431620780635847448646040866823560244039787058828905300809539994813942821620832814753272055520031048526060359190058975098289803298998586821514873302266916135512456341515830878364651931118791018324384958671354693019301117728789649306761666368166374466301101506047412185583343720166771427830588417521822126603330817870454284998544240204751020410962039467813846328523609514150845033383848806931572952405722152129321165678139061181196897152910427721941825086786693258445156834329513438071818977271928263070432760571513514526161971162318988176041942712247265765093679992638361653089080681024277787753552447394474331128072357582636744485255773668437519686053221883718040968288886115813561682856086483496136604885866810981096696686082706957290995997717926769630869594232046882581916196985069703289843074868080427618688467987600597054102149195483382165055320166283547636859969204871145529158956402132614291888261756810003997418742495993970232689301277694141414307992673026423245283928280995746055886511711116910156036131936401996107415782352666851448494422658785069451925062831337001692606132657239496697800821782607227360146888459547486270788015925598178695319240165309819042691647494287903091)
            else
              if y<55 then
                (35115305927612737552703676437374939154951269646410415329051817851075380138814246370371981445085465577033317089931785274449845238367309560658925262706194083154106585300389673828196656552583965949099223823250674941748517355061202611300949479987286475024929828719922755403776, 2038024279959620596920614114697097614193265002495521050321448602572421994593037546065285393903723603023261499642408392801863975080824762736059116581676447623949425983950009078642482564567965922462951602288200683191488424184387718380774945632532523796862417111022048015634175390702995059673724436222148906237260837007481580984533898068361076594037120579441469841947634068557648165453395377796615678897622785116234835039754587408498924766835258729686275894818516373585417279568348636538031704377477086729444044943856857382967006317720413615547444124885807930006900620950722660623004146721954670261701941225005951648345832242842594543997122417271944761701655650723800545235937239431400498763412548004892490892915507768182027699071119325608006295554351871176579312345618721058739408446572302110149869401395029309123245418000222470154442855630196901302241252710605660554284975903357101913614243143658462273364167263125182932738205260586737001146806911418206222638777505824994512451469057044354790176087491053612373055970178953562772031442791402324927544881568320746124861399759009206056127025643379838455991898550220157075102622788022565151690336669303417617696715040892860085306785231122482487807505732779427942798099940373231077046528157362123707326118005577861565437585532635371376576843802539746775079722851382335911172628279117336043361842548795987347230142241755272422122551898193217887955333630020298640421509752122580271070381703470587245602985217750755048110375632229977423071633491391426061208307804489681348242118844984387814277841379337710835821271013277673613310198691078494894348153406702796676456607262246496208695798047628695941194845480975583397093022740285613209138680743792723710892500811728649329966218213050148097838686503629972024971057483212619079639246061941809937527928324569225283146461098789684860204498786928365816774964540368988314906309137771132886536729704717848797220984257020730809020590539296036351571942933175680783893721246950638440954582901193115797915147787709834413723792524914919976180295959864166808711803496587949351935246685161858838812466446998340199092997860331947707172059208971325805539193499393901197550685268458272849089558183271625332419900787728209855557340874593948769050067878420249330917960916467287813648636433433189650835377826676142010144792310636083159101107464085048439004941311884998219603989008133258406070187176388178864639832039403201762902080211085598803055117985590625717305433550509770509769600106666378643662403884933635852380637911455932205846643584917588157882396713404197513713609225417772117010067377084238194572832845440380874131836514186574974435289915984927420117941641735990116493239633736317850691813374796932509469121767507505999873877985766383821966785095765271265585610181748177015113121491746241469958416032098820270881582376391288407176198252938164915068981049071079947411919508668552305519972898122217948936997028171426604445267693265064552317814258429348677421266737643276273315825773971711836957636123566159211522812181552630569382684038753383794380831316453967686102573153564335863073399553581685)
              else
                (3990271550213086540695964369278229535383915911286502030810604456940891261099464272512910170028055869272121915679169872879384461052231137920873159018209304403248938045074771275355025082254834263408302262974756555874357454261803718341118057459309321747517800448, 60766971780336555108394385879019664198690541181938427456647342791016688599117900243608489756805429022954555857290024127608688509071226868360037005230495155380289298522079714906158760919154870386320584669913125449697805958398311145522352961878665507014075908043372011518098841694489333863104602481238654112582168993415612662839036378582756826014725876742407671605228548285572142198344300810684800230802676559214042036320363755764633992389596649729342943787210949401074528492104074206818188253198270560992209731597950940501019277461176016050395485126667941164026241207661842908453139582916573694247830793581847656117945895443861312024860017868768683843333105162805985876058360703273128244122285026899184773394809238457585472713114591378584671921624078301414140276321948215767951597424336981982011947733365435005703700596146998375053461400363435022243608760477889304349707917285381882714001361899361528450540735061465216222711293569189295886347077292226731107541760290323731947605901235486310057330461329570950981805505250785970202188337107291009939572105569782549681856126648067551497038662442399211163650552256865489173442939344754923366750500835317272248678882947857285953249371207504421725063562468672499854245585378448652298047454850532883387580088590352690477742873699112008138616321850984763828073402382616191785677371526245140024619640569670304596023591108906166718369646744949861745959323135805957685512432486398999512889402945574036489682733423331293212460401896967345588256483578259812447748672401714984941847589000832528347095181989375907665568568766154079730202596889157724843331345400108352471393810332347457509359597787813971240018103046124938453891473925680785071197734450020718503398172006374382608219112775333240940441197157109004754820760908936155522062939296161433193719730115712530969613766045283516078120818321564031880013117436810483349388957003120481855465143092579455403015870208546141902621897672264833487050925750758758633579748358795446561619165874423948478551906984396871759994763535931339189852714246080548005692391381958337325277206246503515248537722097839383801645733444766850785096102195936547715610211061978667894784411601208697644202447838730186638939904655289535522006560384700021964146407660649152522495689719206888752049503581962774193312535252827983617771849863767392068625819676804110370381857943265832965634323719930335727667564485845868096776721748672475813089408090659704117038642941877716839892112447290281351618446064290217728082897667284299021072473492353085031855846300617238381530793897517967249005760304239824558371262085244125843798422249936167969944537373285996186378096257499150134681566700001301976600126914935424890139783767539250040492293966348651886927679466646663653517724821792921227991334101189054409953103952513922081592731689301476719179436642385293)
    else
      if y<65 then
        if y<60 then
          if y<58 then
            if y<57 then
              (371704805820279173033296452157114390723790074267765812286174182231478652439886742250791826157735370096417688494255852893401273757907151449401292942167022852543136810586978234520168721684415492316076568762963470438451837180756393032688464000712704, 15803922083345711506766345618087208256947566665947366842223393126901553886305032239014552153032105159076521690530819009162437403492757251794516457332183508769528636465200841920303341203277198935163950635089648541724887878766062277905711929250764434506227356653151575890964347508669192907000254464940007373510516969210809772367668226321583781543312367813987489912857889169533032074948313556450376177441455604393487110938899942700492620456085024540372900435764799230609271873424610070964437438917790144109466809319618544959050570526250286021357846692940012703643944451744400950017313299731616611012056380937375152606956975964789784053005864673529221919399978852680521919212737081604186999511925880266984260631801178366434492559963340025350049489721047077991521754886158894070652677362473272535540949965294538535391345800934989226375792671397898142790208088711316698047665525913638330858557892071178551128652200673816097882650108020624518394150593140752812340158516302530285744837698731040042026533395954442161050109866130403112054954764654146447912979351194637883764330625832860785798395525210090150417867129353866263920940282459754455920930009104471190378832008261063694117538649040133908817489631640392481472835007789652623583880046438561483678102053545188602919848843389741285762689776771918086408888976098470651563372702837786143334246846730734018802050804946290115987896419754190503139429107137128494357640829796038560629756704265818749825748698154821884868688995583278825071290072267897005303285070749600924597969461678393571741383626589636660156949602488071715702152857592793306984654267875663776878294573269917338833223737696329409285642042818091516499249384414505521238119021590450760973285288525778567814463885692561423019428965099493699147701060540274453608284159370867350025133620143651804933922885121550168110146327365397511914767109686473793839958499560780481082416025468042268376415358282275395507242150438148943312519320514416390157356331660695267443560197328895764379293449925281768384253396466270944305832844707179090930731033441078003626364445176168738186650452360745964192018364235626213560017295819367745667997390411255920986474187442163266608605170705590515732162096996552447873061968350473017863605079364091104699970566830505302449331945360993696328696513284823996670871408678573572166529789965451088730221167311416782165331406142282013131316823320646388284277367325463729620240208695654257230254780554755690254773792758637113606828665172796291983235289591373200637052875177150089641103174013209732425501373208480562371513221008843194727439698057531713579976392071226329978958250932873292615521953730609062490877489136074135557755979246236518430)
            else
              (49996280738677556497065754981247063993164169389177335246582989655029757467832999107458477481503917994522388558428089757444087335590118169102507445046294175956240844436535169663176083415755732100582332475337590313241854517480595783680, 6562193773045301875324030378738106726036085298566620485470623930481092478903361768350232542234556652886291861592835220597803806876733231858630705682228279624084531653284688380267382380336500295491885769768749327064363289155376930971344092634032187526279789093986468563985319031537645348515361021017215090605666666174325464048424857410217551191392128110141388665673237776722382523668602249790059331568255320340973379826307142277589504178757559665179184230151993356228702557397534865740260428550344436195628816645026279496382709152148352632325118274367306344630625789320120288335485549337682266400001946205695007803664144550971488116240993054425195545151415257888612725725875887324159732350099809328898643966327891279497439971906653123226968337483402828268386033970622234135816712269534206691502222954119079981575943093738805040829534203960033980256784901816357695526505926091741785110681173919046175398007248997287314153212834616351326622547393234627008987057880506047898820170300647472995155664165414431700138332305780622181494551065686219829881613151692345546777832828538488062605860125471669176997923327104655258471351585586211089058783660570886347590352186975409776044031504919526386956164823711063171390685069519608603075700554314659058647259794686502820499926907644757973148959265140811121960048043960572867742717638250442310165060230308934014594435315599780868215147524245169367149734716625421002839807569028932351582511512670664267690366317084516106810071495486779543217867466712048397719358329703664261720513154967478527362830104573108824225420339140023713355870847435432052094971770603621664836956005041139609951605758727384639710266211981376267582747478123547770387639396797925392834720648264246274807392601564000153051766807728350816756029403933103613942248306286426266948296346298859354215507576186958204908742040805910689333949268268501030774560801649487295316709572446591696557943221221291774333926435444717264112632713029822418219934928033479408722158741651212197054841218037444842546056119147999083566068175574026393164692001199771625380302562057429368896257292059814145606117847826839785631208801066615158365848979398786654123677971407093439270754803567811684671428176469675859544621694953887573766061921986932060101010342963055449924942487347773293242275026799910855826914360074396120436212155876834331628489732222343831975377254359914307757852401635178310153021485145807741191497776700373526019986098210279)
          else
            if y<59 then
              (5507418182031632626557730698771748006628945791492032750303449177857555094177804334417865247040099255804202914015946068772283503024472441970199110335468640961394574652774189882991566213213723560260866346840963722953883648, 264164290750026232742115889757274250073131244459998624440548566011650869022636621971430011459749568050277944994339354348451904255072341918388430911749023864086818120102005058815800495410730706394724752591521986010439696336534332147636176459854553675498530212324518156053691757920653369990520631833488772518410408592970250070676927952987170716028020043370802664489029830731854006159456263890762772331885493416099341133323779572186176007000731222419034424485118145864512243809375368788823627772036284360650737943472409878409588689343656840417755682557105629948412888234048938278679514788665235313431525812638565651488464721142644428818420474659102641885431627392790005235620608051121502454698258285403326763430534597115658004312798409818826880928263560187897974703223701408325986292539145599329919891804952623350476386737327885461885642511655909148614070315252385014700932170123844150081875355944652790976375335933696190390514390840894647351154112973444016753042253526593381322193616452745063762795824274021162636463724404001109317666952032476277099585801676244074342044806648402928061721288731539126030152179861997766327605186634420553489097494837339388778215456289403620861210549281206627495449513305186304705308970344067529598689521130802890752710495283329533036787938823731601657921866404268565085836545772520893502556785306771699710071491383190747191904076889798970193930237364017443290446890376515791982844894849296627820919891512667370063992176357990228246801193603557395247291609068564531491576899981280133452870097398818425932666546058599495387851305086147655843258897939574607149217618341689654305278648420500205309369567733077109026021729615790812781553911186493062262569629487562102343323623525840504232792374914323957003865345162597650308817091688447873471155542028841168977602005737430902842084695480379839449482081880278692523146010280293998419445744119964282185668239841940591482645770987652225895815734898268863317395078407678830966202565444846051040085922718566234292923242742180692005044396911092756455140234139000388094650065589896976534912066492831865884756568461143978395991550450870640447133474295167739275503063561749250134081878989758637715723681207062173577590143168839461277858966665929633517070285072237455571716664556615358739172208886148675643794790584934981733275)
            else
              (505412606185077826578525481127210547381770195711377752179544697799970264719461741499739159545114536310041038245012976629382662156879697975273401110841801416162559065100909190492289536256687454228358926434304, 37186202815430224917226383104283851480040648064217461339826430722029435147471842960957785434428510649468155373438268920565021360163235312049357972936421703289688963591799442440243905322050175833194102461564472478911622839471682687427508405777664230834895977162567457347210445427841647699407980072462033214104211775822710458037893382528647036999033900320970459063611968681594088648097167790673317869772916036840153313940034176288203882976760600915279707035205084875014016389972355121568142921498487572870863591689162088381048866472685931881616007064505770960495822615052996604643308701592477027491357229315157413394885237567333494527934142051673797864177130729875596486146297815658089523682918622419393584344579324912765971365701758696996773563063077473630145028751440392659813355243098257633635286583117881760669352328467643818909632594127922230031013798628898227470429961592046788250006120730167114918448355363861434719949923037547555814745737434971106705775569740469291680688247047233980281339844394943608567527889123676527249673610682285447331271346401857336769104007619766529594117099070672543771492435604346386509237358819687347295031411824370836394218789712947861397125111060970042164289813237758686007687054009997096410526193337210097704160953123156596882394212144305247420789474484694113693357366363071293873142658129007705030757273720674889035770211336861840872762705107057744471915471074686456076121003225831678736841408271706124502045842056101536239799897500655523133071647018176178393025709413517892302766360040104306594127386011830666135216406157437625230801997093161318551618491838837559967417862007443745258912498444795688390263920743640349773102232919279521488343433191710408290332603276087592478884784216333233044924738650751887050959804718184371259164946178540959659029810211362000873427007597048499493419365732432149145977436786882474900547352635446461115763424532608096231119724332145327852671503192672220877560455725477811694547719589305757061016186732811737310866838060920112710087139064734508738607853944194680307062831039)
        else
          if y<62 then
            if y<61 then
              (66583642172119878453559632045050149875231281272049928740434824260610512171643751134502689975285532566977994383020314121729654659889833709467181861861528888802010038090945001147644480040453406720, 1164651891182792397020329764117600327116222805895131316047291867218032510641207111132444201776374349211889095147045979549361540762236617149339722699444881319020900671133340811035340471417945380866932912340144813459484419241528450850309322685292086955655827052220574640355261254450870843846251222341371120188468670604979020854634271488634732040400845236360948442117222203428754963142196068360846574698185422985641333443508879139122428434442068523914288944217215173305606595327980154108483832658182663812590668901865795101165689042811763541193121110359548578716388539658137848994447709645685193707146938997121821601335617867633106211452389968982397337911043970032609423961441684898697105517585169059676928971992283579803538402150861234360304275890785088658697657123386596788657427980759149429574591126164981472276463404300498028669744332616719664859962009015154057363797463025443742204409543645611008678363345559788253671851769475238165966086728513037145625755626341745038058285795455018850351015827743811902449156996744414440796736513904335265677512670872742778447100878671877414788580774643763317342233536763128673657513298563298086976451826323709468465467095859772504902943563163871360239801827315801117141335303089444355455497183318547570604966819199473774351229581345799720111211242789614391528188281532278819935706613011812984420812829424062938143693605460081429849104143173044666753345553267778423088540422027778959680604051196770243562269726107665097725648665894012409558050234494157585850324031440941805370966040652747136515390328688045975208427617245918653039469355322836031442420595065843223397959914332321938418569367315937442983526212631243944520035436622808274363068268484167438620064134575412137794206503761556243779771999608776838262754124238483242643680763281459465903233269366283894342641626417417661791252797583960433236958256057101213877500247047568365107729416529535094344751011862305487395173444686362208268620922209056480183528419248934)
            else
              (6787598527249467519741752515942150734518330325481405625548638876028895224934086069889759100058739177458564333556452123022064128260157128835028795985421882542664412461997527742021632, 589900269304860102112143062764685179160430423502236940905099034351574141633071164696911318011505393775963832659951438987220025399010487001172961532942733939527093812411623989505936469145503492989137442171848517471157155698131571011891078117237698454255815668267232996104189335366041780096298131249510878460239121047205306642607798551213144690548921758560370553494803008570935090603315560094133104694064235361853818828078365810337099521183596301705133755639765166786749040494639658023969033768301101439193970462929389016219580526233382062345034942708690207693830828074681702942252680356713498033894602270177692072551945689103667176561724851885594384263681398074162980367030263646315994302911512246569182296692023903642515647342353287593727833160150615486583214782074842231667426617768764262684689073667740503350286689880884256194887245576643066146333186981508747175637064079846601869260432545237041123888801287751904916357793637537764318040232182860912791142803551519580092484647218337484709482258643654070581893248531208490984028762192082351356817802150103795682440341607431918670609358545531580820624641554108934211272137558468726598813937119552832132338191167991381148417841045868965775716584309050489668013598245579002835805814595681080686385747728243757056591396535580765460546007983922082197973603756122359900630495865214152596371596060145288778170283080564135858545705136168335694676787909107900228848787207112568748972453317551307784810263588593777865224271981655859173596729473876936741114585495266465576256647822769241911967152275470289041638474991022313553029453951887631857334126140321318222742242109080289935636516021348146395935777699402407152526772238078196303574519489002457822038274366914852915696607597415)
          else
            if y<63 then
              (771199979674809511496373913426180235703481155536927974668966660325899326972979861786195966516239088814119538451210719538534128079422317429156995413453578479847619035136, 67191634777209146284180019244204478979198304294122440188219380274019961771330970617207873825806941079262556638099375736641126462226079638620428045183580553827152086054810658099385160170163286162272598197983608909270317525317156461854356874418746480154938582074171279362065797658147466878030470473493043099413102093622236525703628019609991197332391467684566483573917840342145115310553424599716315538753028912242655309919395588704308628082569580732480340933209333227680711221369411878206547839965475487418036480937121086722388825755130978790190466196871199278353071125463069189089332098987407393614367141430404579700011785479351347374370113954424110939311591010817630608921911691208038153488763707909313977660521758978769412941010422954382824844147007774756795430136975268289077216037727521619489431916861821072925024144563744774171892770489715279658565354420744063504900285331533282997954247742201259681877336220917987452509345374176226846382274523209376587408988583731563520403858694038332635389919410992978718755546374126157968446055313580754559029205926133850585911263125106513994088760321623515900902293058501862603902493386350998677297685415586389928863726991891547926470962262312584520729207253750434700228647241976576572089762366639329932300583537022041846231206860610074635071578206011645195898940720166863024262861813793614904062226766029828196963143621334066216644433257176164108549271273367424757324271006626451945581337555093190604463927833619335200860233351055978380630062501706299411002367221524811169752675253489326941679295898564967894563261751175088174513522201898104189898994961467133238024062550805)
            else
              if y<64 then
                (80971402138182999984748159630575845834569505474181467865145201811366245169669292203623142556908305128880975424248055638236860500363554198543285640432582656, 211303954237593941789299451088588849695652806099558986021875837863369869828447056038734277332431562639653323849298103388816585232411223422873488311114652560130511744395092084433737705937598192253518374883838476540004383702256174248205076461067447012914582351325163849183567093379228085965457725498847606601449910808121306374442187982909949332970106910703916992513277764324318150253587692535726055019342720515407006918785395992805829009290606337860847954022403867703412361946070343709174672665886067791991355936642518039740769218317819406067330173989341927200977343926151813371218859632076507198634198759721918870711684011951809045328406821258876944549149988877756275906600346644307455721529845107594664490538415534997303120242323936437465806691154617084238786357366630442502862919418224089914343939285739827753056170398796601703409292643324445785305439670113190313597441608786310559183970034454034777091148727318654174111577754547516152325165457253855928530526661705370384014202949801399926632703341164309264015913184390212631415940120648098131263446593347291751165355732645902679761585761738583500358133127725655863762948348552763715714059860278378712638510695556409143316950810178889502108325003048528317342846333910339696561348861507680043655693231778297245165325692926838212341694822474451914629875490331365639219379013981121555573806964859993071958611441058838026034046603465996750206385376377445616382)
              else
                (9199429844933272021430763761323570400918578337722499113492503034125979630794359723670530812442384716834929206679943100401183895782054809042944, 125624874464701976446551673005171184269902946515799406371895634289318399299235115973590536089937359828640917573220000748823466077712250258420518083808748177935324824887041677986502248204532172597096921561874523465167503724896436366497228836117448646125775368042346579059615934621554535122223734489295920123411264240386710672488581729767507126649510775131037288578236438079419085720642614625693135039029975490260583954756837489810769457448185332634920310918093094195783083698535027483911657133974231484621191796983952182422674687586141951230178914820343394981177663904797973906473037580970435920367577807381934989188604245243733180168489371707529968607766788566875384414302003399037687928843219154378811254345425450096669430386369720483769864682712478199502072837631598096138691766632238496085616974189796890519024199666737830647828800145971665856043327700802360431915281433601700030645558432744746515542452352082642384296850205082286892181782588691749025693232779495974327190614717711866673000593929160812275269901499170930075771871581335273811805712294873844640009545738141304160350840512861155192479036495643419574975347380571646300516792492923189954502771657692767175775871235026185652746577869352047057506861215290992754358721880555521754245369188544805150024648147857324076574946013749680236995956138008467)
      else
        if y<70 then
          if y<67 then
            if y<66 then
              (958531445047332478365254000322920020102404413569907449145724225127545291271494411029769560752968539272046622202694863916102582272, 1586124006479395641281044070103865180549181974705244606612196935540366334726409937376119233356063632213414641529973788676101018668666442908192474557205108261747498726019822218896894560333802383811751615006233387801401887817601801477857240181467684537787358232999163341347844047731638583593059970211695030244181825259961238521540945320599905143623098974527115467628257510866934217939989074284544496859879946561667988265951174073377156212515543804518099912588128116171901678909043189756943467164366001643014473886863834333063079911543973486062169929930938585943661302618913177059344004517858009215606278657168084586808757624661904046115559392190845794592343027472235874063452387990763161465476939911114086486878088528560037919486412756127575317013357100787577568514460515884216388940880313231468042319687233026210831130509936458219389113353227987193344343844694726398533972079894985536836601590023736017660305085164286517173379107198288633145412818979477568028487885093961074747377691221463866303491233411883128999840356504606085693074933289093781076660672107716614005777841948711141230255168928040334310878669914736871069462667117)
            else
              (103970219800981894180032188045144204814401839625286464092333962276731797943208280200282037922081605047582276632051712, 401994456249922095866987965682347969262990193152636414473341116443476956989434580504738661772255251712769785719426189326704342090299828112498511164974418531329005476177991972436965429820212963934460053397423577352778483362506803090173359373359527078946449649265072575741237758377923466513327905515432701817982695817400199559012887344201991373598991043937226787478349592886087218997444284507893324174974836477225257321993813769932724320965227963566933255730389378023518894277584045801844199680806253216043835350386457137373065633479119946562697358936108896815665965097574830556351018074964771809723885510177980108926696101942809692802916891974319301960679205680213528944549067986144490322095579731505770700328032558703098588930252867368830494114907543173540646355040625047239875968280244633492580106085546812404202187357425372083479844259200757616723693852779895905596816559366191465197439587172993649427203486979173495134500741323925631100577130340383217138516101987952374956707263932956952064901117983959624730669)
          else
            if y<68 then
              (11251361918136793270402137712400235600212663057821616856119687800708017868029081742928363803094821109760, 867049167695643121079639886751154547387330352267954669519355242207147007818122572810790563791825046287821447741579243970593556423130511569556054347000383710560416949795530861400382514023191371087349204530966816549595639882808730350816171301425226120725060855276281188515345470687164125229324496591104858919148551577059725440307969345876159779625104235843177536833375614574862368482950772710452138939545575252807898928889968632907681289339430438571882907521608147586522766322831139669368907979446766864969769511320930282069717968372088509235622385109466260466791884737831989421522636096158705231284678501208321903199748516782615687356790810236517422141390493438182042552133806487664448897804318878709087826931023345093120178504851163019635865513070089997502449878726990336374708066431954061280161297184383328388450284157150213483296710057393513577475509352419586719118854476283950469)
            else
              if y<69 then
                (1150822847004077554241378827716940227993341969027746952568106505380262440641736727509860352, 80393572019367630132413698451984437292922926264478069884131067634621074566187620435757509561202610982135673629621572776139022066530222199248230760398251094607930505593827996024453173302978392439330574736350972494292007828059274196472585117682918069403793053296498627749406512132198970339323340654630699784244834755688145234771597322087473857881319161727153437942511377482664330151441384781244189118424613580134186995032523582379285530484578888793016687256094471928882509976236920495592919651174514459929873942035550439546498167579559806426638530506709668314979862988328438111765133049437947095138674342575176120922611308899335609296025611816839966298399905195142404458208581652181417948244101116067090999845759077679232622007168543543541646336844627969)
              else
                (116246341570150965155311939821484419249639521223768349028059129907779182395392, 517430520810599455066036772861660201392070088394907425240370346330453121998569224137337606052334257696221621601793666686307269089274300467389708531988576685587268063962942711951932945692730268285839886467628370057676323897322956164122305785379097534631675649340384780929738606261469009461226219001724614899356602064435710051017028409096018653923437881427716476999365296785249989658821578370946690162171157416051201211487356777503701728702577226435191534140813379926501935485799984152185387621905638080351834379477974669494536756842679935687848399948826326299503662485037093252164754274570772300052432401317230523405195524673869)
        else
          if y<72 then
            if y<71 then
              (12380077461467650552946854206844606830790970722029725785844744192, 52915082752586101778246413557154896804405359300078821436420714156643414799736668706037858519671872010533396604556247729078053320768343320851453250514689274963151404209723332598843861171036496781723440798902066364491002117582441672290753906592530751061809524034353096992967279405224699112888561306469660487374895161876333878289911790689696845039696249629572722202617459567100290827416124982703918424821009932783063691961691423649129696827357044618939631067710513492043988853420164748469559597420956934613380)
            else
              (1125382308677472547448414740176562320355764735705088, 1166178151902516469798476429142705504699511169881059706671494621510590242380521067695689341684730445364262734923498923477503792458838545343075148402160437581810212245656911264378926617767406376611036821400568362696660642105741959689328944173217476644947003503169788582795044948015263381700874568418458584947642494195592874976281282654282294146022187173157664486476397839723885832409231176)
          else
            if y<73 then
              (117141289962035081899450427989289467904, 3923236490085062668562090708505889428553116696154759754152125643683729110611662546397192856423206769539835930023056782669949977965526127975395575713437723744547315961718610263835121295336036260514039420994937647869478630278170753997368493090847227097673435242927142841723432976228385654)
            else
              if y<74 then
                (355102427062482239488, 63096879642070760536459466928976969912353841399098304782699405073854744776707408227374943304748479562782067805864681918749836514487669082468520636339279055863514034656266952634090779)
              else
                (131072, 1)

def coeff : Vec3Z := packet43 37 price tax extra37 data

def passRow (y : ℕ) : Bool := lane (screen 37 extra37) 74 37 price tax coeff y
def checkAt (y : ℕ) := squareCheck (screen 37 extra37) 74 37 price tax coeff y

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row0_0 : segmentCheck (checkAt 0) 0 1 = true := by decide +kernel

theorem lane0 : passRow 0 = true :=
  lane_segment row0_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row1_0 : segmentCheck (checkAt 1) 0 2 = true := by decide +kernel

theorem lane1 : passRow 1 = true :=
  lane_segment row1_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row2_0 : segmentCheck (checkAt 2) 0 3 = true := by decide +kernel

theorem lane2 : passRow 2 = true :=
  lane_segment row2_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row3_0 : segmentCheck (checkAt 3) 0 4 = true := by decide +kernel

theorem lane3 : passRow 3 = true :=
  lane_segment row3_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row4_0 : segmentCheck (checkAt 4) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row4_4 : segmentCheck (checkAt 4) 4 1 = true := by decide +kernel

theorem lane4 : passRow 4 = true :=
  lane_segment (@segment_join (checkAt 4) 0 4 1 row4_0 row4_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row5_0 : segmentCheck (checkAt 5) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row5_4 : segmentCheck (checkAt 5) 4 2 = true := by decide +kernel

theorem lane5 : passRow 5 = true :=
  lane_segment (@segment_join (checkAt 5) 0 4 2 row5_0 row5_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row6_0 : segmentCheck (checkAt 6) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row6_4 : segmentCheck (checkAt 6) 4 3 = true := by decide +kernel

theorem lane6 : passRow 6 = true :=
  lane_segment (@segment_join (checkAt 6) 0 4 3 row6_0 row6_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row7_0 : segmentCheck (checkAt 7) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row7_4 : segmentCheck (checkAt 7) 4 4 = true := by decide +kernel

theorem lane7 : passRow 7 = true :=
  lane_segment (@segment_join (checkAt 7) 0 4 4 row7_0 row7_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row8_0 : segmentCheck (checkAt 8) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row8_4 : segmentCheck (checkAt 8) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row8_8 : segmentCheck (checkAt 8) 8 1 = true := by decide +kernel

theorem lane8 : passRow 8 = true :=
  lane_segment (@segment_join (checkAt 8) 0 8 1 (@segment_join (checkAt 8) 0 4 4 row8_0 row8_4) row8_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row9_0 : segmentCheck (checkAt 9) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row9_4 : segmentCheck (checkAt 9) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row9_8 : segmentCheck (checkAt 9) 8 2 = true := by decide +kernel

theorem lane9 : passRow 9 = true :=
  lane_segment (@segment_join (checkAt 9) 0 8 2 (@segment_join (checkAt 9) 0 4 4 row9_0 row9_4) row9_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row10_0 : segmentCheck (checkAt 10) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row10_4 : segmentCheck (checkAt 10) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row10_8 : segmentCheck (checkAt 10) 8 3 = true := by decide +kernel

theorem lane10 : passRow 10 = true :=
  lane_segment (@segment_join (checkAt 10) 0 8 3 (@segment_join (checkAt 10) 0 4 4 row10_0 row10_4) row10_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row11_0 : segmentCheck (checkAt 11) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row11_4 : segmentCheck (checkAt 11) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row11_8 : segmentCheck (checkAt 11) 8 4 = true := by decide +kernel

theorem lane11 : passRow 11 = true :=
  lane_segment (@segment_join (checkAt 11) 0 8 4 (@segment_join (checkAt 11) 0 4 4 row11_0 row11_4) row11_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_0 : segmentCheck (checkAt 12) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_4 : segmentCheck (checkAt 12) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_8 : segmentCheck (checkAt 12) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_12 : segmentCheck (checkAt 12) 12 1 = true := by decide +kernel

theorem lane12 : passRow 12 = true :=
  lane_segment (@segment_join (checkAt 12) 0 12 1 (@segment_join (checkAt 12) 0 8 4 (@segment_join (checkAt 12) 0 4 4 row12_0 row12_4) row12_8) row12_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_0 : segmentCheck (checkAt 13) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_4 : segmentCheck (checkAt 13) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_8 : segmentCheck (checkAt 13) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_12 : segmentCheck (checkAt 13) 12 2 = true := by decide +kernel

theorem lane13 : passRow 13 = true :=
  lane_segment (@segment_join (checkAt 13) 0 12 2 (@segment_join (checkAt 13) 0 8 4 (@segment_join (checkAt 13) 0 4 4 row13_0 row13_4) row13_8) row13_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_0 : segmentCheck (checkAt 14) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_4 : segmentCheck (checkAt 14) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_8 : segmentCheck (checkAt 14) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_12 : segmentCheck (checkAt 14) 12 3 = true := by decide +kernel

theorem lane14 : passRow 14 = true :=
  lane_segment (@segment_join (checkAt 14) 0 12 3 (@segment_join (checkAt 14) 0 8 4 (@segment_join (checkAt 14) 0 4 4 row14_0 row14_4) row14_8) row14_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_0 : segmentCheck (checkAt 15) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_4 : segmentCheck (checkAt 15) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_8 : segmentCheck (checkAt 15) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_12 : segmentCheck (checkAt 15) 12 4 = true := by decide +kernel

theorem lane15 : passRow 15 = true :=
  lane_segment (@segment_join (checkAt 15) 0 12 4 (@segment_join (checkAt 15) 0 8 4 (@segment_join (checkAt 15) 0 4 4 row15_0 row15_4) row15_8) row15_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_0 : segmentCheck (checkAt 16) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_4 : segmentCheck (checkAt 16) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_8 : segmentCheck (checkAt 16) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_12 : segmentCheck (checkAt 16) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_16 : segmentCheck (checkAt 16) 16 1 = true := by decide +kernel

theorem lane16 : passRow 16 = true :=
  lane_segment (@segment_join (checkAt 16) 0 16 1 (@segment_join (checkAt 16) 0 12 4 (@segment_join (checkAt 16) 0 8 4 (@segment_join (checkAt 16) 0 4 4 row16_0 row16_4) row16_8) row16_12) row16_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_0 : segmentCheck (checkAt 17) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_4 : segmentCheck (checkAt 17) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_8 : segmentCheck (checkAt 17) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_12 : segmentCheck (checkAt 17) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_16 : segmentCheck (checkAt 17) 16 2 = true := by decide +kernel

theorem lane17 : passRow 17 = true :=
  lane_segment (@segment_join (checkAt 17) 0 16 2 (@segment_join (checkAt 17) 0 12 4 (@segment_join (checkAt 17) 0 8 4 (@segment_join (checkAt 17) 0 4 4 row17_0 row17_4) row17_8) row17_12) row17_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_0 : segmentCheck (checkAt 18) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_4 : segmentCheck (checkAt 18) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_8 : segmentCheck (checkAt 18) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_12 : segmentCheck (checkAt 18) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_16 : segmentCheck (checkAt 18) 16 3 = true := by decide +kernel

theorem lane18 : passRow 18 = true :=
  lane_segment (@segment_join (checkAt 18) 0 16 3 (@segment_join (checkAt 18) 0 12 4 (@segment_join (checkAt 18) 0 8 4 (@segment_join (checkAt 18) 0 4 4 row18_0 row18_4) row18_8) row18_12) row18_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_0 : segmentCheck (checkAt 19) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_4 : segmentCheck (checkAt 19) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_8 : segmentCheck (checkAt 19) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_12 : segmentCheck (checkAt 19) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_16 : segmentCheck (checkAt 19) 16 4 = true := by decide +kernel

theorem lane19 : passRow 19 = true :=
  lane_segment (@segment_join (checkAt 19) 0 16 4 (@segment_join (checkAt 19) 0 12 4 (@segment_join (checkAt 19) 0 8 4 (@segment_join (checkAt 19) 0 4 4 row19_0 row19_4) row19_8) row19_12) row19_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_0 : segmentCheck (checkAt 20) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_4 : segmentCheck (checkAt 20) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_8 : segmentCheck (checkAt 20) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_12 : segmentCheck (checkAt 20) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_16 : segmentCheck (checkAt 20) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_20 : segmentCheck (checkAt 20) 20 1 = true := by decide +kernel

theorem lane20 : passRow 20 = true :=
  lane_segment (@segment_join (checkAt 20) 0 20 1 (@segment_join (checkAt 20) 0 16 4 (@segment_join (checkAt 20) 0 12 4 (@segment_join (checkAt 20) 0 8 4 (@segment_join (checkAt 20) 0 4 4 row20_0 row20_4) row20_8) row20_12) row20_16) row20_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_0 : segmentCheck (checkAt 21) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_4 : segmentCheck (checkAt 21) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_8 : segmentCheck (checkAt 21) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_12 : segmentCheck (checkAt 21) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_16 : segmentCheck (checkAt 21) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_20 : segmentCheck (checkAt 21) 20 2 = true := by decide +kernel

theorem lane21 : passRow 21 = true :=
  lane_segment (@segment_join (checkAt 21) 0 20 2 (@segment_join (checkAt 21) 0 16 4 (@segment_join (checkAt 21) 0 12 4 (@segment_join (checkAt 21) 0 8 4 (@segment_join (checkAt 21) 0 4 4 row21_0 row21_4) row21_8) row21_12) row21_16) row21_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_0 : segmentCheck (checkAt 22) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_4 : segmentCheck (checkAt 22) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_8 : segmentCheck (checkAt 22) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_12 : segmentCheck (checkAt 22) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_16 : segmentCheck (checkAt 22) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_20 : segmentCheck (checkAt 22) 20 3 = true := by decide +kernel

theorem lane22 : passRow 22 = true :=
  lane_segment (@segment_join (checkAt 22) 0 20 3 (@segment_join (checkAt 22) 0 16 4 (@segment_join (checkAt 22) 0 12 4 (@segment_join (checkAt 22) 0 8 4 (@segment_join (checkAt 22) 0 4 4 row22_0 row22_4) row22_8) row22_12) row22_16) row22_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_0 : segmentCheck (checkAt 23) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_4 : segmentCheck (checkAt 23) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_8 : segmentCheck (checkAt 23) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_12 : segmentCheck (checkAt 23) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_16 : segmentCheck (checkAt 23) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_20 : segmentCheck (checkAt 23) 20 4 = true := by decide +kernel

theorem lane23 : passRow 23 = true :=
  lane_segment (@segment_join (checkAt 23) 0 20 4 (@segment_join (checkAt 23) 0 16 4 (@segment_join (checkAt 23) 0 12 4 (@segment_join (checkAt 23) 0 8 4 (@segment_join (checkAt 23) 0 4 4 row23_0 row23_4) row23_8) row23_12) row23_16) row23_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_0 : segmentCheck (checkAt 24) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_4 : segmentCheck (checkAt 24) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_8 : segmentCheck (checkAt 24) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_12 : segmentCheck (checkAt 24) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_16 : segmentCheck (checkAt 24) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_20 : segmentCheck (checkAt 24) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_24 : segmentCheck (checkAt 24) 24 1 = true := by decide +kernel

theorem lane24 : passRow 24 = true :=
  lane_segment (@segment_join (checkAt 24) 0 24 1 (@segment_join (checkAt 24) 0 20 4 (@segment_join (checkAt 24) 0 16 4 (@segment_join (checkAt 24) 0 12 4 (@segment_join (checkAt 24) 0 8 4 (@segment_join (checkAt 24) 0 4 4 row24_0 row24_4) row24_8) row24_12) row24_16) row24_20) row24_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_0 : segmentCheck (checkAt 25) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_4 : segmentCheck (checkAt 25) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_8 : segmentCheck (checkAt 25) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_12 : segmentCheck (checkAt 25) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_16 : segmentCheck (checkAt 25) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_20 : segmentCheck (checkAt 25) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_24 : segmentCheck (checkAt 25) 24 2 = true := by decide +kernel

theorem lane25 : passRow 25 = true :=
  lane_segment (@segment_join (checkAt 25) 0 24 2 (@segment_join (checkAt 25) 0 20 4 (@segment_join (checkAt 25) 0 16 4 (@segment_join (checkAt 25) 0 12 4 (@segment_join (checkAt 25) 0 8 4 (@segment_join (checkAt 25) 0 4 4 row25_0 row25_4) row25_8) row25_12) row25_16) row25_20) row25_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_0 : segmentCheck (checkAt 26) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_4 : segmentCheck (checkAt 26) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_8 : segmentCheck (checkAt 26) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_12 : segmentCheck (checkAt 26) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_16 : segmentCheck (checkAt 26) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_20 : segmentCheck (checkAt 26) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_24 : segmentCheck (checkAt 26) 24 3 = true := by decide +kernel

theorem lane26 : passRow 26 = true :=
  lane_segment (@segment_join (checkAt 26) 0 24 3 (@segment_join (checkAt 26) 0 20 4 (@segment_join (checkAt 26) 0 16 4 (@segment_join (checkAt 26) 0 12 4 (@segment_join (checkAt 26) 0 8 4 (@segment_join (checkAt 26) 0 4 4 row26_0 row26_4) row26_8) row26_12) row26_16) row26_20) row26_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_0 : segmentCheck (checkAt 27) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_4 : segmentCheck (checkAt 27) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_8 : segmentCheck (checkAt 27) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_12 : segmentCheck (checkAt 27) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_16 : segmentCheck (checkAt 27) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_20 : segmentCheck (checkAt 27) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_24 : segmentCheck (checkAt 27) 24 4 = true := by decide +kernel

theorem lane27 : passRow 27 = true :=
  lane_segment (@segment_join (checkAt 27) 0 24 4 (@segment_join (checkAt 27) 0 20 4 (@segment_join (checkAt 27) 0 16 4 (@segment_join (checkAt 27) 0 12 4 (@segment_join (checkAt 27) 0 8 4 (@segment_join (checkAt 27) 0 4 4 row27_0 row27_4) row27_8) row27_12) row27_16) row27_20) row27_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_0 : segmentCheck (checkAt 28) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_4 : segmentCheck (checkAt 28) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_8 : segmentCheck (checkAt 28) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_12 : segmentCheck (checkAt 28) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_16 : segmentCheck (checkAt 28) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_20 : segmentCheck (checkAt 28) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_24 : segmentCheck (checkAt 28) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_28 : segmentCheck (checkAt 28) 28 1 = true := by decide +kernel

theorem lane28 : passRow 28 = true :=
  lane_segment (@segment_join (checkAt 28) 0 28 1 (@segment_join (checkAt 28) 0 24 4 (@segment_join (checkAt 28) 0 20 4 (@segment_join (checkAt 28) 0 16 4 (@segment_join (checkAt 28) 0 12 4 (@segment_join (checkAt 28) 0 8 4 (@segment_join (checkAt 28) 0 4 4 row28_0 row28_4) row28_8) row28_12) row28_16) row28_20) row28_24) row28_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_0 : segmentCheck (checkAt 29) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_4 : segmentCheck (checkAt 29) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_8 : segmentCheck (checkAt 29) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_12 : segmentCheck (checkAt 29) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_16 : segmentCheck (checkAt 29) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_20 : segmentCheck (checkAt 29) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_24 : segmentCheck (checkAt 29) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_28 : segmentCheck (checkAt 29) 28 2 = true := by decide +kernel

theorem lane29 : passRow 29 = true :=
  lane_segment (@segment_join (checkAt 29) 0 28 2 (@segment_join (checkAt 29) 0 24 4 (@segment_join (checkAt 29) 0 20 4 (@segment_join (checkAt 29) 0 16 4 (@segment_join (checkAt 29) 0 12 4 (@segment_join (checkAt 29) 0 8 4 (@segment_join (checkAt 29) 0 4 4 row29_0 row29_4) row29_8) row29_12) row29_16) row29_20) row29_24) row29_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_0 : segmentCheck (checkAt 30) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_4 : segmentCheck (checkAt 30) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_8 : segmentCheck (checkAt 30) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_12 : segmentCheck (checkAt 30) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_16 : segmentCheck (checkAt 30) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_20 : segmentCheck (checkAt 30) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_24 : segmentCheck (checkAt 30) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_28 : segmentCheck (checkAt 30) 28 3 = true := by decide +kernel

theorem lane30 : passRow 30 = true :=
  lane_segment (@segment_join (checkAt 30) 0 28 3 (@segment_join (checkAt 30) 0 24 4 (@segment_join (checkAt 30) 0 20 4 (@segment_join (checkAt 30) 0 16 4 (@segment_join (checkAt 30) 0 12 4 (@segment_join (checkAt 30) 0 8 4 (@segment_join (checkAt 30) 0 4 4 row30_0 row30_4) row30_8) row30_12) row30_16) row30_20) row30_24) row30_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_0 : segmentCheck (checkAt 31) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_4 : segmentCheck (checkAt 31) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_8 : segmentCheck (checkAt 31) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_12 : segmentCheck (checkAt 31) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_16 : segmentCheck (checkAt 31) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_20 : segmentCheck (checkAt 31) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_24 : segmentCheck (checkAt 31) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_28 : segmentCheck (checkAt 31) 28 4 = true := by decide +kernel

theorem lane31 : passRow 31 = true :=
  lane_segment (@segment_join (checkAt 31) 0 28 4 (@segment_join (checkAt 31) 0 24 4 (@segment_join (checkAt 31) 0 20 4 (@segment_join (checkAt 31) 0 16 4 (@segment_join (checkAt 31) 0 12 4 (@segment_join (checkAt 31) 0 8 4 (@segment_join (checkAt 31) 0 4 4 row31_0 row31_4) row31_8) row31_12) row31_16) row31_20) row31_24) row31_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_0 : segmentCheck (checkAt 32) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_4 : segmentCheck (checkAt 32) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_8 : segmentCheck (checkAt 32) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_12 : segmentCheck (checkAt 32) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_16 : segmentCheck (checkAt 32) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_20 : segmentCheck (checkAt 32) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_24 : segmentCheck (checkAt 32) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_28 : segmentCheck (checkAt 32) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_32 : segmentCheck (checkAt 32) 32 1 = true := by decide +kernel

theorem lane32 : passRow 32 = true :=
  lane_segment (@segment_join (checkAt 32) 0 32 1 (@segment_join (checkAt 32) 0 28 4 (@segment_join (checkAt 32) 0 24 4 (@segment_join (checkAt 32) 0 20 4 (@segment_join (checkAt 32) 0 16 4 (@segment_join (checkAt 32) 0 12 4 (@segment_join (checkAt 32) 0 8 4 (@segment_join (checkAt 32) 0 4 4 row32_0 row32_4) row32_8) row32_12) row32_16) row32_20) row32_24) row32_28) row32_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_0 : segmentCheck (checkAt 33) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_4 : segmentCheck (checkAt 33) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_8 : segmentCheck (checkAt 33) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_12 : segmentCheck (checkAt 33) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_16 : segmentCheck (checkAt 33) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_20 : segmentCheck (checkAt 33) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_24 : segmentCheck (checkAt 33) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_28 : segmentCheck (checkAt 33) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_32 : segmentCheck (checkAt 33) 32 2 = true := by decide +kernel

theorem lane33 : passRow 33 = true :=
  lane_segment (@segment_join (checkAt 33) 0 32 2 (@segment_join (checkAt 33) 0 28 4 (@segment_join (checkAt 33) 0 24 4 (@segment_join (checkAt 33) 0 20 4 (@segment_join (checkAt 33) 0 16 4 (@segment_join (checkAt 33) 0 12 4 (@segment_join (checkAt 33) 0 8 4 (@segment_join (checkAt 33) 0 4 4 row33_0 row33_4) row33_8) row33_12) row33_16) row33_20) row33_24) row33_28) row33_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_0 : segmentCheck (checkAt 34) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_4 : segmentCheck (checkAt 34) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_8 : segmentCheck (checkAt 34) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_12 : segmentCheck (checkAt 34) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_16 : segmentCheck (checkAt 34) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_20 : segmentCheck (checkAt 34) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_24 : segmentCheck (checkAt 34) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_28 : segmentCheck (checkAt 34) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_32 : segmentCheck (checkAt 34) 32 3 = true := by decide +kernel

theorem lane34 : passRow 34 = true :=
  lane_segment (@segment_join (checkAt 34) 0 32 3 (@segment_join (checkAt 34) 0 28 4 (@segment_join (checkAt 34) 0 24 4 (@segment_join (checkAt 34) 0 20 4 (@segment_join (checkAt 34) 0 16 4 (@segment_join (checkAt 34) 0 12 4 (@segment_join (checkAt 34) 0 8 4 (@segment_join (checkAt 34) 0 4 4 row34_0 row34_4) row34_8) row34_12) row34_16) row34_20) row34_24) row34_28) row34_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_0 : segmentCheck (checkAt 35) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_4 : segmentCheck (checkAt 35) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_8 : segmentCheck (checkAt 35) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_12 : segmentCheck (checkAt 35) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_16 : segmentCheck (checkAt 35) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_20 : segmentCheck (checkAt 35) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_24 : segmentCheck (checkAt 35) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_28 : segmentCheck (checkAt 35) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_32 : segmentCheck (checkAt 35) 32 4 = true := by decide +kernel

theorem lane35 : passRow 35 = true :=
  lane_segment (@segment_join (checkAt 35) 0 32 4 (@segment_join (checkAt 35) 0 28 4 (@segment_join (checkAt 35) 0 24 4 (@segment_join (checkAt 35) 0 20 4 (@segment_join (checkAt 35) 0 16 4 (@segment_join (checkAt 35) 0 12 4 (@segment_join (checkAt 35) 0 8 4 (@segment_join (checkAt 35) 0 4 4 row35_0 row35_4) row35_8) row35_12) row35_16) row35_20) row35_24) row35_28) row35_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_0 : segmentCheck (checkAt 36) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_4 : segmentCheck (checkAt 36) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_8 : segmentCheck (checkAt 36) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_12 : segmentCheck (checkAt 36) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_16 : segmentCheck (checkAt 36) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_20 : segmentCheck (checkAt 36) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_24 : segmentCheck (checkAt 36) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_28 : segmentCheck (checkAt 36) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_32 : segmentCheck (checkAt 36) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_36 : segmentCheck (checkAt 36) 36 1 = true := by decide +kernel

theorem lane36 : passRow 36 = true :=
  lane_segment (@segment_join (checkAt 36) 0 36 1 (@segment_join (checkAt 36) 0 32 4 (@segment_join (checkAt 36) 0 28 4 (@segment_join (checkAt 36) 0 24 4 (@segment_join (checkAt 36) 0 20 4 (@segment_join (checkAt 36) 0 16 4 (@segment_join (checkAt 36) 0 12 4 (@segment_join (checkAt 36) 0 8 4 (@segment_join (checkAt 36) 0 4 4 row36_0 row36_4) row36_8) row36_12) row36_16) row36_20) row36_24) row36_28) row36_32) row36_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_0 : segmentCheck (checkAt 37) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_4 : segmentCheck (checkAt 37) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_8 : segmentCheck (checkAt 37) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_12 : segmentCheck (checkAt 37) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_16 : segmentCheck (checkAt 37) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_20 : segmentCheck (checkAt 37) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_24 : segmentCheck (checkAt 37) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_28 : segmentCheck (checkAt 37) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_32 : segmentCheck (checkAt 37) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_36 : segmentCheck (checkAt 37) 36 2 = true := by decide +kernel

theorem lane37 : passRow 37 = true :=
  lane_segment (@segment_join (checkAt 37) 0 36 2 (@segment_join (checkAt 37) 0 32 4 (@segment_join (checkAt 37) 0 28 4 (@segment_join (checkAt 37) 0 24 4 (@segment_join (checkAt 37) 0 20 4 (@segment_join (checkAt 37) 0 16 4 (@segment_join (checkAt 37) 0 12 4 (@segment_join (checkAt 37) 0 8 4 (@segment_join (checkAt 37) 0 4 4 row37_0 row37_4) row37_8) row37_12) row37_16) row37_20) row37_24) row37_28) row37_32) row37_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_0 : segmentCheck (checkAt 38) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_4 : segmentCheck (checkAt 38) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_8 : segmentCheck (checkAt 38) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_12 : segmentCheck (checkAt 38) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_16 : segmentCheck (checkAt 38) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_20 : segmentCheck (checkAt 38) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_24 : segmentCheck (checkAt 38) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_28 : segmentCheck (checkAt 38) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_32 : segmentCheck (checkAt 38) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_36 : segmentCheck (checkAt 38) 36 1 = true := by decide +kernel

theorem lane38 : passRow 38 = true :=
  lane_segment (@segment_join (checkAt 38) 0 36 1 (@segment_join (checkAt 38) 0 32 4 (@segment_join (checkAt 38) 0 28 4 (@segment_join (checkAt 38) 0 24 4 (@segment_join (checkAt 38) 0 20 4 (@segment_join (checkAt 38) 0 16 4 (@segment_join (checkAt 38) 0 12 4 (@segment_join (checkAt 38) 0 8 4 (@segment_join (checkAt 38) 0 4 4 row38_0 row38_4) row38_8) row38_12) row38_16) row38_20) row38_24) row38_28) row38_32) row38_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_0 : segmentCheck (checkAt 39) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_4 : segmentCheck (checkAt 39) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_8 : segmentCheck (checkAt 39) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_12 : segmentCheck (checkAt 39) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_16 : segmentCheck (checkAt 39) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_20 : segmentCheck (checkAt 39) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_24 : segmentCheck (checkAt 39) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_28 : segmentCheck (checkAt 39) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_32 : segmentCheck (checkAt 39) 32 4 = true := by decide +kernel

theorem lane39 : passRow 39 = true :=
  lane_segment (@segment_join (checkAt 39) 0 32 4 (@segment_join (checkAt 39) 0 28 4 (@segment_join (checkAt 39) 0 24 4 (@segment_join (checkAt 39) 0 20 4 (@segment_join (checkAt 39) 0 16 4 (@segment_join (checkAt 39) 0 12 4 (@segment_join (checkAt 39) 0 8 4 (@segment_join (checkAt 39) 0 4 4 row39_0 row39_4) row39_8) row39_12) row39_16) row39_20) row39_24) row39_28) row39_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_0 : segmentCheck (checkAt 40) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_4 : segmentCheck (checkAt 40) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_8 : segmentCheck (checkAt 40) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_12 : segmentCheck (checkAt 40) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_16 : segmentCheck (checkAt 40) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_20 : segmentCheck (checkAt 40) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_24 : segmentCheck (checkAt 40) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_28 : segmentCheck (checkAt 40) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_32 : segmentCheck (checkAt 40) 32 3 = true := by decide +kernel

theorem lane40 : passRow 40 = true :=
  lane_segment (@segment_join (checkAt 40) 0 32 3 (@segment_join (checkAt 40) 0 28 4 (@segment_join (checkAt 40) 0 24 4 (@segment_join (checkAt 40) 0 20 4 (@segment_join (checkAt 40) 0 16 4 (@segment_join (checkAt 40) 0 12 4 (@segment_join (checkAt 40) 0 8 4 (@segment_join (checkAt 40) 0 4 4 row40_0 row40_4) row40_8) row40_12) row40_16) row40_20) row40_24) row40_28) row40_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_0 : segmentCheck (checkAt 41) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_4 : segmentCheck (checkAt 41) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_8 : segmentCheck (checkAt 41) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_12 : segmentCheck (checkAt 41) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_16 : segmentCheck (checkAt 41) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_20 : segmentCheck (checkAt 41) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_24 : segmentCheck (checkAt 41) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_28 : segmentCheck (checkAt 41) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_32 : segmentCheck (checkAt 41) 32 2 = true := by decide +kernel

theorem lane41 : passRow 41 = true :=
  lane_segment (@segment_join (checkAt 41) 0 32 2 (@segment_join (checkAt 41) 0 28 4 (@segment_join (checkAt 41) 0 24 4 (@segment_join (checkAt 41) 0 20 4 (@segment_join (checkAt 41) 0 16 4 (@segment_join (checkAt 41) 0 12 4 (@segment_join (checkAt 41) 0 8 4 (@segment_join (checkAt 41) 0 4 4 row41_0 row41_4) row41_8) row41_12) row41_16) row41_20) row41_24) row41_28) row41_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_0 : segmentCheck (checkAt 42) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_4 : segmentCheck (checkAt 42) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_8 : segmentCheck (checkAt 42) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_12 : segmentCheck (checkAt 42) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_16 : segmentCheck (checkAt 42) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_20 : segmentCheck (checkAt 42) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_24 : segmentCheck (checkAt 42) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_28 : segmentCheck (checkAt 42) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_32 : segmentCheck (checkAt 42) 32 1 = true := by decide +kernel

theorem lane42 : passRow 42 = true :=
  lane_segment (@segment_join (checkAt 42) 0 32 1 (@segment_join (checkAt 42) 0 28 4 (@segment_join (checkAt 42) 0 24 4 (@segment_join (checkAt 42) 0 20 4 (@segment_join (checkAt 42) 0 16 4 (@segment_join (checkAt 42) 0 12 4 (@segment_join (checkAt 42) 0 8 4 (@segment_join (checkAt 42) 0 4 4 row42_0 row42_4) row42_8) row42_12) row42_16) row42_20) row42_24) row42_28) row42_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_0 : segmentCheck (checkAt 43) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_4 : segmentCheck (checkAt 43) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_8 : segmentCheck (checkAt 43) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_12 : segmentCheck (checkAt 43) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_16 : segmentCheck (checkAt 43) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_20 : segmentCheck (checkAt 43) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_24 : segmentCheck (checkAt 43) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_28 : segmentCheck (checkAt 43) 28 4 = true := by decide +kernel

theorem lane43 : passRow 43 = true :=
  lane_segment (@segment_join (checkAt 43) 0 28 4 (@segment_join (checkAt 43) 0 24 4 (@segment_join (checkAt 43) 0 20 4 (@segment_join (checkAt 43) 0 16 4 (@segment_join (checkAt 43) 0 12 4 (@segment_join (checkAt 43) 0 8 4 (@segment_join (checkAt 43) 0 4 4 row43_0 row43_4) row43_8) row43_12) row43_16) row43_20) row43_24) row43_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_0 : segmentCheck (checkAt 44) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_4 : segmentCheck (checkAt 44) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_8 : segmentCheck (checkAt 44) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_12 : segmentCheck (checkAt 44) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_16 : segmentCheck (checkAt 44) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_20 : segmentCheck (checkAt 44) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_24 : segmentCheck (checkAt 44) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_28 : segmentCheck (checkAt 44) 28 3 = true := by decide +kernel

theorem lane44 : passRow 44 = true :=
  lane_segment (@segment_join (checkAt 44) 0 28 3 (@segment_join (checkAt 44) 0 24 4 (@segment_join (checkAt 44) 0 20 4 (@segment_join (checkAt 44) 0 16 4 (@segment_join (checkAt 44) 0 12 4 (@segment_join (checkAt 44) 0 8 4 (@segment_join (checkAt 44) 0 4 4 row44_0 row44_4) row44_8) row44_12) row44_16) row44_20) row44_24) row44_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_0 : segmentCheck (checkAt 45) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_4 : segmentCheck (checkAt 45) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_8 : segmentCheck (checkAt 45) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_12 : segmentCheck (checkAt 45) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_16 : segmentCheck (checkAt 45) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_20 : segmentCheck (checkAt 45) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_24 : segmentCheck (checkAt 45) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_28 : segmentCheck (checkAt 45) 28 2 = true := by decide +kernel

theorem lane45 : passRow 45 = true :=
  lane_segment (@segment_join (checkAt 45) 0 28 2 (@segment_join (checkAt 45) 0 24 4 (@segment_join (checkAt 45) 0 20 4 (@segment_join (checkAt 45) 0 16 4 (@segment_join (checkAt 45) 0 12 4 (@segment_join (checkAt 45) 0 8 4 (@segment_join (checkAt 45) 0 4 4 row45_0 row45_4) row45_8) row45_12) row45_16) row45_20) row45_24) row45_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_0 : segmentCheck (checkAt 46) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_4 : segmentCheck (checkAt 46) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_8 : segmentCheck (checkAt 46) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_12 : segmentCheck (checkAt 46) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_16 : segmentCheck (checkAt 46) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_20 : segmentCheck (checkAt 46) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_24 : segmentCheck (checkAt 46) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_28 : segmentCheck (checkAt 46) 28 1 = true := by decide +kernel

theorem lane46 : passRow 46 = true :=
  lane_segment (@segment_join (checkAt 46) 0 28 1 (@segment_join (checkAt 46) 0 24 4 (@segment_join (checkAt 46) 0 20 4 (@segment_join (checkAt 46) 0 16 4 (@segment_join (checkAt 46) 0 12 4 (@segment_join (checkAt 46) 0 8 4 (@segment_join (checkAt 46) 0 4 4 row46_0 row46_4) row46_8) row46_12) row46_16) row46_20) row46_24) row46_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_0 : segmentCheck (checkAt 47) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_4 : segmentCheck (checkAt 47) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_8 : segmentCheck (checkAt 47) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_12 : segmentCheck (checkAt 47) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_16 : segmentCheck (checkAt 47) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_20 : segmentCheck (checkAt 47) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_24 : segmentCheck (checkAt 47) 24 4 = true := by decide +kernel

theorem lane47 : passRow 47 = true :=
  lane_segment (@segment_join (checkAt 47) 0 24 4 (@segment_join (checkAt 47) 0 20 4 (@segment_join (checkAt 47) 0 16 4 (@segment_join (checkAt 47) 0 12 4 (@segment_join (checkAt 47) 0 8 4 (@segment_join (checkAt 47) 0 4 4 row47_0 row47_4) row47_8) row47_12) row47_16) row47_20) row47_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_0 : segmentCheck (checkAt 48) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_4 : segmentCheck (checkAt 48) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_8 : segmentCheck (checkAt 48) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_12 : segmentCheck (checkAt 48) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_16 : segmentCheck (checkAt 48) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_20 : segmentCheck (checkAt 48) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_24 : segmentCheck (checkAt 48) 24 3 = true := by decide +kernel

theorem lane48 : passRow 48 = true :=
  lane_segment (@segment_join (checkAt 48) 0 24 3 (@segment_join (checkAt 48) 0 20 4 (@segment_join (checkAt 48) 0 16 4 (@segment_join (checkAt 48) 0 12 4 (@segment_join (checkAt 48) 0 8 4 (@segment_join (checkAt 48) 0 4 4 row48_0 row48_4) row48_8) row48_12) row48_16) row48_20) row48_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_0 : segmentCheck (checkAt 49) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_4 : segmentCheck (checkAt 49) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_8 : segmentCheck (checkAt 49) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_12 : segmentCheck (checkAt 49) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_16 : segmentCheck (checkAt 49) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_20 : segmentCheck (checkAt 49) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_24 : segmentCheck (checkAt 49) 24 2 = true := by decide +kernel

theorem lane49 : passRow 49 = true :=
  lane_segment (@segment_join (checkAt 49) 0 24 2 (@segment_join (checkAt 49) 0 20 4 (@segment_join (checkAt 49) 0 16 4 (@segment_join (checkAt 49) 0 12 4 (@segment_join (checkAt 49) 0 8 4 (@segment_join (checkAt 49) 0 4 4 row49_0 row49_4) row49_8) row49_12) row49_16) row49_20) row49_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_0 : segmentCheck (checkAt 50) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_4 : segmentCheck (checkAt 50) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_8 : segmentCheck (checkAt 50) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_12 : segmentCheck (checkAt 50) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_16 : segmentCheck (checkAt 50) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_20 : segmentCheck (checkAt 50) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_24 : segmentCheck (checkAt 50) 24 1 = true := by decide +kernel

theorem lane50 : passRow 50 = true :=
  lane_segment (@segment_join (checkAt 50) 0 24 1 (@segment_join (checkAt 50) 0 20 4 (@segment_join (checkAt 50) 0 16 4 (@segment_join (checkAt 50) 0 12 4 (@segment_join (checkAt 50) 0 8 4 (@segment_join (checkAt 50) 0 4 4 row50_0 row50_4) row50_8) row50_12) row50_16) row50_20) row50_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_0 : segmentCheck (checkAt 51) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_4 : segmentCheck (checkAt 51) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_8 : segmentCheck (checkAt 51) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_12 : segmentCheck (checkAt 51) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_16 : segmentCheck (checkAt 51) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_20 : segmentCheck (checkAt 51) 20 4 = true := by decide +kernel

theorem lane51 : passRow 51 = true :=
  lane_segment (@segment_join (checkAt 51) 0 20 4 (@segment_join (checkAt 51) 0 16 4 (@segment_join (checkAt 51) 0 12 4 (@segment_join (checkAt 51) 0 8 4 (@segment_join (checkAt 51) 0 4 4 row51_0 row51_4) row51_8) row51_12) row51_16) row51_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_0 : segmentCheck (checkAt 52) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_4 : segmentCheck (checkAt 52) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_8 : segmentCheck (checkAt 52) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_12 : segmentCheck (checkAt 52) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_16 : segmentCheck (checkAt 52) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_20 : segmentCheck (checkAt 52) 20 3 = true := by decide +kernel

theorem lane52 : passRow 52 = true :=
  lane_segment (@segment_join (checkAt 52) 0 20 3 (@segment_join (checkAt 52) 0 16 4 (@segment_join (checkAt 52) 0 12 4 (@segment_join (checkAt 52) 0 8 4 (@segment_join (checkAt 52) 0 4 4 row52_0 row52_4) row52_8) row52_12) row52_16) row52_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_0 : segmentCheck (checkAt 53) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_4 : segmentCheck (checkAt 53) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_8 : segmentCheck (checkAt 53) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_12 : segmentCheck (checkAt 53) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_16 : segmentCheck (checkAt 53) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_20 : segmentCheck (checkAt 53) 20 2 = true := by decide +kernel

theorem lane53 : passRow 53 = true :=
  lane_segment (@segment_join (checkAt 53) 0 20 2 (@segment_join (checkAt 53) 0 16 4 (@segment_join (checkAt 53) 0 12 4 (@segment_join (checkAt 53) 0 8 4 (@segment_join (checkAt 53) 0 4 4 row53_0 row53_4) row53_8) row53_12) row53_16) row53_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_0 : segmentCheck (checkAt 54) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_4 : segmentCheck (checkAt 54) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_8 : segmentCheck (checkAt 54) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_12 : segmentCheck (checkAt 54) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_16 : segmentCheck (checkAt 54) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_20 : segmentCheck (checkAt 54) 20 1 = true := by decide +kernel

theorem lane54 : passRow 54 = true :=
  lane_segment (@segment_join (checkAt 54) 0 20 1 (@segment_join (checkAt 54) 0 16 4 (@segment_join (checkAt 54) 0 12 4 (@segment_join (checkAt 54) 0 8 4 (@segment_join (checkAt 54) 0 4 4 row54_0 row54_4) row54_8) row54_12) row54_16) row54_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_0 : segmentCheck (checkAt 55) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_4 : segmentCheck (checkAt 55) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_8 : segmentCheck (checkAt 55) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_12 : segmentCheck (checkAt 55) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_16 : segmentCheck (checkAt 55) 16 4 = true := by decide +kernel

theorem lane55 : passRow 55 = true :=
  lane_segment (@segment_join (checkAt 55) 0 16 4 (@segment_join (checkAt 55) 0 12 4 (@segment_join (checkAt 55) 0 8 4 (@segment_join (checkAt 55) 0 4 4 row55_0 row55_4) row55_8) row55_12) row55_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_0 : segmentCheck (checkAt 56) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_4 : segmentCheck (checkAt 56) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_8 : segmentCheck (checkAt 56) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_12 : segmentCheck (checkAt 56) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_16 : segmentCheck (checkAt 56) 16 3 = true := by decide +kernel

theorem lane56 : passRow 56 = true :=
  lane_segment (@segment_join (checkAt 56) 0 16 3 (@segment_join (checkAt 56) 0 12 4 (@segment_join (checkAt 56) 0 8 4 (@segment_join (checkAt 56) 0 4 4 row56_0 row56_4) row56_8) row56_12) row56_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_0 : segmentCheck (checkAt 57) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_4 : segmentCheck (checkAt 57) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_8 : segmentCheck (checkAt 57) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_12 : segmentCheck (checkAt 57) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_16 : segmentCheck (checkAt 57) 16 2 = true := by decide +kernel

theorem lane57 : passRow 57 = true :=
  lane_segment (@segment_join (checkAt 57) 0 16 2 (@segment_join (checkAt 57) 0 12 4 (@segment_join (checkAt 57) 0 8 4 (@segment_join (checkAt 57) 0 4 4 row57_0 row57_4) row57_8) row57_12) row57_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_0 : segmentCheck (checkAt 58) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_4 : segmentCheck (checkAt 58) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_8 : segmentCheck (checkAt 58) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_12 : segmentCheck (checkAt 58) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_16 : segmentCheck (checkAt 58) 16 1 = true := by decide +kernel

theorem lane58 : passRow 58 = true :=
  lane_segment (@segment_join (checkAt 58) 0 16 1 (@segment_join (checkAt 58) 0 12 4 (@segment_join (checkAt 58) 0 8 4 (@segment_join (checkAt 58) 0 4 4 row58_0 row58_4) row58_8) row58_12) row58_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_0 : segmentCheck (checkAt 59) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_4 : segmentCheck (checkAt 59) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_8 : segmentCheck (checkAt 59) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_12 : segmentCheck (checkAt 59) 12 4 = true := by decide +kernel

theorem lane59 : passRow 59 = true :=
  lane_segment (@segment_join (checkAt 59) 0 12 4 (@segment_join (checkAt 59) 0 8 4 (@segment_join (checkAt 59) 0 4 4 row59_0 row59_4) row59_8) row59_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_0 : segmentCheck (checkAt 60) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_4 : segmentCheck (checkAt 60) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_8 : segmentCheck (checkAt 60) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_12 : segmentCheck (checkAt 60) 12 3 = true := by decide +kernel

theorem lane60 : passRow 60 = true :=
  lane_segment (@segment_join (checkAt 60) 0 12 3 (@segment_join (checkAt 60) 0 8 4 (@segment_join (checkAt 60) 0 4 4 row60_0 row60_4) row60_8) row60_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_0 : segmentCheck (checkAt 61) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_4 : segmentCheck (checkAt 61) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_8 : segmentCheck (checkAt 61) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_12 : segmentCheck (checkAt 61) 12 2 = true := by decide +kernel

theorem lane61 : passRow 61 = true :=
  lane_segment (@segment_join (checkAt 61) 0 12 2 (@segment_join (checkAt 61) 0 8 4 (@segment_join (checkAt 61) 0 4 4 row61_0 row61_4) row61_8) row61_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_0 : segmentCheck (checkAt 62) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_4 : segmentCheck (checkAt 62) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_8 : segmentCheck (checkAt 62) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_12 : segmentCheck (checkAt 62) 12 1 = true := by decide +kernel

theorem lane62 : passRow 62 = true :=
  lane_segment (@segment_join (checkAt 62) 0 12 1 (@segment_join (checkAt 62) 0 8 4 (@segment_join (checkAt 62) 0 4 4 row62_0 row62_4) row62_8) row62_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_0 : segmentCheck (checkAt 63) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_4 : segmentCheck (checkAt 63) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_8 : segmentCheck (checkAt 63) 8 4 = true := by decide +kernel

theorem lane63 : passRow 63 = true :=
  lane_segment (@segment_join (checkAt 63) 0 8 4 (@segment_join (checkAt 63) 0 4 4 row63_0 row63_4) row63_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_0 : segmentCheck (checkAt 64) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_4 : segmentCheck (checkAt 64) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_8 : segmentCheck (checkAt 64) 8 3 = true := by decide +kernel

theorem lane64 : passRow 64 = true :=
  lane_segment (@segment_join (checkAt 64) 0 8 3 (@segment_join (checkAt 64) 0 4 4 row64_0 row64_4) row64_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_0 : segmentCheck (checkAt 65) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_4 : segmentCheck (checkAt 65) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_8 : segmentCheck (checkAt 65) 8 2 = true := by decide +kernel

theorem lane65 : passRow 65 = true :=
  lane_segment (@segment_join (checkAt 65) 0 8 2 (@segment_join (checkAt 65) 0 4 4 row65_0 row65_4) row65_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_0 : segmentCheck (checkAt 66) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_4 : segmentCheck (checkAt 66) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_8 : segmentCheck (checkAt 66) 8 1 = true := by decide +kernel

theorem lane66 : passRow 66 = true :=
  lane_segment (@segment_join (checkAt 66) 0 8 1 (@segment_join (checkAt 66) 0 4 4 row66_0 row66_4) row66_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_0 : segmentCheck (checkAt 67) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_4 : segmentCheck (checkAt 67) 4 4 = true := by decide +kernel

theorem lane67 : passRow 67 = true :=
  lane_segment (@segment_join (checkAt 67) 0 4 4 row67_0 row67_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_0 : segmentCheck (checkAt 68) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_4 : segmentCheck (checkAt 68) 4 3 = true := by decide +kernel

theorem lane68 : passRow 68 = true :=
  lane_segment (@segment_join (checkAt 68) 0 4 3 row68_0 row68_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row69_0 : segmentCheck (checkAt 69) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row69_4 : segmentCheck (checkAt 69) 4 2 = true := by decide +kernel

theorem lane69 : passRow 69 = true :=
  lane_segment (@segment_join (checkAt 69) 0 4 2 row69_0 row69_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row70_0 : segmentCheck (checkAt 70) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row70_4 : segmentCheck (checkAt 70) 4 1 = true := by decide +kernel

theorem lane70 : passRow 70 = true :=
  lane_segment (@segment_join (checkAt 70) 0 4 1 row70_0 row70_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row71_0 : segmentCheck (checkAt 71) 0 4 = true := by decide +kernel

theorem lane71 : passRow 71 = true :=
  lane_segment row71_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row72_0 : segmentCheck (checkAt 72) 0 3 = true := by decide +kernel

theorem lane72 : passRow 72 = true :=
  lane_segment row72_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row73_0 : segmentCheck (checkAt 73) 0 2 = true := by decide +kernel

theorem lane73 : passRow 73 = true :=
  lane_segment row73_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row74_0 : segmentCheck (checkAt 74) 0 1 = true := by decide +kernel

theorem lane74 : passRow 74 = true :=
  lane_segment row74_0

set_option maxHeartbeats 3000000 in
theorem all_lanes : ∀ y : Fin 75, passRow y.val=true := by
  intro y
  fin_cases y
  · exact lane0
  · exact lane1
  · exact lane2
  · exact lane3
  · exact lane4
  · exact lane5
  · exact lane6
  · exact lane7
  · exact lane8
  · exact lane9
  · exact lane10
  · exact lane11
  · exact lane12
  · exact lane13
  · exact lane14
  · exact lane15
  · exact lane16
  · exact lane17
  · exact lane18
  · exact lane19
  · exact lane20
  · exact lane21
  · exact lane22
  · exact lane23
  · exact lane24
  · exact lane25
  · exact lane26
  · exact lane27
  · exact lane28
  · exact lane29
  · exact lane30
  · exact lane31
  · exact lane32
  · exact lane33
  · exact lane34
  · exact lane35
  · exact lane36
  · exact lane37
  · exact lane38
  · exact lane39
  · exact lane40
  · exact lane41
  · exact lane42
  · exact lane43
  · exact lane44
  · exact lane45
  · exact lane46
  · exact lane47
  · exact lane48
  · exact lane49
  · exact lane50
  · exact lane51
  · exact lane52
  · exact lane53
  · exact lane54
  · exact lane55
  · exact lane56
  · exact lane57
  · exact lane58
  · exact lane59
  · exact lane60
  · exact lane61
  · exact lane62
  · exact lane63
  · exact lane64
  · exact lane65
  · exact lane66
  · exact lane67
  · exact lane68
  · exact lane69
  · exact lane70
  · exact lane71
  · exact lane72
  · exact lane73
  · exact lane74

set_option maxHeartbeats 1500000 in
theorem numerical37 :
  let k : ℕ := 37
  let n := k+k
  let C (r s : ℕ) : ℝ := r.choose s
  ∀ F : ℕ → ℕ → ℕ → ℝ,
    (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
    F 0 0 0=1 →
    (∀ x y z, F x y z=F y x z) →
    (∀ x y z, F x y z=F x z y) →
    (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
    (∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      let L (p : ℕ) (f : ℕ → ℝ) :=
        ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
      let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
        ∑ a ∈ range (c+1), C (p-b) a *
          ∑ i ∈ range (c-a+1), C b i *
            ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
              (let j := c-(a+i+t)
               C (n-q-b) j * (f (t+j) * g (i+j)))
      let R (p : ℕ) (f : ℕ → ℝ) :=
        (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
      let B := K c k u v
      (∀ b, 0<b → b<c → B b=0) →
      0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
        2*h * (L k v * F 0 0 k / C n k) + R c u + R k v +
        2*((B 0 + B c) * F 0 c k / (C n c * C n k))) →
    F k 0 0 ≤ C n k := by
  dsimp only
  intro F hz h0 h12 h23 rows sq
  have mass : 0 ≤ Mass3 74 F extra37 := by
    simp only [extra37, Mass3_add]
    exact (add_nonneg (add_nonneg (testNorm_scalar norm37by1 norm37by1_valid F h0 sq)
      (testNorm_scalar norm37by5 norm37by5_valid F h0 sq))
      (testNorm_scalar norm37by7 norm37by7_valid F h0 sq))
  exact norm_dual (by decide : 74 ≤ 78) (by decide : 37 ≤ 74) F extra37 mass hz h0 h12 h23 rows
    price tax coeff (by decide +kernel) (by
      have hw := all_lanes
      unfold passRow at hw
      rw [screen_extra] at hw
      exact hw)

end Cut37

end ScalarDual

theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1.H3 := by
  exact ScalarDual.Cut37.numerical37
