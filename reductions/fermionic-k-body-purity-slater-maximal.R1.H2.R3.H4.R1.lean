import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3

-- Reduction fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1 of step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4
-- Credit: @0thomas
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400483
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/fermionic-k-body-purity-slater-maximal.R1.lean

/- Equal cuts in fermion purity

Part I proves balanced39 without any remaining hypotheses. It uses
the joint dual criterion of @bigdog69-lab and the Johnson expansion
of @mrjohnson27, following Aquila, https://hexagonmath.org/2612.05730.
The witness below is specific to the 78-particle case. The checker
reconstructs the integers and verifies every sign by exact arithmetic.

Part II treats all sizes. The signed subset expansion has no terms
past the largest difference between occupied configurations. The
centre of the three-term recurrence gives a closed formula. Thus
an obstruction requires a pair of configurations whose separation
passes a strict binomial test.

Part III reduces the remaining cases to an overlap inequality between
the two sectors of one orbital. At a first failure in support size,
both sectors satisfy the bound. Moreover the sum of their individual
purity ratios must exceed 3/2. Compressing one marginal to the support
of the other forces a pattern of three configurations. For instance
this settles the case of one electron per orbital group, without a
dimension bound. Conversely the determinant inequality
in each step follows from the original bound by scaling, so there is
no relaxation to potentially nonphysical numerical data. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace ExteriorCuts
open Finset SimpleGraph

/- Multiplication of signed numbers in a sufficiently large base computes
the dot product. The lower digits may borrow, so round before reducing. -/
set_option maxHeartbeats 2400000 in
theorem centre (m : ℕ) (g v : ℕ → ℤ) (B : ℤ)
    (hm : m ≤ 78) (hB : B = 2^512)
    (hg : ∀ i ≤ m, |g i| ≤ 2^220) (hv : ∀ i ≤ m, |v i| ≤ 2^241) :
    ((((∑ i ∈ range (m+1), g i * B^(m-i)) * (∑ i ∈ range (m+1), v i * B^i) +
      B^m / 2) / B^m + B / 2) % B - B / 2) =
      ∑ i ∈ range (m+1), g i * v i := by
  let R := range (m+1)
  let A : ℤ := 2^461
  have ha : 0 < A := pow_pos (by decide : (0:ℤ)<2) 461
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




/- The packed integer is evaluated in base 2^512. The exponent 512
allows both the coefficient bound and carry from all lower positions. -/
set_option maxHeartbeats 3200000 in
theorem value_correct (m h i : ℕ) (g : ℕ → ℤ)
    (hm : m+h ≤ 78) (hi : i ≤ m) (hg : ∀ j ≤ m, |g j| ≤ 2^220) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
  let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
  let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
  let radix (i : ℕ) : ℤ := ((1 <<< (512*i) : ℕ) : ℤ)
  let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
  let halfPoly (h i r : ℕ) : ℕ :=
    totalN ((i+2-r)/2) fun k =>
      let j := k*2+r
      (bin i j * bin (h+i) j) <<< (512*j)
  let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
  let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
  let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 512 : ℕ)+1)^(m-i):ℕ):ℤ)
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
  let B : ℤ := 2^512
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
  have factor : ((((1 <<< 512 : ℕ)+1)^(m-i):ℕ):ℤ)=(B+1)^(m-i) := by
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




/-- Any finite signed sequence admits a representation of the form
used by the parent dual test. No bound on a chosen optimizer is assumed. -/
theorem realize (g : ℕ → ℤ) (q : ℕ) :
    ∃ p : ℕ × ℕ, ∀ b < q,
      (if p.1=0 then (0:ℤ) else
        (((p.2 >>> (p.1*b)) % (1 <<< p.1) : ℕ) : ℤ) -
          ((1 <<< (p.1-1) : ℕ) : ℤ)) = g b := by
  let r := ∑ b ∈ range q, (g b).natAbs
  let B := 2^(r+1)
  have hB : 0 < B := by unfold B; positivity
  have pack (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < B) :
      ∃ v : ℕ, ∀ i < n, v / B^i % B = d i := by
    induction n generalizing d with
    | zero => exact ⟨0,fun _ h => False.elim (by omega)⟩
    | succ n ih =>
      have hd0 := hd 0 (by omega)
      obtain ⟨v,hv⟩ := ih (fun i => d (i+1)) (fun i hi => hd _ (by omega))
      refine ⟨d 0 + B*v,?_⟩
      intro i hi
      cases i with
      | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd0]
      | succ i =>
        rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt hd0,zero_add]
        exact hv i (by omega)
  let d (b : ℕ) := (g b + ((2^r:ℕ):ℤ)).toNat
  have hh (b : ℕ) (hb : b<q) : (g b).natAbs < 2^r := by
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n:=r))
    exact single_le_sum (f:=fun a => (g a).natAbs)
      (fun a _ => Nat.zero_le _) (mem_range.mpr hb)
  obtain ⟨v,hv⟩ := pack q d (by
    intro b hb
    have := hh b hb
    unfold d B
    rw [pow_succ]
    generalize (2^r:ℕ) = a at *
    omega)
  refine ⟨(r+1,v),?_⟩
  intro b hb
  have h : (g b).natAbs < 2^r := hh b hb
  simp only [Nat.succ_ne_zero,if_false,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,one_mul,Nat.succ_sub_one,pow_mul]
  change ((v / B^b % B : ℕ) : ℤ) - ((2^r:ℕ):ℤ) = g b
  rw [hv b hb]
  unfold d
  generalize (2^r:ℕ) = a at *
  omega




/- Transfer the faster arithmetic to the original simultaneous certificate.
This reuses the parent proof of the physical inequality in full. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem efficient {n k : ℕ} (hn : n ≤ 78) (hk : k ≤ n) (D : ℕ → ℕ → ℕ → ℝ)
    (normD : D 0 0 0 = 1)
    (d12 : ∀ x y z, D x y z = D y x z) (d23 : ∀ x y z, D x y z = D x z y)
    (rows : ∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), D y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*D y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
  let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
  let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
  let every (q : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i z => z && f i) q
  let radix (i : ℕ) : ℤ := ((1 <<< (512*i) : ℕ) : ℤ)
  let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
  let halfPoly (h i r : ℕ) : ℕ :=
    totalN ((i+2-r)/2) fun k =>
      let j := k*2+r
      (bin i j * bin (h+i) j) <<< (512*j)
  let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
  let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
  let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 512 : ℕ)+1)^(m-i):ℕ):ℤ)
  let value (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    (((rev m g * block m h i + radix m / 2) / radix m + radix 1 / 2) % radix 1) - radix 1 / 2
  let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    (every (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 220))) &&
    (every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ value m (y-x) i g))
  let entry (n : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
    if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then P y x b else 0
  let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ := if n ≤ y+y then T y else 0
  let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
    (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))
  let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
    (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)
  let excess (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
    entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)
  let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
    G x y z + G y x z + G y z x + G z y x + G z x y + G x z y
  let lane (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (y : ℕ) : Bool :=
    (every (min y (n-y)+1) fun x => test (n-y) y x (P y x) (charge n T y)) &&
    (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
  (∃ S : ℕ, ∃ T : ℕ → ℕ, ∃ P : (ℕ → ℕ → ℕ → ℤ), 0 < S ∧
    ∀ y : Fin (n+1), lane n k S T P y.val=true) → D k 0 0 ≤ (n.choose k:ℝ) := by
  intro fac bin total every radix totalN halfPoly poly rev block value test
    entry charge origin baseline excess orbit lane
  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    total (i+1) fun j =>
      ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
        total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)
  let previous (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)
  have every_iff (m : ℕ) (f : ℕ → Bool) : every m f=true ↔ ∀ i < m, f i=true := by
    induction m with
    | zero => simp [every]
    | succ m ih =>
      change (every m f && f m)=true ↔ _
      rw [Bool.and_eq_true,ih]
      constructor
      · rintro ⟨hl,hr⟩ i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
        · exact hl i h
        · exact hr
      · exact fun h => ⟨fun i hi => h i (by omega),h m (by omega)⟩
  have total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total n f + f n = _
      rw [ih,sum_range_succ]
  rintro ⟨S,T,P,hS,h⟩
  choose A hA using fun (y x : ℕ) => realize (P y x) (n+1)
  let F (y x b : ℕ) : ℤ :=
    if (A y x).1 = 0 then 0 else
      ((((A y x).2 >>> ((A y x).1*b)) % (1 <<< (A y x).1) : ℕ) : ℤ) -
        ((1 <<< ((A y x).1-1) : ℕ) : ℤ)
  have he (y x b : ℕ) (hb : b ≤ n) : F y x b = P y x b := hA y x b (by omega)
  have hor : entry n F = entry n P := by
    funext x y b
    unfold entry
    split
    · exact he y x b (by omega)
    · rfl
  have hex : excess n k S T F = excess n k S T P := by
    unfold excess
    rw [hor]
  apply FermionJoint.dual hk D normD d12 d23 rows
  refine ⟨S,T,A,hS,?_⟩
  intro y
  change ((every (min y.val (n-y.val)+1) fun x =>
        previous (n-y.val) y.val x (F y.val x) (charge n T y.val)) &&
      (every (min y.val (n-y.val)+1) fun b => every (b+1) fun x =>
        decide (orbit (excess n k S T F) x b y.val = 0)))=true
  have ha := h y
  unfold lane at ha
  rw [Bool.and_eq_true] at ha
  rw [Bool.and_eq_true,hex]
  refine ⟨?_,ha.2⟩
  let m := n-y.val
  let R := charge n T y.val
  refine (every_iff (min y.val m+1) (fun x => previous m y.val x (F y.val x) R)).mpr ?_
  intro x hx
  have htest := (every_iff (min y.val m+1) (fun x => test m y.val x (P y.val x) R)).mp ha.1 x hx
  unfold test at htest
  rw [Bool.and_eq_true] at htest
  have hmag := (every_iff (m+1) (fun b => decide ((P y.val x b).natAbs ≤ (1 <<< 220)))).mp htest.1
  have hval := (every_iff (m+1) (fun i =>
      if x=y.val ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (R:ℤ) else 0) ≤ value m (y.val-x) i (P y.val x)))).mp htest.2
  have hm : m + (y.val-x) ≤ 78 := by unfold m; omega
  have hg (b : ℕ) (hb : b ≤ m) : |P y.val x b| ≤ 2^220 := by
    have hu := of_decide_eq_true (hmag b (by dsimp [m] at hb; omega))
    rw [Nat.shiftLeft_eq,one_mul] at hu
    rw [← Int.natCast_natAbs]
    exact_mod_cast hu
  refine (every_iff (m+1) (fun i =>
      if x=y.val ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (R:ℤ) else 0) ≤ weight m (y.val-x) i (F y.val x)))).mpr ?_
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ hi
  have hw : weight m (y.val-x) i (F y.val x) = weight m (y.val-x) i (P y.val x) := by
    simp only [weight,total_eq]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    apply sum_congr rfl
    intro t ht
    have htm := mem_range.mp ht
    rw [he y.val x (j+t) (by unfold m at *; omega)]
  have heq : value m (y.val-x) i (P y.val x) = weight m (y.val-x) i (P y.val x) :=
    value_correct m (y.val-x) i (P y.val x) hm hi' hg
  change (if x=y.val ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (charge n T y.val:ℤ) else 0) ≤
      weight m (y.val-x) i (F y.val x)))=true
  rw [hw,← heq]
  exact hval i hi



/- The data is stored in packets indexed by y. Each has a table of
41-bit records giving the offset, field widths and correction location
for each row x, and one integer payload. The first entry of the row is
exact. Each later independent entry is a signed mantissa times a power
of two, with one optional correction transferred from another row.
Permutation identities recover the other entries. This compression is
only for the witness. The sign and orbit tests apply to the decoded
integers with no assumptions about how they were found.

The predicate for each y is closed before the case split. This lets
the kernel check each row in isolation. -/

set_option maxRecDepth 35000 in
set_option maxHeartbeats 80000000 in
theorem collect_lanes
    (p : ℕ × (ℕ → ℕ) × (ℕ → ℕ → ℕ → ℤ))
    (h : ∀ v : Fin 79,
     let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
     let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
     let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
     let every (q : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i z => z && f i) q
     let radix (i : ℕ) : ℤ := ((1 <<< (512*i) : ℕ) : ℤ)
     let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
     let halfPoly (h i r : ℕ) : ℕ :=
       totalN ((i+2-r)/2) fun k =>
         (bin i (k*2+r) * bin (h+i) (k*2+r)) <<< (512*(k*2+r))
     let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
     let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
     let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 512 : ℕ)+1)^(m-i):ℕ):ℤ)
     let value (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
       (((rev m g * block m h i + radix m / 2) / radix m + radix 1 / 2) % radix 1) - radix 1 / 2
     let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
       (every (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 220))) &&
       (every (m+1) fun i =>
         if x=y ∧ i%2 ≠ x%2 then true
         else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ value m (y-x) i g))
     let entry (n : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
       if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then P y x b else 0
     let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ := if n ≤ y+y then T y else 0
     let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
       (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))
     let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
       (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)
     let excess (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
       entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)
     let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
       G x y z + G y x z + G y z x + G z y x + G z x y + G x z y
     let lane (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (y : ℕ) : Bool :=
       (every (min y (n-y)+1) fun x => test (n-y) y x (P y x) (charge n T y)) &&
       (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
     0 < p.1 ∧ lane 78 39 p.1 p.2.1 p.2.2 v.val=true) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
  let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
  let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
  let every (q : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i z => z && f i) q
  let radix (i : ℕ) : ℤ := ((1 <<< (512*i) : ℕ) : ℤ)
  let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
  let halfPoly (h i r : ℕ) : ℕ :=
    totalN ((i+2-r)/2) fun k =>
      (bin i (k*2+r) * bin (h+i) (k*2+r)) <<< (512*(k*2+r))
  let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
  let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
  let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 512 : ℕ)+1)^(m-i):ℕ):ℤ)
  let value (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    (((rev m g * block m h i + radix m / 2) / radix m + radix 1 / 2) % radix 1) - radix 1 / 2
  let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    (every (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 220))) &&
    (every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ value m (y-x) i g))
  let entry (n : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
    if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then P y x b else 0
  let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ := if n ≤ y+y then T y else 0
  let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
    (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))
  let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
    (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)
  let excess (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
    entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)
  let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
    G x y z + G y x z + G y z x + G z y x + G z x y + G x z y
  let lane (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (y : ℕ) : Bool :=
    (every (min y (n-y)+1) fun x => test (n-y) y x (P y x) (charge n T y)) &&
    (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
  ∃ S : ℕ, ∃ T : ℕ → ℕ, ∃ P : (ℕ → ℕ → ℕ → ℤ), 0 < S ∧
    ∀ y : Fin 79, lane 78 39 S T P y.val=true := by
  intro fac bin total every radix totalN halfPoly poly rev block value test
    entry charge origin baseline excess orbit lane
  exact ⟨p.1, p.2.1,p.2.2,(h 0).1,fun v => (h v).2⟩

set_option maxRecDepth 35000 in
set_option maxHeartbeats 80000000 in
theorem certificate :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
  let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
  let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
  let every (q : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i z => z && f i) q
  let radix (i : ℕ) : ℤ := ((1 <<< (512*i) : ℕ) : ℤ)
  let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
  let halfPoly (h i r : ℕ) : ℕ :=
    totalN ((i+2-r)/2) fun k =>
      (bin i (k*2+r) * bin (h+i) (k*2+r)) <<< (512*(k*2+r))
  let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
  let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
  let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 512 : ℕ)+1)^(m-i):ℕ):ℤ)
  let value (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    (((rev m g * block m h i + radix m / 2) / radix m + radix 1 / 2) % radix 1) - radix 1 / 2
  let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    (every (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 220))) &&
    (every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ value m (y-x) i g))
  let entry (n : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
    if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then P y x b else 0
  let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ := if n ≤ y+y then T y else 0
  let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
    (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))
  let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
    (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)
  let excess (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (x y b : ℕ) : ℤ :=
    entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)
  let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
    G x y z + G y x z + G y z x + G z y x + G z x y + G x z y
  let lane (n k S : ℕ) (T : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℤ) (y : ℕ) : Bool :=
    (every (min y (n-y)+1) fun x => test (n-y) y x (P y x) (charge n T y)) &&
    (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
  ∃ S : ℕ, ∃ T : ℕ → ℕ, ∃ P : (ℕ → ℕ → ℕ → ℤ), 0 < S ∧
    ∀ y : Fin 79, lane 78 39 S T P y.val=true := by
  refine collect_lanes (
    let S : ℕ := 21778071482940061661655974875633165533184
    let T (y : ℕ) : ℕ := if 39 ≤ y then (89161894267599074046064533617062763941790614166134902269459832510041602555363916892387052376464251610486188642140605828124076947144531232623971214199343525102793956975897035932495470056479142877256843988110434955353066529797828565449281454665629457025426600718370920492752728885913000805121006740546645304939547328006515048746693530316771551244097789271474142545562069515119627895255790283309149046213398948932992146246793599364940021847133291672966102156659718978600669995979878365645816213510337054083434151075517742129452260590016225463268563662808324532355923239343876491452436470855431414380780210216563644751625862638031757261386083814736755671549562813905257497210233854911715292928643252852023637369073965424017400294231229626244841075996171103307073637338602833838645086362558598515086496415699286977475458791241418287762145135215952938373319676070596135372225339191644361825124731025873445326073934615065017653251977876269377685633134754388150958448690651000174809182223570669043978776919679868560795190048890285378317289206499850893137261946608072227218237208715386254227139751983152902841354689590356081592836601005322532623131788959423161432402833151458852693859636396852047923784711769033898051296413348202599499604000166119860842229470504719583916304788114518709440827889856020008916521502462761124354234529651575262440376189230896659872347727693957924446083646914577989663682567478868119112708205306207541414890091214816386084191621894587781100754525007195956423744761416946021206506493622925190357049574822784669391821084785080636622429409075976067712515753817239159456084946770882401909167215982524765109823788411791806498789355849266858793980892812737424279371336727155955657405558058331277470884026648944673806106214758666735200927364649103563105314221587302469314650285362973438476421706619043340186156916253626842091159946659813551196653051485973121526360705908960956676921046080217831315395050140601473609294504244211242053320751432390161334657691121832735775150434774320217942575940305955601478134407164374781196516762907438170717481415587226395795211310633613383277894541310932512102753300280349873295443077453248768097041196604306592623220575610028804044844416228505715195310738583255241358728532150072762154094370420928667626817119604530631207396212164619569563734971668804489619229442794684951087014273829351156785521016232024570049816408685682885199691727085464480124334426669768565115925404767886659026944 >>> (208*(y-39))) % (1 <<< 208) else 0
    let packet (y : ℕ) : ℕ × ℕ :=
      if y<39 then
        if y<19 then
          if y<9 then
            if y<4 then
              if y<2 then
                if y<1 then
                  (13238272, 4981565700456298305229214859221156545769355371278255365526299)
                else
                  (728506887075516448768, 24563800599540666966493486196800330451234194757112483939121213453279475588530725337400891648348424329001888250848005638774744393025488912241010389353170656199238275646063414285706308328489318908353459995495754544161401118965197103845806602644716933396000316128162558488253199930923087295474558257032597425300751881824710432399770228055975465202773361668949893768211107265632664827299119216672389030373087232328883800868481761743980017531137622653809916497881550561659273931081583693748675926187325143439254177373532333134029268455084536492897280898590162796503467125187764598605079776593782980496632043445796095925068014662520267307208251328763231680262973328473123315345572695826341243812280160566292578456437524770092214425154009126994404791688696041272168591025604839675555481457751127299655913009158355715574929816196757778681937054423519615898046426034848043810647709306350189743476662592712552555247668001920439406184350145858517443671862387570658830141621333679909199043378795734973651719699182475188263973225866629869031975115953940598445804420618309863411272094661960347370749541265643746579445658173962319550959007688796025001336701443932460097153508623154177043392975630253242784619406362324063849370757740261367089595748246055649419479236473908919122092141678010490214200258487265141319087947776)
              else
                if y<3 then
                  (1355136867316941221366182323486720, 51331989412653681264527780912706834879949145401938107627362470851262867648678486532720717301425586589926362939191097966218462705266746060681767730572428583087025840296221709759537909679711084126259557186938712080743057179349383202720231422901722319350151741393141183567195861858203840835576250228012456888196466485204292966018649921293979382647283787369798736873267237161609021412667259488399525562308563630498347162783537178125599447931846336616576386554914854760961893920541237751448486547881204560933679586006874108271344333627768481870193455134288228367472629964777706694724611304524985981995355726741213418064762856912571003672002582179449696913053234136585103671914102593020402534073036788731365515295050560430404764845180585821153971222806964971050256415090111683584974055570719412896198021389114244845613065306726466200429416919863666133348765288168340530958626831669817654207411334291670054463302176762555510195489352062156495260810461721991612455782217743439888091751440945720645578225396368954258454948192850159770414524792399894062063937797230713852102515638986368070824560940214632214591734574681746624617272657602087249090891087579869682707362800594971547173944810700056682857314585749953320106812990604869087528158323529806691882442339380372077284424324139027657908882173665096278085558582915406639659777572119181248031125481759684600440977930930770720404919167110405331532957873468191192505111758835455597799232710318865148810425739266690860232090491155090088069279777089210985149037310712423221007762269201774711441861942685691641403444608606285664586353728136934451459485063712145235091500945087064955848643573345364740539211529821784781132736953873238461915310640502066264616299575228847010189437316903075378626560)
                else
                  (3150738036223383339055430613466047054792491008, 46000218071596471792981017789734509613069840348399044440541865570421367713267009128946489160219337290810871915477568928332761939108212443829644257578722996449659795851040449177120634610877401603181112254406520759882021683997412917061759098290066784329114245842278226396367793997401911810352567299650087176331957773532164431237457582507768884257746578820246355198678245053282537807756286691857535630948484088789194783524935860771151663583630232530535609269222370218456690456886930665795470475591338276120201189729502173392024341166447418899850665630300890891150849058769372888211399497231528452177681186229013560645449308295864374321521460885979852756391205780376472008327868593917525124926971719543697046972602042774075157692658679851384500534141517767864901586219684010369089310086513937596748760768037072758524160448640667587927035182794665313224835468592314458951629437077426102119345256222885952882455712364821424113297479719483112214715454152791161200585737364754306001092077607836593594841763033720069470913061616378030769833697715214240815106280398297680204933042953991822882682795764156916867117530044033060990555395842824783944164639079992773007129090430054034424821901853882854157624509735191309192683352465091780884261789871393556978456331254934596206238535621104638550773606309570742909401459730070150102864466395455770381846968290824337051133811681555390509431623352861767235302749886115055794625062186174620614526949269054637947524719485326700330309438202806463914008366593209231958199440964600214141091920651978779227411217700319939056426445657187686476734428582740709623619186201552614812279646048961164126155847710247133925493932959768220024741798608400783688732496668033090050551307330247598473538951401851870956784787329526069582016636353388053794581987681530028863859672372292534681904068170774639688489584112962766200987641183639925736114759968953132883666058840422665778176238264154552366581495295203615252592745759860445517356606490932132574307778167101199031552968183660522252052188810668436160732397177734950217976139164836993679851431401628828853734910733157958306002859491916009191635235224910479518501528514978692261137592192598588290908352620636200565630585641428515307259595583611281637327297668681328451783226730800242087093814337437993715037239249752736417115771120635099901373448192)
            else
              if y<6 then
                if y<5 then
                  (6527073631522803324017817887884278808503486222182875922432, 14824547606290367263024462008867083531369383439211010855507188308344637493965631741388792013043501834006927727917587435205393511222006769945903467211067820563757860142670031847371416523306542691559983942184981243934716040798153668464483924774022581166072370432843565541759870944576186794184483814295486760960581393877496901950265436254892962469437042908367060469388111617786969391783463613801409603982829980477936537895425977300864317999668781322125596580260973210007555508332339189524572499380383322123879756008281377205038993156785862213357320198890011504521036303962878249824576000262098836887453566078554308682828589228462943596902198154268873819460814216155999739282725825115586833373393885767181679119995411682118874672445085599776230300705773433305024519262400298395213905447510138341944541557008153201760499556602419008364798957090783015193972065332375549356010282103974745696985477932430490729463711474346110858304004996775656110794330751921553942120150499240563310715902025902372432054171492486032567764147802039896563079407915715651358728184169033983517615899820399947764132837868990079706900862582753486528677695066183714936738836539754772608089481470396270759608590751507034293658064983262098671430893468895786972580119504838889735819953971681266892606046297298133529959135276923053071475820766554093644789384944999223767595713096683273328733061131916307790208997555813465123540277232511910037963402597282702430097630261436081584171226745317456355846383344037800689530971011530914288947629829219762367460399953656777794441226587618072025019107091190751992388068249065955144515880485043509942772480662809572016274231341541073354343840197070242556326229030444338995762532673257973302750297724489933224913502361292743309980170021069597713334803055154774713979959315388352460846733702793120559763505875524930907005837813505222172510214016659804252779359000686601874644465126461614035705284097801277674266277746663771376008121456432136056772868773913432915175277157371986376216563577173442098267497664869972876269235925779331348838798506175170322928913195751594764350533896126790483470148312681829238798535870620430921116813277162930635608554980076542132521940203006117822456614153025435551058927543190810202024168241991124536969998471960254329170005480852881812519786176781361401463018933414692072045580200181142877229485418568312476182015544191141970200869159608190683716978749238020561550470341010744941595836516314963190588367821802609644643824495964460136017050170034041101585946102717200255340679791691179189227076626114830191834687114027148448838664210176351058763229269574469978970766687405443854825401803806535993223508384390948445339817217930835792163910837873059808841443011722663193793736649896910107066333195752069953827065284162202456202597211435260740436322442246481593540350197104640000)
                else
                  (14316184759658173277064676943482795344799483494886525200416836923949056, 573871516639928996496706168454722978218132983400895941452788070079508387764133384271380384300481278094693589819936539045966387528846075867859189599058894847774385145716590981571576029440876209672403604758549780991609311830433382325300981909656625997864356924413102938191866634907487012597110963864237098198487244967000454796639711427335472755688496695591282536547725650901952901577743238452704414006952023280395101173020065504528279172772175683797624958186664977575386811681259819836700908680482401989626452621532304057623617117372582373691188299110557047625000816641245996731671535322179590634975514337065056967001263724770486076359335158423970191115897202862151723335625004523372055498854012119456273157530917062766406379456224417290512261844799395320052927714392630967203722359631462899677331011927084767115422601097885607191503441866070737596254477521562688734057078494128703916178405288274289473335725083555560561224043910426735594363696845756631689858899637596791297981540095467184916910573865931552847392171458390339883260023852445049307222385319183511538702120836820157346865646875866260713259461351568211414271646440053067624546434212748474548994739164318692263348701360766516542422156497058581917342704844901594270860116544043412613051160803481273280364853150971012623249230349399469300765024219552772664264890143631293378245433124764566661876970613370195403409025812408269582020129314514344898959593489387818145682564130706832902794679484150169195028885249290706306850805086345552771045999121269245592001167538393284658406240100214372283399297310940861440309089419301584944219894359600292029224326538143963852469121386685080493253244786377927975205677089945568275060238153220481363283517741355837735238163980700481440159657083227414967188344356106516725594551236931562011760056856318974430015420809056899270807964438359575128770191337986141120276005709702719007145024691467304100953386431524669477008009181340740248556421393994528920666365386773432717009221757251070607113086017473824055987825420340610239846861429556456406750493502296529547760820829622409067969289299533513272923293105031198119992812556769115897816363375477165005172269958450905543139115052551534400595259202517464100846860671052297147281182126570126568879534936062027932245735938315971291783545538336718687888973177021663101244078940154251060244398106734767484004698048400078383372440999111868915877347047210010300184393047463374979640694927147817517488204532950124057933426490245252783905103651095960455158337975804205587938681325204789673614131077095717711200794245233852116990852831771917132803114313588617556422875851845812634281847161193733218443923448602451034698510012730299181196296331078427584677987182667026616709294554852725080338628846770124136221388847069572306528450497839445218784363906607371165237995306573389382526023789948091380229866483986874263864075177507720518591014640627174743480507636993045671731645952365548067324575567675015544994705713419729992737309043995587604198576660242522227666089437838266396345519350741573285938771499278516107924753890687056394233099342420664975239548120683613822376599971471438202734094023948273117661179031088504655371332940198949145349961594616242241536)
              else
                if y<7 then
                  (31444728397442259412474390892047902925915748607767672922930900249655007883597709312, 48849117691604539779340158539411803440327475507150094619362810388045709859360418121606670984227312631627935262308377718854130718170575713571456446516652753501177536809953364669947946463597349497311418871447884113481636103110313181250935930931582942670292108535932370059641746562312938831612086939030362869492330822052943285246244267852711537829417445203498875962427424063899775884112438276238387719120884705643081138195362190813193505522836406649972898030795350715049875024739597407227504455127901463484244149153103449302583377232049226085090942032075075489577013367230242777502546591357421600524321086591436444930161439723872261072684826071451061151076007544963400874136767974644842685500224824682823888486051648037305960931347279424448332880471873547632192543254946120608432006005585131944039898545211115709129983303568136979104007582635531402999752892422563936815338365872646753576308781064815459609529804285676164104368241498660291594904875913562510488503515503524851663664629554425055721056882045984193182624898031281024985867876775482491602514757672864859125748949076524674956995819271814934583821905982548731977025841903198329247196264682458252404866886570437277793664296415080485771185974763686584496897258448947853724345176218626992781012049287494556775471346531175354289742444851774373744379025985124285223687848054348297627514066232358374501623973528228119703845862369464347577985447766936747134119903203977845534573369071492475029141461289701391360197918331127150766007843781696687002106484609281289333515446862383090475242626810457490362724721887988331131562193264053083395019967660668349495607149522910644929620303791632879580051058382636195570314133955405143441679288333541428413592085010317654118856148774707551154857746441314525409585872259240456091308555420335792609005653220703033045451572454614935454264493589828550566458773893979021500141833807771384917614086344536052091454448352141134283905668810520588028417108017282236897737403805031147334034905714727834305169294483145618691409071809307396818524729520190989114397391777208004803571950133040784723931778976975125289209033710545300472743236972575952665339444273172315442812635261367739211578438044535576173952511528129673360503152496316889602264601666447730173968035768879482840658543514999054525666227736918514304109108115175521820345182228267454552177424466706585031490316092605843625284587719097032893860855147584611095717173448632407593764802343093974834919887874083649874508373210799228024660206824228889107289158129832537331681703581868812458153189175299524456073356971345731250589842385747396127196563787746157387379213678560956574212926892202245032650975257403268120785020894496522503645016722517083208744105698132943183805959658830807353833467142131284580512700978699467539734074982659906933425005105895833814615477283529870787188642769457863789413240343817118056184773831871758780752710802377306035023986416525618368883702079657430304789501392863742194036485159024809410165510956184042944033803230844624796240617838106501215724580497968549145639620365441673232061732790922372728028311638750710462048242710731824074630536187610684228314006934202795082430805794730422587852808265668085141539814444295372852536865601989846783592350102845634743565070781744658640916027227691076472448286731858825275753560025634280133982400631524512717995069279583881810997917483242337298510549743225927240286232448895994502945056257820353798782419508579332238030691821351188668217883520242081491458710772079306248764344869994618955458047910000399008237086534748145922362979826563425450130038100930720178440510291185540593626357170176)
                else
                  if y<8 then
                    (68985035716097821336769298825628860189817327384587232645271635538814648707925649261292727894016, 15034713529353313935149268384646455326472216696354152975475361819812809870665168845810419242291925640624929602613422362411312744821948565080400034609821817927868936549253823268615521031671025549716354259714481678381262830015904476412395731792884003337968639435589196820703621408976318160910632889321828995878655334510874764614159169461933213774949243896362530059310573899702908294786454937366643230206575141058396596794397776717956091461871501585052158429092782074744105505659168834379937705387864172338798795954366645954698485112438708235883753856131506073303142576871717413134027478854223832059167916824682747637786132344238605526738654701535312934894425632529914449332326421520092626404051089855877528182198212681796920771889227455274954227205912461467105937216657312055601431691378126966768201974387356186307852197895737532769638995307847760591733593036212534604102492882801362660141597096222707910450880908103831614302154517614419388177384826619206106462657820055593442873538214630344059458595515812274699467873850005874674648813431570545336878878980759464449996924473546865870397557142187188656054687515182711580428930220090981513643472094951371697479677919765548890137500506551296136055487634791451410069089528961210945646807965617198499327225712625602942382341266126666326056366017372791134059181901772878268716243059890491692618601174546299681003200534370332382943706687078854345167125484728153378247490865306121459133405932480933261746705642055722255533504127075390486579527846683078554802910363713407767152431527457418047291602633497832658895400329263871637155130223012251614879097135499516314338581230094911303627938218929139383483102529730165725255536524039748990261151585008497813956560079144548799110444139148682979686797847767653075376909163818642709775354923762148289578903265854195599063384879031151226131149835605161492610946881756523844344959660473713421972882613545384274450961951495773838047934207035133081552278982248465277351980551208569886861803390597091668310803379359810728217308592473593113227889743313092820932406525421919375786986040402428583662457888384618136543782770031077994334646407006292191290223765599740348285005459003402860712830213358003637290218035100857188733840005658164416030932195358661717332422638992646483210227188808500137256647294256704850316574971725043366980812844555105125456355186589657298317372679326723016512040279220721875432675638557303812321406922167083454789399000319110351578720969072669072930102534697250216242216838492492771918838215567744010887441663472256761195319860568968797225245569395868585006046703675300850417755784083734704815155239856640458484455052720084717338417344180370632493305393179140489989946787595963619759194952393385128386002085860266236020395246808224719838524151399259423384149237747706164207740059056535415080563753956899475226014016536423453072996266254405700411129564592493335787149719681678764449096642028247874516036277792738155340392893051790964789849135220356608470296028969547497322260702338870810008408928029046967803509940451343883289482700066033783451469929723170947346306021001998505806758991965103632333491440529324726848365950913906628242416095114138166774866016663585758312280267311599919300578156843618637363513076618601615541576879982864018780243146028081449870750335012839115199471749369555748041691377425577488922942715030028283516954386616972502493100026172462232542776506748762494380576272300538854048956511806680496347281237285357305298939496123296932768296766827969116888224991046397800404482320341007754163613690989340411758471173133667708015691632893019329062902135489457872954118612743780557355612417275672515666046992577427063361018298290372076320234396565616894234658325276833234354474156178710098899517831436817329059201134138226654866226023532780688724436856456466546707050178378373077323393971087785831102380186602664872032822115646859010144675973126498601631532155870583453167963904918309863995160581963081664312368129843697493276098560)
                  else
                    (142418811324278518676648943558809917784170370112656371083380554190059392187257386835650442951864840962506752, 11384838293524635912388656265138186093822508629552034208389584122762902216692275502396875572283634568447286159623261553956948087717096267364712442652157182260791089933328811998367196893444183303909680430709581377063448315655499605039719778455575458937523462674970246813464695218369121957527213962372327235593782140526742351060286794132297307160956870978060389109631044208095023478817858063580876322490402505053373040593819812612034607068320823525840535070513742792129589722853601597418404919589803491426066433060126339343128476278702253390704971444243847101493375237477604978085274021649307409367152411178460923310175741529014660309103534029071753457152729273351800033167676730218454246254964422251955253962383270763237750980360548360556852271813568515998543487942746424368414531267138393628478191432840588846268737806658398084572458136503515333007744527252732468098913983900440869051392150282357372229258446679765700501837841941010800683283108896006253216949245615475051960297822495895086139034059367094661120297534937294038415208175626307854069733181847575693396214321919239706537071943804435732906228930523470713074783758942071923630726832980510988171320486458760922767917424532614361992951336229483999333374978002585653889832071677567413146137829134532918528465368672358870722405877006643937208887677165611824439348377082946925003464150665013865205888762800621778084789940573891837544768621625606483709179696804616678764751691188405202868600774992664966892789960747557310192746991238646815659253642940707350807206532240023855213640806699086187171072625096894904327738900467057922754090443080819925131292041209560089305773454597467311108418835697459597495101020211637478539438413255407127317435148489465618300687992697433633284412841054102822080073721080989415560002729280395554384021673192742294720674597437405704563980841530366976843230818434493535209952705105604408363136811557412374232191930898073851469475573814865100759857300765579153834293937767879407769713185386685637563935025358729144657196059038265080923748926757272165771566082518690351313513662423124738285821615670014815458603001904732539818624149771409538994033123405617379532460348299312801150483401936726136619447204633216286647782543733395277859180708412454042942573437094945277791441618030144451765264859636652434327066050286105864178500272829725601656220008649430064094248881423814125715978305367633968880544533393678731999426806534121063485805512349775114062676287346613459333053581317620390773532870392840983844599690196297352260339224622303147773115019487908558066884832080188271401951773794579543664045995919297060223746513717095639517419602391404634417091129256137572055594902517600062444917165408264842113539219501114462608824819857399114129471105995848376003660144825559768870611439161365540737408319257506166609742598138974686754194392166214304573168438215433909735457240767614134389489806224291525665707330374238998569077124510913468036126222026211917344123370084039607052136629944803059576769628272532252213967224426638048224194554138396120843420589061378499632700342644965749477538763730069796058701235349109798999582841238282445044407580776346644862163097156499889756445377330927792083314244766862016671449809849329993665955578419332770769610646324231842607153372927653625706219747928171982024643934572483054035905396329437024071370776991162926213128299328397227799671064206901783317929961537388515920203438692453822172005481930450583550695439211144695460439623068866711475644340351689343606504882751400104518252589086081821292121090840768580705162939578776113587724061577172068148656389943578557211506002451468924426654848728577544902082724114293725087425684939976747137271872259283075866282929744062208043423694071448200837413976108601820647290671072673741318872483157946117554571692117080144464462223256221535196744750642383339450641868456699841992263935753203995264553036687717831421876452471624503672682983789386467511747670137123697517096895882661213844598286446399042506464284842289386079243462360776464723008779569620086982017084105668669188731421096904863209587643104478051322894740569118581566382614811204813884926934746385181441065094462649949460515333117619812693448408921300812358695178075510825188465826815055278358747327611635426173448810719423578107629535232)
          else
            if y<14 then
              if y<11 then
                if y<10 then
                  (332569506920895915818565023984191103979198307322447252118926888566839370977651543829068406525635962458140007654737903616, 391299447843445064530806006721260681635749526409740853459613151438852950453124408093765569329645775478095120805849885026339746018792931472633112072119097984503503540630909573407651442525196341317916297466759207179696592529884245443674533631556427611677227972238937884010959098997905868335843031654719099827566959769724654830666219882242172290173473489885029646972063040448507097981496432557905748306365886824126115560215522271182243602414929449295361802489524141771774611001487778786978029703401897898327033487036241949348009955600667691125553261067466920627000768880560333576460031235276274119708207965153435383951828161620168724154867421428126543230164491010137232002345346734316936123775173047530134538134409456272230487139846414714925903002051430797134623435682825127031132542591445118690347346213635164763471705041760161541582543158560591638362450206121274664962128605015605625208757870585746628397902473148346086690323362555237323687649422849101912297482787894592768747242486980663908435776517387920849506000961111043624413201494619967963763433930207664320018633230545456558420871334216423134610277394140960605535231110730205127013754779536416433139124087158664533875521048331665407645030182861679651888561027873873712766226363137240914250819111824688925106205603432599998499342761911274117613212233379777889826099355186847957251304833009393221856341975471032495230332181507378547461523905429085909513494465131312579095514705044490104727756495495958965591420949973331434637530092763852294773141760796073520216913679442218873366950045945442265976035101083513851218883723220676129451403183277143058697728672331943571531497650766370590215639465001137086364805780844145550308368080483963932304509158188095862293469801247916708750710634642909398268442685434745000010509766748968790658458995718199343733697031531519383498631713345206896728728661540221541151776398121564016515244456729487351351850594456296235663572614303352288871665737321694155802058128683857475040069022296648662498182437349611089689176827704145465966224463249382518185309924921150745855753070603202359958848914307192408980968672962807134040072491927235292225278618616909562834552732674057308325083294979036348822491139080761707060195061799172135155006577718214632335801558474839807539890432674183159758476418635810700104394547988302167943851184907276312515453447417102635428367975383524845921401034932585355598795743954713677675936202526226418806447267688772419847825442454007434105043213218865700312306201494310943534981548796866282401159179938830127294660535811602428818606181725452604098209695422252294994417974730355505507869475611025649074658099209940616733317587214693824301313911147571287412823553337675960114531581228585123359416637378929214943278186232089441834613183914096066558669777094956623757234489918110980213854430987626352400635505318893641033465431399214093985402431708845098329129861508564866293772380354247868167668394190356176245594296808761640549662518568043231269434245535476612286916447674643481295717377587250177305855627599752303123282677351860243639368479341796357063940083376389026799435330348140181917290563609719442479431719147837542913627715691866309525463947563631015962251664411001558762218658604726865498649263893899046352850456516376595288177096465967216178407163927772358495135022305127636734413884426635845685733410290918820826737660103367241495360026663906933195203084720781811298782564396640972010913390940756578165325365060789438880761301257088658867870249873466243945406963320563576543137674171974001953040427631765146416110450297084174793676980483217769540140639456581531557520652068254118730749616161898762418876033022415146785375486763463660845998048959876365253354401229042253234538431637710635995523195680307717959010380085800464662337862377963602974107197884722923395536386826421025144181174170385365537613824409033169011923266949278200655929421913245662479460034095067984410899045109231304959351663049763712172585885583884151984714623131350570402201844449961591955681938151887019354875388060873443707548742051194159369221204351536878969066394463169606185673526966466025055977765905799381537713608028864118956748864379036266520745069104581038230940642283117615235126954019583743559314032955730982018633837621078474044832665819047006960093968949035685569677035870086327039232431543201350141478285861878416943038281250891447642072441462536825637857219109922765099265488144991044680425073549558870504234116664001184069200638314001404520042550314817565566334584579321067929311099868093470683849026691958533615378941624820075734135114899082102874167595089518697469049654276062184378179938830385903728261595136)
                else
                  (642431147878306380395356221228198245942918312014723547463684612973418308193015784607616250806428140134034008879611805253139591004160, 17028413021683040427933556819106984428498441841602222721846542184516065214357363856066198173513464415554303936422399963983693323296340549460230956834151275039903259726837748996345576935442136733137677413626911342948433375622655325995975542512899262844361897080650321714447207449618231626226474851286317862664013984797961015362800269825966584066371508183122960564376313088136173952687996563864008114586287427070802501165141608830485930421218447715534624068185072381465499369268786576469179404965860872552764448438195256598323948249272143640628574506591166154523372811713805521341979935050576408115420279572108247434022937418434035318865223003420434954701435039618780937351258302893225471177609528420690434028323021506952756746384141455515463354466596503891907670590589951386689611039919817805448433630682002490707177500620898640562574611446765708664994647211844062899702369242861086064875614229151701921893209600873666575576764012571974360545147160718988263802146003488625233844987527564580090257118742418755380323955320765635875565029108881524947081360041360354081056998255599795125636426670047372291926979539487864457656425716653741895287054392591071524964257879743420732337460029340168835714876476180434752240183011399108106126797224345683940708166798096014302288068586047522564568532628120225886919636779964646298683839011663107650903884947909648005961485413081295155613494318523950577289575791089610544408190079952753181512828885376949848261719305505167324746326197950799163815485458166676960130025065288772543922448532396020510167011207700476767041073132788658232607163831947637753530237067871740890457307681427721870984770285872212028807589577399139527170821022768861581766068260518529885829692528798357844707350253490637410938983313924976838842125558910749194623466565945021098244662159888184793562002771101522622546544566239680662512069605151954635981965389830580989593238183338010146076923835389288999705768156649841114909573436539034446042311819144580985639764805211860391078280847897459535703876415243712634055347837930384248481151679677696667078620277167831311401180434848676959977548830206345588507124966495423392213708683479967512944835879730316686043764468298962984303074347654411383324995154337544010439515716151986283072018033599879752014499126615135117843298354911506929501680870425950943652828695441314656275497228066969642398643226056417961995334855374606688848775616483944874849770771703423229315201648606153732431901778580051616692266528730365229227602306407829139527995881716246700281818110916236046604473202533999315250494321741094588488046423818616901829596002072045461322491767248542757569766637953070665373046834597232277107574764331349462459839796419572014701013095267729143666659792111592824605199794204333624008683288598709595593371271687348866713194788258650880549146345913043804839167579523166241841799628348082698619599788095131641462363709123168718318215796813392030545883402817299980712357216125367081354305054548829136288828292769069838421735284435860008185231668761914099822023265198670319483598222731811890875097811069301643223561682292412777250789942236150629929680047613903073176888172480922128977715088355783254813075146433918526426017989824420976903955034203269757958747628378398335681247182258969641821641393319777485088208539284377445842676681263343560940417526708362287251859701414509412047941013419430354910325245048486022956287101741957567384248835628013702942503541552792458425906076432672834289643048584801575640838098928168208051444516383653232142369260415071075956543724374566297096348817567167779375223660753460796548008633030839383546785929665760530805503201056404318637553762025689489798157022848375072089733310278532220505497684277279170118791617084848956285842710962673859249672275946027885331998564580000638453217029211337755437087922609037964514052645190341339560576838808661760474712051535375962545727219078323392465496176627457085391916504573089268666953379324534026830881417556806562177982207633901111796529066354818041426882226010001236357548329577555680816721799098651839362404929833949600365117819582589785084400002055393662167790413661133442498181553353540156999531821862771102158384936877069755024685243154058200164375712822662012149838861924422753951165185925747486153416072565354364233265642658879563172624018851470535568794315388507833177443269934666772025730758167103553947965901766729347978888286379173153158605106486955958893658325736616655212177382297212753002259289757343588140862872789561677067852494301405795941389468958031184427900183164380346524633596038927534078211566170862459992943191049480849266301010787412091082290228639421799243345738660321872410323659690895949469548050087035778117974501437740334012050011395525343366866549647028259931165544226728211993287697702190247422364421035854397440)
              else
                if y<12 then
                  (1409298926378966243189525115780154001958243461234393999451528365854742375921040335152296296853791678808319775718401543564323560446912688639836160, 2429078216705249119087114569251145314155236346828734159581444437263895408621373962561212586800125651731981194519168816753425069935014203173918951842042777465783633298455047801576999295668493993280055355626852781416972286452850311053908840254709085884554672521283968452891419471712157599581259792137283794755201850039808342820063384434496876187983274700511529477854745229728008716201442141998424222365453144479224675065449732881148273590556586101698884198976399327091039636340943666995303461777341835800575265898813702951584678340432521837853643082244535504311653619814887396395500801650837845056691556934726804061829734793568220576007112392333391351455901827020464461623445044499947947138653368733135779955853744424064167288601198541852581893920669156140746193165877810709517638876219679470869342433518843713559304179533364647980364677833199959366182022077247822182870612328020592445647816582385635472640368249662832094658559877057330616881046188729105262123291250086836464899289907491577124061830113479482953967932559725224266225502173133206076871219877449984378424048098373298616340921579316625735611346759444627153073748040597889274608927581985392531345986127041695707017228101580946975734113558873529026080068163187719875038140681068298881180382930229836322280958202195042891352187505908141828581906671222537388909431802725203792431700455258243471111980096559636397342266699364636066142645896243991095013187248729923901918376505729585567647941968496979797312568505512858016213686679888711028725013794435837204067603425449638674054405169046268859118743310704727093850355770987775307668218926281105254527692389585672379904050674777932547982618818510459817091189169071331807452275379551506088638718087346263898863963519274916126041935933631151893268134996348404078008779898391283723550942357486227819282538851659620218373726889814082496962986165090511554408052329594056612820857901968132988521123522396773249342407444331321931819125152225185202408132863003209352498504386726310322480889756585224892241663459732159423981743971728877863429489585780776494366600336474088899276442067213966993361839007838603609449782131947673620078229259830414972735007316912916213492641110050691772155970656051335017766547547814939002011786911597853875274296950831930358811682040937338787020488242536853615206494459863293354283788479916046379608250887165536580477821076868215108051971801075199544925677465990004672020453918096411519948782829416537809247582415901355512267641516710802337204256016296791156827975745873138034625881078104989750610771354088035925692380427842919631159746978854990931492458740243365656565478346129340062822244046392494712593909832224034633857666998604463846000689473755393479824628687466487670305657452746931330480672868396749426037711015714860991077848909203483679216379260161925816124012704036550756560292046636167733111195392888356858245318715036422052227165154025122213309113454268062944369465094493272426121933554880419834646176531420873318984457439853288254170656087933353175209838970847436297475349962841389550759846670106049401201042425541988392412823574477718738526893822118400809917334898052334132130658701914607126766957981072819390408330802887639996824842714331192794113499081784798656053352446273554147395361265019543177506089872454929409148670438581318801000330004653043942112075015824472354550884497991208196148525204237901437547660251613641494833837964723256870364294258466476559489863556491521028268427883884969762219918438480127643130087588159985741226358891130346193465715408924124938928974698908590669631895496269257096847230915904870089556223586711696539103922599854697821686072780922069031270789949281873553740545161645648271964512603097929005905725885142796781231714814492669089251589445693545873754068882739537176500823042763711591407888603509524595975702325321952574209993897471519708612403902589559286208295367650365569709542938583835445177204987859521088771501781520017656850459816656959548970206083863091989993257507424960076082890054990086192169715746267284201558030245434486897886733932815152047489602337301178958648716263999711789452237783737985205115354630538808304941220413678573898296283152388345161883528885974523903345379375145677929452519022489524425123151875486869539049235185737577986024915523979757064437059856365997933119962411253010376215443312231734039006349475801279289042778486714862655925041898934042693330970998189395632589616939712027372783396439438903846850429424172947638351568418425763210566519736616709063515951921158574203398218306280368913198443383366225030165701713293523211668146096388700257776042805439076711425582571684334857591733723078519572625808556224341982162292605703854577695694183594719107365992688399433648876638641983797061458702404177483337068763191937451882645776661833309439323150821775454614911413654501838874970898498823756227731400664700175847446354043984636249791114254060878798202164946327422924161286147762781627890982915868761236322444910356910626992168584714290542708306425729707100015501200782298453270446413076375724986795264699138820766171808808964555206589136375522166365853368989869784683279430805387012311314510075692432287424402039769113823306785782497280)
                else
                  if y<13 then
                    (3085176201327402977283211498224127950496970897257773572404795236404126763183834412215783799276171967431415437656874668487485059865253814747827805844004417699840, 400985037038739947898736153202965548044999996018690956474112325264030263413881261611848438403646638880848806922600389142508709428511253640130287919218615242597014937650733592319765336352217475491998342462895686304109829126070776100949012569821428498494894806588816486683694504599428727446909593642168365691469608989775172292514520298036604943446263906436572256949074650267480628206575222981344684475387579367307866063736724214916638026716505635487885332985747495500049333110598966418491504630995284011639119707638405732419813358899799463206761929371082483782811890824135639466967365033201584818887532078452272494587023920821845802038193633384216267488259436362897396162513654437270773737994622118900274730477108016599753882582503129184748928600619408549978620139175010198809205264613076575478409890610623503420429488163183462382267061491625592672838043033807987273069914617910900488702795914527620400061140056580128386999662571090125277271181780206639428540598328999650102841951515838622382193314698659821810724783335102237289174569207726592784680654731833935762265765511239198706290652744381208760470632082710395207596864221390194083160980005337559881029246178069625233507023681500577946530577614712854779961605055284531854532995428042496638478627113441205806527777046526319307371560738577786901488308425298193321043108956323507481069322036596573560783780884102078317614581045398086077949200372379309583260210599785784714245490612357139025172646310786596723949013775495585379785633665556034262157669741230856972031324661448051212955179743057996359498058267605776517973304323327096858505662688195561630282812897165781463464175873183592538799135558256457137293111420671693293112715683076138312630348494084046060077612396105905258283400948753620402734475183988224432346509679353029818218741966981318666798139283109847635854841631878968300544022346240902984257953094718009883023108187451668063454649629872406232189648136771157741696632024507638259301549541526908000616225124110753935106913982193167303319212690314179855366262205096285174332653820257135161487420828874096493769299297971699292577080622782081860306390753170164175961600619583771534244682124832596043093709608722313855635623996887474939298375211028187694370863616918286727713925814669987755176575293924152203690358511938088287360683009204277676557141259215088186760657729993237689139982690671637051868531646695826475502285541588506480518554412511791744536128660697710585899693925891798358444472075793304978903122364730218486852736279053073971126130089731261190154611605948935412229188793175976119341707817362579510467670565844188224778517609510542120688855978057791225454042808664199404251093170869249091889627642053461080459543760469121466356725058182376424897116328287371532134685016352551920589121960972784893161474978027528730827208709550190005510048887521668063013051037221110392101233787108721344312767025453647768060729052523759240974738510130299732812094720257167628063057952519195789052194557237204815806157145877148596137770760268811649495515446873020832828968737937336522154035069531237719519779621446130387908367403241078239697176164349493466742747383210518412355906876978936259738221456377848427980595757740268713631245201358300222656197133673660800706957263061188166159150668269109190691598808980033653748376857663508089973882038756051160192883861694237968025927554121731727945804255104998621511486040392751158315692979433811294654872522336249805547765567160606236614450427310026533615966936881433705007497113665619474566104638190992667941075883019948400977313133152005281436975643839011657610882528372239088803134186574545403913906642615287004479595252224797403367150712598653756200926738503379176527783625190971735974654211592482682236646709307769513263289322305691570605633399086561879003100658630623378691783431723964798563786763519689086366384921332492065042146886353818376956048692050644738541901535246112995065563235117600069033229093476392920036522583508635611237302429670501165287499506884031721680031908451148402582457703580501459141819617050482107309038923628918578148624478690488973141942591011610124311085464149851156515296501995362968671551018999921444509526687063987253904698786776881425956619552837202395228811576510894488335535179570118010249428118795109463506863553370367594383073306702064834903875981721368938411370687004212392633669864068255052079831388071174532760126217888021210602292229742299974473161015625819444387399935668032348919839435621383359930318827326437872758886161660990180483682686602525405707026046271462928114714498466730347102527635285394043746088089166895391263082081445437309519607740633060293370041105499383986708163802327431967578644665022121608799644204100165379738188813618455988765303263843345325707190845949484053649597140894698613680194208839365645090802162561907013357964712642784441656007340965249130050446147921082265683039316171800799187165707092006175657825353530032245931014950048625281570104713567505924872699208342161664064452643639876051460959653288394081417066240790495867914281725704889806965509288358434036137564173783125828210720380664891279501449774885835714870850906124002214888358928051973149424991948348974364856595305403002340390012994376128662129774888077196967626670003136179277051773889401421473273551791275846468998817353150411684889649047042256454397826442210013105063736935502191079800999181301155815751680)
                  else
                    (3886433640293223769479131970925778428878582897207753982789670751575619205039818393472846658227544771919911981993403834947530937097649433934116629464770467832820217316835328, 8934770950038526889335403734387594064816926102528323344437299912868577976365017462348667291440234483098026652767330084406569998552141355615246394527452920182344815534070699555442474683190978964476564225544048433310196234368131758168920452174272471148982235857264916388531329189521062971358452247993398133495689505681673087666438380388638665262504254982779688470083228720874083767793133663248916610183845240374201461705248487270662660610767040181229729122995765546744430144631306067871015667170718936972774559799332246005690709557969049470437509901733018632780617522165453161575379846966631341534052998030440960236519006703934783877608069558950029006558803975515342872044979848672745588385832450476690741245504664742242523695882321145722964532721370950253739702829591203925139580047963691222818526064735956323887013042184504835165027591938474621336309727057040570456647904481800082500554965269162384626667100116183493668904454789730787977799471654336586916659531643425220801943243577497035298761106557983087093586277249373253539388644972360566602845127235356954089887885338707695875976942293297208544389053473012737469653360988113887287462729021117471941313453145354187872376556852287915306704637174654304534447704629935345928710803127291532017659129788783158178832516505737345631545971990858433553670312969843820275504699357781413062813862764065862747926473877791034170819982929962921311972894103258137727673333207918084898430786928791897929056570804256882657937056098222726586426365875710869861596803291137976686671437319328063719073272196565743058877498172381770868536813852448889806055561019264797536546901284587248118413856092696247428140177156904446490286606245352984385635273342419736245694636179851200166254163069447483913626885216622050343747143644616592217824443838535175211981002084313089862517473524739590065253864584394245361532274648950142477113986539696672014842534534868068080033470027328416759407352961070449660900540926196932615299670470918869074076275807714008845047941177449052532299047308188251886548715790192903389849508358892250872355535325054390438822764572351922275253327114422894250714596836691283168101859093505969334319396796836978312986882299724186558510144808104684642620059567544442417472439432299653192843229888400852648212359456706966345176083992716522568088623995650670472429225338424829053819178078951446301659745393673108554456616496075459900413956395898909172792619654936623642250950331844093220005905427688828473997108605600155244507449137333533901378500426040612722062021360673236664531553919539159699607325722833307413110183724557802574647223027739290479241662700188412829951089333355703380245302503213911852161750622562334633735937280314580772457013678246065977799699041168435476413260104253966855730368976531712120330911565694653905410838198481950019927481709414621695245367723134755089954999819440059492228559556987993968714613567534197016177078543326145752687635805875618044724821933930921810260179961360953229126321606720475925110802059634826223485631412967825360227356611490199250626468715977379612914420656079973394259597263055220265685170373857958346556870040644878441868836340601265188826414473012791952417712531559390993827638404609068165453022234620628422965058062129330414243998866137976135448847360294128882669618724024449480550481448766934827587739498519099149738026560571213690342163666150539077525693821401735982547538137005112624351639789438188463638443105800164313877956849008552577692202908308790003934904560945685135586108593648541577076389959578798355597586631616560547631251138954811066895516943131440258435305579303028995238829726790806815517621947830190284126746854110996979811160481309482336019501651519921059049615924888262924070305906714221144865540096359814436209427968748700344157521177717156251860587964287575791020261395548056955767283906689955010913971352226239765377018432793507825060908396747321181146630289186653158518707911250735283946816678619318747887488072105429191367306898549345000498166266912939865547359569715520664519315712864883347690005924651259916030066222524407277587180814083078737180908054668917435365552074656647755466917943371049914271474938780480924110790987420207382667969756378566427855030177739574825785431658288666108630656018423741864138896801926149066275736466845377132654830718402489672907051354468477132913296216587905724364627800363108876952053388540139783912123989453312939491245388999211007055027770853290839898413316889952064650676158494067316394922099824432994843199610238296421151934092467409931810053077319838130528859153345985099606320594544988177178308394145190030942313013018990088023981949202908746155584829156493858858703934198438518431853977961083484376788763184226485556721290812335333450082163055673198539192043453042801074420548357446541456323623192497387424140527099882053257482788432095795577383337777267290222898808040885342449927372853817126449634578024130485545865368846866585564090081815251083983306094481622645895039193699655019480692166573912648661951616804569172118104353816706288642959583634851561565512892442253463252825781724841621841943764297302902292882534830994660483104736984384400476578821425819372600342340421700134501420549417160622456018041599280780618155991048620596540505895258345987592142997579161739836525922950547577491522133841556187368048872772245112932289475671259015945680480745112109119443165973404296663141390644564085409178733511657908282255507917643517729734605367936260821489947077948160818413038186484546968412373596649290595185602609002930006299476534267642510652935184471216120951102356723676219744268800797976860266523786270689962297023564566841480747244072654614799798720964351080100060044056965118041300121216591140759873951093709435214062037239346557902766436202660654278501172158935334912)
            else
              if y<16 then
                if y<15 then
                  (17044549659208344454207196162615709453246854854358591613588484778751624964926235763268412737467775864460161608250225971830948329267814639184176177536739359445955404495321124085092188160, 175661098812300024163341114005775437226949174728408522485821915147644470715356535388463652086925042567775104293486658421783396396214053263828698233737771359113433004637341783925014886949501450879064117549224869986545638596667360734956607923914547873627664268288939064921924949456410687031076146243944705910325550504939978261886942091029386702718299933524249156587304079295081075547429231839824117480726559512563417495932047077036028033103877492829309778388357700706295161453809435926236059546812229169912592125086124193206891067602516117424449482830472085072347364913864786132642484790267458972317686895009697041189323761463124599129651578194181324310677897567733647471282341174175180097483201919891316681396099666615225017708821615594279327251796405314404399117322553376105400449574019781011501816758486420424113187071443248900637652192610037390742182512332926159895978928284528082155888951422253330753832577426874879129179888796197771514584702302228719361361337092774271727567159407444941521029379366632220951875384372574606375202387823072100162481506695589949508540210002501477211650427888965847038150216042468871676219931898430146325192619622975529099483697383897500628742948766169336779379373553811343581702810660958080390063945072011679166452450333833758264181492222676645958090757191629231610235620556796052106896789233582265305845214289019793235696143512539551305417229153574762130111707698176638431114573534381723453031448530571486518570882048116902776117515019408990265177952907898452709355328234728037539583664393800179360564575117217729034681078866735418907657881954447246835683668179083738306694747577123551606568097836293541685883677483277973816688099779316714177497271124703622855676012649611810851661355464653025592733864005753267143654552390245005100984296921830343748808106136757920757706169849882704738839821573283478960018438437690739328937784339425216903589845419971060754083745659907808569149089982534153210970455804588924369756812153393244499398480051687873694613694028315302281402059502382128813316966839573389389101015269231856170856001917078272011005285738411578575711694729908291372779505711402691682076431638326624410396361646197181768440015721234991246224592332597953178228324138920713479561285622029791860909943822906794834053564930971538135953179899362577151911547089589257648839725091959015578709183813847018399650271394824476787915683224745632525022940402903975841259217861079048992244869231249473860384034094475414580220246826083842409860601213458737371382540719944564753050042641420625044237017973788761597675265297001153962422909271472672863177926932063132454083204420753110781761142608412406678458974004289528021625952868387314871797399854366303306543385144057452732739962464335695322749459921430280377135508046481295381440684628801048480616245399756772758219756710854609829550850059068417421450198156419991244985987186601294980897061969693579127929164968887138416994448479813380088767207816741867704760236919384582399953685531556678304768246171076582052340934368413777125716963847458452022236330799818865835212153196908756723954540761580209722504335359104669532311010298195810758419247797822456320237560851815535151445931907394920239141520737532874667397791223232785052421868851336921722140100604312522923057739736953842024470298627320843846398702393866302274029822735011142414618190041948788823098709085704433260386602319326749745790157734405806599778760931438675501710602464229001198468943934577552445619251772634938554988122539896102754038019069317431375797626295465323384748700572222009566342610905955426499100005860022958193646762722820669603545177883804052500379182334311848427658404988652971373548361268477958108244842771936349088579385861948925717276206100405723513868004680486422183877088246672240814026357297273863929933219085233810278596754026938765570039752047966050548209771553214910663131445062776939487375861684816134984561087750586545906902603353121856350118711776478941094889490716915059874817943612658194833257304045924097233211893109512366499426480167133103926797599840780699226358616915552252139216834615602419233496667206315062086788237751672906238650968632185123661932370313808903047449056457415522250408616195315634926946091093637892943411925844417615150086302090783821210320846613951335469884222884568784207400125136218340935931749750341357980707383453768996525636829269212543260271388078131087995886562015108155543176603123199249920979473952753594596578920811165029051184479528342449430518922350602951647015006486129013716032741443567247579225922066053805335322805473143082495822540891205070706436932507471910844696823281289886830095484542705118363602115277364002222530972065281420491305265808696199316010916842146334189513910292873549901182721343171705109703148683954733286767300685597940561950346281292543829684015954772137977480734184381508683032122388238025091046789766576624504856150015898941101809934193109331051948286877720315112991652229403201953733547087962321850331903011471442623254557311273996831720867771340470290563883646964944924059611510261026293086796527331555314944458649212585591439419218285614860366307323565628116999348774147499842004251891655240328825581239017861509327068070958056789308409955010193333053980584350500481259704070360243495355973721391105960657620586420148390653005202179459273072809692948125674651892112380840043180887107833664095204088292748705711708798662188405545334666238161406397119845537891910924004237705603326443282246334479925919994027353356247385923128786458684598250182823075750026202376911250173488391692578779558881123358126340164152237429775047992250979690762982546117919299266236957212756338169611173417328057094087182948536124351646276615101241075573121807373847066999674172871758326497802301787043042034371006947802907510914046045211787934849004643835673216904776123270804714727659087354626451311689639891462069497793205905034906732466528780812288)
                else
                  (28135148144723164301206522467288288064415033425585043460723477572959675222207019669958544586676207468361467222711560838280568865161838030296193242161490888418969118372727753930977801018466188460032, 10546851453255243740249118442594535320874276561233764865255693124051218844893387043343310048354620925995779403072493881678216186463524520870684951956821560439140300057047166899080614927572550743250795063685129448157670777951138111916866390609247478626499340104816717577980639301180553969519652302157017711143635155317257109785278833862432333934889191122825738292217468434595336908130055007802693620942851300792605373093440664108769437742874547816933747855721227147000361600114968915255614940065126877347209693434501003183187375021212652234585994835539019159722527404646846420230802305035202493945076744035574898849759564250818040901171804373219586958345718594718251845335934095770076464135426006962008948072273272932559768673315062657025414896028491699254264302774955217934161804508436401328384623021516011931471186338674286244158765672639338650574479726729774557879365131186852850480578684550669703520111580713346536912070060864926939180687202944052687031677674213814949251960286012151887614273990923164754158489921895291096968743705270643361180930837523874390050552812616736284600995543783483180577666563398788887446647150738065647846336354106765654121176681383148032896642274229985581814569361876601383638693443351251454156598519621509817806511946696796439190405854454627071552582351304589665682298189470381588748707497052819592919317247291368760252341800461217625652264790993025407935010062103612635632148446439814388271751319090323270310915060156154476991680368024675695890197758853662766261075620775238541794092946802572282595019829160788461529264860845020616537129679653097826228034555286743400980231401413048886854486913196858096803869377441082909561773052735129146119595447458921384545397432040065373137876411906954083103120636060779747231988640622754440071010252511461136603999480066561083221896103230957533881670584644062433412623179413690727910489059142173446534578574010532913305412204565100282511815252307669949883612632095049454111756565428793738630936810501972641743725065408681556947405812587353572391935979485553204927363552638551165156463879691361903418229072502208783680302591143718697962643354487787503457273239635574603358840137704836483454846715961871937627061743355147865281545843216807216635581449300591567556639250420184090425068860350163879082728169373549380918086447683062876956663760533465367605551276185456534394304012593115757416974036967580354381509536868206145293149252532750992452322183283767016949011070504397174718426802379092040748636836087917778480001962422685195843768041387844617179128297371108457285564423599994404871129479685382387021256729076131994955774559806399963504712630635221254701384683611565514739645382100034848346003673785368069857804647259277546526171691680933260152111713139033254719915689427546012800904209066914281671013190512536825109619604466664291837708164465409112849241743847627020895548098111316823346994834922565122529408663895896729393220357241346336776759341993451280563512743588580924242053514367377778613969725196360214224282472693419945747577563926265116409073647409047660842346500787802548104607450837976150770540150083392465520611159464463133935342248742618987331604419288120759627502095562210581391555588047149405493087531147538039129210340010632331036440965401526676742956550328588483650215178324401291097643026132181244529485265333161774975300635424377410497182043217567261236393682803373734297776116110628403938008409634656092877762527187199703339157616436410125158427987034768671255847994524935287087406934483109642978334547039112573992465301533974073407283339833576862312071390730746511512463515799217403008202727348412534826297952708885791916364381633386583555047396401169916475754848474164497943120820237071185649603918290888324049263681271757545129827412398307204562648730897041266888231147876415943616824401068323067233829183090162945484285680029858945034790992270196189680178314271892310083029951361990410179328784221966191856053557768322110207007924987972876874112345100754228773361135523587048664568774029300469061673927290035731196103502126213445757393275389936594591435038097815639617550814033999705938352294551327956044159030274043983351442861710383109519628746687475048839391028718057717801201258493824090170418306874889268771777370092199682718951598084232115883069317449811035951051535745907842889947192731932578627473872509794306778405143477461294618307334335901440208011753223432288811189370539511881007769514354210175416808784298245818616820235236026277722684666283224737601166961938645919916790250459071383036198859795228231976639509247637612084416702526781587112267570306145375721157620120123848566992153954329922087631602442612665075008180130027970793645979938523148403173069021103505637761417190481839965155163960596828449769925368433238129602021904380785229928067852503477383043744737585742910884465961361354332888573200724940727724169296920526553643850676265952490515023148483847426124747824733860790695218869661453550151496939170005437484453629791927727583298110675799477309324685807684955909480480492588437310127234754835375175088737796742029306872667668917069485962813143478844859639687118524237781510550748102377424131525280075330154883070311958994729119338841545738906872285332401898742445587521724566011631521522052772422806810242158711572927533961498484156301775336973629586963321406426905971981995318954906586239661985831690001476145119049872276154245237218268022901561745631779187204785005257554453413898992424865772719516497696189534871360209659102841933349254573086044539813767329777021855597569921430463362229697063362006215676981795760002415441613685137430959739838634779979589067720959085709344846609608253915130982894790181823415709988564524567230654912909307287779754188676350881711527552002836349357573010049162108724824176967135375223437149748578706343787971490764098203767266787359208773864378557113901225176363981747139320426040389606220885659155399898587253715681110017885079036691778034151009859813879792137764963421619426998325542057030465491198374918290399839658604555212395358559714113420591311486198003014661345816804142915482114445356983013157207554536110511884131568798226112804250836509954819248821568012288)
              else
                if y<17 then
                  (72148525535036959536235203063353404192777964370993379699037259563364436355581320314025389639336444940583409298928074088180827950759253480625079160856901760783308931551435685462529076204078863184284992908099584, 417018001616067897420051530385813761460215717154923576348104950186258344760732032759585748847987044796186123460743091923453239940434469006247051545606592136495216712836286280709228891097305207456968994508738346345438830867678555454100353040788477415138936009590119495837025729417623843134875528614012168672693942975962915230275856866674222108445819615061186240477166021891658973726412332373680728190557693458754033865135904478049888471715914176131205483080719559555937926423526952162037905133746763480799171317789918416406765344460792422984529804091520118490447189039631824810094371546231929064433488678124771429379504347310823609320925780308958857478513099332878171009568640104322817670661714235119062443755854976059689313323584713356015185287115652517613338485266958780437255917721960417354827519844923792742386715261969300532554631239920065912395987167345177697835418862610167909971147706512104346496673657715395006059569164143561524312633710014403434007585705958134109701692949705362163508456134457021542703893687773913296374459525566895230344658549723006885005258465380881916927815591111521146831314578464803655076201895301711402662913444283673139205084415048108155325631311319213546524194318483663009162655773087113168585212723206070857454571404767715946626528332632159556480449070809645093423005360066438692631064635208963918705346379976379827290521489954577035169978157068909984457333360008334635918089170136215532278037069411273850290873292485484826549885596662070977121977264594099602709241824685277458086714752258131681546247181092138044407335372479653617967470282135159378432888848749006665316976919539398968500815825568792433306846041147235866149372228981920855867376134140206637798372397907954063634705974361933046532177357584262123805476739690070896723864063839967541452924067831246371219919990638407499987847081308263589179330976125820507581901508618641506231100230698150248231754426271229194433640708487253751790901049912128198693493619293495373911247366170180942051300759996192747269407300884881068229792619606029672271374006733368786619295367006004834808188683941535776960666893479505182856571701484026789579505561690290749177337570648357590968863746437571755041040824225513601923002218352517483514830029093416575569900607564005114102809861812007279737839737864757259062154186959036705951692063447819933529826685352739857656983956186489222162057610746071734895955681341398553653911139348989018418391350453209748929377807937804095232173776254363518589118146455580872607160722337812385965726211813070399269680772136186859374902436667800759745838904955187925366640729561856789652524484370519810500121125510834404711679079154809099144062413956039985162215253225319566027484397662198486023534119841257213703995683374236358894589218977990243395785474606262862272254428856084952481076055775298914785541888741687357392751181668079271346335279616720198880985358185458393959904127261404208234124407304384919917545383594794617153044010914479038612501894733553768345819317786253766248435693185638336587494241096266356317505633411498927708347051123837505014714720185573972051936652016139769617587392597263566277332382919915853369637477332571515015884086185210133462521135501444745033326875604722966277240399527876893745750045665922448675787502914128386107545958235836399388900707659447629857068128598542191297636133882252712599291119465108396490925952500560026423816176994127781393441703419462483164076589745150593408482043648705333614450146217437570379936853177369885160536904255148970404700823774157621641206106915876355446522378115484695607635997800936044187455978313990197009688125630797760300493794579980408507131100269205758393761140185147206903347345571958914293770077655488806911000251260895388995325458821686301664013728335108578523033800062573155940271723313507321926379381180778371027648724100740424859806447198554362328791244600134665568026708750364081444579174279502180932514512991020422708622132919913455068705983678180783110193335056967318836854225858867509687977304269768427716183119615090690789747693239614026879658619361036624349624545699725604234525296659344953531358978885539098187987258844202996766359973261698447030301801085303972282311425307302960542733053584906262200580050143968039755616939910494745610572056839706508691683390383798363732625351589708283225835753074072897657885791890750656117746762892133617594765994195555196555614995521826875184757851925509849070044164828622029685283373109065777305639410985090550909694152940971802834796851859897995024733979331552807860793548973428149391005371785206795705842288775807048314754132907072975010059158371782725679457372102415140010871690487648482933577853980423953655151357514330597160418447024262213449782926334528229486281785554290292652303971836231917802479222517266794819859873974567678872214175097459289244505765954171854589090947966581899541242669291546993747497557873596195613369029346822328705007320481402662384683505840467346175007940856679642685199778881046327996848209846251687920972922501560619392640912056060183685970389941698595783118247490725260129977503243314362444887140207844247359245641726898933563034178398009211313381035490953484496014896114682028665733512821984721950901417256136995961052518081544607121869380963982443536651663294909783618986133003379154908326380580924587518969064551497186616291911292160222069970739768152914084510914539372428763961545858015211375083943979556751471500615313697646203828293810389231522134288098609601021554156199185149990590936286699863524776222545374511031157587658341605450210398694417680677122266862819098679559403647471527350341121844963117743266288718255788549008472551086620844826602430005349133371172775862407591070896224784930420494334359530247163970253908337430598688222951040985341413105415500000142527755304660717736478556716379397368269643117381888228964412410845488463889707373033547898900337131618135041830536942933528345897001307882690804184181197448226780955393179617554513002177441387240334743726619013289584676859367572907022625243242239008143852694093647108327447295383725792499451253016410504171812263544904464668762915033098780198036373060679275256668922205519266206877906957054874025223405607531162029052328579311507936772763466918158224262212020050324071349151166980104258749893667482871534062079932826040087422719364458756131634976856859412667297875431829866452242226045727885624670189968689265680549300463443896965924717648147454085646055374848)
                else
                  if y<18 then
                    (136064045066873181748321521050333429659153836190046824026677518604088804432726580091727944840946358951580303312038983407230991083505167662641976450281387015627996816400218516637950557069876491435062124063978658352235347968, 199805304486834453380837550284995544912927575036748996175301054160486664305281211247423594874417045265633772652739466931855415893661216585494103796726496318746980427192277057578004684829833213634230593473987451412024818910537830070727054332056653312349880453114720785169441626879619559837453596586228975265352598245019161038404262062523462200395001965997800333773934506233237261698600442785255268037856718739359232599428573567991064861931580294966844467449192918163149190564330477082539922928277462632318025678667711248209227464809232041169326446277140478609119981407120310724221115842650272463048555963410396735361797947869096042140274030582640475933578695394641239888024156736964594362317913266433393125394915005077667755454935522036407767285988049005139581343356346881857122727665345480229191456186016629662891938197347722663408299390786269230248831638402621611734669139781275017189719068990438718250198736546807727476021840001960470585279086212399977265522525565255815193331219633783809230279646771012099310156996820850446883446524608007641979252732517216387674382742037850469779723870782120449189104065399377347728781895654518363165862913458871743880359987650092131673021226333892574557068877563949896157105932059875312196456434013596285101484812343785021921976315617905130374141686120480088844239090627947593709034508602675667152150272763949617058228251032310519534539941188382577501918875499568655696918516384831304069372295418834812087711202124066236938441287937031192238442615012351167220870995716279814052430748992068517690794584554638729128223660485447437966465914871449459922986139184782442905126707730721512961291568142820638141388503423840768643477135156610264885599598327316813767144881965626105330959463731971798993615897825629693134968255103380296944277961669384410745434522950788800685078450794358885239745868279289526996605881305050820381068194285271100953004030141633480502633955231747709663788405213606776953890451740874214447908910836112511648125327602438820228671527212202727142504108343629613917769647755334782699094135733974516279244417091664885088656999395925905602847096630880052541066962554896221450765226763962350269174994152547685468831136667672734770734365728918165366729870583638424297831693058388906709803942249367715351218253735326432923153945955311731101215315447364280568728317975557875591810226790330161256531718703750608921559494399913942153461709430065776157929602946722675703133872146100961579318211252676110730320359529966685144667760277955364472062432822370132501317668412250034528009084271834711932636312933271769954750064625110169634095733096307495671207892864411806818333833043887058438744020461468427349961902868931361011882570793101151346083904620750804487894085233948345202818093313781686032931476694368966442587153483705222611524109610473429006258370309672138989991200325568745017797566509735784647651349204955171230897891339071300988239101622375567286811748397751120194795982733113591688941431727037219147169033384064584034507021148850285495142774899861185670590476708078714417833429256551966218805797811732492262699099488397819883915658078122611939996907970066403218156154010046050262567229157085112651817718016947966321583841014586948180609462546171365919760561663018481779155796997348317638526193357897933841492853217705835678190003582164894176823893305328199636277542416995807982040561839313596531037417996797133907319628085079113489558897421115628858885220725462356164512446566953064083009383235066815684108217580233669779801685614590206384557799666181853969729640874706847140209083577403909247376767375553028970536856889015013439688796837650801836777649154033512463872626586004099678496199873129851453722083685193031802915582887321567951842707274283278003049685996922894040086540930515713118987500747816097736649210059377923912324853797686807950740242355414447458203281670726786913165569654076246421209558212942649592914892397266562679858491857192166720339070500348867816916237186231152357771184532136838667887427622711781586848076889996939788214311104803251068536006202485313494113767533856531618912495672044891191524478242662409929994168959342873287505693829763278751824473980808223818921765177018883677218478836842324085856836667758428068080820825114897672003341061624044554367935367640649768080215631078506406946998843957328004649654573065614183766641794833122613799174831979601242231074715020373881697394168355670754279098098291576070383265767639422498944953491708214859280125558407946241126477514832066560048095954316997889368543363796765592300405709380856245512795887282288069602988901936519164970901733598818996220289926067118199079034403212909581901194487385050662675475675779380317863752610151133731517114310816917560835506010108012368534691043318006508913044214196413468864954685206344818918878000503484627019568477214881132079300117524826148430918353790698128940116046240120187322168894831175908466443702167742173428736634700772020953026499726758028382514251266000835116251496030985327938938702392399076142847573460355498842260599781105853004281847391358496262211934183933944467819280771717484964974561451194715675391990120510359164679305356941012449077201357714695108771448975496480636615931441645196306021754958285389943786731875297343043255927582260363021395240152454143583963922083255542469688978075893931150478298075715117319394380266343020107682356589739105324381113348210452262203866667794917302932765629363694716578494556255295757676328960864340447427221967634112364494367793426752744786049029489147532278837478582533022391435687004973265145055570067563848252277717384764162569069665612264006821742342144063988289934576330191331643802470517300199809351238304576530768310750735806806665991837600716270247703358876736091747899822297441340032429229999709607749862244072414414251767443559634534811918118562771556704434385399923709187453842785460263138989227243102651946281749645113659763891623163030860978004388781238385506567176906344721316503694051116680323527762041930985068020386428777604652016511736941192071338256999630646572565665943448196234956609674859337729040027953077419969101904087366499944683275241054120490421556467986441668046418277470665338248824870196371237576741198007186444101253369376601482998757181235613208457542347292711740691960861484745037677844035805929058829681085370938301182705740245091347966536829268437847925510009830436094673425930835041244492212313758975520170651276941242960790155360809533438260311700005989057879676003316668632090837221459003677517688666407710871858107194574227318949490454232713431692478819965136839237299853537157247119938186500743381070002283766956750412987629702451788848671147011837516972032)
                  else
                    (399345323169796587679277201890782584080931201453278762089182282671539686551060812365225022387098307210595017577015494904695440457170896436237566512745016351873427385521815577395775292913101460636138777743028396685610367531957932457984, 16288660315170783923568541887938226524151145344393865150975857794266496309213878403447122809053509811849035539932918901872641166526957655592829289245160197064360842190069443825776540991836856170002013415830309781019127558092086564136849744279350995652169821928356006919049200201947047910826966316161903960166922264052245500325397075869415965248973667525057676900415691600807300177478169253395781357593918776933135961925185252814060420607645620992014311193631858453415013496677743221900278200919299022516336951403173393731306292829862717680318180346506791008400960241210908352245260332361358197771001110133721961666343424934343857700954131989782529782276514755201125768453141699811651497118672794020851762498524934079540388546013630032193078991241234319426670397322299636643978814298153703046165151520395297939961986079184090177015543232992199860935280020910659683748130564566949817295976214723600408874768695594981428356162206463857139104789336556269741455282818531016174243629486816070250035703252417272641456513243465026586443725665277705695496907459549464192657200546308705535148292376021630365101637119399153785264661792379485317590266746326778735164618440714021005506721572316278607177635846505865753818640033711684894917672620839345988943170133501846380409927745436714915658792293368754890339384220064282079748205934379948319240170809694574569237679941177610549008535538147968308416630342814351229581336492651859065757638441632457527583824742468717790058004693225622949969317645049371947536755420938274856087352591063866851972111251642284435784884300175732340728559208808288300352230367849936850305710044637061096464540115287740490443315476775978350132413109189030265592647149162502366189862690826874466193107637212906147809135772495550857076167683370897696183167459023045189352252120569717101879965661054686535971525163220224251200025953656370889426596871299265524923321153153968129204038507587867512331351650447328547491460202978164748491526709670724884808465731054499250827585513334188393630366398046467347287245310646917898673007105372299599375191895204565045743910458489978341510203921590582152537328102226375277365824080495152158810746765147446054389052866415470070031106849972565000683746288764001877373865736346912351457025277259680809190657086133577002626653030538373154741932386107576951625519514534375096493516895596901676271388030406301055158999022703643656773454510946802914001366761726392690376721048837539679079373403703138083926842587857281413766448101720727547611995437480839886599293207691926650091147736127774348232447233816617564728845555954071179016117363651100874534492114304959501010217593006544352725518811056424630112787463335044209060928799507941626458254487195704235464751148570865903356401315769655102853200828268513997754503592085857004705772302671987488844626363311285289432446835955028559777949906611268917514769345619728526435577841095802412413016959366272940424548521534282523162995414848020060721059806907538635633510628371205771535718650378338372537061411417950682549068576416626447909151724990609738599728048330843044623411076078656096313971596433550137912712953618743473263779990919527966391225472813761860760898543319125701986967751036543315795898026666043592525999848684777106066830345125840424516874296039466038650243091252863536570449267051957702914713349136205827555972507195586318686123938326384178161225951516200099750816582800346856879118527522148009011314458500666291470179273255082198064368814023355577445217046377998505338091364570774853786546376821112915603067577819468368715814164361083186400281302929466439881899859775509215220112216475084280408457085621602466064484112214947569258362786544797301875668808222865686601697081749276220024874387888845088090907243536066131857384853111005684788885115088675628500644025895367672527805991591211692958811087111582035472250572956904478434152714790709558388677525164741563282524088089024567515346450193647630630977113693185156277440617733566876279841234598045941261160844154370882372762154114105050971121120016170732820718175921920983343649567976191348394506769087868560899523340910755203936040167804736622068699290201540657042889356557475505313027268127796353874852755829915483449720529452079676523116743562301606069685120571930002203721339781019949025054157006351090117950456395764549234531973307114928572696132497317285019342861323825919450117535924185636144557107025818526818889883677283366305499805173128192960542336463542222664040602521280524356942632205589528876800385039024863744129214574109224687346895452358960882973065820786108294871858387200186953099742628695641020677035846718480085884231511610978712927899535335758072099223510199647104164711670978988040808507706952155288012952156599897002162208762755168697944044761031663120200934644810115755794509453636521348040624814079744908871486510850843257967239844370313063265076356798841667968282112653644722595614173111039290634326875465223944529464387878089567465243289436598722689054799225450746286445342629600699076786142046035562384351406525779119651798254853224387051036443761953366900033443630827112227989452117610981399910532029250056203331632637733424000780447280019324838532706575058670065477767609673312911297895623981987402187658041918092894542806132846469818146646090736898255501804940503850111464131426904214965273467101277882320597784571764713086012701552182624287680619920723289212351784638811226953661260183137366675501640290543925298331266524918147476959959105355030745705211860345732020441056839458249446921229226229531092752279479929966261590505911824493072115454645433890280146015699432450610941764667886176412218320332517916755178945732488813640116366178517995569141407620539104351920536499906355991717262320676466405128398460235174581658416204866810383318202308882082438182554651954778515988707752124828037190009293493057785633612691916337525869602156971987307638243943095241447148505302123801529425997755193097874624834770291550214860891274725543181611597752677736666739277193946326161936456878219989460002315039514591163696375621349217373429425005685445851944395917489315313796359031883829659703843935751305768183637415352468805800159747487332723411195015740820667313841139302753988250921026849182954790761628414702913896949967883236276556363596179589563081445827596347932031210644719100960701411426531245935839089628354901539070681751043082621539123655632731165953301962651651087722817084352471194218520463489758086369754835241429376880861507572464546802316827715890353413448014320881788709002716281375773477334269371881695216472908522271087869072882275126378171170831698762606926310555996743618995090793465952074974811179958528211011836710280415824206149474320807325947520424391818414662972203501663455350656148279736204580424161369720101357517136632403485149994326209698088562043511370175511468106383803338190381683569626384206848277999344691765528347395920672500739382749664191364798644572268161143901328807344320362977852676463327012109992275691104006053561892864)
        else
          if y<29 then
            if y<24 then
              if y<21 then
                if y<20 then
                  (987364641641045073340739899459587183772368091857206233998275379185067352635750280995277801566375272084773566049150859340176716809121736320367915618856773765130459293787614863788442638412088452303760982742984029848203170958499800945555263949111296, 372324179614286590877187908003192007391503034438006115483043757731989911411959851603774945534933851769575549615591467148994423499546899756496207183203164166545015729923926921898888818296502469645622010696078861362998556873731945176337133273693392999881985953932172470924789166904978734526173308526450750871222463257951651066235193279882071732247903335410557090580029260421627530708189788560311296220592211245395428657413464705079769516752148486709244343585426373246382185689653087199264746153226249657344019241682056760962424836056588220800352049888679641106865189618669795862382214947984158045520837239673233415478419988646315003768447010738689165871757812159456994876713804354355025728677397292942901912639802727609986803076916458220126195067646838499913913285303533229554990563395382765230096008156653142128536998274533631327118155860556843319587873499195902764566540010725601703948050765615251915012844865834977216550724482123951024012179312196967658231020134557053631497913398885122546220652211892815406429577161951654892923583631056093851388123091797251637853261977054908231294650314155673236050700793317829385687534877451677422555420406089719544033671514986522700296750115013903935832255639443980520006309370957124990195797996799874358864765357198173446695362932301765242552976702870053854400034197177097467121958120052182764298111359893610177024690363634550877684671873751324852246559975796817086093780496749881806914123939732269795344618005674278639673444758282377971747151289553260173611730410335359632170498393542884176824806333885263688796834855197098173547046949787540873724050713780175905114054067331712607348166310683552871189473175079906601298008972695584989464972150701576024489085730729135565906586168577012906725954819910791604654255923416417168815476006812960875790916447565527145145470817651958147084385480013729117326490792754235318371528354311179111641712085770791872514754395639069466103861022822752116190137054683711965825169728797312783261894055562601674685846574695461421102781906446323048266837219541946879440200495937577842948105561260427227884472415185489734863267799191127284139242590414312638374667573775764044494879590177539841456363703685206019913937867538440817332876319963547760363328632896957509040482766727846821239671111639203789590878519564151284478195996856308052849300512827395045590071270556640947359077875754789992551298369554707222678172321291501206066375610866850655996575077534513544234595928885492834741517664903252475742157300845121052459495274986301463795131006960349791554288037138387332588289083458152038668583979016478441607191122400193985828252098923250810164614232141221598795680834212588895729301612940726604936188511326958661994917322975495079628238614835379900337675234662713669487111433186942672877815228689949628734171422910324253619449088512137678097689354453643450686509400931652015773099456680301987886218997811067406522940040349253803086229794598925176613003266482145694088920832905002096392424073713700414760963376262579174723668128069968633405677883749088834099944224544377187227145820152805226399934711128131183322387622915078298663341421975308360043439414300347901710191941580266998508894395292260530736903406981522259642380388350459891177358559178350561130932317315107275353288906589027351749206965326151816513385060727278606016928777705454829701855501619783114308659080683625873003019430666525252132633278986960585144423319650579745292327460089187445575694750520147468688541205638072466223333626516385325545940428279180474651676470692389501144798055111819801918593184656777259395385340517855941551339131878418491235952505951109317502366138881005977112913880721548707904218924292698169671600287578308361765534691788997371030783288355282833918688675499310396011135820925845470405460089671544923895999312540022185525956912777712907741099468546627093404552518136573142720998127826759142254632755410972043119595823347976269774117452132950339545010099107766923174820879732990755490123136855030596837060734571086077713347103631498636747704404172882493939802865986996942236996281142041417289583076640731758425849403674531548677320549508993384600715884058423612500336919235548769637691648911959444749164482935778116191630137194026316502277363433432730953326320337487510440024437349634953883396849941450830567883342921493106710812164754812246029591557230006842536150049509952455600439785992541792248389447964754763265341711441907182224075294640256171060376841328880409949390236011923555868486641627949238574214175812649225958466820447322969026268668996447543214823760834405072289589556093907930512684337858134224758348436604442534846865789379682713020928147951612066803113482970814838195962495926036444321020814727663285215345308454089346307584573243718270087961188126106230474482427213621779518590117691312094860871704608619685947784725100332771110063190257077570116601008442228536778272238433048150476906376440652299301095135911734454708353293903733650210474158055358058633973249578059235805722615653288220708351768509145736801895973640312399247153428597042507220587908541296539416733717572768187053086832952565386410448528714803865150307810294501626787323653862025484242488358020183172492053438484137890643901593542633049133732029312592978687075681337476785570043885004889871781615578977274258842506118322496173825656391115233068899034048152600487529726362085589063403483858569785059266635205279003914505564872748157958339619126783703730417618197675571849657215534910052945785280093933957334316127194272834888735792916762327949003830643644775807751821443583229286651052790741631605932999811289861155904693597869981350821643135154096154447219039167380531455262128789445011475560993460911966856387273505805217804278616082119273313123328759776084266419581202444837949068661930128379282462662059655892187332837838044574524847035224615492891866464526599302407574282301543404929647350436484086242899996670000807732307284995143593381981934294009962465545292978410006463654255075252758309757844907410428189766569531773567299845084881119299011179710066859589716462986012609089428023751751276485838575209223014491220072457229998704385537335073591231291391161847646514921334955678786276245826134376479761413492782537598611171540231663480075213078713759243385971456010678234980751172435533776670672174912785131868146718741584538347521004197694503453115427123684941059281641398783967838702027819243169156209203154852069147860897200958064194828222649120378553126337397629006546512168861394166272911657193347739123831101816941758387346943673565294040156860914721649016575760935153431917281651816307630330200861738067089005520944926026893959878254259981061385975670779355818997440333513394363258295354648878952641234742573589967716839001044151353400761090944757951852806734555421268562099578374424146515364448611723838047704367211343897508447502367129947331172346538240186528466973568518296800873740767384212749585565155517344286875572328008865804099121492253352283140534059796601352930290494065969897058080247548335974688321027401083324364995069405796319636101517729716013228607911022135139289461575974912)
                else
                  (2651834820591468520108227773969161298113909371814779941249298032790720304529891599152853597572927691463167818606763945904625454408101477967023629666658537273983283822988478140595653492903336955723555789510083027365231544754379974450954397613811702565182570496, 20036055225506232884750193125869915913138971680082811753146075736751832256716797182069845936480528124199444161455521087437376482799237877963265030937241118561108748388994018428638267899745910848734875987164899201669482322231216913202273429348645671332831309577722902905378577491991379385774012684356160512920337424173880205702538380259435809307986118006884140227909604180881002644761114218318367808008403308615861119340445594351938398133121365851149303187383424796659225415484193918937128741895993486636644990819402368537322313539809247311083686514365667651238996216255143388076327247584655320299455863412631038157391501553710372645031169202020990096786225619813494153433720656005279285914039248501794306896468078434369250365944097944500281266331386450683104776347975394281969203136374499520159017516423158909442005952172623255411458321537342612119993767093002116656138239332355138666542306277215718068931710573588478744261624159938035779696558223951469125233068400943796371750889154556895583991116630030245618179315349302703096394934409620999451376410870172684222305150581541696295997021039020854927615954387344713708029372049765136397776105729321079071701488119229717232326043152546499154185301420787051141176348614068965214624667309686766593620469595556715360797990840126499119169316820197532485620175732446454676345966594693229505673454623430352016469442987746745317676695504583102474694509735639696046757759097521413670685087028729836367067395976202525664776168601858179814662801790291866629409542787121877356870950779840512295701539633341829768865834278318985361721648013117003294153578102202828960653957738332001831363730144818622691478807401819363128404959413470530441120331523693755672353722191265655993401138719390490063147859876123914492486120024987402570400389302107973994051253066403698970480550167337408909271124808651854695648446399230160239833863994208695749935061307689851706790226770615971591846346739534553939717465384737557207684047626103258812453146263009528146741564081458817680903630877679661810903450783969636770190658228551697605110074660486672961919411759027192901894275482600633644444595361709898610339689009290760503282401129656281811014449265766152649523060240372040291825352658729889170845002348983665894731298012083476407488057285508876334320313240523322088378242281485176488499734175637110976412754741398177788646716853301428599082373646629141218507279440717522279696064753944664999736845994224255817614843410802301447676279038563575140901743454772847770204571371317216784931787303390787047095512822712721142200965374962223464984648994724964495278036228865360341572362520317594476967319530684105343758563699000976788326273871173828125273646738946203858366550013791199864442659579958712905169836675108513625751667148216209259212795689774629806429047253284713092672454502402492350750243870928844282430753366014625201766654854867852446004480901588844203340111481217878745592981160138866644310535303677414490262160120257796432436776478881078634179927563716129802176286112618873167257979727420734445771068428446567791439160304275682267833897683704452762228599233393312918442791085852420951335848566027069340579397397367426139568455913377734187694599753481305839887107346571187506760419796255842599070401885063554675001169790583562012981460582944960275944695436415023269683777808910522032227148631727697659765877915839624038903322952890764119329580723750865939933999536746043518674782089350908188215094272517773297404560336541311489774239849574001528925564008036411252069831484065470008728625364325056951740653970260771503611149753230648650060780676193543873227498095945616546702075542456146990916728715630041070893324830451075435003003859306700694094392198705371706846853589010111205353866311008802053420558788776546280771467008843965175491682416337896965170734638464617532071948635940760829965429714896685421625744541548383076643268314306885188546665853607358715156688368017538694526434109521727236093410390085561384274885255200341297053219874034602944038405706370838111083678550686040834801113472746186261559745252998840767560538402912000378069168482623743348265222009061780515968451315946369604266930619302751448915568184842953466663461017768305283265552382991129694435847979467225604019427617296790660920264259197470014157473932813973483329108150077464736621884443878533500461886465511694037696571655787499126422800134895377794935508073900235892886053273319164512094216320092207868554711304054514989990095075194413233365222563819610124573316015923631898657419569304544262409936596590472372490096066135181550535269086670832493263758961914273112488076320068432949352351909215121937980371091320415073003032613463018426565364046126909871720837141942996240322460056065248220129327474870120588990237891443955331200176454817887312579258163104899826807275217189339222443312027605747174233945388620356138469114929922046611192300103503404377834191422548367332581151285710089458627170244940256225890025360577990066244830255914327779175153633535664659710446654757027329443695490052963625748294300647846130912663556898638738752004447112434269155436956340506309305095778050805578270231852405496943685065673950404609771501618779549812409630052250312317434955956261326690359413455116068080120888645879785703923323223415957365552273626744077470614478851438668154998611565374974092044510615073662147404949868948679404795583538634589905708278174395081673997668484960600311716205866336848803814033800161849382016351342711040278257723313067312713481457198829313878681178010441231973884411313291500691244044391822485504518503444498291241239017675140689929783588097038272818457051839633604387440698976594615718851334750236380078831860899558188112662727061118834645244936723440767328177546298081123367865347207056251111186157449412606658072002866203608618774077078995140764698773398355129120764440256361819832264409996742922705573753514842410740810300301338068026547176616144326104602645965540490485016767924640677850859288853493530646714431988310624916507759531492489275797692583342748943367357950453111505160594892683889927102525601149757012546232658017445403341880531549231994748390862771066123716661205820488249587914428868389786889485280637179252403997185680370478058446869039331719038900458811949391440109402099354191857718462543655001755988677881158538204647405005633880447953999308339045054382686333271230067826610981142229419738987331107821752338081472450185790088904388709688518794189303855155111284318043040772070431061951619447252901864347003108308460514976074431146124855153829571931474153035883545294438193104891880806056355971758421045374229224146267627395293900078946576209463551980151010267426470282320758303733927308718662981314625155377651457625778235665806396357445700149792864888231937683741127693288361263052233601042441569551451376247659921842620245351725646687838688863744452394298061645594556765261827886570411878592110944817821404721888343165429626718010384195558974284640587136756762069985673509146275097475599801431304927667930100938892626232478122760166112025904844276298809568343615590626735254786406835722230817920365290745956349302506300750632183122093794514497305515619117526699839640143893532562155446194631676565747373738536016029281015358450149837604575986070347510896576257273737964500288007637313075068928)
              else
                if y<22 then
                  (5831186472901691964078167101583179967597030731860826900726032834083642121576875835600037714492478321913588657881672399563060403846696751477337739262094117496553334708448018263472320534784150697514803509963067118071058619528888699335994617381313508630082258061032000585728, 1229824405253891899142309037784703828348140126652914304665401389764257883800025443667316866690209711675706408558321672561729652463791923435157363135562769426131334708288429256226847144745817433827617961676157692617455500159957481717192407437351209653421578304617316994574520670823330385762218681623359559071229686940348422818340501747794965426797409350664959846148798298147050639362673481371455587269547755520265491908377734910211552457113199950892496828336462839457175984388302559316817810564582587194176897462913948958815701601118528427089561968006008287788993697707182665853453450718807320498072213099125655991557701370698051048820563765903415202011953830357321764717701114006162646669842283685128690763935860436964653720966726179394059023311946487220356506485009011016065752256239490412976593680746825577470175895844376602788489890556273831629897871222151974850993125609346042129938915811221275129194611651886112286890304773011092924036660178006846777249821238478137016084298600601477912766364959027794099489878093825823965918381082831457436406695425184156477526739600439963356971409544699498665706667742182085884362383108869115678198724990051442080582251114285914532249869075955153214083903373101222796536707928726627988709655526308525092692943157936455544387287349448358996569249662487888073732837054974522852435165258198495081224332707683021918365599416056237861707804084904176370451616173905342341732922577980208351894963074647387315913781810255468459633544201936151195785861906504376504862507273355851661834009708312033237240126801799864679125337345937007838049019820032834639272741196920619979142729508346746981614280759416010126458706138343610085987029353774718761465474859952184457283661804433701688842672175509331516434105701315354499636619564762215156755428998460236387905684995303005274731012008646898823742693954277041909477491233811136787972489891756392154046175681408929478048717991355174623326141651281219098555255698111023462960930177077550681920850167637627046556689393324546622845195276046579234772001466072106657108962855042097316640459519497905111576456658771159309465685771879798109289333099814248189868160327160153647836824517452793723912823671674201505729834145984299403895135578033354780847174030257910110381666818527652695020628144484870128257106179037698129517714471312694265776567248239061917088790876263772919433360856347401021336845153250443201384933456913992077203240928600280593667864048752292084181422167717393826859933677981198270570573181667262195597141580988034010345480850914740860955465703382961337707732433206682414786940215999001478094010140773236839756039014750102030860401249709533531782936831407380644926468536652427953578534281813654405618477407113607565452490803243842810300794424805007793347076167578313633688070121371146420396773230823129402499420665933559382644849822440178817337798031994247802841982080977530700743429922440800858360570384367396692730588265243561490543332120414444889582128195441552586633755729793631645338821712053248672743703573360814992128144544865135977679139630842983734021694358427462784080438574079342253631058646702437662623612720956719889115373074811668743207573912924588543326052239635296186872431104941627399436816269136582852750498606053523734119695940310400127679182143520435603393274277726316527207345019258496266054584819493975720617165369612621895949514541224768677138904367386615653443514844743951012319769265151916936636844705030164761557039560436782383594430189528882611104530779041966678640278554806978214032982849684363768219646849312028275188053758585383266843436461885549320047573617293551299082068370273411107530118019210866538034896848162039333890485753632711814380637334007354751655277637001590905707314341555037400183147048169592195618783800754893251872268665697701252570950370045606502930667738027678892201848116356255277123237399975853590138204429855369759881384894150758068556773128890938259861734245383676998740112959104388334326944758037916372742457651773944323843367853367515264023563632543504924238835477035445431695059425332829622799836842606191947772995604358632032707497381500090416992824371352937887098242260964125066587293821012130661577939913092763166629699504503271910600065686993905735412238370244527878463348900558853765181335949599299241548960975885743406158972356193065493376696229385541305166814892384935315552539496552759136881071161183596757442607817561747910412190729165741987807534295896717567477866829787598944600083503384079410147540570219075350394811434403347771241248033503531388224386625364984805454552014517877757938575645502518475268504910194086414030815391320139542464009783506877317698281577296876851916043623313377142314602083921097238888505092467721338824364258312719156901437203526425772339179754935410703600270157223095439952384872622085714252561578683787284110906122285863989684069302706980737937695879744647652500952329624919385706045862448441427649895454706141648019980012280860196064550416753709406045897073889716124128612868438971943904143910615919950585072960156997103786536085492607541889949887698356923185435831791262551899945670574266052601149782284790327914265266138892568955558965968329448401169893853715043902675793330097223223645736817331484044371335650061297582681053093381496413915564826697342397541367736510346655616689128131146358764426816495824876108097871819618243026081760685833154085348656168018375104812186598842281605682655730920937529208123333894356386339718423184619704614746303912561906712051731988352221952238731754038586361294829149411651714756952121648580432376075128617287058639980690807228140163867426606492326856290191858721644067375992811458284877077802321685143952190833502699564527216078634737101292457001511806979726874188474632701266390704401129074617976965940470834400159622092461071173749136707776529430289421264178327821983282894627348094968097733609091087057578715874379734609875528777707347874099739429727905463980343240798370035807017122603845269139589647150781665301902103206426316007878158727042462561433277582084568641116022979681076510780040895594722090629945160809521860550831368304664136751189485153733001395317684882314710897010813944271683765830848596224424752660373012310427441662039431951982268799311042927002212039039577509910671214901646996712022991767415658037574970266342986988878477346380741835568038047281194157553340678728769097478778545118503411873628012967484135671067813839655879243943621928401836103471669931726729162991029698165208512446881494883557321929282594385509733228159328577161792487701361794948274692425572899596283870941276623213548127625520958012165461716711214438936810258448157872219899436478665069096919276140752565517855148996014234103920967346119827454568928001515698180364634361330593354315241264801137284481729664270672003386710315020184616126236033980222078782109628552317936085088255903992471282820252701350630134627451824766769642207690879001815351422723676249533552666280523292619251488176394013764509774130547840746412160545986829134702975038856041978023749808072153050014153234854920387760567899513172967213192314721586378156661728836146357881088987402378218467084206757240939545452003771261207944490045541859849268595830569411359712786768456653337081929465967759615104664953889624026872809920464346934916588585928647775889014152526588136705043545704488116207313643181236561954103813120)
                else
                  if y<23 then
                    (12841629543285843690123054281521191620055452614164936949515943547606948697946609646278903705633691478941393113278073238300200334108483457388337119662432669075024207884648280942825318484954890890593859542373866237165456075757993495256381442871657089100736780485853565168362700550176768, 30203322137876878908850845636380805264744520272729723819136888228160893260995936511552579940751533360765010277217263552358729149247015624528296964551906501867391012427096905570618164459824572545905393592747449081350964739905452390729117051569334427100955928448585124601303439366811681085485795071639685088183006342489703767408420999447625003560153799687655877018375978198915168367380405081446564373717959095918854140267691454227918262019726744457936265067017672098006479221755260919774294865921129337239376624120324283776318475511578771881689786168241081638288143269149497650381825995354825935374049783604977716486985836669610680185732306507897401140950882955226883878603207350535785331195431276736909181565660216567049863198115152602045403409956809395700017630798167822668563318609247630378569254931394864104627869787286975960470894394916831515067715523355332987952619484505307018967742150700796620346434477093382847301271697289209517257645174735330240644195704540854943577226308916499193730814685414566948351471564768069876548757898354471275451444011397181172297874068261486929970761787882929896734463076072015357018876146769398233746447763253305742674786364564184849396763380394408150921725052163093068141000928063329874293117388603638888172137305104744191365649916251375123079008847202694791793111634935529205896246954946144514648017779964014650838546260059774757287429744453864325412964573719147011289431819234123546532188289791385584490319266969951916136196208704709546014005880026604293296026643537884104303904043261241643299860664246627520366020321995289522529118359852886445928045636346032039480806286030589784722141153976346287720166804482983554860537616726059212674688509018776553750431259466665194462337299657073462535218552704079040339241677556477169171493149294354698223975184153251813919313799753962041088897653233744327700632330115353271116411078557780587418848016811155819300145380737115179742766373305510322936691467128740979153583096669478245766134646401539907792830659770887950930770970066829856971094766724050555680415819826358155075524109653603345333974178064696569900651458022741541809006173578057643777970985291458937120480860530858784821412147218331980394768061741163697664399446416132764920375261153498713630768444831443708051936734604132231935630844478835615349609848580974144290225571787115416460896728820084851190459313466025576160962349118610675171147182838288937482547831026428860531250806267322590290689048890707324265588171779284768306094529777119939621066837808189951601781914968425657986555978713409798482303749464735749776203059293178440990419106125951799403265383715038262502506386246561899995720271182207194704000665638147806581834094548661544672263654289762650613882445890305259412943582558848901631709658790129616892668065563963980728954046319093234372881206917350644668121082804036103612005068771226022689486429799842376783883256156249679833476248863583158076988965356077074285730580943011039518055652455385101342585325325150745265385908345698737795489956284861392219937039908139724540256372882721922581246462158390073541148475098539523886105163110974479966519912479780760206481286795932269308981366532728321455548451108664750260676054331311879554408520371423151747875696387169371107283157168788573421254268357243957519286547340481677162039938696690905667643219455835158822994278541978875096525319927571188207042487798549257284138301454658227752195109000437035277138385372023049252132304339692335103177649587107034828665303847929093512867302982017999590345932595605145634691887946244670538000770647325687003095110584080937548097246440610542556371343040953674129919828765556998422276172859506966121208418141821766748311831692800366295152884963692219875247553437268513217081770632885065622005248811363733137300846276102356348307230398454602979562819722361335741152777536888590965280120184960194316924822676249374163348447155594391644920228890037578647513567270373277025076857371403078327229985971710387490358190452910499451579242492071667006182857849011925890789023857678154614697699377305339115828143272257080868017814380596915813990845101351726461404611341260947672180776338677213540771539485465584596355598811584029078107784597646587129480029650562005583911521957809351032476531051652774512832850086956067185423921008347487255594237267230852070285951591810355885086821831201986343501033802515356964622057900919325828295897013148307699777503360557766266350724380447096449615894053308485013583392587644668077247103678232628361247752091588721010817447268664087564594285474066805744677238400946989185314777871055462620222873976274515897350878934544443493596987495438625810842932873211796350361690336498449866179909834509490687031487602083866062998146696660283326960740307946574287431825476483657787068563480539356371027471157364208699736836958986538216829620048344393174296226740594011269715544908496723024386143765585607976087718085635757580781909104598660794680166796241864164016147439010042592515731073813592402293365911342159382438225903429798191057845999652510032836706327656958492412793400574667722737612533167923171400358625337213505992023135164345369190516317181104955249422853854066490594369304098021999467483265378183436440055373758564720624431545369030606595692429648882081734967912241647733420741044844575177015667652701949412625802661126805447088920062441777873938597612469064190419397081441429353454012497449667351166625077153876151426179385733311000834586787826324462902595246071873599213776829966143141503117234192021436066144787814948291009995419792789030590623763985827409714360844021231783910366826986500349292897008084039749668699105150242782426477249216167278624178471686413489398534172055985052099029902466437420770921341696121326916799017167401994459647190120222427739255026497795943367131946854217210760398863462315209907694752931216328481585550199180925208580238710572619857181924687789061821837494563335245814910957796532625585747378064085985384446999026364183819175249447087677525898620281625000543107296304634376748106356689541701136155161675701731109940991071872286723378520639504538982022582849294092058534405815396670087273053110062049742163485309697603951224898254214584299579008656004916167992386132385545552577758790047693458929235610101885613546685236576127421454082057721551483347484236519763493961918560182638774651236892929896760386042927215603587753425660843613617646156537324774324127349439840013140379381741633955713987730435641945256221932525644707494496882972409748817873786017774732003450417219380049899496982461930925105476502906825833392681616690942095934768468384619419482105505497651280700014691315455447002239542313913653437357735217400935720875076079681223081599455172918125154599134995329116707953681182540436313566999538278772568780845032839956854878314871839490863954777397741937979374998744523506587554325969823268145607853113442451330971023702548074832544628379992426309056023668620770132868362391287929876924677204447905768950211759503939242934019588974944156658794229675641436700056042752777933881943063309797394687771741112411453031014445770835485870452335672296649968555130451353609137640063447820466621802493395140718800801199763138342069127442081174107847212562595633093612330867477592799013756431944495425014944529053463261400876900245907764049593604655695241292047588399454080462632484786118407565312)
                  else
                    (30791213053361731855488197788245996769149338898247033792241363815526677286004172752646871593482421363855140487419241314508243614654432796250343431343942343904460114573026888877392555684453445642480764290247286277569626128575257114217888939945642115421957278958386574184372302423355887130398621696, 42274587055962659569237047030172665658697807435622699403054993851617104702825817315138469525326639219585276871089540282346851318567575817564611782766036738905354600652706192390395538590853974692298119346044340221017356547496708813346863906091054548483955579142168845986926763200987339828419673448857129269562190153916820368750573170373421272929705901005085503983053418853827184028129294044130352886398803189562688580086833491420764584055324329187731805406492719814049184942012346287857537003851277333025902796734858189801626964821310603378094404753010454644361329996505218733512244405861022370742070997531388261848695182385672625474614941246565407133581493174687217103911496945924753127443545095321685639480616854994683532795372544491280284667572447121639192564313505655629109445479080268373380829230969925953421970575173325868003012538966503195612957457256158015144488995076596981451116679150431257753149179944153249798456317028884117267894415150704805022220332476071637428150579335447428000763438105063743688503408462810025414613556678088380101988118968424508449956455212869960936611737473393687774364112860660788319866078469453361590994395864240784671613681178322209048993249157120988677985898992110763756643920754640321555979247325723372794567096708190100417958305530866220548514053573585374571968221782992254328090329452432607061870430729061284354522544872720305901210196068585985980191189845669031454975032646592250819622416021570689987146125732197475443542688911297053477618294856675730848066899150408810120968577133571554085127413480099867654558725055522120127534472818037426807245799099756453129912902528534846894077773550932185667631219048245748015179648975416224034020986472433292547607281879725482556439722792532233748247518124128497569260822689357128611014137184052586851483546253717195413147183752525847469094703590332777168976538639858558065253611255292010947606890854112847150712585769692669819032225834260249996981186662265064177086671342190287563593584993384881669679305955754774901776972657767384316045087279283213077678976715404323447159203824744960908066339740955538024977283346850454299265871973131225044013320337023966310099529862424560061854173077725237616681851163149540290553362890727750896470364731016483669223649640897263987720003624866782054009175084550438168063953369100037416923885300805005407694738779009379704266109159955511456378595798063187874946453751762218101234939241849858163687629596851885779114297101314684701625709604889732673298041488627095484640544808776972570588338207114564456665848669107048519304794536451834212712030042233031245604135495151360658206855192811401768887062702271753119973398670782575429909618218408812277680854696747953507778845144743352559708800971115798343821450223497099225543021950683376607077023090207908612001647646100019604007343302753573352234623696670809864616969969418334565723175447108881124738472349848121201164123033035017755567748140337241175129192221968520372677601989570184534011840924508669323530402707948878393504657770124154170122342725813011595493378276831755413584808872139902278428782288857296179629378447780706992802526634605768019454786297152220872711019821543742196073738666349518855692750113248622105767775142835808633868995028963456767369274242389093505031003999433946648589938448025369162905723445609167196728391544109610722025464659166717240466081413365513746822677755254184801223661887944941051160598997492091671477712965840254836638802816014651250189392260273564914647085891480295471126679829345670434200842165314820592543797048424605131702139253681324451365317591721080342158504363954408491580178204387262395638915578275765361664519090746479327711210907399717401640926138807584401304492228217286993544903497440688285591347113949033621688864880958411961100279275492548587265967983556368232885135631674039075055993545779602714081534909135812412987188158325871210776318448134023170511947506376200907062979270056271281323476317514738715382814034624402735306257918549501210011498179475583018180886270749769441221289532141387395181929520397811415763910754422265832143294427131385107530528714916641373883406474443314019947240894145022178174863413526153459639753033297122101573902075941304357267586350553797400992140856447902028356249585809889005365922826668436138050407961649271725817657639439925318338981554284967581829226424193569443286140086310972757234935011777086545767838490765384779020640791375543024670510748920759263828245887021730436545338313828716617952271256313737795244926911030500241072457973359568054300606730749765118205123463060187039025294172019593228807521194928831274409894075688760348793152295791735837221317739717025991849885355227370484589027915298530624855303997611111320911831094284888099662564214812539254357544024980216037989805569236121921817692695219881754916268146664157371355344527429720513043010345257705823644187321868581690208816671702382734480648747335013224731666027975776027245657804983588115815328236805127502071901820376675019212367054672518588529809459400772413704541203425002215921589051063309216820004740035418624326303667348171557604129769583431007589822349148125187412973932304752151737838022140029870868432387465876999821343156850527983614688588081448218560648230204579142702987487708597644360389174923316950961919278772582385073112288799102082565580591400252446067200712221198249453725848626867541050127578664161325469378369771960952479767371876958789962231734567325143555031893054980351501989432081391035050701988755748058195100412571320518328391667991982587848993183053927170331581661255077683658120863638790347046767855098674319056642273841984658979148935188142773353839357749448385079938630902877981347588600716715227114632496956772425055010465602262253766248356709222815234456491351759927288563795255851566722365389104549351921721315535792303798491039858591137877893320164882052518013206706263170339037377525729922737400366962118519580296661186437677070766958472660258924671931655367055101382212706170618976194272275986996474151167318795642881105242873753620818408346162322498402534540633757928407377844522639341972949895130505860144170918348894761515277604910288526290648397818454195553374853206380324970670874695497418408764791085637223846134536645458404874001421292977675095731838625943123453440183913034665396890841808269793013159789563434194300621104176465623275957520348882131243365676944332085581115459087990516554951057356002151099419264339969531826794835125282199140752889040283637163397643600072303104665765881695107535210292512667287006815164097412081312773444207145345639660076436243095392735586436159029682265273230978721167375904029376458281369151352531018724343085565966950957969993680856209669879886043175188366476844698109052979474718720300958152935568544894526456695516316863830697847049907384586274510037039695849635139078733541528282926135494509551080965206849784710608042636152138809279998497484781223474718885277565874356915359152037391290772771209887653771215087328670517086112783171895279406324027862136623057306009056769443808490381420953740674095005833109742772387016058484843960239127240540232267020607890605683310906080644858336311812938518788481580285247313914734881478529548427480694489463956548486585880676131428715723087235967976195788557608411283876480172311146249673277640788790660269056)
            else
              if y<26 then
                if y<25 then
                  (67713315187011799588268941554480212284943410090215579203291669503032229129633692608775789592348831378485263020018001784908025561313692593665628680605775215862545595605286254395714484326975618733141335261186746103471172248639478398750176079539079809981568539531388029490093063150605825376148483689736485535744, 634475194530527527598899445726685187350051053479306473079465435457755760649619313245336342167157564159349244208315365839363895107015610431727876350728524080610768895860681462300032268386860824907209883680966216704694834753519187072504571362019217089964012678891870374603694070892308601045821535665267848103885283104119067548874705179848519241606700260334151225767306295617264197781027649988629059273506855564943499907943907801974833711604912464463687172292302064432006587462631203313756892136069343110213810131949162126505608183213129541741459016198839025669124689776619008212664811511567945428226361800462696562152252679849530316701420293813625036842885694397580172991922230970705139966531869416444690059335164713459312319210552261455864467496927628134157293567539611256977341747747675532385440832369860910642390156952786947030795275563430957921704182222614500409758250555691794472894824439560654411044367112536072687331689777739095585881594272711670281391872320982698547112299776015903505274183478455700128552944979830091387260974058653320882267443083661578900134210433928295017569157484245548207851272852741612484491709787710881390945998421379488228780245611387602374447359630125836180203632562855778537549680080082526631566148759521636175589312740296477434016493484224570599044160982554947123789811431045195597657326132690756333902073637229173244334879128567591894585529618768659882190544944822782945051004459481809718138264762521592761436031927136018202901869959437488503278705356928821122160087753659909777871147673405346511077704380016776135090939859427561526647567151736788070562441963270115508503250090347722431122591781446676506095118972727344205460203522892985780020486344824569036174052589275940277117210631485517914142093604382207546070492330147666006287613205212947971013925493724452126375410630841013425376646753690037882581293718404289127540497191387769672053350136117035077820201787284018630642949497022019957669244827749469663269890793651591843985617008352462004953675337753738030724958000823275652237219530438662933349853596513059848737071695578316034941233347549959276987186566260866413383899980568606697087627284778181305464252291796497735733236236170793236556216511206453387172604265224737417254253399270599333886346940256892767305992894060945838189019198157828178920493703847856572026754700340056848290232475706894978928245949242705222528241513428975613075679482238735169022358379185896565222654492424831355917493835639504885739941391646624775081928007588955893821287910558506581923136762850383504715070168412533371477745036168808537325745450518419669913662104278703590086966442014354969057234409544793123889477350857340595537396083851601970585158106811996900645279273951228356711137440980847926878402170750583075884497106528641939951536987363380296420040457308190930065089405140360404364629565223623473210959656573612150306754752138015784549795448713896420258898805376712817413253520602902900041465566903925949671161382734930258458172879321633396506240477084578983639500209480293723593451233589944860492585106066687602061267301776467621200452735753794578016985450559602313024385015159057620058051573053753108746624049256102227047007724453074618427209167416975289256486557828616344002267182561825540927473321245732179502694578111835887559893247445057004994909864303379546304564518999862572668781901755596681711974441677444009361157768891055754183252396741536345005709308043188110585594610685924751565243570436334591380884837846135208588703535300420592227235557381930088791685139468016400185267721345361857278093046792403920029406950808237637078742301608795027024624586817161680137475738060647399835552758711093621796938421386789709061329494328367932601198686028104876052053519744406066483093610654992924175112182916246975386487198247762664911037419853111241199990675728986343147400715610739111702124687668951850670448137159568129856337968428935348910564576661607645174214149246662450465409367353709384079538383183914111596648914044942786861088752382299556465796329329395564929413934310732445811950105643591548616011796708149056853266055319414266632199479910964299049879869350938582820886139864599175997075194942709717412509498512746783443522423340600975994709231210655474966628408136929752631117604294425205018210422865783113261019454500525275279850114867507255683298568441781365626052745644707082724665826895845213826146245557937688619855798394127272994675262934685099422715272901833061313556987033511634832991818845491624083346843008650407582225571244394994136394504157507655449431416084407892720229144074837122569024642463368288460554516826593260031210910042320204489215656971525068598384556268689557587258678008739519368100441365163766451329865169291444589499414004201595308953316639033620951388814928530066560952636321538719440366662874785736549815178416111607548321712692285237404899340720083623649976769797820189920432322255883078730974596470677700023269537095668913976972846289927898129511129092948818581340251060052143328008403011628041569085988934257165371333004954036298495661320049174081343868417117510447392031228321625360081322980584828648287556520762021422284767373272040486450659412549321949456093579031622414002174564005516318797451804664216038368981390720121706946857683688974665585194236714839433679304059252083027035205904645914418460592569852894766104486607607284862544361544738461386312943861057218513941367289185932246308249157566636517896967221992295127749944778624077113127749092590434378178859286130690788607246113539672597246209884533572966623844434486775610603341444860550114570060210536428788044744451960998997868858495042177167207214772868391391648661541974822709636981793050593601002699963250628698387563164011860456303539843068681076336049202512941199096231143915980079679093942375293213818827133813908447861866327596913539951256770413995708481504064860051392439088725074339451598406595736277942903942699302391516298693852426460286855830445204281963214345758392965457756593175276043741062715028379072168564856831611728849196188362555477438129620351668345065805878726136316208888454007377305833742804250195000906450670690898317207880213976906152908866563937846589691858594174088558863535179445641574043570382501306329060479645681129123382459509303829365930169212343044981922309552420263161141840525262058316382398555101963356611656210540667958192338746612994532821904420094661946610400756417481517806135811702080368182465657257575648964434085862226697022747439889117544309707181213485945888746585641376658772974755620341092492106604549269927961715353758049884048850457707518732888463516911078193158828306066188705792570275412506560124112756815505306515393396834243497500963161413200503348283050317117324886668455725355818978924268361996545933476402086370065119145427909190745792413687365210082548106283546342382072122400586142674006881127218964054688053398183031820203889959471212316505187431276592939309939349942158237098424249445291931283346827763065681661746466411764981583659450349170455599424385881830950002840401020684102937538628207824601159782989925942092548526903593720265484550592120409121756625251556160532378698602788787950881772750410387647254171974348367233572670535729639295715029426729627736781488067476170257889216255839027131782941384968803514396144906240)
                else
                  (161449786702709802682720625712429243309673973020050039416797098164189815163629942038663888255803009474053128325586787742787397147930450503196148863270578561495326133907205384750143806022221404105782525884617418497207055573900810109607179961933389270448905054971855522520040349578581293354021217227134169246903729905729536, 244019030946585839410844415376948560482218493839290877361366205855442361324042894634612960769536313612862544247194319848914827061970131024451921621121201417752450081696696771310471871436864179541395178277396123297410410160454735006736271858275263003724818699923987880529357591889581743053468199504752791884445598330831691850263184950383355784877311872278109908497519794166759203445267914300171692319744155222182878192011853819839522180928245178900629579899106655533947041302680254531123376575918584401476837334124844337238335422681231364343295446040320407696344376347241144973927332109121454698176671244063006443035591533075012038930459212212351515019443492991460096703171566525017483623100017986465754949548188516827213957866101382653109461558311149944405340572575975197637254080061675263715866213734483962626081910664344238883526150587014222131988137857469494459819673119321822722046132505161974305349794366345980334028742066748827182911888140144973741825533881973662535042194710125239182494588062145297052251312990201667701551490165003211296039877525293813650367983658798905199308038666393485273465458792161930412451894718798650203360678569911475325068869606806420786664112436692872884893852554123945635548597326635734575257722669053227779536532428617084676165299631206094477416464577439879026842015779290276837937101027985498709507046093835145625468101121504919295744974750272250353651536335463981403380525442148344480786562850912389392369136379847754189006184526081525391379424960686618739929832720542257054188521224220225848213453830432287741625030392553048072136297598351760704903615352080863070279660945323759585122984068695749569733085951288018604629026489152659418785768462092946218315823177098071300036105932627512813970084819943574548625642122494275458473704900023655474818669809777539501629276184975337581490274075861499354955519609631927885356364117612057281446750749329038491075321966002043264745466283016214844710086785590545509880127414620310779825619354808487372461711054450980931511895493539087869156809905442203443948908504897343316346525374151656705813789741124642826178809433737293301421176283087154782578216791313863225202063148754344908995344758743037092922444299257411331153058407488849634464179458466340024364321578993980046004136004557846280602462499156918593400782034157016964624632570818474699249768217107050564294794358477679197696175194538798582289687547132608833483296021780955889769003686284178815596426689751096706051474400410997189601102362236004164875722622874955533250347046551659377436922202571664650808616109263908177723512526750247998875362397027135208613927199022108701638100789987493585183576202611469939838336437714269628115363669673640308719718764470833209967540793475574405103959796714918516829621823244442315369041160468775375169796182364875462522971798015757971230228146423548822071653715088705014563861765906429732796743231943988372729001907296872560173320118157234452412315634476334126564579686308085240753447776165696533953349831018501961507420691533464469397900061576999574359145882905036115588950341364126166031486415054208936911321703459199195649360369480233522521099901035286740001455356206791757932210284356232118414824777104462454567137292094445982753696141689699415345917439663818326405648906618419961846022998412638388273731336212285774043750676772115389111899355199532835760042069158277671496873357111263077563540071152917697801959739915202711650061559745504007537904273829734915311339996020843751169384207905154647585208250958657329945949312504214449905077307688461620797693774295552038432703035236441349071513378364927844686835676549350008646276834328131669747265242585453877025718328235521014899211237254847100275073850689086698269298958946665503021472770846586476419749728073748629330789770223014692301897268190101438218151996341964393573347068811153308734641799511856542003095469968225901195491694283003854431950823054976848932663276737439010563136051535545198123170132240837794233432416497555897681155948810188004825864411407566134150148036442588378196072830003564417981645396437647706409655887069863742691141726470219073194414565557906616036963962908391028760600489566209089945725651768558056936866360128384848134321636454569898234396644113289319771228970370864416780352088404833622565439273066677970629677156758792629660148679322475680335147489822927585933508410944811784492814102575841891038204097398186538958892956477446940047675055170230854116136827008862778260073062492013895009736469694199243030564749311535362049948927684517569460802462212059012361308346938760326113143942261098749489863627415344806075404607529393029002662341269688071873355394742334130154527729243665393469001593981410704736590981187535210502009139645236317800254938709681537266653391929608190439623550461599012950980984877092239976786691697776394013589245263705148550749209104858400827136043225165272012236063407284480643726741346525919510039291818144097736291859647682996649538668032705968516010052721122182352492402296958804724420491764775525558547109116946477908417655034922352613768242188101391899492125360929099556209174251292118083514345519819168057915880856702225305968062833302561332750221202815301833399539894027483859960277794103445556571504181285726412810291509207166700967229003669240422364458481398413957001431873339877023684782674783205723358899230858178345822115968557949702523202850270204288045360350005249437483174563034316797306874018965784292116598439288442995971659370697234052671126469652226627108048413551379057417162162050312023363816358182604833432578211635825611557249254665782154923521693499300740342780772779233047527453301094079263926544693215390092404764218518280566663535317300758558060052723289665234308162853287592680976918073672400454010689256050278317495228694783020098767185236522195609496585772882732779496641166131093441064862195265404283638572513917871892995133100598025739741305123581306888017961410410122707426611999307322284199830210331681794874520533437437402958677325687641799731477344142050818106263785234471931417699659932307264931353509416274588530060825499665649788743200511325446144037721627944840226371540570121155816212662889831820305863698075052630033894423393937376830376487596881706831844455326400219539026948334611353517056983927832521741536868100796606234190819825854085445065960586980086511770196977995216805806600948966320480025370022932315850658919846496917217939893090432553677556720706884540455819054553195167518738051960170330507456990474483951968542018157091579063436415684224199006508381184020306116829384386307311195490997424684702119458931287313735357728098050488789977223466554557652191680698477751416824898603890753260309341556697912892096647720179322761215658180777599021241173954630162183395206816171362758385238092236666807990180712140944541077330752539130389268580315216735762491405032382122199878333420195360715941602870346473323407531166187412369974525617331848300263821646157152670193646480795973717768456781075886857246820981093132867949964028795104817747207136927643500546326107684317613009125014799610255411793934222398889456225623793857198473795062378767879474674656124994116037404062859229547493056533128248563238599399502087661933944452125334974677826153092110629587294747196895434826058398129626716022396957354627775488)
              else
                if y<27 then
                  (355005254253110151984584683597433842149934119842014464473718673789930202746347214343318945646600428594173200361422688017357631151959795912911809353487780454211574142458670986186928566067924443579868967679429140894288974688806260121909391292633455601965712344543199740668360848166846016001413208637870428940541811340290914616271634432, 275405340554499339695890464637419142250928691701446546561665823518152750941995452330993331683850880190961912728597419575719865071374967077015003901326945440909762825009658557481430620095825561653896406008172298918304542298583111569524537191201449093165425484159858956506185912372588568514293225174105732111501977483708681001895911803988464884697860323129133815579671855332136963333475809775201338274644776662676032269701440973547743988106063702777976959096926005047975764206870687948886120646269579643729114414765836052635094586319754845144420332155152557661932311222233549674004959625032446909934200270784768700851433642472464749053527202536938399074397538887146649264409723472154705770841093996120864333084557544796129613331371499271540144200178543941259694991111760702796549212928991467566128309102526087621465350922643248933461405606835384633920814747725299930682649154521028602724034873241567870822479849957008281371920643872789217031283697503086792411941807308220874758883474171314635928731639724797663066331506219236089830727156918508677354661764133188038399877307111894631570658894193830964229515841828322126649508940757760723824036118976627725742219188187118919204733360253697418297076372064046919502664425265953001379811445426877844836352010116625187876586538935861566392288158252690426541019823826845444467659107016021223979467534938306659733450327748713489590646892724856206781426493852983874856732791837230428458378561916900626936427985462408716110291497473335461980022707339960042230394974958266880167947369329769467755992028306631785863090346935939652906151498648921896736124659071497650961599467157955170946634050623255298219897260023901374348270298379590944881921388218571927679631330167343179430800015075183410531293201323628526045938149199183285108636535141930837664698500828576425474785679590649349988497606668815116143592287979999212063580654395120361265247190027294891214313094283371901582597102263979896196545462670893348125825773946405109100612026393271618578536103595641786107809318418642819567600051806526800390334247267093528204255308149040607463719808015618828832346872148397778236342541534099937256002988077637847991310777312598916542921593871524945619392547865459507280379021434921032162871263574228156927669372822229571599839304168232256118692532140904168040400617950400671907516259457697504257622237834003529785395092196776247584370464636333960074500192543408067517136016675211821697274087766681818034648463448727281493287992494281683353601697333122936180592743856679428011063144264548093655110567977900449905065935394775605969629075594974428600049256590136440777586077322723247576043241082248368444855949699678454791199290607594313268332394170411023641615710993940293657967661594785771842045164814916340589428059108432943635382166261719770259686784124843656846089012958518653574762047660299603021847403917230544593114609762963446440720791290377089567802941088579480990536962675121849829842135751138708135097393745346931585308916059736152699519226608816599308006165608931605264371934429244396184603161757374912881002725161610221293416637063763154115755445865366740267582210637796790675749547169877417403417368433620748615130819058699620045109430461012608940605248936813376892707553581163397979651433240679952429816391006824634040706368876382847182943612320886565497972967697224255080453677159702321485364795420142435024726985985523498015108869538036691228933735104970798112276770132324848958007197233657480370981113562972065883704584263054278345228909950288922346926451194456714204808839103847042204005085164593851496730866233830236928416784085004919198772996412902160351418139406690008143741376211446061194146433521333264341372056771497148031114513267399732649951155134878498199698900670625025329421103174971548568949002851128886306099272880873681664509281346425161804775324760421442226377200840566211925525393921705740443999594812622991380329782716874163710898629021365125222317492587494038548646000220280598432277398662092985975281839809243383788068131516862636105085173179600737290508755876145751956890751618549680202286743213681464332775465997738747683125859987580603404871916032664611975755901260946521863836476882860055628796957449773149810902749390273263879449434245021334657934956468698157824284259072349111049223904027624595942903205547652167796704558737184572596352331143423912053338302867226414882559600025812255879967509501505595162022847604017882828463793128757124739452607004574611815701827480758695620670279379324260611556710966858116977130279892157858890152621583615664549371928815576061322134024406432196895247403599193304187208198322237957259607599937807086113917876128887498137700486954597575846153213321432425483143913027193769377206454617453435040850949727295823363384863756493476532432119695984405021365804048057717894345060652171435250988099480541180832414286627861421856447658917824135432047351609895980358264639125698685076603734078726581681741536569996313715233062772705242795218083131535133410740279279556096878829463461144412059509337214347377583521030671240075045888284523585231203739427282552480468462258992051553694123971116954610405559751792598241889437398720003155751648399415294816386245316382230138923110797357602008203429781396237330724187132863430925160743675832280645207573024362692517396206901813804165505526367784278445841276356702282647450280121271214649356747296011539490640392965195592703798821045102568293022015946061389820360716506297109190372068682840864598938409021987147511674547917140201977303871544786086677412904537487239581762861062253786535657632858586643639404833832572189069212698350053759744514112981360663130053412076985908706357980507202978885299475458235183352992551253090320552313616206341613939354023070773538018487060857194289240542048944129698776476931076232943946641362674728595776389667499908985175588573858403085810420108623193819055497942223633707699583166840841075842131140001833967001933184396374315128766746030572599826960760666432726595955567252944192383853234584699886043640051917819814581967817608201665083651682700203966310543925110154206562511646041904001933469921344533317647962340083030658491500425847192913727203008580372582364077881575944665618690921996934425675596392122190341042258935541033440437266679419208833452121940337390204552538949894392800117379659563187614704911016381200038971637505897996316984446663907894178509949721813036575057106380159298043825838522309770522425539640107537051253317841201419340101611073410360455761093159561231439819050058798020459403160476982456015649207596136365662569506202125727955126685982520515262559942093754712181351047180755332456797815500259861053148207417132921452677284040805348313813847466316482351796732369375893573645113112108685063354948965538453134525496853460094200692898538335900171488707715621033686511259633797239246059175982229675709172109261559942008485406356691086951924481665606953467554225456140958542648388399644627319774825935929809664364553137832282253395414873430728201525961340251796213256084113270912198011499171005342181896266533561536342904170572963423938783690997884979087487603264363920522640092630423067000298179647980720393615103775734728155136)
                else
                  if y<28 then
                    (900141329279971585437597544907207760618898839384252840663920527134237212355976302904058787058518997912091971010276002396253831908475388665999604835011724684699072334180287913543675950777208305871792266584828708129653175359790563241444041565646932951152624369721604843201312509846282853248888640779494793824641918028968998376234401308482002419712, 423890982208785273565178725417906404410146523966309356541547903383651841310301610136087466272835799282237074743730634967703952010057407122921000080149969083958123321546001185529761511087186652800991585708359884893312267971323801101758130106994276734412846724353525237892757576812596694827599713786827330711860566442180242163257927228910615091084740156005299282336974579934056271879281099926851317168847643905415889947210385308228062687633452116469814357328827972752069585914222579460692913001696461368028048833716203527859073517206658151822326099277841915454334650939102447091090302112989613341634059188805998061892283898597929627282928081087555109860946603418223907640932849924706582867993423939639214570299807079384257777843588790979957941516984380368624357882868323564893731001326081652633759633724761728873036037321470405119458420249011572476198299867480548989266131687866538006491142766394934976243869378655517476193979340904155097754207359506727728898170333395936644175514532347477659314701606561918162625774985857205771523648882740204794423662973677737945747905225590545964401399463600132556527489613986817144746495430472701558167371375666622360495845695461620620305241253720433680402541867342152189978752875637034493094054347168076607679539238495110210084961378132353592808792223174427256525443135765784442772855306488767850149925896484568203942983880229199052728287440671522299110034595006419391794511729723700054240668298552783796936890036890886861755747095444793423613847437461959537739318369710015980102090396396784707689584110988096278480676873223737895831038698532859764910351431398766102044213548887792340637840440775365734146544211737977097495303445217812137673987342926146975837964954748559136535529725499393848852113515891298118234356047131688227161057010195764109495704967420536927027107414950419777068969077877275907101431960400853484835899830671549424710921625653320410566264832085041192243078543662777315469502144442374277999881485383626820004376038842205301633509190609748346342740636131247687749170629747001184137156348628647774706107638526251692912618812233006529053804773214390409126652556241641816638496769493490314042890600930681624880916030291156878749976724478544224932660273438989700636014187240381560517621133145518920292067549351747847330963510020513166067099772518472081959053695819202294263545503522640525699531327242492559635722296250141054662239835646851464490183581459548161622390648486842565177276734020311976102675335353051369005942567205633966928849443963864110474435949151677582265506397288995159311876915113549918334287870260338305666929302733243345294991830445859617948442916202948313313754632464029296569165426335381356190008335938284553997335833007489541032254720398998717133028889808720601060088082101998514752421614141826108768548308468662921175080010532347481791071102535382607776562860320104136630232185450565757630824080715365427116051728818586156487411112770131383935314102539985959249338360329036234841044329789632107768970419826595063647755893223228234504960219819600502311980112864803496867240554134673137938738444054983249700700299932708974263740458693091994450890621719070100149369833245150827895538573990326183409385908507488272919875483952459797717523212096247446346516697844533160066410235321057086730726574825263951931914959288469430797123193197795833748069677639518114642345196753382467181896074024693908498468358850747239755153453549082713399629125386578228522139428860954875278557111574322416536641569172515488910603405181360778846633741874275035500182562016794560580607714814755671360416996710959247322998069246792568045515907432427799215442848081629776892346561203089388524822558375630763159537026296486784056495438364284414271145788156071130004246872448114788682188145238003440078119353077522798500919586339889272119751030088293953455485442823216431212049556801324753440733577360098457788024174620459236506341463002719967633617496800590667367069434890620955139905129976476166403920122901428845614896735441870960354865954929103009904034293892198487385470712653964706923360285766513078845054590500452870526078549011870601660886006390434469809569394566492489971366677172226791685319359433717786860424316409242209560932306723584006178499302656909832177538495319450750302683041587272904069155991504147143218789267268914573645699380692443706157218053197841282210972610829635657676569434517889088717505297964888025063797725563163900937138305995243226182852246877528733565820494069360280050385165942535935728402830956742992079783655623156281175725909641293805652588369463249496213424353016776398631934676205406600890696359302490812061249197141876064815971783363337379899153292639357209767340593830502431648280521286918117546595674799809028576308056990913103346328542402477892843491059013818337949243016137890130968389305681637505447049485761605245063675303891663895596915232685168029302922350845233493127395176263360101217766149930626972418816821219560313167927806836233577974803630442526456859300105408546534940375214907745176708277875254609034329939220062571651532710156188147167723761070502173850004298460864530804699842857903409221179411109018183485570136649091865907585979456824679384118917616351341236654205182721991103499132779522103026968697618451141618054434343947391795664010780098444276870969664757662704138144957978478125444848930662575920455081302641235726566143195670683434214888284932000346224628064252977730635126907776779958687612256882273696395519655968408964593546775822079205702877108226329651024107793312080563450939629487309691286393534660726061617377778901697153553070452412296873713503816580309555486728348189933278158317833815033891459117627402615784976690012324752261796934416085460226997171701517414344210849667972561048443222800584115511657267284284623443965257169665097980103206562067073913661784164374370352388611175723484000062787835274401854097324835558401745724656588129323550522537344447166341091197299949969680819632531700861229926142520633520101536338291889959265068894521222270029922478350152649915270302442960113212160603530689009048891370479530132967808222065648078754704073797523542304529416102914076439747755143163114609679418313202296969984816713724085991327130297895826003106730068966344675377002344351299044330945602993308057781115895860379867395792616431709281948633832013582391391756867608156056798559952179455558718717654051775634865696504041443490849022848295130201660503582339832554756154330073503570658473111867559126900772687806760227710762398862872722669944375050076458084291104889366983830520201958318802090539543577177968574514440981635076583444436170005910795218682374771164731750459879351964064907050097964826887680259052663957106744159394460426676846236946918126752755941847685406655460605829300226593083155573579012584479685949925983783009312133009843607088625948405936066808005431500663831926671104255523556516558185680427635995166616901616146410076777439395974773941301390623887782448528505792386083443563943985317402980324504070422636876311571820725873020125166018918166712500345418522134418337660373421416615715100904882332263573533801553753852696585214387565906274645225428657630861513699864561362941909712704395712113131809834886890175633261636773073875205680172725412658343792476589315874666429870317532891234680612207435206698263451695104)
                  else
                    (1850118244817932008007641635822736386360065632063554239483483033359825320097854927888001609010432678957799533357877288095133401241147178711341001617129563050598217188121739021150312758328532517106870211719654964111213012431588419518999455223311171646619925475578411977635873840852780231092924785620211939786575698326086757680842805873720346247755667817693184, 692538142623322785963334509808058068817304409242836843124951894821424145931637472180729153473716934496562433860103117027110886166388192072620164829832177879019116895914135571705437391964105636507051486618623104730474519935157026198679431516470784662177117024481642971344661676743519320842301694227056147399352809418960178041330677564955685726145932557291893202841198782773095433214438356404208674104506018210694651715256695271863542007986506972430324703370942860540810684531422603695496956784901773169730675934383971270184269494389742500233233467134010128891644601966357960634090260902432739392220800858273076171602547365900749860165828863752671785179169761643281588276966673136890741704188516735285716039298032096397363904962757135585009531791462406230474099475549298331229274016448280183819674894600673153446466669234428409930481381269473204113940098951964506953141386368054674410216018503304128984648418480232013844784699603194279799684409077860885955187107570363877789421813452409728877286231553907846654207259508037013208162129321279374169349619378089681274579548901176409167201679659086543318624751407115563315172961207968341320308705511517206045747721682627150117104593256271079562107429636793496174857400782815637782318067034800465703872365472700156951029440156416513859624164059276258426493859584887019178284411762221637953411127045740871669526666252313252374612782968884775912812718183062494700723082798368809129664275265421318545480552866286561130820147307062664826418920883564287805451259489848477206138737936788456447375120678086011146070385949511246061099930224129863452755820458351469550056657347923411110707383572536383973045612029846015002878325767976267514970803909223347005550732599826590426931030179564546925619348486158096374919204248742544671019451141879195752687877350039249521748098724649372656112508739217333091117929805916050588587867867903940180605598338639309633657778226510606617482991669295335087171584122387710329188126650465164595924087753342781921363913469927674052172878137811896792808244662160472839383691307105577181687235815350761951291194033161763727945253868571849403914119553684960776654936214554757104969879918806598213151996175509405057628300725522058430138003488833732550481626141977738272189558953807470904043519116769970549196149556319433969395621974045295777491537647020426765917458390782201519530249254353248883466485840196510902788117717493224007069511183088323922936611024138742461152157731269049607459573793413166188643473803287408141106181774401468715703679499099818524056792597506125968032194008469181993037837002898803670192402017407561926613921548558916169601393261715994566694974888510485739015326565165991253096809817815806533551377642154699251729339064068595336851647525228169404541462735214418938680200212007789491251489496921249342096675904199163634712387408137347820486288417573870047056752057609260394446698524952957756302271647852738258759556577913820074871040532108901837672128787050037878944500042115507429846777930364650838966788439211602833100022856712729735447857011870485458456513567602624858724813574533907794311524552584475516548856908858537585027747682182973042470169167303233651335895806272746113959323696133322652563001969356706920919042151267574860904328788107791507928200200497269159615540622203012350265180017133853870413765925787427084355810655856448201236823122511092069296905478239104360593856020041010493790733964365188043848006575329216708762707335630168522284234150359089501634427130594381605313721804464492730825491547484638439232583640131335579802481168206899587107119636814660526579275812864426600313933441371308004490140818730280597219830336929263517974858898666500832743369024260096352802656935360133713006056057338066359025577975896549128476196831879028392250386731622333554784282414272256013179011593776075344189314491598089785123995131054281893766083500070204312428540993211071742827445045536349445580356708154604138694777533924579002389880426198484004130324976118763777445741872088562504840012723329986413873341896197171765582475676245740037441630522711222431166725129316281440160725999523284618222030271946462141590207529697664020045979165446038548742785319493336270319626823184473934438350619622097254991592470941389939085576726356036333205169905960382114131963967002382336584848006351254944293365826764672900392909772895266254940321990593712982235444399440671415569477451145578163076051594537577927006038912091702919283461781194983970456821910379016777634385048844607091485425686925236577683580605860222898000434887334825000197666104072781822432367478455457061482170505681033771460365604533416102058612928888663291592410124557894865873460420672029080573503725766055086278377908448629835725494446120321127439128457528226343437756700104314071134681132998715244536197895871151561796976194034407625531628471759222407652828790474803913785291722484050604183120981044851139541748654946208098079154927468157874420055242646441678656803663767543403881222382526792892109919437088740844799698092408568954499703171235096989536903461550790927652126784643804630912059698667602629970453200350568078073800742557231436297543700529821803809446725460006214794369190225502125694642278469800552433798426457415345246670041287419673536401152493735233592391922708188220684826767772632587223113398520640227657444253829176820676650874799542975812077342139875209157822855685052830856621663206465354986697933510072753167674027137833104539146436782780231360826221089726265094228891610919190084452649240971090698352666272392558736973854780142075483503777538814249114483711952600058483180111776842917289168201716704324908298815908683172783048782284747618937047243429094103318130753480683337882332370706516349200341936218949965439330054213081246746581136993901506759253316107459015727883131076792484934745187155239471445270349121942158168021308841901767955932902263022748592685090425329158793290603150430297658261786974682163202716427748123990914532436568571103543923046814184363217022254907708893771617418978546746096452487668792253311454121511120126392786777035946277381501411185212544175317043981784371905078610699153171304671638554355215546482598294649104168872035003804713869692352635452275534987071252038446121532270627102884330879612598439541120667097118260053332152484953995371464142090490659497646900485252163508614617386307305061713634581820316429658084556206957012821085136919072235831412854431318512540709790929090077843139885887840703587400993879522309852839491270149217693029589744568470437001931577161364257523772230623192656258616688199718503443136493576767471418075110956667243378014839524068253378882213278336119356686248431534000662542799234941423929360791043325013186220995556176854441082529703720413581104419466302970802765735632421531237032725143030617176853198773081025346836013919824623106171260764309238103797240922531108781423975181854706646092567505010148656088330585496950293186493824567535930271531261265814815672340434817276502981659241883796945709103031086201531199858705976222387142368050014268183944140958385623860545926046503376494048799883347017885026587822068989984768)
          else
            if y<34 then
              if y<31 then
                if y<30 then
                  (5224106695457013379954541597757182608633209728207889129125901842808684787622796985342816245108224693600522948154750888235282866987068842900456693340658336859323489979920296896166061063449354092449613231438560104979301597685197370905655719946547214867257207695439985892256026886754493487949657533315825991737233591762485493114930025083564736152699644125557066822850641920, 10099947745586543031594246950273941519143613731945041102787043545003492242063037560301959135184908189004459840405306447177539861762748120525769253295373719662112261994757479069462400225436275293430702493558473327096395217098662689867565237467917981806359876307343034384923772992011210844410144449861803910204546808304242860040376365292752630620059563805257192841910207405036854949869540862041944498530638950296790185578948564923500439269987759136667054840836265370780068550341882411721828608013832283543669537014703109936069270750104983213416128426318316956533774273192976106798413591144942162371359363383639912735211300866522542877116972119898215628300526796046514077383459261665345257654983811069361686062756826627355972619445376704331066398649603691251154738809099072419209950988799326231985155385165392435980667510416849251453119204113502234981483299285541758820136758851483976427207803316435336072009285006193445871668808253848865798344076955996184881079914222681043878135293093689477610949459006901033236083684295312827272617629918619521319128950519130458721511891091920566849259114916915162253477699580244279468758653241838848669811787721515249380014669997315397776014029635359676759008888475106818123690471429251044924035437995905836070818706972974618518530074394451173010906287136659578108585416302754431039599246738020563877938204621193814865908453125871671470097228375854555111280836019631562748471285345499722333730039790931666170327133730189305200433618690857222733800263602840401513262658170710489738616655660895078736605142292699610310032968862447169642017132929818900201476060717420730272190704426474501787594416964310974476882587787058173208246458199928916154807459956371094587911055083003911852461185058155953191654591065336243725243859260270981876204042667829141296852871981188119352772677727980212002273900963551875640893306743451917111694432048104193451344227376504022824206532264494026225060203808863144750279085742441866552531378495890948357968647763245122405788731038559625711201017207830665904881715424201857511733107973143423576534527636786342316259743576509802079626385248026089454922796558660768989341978303925959585464630912681110271409791833417139450519348888834640174362462259084400620733726234574885330153037052788074075134669336488934290468372812591358477258036448655077611902676292376571946793198066616418124494409529341660107644137342341900868120516262896501694160556262368193341516024842296326588826193383438960600624553394708462918499974528802945487305034046567133685860354421099876027128225304829417551655055173782827542523954974329968999388544268099369558256202770463038837667821598979780725746572274049622138918766897878986072542229902094501310062153319617461672249302797305495383095242497347755488317410587281559780744607242538326443948473694882159321619447968865686393459131103915078842303742315344502337440805549170626583655063959104902954086827240650796042778480589960149899684300094006730567860627509496040151755720716736191181909922036635163749735405020693434514596289999936412310825817303389225675523309260488106140084490620106694528675134697828502993082159490216938651433928163869098386730774353497239203568191636562742728991693119427753659251725526299452137512842237568760871691472790785883690999314309008444629882487561104110241973146064332617103799623476901291585302058578329214340771266601643165358083916507695135912718052430737529337478758411319345557733148720997009177045695210905849426732379423208976602607257087349401144644339168088530776475395213518916846093719672344219422893861584228105209181014102759438599455143975511991398941793852257208759850751167691542680675135473950053271098835619983039111831083555290402486039444002704826918413172747251292506932637333139882356874240676256941551782262559640599381631081761926338215886742702499131716592933768285623830392030251709784886184663709832286480420546924426393008068513850183929378543060767898121321901208838651106249097815033341938010797385686152985030124708061735192371591048237896335135235116526540308199312354616539691779224966826032690621508479893147531022724075236367188176261052626261897276395327499526177617151004201345482677751199257555787317863172603527092282659798879742340747564596845603383415962847715033574453408787984772743031916667781517576008875609851134852961035161161365047627193504470955179098266787905453546364096408136861504834874909080345239237219529051379854373868482622583689610383185170613667454663981334447816489417984458480753756587496606182612004498305108081635823045081281656317289062054198053074170978843391214176240706851295130622539868278797496438147042105068281613291300591655591354552590423780014117856310890060931849875093095535126504815071376455904549584901600233550976862417512963909971731719296622944434270147053359891074215935269892722467890617415229799714389987077897738515845038753898760068974789765413500335385065495953605058332365897207220250841614057411299737875180831826497687402510182982886392911727514858801374506718058010037450662518404469814557830891822260789339182695711965298148766750464744954035021386066008049666284827624784396870585571372120025961897625218176837609926852335349225514350942917085463110360174362607244350403322772236835044966894293409394656246766150164473787869895282232456512115129262578087402268644195166055402573395320551800103752643303986046397066900295348637629668791289101830631269426004453444109403170534108230871597032674787386762258413600637572699004914128758371672590689357635589481665988322644078020054340050810394699935184595969283022039703022937329486649699278322582810505381264191728514304995465510152306802127414512805154724514709741632663107327656399042452147971162916873156546629107373102140213667918122816163463581533923060249561672030316472320629884470658586992868886082566072809183115736503116591347607090793210080167706527615935854804251817538438253354321429011218486878119662399419245437966660877964935910935434983711753931838516876815969078889127743912482569861557982233178118843839839082751944577947399648371215578365917823938157613276528377655591079484643209557049171207770315468549767997650768155891564895552643910711691990366547144845937704347572423642071079838758015664895192844803875151792209812026658514175543610507682319338289016873810611123638002328989703184389240519256992267388984573672511310508015770340441167890625064184217615804619064545662543352199315428575117789744949154430183007508830683718849314933827083964419809183284320167353797975366100153964647040066876541488027902134519993910891542291667250823131258132273753064557534024318874601767072627272509035081330408689264136159666035486129128829505017298641502872634521510036014114782884896422290157274760017786248688010638834499083992288369312211782689782478547175675711902839214011003935211606914662459391545823018653805475519387399342936715093422891530289689090324151882107501102413597953777692910124716200274887354086771623427502367476426148797995033726066926230348884861966415049443224732909555890837217824850928014874296124522735773585616496446322415385653464184800205688832)
                else
                  (10227358347206851200876966461907550902425239712267390660957507476478844358306808635574637785866505477235945823756272408942952783219560957330092107580710089498352133841387200214353478249948600565488217492509171986574925837041233696699932202784083709725536314039068174812822270109957324868449424523918808229418640015484541320801275124017467407308636345753316362436660365225194198073344, 24356566595356083952020107817961319456321889968667768384455898700149609520004827503405906211933931854433308252663853600196012889564744724901447842648604211704449544839339065510177811465465387536327611961468464221252976114634127678841456231704850941109599359305224616487421983287800423366559547858427121907230317180512117109849770428130018499404569773879360223335654458181708042411353161730749114809704690998648403891760524399701096095615937237458136068904876077362510541626029941553137395151036130838587027835014639164202173602789043189578216273254290253750454430080224720204181832456330676124617373031287451473782679131104188823668917172691210786315296821586197978492213114726719200277487116666703194570047672393929566465311239980047158618680461942345843355569935929015020944294479024545327412810580649967014097003366866984984758964870444122815892529080156611728491352189933663109451640863651393419780586666173762238041695194397309836136380182969992016437354628383289958145499914259083547523559642923103946742091993213956491839341361332610300295848738400870661057672635462772311341928610469286010996966762125529900750306373033953170787381591339716310970833982119241999758957808169250615735450093546609257164093762116983247957606803880856614531996991589126553184320000741672977428888453419084568916973971626430816287876434873980742818535116671995783585192661846149338788957890752765127688876638365417688373199106682740426792981476491392282921734364940170923355941371082571009579890896902556659687666286301853596047014303326142710237631629663110629801783514619383969536422241820589127204476388073537750412110509759012594714515175768880915823188719850730062780314590476722352453025634726392805504374919322955055821635362106623074938279993745293112347523952611012633125231936542069871599561058731740043884873626020224268199992682886841630629819130532888470811991278695706390679622273196993882129412503871230077823237418382914667332650926948695461193826068034188665881256981801630970441883114014694711806081772006131467732348505155197691968392014612489888963815740731923736650183202381439037862467313974519892630891441388349461578931100908646552930078369109674145571723840809374553305291595539839994056499385114537500694222967489184270058700552517456599356438219195553244963157066654314590468884925136384471802181029333439429351721437344529797239707098657217401203513292555494474425098909995220615316133904602682811348646776276218865606568549512939680529529140169329695455986154468522906218243575502802647779520973620240390307033478227900469123952955020963083038726902167345586795823353115997121861780805005724714087742206491679580396611912630830150251300913827773947489715720460189240157844324329647933727312258225983415055021400836590026869088667996007826848269988545606716631764204404095148960052933338504720789000177937772052020479932765722942875078538963595072885136355303342635990440081732174307538010635843893732056357735168997982943888056839370119401482210804663383774929733446551362963814015758935439354588430614834552532661750465135554454827691765572331806731403451622871261790168451069059695526414288044559182189869798410692794847574309982331787812343344253817096453060981157469554683978207838841719200131549465795330705226392992155283033482912225012757959422936946563743493431441853960488140551998638097235436713829402920366615098473648340900246276216355308460133374111817100029159940234120515706023955910536288905446767805565542941784265571607098456276474010895323166782147435536054858306426327240114881829037342769855310085042634673242489630555897301231177018562014905694071646634902835832870487694258094550791801875905840116451040642652022796247724072969754628311689599028989248056562836184679385209741242116404697244377172838088958809600186009566538795493975975684064309831702065819936127780071257787408325887778752311598796340217656736186991696615968142545384439572260716923032170611569616082158865723314164570863132282949334825262205626703871608979911568985356431462909143218970959268770717197508068699557596748618569743930099351334858314403455670974407126907570111420119789310854121790546141319035430219213928177711627455771155546023195660784766064175206677517478138480963419741552764457008105120232779779780488638746954322684935040142587107766722264268624564380347126236301930981518936236199035217756359053816628081592473437138211752136188920274514942871232326659207403981570548805872451905765613967600167513464620381719165650148409744706702553604634084604528886487003975457100119605416032367442690202860096647794520076806660016287576892338703956497592321430116498468736484408247273164942456922398383527128706036596399436569309260522892323097480275606104209213440419989821349250081758325247585016974494267037175801277968399436647619323725711792918860405620165649881447800634795344542359999070957441096990312127569967829218356118887823234252371737958249696852557711679363482138343805958031325182390286850006050767646478594761430144067604979200301068945203533885298451573662541784878767963907632446064136610684886535263538200672750577370237285080121370606655278334039722364556219689786966276990161299068990010129302415342613186976393468536922450924822372120871087000259999241775825112139167981572148541309401937533095628760390335213578036412030023223288651806647986088411436486423883995615376524936073486816044582606846880000163367429839683473442651180360864193466517615534320255483575639689253821237496003588005034167308182988330583114573476780813530726492594161611701247575115376765560917294603777981943612276048542354974162508478603387754689777805187811713789523236351082460777396454390248429668031736468390930758355852591063843033690314688881470233978211380363613749470668693087632501050697634194023586063876855865630786586758714084402123783825378349562643658718130020013273425156314119950384607568940415828210222870706476972377433840405157318532803507173936467527815115753704066437814076634897798251245085726744401987395627916517238204349482238251222445183249555241488160902122304363404467498119073188826632531695805704789953594390414710243794327186143017428083881508300792415129990163209054184689852967382779335170185290681599833967038086178499481354357383691249175153519491314157855607394533700176106712618100352067764814275328677101447571315139402876169290573451544634604995656980557551474978849020052244304324471469115164509215817239828059836532143236548526125493620743701176155495597372800371681578022681356605072952766828276148233764931759448113839294990619063694630830211262971859971495185895008498247294505238284513708943433247318092060986712077482681220739168084883392709124999516087599041490188654472707007114291340504121701969524816275778480891768267485874694417983432310443503202716812192090009386330392467628379825456741111600347947335177861782610821493194906785308738356006126721007625189352442552683076803065903950709626508427987109906786041535473891212671652377346455250296832)
              else
                if y<32 then
                  (29496670918641762224640619251329038032167436404948013893797455029249919428419795715638176471975798247286576746241618904266270719474858583713758569260770103580745853413696217590195325931130767461649805323633536542765544389450161840464475917163322069306554249655045819818339533945188697097378425664956408396838256800786771853724796485665375643565104702796596381294303509020890141419027099436449792, 3154663579728631363976552744995794703599942204426728659703969373370498119132654098917159632588958033865569875354468993567617381123020803834763642703893095464518385292649015300673035204820432887290716519857146709454941527537182482217076061020009937924539650280941328092542690607862968786845772542121384121788813372945585291401130273059379449280479300055969744964238670568539587885748788516401552862534302445665424251068134567952170481524874483795520719078539897888030629024290845939750663148392509345070841346402491714189749529401337770995498500599031701629665097507338672084449393046672117768694640487413513248877719218248486050517076787174129135189540981639475526056011378131267859472462228266449465325201476335749670961870086455392068170232557881170244840927394286959332796330446006135263520243025960294683252151664454020105739618148532263726965093727084119586979688560355840888113219164829752803304407312893497519810042106136223497184111179293088580642642128556511549016966650241475260166039505546170847226691078926755942128280784556077721909455688687183431972017388484679135421911548248896328298198915237983903336927148261314333410879929415711984543715123111002729916699233311559263248551041186128074433154531114022671708177705330162787154478016978234187425442357184229817129093235001503795990050260139404098642046312281459671856094316299338296517757512726483783028834619393556015668593293396704798532466437307119881485312778329908182497001565638822200645044380562149317554612683370017441986613234851733949438313982239970975506274262200442288715920493876996682343909289329645162993180983475382344768015875264970320662727166549974288276656144464431349256663639400480365255673335052658845003771923285553532047633114940528523877545969323884114064966026859514508382860951356860108611064133048673444080757179210670891299588418943635535606931406056797741118396532025197665104820833072441084854806513657487671101212060662223389393234459278104920283762952818240884991294593826155581332676703726946732480671312425705626595381144839589737368172723481795300472492342310489358557869504654328024663470839288203229346381850418790688850053796790036679155843682275166413122254923627701737712367866334403198155394351417019268572254956827073260897201063527065844735530076219264415932874039593777891015089620692466086271895045224130120635235754198826234518991712783470014351857621770867518507778674390316783592286426952721218839283640984112189435972396142424692474710110650405458366611379026800995656116624262441810486971421471806777800736151743259829420702329492608183516347491754847690647349799915625264214549634029180951319861073180312321759599946658451638711567352398692212253334627385454104517176970972171725939488769471352009868920767499251534276172240810988257226593882140635807278069908077686972275292522969448734226479907277208825408900106010101575797452750473582148425547508456393158151956626822150450564623071904046763200233270586587143543035828298617632127400073040871581324502036868471070528055924170312797182652338959040603865686027533715025986657674567659049804499980776258173476977181542034071853492952834653916417917345876566655199258047577262871050254136186518271892757968507861004256983881017899364654445077180941909957440798210627660611949517717511404546084305820635493083312947343152434029071551076636806879101825332091321596563339213095944122474122528365992579323383639071436080891157645182669794178040426759749915422934333754652783023869741607263628735736969955954886993600222603498964969060506363607725440388466980928244000474423148645018079699046106782574168985823190532048799330819554162286935730616716268414968725937595607821543359552784754612032069840393390440149166229830960017204521747602314365300438921411815597319166467876815033824263525176278036795542777766924231111262727806736078049674015714130910183151590746073811634281348329642431161522481438451875139749232142806096294339243823009799876298618743121284018820111609108653113422253505743052913514777172251061787708176449090813238143822235835631718410775349121392102892720074590275981510665658615814819826324012488216660421788958956464845047486013643245774685224961730428506316739040625894470094997523335205729543314188570232516510355034624009244592512371013723407656321104093240868451087067926217765642577935810059548225042200907274480203562424588906371167358999643519456733316664261770833418225379838941524828729792559251512317421900068657006298087178550054227803875332027699115417949117028316899552975706933688376041568919324971848224531906394463368455456820054733388344131513149640074487153921144050188717921910253456235790345849853629812286368492766513508653127069095825116966647102082282346428396787607778387957195663754591470756960839658211493911601883102143501428320862613366399787323034720310802170192112058183816319147554634155814568598290706877833861694974890207871396956874085074458231947482607748692445278343026345234293981247378610836136852847681467382000013100212869063952087664031369803392710843776405642694757179611795730502103516798404792812860658312978167279713350974175956843636074766115951153889595404443071017890726653980350528818156695087005075714693755100121619633446288994813121983596323996635844219715782261555322491375765601358386328182811916435686829136272532068104940584239171918264001875936991057391813002471140488610201864983695588842935084504045985845973136029582947520515753180870703060431749310106856165069446298709384316993831697064714152945550289101103318236552484566954734252381499008718363357940169670419076597862847015864899617895649618871078572197199348552707993972635775870368688675228247610598242337279493490541167351696819240881324764806351471625264110773671865752833038767263646039017652006572638448833846552613139116517773601402188281901953469766242520805299518703845314404784256622877324211602076425751561839289527586512336078558761191461663066988970167053156360489068169296608243903107682996505180127878252371606973902816018717314501136030883872806855452323469425498492350943450646865854304182195322596368939224257633557949092479370520709014094919638324080457511249255086216779527991321922182736704392237592459140419068291595977796138507766971151179260888162289107947873247046458723387061131171894824936737571045995384614448320750420485058392586490708965547810524590463930014404762000141903077274008470315197491900777517977191614316188302712346161211844824099396234580561985670861100100361934814214788651932124962731222443247717802433107836187359740477679945600963416575539765503833136792157734316066109205247695520793153000659068347800574677333503017435720522582500782624282717853016114760410368949390828330812922693490174073164446459311212317371334239076153525777136909838195207799070218252521628835552383994113087782912116061683226275667091890777394727018239498598650193199608299678840991863006821214545000435825612299356160)
                else
                  if y<33 then
                    (61791985953600111613238229397948041700103844612749867838761251559117089583214091186089778735435105787582259902207579200118251197443254426731544507859221975565305460433392229520318650572242118176353370646183858875922749983071554349290943372236788776162668295817882606139157829975244120894406099732993635470108840165813182619573836805339128354053572802097055925418508509212606758758459455937793799384333418496, 209818894450376604338603606811782148997280811927264224641498646701253277091068024457055548893349343824412015452351520473070331966028890165618839573438426625882967180224175403035893244265113671206550642055691299991599320886011803126612045009923844484427420536128607606598833450377504620622300310303275910596006493855751435110270059200448858721152172300522551003335645814660063003746586383224172427008042541930203478487333197208534060953099101423848070987429620486902793289232255124834964369235712362203232547690461003262985856103324262551102120213067767269067231819526946401183913948426393535198889350729564891091056833560857114986759414829299207038207020282747195909522464199506948899348340839524963126201747803221955554432745300914657256867594938901599574038103775653863412631364559891197348158948731419130438749606897400907230960835848614514962165378987840259447362530286194614224998870810115816493748384818741263670171868205020969210829577720365982306434294263201095851577084134375051164413903345285708454968715265573984229985463645998952237741836526197542487760621213045255874795463492679167164371624777256598376660730958184020652897656328465043487434618182030011879799269865276038775854103015175708363507492414634278544711058808083854742752571206217612551949621327022788013480372066338350487204525311415083651683076897907091708978373668597507500814549724082837694113709146011910610065760999783931097425446395172470675499745784339350429495297501644458586614364520339443544455501017047751157963904184846603390894822793166635218507187931280330583936983912964210496233556910578873035125165303026606392438112154494405009818105987325618838789323113716756901249680124995983405127944888167460495556824134671539381007191410620087213555142730070113013673428955862743119341272178056411584446080775125304759802444399488867634036874925274073010233127180609018062398950920432345877816493542820071833867463107592873810874402151511104588692267624001201959873897818729422908317058287914264764552816008128210767318296470450910681778817568957278024274689118864267869054689324873198208807581105696191253778660189907077632435883781681406972945456220245173780060646537940642645835312626610636659509027215549456397879682269559190895981172979268424509111014119234036479704767048443066672581475743284068566264484187452501036518683043173102653828121735182354375147101787279030211647973141380434665791861778807961452102465468732882662761036581103144420847692156841838193513549281798550829398134081725580335575968522700013653533227191628748774760320992418872172113436305247808476958161270794499803873548563433163462180866213668025241178976928049895127181474681239382207861630520018467978580880552798168339406120728710022669349458870681741773982167941246074706805049933474282549018342460452906205545323401183285356942667816104087088889292216601704727822645005243383065060998138571527985627825150788308748890519357772813544462307999174320658468493571689181734788433262363457260660386688877159877911736131929760763945000337779934966357506580698184999250160878399656652892145038334229309704724031404311440407459501034568849372547696112228481514563597807680018600214826502318082153856440365384725004957477574288726385881934672894204454262288036454725664448064964708856636684921048228359767839299068247654952223049020501361547786568429793000793253060609551983221367184648695642560440776639377178506529106806445109058933684183328115784735178026244920732796474939121286191447751081648728839223127084799110912156015585540782640475703390699023797277043421210488886882307407564731609774283998671152675871304036429641811621522457965272217292911349536040913679293820006876905390622734515853439035518363530266248157665793169375254859092917354531188984985804437403917476512376470742031170317586107660639550221470344640244004850171401591924018275793450068746391869106210552228067774494572500846035880881266096305818874575924031233061503255046273689402749675108811994217713766143743353984002774244496990644867467464526155617446049181008968425412661168185711039785910185280789350331307149122612709834868188500608656140677754956183196785674640578893100263349328524959267419434715784649112721903440594539819104352871768944384490525765169077259634324600282603417526696784202794886792128871067908869308904626069183137871713650071088077945296545104849939568091898185965557056821379660787147638898877443209998864675622187366333849498296752543043528271101837277279994892446859730828092992236554430525413272238861778363754097418290346479075049417863313476651292818422869689528081916221275930844956612892062707195437012346224542554471404240734595725765114804235583433887446249516266665488806893173633390219883464743961784138300400105863505311379815518769410387699929996949342409206965434792425245313739377206102924037991535294066022498350253350718100959995088975164257609656555232797661760848293704836144829988843651525915719866547679289558530814844606990986735313845870204123757231192409009819048144594046722482732789143270727896651118594354556790985163614314534798243330597725977499703173471864133208475632897864862982235919576517835506527025726169454848430951444290934513239899562916046089382223060257247768958904310337006784988156407972185702363564650079567008454902028570783639793310470210898772568621196445091700372330019525494486837023362756880897169620386762415626526963162161928837067332177727151055341057531385495928075328060208971002311972822896732769725312809037145180840584710201301087811745352052698386079621197105344547249413855252519844213340842792394325056184580142389846827395080760223808548906136246958650903946628879723950610430353907877282591362421205151714517183378156829948068325813668045095034597221224151730336917127618633082691629809400288286890932648134637653820282322526993237738651924028345447642034389711951280912168029884322425248269015090463836569024529722093150722988181595097325314747914711654970641806125875049920281041708856027066940947938936839352625251657508276237867195224649513640280479431551320643684443976900124945652511154043570485194330582620433515383394511948570860184540775301159770159766201467745343932148343262503415134063271970859746269758896529621890490875502172365703658900239470995242958378955512042082044761234212441859716455139657037668514840689577401505959179280358121012267619022390732872034715048870326959063784464457422779785623131751705497194959832184073448610995959233343374958804226872155961231043097318776477737422738182591855088898718562648259455902465988418690717764411862653757049706719830732535698921553570966922566383319097550977316635515453573814284878734705450472292321136492280127358516503722998577407047760553571864011337963547823618087414568331453486697435893345194097455692670622452338176263765058814329830213263753405993948989984887791102689068389357365675302168834303402243501886013019948912588964794901281476090915650680527331891886341196541719891132299115620512435703269190467454599808404473647104)
                  else
                    (163008112752668813014491437795543536861405447244969330431929563761828103738192071481046479448221399665063789145604843352579494123051401186381679126491179746896602976742101237038755596129231711872941414828525841548706751363575304154639357877436986027372754515719161658977915089982223065015188662657485668110823757148640801156774524340348061092199096735359775334545364642751551260581882454707329330987117687034379472207872, 179845970337160798141712510182816077808679333443632251863485941840263813003251200889843774256608647325712993547716636001761721945155498343653586364095771286120891816438056026829155571094721917346821507629862481398451270406988532658764456345314892576846851597433445342012438263357034816175577576346194457841460233252695617122899769544712332908183299764799239272760122212866088444551551326732047093733437530557210691612509686944475337686268335062952793116261227632095117948695936351895178708107838796075188018162755713905551318900356075739118882230749808220740256700828892831678677856039837928706481067288002147501696858529285822410782037182596562820010115904131837203003844531547027035536594168737289880012144032030925174029463991703227614844498851140228616788924404174007095832727112840569017701728966565696513366922493899823317067579658148191506515406450209615334246486346037453735548296824962165330184704927868667662585080351407617509600141634212797615510323564208839783543466694041314228672020177556790619636705901556744888331174121204759032134995730215900907106779601847985587864350925938235092873048368498122167515297803015870183833223088455496302635932253339349679207650737201433372579012260805802221302602232559311661687370569689460353553983249266188647046446054534363006059528945140930696083935275464973839128764692566522181540359852193086733580539087354433709946603691393211690048020078867528390893051948603607071189093115497533034247495837721187003173595788499841929644494941918753507772652187128148404406015383865413573182248530601795223076879725378138633936859805296179240534736997134103714309775821763652318940304647909647263467245998194713752481959887430398058631802390155999585901194340935830024518983472765875870227754430516892895549876115179437814547616397193700231889859271377216106818861553630716163285960786396664055220592168512426798736128970562571367256709526061576794549923741434932810088499878875139249488767254934190568318299799346242603874413141067857337589447166526059375074452038718447295529889480025754515461277498915381451493174179779944534790860836260058442781267052677533782888421630235932900447304944204770498476319513238805172483147871365649573667082519869273485022881412086558471564330587498466709824968261034829630175501597219302151470545740647521501619956827592083335433475979177306783371196114489649409853274692771725540082817130684317180447226831542724767945968099851169760102192819599104641754152519734120886483481207847754157179333624506465144768787888763950560754345790444028704137504436510279553786993475430655205151710459479059738154976654421962610907402135890540100419167549872650165169090995592331029090611922671321064451887394445522885636404756872171399649457568745456412136133608961975487013049249975378487687073502730090701636806507600328798084341987255737234186667989804241289329876355975479338696281182421357294634691928713842221237438571141605365023765857875925614566991889488879161175766146527871871388849139025659871512257190639613763642885140259835545510387680059118371688963414465517170982432287772537718772492005059451838600307868107252399023576924249287309127819580123939120682561612476983164782632943176163862201745944670803056258284582020574816370118294972484007845825856335559029081411945726811976653152484943536256761867985882576782705264799463904641989905338403535501052373774715223620418389601789910677923232678633652143062486893239956662099503489081545674532384919708819631248502703369864069844356269901503451837590500949035817049838385626281635618133821930894394782238384287870418673866773836909451542885420604232235390184070793358978034095488919769230854812083606537691628438328388375358467360292367704819282345015495737156144471112168976166953022991549803465674836443000839304885917962918726939704759373650922775598525889894832119026163824837391025835901130703814944397165432143910124962054444504868767563041440318512640496298102999194250882538819914927156159169191512859554744152341914469022053819157941954118456215706033067186804649064644796489270186816587141347132599204348358284417112145808398090827830296147378583275660542017674088702826166381072428275236791314731349645058605400125742512994111902040724921533522703519424678609606982795401600094662447295038275215078112370116235064306967033133839486314435838676237209934553538109030100596392431049943273877783678119783158774010810762532602287982372648491361258248334762033450804953799256964784992585079452490480687654492592272899005843689689519920560351824799132178984973154179773590946097860838896782881726223722558403581275717914425355600849712481958741492373953153205136765601796747154860739614746552081930592370480402944346190601618658097998314443548843125840311914819941442241777439687060517405551666150418076695529686273194787334821474448996248614540281537629889337682971342956562796927037923392390964803596748103136518272567750832963390516073075134581111980078646054761287716889776399678844141702805906522587458399539048906976496587500875506661050158990655998666664493463462416288542797668724583463982577922018870624783320456685156475082979471609079328668651455173593758202611878361430398409420438012921843255684891551635094245611374106817899372095192193750014394429849525373638256049394710487555119007253573309506004344103178431515748846367425351961608060961718867097576780728803929649400958968856757243060267995005603304446585981876644532120764027924005722234464401061340949321419042630276479284012112445587804823583566696455644822361783499753773925892744347291221968073632728088997112011280740464523692386231799202135755886683769084854122542436145477821157325333104401567159199040961531867377788204214901708794546374576492897196246281502686701069502295001730160760358326683259467859493905627888035529983278153034914878177697532722591871711664332915488767018481753861759876485172511251790486473108787549150910021036081124185103688667188081084152972910150532549692810968992242455835747413977341379045077306796603474148781626484831504239013712140085935522345695520601525900533131986628904606453973011278972784956000180758705945796740355804012801405303805875019060692461267259668474941728201385488335738253542627396503306786452652440269790132717834562744457532212130913962126787545863200149910398478293860284677802927516422979791379140297188728474661593235920500364714890516516203739770193939181544728857266977155448019072907769877283340368307982910517477215272146397307377562725342285322673156192028070770806960665927989319328648388922761574427910595833242590349473136430673430397716158389504389952551487884033416196469621120119431758188254382245026201279350352136768381348961129880731510115933610435076672512110707079681261392949136225681763698853311599595291624007334507553248005372213910306934039257530180168968600822879416817407681482855480420169292315319604035976420397848727634045851731891281795920438756287784960)
            else
              if y<36 then
                if y<35 then
                  (314126728667788738697295274421427218573354433056025649746231792609543334183957772299701806535216586725177172789388143381019120356055853039872707225824341442915561143633918945796703300743931300158748899204378860697753830340402435360929392539577415528102310863395471358361244529493477086609940744323082120344621613049705425123695564664141874616103433461263928428604827453147661033157891784693681074620113600989110499703612976150937600, 468509747094341364744726099005572704590919948874247760507048775556111147244792392699849657828345218798510352962151126036143092907003338093251406219387311112970044385892067998709124977172591385683510855163954988993904429886972044682219994486751732707967910684471190633217200062408464472054868481812804511703604171288632195730989499743526122941070803602022862825280016773807657118849988978982103081583025820282421132637980409040537923171390898288173574347596416305679953598775023549453949321550244528471668432198937127781629828174770465495707280385610061151620716284254363293837020744991726523262102148349024892265686289548460416912191450603127746807823784154987748829726861265032407384927683805020578589407813073781391600901024950092379845666073139758564930650483904041058251468755766600561046305305193508414323156277322200751669252433287102054493027921159101084997747441110694918909857193882121434432850647016337343171530678014124748275674192864420704728720417951825391665301081193587128489280656734841871727203566483050864571092780550473241034880172049692131831700800241984557243477960305649550511942263951943388014400531181694641407866736533005143928748372636279276133363388905060240465299360577158678802604504042758091249052712393352512003797841562146398753082019797496486076307648264846325745098619482666639108250352693375575984124588414565699964177306770045124827217119260878899488695280350972420592974971079438824874080008904354375259692259949257974750600230153022847492136881186226596997206254996635106060618792885123338814722700642409247716690974365721906159371217598663761519847021359278153167827978468102452537689903419846309039901826026748801641811021168807045617808476925901332102116091139357465193494923360808256283864412739845487365178323340708925795204823291387996098555335559566416825395028008242508743901709355841656826960920958738905439628420726283037012249910719892365339450656407700010541547413087275948732650753631868592858410843433900901925147013818999720075775412842020527555684826535338087037061663301930283852718615861852798791890561911509672860227903098480800138731814849484876978236661120132148309507084983175169793468613288661167981288898008399378860287469013766848866603556048612818561344627882724864048551110249771759634861065047384265804242034809195315798751106023814524714238776577303663308779677183162791544532952970249624175459030185230119755402825997270723970294055062895468296178574979340761346461709609998201129228194485168000236522592106272543685559399202618157262218199112459531161537417697571473198840319203309590425307420445856036893593062262010884883520812823241875270656451247464129290636852811359838294463445763025436771886930718463954615095216509332059937971563687318196868872533179266149845469326798666876024764251525520989187848872008163384203216256207579521506959188747863156647913054043475094104162826170938288917515792097551932547367093566299030936407953191926224336315233600549862609384262695511864322937646495459326691833161994427194871271443457221742941590595231640865935121745440744404424654117320757527091483472653571272875836820204257692553118734388938597403697768994957967499822387116556755341715611601514256968107800500649634315486513034958100725902471133842715605361904960252797464947183987922059583866450461855946446468014551579962175025172179488651242569158758973244524724699752802801564944331611729357191755078662239684824261940211141991710458793452464971006439840054553646515529266712358892316101521570943775619789941331054365450049393482716106429611081599431404204497532357714531321273395229444890333374172762800925467611891732623895190944165249414663184310329249070011405672090864730554351761359700121395734979886374887007796960055181964793548757737472908203908158854587986900634530191989784847346146541660606512069924545843940311552719823629318398356350914591481840567869336894394321547385608302976822033946864677755366966525060820919684764656306460258139619243515413297699799939598097170643065088228003332943451021052900425394969589547878374999687962371936353047897199837766448367378141070787378394938068349629684405731511349495173070740250578541020643588736773754464525915309431796886569058707201289184413449634274438471229424960316854971482950986278431920475021472883934961537582118194661913444637246008727352957964043837055088260567344119929275462521240519351699131545450789724350173555672518038304072366634281886985196890306487498019675888947232541396084607552369681246458075203354482302840357623494705541421714514806148356009708848085976005809848960016674343124423706131408095803052170113401059873996061095414440923566582757260382218758860845699849113346793006541808580541513290651667410416926442652241467122470243432734941376692049838796339169616581822720743529700873715431456775430555690955801710544487365444603500055671569105296551840753163732057086064093224335353571075729634849043345879991947600439471015374044834942492909183052246447079515414435748830903734894892700656023486567706369386524676446720992019835124060151593776984648902714143500662451321149300889309014080603807150784568547498779871048262582893882179985066905730408232591597219016373703536188495883175057408612623076110129956259725164380419792233762417435492823167584032037355222012136915905029184398360277319305569484412119016313579537308072734519208753109840303189802136586275039009548201559697479851663537506278465004106381362274241894383108718392502000830518393726715649714523178304454607321502330217971401198901241889200365450272227748370434966376392907789308551281874578171276896220793107272257429230087135056102971497477170647303807229272496604612975887327027328269344233258122243848308054420836968267740237466601681155017314192328182033647675164982720952808697548255556542692765451903754099052435065962311470969623871189207401289550268828695530111697381342067596634918926815136542692281602257854900648099859246530398438485600650167180482017236764371922082994321053160889957495444689468559076005084097771433226382068044359163458610524393472953158460881784482586045136713321973691531484337497849797156521252210444495570159768366124691556712706494850822768842499744859392323601823570135426672564818231978228604494533101969345349906478457010178072314650054767230915481242550054371976824828937945823804066878996263388809116251979970133393623679131953283984534514843805239083350933649611347928969133160120726790551943745837608657816278249568019644379222811949402815208118877205774919974190345331833749850738279266528917436067231107233400300055748056458531057852947853123778557518837944116315321531626010986975500736894341737730928406263929443228386307172594400580348376291684058725923615439608112224851054328284658476837487053192857372554687945336544318357460869580249026512659634215010203510846417928192)
                else
                  (919943218833366963884750133414245859881852232210273860135779148650356515640432197948486938698488117111224652761243481540837602114300808649087206369975009153191762256471134496453010403386396148728932767828974325874910820177466165075151601897933643949709699321069679805465732533581708897837914739175651259268646531358713348503642606108207006346296461410225013418930709140912986547420428489572535904176395566552827141747645434187864290968486281216, 2721458759793493626145162644367456452772951016333012011704734072081282979683802466403108468802262452489442611010012515664642355026953487640154069604806777002047468423373569686243568813705900496272376072437452554009157028192722141347370007794619009651647339932881855010943715249894972899745928169375599944139406825237689791669955776583568118662274531932015079144666663939631639590014954499947137282556565931988654073230059174547722858246341518446139679942444462641510155930872394646457426976638160932818383915167839494301059857675451258683843161931522791310433609905249577484382933295796743127315883291756194763867247024087227379098565127954246805236450256659177876140316878825598637410526670109184255232693480234000870474189762164098824919263142409870023328506564852583996845211188268183238786355326935478675289560554639941126268335636266884420582213426236685638465094177508513468944339713151289647324892174168775503906438475498118017391230780563142637527138309309540693189736408395300863172023397780584246526826515969182818706177398253130063772458325390116565163152743969363725804369015447870902383046735741171633109073881403179958428336654565361328322700535057267480616481517119788898363695636959592467784755008114084506969218820338236661782568755479528485804385809834933289132652309160539921303596491102289414923918196262647452098740912455034648225341635204264613812193547936233936386999112834406263673222544634529786518156556894962120547690612512584709499789140407029859030050137453152481612115739674347249943632818436909327770546506087946185085203841080952618147976820068984209061561538462956047245677450105926597030048645145049976893483023882324258469604755225428728481930612926120082515521185999939204091645037017597853777992397342599355851400401259952278298974271459610863584687800531683579646522365867687045800804456857978764067444637827580491899029506256919302409136976883530854582925034388338279493393778018759440683906426666235958355109588666864358006919073501490518362859648176100834085861114324307070724036922840844069618447465765300411160293091481801499184525077247936661348507483943698040372552725911193506929674870093889130847571525856886332479382106354344802013484940362231139462130569303769777018682572546951796387077648248905141356302571262748593630138970064646797112444077797634764639738251385995413121475538073909148311673759083202042484315195877326879278462316640458585540563649757381430370128025098117185851546000817822958495993083612605962966673413631165972289341095566163654492531889787036529418868315740451378400884392774128246465383773781410488952578067340244285786677849774489551307241552825990981889411926979634174113106353536867280927662381704118611435813179235580219173765733390335315276655400863060968645818183575156132381789216459629165439644311923106389434253127760056417907032773281808800490047338250257039832491689108826248545382189945564905060154404201911373425362019917367618163338364418522455123597206713147951412610072727426177074834753384894458954857850696600501203421945904406506019021136044803684443875958127025969648795147229907526675773755132292327560313837250623688508831247708108990538549188211262055359528986092664871560331122778672155748342987888668714833496033286027215129416297977638692879083881203761855550302981990149312709031194055486358870283244489063774200424954691127616132881645275163646663937169124809482644521658933214954509796799728456919638479200342780264118434724809746958947434274133183021575852592480439414574122631665563378169075311342480667304653308483526992105077609126568194298294700197122808528350662135641727824318862959639082383585019843343634684026908099908525618986814144048308405245623145726035029306270629110938300314849410180721878560056842529691696274789024105104073763869928114163521722834615792587999234251542279671364634908284153628359494898989255123451164235144241681740745145402894590179199338918852995664390206068548551987492000834648846290995511683913265027393566974702460713394846088053752439416035963740153254033073663567750846456496863438692106868695882618238484525235555306287657288414721231121638613900820204321576695733938853986565011249829172471342105037981413805985897875467336045479967449012514896878422674466337586685561193414076683364220320449679024852682920375273264400932340789507743846638584690341089023091586807221425314705098007603152975425279697376366273513266910664461345820743816249851492981640372093791603909397900009961312580904523304157569892805139356911582837336217594332123733243994790964216613202302750605834316396041952904062546363563996188003323773247676606129676072079482778940261280635509808637469237446845114133982263975572968478318937819557442308613116207849655112651175384752034769888649905189402702713667170291578608843248607078467117420136631004045185349479700754850863596710717757165021246426016862298413175679354928318065875289516734442771740796751191141231949109183892136304108420008446491364342003270051833337889688165728528323396941475297165984619863746147873374665766872191496743201059455274933177009035754905708461123954340053416126444815072537655653291047502343614425965663297524847556569825726334569192918356424402642364609393051253168415517300595760727456364610638522468209496673491704900712623649792634248846326976261287964529265079970666199135509820534530319993682538981129248405609797656779302777298430866188384853828586964150160675817784676081167850883317999985818536190356756850773438567997216187075248901361430320264147456915434006710251431688631574939651245770212236059421344981420932638257278976548685901320097992775088432222041570013703937693692576281804272775094724268979868371228199094398052380801560792544728973521883319405291717434639865967043666953512959601838318515145458465132519957399391500977500121382723097374385806111699501783890962602140035736614575736932322595224516389828030236958120447782852573705165494917371446888045952986215783466113493325396128498070393811499376110341375121025964729430087238029286579335104404608869875769494655159726685750874543364846659353442628303373418649689738292007341571009531285893771632748093570091264251089349757784995820154763025955167750854253369784019563762151163292264299585789938552679022312495656949131586295111208926429617025322811852162163201625971672268959514183484675080539850036503007087694046399755762120942500135590738412393478066323928023487303074627900421424945330628976214943501837119224565651856327773984062792851724365290199239642987001390900976817335367028473856)
              else
                if y<37 then
                  (2095967314512959718337255197377721201274770321822377785321346611841372037293532686208440499076353652804928289095640363790140937170417419105890802187759990095915364107299114445638396895924660726525483777020971897971236496555682520167271337082689858709791460865154897270587997769204850007121655077216428510227677469268469728368933725612136458274453050539366559187884598032549203868224454490060033408948162888863991845325896813775459872808004123519826259804160, 31472554017756841941381590905099089737722083668665094086047868429941336045883025558514153657732430852843619961028966763769896540118136537343699692043708074472097370215433307655971169805911958971756440537854477195020613129501646707468117621553418605103045934330560924662360151850722095748540406212952049731700937569060878225632414002888048398412215607732206539572253079500136106803566865198306128355557379165617010143744525400303631209103376418427391738515707867607393056225357516725608893504625267829230676745526610485368066399883983744526457471078587019087547782972240951809717655989205281092545108223556321124133052935808390709935791415676890816346665886433792864901870399726335235205285822465319727927257465055411952400985531883419825520799221132578549864695893073174366337872066665229214994511508236090516950506575227975316052486377427682695603228331776577751210937096053806444133035937964472962330754873821627603892409465799333671991105100650851839055930844639774015300812832797015902462985883127177110917270627456743063665646361991648907237304291723686208332830439689699043824306352995206408482340701501070981737061051011837719026954023024527603078454476052403127174623903669256394495243556012517843573710735871465181213980817583544570371254265151751521700146410740963706644026967502471025124445636580569387253349912676338448983875086469912835528789889247720644872384624206276151072875085670614741724900221590005594487033324129637961972717743946151916417695604028660855044212946481042742687505287674730855403696427814757238768226521456284982124467387148856818014877600468084580921757643588393365190702719527444007872144360198519150644464931522933859139187101703010878682694465431564308137570538589716757696403223338257370494168887437724170680756609188663091631628440425085257134135173826893347336741489990788265364053663207457434872648112503450331701033510504445067785892062268115214471201246659015281885048338101587809365346441999214518148139043296919738565616991991724759100620476100945559661680915326878932030515409556938235341221385117340880512409200660432146618066863147007932041668143916724175305534656047773726909068900793040502716997930054419139957463747366745005767120131091278944740676896038755917466483275968533971803081444742146640030334216974236775611189233315788089529148626752146466370370715608323029794292825746475320659373746886698247450591949197566412667903709671359271649925679995790683365101117802221302921640194199461071665624692290658814771066451138452806085285567667916052081324540857629190709498584276733288515525053504165168224288285712054107464436798624778441560419061881061909613761174264585763186002937034316292876337838909321736037240303502779986422877024791700530407501747280087855893922656553701776545100453038731383179997514560690036615149416618775678387228971168435800405913089336979099714374175642772453847201250853279385598486206320608850958696176244715211831292138817773718701404989293388469039826759821014432971638166018418373804174906341479180300520195805002253266622124349508324777239717737185093146030312670777049678873951859630724401562903278966999069048481564457882339203905952479821625910761441394224197055393143048091558682500622774486239406932737573664298807967356683627079560834527637368454828580018187340329406641489957275722719162325182045944194252392318777847715072752513380680546187118438027520832939781124540952883311529889984088770983390230332913042908285028561998329250018537148548760696870731653331215839241935378209160603498531164218726586005308022366115874872817003478632841011138847993165629080241543707746302950687546595845056658701136569424545908821743719778534294114085588492839110096260082963108909341788590422321806623899822262233888642820458046090502767316942205250534837943853072832815597395011503984732845485951344948723097553734867084225076527704711793382206186646060778117584721598749018539852908571317279370643086591747406793054400717100486402229630966798442534135342123540067322280079723741237790577739276733718975984414373496166930110895624628671748455091528318837188251341309138479958778347334827320753006426834530342810704795759536536789654790140599714816370407425138333998013221520570426183853838219623873985880212838185963823108065176755411431697078754870398012212646637238129694868423864832553319088301751298733147069303463207453429253934917558791163576649092120917027442086184543699137442326366935404158749093804581694426162058755203907454405212908860300701427107378328642683484802766524221593051213142712961914328804112446774226361956906206976212622709565329085805496543726663054687077115918461373427902655998708496594742389130295982133829529235167927908602980062415921705838683366313792183258396650843008713199870781246579996053230381818174159165544916193389173254086769503386641787393207324385301930983664873600882188856716189973395386543399195270799907287274286587493023855984260361459467803421364660758293357193475044683610981093667659599647535960252824593924895823178151663879123889312826422115082329781290496568314702949527344843469267278913254211083597085177122009146296995751426344823945707792620792173090180279085612323853542227729438497421819889024773757765190057377519996943905621465673466531168046523205804073136012910672851239518420229315816728739371899681879599635387275888499981825866274744008573680331670046814098647854651444701498260755623033161637505074693552388178634257458310162858375720960079741015213088235947159460260905428023453482312305640189754905536900637924061705702080201131535721358049688278074368057225081891516432633916654263158591534733658916696504057554319470617116801950685028159317692143442094816954413531685965020841096602658953510755139174719417566889921063079298306581140946994234394438955795347273538557421662593820857326602211024669437623802068597547119611124319544740757635338053072832618903485855829665073935934471014292204889577717441720689053218521425452945284165599320395575118763386818838732390298850524544999235257778811476955603052343935115332573400361196136610077606113237320903269397945530812449552815993642983846400866133548917455929807148374915969121483836785933846552813809646220270934906548101289841881541290252351166411383829061624152425915091120794850484699247295402175397286074600943019101918193990193137739737690409059618324262617927650219570270165840343661757058256171224320732098537482323804212469024871713271928435071037935802556960505233542243100470554656768)
                else
                  if y<38 then
                    (5245788698708881437540466182665711978681943692446723095355417718761185424689301052877185370710698542348652660383192384601148225671247422504323049089123246859289582962653469043914246264104475626048952496337226170975394723309826643969157931924909150000573444048635927708847678114417456071214162480886720145445696199355439105420268870966190713237513209523071911854760717891648288090666840383710839167469492867867385783972307803004433704868303587144610717339772575601852416, 27337727487247109352090663718612102891760561658800242854640771194661365727266079436851140354742490675379894924011835577400289896231120060080163822576170899033056267153370452991353614839361489283274167937982475993799176558107750241230144961876558592107014940591376735762674094926906339893638913664047507297412536130361742092270713488532980356604089879037107498007258561822508919644312131422460998827392540042658377584413985863090556824179242489708160183975790038258982182353569746610194790581376761151493074873455582230294205867302173046762898228983626998292136084760887538404095452309709308718993203995431489523757432489177535594328523064205380794271913110696988455718502533152913607580985709364813735618749746686660761753222443434959185750756973112640944079842616878447248695002342403972611059384126560324627722955791178516074726757893737076327465365779049642622402262526436565008712583889780709383959700060792490849784795652815041779523975912508894003460784045014332951104659044087019070145302186771168540716434348492168845777872979919181094459142524168699335733060187022712932271956052050962005507526795086220674607020462532808876428055373197523932005172213169866936185395482683946418998297390568169298658321173783771079195801849465412185921007164253478593450811902727265542139645880212141956489974659036669816596897771665478476750977007925718162184411857071169347257741687901577885398082957681746326170633972298024271039615701257361913603254838492926521879098723549097049294808674535412243338244893261019863831638420337652504154948710030527093000193478744800634208009384378056810850824209060398860830223627825435109947674243760018242897695652321642229700548974149395576320027804407053374922931998507608504242910975245672878973037094533719220508240936948437185384151798353685245809379169635744230106303362375798764627328845929065008504334404517168530674396474233809520854101271178284214478181258040894749310980597526506960138736780647355907198011590123656840894045922257310113325576769562824725501928298411120885053129464536821616494536372842712226322825189628597485196242392492871694227565727939998956171825890591948037871014686674588732288505119110331265216850719578056155382723692314958132083193030704706342374890372942846698013330258623432079087549167637258513016537989274180613008518064080988817059190566342899443528256125766077417744754114656231527077056099379110941754007160509426385597200544906067347665728154236818140456490025230164611028854597684201779151717499527086730675645800226010805879771061882777983086758386165275251127155909338535976297138155206602901828933726337062424184152760587767131906616413012236662144368087712176798826066744372785262681038918754243486553154589741165877918883372558337852195092051303098832541872293750431861555726268204621575984145811157493337445898625067702698277693582606439831059703984318390805052744234816071639273911893797038312834713943845977722093993099942229836204740844944756665521447573107686937127351585480570922553236479093848018487712065933514564093543440468774235186297360821036177493614023814909238200893014325820410893282540201151688583951581627127311071515242638837657113424112519554612505447251263917368800345625826866689114424492046412135083799883265276654574547597827876595254950954702786856111950241429484308282095625428626269460581262713775567356932964539844420971788497540622925408123245969791160226591612111852276582369080830902361774202861868096402337402789712882670912167974987116145876576451276756849379044535728612696635835154295163305199574603519609239881495848373708289158403035872448212595021997381387154258406189041027612377503441618616415668706371250967988708151937121265780685779661655750868384712199187130067409302873804577966154391474403304073715866185357401982723003567968380784328012464814070217243669087640091372284445495729199058987107161788698655676759704057500372744421874311518539306784343330927943220585088041179658469582949123754636410861096615952685802478286714051247836454203604249944194390793707154456934796962317196099928700065310802623133161941361206972830967511451131876026463499108048135309145418673421000678783228166029906205266618836865571249100879460792294758308511875216301533011970210816505172492512786737596643865175817880354950456054008426556326829481536527698780939501268151757184127233425907738361289006731960044685081565272438510154168362468804232992448391920853208054630112591235167641285669578035727444906447818382618357074321268677063009063746601973433787947688553488696200649910011492854276190169733764046536410941513674206144868356104575981560251548031058669741011326604659117695075542398788427888412308125498564035086082962673590946646566991783784805127244568848863469231356841201398261435623459392050135078521203201003445002189373325418356173529649553992000713933569936593564164439801943893618696709509577876020349003777716742828935324103713515871435894571100863481063051081103698099572137791933366040843469635381643327564874625370383018709026762674964763634762786896845923013279389056463014972983145373802458938905070975666423386606784867318039976849734731671726563062656560857957408823918006161346201515326475917292786606560414968406012353657913908276020883339964423299151009345186050445045752009099153600432331671760295799431467651970087188574017607805996514932396006357280075212056133142718366938235675177862025692484340800140347445416345886294236326938306089896536359391482541819692552790234362798158320406054642451341906722047420288715870831524888902971444891206017750748814307826858404797205171221598312916990954754628516787380388315623427237273095152945819779480164079727762922898880190241437003724449943417311580900130649041675423918868223271063207356849500759756876043975092996035325713286376130394396640596227503761332139676131529547104463988777779104792258774367976604775952364751031460207917281708388683369475289690402010541182885311575212963472140064389393138960744809383833195702818305777942145421445999113218839814802013670779403496113190014046333226751959680434975582004283717553295995375388746195668548006572132543662175455897640933989188573614709494997137321002265650405654572425876234063764760693243593986857695031376149138050804772733523180372202331085065879266487993761075972254990340711976526004261928794073648653530217989004232316839097168246517699251598855660405616073810129938219280175152565008106590700602928887502103552530110366958412327773709286100694105356348976322601471938037116180620335975815456843545533793831939639642944567086639075623534840332513991035355136)
                  else
                    (12588728566038824072330963295912924045748853634746707476050864386269428669652785970210776018898477107488581075349286648221406361376795848047597839929195226562055585987637479461576911626823067372528838618209708999248193504517439941010486346171346093840131261952916095646557564732701245295171822050630845566487877179396204546072107673893865481202998187773647191057156576116709871819930897735208162330223854548131578191238255836956621673924322706231068728401101498848925278155768463360, 5030682896871039407082800222337008736480921252155993195471447127008786043868085477089362797478904023633354019922953250095545348539034436388057245858412536860011351904876602512925571949881769135093476771002963150977113445841014248334072223653745787586106550514942064253223703910238213611457478745933848496127334475098619556537721580832544512333296951177395376557188872683958470023991109659940629318097757883912524820056103696831158050479217353774087233120674233539076653462791074856700383951600345678864313818717396429492628164068444160919924227488246987536071226718633605273151135848962844734923383585789228444004769731369014474864222170844193788184015483796653831424232271643391103599305706853839869757857116646179116096671229978439845176991100296662710080695463845718425428658364552974549210023857445286897425561359576927858568109005616889034596286110836025576132838050998700500637042051878126936527133815822754285571573068953295468026373439724411721284586771949718466709089152937673828325722485138804813697203720249640208859245727399062860676551277892769226147258457727684876392424381878206921642282004364072215555289134805768745818319864752099112004642487055692550800352217182503682637226748005331068859637517485105458467282599484123515256133892768468994123332280875364503885525942147807421459620240344156901484768887314496614480312527368514931121090255149798904570264007420396394908706775633750200964455574067885684097737414432695969675218102052607085352017063173650784027731833900365251370467301646928962640427592834686242761934440357242560371708803848846041845098086490150285257470868624505001162979738283686504470096319508115904132470811459947025945933629259500423923588059281938354564298387993807590166740773774355183424192836447967284621105835876393119572172280025793761621883126027651531421678827534104222572939274651847368748083406931448720536832975482683589640596095498772068256085802217734523640425818977874778672514147314028447152408868742590470735861858318132206775609041073384586355694864150523847326204220822743936601661918650447843091191285488901097119602222078229992190672955803755448134770298526208248164237620486870315628772974322824652715831187751103674075402757537191205590461752856579822547555335162283635481824287143606192699878099898635203914458860665960496397703672092241209985226976813849170739502701322209497248856434552619864748834529173796772192309666973738850177515002209753841731102057700824974729857824447681481458498219390225127702664121808504749552972458916647965377547662551888555686045075758898050304751231903662560767907646481810862057827817090460701737486615154765115896386446645511140955651595285960736101281964315989666666998618996765613116868984106207138226567716751155249243511877429940618093625518934272382864616656908410180190886693759288003063606612233558044743163566834867627496121358664248927437185122064179555505042578769610779906691051705261504175204576321307248870746809060671242017495341169839855677327113494698993154146048113853692246542809975667268532296613421669787222122403472761185504481906519936983313445759177079090193020010765189535322331908512750762141493365160437211044739393334199118756147580700769287290652678372337641531846592578943182134289618103846262698221505120606941063889608431141613695298625376275920822421812003785690887260409245940801301468537351142719692082189918671068041231559330485330790727108722970726788102012717764546042091970625867204952616854786103512293530169042855300600164041499720815798181865903334341039964617271657966714608524045109540259758328869550908294444264196200072362128174630916278582867214093453215221293834992583339487726463545513707586421221330463827908450672251457124998634098209323146840195591620075644057997756058726429820505081801274204304203386486913615900186306597403525138335513836335576822756510161734355095259392473181877030855296636455688859768314252140522571137045798584106898310419825828165808447598534631273561187039028236601534084178180083391116389213331172426879543619072355475209759430520935534033912234705505762508640861055479155574637546117343026998315474333973583044431736251882177356890961168284449532045191769034561731314783453488150403540534872937599471404271579405660597033962595972717572572825507955612866207550663048844364768100641801262792137181901600946596843600196143465664834996457997557433907046233538717744482008033286428104052914443822678775504859389457477847721654680316437412990123859453298834447691763598261524616216294681835625858228206348646505325878875013015455635581447266338418897069866869931098089888306038910463636737351806946077997660409359673795466736641986682684764971740034653325584935206880162886150737905340994089036714186340560122593729930349452413414738587457287780023700486547381882502650586939471433895211908147601064454397719297978893707510064827262791414204547064020176870048683634084612246835632706705456506892736376640834512551088568446396452163519980983327993681163940037491010587190027899107503168393182140458030864877353578998462850641421676855475711743346963488925317884278364941799103697008105914126872793448540626958995895694035532041643019543583549737519090933236599972876766976622958258356316769991753715250240805309267760006588696007422243740827351022126023341402849440298630245143338681975711439099727186883814907233166475875627114843846887551103113213243185778044921348138971793831466991639610836266288333134706047249439493283495832361078659462231371317638878861836618985585775619589800631893719677468745097923303526528268566904393310134977207258544790009864406400311227846305679471218372278151585896864370686684466071046922039993148554252869016183978114184969511185447321308915549401076488930627796802179919425573428148879567853543779527586224563559327455828778049500076951963996528878619936359498818327805518671679365023668337567089595061017725669653285228705494397233016638043197407144212947196527149099781925811371360582076363407630617603058207781290769895927080974818335000609042231978122102135625843587082155486096811011925877687408189465784036249123852133725855567080318384917442668557235713637295703497175504805713001978050124042990904835486614223298321420465137292940735999853851784533208315488406437567569741785755349193974030614310769917817807550738338012067850312110003846370088600345836023885099626875555623742285528148450226357417265045743269195336153361213413622066508793049635853417843246027784594986476328231427920660459509789545048125427694212327936199592923113869536060756841243584823007678392811232800886060596912829218643083051202897529921448575626340276862450392250738010974142192754247261717210734183391711603593567751637664130808656264719258400177110237502506506767336345523339816137795113964256388336286454407359234048)
      else
        if y<59 then
          if y<49 then
            if y<44 then
              if y<41 then
                if y<40 then
                  (32308962018366929971229449981902716817770247087728896758115101696827535629336916366131797145272084583249187818196935110771126937720887716856435685679137282413262198286357748825100728138485960985632727609619972051881188040230348512778012026426239113526871671106324716651681039509868090272845739155529670970541684701683737107062799519095428800631520582889007608960355598167894639007264773737157738783906515041247034971223940913930183377049824215088529055743223495007504677560906113200053570437120, 8146717149930003796632220906343828776419886175981161704781965094984402808505884478570674203473956561925676934957098983767567448281476125700747609101106646179185533172919422487498235216891323406837902627257345772946323913061383691777262562323638124624435122434678654470169056326434936050791374241864445445774268624292004536366078799593934208235029978335750151795604738556616085191529860959728943669177991346819572008048626218216184016136753301763031066287860150578869693005203848156338428692169554954769392032522905207399796009884581033632990722444971074876717223670438295458490203388742718416389105559378038718728801741654799134564835654367461450011217242330558968789131003538297690886617755180537137580546833104027201027596851292979119775544713354483313128478363653501480886152404110627424106583208350199859233290638746088664993339126195182518241302085310862460306105811129429186452932261224985990475285350490110234222512204494831019647461649132004104421074288400457095820085807491560275961009036148790342203893723696472060476172485351009540460923809669218201489089884411851552558954770489207185529363012189502394412483677538683352560311138919307170409124326051316711293362599319117505614961864521347116060616574203274621718743213293398767873766302855892205532582033391114160596471221367668246001346409254461509453379091545186696925163964250893056265284849634208353885658725391983052264338404839580489483567951624045930959337921298204935940778968287814055751169514424333179836364671431889757771312434992122876616263554749147086925804833631776663305722959718107471623957648762485389625943807291891394956511108417671169900142590302629561471196487918333787664107417950571741920212311192709210708078331731483538831223709484136728572929941992106043948752893587929466768920769851097043044400579221988055343284644636743768153011628738138594593548956853899559812479817266401345889991969669974006668170355062737874367904773222211394387785223643605384166813615052958928020840577454568720349161521496015832199517786072579894252647617380394791060014422924020527331663971777431505969038707210932348347497143963477403342216120278850069310604593880431513500091702665950754312444738241252218659637498886303323573917529787381834109231419419012709205125937246755844468044048860747371773505844282494220762981746885919998809831790877289464571700248454718738071687956884585901662673401281574365967772503916170540655140546748662805235111754325988811392344996084054623610608178500150601094946962245062380532482751210746292174575934758704499086115041348275873668781538025498036380821641895475978580933306580234310901027877069108856764403621742331010864851439497726883840419139604889297297574470478235859036484733016052861628330444829890001350448275817841756335175133775039788410691022128550678492597908122747988302767131670688543814496394093861229298308045963246073220707864750283720043687493618303461985219074948977708998695410321691968210583860888392508848051683518342561851187390540334933734893993722260694995907976238215331470388006887561521553792728722273916471663934751789645761678339729642992071202395534307288952715876144975839902099525088503963200649482992149676908035950176091335495121963106603358393379453248326355732223548988009242142916894669243469009570473737069721580438057739354023638664773224613737461392172474983782697103398675385446680926015862729264890740473999872447137949615947592254870322481745997015357597220424617212044407620215685395312948888082259474269682365715764249602477933461469633405811139810547425412403175641547881434949577431993388264445299468159680962177842616236909442503694754498015038335885673160529867494813072134615759765998933555421786457862685791076276136686325054767048925019713831330980645741281349095083592510721694537180069183304418338429014708635316001748052869087582835228425094490492949820918164134889961388082332179565246671607779218481496882468177524860566098783912191284918496134194692569137707868496617402607951817567550937152747715877927245371317094945094134846688731705899975298310168230826169102003092309422047960450177037493972029842072432155789625298387611664382905623308947164664318650622417821874270792168016470263466805320934276144729420518245058537322062014346346014695572660288890760882010802829834067577233725372523834382150558656113892148951121355091541765118425670192708179356874550122999531293123479150519150933889000251367255835544116727033558322829683675843145087800642920180940197406909995691174764161863923055754991985383644665246922332599317839732986060268622200254399384789342410255625202505642049893180468557050489969575936854098862848201089166277549203322122222885906339538179904807709004413428396345018761766968559108355840614389805424816297956339187057314292448206536292927671719980478893747858407679111598732023188435504809360658224309464947009434190702539175969822145008193257624829042463105069971914822573616538284546202791190202847294928799142961428174280376825767914256252687092719063210910439918713461752935171082299059626794366407730060645657386586546043341402176317480665790482400521530552038960838351057720552881055098339566460186966797589483124882496339854103084720115741958616203160100299440924926453657157512953056403951203728584746511365241891261167367678613848033561377482484477368883843380673591273240781377895013612531137555091644514519862110812167234967145556790493428966413039146080878702479827310827575403325911010435154379062754676750568028722217825447093818270991917168901837708857825927842939262348515451473288495595093596626739951989132317507311127772177964893976591778202550762713394329400099801358189292789070473983591423967280589782119131311528995765986650692113644784035252084256070063766971775691385693500209150412774812540939727053943257156760993145750733754059842827273940785187353111779346777349739902536107005030657601598291297225984904538426969518443311531340122546336296696743012422845836791348523066055505003214718916896620226883956552662682544179246015473237945362060677941689634787999023866386676331575557610678742286419007925534018973446364899785521686065097345423931535480149355085660983317789084514365071265771521599327061637157830011693928211180019943708254106531511123152007061971264652851665146235416269661469793895530602060363280652082999972324444013057351357080751576307675341736559333523206144293750630734807789644704450932885566158677947465453248407946213928571713152012628172681084146173138707544677831328509598945370028328516722764618498123577060908895893743967934710432562333481763981994497445519234455098374535758859660583110694062461060872059024035318644225506604778185508965126962264666268519784169371845506557042075974751194722809492048560064424414757468570390935540529531907214846694993453754511909424201270538754380967792925373260242913588128232006501770774025623672406298311264265932523134380138533553201643597278783448378658295201985252694261639273093248197429448260312551026005582567008340342359738265526505536793989579905872640857092224478121977698298807219280078278659630182877901596142095912156963734097438663782567693760578596848725694154938019839093739343531399214800235684509900177542545821360842895652900039953743797424904540332141925658118524370479900502099774956826995639660272956366157720113381413123039978718686967210135540044396396510639280851514377608895222821371683877966968339663378450391206280410582721870821226311296069405247125738850854279301207675839406820163584)
                else
                  (13997687585362815797207848546189139651933593209384929084433975189578646935162769029206803890805663785910197665782717336774946960046507878297018859084748084533093172185473370399213221123218833512242511334450068368761720294301934668815386245965797928971827392103429818933715035570760784949957853766038897930799040273719243768917460112461898417653344751748294003351571215320650605796817539237400757364503436933924033123981057958528289866157119067495733580171874163117863718224375250944, 1445282473768938800018149154632722872787655338407941119550591600183292664677909889654198255306028617712105157575896781119970529539662753218928563296169222369894982099854338511709706537676742168815427972240317804979412167421244737144924808970801610219971581831816008566779854660420487581067352795563481033212367336648047676704986856877519398421111152911525256586722280071956563548591723638163169423837959973887312614370059715099653307801887983613457479785350764321691124325910501489959770469950835471390342695969113563791335526499941176939841037371380386514403564314867975754891773316055097343497450933382258231246493470639181148514167240520866301268696127079137386630101049542936334378846219881086249012298991251760640815502476971788562804500366652737437480761997032077971287432373604988787558004516988443169628370543790660182455223430362354210968384360002887888339244675625104412411784196426009661380276989213056423318174670555016601625292834651781643052269490789658592406199316146515399789770220851958795859689547149226892955034430374971607374129432473708674818268092214609531266725896288648321800684257936661027532369576528921223702271867365551952903825761493991633843338769765173098057800011266945063776137861033780637883387807904998004513664300683774319747974794441240798688188243811843956942106554013713859222034386101312104329011232362264497859442800141527984948815915898747787266655900011161162259633569101287241838241965184328907744856844304336794764873103262330738229601986499005113319704726734668485127379080111263312205796393567601843474457813100758226556512105085617942736454274234654572533255820801909611058968954997113852158721377755181046776481632164918695923297617906033817345452806181308080803705593363266128483509470102740479570843542392186775258120209793230766265680619031582420709801413437620121582850585219996230428781055829245376871549426820989984842419524362542745339833775145432317343505990482669783029047459221269360355371207662242428555636789131797379550236112275843062746241470044441848109865829170547750267395725534969750563592114307579979804490401244990117515229432169858851622282524745232357310175405735517465321650483496121936304958445510538795553996646626886100946738145238319985763494655733712952006117685970977716906629832440125969216614165165852460675697946620373747713448588622139837606522025987206571387014340949973782308449033064661092829350922138016706312587068565488141969512959264291830934792974121858071731855905673782800963446160338985162753877278789390992410270881699745681912685657679022603619084187156795259395896716444809270730496385416510994278473469173997587639822951033345059454592465169431360951283591094635997536964298876098104876993183847208643241309454828374101003408683071759149059555126375795098797607675765501951385636029986003911979053297587614032976061401157565016266188123551909127545959146369101867606120454291632313517281253665573819629061904573241871744072270059888307118941533893580925442559639204673955688764516740597042840713170522977830901287006782496278643995906644737836978731067553512242646845753702810622623731240915781354877218240354626406938714717554945729546828545145854174280255378138462333753275855283652028786189677770631589886149047252571298013217854234845567213694618337057833923197681900866257062924088458365691480820418373921360152563923273653101774354674980140975919418419911680137899023683925847956392479318999300978498923120121958471384019273805549014152405225381413296122803134830328484110403797827916491026289868173439068500123632511135414303091514860779817179376341968537870403806353574135248277968980507458070405398766149810231677519145703233435580981301125412349534205115640524709937361189825445591792720697676391785990204497119557082450609182937979000154191235622197306418107348594935248481425405728449028088531935511152598711421278179255036303403597558839983374757148637234326807558407361102436694250378045504311196031779285089085696897531551136723856339809758006358252079002728767884701405386335351743111388505552815129986387292708675472493421080426760058370699164347498086992882250215712737494382304897451665645827952307122901781521004922475429329756952994915694443591170799887666068994817132299906117925182307117062001128782422885286039436551717763712942388383745650258420167697151707447660759176194929860086534400338967473680198922783183480586724256768874757998736441630553001964080984961432399660249236499962337040891531324980958633088384950587198078338550637128040942235380465769201845527623503634196227253736638890712279069979480455523750681668094830981518418390275628648286269301395731872693669582204000394571352304946491199088608800438913254265289659402622670543406091985664726379194533884482686983504366114158563900842345939376727390333324151721839780271524392352018344310244307322613359938918594969927235871526774704560848758375909745407197081564195577102967004972351036835998324646559619303576936885485615327537717209866428414828784372407548100796429192382604947640408358796932804363744334871986211233826171813398703306499071000339614460970530469984734722013408695515475179079337525486552395515776564895758401766879533520504393805915069112790846077033754169978372673311288102789295132365071925214100413802598020812034726317797300264353816189022893133391249069382934042603174267869544771602542782770239127960043058896999503277893987795148197724640359325147651663952888660439733066455295908800514240449999227126778125628981138224200562693345731782142225513798206097267528575796563445457330079999465925186137396604623786799025786357054209485255569952188933339331507407084501122029416995906674169832805000271562423605550859156519121660513659466766882153352673992949549471538529483012312353)
              else
                if y<42 then
                  (6523373276435533594666574109440886661854251604371786879583621859129571139922910006281423044744890700877020761544167833016685340664786746390197531862108070409569494840395526184988259395781736885110836864274937026268082534270648645668772504156901985588432603796277071051293541520597623977562191049023280487450679027344275739742468638362175266946664579646662142004448738568657599211612408069710866060497139176185872738339094346724492358254247110265526943967165834988355584, 140744990819396227672852062932820131403897286058476609193443154687209389961787662736826419466858851012524734013703479803463771015467264171214068875258914290074724813434174086960533814034487685337780814184870549254827297052355637058089492278816233247510887062974029248484163373157179593225068040952378409884105798498680285917752592915967367898818604361925511463960975317156771113472435402449818249330356366624326964726460972165746174470172269193592924148791738899659177728177045829603427012867962106205065166701738440144933518986879747497724910354458101375602771958894738098972807506663858634219426491288741441641827572661127957654708750781476977648322124910841334219756708215866817123391742267236427494948880012310541919818849138206368778780532062330980150376009396017586245209734929474885717303240938136177115892870674908061598764482574986658202939275320608044577666022504948218450746632968266080584383762172188694304770906412938028973741191356568488935995331993478879699652354118239675217240709368984998089842846920118310877637321201016381400041034240121411196220413734067669990689055515861704761289621551845658288305657168332555739489412284936200692495508352064576519423009889502130893092647704505896312749741064488560023512601173981747381996889230077852759817454754348842283041262866998566875303835187837134237274438034727804897053303796553730735652442023288539834531153418320639693433810484473387842368090247688871207286089241535466911622699737410008233042985966595549867352463471691983819450702840255883719980620169096995856981649509126273295148657665769891804487489955706211082599462023846783827303582821114838703607887960151856035548388798489829074156919847923557501280588608523446408411620271437469887623308533631455014474179782265767816508854102654384089978320049397200548128534907710126654326337028991940711314614223085351503350851409442343345883628912076196628443806919576229301411033858723872037984873195323707999189433548319385282212547674568391325052112276436054765570028652643078654951930147435467754635167614395844934448421173154034376717382494230756658372443929893074042197105923166586579456778272451582934457840419130537048781144294768748984739347911064739972491673276107438082177943653954050379728429435165815139433424965621735328277294235742475610012068780738375293517353266925021372453312410579175719586821175435651296985836461004131938307774511994138644838495511104978820780070816646251514891197142167444637360266560030776540024078125370157148583467912613173227179100650014236449607160112144479449212423992278785614412443711626749088404699493736982743194486545788372951429191711128568185744357876469833300866344088595070879462195437892369964555945829173508910786678025250970509581130970161921407895140128168327326103555232276884542772779299945852377310918774537729763207130495463577009708381622075791661239422638665519500079616137368311889100877133619609846771843938336767257498847995494429536959005476797981178274739302916937175608208271289397080478758568538037813281706164573421560900906135967274621128517191967045411715901352744609587745491835105420488364388010492878105908224893349882077541626105819059531321086384983683279993790786398217601333611232809214120027476287160358267655765809357424790991226789536624648672965252765912976863191640492120931660297772185958342482376699794795420686274075906433216388530603456035296636458003973179918236215226565210038429123862515459876986964974602720427141381385566101121402110539868710087368300319238804259126175299262673972854687460534851428096660816230152973614049901029179628394018822007348680316308347224926712341380416058978291900961353444632007002098667294228762972137623220016689560674516526007776634714797583258332249849321161949426715331776104216876826433646966584681232830827228540097728126749931834384260202395160310602160436687168241930527867129427941311036488519385303906991760889401031323771908352728082198522374716431539205384520863381550353997798744350320150618632016091790602162011606001890589252776096548104054177444168273774021444789144219630162088934330312007606884398305023622799054567054687161729414102420896118281316948488916934433502735825593137074527663886660580381230238806210703827630189954432858651364283978282066957836778100856309485526015121626027136149938772960783311582889486313894885082561631499286143060718240335798685729609761625938158285823304588915202672303110781006920164146090859817599702075537796028244250673461794213857128999591420171139775279536129191828589803708421037382759430476530094034810893179854213037428322794171726664628382267155913423301460312081856796885887703182142439902362934329813080891364299089610919769579674709635589500232502894905983853259044143363535859198131959144120069609527079060609000119516036651946493873629767979253687770448512364899427711438749297727692941930651926640826876078983855358649312621980155235293862544337444943294812881321354492850448976922388700016281050653065733883593180095033257680803758430464231698703290269643236389937701683473316250116243759280779828109386379925768288569999828374613263501413840628242878514229197219833174189007615474196453954180909164238140378429406950789523829310610683749874645474329937291632900929859326275055900195754547081356476435078500484302561001856378833158244971974591033453985050826597695233821184715989905675569314250853337025183095440890312474)
                else
                  if y<43 then
                    (3110152667914515513316987828234558719544049412513545981907729345166704083852585631324024407010671682575771368237142681061218189923126310068257748400468098500859072533880436106692637999031756473518996797831851847161678122183291966467434916225945847653043086097252395069245772081012681348397650001411332274421794835459038461589663304117670879380496471682222110107565397854099493840527567360998305896396992135856276197098804871227469922521341282221099816321024, 265928525702615194407362234890161808775594248770500873710613572034205415956762128129398145013087416369037923071104305479648471776078857856775230014552685381673846685313664444834392256168492042212396017594231381482322637934675197531976764334470074905857438229660874631197462659443696505950086936221991706923730134369387070821724699989683569009533799727436544625244641258069560869644841830918041774091157970627702323837016938294400153740527309411001940753974617421150362172674530960418557205806953126213801538694374462635665025883493081724263170031113641987854711259396048304932071143056543453267873817269371243850759346958723499982379732440067344354577455071392444220291947805282727179972633898135573553224643621911873109158970430682716402431976738558826581599556775157346907341606543199243073961738017646036073871097809344124836722030463829926865030640442028032571225895149785714235064802954227389638077542255281449575711531656556384336804188030721671430411445284614337431119021106208568847945820838494360037406419101110526516065514214123750300134520818554676628602815457164710646850468565123455040938721500163598740997592152302308131089736276587925429440136375116050306357672426892837352396643144737102082446253798077359183040256613286972443748898911260930637255198694544178885908773960961910810137751208295335565802907249859667860405612278072542675863321612655794380729220748454598108485745820299638477475016601573924868586786478311101893584131463026466817000462435798193873647616690263563131524821512667804323458452663081208995453113984253006156227904032538345419026733938983884176808610846891296488086042477048522099116098066735321611545873333992248859516524636561392704378759536276291773185455169943641934528720221506041367537979272102268145418058461582037565284345667456860798596261372602771586136169395992905780139302480097828381857717053110275882021432205626218085905400156222576744578706961991597162246871481474814713160763104928414720252278232872801398550805717491509811548125718361405677112368900112688696288854180702491993012613839862617548094098860352200973697897083625808051873225830655561391245998620114741375872446004169268170129280182294533794153252890781171694313768954622449793820127395578586398097547771974206316196781600523501162745733915531647014722796117109505280998560340890112082044784132500497042039262814185902502717660562953268404483530206597400218765426575591504421654468976860523661616256168333126574054944643671957372258991932793558784909264640938129605169110805607239809528829517877237065129918234934662454313230736376510089569117562171562273138449897369710005181658533207633509225700933129081926471937125384602716786149383291754404687688482924628915084600716096456910889493897075136681458454633719860347794981828242179336452316866528156458836295873947657683139506317897027585824726221470797199012795792467658879584508599299983643996450086326313941825015721509528318875246478544861860322498368739621466910463439454842615996602015776846822136659131605999694124651572364253788553299919091099007157612417926840222728754907576438438097193458065350466248064183518792315283230131400893323126538843352399896559789064936207501838945362213788665836581758127394030508092844417011028594013900129726765750653483534251603218081007320491224902809891925223719182948661528796116254289210930755321914542975370379514923413275901758072917810918232233699744866465911974840870471864879429271132157230593652470258636077584083704340065121373397977758949153490344478253433525615145006611500321646600810504349596912523105104266463824459653073597808510860907529147183911925477816435826570239047158198082087800201209085220574984655829476568589314226586436942573682730036158512175163706427477552486837288968987176386167898043833736579242837314312532627324256630009132669663802769816270784275709030600890199082888543533266480382047897835868185223627154777708657768948073135261259323825843398651591703667583492164813210439233671966237565299169219368221969904917752555703064481595489834387894806859574461946984462942687949208806997372064028462131025667302217306055203323070347636274947654038953848019263550538518822594341363374849932284291938567148129813480366281576167570368522325808933167514167736548119161253737485519910499682160988633974665309593332362429557821785358154780431307341930320800268896427271821739572377358878345571868379092577028914139427485482868757700574681468215995075290792830363355206741744743737509134015784937652984378386993013503113046789213570910424509754634165683588271727091545963696587281557171910602883332268434846707100159766581579825019590240238931319924261539367660525177327329439154811628293414666096436934499647504536784875663902777355131185012336117988820025036718259720417650039919708444304502571134257789551777197132519379985948098899413777445437823803325182094665184847384511692667775693660174550022649424391974709936614737878249652853468411838756322043660509268605612065202577173793077438664486797170894398469710393361362316890031892562284758323760533846527519996365160445622798893407241610409766347400319465735361038716496796887590775261657141036598705671253659277535191171245540452642564)
                  else
                    (1381667798692226094467904084234227761225877194357334319381060188801520835747879883553467694246195805752749685315790458834344980986990255058523387685322878244311568442479424731168043266702378435130208618526122618844078734173229706938583872559181766648849151139116609033984672094241922911857638146509176530593563233795667495792523950889887287738773236457816350692055119336561433571469442316378331137965600578780492821328379024431879048475946516480, 13529132423680615760955646194326470990843996340131085869302178900801598669532024305456721485095140545794349850226440163007676483675778035156214955599151065849363146554758899801592739161604070956040055252557924895798052461812858955205208714954045763685136776819056265189078341931705940599384983226307721055141408132764083228109806611605782838345281756877915820931166420090147941441899215913536951989948288057182538775917125187064263912315856147938655633588949721319849174076200441661994552307933192479478299922171925968583041830130150370098663189975954039991541764833397326453560149722330741800082259639437124817073022060878739481769796712646305400580042868566699010618077185862635583830763173566047718464713551553548754071534530338302114226648640471354519594319765149632728130893680728128359250380356543608843553423567932565562716838406353634532555544192191653488122430766632566575004621763162924151867630245662520712717466005624338946972397463358559470414428679629453453295784683366393807232469884364234823820391436859948160179136770201115604938745608779132388871017527772475374861707479390224125919913861814537932704554736969600101356388890410037901228516412690390139241683638129565327345488394087584130480104284707116237608815420242936392505669115196450017440237271136492123673698625037523895797920175997825135113081343726199950545105416474894906855461420321832827034921989445512855747865882588857311528466016548857501405354564674038952153885189443754551131383795182144996373174073080852341359392025701354427624431548034312451269620609978859364650216847791610896698304732401049516481164420673254275013069260861601255920332445196876537767959714005592073323112709877005466897791223682415453912529325204796471925449163889806163313461396033289229155644336602365850508195147218274202488333630690029119069098567747219206628078420286570134463326085675439656326466020916813586269392074851721910580790284137376330905903691038493175197905266137841100272613106443670686590640954206897673017148504212909263742970523409196132176923089004720170464228565573768778268391241493254651079770408485796920263382479654452578893901997437355516294341349880061020761837998459437625845644269690019572560113340863204001943234882051055177626999895982297661808201618341750979131983476708063902406397143203191966354299209168549460682420924441027004900725145484506592771029503960470614363971038731956864313040135059893161979099708586482958674310707310772328011562257527638179158614564303974743697147497609440292528599875641233157440590595151607475512102713134342416950357139606245684306391958074100711764760774725847758974458809469380168666294266009536813036744530157603568028529235734264305971397564516260777080254918079962033887852113775728811088126156884488956688418544045830583400306385271023005385219058866924774013784222940682330042345633392731822977058107763449679798044028614955982048262657493583277293975346416295653196892726242649473328164106060099450293144763687261230465866166696331473817930040424362118689825910851926506673018879966500550118696856250099439449126813457256272284355389544173965724692331723212298487177851467383072622126741418117103959772915025680817115187497211919998585545172951706249363523366345029597423224059165010112259415809893571879433615201274500828512515751651414964651559875126714568816551914924194657452782438317442450535954458705387067240897953169386471226514619677306604484438000547210568151422916737234341834238311308401365163573329806251818617800682033874214193716758272027936524605428854804173597041705412453398199076630656226574191491834507439537015385749510202147387946139928352068190222985336870935187359810074004030093848656574977971609000176826037959485316774868232379701722435547004688074316497581208959452569027602669965505927186780347470071601832866806683001090330898073153994151983225519381401975248033048532957876741237519589141368962024630113650564733907376031230292866478337316048931141052944654768347144364167692090977784207247431927852656881967689849332119354464225186765924443823983562600314910130371134461725350174335780655598798699298896445419266488508141162778442051098768628079898640863172469011722847731027430041237331223057226838652157410999397730795864107483607525506645630782546021963052126960337729074586711936762379378438119925142531110436994555801229660305070476269590867813710208394831454953373274726448279083007489708168390642984513133046959465850609188192463914261586739852512351849581829681610734811973615808101494999111096019279226959393459317213945854203986113821561157047239583882893025409495689839793620121580941406611012326124604801272600085655217743479921022487978818309538599313914952225680550055303552066483134724332806566128147912121167563726214518739819797484513119212815653087285627782938144005260523284561723787039307801285628219588893995750983831622486559873559015)
            else
              if y<46 then
                if y<45 then
                  (643164524904683852918006250508484629660326476605667067704602561364828708057985239268471676973635567990857085234953584996382150007127515255197564671766499396254919423347136675748178251767444143551769950724539696732650746386622339617306791842559672783292469159581148776941619533980019950929168809337569137389636378878057015800701856139966314528108844204630594216837799887510427221504449409239477161472860623098395523629180734113054720, 108541660110747178302443069105102486543798045036266483046015473509362526846420064140774256508875966977754552962559520609902222538950233692616993752281461457044648128496315740408458185168209945681110775940175040675115892349569585014049795685709885238982018856412841596072586458942837077818958927140232270964206129352358604587093349765462420133182615315389097634380962473545280707033245858903510324411773174972004652098817293571294827833160325146025082992280710480875190771877330287033824357488713208680426124271710382394296621011497470017998578816870189995402587218037963374360216690062464413895648618723521118883382068880692622182797686015572804686444615653038667608564797000545406084510234057814112187544182507334092345206373481079410187695685614068845808785169292462202081348494358530066806544806965977196999151381740121549520241222478723606366413722517377602212503753860586967772695472307911216523884565959691173969079863749435163925152954928538919756804954442814829004698361170966700285699324733515257264163201063906653150324738374173236390920186989028957250826385151459050493755446661189782902841021567275744193739574902863569372833584361396953334758209908451585708177814651588582397962506023832238407273317256686390105059879867156786519034567485934386109746979750351311150462706452300283772431437655806997655819421928696686948764190482941465262802016065726301147182005629256476975275812132044694215223525697108269201139160667214905200556532529287611519896307197806057157093281942678620294284073118296057705520681467785914328595167561532298438272357878587427877140227668585981091952203744829559364238597810233067923857045952152766824690148026939390378947772339311200925790645446432351618192934588266248122998429697889592936360407600207957556823093967646960185384505458854430431619330128773798201378713799296193302106385713268000508249597848603484788870533865961059617619186913480658095503538663900863330998622389690291197266620862772146417997940680822971363198031471017924120314150787578017486204803061634276665856767786459894588279903975513090279057647289476476749708960723433937762510210368926080771927564928093055523582795162526120046730457065073491457459604737550552104949384092496331599994455097123884805959099834843403853237338855766130853662286509323150409785623619503231932877634566766231672409753990052587403223680066633346513419921987597195563391812159298629373692728789735601565545199721999090943882472806036246802833008586965771523717583271254108557719558335657496808983030109865579910110693990402207474379073310911661495711595730135374133649693448182021534975732833815002652409215288808743658176291885439118241620799013506544942042691518674262105081279605465754827370972739183785680210071992734596541895291871476363360983582013426760365116209405386581699934888567150286841067005162861151181125142321268484736623882352116722391046175769279361073566932514516654696651335227112051505706758165202422075304110191934098875404127468871585364593765493353216766564096518008571556900445272728018781573991423135888673085827467278891374340908717228265361374828695415285714066664765493038006654789212949597149480254450045524984727353381746644750194603809862590382459339350737739341288524242015772206161084954830902214649944866317417978899932488124775570038105155775756245913938533641936769570696957779634901204398182934511814992643028087107045891158769700625288153504616494833371197758153125599883840564201076930775739199686639456905556964192912226154092559050365366920089822338502311068917524922560113560528591674513667625464322715346381392856922773682986601515265611664629069455261497277904711994145967735748430103413128385904866307099537120484823430607029081198075079698514145082403797184617303975411653283909972845239441026248895586611060277533557114025363008257453127052951720626583114400806879781020891094355163857472239135523790617556092800470893116854141737755948941891462686025973710453825497421622348791560361187829574539242880060095036021395030586543257157064196683611278493261877108319160960829858686782836408155696696742639564719841909816064809801704876001290810180916379446420701550214577647972372578266023207797665261375798168965530421943536598985752136618705926225122685855934697434905541439198451253581581094888984576470083483948084061930258898842363204992068277112861858248989356600633496801585391415278750248812201972744785574235417024428953843869632351501767516555038691907852938631500993975542060337917795543979682376941230896706451337416547002160056136595278009067990862860338016944895012145537531344139714073693257624657382506942379233874346146610879013924104858123639641474161084287122597366097264331628368839131618696499324193475579)
                else
                  (258701653974918570332981389770981502274817670774181806210253619902271949017806548087458009649551995803841859991316434765794310691708990350072108137773776238432725372086261360118263175869885398950295106322863301148775814531383724208305196654501434952307458298182217227978663358270127875407476641517414438046372583720882088699413911094320245887358798738097096323767099891084097490308126984006053699041556721242105521897472, 3945974759929577989479430466239442749403404331293676405852040144271021539458292350968815998856513600885514594264250121537864666082424396697019476481199243692526188473688764733605441436218415895923885673538921689660775974680902097727695040893548847094158544792218417944348638420370375841855719784418555112892599042645170020796832712011320456242943827673427434863335121723043209724834305032737311756943827923605242799733239761660651473419034865917010880491008389481659168284963506507480678063195275853046837124577195087142356022594387493550576157932037572837331153367505293669860064342994658250014688317184034526202755311696744940067442468356614143715218308751247823258165952918484412410760608431318391656024462087387624277143844149879551918978533714034498392619398925264257822801317557669158599979710469854554982270915702820576716539990319300708284934603322409422698903447654105793542375442200142854335128717610829770968220215705170018146515210201295924232433376925236249677389505123122619362335709153951979225680172314103046282701194402176697057385137315252266902000833974085590251130059868847629373895080441186161300169640882346420318864134196501529238315833284049132526227223631299189430493134195923101587408304122559897249960857441080870961324442550478532351523663240426373995687385428721416750120980101808895482640308103659125425189983972078147304907264765612296837097884199649777510830234010344918208675242569467406432546599363262896500745785901677200612794387792004500516385188417518147527118777738316661863847881216567633222090098924278390549384097948174122311711986960046765670080884736367775545297538063562863395851543316601062206525774979582727465964473158501145198067179978894304695411651703076951180145124387738597067447360127087005554972498848392462363947803609386893117391030895219728179654582951625428207340927291503593402139564569247621128629119854033601803607251856236291728256555894958872143075147743315054959729291494813450681797394964156167397301290036517060107877256083998015622669072981998420384383568927014818274067357733092159656525421694308968497139270014532599293441609399994969496546395735132348820353462464195652585013069193703644264141328355139779799105622064459178882031627025261477361529781552048173554921207748592750735107935903851137210013186978097272188165330907364735956986156084168387210446072929978767129145263672839032474378265593136089353447417393862575859957287590305324627822353310010372794814093458925462130542887527098636128990698725001705383147070722858123538324081846305165988706208519368598501663163218719988960973618998619792701406931477438344998875982706868372041192708272122975008580305548410756854664035696573511615355008741601609670825123933765390940308017877986651657128334465961820823398213367413311259890654436762225647426376836813722411449174309408306580366277011298434120700121564286935991532151913865118425818735415841843089706366224387600391475761895524419118423624932531853377362957455534058906990728035567461556882774074928267438539426792689058120065391522801288491281592918078712125855112125505356601018158671355509393569484308018991868226174325063134358813559618183570809317700876759548092072589945838374096586882086475034303332037883388667035055590129900789997038884437367089352256616994108611083272821529378967491864509626362462515453602375090690966580903757777790148861144162583063331551883112483352940077932926231343085644923713279047657253986205803280954760791346075372091595207364053585348697578062888085260941493792967499105908743749328231348477971486901107974047060782178445847407672729496959396216072293458954383083046824243933285707091519010520380488433804476346312264044903611547653056393866009533349833206443162637984124284074968852500161155867069028396125061673131855065238960584940334618457664449763429342748861619299174468652558096642570882573338059338668995725328739532718444928521309859041430941473470362638508781580404474595375555870583767481202831698604139504635550281952152816120968563797439058231788717026758470753289516311917480242530069007006958772146031647107736311795893881474018847377805967850405519093791787327457689106440776616007242107481637065054443820501991684284074699486576829447251573080010565143607155702009295512320164266607340883911102806681742970685061021641899396164469017465445357310787803224797844255)
              else
                if y<47 then
                  (123787644695849264926185729366786708911893552958386503523003017375204292772782583362466165999199696698627603760931848199444046066129841839168235163539174402864511091427434756846748303012598830375907208482664863055336393500429109846924480408195802105191119407488865661548758782827787797548769873094520041236560374791940863199829331837580287863361062450828253629548822435904123925927500702417046334390923231232, 2603810996757664593944860249507444084114002875607239688674686468469408514002737922203152080262494187620435147648139315947411829251328650383010324098221360309954577706665369494868272117062749997023968000654067150788811462520805683303348834288376912479186117333466603399594179729322769597360542892572623640922686350329010441814725434738111591865001536032643675653578738210200814778336693580335943457462006041002110612223565751439662880730508939874131269347119523952637556506629160800969128243777003280042098151950480907901758354138000575224012179772247760407349520891561269593655333927132723396763506198401880662841863407343309444567725980220934080750241874062673796172231955261994714957760030309714515571497506971820908655152711640567436898198266042958978633370587113723222266856483280695501254136812721923681500970175457084174459300074193295972754065931765076585541004157203659044842355891317710499980982883111056949640701924111013528305950716807395939680232344884381690824645453215301821602143905074764968140094065464916820629223584729089246059110758559628468163837208659993842296277722088458239019880628155740327531795893028310472626251312688489996066343817092432234310401351951556873772611068792467306976654522300601993300549518940913757969380743713506559911670916137829698463003577644131197824287485576207514263190840894589577798266539825510073772840564086613069390268888048281592045227883995955360577597358227157984471758839607991988328747979110345669131149639917357028630675660827805182866571703536589318305614596607711363228302736831687063886160419620986501009512670049962407337742468033935234196895730018616607693913248856513887049186306062808190435055706427259446044287087455771257072242678131756173347636552962375313471648613825186756012171573376873292676977378524776595646273610732808072961827770214403102609159767771199351509632990419778497529625866734617862410346587940310479057864546851390599702531244897943707358612937758998931181521061473016083987632174724637679194885473157502854313833523021390225813583028944521792683292026784882844126828740452440345236581198641730520916600065168509036413549216040209064630903124330354302012397423896619032467031159404307183822011167678871166098674885483666071712166189879419537202586722732063499817001862557643308924568461742988525089386694929688193510781816934483374071764772248307970890296885454613303651935197083211722982587076655718367416015584553916173195692286897788108597456960070027343966953326699330867587631898869209539678262162897719755594874299297335545881822741247824371862928454205659983729392022616544102867650005444923251875929014809066009299940663357320120680711925640698154480460386793045809277962340570077325052491385708340613953955965129175976201781296277621380400607468005673784415772146805015857140954361209376092759701949663782225012230265182418033147924213406928999309021961559423771841615317922562991850033106506917967416055987135937643076814433755036531390328609767065387641184286898156039506253712714458902810610408712984717857542834290051050405990864413974727618786601242297226000811453843069023313877370805904573070927535001328789664797329328366038048363743383261909229570696260249018771491875208979113999497923580107377642499138407535760755555209840299116709708898572316012186463864672250808752199977030186362651678710833072420193387154529096585446717204836234816905034906009784973631951162907437697714009900533010034716321772915677009403153595522130231340827120441941981525946286786706429736577191840062782601913605140655184889270079048998768777037410411716430464880773605574075492918009916446761914286814349226764302811609261234457476597355833600349130096421019035280166222083995508659813679463865982641476033036764970653763217866789662648427025241319829674119013624192327750811690333314884562564129796762637295791065998189696056873081734722832034066902411555784948499027903363370636236948318118139852265534849311806114467899317150378134654306485256179534982079334798910320483053220238574814795391708046001442210803167765891970540446644639970457636763129599946157523433220175520239292753721622194050819280617917843120446743536915973284694280779804592991162010235628322024008946976371585486391824375895590618144715922702)
                else
                  if y<48 then
                    (54895182439339442699167540439270429954576528923156059219004960856044904496918626050543599000488917616160938459494734546619216437342603557861417157637924846315881373494230110846748625659755173016529403808501607394788684910581214562105177324508736776644392491553391291367589851340445412039496893098561868426299966375338929366719331644263438504694598455181360108847121154817408077561814206084349952, 10710104516638872311636868360688081895593515629458584775548019915484479869017370152250711157938338824982467734491824173567240945758555308458338185279042109775903599057837413901835811795076586663963957544561693114830273629496336296305748075247135127684859502174806152069641590761689018096303360824028368079935621801915668135130817375388062273040247826028593730419666242013336532809145172602244845017427442694324243636739442475909596151397257995097306211065912353752576492886018479701849504733320365164381590385194538083626045356282241007591334944044841648839717122891044241735807326833174694214274106004513239523359797503176050112679669755124543586673169890304624416032792511170640128707897061105910938235746262484252740510537596945435322423959491135133420029115745282272323936226032640036634559580419801772460738496068885938017105018012446493631758997767211382581091061092882180682715267479524940414697876617269467900837234929650463722818257037886851177557870514190627982150394313329398653120719231041865634721039739876261109864207460373838922291859542689416658997114443685859332147315043265779310822989217520988217977023163451214928802995163158544370533126711028056132440764097631622480090345762559021962911266943043904723876823752891499906449250065555095820815252393991854492349141514942587860053643480128616126095324428661674035361346842145405645590449453159673833656412674590961519157433942154653467686524389715692087696332319938054070456842889524343629649821940330664162340806174643534811815732187753299772567798342003276424806670520097516445147525305289191838262276591470764341553363710400915880850691985269409772504239410954508847287898510425999936016142091784001665533099049175112303407456343523451707657551876161390819952833396387085389888505589284664576260151513825883583185101764953499414116260885679755350312534171107693986729684424339612198804603450562952380315004509137062157721235075355250796237834152637275182585369406404338610580292243596551962320729907920966563608240230937519040079431788951686864441041663293210772905472906908663342669079895687603634473319947015142487569797091257163733666487784262097290765251198365971532009385989605021565402449527082088619060987889436637485941661992217455928315891777180822226860997548325730564035294495060780872222965946999677040044048880337938935418323661210865094755407814597881493604656865519545202049650748621224598102808274974213714637695832801065846860997110606289364766034612191968859337882270459758668327580851396960080111025090917400245609458172935509005317274352721254055596183161745324168421816365641263699488274414817574389753558161289491262961219942093549639739153386646175560026441540794481355594609710843077302360657460961023276520013365304273667946677379810587720297772994456619978281724080949601256362315539764362054690160657251587705366000779454360748928663386592494952883812511039777895019182267386798278102543789415797907518426387818919810848460572811569300192872080255076622672394381265991464257145567770174516967494504535518257135920200520807556538401837693655087278873610019187683315788053953434044954022023074878639222554678315309786187919156835146709634301785065004120498840055184243010598868476868713525312279507675371703329088952650333526490913874541661534125725307813147945846377184154519969459488125153372983957085839586471669810217457223059428179729402055438738288368985908109909511815214556283604235900398334667845607454609360545838675479562441588462754298707199679524968468976749490297654910886358030914126547825935442873643646847449424174925680705961190725105113633732742388420002669159475014866014220881666740509865903759030671482071423172632330964686864058139949561266796594875955691523763685977116517323573350624637188987338518117693287496390091688358662219149103708061346928570557455204095880584802012942967461039647055475676990820880965582549126972700708126219521706373466465104110340613772327207670105603834276286141576)
                  else
                    (26224013751532044804580574620374046624283157544298262230392265444085191546577827937494750512017825338312051514639548643425136178737403621991534733706895370071597155113066939056100945547376210506656470383741075986971380857857346259564849068388246063825582845554256200176687514725491363682525412814443151098803377931435719703552441084752342282293913170205382057549072131396648361328640, 6661726686531551475792773568850329673645404340126910935959733010792051105128671159034021652854790810880449892438821048171083357708099241282400772714121232373341530112574479114217826186999860540852833642032661455066946516277920558751553046426977335950675964421260451523539727009310727905509938392953150887751170152644202391305074422974157857946024038102184283899531010026526361394406770598632483992199910730158502202331428798717249416716308828021994568689945324988861000536263945444594742733802376784510216713976829281914257300202543094930325756298650759616921991357378354862878781034259687275445252275232223999482513868846669429213637837659606982818036545431573373469498955095657310580910979098999077373300767570524075981690297105311090693124220149519009624330547059316879486624947431696786951611035767620767065046226893917149912612515005902785946605619289904716476337769765577381308375964238032467121202104107427006417036056054060921111584477166432929595794973768127425292111960324268512846685587626449109834887384669607798223920896495285743485398034453493669803264193631032400426766331399955453707857532061917726178100925713141410860257360039034673305347746205898323560936693990387380697898274191602493440703571184874109075088049184074599743195997617714371417407091543775263767710808551013212790448651264472446657986241413517408966221504003964992337305073155061439429276516144818245326854893708148687411652330415259164270745321728344834575107903019683414425483879276297925523331863996962940082064011732674343566100318670479694166768668317476080962020655812104905007341714685262025196946603306494641012343497306105373655556606989071727279333226882406475855486500355462431011418494482422209284458382926339256062776548352523310663196894742762638450726180593709452908405494846303430458890009162206319156821722494817068876768769370063796207601712070651802380906952428405257474564469225260577909586748927293782678452523858371464318434394565765608290951872330368112977704625397540544283274832705052190664590109087590472137186789624813064584079803630086239419447776854393085787592308923947847465039183575546477889363899751796992790403257040512716479251478876150178172155394041540457597070411105580272974055002333864133984740684048126064491372667818932954449153643864511848371724863053725763840700271738889244866038090512664811819092045356296017449254385534144777489529068172971562526362059810209155855773615495571571274008807000826843304151330997635589931936883022631219977623023202242485869477866632513715874862043662272718805750698750538093518372247690590558772532555475777540515638339785024725388349090510195861483324727381263667532572747481427490241999147989588948529020285569871620684627399635178900202847017100016224281459188781007427111602498486103261054445542002855767789068461521834271523028860216693128707285353390444036327016735813531648623541891753752272396833396821229696533448417619962657004053120841165884312691957364789953308766974897417482268672557588770230898387545630594079141248623779609004934781899214981681619959015367489379467647193566533161476853951574077921876829939436280691159090548818438114393651930356961843810289827490163353765990452991787766600427254922160697469659482150177277074009382975434420549765936471438093515357303034901067788280254494577483897795038602292350893244446832999544512684909643576127364389562542646435826406826449335205727977442836453303748927879438861072015704084343251390782354388088454273128568816774265147951669232332868037355387276010444071732885210039803310676440060878653291333168311732648369721345592324457602367314678213391679153285906338769868984359141591866746475145587979047515371162001054751928326665550686131616266815003304874532403395180745174808079111924517179731666936739490798551102772771584684567981029789437)
          else
            if y<54 then
              if y<51 then
                if y<50 then
                  (11347546130212060750740754420422518232209094957152399405543753913198885467598975173368969910485164781971333114818653170908225438342973407743138169954084435251511713170217969120222004574764505479668139895687293562794591851401776652011959432674823776069064348958721826070905960605939310632302003918374495111002333500795125199084584929285212673302490204622509934491121876992, 1407748999489481820245394405629326053445641275902941902325491594025132331764717352592093529723964316318331889036906482698785718534723978223792255626767769438570470850137045444436986154545052836911157601509252001957449942198918406243497734332518821114103870002930065279764419600599918723535250468307647310172267367459930349650368248369703555538473362685632993926404853219531923883760308248332848135148114906541375316927009039174085380603425510927568091508838541528586338505638570750702847323929353772225028048940543187319064944621792907293731114256048600770195238337944752651789518914979291748420299710031670843925519862819145513948949713621337464659238995784897081642773158112586471695184214375158597150796543934609322288923781922807622758484870847296913034694441760185084984057487471066068715848821586088313457196686871998078231752359716468545172709664181819679146228121040599125683835421514024405328248013152225269958887679043937125638128881751306752720292136872456438154571284094892864664754578849439886423915785618314535290534429236700651084028327605122786687491191336965124563603256669900263022896923836508954849615364122403700828979722012002808224041610244385171706962428382913552683559224486876848002454422829862530057909250564653298707580297049292106505702228201981069021193788860467814891827959409378861018610465134903964497273201462131189437579909707156653353767212542954700394029391218266587313889754040811567647148756709743929976916480272979578055095915543706219819866398197547174363941304960749307546212197420759659396366004257256154857978120664979077253949763383019085063148306655816213451051877590469348130568257183178130457877500245994303884376906504956949167563660829679242145042788400146816839173162468010316945874770815917161879769117311961174156437782369162291678033486817121599459395687145355045244887568607198308114696694890057057684044062835729269579888735397046667794442135767199561157506957817213351369839749660755286178607676377962767809257665827293215755017630157130481741194858011536543877378320259464682334158509328313064505431026368056709921901192359321895711280250920530914385848773846195531799742916255295492261435781724011166248816771571742467467644883694132615574882439990672924544285874140562635780572479008770641181541777752354041750043695231886872313057453314128855854396016737480746552293415149588482520306449615324296048710665996227048065236640090595266107992130815879573918558650108412432391931406596383410364947781016801015298076631083280685084324485908475905588460083516357776112284857225044072036574811767813928333640576529191490696569195828518336507715381284475577666178662883741427561987593521936655886919636146924593342746193742698416819028248861574536387440992965555392981117272296592371098253178354891646331439862698161975621444651594645843048658207561095052615901231163855353710550087842792027030153940962533702022429310790047400741046538930208672992662019214558109754430069926890137460384702099063481221741208096170112270756901552962030673872579346658500211526901707486169528915850808536940165703222420017971016881161191557728146522911667271213333594087753540726678821150942379285827712912090091260202935273796560420259680299354640190067254511302922506347393398806525344406641966116411965580146119023485514545997479856468041549257434659585933335994038128072721626294534218384271751207770606269203361855418311775332463258957451492875631635911045440687040382697742985687291553525401369569611101732661140792692199902754535566200782475279761762910)
                else
                  (5422999686588585814579295989531184752727986702224193526673888672073034373980774638166955676627139744765709697794968184961929127280229010417721454224645177018438208198571958925645231934147905729427944032272869755266290397574270781908446667988817837870660052970945904439197233284876391015597958565090740447995909609116636906379575909293333641527396104556118016, 397008845575328792104847760824748570419481475846533791706223767979775592113446452342151826906556904928256466460468894275645764154286548965192610799788336943976242577520103132157830242135092568596086917925652672153980414535985884143091159518861277700143700035038108737544332818219755576687042510817061790757366560135478040928535584696179253314707686755316765519902150128247118041487641082836032105254040749961578621911362084900591703594601820699515930717785018102962914595068444009408909100954338486871750685301189102226837808391001346305018131255974318340906883797443004973979379029584386138261318465352352881106717159122159392974812606555261224553422255761540162524562124835366124380333386967731861426191338243278145457114280937830222066230180479999547230030922914394346696473325686561644912760637155385956899180464897737774044683210654794661985161777404064682596017164282255885300949963273622825601575877127157667705542830642616655949783638632899627901972703053698196498396640056856844242396979977472188897607918555564499991203226007118718911950802682439559453410142380841786373114974251976104123049560768616572511660708486862308298365266945360181586160894425033215567613096207020432310075174121415486258782420963285253159767810002981944210567291062816899718153673327053863719629538484161425770968890486378910245138700682381258315804454378117458748447717593065666115134996331122709290277330003025036951922692627039219382469140214187936339547546581780312621346232014886719013383408112285824960840626089555188590883253894682855566239603744183087528213704743925394180029670614504200809402001930571960446435398395418830768343491927748307716666903528558961764462416627261435470208551238577376551626543448049016159103739369770010694585020813552594790452436478067233825838316473817645592653505415621187577025933902964727837037490422658131478714105670697129235862994071358597659948813489381438826488641644734968576012291086486872816324044564866513200635367037193074804208974539237353189901412274096045673114899797196635514837230371985068428693601561859729757520942265023828110819149548029772318803119074732453415393551760137267365345474858769144356099619398145883545740148285216127892242185435105443105350868178137717462701076818298617334920274288116241057512362674151577790878393402253139323322926690149076358353111911949019282446397081288045293926833135756793910726341523181662010310129167075504163093619756738011706844756632471778258263332766909437820493242108768141587768484199973221059847190345304348539584039228194680007657219672319815138975632085088452170115759713461745306921550119615711134669242667095225565542115412408859829763071749601826493382027239423327336529605773085402762772149375809643590143538438015003977510215620668870203457430341738738062897386099874230574830021575778221041213147104889893365738424628530437184620813975036105692171115290983286685046344589039422605127954616174735351807181444473347588989194750181330914163052043646035992645663811657227014312669248778914785139684414031999296712617121318377807221285287015256115899012390277511887594129256376223622337115449447654030671087144666878661235521759354414249369738798120273212772785163523125885868978756236158225565282444637243938120284788353104795977946815434618832765141788807255449841909801677188658899732871381137361162303133681339210427619125689932870670993014362823656685001910419768563600946086287349453277569401520802)
              else
                if y<52 then
                  (2167401620623232462484589621717502675259189541379795798828796387553381098863447694583422535737370434944993045613689595118487627088631837247506799060290064803666619269416234966300477318295742264054116864943544728519962301389025009716001583999935838770376718277656893282608169972110335238719657517853167997557026094583302518942736896062893949386752, 56678887120596162349389190297076491514107356214185533667455999697818421317877915678442153550714621595626232377687708677501970830716132278482393365051826167735679587636852193458668973550309561901049726646853969482690080106401138814105455653728080635815623932362644905039970322837598840248153776404147330307510151819301132024068788606104440752964884874225449515970989651814033873636431082783890299503146687527976144688921801301240689808505825585435657513236527721805799434365140532147452191811725596956904351498690884105939728525500181328342427644087056145597307642326554933360059179215620385019185598936992810076264680955033734295463376962746406336018909737406088140235427681848735642825551848096347081958481825391728625365154589236331691608547971147123223069620556059480240521993579661034086882771097174331523232212865564705403304325210206253517523804482263897371796060239185329935736811573589935121598575518516203806461157996677723296224608812782075293247627619309445114023342150335769646107513903020357039801498745719504208522325002273437724907009877989426185249796151697329604268542175637424425151509127830344579273457646575443891343422782196425890821008499047420751196176154320498884963047921877630112545072221529967301268337786557125186696960946455135221090330837994047224520199575415701766185394583735183847062683400247208246074226587266702229382611599424667126402795939210862261179269912796958691276319976812084424156528054339989960027794434633804017005283207539347569445999982552053426518420986783281291563122734171225152953140986830360183304021145586525018915617144399383798153028944637236799843428493008238183691105989609402685324544361581555042129110815407824663621123225047748843003813745542290993120927523681816604049065655045278331486323854708361405955274279398819808250909873855732417529258084473791897490841672734626959120575118387347198523590900138688887685176220085124604674165566281171454269666506698139295265837960700348225285525471514286699971557706131993388115217092603093438313488939233571619680849877188103394106991488267050369964957045354226727466698025208175974376354285853891506058780254169808973376117887240858172051817209265160385281032795985470660466504246341606343297010445649015178521517024421878633846273386678412610747282177283329703530607926668895185933654916732005579600703789820547179895238609000639007214305523576032864863953355332201094733212780533706369908562771084469644496872791421642571733426392874532009198179348443221690600178057438542838082391744041600833028782925956013578168794862416626086195746342099524656538159583863838250669331910297278494473837666376447268156937011079979860689697361813001488918993121584989464519467322239332462948599575101557108756842354696709584684166019546542258362433258354803184028647187635856531851298827283304621985202984576974733331430648174226825896510738187758967554405885569086341539821409527128596526601154503256100172238751823989457859517561234975368647466790159863461636177341627187005352592209877490266307452982532258298231416652597639099170940619823946759896200200224252258017784743658966809261082947344800716749770929206249281704626237892948577641554519215943586)
                else
                  if y<53 then
                    (1039527669697707114633838806266655836147077993202983264699036719605433264419275333397239468694359036603731268385766946171603460535828377737504344370792413423485027899640245485277232622057061721029604215103793183242128868949108400574840972101733277717562213727274592428092807181567613813022300575820008864697500842429358417186180300800, 6197694959552779685125692131765087047722788292982291236333624800748493900118598158330197386566745902356600425976917464850632410731378021244016929022153954976682394535692725307640739058232545687570706777908349295133200708671931471207822887261460107328948071318804183369834883686919194391344552668489594466592682407683115551574583309580390099460009975351230414627712951511326586611444661186900143435330428775826484891790143719494849802327412225726066434466211493229017147184012582302306760944211952230506542434852094356845197179250942583413262680021155691381242123100951212182733669467434526268929996812508854846225134709620221619974778485251381858700313489777453149805699667667967040493292754612523839349454033483358104273849621755153391449299620591359694339363315465723362283945545895268478776381534041881661961240389005303919718125694569778171900083946476300974688000802707196320109944465387145232272596042508054539258387911088778264553519274974313336000671271378775280680436452369568025374893116748589425771639360150815401214036976415923674847290415919093149560579373966338226410071461099228247552375202104160263659593343543827421752079869746971196000272223978113916892786238024706052859392570946152399377674919327035049364391235283462534880253789581489289356974789933933683260339943497744011309029063266786558843740529873368762165539158867396129948004632287738745877615304894265836016871304289623408189788252381746529258592381620843714861111164999742274574197796612844989093667316542982640901663975115018577268161585745743723798601028092131834688732436149568336750304150742588335130450328381269379415650349672678752653723038887220020296829141108180960109918978103384823574467470053560141411339013714173410654055587711648682709277840500405156869555980370820783893317223690724267300725579496285065779354895377605499531480464380291735365009483916751208373595930011652338797148113907513925066389802698857959603784696579525401169623199044525270731215218927887201676568116703695013969790543930736425643039906136398113939457467308833378056597063074832084158022951615957648953688947278366548982933940381547523985623065653754115732773559501264661696920766692207652330859021888297381719215762044684482804414143815798981073002807165687705596616342451458961555024236479758182003075855586297111180981743465687350928214979788651336746315025779372889410844476411914594486724801664664347161363359858415778821223712405837553723097251305508404123839296735965272438499745294910951881894579693157238723418823489096248659659357730172175401911611062922716513001683914997406339236621556938611540091355463394572019363570567359418733842802666960732151037018539868687635533994771563081633759075341943566755051610109356482976217343643894160218085876704043946337252969718697921995817741111621187897791195515074889093206963020303631816280265269536700059261732938473217958794538711394826227346524700223014012423019625335523120457272483742566424172944672559886458865637976632538185564370731887250231505882640515831175909768563197693969398346167176443850798566670349631329235)
                  else
                    (435661541335259938464195718655034674829659582790543112015189486134627890494501316834159573184105054973595333861646094165168845842062857992255595973498538451604881007751005571242255650501198462696658464162566477433755306762956453140822451351330519021071423610312539553409012199760063801966539147940822130803748939944427520, 1671699954466654735146525878578626328183190130280897954170039155804148280752327412231957177913810529832822089448220839110467921515906384823535304155957815623533325090856176335101645373493385625291224229181629763771041428427030925027419926792444542306647655460690078864923692249317208909599894453455412052304654211697524585607160438811143295616548787959285043509932260450902523432370425152715344742349773926464657896643803391965116172455800768242488794101244139283507624207113564246086601282622157733171203799547615554548198055247712730296400124446495763380653676814924065791109964423204819414148218141282998754832829549892060177816399996494147778894309682201379400914288183745132561283579299096774187098988536471121911764280477080886519547278360221026022814576086727786898917448955321733215057959756818302907173768452749593514070166147977794778715831907478887234765938648175212016102426277880557103588874043199376835106388410942656381687731758868137356601080780335835922497805458651225537551396699460070719657260472396457689347389505333755881020039199197115722381668197057609258801438525466164308180356983363593432960334018615561092130056097416489017019650820892121155553630336425993890349170352643858124500653928080415452667697163168983564353616933551976747326814033689451650102599661805026556596440957621092419928633988552471184044021553113398172731646104058539615449316413102143005426565322452457030021902850250041135794793042708932299292622634788995842062844254921550355583316234233888723314482771200191879322002375201060641585131658074207575435862115851502500250027327078690132390182013353180628072866804583180426380889592637728338727107209176758200799798774442323246897551443007819539728841704817417676776474927847671476935187316783023694973370797352792548170102272541394787352083771533488060440999023733574316640517069185131359947410030404550770658004086192273397980930363311839286422910106172233809188943779880239995037016274236804539947293612167348116660093502373737070030636984293503641649092382370183368951499500496863760102021891162826490981776493322091946903302317249603520060668594249330486512920572024961345912208281245086111761822382515460897559632712221028644099305822725994054594999387653064012065948150145966117305268811592375480691587556235915906529639609148788509393616879528558434406191021561678525768022725547418562723015376569041831356493025796435133921963882049911380665632006491532739069066069428925052167147059035076546263972204336145426834516914411602083911411080256516425913949678088058987996653216153123256193493762603626615558210430421300158179902448225374776856571732647481394974558111292365452697771820326418579959116902396726643375096786716520167580481075823867993469416838726405400250636543306842590184185907594558306459463093932244659825588651750384311289531839781137)
            else
              if y<56 then
                if y<55 then
                  (198115974619067459622534794094937769105337022532713383081061462457236548085615666785272310799651289139782804031859853740278516197234533577118366491993854904913976448008713636085972488375836655728865723756360504564288179621303589466277432460135521058718580025181138596613310583883770808462185602659080208252928, 491603440045910103902354740579636213254021484013526922427487374665834167847152130826524521061580785617340741933921694256967628441587928616678877644751586795024393101914512771135765145266625492696848426514123917885000063571016143169499308710986229281292800980582462298896501607839550624482301478424989014845208035299848390458688608408495675969702495373957458546332529586614363675951452003342327471496091355666512054266116250136112078800520179126602202667673707247520633693230413385512380652257839540169371420244428408929154157677997869758984556194486631613019302402697879584015977157676748345095315526646509786146731837385676305048221238680098957008592139523794120782379467808054995627512844220019871141200831958154493917617496959968821985131133952084156943817438156912878579806938904095359784370895044256993089152636715084539630383110169269199410883501323842180618770255708947978056502675115214851336069187889443627391883359429663572916510309203846292130091149977546456100354151175941349834404394143083617515669084611627455238026707050407523618807512751177189925473557822008231146404433228176873250692155366496132037715838732629658676202175931592699745904769578048922221224139504436057111035298234143895588694583683870519261855339668228424184388986394994815318618718416315405447352446941525807565292159198338910816347149960801339624494439061879790243840756096811882415048470527017330362410200924995340899968603722538696383327562057981503242260808593616752022279326659035556574472497104871894781085631009153966791315172561690341886515884925935966882516322700498828427351592954730385825625310329226531362188135339811788708011281627157637280803828283814377309582906276982352296239952716757797998017540289703166123752665599609718269026502858407876454147681273326420952835218084980211458458954471119943728364924442106121676018449645550930142125101696560208223063473510204682516695206487746209432348159854807582042653443980664913984355880747617888131859384649071279912002084908169219049892318266391159837349259583323668800493291845064948375355299671284105969759509585315829103351333668361326728722571898855619667817745476948737354226305113464931556644627548803276026678356135294474460336090372883419671433890865984855253693028597592216006506195603066665961135398588859883572992100646313243620565158221652242674162733998758549673409038800663072802503444443957052995780288428813941106172747676805192680265507711505155685917888024365590052590770032836795446918341723288169123256631232038446806740534364331118575920071094136117704591418789475591402860887584136607927527649870674176308462919099304719295679920975497533975545872950263086700425950849079820292692398055216740719787433308551533672866989413019638098997526437188092425)
                else
                  (95162163568489257835024895469912344789534334147860819234062313690241496897312072888867816581372492531455947047625259659103740337689818492127984075067942269834815621372191643792444646009649385768687586920702446758203138316582957123021829370010428949369235629034350711620316077223718122126213316608, 491666013503339104395635944135246673554407956284221270144280989538158860016227818668607035752927042942179092934011568244710909979898849737363807360856537566493509272190054034014396048642217719895208335110730029403573616335570146420501596276999361222840356674281893162520207254622342279782963317721902966870712505653558622253374883770179786359022355015424219803793285354603372914482590246410511347305895988609234191575946309424107236068613343206147071121144492538285765144815445971727273676058007920986880220347039729555452314701422369864156965855359939571781418295484647202618699182233330862999505345879641816698373943562566074177202736796168298659363999719678398177412767717992956693319570642017377593573276629352932292338837650030376255209191084313877893287498255242575397084259194125859700145985641451499932571699223786338376094042231874641794034165196427019574230531075674690429352033936509590290993762439539479511082469254407385778202984520608223112774250314674430723440984917855590256471278896314698092191539397236689271476145634733224786578683232504658465457339538242355116523352688016118624627621665021841461124222216718738592739098331176706114115664678992017830056585099435446062401338714702824554986841796648005539564320942050323230117969719848973798114250913980941888914678252826617567689215273410434805554449797771104047748776304794828340364815211099283910291596688917373055806393164236308594851942442073599839691456908817660712628614296884316803250592903404512658004261004217662523936007380920166389222912871708158842470759711387817730887636307927530285270377044371451817643572180062947279782156241575983557535277412415152510154987874951180535060806724783438443094344205379564077498040871040153123363407200255811213749528190840391052834219710462219803132537047272302608923091682611455650732434103789987002748567290937999351783154517723883377662929545790192951334735883649086595400691450658254353876600018709475356799841809276429514446813612765439418870815201846150955522430324888523247934980479988700955843909566584870894526050426967989452068098166663384777407158235559445090432515181416235681187803424008123715876167614934257642121079529471911531222396235208422483897185692201377286186334442524885727048562943929558100635169328245698514511464505718879062473168295958104677542496909715707532619288370638503632759514317399681306717604947431360494587124446900341926491199255305759519096056761607123983027029983631499901321368755947993145103920734309410549197)
              else
                if y<57 then
                  (43274743995379673247383680470282417397876273721522888635132984796064473785857232611047460612770470326170125302618354888356709753176372064029109141051426787885698714236126608455291343933795902289520929069351420126568639602773360748711858814965284546917007153035796791759842146945073152, 133376760819220997748457057896677775409330115798711195554002719186539328015207903000014704143139917072715449820103104822161848670243359304847610456223390619244172377440182033187905154886208915257628246292605648614950473134364428438751118917492625104031897258587072605999614877128763532618657013966882548417703498604033859024853411438736196202869650227907346233096731533737747469517743963922880403410877276919936054330397971504846423025945507690860992606672095663625923028830337412036996699423347667796673378412386744237398674982975825183918711959978224654558889982015453973878895680327655829948780173823085450800519118216937322552739426032388213126087050867046339540689951831017186162982091036671849137510125467769649675716651456303109478876511254840835009800084554106877518493661804464423694046680099638828180759199893716890237868091739533524089605107594138153560625474691524371713749637021839347654824717621335861427052963984267777832980239152149649956208481613167660302411211271010607951453005204260727914407183953420787194997967077601069486650829725166652887726470450813425772818250277822699758257457145245665268952178868809415246701243391690447202480124957071737532570507772041403367859816830227137732262364993691387539656884557109763713407863808276927082237583386009582113895774559530207432725466773328637221744213683480777654112901059922924333858110383138679824686564248062424220854691969672855108966361234092944967715271606005308356282025752621292050027877283345129455440152489441011223586682453355021967464697823556628132197477253400971796591694217968001229436039266492635324986001675093092624604154420128386593695706215641650071515550851291380156886259979186794238729423625686479294648027380262993030283534790121843813264489492848114017326958053980721923716343750789946990452527833251091927906350764066132208503248285842052525201780672926349507030418376919708131382328951277553861611577733430186830768574150553425573702747499379255196736259107320062211582651941086977116316769800496375500867242021428509914013084571004375591860000372223586423334815556812673490949508384282078334676543223553370008509538259231661871971301462943489521587320129386307307341833287236451840502854639875672702560956005376791508870382069788618341279300455368735987903856660003825915377893543180499293084315210401071835602764688748415325079424072054808003038818998781365548111368950694423129982167332168676295471845)
                else
                  if y<58 then
                    (16501057421069927726464197342338815214110590876826449659659430605488405985938206952942420312320940284643144789424363047123023077319829486861812635018309780247342981882928738355631933806209104685945278849566428490244431158001415674068848978661520075656065075502326842195968, 56439392011706114598943512294044655314380457552834998642854820532799594673829016230310117899379486783293228602592241628938585166537945180724259631197003118801170682042673388331988709517578887754919407034054843512229443021077729591377323375269759119546833936289234834653299438926213343053832431939687230290538989678921608414691034072074037742675493515549612089746714000917659534081913389652433097909071584569450602783837282964711990721149586553879492129648240293967801982477677133429793010516263035607262147966232558102323068926850413746703631143845250883488913081213850167846749854683922384217786789643239269425719865061338421122776291726248096306839903015108479118266663989215395885360632764157162740351773594626806323323115732947520318279042649287900932867960214446532763963497795164763738667227837426224880617194048701741876713487062670069984550463886898840295666350338538678457858534114285358109259012234660813187018093922667648568930737045900888256659093374580011075973791530552097611682518847259509459495819992962825276346663215640541378160784730540304208935037999643906762139974526324658922128728770436126030020774853188338986850849493891961753011939255604902263608331808016258308342027226142450129186537945872040515773439683851919022925311658698216082314624250670611297039281092936008178276240218258388641920555226593824967829872299591882948849962065891445772682926466050378673884394875901038927593988565038932214341690200126516214512348969052993362059258373724169289292613891835295644532955284901224118570916802404857897483335208001733799987934383967426364381516343992844700140410871842007439783038381378374736906318108892645439960842386235885249092824176046452820380264770428858571005404602627188818078447906022923420009345289698504284475098113856853379035694363208005567716506541852141598401637543807857034818359069274378978454602502025665348985333777943412859183373023034620534618088106137112482443089034196519210436908953419980243800354655814477037698837422611146358035640358806092633862786146636004065432407193776308002357647714271835068207983506299282467834025535920943469818104582251897073760629947515801713477594396333221457876353)
                  else
                    (8224534221411238402469115445116255051632218302815865993190281409795541497379637370024997663225823923597498679169642093126706290024355448779575477840826133496039484716369734373764696822435993435726859240594008427443090161052813185853020391598203993303279599616, 103984917113632816650446403616326614162737875426855802133147153288625557211355698665669599524532008826147415508887855483150486697169916343018737334156441177231362059753348833371287742830268998233677839998769703511754658150563068423964497443926177018856224238993114540554355837685418794761170452997563442123459692924805548737312473360207788636102367949580382028922928179799905165690147461498749656220591428769699093846782202438612549140135979336693673729893761627641586315991127902897124218752772553171873711630681480995692408158040143150587434819126188819323224107299169451987577155519724413308568650122914332851000903469511147586860127499977318962391148316986019900793422458128228586650904061766119989651059875136926710129766203174413562344460644366714343902536309148421785059620629348071863967035985275438814525171304500340412882740936103975029173587191271896996614080415772838755895449228629175258274426107459920570691173535053786655061310287773906500433126818606748911671279287696944329943074189884340954798684872554311595027275735488232652878480359083141700260619852447933861857755668328977691406988999313676385337713902598838676236902960437865637085346332039960627319241446303984056448050758861809224127979378880043724044367039544765633557616078287873836621164131723466123501915680243236868738899677052298130959215472787724081753668546670105515344050156664374655521191893870356408241026023486874044334978934828480875936581356920348433538301581998271648082403478934368792849498996410269374818582884836736744083663625357521625816470569096735609043070008973016655374220935426833196396379347939686678258361249366156630954895888956539143185244461803552479820629450663969771738370315966447103495711739671309565477153813114417814166211260598269863206663344147341335521740600524382907661082244571440153874984488488125801992696419112272612994414233605254991577478168215988246905328409857141337110514049895415562406522409773488331825235711715851990612927996007827572327095962716562358542344839593818040876941593528461932623654517629097371036829545422446080627664319417442017813323891918390705)
        else
          if y<69 then
            if y<64 then
              if y<61 then
                if y<60 then
                  (3738378760165155252997363908827939492910787092848755028128402657216344412726644658124871282100229234120241523060815890665448412432054481844386533272906664415861726545586616583225663251248162825820789387083796383825767582054325280516774545878417408, 407590745091157948837427596368365225182946291155842038460158015921202531802662130319163922557963327024739230569952148539489021680432785042015427054774931189614991965093221699567772150695301965147020200558198946206712132329910311661573885347045303071754721718792375674869186664870586917205027733965234239164674600077216860829866327507629493230341239319236196693037676081570894640177593957442667992067861955852645920695067347039017469935303232261958767880742814665206152128443716871595660571140203907127605897664628875158723437390933895554039290706030908206025879298449512768090752487010321373848050774074028170885587738053634705722765618144380747154777702872300921169525367061946208575398178070780920312965219023456676582515649119085178476621589858749512412658603191898392902964314592365757394410365477866763345143041393631411433371192354361154850909101985133243175855573219409034009965109574460692116195621564671096270964508483999418669595275299931568579082028395032244341107823160081805053028763274818271592916111760264644841404368194981542647291663336025872287705021377151969004424141059346304412805964127584999344732008356350055787713995409957217227098725228631856642948084035113757775576174610168285402307832796631243704246810835046762154474957132066296044743687238472200535594065589618086655926297391562630867007599298526061504298194027597913838862298804128958003663910893335322242584754095461112521974087548708293402500971948754222595629709131079943351442940131199692402204374267192812803355846874908143191248292957882854456916332936457825707297275598113773123845209520829561091577854050427489237881567586704675454509587597150729342160709506853582622362091585312697911660999177306317418048859145489876020120172549786172628654118144361742161873541992948501675656827004092959475230040346012785214897814042194169848779645517264)
                else
                  (1600656679705922648632621092855126112267249243649257147961215033494766169761914607304206428148222399484648936613035697492026628517137670512223688447272588560025040152356921844618103191532994429026866608495694998168176058399814878887936, 1136620662577404247421394928923714163199113147060214669188522722269603458626121501784883477184925869528124868302438475659743368580003462157200209950559534867885117142772981681874162790231390528007508037606017568636472615461144738685427422794505342984352995964868215646758703907071858475749058568665041097381133655855275102728020730409151813278315720647113438055612813770976241044390661291627555210335052450190933306242424247636715959123941318520232896183365758777046275139993507119938896536734703577640835278309541321012832185798597997171058805815369440084830909289135228070062332129380056056316024916031366413350411638083122457576019101697080292620769978227627675141176229310256621935548351842283072654170118757156607851121174232795497016216570871441634632125829558656503196062410933474995938420022152756459313587811749512171439487893877278222495335060846587981598392874523162588297904881871867340479761746328863921671215867745299413835027765883668610855000781748428041704999972967971027718408249761117870604059752159592089597135065869945076365305943087731023453461311605935707106212450834993333007339524081285027311722727439764348290646796766456005570926814689360426923047915302694356636469704377786031703117788516321644149658059073749428773583190281949993119891948603769934269452879834147259761730025313916790246536502013328260024214018024706424692318951618457908474381099110797439607557146123670321106254292774692886878255775639696473753653192836959037492582045705864803090121584532829942195020507903042524759752482481005506848498408078421858094462002629895983637610628711779661708289370674610759378802113406363554055927422710317534789346559435319909173628606986185634782350804299483466757493380261825628254326881594386081689514517440512307216028993992520149886581543449929815857189225605)
              else
                if y<62 then
                  (727541554889292752410612107386508632319229367494448413573205204326148611556361598453983304697741169706392801413409912066288838703002398874555276854821692233167394701676190924255955591932593541085210272845197984289646444544, 3033033628393607733434986076350068273280609766934021956861615006883055045274460276036196628003430945912336628270914741715665871467685283914137834808779239988723450396729609284565820303144220260226187176082109229250514532982519568158629353606476994074970186897853401139966689649617609632559675735320547720640672504007729326333370151750338748938081858302710806560620003601837778369662980220002269624325929211588861113444822310500329054339641905495420332048736818177632762473881082898849737632947313613746264928195232945563185340411008204041618505154093045902656276907105412053769472224943029717772731440728714380874191126178400890330993654322763504272232942998820137018127794117352180563218244615749982399975247090346398355753187343678550491849645823615714650477223473531593187556506417357431712174668820001504849386661094744345103884644881486002315838912688349970996454669690239190294902106526985884307541984877864135942429934961647870004193629773553135544976271026385642109732343829685931179007859798044198649989922869761783396039477841312844134072386020301689245203059805717408177485915102538996209154011856983677524819895818297678429142619652175297992147305188420381214973180332216514493072973831617865542995543130977313934776847561482986222025209218636220751440307663453065821211916681941650036839465916326601363341539703536889367152745167984435930422032873489101980532688907464947510914944231012434607095502205300274355731770942199437506675703650979419616110414096401713866147990776051946628890158484277674156712184066166886764733693948724483695412827397184)
                else
                  if y<63 then
                    (330847614326606664452299910064921783239859682724837482804287300711515151195132986478410743750677512399308900028127380926175658913841663644289612017607842626011470960996047693437387131361909213870573149437952000, 9996869500451108151760647497340238716654564279942820959109892728420109286972023327889255470298076776967042313475852098693993069189834232240760394640528172955654699862723004473587339520249110148825998850323911964772420561135744374523957233873249187506898898332726483277290217382047498312226746502089944528604486386106666393178565756314660155820633422827742360627280006700923090606523185487005904450585356724622374464994820993294250047981254198386048459414447964910900675902044567817237420505644530051818518192849206387313137716978877167342529230062137548631472762644445235662437179900332945541302939049526394553477544681651558718363334812286811514325080239079300167667298475585918671810284207757372251078275645605436993901524881448314943003071752108107463890039985711181641571878388976313643200709905528742390381673760942598912897675490491245594695372447503740251836912337577557064101340310922587166346551328218147931675690078900828394914943577749807103304646558679470480328856501516014880810953528016541533815108465297224114017627387494287798954839908753187506888114329416953366933681655779594255167898419116653892049391209692794922334731173403294209409390216046802396233218897381637794189592657978221786206072572097807455726097532474977278938929522490922960409261018314974269459002183583582383561214491102196272647134881814522259965910117627230607500371817785612278849309500161899548730406241061648183814844776849494381803169490264388217088093476848243355036392076679545943848236581899018554427710412195621314805240004501928169828286973997472003)
                  else
                    (141035234275149832852744637042816053301629782317297766239203688748970169253931819400620315338301520154455002590672554526240371575973716638808383367925768892234176755452504855748080340021843787513856, 139351893236491135749719828905682178858536528539015471381224184030540895556625947534933709228870783350950596069224261458545648504373170780515744887541459404073997435510995431098913991854449457968372668052228513282675491983122027284295676466416682532114127469372869086196565352438735879971982279981680533744912478570219186937649229709974123039287282523962506749040209936518569703944433792053100098652712224223150135697933267034184175436123583775401459458778406943364713769622095664063733386683429574500637823077883484995247494145696458614685914242221443223177716352869463134818636789801520721811928604273134984797994623317482338785349760639033868610473405360878218254594808841365786421020760477666046088478152221763216108512852377372350724589251157791243306254686704767307717003565510981864833212189442947669729617496425439652710905388430000255570597937955343306940876268946066963120744549024852435075050015996285471326963034401650666018106537550884108502946773568327685122933635317728299495777078364234043014060995125778170856431907692801752876450921081950666258254246827579395647730498883673094498406581398862880031793972507704288678284926953342741126861574397289990173775390629869085923876961718809185840167777704318166426011384918350697558893233103396658424112403156287642479489100429817595718187165177647656891199025444576872159053)
            else
              if y<66 then
                if y<65 then
                  (59886307373439496958819074812240398516815251443086722780513592727617565000017640429090695852185987223329701913025879418317948123040477437739284221070810510830442652545151163770493861888, 170476187430011387059668696594812573628612664280640807222977915166051554942500921478246339441210796598285769087893363945123358231789780698434017548387264376841064905137358741839586731844263009527713501940638208442676962211145412504727747386605845905963332338556328164271114011280997364412684828894525090211634999563961604505040483616298492434595789010684795476695685031967719244693119792069235028975980318381919307825134342567110849580335113951704024177535232331837906540458776816049278263249791134462485900635128644828415257354121435124248477202837632345372441186917066835113023899190255274775012243361441978370737298974960471403177919719145238200904341600353836238813878042377299802263378163240871480437452821373105226939144917394592288310274313070909747625291551678933016965601709319634913059708035365786956573949936473496510536271576825931721290363778603568632545352499638764949438340262157708092831709076631962915968341808605438175083657377331681266948872374587801429951054388845815567749322663368571179331108950653964614139833141738568868226306835732904695536146301318088857034091821086089925203714135801638311025875256481752663995280796043254811201569064678431284695368687881839732136593540781088252199551773084946461035889616427752560715544943843407491620749357292654136041747388279)
                else
                  (27218051138326985427543759792082925034237743811991413590659035732441024650823093055732770722656195803961159871856787485558409925287722395173499827333173468151863385962053632, 2823031487174004720846661301141571427091001930390622614105257608781599305989455143878819389763199327732142935309658567173429448725006963564172880788382872920316844529763622507714732010255633336306997230259410297262322035194804200790600370044778082645008701866945935645013159609895682274233442779243279973615119664530671875254729345371626365450865100204522846027079106132196537236523339493748358602940291520373464690041257475942221750475138692202299876269195361695738719808200552615831993553483704083666710805808838285715314287870542025356279227138809588789246609880648877012931118766013427491221626058756502577322535499945651535125773570458084343791777349439477922361056283118735769879636523526455716527770946292268353724517570032382486583080912963407538077742415894780011128724985909346005906456845116636655464333570064355492296591948722617495926786944001083912905926108231067808693751672156569101777536774711365547260117491067124877559925481504765742051470381697872388754001480854256227519304522220898261214718754182552632330689625081363984846444501676022043919665219312054057136732606789325619979591516715859554986582790384)
              else
                if y<67 then
                  (11052434890448911057169834716071227587847007960434460336026985612370928274942219801804371519144041483447049873973797463992922952648393727991287260234096412590080, 126287727907944631781763796875164532001383750666940918905316514282578090985577744035963565848178463364430716904204808426054953730565377410252211185699072015604970429465867139159483001309735367704464657388114449230958715245477260760258823309291463686437107985667876084098637530048296055729916701710732394708659198967627958936011724338559412502409487232473557673842375586084055749004121322855311545117437195842803651148867964648983224232859678569557919255594366589775366525510112201264363127405109994300703058063117262362127069345229605655335660720916850589412994800488566368097740319242852417617102392553157163834300316127162032196393408054978323629850621863129718758194440672984965631403838281044842286949892108907494537665283685251433130157576438279517475815275840867367595525530224834457566407375019844473573937891477132386721773097817084850527661141483460554261895650777710681550446179789502794447612013541927882675153931190340219128873936241484165414139323348198146791680657699384238014021267564245123743242494383644194255040426726620929509003336081872230727791972)
                else
                  if y<68 then
                    (5225858534651194940355983628766690734815769834538138979111209280775442031950171209457401445243591326057477232698500052953991420450443776325972656128, 625706359080260873434956494000434339876778592986262531504232827269367648117899993320855651144474195313446670083361323418900342688342761839187756934655435406913634118816168332829026746706550582907557976921339813674666384020728286547195605734056872917215308787840263577255533056549926134754298094408997057870867583404780446772940807937010765786186959383918922269666853635246355938804572218885277056671203422897382705202011959784796251883242482089425258042720628596480672852912451380887226982300450723932751228539690251806989348962228247239273972702925652137857546657712391939717720551226468121145055708248742843667680575699855537814508542686047413584693469910751851205936869815983603178298809908743511308530130677493211109309141093480735478027886985921870513849337922126076576247218017538703101002234130183424278780810154971184852359702932764483965817697313530192188081259096500097059445115493340652800571236363)
                  else
                    (2102462062229043652627211501989057090473712305873647106947506423614978751677324703195275962140796531578628448651196096406485992910815232, 1155768447646314787757406287263850334308902747080016808494025549583352697348906034152660278579436690034668489728954556258342794875135223091848000738320029135091903055545676503785585069754680258278063085886030740408697246345088212583131775319211974168301612821879212380263095625397448873790132275530032886999782827446216447078120016070495521134590034371034002718788815322619158144779501575191326552956316084679912724362906894190433339808614378305938101868912923379307952653408393719967041364635787093705175169776925193214513355764454695231056264065305811902632521750435879426117419398557924702879209681534432906277485910961054287765783420516188453940514125518378817055707094409277764275184460526423621665809920410212056958125859616666155059194816213144553251562664447171993666687176161355508076976532281548897732762175534323990846105064716901050263800152560)
          else
            if y<74 then
              if y<71 then
                if y<70 then
                  (914127807281939285484386554770788853776344480230827299688939064231307765312510729646293601986998801130726083415611644510208, 5139811520757093186425531035734357817209011978089613747196686069103070028934506111962043110984055743346100298136871362307100549692067733135084262877110567636815277550907833755802183268518859562096129238794317044762800337579502418544509839574187988105484793466141919877938549360248800228347754248562655696908294184600610257480755134295532583404643967447368373483598600210300102100356993235044905684466781036857555420856423116131980255988236992886221486074397110169597762771322171525006549268404290833355280004654806032523540915392987465941442824641671269601677756322759899448736280419263512636257665230090222638380204813144426456509954890612757561335075117337318043847495546809615733569130689307703955482171175041574661)
                else
                  (396615469327051117462281166057773467857181490125656525282818700596909051445777434822200026285989360237147389952, 23570482010737885438907452486653553899898916639431932227470871643590330227585219692755079385165056646018667910276374605725404706142147387665852516773452683982608906479415104468287334312102391778696717598353938768480167595318331667218689292514872789102226538164158957987633392668813999217141722352245511078359202099254064371020184842267143022363521355644079554395643036581848490601727525423107718413046535066191289973139653782010247880872700994080540302740983374045621916775362156736235669401406980474426910474238564239303217447694996399844034526556365402980553947646538668073509433392245936341280074136108206134501955672338915880349007752996993689184359134537022417)
              else
                if y<72 then
                  (163138454722237813089912539489998283511091311595732418848451029548215141878679738565661659440283648, 17711487015794583445096168302473721706892269131287659992466233291023489205256163431547584811090345824672086168284896429424079157780819784420760024819744076320267692402245198318605470369330615332845447543982410234392156267676761380195309364827573552986451040403850915573702131329392475931875977271319940715083493440257433278729490826376315666699172176247263874943575866590758746419528903364422814476373331692466274254724813703316789023614878569436709733594118494392010854720470086143803227835027463039684281268964486634522443094122125178566844542744111)
                else
                  if y<73 then
                    (54699456867756772779783232758439676871465906323700502006042470572912567210840569282560, 4981617374289174700765413629861052879022962166925426557459450164837516346347478530199832063678803594300129953287720975896009642155179030353355014023470057789966096665584884447924834970963847252102021717317729039251555392097862821665808192740144632416888640304524442818083741481504291289112743476789562433372025968319546433319864020470441226210065877945389538505373455523288131759589181978213836249717459607892183191414666232690411588091615261350330803908156752252464531587591292492)
                  else
                    (30147380778520479257004102121158941954429166587774066038976696649329344512, 338730013310198599947402407559816952478464527050395928366572704144959503228639167747126541164464235488567128331986353040059902649330028341148042430645422557012572056093157978453418341485588468872770850339508223698780300805047389727886901210315630793850157474997617005520918114150350832729612447848061632838349988412483648036524424025766898379430542262818833488260253364878037627100643645557)
            else
              if y<76 then
                if y<75 then
                  (10483025040523954489164502377261555691574714514601009125785600, 5666098224111591149455104870272961143893417874553969566705515105874755458939719231747298114081649649275946196857623864676159621587627953011250150190919934342094258244234702259974125097460687577949044064996841516395406747573348225876947782157271702721313052990791195801749940194389399636061992039317539074466525550100272190916)
                else
                  (4030670841303823389301389740340155143506537807872, 147264614188372122829556781681192206718632454507362326349908056913791883177631510158890883033469292039917429678849615667066636239077836788672787858676420815094282390910093328799543806189073784796067619256259317761498825569788197719)
              else
                if y<77 then
                  (1664190407711897931049454567131512832, 30216747555721072207663648309530454991255373733160432729714242952938256357032024672914731344892098268589943287927603451039213100631495815768941394976260858018247633288520273157933)
                else
                  if y<78 then
                    (26085247064951029760, 9228790951394025130513033466190608353189425560502173414915928127408706643135638468391157891196622026819992760)
                  else
                    (65536, 1)
    let codeAt (y x : ℕ) : ℕ := (packet y).1 >>> (41*x)
    let pos (y x : ℕ) : ℕ := codeAt y x % 65536
    let zw (y x : ℕ) : ℕ := (codeAt y x >>> 16) % 256
    let cw (y x : ℕ) : ℕ := (codeAt y x >>> 24) % 32
    let bi (y x : ℕ) : ℕ := (codeAt y x >>> 29) % 64
    let ew (y x : ℕ) : ℕ := (codeAt y x >>> 35) % 64
    let decode (a u : ℕ) : ℤ := ((a % (1 <<< u) : ℕ) : ℤ) - ((1 <<< (u-1) : ℕ) : ℤ)
    let read (q u : ℕ) : ℤ := decode (q >>> 8) u * ((1 <<< (q%256) : ℕ) : ℤ)
    let data (y x : ℕ) : ℕ := (packet y).2 >>> pos y x
    let first (y x : ℕ) : ℤ := decode (data y x) (zw y x)
    let more (y x : ℕ) : ℕ := data y x >>> zw y x
    let tail (y x : ℕ) : ℕ := more y x >>> (if bi y x=0 then 0 else ew y x+8)
    let field (y x b : ℕ) : ℤ :=
      read (tail y x >>> ((cw y x+8)*(b-(if x=0 then y else x)-1))) (cw y x) +
        (if 0<x ∧ b≤y ∧ bi y b=x then read (more y b) (ew y b) else 0)
    let L (y x b : ℕ) : ℤ :=
      if b=0 then first y x
      else if y=0 then 2*(T b:ℤ) - (if b=39 then (S:ℤ) else 0) - first b 0
      else if x=0 then
        if y < b then field y 0 b else -first y b - (if b < y then field b 0 y else 0)
      else if x < b then field y x b
      else -(if b < x then field y b x else 0) - (if x < y then field x b y else 0)
    (S,T,L)) ?_
  intro v
  fin_cases v <;> decide +kernel


set_option maxRecDepth 18000 in
set_option maxHeartbeats 3600000 in
/-- The equal cut for 78 fermions in any orbital dimension. -/
theorem balanced39 {d : ℕ} (Ψ : (Fin (39+39) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((39+39).choose 39:ℝ) := by
  obtain ⟨F,h0,hf,h12,h23,hrows⟩ :=
    FermionJoint.parameters (p:=39) (q:=39) Ψ ha hn
  apply FermionJoint.physical
  rw [← hf]
  exact efficient (by decide : 78 ≤ 78) (by decide : 39 ≤ 78)
    F h0 h12 h23 hrows certificate

/-! ## Spectral support and the central coefficient -/

open private JohnsonGenerating.Word JohnsonGenerating.Tensor JohnsonGenerating.Vertex
  JohnsonGenerating.wordSize JohnsonGenerating.wordDist JohnsonGenerating.joint
  JohnsonGenerating.A JohnsonGenerating.orbit JohnsonGenerating.gram JohnsonGenerating.realInner
  JohnsonGenerating.signedAct JohnsonGenerating.permVertex JohnsonGenerating.baseVertex
  JohnsonGenerating.triple JohnsonGenerating.exchange JohnsonGenerating.ev
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open JohnsonGenerating Matrix

/- If at most n+s distinct labels can occur, antisymmetrizing more
than n+s slots kills the signed sum, even with other slots fixed. -/
set_option maxHeartbeats 1800000 in
theorem pinned {n d s : ℕ} {Y : Type*}
    (base : JohnsonGenerating.Vertex (n+n) n) (F : JohnsonGenerating.Tensor (n+n) d Y)
    (hF : ∀ π : Equiv.Perm (Fin (n+n)), base.val ∘ π=base.val → JohnsonGenerating.signedAct π F=F)
    (hs : ∀ w, F w ≠ 0 → #(univ.image w.1) ≤ n+s)
    (T : Finset (Fin (n+n))) (ht : T.card+s < n) :
    (∑ t : JohnsonGenerating.Vertex (n+n) n, if ∀ a ∈ T, t.val a=true then JohnsonGenerating.orbit base F t else 0) = 0 := by
  classical
  funext w
  rw [Finset.sum_apply]
  change _ = (0:ℂ)
  by_cases hw : #(univ.image w.1) ≤ n+s
  · have hh : #(univ.image w.1) < #Tᶜ := by
      rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨i,hi,j,hj,hij,hf⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (f:=w.1) hh
        (fun a _ => mem_image.mpr ⟨a,mem_univ _,rfl⟩)
    let π := Equiv.swap i j
    have hπ : w.1 ∘ π.symm=w.1 := by
      funext a
      simp only [π,Equiv.symm_swap,Function.comp_apply,Equiv.swap_apply_def]
      split
      · subst a; exact hf.symm
      split
      · subst a; exact hf
      rfl
    let f (t : JohnsonGenerating.Vertex (n+n) n) : ℂ :=
      (if ∀ a ∈ T, t.val a=true then JohnsonGenerating.orbit base F t else 0) w
    have hf' (t : JohnsonGenerating.Vertex (n+n) n) : f (JohnsonGenerating.permVertex π t) = -f t := by
      have hp : (∀ a ∈ T, (JohnsonGenerating.permVertex π t).val a=true) ↔ ∀ a ∈ T,t.val a=true := by
        have hfix (a : Fin (n+n)) (ha : a ∈ T) : (JohnsonGenerating.permVertex π t).val a=t.val a := by
          change t.val (π a)=_
          have hi' := mem_compl.mp hi
          have hj' := mem_compl.mp hj
          rw [show π a=a from Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
              (by rintro rfl; contradiction)]
        exact ⟨fun h a ha => (hfix a ha).symm.trans (h a ha),fun h a ha =>
          (hfix a ha).trans (h a ha)⟩
      unfold f
      simp only [hp,orbit_perm base F hF]
      split
      · have sign : Equiv.Perm.sign π = -1 := Equiv.Perm.sign_swap hij
        simp [JohnsonGenerating.signedAct,hπ,sign]
      · simp
    have hz := Equiv.sum_comp (JohnsonGenerating.permVertex π) f
    simp_rw [hf',sum_neg_distrib] at hz
    change ∑ t, f t = 0
    exact neg_eq_self.mp hz
  · apply sum_eq_zero
    intro t _
    split
    · have hzero : JohnsonGenerating.orbit base F t w=0 := by
        unfold JohnsonGenerating.orbit JohnsonGenerating.signedAct
        apply mul_eq_zero_of_right
        by_contra hn
        apply hw
        have e := hs _ hn
        have gg (π : Equiv.Perm (Fin (n+n))) :
            univ.image (w.1 ∘ π) = univ.image w.1 := by
          ext x
          constructor
          · rintro hx
            obtain ⟨a,_,rfl⟩ := mem_image.mp hx
            exact mem_image.mpr ⟨π a,mem_univ _,rfl⟩
          · rintro hx
            obtain ⟨a,_,rfl⟩ := mem_image.mp hx
            exact mem_image.mpr ⟨π.symm a,mem_univ _,by simp⟩
        dsimp only at e
        rwa [gg] at e
      exact hzero
    · rfl

set_option maxHeartbeats 1600000 in
theorem incidences {n : ℕ} (a b : JohnsonGenerating.Vertex (n+n) n) (r : ℕ) :
    ((n-JohnsonGenerating.wordDist b.val a.val).choose r:ℝ) =
    ∑ T ∈ (univ : Finset (Fin (n+n))).powersetCard r,
       if (∀ i ∈ T, a.val i=true) ∧ (∀ i ∈ T, b.val i=true) then (1:ℝ) else 0 := by
  classical
  let W := (univ : Finset (Fin (n+n))).filter fun i => b.val i=true ∧ a.val i=true
  have hw : W.card = n-JohnsonGenerating.wordDist b.val a.val := by
    have h := joint_left b.val a.val
    rw [joint_tf,b.property] at h
    have he : W.card = JohnsonGenerating.joint b.val a.val true true := by
      unfold W JohnsonGenerating.joint
      rw [card_filter]
    omega
  have he : ((univ : Finset (Fin (n+n))).powersetCard r).filter
     (fun T => (∀ i ∈ T, a.val i=true) ∧ (∀ i ∈ T, b.val i=true)) = W.powersetCard r := by
    ext T
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨hc,ha,hb⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,hb i hi,ha i hi⟩,hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨hc,fun i hi => (mem_filter.mp (h hi)).2.2,fun i hi => (mem_filter.mp (h hi)).2.1⟩
  rw [sum_boole,he,card_powersetCard,hw]

set_option maxHeartbeats 2000000 in
theorem trace_zero {n d s : ℕ} {Y : Type*} [Fintype Y]
    (base : JohnsonGenerating.Vertex (n+n) n) (F : JohnsonGenerating.Tensor (n+n) d Y)
    (hF : ∀ π : Equiv.Perm (Fin (n+n)), base.val ∘ π=base.val → JohnsonGenerating.signedAct π F=F)
    (hs : ∀ w, F w ≠ 0 → #(univ.image w.1) ≤ n+s)
    (r : ℕ) (hr : r+s < n) :
    (∑ b : Fin (n+1), ((n-b.val).choose r:ℝ) * (JohnsonGenerating.gram base F * JohnsonGenerating.A b.val).trace) = 0 := by
  classical
  let G := JohnsonGenerating.gram base F
  let P (T : Finset (Fin (n+n))) (a : JohnsonGenerating.Vertex (n+n) n) := ∀ j ∈ T, a.val j=true
  let R := (univ : Finset (Fin (n+n))).powersetCard r
  have count (a t : JohnsonGenerating.Vertex (n+n) n) :
      (∑ b : Fin (n+1), ((n-b.val).choose r:ℝ)*(G a t*JohnsonGenerating.A b.val t a)) =
        ∑ T ∈ R, if P T a ∧ P T t then G a t else 0 := by
    let j : Fin (n+1) := ⟨JohnsonGenerating.wordDist t.val a.val,
      Nat.lt_succ_of_le ((wordDist_le_size t.val a.val).trans_eq t.property)⟩
    rw [sum_eq_single j]
    · have h : JohnsonGenerating.A j.val t a=1 := if_pos rfl
      rw [h,mul_one]
      change ((n-JohnsonGenerating.wordDist t.val a.val).choose r:ℝ)*G a t=_
      rw [incidences a t r,sum_mul]
      apply sum_congr rfl
      intro T _
      simp [P,ite_mul]
    · intro b _ h
      have hh : JohnsonGenerating.wordDist t.val a.val ≠ b.val := fun h' => h (Fin.ext h'.symm)
      simp [JohnsonGenerating.A,hh]
    · simp
  have off (a : JohnsonGenerating.Vertex (n+n) n) (T : Finset (Fin (n+n))) (h : T ∈ R) :
      (∑ t, if P T a ∧ P T t then G a t else 0) = 0 := by
    by_cases ha : P T a
    · let W (t : JohnsonGenerating.Vertex (n+n) n) := if P T t then JohnsonGenerating.orbit base F t else 0
      have hw : ∑ t,W t = 0 := pinned base F hF hs T (by
        have := (mem_powersetCard.mp h).2; omega)
      have hh := realInner_sum_right (JohnsonGenerating.orbit base F a) W
      rw [hw] at hh
      have hz (v : JohnsonGenerating.Tensor (n+n) d Y) : JohnsonGenerating.realInner v 0 = 0 := by simp [JohnsonGenerating.realInner]
      rw [hz] at hh
      refine Eq.trans ?_ hh.symm
      apply sum_congr rfl
      intro t _
      simp only [ha,true_and,W]
      split
      · rfl
      · exact (hz _).symm
    · simp [ha]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  change (∑ t, ∑ b : Fin (n+1), ((n-b.val).choose r:ℝ)*(G a t*JohnsonGenerating.A b.val t a))=_
  simp_rw [count]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (off a)

open Polynomial

theorem upper_degree (j a : ℕ) : JohnsonGenerating.ev j a a (j+a+1)=0 := by
  rw [ev_formula]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : j < b
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  rw [Nat.choose_eq_zero_of_lt (by omega : a < j+a+1-b)]
  simp

/-- Each extra factor (1-X) takes one backwards difference.
Move that difference onto an arbitrary test function. -/
theorem move_difference (j a : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range (j+a+2), f b * JohnsonGenerating.ev (j+1) a a b) =
    ∑ b ∈ range (j+a+1), (f b - f (b+1)) * JohnsonGenerating.ev j a a b := by
  have step (b : ℕ) : JohnsonGenerating.ev (j+1) a a b =
      JohnsonGenerating.ev j a a b - if b=0 then 0 else JohnsonGenerating.ev j a a (b-1) := by
    unfold JohnsonGenerating.ev
    rw [pow_succ',mul_assoc,sub_mul,one_mul,coeff_sub]
    cases b with
    | zero => simp
    | succ b => simp [coeff_X_mul]
  simp_rw [step,mul_sub,sub_mul]
  rw [sum_sub_distrib,sum_sub_distrib]
  congr 1
  · rw [sum_range_succ,upper_degree,mul_zero,add_zero]
  · rw [sum_range_succ']
    simp

set_option maxHeartbeats 1300000 in
theorem moment (a j r : ℕ) :
    let M := ∑ b ∈ range (j+a+1), ((j+a-b).choose r:ℝ) * JohnsonGenerating.ev j a a b
    0 ≤ M ∧ (r=j → 0 < M) := by
  induction j generalizing r with
  | zero =>
    intro M
    have hh (b : ℕ) (hb : b ∈ range (0+a+1)) :
        0 ≤ ((0+a-b).choose r:ℝ) * JohnsonGenerating.ev 0 a a b := by
      rw [ev_zero]; positivity
    refine ⟨sum_nonneg hh,?_⟩
    rintro rfl
    apply Finset.sum_pos' hh
    exact ⟨0,mem_range.mpr (by omega),by simp [ev_zero]⟩
  | succ j ih =>
    have step :
        (∑ b ∈ range (j.succ+a+1), ((j.succ+a-b).choose r:ℝ) * JohnsonGenerating.ev j.succ a a b) =
        ∑ b ∈ range (j+a+1),
          (((j+a-b+1).choose r:ℝ) - ((j+a-b).choose r:ℝ)) * JohnsonGenerating.ev j a a b := by
      rw [show j.succ+a+1=j+a+2 by omega,
        move_difference j a (fun b => ((j.succ+a-b).choose r:ℝ))]
      apply sum_congr rfl
      intro b hb
      have := mem_range.mp hb
      rw [show j.succ+a-b=j+a-b+1 by omega,show j.succ+a-(b+1)=j+a-b by omega]
    dsimp only
    rw [step]
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.choose_succ_succ',Nat.cast_add,add_sub_cancel_right]
      exact ⟨(ih r).1,fun e => (ih r).2 (Nat.succ.inj e)⟩

theorem moment_fin {n : ℕ} (j : Fin (n+1)) (r : ℕ) :
    let M := ∑ b : Fin (n+1), ((n-b.val).choose r:ℝ) *
      JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b.val
    0 ≤ M ∧ (r=j.val → 0 < M) := by
  have h := moment (n-j.val) j.val r
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)] at h
  dsimp only
  rw [Fin.sum_univ_eq_sum_range
    (fun b => ((n-b).choose r:ℝ) * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b)]
  exact h

set_option maxHeartbeats 2400000 in
theorem supported_spectrum {n d s : ℕ} {Y : Type*} [Fintype Y]
    (base : JohnsonGenerating.Vertex (n+n) n) (F : JohnsonGenerating.Tensor (n+n) d Y)
    (hF : ∀ π : Equiv.Perm (Fin (n+n)), base.val ∘ π=base.val → JohnsonGenerating.signedAct π F=F)
    (hs : ∀ w, F w ≠ 0 → #(univ.image w.1) ≤ n+s) :
    ∃ w : Fin (n+1) → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, j.val+s < n → w j=0) ∧
    ∀ b : ℕ, (JohnsonGenerating.gram base F * JohnsonGenerating.A b).trace =
       ∑ j,w j * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b := by
  obtain ⟨w,hw,he⟩ := johnson_weights n n le_rfl (JohnsonGenerating.gram base F) (gram_psd base F)
  refine ⟨w,hw,?_,he⟩
  intro i hi
  let M (j : Fin (n+1)) := ∑ b : Fin (n+1), ((n-b.val).choose i.val:ℝ) *
    JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b.val
  have hh : ∑ j,w j * M j=0 := by
    have hz := trace_zero base F hF hs i.val hi
    simp_rw [he,Finset.mul_sum,mul_left_comm (_:ℝ) (w _) _] at hz
    rw [Finset.sum_comm] at hz
    simpa only [M,Finset.mul_sum] using hz
  have hn (j : Fin (n+1)) (_ : j ∈ univ) : 0 ≤ w j * M j :=
    mul_nonneg (hw j) (moment_fin j i.val).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hh i (mem_univ _)
  exact (mul_eq_zero.mp hz).resolve_right ((moment_fin i i.val).2 rfl).ne'

open FermionComplement
open private JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchangeShapeFun
  JohnsonGenerating.exchangeShapePerm JohnsonGenerating.blockPerm
  FermionComplement.cutSwap FermionComplement.cutFlip from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

/- The middle exchange swaps the second and third of four k-words. -/
set_option maxHeartbeats 1500000 in
theorem exchange_halves {k d : ℕ} (I J K L : Fin k → Fin d) :
    Fin.append (Fin.append I J) (Fin.append K L) ∘
      JohnsonGenerating.exchange (k+k) (k+k) k (by omega) (by omega) =
    Fin.append (Fin.append I K) (Fin.append J L) := by
  let e := JohnsonGenerating.exchangeEquiv (k+k) (k+k) k (by omega) (by omega)
  let c := finCongr (by omega : k+k-k=k)
  have he (x) : JohnsonGenerating.exchange (k+k) (k+k) k (by omega) (by omega) (e x) =
      e (JohnsonGenerating.exchangeShapeFun x) := by
    simp [e,JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm]
  have h1 (t) : e (.inl (.inl t)) = Fin.castAdd (k+k) (Fin.castAdd k (c t)) := by
    apply Fin.ext
    simp [e,c,JohnsonGenerating.exchangeEquiv]
  have h2 (t) : e (.inl (.inr t)) = Fin.castAdd (k+k) (Fin.natAdd k t) := by
    apply Fin.ext
    simp [e,JohnsonGenerating.exchangeEquiv]
  have h3 (t) : e (.inr (.inl t)) = Fin.natAdd (k+k) (Fin.castAdd k t) := by
    apply Fin.ext
    simp [e,JohnsonGenerating.exchangeEquiv]
  have h4 (t) : e (.inr (.inr t)) = Fin.natAdd (k+k) (Fin.natAdd k (c t)) := by
    apply Fin.ext
    simp [e,c,JohnsonGenerating.exchangeEquiv, Nat.add_comm]
  funext t
  obtain ⟨x,rfl⟩ := e.surjective t
  rw [Function.comp_apply,he]
  rcases x with (x|x)|(x|x) <;>
    simp only [JohnsonGenerating.exchangeShapeFun,h1,h2,h3,h4,Fin.append_left,Fin.append_right]

theorem two_blocks {n d : ℕ} (Ψ Φ : (Fin n → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hb : Antisymmetric Φ) :
    let F : JohnsonGenerating.Tensor (n+n) d Unit := fun w =>
      Ψ (w.1 ∘ Fin.castAdd n) * Φ (w.1 ∘ Fin.natAdd n)
    ∀ π : Equiv.Perm (Fin (n+n)), (JohnsonGenerating.baseVertex n n).val ∘ π=(JohnsonGenerating.baseVertex n n).val →
      JohnsonGenerating.signedAct π F=F := by
  intro F π h
  have hh : (JohnsonGenerating.baseVertex n n).val ∘ π.symm=(JohnsonGenerating.baseVertex n n).val := by
    rw [← h]
    funext a
    simp [Function.comp_apply]
    exact (congrFun h a).symm
  obtain ⟨σ,τ,e⟩ := base_stabilizer π.symm hh
  have hs : Equiv.Perm.sign π =
      Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
    rw [← Equiv.Perm.sign_inv,show π⁻¹=π.symm from rfl,e,block_sign]
  funext w
  have h1 : (w.1 ∘ JohnsonGenerating.blockPerm σ τ) ∘ Fin.castAdd n =
      (w.1 ∘ Fin.castAdd n) ∘ σ := by
    funext i; simp [block_left]
  have h2 : (w.1 ∘ JohnsonGenerating.blockPerm σ τ) ∘ Fin.natAdd n =
      (w.1 ∘ Fin.natAdd n) ∘ τ := by
    funext i; simp only [Function.comp_apply,block_right]
  unfold JohnsonGenerating.signedAct
  rw [e,hs]
  unfold F
  dsimp only
  rw [h1,h2,ha,hb]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht|ht <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hu|hu <;>
      simp [ht,hu]

theorem partial_overlap {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ) :
    (∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d, ∑ K : Fin k → Fin d,
      ∑ L : Fin k → Fin d, (star (Ψ (Fin.append I J) * Ψ (Fin.append L K)) *
        (Ψ (Fin.append I K) * Ψ (Fin.append L J))).re) = purity Ψ := by
  unfold purity
  apply Finset.sum_congr rfl
  intro I _
  simp_rw [show ∀ L, ‖rdm Ψ I L‖^2 = (rdm Ψ I L * star (rdm Ψ I L)).re by
    intro L
    rw [← normSq_complex,Complex.ofReal_re]]
  simp only [rdm,star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,K]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  simp only [star_mul,star_star]
  ring

theorem append_product {n d : ℕ} (Ψ Φ : (Fin n → Fin d) → ℂ)
    (I J : Fin n → Fin d) :
    Ψ (Fin.append I J ∘ Fin.castAdd n) * Φ (Fin.append I J ∘ Fin.natAdd n) =
      Ψ I * Φ J := by
  have he : Fin.append I J ∘ Fin.castAdd n=I := by funext i; exact Fin.append_left _ _ _
  have hf : Fin.append I J ∘ Fin.natAdd n=J := by funext i; exact Fin.append_right _ _ _
  rw [he,hf]

set_option maxHeartbeats 1300000 in
theorem pair_contraction {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ) :
    let n := k+k
    let F : JohnsonGenerating.Tensor (n+n) d Unit := fun w =>
      Ψ (w.1 ∘ Fin.castAdd n) * FermionComplement.cutSwap Ψ (w.1 ∘ Fin.natAdd n)
    JohnsonGenerating.realInner F (fun w => F (w.1 ∘ JohnsonGenerating.exchange n n k (by dsimp [n]; omega) (by dsimp [n]; omega),w.2))
      = purity Ψ := by
  intro n F
  let e := Fin.appendEquiv (α:=Fin d) k k
  let E := ((Equiv.prodCongr e e).trans (Fin.appendEquiv n n)).prodCongr (Equiv.refl Unit)
  unfold JohnsonGenerating.realInner
  rw [← Equiv.sum_comp E,← partial_overlap]
  simp only [E,e,Fintype.sum_prod_type,Equiv.prodCongr_apply,Prod.map,Equiv.trans_apply,
    Fin.appendEquiv,Equiv.coe_fn_mk,Equiv.refl_apply,Fintype.sum_unique]
  unfold F
  simp only [n,exchange_halves,append_product,cutSwap_append]

set_option maxHeartbeats 1300000 in
theorem pair_mass {n d : ℕ} (Ψ Φ : (Fin n → Fin d) → ℂ)
    (hΨ : ∑ f, ‖Ψ f‖^2=1) (hΦ : ∑ f, ‖Φ f‖^2=1) :
    let F : JohnsonGenerating.Tensor (n+n) d Unit := fun w => Ψ (w.1 ∘ Fin.castAdd n) * Φ (w.1 ∘ Fin.natAdd n)
    JohnsonGenerating.realInner F F=1 := by
  intro F
  let E := (Fin.appendEquiv (α:=Fin d) n n).prodCongr (Equiv.refl Unit)
  have he (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm,← normSq_complex,Complex.ofReal_re]
  unfold JohnsonGenerating.realInner
  rw [← Equiv.sum_comp E]
  simp only [E,Fintype.sum_prod_type,Equiv.prodCongr_apply,Prod.map,Fin.appendEquiv,Equiv.coe_fn_mk,
    Equiv.refl_apply,Fintype.sum_unique,F,he,append_product]
  simp only [norm_mul,mul_pow,← Finset.mul_sum,hΦ,mul_one,hΨ]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9000 in
theorem physical_spectrum {k d s : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (hs : ∀ I J, Ψ I ≠ 0 → Ψ J ≠ 0 →
      #(univ.image I ∪ univ.image J) ≤ k+k+s) :
    let n := k+k
    ∃ w : Fin (n+1) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
      (∀ j, j.val+s < n → w j=0) ∧
      (n.choose k:ℝ)^2 * purity Ψ =
        ∑ j,w j * ((-1:ℝ)^k * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) k) := by
  intro n
  let Φ := FermionComplement.cutSwap Ψ
  let F : JohnsonGenerating.Tensor (n+n) d Unit := fun w =>
    Ψ (w.1 ∘ Fin.castAdd n) * Φ (w.1 ∘ Fin.natAdd n)
  let base := JohnsonGenerating.baseVertex n n
  let G := JohnsonGenerating.gram base F
  have hF : ∀ π : Equiv.Perm (Fin (n+n)), base.val ∘ π=base.val → JohnsonGenerating.signedAct π F=F :=
    two_blocks Ψ Φ ha (cutSwap_antisym Ψ ha)
  have hc : ∀ w, F w ≠ 0 → #(univ.image w.1) ≤ n+s := by
    intro w hw
    let I : Fin n → Fin d := w.1 ∘ Fin.castAdd n
    let e := FermionComplement.cutFlip k k
    let J := (w.1 ∘ Fin.natAdd n) ∘ e
    change Ψ I * Ψ J ≠ 0 at hw
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hw
    refine le_trans (card_le_card ?_) (hs I J hi hj)
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e.symm b,mem_univ _,by simp [J]⟩)
  obtain ⟨u,hu,hsupp,ht⟩ := supported_spectrum base F hF hc
  have hr := gram_radial base F hF
  let N : ℝ := Fintype.card (JohnsonGenerating.Vertex (n+n) n)
  let _ : Nonempty (JohnsonGenerating.Vertex (n+n) n) := ⟨base⟩
  have hN : 0 < N := by unfold N; positivity
  have hdiag : G base base = 1 := by
    unfold G JohnsonGenerating.gram
    rw [orbit_base _ _ hF]
    exact pair_mass Ψ Φ hn ((cutSwap_norm Ψ).trans hn)
  have htotal : ∑ j, u j = N := by
    have e := trace_valency (k:=n) le_rfl 0 G hr base base (wordDist_self base.val)
    have h := (ht 0).symm.trans e
    have he (j a : ℕ) : JohnsonGenerating.ev j a a 0=1 := by simp [ev_formula]
    simpa only [he, hdiag,Nat.choose_zero_right,Nat.cast_one,mul_one] using h
  have hk : k ≤ n := by unfold n; omega
  let π := JohnsonGenerating.exchange n n k hk hk
  let last := JohnsonGenerating.permVertex π base
  have hb : G base last = (-1:ℝ)^k * purity Ψ := by
    exact (exchange_gram k hk hk F hF).trans (congrArg (fun x => (-1:ℝ)^k*x) (pair_contraction Ψ))
  have he := trace_valency (k:=n) le_rfl k G hr base last (exchange_distance n n k hk hk)
  rw [hb] at he
  refine ⟨fun j => u j/N,fun j => div_nonneg (hu j) hN.le,?_,?_,?_⟩
  · rw [← Finset.sum_div,htotal,div_self hN.ne']
  · intro j hj
    change u j / N = 0
    rw [hsupp j hj,zero_div]
  · have eq := (ht k).symm.trans he
    change (∑ j,u j * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) k) =
        N * (n.choose k:ℝ) * (n.choose k:ℝ) * ((-1:ℝ)^k * purity Ψ) at eq
    have he' (j : Fin (n+1)) :
        u j/N * ((-1:ℝ)^k * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) k) =
          (-1:ℝ)^k * (u j * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) k)/N := by ring
    simp_rw [he']
    rw [← Finset.sum_div,← Finset.mul_sum,eq]
    have hsq : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
    apply (eq_div_iff hN.ne').mpr
    linear_combination -(N * (n.choose k:ℝ)^2 * purity Ψ) * hsq

theorem neighbours (i j : ℕ) :
    ((j:ℝ)+1)*(i.choose (j+1):ℝ) = ((i:ℝ)-j)*(i.choose j:ℝ) := by
  by_cases h : j ≤ i
  · have e := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_succ_right_eq i j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at e
    rw [mul_comm,e,mul_comm]
  · have h' : i < j := by omega
    rw [Nat.choose_eq_zero_of_lt h',Nat.choose_eq_zero_of_lt (by omega : i < j+1)]
    simp

theorem euler_coeff (p : ℝ[X]) (j : ℕ) :
    (X * derivative p).coeff j = (j:ℝ) * p.coeff j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/- Raising and lowering relations for the polynomial with squared
binomial coefficients. Only Pascal's rule and the adjacent ratio enter. -/
set_option maxHeartbeats 2200000 in
theorem shifts (p : ℕ → ℝ[X]) (hp : ∀ i j, (p i).coeff j = (i.choose j:ℝ)^2) (i : ℕ) :
    C ((i:ℝ)+1)*p (i+1) - C 2 * (X * derivative (p (i+1))) =
      C ((i:ℝ)+1) * (p i - X * p i) ∧
    C ((i:ℝ)+1)*p (i+1) =
      C ((i:ℝ)+1)*p i + C (3*(i:ℝ)+1)*(X * p i) +
        C 2 * (X * derivative (p i)) - C 2 * (X * (X * derivative (p i))) := by
  constructor
  · ext j
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,euler_coeff,coeff_C_mul,coeff_sub]
    cases j with
    | zero => simp [hp]
    | succ j =>
      rw [coeff_X_mul,hp,hp,hp,Nat.choose_succ_succ]
      push_cast
      linear_combination -2 * ((i.choose (j+1):ℝ) + (i.choose j:ℝ)) * neighbours i j
  · ext j
    rw [coeff_C_mul,coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,euler_coeff,coeff_C_mul]
    cases j with
    | zero => simp [hp]
    | succ j =>
      rw [coeff_X_mul,coeff_X_mul,euler_coeff,hp,hp,hp,Nat.choose_succ_succ]
      push_cast
      linear_combination -2 * ((i.choose (j+1):ℝ) - (i.choose j:ℝ)) * neighbours i j




set_option maxHeartbeats 3200000 in
theorem hahn_poly (p : ℕ → ℝ[X]) (hp : ∀ i j, (p i).coeff j = (i.choose j:ℝ)^2)
    (j i : ℕ) :
    let E := (1-X)^(j+1) * p (i+1)
    C (((i:ℝ)+2)*(j+1)) * ((1-X)^j*p (i+2)) =
      C (2*(i:ℝ)+3) * (C ((j:ℝ)+i+2) * E - C 2 * (X * derivative E)) -
      C (((i:ℝ)+1)*(j+2*i+4)) * ((1-X)^(j+2)*p i) := by
  intro E
  have hl := (shifts p hp i).1
  have hu := (shifts p hp (i+1)).2
  unfold E
  rw [derivative_mul,derivative_pow,derivative_sub,derivative_one,derivative_X,
    Nat.add_sub_cancel,pow_succ (1-X:ℝ[X]) (j+1),pow_succ (1-X:ℝ[X]) j]
  simp only [map_add,map_mul,map_natCast,map_ofNat,map_one,Nat.cast_succ] at hl hu ⊢
  linear_combination
    ((j:ℝ[X])+1) * (1-X)^j * hu -
    ((j:ℝ[X])+2*i+4) * ((1-X)^j*(1-X)) * hl

set_option maxHeartbeats 1600000 in
theorem hahn (i j b : ℕ) :
    ((i:ℝ)+2)*(j+1) * JohnsonGenerating.ev j (i+2) (i+2) b =
      (2*(i:ℝ)+3) * ((j:ℝ)+i+2-2*b) * JohnsonGenerating.ev (j+1) (i+1) (i+1) b -
        ((i:ℝ)+1)*(j+2*i+4) * JohnsonGenerating.ev (j+2) i i b := by
  let p (u : ℕ) : ℝ[X] := ∑ t ∈ range (u+1), C ((u.choose t:ℝ)*(u.choose t:ℝ))*X^t
  have hp (u b : ℕ) : (p u).coeff b = (u.choose b:ℝ)^2 := by
    rw [pow_two]
    exact residual_coeff u u b
  have h := congrArg (fun z : ℝ[X] => z.coeff b) (hahn_poly p hp j i)
  simp only [coeff_C_mul,coeff_sub,euler_coeff] at h
  unfold JohnsonGenerating.ev
  unfold p at h
  rw [h]
  ring

theorem scalar_ev (n k : ℕ) : JohnsonGenerating.ev n 0 0 k = (-1:ℝ)^k * (n.choose k:ℝ) := by
  unfold JohnsonGenerating.ev
  simpa using coeff_one_sub_X_pow n k

theorem odd_start (k : ℕ) : JohnsonGenerating.ev (k+1+(k+1)-1) 1 1 (k+1) = 0 := by
  rw [ev_formula,sum_range_succ,sum_range_succ]
  have z : (∑ t ∈ range k, (-1:ℝ)^t * ((k+1+(k+1)-1).choose t:ℝ) *
      (Nat.choose 1 (k+1-t):ℝ) * (Nat.choose 1 (k+1-t):ℝ))=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have := mem_range.mp ht
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k+1-t)]
  have he : (k+1+(k+1)-1).choose k = (k+1+(k+1)-1).choose (k+1) := by
    convert Nat.choose_symm (n:=k+1+(k+1)-1) (k:=k+1) (by omega) using 2; omega
  rw [z,he,pow_succ]
  simp [show k+1-k=1 by omega]

/- At the centre, raising the index by two reverses the sign and
multiplies the absolute value by a simple rational number. -/
set_option maxHeartbeats 1400000 in
theorem middle_step {k i : ℕ} (h : i+2 ≤ k+k) :
    let j := k+k-(i+2)
    ((i:ℝ)+2)*(j+1) * |JohnsonGenerating.ev j (i+2) (i+2) k| =
      ((i:ℝ)+1)*(j+2*i+4) * |JohnsonGenerating.ev (k+k-i) i i k| := by
  intro j
  have he : j+2=k+k-i := by unfold j; omega
  have hk : (j:ℝ)+i+2=2*k := by
    exact_mod_cast (show j+i+2=2*k by unfold j; omega)
  have hh := hahn i j k
  rw [hk, sub_self,mul_zero,zero_mul,zero_sub,he] at hh
  have ht := congrArg (fun x : ℝ => |x|) hh
  rw [abs_mul,abs_of_pos (by positivity : 0 < ((i:ℝ)+2)*(j+1)),abs_neg,
    abs_mul ((i+1:ℝ)*(j+2*i+4)) _,abs_of_pos (by positivity : 0 < ((i:ℝ)+1)*(j+2*i+4))] at ht
  exact ht

set_option maxHeartbeats 1500000 in
theorem middle_small (k i : ℕ) (h : i ≤ k+k) (hi : (i-1)*i ≤ k) :
    |JohnsonGenerating.ev (k+k-i) i i k| ≤ ((k+k).choose k:ℝ) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 =>
      rw [Nat.sub_zero,scalar_ev,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (by positivity)]
    | 1 =>
      cases k with
      | zero => omega
      | succ k =>
        rw [odd_start,abs_zero]
        positivity
    | i+2 =>
      let j := k+k-(i+2)
      have hr : ((i:ℝ)+1)*(j+2*i+4) ≤ ((i:ℝ)+2)*(j+1) := by
        have hs : (i+1)*(i+2) ≤ k := by simpa using hi
        have he : j+i+2=k+k := by unfold j; omega
        have hz : (i+1)*(j+2*i+4) ≤ (i+2)*(j+1) := by nlinarith
        exact_mod_cast hz
      have hh := ih i (by omega) (by omega) (le_trans
        (Nat.mul_le_mul (by omega : i-1 ≤ i+2-1) (by omega : i ≤ i+2)) hi)
      apply le_of_mul_le_mul_left _ (by positivity : 0 < ((i:ℝ)+2)*(j+1))
      rw [show j = k+k-(i+2) from rfl, middle_step h]
      exact mul_le_mul hr hh (abs_nonneg _) (by positivity)

/- Only indices up to the largest difference between occupied configurations
can contribute. This condition makes no reference to the ambient dimension. -/
set_option maxHeartbeats 1500000 in
theorem supported_bound {k d s : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (hs : ∀ I J, Ψ I ≠ 0 → Ψ J ≠ 0 → #(univ.image I ∪ univ.image J) ≤ k+k+s)
    (h : ∀ i, i ≤ k+k → i ≤ s →
      (-1:ℝ)^k * JohnsonGenerating.ev (k+k-i) i i k ≤ ((k+k).choose k:ℝ)) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  obtain ⟨w,hw,ht,hsp,he⟩ := physical_spectrum Ψ ha hn hs
  apply FermionJoint.physical
  rw [he]
  calc
    _ ≤ ∑ j,w j * ((k+k).choose k:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j.val+s < k+k
      · rw [hsp j hj, zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh := h (k+k-j.val) (by omega) (by omega)
      rwa [show k+k-(k+k-j.val)=j.val by omega] at hh
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

/-- A direct range growing with the number of electrons. -/
theorem limited_width {k d s : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (hs : ∀ I J, Ψ I ≠ 0 → Ψ J ≠ 0 → #(univ.image I ∪ univ.image J) ≤ k+k+s)
    (h : (s-1)*s ≤ k) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  apply supported_bound Ψ ha hn hs
  intro i hi his
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact middle_small k i hi ((Nat.mul_le_mul (Nat.sub_le_sub_right his 1) his).trans h)

/-- In particular, s extra orbitals are allowed whenever s(s-1) ≤ k. -/
theorem few_holes {k d s : ℕ} (hd : d ≤ k+k+s) (h : (s-1)*s ≤ k)
    (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  apply limited_width Ψ ha hn _ h
  intro I J _ _
  apply le_trans (card_le_univ _)
  rwa [Fintype.card_fin]

/- Multiplication by the binomial valency removes the denominator of the
two-step relation and makes the central coefficient explicit. -/
set_option maxHeartbeats 2000000 in
theorem central_step {k i : ℕ} (h : i+2 ≤ k+k) :
    ((i:ℝ)+2)^2 * ((((k+k).choose (i+2)):ℝ) * JohnsonGenerating.ev (k+k-(i+2)) (i+2) (i+2) k) =
    -(2*(k:ℝ)-i)*(2*k+i+2) * ((((k+k).choose i):ℝ) * JohnsonGenerating.ev (k+k-i) i i k) := by
  let j := k+k-(i+2)
  have he : j+2=k+k-i := by unfold j; omega
  have hk : (j:ℝ)+i+2=2*k := by
    exact_mod_cast (show j+i+2=2*k by unfold j; omega)
  have hh := hahn i j k
  rw [hk, sub_self,mul_zero,zero_mul,zero_sub,he] at hh
  have h₁ := neighbours (k+k) i
  have h₂ := neighbours (k+k) (i+1)
  push_cast at h₁ h₂
  rw [show (i:ℝ)+1+1=i+2 by ring, show (k:ℝ)+k-((i:ℝ)+1)=j+1 by linarith] at h₂
  rw [show (j:ℝ)+2*i+4=2*k+i+2 by linarith] at hh
  change _ * (_ * JohnsonGenerating.ev j _ _ _) = _
  linear_combination
    ((i:ℝ)+2) * JohnsonGenerating.ev j (i+2) (i+2) k * h₂ +
    (((k+k).choose (i+1)):ℝ) * hh -
    (2*(k:ℝ)+i+2) * JohnsonGenerating.ev (k+k-i) i i k * h₁

set_option maxHeartbeats 2400000 in
theorem central_even (k r : ℕ) (h : r ≤ k) :
    (((k+k).choose (r+r)):ℝ) * ((-1:ℝ)^k * JohnsonGenerating.ev (k+k-(r+r)) (r+r) (r+r) k) =
    (-1:ℝ)^r * ((k+k).choose k : ℝ) * ((k+r).choose r : ℝ) * (k.choose r : ℝ) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,pow_zero,scalar_ev]
    rw [one_mul,← mul_assoc,← pow_add,Even.neg_one_pow (show Even (k+k) from ⟨k,rfl⟩)]
    ring
  | succ r ih =>
    have ht := central_step (show r+r+2 ≤ k+k by omega)
    have h₁ := neighbours k r
    have h₂ : ((r:ℝ)+1) * ((k+r+1).choose (r+1):ℝ) =
        ((k:ℝ)+r+1) * ((k+r).choose r:ℝ) := by
      rw [mul_comm]
      exact_mod_cast (Nat.add_one_mul_choose_eq (k+r) r).symm
    rw [show r+1+(r+1)=r+r+2 by omega,← Nat.add_assoc, pow_succ]
    apply mul_left_cancel₀ (show ((r:ℝ)+1)^2 ≠ 0 by positivity)
    push_cast at ht
    calc
      _ = -((k:ℝ)-r)*(k+r+1) * ((((k+k).choose (r+r)):ℝ) *
          ((-1:ℝ)^k * JohnsonGenerating.ev (k+k-(r+r)) (r+r) (r+r) k)) := by
        linear_combination ((-1:ℝ)^k / 4) * ht
      _ = _ := by
        rw [ih (by omega)]
        linear_combination
          ((-1:ℝ)^r * ((k+k).choose k : ℝ)) * ((r:ℝ)+1) * (k.choose (r+1):ℝ) * h₂ +
          ((-1:ℝ)^r * ((k+k).choose k : ℝ)) * ((k:ℝ)+r+1) * ((k+r).choose r:ℝ) * h₁

theorem central_odd (k r : ℕ) (h : r+r+1 ≤ k+k) :
    JohnsonGenerating.ev (k+k-(r+r+1)) (r+r+1) (r+r+1) k = 0 := by
  induction r with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact odd_start k
  | succ r ih =>
    have ht := central_step (show r+r+1+2 ≤ k+k by omega)
    rw [ih (by omega),mul_zero,mul_zero] at ht
    rw [show r+1+(r+1)+1=r+r+1+2 by omega]
    have hc : 0 < (((k+k).choose (r+r+1+2)):ℝ) :=
      by exact_mod_cast Nat.choose_pos (by omega : r+r+1+2 ≤ k+k)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by positivity))).resolve_left hc.ne'


set_option maxHeartbeats 1500000 in
/-- Only indices divisible by four can obstruct the Slater bound. -/
theorem central_bound {k i : ℕ} (hi : i ≤ k+k)
    (test : ∀ r, r+r=i → Even r → (k+r).choose r * k.choose r ≤ (k+k).choose (r+r)) :
    (-1:ℝ)^k * JohnsonGenerating.ev (k+k-i) i i k ≤ ((k+k).choose k : ℝ) := by
  rcases Nat.even_or_odd i with ⟨r,rfl⟩|⟨r,hr⟩
  · have hc : 0 < (((k+k).choose (r+r)):ℝ) :=
      by exact_mod_cast Nat.choose_pos hi
    apply le_of_mul_le_mul_left _ hc
    rw [central_even k r (by omega)]
    rcases Nat.even_or_odd r with he|ho
    · have htest : ((k+r).choose r:ℝ) * (k.choose r:ℝ) ≤ ((k+k).choose (r+r):ℝ) :=
        by exact_mod_cast test r rfl he
      rw [he.neg_one_pow,one_mul,mul_assoc, mul_comm _ (((k+k).choose k):ℝ)]
      exact mul_le_mul_of_nonneg_left htest (by positivity)
    · rw [ho.neg_one_pow,neg_one_mul,neg_mul,neg_mul]
      exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · rw [show i=r+r+1 by omega,central_odd k r (by omega),mul_zero]
    positivity

/- For a fixed distance the obstruction decreases with k. Both sides
are left integral, including the endpoint k=r. -/
set_option maxHeartbeats 2400000 in
theorem test_up {k r : ℕ} (hr : r ≤ k)
    (test : (k+r).choose r * k.choose r ≤ (k+k).choose (r+r)) :
    (k+1+r).choose r * (k+1).choose r ≤ (k+1+(k+1)).choose (r+r) := by
  let a := k+1-r
  let b := k+k+1-(r+r)
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have h₁ : (k+1+r).choose r * (k+1) = (k+r).choose r * (k+1+r) := by
    rw [show k+1+r=k+r+1 by omega,Nat.choose_mul_succ_eq]
    rw [show k+r+1-r=k+1 by omega]
  have h₂ : (k+1).choose r * a = k.choose r * (k+1) :=
    (Nat.choose_mul_succ_eq k r).symm
  have h₃ : (k+k+1).choose (r+r) * b = (k+k).choose (r+r) * (k+k+1) :=
    (Nat.choose_mul_succ_eq (k+k) (r+r)).symm
  have h₄ : (k+1+(k+1)).choose (r+r) * a = (k+k+1).choose (r+r) * (k+1) := by
    have e := (Nat.choose_mul_succ_eq (k+k+1) (r+r)).symm
    rw [show k+k+1+1-(r+r)=a+a by unfold a; omega,show k+k+1+1=k+1+(k+1) by omega,
      mul_add,mul_add] at e
    omega
  have hc : (k+1+r)*b ≤ (k+1)*(k+k+1) := by
    have he : b+(r+r)=k+k+1 := by unfold b; omega
    nlinarith
  apply le_of_mul_le_mul_right _ (Nat.mul_pos ha hb)
  calc
    _ = (k+1+r).choose r * ((k+1).choose r * a) * b := by ring
    _ = (k+1+r).choose r * (k+1) * k.choose r * b := by rw [h₂]; ring
    _ = ((k+r).choose r * k.choose r) * ((k+1+r)*b) := by rw [h₁]; ring
    _ ≤ (k+k).choose (r+r) * ((k+1)*(k+k+1)) := Nat.mul_le_mul test hc
    _ = (k+k+1).choose (r+r) * b * (k+1) := by rw [h₃]; ring
    _ = _ := by rw [← mul_assoc, h₄]; ring


theorem test_transfer {ℓ k r : ℕ} (hr : r ≤ ℓ) (hk : ℓ ≤ k)
    (test : (ℓ+r).choose r * ℓ.choose r ≤ (ℓ+ℓ).choose (r+r)) :
    (k+r).choose r * k.choose r ≤ (k+k).choose (r+r) := by
  induction k, hk using Nat.le_induction with
  | base => exact test
  | succ k h ih => exact test_up (hr.trans h) ih

theorem test_at {ℓ k c r : ℕ} (hc : 2*c ≤ ℓ) (hk : ℓ ≤ k)
    (check : ∀ t : Fin (c+1), (ℓ+(t.val+t.val)).choose (t.val+t.val) *
      ℓ.choose (t.val+t.val) ≤ (ℓ+ℓ).choose ((t.val+t.val)+(t.val+t.val)))
    (hr : r ≤ 2*c+1) (he : Even r) :
    (k+r).choose r * k.choose r ≤ (k+k).choose (r+r) := by
  obtain ⟨t,rfl⟩ := he
  exact test_transfer (by omega) hk (check ⟨t,by omega⟩)

theorem test_15 {k r : ℕ} (hk : 34 ≤ k) (hr : r+r ≤ 15) (he : Even r) :
    (k+r).choose r * k.choose r ≤ (k+k).choose (r+r) :=
  test_at (c:=3) (by decide) hk (by decide +kernel) (by omega) he

theorem test_19 {k r : ℕ} (hk : 47 ≤ k) (hr : r+r ≤ 19) (he : Even r) :
    (k+r).choose r * k.choose r ≤ (k+k).choose (r+r) :=
  test_at (c:=4) (by decide) hk (by decide +kernel) (by omega) he

theorem test_23 {k r : ℕ} (hk : 61 ≤ k) (hr : r+r ≤ 23) (he : Even r) :
    (k+r).choose r * k.choose r ≤ (k+k).choose (r+r) :=
  test_at (c:=5) (by decide) hk (by decide +kernel) (by omega) he

/-- Combinatorial test at each distance available in the support. -/
theorem binomial_support {k d s : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (hs : ∀ I J, Ψ I ≠ 0 → Ψ J ≠ 0 → #(univ.image I ∪ univ.image J) ≤ k+k+s)
    (test : ∀ r, r ≤ k → r+r ≤ s → Even r →
      (k+r).choose r * k.choose r ≤ (k+k).choose (r+r)) :
    purity Ψ ≤ 1 / ((k+k).choose k : ℝ) := by
  apply supported_bound Ψ ha hn hs
  intro i hi his
  apply central_bound hi
  intro r hr he
  exact test r (by omega) (by omega) he

set_option maxHeartbeats 1500000 in
/-- Any violation would involve two nonzero amplitudes with at least
this many distinct orbitals between them. -/
theorem obstruction {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (bad : 1 / ((k+k).choose k : ℝ) < purity Ψ) :
    ∃ r, r ≤ k ∧ Even r ∧ (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, Ψ I ≠ 0 ∧ Ψ J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J) := by
  classical
  let U := univ.filter (fun I => Ψ I ≠ 0)
  have hu : U.Nonempty := by
    by_contra h
    have hz (I) : Ψ I = 0 := by
      by_contra hi
      exact h ⟨I,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp [hz] at hn
  let size := fun v : (Fin (k+k) → Fin d) × (Fin (k+k) → Fin d) =>
    #(univ.image v.1 ∪ univ.image v.2)
  obtain ⟨⟨I,J⟩,hp,hm⟩ := exists_max_image (U ×ˢ U) size (hu.product hu)
  obtain ⟨him,hjm⟩ := mem_product.mp hp
  have hi := (mem_filter.mp him).2
  have hj := (mem_filter.mp hjm).2
  let s := size (I,J) - (k+k)
  have hs : ∀ a b, Ψ a ≠ 0 → Ψ b ≠ 0 → #(univ.image a ∪ univ.image b) ≤ k+k+s := by
    intro a b h₁ h₂
    have hh := hm (a,b) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,
      mem_filter.mpr ⟨mem_univ _,h₂⟩⟩)
    exact le_trans hh (by unfold s; omega)
  by_contra h
  refine bad.not_ge (binomial_support Ψ ha hn hs ?_)
  intro r hr hs' he
  by_contra! hfail
  have hpos : 0 < r := by
    by_contra! h0
    simp [show r=0 by omega] at hfail
  refine h ⟨r, hr, he, hfail, I, J, hi, hj, ?_⟩
  change k+k+(r+r) ≤ size (I,J)
  unfold s at hs'
  omega

/-! ## Splitting off one orbital -/

theorem mixed_trace {T : Type*} [Fintype T] (X Y : Matrix T T ℂ) :
    (∑ i, ∑ j, ‖(X * Yᴴ) i j‖^2) = ((Yᴴ * Y) * (Xᴴ * X)).trace.re := by
  have tr (M : Matrix T T ℂ) : (∑ i, ∑ j, ‖M i j‖^2) = (M * Mᴴ).trace.re := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.re_sum,← normSq_complex,Complex.ofReal_re]
  rw [tr,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem column_rdm {k d : ℕ} (X : (Fin (k+k) → Fin d) → ℂ) (hx : Antisymmetric X)
    (I J : Fin k → Fin d) :
    (∑ L : Fin k → Fin d, star (X (Fin.append L J)) * X (Fin.append L I)) = rdm X I J := by
  unfold rdm
  apply Finset.sum_congr rfl
  intro L _
  rw [← cutSwap_append X I L, ← cutSwap_append X J L]
  unfold FermionComplement.cutSwap
  rw [hx, hx]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (FermionComplement.cutFlip k k)) with he|he <;>
    rw [he] <;> simp [mul_comm]

set_option maxHeartbeats 1300000 in
theorem overlap {k d : ℕ} (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hx : Antisymmetric X) (hy : Antisymmetric Y) :
    (∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d, ‖∑ L : Fin k → Fin d,
      X (Fin.append I L) * star (Y (Fin.append J L))‖^2) =
      ∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re := by
  let M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ := fun I J => X (Fin.append I J)
  let N : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ := fun I J => Y (Fin.append I J)
  apply (mixed_trace M N).trans
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  simp only [M,N,column_rdm X hx,column_rdm Y hy]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  rw [mul_comm]
  simp only [rdm,star_sum,star_mul,star_star]

theorem image_append {k d : ℕ} (I J : Fin k → Fin d) :
    univ.image (Fin.append I J) = univ.image I ∪ univ.image J := by
  ext z
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,(Fin.append_left I J a).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,(Fin.append_right I J b).symm⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨Fin.castAdd k a,mem_univ _,Fin.append_left I J a⟩
    · obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨Fin.natAdd k b,mem_univ _,Fin.append_right I J b⟩

theorem occupied_iff {k d : ℕ} (z : Fin d) (Y : (Fin (k+k) → Fin d) → ℂ)
    (hy : Antisymmetric Y) (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f)
    (I J : Fin k → Fin d) (h : Y (Fin.append I J) ≠ 0) :
    z ∈ univ.image I ↔ z ∉ univ.image J := by
  constructor
  · intro hi hj
    obtain ⟨a,_,ha⟩ := mem_image.mp hi
    obtain ⟨b,_,hb⟩ := mem_image.mp hj
    apply h
    exact FermionReduction.zero_of_repeat hy _ (i:=Fin.castAdd k a) (j:=Fin.natAdd k b)
      (by intro eq; have e := congrArg Fin.val eq; simp at e; omega)
      (by rw [Fin.append_left,Fin.append_right,ha,hb])
  · intro hj
    have e := has _ h
    rw [image_append, mem_union] at e
    exact e.resolve_right hj

theorem empty_iff {k d : ℕ} (z : Fin d) (X : (Fin (k+k) → Fin d) → ℂ)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (I J : Fin k → Fin d) (h : X (Fin.append I J) ≠ 0) :
    z ∉ univ.image I ∧ z ∉ univ.image J := by
  have e := hno _ h
  rwa [image_append, mem_union,not_or] at e

theorem vacant_rdm {k d : ℕ} (z : Fin d) (X : (Fin (k+k) → Fin d) → ℂ)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (I J : Fin k → Fin d) (h : z ∈ univ.image I ∨ z ∈ univ.image J) :
    rdm X I J=0 := by
  apply Finset.sum_eq_zero
  intro L _
  by_contra hn
  have hi := (empty_iff z X hno I L (left_ne_zero_of_mul hn)).1
  have hj := (empty_iff z X hno J L (star_ne_zero.mp (right_ne_zero_of_mul hn))).1
  exact h.elim hi hj

theorem occupied_rdm {k d : ℕ} (z : Fin d) (Y : (Fin (k+k) → Fin d) → ℂ)
    (hy : Antisymmetric Y) (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f)
    (I J : Fin k → Fin d) (h : ¬(z ∈ univ.image I ↔ z ∈ univ.image J)) :
    rdm Y I J=0 := by
  apply Finset.sum_eq_zero
  intro L _
  by_contra hn
  have hi := occupied_iff z Y hy has I L (left_ne_zero_of_mul hn)
  have hj := occupied_iff z Y hy has J L (star_ne_zero.mp (right_ne_zero_of_mul hn))
  exact h (hi.trans hj.symm)

theorem mixed_zero {k d : ℕ} (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hy : Antisymmetric Y) (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f)
    (I J : Fin k → Fin d) (h : z ∈ univ.image I ∨ z ∉ univ.image J) :
    (∑ L : Fin k → Fin d, X (Fin.append I L) * star (Y (Fin.append J L)))=0 := by
  apply Finset.sum_eq_zero
  intro L _
  by_contra hn
  have hi := empty_iff z X hno I L (left_ne_zero_of_mul hn)
  have hj := occupied_iff z Y hy has J L (star_ne_zero.mp (right_ne_zero_of_mul hn))
  exact (h.resolve_left hi.1) (hj.mpr hi.2)

theorem squared_add (u v : ℂ) :
    ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 + 2 * (u * star v).re := by
  simpa only [Complex.normSq_eq_norm_sq,Complex.star_def] using Complex.normSq_add u v

set_option maxHeartbeats 2100000 in
theorem split_purity {k d : ℕ} (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hx : Antisymmetric X) (hy : Antisymmetric Y)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f) :
    purity (X+Y) = purity X + purity Y +
      4 * (∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re) := by
  let Z (I J : Fin k → Fin d) := ∑ L : Fin k → Fin d,
    X (Fin.append I L) * star (Y (Fin.append J L))
  have entry (I J : Fin k → Fin d) :
      rdm (X+Y) I J = rdm X I J + rdm Y I J + Z I J + star (Z J I) := by
    simp only [rdm,Pi.add_apply,Z,star_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    rw [star_add,star_mul,star_star]
    ring
  have hh (I J : Fin k → Fin d) : ‖rdm (X+Y) I J‖^2 =
      ‖rdm X I J‖^2 + ‖rdm Y I J‖^2 + 2*(rdm X I J * star (rdm Y I J)).re +
      ‖Z I J‖^2 + ‖Z J I‖^2 := by
    have hz (I J) := mixed_zero z X Y hy hno has I J
    change ∀ I J, _ → Z I J = 0 at hz
    rw [entry,← squared_add]
    by_cases hi : z ∈ univ.image I
    · by_cases hj : z ∈ univ.image J
      · simp [hz I J (Or.inl hi),hz J I (Or.inl hj)]
      · simp [hz I J (Or.inl hi),vacant_rdm z X hno I J (Or.inl hi),
          occupied_rdm z Y hy has I J (by simp [hi,hj])]
    · by_cases hj : z ∈ univ.image J
      · simp [hz J I (Or.inl hj),vacant_rdm z X hno I J (Or.inr hj),
          occupied_rdm z Y hy has I J (by simp [hi,hj])]
      · simp [hz I J (Or.inr hj),hz J I (Or.inr hi)]
  have he : (∑ I, ∑ J, ‖Z I J‖^2) = ∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re :=
    overlap X Y hx hy
  unfold purity
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  have rev : (∑ I, ∑ J, ‖Z J I‖^2) = ∑ I, ∑ J, ‖Z I J‖^2 := Finset.sum_comm
  rw [rev,he]
  ring

/- If z is always occupied, the reduced matrix has two diagonal blocks.
Each contributes exactly half of its squared Hilbert-Schmidt norm. -/
set_option maxHeartbeats 2000000 in
theorem block_mass {k d : ℕ} (z : Fin d) (Y : (Fin (k+k) → Fin d) → ℂ)
    (hy : Antisymmetric Y) (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f) :
    2 * (∑ I, ∑ J, ‖if z ∈ univ.image I then (0:ℂ) else rdm Y I J‖^2) = purity Y := by
  let M (I J : Fin k → Fin d) := if z ∈ univ.image I then (0:ℂ) else Y (Fin.append I J)
  have row (I J : Fin k → Fin d) : (∑ L, M I L * star (M J L)) =
      if z ∈ univ.image I then (0:ℂ) else rdm Y I J := by
    by_cases hi : z ∈ univ.image I
    · simp only [M,if_pos hi,zero_mul,Finset.sum_const_zero]
    by_cases hj : z ∈ univ.image J
    · simp only [M,if_neg hi,if_pos hj,star_zero,mul_zero,Finset.sum_const_zero,
        occupied_rdm z Y hy has I J (by tauto)]
    simp only [M,if_neg hi,if_neg hj,rdm]
  have col (I J : Fin k → Fin d) : (∑ L, M L I * star (M L J)) =
      if z ∈ univ.image I then rdm Y I J else (0:ℂ) := by
    by_cases hi : z ∈ univ.image I
    · rw [if_pos hi,← column_rdm Y hy]
      apply Finset.sum_congr rfl
      intro L _
      by_cases hl : z ∈ univ.image L
      · have hz : Y (Fin.append L I)=0 := by
          by_contra hn
          exact (occupied_iff z Y hy has L I hn).mp hl hi
        simp only [M,if_pos hl,hz,zero_mul,mul_zero]
      simp only [M,if_neg hl,mul_comm]
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro L _
      have hz : M L I=0 := by
        by_cases hl : z ∈ univ.image L
        · simp only [M,if_pos hl]
        simp only [M,if_neg hl]
        by_contra hn
        exact hl ((occupied_iff z Y hy has L I hn).mpr hi)
      rw [hz,zero_mul]
  have hh := gram_purity_symm M
  change (∑ I, ∑ J, ‖∑ L, M I L * star (M J L)‖^2) =
      ∑ I, ∑ J, ‖∑ L, M L I * star (M L J)‖^2 at hh
  simp_rw [row,col] at hh
  rw [two_mul]
  conv_lhs => rhs; rw [hh]
  simp only [← Finset.sum_add_distrib,purity]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  split <;> simp

theorem hs_ineq {T : Type*} [Fintype T] (X Y : T → T → ℂ) :
    (∑ I, ∑ J, (X I J * star (Y I J)).re)^2 ≤
      (∑ I, ∑ J, ‖X I J‖^2) * (∑ I, ∑ J, ‖Y I J‖^2) := by
  have ht := sum_mul_sq_le_sq_mul_sq (univ : Finset (T × T))
    (fun s => ‖X s.1 s.2‖) (fun s => ‖Y s.1 s.2‖)
  simp only [Fintype.sum_prod_type] at ht
  apply le_trans _ ht
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro I _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro J _
  simpa only [norm_mul,norm_star] using Complex.abs_re_le_norm (X I J * star (Y I J))

theorem overlap_bound {k d : ℕ} (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hy : Antisymmetric Y) (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f) :
    2 * (∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)^2 ≤ purity X * purity Y := by
  let P (I J : Fin k → Fin d) := if z ∈ univ.image I then (0:ℂ) else rdm Y I J
  have h (I J) : rdm X I J * star (P I J) = rdm X I J * star (rdm Y I J) := by
    by_cases hi : z ∈ univ.image I
    · rw [vacant_rdm z X hno I J (Or.inl hi),zero_mul,zero_mul]
    simp only [P,if_neg hi]
  have hh := hs_ineq (fun I J => rdm X I J) P
  simp_rw [h] at hh
  apply le_trans (mul_le_mul_of_nonneg_left hh zero_le_two)
  rw [← block_mass z Y hy has]
  unfold P
  change _ ≤ (∑ I, ∑ J, ‖rdm X I J‖^2) * _
  exact le_of_eq (by ring)

theorem column_overlap {T : Type*} [Fintype T] (M N : T → T → ℂ) :
    0 ≤ ∑ I, ∑ J, ((∑ L, M L I * star (M L J)) * star (∑ L, N L I * star (N L J))).re := by
  let X : Matrix T T ℂ := M
  let Y : Matrix T T ℂ := N
  have ht := mixed_trace X Y
  apply le_trans (show 0 ≤ (∑ i, ∑ j, ‖(X * Yᴴ) i j‖^2) by positivity)
  rw [ht]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,star_sum,star_mul,star_star]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  unfold X Y
  rw [mul_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

set_option maxHeartbeats 1800000 in
theorem column_split {T : Type*} [Fintype T] (M N : T → T → ℂ) :
    let U := fun I J => ∑ L, M L I * star (M L J)
    let W := fun I J => ∑ L, N L I * star (N L J)
    (∑ I, ∑ J, ‖U I J‖^2) + (∑ I, ∑ J, ‖W I J‖^2) ≤
      ∑ I, ∑ J, ‖U I J+W I J‖^2 := by
  intro U W
  simp only [squared_add,Finset.sum_add_distrib,← Finset.mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (column_overlap M N))

set_option maxHeartbeats 2400000 in
/-- If no amplitude uses two allowed half-words, compression of the
marginal to the allowed rows and columns captures at most half the purity. -/
theorem compress {k d : ℕ} (X : (Fin (k+k) → Fin d) → ℂ) (hx : Antisymmetric X)
    (S : Finset (Fin k → Fin d))
    (hmiss : ∀ I ∈ S, ∀ J ∈ S, X (Fin.append I J)=0) :
    2 * (∑ I, ∑ J, ‖if I ∈ S ∧ J ∈ S then rdm X I J else (0:ℂ)‖^2) ≤ purity X := by
  let M := fun I J => if I ∈ S then X (Fin.append I J) else 0
  let N := fun I J => if I ∈ S then 0 else X (Fin.append I J)
  let U := fun I J => ∑ L, M L I * star (M L J)
  let W := fun I J => ∑ L, N L I * star (N L J)
  let C := fun I J => if I ∈ S ∧ J ∈ S then rdm X I J else (0:ℂ)
  have he (I J) : U I J + W I J = rdm X I J := by
    unfold U W
    rw [← Finset.sum_add_distrib,← column_rdm X hx]
    apply Finset.sum_congr rfl
    intro L _
    by_cases h : L ∈ S <;> simp [M,N,h,mul_comm]
  have hr (I J) : (∑ L, M I L * star (M J L))= C I J := by
    by_cases h : I ∈ S <;> by_cases g : J ∈ S <;> simp [M,C,h,g,rdm]
  have hu : (∑ I, ∑ J, ‖C I J‖^2) = (∑ I, ∑ J, ‖U I J‖^2) := by
    simp_rw [← hr]
    exact gram_purity_symm M
  have hw : (∑ I, ∑ J, ‖C I J‖^2) ≤ (∑ I, ∑ J, ‖W I J‖^2) := by
    apply Finset.sum_le_sum
    intro I _
    apply Finset.sum_le_sum
    intro J _
    unfold C
    split
    · next h =>
      have hz : U I J = 0 := by
        apply Finset.sum_eq_zero
        intro L _
        by_cases hl : L ∈ S
        · simp [M,hl,hmiss L hl I h.1]
        simp [M,hl]
      rw [← he,hz,zero_add]
    · simp
  have hh : (∑ I, ∑ J, ‖U I J‖^2) + (∑ I, ∑ J, ‖W I J‖^2) ≤
      ∑ I, ∑ J, ‖U I J+W I J‖^2 := column_split M N
  simp_rw [he] at hh
  rw [two_mul]
  exact le_trans (add_le_add hu.le hw) hh

/- An excessive overlap forces an occupied configuration for X whose
two halves occur separately among the occupied configurations for Y. -/
set_option maxHeartbeats 2300000 in
theorem double_cover {k d : ℕ} (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hx : Antisymmetric X) (hy : Antisymmetric Y)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f)
    (big : purity X * purity Y < 4 * (∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)^2) :
    (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
      Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) := by
  classical
  by_contra ht
  let S := univ.filter (fun I : Fin k → Fin d => ∃ K : Fin k → Fin d, Y (Fin.append I K) ≠ 0)
  have miss : ∀ I ∈ S, ∀ J ∈ S, X (Fin.append I J)=0 := by
    intro I hi J hj
    obtain ⟨K,hk⟩ := (mem_filter.mp hi).2
    obtain ⟨L,hl⟩ := (mem_filter.mp hj).2
    by_contra hn
    exact ht ⟨I,J,K,L,hn,hk,hl⟩
  let U := fun I J => if I ∈ S ∧ J ∈ S then rdm X I J else (0:ℂ)
  let W := fun I J => if z ∈ univ.image I then (0:ℂ) else rdm Y I J
  have he (I J) : U I J * star (W I J)=rdm X I J * star (rdm Y I J) := by
    unfold U W
    by_cases h : I ∈ S ∧ J ∈ S
    · rw [if_pos h]
      by_cases hi : z ∈ univ.image I
      · rw [vacant_rdm z X hno I J (Or.inl hi),zero_mul,zero_mul]
      rw [if_neg hi]
    have hz : rdm Y I J = 0 := by
      apply Finset.sum_eq_zero
      intro L _
      by_contra hl
      exact h ⟨mem_filter.mpr ⟨mem_univ _,L,left_ne_zero_of_mul hl⟩,
        mem_filter.mpr ⟨mem_univ _,L,star_ne_zero.mp (right_ne_zero_of_mul hl)⟩⟩
    rw [if_neg h,hz,star_zero,zero_mul,mul_zero]
  have h₁ : 2 * (∑ I, ∑ J, ‖U I J‖^2) ≤ purity X := compress X hx S miss
  have h₂ : 2 * (∑ I, ∑ J, ‖W I J‖^2) = purity Y := block_mass z Y hy has
  have h := hs_ineq U W
  simp_rw [he] at h
  apply big.not_ge
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [← h₂]
  linear_combination 2 * (∑ I, ∑ J, ‖W I J‖^2) * h₁

theorem large_overlap {a b B P Q t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 0 < B) (hQ : 0 ≤ Q)
    (hs : B * P ≤ a^2) (ht : B * Q ≤ b^2) (hot : a*b < 2*B*t) :
    P*Q < 4*t^2 := by
  have he := pow_lt_pow_left₀ hot (mul_nonneg ha hb) (show (2:ℕ) ≠ 0 by decide)
  have hm := mul_le_mul hs ht (mul_nonneg hB.le hQ) (sq_nonneg _)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg B)
  nlinarith only [he,hm]

/- Here a,b are the two masses, P,Q the two purities times the central
binomial coefficient and Z twice that coefficient times the overlap. -/
set_option maxHeartbeats 1300000 in
theorem near_boundary {a b P Q Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : P ≤ a^2) (hy : Q ≤ b^2)
    (hcs : Z^2 ≤ 2*P*Q) (hbad : (a+b)^2 < P+Q+2*Z) :
    3*a^2*b^2 < 2*(P*b^2+Q*a^2) ∧ a*b < Z ∧ (a^2-P)*(b^2-Q)<(Z-a*b)^2 := by
  have hot : a*b < Z := by nlinarith
  have hs : (a^2-P)+(b^2-Q) < 2*(Z-a*b) := by nlinarith
  have hsq := pow_lt_pow_left₀ hs (add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    (show (2:ℕ) ≠ 0 by decide)
  have he : (a^2-P)*(b^2-Q)<(Z-a*b)^2 := by
    nlinarith only [hsq,sq_nonneg ((a^2-P)-(b^2-Q))]
  have hl : (a^2-P)*(b^2-Q) ≤ (a*b)^2 := by
    rw [mul_pow]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have ht : (a^2-P)*(b^2-Q) ≤ a*b*(Z-a*b) := by
    rcases le_total (Z-a*b) (a*b) with h|h
    · nlinarith only [he,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hot.le)]
    · nlinarith only [hl,mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)]
  refine ⟨?_,hot,he⟩
  nlinarith only [he,ht,hcs]

theorem normalize_purity {k d : ℕ} (X : (Fin (k+k) → Fin d) → ℂ) (c : ℂ) :
    purity (fun f => c * X f) = (‖c‖^2)^2 * purity X := by
  have e (I J : Fin k → Fin d) :
      rdm (fun f => c * X f) I J = c * star c * rdm X I J := by
    simp only [rdm,Finset.mul_sum,star_mul]
    apply Finset.sum_congr rfl
    intro L _
    ring
  simp only [purity,e,norm_mul,norm_star,← sq ‖c‖]
  simp only [mul_pow,Finset.mul_sum]

theorem mass_scale {n d : ℕ} (X : (Fin n → Fin d) → ℂ) (c : ℂ) :
    (∑ f, ‖c * X f‖^2) = ‖c‖^2 * ∑ f, ‖X f‖^2 := by
  simp only [norm_mul,mul_pow,Finset.mul_sum]

theorem mass_pos {n d : ℕ} (X : (Fin n → Fin d) → ℂ)
    {I : Fin n → Fin d} (hi : X I ≠ 0) : 0 < ∑ f, ‖X f‖^2 :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨I,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem inv_mass (a : ℝ) (ha : 0 < a) :
    ‖((Real.sqrt a:ℝ):ℂ)⁻¹‖^2 = a⁻¹ := by
  rw [norm_inv,inv_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ha.le]

theorem projection {n d : ℕ} (p : Finset (Fin d) → Prop) [DecidablePred p]
    (U : (Fin n → Fin d) → ℂ) (hu : Antisymmetric U) :
    Antisymmetric (fun f => if p (univ.image f) then U f else 0) := by
  intro σ f
  have he : univ.image (f ∘ σ)=univ.image f := by
    ext z
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨σ i,mem_univ _,rfl⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨σ.symm i,mem_univ _,by simp⟩
  dsimp only
  rw [he,hu]
  split <;> simp only [mul_zero]

theorem smaller {n d : ℕ} (p : Finset (Fin d) → Prop) [DecidablePred p]
    (U : (Fin n → Fin d) → ℂ) {J} (hj : U J ≠ 0) (hn : ¬ p (univ.image J)) :
    (univ.filter (fun f => (if p (univ.image f) then U f else 0) ≠ 0)) ⊂
      (univ.filter (fun f => U f ≠ 0)) := by
  constructor
  · intro f hf
    have h := (mem_filter.mp hf).2
    split at h
    · exact mem_filter.mpr ⟨mem_univ _,h⟩
    contradiction
  · intro h
    have hh := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hj⟩))).2
    exact hh (if_neg hn)

theorem split_mass {n d : ℕ} (z : Fin d) (X Y : (Fin n → Fin d) → ℂ)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f) :
    (∑ f, ‖(X+Y) f‖^2) = (∑ f, ‖X f‖^2) + ∑ f, ‖Y f‖^2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hx : X f = 0
  · simp [hx]
  have hy : Y f = 0 := by
    by_contra hn
    exact hno f hx (has f hn)
  simp [hy]

theorem separate {n d : ℕ} (I J : Fin n → Fin d)
    (h : n < #(univ.image I ∪ univ.image J)) :
    ∃ z, z ∉ univ.image I ∧ z ∈ univ.image J := by
  by_contra! hno
  have he : univ.image J ⊆ univ.image I := by
    intro z hz
    by_contra hi
    exact hno z hi hz
  rw [union_eq_left.mpr he] at h
  have hh : #(univ.image I) ≤ n := by simpa using card_image_le (s:=univ) (f:=I)
  exact h.not_ge hh

set_option maxHeartbeats 1600000 in
/-- Reduce to a counterexample of smallest support. Every unnormalized
alternating vector with strictly smaller support satisfies the bound. -/
theorem minimize {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (bad : 1 / ((k+k).choose k : ℝ) < purity Ψ) :
    ∃ U : (Fin (k+k) → Fin d) → ℂ, Antisymmetric U ∧ (∑ f, ‖U f‖^2)=1 ∧
      1 / ((k+k).choose k : ℝ) < purity U ∧ (∀ f, U f ≠ 0 → Ψ f ≠ 0) ∧
      ∀ X : (Fin (k+k) → Fin d) → ℂ, Antisymmetric X → (∃ i, X i ≠ 0) →
        (univ.filter (fun f => X f ≠ 0)) ⊂ (univ.filter (fun f => U f ≠ 0)) →
        ((k+k).choose k : ℝ) * purity X ≤ (∑ f, ‖X f‖^2)^2 := by
  classical
  let cnt := fun X : (Fin (k+k) → Fin d) → ℂ => #(univ.filter (fun f => X f ≠ 0))
  let p := fun n => ∃ X : (Fin (k+k) → Fin d) → ℂ,
    Antisymmetric X ∧ (∑ f, ‖X f‖^2)=1 ∧ 1 / ((k+k).choose k : ℝ) < purity X ∧
    (∀ f, X f ≠ 0 → Ψ f ≠ 0) ∧ cnt X=n
  have hex : ∃ n, p n := ⟨cnt Ψ,Ψ,ha,hn,bad,fun _ h => h,rfl⟩
  obtain ⟨U,hu,hun,hb,hsupp,he⟩ := Nat.find_spec hex
  refine ⟨U,hu,hun,hb,hsupp,?_⟩
  rintro X hx ⟨i,hi⟩ hss
  let a := ∑ f, ‖X f‖^2
  have hpos : 0 < a := mass_pos X hi
  let c : ℂ := ((Real.sqrt a:ℝ):ℂ)⁻¹
  have hc : ‖c‖^2=a⁻¹ := inv_mass a hpos
  let W := fun f => c * X f
  have hw : Antisymmetric W := by
    intro σ f
    unfold W
    rw [hx]
    ring
  have hwn : ∑ f, ‖W f‖^2=1 := by
    unfold W
    rw [mass_scale,hc]
    exact inv_mul_cancel₀ hpos.ne'
  have hcW : cnt W < Nat.find hex := by
    rw [← he]
    apply lt_of_le_of_lt _ (card_lt_card hss)
    apply card_le_card
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul (mem_filter.mp hf).2⟩
  have hB : 0 < ((k+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  by_contra! h
  apply Nat.find_min hex hcW
  have hsub : ∀ f, W f ≠ 0 → Ψ f ≠ 0 := by
    intro f hf
    apply hsupp
    exact (mem_filter.mp (hss.1 (mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul hf⟩))).2
  refine ⟨W,hw,hwn,?_,hsub,rfl⟩
  unfold W
  rw [normalize_purity,hc,inv_pow,← div_eq_inv_mul]
  apply (div_lt_div_iff₀ hB (by positivity)).mpr
  rw [one_mul,mul_comm (purity X)]
  exact h

set_option maxHeartbeats 1400000 in
theorem merge_bound {k d : ℕ} (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hx : Antisymmetric X) (hy : Antisymmetric Y)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f)
    (hs : ((k+k).choose k : ℝ) * purity X ≤ (∑ f, ‖X f‖^2)^2)
    (ht : ((k+k).choose k : ℝ) * purity Y ≤ (∑ f, ‖Y f‖^2)^2)
    (test :
      (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
        Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
      let B : ℝ := ((k+k).choose k : ℝ)
      let a := ∑ f, ‖X f‖^2
      let b := ∑ f, ‖Y f‖^2
      let P := B * purity X
      let Q := B * purity Y
      let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
      P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
      a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q)) :
    ((k+k).choose k : ℝ) * purity (X+Y) ≤ (∑ f, ‖(X+Y) f‖^2)^2 := by
  rw [split_mass z X Y hno has,split_purity z X Y hx hy hno has]
  by_contra! h
  let B : ℝ := ((k+k).choose k : ℝ)
  let a := ∑ f, ‖X f‖^2
  let b := ∑ f, ‖Y f‖^2
  let P := B * purity X
  let Q := B * purity Y
  let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
  have hm : (a+b)^2 < P+Q+2*Z := by
    unfold a b P Q Z B
    linarith
  have hc : Z^2 ≤ 2*P*Q := by
    have hu := overlap_bound z X Y hy hno has
    unfold Z P Q
    linear_combination 2*B^2 * hu
  have hp : 0 ≤ P := by unfold P B purity; positivity
  have hq : 0 ≤ Q := by unfold Q B purity; positivity
  obtain ⟨hb,ho,hf⟩ := near_boundary (a:=a) (b:=b) (by unfold a; positivity)
    (by unfold b; positivity) hp hq hs ht hc hm
  have hB : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  have hc' := large_overlap (a:=a) (b:=b) (B:=B) (by unfold a; positivity)
    (by unfold b; positivity) hB (by unfold purity; positivity) hs ht ho
  exact hf.not_ge (test (double_cover z X Y hx hy hno has hc') hs ht hb ho)

theorem forbidden_distance {k r : ℕ} (hr : r ≤ k) (he : Even r)
    (ht : (k+k).choose (r+r) < (k+r).choose r * k.choose r) :
    k < (r+r-1)*(r+r) := by
  by_contra! h
  have h₁ := middle_small k (r+r) (by omega) h
  have h₂ : (-1:ℝ)^k * JohnsonGenerating.ev (k+k-(r+r)) (r+r) (r+r) k ≤ ((k+k).choose k : ℝ) := by
    apply le_trans (le_abs_self _)
    rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ((k+k).choose (r+r):ℝ))
  rw [central_even k r hr, he.neg_one_pow,one_mul,mul_assoc,mul_comm _ (((k+k).choose k):ℝ)] at h₃
  have hb : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  exact ht.not_ge (by exact_mod_cast (le_of_mul_le_mul_left h₃ hb))

set_option maxHeartbeats 2600000 in
/-- It suffices to control the mixed overlap of two charge sectors that
are individually within the bound, have high total normalized purity
and contain a pair of well-separated configurations. -/
theorem supported_frontier {k d w : ℕ}
    (low : ∀ r, r+r < w → Even r → (k+r).choose r * k.choose r ≤ (k+k).choose (r+r))
    (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (test :
      ∀ z : Fin d, ∀ X Y : (Fin (k+k) → Fin d) → ℂ,
      Antisymmetric X → Antisymmetric Y →
      (∀ f, X f ≠ 0 → z ∉ univ.image f) → (∀ f, Y f ≠ 0 → z ∈ univ.image f) →
      (∀ f, X f ≠ 0 ∨ Y f ≠ 0 → Ψ f ≠ 0) →
      (∃ r, r ≤ k ∧ Even r ∧ w ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
        (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
        ∃ I J, X I ≠ 0 ∧ Y J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
      (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
        Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
      let B : ℝ := ((k+k).choose k : ℝ)
      let a := ∑ f, ‖X f‖^2
      let b := ∑ f, ‖Y f‖^2
      let P := B * purity X
      let Q := B * purity Y
      let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
      P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
      a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q))
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((k+k).choose k : ℝ) := by
  by_contra! h
  obtain ⟨U,hu,hun,hb,hsupp,hmin⟩ := minimize Ψ ha hn h
  obtain ⟨r,hr,he,ht,I,J,hi,hj,hs⟩ := obstruction U hu hun hb
  have hw : w ≤ r+r := le_of_not_gt (fun hl => ht.not_ge (low r hl he))
  have hk := forbidden_distance hr he ht
  have hp : 0 < r := by
    by_contra! h0
    simp [show r=0 by omega] at ht
  obtain ⟨z,hzi,hzj⟩ := separate I J (by omega)
  let X := fun f => if z ∉ univ.image f then U f else 0
  let Y := fun f => if z ∈ univ.image f then U f else 0
  have hx : Antisymmetric X := projection (fun S => z ∉ S) U hu
  have hy : Antisymmetric Y := projection (fun S => z ∈ S) U hu
  have xi : X I ≠ 0 := by unfold X; rwa [if_pos hzi]
  have yj : Y J ≠ 0 := by unfold Y; rwa [if_pos hzj]
  have hno : ∀ f, X f ≠ 0 → z ∉ univ.image f := by
    intro f hf hf'
    exact hf (if_neg (not_not.mpr hf'))
  have has : ∀ f, Y f ≠ 0 → z ∈ univ.image f := by
    intro f hf
    by_contra hf'
    exact hf (if_neg hf')
  have h₁ := hmin X hx ⟨I,xi⟩ (smaller (fun S => z ∉ S) U hj (not_not.mpr hzj))
  have h₂ := hmin Y hy ⟨J,yj⟩ (smaller (fun S => z ∈ S) U hi hzi)
  have hsub : ∀ f, X f ≠ 0 ∨ Y f ≠ 0 → Ψ f ≠ 0 := by
    intro f hf
    apply hsupp
    intro he'
    simp [X,Y,he'] at hf
  have hc := merge_bound z X Y hx hy hno has h₁ h₂
    (test z X Y hx hy hno has hsub ⟨r,hr,he,hw,hk,ht,I,J,xi,yj,hs⟩)
  have eq : X + Y = U := by
    funext f
    simp only [Pi.add_apply,X,Y]
    by_cases hz : z ∈ univ.image f
    · simp only [if_neg (not_not.mpr hz),if_pos hz,zero_add]
    · simp only [if_neg hz, if_pos hz, add_zero]
  rw [eq,hun,one_pow,mul_comm] at hc
  have hB : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  exact hb.not_ge ((le_div_iff₀ hB).mpr hc)


theorem frontier {k d w : ℕ}
    (low : ∀ r, r+r < w → Even r → (k+r).choose r * k.choose r ≤ (k+k).choose (r+r))
    (test :
      ∀ z : Fin d, ∀ X Y : (Fin (k+k) → Fin d) → ℂ,
      Antisymmetric X → Antisymmetric Y →
      (∀ f, X f ≠ 0 → z ∉ univ.image f) → (∀ f, Y f ≠ 0 → z ∈ univ.image f) →
      (∃ r, r ≤ k ∧ Even r ∧ w ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
        (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
        ∃ I J, X I ≠ 0 ∧ Y J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
      (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
        Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
      let B : ℝ := ((k+k).choose k : ℝ)
      let a := ∑ f, ‖X f‖^2
      let b := ∑ f, ‖Y f‖^2
      let P := B * purity X
      let Q := B * purity Y
      let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
      P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
      a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q))
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((k+k).choose k : ℝ) :=
  supported_frontier low Ψ (fun z X Y hx hy hno has _ => test z X Y hx hy hno has) ha hn

theorem three_configurations {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (h : 1 / ((k+k).choose k : ℝ) < purity Ψ) :
    ∃ (I J K L : Fin k → Fin d) (z : Fin d),
      Ψ (Fin.append I J) ≠ 0 ∧ Ψ (Fin.append I K) ≠ 0 ∧ Ψ (Fin.append J L) ≠ 0 ∧
      z ∉ univ.image (Fin.append I J) ∧ z ∈ univ.image K ∧ z ∈ univ.image L := by
  by_contra ht
  apply h.not_ge
  refine supported_frontier (w:=0) (fun _ hw => by omega) Ψ ?_ ha hn
  rintro z X Y _ _ hno has hs _ ⟨I,J,K,L,hi,hj,hk⟩
  exfalso
  refine ht ⟨I,J,K,L,z,hs _ (.inl hi),hs _ (.inr hj),hs _ (.inr hk),hno _ hi,?_⟩
  have hx := hno _ hi
  have hy := has _ hj
  have hz := has _ hk
  rw [image_append,mem_union] at hx hy hz
  tauto

set_option maxHeartbeats 1500000 in
/-- Each counterexample has a clique of 2k+1 orbitals in its co-occurrence
graph. In fact three nonzero configurations witness every pair in the clique. -/
theorem large_clique {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (h : 1 / ((k+k).choose k : ℝ) < purity Ψ) :
    ∃ S : Finset (Fin d), #S = k+k+1 ∧
      ∀ x ∈ S, ∀ y ∈ S, ∃ f, Ψ f ≠ 0 ∧ x ∈ univ.image f ∧ y ∈ univ.image f := by
  obtain ⟨I,J,K,L,z,hi,hj,hk,hz,hkz,hlz⟩ := three_configurations Ψ ha hn h
  let T := univ.image (Fin.append I J)
  have he (x) (hx : x ∈ insert z T) :
      ∃ f, Ψ f ≠ 0 ∧ x ∈ univ.image f ∧ z ∈ univ.image f := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨_,hj,by rw [image_append]; exact mem_union_right _ hkz,
        by rw [image_append]; exact mem_union_right _ hkz⟩
    unfold T at hx
    rw [image_append,mem_union] at hx
    rcases hx with hx|hx
    · exact ⟨_,hj,by rw [image_append]; exact mem_union_left _ hx,
        by rw [image_append]; exact mem_union_right _ hkz⟩
    · exact ⟨_,hk,by rw [image_append]; exact mem_union_left _ hx,
        by rw [image_append]; exact mem_union_right _ hlz⟩
  refine ⟨insert z T,?_,?_⟩
  · have hin : Function.Injective (Fin.append I J) := by
      intro i j hh
      by_contra hij
      exact hi (FermionReduction.zero_of_repeat ha _ hij hh)
    unfold T
    rw [card_insert_of_notMem hz,card_image_of_injective _ hin,card_univ,Fintype.card_fin]
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hxt
  · obtain ⟨f,hf,hyf,hzf⟩ := he y hy
    exact ⟨f,hf,hzf,hyf⟩
  rcases mem_insert.mp hy with rfl|hyt
  · exact he x hx
  exact ⟨_,hi,hxt,hyt⟩

/-- Any number of orbitals is permitted if they can be partitioned
into 2k groups with at most one occupied orbital in each group. -/
theorem one_per_group {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (c : Fin d → Fin (k+k))
    (h : ∀ f, Ψ f ≠ 0 → ∀ x ∈ univ.image f, ∀ y ∈ univ.image f, c x = c y → x = y) :
    purity Ψ ≤ 1 / ((k+k).choose k : ℝ) := by
  by_contra! hbad
  obtain ⟨S,hs,hc⟩ := large_clique Ψ ha hn hbad
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=c) (t:=univ) (s:=S) (by rw [hs,card_univ,Fintype.card_fin]; omega) (fun _ _ => mem_univ _)
  obtain ⟨f,hf,hix,hiy⟩ := hc x hx y hy
  exact hxy (h f hf x hix y hiy he)

/-- Some useful uniform ranges of the exact test, with no sparsity
assumption on the amplitudes. -/
theorem extra_orbitals {k d : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1)
    (h : (34 ≤ k ∧ d ≤ k+k+15) ∨ (47 ≤ k ∧ d ≤ k+k+19) ∨ (61 ≤ k ∧ d ≤ k+k+23)) :
    purity Ψ ≤ 1 / ((k+k).choose k : ℝ) := by
  by_contra! hbad
  obtain ⟨r,_,he,ht,I,J,_,_,hs⟩ := obstruction Ψ ha hn hbad
  have hh := hs.trans (card_le_univ _)
  rw [Fintype.card_fin] at hh
  apply ht.not_ge
  rcases h with ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩
  · exact test_15 hl (by omega) he
  · exact test_19 hl (by omega) he
  · exact test_23 hl (by omega) he

theorem scale_anti {n d : ℕ} (X : (Fin n → Fin d) → ℂ) (hx : Antisymmetric X) (c : ℂ) :
    Antisymmetric (fun f => c * X f) := by
  intro σ f
  dsimp only
  rw [hx]
  ring

theorem hom_bound {k d : ℕ}
    (bound : ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+k).choose k : ℝ))
    (X : (Fin (k+k) → Fin d) → ℂ) (hx : Antisymmetric X) :
    ((k+k).choose k : ℝ) * purity X ≤ (∑ f, ‖X f‖^2)^2 := by
  by_cases hn : ∃ i, X i ≠ 0
  · obtain ⟨i,hi⟩ := hn
    let a := ∑ f, ‖X f‖^2
    have hpos : 0 < a := mass_pos X hi
    let c : ℂ := ((Real.sqrt a:ℝ):ℂ)⁻¹
    have hc : ‖c‖^2=a⁻¹ := inv_mass a hpos
    have h := bound _ (scale_anti X hx c) (by rw [mass_scale,hc]; exact inv_mul_cancel₀ hpos.ne')
    rw [normalize_purity,hc,inv_pow,← div_eq_inv_mul] at h
    have hB : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
    have ht := (div_le_div_iff₀ (by positivity) hB).mp h
    rwa [mul_comm (purity X),one_mul] at ht
  · push Not at hn
    simp [purity,rdm,hn]

theorem quadrant {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 < z)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2*u*v*z ≤ p*u^2+q*v^2) : z^2 ≤ p*q := by
  rcases hp.eq_or_lt with he|hpos
  · subst p
    have ht := h (q+1) z (by positivity) hz.le
    nlinarith only [ht,mul_nonneg hq (sq_nonneg z),sq_pos_of_pos hz]
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith only [h z p hz.le hp]

theorem rdm_scale {k d : ℕ} (X : (Fin (k+k) → Fin d) → ℂ) (c : ℂ)
    (I J : Fin k → Fin d) :
    rdm (fun f => c * X f) I J = ((‖c‖^2:ℝ):ℂ) * rdm X I J := by
  rw [normSq_complex]
  simp only [rdm,Finset.mul_sum,star_mul]
  apply Finset.sum_congr rfl
  intro L _
  ring

theorem cross_scale {k d : ℕ} (X Y : (Fin (k+k) → Fin d) → ℂ) (c e : ℂ) :
    (∑ I, ∑ J, (rdm (fun f => c * X f) I J * star (rdm (fun f => e * Y f) I J)).re) =
      ‖c‖^2 * ‖e‖^2 * (∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re) := by
  simp only [Finset.mul_sum,rdm_scale,star_mul, Complex.star_def,
    Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  ring


set_option maxHeartbeats 2600000 in
/-- The converse requires no distance or high-purity hypotheses. Apply
the bound to every reweighting of the two occupation sectors. -/
theorem necessary {k d : ℕ}
    (bound : ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+k).choose k : ℝ))
    (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hx : Antisymmetric X) (hy : Antisymmetric Y)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f) :
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q) := by
  intro B a b P Q Z hot
  apply quadrant (sub_nonneg.mpr (hom_bound bound X hx))
    (sub_nonneg.mpr (hom_bound bound Y hy)) (sub_pos.mpr hot)
  intro u v hu hv
  let c : ℂ := ↑(Real.sqrt u)
  let e : ℂ := ↑(Real.sqrt v)
  have hc : ‖c‖^2=u := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hu]
  have he : ‖e‖^2=v := by
    unfold e
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hv]
  let U := fun f => c * X f
  let V := fun f => e * Y f
  have ha : Antisymmetric U := scale_anti X hx c
  have hb : Antisymmetric V := scale_anti Y hy e
  have h₁ : ∀ f, U f ≠ 0 → z ∉ univ.image f := fun f h => hno f (right_ne_zero_of_mul h)
  have h₂ : ∀ f, V f ≠ 0 → z ∈ univ.image f := fun f h => has f (right_ne_zero_of_mul h)
  have hs : Antisymmetric (U + V) := by
    intro σ f
    rw [Pi.add_apply,Pi.add_apply,ha,hb,mul_add]
  have hm := hom_bound bound (U+V) hs
  rw [split_mass z U V h₁ h₂,split_purity z U V ha hb h₁ h₂] at hm
  unfold U V at hm
  rw [mass_scale,mass_scale,normalize_purity,normalize_purity,cross_scale,hc,he] at hm
  unfold Z a b B
  linear_combination hm

end ExteriorCuts

namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1

open ExteriorCuts Finset

/- Each pair X,Y is separated by occupation of a single orbital z.
Here a and b are their squared norms. The high-purity condition says
that P/a² + Q/b² exceeds 3/2. If the overlap is at most ab in these
units then recombination is harmless. Otherwise the determinant test
is exactly the condition obtained by rescaling the two amplitudes.
The necessary direction is supplied separately in ExteriorCuts.necessary. -/

/-- First finite gap, after removing k=39. -/
def H1 : Prop := ∀ d k : ℕ, 34 ≤ k → k ≤ 38 → k+k ≤ d →
    ∀ z : Fin d, ∀ X Y : (Fin (k+k) → Fin d) → ℂ,
    Antisymmetric X → Antisymmetric Y →
    (∀ f, X f ≠ 0 → z ∉ univ.image f) → (∀ f, Y f ≠ 0 → z ∈ univ.image f) →
    (∃ r, r ≤ k ∧ Even r ∧ 16 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, X I ≠ 0 ∧ Y J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
    (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
      Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
    a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q)

/-- Second finite gap. -/
def H2 : Prop := ∀ d k : ℕ, 47 ≤ k → k ≤ 55 → k+k ≤ d →
    ∀ z : Fin d, ∀ X Y : (Fin (k+k) → Fin d) → ℂ,
    Antisymmetric X → Antisymmetric Y →
    (∀ f, X f ≠ 0 → z ∉ univ.image f) → (∀ f, Y f ≠ 0 → z ∈ univ.image f) →
    (∃ r, r ≤ k ∧ Even r ∧ 20 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, X I ≠ 0 ∧ Y J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
    (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
      Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
    a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q)

/-- This interval is separated so the finite tests announced by
@bigdog69-lab in note #3397622 can be used via necessary and FermionJoint.single. -/
def H3 : Prop := ∀ d k : ℕ, 56 ≤ k → k ≤ 72 → k+k ≤ d →
    ∀ z : Fin d, ∀ X Y : (Fin (k+k) → Fin d) → ℂ,
    Antisymmetric X → Antisymmetric Y →
    (∀ f, X f ≠ 0 → z ∉ univ.image f) → (∀ f, Y f ≠ 0 → z ∈ univ.image f) →
    (∃ r, r ≤ k ∧ Even r ∧ 20 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, X I ≠ 0 ∧ Y J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
    (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
      Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
    a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q)

/-- Unbounded tail. The binomial obstruction also grows with k. -/
def H4 : Prop := ∀ d k : ℕ, 73 ≤ k → k+k ≤ d →
    ∀ z : Fin d, ∀ X Y : (Fin (k+k) → Fin d) → ℂ,
    Antisymmetric X → Antisymmetric Y →
    (∀ f, X f ≠ 0 → z ∉ univ.image f) → (∀ f, Y f ≠ 0 → z ∈ univ.image f) →
    (∃ r, r ≤ k ∧ Even r ∧ 24 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, X I ≠ 0 ∧ Y J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
    (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
      Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0) →
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    P ≤ a^2 → Q ≤ b^2 → 3*a^2*b^2 < 2*(P*b^2+Q*a^2) →
    a*b < Z → (Z-a*b)^2 ≤ (a^2-P)*(b^2-Q)

theorem main : H1 → H2 → H3 → H4 → OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3.H4 := by
  intro h₁ h₂ h₃ h₄ d k hr hd Ψ ha hn
  by_cases h : k=39
  · subst k
    exact balanced39 Ψ ha hn
  rcases hr with ⟨hl,hu⟩|hl
  · exact frontier (w:=16) (fun _ hw => test_15 hl (by omega)) (h₁ d k hl (by omega) hd)
      Ψ ha hn
  by_cases hu : k ≤ 55
  · exact frontier (w:=20) (fun _ hw => test_19 hl (by omega)) (h₂ d k hl hu hd) Ψ ha hn
  by_cases hm : k ≤ 72
  · exact frontier (w:=20) (fun _ hw => test_19 hl (by omega)) (h₃ d k (by omega) hm hd) Ψ ha hn
  exact frontier (w:=24) (fun _ hw => test_23 (by omega) (by omega))
    (h₄ d k (by omega) hd) Ψ ha hn

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1
