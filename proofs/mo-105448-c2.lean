import OMAStatements.S_mo_105448_c2

/- The count follows Garvan, Kim and Stanton, Cranks and t-cores (1990),
Theorem 4 and equations (5.2) and (5.3). The centered five squares are
Dehaye's change of variables in the question. We use the finite Gaussian
binomial identity and a charge shift for the theta series, then derive
Ramanujan's Lambert identity by the theta addition formula. -/

namespace OMA.P_mo_105448_c2

open OMA.S_mo_105448_c2

def v₀ (z : Vec) := -5*(z.1+z.2.1+z.2.2.1+z.2.2.2)-10

def v₁ (z : Vec) := 5*z.1+1
def v₂ (z : Vec) := 5*z.2.1+2
def v₃ (z : Vec) := 5*z.2.2.1+3
def v₄ (z : Vec) := 5*z.2.2.2+4

theorem square_identity (z : Vec) :
    10*value z = v₀ z ^ 2 + v₁ z ^ 2 + v₂ z ^ 2 + v₃ z ^ 2 + v₄ z ^ 2 := by
  unfold value Q v₀ v₁ v₂ v₃ v₄
  ring

theorem positive (z : Vec) : 0 < value z := by
  have h : v₁ z ≠ 0 := by unfold v₁; omega
  nlinarith [square_identity z,sq_pos_of_ne_zero h,sq_nonneg (v₀ z),sq_nonneg (v₂ z),
    sq_nonneg (v₃ z),sq_nonneg (v₄ z)]

theorem coord_bound {t a n : ℤ} (ht : 1 ≤ t) (ht' : t ≤ 4) (hn : 0 ≤ n)
    (hs : (5*a+t)^2 ≤ 10*n) : - (n+1) ≤ a ∧ a ≤ n+1 := by
  have h1 : (5*a+t)^2 ≥ 0 := sq_nonneg _
  have h2 : -5*(n+1) ≤ 5*a+t ∧ 5*a+t ≤ 5*(n+1) := by
    constructor <;> nlinarith [sq_nonneg n]
  omega

theorem solution_bound {n : ℕ} {z : Vec} (hz : z ∈ sols n) :
    z ∈ (Set.Icc (-(n:ℤ)-1) (n+1)) ×ˢ (Set.Icc (-(n:ℤ)-1) (n+1)) ×ˢ
      (Set.Icc (-(n:ℤ)-1) (n+1)) ×ˢ (Set.Icc (-(n:ℤ)-1) (n+1)) := by
  have h : value z = (n:ℤ) := hz
  have h1 := square_identity z
  rw [h] at h1
  have h2 : v₁ z ^ 2 ≤ 10*n := by nlinarith [sq_nonneg (v₀ z),sq_nonneg (v₂ z),sq_nonneg (v₃ z),sq_nonneg (v₄ z)]
  have h3 : v₂ z ^ 2 ≤ 10*n := by nlinarith [sq_nonneg (v₀ z),sq_nonneg (v₁ z),sq_nonneg (v₃ z),sq_nonneg (v₄ z)]
  have h4 : v₃ z ^ 2 ≤ 10*n := by nlinarith [sq_nonneg (v₀ z),sq_nonneg (v₁ z),sq_nonneg (v₂ z),sq_nonneg (v₄ z)]
  have h5 : v₄ z ^ 2 ≤ 10*n := by nlinarith [sq_nonneg (v₀ z),sq_nonneg (v₁ z),sq_nonneg (v₂ z),sq_nonneg (v₃ z)]
  rw [show -(n:ℤ)-1 = -((n:ℤ)+1) by ring]
  exact ⟨coord_bound (t := 1) (by decide) (by decide) (by positivity) h2,
    coord_bound (t := 2) (by decide) (by decide) (by positivity) h3,
    coord_bound (t := 3) (by decide) (by decide) (by positivity) h4,
    coord_bound (t := 4) (by decide) (by decide) (by positivity) h5⟩

theorem finite_sols (n : ℕ) : (sols n).Finite :=
  let h := Set.finite_Icc (-(n:ℤ)-1) (n+1)
  (h.prod (h.prod (h.prod h))).subset (fun _ hz => solution_bound hz)

theorem count_eq (n : ℕ) : r n = Nat.card (sols n) := by
  rfl





noncomputable section

open Filter Topology Finset

def poch (q : ℝ) (n : ℕ) := ∏ i ∈ range n, (1-q^(i+1))

def gauss (q : ℝ) (n k : ℕ) := poch q n / (poch q k * poch q (n-k))

def tri (k : ℕ) := k*(k-1)/2

theorem tri_succ (k : ℕ) : tri (k+1) = tri k + k := by
  unfold tri
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [show (k+1+1)*(k+1) = (k+1)*k+(k+1)*2 by ring,Nat.add_mul_div_right _ _ (by decide)]

theorem poch_succ (q : ℝ) (n : ℕ) : poch q (n+1) = poch q n * (1-q^(n+1)) :=
  prod_range_succ _ _

variable {q : ℝ}

theorem poch_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < poch q n :=
  prod_pos fun i _ => sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))

theorem poch_le_one (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : poch q n ≤ 1 :=
  prod_le_one (fun i _ => (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))).le)
    (fun i _ => sub_le_self _ (pow_nonneg hq.le _))

theorem gauss_zero (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : gauss q n 0 = 1 := by
  simp only [gauss, Nat.sub_zero, show poch q 0 = 1 by simp [poch], one_mul]
  exact div_self (poch_pos hq hq1 _).ne'

theorem gauss_diag (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : gauss q n n = 1 := by
  simp only [gauss, Nat.sub_self, show poch q 0 = 1 by simp [poch], mul_one]
  exact div_self (poch_pos hq hq1 _).ne'

theorem gauss_rec (hq : 0 < q) (hq1 : q < 1) {n k : ℕ} (hk : k < n) :
    gauss q (n+1) (k+1) = gauss q n (k+1) + q^(n-k)*gauss q n k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_lt hk
  simp only [gauss,show ∀ k l : ℕ, k+l+1+1-(k+1) = l+1 by intros; omega,
    show ∀ k l : ℕ, k+l+1-(k+1) = l by intros; omega,
    show ∀ k l : ℕ, k+l+1-k = l+1 by intros; omega]
  rw [poch_succ q (k+l+1),poch_succ q k,poch_succ q l]
  have h1 := poch_pos hq hq1 k
  have h2 := poch_pos hq hq1 l
  have h3 := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (show k+1 ≠ 0 by omega))
  have h4 := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (show l+1 ≠ 0 by omega))
  rw [show k+l+1+1 = (k+1)+(l+1) by omega,pow_add]
  field_simp
  ring


def term (q x : ℝ) (n k : ℕ) := q^tri k * x^k * gauss q n k

theorem term_rec (hq : 0 < q) (hq1 : q < 1) (x : ℝ) {n k : ℕ} (hk : k < n) :
    term q x (n+1) (k+1) = term q x n (k+1) + (x*q^n)*term q x n k := by
  unfold term
  rw [gauss_rec hq hq1 hk,tri_succ,pow_add,pow_succ x,show q^n = q^k*q^(n-k) by rw [← pow_add, Nat.add_sub_of_le hk.le]]
  ring

theorem qbinom (hq : 0 < q) (hq1 : q < 1) (x : ℝ) (n : ℕ) :
    ∏ i ∈ range n, (1+x*q^i) = ∑ k ∈ range (n+1), term q x n k := by
  induction n with
  | zero => simp [term,tri,gauss_zero hq hq1]
  | succ n ih =>
    rw [prod_range_succ,ih,mul_add,mul_one,mul_comm _ (x*q^n),
      sum_range_succ' (n := n+1) (f := term q x (n+1)),
      sum_range_succ (n := n) (f := fun k => term q x (n+1) (k+1))]
    have h : (∑ k ∈ range n, term q x (n+1) (k+1)) =
        ∑ k ∈ range n, (term q x n (k+1) + (x*q^n)*term q x n k) :=
      sum_congr rfl fun k hk => term_rec hq hq1 x (mem_range.mp hk)
    rw [h,sum_add_distrib,← mul_sum]
    have h1 := sum_range_succ (term q x n) n
    have h2 := sum_range_succ' (term q x n) n
    have h3 : term q x (n+1) 0 = term q x n 0 := by simp [term,gauss_zero hq hq1]
    have h4 : term q x (n+1) (n+1) = x*q^n*term q x n n := by
      simp only [term,gauss_diag hq hq1,tri_succ,pow_add,pow_succ x]
      ring
    rw [h3,h4]
    linear_combination h2 + x*q^n*h1

def euler (q : ℝ) := ∏' i : ℕ, (1-q^(i+1))

theorem poch_lim (hq : 0 < q) (hq1 : q < 1) : Tendsto (poch q) atTop (𝓝 (euler q)) := by
  have h : Multipliable (fun i : ℕ => 1-q^(i+1)) := by
    have hq' : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq.le]
    have hs := (summable_geometric_of_norm_lt_one hq').mul_left q
    simp_rw [← pow_succ'] at hs
    exact multipliable_one_add_of_summable (by simpa [← summable_norm_iff] using hs.neg)
  exact h.tendsto_prod_tprod_nat

theorem euler_pos (hq : 0 < q) (hq1 : q < 1) : 0 < euler q := by
  have hq' : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq.le]
  have hs := (summable_geometric_of_norm_lt_one hq').mul_left q
  simp_rw [← pow_succ'] at hs
  have h1 : euler q ≠ 0 := by
    unfold euler
    exact tprod_one_add_ne_zero_of_summable (f := fun i => -(q^(i+1)))
      (fun i => (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))).ne')
      (by simpa [← summable_norm_iff] using hs.neg)
  exact lt_of_le_of_ne (ge_of_tendsto' (poch_lim hq hq1) (fun i => (poch_pos hq hq1 i).le)) h1.symm

theorem poch_lower (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : euler q ≤ poch q n := by
  have h : Antitone (poch q) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [poch_succ]
    exact mul_le_of_le_one_right (poch_pos hq hq1 i).le (sub_le_self _ (pow_nonneg hq.le _))
  exact le_of_tendsto (poch_lim hq hq1) ((eventually_ge_atTop n).mono fun j hj => h hj)



def thetaTerm (q x : ℝ) (j : ℤ) : ℝ := q^(j*(j-1)/2) * x^j

def theta (q x : ℝ) := ∑' j : ℤ, thetaTerm q x j

theorem thetaTerm_pos (hq : 0 < q) {x : ℝ} (hx : 0 < x) (j : ℤ) :
    0 < thetaTerm q x j := by unfold thetaTerm; positivity

theorem thetaTerm_shift (hq : 0 < q) {x : ℝ} (hx : 0 < x) (j : ℤ) :
    thetaTerm q x (j+1) = q^j * x * thetaTerm q x j := by
  unfold thetaTerm
  have h : (j+1)*(j+1-1)/2 = j*(j-1)/2+j := by
    rw [show (j+1)*(j+1-1) = j*(j-1)+2*j by ring,Int.add_mul_ediv_left _ _ (by decide)]
  rw [h,zpow_add₀ hq.ne',zpow_add₀ hx.ne',zpow_one]
  ring

theorem theta_summable (hq : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    Summable (thetaTerm q x) := by
  have ht : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    · exact Eventually.of_forall (fun n => (thetaTerm_pos hq hx _).ne')
    · have h : Tendsto (fun n : ℕ => q^n * x) atTop (𝓝 0) := by simpa using ht.mul_const x
      apply h.congr
      intro n
      rw [Real.norm_of_nonneg (thetaTerm_pos hq hx _).le,Real.norm_of_nonneg (thetaTerm_pos hq hx _).le,
        Nat.cast_succ,thetaTerm_shift hq hx]
      rw [mul_div_cancel_right₀ _ (thetaTerm_pos hq hx _).ne',zpow_natCast]
  · apply summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    · exact Eventually.of_forall (fun n => (thetaTerm_pos hq hx _).ne')
    · have h : Tendsto (fun n : ℕ => q^(n+1) / x) atTop (𝓝 0) := by
        simp_rw [pow_succ]
        simpa using (ht.mul_const q).div_const x
      apply h.congr
      intro n
      rw [Real.norm_of_nonneg (thetaTerm_pos hq hx _).le,Real.norm_of_nonneg (thetaTerm_pos hq hx _).le]
      rw [show -(n:ℤ) = -((n+1:ℕ):ℤ)+1 by omega,thetaTerm_shift hq hx,zpow_neg,zpow_natCast]
      have hh := thetaTerm_pos hq hx (-((n+1:ℕ):ℤ))
      field_simp

theorem theta_pos (hq : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) : 0 < theta q x :=
  (theta_summable hq hq1 hx).tsum_pos (fun n => (thetaTerm_pos hq hx n).le) 0
    (thetaTerm_pos hq hx _)



def window (q x : ℝ) (n : ℕ) := ∏ i ∈ range n, (1+x*q^i)*(1+x⁻¹*q^(i+1))

def normFactor (q x : ℝ) (n : ℕ) := x⁻¹^n * q^(tri (n+1))

theorem shifted_window (hq : 0 < q) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    window q x n = normFactor q x n * ∏ i ∈ range (2*n), (1+(x/q^n)*q^i) := by
  induction n with
  | zero => simp [window,normFactor,tri]
  | succ n ih =>
    unfold window at ih ⊢
    rw [prod_range_succ,ih,show 2*(n+1) = (2*n+1)+1 by omega,
      prod_range_succ' (n := 2*n+1),prod_range_succ (n := 2*n)]
    have h : (∏ i ∈ range (2*n), (1+(x/q^(n+1))*q^(i+1))) =
        ∏ i ∈ range (2*n), (1+(x/q^n)*q^i) := by
      refine prod_congr rfl (fun i _ => ?_)
      rw [pow_succ,pow_succ]
      field_simp
    rw [h,show 2*n+1 = n+1+n by omega,pow_add _ (n+1) n]
    unfold normFactor
    rw [tri_succ (n+1),pow_add,pow_succ x⁻¹,pow_zero]
    field_simp
    ring

theorem shifted_term (hq : 0 < q) {x : ℝ} (hx : 0 < x) (n k : ℕ) :
    normFactor q x n * term q (x/q^n) (2*n) k = thetaTerm q x ((k:ℤ)-n) * gauss q (2*n) k := by
  have h : (tri (n+1) : ℤ) + tri k - (n:ℤ)*k = ((k:ℤ)-n)*((k:ℤ)-n-1)/2 := by
    have h1 : 2*(tri (n+1) : ℤ) = (n:ℤ)*(n+1) := by
      unfold tri
      rw [Nat.add_sub_cancel]
      have he : 2 ∣ (n+1)*n := by
        rcases Nat.even_or_odd n with ⟨a,ha⟩|⟨a,ha⟩
        · exact dvd_mul_of_dvd_right ⟨a,by omega⟩ _
        · exact dvd_mul_of_dvd_left ⟨a+1,by omega⟩ _
      have h : 2 * (((n+1)*n/2:ℕ):ℤ) = ((n+1)*n:ℕ) := by exact_mod_cast Nat.mul_div_cancel' he
      rw [h]
      push_cast
      ring
    have h2 : 2*(tri k : ℤ) = (k:ℤ)*(k-1) := by
      cases k with
      | zero => simp [tri]
      | succ k =>
        have he : 2 ∣ (k+1)*k := by
          rcases Nat.even_or_odd k with ⟨a,ha⟩|⟨a,ha⟩
          · exact dvd_mul_of_dvd_right ⟨a,by omega⟩ _
          · exact dvd_mul_of_dvd_left ⟨a+1,by omega⟩ _
        unfold tri
        rw [Nat.add_sub_cancel]
        have h : 2 * (((k+1)*k/2:ℕ):ℤ) = ((k+1)*k:ℕ) := by exact_mod_cast Nat.mul_div_cancel' he
        rw [h]
        push_cast
        ring
    have h3 : ((k:ℤ)-n)*((k:ℤ)-n-1) = 2*((tri (n+1) : ℤ) + tri k - (n:ℤ)*k) := by
      linear_combination -h1 - h2
    rw [h3]
    omega
  unfold normFactor term thetaTerm
  rw [← h,zpow_sub₀ hq.ne',zpow_add₀ hq.ne',zpow_mul,zpow_natCast,zpow_natCast,
    zpow_natCast,zpow_natCast,zpow_sub₀ hx.ne',zpow_natCast,zpow_natCast,div_pow,inv_pow]
  field_simp



def part (q x : ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  if -(n:ℤ) ≤ j ∧ j ≤ (n:ℤ) then
    thetaTerm q x j * gauss q (2*n) (j+n).toNat else 0

theorem window_sum (hq : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    window q x n = ∑' j : ℤ, part q x n j := by
  rw [shifted_window hq hx,qbinom hq hq1,mul_sum]
  rw [tsum_eq_sum (f := part q x n) (s := Icc (-(n:ℤ)) n) (fun j hj => by
    rw [part, if_neg (by simpa using hj)])]
  apply sum_bij (fun (k:ℕ) _ => (k:ℤ)-n)
  · intro k hk
    rw [mem_Icc]
    have hk' := mem_range.mp hk
    omega
  · intro k _ l _ he
    omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨(j+n).toNat,mem_range.mpr (by omega),by omega⟩
  · intro k hk
    rw [shifted_term hq hx,part,if_pos (by have := mem_range.mp hk; omega)]
    rw [show ((k:ℤ)-n+n).toNat = k by omega]

theorem gauss_bound (hq : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    gauss q n k ≤ 1 / euler q^2 := by
  unfold gauss
  have hp := euler_pos hq hq1
  have h1 := poch_pos hq hq1 k
  have h2 := poch_pos hq hq1 (n-k)
  exact div_le_div₀ (by norm_num) (poch_le_one hq hq1 n) (by positivity)
    (by rw [sq]; exact mul_le_mul (poch_lower hq hq1 k) (poch_lower hq hq1 (n-k)) hp.le h1.le)

theorem gauss_lim (hq : 0 < q) (hq1 : q < 1) (j : ℤ) :
    Tendsto (fun n : ℕ => gauss q (2*n) (j+n).toNat) atTop (𝓝 (1 / euler q)) := by
  have h1 : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h2 : Tendsto (fun n : ℕ => (j+n).toNat) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+j.natAbs)] with n hn
    omega
  have h3 : Tendsto (fun n : ℕ => 2*n-(j+n).toNat) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+j.natAbs)] with n hn
    omega
  have h := poch_lim hq hq1
  have hp := euler_pos hq hq1
  have h4 := (h.comp h1).div ((h.comp h2).mul (h.comp h3)) (mul_ne_zero hp.ne' hp.ne')
  rw [show euler q / (euler q * euler q) = 1 / euler q by field_simp] at h4
  exact h4

theorem window_lim (hq : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (window q x) atTop (𝓝 (theta q x / euler q)) := by
  have hp := euler_pos hq hq1
  have ht := theta_summable hq hq1 hx
  have h1 : Tendsto (fun n => ∑' j, part q x n j) atTop
      (𝓝 (∑' j, thetaTerm q x j * (1 / euler q))) := by
    apply tendsto_tsum_of_dominated_convergence (ht.mul_right (1/euler q^2))
    · intro j
      apply ((gauss_lim hq hq1 j).const_mul (thetaTerm q x j)).congr'
      filter_upwards [eventually_ge_atTop j.natAbs] with n hn
      rw [part,if_pos (by omega)]
    · apply Eventually.of_forall
      intro n j
      rw [part]
      split
      · have hg : 0 ≤ gauss q (2*n) (j+n).toNat := by
          unfold gauss
          have h : ∀ k, 0 < poch q k := poch_pos hq hq1
          exact div_nonneg (h _).le (mul_nonneg (h _).le (h _).le)
        rw [Real.norm_of_nonneg (mul_nonneg (thetaTerm_pos hq hx j).le hg)]
        exact mul_le_mul_of_nonneg_left (gauss_bound hq hq1 _ _) (thetaTerm_pos hq hx j).le
      · rw [norm_zero]
        exact mul_nonneg (thetaTerm_pos hq hx j).le (by positivity)
  rw [tsum_mul_right,mul_one_div] at h1
  exact h1.congr (fun n => (window_sum hq hq1 hx n).symm)

abbrev Five := ℤ × Vec

def charge (b : Five) :=
  let (i,j,k,l,m) := b
  i+j+k+l+m

def shift : Equiv.Perm Five where
  toFun b :=
    let (i,j,k,l,m) := b
    (m+1,i,j,k,l)
  invFun b :=
    let (i,j,k,l,m) := b
    (j,k,l,m,i-1)
  left_inv := by intro b; simp
  right_inv := by intro b; simp

def tr (k : ℤ) := k*(k-1)/2

theorem tr_twice (k : ℤ) : 2 * tr k = k*(k-1) := by
  have h : 2 ∣ k*(k-1) := by
    rcases Int.even_or_odd k with ⟨a,ha⟩|⟨a,ha⟩
    · exact dvd_mul_of_dvd_left ⟨a,by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨a,by omega⟩ _
  exact Int.mul_ediv_cancel' h

def energy (b : Five) :=
  let (i,j,k,l,m) := b
  5*tr i+5*tr j+j+5*tr k+2*k+5*tr l+3*l+5*tr m+4*m

theorem shift_charge (b : Five) : charge (shift b) = charge b + 1 := by
  obtain ⟨i,j,k,l,m⟩ := b
  simp [charge,shift]
  ring

theorem shift_energy (b : Five) : energy (shift b) = energy b + charge b := by
  obtain ⟨i,j,k,l,m⟩ := b
  have h : tr (m+1) = tr m+m := by
    nlinarith [tr_twice m, tr_twice (m+1)]
  simp only [energy,charge,shift,Equiv.coe_fn_mk,h]
  ring

def base (z : Vec) : Five := (-2-z.1-z.2.1-z.2.2.1-z.2.2.2,z)

theorem base_charge (z : Vec) : charge (base z) = -2 := by
  obtain ⟨a,b,c,d⟩ := z
  simp only [charge,base]
  ring

theorem base_energy (z : Vec) : energy (base z) = value z + 2 := by
  unfold energy value Q base
  dsimp only
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination 5 * (tr_twice (-2-z.1-z.2.1-z.2.2.1-z.2.2.2)) +
    5 * (tr_twice z.1) + 5 * (tr_twice z.2.1) + 5 * (tr_twice z.2.2.1) + 5 * (tr_twice z.2.2.2)

theorem charge_pow (b : Five) (k : ℤ) :
    charge ((shift^k) b) = charge b + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k:ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply,shift_charge, ih]
    ring
  | pred k ih =>
    have he := shift_charge ((shift^(-k-1:ℤ)) b)
    rw [← Equiv.Perm.mul_apply,show shift * shift^(-(k:ℤ)-1) = shift^(-(k:ℤ)) by
      calc
        _ = shift^(1:ℤ) * shift^(-(k:ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add,show (1:ℤ)+(-(k:ℤ)-1) = -(k:ℤ) by ring],ih] at he
    omega

theorem energy_pow (b : Five) (k : ℤ) :
    energy ((shift^k) b) = energy b + k*charge b + tr k := by
  induction k using Int.induction_on with
  | zero => simp [tr]
  | succ k ih =>
    rw [add_comm (k:ℤ) 1,zpow_add,zpow_one,Equiv.Perm.mul_apply,shift_energy,ih,charge_pow]
    nlinarith [tr_twice (1+(k:ℤ)),tr_twice k]
  | pred k ih =>
    have he := shift_energy ((shift^(-k-1:ℤ)) b)
    rw [← Equiv.Perm.mul_apply,show shift * shift^(-(k:ℤ)-1) = shift^(-(k:ℤ)) by
      calc
        _ = shift^(1:ℤ) * shift^(-(k:ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add,show (1:ℤ)+(-(k:ℤ)-1) = -(k:ℤ) by ring],ih,charge_pow] at he
    nlinarith [tr_twice (-(k:ℤ)-1),tr_twice (-(k:ℤ))]


def allVec : ℤ × Vec ≃ Five where
  toFun p := (shift^(p.1+2)) (base p.2)
  invFun b := (charge b, ((shift^(-charge b-2)) b).2)
  left_inv := by
    rintro ⟨k,z⟩
    have h : charge ((shift^(k+2)) (base z)) = k := by rw [charge_pow,base_charge]; ring
    dsimp only
    rw [h,← Equiv.Perm.mul_apply,← zpow_add,show -k-2+(k+2) = 0 by ring,zpow_zero]
    rfl
  right_inv := by
    intro b
    let y := (shift^(-charge b-2)) b
    have hc : charge y = -2 := by unfold y;rw [charge_pow]; ring
    have he : base y.2 = y := by
      obtain ⟨i,j,k,l,m⟩ := y
      simp only [charge] at hc
      apply Prod.ext
      · simp only [base]
        omega
      · rfl
    change (shift^(charge b+2)) (base y.2) = b
    rw [he]
    unfold y
    rw [← Equiv.Perm.mul_apply,← zpow_add,show charge b+2+(-charge b-2) = 0 by ring,zpow_zero]
    rfl

theorem energy_all (k : ℤ) (z : Vec) : energy (allVec (k,z)) = value z - 1 + tr k := by
  change energy ((shift^(k+2)) (base z)) = _
  rw [energy_pow,base_energy,base_charge]
  nlinarith [tr_twice (k+2),tr_twice k]






def factor (q : ℝ) (k : ℕ) := thetaTerm (q^5) (q^k)

theorem factor_pos (hq : 0 < q) (k : ℕ) (j : ℤ) : 0 < factor q k j :=
  thetaTerm_pos (by positivity) (by positivity) j

theorem factor_sum (hq : 0 < q) (hq1 : q < 1) (k : ℕ) : Summable (factor q k) :=
  theta_summable (by positivity) (pow_lt_one₀ hq.le hq1 (by decide)) (by positivity)

theorem factor_eq (hq : 0 < q) (k : ℕ) (j : ℤ) :
    factor q k j = q^(5*tr j+(k:ℤ)*j) := by
  unfold factor thetaTerm tr
  rw [zpow_add₀ hq.ne',zpow_mul,zpow_mul,zpow_natCast q k]
  rfl

def termFive (q : ℝ) (b : Five) := q^(energy b)

theorem termFive_eq (hq : 0 < q) (b : Five) :
    termFive q b = (let (i,j,k,l,m) := b
      factor q 0 i * (factor q 1 j * (factor q 2 k * (factor q 3 l * factor q 4 m)))) := by
  obtain ⟨i,j,k,l,m⟩ := b
  simp only [termFive,energy, factor_eq hq, ← zpow_add₀ hq.ne']
  congr 1
  push_cast
  ring

theorem sumFive (hq : 0 < q) (hq1 : q < 1) :
    Summable (termFive q) ∧
      (∑' b : Five, termFive q b) =
        theta (q^5) (q^0) * (theta (q^5) (q^1) * (theta (q^5) (q^2) *
          (theta (q^5) (q^3) * theta (q^5) (q^4)))) := by
  have h := factor_sum hq hq1
  have hp : ∀ k, 0 ≤ factor q k := fun k j => (factor_pos hq k j).le
  have h34 := (h 3).mul_of_nonneg (h 4) (hp 3) (hp 4)
  have h234 := (h 2).mul_of_nonneg h34 (hp 2) fun b => mul_nonneg (hp 3 _) (hp 4 _)
  have h1234 := (h 1).mul_of_nonneg h234 (hp 1) fun b =>
    mul_nonneg (hp 2 _) (mul_nonneg (hp 3 _) (hp 4 _))
  have h01234 := (h 0).mul_of_nonneg h1234 (hp 0) fun b =>
    mul_nonneg (hp 1 _) (mul_nonneg (hp 2 _) (mul_nonneg (hp 3 _) (hp 4 _)))
  constructor
  · exact h01234.congr (fun b => (termFive_eq hq b).symm)
  · simp_rw [termFive_eq hq]
    change _ = (∑' j, factor q 0 j) * ((∑' j, factor q 1 j) * ((∑' j, factor q 2 j) *
      ((∑' j, factor q 3 j) * (∑' j, factor q 4 j))))
    rw [(h 3).tsum_mul_tsum (h 4) h34, (h 2).tsum_mul_tsum h34 h234,
      (h 1).tsum_mul_tsum h234 h1234, (h 0).tsum_mul_tsum h1234 h01234]

def massTerm (q : ℝ) (z : Vec) := q^(value z - 1)

theorem allTerm (hq : 0 < q) (k : ℤ) (z : Vec) :
    termFive q (allVec (k,z)) = thetaTerm q 1 k * massTerm q z := by
  unfold termFive thetaTerm massTerm
  rw [energy_all,zpow_add₀ hq.ne',one_zpow,mul_one,mul_comm]
  rfl

theorem mass_sum (hq : 0 < q) (hq1 : q < 1) :
    Summable (massTerm q) ∧
      theta q 1 * (∑' z : Vec, massTerm q z) =
        theta (q^5) (q^0) * (theta (q^5) (q^1) * (theta (q^5) (q^2) *
          (theta (q^5) (q^3) * theta (q^5) (q^4)))) := by
  have h := sumFive hq hq1
  have h1 : Summable (fun b : ℤ × Vec => thetaTerm q 1 b.1 * massTerm q b.2) :=
    (allVec.summable_iff.mpr h.1).congr (fun b => allTerm hq b.1 b.2)
  have h2 : Summable (massTerm q) := by simpa [thetaTerm] using h1.prod_factor 0
  refine ⟨h2,?_⟩
  rw [← h.2,← allVec.tsum_eq]
  unfold theta
  rw [(theta_summable hq hq1 zero_lt_one).tsum_mul_tsum h2 h1]
  exact tsum_congr (fun b => (allTerm hq b.1 b.2).symm)


theorem window_blocks (hq : 0 < q) (n : ℕ) :
    window (q^5) (q^0) n * (window (q^5) (q^1) n * (window (q^5) (q^2) n *
      (window (q^5) (q^3) n * window (q^5) (q^4) n))) = window q 1 (5*n) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    have hw (a b : ℝ) (k : ℕ) :
        window a b (k+1) = window a b k * ((1+b*a^k)*(1+b⁻¹*a^(k+1))) :=
      prod_range_succ _ _
    have h (i : ℕ) (hi : i ≤ 5) : (q^i)⁻¹*(q^5)^(n+1) = q^(5*n+(5-i)) := by
      rw [← pow_mul, ← div_eq_inv_mul,show 5*(n+1) = 5*n+(5-i)+i by omega,pow_add]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hq.ne')
    have h' (i : ℕ) : q^i*(q^5)^n = q^(5*n+i) := by rw [← pow_mul,← pow_add,add_comm]
    rw [show 5*(n+1) = 5*n+1+1+1+1+1 by omega]
    simp only [hw, h' 0,h' 1,h' 2,h' 3,h' 4,h 0 (by decide),h 1 (by decide),
      h 2 (by decide),h 3 (by decide),h 4 (by decide),inv_one,one_mul]
    simp only [show 5-0=5 by decide,show 5-1=4 by decide,show 5-2=3 by decide,
      show 5-3=2 by decide,show 5-4=1 by decide,add_zero]
    rw [show 5*n+1+1+1+1+1 = 5*n+5 by omega,show 5*n+1+1+1+1 = 5*n+4 by omega,
      show 5*n+1+1+1 = 5*n+3 by omega,show 5*n+1+1 = 5*n+2 by omega]
    rw [← ih]
    ring

theorem product_theta (hq : 0 < q) (hq1 : q < 1) :
    (∑' z : Vec, massTerm q z) = euler (q^5)^5 / euler q := by
  have hq5 : 0 < q^5 := by positivity
  have hq51 := pow_lt_one₀ hq.le hq1 (show 5 ≠ 0 by decide)
  have h (i : ℕ) := window_lim hq5 hq51 (pow_pos hq i)
  have hp := (h 0).mul ((h 1).mul ((h 2).mul ((h 3).mul (h 4))))
  have h5 : Tendsto (fun n : ℕ => 5*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 5*n by omega) tendsto_id
  have he := tendsto_nhds_unique hp
    (((window_lim hq hq1 zero_lt_one).comp h5).congr (fun n => (window_blocks hq n).symm))
  have hm := (mass_sum hq hq1).2
  have ht := theta_pos hq hq1 zero_lt_one
  have hp1 := euler_pos hq hq1
  have hp2 := euler_pos hq5 hq51
  rw [pow_zero q,pow_one q] at hm
  field_simp at he
  field_simp
  apply mul_left_cancel₀ ht.ne'
  linear_combination euler q * hm + he




def reps (q : ℝ) (n : ℕ) := (r n : ℝ) * q^n

theorem mass_coefficient (hq : 0 < q) (hq1 : q < 1) :
    Summable (reps q) ∧ (∑' n, reps q n) = q * (∑' z : Vec, massTerm q z) := by
  have h := (mass_sum hq hq1).1
  have h1 : HasSum (fun z => q^(value z)) (q * ∑' z : Vec, massTerm q z) := by
    refine (h.hasSum.mul_left q).congr_fun ?_
    intro z
    symm
    unfold massTerm
    calc
      q * q^(value z - 1) = q^(1:ℤ) * q^(value z - 1) := by rw [zpow_one]
      _ = q^(value z) := by rw [← zpow_add₀ hq.ne',show (1:ℤ)+(value z-1) = value z by ring]
  have h2 := h1.tsum_fiberwise (fun z => (value z).toNat)
  have h3 : HasSum (reps q) (q * ∑' z : Vec, massTerm q z) := by
    refine h2.congr_fun ?_
    intro n
    symm
    have he : (fun z => (value z).toNat) ⁻¹' {n} = sols n := by
      ext z
      change (value z).toNat = n ↔ value z = (n:ℤ)
      have h := positive z
      omega
    rw [he]
    let _ := (finite_sols n).fintype
    rw [tsum_fintype]
    have hj (z : sols n) : q^(value z.val) = q^n := by
      rw [show value z.val = (n:ℤ) from z.property,zpow_natCast]
    simp_rw [hj]
    rw [sum_const,card_univ,nsmul_eq_mul,reps,count_eq,Nat.card_eq_fintype_card]
  exact ⟨h3.summable,h3.tsum_eq⟩

theorem generating (hq : 0 < q) (hq1 : q < 1) :
    (∑' n, reps q n) = q * euler (q^5)^5 / euler q := by
  rw [(mass_coefficient hq hq1).2,product_theta hq hq1,mul_div_assoc]

def tailProd (q : ℝ) (z : ℂ) := ∏' n : ℕ, (1-(q:ℂ)^(n+1)*z)

def thetaProd (q : ℝ) (z : ℂ) := (1-z) * tailProd q z * tailProd q z⁻¹

variable {q : ℝ}

theorem geom_norm (hq : 0 < q) (hq1 : q < 1) : Summable (fun n : ℕ => ‖(q:ℂ)^(n+1)‖) := by
  simp only [norm_pow,Complex.norm_real,Real.norm_of_nonneg hq.le]
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one hq.le hq1).mul_right q

theorem tail_summable (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => ‖-((q:ℂ)^(n+1)*z)‖) := by
  simp only [norm_neg,norm_mul]
  exact (geom_norm hq hq1).mul_right _

theorem tail_multipliable (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Multipliable (fun n : ℕ => 1-(q:ℂ)^(n+1)*z) :=
  multipliable_one_add_of_summable (tail_summable hq hq1 z)

theorem tail_ne (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ < q⁻¹) : tailProd q z ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n => -((q:ℂ)^(n+1)*z))
  · intro n
    rw [← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    intro he
    have h1 : ‖(q:ℂ)^(n+1)*z‖ < 1 := by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq.le]
      have h2 : q^(n+1) ≤ q := by rw [pow_succ]; exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le hq1.le)
      exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg z)).trans_lt
        (by rw [mul_comm,← lt_div_iff₀ hq,one_div]; exact hz)
    rw [← he,norm_one] at h1
    exact lt_irrefl _ h1
  · exact tail_summable hq hq1 z

theorem tail_shift (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    tailProd q z = (1-(q:ℂ)*z) * tailProd q ((q:ℂ)*z) := by
  have h1 := tail_multipliable hq hq1 ((q:ℂ)*z)
  have h2 : Multipliable (fun i : ℕ => 1-(q:ℂ)^(i+1+1)*z) := by
    exact h1.congr (fun i => by rw [pow_succ (q:ℂ) (i+1),mul_assoc])
  have ht := tprod_eq_zero_mul' (f := fun i : ℕ => 1-(q:ℂ)^(i+1)*z) h2
  simp only [pow_one,zero_add] at ht
  refine ht.trans ?_
  exact congrArg (fun w => (1-(q:ℂ)*z) * w)
    (tprod_congr fun n => by rw [pow_succ (q:ℂ) (n+1),mul_assoc])

theorem theta_shift (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    thetaProd q ((q:ℂ)*z) = -z⁻¹ * thetaProd q z := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold thetaProd
  rw [tail_shift hq hq1 z,tail_shift hq hq1 (((q:ℂ)*z)⁻¹)]
  rw [show (q:ℂ)*((q:ℂ)*z)⁻¹ = z⁻¹ by field_simp]
  field_simp
  ring

theorem theta_inv {z : ℂ} (hz : z ≠ 0) : thetaProd q z⁻¹ = -z⁻¹ * thetaProd q z := by
  unfold thetaProd
  rw [inv_inv]
  field_simp
  ring

theorem tail_analytic (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    DifferentiableAt ℂ (tailProd q) z := by
  let U := Metric.ball (0:ℂ) (‖z‖+1)
  have hu : z ∈ U := by simp [U]
  have h := (geom_norm hq hq1).mul_right (‖z‖+1)
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ w ∈ U, ‖-((q:ℂ)^(n+1)*w)‖ ≤ ‖(q:ℂ)^(n+1)‖*(‖z‖+1) := by
    apply Eventually.of_forall
    intro n w hw
    rw [norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [U] using (Metric.mem_ball.mp hw).le) (norm_nonneg _)
  have h2 := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n w => -((q:ℂ)^(n+1)*w)) Metric.isOpen_ball h h1 (fun n => by fun_prop)
  have hd : ∀ s : Finset ℕ, DifferentiableOn ℂ (fun w => ∏ i ∈ s, (1 + -((q:ℂ)^(i+1)*w))) U :=
    fun s => DifferentiableOn.fun_finsetProd (fun i _ => by fun_prop)
  exact (h2.differentiableOn (Eventually.of_forall hd) Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds hu)

theorem theta_analytic (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (thetaProd q) z := by
  unfold thetaProd
  exact ((differentiableAt_const _).sub differentiableAt_id).mul (tail_analytic hq hq1 z)
    |>.mul ((tail_analytic hq hq1 _).comp z (differentiableAt_id.inv hz))



def strip (q : ℝ) := {z : ℂ | q < ‖z‖ ∧ ‖z‖ < q⁻¹}

theorem strip_open (q : ℝ) : IsOpen (strip q) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem strip_ne (hq : 0 < q) {z : ℂ} (hz : z ∈ strip q) : z ≠ 0 :=
  norm_pos_iff.mp (hq.trans hz.1)

theorem strip_inv (hq : 0 < q) {z : ℂ} (hz : z ∈ strip q) : z⁻¹ ∈ strip q := by
  have hp := hq.trans hz.1
  unfold strip
  rw [Set.mem_ofPred_eq,norm_inv]
  exact ⟨(lt_inv_comm₀ hq hp).mpr hz.2,inv_lt_inv₀ hp hq |>.mpr hz.1⟩

theorem strip_one (hq : 0 < q) (hq1 : q < 1) : 1 ∈ strip q := by
  simp only [strip,Set.mem_ofPred_eq,norm_one]
  exact ⟨hq1,one_lt_inv₀ hq |>.mpr hq1⟩

def rationalTerm (z : ℂ) := z / (1-z)^2

theorem rational_inv (z : ℂ) : rationalTerm z⁻¹ = rationalTerm z := by
  by_cases h : z = 0
  · simp [h]
  by_cases h' : z = 1
  · simp [h']
  unfold rationalTerm
  have hp := sub_ne_zero.mpr (Ne.symm h')
  have hp' : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa using h')
  field_simp
  ring

def tailSeries (q : ℝ) (z : ℂ) := ∑' n : ℕ, rationalTerm ((q:ℂ)^(n+1)*z)

theorem rational_bound {z : ℂ} {u : ℝ} (h : ‖z‖ ≤ u) (hu : u < 1) :
    ‖rationalTerm z‖ ≤ ‖z‖ / (1-u)^2 := by
  have h1 : 0 < 1-u := by linarith
  have h2 : 1-u ≤ ‖1-z‖ := by
    have h3 := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at h3
    exact (sub_le_sub_left h 1).trans h3
  rw [rationalTerm,norm_div,norm_pow]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_left₀ h1.le h2 2)

theorem tail_series (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ < q⁻¹) :
    Summable (fun n : ℕ => rationalTerm ((q:ℂ)^(n+1)*z)) ∧
    DifferentiableAt ℂ (tailSeries q) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hu : q*r < 1 := by rw [mul_comm,← lt_div_iff₀ hq,one_div]; exact hr'
  have hp : 0 < r := (norm_nonneg z).trans_lt hr
  let U := Metric.ball (0:ℂ) r
  have hU : z ∈ U := by simpa [U] using hr
  have hs := ((geom_norm hq hq1).mul_right r).div_const ((1-q*r)^2)
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖(q:ℂ)^(n+1)*w‖ ≤ q*r := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq.le]
    have h2 : q^(n+1) ≤ q := by rw [pow_succ]; exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le hq1.le)
    exact mul_le_mul h2 (by simpa [U] using (Metric.mem_ball.mp hw).le) (norm_nonneg w) hq.le
  have h1 (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖rationalTerm ((q:ℂ)^(n+1)*w)‖ ≤ ‖(q:ℂ)^(n+1)‖ * r / (1-q*r)^2 := by
    apply (rational_bound (hb n w hw) hu).trans
    rw [norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa [U] using (Metric.mem_ball.mp hw).le) (norm_nonneg _)) (sq_nonneg _)
  refine ⟨hs.of_norm_bounded (fun n => h1 n z hU),?_⟩
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (fun w => rationalTerm ((q:ℂ)^(n+1)*w)) U := by
    intro n w hw
    have he : 1-(q:ℂ)^(n+1)*w ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have h := (hb n w hw).trans_lt hu
      rw [← he,norm_one] at h
      exact lt_irrefl _ h
    unfold rationalTerm
    have h1 : DifferentiableAt ℂ (fun t => (q:ℂ)^(n+1)*t) w := by fun_prop
    have h2 : DifferentiableAt ℂ (fun t => (1-(q:ℂ)^(n+1)*t)^2) w := by fun_prop
    exact (h1.div h2 (pow_ne_zero _ he)).differentiableWithinAt
  exact (Complex.differentiableOn_tsum_of_summable_norm hs hd Metric.isOpen_ball h1).differentiableAt
    (Metric.isOpen_ball.mem_nhds hU)


def latticeSeries (q : ℝ) (z : ℂ) := ∑' k : ℤ, rationalTerm ((q:ℂ)^k*z)

theorem series_shift (hq : 0 < q) (z : ℂ) : latticeSeries q ((q:ℂ)*z) = latticeSeries q z := by
  unfold latticeSeries
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun k => rationalTerm ((q:ℂ)^k*z))]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact tsum_congr fun k => by simp [zpow_add₀ hq',mul_assoc]

theorem series_summable (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ strip q) :
    Summable (fun k : ℤ => rationalTerm ((q:ℂ)^k*z)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (summable_nat_add_iff 1).mp
    simp_rw [zpow_natCast]
    exact (tail_series hq hq1 hz.2).1
  · apply (summable_nat_add_iff 1).mp
    simp_rw [zpow_neg,zpow_natCast]
    apply (tail_series hq hq1 (strip_inv hq hz).2).1.congr
    intro i
    rw [← rational_inv ((q:ℂ)^(i+1)*z⁻¹),mul_inv_rev,inv_inv,mul_comm z]

theorem series_eq (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ strip q) :
    latticeSeries q z = rationalTerm z + tailSeries q z + tailSeries q z⁻¹ := by
  have h3 := series_summable hq hq1 hz
  have h1 := (summable_int_iff_summable_nat_and_neg.mp h3).1
  unfold latticeSeries
  rw [← tsum_nat_add_neg_add_one h3]
  have h4 := (summable_int_iff_summable_nat_and_neg.mp h3).2
  have ha : Summable (fun n : ℕ => rationalTerm ((q:ℂ)^(-((n:ℤ)+1))*z)) := by
    simp only [← Nat.cast_succ]
    exact (summable_nat_add_iff 1).mpr h4
  rw [h1.tsum_add ha,h1.tsum_eq_zero_add]
  have h5 : (∑' i : ℕ, rationalTerm ((q:ℂ)^(-((i:ℤ)+1))*z)) = tailSeries q z⁻¹ := by
    apply tsum_congr
    intro i
    rw [← rational_inv ((q:ℂ)^(i+1)*z⁻¹),mul_inv_rev,inv_inv,mul_comm z,zpow_neg,← Nat.cast_succ,zpow_natCast]
  rw [h5]
  simp only [Nat.cast_zero,zpow_zero,one_mul,zpow_natCast,tailSeries]

theorem theta_ne (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ strip q) (hz1 : z ≠ 1) :
    thetaProd q z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz1.symm) (tail_ne hq hq1 hz.2))
    (tail_ne hq hq1 (strip_inv hq hz).2)



def correction (q : ℝ) (y z : ℂ) :=
  y * (tailProd q 1)^4 * thetaProd q (z/y) * thetaProd q (z*y) /
    (thetaProd q z ^ 2 * thetaProd q y ^ 2)

def difference (q : ℝ) (y z : ℂ) :=
  latticeSeries q z - latticeSeries q y + correction q y z

theorem correction_shift (hq : 0 < q) (hq1 : q < 1) {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) :
    correction q y ((q:ℂ)*z) = correction q y z := by
  unfold correction
  rw [mul_div_assoc (q:ℂ) z y, mul_assoc (q:ℂ) z y,theta_shift hq hq1 (div_ne_zero hz hy),
    theta_shift hq hq1 (mul_ne_zero hz hy),theta_shift hq hq1 hz]
  rw [inv_div, mul_inv_rev, mul_comm y⁻¹ z⁻¹, mul_pow, neg_sq]
  have he : (-(y/z)) * (-(z⁻¹*y⁻¹)) = (z⁻¹)^2 := by field_simp
  rw [show y * tailProd q 1 ^ 4 * (-(y/z) * thetaProd q (z/y)) *
    (-(z⁻¹*y⁻¹) * thetaProd q (z*y)) =
    (-(y/z)) * (-(z⁻¹*y⁻¹)) * (y * tailProd q 1 ^ 4 * thetaProd q (z/y) * thetaProd q (z*y)) by ring,
    he, mul_assoc (z⁻¹^2) (thetaProd q z ^ 2)]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hz))]

theorem difference_shift (hq : 0 < q) (hq1 : q < 1) {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) :
    difference q y ((q:ℂ)*z) = difference q y z := by
  unfold difference
  rw [series_shift hq,correction_shift hq hq1 hy hz]

theorem difference_periodic (hq : 0 < q) (hq1 : q < 1) {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    difference q y ((q:ℂ)^k*z) = difference q y z := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k:ℤ) 1,zpow_add₀ hq0,zpow_one,mul_assoc,difference_shift hq hq1 hy
      (mul_ne_zero (zpow_ne_zero _ hq0) hz),ih]
  | pred k ih =>
    have h := difference_shift hq hq1 hy
      (mul_ne_zero (zpow_ne_zero (-(k:ℤ)-1) hq0) hz)
    rw [← mul_assoc] at h
    have he : (q:ℂ) * (q:ℂ)^(-(k:ℤ)-1) = (q:ℂ)^(-(k:ℤ)) := by
      calc
        _ = (q:ℂ)^(1:ℤ) * (q:ℂ)^(-(k:ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ hq0, show (1:ℤ)+(-(k:ℤ)-1) = -(k:ℤ) by ring]
    rw [he,ih] at h
    exact h.symm



def numerator (q : ℝ) (y z : ℂ) :=
  z + y * tailProd q 1 ^ 4 * thetaProd q (z/y) * thetaProd q (z*y) /
    ((tailProd q z * tailProd q z⁻¹)^2 * thetaProd q y ^ 2)

theorem numerator_one (q : ℝ) {y : ℂ} (hy : y ≠ 0) (hy1 : thetaProd q y ≠ 0)
    (hp : tailProd q 1 ≠ 0) : numerator q y 1 = 0 := by
  unfold numerator
  rw [one_div,one_mul,inv_one,theta_inv hy]
  field_simp
  ring

theorem numerator_inv (q : ℝ) {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) :
    numerator q y z⁻¹ = z⁻¹^2 * numerator q y z := by
  unfold numerator
  rw [inv_inv,show z⁻¹/y = (z*y)⁻¹ by field_simp,
    show z⁻¹*y = (z/y)⁻¹ by field_simp,theta_inv (mul_ne_zero hz hy),
    theta_inv (div_ne_zero hz hy)]
  rw [mul_comm (tailProd q z⁻¹) (tailProd q z),mul_inv_rev,inv_div]
  field_simp

theorem numerator_analytic (hq : 0 < q) (hq1 : q < 1) {y : ℂ} (hy : y ≠ 0)
    (hy1 : thetaProd q y ≠ 0) : DifferentiableOn ℂ (numerator q y) (strip q) := by
  intro z hz
  have hz0 := strip_ne hq hz
  have h1 : DifferentiableAt ℂ (fun t => thetaProd q (t/y)) z :=
    DifferentiableAt.comp z (g := thetaProd q) (f := fun t => t/y) (theta_analytic hq hq1 (div_ne_zero hz0 hy))
      (show DifferentiableAt ℂ (fun t => t/y) z by fun_prop)
  have h2 : DifferentiableAt ℂ (fun t => thetaProd q (t*y)) z :=
    DifferentiableAt.comp z (g := thetaProd q) (f := fun t => t*y) (theta_analytic hq hq1 (mul_ne_zero hz0 hy))
      (show DifferentiableAt ℂ (fun t => t*y) z by fun_prop)
  have h3 : DifferentiableAt ℂ (fun t => tailProd q t⁻¹) z :=
    (tail_analytic hq hq1 _).comp z (differentiableAt_id.inv hz0)
  have h4 := ((tail_analytic hq hq1 z).mul h3).pow 2
  have hn := mul_ne_zero (tail_ne hq hq1 hz.2) (tail_ne hq hq1 (strip_inv hq hz).2)
  have he := mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 hy1)
  exact (differentiableAt_id.add (((h1.const_mul (y * tailProd q 1 ^ 4)).mul h2).div
    (h4.mul_const (thetaProd q y ^ 2)) he)).differentiableWithinAt

theorem numerator_deriv (hq : 0 < q) (hq1 : q < 1) {y : ℂ} (hy : y ≠ 0)
    (hy1 : thetaProd q y ≠ 0) : deriv (numerator q y) 1 = 0 := by
  have hd := (numerator_analytic hq hq1 hy hy1).differentiableAt
    ((strip_open q).mem_nhds (strip_one hq hq1))
  have h0 := numerator_one q hy hy1 (tail_ne hq hq1 (strip_one hq hq1).2)
  have hd1 : HasDerivAt (fun z => z⁻¹) (-1) (1:ℂ) := by
    have h := (hasDerivAt_id' (1:ℂ)).inv one_ne_zero
    norm_num at h
    exact h
  have h1 := (show HasDerivAt (numerator q y) (deriv (numerator q y) 1) (1:ℂ)⁻¹ by
    rw [inv_one]; exact hd.hasDerivAt).comp 1 hd1
  have h2 := (hd1.pow 2).mul hd.hasDerivAt
  have he : (numerator q y ∘ fun z : ℂ => z⁻¹) =ᶠ[𝓝 1] (fun z => z⁻¹^2 * numerator q y z) := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    exact numerator_inv q hy hz
  have h3 := (h1.congr_of_eventuallyEq he.symm).unique h2
  norm_num [h0] at h3
  linear_combination -h3/2



def localDiff (q : ℝ) (y z : ℂ) :=
  dslope (dslope (numerator q y) 1) 1 z + tailSeries q z + tailSeries q z⁻¹ - latticeSeries q y

def extended (q : ℝ) (y z : ℂ) :=
  if thetaProd q z = 0 then localDiff q y 1 else difference q y z

theorem local_eq (hq : 0 < q) (hq1 : q < 1) {y z : ℂ} (hy : y ≠ 0)
    (hy1 : thetaProd q y ≠ 0) (hz : z ∈ strip q) :
    extended q y z = localDiff q y z := by
  unfold extended
  by_cases h : z = 1
  · subst z
    simp [thetaProd]
  rw [if_neg (theta_ne hq hq1 hz h)]
  unfold difference localDiff
  rw [series_eq hq hq1 hz,dslope_of_ne _ h, slope_def_field,dslope_same,numerator_deriv hq hq1 hy hy1,
    dslope_of_ne _ h,slope_def_field,
    numerator_one q hy hy1 (tail_ne hq hq1 (strip_one hq hq1).2)]
  unfold rationalTerm correction numerator
  rw [show thetaProd q z = (1-z)*(tailProd q z*tailProd q z⁻¹) by unfold thetaProd; ring,
    mul_pow]
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hn' : z-1 ≠ 0 := sub_ne_zero.mpr h
  have ht := tail_ne hq hq1 hz.2
  have ht' := tail_ne hq hq1 (strip_inv hq hz).2
  field_simp
  ring

theorem extended_analytic (hq : 0 < q) (hq1 : q < 1) {y : ℂ} (hy : y ≠ 0)
    (hy1 : thetaProd q y ≠ 0) : DifferentiableOn ℂ (extended q y) (strip q) := by
  have hd := numerator_analytic hq hq1 hy hy1
  have h1 := (strip_open q).mem_nhds (strip_one hq hq1)
  have h2 := (Complex.differentiableOn_dslope h1).mpr ((Complex.differentiableOn_dslope h1).mpr hd)
  apply DifferentiableOn.congr _ (fun z hz => local_eq hq hq1 hy hy1 hz)
  intro z hz
  have h3 := (tail_series hq hq1 hz.2).2
  have h4 := (tail_series hq hq1 (strip_inv hq hz).2).2
  have h5 := h4.comp z (differentiableAt_id.inv (strip_ne hq hz))
  exact (((h2 z hz).add h3.differentiableWithinAt).add h5.differentiableWithinAt).sub_const _

theorem extended_shift (hq : 0 < q) (hq1 : q < 1) {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) :
    extended q y ((q:ℂ)*z) = extended q y z := by
  unfold extended
  rw [difference_shift hq hq1 hy hz]
  apply if_congr _ rfl rfl
  rw [theta_shift hq hq1 hz,mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (inv_ne_zero hz))



theorem extended_periodic (hq : 0 < q) (hq1 : q < 1) {y z : ℂ}
    (hy : y ≠ 0) (hz : z ≠ 0) (k : ℤ) : extended q y ((q:ℂ)^k*z) = extended q y z := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k:ℤ) 1,zpow_add₀ hq0,zpow_one,mul_assoc,extended_shift hq hq1 hy
      (mul_ne_zero (zpow_ne_zero _ hq0) hz),ih]
  | pred k ih =>
    have h := extended_shift hq hq1 hy (mul_ne_zero (zpow_ne_zero (-(k:ℤ)-1) hq0) hz)
    have he : (q:ℂ) * (q:ℂ)^(-(k:ℤ)-1) = (q:ℂ)^(-(k:ℤ)) := by
      calc
        _ = (q:ℂ)^(1:ℤ) * (q:ℂ)^(-(k:ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ hq0, show (1:ℤ)+(-(k:ℤ)-1) = -(k:ℤ) by ring]
    rw [← mul_assoc,he,ih] at h
    exact h.symm

theorem reduce_annulus (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    ∃ k : ℤ, 1 ≤ ‖(q:ℂ)^k*z‖ ∧ ‖(q:ℂ)^k*z‖ < q⁻¹ := by
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hz) ((one_lt_inv₀ hq).mpr hq1)
  have h1 := hk.1
  have h2 := hk.2
  rw [inv_zpow] at h1
  rw [zpow_add₀ (inv_ne_zero hq.ne'),zpow_one,inv_zpow] at h2
  refine ⟨k,?_⟩
  rw [norm_mul,norm_zpow,Complex.norm_real,Real.norm_of_nonneg hq.le]
  have hp : 0 < q^k := by positivity
  constructor
  · rw [← inv_inv (q^k), one_le_inv_mul₀ (inv_pos.mpr hp)]
    exact h1
  · rw [mul_comm,← lt_div_iff₀ hp, div_eq_mul_inv,mul_comm]
    exact h2



theorem extended_const (hq : 0 < q) (hq1 : q < 1) {y : ℂ} (hy : y ≠ 0)
    (hy1 : thetaProd q y ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    extended q y z = extended q y y := by
  have hd := extended_analytic hq hq1 hy hy1
  let g := fun t : ℂ => extended q y (Complex.exp t)
  have hg : Differentiable ℂ g := by
    intro t
    obtain ⟨k,hk,hk'⟩ := reduce_annulus hq hq1 (Complex.exp_ne_zero t)
    have h1 : (q:ℂ)^k * Complex.exp t ∈ strip q := ⟨hq1.trans_le hk,hk'⟩
    have h2 := hd.differentiableAt ((strip_open q).mem_nhds h1)
    have h3 : DifferentiableAt ℂ (fun w => (q:ℂ)^k * Complex.exp w) t := by fun_prop
    have h4 := h2.comp t h3
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun w =>
      (extended_periodic hq hq1 hy (Complex.exp_ne_zero w) k).symm)
  let S := Metric.closedBall (0:ℂ) q⁻¹ ∩ {w : ℂ | 1 ≤ ‖w‖}
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hh : ContinuousOn (extended q y) S := by
    intro w hw
    have hw1 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw.2)
    obtain ⟨k,hk,hk'⟩ := reduce_annulus hq hq1 hw1
    have h1 : (q:ℂ)^k * w ∈ strip q := ⟨hq1.trans_le hk,hk'⟩
    have h2 := hd.differentiableAt ((strip_open q).mem_nhds h1)
    have h3 : DifferentiableAt ℂ (fun t => (q:ℂ)^k * t) w := by fun_prop
    have h4 := h2.comp w h3
    have h5 : DifferentiableAt ℂ (extended q y) w := by
      apply h4.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hw1] with v hv
      exact (extended_periodic hq hq1 hy hv k).symm
    exact h5.continuousAt.continuousWithinAt
  have hb : Bornology.IsBounded (Set.range g) := by
    apply (hc.image_of_continuousOn hh).isBounded.subset
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,hk,hk'⟩ := reduce_annulus hq hq1 (Complex.exp_ne_zero t)
    exact ⟨(q:ℂ)^k * Complex.exp t, ⟨by simpa using hk'.le,hk⟩,
      extended_periodic hq hq1 hy (Complex.exp_ne_zero t) k⟩
  have he := hg.apply_eq_apply_of_bounded hb (Complex.log z) (Complex.log y)
  exact (by simpa [g,Complex.exp_log hz,Complex.exp_log hy] using he)

theorem addition_formula (hq : 0 < q) (hq1 : q < 1) {y z : ℂ} (hy : y ∈ strip q) (hy1 : y ≠ 1)
    (hz : z ∈ strip q) (hz1 : z ≠ 1) :
    latticeSeries q z - latticeSeries q y = - correction q y z := by
  have hy' := strip_ne hq hy
  have h := extended_const hq hq1 hy' (theta_ne hq hq1 hy hy1) (strip_ne hq hz)
  unfold extended at h
  rw [if_neg (theta_ne hq hq1 hz hz1),if_neg (theta_ne hq hq1 hy hy1)] at h
  have he : correction q y y = 0 := by simp [correction,div_self hy',thetaProd]
  unfold difference at h
  rw [he,sub_self,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h



theorem residue_product (hq : 0 < q) (hq1 : q < 1) :
    tailProd q 1 = tailProd (q^5) 1 * thetaProd (q^5) q * thetaProd (q^5) ((q:ℂ)^2) := by
  let Q := q^5
  have hQ : 0 < Q := pow_pos hq _
  have hQ1 : Q < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  let F := fun (i : ℕ) (n : ℕ) => ∏ j ∈ range n, (1-(q:ℂ)^(5*j+i))
  let A := fun n : ℕ => ∏ j ∈ range n, (1-(q:ℂ)^(j+1))
  have h1 : ∀ n : ℕ, A (5*n) = F 5 n * F 1 n * F 4 n * F 2 n * F 3 n := by
    intro n
    induction n with
    | zero => simp [A,F]
    | succ n ih =>
      have hA (k : ℕ) : A (k+1) = A k * (1-(q:ℂ)^(k+1)) := prod_range_succ _ _
      have hF (i : ℕ) : F i (n+1) = F i n * (1-(q:ℂ)^(5*n+i)) := prod_range_succ _ _
      rw [show 5*(n+1) = 5*n+1+1+1+1+1 by omega]
      simp only [hA,hF]
      rw [show 5*n+1+1+1+1+1 = 5*n+5 by omega, show 5*n+1+1+1+1 = 5*n+4 by omega,
        show 5*n+1+1+1 = 5*n+3 by omega, show 5*n+1+1 = 5*n+2 by omega,ih]
      ring
  have h2 : Tendsto A atTop (𝓝 (tailProd q 1)) := by
    have h := (tail_multipliable hq hq1 1).tendsto_prod_tprod_nat
    simpa [A,tailProd] using h
  have h3 (i : ℕ) (hi : i ≤ 5) : Tendsto (F i) atTop
      (𝓝 (tailProd Q ((q:ℂ)^(5-i))⁻¹)) := by
    have h := (tail_multipliable hQ hQ1 ((q:ℂ)^(5-i))⁻¹).tendsto_prod_tprod_nat
    apply h.congr
    intro n
    refine prod_congr rfl (fun j _ => ?_)
    have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [show (Q:ℂ) = (q:ℂ)^5 by simp [Q],← pow_mul,
      show 5*(j+1) = 5*j+i+(5-i) by omega, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hp)]
  have h4 : Tendsto (fun n : ℕ => 5*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 5*n by omega) tendsto_id
  have he := tendsto_nhds_unique (h2.comp h4) (((((h3 5 (by decide)).mul (h3 1 (by decide))).mul
    (h3 4 (by decide))).mul (h3 2 (by decide))).mul (h3 3 (by decide)) |>.congr (fun n => (h1 n).symm))
  norm_num at he
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h5 (i : ℕ) (hi : i ≤ 5) :
      tailProd Q ((q:ℂ)^(5-i))⁻¹ = (1-(q:ℂ)^i) * tailProd Q ((q:ℂ)^i) := by
    rw [tail_shift hQ hQ1]
    rw [show (Q:ℂ)*((q:ℂ)^(5-i))⁻¹ = (q:ℂ)^i by
      rw [show (Q:ℂ) = (q:ℂ)^5 by simp [Q], show (q:ℂ)^5 = (q:ℂ)^i * (q:ℂ)^(5-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
      exact mul_inv_cancel_right₀ (pow_ne_zero _ hp) _]
  rw [h5 1 (by decide),h5 2 (by decide)] at he
  unfold thetaProd
  rw [he,pow_one]
  ring


theorem tail_euler (hq : 0 < q) (hq1 : q < 1) : tailProd q 1 = (euler q : ℂ) := by
  have h : Multipliable (fun n : ℕ => 1-q^(n+1)) := by
    apply multipliable_one_add_of_summable (f := fun n => -(q^(n+1)))
    simpa only [norm_neg,Real.norm_of_nonneg (pow_nonneg hq.le _)] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq1)
  have he := h.map_tprod Complex.ofRealHom Complex.continuous_ofReal
  simpa [tailProd,euler] using he.symm

theorem strip_powers (hq : 0 < q) (hq1 : q < 1) (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
    ((q:ℂ)^k) ∈ strip (q^5) ∧ (q:ℂ)^k ≠ 1 := by
  have h : q^k < 1 := pow_lt_one₀ hq.le hq1 hk.ne'
  have h1 : q^5 < q^k := pow_lt_pow_right_of_lt_one₀ hq hq1 hk'
  have h2 : 1 < (q^5)⁻¹ := (one_lt_inv₀ (pow_pos hq 5)).mpr (pow_lt_one₀ hq.le hq1 (by decide))
  refine ⟨?_,?_⟩
  · simp only [strip, Set.mem_ofPred_eq, norm_pow,Complex.norm_real,Real.norm_of_nonneg hq.le]
    exact ⟨h1,h.trans h2⟩
  · intro he
    have h3 : q^k = 1 := by exact_mod_cast he
    exact h.ne h3

theorem lambert_product (hq : 0 < q) (hq1 : q < 1) :
    latticeSeries (q^5) q - latticeSeries (q^5) ((q:ℂ)^2) =
      (q:ℂ) * tailProd (q^5) 1 ^ 5 / tailProd q 1 := by
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hQ : 0 < q^5 := pow_pos hq _
  have hQ1 : q^5 < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  have hx := strip_powers hq hq1 1 (by decide) (by decide)
  rw [pow_one] at hx
  have hy := strip_powers hq hq1 2 (by decide) (by decide)
  have he := addition_formula hQ hQ1 hy.1 hy.2 hx.1 hx.2
  have h1 := theta_ne hQ hQ1 hx.1 hx.2
  have h2 := theta_ne hQ hQ1 hy.1 hy.2
  have h3 := tail_ne hQ hQ1 (strip_one hQ hQ1).2
  have h4 : thetaProd (q^5) ((q:ℂ)*q^2) = thetaProd (q^5) ((q:ℂ)^2) := by
    rw [show (q:ℂ)*q^2 = (↑(q^5):ℂ)*((q:ℂ)^2)⁻¹ by push_cast; field_simp]
    rw [theta_shift hQ hQ1 (inv_ne_zero (pow_ne_zero _ hp)),inv_inv,
      theta_inv (pow_ne_zero _ hp)]
    field_simp
  rw [he,residue_product hq hq1]
  unfold correction
  rw [h4,show (q:ℂ)/q^2 = (q:ℂ)⁻¹ by field_simp,theta_inv hp]
  field_simp

def chi : ArithmeticFunction ℝ := ⟨fun n => (sign5 n : ℝ), by simp [sign5]⟩

theorem chi_mult : chi.IsMultiplicative := by
  refine ⟨by norm_num [chi,sign5], ?_⟩
  intro m n _
  change (sign5 (m*n) : ℝ) = (sign5 m : ℝ) * (sign5 n : ℝ)
  exact_mod_cast (show sign5 (m*n) = sign5 m * sign5 n by
    have h : ∀ a b : Fin 5, sign5 (a.val*b.val) = sign5 a.val * sign5 b.val := by decide
    have he := h ⟨m%5, Nat.mod_lt _ (by decide)⟩ ⟨n%5, Nat.mod_lt _ (by decide)⟩
    dsimp only at he
    unfold sign5 at he ⊢
    rw [Nat.mul_mod m n]
    simpa only [Nat.mod_mod] using he)

def arith : ArithmeticFunction ℝ := chi * (↑ArithmeticFunction.id : ArithmeticFunction ℝ)

theorem arith_mult : arith.IsMultiplicative :=
  chi_mult.mul ArithmeticFunction.isMultiplicative_id.natCast

def termPair (q : ℝ) (p : ℕ × ℕ) := chi p.1 * p.2 * q^(p.1*p.2)

theorem pair_sum (hq : 0 < q) (hq1 : q < 1) : Summable (termPair q) := by
  have h := summable_geometric_of_lt_one hq.le hq1
  have h' := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq.le])).summable
  refine ((h.mul_of_nonneg h' (by intro i; dsimp; positivity)
    (by intro i; dsimp; positivity)).div_const q).of_norm_bounded ?_
  rintro ⟨m,n⟩
  simp only [termPair]
  rcases m with _ | m
  · simp [chi,sign5]
    positivity
  rcases n with _ | n
  · simp
  have hc : ‖chi (m+1)‖ ≤ 1 := by
    change ‖(sign5 (m+1) : ℝ)‖ ≤ 1
    unfold sign5
    split_ifs <;> norm_num
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hq.le _),
    Real.norm_of_nonneg (Nat.cast_nonneg _),le_div_iff₀ hq]
  calc
    ‖chi (m+1)‖ * (↑(n+1) : ℝ) * q^((m+1)*(n+1)) * q ≤
        1 * (↑(n+1) : ℝ) * q^((m+1)*(n+1)) * q := by gcongr
    _ = (↑(n+1) : ℝ) * q^((m+1)*(n+1)+1) := by rw [pow_succ]; ring
    _ ≤ (↑(n+1) : ℝ) * q^((m+1)+(n+1)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_of_le_one hq.le hq1.le (by nlinarith [Nat.zero_le (m*n)])
    _ = _ := by rw [pow_add]; ring

def dirSeries (q : ℝ) (n : ℕ) := arith n * q^n

theorem dir_sum (hq : 0 < q) (hq1 : q < 1) :
    HasSum (dirSeries q) (∑' p, termPair q p) := by
  refine ((pair_sum hq hq1).hasSum.tsum_fiberwise (fun p => p.1*p.2)).congr_fun ?_
  intro n
  symm
  rcases eq_or_ne n 0 with rfl | hn
  · have h : ∀ p : ↥((fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {0}), termPair q p.val = 0 := by
      rintro ⟨⟨m,k⟩,hk⟩
      change m*k = 0 at hk
      rcases Nat.mul_eq_zero.mp hk with rfl | rfl <;> simp [termPair,chi,sign5]
    simp [dirSeries,h]
  have he : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n} = (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    ext p
    simp [Nat.mem_divisorsAntidiagonal,hn]
  rw [he]
  refine (Finset.tsum_subtype n.divisorsAntidiagonal (termPair q)).trans ?_
  rw [dirSeries,arith,ArithmeticFunction.mul_apply,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [termPair,(Nat.mem_divisorsAntidiagonal.mp hp).1]
  rfl

def row (q : ℝ) (m : ℕ) := chi m * (q^m / (1-q^m)^2)

theorem row_sum (hq : 0 < q) (hq1 : q < 1) :
    HasSum (row q) (∑' p, termPair q p) := by
  have h := pair_sum hq hq1
  rw [h.tsum_prod]
  have hh := h.hasSum.tsum_fiberwise Prod.fst
  have ha : ∀ m : ℕ, (∑' k, termPair q (m,k)) = row q m := by
    intro m
    rcases m with _ | m
    · simp [termPair, row,chi,sign5]
    have hm : ‖q^(m+1)‖ < 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg hq.le _)]
      exact pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero _)
    have he := (hasSum_coe_mul_geometric_of_norm_lt_one hm).mul_left (chi (m+1))
    exact (he.congr_fun (fun k => by simp only [termPair,pow_mul,mul_assoc])).tsum_eq
  have hs : Summable (fun m => ∑' k, termPair q (m,k)) := by
    refine hh.summable.congr ?_
    intro m
    let e : ℕ ≃ ↥(Prod.fst ⁻¹' {m} : Set (ℕ × ℕ)) :=
      ⟨fun k => ⟨(m,k),rfl⟩,fun p => p.val.2,fun _ => rfl,fun p =>
        Subtype.ext (Prod.ext (show m = p.val.1 from Eq.symm p.property) rfl)⟩
    exact (e.tsum_eq (fun p => termPair q p.val)).symm
  simp_rw [ha] at hs ⊢
  exact hs.hasSum

def block (q : ℝ) (k : ℕ) := ∑' i : ℕ, rationalTerm ((q:ℂ)^(i*5+k))

theorem blocks (hq : 0 < q) (hq1 : q < 1) :
    (↑(∑' n, dirSeries q n):ℂ) = block q 1 - block q 2 - block q 3 + block q 4 := by
  have hr := row_sum hq hq1
  rw [(dir_sum hq hq1).tsum_eq,← hr.tsum_eq, Complex.ofReal_tsum]
  let e := (Equiv.prodComm (Fin 5) ℕ).trans (Nat.divModEquiv 5).symm
  have hs : Summable (fun n => (row q n : ℂ)) :=
    hr.summable.norm.of_norm_bounded (fun n => by rw [Complex.norm_real])
  have he : Summable (fun c => (row q (e c) : ℂ)) := hs.comp_injective e.injective
  rw [← e.tsum_eq,he.tsum_prod,tsum_fintype,Fin.sum_univ_five]
  simp only [e,Equiv.trans_apply,Equiv.prodComm_apply,Nat.divModEquiv_symm_apply]
  have h (i k : ℕ) : (row q (i*5+k) : ℂ) = (sign5 k:ℂ) * rationalTerm ((q:ℂ)^(i*5+k)) := by
    simp [row,chi,sign5,rationalTerm]
    split_ifs <;> simp
  simp_rw [h]
  norm_num [sign5,block,tsum_neg]
  ring

theorem shift_limit (a : ℕ → ℝ) (ha : Summable (fun i => a i * (1/2:ℝ)^i))
    (n : ℕ) :
    Tendsto (fun x : ℝ => ∑' i, a (i+n) * x^i) (𝓝[>] 0) (𝓝 (a n)) := by
  have hs := ((summable_nat_add_iff n).mpr ha).norm.div_const ((1/2:ℝ)^n)
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (x : ℝ) (i : ℕ) => a (i+n) * x^i)
    (g := fun i => a (i+n) * (0:ℝ)^i) (𝓕 := 𝓝[>] 0) hs
  have ht : (∑' i, a (i+n) * (0:ℝ)^i) = a n := by
    rw [tsum_eq_single 0]
    · simp
    · intro i hi
      simp [zero_pow hi]
  rw [← ht]
  refine h (fun i => ?_) ?_
  · exact ((tendsto_id.mono_left nhdsWithin_le_nhds).pow i).const_mul _
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx hx' i
    change 0 < x at hx
    change x < 1/2 at hx'
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hx.le _),
      Real.norm_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _),pow_add,
      ← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
    gcongr

theorem unique_coeff (a b : ℕ → ℝ)
    (ha : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun i => a i * x^i))
    (hb : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun i => b i * x^i))
    (he : ∀ x : ℝ, 0 < x → x < 1 → (∑' i, a i * x^i) = ∑' i, b i * x^i)
    (n : ℕ) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := shift_limit a (ha (1/2) (by norm_num) (by norm_num)) n
    have h2 := shift_limit b (hb (1/2) (by norm_num) (by norm_num)) n
    refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
    change 0 < x at hx
    change x < 1 at hx'
    have h := he x hx hx'
    rw [← (ha x hx hx').sum_add_tsum_nat_add n,← (hb x hx hx').sum_add_tsum_nat_add n] at h
    have h0 : ∑ i ∈ range n, a i * x^i = ∑ i ∈ range n, b i * x^i :=
      sum_congr rfl (fun i hi => by rw [ih i (mem_range.mp hi)])
    rw [h0] at h
    have h3 := add_left_cancel h
    simp_rw [pow_add,← mul_assoc,tsum_mul_right] at h3
    exact mul_right_cancel₀ (pow_pos hx n).ne' h3

theorem lattice_blocks (hq : 0 < q) (hq1 : q < 1) (k : ℕ) (hk : 0 < k) (hk' : k < 5) :
    latticeSeries (q^5) ((q:ℂ)^k) = block q k + block q (5-k) := by
  have hQ : 0 < q^5 := pow_pos hq _
  have hQ1 : q^5 < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  have hz := (strip_powers hq hq1 k hk hk').1
  have hp : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 (i : ℕ) : (↑(q^5):ℂ)^(i+1) * (q:ℂ)^k = (q:ℂ)^((i+1)*5+k) := by
    push_cast
    rw [pow_add _ ((i+1)*5) k, mul_comm (i+1) 5, pow_mul]
  have h2 (i : ℕ) : (↑(q^5):ℂ)^(i+1) * ((q:ℂ)^k)⁻¹ = (q:ℂ)^(i*5+(5-k)) := by
    rw [show (↑(q^5):ℂ)^(i+1) = (q:ℂ)^(i*5+(5-k)+k) by
      push_cast
      rw [show i*5+(5-k)+k = 5*(i+1) by omega,pow_mul],pow_add]
    exact mul_inv_cancel_right₀ (pow_ne_zero _ hp) _
  have hs : Summable (fun i => rationalTerm ((q:ℂ)^(i*5+k))) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [h1] using (tail_series hQ hQ1 hz.2).1
  rw [series_eq hQ hQ1 hz,block,block,hs.tsum_eq_zero_add]
  simp only [tailSeries,h1,h2,zero_mul,zero_add]

theorem divisor_expansion (hq : 0 < q) (hq1 : q < 1) :
    (∑' n, dirSeries q n) = q * euler (q^5)^5 / euler q := by
  have he := lambert_product hq hq1
  have h1 := lattice_blocks hq hq1 1 (by decide) (by decide)
  have h2 := lattice_blocks hq hq1 2 (by decide) (by decide)
  rw [pow_one] at h1
  rw [h1,h2,tail_euler hq hq1,tail_euler (pow_pos hq 5)
    (pow_lt_one₀ hq.le hq1 (by decide))] at he
  apply Complex.ofReal_injective
  rw [blocks hq hq1]
  push_cast
  rw [← he]
  norm_num
  ring

theorem formula (n : ℕ) : (r n : ℝ) = arith n :=
  unique_coeff (fun i => (r i : ℝ)) arith
    (fun _ h h' => (mass_coefficient h h').1)
    (fun _ h h' => (dir_sum h h').summable)
    (fun _ h h' => (generating h h').trans (divisor_expansion h h').symm) n

theorem count_mult (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n) (hc : Nat.Coprime m n) :
    r (m*n) = r m * r n := by
  have h : (r (m*n) : ℝ) = (r m : ℝ) * (r n : ℝ) := by
    rw [formula,formula,formula]
    exact arith_mult.2 hc
  exact_mod_cast h

theorem divisor_formula (n : ℕ) :
    (r n : ℤ) = ∑ p ∈ n.divisorsAntidiagonal, sign5 p.1 * (p.2 : ℤ) := by
  have h : (r n : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, (sign5 p.1 : ℝ) * (p.2 : ℝ) := by
    rw [formula,arith,ArithmeticFunction.mul_apply]
    rfl
  exact_mod_cast h

theorem main' :
    (∀ n : ℕ, (sols n).Finite) ∧
    (∀ n : ℕ, (r n : ℤ) = ∑ p ∈ n.divisorsAntidiagonal, sign5 p.1 * (p.2 : ℤ)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → r (m*n) = r m * r n) := by
  exact ⟨finite_sols,divisor_formula,count_mult⟩

end

end OMA.P_mo_105448_c2

theorem OMA.solution : type_of% @OMA.S_mo_105448_c2.main := by
  exact OMA.P_mo_105448_c2.main'
