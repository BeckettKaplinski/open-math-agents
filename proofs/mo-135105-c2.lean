import OMAStatements.S_mo_135105_c2

open Polynomial Matrix Filter Topology
noncomputable section
namespace Interp

/- 取 N = X³ - X，D = 8281 + 10679 X + 2640 X²，Q = D + N，P = XQ + N。
前四个节点是 N'D - ND' 的根，后三个是 N 的根。
把 Q 换成 r = sD + b₃N、P 换成 p = Xr + sN 时，七个节点处的
导数方程在清除分母后仍然成立。 -/
def P : ℂ[X] := X^4 + 2641*X^3 + 10678*X^2 + 8280*X
def Q : ℂ[X] := X^3 + 2640*X^2 + 10678*X + 8281
def A : ℂ[X] := X^6 + 5280*X^5 + 6993596*X^4 + 56417760*X^3 +
  157770847*X^2 + 176849036*X + 68566680

lemma bez (f g u v : ℂ[X]) (k : ℕ) (hk : (k : ℂ) ≠ 0)
    (h : u*f + v*g = k) : IsCoprime f g := by
  refine ⟨C (k : ℂ)⁻¹ * u, C (k : ℂ)⁻¹ * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_natCast (C : ℂ →+* ℂ[X]), ← map_mul,
    inv_mul_cancel₀ hk, map_one]

set_option maxHeartbeats 1600000 in
lemma pq : IsCoprime P Q := by
  apply bez P Q (-85209601*X^2 - 224864913841*X - 676495966919)
    (85209601*X^3 + 224950123442*X^2 + 676407534120*X + 5227200) 43286443200 (by norm_num)
  unfold P Q
  ring

set_option maxHeartbeats 1600000 in
lemma aq : IsCoprime A Q := by
  apply bez A Q (55864726822293611*X^2 + 147424009766205976571*X + 441172175757816697069)
    (-55864726822293611*X^5 - 294906888577061109611*X^4 - 390384564390360901155807*X^3 -
    2740388480644595685345567*X^2 - 5932098780492644690736884*X - 3652888077682073578104120)
    145228804723666306843200 (by norm_num)
  unfold A Q
  ring

set_option maxHeartbeats 1600000 in
lemma wr : derivative P * Q - P * derivative Q = A := by
  unfold P Q A
  simp [derivative_mul, map_ofNat]
  ring

lemma pd : P.natDegree ≤ 4 := by unfold P; compute_degree!
lemma qd : Q.natDegree ≤ 3 := by unfold Q; compute_degree!
lemma ad : A.natDegree = 6 := by unfold A; compute_degree!

def z : Fin 7 → ℂ := ![-13/2,-13/11,-7/8,7/15,0,1,-1]
def a : Fin 7 → ℂ := ![1,1,1,1,8280/8281,10801/10800,122/121]
set_option maxHeartbeats 1600000 in
lemma inj : Function.Injective z := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [z]

set_option maxHeartbeats 1600000 in
lemma vals (i : Fin 7) : Q.eval (z i) ≠ 0 ∧ A.eval (z i) / Q.eval (z i)^2 = a i := by
  fin_cases i <;> norm_num [Q,A,z,a]

abbrev V := Fin 4 → ℂ
def base : V := ![8281,10678,2640,1]
lemma qc (i : Fin 4) : Q.coeff i.val = base i := by
  fin_cases i <;> norm_num [Q,base,coeff_X_pow,coeff_natCast_mul,coeff_X]


def q (b : V) (x : ℂ) := b 0 + b 1*x + b 2*x^2 + b 3*x^3
def dq (b : V) (x : ℂ) := b 1 + 2*b 2*x + 3*b 3*x^2
def s (b : V) := b 0 / 8281
def u (b : V) := 10679*s b - b 3
def v (b : V) := 2640*s b
def r (b : V) (x : ℂ) := b 0 + u b*x + v b*x^2 + b 3*x^3
def dr (b : V) (x : ℂ) := u b + 2*v b*x + 3*b 3*x^2
def p (b : V) (x : ℂ) := x*r b x + s b*(x^3-x)
def dp (b : V) (x : ℂ) := r b x + x*dr b x + s b*(3*x^2-1)

set_option maxHeartbeats 1600000 in
lemma family (b : V) (i : Fin 7) :
    dp b (z i)*r b (z i) - p b (z i)*dr b (z i) = a i*r b (z i)^2 := by
  fin_cases i <;> norm_num [dp,p,r,dr,u,v,s,z,a] <;> ring

abbrev W := Fin 6 → ℂ
/- 以扰动后分母的常数项和三次项选定 r，并从分子中减去分母的
常数倍以消去常数项。与 (p,r) 相比，尚有分子的四项和分母的两项。
两组导数方程相减，恰好得到下面的线性式，见 identityRow。 -/
def row (x y f g h j k : ℂ) : W :=
  ![f-x*g, 2*x*f-x^2*g, 3*x^2*f-x^3*g, 4*x^3*f-x^4*g,
    j*x-h-y*x*(f+k), j*x^2-2*x*h-y*x^2*(f+k)]

def mat (b : V) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i =>
  let x := z i.castSucc
  row x (a i.castSucc) (q b x) (dq b x) (p b x) (dp b x) (r b x)

set_option maxHeartbeats 1600000 in
lemma cmat : Continuous mat := by
  apply continuous_matrix
  intro i j
  fin_cases j <;> simp [mat,row,q,dq,p,dp,r,dr,u,v,s] <;> fun_prop

/- 以下线性组合来自原分母处矩阵的逆。 -/
set_option maxHeartbeats 4000000 in
lemma ker (w : W) (h : (mat base).mulVec w = 0) : w = 0 := by
  have b0 : base 0 = 8281 := rfl
  have b1 : base 1 = 10678 := rfl
  have b2 : base 2 = 2640 := rfl
  have b3 : base 3 = 1 := rfl
  have h0 := congrFun h 0
  change dotProduct (row (-13/2) (1) (q base (-13/2)) (dq base (-13/2))
    (p base (-13/2)) (dp base (-13/2)) (r base (-13/2))) w = 0 at h0
  norm_num [dotProduct,Fin.sum_univ_succ,row,q,dq,p,dp,r,dr,u,v,s,b0,b1,b2,b3] at h0
  have h1 := congrFun h 1
  change dotProduct (row (-13/11) (1) (q base (-13/11)) (dq base (-13/11))
    (p base (-13/11)) (dp base (-13/11)) (r base (-13/11))) w = 0 at h1
  norm_num [dotProduct,Fin.sum_univ_succ,row,q,dq,p,dp,r,dr,u,v,s,b0,b1,b2,b3] at h1
  have h2 := congrFun h 2
  change dotProduct (row (-7/8) (1) (q base (-7/8)) (dq base (-7/8))
    (p base (-7/8)) (dp base (-7/8)) (r base (-7/8))) w = 0 at h2
  norm_num [dotProduct,Fin.sum_univ_succ,row,q,dq,p,dp,r,dr,u,v,s,b0,b1,b2,b3] at h2
  have h3 := congrFun h 3
  change dotProduct (row (7/15) (1) (q base (7/15)) (dq base (7/15))
    (p base (7/15)) (dp base (7/15)) (r base (7/15))) w = 0 at h3
  norm_num [dotProduct,Fin.sum_univ_succ,row,q,dq,p,dp,r,dr,u,v,s,b0,b1,b2,b3] at h3
  have h4 := congrFun h 4
  change dotProduct (row (0) (8280/8281) (q base (0)) (dq base (0))
    (p base (0)) (dp base (0)) (r base (0))) w = 0 at h4
  norm_num [dotProduct,Fin.sum_univ_succ,row,q,dq,p,dp,r,dr,u,v,s,b0,b1,b2,b3] at h4
  have h5 := congrFun h 5
  change dotProduct (row (1) (10801/10800) (q base (1)) (dq base (1))
    (p base (1)) (dp base (1)) (r base (1))) w = 0 at h5
  norm_num [dotProduct,Fin.sum_univ_succ,row,q,dq,p,dp,r,dr,u,v,s,b0,b1,b2,b3] at h5
  funext i
  fin_cases i <;> norm_num
  · linear_combination (1/8281) * 8281 * h4
  · linear_combination (122200119974603591/802457131366873125) * h0 + (-420365202398992703171/12832925160881479680) * h1 + (-2098454773934854144/41360778896101875) * h2 + (-40549310885721178125/293578200895479808) * h3 + (10774927882317/65154755120) * 8281 * h4 + (46691354156707/1472886144000) * h5
  · change w 2 = 0
    linear_combination (10863846551543819/72950648306079375) * h0 + (-405668047393744498429/12832925160881479680) * h1 + (-2064862850825056256/41360778896101875) * h2 + (-3604789328834165625/26688927354134528) * h3 + (19568161350817/121001688080) * 8281 * h4 + (45659077246493/1472886144000) * h5
  · change w (Fin.succ (2)) = 0
    linear_combination (4521419584/324225103582575) * h0 + (-13175196592855/4455876791972736) * h1 + (-867018735616/183825683982675) * h2 + (-5302187859375/417014489908352) * h3 + (161193780/10587647707) * 8281 * h4 + (298507/102283760) * h5
  · change w (Fin.succ (Fin.succ (2))) = 0
    linear_combination (97769048481653231/641965705093498500) * h0 + (-19783705212297551371/603902360512069632) * h1 + (-419729027117310976/8272155779220375) * h2 + (-9541895170951265625/69077223740112896) * h3 + (112069550570961/677609453248) * 8281 * h4 + (37356516856987/1178308915200) * h5
  · change w (Fin.succ (Fin.succ (Fin.succ (2)))) = 0
    linear_combination (95601849650826289/641965705093498500) * h0 + (-19090233134632765589/603902360512069632) * h1 + (-412973507524434944/8272155779220375) * h2 + (-9330045605616234375/69077223740112896) * h3 + (109581770271759/677609453248) * 8281 * h4 + (36527256757253/1178308915200) * h5

lemma localMat : ∃ ε : ℝ, 0 < ε ∧ ∀ b : V, dist b base < ε →
    b 0 ≠ 0 ∧ Function.Injective (mat b).mulVec := by
  have hi : Function.Injective (mat base).mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply ker
    rw [mulVec_sub,h,sub_self]
  have hd : (mat base).det ≠ 0 := by
    rwa [mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hi
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [(continuous_apply (0 : Fin 4) (A := fun _ => ℂ)).continuousAt.eventually_ne
    (show base 0 ≠ 0 by norm_num [base]), cmat.matrix_det.continuousAt.eventually_ne hd] with b hb he
  exact ⟨hb, mulVec_injective_iff_isUnit.mpr ((mat b).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr he))⟩

abbrev U := Fin 5 → ℂ
def f (c : U) (x : ℂ) := c 0 + c 1*x + c 2*x^2 + c 3*x^3 + c 4*x^4
def df (c : U) (x : ℂ) := c 1 + 2*c 2*x + 3*c 3*x^2 + 4*c 4*x^3

def diff (b : V) (c : U) (t : ℂ) : W :=
  ![c 1 - t*b 1 - b 0 + s b, c 2 - t*b 2 - u b, c 3 - t*b 3 - v b - s b,
    c 4 - b 3, b 1 - u b, b 2 - v b]

set_option maxHeartbeats 1600000 in
lemma identityRow (b : V) (c : U) (t x y : ℂ) (ht : c 0 = t*b 0) :
    dotProduct (row x y (q b x) (dq b x) (p b x) (dp b x) (r b x)) (diff b c t) =
    (df c x*q b x - f c x*dq b x - y*q b x^2) -
    (dp b x*r b x - p b x*dr b x - y*r b x^2) := by
  simp [dotProduct, Fin.sum_univ_succ,row,diff,df,f,ht,dp,p,dr,r,dq,q]
  ring

set_option maxHeartbeats 1600000 in
lemma rigid (b : V) (c : U) (hb : b 0 ≠ 0) (hi : Function.Injective (mat b).mulVec)
    (h : ∀ i : Fin 6, df c (z i.castSucc)*q b (z i.castSucc) -
      f c (z i.castSucc)*dq b (z i.castSucc) = a i.castSucc*q b (z i.castSucc)^2) :
    df c (z 6)*q b (z 6) - f c (z 6)*dq b (z 6) = a 6*q b (z 6)^2 := by
  let t := c 0 / b 0
  have ht : c 0 = t*b 0 := (div_mul_cancel₀ _ hb).symm
  have hw : diff b c t = 0 := by
    apply hi
    rw [mulVec_zero]
    funext i
    simp only [mulVec,mat,of_apply,identityRow b c t _ _ ht, h i, family,sub_self,Pi.zero_apply]
  have e := identityRow b c t (z 6) (a 6) ht
  rw [hw,dotProduct_zero,family,sub_self,sub_zero] at e
  exact sub_eq_zero.mp e.symm

set_option maxHeartbeats 1600000 in
lemma expandP (F : ℂ[X]) (h : F.natDegree ≤ 4) (x : ℂ) :
    F.eval x = f (fun i => F.coeff i.val) x ∧
    (derivative F).eval x = df (fun i => F.coeff i.val) x := by
  have he := F.as_sum_range_C_mul_X_pow' (show F.natDegree < 5 by omega)
  constructor
  · conv => lhs; rw [he]
    norm_num [Finset.sum_range_succ,f]
  · conv => lhs; rw [he]
    norm_num [Finset.sum_range_succ,df,derivative_C_mul]
    ring

set_option maxHeartbeats 1600000 in
lemma expandQ (G : ℂ[X]) (h : G.natDegree ≤ 3) (x : ℂ) :
    G.eval x = q (fun i => G.coeff i.val) x ∧
    (derivative G).eval x = dq (fun i => G.coeff i.val) x := by
  have he := G.as_sum_range_C_mul_X_pow' (show G.natDegree < 4 by omega)
  constructor
  · conv => lhs; rw [he]
    norm_num [Finset.sum_range_succ,q]
  · conv => lhs; rw [he]
    norm_num [Finset.sum_range_succ,dq,derivative_C_mul]
    ring

set_option maxHeartbeats 1600000 in
lemma impossible (F G : ℂ[X]) (hf : F.natDegree ≤ 4) (hg : G.natDegree ≤ 3)
    (hb : G.coeff 0 ≠ 0)
    (hi : Function.Injective (mat (fun i => G.coeff i.val)).mulVec)
    (y : Fin 7 → ℂ) (hy : ∀ i : Fin 6, y i.castSucc = a i.castSucc)
    (he : ∀ i, G.eval (z i) ≠ 0 ∧
      (derivative F * G - F * derivative G).eval (z i) / G.eval (z i)^2 = y i) :
    y 6 = a 6 := by
  let b : V := fun i => G.coeff i.val
  let c : U := fun i => F.coeff i.val
  have eq (i : Fin 7) : df c (z i)*q b (z i) - f c (z i)*dq b (z i) = y i*q b (z i)^2 := by
    have e := (div_eq_iff (pow_ne_zero 2 (he i).1)).mp (he i).2
    rw [eval_sub, eval_mul, eval_mul, (expandP F hf _).1, (expandP F hf _).2,
      (expandQ G hg _).1, (expandQ G hg _).2] at e
    exact e
  have hr := rigid b c hb hi (fun i => by rw [eq, hy])
  have hn : q b (z 6) ≠ 0 := by
    have h := (he 6).1
    rw [(expandQ G hg _).1] at h
    exact h
  exact mul_right_cancel₀ (pow_ne_zero 2 hn) ((eq 6).symm.trans hr)

end Interp
open Interp

set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105_c2.main) := by
  intro h
  have hq : Q ≠ 0 := by
    intro e
    have hn := (vals 0).1
    simp [e] at hn
  have ha : A ≠ 0 := by
    intro e
    have hd := ad
    simp [e] at hd
  have hh := h P Q A (Q^2) pq hq aq.pow_right ha (pow_ne_zero 2 hq) (by rw [wr])
  rw [ad,wr] at hh
  obtain ⟨ε,hε,hl⟩ := localMat
  obtain ⟨δ,hδ,hs⟩ := hh z inj (fun i => (vals i).1) ε hε
  let y : Fin 7 → ℂ := fun i => a i + if i = 6 then (↑δ : ℂ)/2 else 0
  have small : ∑ i, ‖y i - A.eval (z i) / Q.eval (z i)^2‖ < δ := by
    rw [Finset.sum_eq_single (6 : Fin 7)]
    · simp [y, (vals 6).2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      <;> linarith
    · intro i _ hi
      simp [y, hi, (vals i).2]
    · simp
  obtain ⟨F,G,_,hf,hg,_,hg',he⟩ := hs y small
  have hd : dist (fun i : Fin 4 => G.coeff i.val) base < ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    rw [dist_eq_norm_sub, ← qc]
    exact hg' _
  obtain ⟨hb,hi⟩ := hl _ hd
  have hy (i : Fin 6) : y i.castSucc = a i.castSucc := by
    have ne : i.castSucc ≠ (6 : Fin 7) := Fin.castSucc_ne_last i
    simp [y, ne]
  have bad := impossible F G (hf.le.trans pd) (hg.le.trans qd) hb hi y hy he
  have hn : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  simp [y, hn] at bad
