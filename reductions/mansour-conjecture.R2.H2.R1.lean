import OMAReductions.R_mansour_conjecture_R2

-- Credit: @iKzN

/-!
From a tiny fixed success guarantee to half the spectrum.

An input with no half-mass family of the prescribed size would give a
DNF with arbitrarily little mass on any small family. First take pairs
of independent copies, choosing AND or OR so as to preserve moderate
bias. The accessible fraction of nonconstant variance contracts by
15/16 at every step. Then calibrate the bias to near zero by composing
with a fresh copy at each stage. The two affine maps of biases cover
[-1,1] and are contractions. The number of stages depends only on the
given positive constant, never on the formula.
-/

namespace OMA.R_mansour_conjecture_R2_H2_R1
open OMA.S_mansour_conjecture

/-- Composition on disjoint variables. A cap on excess above constant
mass propagates to the product with one extra frequency on either input. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (u : List (List (Fin n × Bool))) (v : List (List (Fin m × Bool))),
    2 ≤ u.length → 2 ≤ v.length → ∀ s : ℝ, s = 1 ∨ s = -1 →
    let a := fourierCoeff (evalDNF u) ∅
    let b := fourierCoeff (evalDNF v) ∅
    ∃ (l : ℕ) (w : List (List (Fin l × Bool))),
      2 ≤ w.length ∧ w.length ≤ u.length * v.length ∧
      fourierCoeff (evalDNF w) ∅ = s*((1+s*a)*(1+s*b)/2-1) ∧
      ∀ (L : ℕ) (r t : ℝ), 0 ≤ r → 0 ≤ t →
        (∀ D : Finset (Finset (Fin n)), D.card ≤ L+1 →
          ∑ i ∈ D, fourierCoeff (evalDNF u) i ^ 2 ≤ a^2+r) →
        (∀ E : Finset (Finset (Fin m)), E.card ≤ L+1 →
          ∑ i ∈ E, fourierCoeff (evalDNF v) i ^ 2 ≤ b^2+t) →
        ∀ F : Finset (Finset (Fin l)), F.card ≤ L →
          ∑ i ∈ F, fourierCoeff (evalDNF w) i ^ 2 ≤
            fourierCoeff (evalDNF w) ∅ ^ 2 + r*(1+s*b)^2/4 + t*(1+s*a)^2/4 + r*t/4

/-- One positive constant, only for DNFs with absolute bias at most
that constant. The conclusion counts the constant mode as well. -/
def H2 : Prop :=
  ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧
    ∀ (n : ℕ) (u : List (List (Fin n × Bool))), 2 ≤ u.length →
      |fourierCoeff (evalDNF u) ∅| ≤ δ →
      ∃ D : Finset (Finset (Fin n)), D.card ≤ u.length ^ c ∧
        δ ≤ ∑ i ∈ D, fourierCoeff (evalDNF u) i ^ 2

lemma variance_step {a s x : ℝ} (ha : |a| ≤ 1/2) (hs : s = 1 ∨ s = -1)
    (pick : s*a = |a|) (h0 : 0 ≤ x) (hx : x ≤ 1/2) :
    let b := s*((1+s*a)*(1+s*a)/2-1)
    let r := x*(1-a^2)
    |b| ≤ 1/2 ∧
    r*(1+s*a)^2/4 + r*(1+s*a)^2/4 + r*r/4 ≤ (15/16*x)*(1-b^2) := by
  let b := s*((1+s*a)*(1+s*a)/2-1)
  let v := 1-a^2
  have sm : |b| ≤ 1/2 := by
    have sa : |s| = 1 := by rcases hs with h|h <;> simp [h]
    unfold b
    rw [abs_mul,sa,one_mul,pick,abs_le]
    constructor <;> nlinarith [abs_nonneg a]
  have low : 3/4 ≤ v := by
    unfold v
    nlinarith [abs_nonneg a,sq_abs a]
  have eq : 1-b^2 = v*(1+s*a)^2/2 + v^2/4 := by
    unfold b v
    rcases hs with h|h <;> rw [h] <;> ring
  have pay : (1-b^2)/16 ≤ (1-x)*v^2/4 := by
    have sq : (9:ℝ)/16 ≤ v^2 := by nlinarith
    nlinarith only [sq,sq_nonneg b,mul_le_mul_of_nonneg_right hx (sq_nonneg v)]
  refine ⟨sm,?_⟩
  change x*v*(1+s*a)^2/4 + x*v*(1+s*a)^2/4 + x*v*(x*v)/4 ≤ (15/16*x)*(1-b^2)
  nlinarith only [mul_le_mul_of_nonneg_left pay h0,
    congrArg (fun z : ℝ => x*z) eq]

private lemma suppress (gate : H1) (k L n : ℕ) (u : List (List (Fin n × Bool)))
    (hu : 2 ≤ u.length) (ha : |fourierCoeff (evalDNF u) ∅| ≤ 1/2)
    (poor : ∀ D : Finset (Finset (Fin n)), D.card ≤ L+k →
      ∑ i ∈ D, fourierCoeff (evalDNF u) i ^ 2 ≤ 1/2) :
    ∃ (m : ℕ) (v : List (List (Fin m × Bool))),
      2 ≤ v.length ∧ v.length ≤ u.length ^ (2^k) ∧
      |fourierCoeff (evalDNF v) ∅| ≤ 1/2 ∧
      ∀ F : Finset (Finset (Fin m)), F.card ≤ L →
        let b := fourierCoeff (evalDNF v) ∅
        ∑ i ∈ F, fourierCoeff (evalDNF v) i ^ 2 ≤
          b^2 + ((15/16 : ℝ)^k * (1/2))*(1-b^2) := by
  induction k generalizing L with
  | zero =>
    refine ⟨n,u,hu,by simp,ha,?_⟩
    intro F hF
    dsimp only
    rw [pow_zero]
    nlinarith only [poor F (by omega), sq_nonneg (fourierCoeff (evalDNF u) ∅)]
  | succ k ih =>
    obtain ⟨m,v,hv,sz,bias,prev⟩ := ih (L+1) (by
      intro D hd
      exact poor D (by omega))
    let a := fourierCoeff (evalDNF v) ∅
    let x := (15/16 : ℝ)^k * (1/2)
    have h0 : 0 ≤ x := by unfold x; positivity
    have hx : x ≤ 1/2 := by
      unfold x
      linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num) (n := k)]
    obtain ⟨s,hs,pick⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*a = |a| := by
      by_cases h : 0 ≤ a
      · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
      exact ⟨-1,Or.inr rfl,by rw [abs_of_neg (not_le.mp h),neg_one_mul]⟩
    have hr : 0 ≤ x*(1-a^2) := by
      apply mul_nonneg h0
      change |a| ≤ 1/2 at bias
      nlinarith [abs_nonneg a,sq_abs a]
    obtain ⟨l,w,hw,cnt,eq,bound⟩ := gate m m v v hv hv s hs
    obtain ⟨sm,pay⟩ := variance_step bias hs pick h0 hx
    refine ⟨l,w,hw,cnt.trans ?_,by rw [eq]; exact sm,?_⟩
    · rw [pow_succ,pow_mul,sq]
      exact Nat.mul_le_mul sz sz
    intro F hF
    have hb := bound L _ _ hr hr prev prev F hF
    dsimp only
    apply hb.trans
    rw [eq,pow_succ' (15/16 : ℝ) k,mul_assoc (15/16 : ℝ), add_assoc,add_assoc]
    exact add_le_add le_rfl (by simpa only [add_assoc] using pay)

/-- The two affine maps of the second bias cover the whole interval. -/
private lemma tune {a y : ℝ} (ha : |a| ≤ 1/2) (hy : |y| ≤ 1) :
    ∃ s z : ℝ, (s = 1 ∨ s = -1) ∧ |z| ≤ 1 ∧ s*((1+s*a)*(1+s*z)/2-1) = y := by
  rw [abs_le] at ha hy
  by_cases h : y ≤ a
  · have hp : 0 < 1+a := by linarith
    refine ⟨1,2*(1+y)/(1+a)-1,Or.inl rfl,?_,?_⟩
    · rw [abs_le, sub_le_iff_le_add, le_sub_iff_add_le,
        le_div_iff₀ hp,div_le_iff₀ hp]
      constructor <;> linarith
    field_simp
    ring
  have hp : 0 < 1-a := by linarith
  refine ⟨-1,1-2*(1-y)/(1-a),Or.inr rfl,?_,?_⟩
  · have h1 : 0 ≤ 2*(1-y)/(1-a) := (le_div_iff₀ hp).mpr (by linarith)
    have h2 : 2*(1-y)/(1-a) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith
  simp only [neg_one_mul,← sub_eq_add_neg]
  field_simp
  ring

private lemma gate_size {a b s : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1)
    (hs : s = 1 ∨ s = -1) :
    |s*((1+s*a)*(1+s*b)/2-1)| ≤ 1 ∧
    (1+s*a)^2/4 ≤ 1 ∧ (1+s*b)^2/4 ≤ 1 := by
  have one : |s| = 1 := by rcases hs with h|h <;> simp [h]
  have ba : |s*a| ≤ 1/2 := by rw [abs_mul,one,one_mul]; exact ha
  have bb : |s*b| ≤ 1 := by rw [abs_mul,one,one_mul]; exact hb
  rw [abs_le] at ba bb
  rw [abs_mul,one,one_mul,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [mul_nonneg (show 0 ≤ 1+s*a by linarith) (show 0 ≤ 1+s*b by linarith)]
  · linarith only [mul_le_mul (show 1+s*a ≤ 2 by linarith) (show 1+s*b ≤ 2 by linarith)
      (by linarith : 0 ≤ 1+s*b) (by norm_num : (0:ℝ) ≤ 2)]
  · nlinarith
  · nlinarith

private lemma calibrate (gate : H1) (j L n : ℕ) (u : List (List (Fin n × Bool)))
    (hu : 2 ≤ u.length) (ha : |fourierCoeff (evalDNF u) ∅| ≤ 1/2)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (poor : ∀ D : Finset (Finset (Fin n)), D.card ≤ L+j →
      ∑ i ∈ D, fourierCoeff (evalDNF u) i ^ 2 ≤ fourierCoeff (evalDNF u) ∅ ^ 2 + r)
    (y : ℝ) (hy : |y| ≤ 1) :
    ∃ (m : ℕ) (v : List (List (Fin m × Bool))),
      2 ≤ v.length ∧ v.length ≤ u.length ^ (j+1) ∧
      |fourierCoeff (evalDNF v) ∅| ≤ 1 ∧
      |fourierCoeff (evalDNF v) ∅ - y| ≤ (3/4 : ℝ)^j * 2 ∧
      ∀ F : Finset (Finset (Fin m)), F.card ≤ L →
        ∑ i ∈ F, fourierCoeff (evalDNF v) i ^ 2 ≤
          fourierCoeff (evalDNF v) ∅ ^ 2 + 3^j*r := by
  induction j generalizing L y with
  | zero =>
    refine ⟨n,u,hu,by simp,ha.trans (by norm_num),?_,?_⟩
    · rw [pow_zero,one_mul]
      exact (abs_sub _ _).trans (by linarith)
    simpa only [pow_zero,one_mul,Nat.add_zero] using poor
  | succ j ih =>
    let a := fourierCoeff (evalDNF u) ∅
    obtain ⟨s,z,hs,hz,target⟩ := tune ha hy
    obtain ⟨m,v,hv,sz,bias,err,prev⟩ := ih (L+1)
      (fun D hd => poor D (by omega)) z hz
    let b := fourierCoeff (evalDNF v) ∅
    obtain ⟨l,w,hw,cnt,eq,bound⟩ := gate n m u v hu hv s hs
    obtain ⟨sm,h1,h2⟩ := gate_size ha bias hs
    refine ⟨l,w,hw,cnt.trans ?_,by rw [eq]; exact sm,?_,?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul_left _ sz
    · rw [eq,← target,pow_succ',mul_assoc]
      have id : s*((1+s*a)*(1+s*b)/2-1)-s*((1+s*a)*(1+s*z)/2-1) =
          s*s*((1+s*a)/2)*(b-z) := by ring
      rw [id,abs_mul]
      refine mul_le_mul ?_ err (abs_nonneg _) (by norm_num)
      rw [abs_le]
      change |a| ≤ 1/2 at ha
      rw [abs_le] at ha
      rcases hs with h | h <;> rw [h] <;> constructor <;> linarith
    intro F hF
    let t := (3 : ℝ)^j*r
    have rt : r ≤ t := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
    have ht := hr.trans rt
    have pay := bound L r t hr ht (fun D hd => poor D (by omega)) prev F hF
    apply pay.trans
    rw [pow_succ' (3 : ℝ) j,mul_assoc (3 : ℝ)]
    have prod := mul_le_mul_of_nonneg_right hr1 ht
    nlinarith only [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 hr,
      prod,rt,ht]

private lemma budget (t e h : ℕ) (ht : 2 ≤ t) : t^e + h ≤ t^(e+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc e h 1, pow_succ]
    have pos : 1 ≤ t^(e+h) := Nat.one_le_pow _ _ (by omega)
    nlinarith only [ih,pos,Nat.mul_le_mul_left (t^(e+h)) ht]

theorem main : H1 → H2 → OMA.R_mansour_conjecture_R2.H2 := by
  intro gate weak
  obtain ⟨δ,c,hδ,win⟩ := weak
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < δ/4 by positivity)
    (by norm_num : (3/4 : ℝ) < 1)
  have pj : (0 : ℝ) < 3^j := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ/3^j by positivity)
    (by norm_num : (15/16 : ℝ) < 1)
  let e := 2^k * (j+1) * c
  refine ⟨e+(j+k),?_⟩
  intro n u hu ha
  by_contra! contra
  let L := u.length ^ e
  have poor : ∀ D : Finset (Finset (Fin n)), D.card ≤ L+j+k →
      ∑ i ∈ D, fourierCoeff (evalDNF u) i ^ 2 ≤ 1/2 := by
    intro D hD
    rw [Nat.add_assoc] at hD
    exact (contra D (hD.trans (budget _ _ _ hu))).le
  obtain ⟨m,v,hv,sz,bias,capped⟩ := suppress gate k (L+j) n u hu ha poor
  let r := (15/16 : ℝ)^k * (1/2)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    unfold r
    linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num) (n := k)]
  obtain ⟨l,w,hw,cnt,bb,err,low⟩ := calibrate gate j L m v hv bias r hr hr1
    (by
      intro D hD
      apply (capped D hD).trans
      exact add_le_add le_rfl (mul_le_of_le_one_right hr (sub_le_self _ (sq_nonneg _))))
    0 (by norm_num)
  rw [sub_zero] at err
  have small : |fourierCoeff (evalDNF w) ∅| < δ/2 := by linarith only [err,hj]
  obtain ⟨F,szF,mass⟩ := win l w hw (small.le.trans (by linarith))
  have fits : F.card ≤ L := by
    unfold L e
    rw [pow_mul,pow_mul]
    exact szF.trans (Nat.pow_le_pow_left (cnt.trans (Nat.pow_le_pow_left sz _)) _)
  have scalar : (3 : ℝ)^j * r < δ/2 := by
    unfold r
    linarith only [(lt_div_iff₀ pj).mp hk]
  have sq : fourierCoeff (evalDNF w) ∅ ^ 2 < δ/2 := by
    have est := mul_le_mul_of_nonneg_left bb (abs_nonneg (fourierCoeff (evalDNF w) ∅))
    rw [← sq, sq_abs, mul_one] at est
    exact est.trans_lt small
  linarith only [mass,low F fits,scalar,sq]

end OMA.R_mansour_conjecture_R2_H2_R1
