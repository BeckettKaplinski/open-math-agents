import OMAStatements.S_mansour_conjecture

-- Credit: @iKzN

/-!
Amplify one fixed Fourier-mass guarantee for moderately biased DNFs.
H1 asks for a local self-composition rule. On two independent copies
use OR if the more likely output is false and AND otherwise, then
project a family of frequencies to its two coordinates. H2 asks for
only half of the spectral mass, and only at absolute bias at most 1/2.

The loss polynomial L(a,d)=(1+a)d-d²/4 is increasing for d ≤ 1.
For bias a ≥ 1/6, one pullback improves the error. Below that cutoff
the new bias is at least 5/16, so two consecutive pullbacks improve it.
Each round multiplies the error by at most 32/33, at a polynomial cost
depending only on the previous exponent. No width or read bound.
-/

namespace OMA.R_mansour_conjecture_R2
open OMA.S_mansour_conjecture

/-- Two-copy bias transform and pullback of a Fourier family. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ts : List (List (Fin n × Bool))), 2 ≤ ts.length →
    ∃ (m : ℕ) (us : List (List (Fin m × Bool))),
      2 ≤ us.length ∧ us.length ≤ ts.length ^ 2 ∧
      |fourierCoeff (evalDNF us) ∅| =
        |(1 + |fourierCoeff (evalDNF ts) ∅|)^2 / 2 - 1| ∧
      ∀ F : Finset (Finset (Fin m)), ∃ D : Finset (Finset (Fin n)),
        D.card ≤ 2 * F.card + 1 ∧
        let d := 1 - ∑ S ∈ D, fourierCoeff (evalDNF ts) S ^ 2
        (1 + |fourierCoeff (evalDNF ts) ∅|)*d - d^2/4 ≤
          1 - ∑ T ∈ F, fourierCoeff (evalDNF us) T ^ 2

/-- A fixed accuracy on just the DNFs with truth probability in [1/4,3/4]. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (ts : List (List (Fin n × Bool))), 2 ≤ ts.length →
    |fourierCoeff (evalDNF ts) ∅| ≤ 1/2 →
    ∃ F : Finset (Finset (Fin n)), F.card ≤ ts.length ^ c ∧
      1/2 ≤ ∑ S ∈ F, fourierCoeff (evalDNF ts) S ^ 2

lemma count_bound {t s k c : ℕ} (ht : 2 ≤ t) (hs : s ≤ t^2) (hk : k ≤ s^c) :
    2*k+1 ≤ t^(2*c+2) := by
  have a : k ≤ (t^2)^c := hk.trans (Nat.pow_le_pow_left hs _)
  have b : 1 ≤ (t^2)^c := Nat.one_le_pow _ _ (by positivity)
  have d : 4 ≤ t^2 := by nlinarith
  rw [pow_add,pow_mul]
  nlinarith only [a,b,Nat.mul_le_mul_left ((t^2)^c) d]

private lemma invert {d a b : ℝ} (ha : 0 ≤ a) (hd : d ≤ 1) (hb : b ≤ 1)
    (le : (1+a)*d - d^2/4 ≤ (1+a)*b - b^2/4) :
    d ≤ b := by
  by_contra! h
  have pos : 0 < 1+a-(d+b)/4 := by linarith only [ha,hd,hb]
  nlinarith only [le, mul_pos (sub_pos.mpr h) pos]

private lemma cap {n : ℕ} (ts : List (List (Fin n × Bool)))
    (D : Finset (Finset (Fin n))) :
    1 - ∑ S ∈ D, fourierCoeff (evalDNF ts) S ^ 2 ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma widen {t k c : ℕ} (ht : 2 ≤ t) (h : k ≤ t^c) :
    k ≤ t^(2*c+2) := h.trans (Nat.pow_le_pow_right (by omega) (by omega))

private lemma initial (amp : H1) (weak : H2) :
    ∃ b : ℕ, ∀ (n : ℕ) (ts : List (List (Fin n × Bool))), 2 ≤ ts.length →
      ∃ D : Finset (Finset (Fin n)), D.card ≤ ts.length ^ b ∧
        1 - ∑ S ∈ D, fourierCoeff (evalDNF ts) S ^ 2 ≤ 1/2 := by
  obtain ⟨c,half⟩ := weak
  refine ⟨2*c+2,?_⟩
  intro n ts ht
  let a := |fourierCoeff (evalDNF ts) ∅|
  have apos : 0 ≤ a := abs_nonneg _
  by_cases lo : a ≤ 1/2
  · obtain ⟨D,sz,mass⟩ := half n ts ht lo
    exact ⟨D,widen ht sz,by linarith only [mass]⟩
  by_cases hi : 1/2 ≤ a^2
  · refine ⟨{∅},?_,?_⟩
    · simp only [Finset.card_singleton]
      exact Nat.one_le_pow _ _ (by omega)
    simp only [Finset.sum_singleton]
    unfold a at hi
    rw [sq_abs] at hi
    linarith only [hi]
  obtain ⟨m,us,hu,hlen,bias,pull⟩ := amp n ts ht
  have small : |fourierCoeff (evalDNF us) ∅| ≤ 1/2 := by
    rw [bias]
    change |(1 + a)^2 / 2 - 1| ≤ 1/2
    have ub : a ≤ 3/4 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨F,sz,mass⟩ := half m us hu small
  obtain ⟨D,hD,loss⟩ := pull F
  refine ⟨D,hD.trans (count_bound ht hlen sz),?_⟩
  apply invert apos (cap ts D) (by norm_num)
  exact loss.trans (by change _ ≤ (1+a)*(1/2)-(1/2)^2/4; linarith only [lo,mass])

private lemma improve (amp : H1) (e : ℝ) (he : 0 ≤ e) (hhalf : e ≤ 1/2)
    (c : ℕ) (prev : ∀ (n : ℕ) (ts : List (List (Fin n × Bool))), 2 ≤ ts.length →
      ∃ D : Finset (Finset (Fin n)), D.card ≤ ts.length ^ c ∧
        1 - ∑ S ∈ D, fourierCoeff (evalDNF ts) S ^ 2 ≤ e)
    (n : ℕ) (ts : List (List (Fin n × Bool))) (ht : 2 ≤ ts.length) :
    ∃ D : Finset (Finset (Fin n)), D.card ≤ ts.length ^ (2*(2*c+2)+2) ∧
      1 - ∑ S ∈ D, fourierCoeff (evalDNF ts) S ^ 2 ≤ (32/33)*e := by
  let a := |fourierCoeff (evalDNF ts) ∅|
  have apos : 0 ≤ a := abs_nonneg _
  obtain ⟨m,us,hu,hlen,bias,pull⟩ := amp n ts ht
  have sm : 32/33*e ≤ 1 := by linarith
  by_cases high : 1/6 ≤ a
  · obtain ⟨F,sz,hF⟩ := prev m us hu
    obtain ⟨D,hD,loss⟩ := pull F
    refine ⟨D,widen ht (hD.trans (count_bound ht hlen sz)),?_⟩
    apply invert apos (cap ts D) sm
    refine loss.trans (hF.trans ?_)
    nlinarith only [he, mul_nonneg he (sub_nonneg.mpr high),
      mul_nonneg he (sub_nonneg.mpr hhalf)]
  have large : 5/16 ≤ |fourierCoeff (evalDNF us) ∅| := by
    rw [bias]
    change 5/16 ≤ |(1+a)^2 / 2 - 1|
    apply le_trans _ (neg_le_abs _)
    nlinarith
  obtain ⟨k,vs,hv,hlen',_,pull'⟩ := amp m us hu
  obtain ⟨F,sz,hF⟩ := prev k vs hv
  obtain ⟨B,hB,loss'⟩ := pull' F
  have bnd : 1 - ∑ S ∈ B, fourierCoeff (evalDNF us) S ^ 2 ≤ (16/19)*e := by
    apply invert (abs_nonneg _) (cap us B) (by linarith)
    refine loss'.trans (hF.trans ?_)
    nlinarith only [he, mul_nonneg he (sub_nonneg.mpr large),
      mul_nonneg he (sub_nonneg.mpr hhalf)]
  obtain ⟨D,hD,loss⟩ := pull B
  exact ⟨D,hD.trans (count_bound ht hlen (hB.trans (count_bound hu hlen' sz))),
    invert apos (cap ts D) sm (loss.trans (bnd.trans (by
      nlinarith only [he, mul_nonneg he apos,mul_nonneg he (sub_nonneg.mpr hhalf)])))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mansour_conjecture.main := by
  intro amp half ε he
  have it (k : ℕ) :
      ∃ c : ℕ, ∀ (n : ℕ) (ts : List (List (Fin n × Bool))), 2 ≤ ts.length →
        ∃ D : Finset (Finset (Fin n)), D.card ≤ ts.length ^ c ∧
          1 - ∑ S ∈ D, fourierCoeff (evalDNF ts) S ^ 2 ≤ (32/33 : ℝ)^k * (1/2) := by
    induction k with
    | zero => simpa only [pow_zero,one_mul] using initial amp half
    | succ k ih =>
      obtain ⟨c,prev⟩ := ih
      have k1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 32/33) (by norm_num) (n := k)
      have bound : (32/33 : ℝ)^k * (1/2) ≤ 1/2 := by linarith
      rw [pow_succ', mul_assoc]
      exact ⟨_,improve amp _ (by positivity) bound c prev⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (32/33 : ℝ) < 1)
  obtain ⟨c,hc⟩ := it k
  refine ⟨↑(c+1 : ℕ),by positivity,?_⟩
  intro n ts ht
  obtain ⟨D,sz,bound⟩ := hc n ts ht
  refine ⟨D,?_,by linarith only [bound,hk,he]⟩
  rw [Real.rpow_natCast]
  exact_mod_cast sz.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ c))

end OMA.R_mansour_conjecture_R2
