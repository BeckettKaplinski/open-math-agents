import OMAReductions.R_oeis_a354727_c2_R2_H3_R1

-- Credit: @al5ar8
/-!
# Holes gained along a rising edge

For a rise x to y, every positive multiple d of a prime of x below y-x
either gives a previously visited x+d or is itself a previous rise.
We prove the stated estimate even when the earlier rises are restricted
to those no larger than the current rise.

Write x(i) = a(i+2). Keep a pool of the first n+1 labels and the positive
magnitudes of the first n jumps. A prime p of x(i) bounds the next label
by 4p times its frequency in the pool. Thus every prime of the predecessor
of a very large label is overrepresented. Factoring that predecessor using
the preceding edge gives a tail bound in terms of the same prime frequencies.
A finite third-moment argument closes the estimate by bootstrapping the
least admissible constant. This avoids any global linear bound on x.

A second-moment bound and the divergence of the prime reciprocal sum now
give small primes with nearly typical counts on finite approximations to
the required sets. Almost all sources have such a prime divisor. Apply the
greedy rule only to multiples of that divisor.

The prefix lemmas in R2 by @al5ar8 credit @YutaViriato and @csjune.
Source: https://github.com/lefttosolve2/open-math-agents/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/reductions/oeis-a354727-c2.R2.lean
-/

namespace A354727Rise

open Finset OMA.S_oeis_a354727_c2 OMA.R_oeis_a354727_c2_R2

noncomputable section

-- Common incidence and concentration lemmas by @al5ar8, reused from the companion H1 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424215
abbrev x (i : ℕ) := (terms i).headD 0
abbrev asc (i : ℕ) := x i < x (i+1)
def U (n : ℕ) := ((range n).filter asc).card
def drop (i : ℕ) := x i - x (i+1)
def rise (i : ℕ) := x (i+1) - x i
def largeD (n s : ℕ) := ((range n).filter fun i => s < drop i).card
def below (n t : ℕ) := ((range n).filter fun j => x j ≤ t).card
def holes (i : ℕ) := x i - below (i+1) (x i)

/- Counting prime divisors in finite sets. -/
def PrimeSet (F : Finset ℕ) := ∀ p ∈ F, Nat.Prime p
def mu (F : Finset ℕ) := ∑ p ∈ F, (1 : ℝ)/p
def freq (A : Finset ℕ) (p : ℕ) := (A.filter fun v => p ∣ v).card
def wt (F : Finset ℕ) (z : ℕ) : ℝ := ∑ p ∈ F, if p ∣ z then 1 else 0
def countW (F A : Finset ℕ) := ∑ z ∈ A, wt F z

theorem mu_nn (F : Finset ℕ) : 0 ≤ mu F := by
  unfold mu
  positivity

theorem wt_nn (F : Finset ℕ) (z : ℕ) : 0 ≤ wt F z :=
  sum_nonneg (fun _ _ => by split <;> norm_num)

theorem wt_pos {F : Finset ℕ} {z p : ℕ} (hf : p ∈ F) (hd : p ∣ z) : 1 ≤ wt F z := by
  unfold wt
  rw [sum_boole]
  exact_mod_cast card_pos.mpr ⟨p,mem_filter.mpr ⟨hf,hd⟩⟩

theorem countW_nn (F A : Finset ℕ) : 0 ≤ countW F A :=
  sum_nonneg (fun _ _ => wt_nn ..)

theorem countW_eq (F A : Finset ℕ) : countW F A = ∑ p ∈ F, (freq A p : ℝ) := by
  unfold countW wt freq
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_boole _ _

theorem large_primes (B : ℝ) : ∃ F, PrimeSet F ∧ B < mu F := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := B)
  · intro p
    change (0 : ℝ) ≤ 1 / (p.val : ℝ)
    positivity
  intro s
  have hh := h (s.image (fun p => p.val)) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact q.property)
  unfold mu at hh
  have hin : Set.InjOn (fun p : Nat.Primes => p.val) (s : Set Nat.Primes) := by
    intro _ _ _ _ h
    exact Subtype.ext h
  rw [sum_image hin] at hh
  exact hh

theorem mult_image (M : ℕ) {p : ℕ} (hp : 0 < p) :
    (Icc 1 M).filter (fun z => p ∣ z) = (Icc 1 (M/p)).image (fun k => p*k) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,⟨k,rfl⟩⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp hz
    refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp).mpr ?_⟩,rfl⟩
    · by_contra! h
      have : k = 0 := by omega
      rw [this,mul_zero] at h1
      omega
    rw [mul_comm]
    exact h2
  · intro hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    rw [Nat.le_div_iff_mul_le hp,mul_comm] at h2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h1,h2⟩,dvd_mul_right _ _⟩

theorem freq_Icc (M : ℕ) {p : ℕ} (hp : 0 < p) : freq (Icc 1 M) p = M/p := by
  unfold freq
  rw [mult_image M hp,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h),
    Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

theorem wt_mult {F : Finset ℕ} (hf : PrimeSet F) {p : ℕ} (hp : Nat.Prime p) (z : ℕ) :
    wt F (p*z) ≤ wt F z + 1 := by
  unfold wt
  calc
    _ ≤ ∑ q ∈ F, ((if q ∣ z then (1:ℝ) else 0) + if q = p then 1 else 0) := by
      refine sum_le_sum fun q hq => ?_
      simp only [(hf q hq).dvd_mul,Nat.prime_dvd_prime_iff_eq (hf q hq) hp]
      by_cases he : q = p
      · subst q
        by_cases hd : p ∣ z <;> simp [hd]
      simp [he]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq']
      split <;> linarith

/- First and second moments on initial intervals. -/
theorem freq_R (M : ℕ) {p : ℕ} (hp : 0 < p) :
    (freq (Icc 1 M) p : ℝ) ≤ (M:ℝ)*(1/(p:ℝ)) ∧
    (M:ℝ)*(1/(p:ℝ)) ≤ (freq (Icc 1 M) p : ℝ)+1 := by
  rw [freq_Icc M hp,mul_one_div]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · apply (le_div_iff₀ hp').mpr
    exact_mod_cast Nat.div_mul_le_self M p
  · apply (div_le_iff₀ hp').mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ M hp).le

theorem mean_upper {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    countW F (Icc 1 M) ≤ M*mu F := by
  rw [countW_eq, mu, mul_sum]
  exact sum_le_sum (fun _ hp => (freq_R M (hf _ hp).pos).1)

theorem mean_lower {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    M*mu F ≤ countW F (Icc 1 M) + F.card := by
  rw [countW_eq,mu,mul_sum]
  have hh := sum_le_sum (s := F) fun p hp => (freq_R M (hf p hp).pos).2
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using hh

theorem weight_split {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) (g : ℕ → ℝ) :
    (∑ z ∈ Icc 1 M, wt F z * g z) =
    ∑ p ∈ F, ∑ k ∈ Icc 1 (M/p), g (p*k) := by
  simp only [wt,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hp' := (hf p hp).pos
  rw [← sum_filter,mult_image M hp',sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp' h

theorem second_upper {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    (∑ z ∈ Icc 1 M, (wt F z)^2) ≤ M*mu F*(mu F+1) := by
  simp only [pow_two]
  rw [weight_split hf]
  calc
    _ ≤ ∑ p ∈ F, (freq (Icc 1 M) p : ℝ) * (mu F+1) := by
      refine sum_le_sum fun p hp => ?_
      rw [freq_Icc M (hf p hp).pos]
      have hx := sum_le_sum (s := Icc 1 (M/p)) fun k _ => wt_mult hf (hf p hp) k
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hx
      have hm := mean_upper hf (M/p)
      unfold countW at hm
      linarith
    _ ≤ _ := by
      rw [← sum_mul,← countW_eq]
      exact mul_le_mul_of_nonneg_right (mean_upper hf M) (by have := mu_nn F; linarith)

theorem variance_bound {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    (∑ z ∈ Icc 1 M, (wt F z - mu F)^2) ≤ M*mu F + 2*mu F*F.card := by
  have hl := mul_le_mul_of_nonneg_left (mean_lower hf M)
    (show 0 ≤ 2*mu F by have := mu_nn F; linarith)
  unfold countW at hl
  simp only [sub_sq, mul_right_comm (2:ℝ) _ (mu F),mul_assoc,
    sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  linarith only [hl,second_upper hf M]

/- A third moment for sparse sets far from the origin. -/
theorem shifted_second {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    (∑ z ∈ Icc 1 M, (wt F z + 1)^2) ≤ M*(mu F*(mu F+1)+2*mu F+1) := by
  simp only [add_sq,mul_one,one_pow,sum_add_distrib,←mul_sum,
    sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have h := mean_upper hf M
  unfold countW at h
  linarith only [h,second_upper hf M]

theorem third_upper {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    (∑ z ∈ Icc 1 M, (wt F z)^3) ≤ M*(mu F+1)^3 := by
  simp only [show ∀ z, wt F z ^ 3 = wt F z * (wt F z)^2 from fun z => by ring]
  rw [weight_split hf M (fun k => (wt F k)^2)]
  let B := mu F * (mu F + 1) + 2*mu F + 1
  have hm := mu_nn F
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ p ∈ F, (freq (Icc 1 M) p : ℝ) * B := by
      refine sum_le_sum fun p hp => ?_
      rw [freq_Icc M (hf p hp).pos]
      apply le_trans _ (shifted_second hf (M/p))
      exact sum_le_sum fun z _ => pow_le_pow_left₀ (wt_nn _ _) (wt_mult hf (hf p hp) z) _
    _ ≤ (M:ℝ)*mu F*B := by
      rw [← sum_mul,← countW_eq]
      exact mul_le_mul_of_nonneg_right (mean_upper hf M) hb
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold B
      linarith

theorem rough_count {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) :
    (((Icc 1 M).filter (fun z => ∃ p ∈ F, p ∣ z)).card : ℝ) ≤ M*mu F := by
  refine le_trans ?_ (mean_upper hf M)
  unfold countW
  rw [card_filter,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  split
  · next h =>
      obtain ⟨p,hp,hd⟩ := h
      simpa only [Nat.cast_one] using wt_pos hp hd
  · rw [Nat.cast_zero]
    exact wt_nn ..

/- Control each remote slice with the third moment. -/
def beyond (A : Finset ℕ) (t : ℕ) := A.filter (fun z => t < z)
def scale (n k q : ℕ) := 8*k^6*q^3*n
def TailControl (A : Finset ℕ) (n k : ℕ) :=
  ∀ q : ℕ, 0 < q → q^3*(beyond A (scale n k q)).card ≤ 144*n

theorem slice_arith {k q n m r S : ℝ} (hk : 0 < k) (hq : 0 < q) (hr : 0 < r)
    (hc : q^3*m ≤ 144*n)
    (hs : (k^2*q^2*r)^2*S ≤ m*(k^2*q^2*r)^3 + 8*k^6*(2*q)^3*n*r^3) :
    q*S ≤ 208*k^2*n*r := by
  apply le_of_mul_le_mul_left _ (show 0 < (k^2*q^2*r)^2 by positivity)
  have hb := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ k^6*q^4*r^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hq.le,hb]

theorem slice_weight {F S : Finset ℕ} {n k q : ℕ}
    (hf : PrimeSet F) (hk : 0 < k) (hq : 0 < q)
    (hc : q^3*S.card ≤ 144*n) (hs : S ⊆ Icc 1 (scale n k (2*q))) :
    (q:ℝ)*countW F S ≤ 208*(k:ℝ)^2*n*(mu F+1) := by
  let L := (k:ℝ)^2*(q:ℝ)^2*(mu F+1)
  have hm := mu_nn F
  have hw : L^2 * countW F S ≤ (S.card:ℝ)*L^3 + (scale n k (2*q):ℝ)*(mu F+1)^3 := by
    unfold countW
    rw [mul_sum]
    calc
      _ ≤ ∑ z ∈ S, (L^3+(wt F z)^3) := by
        refine sum_le_sum fun z _ => ?_
        have h := wt_nn F z
        have hL : 0 ≤ L := by unfold L; positivity
        rcases le_total (wt F z) L with h1 | h1
        · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
          linarith only [this,show 0 ≤ (wt F z)^3 by positivity]
        · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL h1 2) h
          linarith only [this,show 0 ≤ L^3 by positivity]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg hs
          (by intro z _ _; have := wt_nn F z; positivity)).trans (third_upper hf _)
  unfold scale at hw
  push_cast at hw
  exact slice_arith (by exact_mod_cast hk : (0:ℝ)<k)
    (by exact_mod_cast hq : (0:ℝ)<q) (by positivity : 0 < mu F + 1)
    (by exact_mod_cast hc : (q:ℝ)^3 * S.card ≤ 144*n) hw

/- Sum the geometric series of slice estimates. -/
theorem scale_mono (n k : ℕ) : Monotone (scale n k) := by
  intro i j h
  unfold scale
  gcongr

theorem capped_sum (A F : Finset ℕ) (c : ℕ) :
    countW F A = countW F (A.filter fun z => z ≤ c) + countW F (beyond A c) := by
  unfold countW beyond
  symm
  simpa only [not_le] using sum_filter_add_sum_filter_not A (fun z => z ≤ c) (wt F)

theorem far_weight {F A : Finset ℕ} {k n : ℕ} (hf : PrimeSet F)
    (hk : 0 < k) (hn : 0 < n) (ht : TailControl A n k)
    (q : ℕ) (hq : 0 < q) :
    (q:ℝ) * countW F (beyond A (scale n k q)) ≤ 416*(k:ℝ)^2*n*(mu F+1) := by
  have hq1 : ∃ j : ℕ, ∀ z ∈ A, z ≤ 2^j*q := by
    refine ⟨A.sup id,fun z hz => ?_⟩
    have hu : z ≤ A.sup id := le_sup (f := id) hz
    have hv := Nat.lt_two_pow_self (n := A.sup id)
    exact (hu.trans hv.le).trans (Nat.le_mul_of_pos_right _ hq)
  obtain ⟨j,hj⟩ := hq1
  induction j generalizing q with
  | zero =>
    have hs : q ≤ scale n k q := by
      have h1 : 1 ≤ k^6 := Nat.pow_pos hk
      have h2 : q ≤ q^3 := Nat.le_self_pow (by decide) q
      exact h2.trans ((Nat.le_mul_of_pos_left _ (show 0 < 8*k^6 by omega)).trans
        (Nat.le_mul_of_pos_right _ hn))
    have he : beyond A (scale n k q) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      have := hj z hz
      simp only [pow_zero,one_mul] at this
      omega
    have := mu_nn F
    rw [he,countW,sum_empty,mul_zero]
    positivity
  | succ j ih =>
    have hq2 : 0 < 2*q := by omega
    have hb := ih (2*q) hq2 (by intro z hz; rw [← mul_assoc, ←pow_succ]; exact hj z hz)
    let T := beyond A (scale n k q)
    let S := T.filter fun z => z ≤ scale n k (2*q)
    have hc : q^3*S.card ≤ 144*n :=
      (Nat.mul_le_mul_left _ (card_filter_le T _)).trans (ht q hq)
    have hs : S ⊆ Icc 1 (scale n k (2*q)) := by
      intro z hz
      obtain ⟨hz,hu⟩ := mem_filter.mp hz
      exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_filter.mp hz).2,hu⟩
    have hw := slice_weight hf hk hq hc hs
    have he : beyond T (scale n k (2*q)) = beyond A (scale n k (2*q)) := by
      ext z
      have := scale_mono n k (show q ≤ 2*q by omega)
      simp only [T,beyond,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,this.trans_lt h.2⟩,h.2⟩⟩
    have hsplit : countW F T = countW F S + countW F (beyond A (scale n k (2*q))) := by
      rw [← he]
      exact capped_sum T F _
    change (q:ℝ)*countW F T ≤ _
    rw [hsplit]
    push_cast at hb
    linarith only [hb,hw]

/- Bootstrap a uniform bound on total prime incidence. -/
def Budget (A : Finset ℕ) (n k : ℕ) := ∀ F : Finset ℕ, PrimeSet F →
  countW F A ≤ (k:ℝ)^3*n*(mu F+1)

theorem full_weight {F A : Finset ℕ} {k n : ℕ} (hf : PrimeSet F)
    (hk : 0 < k) (hn : 0 < n) (ht : TailControl A n k)
    (ha : A.card ≤ 4*n) (hp : ∀ z ∈ A, 0 < z) :
    countW F A ≤ 624*(k:ℝ)^2*n*(mu F+1) := by
  let S := A.filter fun z => z ≤ scale n k 1
  have hs : S ⊆ Icc 1 (scale n k (2*1)) := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨hp z hz,h.trans (scale_mono n k (by decide : 1 ≤ 2*1))⟩
  have hc : 1^3*S.card ≤ 144*n := by
    have h1 : S.card ≤ A.card := card_filter_le _ _
    norm_num
    omega
  have h1 := slice_weight hf hk (by decide : 0 < 1) hc hs
  have h2 := far_weight hf hk hn ht 1 (by decide)
  rw [capped_sum A F (scale n k 1)]
  change countW F S + _ ≤ _
  norm_num at h1 h2
  linarith only [h1,h2]

theorem trivial_budget {A : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hp : ∀ z ∈ A, 0 < z) :
    ∃ k : ℕ, 1 ≤ k ∧ Budget A n k := by
  let k := A.card*A.sup id + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  refine ⟨k,hk,fun F hf => ?_⟩
  have hl : countW F A ≤ (k : ℝ) := by
    unfold countW
    calc
      _ ≤ ∑ _z ∈ A, ((A.sup id : ℕ) : ℝ) := by
        refine sum_le_sum fun z hz => ?_
        have hsub : (F.filter (fun p => p ∣ z)) ⊆ Icc 1 (A.sup id) := by
          intro p h
          obtain ⟨h,hp'⟩ := mem_filter.mp h
          exact mem_Icc.mpr ⟨(hf p h).pos,(Nat.le_of_dvd (hp z hz) hp').trans
            (le_sup (f := id) hz)⟩
        have hh := card_le_card hsub
        rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
        rw [wt,sum_boole]
        exact_mod_cast hh
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact_mod_cast (Nat.le_succ (A.card*A.sup id))
  have hpow : (k:ℝ) ≤ (k:ℝ)^3 * n := by
    exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans
      (Nat.le_mul_of_pos_right _ hn)
  exact (hl.trans hpow).trans (le_mul_of_one_le_right (by positivity) (by
    have := mu_nn F
    linarith))

theorem uniform_budget {A : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (ha : A.card ≤ 4*n) (hp : ∀ z ∈ A, 0 < z)
    (ht : ∀ k : ℕ, 0 < k → Budget A n k → TailControl A n k) :
    Budget A n 5000 := by
  classical
  have ex := trivial_budget hn hp
  let k := Nat.find ex
  obtain ⟨hk,hb⟩ : 1 ≤ k ∧ Budget A n k := Nat.find_spec ex
  have hle : k ≤ 5000 := by
    by_contra! h
    apply Nat.find_min ex (show k-1 < k by omega)
    refine ⟨by omega,fun F hf => ?_⟩
    have hh := full_weight hf hk hn (ht k hk hb) ha hp
    refine hh.trans ?_
    have := mu_nn F
    have h1 : 624*(k:ℝ)^2 ≤ ((k-1:ℕ):ℝ)^3 := by
      have h2 : (4992:ℝ) ≤ k := by exact_mod_cast (show 4992 ≤ k by omega)
      have h3 : (k:ℝ) ≤ 2*((k-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k-1) by omega)
      have h4 := pow_le_pow_left₀ (by positivity) h3 3
      linarith only [h4,mul_le_mul_of_nonneg_right h2 (sq_nonneg (k:ℝ))]
    gcongr
  intro F hf
  have := mu_nn F
  refine (hb F hf).trans ?_
  gcongr

/- A bound on large terms in terms of overrepresented primes suffices. -/
def heavy (A : Finset ℕ) (n t : ℕ) :=
  (Icc 1 (A.sup id)).filter (fun p => Nat.Prime p ∧ t*n < p * freq A p)

theorem heavy_prime (A : Finset ℕ) (n t : ℕ) : PrimeSet (heavy A n t) :=
  fun _ hp => (mem_filter.mp hp).2.1

theorem heavy_mu (A : Finset ℕ) (n t : ℕ) :
    (t:ℝ)*n*mu (heavy A n t) ≤ countW (heavy A n t) A := by
  rw [mu,mul_sum,countW_eq]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hf⟩ := (mem_filter.mp hp).2
  rw [mul_one_div]
  exact (div_le_iff₀ (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
    (by rw [mul_comm _ (p:ℝ)]; exact_mod_cast hf.le)

def TailWitness (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → ((beyond A (4*t*n)).card : ℝ) ≤
    3 * mu (heavy A n t) * (16*n + 4*countW (heavy A n t) A)

theorem tail_numeric {z S u n k q : ℝ} (hu : 0 ≤ u) (hn : 0 < n) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hm : 2*k^6*q^3*n*u ≤ S)
    (hb : S ≤ k^3*n*(u+1)) (hz : z ≤ 3*u*(16*n+4*S)) :
    q^3*z ≤ 144*n := by
  have hk3 : 1 ≤ k^3 := one_le_pow₀ hk
  have hq3 : 1 ≤ q^3 := one_le_pow₀ hq
  have hu1 : u ≤ 1 := by
    have h : k^3 ≤ k^6*q^3 := by
      apply le_trans (show k^3 ≤ k^6 from pow_le_pow_right₀ hk (by decide))
      exact le_mul_of_one_le_right (by positivity) hq3
    apply le_of_mul_le_mul_left _ (show 0 < k^3*n by positivity)
    linarith only [hm,hb,mul_le_mul_of_nonneg_right h (show 0 ≤ n*u by positivity)]
  have hs : S ≤ 2*k^3*n := by
    linarith only [hb,mul_le_mul_of_nonneg_left hu1 (show 0 ≤ k^3*n by positivity)]
  have hy : z ≤ 72*u*k^3*n := by
    linarith only [hz,mul_le_mul_of_nonneg_left hs hu,
      mul_le_mul_of_nonneg_right hk3 (show 0 ≤ u*n by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*k^3 by positivity)
  linarith only [hm,hs,mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*k^3*q^3 by positivity),
    show 0 ≤ k^3*n by positivity]

theorem budget_controls {A : Finset ℕ} {n k : ℕ} (hn : 0 < n) (hw : TailWitness A n)
    (hk : 0 < k) (hb : Budget A n k) : TailControl A n k := by
  intro q hq
  let t := 2*k^6*q^3
  have he : scale n k q = 4*t*n := by unfold scale t; ring
  rw [he]
  have hm := heavy_mu A n t
  have hz := hw t (by unfold t; positivity)
  have hb' := hb _ (heavy_prime A n t)
  have ht : (t:ℝ) = 2*(k:ℝ)^6*(q:ℝ)^3 := by unfold t; push_cast; rfl
  rw [ht] at hm
  have := tail_numeric (mu_nn _) (by exact_mod_cast hn : (0:ℝ) < n)
    (by exact_mod_cast hk : (1:ℝ) ≤ k) (by exact_mod_cast hq : (1:ℝ) ≤ q) hm hb' hz
  exact_mod_cast this

/- Control the absolute deviation separately on the main interval and the tail. -/
def dev (F A : Finset ℕ) := ∑ z ∈ A, |wt F z - mu F|

theorem dev_mono {F A S : Finset ℕ} (h : S ⊆ A) : dev F S ≤ dev F A :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)

theorem dev_main {F : Finset ℕ} (hf : PrimeSet F) (M : ℕ) (R : ℝ) :
    R * dev F (Icc 1 M) ≤ (M:ℝ)*R^2 + M*mu F + 2*mu F*F.card := by
  rw [dev,mul_sum]
  calc
    _ ≤ ∑ z ∈ Icc 1 M, (R^2 + (wt F z - mu F)^2) := by
      refine sum_le_sum fun z _ => ?_
      have hh := sq_nonneg (R - |wt F z - mu F|)
      rw [sub_sq,sq_abs] at hh
      linarith only [hh,sq_nonneg R,sq_nonneg (wt F z - mu F)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      linarith only [variance_bound hf M]

theorem dev_far {F A : Finset ℕ} {n k q : ℕ} (hf : PrimeSet F) (hk : 0 < k)
    (hn : 0 < n) (ht : TailControl A n k) (hq : 0 < q) :
    (q:ℝ) * dev F (beyond A (scale n k q)) ≤
      (416*(k:ℝ)^2+144)*n*(mu F+1) := by
  let T := beyond A (scale n k q)
  have hm := mu_nn F
  have hw := far_weight hf hk hn ht q hq
  have hc : q*T.card ≤ 144*n :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) q)).trans (ht q hq)
  have hc' : (q:ℝ)*T.card ≤ 144*n := by exact_mod_cast hc
  have hd : dev F T ≤ countW F T + T.card*mu F := by
    calc
      _ ≤ ∑ z ∈ T, (wt F z + mu F) := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_le]
        constructor <;> linarith only [hm,wt_nn F z]
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]; rfl
  change (q:ℝ)*dev F T ≤ _
  change (q:ℝ)*countW F T ≤ _ at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hc' hm,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q : (0:ℝ) ≤ q),(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem dev_split {A F : Finset ℕ} (hp : ∀ z ∈ A, 0 < z) (M : ℕ) :
    dev F A ≤ dev F (Icc 1 M) + dev F (beyond A M) := by
  have he : dev F A = dev F (A.filter fun z => z ≤ M) + dev F (beyond A M) := by
    unfold dev beyond
    symm
    simpa only [not_le] using
      sum_filter_add_sum_filter_not A (fun z => z ≤ M) (fun z => |wt F z - mu F|)
  rw [he]
  apply add_le_add_left
  exact dev_mono fun z hz => mem_Icc.mpr ⟨hp z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

/- Choose a finite reciprocal mass large enough for uniform concentration. -/
def rad (k C : ℕ) := 8*C*(416*k^2+144)
def mulRadius (k C : ℕ) := 8*k^6*(rad k C)^3
def baseR (k C : ℕ) := 8*C*(mulRadius k C+2)
def level (k C : ℕ) := 8*C*mulRadius k C*baseR k C+1

theorem dev_bound {A F : Finset ℕ} {n k C : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
    (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
    (hmu : (level k C:ℝ) < mu F) :
    (C:ℝ) * dev F A < (n:ℝ) * mu F := by
  let q := rad k C
  let M := mulRadius k C
  let R := baseR k C
  have he : scale n k q = M*n := rfl
  have hq : 0 < q := by unfold q rad; positivity
  have hr : 0 < R := by unfold R baseR; positivity
  have h1 := dev_far hf hk hn ht hq
  rw [he] at h1
  have eq1 : (q:ℝ) = 8*C*(416*(k:ℝ)^2+144) := by unfold q rad; push_cast; rfl
  rw [eq1] at h1
  have h1' : (8:ℝ)*C*dev F (beyond A (M*n)) ≤ n*(mu F+1) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 416*(k:ℝ)^2+144 by positivity)
    linarith only [h1]
  have h2 := dev_main hf (M*n) R
  have eq2 : (R:ℝ) = 8*C*((M:ℝ)+2) := by unfold R baseR M; push_cast; rfl
  have hs' : (F.card:ℝ) ≤ n := by exact_mod_cast hs
  push_cast at h2
  have hm := mu_nn F
  have h2' : (8:ℝ)*C*dev F (Icc 1 (M*n)) ≤
      (8:ℝ)*C*M*n*R + (n:ℝ)*mu F := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by exact_mod_cast hr)
    rw [eq2] at h2 ⊢
    linarith only [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8*C by positivity),
      mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ 16*C*mu F by positivity)]
  have h3 := dev_split (F := F) hp (M*n)
  have hL : (8:ℝ)*C*M*R+1 < mu F := by
    unfold level at hmu
    push_cast at hmu
    exact hmu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  linarith only [h1',h2',mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 8*C by positivity),
    mul_lt_mul_of_pos_left hL hn',mul_nonneg hn'.le hm]

theorem close_count {A F S : Finset ℕ} {n k C : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
    (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
    (hmu : (level k C:ℝ) < mu F) (hS : S ⊆ A) :
    (C:ℝ) * |countW F S - (S.card:ℝ)*mu F| < (n:ℝ)*mu F := by
  have h1 : |countW F S - (S.card:ℝ)*mu F| ≤ dev F S := by
    have h0 := abs_sum_le_sum_abs (fun z => wt F z - mu F) S
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h0
    exact h0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h1.trans (dev_mono hS))
    (by positivity)) (dev_bound hk hn hc ht hp hf hs hmu)

/- Primes with too many multiples in one set have bounded reciprocal mass. -/
def badP (F S : Finset ℕ) (e : ℕ) := F.filter (fun p => S.card + e < p*freq S p)
def avoids (A F : Finset ℕ) := A.filter fun z => ∀ p ∈ F, ¬p ∣ z

theorem PrimeSet.subset {F G : Finset ℕ} (hf : PrimeSet F) (hg : G ⊆ F) : PrimeSet G :=
  fun _ hp => hf _ (hg hp)

theorem over_mu {A F S : Finset ℕ} {n k C e : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
    (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
    (he : n ≤ C*e) (hS : S ⊆ A) :
    mu (badP F S e) ≤ level k C := by
  by_contra! hmu
  let G := badP F S e
  have hG : G ⊆ F := filter_subset ..
  have hg := hf.subset hG
  have h1 := close_count hk hn hc ht hp hg ((card_le_card hG).trans hs) hmu hS
  have h2 : ((S.card:ℝ)+e)*mu G ≤ countW G S := by
    rw [countW_eq,mu,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have ht' := (mem_filter.mp hp).2
    rw [mul_one_div]
    apply (div_le_iff₀ (show (0:ℝ) < p by exact_mod_cast (hg p hp).pos)).mpr
    rw [mul_comm]
    exact_mod_cast ht'.le
  have h3 : (n:ℝ) ≤ (C:ℝ)*e := by exact_mod_cast he
  have h4 := le_abs_self (countW G S - (S.card:ℝ)*mu G)
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg C : (0:ℝ) ≤ C),
    mul_le_mul_of_nonneg_right h3 (mu_nn G),
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg C : (0:ℝ) ≤ C)]

theorem few_avoids {A F : Finset ℕ} {n k C e : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
    (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
    (he : n ≤ C*e) (hmu : (level k C:ℝ) < mu F) :
    (avoids A F).card ≤ e := by
  let S := avoids A F
  have h1 := close_count hk hn hc ht hp hf hs hmu (show S ⊆ A from filter_subset ..)
  have h0 : countW F S = 0 := by
    unfold countW wt
    refine sum_eq_zero fun z hz => sum_eq_zero fun p hp => ?_
    exact if_neg ((mem_filter.mp hz).2 p hp)
  rw [h0,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mu_nn _))] at h1
  by_contra! hx
  have h2 : n ≤ C*S.card := he.trans (Nat.mul_le_mul_left _ hx.le)
  have h3 : (n:ℝ) ≤ (C:ℝ)*S.card := by exact_mod_cast h2
  linarith only [h1,mul_le_mul_of_nonneg_right h3 (mu_nn F)]

/- Select one family of primes good for a finite collection of subsets. -/
theorem mu_union (F G : Finset ℕ) : mu (F ∪ G) ≤ mu F + mu G := by
  have h : mu (F ∪ G) + mu (F ∩ G) = mu F + mu G := sum_union_inter
  linarith only [h,mu_nn (F ∩ G)]

theorem mu_family {ι : Type*} (T : Finset ι) (f : ι → Finset ℕ)
    (L : ℝ) (h : ∀ i ∈ T, mu (f i) ≤ L) :
    mu (T.biUnion f) ≤ (T.card:ℝ)*L := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [mu]
  | @insert a T ha ih =>
    rw [biUnion_insert,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    have h1 := h a (mem_insert_self ..)
    have h2 := ih (fun i hi => h i (mem_insert_of_mem hi))
    linarith only [h1,h2,mu_union (f a) (T.biUnion f)]

theorem select_primes {A F : Finset ℕ} {n k C e : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hc : 0 < C) (ht : TailControl A n k)
    (hp : ∀ z ∈ A, 0 < z) (hf : PrimeSet F) (hs : F.card ≤ n)
    (he : n ≤ C*e) (T : Finset (Finset ℕ)) (hT : ∀ S ∈ T, S ⊆ A)
    (hmu : ((T.card:ℝ)+1)*level k C < mu F) :
    ∃ G ⊆ F, (avoids A G).card ≤ e ∧ ∀ p ∈ G, ∀ S ∈ T, p * freq S p ≤ S.card + e := by
  let B := T.biUnion fun S => badP F S e
  have hB : B ⊆ F := by
    intro p hp
    obtain ⟨S,_,h⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp h).1
  have hu : mu B ≤ (T.card:ℝ) * level k C := mu_family T _ _
    (fun S h => over_mu hk hn hc ht hp hf hs he (hT S h))
  have hsplit : mu (F \ B) + mu B = mu F := sum_sdiff hB
  have h1 : F \ B ⊆ F := sdiff_subset
  refine ⟨F \ B,h1,few_avoids hk hn hc ht hp (hf.subset h1)
    ((card_le_card h1).trans hs) he (by linarith only [hmu,hu,hsplit]),?_⟩
  intro p h S hS
  obtain ⟨hp,hb⟩ := mem_sdiff.mp h
  by_contra! hov
  exact hb (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨hp,hov⟩⟩)

/- A chain of sets has a finite upper approximation by cardinality levels. -/
def Envelope (A : Finset ℕ) (n e K : ℕ) (f : ℕ → Finset ℕ) :=
  ∃ T : Finset (Finset ℕ), T.card ≤ K ∧ (∀ S ∈ T, S ⊆ A) ∧
    ∀ i < n, ∃ S ∈ T, f i ⊆ S ∧ S.card ≤ (f i).card + e

theorem chain_envelope {A : Finset ℕ} {n e C : ℕ}
    (ha : A.card ≤ 4*n) (hn : n ≤ C*e) (he : 0 < e)
    (f : ℕ → Finset ℕ) (hf : ∀ i < n, f i ⊆ A)
    (hc : ∀ i < n, ∀ j < n, f i ⊆ f j ∨ f j ⊆ f i) :
    Envelope A n e (4*C+1) f := by
  let J := fun t => (range n).filter (fun i => (f i).card ≤ (t+1)*e)
  let g := fun t => (J t).biUnion f
  have hb (t : ℕ) : (g t).card ≤ (t+1)*e := by
    by_cases h : (J t).Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image (J t) (fun i => (f i).card) h
      have hsub : g t ⊆ f j := by
        intro v hv
        obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
        rcases hc i (mem_range.mp (mem_filter.mp hi).1)
            j (mem_range.mp (mem_filter.mp hj).1) with h1 | h1
        · exact h1 hv
        rw [eq_of_subset_of_card_le h1 (hmax i hi)]
        exact hv
      exact (card_le_card hsub).trans (mem_filter.mp hj).2
    · simp [g,not_nonempty_iff_eq_empty.mp h]
  refine ⟨(range (4*C+1)).image g,card_image_le.trans (le_of_eq (card_range _)),?_,?_⟩
  · intro S hS v hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hS
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact hf i (mem_range.mp (mem_filter.mp hi).1) hv
  intro i hi
  let t := (f i).card / e
  have ht : t ≤ 4*C := by
    apply (Nat.div_le_div_right (card_le_card (hf i hi))).trans
    have hbc : A.card ≤ 4*C*e := by nlinarith
    exact (Nat.div_le_div_right hbc).trans (le_of_eq (Nat.mul_div_cancel _ he))
  refine ⟨g t,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le ht)),?_,?_⟩
  · apply subset_biUnion_of_mem
    refine mem_filter.mpr ⟨mem_range.mpr hi,?_⟩
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ he).le
  · apply (hb t).trans
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem inter_card_upper {A B S T : Finset ℕ} {e d : ℕ}
    (ha : A ⊆ S) (hb : B ⊆ T) (hs : S.card ≤ A.card+e) (ht : T.card ≤ B.card+d) :
    (S ∩ T).card ≤ (A ∩ B).card + (e+d) := by
  have hsub : S ∩ T ⊆ (A ∩ B) ∪ ((S \ A) ∪ (T \ B)) := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_inter.mp hv
    by_cases hA : v ∈ A
    · by_cases hB : v ∈ B
      · exact mem_union_left _ (mem_inter.mpr ⟨hA,hB⟩)
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h2,hB⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨h1,hA⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_union_le (S \ A) (T \ B)
  rw [card_sdiff_of_subset ha,card_sdiff_of_subset hb] at h1
  omega

theorem Envelope.inter {A : Finset ℕ} {n e d r s : ℕ} {f g : ℕ → Finset ℕ}
    (hf : Envelope A n e r f) (hg : Envelope A n d s g) :
    Envelope A n (e+d) (r*s) (fun i => f i ∩ g i) := by
  obtain ⟨T,ht,ha,hf⟩ := hf
  obtain ⟨U,hu,hb,hg⟩ := hg
  let J := (T ×ˢ U).image fun w => w.1 ∩ w.2
  refine ⟨J,card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ht hu),?_,?_⟩
  · intro V hV x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hV
    exact ha _ (mem_product.mp hw).1 (mem_inter.mp hx).1
  intro i hi
  obtain ⟨S,hS,hf',hs⟩ := hf i hi
  obtain ⟨W,hW,hg',hw⟩ := hg i hi
  exact ⟨S ∩ W,mem_image.mpr ⟨(S,W),mem_product.mpr ⟨hS,hW⟩,rfl⟩,
    inter_subset_inter hf' hg',inter_card_upper hf' hg' hs hw⟩

/- Transfer the bounds from the approximations to the original sets. -/
theorem Envelope.relax {A : Finset ℕ} {n e d r s : ℕ} {f : ℕ → Finset ℕ}
    (hf : Envelope A n e r f) (he : e ≤ d) (hk : r ≤ s) :
    Envelope A n d s f := by
  obtain ⟨T,ht,ha,hf⟩ := hf
  refine ⟨T,ht.trans hk,ha,?_⟩
  intro i hi
  obtain ⟨S,hs,hsub,h⟩ := hf i hi
  exact ⟨S,hs,hsub,h.trans (Nat.add_le_add_left he _)⟩

theorem freq_bound {A S : Finset ℕ} {e p : ℕ} (h : A ⊆ S) (hs : S.card ≤ A.card+3*e)
    (hb : p*freq S p ≤ S.card+e) : p*freq A p ≤ A.card+4*e := by
  have hf : freq A p ≤ freq S p := card_le_card (filter_subset_filter _ h)
  exact (Nat.mul_le_mul_left p hf).trans (by omega)

theorem pick_both {k C : ℕ} (hk : 0 < k) (hc : 0 < C) (K : ℕ) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ e : ℕ, n ≤ C*e → ∀ A : Finset ℕ,
      TailControl A n k → (∀ z ∈ A, 0 < z) → ∀ f g : ℕ → Finset ℕ,
      Envelope A n (3*e) K f → Envelope A n (3*e) K g →
      ∃ G, PrimeSet G ∧ (∀ p ∈ G, p ≤ e) ∧ (avoids A G).card ≤ e ∧
        ∀ p ∈ G, ∀ i < n, p*freq (f i) p ≤ (f i).card + 4*e ∧
          p*freq (g i) p ≤ (g i).card + 4*e := by
  obtain ⟨F,hF,hL⟩ := large_primes ((((K+K:ℕ):ℝ)+1)*level k C)
  refine ⟨F.card + C*(F.sup id) + 1,?_⟩
  intro n hn e he A ht ha f g hf hg
  obtain ⟨S,hs,hsA,hsf⟩ := hf
  obtain ⟨T,ht',htA,htg⟩ := hg
  have hua : ∀ V ∈ S ∪ T, V ⊆ A := by
    intro V hv
    exact (mem_union.mp hv).elim (hsA V) (htA V)
  have hu : (S ∪ T).card ≤ K+K := (card_union_le ..).trans (Nat.add_le_add hs ht')
  have hm : (((S ∪ T).card:ℝ)+1)*level k C < mu F :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hu) _) (Nat.cast_nonneg _)) hL
  obtain ⟨G,hG,hav,hgood⟩ := select_primes hk (by omega : 0 < n) hc ht ha hF
    (by omega) he _ hua hm
  refine ⟨G,hF.subset hG,?_,hav,?_⟩
  · intro p hp
    have : p ≤ F.sup id := le_sup (f := id) (hG hp)
    exact this.trans (Nat.le_of_mul_le_mul_left (by omega : C * F.sup id ≤ C * e) hc)
  intro p hp i hi
  obtain ⟨V,hv,hsub,hv'⟩ := hsf i hi
  obtain ⟨W,hw,hsub',hw'⟩ := htg i hi
  exact ⟨freq_bound hsub hv' (hgood p hp V (mem_union_left _ hv)),
    freq_bound hsub' hw' (hgood p hp W (mem_union_right _ hw))⟩

/- The pool consists of labels and both kinds of positive jump magnitudes. -/
def vals (n : ℕ) := (range (n+1)).image x
def downs (n : ℕ) := ((range n).filter fun i => ¬asc i).image drop
def ups (n : ℕ) := ((range n).filter asc).image rise
def pool (n : ℕ) := vals n ∪ downs n ∪ ups n

theorem vals_mono : Monotone vals := fun _ _ h =>
  image_mono x (range_mono (Nat.succ_le_succ h))

theorem downs_mono : Monotone downs := fun _ _ h =>
  image_mono drop (filter_subset_filter _ (range_mono h))

theorem ups_mono : Monotone ups := fun _ _ h =>
  image_mono rise (filter_subset_filter _ (range_mono h))

theorem val_mem {i n : ℕ} (h : i ≤ n) : x i ∈ vals n :=
  mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h))

theorem vals_sub (n : ℕ) : vals n ⊆ pool n :=
  fun _ h => mem_union_left _ (mem_union_left _ h)

theorem downs_sub (n : ℕ) : downs n ⊆ pool n :=
  fun _ h => mem_union_left _ (mem_union_right _ h)

theorem ups_sub (n : ℕ) : ups n ⊆ pool n := fun _ h => mem_union_right _ h

theorem pool_size {n : ℕ} (hn : 0 < n) : (pool n).card ≤ 4*n := by
  have hv : (vals n).card ≤ n+1 := card_image_le.trans (le_of_eq (card_range _))
  have hd : (downs n).card ≤ n := card_image_le.trans
    ((card_filter_le ..).trans (le_of_eq (card_range _)))
  have hu : (ups n).card ≤ n := card_image_le.trans
    ((card_filter_le ..).trans (le_of_eq (card_range _)))
  exact (card_union_le ..).trans (by have := card_union_le (vals n) (downs n); omega)

theorem pool_pos (n : ℕ) : ∀ v ∈ pool n, 0 < v := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · rcases mem_union.mp hv with hv | hv
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact Nat.zero_lt_of_lt (large i)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact Nat.sub_pos_iff_lt.mpr (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2)
      (Ne.symm (distinct (Nat.lt_succ_self i))))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact Nat.sub_pos_iff_lt.mpr (mem_filter.mp hi).2

theorem common_factor (i : ℕ) : ∃ p, Nat.Prime p ∧ p ∣ x i ∧ p ∣ x (i+1) := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧ 1 < Nat.gcd v (x i) ∧
    (v : ℤ) - x i ∉ diffs (terms i)}
  have he : x (i+1) = sInf S := rfl
  have hm : x (i+1) ∈ S := by
    rw [he]
    apply Nat.sInf_mem
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at he
    exact (zero_lt_one.trans (large (i+1))).ne he.symm
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hm.2.2.1.ne'
  exact ⟨p,hp,hg.trans (Nat.gcd_dvd_right ..),hg.trans (Nat.gcd_dvd_left ..)⟩

theorem blocked {i t p : ℕ} (hp : Nat.Prime p) (hx : p ∣ x i) (ht : p ∣ t)
    (hpos : 0 < t) (hsm : t < x (i+1)) : t ∈ vals i ∨
    (t < x i ∧ x i - t ∈ downs i) ∨ (x i < t ∧ t - x i ∈ ups i) := by
  by_cases h : t ∈ vals i
  · exact Or.inl h
  have hf : ∀ k ≤ i, x k ≠ t := by
    rintro k hk rfl
    exact h (val_mem hk)
  rcases prior (i := i) (hp.one_lt.trans_le (Nat.le_of_dvd hpos ht)) hsm
      (shared hp.one_lt ht hx hpos) hf with hh | ⟨j,hj,hh⟩
  · have hd : p ∣ t - x i := Nat.dvd_sub ht hx
    have he : t - x i = 1 := by unfold x; omega
    exact False.elim (hp.not_dvd_one (he ▸ hd))
  change (t:ℤ) - x i = (x (j+1):ℤ) - x j at hh
  have := hf i le_rfl
  by_cases h1 : t < x i
  · have h2 : ¬asc j := by unfold asc; omega
    exact Or.inr (Or.inl ⟨h1,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h2⟩,
      by unfold drop; omega⟩⟩)
  have h2 : asc j := by unfold asc; omega
  exact Or.inr (Or.inr ⟨by omega,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h2⟩,
    by unfold rise; omega⟩⟩)

/- Skipped multiples control the next term, and hence all new prime factors. -/
theorem ceiling_mul {y p b : ℕ} (hp : 0 < p) (h : freq (Icc 1 (y-1)) p ≤ b) :
    y ≤ p*(b+1) := by
  rw [freq_Icc _ hp] at h
  have h1 := Nat.lt_mul_div_succ (y-1) hp
  have h2 := Nat.mul_le_mul_left p (Nat.succ_le_succ h)
  have h3 : y-1 < p*(b+1) := h1.trans_le h2
  omega

theorem next_bound {i n p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i) :
    x (i+1) ≤ p*(4 * freq (pool n) p) := by
  let F := (pool n).filter fun v => p ∣ v
  let L := F.image fun d => x i - d
  let R := F.image fun d => x i + d
  have hc : ((Icc 1 (x (i+1)-1)).filter fun v => p ∣ v) ⊆ F ∪ L ∪ R := by
    intro t ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    obtain ⟨hpos,hsm⟩ := mem_Icc.mp ht
    rcases blocked hp hx hd hpos (by omega) with ht | ⟨hlt,ht⟩ | ⟨hlt,ht⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨vals_sub _ (vals_mono hi.le ht),hd⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x i - t,
        mem_filter.mpr ⟨downs_sub _ (downs_mono hi.le ht),Nat.dvd_sub hx hd⟩,by omega⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨t - x i,
        mem_filter.mpr ⟨ups_sub _ (ups_mono hi.le ht),Nat.dvd_sub hd hx⟩,by omega⟩)
  have hF : 0 < F.card := card_pos.mpr ⟨x i,mem_filter.mpr ⟨vals_sub _ (val_mem hi.le),hx⟩⟩
  have hl : L.card ≤ F.card := card_image_le
  have hr : R.card ≤ F.card := card_image_le
  have hu := card_union_le F L
  have hb : freq (Icc 1 (x (i+1)-1)) p ≤ 3 * F.card :=
    (card_le_card hc).trans ((card_union_le ..).trans (by omega))
  exact (ceiling_mul hp.pos hb).trans (Nat.mul_le_mul_left _ (show 3*F.card+1 ≤ 4*F.card by omega))

theorem factorize {i n : ℕ} (hi : i < n) : ∃ p v, Nat.Prime p ∧ p ∣ x i ∧
    x (i+1) = p*v ∧ v ≤ 4*freq (pool n) p := by
  obtain ⟨p,hp,hx,hy⟩ := common_factor i
  obtain ⟨v,hv⟩ := hy
  have h := next_bound hi hp hx
  rw [hv] at h
  exact ⟨p,v,hp,hx,hv,Nat.le_of_mul_le_mul_left h hp.pos⟩

theorem prime_cap {n r : ℕ} (hn : 0 < n) (hr : Nat.Prime r) :
    ∀ i ≤ n, r ∣ x i → r ≤ 16*n := by
  intro i
  induction i with
  | zero =>
    intro _ h
    have : r ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) (show r ∣ 2 from h)
    omega
  | succ i ih =>
    intro hi h
    obtain ⟨p,v,hp,hx,he,hv⟩ := factorize (show i < n from hi)
    rw [he] at h
    rcases hr.dvd_mul.mp h with h | h
    · exact ih (by omega) (h.trans hx)
    have hpos : 0 < v := by
      by_contra! hv
      have h1 : 1 < x (i+1) := large _
      rw [he,show v = 0 by omega,mul_zero] at h1
      omega
    have hle : freq (pool n) p ≤ (pool n).card := card_filter_le ..
    have := pool_size hn
    exact (Nat.le_of_dvd hpos h).trans (by omega)

/- All prime divisors of a source before a very large arrival are overrepresented. -/
def covered (F : Finset ℕ) (m : ℕ) := (Icc 1 m).filter (fun v => ∃ p ∈ F, p ∣ v)

def cover (F A : Finset ℕ) (n : ℕ) :=
  covered F (16*n) ∪ F.biUnion (fun p => (covered F (4*freq A p)).image (p * ·))

theorem cover_bound {F : Finset ℕ} (hf : PrimeSet F) (A : Finset ℕ) (n : ℕ) :
    ((cover F A n).card:ℝ) ≤ mu F*(16*n+4*countW F A) := by
  let g := fun p => (covered F (4*freq A p)).image (p * ·)
  have h : (cover F A n).card ≤ (covered F (16*n)).card + ∑ p ∈ F, (g p).card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
  have h1 : ((covered F (16*n)).card:ℝ) ≤ 16*n*mu F := by
    simpa only [covered,Nat.cast_mul,Nat.cast_ofNat] using rough_count hf (16*n)
  have h2 : (∑ p ∈ F, ((g p).card:ℝ)) ≤ 4*countW F A*mu F := by
    rw [countW_eq,mul_sum,sum_mul]
    refine sum_le_sum fun p _ => ?_
    have h3 : (g p).card ≤ (covered F (4*freq A p)).card := card_image_le
    apply (Nat.cast_le (α := ℝ) |>.mpr h3).trans
    simpa only [covered,Nat.cast_mul,Nat.cast_ofNat] using rough_count hf (4*freq A p)
  have h3 : ((cover F A n).card:ℝ) ≤
      ((covered F (16*n)).card:ℝ) + ∑ p ∈ F, ((g p).card:ℝ) := by exact_mod_cast h
  linarith only [h1,h2,h3]

theorem all_heavy {i n p t : ℕ} (hi : i < n) (hp : Nat.Prime p) (hd : p ∣ x i)
    (hbig : 4*t*n < x (i+1)) : p ∈ heavy (pool n) n t := by
  have h1 := next_bound hi hp hd
  have h2 : p ≤ x i := Nat.le_of_dvd (Nat.zero_lt_of_lt (large i)) hd
  have h3 : x i ≤ (pool n).sup id := le_sup (f := id) (vals_sub _ (val_mem hi.le))
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h2.trans h3⟩,hp,?_⟩
  linarith only [h1,hbig]

theorem source_covered {i n t : ℕ} (hi : i < n) (hbig : 4*t*n < x (i+1)) :
    x i ∈ cover (heavy (pool n) n t) (pool n) n := by
  have hpos : 1 < x i := large _
  by_cases h : x i ≤ 16*n
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hpos.ne'
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hpos.le,h⟩,p,all_heavy hi hp hd hbig,hd⟩)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
    intro he
    have hx : x i = 2 := by rw [he]; rfl
    omega)
  obtain ⟨p,v,hp,hx,he,hv⟩ := factorize (show j < n by omega)
  have hd : p ∣ x (j+1) := ⟨v,he⟩
  have h1 : 1 < v := by
    by_contra! hle
    have hcap := prime_cap (by omega : 0 < n) hp _ hi.le hd
    have hl := Nat.mul_le_mul_left p hle
    exact h (he.le.trans (hl.trans ((Nat.mul_one p).le.trans hcap)))
  obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd h1.ne'
  have hrx : r ∣ x (j+1) := by rw [he]; exact dvd_mul_of_dvd_right hrv _
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,all_heavy hi hp hd hbig,
    mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.le,hv⟩,
      r,all_heavy hi hr hrx hbig,hrv⟩,he.symm⟩⟩)

/- Charge each large label and jump to a large arrival and its predecessor. -/
theorem pool_tail {n : ℕ} (hn : 0 < n) : TailWitness (pool n) n := by
  intro t ht
  let F := heavy (pool n) n t
  let I := (range n).filter (fun i => 4*t*n < x (i+1))
  have hI : I.image x ⊆ cover F (pool n) n := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact source_covered (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  have hcard : I.card ≤ (cover F (pool n) n).card := by
    have h := card_le_card hI
    rw [card_image_of_injective _ inj] at h
    exact h
  let V := I.image (fun i => x (i+1))
  let D' := I.image (fun i => drop (i+1))
  let R := I.image rise
  have arr {j : ℕ} (hj : j ≤ n) (h : 4*t*n < x j) : ∃ i ∈ I, i+1 = j := by
    cases j with
    | zero =>
      have : 4*1*1 ≤ 4*t*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hn
      change 4*t*n < 2 at h
      omega
    | succ i => exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hj,h⟩,rfl⟩
  have hs : beyond (pool n) (4*t*n) ⊆ V ∪ D' ∪ R := by
    intro z hz
    obtain ⟨hz,hbig⟩ := mem_filter.mp hz
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        obtain ⟨i,hi,rfl⟩ := arr (Nat.le_of_lt_succ (mem_range.mp hj)) hbig
        exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := arr (mem_range.mp (mem_filter.mp hj).1).le
        (hbig.trans_le (Nat.sub_le ..))
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have h : i ∈ I := mem_filter.mpr ⟨(mem_filter.mp hi).1,hbig.trans_le (Nat.sub_le ..)⟩
    exact mem_union_right _ (mem_image_of_mem _ h)
  have hbound : (beyond (pool n) (4*t*n)).card ≤ 3*(cover F (pool n) n).card := by
    have hv : V.card ≤ I.card := card_image_le
    have hd : D'.card ≤ I.card := card_image_le
    have hr : R.card ≤ I.card := card_image_le
    have h1 := card_union_le V D'
    exact (card_le_card hs).trans ((card_union_le ..).trans (by omega))
  apply (Nat.cast_le (α := ℝ) |>.mpr hbound).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (3:ℝ) (mu _)]
  exact mul_le_mul_of_nonneg_left (cover_bound (heavy_prime (pool n) n t) _ _) (by norm_num)

theorem pool_control {n : ℕ} (hn : 0 < n) : TailControl (pool n) n 5000 :=
  budget_controls hn (pool_tail hn) (by decide)
    (uniform_budget hn (pool_size hn) (pool_pos n)
      (fun _ => budget_controls hn (pool_tail hn)))

/- Approximating time cuts and value cuts simultaneously. -/
def width (C : ℕ) := (4*C+1)^3

theorem env_chain {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
    (f : ℕ → Finset ℕ) (hf : Monotone f) (hs : f n ⊆ pool n)
    (r : ℕ → ℕ) (hr : ∀ i < n, r i ≤ n) :
    Envelope (pool n) n e (4*C+1) (fun i => f (r i)) :=
  chain_envelope (pool_size hn) hc he _
    (fun i hi => (hf (hr i hi)).trans hs)
    (fun i _ j _ => (le_total (r i) (r j)).imp (fun h => hf h) (fun h => hf h))

theorem filter_subset_filter_of_imp {f g : ℕ → Prop} [DecidablePred f] [DecidablePred g]
    (s : Finset ℕ) (h : ∀ z ∈ s, f z → g z) : s.filter f ⊆ s.filter g := by
  intro z hz
  obtain ⟨hs,hf⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hs,h _ hs hf⟩

theorem env_upper {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
    (r : ℕ → ℕ) :
    Envelope (pool n) n e (4*C+1) (fun i => (pool n).filter (fun z => z ≤ r i)) := by
  refine chain_envelope (pool_size hn) hc he _ (fun _ _ => filter_subset ..) ?_
  intro i _ j _
  rcases le_total (r i) (r j) with h | h
  · exact Or.inl (filter_subset_filter_of_imp _ (fun _ _ h1 => h1.trans h))
  exact Or.inr (filter_subset_filter_of_imp _ (fun _ _ h1 => h1.trans h))

theorem env_lower {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
    (r : ℕ → ℕ) :
    Envelope (pool n) n e (4*C+1) (fun i => (pool n).filter (fun z => r i < z)) := by
  refine chain_envelope (pool_size hn) hc he _ (fun _ _ => filter_subset ..) ?_
  intro i _ j _
  rcases le_total (r i) (r j) with h | h
  · exact Or.inr (filter_subset_filter_of_imp _ (fun _ _ h1 => h.trans_lt h1))
  exact Or.inl (filter_subset_filter_of_imp _ (fun _ _ h1 => h.trans_lt h1))

theorem env_two {n e C : ℕ} {f g : ℕ → Finset ℕ}
    (hf : Envelope (pool n) n e (4*C+1) f) (hg : Envelope (pool n) n e (4*C+1) g) :
    Envelope (pool n) n (3*e) (width C) (fun i => f i ∩ g i) := by
  apply (hf.inter hg).relax (by omega)
  unfold width
  rw [pow_succ, pow_two]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/- Only sources avoiding all selected primes can have a large discrepancy. -/
theorem sparse_excess (f g : ℕ → ℕ → Finset ℕ) (a b : ℕ → ℕ)
    (henv : ∀ {n e C : ℕ}, 0 < n → 0 < e → n ≤ C*e →
      Envelope (pool n) n (3*e) (width C) (f n) ∧
      Envelope (pool n) n (3*e) (width C) (g n))
    (hcomp : ∀ {n e i p : ℕ}, i < n → Nat.Prime p → p ∣ x i → p ≤ e →
      p*freq (f n i) p ≤ (f n i).card + 4*e →
      p*freq (g n i) p ≤ (g n i).card + 4*e → b i ≤ a i + 9*e) :
    ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
      C*((range n).filter (fun i => C*a i + n < C*b i)).card ≤ n := by
  intro C
  let d := 9*C+1
  have hd : 0 < d := by unfold d; omega
  obtain ⟨B,hB⟩ := pick_both (by decide : 0 < 5000) (by omega : 0 < 2*d) (width (2*d))
  refine ⟨B+d,?_⟩
  intro n hn
  let e := n/d
  have hn' : 0 < n := by omega
  have he : 0 < e := Nat.div_pos (by omega) hd
  have hc : n ≤ 2*d*e := by
    have h1 : n < d*(e+1) := Nat.lt_mul_div_succ _ hd
    have h2 := Nat.mul_le_mul_left d (show e+1 ≤ 2*e by omega)
    linarith only [h1,h2]
  obtain ⟨hf,hg⟩ := henv hn' he hc
  obtain ⟨G,hG,hs,ha,hgood⟩ :=
    hB n (by omega) e hc _ (pool_control hn') (pool_pos n) (f n) (g n) hf hg
  have hde : d*e ≤ n := Nat.mul_div_le n d
  have hl : C*(9*e) ≤ n := by unfold d at hde; linarith only [hde,Nat.zero_le e]
  let E := (range n).filter (fun i => C*a i + n < C*b i)
  have hsub : E.image x ⊆ avoids (pool n) G := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hex⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    refine mem_filter.mpr ⟨vals_sub _ (val_mem hi'.le),?_⟩
    intro p hp hdv
    obtain ⟨h1,h2⟩ := hgood p hp i hi'
    have h := Nat.mul_le_mul_left C (hcomp hi' (hG p hp) hdv (hs p hp) h1 h2)
    rw [Nat.mul_add] at h
    omega
  have h := (card_le_card hsub).trans ha
  rw [card_image_of_injective _ inj] at h
  exact (Nat.mul_le_mul (by unfold d; omega : C ≤ d) h).trans hde

/- Combine a time cutoff and two value cutoffs. -/
def cut (n : ℕ) (F : Finset ℕ) (a b : ℕ) :=
  F ∩ (pool n).filter (fun z => a < z) ∩ (pool n).filter (fun z => z ≤ b)

theorem mem_cut {v n a b : ℕ} {F : Finset ℕ} (h : F ⊆ pool n) :
    v ∈ cut n F a b ↔ v ∈ F ∧ a < v ∧ v ≤ b := by
  constructor
  · intro hv
    obtain ⟨h1,h2⟩ := mem_inter.mp hv
    obtain ⟨h3,h4⟩ := mem_inter.mp h1
    exact ⟨h3,(mem_filter.mp h4).2,(mem_filter.mp h2).2⟩
  rintro ⟨h1,h2,h3⟩
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨h1,mem_filter.mpr ⟨h h1,h2⟩⟩,mem_filter.mpr ⟨h h1,h3⟩⟩

theorem env_cut {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e)
    (f : ℕ → Finset ℕ) (hf : Monotone f) (hs : f n ⊆ pool n)
    (a b : ℕ → ℕ) :
    Envelope (pool n) n (3*e) (width C) (fun i => cut n (f i) (a i) (b i)) := by
  have h := env_chain hn he hc f hf hs id (fun _ hi => hi.le)
  have hw := (h.inter (env_lower hn he hc a)).inter (env_upper hn he hc b)
  apply hw.relax (by omega)
  unfold width
  rw [pow_succ, pow_two]

/- Positive displacements strictly below the current rise. -/
def seenBetween (n i : ℕ) := cut n (vals i) (x i) (x (i+1))
def smallUps (n i : ℕ) := ups i ∩ (pool n).filter (fun v => v ≤ rise i)
def shortRises (i : ℕ) :=
  ((range i).filter (fun j => asc j ∧ rise j ≤ rise i)).card

theorem up_envelopes {n e C : ℕ} (hn : 0 < n) (he : 0 < e) (hc : n ≤ C*e) :
    Envelope (pool n) n (3*e) (width C) (seenBetween n) ∧
    Envelope (pool n) n (3*e) (width C) (smallUps n) := by
  have hu := env_chain hn he hc ups ups_mono (ups_sub n) id (fun _ hi => hi.le)
  exact ⟨env_cut hn he hc vals vals_mono (vals_sub n) x (fun i => x (i+1)),
    env_two hu (env_upper hn he hc rise)⟩

theorem between_count {n i : ℕ} (hi : i < n) (hr : asc i) :
    below (i+1) (x i) + (seenBetween n i).card ≤ below (i+1+1) (x (i+1)) := by
  let A := (range (i+1)).filter (fun j => x j ≤ x i)
  let B := (range (i+1)).filter (fun j => x i < x j ∧ x j ≤ x (i+1))
  let S := (range (i+1+1)).filter (fun j => x j ≤ x (i+1))
  have hs : seenBetween n i ⊆ B.image x := by
    intro v hv
    have h : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
    obtain ⟨hv,h1,h2⟩ := (mem_cut h).mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,h1,h2⟩)
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro j hj hj'
    exact (not_lt_of_ge (mem_filter.mp hj).2) (mem_filter.mp hj').2.1
  have hsub : A ∪ B ⊆ S := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨hj,h⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨range_mono (Nat.le_succ _) hj,h.trans hr.le⟩
    obtain ⟨hj,_,h⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨range_mono (Nat.le_succ _) hj,h⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis] at h
  exact (Nat.add_le_add_left ((card_le_card hs).trans card_image_le) _).trans h

theorem up_count (n i : ℕ) : (smallUps n i).card ≤ shortRises i := by
  let A := (range i).filter fun j => asc j ∧ rise j ≤ rise i
  have hs : smallUps n i ⊆ A.image rise := by
    intro v hv
    obtain ⟨hv,hh⟩ := mem_inter.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,ha,(mem_filter.mp hh).2⟩)
  exact (card_le_card hs).trans card_image_le

theorem short_le (i : ℕ) : shortRises i ≤ U i := by
  apply card_le_card
  intro j hj
  obtain ⟨hj,ha,_⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,ha⟩

theorem up_cover {i n p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i) :
    rise i ≤ p*(freq (seenBetween n i) p + freq (smallUps n i) p + 1) := by
  let V := (seenBetween n i).filter fun v => p ∣ v
  let R := (smallUps n i).filter fun d => p ∣ d
  let W := V.image (fun v => v - x i)
  have hs : ((Icc 1 (rise i-1)).filter (fun d => p ∣ d)) ⊆ W ∪ R := by
    intro d hd
    obtain ⟨hd,hp'⟩ := mem_filter.mp hd
    obtain ⟨hpos,hsm⟩ := mem_Icc.mp hd
    have hdx : p ∣ x i + d := dvd_add hx hp'
    have ht : x i+d < x (i+1) := by unfold rise at hsm; omega
    rcases blocked hp hx hdx (by omega) ht with hv | ⟨hlt,_⟩ | ⟨_,hu⟩
    · have hw : vals i ⊆ pool n := (vals_mono hi.le).trans (vals_sub n)
      exact mem_union_left _ (mem_image.mpr ⟨x i+d,
        mem_filter.mpr ⟨(mem_cut hw).mpr ⟨hv,by omega,ht.le⟩,hdx⟩,by omega⟩)
    · omega
    rw [Nat.add_sub_cancel_left] at hu
    have hw : ups i ⊆ pool n := (ups_mono hi.le).trans (ups_sub n)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hw hu,by omega⟩⟩,hp'⟩)
  exact ceiling_mul hp.pos ((card_le_card hs).trans
    ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _)))

theorem up_compare {n e i p : ℕ} (hi : i < n) (hp : Nat.Prime p) (hx : p ∣ x i)
    (he : p ≤ e) (hs : p*freq (seenBetween n i) p ≤ (seenBetween n i).card + 4*e)
    (hu : p*freq (smallUps n i) p ≤ (smallUps n i).card + 4*e) :
    (if asc i then holes (i+1) else 0) ≤ holes i + shortRises i + 9*e := by
  split
  · next hr =>
      have h := up_cover hi hp hx
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at h
      have h1 := between_count hi hr
      have h2 := up_count n i
      unfold holes
      unfold rise at h
      omega
  exact Nat.zero_le _

theorem up_sparse : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C*((range n).filter (fun i => asc i ∧
        C*(holes i + U i) + n < C*holes (i+1))).card ≤ n := by
  have h := sparse_excess seenBetween smallUps (fun i => holes i + shortRises i)
    (fun i => if asc i then holes (i+1) else 0) up_envelopes up_compare
  intro C
  obtain ⟨B,hB⟩ := h C
  refine ⟨B,?_⟩
  intro n hn
  refine le_trans (Nat.mul_le_mul_left C (card_le_card ?_)) (hB n hn)
  intro i hi
  obtain ⟨hi,ha,hlt⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  rw [if_pos ha]
  exact lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left C (Nat.add_le_add_left (short_le i) _)) n) hlt

end

end A354727Rise

open A354727Rise OMA.R_oeis_a354727_c2_R2

theorem OMA.solution : OMA.R_oeis_a354727_c2_R2_H3_R1.H2 := by
  simp only [OMA.R_oeis_a354727_c2_R2_H3_R1.H2,x_eq]
  exact up_sparse
