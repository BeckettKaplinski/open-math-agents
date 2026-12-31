import OMAReductions.R_oeis_a264865_R1_H3_R1

open Finset Filter Real Chebyshev
open scoped Nat.Prime

namespace PrimeIntervalB

private theorem log4 : log 4 < 1.39 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  linarith [log_two_lt_d9]

private theorem large :
    ∀ᶠ x : ℕ in atTop, 5 ≤ (x:ℝ) ∧ 2000 ≤ log x ∧ log x ≤ (x:ℝ)/10000 ∧
      (Nat.primeCounting x : ℝ) * log x ≤ 1.4 * x := by
  have ht : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 5),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 2000),
    ht.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/10000 by norm_num)),
    ht.eventually (eventually_primeCounting_le (show (0:ℝ) < 0.01 by norm_num))]
      with x hx hl hsmall hpi
  change 2000 ≤ log (x:ℝ) at hl
  have hpos : 0 < log x := by linarith
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hpos, abs_of_nonneg (show 0 ≤ (x:ℝ) by positivity)] at hsmall
  rw [Nat.floor_natCast] at hpi
  refine ⟨hx,hl,by linarith,?_⟩
  exact ((le_div_iff₀ hpos).mp hpi).trans (mul_le_mul_of_nonneg_right
    (by linarith [log4]) (Nat.cast_nonneg x))

private theorem room {x k l : ℕ} (hx : 5 ≤ (x:ℝ)) (hl : 2000 ≤ log x)
    (hs : log x ≤ (x:ℝ)/10000)
    (hp : (Nat.primeCounting x : ℝ) * log x ≤ 1.4 * x)
    (hk : (k:ℝ)*log x ≤ 0.5621*x) (ht : (l:ℝ)*log x ≤ 0.7001*x) :
    k+l ≤ Nat.primeCounting (4*x) - Nat.primeCounting x := by
  have hpos : 0 < log ((4:ℝ)*x) := log_pos (by linarith)
  have hm : log ((4:ℝ)*x) ≤ 1.001 * log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [log4]
  have hr : log (4*(x:ℝ)+1) ≤ 2 * log x := by
    have h := log_le_log (show 0 < 4*(x:ℝ)+1 by positivity)
      (show 4*(x:ℝ)+1 ≤ (x:ℝ)^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hu : ((k:ℝ)+l+Nat.primeCounting x)*log x ≤ 2.7*x := by
    linarith only [hk,ht,hp,hx]
  have hv := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (k:ℝ)+l+Nat.primeCounting x by positivity)
  have hw := pi_ge (4*x)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hw
  have hb : (k:ℝ)+l+Nat.primeCounting x ≤ (Nat.primeCounting (4*x):ℝ) := by
    apply le_trans _ hw
    rw [le_div_iff₀ hpos]
    linarith only [hu,hv,hr,hs,hx,mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg x)]
  have he : k+l+Nat.primeCounting x ≤ Nat.primeCounting (4*x) := by exact_mod_cast hb
  omega


private theorem budget {x k : ℕ} (hx : 5 ≤ (x:ℝ)) (hl : 2000 ≤ log x)
    (hk : (k:ℝ)*log x ≤ 0.5621*x) (M : ℕ) (hM : M^16000 ≤ 2^x) :
    (M * (4*x)^k)^16 ≤ 2^(13*x) := by
  by_cases h : M = 0
  · simp [h]
  have hm : 0 < (M:ℝ) := by positivity
  have hn : 0 < (x:ℝ) := by linarith
  have hpow : (M:ℝ)^16000 ≤ (2:ℝ)^x := by exact_mod_cast hM
  have hu := log_le_log (by positivity) hpow
  rw [log_pow, log_pow, Nat.cast_ofNat] at hu
  have hv : log ((4:ℝ)*x) ≤ 1.001 * log x := by
    rw [Real.log_mul (by norm_num) hn.ne']
    linarith [log4]
  suffices ((M:ℝ)*(4*x)^k)^16 ≤ (2:ℝ)^(13*x) by exact_mod_cast this
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_pow,
    Real.log_mul hm.ne' (by positivity), log_pow]
  push_cast
  linarith only [hu,hk,hx,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg x)]

end PrimeIntervalB

open PrimeIntervalB in
theorem OMA.solution : OMA.R_oeis_a264865_R1_H3_R1.H2 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp large
  refine ⟨L,fun x h => ?_⟩
  obtain ⟨hx,hl,hs,hp⟩ := hL x h
  have hpos : 0 < log x := by linarith
  let k := ⌈562/1000 * (x:ℝ) / log x⌉₊
  let l := ⌈0.7 * (x:ℝ) / log x⌉₊
  have hc (r : ℝ) (hr : 0 ≤ r) :
      (⌈r*x/log x⌉₊:ℝ) * log x ≤ r*x + log x := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ r*x/log x by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1.le hpos.le
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at h2
  have hk : (k:ℝ) * log x ≤ 0.5621*x := by
    unfold k
    linarith only [hc (562/1000) (by norm_num), hs]
  have ht : (l:ℝ) * log x ≤ 0.7001*x := by
    unfold l
    linarith only [hc 0.7 (by norm_num), hs]
  refine ⟨k,l,Nat.primesLE (4*x) \ Nat.primesLE x, ?_,?_,?_,?_,Nat.le_ceil _,budget hx hl hk⟩
  · exact fun q hq => (Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).2
  · intro q hq
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hq
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hu
    exact ⟨lt_of_not_ge fun hle => hn (Nat.mem_primesLE.mpr ⟨hle,hb⟩),ha⟩
  · rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega : x ≤ 4*x)),
        Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    exact room hx hl hs hp hk ht
  · have hd : 0.7 * (x:ℝ) / log x ≤ l := Nat.le_ceil _
    have hn : 0 < (x:ℝ) := by linarith
    suffices (2:ℝ)^x < (x:ℝ)^l by exact_mod_cast this
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
    linarith only [(div_le_iff₀ hpos).mp hd,mul_lt_mul_of_pos_left log_two_lt_d9 hn,hn]
