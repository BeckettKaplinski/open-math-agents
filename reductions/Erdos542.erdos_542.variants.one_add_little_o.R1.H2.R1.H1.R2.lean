import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1

-- Reduction Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H1.R2 of step Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R2

open Filter Finset Real
open scoped Topology
noncomputable section

lemma Hlim (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (harmonic (n/d) : ℝ) - Real.log n) atTop
      (𝓝 (Real.eulerMascheroniConstant - Real.log d)) := by
  have hd' : (0 : ℝ) < d := by positivity
  have t : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).2 hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((Real.tendsto_eulerMascheroniSeq.comp t).sub_const (Real.log d))
    ((Real.tendsto_harmonic_sub_log.comp t).sub_const (Real.log d))
  · filter_upwards [eventually_ge_atTop d] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hd.trans_le hn
    have h : (n : ℝ) < ((↑(n/d) : ℝ)+1)*d := by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ n hd
    have l := Real.log_le_log hn' h.le
    rw [Real.log_mul (by positivity) hd'.ne'] at l
    simp only [Function.comp_apply,Real.eulerMascheroniSeq]
    linarith
  · filter_upwards [eventually_ge_atTop d] with n hn
    have hq : (0 : ℝ) < ↑(n/d) := by exact_mod_cast Nat.div_pos hn hd
    have h : (↑(n/d) : ℝ)*d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    have l := Real.log_le_log (mul_pos hq hd') h
    rw [Real.log_mul hq.ne' hd'.ne'] at l
    simp only [Function.comp_apply]
    linarith

lemma band (i d : ℕ) (hi : 0 < i) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ∑ m ∈ (Ioc (n/(i+1)) (n/i)).filter (d ∣ ·), (1:ℝ)/m)
      atTop (𝓝 (Real.log (((i:ℝ)+1)/i) / d)) := by
  have t := ((Hlim (i*d) (by positivity)).sub (Hlim ((i+1)*d) (by positivity))).div_const (d : ℝ)
  have e : (Real.eulerMascheroniConstant - Real.log (↑(i*d)) -
      (Real.eulerMascheroniConstant - Real.log (↑((i+1)*d)))) / d =
      Real.log (((i:ℝ)+1)/i) / d := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  rw [e] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sub_sub_sub_cancel_right,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  let a := n/(i+1)
  let b := n/i
  have hab : a ≤ b := Nat.div_le_div_left (by omega) hi
  have eq : (Ioc a b).filter (d ∣ ·) = (Ioc (a/d) (b/d)).image (d * ·) := by
    ext m
    simp only [mem_filter,mem_Ioc,mem_image,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨h,g⟩,k,rfl⟩
      exact ⟨k,by rw [mul_comm k]; exact ⟨h,g⟩,rfl⟩
    · rintro ⟨k,⟨h,g⟩,rfl⟩
      rw [mul_comm k] at h g
      exact ⟨⟨h,g⟩,dvd_mul_right _ _⟩
  have he : harmonic (b/d) - harmonic (a/d) = ∑ k ∈ Ioc (a/d) (b/d), (k:ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Icc,harmonic_eq_sum_Icc,sub_eq_iff_eq_add]
    have heq : Icc 1 (b/d) = Ioc (a/d) (b/d) ∪ Icc 1 (a/d) := by
      have := Nat.div_le_div_right (c := d) hab
      have hzero := Nat.zero_le (a/d)
      ext k
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    rw [heq,sum_union (by simp only [disjoint_left,mem_Ioc,mem_Icc]; intros; omega)]
  rw [eq,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h),← Rat.cast_sub,he]
  push_cast
  rw [Finset.sum_div]
  exact sum_congr rfl fun k _ => by ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
lemma price : ∃ c : ℕ → ℕ → ℝ, (∀ i r, 0 ≤ c i r) ∧
    (∀ i ∈ Ioc 0 18, ∀ r : ℕ, r < 2 →
      1 ≤ ∑ j ∈ Ioc 0 i, c (i/j) ((r*j)%2) / j) ∧
    (∑ i ∈ Ioc 0 18, ((c i 0 + c i 1)/2) * Real.log (((i:ℝ)+1)/i)) < 9987/10000 := by
  let a : ℕ → ℕ → ℕ := fun i r =>
    if r = 0 then ([0,130756,34624,0,6416,0,7828,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
    else ([0,100001,34624,1290,16668,0,13979,0,4174,4174,7382,0,3033,0,0,4810,7051,1168,2279] : List ℕ)[i]?.getD 0
  let u : ℕ → ℕ := fun i => ([0,69316,40548,28770,22316,18234,15417,13355,11780,10538,9533,8703,8006,7412,6901,6455,6064,5717,5408] : List ℕ)[i]?.getD 0
  let c : ℕ → ℕ → ℝ := fun i r => (a i r : ℝ) / 100000
  refine ⟨c,fun i r => by unfold c; positivity,?_,?_⟩
  · have cert : ∀ i : Fin 19, 0 < i.val → ∀ r : Fin 2,
        100000 * 6402373705728000 ≤ ∑ j ∈ Ioc 0 i.val,
          a (i.val/j) ((r.val*j)%2) * (6402373705728000 / j) := by
      unfold a
      decide +kernel
    intro i hi r hr
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    have h := cert ⟨i,by omega⟩ hl ⟨r,hr⟩
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 100000 * 6402373705728000)
    rw [mul_one,Finset.mul_sum]
    refine le_trans (b := ↑(∑ j ∈ Ioc 0 i, a (i/j) ((r*j)%2) * (6402373705728000 / j))) (by exact_mod_cast h) ?_
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := (mem_Ioc.mp hj).1
    have e : ((↑(6402373705728000 / j : ℕ) : ℝ) * j) ≤ 6402373705728000 := by
      exact_mod_cast Nat.div_mul_le_self 6402373705728000 j
    unfold c
    rw [Nat.cast_mul,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans_eq (by ring)
  · have logs : ∀ i ∈ Ioc (0:ℕ) 18, Real.log (((i:ℝ)+1)/i) ≤ (u i : ℝ)/100000 := by
      intro i hi
      obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
      rw [Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (u i : ℝ)/100000) 8)
      interval_cases i <;> norm_num [u, List.getElem?_cons_succ, Finset.sum_range_succ, Nat.factorial]
    have v : ∑ i ∈ Ioc 0 18, (a i 0 + a i 1) * u i < 19974000000 := by
      unfold a u
      decide +kernel
    apply lt_of_le_of_lt (b := (↑(∑ i ∈ Ioc 0 18, (a i 0 + a i 1) * u i) : ℝ) / 20000000000)
    · rw [Nat.cast_sum,Finset.sum_div]
      apply Finset.sum_le_sum
      intro i hi
      unfold c
      push_cast
      apply le_trans (mul_le_mul_of_nonneg_left (logs i hi) (by positivity : (0:ℝ) ≤ ((a i 0 : ℝ)/100000 + (a i 1 : ℝ)/100000)/2))
      exact le_of_eq (by ring)
    · rw [div_lt_iff₀ (by norm_num),show (9987:ℝ)/10000 * 20000000000 = 19974000000 by norm_num]
      exact_mod_cast v

lemma mass (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (c : ℕ → ℕ → ℝ) :
    Tendsto (fun n : ℕ => (1:ℝ)/p + ∑ i ∈ Ioc 0 18,
      ∑ m ∈ Ioc (n/(i+1)) (n/i), if p ∣ m then 0 else c i (m%2)/m) atTop
      (𝓝 (1/(p:ℝ)+(1-1/(p:ℝ)) * ∑ i ∈ Ioc 0 18,
        ((c i 0+c i 1)/2)*Real.log (((i:ℝ)+1)/i))) := by
  rw [mul_sum]
  apply tendsto_const_nhds.add
  apply tendsto_finsetSum
  intro i hi
  have hi' := (mem_Ioc.mp hi).1
  have hp' := hp.pos
  have co : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  have t := (((band i 1 hi' (by decide)).sub (band i p hi' hp')).const_mul (c i 1)).add
    (((band i 2 hi' (by decide)).sub (band i (p*2) hi' (by positivity))).const_mul (c i 0-c i 1))
  convert t using 1
  · funext n
    simp only [sum_filter,← Finset.sum_sub_distrib,mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have e : p*2 ∣ m ↔ p ∣ m ∧ 2 ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [e,one_dvd,if_true]
    by_cases h : p ∣ m
    · simp [h]
    by_cases g : 2 ∣ m
    · simp [h,g,show m%2=0 by omega]
      ring
    · simp [h,g,show m%2=1 by omega]
      ring
  · push_cast
    congr 1
    field_simp
    ring


lemma cover (p : ℕ) (n : ℕ) (A : Finset ℕ)
    (hA : Erdos542.IsLcmFree n A) (hmem : p ∈ A)
    (ht : ∀ a ∈ A.erase p, n < 19*a)
    (c : ℕ → ℕ → ℝ) (hn : ∀ i r, 0 ≤ c i r)
    (hc : ∀ i ∈ Ioc 0 18, ∀ r : ℕ, r < 2 →
      1 ≤ ∑ j ∈ Ioc 0 i, c (i/j) ((r*j)%2) / j) :
    ∑ a ∈ A, (1:ℝ)/a ≤ (1:ℝ)/p + ∑ i ∈ Ioc 0 18,
      ∑ m ∈ Ioc (n/(i+1)) (n/i), if p ∣ m then 0 else c i (m%2)/m := by
  let w : ℕ → ℝ := fun m => if p ∣ m then 0 else c (n/m) (m%2)/m
  let M : ℕ → Finset ℕ := fun a => (Ioc 0 (n/a)).image (a * ·)
  let B : ℕ → Finset ℕ := fun i => Ioc (n/(i+1)) (n/i)
  have prop : ∀ a ∈ A.erase p, 0 < a ∧ n/a ∈ Ioc 0 18 := by
    intro a ha
    have h := mem_Icc.mp (hA.1 (mem_erase.mp ha).2)
    have h0 : 0 < a := h.1
    have h1 := Nat.div_pos h.2 h0
    have h2 := (Nat.div_lt_iff_lt_mul h0).mpr (ht a ha)
    exact ⟨h0,mem_Ioc.mpr ⟨h1,Nat.le_of_lt_succ h2⟩⟩
  have met : ∀ a ∈ A.erase p, ∀ m ∈ M a, a ∣ m ∧ 0 < m ∧ m ≤ n := by
    intro a ha m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    obtain ⟨hj0,hj1⟩ := mem_Ioc.mp hj
    have ha0 := (prop a ha).1
    exact ⟨dvd_mul_right _ _,mul_pos ha0 hj0,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha0).mp hj1⟩
  have dis : (↑(A.erase p) : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro m hm hm'
    obtain ⟨d,h,g⟩ := met a ha m hm
    exact (hA.2 (mem_erase.mp ha).2 (mem_erase.mp hb).2 hab).not_ge
      ((Nat.le_of_dvd h (Nat.lcm_dvd d (met b hb m hm').1)).trans g)
  have pay : ∀ a ∈ A.erase p, (1:ℝ)/a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha0,hi⟩ := prop a ha
    unfold M
    rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha0 h)]
    apply le_trans (div_le_div_of_nonneg_right (hc _ hi (a%2) (by omega)) (Nat.cast_nonneg a))
    rw [Finset.sum_div]
    apply le_of_eq
    apply sum_congr rfl
    intro j hj
    have hm : a*j ∈ M a := mem_image.mpr ⟨j,hj,rfl⟩
    obtain ⟨d,h,g⟩ := met a ha _ hm
    have hnop : ¬ p ∣ a*j := fun hd =>
      (hA.2 hmem (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm).not_ge
        ((Nat.le_of_dvd h (Nat.lcm_dvd hd d)).trans g)
    have r : (a%2*j)%2 = (a*j)%2 := Nat.mod_mul_mod _ _ _
    simp only [w,if_neg hnop,r,Nat.div_div_eq_div_mul,Nat.cast_mul]
    ring
  have bin : ∀ i ∈ Ioc 0 18, ∀ m ∈ B i, n/m = i := by
    intro i hi m hm
    have hi0 := (mem_Ioc.mp hi).1
    obtain ⟨h,g⟩ := mem_Ioc.mp hm
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hi0).mp g
    · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp h
  have bd : (↑(Ioc 0 18) : Set ℕ).PairwiseDisjoint B := by
    intro i hi k hk hik
    exact disjoint_left.mpr fun m h g => hik ((bin i hi m h).symm.trans (bin k hk m g))
  have sub : (A.erase p).biUnion M ⊆ (Ioc 0 18).biUnion B := by
    intro m hm
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hm
    obtain ⟨d,h0,h1⟩ := met a ha m h
    have he := (mem_Ioc.mp (prop a ha).2).2
    have lo := Nat.div_pos h1 h0
    have up := (Nat.div_le_div_left (Nat.le_of_dvd h0 d) (prop a ha).1).trans he
    refine mem_biUnion.mpr ⟨n/m,mem_Ioc.mpr ⟨lo,up⟩,mem_Ioc.mpr ⟨?_,?_⟩⟩
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_mul_div_succ n h0)
    · rw [Nat.le_div_iff_mul_le lo,mul_comm]
      exact Nat.div_mul_le_self n m
  rw [← add_sum_erase A _ hmem]
  apply add_le_add le_rfl
  refine (sum_le_sum pay).trans ?_
  rw [← sum_biUnion dis]
  refine (sum_le_sum_of_subset_of_nonneg (f := w) sub ?_).trans ?_
  · intro m _ _
    unfold w
    split
    · exact le_rfl
    exact div_nonneg (hn _ _) (Nat.cast_nonneg _)
  rw [sum_biUnion bd]
  exact le_of_eq (sum_congr rfl fun i hi => sum_congr rfl fun m hm => by
    simp only [w,bin i hi m hm])


/-- The exceptional members are those other than p with at least 19 multiples. -/
lemma light (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → p ∈ A →
      (∑ a ∈ (A.erase p).filter (fun a => 19*a ≤ n), (1:ℝ)/a) ≤ 1/1000 →
      ∑ a ∈ A, (1:ℝ)/a ≤ 1 := by
  obtain ⟨c,hn,hc,hs⟩ := price
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp5
  have hdiv : (1:ℝ)/p ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hp'
  have bound := (mass p hp hp5 c).eventually (gt_mem_nhds
    (show 1/(p:ℝ)+(1-1/(p:ℝ))*(∑ i ∈ Ioc 0 18, ((c i 0+c i 1)/2)*Real.log (((i:ℝ)+1)/i))
      < 999/1000 by
      have h := mul_lt_mul_of_pos_left hs (by linarith : (0:ℝ) < 1-1/(p:ℝ))
      linarith))
  filter_upwards [bound] with n h
  intro A ha hpa hsmall
  let B := A.filter (fun a => ¬(a ≠ p ∧ 19*a ≤ n))
  have sub : B ⊆ A := filter_subset _ _
  have hl : Erdos542.IsLcmFree n B :=
    ⟨sub.trans ha.1,fun _ hx _ hy hne => ha.2 (sub hx) (sub hy) hne⟩
  have mem : p ∈ B := mem_filter.mpr ⟨hpa,by simp⟩
  have ht : ∀ a ∈ B.erase p, n < 19*a := by
    intro a ha'
    obtain ⟨ne,g⟩ := mem_erase.mp ha'
    exact lt_of_not_ge (fun h' => (mem_filter.mp g).2 ⟨ne,h'⟩)
  have bl : (∑ a ∈ B, (1:ℝ)/a) < 999/1000 :=
    lt_of_le_of_lt (cover p n B hl mem ht c hn hc) h
  have eq : (A.erase p).filter (fun a => 19*a ≤ n) = A.filter (fun a => a ≠ p ∧ 19*a ≤ n) := by
    ext a
    simp only [mem_filter,mem_erase]
    tauto
  rw [eq] at hsmall
  rw [← sum_filter_add_sum_filter_not A (fun a => a ≠ p ∧ 19*a ≤ n)]
  unfold B at bl
  linarith

lemma heavy (p n : ℕ) (A : Finset ℕ) (ha : Erdos542.IsLcmFree n A) (hpa : p ∈ A)
    (h : 1/1000 < ∑ a ∈ (A.erase p).filter (fun a => 19*a ≤ n), (1:ℝ)/a) : 19 < p := by
  by_contra! hle
  have e : (A.erase p).filter (fun a => 19*a ≤ n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    obtain ⟨ne,g⟩ := mem_erase.mp hx
    have ha1 := (mem_Icc.mp (ha.1 g)).1
    have hp1 := (mem_Icc.mp (ha.1 hpa)).1
    have dv : Nat.lcm p a ∣ p*a := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact (ha.2 hpa g ne.symm).not_ge ((Nat.le_of_dvd (by positivity) dv).trans
      ((Nat.mul_le_mul_right a hle).trans hs))
  rw [e,sum_empty] at h
  norm_num at h

/-- No asymptotic error is required for sufficiently large n at these primes. -/
theorem through_nineteen (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 19) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → p ∈ A →
      ∑ a ∈ A, (1:ℝ)/a ≤ 1 := by
  filter_upwards [light p hp lo] with n h
  intro A ha hm
  exact h A ha hm (le_of_not_gt (fun he => hi.not_gt (heavy p n A ha hm he)))

def H1 : Prop := ∀ p : ℕ, p.Prime → 19 < p → p ≤ 40 →
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
      1/1000 < (∑ a ∈ (A.erase p).filter (fun a => 19*a ≤ n), (1:ℝ)/a) →
      ∑ a ∈ A, (1:ℝ)/a ≤ 1 + o n

def H2 : Prop := ∀ p : ℕ, p.Prime → 40 < p →
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
      1/1000 < (∑ a ∈ (A.erase p).filter (fun a => 19*a ≤ n), (1:ℝ)/a) →
      ∑ a ∈ A, (1:ℝ)/a ≤ 1 + o n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1.H1 := by
  intro small large p hp hp5
  obtain ⟨N,hN⟩ := eventually_atTop.1 (light p hp hp5)
  have ex : ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → p ∈ A →
        1/1000 < (∑ a ∈ (A.erase p).filter (fun a => 19*a ≤ n), (1:ℝ)/a) →
        ∑ a ∈ A, (1:ℝ)/a ≤ 1 + o n := by
    by_cases h : 19 < p
    · by_cases g : p ≤ 40
      · exact small p hp h g
      exact large p hp (by omega)
    exact ⟨fun _ => 0,tendsto_const_nhds,fun n A ha hm g => (h (heavy p n A ha hm g)).elim⟩
  obtain ⟨o,ho,h⟩ := ex
  refine ⟨fun n => if N ≤ n then |o n| else ∑ a ∈ Icc 1 n, (1:ℝ)/a,?_,?_⟩
  · have t := ho.abs
    rw [abs_zero] at t
    exact t.congr' (by filter_upwards [eventually_ge_atTop N] with n hn; simp [hn])
  intro n A ha hm
  dsimp only
  by_cases hn : N ≤ n
  · rw [if_pos hn]
    rcases le_or_gt (∑ a ∈ (A.erase p).filter (fun a => 19*a ≤ n), (1:ℝ)/a) (1/1000) with hl|hg
    · exact (hN n hn A ha hm hl).trans (le_add_of_nonneg_right (abs_nonneg _))
    exact (h n A ha hm hg).trans (add_le_add le_rfl (le_abs_self _))
  rw [if_neg hn]
  exact (sum_le_sum_of_subset_of_nonneg ha.1 (fun _ _ _ => by positivity)).trans
    (le_add_of_nonneg_left (by norm_num))

end
end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R2
