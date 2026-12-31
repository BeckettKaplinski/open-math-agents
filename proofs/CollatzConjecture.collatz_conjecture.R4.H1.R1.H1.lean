import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R1
import Mathlib
open Complex renaming I → 𝓩,norm_real → 𝓭,exp → 𝓱,ofReal_tsum → 𝕔,sq_norm → 𝕮,one_re → Ā,one_im → ā,ofReal_sub → Ă,ofReal_sin → ă,ofReal_re → Ą,ofReal_one → ą,ofReal_injective → Ć,ofReal_im → ć,ofReal_cos → Ĉ,norm_ofNat → ĉ,normSq_ofNat → Ċ,normSq_apply → ċ,mul_re → Č,mul_im → č,mul_conj → Ď,exp_mul_I → ď,exp_int_mul_two_pi_mul_I → Đ,exp_add → đ,div_re → Ē,div_im → ē,add_re → Ĕ,add_im → ĕ,I_re → Ė,I_im → ė
open Filter renaming eventually_atTop → 𝕀,eventually_ge_atTop → Ķ
open Finset renaming sum_congr → 𝒢,sum_le_sum_of_subset_of_nonneg → 𝒤,Icc → 𝒥,mem_filter → 𝒩,sum_le_sum → 𝒭,mul_sum → 𝒱,mem_Ico → 𝒻,sum_nonneg → 𝒽,range → 𝓁,mem_range → 𝓇,sum_filter → 𝓈,mem_Icc → 𝓏,sum_add_distrib → 𝓐,sum_range_succ' → 𝓗,sum_mul → 𝓢,Ico → 𝓨,sum_const → 𝓼,sum_comm → 𝔂,sum_range_add_sum_Ico → 𝔃,induction_on → 𝔄,card_le_card → 𝔅,sum_eq_zero → 𝔉,sum_Ico_consecutive → 𝔊,sum_range_succ → 𝔖,sum_div → 𝔛,sum_eq_single → 𝔜,sum_filter_add_sum_filter_not → 𝔢,sum_insert → 𝔫,coe_filter → 𝔬,sum_fiberwise_of_maps_to → 𝔰,sum_empty → 𝔲,sum_union_inter → 𝕂,sum_sub_distrib → 𝕃,sum_singleton → 𝕑,single_le_sum → 𝕒,filter_subset → 𝕓,mem_biUnion → 𝕟,mem_union → 𝕬,mem_image → 𝕭,le_sup → 𝕾,univ_eq_empty → Ę,sum_range_reflect → ę,sum_range_one → Ě,sum_range_add → ě,sum_mul_sq_le_sq_mul_sq → Ĝ,sum_le_sum_of_subset → ĝ,sum_ite_eq → Ğ,sum_image → ğ,sum_finset_coe → Ġ,sum_cons → ġ,range_one → Ģ,prod_univ_sum → ģ,prod_pow_eq_pow_sum → Ĥ,prod_ite_eq' → ĥ,prod_eq_zero → Ħ,prod_empty → ħ,prod_congr → Ĩ,mem_univ → ĩ,mem_singleton → Ī,mem_insert → ī,map_singleton → Ĭ,card_univ → ĭ,card_union_le → Į,card_le_two → į,card_le_mul_card_image → İ,card_le_card_of_injOn → ı,card_filter_le → Ĳ,card_eq_sum_ones → ĳ,biUnion_insert → Ĵ,Icc_eq_empty → ĵ
open Finset.HasAntidiagonal renaming sigmaAntidiagonalEquivProd → 𝓒,mem_antidiagonal → 𝕠
open Fintype renaming mem_piFinset → 𝔚,piFinset → 𝖝,card_fin → 𝖞,card → 𝖟
open Function renaming iterate_add_apply → 𝒪,iterate_succ_apply' → 𝓂,iterate_succ_apply → 𝓫,comp_apply → 𝕇,iterate_one → 𝖚,comp → 𝖛,Injective → 𝖜
open Int renaming eq_ofNat_of_zero_le → 𝓧
open List renaming sum_cons → 𝓷,length_eq_zero_iff → 𝓹,sum_reverse → 𝓾,sum_append → 𝔘,take_take → 𝔞,reverse_reverse → 𝔡,exists_cons_of_length_eq_add_one → 𝔥,length_cons → 𝔵,cons_append → 𝔶,take_sublist → 𝕲,reverse_cons → 𝕳,getElem_ofFn → 𝕴,ofFn_eq_map → 𝕷,ext_getElem → 𝕸,take_left' → 𝕼,length_nil → 𝕽,prod_cons → 𝖀,drop_zero → 𝖁,mem_ofFn → 𝖅,map_cons → 𝖆,sum_nil → 𝖉
open Nat renaming strong_induction_on → 𝒬,eq_zero_or_pos → 𝒴,cast_sub → 𝒶,lt_floor_add_one → 𝓀,pow_le_pow_right → 𝓄,cast_zero → 𝓅,cast_nonneg → 𝓆,le_ceil → 𝓎,ceil_lt_add_one → 𝓑,sub_add_cancel → 𝓓,ceil_le → 𝓔,floor_le → 𝓚,eq_of_mul_eq_mul_left → 𝓠,mul_le_mul_left → 𝓣,le_floor_iff → 𝓦,div_add_mod → 𝓰,zero_le → 𝓲,not_even_iff_odd → 𝓳,le_floor → 𝓵,mod_eq_of_lt → 𝓶,lt_add_one_iff → 𝓸,find → 𝓻,find_spec → 𝔁,pow_le_pow_left → 𝔈,find_min → 𝔋,odd_iff → 𝔐,Coprime → 𝔑,even_pow → 𝔗,one_le_iff_ne_zero → 𝔙,mul_le_mul_right → 𝔣,mul_dvd_mul_left → 𝔤,add_sub_cancel → 𝔭,centralBinom_eq_two_mul_choose → 𝔯,mul_add_mod → 𝔹,even_or_odd → 𝔺,find_min' → 𝕄,mul_right_cancel_iff → 𝕆,pow_le_pow_iff_left → 𝕍,dvd_iff_mod_eq_zero → 𝕎,add_sub_cancel_left → 𝕏,sInf_mem → 𝕕,lt_or_ge → 𝕖,even_add → 𝕗,cast_one → 𝕘,card_Ico → 𝕙,card_Icc → 𝕚,abs_cast → 𝕛,le_mul_of_pos_left → 𝕝,div_lt_iff_lt_mul → 𝕞,pow_lt_pow_right → 𝕣,choose_succ_succ → 𝕤,add_le_add_right → 𝕥,two_dvd_ne_zero → 𝕧,pow_log_le_self → 𝕨,mul_div_cancel' → 𝕩,lt_two_pow_self → 𝕪,add_sub_cancel' → 𝕫,sub_le → 𝕯,one_le_two_pow → 𝕱,lt_succ_of_le → 𝕶,le_induction → 𝕻,find_eq_iff → 𝕿,zero_mod → 𝖋,mul_comm → 𝖌,even_mul → 𝖍,sInf_le → 𝖎,cast_lt → 𝖏,cast_le → 𝖐,mod_lt → 𝖑
open Nat.Coprime renaming pow_right → 𝖒,pow → 𝖓,coprime_dvd_left → 𝖔
open Real renaming log → 𝒜,exp → 𝒝,exp_pos → 𝒞,exp_le_exp → 𝒠,rpow_pos_of_pos → 𝒡,rpow_le_rpow_of_exponent_le → 𝒣,log_pos → 𝒦,log_le_log → 𝒧,rpow_natCast → 𝒨,exp_add → 𝒯,add_one_le_exp → 𝒰,rpow_le_rpow_of_nonpos → 𝒲,rpow_nonneg → 𝒳,exp_le_one_iff → 𝒵,rpow_def_of_pos → 𝒷,log_pow → 𝒸,rpow_le_rpow → 𝒹,rpow_neg → 𝒾,exp_log → 𝒿,rpow_add → 𝓃,rpow_mul → 𝓉,log_mul → 𝓊,log_nonneg → 𝓋,sqrt → 𝓌,norm_eq_abs → 𝓍,log_le_log_iff → 𝓖,rpow_le_one_of_one_le_of_nonpos → 𝓘,log_exp → 𝓙,exp_nat_mul → 𝓛,log_le_sub_one_of_pos → 𝓜,log_rpow → 𝓡,one_sub_inv_le_log_of_pos → 𝓥,log_two_lt_d9 → 𝓪,one_le_exp → 𝓬,exp_zero → 𝓯,exp_neg → 𝓴,mul_rpow → 𝓿,cos → 𝔀,norm_of_nonneg → 𝔆,continuous_exp → 𝔇,log_two_gt_d9 → 𝔎,rpow_one → 𝔒,tendsto_pow_mul_exp_neg_atTop_nhds_zero → 𝔓,log_div → 𝔔,tendsto_log_atTop → 𝔕,rpow_two → 𝔧,inv_rpow → 𝔨,div_rpow → 𝔩,rpow_lt_one_of_one_lt_of_neg → 𝔮,exp_mul → 𝔱,log_lt_log → 𝔸,pow_rpow_inv_natCast → 𝔿,exp_sub → 𝕈,tsum_le_of_sum_le → 𝕉,sin_sq_add_cos_sq → 𝕊,log_lt_iff_lt_exp → 𝕌,log_lt_log_iff → 𝕢,exp_one_gt_d9 → 𝕦,sqrt_le_sqrt → 𝕰,one_le_rpow → 𝕵,rpow_sub → 𝖃,one_rpow → 𝖄,sqrt_sq → 𝖇,sq_sqrt → 𝖈,sin → 𝖕,tendsto_sqrt_atTop → ľ,sqrt_pos → Ŀ,sqrt_le_left → ŀ,rpow_neg_one → Ł,rpow_lt_one → ł,rpow_logb → Ń,rpow_le_rpow_of_exponent_ge → ń,rpow_inv_natCast_pow → Ņ,rpow_intCast → ņ,pi_pos → Ň,pi_gt_three → ň,one_le_sqrt → ŉ
open Set renaming mem_ofPred_eq → 𝔳,range → 𝔷
open ZMod renaming natCast_zmod_val → 𝒺,castHom → 𝒼,natCast_eq_natCast_iff' → 𝓮,val_natCast → 𝓽,unitOfCoprime → 𝔌,castHom_apply → 𝔍,natCast_self → 𝔏,val_lt → 𝔝,inv_mul_of_unit → 𝔟,stdAddChar_coe → 𝔦,val_injective → 𝔪,cast_eq_val → 𝔴,inv_eq_of_mul_eq_one → 𝔾,natCast_eq_zero_iff → 𝕁,isUnit_iff_coprime → 𝕅,val_cast_of_lt → 𝕡,val_zero → 𝖂,val_eq_zero → ķ,stdAddChar → ĸ,natCast_eq_natCast_iff → Ĺ,mul_inv_of_unit → ĺ,isPrimitive_stdAddChar → Ļ,cast_id → ļ,card → Ľ
open _root_ renaming mul_le_mul_of_nonneg_left→Á,mul_le_mul_of_nonneg_right→Â,mul_nonneg→Ã,le_trans→Ä,div_le_div_of_nonneg_right→Å,le_max_right→Æ,le_max_left→Ç,mul_assoc→È,pow_succ→É,zpow_natCast→Ê,zero_le_one→Ë,min_le_right→Ì,min_le_left→Í,pow_dvd_pow→Î,pow_add→Ï,pow_nonneg→Ð,add_le_add→Ñ,Summable→Ò,DecidablePred→Ó,add_nonneg→Ô,div_nonneg→Õ,lt_of_lt_of_le→Ö,mul_comm→Ø,one_le_pow₀→Ù,tsum_nonneg→Ú,abs_of_nonneg→Û,le_rfl→Ü
noncomputable section


-- Parent proof proofs/CollatzConjecture.collatz_conjecture.R4.H1.lean by @jarrettbranch reused below
-- (OMA.solution renamed OMA.reusedParent); H1 is its d = 2 case on a subset.

-- Step CollatzConjecture.collatz_conjecture.R4.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R4
-- Credit: @jarrettbranch
-- Inlined: complete formalization of Tao (2019), Theorem 1.3, then the log-density corollary with f(N) = sqrt N.

section Tao_Statement
open CollatzConjecture Filter Topology
namespace À
def î (N:ℕ):ℕ:=sInf (𝔷 fun m:ℕ=>collatzStep^[m] N)
open Classical in
def ŭ (A:Set ℕ) (x:ℝ):ℝ :=
 ∑ N∈ 𝒥 1 ⌊x⌋₊,if N∈ A then (1:ℝ)/ N else 0
def Ŏ (A:Set ℕ):Prop :=
 Tendsto (fun x:ℝ=>ŭ A x/ 𝒜 x) atTop (𝓝 1)
def ó:Prop :=
  ∀ f:ℕ→ ℝ,Tendsto f atTop atTop →
    Ŏ {N:ℕ | 1≤ N∧(î N:ℝ) < f N}
end À
end Tao_Statement

section Tao_Syracuse
open CollatzConjecture
namespace À
def nu (N:ℕ):ℕ:=padicValNat 2 (3* N+1)
def æ (N:ℕ):ℕ:=(3* N+1)/2^ nu N
def ō (N:ℕ):ℕ:=sInf (𝔷 fun n:ℕ=>æ^[n] N)
def ϣ (N:ℕ):ℕ:=N/2^ padicValNat 2 N
lemma a3 (N:ℕ):3* N+1=2^ nu N* æ N :=
 (𝕩 (pow_padicValNat_dvd)).symm
lemma am (N:ℕ):Odd (æ N):=by
 rw [𝔐,← 𝕧]
 intro h
 have h1:2^(nu N+1)∣3* N+1:=by
  rw [a3 N,É]
  exact 𝔤 _ h
 exact pow_succ_padicValNat_not_dvd (by omega) h1
lemma dp {N:ℕ} (hN:Odd N):1≤ nu N:=by
 have h2:2∣3* N+1:=by
  obtain ⟨k,rfl⟩:=hN; exact ⟨3* k+2,by ring⟩
 unfold nu
 exact one_le_padicValNat_of_dvd (by omega) h2
lemma 𝒟 (N n:ℕ) (hN:Odd N):Odd (æ^[n] N):=by
 cases n with
 | zero=>simpa using hN
 | succ n=>rw [𝓂]; exact am _
lemma aW (N n:ℕ):ō N≤ æ^[n] N:=𝖎 ⟨n,rfl⟩
lemma cI (N:ℕ):∃ n,æ^[n] N= ō N := 𝕕 (s:=𝔷 fun n:ℕ=>æ^[n] N) ⟨N,0,rfl⟩
lemma aR (N m:ℕ):î N≤ collatzStep^[m] N:=𝖎 ⟨m,rfl⟩
lemma bl (N:ℕ):∃ m,collatzStep^[m] N= î N := 𝕕 (s:=𝔷 fun m:ℕ=>collatzStep^[m] N) ⟨N,0,rfl⟩
lemma cQ (N:ℕ):ō N≤ N:=aW N 0
lemma cP {t:ℕ} (ht:Odd t):collatzStep t=3* t+1:=by
 simp [collatzStep,𝓳.mpr ht]
lemma cw (u:ℕ):collatzStep (2* u)= u:=by
 simp [collatzStep]
lemma Zt (j u:ℕ):collatzStep^[j] (2^ j* u)= u:=by
 induction j generalizing u with
 | zero=>simp
 | succ j ih =>
   rw [𝓫,É,Ø (2^ j) 2,È,
      cw,ih]
lemma eY {s:ℕ} (hs:Odd s) (k:ℕ) :
   ∃ m,collatzStep^[m] s= æ^[k] s:=by
 induction k with
 | zero=>exact ⟨0,rfl⟩
 | succ k ih =>
   obtain ⟨m,hm⟩:=ih
   refine ⟨nu (æ^[k] s)+1+ m,?_⟩
   rw [𝒪,𝒪,hm,𝖚,
      cP (𝒟 s k hs),a3,
      Zt,𝓂]
lemma Zy {s:ℕ} (hs:Odd s) (m:ℕ) :
    ∃ k,collatzStep^[m] s= æ^[k] s ∨
      ∃ j,1≤ j∧ collatzStep^[m] s=2^ j* æ (æ^[k] s):=by
  induction m with
  | zero=>exact ⟨0,Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨k,h | ⟨j,hj,h⟩⟩:=ih
    · refine ⟨k,Or.inr ⟨nu (æ^[k] s),dp (𝒟 s k hs),?_⟩⟩
      rw [𝓂,h,cP (𝒟 s k hs),
       a3]
    · obtain ⟨j',rfl⟩:∃ j',j= j'+1:=⟨j-1,by omega⟩
      rw [𝓂,h,É,Ø (2^ j') 2,È,
       cw]
      rcases 𝒴 j' with rfl | qp
      · exact ⟨k+1,Or.inl (by rw [𝓂]; simp)⟩
      · exact ⟨k,Or.inr ⟨j',qp,rfl⟩⟩
lemma Zs {s:ℕ} (hs:Odd s):î s= ō s:=by
  apply le_antisymm
  · obtain ⟨k,hk⟩:=cI s
    obtain ⟨m,hm⟩:=eY hs k
    rw [← hk,← hm]; exact aR s m
  · obtain ⟨m,hm⟩:=bl s
    rw [← hm]
    obtain ⟨k,h | ⟨j,_,h⟩⟩:=Zy hs m
    · rw [h]; exact aW s k
    · rw [h]
      calc ō s≤ æ^[k+1] s:=aW s (k+1)
       _= æ (æ^[k] s):=𝓂 _ _ _
       _≤2^ j* æ (æ^[k] s):=𝕝 _ (by positivity)
lemma f7 {M:ℕ} (a:ℕ):î (2^ a* M)= î M:=by
  apply le_antisymm
  · obtain ⟨m,hm⟩:=bl M
    rw [← hm]
    calc î (2^ a* M)≤ collatzStep^[m+ a] (2^ a* M):=aR _ _
      _= collatzStep^[m] M:=by rw [𝒪,Zt]
  · obtain ⟨m,hm⟩:=bl (2^ a* M)
    rw [← hm]
    rcases lt_or_ge m a with h | h
    · obtain ⟨d,rfl⟩:∃ d,a= m+ d:=⟨a- m,by omega⟩
      have:collatzStep^[m] (2^(m+ d)* M)=2^ d* M:=by
       rw [Ï,È,Zt]
      rw [this]
      calc î M≤ M:=aR M 0
       _≤2^ d* M:=𝕝 _ (by positivity)
    · obtain ⟨d,rfl⟩:∃ d,m= d+ a:=⟨m- a,by omega⟩
      rw [𝒪,Zt]
      exact aR _ _
lemma dv {N:ℕ} (hN:N≠0) :
  N=2^ padicValNat 2 N* ϣ N∧ Odd (ϣ N):=by
 have hd:2^ padicValNat 2 N∣ N:=pow_padicValNat_dvd
 have hN':N=2^ padicValNat 2 N* ϣ N:=(𝕩 hd).symm
 refine ⟨hN',?_⟩
 rw [𝔐,← 𝕧]
 intro h
 have h1:2^(padicValNat 2 N+1)∣ N:=by
  have h3:2^(padicValNat 2 N+1)∣2^ padicValNat 2 N* ϣ N:=by
      rw [É]; exact 𝔤 _ h
  rwa [← hN'] at h3
 exact pow_succ_padicValNat_not_dvd hN h1
lemma Zp {N:ℕ} (hN:N≠0):î N= ō (ϣ N):=by
 obtain ⟨h1,h2⟩:=dv hN
 conv_lhs=>rw [h1]
 rw [f7,Zs h2]
end À
end Tao_Syracuse

section Tao_Main
open CollatzConjecture Filter Topology
namespace À
def eB:Prop :=
  ∃ K c:ℝ,0 < c∧∀ N₀:ℝ,2≤ N₀→∀ x:ℝ,1≤ x →
    ∑ M∈(𝒥 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (ō M:ℝ)),(1:ℝ)/ M
      ≤ K* 𝒜 N₀^(-c)*(1+ 𝒜 x)
lemma Zj {ι α:Type*} [DecidableEq α] (s:Finset ι) (t:ι→ Finset α)
   (g:α→ ℝ) (hg:∀ a,0≤ g a) :
   ∑ a∈ s.biUnion t,g a≤∑ i∈ s,∑ a∈ t i,g a:=by
 classical
 induction s using 𝔄 with
 | empty=>simp
 | insert i s hi ih =>
   rw [Ĵ,𝔫 hi]
   have h:=𝕂 (s₁:=t i) (s₂:=s.biUnion t) (f:=g)
   have h0:0≤∑ a∈ t i∩ s.biUnion t,g a:=𝒽 fun a _=>hg a
   linarith
lemma ö {x:ℝ} (hx:1≤ x) :
  𝒜 x≤∑ N∈ 𝒥 1 ⌊x⌋₊,(1:ℝ)/ N ∧
      ∑ N∈ 𝒥 1 ⌊x⌋₊,(1:ℝ)/ N≤1+ 𝒜 x:=by
 have hH:∑ N∈ 𝒥 1 ⌊x⌋₊,(1:ℝ)/ N=(harmonic ⌊x⌋₊:ℝ):=by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]; simp [one_div]
 have hfl:(1:ℝ)≤⌊x⌋₊:=by
  have:1≤⌊x⌋₊:=Nat.one_le_floor_iff _ |>.mpr hx
  exact_mod_cast this
 rw [hH]
 constructor
 · calc 𝒜 x≤ 𝒜 ((⌊x⌋₊:ℝ)+1) := 𝒧 (by linarith) (𝓀 x).le
      _≤ harmonic ⌊x⌋₊:=by exact_mod_cast log_add_one_le_harmonic ⌊x⌋₊
 · calc (harmonic ⌊x⌋₊:ℝ)≤1+ 𝒜 ⌊x⌋₊:=harmonic_le_one_add_log _
      _ ≤ 1 + 𝒜 x := by
          gcongr; exact 𝓚 (by linarith)
lemma eM (N₀ x:ℝ) (B:ℝ)
    (hB : ∑ M ∈ (𝒥 1 ⌊x⌋₊).filter (fun M => Odd M ∧ N₀ < (ō M : ℝ)),
      (1:ℝ)/ M≤ B) :
    ∑ N∈(𝒥 1 ⌊x⌋₊).filter (fun N=>N₀ < (î N:ℝ)),(1:ℝ)/ N≤2* B:=by
  set S:=(𝒥 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (ō M:ℝ))
  have q5:0≤∑ M∈ S,(1:ℝ)/ M:=𝒽 fun _ _=>by positivity
  have q8 : (𝒥 1 ⌊x⌋₊).filter (fun N => N₀ < (î N : ℝ)) ⊆
      (𝓁 (⌊x⌋₊+1)).biUnion (fun a=>S.image (fun M:ℕ=>(2^ a* M:ℕ))):=by
    intro N hN
    simp only [𝒩,𝓏] at hN
    obtain ⟨⟨h1,h2⟩,h3⟩:=hN
    have hN0:N≠0:=by omega
    obtain ⟨qgq,qa3⟩:=dv hN0
    have qh:ϣ N≤ N:=Nat.div_le_self _ _
    have qd:0 < ϣ N:=qa3.pos
    have ha:padicValNat 2 N < ⌊x⌋₊+1:=by
      have:2^ padicValNat 2 N≤ N:=Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have:=(𝕪 (n:=padicValNat 2 N))
      omega
    simp only [𝕟,𝓇,𝕭]
    refine ⟨padicValNat 2 N,ha,ϣ N,?_,qgq.symm⟩
    simp only [S,𝒩,𝓏]
    refine ⟨⟨qd,qh.trans h2⟩,qa3,?_⟩
    rwa [← Zp hN0]
  calc ∑ N ∈ (𝒥 1 ⌊x⌋₊).filter (fun N => N₀ < (î N : ℝ)), (1 : ℝ) / N
      ≤ ∑ N ∈ (𝓁 (⌊x⌋₊ + 1)).biUnion (fun a => S.image (fun M : ℕ => (2 ^ a * M : ℕ))),
          (1:ℝ)/ N := 𝒤 q8 fun _ _ _=>by positivity
    _ ≤ ∑ a ∈ 𝓁 (⌊x⌋₊ + 1), ∑ N ∈ S.image (fun M : ℕ => (2 ^ a * M : ℕ)), (1 : ℝ) / N :=
        Zj _ _ _ fun _=>by positivity
    _ = ∑ a ∈ 𝓁 (⌊x⌋₊ + 1), (1 / 2 : ℝ) ^ a * ∑ M ∈ S, (1 : ℝ) / M := by
        refine 𝒢 rfl fun a _=>?_
        rw [ğ (fun M _ M' _ h => by
          simpa using (𝓠 (by positivity) h)),𝒱]
        refine 𝒢 rfl fun M _=>?_
        push_cast; simp [div_eq_mul_inv,inv_pow,Ø]
    _ = (∑ a∈ 𝓁 (⌊x⌋₊+1),(1/2:ℝ)^ a)*∑ M∈ S,(1:ℝ)/ M :=
        (𝓢 _ _ _).symm
    _ ≤ 2 * B := by
        have:=sum_geometric_two_le (⌊x⌋₊+1)
        have hgeo0:0≤∑ a∈ 𝓁 (⌊x⌋₊+1),(1/2:ℝ)^ a := 𝒽 fun _ _=>by positivity
        nlinarith
lemma fe (h : eB) : ó := by
  classical
  obtain ⟨K,c,hc,hK⟩:=h
  intro f hf
  unfold Ŏ
  set H:ℝ→ ℝ:=fun x=>∑ N∈ 𝒥 1 ⌊x⌋₊,(1:ℝ)/ N
  set bad : ℝ → ℝ := fun x =>
    ∑ N∈(𝒥 1 ⌊x⌋₊).filter (fun N=>¬ ((î N:ℝ) < f N)),(1:ℝ)/ N
  have qac : ∀ x : ℝ,
      ŭ {N:ℕ | 1≤ N∧(î N:ℝ) < f N} x= H x- bad x:=by
    intro x
    simp only [H,bad,ŭ]
    rw [eq_sub_iff_add_eq, ← 𝔢 (𝒥 1 ⌊x⌋₊)
      (fun N=>(î N:ℝ) < f N) (fun N:ℕ=>(1:ℝ)/ N)]
    congr 1
    rw [𝓈]
    refine 𝒢 rfl fun N hN=>?_
    have h1:1≤ N:=(𝓏.mp hN).1
    by_cases h:(î N:ℝ) < f N <;> simp [h,h1]
  simp_rw [qac,sub_div]
  have qm:Tendsto 𝒜 atTop atTop:=𝔕
  have hH : Tendsto (fun x => H x / 𝒜 x) atTop (𝓝 1) := by
    have ä : Tendsto (fun x => 1 + 1 / 𝒜 x) atTop (𝓝 1) := by
      have:Tendsto (fun x=>1/ 𝒜 x) atTop (𝓝 0):=by
        exact qm.inv_tendsto_atTop.congr fun x=>by simp [one_div]
      simpa using this.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ä ?_ ?_
    · filter_upwards [eventually_ge_atTop (𝒝 1)] with x hx
      have hx1:1≤ x:=Ä (by linarith [𝒰 (1:ℝ)]) hx
      have hl:1≤ 𝒜 x:=by
        rw [← 𝓙 1]; exact 𝒧 (𝒞 1) hx
      simp only [H]
      rw [le_div_iff₀ (by linarith)]
      simpa using (ö hx1).1
    · filter_upwards [eventually_ge_atTop (𝒝 1)] with x hx
      have hx1:1≤ x:=Ä (by linarith [𝒰 (1:ℝ)]) hx
      have hl:1≤ 𝒜 x:=by
        rw [← 𝓙 1]; exact 𝒧 (𝒞 1) hx
      simp only [H]
      rw [div_le_iff₀ (by linarith),add_mul,one_div,inv_mul_cancel₀ (by linarith)]
      linarith [(ö hx1).2]
  have qo4 : Tendsto (fun x=>bad x/ 𝒜 x) atTop (𝓝 0):=by
    rw [tendsto_order]
    refine ⟨fun a ha=>?_,fun ε hε=>?_⟩
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      have:0≤ bad x:=𝒽 fun _ _=>by positivity
      exact Ö ha (Õ this (𝓋 hx))
    ·
      have qgq:Tendsto (fun N₀:ℝ=>𝒜 N₀^(-c)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hc).comp qm
      obtain ⟨N₀,qpw,hN₀⟩:=((eventually_ge_atTop (2:ℝ)).and
        (qgq.eventually (gt_mem_nhds (show (0:ℝ) < ε/(8*(|K| + 1)) by positivity)))).exists
      obtain ⟨M₁,hM₁⟩:=eventually_atTop.mp (hf.eventually (eventually_gt_atTop N₀))
      set δ:ℝ:=𝒜 N₀^(-c)
      have hδ0:0≤ δ:=𝒳 (𝓋 (by linarith)) _
      have hKδ : 2 * (K * δ) ≤ ε / 4 := by
        have h1:K* δ ≤ |K| * δ:=Â (le_abs_self K) hδ0
        have h2:(|K| + 1)* δ≤ ε/8:=by
          rw [lt_div_iff₀ (by positivity)] at hN₀; nlinarith [abs_nonneg K]
        nlinarith [abs_nonneg K]
      have qdq : ∀ x : ℝ, 1 ≤ x → bad x ≤ M₁ + 2 * (K * δ * (1 + 𝒜 x)) := by
        intro x hx
        have q8 : (𝒥 1 ⌊x⌋₊).filter (fun N => ¬ ((î N : ℝ) < f N)) ⊆
            𝒥 1 M₁∪(𝒥 1 ⌊x⌋₊).filter (fun N=>N₀ < (î N:ℝ)):=by
          intro N hN
          simp only [𝒩,𝓏,not_lt] at hN
          simp only [𝕬,𝓏,𝒩]
          by_cases hNM:N≤ M₁
          · exact Or.inl ⟨hN.1.1,hNM⟩
          · exact Or.inr ⟨hN.1,Ö (hM₁ N (by omega)) hN.2⟩
        calc bad x ≤ ∑ N ∈ 𝒥 1 M₁ ∪
              (𝒥 1 ⌊x⌋₊).filter (fun N=>N₀ < (î N:ℝ)),(1:ℝ)/ N := 𝒤 q8 fun _ _ _=>by positivity
          _ ≤ ∑ N ∈ 𝒥 1 M₁, (1 : ℝ) / N +
              ∑ N∈(𝒥 1 ⌊x⌋₊).filter (fun N=>N₀ < (î N:ℝ)),(1:ℝ)/ N:=by
              have:=𝕂 (s₁:=𝒥 1 M₁)
                (s₂:=(𝒥 1 ⌊x⌋₊).filter (fun N=>N₀ < (î N:ℝ)))
                (f:=fun N:ℕ=>(1:ℝ)/ N)
              have h0 : 0 ≤ ∑ N ∈ 𝒥 1 M₁ ∩
                  (𝒥 1 ⌊x⌋₊).filter (fun N=>N₀ < (î N:ℝ)),(1:ℝ)/ N := 𝒽 fun _ _=>by positivity
              linarith
          _ ≤ M₁ + 2 * (K * δ * (1 + 𝒜 x)) := by
              gcongr
              · calc ∑ N ∈ 𝒥 1 M₁, (1 : ℝ) / N ≤ ∑ N ∈ 𝒥 1 M₁, (1 : ℝ) := 𝒭 fun N hN=>by
                      have:(1:ℝ)≤ N:=by exact_mod_cast (𝓏.mp hN).1
                      rw [div_le_one (by linarith)]; exact this
                  _= M₁:=by simp
              · exact eM N₀ x _ (hK N₀ qpw x hx)
      have hl1:Tendsto (fun x=>((M₁:ℝ)+2*(K* δ))/ 𝒜 x) atTop (𝓝 0) :=
        qm.const_div_atTop _ |>.congr fun _=>rfl
      filter_upwards [eventually_ge_atTop (𝒝 1),
        hl1.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with x hx hx2
      have hx1:1≤ x:=Ä (by linarith [𝒰 (1:ℝ)]) hx
      have hl:1≤ 𝒜 x:=by
        rw [← 𝓙 1]; exact 𝒧 (𝒞 1) hx
      have hb:=qdq x hx1
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ (by linarith)] at hx2
      nlinarith
  simpa using hH.sub qo4
end À
end Tao_Main

section Tao_FirstPassage
open Filter Topology
namespace À
def Ý:ℝ:=1.001
lemma 𝓞:1 < Ý:=by norm_num [Ý]
lemma Ϟ:0 < Ý:=by norm_num [Ý]
def Ő (x:ℝ) (N:ℕ):Prop:=∃ n,(æ^[n] N:ℝ)≤ x
open Classical in
def ü (x:ℝ) (N:ℕ):ℕ :=
 if h:Ő x N then æ^[𝓻 h] N else 1
def á (y:ℝ):Finset ℕ :=
 (𝒥 ⌈y⌉₊ ⌊y^ Ý⌋₊).filter Odd
open Classical in
def ê (R:Finset ℕ) (P:ℕ→ Prop):ℝ :=
 (∑ N∈ R,if P N then (1:ℝ)/ N else 0)/∑ N∈ R,(1:ℝ)/ N
section ê
variable (R:Finset ℕ)
lemma aj:0≤∑ N∈ R,(1:ℝ)/ N:=𝒽 fun _ _=>by positivity
open Classical in
lemma dW (P:ℕ→ Prop):0≤∑ N∈ R,if P N then (1:ℝ)/ N else 0 := 𝒽 fun _ _=>by split_ifs <;> positivity
open Classical in
lemma eD (P:ℕ→ Prop) :
  (∑ N∈ R,if P N then (1:ℝ)/ N else 0)≤∑ N∈ R,(1:ℝ)/ N := 𝒭 fun _ _=>by split_ifs <;> first | exact Ü | positivity
lemma fV (P:ℕ→ Prop):0≤ ê R P :=
 Õ (dW R P) (aj R)
lemma gd (P:ℕ→ Prop):ê R P≤1:=by
 classical
 unfold ê
 rcases (aj R).eq_or_lt with h | h
 · rw [← h]; simp
 · rw [div_le_one h]; exact eD R P
lemma 𝔠 {P Q:ℕ→ Prop} (h:∀ N∈ R,P N→ Q N):ê R P≤ ê R Q:=by
 classical
 unfold ê
 refine Å (𝒭 fun N hN=>?_) (aj R)
 by_cases hP:P N
 · simp [hP,h N hN hP]
 · simp only [hP,if_false]; split_ifs <;> positivity
lemma fS (P Q:ℕ→ Prop) :
  ê R P≤ ê R (fun N=>P N∧ Q N)+ ê R (fun N=>¬ Q N):=by
 classical
 unfold ê
 rw [← add_div,← 𝓐]
 refine Å (𝒭 fun N _=>?_) (aj R)
 by_cases hP:P N <;> by_cases hQ:Q N <;> simp [hP,hQ]
lemma cV (P:ℕ→ Prop) (h:∑ N∈ R,(1:ℝ)/ N≠0) :
  ê R P+ ê R (fun N=>¬ P N)=1:=by
 classical
 unfold ê
 rw [← add_div,← 𝓐,div_eq_one_iff_eq h]
 refine 𝒢 rfl fun N _=>?_
 by_cases hP:P N <;> simp [hP]
lemma fm (P:ℕ→ Prop) :
  ê R P+ ê R (fun N=>¬ P N)≤1:=by
 by_cases h:∑ N∈ R,(1:ℝ)/ N=0
 · unfold ê; rw [h]; simp
 · rw [cV R P h]
open Classical in
lemma ex (P:ℕ→ Prop) :
   (∑ N∈ R,if P N then (1:ℝ)/ N else 0)= ê R P*∑ N∈ R,(1:ℝ)/ N:=by
 by_cases h:∑ N∈ R,(1:ℝ)/ N=0
 · rw [h,mul_zero]
   exact le_antisymm (h ▸ eD R P) (dW R P)
 · unfold ê
   rw [div_mul_cancel₀ _ h]
end ê
lemma Zk (M k:ℕ):ō M≤ ō (æ^[k] M):=by
 obtain ⟨n,hn⟩:=cI (æ^[k] M)
 rw [← hn,← 𝒪]
 exact aW _ _
lemma ak {x:ℝ} {N:ℕ} (h:Ő x N) :
  ∃ T,ü x N= æ^[T] N∧(æ^[T] N:ℝ)≤ x∧∀ n < T,x < æ^[n] N:=by
 classical
 refine ⟨𝓻 h,by simp [ü,h],𝔁 h,fun n hn=>?_⟩
 exact lt_of_not_ge (𝔋 h hn)
lemma jY {x:ℝ} {N:ℕ} (h:Ő x N):(ü x N:ℝ)≤ x:=by
 obtain ⟨T,h1,h2, -⟩:=ak h
 rw [h1]; exact h2
lemma eU {x:ℝ} {N:ℕ} (h:Ő x N) :
  ō N≤ ō (ü x N):=by
 obtain ⟨T,h1, -, -⟩:=ak h
 rw [h1]; exact Zk N T
lemma iM {x x':ℝ} (hxx:x≤ x') {N:ℕ} (h:Ő x N) :
  Ő x' N∧ ō (ü x' N)≤ ō (ü x N):=by
 obtain ⟨T,h1,h2, -⟩:=ak h
 have h':Ő x' N:=⟨T,h2.trans hxx⟩
 refine ⟨h',?_⟩
 obtain ⟨T',h1', -,h3'⟩:=ak h'
 have hT:T'≤ T:=by
  by_contra hc
  have:=h3' T (by omega)
  linarith
 rw [h1,h1']
 obtain ⟨d,rfl⟩:∃ d,T= d+ T':=⟨T- T',by omega⟩
 rw [𝒪]
 exact Zk _ _
end À
end Tao_FirstPassage

section Tao_Reduction3
open Filter Topology
namespace À
def ez:Prop :=
  ∃ c C x₀:ℝ,0 < c∧∀ x:ℝ,x₀≤ x →
    ê (á (x^ Ý)) (fun N=>¬ Ő x N)≤ C* x^(-c) ∧
    ê (á (x^(Ý^2))) (fun N=>¬ Ő x N)≤ C* x^(-c) ∧
    ∀ E:Set ℕ,|ê (á (x^ Ý)) (fun N=>ü x N∈ E) -
      ê (á (x^(Ý^2))) (fun N=>ü x N∈ E)| ≤ C* 𝒜 x^(-c)
def ϋ (w x:ℝ):ℝ :=
 ê (á (x^ Ý)) (fun N=>Ő x N∧(ō (ü x N):ℝ)≤ w)
lemma fN {x:ℝ} (hx:0≤ x):(x^ Ý)^ Ý= x^(Ý^2):=by
 rw [← 𝓉 hx,sq]
lemma ax {x:ℝ} (hx:1≤ x):x≤ x^ Ý:=by
 simpa using 𝒣 hx 𝓞.le
lemma gR {c C x:ℝ} (hx:1≤ x) (w:ℝ)
  (h2:ê (á (x^(Ý^2))) (fun N=>¬ Ő x N)≤ C* x^(-c))
  (h3:∀ E:Set ℕ,|ê (á (x^ Ý)) (fun N=>ü x N∈ E) -
      ê (á (x^(Ý^2))) (fun N=>ü x N∈ E)| ≤ C* 𝒜 x^(-c)) :
  ϋ w x-(C* 𝒜 x^(-c)+ C* x^(-c))≤ ϋ w (x^ Ý):=by
 set E:Set ℕ:={M | (ō M:ℝ)≤ w} with hEdef
 have hE:=(abs_le.mp (h3 E)).2
 have qp6:x≤ x^ Ý:=ax hx
 have ha:ϋ w x≤ ê (á (x^ Ý)) (fun N=>ü x N∈ E) :=
  𝔠 _ fun N _ h=>h.2
 have hb:=fS (á (x^(Ý^2))) (fun N=>ü x N∈ E) (Ő x)
 have hc:ê (á (x^(Ý^2))) (fun N=>ü x N∈ E∧ Ő x N) ≤
      ϋ w (x^ Ý):=by
  unfold ϋ
  rw [fN (by linarith)]
  refine 𝔠 _ fun N _ h=>?_
  obtain ⟨hp,hm⟩:=iM qp6 h.2
  refine ⟨hp,Ä ?_ h.1⟩
  exact_mod_cast hm
 linarith
lemma gP {w x:ℝ} (hxw:x≤ w)
  (qs:∑ N∈ á (x^ Ý),(1:ℝ)/ N≠0) :
  1- ê (á (x^ Ý)) (fun N=>¬ Ő x N)≤ ϋ w x:=by
 have h1:=cV (á (x^ Ý)) (Ő x) qs
 have h2:ê (á (x^ Ý)) (Ő x)≤ ϋ w x:=by
  refine 𝔠 _ fun N _ h=>⟨h,?_⟩
  have:=jY h
  have h':(ō (ü x N):ℝ)≤ ü x N:=by exact_mod_cast cQ _
  linarith
 linarith
lemma cq {x:ℝ} (hx:0≤ x) (j:ℕ) :
  x^(Ý^(j+1))=(x^(Ý^ j))^ Ý:=by
 rw [← 𝓉 hx,É]
lemma cC {x:ℝ} (hx:1≤ x) (j:ℕ):x≤ x^(Ý^ j):=by
 simpa using 𝒣 hx (Ù 𝓞.le)
lemma gr {c C x₀ x:ℝ} (qu:x₀≤ x) (hx:1≤ x) (w:ℝ)
    (hyp : ∀ y : ℝ, x₀ ≤ y →
      ê (á (y^(Ý^2))) (fun N=>¬ Ő y N)≤ C* y^(-c) ∧
      ∀ E : Set ℕ, |ê (á (y ^ Ý)) (fun N => ü y N ∈ E) -
        ê (á (y ^ (Ý ^ 2))) (fun N => ü y N ∈ E)| ≤
          C* 𝒜 y^(-c))
    (J:ℕ) :
    ϋ w x - ∑ j ∈ 𝓁 J,
      (C* 𝒜 (x^(Ý^ j))^(-c)+ C*(x^(Ý^ j))^(-c)) ≤
      ϋ w (x^(Ý^ J)):=by
  induction J with
  | zero=>simp
  | succ J ih =>
    rw [𝔖,cq (by linarith)]
    have hy:x≤ x^(Ý^ J):=cC hx J
    obtain ⟨h2,h3⟩:=hyp _ (qu.trans hy)
    have:=gR (hx.trans hy) w h2 h3
    linarith
lemma Zl {y c:ℝ} (hy:1 < y) (hc:0≤ c) :
  y^(-c)≤ 𝒜 y^(-c):=by
 have hl:0 < 𝒜 y:=𝒦 hy
 have hl2:𝒜 y≤ y:=by linarith [𝓜 (by linarith:0 < y)]
 exact 𝒲 hl hl2 (by linarith)
lemma eS {x c:ℝ} (hx:1 < x) (j:ℕ) :
  𝒜 (x^(Ý^ j))^(-c)=(Ý^(-c))^ j* 𝒜 x^(-c):=by
 have hl:0 < 𝒜 x:=𝒦 hx
 rw [𝓡 (by linarith),𝓿 (Ð Ϟ.le j) hl.le]
 congr 1
 rw [← 𝒨 Ý j,← 𝓉 Ϟ.le,Ø, 𝓉 Ϟ.le,𝒨]
lemma ix {c C x:ℝ} (hc:0 < c) (hC:0≤ C) (hx:1 < x) (J:ℕ) :
    ∑ j ∈ 𝓁 J,
      (C* 𝒜 (x^(Ý^ j))^(-c)+ C*(x^(Ý^ j))^(-c)) ≤
      2* C/(1- Ý^(-c))* 𝒜 x^(-c):=by
  set r:=Ý^(-c) with hr
  have hr1:r < 1:=𝔮 𝓞 (by linarith)
  have hr0:0≤ r:=𝒳 Ϟ.le _
  have hL:0≤ 𝒜 x^(-c):=𝒳 (𝒦 hx).le _
  have qj : ∀ j ∈ 𝓁 J,
      C * 𝒜 (x ^ (Ý ^ j)) ^ (-c) + C * (x ^ (Ý ^ j)) ^ (-c) ≤
        2* C* 𝒜 x^(-c)* r^ j:=by
    intro j _
    have hy:1 < x^(Ý^ j) :=
      Ö hx (cC hx.le j)
    have h1:=Zl hy hc.le
    rw [eS hx] at h1 ⊢
    have:C*(x^(Ý^ j))^(-c)≤ C*(r^ j* 𝒜 x^(-c)) :=
      Á h1 hC
    nlinarith
  calc _ ≤ ∑ j ∈ 𝓁 J, 2 * C * 𝒜 x ^ (-c) * r ^ j := 𝒭 qj
    _=2* C* 𝒜 x^(-c)*∑ j∈ 𝓁 J,r^ j:=by rw [𝒱]
    _ ≤ 2 * C * 𝒜 x ^ (-c) * (1 / (1 - r)) := by
        gcongr
        rw [geom_sum_eq hr1.ne]
        have e:(r^ J-1)/(r-1)=(1- r^ J)/(1- r):=by
          rw [← neg_sub,← neg_sub 1 r,neg_div_neg_eq]
        rw [e]
        have:0≤ r^ J:=Ð hr0 J
        exact Å (by linarith) (by linarith)
    _=2* C/(1- r)* 𝒜 x^(-c):=by ring
lemma gm {a b:ℕ} (ha:1≤ a) (hab:a≤ b) :
  ∑ N∈ 𝒥 a b,(1:ℝ)/ N≤1+ 𝒜 b- 𝒜 a:=by
 have qh3:=𝔊 (fun N:ℕ=>(1:ℝ)/ N) ha (Nat.le_succ_of_le hab)
 have e1:𝓨 1 (b+1)= 𝒥 1 b:=rfl
 have e2:𝓨 a (b+1)= 𝒥 a b:=rfl
 obtain ⟨a',rfl⟩:∃ a',a= a'+1:=⟨a-1,by omega⟩
 have e3:𝓨 1 (a'+1)= 𝒥 1 a':=rfl
 rw [e1,e2,e3] at qh3
 have hH:∀ n:ℕ,∑ N∈ 𝒥 1 n,(1:ℝ)/(N:ℝ)=(harmonic n:ℝ):=by
  intro n; rw [harmonic_eq_sum_Icc,Rat.cast_sum]; simp [one_div]
 rw [hH,hH] at qh3
 have h1:=harmonic_le_one_add_log b
 have h2:=log_add_one_le_harmonic a'
 push_cast at h2 ⊢
 linarith
lemma f9 {z:ℝ} (hz:1≤ z) :
   ∑ N∈ á z,(1:ℝ)/ N≤1+(Ý-1)* 𝒜 z:=by
 have hlz:0≤ 𝒜 z:=𝓋 hz
 have hα:=𝓞
 have q8:∑ N∈ á z,(1:ℝ)/ N≤∑ N∈ 𝒥 ⌈z⌉₊ ⌊z^ Ý⌋₊,(1:ℝ)/ N := 𝒤 (𝕓 _ _) fun _ _ _=>by positivity
 refine q8.trans ?_
 rcases le_or_gt ⌈z⌉₊ ⌊z^ Ý⌋₊ with hab | hab
 · have ha:1≤⌈z⌉₊:=𝔙.mpr (by
      intro h; have:=𝓎 z; rw [h] at this; push_cast at this; linarith)
   refine (gm ha hab).trans ?_
   have hb1:(1:ℝ)≤⌊z^ Ý⌋₊:=by exact_mod_cast ha.trans hab
   have h1:𝒜 ⌊z^ Ý⌋₊≤ Ý* 𝒜 z:=by
      rw [← 𝓡 (by linarith)]
      exact 𝒧 (by linarith) (𝓚 (by positivity))
   have h2:𝒜 z≤ 𝒜 ⌈z⌉₊:=𝒧 (by linarith) (𝓎 z)
   nlinarith
 · rw [ĵ (by omega),𝔲]
   nlinarith
lemma eW (R:Finset ℕ) (P:ℕ→ Prop) [Ó P] :
  ∑ N∈ R.filter P,(1:ℝ)/ N= ê R P*∑ N∈ R,(1:ℝ)/ N:=by
 classical
 rw [← ex,𝓈]
 refine 𝒢 rfl fun N _=>?_
 by_cases h:P N <;> simp [h]
lemma k4:Ý=1+((1000:ℕ):ℝ)⁻¹:=by norm_num [Ý]
lemma f5 {z:ℝ} (hz:2^1000≤ z) :
  0 < ∑ N∈ á z,(1:ℝ)/ N:=by
 have hz0:0 < z:=Ö (by positivity) hz
 have h2:2≤ z^(((1000:ℕ):ℝ)⁻¹):=by
  have:=𝒹 (by positivity) hz (by positivity:(0:ℝ)≤((1000:ℕ):ℝ)⁻¹)
  rwa [show ((2:ℝ)^1000)=(2:ℝ)^(1000:ℕ) from rfl, 𝔿 (by norm_num) (by norm_num)] at this
 have hza:z+2≤ z^ Ý:=by
  rw [k4,𝓃 hz0,𝔒]
  have:(2:ℝ)≤ z:=Ä (le_self_pow₀ (by norm_num:(1:ℝ)≤2) (by norm_num)) hz
  have h3:=Á h2 hz0.le
  have h4:z+2≤ z*2:=by linarith only [this]
  exact Ä h4 h3
 set m:=⌈z⌉₊
 have hm1:(m:ℝ) < z+1:=𝓑 hz0.le
 obtain ⟨M,hMm,qom,qc7⟩:∃ M,m≤ M∧ M≤ m+1∧ Odd M:=by
  rcases 𝔺 m with h | h
  · exact ⟨m+1,by omega,Ü,h.add_one⟩
  · exact ⟨m,Ü,by omega,h⟩
 have qlx:M∈ á z:=by
  simp only [á,𝒩,𝓏]
  refine ⟨⟨hMm,𝓵 ?_⟩,qc7⟩
  have:(M:ℝ)≤ m+1:=by exact_mod_cast qom
  linarith
 have qex:(0:ℝ) < 1/ M:=by
  have:(0:ℝ) < M:=by exact_mod_cast qc7.pos
  positivity
 exact Ö qex
  (𝕒 (f:=fun N:ℕ=>(1:ℝ)/ N) (fun _ _=>by positivity) qlx)
lemma fp (T:Finset ℕ) {l L:ℝ} (hl:0 < l) (hL:0≤ L)
    (hT:∀ k∈ T,Ý^ k* l≤ L) :
    (Ý-1)*∑ k∈ T,Ý^ k* l≤ Ý* L:=by
  have hα:=𝓞
  rcases T.eq_empty_or_nonempty with h | h
  · subst h; simp; positivity
  · set m := T.max' h
    have q8:T⊆ 𝓁 (m+1):=fun k hk =>
      𝓇.mpr (𝕶 (T.le_max' k hk))
    have h1 : ∑ k ∈ T, Ý ^ k * l ≤ ∑ k ∈ 𝓁 (m + 1), Ý ^ k * l := 𝒤 q8 fun k _ _=>by
        have:=Ð Ϟ.le k; positivity
    have h2 : (Ý - 1) * ∑ k ∈ 𝓁 (m + 1), Ý ^ k * l =
        (Ý^(m+1)-1)* l:=by
      rw [← 𝓢,geom_sum_eq hα.ne']
      field_simp [show Ý-1≠0 by linarith]
    have h3:Ý^ m* l≤ L:=hT m (T.max'_mem h)
    have h4:0≤ Ý^ m:=Ð Ϟ.le m
    calc (Ý-1)*∑ k∈ T,Ý^ k* l
        ≤ (Ý-1)*∑ k∈ 𝓁 (m+1),Ý^ k* l :=
          Á h1 (by linarith)
      _=(Ý^(m+1)-1)* l:=h2
      _≤ Ý*(Ý^ m* l):=by rw [É]; nlinarith
      _≤ Ý* L:=Á h3 Ϟ.le
lemma fO (h:ez):eB:=by
  obtain ⟨c,C₀,x₀,hc,hyp0⟩:=h
  set C := |C₀| with hCdef
  have hC:0≤ C:=abs_nonneg _
  have hα:=𝓞
  have hα0:=Ϟ
  have hyp : ∀ x : ℝ, x₀ ≤ x → 1 ≤ x →
      ê (á (x^ Ý)) (fun N=>¬ Ő x N)≤ C* x^(-c) ∧
      ê (á (x^(Ý^2))) (fun N=>¬ Ő x N)≤ C* x^(-c) ∧
      ∀ E : Set ℕ, |ê (á (x ^ Ý)) (fun N => ü x N ∈ E) -
        ê (á (x ^ (Ý ^ 2))) (fun N => ü x N ∈ E)| ≤
          C* 𝒜 x^(-c):=by
    intro x hx hx1
    obtain ⟨h1,h2,h3⟩:=hyp0 x hx
    have hx':∀ t:ℝ,0≤ t→ C₀* t≤ C* t:=fun t ht =>
      Â (le_abs_self C₀) ht
    refine ⟨h1.trans (hx' _ (𝒳 (by linarith) _)),
      h2.trans (hx' _ (𝒳 (by linarith) _)),fun E=>?_⟩
    exact (h3 E).trans (hx' _ (𝒳 (𝓋 hx1) _))
  set x₁:=max x₀ 2 with hx₁
  set X₁:=max (x₁^ Ý) (max (2^1000) (𝒝 1)) with hX₁
  set r:=Ý^(-c) with hr
  have hr1:r < 1:=𝔮 hα (by linarith)
  set K₁:=C+2* C/(1- r) with qk6
  have hK₁:0≤ K₁:=by
    have:0 < 1- r:=by linarith
    have:0≤2* C/(1- r):=Õ (by linarith) this.le
    linarith
  set K₂:=K₁* Ý^ c with qk5
  have hK₂:0≤ K₂:=Ã hK₁ (𝒳 hα0.le _)
  set K₃:=K₂*(1/(Ý-1)+ Ý+1) with qks
  set K:=max K₃ (𝒜 X₁^ c) with qc8
  refine ⟨K,c,hc,fun N₀ hN₀ x hx=>?_⟩
  have qje:𝒝 1≤ X₁:=Ä (Æ _ _) (Æ _ _)
  have hlX₁:1≤ 𝒜 X₁:=by
    rw [← 𝓙 1]; exact 𝒧 (𝒞 1) qje
  have qgn:0 < 𝒜 N₀:=𝒦 (by linarith)
  have hδ:0≤ 𝒜 N₀^(-c):=𝒳 qgn.le _
  have hlx:0≤ 𝒜 x:=𝓋 hx
  rcases lt_or_ge N₀ X₁ with q3 | q7
  ·
    have h1 : ∑ M ∈ (𝒥 1 ⌊x⌋₊).filter (fun M => Odd M ∧ N₀ < (ō M : ℝ)),
        (1:ℝ)/ M≤1+ 𝒜 x :=
      (𝒤 (𝕓 _ _)
        fun _ _ _=>by positivity).trans (ö hx).2
    have h2 : 1 ≤ K * 𝒜 N₀ ^ (-c) := by
      have ha:𝒜 X₁^(-c)≤ 𝒜 N₀^(-c) := 𝒲 qgn (𝒧 (by linarith) q3.le) (by linarith)
      have hb:𝒜 X₁^ c* 𝒜 X₁^(-c)=1:=by
        rw [𝒾 (by linarith),mul_inv_cancel₀ (𝒡 (by linarith) _).ne']
      have hc':𝒜 X₁^ c≤ K:=Æ _ _
      have qd:0≤ 𝒜 X₁^(-c):=𝒳 (by linarith) _
      calc (1 : ℝ) = 𝒜 X₁ ^ c * 𝒜 X₁ ^ (-c) := hb.symm
        _ ≤ K * 𝒜 N₀ ^ (-c) :=
          mul_le_mul hc' ha qd (Ä (𝒳 (by linarith) _) hc')
    nlinarith
  ·
    have hx₁2:2≤ x₁:=Æ _ _
    have qlv:x₁^ Ý≤ N₀:=Ä (Ç _ _) q7
    have qoh:𝒝 1≤ N₀:=Ä qje q7
    have hl1:1≤ 𝒜 N₀:=by
      rw [← 𝓙 1]; exact 𝒧 (𝒞 1) qoh
    have qea:0 < N₀:=by linarith
    set t:=N₀^(1/ Ý) with ht
    have htα:t^ Ý= N₀:=by
      rw [ht,← 𝓉 qea.le,one_div_mul_cancel hα0.ne',𝔒]
    have qjw:x₁≤ t:=by
      have:=𝒹 (by positivity) qlv (by positivity:(0:ℝ)≤1/ Ý)
      rwa [← 𝓉 (by positivity),mul_one_div_cancel hα0.ne',𝔒] at this
    have ht1:1 < t:=by linarith
    have qpl:t≤ N₀:=by rw [← htα]; exact ax ht1.le
    have q9:𝒜 t= 𝒜 N₀/ Ý:=by rw [ht,𝓡 qea]; ring
    have qgw : 𝒜 t ^ (-c) = Ý ^ c * 𝒜 N₀ ^ (-c) := by
      rw [q9, div_eq_mul_inv, 𝓿 qgn.le (inv_nonneg.mpr hα0.le), 𝔨 hα0.le,𝒾 hα0.le,inv_inv,Ø]
    have hyp1 : ∀ y : ℝ, x₁ ≤ y →
        ê (á (y^(Ý^2))) (fun N=>¬ Ő y N)≤ C* y^(-c) ∧
        ∀ E : Set ℕ, |ê (á (y ^ Ý)) (fun N => ü y N ∈ E) -
          ê (á (y ^ (Ý ^ 2))) (fun N => ü y N ∈ E)| ≤
            C* 𝒜 y^(-c):=fun y hy =>
      ⟨(hyp y (Ä (Ç _ _) hy) (by linarith)).2.1,
        (hyp y (Ä (Ç _ _) hy) (by linarith)).2.2⟩
    have qlh : ∀ k : ℕ, ê (á (t ^ (Ý ^ (k + 1))))
        (fun M=>N₀ < (ō M:ℝ))≤ K₂* 𝒜 N₀^(-c):=by
      intro k
      have qs : ∑ N ∈ á (t ^ Ý), (1 : ℝ) / N ≠ 0 := by
        have qi5:2^1000≤ N₀ :=
          Ä (Ä (Ç _ _) (Æ _ _)) q7
        rw [htα]; exact (f5 qi5).ne'
      have qii:=gP (w:=N₀) qpl qs
      have hA:=(hyp t (Ä (Ç _ _) qjw) ht1.le).1
      have hit:=gr qjw ht1.le N₀ hyp1 k
      have qk4:=ix hc hC ht1 k
      have htc:=Zl ht1 hc.le
      have qal:ê (á (t^(Ý^(k+1)))) (fun M=>N₀ < (ō M:ℝ)) ≤
          ê (á ((t ^ (Ý ^ k)) ^ Ý)) (fun N => ¬ (Ő (t ^ (Ý ^ k)) N ∧
            (ō (ü (t^(Ý^ k)) N):ℝ)≤ N₀)):=by
        rw [← cq (by linarith)]
        refine 𝔠 _ fun M _ hM hP=>?_
        have h1:=eU hP.1
        have h2:(ō M:ℝ)≤ ō (ü (t^(Ý^ k)) M):=by exact_mod_cast h1
        linarith [hP.2]
      have hcompl:=fm (á ((t^(Ý^ k))^ Ý))
        (fun N=>Ő (t^(Ý^ k)) N∧(ō (ü (t^(Ý^ k)) N):ℝ)≤ N₀)
      have hg : ϋ N₀ (t ^ (Ý ^ k)) = ê (á ((t ^ (Ý ^ k)) ^ Ý))
          (fun N=>Ő (t^(Ý^ k)) N ∧
            (ō (ü (t^(Ý^ k)) N):ℝ)≤ N₀):=rfl
      have hK : C * t ^ (-c) + 2 * C / (1 - r) * 𝒜 t ^ (-c) ≤
          K₂* 𝒜 N₀^(-c):=by
        have:C* t^(-c)≤ C* 𝒜 t^(-c):=Á htc hC
        calc _≤ C* 𝒜 t^(-c)+2* C/(1- r)* 𝒜 t^(-c):=by linarith
          _= K₁* 𝒜 t^(-c):=by rw [qk6]; ring
          _= K₂* 𝒜 N₀^(-c):=by rw [qgw,qk5]; ring
      rw [hg] at hit
      linarith
    set l:=𝒜 N₀ with hl
    have hzk:∀ k:ℕ,t^(Ý^(k+1))= 𝒝 (Ý^ k* l):=by
      intro k
      rw [𝒷 (by linarith),q9,É]
      congr 1
      field_simp
    have qoq:∀ k:ℕ,(𝒝 (Ý^ k* l))^ Ý= 𝒝 (Ý^(k+1)* l):=by
      intro k; rw [← 𝔱,É]; ring_nf
    have qkh:∀ k:ℕ,∑ M∈(á (t^(Ý^(k+1)))).filter
        (fun M=>N₀ < (ō M:ℝ)),(1:ℝ)/ M ≤
          K₂* 𝒜 N₀^(-c)*(1+(Ý-1)*(Ý^ k* l)):=by
      intro k
      rw [eW]
      have hz1:1≤ t^(Ý^(k+1)):=by
        rw [hzk]; exact 𝓬 (by have:=Ð hα0.le k; positivity)
      have qm:𝒜 (t^(Ý^(k+1)))= Ý^ k* l:=by rw [hzk,𝓙]
      have:=f9 hz1
      rw [qm] at this
      exact mul_le_mul (qlh k) this (aj _) (Ã hK₂ hδ)
    set Kmax:=⌊𝒜 x/(Ý-1)⌋₊ with hKmax
    set T:=(𝓁 (Kmax+1)).filter (fun k=>Ý^ k* l≤ 𝒜 x) with hT
    have qdx:(𝒥 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (ō M:ℝ)) ⊆
        T.biUnion (fun k=>(á (t^(Ý^(k+1)))).filter
          (fun M=>N₀ < (ō M:ℝ))):=by
      intro M hM
      simp only [𝒩,𝓏] at hM
      obtain ⟨⟨hM1,hMx⟩,qc7,qiq⟩:=hM
      have hMN:N₀ < M:=Ö qiq (by exact_mod_cast cQ M)
      have qex:(0:ℝ) < M:=by linarith
      have hMx':(M:ℝ)≤ x:=Ä (𝖐.mpr hMx) (𝓚 (by linarith))
      have qo : ∃ k : ℕ, (M : ℝ) < 𝒝 (Ý ^ (k + 1) * l) := by
        obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt hα).eventually_gt_atTop
          (𝒜 M/ l)).exists
        refine ⟨k,?_⟩
        rw [← 𝕌 qex]
        have:Ý^ k≤ Ý^(k+1):=pow_le_pow_right₀ hα.le (Nat.le_succ k)
        rw [div_lt_iff₀ (by linarith)] at hk
        nlinarith
      set k:=𝓻 qo with hkdef
      have hk1:(M:ℝ) < 𝒝 (Ý^(k+1)* l):=𝔁 qo
      have hk0 : 𝒝 (Ý ^ k * l) ≤ M := by
        rcases 𝒴 k with h0 | qd
        · rw [h0,pow_zero,one_mul,hl,𝒿 qea]; exact hMN.le
        · obtain ⟨j,hj⟩:∃ j,k= j+1:=⟨k-1,by omega⟩
          have:=𝔋 qo (show j < k by omega)
          rw [hj]; exact not_lt.mp this
      have hkT:Ý^ k* l≤ 𝒜 x:=by
        rw [Real.le_log_iff_exp_le (by linarith)]; linarith
      refine 𝕟.mpr ⟨k,𝒩.mpr ⟨𝓇.mpr ?_,hkT⟩,
        𝒩.mpr ⟨?_,qiq⟩⟩
      · have hb:=one_add_mul_le_pow (show (-2:ℝ)≤ Ý-1 by linarith) k
        rw [add_sub_cancel] at hb
        have h1:Ý^ k≤ 𝒜 x:=by nlinarith [Ð hα0.le k]
        have h2:(k:ℝ)≤ 𝒜 x/(Ý-1):=by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact 𝕶 (𝓵 h2)
      · simp only [á,𝒩,𝓏]
        refine ⟨⟨𝓔.mpr ?_,𝓵 ?_⟩,qc7⟩
        · rw [hzk]; exact hk0
        · rw [hzk,qoq]; exact hk1.le
    have qhl:∑ M∈(𝒥 1 ⌊x⌋₊).filter (fun M=>Odd M∧ N₀ < (ō M:ℝ)),
        (1:ℝ)/ M≤∑ k∈ T,K₂* 𝒜 N₀^(-c)*(1+(Ý-1)*(Ý^ k* l)) :=
      (𝒤 qdx fun _ _ _=>by positivity).trans
        ((Zj _ _ _ fun _=>by positivity).trans
          (𝒭 fun k _=>qkh k))
    have hTc : (T.card : ℝ) ≤ 𝒜 x / (Ý - 1) + 1 := by
      have h1:T.card≤ Kmax+1:=(Ĳ _ _).trans (by simp)
      have h2:(Kmax:ℝ)≤ 𝒜 x/(Ý-1) := 𝓚 (Õ hlx (by linarith))
      have h3:(T.card:ℝ)≤ Kmax+1:=by exact_mod_cast h1
      linarith
    have qbc:=fp T (by linarith:0 < l) hlx
      (fun k hk=>(𝒩.mp hk).2)
    have qe4 : ∑ k ∈ T, K₂ * 𝒜 N₀ ^ (-c) * (1 + (Ý - 1) * (Ý ^ k * l)) =
        K₂* 𝒜 N₀^(-c)*(T.card+(Ý-1)*∑ k∈ T,Ý^ k* l):=by
      rw [← 𝒱,𝓐,← 𝒱]; simp
    rw [qe4] at qhl
    have ä:0≤1/(Ý-1):=by
      have:0 < Ý-1:=by linarith
      positivity
    have qa4 : (T.card : ℝ) + (Ý - 1) * ∑ k ∈ T, Ý ^ k * l ≤
        (1/(Ý-1)+ Ý+1)*(1+ 𝒜 x):=by
      have e:𝒜 x/(Ý-1)=1/(Ý-1)* 𝒜 x:=by ring
      rw [e] at hTc
      have e2 : (1 / (Ý - 1) + Ý + 1) * (1 + 𝒜 x) =
          1 / (Ý - 1) + 1 / (Ý - 1) * 𝒜 x + Ý + Ý * 𝒜 x +
            1+ 𝒜 x:=by ring
      rw [e2]
      linarith [Ã ä hlx,Ã hα0.le hlx]
    have hKK:K₃≤ K:=Ç _ _
    calc _ ≤ K₂ * 𝒜 N₀ ^ (-c) * (T.card + (Ý - 1) * ∑ k ∈ T, Ý ^ k * l) := qhl
      _ ≤ K₂* 𝒜 N₀^(-c)*((1/(Ý-1)+ Ý+1)*(1+ 𝒜 x)) :=
          Á qa4 (Ã hK₂ hδ)
      _= K₃* 𝒜 N₀^(-c)*(1+ 𝒜 x):=by rw [qks]; ring
      _ ≤ K * 𝒜 N₀ ^ (-c) * (1 + 𝒜 x) :=
          Â (Â hKK hδ) (by linarith)
end À
end Tao_Reduction3

section Tao_Offset
namespace À
def ð:ℕ→ ℕ→ List ℕ
 | 0,_=>[]
 | n+1,N=>nu N :: ð n (æ N)
def è:List ℕ→ ℕ
 | []=>0
 | a :: l=>3^ l.length+2^ a* è l
lemma a9 (n N:ℕ):(ð n N).length= n:=by
 induction n generalizing N with
 | zero=>rfl
 | succ n ih=>simp [ð,ih]
lemma iJ {n N:ℕ} (hN:Odd N):∀ a∈ ð n N,1≤ a:=by
 induction n generalizing N with
 | zero=>simp [ð]
 | succ n ih =>
   intro a ha
   simp only [ð,List.mem_cons] at ha
   rcases ha with rfl | ha
   · exact dp hN
   · exact ih (am N) a ha
lemma aa (n N:ℕ) :
   2^(ð n N).sum* æ^[n] N=3^ n* N+ è (ð n N):=by
 induction n generalizing N with
 | zero=>simp [ð,è]
 | succ n ih =>
   simp only [ð,𝓷,è,a9,𝓫]
   rw [Ï,È,ih (æ N),mul_add,← È,Ø (2^ nu N) (3^ n),
    È,← a3,É]
   ring
lemma aI (l:List ℕ):è l≤3^ l.length*2^ l.sum:=by
 induction l with
 | nil=>simp [è]
 | cons a l ih =>
   simp only [è,𝔵,𝓷,É,Ï]
   have h1:1≤2^ a*2^ l.sum:=𝔙.mpr (by positivity)
   have h2:2^ a* è l≤2^ a*(3^ l.length*2^ l.sum) := 𝓣 _ ih
   have h3:3^ l.length*1≤3^ l.length*(2^ a*2^ l.sum):=𝓣 _ h1
   have h4:2^ a*(3^ l.length*2^ l.sum)=3^ l.length*(2^ a*2^ l.sum):=by ring
   rw [h4] at h2
   generalize 2^ a* è l= X at *
   generalize 3^ l.length= A at *
   generalize 2^ a*2^ l.sum= P at *
   nlinarith
lemma ad {l:List ℕ} (hl:l≠[]) (qd:∀ a∈ l,1≤ a):Odd (è l):=by
  induction l with
  | nil=>exact absurd rfl hl
  | cons a l ih =>
    simp only [è]
    rcases eq_or_ne l [] with rfl | qs
    · simp [è]
    · have ha:1≤ a:=qd a (by simp)
      have qfc:Even (2^ a* è l):=by
       obtain ⟨b,rfl⟩:∃ b,a= b+1:=⟨a-1,by omega⟩
       exact (𝔗.mpr ⟨even_two,by omega⟩).mul_right _
      exact (Odd.pow (by decide:Odd 3)).add_even qfc
lemma bo {l:List ℕ} (hl:l≠[]) (qd:∀ a∈ l,1≤ a):1≤ l.sum:=by
 obtain ⟨a,l',rfl⟩:=List.exists_cons_of_ne_nil hl
 have:=qd a (by simp)
 simp; omega
lemma bf {a b u v:ℕ} (hu:Odd u) (hv:Odd v)
   (h:2^ a* u=2^ b* v):a= b∧ u= v:=by
 wlog hab:a≤ b generalizing a b u v
 · obtain ⟨h1,h2⟩:=this hv hu h.symm (by omega)
   exact ⟨h1.symm,h2.symm⟩
 obtain ⟨d,rfl⟩:∃ d,b= a+ d:=⟨b- a,by omega⟩
 rw [Ï,È] at h
 have h':u=2^ d* v:=𝓠 (by positivity) h
 rcases 𝒴 d with rfl | hd
 · simpa using h'
 · exfalso
   obtain ⟨d',rfl⟩:∃ d',d= d'+1:=⟨d-1,by omega⟩
   rw [h',É] at hu
   exact (𝓳.mpr hu) ⟨2^ d'* v,by ring⟩
lemma cT (n:ℕ):∀ (N M:ℕ) (l:List ℕ),l.length= n→(∀ a∈ l,1≤ a) →
    Odd M→2^ l.sum* M=3^ n* N+ è l→ l= ð n N∧ M= æ^[n] N:=by
  induction n with
  | zero =>
    intro N M l hl _ _ h
    rw [𝓹] at hl
    subst hl
    simp [è] at h
    simp [ð,h]
  | succ n ih =>
    intro N M l hl qd hM h
    obtain ⟨a,r,rfl⟩:=𝔥 hl
    have hr:r.length= n:=by simpa using hl
    have qbs:∀ b∈ r,1≤ b:=fun b hb=>qd b (by simp [hb])
    simp only [𝓷,è,hr] at h
    have qb3:3^ n*(2^ nu N* æ N)+2^ a* è r=2^ a*(2^ r.sum* M):=by
      rw [← a3]; rw [Ï,È] at h; rw [h]; ring
    rcases eq_or_ne r [] with rfl | qs
    ·
      simp only [𝕽] at hr
      subst hr
      simp only [è,mul_zero,add_zero,𝖉,pow_zero,one_mul] at qb3
      obtain ⟨h1,h2⟩:=bf (am N) hM qb3
      simp [ð,h1,h2]
    · have qa3:=ad qs qbs
      have hs:=bo qs qbs
      have hge:è r≤2^ r.sum* M:=by
        have:2^ a* è r≤2^ a*(2^ r.sum* M):=by rw [← qb3]; omega
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      set u:=2^ r.sum* M- è r with hu
      have qgz:2^ r.sum* M= u+ è r:=by omega
      have qlb:Odd u:=by
        have he:Even (2^ r.sum* M):=by
          obtain ⟨s,hs'⟩:∃ s,r.sum= s+1:=⟨r.sum-1,by omega⟩
          rw [hs']; exact (𝔗.mpr ⟨even_two,by omega⟩).mul_right _
        rw [qgz] at he
        rcases 𝔺 u with hu' | hu'
        · exact absurd (by simpa using (𝕗.mp he).mp hu') (𝓳.mpr qa3)
        · exact hu'
      have h3:2^ nu N*(3^ n* æ N)=2^ a* u:=by
        rw [qgz,mul_add] at qb3; linarith
      obtain ⟨h4,h5⟩:=bf ((Odd.pow (by decide:Odd 3)).mul (am N))
        qlb h3
      have h6:2^ r.sum* M=3^ n* æ N+ è r:=by rw [qgz,← h5]
      obtain ⟨h7,h8⟩:=ih (æ N) M r hr qbs hM h6
      refine ⟨?_,?_⟩
      · simp [ð,h4,h7]
      · rw [𝓫,h8]
lemma gH:∀ (l l':List ℕ),l.length= l'.length→(∀ a∈ l,1≤ a) →
    (∀ a∈ l',1≤ a)→ è l= è l'→ l.sum= l'.sum→ l= l':=by
  intro l
  induction l with
  | nil=>intro l' h _ _ _ _; exact (𝓹.mp h.symm).symm
  | cons a r ih =>
    intro l' q2 qd ql3 qbe qg
    obtain ⟨a',r',rfl⟩:=𝔥 q2.symm
    have hlr:r.length= r'.length:=by simpa using q2
    have qbs:∀ b∈ r,1≤ b:=fun b hb=>qd b (by simp [hb])
    have qf0:∀ b∈ r',1≤ b:=fun b hb=>ql3 b (by simp [hb])
    simp only [è,hlr] at qbe
    have qle:2^ a* è r=2^ a'* è r':=by omega
    rcases eq_or_ne r [] with rfl | qs
    · have:r'=[]:=𝓹.mp (by simpa using hlr.symm)
      subst this
      simp at qg; simp [qg]
    · have qoc:r'≠[]:=by
       intro h; subst h; exact qs (𝓹.mp hlr)
      obtain ⟨h1,h2⟩:=bf (ad qs qbs)
       (ad qoc qf0) qle
      subst h1
      have hs:r.sum= r'.sum:=by simp at qg; omega
      rw [ih r' hlr qbs qf0 h2 hs]
end À
end Tao_Offset

section Tao_Syrac
open Finset
namespace À
def Þ {n:ℕ} (f:Fin n→ ℕ):List ℕ:=List.ofFn fun i=>f i+1
def ß {n:ℕ} (f:Fin n→ ℕ):ℝ:=(1/2:ℝ)^(Þ f).sum
def é (n:ℕ) (l:List ℕ):ZMod (3^ n) :=
 (è l:ZMod (3^ n))*((2:ZMod (3^ n))^ l.sum)⁻¹
open Classical in
def ï (n:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' f:Fin n→ ℕ,if é n (Þ f)= Y then ß f else 0
def 𝕹 (n:ℕ) (ξ:ZMod (3^ n)):ℂ :=
 ∑' f:Fin n→ ℕ,(ß f:ℂ) * 𝓱 (-2* Real.pi* 𝓩 *
     ((ξ.val*(é n (Þ f)).val:ℕ):ℂ)/(3^ n:ℂ))
def 𝕺:Prop :=
  ∀ A:ℝ,0 < A→∃ C:ℝ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ‖𝕹 n ξ‖≤ C*(n:ℝ)^(-A)
def b6 : Prop :=
  ∀ A : ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n →
    ∑ Y : ZMod (3 ^ n), |ï n Y - (3 : ℝ) ^ ((m : ℤ) - n) *
      ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),
        ï n Y'| ≤ C*(m:ℝ)^(-A)
def c7 : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ → ∃ C c₁ : ℝ, 0 < c₁ ∧ ∀ (n n' : ℕ), (2 + c₀) * n ≤ n' →
    ∀ (R : Finset ℕ) (w : ℕ → ℝ), (∀ N ∈ R, Odd N) → (∀ N ∈ R, 0 ≤ w N) → ∑ N ∈ R, w N = 1 →
      (∑ b ∈ (range (2 ^ n')).filter Odd,
          |(∑ N∈ R.filter (fun N=>N%2^ n'= b),w N)-(2:ℝ)^(1-(n':ℤ))|
        ≤ (2:ℝ)^(-(n':ℤ))) →
      ∀ Fs : Finset (Fin n → ℕ),
        ∑ f ∈ Fs, |(∑ N ∈ R.filter (fun N => ð n N = Þ f), w N) - ß f|
          ≤ C*(2:ℝ)^(-(c₁* n))
end À
end Tao_Syrac

section Tao_Valuation
open Finset
namespace À
def Ũ (n:ℕ) (l:List ℕ) (N:ℕ):Prop :=
 (3^ n* N+ è l)%2^(l.sum+1)=2^ l.sum
instance (n:ℕ) (l:List ℕ):Ó (Ũ n l):=fun _=>by
 unfold Ũ; infer_instance
lemma fd {s M:ℕ} (hM:Odd M):(2^ s* M)%2^(s+1)=2^ s:=by
 obtain ⟨k,rfl⟩:=hM
 rw [show 2^ s*(2* k+1)=2^ s+2^(s+1)* k by ring,Nat.add_mul_mod_self_left, 𝓶 (𝕣 (by norm_num) (by omega))]
lemma d5 {n N:ℕ} (hn:1≤ n) {l:List ℕ} (hl:l.length= n)
   (qd:∀ a∈ l,1≤ a):ð n N= l↔ Ũ n l N:=by
 constructor
 · rintro rfl
   unfold Ũ
   rw [← aa]
   apply fd
   obtain ⟨m,rfl⟩:∃ m,n= m+1:=⟨n-1,by omega⟩
   rw [𝓂]; exact am _
 · intro h
   unfold Ũ at h
   set X:=3^ n* N+ è l
   have hX:X=2^ l.sum*(2*(X/2^(l.sum+1))+1):=by
      have:=𝓰 X (2^(l.sum+1))
      rw [h,É] at this
      rw [É] at *
      nth_rewrite 1 [← this]; ring
   exact (cT n N _ l hl qd ⟨_,rfl⟩ hX.symm).1.symm
lemma jm {n k:ℕ} {l:List ℕ} (hk:l.sum+1≤ k) (N:ℕ) :
  Ũ n l (N%2^ k)↔ Ũ n l N:=by
 unfold Ũ
 have h1:N%2^ k ≡ N [MOD 2^(l.sum+1)] :=
  (Nat.mod_modEq N (2^ k)).of_dvd (Î 2 hk)
 have h2:3^ n*(N%2^ k)+ è l ≡ 3^ n* N+ è l [MOD 2^(l.sum+1)] :=
  (h1.mul_left _).add_right _
 rw [h2]
lemma jF {n N:ℕ} (hn:1≤ n) {l:List ℕ} (hl:l.length= n)
   (qd:∀ a∈ l,1≤ a) (h:Ũ n l N):Odd N:=by
 have qs:l≠[]:=by rintro rfl; simp at hl; omega
 have hs:=bo qs qd
 have qa3:=ad qs qd
 unfold Ũ at h
 have qfc:Even (3^ n* N+ è l):=by
   have:=𝓰 (3^ n* N+ è l) (2^(l.sum+1))
   rw [h] at this
   rw [← this]
   obtain ⟨s,hs'⟩:∃ s,l.sum= s+1:=⟨l.sum-1,by omega⟩
   rw [hs']
   exact ((𝔗.mpr ⟨even_two,by omega⟩).mul_right _).add
      (𝔗.mpr ⟨even_two,by omega⟩)
 rcases 𝔺 N with hN | hN
 · exfalso
   have:Even (3^ n* N):=hN.mul_left _
   exact (𝓳.mpr qa3) ((𝕗.mp qfc).mp this)
 · exact hN
lemma ii {k K r:ℕ} (hkK:k≤ K) (hr:r < 2^ k) :
    ((range (2^ K)).filter (fun b=>b%2^ k= r)).card=2^(K- k):=by
   have hK:2^ K=2^(K- k)*2^ k:=by rw [← Ï,𝓓 hkK]
   have qd:0 < 2^ k:=by positivity
   have:(range (2^ K)).filter (fun b=>b%2^ k= r) =
      (range (2^(K- k))).image (fun q=>q*2^ k+ r):=by
    ext b
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hb,hbr⟩
      refine ⟨b/2^ k,?_,?_⟩
      · rw [𝕞 qd,← hK]; exact hb
      · have:=𝓰 b (2^ k); rw [hbr] at this; linarith
    · rintro ⟨q,hq,rfl⟩
      refine ⟨?_,?_⟩
      · rw [hK]
        have:q+1≤2^(K- k):=hq
        nlinarith
      · rw [𝖌,𝔹]; exact 𝓶 hr
   rw [this,card_image_of_injective _ (fun q q' h=>by
    simpa [𝕆 qd] using h),card_range]
lemma f2 (n:ℕ) (l:List ℕ) :
    ∃ r < 2^(l.sum+1),∀ N,Ũ n l N↔ N%2^(l.sum+1)= r:=by
  set k:=l.sum+1
  have qj2:𝔑 (3^ n) (2^ k):=𝖓 _ _ (by norm_num)
  set u:ZMod (2^ k):=((2^ l.sum:ℕ)-(è l:ZMod (2^ k))) *
    ((𝔌 (3^ n) qj2)⁻¹:(ZMod (2^ k))ˣ)
  have hk0:NeZero (2^ k):=⟨by positivity⟩
  refine ⟨u.val,𝔝 u,fun N=>?_⟩
  have hs:2^ l.sum < 2^ k:=𝕣 (by norm_num) (by omega)
  have key:Ũ n l N↔((N:ZMod (2^ k))= u):=by
    unfold Ũ
    rw [← 𝓶 hs,← 𝓮]
    push_cast
    have h3:((3:ZMod (2^ k))^ n)=((𝔌 (3^ n) qj2:(ZMod (2^ k))ˣ) :
        ZMod (2^ k)):=by simp [𝔌]
    constructor
    · intro h
      rw [h3] at h
      simp only [u]
      push_cast
      rw [← h,add_sub_cancel_right,Ø,← È,Units.inv_mul,one_mul]
    · intro h
      rw [h,h3]
      simp only [u]
      push_cast
      rw [Ø (_- _) _,← È,Units.mul_inv,one_mul,sub_add_cancel]
  rw [key]
  constructor
  · intro h; rw [← h,𝓽]
  · intro h
    rw [← 𝒺 u,𝓮,h, 𝓶 (𝔝 u)]
lemma jd (n:ℕ) (l:List ℕ) {K:ℕ} (hK:l.sum+1≤ K) :
  ((range (2^ K)).filter (Ũ n l)).card=2^(K-(l.sum+1)):=by
 obtain ⟨r,hr,qb5⟩:=f2 n l
 rw [← ii hK hr]
 congr 1
 ext b; simp [qb5]
end À
end Tao_Valuation

section Tao_Prop19
open Finset
namespace À
variable {n:ℕ}
lemma a5:𝖜 (@Þ n):=fun f g h=>by
 funext i
 have:=congrFun (List.ofFn_injective h) i
 simpa using this
lemma Ų (f:Fin n→ ℕ):(Þ f).length= n:=by simp [Þ]
lemma 𝔻 (f:Fin n→ ℕ):∀ a∈ Þ f,1≤ a:=by
 intro a ha
 simp only [Þ,𝖅] at ha
 obtain ⟨i,rfl⟩:=ha
 omega
lemma iP (f:Fin n→ ℕ):(Þ f).sum=∑ i,(f i+1):=List.sum_ofFn
lemma a6 (r:ℝ) (f:Fin n→ ℕ):r^(Þ f).sum=∏ i,r^(f i+1):=by
 rw [iP,Ĥ]
def Ű (n K:ℕ):Finset (Fin n→ ℕ):=𝖝 fun _=>range K
lemma aL (K:ℕ) (h:ℕ→ ℝ) :
  ∑ f∈ Ű n K,∏ i,h (f i)=(∑ a∈ range K,h a)^ n:=by
 rw [Ű,← ģ (fun _:Fin n=>range K) (fun _ a=>h a)]
 simp
lemma cy (r:ℝ) (K:ℕ) (hr:r≠1) :
  ∑ a∈ range K,r^(a+1)= r*(1- r^ K)/(1- r):=by
 have h1:(1- r)≠0:=sub_ne_zero.mpr (Ne.symm hr)
 simp_rw [É,← 𝓢,geom_sum_eq hr]
 field_simp
 ring
lemma bh {r:ℝ} (hr0:0≤ r) (hr1:r < 1) (K:ℕ) :
  ∑ a∈ range K,r^(a+1)≤ r/(1- r):=by
 rw [cy r K hr1.ne]
 have:0≤ r^ K:=Ð hr0 K
 apply Å _ (by linarith)
 nlinarith
lemma bA {Fs:Finset (Fin n→ ℕ)} {f:Fin n→ ℕ} (hf:f∈ Fs) :
  f∈ Ű n (Fs.sup (fun g=>univ.sup g)+1):=by
 simp only [Ű,𝔚,mem_range]
 intro i
 have h1:f i≤ univ.sup f:=𝕾 (f:=f) (mem_univ i)
 have h2:univ.sup f≤ Fs.sup (fun g=>univ.sup g):=𝕾 (f:=fun g=>univ.sup g) hf
 omega
lemma dt {θ : ℝ} (hθ1 : 1 ≤ θ) (hθ2 : θ < 2) (n' : ℕ) (Fs : Finset (Fin n → ℕ)) :
    ∑ f ∈ Fs.filter (fun f => n' ≤ (Þ f).sum), ß f ≤
      (θ^ n')⁻¹*(θ/(2- θ))^ n:=by
  have hθ0:0 < θ:=by linarith
  set K:=Fs.sup (fun g=>univ.sup g)+1
  have qj : ∀ f ∈ Fs.filter (fun f => n' ≤ (Þ f).sum),
      ß f≤(θ^ n')⁻¹*(θ/2)^(Þ f).sum:=by
    intro f hf
    have hs:=(mem_filter.mp hf).2
    unfold ß
    have hθs:θ^ n'≤ θ^(Þ f).sum:=pow_le_pow_right₀ hθ1 hs
    have e : (1 / 2 : ℝ) ^ (Þ f).sum =
        (θ^(Þ f).sum)⁻¹*(θ/2)^(Þ f).sum:=by
      rw [div_pow,div_pow,one_pow]; field_simp
    rw [e]
    exact Â (inv_anti₀ (by positivity) hθs) (by positivity)
  calc _ ≤ ∑ f ∈ Fs.filter (fun f => n' ≤ (Þ f).sum), (θ ^ n')⁻¹ * (θ / 2) ^ (Þ f).sum :=
        sum_le_sum qj
    _ ≤ ∑ f ∈ Ű n K, (θ ^ n')⁻¹ * (θ / 2) ^ (Þ f).sum := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro f hf; exact bA (mem_filter.mp hf).1
        · intro _ _ _; positivity
    _ = (θ^ n')⁻¹*(∑ a∈ range K,(θ/2)^(a+1))^ n:=by
        rw [← mul_sum]; congr 1
        simp_rw [a6]; exact aL K (fun a=>(θ/2)^(a+1))
    _ ≤ (θ ^ n')⁻¹*(θ/(2- θ))^ n:=by
        apply Á _ (by positivity)
        apply pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity)
        calc ∑ a ∈ range K, (θ / 2) ^ (a + 1) ≤ (θ / 2) / (1 - θ / 2) :=
                bh (by positivity) (by linarith) K
            _= θ/(2- θ):=by field_simp
def œ (R:Finset ℕ) (w:ℕ→ ℝ) (n:ℕ) (f:Fin n→ ℕ):ℝ :=
 ∑ N∈ R.filter (fun N=>ð n N= Þ f),w N
def 𝖙 (R:Finset ℕ) (w:ℕ→ ℝ) (n' b:ℕ):ℝ :=
 ∑ N∈ R.filter (fun N=>N%2^ n'= b),w N
def ύ (n n':ℕ) (f:Fin n→ ℕ):Finset ℕ:=(range (2^ n')).filter (Ũ n (Þ f))
lemma iT (R:Finset ℕ) (w:ℕ→ ℝ) {n':ℕ} (hn:1≤ n) (f:Fin n→ ℕ)
   (qcc:(Þ f).sum+1≤ n') :
   œ R w n f=∑ b∈ ύ n n' f,𝖙 R w n' b:=by
 have h1:R.filter (fun N=>ð n N= Þ f) =
      R.filter (fun N=>Ũ n (Þ f) (N%2^ n')):=by
   refine filter_congr fun N _=>?_
   rw [d5 hn (Ų f) (𝔻 f),jm qcc]
 unfold œ 𝖙
 rw [h1,← sum_fiberwise_of_maps_to (s:=R.filter (fun N=>Ũ n (Þ f) (N%2^ n')))
   (t:=ύ n n' f) (g:=fun N=>N%2^ n')]
 · refine sum_congr rfl fun b hb=>?_
   have hb':=(mem_filter.mp hb).2
   rw [filter_filter]
   congr 1
   refine filter_congr fun N _=>?_
   constructor
   · exact fun h=>h.2
   · intro h; exact ⟨by rw [h]; exact hb',h⟩
 · intro N hN
   simp only [ύ,mem_filter,mem_range]
   exact ⟨𝖑 _ (by positivity),(mem_filter.mp hN).2⟩
lemma fJ {n':ℕ} (f:Fin n→ ℕ) (qcc:(Þ f).sum+1≤ n') :
  ß f=((ύ n n' f).card:ℝ)*(2:ℝ)^(1-(n':ℤ)):=by
 rw [ύ,jd n (Þ f) qcc,ß]
 set s:=(Þ f).sum
 have e1:(((2^(n'-(s+1)):ℕ):ℝ))=(2:ℝ)^(((n'-(s+1):ℕ):ℤ)):=by
  push_cast; rw [Ê]
 have e2:(1/2:ℝ)^ s=(2:ℝ)^(-(s:ℤ)):=by
  rw [zpow_neg,Ê,one_div,inv_pow]
 rw [e1,e2,← zpow_add₀ two_ne_zero]
 congr 1
 push_cast [𝒶 qcc]
 ring
lemma dN (R : Finset ℕ) (w : ℕ → ℝ) {n' : ℕ} (hn : 1 ≤ n)
    (Fs:Finset (Fin n→ ℕ)) (hFs:∀ f∈ Fs,(Þ f).sum+1≤ n') :
    ∑ f ∈ Fs, |œ R w n f - ß f| ≤
      ∑ b∈(range (2^ n')).filter Odd,|𝖙 R w n' b-(2:ℝ)^(1-(n':ℤ))| := by
 have qj : ∀ f ∈ Fs, |œ R w n f - ß f| ≤
      ∑ b∈ ύ n n' f,|𝖙 R w n' b-(2:ℝ)^(1-(n':ℤ))| := by
    intro f hf
    rw [iT R w hn f (hFs f hf), fJ f (hFs f hf), ← nsmul_eq_mul,
      ← sum_const,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
 have qey:(Fs:Set (Fin n→ ℕ)).PairwiseDisjoint (ύ n n'):=by
    intro f _ f' _ qpa
    refine disjoint_left.mpr fun b hb hb'=>qpa ?_
    have h1:=(mem_filter.mp hb).2
    have h2:=(mem_filter.mp hb').2
    rw [← d5 hn (Ų _) (𝔻 _)] at h1 h2
    exact a5 (h1.symm.trans h2)
 calc _ ≤ ∑ f ∈ Fs, ∑ b ∈ ύ n n' f, |𝖙 R w n' b - (2 : ℝ) ^ (1 - (n' : ℤ))| :=
        sum_le_sum qj
    _ = ∑ b ∈ Fs.biUnion (ύ n n'), |𝖙 R w n' b - (2 : ℝ) ^ (1 - (n' : ℤ))| :=
        (sum_biUnion qey).symm
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>abs_nonneg _)
        intro b hb
        obtain ⟨f,_,hb⟩:=mem_biUnion.mp hb
        simp only [ύ,mem_filter] at hb
        exact mem_filter.mpr ⟨hb.1,jF hn (Ų f) (𝔻 f) hb.2⟩
lemma iQ (R:Finset ℕ) (w:ℕ→ ℝ) (hw:∀ N∈ R,0≤ w N) (qg:∑ N∈ R,w N=1)
  (Fs:Finset (Fin n→ ℕ)):∑ f∈ Fs,œ R w n f≤1:=by
 classical
 unfold œ
 simp_rw [sum_filter]
 rw [sum_comm,← qg]
 refine sum_le_sum fun N hN=>?_
 rw [← sum_filter,sum_const,nsmul_eq_mul]
 have qbq:(Fs.filter (fun f=>ð n N= Þ f)).card≤1 :=
  card_le_one.mpr fun f hf f' hf' =>
      a5 ((mem_filter.mp hf).2.symm.trans (mem_filter.mp hf').2)
 have:((Fs.filter (fun f=>ð n N= Þ f)).card:ℝ)≤1:=by exact_mod_cast qbq
 nlinarith [hw N hN]
lemma ie (R:Finset ℕ) (w:ℕ→ ℝ) (hw:∀ N∈ R,0≤ w N) (f:Fin n→ ℕ) :
 0≤ œ R w n f:=sum_nonneg fun N hN=>hw N (mem_filter.mp hN).1
lemma ř (f:Fin n→ ℕ):0≤ ß f:=by unfold ß; positivity
lemma fh {c δ:ℝ} (qt:0 < c) (hδ0:0≤ δ) (hδ1:δ≤1) :
  1+ c* δ/2≤(1+ δ)^ c:=by
 rw [𝒷 (by linarith)]
 have h1:=𝒰 (𝒜 (1+ δ)* c)
 have h2:=𝓥 (show 0 < 1+ δ by linarith)
 have h3:δ/2≤1-(1+ δ)⁻¹:=by
  rw [show 1-(1+ δ)⁻¹= δ/(1+ δ) by field_simp; ring]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
 nlinarith
lemma jt {c:ℝ} (qt:0 < c) (q4:c≤1) :
  let θ:=1+ c/4
  θ/((2- θ)* θ^(2+ c)) < 1:=by
 intro θ
 have hθ:0 < θ:=by positivity
 have h2θ:0 < 2- θ:=by simp only [θ]; linarith
 have qg5:θ^(2+ c)= θ^2* θ^ c:=by
  rw [𝓃 hθ,𝔧]
 have qe9:=fh qt (show 0≤ c/4 by positivity) (by linarith)
 rw [div_lt_one (by positivity),qg5]
 simp only [θ] at qe9 ⊢
 have hc4:0 < c^2:=by positivity
 nlinarith [Á qe9 (show 0≤(2-(1+ c/4))*(1+ c/4)^2 by
  have:0 < 2-(1+ c/4):=by linarith
  positivity),sq_nonneg c,mul_pos hc4 qt]
lemma cS:∀ n:ℕ,n+2≤3*2^ n
 | 0=>by norm_num
 | n+1=>by
   have:=cS n
   have:=𝕱 (n:=n)
   rw [É]; omega
lemma km : c7 := by
  intro c₀ hc₀
  set c:=min c₀ 1 with qc9
  have qt:0 < c:=lt_min hc₀ one_pos
  have q4:c≤1:=Ì _ _
  set θ:ℝ:=1+ c/4 with hθdef
  have hθ1:1≤ θ:=by simp only [θ]; linarith
  have hθ2:θ < 2:=by simp only [θ]; linarith
  have hθ0:0 < θ:=by linarith
  set γ:=θ^(2+ c) with hγ
  have hγ0:0 < γ:=𝒡 hθ0 _
  set β:=θ/((2- θ)* γ) with hβ
  have hβ1:β < 1:=jt qt q4
  have hβ0:0 < β:=div_pos hθ0 (mul_pos (by linarith) hγ0)
  set L := -Real.logb 2 β with hL
  have hL0:0 < L:=by
    have:=Real.logb_neg (by norm_num:(1:ℝ) < 2) hβ0 hβ1; simp only [L]; linarith
  refine ⟨5,min 1 L,lt_min one_pos hL0,?_⟩
  intro n n' qjy R w qa3 hw qg hD Fs
  set c₁:=min 1 L
  have qpt:c₁≤1:=Í _ _
  have qp0:c₁≤ L:=Ì _ _
  have hX:0 < (2:ℝ)^(-(c₁* n)):=𝒡 (by norm_num) _
  rcases 𝒴 n with rfl | hn
  · have qfe : ∀ f ∈ Fs, |œ R w 0 f - ß f| = 0 := by
     intro f _
     have h1:œ R w 0 f=1:=by
        unfold œ; rw [← qg]; congr 1
        exact filter_true_of_mem fun N _=>by simp [ð,Þ]
     have h2:ß f=1:=by simp [ß,Þ]
     rw [h1,h2]; simp
    have:∑ f∈ Fs,|œ R w 0 f- ß f| = 0:=sum_eq_zero qfe
    unfold œ at this; rw [this]; positivity
  have hn':2* n≤ n':=by
    have:(2:ℝ)* n≤ n':=Ä (by nlinarith [hc₀]) qjy
    exact_mod_cast this
  set η:ℝ:=(1/2)^ n' with hη
  have hη2:(2:ℝ)^(-(n':ℤ))= η:=by
    rw [hη,zpow_neg,Ê,one_div,inv_pow]
  rw [hη2] at hD
  set ε:=(θ^ n')⁻¹*(θ/(2- θ))^ n with hε
  have qc5:∀ f:Fin n→ ℕ,¬ ((Þ f).sum+1≤ n')↔ n'≤(Þ f).sum:=by
    intro f; omega
  have hS1 : ∑ f ∈ Fs.filter (fun f => (Þ f).sum + 1 ≤ n'),
     |œ R w n f- ß f| ≤ η :=
    (dN R w hn _ fun f hf=>(mem_filter.mp hf).2).trans hD
  set S0:=(Ű n n').filter (fun f=>(Þ f).sum+1≤ n') with q5
  have qhb:∑ f∈ S0,|œ R w n f- ß f| ≤ η :=
    (dN R w hn _ fun f hf=>(mem_filter.mp hf).2).trans hD
  have hS0P:∑ f∈ S0,ß f- η≤∑ f∈ S0,œ R w n f:=by
    have : ∑ f ∈ S0, (ß f - œ R w n f) ≤ η :=
     Ä (sum_le_sum fun f _=>(neg_sub (œ R w n f) (ß f)) ▸
        neg_le_abs _) qhb
    rw [sum_sub_distrib] at this; linarith
  have hbox:∑ f∈ Ű n n',ß f=(1- η)^ n:=by
    simp_rw [ß,a6]
    rw [aL n' (fun a=>(1/2:ℝ)^(a+1)),cy _ _ (by norm_num)]
    congr 1; rw [hη]; ring
  have hboxsplit:=sum_filter_add_sum_filter_not (Ű n n')
    (fun f=>(Þ f).sum+1≤ n') ß
  have hboxlong : ∑ f ∈ (Ű n n').filter (fun f => ¬ ((Þ f).sum + 1 ≤ n')),
     ß f≤ ε:=by
    have:=dt hθ1 hθ2 n' (Ű n n')
    simp_rw [← qc5] at this
    exact this
  have hbern : 1 - n * η ≤ (1 - η) ^ n := by
    have:=one_add_mul_le_pow (show (-2:ℝ) ≤ -η by
     have:η≤1:=pow_le_one₀ (by norm_num) (by norm_num); linarith) n
    simpa [sub_eq_add_neg,mul_neg] using this
  have hS0g:1- n* η- ε≤∑ f∈ S0,ß f:=by linarith
  set FL:=Fs.filter (fun f=>¬ ((Þ f).sum+1≤ n')) with hFL
  have hFLg:∑ f∈ FL,ß f≤ ε:=by
    have:=dt hθ1 hθ2 n' Fs
    simp_rw [← qc5] at this
    exact this
  have qey:Disjoint FL S0:=by
    refine disjoint_left.mpr fun f hf hf'=>?_
    exact (mem_filter.mp hf).2 (mem_filter.mp hf').2
  have qll:=iQ R w hw qg (FL∪ S0)
  rw [sum_union qey] at qll
  have hFL : ∑ f ∈ FL, |œ R w n f - ß f| ≤
     ∑ f∈ FL,œ R w n f+∑ f∈ FL,ß f:=by
    rw [← sum_add_distrib]
    refine sum_le_sum fun f _=>?_
    have h1:=ie R w hw f
    have h2:=ř f
    rw [abs_le]; constructor <;> linarith
  have qj4:∑ f∈ Fs,|œ R w n f- ß f| ≤ (n+2)* η+2* ε:=by
    rw [← sum_filter_add_sum_filter_not Fs (fun f=>(Þ f).sum+1≤ n')]
    linarith
  have qol:η≤(1/4)^ n:=by
    rw [hη,show (1/4:ℝ)=(1/2)^2 by norm_num,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn'
  have hn2 : ((n : ℝ) + 2) * (1 / 4) ^ n ≤ 3 * (1 / 2) ^ n := by
    have h1:(n:ℝ)+2≤3*2^ n:=by
     exact_mod_cast cS n
    have h2:(1/4:ℝ)^ n=(1/2)^ n*(1/2)^ n:=by
     rw [← mul_pow]; norm_num
    rw [h2]
    have h3:(2:ℝ)^ n*(1/2)^ n=1:=by rw [← mul_pow]; norm_num
    have h4:0≤(1/2:ℝ)^ n:=by positivity
    nlinarith
  have hεle:ε≤ β^ n:=by
    have h1 : γ ^ n ≤ θ ^ n' := by
     have:=𝒣 hθ1 (show (2+ c)* n≤(n':ℝ) from
        Ä (by gcongr; exact Í _ _) qjy)
     rwa [𝓉 hθ0.le,𝒨,𝒨] at this
    have qd:0 < γ^ n:=pow_pos hγ0 n
    have hq:0≤(θ/(2- θ))^ n:=Ð (Õ hθ0.le (by linarith)) n
    calc ε=(θ/(2- θ))^ n*(θ^ n')⁻¹:=by rw [hε]; ring
     _≤(θ/(2- θ))^ n*(γ^ n)⁻¹:=Á (inv_anti₀ qd h1) hq
     _= β^ n:=by rw [hβ,div_mul_eq_div_div,div_pow (θ/(2- θ))]; ring
  have hβL : β ^ n = (2 : ℝ) ^ (-(L * n)) := by
    rw [hL, neg_mul, neg_neg, 𝓉 (by norm_num), Ń (by norm_num) (by norm_num) hβ0,𝒨]
  have h2L : (2 : ℝ) ^ (-(L * n)) ≤ (2 : ℝ) ^ (-(c₁ * n)) := 𝒣 (by norm_num) (by
     have:=Â qp0 (𝓆 (α:=ℝ) n); linarith)
  have h21 : (1 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-(c₁ * n)) := by
    rw [show (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(1 * (n : ℝ))) by
     rw [one_mul,𝒾 (by norm_num),𝒨,one_div,inv_pow]]
    exact 𝒣 (by norm_num) (by
     have:=Â qpt (𝓆 (α:=ℝ) n); linarith)
  have hη0:0≤ η:=by positivity
  calc ∑ f ∈ Fs, |(∑ N ∈ R.filter (fun N => ð n N = Þ f), w N) - ß f|
     = ∑ f∈ Fs,|œ R w n f- ß f| := rfl
    _≤(n+2)* η+2* ε:=qj4
    _ ≤ 3 * (1 / 2) ^ n + 2 * β ^ n := by
        have:((n:ℝ)+2)* η≤(n+2)*(1/4)^ n :=
          Á qol (by positivity)
        linarith
    _≤5*(2:ℝ)^(-(c₁* n)):=by linarith
end À
end Tao_Prop19

section Tao_Chernoff
open Finset
namespace À
def Gn (n:ℕ) (x:ℝ):ℝ:=𝒝 (-(x^2/ n))+ 𝒝 (-x)
variable {n:ℕ}
lemma br (Fs:Finset (Fin n→ ℕ)):∑ f∈ Fs,ß f≤1:=by
 set K:=Fs.sup (fun g=>univ.sup g)+1
 calc ∑ f∈ Fs,ß f≤∑ f∈ Ű n K,ß f :=
       sum_le_sum_of_subset_of_nonneg (fun f hf=>bA hf)
          fun _ _ _=>ř _
     _=(∑ a∈ range K,(1/2:ℝ)^(a+1))^ n:=by
       simp_rw [ß,a6]; exact aL K (fun a=>(1/2:ℝ)^(a+1))
     _≤1:=by
       apply pow_le_one₀ (sum_nonneg fun _ _=>by positivity)
       have:=bh (r:=1/2) (by norm_num) (by norm_num) K
       norm_num at this ⊢; linarith
lemma dS {θ T : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2) (Fs : Finset (Fin n → ℕ))
    (P:(Fin n→ ℕ)→ Prop) [Ó P]
    (hP:∀ f∈ Fs,P f→ θ^ T≤ θ^(Þ f).sum) :
    ∑ f∈ Fs.filter P,ß f≤(θ^ T)⁻¹*(θ/(2- θ))^ n:=by
  set K:=Fs.sup (fun g=>univ.sup g)+1
  have hT:0 < θ^ T:=𝒡 hθ0 T
  have qj : ∀ f ∈ Fs.filter P, ß f ≤ (θ ^ T)⁻¹ * (θ / 2) ^ (Þ f).sum := by
    intro f hf
    obtain ⟨hf1,hf2⟩:=mem_filter.mp hf
    have h:=hP f hf1 hf2
    unfold ß
    have e : (1 / 2 : ℝ) ^ (Þ f).sum =
        (θ^(Þ f).sum)⁻¹*(θ/2)^(Þ f).sum:=by
      rw [div_pow,div_pow,one_pow]; field_simp
    rw [e]
    exact Â (inv_anti₀ hT h) (by positivity)
  calc _ ≤ ∑ f ∈ Fs.filter P, (θ ^ T)⁻¹ * (θ / 2) ^ (Þ f).sum := sum_le_sum qj
    _ ≤ ∑ f ∈ Ű n K, (θ ^ T)⁻¹ * (θ / 2) ^ (Þ f).sum := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro f hf; exact bA (mem_filter.mp hf).1
        · intro _ _ _; positivity
    _ = (θ^ T)⁻¹*(∑ a∈ range K,(θ/2)^(a+1))^ n:=by
        rw [← mul_sum]; congr 1
        simp_rw [a6]; exact aL K (fun a=>(θ/2)^(a+1))
    _ ≤ (θ ^ T)⁻¹*(θ/(2- θ))^ n:=by
        apply Á _ (by positivity)
        apply pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity)
        calc ∑ a ∈ range K, (θ / 2) ^ (a + 1) ≤ (θ / 2) / (1 - θ / 2) :=
              bh (by positivity) (by linarith) K
          _= θ/(2- θ):=by field_simp
lemma fU {δ:ℝ} (h0:0≤ δ) (h1:δ≤1):δ/2≤ 𝒜 (1+ δ):=by
 have h2:=𝓥 (show 0 < 1+ δ by linarith)
 have h3:δ/2≤1-(1+ δ)⁻¹:=by
  rw [show 1-(1+ δ)⁻¹= δ/(1+ δ) by field_simp; ring]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
 linarith
lemma fT {x:ℝ} (h0:0≤ x) (h1:x≤1/2):𝒝 (-(2* x))≤1- x:=by
 have h2:=𝒰 (2* x)
 rw [𝓴,inv_le_comm₀ (𝒞 _) (by linarith)]
 have:(1- x)⁻¹≤1+2* x:=by
  rw [inv_le_comm₀ (by linarith) (by linarith)]
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith
 linarith
lemma d7 {δ lam : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (hl : 0 ≤ lam) (n : ℕ) :
    ((1+ δ)^ lam)⁻¹*(1/(1- δ^2))^ n≤ 𝒝 (-(lam* δ/2)+2* n* δ^2):=by
  have hd2:0≤ δ^2:=sq_nonneg δ
  have qp3:δ^2≤1/2:=by nlinarith
  have hA:((1+ δ)^ lam)⁻¹≤ 𝒝 (-(lam* δ/2)):=by
    rw [𝓴]
    apply inv_anti₀ (𝒞 _)
    rw [𝒷 (by linarith)]
    apply 𝒠.mpr
    have:=fU h0 (by linarith)
    nlinarith
  have hB : (1/(1- δ^2))^ n≤ 𝒝 (2* n* δ^2):=by
    have h:=fT hd2 qp3
    have h' : 1 / (1 - δ ^ 2) ≤ 𝒝 (2 * δ ^ 2) := by
      rw [div_le_iff₀ (by linarith)]
      have:=𝒞 (2* δ^2)
      calc (1 : ℝ) = 𝒝 (2 * δ ^ 2) * 𝒝 (-(2 * δ ^ 2)) := by
            rw [← 𝒯]; simp
        _≤ 𝒝 (2* δ^2)*(1- δ^2):=Á h this.le
    calc (1 / (1 - δ ^ 2)) ^ n ≤ 𝒝 (2 * δ ^ 2) ^ n :=
          pow_le_pow_left₀ (by rw [one_div]; exact inv_nonneg.mpr (by linarith)) h' n
      _= 𝒝 (2* n* δ^2):=by rw [← 𝓛]; ring_nf
  rw [𝒯]
  have qd:0≤(1/(1- δ^2))^ n :=
    Ð (Õ Ë (by linarith)) n
  exact mul_le_mul hA hB qd (𝒞 _).le
lemma d9 {lam:ℝ} (hl:0≤ lam) {n:ℕ} (hn:1≤ n) :
    ∃ δ:ℝ,0≤ δ∧ δ≤1/2∧ 𝒝 (-(lam* δ/2)+2* n* δ^2)≤ Gn n (lam/8):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  unfold Gn
  rcases le_or_gt lam (4* n) with h | h
  · refine ⟨lam/(8* n),by positivity,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]; linarith
    · have : -(lam*(lam/(8* n))/2)+2* n*(lam/(8* n))^2 ≤ -((lam/8)^2/ n):=by
       have e : -(lam*(lam/(8* n))/2)+2* n*(lam/(8* n))^2 = -(lam^2/(32* n)):=by
          field_simp; ring
       rw [e,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
       nlinarith [sq_nonneg lam]
      have:=𝒠.mpr this
      have:=𝒞 (-(lam/8))
      linarith
  · refine ⟨1/2,by norm_num,Ü,?_⟩
    have : -(lam*(1/2)/2)+2* n*(1/2)^2 ≤ -(lam/8):=by nlinarith
    have:=𝒠.mpr this
    have:=𝒞 (-((lam/8)^2/ n))
    linarith
lemma jz (θ A:ℝ) (hθ:0 < θ) (h2:θ < 2) (n:ℕ) :
  ((θ^2)^ n* A)⁻¹*(θ/(2- θ))^ n= A⁻¹*(1/(θ*(2- θ)))^ n:=by
 have h2':2- θ≠0:=by linarith
 rw [mul_inv,Ø ((θ^2)^ n)⁻¹ A⁻¹,È,← inv_pow,← mul_pow]
 congr 2; field_simp
lemma jo (ρ A:ℝ) (hρ:0 < ρ) (h2:ρ < 2) (n:ℕ) :
  ((ρ^2)^ n/ A)⁻¹*(ρ/(2- ρ))^ n= A*(1/(ρ*(2- ρ)))^ n:=by
 have h2':2- ρ≠0:=by linarith
 rw [inv_div,div_eq_mul_inv,È,← inv_pow,← mul_pow]
 congr 2; field_simp
lemma cF (x:ℝ):1≤ Gn 0 x:=by
 unfold Gn; simp; positivity
lemma g0 (Fs:Finset (Fin n→ ℕ)) {lam:ℝ} (hl:0≤ lam) :
   ∑ f∈ Fs.filter (fun f=>2*(n:ℝ)+ lam≤(Þ f).sum),ß f ≤
     Gn n (lam/8):=by
 rcases 𝒴 n with rfl | hn
 · exact Ä ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
     fun _ _ _=>ř _).trans (br Fs)) (cF _)
 obtain ⟨δ,hδ0,hδ1,qg3⟩:=d9 hl hn
 set θ:=1+ δ
 have hθ0:0 < θ:=by simp only [θ]; linarith
 have hθ1:1≤ θ:=by simp only [θ]; linarith
 have hθ2:θ < 2:=by simp only [θ]; linarith
 have h:=dS (T:=2* n+ lam) hθ0 hθ2 Fs
   (fun f=>2*(n:ℝ)+ lam≤(Þ f).sum) (fun f _ hf=>by
     rw [← 𝒨]; exact 𝒣 hθ1 hf)
 refine h.trans (Ä (le_of_eq ?_) ((d7 hδ0 hδ1 hl n).trans qg3))
 rw [𝓃 hθ0,𝓉 hθ0.le,𝒨,𝔧,
   jz θ _ hθ0 hθ2 n]
 have e:1- δ^2= θ*(2- θ):=by simp only [θ]; ring
 rw [e]
lemma bq (Fs:Finset (Fin n→ ℕ)) {lam:ℝ} (hl:0≤ lam) :
   ∑ f∈ Fs.filter (fun f=>((Þ f).sum:ℝ)≤2* n- lam),ß f ≤
     Gn n (lam/8):=by
 rcases 𝒴 n with rfl | hn
 · exact Ä ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
     fun _ _ _=>ř _).trans (br Fs)) (cF _)
 obtain ⟨δ,hδ0,hδ1,qg3⟩:=d9 hl hn
 set ρ:=1- δ
 have hρ0:0 < ρ:=by simp only [ρ]; linarith
 have hρ1:ρ≤1:=by simp only [ρ]; linarith
 have hρ2:ρ < 2:=by linarith
 have h:=dS (T:=2* n- lam) hρ0 hρ2 Fs
   (fun f=>((Þ f).sum:ℝ)≤2* n- lam) (fun f _ hf=>by
     rw [← 𝒨]; exact ń hρ0 hρ1 hf)
 refine h.trans ?_
 have qbf:(ρ^(2*(n:ℝ)- lam))⁻¹*(ρ/(2- ρ))^ n =
     ρ^ lam*(1/(1- δ^2))^ n:=by
   rw [𝖃 hρ0,𝓉 hρ0.le,𝒨,𝔧,
     jo ρ _ hρ0 hρ2 n]
   have e:1- δ^2= ρ*(2- ρ):=by simp only [ρ]; ring
   rw [e]
 have qe6:ρ^ lam≤((1+ δ)^ lam)⁻¹:=by
   rw [← 𝔨 (by linarith)]
   apply 𝒹 hρ0.le _ hl
   rw [le_inv_comm₀ hρ0 (by linarith)]
   · rw [inv_eq_one_div,le_div_iff₀ hρ0]; simp only [ρ]; nlinarith
 rw [qbf]
 refine Ä ?_ ((d7 hδ0 hδ1 hl n).trans qg3)
 apply Â qe6
 apply Ð; rw [one_div]; apply inv_nonneg.mpr; nlinarith
end À
end Tao_Chernoff

section Tao_GeomSum
open Finset
namespace À
lemma bv {ι κ:Type*} {h:ι→ ℝ} {g:κ→ ℝ} {a b:ℝ} (ha:HasSum h a)
 (hb:HasSum g b) (hs:Ò fun x:ι× κ=>h x.1* g x.2) :
 HasSum (fun x:ι× κ=>h x.1* g x.2) (a* b):=ha.mul hb hs
lemma d6 (n:ℕ):∀ (h:Fin n→ ℕ→ ℝ) (s:Fin n→ ℝ),
   (∀ i a,0≤ h i a)→(∀ i,HasSum (h i) (s i)) →
   HasSum (fun f:Fin n→ ℕ=>∏ i,h i (f i)) (∏ i,s i):=by
 induction n with
 | zero =>
   intro h s _ _
   simp only [Ę,ħ]
   have:=hasSum_fintype (fun _:Fin 0→ ℕ=>(1:ℝ))
   simpa using this
 | succ n ih =>
   intro h s h0 hs
   have ih':HasSum (fun f:Fin n→ ℕ=>∏ i:Fin n,h i.succ (f i)) (∏ i:Fin n,s i.succ) :=
      ih (fun i=>h i.succ) (fun i=>s i.succ) (fun i a=>h0 i.succ a) (fun i=>hs i.succ)
   have qe4:Ò fun x:ℕ×(Fin n→ ℕ)=>h 0 x.1*∏ i:Fin n,h i.succ (x.2 i) :=
      Ò.mul_of_nonneg (f:=h 0) (g:=fun f:Fin n→ ℕ=>∏ i:Fin n,h i.succ (f i))
       (hs 0).summable ih'.summable (fun a=>h0 0 a) (fun f=>prod_nonneg fun i _=>h0 _ _)
   have hm:HasSum (fun x:ℕ×(Fin n→ ℕ)=>h 0 x.1*∏ i:Fin n,h i.succ (x.2 i))
       (s 0*∏ i:Fin n,s i.succ) :=
      bv (h:=h 0) (g:=fun f:Fin n→ ℕ=>∏ i:Fin n,h i.succ (f i))
       (hs 0) ih' qe4
   rw [Fin.prod_univ_succ]
   rw [← Equiv.hasSum_iff (Fin.consEquiv fun _=>ℕ)]
   have key:((fun f:Fin (n+1)→ ℕ=>∏ i,h i (f i))∘(Fin.consEquiv fun _=>ℕ)) =
       fun x:ℕ×(Fin n→ ℕ)=>h 0 x.1*∏ i:Fin n,h i.succ (x.2 i):=by
      funext x
      simp only [𝕇,Fin.prod_univ_succ]
      rfl
   rw [key]
   exact hm
lemma a4:HasSum (fun a:ℕ=>(1/2:ℝ)^(a+1)) 1:=by
 have:=hasSum_geometric_two.mul_left (1/2)
 simp only [Ø (1/2:ℝ),← É] at this
 simpa using this
lemma co {n:ℕ} (f:Fin n→ ℕ) :
  ß f=∏ i,(1/2:ℝ)^(f i+1):=by
 rw [ß,a6]
lemma ϻ (n:ℕ):HasSum (fun f:Fin n→ ℕ=>ß f) 1:=by
 have:=d6 n (fun _ a=>(1/2:ℝ)^(a+1)) (fun _=>1)
  (fun _ _=>by positivity) (fun _=>a4)
 simp only [prod_const_one] at this
 simpa [co] using this
lemma ϫ (n:ℕ):Ò (fun f:Fin n→ ℕ=>ß f) :=
 (ϻ n).summable
lemma Zh {n:ℕ} {F:(Fin n→ ℕ)→ ℝ} (C:ℝ)
  (hF:∀ f,‖F f‖≤ C* ß f):Ò F :=
 Ò.of_norm_bounded ((ϫ n).mul_left C) hF
lemma cM (n:ℕ) (Y:ZMod (3^ n)):0≤ ï n Y :=
 Ú fun f=>by split_ifs <;> [exact ř f; exact Ü]
lemma bk (n:ℕ) (Y:ZMod (3^ n)) :
  Ò (fun f:Fin n→ ℕ=>by
      classical exact if é n (Þ f)= Y then ß f else 0) :=
 Zh 1 fun f=>by
  split_ifs
  · rw [𝓍,Û (ř f),one_mul]
  · simp [ř]
lemma gy (n:ℕ):∑ Y:ZMod (3^ n),ï n Y=1:=by
 classical
 unfold ï
 rw [← Ò.tsum_finsetSum fun Y _=>bk n Y]
 rw [← (ϻ n).tsum_eq]
 congr 1; funext f
 simp
lemma bm (l₁ l₂:List ℕ) :
   è (l₁ ++ l₂)=3^ l₂.length* è l₁+2^ l₁.sum* è l₂:=by
 induction l₁ with
 | nil=>simp [è]
 | cons a l ih =>
   simp only [𝔶,è,List.length_append,ih,𝓷,Ï]
   ring
lemma ϓ (k:ℕ):IsUnit (2:ZMod (3^ k)):=by
 have:𝔑 2 (3^ k):=𝖒 _ (by norm_num)
 simpa using (𝔌 2 this).isUnit
lemma Μ (n:ℕ) (l:List ℕ) :
  é n l*2^ l.sum=(è l:ZMod (3^ n)):=by
 unfold é
 rw [È,𝔟 _ ((ϓ n).pow _),mul_one]
lemma cj {k:ℕ} (l₁ l₂:List ℕ) (hl₂:l₂.length= k) (n:ℕ)
  (hkn:k≤ n) :
  𝒼 (Î 3 hkn) (ZMod (3^ k)) (é n (l₁ ++ l₂)) =
      é k l₂:=by
 have hu:=(ϓ k).pow (l₁ ++ l₂).sum
 rw [← hu.mul_left_inj]
 have h1:=congrArg (𝒼 (Î 3 hkn) (ZMod (3^ k))) (Μ n (l₁ ++ l₂))
 rw [map_mul,map_pow,map_ofNat,map_natCast] at h1
 rw [h1,bm,hl₂,𝔘,Ï]
 push_cast
 rw [show ((3:ZMod (3^ k))^ k)=0 by exact_mod_cast 𝔏 (3^ k),zero_mul,
  zero_add,← Μ k l₂]
 ring
end À
end Tao_GeomSum

section Tao_Sections
open Finset
namespace À
def Ϭ:Prop:=c7→ b6→ ez
def cO:Prop:=𝕺→ b6
lemma Zq (h5:Ϭ) (h6:cO) (h7:𝕺) :
  ó :=
 fe (fO (h5 km (h6 h7)))
def fZ:Prop :=
  ∀ k n:ℕ,(hkn:k≤ n)→∀ Y:ZMod (3^ k),
    ï k Y=∑ Y'∈(univ:Finset (ZMod (3^ n))).filter
      (fun Y'=>𝒼 (Î 3 hkn) (ZMod (3^ k)) Y'= Y),ï n Y'
def bC : Prop :=
  ∀ A : ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n→(9/10:ℝ)* n≤ m →
    ∑ Y : ZMod (3 ^ n), |ï n Y - (3 : ℝ) ^ ((m : ℤ) - n) *
      ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),
        ï n Y'| ≤ C*(m:ℝ)^(-A)
end À
end Tao_Sections

section Tao_Projection
open Finset
namespace À
lemma gZ {j k:ℕ} (g:Fin j→ ℕ) (h:Fin k→ ℕ) :
  (fun i=>Fin.append g h i+1)= Fin.append (fun i=>g i+1) (fun i=>h i+1):=by
 funext i
 refine Fin.addCases (fun a=>?_) (fun b=>?_) i
 · simp [Fin.append_left]
 · simp [Fin.append_right]
lemma ac {j k:ℕ} (g:Fin j→ ℕ) (h:Fin k→ ℕ) :
  Þ (Fin.append g h)= Þ g ++ Þ h:=by
 unfold Þ
 rw [gZ,List.ofFn_fin_append]
lemma aB {j k:ℕ} (g:Fin j→ ℕ) (h:Fin k→ ℕ) :
  ß (Fin.append g h)= ß g* ß h:=by
 unfold ß
 rw [ac,𝔘,Ï]
open Classical in
lemma fc (k n:ℕ) (hkn:k≤ n) (Y:ZMod (3^ k)) :
    ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter
      (fun Y'=>𝒼 (Î 3 hkn) (ZMod (3^ k)) Y'= Y),ï n Y' =
    ∑' f:Fin n→ ℕ,if 𝒼 (Î 3 hkn) (ZMod (3^ k))
      (é n (Þ f))= Y then ß f else 0:=by
  unfold ï
  rw [← Ò.tsum_finsetSum fun Y' _=>bk n Y']
  congr 1; funext f
  by_cases h:𝒼 (Î 3 hkn) (ZMod (3^ k)) (é n (Þ f))= Y
  · rw [if_pos h,𝔜 (é n (Þ f))]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro hb; exact absurd (mem_filter.mpr ⟨mem_univ (é n (Þ f)),h⟩) hb
  · rw [if_neg h]
    refine 𝔉 fun Y' hY'=>?_
    rw [if_neg]
    rintro rfl
    exact h (mem_filter.mp hY').2
lemma bu:fZ:=by
 classical
 intro k n hkn Y
 rw [fc k n hkn]
 obtain ⟨j,rfl⟩:∃ j,n= j+ k:=⟨n- k,by omega⟩
 set φ:(Fin k→ ℕ)→ ℝ:=fun h=>if é k (Þ h)= Y then ß h else 0
    with hφ
 have hφs:HasSum φ (ï k Y):=(bk k Y).hasSum
 have hφ0:∀ h,0≤ φ h:=fun h=>by
    simp only [φ]; split_ifs <;> [exact ř h; exact Ü]
 have qam:HasSum (fun x:(Fin j→ ℕ)×(Fin k→ ℕ)=>ß x.1* φ x.2)
     (1* ï k Y) :=
    bv (h:=fun g:Fin j→ ℕ=>ß g) (g:=φ) (ϻ j) hφs
     (Ò.mul_of_nonneg (f:=fun g:Fin j→ ℕ=>ß g) (g:=φ)
        (ϫ j) hφs.summable (fun g=>ř g) hφ0)
 rw [one_mul] at qam
 rw [← (Fin.appendEquiv j k).tsum_eq,← qam.tsum_eq]
 congr 1; funext x
 obtain ⟨g,h⟩:=x
 have e:(Fin.appendEquiv j k) (g,h)= Fin.append g h:=rfl
 simp only [φ]
 rw [e,ac,cj _ _ (Ų h) _ hkn,aB]
 split_ifs <;> ring
end À
end Tao_Projection

section Tao_Lemma72
open Finset
namespace À
lemma ff {n:ℕ} {l₁ l₂:List ℕ} (q2:l₁.length= l₂.length)
  (qlk:∀ a∈ l₁,1≤ a) (qlp:∀ a∈ l₂,1≤ a) (qg:l₁.sum= l₂.sum)
  (h₁:è l₁ < 3^ n) (h₂:è l₂ < 3^ n)
  (qhc:è l₁ ≡ è l₂ [MOD 3^ n]):l₁= l₂ :=
 gH l₁ l₂ q2 qlk qlp (qhc.eq_of_lt_of_lt h₁ h₂) qg
lemma Zv (θ:ℝ) :
  ‖(1+ 𝓱 (((-2* Real.pi* θ:ℝ):ℂ)* 𝓩))/2‖^2 = 𝔀 (Real.pi* θ)^2:=by
 rw [𝕮,ď,← Ĉ,← ă]
 rw [ċ]
 simp only [Ē,ē,Ĕ,ĕ,Ā, ā,Ą,ć,Č,č, Ė,ė,Ċ]
 norm_num
 have h2:𝔀 (2* Real.pi* θ)=2* 𝔀 (Real.pi* θ)^2-1:=by
  rw [show 2* Real.pi* θ=2*(Real.pi* θ) by ring,Real.cos_two_mul]
 have h3:𝖕 (2* Real.pi* θ)^2=1- 𝔀 (2* Real.pi* θ)^2:=by
  rw [← 𝕊 (2* Real.pi* θ)]; ring
 nlinarith [h2,h3]
lemma gM {θ ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) (hθ:ε < |θ|)
  (hθ' : |θ| ≤ 1/2) :
  ‖(1+ 𝓱 (((-2* Real.pi* θ:ℝ):ℂ)* 𝓩))/2‖≤ 𝒝 (-ε^3):=by
 have hpi:=Ň
 have hpi3:3 < Real.pi:=ň
 have q4:𝔀 (Real.pi* θ)^2≤ 𝔀 (Real.pi* ε)^2:=by
  rw [← Real.cos_abs (Real.pi* θ),abs_mul,abs_of_pos hpi]
  have h0:0≤ 𝔀 (Real.pi * |θ|) :=
   Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_nonneg θ],by nlinarith⟩
  have h1:𝔀 (Real.pi * |θ|)≤ 𝔀 (Real.pi* ε) :=
   Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  exact pow_le_pow_left₀ h0 h1 2
 have hs:2* ε≤ 𝖕 (Real.pi* ε):=by
  have:=Real.mul_le_sin (x:=Real.pi* ε) (by positivity) (by nlinarith)
  have e:2/ Real.pi*(Real.pi* ε)=2* ε:=by field_simp
  linarith
 have hc2:𝔀 (Real.pi* ε)^2≤1-4* ε^2:=by
  have:=𝕊 (Real.pi* ε)
  nlinarith
 have hc3:1-4* ε^2≤ 𝒝 (-ε^3)^2:=by
  rw [← 𝓛]
  have:=𝒰 (↑(2:ℕ) * -ε^3)
  push_cast at this ⊢
  nlinarith [pow_pos qb 3,pow_pos qb 2]
 have hsq:‖(1+ 𝓱 (((-2* Real.pi* θ:ℝ):ℂ)* 𝓩))/2‖^2 ≤ 𝒝 (-ε^3)^2:=by
  rw [Zv]; linarith
 exact (pow_le_pow_iff_left₀ (norm_nonneg _) (𝒞 _).le (by norm_num)).mp hsq
end À
end Tao_Lemma72

section Tao_Fourier
open Finset ComplexConjugate
namespace À
variable {n:ℕ}
abbrev ψ3 (n:ℕ):AddChar (ZMod (3^ n)) ℂ:=ĸ
def Ŗ (h:ZMod (3^ n)→ ℂ) (ξ:ZMod (3^ n)):ℂ :=
 ∑ Y,h Y* ψ3 n (-(ξ* Y))
lemma j3:𝖟 (ZMod (3^ n))=3^ n:=Ľ _
lemma bJ (Y:ZMod (3^ n)) :
  ∑ ξ:ZMod (3^ n),ψ3 n (ξ* Y)= if Y=0 then (3^ n:ℂ) else 0:=by
 rw [AddChar.sum_mulShift Y (Ļ _)]
 split_ifs <;> simp
lemma k8 (x:ZMod (3^ n)):ψ3 n (-x)= conj (ψ3 n x) :=
 AddChar.map_neg_eq_conj _ x
lemma dR (h:ZMod (3^ n)→ ℂ) :
  ∑ ξ,‖Ŗ h ξ‖^2=3^ n*∑ Y,‖h Y‖^2:=by
 have key:∀ z:ℂ,(‖z‖:ℂ)^2= z* conj z:=fun z=>by
  rw [Ď,← 𝕮]; push_cast; rfl
 apply Ć
 push_cast
 simp_rw [key]
 unfold Ŗ
 simp_rw [map_sum,map_mul,← k8,neg_neg,𝓢,𝒱]
 rw [𝔂]
 refine 𝒢 rfl fun Y _=>?_
 rw [𝔂]
 have:∀ Y':ZMod (3^ n),∑ ξ:ZMod (3^ n),h Y* ψ3 n (-(ξ* Y))*(conj (h Y') *
   ψ3 n (ξ* Y'))= h Y* conj (h Y')*(if Y'- Y=0 then (3^ n:ℂ) else 0):=by
  intro Y'
  rw [← bJ,𝒱]
  refine 𝒢 rfl fun ξ _=>?_
  rw [show ξ*(Y'- Y) = -(ξ* Y)+ ξ* Y' by ring,AddChar.map_add_eq_mul]
  ring
 simp_rw [this]
 rw [𝔜 Y]
 · simp; ring
 · intro Y' _ hY'; rw [if_neg (sub_ne_zero.mpr hY')]; simp
 · intro h; exact absurd (mem_univ Y) h
lemma aw {m:ℕ} (ql:m≤ n) (Y Y':ZMod (3^ n)) :
    Y'.val%3^ m= Y.val%3^ m↔((3:ZMod (3^ n))^(n- m))*(Y'- Y)=0:=by
 have qog:3^ m∣3^ n:=Î 3 ql
 set D:=Y'- Y
 have hR:((3:ZMod (3^ n))^(n- m))* D=0↔3^ m∣ D.val:=by
    have e:((3:ZMod (3^ n))^(n- m))* D=((3^(n- m)* D.val:ℕ):ZMod (3^ n)):=by
      push_cast; rw [𝒺]
    rw [e,𝕁]
    have h3:3^(n- m)*3^ m=3^ n:=by rw [← Ï,𝓓 ql]
    constructor
    · intro h
      have h':3^(n- m)*3^ m∣3^(n- m)* D.val:=by rwa [h3]
      exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h'
    · intro h
      have h':3^(n- m)*3^ m∣3^(n- m)* D.val:=𝔤 _ h
      rwa [h3] at h'
 have hL:Y'.val%3^ m= Y.val%3^ m↔3^ m∣ D.val:=by
    rw [← 𝓮,← 𝕁]
    have hc:∀ Z:ZMod (3^ n),((Z.val:ℕ):ZMod (3^ m))= 𝒼 qog _ Z:=by
      intro Z; rw [𝔍,𝔴]
    rw [hc,hc,hc D,map_sub,sub_eq_zero]
 rw [hL,hR]
lemma fk {b k K:ℕ} (hb:0 < b) (hkK:k≤ K) :
    ((range (b^ K)).filter (fun v=>b^ k∣ v)).card= b^(K- k):=by
 have hK:b^ K= b^ k* b^(K- k):=by rw [← Ï,𝕫 hkK]
 have qd:0 < b^ k:=by positivity
 have:(range (b^ K)).filter (fun v=>b^ k∣ v) =
      (range (b^(K- k))).image (fun t=>b^ k* t):=by
    ext v
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hv,t,rfl⟩
      refine ⟨t,?_,rfl⟩
      rw [hK] at hv; exact Nat.lt_of_mul_lt_mul_left hv
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by rw [hK]; exact Nat.mul_lt_mul_of_pos_left ht qd,dvd_mul_right _ _⟩
 rw [this,card_image_of_injective _ (fun t t' h=>𝓠 qd h),
    card_range]
lemma cl (N:ℕ) [NeZero N] (P:ℕ→ Prop) [Ó P] :
    ((univ:Finset (ZMod N)).filter (fun u=>P u.val)).card=((range N).filter P).card:=by
  refine card_bij (fun u _=>u.val) (fun u hu=>?_) (fun u _ u' _ h=>𝔪 N h)
    (fun v hv=>?_)
  · simp only [mem_filter,mem_univ,true_and] at hu
    exact mem_filter.mpr ⟨mem_range.mpr (𝔝 u),hu⟩
  · obtain ⟨hv1,hv2⟩:=mem_filter.mp hv
    refine ⟨(v:ZMod N),?_,?_⟩
    · simp only [mem_filter,mem_univ,true_and]
      rwa [𝕡 (mem_range.mp hv1)]
    · exact 𝕡 (mem_range.mp hv1)
lemma gf {m:ℕ} (ql:m≤ n) (ξ:ZMod (3^ n)) :
    ((univ:Finset (ZMod (3^ n))).filter (fun s=>(3:ZMod (3^ n))^(n- m)* s= ξ)).card =
      if (3:ZMod (3^ n))^ m* ξ=0 then 3^(n- m) else 0:=by
  have h3:(3:ZMod (3^ n))^ m*(3:ZMod (3^ n))^(n- m)=0:=by
    rw [← Ï,𝕫 ql]
    exact_mod_cast 𝔏 (3^ n)
  split_ifs with hξ
  ·
    have qkd:∀ u:ZMod (3^ n),(3:ZMod (3^ n))^(n- m)* u=0↔3^ m∣ u.val:=by
      intro u
      have:=aw ql 0 u
      simp only [𝖂,𝖋,sub_zero] at this
      rw [← this,𝕎]
    have qn7:3^(n- m)∣ ξ.val:=by
      have:=aw (n:=n) (m:=n- m) (𝕯 n m) 0 ξ
      simp only [𝖂,𝖋,sub_zero,Nat.sub_sub_self ql] at this
      rw [𝕎,this]; exact hξ
    obtain ⟨t,ht⟩:=qn7
    set s₀:ZMod (3^ n):=(t:ZMod (3^ n))
    have hs₀:(3:ZMod (3^ n))^(n- m)* s₀= ξ:=by
      rw [← 𝒺 ξ,ht]; push_cast; rfl
    have qgm:(univ:Finset (ZMod (3^ n))).filter
        (fun s=>(3:ZMod (3^ n))^(n- m)* s= ξ) =
        ((univ:Finset (ZMod (3^ n))).filter (fun u=>3^ m∣ u.val)).map
          (addLeftEmbedding s₀):=by
      ext s
      simp only [mem_filter,mem_univ,true_and,mem_map,addLeftEmbedding_apply]
      constructor
      · intro hs
        refine ⟨s- s₀,?_,by ring⟩
        rw [← qkd,mul_sub,hs,hs₀,sub_self]
      · rintro ⟨u,hu,rfl⟩
        rw [mul_add,hs₀,(qkd u).mpr hu,add_zero]
    rw [qgm,card_map,cl,fk (by norm_num) ql]
  · rw [card_eq_zero,filter_eq_empty_iff]
    intro s _ hs
    apply hξ
    rw [← hs,← È,h3,zero_mul]
def Ϩ (m:ℕ) (h:ZMod (3^ n)→ ℂ) (Y:ZMod (3^ n)):ℂ :=
 (3:ℂ)^((m:ℤ)- n) *
  ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),h Y'
lemma g1 {m:ℕ} (ql:m≤ n) (Y Y':ZMod (3^ n)) :
  (if Y'.val%3^ m= Y.val%3^ m then (1:ℂ) else 0) =
      (3^ n:ℂ)⁻¹*∑ s:ZMod (3^ n),ψ3 n (s*((3:ZMod (3^ n))^(n- m)*(Y'- Y))):=by
 rw [bJ]
 by_cases hc:Y'.val%3^ m= Y.val%3^ m
 · rw [if_pos hc,if_pos ((aw ql Y Y').mp hc),
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
 · rw [if_neg hc,if_neg (fun h=>hc ((aw ql Y Y').mpr h)),mul_zero]
lemma jp {m:ℕ} (ql:m≤ n) (h:ZMod (3^ n)→ ℂ) (ξ:ZMod (3^ n)) :
    Ŗ (Ϩ m h) ξ= if (3:ZMod (3^ n))^ m* ξ=0 then Ŗ h ξ else 0:=by
  set c:ZMod (3^ n):=(3:ZMod (3^ n))^(n- m) with hc
  have step1 : Ŗ (Ϩ m h) ξ = (3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ *
      ∑ Y':ZMod (3^ n),h Y'*∑ s:ZMod (3^ n),
        ψ3 n (s* c* Y')*∑ Y:ZMod (3^ n),ψ3 n (Y*(-(s* c+ ξ))):=by
    unfold Ŗ Ϩ
    simp_rw [𝓈]
    have e : ∀ Y Y' : ZMod (3 ^ n), (if Y'.val % 3 ^ m = Y.val % 3 ^ m then h Y' else 0) =
        h Y'*((3^ n:ℂ)⁻¹*∑ s:ZMod (3^ n),ψ3 n (s*(c*(Y'- Y)))):=by
      intro Y Y'
      rw [← g1 ql Y Y']; split_ifs <;> simp
    simp_rw [e]
    simp_rw [𝒱,𝓢]
    rw [𝔂]
    refine 𝒢 rfl fun Y' _=>?_
    rw [𝔂]
    refine 𝒢 rfl fun s _=>?_
    refine 𝒢 rfl fun Y _=>?_
    have : ψ3 n (s * (c * (Y' - Y))) * ψ3 n (-(ξ * Y)) = ψ3 n (s * c * Y') *
        ψ3 n (Y*(-(s* c+ ξ))):=by
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]; congr 1; ring
    calc (3 : ℂ) ^ ((m : ℤ) - n) * (h Y' * ((3 ^ n : ℂ)⁻¹ * ψ3 n (s * (c * (Y' - Y))))) *
          ψ3 n (-(ξ* Y))
        = (3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ * h Y' *
            (ψ3 n (s*(c*(Y'- Y)))* ψ3 n (-(ξ* Y))):=by ring
      _= _:=by rw [this]; ring
  have step2:∀ Y':ZMod (3^ n),(∑ s:ZMod (3^ n),
      ψ3 n (s* c* Y')*∑ Y:ZMod (3^ n),ψ3 n (Y*(-(s* c+ ξ)))) =
      (3 ^ n : ℂ) * ((univ.filter (fun s : ZMod (3 ^ n) => c * s = -ξ)).card : ℂ) *
        ψ3 n (-(ξ* Y')):=by
    intro Y'
    simp_rw [bJ]
    rw [ĳ,Nat.cast_sum,𝓈,𝒱,𝓢]
    refine 𝒢 rfl fun s _=>?_
    by_cases hs:c* s = -ξ
    · have h1 : -(s* c+ ξ)=0:=by rw [Ø s c,hs]; ring
      have h2:s* c* Y' = -(ξ* Y'):=by rw [Ø s c,hs]; ring
      rw [if_pos h1,if_pos hs,h2]; push_cast; ring
    · have h1:¬ (-(s* c+ ξ)=0):=by
        intro h; apply hs; rw [Ø]; linear_combination (-1:ZMod (3^ n))* h
      rw [if_neg h1,if_neg hs]; simp
  rw [step1]
  simp_rw [step2]
  have qfv:=gf (n:=n) ql (-ξ)
  have e0:(3:ZMod (3^ n))^ m * -ξ = -((3:ZMod (3^ n))^ m* ξ):=by ring
  simp only [e0,neg_eq_zero,← hc] at qfv
  rw [qfv]
  unfold Ŗ
  split_ifs with hξ
  · rw [𝒱]
    refine 𝒢 rfl fun Y' _=>?_
    have e3:(3:ℂ)^((m:ℤ)- n)*(3^ n:ℂ)⁻¹*((3^ n:ℂ)*((3^(n- m):ℕ):ℂ))=1:=by
      push_cast
      rw [← Ê (3:ℂ) (n- m),𝒶 ql]
      field_simp
      rw [← zpow_add₀ (by norm_num)]
      ring_nf; simp
    calc (3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ *
          (h Y'*((3^ n:ℂ)*((3^(n- m):ℕ):ℂ)* ψ3 n (-(ξ* Y'))))
        = ((3 : ℂ) ^ ((m : ℤ) - n) * (3 ^ n : ℂ)⁻¹ * ((3 ^ n : ℂ) * ((3 ^ (n - m) : ℕ) : ℂ))) *
            (h Y'* ψ3 n (-(ξ* Y'))):=by ring
      _= h Y'* ψ3 n (-(ξ* Y')):=by rw [e3,one_mul]
  · simp
lemma jQ (h g:ZMod (3^ n)→ ℂ) (ξ:ZMod (3^ n)) :
  Ŗ (fun Y=>h Y- g Y) ξ= Ŗ h ξ- Ŗ g ξ:=by
 unfold Ŗ; rw [← 𝕃]; congr 1; funext Y; ring
lemma fX {m:ℕ} (ql:m≤ n) (h:ZMod (3^ n)→ ℂ) :
  ∑ Y,‖h Y- Ϩ m h Y‖ ≤ 𝓌 (∑ ξ∈(univ:Finset (ZMod (3^ n))).filter
        (fun ξ=>(3:ZMod (3^ n))^ m* ξ≠0),‖Ŗ h ξ‖^2):=by
 set r:ZMod (3^ n)→ ℂ:=fun Y=>h Y- Ϩ m h Y with hr
 have qk9:∀ ξ,Ŗ r ξ= if (3:ZMod (3^ n))^ m* ξ=0 then 0 else Ŗ h ξ:=by
  intro ξ; rw [hr,jQ,jp ql]; split_ifs <;> ring
 have hpl:=dR r
 have qg:∑ ξ,‖Ŗ r ξ‖^2=∑ ξ∈(univ:Finset (ZMod (3^ n))).filter
    (fun ξ=>(3:ZMod (3^ n))^ m* ξ≠0),‖Ŗ h ξ‖^2:=by
  rw [𝓈]; refine 𝒢 rfl fun ξ _=>?_
  rw [qk9]; split_ifs <;> simp_all
 have hcs:(∑ Y,‖r Y‖)^2≤(3^ n:ℝ)*∑ Y,‖r Y‖^2:=by
  have:=Ĝ (univ:Finset (ZMod (3^ n))) (fun _=>(1:ℝ))
    (fun Y=>‖r Y‖)
  simp only [one_mul,one_pow,𝓼,ĭ,j3,
    nsmul_eq_mul,mul_one] at this
  push_cast at this; linarith
 rw [← qg,hpl]
 apply Real.le_sqrt_of_sq_le
 exact hcs
end À
end Tao_Fourier

section Tao_Telescope
open Finset
namespace À
def ŋ {n:ℕ} (m:ℕ) (q:ZMod (3^ n)→ ℝ) (Y:ZMod (3^ n)):ℝ :=
 (3:ℝ)^((m:ℤ)- n) *
  ∑ Y'∈(univ:Finset (ZMod (3^ n))).filter (fun Y'=>Y'.val%3^ m= Y.val%3^ m),q Y'
def û {n:ℕ} (m:ℕ) (q:ZMod (3^ n)→ ℝ):ℝ :=
 ∑ Y,|q Y- ŋ m q Y|
lemma dO:b6↔∀ A:ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n →
 û m (ï n)≤ C*(m:ℝ)^(-A):=Iff.rfl
lemma cD:bC↔∀ A:ℝ,0 < A→∃ C:ℝ,∀ m n:ℕ,1≤ m→ m≤ n →
 (9/10:ℝ)* n≤ m→ û m (ï n)≤ C*(m:ℝ)^(-A):=Iff.rfl
lemma fQ {B k K r:ℕ} (hB:0 < B) (hkK:k≤ K) (hr:r < B^ k) :
    ((range (B^ K)).filter (fun b=>b% B^ k= r)).card= B^(K- k):=by
   have hK:B^ K= B^(K- k)* B^ k:=by rw [← Ï,𝓓 hkK]
   have qd:0 < B^ k:=by positivity
   have:(range (B^ K)).filter (fun b=>b% B^ k= r) =
      (range (B^(K- k))).image (fun q=>q* B^ k+ r):=by
    ext b
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hb,hbr⟩
      refine ⟨b/ B^ k,?_,?_⟩
      · rw [𝕞 qd,← hK]; exact hb
      · have:=𝓰 b (B^ k); rw [hbr] at this; linarith
    · rintro ⟨q,hq,rfl⟩
      refine ⟨?_,?_⟩
      · rw [hK]
        have:q+1≤ B^(K- k):=hq
        nlinarith
      · rw [𝖌,𝔹]; exact 𝓶 hr
   rw [this,card_image_of_injective _ (fun q q' h=>by
    simpa [𝕆 qd] using h),card_range]
lemma cH {n e r:ℕ} (hen:e≤ n) (hr:r < 3^ e) :
  ((univ:Finset (ZMod (3^ n))).filter (fun Y=>Y.val%3^ e= r)).card=3^(n- e):=by
 have h:=cl (3^ n) (fun v=>v%3^ e= r)
 rw [h,fQ (by norm_num) hen hr]
lemma cr {m n:ℕ} (ql:m≤ n) :
  (3:ℝ)^((m:ℤ)- n)*((3^(n- m):ℕ):ℝ)=1:=by
 push_cast
 rw [← Ê (3:ℝ) (n- m),𝒶 ql,← zpow_add₀ (by norm_num)]
 simp
lemma jS {n m:ℕ} (ql:m≤ n) (q:ZMod (3^ n)→ ℝ) :
  ∑ Y,ŋ m q Y=∑ Y,q Y:=by
 unfold ŋ
 rw [← 𝒱]
 simp_rw [𝓈]
 rw [𝔂]
 have:∀ Y':ZMod (3^ n),∑ Y:ZMod (3^ n),
      (if Y'.val%3^ m= Y.val%3^ m then q Y' else 0)=((3^(n- m):ℕ):ℝ)* q Y':=by
  intro Y'
  rw [← 𝓈,𝓼,nsmul_eq_mul]
  congr 2
  have:=cH (n:=n) ql (𝖑 Y'.val (by positivity:0 < 3^ m))
  rw [← this]; congr 1; ext Y; simp [eq_comm]
 simp_rw [this,← 𝒱,← È,cr ql,one_mul]
lemma io {n m:ℕ} {q:ZMod (3^ n)→ ℝ} (hq:∀ Y,0≤ q Y) (Y:ZMod (3^ n)) :
  0≤ ŋ m q Y :=
 Ã (zpow_nonneg (by norm_num) _) (sum_nonneg fun _ _=>hq _)
lemma cY {n m:ℕ} (ql:m≤ n) {q:ZMod (3^ n)→ ℝ} (hq:∀ Y,0≤ q Y) :
  û m q≤2*∑ Y,q Y:=by
 unfold û
 calc ∑ Y,|q Y- ŋ m q Y| ≤ ∑ Y,(q Y+ ŋ m q Y):=by
       refine sum_le_sum fun Y _=>?_
       rw [abs_le]; constructor <;> linarith [hq Y,io (m:=m) hq Y]
  _=2*∑ Y,q Y:=by rw [sum_add_distrib,jS ql]; ring
lemma ck {n m:ℕ} (ql:m≤ n):û m (ï n)≤2:=by
 have:=cY ql (cM n)
 rwa [gy,mul_one] at this
section split
variable {m m' n:ℕ}
lemma aM (qk:m'≤ n) (Y:ZMod (3^ n)) :
  (𝒼 (Î 3 qk) (ZMod (3^ m')) Y).val= Y.val%3^ m':=by
 rw [𝔍,𝔴,𝓽]
lemma da (qk:m'≤ n) (Y Y':ZMod (3^ n)) :
  𝒼 (Î 3 qk) (ZMod (3^ m')) Y' = 𝒼 (Î 3 qk) (ZMod (3^ m')) Y↔ Y'.val%3^ m'= Y.val%3^ m':=by
 rw [← aM qk,← aM qk]
 exact (𝔪 _).eq_iff.symm
lemma aE (qbk:m≤ m') (qk:m'≤ n) (Y:ZMod (3^ n)) :
  (𝒼 (Î 3 qk) (ZMod (3^ m')) Y).val%3^ m= Y.val%3^ m:=by
 rw [aM qk,Nat.mod_mod_of_dvd _ (Î 3 qbk)]
lemma gq (qk:m'≤ n) (Y:ZMod (3^ n)) :
  ŋ m' (ï n) Y=(3:ℝ)^((m':ℤ)- n) *
      ï m' (𝒼 (Î 3 qk) (ZMod (3^ m')) Y):=by
 unfold ŋ
 rw [bu m' n qk]
 congr 2
 ext Y'
 simp only [mem_filter,mem_univ,true_and]
 exact (da qk Y Y').symm
lemma fW (qbk:m≤ m') (qk:m'≤ n) (Y:ZMod (3^ n)) :
    ŋ m (ï n) Y=(3:ℝ)^((m':ℤ)- n) *
      ŋ m (ï m') (𝒼 (Î 3 qk) (ZMod (3^ m')) Y):=by
  classical
  set π:=𝒼 (Î 3 qk) (ZMod (3^ m'))
  unfold ŋ
  have hz:(3:ℝ)^((m:ℤ)- n)=(3:ℝ)^((m':ℤ)- n)*(3:ℝ)^((m:ℤ)- m'):=by
    rw [← zpow_add₀ (by norm_num)]; ring_nf
  rw [hz,È]
  congr 2
  simp_rw [bu m' n qk]
  have ql8:∀ Y'∈(univ:Finset (ZMod (3^ n))).filter
      (fun Y'=>Y'.val%3^ m= Y.val%3^ m),
      π Y'∈(univ:Finset (ZMod (3^ m'))).filter
        (fun Z=>Z.val%3^ m=(π Y).val%3^ m):=by
    intro Y' hY'
    simp only [mem_filter,mem_univ,true_and] at hY' ⊢
    rw [aE qbk qk,aE qbk qk,hY']
  rw [← 𝔰 ql8]
  refine 𝒢 rfl fun Z hZ=>?_
  congr 1
  ext Y'
  simp only [mem_filter,mem_univ,true_and] at hZ ⊢
  constructor
  · rintro ⟨_,h⟩; exact h
  · intro h
    refine ⟨?_,h⟩
    rw [← aE qbk qk Y',h,hZ,aE qbk qk]
lemma fP (qk:m'≤ n) (F:ZMod (3^ m')→ ℝ) :
    ∑ Y:ZMod (3^ n),F (𝒼 (Î 3 qk) (ZMod (3^ m')) Y) =
      ((3^(n- m'):ℕ):ℝ)*∑ Z,F Z:=by
 classical
 set π:=𝒼 (Î 3 qk) (ZMod (3^ m'))
 rw [← 𝔰 (s:=univ) (t:=univ) (g:=π)
    (fun _ _=>mem_univ _),𝒱]
 refine 𝒢 rfl fun Z _=>?_
 have e:∀ Y∈(univ:Finset (ZMod (3^ n))).filter (fun Y=>π Y= Z),F (π Y)= F Z:=by
    intro Y hY; rw [(mem_filter.mp hY).2]
 rw [𝒢 rfl e,𝓼,nsmul_eq_mul]
 congr 2
 rw [← cH (n:=n) qk (𝔝 Z)]
 congr 1; ext Y
 simp only [mem_filter,mem_univ,true_and]
 rw [← aM qk]
 exact ⟨fun h=>by rw [h],fun h=>𝔪 _ h⟩
lemma ja (qbk:m≤ m') (qk:m'≤ n) :
  û m (ï n)≤ û m' (ï n)+ û m (ï m'):=by
 set π:=𝒼 (Î 3 qk) (ZMod (3^ m'))
 have h2:∑ Y,|ŋ m' (ï n) Y- ŋ m (ï n) Y| = û m (ï m'):=by
  simp_rw [gq qk,fW qbk qk,← mul_sub,abs_mul,
   abs_of_pos (zpow_pos (by norm_num:(0:ℝ) < 3) _),← 𝒱]
  rw [fP qk (fun Z => |ï m' Z- ŋ m (ï m') Z|),
   ← È,cr qk,one_mul]
  rfl
 unfold û at h2 ⊢
 rw [← h2,← 𝓐]
 refine sum_le_sum fun Y _=>?_
 calc |ï n Y- ŋ m (ï n) Y|
   = |(ï n Y- ŋ m' (ï n) Y) +
         (ŋ m' (ï n) Y- ŋ m (ï n) Y)| := by ring_nf
  _≤ _:=abs_add_le _ _
end split
lemma fA (h : bC) : b6 := by
  rw [dO]
  rw [cD] at h
  intro A hA
  obtain ⟨C,hC⟩:=h A hA
  set ρ:ℝ:=(19/20:ℝ)^ A with hρ
  have hρ1:ρ < 1:=ł (by norm_num) (by norm_num) hA
  have hρ0:0≤ ρ:=𝒳 (by norm_num) _
  set D:ℝ := |C| / (1- ρ) with hD
  have hD0:0≤ D:=Õ (abs_nonneg _) (by linarith)
  set B:ℝ := |C| + D+2*20^ A with hB
  have hD1:D*(1- ρ) = |C| := by rw [hD]; field_simp [show (1- ρ)≠0 by linarith]
  have rp:∀ x:ℕ,0≤(x:ℝ)^(-A):=fun x=>𝒳 (𝓆 _) _
  have key : ∀ n m : ℕ, 1 ≤ m → m ≤ n →
      û m (ï n)≤ B*(m:ℝ)^(-A)- D*(n:ℝ)^(-A):=by
    intro n
    induction n using 𝒬 with
    | _ n ih =>
    intro m hm1 ql
    have qbr:(0:ℝ) < m:=by exact_mod_cast hm1
    have hnm:(n:ℝ)^(-A)≤(m:ℝ)^(-A) := 𝒲 qbr (by exact_mod_cast ql) (by linarith)
    by_cases qcn:9* n≤10* m
    · have h1:=hC m n hm1 ql (by
        have:((9* n:ℕ):ℝ)≤((10* m:ℕ):ℝ):=by exact_mod_cast qcn
        push_cast at this; linarith)
      have h2:C*(m:ℝ)^(-A) ≤ |C| * (m:ℝ)^(-A) :=
        Â (le_abs_self C) (rp m)
      have h3:D*(n:ℝ)^(-A)≤ D*(m:ℝ)^(-A):=Á hnm hD0
      have h4:0≤2*20^ A*(m:ℝ)^(-A) :=
        Ã (by positivity) (rp m)
      nlinarith
    by_cases q3:n < 20
    · have h1:=ck (n:=n) ql
      have qpu:(m:ℝ)≤20:=by exact_mod_cast (by omega:m≤20)
      have h2:(20:ℝ)^(-A)≤(m:ℝ)^(-A) := 𝒲 qbr qpu (by linarith)
      have h3:(20:ℝ)^ A*(20:ℝ)^(-A)=1:=by
        rw [← 𝓃 (by norm_num)]; simp
      have h4:D*(n:ℝ)^(-A)≤ D*(m:ℝ)^(-A):=Á hnm hD0
      have h5:2≤2*20^ A*(m:ℝ)^(-A):=by
        have:0≤(20:ℝ)^ A:=by positivity
        nlinarith
      have h6:0 ≤ |C| * (m:ℝ)^(-A):=Ã (abs_nonneg _) (rp m)
      nlinarith
    push Not at qcn q3
    set n₁:=(9* n+9)/10 with hn₁
    have qg6:n₁ < n:=by omega
    have qkl:m≤ n₁:=by omega
    have ql7:9* n≤10* n₁:=by omega
    have h19:20* n₁≤19* n:=by omega
    have hIH:=ih n₁ qg6 m hm1 qkl
    have hR:=hC n₁ n (by omega) qg6.le (by
      have:((9* n:ℕ):ℝ)≤((10* n₁:ℕ):ℝ):=by exact_mod_cast ql7
      push_cast at this; linarith)
    have qac:=ja qkl qg6.le
    have qk3:(0:ℝ) < n₁:=by exact_mod_cast (by omega:0 < n₁)
    have hρn : (n : ℝ) ^ (-A) ≤ ρ * (n₁ : ℝ) ^ (-A) := by
      have qh:(20/19:ℝ)* n₁≤ n:=by
        have:((20* n₁:ℕ):ℝ)≤((19* n:ℕ):ℝ):=by exact_mod_cast h19
        push_cast at this; linarith
      calc (n : ℝ) ^ (-A) ≤ ((20 / 19 : ℝ) * n₁) ^ (-A) := 𝒲 (by positivity) qh (by linarith)
        _ = ρ * (n₁ : ℝ) ^ (-A) := by
            rw [𝓿 (by norm_num) qk3.le, hρ, 𝒾 (by norm_num),
              ← 𝔨 (by norm_num)]
            norm_num
    have hCn:C*(n₁:ℝ)^(-A) ≤ |C| * (n₁:ℝ)^(-A) :=
      Â (le_abs_self C) (rp n₁)
    have qb3 : |C| * (n₁:ℝ)^(-A)+ D*(n:ℝ)^(-A)≤ D*(n₁:ℝ)^(-A):=by
      rw [← hD1]
      have:=Á hρn hD0
      nlinarith
    linarith
  refine ⟨B,fun m n hm1 ql=>?_⟩
  have:=key n m hm1 ql
  have:0≤ D*(n:ℝ)^(-A):=Ã hD0 (rp n)
  linarith
end À
end Tao_Telescope

section Tao_Sec6Event
open Finset
namespace À
variable {n:ℕ}
def õ (f:Fin n→ ℕ):List ℕ:=(Þ f).reverse
lemma gj (f:Fin n→ ℕ):(õ f).length= n:=by
 simp [õ,Ų]
lemma ah (f:Fin n→ ℕ):(õ f).sum=(Þ f).sum:=𝓾 _
lemma iH {f:Fin n→ ℕ} {x:ℕ}:x∈ Þ f↔∃ i,f i+1= x:=by
 simp [Þ,𝖅]
lemma ig {f:Fin n→ ℕ} {x:ℕ}:x∈ õ f↔∃ i,f i+1= x:=by
 rw [õ,List.mem_reverse,iH]
lemma cg {j i:ℕ} (g:Fin j→ ℕ) (h:Fin i→ ℕ) :
  (õ (Fin.append g h)).take i= õ h:=by
 show ((Þ (Fin.append g h)).reverse).take i=(Þ h).reverse
 rw [ac,List.reverse_append,𝕼 (by simp [Ų])]
lemma Š (P:(Fin n→ ℕ)→ Prop) {_:Ó P} :
  Ò fun f=>if P f then ß f else 0 :=
 Zh 1 fun f=>by
  split_ifs
  · rw [𝓍,Û (ř f),one_mul]
  · simp [ř]
lemma Ů (P:Prop) {_:Decidable P} (f:Fin n→ ℕ) :
  0≤ if P then ß f else 0:=by
 split_ifs <;> [exact ř f; exact Ü]
lemma f1 (P:(Fin n→ ℕ)→ Prop) {_:Ó P} :
  ∑' f,(if P f then ß f else 0)≤1:=by
 rw [← (ϻ n).tsum_eq]
 refine Ò.tsum_le_tsum (fun f=>?_) (Š P) (ϫ n)
 split_ifs <;> [exact Ü; exact ř f]
lemma j7 (j i:ℕ) (Q:List ℕ→ Prop) [Ó Q] :
    ∑' f:Fin (j+ i)→ ℕ,(if Q ((õ f).take i) then ß f else 0) =
      ∑' h:Fin i→ ℕ,if Q (õ h) then ß h else 0:=by
  set φ:(Fin i→ ℕ)→ ℝ:=fun h=>if Q (õ h) then ß h else 0 with hφ
  have hφs:HasSum φ (∑' h,φ h):=(Š (fun h=>Q (õ h))).hasSum
  have hφ0:∀ h,0≤ φ h:=fun h=>Ů _ h
  have qam:HasSum (fun x:(Fin j→ ℕ)×(Fin i→ ℕ)=>ß x.1* φ x.2)
      (1*∑' h,φ h) :=
    bv (h:=fun g:Fin j→ ℕ=>ß g) (g:=φ) (ϻ j) hφs
      (Ò.mul_of_nonneg (f:=fun g:Fin j→ ℕ=>ß g) (g:=φ)
        (ϫ j) hφs.summable (fun g=>ř g) hφ0)
  rw [one_mul] at qam
  rw [← (Fin.appendEquiv j i).tsum_eq,← qam.tsum_eq]
  congr 1; funext x
  obtain ⟨g,h⟩:=x
  have e:(Fin.appendEquiv j i) (g,h)= Fin.append g h:=rfl
  simp only [φ]
  rw [e,cg,aB]
  split_ifs <;> ring
lemma e9 (n i:ℕ) (hi:i≤ n) (Q:List ℕ→ Prop) [Ó Q] :
  ∑' f:Fin n→ ℕ,(if Q ((õ f).take i) then ß f else 0) =
      ∑' h:Fin i→ ℕ,if Q (õ h) then ß h else 0:=by
 obtain ⟨j,rfl⟩:∃ j,n= j+ i:=⟨n- i,by omega⟩
 exact j7 j i Q
lemma g9 {S M i:ℕ} (h:2^(S+ M+2* i) < 15^ i) :
  (S:ℝ)≤2* i-((i:ℝ)/16+ M):=by
 have h1:2^(16*(S+ M+2* i)) < 2^(63* i):=by
  calc 2^(16*(S+ M+2* i))=(2^(S+ M+2* i))^16:=by rw [← pow_mul,Ø]
      _ < (15^ i)^16:=Nat.pow_lt_pow_left h (by norm_num)
      _=(15^16)^ i:=by rw [← pow_mul,← pow_mul,Ø]
      _≤(2^63)^ i:=𝔈 (by norm_num) i
      _=2^(63* i):=by rw [← pow_mul,Ø]
 have h2:16*(S+ M+2* i) < 63* i:=by
  by_contra hc
  exact absurd h1 (not_lt.mpr (𝓄 (by norm_num) (not_lt.mp hc)))
 have h3:((16*(S+ M+2* i):ℕ):ℝ) < ((63* i:ℕ):ℝ):=by exact_mod_cast h2
 push_cast at h3; linarith
lemma k1 {i M:ℕ} (hi:1≤ i) :
  Gn i (((i:ℝ)/16+ M)/8)≤2* 𝒝 (-(M:ℝ)/512):=by
 unfold Gn
 have qiu:(0:ℝ) < i:=by exact_mod_cast hi
 have hM:(0:ℝ)≤ M:=𝓆 M
 have h1:𝒝 (-((((i:ℝ)/16+ M)/8)^2/ i))≤ 𝒝 (-(M:ℝ)/512):=by
  apply 𝒠.mpr
  have:(M:ℝ)/512≤(((i:ℝ)/16+ M)/8)^2/ i:=by
      rw [le_div_iff₀ qiu]
      nlinarith [sq_nonneg ((i:ℝ)/16- M),Ã qiu.le hM]
  linarith
 have h2:𝒝 (-(((i:ℝ)/16+ M)/8))≤ 𝒝 (-(M:ℝ)/512):=by
  apply 𝒠.mpr; linarith
 linarith
lemma il (n i M:ℕ) (hi1:1≤ i) (hi:i≤ n) :
   ∑' f:Fin n→ ℕ,(if 2^(((õ f).take i).sum+ M+2* i) < 15^ i
      then ß f else 0)≤2* 𝒝 (-(M:ℝ)/512):=by
  have key:=e9 n i hi (fun P=>2^(P.sum+ M+2* i) < 15^ i)
  beta_reduce at key
  rw [key]
  refine 𝕉 (fun h=>Ů _ h) fun s=>?_
  calc ∑ h∈ s,(if 2^((õ h).sum+ M+2* i) < 15^ i then ß h else 0)
      ≤ ∑ h∈ s.filter (fun h=>((Þ h).sum:ℝ)≤2* i-((i:ℝ)/16+ M)),
          ß h:=by
        rw [𝓈]
        refine sum_le_sum fun h _=>?_
        split_ifs with h1 h2
        · exact Ü
        · exact absurd (g9 (by rwa [ah] at h1)) h2
        · exact ř h
        · exact Ü
   _≤ Gn i (((i:ℝ)/16+ M)/8):=bq s (by positivity)
   _≤ _:=k1 hi1
lemma ic (M:ℕ) :
  HasSum (fun a:ℕ=>if M < a+1 then (1/2:ℝ)^(a+1) else 0) ((1/2)^ M):=by
 have h:=a4.mul_left ((1/2:ℝ)^ M)
 rw [mul_one] at h
 refine (hasSum_nat_add_iff' M).mp ?_
 have e1:∑ a∈ range M,(if M < a+1 then (1/2:ℝ)^(a+1) else 0)=0 :=
  sum_eq_zero fun a ha=>by rw [if_neg]; simp at ha; omega
 rw [e1,sub_zero]
 have e2:(fun a:ℕ=>(1/2:ℝ)^ M*(1/2)^(a+1)) =
      fun a=>(fun a:ℕ=>if M < a+1 then (1/2:ℝ)^(a+1) else 0) (a+ M):=by
  funext a; simp only; rw [if_pos (by omega)]; ring
 rw [e2] at h; exact h
lemma iY (n M:ℕ) (c:Fin n) :
   ∑' f:Fin n→ ℕ,(if M < f c+1 then ß f else 0)=(1/2)^ M:=by
 classical
 have h:=d6 n
   (fun i a=>if i= c then (if M < a+1 then (1/2:ℝ)^(a+1) else 0)
      else (1/2)^(a+1))
   (fun i=>if i= c then (1/2)^ M else 1)
   (by intro i a; split_ifs <;> positivity)
   (by intro i; split_ifs; exact ic M; exact a4)
 simp only [ĥ,ĩ,if_true] at h
 rw [← h.tsum_eq]
 congr 1; funext f
 rw [co]
 split_ifs with hf
 · refine Ĩ rfl fun i _=>?_
   by_cases hi:i= c
   · subst hi; simp [hf]
   · simp [hi]
 · exact (Ħ (mem_univ c) (by simp [hf])).symm
lemma fI (M:ℕ):(1/2:ℝ)^ M≤ 𝒝 (-(M:ℝ)/512):=by
 rw [← 𝒨,𝒷 (by norm_num)]
 apply 𝒠.mpr
 have h2:=𝔎
 have:𝒜 (1/2) = -𝒜 2:=by rw [one_div,Real.log_inv]
 rw [this]
 have hM:(0:ℝ)≤ M:=𝓆 M
 nlinarith
def 𝖘 (n M:ℕ) (f:Fin n→ ℕ):Prop :=
 (∀ i,1≤ i→ i≤ n→15^ i≤2^(((õ f).take i).sum+ M+2* i)) ∧
    ∀ c,f c+1≤ M
open Classical in
lemma jH (n M : ℕ) :
    ∑' f : Fin n → ℕ, (if ¬ 𝖘 n M f then ß f else 0) ≤
      3* n* 𝒝 (-(M:ℝ)/512):=by
  classical
  set B1 : ℕ → (Fin n → ℕ) → ℝ := fun i f =>
    if 2^(((õ f).take i).sum+ M+2* i) < 15^ i then ß f else 0 with hB1
  set B2 : Fin n → (Fin n → ℕ) → ℝ := fun c f =>
    if M < f c+1 then ß f else 0 with hB2
  have qkw:∀ i,Ò (B1 i):=fun i=>Š _
  have qk1:∀ c,Ò (B2 c):=fun c=>Š _
  have qjb:∀ i f,0≤ B1 i f:=fun i f=>Ů _ f
  have qi7:∀ c f,0≤ B2 c f:=fun c f=>Ů _ f
  have hpt:∀ f,(if ¬ 𝖘 n M f then ß f else 0) ≤
      ∑ i∈ Icc 1 n,B1 i f+∑ c,B2 c f:=by
    intro f
    have h0:0≤∑ i∈ Icc 1 n,B1 i f:=sum_nonneg fun i _=>qjb i f
    have h0':0≤∑ c,B2 c f:=sum_nonneg fun c _=>qi7 c f
    by_cases hE':𝖘 n M f
    · rw [if_neg (not_not.mpr hE')]; linarith
    · rw [if_pos hE']
      have hE:=hE'
      unfold 𝖘 at hE
      rw [not_and_or] at hE
      rcases hE with hE | hE
      · push Not at hE
        obtain ⟨i,hi1,hin,hi⟩:=hE
        have:B1 i f= ß f:=by simp only [B1]; rw [if_pos hi]
        have:=single_le_sum (fun i _=>qjb i f) (mem_Icc.mpr ⟨hi1,hin⟩)
        linarith
      · push Not at hE
        obtain ⟨c,hc⟩:=hE
        have:B2 c f= ß f:=by simp only [B2]; rw [if_pos hc]
        have:=single_le_sum (fun c _=>qi7 c f) (mem_univ c)
        linarith
  have hs1:Ò fun f=>∑ i∈ Icc 1 n,B1 i f:=summable_sum fun i _=>qkw i
  have hs2:Ò fun f=>∑ c,B2 c f:=summable_sum fun c _=>qk1 c
  calc _ ≤ ∑' f, (∑ i ∈ Icc 1 n, B1 i f + ∑ c, B2 c f) :=
        Ò.tsum_le_tsum hpt (Š _) (hs1.add hs2)
    _ = ∑ i ∈ Icc 1 n, ∑' f, B1 i f + ∑ c, ∑' f, B2 c f := by
        rw [Ò.tsum_add hs1 hs2, Ò.tsum_finsetSum fun i _ => qkw i,
          Ò.tsum_finsetSum fun c _=>qk1 c]
    _ ≤ ∑ i ∈ Icc 1 n, 2 * 𝒝 (-(M : ℝ) / 512) + ∑ c : Fin n, 𝒝 (-(M : ℝ) / 512) := by
        refine Ñ (sum_le_sum fun i hi=>?_) (sum_le_sum fun c _=>?_)
        · obtain ⟨hi1,hin⟩:=mem_Icc.mp hi
          exact il n i M hi1 hin
        · simp only [B2]; rw [iY]; exact fI M
    _ = 3 * n * 𝒝 (-(M : ℝ) / 512) := by
        simp only [sum_const,𝕚,card_univ,𝖞,nsmul_eq_mul]
        rw [show n+1-1= n by omega]; ring
def Ū (T M k l:ℕ) (P:List ℕ):Prop :=
 (P.take k).sum≤ T∧ T < P.sum∧ P.sum= l ∧
    (∀ i,1≤ i→ i≤ P.length→15^ i≤2^((P.take i).sum+ M+2* i))∧∀ x∈ P,x≤ M
lemma X0 {L:List ℕ} {i i':ℕ} (h:i≤ i'):(L.take i).sum≤(L.take i').sum:=by
 have:L.take i=(L.take i').take i:=by rw [𝔞,min_eq_left h]
 rw [this]
 exact (𝕲 _ _).sum_le_sum (fun _ _=>𝓲 _)
lemma g5 (L:List ℕ) (i:ℕ):(L.take i).sum≤ L.sum :=
 (𝕲 _ _).sum_le_sum (fun _ _=>𝓲 _)
lemma i7 {T M k l k' l':ℕ} {L:List ℕ} (h:Ū T M k l (L.take (k+1)))
  (h':Ū T M k' l' (L.take (k'+1))):k= k'∧ l= l':=by
 obtain ⟨h1,h2,h3, -, -⟩:=h
 obtain ⟨h1',h2',h3', -, -⟩:=h'
 rw [𝔞,min_eq_left (by omega)] at h1 h1'
 have hk:k= k':=by
  by_contra qs
  rcases Nat.lt_or_gt_of_ne qs with q9 | q9
  · have:=X0 (L:=L) (show k+1≤ k' by omega); omega
  · have:=X0 (L:=L) (show k'+1≤ k by omega); omega
 subst hk
 exact ⟨rfl,by omega⟩
lemma fM {L:List ℕ} {M:ℕ} (hL:∀ x∈ L,x≤ M) (k:ℕ) :
  (L.take (k+1)).sum≤(L.take k).sum+ M:=by
 rw [List.take_add_one,𝔘]
 have:(L[k]?.toList).sum≤ M:=by
  cases h:L[k]? with
  | none=>simp
  | some x=>simpa using hL x (List.mem_of_getElem? h)
 omega
lemma fz {n i:ℕ} (hi:1≤ i) (h:15^ i≤3^ n*4^ i):25* i < 21* n:=by
 by_contra hc
 push Not at hc
 have h2:(15^21)^ i≤(3^25*4^21)^ i:=by
  calc (15^21)^ i=(15^ i)^21:=by rw [← pow_mul,← pow_mul,Ø]
      _≤(3^ n*4^ i)^21:=𝔈 h 21
      _=3^(21* n)*4^(21* i):=by rw [mul_pow,← pow_mul,← pow_mul,Ø n,Ø i]
      _≤3^(25* i)*4^(21* i):=𝔣 _ (𝓄 (by norm_num) hc)
      _=(3^25*4^21)^ i:=by rw [mul_pow,← pow_mul,← pow_mul]
 have:=(𝕍 (by omega:i≠0)).mp h2
 norm_num at this
lemma gJ {n M T:ℕ} (hL:T+2* M+1= Nat.log 2 (3^ n)) :
  2^(T+ M)≤3^ n :=
 Ä (𝓄 (by norm_num) (by omega))
  (𝕨 2 (by positivity))
lemma gK {n M T:ℕ} (hn:1≤ n) (hL:T+2* M+1= Nat.log 2 (3^ n))
   {L:List ℕ} (q2:L.length= n)
   (qcq:∀ i,1≤ i→ i≤ n→15^ i≤2^((L.take i).sum+ M+2* i))
   (hel:∀ x∈ L,x≤ M) :
   ∃ k l,k+1≤ n∧25* k < 21* n∧ T < l∧ l≤ T+ M∧ Ū T M k l (L.take (k+1)):=by
 classical
 have hT:=gJ hL
 have bound15:∀ i,1≤ i→ i≤ n→(L.take i).sum≤ T→25* i < 21* n:=by
   intro i hi1 hin hs
   apply fz hi1
   calc 15^ i≤2^((L.take i).sum+ M+2* i):=qcq i hi1 hin
     _≤2^(T+ M+2* i):=𝓄 (by norm_num) (by omega)
     _=2^(T+ M)*4^ i:=by rw [Ï,pow_mul]; norm_num
     _≤3^ n*4^ i:=𝔣 _ hT
 have qcs:T < (L.take (n-1+1)).sum:=by
   rw [𝓓 hn]
   by_contra hc
   push Not at hc
   have:=bound15 n hn Ü hc
   omega
 have qo:∃ i,T < (L.take (i+1)).sum:=⟨n-1,qcs⟩
 set k:=𝓻 qo with hk
 have qfl:T < (L.take (k+1)).sum:=𝔁 qo
 have hkn:k≤ n-1:=𝕄 qo qcs
 have hTk:(L.take k).sum≤ T:=by
   rcases 𝒴 k with h0 | qd
   · rw [h0]; simp
   · have:=𝔋 qo (show k-1 < k by omega)
     rw [𝓓 qd] at this
     omega
 refine ⟨k,(L.take (k+1)).sum,by omega,?_,qfl,?_,?_⟩
 · rcases 𝒴 k with h0 | qd
   · rw [h0]; omega
   · exact bound15 k qd (by omega) hTk
 · have:=fM hel k; omega
 · refine ⟨?_,qfl,rfl,?_,?_⟩
   · rw [𝔞,min_eq_left (by omega)]; exact hTk
   · intro i hi1 hi
     rw [List.length_take] at hi
     rw [𝔞,min_eq_left (by omega)]
     exact qcq i hi1 (by omega)
   · intro x hx
     exact hel x (List.mem_of_mem_take hx)
lemma jD {n M:ℕ} {f:Fin n→ ℕ} (hE:𝖘 n M f):∀ x∈ õ f,x≤ M:=by
 intro x hx
 obtain ⟨c,rfl⟩:=ig.mp hx
 exact hE.2 c
end À
end Tao_Sec6Event

section Tao_Sec6Fourier
open Finset ComplexConjugate
namespace À
lemma cL (n:ℕ) (l₁ l₂:List ℕ) :
  é n (l₁ ++ l₂) =
      3^ l₂.length* é n l₁*((2:ZMod (3^ n))^ l₂.sum)⁻¹+ é n l₂:=by
 have hu:=(ϓ n).pow (l₁ ++ l₂).sum
 rw [← hu.mul_left_inj,Μ,bm,𝔘,Ï]
 have h2:((2:ZMod (3^ n))^ l₂.sum)⁻¹*2^ l₂.sum=1 := 𝔟 _ ((ϓ n).pow _)
 push_cast
 rw [← Μ n l₁,← Μ n l₂]
 linear_combination (-(3^ l₂.length* é n l₁*2^ l₁.sum):ZMod (3^ n))* h2
lemma gg {e n:ℕ} (hen:e≤ n) (l:List ℕ) :
  𝒼 (Î 3 hen) (ZMod (3^ e)) (é n l)= é e l:=by
 have hu:=(ϓ e).pow l.sum
 rw [← hu.mul_left_inj]
 have h1:=congrArg (𝒼 (Î 3 hen) (ZMod (3^ e))) (Μ n l)
 rw [map_mul,map_pow,map_ofNat,map_natCast] at h1
 rw [h1,Μ]
lemma ϕ (n:ℕ) (x:ZMod (3^ n)):‖ψ3 n x‖=1:=Circle.norm_coe _
lemma dF (n k:ℕ) :
  ψ3 n (k:ZMod (3^ n))= 𝓱 (2* Real.pi* 𝓩* k/(3^ n:ℂ)):=by
 have:=𝔦 (N:=3^ n) (k:ℤ)
 push_cast at this
 exact this
lemma gW {e n:ℕ} (hen:e≤ n) (y:ZMod (3^ n)) :
  ψ3 n ((3:ZMod (3^ n))^(n- e)* y) =
      ψ3 e (𝒼 (Î 3 hen) (ZMod (3^ e)) y):=by
 rw [𝔍,𝔴]
 have:(3:ZMod (3^ n))^(n- e)* y=((3^(n- e)* y.val:ℕ):ZMod (3^ n)):=by
  push_cast; rw [𝒺]
 rw [this,dF,dF]
 congr 1
 have h3:(3:ℂ)^ n=3^(n- e)*3^ e:=by rw [← Ï,𝓓 hen]
 rw [h3]
 push_cast
 field_simp
lemma iN (e:ℕ) (ζ Z:ZMod (3^ e)) :
  ψ3 e (-(ζ* Z)) = 𝓱 (-2* Real.pi* 𝓩*((ζ.val* Z.val:ℕ):ℂ)/(3^ e:ℂ)):=by
 have : -(ζ* Z)=(((-((ζ.val* Z.val:ℕ):ℤ)):ℤ):ZMod (3^ e)):=by
  push_cast; rw [𝒺,𝒺]
 rw [this,ψ3,𝔦]
 push_cast
 ring_nf
lemma dl (e:ℕ) (ζ:ZMod (3^ e)) :
  𝕹 e ζ=∑' f:Fin e→ ℕ,(ß f:ℂ)* ψ3 e (-(ζ* é e (Þ f))):=by
 unfold 𝕹
 congr 1; funext f
 rw [iN]
lemma de {N:ℕ} (F:(Fin N→ ℕ)→ ℂ) (hF:∀ f,‖F f‖≤1) (f:Fin N→ ℕ) :
  ‖(ß f:ℂ)* F f‖≤ ß f:=by
 rw [norm_mul,𝓭,𝓍,Û (ř f)]
 exact mul_le_of_le_one_right (ř f) (hF f)
lemma az {N:ℕ} (F:(Fin N→ ℕ)→ ℂ) (hF:∀ f,‖F f‖≤1) :
  Ò fun f=>‖(ß f:ℂ)* F f‖ :=
 Ò.of_nonneg_of_le (fun _=>norm_nonneg _) (de F hF) (ϫ N)
lemma Zr {N:ℕ} (P:(Fin N→ ℕ)→ Prop) [Ó P]
  (F:(Fin N→ ℕ)→ ℂ) (hF:∀ f,‖F f‖≤1) :
  Ò fun f=>‖if P f then (ß f:ℂ)* F f else 0‖:=by
 refine Ò.of_nonneg_of_le (fun _=>norm_nonneg _) (fun f=>?_) (ϫ N)
 split_ifs
 · exact de F hF f
 · simp [ř]
lemma gn (N:ℕ):∑' f:Fin N→ ℕ,(ß f:ℂ)=1:=by
 rw [← 𝕔,(ϻ N).tsum_eq,ą]
lemma ke (d e:ℕ) (ζ:ZMod (3^ e)) :
  ∑' g:Fin (d+ e)→ ℕ,(ß g:ℂ)* ψ3 e (-(ζ* é e (Þ g))) =
      𝕹 e ζ:=by
 rw [dl]
 set F:(Fin e→ ℕ)→ ℂ:=fun h=>(ß h:ℂ)* ψ3 e (-(ζ* é e (Þ h)))
 have hF:Ò fun h=>‖F h‖ :=
  az (fun h=>ψ3 e (-(ζ* é e (Þ h)))) (fun _=>(ϕ _ _).le)
 have hW:Ò fun g:Fin d→ ℕ=>‖(ß g:ℂ)‖:=by
  have:=az (N:=d) (fun _=>1) (fun _=>by simp)
  simpa using this
 have qam:=tsum_mul_tsum_of_summable_norm hW hF
 rw [gn,one_mul] at qam
 rw [qam,← (Fin.appendEquiv d e).tsum_eq]
 congr 1; funext x
 obtain ⟨g,h⟩:=x
 have e1:(Fin.appendEquiv d e) (g,h)= Fin.append g h:=rfl
 have e2:é e (Þ g ++ Þ h)= é e (Þ h):=by
  have:=cj (Þ g) (Þ h) (Ų h) e Ü
  rwa [𝔍,ļ] at this
 simp only [F]
 rw [e1,ac,e2,aB]
 push_cast; ring
lemma Ze {e:ℕ} (he:1≤ e) {z:ZMod (3^ e)} (hz:IsUnit z) :
  ¬ 3∣ z.val:=by
 intro h3
 have hc:=(𝕅 z.val (3^ e)).mp (by rwa [𝒺])
 have:𝔑 3 (3^ e):=𝖔 h3 hc
 rw [Nat.coprime_pow_right_iff (by omega)] at this
 norm_num at this
lemma Zg {e v:ℕ} (hv:¬ 3∣ v):IsUnit (v:ZMod (3^ e)):=by
 rw [𝕅]
 exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hv).symm.pow_right e
lemma fj (n l:ℕ):IsUnit ((2:ZMod (3^ n))^ l)⁻¹ :=
 IsUnit.of_mul_eq_one _ (𝔟 _ ((ϓ n).pow l))
def ce (C A':ℝ):Prop :=
 ∀ e:ℕ,1≤ e→∀ ζ:ZMod (3^ e),¬ (3∣ ζ.val)→‖𝕹 e ζ‖≤ C*(e:ℝ)^(-A')
lemma gz {C A':ℝ} (H:ce C A') {j₀ j n' K l:ℕ} (hj:j₀= j+ n')
    (hn':1≤ n') (v:ℕ) (hv:¬ 3∣ v) (ξ:ZMod (3^(j₀+ K)))
    (hξ:ξ=3^ j*(v:ZMod (3^(j₀+ K)))) :
    ‖∑' g:Fin j₀→ ℕ,(ß g:ℂ)* ψ3 (j₀+ K)
      (-(ξ*(3^ K* é (j₀+ K) (Þ g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹)))‖ ≤
      C*(n':ℝ)^(-A'):=by
  subst hj hξ
  have qh:n'≤ j+ n'+ K:=by omega
  set π:=𝒼 (Î 3 qh) (ZMod (3^ n'))
  set u:ZMod (3^(j+ n'+ K)):=((2:ZMod (3^(j+ n'+ K)))^ l)⁻¹
  set ζ:ZMod (3^ n'):=(v:ZMod (3^ n'))* π u with hζ
  have hpt:∀ g:Fin (j+ n')→ ℕ,
      ψ3 (j+ n'+ K) (-((3:ZMod (3^(j+ n'+ K)))^ j*(v:ZMod (3^(j+ n'+ K))) *
        (3^ K* é (j+ n'+ K) (Þ g)* u))) =
      ψ3 n' (-(ζ* é n' (Þ g))):=by
    intro g
    have e1 : -((3:ZMod (3^(j+ n'+ K)))^ j*(v:ZMod (3^(j+ n'+ K))) *
        (3^ K* é (j+ n'+ K) (Þ g)* u)) =
        (3:ZMod (3^(j+ n'+ K)))^(j+ n'+ K- n') *
          (-((v:ZMod (3^(j+ n'+ K)))* u* é (j+ n'+ K) (Þ g))):=by
      rw [show j+ n'+ K- n'= j+ K by omega,Ï (3:ZMod (3^(j+ n'+ K))) j K]; ring
    rw [e1,gW qh]
    congr 1
    rw [map_neg,map_mul,map_mul,map_natCast,gg qh,hζ,È]
  simp_rw [hpt]
  rw [ke j n' ζ]
  refine H n' hn' ζ (Ze hn' ?_)
  exact (Zg hv).mul ((fj _ l).map π)
lemma e6 {N n:ℕ} (P:(Fin N→ ℕ)→ Prop) [Ó P]
    (V:(Fin N→ ℕ)→ ZMod (3^ n)) (ξ:ZMod (3^ n)) :
    Ŗ (fun Y=>((∑' f,if P f∧ V f= Y then ß f else 0:ℝ):ℂ)) ξ =
      ∑' f,if P f then (ß f:ℂ)* ψ3 n (-(ξ* V f)) else 0:=by
  classical
  unfold Ŗ
  simp_rw [𝕔,← tsum_mul_right]
  rw [← Ò.tsum_finsetSum]
  · congr 1; funext f
    by_cases hP:P f
    · simp only [hP,true_and,if_true]
      rw [𝔜 (V f)]
      · simp
      · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
      · intro h; exact absurd (mem_univ _) h
    · simp [hP]
  · intro Y _
    refine Ò.of_norm_bounded (ϫ N) fun f=>?_
    rw [norm_mul,ϕ,mul_one]
    split_ifs
    · rw [𝓭,𝓍,Û (ř f)]
    · simp [ř]
lemma fD (P:List ℕ) :
   è P.reverse=∑ j∈ range P.length,3^ j*2^(P.sum-(P.take (j+1)).sum):=by
 induction P with
 | nil=>simp [è]
 | cons x P ih =>
   rw [𝕳,bm,ih]
   have h1:è [x]=1:=by simp [è]
   have h2:[x].length=1:=rfl
   have hl:(x :: P).length= P.length+1:=rfl
   rw [h1,h2,𝓾,hl,𝓗]
   simp only [𝓷,List.take_succ_cons,List.take_zero,𝖉,add_zero,
      Nat.add_sub_add_left,𝕏,pow_zero,one_mul,mul_one,pow_one]
   rw [𝒱]
   congr 1
   refine 𝒢 rfl fun j _=>?_
   rw [É]; ring
lemma f0 (P:List ℕ) (M:ℕ)
    (hP:∀ i,1≤ i→ i≤ P.length→15^ i≤2^((P.take i).sum+ M+2* i)) :
    (è P.reverse:ℝ)≤4/3*2^(P.sum+ M):=by
  rw [fD]
  push_cast
  have qj : ∀ j ∈ range P.length, (3 : ℝ) ^ j * 2 ^ (P.sum - (P.take (j + 1)).sum) ≤
      2^(P.sum+ M)*(4/15*(4/5)^ j):=by
    intro j hj
    have qp:=mem_range.mp hj
    have hc:=hP (j+1) (by omega) (by omega)
    have hc':(15:ℝ)^(j+1)≤2^((P.take (j+1)).sum+ M+2*(j+1)):=by
      exact_mod_cast hc
    set σ:=(P.take (j+1)).sum
    have hσ:σ≤ P.sum:=g5 P (j+1)
    have h2:(2:ℝ)^(P.sum- σ)*2^ σ=2^ P.sum:=by rw [← Ï,𝓓 hσ]
    have qd:(0:ℝ) < 2^ σ:=by positivity
    have qo8:(15:ℝ)^(j+1)≤2^ σ*2^ M*(2^2)^(j+1):=by
      rw [← Ï,← pow_mul,← Ï]; exact hc'
    have key : (3 : ℝ) ^ j * 2 ^ (P.sum - σ) * (15 ^ (j + 1)) ≤
        (3:ℝ)^ j*2^(P.sum- σ)*(2^ σ*2^ M*(2^2)^(j+1)) :=
      Á qo8 (by positivity)
    have e1 : (3 : ℝ) ^ j * 2 ^ (P.sum - σ) * (2 ^ σ * 2 ^ M * (2 ^ 2) ^ (j + 1)) =
        2^(P.sum+ M)*(4/15*(4/5)^ j)*15^(j+1):=by
      rw [Ï (2:ℝ) P.sum M,← h2]
      have:(15:ℝ)^(j+1)=15*(3^ j*5^ j):=by rw [É,← mul_pow]; norm_num; ring
      rw [this,div_pow]
      field_simp
      ring
    rw [e1] at key
    exact le_of_mul_le_mul_right key (by positivity)
  calc ∑ j ∈ range P.length, (3 : ℝ) ^ j * 2 ^ (P.sum - (P.take (j + 1)).sum)
      ≤ ∑ j∈ range P.length,2^(P.sum+ M)*(4/15*(4/5:ℝ)^ j):=sum_le_sum qj
    _ = 2 ^ (P.sum + M) * (4 / 15) * ∑ j ∈ range P.length, (4 / 5 : ℝ) ^ j := by
        rw [𝒱]; congr 1; funext j; ring
    _ ≤ 2 ^ (P.sum + M) * (4 / 15) * 5 := by
        gcongr
        have:=(summable_geometric_of_lt_one (by norm_num:(0:ℝ)≤4/5)
          (by norm_num)).sum_le_tsum (range P.length) (fun j _=>by positivity)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
        norm_num at this ⊢; linarith
    _=4/3*2^(P.sum+ M):=by ring
lemma ko {n T M k l K:ℕ} (hlM:2^(l+ M+1)≤3^ n) {h h':Fin K→ ℕ}
  (hG:Ū T M k l (õ h)) (hG':Ū T M k l (õ h'))
  (hX:é n (Þ h)= é n (Þ h')):h= h':=by
 have qg:(Þ h).sum= l:=by rw [← ah]; exact hG.2.2.1
 have qhm:(Þ h').sum= l:=by rw [← ah]; exact hG'.2.2.1
 have q9:∀ g:Fin K→ ℕ,Ū T M k l (õ g)→ è (Þ g) < 3^ n:=by
  intro g hg
  have hb:=f0 (õ g) M hg.2.2.2.1
  rw [õ,𝔡] at hb
  rw [← õ,hg.2.2.1] at hb
  have h3:((2:ℝ)^(l+ M+1))≤(3:ℝ)^ n:=by exact_mod_cast hlM
  have:(è (Þ g):ℝ) < 3^ n:=by
   rw [É] at h3
   have:(0:ℝ) < 2^(l+ M):=by positivity
   linarith
  exact_mod_cast this
 have qhc:è (Þ h) ≡ è (Þ h') [MOD 3^ n]:=by
  rw [← Ĺ,← Μ,← Μ,hX,qg,qhm]
 exact a5 (ff (by rw [Ų,Ų])
  (𝔻 h) (𝔻 h') (by rw [qg,qhm]) (q9 h hG) (q9 h' hG') qhc)
open scoped Classical in
def Ϗ (n T M k l K:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' h:Fin K→ ℕ,if Ū T M k l (õ h)∧ é n (Þ h)= Y
  then ß h else 0
lemma iz (n T M k l K:ℕ) (Y:ZMod (3^ n)):0≤ Ϗ n T M k l K Y :=
 Ú fun h=>Ů _ h
lemma k0 {n T M k l K:ℕ} (hlM:2^(l+ M+1)≤3^ n) (Y:ZMod (3^ n)) :
    Ϗ n T M k l K Y≤(1/2)^ l:=by
  classical
  unfold Ϗ
  by_cases qo:∃ h:Fin K→ ℕ,Ū T M k l (õ h)∧ é n (Þ h)= Y
  · obtain ⟨h₀,hG₀,hX₀⟩:=qo
    rw [tsum_eq_single h₀]
    · rw [if_pos ⟨hG₀,hX₀⟩,ß,← ah,hG₀.2.2.1]
    · intro h qs
      rw [if_neg]
      rintro ⟨hG,hX⟩
      exact qs (ko hlM hG hG₀ (hX.trans hX₀.symm))
  · push Not at qo
    have:∀ h:Fin K→ ℕ,(if Ū T M k l (õ h)∧ é n (Þ h)= Y
       then ß h else 0)=0:=fun h=>if_neg (fun hh=>qo h hh.1 hh.2)
    simp_rw [this,tsum_zero]
    positivity
lemma fH (n T M k l K:ℕ):∑ Y,Ϗ n T M k l K Y≤1:=by
  classical
  unfold Ϗ
  rw [← Ò.tsum_finsetSum fun Y _=>Š _]
  calc ∑' h:Fin K→ ℕ,∑ Y:ZMod (3^ n),
        (if Ū T M k l (õ h)∧ é n (Þ h)= Y then ß h else 0)
      = ∑' h:Fin K→ ℕ,(if Ū T M k l (õ h) then ß h else 0):=by
        congr 1; funext h
        by_cases hG:Ū T M k l (õ h)
        · simp only [hG,true_and,if_true]
          rw [Ğ]; simp
        · simp [hG]
   _≤1:=f1 _
lemma f8 {n T M k l K:ℕ} (hlM:2^(l+ M+1)≤3^ n) :
  ∑ ξ,‖Ŗ (fun Y=>((Ϗ n T M k l K Y:ℝ):ℂ)) ξ‖^2≤3^ n*(1/2)^ l:=by
 rw [dR]
 gcongr
 simp_rw [𝓭,𝓍,sq_abs]
 calc ∑ Y,Ϗ n T M k l K Y^2≤∑ Y,(1/2:ℝ)^ l* Ϗ n T M k l K Y:=by
        refine sum_le_sum fun Y _=>?_
        rw [sq]
        exact Â (k0 hlM Y) (iz _ _ _ _ _ _ Y)
  _=(1/2)^ l*∑ Y,Ϗ n T M k l K Y:=by rw [𝒱]
  _≤(1/2)^ l*1:=by gcongr; exact fH _ _ _ _ _ _
  _=(1/2)^ l:=mul_one _
lemma jG {j₀ K l:ℕ} (G:List ℕ→ Prop) [Ó G]
   (hG:∀ P,G P→ P.sum= l) (ξ:ZMod (3^(j₀+ K))) :
   ∑' f:Fin (j₀+ K)→ ℕ,(if G ((õ f).take K) then
        (ß f:ℂ)* ψ3 (j₀+ K) (-(ξ* é (j₀+ K) (Þ f))) else 0) =
    (∑' g:Fin j₀→ ℕ,(ß g:ℂ)* ψ3 (j₀+ K)
        (-(ξ*(3^ K* é (j₀+ K) (Þ g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹)))) *
    ∑' h:Fin K→ ℕ,(if G (õ h) then
        (ß h:ℂ)* ψ3 (j₀+ K) (-(ξ* é (j₀+ K) (Þ h))) else 0):=by
 rw [tsum_mul_tsum_of_summable_norm
   (az _ (fun _=>(ϕ _ _).le))
   (Zr _ _ (fun _=>(ϕ _ _).le)),
   ← (Fin.appendEquiv j₀ K).tsum_eq]
 congr 1; funext x
 obtain ⟨g,h⟩:=x
 have e1:(Fin.appendEquiv j₀ K) (g,h)= Fin.append g h:=rfl
 rw [e1,cg]
 split_ifs with hGh
 · have hs:(Þ h).sum= l:=by rw [← ah]; exact hG _ hGh
   rw [ac,cL,Ų,hs,aB]
   have : -(ξ*(3^ K* é (j₀+ K) (Þ g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹ +
        é (j₀+ K) (Þ h))) =
        -(ξ*(3^ K* é (j₀+ K) (Þ g)*((2:ZMod (3^(j₀+ K)))^ l)⁻¹)) +
        -(ξ* é (j₀+ K) (Þ h)):=by ring
   rw [this,AddChar.map_add_eq_mul]
   push_cast; ring
 · simp
open scoped Classical in
def ϙ (n T M k l:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' f:Fin n→ ℕ,if Ū T M k l ((õ f).take (k+1))∧ é n (Þ f)= Y
  then ß f else 0
lemma iq {n m:ℕ} (q:ZMod (3^ n)→ ℝ) (Y:ZMod (3^ n)) :
  Ϩ m (fun Y=>(q Y:ℂ)) Y=((ŋ m q Y:ℝ):ℂ):=by
 unfold Ϩ ŋ
 push_cast
 rfl
lemma gU {n m:ℕ} (q:ZMod (3^ n)→ ℝ) :
  û m q=∑ Y,‖(q Y:ℂ)- Ϩ m (fun Y=>(q Y:ℂ)) Y‖:=by
 unfold û
 refine sum_congr rfl fun Y _=>?_
 rw [iq,← Ă,𝓭,𝓍]
lemma iR {n m:ℕ} (ql:m≤ n) (ξ:ZMod (3^ n)) (hξ:(3:ZMod (3^ n))^ m* ξ≠0) :
  ∃ j v:ℕ,¬ 3∣ v∧ j+ m < n∧ ξ=3^ j*(v:ZMod (3^ n)):=by
 have hξ0:ξ.val≠0:=by
  intro h0; rw [ķ] at h0; rw [h0,mul_zero] at hξ; exact hξ rfl
 obtain ⟨j,v,hv,hjv⟩:=Nat.exists_eq_pow_mul_and_not_dvd hξ0 3 (by norm_num)
 have hξe:ξ=3^ j*(v:ZMod (3^ n)):=by
  rw [← 𝒺 ξ,hjv]; push_cast; ring
 refine ⟨j,v,hv,?_,hξe⟩
 by_contra hc
 push Not at hc
 apply hξ
 rw [hξe,← È,← Ï]
 have:(3:ZMod (3^ n))^(m+ j)=0:=by
  rw [show m+ j= n+(m+ j- n) by omega,Ï]
  rw [show (3:ZMod (3^ n))^ n=0 by exact_mod_cast 𝔏 (3^ n),zero_mul]
 rw [this,zero_mul]
lemma jf {C₁ A' : ℝ} (hA' : 0 ≤ A') (H : ce C₁ A') {n m k l T M : ℕ}
   (hn:100≤ n) (hkn:k+1≤ n) (hk:25* k < 21* n) (ql:m≤ n) (qcn:9* n≤10* m)
   (hl:l≤ T+ M) (hTl:T < l) (hL:T+2* M+1= Nat.log 2 (3^ n)) :
   û m (ϙ n T M k l) ≤ |C₁| * ((n:ℝ)/20)^(-A')*2^(M+1):=by
 classical
 have h3n:3^ n < 2^(T+2* M+1+1):=by
   rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
 have hlM : 2 ^ (l + M + 1) ≤ 3 ^ n :=
   (𝓄 (by norm_num) (show l+ M+1≤ Nat.log 2 (3^ n) by omega)).trans
     (𝕨 2 (by positivity))
 set B:ℝ := |C₁| * ((n:ℝ)/20)^(-A') with hB
 have qx:0≤ B:=Ã (abs_nonneg _) (𝒳 (by positivity) _)
 obtain ⟨j₀,rfl⟩:∃ j₀,n= j₀+(k+1):=⟨n-(k+1),by omega⟩
 set N:=j₀+(k+1) with hN
 set G:List ℕ→ Prop:=Ū T M k l with hGdef
 have hGs:∀ P,G P→ P.sum= l:=fun P hP=>hP.2.2.1
 set a:ZMod (3^ N)→ ℝ:=Ϗ N T M k l (k+1) with ha
 have qow:∀ ξ,Ŗ (fun Y=>((ϙ N T M k l Y:ℝ):ℂ)) ξ =
     (∑' g : Fin j₀ → ℕ, (ß g : ℂ) * ψ3 N
        (-(ξ*(3^(k+1)* é N (Þ g)*((2:ZMod (3^ N))^ l)⁻¹)))) *
     Ŗ (fun Y=>((a Y:ℝ):ℂ)) ξ:=by
   intro ξ
   have e1:=e6 (fun f:Fin N→ ℕ=>G ((õ f).take (k+1)))
     (fun f=>é N (Þ f)) ξ
   have e2:=e6 (fun h:Fin (k+1)→ ℕ=>G (õ h))
     (fun h=>é N (Þ h)) ξ
   rw [show (fun Y=>((ϙ N T M k l Y:ℝ):ℂ))=(fun Y=>((∑' f:Fin N→ ℕ,
     if G ((õ f).take (k + 1)) ∧ é N (Þ f) = Y then ß f else 0 : ℝ)
        : ℂ)) from rfl,e1,jG G hGs ξ]
   congr 1
   rw [show (fun Y => ((a Y : ℝ) : ℂ)) = (fun Y => ((∑' h : Fin (k + 1) → ℕ,
     if G (õ h)∧ é N (Þ h)= Y then ß h else 0:ℝ):ℂ)) from rfl,
     e2]
 have hS : ∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ m * ξ ≠ 0 →
     ‖∑' g : Fin j₀ → ℕ, (ß g : ℂ) * ψ3 N
        (-(ξ*(3^(k+1)* é N (Þ g)*((2:ZMod (3^ N))^ l)⁻¹)))‖≤ B:=by
   intro ξ hξ
   obtain ⟨j,v,hv,hjm,hξe⟩:=iR ql ξ hξ
   have hj:j₀= j+(j₀- j):=by omega
   have qpq:1≤ j₀- j:=by omega
   have qls:20*(j₀- j)≥ N:=by omega
   have:=gz H hj qpq v hv ξ hξe (l:=l)
   refine this.trans ?_
   have qd:(0:ℝ) < (N:ℝ)/20:=by
     have:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
     positivity
   have qh:(N:ℝ)/20≤((j₀- j:ℕ):ℝ):=by
     have:((N:ℕ):ℝ)≤((20*(j₀- j):ℕ):ℝ):=by exact_mod_cast qls
     push_cast at this ⊢
     rw [𝒶 (by omega)] at this ⊢
     linarith
   have:=𝒲 qd qh (by linarith : -A'≤0)
   calc C₁ * ((j₀ - j : ℕ) : ℝ) ^ (-A') ≤ |C₁| * ((j₀ - j : ℕ) : ℝ) ^ (-A') :=
         Â (le_abs_self _) (𝒳 (𝓆 _) _)
     _≤ B:=Á this (abs_nonneg _)
 have h3l : (3 : ℝ) ^ N * (1 / 2) ^ l ≤ (2 ^ (M + 1)) ^ 2 := by
   have h1:3^ N≤2^ l*2^(2* M+2):=by
     rw [← Ï]; exact h3n.le.trans (𝓄 (by norm_num) (by omega))
   have h1':(3:ℝ)^ N≤2^ l*2^(2* M+2):=by exact_mod_cast h1
   have e:(2:ℝ)^ l*(1/2)^ l=1:=by rw [← mul_pow]; norm_num
   calc (3 : ℝ) ^ N * (1 / 2) ^ l ≤ 2 ^ l * 2 ^ (2 * M + 2) * (1 / 2) ^ l :=
         Â h1' (by positivity)
     _=(2^(M+1))^2:=by rw [Ø (2^ l:ℝ),È,e,mul_one,← pow_mul]; ring_nf
 rw [gU]
 refine (fX ql _).trans ?_
 have qg : ∑ ξ ∈ (univ : Finset (ZMod (3 ^ N))).filter
     (fun ξ=>(3:ZMod (3^ N))^ m* ξ≠0),
     ‖Ŗ (fun Y=>((ϙ N T M k l Y:ℝ):ℂ)) ξ‖^2≤(B*2^(M+1))^2:=by
   calc _ ≤ ∑ ξ ∈ (univ : Finset (ZMod (3 ^ N))).filter
         (fun ξ=>(3:ZMod (3^ N))^ m* ξ≠0),
         B^2*‖Ŗ (fun Y=>((a Y:ℝ):ℂ)) ξ‖^2:=by
         refine sum_le_sum fun ξ hξ=>?_
         rw [qow,norm_mul,mul_pow]
         gcongr
         exact hS ξ (mem_filter.mp hξ).2
     _ ≤ ∑ ξ, B ^ 2 * ‖Ŗ (fun Y => ((a Y : ℝ) : ℂ)) ξ‖ ^ 2 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
     _= B^2*∑ ξ,‖Ŗ (fun Y=>((a Y:ℝ):ℂ)) ξ‖^2:=by rw [𝒱]
     _≤ B^2*(3^ N*(1/2)^ l):=by gcongr; exact f8 hlM
     _≤ B^2*(2^(M+1))^2:=by gcongr
     _=(B*2^(M+1))^2:=by ring
 calc 𝓌 _≤ 𝓌 ((B*2^(M+1))^2):=𝕰 qg
   _= B*2^(M+1):=𝖇 (by positivity)
end À
end Tao_Sec6Fourier

section Tao_Sec6
open Finset Filter Topology
namespace À
lemma jI {n m:ℕ} (q r:ZMod (3^ n)→ ℝ) (Y:ZMod (3^ n)) :
  ŋ m (fun Y=>q Y+ r Y) Y= ŋ m q Y+ ŋ m r Y:=by
 unfold ŋ; rw [sum_add_distrib,mul_add]
lemma dU {n m:ℕ} (q r:ZMod (3^ n)→ ℝ) :
  û m (fun Y=>q Y+ r Y)≤ û m q+ û m r:=by
 unfold û
 rw [← sum_add_distrib]
 refine sum_le_sum fun Y _=>?_
 rw [jI]
 calc |q Y+ r Y-(ŋ m q Y+ ŋ m r Y)| = |(q Y- ŋ m q Y)+(r Y- ŋ m r Y)| := by
       ring_nf
  _≤ _:=abs_add_le _ _
lemma jv {n m:ℕ}:û m (fun _:ZMod (3^ n)=>(0:ℝ))=0:=by
 unfold û ŋ; simp
lemma ik {n m:ℕ} {ι:Type*} [DecidableEq ι] (s:Finset ι)
   (q:ι→ ZMod (3^ n)→ ℝ) :
   û m (fun Y=>∑ i∈ s,q i Y)≤∑ i∈ s,û m (q i):=by
 induction s using 𝔄 with
 | empty=>simp only [sum_empty]; rw [jv]
 | insert a s ha ih =>
   simp only [sum_insert ha]
   exact (dU (q a) (fun Y=>∑ i∈ s,q i Y)).trans (Ñ Ü ih)
def Η (n T M:ℕ):Finset (ℕ× ℕ) :=
 ((range n).filter (fun k=>25* k < 21* n)) ×ˢ Ioc T (T+ M)
lemma gN (n T M:ℕ):(Η n T M).card≤ n* M:=by
 unfold Η
 rw [card_product,Nat.card_Ioc,show T+ M- T= M by omega]
 exact 𝔣 _ ((card_filter_le _ _).trans (card_range n).le)
open scoped Classical in
def Ϸ (n T M:ℕ) (Y:ZMod (3^ n)):ℝ :=
 ∑' f:Fin n→ ℕ,if (¬ ∃ p∈ Η n T M,Ū T M p.1 p.2 ((õ f).take (p.1+1))) ∧
  é n (Þ f)= Y then ß f else 0
lemma ij (n T M:ℕ) (Y:ZMod (3^ n)):0≤ Ϸ n T M Y :=
 Ú fun f=>Ů _ f
lemma ib (n T M:ℕ) :
    ï n= fun Y=>∑ p∈ Η n T M,ϙ n T M p.1 p.2 Y+ Ϸ n T M Y:=by
  classical
  funext Y
  unfold ï ϙ Ϸ
  rw [← Ò.tsum_finsetSum fun p _=>Š _,
    ← Ò.tsum_add (summable_sum fun p _=>Š _) (Š _)]
  congr 1; funext f
  by_cases hX:é n (Þ f)= Y
  · by_cases qo:∃ p∈ Η n T M,Ū T M p.1 p.2 ((õ f).take (p.1+1))
    · obtain ⟨p₀,hp₀,hG₀⟩:=qo
      rw [if_pos hX,sum_eq_single p₀]
      · rw [if_pos ⟨hG₀,hX⟩,if_neg (fun h=>h.1 ⟨p₀,hp₀,hG₀⟩),add_zero]
      · intro p _ qs
        rw [if_neg]
        rintro ⟨hG, -⟩
        obtain ⟨h1,h2⟩:=i7 hG hG₀
        exact qs (Prod.ext h1 h2)
      · intro h; exact absurd hp₀ h
    · rw [if_pos hX,sum_eq_zero,if_pos ⟨qo,hX⟩,zero_add]
      intro p hp
      rw [if_neg]
      rintro ⟨hG, -⟩
      exact qo ⟨p,hp,hG⟩
  · rw [if_neg hX,sum_eq_zero,if_neg (fun h=>hX h.2),add_zero]
    intro p _
    rw [if_neg (fun h=>hX h.2)]
lemma iu {n T M:ℕ} (hn:1≤ n) (hL:T+2* M+1= Nat.log 2 (3^ n)) :
   ∑ Y,Ϸ n T M Y≤3* n* 𝒝 (-(M:ℝ)/512):=by
 classical
 unfold Ϸ
 rw [← Ò.tsum_finsetSum fun Y _=>Š _]
 refine Ä ?_ (jH n M)
 refine Ò.tsum_le_tsum (fun f=>?_) (summable_sum fun Y _=>Š _)
   (Š _)
 by_cases qo:∃ p∈ Η n T M,Ū T M p.1 p.2 ((õ f).take (p.1+1))
 · rw [sum_eq_zero fun Y _=>if_neg (fun h=>h.1 qo)]
   exact Ů _ f
 · have hE:¬ 𝖘 n M f:=by
    intro hE
    obtain ⟨k,l,hk1,hk,hTl,hl,hG⟩ :=
        gK hn hL (gj f) hE.1 (jD hE)
    refine qo ⟨(k,l),?_,hG⟩
    simp only [Η,mem_product,mem_filter,mem_range,mem_Ioc]
    exact ⟨⟨by omega,hk⟩,hTl,hl⟩
   rw [if_pos hE,sum_eq_single (é n (Þ f))]
   · rw [if_pos ⟨qo,rfl⟩]
   · intro Y _ hY; rw [if_neg (fun h=>hY h.2.symm)]
   · intro h; exact absurd (mem_univ _) h
lemma fi {c:ℝ} (hc:0 < c) :
  ∃ N₀:ℕ,∀ n≥ N₀,100≤ n∧2*⌈c* 𝒜 n⌉₊+1≤ n:=by
 have qm:∀ᶠ x:ℝ in atTop,𝒜 x≤(1/(4* c))* x:=by
  have:=Real.isLittleO_log_id_atTop.bound (by positivity:(0:ℝ) < 1/(4* c))
  filter_upwards [this,eventually_ge_atTop 1] with x hx hx1
  rw [𝓍,𝓍,Û (𝓋 hx1),
      Û (by simp; linarith)] at hx
  simpa using hx
 have ql6:∀ᶠ n:ℕ in atTop,𝒜 n≤(1/(4* c))* n :=
  tendsto_natCast_atTop_atTop.eventually qm
 obtain ⟨N₁,hN₁⟩:=eventually_atTop.mp (ql6.and (eventually_ge_atTop 100))
 refine ⟨N₁,fun n hn=>⟨(hN₁ n hn).2,?_⟩⟩
 obtain ⟨h1,h2⟩:=hN₁ n hn
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast (by omega:1≤ n)
 have qjx:(100:ℝ)≤ n:=by exact_mod_cast h2
 have hl0:0≤ c* 𝒜 n:=Ã hc.le (𝓋 hn1)
 have qhr:=𝓑 hl0
 have hcl:c* 𝒜 n≤ n/4:=by
  have:=Á h1 hc.le
  rw [show c*(1/(4* c)*(n:ℝ))= n/4 by field_simp] at this
  exact this
 have:((2*⌈c* 𝒜 n⌉₊+1:ℕ):ℝ)≤ n:=by
  push_cast; linarith
 exact_mod_cast this
set_option maxHeartbeats 2000000 in
lemma Zm (h:𝕺):bC:=by
 rw [cD]
 intro A hA
 set c:ℝ:=512*(A+3) with hc
 have qev:0 < c:=by positivity
 set β:ℝ:=c* 𝒜 2 with hβ
 have hβ0:0≤ β:=Ã qev.le (𝓋 (by norm_num))
 set A':ℝ:=A+2+ β with hA'
 have qk7:0 < A':=by positivity
 obtain ⟨C₁,hC₁⟩:=h A' qk7
 have H:ce C₁ A':=fun e he ζ hζ=>hC₁ e he ζ hζ
 obtain ⟨N₀,hN₀⟩:=fi qev
 refine ⟨4 * |C₁| * 20^ A'+6+2*(N₀:ℝ)^ A,fun m n hm1 ql qcn=>?_⟩
 have qbr:(0:ℝ) < m:=by exact_mod_cast hm1
 have hrm:0≤(m:ℝ)^(-A):=𝒳 qbr.le _
 have qz:0≤4 * |C₁| * 20^ A':=by positivity
 have hN0:0≤2*(N₀:ℝ)^ A:=by positivity
 by_cases hn:N₀≤ n
 swap
 ·
    have h2:=ck (n:=n) ql
    have qr:(m:ℝ)≤ N₀:=by exact_mod_cast (by omega:m≤ N₀)
    have h1:(N₀:ℝ)^(-A)≤(m:ℝ)^(-A):=𝒲 qbr qr (by linarith)
    have h3:(N₀:ℝ)^ A*(N₀:ℝ)^(-A)=1:=by
     rw [← 𝓃 (by linarith)]; simp
    have h4:2≤2*(N₀:ℝ)^ A*(m:ℝ)^(-A):=by
     have:0≤(N₀:ℝ)^ A:=by positivity
     nlinarith
    nlinarith [Ã qz hrm]
 obtain ⟨qjx,hM⟩:=hN₀ n hn
 set M:=⌈c* 𝒜 n⌉₊ with qa0
 have hnL:n≤ Nat.log 2 (3^ n) :=
    Nat.le_log_of_pow_le (by norm_num) (𝔈 (by norm_num) n)
 set T:=Nat.log 2 (3^ n)-2* M-1 with ql0
 have hL:T+2* M+1= Nat.log 2 (3^ n):=by omega
 have qlj:9* n≤10* m:=by
    have:((9* n:ℕ):ℝ)≤((10* m:ℕ):ℝ):=by push_cast; linarith
    exact_mod_cast this
 set x:ℝ:=(n:ℝ) with hx
 have qay:(0:ℝ) < x:=by rw [hx]; exact_mod_cast (by omega:0 < n)
 have hx1:(1:ℝ)≤ x:=by rw [hx]; exact_mod_cast (by omega:1≤ n)
 set Bd:ℝ := |C₁| * (x/20)^(-A')*2^(M+1) with hBd
 have qja : û m (ï n) ≤
     ∑ p∈ Η n T M,û m (ϙ n T M p.1 p.2)+ û m (Ϸ n T M):=by
    rw [ib n T M]
    exact (dU _ _).trans (Ñ (ik _ _) Ü)
 have hg:∀ p∈ Η n T M,û m (ϙ n T M p.1 p.2)≤ Bd:=by
    intro p hp
    simp only [Η,mem_product,mem_filter,mem_range,mem_Ioc] at hp
    obtain ⟨⟨hk1,hk⟩,hTl,hl⟩:=hp
    exact jf qk7.le H qjx (by omega) hk ql qlj hl hTl hL
 have hr : û m (Ϸ n T M) ≤ 2 * (3 * n * 𝒝 (-(M : ℝ) / 512)) :=
    (cY ql (ij n T M)).trans
     (by gcongr; exact iu (by omega) hL)
 have hBd0:0≤ Bd:=by positivity
 have hsumg : ∑ p ∈ Η n T M, û m (ϙ n T M p.1 p.2) ≤ x ^ 2 * Bd := by
    refine (sum_le_sum hg).trans ?_
    rw [sum_const,nsmul_eq_mul]
    gcongr
    have q4:=gN n T M
    have hMn:M≤ n:=by omega
    have:((Η n T M).card:ℝ)≤((n* n:ℕ):ℝ):=by
     exact_mod_cast q4.trans (𝓣 _ hMn)
    rw [hx]; push_cast at this; nlinarith
 have qet:𝒝 (-(M:ℝ)/512)≤ x^(-(A+3)):=by
    rw [𝒷 qay]
    apply 𝒠.mpr
    have h:=𝓎 (c* 𝒜 x)
    rw [← qa0] at h
    have:(A+3)* 𝒜 x≤(M:ℝ)/512:=by rw [hc] at h; linarith
    nlinarith
 have h2M:(2:ℝ)^(M+1)≤4* x^ β:=by
    have hl0:0≤ c* 𝒜 x:=Ã qev.le (𝓋 hx1)
    have qhr:(M:ℝ) < c* 𝒜 x+1:=𝓑 hl0
    have e1:(2:ℝ)^ M= 𝒝 (𝒜 2* M):=by
     rw [← 𝒨,𝒷 (by norm_num)]
    have e2:x^ β= 𝒝 (𝒜 x* β):=𝒷 qay _
    have qhw:0 < 𝒜 2:=𝒦 (by norm_num)
    have : (2 : ℝ) ^ M ≤ 2 * x ^ β := by
     rw [e1,e2]
     have:𝒝 (𝒜 2* M)≤ 𝒝 (𝒜 2+ 𝒜 x* β):=by
        apply 𝒠.mpr
        rw [hβ]
        nlinarith
     rw [𝒯,𝒿 (by norm_num)] at this
     exact this
    rw [É]; linarith
 have hrp : (x / 20) ^ (-A') = 20 ^ A' * x ^ (-A') := by
    rw [div_eq_mul_inv, 𝓿 qay.le (by norm_num), 𝔨 (by norm_num), 𝒾 (by norm_num:(0:ℝ)≤20),inv_inv]
    ring
 have qg5:x^2* x^(-A')* x^ β= x^(-A):=by
    rw [← 𝒨,← 𝓃 qay,← 𝓃 qay]
    congr 1; rw [hA']; push_cast; ring
 have hpow2 : x * x ^ (-(A + 3)) ≤ x ^ (-A) := by
    have:x* x^(-(A+3))= x^(-A-2):=by
     rw [show -A-2=1+(-(A+3)) by ring,𝓃 qay,𝔒]
    rw [this]
    exact 𝒣 hx1 (by linarith)
 have hxm:x^(-A)≤(m:ℝ)^(-A) := 𝒲 qbr (by rw [hx]; exact_mod_cast ql) (by linarith)
 have qbf:x^2* Bd≤4 * |C₁| * 20^ A'* x^(-A):=by
    rw [hBd,hrp,← qg5]
    have hxA':0≤ x^(-A'):=𝒳 qay.le _
    have h20:0≤(20:ℝ)^ A':=by positivity
    calc x ^ 2 * (|C₁| * (20 ^ A' * x ^ (-A')) * 2 ^ (M + 1))
        ≤ x^2*(|C₁| * (20^ A'* x^(-A'))*(4* x^ β)):=by gcongr
     _=4 * |C₁| * 20^ A'*(x^2* x^(-A')* x^ β):=by ring
 have qma:2*(3*(n:ℝ)* 𝒝 (-(M:ℝ)/512))≤6* x^(-A):=by
    rw [← hx]
    have:=Á qet qay.le
    nlinarith
 calc û m (ï n)
     ≤ x^2* Bd+2*(3* n* 𝒝 (-(M:ℝ)/512)):=by linarith
    _≤4 * |C₁| * 20^ A'* x^(-A)+6* x^(-A):=Ñ qbf qma
    _=(4 * |C₁| * 20^ A'+6)* x^(-A):=by ring
    _≤(4 * |C₁| * 20^ A'+6)*(m:ℝ)^(-A):=by gcongr
    _ ≤ (4 * |C₁| * 20^ A'+6+2*(N₀:ℝ)^ A)*(m:ℝ)^(-A):=by
        nlinarith [Ã hN0 hrm]
lemma g6:cO:=fun h =>
 fA (Zm h)
lemma Zf (h5:Ϭ) (h7:𝕺):ó :=
 Zq h5 g6 h7
end À
end Tao_Sec6

section Tao_Sec5Harmonic
open Finset
namespace À
def ŕ (q r:ℕ) (A B:ℝ):ℝ :=
 ∑ N∈(Icc ⌈A⌉₊ ⌊B⌋₊).filter (fun N=>N% q= r),(1:ℝ)/ N
lemma dL (q r:ℕ) (hq:0 < q) (t₀:ℕ) (h0:0 < q* t₀+ r) :
    ∀ t₁, t₀≤ t₁ →
      𝒜 (((q* t₁+ r:ℕ):ℝ)/(q* t₀+ r:ℕ))/ q ≤
        ∑ t∈ Ico t₀ t₁,(1:ℝ)/(q* t+ r:ℕ) ∧
      ∑ t ∈ Ico t₀ t₁, (1 : ℝ) / (q * t + r : ℕ) ≤ 𝒜 (((q* t₁+ r:ℕ):ℝ)/(q* t₀+ r:ℕ))/ q +
          1/(q* t₀+ r:ℕ)-1/(q* t₁+ r:ℕ):=by
  intro t₁ ht
  induction t₁,ht using 𝕻 with
  | base=>simp
  | succ t ht ih =>
    rw [sum_Ico_succ_top ht]
    have qw:(0:ℝ) < (q:ℝ):=by exact_mod_cast hq
    have hu0:(0:ℝ) < ((q* t₀+ r:ℕ):ℝ):=by exact_mod_cast h0
    have hu:(0:ℝ) < ((q* t+ r:ℕ):ℝ):=by
      have:q* t₀+ r≤ q* t+ r:=by nlinarith
      exact_mod_cast (show 0 < q* t+ r by omega)
    set u:=((q* t+ r:ℕ):ℝ)
    have hu':((q*(t+1)+ r:ℕ):ℝ)= u+ q:=by simp only [u]; push_cast; ring
    rw [hu']
    have qac : 𝒜 ((u + q) / ((q * t₀ + r : ℕ) : ℝ)) = 𝒜 (u/((q* t₀+ r:ℕ):ℝ))+ 𝒜 ((u+ q)/ u):=by
      rw [← 𝓊 (by positivity) (by positivity)]
      congr 1; field_simp
    rw [qac]
    have hl1:𝒜 ((u+ q)/ u)≤ q/ u:=by
      have:=𝓜 (show 0 < (u+ q)/ u by positivity)
      have e:(u+ q)/ u-1= q/ u:=by field_simp; ring
      linarith
    have hl2:q/(u+ q)≤ 𝒜 ((u+ q)/ u):=by
      have:=𝓥 (show 0 < (u+ q)/ u by positivity)
      have e:1-((u+ q)/ u)⁻¹= q/(u+ q):=by field_simp; ring
      linarith
    obtain ⟨ih1,ih2⟩:=ih
    constructor
    · have:𝒜 ((u+ q)/ u)/ q≤1/ u:=by
        rw [div_le_iff₀ qw]; rw [div_mul_eq_mul_div,one_mul]; exact hl1
      rw [add_div]; linarith
    · have:1/(u+ q)≤ 𝒜 ((u+ q)/ u)/ q:=by
        rw [le_div_iff₀ qw]; rw [div_mul_eq_mul_div,one_mul]; exact hl2
      rw [add_div]; linarith
lemma ej (q r:ℕ) (hq:0 < q) (hr:r < q) {A B:ℝ} (hA:(q:ℝ)≤ A) (hAB:A≤ B) :
    ŕ q r A B=∑ t∈ Ico ⌈(A- r)/ q⌉₊ (⌊(B- r)/ q⌋₊+1),(1:ℝ)/(q* t+ r:ℕ):=by
  have qw:(0:ℝ) < q:=by exact_mod_cast hq
  have hrq:(r:ℝ) < q:=by exact_mod_cast hr
  have qx:0≤(B- r)/ q:=Õ (by linarith) qw.le
  have hA0:0≤(A- r)/ q:=Õ (by linarith) qw.le
  unfold ŕ
  have qgm:(Icc ⌈A⌉₊ ⌊B⌋₊).filter (fun N=>N% q= r) =
      (Ico ⌈(A- r)/ q⌉₊ (⌊(B- r)/ q⌋₊+1)).image (fun t=>q* t+ r):=by
    ext N
    simp only [mem_filter,mem_Icc,mem_image,mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      refine ⟨N/ q,⟨?_,?_⟩,?_⟩
      · rw [𝓔,div_le_iff₀ qw]
        have:=𝓔.mp h1
        have e:((N:ℕ):ℝ)= q*(N/ q:ℕ)+ r:=by
          rw [← h3]; exact_mod_cast (𝓰 N q).symm
        linarith
      · rw [𝓸,𝓦 qx,le_div_iff₀ qw]
        have:=(𝓦 (by linarith)).mp h2
        have e:((N:ℕ):ℝ)= q*(N/ q:ℕ)+ r:=by
          rw [← h3]; exact_mod_cast (𝓰 N q).symm
        linarith
      · rw [← h3]; exact 𝓰 N q
    · rintro ⟨t,⟨h1,h2⟩,rfl⟩
      rw [𝓔,div_le_iff₀ qw] at h1
      rw [𝓸,𝓦 qx,le_div_iff₀ qw] at h2
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [𝓔]; push_cast; linarith
      · rw [𝓦 (by linarith)]; push_cast; linarith
      · rw [𝔹,𝓶 hr]
  rw [qgm,sum_image]
  intro a _ b _ h
  simp only at h
  exact 𝓠 hq (by omega)
lemma 𝓺 (q r:ℕ) (hq:0 < q) (hr:r < q) {A B:ℝ} (hA:(q:ℝ)≤ A)
   (hAB:A≤ B):ŕ q r A B≤ 𝒜 (B/ A)/ q+2/ A:=by
  have qw:(0:ℝ) < q:=by exact_mod_cast hq
  have hrq:(r:ℝ) < q:=by exact_mod_cast hr
  have qe2:0 < A:=by linarith
  rw [ej q r hq hr hA hAB]
  set t₀:=⌈(A- r)/ q⌉₊
  set t₁:=⌊(B- r)/ q⌋₊+1
  have qx:0≤(B- r)/ q:=Õ (by linarith) qw.le
  have hA0:0≤(A- r)/ q:=Õ (by linarith) qw.le
  have ht0:A≤ q* t₀+ r:=by
   have:=𝓎 ((A- r)/ q); rw [div_le_iff₀ qw] at this; linarith
  have qpn:(q* t₁+ r:ℝ)≤ B+ q:=by
   have:=𝓚 qx; rw [le_div_iff₀ qw] at this
   simp only [t₁]; push_cast; linarith
  have qjs:B < q* t₁+ r:=by
   have:=𝓀 ((B- r)/ q); rw [div_lt_iff₀ qw] at this
   simp only [t₁]; push_cast; linarith
  have h01:t₀≤ t₁:=by
   have h1:=𝓑 hA0
   have h2:=𝓀 ((B- r)/ q)
   have:(A- r)/ q≤(B- r)/ q:=Å (by linarith) qw.le
   have:(t₀:ℝ) < t₁+1:=by simp only [t₁]; push_cast; linarith
   exact_mod_cast 𝓸.mp (by exact_mod_cast this)
  have qd:0 < q* t₀+ r:=by
   have:(0:ℝ) < q* t₀+ r:=by linarith
   exact_mod_cast this
  obtain ⟨-,h2⟩:=dL q r hq t₀ qd t₁ h01
  push_cast at h2 ⊢
  have hu1:0 < (q:ℝ)* t₁+ r:=by linarith
  have qm:𝒜 ((q* t₁+ r)/(q* t₀+ r))≤ 𝒜 (B/ A)+ q/ B:=by
   have hB:0 < B:=by linarith
   calc 𝒜 ((q* t₁+ r)/(q* t₀+ r))≤ 𝒜 ((B+ q)/ A):=by
         apply 𝒧 (div_pos hu1 (by linarith))
         exact div_le_div₀ (by linarith) qpn qe2 ht0
      _= 𝒜 (B/ A)+ 𝒜 (1+ q/ B):=by
         rw [← 𝓊 (by positivity) (by positivity)]; congr 1; field_simp
      _≤ 𝒜 (B/ A)+ q/ B:=by
         have:=𝓜 (show 0 < 1+ q/ B by positivity); linarith
  have h3:1/(q* t₀+ r:ℝ)≤1/ A:=one_div_le_one_div_of_le qe2 ht0
  have h4:0≤1/(q* t₁+ r:ℝ):=by positivity
  have h5:(q/ B)/ q≤1/ A:=by
   rw [div_div,Ø,← div_div,div_self qw.ne']
   exact one_div_le_one_div_of_le qe2 hAB
  have h6:𝒜 ((q* t₁+ r)/(q* t₀+ r))/ q≤ 𝒜 (B/ A)/ q+(q/ B)/ q:=by
   rw [← add_div]; exact Å qm qw.le
  have:2/ A=1/ A+1/ A:=by ring
  linarith
lemma aJ (q r:ℕ) (hq:0 < q) (hr:r < q) {A B:ℝ} (hA:(q:ℝ)≤ A)
   (hAB:A≤ B):𝒜 (B/ A)/ q-1/ A≤ ŕ q r A B:=by
  have qw:(0:ℝ) < q:=by exact_mod_cast hq
  have hrq:(r:ℝ) < q:=by exact_mod_cast hr
  have qe2:0 < A:=by linarith
  rw [ej q r hq hr hA hAB]
  set t₀:=⌈(A- r)/ q⌉₊
  set t₁:=⌊(B- r)/ q⌋₊+1
  have qx:0≤(B- r)/ q:=Õ (by linarith) qw.le
  have hA0:0≤(A- r)/ q:=Õ (by linarith) qw.le
  have ht0:A≤ q* t₀+ r:=by
   have:=𝓎 ((A- r)/ q); rw [div_le_iff₀ qw] at this; linarith
  have qoz:(q* t₀+ r:ℝ) < A+ q:=by
   have:=𝓑 hA0; rw [← sub_lt_iff_lt_add,lt_div_iff₀ qw] at this
   nlinarith
  have qjs:B < q* t₁+ r:=by
   have:=𝓀 ((B- r)/ q); rw [div_lt_iff₀ qw] at this
   simp only [t₁]; push_cast; linarith
  have h01:t₀≤ t₁:=by
   have h1:=𝓑 hA0
   have h2:=𝓀 ((B- r)/ q)
   have:(A- r)/ q≤(B- r)/ q:=Å (by linarith) qw.le
   have:(t₀:ℝ) < t₁+1:=by simp only [t₁]; push_cast; linarith
   exact_mod_cast 𝓸.mp (by exact_mod_cast this)
  have qd:0 < q* t₀+ r:=by
   have:(0:ℝ) < q* t₀+ r:=by linarith
   exact_mod_cast this
  obtain ⟨h1, -⟩:=dL q r hq t₀ qd t₁ h01
  push_cast at h1 ⊢
  have qm:𝒜 (B/ A)- q/ A≤ 𝒜 ((q* t₁+ r)/(q* t₀+ r)):=by
   have hB:0 < B:=by linarith
   calc 𝒜 (B/ A)- q/ A≤ 𝒜 (B/ A)- 𝒜 (1+ q/ A):=by
         have:=𝓜 (show 0 < 1+ q/ A by positivity); linarith
      _= 𝒜 (B/(A+ q)):=by
         rw [← 𝔔 (by positivity) (by positivity)]; congr 1; field_simp
      _≤ _:=by
         apply 𝒧 (by positivity)
         exact div_le_div₀ (by linarith) qjs.le (by linarith) qoz.le
  have h5:(q/ A)/ q=1/ A:=by field_simp
  have h6:𝒜 (B/ A)/ q-(q/ A)/ q≤ 𝒜 ((q* t₁+ r)/(q* t₀+ r))/ q:=by
   rw [← sub_div]; exact Å qm qw.le
  linarith
lemma ay (y:ℝ) :
  ∑ N∈ á y,(1:ℝ)/ N= ŕ 2 1 y (y^ Ý):=by
 unfold á ŕ
 congr 1
 exact filter_congr fun N _=>𝔐
end À
end Tao_Sec5Harmonic

section Tao_Sec5Prob
open Finset
namespace À
def ϔ (n N:ℕ):Fin n→ ℕ:=fun i=>(ð n N).getD i 0-1
lemma X1 {n N:ℕ} (hN:Odd N):Þ (ϔ n N)= ð n N:=by
 apply 𝕸
 · simp [Ų,a9]
 · intro i h1 h2
   simp only [Þ,ϔ,𝕴]
   have hi:i < (ð n N).length:=h2
   rw [List.getD_eq_getElem _ _ hi]
   have:=iJ hN _ (List.getElem_mem hi)
   omega
lemma ip (R:Finset ℕ) (w:ℕ→ ℝ) (hR:∀ N∈ R,Odd N) (hw:∀ N∈ R,0≤ w N)
    (n:ℕ) (K:ℝ) (hK:∀ Fs:Finset (Fin n→ ℕ),∑ f∈ Fs,|œ R w n f- ß f| ≤ K)
    (Q:List ℕ→ Prop) [Ó Q] :
    ∑ N∈ R.filter (fun N=>Q (ð n N)),w N ≤
      K+∑' f:Fin n→ ℕ,if Q (Þ f) then ß f else 0:=by
  classical
  set Fs:=R.image (ϔ n)
  have h1:∑ N∈ R.filter (fun N=>Q (ð n N)),w N =
      ∑ f∈ Fs,if Q (Þ f) then œ R w n f else 0:=by
    rw [← sum_fiberwise_of_maps_to (s:=R.filter (fun N=>Q (ð n N))) (t:=Fs)
      (g:=ϔ n) (fun N hN=>mem_image_of_mem _ (mem_filter.mp hN).1)]
    refine sum_congr rfl fun f _=>?_
    unfold œ
    rw [filter_filter]
    split_ifs with hQ
    · congr 1; refine filter_congr fun N hN=>?_
      constructor
      · rintro ⟨-,rfl⟩; exact (X1 (hR N hN)).symm
      · intro h
        have e:ϔ n N= f:=a5 (by rw [X1 (hR N hN),h])
        refine ⟨?_,e⟩
        rw [← e,X1 (hR N hN)] at hQ; exact hQ
    · rw [sum_eq_zero]; intro N hN
      obtain ⟨h1,rfl⟩:=(mem_filter.mp hN).2
      exact absurd (by rw [X1 (hR N (mem_filter.mp hN).1)]; exact h1) hQ
  rw [h1]
  have h2:∀ f∈ Fs,(if Q (Þ f) then œ R w n f else 0) ≤
      |œ R w n f- ß f| + if Q (Þ f) then ß f else 0:=by
    intro f _
    split_ifs
    · linarith [le_abs_self (œ R w n f- ß f)]
    · simp
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib]
  refine Ñ (hK Fs) ?_
  exact Ò.sum_le_tsum _ (fun f _=>Ů _ f) (Š _)
lemma Ϛ (y:ℝ):∀ N∈ á y,Odd N:=fun N hN=>(mem_filter.mp hN).2
def Τ (y:ℝ) (N:ℕ):ℝ:=(1/ N)/∑ M∈ á y,(1:ℝ)/ M
open Classical in
lemma fb (y:ℝ) (P:ℕ→ Prop) [Ó P] :
  ê (á y) P=∑ N∈(á y).filter P,Τ y N:=by
 simp only [ê,Τ,sum_filter,sum_div]
 refine sum_congr rfl fun N _=>?_
 split_ifs <;> simp
lemma gV {y : ℝ} (n' : ℕ) (hn' : 1 ≤ n') (hy : (2 : ℝ) ^ n' ≤ y)
    (hyα:y≤ y^ Ý) (hS:4*((2:ℝ)^ n')^2≤ y* ŕ 2 1 y (y^ Ý)) :
    ∑ b ∈ (range (2 ^ n')).filter Odd,
      |(∑ N ∈ (á y).filter (fun N => N % 2 ^ n' = b), Τ y N) -
        (2:ℝ)^(1-(n':ℤ))| ≤ (2:ℝ)^(-(n':ℤ)):=by
  set q:ℕ:=2^ n'
  have hq2 : 2 ≤ q := by
    calc 2=2^1:=rfl
      _≤2^ n':=𝓄 (by norm_num) hn'
  have hqR:(q:ℝ)=(2:ℝ)^ n':=by simp [q]
  have hq0:(0:ℝ) < q:=by rw [hqR]; positivity
  have hy0:0 < y:=Ö (by positivity) hy
  set S:=ŕ 2 1 y (y^ Ý)
  have q5:0 < S:=by
    have:0 < y* S:=Ö (by positivity) hS
    exact pos_of_mul_pos_right this hy0.le
  set ℓ:=𝒜 (y^ Ý/ y)
  have hy2:((2:ℕ):ℝ)≤ y:=by
    have:(2:ℝ)≤ q:=by exact_mod_cast hq2
    rw [hqR] at this; push_cast; linarith
  have hSu:=𝓺 2 1 (by norm_num) (by norm_num) hy2 hyα
  have hSl:=aJ 2 1 (by norm_num) (by norm_num) hy2 hyα
  have qj : ∀ b ∈ (range q).filter Odd,
      |(∑ N ∈ (á y).filter (fun N => N % q = b), Τ y N) -
        (2:ℝ)^(1-(n':ℤ))| ≤ 4/(y* S):=by
    intro b hb
    obtain ⟨hbq,qlz⟩:=mem_filter.mp hb
    have qjt:b < q:=mem_range.mp hbq
    have qg : ∑ N ∈ (á y).filter (fun N => N % q = b), Τ y N =
        ŕ q b y (y^ Ý)/ S:=by
      unfold Τ
      rw [ay,← sum_div]
      unfold ŕ
      congr 1
      unfold á
      rw [filter_filter]
      congr 1
      refine filter_congr fun N _=>⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
      have : N % 2 = b % 2 := by
        rw [← h, show q = 2 * 2 ^ (n' - 1) by
          simp only [q]; rw [← pow_succ']; congr 1; omega]
        exact (Nat.mod_mul_right_mod N 2 _).symm
      rw [𝔐,this,← 𝔐]; exact qlz
    have hqy:((q:ℕ):ℝ)≤ y:=by rw [hqR]; exact hy
    have hu:=𝓺 q b (by omega) qjt hqy hyα
    have hl:=aJ q b (by omega) qjt hqy hyα
    have e2:(2:ℝ)^(1-(n':ℤ))=2/ q:=by
      rw [zpow_sub₀ two_ne_zero,zpow_one,Ê,hqR]
    rw [qg, e2, div_sub_div _ _ q5.ne' hq0.ne', abs_div, abs_of_pos (mul_pos q5 hq0),
      div_le_div_iff₀ (mul_pos q5 hq0) (mul_pos hy0 q5)]
    have qof:(2:ℝ)≤ q:=by exact_mod_cast hq2
    have hA : |ŕ q b y (y ^ Ý) * q - S * 2| ≤ 4 * q / y := by
      have hl' : ℓ - q / y ≤ ŕ q b y (y ^ Ý) * q :=
        calc ℓ- q/ y=(ℓ/ q-1/ y)* q:=by field_simp
          _≤ _:=Â hl hq0.le
      have hu' : ŕ q b y (y ^ Ý) * q ≤ ℓ + 2 * q / y :=
        calc _≤(ℓ/ q+2/ y)* q:=Â hu hq0.le
          _= ℓ+2* q/ y:=by field_simp
      have h2l : ℓ - 2 / y ≤ S * 2 :=
        calc ℓ-2/ y=(ℓ/((2:ℕ):ℝ)-1/ y)*2:=by push_cast; field_simp
          _≤ S*2:=Â hSl (by norm_num)
      have h2u : S * 2 ≤ ℓ + 4 / y :=
        calc S*2≤(ℓ/((2:ℕ):ℝ)+2/ y)*2:=Â hSu (by norm_num)
          _= ℓ+4/ y:=by push_cast; field_simp; ring
      have hqy':4/ y≤2* q/ y:=by
        apply Å _ hy0.le; linarith
      have hqy'':2/ y≤ q/ y:=Å qof hy0.le
      have e1:4* q/ y=2* q/ y+2* q/ y:=by ring
      have e3:2* q/ y= q/ y+ q/ y:=by ring
      rw [abs_le]; constructor <;> linarith
    calc |ŕ q b y (y^ Ý)* q- S*2| * (y* S)≤4* q/ y*(y* S) :=
          Â hA (by positivity)
      _=4*(S* q):=by field_simp
  calc _ ≤ ∑ b ∈ (range q).filter Odd, 4 / (y * S) := sum_le_sum qj
    _ ≤ ∑ b ∈ range q, 4 / (y * S) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
    _= q*(4/(y* S)):=by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (-(n' : ℤ)) := by
        rw [zpow_neg,Ê,← hqR]
        rw [← hqR] at hS
        have e:(q:ℝ)*(4/(y* S))=4* q/(y* S):=by ring
        rw [e,div_le_iff₀ (by positivity)]
        calc 4*(q:ℝ)=(q:ℝ)⁻¹*(4* q^2):=by field_simp
          _≤(q:ℝ)⁻¹*(y* S):=by gcongr
lemma fu (h19:c7) :
    ∃ C c₁:ℝ,0 < c₁∧∀ (n:ℕ) (y:ℝ),1≤ n→(2:ℝ)^(3* n)≤ y→ y≤ y^ Ý →
      4*((2:ℝ)^(3* n))^2≤ y* ŕ 2 1 y (y^ Ý) →
      ∀ (Q:List ℕ→ Prop) [Ó Q],
        ê (á y) (fun N=>Q (ð n N)) ≤
         C*(2:ℝ)^(-(c₁* n))+∑' f:Fin n→ ℕ,if Q (Þ f) then ß f else 0:=by
 obtain ⟨C,c₁,hc₁,h⟩:=h19 1 one_pos
 refine ⟨C,c₁,hc₁,fun n y hn hy hyα hS Q _=>?_⟩
 classical
 have hy0:0 < y:=Ö (by positivity) hy
 have q5:0 < ŕ 2 1 y (y^ Ý):=by
    have:0 < y* ŕ 2 1 y (y^ Ý):=Ö (by positivity) hS
    exact pos_of_mul_pos_right this hy0.le
 have hw0:∀ N∈ á y,0≤ Τ y N:=fun N _=>by
    unfold Τ; rw [ay]; positivity
 have hw1:∑ N∈ á y,Τ y N=1:=by
    unfold Τ; rw [← sum_div,div_self]; rw [ay]; exact q5.ne'
 have qlc:=gV (3* n) (by omega) hy hyα hS
 have hK:=fun Fs=>h n (3* n) (by push_cast; linarith) (á y) (Τ y)
    (Ϛ y) hw0 hw1 qlc Fs
 rw [fb]
 exact ip _ _ (Ϛ y) hw0 n _ hK Q
lemma bt (f:Fin n→ ℕ):Þ (fun i=>f (Fin.rev i))=(Þ f).reverse:=by
 unfold Þ
 rw [𝕷,𝕷,← List.map_reverse,List.finRange_reverse,List.map_map]
 rfl
lemma eJ (f:Fin n→ ℕ):ß (fun i=>f (Fin.rev i))= ß f:=by
 unfold ß; rw [bt,𝓾]
lemma i1 (n i:ℕ) (hi:i≤ n) (Q:List ℕ→ Prop) [Ó Q] :
  ∑' f:Fin n→ ℕ,(if Q ((Þ f).take i) then ß f else 0) =
      ∑' h:Fin i→ ℕ,if Q (Þ h) then ß h else 0:=by
 have e:∀ h:Fin i→ ℕ,Q (Þ h)↔ Q ((õ (fun j=>h (Fin.rev j)))):=by
  intro h; unfold õ; rw [bt,𝔡]
 let ε:(Fin n→ ℕ) ≃ (Fin n→ ℕ) :=
  ⟨fun f j=>f (Fin.rev j),fun f j=>f (Fin.rev j),fun f=>by simp,fun f=>by simp⟩
 let εi:(Fin i→ ℕ) ≃ (Fin i→ ℕ) :=
  ⟨fun f j=>f (Fin.rev j),fun f j=>f (Fin.rev j),fun f=>by simp,fun f=>by simp⟩
 rw [← ε.tsum_eq,← εi.tsum_eq]
 have:=e9 n i hi Q
 simp only [õ] at this
 simp only [ε,εi,Equiv.coe_fn_mk,bt,eJ]
 convert this using 3 <;> exact if_congr Iff.rfl rfl rfl
def Ţ (lam:ℝ) (n:ℕ) (l:List ℕ):Prop :=
 ∃ i≤ n,lam < |((l.take i).sum:ℝ)-2* i|
lemma bx {n:ℕ} (P:(Fin n→ ℕ)→ Prop) [Ó P] {B:ℝ}
  (h:∀ s:Finset (Fin n→ ℕ),∑ f∈ s,(if P f then ß f else 0)≤ B) :
  ∑' f,(if P f then ß f else 0)≤ B := 𝕉 (fun f=>Ů _ f) h
lemma gY (i:ℕ) {lam:ℝ} (hl:0≤ lam) :
  ∑' h : Fin i → ℕ, (if lam < |((Þ h).sum : ℝ) - 2 * i| then ß h else 0) ≤
      2* Gn i (lam/8):=by
 classical
 refine bx _ fun s=>?_
 have hu:=g0 s hl
 have hl':=bq s hl
 rw [sum_filter] at hu hl'
 calc _ ≤ ∑ h ∈ s, ((if 2 * (i : ℝ) + lam ≤ (Þ h).sum then ß h else 0) +
       (if ((Þ h).sum:ℝ)≤2* i- lam then ß h else 0)):=by
       refine sum_le_sum fun h _=>?_
       have:=ř h
       split_ifs with h1 h2 h3 <;> first | linarith |
          (rcases lt_abs.mp h1 with h4 | h4 <;> linarith)
  _≤ _:=by rw [sum_add_distrib]; linarith
lemma k6 {i n:ℕ} (hi:1≤ i) (hin:i≤ n) (t:ℝ) :
  Gn i t≤ 𝒝 (-(t^2/ n))+ 𝒝 (-t):=by
 unfold Gn
 gcongr
open Classical in
lemma db (n : ℕ) {lam : ℝ} (hl : 0 ≤ lam) :
    ∑' f : Fin n → ℕ, (if Ţ lam n (Þ f) then ß f else 0) ≤
      2* n*(𝒝 (-((lam/8)^2/ n))+ 𝒝 (-(lam/8))):=by
  classical
  refine bx _ fun s=>?_
  calc ∑ f ∈ s, (if Ţ lam n (Þ f) then ß f else 0)
      ≤ ∑ f ∈ s, ∑ i ∈ Icc 1 n,
          (if lam < |(((Þ f).take i).sum:ℝ)-2* i| then ß f else 0):=by
        refine sum_le_sum fun f _=>?_
        split_ifs with hb
        · obtain ⟨i, hin, hi⟩ := hb
          have hi1:1≤ i:=by
            rcases 𝒴 i with rfl | h
            · simp at hi; linarith
            · exact h
          have qak:i∈ Icc 1 n:=mem_Icc.mpr ⟨hi1,hin⟩
          calc ß f= if lam < |(((Þ f).take i).sum:ℝ)-2* i| then
                ß f else 0:=by rw [if_pos hi]
            _ ≤ _ := single_le_sum (f := fun i =>
                if lam < |(((Þ f).take i).sum:ℝ)-2* i| then ß f else 0)
                (fun j _=>Ů _ f) qak
        · exact sum_nonneg fun _ _=>Ů _ f
    _ = ∑ i ∈ Icc 1 n, ∑ f ∈ s,
          (if lam < |(((Þ f).take i).sum:ℝ)-2* i| then ß f else 0) :=
        sum_comm
    _ ≤ ∑ i ∈ Icc 1 n, 2 * (𝒝 (-((lam / 8) ^ 2 / n)) + 𝒝 (-(lam / 8))) := by
        refine sum_le_sum fun i hi=>?_
        obtain ⟨hi1,hin⟩:=mem_Icc.mp hi
        have h1 := Ò.sum_le_tsum s (fun f _ => Ů _ f)
          (Š (fun f:Fin n→ ℕ =>
            lam < |(((Þ f).take i).sum:ℝ)-2* i|))
        rw [i1 n i hin (fun l=>lam < |((l.sum:ℕ):ℝ)-2* i|)] at h1
        have h2:=gY i hl
        have h3:=k6 hi1 hin (lam/8)
        linarith
    _= _:=by rw [sum_const,𝕚,nsmul_eq_mul]; push_cast; ring
lemma gI (n:ℕ) :
  ∑' f:Fin n→ ℕ,(if ((Þ f).sum:ℝ)≤2* n- n/10 then ß f else 0) ≤ 𝒝 (-((n/80:ℝ)^2/ n))+ 𝒝 (-(n/80:ℝ)):=by
 classical
 refine bx _ fun s=>?_
 have:=bq s (lam:=n/10) (by positivity)
 rw [sum_filter] at this
 unfold Gn at this
 convert this using 3 <;> ring
end À
end Tao_Sec5Prob

section Tao_Sec5Det
open Finset
namespace À
lemma iA (i j:ℕ):∀ N,ð (i+ j) N= ð i N ++ ð j (æ^[i] N):=by
 induction i with
 | zero=>intro N; simp [ð]
 | succ i ih =>
   intro N
   rw [show i+1+ j=(i+ j)+1 by omega]
   simp only [ð,ih,𝓫,𝔶]
lemma i2 {i n:ℕ} (h:i≤ n) (N:ℕ):(ð n N).take i= ð i N:=by
 obtain ⟨j,rfl⟩:∃ j,n= i+ j:=⟨n- i,by omega⟩
 rw [iA,𝕼 (a9 _ _)]
def ë:ℝ:=𝒜 (4/3)
lemma b9:0 < ë:=𝒦 (by norm_num)
lemma bP:ë < 1:=by
 have:=𝓜 (show (0:ℝ) < 4/3 by norm_num)
 unfold ë; linarith
lemma eE:ë=2* 𝒜 2- 𝒜 3:=by
 unfold ë
 rw [𝔔 (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,𝒸]
 push_cast; ring
lemma gC {N:ℕ} (hN:0 < N) (i:ℕ) :
    𝒜 N+ i* 𝒜 3-(ð i N).sum* 𝒜 2≤ 𝒜 (æ^[i] N):=by
 have h:=aa i N
 set s:=(ð i N).sum
 have qd:0 < æ^[i] N:=by
    rcases 𝒴 (æ^[i] N) with h0 | h0
    · rw [h0,mul_zero] at h; have:0 < 3^ i* N:=by positivity
      omega
    · exact h0
 have hR:(2:ℝ)^ s*(æ^[i] N:ℝ)≥3^ i* N:=by
    have:3^ i* N≤2^ s* æ^[i] N:=by rw [h]; omega
    exact_mod_cast this
 have h1:𝒜 ((3:ℝ)^ i* N)≤ 𝒜 ((2:ℝ)^ s* æ^[i] N) := 𝒧 (by positivity) hR
 rw [𝓊 (by positivity) (by positivity),𝓊 (by positivity) (by positivity), 𝒸,𝒸] at h1
 linarith
lemma gQ {N:ℕ} (hN:0 < N) (i:ℕ) (hs:2^(ð i N).sum≤ N) :
    𝒜 (æ^[i] N) ≤ 𝒜 N+ i* 𝒜 3-(ð i N).sum* 𝒜 2+ 𝒜 2:=by
 have h:=aa i N
 have qbe:=aI (ð i N)
 rw [a9] at qbe
 set s:=(ð i N).sum
 have qd:0 < æ^[i] N:=by
    rcases 𝒴 (æ^[i] N) with h0 | h0
    · rw [h0,mul_zero] at h; have:0 < 3^ i* N:=by positivity
      omega
    · exact h0
 have hR:(2:ℝ)^ s*(æ^[i] N:ℝ)≤2*(3^ i* N):=by
    have:2^ s* æ^[i] N≤2*(3^ i* N):=by
      rw [h]; have:=𝓣 (3^ i) hs; nlinarith
    exact_mod_cast this
 have h1:𝒜 ((2:ℝ)^ s* æ^[i] N)≤ 𝒜 (2*((3:ℝ)^ i* N)) := 𝒧 (by positivity) hR
 rw [𝓊 (by positivity) (by positivity),𝓊 (by positivity) (by positivity), 𝓊 (by positivity) (by positivity),𝒸,𝒸] at h1
 linarith
def Ŋ (lam:ℝ) (n₀ N:ℕ):Prop:=∀ i≤ n₀,|((ð i N).sum:ℝ)-2* i| ≤ lam
lemma ct (lam:ℝ) (n₀ N:ℕ):Ŋ lam n₀ N↔¬ Ţ lam n₀ (ð n₀ N):=by
 unfold Ŋ Ţ
 push_neg
 exact forall₂_congr fun i hi=>by rw [i2 hi]
lemma Ŋ.mono {lam:ℝ} {n₀ N j:ℕ} (h:Ŋ lam n₀ N) (hj:j≤ n₀):Ŋ lam j N :=
 fun i hi=>h i (hi.trans hj)
lemma dy {lam:ℝ} {n₀ N:ℕ} (hN:0 < N) (hg:Ŋ lam n₀ N) (hl:0≤ lam)
   (q7:(2* n₀+ lam)* 𝒜 2≤ 𝒜 N) {i:ℕ} (hi:i≤ n₀) :
   |𝒜 (æ^[i] N)-(𝒜 N- i* ë)| ≤ lam+1:=by
  have hgi:=abs_le.mp (hg i hi)
  have hl2:=𝓪
  have qco:0 < 𝒜 2:=𝒦 one_lt_two
  have lo:=gC hN i
  have hs:2^(ð i N).sum≤ N:=by
   have h1:((ð i N).sum:ℝ)* 𝒜 2≤ 𝒜 N:=by
      have:((ð i N).sum:ℝ)≤2* n₀+ lam:=by
        have:(i:ℝ)≤ n₀:=by exact_mod_cast hi
        linarith
      nlinarith
   have h2:𝒜 ((2:ℝ)^(ð i N).sum)≤ 𝒜 N:=by rw [𝒸]; exact h1
   have:=(𝓖 (by positivity) (by exact_mod_cast hN)).mp h2
   exact_mod_cast this
  have hi':=gQ hN i hs
  rw [eE]
  set s:ℝ:=((ð i N).sum:ℝ)
  have e:𝒜 N+ i* 𝒜 3- s* 𝒜 2-(𝒜 N- i*(2* 𝒜 2 - 𝒜 3))=(2* i- s)* 𝒜 2:=by ring
  have hb : |(2* i- s)* 𝒜 2| ≤ lam:=by
   rw [abs_mul,abs_of_pos qco]
   have : |2*(i:ℝ)- s| ≤ lam:=by rw [abs_sub_comm]; exact hg i hi
   nlinarith [abs_nonneg (2*(i:ℝ)- s)]
  rw [abs_le] at hb ⊢
  constructor <;> nlinarith
def ŷ (x:ℝ) (N T:ℕ):Prop:=(æ^[T] N:ℝ)≤ x∧∀ i < T,x < æ^[i] N
lemma ŷ.unique {x:ℝ} {N T T':ℕ} (h:ŷ x N T) (h':ŷ x N T'):T= T':=by
 by_contra qs
 rcases lt_or_gt_of_ne qs with q9 | q9
 · linarith [h'.2 T q9,h.1]
 · linarith [h.2 T' q9,h'.1]
lemma ŷ.pass {x:ℝ} {N T:ℕ} (h:ŷ x N T):Ő x N∧ ü x N= æ^[T] N:=by
 have hp:Ő x N:=⟨T,h.1⟩
 refine ⟨hp,?_⟩
 obtain ⟨T',h1,h2,h3⟩:=ak hp
 rw [h1,(ŷ.unique ⟨h2,h3⟩ h)]
lemma gt {x:ℝ} {N j k:ℕ} (hM:ŷ x (æ^[j] N) k)
    (qcq:∀ i < j,x < æ^[i] N):ŷ x N (j+ k):=by
  refine ⟨?_,fun i hi=>?_⟩
  · rw [add_comm,𝒪]; exact hM.1
  · rcases lt_or_ge i j with h | h
    · exact qcq i h
    · obtain ⟨d,rfl⟩:∃ d,i= j+ d:=⟨i- j,by omega⟩
      rw [add_comm,𝒪]; exact hM.2 d (by omega)
lemma fR {x:ℝ} {N j k:ℕ} (h:ŷ x N (j+ k)):ŷ x (æ^[j] N) k:=by
 refine ⟨?_,fun i hi=>?_⟩
 · rw [← 𝒪,add_comm]; exact h.1
 · rw [← 𝒪,add_comm]; exact h.2 _ (by omega)
def ϖ (x:ℝ) (k:ℕ) (w:ℝ) (E:Set ℕ) (M:ℕ):Prop :=
 Odd M∧ ŷ x M k∧ æ^[k] M∈ E ∧ |𝒜 M-(𝒜 x+ k* ë)| ≤ w
structure Ř (x lam:ℝ) (n₀ N:ℕ):Prop where
 odd:Odd N
 hl:0≤ lam
 good:Ŋ lam n₀ N
 big:(2* n₀+ lam)* 𝒜 2≤ 𝒜 N
 x0:0 < x
lemma Ř.pos {x lam:ℝ} {n₀ N:ℕ} (h:Ř x lam n₀ N):0 < N:=h.odd.pos
lemma iX {x lam w:ℝ} {n₀ N j k:ℕ} {E:Set ℕ} (hS:Ř x lam n₀ N)
   (hk:1≤ k) (hjk:j+ k≤ n₀) (hw:2*(lam+1)+1≤ w)
   (hkw:w+2*(lam+1) < k* ë) :
   ϖ x k w E (æ^[j] N)↔ ŷ x N (j+ k)∧ æ^[j+ k] N∈ E:=by
 have hx:=hS.x0
 have hN:=hS.pos
 have qm:∀ i≤ n₀,|𝒜 (æ^[i] N)-(𝒜 N- i* ë)| ≤ lam+1 :=
   fun i hi=>dy hN hS.good hS.hl hS.big hi
 have hc:=b9
 have q4:=bP
 have qd:∀ i,(0:ℝ) < æ^[i] N:=fun i=>by
   exact_mod_cast (𝒟 N i hS.odd).pos
 constructor
 · rintro ⟨-,hM,hE,qav⟩
   have qcq:∀ i < j,x < æ^[i] N:=by
     intro i hi
     have h1:=abs_le.mp (qm i (by omega))
     have h2:=abs_le.mp (qm j (by omega))
     have h3:=abs_le.mp qav
     have hij:(i:ℝ)≤ j:=by exact_mod_cast hi.le
     have:𝒜 x < 𝒜 (æ^[i] N):=by nlinarith
     exact (𝕢 hx (qd i)).mp this
   refine ⟨gt hM qcq,?_⟩
   rw [add_comm,𝒪]; exact hE
 · rintro ⟨hF,hE⟩
   refine ⟨𝒟 N j hS.odd,fR hF,?_,?_⟩
   · rw [← 𝒪,add_comm]; exact hE
   · have hlo:𝒜 (æ^[j+ k] N)≤ 𝒜 x:=𝒧 (qd _) hF.1
     have hhi:𝒜 x < 𝒜 (æ^[j+ k-1] N) := 𝔸 hx (hF.2 _ (by omega))
     have h1:=abs_le.mp (qm (j+ k) hjk)
     have h2:=abs_le.mp (qm (j+ k-1) (by omega))
     have h3:=abs_le.mp (qm j (by omega))
     have e:((j+ k-1:ℕ):ℝ)= j+ k-1:=by
        rw [𝒶 (by omega)]; push_cast; ring
     rw [e] at h2
     push_cast at h1
     rw [abs_le]; constructor <;> nlinarith
lemma fs {x lam:ℝ} {n₀ N:ℕ} (hS:Ř x lam n₀ N) (hxN:x < N)
   (qph:𝒜 N- n₀* ë+(lam+1)≤ 𝒜 x) :
   ∃ T,1≤ T∧ T≤ n₀∧ ŷ x N T ∧
     𝒜 N- 𝒜 x-(lam+1)≤ T* ë ∧
     (T:ℝ)* ë < 𝒜 N- 𝒜 x+(lam+1)+ ë:=by
 classical
 have hx:=hS.x0
 have hN:=hS.pos
 have qm:∀ i≤ n₀,|𝒜 (æ^[i] N)-(𝒜 N- i* ë)| ≤ lam+1 :=
   fun i hi=>dy hN hS.good hS.hl hS.big hi
 have qd:∀ i,(0:ℝ) < æ^[i] N:=fun i=>by
   exact_mod_cast (𝒟 N i hS.odd).pos
 have qo:∃ i,(æ^[i] N:ℝ)≤ x:=by
   refine ⟨n₀,?_⟩
   have h1:=abs_le.mp (qm n₀ Ü)
   have:𝒜 (æ^[n₀] N)≤ 𝒜 x:=by linarith
   exact (𝓖 (qd _) hx).mp this
 set T:=𝓻 qo
 have hT1:(æ^[T] N:ℝ)≤ x:=𝔁 qo
 have hT2:∀ i < T,x < æ^[i] N:=fun i hi=>lt_of_not_ge (𝔋 qo hi)
 have hTn:T≤ n₀:=𝕄 qo (by
   have h1:=abs_le.mp (qm n₀ Ü)
   have:𝒜 (æ^[n₀] N)≤ 𝒜 x:=by linarith
   exact (𝓖 (qd _) hx).mp this)
 have hT0:1≤ T:=by
   rcases 𝒴 T with h | h
   · rw [h] at hT1; simp at hT1; linarith
   · exact h
 refine ⟨T,hT0,hTn,⟨hT1,hT2⟩,?_,?_⟩
 · have h1:=abs_le.mp (qm T hTn)
   have:𝒜 (æ^[T] N)≤ 𝒜 x:=𝒧 (qd _) hT1
   linarith
 · have h1:=abs_le.mp (qm (T-1) (by omega))
   have:𝒜 x < 𝒜 (æ^[T-1] N):=𝔸 hx (hT2 _ (by omega))
   have e:((T-1:ℕ):ℝ)= T-1:=by rw [𝒶 hT0]; push_cast; ring
   rw [e] at h1
   linarith
end À
end Tao_Sec5Det

section Tao_Sec5Mix
open Finset
namespace À
def ŝ (j:ℕ) (EF:Finset ℕ) (X:ZMod (3^ j)):ℝ :=
 3^ j*∑ M∈ EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X),(1:ℝ)/ M
def ū (j:ℕ) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ):ℝ :=
 ∑ f∈ A,∑ M∈ EF,if (M:ZMod (3^ j))= é j (Þ f) then
   (3:ℝ)^ j/((2:ℝ)^(Þ f).sum* M- è (Þ f)) else 0
def Ζ (k:ℕ) (EF:Finset ℕ):ℝ :=
 3^ k*∑ M∈ EF,(1:ℝ)/ M* ï k (M:ZMod (3^ k))
lemma af (j:ℕ) (EF:Finset ℕ) (X:ZMod (3^ j)):0≤ ŝ j EF X:=by
 unfold ŝ; exact Ã (by positivity) (sum_nonneg fun _ _=>by positivity)
lemma k9 {j:ℕ} {EF:Finset ℕ} {xl xu:ℝ} (h3:(3:ℝ)^ j≤ xl) (hx:xl≤ xu)
   (hEF:∀ M∈ EF,xl≤ M∧(M:ℝ)≤ xu) (X:ZMod (3^ j)) :
   ŝ j EF X≤ 𝒜 (xu/ xl)+2*3^ j/ xl:=by
  unfold ŝ
  have hq:((3^ j:ℕ):ℝ)≤ xl:=by push_cast; exact h3
  have q8:EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X) ⊆
      (Icc ⌈xl⌉₊ ⌊xu⌋₊).filter (fun M=>M%3^ j= X.val):=by
   intro M hM
   obtain ⟨hM1,hM2⟩:=mem_filter.mp hM
   obtain ⟨h1,h2⟩:=hEF M hM1
   refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓔.mpr h1,𝓵 h2⟩,?_⟩
   rw [← hM2,𝓽]
  have h1:∑ M∈ EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X),(1:ℝ)/ M ≤
      ŕ (3^ j) X.val xl xu :=
   sum_le_sum_of_subset_of_nonneg q8 fun _ _ _=>by positivity
  have h2:=𝓺 (3^ j) X.val (by positivity) (𝔝 X) hq hx
  have h3':(0:ℝ) < 3^ j:=by positivity
  calc (3:ℝ)^ j*∑ M∈ EF.filter (fun M:ℕ=>((M:ℕ):ZMod (3^ j))= X),(1:ℝ)/ M
      ≤ 3^ j*(𝒜 (xu/ xl)/((3^ j:ℕ):ℝ)+2/ xl) :=
        Á (h1.trans h2) h3'.le
   _= _:=by push_cast; field_simp
def Ŧ (j:ℕ) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ):ℝ :=
 ∑ f∈ A,ß f* ŝ j EF (é j (Þ f))
lemma jK (j:ℕ) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ) :
  Ŧ j A EF=∑ f∈ A,∑ M∈ EF,if (M:ZMod (3^ j))= é j (Þ f) then
      ß f*(3^ j/ M) else 0:=by
 unfold Ŧ ŝ
 refine sum_congr rfl fun f _=>?_
 rw [sum_filter,mul_sum,mul_sum]
 refine sum_congr rfl fun M _=>?_
 split_ifs <;> ring
lemma ga {j:ℕ} {A:Finset (Fin j→ ℕ)} {EF:Finset ℕ} {xl:ℝ}
     (h3:2*(3:ℝ)^ j≤ xl) (hEF:∀ M∈ EF,xl≤ M) :
     |ū j A EF- Ŧ j A EF| ≤ 2*3^ j/ xl* Ŧ j A EF:=by
 rw [jK,ū,← sum_sub_distrib,mul_sum]
 refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _=>?_)
 rw [← sum_sub_distrib,mul_sum]
 refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun M hM=>?_)
 split_ifs with hc
 swap; · simp
 have qu:0 < xl:=Ö (by positivity) h3
 have hMx:=hEF M hM
 have qq:(0:ℝ) < M:=Ö qu hMx
 set s:=(Þ f).sum
 have qbe:(è (Þ f):ℝ)≤3^ j*2^ s:=by
     have:=aI (Þ f); rw [Ų] at this; exact_mod_cast this
 have hoff0:(0:ℝ)≤ è (Þ f):=by positivity
 set a:ℝ:=2^ s* M
 set b:ℝ:=(è (Þ f):ℝ)
 have ha:0 < a:=by positivity
 have hba:2* b≤ a:=by
     have:2*(3:ℝ)^ j*2^ s≤ M*2^ s:=Â (h3.trans hMx) (by positivity)
     simp only [a]; nlinarith
 have hg:ß f*(3^ j/ M)=3^ j/ a:=by
     simp only [ß,a,s,one_div,inv_pow]; field_simp
 rw [hg]
 have hab:0 < a- b:=by linarith
 have e:3^ j/(a- b)-3^ j/ a=3^ j* b/(a*(a- b)):=by field_simp; ring
 rw [e,Û (by positivity)]
 rw [div_le_iff₀ (by positivity)]
 have hb':b≤3^ j*2^ s:=qbe
 have key:b* xl≤3^ j* a:=by
     have:b* xl≤3^ j*2^ s* M :=
      mul_le_mul hb' hMx qu.le (by positivity)
     simp only [a]; linarith
 have h2:a≤2*(a- b):=by linarith
 calc 3^ j* b=3^ j* b* xl/ xl:=by field_simp
     _≤3^ j*(3^ j* a)/ xl:=by
       apply Å _ qu.le
       rw [È]; exact Á key (by positivity)
     _=2*3^ j/ xl*(3^ j/ a)*(a*(a/2)):=by field_simp
     _≤2*3^ j/ xl*(3^ j/ a)*(a*(a- b)):=by
       apply Á _ (by positivity)
       apply Á _ ha.le; linarith
open Classical in
lemma g7 (j:ℕ) (A:Finset (Fin j→ ℕ)) (X:ZMod (3^ j)) :
  ï j X=∑ f∈ A,(if é j (Þ f)= X then ß f else 0) +
      ∑' f:Fin j→ ℕ,if é j (Þ f)= X∧ f∉ A then ß f else 0:=by
 unfold ï
 have hpt:∀ f:Fin j→ ℕ,(if é j (Þ f)= X then ß f else 0) =
      (if é j (Þ f)= X∧ f∈ A then ß f else 0) +
      (if é j (Þ f)= X∧ f∉ A then ß f else 0):=by
  intro f; by_cases h1:é j (Þ f)= X <;> by_cases h2:f∈ A <;> simp [h1,h2]
 simp_rw [hpt]
 rw [Ò.tsum_add (Š _) (Š _)]
 congr 1
 rw [tsum_eq_sum (s:=A) (fun f hf=>by simp [hf])]
 refine sum_congr rfl fun f hf=>?_
 simp [hf]
open Classical in
lemma iO {j:ℕ} (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ) {cmax δ:ℝ}
    (hc:∀ X,ŝ j EF X≤ cmax)
    (hδ:∑' f:Fin j→ ℕ,(if f∉ A then ß f else 0)≤ δ) :
    0 ≤ (∑ X, ŝ j EF X * ï j X) - Ŧ j A EF ∧
      (∑ X,ŝ j EF X* ï j X)- Ŧ j A EF≤ cmax* δ:=by
 have hV : Ŧ j A EF = ∑ X, ŝ j EF X *
      ∑ f∈ A,(if é j (Þ f)= X then ß f else 0):=by
    unfold Ŧ
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _=>?_
    simp only [mul_ite,mul_zero]
    rw [sum_ite_eq]; simp [Ø]
 set T : ZMod (3 ^ j) → ℝ := fun X =>
    ∑' f:Fin j→ ℕ,if é j (Þ f)= X∧ f∉ A then ß f else 0
 have qfg:(∑ X,ŝ j EF X* ï j X)- Ŧ j A EF=∑ X,ŝ j EF X* T X:=by
    rw [hV,← sum_sub_distrib]
    refine sum_congr rfl fun X _=>?_
    rw [g7 j A X]; ring
 have hT0:∀ X,0≤ T X:=fun X=>Ú fun f=>Ů _ f
 have hTs : ∑ X, T X ≤ δ := by
    simp only [T]
    rw [← Ò.tsum_finsetSum (fun X _=>Š _)]
    refine Ä (le_of_eq ?_) hδ
    congr 1; funext f
    by_cases hf:f∈ A
    · simp [hf]
    · simp only [hf,not_false_eq_true,and_true]
      rw [sum_ite_eq]; simp
 rw [qfg]
 constructor
 · exact sum_nonneg fun X _=>Ã (af j EF X) (hT0 X)
 · calc ∑ X, ŝ j EF X * T X ≤ ∑ X, cmax * T X :=
          sum_le_sum fun X _=>Â (hc X) (hT0 X)
      _= cmax*∑ X,T X:=by rw [mul_sum]
      _ ≤ cmax* δ:=by
          have:0≤ cmax:=(af j EF 0).trans (hc 0)
          exact Á hTs this
lemma gT {k j:ℕ} (hkj:k≤ j) (EF:Finset ℕ) :
    ∑ X,ŝ j EF X* ŋ k (ï j) X= Ζ k EF:=by
  classical
  unfold ŝ ŋ Ζ
  have qpz : ∀ M : ℕ, ∑ Y' ∈ (univ : Finset (ZMod (3 ^ j))).filter
      (fun Y'=>Y'.val%3^ k=(M:ZMod (3^ j)).val%3^ k),ï j Y' =
      ï k (M:ZMod (3^ k)):=by
    intro M
    rw [bu k j hkj]
    congr 1
    refine filter_congr fun Y' _=>?_
    rw [← da hkj,map_natCast]
  have e : ∀ X : ZMod (3 ^ j), (3 : ℝ) ^ j * (∑ M ∈ EF.filter (fun M : ℕ => ((M : ℕ) : ZMod (3 ^ j)) = X),
      (1 : ℝ) / M) * ((3 : ℝ) ^ ((k : ℤ) - j) * ∑ Y' ∈ (univ : Finset (ZMod (3 ^ j))).filter
        (fun Y'=>Y'.val%3^ k= X.val%3^ k),ï j Y') =
      (3 : ℝ) ^ k * ∑ M ∈ EF, if (M : ZMod (3 ^ j)) = X then (1 : ℝ) / M *
        ∑ Y'∈(univ:Finset (ZMod (3^ j))).filter
          (fun Y'=>Y'.val%3^ k=(M:ZMod (3^ j)).val%3^ k),ï j Y' else 0:=by
    intro X
    have h3:(3:ℝ)^ j*(3:ℝ)^((k:ℤ)- j)=3^ k:=by
      rw [← Ê,← zpow_add₀ (by norm_num)]; simp
    have hR : (∑ M ∈ EF, if (M : ZMod (3 ^ j)) = X then (1 : ℝ) / M *
        ∑ Y'∈(univ:Finset (ZMod (3^ j))).filter
          (fun Y'=>Y'.val%3^ k=(M:ZMod (3^ j)).val%3^ k),ï j Y' else 0) =
        (∑ M∈ EF,if (M:ZMod (3^ j))= X then (1:ℝ)/ M else 0) *
        ∑ Y'∈(univ:Finset (ZMod (3^ j))).filter
          (fun Y'=>Y'.val%3^ k= X.val%3^ k),ï j Y':=by
      rw [sum_mul]
      refine sum_congr rfl fun M _=>?_
      split_ifs with h
      · rw [h]
      · simp
    rw [sum_filter,hR,← h3]; ring
  simp_rw [e]
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun M _=>?_
  rw [sum_ite_eq]; simp only [mem_univ,if_true]
  rw [qpz]
lemma j4 {k j : ℕ} (hkj : k ≤ j) (A:Finset (Fin j→ ℕ)) (EF:Finset ℕ)
    {xl xu δ:ℝ} (h3:2*(3:ℝ)^ j≤ xl) (hx:xl≤ xu)
    (hEF:∀ M∈ EF,xl≤ M∧(M:ℝ)≤ xu)
    (hδ:∑' f:Fin j→ ℕ,(if f∉ A then ß f else 0)≤ δ) :
    |ū j A EF- Ζ k EF| ≤
      (𝒜 (xu/ xl)+1)*(2*3^ j/ xl+ δ+ û k (ï j)):=by
  classical
  have qu:0 < xl:=Ö (by positivity) h3
  have h3' : (3 : ℝ) ^ j ≤ xl := by have:(0:ℝ)≤3^ j:=by positivity
                                    linarith
  have hε:2*3^ j/ xl≤1:=by rw [div_le_one qu]; exact h3
  set cmax:=𝒜 (xu/ xl)+1
  have hc:∀ X,ŝ j EF X≤ cmax:=fun X =>
    (k9 h3' hx hEF X).trans (by simp only [cmax]; linarith)
  have hcm:0≤ cmax:=(af j EF 0).trans (hc 0)
  have hVm0:0≤ Ŧ j A EF :=
    sum_nonneg fun f _=>Ã (ř f) (af _ _ _)
  have hVm : Ŧ j A EF ≤ cmax := by
    calc Ŧ j A EF≤∑ f∈ A,ß f* cmax :=
          sum_le_sum fun f _=>Á (hc _) (ř f)
      _=(∑ f∈ A,ß f)* cmax:=by rw [sum_mul]
      _≤1* cmax:=Â (br A) hcm
      _= cmax:=one_mul _
  have h1:=ga (A:=A) h3 (fun M hM=>(hEF M hM).1)
  obtain ⟨h2a,h2b⟩:=iO A EF hc hδ
  have h4 : |(∑ X,ŝ j EF X* ï j X)- Ζ k EF| ≤ cmax* û k (ï j):=by
    rw [← gT hkj EF,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold û
    rw [mul_sum]
    refine sum_le_sum fun X _=>?_
    rw [← mul_sub,abs_mul,Û (af j EF X)]
    exact Â (hc X) (abs_nonneg _)
  have h1' : |ū j A EF- Ŧ j A EF| ≤ cmax*(2*3^ j/ xl) :=
    h1.trans (by rw [Ø]; exact Â hVm (by positivity))
  calc |ū j A EF- Ζ k EF|
      ≤ |ū j A EF- Ŧ j A EF| +
        |(∑ X,ŝ j EF X* ï j X)- Ŧ j A EF| +
        |(∑ X,ŝ j EF X* ï j X)- Ζ k EF| := by
        have t1:=abs_sub_le (ū j A EF) (Ŧ j A EF) (Ζ k EF)
        have t2:=abs_sub_le (Ŧ j A EF) (∑ X,ŝ j EF X* ï j X) (Ζ k EF)
        have t3:=abs_sub_comm (Ŧ j A EF) (∑ X,ŝ j EF X* ï j X)
        linarith
    _ ≤ cmax*(2*3^ j/ xl)+ cmax* δ+ cmax* û k (ï j):=by
        rw [Û h2a]; linarith
    _= _:=by ring
end À
end Tao_Sec5Mix

section Tao_Sec5Count
open Finset
namespace À
open Classical
def Ş (lam:ℝ) (j K:ℕ):Finset (Fin j→ ℕ) :=
 (Ű j K).filter (fun f=>¬ Ţ lam j (Þ f))
def ŧ (x:ℝ) (k:ℕ) (w:ℝ) (E:Set ℕ):Finset ℕ :=
 (range (⌊𝒝 (𝒜 x+ k* ë+ w)⌋₊+1)).filter (ϖ x k w E)
lemma ea {lam:ℝ} {j:ℕ} {f:Fin j→ ℕ} (h:¬ Ţ lam j (Þ f)) (i:Fin j) :
  (f i:ℝ)+1≤2+2* lam:=by
 unfold Ţ at h
 push_neg at h
 have hl:i.val < (Þ f).length:=by rw [Ų]; exact i.2
 have h1:=abs_le.mp (h i.val i.2.le)
 have h2:=abs_le.mp (h (i.val+1) i.2)
 rw [List.sum_take_succ _ _ hl] at h2
 have e:(Þ f)[i.val]= f i+1:=by simp [Þ]
 rw [e] at h2
 push_cast at h1 h2
 linarith
lemma eP {j N:ℕ} (hN:Odd N) (f:Fin j→ ℕ) :
  ð j N= Þ f↔ ϔ j N= f:=by
 rw [← X1 hN]
 exact ⟨fun h=>a5 h,fun h=>by rw [h]⟩
lemma dx {lam:ℝ} {j K N:ℕ} (hN:Odd N) (hK:2* lam+2 < K) :
  ϔ j N∈ Ş lam j K↔ Ŋ lam j N:=by
 rw [ct,← X1 hN]
 unfold Ş
 rw [mem_filter]
 refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
 unfold Ű
 rw [𝔚]
 intro i
 rw [mem_range]
 have:=ea h i
 have:(ϔ j N i:ℝ) < K:=by linarith
 exact_mod_cast this
lemma bD {x w:ℝ} {k:ℕ} {E:Set ℕ} (M:ℕ) :
  M∈ ŧ x k w E↔ ϖ x k w E M:=by
 unfold ŧ
 rw [mem_filter]
 refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
 rw [mem_range,𝓸]
 apply 𝓵
 have hM:(0:ℝ) < M:=by exact_mod_cast h.1.pos
 have:=(abs_le.mp h.2.2.2).2
 rw [← 𝒿 hM]
 exact 𝒠.mpr (by linarith)
lemma iE {lam x w:ℝ} {j k K N:ℕ} {E:Set ℕ} (hN:Odd N) (hK:2* lam+2 < K) :
    (if ϖ x k w E (æ^[j] N)∧ Ŋ lam j N then (1:ℝ)/ N else 0) =
      ∑ f∈ Ş lam j K,∑ M∈ ŧ x k w E,
        if ð j N= Þ f∧ æ^[j] N= M then (1:ℝ)/ N else 0:=by
  simp only [ite_and]
  simp_rw [eP hN]
  rw [sum_comm]
  simp only [sum_ite_eq]
  by_cases hA:ϔ j N∈ Ş lam j K
  · simp only [hA,if_true,sum_ite_eq,bD]
    rw [dx hN hK] at hA; simp [hA]
  · simp only [hA,if_false,sum_const_zero]
    rw [dx hN hK] at hA; simp [hA]
lemma cZ {j:ℕ} (l:List ℕ) (M:ℕ) (qh:è l≤2^ l.sum* M) :
   (M:ZMod (3^ j))= é j l↔∃ N,2^ l.sum* M=3^ j* N+ è l:=by
 have hu:=(ϓ j).pow l.sum
 constructor
 · intro h
   have h1:((2^ l.sum* M:ℕ):ZMod (3^ j))=(è l:ZMod (3^ j)):=by
      push_cast; rw [h,Ø,Μ]
   rw [𝓮] at h1
   have h2:3^ j∣2^ l.sum* M- è l :=
      (Nat.modEq_iff_dvd' qh).mp h1.symm
   obtain ⟨N,hN⟩:=h2
   exact ⟨N,by omega⟩
 · rintro ⟨N,hN⟩
   rw [← hu.mul_left_inj,Μ]
   have:=congrArg (fun z:ℕ=>(z:ZMod (3^ j))) hN
   simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at this
   rw [show ((3:ZMod (3^ j))^ j)=0 by exact_mod_cast 𝔏 (3^ j),
      zero_mul,zero_add] at this
   rw [← this]; ring
lemma iD {lam x y w:ℝ} {j k K:ℕ} {E:Set ℕ} (hj:1≤ j) (hx:0 < x) (hy:0 < y)
    (hl:0≤ lam) {f:Fin j→ ℕ} (hf:f∈ Ş lam j K) {M:ℕ} (hM:M∈ ŧ x k w E)
    (hM3:𝒜 2+ j* 𝒜 3≤ 𝒜 x+ k* ë- w)
    (hlo:𝒜 y≤ 𝒜 x+(j+ k)* ë-(lam+ w+1))
    (hhi:𝒜 x+(j+ k)* ë+ lam+ w≤ Ý* 𝒜 y) :
    ∑ N ∈ á y, (if ð j N = Þ f ∧ æ^[j] N = M then (1 : ℝ) / N else 0) =
      if (M : ZMod (3 ^ j)) = é j (Þ f) then
        (3:ℝ)^ j/((2:ℝ)^(Þ f).sum* M- è (Þ f)) else 0:=by
  have hEp:=(bD M).mp hM
  have hMo:Odd M:=hEp.1
  have qq:(0:ℝ) < M:=by exact_mod_cast hMo.pos
  have qav:=abs_le.mp hEp.2.2.2
  have hfd:¬ Ţ lam j (Þ f):=(mem_filter.mp hf).2
  set l:=Þ f
  set s:=l.sum
  have q2:l.length= j:=Ų f
  have qd:∀ a∈ l,1≤ a:=𝔻 f
  have hM3' : 2 * (3 : ℝ) ^ j ≤ M := by
    have:𝒜 (2*(3:ℝ)^ j)≤ 𝒜 M:=by
      rw [𝓊 (by norm_num) (by positivity),𝒸]; linarith
    exact (𝓖 (by positivity) qq).mp this
  have qbe:(è l:ℝ)≤3^ j*2^ s:=by
    have:=aI l; rw [q2] at this; exact_mod_cast this
  have qh : è l ≤ 2 ^ s * M := by
    have : (è l : ℝ) ≤ 2 ^ s * M := by
      have:(3:ℝ)^ j*2^ s≤ M*2^ s :=
        Â (by linarith [show (0:ℝ)≤3^ j by positivity]) (by positivity)
      linarith
    exact_mod_cast this
  have hpt : ∀ N ∈ á y, (ð j N = l ∧ æ^[j] N = M) ↔
      2^ s* M=3^ j* N+ è l:=by
    intro N _
    constructor
    · rintro ⟨h1,h2⟩
      have:=aa j N; rw [h1,h2] at this; exact this
    · intro h
      obtain ⟨h1,h2⟩:=cT j N M l q2 qd hMo h
      exact ⟨h1.symm,h2.symm⟩
  rw [sum_congr rfl fun N hN=>by rw [if_congr (hpt N hN) rfl rfl]]
  split_ifs with hc
  · obtain ⟨N₀,hN₀⟩:=(cZ l M qh).mp hc
    have qb5 : ∀ N, 2 ^ s * M = 3 ^ j * N + è l ↔ N₀ = N := by
      intro N; constructor
      · intro h; rw [hN₀] at h
        exact (𝓠 (by positivity) (by omega:3^ j* N₀=3^ j* N))
      · rintro rfl; exact hN₀
    simp_rw [qb5]
    rw [sum_ite_eq]
    have qgt:(3:ℝ)^ j* N₀=2^ s* M- è l:=by
      have:=congrArg (fun z:ℕ=>(z:ℝ)) hN₀; push_cast at this; linarith
    have qak : N₀ ∈ á y := by
      have qa3 : Odd N₀ := by
        have qs:l≠[]:=by
          intro h; rw [h] at q2; simp at q2; omega
        have ho:=ad qs qd
        have hs1:=bo qs qd
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have h1:Even (2^ s* M):=by
          rw [𝖍]; left; exact (𝔗.mpr ⟨even_two,by omega⟩)
        rw [hN₀] at h1
        have h2:Even (3^ j* N₀):=by rw [𝖍]; right; exact hev
        have:=(𝕗.mp h1).mp h2
        exact (𝓳.mpr ho) this
      have qgb:(0:ℝ) < N₀:=by exact_mod_cast qa3.pos
      have qlw:=abs_le.mp (show |((s:ℕ):ℝ)-2* j| ≤ lam by
        unfold Ţ at hfd; push_neg at hfd
        have:=hfd j Ü
        rwa [List.take_of_length_le (by rw [q2])] at this)
      have hl2:=𝓪
      have qco:0 < 𝒜 2:=𝒦 one_lt_two
      have qpm:=eE
      have hup:(3:ℝ)^ j* N₀≤2^ s* M:=by
        rw [qgt]; linarith [show (0:ℝ)≤ è l by positivity]
      have hdn : (2 : ℝ) ^ s * M ≤ 2 * ((3 : ℝ) ^ j * N₀) := by
        rw [qgt]
        have:(3:ℝ)^ j*2^ s*2≤ M*2^ s :=
          by nlinarith [show (0:ℝ) < 2^ s by positivity]
        linarith
      have L1:=𝒧 (by positivity) hup
      have L2:=𝒧 (by positivity) hdn
      rw [𝓊 (by positivity) (by positivity), 𝓊 (by positivity) (by positivity), 𝒸,𝒸] at L1
      rw [𝓊 (by positivity) (by positivity), 𝓊 (by positivity) (by positivity), 𝓊 (by positivity) (by positivity),𝒸,𝒸] at L2
      have qoo : |((s:ℕ):ℝ)* 𝒜 2- j* 𝒜 3- j* ë| ≤ lam:=by
        rw [qpm]
        have e : ((s : ℕ) : ℝ) * 𝒜 2 - j * 𝒜 3 - j * (2 * 𝒜 2 - 𝒜 3) =
            (((s:ℕ):ℝ)-2* j)* 𝒜 2:=by ring
        rw [e,abs_mul,abs_of_pos qco]
        have : |((s:ℕ):ℝ)-2* j| ≤ lam:=abs_le.mpr qlw
        nlinarith [abs_nonneg (((s:ℕ):ℝ)-2* j)]
      have hdev':=abs_le.mp qoo
      have qhd:𝒜 y≤ 𝒜 N₀:=by push_cast at *; nlinarith
      have qg7:𝒜 N₀≤ 𝒜 (y^ Ý):=by
        rw [𝓡 hy]; push_cast at *; nlinarith
      unfold á
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,qa3⟩
      · exact 𝓔.mpr ((𝓖 hy qgb).mp qhd)
      · exact 𝓵 ((𝓖 qgb (by positivity)).mp qg7)
    rw [if_pos qak,← qgt]
    have:(0:ℝ) < 3^ j:=by positivity
    field_simp
  · refine sum_eq_zero fun N _=>?_
    rw [if_neg]
    intro h
    exact hc ((cZ l M qh).mpr ⟨N,h⟩)
lemma k3 {lam x y w:ℝ} {j k K:ℕ} {E:Set ℕ} (hj:1≤ j) (hx:0 < x) (hy:0 < y)
  (hl:0≤ lam) (hK:2* lam+2 < K)
  (hM3:𝒜 2+ j* 𝒜 3≤ 𝒜 x+ k* ë- w)
  (hlo:𝒜 y≤ 𝒜 x+(j+ k)* ë-(lam+ w+1))
  (hhi:𝒜 x+(j+ k)* ë+ lam+ w≤ Ý* 𝒜 y) :
  ∑ N∈ á y,(if ϖ x k w E (æ^[j] N)∧ Ŋ lam j N then (1:ℝ)/ N else 0) =
    ū j (Ş lam j K) (ŧ x k w E):=by
 rw [sum_congr rfl fun N hN=>iE (Ϛ y N hN) hK]
 rw [sum_comm]
 refine sum_congr rfl fun f hf=>?_
 rw [sum_comm]
 refine sum_congr rfl fun M hM=>?_
 exact iD hj hx hy hl hf hM hM3 hlo hhi
end À
end Tao_Sec5Count

section Tao_Sec5Decomp
open Finset
namespace À
open Classical
lemma kg {lam x y w a b:ℝ} {n₀ k K:ℕ} {E:Set ℕ}
    (hx:0 < x) (hy:0 < y) (hl:0≤ lam) (hk:1≤ k) (hK:2* lam+2 < K)
    (hw:2*(lam+1)+1≤ w) (hkw:w+2*(lam+1) < k* ë)
    (hT:∀ t∈ Icc ⌈a⌉₊ ⌊b⌋₊,2* k≤ t∧ t≤ n₀)
    (ha:𝒜 y- 𝒜 x+(lam+ w+1)≤ a* ë)
    (hb:b* ë≤ Ý* 𝒜 y- 𝒜 x-(lam+ w))
    (hM3:𝒜 2+ n₀* 𝒜 3≤ 𝒜 x+ k* ë- w)
    (q7:(2* n₀+ lam)* 𝒜 2≤ 𝒜 y) (hxy:x < y)
    (qph:Ý* 𝒜 y- n₀* ë+(lam+1)≤ 𝒜 x) :
    |∑ N∈ á y,(if ü x N∈ E then (1:ℝ)/ N else 0) -
        ∑ t∈ Icc ⌈a⌉₊ ⌊b⌋₊,ū (t- k) (Ş lam (t- k) K) (ŧ x k w E)| ≤
      (n₀+2)*∑ N∈ á y,(if ¬ Ŋ lam n₀ N then (1:ℝ)/ N else 0) +
      ∑ N∈ á y,(if 𝒜 N < a* ë+ 𝒜 x+(lam+1) ∨
        b* ë+ 𝒜 x-(lam+2) < 𝒜 N then (1:ℝ)/ N else 0):=by
  set Ts:=Icc ⌈a⌉₊ ⌊b⌋₊
  have hc:=b9
  have q4:=bP
  have hlog3:0 < 𝒜 3:=𝒦 (by norm_num)
  have hV:∀ t∈ Ts,ū (t- k) (Ş lam (t- k) K) (ŧ x k w E) =
      ∑ N∈ á y,(if ϖ x k w E (æ^[t- k] N)∧ Ŋ lam (t- k) N then
        (1:ℝ)/ N else 0):=by
    intro t ht
    obtain ⟨h2k,htn⟩:=hT t ht
    obtain ⟨hta,htb⟩:=mem_Icc.mp ht
    have hta':a≤ t:=𝓔.mp hta
    have htb':(t:ℝ)≤ b:=by
      have h0:0≤ b:=by
        have:(0:ℝ)≤ t:=by positivity
        by_contra hneg; push_neg at hneg
        have:⌊b⌋₊=0:=Nat.floor_eq_zero.mpr (by linarith)
        have:t=0:=by omega
        omega
      exact (𝓦 h0).mp htb
    have ecast:(((t- k:ℕ):ℝ)+ k)= t:=by rw [𝒶 (by omega)]; ring
    refine (k3 (by omega) hx hy hl hK ?_ ?_ ?_).symm
    · have:((t- k:ℕ):ℝ)≤ n₀:=by exact_mod_cast (by omega:t- k≤ n₀)
      nlinarith
    · rw [ecast]; nlinarith
    · rw [ecast]; nlinarith
  rw [sum_congr rfl hV,sum_comm,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun N hN=>?_)
  have hNo:Odd N:=Ϛ y N hN
  have hN0:(0:ℝ) < N:=by exact_mod_cast hNo.pos
  have hNI:=mem_Icc.mp (mem_filter.mp hN).1
  have hyN:y≤ N:=𝓔.mp hNI.1
  have hNy:(N:ℝ)≤ y^ Ý:=(𝓦 (by positivity)).mp hNI.2
  have qod:𝒜 y≤ 𝒜 N:=𝒧 hy hyN
  have hlN2:𝒜 N≤ Ý* 𝒜 y:=by
    rw [← 𝓡 hy]; exact 𝒧 hN0 hNy
  have ä:(0:ℝ)≤1/ N:=by positivity
  by_cases hg:Ŋ lam n₀ N
  · have hS:Ř x lam n₀ N:=⟨hNo,hl,hg,q7.trans qod,hx⟩
    obtain ⟨T,hT1,hTn,hF,hlo',hhi'⟩:=fs hS (Ö hxy hyN)
      (by linarith)
    have qg:∑ t∈ Ts,(if ϖ x k w E (æ^[t- k] N)∧ Ŋ lam (t- k) N then
        (1:ℝ)/ N else 0)= if T∈ Ts∧ æ^[T] N∈ E then (1:ℝ)/ N else 0:=by
      rw [ite_and,← sum_ite_eq Ts T (fun _=>if æ^[T] N∈ E then (1:ℝ)/ N else 0)]
      refine sum_congr rfl fun t ht=>?_
      obtain ⟨h2k,htn⟩:=hT t ht
      have hjk:t- k+ k= t:=by omega
      have qb5:=iX (E:=E) (j:=t- k) hS hk (by omega) hw hkw
      rw [hjk] at qb5
      have qlo:Ŋ lam (t- k) N:=hg.mono (by omega)
      by_cases htT:T= t
      · subst htT; simp [qb5,qlo,hF]
      · have:¬ ŷ x N t:=fun h=>htT (hF.unique h)
        simp [qb5,this,htT]
    rw [qg,if_neg (not_not.mpr hg),mul_zero,zero_add]
    have ql4:ü x N= æ^[T] N:=hF.pass.2
    rw [ql4]
    by_cases qc6:𝒜 N < a* ë+ 𝒜 x+(lam+1) ∨
        b* ë+ 𝒜 x-(lam+2) < 𝒜 N
    · rw [if_pos qc6]
      split_ifs <;> simp [Û ä]
    · push_neg at qc6
      have hTs:T∈ Ts:=by
        refine mem_Icc.mpr ⟨𝓔.mpr ?_,𝓵 ?_⟩
        · have:a* ë≤ T* ë:=by linarith
          exact le_of_mul_le_mul_right this hc
        · have:(T:ℝ)* ë≤ b* ë:=by linarith
          exact le_of_mul_le_mul_right this hc
      have qs:¬ (𝒜 N < a* ë+ 𝒜 x+(lam+1) ∨
          b* ë+ 𝒜 x-(lam+2) < 𝒜 N):=by
        rintro (h | h) <;> linarith [qc6.1,qc6.2]
      rw [if_neg qs]
      simp [hTs]
  · rw [if_pos hg]
    have qbq:(Ts.card:ℝ)≤ n₀+1:=by
      have:Ts⊆ range (n₀+1):=fun t ht=>mem_range.mpr (by have:=(hT t ht).2; omega)
      have:=card_le_card this
      rw [card_range] at this
      exact_mod_cast this
    have h1 : |(if ü x N∈ E then (1:ℝ)/ N else 0)| ≤ 1/ N:=by
      split_ifs <;> simp [Û ä]
    have h2 : |∑ t∈ Ts,(if ϖ x k w E (æ^[t- k] N)∧ Ŋ lam (t- k) N then
        (1:ℝ)/ N else 0)| ≤ (n₀+1)*(1/ N):=by
      rw [Û (sum_nonneg fun _ _=>by split_ifs <;> positivity)]
      calc _≤∑ t∈ Ts,(1:ℝ)/ N:=sum_le_sum fun _ _=>by split_ifs <;> simp [ä]
        _= Ts.card*(1/ N):=by rw [sum_const,nsmul_eq_mul]
        _≤ _:=Â qbq ä
    have h3:(0:ℝ)≤ if 𝒜 N < a* ë+ 𝒜 x+(lam+1) ∨
        b* ë+ 𝒜 x-(lam+2) < 𝒜 N then (1:ℝ)/ N else 0:=by
      split_ifs <;> positivity
    calc _ ≤ |(if ü x N∈ E then (1:ℝ)/ N else 0)| + |∑ t∈ Ts,(if ϖ x k w E
          (æ^[t- k] N)∧ Ŋ lam (t- k) N then (1:ℝ)/ N else 0)| := abs_sub _ _
      _≤1/ N+(n₀+1)*(1/ N):=Ñ h1 h2
      _≤ _:=by nlinarith
end À
end Tao_Sec5Decomp

section Tao_Sec5
open Finset Filter Topology
namespace À
lemma dk:𝒜 3 < 1.2:=by
 rw [𝕌 (by norm_num)]
 have h1:=𝕦
 have h2:(1.2:ℝ)≤ 𝒝 0.2:=by linarith [𝒰 (0.2:ℝ)]
 have:𝒝 1.2= 𝒝 1* 𝒝 0.2:=by rw [← 𝒯]; norm_num
 rw [this]; nlinarith [𝒞 1]
lemma kl:(1:ℝ)/4≤ ë:=by
 have:=𝓥 (show (0:ℝ) < 4/3 by norm_num)
 unfold ë; norm_num at this ⊢; linarith
lemma aq {s:ℝ} (hs:10^6≤ s) :
  0 < s∧10^6* s≤ s^2∧10^6* s^2≤ s^3∧10^6* s^3≤ s^4:=by
 have h0:0 < s:=by linarith
 refine ⟨h0,?_,?_,?_⟩
 · nlinarith
 · nlinarith [Á hs (Ð h0.le 2)]
 · nlinarith [Á hs (Ð h0.le 3)]
def Ŕ (s:ℝ):ℕ:=⌊s^4/10⌋₊
def kf (s:ℝ):ℕ:=⌊s^4/10^4⌋₊
def Kf (s:ℝ):ℕ:=⌊2* s^3⌋₊+3
lemma aQ (s:ℝ):((Ŕ s:ℕ):ℝ)≤ s^4/10∧ s^4/10-1 < Ŕ s :=
 ⟨𝓚 (by positivity),by have:=𝓀 (s^4/10); unfold Ŕ; linarith⟩
lemma ec (s:ℝ):((kf s:ℕ):ℝ)≤ s^4/10^4∧ s^4/10^4-1 < kf s :=
 ⟨𝓚 (by positivity),by have:=𝓀 (s^4/10^4); unfold kf; linarith⟩
lemma kh (s:ℝ):2* s^3+2 < (Kf s:ℝ):=by
 have:=𝓀 (2* s^3)
 unfold Kf; push_cast; linarith
lemma eO {lam:ℝ} {j K:ℕ} (hK:2* lam+2 < K) {f:Fin j→ ℕ}
  (h:f∉ Ş lam j K):Ţ lam j (Þ f):=by
 classical
 by_contra hd
 apply h
 unfold Ş
 rw [mem_filter]
 refine ⟨?_,hd⟩
 unfold Ű
 rw [𝔚]
 intro i
 rw [mem_range]
 have:=ea hd i
 exact_mod_cast (by linarith:(f i:ℝ) < K)
lemma iF (k:ℕ) (EF:Finset ℕ):0≤ Ζ k EF:=by
 unfold Ζ
 exact Ã (by positivity)
  (sum_nonneg fun M _=>Ã (by positivity) (cM _ _))
lemma iy {P1 P2 Z ρ1 ρ2 e1 e2 η c:ℝ} (hc:0 < c) (hP1:P1≤1) (hZ:0≤ Z)
  (h1:P1= ρ1* Z+ e1) (h2:P2= ρ2* Z+ e2) (hr1 : |ρ1* c-1| ≤ η)
  (hr2 : |ρ2* c-1| ≤ η) (hη:η≤1/2) :
  |P1- P2| ≤ 4* η*(1 + |e1|) + |e1| + |e2| := by
 have hr1':=abs_le.mp hr1
 have hr2':=abs_le.mp hr2
 have he1:=le_abs_self e1
 have qpb:=neg_abs_le e1
 have hZc:Z≤2* c*(1 + |e1|):=by
  have hρ:1/2≤ ρ1* c:=by linarith
  have:ρ1* c* Z≤ c*(1 + |e1|):=by nlinarith
  nlinarith
 have qfg : |(ρ1- ρ2)* Z| ≤ 2* η/ c* Z:=by
  rw [abs_mul,Û hZ]
  apply Â _ hZ
  rw [le_div_iff₀ hc]
  have e : |ρ1- ρ2| * c = |(ρ1- ρ2)* c| := by rw [abs_mul,abs_of_pos hc]
  rw [e,abs_le]; constructor <;> nlinarith
 have hη0:0≤ η:=Ä (abs_nonneg _) hr1
 have:2* η/ c* Z≤4* η*(1 + |e1|):=by
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]; nlinarith
 have e:P1- P2=(ρ1- ρ2)* Z+(e1- e2):=by rw [h1,h2]; ring
 rw [e]
 calc |(ρ1- ρ2)* Z+(e1- e2)| ≤ |(ρ1- ρ2)* Z| + |e1- e2| := abs_add_le _ _
  _≤ _:=by linarith [abs_sub e1 e2]
lemma bg {y:ℝ} (hy:0 < y) {N:ℕ} (hN:N∈ á y) :
  y≤ N∧(N:ℝ)≤ y^ Ý:=by
 have hNI:=mem_Icc.mp (mem_filter.mp hN).1
 exact ⟨𝓔.mp hNI.1,(𝓦 (by positivity)).mp hNI.2⟩
lemma cE {y A B:ℝ} (P:ℕ→ Prop) [Ó P]
   (h:∀ N∈ á y,P N→ A≤ N∧(N:ℝ)≤ B) :
   ∑ N∈ á y,(if P N then (1:ℝ)/ N else 0)≤ ŕ 2 1 A B:=by
 rw [← sum_filter]
 unfold ŕ
 apply sum_le_sum_of_subset_of_nonneg
 · intro N hN
   obtain ⟨hN1,hN2⟩:=mem_filter.mp hN
   obtain ⟨h1,h2⟩:=h N hN1 hN2
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓔.mpr h1,𝓵 h2⟩,
      𝔐.mp (Ϛ y N hN1)⟩
 · intro _ _ _; positivity
set_option maxHeartbeats 4000000 in
open Classical in
lemma dg {s x y β : ℝ} (hs : 10 ^ 6 ≤ s) (hx : 0 < x) (hL : 𝒜 x = s ^ 4)
    (hy:0 < y) (hly:𝒜 y= β* 𝒜 x) (hβ1:Ý≤ β) (hβ2:β≤ Ý^2)
    (hB:((Ŕ s:ℝ)+2)* ê (á y) (fun N=>¬ Ŋ (s^3) (Ŕ s) N)≤1/ s)
    (hδ : ∀ j, 1 ≤ j → j ≤ Ŕ s → (4 * s ^ 3 + 7) *
      ∑' f:Fin j→ ℕ,(if Ţ (s^3) j (Þ f) then ß f else 0)≤1/ s)
    (hO:∀ j,kf s≤ j→ j≤ Ŕ s→(4* s^3+7)* û (kf s) (ï j)≤1/ s)
    (E:Set ℕ) :
    ∃ ρ e : ℝ, ê (á y) (fun N => ü x N ∈ E) =
        ρ* Ζ (kf s) (ŧ x (kf s) (2* s^3+3) E)+ e ∧
      |e| ≤ 13000/ s ∧ |ρ*(ë/2)-1| ≤ 10^4/ s:=by
  obtain ⟨qn,hs2,hs3,hs4⟩:=aq hs
  have hs5:10^6* s^4≤ s^5:=by
    nlinarith [Á hs (Ð qn.le 4)]
  set n₀:=Ŕ s with hn₀
  set k:=kf s with hk
  set K:=Kf s with qc8
  obtain ⟨qb4,qdn⟩:=aQ s
  obtain ⟨hku,hkl⟩:=ec s
  have hKl:=kh s
  have q4:=bP
  have hc4:=kl
  have qt:=b9
  have hl3:=dk
  have qg2:0 < 𝒜 3:=𝒦 (by norm_num)
  have hl2:=𝓪
  have qco:=𝔎
  have hα:Ý=1.001:=rfl
  set ly:=𝒜 y with hlydef
  rw [hL] at hly
  have hb1:(1.001:ℝ)≤ β:=hβ1
  have hb2:β≤1.002001:=by rw [hα] at hβ2; norm_num at hβ2; linarith
  have qdr:1.001* s^4≤ ly:=by rw [hly]; exact Â hb1 (by positivity)
  have qdi:ly≤1.002001* s^4:=by rw [hly]; exact Â hb2 (by positivity)
  have hk1:1≤ k:=by
    have:(0:ℝ) < k:=by linarith
    exact_mod_cast this
  have hn0c : (s ^ 4 / 10 - 1) / 4 ≤ n₀ * ë := by
    calc (s^4/10-1)/4≤ n₀*(1/4):=by linarith
      _≤ n₀* ë:=Á hc4 (by positivity)
  have hkc : (s ^ 4 / 10 ^ 4 - 1) / 4 ≤ k * ë := by
    calc (s^4/10^4-1)/4≤ k*(1/4):=by linarith
      _≤ k* ë:=Á hc4 (by positivity)
  have qpo:(n₀:ℝ)* 𝒜 3≤ s^4/10*1.2 :=
    mul_le_mul qb4 hl3.le qg2.le (by positivity)
  set a:ℝ:=(ly- s^4+(s^3+(2* s^3+3)+1))/ ë with ha
  set b:ℝ:=(Ý* ly- s^4-(s^3+(2* s^3+3)))/ ë with hb
  have hac:a* ë= ly- s^4+(s^3+(2* s^3+3)+1):=div_mul_cancel₀ _ qt.ne'
  have hbc:b* ë= Ý* ly- s^4-(s^3+(2* s^3+3)):=div_mul_cancel₀ _ qt.ne'
  rw [hα] at hbc
  have ha0:0≤ a:=Õ (by linarith) qt.le
  have hb0:0≤ b:=by
    have:0≤ b* ë:=by rw [hbc]; linarith
    exact nonneg_of_mul_nonneg_left this qt
  have hale:a* ë≤ a:=mul_le_of_le_one_right ha0 q4.le
  have hble:b≤4*(b* ë):=by
    have:=Á hc4 hb0; linarith
  set Ts:=Icc ⌈a⌉₊ ⌊b⌋₊ with hTs
  have hT : ∀ t ∈ Ts, 2 * k ≤ t ∧ t ≤ n₀ := by
    intro t ht
    obtain ⟨h1,h2⟩:=mem_Icc.mp ht
    have h1':a≤ t:=𝓔.mp h1
    have h2':(t:ℝ)≤ b:=Ä (by exact_mod_cast h2) (𝓚 hb0)
    constructor
    · have:((2* k:ℕ):ℝ)≤ t:=by push_cast; linarith
      exact_mod_cast this
    · have:(t:ℝ)≤ n₀:=by linarith
      exact_mod_cast this
  have hxy:x < y:=by
    rw [← 𝕢 hx hy,hL]; linarith
  have q7 : (2 * n₀ + s ^ 3) * 𝒜 2 ≤ ly := by
    have:(2* n₀+ s^3)* 𝒜 2≤(2*(s^4/10)+ s^3)*0.6931471808 :=
      mul_le_mul (by linarith) hl2.le (𝒦 one_lt_two).le (by positivity)
    linarith
  have hD:=kg (lam:=s^3) (w:=2* s^3+3) (n₀:=n₀) (k:=k) (K:=K) (E:=E)
    (a:=a) (b:=b) hx hy (by positivity) hk1 (by linarith) (by linarith) (by linarith)
    hT (by rw [hL]; linarith) (by rw [hL,hα]; linarith) (by rw [hL]; linarith) q7 hxy
    (by rw [hL,hα]; linarith)
  obtain ⟨Z,hZ⟩:∃ Z,Z= Ζ k (ŧ x k (2* s^3+3) E):=⟨_,rfl⟩
  have hV : ∀ t ∈ Ts, |ū (t - k) (Ş (s ^ 3) (t - k) K) (ŧ x k (2 * s ^ 3 + 3) E) - Z|
      ≤ 3/ s:=by
    intro t ht
    obtain ⟨h2k,htn⟩:=hT t ht
    have hkj:k≤ t- k:=by omega
    have hj1:1≤ t- k:=by omega
    have hjn:t- k≤ n₀:=by omega
    set j:=t- k with hj
    set xl:=𝒝 (s^4+ k* ë-(2* s^3+3)) with hxl
    set xu:=𝒝 (s^4+ k* ë+(2* s^3+3)) with hxu
    have qox:0 < xl:=𝒞 _
    have h3j : (3 : ℝ) ^ j * s ^ 5 ≤ xl := by
      have e1:(3:ℝ)^ j= 𝒝 (j* 𝒜 3):=by
        rw [← 𝒸,𝒿 (by positivity)]
      have e2 : s ^ 5 ≤ 𝒝 (5 * s) := by
        have:s≤ 𝒝 s:=by linarith [𝒰 s]
        calc s^5≤(𝒝 s)^5:=pow_le_pow_left₀ qn.le this 5
          _= 𝒝 (5* s):=by rw [← 𝓛]; norm_num
      have hj3:(j:ℝ)* 𝒜 3≤ s^4/10*1.2 :=
        Ä (Â (by exact_mod_cast hjn) qg2.le) qpo
      rw [e1]
      calc 𝒝 (j* 𝒜 3)* s^5≤ 𝒝 (j* 𝒜 3)* 𝒝 (5* s) :=
            Á e2 (𝒞 _).le
        _= 𝒝 (j* 𝒜 3+5* s):=by rw [𝒯]
        _≤ xl:=𝒠.mpr (by linarith)
    have qit:(0:ℝ) < 3^ j:=by positivity
    have ql9:(4* s^3+7)*2* s≤ s^5:=by
      have:(4* s^3+7)*2* s=8* s^4+14* s:=by ring
      rw [this]; linarith
    have h3':2*(3:ℝ)^ j≤ xl:=by
      have:=Á (show (2:ℝ)≤ s^5 by linarith) qit.le; linarith
    have hEF:∀ M∈ ŧ x k (2* s^3+3) E,xl≤ M∧(M:ℝ)≤ xu:=by
      intro M hM
      have hE:=(bD M).mp hM
      have qq:(0:ℝ) < M:=by exact_mod_cast hE.1.pos
      have hw:=abs_le.mp hE.2.2.2
      rw [hL] at hw
      constructor
      · rw [← 𝒿 qq]; exact 𝒠.mpr (by linarith)
      · rw [← 𝒿 qq]; exact 𝒠.mpr (by linarith)
    have hδ' : ∑' f : Fin j → ℕ, (if f ∉ Ş (s ^ 3) j K then ß f else 0) ≤
        ∑' f:Fin j→ ℕ,(if Ţ (s^3) j (Þ f) then ß f else 0):=by
      refine Ò.tsum_le_tsum (fun f=>?_) (Š _) (Š _)
      by_cases hf:f∈ Ş (s^3) j K
      · rw [if_neg (not_not.mpr hf)]; exact Ů _ f
      · rw [if_pos hf,if_pos (eO (by linarith) hf)]
    rw [hZ]
    have hc:=j4 hkj (Ş (s^3) j K) (ŧ x k (2* s^3+3) E) h3'
      (𝒠.mpr (by linarith)) hEF hδ'
    have qm:𝒜 (xu/ xl)=2*(2* s^3+3):=by
      rw [hxu,hxl,← 𝕈,𝓙]; ring
    rw [qm] at hc
    have t1:(4* s^3+7)*(2*3^ j/ xl)≤1/ s:=by
      rw [← mul_div_assoc,div_le_div_iff₀ qox qn]
      have:=Á ql9 qit.le
      have e:(4* s^3+7)*(2*3^ j)* s=3^ j*((4* s^3+7)*2* s):=by ring
      rw [e]; linarith
    have t2:=hδ j hj1 hjn
    have t3:=hO j hkj hjn
    calc _ ≤ (2 * (2 * s ^ 3 + 3) + 1) * (2 * 3 ^ j / xl +
          ∑' f:Fin j→ ℕ,(if Ţ (s^3) j (Þ f) then ß f else 0) +
          û k (ï j)):=hc
      _ = (4* s^3+7)*(2*3^ j/ xl)+(4* s^3+7) *
          ∑' f:Fin j→ ℕ,(if Ţ (s^3) j (Þ f) then ß f else 0) +
          (4* s^3+7)* û k (ï j):=by ring
      _≤1/ s+1/ s+1/ s:=by linarith
      _=3/ s:=by ring
  have hsumV : |∑ t∈ Ts,ū (t- k) (Ş (s^3) (t- k) K) (ŧ x k (2* s^3+3) E) -
      Ts.card* Z| ≤ Ts.card*(3/ s):=by
    have e : ∑ t ∈ Ts, ū (t - k) (Ş (s ^ 3) (t - k) K) (ŧ x k (2 * s ^ 3 + 3) E) -
        Ts.card* Z=∑ t∈ Ts,(ū (t- k) (Ş (s^3) (t- k) K)
          (ŧ x k (2* s^3+3) E)- Z):=by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [e]
    calc _ ≤ ∑ t ∈ Ts, |ū (t - k) (Ş (s ^ 3) (t - k) K) (ŧ x k (2 * s ^ 3 + 3) E) - Z| :=
          abs_sum_le_sum_abs _ _
      _≤∑ t∈ Ts,3/ s:=sum_le_sum hV
      _= _:=by rw [sum_const,nsmul_eq_mul]
  have qbd:y= 𝒝 ly:=(𝒿 hy).symm
  have hyα:y^ Ý= 𝒝 (Ý* ly):=by rw [𝒷 hy,Ø]
  have hy2:(2:ℝ)≤ y:=by rw [qbd]; linarith [𝒰 ly]
  have hyinv:2/ y≤1:=by rw [div_le_one hy]; linarith
  have hyy:y≤ y^ Ý:=ax (by linarith)
  obtain ⟨S,qe0⟩:∃ S,S=∑ N∈ á y,(1:ℝ)/ N:=⟨_,rfl⟩
  have qoi:S= ŕ 2 1 y (y^ Ý):=by rw [qe0]; exact ay y
  have hu:𝒜 (y^ Ý/ y)=0.001* ly:=by
    rw [𝔔 (by positivity) hy.ne',𝓡 hy,hα]; ring
  have qdf:((2:ℕ):ℝ)≤ y:=by push_cast; exact hy2
  have hSu:=𝓺 2 1 (by norm_num) (by norm_num) qdf hyy
  have hSl:=aJ 2 1 (by norm_num) (by norm_num) qdf hyy
  rw [hu,← qoi] at hSu hSl
  push_cast at hSu hSl
  have q6:1/ y≤1:=by rw [div_le_one hy]; linarith
  have hSlo:0.0005* ly-1≤ S:=by linarith
  have hShi:S≤0.0005* ly+1:=by linarith
  have q5:0 < S:=by linarith
  obtain ⟨D,qeu⟩:∃ D:ℝ,D=4* s^3+5:=⟨_,rfl⟩
  have hWe : ∑ N ∈ á y, (if 𝒜 N < a * ë + 𝒜 x + (s ^ 3 + 1) ∨
      b* ë+ 𝒜 x-(s^3+2) < 𝒜 N then (1:ℝ)/ N else 0)≤ D+2:=by
    have e1:a* ë+ 𝒜 x+(s^3+1)= ly+ D:=by rw [hac,hL,qeu]; ring
    have e2:b* ë+ 𝒜 x-(s^3+2)= Ý* ly- D:=by rw [hbc,hL,hα,qeu]; ring
    rw [e1,e2]
    have hA2:y≤ 𝒝 (Ý* ly- D):=by
      rw [qbd]; exact 𝒠.mpr (by rw [hα]; linarith)
    calc _ ≤ ∑ N ∈ á y, ((if 𝒜 N < ly + D then (1 : ℝ) / N else 0) +
          (if Ý* ly- D < 𝒜 N then (1:ℝ)/ N else 0)):=by
          refine sum_le_sum fun N _=>?_
          have:(0:ℝ)≤1/ N:=by positivity
          split_ifs <;> first | linarith | (exfalso; tauto)
      _ = ∑ N ∈ á y, (if 𝒜 N < ly + D then (1 : ℝ) / N else 0) +
          ∑ N∈ á y,(if Ý* ly- D < 𝒜 N then (1:ℝ)/ N else 0) :=
          sum_add_distrib
      _ ≤ ŕ 2 1 y (𝒝 (ly + D)) + ŕ 2 1 (𝒝 (Ý * ly - D)) (y ^ Ý) := by
          apply Ñ
          · apply cE
            intro N hN hP
            have hN0:(0:ℝ) < N:=by exact_mod_cast (Ϛ y N hN).pos
            refine ⟨(bg hy hN).1,?_⟩
            rw [← 𝒿 hN0]; exact 𝒠.mpr hP.le
          · apply cE
            intro N hN hP
            have hN0:(0:ℝ) < N:=by exact_mod_cast (Ϛ y N hN).pos
            refine ⟨?_,(bg hy hN).2⟩
            rw [← 𝒿 hN0]; exact 𝒠.mpr hP.le
      _ ≤ (D / 2 + 1) + (D / 2 + 1) := by
          apply Ñ
          · have qv:y≤ 𝒝 (ly+ D):=by
              rw [qbd]; exact 𝒠.mpr (by linarith)
            have h:=𝓺 2 1 (by norm_num) (by norm_num) qdf qv
            rw [𝔔 (𝒞 _).ne' hy.ne',𝓙] at h
            push_cast at h
            have:ly+ D- ly= D:=by ring
            rw [this] at h; linarith
          · have qo2:((2:ℕ):ℝ)≤ 𝒝 (Ý* ly- D):=by push_cast; linarith
            have hAB:𝒝 (Ý* ly- D)≤ y^ Ý:=by
              rw [hyα]; exact 𝒠.mpr (by linarith)
            have h:=𝓺 2 1 (by norm_num) (by norm_num) qo2 hAB
            have qhw:𝒜 (y^ Ý/ 𝒝 (Ý* ly- D))= D:=by
              rw [hyα,← 𝕈,𝓙]; ring
            rw [qhw] at h
            push_cast at h
            have:2/ 𝒝 (Ý* ly- D)≤1:=by
              rw [div_le_one (𝒞 _)]; linarith
            linarith
      _= D+2:=by ring
  have qhr:(⌈a⌉₊:ℝ) < a+1:=𝓑 ha0
  have hceil':a≤⌈a⌉₊:=𝓎 a
  have hfl:(⌊b⌋₊:ℝ)≤ b:=𝓚 hb0
  have hfl':b-1 < ⌊b⌋₊:=by have:=𝓀 b; linarith
  have qe5:(b- a)* ë=0.001* ly-(6* s^3+7):=by
    rw [sub_mul,hac,hbc]; ring
  have hab:a≤ b:=by
    have:0≤(b- a)* ë:=by rw [qe5]; linarith
    linarith [nonneg_of_mul_nonneg_left this qt]
  have qh:⌈a⌉₊≤⌊b⌋₊+1:=by
    have:(⌈a⌉₊:ℝ) < ⌊b⌋₊+2:=by linarith
    have:⌈a⌉₊ < ⌊b⌋₊+2:=by exact_mod_cast this
    omega
  have qbq:(Ts.card:ℝ)=⌊b⌋₊+1-⌈a⌉₊:=by
    rw [hTs,𝕚,𝒶 qh]; push_cast; ring
  have qpr:b- a-1≤ Ts.card:=by rw [qbq]; linarith
  have qou:(Ts.card:ℝ)≤ b- a+1:=by rw [qbq]; linarith
  have hTc1:(Ts.card:ℝ)* ë≤0.001* ly-(6* s^3+7)+ ë:=by
    have:=Â qou qt.le
    rw [add_mul,qe5] at this; linarith
  have hTc2:0.001* ly-(6* s^3+7)- ë≤(Ts.card:ℝ)* ë:=by
    have:=Â qpr qt.le
    rw [sub_mul,qe5] at this; linarith
  have hT4 : (Ts.card : ℝ) ≤ 0.004 * ly + 1 := by
    have:b- a≤4*((b- a)* ë):=by
      have:=Á hc4 (sub_nonneg.mpr hab); linarith
    rw [qe5] at this; linarith
  obtain ⟨Num,qko⟩:∃ Num,Num=∑ N∈ á y,
      (if ü x N∈ E then (1:ℝ)/ N else 0):=⟨_,rfl⟩
  have hP:ê (á y) (fun N=>ü x N∈ E)= Num/ S:=by
    rw [qko,qe0]; rfl
  have hWb:=ex (á y) (fun N=>¬ Ŋ (s^3) n₀ N)
  rw [← qe0] at hWb
  rw [← qko] at hD
  rw [← hZ]
  refine ⟨Ts.card/ S,(Num- Ts.card* Z)/ S,?_,?_,?_⟩
  · rw [hP]; field_simp; ring
  · have qk4 : |Num - Ts.card * Z| ≤ (n₀ + 2) * (ê (á y)
        (fun N=>¬ Ŋ (s^3) n₀ N)* S)+(D+2)+ Ts.card*(3/ s):=by
      have h1:=abs_sub_le Num (∑ t∈ Ts,ū (t- k) (Ş (s^3) (t- k) K)
        (ŧ x k (2* s^3+3) E)) (Ts.card* Z)
      have key:∀ A B:ℝ,|Num-∑ t∈ Ts,ū (t- k) (Ş (s^3) (t- k) K)
          (ŧ x k (2* s^3+3) E)| ≤ (n₀+2)* A+ B →
          A= ê (á y) (fun N=>¬ Ŋ (s^3) n₀ N)* S→ B≤ D+2 →
          |Num- Ts.card* Z| ≤ (n₀+2)*(ê (á y)
            (fun N=>¬ Ŋ (s^3) n₀ N)* S)+(D+2)+ Ts.card*(3/ s):=by
        intro A B h hA hB
        rw [hA] at h
        linarith
      exact key _ _ hD (by convert hWb) (by convert hWe)
    rw [abs_div,abs_of_pos q5,div_le_div_iff₀ q5 qn]
    have hWS:(D+2)* s≤12500* S:=by
      have:(D+2)* s=4* s^4+7* s:=by rw [qeu]; ring
      rw [this]; linarith
    have hTS:Ts.card*(3/ s)* s≤60* S:=by
      rw [È,div_mul_cancel₀ _ qn.ne']; linarith
    have hBS:(n₀+2)*(ê (á y) (fun N=>¬ Ŋ (s^3) n₀ N)* S)* s≤ S:=by
      have:=Â hB (Ã q5.le qn.le)
      rw [show (1/ s)*(S* s)= S by field_simp] at this
      linarith
    calc |Num- Ts.card* Z| * s≤((n₀+2)*(ê (á y)
        (fun N=>¬ Ŋ (s^3) n₀ N)* S)+(D+2)+ Ts.card*(3/ s))* s :=
          Â qk4 qn.le
      _ = (n₀+2)*(ê (á y) (fun N=>¬ Ŋ (s^3) n₀ N)* S)* s +
          (D+2)* s+ Ts.card*(3/ s)* s:=by ring
      _≤ S+12500* S+60* S:=by linarith
      _≤13000* S:=by linarith
  · have e : Ts.card / S * (ë / 2) - 1 = (Ts.card * ë - 2 * S) / (2 * S) := by
      field_simp
    have h2S:0 < 2* S:=by linarith
    rw [e,abs_div,abs_of_pos h2S,div_le_div_iff₀ h2S qn]
    have qpk : |(Ts.card:ℝ)* ë-2* S| ≤ 6* s^3+12:=by
      rw [abs_le]; constructor <;> linarith
    calc |(Ts.card:ℝ)* ë-2* S| * s≤(6* s^3+12)* s :=
          Â qpk qn.le
      _=6* s^4+12* s:=by ring
      _≤10^4*(2* S):=by linarith
def bK (C₁ c₁:ℝ):Prop :=
  ∀ (n : ℕ) (y : ℝ), 1 ≤ n → (2 : ℝ) ^ (3 * n) ≤ y → y ≤ y ^ Ý →
    4*((2:ℝ)^(3* n))^2≤ y* ŕ 2 1 y (y^ Ý) →
    ∀ (Q : List ℕ → Prop) [Ó Q],
      ê (á y) (fun N => Q (ð n N)) ≤
        C₁*(2:ℝ)^(-(c₁* n))+∑' f:Fin n→ ℕ,if Q (Þ f) then ß f else 0
lemma eu {s x y β:ℝ} (hs:10^6≤ s) (hL:𝒜 x= s^4)
     (hy:0 < y) (hly:𝒜 y= β* 𝒜 x) (hβ1:Ý≤ β) :
     1≤ Ŕ s∧(2:ℝ)^(3* Ŕ s)≤ y∧ y≤ y^ Ý ∧
      4*((2:ℝ)^(3* Ŕ s))^2≤ y* ŕ 2 1 y (y^ Ý):=by
   obtain ⟨qn,hs2,hs3,hs4⟩:=aq hs
   obtain ⟨qb4,qdn⟩:=aQ s
   have hl2:=𝓪
   have qgp:0 < 𝒜 2:=𝒦 one_lt_two
   have hb1:(1.001:ℝ)≤ β:=hβ1
   rw [hL] at hly
   have qdr:1.001* s^4≤ 𝒜 y:=by
     rw [hly]; exact Â hb1 (by positivity)
   have qbd:y= 𝒝 (𝒜 y):=(𝒿 hy).symm
   have hy2:(2:ℝ)≤ y:=by rw [qbd]; linarith [𝒰 (𝒜 y)]
   have hyy:y≤ y^ Ý:=ax (by linarith)
   have hn2:(Ŕ s:ℝ)* 𝒜 2≤ s^4/10*0.6931471808 :=
     mul_le_mul qb4 hl2.le qgp.le (by positivity)
   have e2:∀ m:ℕ,(2:ℝ)^ m= 𝒝 (m* 𝒜 2):=fun m=>by
     rw [← 𝒸,𝒿 (by positivity)]
   refine ⟨?_,?_,hyy,?_⟩
   · have:(0:ℝ) < Ŕ s:=by linarith
     exact_mod_cast this
   · rw [e2,qbd]; apply 𝒠.mpr; push_cast; linarith
   · have hu:𝒜 (y^ Ý/ y)=0.001* 𝒜 y:=by
      rw [𝔔 (by positivity) hy.ne',𝓡 hy]; norm_num [Ý]; ring
     have qdf:((2:ℕ):ℝ)≤ y:=by push_cast; exact hy2
     have hSl:=aJ 2 1 (by norm_num) (by norm_num) qdf hyy
     rw [hu] at hSl
     push_cast at hSl
     have q6:1/ y≤1:=by rw [div_le_one hy]; linarith
     have hS1:1≤ ŕ 2 1 y (y^ Ý):=by linarith
     have h4:4*((2:ℝ)^(3* Ŕ s))^2≤ y:=by
      rw [← pow_mul,show (4:ℝ)=2^2 by norm_num,← Ï,e2,qbd]
      apply 𝒠.mpr; push_cast; linarith
     calc _≤ y:=h4
      _= y*1:=(mul_one y).symm
      _≤ _:=Á hS1 hy.le
lemma gk {s x y β:ℝ} (hs:10^6≤ s) (hx:0 < x) (hL:𝒜 x= s^4)
  (hy:0 < y) (hly:𝒜 y= β* 𝒜 x) (hβ2:β≤ Ý^2) {N:ℕ}
  (hN:N∈ á y)
  (qlg:¬ (((ð (Ŕ s) N).sum:ℕ):ℝ)≤2*(Ŕ s:ℕ)-(Ŕ s:ℕ)/10) :
  Ő x N:=by
 obtain ⟨qn,hs2,hs3,hs4⟩:=aq hs
 obtain ⟨qb4,qdn⟩:=aQ s
 set n₀:=Ŕ s
 have hl2:=𝓪
 have qco:=𝔎
 have qgp:0 < 𝒜 2:=𝒦 one_lt_two
 have hl3:=dk
 have qg2:0 < 𝒜 3:=𝒦 (by norm_num)
 have hb2:β≤1.002001:=by
  have:Ý^2=1.002001:=by norm_num [Ý]
  linarith
 rw [hL] at hly
 have qdi:𝒜 y≤1.002001* s^4:=by
  rw [hly]; exact Â hb2 (by positivity)
 refine ⟨n₀,?_⟩
 set S':=(ð n₀ N).sum
 set M:=æ^[n₀] N
 have qn8:=aa n₀ N
 have qbe:=aI (ð n₀ N)
 rw [a9] at qbe
 have hR:(2:ℝ)^ S'* M≤3^ n₀* N+3^ n₀*2^ S':=by
  have h1:((2^ S'* M:ℕ):ℝ)=((3^ n₀* N+ è (ð n₀ N):ℕ):ℝ):=by
      rw [qn8]
  push_cast at h1
  have h2:(è (ð n₀ N):ℝ)≤3^ n₀*2^ S':=by exact_mod_cast qbe
  linarith
 have hN0:(0:ℝ) < N:=by exact_mod_cast (Ϛ y N hN).pos
 have hNy:=(bg hy hN).2
 have hyα:y^ Ý= 𝒝 (1.001* 𝒜 y):=by
  rw [𝒷 hy,Ø]; rfl
 have e3:(3:ℝ)^ n₀= 𝒝 (n₀* 𝒜 3):=by
  rw [← 𝒸,𝒿 (by positivity)]
 have e2:(2:ℝ)^ S'= 𝒝 (S'* 𝒜 2):=by
  rw [← 𝒸,𝒿 (by positivity)]
 have hx2:x/2= 𝒝 (s^4- 𝒜 2):=by
  rw [𝕈,← hL,𝒿 hx,𝒿 two_pos]
 have qi6:1.9*(n₀:ℝ) < S':=by have:=not_le.mp qlg; linarith
 have hn3:(n₀:ℝ)* 𝒜 3≤ n₀*1.2:=Á hl3.le (by positivity)
 have hS2:1.9*(n₀:ℝ)* 𝒜 2≤ S'* 𝒜 2 :=
  Â qi6.le qgp.le
 have hS2':1.9*(n₀:ℝ)*0.6931471803≤1.9*(n₀:ℝ)* 𝒜 2 :=
  Á qco.le (by positivity)
 have hA:(3:ℝ)^ n₀* N≤ x/2*2^ S':=by
  calc (3:ℝ)^ n₀* N≤3^ n₀* y^ Ý:=Á hNy (by positivity)
      _= 𝒝 (n₀* 𝒜 3+1.001* 𝒜 y):=by rw [e3,hyα,𝒯]
      _≤ 𝒝 (s^4- 𝒜 2+ S'* 𝒜 2):=𝒠.mpr (by linarith)
      _= x/2*2^ S':=by rw [hx2,e2,𝒯]
 have hB:(3:ℝ)^ n₀≤ x/2:=by
  rw [e3,hx2]; exact 𝒠.mpr (by linarith)
 have qh5:(0:ℝ) < 2^ S':=by positivity
 have:(2:ℝ)^ S'* M≤2^ S'* x:=by
  have:=Â hB qh5.le
  nlinarith
 exact le_of_mul_le_mul_left this qh5
lemma gs {C₁ c₁:ℝ} (hP:bK C₁ c₁) {s x y β:ℝ} (hs:10^6≤ s)
  (hx:0 < x) (hL:𝒜 x= s^4) (hy:0 < y) (hly:𝒜 y= β* 𝒜 x)
  (hβ1:Ý≤ β) (hβ2:β≤ Ý^2) :
  ê (á y) (fun N=>¬ Ő x N) ≤
      C₁*(2:ℝ)^(-(c₁*(Ŕ s:ℕ)))+2* 𝒝 (-((Ŕ s:ℕ)/6400:ℝ)):=by
 classical
 obtain ⟨h1,h2,h3,h4⟩:=eu hs hL hy hly hβ1
 set n₀:=Ŕ s
 have qal:ê (á y) (fun N=>¬ Ő x N)≤ ê (á y)
      (fun N=>(((ð n₀ N).sum:ℕ):ℝ)≤2*(n₀:ℕ)-(n₀:ℕ)/10) :=
  𝔠 _ fun N hN hnp=>by
      by_contra hc; exact hnp (gk hs hx hL hy hly hβ2 hN hc)
 refine qal.trans ((hP n₀ y h1 h2 h3 h4
  (fun l=>((l.sum:ℕ):ℝ)≤2*(n₀:ℕ)-(n₀:ℕ)/10)).trans (Ñ Ü ?_))
 have hg:=gI n₀
 have hn0:(0:ℝ) < n₀:=by exact_mod_cast h1
 have e:((n₀:ℝ)/80)^2/ n₀= n₀/6400:=by field_simp; ring
 rw [e] at hg
 have:𝒝 (-((n₀:ℝ)/80))≤ 𝒝 (-((n₀:ℝ)/6400)) :=
  𝒠.mpr (by linarith)
 refine Ä (le_of_eq ?_) (hg.trans (by linarith))
 rfl
lemma kk {C₁ c₁:ℝ} (hP:bK C₁ c₁) {s x y β:ℝ} (hs:10^6≤ s)
   (hL:𝒜 x= s^4) (hy:0 < y) (hly:𝒜 y= β* 𝒜 x)
   (hβ1:Ý≤ β) :
   ê (á y) (fun N=>¬ Ŋ (s^3) (Ŕ s) N) ≤
      C₁*(2:ℝ)^(-(c₁*(Ŕ s:ℕ)))+2*(Ŕ s:ℕ) *
       (𝒝 (-((s^3/8)^2/(Ŕ s:ℕ)))+ 𝒝 (-(s^3/8))):=by
 classical
 obtain ⟨h1,h2,h3,h4⟩:=eu hs hL hy hly hβ1
 set n₀:=Ŕ s
 have qal:ê (á y) (fun N=>¬ Ŋ (s^3) n₀ N)≤ ê (á y)
      (fun N=>Ţ (s^3) n₀ (ð n₀ N)) :=
   𝔠 _ fun N _ hng=>by
      rw [ct,not_not] at hng; exact hng
 refine qal.trans ((hP n₀ y h1 h2 h3 h4 (Ţ (s^3) n₀)).trans (Ñ Ü ?_))
 have hg:=db n₀ (lam:=s^3) (by positivity)
 refine Ä (le_of_eq ?_) hg
 rfl
lemma dq {s : ℝ} (hs : 10 ^ 6 ≤ s) {j : ℕ} (hj1 : 1 ≤ j) (hjn : (j : ℝ) ≤ s ^ 4 / 10) :
    2 * (j : ℝ) * (𝒝 (-((s ^ 3 / 8) ^ 2 / j)) + 𝒝 (-(s ^ 3 / 8))) ≤
      4*(s^4/10)* 𝒝 (-s):=by
  obtain ⟨qn,hs2,hs3,hs4⟩:=aq hs
  have hj0:(0:ℝ) < j:=by exact_mod_cast hj1
  have h6:10^6* s^5≤ s^6:=by
    nlinarith [Á hs (Ð qn.le 5)]
  have h5:10^6* s^4≤ s^5:=by
    nlinarith [Á hs (Ð qn.le 4)]
  have hA : 𝒝 (-((s ^ 3 / 8) ^ 2 / j)) ≤ 𝒝 (-s) := by
    apply 𝒠.mpr
    have:s≤(s^3/8)^2/ j:=by
      rw [le_div_iff₀ hj0]
      have:s* j≤ s*(s^4/10):=Á hjn qn.le
      have e:s*(s^4/10)= s^5/10:=by ring
      have e2:(s^3/8)^2= s^6/64:=by ring
      rw [e2]; linarith
    linarith
  have hB:𝒝 (-(s^3/8))≤ 𝒝 (-s) :=
    𝒠.mpr (by linarith)
  have hX:=𝒞 (-s)
  calc 2 * (j : ℝ) * (𝒝 (-((s ^ 3 / 8) ^ 2 / j)) + 𝒝 (-(s ^ 3 / 8)))
      ≤ 2 * (j : ℝ) * (𝒝 (-s) + 𝒝 (-s)) :=
        Á (Ñ hA hB) (by positivity)
    _=4* j* 𝒝 (-s):=by ring
    _ ≤ 4 * (s ^ 4 / 10) * 𝒝 (-s) := by
        apply Â _ hX.le; linarith
set_option maxHeartbeats 4000000 in
open Classical in
lemma g8 : Ϭ := by
  intro h19 qpd
  obtain ⟨C₁,c₁,hc₁,hP⟩:=fu h19
  have hPT:bK C₁ c₁:=fun n y h1 h2 h3 h4 Q _=>hP n y h1 h2 h3 h4 Q
  obtain ⟨C₂,hC₂⟩:=(dO.mp qpd) 2 (by norm_num)
  obtain ⟨C₁',qfb⟩:∃ C,C= max C₁ 0:=⟨_,rfl⟩
  obtain ⟨C₂',qew⟩:∃ C,C= max C₂ 0:=⟨_,rfl⟩
  have qjk:0≤ C₁':=qfb ▸ Æ _ _
  have qoy:0≤ C₂':=qew ▸ Æ _ _
  have qhp:C₁≤ C₁':=qfb ▸ Ç _ _
  have qli:C₂≤ C₂':=qew ▸ Ç _ _
  obtain ⟨q₁,hq₁⟩:∃ q,q= c₁* 𝒜 2:=⟨_,rfl⟩
  have qd9:0 < q₁:=hq₁ ▸ mul_pos hc₁ (𝒦 one_lt_two)
  have qpi:=(tendsto_order.1 (𝔓 9)).2 (1/4)
    (by norm_num)
  have qo1:=(tendsto_order.1 (𝔓 5)).2
    (1/(4*(C₁'+1))) (by positivity)
  have hev : ∀ᶠ s : ℝ in atTop, 10 ^ 6 ≤ s ∧ s ^ 9 * 𝒝 (-s) < 1 / 4 ∧
      s^5* 𝒝 (-s) < 1/(4*(C₁'+1))∧2*10^9* C₂'+1≤ s∧20/ q₁≤ s:=by
    filter_upwards [eventually_ge_atTop (10^6),qpi,qo1,
      eventually_ge_atTop (2*10^9* C₂'+1),eventually_ge_atTop (20/ q₁)]
      with s h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨s₀,hs₀⟩:=eventually_atTop.mp hev
  obtain ⟨M,hM⟩:∃ M:ℝ,M= max s₀ (10^6):=⟨_,rfl⟩
  have qq:0 < M:=Ö (by norm_num) (hM ▸ Æ _ _)
  obtain ⟨q,hq⟩:∃ q:ℝ,q= min q₁ (1/6400):=⟨_,rfl⟩
  have hq0:0 < q:=hq ▸ lt_min qd9 (by norm_num)
  have qn5:q≤ q₁:=hq ▸ Í _ _
  have qpv:q≤1/6400:=hq ▸ Ì _ _
  obtain ⟨c,hc⟩:∃ c:ℝ,c= min (1/4) (q/10):=⟨_,rfl⟩
  have qt:0 < c:=hc ▸ lt_min (by norm_num) (by positivity)
  have hc4:c≤1/4:=hc ▸ Í _ _
  have hcq:c≤ q/10:=hc ▸ Ì _ _
  refine ⟨c,(C₁'+2)* 𝒝 q+2*10^5,𝒝 (M^4),qt,fun x hx=>?_⟩
  have qu:0 < x:=Ö (𝒞 _) hx
  have hLx:M^4≤ 𝒜 x:=by
    rw [← 𝓙 (M^4)]; exact 𝒧 (𝒞 _) hx
  have hL0:0≤ 𝒜 x:=Ä (by positivity) hLx
  obtain ⟨s,qa1⟩:∃ s:ℝ,s= 𝒜 x^((4:ℕ)⁻¹:ℝ):=⟨_,rfl⟩
  have hL:𝒜 x= s^4:=by rw [qa1,Ņ hL0 (by norm_num)]
  have hsM:M≤ s:=by
    have:=𝒹 (by positivity) hLx (by norm_num:(0:ℝ)≤((4:ℕ)⁻¹:ℝ))
    rwa [𝔿 qq.le (by norm_num),← qa1] at this
  obtain ⟨hs,h9,h5,hCs,hqs⟩:=hs₀ s (Ä (hM ▸ Ç _ _) hsM)
  obtain ⟨qn,hs2,hs3,hs4⟩:=aq hs
  have hs1:(1:ℝ)≤ s:=by linarith
  have qlr:1≤ 𝒜 x:=by rw [hL]; nlinarith
  have hx1:1≤ x:=by
    rw [← 𝒿 qu]; exact 𝓬 (by linarith)
  obtain ⟨qb4,qdn⟩:=aQ s
  obtain ⟨hku,hkl⟩:=ec s
  set n₀:=Ŕ s with hn₀
  set k:=kf s with hk
  have qp4:1≤ n₀:=by
    have:(0:ℝ) < n₀:=by linarith
    exact_mod_cast this
  have hk1:1≤ k:=by
    have:(0:ℝ) < k:=by linarith
    exact_mod_cast this
  set X:=𝒝 (-s) with hX
  have hX0:0 < X:=𝒞 _
  have e2:(2:ℝ)^(-(c₁*(n₀:ℕ)))= 𝒝 (-(q₁* n₀)):=by
    rw [𝒷 two_pos,hq₁]; congr 1; ring
  have hαα:Ý≤ Ý^2:=by norm_num [Ý]
  have q6:0 < x^ Ý:=𝒡 qu _
  have hy2:0 < x^(Ý^2):=𝒡 qu _
  have qdr:𝒜 (x^ Ý)= Ý* 𝒜 x:=𝓡 qu _
  have qdi:𝒜 (x^(Ý^2))= Ý^2* 𝒜 x:=𝓡 qu _
  have hxc:0≤ x^(-c):=by positivity
  have hA : ∀ y β : ℝ, 0 < y → 𝒜 y = β * 𝒜 x → Ý ≤ β → β ≤ Ý ^ 2 →
      ê (á y) (fun N => ¬ Ő x N) ≤
        ((C₁'+2)* 𝒝 q+2*10^5)* x^(-c):=by
    intro y β hy hly hb1 hb2
    have h:=gs hPT hs qu hL hy hly hb1 hb2
    rw [e2] at h
    set E':=𝒝 (-(q* n₀))
    have t1:C₁* 𝒝 (-(q₁* n₀))≤ C₁'* E':=by
      apply mul_le_mul qhp (𝒠.mpr ?_) (𝒞 _).le qjk
      have:=Â qn5 (show (0:ℝ)≤ n₀ by positivity)
      linarith
    have t2:𝒝 (-((n₀:ℝ)/6400))≤ E':=by
      apply 𝒠.mpr
      have:=Â qpv (show (0:ℝ)≤ n₀ by positivity)
      linarith
    have t3:E'≤ 𝒝 q* x^(-(q/10)):=by
      rw [𝒷 qu,← 𝒯]
      apply 𝒠.mpr
      rw [hL]
      have:=Á qdn.le hq0.le
      linarith
    have t4:x^(-(q/10))≤ x^(-c):=𝒣 hx1 (by linarith)
    have hE'0:0 < E':=𝒞 _
    calc _ ≤ C₁ * 𝒝 (-(q₁ * n₀)) + 2 * 𝒝 (-((n₀ : ℝ) / 6400)) := h
      _≤ C₁'* E'+2* E':=by linarith
      _=(C₁'+2)* E':=by ring
      _ ≤ (C₁'+2)*(𝒝 q* x^(-c)):=by
          apply Á _ (by linarith)
          exact t3.trans (Á t4 (𝒞 _).le)
      _≤ _:=by nlinarith
  have hδ : ∀ j, 1 ≤ j → j ≤ n₀ → (4 * s ^ 3 + 7) *
      ∑' f:Fin j→ ℕ,(if Ţ (s^3) j (Þ f) then ß f else 0)≤1/ s:=by
    intro j hj1 hjn
    have hj:(j:ℝ)≤ s^4/10:=Ä (by exact_mod_cast hjn) qb4
    have h1:=db j (lam:=s^3) (by positivity)
    have h2:=dq hs hj1 hj
    have ht0:0≤∑' f:Fin j→ ℕ,(if Ţ (s^3) j (Þ f) then ß f else 0) :=
      Ú fun f=>Ů _ f
    rw [le_div_iff₀ qn]
    have h7:4* s^3+7≤5* s^3:=by linarith
    have h89:s^8* X≤ s^9* X :=
      Â (pow_le_pow_right₀ hs1 (by norm_num)) hX0.le
    calc (4 * s ^ 3 + 7) * (∑' f : Fin j → ℕ,
          (if Ţ (s^3) j (Þ f) then ß f else 0))* s
        ≤ (5* s^3)*(4*(s^4/10)* X)* s:=by
          apply Â _ qn.le
          exact mul_le_mul h7 (h1.trans h2) ht0 (by positivity)
      _=2*(s^8* X):=by ring
      _≤1:=by linarith
  have hO : ∀ j, k ≤ j → j ≤ n₀ → (4 * s ^ 3 + 7) * û k (ï j) ≤ 1 / s := by
    intro j hkj _
    have h:=hC₂ k j hk1 hkj
    have hk0:(0:ℝ) < k:=by exact_mod_cast hk1
    rw [𝒾 hk0.le,𝔧] at h
    have hk2:s^4/(2*10^4)≤ k:=by linarith
    have hk2':(s^4/(2*10^4))^2≤(k:ℝ)^2:=pow_le_pow_left₀ (by positivity) hk2 2
    have hC:2*10^9* C₂'≤ s^4:=by linarith
    have qja:û k (ï j)≤ C₂'*((k:ℝ)^2)⁻¹ :=
      h.trans (Â qli (by positivity))
    have hsk:(4* s^3+7)* s≤5* s^4:=by nlinarith
    have p1:C₂'*((4* s^3+7)* s)≤ C₂'*(5* s^4):=Á hsk qoy
    have p2:(5* s^4)*(2*10^9* C₂')≤(5* s^4)* s^4 :=
      Á hC (by positivity)
    have e:(s^4/(2*10^4))^2= s^4* s^4/(4*10^8):=by ring
    have key:(4* s^3+7)* C₂'* s≤(k:ℝ)^2:=by nlinarith
    calc (4 * s ^ 3 + 7) * û k (ï j) ≤ (4 * s ^ 3 + 7) * (C₂' * ((k : ℝ) ^ 2)⁻¹) :=
          Á qja (by positivity)
      _=(4* s^3+7)* C₂'* s/(k:ℝ)^2/ s:=by field_simp
      _≤(k:ℝ)^2/(k:ℝ)^2/ s:=by gcongr
      _=1/ s:=by rw [div_self (by positivity)]
  have hB : ∀ y β : ℝ, 0 < y → 𝒜 y = β * 𝒜 x → Ý ≤ β →
      ((n₀:ℝ)+2)* ê (á y) (fun N=>¬ Ŋ (s^3) n₀ N)≤1/ s:=by
    intro y β hy hly hb1
    have h:=kk hPT hs hL hy hly hb1
    rw [← hn₀] at h
    have h2:=dq hs qp4 qb4
    rw [e2] at h
    have t1 : C₁ * 𝒝 (-(q₁ * n₀)) ≤ C₁' * X := by
      apply mul_le_mul qhp (𝒠.mpr ?_) (𝒞 _).le qjk
      have p1:20≤ q₁* s:=by
        have:=Á hqs qd9.le
        rwa [mul_div_cancel₀ _ qd9.ne'] at this
      have p2:=Â p1 (show (0:ℝ)≤ s^3 by positivity)
      have p3:=Á qdn.le qd9.le
      have p4:=Á (show (20:ℝ)≤ s^4 by linarith) qd9.le
      have e:q₁* s* s^3= q₁* s^4:=by ring
      nlinarith
    have hP0:=fV (á y) (fun N=>¬ Ŋ (s^3) n₀ N)
    have hPb : ê (á y) (fun N => ¬ Ŋ (s ^ 3) n₀ N) ≤
        C₁'* X+4*(s^4/10)* X:=by linarith
    have h5':=(lt_div_iff₀ (by positivity)).mp h5
    have hC5:C₁'*(s^5* X)≤(C₁'+1)*(s^5* X):=by
      have:0≤ s^5* X:=by positivity
      linarith
    rw [le_div_iff₀ qn]
    calc ((n₀:ℝ)+2)* ê (á y) (fun N=>¬ Ŋ (s^3) n₀ N)* s
        ≤ (s^4/5)*(C₁'* X+4*(s^4/10)* X)* s:=by
          apply Â _ qn.le
          exact mul_le_mul (by linarith) hPb hP0 (by positivity)
      _=0.2*(C₁'*(s^5* X))+0.08*(s^9* X):=by ring
      _≤1:=by nlinarith
  refine ⟨hA _ _ q6 qdr Ü hαα,hA _ _ hy2 qdi hαα Ü,fun E=>?_⟩
  obtain ⟨ρ1,e₁,hP1,he1,hr1⟩:=dg hs qu hL q6 qdr Ü hαα
    (hB _ _ q6 qdr Ü) hδ hO E
  obtain ⟨ρ2,e₂,hP2,he2,hr2⟩:=dg hs qu hL hy2 qdi hαα Ü
    (hB _ _ hy2 qdi hαα) hδ hO E
  have hη:(10:ℝ)^4/ s≤1/2:=by rw [div_le_iff₀ qn]; linarith
  have hr:=iy (c:=ë/2) (by linarith [b9]) (gd _ _)
    (iF _ _) hP1 hP2 hr1 hr2 hη
  have qpb : |e₁| ≤ 1:=he1.trans (by rw [div_le_one qn]; linarith)
  have qa4 : |ê (á (x ^ Ý)) (fun N => ü x N ∈ E) -
      ê (á (x^(Ý^2))) (fun N=>ü x N∈ E)| ≤ 2*10^5*(1/ s):=by
    have p:4*(10^4/ s)*(1 + |e₁|)≤4*(10^4/ s)*2 :=
      Á (by linarith) (by positivity)
    have:(10:ℝ)^4/ s=10^4*(1/ s):=by ring
    have h13:(13000:ℝ)/ s=13000*(1/ s):=by ring
    have hs':0 < 1/ s:=by positivity
    rw [this] at p hr; rw [h13] at he1 he2
    linarith
  have hsc:1/ s≤ 𝒜 x^(-c):=by
    rw [𝒾 hL0,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [qa1]
    exact 𝒣 qlr (by norm_num; linarith)
  have hlc:0≤ 𝒜 x^(-c):=by positivity
  calc _ ≤ 2 * 10 ^ 5 * (1 / s) := qa4
    _≤2*10^5* 𝒜 x^(-c):=by gcongr
    _ ≤ _ := by
        have:0≤(C₁'+2)* 𝒝 q:=by positivity
        nlinarith
end À
end Tao_Sec5

section Tao_Sec7Reduce
open Finset
namespace À
abbrev ä (n:ℕ):ZMod (3^ n):=(2:ZMod (3^ n))⁻¹
lemma du (n:ℕ):(2:ZMod (3^ n))* ä n=1 := ĺ _ (ϓ n)
def Ŵ (n:ℕ):List ℕ→ ZMod (3^ n)
 | []=>0
 | a :: l=>ä n^ a*(1+3* Ŵ n l)
lemma Zw (n:ℕ) (l:List ℕ) (a:ℕ) :
   Ŵ n (l ++ [a])= Ŵ n l+3^ l.length* ä n^(l.sum+ a):=by
 induction l with
 | nil=>simp [Ŵ]
 | cons b l ih =>
   simp only [𝔶,Ŵ,ih,𝔵,𝓷]
   ring
lemma dJ (n k:ℕ):((2:ZMod (3^ n))^ k)⁻¹= ä n^ k := 𝔾 _ _ _ (by rw [← mul_pow,du,one_pow])
lemma gw (n:ℕ):é n []=0:=by simp [é,è]
lemma gl (n a:ℕ) (l:List ℕ) :
  é n (a :: l)=3^ l.length* ä n^(a+ l.sum)+ é n l:=by
 have h:=cL n [a] l
 simp only [List.singleton_append] at h
 rw [h]
 have h1:é n [a]= ä n^ a:=by
  rw [é]; simp [è,dJ]
 rw [h1,Ï,dJ]
 ring
lemma eN (n:ℕ) (l:List ℕ):é n l= Ŵ n l.reverse:=by
 induction l with
 | nil=>simp [gw,Ŵ]
 | cons a l ih =>
   rw [gl,ih,𝕳,Zw,List.length_reverse, 𝓾]
   ring
def Ŝ (n:ℕ):ℕ→ ZMod (3^ n)→ ℂ
 | 0,_=>1
 | k+1,x=>∑' a:ℕ,(((1/2:ℝ)^(a+1):ℝ):ℂ)* ψ3 n (-(x* ä n^(a+1))) *
    Ŝ n k (3* x* ä n^(a+1))
lemma cm (a:ℕ) (z w:ℂ) (hz:‖z‖≤1) (hw:‖w‖≤1) :
  ‖(((1/2:ℝ)^ a:ℝ):ℂ)* z* w‖≤(1/2:ℝ)^ a:=by
 rw [norm_mul,norm_mul,𝓭,𝓍,Û (by positivity)]
 calc (1/2:ℝ)^ a*‖z‖*‖w‖≤(1/2:ℝ)^ a*1*1:=by gcongr
  _= _:=by ring
lemma Zz:Ò fun a:ℕ=>(1/2:ℝ)^(a+1) :=
 a4.summable
lemma bp (n:ℕ):∀ k x,‖Ŝ n k x‖≤1
  | 0,x=>by simp [Ŝ]
  | k + 1, x => by
    simp only [Ŝ]
    have hb : ∀ a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) * ψ3 n (-(x * ä n ^ (a + 1))) *
        Ŝ n k (3* x* ä n^(a+1))‖≤(1/2:ℝ)^(a+1):=fun a =>
      cm _ _ _ (ϕ _ _).le (bp n k _)
    have hs:=Ò.of_nonneg_of_le (fun _=>norm_nonneg _) hb Zz
    calc _ ≤ ∑' a : ℕ, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) * ψ3 n (-(x * ä n ^ (a + 1))) *
          Ŝ n k (3* x* ä n^(a+1))‖:=norm_tsum_le_tsum_norm hs
      _≤∑' a:ℕ,(1/2:ℝ)^(a+1):=hs.tsum_le_tsum hb Zz
      _=1:=a4.tsum_eq
lemma dB {k:ℕ} (a:ℕ) (f:Fin k→ ℕ) :
  Þ (Fin.cons a f:Fin (k+1)→ ℕ)=(a+1) :: Þ f:=by
 simp [Þ,List.ofFn_succ]
lemma fG {k:ℕ} (a:ℕ) (f:Fin k→ ℕ) :
  ß (Fin.cons a f:Fin (k+1)→ ℕ)=(1/2:ℝ)^(a+1)* ß f:=by
 rw [ß,ß,dB,𝓷,Ï]
lemma em (n:ℕ):∀ k x,Ŝ n k x =
      ∑' f:Fin k→ ℕ,(ß f:ℂ)* ψ3 n (-(x* Ŵ n (Þ f)))
    | 0,x=>by
      rw [tsum_fintype (L:=.unconditional _)]
      simp [Ŝ,ß,Þ,Ŵ]
    | k+1,x=>by
      set G:(Fin (k+1)→ ℕ)→ ℂ :=
       fun f=>(ß f:ℂ)* ψ3 n (-(x* Ŵ n (Þ f))) with hG
      have hGs:Ò G :=
       (az (fun f=>ψ3 n (-(x* Ŵ n (Þ f))))
        (fun _=>(ϕ _ _).le)).of_norm
      have qov:Ò (G∘(Fin.consEquiv fun _=>ℕ)) :=
       (Equiv.summable_iff (Fin.consEquiv fun _=>ℕ)).mpr hGs
      show Ŝ n (k+1) x=∑' f,G f
      rw [show (∑' f,G f)=∑' c,(G∘(Fin.consEquiv fun _=>ℕ)) c from
       ((Fin.consEquiv fun _=>ℕ).tsum_eq G).symm,qov.tsum_prod]
      simp only [Ŝ]
      congr 1; funext a
      rw [em n k]
      rw [← tsum_mul_left]
      congr 1; funext f
      have e1:(Fin.consEquiv fun _=>ℕ) (a,f)=(Fin.cons a f:Fin (k+1)→ ℕ):=rfl
      simp only [𝕇,e1,G,dB,fG,Ŵ]
      have e2 : -(x*(ä n^(a+1)*(1+3* Ŵ n (Þ f)))) =
        -(x* ä n^(a+1)) + -(3* x* ä n^(a+1)* Ŵ n (Þ f)):=by ring
      rw [e2,AddChar.map_add_eq_mul]
      push_cast
      ring
def b5 (n:ℕ):(Fin n→ ℕ) ≃ (Fin n→ ℕ) where
 toFun f:=fun i=>f i.rev
 invFun f:=fun i=>f i.rev
 left_inv f:=by funext i; simp
 right_inv f:=by funext i; simp
lemma dM {n:ℕ} (f:Fin n→ ℕ):Þ (b5 n f)=(Þ f).reverse:=by
 apply 𝕸
 · simp [Þ]
 · intro i h1 h2
   simp only [Þ,b5,Equiv.coe_fn_mk,𝕴,List.getElem_reverse,
      List.length_ofFn]
   congr 2
   ext; simp [Fin.rev]; omega
lemma gp {n:ℕ} (f:Fin n→ ℕ):ß (b5 n f)= ß f:=by
 rw [ß,ß,dM,𝓾]
lemma fn (n:ℕ) (ξ:ZMod (3^ n)):𝕹 n ξ= Ŝ n n ξ:=by
 rw [dl,em,← (b5 n).tsum_eq]
 congr 1; funext f
 rw [gp,dM,eN,𝔡]
lemma Zb (F:ℕ× ℕ→ ℂ) (hF:Ò F) :
  ∑' p,F p=∑' s:ℕ,∑ p∈ antidiagonal s,F p:=by
 have hF':Ò (F∘ 𝓒) :=
  (Equiv.summable_iff _).mpr hF
 rw [show (∑' p,F p)=∑' c,(F∘ 𝓒) c from
  (𝓒.tsum_eq F).symm,
  hF'.tsum_sigma' (fun s=>(hasSum_fintype _).summable)]
 congr 1; funext s
 rw [← Ġ,← tsum_fintype (L:=.unconditional _)]
 rfl
lemma gh (n m:ℕ) (x:ZMod (3^ n)) :
  Ŝ n (m+2) x=∑' s:ℕ,(((1/2:ℝ)^(s+2):ℝ):ℂ) *
     (∑ p∈ antidiagonal s,ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(s+2)))) *
     Ŝ n m (9* x* ä n^(s+2)):=by
 set F:ℕ× ℕ→ ℂ:=fun p=>(((1/2:ℝ)^(p.1+ p.2+2):ℝ):ℂ) *
     ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(p.1+ p.2+2))) *
     Ŝ n m (9* x* ä n^(p.1+ p.2+2)) with hF
 have hFb:∀ p:ℕ× ℕ,‖F p‖≤(1/2:ℝ)^(p.1+1)*(1/2:ℝ)^(p.2+1):=by
  intro p
  have:=cm (p.1+ p.2+2)
     (ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(p.1+ p.2+2))))
     (Ŝ n m (9* x* ä n^(p.1+ p.2+2))) (ϕ n _).le (bp n m _)
  calc ‖F p‖≤(1/2:ℝ)^(p.1+ p.2+2):=this
     _= _:=by rw [← Ï]; ring_nf
 have qam:Ò fun p:ℕ× ℕ=>(1/2:ℝ)^(p.1+1)*(1/2:ℝ)^(p.2+1) :=
  Ò.mul_of_nonneg (f:=fun a:ℕ=>(1/2:ℝ)^(a+1))
     (g:=fun a:ℕ=>(1/2:ℝ)^(a+1)) Zz Zz
     (fun _=>by positivity) (fun _=>by positivity)
 have hFs:Ò F:=(Ò.of_nonneg_of_le (fun _=>norm_nonneg _) hFb qam).of_norm
 have step1:Ŝ n (m+2) x=∑' p,F p:=by
  rw [hFs.tsum_prod]
  simp only [Ŝ]
  congr 1; funext a
  rw [← tsum_mul_left]
  congr 1; funext b
  simp only [F]
  have e1:3*(3* x* ä n^(a+1))* ä n^(b+1)=9* x* ä n^(a+ b+2):=by
     ring
  have e2 : -(3* x* ä n^(a+1)* ä n^(b+1)) =
        -(3* x* ä n^(a+ b+2)):=by ring
  have e3 : -(x* ä n^(a+1)+3* x* ä n^(a+ b+2)) =
        -(x* ä n^(a+1)) + -(3* x* ä n^(a+ b+2)):=by ring
  rw [e1,e2,e3,AddChar.map_add_eq_mul]
  have e4:(1/2:ℝ)^(a+ b+2)=(1/2:ℝ)^(a+1)*(1/2:ℝ)^(b+1):=by
     rw [← Ï]; ring_nf
  rw [e4]
  push_cast
  ring
 rw [step1,Zb F hFs]
 congr 1; funext s
 rw [𝒱,𝓢]
 apply 𝒢 rfl
 intro p hp
 rw [𝕠] at hp
 simp only [F,hp]
def nd (t:ℝ):ℝ := |t- round t|
lemma jj (t:ℝ):0≤ nd t:=abs_nonneg _
def ao (n:ℕ) (ε:ℝ) (y:ZMod (3^ n)):Prop:=ε < nd ((y.val:ℝ)/3^ n)
lemma go (n:ℕ) (y:ZMod (3^ n)) :
  ψ3 n (-y)= 𝓱 (((-2* Real.pi *
      ((y.val:ℝ)/3^ n- round ((y.val:ℝ)/3^ n)):ℝ):ℂ)* 𝓩):=by
 have hy : -y=(((-(y.val:ℤ)):ℤ):ZMod (3^ n)):=by
  push_cast; rw [𝒺]
 rw [hy,ψ3,𝔦]
 set t:ℝ:=(y.val:ℝ)/3^ n
 set r:ℤ:=round t
 have h3:(3:ℂ)^ n≠0:=pow_ne_zero _ (by norm_num)
 have key:2* Real.pi* 𝓩*((-(y.val:ℤ):ℤ):ℂ)/((3^ n:ℕ):ℂ) =
      (((-2* Real.pi*(t- r)):ℝ):ℂ)* 𝓩+(-r:ℤ)*(2* Real.pi* 𝓩):=by
  simp only [t]
  push_cast
  field_simp
  ring
 rw [key,đ,Đ,mul_one]
lemma eI {n:ℕ} {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) (y:ZMod (3^ n))
  (hy:ao n ε y):‖ψ3 n (-y)+1‖≤2* 𝒝 (-ε^3):=by
 rw [go]
 set θ:ℝ:=(y.val:ℝ)/3^ n- round ((y.val:ℝ)/3^ n)
 have h:=gM (θ:=θ) qb hε1 hy (abs_sub_round _)
 have e:𝓱 (((-2* Real.pi* θ:ℝ):ℂ)* 𝓩)+1 =
      2*((1+ 𝓱 (((-2* Real.pi* θ:ℝ):ℂ)* 𝓩))/2):=by ring
 rw [e,norm_mul]
 simp only [ĉ]
 linarith
def â (c:ℕ):ℝ:=((c:ℝ)+1)*(1/2)^(c+2)
lemma Ō (c:ℕ):0≤ â c:=by unfold â; positivity
lemma Ν:HasSum â 1:=by
 have h1:=hasSum_coe_mul_geometric_of_norm_lt_one (𝕜:=ℝ) (r:=1/2) (by norm_num)
 have h2:=hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
 have h3:=(h1.add h2).mul_left (1/4)
 have e:â= fun i:ℕ=>1/4*((i:ℝ)*(1/2)^ i+(1/2)^ i):=by
  funext c; unfold â; rw [Ï]; ring
 have e2:(1/4:ℝ)*(1/2/(1-1/2)^2+(1-1/2)⁻¹)=1:=by norm_num
 rw [e2] at h3
 rw [e]; exact h3
lemma Κ:Ò â:=Ν.summable
open Classical in
def ų (n:ℕ) (ε:ℝ) (x:ZMod (3^ n)) (c:ℕ):ℝ :=
 if c=1∧ ao n ε (2* x* ä n^3) then 𝒝 (-ε^3) else 1
lemma aA (n:ℕ) (ε:ℝ) (x:ZMod (3^ n)) (c:ℕ) :
  0≤ ų n ε x c:=by
 unfold ų; split_ifs <;> positivity
lemma cn (n:ℕ) {ε:ℝ} (hε:0≤ ε) (x:ZMod (3^ n)) (c:ℕ) :
  ų n ε x c≤1:=by
 unfold ų; split_ifs
 · rw [𝒵]; have:=Ð hε 3; linarith
 · exact Ü
def ũ (n:ℕ) (ε:ℝ):ℕ→ ZMod (3^ n)→ ℝ
 | 0,_=>1
 | k+1,x=>∑' c:ℕ,â c* ų n ε x c* ũ n ε k (9* x* ä n^(c+2))
lemma au (n:ℕ) {ε:ℝ} (hε:0≤ ε) :
     ∀ k x,0≤ ũ n ε k x∧ ũ n ε k x≤1
   | 0,x=>by simp [ũ]
   | k+1,x=>by
     simp only [ũ]
     have hb:∀ c,0≤ â c* ų n ε x c* ũ n ε k (9* x* ä n^(c+2)) ∧
       â c* ų n ε x c* ũ n ε k (9* x* ä n^(c+2))≤ â c:=by
      intro c
      obtain ⟨h0,h1⟩:=au n hε k (9* x* ä n^(c+2))
      have w0:=aA n ε x c
      have w1:=cn n hε x c
      have p0:=Ō c
      refine ⟨by positivity,?_⟩
      calc _≤ â c*1*1:=by gcongr
       _= _:=by ring
     have hs:=Ò.of_nonneg_of_le (fun c=>(hb c).1) (fun c=>(hb c).2) Κ
     refine ⟨Ú fun c=>(hb c).1,?_⟩
     calc _≤∑' c,â c:=hs.tsum_le_tsum (fun c=>(hb c).2) Κ
      _=1:=Ν.tsum_eq
lemma eZ (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : ZMod (3 ^ n))
    (g:ℕ→ ℝ) (qa:∀ c,0≤ g c) (hg1:∀ c,g c≤1) :
    Ò fun c=>â c* ų n ε x c* g c :=
 Ò.of_nonneg_of_le
    (fun c=>Ã (Ã (Ō c) (aA n ε x c)) (qa c))
    (fun c => by
      have:=cn n hε x c
      have:=Ō c
      have:=aA n ε x c
      calc â c * ų n ε x c * g c ≤ â c * 1 * 1 :=
            mul_le_mul (Á (by assumption) (by assumption)) (hg1 c) (qa c)
              (by positivity)
       _= â c:=by ring)
    Κ
lemma gu {n:ℕ} {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) (x:ZMod (3^ n))
   (s:ℕ) :
   ‖∑ p∈ antidiagonal s,ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(s+2)))‖ ≤
      ((s:ℝ)+1)* ų n ε x s:=by
 unfold ų
 split_ifs with hw
 · obtain ⟨rfl,hw⟩:=hw
   have hh:=du n
   have e:∑ p∈ antidiagonal 1,ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(1+2))) =
       ψ3 n (-(5* x* ä n^3))*(ψ3 n (-(2* x* ä n^3))+1):=by
      rw [Finset.Nat.antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero,Ĭ,ġ, 𝕑]
      simp only [Function.Embedding.coe_prodMap,Function.Embedding.coeFn_mk,Prod.map,
       Nat.succ_eq_add_one,zero_add,id]
      have e1 : -(x* ä n^(0+1)+3* x* ä n^(1+2)) =
          -(5* x* ä n^3) + -(2* x* ä n^3):=by
       linear_combination (x* ä n*(2* ä n+1))* hh
      have e2 : -(x* ä n^(1+1)+3* x* ä n^(1+2)) = -(5* x* ä n^3):=by
       linear_combination (x* ä n^2)* hh
      rw [e1,e2,AddChar.map_add_eq_mul]
      ring
   rw [e,norm_mul,ϕ,one_mul]
   have:=eI qb hε1 _ hw
   push_cast
   linarith
 · calc _≤∑ p∈ antidiagonal s,
          ‖ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(s+2)))‖:=norm_sum_le _ _
      _=∑ p∈ antidiagonal s,(1:ℝ):=by simp_rw [ϕ]
      _=((s:ℝ)+1)*1:=by simp [Finset.Nat.card_antidiagonal]
lemma d8 {n:ℕ} {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100) :
    ∀ m x,‖Ŝ n m x‖≤ ũ n ε (m/2) x
  | 0,x=>by simp [Ŝ,ũ]
  | 1,x=>by simpa [ũ] using bp n 1 x
  | m + 2, x => by
    rw [gh,show (m+2)/2= m/2+1 by omega]
    simp only [ũ]
    have hε:0≤ ε:=qb.le
    set g:ℕ→ ℝ:=fun c=>ũ n ε (m/2) (9* x* ä n^(c+2))
    have hb : ∀ s : ℕ, ‖(((1 / 2 : ℝ) ^ (s + 2) : ℝ) : ℂ) *
        (∑ p∈ antidiagonal s,ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(s+2)))) *
        Ŝ n m (9* x* ä n^(s+2))‖≤ â s* ų n ε x s* g s:=by
      intro s
      rw [norm_mul,norm_mul,𝓭,𝓍,Û (by positivity)]
      have h1:=gu qb hε1 x s
      have h2:=d8 qb hε1 m (9* x* ä n^(s+2))
      have h3:=aA n ε x s
      calc (1 / 2 : ℝ) ^ (s + 2) * ‖∑ p ∈ antidiagonal s,
            ψ3 n (-(x* ä n^(p.1+1)+3* x* ä n^(s+2)))‖ *
            ‖Ŝ n m (9* x* ä n^(s+2))‖ ≤
            (1/2:ℝ)^(s+2)*(((s:ℝ)+1)* ų n ε x s)* g s:=by
            gcongr
        _= _:=by unfold â; ring
    have hg:=eZ n hε x g
      (fun c=>(au n hε _ _).1) (fun c=>(au n hε _ _).2)
    have hs:=Ò.of_nonneg_of_le (fun _=>norm_nonneg _) hb hg
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hg)
def eC:Prop :=
  ∃ ε:ℝ,0 < ε∧ ε≤1/100∧∀ A:ℝ,0 < A→∃ C:ℝ,∀ n:ℕ,1≤ n →
    ∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val)→ ũ n ε (n/2) ξ≤ C*(n:ℝ)^(-A)
lemma fC (h:eC):𝕺:=by
 obtain ⟨ε,qb,hε1,hA⟩:=h
 intro A hA0
 obtain ⟨C,hC⟩:=hA A hA0
 refine ⟨C,fun n hn ξ hξ=>?_⟩
 rw [fn]
 exact (d8 qb hε1 n ξ).trans (hC n hn ξ hξ)
end À
end Tao_Sec7Reduce

section Tao_Sec7Q
open Finset
namespace À
def u2 (n:ℕ):(ZMod (3^ n))ˣ:=(ϓ n).unit
lemma cc (n:ℕ):((u2 n:(ZMod (3^ n))ˣ):ZMod (3^ n))=2:=IsUnit.unit_spec _
lemma iS (n:ℕ):ä n=((u2 n^(-1:ℤ):(ZMod (3^ n))ˣ):ZMod (3^ n)):=by
 apply 𝔾
 rw [← cc n,← Units.val_mul,zpow_neg_one,mul_inv_cancel,Units.val_one]
lemma dV (n k:ℕ) :
  ä n^ k=((u2 n^(-(k:ℤ)):(ZMod (3^ n))ˣ):ZMod (3^ n)):=by
 rw [iS,← Units.val_pow_eq_pow_val,← Ê,← zpow_mul]
 congr 2; ring
lemma ji (n:ℕ):(2:ZMod (3^ n))=((u2 n^(1:ℤ):(ZMod (3^ n))ˣ):ZMod (3^ n)):=by
 rw [zpow_one,cc]
def Ϫ (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ZMod (3^ n) :=
 ξ*9^ j*((u2 n^(-l):(ZMod (3^ n))ˣ):ZMod (3^ n))
def ż (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ZMod (3^ n) :=
 ξ*9^(j-1)*((u2 n^(1- l):(ZMod (3^ n))ˣ):ZMod (3^ n))
def ù (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):Prop :=
 1≤ j∧ j≤ n/2∧ ao n ε (ż n ξ j l)
lemma i4 (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
   2* Ϫ n ξ j l* ä n^3= ż n ξ (j+1) (l+3):=by
  rw [Ϫ,ż,dV,ji,𝔭]
  have : ((u2 n ^ (1 : ℤ) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) * (ξ * 9 ^ j *
      ((u2 n^(-l):(ZMod (3^ n))ˣ):ZMod (3^ n))) *
      ((u2 n^(-((3:ℕ):ℤ)):(ZMod (3^ n))ˣ):ZMod (3^ n)) =
      ξ * 9 ^ j * ((u2 n ^ (1 : ℤ) * u2 n ^ (-l) * u2 n ^ (-((3 : ℕ) : ℤ)) :
        (ZMod (3^ n))ˣ):ZMod (3^ n)):=by
   push_cast; ring
  rw [this,← zpow_add,← zpow_add]
  congr 3; push_cast; ring
lemma gc (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) (c : ℕ) :
   9* Ϫ n ξ j l* ä n^(c+2)= Ϫ n ξ (j+1) (l+((c+2:ℕ):ℤ)):=by
  rw [Ϫ,Ϫ,dV,É]
  have : 9 * (ξ * 9 ^ j * ((u2 n ^ (-l) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))) *
      ((u2 n^(-((c+2:ℕ):ℤ)):(ZMod (3^ n))ˣ):ZMod (3^ n)) =
      ξ * (9 ^ j * 9) * ((u2 n ^ (-l) * u2 n ^ (-((c + 2 : ℕ) : ℤ)) :
        (ZMod (3^ n))ˣ):ZMod (3^ n)):=by
   push_cast; ring
  rw [this,← zpow_add]
  congr 3; ring
def ø (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 ũ n ε (n/2- j) (Ϫ n ξ j l)
open Classical in
def Qf (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 (if ù n ε ξ j l then 𝒝 (-ε^3) else 1)* ø n ε ξ j l
lemma jW (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ø n ε ξ 0 0= ũ n ε (n/2) ξ:=by
 simp [ø,Ϫ]
lemma aS {n:ℕ} (ε:ℝ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:n/2≤ j) (l:ℤ) :
  ø n ε ξ j l=1:=by
 rw [ø,Nat.sub_eq_zero_of_le hj,ũ]
open Classical in
lemma c6 {n:ℕ} (ε:ℝ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:j < n/2) (l:ℤ) :
  ø n ε ξ j l=∑' c:ℕ,â c *
      (if c=1∧ ù n ε ξ (j+1) (l+3) then 𝒝 (-ε^3) else 1) *
      ø n ε ξ (j+1) (l+((c+2:ℕ):ℤ)):=by
 rw [ø,show n/2- j=(n/2-(j+1))+1 by omega,ũ]
 congr 1; funext c
 rw [gc,← ø]
 congr 2
 unfold ų
 rw [i4]
 have hw:ù n ε ξ (j+1) (l+3)↔ ao n ε (ż n ξ (j+1) (l+3)) :=
  ⟨fun h=>h.2.2,fun h=>⟨by omega,by omega,h⟩⟩
 simp only [hw]
lemma ϑ (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  0≤ ø n ε ξ j l∧ ø n ε ξ j l≤1 :=
 au n hε _ _
lemma cB (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  0≤ Qf n ε ξ j l∧ Qf n ε ξ j l≤1:=by
 obtain ⟨h0,h1⟩:=ϑ n hε ξ j l
 unfold Qf
 have he:𝒝 (-ε^3)≤1:=by
  rw [𝒵]; have:=Ð hε 3; linarith
 split_ifs
 · exact ⟨by positivity,by nlinarith [𝒞 (-ε^3)]⟩
 · simp [h0,h1]
def mw (n j:ℕ):ℝ:=max (((n/2:ℕ):ℝ)- j) 1
lemma aU (n j:ℕ):1≤ mw n j:=Æ _ _
lemma Α (n j:ℕ):0 < mw n j:=Ö one_pos (aU n j)
def eF (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→∃ C:ℝ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ (j:ℕ),1≤ j→∀ l:ℤ,Qf n ε ξ j l≤ C* mw n j^(-A)
lemma i8:𝒝 (1/6)≤6/5:=by
 have h:=𝒰 (-(1/6:ℝ))
 have hp:=𝒞 (1/6:ℝ)
 have e:𝒝 (-(1/6:ℝ))* 𝒝 (1/6)=1:=by
  rw [← 𝒯]; simp
 nlinarith
lemma gE {A x:ℝ} (hA:0 < A) (hx:6* A≤ x) :
  (x+1)^ A≤6/5* x^ A:=by
 have qu:0 < x:=by linarith
 have h1:(x+1)^ A= x^ A*(1+1/ x)^ A:=by
  rw [← 𝓿 qu.le (by positivity)]; congr 1; field_simp
 have h2:(1+1/ x)^ A≤ 𝒝 (1/ x)^ A:=by
  apply 𝒹 (by positivity) _ hA.le
  have:=𝒰 (1/ x); linarith
 have h3:𝒝 (1/ x)^ A≤ 𝒝 (1/6):=by
  rw [← 𝔱,𝒠]
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ qu (by norm_num)]
  linarith
 rw [h1]
 have:=𝒡 qu A
 nlinarith [i8]
lemma iv {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ξ : ZMod (3 ^ n)) {A C : ℝ} (hA : 0 < A)
    (hC:1≤ C) (hQ:∀ j:ℕ,1≤ j→∀ l:ℤ,Qf n ε ξ j l≤ C* mw n j^(-A)) :
    ∀ k : ℕ, ∀ j : ℕ, n / 2 - j = k → ∀ l : ℤ,
      ø n ε ξ j l≤ max (3* C) ((6* A+1)^ A)* mw n j^(-A):=by
  set D:=max (3* C) ((6* A+1)^ A) with hD
  have hD3:3* C≤ D:=Ç _ _
  have hDx:(6* A+1)^ A≤ D:=Æ _ _
  intro k
  induction k with
  | zero =>
    intro j hj l
    have qp:n/2≤ j:=by omega
    rw [aS ε ξ qp l]
    have:mw n j=1:=by
      unfold mw; apply max_eq_right
      have:((n/2:ℕ):ℝ)≤ j:=by exact_mod_cast qp
      linarith
    rw [this,𝖄]; linarith
  | succ k ih =>
    intro j hj l
    have hjN:j < n/2:=by omega
    have hmw:mw n j=((n/2:ℕ):ℝ)- j:=by
      unfold mw; apply max_eq_left
      have:((j+1:ℕ):ℝ)≤((n/2:ℕ):ℝ):=by exact_mod_cast hjN
      push_cast at this; linarith
    have qd:=Α n j
    have qfa:=Α n (j+1)
    by_cases q3:mw n j≤6* A+1
    ·
      have h1:=(ϑ n hε ξ j l).2
      have h2:(mw n j)^ A≤(6* A+1)^ A:=𝒹 qd.le q3 hA.le
      rw [𝒾 qd.le]
      have h3:0 < mw n j^ A:=𝒡 qd A
      rw [le_mul_inv_iff₀ h3]
      nlinarith
    · push_neg at q3
      have qg9 : mw n (j + 1) = mw n j - 1 := by
        have q9:((j+1:ℕ):ℝ) < ((n/2:ℕ):ℝ):=by
          push_cast; rw [hmw] at q3; linarith [hA]
        have qgw:j+2≤ n/2:=by have:=𝖏.mp q9; omega
        have h2:((j+1:ℕ):ℝ)+1≤((n/2:ℕ):ℝ):=by
          have:((j+2:ℕ):ℝ)≤((n/2:ℕ):ℝ):=by exact_mod_cast qgw
          push_cast at this ⊢; linarith
        unfold mw at hmw ⊢
        rw [hmw,max_eq_left (by push_cast at h2 ⊢; linarith)]
        push_cast; ring
      have qpp:=c6 ε ξ hjN l
      set B:=mw n (j+1)^(-A) with hB
      have qx:0 < B:=𝒡 qfa _
      have hih:∀ l',ø n ε ξ (j+1) l'≤ D* B:=fun l'=>ih (j+1) (by omega) l'
      open Classical in
      have qj : ∀ c : ℕ, â c *
          (if c=1∧ ù n ε ξ (j+1) (l+3) then 𝒝 (-ε^3) else 1) *
          ø n ε ξ (j+1) (l+((c+2:ℕ):ℤ)) ≤
          â c*(D* B)-(if c=1 then (1/4)*((D- C)* B) else 0):=by
        intro c
        by_cases hc:c=1
        · subst hc
          have hq:=hQ (j+1) (by omega) (l+3)
          have e : (if 1 = 1 ∧ ù n ε ξ (j + 1) (l + 3) then 𝒝 (-ε ^ 3) else 1) *
              ø n ε ξ (j+1) (l+((1+2:ℕ):ℤ))= Qf n ε ξ (j+1) (l+3):=by
            unfold Qf; push_cast; simp
          rw [È,e]
          simp only [if_true]
          have hp:â 1=1/4:=by unfold â; norm_num
          rw [hp]; nlinarith
        · simp only [hc,false_and,if_false,mul_one,sub_zero]
          exact Á (hih _) (Ō c)
      have hs1:Ò fun c:ℕ=>â c*(D* B):=Κ.mul_right _
      have hs2:Ò fun c:ℕ=>(if c=1 then (1/4)*((D- C)* B) else 0:ℝ) :=
        summable_of_ne_finset_zero (s:={1}) (fun c hc=>by simp at hc; simp [hc])
      have qg : ∑' c : ℕ, (â c * (D * B) -
          (if c=1 then (1/4)*((D- C)* B) else 0))= D* B-(1/4)*((D- C)* B):=by
        rw [hs1.tsum_sub hs2,tsum_mul_right,Ν.tsum_eq,tsum_ite_eq]; ring
      have hsT:Ò fun c:ℕ=>â c *
          (if c=1∧ ù n ε ξ (j+1) (l+3) then 𝒝 (-ε^3) else 1) *
          ø n ε ξ (j+1) (l+((c+2:ℕ):ℤ)):=by
        refine Ò.of_nonneg_of_le (fun c=>?_) (fun c=>?_) Κ
        · have:=(ϑ n hε ξ (j+1) (l+((c+2:ℕ):ℤ))).1
          have:=Ō c
          split_ifs <;> positivity
        · have h1:=(ϑ n hε ξ (j+1) (l+((c+2:ℕ):ℤ)))
          have:=Ō c
          have he:𝒝 (-ε^3)≤1:=by
            rw [𝒵]; have:=Ð hε 3; linarith
          split_ifs
          · nlinarith [𝒞 (-ε^3),mul_le_mul he h1.2 h1.1 Ë]
          · nlinarith
      have qbf:ø n ε ξ j l≤ D* B-(1/4)*((D- C)* B):=by
        rw [qpp,← qg]
        exact hsT.tsum_le_tsum qj (hs1.sub hs2)
      have hx:6* A≤ mw n (j+1):=by rw [qg9]; linarith
      have hr:=gE hA hx
      rw [qg9,sub_add_cancel] at hr
      have hb1:mw n (j+1)^ A > 0:=𝒡 qfa A
      have hb2:mw n j^ A > 0:=𝒡 qd A
      have hBe:B=(mw n (j+1)^ A)⁻¹:=by rw [hB,𝒾 qfa.le]
      rw [qg9] at hBe hb1
      rw [𝒾 qd.le]
      have key:(D* B-1/4*((D- C)* B))* mw n j^ A≤ D:=by
        rw [hBe]
        have : (D * ((mw n j - 1) ^ A)⁻¹ - 1 / 4 * ((D - C) * ((mw n j - 1) ^ A)⁻¹)) *
            mw n j^ A =
            (3/4* D+ C/4)*(mw n j^ A/(mw n j-1)^ A):=by
          field_simp; ring
        rw [this]
        have hq:mw n j^ A/(mw n j-1)^ A≤6/5:=by
          rw [div_le_iff₀ hb1]; linarith
        have:0≤3/4* D+ C/4:=by linarith
        nlinarith
      rw [le_mul_inv_iff₀ hb2]
      nlinarith
lemma fK {ε : ℝ} (qb : 0 < ε) (hε1 : ε ≤ 1 / 100) (h : eF ε) : eC := by
  refine ⟨ε,qb,hε1,fun A hA=>?_⟩
  obtain ⟨C,hC⟩:=h A hA
  set C':=max C 1
  set D:=max (3* C') ((6* A+1)^ A)
  refine ⟨D*4^ A,fun n hn ξ hξ=>?_⟩
  have hQ:∀ j:ℕ,1≤ j→∀ l:ℤ,Qf n ε ξ j l≤ C'* mw n j^(-A):=by
    intro j hj l
    have:=hC n hn ξ hξ j hj l
    have:0≤ mw n j^(-A):=(𝒡 (Α n j) _).le
    have:C≤ C':=Ç _ _
    nlinarith
  have h0:=iv qb.le ξ hA (Æ C 1) hQ (n/2) 0 (by omega) 0
  rw [jW] at h0
  refine h0.trans ?_
  have hD:0≤ D:=Ä (by positivity) (Æ _ _)
  rw [È]
  apply Á _ hD
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hm : (n : ℝ) / 4 ≤ mw n 0 := by
    unfold mw
    simp only [𝓅,sub_zero]
    rcases 𝕖 n 4 with h4 | h4
    · have:(n:ℝ)≤3:=by exact_mod_cast (by omega:n≤3)
      exact Ä (by linarith) (Æ _ _)
    · have:(n:ℝ)/4≤((n/2:ℕ):ℝ):=by
        have h2:n≤4*(n/2):=by omega
        have:(n:ℝ)≤4*((n/2:ℕ):ℝ):=by exact_mod_cast h2
        linarith
      exact Ä this (Ç _ _)
  calc mw n 0 ^ (-A) ≤ ((n : ℝ) / 4) ^ (-A) := 𝒲 (by positivity) hm (by linarith)
    _ = 4 ^ A * (n : ℝ) ^ (-A) := by
        rw [𝔩 hn0.le (by norm_num), 𝒾 hn0.le, 𝒾 (by norm_num:(0:ℝ)≤4),div_inv_eq_mul]
        ring
def Ϲ (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (A:ℝ) (m:ℕ) (K:ℝ):Prop :=
 ∀ j:ℕ,1≤ j→∀ l:ℤ,((n/2:ℕ):ℝ)- m≤ j→ mw n j^ A* Qf n ε ξ j l≤ K
def aH (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→∃ C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m:ℕ,C₀≤ m→ m+1≤ n/2→∀ K:ℝ,Ϲ n ε ξ A m K→ Ϲ n ε ξ A (m+1) K
lemma eQ {ε:ℝ} (hε:0≤ ε) (h:aH ε):eF ε:=by
  intro A hA
  obtain ⟨C₀,hC₀⟩:=h A hA
  set K:ℝ:=max (C₀:ℝ) 1^ A
  refine ⟨K,fun n hn ξ hξ j hj l=>?_⟩
  have base:Ϲ n ε ξ A C₀ K:=by
    intro j hj l hjl
    have h1:mw n j≤ max (C₀:ℝ) 1:=by
      unfold mw; apply max_le_max _ Ü; linarith
    have h2:mw n j^ A≤ K:=𝒹 (Α n j).le h1 hA.le
    obtain ⟨q0,q1⟩:=cB n hε ξ j l
    have:0≤ mw n j^ A:=(𝒡 (Α n j) A).le
    nlinarith
  have step:∀ d:ℕ,Ϲ n ε ξ A (C₀+ d) K:=by
    intro d
    induction d with
    | zero=>simpa using base
    | succ d ih =>
      by_cases hd:C₀+ d+1≤ n/2
      · exact hC₀ n hn ξ hξ (C₀+ d) (by omega) hd K ih
      · intro j' qp l' hjl'
        apply ih j' qp l'
        have:((n/2:ℕ):ℝ)≤(C₀+ d:ℕ):=by exact_mod_cast (by omega:n/2≤ C₀+ d)
        have:(0:ℝ)≤ j':=by positivity
        push_cast at *; linarith
  have qa4:=step (n/2) j hj l (by
    have:(0:ℝ)≤ C₀:=by positivity
    have:(0:ℝ)≤ j:=by positivity
    push_cast; try linarith)
  have hp:0 < mw n j^ A:=𝒡 (Α n j) A
  rw [𝒾 (Α n j).le,← div_eq_mul_inv,le_div_iff₀ hp]
  linarith
lemma Zu {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100)
  (h:aH ε):𝕺 :=
 fC (fK qb hε1 (eQ qb.le h))
lemma Za {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100)
  (h5:Ϭ) (h78:aH ε):ó :=
 Zf h5 (Zu qb hε1 h78)
end À
end Tao_Sec7Q

section Tao_Sec7Black
open Finset
namespace À
lemma dh (t:ℝ) (z:ℤ):nd t ≤ |t- z| := round_le t z
lemma bL (t:ℝ) (m:ℤ):nd (t+ m)= nd t:=by
 unfold nd; rw [round_add_intCast]; push_cast; ring_nf
lemma bR (t:ℝ) (m:ℤ):nd (t- m)= nd t:=by
 have:=bL t (-m); push_cast at this; rwa [← sub_eq_add_neg] at this
lemma jr (t:ℝ):nd t ≤ |t| := by
 have:=round_le t 0; simpa [nd] using this
lemma bU {t:ℝ} (h : |t| ≤ 1/2):nd t = |t| := by
 apply le_antisymm (jr t)
 unfold nd
 by_cases h0:round t=0
 · simp [h0]
 · have hr:(1:ℝ) ≤ |(round t:ℝ)| := by
      have:(1:ℤ) ≤ |round t| := Int.one_le_abs h0
      exact_mod_cast this
   have:=abs_sub_abs_le_abs_sub (round t:ℝ) t
   rw [abs_sub_comm] at this
   linarith
lemma j9 (a b:ℝ):nd (a- b)≤ nd a+ nd b:=by
 have:=dh (a- b) (round a- round b)
 push_cast at this
 calc nd (a- b) ≤ |a- b-(round a- round b)| := this
  _ = |(a- round a)-(b- round b)| := by ring_nf
  _≤ _:=abs_sub _ _
lemma bz (K:ℕ) (t:ℝ):nd (K* t)≤ K* nd t:=by
 have:=dh (K* t) (K* round t)
 push_cast at this
 calc _ ≤ |K* t- K* round t| := this
  _= K* nd t:=by rw [← mul_sub,abs_mul,𝕛]; rfl
lemma gv {K:ℕ} {t:ℝ} (h:K* nd t≤1/2):nd (K* t)= K* nd t:=by
 have e:nd (K* t)= nd (K*(t- round t)):=by
  rw [mul_sub,show (K:ℝ)* round t=((K* round t:ℤ):ℝ) by push_cast; ring,bR]
 rw [e,bU,abs_mul,𝕛]
 · rfl
 · rw [abs_mul,𝕛]; exact h
def tv (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 ((ż n ξ j l).val:ℝ)/3^ n
def nb (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ:=nd (tv n ξ j l)
def ò (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):Prop :=
 1≤ j∧ j≤ n/2∧ nb n ξ j l≤ ε
lemma ϝ {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {j:ℕ} {l:ℤ} :
  ù n ε ξ j l↔1≤ j∧ j≤ n/2∧¬ ò n ε ξ j l:=by
 unfold ù ò ao nb tv
 constructor
 · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,fun h=>by linarith [h.2.2]⟩
 · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,by push_neg at h3; exact h3 h1 h2⟩
lemma cv (n K:ℕ) (y:ZMod (3^ n)) :
  ∃ m:ℤ,((((K:ZMod (3^ n))* y).val:ℝ)/3^ n)= K*((y.val:ℝ)/3^ n)- m:=by
 have e:(K:ZMod (3^ n))* y=((K* y.val:ℕ):ZMod (3^ n)):=by
  push_cast; rw [𝒺]
 refine ⟨((K* y.val/3^ n:ℕ):ℤ),?_⟩
 rw [e,𝓽,Int.cast_natCast]
 have h:=Nat.mod_add_div (K* y.val) (3^ n)
 have hc:(((K* y.val)%3^ n:ℕ):ℝ)+(3:ℝ)^ n*(((K* y.val)/3^ n:ℕ):ℝ) =
      (K:ℝ)* y.val:=by exact_mod_cast h
 generalize (((K* y.val)/3^ n:ℕ):ℝ)= q at hc ⊢
 generalize (((K* y.val)%3^ n:ℕ):ℝ)= r at hc ⊢
 have h3:(3:ℝ)^ n≠0:=by positivity
 field_simp
 linarith
lemma ju (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  ż n ξ (j+ a) (l- b)=((9^ a*2^ b:ℕ):ZMod (3^ n))* ż n ξ j l:=by
 rw [ż,ż,show j+ a-1=(j-1)+ a by omega,Ï,
  show (1-(l- b):ℤ)=(1- l)+(b:ℤ) by ring,zpow_add,Units.val_mul,Ê,
  Units.val_pow_eq_pow_val,cc]
 push_cast; ring
lemma c5 (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  ∃ m:ℤ,tv n ξ (j+ a) (l- b)=((9^ a*2^ b:ℕ):ℝ)* tv n ξ j l- m:=by
 unfold tv; rw [ju n ξ hj]; exact cv _ _ _
lemma el (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  nb n ξ (j+ a) (l- b)= nd (((9^ a*2^ b:ℕ):ℝ)* tv n ξ j l):=by
 obtain ⟨m,hm⟩:=c5 n ξ hj a b l
 rw [nb,hm,bR]
lemma dK (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ) :
  nb n ξ (j+ a) (l- b)≤((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 rw [el n ξ hj]; exact bz _ _
lemma ai (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (a b:ℕ) (l:ℤ)
  (h:((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l≤1/2) :
  nb n ξ (j+ a) (l- b)=((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 rw [el n ξ hj]; exact gv h
lemma ź (n:ℕ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):0≤ nb n ξ j l:=jj _
lemma jl (n:ℕ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:1≤ j) (l:ℤ) :
  nb n ξ j l≤ nb n ξ (j+1) l+4* nb n ξ j (l-1):=by
 obtain ⟨m1,h1⟩:=c5 n ξ hj 1 0 l
 obtain ⟨m2,h2⟩:=c5 n ξ hj 0 1 l
 simp only [add_zero,𝓅,𝕘,sub_zero,pow_zero,pow_one,mul_one,
  one_mul] at h1 h2
 have e:tv n ξ j l= tv n ξ (j+1) l-4* tv n ξ j (l-1)+((m1-4* m2:ℤ):ℝ):=by
  rw [h1,h2]; push_cast; ring
 have h4:nd (4* tv n ξ j (l-1))≤4* nb n ξ j (l-1):=by
  have:=bz 4 (tv n ξ j (l-1)); push_cast at this; exact this
 rw [nb,e,bL]
 exact (j9 _ _).trans (by unfold nb at h4 ⊢; linarith)
lemma bY {n:ℕ} (hn:1≤ n) {ξ:ZMod (3^ n)} (hξ:¬ 3∣ ξ.val) {j:ℕ} (hj:1≤ j)
    (hj2:2* j≤ n+1) (l:ℤ):1/3≤(3:ℝ)^(n+1-2* j)* nb n ξ j l:=by
  set K:=3^(n+1-2* j)
  have qh:=bz K (tv n ξ j l)
  set u:ZMod (3^ n):=ξ*((u2 n^(1- l):(ZMod (3^ n))ˣ):ZMod (3^ n))
  have hu:IsUnit u:=by
    have hξu:IsUnit ξ:=by
      have:=Zg (e:=n) hξ
      rwa [𝒺] at this
    exact hξu.mul (Units.isUnit _)
  have hKy:(K:ZMod (3^ n))* ż n ξ j l=((3^(n-1)* u.val:ℕ):ZMod (3^ n)):=by
    rw [ż]; simp only [K]; push_cast; rw [𝒺]
    have:(3:ZMod (3^ n))^(n+1-2* j)*9^(j-1)=3^(n-1):=by
      rw [show (9:ZMod (3^ n))=3^2 by norm_num,← pow_mul,← Ï]
      congr 1; omega
    linear_combination (ξ*((u2 n^(1- l):(ZMod (3^ n))ˣ):ZMod (3^ n)))* this
  have qb2:((K:ZMod (3^ n))* ż n ξ j l).val=3^(n-1)*(u.val%3):=by
    rw [hKy,𝓽]
    have h33:3^(n-1)*3=3^ n:=by rw [← É]; congr 1; omega
    have:=Nat.mul_mod_mul_left (3^(n-1)) u.val 3
    rw [h33] at this
    exact this
  have hr:u.val%3=1∨ u.val%3=2:=by
    have:=Ze hn hu
    omega
  obtain ⟨m,hm⟩:=cv n K (ż n ξ j l)
  have hnd:nd (K* tv n ξ j l)=1/3:=by
    unfold tv
    rw [← bR _ m,← hm,qb2]
    have h3:(3:ℝ)^ n=3^(n-1)*3:=by rw [← É]; congr 1; omega
    rcases hr with h | h
    · rw [h,h3]
      have:((3^(n-1)*1:ℕ):ℝ)/(3^(n-1)*3)=1/3:=by
        push_cast; field_simp
      rw [this,bU] <;> norm_num [abs_of_pos]
    · rw [h,h3]
      have:((3^(n-1)*2:ℕ):ℝ)/(3^(n-1)*3)=(-(1/3):ℝ)+((1:ℤ):ℝ):=by
        push_cast; field_simp; ring
      rw [this,bL,bU] <;> norm_num [abs_of_neg]
  rw [hnd] at qh
  simp only [K] at qh
  push_cast at qh
  exact qh
lemma gx {n:ℕ} {ξ:ZMod (3^ n)} {ε:ℝ} (hε:0≤ ε) {j:ℕ} (hj:1≤ j)
  {l:ℤ} (hw:nb n ξ j l≤1/100) (hb:nb n ξ (j+1) l≤ ε):nb n ξ j l≤ ε:=by
 have h:=ai n ξ hj 1 0 l (by push_cast; linarith)
 simp only [𝓅,sub_zero] at h
 push_cast at h
 have:=ź n ξ j l
 linarith
lemma gO {n:ℕ} {ξ:ZMod (3^ n)} {ε:ℝ} (hε:0≤ ε) {j:ℕ} (hj:1≤ j)
  {l:ℤ} (hw:nb n ξ j l≤1/100) (hb:nb n ξ j (l-1)≤ ε):nb n ξ j l≤ ε:=by
 have h:=ai n ξ hj 0 1 l (by push_cast; linarith)
 simp only [add_zero,𝕘] at h
 push_cast at h
 have:=ź n ξ j l
 linarith
lemma en {n:ℕ} {ξ:ZMod (3^ n)} {j:ℕ} (hj:1≤ j) {l:ℤ}
  (h1:nb n ξ (j+1) l≤1/100) (h2:nb n ξ j (l-1)≤1/100) :
  nb n ξ j l≤1/100:=by
 have h:=jl n ξ hj l
 have h9:=ai n ξ hj 1 0 l (by push_cast; linarith)
 simp only [𝓅,sub_zero] at h9
 push_cast at h9
 have:=ź n ξ j l
 linarith
lemma j8 {n:ℕ} {ξ:ZMod (3^ n)} {j:ℕ} (hj:1≤ j) {l:ℤ}
  (h1:nb n ξ j l≤1/100) (h2:nb n ξ (j+1) (l-1)≤1/100) :
  nb n ξ (j+1) l≤1/100:=by
 have h9:=dK n ξ hj 1 0 l
 simp only [𝓅,sub_zero] at h9
 push_cast at h9
 have h2':=ai n ξ (show 1≤ j+1 by omega) 0 1 l (by push_cast; linarith)
 simp only [add_zero,𝕘] at h2'
 push_cast at h2'
 have:=ź n ξ (j+1) l
 linarith
end À
end Tao_Sec7Black

section Tao_Sec7Triangle
open Finset
namespace À
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
def Ť (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (c q:ℕ× ℤ):Prop :=
 ∃ a b:ℕ,q=(c.1+ a,c.2- b)∧((9^ a*2^ b:ℕ):ℝ)* nb n ξ c.1 c.2≤ ε
structure ŗ (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (c:ℕ× ℤ) (j0:ℕ):Prop where
 one_le:1≤ c.1
 le_j0:c.1≤ j0
 j0_le:j0≤ n/2
 blk:∀ j,c.1≤ j→ j≤ j0→ ò n ε ξ j c.2
 top:¬ ò n ε ξ j0 (c.2+1)
 left:c.1=1∨¬ ò n ε ξ (c.1-1) c.2
lemma 𝖊 {j j':ℕ} {l l':ℤ} (hj:1≤ j) (a b:ℕ) (h1:j'= j+ a)
  (h2:l'= l- b):nb n ξ j' l'≤((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 subst h1 h2; exact dK n ξ hj a b l
lemma es {j j':ℕ} {l l':ℤ} (hj:1≤ j) (a b:ℕ) (h1:j'= j+ a)
  (h2:l'= l- b) (h:((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l≤1/2) :
  nb n ξ j' l'=((9^ a*2^ b:ℕ):ℝ)* nb n ξ j l:=by
 subst h1 h2; exact ai n ξ hj a b l h
lemma aF {x:ℝ} (hx:1≤ x) {a a' ρ:ℕ} (h:a≤ a'+ ρ) :
  x^ a≤ x^ a'* x^ ρ:=by
 rw [← Ï]; exact pow_le_pow_right₀ hx h
lemma aT {c : ℕ × ℤ} {j0 ρ : ℕ} (hc : ŗ n ε ξ c j0) (hε : 0 < ε)
    (qi:(18:ℝ)^ ρ* ε≤1/100) {q:ℕ× ℤ} (hq1:1≤ q.1) (hqN:q.1≤ n/2)
    (qgv:¬ Ť n ε ξ c q)
    (ql1:∃ q',Ť n ε ξ c q' ∧ |(q.1:ℤ)- q'.1| ≤ ρ ∧ |q.2- q'.2| ≤ ρ) :
    ¬ ò n ε ξ q.1 q.2:=by
  obtain ⟨q',⟨a',b',rfl,hK'⟩,h1,h2⟩:=ql1
  obtain ⟨j,l⟩:=q
  obtain ⟨js,ls⟩:=c
  simp only at h1 h2 hq1 hqN hK' ⊢
  rw [abs_le] at h1 h2
  push_cast at h1 h2
  set ns:=nb n ξ js ls with hns
  have hns0:0≤ ns:=ź _ _ _ _
  have hjs:1≤ js:=hc.one_le
  have h9ρ:(9:ℝ)^ ρ* ε≤1/100:=by
    have:(9:ℝ)^ ρ≤18^ ρ:=pow_le_pow_left₀ (by norm_num) (by norm_num) ρ
    nlinarith
  have h2ρ:(2:ℝ)^ ρ* ε≤1/100:=by
    have:(2:ℝ)^ ρ≤18^ ρ:=pow_le_pow_left₀ (by norm_num) (by norm_num) ρ
    nlinarith
  have hε1:ε≤1/100:=by
    have:(1:ℝ)≤18^ ρ:=Ù (by norm_num)
    nlinarith
  have h9a':(9:ℝ)^ a'* ns≤ ε:=by
    refine Ä ?_ hK'; push_cast
    have:(1:ℝ)≤2^ b':=Ù (by norm_num)
    have:0≤(9:ℝ)^ a'* ns:=by positivity
    nlinarith
  have h2b':(2:ℝ)^ b'* ns≤ ε:=by
    refine Ä ?_ hK'; push_cast
    have:(1:ℝ)≤9^ a':=Ù (by norm_num)
    have:0≤(2:ℝ)^ b'* ns:=by positivity
    nlinarith
  have qgr:∀ j',js≤ j'→ j'≤ j0→ nb n ξ j' ls≤ ε:=fun j' h h'=>(hc.blk j' h h').2.2
  rcases lt_or_ge j js with hjl | hjg
  ·
    rintro ⟨-, -,hB⟩
    have qln:¬ ò n ε ξ (js-1) ls:=hc.left.resolve_left (by simp only; omega)
    have qa4:nb n ξ (js-1) ls≤1/100→ False:=by
      intro hw
      apply qln
      refine ⟨by omega,by have:=hc.le_j0; have:=hc.j0_le; simp only at *; omega,?_⟩
      refine gx hε.le (j:=js-1) (by omega) hw ?_
      rw [show js-1+1= js by omega]
      exact qgr js Ü hc.le_j0
    have hcρ:js-1- j≤ ρ:=by omega
    have h9c:(9:ℝ)^(js-1- j)≤9^ ρ:=pow_le_pow_right₀ (by norm_num) hcρ
    rcases le_or_gt ls l with hl | hl
    · obtain ⟨d,hd⟩:=𝓧 (show 0≤ l- ls by omega)
      have hdρ:d≤ ρ:=by omega
      apply qa4
      have:=𝖊 (ξ:=ξ) (j:=j) (l:=l) (j':=js-1) (l':=ls) hq1 (js-1- j) d
        (by omega) (by omega)
      have h2d:(2:ℝ)^ d≤2^ ρ:=pow_le_pow_right₀ (by norm_num) hdρ
      have qx:=ź n ξ j l
      push_cast at this
      calc nb n ξ (js-1) ls≤9^(js-1- j)*2^ d* nb n ξ j l:=this
        _≤9^ ρ*2^ ρ* ε:=by gcongr
        _=18^ ρ* ε:=by rw [← mul_pow]; norm_num
        _≤1/100:=qi
    · obtain ⟨e,he⟩:=𝓧 (show 0≤ ls- l by omega)
      have heρ:e≤ b'+ ρ:=by omega
      have hA : nb n ξ (js - 1) l ≤ 1 / 100 := by
        have:=𝖊 (ξ:=ξ) (j:=j) (l:=l) (j':=js-1) (l':=l) hq1 (js-1- j) 0
          (by omega) (by simp)
        have qx:=ź n ξ j l
        push_cast at this
        calc nb n ξ (js-1) l≤9^(js-1- j)*1* nb n ξ j l:=this
          _≤9^ ρ*1* ε:=by gcongr
          _≤1/100:=by linarith
      have qgo : ∀ i : ℕ, i ≤ e → nb n ξ (js - 1) (l + i) ≤ 1 / 100 := by
        intro i
        induction i with
        | zero=>intro _; simpa using hA
        | succ i ih =>
          intro hi
          have qbb:=en (ξ:=ξ) (j:=js-1) (l:=l+(i+1:ℕ)) (by omega) ?_ ?_
          · exact qbb
          · rw [show js - 1 + 1 = js by omega]
            have:=𝖊 (ξ:=ξ) (j:=js) (l:=ls) (j':=js) (l':=l+(i+1:ℕ)) hjs 0
              (e- i-1) (by simp) (by push_cast; omega)
            push_cast at this
            have h2e:(2:ℝ)^(e- i-1)≤2^ b'*2^ ρ:=aF (by norm_num)
              (by omega)
            calc _≤1*2^(e- i-1)* ns:=this
              _≤1*(2^ b'*2^ ρ)* ns:=by gcongr
              _=2^ ρ*(2^ b'* ns):=by ring
              _≤2^ ρ* ε:=by gcongr
              _≤1/100:=h2ρ
          · rw [show l+((i+1:ℕ):ℤ)-1= l+(i:ℕ) by push_cast; ring]
            exact ih (by omega)
      apply qa4
      have:=qgo e Ü
      rwa [show l+(e:ℤ)= ls by omega] at this
  · rcases le_or_gt l ls with hl | hl
    ·
      obtain ⟨a,rfl⟩:∃ a:ℕ,j= js+ a:=⟨j- js,by omega⟩
      obtain ⟨b,hb⟩:=𝓧 (show 0≤ ls- l by omega)
      have hb':l= ls- b:=by omega
      subst hb'
      have hK:¬ ((9^ a*2^ b:ℕ):ℝ)* ns≤ ε:=fun h=>qgv ⟨a,b,rfl,h⟩
      have qh : ((9 ^ a * 2 ^ b : ℕ) : ℝ) ≤ ((9 ^ a' * 2 ^ b' : ℕ) : ℝ) * 18 ^ ρ := by
        push_cast
        have ha:=aF (x:=9) (by norm_num) (show a≤ a'+ ρ by omega)
        have hb2:=aF (x:=2) (by norm_num) (show b≤ b'+ ρ by omega)
        calc (9 : ℝ) ^ a * 2 ^ b ≤ (9 ^ a' * 9 ^ ρ) * (2 ^ b' * 2 ^ ρ) := by gcongr
          _ = 9 ^ a' * 2 ^ b' * 18 ^ ρ := by
            rw [show (18:ℝ)=9*2 by norm_num,mul_pow]; ring
      have q3 : ((9 ^ a * 2 ^ b : ℕ) : ℝ) * ns ≤ 1 / 100 := by
        calc _≤((9^ a'*2^ b':ℕ):ℝ)*18^ ρ* ns:=by gcongr
          _=18^ ρ*(((9^ a'*2^ b':ℕ):ℝ)* ns):=by ring
          _≤18^ ρ* ε:=by gcongr
          _≤1/100:=qi
      rintro ⟨-, -,hB⟩
      rw [es (j:=js) (l:=ls) hjs a b rfl rfl (by linarith)] at hB
      exact hK hB
    ·
      obtain ⟨a,rfl⟩:∃ a:ℕ,j= js+ a:=⟨j- js,by omega⟩
      obtain ⟨d,hd⟩:=𝓧 (show 0≤ l- ls-1 by omega)
      have hd':l= ls+1+ d:=by omega
      subst hd'
      rintro ⟨-, -,hB⟩
      have hdρ:d≤ ρ:=by omega
      have haa:a≤ a'+ ρ:=by omega
      have hW : nb n ξ (js + a) (ls + 1) ≤ 1 / 100 := by
        have:=𝖊 (ξ:=ξ) (j:=js+ a) (l:=ls+1+ d) (j':=js+ a) (l':=ls+1)
          (by omega) 0 d (by simp) (by ring)
        push_cast at this
        have h2d:(2:ℝ)^ d≤2^ ρ:=pow_le_pow_right₀ (by norm_num) hdρ
        have:=ź n ξ (js+ a) (ls+1+ d)
        calc _≤1*2^ d* nb n ξ (js+ a) (ls+1+ d):=by assumption
          _≤1*2^ ρ* ε:=by gcongr
          _≤1/100:=by linarith
      have qha : ∀ j', js ≤ j' → j' < js + a → nb n ξ j' ls ≤ 1 / 100 := by
        intro j' h h'
        have:=𝖊 (ξ:=ξ) (j:=js) (l:=ls) (j':=j') (l':=ls) hjs (j'- js) 0
          (by omega) (by simp)
        push_cast at this
        have h9:(9:ℝ)^(j'- js)≤9^ a'*9^ ρ:=aF (by norm_num) (by omega)
        calc _≤9^(j'- js)*1* ns:=this
          _≤(9^ a'*9^ ρ)*1* ns:=by gcongr
          _=9^ ρ*(9^ a'* ns):=by ring
          _≤9^ ρ* ε:=by gcongr
          _≤1/100:=h9ρ
      have qob : nb n ξ j0 (ls + 1) ≤ 1 / 100 := by
        rcases le_or_gt j0 (js+ a) with hj0 | hj0
        · have qk8:∀ i:ℕ,i≤ js+ a- j0→ nb n ξ (js+ a- i) (ls+1)≤1/100:=by
            intro i
            induction i with
            | zero=>intro _; simpa using hW
            | succ i ih =>
              intro hi
              have hj1:1≤ js+ a-(i+1):=by have:=hc.le_j0; simp only at this; omega
              refine en (ξ:=ξ) hj1 ?_ ?_
              · rw [show js+ a-(i+1)+1= js+ a- i by omega]; exact ih (by omega)
              · rw [show ls+1-1= ls by ring]
                exact qha _ (by have:=hc.le_j0; simp only at this; omega) (by omega)
          have:=qk8 (js+ a- j0) Ü
          rwa [show js+ a-(js+ a- j0)= j0 by omega] at this
        · have hup : ∀ i : ℕ, i ≤ j0 - (js + a) → nb n ξ (js + a + i) (ls + 1) ≤ 1 / 100 := by
            intro i
            induction i with
            | zero=>intro _; simpa using hW
            | succ i ih =>
              intro hi
              have := j8 (ξ := ξ) (j := js + a + i) (l := ls + 1) (by omega) (ih (by omega))
                (by
                  rw [show ls+1-1= ls by ring]
                  exact Ä (qgr _ (by omega) (by omega)) hε1)
              rwa [show js+ a+ i+1= js+ a+(i+1) by omega] at this
          have:=hup (j0-(js+ a)) Ü
          rwa [show js+ a+(j0-(js+ a))= j0 by omega] at this
      apply hc.top
      have hj0:1≤ j0:=Ä hjs hc.le_j0
      refine ⟨hj0,hc.j0_le,?_⟩
      refine gO hε.le hj0 qob ?_
      rw [show ls+1-1= ls by ring]
      exact qgr j0 hc.le_j0 Ü
end
section construction
variable (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n))
open Classical in
def ű (j:ℕ) (l:ℤ):ℕ :=
 if h:∃ k:ℕ,¬ ò n ε ξ j (l+ k+1) then 𝓻 h else 0
def ϐ (j:ℕ) (l:ℤ):ℤ:=l+ ű n ε ξ j l
open Classical in
def ώ (j:ℕ) (l:ℤ):ℕ :=
 if h:∃ k:ℕ,k+1= j∨¬ ò n ε ξ (j- k-1) l then 𝓻 h else 0
def ì (p:ℕ× ℤ):ℕ× ℤ :=
 (p.1- ώ n ε ξ p.1 (ϐ n ε ξ p.1 p.2),ϐ n ε ξ p.1 p.2)
def ů (p:ℕ× ℤ):ℝ := 𝒜 (ε/ nb n ξ (ì n ε ξ p).1 (ì n ε ξ p).2)
def ar (c:ℕ× ℤ) (s:ℝ):Set (ℕ× ℤ) :=
 {q | c.1≤ q.1∧ q.2≤ c.2 ∧
    ((q.1:ℝ)- c.1)* 𝒜 9+((c.2:ℝ)- q.2)* 𝒜 2≤ s}
def ő (p:ℕ× ℤ):Set (ℕ× ℤ):=ar (ì n ε ξ p) (ů n ε ξ p)
end construction
section props
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
lemma fB (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:ε≤1/4)
    {j:ℕ} (hj:1≤ j) (hj2:2* j≤ n+1) (l:ℤ) :
    ∃ k:ℕ,¬ ò n ε ξ j (l+ k+1):=by
  by_contra H
  push_neg at H
  have hH:∀ k:ℕ,nb n ξ j (l+ k+1)≤ ε:=fun k=>(H k).2.2
  have ql2:∀ k:ℕ,(2:ℝ)^ k* nb n ξ j (l+ k+1)≤ ε:=by
    intro k
    induction k with
    | zero=>simpa using hH 0
    | succ k ih =>
      have e:=es (ξ:=ξ) (j:=j) (l:=l+((k+1:ℕ):ℤ)+1) (j':=j)
        (l':=l+ k+1) hj 0 1 (by simp) (by push_cast; ring) (by
          have:=hH (k+1); push_cast at this ⊢; linarith)
      have e':nb n ξ j (l+((k+1:ℕ):ℤ)+1)*2= nb n ξ j (l+ k+1):=by
        rw [e]; push_cast; ring
      calc (2:ℝ)^(k+1)* nb n ξ j (l+((k+1:ℕ):ℤ)+1) =
          2^ k*(nb n ξ j (l+((k+1:ℕ):ℤ)+1)*2):=by ring
        _=2^ k* nb n ξ j (l+ k+1):=by rw [e']
        _≤ ε:=ih
  set M:=n+1-2* j
  have hs:=bY hn hξ hj hj2 (l+(2*(M+1):ℕ)+1)
  have hk:=ql2 (2*(M+1))
  have h4:(2:ℝ)^(2*(M+1))=4^ M*4:=by
    rw [pow_mul,É]; norm_num
  have h34:(3:ℝ)^ M≤4^ M:=pow_le_pow_left₀ (by norm_num) (by norm_num) M
  rw [h4] at hk
  have hnb:=ź n ξ j (l+(2*(M+1):ℕ)+1)
  have h4M:(0:ℝ) < 4^ M:=by positivity
  have:(3:ℝ)^ M* nb n ξ j (l+(2*(M+1):ℕ)+1)≤1/16:=by
    have h1:(3:ℝ)^ M* nb n ξ j (l+(2*(M+1):ℕ)+1) ≤
        4^ M* nb n ξ j (l+(2*(M+1):ℕ)+1):=by gcongr
    nlinarith
  linarith
lemma ka (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {j:ℕ} (hj:1≤ j) (hj2:2* j≤ n+1)
  (l:ℤ):0 < nb n ξ j l:=by
 have:=bY hn hξ hj hj2 l
 rcases (ź n ξ j l).lt_or_eq with h | h
 · exact h
 · rw [← h] at this; norm_num at this
open Classical in
lemma av (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:ε≤1/4)
   {p:ℕ× ℤ} (hp:ò n ε ξ p.1 p.2) :
   ŗ n ε ξ (ì n ε ξ p) p.1 ∧
   (∀ i≤ ű n ε ξ p.1 p.2,ò n ε ξ p.1 (p.2+ i)) ∧
   (ì n ε ξ p).1+ ώ n ε ξ p.1 (ϐ n ε ξ p.1 p.2)= p.1:=by
 obtain ⟨j0,l0⟩:=p
 obtain ⟨hj1,hjN,hnb⟩:=hp
 simp only at hj1 hjN hnb ⊢
 have qo:=fB hn hξ qb hε hj1 (by omega) l0 (ξ:=ξ)
 have qoe:ű n ε ξ j0 l0= 𝓻 qo:=by rw [ű,dif_pos qo]
 have U1:∀ i≤ ű n ε ξ j0 l0,ò n ε ξ j0 (l0+ i):=by
   intro i hi
   rcases i with _ | i
   · simp only [𝓅,add_zero]; exact ⟨hj1,hjN,hnb⟩
   · have:=𝔋 qo (show i < 𝓻 qo by omega)
     push_neg at this
     simpa [add_assoc] using this
 have U2:¬ ò n ε ξ j0 (ϐ n ε ξ j0 l0+1):=by
   rw [ϐ,qoe]; exact 𝔁 qo
 set ls:=ϐ n ε ξ j0 l0
 have qbp:∃ k:ℕ,k+1= j0∨¬ ò n ε ξ (j0- k-1) ls:=⟨j0-1,Or.inl (by omega)⟩
 have hkL:ώ n ε ξ j0 ls= 𝓻 qbp:=by rw [ώ,dif_pos qbp]
 have hkLle:ώ n ε ξ j0 ls≤ j0-1:=by
   rw [hkL]; exact 𝕄 qbp (Or.inl (by omega))
 have L1:∀ i≤ ώ n ε ξ j0 ls,ò n ε ξ (j0- i) ls:=by
   intro i hi
   rcases i with _ | i
   · have:=U1 (ű n ε ξ j0 l0) Ü; simpa [ls,ϐ] using this
   · have:=𝔋 qbp (show i < 𝓻 qbp by omega)
     push_neg at this
     rw [show j0-(i+1)= j0- i-1 by omega]; exact this.2
 have L2:=𝔁 qbp
 rw [← hkL] at L2
 have qcg:(ì n ε ξ (j0,l0)).1= j0- ώ n ε ξ j0 ls:=rfl
 have qe1:(ì n ε ξ (j0,l0)).2= ls:=rfl
 refine ⟨⟨?_,?_,hjN,?_,?_,?_⟩,U1,?_⟩
 · rw [qcg]; omega
 · rw [qcg]; omega
 · intro j h h'
   rw [qcg] at h
   rw [qe1]
   have:=L1 (j0- j) (by omega)
   rwa [show j0-(j0- j)= j by omega] at this
 · rw [qe1]; exact U2
 · rw [qcg,qe1]
   rcases L2 with h | h
   · left; omega
   · right; exact h
 · rw [qcg]; omega
lemma an (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε)
  (qi:(18:ℝ)^ ρ* ε≤1/100) {c:ℕ× ℤ} {j0:ℕ} (hc:ŗ n ε ξ c j0)
  {q:ℕ× ℤ} (hq:Ť n ε ξ c q):ò n ε ξ q.1 q.2∧2* q.1+2* ρ≤ n:=by
 obtain ⟨a,b,rfl,hK⟩:=hq
 have q4:=hc.one_le
 have hcN:c.1≤ n/2:=Ä hc.le_j0 hc.j0_le
 have hs:=bY hn hξ q4 (show 2* c.1≤ n+1 by omega) c.2
 set ns:=nb n ξ c.1 c.2
 have hns:=ź n ξ c.1 c.2
 have h9a:(9:ℝ)^ a* ns≤ ε:=by
  refine Ä ?_ hK; push_cast
  have:(1:ℝ)≤2^ b:=Ù (by norm_num)
  have:0≤(9:ℝ)^ a* ns:=by positivity
  nlinarith
 have h9ρ:(9:ℝ)^ ρ* ε≤1/100:=by
  have:(9:ℝ)^ ρ≤18^ ρ:=pow_le_pow_left₀ (by norm_num) (by norm_num) ρ
  nlinarith
 set M:=n+1-2* c.1
 have qb9:2*(a+ ρ) < M:=by
  have hM:(0:ℝ) < 3^ M:=by positivity
  have h1:(9:ℝ)^ a≤3*3^ M* ε:=by
      have:(9:ℝ)^ a*(1/3)≤9^ a*(3^ M* ns):=by gcongr
      nlinarith [pow_pos (show (0:ℝ) < 9 by norm_num) a]
  have h2:(3:ℝ)^(2*(a+ ρ)) < 3^ M:=by
      rw [pow_mul,show (3:ℝ)^2=9 by norm_num,Ï]
      have:(9:ℝ)^ a*9^ ρ≤3*3^ M* ε*9^ ρ:=by gcongr
      nlinarith
  exact (pow_lt_pow_iff_right₀ (by norm_num:(1:ℝ) < 3)).mp h2
 refine ⟨⟨by simp only; omega,by simp only; omega,?_⟩,by simp only; omega⟩
 simp only
 exact Ä (𝖊 q4 a b rfl rfl) hK
lemma cX {ρ:ℕ} (qb:0 < ε) (qi:(18:ℝ)^ ρ* ε≤1/100)
  {c:ℕ× ℤ} {j0:ℕ} (hc:ŗ n ε ξ c j0) {q q':ℕ× ℤ} (hq:ò n ε ξ q.1 q.2)
  (hq':Ť n ε ξ c q') (h1 : |(q.1:ℤ)- q'.1| ≤ ρ) (h2 : |q.2- q'.2| ≤ ρ) :
  Ť n ε ξ c q:=by
 by_contra qgv
 exact aT hc qb qi hq.1 hq.2.1 qgv ⟨q',hq',h1,h2⟩ hq
lemma iW {c:ℕ× ℤ} {j0:ℕ} (hc:ŗ n ε ξ c j0):Ť n ε ξ c c :=
 ⟨0,0,by simp,by simpa using (hc.blk c.1 Ü hc.le_j0).2.2⟩
lemma bZ {c:ℕ× ℤ} {a b a' b':ℕ} (h:Ť n ε ξ c (c.1+ a,c.2- b)) (ha:a'≤ a)
  (hb:b'≤ b):Ť n ε ξ c (c.1+ a',c.2- b'):=by
 obtain ⟨a₁,b₁,he,hK⟩:=h
 simp only [Prod.mk.injEq] at he
 obtain ⟨h1,h2⟩:=he
 have ha1:a₁= a:=by omega
 have hb1:b₁= b:=by omega
 subst ha1 hb1
 refine ⟨a',b',rfl,Ä ?_ hK⟩
 have:=ź n ξ c.1 c.2
 push_cast
 gcongr <;> norm_num
lemma aC (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε)
    (hρ:1≤ ρ) (qi:(18:ℝ)^ ρ* ε≤1/100) {p:ℕ× ℤ} (hp:ò n ε ξ p.1 p.2) :
    Ť n ε ξ (ì n ε ξ p) p:=by
  have hε:ε≤1/4:=by
    have:(1:ℝ)≤18^ ρ:=Ù (by norm_num)
    nlinarith
  obtain ⟨hc,U1,qg⟩:=av hn hξ qb hε hp
  set c:=ì n ε ξ p
  set kL:=ώ n ε ξ p.1 (ϐ n ε ξ p.1 p.2)
  have hc2:c.2= p.2+ ű n ε ξ p.1 p.2:=rfl
  have qha:∀ i≤ kL,Ť n ε ξ c (c.1+ i,c.2):=by
    intro i
    induction i with
    | zero=>intro _; simpa using iW hc
    | succ i ih =>
      intro hi
      refine cX qb qi hc (q':=(c.1+ i,c.2)) ?_ (ih (by omega)) ?_ ?_
      · exact hc.blk _ (by simp only; omega) (by simp only; omega)
      · simp only; push_cast; rw [abs_le]; constructor <;> push_cast <;> omega
      · simp
  have qgo:∀ i≤ ű n ε ξ p.1 p.2,Ť n ε ξ c (p.1,c.2- i):=by
    intro i
    induction i with
    | zero=>intro _; have:=qha kL Ü; rw [qg] at this; simpa using this
    | succ i ih =>
      intro hi
      refine cX qb qi hc (q':=(p.1,c.2- i)) ?_ (ih (by omega)) ?_ ?_
      · have:=U1 (ű n ε ξ p.1 p.2-(i+1)) (by omega)
        simp only
        rwa [show p.2+((ű n ε ξ p.1 p.2-(i+1):ℕ):ℤ)= c.2-((i+1:ℕ):ℤ) by
         rw [hc2]; omega] at this
      · simp
      · simp only; push_cast; rw [abs_le]; constructor <;> linarith
  have:=qgo (ű n ε ξ p.1 p.2) Ü
  rwa [hc2,show p.2+(ű n ε ξ p.1 p.2:ℤ)- ű n ε ξ p.1 p.2= p.2 by ring] at this
open Classical in
lemma fg (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε)
  (hρ:1≤ ρ) (qi:(18:ℝ)^ ρ* ε≤1/100) {p:ℕ× ℤ} (hp:ò n ε ξ p.1 p.2)
  {q:ℕ× ℤ} (hq:Ť n ε ξ (ì n ε ξ p) q) :
  ì n ε ξ q= ì n ε ξ p:=by
 have hε:ε≤1/4:=by
  have:(1:ℝ)≤18^ ρ:=Ù (by norm_num)
  nlinarith
 obtain ⟨hc, -, -⟩:=av hn hξ qb hε hp
 set c:=ì n ε ξ p with qc9
 have hqB:=(an hn hξ qb qi hc hq).1
 obtain ⟨a,b,rfl,hK⟩:=hq
 have qg4:Ť n ε ξ c (c.1+ a,c.2- b):=⟨a,b,rfl,hK⟩
 have hin:Ť n ε ξ c (c.1+ a,c.2):=by
  simpa using bZ qg4 Ü (𝓲 b)
 have qed:¬ ò n ε ξ (c.1+ a) (c.2+1):=by
  refine aT hc qb qi (q:=(c.1+ a,c.2+1)) hqB.1 hqB.2.1 ?_
    ⟨(c.1+ a,c.2),hin,by simp,by simp; exact_mod_cast hρ⟩
  rintro ⟨a₁,b₁,he, -⟩
  simp only [Prod.mk.injEq] at he; omega
 have qop:∃ k:ℕ,¬ ò n ε ξ (c.1+ a) (c.2- b+ k+1) :=
  ⟨b,by rw [show c.2-(b:ℤ)+ b+1= c.2+1 by ring]; exact qed⟩
 have hkU:ű n ε ξ (c.1+ a) (c.2- b)= b:=by
  rw [ű,dif_pos qop,𝕿]
  refine ⟨?_,fun k hk=>?_⟩
  · rw [show c.2-(b:ℤ)+ b+1= c.2+1 by ring]; exact qed
  · push_neg
    have:=(an hn hξ qb qi hc (bZ qg4 Ü (show b- k-1≤ b by omega))).1
    rwa [show c.2-((b- k-1:ℕ):ℤ)= c.2- b+ k+1 by omega] at this
 have hlU:ϐ n ε ξ (c.1+ a) (c.2- b)= c.2:=by rw [ϐ,hkU]; ring
 have qbp:∃ k:ℕ,k+1= c.1+ a∨¬ ò n ε ξ (c.1+ a- k-1) c.2 :=
  ⟨c.1+ a-1,Or.inl (by have:=hc.one_le; omega)⟩
 have hkL:ώ n ε ξ (c.1+ a) c.2= a:=by
  rw [ώ,dif_pos qbp,𝕿]
  refine ⟨?_,fun k hk=>?_⟩
  · rcases hc.left with h | h
    · left; omega
    · right; rwa [show c.1+ a- a-1= c.1-1 by omega]
  · push_neg
    refine ⟨by have:=hc.one_le; omega,?_⟩
    have:=(an hn hξ qb qi hc (bZ qg4 (show a- k-1≤ a by omega)
        (𝓲 b))).1
    simp only [𝓅,sub_zero] at this
    rwa [show c.1+(a- k-1)= c.1+ a- k-1 by omega] at this
 simp only [ì] at hlU hkL ⊢
 rw [hlU,hkL]
 simp only [𝔭]
lemma i0 {c:ℕ× ℤ} (qb:0 < ε) (hns:0 < nb n ξ c.1 c.2) (q:ℕ× ℤ) :
   q∈ ar c (𝒜 (ε/ nb n ξ c.1 c.2))↔ Ť n ε ξ c q:=by
 set ns:=nb n ξ c.1 c.2
 have key:∀ a b:ℕ,((a:ℝ)* 𝒜 9+(b:ℝ)* 𝒜 2≤ 𝒜 (ε/ ns) ↔
      ((9^ a*2^ b:ℕ):ℝ)* ns≤ ε):=by
   intro a b
   rw [← 𝒸,← 𝒸,← 𝓊 (by positivity) (by positivity), 𝓖 (by positivity) (by positivity),le_div_iff₀ hns]
   push_cast; rfl
 constructor
 · rintro ⟨h1,h2,h3⟩
   obtain ⟨a,ha⟩:∃ a:ℕ,q.1= c.1+ a:=⟨q.1- c.1,by omega⟩
   obtain ⟨b,hb⟩:=𝓧 (show 0≤ c.2- q.2 by omega)
   refine ⟨a,b,Prod.ext ha (by simp only; omega),(key a b).mp ?_⟩
   have e1:(q.1:ℝ)- c.1= a:=by rw [ha]; push_cast; ring
   have e2:(c.2:ℝ)- q.2= b:=by exact_mod_cast hb
   rwa [e1,e2] at h3
 · rintro ⟨a,b,rfl,hK⟩
   refine ⟨by simp,by simp,?_⟩
   simp only
   have e1:((c.1+ a:ℕ):ℝ)- c.1= a:=by push_cast; ring
   have e2:(c.2:ℝ)-((c.2- b:ℤ):ℝ)= b:=by push_cast; ring
   rw [e1,e2]; exact (key a b).mpr hK
lemma ΢ (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε) (hρ:1≤ ρ)
   (qi:(18:ℝ)^ ρ* ε≤1/100) (p:ℕ× ℤ) (hp:ò n ε ξ p.1 p.2) :
   p∈ ő n ε ξ p∧0≤ ů n ε ξ p ∧
   (∀ q∈ ő n ε ξ p,ò n ε ξ q.1 q.2∧2* q.1+2* ρ≤ n ∧
    ő n ε ξ q= ő n ε ξ p) ∧
   (∀ q:ℕ× ℤ,q∉ ő n ε ξ p→1≤ q.1→ q.1≤ n/2 →
    (∃ q'∈ ő n ε ξ p,|(q.1:ℤ)- q'.1| ≤ ρ ∧ |q.2- q'.2| ≤ ρ) →
    ù n ε ξ q.1 q.2):=by
 have hε:ε≤1/4:=by
   have:(1:ℝ)≤18^ ρ:=Ù (by norm_num)
   nlinarith
 obtain ⟨hc, -, -⟩:=av hn hξ qb hε hp
 set c:=ì n ε ξ p with qc9
 have hns:0 < nb n ξ c.1 c.2 :=
   ka hn hξ hc.one_le (by have:=hc.le_j0; have:=hc.j0_le; omega) c.2
 have qak:∀ q,q∈ ő n ε ξ p↔ Ť n ε ξ c q:=fun q=>i0 qb hns q
 refine ⟨(qak p).mpr (aC hn hξ qb hρ qi hp),?_,?_,?_⟩
 · unfold ů
   apply 𝓋
   rw [le_div_iff₀ hns,one_mul]
   exact (hc.blk c.1 Ü hc.le_j0).2.2
 · intro q hq
   rw [qak] at hq
   obtain ⟨hqB,hqS⟩:=an hn hξ qb qi hc hq
   refine ⟨hqB,hqS,?_⟩
   have:=fg hn hξ qb hρ qi hp hq
   unfold ő ů
   rw [this]
 · intro q hq hq1 hqN ⟨q',hq',h1,h2⟩
   rw [qak] at hq hq'
   rw [ϝ]
   exact ⟨hq1,hqN,aT hc qb qi hq1 hqN hq ⟨q',hq',h1,h2⟩⟩
lemma cJ (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {ρ:ℕ} (qb:0 < ε) (hρ:1≤ ρ)
  (qi:(18:ℝ)^ ρ* ε≤1/100) {p p':ℕ× ℤ} (hp:ò n ε ξ p.1 p.2)
  (hp':ò n ε ξ p'.1 p'.2) {x:ℕ× ℤ} (hx:x∈ ő n ε ξ p) (hx':x∈ ő n ε ξ p') :
  ő n ε ξ p= ő n ε ξ p':=by
 rw [← ((΢ hn hξ qb hρ qi p hp).2.2.1 x hx).2.2,
  ((΢ hn hξ qb hρ qi p' hp').2.2.1 x hx').2.2]
end props
end À
end Tao_Sec7Triangle

section Tao_LocalBound
open Finset
namespace À
end À
end Tao_LocalBound

section Tao_Sec7Mono
open Finset Filter Topology
namespace À
def g4 (i:ℕ):ℝ:=1/4*(3/4)^ i
lemma ť (i:ℕ):0≤ g4 i:=by unfold g4; positivity
lemma ϡ:HasSum g4 1:=by
 have h:=(hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)≤3/4)
  (by norm_num:(3/4:ℝ) < 1)).mul_left (1/4)
 rw [show (1:ℝ)=1/4*(1-3/4)⁻¹ by norm_num]; exact h
lemma 𝒮 {f:ℕ→ ℝ} {B:ℝ} (qy:∀ i,0≤ f i) (hfB:∀ i,f i≤ B) :
  Ò fun i=>g4 i* f i :=
 Ò.of_nonneg_of_le (fun i=>Ã (ť i) (qy i))
  (fun i=>Á (hfB i) (ť i)) (ϡ.summable.mul_right B)
lemma c4 {n:ℕ} (ε:ℝ) (ξ:ZMod (3^ n)) {j:ℕ} (hj:n/2 < j) (l:ℤ) :
  Qf n ε ξ j l=1:=by
 have hw:¬ ù n ε ξ j l:=fun h=>by have:=h.2.1; omega
 simp [Qf,hw,aS ε ξ hj.le l]
lemma i6 {f:ℕ→ ℝ} {B:ℝ} (qy:∀ i,0≤ f i) (hfB:∀ i,f i≤ B) (j:ℕ) :
   ∑' i,g4 i* f (j+ i+1) =
      1/4* f (j+1)+3/4*∑' i,g4 i* f (j+1+ i+1):=by
 have hs:=𝒮 (fun i=>qy (j+ i+1)) (fun i=>hfB (j+ i+1))
 rw [hs.tsum_eq_zero_add,← tsum_mul_left]
 congr 1
 · simp [g4]
 · congr 1; funext i; unfold g4
   rw [show j+(i+1)+1= j+1+ i+1 by ring]; ring
lemma dw {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {f:ℕ→ ℝ} {B:ℝ}
    (qy:∀ i,0≤ f i) (hfB:∀ i,f i≤ B) (j:ℕ)
    (hQ:∀ j',j < j'→∀ l',Qf n ε ξ j' l'≤ f j') :
    ∀ l,ø n ε ξ j l≤∑' i,g4 i* f (j+ i+1):=by
  set F:ℕ→ ℝ:=fun j'=>∑' i,g4 i* f (j'+ i+1) with hF
  suffices H:∀ d j',j≤ j'→ n/2- j'= d→∀ l,ø n ε ξ j' l≤ F j' from
    fun l=>H _ j Ü rfl l
  intro d
  induction d with
  | zero =>
    intro j' qp hd l
    rw [aS ε ξ (by omega) l]
    have hs:=𝒮 (fun i=>qy (j'+ i+1)) (fun i=>hfB (j'+ i+1))
    calc (1 : ℝ) = ∑' i, g4 i * 1 := by simp [ϡ.tsum_eq]
      _ ≤ F j' := by
        apply (ϡ.summable.mul_right 1).tsum_le_tsum _ hs
        intro i
        apply Á _ (ť i)
        have:=hQ (j'+ i+1) (by omega) l
        rwa [c4 ε ξ (by omega)] at this
  | succ d ih =>
    intro j' qp hd l
    have hjN:j' < n/2:=by omega
    have hF1:∀ l',ø n ε ξ (j'+1) l'≤ F (j'+1):=fun l'=>ih _ (by omega) (by omega) l'
    have hFn:0≤ F (j'+1) :=
      Ú fun i=>Ã (ť i) (qy _)
    rw [c6 ε ξ hjN l]
    open Classical in
    have qj : ∀ c : ℕ, â c *
        (if c=1∧ ù n ε ξ (j'+1) (l+3) then 𝒝 (-ε^3) else 1) *
        ø n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)) ≤
        â c* F (j'+1)-(if c=1 then 1/4*(F (j'+1)- f (j'+1)) else 0):=by
      intro c
      by_cases hc:c=1
      · subst hc
        have hq:=hQ (j'+1) (by omega) (l+3)
        have e : (if 1 = 1 ∧ ù n ε ξ (j' + 1) (l + 3) then 𝒝 (-ε ^ 3) else 1) *
            ø n ε ξ (j'+1) (l+((1+2:ℕ):ℤ))= Qf n ε ξ (j'+1) (l+3):=by
          unfold Qf; push_cast; simp
        rw [È,e]
        simp only [if_true]
        have hp:â 1=1/4:=by unfold â; norm_num
        rw [hp]; linarith
      · simp only [hc,false_and,if_false,mul_one,sub_zero]
        exact Á (hF1 _) (Ō c)
    have hs1:Ò fun c:ℕ=>â c* F (j'+1):=Κ.mul_right _
    have hs2 : Ò fun c : ℕ =>
        (if c=1 then 1/4*(F (j'+1)- f (j'+1)) else 0:ℝ) :=
      summable_of_ne_finset_zero (s:={1}) (fun c hc=>by simp at hc; simp [hc])
    have hsT:Ò fun c:ℕ=>â c *
        (if c=1∧ ù n ε ξ (j'+1) (l+3) then 𝒝 (-ε^3) else 1) *
        ø n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)):=by
      refine Ò.of_nonneg_of_le (fun c=>?_) (fun c=>?_) Κ
      · have:=(ϑ n hε ξ (j'+1) (l+((c+2:ℕ):ℤ))).1
        have:=Ō c
        split_ifs <;> positivity
      · have h1:=(ϑ n hε ξ (j'+1) (l+((c+2:ℕ):ℤ)))
        have:=Ō c
        have he:𝒝 (-ε^3)≤1:=by
          rw [𝒵]; have:=Ð hε 3; linarith
        split_ifs
        · nlinarith [𝒞 (-ε^3),mul_le_mul he h1.2 h1.1 Ë]
        · nlinarith
    have qg : ∑' c : ℕ, (â c * F (j' + 1) -
        (if c=1 then 1/4*(F (j'+1)- f (j'+1)) else 0)) =
        1/4* f (j'+1)+3/4* F (j'+1):=by
      rw [hs1.tsum_sub hs2,tsum_mul_right,Ν.tsum_eq,tsum_ite_eq]; ring
    calc _≤ _:=hsT.tsum_le_tsum qj (hs1.sub hs2)
      _=1/4* f (j'+1)+3/4* F (j'+1):=qg
      _= F j':=(i6 qy hfB j').symm
lemma jT {A M:ℝ} (hA:0 < A) (hM:1≤ M) {a:ℕ} (ha:1≤ a) :
   (M/ max (M- a) 1)^ A≤ 𝒝 (2* a* A/ M)+(2* a)^(⌈A⌉₊+1)/ M:=by
 have qq:0 < M:=by linarith
 have ha1:(1:ℝ)≤ a:=by exact_mod_cast ha
 have hmx:1≤ max (M- a) 1:=Æ _ _
 have hq0:0≤ M/ max (M- a) 1:=by positivity
 have e0:0≤ 𝒝 (2* a* A/ M):=(𝒞 _).le
 have p0:0≤(2*(a:ℝ))^(⌈A⌉₊+1)/ M:=by positivity
 by_cases h2:2*(a:ℝ)≤ M
 · have hma:max (M- a) 1= M- a:=max_eq_left (by linarith)
   rw [hma]
   have qd:0 < M- a:=by linarith
   have h1:M/(M- a)≤1+2* a/ M:=by
      rw [div_le_iff₀ qd]
      have:M≤(1+2* a/ M)*(M- a)↔0≤ a*(M-2* a)/ M:=by
       constructor <;> intro h <;> [skip; skip] <;>
       · field_simp at h ⊢; nlinarith
      rw [this]; apply Õ _ qq.le; nlinarith
   have h3:(M/(M- a))^ A≤(1+2* a/ M)^ A := 𝒹 (by positivity) h1 hA.le
   have h4:(1+2* a/ M)^ A≤ 𝒝 (2* a/ M)^ A:=by
      apply 𝒹 (by positivity) _ hA.le
      linarith [𝒰 (2* a/ M)]
   rw [← 𝔱] at h4
   have:2*(a:ℝ)/ M* A=2* a* A/ M:=by ring
   rw [this] at h4
   linarith
 · push Not at h2
   have hq:M/ max (M- a) 1≤2* a:=by
      rw [div_le_iff₀ (by linarith)]; nlinarith
   have hb1:(1:ℝ)≤2* a:=by linarith
   have h3:(M/ max (M- a) 1)^ A≤(2*(a:ℝ))^ A:=𝒹 hq0 hq hA.le
   have h4:(2*(a:ℝ))^ A≤(2*(a:ℝ))^(⌈A⌉₊:ℝ) := 𝒣 hb1 (𝓎 A)
   rw [𝒨] at h4
   have h5:(2*(a:ℝ))^⌈A⌉₊≤(2*(a:ℝ))^(⌈A⌉₊+1)/ M:=by
      rw [le_div_iff₀ qq,É]
      exact Á h2.le (by positivity)
   linarith
lemma cG (k:ℕ):Ò fun i:ℕ=>g4 i*(2*((i+1:ℕ):ℝ))^ k:=by
 have h:=summable_pow_mul_geometric_of_norm_lt_one k (r:=(3/4:ℝ)) (by norm_num)
 have h':=(summable_nat_add_iff 1).mpr h
 have:=h'.mul_left (2^ k*(1/4)*(4/3))
 refine this.congr (fun i=>?_)
 unfold g4; push_cast; rw [mul_pow,É]; ring
lemma j6 {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
  ∃ C₀ : ℕ, ∀ m : ℕ, C₀ ≤ m → Ò (fun i : ℕ =>
    g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A) ∧
    𝒝 (-ε^3)*∑' i:ℕ,
        g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A≤1:=by
 set k:=⌈A⌉₊+1
 set S:=∑' i:ℕ,g4 i*(2*((i+1:ℕ):ℝ))^ k
 have ht:Tendsto (fun m:ℕ=>𝒝 (2* A*(1/((m:ℝ)+1)))) atTop (𝓝 1):=by
  have:=(tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2* A))
  rw [mul_zero] at this
  have h2:=(𝔇.tendsto 0).comp this
  rw [𝓯] at h2
  exact h2
 have qdq:Tendsto (fun m:ℕ => 𝒝 (2* A*(1/((m:ℝ)+1)))/4 /
        (1-3/4* 𝒝 (2* A*(1/((m:ℝ)+1)))) +
        S*(1/((m:ℝ)+1))) atTop (𝓝 1):=by
  have h1:=((ht.div_const 4).div ((tendsto_const_nhds (x:=(1:ℝ))).sub (ht.const_mul (3/4)))
    (by norm_num)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul S)
  have qpx:(1/4/(1-3/4*1)+ S*0:ℝ)=1:=by norm_num
  rw [qpx] at h1; exact h1
 have qo6:=(tendsto_order.1 qdq).2 (𝒝 (ε^3))
  (by rw [← 𝓯]; exact Real.exp_lt_exp.mpr (by positivity))
 have qp1:=(tendsto_order.1 ht).2 (4/3) (by norm_num)
 obtain ⟨C₀,hC₀⟩:=eventually_atTop.1 (qo6.and qp1)
 refine ⟨C₀,fun m hm=>?_⟩
 obtain ⟨q9,ht43⟩:=hC₀ m hm
 set M:ℝ:=(m:ℝ)+1 with qa0
 have hM : 1 ≤ M := by have:(0:ℝ)≤ m:=by positivity
                       linarith
 set t:=𝒝 (2* A*(1/ M)) with ql5
 have ht0:0 < t:=𝒞 _
 have qbc : HasSum (fun i : ℕ => g4 i * t ^ (i + 1)) (t / 4 / (1 - 3 / 4 * t)) := by
  have:=(hasSum_geometric_of_lt_one (by positivity:(0:ℝ)≤3/4* t)
    (by linarith)).mul_left (t/4)
  have e:(fun i:ℕ=>g4 i* t^(i+1))= fun i=>t/4*(3/4* t)^ i:=by
    funext i; unfold g4; rw [mul_pow,É]; ring
  rw [e,show t/4/(1-3/4* t)= t/4*(1-3/4* t)⁻¹ by ring]; exact this
 have hpt : ∀ i : ℕ, g4 i * (M / max (M - ((i + 1 : ℕ) : ℝ)) 1) ^ A ≤
    g4 i* t^(i+1)+1/ M*(g4 i*(2*((i+1:ℕ):ℝ))^ k):=by
  intro i
  have:=jT hA hM (a:=i+1) (by omega)
  have e:𝒝 (2*((i+1:ℕ):ℝ)* A/ M)= t^(i+1):=by
    rw [ql5,← 𝓛]; congr 1; field_simp
  rw [e] at this
  have:=Á this (ť i)
  calc _≤ _:=this
    _= _:=by ring
 have hsR : Ò fun i : ℕ =>
    g4 i* t^(i+1)+1/ M*(g4 i*(2*((i+1:ℕ):ℝ))^ k) :=
  qbc.summable.add ((cG k).mul_left _)
 have hsL : Ò fun i : ℕ => g4 i * (M / max (M - ((i + 1 : ℕ) : ℝ)) 1) ^ A :=
  Ò.of_nonneg_of_le (fun i=>Ã (ť i)
    (𝒳 (by positivity) _)) hpt hsR
 refine ⟨hsL,?_⟩
 have qh:=hsL.tsum_le_tsum hpt hsR
 rw [qbc.summable.tsum_add ((cG k).mul_left _),qbc.tsum_eq,tsum_mul_left] at qh
 have qkq:∑' i:ℕ,g4 i*(M/ max (M-((i+1:ℕ):ℝ)) 1)^ A < 𝒝 (ε^3):=by
  refine lt_of_le_of_lt qh ?_
  convert q9 using 2; rw [Ø]
 have he:𝒝 (-ε^3)* 𝒝 (ε^3)=1:=by rw [← 𝒯]; simp
 have:=𝒞 (-ε^3)
 nlinarith
def c0 (ε:ℝ) (A:ℝ) (P:∀ n:ℕ,ZMod (3^ n)→ ℕ→ ℕ→ ℤ→ Prop):Prop :=
  ∃ C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m:ℕ,C₀≤ m→ m+1≤ n/2→∀ K:ℝ,Ϲ n ε ξ A m K →
    ∀ l:ℤ,1≤ n/2-(m+1)→ P n ξ m (n/2-(m+1)) l →
      mw n (n/2-(m+1))^ A* Qf n ε ξ (n/2-(m+1)) l≤ K
def kp (ε:ℝ):Prop :=
 ∀ A:ℝ,0 < A→ c0 ε A (fun n ξ _ j l=>ù n ε ξ j l)
lemma bn {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {A:ℝ} {m:ℕ} {K:ℝ}
  (h:Ϲ n ε ξ A m K):1≤ K:=by
 have hm0:(0:ℝ)≤ m:=by positivity
 have qh:((n/2:ℕ):ℝ)- m≤((n/2+1:ℕ):ℝ):=by push_cast; linarith
 have:=h (n/2+1) (by omega) 0 qh
 rw [c4 ε ξ (by omega)] at this
 have hmw:mw n (n/2+1)=1:=by unfold mw; apply max_eq_right; push_cast; linarith
 rwa [hmw,𝖄,mul_one] at this
lemma ap {n m:ℕ} (hm:m+1≤ n/2) (a:ℕ) :
  mw n (n/2-(m+1)+ a)= max ((m:ℝ)+1- a) 1:=by
 unfold mw; congr 1
 have:((n/2-(m+1):ℕ):ℝ)=((n/2:ℕ):ℝ)-(m+1):=by
  rw [𝒶 hm]; push_cast; ring
 push_cast [this]; ring
lemma bB {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {A:ℝ} {m:ℕ} {K:ℝ}
  (h:Ϲ n ε ξ A m K) (hm:m+1≤ n/2) (j':ℕ) (qp:n/2-(m+1) < j') (l':ℤ) :
  Qf n ε ξ j' l'≤ K* mw n j'^(-A):=by
 have h1:=h j' (by omega) l' (by
  have:n/2- m≤ j':=by omega
  have:((n/2- m:ℕ):ℝ)≤ j':=by exact_mod_cast this
  rw [𝒶 (by omega)] at this; exact this)
 have hp:0 < mw n j'^ A:=𝒡 (Α n j') A
 rw [𝒾 (Α n j').le,← div_eq_mul_inv,le_div_iff₀ hp]
 linarith
lemma kj {ε:ℝ} (hε:0 < ε):kp ε:=by
  intro A hA
  obtain ⟨C₀,hC₀⟩:=j6 hA hε
  refine ⟨C₀,fun n hn ξ hξ m hm qr K hK l hj hW=>?_⟩
  set j:=n/2-(m+1) with qe3
  have hK1:=bn hK
  set f:ℕ→ ℝ:=fun j'=>K* mw n j'^(-A) with hf
  have qy:∀ i,0≤ f i:=fun i=>Ã (by linarith) (𝒡 (Α n i) _).le
  have hfB:∀ i,f i≤ K:=fun i=>by
     have:mw n i^(-A)≤1:=𝓘 (aU n i) (by linarith)
     simp only [hf]; nlinarith
  have qeb:=dw hε.le ξ qy hfB j (fun j' qp l'=>bB hK qr j' qp l') l
  obtain ⟨qg,hgain⟩:=hC₀ m hm
  have hQ:Qf n ε ξ j l= 𝒝 (-ε^3)* ø n ε ξ j l:=by simp [Qf,hW]
  have qdm:mw n j=(m:ℝ)+1:=by
     have:=ap qr 0; simp only [add_zero,𝓅,sub_zero] at this
     rw [this]; apply max_eq_left; have:(0:ℝ)≤ m:=by positivity
     linarith
  have qj:∀ i,(m+1:ℝ)^ A*(g4 i* f (j+ i+1)) =
      K*(g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A):=by
     intro i
     simp only [hf]
     rw [show j+ i+1= n/2-(m+1)+(i+1) by omega,ap qr, 𝔩 (by positivity) (by positivity),𝒾 (by positivity)]
     ring
  have hs2:=𝒮 (fun i=>qy (j+ i+1)) (fun i=>hfB (j+ i+1))
  have hmA:0 < ((m:ℝ)+1)^ A:=𝒡 (by positivity) A
  rw [qdm,hQ]
  calc ((m:ℝ)+1)^ A*(𝒝 (-ε^3)* ø n ε ξ j l)
      ≤ ((m:ℝ)+1)^ A*(𝒝 (-ε^3)*∑' i,g4 i* f (j+ i+1)):=by
        gcongr
     _= 𝒝 (-ε^3)*∑' i,((m+1:ℝ)^ A*(g4 i* f (j+ i+1))):=by
        rw [tsum_mul_left]; ring
     _= K*(𝒝 (-ε^3)*∑' i:ℕ,
         g4 i*(((m:ℝ)+1)/ max ((m:ℝ)+1-((i+1:ℕ):ℝ)) 1)^ A):=by
        simp_rw [qj]; rw [tsum_mul_left]; ring
     _≤ K*1:=by gcongr
     _= K:=mul_one K
def Ε (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℤ :=
 (ì n ε ξ (j,l)).2- l
def cf (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→ c0 ε A (fun n ξ m j l=>ò n ε ξ j l ∧
    (Ε n ε ξ j l:ℝ)≤((m:ℝ)+1)/ 𝒜 ((m:ℝ)+1)^2)
def ϸ (ε:ℝ):Prop :=
  ∀ A:ℝ,0 < A→ c0 ε A (fun n ξ m j l=>ò n ε ξ j l ∧
    ((m:ℝ)+1)/ 𝒜 ((m:ℝ)+1)^2 < (Ε n ε ξ j l:ℝ))
lemma eX {ε:ℝ} (hε:0 < ε) (h2:cf ε) (h3:ϸ ε) :
  aH ε:=by
 intro A hA
 obtain ⟨C₁,h1⟩:=kj hε A hA
 obtain ⟨C₂,h2⟩:=h2 A hA
 obtain ⟨C₃,h3⟩:=h3 A hA
 refine ⟨max C₁ (max C₂ C₃),fun n hn ξ hξ m hm qr K hK j hj l hjl=>?_⟩
 by_cases qg0:((n/2:ℕ):ℝ)- m≤ j
 · exact hK j hj l qg0
 ·
  have hje:j= n/2-(m+1):=by
    push Not at qg0
    push_cast at hjl
    have h1:(j:ℝ) < ((n/2- m:ℕ):ℝ):=by rw [𝒶 (by omega)]; exact qg0
    have h2:((n/2-(m+1):ℕ):ℝ)≤ j:=by
        rw [𝒶 qr]; push_cast; linarith
    have:=𝖏.mp h1; have:=𝖐.mp h2; omega
  subst hje
  have hjN:n/2-(m+1)≤ n/2:=𝕯 _ _
  by_cases hW:ù n ε ξ (n/2-(m+1)) l
  · exact h1 n hn ξ hξ m (le_of_max_le_left hm) qr K hK l hj hW
  · have hB:ò n ε ξ (n/2-(m+1)) l:=by
        by_contra hB; exact hW (ϝ.mpr ⟨hj,hjN,hB⟩)
    rcases le_or_gt (Ε n ε ξ (n/2-(m+1)) l:ℝ)
         (((m:ℝ)+1)/ 𝒜 ((m:ℝ)+1)^2) with hs | hs
    · exact h2 n hn ξ hξ m (Ä (Ç _ _) (le_of_max_le_right hm)) qr K hK l hj
         ⟨hB,hs⟩
    · exact h3 n hn ξ hξ m (Ä (Æ _ _) (le_of_max_le_right hm)) qr K hK l hj
         ⟨hB,hs⟩
lemma Zo {ε:ℝ} (qb:0 < ε) (hε1:ε≤1/100)
  (h5:Ϭ) (h2:cf ε) (h3:ϸ ε):ó :=
 Za qb hε1 h5 (eX qb h2 h3)
end À
end Tao_Sec7Mono

section Tao_Sec7Hold
open Finset Filter Topology
namespace À
lemma bO {α β:Type*} {F:α→ β→ ℝ} (h0:∀ a b,0≤ F a b) {u:α→ ℝ}
  (hu:∀ a,HasSum (F a) (u a)) {U:ℝ} (hU:HasSum u U) :
  HasSum (fun b=>∑' a,F a b) U:=by
 have hs:Ò (fun p:α× β=>F p.1 p.2) :=
  (summable_prod_of_nonneg (fun p=>h0 p.1 p.2)).2 ⟨fun a=>(hu a).summable,by
      simp only [(hu _).tsum_eq]; exact hU.summable⟩
 have hA:HasSum (fun p:α× β=>F p.1 p.2) U:=by
  have:=hs.hasSum.prod_fiberwise (fun a=>hu a)
  rw [hU.unique this]; exact hs.hasSum
 have hB:HasSum (fun p:β× α=>F p.2 p.1) U:=(Equiv.prodComm β α).hasSum_iff.mpr hA
 exact hB.prod_fiberwise (fun b=>(hB.summable.prod_factor b).hasSum)
lemma Ž {α:Type*} {f f':α→ ℝ} {a a':ℝ} (h:HasSum f a) (hf:∀ x,f x= f' x)
  (ha:a= a'):HasSum f' a':=by
 have:f= f':=funext hf
 subst this; subst ha; exact h
lemma ag:â 1=1/4:=by unfold â; norm_num
def pW' (c:ℕ):ℝ:=4/3*(â c- if c=1 then 1/4 else 0)
lemma 𝔼 (c:ℕ):0≤ pW' c:=by
 unfold pW'
 split_ifs with h
 · subst h; rw [ag]; norm_num
 · have:=Ō c; linarith
lemma dQ:HasSum pW' 1:=by
 have:=(Ν.sub (hasSum_ite_eq 1 (1/4:ℝ))).mul_left (4/3)
 have e:(4/3*(1-1/4):ℝ)=1:=by norm_num
 rw [e] at this; exact this
lemma fa (c:ℕ):3/4* pW' c= if c=1 then 0 else â c:=by
 unfold pW'; split_ifs with h
 · subst h; rw [ag]; norm_num
 · ring
def cW:ℕ→ ℤ→ ℝ
 | 0,b=>if b=0 then 1 else 0
 | a+1,b=>∑' c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ))
lemma ca (a:ℕ) (b:ℤ):cW (a+1) b=∑' c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ)) :=
 rfl
lemma bs:∀ a,(∀ b,0≤ cW a b)∧ HasSum (cW a) 1
   | 0=>⟨fun b=>by simp only [cW]; split_ifs <;> norm_num,by
      have:=hasSum_ite_eq (0:ℤ) (1:ℝ); exact this⟩
   | a+1=>by
     obtain ⟨h0,h1⟩:=bs a
     have hsh:∀ c:ℕ,HasSum (fun b:ℤ=>pW' c* cW a (b-((c+2:ℕ):ℤ))) (pW' c*1) :=
      fun c=>((Equiv.subRight ((c+2:ℕ):ℤ)).hasSum_iff.mpr h1).mul_left _
     refine ⟨fun b=>Ú fun c=>Ã (𝔼 c) (h0 _),?_⟩
     have hU:HasSum (fun c=>pW' c*1) 1:=by simpa using dQ
     have:=bO (F:=fun c b=>pW' c* cW a (b-((c+2:ℕ):ℤ)))
      (fun c b=>Ã (𝔼 c) (h0 _)) hsh hU
     exact this
lemma Ϣ (a:ℕ) (b:ℤ):0≤ cW a b:=(bs a).1 b
lemma bX (a:ℕ):HasSum (cW a) 1:=(bs a).2
section å
variable {g:ℕ→ ℤ→ ℝ} {B:ℝ}
def þ (g:ℕ→ ℤ→ ℝ) (a j:ℕ) (l:ℤ):ℝ :=
 ∑' b:ℤ,cW a b* g (j+ a+1) (l+ b+3)
def å (g:ℕ→ ℤ→ ℝ) (j:ℕ) (l:ℤ):ℝ:=∑' a:ℕ,g4 a* þ g a j l
variable (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
include qa qc
lemma ž (a j:ℕ) (l:ℤ) :
  HasSum (fun b:ℤ=>cW a b* g (j+ a+1) (l+ b+3)) (þ g a j l) :=
 (Ò.of_nonneg_of_le (fun b=>Ã (Ϣ a b) (qa _ _))
  (fun b=>Á (qc _ _) (Ϣ a b))
  ((bX a).summable.mul_right B)).hasSum
lemma ae (a j:ℕ) (l:ℤ):0≤ þ g a j l :=
 Ú fun b=>Ã (Ϣ a b) (qa _ _)
lemma b4 (a j:ℕ) (l:ℤ):þ g a j l≤ B:=by
 have:=hasSum_le (fun b=>Á (qc (j+ a+1) (l+ b+3))
  (Ϣ a b)) (ž qa qc a j l) ((bX a).mul_right B)
 linarith
lemma jR (a j:ℕ) (l:ℤ) {c:ℝ} (hc:∀ l',c≤ g (j+ a+1) l'):c≤ þ g a j l:=by
 have:=hasSum_le (fun b=>Á (hc (l+ b+3)) (Ϣ a b))
  ((bX a).mul_right c) (ž qa qc a j l)
 linarith
lemma jh (j:ℕ) (l:ℤ):þ g 0 j l= g (j+1) (l+3):=by
 unfold þ
 simp only [cW,ite_mul,one_mul,zero_mul]
 rw [tsum_ite_eq]; simp
lemma fE (a j:ℕ) (l:ℤ) :
  HasSum (fun c:ℕ=>pW' c* þ g a (j+1) (l+((c+2:ℕ):ℤ))) (þ g (a+1) j l):=by
 set F:ℕ→ ℤ→ ℝ:=fun c b =>
  pW' c* cW a (b-((c+2:ℕ):ℤ))* g (j+(a+1)+1) (l+ b+3) with hF
 have hu:∀ c,HasSum (F c) (pW' c* þ g a (j+1) (l+((c+2:ℕ):ℤ))):=by
  intro c
  have h:=((Equiv.subRight ((c+2:ℕ):ℤ)).hasSum_iff.mpr
      (ž qa qc a (j+1) (l+((c+2:ℕ):ℤ)))).mul_left (pW' c)
  refine Ž h (fun b=>?_) rfl
  simp only [hF,𝖛,Equiv.subRight_apply]
  rw [show j+1+ a+1= j+(a+1)+1 by ring,
      show l+((c+2:ℕ):ℤ)+(b-((c+2:ℕ):ℤ))+3= l+ b+3 by ring]
  ring
 have hsU:Ò fun c:ℕ=>pW' c* þ g a (j+1) (l+((c+2:ℕ):ℤ)) :=
  Ò.of_nonneg_of_le (fun c=>Ã (𝔼 c) (ae qa qc _ _ _))
      (fun c=>Á (b4 qa qc _ _ _) (𝔼 c))
      (dQ.summable.mul_right B)
 have hsw:=bO (F:=F) (fun c b=>Ã (Ã (𝔼 c)
  (Ϣ _ _)) (qa _ _)) hu hsU.hasSum
 have e:þ g (a+1) j l=∑' b,∑' c,F c b:=by
  unfold þ; congr 1; funext b
  rw [ca,← tsum_mul_right]
 rw [e,hsw.tsum_eq]; exact hsU.hasSum
lemma ο (j:ℕ) (l:ℤ):0≤ å g j l :=
 Ú fun a=>Ã (ť a) (ae qa qc _ _ _)
lemma Ο (j:ℕ) (l:ℤ):HasSum (fun a=>g4 a* þ g a j l) (å g j l) :=
 (𝒮 (fun a=>ae qa qc a j l) (fun a=>b4 qa qc a j l)).hasSum
lemma Ŷ (j:ℕ) (l:ℤ):å g j l≤ B:=by
 have:=hasSum_le (fun a=>Á (b4 qa qc a j l) (ť a))
  (Ο qa qc j l) (ϡ.mul_right B)
 linarith
lemma aP (j:ℕ) (l:ℤ) :
  å g j l=1/4* g (j+1) (l+3) +
   ∑' c:ℕ,(if c=1 then 0 else â c)* å g (j+1) (l+((c+2:ℕ):ℤ)):=by
 have hs:=𝒮 (fun a=>ae qa qc a j l) (fun a=>b4 qa qc a j l)
 rw [å,hs.tsum_eq_zero_add,jh qa qc]
 congr 1
 · simp [g4]
 set F:ℕ→ ℕ→ ℝ:=fun a c =>
  3/4* pW' c*(g4 a* þ g a (j+1) (l+((c+2:ℕ):ℤ))) with hF
 have hu:∀ a,HasSum (F a) (g4 (a+1)* þ g (a+1) j l):=by
  intro a
  have h:=(fE qa qc a j l).mul_left (3/4* g4 a)
  refine Ž h (fun c=>?_) (by unfold g4; ring)
  simp only [hF]; ring
 have hsw:=bO (F:=F) (fun a c=>Ã (Ã (by norm_num)
  (𝔼 c)) (Ã (ť a) (ae qa qc _ _ _))) hu
  ((summable_nat_add_iff 1).mpr hs).hasSum
 rw [← hsw.tsum_eq]
 congr 1; funext c
 simp only [hF]
 rw [tsum_mul_left,← fa]; rfl
lemma eq {c:ℝ} (j:ℕ) (l:ℤ) (hc:∀ j' l',j < j'→ c≤ g j' l'):c≤ å g j l:=by
 have:=hasSum_le (fun a=>Á
  (jR qa qc a j l (fun l'=>hc _ l' (by omega))) (ť a))
  (ϡ.mul_right c) (Ο qa qc j l)
 linarith
end å
lemma aO (j:ℕ) (l:ℤ):å (fun _ _=>(1:ℝ)) j l=1 :=
 le_antisymm (Ŷ (fun _ _=>Ë) (fun _ _=>Ü) j l)
  (eq (fun _ _=>Ë) (fun _ _=>Ü) j l (fun _ _ _=>Ü))
lemma dz {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ} {B:ℝ}
    (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (j:ℕ)
    (hQ:∀ j',j < j'→∀ l',Qf n ε ξ j' l'≤ g j' l') :
    ∀ l,ø n ε ξ j l≤ å g j l:=by
  suffices H:∀ d j',j≤ j'→ n/2- j'= d→∀ l,ø n ε ξ j' l≤ å g j' l from
    fun l=>H _ j Ü rfl l
  intro d
  induction d with
  | zero =>
    intro j' qp hd l
    rw [aS ε ξ (by omega) l]
    refine eq qa qc j' l (fun j'' l' qfd=>?_)
    have:=hQ j'' (by omega) l'
    rwa [c4 ε ξ (by omega)] at this
  | succ d ih =>
    intro j' qp hd l
    have hjN:j' < n/2:=by omega
    have hF1:∀ l',ø n ε ξ (j'+1) l'≤ å g (j'+1) l' :=
      fun l'=>ih _ (by omega) (by omega) l'
    rw [c6 ε ξ hjN l,aP qa qc]
    open Classical in
    have qj : ∀ c : ℕ, â c *
        (if c=1∧ ù n ε ξ (j'+1) (l+3) then 𝒝 (-ε^3) else 1) *
        ø n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)) ≤
        (if c=1 then 1/4* g (j'+1) (l+3) else 0) +
        (if c=1 then 0 else â c)* å g (j'+1) (l+((c+2:ℕ):ℤ)):=by
      intro c
      by_cases hc:c=1
      · subst hc
        have hq:=hQ (j'+1) (by omega) (l+3)
        have e : (if 1 = 1 ∧ ù n ε ξ (j' + 1) (l + 3) then 𝒝 (-ε ^ 3) else 1) *
            ø n ε ξ (j'+1) (l+((1+2:ℕ):ℤ))= Qf n ε ξ (j'+1) (l+3):=by
          unfold Qf; push_cast; simp
        rw [È,e,ag]
        simp only [if_true,zero_mul,add_zero]
        linarith
      · simp only [hc,false_and,if_false,mul_one,zero_add]
        exact Á (hF1 _) (Ō c)
    have hs1:Ò fun c:ℕ=>(if c=1 then 1/4* g (j'+1) (l+3) else 0:ℝ) :=
      summable_of_ne_finset_zero (s:={1}) (fun c hc=>by simp at hc; simp [hc])
    have hs2 : Ò fun c : ℕ =>
        (if c=1 then 0 else â c)* å g (j'+1) (l+((c+2:ℕ):ℤ)):=by
      refine Ò.of_nonneg_of_le (fun c=>?_) (fun c=>?_) (Κ.mul_right B)
      · have:=ο qa qc (j'+1) (l+((c+2:ℕ):ℤ))
        split_ifs
        · simp
        · exact Ã (Ō c) this
      · have h1:=Ŷ qa qc (j'+1) (l+((c+2:ℕ):ℤ))
        have h0:=ο qa qc (j'+1) (l+((c+2:ℕ):ℤ))
        have hB:0≤ B:=h0.trans h1
        split_ifs
        · simp only [zero_mul]; exact Ã (Ō c) hB
        · exact Á h1 (Ō c)
    have hsT:Ò fun c:ℕ=>â c *
        (if c=1∧ ù n ε ξ (j'+1) (l+3) then 𝒝 (-ε^3) else 1) *
        ø n ε ξ (j'+1) (l+((c+2:ℕ):ℤ)):=by
      refine Ò.of_nonneg_of_le (fun c=>?_) (fun c=>?_) Κ
      · have:=(ϑ n hε ξ (j'+1) (l+((c+2:ℕ):ℤ))).1
        have:=Ō c
        split_ifs <;> positivity
      · have h1:=(ϑ n hε ξ (j'+1) (l+((c+2:ℕ):ℤ)))
        have:=Ō c
        have he:𝒝 (-ε^3)≤1:=by
          rw [𝒵]; have:=Ð hε 3; linarith
        split_ifs
        · nlinarith [𝒞 (-ε^3),mul_le_mul he h1.2 h1.1 Ë]
        · nlinarith
    calc _≤ _:=hsT.tsum_le_tsum qj (hs1.add hs2)
      _= _:=by rw [hs1.tsum_add hs2,tsum_ite_eq]
end À
end Tao_Sec7Hold

section Tao_Sec7FirstPass
open Finset Filter Topology
namespace À
def à (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ):ℝ :=
 å (fun j' l'=>if L < l' then g j' l' else if l < l' then à g L j' l' else 1) j l
termination_by (L- l).toNat
decreasing_by
 all_goals simp_wf
 all_goals omega
lemma 𝖗 (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ) :
  à g L j l =
      å (fun j' l'=>if L < l' then g j' l' else if l < l' then à g L j' l' else 1) j l:=by
 rw [à]
lemma e5 {g:ℕ→ ℤ→ ℝ} {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l)
   (qc:∀ j l,g j l≤ B) (L:ℤ) :
   ∀ d:ℕ,∀ j l,(L- l).toNat= d→0≤ à g L j l∧ à g L j l≤ B:=by
 intro d
 induction d using 𝒬 with
 | _ d ih =>
   intro j l hd
   set h:ℕ→ ℤ→ ℝ :=
     fun j' l'=>if L < l' then g j' l' else if l < l' then à g L j' l' else 1 with hh
   have hb:∀ j' l',0≤ h j' l'∧ h j' l'≤ B:=by
     intro j' l'
     simp only [hh]
     split_ifs with h1 h2
     · exact ⟨qa _ _,qc _ _⟩
     · exact ih (L- l').toNat (by omega) j' l' rfl
     · exact ⟨Ë,hB⟩
   rw [𝖗]
   exact ⟨ο (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) j l,
     Ŷ (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) j l⟩
lemma ϲ {g:ℕ→ ℤ→ ℝ} {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l)
  (qc:∀ j l,g j l≤ B) (L:ℤ) (j:ℕ) (l:ℤ):0≤ à g L j l :=
 (e5 hB qa qc L _ j l rfl).1
lemma ϥ {g:ℕ→ ℤ→ ℝ} {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l)
  (qc:∀ j l,g j l≤ B) (L:ℤ) (j:ℕ) (l:ℤ):à g L j l≤ B :=
 (e5 hB qa qc L _ j l rfl).2
lemma jx (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  Qf n ε ξ j l≤ ø n ε ξ j l:=by
 have h0:=(ϑ n hε ξ j l).1
 have he:𝒝 (-ε^3)≤1:=by
  rw [𝒵]; have:=Ð hε 3; linarith
 unfold Qf; split_ifs
 · nlinarith
 · linarith
lemma dT {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ} {B:ℝ}
    (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d →
      (∀ j',j < j'→∀ l',L < l'→ Qf n ε ξ j' l'≤ g j' l') →
      ø n ε ξ j l≤ à g L j l:=by
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd hQ
    set h:ℕ→ ℤ→ ℝ :=
      fun j' l'=>if L < l' then g j' l' else if l < l' then à g L j' l' else 1 with hh
    have hb:∀ j' l',0≤ h j' l'∧ h j' l'≤ B:=by
      intro j' l'
      simp only [hh]
      split_ifs with h1 h2
      · exact ⟨qa _ _,qc _ _⟩
      · exact ⟨ϲ hB qa qc L j' l',ϥ hB qa qc L j' l'⟩
      · exact ⟨Ë,hB⟩
    rw [𝖗]
    refine dz hε ξ (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) j
      (fun j' qp l'=>?_) l
    simp only [hh]
    split_ifs with h1 h2
    · exact hQ j' qp l' h1
    · refine (jx n hε ξ j' l').trans ?_
      exact ih (L- l').toNat (by omega) j' l' rfl
        (fun j'' qfd l'' qo0=>hQ j'' (by omega) l'' qo0)
    · exact (cB n hε ξ j' l').2
end À
end Tao_Sec7FirstPass

section Tao_Sec7Case2Fp
open Finset Filter Topology
namespace À
lemma eb:∀ (a:ℕ) (b:ℤ),b < 2* a→ cW a b=0
   | 0,b,h=>by
     simp only [cW]; rw [if_neg (by push_cast at h; omega)]
   | a+1,b,h=>by
     rw [ca]
     have:∀ c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ))=0:=fun c=>by
      rw [eb a _ (by push_cast at h ⊢; omega),mul_zero]
     rw [tsum_congr this,tsum_zero]
def Ι (j:ℕ) (l:ℤ) (j':ℕ) (l':ℤ):Prop:=j < j'∧ l+2*((j':ℤ)- j)+1≤ l'
lemma Ι.lt {j j':ℕ} {l l':ℤ} (h:Ι j l j' l'):l < l':=by
 obtain ⟨h1,h2⟩:=h
 have:(j:ℤ) < j':=by exact_mod_cast h1
 omega
lemma Ι.trans {j j' j'':ℕ} {l l' l'':ℤ} (h:Ι j l j' l') (h':Ι j' l' j'' l'') :
  Ι j l j'' l'':=by
 obtain ⟨h1,h2⟩:=h
 obtain ⟨h1',h2'⟩:=h'
 refine ⟨by omega,?_⟩
 have:(j:ℤ) < j':=by exact_mod_cast h1
 omega
section holdE_lin
variable {h h':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma ab (h0:∀ j l,0≤ h j l) (hB:∀ j l,h j l≤ B)
    (h0':∀ j l,0≤ h' j l) (qv:∀ j l,h' j l≤ B') (j:ℕ) (l:ℤ)
    (qh:∀ j' l',Ι j l j' l'→ h j' l'≤ h' j' l'):å h j l≤ å h' j l:=by
 have hH:∀ a,þ h a j l≤ þ h' a j l:=by
    intro a
    refine hasSum_le (fun b=>?_) (ž h0 hB a j l) (ž h0' qv a j l)
    by_cases hb:b < 2* a
    · rw [eb a b hb]; simp
    · refine Á (qh _ _ ⟨by omega,?_⟩) (Ϣ _ _)
      push_cast; omega
 exact hasSum_le (fun a=>Á (hH a) (ť a))
    (Ο h0 hB j l) (Ο h0' qv j l)
lemma fF (h0:∀ j l,0≤ h j l) (hB:∀ j l,h j l≤ B)
  (h0':∀ j l,0≤ h' j l) (qv:∀ j l,h' j l≤ B') (j:ℕ) (l:ℤ)
  (he:∀ j' l',Ι j l j' l'→ h j' l'= h' j' l'):å h j l= å h' j l :=
 le_antisymm (ab h0 hB h0' qv j l fun a b hr=>(he a b hr).le)
  (ab h0' qv h0 hB j l fun a b hr=>(he a b hr).ge)
lemma jn (h0:∀ j l,0≤ h j l) (hB:∀ j l,h j l≤ B)
  (h0':∀ j l,0≤ h' j l) (qv:∀ j l,h' j l≤ B') (j:ℕ) (l:ℤ) :
  å (fun j l=>h j l+ h' j l) j l= å h j l+ å h' j l:=by
 have s0:∀ j l,0≤ h j l+ h' j l:=fun j l=>Ô (h0 j l) (h0' j l)
 have sB:∀ j l,h j l+ h' j l≤ B+ B':=fun j l=>Ñ (hB j l) (qv j l)
 have hH:∀ a,þ (fun j l=>h j l+ h' j l) a j l= þ h a j l+ þ h' a j l:=by
  intro a
  refine (ž s0 sB a j l).unique ?_
  have:=(ž h0 hB a j l).add (ž h0' qv a j l)
  simpa only [mul_add] using this
 refine (Ο s0 sB j l).unique ?_
 have:=(Ο h0 hB j l).add (Ο h0' qv j l)
 simpa only [hH,mul_add] using this
lemma jg (c:ℝ) (h:ℕ→ ℤ→ ℝ) (j:ℕ) (l:ℤ) :
  å (fun j l=>c* h j l) j l= c* å h j l:=by
 unfold å þ
 rw [← tsum_mul_left]
 congr 1; funext a
 rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
 congr 1; funext b; ring
end holdE_lin
section fpE_calc
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
def cd (L:ℤ) (j:ℕ) (l:ℤ) (j':ℕ) (l':ℤ):Prop:=L < l'∧ Ι j l j' l'
lemma ϱ (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (L:ℤ)
  (j:ℕ) (l:ℤ):0≤ à g L j l∧ à g L j l≤ B :=
 ⟨ϲ hB qa qc L j l,ϥ hB qa qc L j l⟩
lemma ϛ (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (L:ℤ)
  (j:ℕ) (l:ℤ) {k:ℕ→ ℤ→ ℝ} {Bk:ℝ} (hk0:∀ j l,0≤ k j l) (hkB:∀ j l,k j l≤ Bk)
  (hk:∀ j' l',Ι j l j' l'→ k j' l'= if L < l' then g j' l' else à g L j' l') :
  à g L j l= å k j l:=by
 rw [𝖗]
 have hb:∀ j' l',0≤(if L < l' then g j' l' else if l < l' then à g L j' l' else 1) ∧
      (if L < l' then g j' l' else if l < l' then à g L j' l' else 1)≤ B:=by
  intro j' l'
  split_ifs
  · exact ⟨qa _ _,qc _ _⟩
  · exact ϱ hB qa qc L j' l'
  · exact ⟨Ë,hB⟩
 refine fF (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) hk0 hkB j l
  (fun j' l' hr=>?_)
 rw [hk j' l' hr,if_pos hr.lt]
lemma b7 (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qv:1≤ B') (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) :
    ∀ j l,à (fun j l=>g j l+ g' j l) L j l= à g L j l+ à g' L j l:=by
  have s0:∀ j l,0≤ g j l+ g' j l:=fun j l=>Ô (qa j l) (qe j l)
  have sB:∀ j l,g j l+ g' j l≤ B+ B':=fun j l=>Ñ (qc j l) (qf j l)
  have hBB:1≤ B+ B':=by linarith
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d →
      à (fun j l=>g j l+ g' j l) L j l= à g L j l+ à g' L j l from
    fun j l=>H _ j l rfl
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else à g L j' l' with hk
    set k':ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g' j' l' else à g' L j' l' with hk'
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ϱ hB qa qc L j' l'
    have kb':∀ j' l',0≤ k' j' l'∧ k' j' l'≤ B':=by
      intro j' l'; simp only [hk']; split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact ϱ qv qe qf L j' l'
    rw [ϛ hBB s0 sB L j l (k:=fun j' l'=>k j' l'+ k' j' l')
      (fun a b=>Ô (kb a b).1 (kb' a b).1)
      (fun a b=>Ñ (kb a b).2 (kb' a b).2) (fun j' l' hr=>?_),
      jn (fun a b=>(kb a b).1) (fun a b=>(kb a b).2) (fun a b=>(kb' a b).1)
        (fun a b=>(kb' a b).2),
      ← ϛ hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl),
      ← ϛ qv qe qf L j l (fun a b=>(kb' a b).1) (fun a b=>(kb' a b).2)
        (fun _ _ _=>rfl)]
    simp only [hk,hk']
    split_ifs with h1
    · rfl
    · exact (ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl).symm
lemma b8 (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) {c:ℝ}
    (hc:0≤ c) (L:ℤ):∀ j l,à (fun j l=>c* g j l) L j l= c* à g L j l:=by
  have s0:∀ j l,0≤ c* g j l:=fun j l=>Ã hc (qa j l)
  have sB:∀ j l,c* g j l≤ c* B+1:=fun j l=>by nlinarith [qc j l]
  have hcB:1≤ c* B+1:=by nlinarith
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d →
      à (fun j l=>c* g j l) L j l= c* à g L j l from fun j l=>H _ j l rfl
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else à g L j' l' with hk
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ϱ hB qa qc L j' l'
    rw [ϛ hcB s0 sB L j l (k:=fun j' l'=>c* k j' l')
      (fun a b=>Ã hc (kb a b).1)
      (fun a b=>Á (kb a b).2 hc) (fun j' l' hr=>?_),
      jg,
      ← ϛ hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl)]
    simp only [hk]
    split_ifs with h1
    · rfl
    · exact (ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl).symm
lemma ew (L:ℤ):∀ j l,à (fun _ _=>(1:ℝ)) L j l=1:=by
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d→ à (fun _ _=>(1:ℝ)) L j l=1 from
    fun j l=>H _ j l rfl
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd
    rw [𝖗]
    have:(fun j' l'=>if L < l' then (1:ℝ) else if l < l' then
        à (fun _ _=>(1:ℝ)) L j' l' else 1)= fun _ _=>1:=by
      funext j' l'
      split_ifs with h1 h2
      · rfl
      · exact ih (L- l').toNat (by omega) j' l' rfl
      · rfl
    rw [this,aO]
lemma bE (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qv:1≤ B') (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) :
    ∀ j l,(∀ j' l',cd L j l j' l'→ g j' l'≤ g' j' l')→ à g L j l≤ à g' L j l:=by
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d →
      (∀ j' l',cd L j l j' l'→ g j' l'≤ g' j' l')→ à g L j l≤ à g' L j l from
    fun j l=>H _ j l rfl
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd qh
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else à g L j' l' with hk
    set k':ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g' j' l' else à g' L j' l' with hk'
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ϱ hB qa qc L j' l'
    have kb':∀ j' l',0≤ k' j' l'∧ k' j' l'≤ B':=by
      intro j' l'; simp only [hk']; split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact ϱ qv qe qf L j' l'
    rw [ϛ hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl),
      ϛ qv qe qf L j l (fun a b=>(kb' a b).1) (fun a b=>(kb' a b).2)
        (fun _ _ _=>rfl)]
    refine ab (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
      (fun a b=>(kb' a b).1) (fun a b=>(kb' a b).2) j l (fun j' l' hr=>?_)
    simp only [hk,hk']
    split_ifs with h1
    · exact qh j' l' ⟨h1,hr⟩
    · exact ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl
        (fun j'' l'' hr'=>qh j'' l'' ⟨hr'.1,hr.trans hr'.2⟩)
end fpE_calc
def wP (c:ℕ):ℝ:=if c=1 then 0 else â c
lemma ŵ (c:ℕ):0≤ wP c:=by
 unfold wP; split_ifs
 · rfl
 · exact Ō c
lemma ϊ:HasSum wP (3/4):=by
 have:=Ν.sub (hasSum_ite_eq 1 (1/4:ℝ))
 refine Ž this (fun c=>?_) (by norm_num)
 unfold wP; split_ifs with h
 · subst h; rw [ag]; simp
 · simp
lemma ϭ {f:ℕ→ ℝ} {B:ℝ} (qy:∀ c,0≤ f c) (hfB:∀ c,f c≤ B) :
  Ò fun c=>wP c* f c :=
 Ò.of_nonneg_of_le (fun c=>Ã (ŵ c) (qy c))
  (fun c=>Á (hfB c) (ŵ c)) (ϊ.summable.mul_right B)
def ϗ (g V : ℕ → ℤ → ℝ) (L : ℤ) : Prop :=
  ∀ j l,Ò (fun c:ℕ=>wP c* V (j+1) (l+((c+2:ℕ):ℤ))) ∧
    1 / 4 * (if L < l + 3 then g (j + 1) (l + 3) else V (j + 1) (l + 3)) +
      ∑' c:ℕ,wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤ V j l
lemma a7 {g V : ℕ → ℤ → ℝ} {B BV : ℝ} (hB : 1 ≤ B) (qa : ∀ j l, 0 ≤ g j l)
    (qc:∀ j l,g j l≤ B) (hV0:∀ j l,0≤ V j l) (hVB:∀ j l,V j l≤ BV) {L:ℤ}
    (hS:ϗ g V L):∀ j l,à g L j l≤ V j l:=by
  set ht:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else V j' l' with hht
  set Bh:=max B BV
  have htb:∀ j' l',0≤ ht j' l'∧ ht j' l'≤ Bh:=by
    intro j' l'; simp only [hht]; split_ifs
    · exact ⟨qa _ _,Ä (qc _ _) (Ç _ _)⟩
    · exact ⟨hV0 _ _,Ä (hVB _ _) (Æ _ _)⟩
  have ht0:∀ j' l',0≤ ht j' l':=fun a b=>(htb a b).1
  have htB:∀ j' l',ht j' l'≤ Bh:=fun a b=>(htb a b).2
  have hBh:0≤ Bh:=Ä (by linarith) (Ç B BV)
  have key : ∀ k : ℕ, ∀ j l, å ht j l - V j l ≤ (3 / 4) ^ k * Bh := by
    intro k
    induction k with
    | zero =>
      intro j l
      have:=Ŷ ht0 htB j l
      have:=hV0 j l
      simp; linarith
    | succ k ih =>
      intro j l
      obtain ⟨hs,qh⟩:=hS j l
      rw [aP ht0 htB]
      have hs1:Ò fun c:ℕ=>wP c* å ht (j+1) (l+((c+2:ℕ):ℤ)) :=
        ϭ (fun c=>ο ht0 htB _ _) (fun c=>Ŷ ht0 htB _ _)
      have e1 : ∑' c : ℕ, (if c = 1 then 0 else â c) *
         å ht (j+1) (l+((c+2:ℕ):ℤ)) =
         ∑' c:ℕ,wP c* å ht (j+1) (l+((c+2:ℕ):ℤ)):=rfl
      have qfg : ∑' c : ℕ, wP c * å ht (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
         ∑' c:ℕ,wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤3/4*((3/4)^ k* Bh):=by
        rw [← hs1.tsum_sub hs]
        have qkq : ∀ c : ℕ, wP c * å ht (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
            wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤ wP c*((3/4)^ k* Bh):=by
         intro c
         rw [← mul_sub]
         exact Á (ih _ _) (ŵ c)
        calc _ ≤ ∑' c : ℕ, wP c * ((3 / 4) ^ k * Bh) :=
              (hs1.sub hs).tsum_le_tsum qkq (ϊ.summable.mul_right _)
         _= _:=by rw [tsum_mul_right,ϊ.tsum_eq]
      have e2:ht (j+1) (l+3)= if L < l+3 then g (j+1) (l+3) else V (j+1) (l+3) :=
        rfl
      rw [e1,É]
      rw [e2] at *
      linarith
  have step1 : ∀ j l, å ht j l ≤ V j l := by
    intro j l
    by_contra hcon
    push Not at hcon
    obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (x:=(å ht j l- V j l)/(Bh+1))
      (by apply div_pos <;> linarith) (by norm_num:(3/4:ℝ) < 1)
    have h1:=key k j l
    have h2:(3/4:ℝ)^ k*(Bh+1) < å ht j l- V j l:=by
      rwa [lt_div_iff₀ (by linarith)] at hk
    have:(3/4:ℝ)^ k* Bh≤(3/4)^ k*(Bh+1):=by
      apply Á (by linarith) (by positivity)
    linarith
  suffices H:∀ d:ℕ,∀ j l,(L- l).toNat= d→ à g L j l≤ V j l from
    fun j l=>H _ j l rfl
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd
    set k:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else à g L j' l' with hk
    have kb:∀ j' l',0≤ k j' l'∧ k j' l'≤ B:=by
      intro j' l'; simp only [hk]; split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ϱ hB qa qc L j' l'
    rw [ϛ hB qa qc L j l (fun a b=>(kb a b).1) (fun a b=>(kb a b).2)
        (fun _ _ _=>rfl)]
    refine Ä (ab (fun a b=>(kb a b).1) (fun a b=>(kb a b).2) ht0 htB j l
      (fun j' l' hr=>?_)) (step1 j l)
    simp only [hk,hht]
    split_ifs with h1
    · rfl
    · exact ih (L- l').toNat (by have:=hr.lt; omega) j' l' rfl
lemma dX {g V₁ V₂:ℕ→ ℤ→ ℝ} {L:ℤ} (hV₁:∀ j l,0≤ V₁ j l)
   (hV₂:∀ j l,0≤ V₂ j l) (h1:ϗ g V₁ L) (h2:ϗ g V₂ L) :
   ϗ g (fun j l=>min (V₁ j l) (V₂ j l)) L:=by
 intro j l
 obtain ⟨s1,l1⟩:=h1 j l
 obtain ⟨s2,l2⟩:=h2 j l
 have hs:Ò fun c:ℕ =>
      wP c* min (V₁ (j+1) (l+((c+2:ℕ):ℤ))) (V₂ (j+1) (l+((c+2:ℕ):ℤ))) :=
   Ò.of_nonneg_of_le (fun c=>Ã (ŵ c) (le_min (hV₁ _ _) (hV₂ _ _)))
      (fun c=>Á (Í _ _) (ŵ c)) s1
 refine ⟨hs,le_min ?_ ?_⟩
 · refine Ä (Ñ ?_ (hs.tsum_le_tsum (fun c=>Á
      (Í _ _) (ŵ c)) s1)) l1
   split_ifs
   · rfl
   · exact Á (Í _ _) (by norm_num)
 · refine Ä (Ñ ?_ (hs.tsum_le_tsum (fun c=>Á
      (Ì _ _) (ŵ c)) s2)) l2
   split_ifs
   · rfl
   · exact Á (Ì _ _) (by norm_num)
lemma dD {g:ℕ→ ℤ→ ℝ} {L:ℤ} {C:ℝ} (hg:∀ j l,g j l≤ C) :
  ϗ g (fun _ _=>C) L:=by
 intro j l
 refine ⟨ϊ.summable.mul_right C,?_⟩
 rw [tsum_mul_right,ϊ.tsum_eq]
 have:(if L < l+3 then g (j+1) (l+3) else C)≤ C:=by
  split_ifs
  · exact hg _ _
  · rfl
 linarith
lemma Ϻ {z:ℝ} (hz0:0≤ z) (hz:z < 2) :
   HasSum (fun c:ℕ=>â c* z^(c+2)) ((z/(2- z))^2):=by
 set r:=z/2 with hr
 have hr0:0≤ r:=by positivity
 have hr1:r < 1:=by rw [hr]; linarith
 have hn:‖r‖ < 1:=by rw [𝔆 hr0]; exact hr1
 have h1:=hasSum_coe_mul_geometric_of_norm_lt_one hn
 have h2:=hasSum_geometric_of_lt_one hr0 hr1
 have h3:=(h1.add h2).mul_left (r^2)
 refine Ž h3 (fun c=>?_) ?_
 · unfold â; rw [hr]; ring
 · have:(1:ℝ)- r≠0:=by linarith
   have h2z:(2:ℝ)- z≠0:=by linarith
   rw [hr]; field_simp; ring
end À
end Tao_Sec7Case2Fp

section Tao_Sec7Case2Lyap
open Finset Filter Topology
namespace À
lemma Ϯ {f:ℕ→ ℝ} {S:ℝ} (h:HasSum (fun c=>â c* f c) S) :
  HasSum (fun c=>wP c* f c) (S-1/4* f 1):=by
 have:=h.sub (hasSum_ite_eq 1 (1/4* f 1))
 refine Ž this (fun c=>?_) rfl
 unfold wP; split_ifs with hc
 · subst hc; rw [ag]; simp
 · simp
lemma dc {g V:ℕ→ ℤ→ ℝ} {L:ℤ}
  (hg:∀ j l,L < l+3→ g (j+1) (l+3)≤ V (j+1) (l+3))
  (qlq:∀ j l,∃ S,HasSum (fun c:ℕ=>â c* V (j+1) (l+((c+2:ℕ):ℤ))) S ∧
      S≤ V j l):ϗ g V L:=by
 intro j l
 obtain ⟨S,hS,hSle⟩:=qlq j l
 have hw:=Ϯ hS
 refine ⟨hw.summable,?_⟩
 rw [hw.tsum_eq]
 have e:V (j+1) (l+((1+2:ℕ):ℤ))= V (j+1) (l+3):=by norm_num
 rw [e]
 have:(if L < l+3 then g (j+1) (l+3) else V (j+1) (l+3))≤ V (j+1) (l+3):=by
  split_ifs with h
  · exact hg j l h
  · rfl
 linarith
def VJ (ρ j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ):ℝ :=
 (51/50:ℝ)^(10*((j:ℤ)- j₀)-3*(l- l₀)-7*(ρ:ℤ))
lemma bc (ρ j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ):0 < VJ ρ j₀ l₀ j l:=by
 unfold VJ; positivity
lemma k7 (ρ j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ) (c:ℕ) :
  VJ ρ j₀ l₀ (j+1) (l+((c+2:ℕ):ℤ)) =
      VJ ρ j₀ l₀ j l*((51/50:ℝ)^10*((50/51:ℝ)^3)^(c+2)):=by
 unfold VJ
 have hx:(51/50:ℝ)≠0:=by norm_num
 have e:10*(((j+1:ℕ):ℤ)- j₀)-3*(l+((c+2:ℕ):ℤ)- l₀)-7*(ρ:ℤ) =
      (10*((j:ℤ)- j₀)-3*(l- l₀)-7*(ρ:ℤ))+(10+(-3)*((c+2:ℕ):ℤ)):=by
  push_cast; ring
 rw [e,zpow_add₀ hx,zpow_add₀ hx,zpow_mul,Ê]
 congr 2
 rw [show ((50/51:ℝ)^3)=(51/50:ℝ)^(-3:ℤ) by norm_num]
lemma jM {g:ℕ→ ℤ→ ℝ} {L:ℤ} (ρ j₀:ℕ) (l₀:ℤ)
   (hg:∀ j l,g j l≤ VJ ρ j₀ l₀ j l):ϗ g (VJ ρ j₀ l₀) L:=by
 refine dc (fun j l _=>hg _ _) (fun j l=>?_)
 set z:ℝ:=(50/51:ℝ)^3
 have hz:=Ϻ (z:=z) (by positivity) (by norm_num [z])
 refine ⟨VJ ρ j₀ l₀ j l*((51/50:ℝ)^10*(z/(2- z))^2),?_,?_⟩
 · have:=(hz.mul_left ((51/50:ℝ)^10)).mul_left (VJ ρ j₀ l₀ j l)
   refine Ž this (fun c=>?_) (by ring)
   rw [k7]; ring
 · have h1:(51/50:ℝ)^10*(z/(2- z))^2≤1:=by norm_num [z]
   have:=bc ρ j₀ l₀ j l
   nlinarith
lemma eh {g:ℕ→ ℤ→ ℝ} (qa:∀ j l,0≤ g j l) (hg1:∀ j l,g j l≤1)
  (ρ j₀:ℕ) (l₀ L:ℤ) (hg:∀ j l,g j l≤ VJ ρ j₀ l₀ j l) :
  à g L j₀ l₀≤(51/50:ℝ)^(-(7*(ρ:ℤ))):=by
 have hS:=dX (fun a b=>(bc ρ j₀ l₀ a b).le) (fun _ _=>Ë)
  (jM (L:=L) ρ j₀ l₀ hg) (dD (C:=1) hg1)
 have:=a7 Ü qa hg1 (fun a b=>le_min (bc ρ j₀ l₀ a b).le Ë)
  (fun a b=>Ì _ _) hS j₀ l₀
 refine this.trans ((Í _ _).trans (le_of_eq ?_))
 unfold VJ; congr 1; ring
def VO (L:ℤ) (_j:ℕ) (l:ℤ):ℝ :=
 if L < l then 3*(26/25:ℝ)^(l- L) else 28
lemma eH (L:ℤ) (j:ℕ) (l:ℤ):0 < VO L j l:=by
 unfold VO; split_ifs <;> positivity
lemma iK (x:ℕ) :
    Ò (fun c:ℕ=>if x < c+2 then â c*(26/25:ℝ)^((c+2:ℤ)- x) else 0)
    ∧ ∑' c:ℕ,(if x < c+2 then â c*(26/25:ℝ)^((c+2:ℤ)- x) else 0) ≤
      ((x:ℝ)+1)*(1/2)^ x*(325/144):=by
  set y:ℝ:=26/25
  set F:ℕ→ ℝ:=fun c=>if x < c+2 then â c* y^((c+2:ℤ)- x) else 0 with hF
  have q6:(1:ℝ)≤ y:=by norm_num [y]
  have hF0:∀ c,0≤ F c:=fun c=>by
    simp only [hF]; split_ifs
    · exact Ã (Ō c) (by positivity)
    · rfl
  have qkc:∀ c,F c≤ â c* y^(c+2):=fun c=>by
    simp only [hF]; split_ifs
    · apply Á _ (Ō c)
      rw [← Ê]
      exact zpow_le_zpow_right₀ q6 (by push_cast; omega)
    · exact Ã (Ō c) (by positivity)
  have hFs:Ò F:=Ò.of_nonneg_of_le hF0 qkc
    (Ϻ (z:=y) (by positivity) (by norm_num [y])).summable
  refine ⟨hFs,?_⟩
  set r:ℝ:=y/2
  have hr0:0≤ r:=by positivity
  have hr1:r < 1:=by norm_num [r,y]
  have hG:HasSum (fun i:ℕ=>((i+1:ℕ):ℝ)* r^(i+1)) (325/144):=by
    have h:=hasSum_coe_mul_geometric_of_norm_lt_one (r:=r)
      (by rw [𝔆 hr0]; exact hr1)
    have h':=(hasSum_nat_add_iff' 1).mpr h
    simp only [Ģ,𝕑,𝓅,zero_mul,sub_zero] at h'
    have e:r/(1- r)^2=325/144:=by norm_num [r,y]
    rw [e] at h'; exact h'
  set k:=x-1
  have qfe:∀ c∈ 𝓁 k,F c=0:=by
    intro c hc
    simp only [𝓇] at hc
    simp only [hF]; rw [if_neg (by omega)]
  rw [← hFs.sum_add_tsum_nat_add k,𝔉 qfe,zero_add]
  have qf5:∀ n:ℕ,(1/2:ℝ)^ n* y^ n= r^ n:=by
    intro n; rw [← mul_pow]; congr 1; simp only [r]; ring
  have qh0:∀ c,x < c+2→ F c= â c* y^(c+2- x):=by
    intro c hc
    simp only [hF]; rw [if_pos hc,← Ê]
    congr 2; rw [𝒶 (by omega)]; push_cast; ring
  have hbd:∀ i:ℕ,F (i+ k)≤((x:ℝ)+1)*(1/2)^ x*(((i+1:ℕ):ℝ)* r^(i+1)):=by
    intro i
    rcases 𝒴 x with hx | hx
    · have hk0:k=0:=by simp only [k]; omega
      rw [hk0,add_zero,qh0 i (by omega)]
      unfold â
      have e:((i:ℝ)+1)*(1/2)^(i+2)* y^(i+2- x)=((i+1:ℕ):ℝ)* r^(i+2):=by
        rw [hx,Nat.sub_zero,È,qf5]; push_cast; ring
      rw [e,hx]
      simp only [𝓅,zero_add,pow_zero,one_mul]
      exact Á (pow_le_pow_of_le_one hr0 hr1.le (by omega)) (by positivity)
    · have hxk:x= k+1:=by simp only [k]; omega
      rw [qh0 (i+ k) (by omega),show i+ k+2- x= i+1 by omega]
      unfold â
      have e:(((i+ k:ℕ):ℝ)+1)*(1/2)^(i+ k+2)* y^(i+1) =
          ((i+ k+1:ℕ):ℝ)*((1/2)^ x* r^(i+1)):=by
        rw [show i+ k+2= x+(i+1) by omega,Ï,← qf5]; push_cast; ring
      rw [e]
      have h3:((i+ k+1:ℕ):ℝ)≤((x:ℝ)+1)*((i+1:ℕ):ℝ):=by
        rw [hxk]; push_cast; nlinarith
      have h4:0≤(1/2:ℝ)^ x* r^(i+1):=by positivity
      nlinarith
  have hs2:Ò fun i=>F (i+ k):=(summable_nat_add_iff k).mpr hFs
  calc ∑' i,F (i+ k)≤∑' i:ℕ,((x:ℝ)+1)*(1/2)^ x*(((i+1:ℕ):ℝ)* r^(i+1)) :=
        hs2.tsum_le_tsum hbd (hG.summable.mul_left _)
    _= _:=by rw [tsum_mul_left,hG.tsum_eq]
lemma jB {g:ℕ→ ℤ→ ℝ} {L:ℤ}
    (hg:∀ j l,L < l→ g j l≤(26/25:ℝ)^(l- L)):ϗ g (VO L) L:=by
 set y:ℝ:=26/25
 have q6:(1:ℝ)≤ y:=by norm_num [y]
 have hpp:=Ϻ (z:=y) (by positivity) (by norm_num [y])
 intro j l
 by_cases hl:L < l
 ·
    have hV:∀ c:ℕ,VO L (j+1) (l+((c+2:ℕ):ℤ)) =
        3* y^(l- L)* y^(c+2):=by
      intro c; unfold VO; rw [if_pos (by omega)]
      rw [È,← Ê,← zpow_add₀ (by norm_num [y])]; congr 2; ring
    have hS:HasSum (fun c:ℕ=>â c* VO L (j+1) (l+((c+2:ℕ):ℤ)))
        (3* y^(l- L)*(y/(2- y))^2):=by
      refine Ž (hpp.mul_left (3* y^(l- L))) (fun c=>?_) rfl
      rw [hV]; ring
    have hw:=Ϯ hS
    refine ⟨hw.summable,?_⟩
    rw [hw.tsum_eq,if_pos (by omega)]
    have hg3:=hg (j+1) (l+3) (by omega)
    have e3:(y:ℝ)^(l+3- L)= y^(l- L)* y^3:=by
      rw [← Ê,← zpow_add₀ (by norm_num [y])]; congr 1; push_cast; ring
    have e1:VO L (j+1) (l+((1+2:ℕ):ℤ))=3* y^(l- L)* y^3:=by
      rw [hV]
    rw [e1]
    have qb1:VO L j l=3* y^(l- L):=by unfold VO; rw [if_pos hl]
    rw [qb1]
    have hp:0 < (y:ℝ)^(l- L):=by positivity
    have num:1/4* y^3+3*((y/(2- y))^2-1/4* y^3)≤3:=by norm_num [y]
    rw [e3] at hg3
    have hm:=Á num hp.le
    calc 1/4* g (j+1) (l+3)+(3* y^(l- L)*(y/(2- y))^2 -
          1/4*(3* y^(l- L)* y^3))
        ≤ 1/4*(y^(l- L)* y^3)+(3* y^(l- L)*(y/(2- y))^2 -
          1/4*(3* y^(l- L)* y^3)) :=
          add_le_add_left (Á hg3 (by norm_num)) _
      _= y^(l- L)*(1/4* y^3+3*((y/(2- y))^2-1/4* y^3)):=by ring
      _≤ y^(l- L)*3:=hm
      _=3* y^(l- L):=by ring
 ·
    push Not at hl
    obtain ⟨x,hx⟩:∃ x:ℕ,L= l+ x:=⟨(L- l).toNat,by omega⟩
    set F:ℕ→ ℝ:=fun c=>if x < c+2 then â c* y^((c+2:ℤ)- x) else 0
      with hF
    obtain ⟨hFs,qkc⟩:=iK x
    set I:ℕ→ ℝ:=fun c=>if c+2≤ x then â c else 0 with hI
    have hI0:∀ c,0≤ I c:=fun c=>by simp only [hI]; split_ifs
                                   · exact Ō c
                                   · rfl
    have hIs:Ò I:=Ò.of_nonneg_of_le hI0 (fun c=>by
      simp only [hI]; split_ifs
      · rfl
      · exact Ō c) Κ
    have hJs:Ò fun c:ℕ=>if c= x then â c else 0 :=
      summable_of_ne_finset_zero (s:={x}) (fun c hc=>by simp at hc; simp [hc])
    have hIJ:∑' c,I c+ â x≤1:=by
      have h1:∑' c,(I c+ if c= x then â c else 0)≤∑' c,â c :=
        (hIs.add hJs).tsum_le_tsum (fun c=>by
          simp only [hI]; split_ifs with h1 h2 <;> [omega; simp; simp; simpa using Ō c])
          Κ
      rw [hIs.tsum_add hJs,tsum_ite_eq,Ν.tsum_eq] at h1
      exact h1
    have hV:∀ c:ℕ,â c* VO L (j+1) (l+((c+2:ℕ):ℤ))=28* I c+3* F c:=by
      intro c
      simp only [VO,hI,hF]
      by_cases hc:x < c+2
      · rw [if_pos (by omega),if_neg (by omega),if_pos hc]
        have:l+((c+2:ℕ):ℤ)- L=(c+2:ℤ)- x:=by rw [hx]; push_cast; ring
        rw [this]; ring
      · rw [if_neg (by omega),if_pos (by omega),if_neg hc]; ring
    have hS:HasSum (fun c:ℕ=>â c* VO L (j+1) (l+((c+2:ℕ):ℤ)))
        (28*∑' c,I c+3*∑' c,F c):=by
      have:=(hIs.hasSum.mul_left 28).add (hFs.hasSum.mul_left 3)
      exact Ž this (fun c=>(hV c).symm) rfl
    have hw:=Ϯ hS
    refine ⟨hw.summable,?_⟩
    rw [hw.tsum_eq]
    have qb1:VO L j l=28:=by unfold VO; rw [if_neg (by omega)]
    rw [qb1]
    have e1:VO L (j+1) (l+((1+2:ℕ):ℤ))= VO L (j+1) (l+3):=by norm_num
    rw [e1]
    have q4:(if L < l+3 then g (j+1) (l+3) else VO L (j+1) (l+3)) ≤
        VO L (j+1) (l+3):=by
      split_ifs with h
      · refine (hg _ _ h).trans ?_
        unfold VO; rw [if_pos h]
        have:(0:ℝ) < y^(l+3- L):=by positivity
        linarith
      · rfl
    have hpx:â x=((x:ℝ)+1)*(1/2)^ x*(1/4):=by
      unfold â; rw [Ï]; norm_num; ring
    have qd:0≤((x:ℝ)+1)*(1/2)^ x:=by positivity
    nlinarith
lemma aG {g:ℕ→ ℤ→ ℝ} {T:ℝ} (qa:∀ j l,0≤ g j l)
  (hgT:∀ j l,g j l≤ T) {L:ℤ} (hg:∀ j l,L < l→ g j l≤(26/25:ℝ)^(l- L)) :
  ∀ j l,l≤ L→ à g L j l≤28:=by
 set B:=max T 1
 have hB:1≤ B:=Æ _ _
 have qc:∀ j l,g j l≤ B:=fun j l=>(hgT j l).trans (Ç _ _)
 have h28:(0:ℝ)≤28* B:=by positivity
 have hS:=dX (fun a b=>(eH L a b).le) (fun _ _=>h28) (jB hg)
  (dD (C:=28* B) (fun j l=>by nlinarith [qc j l]))
 intro j l hl
 have:=a7 hB qa qc (fun a b=>le_min (eH L a b).le h28)
  (fun a b=>Ì _ _) hS j l
 refine this.trans ((Í _ _).trans (le_of_eq ?_))
 unfold VO; rw [if_neg (by omega)]
end À
end Tao_Sec7Case2Lyap

section Tao_Sec7Case2Num
open Finset Filter Topology Real
namespace À
def Gf (z:ℝ):ℝ:=1/4/(1-3/4* z)
lemma dn {z:ℝ} (hz0:0≤ z) (hz:z < 4/3) :
  HasSum (fun i=>g4 i* z^ i) (Gf z):=by
 have h:=(hasSum_geometric_of_lt_one (by positivity:(0:ℝ)≤3/4* z)
  (by linarith)).mul_left (1/4)
 refine Ž h (fun i=>?_) ?_
 · unfold g4; rw [mul_pow]; ring
 · unfold Gf; ring
lemma ba {z:ℝ} (hz:z < 4/3):0 < Gf z:=by
 unfold Gf; apply div_pos (by norm_num); linarith
lemma jN {A M:ℝ} (hA:0 < A) (hM:1≤ M) {t:ℝ} (ht:1≤ t) {Z:ℝ}
   (hZ:2* t≤ Z) {y:ℝ} (hy:1≤ y) :
   (M/ max (M- t) 1)^ A≤ 𝒝 (A* Z/ M)+ M^ A* y^(Z- M):=by
 have qq:0 < M:=by linarith
 have hmx:1≤ max (M- t) 1:=Æ _ _
 have e0:0≤ 𝒝 (A* Z/ M):=(𝒞 _).le
 have p0:0≤ M^ A* y^(Z- M):=by positivity
 by_cases h2:2* t≤ M
 · have hma:max (M- t) 1= M- t:=max_eq_left (by linarith)
   rw [hma]
   have qd:0 < M- t:=by linarith
   have h1:M/(M- t)≤1+2* t/ M:=by
      rw [div_le_iff₀ qd]
      have:(1+2* t/ M)*(M- t)= M+ t*(M-2* t)/ M:=by field_simp; ring
      rw [this]
      have:0≤ t*(M-2* t)/ M:=Õ (by nlinarith) qq.le
      linarith
   have h3:(M/(M- t))^ A≤(1+2* t/ M)^ A := 𝒹 (by positivity) h1 hA.le
   have h4:(1+2* t/ M)^ A≤ 𝒝 (2* t/ M)^ A:=by
      apply 𝒹 (by positivity) _ hA.le
      linarith [𝒰 (2* t/ M)]
   rw [← 𝔱] at h4
   have h5:𝒝 (2* t/ M* A)≤ 𝒝 (A* Z/ M):=by
      rw [𝒠,div_mul_eq_mul_div,Ø A Z]
      exact Å (by nlinarith) qq.le
   linarith
 · push Not at h2
   have hq:M/ max (M- t) 1≤ M:=div_le_self qq.le hmx
   have h3:(M/ max (M- t) 1)^ A≤ M^ A := 𝒹 (by positivity) hq hA.le
   have h4:(1:ℝ)≤ y^(Z- M):=𝕵 hy (by linarith)
   have:M^ A≤ M^ A* y^(Z- M):=by
      have:=𝒡 qq A
      nlinarith
   linarith
lemma ki {u y:ℝ} (hu:1≤ u) (huy:u≤ y) (hy:1 < y) (o:ℕ) :
  u^ o≤1+(u-1)/(y-1)* y^ o:=by
 have h1:u^ o-1=(∑ i∈ range o,u^ i)*(u-1):=(geom_sum_mul u o).symm
 have h2:y^ o-1=(∑ i∈ range o,y^ i)*(y-1):=(geom_sum_mul y o).symm
 have h3:∑ i∈ range o,u^ i≤∑ i∈ range o,y^ i := 𝒭 fun i _=>pow_le_pow_left₀ (by linarith) huy i
 have q6:0 < y-1:=by linarith
 have h4:(u-1)/(y-1)* y^ o=(u-1)*(∑ i∈ range o,y^ i)+(u-1)/(y-1):=by
  have:y^ o=(∑ i∈ range o,y^ i)*(y-1)+1:=by linarith
  rw [this]; field_simp
 have h5:0≤(u-1)/(y-1):=Õ (by linarith) q6.le
 rw [h4]
 nlinarith
def Ŭ (A M s:ℝ):ℝ:=𝒝 (A*(s+1)/ M)* Gf (𝒝 (2* A/ M))
def Ż (A M s:ℝ):ℝ :=
 Ŭ A M s*(𝒝 (A/ M)-1)/(26/25-1) +
  M^ A*(26/25:ℝ)^(s+1- M)* Gf ((26/25)^2)
lemma fl:Tendsto (fun M:ℝ=>(𝒜 M^2)⁻¹) atTop (𝓝 0) :=
 tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num:(2:ℕ)≠0)).comp
  𝔕)
lemma gA {A κ:ℝ} (hA:0 < A) (hκ:0 < κ) :
  ∃ M₁:ℝ,∀ M:ℝ,M₁≤ M→1≤ M∧ 𝒝 (2* A/ M) < 4/3 ∧
    𝒝 (A/ M)≤26/25∧∀ s:ℝ,0≤ s→ s≤ M/ 𝒜 M^2 →
        0 < Ż A M s∧ Ŭ A M s+28* Ż A M s≤1+ κ:=by
 set y:ℝ:=26/25
 have q6:(1:ℝ) < y:=by norm_num [y]
 have hly:0 < 𝒜 y:=𝒦 q6
 set σ:ℝ→ ℝ:=fun M=>M/ 𝒜 M^2 with hσ
 have ä:Tendsto (fun M:ℝ=>M⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
 have h1:Tendsto (fun M:ℝ=>A*(σ M+1)/ M) atTop (𝓝 0):=by
  have:Tendsto (fun M:ℝ=>A*((𝒜 M^2)⁻¹+ M⁻¹)) atTop (𝓝 (A*(0+0))) :=
    (fl.add ä).const_mul A
  simp only [add_zero,mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  simp only [hσ]; field_simp
 have qhn:Tendsto (fun M:ℝ=>𝒝 (A*(σ M+1)/ M)) atTop (𝓝 1):=by
  have:=(𝔇.tendsto 0).comp h1; rwa [𝓯] at this
 have h2A:Tendsto (fun M:ℝ=>𝒝 (2* A/ M)) atTop (𝓝 1):=by
  have h:Tendsto (fun M:ℝ=>2* A* M⁻¹) atTop (𝓝 (2* A*0)):=ä.const_mul _
  rw [mul_zero] at h
  have:=(𝔇.tendsto 0).comp h
  rw [𝓯] at this
  exact this.congr (fun M=>by simp [div_eq_mul_inv])
 have hA1:Tendsto (fun M:ℝ=>𝒝 (A/ M)) atTop (𝓝 1):=by
  have h:Tendsto (fun M:ℝ=>A* M⁻¹) atTop (𝓝 (A*0)):=ä.const_mul _
  rw [mul_zero] at h
  have:=(𝔇.tendsto 0).comp h
  rw [𝓯] at this
  exact this.congr (fun M=>by simp [div_eq_mul_inv])
 have hG:Tendsto (fun M:ℝ=>Gf (𝒝 (2* A/ M))) atTop (𝓝 1):=by
  have:Tendsto (fun M:ℝ=>1/4/(1-3/4* 𝒝 (2* A/ M))) atTop
        (𝓝 (1/4/(1-3/4*1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (h2A.const_mul _)) (by norm_num)
  norm_num at this ⊢
  exact this
 have hal:Tendsto (fun M=>Ŭ A M (σ M)) atTop (𝓝 1):=by
  have:=qhn.mul hG; rw [mul_one] at this; exact this
 have q3:Tendsto (fun M:ℝ=>y*(M^ A* 𝒝 (-(𝒜 y/2)* M))) atTop
    (𝓝 0):=by
  have:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A (𝒜 y/2)
    (by positivity)).const_mul y
  rwa [mul_zero] at this
 have qp2:∀ᶠ M in atTop,σ M+1- M≤1- M/2:=by
  have hl:∀ᶠ M:ℝ in atTop,2≤ 𝒜 M^2 :=
    ((tendsto_pow_atTop (by norm_num:(2:ℕ)≠0)).comp 𝔕).eventually
        (eventually_ge_atTop 2)
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with M hM qq
  simp only [hσ]
  have:M/ 𝒜 M^2≤ M/2:=div_le_div_of_nonneg_left qq.le (by norm_num) hM
  linarith
 have qj:Tendsto (fun M:ℝ=>M^ A* y^(σ M+1- M)) atTop (𝓝 0):=by
  refine squeeze_zero' ?_ ?_ q3
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
    positivity
  · filter_upwards [qp2,eventually_gt_atTop (0:ℝ)] with M hM qq
    have h1:y^(σ M+1- M)≤ y^(1- M/2) := 𝒣 q6.le hM
    have h2:y^(1- M/2)= y* 𝒝 (-(𝒜 y/2)* M):=by
        rw [𝖃 (by norm_num [y]),𝔒,𝒷 (by norm_num [y])]
        rw [div_eq_mul_inv,← 𝓴]; congr 1; ring_nf
    rw [h2] at h1
    have:=𝒡 qq A
    nlinarith
 have hbe:Tendsto (fun M=>Ż A M (σ M)) atTop (𝓝 0):=by
  have:=((hal.mul (hA1.sub (tendsto_const_nhds (x:=(1:ℝ))))).div_const (26/25-1)).add
    (qj.mul_const (Gf ((26/25)^2)))
  simp only [sub_self,mul_zero,zero_div,zero_mul,add_zero] at this
  exact this
 have hf:Tendsto (fun M=>Ŭ A M (σ M)+28* Ż A M (σ M)) atTop (𝓝 1):=by
  have:=hal.add (hbe.const_mul 28); rwa [mul_zero,add_zero] at this
 have ev:=(((hf.eventually (gt_mem_nhds (show (1:ℝ) < 1+ κ by linarith))).and
  (h2A.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num)))).and
  (hA1.eventually (ge_mem_nhds (show (1:ℝ) < 26/25 by norm_num)))).and
  (eventually_ge_atTop (1:ℝ))
 obtain ⟨M₁,hM₁⟩:=eventually_atTop.1 ev
 refine ⟨M₁,fun M hM=>?_⟩
 obtain ⟨⟨⟨hfM,h43⟩,hyM⟩,hM1⟩:=hM₁ M hM
 refine ⟨hM1,h43,hyM,fun s qn hsσ=>?_⟩
 have qq:0 < M:=by linarith
 have hGp:=ba h43
 have hGy:0 < Gf ((26/25:ℝ)^2):=ba (by norm_num)
 have heA:1≤ 𝒝 (A/ M):=𝓬 (by positivity)
 have qgs:Ŭ A M s≤ Ŭ A M (σ M):=by
  unfold Ŭ
  apply Â _ hGp.le
  rw [𝒠]
  apply Å _ qq.le
  exact Á (by simp only [hσ]; linarith) hA.le
 have qpg:0 < Ŭ A M s:=mul_pos (𝒞 _) hGp
 have hmono_be:Ż A M s≤ Ż A M (σ M):=by
  unfold Ż
  have hx:0≤(𝒝 (A/ M)-1)/(26/25-1):=Õ (by linarith) (by norm_num)
  have e1:∀ s',Ŭ A M s'*(𝒝 (A/ M)-1)/(26/25-1) =
        Ŭ A M s'*((𝒝 (A/ M)-1)/(26/25-1)):=fun s'=>by ring
  rw [e1,e1]
  have h2:(26/25:ℝ)^(s+1- M)≤(26/25:ℝ)^(σ M+1- M) := 𝒣 (by norm_num) (by simp only [hσ]; linarith)
  have hMA:0 < M^ A:=𝒡 qq A
  have:=Á h2 hMA.le
  have:=Â qgs hx
  nlinarith
 have qps:0 < Ż A M s:=by
  unfold Ż
  have:0≤ Ŭ A M s*(𝒝 (A/ M)-1)/(26/25-1) :=
    Õ (Ã qpg.le (by linarith)) (by norm_num)
  have:0 < M^ A*(26/25:ℝ)^(s+1- M)* Gf ((26/25)^2):=by positivity
  linarith
 refine ⟨qps,?_⟩
 linarith
end À
end Tao_Sec7Case2Num

section Tao_Sec7Case2
open Finset Filter Topology
namespace À
section geometry
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
lemma eK {k b:ℕ} (h:10* k≤3* b):9^ k≤2^ b:=by
 have h1:(9^ k)^3≤(2^ b)^3:=by
  rw [← pow_mul,← pow_mul]
  calc 9^(k*3)=729^ k:=by rw [pow_mul']; norm_num
      _≤1024^ k:=𝔈 (by norm_num) k
      _=2^(10* k):=by rw [pow_mul]; norm_num
      _≤2^(b*3):=𝓄 (by norm_num) (by omega)
 exact (𝕍 (by norm_num)).mp h1
lemma iU (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) {ρ:ℕ} (hρ:1≤ ρ)
  (qi:(18:ℝ)^ ρ* ε≤1/100) {j:ℕ} {l:ℤ} (hp:ò n ε ξ j l) {j':ℕ} {l':ℤ}
  (qp:j < j') (hl1:(ì n ε ξ (j,l)).2 < l')
  (hl2:l'≤(ì n ε ξ (j,l)).2+ ρ)
  (hJ:¬ ((7* ρ:ℤ)≤10*((j':ℤ)- j)-3*(l'- l))):ù n ε ξ j' l':=by
 have hε:ε≤1/4:=by
  have:(1:ℝ)≤18^ ρ:=Ù (by norm_num)
  nlinarith
 obtain ⟨hc, -, -⟩:=av hn hξ qb hε (p:=(j,l)) hp
 set c:=ì n ε ξ (j,l) with qc9
 obtain ⟨a0,b0,qb0,qz⟩:=aC hn hξ qb hρ qi (p:=(j,l)) hp
 rw [← qc9] at qb0 qz
 simp only [Prod.mk.injEq] at qb0
 obtain ⟨hja,hlb⟩:=qb0
 obtain ⟨a,rfl⟩:∃ a:ℕ,j'= j+ a:=⟨j'- j,by omega⟩
 set d:=min a ρ with hd
 have hda:d≤ a:=Í _ _
 have hdρ:d≤ ρ:=Ì _ _
 have h9:9^(a- d)≤2^ b0:=by
  rcases le_or_gt a ρ with h | h
  · rw [show a- d=0 by omega]; exact 𝕱
  · apply eK
    have:d= ρ:=by omega
    push_cast at hJ
    omega
 have hq':Ť n ε ξ c (c.1+(a0+(a- d)),c.2-(0:ℕ)):=by
  refine ⟨a0+(a- d),0,rfl,Ä ?_ qz⟩
  have hnb:=ź n ξ c.1 c.2
  have h9':((9^(a- d):ℕ):ℝ)≤((2^ b0:ℕ):ℝ):=by exact_mod_cast h9
  push_cast at h9' ⊢
  try rw [mul_one]
  try rw [Ï]
  have:(0:ℝ)≤9^ a0:=by positivity
  have:=Â (Á h9' this) hnb
  linarith
 have qb9:=(an hn hξ qb qi hc hq').2
 simp only at qb9
 have hj1:1≤ j:=hp.1
 have hcl:¬ Ť n ε ξ c (j+ a,l'):=by
  rintro ⟨a1,b1,he, -⟩
  simp only [Prod.mk.injEq] at he
  omega
 have hw:=aT hc qb qi (q:=(j+ a,l')) (by simp only; omega)
  (by simp only; omega) hcl ⟨_,hq',by simp only; push_cast; rw [abs_le]; constructor <;> omega,
    by simp only; push_cast; rw [abs_le]; constructor <;> omega⟩
 exact ϝ.mpr ⟨by omega,by omega,hw⟩
end geometry
section whiteprob
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
open Classical in
lemma dZ (hn : 1 ≤ n) (hξ : ¬ 3 ∣ ξ.val) (qb : 0 < ε) {ρ : ℕ} (hρ : 121 ≤ ρ)
    (qi:(18:ℝ)^ ρ* ε≤1/100) {j:ℕ} {l:ℤ} (hp:ò n ε ξ j l) :
    1 / 2 ≤ à (fun j' l' => if ù n ε ξ j' l' then (1 : ℝ) else 0)
      (ì n ε ξ (j,l)).2 j l:=by
  set L:=(ì n ε ξ (j,l)).2 with hL
  have hρ1:1≤ ρ:=by omega
  obtain ⟨a0,b0,qb0, -⟩:=aC hn hξ qb hρ1 qi (p:=(j,l)) hp
  simp only [Prod.mk.injEq] at qb0
  have hlL:l≤ L:=by rw [hL]; omega
  set y:ℝ:=26/25 with hy
  have q6:(1:ℝ)≤ y:=by norm_num [y]
  set E:ℕ→ ℤ→ ℝ:=fun j' l'=>if ù n ε ξ j' l' then (1:ℝ) else 0 with hE
  set Y:ℕ→ ℤ→ ℝ:=fun j' l'=>min (y^(l'- L)) (y^ ρ) with hY
  set Jf : ℕ → ℤ → ℝ := fun j' l' =>
    if (7* ρ:ℤ)≤10*((j':ℤ)- j)-3*(l'- l) then (1:ℝ) else 0 with hJf
  set c:ℝ:=(y^ ρ)⁻¹ with hc
  have hyρ:(0:ℝ) < y^ ρ:=by positivity
  have qt:0≤ c:=by positivity
  have hE0:∀ a b,0≤ E a b:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  have hE1:∀ a b,E a b≤1:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  have hJ0:∀ a b,0≤ Jf a b:=fun a b=>by simp only [hJf]; split_ifs <;> norm_num
  have hJ1:∀ a b,Jf a b≤1:=fun a b=>by simp only [hJf]; split_ifs <;> norm_num
  have hY0:∀ a b,0≤ Y a b:=fun a b=>le_min (by positivity) hyρ.le
  have hYT:∀ a b,Y a b≤ y^ ρ:=fun a b=>Ì _ _
  have qpf:1≤ y^ ρ:=Ù q6
  have qdv:∀ a b,0≤ c* Y a b:=fun a b=>Ã qt (hY0 a b)
  have qgu:∀ a b,c* Y a b≤1:=fun a b=>by
    have:=Á (hYT a b) qt
    rwa [hc,inv_mul_cancel₀ hyρ.ne'] at this
  have qdx : à (fun _ _ => (1 : ℝ)) L j l ≤
      à (fun j' l'=>E j' l'+(c* Y j' l'+ Jf j' l')) L j l:=by
    refine bE Ü (fun _ _=>Ë) (fun _ _=>Ü)
      (by norm_num:(1:ℝ)≤3) (fun a b=>Ô (hE0 a b) (Ô (qdv a b) (hJ0 a b)))
      (fun a b=>by linarith [hE1 a b,qgu a b,hJ1 a b]) L j l (fun j' l' hr=>?_)
    obtain ⟨hl',qp, -⟩:=hr
    by_cases hJ:(7* ρ:ℤ)≤10*((j':ℤ)- j)-3*(l'- l)
    · have:Jf j' l'=1:=by simp only [hJf]; rw [if_pos hJ]
      linarith [hE0 j' l',qdv j' l']
    · by_cases ho:l'≤ L+ ρ
      · have hw:=iU hn hξ qb hρ1 qi hp qp hl' ho hJ
        have:E j' l'=1:=by simp only [hE]; rw [if_pos hw]
        linarith [qdv j' l',hJ0 j' l']
      · push Not at ho
        have h1:y^ ρ≤ y^(l'- L):=by
         rw [← Ê]; exact zpow_le_zpow_right₀ q6 (by omega)
        have:c* Y j' l'=1:=by
         simp only [hY]; rw [min_eq_right h1,hc,inv_mul_cancel₀ hyρ.ne']
        linarith [hE0 j' l',hJ0 j' l']
  rw [ew,b7 Ü hE0 hE1 (by norm_num:(1:ℝ)≤2)
      (fun a b=>Ô (qdv a b) (hJ0 a b)) (fun a b=>by linarith [qgu a b,hJ1 a b]),
    b7 Ü qdv qgu Ü hJ0 hJ1,b8 qpf hY0 hYT qt] at qdx
  have hYb:à Y L j l≤28 :=
    aG hY0 hYT (fun _ _ _=>Í _ _) j l hlL
  have hJb:à Jf L j l≤(51/50:ℝ)^(-(7*(ρ:ℤ))):=by
    refine eh hJ0 hJ1 ρ j l L (fun j' l'=>?_)
    simp only [hJf]; split_ifs with h
    · unfold VJ; exact one_le_zpow₀ (by norm_num) (by omega)
    · exact (bc _ _ _ _ _).le
  have hn1:c*28≤1/4:=by
    have:(112:ℝ)≤ y^ ρ:=Ä (by norm_num [y]) (pow_le_pow_right₀ q6 hρ)
    rw [hc,inv_mul_le_iff₀ hyρ]; linarith
  have hn2 : (51 / 50 : ℝ) ^ (-(7 * (ρ : ℤ))) ≤ 1 / 4 := by
    rw [zpow_neg,show (7*(ρ:ℤ))=((7* ρ:ℕ):ℤ) by push_cast; ring,Ê]
    have:(4:ℝ)≤(51/50)^(7* ρ) :=
      Ä (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega:80≤7* ρ))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have:=Á hYb qt
  linarith
end whiteprob
lemma jP {A M s:ℝ} (hA:0 < A) (hM:1≤ M) (h43:𝒝 (2* A/ M) < 4/3)
    (hyM:𝒝 (A/ M)≤26/25) {a o:ℕ} (hao:2*(a:ℝ)+1≤ s+ o) :
    Ò (fun i:ℕ=>g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A) ∧
    ∑' i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A ≤
      Ŭ A M s+ Ż A M s*(26/25:ℝ)^ o:=by
   set y:ℝ:=26/25 with hy
   have q6:(1:ℝ) < y:=by norm_num [y]
   have hy0:(0:ℝ) < y:=by norm_num [y]
   have qq:0 < M:=by linarith
   set u:=𝒝 (A/ M) with hu
   set z:=𝒝 (2* A/ M) with hz
   have hu1:1≤ u:=𝓬 (by positivity)
   set P1:ℝ:=𝒝 (A*(s+1)/ M)* u^ o
   set P2:ℝ:=M^ A* y^(s+1- M)* y^ o
   have hG1:=dn (z:=z) (by positivity) h43
   have hG2:=dn (z:=y^2) (by positivity) (by norm_num [y])
   have hP:HasSum (fun i:ℕ=>g4 i*(P1* z^ i+ P2*(y^2)^ i))
      (P1* Gf z+ P2* Gf (y^2)):=by
    refine Ž ((hG1.mul_left P1).add (hG2.mul_left P2)) (fun i=>by ring) rfl
   have qj:∀ i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A ≤
      g4 i*(P1* z^ i+ P2*(y^2)^ i):=by
    intro i
    apply Á _ (ť i)
    have hrb:=jN hA hM (t:=((a+ i+1:ℕ):ℝ)) (by push_cast; linarith)
      (Z:=s+ o+2* i+1) (by push_cast; linarith) q6.le
    refine hrb.trans (le_of_eq ?_)
    congr 1
    · simp only [P1,hu,hz]
      rw [← 𝓛,← 𝓛,← 𝒯,← 𝒯]
      congr 1; field_simp; ring
    · simp only [P2]
      have e:s+ o+2* i+1- M=(s+1- M)+((2* i:ℕ):ℝ)+(o:ℝ):=by
         push_cast; ring
      rw [e,𝓃 hy0,𝓃 hy0,𝒨,𝒨,
         pow_mul]
      ring
   have qn:Ò fun i:ℕ=>g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A :=
    Ò.of_nonneg_of_le (fun i=>Ã (ť i) (by positivity)) qj hP.summable
   refine ⟨qn,(qn.tsum_le_tsum qj hP.summable).trans ?_⟩
   rw [hP.tsum_eq]
   have hch:=ki hu1 hyM q6 o
   have qor:=ba h43
   have hE:0 < 𝒝 (A*(s+1)/ M):=𝒞 _
   have:P1* Gf z≤ Ŭ A M s+ Ŭ A M s*(u-1)/(y-1)* y^ o:=by
    simp only [P1,Ŭ]
    rw [← hz]
    have:=Á hch (mul_pos hE qor).le
    calc 𝒝 (A*(s+1)/ M)* u^ o* Gf z
         = 𝒝 (A*(s+1)/ M)* Gf z* u^ o:=by ring
      _≤ 𝒝 (A*(s+1)/ M)* Gf z*(1+(u-1)/(y-1)* y^ o):=this
      _= _:=by ring
   have e2:Ż A M s* y^ o= Ŭ A M s*(u-1)/(y-1)* y^ o+ P2* Gf (y^2):=by
    simp only [Ż,P2]; ring
   rw [e2]; linarith
set_option maxHeartbeats 1000000 in
lemma kn {ε : ℝ} (qb : 0 < ε) (qi : (18 : ℝ) ^ 121 * ε ≤ 1 / 100) : cf ε := by
  classical
  intro A hA
  set κ:=1- 𝒝 (-ε^3) with qid
  have hκ:0 < κ:=by
    have:𝒝 (-ε^3) < 1:=Real.exp_lt_one_iff.mpr (by have:=pow_pos qb 3; linarith)
    linarith
  obtain ⟨M₁,hM₁⟩:=gA hA (κ:=κ/2) (by positivity)
  refine ⟨⌈M₁⌉₊,fun n hn ξ hξ m hm qr K hK l hj hP=>?_⟩
  obtain ⟨hB,hs⟩:=hP
  set j:=n/2-(m+1) with qe3
  set M:ℝ:=(m:ℝ)+1 with qa0
  have hMM:M₁≤ M:=by
    have h1:=𝓎 M₁
    have h2:((⌈M₁⌉₊:ℕ):ℝ)≤ m:=by exact_mod_cast hm
    linarith
  obtain ⟨hM1,h43,hyM,qds⟩:=hM₁ M hMM
  have qq:0 < M:=by linarith
  set L:=(ì n ε ξ (j,l)).2 with hL
  obtain ⟨a0,b0,qb0, -⟩:=aC hn hξ qb (by norm_num:1≤121) qi
    (p:=(j,l)) hB
  simp only [Prod.mk.injEq] at qb0
  have hlb:l= L- b0:=by rw [hL]; omega
  have qo3:Ε n ε ξ j l= b0:=by unfold Ε; rw [← hL]; omega
  set s:ℝ:=(b0:ℝ) with qa1
  have hsσ:s≤ M/ 𝒜 M^2:=by
    have:=hs; rw [qo3] at this; push_cast at this; exact this
  obtain ⟨hβ,qa4⟩:=qds s (𝓆 _) hsσ
  set α:=Ŭ A M s with hα
  set β:=Ż A M s with hβdef
  have hK1:=bn hK
  have qz:0≤ K:=by linarith
  have qcp : ∀ j', 0 < mw n j' ^ (-A) ∧ mw n j' ^ (-A) ≤ 1 := fun j' =>
    ⟨𝒡 (Α n j') _, 𝓘 (aU n j') (by linarith)⟩
  set F':ℕ→ ℝ:=fun j'=>∑' i,g4 i* mw n (j'+ i+1)^(-A) with hF'
  have qp5:∀ j',HasSum (fun i=>g4 i* mw n (j'+ i+1)^(-A)) (F' j'):=fun j' =>
    (𝒮 (fun i=>(qcp _).1.le) (fun i=>(qcp _).2)).hasSum
  have qez : ∀ j', 0 ≤ F' j' ∧ F' j' ≤ 1 := fun j' =>
    ⟨Ú fun i=>Ã (ť i) (qcp _).1.le,
      by have:=hasSum_le (fun i=>Á (qcp (j'+ i+1)).2 (ť i))
           (qp5 j') (ϡ.mul_right 1)
         linarith⟩
  set wf : ℕ → ℤ → ℝ := fun j' l' => if ù n ε ξ j' l' then 𝒝 (-ε ^ 3) else 1
    with hwf
  have qe7:∀ a b,0≤ wf a b∧ wf a b≤1:=fun a b=>by
    simp only [hwf]; split_ifs
    · exact ⟨(𝒞 _).le,by linarith⟩
    · exact ⟨Ë,Ü⟩
  set g:ℕ→ ℤ→ ℝ:=fun j' l'=>wf j' l'*(K* F' j') with hg
  have qa:∀ a b,0≤ g a b:=fun a b =>
    Ã (qe7 a b).1 (Ã qz (qez a).1)
  have qc : ∀ a b, g a b ≤ K := fun a b => by
    have h1:K* F' a≤ K:=by
      have:=Á (qez a).2 qz; linarith
    have h2:0≤ K* F' a:=Ã qz (qez a).1
    have:=Â (qe7 a b).2 h2
    simp only [hg]; linarith
  have qeb : ø n ε ξ j l ≤ à g L j l := by
    refine dT qb.le ξ hK1 qa qc L _ j l rfl (fun j' qp l' _=>?_)
    set f:ℕ→ ℝ:=fun j''=>K* mw n j''^(-A) with hf
    have qy:∀ i,0≤ f i:=fun i=>Ã qz (qcp i).1.le
    have hfB:∀ i,f i≤ K:=fun i=>by
      have:=Á (qcp i).2 qz; simp only [hf]; linarith
    have h1:=dw qb.le ξ qy hfB j'
      (fun j'' qfd l''=>bB hK qr j'' (by omega) l'') l'
    have h2:∑' i,g4 i* f (j'+ i+1)= K* F' j':=by
      simp only [hf,hF']; rw [← tsum_mul_left]; congr 1; funext i; ring
    rw [h2] at h1
    have:Qf n ε ξ j' l'= wf j' l'* ø n ε ξ j' l':=rfl
    rw [this]
    exact Á h1 (qe7 j' l').1
  have hQ:Qf n ε ξ j l= ø n ε ξ j l:=by
    have hW:¬ ù n ε ξ j l:=fun h=>(ϝ.mp h).2.2 hB
    simp [Qf,hW]
  have qdm:mw n j= M:=by
    have:=ap qr 0; simp only [add_zero,𝓅,sub_zero] at this
    rw [this]; apply max_eq_left; have:(0:ℝ)≤ m:=by positivity
    linarith
  rw [qdm,hQ]
  have hMA:0 < M^ A:=𝒡 qq A
  set y:ℝ:=26/25 with hy
  have q6:(1:ℝ)≤ y:=by norm_num [y]
  set E:ℕ→ ℤ→ ℝ:=fun j' l'=>if ù n ε ξ j' l' then (1:ℝ) else 0 with hE
  have hE0:∀ a b,0≤ E a b:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  have hE1:∀ a b,E a b≤1:=fun a b=>by simp only [hE]; split_ifs <;> norm_num
  set T:ℝ:=M^ A/ β with hT
  have hT0:0≤ T:=by positivity
  set Y:ℕ→ ℤ→ ℝ:=fun j' l'=>min (y^(l'- L)) T with hY
  have hY0:∀ a b,0≤ Y a b:=fun a b=>le_min (by positivity) hT0
  have hYT:∀ a b,Y a b≤ T:=fun a b=>Ì _ _
  have hEb:1/2≤ à E L j l:=dZ hn hξ qb Ü qi hB
  have hYb:à Y L j l≤28 :=
    aG hY0 hYT (fun _ _ _=>Í _ _) j l (by omega)
  have hα0:0≤ α:=(mul_pos (𝒞 _) (ba h43)).le
  set c1:ℝ:=K* κ/ M^ A
  set c2:ℝ:=K* α/ M^ A
  set c3:ℝ:=K* β/ M^ A
  have q4:0≤ c1:=by positivity
  have hc2:0≤ c2:=by positivity
  have hc3:0≤ c3:=by positivity
  set BT:ℝ:=max T 1
  have hBT:1≤ BT:=Æ _ _
  have qhe:∀ a b,Y a b≤ BT:=fun a b=>(hYT a b).trans (Ç _ _)
  have qe6 : à (fun j' l' => g j' l' + c1 * E j' l') L j l ≤
      à (fun j' l'=>c2*1+ c3* Y j' l') L j l:=by
    refine bE (B:=K+ c1+1) (B':=c2+ c3* BT+1) (by linarith)
      (fun a b=>Ô (qa a b) (Ã q4 (hE0 a b)))
      (fun a b=>by
        have:=Á (hE1 a b) q4; linarith only [this,qc a b])
      (by have:=Ã hc3 (Ä Ë hBT); linarith only [this,hc2])
      (fun a b=>Ô (by positivity) (Ã hc3 (hY0 a b)))
      (fun a b=>by
        have:=Á (qhe a b) hc3; linarith only [this])
      L j l (fun j' l' hr=>?_)
    obtain ⟨hl',qp,qcn⟩:=hr
    obtain ⟨a,rfl⟩:∃ a:ℕ,j'= j+ a:=⟨j'- j,by omega⟩
    obtain ⟨o,ho⟩:∃ o:ℕ,l'= L+ o:=⟨(l'- L).toNat,by omega⟩
    have hao:2*(a:ℝ)+1≤ s+ o:=by
      have:2*(a:ℤ)+1≤ b0+ o:=by push_cast at qcn; omega
      simp only [qa1]; exact_mod_cast this
    have hRf : M ^ A * F' (j + a) =
        ∑' i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A:=by
      simp only [hF']
      rw [← tsum_mul_left]; congr 1; funext i
      rw [show j + a + i + 1 = n / 2 - (m + 1) + (a + i + 1) by omega, ap qr, 𝔩 qq.le (by positivity),𝒾 (by positivity)]
      push_cast; ring
    obtain ⟨hsR,qn9⟩:=jP hA hM1 h43 hyM hao
    set Rf:=∑' i:ℕ,g4 i*(M/ max (M-((a+ i+1:ℕ):ℝ)) 1)^ A with hRfdef
    have hR1 : 1 ≤ Rf := by
      have := hasSum_le (fun i => Á (show (1 : ℝ) ≤
          (M / max (M - ((a + i + 1 : ℕ) : ℝ)) 1) ^ A from 𝕵 (by
            rw [le_div_iff₀ (by positivity)]; simp only [one_mul]
            exact max_le (by have:(0:ℝ)≤((a+ i+1:ℕ):ℝ):=by positivity
                             linarith) hM1) hA.le) (ť i))
        (ϡ.mul_right 1) hsR.hasSum
      linarith
    have hRM : Rf ≤ M ^ A := by
      have := hasSum_le (fun i => Á (show
          (M / max (M - ((a + i + 1 : ℕ) : ℝ)) 1) ^ A ≤ M ^ A from 𝒹
            (by positivity) (div_le_self qq.le (Æ _ _)) hA.le) (ť i))
        hsR.hasSum (ϡ.mul_right (M^ A))
      linarith
    have hYo:Y (j+ a) l'= min (y^ o) T:=by
      simp only [hY]; rw [ho,show L+(o:ℤ)- L=(o:ℤ) by ring,Ê]
    have hRY:Rf≤ α+ β* Y (j+ a) l':=by
      rw [hYo]
      rcases le_total (y^ o) T with h | h
      · rw [min_eq_left h]; exact qn9
      · rw [min_eq_right h,hT,mul_div_cancel₀ _ hβ.ne']; linarith
    rw [← mul_le_mul_iff_of_pos_left hMA]
    have eL : M ^ A * (g (j + a) l' + c1 * E (j + a) l') =
        K*(wf (j+ a) l'* Rf+ κ* E (j+ a) l'):=by
      simp only [hg,c1]; rw [← hRf]; field_simp
    have eR:M^ A*(c2*1+ c3* Y (j+ a) l')= K*(α+ β* Y (j+ a) l'):=by
      simp only [c2,c3]; field_simp
    rw [eL,eR]
    apply Á _ qz
    refine Ä ?_ hRY
    by_cases hw:ù n ε ξ (j+ a) l'
    · have e1:wf (j+ a) l'= 𝒝 (-ε^3):=by simp only [hwf]; rw [if_pos hw]
      have e2:E (j+ a) l'=1:=by simp only [hE]; rw [if_pos hw]
      rw [e1,e2,qid]
      have he1:𝒝 (-ε^3)≤1:=by linarith only [hκ,qid]
      have:=Á hR1 (sub_nonneg.mpr he1)
      linarith only [this]
    · have e1:wf (j+ a) l'=1:=by simp only [hwf]; rw [if_neg hw]
      have e2:E (j+ a) l'=0:=by simp only [hE]; rw [if_neg hw]
      rw [e1,e2]; linarith only
  rw [b7 hK1 qa qc (by linarith:(1:ℝ)≤ c1+1) (fun a b=>Ã q4 (hE0 a b))
      (fun a b=>by have:=Á (hE1 a b) q4; linarith),
    b8 Ü hE0 hE1 q4,
    b7 (by linarith : (1 : ℝ) ≤ c2 + 1) (fun _ _ => by positivity)
      (fun _ _=>by linarith)
      (by have:=Ã hc3 (Ä Ë hBT); linarith:(1:ℝ)≤ c3* BT+1)
      (fun a b=>Ã hc3 (hY0 a b))
      (fun a b=>by have:=Á (qhe a b) hc3; linarith),
    b8 Ü (fun _ _=>Ë) (fun _ _=>Ü) hc2,
    b8 hBT hY0 qhe hc3,ew] at qe6
  have h1:à g L j l≤ c2+ c3*28- c1*(1/2):=by
    have:=Á hEb q4
    have:=Á hYb hc3
    linarith only [this,qe6,Á hEb q4]
  have h2:M^ A*(c2+ c3*28- c1*(1/2))= K*(α+28* β- κ/2):=by
    simp only [c1,c2,c3]; field_simp
  have h3:K*(α+28* β- κ/2)≤ K*1 :=
    Á (by linarith only [qa4]) qz
  calc M^ A* ø n ε ξ j l≤ M^ A* à g L j l:=Á qeb hMA.le
    _≤ M^ A*(c2+ c3*28- c1*(1/2)):=Á h1 hMA.le
    _= K*(α+28* β- κ/2):=h2
    _≤ K*1:=h3
    _= K:=mul_one K
lemma cA {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100) :
  ε≤1/100:=by
 have:(1:ℝ)≤18^121:=Ù (by norm_num)
 nlinarith
lemma Zn {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (h5:Ϭ) (h3:ϸ ε):ó :=
 Zo qb (cA qb qi) h5 (kn qb qi) h3
end À
end Tao_Sec7Case2

section Tao_Sec7Case3
open Finset Filter Topology
namespace À
lemma cb:∀ (a:ℕ) {b:ℤ},b < 0→ cW a b=0
   | 0,b,hb=>by simp [cW,show b≠0 by omega]
   | a+1,b,hb=>by
     rw [ca]
     have:∀ c:ℕ,pW' c* cW a (b-((c+2:ℕ):ℤ))=0:=fun c=>by
      rw [cb a (by omega),mul_zero]
     exact (tsum_congr this).trans tsum_zero
lemma ϯ {g g':ℕ→ ℤ→ ℝ} (j:ℕ) (l:ℤ) (h:∀ j' l',l < l'→ g j' l'= g' j' l') :
  å g j l= å g' j l:=by
 unfold å þ
 congr 1; funext a; congr 1; congr 1; funext b
 by_cases hb:b < 0
 · rw [cb a hb]; ring
 · rw [h _ _ (by omega)]
lemma X2 (c:ℝ) (g:ℕ→ ℤ→ ℝ) (j:ℕ) (l:ℤ) :
  å (fun j' l'=>c* g j' l') j l= c* å g j l:=by
 unfold å þ
 simp only [← tsum_mul_left]
 exact tsum_congr fun a=>tsum_congr fun b=>by ring
section bdd
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma 𝓤 (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (j:ℕ) (l:ℤ) :
  å (fun j' l'=>g j' l'+ g' j' l') j l= å g j l+ å g' j l:=by
 have h0:∀ j l,0≤ g j l+ g' j l:=fun j l=>Ô (qa j l) (qe j l)
 have hB:∀ j l,g j l+ g' j l≤ B+ B':=fun j l=>Ñ (qc j l) (qf j l)
 have hH:∀ a,þ (fun j' l'=>g j' l'+ g' j' l') a j l= þ g a j l+ þ g' a j l:=by
  intro a
  unfold þ
  rw [← (ž qa qc a j l).summable.tsum_add (ž qe qf a j l).summable]
  congr 1; funext b; ring
 unfold å
 simp_rw [hH,mul_add]
 exact (Ο qa qc j l).summable.tsum_add (Ο qe qf j l).summable
lemma ϳ (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l)
  (j:ℕ) (l:ℤ):å g j l≤ å g' j l:=by
 have hH:∀ a,þ g a j l≤ þ g' a j l:=fun a =>
  hasSum_le (fun b=>Á (qh _ _) (Ϣ a b))
      (ž qa qc a j l) (ž qe qf a j l)
 exact hasSum_le (fun a=>Á (hH a) (ť a))
  (Ο qa qc j l) (Ο qe qf j l)
end bdd
lemma Ρ (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ) :
  à g L j l= å (fun j' l'=>if L < l' then g j' l' else à g L j' l') j l:=by
 rw [𝖗]
 apply ϯ
 intro j' l' h
 simp only [h,if_true]
lemma iw (c:ℝ) (g:ℕ→ ℤ→ ℝ) (L:ℤ) :
   ∀ d:ℕ,∀ j l,(L- l).toNat= d→ à (fun j' l'=>c* g j' l') L j l= c* à g L j l:=by
 intro d
 induction d using 𝒬 with
 | _ d ih =>
   intro j l hd
   rw [Ρ,Ρ,← X2]
   apply ϯ
   intro j' l' hl
   split_ifs with h1
   · rfl
   · exact ih _ (by omega) j' l' rfl
lemma 𝕐 (c:ℝ) (g:ℕ→ ℤ→ ℝ) (L:ℤ) (j:ℕ) (l:ℤ) :
 à (fun j' l'=>c* g j' l') L j l= c* à g L j l:=iw c g L _ j l rfl
section bddfp
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma j5 (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d →
      à (fun j' l'=>g j' l'+ g' j' l') L j l= à g L j l+ à g' L j l:=by
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd
    have b1:∀ j' l',0≤(if L < l' then g j' l' else à g L j' l') ∧
        (if L < l' then g j' l' else à g L j' l')≤ B:=fun j' l'=>by
      split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ⟨ϲ hB qa qc _ _ _,ϥ hB qa qc _ _ _⟩
    have b2:∀ j' l',0≤(if L < l' then g' j' l' else à g' L j' l') ∧
        (if L < l' then g' j' l' else à g' L j' l')≤ B':=fun j' l'=>by
      split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact ⟨ϲ qv qe qf _ _ _,ϥ qv qe qf _ _ _⟩
    rw [Ρ,Ρ g,Ρ g',
      ← 𝓤 (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
        (fun a b=>(b2 a b).2)]
    apply ϯ
    intro j' l' hl
    split_ifs with h1
    · rfl
    · exact ih _ (by omega) j' l' rfl
lemma ϴ (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (L:ℤ) (j:ℕ) (l:ℤ) :
  à (fun j' l'=>g j' l'+ g' j' l') L j l= à g L j l+ à g' L j l :=
 j5 hB qv qa qc qe qf L _ j l rfl
lemma ep (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d→ à g L j l≤ à g' L j l:=by
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd
    rw [Ρ,Ρ g']
    set h1:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g j' l' else à g L j' l'
    set h2:ℕ→ ℤ→ ℝ:=fun j' l'=>if L < l' then g' j' l' else à g' L j' l'
    set h1':ℕ→ ℤ→ ℝ:=fun j' l'=>if l < l' then h1 j' l' else 0
    set h2':ℕ→ ℤ→ ℝ:=fun j' l'=>if l < l' then h2 j' l' else 0
    have e1:å h1 j l= å h1' j l :=
      ϯ j l (fun j' l' hl=>by simp only [h1',hl,if_true])
    have e2:å h2 j l= å h2' j l :=
      ϯ j l (fun j' l' hl=>by simp only [h2',hl,if_true])
    have b1:∀ j' l',0≤ h1' j' l'∧ h1' j' l'≤ B:=fun j' l'=>by
      simp only [h1',h1]
      split_ifs
      · exact ⟨qa _ _,qc _ _⟩
      · exact ⟨ϲ hB qa qc _ _ _,ϥ hB qa qc _ _ _⟩
      · exact ⟨Ü,by linarith⟩
    have b2:∀ j' l',0≤ h2' j' l'∧ h2' j' l'≤ B':=fun j' l'=>by
      simp only [h2',h2]
      split_ifs
      · exact ⟨qe _ _,qf _ _⟩
      · exact ⟨ϲ qv qe qf _ _ _,ϥ qv qe qf _ _ _⟩
      · exact ⟨Ü,by linarith⟩
    rw [e1,e2]
    refine ϳ (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
      (fun a b=>(b2 a b).2) (fun j' l'=>?_) j l
    simp only [h1',h2',h1,h2]
    split_ifs with ha hb
    · exact qh _ _
    · exact ih _ (by omega) j' l' rfl
    · exact Ü
lemma aV (hB:1≤ B) (qv:1≤ B') (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
  (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) (L:ℤ)
  (j:ℕ) (l:ℤ):à g L j l≤ à g' L j l :=
 ep hB qv qa qc qe qf qh L _ j l rfl
end bddfp
open Classical in
def wf (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 if ù n ε ξ j l then 𝒝 (-ε^3) else 1
lemma bd (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):0 < wf n ε ξ j l:=by
 unfold wf; split_ifs
 · exact 𝒞 _
 · exact one_pos
lemma ef (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  wf n ε ξ j l≤1:=by
 unfold wf; split_ifs
 · rw [𝒵]; have:=Ð hε 3; linarith
 · exact Ü
lemma k2 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
 Qf n ε ξ j l= wf n ε ξ j l* ø n ε ξ j l:=rfl
def ñ (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) :
  ℕ→(ℕ→ ℤ→ ℝ)→ ℕ→ ℤ→ ℝ
 | 0,g=>g
 | p+1,g=>fun j l=>wf n ε ξ j l* å (ñ n ε ξ p g) j l
def ç:ℕ→(ℕ→ ℤ→ ℝ)→ ℕ→ ℤ→ ℝ
 | 0,g=>g
 | p+1,g=>å (ç p g)
section ops
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma Ź (hε:0≤ ε) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) :
     ∀ p j l,0≤ ñ n ε ξ p g j l∧ ñ n ε ξ p g j l≤ B
   | 0,j,l=>⟨qa j l,qc j l⟩
   | p+1,j,l=>by
     have ih:∀ j l,0≤ ñ n ε ξ p g j l∧ ñ n ε ξ p g j l≤ B :=
      Ź hε qa qc p
     have h0:=ο (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l
     have h1:=Ŷ (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l
     have w0:=bd n ε ξ j l
     have w1:=ef n hε ξ j l
     simp only [ñ]
     refine ⟨Ã w0.le h0,?_⟩
     have hB:0≤ B:=h0.trans h1
     nlinarith
lemma ŏ (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) :
     ∀ p j l,0≤ ç p g j l∧ ç p g j l≤ B
   | 0,j,l=>⟨qa j l,qc j l⟩
   | p+1,j,l=>by
     have ih:=ŏ qa qc p
     exact ⟨ο (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l,
      Ŷ (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l⟩
lemma aN (c:ℝ) (g:ℕ→ ℤ→ ℝ) :
     ∀ p j l,ñ n ε ξ p (fun j' l'=>c* g j' l') j l= c* ñ n ε ξ p g j l
   | 0,j,l=>rfl
   | p+1,j,l=>by
     simp only [ñ]
     have:ñ n ε ξ p (fun j' l'=>c* g j' l')= fun j' l'=>c* ñ n ε ξ p g j' l':=by
      funext j' l'; exact aN c g p j' l'
     rw [this,X2]; ring
lemma e7 (hε : 0 ≤ ε) (qa : ∀ j l, 0 ≤ g j l) (qc : ∀ j l, g j l ≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
    ∀ p j l, ñ n ε ξ p (fun j' l' => g j' l' + g' j' l') j l =
      ñ n ε ξ p g j l+ ñ n ε ξ p g' j l
  | 0,j,l=>rfl
  | p + 1,j,l=>by
    simp only [ñ]
    have : ñ n ε ξ p (fun j' l' => g j' l' + g' j' l') =
        fun j' l'=>ñ n ε ξ p g j' l'+ ñ n ε ξ p g' j' l':=by
      funext j' l'; exact e7 hε qa qc qe qf p j' l'
    have b1:=Ź (n:=n) (ξ:=ξ) hε qa qc p
    have b2:=Ź (n:=n) (ξ:=ξ) hε qe qf p
    rw [this, 𝓤 (fun a b => (b1 a b).1) (fun a b => (b1 a b).2) (fun a b => (b2 a b).1)
      (fun a b=>(b2 a b).2)]
    ring
lemma dI (hε:0≤ ε) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) :
     ∀ p j l,ñ n ε ξ p g j l≤ ñ n ε ξ p g' j l
   | 0,j,l=>qh j l
   | p+1,j,l=>by
     simp only [ñ]
     have b1:=Ź (n:=n) (ξ:=ξ) hε qa qc p
     have b2:=Ź (n:=n) (ξ:=ξ) hε qe qf p
     exact Á (ϳ (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>dI hε qa qc qe qf qh p a b) j l) (bd n ε ξ j l).le
lemma d0 (hε:0≤ ε) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) :
     ∀ p j l,ñ n ε ξ p g j l≤ ç p g j l
   | 0,j,l=>Ü
   | p+1,j,l=>by
     simp only [ñ,ç]
     have b1:=Ź (n:=n) (ξ:=ξ) hε qa qc p
     have b2:=ŏ qa qc p
     have h:=ϳ (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>d0 hε qa qc p a b) j l
     have h0:=ο (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) j l
     have w1:=ef n hε ξ j l
     have w0:=bd n ε ξ j l
     nlinarith
end ops
lemma dE {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ} {B:ℝ}
     (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (j₀:ℕ)
     (hQ:∀ j',j₀ < j'→∀ l',Qf n ε ξ j' l'≤ g j' l') :
     ∀ p j',j₀ < j'→∀ l',Qf n ε ξ j' l'≤ ñ n ε ξ p g j' l'
   | 0,j',qp,l'=>hQ j' qp l'
   | p+1,j',qp,l'=>by
     have b:=Ź (n:=n) (ξ:=ξ) hε qa qc p
     rw [k2]
     simp only [ñ]
     refine Á ?_ (bd n ε ξ j' l').le
     exact dz hε ξ (fun a b'=>(b a b').1) (fun a b'=>(b a b').2) j'
      (fun j'' qfd l''=>dE hε ξ qa qc j₀ hQ p j'' (by omega) l'') l'
lemma fw {n:ℕ} {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) {g:ℕ→ ℤ→ ℝ}
  {B:ℝ} (hB:1≤ B) (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B) (P:ℕ) (L:ℤ)
  (j:ℕ) (l:ℤ) (hQ:∀ j',j < j'→∀ l',Qf n ε ξ j' l'≤ g j' l') :
  ø n ε ξ j l≤ à (ñ n ε ξ P g) L j l:=by
 have b:=Ź (n:=n) (ξ:=ξ) hε qa qc P
 exact dT hε ξ hB (fun a b'=>(b a b').1) (fun a b'=>(b a b').2) L _ j l rfl
  (fun j' qp l' _=>dE hε ξ qa qc j hQ P j' qp l')
def aY (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (m:ℕ) (l:ℤ):Prop :=
   1≤ n/2-(m+1)∧ ò n ε ξ (n/2-(m+1)) l ∧
    ((m:ℝ)+1)/ 𝒜 ((m:ℝ)+1)^2 < (Ε n ε ξ (n/2-(m+1)) l:ℝ)
def ú (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℤ :=
 (ì n ε ξ (j,l)).2
def eg (ε:ℝ):Prop :=
  ∀ A : ℝ,0 < A→∃ P C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m : ℕ, C₀ ≤ m → m + 1 ≤ n / 2 → ∀ l : ℤ, aY n ε ξ m l →
      à (ñ n ε ξ P (fun j' _ => mw n j' ^ (-A))) (ú n ε ξ (n / 2 - (m + 1)) l)
        (n/2-(m+1)) l≤((m:ℝ)+1)^(-A)
lemma bj (n:ℕ) {A:ℝ} (hA:0≤ A) (j:ℕ) :
  0≤ mw n j^(-A)∧ mw n j^(-A)≤1 :=
 ⟨(𝒡 (Α n j) _).le, 𝓘 (aU n j) (by linarith)⟩
lemma gB {ε:ℝ} (hε:0 < ε) (h:eg ε):ϸ ε:=by
  intro A hA
  obtain ⟨P,C₀,hW⟩:=h A hA
  refine ⟨C₀,fun n hn ξ hξ m hm qr K hK l hj ⟨hB,hs⟩=>?_⟩
  set j:=n/2-(m+1) with qe3
  have hK1:=bn hK
  have hb:=bj n hA.le
  set g:ℕ→ ℤ→ ℝ:=fun j' _=>K* mw n j'^(-A) with hg
  have qa:∀ j' l',0≤ g j' l':=fun j' _=>Ã (by linarith) (hb j').1
  have qc:∀ j' l',g j' l'≤ K:=fun j' _=>by
   have:=(hb j').2; simp only [hg]; nlinarith
  have qeb:=fw hε.le ξ hK1 qa qc P (ú n ε ξ j l) j l
   (fun j' qp l'=>bB hK qr j' qp l')
  have hsm:ñ n ε ξ P g= fun j' l'=>K* ñ n ε ξ P (fun j' _=>mw n j'^(-A)) j' l':=by
   funext j' l'; exact aN K _ P j' l'
  rw [hsm,𝕐] at qeb
  have hW':=hW n hn ξ hξ m hm qr l ⟨hj,hB,hs⟩
  have hnW:¬ ù n ε ξ j l:=fun hw=>(ϝ.mp hw).2.2 hB
  have hQ:Qf n ε ξ j l= ø n ε ξ j l:=by simp [Qf,hnW]
  have qdm:mw n j=(m:ℝ)+1:=by
   have:=ap qr 0; simp only [add_zero,𝓅,sub_zero] at this
   rw [this]; apply max_eq_left; have:(0:ℝ)≤ m:=by positivity
   linarith
  have hM:0 < (m:ℝ)+1:=by positivity
  rw [hQ,qdm]
  have hMA:((m:ℝ)+1)^ A*((m:ℝ)+1)^(-A)=1:=by
   rw [← 𝓃 hM]; simp
  have qd:0≤((m:ℝ)+1)^ A:=(𝒡 hM A).le
  calc ((m:ℝ)+1)^ A* ø n ε ξ j l
      ≤ ((m:ℝ)+1)^ A*(K*((m:ℝ)+1)^(-A)):=by
        apply Á _ qd
        exact qeb.trans (Á hW' (by linarith))
   _= K:=by rw [mul_left_comm,hMA,mul_one]
open Classical in
def Ś (j:ℕ) (M:ℝ) (j':ℕ):ℝ:=if (j:ℝ)+9/10* M≤ j' then 1 else 0
def bV (ε:ℝ):Prop :=
  ∀ A : ℝ,0 < A→∃ P C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m : ℕ, C₀ ≤ m → m + 1 ≤ n / 2 → ∀ l : ℤ, aY n ε ξ m l →
      à (ñ n ε ξ P (fun _ _ => 1)) (ú n ε ξ (n / 2 - (m + 1)) l) (n / 2 - (m + 1)) l
        ≤ (10:ℝ)^(-A-1)
def Ϡ (ε:ℝ):Prop :=
  ∀ A : ℝ,0 < A→∀ P:ℕ,∃ C₀:ℕ,∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val) →
    ∀ m : ℕ, C₀ ≤ m → m + 1 ≤ n / 2 → ∀ l : ℤ, aY n ε ξ m l →
      à (ç P (fun j' _ => Ś (n / 2 - (m + 1)) ((m : ℝ) + 1) j'))
        (ú n ε ξ (n/2-(m+1)) l) (n/2-(m+1)) l≤((m:ℝ)+1)^(-A)/2
lemma Υ (j:ℕ) (M:ℝ) (j':ℕ):0≤ Ś j M j'∧ Ś j M j'≤1:=by
 unfold Ś; split_ifs <;> norm_num
lemma k5 {n m:ℕ} (qr:m+1≤ n/2) {A:ℝ} (hA:0 < A) (j':ℕ) :
   mw n j'^(-A)≤((m:ℝ)+1)^(-A)*(10^ A +
      ((m:ℝ)+1)^ A* Ś (n/2-(m+1)) ((m:ℝ)+1) j'):=by
 set M:ℝ:=(m:ℝ)+1 with qa0
 have hM:0 < M:=by positivity
 have hMA:M^(-A)* M^ A=1:=by rw [← 𝓃 hM]; simp
 have hjr:((n/2-(m+1):ℕ):ℝ)=((n/2:ℕ):ℝ)- M:=by
   rw [𝒶 qr]; push_cast; ring
 have h10:(0:ℝ)≤10^ A:=by positivity
 have hMn:0≤ M^(-A):=by positivity
 unfold Ś
 split_ifs with hf
 · rw [mul_one,mul_add,hMA]
   have:=(bj n hA.le j').2
   nlinarith
 · push Not at hf
   rw [hjr] at hf
   rw [mul_zero,add_zero]
   have qe9:M/10≤ mw n j':=by
      unfold mw; refine Ä ?_ (Ç _ _); linarith
   have h1:mw n j'^(-A)≤(M/10)^(-A) := 𝒲 (by positivity) qe9 (by linarith)
   have h2:(M/10)^(-A)= M^(-A)*10^ A:=by
      rw [𝔩 hM.le (by norm_num),𝒾 (by norm_num:(0:ℝ)≤10),
       div_inv_eq_mul]
   linarith
lemma i9 {ε:ℝ} (hε:0 < ε) (hW:bV ε) (hT:Ϡ ε) :
     eg ε:=by
  intro A hA
  obtain ⟨P,C₁,hW⟩:=hW A hA
  obtain ⟨C₂,hT⟩:=hT A hA P
  refine ⟨P,max C₁ C₂,fun n hn ξ hξ m hm qr l hD=>?_⟩
  set j:=n/2-(m+1) with qe3
  set M:ℝ:=(m:ℝ)+1 with qa0
  have hM:0 < M:=by positivity
  set L:=ú n ε ξ j l
  have hb:=bj n hA.le
  have hW':=hW n hn ξ hξ m (le_of_max_le_left hm) qr l hD
  have hT':=hT n hn ξ hξ m (le_of_max_le_right hm) qr l hD
  set f:ℕ→ ℤ→ ℝ:=fun j' _=>Ś j M j' with hf
  have qy:∀ j' l',0≤ f j' l':=fun j' _=>(Υ j M j').1
  have hf1:∀ j' l',f j' l'≤1:=fun j' _=>(Υ j M j').2
  set a:ℝ:=M^(-A)*10^ A with ha
  set c:ℝ:=M^(-A)* M^ A with hc
  have hMA:c=1:=by rw [hc,← 𝓃 hM]; simp
  have ha0:0≤ a:=by positivity
  set G:ℕ→ ℤ→ ℝ:=fun j' l'=>a*1+ c* f j' l' with hG
  have hG0:∀ j' l',0≤ G j' l':=fun j' l'=>by
     simp only [hG,hMA]; have:=qy j' l'; positivity
  have hGB:∀ j' l',G j' l'≤ a+1:=fun j' l'=>by
     simp only [hG,hMA]; have:=hf1 j' l'; linarith
  have qh:∀ j' (l':ℤ),mw n j'^(-A)≤ G j' l':=fun j' l'=>by
     have:=k5 qr hA j'
     simp only [hG,hc,ha]; rw [← qa0] at this; nlinarith
  have qg1:∀ j' l',ñ n ε ξ P (fun j' _=>mw n j'^(-A)) j' l' ≤
      ñ n ε ξ P G j' l' :=
     dI hε.le (fun j' _=>(hb j').1) (fun j' _=>(hb j').2) hG0 hGB qh P
  have qac:∀ j' l',ñ n ε ξ P G j' l' =
      a* ñ n ε ξ P (fun _ _=>1) j' l'+ c* ñ n ε ξ P f j' l':=by
     intro j' l'
     rw [e7 hε.le (g:=fun _ _=>a*1) (B:=a) (fun _ _=>by positivity)
      (fun _ _=>le_of_eq (mul_one a)) (fun j' l'=>Ã (by rw [hMA]; norm_num) (qy j' l'))
      (fun j' l'=>by rw [hMA,one_mul]; exact hf1 j' l'),
      aN a (fun _ _=>1),aN c f]
  have b1:=Ź (n:=n) (ξ:=ξ) hε.le (g:=fun _ _=>(1:ℝ))
     (fun _ _=>Ë) (fun _ _=>Ü) P
  have b2:=Ź (n:=n) (ξ:=ξ) hε.le qy hf1 P
  have bS:=Ź (n:=n) (ξ:=ξ) hε.le (fun j' _=>(hb j').1)
     (fun j' _=>(hb j').2) P
  have bG:=Ź (n:=n) (ξ:=ξ) hε.le hG0 hGB P
  have h1:à (ñ n ε ξ P (fun j' _=>mw n j'^(-A))) L j l ≤
      à (ñ n ε ξ P G) L j l :=
     aV Ü (by linarith) (fun a b=>(bS a b).1) (fun a b=>(bS a b).2)
      (fun a b=>(bG a b).1) (fun a b=>(bG a b).2) qg1 L j l
  have qoa:ñ n ε ξ P G= fun j' l' =>
      a* ñ n ε ξ P (fun _ _=>1) j' l'+ c* ñ n ε ξ P f j' l':=by
     funext j' l'; exact qac j' l'
  have h2:à (ñ n ε ξ P G) L j l =
      a* à (ñ n ε ξ P (fun _ _=>1)) L j l+ c* à (ñ n ε ξ P f) L j l:=by
     rw [qoa,ϴ (B:=a+1) (B':=1) (by linarith) Ü
      (fun j' l'=>Ã ha0 (b1 j' l').1)
      (fun j' l'=>by have:=(b1 j' l').2; nlinarith)
      (fun j' l'=>Ã (by rw [hMA]; norm_num) (b2 j' l').1)
      (fun j' l'=>by rw [hMA,one_mul]; exact (b2 j' l').2),
      𝕐,𝕐]
  have h3:à (ñ n ε ξ P f) L j l≤ à (ç P f) L j l:=by
     have bi:=ŏ qy hf1 P
     exact aV Ü Ü (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>(bi a b).1) (fun a b=>(bi a b).2)
      (fun a b=>d0 hε.le qy hf1 P a b) L j l
  have h10:a*(10:ℝ)^(-A-1)= M^(-A)/10:=by
     have e:(10:ℝ)^ A*10^(-A-1)=1/10:=by
      rw [← 𝓃 (by norm_num),show A+(-A-1) = -1 by ring,Ł]
      norm_num
     rw [ha,È,e]; ring
  calc à (ñ n ε ξ P (fun j' _=>mw n j'^(-A))) L j l
      ≤ a* à (ñ n ε ξ P (fun _ _=>1)) L j l+ c* à (ñ n ε ξ P f) L j l:=by
        rw [← h2]; exact h1
     _≤ a*(10:ℝ)^(-A-1)+1*(M^(-A)/2):=by
        rw [hMA]
        gcongr
        exact h3.trans hT'
     _≤ M^(-A):=by
        rw [h10]; have:0≤ M^(-A):=by positivity
        linarith
lemma Zc {ε:ℝ} (hε:0 < ε) (hW:bV ε) (hT:Ϡ ε) :
  ϸ ε :=
 gB hε (i9 hε hW hT)
end À
end Tao_Sec7Case3

section Tao_Sec7Lemma79
open Finset Filter Topology
namespace À
def ô:ℕ→(List (ℕ× ℤ)→ ℝ)→ ℕ→ ℤ→ ℝ
 | 0,F,_,_=>F []
 | T+1,F,j,l=>å (fun j' l'=>ô T (fun ps=>F ((j',l') :: ps)) j' l') j l
lemma Ϝ {B:ℝ}:∀ (T:ℕ) (F:List (ℕ× ℤ)→ ℝ),(∀ ps,0≤ F ps∧ F ps≤ B) →
     ∀ j l,0≤ ô T F j l∧ ô T F j l≤ B
   | 0,F,hF,_,_=>hF []
   | T+1,F,hF,j,l=>by
     have ih:∀ j' l',0≤ ô T (fun ps=>F ((j',l') :: ps)) j' l' ∧
       ô T (fun ps=>F ((j',l') :: ps)) j' l'≤ B :=
      fun j' l'=>Ϝ T _ (fun ps=>hF _) j' l'
     simp only [ô]
     exact ⟨ο (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l,
      Ŷ (fun a b=>(ih a b).1) (fun a b=>(ih a b).2) j l⟩
lemma 𝔽 (c:ℝ):∀ (T:ℕ) (F:List (ℕ× ℤ)→ ℝ) j l,
   ô T (fun ps=>c* F ps) j l= c* ô T F j l
 | 0,F,_,_=>rfl
 | T+1,F,j,l=>by
   simp only [ô]
   rw [← X2]
   congr 1; funext j' l'
   exact 𝔽 c T _ j' l'
lemma ϰ (c:ℝ):∀ (T:ℕ) j l,ô T (fun _=>c) j l= c
   | 0,_,_=>rfl
   | T+1,j,l=>by
     simp only [ô]
     have:(fun j' l'=>ô T (fun _=>c) j' l')= fun _ _=>c*1:=by
      funext j' l'; rw [ϰ c T,mul_one]
     rw [this,X2,aO,mul_one]
open Classical in
def š (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ):ℝ :=
 if ù n ε ξ j l then 1 else 0
lemma a8 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) :
  0≤ š n ε ξ j l∧ š n ε ξ j l≤1:=by
 unfold š; split_ifs <;> norm_num
open Classical in
def zF (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ℤ→ ℕ→ List (ℕ× ℤ)→ ℝ
 | _,0,_=>1
 | _,_+1,[]=>0
 | lam,R+1,y :: ps =>
   if ò n ε ξ y.1 y.2∧ lam < y.2 then 𝒝 ε* zF n ε ξ (ú n ε ξ y.1 y.2) R ps
   else (if ù n ε ξ y.1 y.2 then 𝒝 (-1) else 1)* zF n ε ξ lam (R+1) ps
def ſ (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j:ℕ) (l:ℤ) (R:ℕ) :
  List (ℕ× ℤ)→ ℝ :=
 open Classical in
 if ò n ε ξ j l∧1≤ R then fun ps=>𝒝 ε* zF n ε ξ (ú n ε ξ j l) (R-1) ps
 else zF n ε ξ l R
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
lemma ϟ (hε:0≤ ε):∀ (lam:ℤ) (R:ℕ) (ps:List (ℕ× ℤ)),
    0≤ zF n ε ξ lam R ps∧ zF n ε ξ lam R ps≤ 𝒝 (ε* R)
  | _,0,_=>by simp [zF]
  | _,_+1,[]=>by simp only [zF]; exact ⟨Ü,(𝒞 _).le⟩
  | lam,R+1,y :: ps=>by
    simp only [zF]
    split_ifs with h1 h2
    · obtain ⟨a,b⟩:=ϟ hε (ú n ε ξ y.1 y.2) R ps
      refine ⟨Ã (𝒞 _).le a,?_⟩
      calc 𝒝 ε* zF n ε ξ (ú n ε ξ y.1 y.2) R ps≤ 𝒝 ε* 𝒝 (ε* R) :=
            Á b (𝒞 _).le
       _= 𝒝 (ε*((R+1:ℕ):ℝ)):=by rw [← 𝒯]; push_cast; ring_nf
    · obtain ⟨a,b⟩:=ϟ hε lam (R+1) ps
      refine ⟨Ã (𝒞 _).le a,?_⟩
      have:𝒝 (-1)≤1:=by rw [𝒵]; norm_num
      nlinarith [𝒞 (-1)]
    · obtain ⟨a,b⟩:=ϟ hε lam (R+1) ps
      simpa using And.intro a b
def 𝕋 (ε c₀:ℝ):Prop :=
  ∀ n:ℕ,1≤ n→∀ ξ:ZMod (3^ n),¬ (3∣ ξ.val)→∀ (j:ℕ) (l:ℤ),ò n ε ξ j l →
    c₀≤ à (š n ε ξ) (ú n ε ξ j l) j l
lemma aD (lam:ℤ) (j:ℕ) (l:ℤ) :
  0≤ à (š n ε ξ) lam j l∧ à (š n ε ξ) lam j l≤1 :=
 ⟨ϲ Ü (fun a b=>(a8 n ε ξ a b).1)
      (fun a b=>(a8 n ε ξ a b).2) lam j l,
  ϥ Ü (fun a b=>(a8 n ε ξ a b).1)
      (fun a b=>(a8 n ε ξ a b).2) lam j l⟩
lemma dA:0≤1- 𝒝 (-1)∧1- 𝒝 (-1)≤1:=by
 have h1:𝒝 (-1)≤1:=by rw [𝒵]; norm_num
 have h0:=𝒞 (-1)
 constructor <;> linarith
open Classical in
lemma e8 (hε : 0 ≤ ε) (hn : 1 ≤ n) (hξ : ¬ 3 ∣ ξ.val) {c₀ : ℝ}
    (hW:𝕋 ε c₀) (hεc:𝒝 ε*(1-(1- 𝒝 (-1))* c₀)≤1) :
    ∀ (T : ℕ) (lam : ℤ) (R : ℕ) (j : ℕ) (l : ℤ), 1 ≤ R →
      ô T (zF n ε ξ lam R) j l ≤ 𝒝 ε*(1-(1- 𝒝 (-1))* à (š n ε ξ) lam j l):=by
  obtain ⟨κ0,κ1⟩:=dA
  set κ:=1- 𝒝 (-1) with hκ
  have he:=𝒞 ε
  intro T
  induction T with
  | zero =>
    intro lam R j l hR
    obtain ⟨R',rfl⟩:∃ R',R= R'+1:=⟨R-1,by omega⟩
    simp only [ô,zF]
    have:=(aD (n:=n) (ε:=ε) (ξ:=ξ) lam j l).2
    have:0≤1- κ* à (š n ε ξ) lam j l:=by nlinarith
    positivity
  | succ T ih =>
    intro lam R j l hR
    obtain ⟨R',rfl⟩:∃ R',R= R'+1:=⟨R-1,by omega⟩
    simp only [ô]
    set V : ℕ → ℤ → ℝ := fun j' l' =>
      ô T (fun ps=>zF n ε ξ lam (R'+1) ((j',l') :: ps)) j' l' with hV
    set h : ℕ → ℤ → ℝ := fun j' l' =>
      if lam < l' then š n ε ξ j' l' else à (š n ε ξ) lam j' l' with hh
    have hb:∀ j' l',0≤ h j' l'∧ h j' l'≤1:=fun j' l'=>by
      simp only [hh]; split_ifs
      · exact a8 n ε ξ j' l'
      · exact aD lam j' l'
    have hVb:∀ j' l',0≤ V j' l'∧ V j' l'≤ 𝒝 (ε*((R'+1:ℕ):ℝ)) :=
      fun j' l'=>Ϝ T _ (fun ps=>ϟ hε _ _ _) j' l'
    have key : ∀ j' l', V j' l' ≤ 𝒝 ε * (1 - κ * h j' l') := by
      intro j' l'
      have eV : V j' l' = ô T (fun ps =>
          if ò n ε ξ j' l' ∧ lam < l' then
            𝒝 ε* zF n ε ξ (ú n ε ξ j' l') R' ps
          else (if ù n ε ξ j' l' then 𝒝 (-1) else 1) *
            zF n ε ξ lam (R'+1) ps) j' l':=by
        simp only [hV,zF]
      rw [eV]
      by_cases hc:ò n ε ξ j' l'∧ lam < l'
      · simp only [hc, and_self, if_true]
        rw [𝔽]
        have hnw:¬ ù n ε ξ j' l':=fun hw=>(ϝ.mp hw).2.2 hc.1
        have hh0:h j' l'=0:=by simp [hh,hc.2,š,hnw]
        rw [hh0,mul_zero,sub_zero,mul_one]
        rcases 𝒴 R' with hR0 | hR0
        · subst hR0
          have:zF n ε ξ (ú n ε ξ j' l') 0= fun _=>1:=by
            funext ps; simp [zF]
          rw [this,ϰ,mul_one]
        · have h1:=ih (ú n ε ξ j' l') R' j' l' hR0
          have h2:=hW n hn ξ hξ j' l' hc.1
          have h3:𝒝 ε*(1- κ* à (š n ε ξ) (ú n ε ξ j' l') j' l')≤1 :=
            Ä (Á (by nlinarith) he.le) hεc
          have h4:=(Ϝ T _ (fun ps=>ϟ (n:=n) (ξ:=ξ) hε
            (ú n ε ξ j' l') R' ps) j' l').1
          nlinarith
      · simp only [hc, if_false]
        rw [𝔽]
        have h1:=ih lam (R'+1) j' l' (by omega)
        have hψ:=aD (n:=n) (ε:=ε) (ξ:=ξ) lam j' l'
        have hκψ:=Ã κ0 hψ.1
        have hκψ':κ* à (š n ε ξ) lam j' l'≤1:=by nlinarith
        have qd:0≤1- κ* à (š n ε ξ) lam j' l':=by nlinarith
        have hw0:0≤ ô T (zF n ε ξ lam (R'+1)) j' l' :=
          (Ϝ T _ (fun ps=>ϟ (n:=n) (ξ:=ξ) hε lam (R'+1) ps) j' l').1
        have qhn:𝒝 (-1)≤1:=by rw [𝒵]; norm_num
        by_cases hl:lam < l'
        · have hnb:¬ ò n ε ξ j' l':=fun hb'=>hc ⟨hb',hl⟩
          by_cases hwt:ù n ε ξ j' l'
          · have hh1:h j' l'=1:=by simp [hh,hl,š,hwt]
            simp only [hwt,if_true,hh1,mul_one]
            have:1- κ= 𝒝 (-1):=by rw [hκ]; ring
            rw [this]
            have h5:ô T (zF n ε ξ lam (R'+1)) j' l'≤ 𝒝 ε:=by nlinarith
            have:=𝒞 (-1)
            nlinarith
          · have hh0:h j' l'=0:=by simp [hh,hl,š,hwt]
            simp only [hwt,if_false,one_mul,hh0,mul_zero,sub_zero,mul_one]
            nlinarith
        · have hhψ:h j' l'= à (š n ε ξ) lam j' l':=by simp [hh,hl]
          rw [hhψ]
          have qo9:(if ù n ε ξ j' l' then 𝒝 (-1) else 1)≤1:=by
            split_ifs <;> linarith
          have hw0':0≤(if ù n ε ξ j' l' then 𝒝 (-1) else 1):=by
            split_ifs
            · exact (𝒞 _).le
            · norm_num
          calc (if ù n ε ξ j' l' then 𝒝 (-1) else 1) *
                ô T (zF n ε ξ lam (R'+1)) j' l'
              ≤ 1 * ô T (zF n ε ξ lam (R' + 1)) j' l' :=
                Â qo9 hw0
            _≤ _:=by rw [one_mul]; exact h1
    have hfp:à (š n ε ξ) lam j l= å h j l:=by
      rw [Ρ]
    have qg : å V j l + 𝒝 ε * κ * å h j l ≤ 𝒝 ε := by
      have hc:0≤ 𝒝 ε* κ:=Ã he.le κ0
      rw [← X2]
      rw [← 𝓤 (fun a b => (hVb a b).1) (fun a b => (hVb a b).2)
        (g':=fun a b=>𝒝 ε* κ* h a b) (B':=𝒝 ε* κ)
        (fun a b=>Ã hc (hb a b).1)
        (fun a b=>by have:=(hb a b).2; nlinarith)]
      have:=Ŷ (g:=fun a b=>V a b+ 𝒝 ε* κ* h a b) (B:=𝒝 ε)
        (fun a b=>Ô (hVb a b).1 (Ã hc (hb a b).1))
        (fun a b=>by have:=key a b; nlinarith) j l
      exact this
    rw [hfp]
    nlinarith
lemma kd (hε:0≤ ε) (hn:1≤ n) (hξ:¬ 3∣ ξ.val) {c₀:ℝ}
   (hW:𝕋 ε c₀) (hεc:𝒝 ε*(1-(1- 𝒝 (-1))* c₀)≤1)
   (T R:ℕ) (j:ℕ) (l:ℤ):ô T (ſ n ε ξ j l R) j l≤ 𝒝 ε:=by
 obtain ⟨κ0,κ1⟩:=dA
 have he:=𝒞 ε
 have one_le:(1:ℝ)≤ 𝒝 ε:=by rw [← 𝓯]; exact 𝒠.mpr hε
 unfold ſ
 split_ifs with h
 · rw [𝔽]
   rcases 𝕖 R 2 with hR | hR
   · have:R-1=0:=by omega
     rw [this]
     have:zF n ε ξ (ú n ε ξ j l) 0= fun _=>1:=by funext ps; simp [zF]
     rw [this,ϰ,mul_one]
   · have h1:=e8 hε hn hξ hW hεc T (ú n ε ξ j l) (R-1) j l (by omega)
     have h2:=hW n hn ξ hξ j l h.1
     have h3:𝒝 ε*(1-(1- 𝒝 (-1))* à (š n ε ξ) (ú n ε ξ j l) j l)
         ≤ 1:=Ä (Á (by nlinarith) he.le) hεc
     nlinarith
 · rcases 𝒴 R with hR | hR
   · subst hR
     have:zF n ε ξ l 0= fun _=>1:=by funext ps; simp [zF]
     rw [this,ϰ]; exact one_le
   · have h1:=e8 hε hn hξ hW hεc T l R j l hR
     have hψ:=aD (n:=n) (ε:=ε) (ξ:=ξ) l j l
     have:=Ã κ0 hψ.1
     nlinarith
end
end À
end Tao_Sec7Lemma79

section Tao_Sec7Case3Path
open Finset Filter Topology
namespace À
lemma bH {g g':ℕ→ ℤ→ ℝ} (j:ℕ) (l:ℤ)
  (h:∀ j' l',j < j'→ l+3≤ l'→ g j' l'= g' j' l'):å g j l= å g' j l:=by
 unfold å þ
 congr 1; funext a; congr 1; congr 1; funext b
 by_cases hb:b < 0
 · rw [cb a hb]; ring
 · rw [h _ _ (by omega) (by omega)]
lemma gF {g g':ℕ→ ℤ→ ℝ} {B B':ℝ} (qa:∀ j l,0≤ g j l)
  (qc:∀ j l,g j l≤ B) (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (j:ℕ) (l:ℤ)
  (qh:∀ j' l',j < j'→ l+3≤ l'→ g j' l'≤ g' j' l'):å g j l≤ å g' j l:=by
 classical
 set G:ℕ→ ℤ→ ℝ:=fun j' l'=>if j < j'∧ l+3≤ l' then g j' l' else 0 with hG
 set G':ℕ→ ℤ→ ℝ:=fun j' l'=>if j < j'∧ l+3≤ l' then g' j' l' else 0 with hG'
 rw [bH j l (g':=G) (fun j' l' h1 h2=>by simp [hG,h1,h2]),
  bH j l (g:=g') (g':=G') (fun j' l' h1 h2=>by simp [hG',h1,h2])]
 have b1:∀ j' l',0≤ G j' l'∧ G j' l'≤ max B 0:=fun j' l'=>by
  simp only [hG]; split_ifs
  · exact ⟨qa _ _,(qc _ _).trans (Ç _ _)⟩
  · exact ⟨Ü,Æ _ _⟩
 have b2:∀ j' l',0≤ G' j' l'∧ G' j' l'≤ max B' 0:=fun j' l'=>by
  simp only [hG']; split_ifs
  · exact ⟨qe _ _,(qf _ _).trans (Ç _ _)⟩
  · exact ⟨Ü,Æ _ _⟩
 refine ϳ (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
  (fun a b=>(b2 a b).2) (fun j' l'=>?_) j l
 simp only [hG,hG']
 split_ifs with h
 · exact qh _ _ h.1 h.2
 · exact Ü
lemma ir {g g':ℕ→ ℤ→ ℝ} (L:ℤ) :
    ∀ d:ℕ,∀ j l,(L- l).toNat= d→(∀ j' l',j < j'→ g j' l'= g' j' l') →
      à g L j l= à g' L j l:=by
  intro d
  induction d using 𝒬 with
  | _ d ih =>
    intro j l hd hgg
    rw [Ρ,Ρ g']
    apply bH
    intro j' l' hj hl
    split_ifs with h1
    · exact hgg _ _ hj
    · exact ih _ (by omega) j' l' rfl (fun j'' l'' qfd=>hgg _ _ (by omega))
lemma gL {g g':ℕ→ ℤ→ ℝ} (L:ℤ) (j:ℕ) (l:ℤ)
  (hgg:∀ j' l',j < j'→ g j' l'= g' j' l'):à g L j l= à g' L j l :=
 ir L _ j l rfl hgg
lemma ee (c:ℝ) (L:ℤ) (j:ℕ) (l:ℤ):à (fun _ _=>c) L j l= c:=by
  have h1:∀ d:ℕ,∀ j l,(L- l).toNat= d→ à (fun _ _=>(1:ℝ)) L j l=1:=by
    intro d
    induction d using 𝒬 with
    | _ d ih =>
      intro j l hd
      rw [Ρ]
      rw [ϯ j l (g':=fun _ _=>(1:ℝ)) (fun j' l' hl=>by
        split_ifs with h
        · rfl
        · exact ih _ (by omega) j' l' rfl)]
      exact aO j l
  have:=𝕐 c (fun _ _=>(1:ℝ)) L j l
  simp only [mul_one] at this
  rw [this,h1 _ j l rfl,mul_one]
lemma jZ {ι:Type*} (s:Finset ι) (g:ι→ ℕ→ ℤ→ ℝ) (qa:∀ i j l,0≤ g i j l)
   (hg1:∀ i j l,g i j l≤1) (L:ℤ) (j:ℕ) (l:ℤ) :
   à (fun j' l'=>∑ i∈ s,g i j' l') L j l=∑ i∈ s,à (g i) L j l:=by
 classical
 induction s using 𝔄 with
 | empty =>
   simp only [𝔲]; exact ee 0 L j l
 | insert a s ha ih =>
   simp only [𝔫 ha]
   have qn:∀ j l,0≤∑ i∈ s,g i j l:=fun j l=>𝒽 fun i _=>qa i j l
   have hs1:∀ j l,∑ i∈ s,g i j l≤ s.card+1:=fun j l=>by
      have:∑ i∈ s,g i j l≤∑ i∈ s,(1:ℝ):=𝒭 fun i _=>hg1 i j l
      simp at this; linarith
   rw [ϴ (B:=1) (B':=s.card+1) Ü (by linarith [s.card.cast_nonneg (α:=ℝ)])
      (qa a) (hg1 a) qn hs1,ih]
def ã:ℕ× ℤ→ List (ℕ× ℤ)→ ℕ→ ℕ× ℤ
 | y,_,0=>y
 | y,[],_+1=>y
 | _,z :: ps,p+1=>ã z ps p
@[simp] lemma Znp (y:ℕ× ℤ) (ps:List (ℕ× ℤ)):ã y ps 0= y:=by
 cases ps <;> rfl
@[simp] lemma ptAt_cons_succ (y z:ℕ× ℤ) (ps:List (ℕ× ℤ)) (p:ℕ) :
 ã y (z :: ps) (p+1)= ã z ps p:=rfl
def Ϥ:ℕ× ℤ→ List (ℕ× ℤ)→ Prop
 | _,[]=>True
 | y,z :: ps=>y.1 < z.1∧ y.2+3≤ z.2∧ Ϥ z ps
lemma ed:∀ (ps:List (ℕ× ℤ)) (y:ℕ× ℤ) (p:ℕ),Ϥ y ps→ p < ps.length →
   (ã y ps p).1 < (ã y ps (p+1)).1∧(ã y ps p).2+3≤(ã y ps (p+1)).2
 | [],_,_,_,h=>by simp at h
 | z :: ps,y,0,hv,_=>by simpa [Ϥ] using And.intro hv.1 hv.2.1
 | z :: ps,y,p+1,hv,h=>by
   simp only [ptAt_cons_succ]
   exact ed ps z p hv.2.2 (by simp at h; omega)
lemma bW (ps : List (ℕ × ℤ)) (y : ℕ × ℤ) (hv : Ϥ y ps) (p : ℕ) :
    ∀ q, p ≤ q → q ≤ ps.length →
      (ã y ps p).1+(q- p)≤(ã y ps q).1 ∧
       (ã y ps p).2+3*((q- p:ℕ):ℤ)≤(ã y ps q).2:=by
  intro q
  induction q with
  | zero => intro h _; obtain rfl:p=0:=by omega
            simp
  | succ q ih =>
    intro hpq hq
    rcases 𝕖 q p with h | h
    · obtain rfl:p= q+1:=by omega
      simp
    · obtain ⟨h1,h2⟩:=ih h (by omega)
      obtain ⟨h3,h4⟩:=ed ps y q hv (by omega)
      refine ⟨by omega,?_⟩
      have:((q+1- p:ℕ):ℤ)=((q- p:ℕ):ℤ)+1:=by omega
      rw [this]; linarith
lemma bF:∀ (ps:List (ℕ× ℤ)) (y:ℕ× ℤ) (p:ℕ),p < ps.length →
   ps.drop p= ã y ps (p+1) :: ps.drop (p+1)
 | [],_,_,h=>by simp at h
 | z :: ps,y,0,_=>by simp
 | z :: ps,y,p+1,h=>by
   simp only [List.drop_succ_cons,ptAt_cons_succ]
   exact bF ps z p (by simp at h; omega)
section walk
lemma cK {B B':ℝ}:∀ (T:ℕ) (F G:List (ℕ× ℤ)→ ℝ)
     (_:∀ ps,0≤ F ps∧ F ps≤ B) (_:∀ ps,0≤ G ps∧ G ps≤ B') (y:ℕ× ℤ),
     (∀ ps,ps.length= T→ Ϥ y ps→ F ps≤ G ps)→ ô T F y.1 y.2≤ ô T G y.1 y.2
   | 0,F,G,_,_,y,h=>h [] rfl trivial
   | T+1,F,G,hF,hG,y,h=>by
     simp only [ô]
     have b1:=fun j' l'=>Ϝ T (fun ps=>F ((j',l') :: ps)) (fun ps=>hF _) j' l'
     have b2:=fun j' l'=>Ϝ T (fun ps=>G ((j',l') :: ps)) (fun ps=>hG _) j' l'
     refine gF (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2) y.1 y.2 (fun j' l' hj hl=>?_)
     exact cK T _ _ (fun ps=>hF _) (fun ps=>hG _) (j',l')
      (fun ps q2 hv=>h ((j',l') :: ps) (by simp [q2]) ⟨hj,hl,hv⟩)
lemma al {B B':ℝ}:∀ (T:ℕ) (F G:List (ℕ× ℤ)→ ℝ)
     (_:∀ ps,0≤ F ps∧ F ps≤ B) (_:∀ ps,0≤ G ps∧ G ps≤ B') (j:ℕ) (l:ℤ),
     ô T (fun ps=>F ps+ G ps) j l= ô T F j l+ ô T G j l
   | 0,F,G,_,_,_,_=>rfl
   | T+1,F,G,hF,hG,j,l=>by
     simp only [ô]
     have b1:=fun j' l'=>Ϝ T (fun ps=>F ((j',l') :: ps)) (fun ps=>hF _) j' l'
     have b2:=fun j' l'=>Ϝ T (fun ps=>G ((j',l') :: ps)) (fun ps=>hG _) j' l'
     rw [← 𝓤 (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)]
     congr 1; funext j' l'
     exact al T _ _ (fun ps=>hF _) (fun ps=>hG _) j' l'
lemma jy {ι:Type*} (s:Finset ι) (T:ℕ) (F:ι→ List (ℕ× ℤ)→ ℝ)
   (hF:∀ i ps,0≤ F i ps∧ F i ps≤1) (j:ℕ) (l:ℤ) :
   ô T (fun ps=>∑ i∈ s,F i ps) j l=∑ i∈ s,ô T (F i) j l:=by
 classical
 induction s using 𝔄 with
 | empty=>simp only [𝔲]; exact ϰ 0 T j l
 | insert a s ha ih =>
   simp only [𝔫 ha]
   have hs:∀ ps,0≤∑ i∈ s,F i ps∧∑ i∈ s,F i ps≤ s.card:=fun ps=>by
      refine ⟨𝒽 fun i _=>(hF i ps).1,?_⟩
      have:∑ i∈ s,F i ps≤∑ i∈ s,(1:ℝ):=𝒭 fun i _=>(hF i ps).2
      simpa using this
   rw [al T _ _ (hF a) hs,ih]
lemma bw (h:ℕ→ ℤ→ ℝ):∀ (T p:ℕ),p≤ T→∀ y:ℕ× ℤ,
     ç p h y.1 y.2= ô T (fun ps=>h (ã y ps p).1 (ã y ps p).2) y.1 y.2
   | 0,p,hp,y=>by obtain rfl:p=0:=by omega
                  simp [ç,ô]
   | T+1,0,_,y=>by
     simp only [Znp,ç]
     rw [ϰ]
   | T+1,p+1,hp,y=>by
     simp only [ç,ô,ptAt_cons_succ]
     congr 1; funext j' l'
     exact bw h T p (by omega) (j',l')
end walk
lemma cp (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):∀ (T:ℕ) (y:ℕ× ℤ),
     ñ n ε ξ (T+1) (fun _ _=>1) y.1 y.2 =
      ô T (fun ps=>((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) y.1 y.2
   | 0,y=>by simp [ñ,ô,aO]
   | T+1,y=>by
     have ih:ñ n ε ξ (T+1) (fun _ _=>1)= fun j' l' =>
       ô T (fun ps=>(((j',l') :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) j' l':=by
      funext j' l'; exact cp n ε ξ T (j',l')
     rw [show ñ n ε ξ (T+1+1) (fun _ _=>1) y.1 y.2 =
      wf n ε ξ y.1 y.2* å (ñ n ε ξ (T+1) (fun _ _=>1)) y.1 y.2 from rfl,ih]
     simp only [ô,𝖆,𝖀]
     rw [← X2]
     congr 1; funext j' l'
     rw [← 𝔽]
open Classical in
def Œ (P:ℕ× ℤ→ Prop):List (ℕ× ℤ)→ ℕ
 | []=>0
 | z :: ps=>(if P z then 1 else 0)+ Œ P ps
open Classical in
lemma dY (P:ℕ× ℤ→ Prop):∀ (ps:List (ℕ× ℤ)) (y:ℕ× ℤ),
    Œ P (y :: ps)=∑ p∈ range (ps.length+1),if P (ã y ps p) then 1 else 0
  | [],y=>by
    rw [Œ,Œ,𝕽,zero_add,Ě]; simp
  | z :: ps,y=>by
    rw [Œ,dY P ps z,𝔵, 𝓗 (fun p=>if P (ã y (z :: ps) p) then 1 else 0) (ps.length+1)]
    simp only [ptAt_cons_succ,Znp]
    rw [add_comm]
    congr 1
lemma iL (P:ℕ× ℤ→ Prop) (y:ℕ× ℤ) (ps:List (ℕ× ℤ)) :
  Œ P ps≤ Œ P (y :: ps):=by
 rw [Œ]; omega
open Classical in
lemma bM (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):∀ ps:List (ℕ× ℤ),
   (ps.map fun q=>wf n ε ξ q.1 q.2).prod = 𝒝 (-ε^3)^ Œ (fun q=>ù n ε ξ q.1 q.2) ps
 | []=>by simp [Œ]
 | z :: ps=>by
   rw [𝖆,𝖀,bM n ε ξ ps,Œ,Ï]
   unfold wf
   split_ifs <;> simp
lemma d2 (n:ℕ) {ε:ℝ} (hε:0≤ ε) (ξ:ZMod (3^ n)) (ps:List (ℕ× ℤ)) :
  0≤(ps.map fun q=>wf n ε ξ q.1 q.2).prod∧(ps.map fun q=>wf n ε ξ q.1 q.2).prod≤1:=by
 rw [bM]
 have h0:=𝒞 (-ε^3)
 have h1:𝒝 (-ε^3)≤1:=by
  rw [𝒵]; have:=Ð hε 3; linarith
 exact ⟨Ð h0.le _,pow_le_one₀ h0.le h1⟩
end À
end Tao_Sec7Case3Path

section Tao_Sec7Case3White
open Finset Filter Topology
namespace À
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
open Classical in
def ό (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ℤ→ List (ℕ× ℤ)→ ℕ
 | _,[]=>0
 | lam,y :: ps =>
   if ò n ε ξ y.1 y.2∧ lam < y.2 then ό n ε ξ (ú n ε ξ y.1 y.2) ps+1
   else ό n ε ξ lam ps
def ś (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)):ℕ× ℤ→ Prop:=fun q=>ù n ε ξ q.1 q.2
open Classical in
lemma be : ∀ (ps : List (ℕ × ℤ)) (lam : ℤ) (R : ℕ), R ≤ ό n ε ξ lam ps →
    𝒝 (ε* R)* 𝒝 (-(Œ (ś n ε ξ) ps:ℝ))≤ zF n ε ξ lam R ps
  | ps,lam,0,_=>by
    have:zF n ε ξ lam 0 ps=1:=by cases ps <;> rfl
    rw [this,𝓅,mul_zero,𝓯,one_mul,𝒵]
    have:(0:ℝ)≤ Œ (ś n ε ξ) ps:=𝓆 _
    linarith
  | [],lam,R+1,h=>by simp [ό] at h
  | y :: ps, lam, R + 1, h => by
    simp only [zF,ό,Œ] at h ⊢
    by_cases hc:ò n ε ξ y.1 y.2∧ lam < y.2
    · simp only [hc,and_self,if_true] at h ⊢
      have ih:=be ps (ú n ε ξ y.1 y.2) R (by omega)
      have hnw:¬ ś n ε ξ y:=fun hw=>(ϝ.mp hw).2.2 hc.1
      simp only [hnw,if_false,zero_add]
      have e:𝒝 (ε*((R+1:ℕ):ℝ))= 𝒝 ε* 𝒝 (ε* R):=by
        rw [← 𝒯]; push_cast; ring_nf
      rw [e,È]
      exact Á ih (𝒞 _).le
    · simp only [hc,if_false] at h ⊢
      have ih:=be ps lam (R+1) h
      by_cases hw:ś n ε ξ y
      · have hw' : ù n ε ξ y.1 y.2 := hw
        simp only [hw,hw',if_true]
        have e : 𝒝 (-(((1 + Œ (ś n ε ξ) ps : ℕ)) : ℝ)) = 𝒝 (-1)* 𝒝 (-(Œ (ś n ε ξ) ps:ℝ)):=by
          rw [← 𝒯]; push_cast; ring_nf
        rw [e]
        calc 𝒝 (ε*((R+1:ℕ):ℝ)) *
              (𝒝 (-1)* 𝒝 (-(Œ (ś n ε ξ) ps:ℝ)))
            = 𝒝 (-1)*(𝒝 (ε*((R+1:ℕ):ℝ)) * 𝒝 (-(Œ (ś n ε ξ) ps:ℝ))):=by ring
          _≤ _:=Á ih (𝒞 _).le
      · have hw':¬ ù n ε ξ y.1 y.2:=hw
        simp only [hw,hw',if_false,zero_add,one_mul]
        exact ih
lemma di (hε:0≤ ε) (y:ℕ× ℤ) (R:ℕ) (ps:List (ℕ× ℤ)) :
    0≤ ſ n ε ξ y.1 y.2 R ps∧ ſ n ε ξ y.1 y.2 R ps≤ 𝒝 (ε* R):=by
  unfold ſ
  split_ifs with h
  · obtain ⟨a, b⟩ := ϟ (n := n) (ξ := ξ) hε (ú n ε ξ y.1 y.2) (R - 1) ps
    refine ⟨Ã (𝒞 _).le a,?_⟩
    calc 𝒝 ε* zF n ε ξ (ú n ε ξ y.1 y.2) (R-1) ps
        ≤ 𝒝 ε* 𝒝 (ε*((R-1:ℕ):ℝ)) :=
          Á b (𝒞 _).le
      _ = 𝒝 (ε* R):=by
          rw [← 𝒯,𝒶 h.2]; push_cast; ring_nf
  · exact ϟ hε _ _ _
lemma dP (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
  {q:ℕ× ℤ} (hq:ò n ε ξ q.1 q.2) :
  q.2≤ ú n ε ξ q.1 q.2∧((ú n ε ξ q.1 q.2:ℝ)- q.2)≤2* ů n ε ξ q:=by
 have h74:=΢ hn hξ qb (ρ:=1) Ü (by norm_num; linarith) q hq
 obtain ⟨qak,qn, -, -⟩:=h74
 have hq':(q.1,q.2)= q:=rfl
 unfold ő ar at qak
 obtain ⟨h1,h2,h3⟩:=qak
 unfold ú
 rw [hq']
 refine ⟨h2,?_⟩
 have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
 have hl2:=𝔎
 have hj:(0:ℝ)≤(q.1:ℝ)-(ì n ε ξ q).1:=by
  have:((ì n ε ξ q).1:ℝ)≤ q.1:=by exact_mod_cast h1
  linarith
 have h2':(q.2:ℝ)≤(ì n ε ξ q).2:=by exact_mod_cast h2
 have h4:(((ì n ε ξ q).2:ℝ)- q.2)* 𝒜 2≤ ů n ε ξ q:=by
  nlinarith
 nlinarith
def Β (K W₀:ℕ):ℕ→ ℕ→ ℕ
 | i,0=>i
 | i,R+1=>Β K W₀ (i+ K*4^ i+ W₀) R
lemma et (K W₀:ℕ):∀ R i,i≤ Β K W₀ i R
 | 0,_=>Ü
 | R+1,i=>Ä (by omega) (et K W₀ R (i+ K*4^ i+ W₀))
lemma bT (K W₀:ℕ):∀ R i i',i≤ i'→ Β K W₀ i R≤ Β K W₀ i' R
   | 0,_,_,h=>h
   | R+1,i,i',h=>bT K W₀ R _ _ (by
      have:4^ i≤4^ i':=𝓄 (by norm_num) h
      have:K*4^ i≤ K*4^ i':=𝓣 K this
      omega)
lemma gX (K W₀:ℕ) (R i:ℕ):Β K W₀ i R≤ Β K W₀ i (R+1) :=
 bT K W₀ R _ _ (by omega)
open Classical in
lemma jb (hn : 1 ≤ n) (hξ : ¬ 3 ∣ ξ.val) (qb : 0 < ε) (hε : 18 * ε ≤ 1 / 100)
    {K W₀:ℕ} (hK:1≤ K) (y:ℕ× ℤ) (ps:List (ℕ× ℤ)) (hv:Ϥ y ps)
    (hS:∀ p≤ ps.length,1≤(ã y ps p).1∧(ã y ps p).1≤ n/2)
    (hE : ∀ p ≤ ps.length, ò n ε ξ (ã y ps p).1 (ã y ps p).2 →
      ů n ε ξ (ã y ps p) < K*4^ p)
    (hW:Œ (ś n ε ξ) (y :: ps) < W₀) :
    ∀ R i (lam : ℤ), i ≤ ps.length → (lam : ℝ) ≤ (ã y ps i).2 + 2 * K * 4 ^ i →
      Β K W₀ i R≤ ps.length→ R≤ ό n ε ξ lam (ps.drop i):=by
  have ä:∀ e≤ ps.length,ò n ε ξ (ã y ps e).1 (ã y ps e).2 →
      ((ú n ε ξ (ã y ps e).1 (ã y ps e).2:ℤ):ℝ) ≤
        (ã y ps e).2+2* K*4^ e:=by
    intro e he hB
    have h1:=(dP hn hξ qb hε hB).2
    have h2:=hE e he hB
    nlinarith
  intro R
  induction R with
  | zero=>intros; exact 𝓲 _
  | succ R ih =>
    intro i lam hi qon hτ
    set T:=ps.length with hT
    set d:=K*4^ i with hd
    have hτ':Β K W₀ (i+ d+ W₀) R≤ T:=hτ
    have hge:=et K W₀ R (i+ d+ W₀)
    have hd1:1≤ d:=𝔙.mpr (by positivity)
    obtain ⟨q, hq1, hq2, hqB⟩ : ∃ q, i + d ≤ q ∧ q < i + d + W₀ ∧
        ò n ε ξ (ã y ps q).1 (ã y ps q).2:=by
      by_contra hcon
      push Not at hcon
      have : W₀ ≤ Œ (ś n ε ξ) (y :: ps) := by
        rw [dY]
        calc W₀ = ∑ p ∈ Ico (i + d) (i + d + W₀), 1 := by simp
          _ ≤ ∑ p ∈ Ico (i + d) (i + d + W₀),
              (if ś n ε ξ (ã y ps p) then 1 else 0):=by
            apply 𝒭
            intro p hp
            have hp':=𝒻.mp hp
            have hw:ś n ε ξ (ã y ps p):=ϝ.mpr
              ⟨(hS p (by omega)).1,(hS p (by omega)).2,hcon p hp'.1 hp'.2⟩
            simp [hw]
          _ ≤ ∑ p ∈ range (T + 1), (if ś n ε ξ (ã y ps p) then 1 else 0) := by
            apply ĝ
            intro p hp; simp only [𝒻] at hp; simp only [𝓇]; omega
      omega
    have hlq : lam < (ã y ps q).2 := by
      have h:=(bW ps y hv i q (by omega) (by omega)).2
      have h':((ã y ps i).2:ℝ)+3*((q- i:ℕ):ℝ)≤(ã y ps q).2:=by
        exact_mod_cast h
      have hqi:(d:ℝ)≤((q- i:ℕ):ℝ):=by exact_mod_cast (by omega:d≤ q- i)
      have hd':(1:ℝ)≤ d:=by exact_mod_cast hd1
      have:(d:ℝ)= K*4^ i:=by rw [hd]; push_cast; ring
      have:((lam:ℤ):ℝ) < (ã y ps q).2:=by nlinarith
      exact_mod_cast this
    have visit : ∀ e, i < e → e ≤ q → ò n ε ξ (ã y ps e).1 (ã y ps e).2 →
        R≤ ό n ε ξ (ú n ε ξ (ã y ps e).1 (ã y ps e).2) (ps.drop e) :=
      fun e h1 h2 hB => ih e _ (by omega) (ä e (by omega) hB)
        (Ä (bT K W₀ R e (i+ d+ W₀) (by omega)) hτ')
    have inner : ∀ k i', i ≤ i' → i' < q → q - 1 - i' = k →
        R+1≤ ό n ε ξ lam (ps.drop i'):=by
      intro k
      induction k with
      | zero =>
        intro i' h1 h2 h3
        have he:i'+1= q:=by omega
        rw [bF ps y i' (by omega)]
        simp only [ό]
        rw [he,if_pos ⟨hqB,hlq⟩]
        exact 𝕥 (visit q (by omega) Ü hqB) 1
      | succ k ihk =>
        intro i' h1 h2 h3
        rw [bF ps y i' (by omega)]
        simp only [ό]
        split_ifs with hc
        · exact 𝕥 (visit (i'+1) (by omega) (by omega) hc.1) 1
        · exact ihk (i'+1) (by omega) (by omega) (by omega)
    exact inner (q-1- i) i Ü (by omega) rfl
lemma jq (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
    {K W₀:ℕ} (hK:1≤ K) (y:ℕ× ℤ) (ps:List (ℕ× ℤ)) (hv:Ϥ y ps)
    (hS:∀ p≤ ps.length,1≤(ã y ps p).1∧(ã y ps p).1≤ n/2)
    (hE:∀ p≤ ps.length,ò n ε ξ (ã y ps p).1 (ã y ps p).2 →
     ů n ε ξ (ã y ps p) < K*4^ p)
    (hW:Œ (ś n ε ξ) (y :: ps) < W₀) (R:ℕ) (hτ:Β K W₀ 0 R≤ ps.length) :
    𝒝 (ε* R)* 𝒝 (-(W₀:ℝ))≤ ſ n ε ξ y.1 y.2 R ps:=by
  have hc:(Œ (ś n ε ξ) ps:ℝ)≤ W₀:=by
    have:=iL (ś n ε ξ) y ps
    exact_mod_cast (by omega:Œ (ś n ε ξ) ps≤ W₀)
  have qet:𝒝 (-(W₀:ℝ))≤ 𝒝 (-(Œ (ś n ε ξ) ps:ℝ)) :=
    𝒠.mpr (by linarith)
  have hTC:=jb hn hξ qb hε hK y ps hv hS hE hW
  unfold ſ
  split_ifs with h
  · have hy0:ã y ps 0= y:=Znp y ps
    have hB:ò n ε ξ (ã y ps 0).1 (ã y ps 0).2:=by rw [hy0]; exact h.1
    have h1:=(dP hn hξ qb hε h.1).2
    have h2:=hE 0 (𝓲 _) hB
    rw [hy0] at h2
    have ä:((ú n ε ξ y.1 y.2:ℤ):ℝ)≤(ã y ps 0).2+2* K*4^0:=by
     rw [hy0]; simp only [pow_zero,mul_one]; linarith
    have htc:=hTC (R-1) 0 (ú n ε ξ y.1 y.2) (𝓲 _) ä
     (Ä (by have:=gX K W₀ (R-1) 0; rwa [𝓓 h.2] at this) hτ)
    rw [𝖁] at htc
    have hz:=be ps (ú n ε ξ y.1 y.2) (R-1) htc
    have e:𝒝 (ε* R)= 𝒝 ε* 𝒝 (ε*((R-1:ℕ):ℝ)):=by
     rw [← 𝒯,𝒶 h.2]; push_cast; ring_nf
    rw [e,È]
    apply Á _ (𝒞 _).le
    calc 𝒝 (ε*((R-1:ℕ):ℝ))* 𝒝 (-(W₀:ℝ))
        ≤ 𝒝 (ε*((R-1:ℕ):ℝ))* 𝒝 (-(Œ (ś n ε ξ) ps:ℝ)) :=
          Á qet (𝒞 _).le
     _≤ _:=hz
  · have ä:((y.2:ℤ):ℝ)≤(ã y ps 0).2+2* K*4^0:=by
     rw [Znp]; have:(0:ℝ)≤2* K*4^0:=by positivity
     linarith
    have htc:=hTC R 0 y.2 (𝓲 _) ä hτ
    rw [𝖁] at htc
    have hz:=be ps y.2 R htc
    calc 𝒝 (ε* R)* 𝒝 (-(W₀:ℝ))
        ≤ 𝒝 (ε* R)* 𝒝 (-(Œ (ś n ε ξ) ps:ℝ)) :=
          Á qet (𝒞 _).le
     _≤ _:=hz
open Classical in
def ý (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (S:ℝ) (j:ℕ) (l:ℤ):ℝ :=
 if ò n ε ξ j l∧ S≤ ů n ε ξ (j,l) then 1 else 0
lemma 𝓕 (S:ℝ) (j:ℕ) (l:ℤ):0≤ ý n ε ξ S j l∧ ý n ε ξ S j l≤1:=by
 unfold ý; split_ifs <;> norm_num
def c8 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (K W₀ R j₀:ℕ) (M:ℝ)
  (y:ℕ× ℤ) (ps:List (ℕ× ℤ)):ℝ := 𝒝 (-ε^3* W₀)+ Ś j₀ M (ã y ps ps.length).1 +
  ∑ p∈ range (ps.length+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 + 𝒝 (W₀- ε* R)* ſ n ε ξ y.1 y.2 R ps
lemma jE (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
     {K W₀ R:ℕ} (hK:1≤ K) (j₀:ℕ) (M:ℝ) (hjM:(j₀:ℝ)+9/10* M≤((n/2:ℕ):ℝ))
     (y:ℕ× ℤ) (hy:j₀ < y.1) (ps:List (ℕ× ℤ)) (hv:Ϥ y ps)
     (hτ:Β K W₀ 0 R≤ ps.length) :
     ((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod≤ c8 n ε ξ K W₀ R j₀ M y ps:=by
   unfold c8
   set T:=ps.length with hT
   obtain ⟨P0,P1⟩:=d2 n qb.le ξ (y :: ps)
   have hz:=(di (n:=n) (ξ:=ξ) qb.le y R ps).1
   have hf:=Υ j₀ M (ã y ps T).1
   have hs:0≤∑ p∈ range (T+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 := 𝒽 fun p _=>(𝓕 _ _ _).1
   have he1:0≤ 𝒝 (-ε^3* W₀):=(𝒞 _).le
   have hez:0≤ 𝒝 (W₀- ε* R)* ſ n ε ξ y.1 y.2 R ps :=
     Ã (𝒞 _).le hz
   by_cases hc:W₀≤ Œ (ś n ε ξ) (y :: ps)
   · have:((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod≤ 𝒝 (-ε^3* W₀):=by
       rw [bM]
       have h0:=𝒞 (-ε^3)
       have h1:𝒝 (-ε^3)≤1:=by
        rw [𝒵]; have:=Ð qb.le 3; linarith
       calc 𝒝 (-ε^3)^ Œ (fun q=>ù n ε ξ q.1 q.2) (y :: ps)
          ≤ 𝒝 (-ε^3)^ W₀:=pow_le_pow_of_le_one h0.le h1 hc
        _= 𝒝 (-ε^3* W₀):=by rw [← 𝓛]; ring_nf
     linarith
   push Not at hc
   by_cases qcr:Ś j₀ M (ã y ps T).1=1
   · rw [qcr]; linarith
   have hfar0:(ã y ps T).1≤ n/2:=by
     unfold Ś at qcr
     split_ifs at qcr with h
     · exact absurd rfl qcr
     · push Not at h
       have:((ã y ps T).1:ℝ) < ((n/2:ℕ):ℝ):=by linarith
       exact_mod_cast this.le
   by_cases q7:∃ p≤ T,ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2=1
   · obtain ⟨p,hp,hb⟩:=q7
     have:ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 ≤
        ∑ p∈ range (T+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 := 𝕒 (f:=fun p=>ý n ε ξ (K*4^ p) (ã y ps p).1
        (ã y ps p).2) (fun p _=>(𝓕 _ _ _).1) (𝓇.mpr (by omega))
     linarith
   push Not at q7
   have hS:∀ p≤ T,1≤(ã y ps p).1∧(ã y ps p).1≤ n/2:=by
     intro p hp
     have h1:=(bW ps y hv 0 p (𝓲 _) hp).1
     have h2:=(bW ps y hv p T hp Ü).1
     rw [Znp] at h1
     constructor <;> omega
   have hE:∀ p≤ T,ò n ε ξ (ã y ps p).1 (ã y ps p).2 →
       ů n ε ξ (ã y ps p) < K*4^ p:=by
     intro p hp hB
     have:=q7 p hp
     unfold ý at this
     by_contra q9
     push Not at q9
     exact this (if_pos ⟨hB,q9⟩)
   have hzs:=jq hn hξ qb hε hK y ps hv hS hE hc R hτ
   have hone:1≤ 𝒝 (W₀- ε* R)* ſ n ε ξ y.1 y.2 R ps:=by
     have e:𝒝 (W₀- ε* R)*(𝒝 (ε* R)* 𝒝 (-(W₀:ℝ)))=1:=by
       rw [← 𝒯,← 𝒯]; ring_nf; exact 𝓯
     rw [← e]
     exact Á hzs (𝒞 _).le
   linarith
end
end À
end Tao_Sec7Case3White

section Tao_Sec7Case3Final
open Finset Filter Topology
namespace À
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
def 𝖖 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (K W₀ R j₀:ℕ) (M:ℝ) (T:ℕ)
  (y:ℕ× ℤ) (ps:List (ℕ× ℤ)):ℝ := 𝒝 (-ε^3* W₀)+ Ś j₀ M (ã y ps T).1 +
  ∑ p∈ range (T+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 + 𝒝 (W₀- ε* R)* ſ n ε ξ y.1 y.2 R ps
lemma i5 (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
     {c₀:ℝ} (hW:𝕋 ε c₀) (hεc:𝒝 ε*(1-(1- 𝒝 (-1))* c₀)≤1)
     {K W₀ R T:ℕ} (hK:1≤ K) (hτ:Β K W₀ 0 R≤ T) (j₀:ℕ) (M:ℝ)
     (hjM:(j₀:ℝ)+9/10* M≤((n/2:ℕ):ℝ)) (L l₀:ℤ) :
     à (ñ n ε ξ (T+1) (fun _ _=>1)) L j₀ l₀ ≤ 𝒝 (-ε^3* W₀)+ 𝒝 (W₀- ε* R)* 𝒝 ε +
      à (ç T (fun j' _=>Ś j₀ M j')) L j₀ l₀ +
      ∑ p∈ range (T+1),à (ç p (ý n ε ξ (K*4^ p))) L j₀ l₀:=by
  set c₁:=𝒝 (-ε^3* W₀) with hc₁
  set cz:=𝒝 (W₀- ε* R) with hcz
  set c:=c₁+ cz* 𝒝 ε with hc
  have qo5:0≤ c₁:=(𝒞 _).le
  have qd5:0≤ cz:=(𝒞 _).le
  have qt:0≤ c:=by positivity
  set far:ℕ→ ℤ→ ℝ:=fun j' _=>Ś j₀ M j' with qcr
  set big:ℕ→ ℕ→ ℤ→ ℝ:=fun p=>ý n ε ξ (K*4^ p) with q7
  have far0:∀ j' l',0≤ far j' l':=fun j' _=>(Υ j₀ M j').1
  have far1:∀ j' l',far j' l'≤1:=fun j' _=>(Υ j₀ M j').2
  have bigb:∀ p j' l',0≤ big p j' l'∧ big p j' l'≤1:=fun p j' l'=>𝓕 _ _ _
  have itF:=ŏ far0 far1 T
  have itB:∀ p j' l',0≤ ç p (big p) j' l'∧ ç p (big p) j' l'≤1 :=
     fun p=>ŏ (fun a b=>(bigb p a b).1) (fun a b=>(bigb p a b).2) p
  set S:ℕ→ ℤ→ ℝ:=fun j' l'=>∑ p∈ range (T+1),ç p (big p) j' l' with hS
  have S0:∀ j' l',0≤ S j' l':=fun j' l'=>𝒽 fun p _=>(itB p j' l').1
  have S1:∀ j' l',S j' l'≤ T+1:=fun j' l'=>by
     have:S j' l'≤∑ p∈ range (T+1),(1:ℝ):=𝒭 fun p _=>(itB p j' l').2
     simpa using this
  have hpt:∀ j' l',j₀ < j' →
      ñ n ε ξ (T+1) (fun _ _=>1) j' l'≤ c+(ç T far j' l'+ S j' l'):=by
     intro j' l' qp
     set y:ℕ× ℤ:=(j',l') with hy
     have e1:ñ n ε ξ (T+1) (fun _ _=>1) j' l' =
        ô T (fun ps=>((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) j' l' :=
      cp n ε ξ T y
     have hzb:=fun ps=>di (n:=n) (ξ:=ξ) qb.le y R ps
     have hfl:∀ ps:List (ℕ× ℤ),0≤ Ś j₀ M (ã y ps T).1 ∧
        Ś j₀ M (ã y ps T).1≤1:=fun ps=>Υ _ _ _
     have hsl:∀ ps:List (ℕ× ℤ),
        0≤∑ p∈ range (T+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 ∧
        ∑ p∈ range (T+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2≤ T+1:=by
      intro ps
      refine ⟨𝒽 fun p _=>(𝓕 _ _ _).1,?_⟩
      have:∑ p∈ range (T+1),ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2 ≤
           ∑ p∈ range (T+1),(1:ℝ):=𝒭 fun p _=>(𝓕 _ _ _).2
      simpa using this
     have qh:ô T (fun ps=>((y :: ps).map fun q=>wf n ε ξ q.1 q.2).prod) y.1 y.2 ≤
        ô T (𝖖 n ε ξ K W₀ R j₀ M T y) y.1 y.2:=by
      refine cK (B:=1) (B':=c₁+1+(T+1)+ cz* 𝒝 (ε* R)) T _ _
        (fun ps=>d2 n qb.le ξ _) (fun ps=>?_) y (fun ps q2 hv=>?_)
      · unfold 𝖖
        have h1:=hfl ps; have h2:=hsl ps
        have h3:=Ã qd5 (hzb ps).1
        have h4:=Á (hzb ps).2 qd5
        exact ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩
      · have h:=jE hn hξ qb hε hK j₀ M hjM y qp ps hv (q2 ▸ hτ)
        unfold c8 at h; unfold 𝖖; rw [← q2]; exact h
     have qac:ô T (𝖖 n ε ξ K W₀ R j₀ M T y) y.1 y.2 =
        c₁+ ç T far j' l'+ S j' l'+ cz* ô T (ſ n ε ξ y.1 y.2 R) j' l':=by
      unfold 𝖖
      rw [al (B:=c₁+1+(T+1)) (B':=cz* 𝒝 (ε* R)) T _ _
        (fun ps=>⟨by linarith [(hfl ps).1,(hsl ps).1],by linarith [(hfl ps).2,(hsl ps).2]⟩)
        (fun ps=>⟨Ã qd5 (hzb ps).1,Á (hzb ps).2 qd5⟩)]
      rw [al (B:=c₁+1) (B':=T+1) T _ _
        (fun ps=>⟨by linarith [(hfl ps).1],by linarith [(hfl ps).2]⟩) hsl]
      rw [al (B:=c₁) (B':=1) T _ _ (fun _=>⟨qo5,Ü⟩) hfl]
      rw [ϰ,𝔽,
        jy (range (T+1)) T
           (fun p ps=>ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2)
           (fun p ps=>𝓕 _ _ _)]
      have hf:ô T (fun ps=>Ś j₀ M (ã y ps T).1) y.1 y.2= ç T far j' l' :=
        (bw far T T Ü y).symm
      have hs:∑ p∈ range (T+1),ô T
           (fun ps=>ý n ε ξ (K*4^ p) (ã y ps p).1 (ã y ps p).2) y.1 y.2 =
           S j' l':=by
        simp only [hS]
        refine 𝒢 rfl fun p hp=>?_
        exact (bw (big p) T p (by simp at hp; omega) y).symm
      rw [hf,hs]
     have h79:=kd qb.le hn hξ hW hεc T R j' l'
     have:ô T (𝖖 n ε ξ K W₀ R j₀ M T y) y.1 y.2≤ c+(ç T far j' l'+ S j' l'):=by
      rw [qac]
      have:=Á h79 qd5
      linarith
     rw [e1]; exact qh.trans this
  set G:ℕ→ ℤ→ ℝ:=fun j' l' =>
     if j₀ < j' then ñ n ε ξ (T+1) (fun _ _=>1) j' l' else 0 with hG
  have bst:=Ź (n:=n) (ξ:=ξ) qb.le (g:=fun _ _=>(1:ℝ))
     (fun _ _=>Ë) (fun _ _=>Ü) (T+1)
  have G0:∀ j' l',0≤ G j' l'∧ G j' l'≤1:=fun j' l'=>by
     simp only [hG]; split_ifs
     · exact bst j' l'
     · exact ⟨Ü,Ë⟩
  have e2:à (ñ n ε ξ (T+1) (fun _ _=>1)) L j₀ l₀= à G L j₀ l₀ :=
     gL L j₀ l₀ (fun j' l' hj=>by simp [hG,hj])
  set H:ℕ→ ℤ→ ℝ:=fun j' l'=>ç T far j' l'+ S j' l' with hH
  have H0:∀ j' l',0≤ H j' l'∧ H j' l'≤1+(T+1):=fun j' l' =>
     ⟨Ô (itF j' l').1 (S0 j' l'),Ñ (itF j' l').2 (S1 j' l')⟩
  have qpy:∀ j' l',G j' l'≤ c+ H j' l':=fun j' l'=>by
     simp only [hG,hH]; split_ifs with hj
     · exact hpt j' l' hj
     · have:=(H0 j' l').1; linarith
  have hT0:(0:ℝ)≤ T:=T.cast_nonneg
  have hT1:(1:ℝ)≤1+(T+1):=by linarith
  have qal:=aV (B:=1) (B':=max c 1+(1+(T+1))) Ü
     (by have:=Æ c 1; linarith) (fun a b=>(G0 a b).1) (fun a b=>(G0 a b).2)
     (fun a b=>Ô qt (H0 a b).1)
     (fun a b=>Ñ (Ç c 1) (H0 a b).2) qpy L j₀ l₀
  have qg8:à (fun j' l'=>c+ H j' l') L j₀ l₀= c+ à H L j₀ l₀:=by
     rw [ϴ (g:=fun _ _=>c) (B:=max c 1) (B':=1+(T+1)) (Æ _ _) hT1
      (fun _ _=>qt) (fun _ _=>Ç _ _) (fun a b=>(H0 a b).1) (fun a b=>(H0 a b).2),
      ee]
  have qlm:à H L j₀ l₀= à (ç T far) L j₀ l₀+ à S L j₀ l₀ :=
     ϴ (B:=1) (B':=T+1) Ü (by linarith)
      (fun a b=>(itF a b).1) (fun a b=>(itF a b).2) S0 S1 L j₀ l₀
  have qg:à S L j₀ l₀=∑ p∈ range (T+1),à (ç p (big p)) L j₀ l₀ :=
     jZ (range (T+1)) (fun p=>ç p (big p)) (fun p a b=>(itB p a b).1)
      (fun p a b=>(itB p a b).2) L j₀ l₀
  rw [e2]
  calc à G L j₀ l₀≤ à (fun j' l'=>c+ H j' l') L j₀ l₀:=qal
     _= c+(à (ç T far) L j₀ l₀+∑ p∈ range (T+1),à (ç p (big p)) L j₀ l₀):=by
        rw [qg8,qlm,qg]
     _= _:=by simp only [hc,q7]; ring
end
def ϵ (ε:ℝ):Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ C₀ : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n), ¬ (3 ∣ ξ.val) →
    ∀ m:ℕ,C₀≤ m→ m+1≤ n/2→∀ l:ℤ,aY n ε ξ m l →
    ∀ (p : ℕ) (S a : ℝ), 1 ≤ S → S ≤ ((m : ℝ) + 1) ^ (2 / 5 : ℝ) →
      (p:ℝ)≤((m:ℝ)+1)^(1/10:ℝ)→1≤ a →
      à (ç p (ý n ε ξ S)) (ú n ε ξ (n / 2 - (m + 1)) l) (n / 2 - (m + 1)) l ≤
        C* a^2*(1+ p)/ S+ C* 𝒝 (-(c* a^2*(1+ p)))
lemma Zx (p:ℕ):(1+(p:ℝ))/4^ p≤(1/2)^ p:=by
 have h1:(1+(p:ℝ))≤2^ p:=by
  have:=𝕪 (n:=p)
  have:((p+1:ℕ):ℝ)≤((2^ p:ℕ):ℝ):=by exact_mod_cast this
  push_cast at this; linarith
 rw [div_le_iff₀ (by positivity),show (4:ℝ)^ p=2^ p*2^ p by
  rw [← mul_pow]; norm_num,← È,← mul_pow]
 norm_num; exact h1
set_option maxHeartbeats 1000000 in
lemma ia {ε:ℝ} (qb:0 < ε) (hε:18* ε≤1/100) {c₀:ℝ}
   (hWE:𝕋 ε c₀) (hεc:𝒝 ε*(1-(1- 𝒝 (-1))* c₀)≤1)
   (qaj:ϵ ε) (hT:Ϡ ε):bV ε:=by
  intro A hA
  set δ:ℝ:=(10:ℝ)^(-A-1) with hδ
  have hδ0:0 < δ:=by positivity
  have hδ1:δ≤1:=𝓘 (by norm_num) (by linarith)
  obtain ⟨C,c,hc,C₁,qaj⟩:=qaj
  set C':=max C 0 with hC'
  have qky:0≤ C':=Æ _ _
  set X:ℝ:=𝒜 (32*(C'+1)/ δ)+1 with hX
  set q:ℝ:=𝒝 (-X) with hq
  have hq0:0 < q:=𝒞 _
  have hqe:q= δ/(32*(C'+1))* 𝒝 (-1):=by
   rw [hq,hX,neg_add,𝒯,𝓴,𝒿 (by positivity)]
   field_simp
  have he1:𝒝 (-1)≤1:=by rw [𝒵]; norm_num
  have hq2 : q ≤ 1 / 2 := by
   rw [hqe]
   have:δ/(32*(C'+1))≤1/32:=by
      rw [div_le_iff₀ (by positivity)]; nlinarith
   nlinarith [𝒞 (-1)]
  have hCq:2* C'* q≤ δ/8:=by
   rw [hqe]
   have h1:C'/(C'+1)≤1:=by rw [div_le_one (by positivity)]; linarith
   have : 2 * C' * (δ / (32 * (C' + 1)) * 𝒝 (-1)) =
        δ/16*(C'/(C'+1))* 𝒝 (-1):=by field_simp; ring
   rw [this]
   have:δ/16*(C'/(C'+1))* 𝒝 (-1)≤ δ/16*1*1:=by
      gcongr
   linarith
  have hX0:0≤ X:=by
   have:1≤32*(C'+1)/ δ:=by rw [le_div_iff₀ hδ0]; nlinarith
   have:=𝓋 this; linarith
  set a:ℝ:=𝓌 (max 1 (X/ c)) with ha
  have ha2:a^2= max 1 (X/ c):=𝖈 (by positivity)
  have ha1:1≤ a:=by rw [ha]; exact ŉ.mpr (Ç _ _)
  have hca:X≤ c* a^2:=by
   rw [ha2]
   have:X/ c≤ max 1 (X/ c):=Æ _ _
   rw [div_le_iff₀ hc] at this; linarith
  set K:ℕ:=⌈16* C'* a^2/ δ⌉₊+1 with hK
  have hK1:1≤ K:=by omega
  have hKr:16* C'* a^2/ δ≤ K:=by
   have:=𝓎 (16* C'* a^2/ δ)
   rw [hK]; push_cast; linarith
  have qz:(0:ℝ) < K:=by exact_mod_cast hK1
  set W₀:ℕ:=⌈𝒜 (4/ δ)/ ε^3⌉₊ with hW₀
  set R:ℕ:=⌈(W₀+ ε+ 𝒜 (4/ δ))/ ε⌉₊ with hR
  have hW₀e : 𝒝 (-ε ^ 3 * W₀) ≤ δ / 4 := by
   have h1:𝒜 (4/ δ)/ ε^3≤ W₀:=𝓎 _
   have h2:𝒜 (4/ δ)≤ ε^3* W₀:=by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
   calc 𝒝 (-ε^3* W₀)≤ 𝒝 (-𝒜 (4/ δ)):=𝒠.mpr (by linarith)
      _= δ/4:=by rw [𝓴,𝒿 (by positivity)]; field_simp
  have hRe : 𝒝 (W₀ - ε * R) * 𝒝 ε ≤ δ / 4 := by
   have h1:(W₀+ ε+ 𝒜 (4/ δ))/ ε≤ R:=𝓎 _
   have h2:W₀+ ε+ 𝒜 (4/ δ)≤ ε* R:=by
      rw [div_le_iff₀ qb] at h1; linarith
   rw [← 𝒯]
   calc 𝒝 (W₀- ε* R+ ε)≤ 𝒝 (-𝒜 (4/ δ)):=𝒠.mpr (by linarith)
      _= δ/4:=by rw [𝓴,𝒿 (by positivity)]; field_simp
  set T:ℕ:=Β K W₀ 0 R with ql0
  obtain ⟨C₂,hT⟩:=hT A hA T
  have ev1:∀ᶠ m:ℕ in atTop,((m:ℝ)+1)^(-A)≤ δ/2:=by
   have : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-A)) atTop (𝓝 0) := by
      have h:=(tendsto_rpow_neg_atTop hA).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact h
   exact (tendsto_order.1 this).2 _ (by positivity) |>.mono fun m hm=>hm.le
  have ev2 : ∀ᶠ m : ℕ in atTop, (K : ℝ) * 4 ^ T ≤ ((m : ℝ) + 1) ^ (2 / 5 : ℝ) := by
   have h:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 2/5)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
   exact h.eventually_ge_atTop _
  have ev3 : ∀ᶠ m : ℕ in atTop, (T : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / 10 : ℝ) := by
   have h:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/10)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
   exact h.eventually_ge_atTop _
  obtain ⟨C₃,hC₃⟩:=eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨T+1,max (max C₁ C₂) C₃,fun n hn ξ hξ m hm qr l hD=>?_⟩
  obtain ⟨hm1,hm2,hm3⟩:=hC₃ m (le_of_max_le_right hm)
  set j₀:=n/2-(m+1) with hj₀
  set M:ℝ:=(m:ℝ)+1 with hM
  have hjM:(j₀:ℝ)+9/10* M≤((n/2:ℕ):ℝ):=by
   have:(j₀:ℝ)=((n/2:ℕ):ℝ)- M:=by rw [hj₀,𝒶 qr]; push_cast; ring
   rw [this]; have:(0:ℝ)≤ M:=by positivity
   linarith
  have hfw:=i5 (W₀:=W₀) (R:=R) (T:=T) hn hξ qb hε hWE hεc hK1 Ü j₀ M hjM (ú n ε ξ j₀ l) l
  have qla:=hT n hn ξ hξ m (Ä (Æ _ _) (le_of_max_le_left hm)) qr l hD
  have qj : ∀ p ∈ range (T + 1),
      à (ç p (ý n ε ξ (K * 4 ^ p))) (ú n ε ξ j₀ l) j₀ l ≤
        C'* a^2/ K*(1/2)^ p+ C'* q*(1/2)^ p:=by
   intro p hp
   have hpT:p≤ T:=by simp at hp; omega
   have hS1:(1:ℝ)≤ K*4^ p:=by
      have:(1:ℝ)≤ K:=by exact_mod_cast hK1
      have:(1:ℝ)≤4^ p:=Ù (by norm_num)
      nlinarith
   have hS2:(K:ℝ)*4^ p≤ M^(2/5:ℝ):=by
      refine Ä ?_ hm2
      have:(4:ℝ)^ p≤4^ T:=pow_le_pow_right₀ (by norm_num) hpT
      exact Á this qz.le
   have hp2:(p:ℝ)≤ M^(1/10:ℝ):=Ä (by exact_mod_cast hpT) hm3
   have h:=qaj n hn ξ hξ m (Ä (Ç _ _) (le_of_max_le_left hm)) qr l hD
      p (K*4^ p) a hS1 hS2 hp2 ha1
   refine h.trans (Ñ ?_ ?_)
   ·
      have h4:=Zx p
      have e:C* a^2*(1+ p)/(K*4^ p)= C* a^2/ K*((1+ p)/4^ p):=by
        field_simp
      rw [e]
      have hC:C* a^2/ K≤ C'* a^2/ K:=by
        gcongr; exact Ç _ _
      have hC0:0≤ C'* a^2/ K:=by positivity
      have h40:0≤(1+(p:ℝ))/4^ p:=by positivity
      calc C * a ^ 2 / K * ((1 + p) / 4 ^ p) ≤ C' * a ^ 2 / K * ((1 + p) / 4 ^ p) :=
            Â hC h40
        _≤ C'* a^2/ K*(1/2)^ p:=Á h4 hC0
   ·
      have h1 : 𝒝 (-(c * a ^ 2 * (1 + p))) ≤ q * q ^ p := by
        rw [hq,← 𝓛,← 𝒯]
        apply 𝒠.mpr
        have h0:X*(1+ p)≤ c* a^2*(1+ p) :=
          Â hca (by positivity)
        have e0 : -(X*(1+ p)) = -X+(p:ℝ) * -X:=by ring
        linarith
      have h2:q* q^ p≤ q*(1/2)^ p :=
        Á (pow_le_pow_left₀ hq0.le hq2 p) hq0.le
      have h3:C* 𝒝 (-(c* a^2*(1+ p)))≤ C'* 𝒝 (-(c* a^2*(1+ p))) :=
        Â (Ç _ _) (𝒞 _).le
      calc C * 𝒝 (-(c * a ^ 2 * (1 + p))) ≤ C' * (q * (1 / 2) ^ p) :=
            h3.trans (Á (h1.trans h2) qky)
        _= C'* q*(1/2)^ p:=by ring
  have qbc:=sum_geometric_two_le (T+1)
  have qg : ∑ p ∈ range (T + 1),
      à (ç p (ý n ε ξ (K*4^ p))) (ú n ε ξ j₀ l) j₀ l≤ δ/8+ δ/8:=by
   refine (𝒭 qj).trans ?_
   rw [𝓐,← 𝒱,← 𝒱]
   have hA1:0≤ C'* a^2/ K:=by positivity
   have hA2:C'* a^2/ K*2≤ δ/8:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ qz]
      rw [div_le_iff₀ hδ0] at hKr; nlinarith
   have hB2:C'* q*2≤ δ/8:=by linarith
   have:=Á qbc hA1
   have:=Á qbc (Ã qky hq0.le)
   linarith
  have htail':à (ç T (fun j' _=>Ś j₀ M j')) (ú n ε ξ j₀ l) j₀ l≤ δ/4:=by
   refine qla.trans ?_
   have:((m:ℝ)+1)^(-A)≤ δ/2:=hm1
   linarith
  calc à (ñ n ε ξ (T+1) (fun _ _=>1)) (ú n ε ξ j₀ l) j₀ l
      ≤ δ / 4 + δ / 4 + δ / 4 + (δ / 8 + δ / 8) := by
        refine hfw.trans ?_
        gcongr
   _= δ:=by ring
lemma fY {ε:ℝ} (qb:0 < ε) (hε:18* ε≤1/100) {c₀:ℝ}
  (hWE:𝕋 ε c₀) (hεc:𝒝 ε*(1-(1- 𝒝 (-1))* c₀)≤1)
  (qaj:ϵ ε) (hT:Ϡ ε):ϸ ε :=
 Zc qb (ia qb hε hWE hεc qaj hT) hT
end À
end Tao_Sec7Case3Final

section Tao_Sec7Case3Close
open Finset Filter Topology
namespace À
lemma gi {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100) :
  𝕋 ε (1/2):=by
 intro n hn ξ hξ j l hB
 exact dZ hn hξ qb Ü qi hB
lemma gG {ε:ℝ} (qb:0≤ ε) (hε:ε≤1/100) :
  𝒝 ε*(1-(1- 𝒝 (-1))*(1/2))≤1:=by
 have he:𝒝 (-1) < 0.368:=by
  rw [𝓴]
  have:=𝕦
  rw [inv_lt_comm₀ (𝒞 1) (by norm_num)]
  linarith
 have h1:𝒝 ε* 𝒝 (-ε)=1:=by rw [← 𝒯]; simp
 have h2:1- ε≤ 𝒝 (-ε):=by have:=𝒰 (-ε); linarith
 have qd:=𝒞 ε
 have h3:𝒝 ε*(1- ε)≤1:=by nlinarith
 have h4:1-(1- 𝒝 (-1))*(1/2)≤1- ε:=by linarith
 calc 𝒝 ε*(1-(1- 𝒝 (-1))*(1/2))≤ 𝒝 ε*(1- ε) :=
       Á h4 qd.le
  _≤1:=h3
lemma fx {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (qaj:ϵ ε) (hT:Ϡ ε):ϸ ε:=by
 have hε:ε≤1/100:=cA qb qi
 have h18:18* ε≤1/100:=by
  have:(18:ℝ)≤18^121:=le_self_pow₀ (by norm_num) (by norm_num)
  nlinarith
 exact fY qb h18 (gi qb qi) (gG qb.le hε) qaj hT
lemma Zd {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (h5:Ϭ) (qaj:ϵ ε) (hT:Ϡ ε):ó :=
 Zn qb qi h5 (fx qb qi qaj hT)
lemma eT {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (qaj:ϵ ε) (hT:Ϡ ε):ó :=
 Zd qb qi g8 qaj hT
end À
end Tao_Sec7Case3Close

section Tao_Sec7Case3Tail
open Finset Filter Topology
namespace À
lemma f3 {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)} (hn:1≤ n)
  (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100) {j:ℕ} {l:ℤ}
  (hB:ò n ε ξ j l) :
  (Ε n ε ξ j l:ℝ)* 𝒜 2 < (((n/2:ℕ):ℝ)- j)* 𝒜 9:=by
 have h74:=΢ hn hξ qb (ρ:=1) Ü (by norm_num; linarith) (j,l) hB
 obtain ⟨qak,qn,qn6, -⟩:=h74
 set c:=ì n ε ξ (j,l) with hc
 set s:=ů n ε ξ (j,l) with hs
 have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
 unfold ő ar at qak
 obtain ⟨h1,h2,h3⟩:=qak
 set a:ℕ:=⌊s/ 𝒜 9⌋₊ with ha
 have ha1:(a:ℝ)* 𝒜 9≤ s:=by
  have:=𝓚 (Õ qn hl9.le)
  rw [← ha] at this
  rwa [le_div_iff₀ hl9] at this
 have ha2:s < ((a:ℝ)+1)* 𝒜 9:=by
  have:=𝓀 (s/ 𝒜 9)
  rw [← ha] at this
  rwa [div_lt_iff₀ hl9] at this
 have hq:(c.1+ a,c.2)∈ ő n ε ξ (j,l):=by
  unfold ő ar
  refine ⟨Nat.le_add_right _ _,Ü,?_⟩
  simp only [sub_self,zero_mul,add_zero]
  push_cast
  linarith
 have qb9:=(qn6 _ hq).2.1
 have hN:c.1+ a+1≤ n/2:=by simp only at qb9; omega
 have hNr:((c.1:ℝ)+ a+1)≤((n/2:ℕ):ℝ):=by exact_mod_cast hN
 have hj:((c.1:ℕ):ℝ)≤ j:=by exact_mod_cast h1
 unfold Ε
 rw [← hc]
 push_cast
 have e:((j,l).1:ℝ)= j:=rfl
 have e2:((j,l).2:ℝ)= l:=rfl
 rw [e,e2] at h3
 nlinarith
end À
end Tao_Sec7Case3Tail

section Tao_Sec7WalkTail
open Finset Filter Topology
namespace À
lemma cu (g:ℕ→ ℤ→ ℝ) {L:ℤ} {j:ℕ} {l:ℤ} (hL:L≤ l) :
  à g L j l= å g j l:=by
 rw [𝖗]
 apply ϯ
 intro j' l' h
 rw [if_pos (by omega)]
section iter
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma dr (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
     ∀ p j l,ç p (fun j' l'=>g j' l'+ g' j' l') j l= ç p g j l+ ç p g' j l
   | 0,j,l=>rfl
   | p+1,j,l=>by
     simp only [ç]
     have:ç p (fun j' l'=>g j' l'+ g' j' l') =
       fun j' l'=>ç p g j' l'+ ç p g' j' l':=by
      funext j' l'; exact dr qa qc qe qf p j' l'
     have b1:=ŏ qa qc p
     have b2:=ŏ qe qf p
     rw [this,𝓤 (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)]
lemma dj (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') (qh:∀ j l,g j l≤ g' j l) :
     ∀ p j l,ç p g j l≤ ç p g' j l
   | 0,j,l=>qh j l
   | p+1,j,l=>by
     simp only [ç]
     have b1:=ŏ qa qc p
     have b2:=ŏ qe qf p
     exact ϳ (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2)
      (fun a b=>(b2 a b).1) (fun a b=>(b2 a b).2)
      (fun a b=>dj qa qc qe qf qh p a b) j l
end iter
def aX (V:ℕ→ ℤ→ ℝ):Prop :=
 ∀ j l,∃ S,HasSum (fun c:ℕ=>â c* V (j+1) (l+((c+2:ℕ):ℤ))) S∧ S≤ V j l
section full
variable {g V:ℕ→ ℤ→ ℝ}
lemma d3 (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
  (qa:∀ j l,0≤ g j l) (hgV:∀ j l,g j l≤ V j l) (hF:aX V) (L:ℤ)
  (j:ℕ) (l:ℤ):à g L j l≤ V j l :=
 a7 Ü qa (fun j l=>(hgV j l).trans (hV1 j l)) hV0 hV1
  (dc (fun _ _ _=>hgV _ _) hF) j l
lemma df (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
     (qa:∀ j l,0≤ g j l) (hgV:∀ j l,g j l≤ V j l) (hF:aX V) :
     ∀ p j l,ç p g j l≤ V j l
   | 0,j,l=>hgV j l
   | p+1,j,l=>by
     simp only [ç]
     have b:=ŏ qa (fun j l=>(hgV j l).trans (hV1 j l)) p
     rw [← cu _ (le_refl l)]
     exact d3 hV0 hV1 (fun a b'=>(b a b').1)
      (df hV0 hV1 qa hgV hF p) hF l j l
lemma fr (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
  (qa:∀ j l,0≤ g j l) (hgV:∀ j l,g j l≤ V j l) (hF:aX V) (P:ℕ) (L:ℤ)
  (j:ℕ) (l:ℤ):à (ç P g) L j l≤ V j l:=by
 have b:=ŏ qa (fun j l=>(hgV j l).trans (hV1 j l)) P
 exact d3 hV0 hV1 (fun a b'=>(b a b').1) (df hV0 hV1 qa hgV hF P) hF
  L j l
end full
def VT (c:ℝ) (j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ):ℝ :=
 min (c*(101/100:ℝ)^(25*((j:ℤ)- j₀)-7*(l- l₀))) 1
lemma aZ {c:ℝ} (hc:0≤ c) (j₀:ℕ) (l₀:ℤ) (j:ℕ) (l:ℤ) :
  0≤ VT c j₀ l₀ j l∧ VT c j₀ l₀ j l≤1 :=
 ⟨le_min (Ã hc (by positivity)) Ë,Ì _ _⟩
lemma j2 :
  (101/100:ℝ)^25*(((100/101:ℝ)^7)/(2-(100/101:ℝ)^7))^2≤1:=by
 norm_num
lemma kc {c:ℝ} (hc:0≤ c) (j₀:ℕ) (l₀:ℤ):aX (VT c j₀ l₀):=by
  intro j l
  set z:ℝ:=101/100 with hz
  set w:ℝ:=(100/101:ℝ)^7 with hw
  set F:ℕ→ ℤ→ ℝ:=fun j l=>c* z^(25*((j:ℤ)- j₀)-7*(l- l₀)) with hF
  have hF0:∀ j l,0≤ F j l:=fun j l=>Ã hc (by positivity)
  have qbb:∀ c':ℕ,F (j+1) (l+((c'+2:ℕ):ℤ))= F j l*(z^25* w^(c'+2)):=by
    intro c'
    simp only [hF]
    have hz0:z≠0:=by norm_num [hz]
    have e:25*(((j+1:ℕ):ℤ)- j₀)-7*(l+((c'+2:ℕ):ℤ)- l₀) =
        (25*((j:ℤ)- j₀)-7*(l- l₀))+(25+(-7)*((c'+2:ℕ):ℤ)):=by
      push_cast; ring
    rw [e,zpow_add₀ hz0,zpow_add₀ hz0,zpow_mul,Ê]
    have hw':z^(-7:ℤ)= w:=by rw [hz,hw]; norm_num
    rw [hw']
    have h25:z^(25:ℤ)= z^(25:ℕ):=by norm_cast
    rw [h25]; ring
  have hpp:=Ϻ (z:=w) (by positivity) (by rw [hw]; norm_num)
  have hFs:HasSum (fun c':ℕ=>â c'* F (j+1) (l+((c'+2:ℕ):ℤ)))
      (F j l*(z^25*(w/(2- w))^2)):=by
    refine Ž ((hpp.mul_left (z^25)).mul_left (F j l)) (fun c'=>?_) (by ring)
    rw [qbb]; ring
  have hρ:z^25*(w/(2- w))^2≤1:=by rw [hz,hw]; exact j2
  have qh:∀ c':ℕ,â c'* VT c j₀ l₀ (j+1) (l+((c'+2:ℕ):ℤ)) ≤
      â c'* F (j+1) (l+((c'+2:ℕ):ℤ)) :=
    fun c'=>Á (Í _ _) (Ō c')
  have qjz:∀ c':ℕ,â c'* VT c j₀ l₀ (j+1) (l+((c'+2:ℕ):ℤ)) ≤
      â c'*1 :=
    fun c'=>Á (Ì _ _) (Ō c')
  have hs:Ò (fun c':ℕ=>â c'* VT c j₀ l₀ (j+1) (l+((c'+2:ℕ):ℤ))) :=
    Ò.of_nonneg_of_le
      (fun c'=>Ã (Ō c') (aZ hc j₀ l₀ _ _).1) qh hFs.summable
  refine ⟨_,hs.hasSum,le_min ?_ ?_⟩
  · calc _≤ F j l*(z^25*(w/(2- w))^2):=hasSum_le qh hs.hasSum hFs
      _≤ F j l:=mul_le_of_le_one_right (hF0 j l) hρ
  · have:=hasSum_le qjz hs.hasSum (Ν.mul_right 1)
    simpa using this
def VH (D:ℝ) (L l₁:ℤ) (_j:ℕ) (l:ℤ):ℝ :=
 if l₁≤ l then min (3* D*(26/25:ℝ)^(l- L)) 1 else 1
lemma ei {D:ℝ} (hD:0≤ D) (L l₁:ℤ) (j:ℕ) (l:ℤ) :
  0≤ VH D L l₁ j l∧ VH D L l₁ j l≤1:=by
 unfold VH; split_ifs
 · exact ⟨le_min (by positivity) Ë,Ì _ _⟩
 · exact ⟨Ë,Ü⟩
lemma j1 :
  (26/25:ℝ)^3/4+3*(((26/25:ℝ)/(2-26/25))^2-1/4*(26/25)^(1+2))
      ≤ 3:=by
 norm_num
lemma im {g : ℕ → ℤ → ℝ} {D : ℝ} (hD : 0 ≤ D) {L : ℤ} (qa : ∀ j l, 0 ≤ g j l)
    (hg:∀ j l,g j l≤ min (D*(26/25:ℝ)^(l- L)) 1) (j₁:ℕ) (l₁:ℤ) :
    å g j₁ l₁≤ min (3* D*(26/25:ℝ)^(l₁- L)) 1:=by
  rw [← cu g (le_refl l₁)]
  set y:ℝ:=26/25 with hy
  have hV0:∀ j l,0≤ VH D L l₁ j l:=fun j l=>(ei hD L l₁ j l).1
  have hV1:∀ j l,VH D L l₁ j l≤1:=fun j l=>(ei hD L l₁ j l).2
  have hg1:∀ j l,g j l≤1:=fun j l=>(hg j l).trans (Ì _ _)
  have hS : ϗ g (VH D L l₁) l₁ := by
    intro j l
    have hs:Ò (fun c:ℕ=>wP c* VH D L l₁ (j+1) (l+((c+2:ℕ):ℤ))) :=
      ϭ (fun c=>hV0 _ _) (fun c=>hV1 _ _)
    refine ⟨hs,?_⟩
    have qjz : ∑' c : ℕ, wP c * VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ)) ≤ 3 / 4 := by
      have:=hs.tsum_le_tsum (fun c=>Á (hV1 _ _) (ŵ c))
        (ϊ.summable.mul_right 1)
      rwa [tsum_mul_right,ϊ.tsum_eq,mul_one] at this
    have qlt:(if l₁ < l+3 then g (j+1) (l+3) else VH D L l₁ (j+1) (l+3))≤1:=by
      split_ifs
      · exact hg1 _ _
      · exact hV1 _ _
    by_cases hl:l₁≤ l
    · have qb1 : VH D L l₁ j l = min (3 * D * y ^ (l - L)) 1 := if_pos hl
      rw [qb1,if_pos (by omega)]
      rw [if_pos (by omega)] at qlt
      refine le_min ?_ (by linarith)
      have hpp:=Ϻ (z:=y) (by positivity) (by rw [hy]; norm_num)
      have hw:=Ϯ hpp
      have qg : ∑' c : ℕ, wP c * VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ)) ≤
          3* D* y^(l- L)*((y/(2- y))^2-1/4* y^(1+2)):=by
        refine hasSum_le (fun c=>?_) hs.hasSum (hw.mul_left (3* D* y^(l- L)))
        have hV : VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ)) =
            min (3* D* y^(l+((c+2:ℕ):ℤ)- L)) 1:=if_pos (by omega)
        have hyp : y ^ (l + ((c + 2 : ℕ) : ℤ) - L) = y ^ (l - L) * y ^ (c + 2) := by
          rw [show l + ((c + 2 : ℕ) : ℤ) - L = (l - L) + ((c + 2 : ℕ) : ℤ) by ring,
            zpow_add₀ (by rw [hy]; norm_num),Ê]
        rw [hV]
        calc wP c * min (3 * D * y ^ (l + ((c + 2 : ℕ) : ℤ) - L)) 1
            ≤ wP c*(3* D* y^(l+((c+2:ℕ):ℤ)- L)) :=
              Á (Í _ _) (ŵ c)
          _=3* D* y^(l- L)*(wP c* y^(c+2)):=by rw [hyp]; ring
      have qpc : g (j + 1) (l + 3) ≤ D * y ^ (l - L) * y ^ 3 := by
        refine ((hg _ _).trans (Í _ _)).trans_eq ?_
        rw [show l + 3 - L = (l - L) + (3 : ℕ) by push_cast; ring,
          zpow_add₀ (by rw [hy]; norm_num),Ê]
        ring
      have qds:y^3/4+3*((y/(2- y))^2-1/4* y^(1+2))≤3:=by
        rw [hy]; exact j1
      have hX:0≤ D* y^(l- L):=by positivity
      have:=Á qds hX
      have e3:y^(1+2)= y^3:=by norm_num
      rw [e3] at qg this
      calc 1 / 4 * g (j + 1) (l + 3) + ∑' c : ℕ, wP c * VH D L l₁ (j + 1) (l + ((c + 2 : ℕ) : ℤ))
          ≤ 1 / 4 * (D * y ^ (l - L) * y ^ 3) +
            3* D* y^(l- L)*((y/(2- y))^2-1/4* y^3):=by
            have:=Á qpc (by norm_num:(0:ℝ)≤1/4)
            exact Ñ this qg
        _= D* y^(l- L)*(y^3/4+3*((y/(2- y))^2-1/4* y^3)):=by ring
        _≤ D* y^(l- L)*3:=this
        _=3* D* y^(l- L):=by ring
    · have qb1:VH D L l₁ j l=1:=if_neg hl
      rw [qb1]
      linarith
  have:=a7 Ü qa hg1 hV0 hV1 hS j₁ l₁
  refine this.trans (le_of_eq ?_)
  exact if_pos Ü
lemma dm {g:ℕ→ ℤ→ ℝ} {D:ℝ} (hD:0≤ D) {L:ℤ} (qa:∀ j l,0≤ g j l)
     (hg:∀ j l,g j l≤ min (D*(26/25:ℝ)^(l- L)) 1) :
     ∀ p j l,ç p g j l≤ min (3^ p* D*(26/25:ℝ)^(l- L)) 1
   | 0,j,l=>by simpa only [ç,pow_zero,one_mul] using hg j l
   | p+1,j,l=>by
     simp only [ç]
     have b:=ŏ qa (fun j l=>(hg j l).trans (Ì _ _)) p
     have:=im (D:=3^ p* D) (by positivity) (fun a b'=>(b a b').1)
      (dm hD qa hg p) j l
     refine this.trans (le_of_eq ?_)
     congr 1; ring
lemma g2 {g:ℕ→ ℤ→ ℝ} {D:ℝ} (hD:0 < D) {L:ℤ} (qa:∀ j l,0≤ g j l)
  (hg:∀ j l,g j l≤ min (D*(26/25:ℝ)^(l- L)) 1) (P j₀:ℕ) (l₀:ℤ)
  (hl:l₀≤ L):à (ç P g) L j₀ l₀≤28*(3^ P* D):=by
 set K:ℝ:=3^ P* D with hK
 have qz:0 < K:=by positivity
 have hit:=dm hD.le qa hg P
 have b:=ŏ qa (fun j l=>(hg j l).trans (Ì _ _)) P
 set h:ℕ→ ℤ→ ℝ:=fun j l=>ç P g j l/ K with hh
 have e:(fun j l=>K* h j l)= ç P g:=by
  funext j l; simp only [hh]; field_simp
 have h1:=aG (g:=h) (T:=1/ K) (fun j l=>Õ (b j l).1 qz.le)
  (fun j l=>Å (b j l).2 qz.le)
  (fun j l _=>by
      simp only [hh]
      rw [div_le_iff₀ qz]
      have:=(hit j l).trans (Í _ _)
      linarith) j₀ l₀ hl
 rw [← e,𝕐]
 nlinarith
lemma dC {b:ℝ} (hb:0 < b) (K A:ℝ) :
    ∃ C₀:ℕ,∀ m:ℕ,C₀≤ m →
      K* 𝒝 (-(b*((m:ℝ)+1)))≤((m:ℝ)+1)^(-A)/4:=by
 have ht:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A b hb
 have hK:0 < 4*(|K| + 1):=by positivity
 obtain ⟨X,hX⟩:=𝕀.mp (ht.eventually (gt_mem_nhds (inv_pos.mpr hK)))
 refine ⟨⌈X⌉₊,fun m hm=>?_⟩
 have hx:X≤(m:ℝ)+1:=by
    have h1:=𝓎 X
    have h2:(⌈X⌉₊:ℝ)≤ m:=by exact_mod_cast hm
    linarith
 have h:=hX _ hx
 set x:ℝ:=(m:ℝ)+1 with hxdef
 have qu:0 < x:=by positivity
 have hxA:0 < x^ A:=𝒡 qu A
 set E:=𝒝 (-(b* x)) with hE
 have hE0:0 < E:=𝒞 _
 rw [neg_mul] at h
 have h1:E* x^ A < (4*(|K| + 1))⁻¹:=by rw [hE,Ø]; exact h
 have h2:(|K| + 1)*(E* x^ A) < 1/4:=by
    have:=mul_lt_mul_of_pos_left h1 (by positivity:(0:ℝ) < |K| + 1)
    calc _ < (|K| + 1)*(4*(|K| + 1))⁻¹:=this
      _=1/4:=by field_simp
 have h3:K* E≤(|K| + 1)* E :=
    Â (by linarith [le_abs_self K]) hE0.le
 rw [𝒾 qu.le,show (x^ A)⁻¹/4=(1/4)/ x^ A by field_simp,
    le_div_iff₀ hxA]
 nlinarith
lemma cR {a:ℝ} (ha:0 < a) (k:ℤ):a^ k= 𝒝 (𝒜 a* k):=by
 rw [← ņ,𝒷 ha]
lemma jV {ε : ℝ} (qb : 0 < ε) (hε : (18 : ℝ) ^ 121 * ε ≤ 1 / 100) : Ϡ ε := by
  intro A hA P
  have hz0:0 < 𝒜 (101/100:ℝ):=𝒦 (by norm_num)
  have hy0:0 < 𝒜 (26/25:ℝ):=𝒦 (by norm_num)
  obtain ⟨C₁,hC₁⟩:=dC (b:=𝒜 (101/100:ℝ)*(3/100)) (by positivity) 1 A
  obtain ⟨C₂,hC₂⟩:=dC (b:=𝒜 (26/25:ℝ)*(1/100)) (by positivity)
    (28*3^ P) A
  have h18:18* ε≤1/100:=by
    have:(18:ℝ)≤18^121:=by norm_num
    nlinarith
  have h9:5* 𝒜 9 < 16* 𝒜 2:=by
    have:=𝔸 (by norm_num:(0:ℝ) < 9^5) (by norm_num:(9:ℝ)^5 < 2^16)
    rw [𝒸,𝒸] at this
    push_cast at this
    linarith
  have hl2:0 < 𝒜 2:=𝒦 (by norm_num)
  refine ⟨max C₁ C₂,fun n hn ξ hξ m hm qr l hDB=>?_⟩
  obtain ⟨-,hB,qe8⟩:=hDB
  have qfb:=hC₁ m (le_of_max_le_left hm)
  have qew:=hC₂ m (le_of_max_le_right hm)
  set j₀:=n/2-(m+1) with hj₀
  set M:ℝ:=(m:ℝ)+1 with hM
  have qq:0 < M:=by positivity
  set L:=ú n ε ξ j₀ l with hL
  set s:ℤ:=Ε n ε ξ j₀ l with hs
  have hLs:L= l+ s:=by rw [hL,hs]; unfold ú Ε; ring
  have qn:(0:ℝ) < s:=lt_of_le_of_lt (Õ qq.le (sq_nonneg _)) qe8
  have qbc:=f3 hn hξ qb h18 hB
  have hNj:((n/2:ℕ):ℝ)-(j₀:ℝ)= M:=by
    rw [hj₀,𝒶 qr]; push_cast; ring
  rw [hNj] at qbc
  have hsM:(s:ℝ) < 16/5* M:=by
    have:=mul_lt_mul_of_pos_left h9 qq
    by_contra hc
    push Not at hc
    nlinarith
  set q:ℝ:=M/100 with hq
  set x:ℝ:=45/2* M-7*((s:ℝ)+ q) with hx
  have hxM:3/100* M≤ x:=by rw [hx,hq]; linarith
  set c:ℝ:=𝒝 (-(𝒜 (101/100:ℝ)* x)) with hc
  set D₀:ℝ:=𝒝 (-(𝒜 (26/25:ℝ)* q)) with hD₀
  have qt:0≤ c:=(𝒞 _).le
  have hD0:0 < D₀:=𝒞 _
  have hLr:(L:ℝ)= l+ s:=by rw [hLs]; push_cast; ring
  set ind:ℕ→ ℤ→ ℝ:=fun _ l'=>if (L:ℝ)+ q < l' then 1 else 0 with qj6
  have ind_b:∀ j l',0≤ ind j l'∧ ind j l'≤1:=fun j l'=>by
    simp only [qj6]; split_ifs <;> norm_num
  have ind_le : ∀ j l', ind j l' ≤ min (D₀ * (26 / 25 : ℝ) ^ (l' - L)) 1 := by
    intro j l'
    simp only [qj6]
    split_ifs with h
    · refine le_min ?_ Ü
      rw [cR (by norm_num),hD₀,← 𝒯]
      apply 𝓬
      push_cast
      nlinarith
    · exact le_min (Ã hD0.le (zpow_nonneg (by norm_num) _)) Ë
  have far_le:∀ j' l',Ś j₀ M j'≤ VT c j₀ l j' l'+ ind j' l':=by
    intro j' l'
    have hv:=aZ qt j₀ l j' l'
    have hi:=ind_b j' l'
    unfold Ś
    split_ifs with qcr
    · by_cases hl':(L:ℝ)+ q < l'
      · have:ind j' l'=1:=if_pos hl'
        linarith
      · have hVT:VT c j₀ l j' l'=1:=by
         unfold VT
         apply min_eq_right
         rw [cR (by norm_num),hc,← 𝒯]
         apply 𝓬
         push Not at hl'
         push_cast
         have:x≤25*((j':ℝ)- j₀)-7*((l':ℝ)- l):=by rw [hx]; linarith
         nlinarith
        linarith
    · linarith
  have bVT0:∀ j l',0≤ VT c j₀ l j l':=fun j l'=>(aZ qt j₀ l j l').1
  have bVT1:∀ j l',VT c j₀ l j l'≤1:=fun j l'=>(aZ qt j₀ l j l').2
  have bfar:=ŏ (g:=fun j' _=>Ś j₀ M j') (fun j' _=>(Υ _ _ _).1)
    (fun j' _=>(Υ _ _ _).2) P
  have bsum:=ŏ (g:=fun j' l'=>VT c j₀ l j' l'+ ind j' l') (B:=2)
    (fun j' l'=>Ô (bVT0 j' l') (ind_b j' l').1)
    (fun j' l'=>by linarith [bVT1 j' l',(ind_b j' l').2]) P
  have bVT:=ŏ bVT0 bVT1 P
  have bind:=ŏ (fun a b=>(ind_b a b).1) (fun a b=>(ind_b a b).2) P
  have qal:=dj (g:=fun j' _=>Ś j₀ M j')
    (g':=fun j' l'=>VT c j₀ l j' l'+ ind j' l') (fun j' _=>(Υ _ _ _).1)
    (fun j' _=>(Υ _ _ _).2)
    (fun j' l'=>Ô (bVT0 j' l') (ind_b j' l').1)
    (fun j' l'=>(by linarith [bVT1 j' l',(ind_b j' l').2]:VT c j₀ l j' l'+ ind j' l'≤2))
    far_le P
  have qg8:=dr bVT0 bVT1 (fun a b=>(ind_b a b).1) (fun a b=>(ind_b a b).2) P
  have hI : à (ç P (VT c j₀ l)) L j₀ l ≤ c := by
    refine (fr bVT0 bVT1 bVT0 (fun _ _=>Ü) (kc qt j₀ l) P L j₀ l).trans
      ?_
    unfold VT; simp
  have hII : à (ç P ind) L j₀ l ≤ 28 * (3 ^ P * D₀) :=
    g2 hD0 (fun a b => (ind_b a b).1) ind_le P j₀ l (by
      have:(0:ℤ) < s:=by exact_mod_cast qn
      omega)
  have h1':c≤ M^(-A)/4:=by
    refine Ä ?_ (by simpa using qfb)
    rw [hc]
    apply 𝒠.mpr
    nlinarith
  have h2':28*(3^ P* D₀)≤ M^(-A)/4:=by
    refine Ä (le_of_eq ?_) qew
    rw [hD₀,hq]; ring_nf
  calc à (ç P (fun j' _ => Ś j₀ M j')) L j₀ l
      ≤ à (ç P (fun j' l' => VT c j₀ l j' l' + ind j' l')) L j₀ l :=
        aV Ü (by norm_num : (1 : ℝ) ≤ 2) (fun a b => (bfar a b).1)
         (fun a b=>(bfar a b).2) (fun a b=>(bsum a b).1) (fun a b=>(bsum a b).2) qal L j₀ l
    _ = à (fun j' l'=>ç P (VT c j₀ l) j' l'+ ç P ind j' l') L j₀ l:=by
        congr 1; funext a b; exact qg8 a b
    _ = à (ç P (VT c j₀ l)) L j₀ l + à (ç P ind) L j₀ l :=
        ϴ Ü Ü (fun a b => (bVT a b).1) (fun a b => (bVT a b).2)
         (fun a b=>(bind a b).1) (fun a b=>(bind a b).2) L j₀ l
    _≤ c+28*(3^ P* D₀):=Ñ hI hII
    _≤ M^(-A)/4+ M^(-A)/4:=Ñ h1' h2'
    _= M^(-A)/2:=by ring
lemma fq {ε:ℝ} (qb:0 < ε) (qi:(18:ℝ)^121* ε≤1/100)
  (qaj:ϵ ε):ó :=
 eT qb qi qaj (jV qb qi)
end À
end Tao_Sec7WalkTail

section Tao_LocalLimitBinom
open Finset
namespace À
def í (t i:ℕ):ℝ:=(t.choose i:ℝ)/2^ t
lemma ς (t i:ℕ):0≤ í t i:=by unfold í; positivity
lemma dG {t i:ℕ} (h:t < i):í t i=0:=by
 unfold í; rw [Nat.choose_eq_zero_of_lt h]; simp
lemma ey (t:ℕ):∑ i∈ range (t+1),í t i=1:=by
 unfold í
 rw [← 𝔛,div_eq_one_iff_eq (by positivity)]
 exact_mod_cast Nat.sum_range_choose t
lemma iV (t N:ℕ):∑ i∈ range N,í t i≤1:=by
  calc ∑ i ∈ range N, í t i ≤ ∑ i ∈ range (N + t + 1), í t i := 𝒤 (range_subset_range.mpr (by omega))
          (fun i _ _=>ς t i)
    _ = ∑ i ∈ range (t + 1), í t i := by
        rw [show N + t + 1 = (t + 1) + N by omega, ě, 𝔉 (s:=range N) fun i _=>dG (by omega),add_zero]
    _=1:=ey t
lemma jX (t i:ℕ):í (t+1) (i+1)=(í t i+ í t (i+1))/2:=by
 unfold í
 rw [show t+1= t.succ from rfl,show i+1= i.succ from rfl,𝕤]
 push_cast; rw [É]; field_simp
lemma d1 (t:ℕ):í t 0=1/2^ t:=by unfold í; simp
lemma ds (f:ℕ→ ℝ) (t:ℕ) :
    ∑ i∈ range (t+2),í (t+1) i* f i =
      (∑ i∈ range (t+1),í t i* f i+∑ i∈ range (t+1),í t i* f (i+1))/2:=by
 rw [𝓗,d1]
 simp_rw [jX]
 have e1:∑ i∈ range (t+1),(í t i+ í t (i+1))/2* f (i+1) =
      (∑ i∈ range (t+1),í t i* f (i+1)+∑ i∈ range (t+1),í t (i+1)* f (i+1))/2:=by
    rw [← 𝓐,𝔛]
    exact 𝒢 rfl fun i _=>by ring
 rw [e1]
 have e2:∑ i∈ range (t+1),í t (i+1)* f (i+1)+ í t 0* f 0 =
      ∑ i∈ range (t+1),í t i* f i:=by
    rw [← 𝓗 (fun i=>í t i* f i),𝔖,
      dG (show t < t+1 by omega)]; ring
 rw [d1] at e2
 have:(1:ℝ)/2^(t+1)=1/2^ t/2:=by rw [É]; field_simp
 rw [this,← e2]; ring
lemma cx (n:ℕ) :
   ((n.centralBinom:ℝ)/4^ n)^2*(2* n+1)≤1:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   have h:=Nat.succ_mul_centralBinom_succ n
   have hr:((n+1).centralBinom:ℝ)=2*(2* n+1)* n.centralBinom/(n+1):=by
      rw [eq_div_iff (by positivity)]; exact_mod_cast (by rw [Ø]; exact h)
   set u:ℝ:=(n.centralBinom:ℝ)/4^ n with hu
   have e:((n+1).centralBinom:ℝ)/4^(n+1)=(2* n+1)/(2*(n+1))* u:=by
      rw [hr,hu,É]; field_simp; ring
   rw [e]
   push_cast
   have hk:(2*(n:ℝ)+1)/(2*(n+1))≤1:=by
      rw [div_le_one (by positivity)]; linarith
   have hk0:0≤(2*(n:ℝ)+1)/(2*(n+1)):=by positivity
   have key:((2*(n:ℝ)+1)/(2*(n+1)))^2*(2*(n+1)+1)≤2* n+1:=by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith
   calc ((2*(n:ℝ)+1)/(2*(n+1))* u)^2*(2*(n+1:ℝ)+1)
       = u^2*(((2*(n:ℝ)+1)/(2*(n+1)))^2*(2*(n+1)+1)):=by ring
      _≤ u^2*(2* n+1):=Á key (sq_nonneg u)
      _≤1:=ih
lemma gb (t:ℕ):í t (t/2)^2*(t+1)≤1:=by
 obtain ⟨n,rfl | rfl⟩:=Nat.even_or_odd' t
 · have h:=cx n
   rw [𝔯] at h
   have e:2* n/2= n:=by omega
   unfold í; rw [e,pow_mul]; norm_num at h ⊢; linarith
 · have h:=cx (n+1)
   rw [𝔯] at h
   have e:(2* n+1)/2= n:=by omega
   have hc:(2*(n+1)).choose (n+1)=2*(2* n+1).choose n:=by
      rw [show 2*(n+1)=2* n+1+1 by ring,𝕤 (2* n+1) n,
       Nat.choose_symm_half]; ring
   rw [hc] at h
   unfold í; rw [e]
   have e4:(4:ℝ)^(n+1)=2*2^(2* n+1):=by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]; rw [← pow_succ']; ring_nf
   rw [e4] at h; push_cast at h ⊢
   have:(2*((2* n+1).choose n:ℝ))/(2*2^(2* n+1)) =
       ((2* n+1).choose n:ℝ)/2^(2* n+1):=by field_simp
   rw [this] at h
   have hx:=sq_nonneg (((2* n+1).choose n:ℝ)/2^(2* n+1))
   nlinarith
lemma jc (t i:ℕ):í t i≤ í t (t/2):=by
 unfold í
 gcongr
 exact_mod_cast Nat.choose_le_middle i t
lemma gD (t i:ℕ):í t i^2*(t+1)≤1:=by
 have h1:=jc t i
 have h0:=ς t i
 have:=gb t
 have:í t i^2≤ í t (t/2)^2:=pow_le_pow_left₀ h0 h1 2
 nlinarith [show (0:ℝ)≤ t+1 by positivity]
lemma cU (t i:ℕ):í t i≤1/ 𝓌 (t+1):=by
 have hs:0 < 𝓌 (t+1):=Ŀ.mpr (by positivity)
 rw [le_div_iff₀ hs]
 have h:=gD t i
 have h0:=ς t i
 have hsq:𝓌 (t+1)^2= t+1:=𝖈 (by positivity)
 nlinarith [sq_nonneg (í t i* 𝓌 (t+1)-1),Ã h0 hs.le]
lemma iB {t i:ℕ} (h:t/2≤ i):í t (i+1)≤ í t i:=by
 unfold í
 gcongr
 have e:=Nat.choose_succ_right_eq t i
 have:t- i≤ i+1:=by omega
 have:t.choose (i+1)*(i+1)≤ t.choose i*(i+1):=by
  rw [e]; exact 𝓣 _ this
 exact_mod_cast Nat.le_of_mul_le_mul_right this (by omega)
lemma jU {t i j:ℕ} (hi:t/2≤ i) (hij:i≤ j):í t j≤ í t i:=by
 induction j,hij using 𝕻 with
 | base=>exact Ü
 | succ j hj ih=>exact (iB (Ä hi hj)).trans ih
lemma ci {f : ℕ → ℝ} {m K w : ℕ} (hK : 1 ≤ K) (qy : ∀ i, 0 ≤ f i)
    (qcj:∀ i j,m≤ i→ i≤ j→ f j≤ f i) (qg:∀ n,∑ i∈ Ico m n,f i≤1)
    (P:ℕ→ Prop) [Ó P] (qav:∀ a,((Ico a (a+ K)).filter P).card≤ w)
    (n:ℕ):∑ i∈ Ico m n,(if P i then f i else 0)≤ w*(f m+1/ K):=by
  have qz:(0:ℝ) < K:=by exact_mod_cast hK
  have block : ∀ a, m ≤ a → ∑ i ∈ Ico a (a + K), (if P i then f i else 0) ≤ w * f a := by
    intro a ha
    rw [← 𝓈]
    calc ∑ i ∈ (Ico a (a + K)).filter P, f i ≤ ∑ i ∈ (Ico a (a + K)).filter P, f a := 𝒭 fun i hi=>by
            simp only [𝒩,𝒻] at hi
            exact qcj a i ha hi.1.1
      _=((Ico a (a+ K)).filter P).card* f a:=by rw [𝓼,nsmul_eq_mul]
      _≤ w* f a:=Â (by exact_mod_cast qav a) (qy a)
  have avg : ∀ a, m ≤ a → K * f (a + K) ≤ ∑ i ∈ Ico a (a + K), f i := by
    intro a ha
    calc (K : ℝ) * f (a + K) = ∑ i ∈ Ico a (a + K), f (a + K) := by
          rw [𝓼,𝕙,𝕏,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ico a (a + K), f i := 𝒭 fun i hi => by
          simp only [𝒻] at hi
          exact qcj i (a+ K) (by omega) hi.2.le
  have ind:∀ R:ℕ,∑ i∈ Ico m (m+(R+1)* K),(if P i then f i else 0) ≤
      w* f m+ w/ K*∑ i∈ Ico m (m+ R* K),f i:=by
    intro R
    induction R with
    | zero=>simpa using block m Ü
    | succ R ih =>
      have s1:=𝔊 (fun i=>if P i then f i else 0)
        (show m≤ m+(R+1)* K by omega)
        (show m+(R+1)* K≤ m+(R+1+1)* K by nlinarith)
      have s2:=𝔊 f (show m≤ m+ R* K by omega)
        (show m+ R* K≤ m+(R+1)* K by nlinarith)
      rw [← s1,← s2]
      have hb:=block (m+(R+1)* K) (by omega)
      rw [show m+(R+1)* K+ K= m+(R+1+1)* K by ring] at hb
      have ha:=avg (m+ R* K) (by omega)
      rw [show m+ R* K+ K= m+(R+1)* K by ring] at ha
      have hw0:(0:ℝ)≤ w:=by positivity
      have:(w:ℝ)* f (m+(R+1)* K)≤ w/ K*∑ i∈ Ico (m+ R* K) (m+(R+1)* K),f i:=by
        rw [div_mul_eq_mul_div,le_div_iff₀ qz]; nlinarith
      linarith
  have q8:Ico m n⊆ Ico m (m+(n+1)* K):=by
    intro i hi; simp only [𝒻] at hi ⊢; constructor <;> nlinarith
  calc ∑ i ∈ Ico m n, (if P i then f i else 0)
      ≤ ∑ i ∈ Ico m (m + (n + 1) * K), (if P i then f i else 0) := 𝒤 q8 (fun i _ _=>by split_ifs <;> simp [qy])
    _≤ w* f m+ w/ K*∑ i∈ Ico m (m+ n* K),f i:=ind n
    _ ≤ w * f m + w / K * 1 := by
        gcongr; exact qg _
    _= w*(f m+1/ K):=by ring
lemma iZ (t K w : ℕ) (hK : 1 ≤ K) (P : ℕ → Prop) [Ó P]
    (qav:∀ a,((Ico a (a+ K)).filter P).card≤ w) :
    ∑ i ∈ range (t + 1), (if P i then í t i else 0) ≤
      2* w*(1/ 𝓌 (t+1)+1/ K):=by
  set μ:=1/ 𝓌 (t+1)
  have qg : ∀ n, ∑ i ∈ Ico (t / 2) n, í t i ≤ 1 := fun n =>
    (𝒤
      (fun i hi=>by simp only [𝒻,𝓇] at hi ⊢; omega)
      (fun i _ _=>ς t i)).trans (iV t n)
  have qcj:∀ i j,t/2≤ i→ i≤ j→ í t j≤ í t i:=fun i j hi hij=>jU hi hij
  have hR:∑ i∈ Ico (t/2) (t+1),(if P i then í t i else 0)≤ w*(μ+1/ K):=by
    refine (ci hK (ς t) qcj qg P qav _).trans ?_
    gcongr; exact cU _ _
  set Q:ℕ→ Prop:=fun i=>i≤ t∧ P (t- i) with hQ
  have qld : ∀ a, ((Ico a (a + K)).filter Q).card ≤ w := by
    intro a
    refine Ä ?_ (qav (t+1-(a+ K)))
    refine ı (fun i=>t- i) ?_ ?_
    · intro i hi
      simp only [𝔬,𝒻,𝔳,hQ] at hi
      simp only [𝔬,𝒻,𝔳]
      refine ⟨⟨by omega,by omega⟩,hi.2.2⟩
    · intro i hi j hj hij
      simp only [𝔬,𝒻,𝔳,hQ] at hi hj
      simp only at hij; omega
  have hL : ∑ i ∈ range (t / 2), (if P i then í t i else 0) ≤ w * (μ + 1 / K) := by
    have e1 : ∑ i ∈ range (t / 2), (if P i then í t i else 0) ≤
        ∑ i∈ range (t+1),(if i < t/2∧ P i then í t i else 0):=by
      rw [← 𝔃 _ (show t/2≤ t+1 by omega)]
      have : ∑ i ∈ range (t / 2), (if P i then í t i else 0) =
          ∑ i∈ range (t/2),(if i < t/2∧ P i then í t i else 0) := 𝒢 rfl fun i hi=>by
          simp only [𝓇] at hi; simp [hi]
      rw [this]
      have:0≤∑ i∈ Ico (t/2) (t+1),(if i < t/2∧ P i then í t i else 0) := 𝒽 fun i _=>by split_ifs <;> simp [ς]
      linarith
    have e2 : ∑ i ∈ range (t + 1), (if i < t / 2 ∧ P i then í t i else 0) =
        ∑ i∈ range (t+1),(if t- i < t/2∧ P (t- i) then í t i else 0):=by
      rw [← ę]
      refine 𝒢 rfl fun i hi=>?_
      simp only [𝓇] at hi
      rw [show t+1-1- i= t- i by omega]
      have:í t (t- i)= í t i:=by unfold í; rw [Nat.choose_symm (by omega)]
      rw [this]
    have e3 : ∑ i ∈ range (t + 1), (if t - i < t / 2 ∧ P (t - i) then í t i else 0) ≤
        ∑ i∈ Ico (t/2) (t+1),(if Q i then í t i else 0):=by
      rw [← 𝔃 _ (show t/2≤ t+1 by omega)]
      have : ∑ i ∈ range (t / 2), (if t - i < t / 2 ∧ P (t - i) then í t i else 0) = 0 := 𝔉 fun i hi=>by
          simp only [𝓇] at hi; rw [if_neg (by omega)]
      rw [this,zero_add]
      refine 𝒭 fun i hi=>?_
      simp only [𝒻] at hi
      by_cases h:t- i < t/2∧ P (t- i)
      · rw [if_pos h,if_pos ⟨by omega,h.2⟩]
      · rw [if_neg h]; split_ifs <;> simp [ς]
    refine (e1.trans (e2 ▸ e3)).trans ?_
    refine (ci hK (ς t) qcj qg Q qld _).trans ?_
    gcongr; exact cU _ _
  rw [← 𝔃 _ (show t/2≤ t+1 by omega)]
  linarith
end À
end Tao_LocalLimitBinom

section Tao_Sec7Lemma710Hit
open Finset
namespace À
lemma f6 {g V : ℕ → ℤ → ℝ} (qa : ∀ j l, 0 ≤ g j l) (hg1 : ∀ j l, g j l ≤ 1)
   (hV0:∀ j l,0≤ V j l) (hV1:∀ j l,V j l≤1)
   (hS : ∀ j l, ∃ S, HasSum (fun c : ℕ => â c *
     max (g (j+1) (l+((c+2:ℕ):ℤ))) (V (j+1) (l+((c+2:ℕ):ℤ)))) S∧ S≤ V j l) :
   ∀ (p:ℕ) (L:ℤ) (j:ℕ) (l:ℤ),à (ç p g) L j l≤ V j l:=by
 set W:ℕ→ ℤ→ ℝ:=fun j l=>max (g j l) (V j l) with hW
 have hW0:∀ j l,0≤ W j l:=fun j l=>le_max_of_le_right (hV0 j l)
 have hW1:∀ j l,W j l≤1:=fun j l=>max_le (hg1 j l) (hV1 j l)
 have hVW:∀ j l,V j l≤ W j l:=fun j l=>Æ _ _
 have e3:∀ (j:ℕ) (l:ℤ),W (j+1) (l+((1+2:ℕ):ℤ))= W (j+1) (l+3):=by
   intro j l; norm_num
 have key : ∀ k : ℕ, ∀ j l, å W j l - V j l ≤ (3 / 4) ^ k := by
   intro k
   induction k with
   | zero =>
     intro j l
     have:=Ŷ hW0 hW1 j l
     have:=hV0 j l
     simp only [pow_zero]; linarith
   | succ k ih =>
     intro j l
     obtain ⟨S,hS1,hS2⟩:=hS j l
     have hw : HasSum (fun c => wP c * W (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
         (S-1/4* W (j+1) (l+((1+2:ℕ):ℤ))):=Ϯ hS1
     rw [e3] at hw
     rw [aP hW0 hW1 j l]
     have hsT:=ϭ (fun c=>ο hW0 hW1 (j+1) (l+((c+2:ℕ):ℤ)))
        (fun c=>Ŷ hW0 hW1 (j+1) (l+((c+2:ℕ):ℤ)))
     have hT : HasSum (fun c => wP c * å W (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
         (∑' c:ℕ,(if c=1 then 0 else â c)* å W (j+1) (l+((c+2:ℕ):ℤ))) :=
        hsT.hasSum
     have hd:=hT.sub hw
     have qh := hasSum_le (fun c=>by
         show wP c * å W (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
             wP c* W (j+1) (l+((c+2:ℕ):ℤ))≤ wP c*(3/4)^ k
         rw [← mul_sub]
         refine Á ?_ (ŵ c)
         have:=ih (j+1) (l+((c+2:ℕ):ℤ))
         have:=hVW (j+1) (l+((c+2:ℕ):ℤ))
         linarith) hd (ϊ.mul_right ((3/4)^ k))
     rw [É]
     linarith
 have hA:∀ j l,å W j l≤ V j l:=by
   intro j l
   by_contra hcon
   push Not at hcon
   obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (sub_pos.mpr hcon) (show (3/4:ℝ) < 1 by norm_num)
   have:=key k j l
   linarith
 have hB : ∀ p j l, ç p g j l ≤ W j l := by
   intro p
   induction p with
   | zero=>intro j l; exact Ç _ _
   | succ p ih =>
     intro j l
     have hb:=ŏ qa hg1 p
     show å (ç p g) j l≤ W j l
     exact (ϳ (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) hW0 hW1 ih j l).trans
        ((hA j l).trans (hVW j l))
 intro p L
 have hb:=ŏ qa hg1 p
 refine a7 Ü (fun a b=>(hb a b).1) (fun a b=>(hb a b).2) hV0 hV1 ?_
 intro j l
 obtain ⟨S,hS1,hS2⟩:=hS j l
 have hw : HasSum (fun c => wP c * W (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
     (S-1/4* W (j+1) (l+((1+2:ℕ):ℤ))):=Ϯ hS1
 rw [e3] at hw
 have hsV:=ϭ (fun c=>hV0 (j+1) (l+((c+2:ℕ):ℤ)))
   (fun c=>hV1 (j+1) (l+((c+2:ℕ):ℤ)))
 refine ⟨hsV,?_⟩
 have h1:∑' c:ℕ,wP c* V (j+1) (l+((c+2:ℕ):ℤ))≤ S-1/4* W (j+1) (l+3) :=
   hasSum_le (fun c=>Á (hVW _ _) (ŵ c)) hsV.hasSum hw
 have h2 : (if L < l + 3 then ç p g (j + 1) (l + 3) else V (j + 1) (l + 3)) ≤
     W (j+1) (l+3):=by
   split_ifs
   · exact hB p _ _
   · exact hVW _ _
 linarith
section phi
variable (h:ℕ→ ℝ)
def ÿ (t j:ℕ):ℝ:=∑ i∈ range (t+1),í t i* h (j+ i/2+1)
def ϧ (t j:ℕ):ℝ:=∑ i∈ range (t+1),í t i* h (j+(i+1)/2+1)
lemma jA (j:ℕ):ÿ h 0 j= h (j+1):=by simp [ÿ,í]
lemma jL (j:ℕ):ϧ h 0 j= h (j+1):=by simp [ϧ,í]
lemma jC (t j:ℕ):ÿ h (t+1) j=(ÿ h t j+ ϧ h t j)/2:=by
 unfold ÿ ϧ
 rw [ds (fun i=>h (j+ i/2+1)) t]
lemma jO (t j:ℕ):ϧ h (t+1) j=(ϧ h t j+ ÿ h t (j+1))/2:=by
 unfold ÿ ϧ
 rw [ds (fun i=>h (j+(i+1)/2+1)) t]
 congr 2
 refine 𝒢 rfl fun i _=>?_
 congr 2; omega
lemma eo:∀ t j,ϧ h t j =
     ∑ c∈ range t,ÿ h (t-1- c) (j+1)/2^(c+1)+ h (j+1)/2^ t
   | 0,j=>by simp [jL]
   | t+1,j=>by
     rw [jO,eo t j,𝓗]
     have e:∀ c∈ range t,ÿ h (t+1-1-(c+1)) (j+1)/2^(c+1+1) =
       ÿ h (t-1- c) (j+1)/2^(c+1)/2:=by
      intro c _
      rw [show t+1-1-(c+1)= t-1- c by omega,É]; field_simp
     rw [𝒢 rfl e,← 𝔛,show t+1-1-0= t by omega,É]
     field_simp
     ring
lemma bQ (c:ℕ):â c=((c:ℝ)+1)/2^(c+2):=by
 unfold â; rw [one_div_pow]; ring
lemma eA : ∀ t j, ÿ h t j =
    ∑ c∈ range (t-1),â c* ÿ h (t-2- c) (j+1)+((t:ℝ)+1)/2^ t* h (j+1)
  | 0,j=>by simp [jA]
  | t + 1, j => by
    rw [jC,eA t j,eo]
    have shift : ∑ c ∈ range (t - 1), â c * ÿ h (t - 2 - c) (j + 1) =
        ∑ c∈ range t,(c:ℝ)* ÿ h (t-1- c) (j+1)/2^(c+1):=by
      rcases t with _ | t
      · simp
      · rw [𝓗]
        simp only [𝓅,zero_mul,zero_div,add_zero]
        refine 𝒢 (by simp) fun c _=>?_
        rw [bQ,show t+1-2- c= t+1-1-(c+1) by omega]
        push_cast; ring
    rw [shift,show t+1-1= t by omega]
    have e : ∀ c ∈ range t, â c * ÿ h (t + 1 - 2 - c) (j + 1) =
        ((c : ℝ) * ÿ h (t - 1 - c) (j + 1) / 2 ^ (c + 1) +
          ÿ h (t-1- c) (j+1)/2^(c+1))/2:=by
      intro c _
      rw [bQ,show t+1-2- c= t-1- c by omega,É _ (c+1)]
      field_simp
    rw [𝒢 rfl e,← 𝔛,𝓐]
    push_cast
    rw [É]
    field_simp
    ring
lemma fo (n:ℕ) :
   ∑ c∈ range n,â c=1-((n:ℝ)+2)/2^(n+1):=by
 induction n with
 | zero=>norm_num
 | succ n ih =>
   rw [𝔖,ih,bQ]
   push_cast; rw [É _ (n+1)]; field_simp; ring
lemma ft (t j:ℕ) :
    HasSum (fun c:ℕ=>â c *
      (if t < c+2 then h (j+1) else ÿ h (t-(c+2)) (j+1))) (ÿ h t j):=by
  set n:=t-1
  have hF:∀ c,â c*(if t < c+2 then h (j+1) else ÿ h (t-(c+2)) (j+1)) =
      â c* h (j+1)+(if c∈ range n then
        â c*(ÿ h (t-2- c) (j+1)- h (j+1)) else 0):=by
    intro c
    by_cases hc:c < n
    · rw [if_neg (by omega),if_pos (𝓇.mpr hc),
        show t-(c+2)= t-2- c by omega]; ring
    · rw [if_pos (by omega),if_neg (by simpa using hc)]; ring
  have h1:=(Ν.mul_right (h (j+1))).add
    (hasSum_sum_of_ne_finset_zero (s:=range n)
      (f:=fun c=>if c∈ range n then â c*(ÿ h (t-2- c) (j+1)- h (j+1))
        else 0) (fun c hc=>if_neg hc))
  refine Ž h1 (fun c=>(hF c).symm) ?_
  rw [eA h t j,𝒢 rfl (fun c hc=>if_pos hc),𝒢 rfl
    (fun c _=>mul_sub (â c) _ _),𝕃,← 𝓢,
    fo]
  have:((n:ℝ)+2)/2^(n+1)=((t:ℝ)+1)/2^ t:=by
    rcases t with _ | t
    · simp [n]
    · simp only [n,𝔭]; push_cast; ring_nf
  rw [this]; ring
lemma dH (h0:∀ j,0≤ h j) (h1:∀ j,h j≤1) (t j:ℕ) :
  0≤ ÿ h t j∧ ÿ h t j≤1:=by
 unfold ÿ
 refine ⟨𝒽 fun i _=>Ã (ς _ _) (h0 _),?_⟩
 calc ∑ i∈ range (t+1),í t i* h (j+ i/2+1)≤∑ i∈ range (t+1),í t i := 𝒭 fun i _=>mul_le_of_le_one_right (ς _ _) (h1 _)
  _=1:=ey t
end phi
section hit
open Classical
def eG (A:Set ℕ) (L:ℤ) (R:ℕ) (j:ℕ) (l:ℤ):Prop :=
 ∃ a∈ A,j < a∧ l+2*((a:ℤ)- j)≤ L+ R
def ϶ (A:Set ℕ) (R:ℕ) (j:ℕ):Prop:=∃ a∈ A,j≤ a∧2*((a:ℤ)- j)≤ R
def ţ (A:Set ℕ) (L:ℤ) (R:ℕ) (j:ℕ) (l:ℤ):ℝ :=
 if L < l then (if eG A L R j l then 1 else 0)
 else ÿ (fun j'=>if ϶ A R j' then 1 else 0) (L- l).toNat j
lemma aK (A:Set ℕ) (L:ℤ) (R:ℕ) (j:ℕ) (l:ℤ) :
  0≤ ţ A L R j l∧ ţ A L R j l≤1:=by
 unfold ţ
 split_ifs
 · norm_num
 · norm_num
 · exact dH _ (fun _=>by split_ifs <;> norm_num) (fun _=>by split_ifs <;> norm_num) _ _
lemma jw {g:ℕ→ ℤ→ ℝ} (qa:∀ j l,0≤ g j l) (hg1:∀ j l,g j l≤1)
    {A:Set ℕ} {L:ℤ} {R:ℕ} (hgA:∀ j l,0 < g j l→ j∈ A∧ L < l∧ l≤ L+ R)
    {K w:ℕ} (hK:1≤ K) (qav:∀ x,((Ico x (x+ K)).filter (϶ A R)).card≤ w)
    (p j₀:ℕ) (l₀:ℤ) (hl:l₀≤ L) :
    à (ç p g) L j₀ l₀ ≤
      4* w*(1/ 𝓌 (((L- l₀).toNat:ℕ)+1)+1/ K):=by
  set hA:ℕ→ ℝ:=fun j'=>if ϶ A R j' then 1 else 0 with hhA
  have qff : ∀ j l, g j l ≤ if j ∈ A ∧ L < l ∧ l ≤ L + R then 1 else 0 := by
    intro j l
    split_ifs with h
    · exact hg1 j l
    · rcases (qa j l).lt_or_eq with h' | h'
      · exact absurd (hgA j l h') h
      · exact h'.symm.le
  have qgx : ∀ j l, ∃ S, HasSum (fun c : ℕ => â c *
      max (g (j+1) (l+((c+2:ℕ):ℤ))) (ţ A L R (j+1) (l+((c+2:ℕ):ℤ)))) S ∧
      S≤ ţ A L R j l:=by
    intro j l
    have qg : Ò (fun c : ℕ => â c *
        max (g (j+1) (l+((c+2:ℕ):ℤ))) (ţ A L R (j+1) (l+((c+2:ℕ):ℤ)))) :=
      Ò.of_nonneg_of_le
        (fun c=>Ã (Ō c) (le_max_of_le_right (aK _ _ _ _ _).1))
        (fun c=>mul_le_of_le_one_right (Ō c)
          (max_le (hg1 _ _) (aK _ _ _ _ _).2)) Ν.summable
    refine ⟨_,qg.hasSum,?_⟩
    by_cases hlL:L < l
    ·
      have qb2:ţ A L R j l= if eG A L R j l then 1 else 0:=by
        unfold ţ; rw [if_pos hlL]
      have qbb:∀ c:ℕ,max (g (j+1) (l+((c+2:ℕ):ℤ)))
          (ţ A L R (j+1) (l+((c+2:ℕ):ℤ)))≤ ţ A L R j l:=by
        intro c
        rw [qb2]
        set l':=l+((c+2:ℕ):ℤ)
        have hl':L < l':=by simp only [l']; push_cast; omega
        refine max_le ((qff _ _).trans ?_) ?_
        · split_ifs with h1 h2
          · exact Ü
          · exfalso; apply h2
            refine ⟨j+1,h1.1,by omega,?_⟩
            have:=h1.2.2; simp only [l'] at this; push_cast at this ⊢; omega
          · norm_num
          · exact Ü
        · unfold ţ; rw [if_pos hl']
          split_ifs with h1 h2
          · exact Ü
          · exfalso; apply h2
            obtain ⟨a,haA,ha1,ha2⟩:=h1
            refine ⟨a,haA,by omega,?_⟩
            simp only [l'] at ha2; push_cast at ha2 ⊢; omega
          · norm_num
          · exact Ü
      have h2:=hasSum_le (fun c=>Á (qbb c) (Ō c))
        qg.hasSum (Ν.mul_right (ţ A L R j l))
      linarith
    ·
      push Not at hlL
      set t:=(L- l).toNat with ht
      have qb2:ţ A L R j l= ÿ hA t j:=by unfold ţ; rw [if_neg (by omega)]
      rw [qb2]
      refine hasSum_le (fun c=>Á ?_ (Ō c)) qg.hasSum
        (ft hA t j)
      set l':=l+((c+2:ℕ):ℤ)
      by_cases htc:t < c+2
      · rw [if_pos htc]
        have hl':L < l':=by simp only [l']; push_cast; omega
        refine max_le ((qff _ _).trans ?_) ?_
        · simp only [hhA]
          split_ifs with h1 h2
          · exact Ü
          · exfalso; apply h2; exact ⟨j+1,h1.1,Ü,by simp⟩
          · norm_num
          · exact Ü
        · unfold ţ; rw [if_pos hl']; simp only [hhA]
          split_ifs with h1 h2
          · exact Ü
          · exfalso; apply h2
            obtain ⟨a,haA,ha1,ha2⟩:=h1
            refine ⟨a,haA,by omega,?_⟩
            simp only [l'] at ha2; push_cast at ha2; omega
          · norm_num
          · exact Ü
      · rw [if_neg htc]
        have hl':¬ L < l':=by simp only [l']; push_cast; omega
        have hg':g (j+1) l'=0:=by
          have:=qff (j+1) l'
          rw [if_neg (fun h=>hl' h.2.1)] at this
          exact le_antisymm this (qa _ _)
        rw [hg', show ţ A L R (j + 1) l' = ÿ hA (t - (c + 2)) (j + 1) by
          unfold ţ; rw [if_neg hl']; congr 1; simp only [l',t]; push_cast; omega]
        exact max_le (dH _ (fun _=>by simp only [hhA]; split_ifs <;> norm_num)
          (fun _=>by simp only [hhA]; split_ifs <;> norm_num) _ _).1 Ü
  have qbf:=f6 qa hg1 (fun j l=>(aK A L R j l).1)
    (fun j l=>(aK A L R j l).2) qgx p L j₀ l₀
  have qb2:ţ A L R j₀ l₀= ÿ hA (L- l₀).toNat j₀:=by
    unfold ţ; rw [if_neg (by omega)]
  rw [qb2] at qbf
  refine qbf.trans ?_
  set t:=(L- l₀).toNat
  set P:ℕ→ Prop:=fun i=>϶ A R (j₀+ i/2+1) with hP
  have e:ÿ hA t j₀=∑ i∈ range (t+1),(if P i then í t i else 0):=by
    unfold ÿ
    refine 𝒢 rfl fun i _=>?_
    simp only [hhA,hP]; split_ifs <;> ring
  rw [e]
  have qlf:∀ a,((Ico a (a+(2* K-1))).filter P).card≤2* w:=by
    intro a
    set s:=(Ico a (a+(2* K-1))).filter P
    have h1 := İ (f := fun i => j₀ + i / 2 + 1) s 2 (by
      intro b _
      refine Ä (𝔅 (t:={2*(b- j₀-1),2*(b- j₀-1)+1}) ?_)
        (į)
      intro i hi
      simp only [𝒩] at hi
      simp only [ī,Ī]
      omega)
    have h2 : (s.image (fun i => j₀ + i / 2 + 1)) ⊆
        (Ico (j₀+ a/2+1) (j₀+ a/2+1+ K)).filter (϶ A R):=by
      intro x hx
      simp only [𝕭,s,𝒩,𝒻,hP] at hx
      obtain ⟨i,⟨⟨hi1,hi2⟩,hiP⟩,rfl⟩:=hx
      simp only [𝒩,𝒻]
      exact ⟨⟨by omega,by omega⟩,hiP⟩
    have h3:=(𝔅 h2).trans (qav _)
    omega
  have hK2:1≤2* K-1:=by omega
  have qz:(1:ℝ)≤ K:=by exact_mod_cast hK
  have hk:(1:ℝ)/((2* K-1:ℕ):ℝ)≤1/ K:=by
    apply div_le_div_of_nonneg_left Ë (by positivity)
    rw [𝒶 (by omega)]; push_cast; linarith
  refine (iZ t (2* K-1) (2* w) hK2 P qlf).trans ?_
  calc 2 * ((2 * w : ℕ) : ℝ) * (1 / 𝓌 (t + 1) + 1 / ((2 * K - 1 : ℕ) : ℝ))
      ≤ 2*((2* w:ℕ):ℝ)*(1/ 𝓌 (t+1)+1/ K):=by gcongr
    _= _:=by push_cast; ring
end hit
end À
end Tao_Sec7Lemma710Hit

section Tao_Sec7Lemma710Tail
open Finset
namespace À
lemma fy {g U : ℕ → ℤ → ℝ} {B B' : ℝ} (qa : ∀ j l, 0 ≤ g j l)
   (qc:∀ j l,g j l≤ B) (hU0:∀ j l,0≤ U j l) (hUB:∀ j l,U j l≤ B')
   (hS : ∀ j l, 1 / 4 * g (j + 1) (l + 3) +
     ∑' c:ℕ,wP c* U (j+1) (l+((c+2:ℕ):ℤ))≤ U j l) :
   ∀ j l,å g j l≤ U j l:=by
 have qx:0≤ B:=(qa 0 0).trans (qc 0 0)
 have key : ∀ k : ℕ, ∀ j l, å g j l - U j l ≤ (3 / 4) ^ k * B := by
   intro k
   induction k with
   | zero =>
     intro j l
     have:=Ŷ qa qc j l
     have:=hU0 j l
     simp only [pow_zero,one_mul]; linarith
   | succ k ih =>
     intro j l
     rw [aP qa qc j l]
     have hsT:=ϭ (fun c=>ο qa qc (j+1) (l+((c+2:ℕ):ℤ)))
        (fun c=>Ŷ qa qc (j+1) (l+((c+2:ℕ):ℤ)))
     have hsU:=ϭ (fun c=>hU0 (j+1) (l+((c+2:ℕ):ℤ)))
        (fun c=>hUB (j+1) (l+((c+2:ℕ):ℤ)))
     have hT : HasSum (fun c => wP c * å g (j + 1) (l + ((c + 2 : ℕ) : ℤ)))
         (∑' c:ℕ,(if c=1 then 0 else â c)* å g (j+1) (l+((c+2:ℕ):ℤ))) :=
        hsT.hasSum
     have hd:=hT.sub hsU.hasSum
     have qh := hasSum_le (fun c=>by
         show wP c * å g (j + 1) (l + ((c + 2 : ℕ) : ℤ)) -
             wP c* U (j+1) (l+((c+2:ℕ):ℤ))≤ wP c*((3/4)^ k* B)
         rw [← mul_sub]
         exact Á (ih _ _) (ŵ c)) hd
        (ϊ.mul_right ((3/4)^ k* B))
     have:=hS j l
     rw [É]
     linarith
 intro j l
 by_contra hcon
 push Not at hcon
 rcases qx.lt_or_eq with hBp | hBz
 · obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hcon) hBp)
     (show (3/4:ℝ) < 1 by norm_num)
   have:=key k j l
   rw [lt_div_iff₀ hBp] at hk
   linarith
 · have:=key 0 j l
   rw [← hBz] at this; simp at this; linarith
def Ÿ (c:ℝ) (L₀:ℤ) (_j:ℕ) (l:ℤ):ℝ:=min 1 (c*(26/25:ℝ)^(l- L₀))
lemma ϒ {c:ℝ} (hc:0≤ c) (L₀:ℤ) (j:ℕ) (l:ℤ) :
  0≤ Ÿ c L₀ j l∧ Ÿ c L₀ j l≤1 :=
 ⟨le_min Ë (by positivity),Í _ _⟩
lemma jk {c : ℝ} (hc : 0 ≤ c) (L₀ : ℤ) (j : ℕ) (l : ℤ) :
    å (Ÿ c L₀) j l≤ Ÿ (3* c) L₀ j l:=by
  set z:ℝ:=26/25 with hz
  have hz0:0 < z:=by norm_num [z]
  set U:ℕ→ ℤ→ ℝ:=fun _ l=>min 3 (3* c* z^(l- L₀)) with hU
  have hU0:∀ j l,0≤ U j l:=fun _ _=>le_min (by norm_num) (by positivity)
  have hUB:∀ j l,U j l≤3:=fun _ _=>Í _ _
  have hpp:=Ϻ (z:=z) hz0.le (by norm_num [z])
  have hwz:=Ϯ hpp
  have qgx : ∀ j l, 1 / 4 * Ÿ c L₀ (j + 1) (l + 3) +
      ∑' c':ℕ,wP c'* U (j+1) (l+((c'+2:ℕ):ℤ))≤ U j l:=by
    intro j l
    have hsU:=ϭ (fun c'=>hU0 (j+1) (l+((c'+2:ℕ):ℤ)))
      (fun c'=>hUB (j+1) (l+((c'+2:ℕ):ℤ)))
    refine le_min ?_ ?_
    · have h1 : ∑' c' : ℕ, wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ)) ≤ 3 / 4 * 3 :=
        hasSum_le (fun c'=>Á (hUB (j+1) _) (ŵ c')) hsU.hasSum
          (ϊ.mul_right 3)
      have h2:=(ϒ hc L₀ (j+1) (l+3)).2
      linarith
    · set y := z ^ (l - L₀) with hy
      have hy0:0 < y:=by positivity
      have qbb:∀ c':ℕ,z^(l+((c'+2:ℕ):ℤ)- L₀)= y* z^(c'+2):=by
        intro c'
        rw [hy,← Ê,← zpow_add₀ hz0.ne']; congr 1; ring
      have h1 : ∑' c' : ℕ, wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ)) ≤
          3* c* y*((z/(2- z))^2-1/4* z^(1+2)):=by
        refine hasSum_le (fun c'=>?_) hsU.hasSum (hwz.mul_left (3* c* y))
        show wP c'* U (j+1) (l+((c'+2:ℕ):ℤ))≤3* c* y*(wP c'* z^(c'+2))
        have:U (j+1) (l+((c'+2:ℕ):ℤ))≤3* c*(y* z^(c'+2)):=by
          simp only [hU]; rw [qbb]; exact Ì _ _
        calc wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ)) ≤ wP c' * (3 * c * (y * z ^ (c' + 2))) :=
              Á this (ŵ c')
          _= _:=by ring
      have h2:Ÿ c L₀ (j+1) (l+3)≤ c* y* z^3:=by
        refine (Ì _ _).trans (le_of_eq ?_)
        rw [hy,È,← Ê,← zpow_add₀ hz0.ne']; congr 2; push_cast; ring
      have qds:z^3/4+3*((z/(2- z))^2-1/4* z^(1+2))≤3:=by
        norm_num [z]
      have hcy:0≤ c* y:=by positivity
      show 1/4* Ÿ c L₀ (j+1) (l+3) +
        ∑' c':ℕ,wP c'* U (j+1) (l+((c'+2:ℕ):ℤ))≤3* c* y
      calc 1 / 4 * Ÿ c L₀ (j + 1) (l + 3) + ∑' c' : ℕ, wP c' * U (j + 1) (l + ((c' + 2 : ℕ) : ℤ))
          ≤ 1 / 4 * (c * y * z ^ 3) + 3 * c * y * ((z / (2 - z)) ^ 2 - 1 / 4 * z ^ (1 + 2)) :=
            Ñ (Á h2 (by norm_num)) h1
        _= c* y*(z^3/4+3*((z/(2- z))^2-1/4* z^(1+2))):=by ring
        _≤ c* y*3:=Á qds hcy
        _=3* c* y:=by ring
  have h1:=fy (fun j l=>(ϒ hc L₀ j l).1)
    (fun j l=>(ϒ hc L₀ j l).2) hU0 hUB qgx j l
  have h2:=Ŷ (fun j l=>(ϒ hc L₀ j l).1) (fun j l=>(ϒ hc L₀ j l).2) j l
  unfold Ÿ
  refine le_min h2 (h1.trans (Ì _ _))
lemma d4 (L:ℤ) (R:ℕ) :
    ∀ q j l, ç q (fun _ l' => if L + R < l' then (1 : ℝ) else 0) j l ≤
      Ÿ (3^ q) (L+ R) j l
  | 0, j, l => by
    show (if L+ R < l then (1:ℝ) else 0)≤ _
    unfold Ÿ
    split_ifs with h
    · refine le_min Ü ?_
      simp only [pow_zero,one_mul]
      exact one_le_zpow₀ (by norm_num) (by omega)
    · exact le_min Ë (by positivity)
  | q + 1, j, l => by
    have ih:=d4 L R q
    have hb:=ŏ (B:=1) (g:=fun _ l'=>if L+ R < l' then (1:ℝ) else 0)
      (fun _ _=>by split_ifs <;> norm_num) (fun _ _=>by split_ifs <;> norm_num) q
    show å _ j l≤ _
    refine (ϳ (fun a b=>(hb a b).1) (fun a b=>(hb a b).2)
      (fun a b=>(ϒ (by positivity) _ a b).1)
      (fun a b=>(ϒ (by positivity) _ a b).2) ih j l).trans ?_
    refine (jk (by positivity) _ j l).trans (le_of_eq ?_)
    rw [É]; ring_nf
lemma fv (L:ℤ) (R p:ℕ) (j:ℕ) (l:ℤ) (hl:l≤ L) :
  à (ç p (fun _ l'=>if L+ R < l' then (1:ℝ) else 0)) L j l ≤
   28*3^ p*(26/25:ℝ)^(-(R:ℤ)):=by
 set z:ℝ:=26/25 with hz
 have hz0:0 < z:=by norm_num [z]
 set G:ℕ→ ℤ→ ℝ:=fun _ l'=>if L+ R < l' then (1:ℝ) else 0
 have hb:=ŏ (B:=1) (g:=G) (fun _ _=>by simp only [G]; split_ifs <;> norm_num)
  (fun _ _=>by simp only [G]; split_ifs <;> norm_num) p
 have h1:=ep Ü Ü (fun a b=>(hb a b).1) (fun a b=>(hb a b).2)
  (fun a b=>(ϒ (by positivity) (L+ R) a b).1)
  (fun a b=>(ϒ (by positivity) (L+ R) a b).2) (d4 L R p) L _ j l rfl
 set a:ℝ:=3^ p* z^(-(R:ℤ)) with ha
 have ha0:0 < a:=by positivity
 have he:∀ j' l',Ÿ (3^ p) (L+ R) j' l'= a* min (1/ a) (z^(l'- L)):=by
  intro j' l'
  unfold Ÿ
  rw [mul_min_of_nonneg _ _ ha0.le,mul_one_div_cancel ha0.ne']
  congr 1
  rw [ha,È,← zpow_add₀ hz0.ne']; congr 2; ring
 have h2:à (Ÿ (3^ p) (L+ R)) L j l= a* à (fun _ l'=>min (1/ a) (z^(l'- L))) L j l:=by
  rw [← 𝕐]; congr 1; funext j' l'; exact he j' l'
 have h3:=aG (g:=fun _ l'=>min (1/ a) (z^(l'- L))) (T:=1/ a)
  (fun _ _=>le_min (by positivity) (by positivity)) (fun _ _=>Í _ _)
  (fun _ _ _=>Ì _ _) j l hl
 calc à (ç p G) L j l≤ a* à (fun _ l'=>min (1/ a) (z^(l'- L))) L j l:=h1.trans h2.le
  _≤ a*28:=Á h3 ha0.le
  _= _:=by rw [ha]; ring
end À
end Tao_Sec7Lemma710Tail

section Tao_Sec7Lemma710Geom
open Finset
namespace À
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
structure ş (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (j₀:ℕ) (l₀:ℤ) (R:ℕ) (S:ℝ)
  (v:ℕ× ℤ):Prop where
 blk:ò n ε ξ v.1 v.2
 size:S≤ ů n ε ξ v
 above:(ì n ε ξ (j₀,l₀)).2 < v.2
 below:v.2≤(ì n ε ξ (j₀,l₀)).2+ R
 right:j₀+ R+1≤ v.1
 jbound:((v.1:ℝ)- j₀)* 𝒜 9≤(((ì n ε ξ (j₀,l₀)).2:ℝ)- l₀)* 𝒜 2
lemma ch:𝒜 2≤ 𝒜 9 := 𝒧 (by norm_num) (by norm_num)
lemma Zi:𝒜 9≤4* 𝒜 2:=by
 have h:𝒜 16=4* 𝒜 2:=by
  rw [show (16:ℝ)=2^4 by norm_num,𝒸]; norm_num
 rw [← h]; exact 𝒧 (by norm_num) (by norm_num)
lemma c9 (hε:18* ε≤1/100):(18:ℝ)^1* ε≤1/100:=by simpa using hε
lemma Χ {p q:ℕ× ℤ}:q∈ ő n ε ξ p ↔
 (ì n ε ξ p).1≤ q.1∧ q.2≤(ì n ε ξ p).2 ∧
 ((q.1:ℝ)-(ì n ε ξ p).1)* 𝒜 9 +
      (((ì n ε ξ p).2:ℝ)- q.2)* 𝒜 2≤ ů n ε ξ p:=Iff.rfl
variable (hn:1≤ n) (hξ:¬ 3∣ ξ.val) (qb:0 < ε) (hε:18* ε≤1/100)
include hn hξ qb hε
lemma ek {j₀:ℕ} {l₀:ℤ} {R:ℕ} {S:ℝ} {v:ℕ× ℤ} (qx:ò n ε ξ j₀ l₀)
  (hv:ş n ε ξ j₀ l₀ R S v) :
  ů n ε ξ v <
    (((ì n ε ξ v).2:ℝ)-(ì n ε ξ (j₀,l₀)).2)* 𝒜 2:=by
 have hρ:=c9 hε
 set L:=(ì n ε ξ (j₀,l₀)).2 with hL
 set c:=ì n ε ξ v with hc
 have qkx:=΢ hn hξ qb Ü hρ v hv.blk
 have qo7:=΢ hn hξ qb Ü hρ (j₀,l₀) qx
 obtain ⟨hv1,hv2,hv3⟩:=Χ.mp qkx.1
 obtain ⟨h01,h02,h03⟩:=Χ.mp qo7.1
 simp only at hv1 hv2 hv3 h01 h02 h03
 have hl2:0 < 𝒜 2:=𝒦 (by norm_num)
 have qpj:=ch
 by_contra hcon
 push Not at hcon
 have hRv:R≤ v.1:=by have:=hv.right; omega
 set q:ℕ× ℤ:=(max c.1 (v.1- R),L) with hq
 have hab:=hv.above
 have hbe:=hv.below
 have hq1:q∈ ő n ε ξ v:=by
  rw [Χ]
  refine ⟨Ç _ _,by simp only [hq]; omega,?_⟩
  simp only [hq]
  rcases le_total c.1 (v.1- R) with hm | hm
  · rw [max_eq_right hm,𝒶 hRv]
    have:((v.2:ℝ)- L)≤ R:=by
        have:v.2- L≤(R:ℤ):=by omega
        exact_mod_cast this
    have hR0:(0:ℝ)≤ R:=by positivity
    nlinarith
  · rw [max_eq_left hm]; linarith [hcon]
 have hq2:q∈ ő n ε ξ (j₀,l₀):=by
  rw [Χ]
  have hjR:=hv.right
  refine ⟨Ä (by omega:(ì n ε ξ (j₀,l₀)).1≤ v.1- R) (Æ _ _),
    by simp only [hq]; exact Ü,?_⟩
  simp only [hq,← hL,sub_self,zero_mul,add_zero]
  have hqv:((max c.1 (v.1- R):ℕ):ℝ)≤ v.1:=by
    exact_mod_cast max_le hv1 (𝕯 _ _)
  have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
  have:=hv.jbound
  rw [← hL] at this
  nlinarith
 have heq:=cJ hn hξ qb Ü hρ hv.blk qx hq1 hq2
 have qgy:v∈ ő n ε ξ (j₀,l₀):=heq ▸ qkx.1
 have:=(Χ.mp qgy).2.1
 omega
lemma bN {j₀:ℕ} {l₀:ℤ} {R:ℕ} {S:ℝ} {v q:ℕ× ℤ} (qx:ò n ε ξ j₀ l₀)
  (hv:ş n ε ξ j₀ l₀ R S v) (hq:q∈ ő n ε ξ v)
  (hql:(ì n ε ξ (j₀,l₀)).2 < q.2) (hqR:q.2≤(ì n ε ξ (j₀,l₀)).2+ R) :
  (ì n ε ξ v).1≤ q.1∧ q.1 < (ì n ε ξ v).1+ R:=by
 have htip:=ek hn hξ qb hε qx hv
 obtain ⟨h1,h2,h3⟩:=Χ.mp hq
 refine ⟨h1,?_⟩
 have hl2:0 < 𝒜 2:=𝒦 (by norm_num)
 have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
 have qpj:=ch
 have hqL:((q.2:ℝ)-(ì n ε ξ (j₀,l₀)).2)≤ R:=by
  have:q.2-(ì n ε ξ (j₀,l₀)).2≤(R:ℤ):=by omega
  exact_mod_cast this
 have q9:((q.1:ℝ)-(ì n ε ξ v).1)* 𝒜 9 < R* 𝒜 9:=by nlinarith
 have:=lt_of_mul_lt_mul_right q9 hl9.le
 have:(q.1:ℝ) < (ì n ε ξ v).1+ R:=by linarith
 exact_mod_cast this
lemma er {j₀:ℕ} {l₀:ℤ} {R:ℕ} {S:ℝ} {v v':ℕ× ℤ} (qx:ò n ε ξ j₀ l₀)
  (hv:ş n ε ξ j₀ l₀ R S v) (hv':ş n ε ξ j₀ l₀ R S v') {N:ℕ}
  (hN:((R:ℝ)+ N)* 𝒜 2 < S)
  (hcc:(ì n ε ξ v).1≤(ì n ε ξ v').1)
  (hd:(((ì n ε ξ v').1:ℝ)-(ì n ε ξ v).1)* 𝒜 9≤ N* 𝒜 2) :
  ő n ε ξ v= ő n ε ξ v':=by
 have hρ:=c9 hε
 set L:=(ì n ε ξ (j₀,l₀)).2 with hL
 have hl2:0 < 𝒜 2:=𝒦 (by norm_num)
 have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
 set lam:ℤ:=L+ R+ N with qon
 have qed:∀ {u:ℕ× ℤ},ş n ε ξ j₀ l₀ R S u→ lam≤(ì n ε ξ u).2:=by
  intro u hu
  have h1:=ek hn hξ qb hε qx hu
  have h2:=hu.size
  have:((R:ℝ)+ N) < ((ì n ε ξ u).2:ℝ)- L:=by
   by_contra hc; push Not at hc
   have:=Â hc hl2.le
   linarith
  have:((R:ℤ)+ N) < (ì n ε ξ u).2- L:=by exact_mod_cast this
  omega
 obtain ⟨hv1,hv2,hv3⟩:=Χ.mp (΢ hn hξ qb Ü hρ v hv.blk).1
 obtain ⟨qos,hv2',hv3'⟩:=Χ.mp (΢ hn hξ qb Ü hρ v' hv'.blk).1
 have hbe:=hv.below
 have hbe':=hv'.below
 set x:ℕ× ℤ:=((ì n ε ξ v').1,lam) with hx
 have hx1:x∈ ő n ε ξ v:=by
  rw [Χ]
  refine ⟨hcc,qed hv,?_⟩
  simp only [hx]
  have hlv:(N:ℝ)≤(lam:ℝ)- v.2:=by
   have:(N:ℤ)≤ lam- v.2:=by omega
   exact_mod_cast this
  have hvc:0≤((v.1:ℝ)-(ì n ε ξ v).1)* 𝒜 9:=by
   have:((ì n ε ξ v).1:ℝ)≤ v.1:=by exact_mod_cast hv1
   nlinarith
  nlinarith
 have hx2:x∈ ő n ε ξ v':=by
  rw [Χ]
  refine ⟨Ü,qed hv',?_⟩
  simp only [hx,sub_self,zero_mul,zero_add]
  have hlv:(v'.2:ℝ)≤ lam:=by
   have:v'.2≤ lam:=by omega
   exact_mod_cast this
  have hvc:0≤((v'.1:ℝ)-(ì n ε ξ v').1)* 𝒜 9:=by
   have:((ì n ε ξ v').1:ℝ)≤ v'.1:=by exact_mod_cast qos
   nlinarith
  nlinarith
 exact cJ hn hξ qb Ü hρ hv.blk hv'.blk hx1 hx2
open Classical in
lemma iC {j₀ : ℕ} {l₀ : ℤ} {R : ℕ} {S : ℝ} (qx : ò n ε ξ j₀ l₀) (A : Set ℕ)
    (hA:∀ a∈ A,(j₀ < a∧ a < j₀+ R+1)∨∃ v,ş n ε ξ j₀ l₀ R S v∧ v.1= a)
    {N K:ℕ} (hN:((R:ℝ)+ N)* 𝒜 2 < S) (hKN:4*(K+2* R)≤ N) (x:ℕ) :
    ((Ico x (x+ K)).filter (϶ A R)).card≤4* R:=by
  set T:=(Ico x (x+ K)).filter (϶ A R) with hT
  have hl2:0 < 𝒜 2:=𝒦 (by norm_num)
  have hl94:=Zi
  have hρ:=c9 hε
  have qcs:∀ j∈ T,∃ a∈ A,j≤ a∧ a≤ j+ R:=by
    intro j hj
    simp only [hT,𝒩] at hj
    obtain ⟨a,ha,h1,h2⟩:=hj.2
    exact ⟨a,ha,h1,by omega⟩
  have qij:∀ j∈ T,j < j₀+ R+1→ j∈ Ico (j₀+1- R) (j₀+ R+1):=by
    intro j hj hjl
    obtain ⟨a,ha,h1,h2⟩:=qcs j hj
    simp only [𝒻]
    refine ⟨?_,hjl⟩
    rcases hA a ha with h | ⟨v,hv,rfl⟩
    · omega
    · have:=hv.right; omega
  by_cases qs:∃ j∈ T,j₀+ R+1≤ j
  · obtain ⟨js, hjs,hjsR⟩:=qs
    obtain ⟨as,has,has1,has2⟩:=qcs js hjs
    obtain ⟨vs,hvs,hvsa⟩:∃ v,ş n ε ξ j₀ l₀ R S v∧ v.1= as:=by
      rcases hA as has with h | h
      · omega
      · exact h
    set cs:=(ì n ε ξ vs).1 with hcs
    have hns:=bN hn hξ qb hε qx hvs (΢ hn hξ qb Ü hρ vs hvs.blk).1
      hvs.above hvs.below
    have q8 : T ⊆ Ico (j₀ + 1 - R) (j₀ + R + 1) ∪ Ico (cs - R) (cs + R) := by
      intro j hj
      rw [𝕬]
      by_cases hjl:j < j₀+ R+1
      · exact Or.inl (qij j hj hjl)
      · right
        obtain ⟨a,ha,h1,h2⟩:=qcs j hj
        obtain ⟨v,hv,hva⟩:∃ v,ş n ε ξ j₀ l₀ R S v∧ v.1= a:=by
          rcases hA a ha with h | h
          · omega
          · exact h
        have hnv:=bN hn hξ qb hε qx hv (΢ hn hξ qb Ü hρ v hv.blk).1
          hv.above hv.below
        have hjx:j∈ Ico x (x+ K):=(𝒩.mp hj).1
        have qpe:js∈ Ico x (x+ K):=(𝒩.mp hjs).1
        simp only [𝒻] at hjx qpe
        have heq : ő n ε ξ v = ő n ε ξ vs := by
          rcases le_total (ì n ε ξ v).1 cs with hc | hc
          · refine er hn hξ qb hε qx hv hvs hN hc ?_
            have hd:cs-(ì n ε ξ v).1≤ K+2* R:=by omega
            have hd' : ((cs : ℝ) - (ì n ε ξ v).1) ≤ K + 2 * R := by
              have:((cs-(ì n ε ξ v).1:ℕ):ℝ)≤((K+2* R:ℕ):ℝ):=by
                exact_mod_cast hd
              rw [𝒶 hc] at this; push_cast at this; exact this
            have qok:4*((K:ℝ)+2* R)≤ N:=by exact_mod_cast hKN
            have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
            nlinarith
          · refine (er hn hξ qb hε qx hvs hv hN hc ?_).symm
            have hd:(ì n ε ξ v).1- cs≤ K+2* R:=by omega
            have hd' : (((ì n ε ξ v).1 : ℝ) - cs) ≤ K + 2 * R := by
              have:(((ì n ε ξ v).1- cs:ℕ):ℝ)≤((K+2* R:ℕ):ℝ):=by
                exact_mod_cast hd
              rw [𝒶 hc] at this; push_cast at this; exact this
            have qok:4*((K:ℝ)+2* R)≤ N:=by exact_mod_cast hKN
            have hl9:0 < 𝒜 9:=𝒦 (by norm_num)
            nlinarith
        have qgy:v∈ ő n ε ξ vs:=heq ▸ (΢ hn hξ qb Ü hρ v hv.blk).1
        have:=bN hn hξ qb hε qx hvs qgy hv.above hv.below
        simp only [𝒻]
        omega
    calc T.card≤(Ico (j₀+1- R) (j₀+ R+1)∪ Ico (cs- R) (cs+ R)).card := 𝔅 q8
      _ ≤ (Ico (j₀+1- R) (j₀+ R+1)).card+(Ico (cs- R) (cs+ R)).card := Į _ _
      _≤4* R:=by simp only [𝕙]; omega
  · push Not at qs
    have q8:T⊆ Ico (j₀+1- R) (j₀+ R+1):=fun j hj=>qij j hj (qs j hj)
    calc T.card≤(Ico (j₀+1- R) (j₀+ R+1)).card:=𝔅 q8
      _≤4* R:=by simp only [𝕙]; omega
end
end À
end Tao_Sec7Lemma710Geom

section Tao_Sec7Lemma710
open Finset
namespace À
section
variable {g g':ℕ→ ℤ→ ℝ} {B B':ℝ}
lemma dd (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
     (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
     ∀ p j l,ç p (fun j l=>g j l+ g' j l) j l= ç p g j l+ ç p g' j l
   | 0,_,_=>rfl
   | p+1,j,l=>by
     have ih:ç p (fun j l=>g j l+ g' j l)= fun j l=>ç p g j l+ ç p g' j l :=
      funext fun a=>funext fun b=>dd qa qc qe qf p a b
     have b1:=ŏ qa qc p
     have b2:=ŏ qe qf p
     show å (ç p (fun j l=>g j l+ g' j l)) j l= å (ç p g) j l+ å (ç p g') j l
     rw [ih]
     exact 𝓤 (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
      (fun a b=>(b2 a b).2) j l
lemma cN (qa:∀ j l,0≤ g j l) (qc:∀ j l,g j l≤ B)
    (qe:∀ j l,0≤ g' j l) (qf:∀ j l,g' j l≤ B') :
    ∀ p j l, (∀ j' l', (j' = j ∧ l' = l) ∨ Ι j l j' l' → g j' l' ≤ g' j' l') →
      ç p g j l≤ ç p g' j l
  | 0,j,l,h=>h j l (Or.inl ⟨rfl,rfl⟩)
  | p + 1, j, l, h => by
    have b1:=ŏ qa qc p
    have b2:=ŏ qe qf p
    refine ab (fun a b=>(b1 a b).1) (fun a b=>(b1 a b).2) (fun a b=>(b2 a b).1)
      (fun a b=>(b2 a b).2) j l (fun j' l' hr=>?_)
    refine cN qa qc qe qf p j' l' (fun j'' l'' h''=>h j'' l'' (Or.inr ?_))
    rcases h'' with ⟨e1,e2⟩ | h3
    · subst e1 e2; exact hr
    · exact hr.trans h3
end
section
variable {n:ℕ} {ε:ℝ} {ξ:ZMod (3^ n)}
open Classical
def Ϙ (j₀:ℕ) (l₀:ℤ) (ρ:ℕ) (j:ℕ) (l':ℤ):ℝ :=
 if 7*(ρ:ℤ)≤10*((j:ℤ)- j₀)-3*(l'- l₀) then 1 else 0
def a2 (n:ℕ) (ε:ℝ) (ξ:ZMod (3^ n)) (S:ℝ) (j₀:ℕ) (l₀ L:ℤ) (R ρ:ℕ)
  (j:ℕ) (l':ℤ):ℝ :=
 if ý n ε ξ S j l'=1∧ L < l'∧ l'≤ L+ R∧ j₀ < j ∧
  10*((j:ℤ)- j₀)≤3*(L- l₀)+8* R+7* ρ then 1 else 0
lemma Ϧ (P:Prop) [Decidable P]:0≤(if P then (1:ℝ) else 0)∧(if P then (1:ℝ) else 0)≤1:=by
 split_ifs <;> norm_num
lemma fL (S : ℝ) (j₀ : ℕ) (l L : ℤ) (R ρ p : ℕ) :
    à (ç p (ý n ε ξ S)) L j₀ l ≤
      à (ç p (fun _ l'=>if L+ R < l' then (1:ℝ) else 0)) L j₀ l +
      à (Ϙ j₀ l ρ) L j₀ l+ à (ç p (a2 n ε ξ S j₀ l L R ρ)) L j₀ l:=by
  set G:ℕ→ ℤ→ ℝ:=fun _ l'=>if L+ R < l' then (1:ℝ) else 0 with hG
  set g3:=a2 n ε ξ S j₀ l L R ρ with hg3
  have bG:∀ j l',0≤ G j l'∧ G j l'≤1:=fun _ _=>Ϧ _
  have b3:∀ j l',0≤ g3 j l'∧ g3 j l'≤1:=fun _ _=>Ϧ _
  have bb:∀ j l',0≤ Ϙ j₀ l ρ j l'∧ Ϙ j₀ l ρ j l'≤1:=fun _ _=>Ϧ _
  have bI:∀ j l',0≤ ý n ε ξ S j l'∧ ý n ε ξ S j l'≤1:=fun _ _=>Ϧ _
  have iG:=ŏ (fun a b=>(bG a b).1) (fun a b=>(bG a b).2) p
  have i3:=ŏ (fun a b=>(b3 a b).1) (fun a b=>(b3 a b).2) p
  have iI:=ŏ (fun a b=>(bI a b).1) (fun a b=>(bI a b).2) p
  have hpt : ∀ je le, cd L j₀ l je le →
      ç p (ý n ε ξ S) je le≤(ç p G je le+ Ϙ j₀ l ρ je le)+ ç p g3 je le:=by
    rintro je le ⟨hLe,hj,hl⟩
    by_cases hb:7*(ρ:ℤ)≤10*((je:ℤ)- j₀)-3*(le- l)
    · have:Ϙ j₀ l ρ je le=1:=by unfold Ϙ; rw [if_pos hb]
      rw [this]; linarith [(iI je le).2,(iG je le).1,(i3 je le).1]
    · have hb0 : Ϙ j₀ l ρ je le = 0 := by unfold Ϙ; rw [if_neg hb]
      have qal := cN (g := ý n ε ξ S) (g' := fun j l' => G j l' + g3 j l')
        (fun a b=>(bI a b).1) (fun a b=>(bI a b).2)
        (fun a b=>Ô (bG a b).1 (b3 a b).1) (fun a b=>Ñ (bG a b).2 (b3 a b).2)
        p je le (by
          intro j' l' hr
          have hr':je≤ j'∧ le≤ l'∧2*((j':ℤ)- je)≤ l'- le:=by
            rcases hr with ⟨rfl,rfl⟩ | ⟨h1,h2⟩
            · omega
            · omega
          by_cases hGc:L+ R < l'
          · have:G j' l'=1:=by simp only [hG]; rw [if_pos hGc]
            rw [this]; linarith [(bI j' l').2,(b3 j' l').1]
          · have hG0 : G j' l' = 0 := by simp only [hG]; rw [if_neg hGc]
            rw [hG0,zero_add]
            by_cases hbi:ý n ε ξ S j' l'=1
            · have:g3 j' l'=1:=by
                simp only [hg3,a2]
                rw [if_pos ⟨hbi,by omega,by omega,by omega,by omega⟩]
              rw [this,hbi]
            · have:ý n ε ξ S j' l'=0:=by
                unfold ý at hbi ⊢; split_ifs at hbi ⊢ <;> simp_all
              rw [this]; exact (b3 j' l').1)
      rw [dd (fun a b => (bG a b).1) (fun a b => (bG a b).2) (fun a b => (b3 a b).1)
        (fun a b=>(b3 a b).2)] at qal
      rw [hb0]; linarith
  have h1:=bE (B:=1) (B':=3) Ü (fun a b=>(iI a b).1) (fun a b=>(iI a b).2)
    (by norm_num) (fun a b=>Ô (Ô (iG a b).1 (bb a b).1) (i3 a b).1)
    (fun a b=>by linarith [(iG a b).2,(bb a b).2,(i3 a b).2]) L j₀ l hpt
  rw [ϴ (B := 2) (B' := 1) (by norm_num) Ü
    (fun a b=>Ô (iG a b).1 (bb a b).1) (fun a b=>by linarith [(iG a b).2,(bb a b).2])
    (fun a b=>(i3 a b).1) (fun a b=>(i3 a b).2),
    ϴ (B:=1) (B':=1) Ü Ü (fun a b=>(iG a b).1) (fun a b=>(iG a b).2)
    (fun a b=>(bb a b).1) (fun a b=>(bb a b).2)] at h1
  exact h1
lemma it (j₀:ℕ) (l L:ℤ) (ρ:ℕ) :
  à (Ϙ j₀ l ρ) L j₀ l≤(51/50:ℝ)^(-(7*(ρ:ℤ))):=by
 refine eh (fun _ _=>(Ϧ _).1) (fun _ _=>(Ϧ _).2) ρ j₀ l L (fun j l'=>?_)
 unfold VJ
 split_ifs with h
 · exact one_le_zpow₀ (by norm_num) (by omega)
 · positivity
end
lemma f4:∃ C₀:ℕ,∀ m:ℕ,C₀≤ m →
  2000*((m:ℝ)+1)^(4/5:ℝ)≤((m:ℝ)+1)/ 𝒜 ((m:ℝ)+1)^2:=by
 have h:=(isLittleO_log_rpow_atTop (r:=1/10) (by norm_num)).bound
  (c:=1/45) (by norm_num)
 obtain ⟨X,hX⟩:=𝕀.mp (h.and (Ķ 2))
 refine ⟨⌈X⌉₊,fun m hm=>?_⟩
 set x:ℝ:=(m:ℝ)+1 with hx
 have hxX:X≤ x:=by
  have:=𝓎 X
  have:(⌈X⌉₊:ℝ)≤ m:=by exact_mod_cast hm
  linarith
 obtain ⟨h1,h2⟩:=hX x hxX
 have qu:0 < x:=by linarith
 have qm:0 < 𝒜 x:=𝒦 (by linarith)
 have hr0:0 < x^(1/10:ℝ):=𝒡 qu _
 rw [𝔆 qm.le,𝔆 hr0.le] at h1
 have hsq:𝒜 x^2≤ x^(1/5:ℝ)/2025:=by
  have:x^(1/5:ℝ)=(x^(1/10:ℝ))^2:=by
      rw [← 𝒨,← 𝓉 qu.le]; norm_num
  rw [this]; nlinarith
 rw [le_div_iff₀ (by positivity)]
 have qoj:x^(4/5:ℝ)* x^(1/5:ℝ)= x:=by
  rw [← 𝓃 qu]; norm_num
 have h45:0≤ x^(4/5:ℝ):=by positivity
 calc 2000* x^(4/5:ℝ)* 𝒜 x^2≤2000* x^(4/5:ℝ)*(x^(1/5:ℝ)/2025) :=
       Á hsq (by positivity)
  _=2000/2025*(x^(4/5:ℝ)* x^(1/5:ℝ)):=by ring
  _≤ x:=by rw [qoj]; nlinarith
lemma gS {p R:ℕ} {r:ℝ} (hr:(p:ℝ)≤ r) (hR:60* r≤ R) :
     (3:ℝ)^ p*(26/25:ℝ)^(-(R:ℤ))≤ 𝒝 (-r):=by
 have hr0:0≤ r:=Ä (𝓆 p) hr
 have he:𝒝 1 < 2.7182818286:=Real.exp_one_lt_d9
 have qii:3* 𝒝 1≤(26/25:ℝ)^60:=by
     have:(3:ℝ)*2.7182818286≤(26/25:ℝ)^60:=by norm_num
     linarith
 have h1:(3* 𝒝 1)^ r≤((26/25:ℝ)^60)^ r := 𝒹 (by positivity) qii hr0
 have h2:((26/25:ℝ)^60)^ r=(26/25:ℝ)^(60* r):=by
     rw [← 𝒨,← 𝓉 (by norm_num)]; norm_num
 have h3:(26/25:ℝ)^(60* r)≤(26/25:ℝ)^(R:ℝ) := 𝒣 (by norm_num) hR
 have h4:(3* 𝒝 1)^ r=3^ r* 𝒝 r:=by
     rw [𝓿 (by norm_num) (by positivity),Real.exp_one_rpow]
 have h5:(3:ℝ)^(p:ℝ)≤3^ r:=𝒣 (by norm_num) hr
 rw [𝒨] at h3 h5
 have qb3:(3:ℝ)^ p* 𝒝 r≤(26/25:ℝ)^ R:=by
     have:=𝒞 r
     nlinarith
 rw [zpow_neg,Ê,𝓴]
 rw [show (3:ℝ)^ p*((26/25:ℝ)^ R)⁻¹=3^ p/(26/25:ℝ)^ R by ring,
     div_le_iff₀ (by positivity)]
 calc (3:ℝ)^ p=3^ p* 𝒝 r*(𝒝 r)⁻¹:=by
       rw [È,mul_inv_cancel₀ (𝒞 r).ne',mul_one]
     _≤(26/25:ℝ)^ R*(𝒝 r)⁻¹ :=
       Â qb3 (inv_nonneg.mpr (𝒞 r).le)
     _= _:=by ring
set_option maxHeartbeats 2000000 in
open Classical in
lemma jJ {ε:ℝ} (qb:0 < ε) (hε:18* ε≤1/100):ϵ ε:=by
  obtain ⟨C₀,hC₀⟩:=f4
  refine ⟨11000,1,one_pos,C₀+2,?_⟩
  intro n hn ξ hξ m hm ql l hDB p S a hS1 hSM _hp ha
  set M:ℝ:=(m:ℝ)+1 with qa0
  set j₀:=n/2-(m+1) with hj₀
  set L:=ú n ε ξ j₀ l with qlu
  set r:ℝ:=a^2*(1+ p) with hr
  rw [one_mul]
  have hp0:(0:ℝ)≤ p:=𝓆 p
  have hr1:1≤ r:=by
    have:1≤ a^2:=Ù ha
    nlinarith
  have hpr:(p:ℝ)≤ r:=by
    have:1≤ a^2:=Ù ha
    nlinarith
  have q5:0 < S:=by linarith
  have bI:∀ j l',0≤ ý n ε ξ S j l'∧ ý n ε ξ S j l'≤1:=fun _ _=>Ϧ _
  have iI:=ŏ (fun a b=>(bI a b).1) (fun a b=>(bI a b).2) p
  have hF1:à (ç p (ý n ε ξ S)) L j₀ l≤1 :=
    ϥ Ü (fun a b=>(iI a b).1) (fun a b=>(iI a b).2) L j₀ l
  have hexp0:0≤11000* 𝒝 (-r):=by positivity
  have hrw:11000* a^2*(1+ p)/ S=11000* r/ S:=by rw [hr]; ring
  rw [hrw]
  by_cases qix:1≤11000* r/ S
  · linarith
  push Not at qix
  have hrS:11000* r < S:=by rwa [div_lt_one q5] at qix
  obtain ⟨hj1,qx,qe8⟩:=hDB
  have hLtop:L=(ì n ε ξ (j₀,l)).2:=rfl
  set s:ℤ:=L- l with qa1
  have qiy:(Ε n ε ξ j₀ l:ℝ)= s:=by
    simp only [Ε,qa1,qlu,ú]
  rw [qiy] at qe8
  have hev:=hC₀ m (by omega)
  have hM1:1≤ M:=by simp only [qa0]; linarith [𝓆 (α:=ℝ) m]
  have hS2:S^2≤ M^(4/5:ℝ):=by
    have h:=pow_le_pow_left₀ q5.le hSM 2
    rw [← 𝒨 (M^(2/5:ℝ)),← 𝓉 (by linarith)] at h
    norm_num at h; exact h
  have hsS:2000* S^2 < (s:ℝ):=by linarith
  have hS11:11000≤ S:=by linarith
  have hSsq:S≤ S^2:=by nlinarith
  have qn:0 < s:=by
    have:(0:ℝ) < s:=by nlinarith
    exact_mod_cast this
  have hl:l≤ L:=by omega
  set R:ℕ:=⌈60* r⌉₊ with hRdef
  have hR1:60* r≤ R:=𝓎 _
  have hR2:(R:ℝ) < 60* r+1:=𝓑 (by positivity)
  have hR61:(R:ℝ)≤61* r:=by linarith
  have hRS:(R:ℝ)≤ S/180:=by linarith
  set ρ:ℕ:=s.toNat/200 with qly
  have hst:((s.toNat:ℕ):ℝ)= s:=by
    have:((s.toNat:ℕ):ℤ)= s:=Int.toNat_of_nonneg qn.le
    exact_mod_cast this
  have hρ1:(ρ:ℝ)*200≤ s:=by
    have:ρ*200≤ s.toNat:=Nat.div_mul_le_self _ _
    rw [← hst]; exact_mod_cast this
  have hρ2:(s:ℝ) < (ρ+1)*200:=by
    have:s.toNat < (ρ+1)*200:=by simp only [qly]; omega
    rw [← hst]; exact_mod_cast this
  set N:ℕ:=⌊S⌋₊ with hNdef
  have hN1:(N:ℝ)≤ S:=𝓚 q5.le
  have hN2:S-1 < N:=by have:=𝓀 S; linarith
  have hN4:(S-5)/4 < ((N/4:ℕ):ℝ):=by
    have h1:N < 4*(N/4)+4:=by omega
    have h2:(N:ℝ) < 4*((N/4:ℕ):ℝ)+4:=by exact_mod_cast h1
    linarith
  have h2R:2* R≤ N/4:=by
    have:((2* R:ℕ):ℝ) < ((N/4:ℕ):ℝ):=by push_cast; linarith
    exact_mod_cast this.le
  set K:ℕ:=N/4-2* R with qc8
  have qkj:(K:ℝ)=((N/4:ℕ):ℝ)-2* R:=by
    simp only [qc8]; rw [𝒶 h2R]; push_cast; ring
  have hK8:S/8≤ K:=by rw [qkj]; linarith
  have hK1:1≤ K:=by
    have:(1:ℝ)≤ K:=by linarith
    exact_mod_cast this
  have hKN:4*(K+2* R)≤ N:=by simp only [qc8]; omega
  have hl2lt:=𝓪
  have qf3:0 < 𝒜 2:=𝒦 (by norm_num)
  have hNS:((R:ℝ)+ N)* 𝒜 2 < S:=by
    have h1:((R:ℝ)+ N)≤181/180* S:=by linarith
    calc ((R:ℝ)+ N)* 𝒜 2≤181/180* S* 𝒜 2 :=
          Â h1 qf3.le
      _ < S:=by
          have h3:𝒜 2 < 180/181:=by linarith
          have:=mul_lt_mul_of_pos_left h3 (by positivity:(0:ℝ) < 181/180* S)
          linarith
  have hl9:10* 𝒜 9≤32* 𝒜 2:=by
    have:=𝒧 (by norm_num:(0:ℝ) < 9^10) (by norm_num:(9:ℝ)^10≤2^32)
    rw [𝒸,𝒸] at this; push_cast at this; linarith
  have qac:=fL (n:=n) (ε:=ε) (ξ:=ξ) S j₀ l L R ρ p
  have T1:=fv L R p j₀ l hl
  have T1':28*3^ p*(26/25:ℝ)^(-(R:ℤ))≤28* 𝒝 (-r):=by
    have:=gS hpr hR1
    rw [È]; linarith
  have T2:=it j₀ l L ρ
  have T2':(51/50:ℝ)^(-(7*(ρ:ℤ)))≤1/ S:=by
    rw [zpow_neg,show (7*(ρ:ℤ))=((7* ρ:ℕ):ℤ) by push_cast; ring,Ê]
    have hb:=one_add_mul_le_pow (show (-2:ℝ)≤1/50 by norm_num) (7* ρ)
    have q7:S≤1+((7* ρ:ℕ):ℝ)*(1/50):=by push_cast; nlinarith
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le q5
    rw [show (51/50:ℝ)=1+1/50 by norm_num]; linarith
  set g3:=a2 n ε ξ S j₀ l L R ρ with hg3
  have b3:∀ j l',0≤ g3 j l'∧ g3 j l'≤1:=fun _ _=>Ϧ _
  set A:Set ℕ:={j | ∃ l',0 < g3 j l'} with hAdef
  have hgA:∀ j l',0 < g3 j l'→ j∈ A∧ L < l'∧ l'≤ L+ R:=by
    intro j l' h
    refine ⟨⟨l',h⟩,?_⟩
    simp only [hg3,a2] at h
    split_ifs at h with hc
    · exact ⟨hc.2.1,hc.2.2.1⟩
    · norm_num at h
  have hA:∀ a∈ A,(j₀ < a∧ a < j₀+ R+1)∨∃ v,ş n ε ξ j₀ l R S v∧ v.1= a:=by
    rintro a ⟨l',h⟩
    simp only [hg3,a2] at h
    split_ifs at h with hc
    swap; · norm_num at h
    obtain ⟨hbi,hL1,hL2,hja,qot⟩:=hc
    by_cases hsm:a < j₀+ R+1
    · exact Or.inl ⟨hja,hsm⟩
    · right
      refine ⟨(a,l'),?_,rfl⟩
      have hbb:ò n ε ξ a l'∧ S≤ ů n ε ξ (a,l'):=by
        unfold ý at hbi; split_ifs at hbi with hh
        · exact hh
        · norm_num at hbi
      refine ⟨hbb.1,hbb.2,hL1,hL2,by simp only; omega,?_⟩
      show ((a:ℝ)- j₀)* 𝒜 9≤((L:ℝ)- l)* 𝒜 2
      have hd':((10*((a:ℤ)- j₀):ℤ):ℝ)≤((3*(L- l)+8* R+7* ρ:ℤ):ℝ):=by
        exact_mod_cast qot
      push_cast at hd'
      have hsL:((L:ℝ)- l)= s:=by simp only [qa1]; push_cast; ring
      rw [hsL] at hd' ⊢
      have hda:(0:ℝ)≤(a:ℝ)- j₀:=by
        have:(j₀:ℝ)≤ a:=by exact_mod_cast hja.le
        linarith
      have hSs:S < (s:ℝ)/2000:=by nlinarith
      have h32:32*((a:ℝ)- j₀)≤10* s:=by nlinarith
      nlinarith [Á hl9 hda,Â h32 qf3.le]
  have qav:=fun x=>iC hn hξ qb hε qx A hA hNS hKN x
  have T3:=jw (g:=g3) (fun a b=>(b3 a b).1) (fun a b=>(b3 a b).2) hgA hK1 qav p j₀ l hl
  have htn:(((L- l).toNat:ℕ):ℝ)= s:=hst
  rw [htn] at T3
  have hsq:1/ 𝓌 ((s:ℝ)+1)≤1/ S:=by
    apply one_div_le_one_div_of_le q5
    have h:=𝕰 (show S^2≤(s:ℝ)+1 by nlinarith)
    rwa [𝖇 q5.le] at h
  have hKi:1/(K:ℝ)≤8/ S:=by
    have:=one_div_le_one_div_of_le (by positivity:0 < S/8) hK8
    rwa [one_div_div] at this
  have hR0:(0:ℝ)≤ R:=𝓆 R
  have T3':4*((4* R:ℕ):ℝ)*(1/ 𝓌 ((s:ℝ)+1)+1/ K)≤144* R/ S:=by
    push_cast
    calc 4*(4*(R:ℝ))*(1/ 𝓌 ((s:ℝ)+1)+1/ K)≤4*(4* R)*(1/ S+8/ S):=by
          gcongr
      _=144* R/ S:=by field_simp; ring
  have qa4:1/ S+144* R/ S≤8785* r/ S:=by
    rw [← add_div]
    apply Å _ q5.le
    linarith
  have hfin2:8785* r/ S≤11000* r/ S:=by
    apply Å _ q5.le; linarith
  have he0:=𝒞 (-r)
  linarith
end À
end Tao_Sec7Lemma710

section Tao_Sec7Lemma710Final
namespace À
lemma ϩ:ó:=by
 set ε:ℝ:=1/(18^121*100) with hε
 have qb:0 < ε:=by positivity
 have qi:(18:ℝ)^121* ε≤1/100:=by rw [hε]; field_simp; norm_num
 have h18:18* ε≤1/100:=by
  have:(18:ℝ)≤18^121:=le_self_pow₀ (by norm_num) (by norm_num)
  nlinarith
 exact fq qb qi (jJ qb h18)
end À
end Tao_Sec7Lemma710Final


open CollatzConjecture Filter Topology

theorem OMA.reusedParent : OMA.R_CollatzConjecture_collatz_conjecture_R4.H1 := by
  classical
  intro d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hf : Tendsto (fun N : ℕ => 𝓌 (N : ℝ)) atTop atTop :=
    ľ.comp tendsto_natCast_atTop_atTop
  have hT := À.ϩ _ hf
  unfold À.Ŏ at hT
  set A : Set ℕ := {N : ℕ | 1 ≤ N ∧ (À.î N : ℝ) < 𝓌 (N : ℝ)} with hA
  have hε : (1 : ℝ) - 1 / (4 * d) < 1 := by
    have : (0 : ℝ) < 1 / (4 * d) := by positivity
    linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (hT.eventually (lt_mem_nhds hε))
  refine ⟨⌈max x0 (𝒝 (2 * d))⌉₊ + 2, fun X hX => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, X = M + 1 := ⟨X - 1, by omega⟩
  set x : ℝ := (M : ℝ) with hxdef
  have hceil : max x0 (𝒝 (2 * d)) ≤ x := by
    have h1 := 𝓎 (max x0 (𝒝 (2 * d)))
    have h2 : ((⌈max x0 (𝒝 (2 * d))⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈max x0 (𝒝 (2 * d))⌉₊ ≤ M)
    linarith
  have hx0' : x0 ≤ x := Ä (Ç _ _) hceil
  have hxe : 𝒝 (2 * d) ≤ x := Ä (Æ _ _) hceil
  have hexp1 : 1 ≤ 𝒝 (2 * d) := 𝓬 (by positivity)
  have hx1 : 1 ≤ x := Ä hexp1 hxe
  have hlogx : 2 * (d : ℝ) ≤ 𝒜 x := by
    rw [← 𝓙 (2 * (d : ℝ))]; exact 𝒧 (𝒞 _) hxe
  have hlogpos : 0 < 𝒜 x := by linarith
  have hgood := hx0 x hx0'
  rw [lt_div_iff₀ hlogpos] at hgood
  have hfl : ⌊x⌋₊ = M := by rw [hxdef]; exact Nat.floor_natCast M
  -- harmonic bounds
  obtain ⟨_, hHup⟩ := À.ö hx1
  rw [hfl] at hHup
  -- split H = logSum A + bad
  have hsplit : ∑ N ∈ 𝒥 1 M, (1 : ℝ) / N =
      À.ŭ A x + ∑ N ∈ (𝒥 1 M).filter (fun N => N ∉ A), (1 : ℝ) / N := by
    unfold À.ŭ
    rw [hfl, ← 𝔢 (𝒥 1 M) (fun N => N ∈ A)]
    congr 1
    simp [𝓈]
  -- the filtered sum is bounded by bad
  have hsub : (𝓨 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) ⊆
      (𝒥 1 M).filter (fun N => N ∉ A) := by
    intro n hn
    simp only [𝒩, 𝒻, 𝓏] at hn ⊢
    obtain ⟨⟨h2, hM⟩, hP⟩ := hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨_, hlt⟩
    have hne : (𝔷 fun m : ℕ => collatzStep^[m] n).Nonempty := ⟨_, ⟨0, rfl⟩⟩
    obtain ⟨i, hi⟩ := 𝕕 hne
    have hle : n ≤ (À.î n) ^ 2 := by
      have := hP i
      unfold À.î
      rw [← hi]; exact this
    have hle' : (n : ℝ) ≤ ((À.î n : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
    have : 𝓌 (n : ℝ) ≤ (À.î n : ℝ) := by
      rw [ŀ (by positivity)]; exact hle'
    linarith
  have hbadle : ∑ n ∈ (𝓨 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℝ) / n ≤
      ∑ N ∈ (𝒥 1 M).filter (fun N => N ∉ A), (1 : ℝ) / N := 𝒤 hsub (fun _ _ _ => by positivity)
  have hIco : 𝓨 1 (M + 1) = 𝒥 1 M := by
    ext n; simp only [𝒻, 𝓏]; omega
  have key : (d : ℝ) * ∑ n ∈ (𝓨 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℝ) / n <
      ∑ n ∈ 𝓨 1 (M + 1), (1 : ℝ) / n := by
    rw [hIco]
    set H := ∑ N ∈ 𝒥 1 M, (1 : ℝ) / N
    set B := ∑ N ∈ (𝒥 1 M).filter (fun N => N ∉ A), (1 : ℝ) / N
    set L := 𝒜 x
    have h4 : (1 - 1 / (4 * (d : ℝ))) * L = L - L / (4 * d) := by ring
    have hdB : (d : ℝ) * B ≤ d * (H - (L - L / (4 * d))) := by
      exact Á (by linarith) (by positivity)
    have hdL : (d : ℝ) * (L / (4 * d)) = L / 4 := by field_simp
    have hS : (d : ℝ) * ∑ n ∈ (𝓨 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℝ) / n ≤ d * B :=
      Á hbadle (by positivity)
    -- d*(H - L + L/(4d)) = d*H - d*L + L/4 < H  ⇔ (d-1) H < d L - L/4
    have hH1 : (d - 1 : ℝ) * H ≤ (d - 1) * (1 + L) := Á hHup (by linarith)
    nlinarith
  have hcast : (((d : ℚ) * ∑ n ∈ (𝓨 2 (M + 1)).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℚ) / n : ℚ) : ℝ) <
      ((∑ n ∈ 𝓨 1 (M + 1), (1 : ℚ) / n : ℚ) : ℝ) := by
    push_cast; exact key
  exact_mod_cast hcast

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1.H1 := by
  obtain ⟨N, hN⟩ := OMA.reusedParent 2 (by omega)
  refine ⟨N, fun X hX => ?_⟩
  have h := hN X hX
  push_cast at h
  refine lt_of_le_of_lt (Á ?_ (by positivity)) h
  refine 𝒤 (fun n hn => ?_) (fun _ _ _ => by positivity)
  simp only [𝒩, 𝒻] at hn ⊢
  exact ⟨⟨Ä (by norm_num) hn.1.1, hn.1.2⟩, hn.2.2⟩
