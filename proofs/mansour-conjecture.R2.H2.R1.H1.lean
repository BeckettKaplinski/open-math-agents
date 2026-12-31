import OMAReductions.R_mansour_conjecture_R2_H2_R1

-- Credit: @iKzN

/-! Block composition with two different inputs. This generalizes the
equal-input gate used for R2.H1. We need both choices of sign and a
rectangle of two separately bounded families. -/

open OMA.S_mansour_conjecture Finset

namespace OMA.MansourCross

private def glue {n m : ℕ} : ((Fin n → Bool) × (Fin m → Bool)) ≃ (Fin (n+m) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

private def freq {n m : ℕ} :
    Finset (Fin n) × Finset (Fin m) ≃ Finset (Fin (n+m)) :=
  Finset.sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr

private lemma glue_inl {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (i : Fin n) :
    glue (x,y) (finSumFinEquiv (Sum.inl i)) = x i := by
  simp [glue]

private lemma glue_inr {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (i : Fin m) :
    glue (x,y) (finSumFinEquiv (Sum.inr i)) = y i := by
  change (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool).symm (x,y)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl

private lemma split {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (x : Fin n → Bool) (y : Fin m → Bool) :
    walshChar (freq (S,T)) (glue (x,y)) = walshChar S x * walshChar T y := by
  change (∏ i ∈ (S.disjSum T).map finSumFinEquiv.toEmbedding, pmOne (glue (x,y) i)) = _
  rw [prod_map,prod_disjSum]
  simp only [Equiv.coe_toEmbedding,glue_inl,glue_inr,walshChar]

private lemma freq_zero {n m : ℕ} :
    freq ((∅ : Finset (Fin n)),(∅ : Finset (Fin m))) = ∅ := by
  change ((∅ : Finset (Fin n)).disjSum (∅ : Finset (Fin m))).map finSumFinEquiv.toEmbedding = ∅
  simp

private def relabel {n m : ℕ} (e : Fin n → Fin m) (ts : List (List (Fin n × Bool))) :=
  ts.map (fun t => t.map fun p => (e p.1,p.2))

private lemma relabel_eval {n m : ℕ} (e : Fin n → Fin m) (ts : List (List (Fin n × Bool)))
    (x : Fin m → Bool) :
    evalDNF (relabel e ts) x = evalDNF ts (x ∘ e) := by
  simp [evalDNF,evalTerm,relabel,List.any_map,List.all_map,Function.comp_def]

private lemma and_eval {n : ℕ} (a b : List (List (Fin n × Bool))) (x : Fin n → Bool) :
    evalDNF (a.flatMap fun t => b.map (t ++ ·)) x = (evalDNF a x && evalDNF b x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalDNF,List.any_eq_true,List.mem_flatMap,List.mem_map,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨t,ht,u,hu,rfl⟩,ok⟩
    simp only [evalTerm,List.all_append,Bool.and_eq_true] at ok
    exact ⟨⟨t,ht,ok.1⟩,u,hu,ok.2⟩
  · rintro ⟨⟨t,ht,atx⟩,u,hu,bux⟩
    refine ⟨t++u,⟨t,ht,u,hu,rfl⟩,?_⟩
    simp only [evalTerm,List.all_append,Bool.and_eq_true]
    exact ⟨atx,bux⟩

private lemma gate {n m : ℕ} (ts : List (List (Fin n × Bool))) (vs : List (List (Fin m × Bool)))
    (ht : 2 ≤ ts.length) (hv : 2 ≤ vs.length)
    (b : Bool) :
    ∃ us : List (List (Fin (n+m) × Bool)),
      2 ≤ us.length ∧ us.length ≤ ts.length * vs.length ∧
      ∀ x y, pmOne b * pmOne (evalDNF us (glue (x,y))) =
        (1+pmOne b*pmOne (evalDNF ts x)) * (1+pmOne b*pmOne (evalDNF vs y))/2 - 1 := by
  let l := relabel (fun i => (finSumFinEquiv (n := m)) (Sum.inl i)) ts
  let r := relabel (fun i => (finSumFinEquiv (m := n)) (Sum.inr i)) vs
  have ll : l.length = ts.length := by simp [l,relabel]
  have lr : r.length = vs.length := by simp [r,relabel]
  have hl (x : Fin n → Bool) (y : Fin m → Bool) : evalDNF l (glue (x,y)) = evalDNF ts x := by
    unfold l
    rw [relabel_eval]
    exact congrArg (evalDNF ts) (funext fun i => glue_inl x y i)
  have hr (x : Fin n → Bool) (y : Fin m → Bool) : evalDNF r (glue (x,y)) = evalDNF vs y := by
    unfold r
    rw [relabel_eval]
    exact congrArg (evalDNF vs) (funext fun i => glue_inr x y i)
  cases b
  · refine ⟨l++r,?_,?_,?_⟩
    · rw [List.length_append,ll,lr]; omega
    · rw [List.length_append,ll,lr]; nlinarith [Nat.mul_le_mul ht hv]
    intro x y
    have ev : evalDNF (l++r) (glue (x,y)) = (evalDNF ts x || evalDNF vs y) := by
      rw [← hl x y,← hr x y]
      exact List.any_append
    rw [ev]
    cases evalDNF ts x <;> cases evalDNF vs y <;> norm_num [pmOne]
  · let u := l.flatMap fun t => r.map (t ++ ·)
    have len : u.length = ts.length * vs.length := by
      simp [u,List.length_flatMap,lr,ll]
    refine ⟨u,by rw [len]; nlinarith,len.le,?_⟩
    intro x y
    unfold u
    rw [and_eval,hl,hr]
    cases evalDNF ts x <;> cases evalDNF vs y <;> norm_num [pmOne]

private lemma walsh_sum {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshChar S x = (2 : ℝ)^n * (if S = ∅ then 1 else 0) := by
  by_cases h : S = ∅
  · simp [h,walshChar]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
  let flip := fun x : Fin n → Bool => Function.update x i (!x i)
  have inv : Function.Involutive flip := by
    intro x
    simp [flip]
  have neg (x) : walshChar S (flip x) = -walshChar S x := by
    unfold walshChar
    rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (fun j => pmOne (x j)) hi]
    have same : (∏ j ∈ S.erase i, pmOne (flip x j)) =
        ∏ j ∈ S.erase i, pmOne (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [show flip x j = x j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
    have at_i : pmOne (flip x i) = -pmOne (x i) := by
      simp only [flip,Function.update_self]
      cases x i <;> norm_num [pmOne]
    rw [same,at_i,mul_neg]
  have eq := (Equiv.ofBijective flip inv.bijective).sum_comp (walshChar S)
  change ∑ x, walshChar S (flip x) = ∑ x, walshChar S x at eq
  simp only [neg,sum_neg_distrib] at eq
  rw [if_neg h,mul_zero]
  linarith

private lemma one_sum {n : ℕ} (f : (Fin n → Bool) → Bool) (s : ℝ)
    (S : Finset (Fin n)) :
    (∑ x, (1+s*pmOne (f x)) * walshChar S x) =
      (2 : ℝ)^n * ((if S = ∅ then 1 else 0) + s*fourierCoeff f S) := by
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,walsh_sum,OMA.S_mansour_conjecture.fourierCoeff]
  have hp : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp

private lemma tensor {n m : ℕ} (f : (Fin n → Bool) → Bool)
    (h : (Fin m → Bool) → Bool) (g : (Fin (n+m) → Bool) → Bool)
    (s : ℝ) (rule : ∀ x y, s * pmOne (g (glue (x,y))) =
      (1+s*pmOne (f x)) * (1+s*pmOne (h y))/2 - 1)
    (S : Finset (Fin n)) (T : Finset (Fin m)) :
    s * fourierCoeff g (freq (S,T)) =
      ((if S = ∅ then 1 else 0)+s*fourierCoeff f S) *
      ((if T = ∅ then 1 else 0)+s*fourierCoeff h T)/2 -
      (if S = ∅ then 1 else 0)*(if T = ∅ then 1 else 0) := by
  let k := fun (A : Finset (Fin n)) (x : Fin n → Bool) => (1+s*pmOne (f x))*walshChar A x
  let l := fun (A : Finset (Fin m)) (x : Fin m → Bool) => (1+s*pmOne (h x))*walshChar A x
  have eq : s * (∑ z, pmOne (g z) * walshChar (freq (S,T)) z) =
      (∑ x, k S x) * (∑ y, l T y) / 2 -
      (∑ x, walshChar S x) * (∑ y, walshChar T y) := by
    rw [← glue.sum_comp (fun z => pmOne (g z) * walshChar (freq (S,T)) z),
      Fintype.sum_prod_type, Fintype.sum_mul_sum, Fintype.sum_mul_sum,
      Finset.sum_div, ← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc,rule,split]
    unfold k l
    ring
  unfold k l at eq
  rw [one_sum,one_sum,walsh_sum,walsh_sum] at eq
  rw [OMA.S_mansour_conjecture.fourierCoeff,← mul_div_assoc,eq,pow_add]
  field_simp

private lemma cap {ι : Type} [DecidableEq ι] (o : ι) (D : Finset ι) (ho : o ∈ D)
    (s : ℝ) (hs : s^2 = 1) (f : ι → ℝ) (r : ℝ) (bound : ∑ i ∈ D, f i ^ 2 ≤ f o ^ 2 + r) :
    ∑ i ∈ D, ((if i = o then 1 else 0)+s*f i)^2 ≤ (1+s*f o)^2 + r := by
  have one (i : ι) :
      ((if i = o then 1 else 0)+s*f i)^2 =
        f i^2 + (if i = o then (1+s*f o)^2 - f o^2 else 0) := by
    by_cases h : i = o
    · subst i; simp
    simp [h,mul_pow,hs]
  simp only [one,sum_add_distrib]
  have eq : ∑ i ∈ D, (if i = o then (1+s*f o)^2 - f o^2 else 0) =
      (1+s*f o)^2 - f o^2 := by simp [ho]
  rw [eq]
  linarith only [bound]

private lemma rectangle {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (o : ι) (p : κ) (D : Finset ι) (E : Finset κ) (ho : o ∈ D) (hp : p ∈ E)
    (s : ℝ) (hs : s^2 = 1) (f : ι → ℝ) (h : κ → ℝ) (g : ι × κ → ℝ)
    (id : ∀ i j, s*g (i,j) =
      ((if i = o then 1 else 0)+s*f i)*((if j = p then 1 else 0)+s*h j)/2 -
      (if i = o then 1 else 0)*(if j = p then 1 else 0))
    (r t : ℝ) (hr : 0 ≤ r)
    (bd : ∑ i ∈ D, f i ^ 2 ≤ f o ^ 2 + r) (be : ∑ j ∈ E, h j ^ 2 ≤ h p ^ 2 + t) :
    ∑ z ∈ D ×ˢ E, g z ^ 2 ≤ g (o,p)^2 + r*(1+s*h p)^2/4 + t*(1+s*f o)^2/4 + r*t/4 := by
  let k := fun i => (if i = o then (1:ℝ) else 0)+s*f i
  let l := fun j => (if j = p then (1:ℝ) else 0)+s*h j
  let extra := g (o,p)^2 - (1+s*f o)^2*(1+s*h p)^2/4
  have g2 (z : ι × κ) : g z ^ 2 =
      k z.1 ^ 2 * l z.2 ^ 2/4 + (if z = (o,p) then extra else 0) := by
    rcases z with ⟨i,j⟩
    by_cases both : (i,j) = (o,p)
    · rw [both, if_pos rfl]
      simp [extra,k,l]
    rw [if_neg both,add_zero]
    have sqop : g (i,j)^2 = (s*g (i,j))^2 := by rw [mul_pow,hs,one_mul]
    rw [sqop, id i j]
    change (k i*l j/2 - (if i = o then 1 else 0)*(if j = p then 1 else 0))^2 = _
    have zero : (if i = o then (1:ℝ) else 0)*(if j = p then 1 else 0) = 0 := by
      by_cases hi : i = o
      · have hj : j ≠ p := fun hj => both (Prod.ext hi hj)
        rw [if_neg hj,mul_zero]
      rw [if_neg hi,zero_mul]
    rw [zero,sub_zero]
    ring
  have cross : ∑ z ∈ D ×ˢ E, k z.1 ^ 2 * l z.2 ^ 2 =
      (∑ i ∈ D, k i ^ 2)*(∑ j ∈ E, l j ^ 2) := by rw [sum_product,sum_mul_sum]
  have prod : (∑ i ∈ D, k i ^ 2)*(∑ j ∈ E, l j ^ 2) ≤
      ((1+s*f o)^2+r)*((1+s*h p)^2+t) :=
    mul_le_mul (cap o D ho s hs f r bd) (cap p E hp s hs h t be)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have mem : (o,p) ∈ D ×ˢ E := mem_product.mpr ⟨ho,hp⟩
  conv_lhs => simp only [g2, sum_add_distrib, ← Finset.sum_div,cross,Finset.sum_ite_eq',if_pos mem]
  unfold extra
  linarith only [prod]

private lemma combine : OMA.R_mansour_conjecture_R2_H2_R1.H1 := by
  intro n m u v hu hv s hs
  obtain ⟨b,hb⟩ : ∃ b : Bool, pmOne b = s := by
    rcases hs with a|a
    · exact ⟨false,by simp [pmOne,a]⟩
    exact ⟨true,by simp [pmOne,a]⟩
  have one : s^2 = 1 := by rcases hs with a|a <;> norm_num [a]
  obtain ⟨w,lo,hi,ev⟩ := gate u v hu hv b
  rw [hb] at ev
  let f := OMA.S_mansour_conjecture.fourierCoeff (evalDNF u)
  let h := OMA.S_mansour_conjecture.fourierCoeff (evalDNF v)
  let g := OMA.S_mansour_conjecture.fourierCoeff (evalDNF w)
  have heq := tensor (evalDNF u) (evalDNF v) (evalDNF w) s ev
  refine ⟨n+m,w,lo,hi,?_,?_⟩
  · have eq : s*g ∅ = (1+s*f ∅)*(1+s*h ∅)/2 - 1 := by
      simpa [freq_zero,f,g,h] using heq ∅ ∅
    change g ∅ = s*((1+s*f ∅)*(1+s*h ∅)/2-1)
    rw [← eq,← mul_assoc,← sq,one,one_mul]
  intro L r t hr _ bd be F hF
  let A := F.map (freq (n := n) (m := m)).symm.toEmbedding
  let D := insert (∅ : Finset (Fin n)) (A.image Prod.fst)
  let E := insert (∅ : Finset (Fin m)) (A.image Prod.snd)
  have sz : A.card ≤ L := (card_map _).le.trans hF
  have dsz : D.card ≤ L+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans sz) 1)
  have esz : E.card ≤ L+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans sz) 1)
  have sub : A ⊆ D ×ˢ E := by
    intro z hz
    exact mem_product.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hz),
      mem_insert_of_mem (mem_image_of_mem _ hz)⟩
  have upper := rectangle ∅ ∅ D E (mem_insert_self _ _) (mem_insert_self _ _) s one
    f h (fun p => g (freq p)) heq r t hr (bd D dsz) (be E esz)
  rw [freq_zero] at upper
  calc
    _ = ∑ p ∈ A, g (freq p) ^ 2 := by simp [A,Finset.sum_map,g]
    _ ≤ ∑ p ∈ D ×ˢ E, g (freq p)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ ≤ _ := upper

end OMA.MansourCross

theorem OMA.solution : OMA.R_mansour_conjecture_R2_H2_R1.H1 :=
  OMA.MansourCross.combine
