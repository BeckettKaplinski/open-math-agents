import OMAReductions.R_mansour_conjecture_R2

-- Credit: @iKzN

/-!
For a sign s choose the event f=s. Its signed indicator 1+s*f
tensorizes, and AND or OR realizes the desired pair of events on
disjoint input blocks. Pulling frequencies back to a square of their
projections gives an exact identity there, and an inequality on the
given family. In particular no estimate on the total degree is needed.
-/

open OMA.S_mansour_conjecture Finset

namespace OMA.MansourCopies

private def glue {n : ℕ} : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin (n+n) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

private def freq {n : ℕ} :
    Finset (Fin n) × Finset (Fin n) ≃ Finset (Fin (n+n)) :=
  Finset.sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr

private lemma glue_inl {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    glue (x,y) (finSumFinEquiv (Sum.inl i)) = x i := by
  simp [glue]

private lemma glue_inr {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    glue (x,y) (finSumFinEquiv (Sum.inr i)) = y i := by
  change (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm (x,y)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl

private lemma split {n : ℕ} (S T : Finset (Fin n)) (x y : Fin n → Bool) :
    walshChar (freq (S,T)) (glue (x,y)) = walshChar S x * walshChar T y := by
  change (∏ i ∈ (S.disjSum T).map finSumFinEquiv.toEmbedding, pmOne (glue (x,y) i)) = _
  rw [prod_map,prod_disjSum]
  simp only [Equiv.coe_toEmbedding,glue_inl,glue_inr,walshChar]

private lemma freq_zero {n : ℕ} :
    freq ((∅ : Finset (Fin n)), ∅) = ∅ := by
  change ((∅ : Finset (Fin n)).disjSum (∅ : Finset (Fin n))).map finSumFinEquiv.toEmbedding = ∅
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

private lemma gate {n : ℕ} (ts : List (List (Fin n × Bool))) (ht : 2 ≤ ts.length)
    (b : Bool) :
    ∃ us : List (List (Fin (n+n) × Bool)),
      2 ≤ us.length ∧ us.length ≤ ts.length^2 ∧
      ∀ x y, pmOne b * pmOne (evalDNF us (glue (x,y))) =
        (1+pmOne b*pmOne (evalDNF ts x)) * (1+pmOne b*pmOne (evalDNF ts y))/2 - 1 := by
  let l := relabel (fun i => (finSumFinEquiv (n := n)) (Sum.inl i)) ts
  let r := relabel (fun i => (finSumFinEquiv (m := n)) (Sum.inr i)) ts
  have ll : l.length = ts.length := by simp [l,relabel]
  have lr : r.length = ts.length := by simp [r,relabel]
  have hl (x y : Fin n → Bool) : evalDNF l (glue (x,y)) = evalDNF ts x := by
    unfold l
    rw [relabel_eval]
    exact congrArg (evalDNF ts) (funext fun i => glue_inl x y i)
  have hr (x y : Fin n → Bool) : evalDNF r (glue (x,y)) = evalDNF ts y := by
    unfold r
    rw [relabel_eval]
    exact congrArg (evalDNF ts) (funext fun i => glue_inr x y i)
  cases b
  · refine ⟨l++r,?_,?_,?_⟩
    · rw [List.length_append,ll,lr]; omega
    · rw [List.length_append,ll,lr]; nlinarith
    intro x y
    have ev : evalDNF (l++r) (glue (x,y)) = (evalDNF ts x || evalDNF ts y) := by
      rw [← hl x y,← hr x y]
      exact List.any_append
    rw [ev]
    cases evalDNF ts x <;> cases evalDNF ts y <;> norm_num [pmOne]
  · let u := l.flatMap fun t => r.map (t ++ ·)
    have len : u.length = ts.length^2 := by
      simp [u,List.length_flatMap,lr,ll,sq]
    refine ⟨u,by rw [len]; nlinarith,len.le,?_⟩
    intro x y
    unfold u
    rw [and_eval,hl,hr]
    cases evalDNF ts x <;> cases evalDNF ts y <;> norm_num [pmOne]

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

private lemma tensor {n : ℕ} (f : (Fin n → Bool) → Bool) (g : (Fin (n+n) → Bool) → Bool)
    (s : ℝ) (rule : ∀ x y, s * pmOne (g (glue (x,y))) =
      (1+s*pmOne (f x)) * (1+s*pmOne (f y))/2 - 1)
    (S T : Finset (Fin n)) :
    s * fourierCoeff g (freq (S,T)) =
      ((if S = ∅ then 1 else 0)+s*fourierCoeff f S) *
      ((if T = ∅ then 1 else 0)+s*fourierCoeff f T)/2 -
      (if S = ∅ then 1 else 0)*(if T = ∅ then 1 else 0) := by
  let k := fun (A : Finset (Fin n)) (x : Fin n → Bool) => (1+s*pmOne (f x))*walshChar A x
  have eq : s * (∑ z, pmOne (g z) * walshChar (freq (S,T)) z) =
      (∑ x, k S x) * (∑ y, k T y) / 2 -
      (∑ x, walshChar S x) * (∑ y, walshChar T y) := by
    rw [← glue.sum_comp (fun z => pmOne (g z) * walshChar (freq (S,T)) z),
      Fintype.sum_prod_type, Fintype.sum_mul_sum, Fintype.sum_mul_sum,
      Finset.sum_div, ← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc,rule,split]
    unfold k
    ring
  unfold k at eq
  rw [one_sum,one_sum,walsh_sum,walsh_sum] at eq
  rw [OMA.S_mansour_conjecture.fourierCoeff,← mul_div_assoc,eq,pow_add]
  have hp : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp

/-- Compute the captured energy on a full square of frequencies. -/
private lemma square_mass {ι : Type} [DecidableEq ι] (o : ι) (D : Finset ι) (ho : o ∈ D)
    (s : ℝ) (hs : s^2 = 1) (f : ι → ℝ) (g : ι × ι → ℝ)
    (id : ∀ i j, s*g (i,j) =
      ((if i = o then 1 else 0)+s*f i)*((if j = o then 1 else 0)+s*f j)/2 -
      (if i = o then 1 else 0)*(if j = o then 1 else 0)) :
    let d := 1 - ∑ i ∈ D, f i ^ 2
    1 - ∑ p ∈ D ×ˢ D, g p ^ 2 = (1+s*f o)*d-d^2/4 := by
  let k := fun i => (if i = o then (1:ℝ) else 0)+s*f i
  have k2 (i : ι) :
      k i ^ 2 = f i ^ 2 + (if i = o then 1+2*s*f o else 0) := by
    by_cases h : i = o
    · subst i
      simp [k]
      rw [add_sq, mul_pow, hs]
      ring
    simp [k,h,mul_pow,hs]
  have sumk : ∑ i ∈ D, k i ^ 2 = (∑ i ∈ D, f i ^ 2) + (1+2*s*f o) := by
    simp only [k2,sum_add_distrib]
    simp [ho]
  have g2 (p : ι × ι) :
      g p ^ 2 = k p.1 ^ 2 * k p.2 ^ 2/4 +
        (if p = (o,o) then 1-(1+s*f o)^2 else 0) := by
    rcases p with ⟨i,j⟩
    have sqop : g (i,j)^2 = (s*g (i,j))^2 := by rw [mul_pow,hs,one_mul]
    rw [sqop, id i j]
    change (k i*k j/2 - (if i = o then 1 else 0)*(if j = o then 1 else 0))^2 = _
    by_cases hi : i = o <;> by_cases hj : j = o <;>
      simp [k,hi,hj] <;> ring
  dsimp only
  simp only [g2, sum_add_distrib, ← Finset.sum_div]
  have cross : ∑ p ∈ D ×ˢ D, k p.1 ^ 2 * k p.2 ^ 2 =
      (∑ i ∈ D, k i ^ 2)^2 := by rw [sum_product,sq,sum_mul_sum]
  rw [cross,sumk]
  have h : (o,o) ∈ D ×ˢ D := mem_product.mpr ⟨ho,ho⟩
  simp only [Finset.sum_ite_eq',if_pos h]
  ring

private lemma project {n : ℕ} (F : Finset (Finset (Fin (n+n))))
    (g : Finset (Fin (n+n)) → ℝ) :
    ∃ D : Finset (Finset (Fin n)), D.card ≤ 2*F.card+1 ∧ ∅ ∈ D ∧
      ∑ T ∈ F, g T ^ 2 ≤ ∑ p ∈ D ×ˢ D, g (freq p) ^ 2 := by
  let A := F.map freq.symm.toEmbedding
  let D := insert (∅ : Finset (Fin n)) (A.image Prod.fst ∪ A.image Prod.snd)
  have size : D.card ≤ 2*F.card+1 := by
    have la : (A.image Prod.fst).card ≤ A.card := card_image_le
    have ra : (A.image Prod.snd).card ≤ A.card := card_image_le
    have eq : A.card = F.card := card_map _
    have un := card_union_le (A.image Prod.fst) (A.image Prod.snd)
    unfold D
    apply (card_insert_le _ _).trans
    omega
  have sub : A ⊆ D ×ˢ D := by
    intro p hp
    exact mem_product.mpr
      ⟨mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hp)),
       mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hp))⟩
  refine ⟨D,size,mem_insert_self _ _,?_⟩
  calc
    _ = ∑ p ∈ A, g (freq p) ^ 2 := by
        simp [A,Finset.sum_map]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

private lemma copy_rule : OMA.R_mansour_conjecture_R2.H1 := by
  intro n ts ht
  let f := OMA.S_mansour_conjecture.fourierCoeff (evalDNF ts)
  let b := if 0 ≤ f ∅ then false else true
  let s := pmOne b
  have hs : s^2 = 1 := by unfold s; cases b <;> norm_num [pmOne]
  have ha : |s| = 1 := by unfold s; cases b <;> norm_num [pmOne]
  have hsign : s * f ∅ = |f ∅| := by
    by_cases h : 0 ≤ f ∅
    · simp [s,b,h,pmOne,abs_of_nonneg h]
    simp [s,b,h,pmOne,abs_of_neg (not_le.mp h)]
  obtain ⟨us,lo,hi,ev⟩ := gate ts ht b
  let g := OMA.S_mansour_conjecture.fourierCoeff (evalDNF us)
  have heq := tensor (evalDNF ts) (evalDNF us) s ev
  refine ⟨n+n,us,lo,hi,?_,?_⟩
  · have eq : s * g ∅ = (1 + |f ∅|)^2/2 - 1 := by
      rw [← hsign,sq]
      simpa [freq_zero,f,g] using heq ∅ ∅
    have := congrArg (fun z : ℝ => |z|) eq
    simpa only [abs_mul,ha,one_mul] using this
  intro F
  obtain ⟨D,len,contains,le⟩ := project F g
  refine ⟨D,len,?_⟩
  have mass := square_mass ∅ D contains s hs f (fun p => g (freq p)) heq
  rw [hsign] at mass
  exact mass.ge.trans (sub_le_sub_left le 1)

end OMA.MansourCopies

theorem OMA.solution : OMA.R_mansour_conjecture_R2.H1 :=
  OMA.MansourCopies.copy_rule
