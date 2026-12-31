import OMAStatements.S_oeis_a053510_c2

open Set
open OMA.S_oeis_a053510_c2

namespace OMA.S_oeis_a053510_c2

open Complex (exp I)

private noncomputable abbrev algMat := AlgebraicIndependent.matroid ℚ ℂ

private lemma mem_acl {s : Set ℂ} {x : ℂ} :
    x ∈ acl s ↔ IsAlgebraic (IntermediateField.adjoin ℚ s) x := by
  rw [acl, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

private lemma acl_eq (s : Set ℂ) : (acl s : Set ℂ) = algMat.closure s := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  ext x
  exact mem_acl.trans (IntermediateField.isAlgebraic_adjoin_iff.trans
    (Subalgebra.mem_algebraicClosure _ _).symm)

private lemma sub_acl (s : Set ℂ) : s ⊆ acl s := by
  rw [acl_eq]
  exact algMat.subset_closure s (subset_univ _)

private lemma acl_trans {s t : Set ℂ} (h : s ⊆ acl t) : acl s ≤ acl t := by
  change (acl s : Set ℂ) ⊆ acl t
  rw [acl_eq, acl_eq]
  rw [acl_eq] at h
  exact Matroid.closure_subset_closure_of_subset_closure h

private lemma finite_acl {s t : Set ℂ} (ht : t.Finite) (h : t ⊆ acl s) :
    ∃ u ⊆ s, u.Finite ∧ t ⊆ acl u := by
  rw [acl_eq] at h
  obtain ⟨u, hu, hf, -, ht'⟩ :=
    Matroid.exists_subset_finite_closure_of_subset_closure ht h
  exact ⟨u, hu, hf, by rwa [acl_eq]⟩

private lemma root_mem {s : Set ℂ} {x : ℂ} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ acl s) : x ∈ acl s :=
  mem_acl.mpr (IsAlgebraic.of_pow hn (mem_acl.mp h))

private lemma I_mem (s : Set ℂ) : Complex.I ∈ acl s := by
  apply root_mem (n := 2) (by decide)
  rw [Complex.I_sq]
  exact neg_mem (one_mem _)

/- 有理线性组合的指数在原来各指数所生成的域上代数。 -/
private lemma exp_span {s t : Set ℂ} (h : exp '' s ⊆ acl t)
    {x : ℂ} (hx : x ∈ Submodule.span ℚ s) : exp x ∈ acl t := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h (mem_image_of_mem _ hy)
  | zero => rw [Complex.exp_zero]; exact one_mem _
  | add y z _ _ hy hz => rw [Complex.exp_add]; exact mul_mem hy hz
  | smul q y _ hy =>
    apply root_mem q.den_pos
    have hq : (q.den : ℂ) * (q : ℂ) = q.num := by
      exact_mod_cast q.den_mul_eq_num
    rw [← Complex.exp_nat_mul, Rat.smul_def, ← mul_assoc, hq, Complex.exp_int_mul]
    exact zpow_mem hy _

/- 若 s 及其指数都在至多 |s| 个生成元的代数闭包内，则再添加一个
   线性独立且指数在此闭包内的数，Schanuel 猜想迫使该数落在闭包外。 -/
private lemma increase (sc : Schanuel) {s t : Set ℂ} {x : ℂ}
    (hf : s.Finite) (hi : LinearIndepOn ℚ id s) (hx : x ∉ Submodule.span ℚ s)
    (hc : t.encard ≤ s.encard) (hs : s ⊆ acl t) (he : exp '' s ⊆ acl t)
    (hex : exp x ∈ acl t) : x ∉ acl t := by
  intro h
  have hsub : insert x s ∪ exp '' (insert x s) ⊆ algMat.closure t := by
    rw [← acl_eq, image_insert_eq]
    exact union_subset (insert_subset h hs) (insert_subset hex he)
  have hlt := hf.encard_lt_encard (ssubset_insert (a := x)
    (fun hxs => hx (Submodule.subset_span hxs)))
  apply hlt.not_ge
  calc
    (insert x s).encard ≤ algMat.eRk (insert x s ∪ exp '' (insert x s)) :=
      sc _ (hf.insert _) (hi.id_insert hx)
    _ ≤ algMat.eRk (algMat.closure t) := algMat.eRk_mono hsub
    _ = algMat.eRk t := algMat.eRk_closure_eq t
    _ ≤ t.encard := algMat.eRk_le_encard t
    _ ≤ s.encard := hc

private def Good (b : Set ℂ) : Prop :=
  b.Finite ∧ LinearIndepOn ℚ id b ∧ ((Real.pi : ℂ) * I) ∉ Submodule.span ℚ b ∧ b ⊆ acl (exp '' b)

private lemma exp_W_mem (t : Set ℂ) : exp ((Real.pi : ℂ) * I) ∈ acl t := by
  rw [Complex.exp_pi_mul_I]
  exact neg_mem (one_mem _)

private lemma W_out (sc : Schanuel) {b : Set ℂ} (h : Good b) : ((Real.pi : ℂ) * I) ∉ acl (exp '' b) :=
  increase sc h.1 h.2.1 h.2.2.1 (encard_image_le exp b) h.2.2.2
    (sub_acl _) (exp_W_mem _)

private lemma pi_out (sc : Schanuel) {b : Set ℂ} (h : Good b) : (Real.pi : ℂ) ∉ acl (exp '' b) :=
  fun hp => W_out sc h (mul_mem hp (I_mem _))

private lemma log_out (sc : Schanuel) {b : Set ℂ} (h : Good b) :
    (Real.log Real.pi : ℂ) ∉ acl (insert (Real.pi : ℂ) (exp '' b)) := by
  have he : exp (Real.log Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  have hw : exp '' (insert ((Real.pi : ℂ) * I) b) ⊆ acl (exp '' b) := by
    rw [image_insert_eq]
    exact insert_subset (exp_W_mem _) (sub_acl _)
  have hl : (Real.log Real.pi : ℂ) ∉ Submodule.span ℚ (insert ((Real.pi : ℂ) * I) b) := by
    intro hl
    exact pi_out sc h (he ▸ exp_span hw hl)
  have hm : acl (exp '' b) ≤ acl (insert (Real.pi : ℂ) (exp '' b)) :=
    acl_trans ((subset_insert _ _).trans (sub_acl _))
  have hp : (Real.pi : ℂ) ∈ acl (insert (Real.pi : ℂ) (exp '' b)) := sub_acl _ (mem_insert _ _)
  apply increase sc (h.1.insert ((Real.pi : ℂ) * I)) (h.2.1.id_insert h.2.2.1) hl
  · rw [encard_insert_of_notMem (show ((Real.pi : ℂ) * I) ∉ b from fun hw' =>
      h.2.2.1 (Submodule.subset_span hw'))]
    exact (encard_insert_le _ _).trans (add_le_add_left (encard_image_le exp b) _)
  · exact insert_subset (mul_mem hp (I_mem _)) (fun _ hy => hm (h.2.2.2 hy))
  · exact fun _ hy => hm (hw hy)
  · rwa [he]

private lemma stage_mono : Monotone stage := by
  refine monotone_nat_of_le_succ fun n x hx => ?_
  rw [stage]
  exact sub_acl _ (Or.inl hx)

/- 从下一层的一组有限生成元中，收集上一层用到的元素和指数的自变量。 -/
private lemma collect_args {s u : Set ℂ} (hf : u.Finite) (hu : u ⊆ s ∪ exp '' s) :
    ∃ a ⊆ s, a.Finite ∧ u ⊆ a ∪ exp '' a := by
  obtain ⟨v, hv, hvf, he⟩ := (hf.inter_of_left (exp '' s)).exists_subset_finite_image_eq
    (show u ∩ exp '' s ⊆ exp '' s from inter_subset_right)
  refine ⟨(u ∩ s) ∪ v, union_subset inter_subset_right hv, (hf.inter_of_left _).union hvf, ?_⟩
  intro x hx
  rcases hu hx with h | h
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · have hxv : x ∈ exp '' v := by rw [he]; exact ⟨hx, h⟩
    exact Or.inr (image_mono subset_union_right hxv)

/- 对有限集取有理线性基，指数所生成的代数闭包不变。 -/
private lemma reduce_basis {a : Set ℂ} (ha : a.Finite) :
    ∃ b ⊆ a, b.Finite ∧ LinearIndepOn ℚ id b ∧ acl (exp '' a) ≤ acl (exp '' b) := by
  obtain ⟨b, hb, -, hsp, hi⟩ :=
    exists_linearIndepOn_id_extension (linearIndependent_empty ℚ ℂ) (empty_subset a)
  refine ⟨b, hb, ha.subset hb, hi, acl_trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact exp_span (sub_acl _) (hsp hx)

/- 同时证明每层的有限集可由一组指数控制，并保持 iπ 在基的线性张成之外。 -/
private lemma stage_support (sc : Schanuel) (n : ℕ) :
    ∀ t : Set ℂ, t.Finite → t ⊆ stage n →
      ∃ b ⊆ (stage n : Set ℂ), Good b ∧ t ⊆ acl (exp '' b) := by
  induction n with
  | zero =>
    intro t _ ht
    refine ⟨∅, empty_subset _, ⟨finite_empty, linearIndependent_empty ℚ ℂ, ?_, empty_subset _⟩, ?_⟩
    · rw [Submodule.span_empty, Submodule.mem_bot]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    · rw [image_empty]
      rwa [stage] at ht
  | succ n ih =>
    have hw : (Real.pi : ℂ) * I ∉ stage n := by
      intro hx
      obtain ⟨b, -, hb, ht⟩ := ih _ (finite_singleton _) (singleton_subset_iff.mpr hx)
      exact W_out sc hb (ht (mem_singleton _))
    intro t htf ht
    rw [stage] at ht
    obtain ⟨u, hu, huf, htu⟩ := finite_acl htf ht
    obtain ⟨a, ha, haf, hua⟩ := collect_args huf hu
    obtain ⟨c, hc, hcg, hac⟩ := ih a haf ha
    obtain ⟨b, hb, hbf, hbi, hcl⟩ := reduce_basis (haf.union hcg.1)
    have hbn : b ⊆ (stage n : Set ℂ) := hb.trans (union_subset ha hc)
    have hbw : (Real.pi : ℂ) * I ∉ Submodule.span ℚ b := by
      have hsp : Submodule.span ℚ b ≤ (stage n).toSubalgebra.toSubmodule :=
        Submodule.span_le.mpr hbn
      exact fun h => hw (hsp h)
    have hcb : acl (exp '' c) ≤ acl (exp '' b) :=
      le_trans (acl_trans ((image_mono subset_union_right).trans (sub_acl _))) hcl
    have hab : a ⊆ acl (exp '' b) := fun _ hx => hcb (hac hx)
    have hbb : b ⊆ acl (exp '' b) :=
      hb.trans (union_subset hab (fun _ hx => hcb (hcg.2.2.2 hx)))
    have heb : exp '' a ⊆ acl (exp '' b) :=
      fun _ hx => hcl (sub_acl _ (image_mono subset_union_left hx))
    have hub := acl_trans (hua.trans (union_subset hab heb))
    exact ⟨b, fun _ hx => stage_mono (Nat.le_succ n) (hbn hx),
      ⟨hbf, hbi, hbw, hbb⟩, fun _ hx => hub (htu hx)⟩

private lemma field_support (sc : Schanuel) {t : Set ℂ} (hf : t.Finite) (ht : t ⊆ E) :
    ∃ b : Set ℂ, Good b ∧ t ⊆ acl (exp '' b) := by
  have he : (E : Set ℂ) = ⋃ n, (stage n : Set ℂ) :=
    IntermediateField.coe_iSup_of_directed stage_mono.directed_le
  rw [he] at ht
  obtain ⟨s, hs, hsub⟩ := finite_subset_iUnion hf ht
  obtain ⟨n, hn⟩ := hs.bddAbove
  have htn : t ⊆ stage n :=
    hsub.trans (iUnion₂_subset fun i hi => show (stage i : Set ℂ) ⊆ stage n from
      stage_mono (hn hi))
  obtain ⟨b, -, hb, ht'⟩ := stage_support sc n t hf htn
  exact ⟨b, hb, ht'⟩

/- 代数关系仅涉及 E 中有限多个系数，允许额外给定一组参数 u。 -/
private lemma outside (sc : Schanuel) (u : Set ℂ) {x : ℂ}
    (hout : ∀ b : Set ℂ, Good b → x ∉ acl (u ∪ exp '' b)) :
    x ∉ acl ((E : Set ℂ) ∪ u) := by
  intro hx
  obtain ⟨v, hv, hf, hvx⟩ :=
    finite_acl (finite_singleton x) (singleton_subset_iff.mpr hx)
  obtain ⟨b, hb, hsub⟩ := field_support sc (hf.inter_of_left (E : Set ℂ)) inter_subset_right
  have hle : acl (exp '' b) ≤ acl (u ∪ exp '' b) :=
    acl_trans (subset_union_right.trans (sub_acl _))
  have hvc : v ⊆ acl (u ∪ exp '' b) := by
    intro y hy
    rcases hv hy with h | h
    · exact hle (hsub ⟨hy, h⟩)
    · exact sub_acl _ (Or.inl h)
  exact hout b hb (acl_trans hvc (hvx (mem_singleton _)))

private lemma pi_trans (sc : Schanuel) : Transcendental E (Real.pi : ℂ) := by
  have h := outside sc ∅ (x := (Real.pi : ℂ)) (fun b hb => by
    rw [empty_union]
    exact pi_out sc hb)
  rw [union_empty, mem_acl, IntermediateField.adjoin_self] at h
  exact h

private lemma adjoin_params (K : IntermediateField ℚ ℂ) (u : Set ℂ) :
    (IntermediateField.adjoin K u).restrictScalars ℚ =
      IntermediateField.adjoin ℚ ((K : Set ℂ) ∪ u) := by
  have h := congrArg (fun F : IntermediateField ℚ ℂ =>
    (IntermediateField.adjoin F u).restrictScalars ℚ) (IntermediateField.adjoin_self ℚ K)
  exact h.symm.trans (IntermediateField.adjoin_adjoin_left ℚ (K : Set ℂ) u)

private lemma log_trans (sc : Schanuel) :
    Transcendental (Algebra.adjoin E {(Real.pi : ℂ)}) (Real.log Real.pi : ℂ) := by
  have h := outside sc {(Real.pi : ℂ)} (x := (Real.log Real.pi : ℂ)) (fun b hb => by
    rw [singleton_union]
    exact log_out sc hb)
  rw [mem_acl, ← adjoin_params] at h
  apply IntermediateField.transcendental_adjoin_iff.mp
  exact h

end OMA.S_oeis_a053510_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a053510_c2.main := by
  intro sc
  have hu : (univ : Set (Fin 2)) = insert 1 {0} := by
    ext i
    fin_cases i <;> simp
  rw [← AlgebraicIndepOn.univ, hu, AlgebraicIndepOn.insert_iff (by decide), image_singleton]
  refine ⟨?_, log_trans sc⟩
  unfold AlgebraicIndepOn
  rw [algebraicIndependent_singleton_iff (⟨0, rfl⟩ : ↥({0} : Set (Fin 2)))]
  exact pi_trans sc
