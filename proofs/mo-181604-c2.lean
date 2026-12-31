import OMAStatements.S_mo_181604_c2

namespace OMA.S_mo_181604_c2

variable {n C : ℕ} (N : Fin n → Finset (Fin n))

private theorem genuine (t : ℕ) (u : Fin n) (e : Fin n × Fin n)
    (h : e ∈ broadcast N t u) : e.2 ∈ N e.1 := by
  induction t generalizing u with
  | zero =>
    rw [broadcast] at h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    exact hv
  | succ t ih =>
    rw [broadcast] at h
    rcases Finset.mem_union.mp h with old | msg
    · exact ih u old
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp msg
    exact ih v hv

private theorem own (t : ℕ) (u v : Fin n) (h : v ∈ N u) :
    (u,v) ∈ broadcast N t u := by
  induction t with
  | zero => rw [broadcast]; exact Finset.mem_image.mpr ⟨v,h,rfl⟩
  | succ t ih => rw [broadcast]; exact Finset.mem_union_left _ ih

-- 固定一条记录，跟踪已收到它的节点。一次没有增长就永远不会增长。
private def recipients (e : Fin n × Fin n) (t : ℕ) :=
  Finset.univ.filter (fun u => e ∈ broadcast N t u)

private theorem received (e : Fin n × Fin n) (t : ℕ) (u : Fin n) :
    u ∈ recipients N e t ↔ e ∈ broadcast N t u := by
  simp [recipients]

private theorem stable (e : Fin n × Fin n) :
    recipients N e n = recipients N e (n+1) := by
  let R := recipients N e
  have step (t : ℕ) (u : Fin n) :
      u ∈ R (t+1) ↔ u ∈ R t ∨ ∃ v ∈ N u, v ∈ R t := by
    simp only [R, received, broadcast, Finset.mem_union, Finset.mem_biUnion]
  have persist (t : ℕ) (h : R t = R (t+1)) : R (t+1) = R (t+2) := by
    ext u
    rw [step (t+1), ← h, ← step t, ← h]
  change R n = R (n+1)
  by_contra bad
  have strict (t : ℕ) (ht : t ≤ n) : R t ⊂ R (t+1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => (step t u).mpr (.inl hu), ?_⟩
    intro he
    apply bad
    have later (m : ℕ) (hm : t ≤ m) : R m = R (m+1) := by
      induction hm with
      | refl => exact he
      | step _ ih => exact persist _ ih
    exact later n ht
  have growth (t : ℕ) (ht : t ≤ n+1) : t ≤ (R t).card := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Finset.card_lt_card (strict t (by omega))))
  have bound : (R (n+1)).card ≤ n := by
    simpa using Finset.card_le_univ (R (n+1))
  exact Nat.not_succ_le_self n ((growth _ le_rfl).trans bound)

private theorem includeNeighbor (u v : Fin n) (h : v ∈ N u) :
    broadcast N n v ⊆ broadcast N n u := by
  intro e he
  rw [← received, stable, received, broadcast]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,h,he⟩)

private def gap (c : Fin n → Fin C) (e : Fin n × Fin n) : WithTop ℕ :=
  ↑(Nat.dist (c e.1).val (c e.2).val)

private def score (s : Records n) (c : Fin n → Fin C) := s.inf (gap c)

-- 按固定顺序扫描所有着色，平分时保留先出现的候选。
private def scan (s : Records n) (a : Fin n → Fin C) :
    List (Fin n → Fin C) → (Fin n → Fin C)
  | [] => a
  | b :: bs => scan s (if score s a < score s b then b else a) bs

private theorem dominates (s : Records n) (a c : Fin n → Fin C)
    (l : List (Fin n → Fin C)) (h : c = a ∨ c ∈ l) :
    score s c ≤ score s (scan s a l) := by
  induction l generalizing a c with
  | nil =>
    simp only [List.not_mem_nil, or_false] at h
    subst c
    exact le_rfl
  | cons b bs ih =>
    rw [scan]
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | ht
    · refine le_trans ?_ (ih _ _ (.inl rfl))
      split
      · exact le_of_lt (by assumption)
      · exact le_rfl
    · refine le_trans ?_ (ih _ _ (.inl rfl))
      split
      · exact le_rfl
      · exact le_of_not_gt (by assumption)
    · exact ih _ _ (.inr ht)

private def chooseColors (hC : 0 < C) (s : Records n) : Fin n → Fin C :=
  scan s (fun _ => ⟨0,hC⟩) ((List.finRange (C^n)).map finFunctionFinEquiv.symm)

private theorem optimal (hC : 0 < C) (s : Records n) (c : Fin n → Fin C) :
    score s c ≤ score s (chooseColors hC s) := by
  apply dominates
  exact .inr (List.mem_map.mpr ⟨finFunctionFinEquiv c, List.mem_finRange _,
    finFunctionFinEquiv.symm_apply_apply c⟩)

end OMA.S_mo_181604_c2

open OMA.S_mo_181604_c2

theorem OMA.solution : type_of% @OMA.S_mo_181604_c2.main := by
  intro n C hC
  refine ⟨fun u s => chooseColors hC s u, ?_⟩
  intro N symm _ c k hc u v huv
  have same : broadcast N n v = broadcast N n u :=
    Finset.Subset.antisymm (includeNeighbor N u v huv)
      (includeNeighbor N v u ((symm u v).mp huv))
  dsimp only
  rw [same]
  have feasible : (k : WithTop ℕ) ≤ score (broadcast N n u) c := by
    apply Finset.le_inf
    intro e he
    exact WithTop.coe_le_coe.mpr (hc _ _ (genuine N n u e he))
  have lower := feasible.trans (optimal hC _ c)
  exact WithTop.coe_le_coe.mp (lower.trans (Finset.inf_le (own N n u v huv)))
