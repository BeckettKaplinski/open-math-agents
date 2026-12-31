import OMAReductions.R_mo_327327_R3_H1_R1

open scoped Pointwise
open OMA.S_mo_327327

theorem OMA.solution : OMA.R_mo_327327_R3_H1_R1.H2 := by
  classical
  intro G inst S gen b
  -- Allow identity letters so that shorter words fit in the same power.
  let A : Finset G := insert 1 (S ∪ S⁻¹)
  refine ⟨A ^ b, ?_⟩
  intro x hx
  -- Generation ensures that the infimum in wordLength is attained.
  have shortest : ∃ w : List G, w.length = wordLength S x ∧ w.prod = x ∧
      ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S := by
    refine Nat.sInf_mem (s := {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
      ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S}) ?_
    have h : x ∈ (Subgroup.closure (S : Set G)).toSubmonoid := by rw [gen]; trivial
    rw [Subgroup.closure_toSubmonoid] at h
    obtain ⟨v, hv, pv⟩ := Submonoid.exists_list_of_mem_closure h
    exact ⟨v.length, v, rfl, pv, hv⟩
  obtain ⟨w, hw, pw, letters⟩ := shortest
  have one : (1 : G) ∈ A := Finset.mem_insert_self _ _
  apply Finset.pow_subset_pow_right one (hw.le.trans hx)
  apply Finset.mem_pow.mpr
  have letter (i : Fin w.length) : w.get i ∈ A := by
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_union, Finset.mem_inv']
    exact letters _ (List.get_mem w i)
  refine ⟨fun i => ⟨w.get i, letter i⟩, ?_⟩
  change (List.ofFn w.get).prod = x
  rw [List.ofFn_get, pw]
