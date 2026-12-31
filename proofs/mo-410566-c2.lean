import OMAStatements.S_mo_410566_c2

namespace OMA.S_mo_410566_c2

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

private theorem scan (f : Vec K n → K) (v : Fin n → Vec K n) (l : List (Fin n)) :
    (pick f v l = 0 ∨ ∃ j, pick f v l = v j) ∧
    (f (pick f v l) = 0 → ∀ j ∈ l, f (v j) = 0) := by
  induction l with
  | nil => simp [pick]
  | cons j js ih =>
    by_cases h : f (v j) = 0
    · rw [pick, if_pos h]
      refine ⟨ih.1, fun hz k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h
      · exact ih.2 hz k hk
    · rw [pick, if_neg h]
      exact ⟨Or.inr ⟨j, rfl⟩, fun hz => (h hz).elim⟩

variable (A : Vec K n →ₗ[K] Vec K n)

private theorem clears (l : List (Fin n)) :
    ∀ j i, i ∈ l → A (sweep A l j) i = 0 := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    let v := sweep A ks
    let p := pick (fun x => A x k) v (List.finRange n)
    have hp := scan (fun x => A x k) v (List.finRange n)
    intro j i hi
    change A (v j - A (v j) k • ((A p k)⁻¹ • p)) i = 0
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases List.mem_cons.mp hi with rfl | hi
    · by_cases h : A p i = 0
      · rw [hp.2 h j (by simp), zero_mul, sub_zero]
      · rw [inv_mul_cancel₀ h, mul_one, sub_self]
    · have hpi : A p i = 0 := by
        rcases hp.1 with h | ⟨m, h⟩
        · change p = 0 at h
          simp [h]
        · change p = v m at h
          rw [h]
          exact ih m i hi
      have hv : A (v j) i = 0 := ih j i hi
      rw [hv, hpi, mul_zero, mul_zero, sub_zero]

private theorem preserves (x : Vec K n) (hx : A x = 0) (l : List (Fin n)) :
    ∑ j, x j • sweep A l j = x := by
  induction l with
  | nil =>
    funext i
    simp [sweep, Finset.sum_apply, Pi.single_apply]
  | cons k ks ih =>
    let v := sweep A ks
    let p := pick (fun y => A y k) v (List.finRange n)
    let q := (A p k)⁻¹ • p
    let T : Vec K n →ₗ[K] Vec K n :=
      LinearMap.id - ((LinearMap.proj k).comp A).smulRight q
    change ∑ j, x j • T (v j) = x
    simp only [← map_smul, ← map_sum]
    change T (∑ j, x j • sweep A ks j) = x
    rw [ih]
    change x - A x k • q = x
    simp [hx]

end OMA.S_mo_410566_c2

open OMA.S_mo_410566_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_410566_c2.main := by
  intro K inst dec n A
  let v := sweep A (List.finRange n)
  let f : Vec K n → K := fun x => if x = 0 then 0 else 1
  let z := pick f v (List.finRange n)
  have hs := scan f v (List.finRange n)
  have hz : A z = 0 := by
    rcases hs.1 with h | ⟨j, h⟩
    · change z = 0 at h
      simp [h]
    · change z = v j at h
      rw [h]
      funext i
      exact clears A _ j i (by simp)
  refine ⟨hz, fun h => ⟨z, h, hz⟩, ?_⟩
  rintro ⟨x, hne, hx⟩ (h : z = 0)
  have hf : f z = 0 := by simp [h, f]
  have hv (j : Fin n) : v j = 0 := by
    have hj := hs.2 hf j (by simp)
    simpa [f] using hj
  have he : ∑ j, x j • v j = x := preserves A x hx _
  exact hne (by simpa [hv] using he.symm)
