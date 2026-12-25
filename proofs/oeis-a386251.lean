import OMAStatements.S_oeis_a386251

open OMA.S_oeis_a386251

variable {n p : ℕ}

def V (v : Fin 10 → ℤ) (t : ℤ) : Fin (10+p) → ℤ := Fin.append v fun _ => t

theorem E {v : Fin n → ℤ} (h : IsDiag v) : ∑ i, v i^2 = (segLen v : ℤ)^2 := by
  have ⟨L,h⟩ := h.2.1
  have : ∑ i, (v i).natAbs^2 = L^2 := by
    zify
    simpa
  simp [segLen, this, h, Nat.sqrt_eq']

theorem D (h : p = 39960) (v : Fin 10 → ℤ) (t : ℤ) (a : t = 1 ∨ t = -1) (b : ∀ i, v i ≠ 0) (c : ∑ i, v i^2 = 40) : IsDiag (V (p := p) v t) ∧ segLen (V (p := p) v t) = 200 := by
  have s : ∑ i, V (p := p) v t i^2 = 200^2 := by
    obtain rfl | rfl := a <;> simp [V, Fin.sum_univ_add, c, h]
  have k : IsDiag (V (p := p) v t) := by
    refine ⟨Fin.addCases (by simpa [V]) (by simp [V]; omega), ⟨200, s⟩, ?_⟩
    have i : Fin p := ⟨0, by omega⟩
    rw [← Finset.normalize_gcd, normalize_eq_one]
    refine isUnit_of_dvd_unit (Finset.gcd_dvd (Finset.mem_univ (Fin.natAdd 10 i))) ?_
    obtain rfl | rfl := a <;> simp [V]
  have := E k
  exact ⟨k, by zify; nlinarith⟩

theorem C {v w : Fin n → ℤ} : SegCongr v w → ∑ i, |w i|^3 = ∑ i, |v i|^3 := fun ⟨s,h⟩ => by
  simp only [h]
  exact Equiv.sum_comp s fun i => |v i|^3

-- a segment twice as long as the other two forces them to be equal
theorem T {v w z : Fin n → ℤ} (h : ∀ i, v i+w i+z i = 0) (a : IsDiag v) (b : IsDiag w) (c : IsDiag z) (k : ¬SegCongr v w) (x : 200 ≤ segLen v) (y : 200 ≤ segLen w) (m : segLen v+segLen w+segLen z ≤ 800) : segLen z < 400 := by
  by_contra! u
  have : ∑ i, (v i-w i)^2 = 2*∑ i, v i^2+2*∑ i, w i^2-∑ i, z i^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr! 1 with i
    rw [show z i = -(v i+w i) by linarith [h i]]
    ring
  refine k ⟨1, fun i => ?_⟩
  have t := Finset.single_le_sum (fun i _ => sq_nonneg (v i-w i)) (Finset.mem_univ i)
  rw [this, E a, E b, E c, show segLen v = 200 by omega, show segLen w = 200 by omega, show segLen z = 400 by omega] at t
  norm_num at t
  exact congrArg abs (show w i = v i by linarith)

set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386251.main) := by
  intro h
  obtain ⟨p,e⟩ : ∃ p, p = 39960 := ⟨_, rfl⟩
  have ⟨l,⟨_,A,B,S⟩,q,m⟩ := h (10+p) (by omega)
  obtain ⟨v,w,z,rfl⟩ := List.length_eq_three.1 q
  have a := D e ![1,1,1,1,1,1,1,2,2,5] (-1) (by simp) (by decide) (by decide)
  have b := D e ![-1,-1,1,2,3,3,3,1,1,-2] (-1) (by simp) (by decide) (by decide)
  have c := D e ![2,2,-4,-1,-2,-2,-2,-1,-1,-1] 1 (by simp) (by decide) (by decide)
  have d := D e ![-2,-2,2,-2,-2,-2,-2,-2,-2,-2] 1 (by simp) (by decide) (by decide)
  have m := m [_,_,_,_] ⟨by simp, by simpa using ⟨a.1,b.1,c.1,d.1⟩, by
    simp
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> intro h <;> have := C h <;> simp [V, Fin.sum_univ_add, Fin.sum_univ_succ] at this, by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [V]
    fin_cases i <;> rfl⟩
  simp [totalLen, a, b, c, d] at m A B
  have S i : v i+w i+z i = 0 := by simpa [add_assoc] using congrFun S i
  have k {v : Fin (10+p) → ℤ} (h : IsDiag v) : 200 ≤ segLen v := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => v i^2) 1 fun i _ => Int.one_le_abs (h.1 i) |> fun h => by nlinarith [sq_abs (v i)]
    simp [E h, e] at this
    by_contra! h
    nlinarith
  have x := k A.1
  have y := k A.2.1
  have u := k A.2.2
  have o := Finset.card_nsmul_le_sum Finset.univ (fun i => v i^2+w i^2+z i^2) 6 fun i _ => by
    obtain a | a := lt_or_gt_of_ne (A.1.1 i) <;> obtain b | b := lt_or_gt_of_ne (A.2.1.1 i) <;> obtain c | c := lt_or_gt_of_ne (A.2.2.1 i) <;> nlinarith [S i]
  simp [Finset.sum_add_distrib, E A.1, E A.2.1, E A.2.2, e] at o
  have := T S A.1 A.2.1 A.2.2 B.1.1 x y (by omega)
  have := T (fun i => by linarith [S i]) A.1 A.2.2 A.2.1 B.1.2 x u (by omega)
  have := T (fun i => by linarith [S i]) A.2.1 A.2.2 A.1 B.2 y u (by omega)
  zify at *
  nlinarith
