import OMAReductions.R_oeis_a382055_R1_H2_R1

-- Reduction oeis-a382055.R1.H2.R1.H1.R1 of step oeis-a382055.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

-- Source: https://oeis.org/A382055 (including the witnesses for 9 and 17)
-- Split the base-b product into three nearly equal blocks. The only
-- interaction across their boundaries is given by two nonnegative carries.
-- The search can start with both carries zero, as in bases 25, 33 and 41.
-- Allowing general carries leaves the method applicable to dense roots too.
-- Only b-3 distinct admissible digits are needed because of one_missing.

namespace OMA.R_oeis_a382055_R1_H2_R1_H1_R1

open OMA.S_oeis_a382055

lemma one_left {l : List ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, x ∈ l) (hl : l.length = s.card + 1) :
    ∃ a, (s.toList ++ [a]).Perm l := by
  obtain ⟨w, hw, h⟩ := s.nodup_toList.subperm (l₂ := l) (by
    intro x hx
    exact hs x (Finset.mem_toList.mp hx))
  obtain ⟨r, hr⟩ := h.exists_perm_append
  have hp := (hr.trans (hw.append_right r)).symm
  have he := hp.length_eq
  rw [List.length_append, Finset.length_toList, hl] at he
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  exact ⟨a, hp⟩

/-- With the right residue, one missing digit repairs itself. -/
lemma one_missing {b m : ℕ} (hb : 3 ≤ b)
    (hlen : (Nat.digits b (m * (m+1))).length = b-2)
    (hr : m * (m+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1])
    (hc : b-3 ≤ ((Nat.digits b (m * (m+1))).toFinset ∩
      (List.range' 1 (b-2)).toFinset).card) :
    Good b m := by
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨x, hx⟩ := one_left (s := s) (l := Nat.digits b (m * (m+1)))
    (fun _ ha => List.mem_toFinset.mp (Finset.mem_inter.mp (hs ha)).1) (by omega)
  obtain ⟨y, hy⟩ := one_left (s := s) (l := List.range' 1 (b-2))
    (fun _ ha => List.mem_toFinset.mp (Finset.mem_inter.mp (hs ha)).2)
    (by rw [List.length_range']; omega)
  have xb : x < b := Nat.digits_lt_base (by omega) (hx.mem_iff.mp (by simp))
  have yb : y ∈ List.range' 1 (b-2) := hy.mem_iff.mp (by simp)
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp yb
  have hbase : b % (b-1) = 1 := by
    conv => lhs; lhs; rw [show b = (b-1)+1 by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hm := (Nat.modEq_digits_sum (b-1) b hbase (m*(m+1))).symm.trans hr
  rw [← hx.sum_eq, ← hy.sum_eq, List.sum_append, List.sum_append,
    List.sum_singleton, List.sum_singleton] at hm
  have hxy : x ≡ y [MOD b-1] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hm
  have eq : x = y := by
    rcases Nat.eq_or_lt_of_le (show x ≤ b-1 by omega) with hx' | hx'
    · change x % (b-1) = y % (b-1) at hxy
      rw [hx', Nat.mod_self, Nat.mod_eq_of_lt (show y < b-1 by omega)] at hxy
      omega
    · exact hxy.eq_of_lt_of_lt hx' (by omega)
  rw [eq] at hx
  exact hx.symm.trans hy

/-- The three blocks may have carries. When both are zero, the outer
blocks depend on disjoint parameters and can be enumerated independently. -/
lemma blocks {b t u v l w a c : ℕ} (hb : 3 ≤ b) (hu : 0 < u)
    (hl : v * (v+1) = l + b^t * a)
    (hw : u * (2*v+1) + a = w + b^t * c)
    (hl' : (Nat.digits b l).length = t)
    (hw' : (Nat.digits b w).length = t)
    (hh : (Nat.digits b (u^2+c)).length + 2*t = b-2)
    (hr : (u+v)*(u+v+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1])
    (hc : b-3 ≤ ((Nat.digits b l ++ Nat.digits b w ++
      Nat.digits b (u^2+c)).toFinset ∩ (List.range' 1 (b-2)).toFinset).card) :
    ∃ m, 1 ≤ m ∧ Good b m := by
  have hb' : 0 < b := by omega
  let m := b^t * u + v
  have hx : m * (m+1) = l + b^t * (w + b^t * (u^2+c)) := by
    dsimp only [m]
    linear_combination hl + b^t * hw
  have hd : Nat.digits b (m * (m+1)) = Nat.digits b l ++ Nat.digits b w ++
      Nat.digits b (u^2+c) := by
    rw [hx, List.append_assoc, Nat.digits_append_digits hb' (n := w), hw',
      Nat.digits_append_digits hb', hl']
  have he : b ≡ 1 [MOD b-1] := by
    rw [show b = b-1+1 by omega]
    simp only [Nat.add_sub_cancel, Nat.add_modEq_left]
  have hm : m ≡ u+v [MOD b-1] := by
    simpa [m] using ((he.pow t).mul_right u).add_right v
  refine ⟨m, show 0 < m by unfold m; positivity, one_missing hb ?_ ?_ ?_⟩
  · rw [hd, List.length_append, List.length_append, hl', hw']
    omega
  · exact (hm.mul (hm.add_right 1)).trans hr
  · rwa [hd]

/-- The top block is one digit shorter. -/
def H1 : Prop :=
  ∀ b : ℕ, 41 < b → b % 8 = 1 → b % 3 = 1 →
    let t := (b-1)/3
    ∃ u v l w a c : ℕ, 0 < u ∧
      v * (v+1) = l + b^t * a ∧ u * (2*v+1) + a = w + b^t * c ∧
      (Nat.digits b l).length = t ∧ (Nat.digits b w).length = t ∧
      (Nat.digits b (u^2+c)).length + 1 = t ∧
      (u+v)*(u+v+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1] ∧
      b-3 ≤ ((Nat.digits b l ++ Nat.digits b w ++
        Nat.digits b (u^2+c)).toFinset ∩ (List.range' 1 (b-2)).toFinset).card

/-- The blocks have equal length. -/
def H2 : Prop :=
  ∀ b : ℕ, 41 < b → b % 8 = 1 → b % 3 = 2 →
    let t := (b-1)/3
    ∃ u v l w a c : ℕ, 0 < u ∧
      v * (v+1) = l + b^t * a ∧ u * (2*v+1) + a = w + b^t * c ∧
      (Nat.digits b l).length = t ∧ (Nat.digits b w).length = t ∧
      (Nat.digits b (u^2+c)).length = t ∧
      (u+v)*(u+v+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1] ∧
      b-3 ≤ ((Nat.digits b l ++ Nat.digits b w ++
        Nat.digits b (u^2+c)).toFinset ∩ (List.range' 1 (b-2)).toFinset).card

/-- The top block is one digit longer. -/
def H3 : Prop :=
  ∀ b : ℕ, 41 < b → b % 8 = 1 → b % 3 = 0 →
    let t := (b-1)/3
    ∃ u v l w a c : ℕ, 0 < u ∧
      v * (v+1) = l + b^t * a ∧ u * (2*v+1) + a = w + b^t * c ∧
      (Nat.digits b l).length = t ∧ (Nat.digits b w).length = t ∧
      (Nat.digits b (u^2+c)).length = t+1 ∧
      (u+v)*(u+v+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1] ∧
      b-3 ≤ ((Nat.digits b l ++ Nat.digits b w ++
        Nat.digits b (u^2+c)).toFinset ∩ (List.range' 1 (b-2)).toFinset).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a382055_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ b hb h8
  by_cases small : b ≤ 41
  · have cases : b = 9 ∨ b = 17 ∨ b = 25 ∨ b = 33 ∨ b = 41 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨924, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨436726936, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨25^8 * 33711 + 122268, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨33^10 * 43251250 + 16377085, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨41^13 * 6577383127 + 24596108612, by decide, by unfold Good; decide +kernel⟩
  have h : b % 3 = 1 ∨ b % 3 = 2 ∨ b % 3 = 0 := by omega
  rcases h with h | h | h
  · obtain ⟨u,v,l,w,a,c,hu,hl,hw,hl',hw',hh,hr,hc⟩ := h₁ b (by omega) h8 h
    exact blocks hb hu hl hw hl' hw' (by omega) hr hc
  · obtain ⟨u,v,l,w,a,c,hu,hl,hw,hl',hw',hh,hr,hc⟩ := h₂ b (by omega) h8 h
    exact blocks hb hu hl hw hl' hw' (by omega) hr hc
  · obtain ⟨u,v,l,w,a,c,hu,hl,hw,hl',hw',hh,hr,hc⟩ := h₃ b (by omega) h8 h
    exact blocks hb hu hl hw hl' hw' (by omega) hr hc

end OMA.R_oeis_a382055_R1_H2_R1_H1_R1
