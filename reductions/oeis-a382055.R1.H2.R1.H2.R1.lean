import OMAReductions.R_oeis_a382055_R1_H2_R1

-- Reduction oeis-a382055.R1.H2.R1.H2.R1 of step oeis-a382055.R1.H2.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A382055 (also the witnesses through 29)
-- For b = 2*k+3 = 4*R+1 one can search just the leading k digits H
-- and a root residue r modulo b-1. The prefix interval is short enough
-- to recover m uniquely, even though the lower block has k+1 digits.
-- The parity and divisibility tests on r also repair the last missing digit.
-- The one-digit argument is adapted from my 1 mod 8 reduction, PR 421991.
namespace OMA.R_oeis_a382055_R1_H2_R1_H2_R1
open OMA.S_oeis_a382055

lemma lift_residue {s r d : ℕ} (hd : 0 < d) :
    s + (r+d-s%d)%d ≡ r [MOD d] := by
  have add := ((Nat.mod_modEq s d).symm.add (Nat.mod_modEq (r+d-s%d) d))
  rw [Nat.add_sub_of_le (show s%d ≤ r+d by have := Nat.mod_lt s hd; omega)] at add
  exact add.trans Nat.add_modEq_right

/-- There is at most one root per prefix and residue. This also justifies
using the first residue hit even if the lower endpoint is a square. -/
lemma recover {b k H m r : ℕ} (hb : 5 ≤ b) (hk : 1 ≤ k)
    (len : (Nat.digits b H).length = k)
    (lo : H*b^(k+1) ≤ m*(m+1)) (hi : m*(m+1) < H*b^(k+1)+b^(k+1))
    (hr : m ≡ r [MOD b-1]) :
    let s := (H*b^(k+1)).sqrt
    m = s + (r+(b-1)-s%(b-1))%(b-1) := by
  let X := H*b^(k+1)
  let s := X.sqrt
  have hb' : 1 < b := by omega
  have hH : b^(k-1) ≤ H := (Nat.lt_digits_length_iff hb' H).mp (by omega)
  have big : b^k ≤ s := by
    apply Nat.le_sqrt.mpr
    calc
      b^k*b^k = b^(k-1)*b^(k+1) := by
        rw [← pow_add, ← pow_add, show k-1+(k+1) = k+k by omega]
      _ ≤ X := Nat.mul_le_mul_right _ hH
  have sm : s ≤ m := by
    have t : X < (m+1)*(m+1) := by dsimp [X]; nlinarith
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr t)
  have width : m < s+(b-1) := by
    have x : X < (s+1)*(s+1) := Nat.lt_succ_sqrt X
    have box : m*(m+1) < X+b*b^k := by rwa [Nat.mul_comm b, ← pow_succ]
    have step : X+b*b^k ≤ (s+(b-1))^2 := by
      nlinarith [Nat.mul_le_mul_left b big,
        Nat.mul_le_mul_right s (show b+2 ≤ 2*(b-1) by omega),
        show 1 ≤ (b-1)^2 by exact one_le_pow₀ (by omega)]
    by_contra! le
    nlinarith [Nat.pow_le_pow_left le 2]
  let z := (r+(b-1)-s%(b-1))%(b-1)
  have same : m-s ≡ z [MOD b-1] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl s)
    rw [Nat.add_sub_of_le sm]
    exact hr.trans (lift_residue (by omega)).symm
  have eq := same.eq_of_lt_of_lt (by omega) (Nat.mod_lt _ (by omega))
  change m = s + z
  omega

lemma residue_iff {b R r : ℕ} (form : b = 4*R+1) (odd : Odd R) :
    r*(r+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1] ↔
    (r%4=1 ∨ r%4=2) ∧ R ∣ r*(r+1) := by
  have cop : Nat.Coprime 4 R := (Nat.coprime_two_left.mpr odd).pow_left 2
  have rhs : (List.range' 1 (b-2)).sum = (b-2)*(2*R) := by
    have t := OMA.R_oeis_a382055_R1.sum_range'_two (b-2)
    have rp := odd.pos
    rw [show b-2+1 = 4*R by omega] at t
    nlinarith
  have digit : (List.range' 1 (b-2)).sum ≡ 2 [MOD 4] := by
    rw [rhs]
    have p : b-2 ≡ 3 [MOD 4] := by
      have := odd.pos
      change (b-2)%4=3%4
      omega
    have t : 2*R ≡ 2 [MOD 4] := by
      rw [Nat.odd_iff] at odd
      change (2*R)%4=2%4
      omega
    exact (p.mul t).trans (by decide)
  have dvd : (List.range' 1 (b-2)).sum ≡ 0 [MOD R] := by
    rw [rhs, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [show b-1 = 4*R by omega, ← Nat.modEq_and_modEq_iff_modEq_mul cop]
  have small : r*(r+1) ≡ 2 [MOD 4] ↔ r%4=1 ∨ r%4=2 := by
    change (r*(r+1))%4 = 2%4 ↔ _
    rw [Nat.mul_mod, Nat.add_mod r 1 4]
    have : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  constructor
  · rintro ⟨u,v⟩
    exact ⟨small.mp (u.trans digit), Nat.modEq_zero_iff_dvd.mp (v.trans dvd)⟩
  · rintro ⟨u,v⟩
    exact ⟨(small.mpr u).trans digit.symm, (Nat.modEq_zero_iff_dvd.mpr v).trans dvd.symm⟩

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


/-- Read both blocks of the digit string, padding on the high side of the
lower block if necessary. These padding zeros never help the count. -/
lemma blocks {b H W X t : ℕ} (hb : 1 < b) (pos : 0 < H)
    (hw : W < b^t) (eq : X = W + b^t*H) :
    ∃ z, (Nat.digits b W).length + z = t ∧
      Nat.digits b X = Nat.digits b W ++ List.replicate z 0 ++ Nat.digits b H := by
  have le : (Nat.digits b W).length ≤ t := (Nat.digits_length_le_iff hb W).mpr hw
  refine ⟨t-(Nat.digits b W).length, by omega, ?_⟩
  rw [Nat.digits_append_zeroes_append_digits hb pos, Nat.add_sub_of_le le, eq]

/-- The prefix and the residue recover every admissible root, with no
assumption on the distribution of the last digit. -/
lemma prefix_of_good {b k R m : ℕ} (hk : 1 ≤ k) (hb : b = 2*k+3)
    (form : b = 4*R+1) (odd : Odd R) (good : Good b m) :
    let X := m*(m+1)
    let H := X/b^(k+1)
    let r := m%(b-1)
    let s := (H*b^(k+1)).sqrt
    (Nat.digits b H).length = k ∧ (r%4=1 ∨ r%4=2) ∧ R ∣ r*(r+1) ∧
      m = s + (r+(b-1)-s%(b-1))%(b-1) := by
  let X := m*(m+1)
  let H := X/b^(k+1)
  let r := m%(b-1)
  have large : 5 ≤ b := by omega
  have len : (Nat.digits b X).length = b-2 := good.length_eq.trans (List.length_range' ..)
  have hb' : 1 < b := by omega
  have pos : 0 < H := Nat.div_pos ((Nat.lt_digits_length_iff hb' X).mp (by omega))
    (by positivity : 0 < b^(k+1))
  have small := Nat.mod_lt X (show 0 < b^(k+1) by positivity)
  have eq : X = X%b^(k+1)+b^(k+1)*H := (Nat.mod_add_div _ _).symm
  obtain ⟨z, hz, he⟩ := blocks hb' pos small eq
  rw [he, List.length_append, List.length_append, List.length_replicate] at len
  have hk' : (Nat.digits b H).length = k := by omega
  have rr : m ≡ r [MOD b-1] := (Nat.mod_modEq _ _).symm
  have res : r*(r+1) ≡ (List.range' 1 (b-2)).sum [MOD b-1] := by
    have hbase : b % (b-1) = 1 := by
      conv => lhs; lhs; rw [show b = (b-1)+1 by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [← good.sum_eq]
    exact (rr.mul (rr.add_right 1)).symm.trans (Nat.modEq_digits_sum _ _ hbase _)
  obtain ⟨u,v⟩ := (residue_iff form odd).mp res
  rw [Nat.mul_comm _ H] at eq
  have lower : H*b^(k+1) ≤ X := (Nat.le_add_left _ _).trans_eq eq.symm
  have upper : X < H*b^(k+1)+b^(k+1) := by
    calc X = X%b^(k+1)+H*b^(k+1) := eq
      _ < b^(k+1)+H*b^(k+1) := Nat.add_lt_add_right small _
      _ = _ := Nat.add_comm _ _
  exact ⟨hk',u,v,recover large hk hk' lower upper rr⟩

lemma certify {b k R H r : ℕ} (hk : 1 ≤ k) (hb : b = 2*k+3)
    (form : b = 4*R+1) (odd : Odd R)
    (hp : (Nat.digits b H).length = k)
    (par : r%4=1 ∨ r%4=2) (div : R ∣ r*(r+1)) :
    let X := H*b^(k+1)
    let s := X.sqrt
    let m := s+(r+(b-1)-s%(b-1))%(b-1)
    X ≤ m*(m+1) → m*(m+1) < X+b^(k+1) →
    b-3 ≤ ((Nat.digits b (m*(m+1)-X) ++ Nat.digits b H).toFinset ∩
      (List.range' 1 (b-2)).toFinset).card →
    ∃ m : ℕ, 1 ≤ m ∧ Good b m := by
  intro X s m lo hi count
  have large : 5 ≤ b := by omega
  have pos : 0 < H := Nat.pos_of_ne_zero (by rintro rfl; simp at hp; omega)
  have x0 : 0 < X := by unfold X; positivity
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega] at lo
    simp at lo
    omega
  have rr : m ≡ r [MOD b-1] := lift_residue (by omega)
  have eq : m*(m+1) = m*(m+1)-X+b^(k+1)*H := by
    rw [Nat.mul_comm _ H]
    exact (Nat.sub_add_cancel lo).symm
  obtain ⟨z,hz,he⟩ := blocks (by omega : 1 < b) pos
    (show m*(m+1)-X < b^(k+1) by omega) eq
  refine ⟨m,hm,one_missing (by omega) ?_ ?_ ?_⟩
  · rw [he,List.length_append,List.length_append,List.length_replicate,hp]
    omega
  · exact (rr.mul (rr.add_right 1)).trans ((residue_iff form odd).mpr ⟨par,div⟩)
  · apply count.trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a,c⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨?_,c⟩
    rw [he,List.mem_toFinset,List.mem_append,List.mem_append]
    rw [List.mem_toFinset,List.mem_append] at a
    tauto

/-- If the odd part R is a prime power, only four residues r are possible. -/
def H1 : Prop :=
  ∀ b : ℕ, 37 < b → b % 8 = 5 → IsPrimePow ((b-1)/4) →
    let k := (b-3)/2
    let R := (b-1)/4
    ∃ H r : ℕ, (Nat.digits b H).length = k ∧ r < b-1 ∧
      (r%4=1 ∨ r%4=2) ∧ (R ∣ r ∨ R ∣ r+1) ∧
      let X := H*b^(k+1)
      let s := X.sqrt
      let m := s+(r+(b-1)-s%(b-1))%(b-1)
      X ≤ m*(m+1) ∧ m*(m+1) < X+b^(k+1) ∧
      b-3 ≤ ((Nat.digits b (m*(m+1)-X) ++ Nat.digits b H).toFinset ∩
        (List.range' 1 (b-2)).toFinset).card

/-- For multiple prime factors the odd part can split across r and r+1. -/
def H2 : Prop :=
  ∀ b : ℕ, 37 < b → b % 8 = 5 → ¬ IsPrimePow ((b-1)/4) →
    let k := (b-3)/2
    let R := (b-1)/4
    ∃ H r : ℕ, (Nat.digits b H).length = k ∧ r < b-1 ∧
      (r%4=1 ∨ r%4=2) ∧ R ∣ r*(r+1) ∧
      let X := H*b^(k+1)
      let s := X.sqrt
      let m := s+(r+(b-1)-s%(b-1))%(b-1)
      X ≤ m*(m+1) ∧ m*(m+1) < X+b^(k+1) ∧
      b-3 ≤ ((Nat.digits b (m*(m+1)-X) ++ Nat.digits b H).toFinset ∩
        (List.range' 1 (b-2)).toFinset).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_oeis_a382055_R1_H2_R1.H2 := by
  intro h1 h2 b hb h8
  by_cases small : b ≤ 37
  · have cases : b = 5 ∨ b = 13 ∨ b = 21 ∨ b = 29 ∨ b = 37 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨431493, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨833996387274, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨10627079743009611713, by decide, by unfold Good; decide +kernel⟩
    · exact ⟨136231820 * 37^12 + 1138487850, by decide, by unfold Good; decide +kernel⟩

  let R := (b-1)/4
  let k := (b-3)/2
  have hk : 1 ≤ k := by unfold k; omega
  have len : b = 2*k+3 := by unfold k; omega
  have form : b = 4*R+1 := by unfold R; omega
  have odd : Odd R := Nat.odd_iff.mpr (by unfold R; omega)
  by_cases pow : IsPrimePow R
  · obtain ⟨H,r,hp,_,par,d,lo,hi,c⟩ := h1 b (by omega) h8 pow
    have co : Nat.Coprime r (r+1) := Nat.coprime_self_add_right.mpr (by simp)
    exact certify hk len form odd hp par ((co.isPrimePow_dvd_mul pow).mpr d) lo hi c
  · obtain ⟨H,r,hp,_,par,d,lo,hi,c⟩ := h2 b (by omega) h8 pow
    exact certify hk len form odd hp par d lo hi c

end OMA.R_oeis_a382055_R1_H2_R1_H2_R1
