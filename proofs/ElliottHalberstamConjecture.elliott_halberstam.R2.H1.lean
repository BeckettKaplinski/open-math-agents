import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R2

/-!
# Finite residue-class lifting bound

This module proves the H1 finite residue-class lifting bound for the
Elliott--Halberstam conjecture.
-/

-- Credit: @Qwert-ly
-- Reduction ElliottHalberstamConjecture.elliott_halberstam.R2 of Elliott–Halberstam conjecture
-- Credit: @bravehon8690

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

- [EH68] Elliott, Peter D. T. A. and Halberstam, Heini, *A conjecture in prime number
  theory*, Symposia Mathematica, Vol. IV (INDAM, Rome, 1968/69), 59–72.
- [FG89] Friedlander, John and Granville, Andrew, *Limitations to the equi-distribution of
  primes I*, Ann. of Math. (2) 129 (1989), no. 2, 363–382.
-/

open Finset ElliottHalberstamConjecture

-- Every fiber of a surjective group homomorphism has the same size.
private theorem eh_fiber_card {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →* H) (hf : Function.Surjective f) (a : H) :
    Fintype.card G = Fintype.card H * (univ.filter fun g => f g = a).card := by
  calc
    Fintype.card G = ∑ b : H, (univ.filter fun g => f g = b).card :=
      card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) fun _ _ => mem_univ _
    _ = (univ : Finset H).card * (univ.filter fun g => f g = a).card := by
      apply sum_const_nat
      intro b _
      let e : {g : G // f g = b} ≃ {g : G // f g = a} :=
        MonoidHom.fiberEquivOfSurjective hf b a
      rw [← Fintype.card_subtype (fun g => f g = b),
        ← Fintype.card_subtype (fun g => f g = a)]
      exact Fintype.card_congr e
    _ = _ := by rw [card_univ]

private noncomputable abbrev ehLifts (q p : ℕ) [NeZero (q * p)] (a : (ZMod q)ˣ) :
    Finset (ZMod (q * p))ˣ :=
  univ.filter fun b => ZMod.unitsMap (dvd_mul_right q p) b = a

-- The lifted classes are disjoint and miss at most the prime p.
private theorem eh_count (x q p : ℕ) [NeZero (q * p)] (hp : p.Prime) (a : (ZMod q)ˣ) :
    |(x.primeCountingMod q a : ℝ) -
      ∑ b ∈ ehLifts q p a, (x.primeCountingMod (q * p) b : ℝ)| ≤ 1 := by
  let F := ehLifts q p a
  let S := (range (x + 1)).filter fun r : ℕ => r.Prime ∧ (r : ZMod q) = (a : ZMod q)
  let T (b : (ZMod (q * p))ˣ) :=
    (range (x + 1)).filter fun r : ℕ =>
      r.Prime ∧ (r : ZMod (q * p)) = (b : ZMod (q * p))
  have proj (r : ℕ) (b : (ZMod (q * p))ˣ) (h : (r : ZMod (q * p)) = b.val) :
      (ZMod.unitsMap (dvd_mul_right q p) b).val = (r : ZMod q) := by
    change ZMod.castHom (dvd_mul_right q p) (ZMod q) b.val = _
    rw [← h, map_natCast]
  have hd : (F : Set (ZMod (q * p))ˣ).PairwiseDisjoint T := by
    intro b _ c _ hbc
    apply disjoint_left.mpr
    intro r hb hc
    exact hbc (Units.val_inj.mp
      ((mem_filter.mp hb).2.2.symm.trans (mem_filter.mp hc).2.2))
  have hlo : F.biUnion T ⊆ S := by
    intro r hr
    obtain ⟨b, hb, ht⟩ := mem_biUnion.mp hr
    obtain ⟨hx, hprime, he⟩ := mem_filter.mp ht
    have hba : ZMod.unitsMap (dvd_mul_right q p) b = a := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨hx, hprime, (proj r b he).symm.trans (Units.val_inj.mpr hba)⟩
  have hhi : S ⊆ insert p (F.biUnion T) := by
    intro r hr
    obtain ⟨hx, hprime, he⟩ := mem_filter.mp hr
    by_cases h : r = p
    · exact mem_insert.mpr (Or.inl h)
    have hq : r.Coprime q := by
      rw [← ZMod.isUnit_iff_coprime, he]
      exact a.isUnit
    have hu : IsUnit (r : ZMod (q * p)) :=
      (ZMod.isUnit_iff_coprime r (q * p)).mpr (hq.mul_right ((Nat.coprime_primes hprime hp).mpr h))
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨hu.unit, ?_, ?_⟩)
    · exact mem_filter.mpr
        ⟨mem_univ _, Units.val_inj.mp ((proj r hu.unit hu.unit_spec.symm).trans he)⟩
    · exact mem_filter.mpr ⟨hx, hprime, hu.unit_spec.symm⟩
  rw [← Nat.cast_sum]
  change |(S.card : ℝ) - ((∑ b ∈ F, (T b).card : ℕ) : ℝ)| ≤ 1
  have hl : ((F.biUnion T).card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hlo)
  rw [← card_biUnion hd, abs_of_nonneg (sub_nonneg.mpr hl)]
  have hu : (S.card : ℝ) ≤ (((F.biUnion T).card + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((card_le_card hhi).trans (card_insert_le _ _))
  rw [Nat.cast_add, Nat.cast_one] at hu
  exact sub_le_iff_le_add'.mpr hu

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R2.H1 := by
  intro x q p hq hp
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (q * p) := ⟨(Nat.mul_pos hq hp.pos).ne'⟩
  have bound (b : (ZMod (q * p))ˣ) :
      |(x.primeCountingMod (q * p) b : ℝ) - (x.primeCounting : ℝ) / (q * p).totient| ≤
        |E x (q * p)| := by
    apply le_trans _ (le_abs_self (E x (q * p)))
    unfold E
    exact le_ciSup (f := fun a : (ZMod (q * p))ˣ =>
      |(x.primeCountingMod (q * p) a : ℝ) - (x.primeCounting : ℝ) /
        ((q * p).totient : ℝ)|) (Set.finite_range _).bddAbove b
  conv_lhs => unfold E
  apply ciSup_le
  intro a
  let F := ehLifts q p a
  have hs := ZMod.unitsMap_surjective (dvd_mul_right q p)
  have hcard : (q * p).totient = F.card * q.totient := by
    rw [mul_comm F.card, ← ZMod.card_units_eq_totient (q * p), ← ZMod.card_units_eq_totient q]
    exact eh_fiber_card (ZMod.unitsMap (dvd_mul_right q p)) hs a
  have hle : F.card ≤ p := by
    apply le_of_mul_le_mul_right _ (Nat.totient_pos.mpr hq)
    rw [← hcard, mul_comm q p]
    by_cases h : p ∣ q
    · exact (Nat.totient_mul_of_prime_of_dvd hp h).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hpos : 0 < F.card := by
    obtain ⟨b, hb⟩ := hs a
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hmean : (x.primeCounting : ℝ) / q.totient =
      ∑ _b ∈ F, (x.primeCounting : ℝ) / (q * p).totient := by
    have hn : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hn]
  refine (abs_sub_le _ (∑ b ∈ F, (x.primeCountingMod (q * p) b : ℝ)) _).trans
    (add_le_add (eh_count x q p hp a) ?_)
  rw [hmean, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ F, |E x (q * p)| := sum_le_sum fun b _ => bound b
    _ = (F.card : ℝ) * |E x (q * p)| := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (abs_nonneg _)
