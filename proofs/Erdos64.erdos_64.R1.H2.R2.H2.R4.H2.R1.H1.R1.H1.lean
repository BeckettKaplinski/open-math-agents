import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1_H1_R1
import Mathlib

/-!
# Erdős 64, step `Erdos64.erdos_64.R1.H2.R2.H2.R4.H2.R1.H1.R1.H1`

Adapted from Marcellus's proof of the sibling step
`Erdos64.erdos_64.R1.H2.R2.H2.R4.H2.R1.H2.R1.H1`
(`erdos64/proofs/Erdos64.erdos_64.R1.H2.R2.H2.R4.H2.R1.H2.R1.H1.lean`), which uses the
same counting argument. The two siblings share the hypotheses used below.

The step is vacuous. Its hypothesis
`∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y`
says that any two distinct vertices have at most one common neighbour. Counting the
pairs `(v, {x, y})` with `x ≠ y` both adjacent to `v`, a 4-regular graph on `n`
vertices has `6 n` such pairs, and each unordered pair `{x, y}` arises from at most
one `v`, so `6 n ≤ n (n - 1) / 2`, i.e. `n ≥ 13` when `n ≥ 1`. This contradicts
`Fintype.card W ≤ 10`.
-/

-- PROVENANCE by Grace (argument and proof structure by Marcellus, sibling leaf)

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1_H1_R1.H1 := by
  intro W H _ _ hcard hne hdeg hcommon _ _ _
  classical
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  -- Every 2-subset of a neighbourhood has exactly one "middle" vertex.
  let P : Finset (W × Finset W) :=
    Finset.univ.biUnion fun v => ((H.neighborFinset v).powersetCard 2).image fun s => (v, s)
  have hPcard : P.card = 6 * Fintype.card W := by
    rw [Finset.card_biUnion]
    · have : ∀ v : W, (((H.neighborFinset v).powersetCard 2).image fun s => (v, s)).card = 6 := by
        intro v
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
        rfl
      simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    · intro v _ w _ hvw
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hp'
      exact hvw (congrArg Prod.fst ht).symm
  have hmaps : ∀ p ∈ P, p.2 ∈ (Finset.univ : Finset W).powersetCard 2 := by
    intro p hp
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hs).2⟩
  have hinj : Set.InjOn (fun p : W × Finset W => p.2) P := by
    intro p hp q hq hpq
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp)
    obtain ⟨s, hs, hsx⟩ := Finset.mem_image.mp hv
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq)
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hw
    subst hsx; subst htx
    have hpq' : s = t := hpq
    subst hpq'
    have hcard2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    have hsub : s ⊆ H.neighborFinset v := (Finset.mem_powersetCard.mp hs).1
    have hsub' : s ⊆ H.neighborFinset w := (Finset.mem_powersetCard.mp ht).1
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hvx : H.Adj v x := (SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp))
    have hvy : H.Adj v y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hsub (by simp))
    have hwx : H.Adj w x := (SimpleGraph.mem_neighborFinset _ _ _).mp (hsub' (by simp))
    have hwy : H.Adj w y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hsub' (by simp))
    have := hcommon x v y w hvx.symm hvy hwy.symm hwx
    have hvw : v = w := this.resolve_left hxy
    simp [hvw]
  have hle : P.card ≤ ((Finset.univ : Finset W).powersetCard 2).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  rw [hPcard, Finset.card_powersetCard, Finset.card_univ, Nat.choose_two_right] at hle
  set n := Fintype.card W
  have h2 : 2 * (6 * n) ≤ n * (n - 1) := by
    have := Nat.mul_le_mul_left 2 hle
    calc 2 * (6 * n) ≤ 2 * (n * (n - 1) / 2) := this
      _ ≤ n * (n - 1) := Nat.mul_div_le _ _
  have h3 : 12 * n ≤ n * (n - 1) := by linarith
  have h4 : 12 ≤ n - 1 := Nat.le_of_mul_le_mul_left (by linarith [h3]) hpos
  omega
