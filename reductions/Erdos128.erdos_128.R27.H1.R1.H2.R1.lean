import OMAReductions.R_Erdos128_erdos_128_R27_H1_R1
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
/-!
# Three unrestricted mapped-image sparse halves in the saturated subquartic census

The seven-image branch is reduced to four, after actually proving a sparse
half in EVERY finite graph mapping into concrete image 0, 2, or 5. The first
maps into the fourth Andrásfai graph; the other two map to the three-pair
and four-pair shore boards. All maps are kernel checked on the actual
adjacency tables. No density, regularity, equal-fibre, surjectivity or
induced-homomorphism condition is needed. The surviving images 1,3,4,6
are separate, meaningful actual finite-graph conditions. The eighth target
U is a sibling, not assumed here.

Credit: @damred for the concrete extremal catalogue, maps and interface.
This file includes the already proved Andrásfai and all-paired-shore
lemmas with their original attribution, including @gaogentleman-beep,
@Brian-Otten, @damred and Javier Núñez Gallego-Albertos. The contribution
here is the verified composition and removal of these three branches, not
a new general Andrásfai or arbitrary-pair theorem or unrestricted #128.
-/
namespace OMA.R_Erdos128_erdos_128_R27_H1_R1_H2_R1

namespace ErdosA4Palette30
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

set_option maxHeartbeats 6000000 in
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

set_option maxHeartbeats 6000000 in
lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

set_option maxHeartbeats 6000000 in
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

set_option maxHeartbeats 6000000 in
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

set_option maxHeartbeats 6000000 in
lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

set_option maxHeartbeats 6000000 in
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

set_option maxHeartbeats 6000000 in
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

set_option maxHeartbeats 6000000 in
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  
  · push Not at hβ
    
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF3
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF4
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal

set_option maxHeartbeats 6000000 in
theorem five_mul_deg_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (v : V) :
    5 * (G.neighborSet v).ncard < 2 * Fintype.card V := by
  apply five_mul_indep_lt_two_mul_card G hTF hH (G.neighborSet v)
  intro x hx y hy _ hxy
  exact not_adj_of_cliqueFree_three hTF hx hxy hy

set_option maxHeartbeats 6000000 in
theorem five_mul_edges_lt_sq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 := by
  classical
  have hne : 0 < Fintype.card V := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    have h := hH ∅ (by simp [hcard0])
    have hempty : 2 * (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h2 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty] at h2
      simpa using h2
    omega
  have hedge : 2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl
    intro v _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
  have hsum : ∑ v : V, 5 * (G.neighborSet v).ncard < ∑ _v : V, 2 * Fintype.card V := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by simpa using hne))
    intro v _
    exact five_mul_deg_lt_two_mul_card G hTF hH v
  rw [← Finset.mul_sum, ← hedge, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  nlinarith

set_option maxHeartbeats 6000000 in
lemma sq_sum_le_card_mul_sum_sq_int {m : ℕ} (a : Fin m → ℤ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℤ) * ∑ i : Fin m, (a i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
      2 * (m : ℤ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
    have hsub : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
        (m : ℤ) * (a i) ^ 2 - 2 * a i * (∑ j : Fin m, a j) + ∑ j : Fin m, (a j) ^ 2 := by
      intro i
      have hstep : ∀ j : Fin m, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 := fun _ => by ring
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul2 : ∑ i : Fin m, 2 * a i = 2 * ∑ i : Fin m, a i := (Finset.mul_sum _ _ _).symm
    rw [hmul2]; ring
  linarith

set_option maxHeartbeats 6000000 in
lemma int_eq_of_dvd_sub {n a b : ℤ} (hn : 0 < n) (hdvd : n ∣ (a - b))
    (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith only [hn, hq, h1, h2]
  rw [hq0, mul_zero] at hq; omega

set_option maxHeartbeats 6000000 in
lemma int_eq_of_emod_eq {n x y : ℤ} (hn : 0 < n) (hmod : x % n = y % n)
    (h1 : x - y < n) (h2 : y - x < n) : x = y :=
  int_eq_of_dvd_sub hn (Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])) h1 h2

set_option maxHeartbeats 6000000 in
lemma exists_sorted_equiv {V : Type} [Fintype V] (key : V → ℕ) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j : Fin (Fintype.card V), i ≤ j → key (e i) ≤ key (e j) := by
  classical
  let L := (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : L.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpair : L.Pairwise (fun a b => key a ≤ key b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
      (Finset.univ : Finset V).toList
    exact h.imp (fun {a b} hab => by simpa only [decide_eq_true_eq] using hab)
  let fn : Fin (Fintype.card V) → V := fun i => L[i.val]'(by omega)
  have hbij : Function.Bijective fn := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hget : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget
      exact Fin.ext hidx
    · intro x
      have hxmem : x ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxmem
      exact ⟨⟨idx, by omega⟩, rfl⟩
  refine ⟨Equiv.ofBijective fn hbij, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact (List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hlt

set_option maxHeartbeats 6000000 in
lemma andrasfai_corner_orbit_contra
    {n k eF : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h5e : 5 * eF < n ^ 2)
    (f : ℤ → ℤ)
    (hf_per : ∀ x : ℤ, f (x + n) = f x + n)
    (hf_gt : ∀ x : ℤ, x < f x)
    (hf_le : ∀ x : ℤ, f x ≤ x + k - 1)
    (hE_bound : 2 * (∑ i : Fin n, ((i.val : ℤ) + k - f i.val)) + (n : ℤ) ≤ 2 * (eF : ℤ))
    (hArc_gt : ∀ t : ℤ, ∀ h_t : ℤ, t < h_t →
      (∀ x : ℤ, t ≤ x → x < h_t → f x < t + k) → t + k ≤ f h_t →
      (n : ℤ) ^ 2 < 50 * ∑ j ∈ Finset.range (h_t - t).toNat, (t + k - f (t + (j : ℤ)))) :
    False := by
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  let g : ℤ → ℤ := fun x => x + k - f x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per]; ring
  have hex_h : ∀ t : ℤ, ∃ j : ℕ, t + k ≤ f (t + (j : ℤ)) := fun t => ⟨k, by have := hf_gt (t + k); omega⟩
  let h : ℤ → ℤ := fun t => t + (Nat.find (hex_h t) : ℤ)
  have hh_spec : ∀ t : ℤ, t + k ≤ f (h t) := fun t => Nat.find_spec (hex_h t)
  have hh_min : ∀ t x : ℤ, t ≤ x → x < h t → f x < t + k := by
    intro t x htx hxh
    have hlt_find : (x - t).toNat < Nat.find (hex_h t) := by dsimp only [h] at hxh; omega
    have hnot := Nat.find_min (hex_h t) hlt_find
    rw [show t + ((x - t).toNat : ℤ) = x by omega] at hnot; omega
  have hh_gt : ∀ t : ℤ, t < h t := by
    intro t
    have h0 : ¬ (t + k ≤ f (t + (0 : ℕ))) := by simp only [Nat.cast_zero, add_zero]; have := hf_le t; omega
    have hpos : 0 < Nat.find (hex_h t) := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ Nat.find_spec (hex_h t)))
    dsimp only [h]; omega
  let iter : ℕ → ℤ := fun j => Nat.iterate h j 0
  have hiter_succ : ∀ j : ℕ, iter (j + 1) = h (iter j) := fun j => Function.iterate_succ_apply' h j 0
  have hiter_mono : ∀ a b : ℕ, a < b → iter a < iter b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rw [hiter_succ]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hh_gt _
      · exact (ih hlt).trans (hh_gt _)
  let modFn : Fin (n + 1) → Fin n := fun j =>
    ⟨(iter j.val % (n : ℤ)).toNat, by
      have := Int.emod_nonneg (iter j.val) (by omega : (n : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (iter j.val) hn_pos_z; omega⟩
  have hnot_inj : ¬ Function.Injective modFn := by
    intro hinj; have hcard := Fintype.card_le_of_injective modFn hinj; simp at hcard
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨j₁, j₂, hmod_eq, hjne⟩ := hnot_inj
  have hex_ab : ∃ a b : ℕ, a < b ∧ iter a % (n : ℤ) = iter b % (n : ℤ) := by
    have heq_m : iter j₁.val % (n : ℤ) = iter j₂.val % (n : ℤ) := by
      have h1 := congrArg Fin.val hmod_eq
      have h2 := Int.emod_nonneg (iter j₁.val) (by omega : (n : ℤ) ≠ 0)
      have h3 := Int.emod_nonneg (iter j₂.val) (by omega : (n : ℤ) ≠ 0)
      dsimp only [modFn] at h1; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · exact ⟨j₁.val, j₂.val, hlt, heq_m⟩
    · exact ⟨j₂.val, j₁.val, hgt, heq_m.symm⟩
  obtain ⟨a, b, hab, hmod_ab⟩ := hex_ab
  set m := b - a
  have hm1 : 1 ≤ m := by omega
  let s : ℕ → ℤ := fun r => iter (a + r)
  have hs_succ : ∀ r : ℕ, s (r + 1) = h (s r) := fun r => by
    dsimp only [s]; rw [show a + (r + 1) = (a + r) + 1 by omega, hiter_succ]
  have hs_diff_pos : ∀ r : ℕ, 1 ≤ s (r + 1) - s r := fun r => by rw [hs_succ]; have := hh_gt (s r); omega
  have hdvd_sm : (n : ℤ) ∣ (s m - s 0) := by
    have hsm : s m = iter b := by dsimp only [s]; congr 1; omega
    have hs0 : s 0 = iter a := by simp [s]
    rw [hsm, hs0]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_ab, sub_self, Int.zero_emod])
  obtain ⟨p, hp_eq⟩ := hdvd_sm
  have hp_pos : (1 : ℤ) ≤ p := by
    have hsm_gt : s 0 < s m := by
      have h1 : s m = iter b := by dsimp only [s]; congr 1; omega
      have h2 : s 0 = iter a := by simp [s]
      rw [h1, h2]; exact hiter_mono a b hab
    nlinarith only [hp_eq, hsm_gt, hn_pos_z]
  let Δ : Fin m → ℤ := fun r => s (r.val + 1) - s r.val
  have hΔ_sum : ∑ r : Fin m, Δ r = p * (n : ℤ) := by
    have htele : ∀ l : ℕ, ∑ r ∈ Finset.range l, (s (r + 1) - s r) = s l - s 0 := by
      intro l; induction l with | zero => simp | succ l ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun r => s (r + 1) - s r), htele m, hp_eq]; ring
  let eA : Fin m → ℤ := fun r =>
    ∑ j ∈ Finset.range (Δ r).toNat, (s r.val + k - f (s r.val + (j : ℤ)))
  have heA_gt : ∀ r : Fin m, (n : ℤ) ^ 2 < 50 * eA r := by
    intro r
    have hΔ_eq : h (s r.val) - s r.val = Δ r := by dsimp only [Δ]; rw [hs_succ]
    have h1 := hArc_gt (s r.val) (h (s r.val)) (hh_gt _) (hh_min _) (hh_spec _)
    rwa [hΔ_eq] at h1
  have htele_eA : 2 * (∑ r : Fin m, eA r) =
      p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hper_r : ∀ r : Fin m, 2 * eA r =
        2 * (∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ))) - (Δ r) * (Δ r - 1) := by
      intro r
      dsimp only [eA]
      have hsplit : ∀ j ∈ Finset.range (Δ r).toNat,
          s r.val + k - f (s r.val + (j : ℤ)) = g (s r.val + (j : ℤ)) - (j : ℤ) := fun _ _ => by dsimp only [g]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, mul_sub]
      congr 1
      have hsum_j : 2 * ∑ j ∈ Finset.range (Δ r).toNat, (j : ℤ) =
          ((Δ r).toNat : ℤ) * (((Δ r).toNat : ℤ) - 1) := by
        have hnat : 2 * ∑ j ∈ Finset.range (Δ r).toNat, j = (Δ r).toNat * ((Δ r).toNat - 1) := by
          have := Finset.sum_range_id (Δ r).toNat
          have hmul := congrArg (2 * ·) this
          have hdiv : 2 * ((Δ r).toNat * ((Δ r).toNat - 1) / 2) = (Δ r).toNat * ((Δ r).toNat - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
          linarith only [hmul, hdiv]
        have hcast : ((2 * ∑ j ∈ Finset.range (Δ r).toNat, j : ℕ) : ℤ) =
            (((Δ r).toNat * ((Δ r).toNat - 1) : ℕ) : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hcast
        have hposΔ := hs_diff_pos r.val
        have hsub1 : (((Δ r).toNat - 1 : ℕ) : ℤ) = ((Δ r).toNat : ℤ) - 1 := by dsimp only [Δ]; omega
        rw [hsub1] at hcast; exact hcast
      have hposΔ := hs_diff_pos r.val
      have htoNat : ((Δ r).toNat : ℤ) = Δ r := by dsimp only [Δ]; omega
      rw [hsum_j, htoNat]
    have hsum_r : 2 * ∑ r : Fin m, eA r =
        2 * (∑ r : Fin m, ∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ))) -
        ∑ r : Fin m, (Δ r) * (Δ r - 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun r _ => hper_r r), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcont : ∑ r : Fin m, ∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ)) =
        ∑ x ∈ Finset.range (p.toNat * n), g (s 0 + (x : ℤ)) := by
      have hgen : ∀ l : ℕ, l ≤ m →
          ∑ r ∈ Finset.range l, ∑ j ∈ Finset.range (s (r + 1) - s r).toNat, g (s r + (j : ℤ)) =
          ∑ x ∈ Finset.range (s l - s 0).toNat, g (s 0 + (x : ℤ)) := by
        intro l _; induction l with
        | zero => simp
        | succ l ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hpos_l : 0 ≤ s l - s 0 := by
            clear ih; induction l with | zero => simp | succ l' ih' => have := hs_diff_pos l'; omega
          have hpos_step := hs_diff_pos l
          have hadd_len : (s (l + 1) - s 0).toNat = (s l - s 0).toNat + (s (l + 1) - s l).toNat := by omega
          rw [hadd_len, Finset.sum_range_add]; congr 1
          apply Finset.sum_congr rfl; intro j _; congr 1; omega
      have h1 := hgen m (le_refl m)
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ Finset.range (s (r + 1) - s r).toNat, g (s r + (j : ℤ)))] at h1
      have hlen_pm : (s m - s 0).toNat = p.toNat * n := by
        rw [hp_eq]
        have heq : (n : ℤ) * p = ((p.toNat * n : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
        rw [heq, Int.toNat_natCast]
      rw [hlen_pm] at h1; exact h1
    have hper_block : ∀ q : ℕ, ∑ x ∈ Finset.range (q * n), g (s 0 + (x : ℤ)) =
        (q : ℤ) * ∑ i : Fin n, g i.val := by
      intro q
      have h1block : ∀ y : ℤ, ∑ x ∈ Finset.range n, g (y + (x : ℤ)) = ∑ i : Fin n, g i.val := by
        intro y
        have hstep : ∀ x : ℕ, g (y + (x : ℤ)) = g ((y + (x : ℤ)) % (n : ℤ)) := by
          intro x
          have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ)) (n : ℤ)
          have hg_mul : ∀ t c : ℤ, g (t + c * (n : ℤ)) = g t := by
            intro t c
            induction c using Int.induction_on with
            | zero => simp
            | succ c ih => rw [show t + (↑c + 1) * (n : ℤ) = (t + ↑c * (n : ℤ)) + n by ring, hg_per, ih]
            | pred c ih =>
              have hback : g (t + (-(↑c : ℤ) - 1) * (n : ℤ)) = g ((t + (-(↑c : ℤ) - 1) * (n : ℤ)) + n) := (hg_per _).symm
              rw [hback, show t + (-(↑c : ℤ) - 1) * (n : ℤ) + n = t + (-(↑c : ℤ)) * (n : ℤ) by ring]; exact ih
          have heq : y + (x : ℤ) = (y + (x : ℤ)) % (n : ℤ) + ((y + (x : ℤ)) / (n : ℤ)) * (n : ℤ) := by linarith
          conv_lhs => rw [heq]; exact hg_mul _ _
        rw [← Fin.sum_univ_eq_sum_range (fun x => g (y + (x : ℤ)))]
        let sh : Fin n ≃ Fin n :=
          { toFun := fun x => ⟨((y + (x.val : ℤ)) % (n : ℤ)).toNat, by
              have := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (y + x.val) hn_pos_z; omega⟩
            invFun := fun z => ⟨(((z.val : ℤ) - y) % (n : ℤ)).toNat, by
              have := Int.emod_nonneg ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos ((z.val : ℤ) - y) hn_pos_z; omega⟩
            left_inv := fun x => Fin.ext (by
              dsimp only
              have hx := x.isLt
              have h1 := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have h3 : ((((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) - y) % (n : ℤ) = (x.val : ℤ) := by
                rw [show (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) = (y + (x.val : ℤ)) % (n : ℤ) by omega,
                  Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
              rw [h3, Int.toNat_natCast])
            right_inv := fun z => Fin.ext (by
              dsimp only
              have hz := z.isLt
              have h1 := Int.emod_nonneg ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have h3 : (y + ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ)) % (n : ℤ) = (z.val : ℤ) := by
                rw [show ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ) = ((z.val : ℤ) - y) % (n : ℤ) by omega,
                  Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
              rw [h3, Int.toNat_natCast]) }
        refine Fintype.sum_equiv sh _ _ (fun x => ?_)
        rw [hstep x.val]; congr 1
        show (y + (x.val : ℤ)) % (n : ℤ) = (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ)
        have := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0); omega
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have htail : ∑ x ∈ Finset.range n, g (s 0 + ((q * n + x : ℕ) : ℤ)) = ∑ i : Fin n, g i.val := by
          have : ∀ x : ℕ, s 0 + ((q * n + x : ℕ) : ℤ) = (s 0 + (q * n : ℕ)) + (x : ℤ) := fun _ => by push_cast; ring
          simp_rw [this]; exact h1block _
        rw [htail]; push_cast; ring
    rw [hsum_r, hcont, hper_block p.toNat]
    have hp_toNat : (p.toNat : ℤ) = p := by omega
    rw [hp_toNat]
    have hΔ_expand : ∑ r : Fin m, (Δ r) * (Δ r - 1) = (∑ r : Fin m, (Δ r) ^ 2) - p * (n : ℤ) := by
      have h1 : ∀ r : Fin m, (Δ r) * (Δ r - 1) = (Δ r) ^ 2 - Δ r := fun _ => by ring
      simp_rw [h1]; rw [Finset.sum_sub_distrib, hΔ_sum]
    rw [hΔ_expand]; ring
  set S_eA : ℤ := ∑ r : Fin m, eA r
  set eFz : ℤ := (eF : ℤ)
  have h1 : 2 * S_eA ≤ 2 * p * eFz - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hmul : p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) ≤ p * (2 * eFz) :=
      mul_le_mul_of_nonneg_left hE_bound (by omega)
    dsimp only [S_eA]; linarith only [htele_eA, hmul]
  have hcs : (p * (n : ℤ)) ^ 2 ≤ (m : ℤ) * ∑ r : Fin m, (Δ r) ^ 2 := by
    rw [← hΔ_sum]; exact sq_sum_le_card_mul_sum_sq_int Δ
  have h2 : 2 * (m : ℤ) * S_eA ≤ 2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg m)
    linarith only [hmul, hcs]
  have h3 : 2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA ≤ (m : ℤ) ^ 2 * eFz ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℤ))
    have hsq : (m : ℤ) ^ 2 * eFz ^ 2 - (n : ℤ) ^ 2 * (2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2) =
        (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := by ring
    have hsq0 : (0 : ℤ) ≤ (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := sq_nonneg _
    linarith only [hmul, hsq, hsq0]
  have h4 : 50 * (n : ℤ) ^ 2 * S_eA < (m : ℤ) * (n : ℤ) ^ 4 := by
    have h5e_z : 5 * eFz < (n : ℤ) ^ 2 := by dsimp only [eFz]; exact_mod_cast h5e
    have heF_nn : (0 : ℤ) ≤ eFz := Int.natCast_nonneg _
    have h5e_sq : (5 * eFz) ^ 2 < ((n : ℤ) ^ 2) ^ 2 := by nlinarith only [h5e_z, heF_nn]
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hmul50 : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) < (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by
      have hL : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) = 25 * (2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA) := by ring
      have hR : 25 * ((m : ℤ) ^ 2 * eFz ^ 2) = (m : ℤ) ^ 2 * (5 * eFz) ^ 2 := by ring
      have hm2 : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos hm_pos
      have hlt := mul_lt_mul_of_pos_left h5e_sq hm2
      have hR2 : (m : ℤ) ^ 2 * ((n : ℤ) ^ 2) ^ 2 = (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by ring
      linarith only [h3, hL, hR, hlt, hR2]
    exact lt_of_mul_lt_mul_left hmul50 hm_pos.le
  have hsum_gt : (m : ℤ) * (n : ℤ) ^ 2 < 50 * S_eA := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun r _ => heA_gt r)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hlt
    exact hlt
  have hcontra : (m : ℤ) * (n : ℤ) ^ 4 < 50 * (n : ℤ) ^ 2 * S_eA := by
    have hn2_pos : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_pos hn_pos_z
    have hmul := mul_lt_mul_of_pos_left hsum_gt hn2_pos
    have hL : (n : ℤ) ^ 2 * ((m : ℤ) * (n : ℤ) ^ 2) = (m : ℤ) * (n : ℤ) ^ 4 := by ring
    have hR : (n : ℤ) ^ 2 * (50 * S_eA) = 50 * (n : ℤ) ^ 2 * S_eA := by ring
    linarith only [hmul, hL, hR]
  linarith only [h4, hcontra]

set_option maxHeartbeats 6000000 in
theorem not_hom_andrasfai {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h5e_rule : ∀ H : SimpleGraph V, H.CliqueFree 3 →
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
      5 * H.edgeSet.ncard < Fintype.card V ^ 2)
    (d : ℕ) (hd : 1 ≤ d) (φ : V → Fin (3 * d - 1))
    (hφ : ∀ u v : V, G.Adj u v →
      d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
      ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d) :
    False := by
  classical
  let N := 3 * d - 1
  set n := Fintype.card V
  set k := n / 2
  have hN2 : 2 ≤ N := by omega
  
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 := hH (∅ : Set V) (by simp; omega)
    have hemp : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
      have h1 := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
      rw [Finset.coe_empty, Finset.sum_empty] at h1; omega
    omega
  have hk1 : 1 ≤ k := by omega
  
  let adjFull : V → V → Prop := fun u v =>
    d ≤ ((φ v).val + N - (φ u).val) % N ∧ ((φ v).val + N - (φ u).val) % N < 2 * d
  have hadj_symm : ∀ u v : V, adjFull u v → adjFull v u := by
    intro u v ⟨hlo, hhi⟩
    have hu : (φ u).val < N := (φ u).isLt
    have hv : (φ v).val < N := (φ v).isLt
    dsimp only [adjFull]
    by_cases hle : (φ u).val ≤ (φ v).val
    · have h1 : ((φ v).val + N - (φ u).val) % N = (φ v).val - (φ u).val := by
        rw [show (φ v).val + N - (φ u).val = ((φ v).val - (φ u).val) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : ((φ u).val + N - (φ v).val) % N = N - ((φ v).val - (φ u).val) := by
        rw [show (φ u).val + N - (φ v).val = N - ((φ v).val - (φ u).val) by omega,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : ((φ v).val + N - (φ u).val) % N = (φ v).val + N - (φ u).val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : ((φ u).val + N - (φ v).val) % N = (φ u).val - (φ v).val := by
        rw [show (φ u).val + N - (φ v).val = ((φ u).val - (φ v).val) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hadj_irrefl : ∀ u : V, ¬ adjFull u u := by
    intro u ⟨hlo, _⟩
    have hu : (φ u).val < N := (φ u).isLt
    have h0 : ((φ u).val + N - (φ u).val) % N = 0 := by
      rw [show (φ u).val + N - (φ u).val = N by omega, Nat.mod_self]
    omega
  let Gfull : SimpleGraph V :=
    { Adj := adjFull
      symm := ⟨fun _ _ h => hadj_symm _ _ h⟩
      loopless := ⟨hadj_irrefl⟩ }
  have hGGfull : ∀ u v : V, G.Adj u v → Gfull.Adj u v := by
    intro u v h; exact hφ u v h
  have hGfull_TF : Gfull.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : Gfull.Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : Gfull.Adj b c := hs.1 (by simp) (by simp) hbc
    have h3 : Gfull.Adj c a := hs.1 (by simp) (by simp) hac.symm
    have ha := (φ a).isLt; have hb := (φ b).isLt; have hc := (φ c).isLt
    set x := ((φ b).val + N - (φ a).val) % N
    set y := ((φ c).val + N - (φ b).val) % N
    set z := ((φ a).val + N - (φ c).val) % N
    have hmod : (x + y + z) % N = 0 := by
      have hsum : ((φ b).val + N - (φ a).val) + ((φ c).val + N - (φ b).val) +
          ((φ a).val + N - (φ c).val) = 3 * N := by omega
      have h1' : (x + y + z) % N =
          (((φ b).val + N - (φ a).val) + ((φ c).val + N - (φ b).val) +
            ((φ a).val + N - (φ c).val)) % N := by
        dsimp only [x, y, z]; simp [Nat.add_mod]
      rw [h1', hsum]; exact Nat.mul_mod_left 3 N
    have hlo : 3 * d ≤ x + y + z := by omega
    have hhi : x + y + z + 3 ≤ 6 * d := by omega
    have hdiv : N ∣ (x + y + z) := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdiv
    have hN_eq : N + 1 = 3 * d := by omega
    have hq1 : 1 < q := by nlinarith only [hq, hlo, hN_eq]
    have hq2 : q < 2 := by nlinarith only [hq, hhi, hN_eq, hd]
    omega
  have hGfull_H : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ n →
      50 * (Gfull.induce V').edgeSet.ncard > n ^ 2 := by
    intro V' hV'
    have hG_gt := hH V' hV'
    have hmono : (G.induce V').edgeSet.ncard ≤ (Gfull.induce V').edgeSet.ncard := by
      have h1 := two_mul_induce_edgeSet_ncard G V'.toFinset
      have h2 := two_mul_induce_edgeSet_ncard Gfull V'.toFinset
      rw [Set.coe_toFinset] at h1 h2
      have hle : ∑ u ∈ V'.toFinset, #(V'.toFinset.filter (G.Adj u)) ≤
          ∑ u ∈ V'.toFinset, #(V'.toFinset.filter (Gfull.Adj u)) :=
        Finset.sum_le_sum (fun u _ => Finset.card_le_card (fun v hv => by
          have hv' := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv'.1, hGGfull u v hv'.2⟩))
      omega
    omega
  have h5e : 5 * Gfull.edgeSet.ncard < n ^ 2 := h5e_rule Gfull hGfull_TF hGfull_H
  
  obtain ⟨e, he_mono⟩ := exists_sorted_equiv (fun u : V => (φ u).val)
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  have hN_pos_z : (0 : ℤ) < (N : ℤ) := by omega
  let v : ℤ → V := fun x => e ⟨(x % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x hn_pos_z
    omega⟩
  have hv_per : ∀ x : ℤ, v (x + n) = v x := by
    intro x; dsimp only [v]; congr 1; apply Fin.ext; simp [Int.add_emod_right]
  have hv_inj_mod : ∀ x y : ℤ, v x = v y ↔ x % (n : ℤ) = y % (n : ℤ) := by
    intro x y
    dsimp only [v]
    constructor
    · intro h
      have h1 := congrArg Fin.val (e.injective h)
      dsimp only at h1
      have hx0 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
      have hy0 := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
      omega
    · intro h; congr 1; apply Fin.ext; simp [h]
  let w : ℕ → ℕ := fun r => #(Finset.univ.filter (fun u : V => (φ u).val = r))
  let P : ℕ → ℕ := fun r => ∑ i ∈ Finset.range r, w i
  have hP0 : P 0 = 0 := by simp [P]
  have hPN : P N = n := by
    dsimp only [P, w, n]
    have hbij : ∑ i ∈ Finset.range N, #(Finset.univ.filter (fun u : V => (φ u).val = i)) =
        ∑ r : Fin N, #(Finset.univ.filter (fun u : V => φ u = r)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro r _
      congr 1; ext u; simp [Fin.ext_iff]
    rw [hbij, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hP_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → P r₁ ≤ P r₂ := fun r₁ r₂ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hP_lt_card : ∀ r : ℕ, r ≤ N → P r = #(Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r)) := by
    intro r _
    induction r with
    | zero => simp [P]
    | succ r ih =>
      rw [show P (r + 1) = P r + w r by dsimp only [P]; rw [Finset.sum_range_succ]]
      rw [ih (by omega)]
      have hsplit : Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r + 1) =
          Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r) ∪
          Finset.univ.filter (fun i : Fin n => (φ (e i)).val = r) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => (φ (e i)).val < r))
          (Finset.univ.filter (fun i : Fin n => (φ (e i)).val = r)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      congr 1
      dsimp only [w]
      refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; simp [hu]
      · intro u₁ _ u₂ _ h; exact e.symm.injective h
      · intro i hi; exact ⟨e i, by simpa using hi, e.symm_apply_apply i⟩
  have hP_interval : ∀ i : Fin n, P (φ (e i)).val ≤ i.val ∧ i.val < P ((φ (e i)).val + 1) := by
    intro i
    set r := (φ (e i)).val
    have hrN : r < N := (φ (e i)).isLt
    constructor
    · 
      have hsub : Finset.univ.filter (fun j : Fin n => (φ (e j)).val < r) ⊆
          Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
        intro j hj
        have hjr : (φ (e j)).val < r := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : i ≤ j := Fin.le_def.mpr (by omega)
        have := he_mono i j hle; omega
      have h1 := hP_lt_card r (by omega)
      have h2 := Finset.card_le_card hsub
      have h3 : #(Finset.univ.filter (fun j : Fin n => j.val < i.val)) = i.val := by
        refine (Finset.card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans (Finset.card_range i.val)
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
      omega
    · 
      have hsub : Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) ⊆
          Finset.univ.filter (fun j : Fin n => (φ (e j)).val < r + 1) := by
        intro j hj
        have hle : j ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
        have := he_mono j i hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h1 := hP_lt_card (r + 1) (by omega)
      have h2 := Finset.card_le_card hsub
      have h3 : #(Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)) = i.val + 1 := by
        refine (Finset.card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_).trans (Finset.card_range (i.val + 1))
        · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; exact ⟨⟨m, by have := Finset.mem_range.mp hm; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp only; omega⟩, rfl⟩
      omega
  let PZ : ℤ → ℤ := fun r => (r / (N : ℤ)) * (n : ℤ) + (P ((r % (N : ℤ)).toNat) : ℤ)
  have hPZ_per : ∀ r : ℤ, PZ (r + N) = PZ r + n := by
    intro r; dsimp only [PZ]
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega : (N : ℤ) ≠ 0), Int.add_emod_right]
    ring
  have hPZ_mono : ∀ r₁ r₂ : ℤ, r₁ ≤ r₂ → PZ r₁ ≤ PZ r₂ := by
    intro r₁ r₂ hle
    dsimp only [PZ]
    have hq_le : r₁ / (N : ℤ) ≤ r₂ / (N : ℤ) := Int.ediv_le_ediv hN_pos_z hle
    rcases eq_or_lt_of_le hq_le with hq | hq
    · rw [hq]
      have hm1 := Int.emod_nonneg r₁ (by omega : (N : ℤ) ≠ 0)
      have hm2 := Int.emod_nonneg r₂ (by omega : (N : ℤ) ≠ 0)
      have hdiv1 := Int.mul_ediv_add_emod r₁ (N : ℤ)
      have hdiv2 := Int.mul_ediv_add_emod r₂ (N : ℤ)
      rw [hq] at hdiv1
      have hm_le : (r₁ % (N : ℤ)).toNat ≤ (r₂ % (N : ℤ)).toNat := by omega
      have := hP_mono _ _ hm_le; omega
    · have hm1_lt : (r₁ % (N : ℤ)).toNat < N := by
        have := Int.emod_lt_of_pos r₁ hN_pos_z
        have := Int.emod_nonneg r₁ (by omega : (N : ℤ) ≠ 0); omega
      have hP1 : P ((r₁ % (N : ℤ)).toNat) ≤ n := by rw [← hPN]; exact hP_mono _ _ (by omega)
      have hstep : (r₁ / (N : ℤ) + 1) * (n : ℤ) ≤ (r₂ / (N : ℤ)) * (n : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hP2 : (0 : ℤ) ≤ (P ((r₂ % (N : ℤ)).toNat) : ℤ) := Int.natCast_nonneg _
      linarith
  let partOf : ℤ → ℤ := fun x => (x / (n : ℤ)) * (N : ℤ) + ((φ (v x)).val : ℤ)
  have hpart_per : ∀ x : ℤ, partOf (x + n) = partOf x + N := by
    intro x; dsimp only [partOf]
    rw [hv_per, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega : (n : ℤ) ≠ 0)]
    ring
  have hpart_mono : ∀ x y : ℤ, x ≤ y → partOf x ≤ partOf y := by
    intro x y hle
    dsimp only [partOf]
    have hq_le : x / (n : ℤ) ≤ y / (n : ℤ) := Int.ediv_le_ediv hn_pos_z hle
    rcases eq_or_lt_of_le hq_le with hq | hq
    · rw [hq]
      have hx0 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
      have hy0 := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
      have hdx := Int.mul_ediv_add_emod x (n : ℤ)
      have hdy := Int.mul_ediv_add_emod y (n : ℤ)
      rw [hq] at hdx
      have hlt_x := Int.emod_lt_of_pos x hn_pos_z
      have hlt_y := Int.emod_lt_of_pos y hn_pos_z
      have hfin : (⟨(x % (n : ℤ)).toNat, by omega⟩ : Fin n) ≤ ⟨(y % (n : ℤ)).toNat, by omega⟩ :=
        Fin.le_def.mpr (by dsimp only; omega)
      have hm := he_mono _ _ hfin
      dsimp only [v]
      omega
    · have hxN : (φ (v x)).val < N := (φ (v x)).isLt
      have hstep : (x / (n : ℤ) + 1) * (N : ℤ) ≤ (y / (n : ℤ)) * (N : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hy0 : (0 : ℤ) ≤ ((φ (v y)).val : ℤ) := Int.natCast_nonneg _
      linarith
  have hpart_int : ∀ x : ℤ, PZ (partOf x) ≤ x ∧ x < PZ (partOf x + 1) := by
    intro x
    set q := x / (n : ℤ)
    have hdx := Int.mul_ediv_add_emod x (n : ℤ)
    have hx0 := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
    have hxlt := Int.emod_lt_of_pos x hn_pos_z
    let i : Fin n := ⟨(x % (n : ℤ)).toNat, by omega⟩
    have hi_val : (i.val : ℤ) = x % (n : ℤ) := by dsimp only [i]; omega
    have hvx : v x = e i := rfl
    have ⟨hlo, hhi⟩ := hP_interval i
    set r := (φ (e i)).val
    have hrN : r < N := (φ (e i)).isLt
    have hPZ_r : PZ (partOf x) = q * (n : ℤ) + (P r : ℤ) := by
      dsimp only [PZ, partOf, q, r]
      rw [hvx]
      have hdiv : ((x / (n : ℤ)) * (N : ℤ) + ((φ (e i)).val : ℤ)) / (N : ℤ) = x / (n : ℤ) := by
        rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (by omega : (N : ℤ) ≠ 0),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by omega), add_zero]
      have hmod : ((x / (n : ℤ)) * (N : ℤ) + ((φ (e i)).val : ℤ)) % (N : ℤ) = ((φ (e i)).val : ℤ) := by
        rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      rw [hdiv, hmod, Int.toNat_natCast]
    have hPZ_r1 : PZ (partOf x + 1) = q * (n : ℤ) + (P (r + 1) : ℤ) := by
      by_cases htop : r + 1 < N
      · have htop' : ((φ (e i)).val : ℤ) + 1 < (N : ℤ) := by dsimp only [r] at htop; omega
        have hdiv0 : (((φ (e i)).val : ℤ) + 1) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) htop'
        have hmod0 : (((φ (e i)).val : ℤ) + 1) % (N : ℤ) = ((φ (e i)).val : ℤ) + 1 := Int.emod_eq_of_lt (by omega) htop'
        dsimp only [PZ, partOf, q, r]
        rw [hvx, add_assoc]
        have hdiv : ((x / (n : ℤ)) * (N : ℤ) + (((φ (e i)).val : ℤ) + 1)) / (N : ℤ) = x / (n : ℤ) := by
          rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ (by omega : (N : ℤ) ≠ 0),
            hdiv0, add_zero]
        have hmod : ((x / (n : ℤ)) * (N : ℤ) + (((φ (e i)).val : ℤ) + 1)) % (N : ℤ) = (((φ (e i)).val : ℤ) + 1) := by
          rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, hmod0]
        rw [hdiv, hmod, show (((φ (e i)).val : ℤ) + 1).toNat = (φ (e i)).val + 1 by omega]
      · have hr_eq : r + 1 = N := by omega
        have hr_eq_z : ((φ (e i)).val : ℤ) + 1 = (N : ℤ) := by dsimp only [r] at hr_eq; exact_mod_cast hr_eq
        have heq : partOf x + 1 = (q + 1) * (N : ℤ) := by
          dsimp only [partOf, q]; rw [hvx]; linarith
        rw [heq]
        dsimp only [PZ]
        rw [Int.mul_ediv_cancel _ (by omega : (N : ℤ) ≠ 0), Int.mul_emod_left, Int.toNat_zero,
          hP0, hr_eq, hPN]
        push_cast; ring
    rw [hPZ_r, hPZ_r1]
    have hx_eq : x = q * (n : ℤ) + (i.val : ℤ) := by dsimp only [q]; linarith
    omega
  
  let f : ℤ → ℤ := fun x => PZ (partOf x + d)
  have hf_mono : ∀ x y : ℤ, x ≤ y → f x ≤ f y := fun x y h => hPZ_mono _ _ (by have := hpart_mono x y h; omega)
  have hf_per : ∀ x : ℤ, f (x + n) = f x + n := by
    intro x; dsimp only [f]; rw [hpart_per, show partOf x + N + d = (partOf x + d) + N by ring, hPZ_per]
  have hf_gt : ∀ x : ℤ, x < f x := by
    intro x
    have h1 := (hpart_int x).2
    have h2 : PZ (partOf x + 1) ≤ PZ (partOf x + d) := hPZ_mono _ _ (by omega)
    exact lt_of_lt_of_le h1 h2
  
  have hf_le : ∀ x : ℤ, f x ≤ x + k - 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    let A : Finset V := (Finset.range k).image (fun j : ℕ => v (x + (j : ℤ)))
    have hAcard : #A = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
      omega
    have hAindep : ∀ u ∈ A, ∀ w' ∈ A, ¬ Gfull.Adj u w' := by
      intro u hu w' hw' hadj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw'
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hbd : ∀ j : ℕ, j < k → partOf x ≤ partOf (x + (j : ℤ)) ∧ partOf (x + (j : ℤ)) < partOf x + d := by
        intro j hj
        refine ⟨hpart_mono x (x + j) (by omega), ?_⟩
        by_contra hge
        push Not at hge
        have h1 : PZ (partOf x + d) ≤ PZ (partOf (x + j)) := hPZ_mono _ _ hge
        have h2 := (hpart_int (x + j)).1
        dsimp only [f] at hgt; omega
      have hpa := hbd a ha'; have hpb := hbd b hb'
      
      have hmod_eq : ∀ y : ℤ, ((partOf y) % (N : ℤ)) = ((φ (v y)).val : ℤ) := by
        intro y; dsimp only [partOf]
        rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := (φ (v y)).isLt; omega)]
      have hdiff_mod : ((((φ (v (x + b))).val + N - (φ (v (x + a))).val) % N : ℕ) : ℤ) =
          (partOf (x + b) - partOf (x + a)) % (N : ℤ) := by
        have h1 : (((φ (v (x + b))).val + N - (φ (v (x + a))).val : ℕ) : ℤ) =
            ((φ (v (x + b))).val : ℤ) - ((φ (v (x + a))).val : ℤ) + (N : ℤ) := by
          have := (φ (v (x + a))).isLt; omega
        rw [Int.natCast_emod, h1, Int.add_emod_right, ← hmod_eq (x + b), ← hmod_eq (x + a),
          ← Int.sub_emod]
      have ⟨hlo, hhi⟩ := hadj
      have hlo_z : (d : ℤ) ≤ (partOf (x + b) - partOf (x + a)) % (N : ℤ) := by
        rw [← hdiff_mod]; exact_mod_cast hlo
      have hhi_z : (partOf (x + b) - partOf (x + a)) % (N : ℤ) < (2 * d : ℤ) := by
        rw [← hdiff_mod]; exact_mod_cast hhi
      by_cases hab_le : partOf (x + a) ≤ partOf (x + b)
      · have hmod0 : (partOf (x + b) - partOf (x + a)) % (N : ℤ) = partOf (x + b) - partOf (x + a) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        omega
      · have hmod0 : (partOf (x + b) - partOf (x + a)) % (N : ℤ) = partOf (x + b) - partOf (x + a) + N := by
          have := Int.add_emod_right (partOf (x + b) - partOf (x + a)) (N : ℤ)
          rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    have h50 := hGfull_H (A : Set V) (by rw [Set.ncard_coe_finset, hAcard]; omega)
    have h0 : 2 * (Gfull.induce (A : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero; intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w' hw'; exact hAindep u hu w' hw'
    omega
  
  have hadj_iff : ∀ x y : ℤ, x ≤ y → y ≤ x + k → (Gfull.Adj (v x) (v y) ↔ f x ≤ y) := by
    intro x y hxy hyx
    have hrx_le : partOf x ≤ partOf y := hpart_mono x y hxy
    have hfy_le : partOf y < partOf x + 2 * d := by
      by_contra hge
      push Not at hge
      have h1 : PZ ((partOf x + 1) + N) ≤ PZ (partOf y + d) := hPZ_mono _ _ (by omega)
      rw [hPZ_per] at h1
      have h2 := (hpart_int x).2
      have h3 := hf_le y
      dsimp only [f] at h3
      omega
    have hf_iff : f x ≤ y ↔ partOf x + d ≤ partOf y := by
      constructor
      · intro hfy
        by_contra hlt
        have h1 : PZ (partOf y + 1) ≤ PZ (partOf x + d) := hPZ_mono _ _ (by omega)
        have h2 := (hpart_int y).2
        dsimp only [f] at hfy; omega
      · intro hge
        have h1 : PZ (partOf x + d) ≤ PZ (partOf y) := hPZ_mono _ _ hge
        have h2 := (hpart_int y).1
        dsimp only [f]; omega
    rw [hf_iff]
    have hmod_eq : ∀ z : ℤ, ((partOf z) % (N : ℤ)) = ((φ (v z)).val : ℤ) := by
      intro z; dsimp only [partOf]
      rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := (φ (v z)).isLt; omega)]
    have hdiff_mod : ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) = partOf y - partOf x := by
      have h1 : (((φ (v y)).val + N - (φ (v x)).val : ℕ) : ℤ) =
          ((φ (v y)).val : ℤ) - ((φ (v x)).val : ℤ) + (N : ℤ) := by
        have := (φ (v x)).isLt; omega
      rw [Int.natCast_emod, h1, Int.add_emod_right, ← hmod_eq y, ← hmod_eq x, ← Int.sub_emod,
        Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [Gfull, adjFull]
    constructor
    · rintro ⟨hlo, _⟩
      have hlo_z : (d : ℤ) ≤ partOf y - partOf x := by rw [← hdiff_mod]; exact_mod_cast hlo
      omega
    · intro hge
      constructor
      · have : (d : ℤ) ≤ ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) := by omega
        exact_mod_cast this
      · have : ((((φ (v y)).val + N - (φ (v x)).val) % N : ℕ) : ℤ) < (2 * d : ℤ) := by omega
        exact_mod_cast this
  
  let g : ℤ → ℤ := fun x => x + k - f x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per]; ring
  have hg_pos : ∀ x : ℤ, 1 ≤ g x := fun x => by dsimp only [g]; have := hf_le x; omega
  have hE_bound : 2 * (∑ i : Fin n, g (i.val : ℤ)) + (n : ℤ) ≤ 2 * (Gfull.edgeSet.ncard : ℤ) := by
    have h2e : 2 * Gfull.edgeSet.ncard = ∑ i : Fin n, #(Finset.univ.filter (Gfull.Adj (e i))) := by
      have hcard : Gfull.edgeSet.ncard = #Gfull.edgeFinset := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      rw [← Equiv.sum_comp e (fun u => Gfull.degree u)]
      apply Finset.sum_congr rfl; intro i _
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]; congr 1; ext u; simp
    
    let Fwd : Fin n → Finset V := fun i =>
      ((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))).image
        (fun t => v (i.val + (t + 1 : ℕ)))
    let Bwd : Fin n → Finset V := fun i =>
      ((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val - (t + 1 : ℕ))))).image
        (fun t => v (i.val - (t + 1 : ℕ)))
    have hper_deg : ∀ i : Fin n,
        #(Fwd i) + #(Bwd i) + 1 ≤ #(Finset.univ.filter (Gfull.Adj (e i))) := by
      intro i
      have hvi : v i.val = e i := by
        dsimp only [v]; congr 1; apply Fin.ext; dsimp only
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
      have hFsub : Fwd i ⊆ Finset.univ.filter (Gfull.Adj (e i)) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hvi]; exact (Finset.mem_filter.mp ht).2⟩
      have hBsub : Bwd i ⊆ Finset.univ.filter (Gfull.Adj (e i)) := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hvi]; exact (Finset.mem_filter.mp ht).2⟩
      have hAnt_mem : v (i.val + k) ∈ Finset.univ.filter (Gfull.Adj (e i)) := by
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hvi, hadj_iff i.val (i.val + k) (by omega) (le_refl _)]
        have := hf_le i.val; omega
      have hdisj_FB : Disjoint (Fwd i) (Bwd i) := by
        rw [Finset.disjoint_left]; intro u huF huB
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huF
        obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp huB
        have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hAnt_notF : v (i.val + k) ∉ Fwd i := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hAnt_notB : v (i.val + k) ∉ Bwd i := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp heq.symm) (by omega) (by omega)
        omega
      have hcard_union : #(insert (v (i.val + k)) (Fwd i ∪ Bwd i)) = #(Fwd i) + #(Bwd i) + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hAnt_notF, hAnt_notB]),
          Finset.card_union_of_disjoint hdisj_FB]
      rw [← hcard_union]
      exact Finset.card_le_card (Finset.insert_subset hAnt_mem (Finset.union_subset hFsub hBsub))
    have hFwd_card : ∀ i : Fin n, (#(Fwd i) : ℤ) = g i.val := by
      intro i
      have hinj : Set.InjOn (fun t : ℕ => v (i.val + (t + 1 : ℕ)))
          ((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) := by
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      rw [Finset.card_image_of_injOn hinj]
      have hbij : #((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) =
          (g i.val).toNat := by
        have hf_gt_i := hf_gt i.val
        have hf_le_i := hf_le i.val
        refine (Finset.card_bij (fun t _ => ((i.val + (t + 1 : ℕ)) - f i.val).toNat) ?_ ?_ ?_).trans
          (Finset.card_range (g i.val).toNat)
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have htr := Finset.mem_range.mp ht'.1
          have hge := (hadj_iff i.val (i.val + (t + 1 : ℕ)) (by omega) (by omega)).mp ht'.2
          exact Finset.mem_range.mpr (by dsimp only [g]; omega)
        · intro a ha b hb heq
          have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
          have har := Finset.mem_range.mp ha'.1; have hbr := Finset.mem_range.mp hb'.1
          have hga := (hadj_iff i.val (i.val + (a + 1 : ℕ)) (by omega) (by omega)).mp ha'.2
          have hgb := (hadj_iff i.val (i.val + (b + 1 : ℕ)) (by omega) (by omega)).mp hb'.2
          omega
        · intro m hm
          have hmr := Finset.mem_range.mp hm
          set t := (f i.val + m - i.val - 1).toNat
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [g] at hmr; omega), ?_⟩, ?_⟩
          · rw [hadj_iff i.val (i.val + (t + 1 : ℕ)) (by omega) (by dsimp only [g] at hmr; omega)]
            dsimp only [t]; omega
          · dsimp only [t]; omega
      rw [hbij]; have := hg_pos i.val; omega
    have hBwd_sum : ∑ i : Fin n, #(Bwd i) = ∑ i : Fin n, #(Fwd i) := by
      have hcardB : ∀ i : Fin n, #(Bwd i) =
          #((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val - (t + 1 : ℕ))))) := by
        intro i
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      have hcardF : ∀ i : Fin n, #(Fwd i) =
          #((Finset.range (k - 1)).filter (fun t => Gfull.Adj (v i.val) (v (i.val + (t + 1 : ℕ))))) := by
        intro i
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
        omega
      simp_rw [hcardB, hcardF, Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
      apply Finset.sum_congr rfl; intro t _
      let shift : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.val + n - (t + 1) % n) % n, Nat.mod_lt _ (by omega)⟩
          invFun := fun i => ⟨(i.val + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i => Fin.ext (by
            dsimp only
            have hi := i.isLt
            have hm := Nat.mod_lt (t + 1) (by omega : 0 < n)
            have h1 : ((i.val + n - (t + 1) % n) % n + (t + 1)) % n =
                ((i.val + n - (t + 1) % n) + (t + 1) % n) % n := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (i.val + n - (t + 1) % n), Nat.mod_mod]
            rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi])
          right_inv := fun i => Fin.ext (by
            dsimp only
            have hi := i.isLt
            have hm := Nat.mod_lt (t + 1) (by omega : 0 < n)
            have hmod : (i.val + (t + 1)) % n = (i.val + (t + 1) % n) % n := by
              rw [Nat.add_mod, Nat.add_mod i.val ((t + 1) % n), Nat.mod_mod]
            rw [hmod]
            by_cases hlt : i.val + (t + 1) % n < n
            · rw [Nat.mod_eq_of_lt hlt, show i.val + (t + 1) % n + n - (t + 1) % n = i.val + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hsub : (i.val + (t + 1) % n) % n = i.val + (t + 1) % n - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub, show i.val + (t + 1) % n - n + n - (t + 1) % n = i.val by omega,
                Nat.mod_eq_of_lt hi]) }
      refine Fintype.sum_equiv shift _ _ (fun i => ?_)
      have h1 : v ((shift i).val : ℤ) = v (i.val - (t + 1 : ℕ)) := by
        rw [hv_inj_mod]
        have hi := i.isLt
        have hm := Nat.mod_lt (t + 1) (by omega : 0 < n)
        have hlt_s : (shift i).val < n := (shift i).isLt
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        change (((i.val + n - (t + 1) % n) % n : ℕ) : ℤ) = _
        have hcast : (((i.val + n - (t + 1) % n) % n : ℕ) : ℤ) =
            ((i.val : ℤ) + (n : ℤ) - (((t + 1) % n : ℕ) : ℤ)) % (n : ℤ) := by
          rw [Int.natCast_emod]; congr 1; omega
        rw [hcast, show (i.val : ℤ) + (n : ℤ) - (((t + 1) % n : ℕ) : ℤ) =
            (n : ℤ) + ((i.val : ℤ) - (((t + 1) % n : ℕ) : ℤ)) by ring,
          Int.add_emod_left, Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have h2 : v ((shift i).val + (t + 1 : ℕ)) = v i.val := by
        rw [hv_inj_mod]
        have h1' := (hv_inj_mod _ _).mp h1
        rw [Int.add_emod, h1', ← Int.add_emod, sub_add_cancel]
      simp only [h1, h2, Gfull.adj_comm]
    have hsum_le : ∑ i : Fin n, (#(Fwd i) + #(Bwd i) + 1) ≤ 2 * Gfull.edgeSet.ncard := by
      rw [h2e]; exact Finset.sum_le_sum (fun i _ => hper_deg i)
    simp_rw [Finset.sum_add_distrib] at hsum_le
    rw [hBwd_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
    have hsum_z : (∑ i : Fin n, (#(Fwd i) : ℤ)) = ∑ i : Fin n, g i.val :=
      Finset.sum_congr rfl (fun i _ => hFwd_card i)
    have hcast : ((∑ i : Fin n, #(Fwd i) + ∑ i : Fin n, #(Fwd i) + n : ℕ) : ℤ) ≤
        ((2 * Gfull.edgeSet.ncard : ℕ) : ℤ) := Nat.cast_le.mpr hsum_le
    push_cast at hcast
    rw [hsum_z] at hcast
    linarith
  
  apply andrasfai_corner_orbit_contra hn2 hk1 (by omega) h5e f hf_per hf_gt hf_le hE_bound
  intro t h_t hht_gt hht_min hht_spec
  let A := (Finset.range k).image (fun j : ℕ => v (t + (j : ℤ)))
  have hinjA : Set.InjOn (fun j : ℕ => v (t + (j : ℤ))) (Finset.range k) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    have h := int_eq_of_emod_eq hn_pos_z ((hv_inj_mod _ _).mp hab) (by omega) (by omega)
    omega
  have hAcard : #A = k := by rw [Finset.card_image_of_injOn hinjA, Finset.card_range]
  have h50 := hGfull_H (A : Set V) (by rw [Set.ncard_coe_finset, hAcard]; omega)
  have h2A := two_mul_induce_edgeSet_ncard Gfull A
  have hdouble : ∑ u ∈ A, #(A.filter (Gfull.Adj u)) =
      2 * ∑ a ∈ Finset.range k, #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    rw [Finset.sum_image (fun a ha b hb h => hinjA ha hb h)]
    have hper : ∀ a ∈ Finset.range k, #(A.filter (Gfull.Adj (v (t + a)))) =
        #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) +
        #((Finset.range k).filter (fun b => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) := by
      intro a _
      have hbij : #(A.filter (Gfull.Adj (v (t + (a : ℤ))))) =
          #((Finset.range k).filter (fun b : ℕ => Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ))))) := by
        symm
        refine Finset.card_bij (fun (b : ℕ) _ => v (t + (b : ℤ))) ?_ ?_ ?_
        · intro b hb; have hb' := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb'.1, hb'.2⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          exact hinjA (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 heq
        · intro u hu; have hu' := Finset.mem_filter.mp hu
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu'.1
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, hu'.2⟩, rfl⟩
      rw [hbij]
      have hsplit : (Finset.range k).filter (fun b : ℕ => Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))) =
          (Finset.range k).filter (fun b : ℕ => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))) ∪
          (Finset.range k).filter (fun b : ℕ => b < a ∧ Gfull.Adj (v (t + (b : ℤ))) (v (t + (a : ℤ)))) := by
        ext b; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hb, hadj⟩
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact Or.inl ⟨hb, hlt, hadj⟩
          · exact (Gfull.loopless.irrefl _ hadj).elim
          · exact Or.inr ⟨hb, hgt, hadj.symm⟩
        · intro h; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h
          rcases h with ⟨hb, _, hadj⟩ | ⟨hb, _, hadj⟩
          · exact ⟨hb, hadj⟩
          · exact ⟨hb, hadj.symm⟩
      have hdisj : Disjoint ((Finset.range k).filter (fun b : ℕ => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ)))))
          ((Finset.range k).filter (fun b : ℕ => b < a ∧ Gfull.Adj (v (t + (b : ℤ))) (v (t + (a : ℤ))))) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib]
    have hsym : ∑ a ∈ Finset.range k, #((Finset.range k).filter (fun b => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) =
        ∑ b ∈ Finset.range k, #((Finset.range k).filter (fun a => b < a ∧ Gfull.Adj (v (t + b)) (v (t + a)))) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hsym]; ring
  have heA : (Gfull.induce (A : Set V)).edgeSet.ncard =
      ∑ a ∈ Finset.range k, #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    omega
  have hht_le : h_t ≤ t + k := by
    by_contra hgt; push Not at hgt
    have := hht_min (t + k) (by omega) hgt
    have := hf_gt (t + k); omega
  set L := (h_t - t).toNat
  have hL_le : L ≤ k := by omega
  have hL_eq : (L : ℤ) = h_t - t := by omega
  have htail0 : ∑ a ∈ Finset.range k \ Finset.range L,
      #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) = 0 := by
    apply Finset.sum_eq_zero; intro a ha
    have ha_ge : L ≤ a := by have := (Finset.mem_sdiff.mp ha).2; simp only [Finset.mem_range] at this; omega
    have ha_lt : a < k := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro b hb ⟨hab, hadj⟩
    have hb_lt := Finset.mem_range.mp hb
    have hge := (hadj_iff (t + a) (t + b) (by omega) (by omega)).mp hadj
    have hfa : t + k ≤ f (t + a) := hht_spec.trans (hf_mono h_t (t + a) (by omega))
    omega
  have houter : ∑ a ∈ Finset.range k,
      #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) =
      ∑ a ∈ Finset.range L,
        #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))) := by
    have h1 := (Finset.sum_union Finset.disjoint_sdiff (s₁ := Finset.range L) (s₂ := Finset.range k \ Finset.range L)
      (f := fun a => #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + a)) (v (t + b)))))).symm
    rw [Finset.union_sdiff_of_subset (Finset.range_mono hL_le)] at h1
    rw [← h1, htail0, add_zero]
  have heA_eq : ((Gfull.induce (A : Set V)).edgeSet.ncard : ℤ) =
      ∑ j ∈ Finset.range L, (t + k - f (t + (j : ℤ))) := by
    rw [heA, houter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro a ha
    have ha_lt : a < L := Finset.mem_range.mp ha
    have hfa_lt : f (t + a) < t + k := hht_min (t + a) (by omega) (by omega)
    have hfa_gt : t + a < f (t + a) := hf_gt (t + a)
    have hcnt : #((Finset.range k).filter (fun b => a < b ∧ Gfull.Adj (v (t + (a : ℤ))) (v (t + (b : ℤ))))) =
        (t + k - f (t + (a : ℤ))).toNat := by
      refine (Finset.card_bij (fun (b : ℕ) _ => ((t + (b : ℤ)) - f (t + (a : ℤ))).toNat) ?_ ?_ ?_).trans
        (Finset.card_range (t + k - f (t + (a : ℤ))).toNat)
      · intro b hb; have hb' := Finset.mem_filter.mp hb
        have hbr := Finset.mem_range.mp hb'.1
        have hge := (hadj_iff (t + a) (t + b) (by omega) (by omega)).mp hb'.2.2
        exact Finset.mem_range.mpr (by omega)
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := Finset.mem_filter.mp hb₁; have h2 := Finset.mem_filter.mp hb₂
        have h1r := Finset.mem_range.mp h1.1; have h2r := Finset.mem_range.mp h2.1
        have hg1 := (hadj_iff (t + a) (t + b₁) (by omega) (by omega)).mp h1.2.2
        have hg2 := (hadj_iff (t + a) (t + b₂) (by omega) (by omega)).mp h2.2.2
        omega
      · intro m hm; have hmr := Finset.mem_range.mp hm
        set b := (f (t + a) + m - t).toNat
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
        rw [hadj_iff (t + a) (t + b) (by omega) (by omega)]; dsimp only [b]; omega
    rw [hcnt]; omega
  rw [← heA_eq]
  exact_mod_cast h50

/-- The exact padded 11-site circulant, with any of its five isolate labels allowed. -/
lemma circulant (i j:Fin 16)(h:((( (#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0]:Array ℕ)[(i).val]?.getD 0).testBit (j).val)=true)):4≤(j.val%11+11-i.val%11)%11∧(j.val%11+11-i.val%11)%11<8:=by revert i j;decide +kernel
set_option maxHeartbeats 2500000 in
theorem sparseA4 {V:Type} [Fintype V] [DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Fin 16)
 (hom:∀u v,G.Adj u v → ((( (#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0]:Array ℕ)[(f u).val]?.getD 0).testBit (f v).val)=true)):
 ∃T:Finset V,T.card=Fintype.card V/2∧50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 by_contra! h
 have bad (S:Set V)(hs:2*S.ncard+1≥ Fintype.card V):50*(G.induce S).edgeSet.ncard> Fintype.card V^2:=by
  let X:=S.toFinset
  have sz:X.card=S.ncard:=by rw[←Set.ncard_coe_finset,show (X:Set V)=S from by simp[X]]
  have big:Fintype.card V/2≤ X.card:=by omega
  obtain ⟨T,sub,card⟩:=Finset.exists_subset_card_eq big
  have mono:(G.induce (T:Set V)).edgeSet.ncard≤(G.induce S).edgeSet.ncard:=by
   have h1:=two_mul_induce_edgeSet_ncard G T
   have h2:=two_mul_induce_edgeSet_ncard G X
   rw[show (X:Set V)=S from by simp[X]]at h2
   have hh:∑u∈T,(T.filter (G.Adj u)).card≤∑u∈X,(X.filter (G.Adj u)).card:=by
    calc
     _ ≤ ∑u∈T,(X.filter (G.Adj u)).card:=sum_le_sum (fun u _=> card_le_card (filter_subset_filter _ sub))
     _ ≤ _:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=> Nat.zero_le _)
   omega
  have z:=h T card;omega
 let phi:V→ Fin 11:=fun v=>⟨(f v).val%11,Nat.mod_lt _ (by decide)⟩
 exact not_hom_andrasfai G bad (fun H htri hb=> five_mul_edges_lt_sq H htri hb) 4 (by decide) phi (fun u v huv=> circulant (f u) (f v) (hom u v huv))
end ErdosA4Palette30

-- Credit: @gaogentleman-beep
-- Arbitrarily many paired shores in Erdős 128.
-- Problem: https://www.erdosproblems.com/128
-- Reduction by @damred: https://github.com/lefttosolve2/open-math-agents/pull/384092
-- Conventional result by Javier Núñez Gallego-Albertos, Spectral Inertia,
-- Linear Balance, and Structural Restrictions on Minimal Counterexamples,
-- section on arbitrary shores and antineighborhoods.
--
-- The arithmetic below adapts and reuses @Brian-Otten's three-pair proofs:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H2.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H4.lean
-- See also the edge boxes and cyclic quotas in PRs 376543 and 376761.
-- We keep the two largest minority shores, aggregating all other pairs
-- into two classes. A word sees at most the total majority mass f there.
-- Each tail majority vertex sees at most e tail minority vertices, even
-- when their total k exceeds e. This cap is crucial in the new k > e case.
-- In the four word cells the two bits select respectively the large/large,
-- small/large, large/small and small/small shores of the leading pairs.

namespace ErdosPairedMerged31
open Finset SimpleGraph
open scoped Classical

private def cost (x y z t a b c e f k o : ℕ) :=
  a*(b+x+z) + b*(y+t) + c*(e+x+y) + e*(z+t) + f*k +
    (o+f)*(x+y+z+t) + k*(x+z)

private def Demand (n x y z t a b c e f k o : ℕ) : Prop :=
  ∀ X Y Z T A B C E F K O : ℕ,
    X ≤ x ∧ Y ≤ y ∧ Z ≤ z ∧ T ≤ t ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ E ≤ e ∧
      F ≤ f ∧ K ≤ k ∧ O ≤ o ∧ K ≤ F ∧ (F = f ∨ F = 0) →
    n/2 ≤ X+Y+Z+T+A+B+C+E+F+K+O →
    n^2 < 50 * cost X Y Z T A B C E F (min e K) O

private def dir (i j : Fin 11) : Bool :=
  match i.val with
  | 4 => j == 5 || j == 0 || j == 2
  | 5 => j == 1 || j == 3
  | 6 => j == 7 || j == 0 || j == 1
  | 7 => j == 2 || j == 3
  | 8 => j == 9
  | 10 => decide (j.val < 4)
  | _ => false

private def cnt {V : Type} [Fintype V] (p : V → Fin 11) (i : Fin 11) : ℕ :=
  (univ.filter fun v => p v = i).card

private def Good {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11) : Prop :=
  (∀ v w, G.Adj v w → dir (p v) (p w) = true ∨ dir (p w) (p v) = true ∨
    ((p v).val < 4 ∧ (p w = 8 ∨ p w = 9)) ∨ ((p w).val < 4 ∧ (p v = 8 ∨ p v = 9))) ∧
  (∀ v, p v = 8 → (univ.filter fun w => p w = 9 ∧ G.Adj v w).card ≤ cnt p 7) ∧
  (∀ v, (p v).val < 4 → (univ.filter fun w => (p w = 8 ∨ p w = 9) ∧ G.Adj v w).card ≤ cnt p 8) ∧
  cnt p 5 ≤ cnt p 4 ∧ cnt p 7 ≤ cnt p 6 ∧ cnt p 9 ≤ cnt p 8 ∧ cnt p 7 ≤ cnt p 5

private abbrev Label (k : ℕ) := Option (Fin k × Bool) ⊕ (Fin k → Bool)

private def touch {k : ℕ} (u v : Label k) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
  | .inr w, .inl (some (i,a)) => w i=a
  | .inl (some (i,a)), .inr w => a=w i
  | _, _ => False

-- Pad by two empty coordinates so that both distinguished positions always exist.
private abbrev Board (I : Type) := Option (I × Bool) ⊕ (I → Bool)

private def padded {k : ℕ} : Label k → Board (Fin k ⊕ Bool)
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (.inl i, t))
  | .inr w => .inr (Sum.elim w (fun _ => false))

private def boardAdj {I : Type} (u v : Board I) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i = j ∧ a ≠ b
  | .inr w, .inl (some (i,a)) => w i = a
  | .inl (some (i,a)), .inr w => a = w i
  | _, _ => False

private lemma padAdj {k : ℕ} (u v : Label k) (h : touch u v) :
    boardAdj (padded u) (padded v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp [touch, padded, boardAdj] at h ⊢ <;> exact h

section
variable {I V : Type} [Fintype V]

private def orientBoard (s : I → Bool) : Board I → Board I
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (i, decide (t = s i)))
  | .inr w => .inr (fun i => decide (w i = s i))

private lemma orientAdj (s : I → Bool) (u v : Board I) (h : boardAdj u v) :
    boardAdj (orientBoard s u) (orientBoard s v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · exact True.intro
  · rcases h with ⟨rfl, h⟩
    simp only [orientBoard, boardAdj]
    refine ⟨True.intro, ?_⟩
    cases t <;> cases r <;> cases hs : s i <;> simp_all
  · simp [orientBoard, boardAdj, h]
  · exact True.intro
  · simp [orientBoard, boardAdj, h]

variable [Fintype I] [DecidableEq I]

private def shore (f : V → Board I) (i : I) (t : Bool) : Finset V :=
  univ.filter fun v => f v = .inl (some (i,t))

-- Arrange that the true shore is always at least as large as the false shore.
private lemma bigFirst (G : SimpleGraph V) (f : V → Board I)
    (hf : ∀ v w, G.Adj v w → boardAdj (f v) (f w)) :
    ∃ g : V → Board I, (∀ v w, G.Adj v w → boardAdj (g v) (g w)) ∧
      ∀ i, (shore g i false).card ≤ (shore g i true).card := by
  let s := fun i => decide ((shore f i false).card ≤ (shore f i true).card)
  let g := fun v => orientBoard s (f v)
  refine ⟨g, fun v w h => orientAdj s _ _ (hf v w h), ?_⟩
  intro i
  have rel (t : Bool) : shore g i t = shore f i (if t then s i else !(s i)) := by
    ext v
    simp only [shore, mem_filter, mem_univ, true_and, g]
    rcases f v with (_ | ⟨j,r⟩) | z
    · simp [orientBoard]
    · by_cases h : j = i
      · subst j
        cases t <;> cases r <;> cases hs : s i <;> simp [orientBoard, hs]
      · simp [orientBoard, h]
    · simp [orientBoard]
  rw [rel, rel]
  by_cases h : (shore f i false).card ≤ (shore f i true).card
  · simp [s, h]
  · simpa [s, h] using (le_of_not_ge h)

end

section
variable {I : Type} [DecidableEq I]

private def place (a b : I) : Board I → Fin 11
  | .inl none => 10
  | .inl (some (i,t)) =>
      if i = a then (if t then 4 else 5)
      else if i = b then (if t then 6 else 7)
      else if t then 8 else 9
  | .inr w =>
      if w a then (if w b then 0 else 2) else (if w b then 1 else 3)

private abbrev allowedTag (i j : Fin 11) : Prop :=
  dir i j = true ∨ dir j i = true ∨
    (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))

private lemma wordTag (a b : I) (w : I → Bool) (i : I) :
    allowedTag (place a b (.inl (some (i, w i)))) (place a b (.inr w)) := by
  by_cases ha : i = a
  · subst i
    simp only [place]
    split_ifs <;> decide
  by_cases hb : i = b
  · subst i
    simp only [place, if_neg ha]
    split_ifs <;> decide
  simp only [place, if_neg ha, if_neg hb]
  split_ifs <;> decide

private lemma placeAdj (a b : I) (u v : Board I) (h : boardAdj u v) :
    allowedTag (place a b u) (place a b v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · simp only [place]
    split_ifs <;> decide
  · rcases h with ⟨rfl, h⟩
    cases t <;> cases r <;> try contradiction
    all_goals simp only [place, Bool.false_eq_true, if_false, if_true]
    all_goals split_ifs <;> decide
  · subst t
    exact wordTag a b z i
  · simp only [place]
    split_ifs <;> decide
  · subst r
    have h' := wordTag a b w j
    unfold allowedTag at *
    tauto

set_option maxHeartbeats 1200000 in
private lemma decodePlace {a b : I} (hab : a ≠ b) (u : Board I) :
    (place a b u = 4 ↔ u = .inl (some (a,true))) ∧
    (place a b u = 5 ↔ u = .inl (some (a,false))) ∧
    (place a b u = 6 ↔ u = .inl (some (b,true))) ∧
    (place a b u = 7 ↔ u = .inl (some (b,false))) ∧
    (place a b u = 8 ↔ ∃ i, u = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b) ∧
    (place a b u = 9 ↔ ∃ i, u = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b) ∧
    ((place a b u).val < 4 ↔ ∃ w, u = .inr w) := by
  rcases u with (_ | ⟨i,t⟩) | w
  · simp [place]
  · by_cases ha : i = a
    · subst i
      cases t <;> simp [place, hab]
    by_cases hb : i = b
    · subst i
      cases t <;> simp [place, hab.symm]
    cases t <;> simp [place, ha, hb]
  · cases h : w a <;> cases j : w b <;> simp [place, h, j]

-- A word meets one shore per remaining pair, bounded by the union of the big shores.
variable {V : Type} [Fintype V] [Fintype I]
private lemma shoreBound (g : V → Board I)
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (s : Finset I) (w : I → Bool) :
    (s.biUnion fun i => shore g i (w i)).card ≤
      (s.biUnion fun i => shore g i true).card := by
  have disj : (s : Set I).PairwiseDisjoint (fun i => shore g i true) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have eq := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    exact hij (by simpa using eq)
  rw [card_biUnion disj]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  cases w i
  · exact big i
  · exact le_rfl

set_option maxHeartbeats 1800000 in
private lemma gatherPairs (G : SimpleGraph V) (g : V → Board I)
    (hg : ∀ v w, G.Adj v w → boardAdj (g v) (g w))
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (a b : I) (hab : a ≠ b)
    (hba : (shore g b false).card ≤ (shore g a false).card)
    (hmax : ∀ i, i ≠ a → (shore g i false).card ≤ (shore g b false).card) :
    ∃ p : V → Fin 11, Good G p := by
  let p := fun v => place a b (g v)
  let s := univ.filter fun i : I => i ≠ a ∧ i ≠ b
  have ds (v : V) := decodePlace hab (g v)
  have c4 : cnt p 4 = (shore g a true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).1]
  have c5 : cnt p 5 = (shore g a false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.1]
  have c6 : cnt p 6 = (shore g b true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.1]
  have c7 : cnt p 7 = (shore g b false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.2.1]
  have tag8 (v : V) : p v = 8 ↔ ∃ i, g v = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.1
  have tag9 (v : V) : p v = 9 ↔ ∃ i, g v = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.2.1
  have c8 : cnt p 8 = (s.biUnion fun i => shore g i true).card := by
    unfold cnt
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, tag8, mem_biUnion, s, shore]
    exact exists_congr fun _ => and_comm
  refine ⟨p, fun v w h => placeAdj a b _ _ (hg v w h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, ia, _⟩ := (tag8 v).mp hv
    rw [c7]
    refine le_trans (card_le_card ?_) (hmax i ia)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    obtain ⟨j, hj, _, _⟩ := (tag9 u).mp hu
    have e := hg v u h
    rw [hi, hj] at e
    have ij : i = j := e.1
    exact mem_filter.mpr ⟨mem_univ _, ij.symm ▸ hj⟩
  · intro v hv
    obtain ⟨w, hw⟩ := (ds v).2.2.2.2.2.2.mp hv
    rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s w)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    have put (i : I) (t : Bool) (hi : g u = .inl (some (i,t))) (ia : i ≠ a) (ib : i ≠ b) :
        u ∈ s.biUnion fun j => shore g j (w j) := by
      have e := hg v u h
      rw [hw, hi] at e
      have eq : w i = t := e
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, by rw [eq]; exact hi⟩
    rcases hu with h8 | h9
    · obtain ⟨i, hi, ia, ib⟩ := (tag8 u).mp h8
      exact put i true hi ia ib
    · obtain ⟨i, hi, ia, ib⟩ := (tag9 u).mp h9
      exact put i false hi ia ib
  · rw [c5, c4]
    exact big a
  · rw [c7, c6]
    exact big b
  · rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s (fun _ => false))
    intro v hv
    obtain ⟨i, hi, ia, ib⟩ := (tag9 v).mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · rw [c7, c5]
    exact hba
end

private lemma makeTags {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (f : V → Label k)
    (hf : ∀ v w, G.Adj v w → touch (f v) (f w)) : ∃ p : V → Fin 11, Good G p := by
  obtain ⟨g, hg, big⟩ := bigFirst G (fun v => padded (f v)) (fun v w h => padAdj _ _ (hf v w h))
  let size := fun i => (shore g i false).card
  obtain ⟨a, _, ha⟩ := exists_max_image univ size ⟨.inr false, mem_univ _⟩
  have hn : (univ.erase a).Nonempty := by
    by_cases e : Sum.inr false = a
    · exact ⟨.inr true, mem_erase.mpr ⟨by rw [← e]; simp, mem_univ _⟩⟩
    · exact ⟨.inr false, mem_erase.mpr ⟨e, mem_univ _⟩⟩
  obtain ⟨b, hb, htop⟩ := exists_max_image (univ.erase a) size hn
  exact gatherPairs G g hg big a b (mem_erase.mp hb).1.symm (ha b (mem_univ _))
    (fun i h => htop i (mem_erase.mpr ⟨h, mem_univ _⟩))

private lemma noTouchTriple {k : ℕ} :
    ∀ u v w : Label k, touch u v → touch v w → touch u w → False := by
  rintro ((_ | ⟨i,a⟩) | x) ((_ | ⟨j,b⟩) | y) ((_ | ⟨l,c⟩) | z) h₁ h₂ h₃
  all_goals simp only [touch] at h₁ h₂ h₃
  · cases a <;> cases b <;> cases c <;> simp_all
  · rcases h₁ with ⟨rfl, hab⟩
    exact hab (h₃.trans h₂.symm)
  · rcases h₃ with ⟨rfl, hac⟩
    exact hac (h₁.trans h₂)
  · rcases h₂ with ⟨rfl, hbc⟩
    exact hbc (h₁.symm.trans h₃)

-- The independent-set bound and the directed edge calculation are from
-- @iskamag's R2, which is imported by the target.
set_option maxHeartbeats 1200000 in
private lemma outerBound {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : V → Label k) (hf : ∀ v w, G.Adj v w → touch (f v) (f w))
    (p : V → Fin 11) (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    5 * (cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3) ≤ 2 * Fintype.card V := by
  classical
  have hTF : G.CliqueFree 3 := by
    by_contra h
    let φ := SimpleGraph.topEmbeddingOfNotCliqueFree h
    have edge (i j : Fin 3) (hij : i ≠ j) : G.Adj (φ i) (φ j) :=
      φ.map_adj_iff.mpr ((top_adj i j).mpr hij)
    exact noTouchTriple _ _ _ (hf _ _ (edge 0 1 (by decide)))
      (hf _ _ (edge 1 2 (by decide))) (hf _ _ (edge 0 2 (by decide)))
  have hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro S hs
    by_contra! h
    have hsz : Fintype.card V / 2 ≤ S.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq hsz
    apply bad
    refine ⟨T, hcard, ?_⟩
    have h₁ := ErdosA4Palette30.two_mul_induce_edgeSet_ncard G T
    have h₂ := ErdosA4Palette30.two_mul_induce_edgeSet_ncard G S.toFinset
    rw [Set.coe_toFinset] at h₂
    have hle : ∑ u ∈ T, (T.filter (G.Adj u)).card ≤
        ∑ u ∈ S.toFinset, (S.toFinset.filter (G.Adj u)).card :=
      (sum_le_sum (fun u _ => card_le_card (filter_subset_filter _ ht))).trans
        (sum_le_sum_of_subset ht)
    omega
  let D : Finset (Fin 11) := {0,1,2,3}
  let I := univ.filter fun v => p v ∈ D
  have none : ∀ i j : Fin 11, i ∈ D → j ∈ D →
      ¬ (dir i j = true ∨ dir j i = true ∨
       (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))) := by
    unfold D
    decide +kernel
  have hI : G.IsIndepSet (I : Set V) := by
    intro v hv w hw _ hvw
    exact none (p v) (p w) (mem_filter.mp hv).2 (mem_filter.mp hw).2 (hp.1 v w hvw)
  have hin := ErdosA4Palette30.five_mul_indep_lt_two_mul_card G hTF hH _ hI
  have heq : (I : Set V).ncard = cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 := by
    rw [Set.ncard_coe_finset]
    change (univ.filter fun v => p v ∈ D).card = _
    rw [← sum_card_fiberwise_eq_card_filter]
    change ∑ i ∈ D, cnt p i = _
    unfold D
    rw [sum_insert (show (0 : Fin 11) ∉ {1,2,3} by decide),
      sum_insert (show (1 : Fin 11) ∉ {2,3} by decide),
      sum_insert (show (2 : Fin 11) ∉ {3} by decide), sum_singleton]
    omega
  rw [heq] at hin
  exact hin.le

-- Count possible edges from their initial endpoint. A word sees at
-- most one side of each tail pair. A large-side tail vertex only
-- sees the opposite small side among the selected tail vertices.
private def perHead (u : Fin 11 → ℕ) (e : ℕ) (i : Fin 11) : ℕ :=
  if i.val < 4 then u 8
  else if i = 8 then min e (u 9)
  else ∑ j, if dir i j then u j else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma billTail (u : Fin 11 → ℕ) (e : ℕ) :
    (∑ i, u i * perHead u e i) ≤
      cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (min e (u 9)) (u 10) := by
  unfold cost
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply le_of_eq
  simp [Fin.sum_univ_succ, perHead, dir]
  ring

private lemma dirStart : ∀ i j : Fin 11, dir i j = true →
    ¬ i.val < 4 ∧ (i = 8 → j = 9) := by
  decide +kernel

-- Adapt the edge boxes of @Brian-Otten to individual neighbor sets.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma testTail {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2)
    (u : Fin 11 → ℕ) (hu : ∀ i, u i ≤ cnt p i)
    (hk : u 9 ≤ u 8) (hf : u 8 = cnt p 8 ∨ u 8 = 0)
    (hs : Fintype.card V / 2 ≤ ∑ i, u i) :
    (Fintype.card V)^2 < 50 * cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (u 6) (u 7) (u 8) (min (cnt p 7) (u 9)) (u 10) := by
  classical
  unfold cnt at hu
  choose B hB hsize using fun i => exists_subset_card_eq (hu i)
  have col {i : Fin 11} {x : V} (h : x ∈ B i) : p x = i :=
    (mem_filter.mp (hB i h)).2
  have hd : (↑(univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy => hij ((col hx).symm.trans (col hy))
  have hs' : Fintype.card V / 2 ≤ (univ.biUnion B).card := by
    rw [card_biUnion hd]
    simpa only [hsize] using hs
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq hs'
  have tagged (v : ↥(T : Set V)) : v.val ∈ B (p v.val) := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (ht v.property)
    rwa [col hi]
  let reach := fun (i : Fin 11) (v : V) =>
    if i.val < 4 then (B 8 ∪ B 9).filter (G.Adj v)
    else if i = 8 then (B 9).filter (G.Adj v)
    else univ.biUnion fun j => if dir i j then B j else ∅
  have reachDir (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : dir (p v.val) (p w.val) = true) : w.val ∈ reach (p v.val) v.val := by
    obtain ⟨h₀,h₁⟩ := dirStart _ _ h
    simp only [reach, if_neg h₀]
    by_cases h8 : p v.val = 8
    · rw [if_pos h8]
      have hw := tagged w
      rw [h₁ h8] at hw
      exact mem_filter.mpr ⟨hw,g⟩
    · rw [if_neg h8]
      refine mem_biUnion.mpr ⟨p w.val, mem_univ _, ?_⟩
      rw [if_pos h]
      exact tagged w
  have reachWord (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : (p v.val).val < 4 ∧ (p w.val = 8 ∨ p w.val = 9)) :
      w.val ∈ reach (p v.val) v.val := by
    simp only [reach, if_pos h.1]
    refine mem_filter.mpr ⟨mem_union.mpr ?_,g⟩
    have hw := tagged w
    rcases h.2 with h8 | h9
    · rw [h8] at hw
      exact .inl hw
    · rw [h9] at hw
      exact .inr hw
  let L : Finset (Sym2 V) := univ.biUnion fun i =>
    (B i).biUnion fun v => (reach i v).image fun w => s(v,w)
  have inL (v w : ↥(T : Set V)) (h : w.val ∈ reach (p v.val) v.val) :
      s(v.val,w.val) ∈ L :=
    mem_biUnion.mpr ⟨p v.val, mem_univ _, mem_biUnion.mpr
      ⟨v.val, tagged v, mem_image.mpr ⟨w.val,h,rfl⟩⟩⟩
  let emb := Sym2.map (fun v : ↥(T : Set V) => v.val)
  have hin : emb '' (G.induce (T : Set V)).edgeSet ⊆ (L : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ v w =>
      change s(v.val,w.val) ∈ L
      have g : G.Adj v.val w.val := he
      rcases hp.1 v.val w.val g with h | h | h | h
      · exact inL v w (reachDir v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachDir w v g.symm h)
      · exact inL v w (reachWord v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachWord w v g.symm h)
  have le : (G.induce (T : Set V)).edgeSet.ncard ≤ L.card := by
    have h := Set.ncard_le_ncard hin
    rw [Set.ncard_image_of_injective _ (show Function.Injective emb from
      Sym2.map.injective Subtype.val_injective), Set.ncard_coe_finset] at h
    exact h
  have bound (i : Fin 11) (v : V) (hv : v ∈ B i) :
      (reach i v).card ≤ perHead u (cnt p 7) i := by
    dsimp only [reach, perHead]
    by_cases hi : i.val < 4
    · rw [if_pos hi, if_pos hi]
      rcases hf with hf | hf
      · rw [hf]
        refine le_trans (card_le_card ?_) (hp.2.2.1 v (by rwa [col hv]))
        intro w hw
        obtain ⟨hu',g⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hu').imp (fun a => col a) (fun a => col a), g⟩
      · have h8 : B 8 = ∅ := card_eq_zero.mp ((hsize 8).trans hf)
        have h9 : B 9 = ∅ := card_eq_zero.mp ((hsize 9).trans (by omega))
        simp [h8,h9]
    · rw [if_neg hi, if_neg hi]
      by_cases h8 : i = 8
      · rw [if_pos h8, if_pos h8]
        refine le_min ?_ ?_
        · refine le_trans (card_le_card ?_) (hp.2.1 v ((col hv).trans h8))
          intro w hw
          obtain ⟨hw',g⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_univ _, col hw', g⟩
        · exact (card_filter_le ..).trans (hsize 9).le
      · rw [if_neg h8, if_neg h8]
        refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        by_cases h : dir i j = true <;> simp [h,hsize]
  have budget : L.card ≤ ∑ i, u i * perHead u (cnt p 7) i := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    refine card_biUnion_le.trans ((sum_le_sum fun v hv =>
      card_image_le.trans (bound i v hv)).trans ?_)
    simp [hsize]
  by_contra! h
  exact bad ⟨T, ht', (Nat.mul_le_mul_left 50 (le.trans (budget.trans (billTail u _)))).trans h⟩

set_option maxHeartbeats 1000000 in
private lemma boxes {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    Demand (Fintype.card V) (cnt p 0) (cnt p 1) (cnt p 2) (cnt p 3)
      (cnt p 4) (cnt p 5) (cnt p 6) (cnt p 7) (cnt p 8) (cnt p 9) (cnt p 10) := by
  intro X Y Z T A B C E F K O caps sz
  obtain ⟨hx,hy,hz,ht,ha,hb,hc,he,hf,hk,ho,hkf,hfull⟩ := caps
  apply testTail G p hp bad ![X,Y,Z,T,A,B,C,E,F,K,O]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact ht
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hk
    · exact ho
  · exact hkf
  · exact hfull
  · simpa [Fin.sum_univ_succ, add_assoc] using sz

-- Two leading pairs and a capped tail. The cyclic quotas and the two
-- walls follow the three-coordinate proofs cited above.
-- A request for r cells with capacity x+y can be split integrally.
private lemma splitCell {r x y : ℕ} (h : r ≤ x+y) :
    ∃ i j : ℕ, i ≤ x ∧ j ≤ y ∧ i+j=r := by
  refine ⟨min x r, r-min x r, min_le_left _ _, ?_, ?_⟩ <;> omega


-- Two factors of controlled weighted sum.
private lemma product_bound {n a b : ℕ} (h : 5*(2*a+b) ≤ 2*n) :
    50*a*b ≤ n^2 := by
  have hh := Nat.mul_le_mul h h
  zify at hh ⊢
  linarith only [hh, sq_nonneg (2*(a:ℤ)-b)]

-- Distribute a total of p vertices among the three smaller directions.
-- Cyclically permuting the counts gives an exact average, even if 3 ∤ p.
set_option maxHeartbeats 1500000 in
private lemma triples {n p a b c e f k : ℕ}
    (kb : k ≤ b) (ke : k ≤ e) (kp : p ≤ 3*k)
    (pn : 5*p ≤ n) (size : 2*(a+c+f+p) ≤ n)
    (h : ∀ i j l : ℕ, i ≤ b → j ≤ e → l ≤ k → p ≤ i+j+l →
      n^2 < 50*(a*i+c*j+f*l)) : False := by
  let i := p/3
  let j := (p+1)/3
  let l := p-i-j
  have hi : i ≤ k := by unfold i; omega
  have hj : j ≤ k := by unfold j; omega
  have hl : l ≤ k := by unfold l j i; omega
  have eq : p = i+j+l := by unfold l j i; omega
  have ha := h i j l (hi.trans kb) (hj.trans ke) hl (by omega)
  have hc := h j l i (hj.trans kb) (hl.trans ke) hi (by omega)
  have hf := h l i j (hl.trans kb) (hi.trans ke) hj (by omega)
  have mid : 3*n^2 < 50*p*(a+c+f) := by
    linarith only [ha, hc, hf, congrArg (fun u => u*(a+c+f)) eq]
  have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
    have h₀ : 10*p ≤ 3*n := by omega
    zify at h₀ pn ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
  linarith only [mid, sub, Nat.mul_le_mul_left p size]

-- When a full selection from the third direction is preferable, average
-- two choices for the rest. The second estimate averages two linear
-- upper bounds so that the resulting quadratic has a double root.
set_option maxHeartbeats 1500000 in
private lemma doubles {n q a c f k o : ℕ}
    (hk : 2*k ≤ q) (size : 2*(a+c+f+k+o+q) ≤ n)
    (branch : 10*q ≤ n ∨ (q ≤ f+o ∧ 5*(q+k) ≤ n))
    (h₁ : n^2 < 50*(a*q+f*k)) (h₂ : n^2 < 50*(c*q+f*k)) : False := by
  rcases branch with h | ⟨h, p⟩
  · have sub : 25*n*q ≤ 2*n^2+50*q^2 := by
      have h₀ : 5*q ≤ 2*n := by omega
      zify at h₀ h ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]
    linarith only [h₁, h₂, sub, Nat.mul_le_mul_left q size,
      Nat.mul_le_mul_left f hk, Nat.zero_le (q*o), Nat.zero_le (q*k)]
  · have ext : 2*(f+o)*k + q*q ≤ q*(f+o)+2*q*k := by
      zify at h hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hk)]
    have bound : 100*(a*q+c*q+2*f*k)+225*q^2 ≤ 60*n*q := by
      linarith only [ext, Nat.mul_le_mul_left q size, Nat.mul_le_mul_left q p,
        Nat.mul_le_mul_left q hk, Nat.zero_le (o*k)]
    zify at bound h₁ h₂
    linarith only [bound, h₁, h₂, sq_nonneg (15*(q:ℤ)-2*n)]

-- Comparing the other three orientations bounds the number W of
-- neighbours of the second direction left by the main selection.
set_option maxHeartbeats 3000000 in
private lemma exposure (N q b e L α m p x y z t l A B C D W : ℚ)
    (em : 0 ≤ e) (eb : e ≤ b) (ln : 0 ≤ l)
    (al : 0 < α) (defα : α = 2*N^2-b*L-e*(L+q-N))
    (qN : N ≤ q) (mL : m ≤ L) (sum : m+p ≤ 2*L) (Lq : L < q)
    (row : x+z = q+m) (other : y+t = q+p)
    (hA : 2*N^2 < b*m+e*A) (a₀ : A=y ∨ A+z=y+m)
    (hB : 2*N^2 < b*m+e*B) (b₀ : t ≤ B) (b₁ : B=t ∨ B+x=t+m)
    (hC : 2*N^2 < b*p+e*C) (c₀ : C=x ∨ C+t=x+p)
    (hD : 2*N^2 < b*p+e*D) (d₀ : D=z ∨ D+y=z+p)
    (w₀ : y ≤ W) (w₁ : W=y ∨ W+z+l=y+m) : e*W+α ≤ e*N := by
  have pair (u v : ℚ) (hu : 2*N^2 < b*m+e*u) (hv : 2*N^2 < b*p+e*v) :
      2*e*L+2*α+2*e*(q-N) < e*(u+v) := by
    linarith only [hu, hv, defα, mul_le_mul_of_nonneg_left sum (em.trans eb)]
  have reject (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v ≤ 2*L) : False := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  have ok (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v+W ≤ 2*L+q) : e*W+α ≤ e*N := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  rcases w₁ with hw | hw
  · rcases b₁ with hb | hb
    · have he : W+B+m ≤ 2*L+q := by linarith only [hw, hb, other, sum]
      linarith only [hB, defα, mul_le_mul_of_nonneg_left he em,
        mul_nonneg (sub_nonneg.mpr eb) (sub_nonneg.mpr mL)]
    · rcases c₀ with hc | hc
      · exact ok B C (pair B C hB hC) (by linarith only [hb, hc, hw, other, sum])
      · exact False.elim (reject B C (pair B C hB hC) (by linarith only [hb, hc, sum]))
  · have hz : z ≤ m := by linarith only [hw, w₀, ln]
    have hb : B=t := by
      rcases b₁ with h | h
      · exact h
      · linarith only [h, b₀, hz, row, mL, Lq]
    rcases d₀ with hd | hd
    · exact ok B D (pair B D hB hD) (by linarith only [hb, hd, hw, other, sum, ln])
    · exfalso
      apply reject A D (pair A D hA hD)
      rcases a₀ with ha | ha <;> linarith only [ha, hd, hz, sum]

-- The upper bound on W, combined with the two possible lower bounds
-- on c, rules out every value of the remaining row size.
set_option maxHeartbeats 4000000 in
private lemma balance (N q d b c e k m l W : ℚ)
    (np : 0 < N) (qp : N < q) (dp : N < d)
    (em : 0 ≤ e) (eb : e ≤ b) (ed : e ≤ d)
    (rel : b+e = q+d) (kl : 2*k ≤ q) (ll : 0 ≤ l)
    (ml : 2*(m+q)+d ≤ 5*N)
    (lm : l=m ∨ l+e=c) (le : l ≤ m)
    (conditions : (e ≤ q ∧ 2*N^2+e*q < (c+k+q)*q) ∨
      (q ≤ e ∧ 2*N^2 < (c+k)*q ∧ k+3*N ≤ 3*q))
    (main : 2*N^2 < b*(m-l)+(e+l)*W)
    (bound : e*W+(2*N^2-b*((5*N-d)/2-q)-e*((5*N-d)/2-N)) ≤ e*N) : False := by
  let L := (5*N-d)/2-q
  let w := d-N
  let r := q-N
  let α := 2*N^2-b*L-e*(L+q-N)
  let H := 2*N-e-L
  have wp : 0 ≤ w := sub_nonneg.mpr dp.le
  have rp : 0 ≤ r := sub_nonneg.mpr qp.le
  have hL : m ≤ L := by unfold L; linarith only [ml]
  have be : b = N+w/2+H := by unfold w H L; linarith only [rel]
  have hp : r ≤ 2*H := by unfold r H L; linarith only [rel, eb]
  have alpha : 2*α = w^2+w*r+2*(d-e)*r+2*r^2 := by
    unfold α L w r
    rw [show b = q+d-e by linarith only [rel]]
    ring
  have ap : 0 < α := by
    linarith only [alpha, mul_nonneg wp rp, mul_nonneg (sub_nonneg.mpr ed) rp,
      sq_nonneg r, sq_pos_of_pos (show 0 < w from sub_pos.mpr dp)]
  have bw : e*W+α ≤ e*N := by
    unfold α L
    linarith only [bound]
  have wn : W ≤ N := by
    by_contra! h
    linarith only [bw, ap, mul_le_mul_of_nonneg_left h.le em]
  have goal : 2*N^2+α < b*(m-l)+(e+l)*N := by
    linarith only [main, bw, mul_le_mul_of_nonneg_left wn ll]
  have bn : 2*N^2+α < b*(L-l)+(e+l)*N := by
    linarith only [goal, mul_le_mul_of_nonneg_left hL (em.trans eb)]
  have Np : 0 ≤ N := np.le
  rcases lm with h | h
  · rw [← h] at goal
    linarith only [goal, ap, mul_le_mul_of_nonneg_left (show e+l ≤ 2*N by
      unfold L at hL; linarith only [rel, eb, qp, h, hL]) Np]
  let u := L-l
  have up : 0 ≤ u := sub_nonneg.mpr (le.trans hL)
  have ul : u ≤ L := sub_le_self _ ll
  have basic : 2*N*H+2*α < (w+2*H)*u := by
    have hu : L-l = u := rfl
    rw [hu, be] at bn
    have hl : l = 2*N-e-H-u := by unfold u H; ring
    rw [hl] at bn
    linarith only [bn]
  have tangent : (2*N-2*r)*q ≤ 2*N^2 := by
    unfold r
    linarith only [sq_nonneg (q-N)]
  have pq : 0 < q := np.trans qp
  have lu : u+l=L := by unfold u; ring
  have Lw : 2*L+w+2*r=2*N := by unfold L w r; ring
  have rq : q=N+r := by unfold r; ring
  have Lh : H+e+L=2*N := by unfold H; ring
  rcases conditions with ⟨eq,hc⟩ | ⟨qe,hc,hk⟩
  · have cl : 2*N-2*r+e ≤ c+k+q := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ N+5*r-w := by
      linarith only [h, lu, Lw, rq, cl, kl]
    have uh : w ≤ 2*H := by unfold w H L; linarith only [eq]
    have un : u ≤ N := by linarith only [ul, Lw, wp, rp]
    linarith only [basic, alpha, mul_nonneg (sub_nonneg.mpr uh) (sub_nonneg.mpr un),
      mul_le_mul_of_nonneg_left ub wp, sq_nonneg (w-r), mul_nonneg (sub_nonneg.mpr ed) rp]
  · have cl : 2*N-2*r ≤ c+k := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ 9*r := by
      linarith only [h, lu, Lh, rq, cl, hk, hp]
    have un : 4*u ≤ 3*N := by
      have wr : r ≤ w := by unfold r w; linarith only [qe, ed]
      linarith only [ub, ul, Lw, wr]
    have ub₂ : u^2 ≤ 4*N*r := by
      linarith only [mul_le_mul ub un (by positivity) (by positivity),
        mul_nonneg Np rp]
    have al : (w+r)^2 ≤ 2*α := by
      have hh : w ≤ r+2*(d-e) := by unfold w r; linarith only [rel, eb]
      linarith only [alpha, mul_le_mul_of_nonneg_right hh rp]
    linarith only [basic, ub₂, al, sq_nonneg (u-2*(w+r)),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (show u ≤ N by linarith only [un, Np]))]

-- An exterior test takes b vertices in one direction, and j vertices
-- in a direction from the other pair. Leave the opposite corner intact.
private def Test (n d x y z b c : ℕ) : Prop :=
  ∀ j X Y Z : ℕ, j ≤ c → X ≤ x → Y ≤ y → Z ≤ z →
    x+y+z+d ≤ b+j+X+Y+Z → n^2 < 50*(b*(X+Z)+j*(X+Y))

private lemma row_size {n d q x y z t b c e : ℕ}
    (c₁ : Test n d x y z b c) (c₂ : Test n d z t x b e)
    (ord : e ≤ b) (ce : e ≤ c) (eq : b+e=q+d)
    (half : x+y+z+t+d = n/2) : q ≤ x+z := by
  by_contra! h
  let Y := min y (x+y+z+t-q)
  let T := x+y+z+t-q-Y
  have hc := c₁ e 0 Y 0 ce (Nat.zero_le _) (by unfold Y; omega) (Nat.zero_le _)
    (by unfold Y; omega)
  have he := c₂ e 0 T 0 le_rfl (Nat.zero_le _) (by unfold T Y; omega) (Nat.zero_le _)
    (by unfold T Y; omega)
  simp at hc he
  by_cases large : x+y+z+t ≤ q
  · have hy : Y=0 := by unfold Y; omega
    simp [hy] at hc
  have lo : 2*(2*e+Y+T) ≤ n := by unfold T Y; omega
  have ub : 32*e*(Y+T) ≤ n^2 := by
    have hh := Nat.mul_le_mul lo lo
    zify at hh ⊢
    linarith only [hh, sq_nonneg (2*(e:ℤ)-Y-T)]
  linarith only [hc, he, ub, Nat.zero_le (n^2)]

private lemma select_row {n d q x y z b c e m : ℕ}
    (test : Test n d x y z b c) (eq : b+e=q+d) (row : x+z=q+m)
    (l : ℕ) (hl : l ≤ m) (hc : e+l ≤ c) :
    n^2 < 50*(b*(m-l)+(e+l)*(y+(m-l-z))) := by
  let X := m-l-z
  let Z := m-l-X
  have hs : X+Z=m-l := by unfold Z X; omega
  have h := test (e+l) X y Z hc (by unfold X; omega) le_rfl (by unfold Z X; omega)
    (by omega)
  rw [hs, add_comm X y] at h
  exact h

-- Keep each truncated subtraction out of the larger inequality context.
private lemma spill (a b c : ℕ) :
    a + (b-c) = a ∨ a + (b-c) + c = a+b := by omega

private lemma spill_more (a b c l : ℕ) :
    a + (b-l-c) = a ∨ a + (b-l-c) + c + l = a+b := by omega

private lemma inc_cases (m c e : ℕ) (he : e ≤ c) :
    min m (c-e) = m ∨ min m (c-e)+e = c := by omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma lighter {n d q x y z t b c e m p k : ℕ}
    (xx : Test n d x y z b c) (zz : Test n d z t x b e)
    (yy : Test n d y x t b c) (tt : Test n d t z y b e)
    (ord : e ≤ b) (ce : e ≤ c) (ed : e ≤ d) (eq : b+e=q+d)
    (half : x+y+z+t+d=n/2) (row : x+z=q+m) (other : y+t=q+p) (mp : m ≤ p)
    (nn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  let l := min m (c-e)
  have lm : l ≤ m := min_le_left _ _
  have lc : e+l ≤ c := by clear * - ce; unfold l; omega
  let A := y+(m-z)
  let B := t+(m-x)
  let C := x+(p-t)
  let D := z+(p-y)
  let W := y+(m-l-z)
  have hA : n^2 < 50*(b*m+e*A) := by
    simpa [A] using select_row xx eq row 0 (Nat.zero_le _) (by simpa using ce)
  have hB : n^2 < 50*(b*m+e*B) := by
    simpa [B] using select_row zz eq ((add_comm z x).trans row) 0 (Nat.zero_le _) (by simp)
  have hC : n^2 < 50*(b*p+e*C) := by
    simpa [C] using select_row yy eq other 0 (Nat.zero_le _) (by simpa using ce)
  have hD : n^2 < 50*(b*p+e*D) := by
    simpa [D] using select_row tt eq ((add_comm t y).trans other) 0 (Nat.zero_le _) (by simp)
  have hW : n^2 < 50*(b*(m-l)+(e+l)*W) := select_row xx eq row l lm lc
  let N := (n : ℚ)/10
  let L := (5*N-d)/2-q
  let α := 2*N^2-b*L-e*(L+q-N)
  have np : 0 < N := by unfold N; positivity
  have qp : N < q := by
    have hn : (n : ℚ) < 10*(q:ℚ) := by exact_mod_cast nq
    unfold N
    linarith only [hn]
  have dp : N < d := by
    have hn : (n : ℚ) < 10*(d:ℚ) := by exact_mod_cast nd
    unfold N
    linarith only [hn]
  have em : (0 : ℚ) ≤ (e:ℚ) := by positivity
  have eb : (e : ℚ) ≤ b := by exact_mod_cast ord
  have de : (e : ℚ) ≤ d := by exact_mod_cast ed
  have rel : (b:ℚ)+e=(q:ℚ)+d := by exact_mod_cast eq
  have sum : (m:ℚ)+p ≤ 2*L := by
    have h : (2:ℚ)*((m:ℚ)+p+2*(q:ℚ)+d) ≤ n := by
      exact_mod_cast (show 2*(m+p+2*q+d) ≤ n by clear * - half row other; omega)
    unfold L N
    linarith only [h]
  have mL : (m:ℚ) ≤ L := by
    have h : (m:ℚ) ≤ p := by exact_mod_cast mp
    linarith only [sum, h]
  have al : 0 < α := by
    have alpha : 2*α = ((d:ℚ)-N)^2+((d:ℚ)-N)*(q-N)+2*(d-(e:ℚ))*(q-N)+2*((q:ℚ)-N)^2 := by
      unfold α L
      rw [show (b:ℚ)=q+(d:ℚ)-e by linarith only [rel]]
      ring
    linarith only [alpha, mul_nonneg (sub_nonneg.mpr dp.le) (sub_nonneg.mpr qp.le),
      mul_nonneg (sub_nonneg.mpr de) (sub_nonneg.mpr qp.le),
      sq_nonneg ((q:ℚ)-N), sq_pos_of_pos (sub_pos.mpr dp)]
  have scale (r s u : ℕ) (h : n^2 < 50*(b*r+s*u)) :
      2*N^2 < b*(r:ℚ)+s*(u:ℚ) := by
    have h' : (n:ℚ)^2 < 50*(b*(r:ℚ)+s*(u:ℚ)) := by exact_mod_cast h
    unfold N
    linarith only [h']
  have bw := exposure N q b e L α m p x y z t l A B C D W em eb (by positivity)
    al rfl qp.le mL sum (by unfold L; linarith only [dp, qp, np])
    (by exact_mod_cast row) (by exact_mod_cast other)
    (scale m e A hA) (by exact_mod_cast (spill y m z))
    (scale m e B hB) (by exact_mod_cast (show t ≤ B from Nat.le_add_right _ _))
    (by exact_mod_cast (spill t m x))
    (scale p e C hC) (by exact_mod_cast (spill x p t))
    (scale p e D hD) (by exact_mod_cast (spill z p y))
    (by exact_mod_cast (show y ≤ W from Nat.le_add_right _ _))
    (by exact_mod_cast (spill_more y m z l))
  refine balance N q d b c e k m l W np qp dp em eb de rel (by exact_mod_cast kq)
    (by positivity) (by unfold L at mL; linarith only [mL])
    (by exact_mod_cast (inc_cases m c e ce))
    (by exact_mod_cast lm) ?_ ?_ ?_
  · rcases alt with ⟨le,h⟩ | ⟨le,h,hk⟩
    · have h' : (n:ℚ)^2+50*(e:ℚ)*q < 50*((c:ℚ)+k+q)*q := by exact_mod_cast h
      left
      refine ⟨by exact_mod_cast le, ?_⟩
      unfold N
      linarith only [h']
    · have h' : (n:ℚ)^2 < 50*((c:ℚ)+k)*q := by exact_mod_cast h
      have hk' : (10:ℚ)*k+3*(n:ℚ) ≤ 30*(q:ℚ) := by exact_mod_cast hk
      right
      refine ⟨by exact_mod_cast le, ?_, ?_⟩
      · unfold N
        linarith only [h']
      · unfold N
        linarith only [hk']
  · have hs := scale (m-l) (e+l) W hW
    rw [Nat.cast_sub lm, Nat.cast_add] at hs
    exact hs
  · unfold α L at bw
    linarith only [bw]


-- Both uses of the threshold n/10 reduce to the same quadratic.
private lemma threshold {n d : ℕ} (h : 10*d ≤ n) :
    25*n*d ≤ 2*n^2+50*d^2 := by
  have h₀ : 5*d ≤ 2*n := by omega
  zify at h₀ h ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]

private lemma large {n d x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2) (ab : b ≤ a) (hb : d ≤ b) : n < 10*d := by
  have h₁ := demand x y z t d 0 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hb.trans ab, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  have h₂ := demand x y z t 0 d 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, hb, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  simp [cost] at h₁ h₂
  by_contra! h
  linarith only [h₁, h₂, threshold h, Nat.mul_le_mul_left d
    (show 2*(x+y+z+t+d) ≤ n by omega)]

private lemma mixed {n Q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (ce : e ≤ c) (kf : k ≤ f)
    (sz : a+c+f+o+k+Q=n/2) (room : n/2+Q ≤ x+y+z+t+b+e) :
    n^2 + 50*min e Q*(f+o) < 50*(c*Q+f*(min e k)+(f+o)*Q) := by
  have enough : Q ≤ min e Q+y+t := by
    by_contra! h
    have hh := demand x 0 z 0 0 b 0 0 0 0 0
      ⟨le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by omega)
    simp [cost] at hh
  obtain ⟨Y,T,hy,ht,hyt⟩ := splitCell (show Q-min e Q ≤ y+t by omega)
  have h : Y+T+min e Q = Q := by omega
  have hh := demand 0 Y 0 T a 0 c (min e Q) f k o
    ⟨Nat.zero_le _, hy, Nat.zero_le _, ht, le_rfl, Nat.zero_le _, le_rfl,
      min_le_left _ _, le_rfl, le_rfl, le_rfl, kf, Or.inl rfl⟩ (by omega)
  simp [cost] at hh
  linarith only [hh, Nat.mul_le_mul_right T ((min_le_left e Q).trans ce),
    congrArg (fun u => (c+f+o)*u) h]

private lemma no_small {n a c e f k o Q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (jk : k ≤ min e Q) : n < 10*Q := by
  by_contra! h
  linarith only [ca, cb, threshold h, Nat.mul_le_mul_left Q fit,
    Nat.mul_le_mul_right (f+o) jk, Nat.mul_le_mul_left k r, Nat.zero_le (o*k)]

private lemma alternatives {n a c e f k o Q q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (Qk : 2*k ≤ Q) (bottom : n < 10*Q)
    (hn : 0 < n) (qQ : Q ≤ q) :
    (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
    (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q) := by
  have cc := Nat.mul_le_mul_left c qQ
  have fk := Nat.mul_le_mul_right k (show f ≤ q by omega)
  rcases le_total e q with h | h
  · left
    refine ⟨h, ?_⟩
    have rect : (f+o)*Q+e*q ≤ (f+o)*min e Q+q*q := by
      by_cases le : e ≤ Q
      · rw [min_eq_left le]
        have rq : f+o ≤ q := r.trans qQ
        zify at rq h qQ ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr h),
          mul_le_mul_of_nonneg_left qQ (show 0 ≤ (f:ℤ)+o by positivity)]
      · rw [min_eq_right (show Q ≤ e by omega)]
        linarith only [Nat.mul_le_mul_right q h]
    linarith only [cb, cc, fk, rect]
  · rw [min_eq_right (qQ.trans h)] at cb
    right
    refine ⟨h, by linarith only [cb, cc, fk], ?_⟩
    have ub : 2*n^2+50*Q*k+50*Q^2 < 25*n*Q := by
      linarith only [ca, cb, Nat.mul_le_mul_left Q fit,
        Nat.mul_le_mul_right (f+o) Qk, Nat.zero_le (o*k)]
    apply le_of_mul_le_mul_left _ hn
    have sq : 20*n*Q ≤ n^2+100*Q^2 := by
      zify
      linarith only [sq_nonneg ((n:ℤ)-10*Q)]
    linarith only [sq, ub, Nat.mul_le_mul_right k bottom.le, Nat.mul_le_mul_left n qQ]

set_option maxHeartbeats 1500000 in
private lemma outside {n d q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2)
    (ab : b ≤ a) (eb : e ≤ b) (ce : e ≤ c) (ed : e ≤ d)
    (rel : b+e=q+d) (hn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  have xx : Test n d x y z b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand X Y Z t b 0 J 0 0 0 0
      ⟨hx,hy,hz,le_rfl,ab,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost] using hh
  have zz : Test n d z t x b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Z y X Y b 0 0 J 0 0 0
      ⟨hz,le_rfl,hx,hy,ab,Nat.zero_le _,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have yy : Test n d y x t b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Y X z Z 0 b J 0 0 0 0
      ⟨hy,hx,le_rfl,hz,Nat.zero_le _,le_rfl,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have tt : Test n d t z y b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand x Z Y X 0 b 0 J 0 0 0
      ⟨le_rfl,hz,hy,hx,Nat.zero_le _,le_rfl,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have flipped : y+x+t+z+d = n/2 := by clear * - half; omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (row_size xx zz eb ce rel half)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (row_size yy tt eb ce rel flipped)
  rcases le_total u v with h | h
  · exact lighter xx zz yy tt eb ce ed rel half hu hv h hn nq nd kq alt
  · exact lighter yy tt xx zz eb ce ed rel flipped hv hu h hn nq nd kq alt

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
private lemma innerCase (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (wall : 2*(x+y+z+t+e) ≤ n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  let d := n/2-(x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  let D := n - n/2 - (x+y+z+t)
  have eqD : x+y+z+t+D+n/2 = n := by unfold D; omega
  have ed : e ≤ d := by omega
  have dD : d ≤ D := by omega
  have deficit : a+c+f+o < n/2 := by
    by_contra! h
    have hh := demand 0 0 0 0 a 0 c 0 f 0 o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Or.inl rfl⟩ (by simpa using h)
    simp [cost] at hh
  let p := n/2-(a+c+f+o)
  have ep : a+c+f+o+p = n/2 := by unfold p; omega
  have sp : p+D = b+e+k := by omega
  have inner (i j l : ℕ) (ib : i ≤ b) (je : j ≤ e) (lk : l ≤ k) (sz : p ≤ i+j+l) :
      n^2 < 50*(a*i+c*j+f*l) := by
    have h := demand 0 0 0 0 a i c j f l o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, ib, le_rfl,
        je, le_rfl, lk, le_rfl, lk.trans kf, Or.inl rfl⟩ (by clear * - ep sz; omega)
    simp [cost] at h
    exact lt_of_lt_of_le h (by gcongr; exact min_le_right _ _)
  have hd : d ≤ b → n < 10*d := large demand half ab
  have sm (h : 10*D ≤ n) : b < d := by
    by_contra! hb
    have hh := hd hb
    omega
  have pn : 5*p ≤ n := by omega
  -- Unlike the three-pair case, the total k of the remaining minorities
  -- may exceed the second largest minority e. Each large-side vertex
  -- still has at most e neighbors on the small side of the tail.
  by_cases ke : k ≤ e
  case neg =>
    by_cases pk : p ≤ 3*e
    · exact triples eb le_rfl pk pn (by omega) (fun i j l hi hj hl =>
        inner i j l hi hj (by omega))
    by_cases full : p ≤ k+e
    · have hh := demand 0 0 0 0 a 0 c e f k o (by omega) (by omega)
      simp [cost, min_eq_left (show e ≤ k by omega)] at hh
      have h₀ : 10*p ≤ 3*n := by omega
      have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
        zify at h₀ pn ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
      linarith only [sub, hh, Nat.mul_le_mul_left (c+f) (show 3*e ≤ p by omega),
        Nat.mul_le_mul_left p (show 2*(c+f+p) ≤ n by omega)]
    let Q := p-k
    have eq : Q+k = p := by unfold Q; omega
    have nd := hd (by omega)
    have cb := mixed (Q := Q) demand ce kf (by omega) (by omega)
    rw [min_eq_left (show e ≤ k by omega), min_eq_left (show e ≤ Q by omega)] at cb
    have z₀ := product_bound (n := n) (a := Q) (b := c+f+o) (by omega)
    linarith only [cb, z₀, Nat.zero_le (e*o)]
  by_cases pk : p ≤ 3*k
  · exact triples (ke.trans eb) ke pk pn (by omega) inner
  let Q := p-k
  have eq : Q+k = p := by unfold Q; omega
  have Qk : 2*k ≤ Q := by omega
  have sz : a+c+f+o+k+Q=n/2 := by omega
  have fit : 2*(a+c+f+o+k+Q) ≤ n := by omega
  have ca : n^2 < 50*(a*Q+f*k) := by
    simpa using inner Q 0 k (by omega) (Nat.zero_le _) le_rfl (by omega)
  have low (qe : Q ≤ e) (hbr : 10*Q ≤ n ∨ (Q ≤ f+o ∧ 5*(Q+k) ≤ n)) : False := by
    have h₂ := inner 0 Q k (Nat.zero_le _) qe le_rfl (by omega)
    simp only [mul_zero, zero_add] at h₂
    exact doubles Qk (by omega) hbr ca h₂
  by_cases small : 10*D ≤ n
  · have hb := sm small
    exact low (by omega) (.inl (by omega))
  have cb := mixed (Q := Q) demand ce kf sz (by omega)
  rw [min_eq_right ke] at cb
  by_cases r : Q ≤ f+o
  · by_cases qe : Q ≤ e
    · exact low qe (.inr ⟨r, by omega⟩)
    rw [min_eq_left (show e ≤ Q by omega)] at cb
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ce
    have z₀ := product_bound (n := n) (a := Q) (b := f+o+k+v) (by omega)
    have cross : e*Q+k*(f+o) ≤ e*(f+o)+k*Q := by
      zify at ke r ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ke)]
    linarith only [cb, z₀, cross, Nat.zero_le (o*k), congrArg (fun s => s*Q) hv]
  have rq : f+o ≤ Q := by omega
  have bottom := no_small fit ca cb rq (le_min ke (by omega))
  -- The outer construction removes q vertices. At odd n this is one
  -- more than Q, because the construction starts on the opposite side.
  let q := b+e-d
  have rel : b+e=q+d := by unfold q; omega
  have nd : n < 10*d := by
    by_cases h : d ≤ b
    · exact hd h
    · omega
  have qQ : Q ≤ q := by omega
  have hn : 0 < n := by omega
  have alt := alternatives fit ca cb rq Qk bottom hn qQ
  exact outside demand half ab eb ce ed rel hn (by omega) nd (by omega) alt

-- x touches both chosen directions, y only the first, z only the second,
-- t neither. The two chosen directions do not meet each other.
private def Obstruction (n d x y z t a b : ℕ) : Prop :=
  ∀ i j X Y Z T : ℕ, i ≤ a → j ≤ b → X ≤ x → Y ≤ y → Z ≤ z → T ≤ t →
    x+y+z+t+d ≤ i+j+X+Y+Z+T → n^2 < 50 * (i*(X+Y)+j*(X+Z))

private lemma squares (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma cell {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hs : 2*(x+y+z+t+d) ≤ n) (hd : n < 10*d) (lower : 2*d ≤ x+y+z+t)
    (order : x ≤ t ∨ x < d) : 10*t < n := by
  by_cases hx : d ≤ x
  · have hxt : x ≤ t := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hx
    have hc := h d d r y z t ha hb (by omega) le_rfl le_rfl le_rfl (by omega)
    have h₀ : 2*(2*r+y+z+3*d) ≤ n := by omega
    have h₁ := Nat.mul_le_mul_left d h₀
    -- (10d-n)(15d-n) is nonnegative.
    have cross : 25*n*d ≤ 150*d^2+n^2 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show n ≤ 10*d by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show n ≤ 15*d by omega)
      nlinarith only [Nat.zero_le (u*v), congrArg (fun k => k*v) hu,
        congrArg (fun k => k*n) hv, congrArg (fun k => k*d) hv]
    nlinarith only [hc, h₁, cross]
  · let T := min t (x+y+z+t-d)
    let Y := min y (x+y+z+t-d-T)
    let Z := x+y+z+t-d-T-Y
    have hc := h d d 0 Y Z T ha hb (Nat.zero_le _)
      (by unfold Y; omega) (by unfold Z Y T; omega) (by unfold T; omega)
      (by unfold Z Y T; omega)
    have hyz : 0 < Y+Z := by
      by_contra! h₀
      have hY : Y = 0 := by omega
      have hZ : Z = 0 := by omega
      simp [hY, hZ] at hc
    have hh : 2*(Y+Z+2*d+t) ≤ n := by dsimp only [Z, Y, T] at hyz ⊢; omega
    by_contra! ht
    nlinarith only [hc, Nat.mul_le_mul_left d hh,
      Nat.mul_le_mul_left d ht, squares n (10*d)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma charge {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hx : 10*x < n) (hy : 10*y < n) (hz : 10*z < n)
    (hd : n < 10*d) (upper : 6*d ≤ n) :
    n^2 + 50*a^2 + 10*n*d < 50*d*(x+y+z) + 10*n*a := by
  have ha' : a < x+y := by
    by_contra! hc
    have ht := h (x+y) d 0 0 z t hc hb (Nat.zero_le _) (Nat.zero_le _)
      le_rfl le_rfl (by omega)
    nlinarith only [ht, Nat.mul_le_mul upper (show 10*z ≤ n by omega)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha'.le
  have he := h a d 0 r z t le_rfl hb (Nat.zero_le _) (by omega) le_rfl le_rfl (by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  have hxy : 5*(x+y) ≤ n := by omega
  nlinarith only [he, Nat.mul_le_mul_left w hxy, congrArg (fun k => k*a) hr,
    congrArg (fun k => k*(x+y)) hw, congrArg (fun k => k*n) hw]


-- The two complementary candidates delete d vertices in one of the
-- first two inner pairs. Use the larger of the two pair sums.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma algebra (n d s a b c e f k o : ℚ)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hd : n < 10*d)
    (fa : 0 ≤ f) (ka : 0 ≤ k) (oa : 0 ≤ o)
    (tot : s+a+b+c+e+f+k+o = n) (sl : 2*(s+d) ≤ n)
    (ab : b ≤ a) (ce : e ≤ c) (db : d ≤ b) (de : d ≤ e)
    (agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d < 150*d*s+10*n*(a+b+c+e))
    (h₁ : n^2+50*a*d < 50*(a*b+c*e+f*k))
    (h₂ : n^2+50*c*d < 50*(a*b+c*e+f*k)) : False := by
  let D := 10*d-n
  let M := a+b+c+e-4*d
  let L := n-2*(s+d)
  have dp : 0 ≤ D := by unfold D; linarith
  have mp : 0 ≤ M := by unfold M; linarith
  have lp : 0 ≤ L := by unfold L; linarith
  have ll : L ≤ n := by unfold L; linarith
  have sum4 : (a+b+c+e)^2 ≤ 4*(a^2+b^2+c^2+e^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (c-e), sq_nonneg (a+b-c-e)]
  have pow : 100*M^2+80*D*M+28*D^2+60*n*L+60*D*L < 4*n*D := by
    unfold M D L
    linarith only [agg, sum4]
  have bd : 7*D ≤ n := by
    by_contra! h
    linarith only [pow, mul_nonneg dp (sub_nonneg.mpr h.le), sq_nonneg M,
      mul_nonneg dp mp, mul_nonneg hn lp, mul_nonneg dp lp]
  have bm : 25*M ≤ n := by
    by_contra! h
    linarith only [pow, sq_nonneg (n-14*D), mul_nonneg dp mp,
      mul_nonneg hn lp, mul_nonneg dp lp, sq_nonneg n,
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 25*M+n by linarith)]
  have pair : 4*f*k ≤ (f+k+o)^2 := by
    linarith only [sq_nonneg (f-k), mul_nonneg oa (show 0 ≤ 2*f+2*k+o by linarith)]
  have upper : n^2*8 < 50*((4*d+M)*(2*d+M)+2*(f+k+o)^2) := by
    unfold M at bm ⊢
    rcases le_total (c+e) (a+b) with h | h
    · have hp : 0 ≤ 2*d-(a+b-(c+e)) := by linarith
      linarith only [h₁, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ab)]
    · have hp : 0 ≤ 2*d-(c+e-(a+b)) := by linarith
      linarith only [h₂, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ce)]
  have fk : f+k+o = n/5-3*D/10-M+L/2 := by unfold M D L; linarith
  have dd : d = (D+n)/10 := by unfold D; ring
  rw [fk, dd] at upper
  linarith only [upper, pow, mul_nonneg mp (sub_nonneg.mpr bm),
    mul_nonneg mp (sub_nonneg.mpr bd), mul_nonneg lp (sub_nonneg.mpr ll),
    sq_nonneg D, mul_nonneg hn dp, mul_nonneg hn mp, mul_nonneg hn lp,
    mul_nonneg dp lp, mul_nonneg mp lp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma outerCase (n d x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n) (half : x+y+z+t+d = n/2)
    (wall : n ≤ 2*(x+y+z+t+e))
    (ab : b ≤ a) (ce : e ≤ c) (eb : e ≤ b) (de : d ≤ e)
    (h₁ : Obstruction n d x z y t a c)
    (h₂ : Obstruction n d y x t z c b)
    (h₃ : Obstruction n d t y z x b e)
    (h₄ : Obstruction n d z t x y e a)
    (core₁ : n^2 < 50*(a*(b-d)+c*e+f*k))
    (core₂ : n^2 < 50*(a*b+c*(e-d)+f*k)) : False := by
  have da : d ≤ a := by omega
  have db : d ≤ b := by omega
  have dc : d ≤ c := by omega
  have lower : 2*d ≤ x+y+z+t := by omega
  have upper : 6*d ≤ n := by omega
  have sl : 2*(x+y+z+t+d) ≤ n := by omega
  have hd : n < 10*d := by
    by_contra! hk
    have hu := h₁ d 0 x z y t da (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have hv := h₃ d 0 t y z x db (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have cross : 25*n*d ≤ 2*n^2+50*d^2 := by
      zify at hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ 2*(n : ℤ)-5*d by linarith)]
    linarith only [hu, hv, cross, Nat.mul_le_mul_left d sl]
  have hxt : 10*x < n ∧ 10*t < n := by
    rcases le_total x t with h | h
    · have ht := cell h₁ da dc (by omega) hd (by omega) (.inl h)
      omega
    · have hx := cell h₃ db de (by omega) hd (by omega) (.inl h)
      omega
  have hyz : 10*y < n ∧ 10*z < n := by
    rcases le_total y z with h | h
    · have hz := cell h₂ dc db (by omega) hd (by omega) (.inl h)
      omega
    · have hy := cell h₄ de da (by omega) hd (by omega) (.inl h)
      omega
  have agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d <
      150*d*(x+y+z+t)+10*n*(a+b+c+e) := by
    linarith only [charge h₁ da dc hxt.1 hyz.2 hyz.1 hd upper,
      charge h₂ dc db hyz.1 hxt.1 hxt.2 hd upper,
      charge h₃ db de hxt.2 hyz.1 hyz.2 hd upper,
      charge h₄ de da hyz.2 hxt.2 hxt.1 hd upper]
  have hc : n^2+50*a*d < 50*(a*b+c*e+f*k) := by
    have he : a*b = a*(b-d)+a*d := by rw [← mul_add, Nat.sub_add_cancel db]
    linarith only [he, core₁]
  have he : n^2+50*c*d < 50*(a*b+c*e+f*k) := by
    have hm : c*e = c*(e-d)+c*d := by rw [← mul_add, Nat.sub_add_cancel de]
    linarith only [hm, core₂]
  exact algebra n d (x+y+z+t) a b c e f k o
    (by positivity) (by positivity) (by exact_mod_cast hd)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast tot) (by exact_mod_cast sl) (by exact_mod_cast ab)
    (by exact_mod_cast ce) (by exact_mod_cast db) (by exact_mod_cast de)
    (by exact_mod_cast agg) (by exact_mod_cast hc) (by exact_mod_cast he)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private lemma countAll (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  rcases le_total (2*(x+y+z+t+e)) n with wall | wall
  · exact innerCase n x y z t a b c e f k o tot ab ce kf eb alpha wall demand
  let d := n/2 - (x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  have de : d ≤ e := by omega
  refine outerCase n d x y z t a b c e f k o tot half wall ab ce eb de ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand X Z Y T i 0 j 0 0 0 0 (by omega) (by omega)
    simpa [cost] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Y X T Z 0 j i 0 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand T Y Z X 0 i 0 j 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Z T X Y j 0 0 i 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · have hh := demand 0 0 0 0 a (b-d) c e f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)
  · have hh := demand 0 0 0 0 a b c (e-d) f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)

end ErdosPairedMerged31

open ErdosPairedMerged31 Finset SimpleGraph

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem ErdosPairedMerged31.solve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → Label k), (∀v w,G.Adj v w→touch (f v) (f w))→∃T:Finset V,T.card=Fintype.card V/2∧50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  classical
  intro V _ G k f hf
  have adj : ∀ v w, G.Adj v w → touch (f v) (f w) := hf
  obtain ⟨p, hp⟩ := makeTags G f adj
  by_contra bad
  have tot : cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 + cnt p 4 + cnt p 5 +
      cnt p 6 + cnt p 7 + cnt p 8 + cnt p 9 + cnt p 10 = Fintype.card V := by
    have h : ∑ i, cnt p i = Fintype.card V := by
      unfold cnt
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h
  obtain ⟨ab, ce, kf, eb⟩ := hp.2.2.2
  exact countAll _ _ _ _ _ _ _ _ _ _ _ _ tot ab ce kf eb
    (outerBound G f adj p hp bad) (boxes G p hp bad)

open Finset SimpleGraph ErdosA4Palette30 ErdosPairedMerged31
open scoped Classical
noncomputable section
private def rows : Array (Array ℕ) := #[#[1920,1856,1696,1360,680,340,170,85,43,23,15],
  #[1792,1216,1696,1360,680,340,554,278,169,85,15],
  #[1568,1296,776,1156,642,385,1920,120,102,85,75],
  #[3840,3232,3168,2704,1352,774,660,330,177,105,23,15],
  #[3840,3264,2720,1680,2376,1348,562,270,177,77,43,23],
  #[7168,4672,4384,4240,2824,2692,2434,1128,1108,1074,897,113,15],
  #[7680,6416,2696,5188,1570,4304,2344,1316,706,277,153,71,43],
  #[7168,4864,2752,1472,2720,1360,4140,4124,2090,1046,553,277,195]]
private def nsite (i:Fin 8):ℕ:=(rows.getD i.val #[]).size
private def edge (i:Fin 8)(u v:Fin (nsite i)):Bool:=((rows.getD i.val #[]).getD u.val 0).testBit v.val
private def maps {V:Type}(K:SimpleGraph V)(i:Fin 8):Prop:=∃f:V→Fin (nsite i),∀u v,K.Adj u v→edge i (f u) (f v)=true
private def goal {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private def code (k:ℕ)(v:ℕ):Label k:=if h:v<2*k then .inl (some (⟨v/2,by omega⟩,v.testBit 0)) else if v<2*k+2^k then .inr (fun i=>(v-2*k).testBit i.val) else .inl none
private def A4 (v:Fin (nsite 0)):Fin 16:=⟨((#[0,1,10,2,9,3,8,4,7,5,6]:Array ℕ).getD v.val 0)%16,by omega⟩
private def P3 (v:Fin (nsite 2)):Label 3:=code 3 ((#[0,5,2,3,4,1,14,9,11,6,12]:Array ℕ).getD v.val 0)
private def P4 (v:Fin (nsite 5)):Label 4:=code 4 ((#[0,2,7,4,5,6,3,11,23,13,1,14,16]:Array ℕ).getD v.val 0)
private instance touchDec {k:Nat}(u v:Label k):Decidable (touch u v):=by
 rcases u with (_|⟨i,a⟩)|u <;> rcases v with (_|⟨j,b⟩)|v <;> unfold touch <;> infer_instance
private lemma a4ok:∀i j:Fin (nsite 0),edge 0 i j=true →
 (((#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0]:Array ℕ)[(A4 i).val]?.getD 0).testBit (A4 j).val)=true:=by decide +kernel
private lemma p3ok:∀i j:Fin (nsite 2),edge 2 i j=true→touch (P3 i) (P3 j):=by decide +kernel
private lemma p4ok:∀i j:Fin (nsite 5),edge 5 i j=true→touch (P4 i) (P4 j):=by decide +kernel
variable {V:Type}[Fintype V]
theorem ofFinite(G:SimpleGraph V)(ok:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2):goal G:=by
 obtain ⟨T,sz,pay⟩:=ok;refine ⟨T,?_,pay⟩;rw[Set.ncard_coe_finset,sz];omega
theorem andras(G:SimpleGraph V)(p:maps G 0):goal G:=by
 classical
 obtain ⟨f,hom⟩:=p
 exact ofFinite G (sparseA4 G (fun u=>A4 (f u)) (fun u v ed=>a4ok _ _ (hom u v ed)))
theorem three(G:SimpleGraph V)(p:maps G 2):goal G:=by
 obtain ⟨f,hom⟩:=p;apply ofFinite
 exact solve V G 3 (fun u=>P3 (f u)) (fun u v ed=>p3ok _ _ (hom u v ed))
theorem four(G:SimpleGraph V)(p:maps G 5):goal G:=by
 obtain ⟨f,hom⟩:=p;apply ofFinite
 exact solve V G 4 (fun u=>P4 (f u)) (fun u v ed=>p4ok _ _ (hom u v ed))
private def Case (i:Fin 8):Prop:=∀(W:Type)[Fintype W](G:SimpleGraph W),G.CliqueFree 3 →maps G i → goal G
/-- The non-Andrásfai eleven-site image. -/
def H1 : Prop := Case 1
/-- The Chvátal twelve-site image. -/
def H2 : Prop := Case 3
/-- The twelve-site image embedding in the Clebsch graph. -/
def H3 : Prop := Case 4
/-- The thirteen-site Ramsey image, with arbitrary unequal or empty fibres. -/
def H4 : Prop := Case 6
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R27_H1_R1.H2 :=by
 intro c1 c3 c4 c6 i hi W inst G tri h
 have hm:maps G i:=h
 change goal G
 fin_cases i
 · exact andras G hm
 · exact c1 W G tri hm
 · exact three G hm
 · exact c3 W G tri hm
 · exact c4 W G tri hm
 · exact four G hm
 · exact c6 W G tri hm
 · change 7<7 at hi
   omega
end

end OMA.R_Erdos128_erdos_128_R27_H1_R1_H2_R1
