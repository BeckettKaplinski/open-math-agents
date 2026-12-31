import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
/-!
# A sparse half after a quarter-size double odd-cycle transversal

For every finite triangle-free graph, if deleting at most a quarter of the
vertices leaves a bipartite graph and the individual reinsertion of any
deleted vertex keeps it bipartite, an actual floor-half spans at most n²/50
edges. The equivalent odd-cycle requirement is TWO marked vertices per
odd cycle, not a single ordinary transversal. No assumptions on order,
color class balance, components or internal edges of the deleted set are
needed. The two retained cases inherit all original ancestor hypotheses.

Proof: compare two colorings along paths to give one-sided incidence in
each bipartite core component. Trim the larger shores, unless their union is
already a large independent set. For balanced pairs with at most 30 percent
marked, three actual sets (avoiding a largest pair, using marked vertices
avoiding one large shore, and filling the smallest complementary shores)
give the stronger uniform bound 40000 e ≤ 799 n². No automated/external
numeric certificate is needed; all inequalities below are exact.

Credit: @damred for the paired-core argument and reinsertion bridge.
The prior large-independent-set criterion is due to Razborov (More about
sparse halves in triangle-free graphs); its finite Lean counting proof is
reused from the Andrásfai branch (incorporating work of @ashnewmanjones,
@iskamag, @bigdegenenergy and @damred). Mathlib supplies finite Mantel and
Boolean-coloring parity of a walk. This is not a solution to Erdős 128.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R2_H1_R1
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


end ErdosA4Palette30

/- Lossless fixed-size pipage rounding, extracted from the merged
@bigdegenenergy and @damred sparse-seed / pentagon-edit rounding argument.
We expose its exact requested-cardinality statement on an induced shore, so
the output avoids a marked separator even when the ambient order is odd. -/
namespace SeparatorRound32
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
end SeparatorRound32

/- # Edge counting for biclique cores with one-sided attachments
A marked set may have arbitrary internal triangle-free edges.
Finite graph Mantel uses the standard Mathlib Turán theorem. -/
namespace PairedCoreCount32
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def cnt (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
omit [DecidableEq V] in
theorem cnt_comm (A B : Finset V) : cnt G A B = cnt G B A := by
  classical
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : G.Adj a b
  · simp [hab,hab.symm]
  · have hba : ¬ G.Adj b a := fun h => hab h.symm
    simp [hab,hba]
theorem cnt_union {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cnt G (A∪B) C = cnt G A C + cnt G B C := by
  classical
  unfold cnt
  rw [Finset.sum_union h]
theorem cnt_square {A B : Finset V} (h : Disjoint A B) :
    cnt G (A∪B) (A∪B) = cnt G A A + 2 * cnt G B A + cnt G B B := by
  rw [cnt_union G h, cnt_comm G A (A ∪ B), cnt_comm G B (A ∪ B), cnt_union G h,
    cnt_union G h, cnt_comm G A B]
  omega
omit [DecidableEq V] in
theorem cnt_self (A:Finset V):cnt G A A=2*(G.induce (A:Set V)).edgeSet.ncard:=
  (SeparatorRound32.two_mul_induce G A).symm
omit [DecidableEq V] in
theorem cnt_zero {A B:Finset V} (h:∀x∈A,∀y∈B,¬G.Adj x y):cnt G A B=0:=by
  classical
  unfold cnt
  apply Finset.sum_eq_zero
  intro x hx
  have hc : B.filter (G.Adj x)=∅ := Finset.filter_eq_empty_iff.mpr (h x hx)
  rw[hc,Finset.card_empty]
theorem cnt_biUnion {K:Type} [Fintype K] (F:K→Finset V)
    (df:∀i j,i≠j→Disjoint (F i) (F j)) (X:Finset V):
    cnt G X (univ.biUnion F)=∑i,cnt G X (F i):=by
  classical
  rw[cnt_comm]
  unfold cnt
  rw[Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact cnt_comm G (F i) X
  · intro i _ j _ ne
    exact df i j ne
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mantel (G:SimpleGraph V) (tri:G.CliqueFree 3) (T:Finset V):4*(G.induce (T:Set V)).edgeSet.ncard≤ T.card^2:=by
 classical
 let H:=G.induce (T:Set V)
 have cl:H.CliqueFree (2+1):=SimpleGraph.CliqueFree.comap ⟨SimpleGraph.Copy.induce G _⟩ tri
 have e:=cl.card_edgeFinset_le
 let n:=Fintype.card (T:Set V)
 have mode:n%2<2:=Nat.mod_lt _ (by decide)
 change H.edgeFinset.card≤(n^2-(n%2)^2)*(2-1)/(2*2)+(n%2).choose 2 at e
 rw[Nat.choose_eq_zero_of_lt mode]at e
 simp only[Nat.reduceSub,mul_one,Nat.reduceMul,add_zero]at e
 change 4*H.edgeSet.ncard≤ T.card^2
 rw[←H.coe_edgeFinset,Set.ncard_coe_finset]
 have nEq:n=T.card:=Fintype.card_coe _
 have k:=Nat.div_mul_le_self (n^2-(n%2)^2) 4;rw[←nEq];omega
end PairedCoreCount32

/- # Balanced pairs as a core of a triangle-free graph
Shore labels need not carry all legal edges. Each marked vertex has neighbors
in at most one shore of each pair. The marked set itself is unrestricted.
-/
namespace PairedCoreFrame32
open Finset SimpleGraph PairedCoreCount32
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
private structure Frame (G:SimpleGraph V) (K:Type) [Fintype K] where
  D : Finset V
  block : K → Bool → Finset V
  sz : K → ℕ
  cards : ∀i b,(block i b).card=sz i
  sep : ∀i j b c,(i,b)≠(j,c)→Disjoint (block i b) (block j c)
  marked : ∀i b,Disjoint D (block i b)
  total : D.card+2*(∑i,sz i)=Fintype.card V
  adj : ∀i j b c x, x∈block i b → ∀y, y∈block j c → G.Adj x y → i=j ∧ b≠c
  oneSided : ∀x∈D,∀i,∃b,∀y∈block i b,¬G.Adj x y
namespace Frame
variable {G:SimpleGraph V} (p:Frame G K)
private noncomputable def side (o:K→Bool):Finset V:=univ.biUnion (fun i=>p.block i (o i))
theorem mem_side {o:K→Bool}{x:V}:x∈p.side o ↔ ∃i,x∈p.block i (o i):=by
  classical simp [side]
omit [DecidableEq V] in
theorem dif (o:K→Bool) (i j:K)(ne:i≠j):Disjoint (p.block i (o i)) (p.block j (o j)):=by
  apply p.sep
  exact fun h => ne (congrArg Prod.fst h)
theorem card_side (o:K→Bool):(p.side o).card=∑i,p.sz i:=by
  classical
  unfold side
  rw[Finset.card_biUnion]
  · simp_rw[p.cards]
  · intro i _ j _ ne
    exact p.dif o i j ne
theorem independent (o:K→Bool):∀x∈p.side o,∀y∈p.side o,¬G.Adj x y:=by
  intro x hx y hy a
  obtain ⟨i,hi⟩:= (p.mem_side).mp hx
  obtain ⟨j,hj⟩:= (p.mem_side).mp hy
  obtain ⟨rfl,ne⟩:=p.adj _ _ _ _ x hi y hj a
  exact ne rfl
theorem apart (o:K→Bool):Disjoint p.D (p.side o):=by
  apply Finset.disjoint_left.mpr
  intro x hx hs
  obtain ⟨i,hi⟩:=(p.mem_side).mp hs
  exact Finset.disjoint_left.mp (p.marked i (o i)) hx hi
theorem opposed : Disjoint (p.side (fun _=>false)) (p.side (fun _=>true)):=by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩:=(p.mem_side).mp hx
  obtain ⟨j,hj⟩:=(p.mem_side).mp hy
  exact Finset.disjoint_left.mp (p.sep i j false true (by simp)) hi hj
end Frame
end PairedCoreFrame32

/- # Two competing genuine floor-half trials on balanced paired cores
First choose only core vertices, or use marked vertices avoiding a largest core shore.
Both trials allow arbitrary missing edges and arbitrary triangle-free marked graph. -/
namespace PairedCoreFrame32.Frame
open Finset SimpleGraph PairedCoreCount32
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] (p:PairedCoreFrame32.Frame G K)
theorem trialCore (L:ℕ) (hL:L≤∑i,p.sz i) (j:K)(mx:∀i,p.sz i≤ p.sz j):
    ∃S:Finset V,S.card=(∑i,p.sz i)+L ∧ (G.induce (S:Set V)).edgeSet.ncard≤ p.sz j*L:=by
  classical
  let A:=p.side (fun _=>false)
  let C:=p.side (fun _=>true)
  have hc : L≤ C.card:=by rw[p.card_side];exact hL
  obtain ⟨X,hX,hx⟩:=Finset.exists_subset_card_eq hc
  have dis : Disjoint A X := Disjoint.mono_right hX p.opposed
  have half : (A∪X).card=(∑i,p.sz i)+L:=by rw[Finset.card_union_of_disjoint dis,p.card_side,hx]
  have zA : cnt G A A=0 := cnt_zero G (p.independent _)
  have zX : cnt G X X=0 := cnt_zero G (fun x xx y yy => p.independent _ x (hX xx) y (hX yy))
  have cross : cnt G X A ≤ p.sz j*L:=by
    unfold cnt
    calc ∑x∈X,(A.filter (G.Adj x)).card ≤ ∑_x∈X,p.sz j := by
           apply Finset.sum_le_sum
           intro x xx
           obtain ⟨i,hi⟩:=(p.mem_side).mp (hX xx)
           have sub:A.filter (G.Adj x)⊆p.block i false:=by
             intro y yy
             obtain ⟨ya,xy⟩:=Finset.mem_filter.mp yy
             obtain ⟨k,hk⟩:=(p.mem_side).mp ya
             obtain ⟨e,_⟩:=p.adj _ _ _ _ x hi y hk xy
             simpa [e] using hk
           exact le_trans (Finset.card_le_card sub) ((p.cards i false) ▸ mx i)
         _ = _ := by simp [hx,Nat.mul_comm]
  refine ⟨A∪X,half,?_⟩
  have q:=cnt_square G dis
  rw[cnt_self,zA,zX] at q
  omega
omit [DecidableEq V] in
theorem pairCount {X:Finset V} (hx:X⊆p.D) (i:K):
    cnt G X (p.block i false)+cnt G X (p.block i true)≤ X.card*p.sz i:=by
  classical
  unfold cnt
  rw[←Finset.sum_add_distrib]
  calc ∑x∈X,(((p.block i false).filter (G.Adj x)).card+((p.block i true).filter (G.Adj x)).card)
       ≤ ∑_x∈X,p.sz i := by
           apply Finset.sum_le_sum
           intro x xx
           obtain ⟨b,hb⟩:=p.oneSided x (hx xx) i
           cases b
           · rw[Finset.filter_false_of_mem hb,Finset.card_empty,zero_add]
             rw[←p.cards i true];exact Finset.card_filter_le _ _
           · rw[Finset.filter_false_of_mem hb,Finset.card_empty,add_zero]
             rw[←p.cards i false];exact Finset.card_filter_le _ _
       _ = _ := by simp
theorem cleanShore (j:K)(L:ℕ)(hL:2*L≤ p.D.card):
    ∃b,∃X:Finset V,X⊆p.D ∧ X.card=L ∧ ∀x∈X,∀y∈p.block j b,¬G.Adj x y:=by
  classical
  let F (b:Bool):Finset V:=p.D.filter (fun x=>∀y∈p.block j b,¬G.Adj x y)
  have allsub:p.D⊆F false∪F true:=by
    intro x xx
    obtain ⟨b,hb⟩:=p.oneSided x xx j
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xx,hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xx,hb⟩)
  have hD:=le_trans (Finset.card_le_card allsub) (Finset.card_union_le ..)
  have h:∃b,L≤(F b).card:=by
    by_cases h:L≤(F false).card
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩:=h
  obtain ⟨X,ss,hx⟩:=Finset.exists_subset_card_eq hb
  exact ⟨b,X,fun _ xx=>(Finset.mem_filter.mp (ss xx)).1,hx,
     fun _ xx=>(Finset.mem_filter.mp (ss xx)).2⟩
theorem trialMarked (tri:G.CliqueFree 3) (L:ℕ)(hL:2*L≤ p.D.card) (j:K):
    ∃S:Finset V,S.card=(∑i,p.sz i)+L ∧
      4*(G.induce (S:Set V)).edgeSet.ncard+2*(L*p.sz j) ≤ L^2+2*(L*∑i,p.sz i):=by
  classical
  obtain ⟨b,X,hX,hx,clean⟩:=p.cleanShore j L hL
  let o (i:K) : Bool := if i=j then b else
    if cnt G X (p.block i true)≤ cnt G X (p.block i false) then true else false
  let A:=p.side o
  have dis : Disjoint A X := Disjoint.mono_right hX (p.apart o).symm
  have zA:cnt G A A=0:=cnt_zero G (p.independent _)
  have bound:∀i,2*cnt G X (p.block i (o i)) + (if i=j then L*p.sz j else 0)≤ L*p.sz i:=by
    intro i
    by_cases e:i=j
    · subst i
      have z:cnt G X (p.block j b)=0:=cnt_zero G clean
      simp [o,z]
    · have h:=p.pairCount hX i
      rw[hx] at h
      by_cases h' : cnt G X (p.block i true)≤ cnt G X (p.block i false)
      · simp only[o,if_neg e,if_pos h',add_zero];omega
      · simp only[o,if_neg e,if_neg h',add_zero];omega
  have sums:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound i)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at sums
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at sums
  have c:cnt G X A=∑i,cnt G X (p.block i (o i)):=cnt_biUnion G _ (p.dif o) _
  rw[←c] at sums
  have m:=mantel G tri X
  rw[hx] at m
  have q:=cnt_square G dis
  rw[cnt_self,zA,cnt_self] at q
  refine ⟨A∪X,?_,by omega⟩
  rw[Finset.card_union_of_disjoint dis,p.card_side,hx]
end PairedCoreFrame32.Frame

/- # Unrestricted sparse halves beyond one-fifth deletion
For a balanced system of disjoint bipartite pairs, the winning half may
include marked vertices. This is different from separator avoidance.
If deletion of d vertices exposes such a core and d≤ n/2, one obtains
24 e ≤ d (2 n - d). With at most two nonempty pairs, 16 e ≤ d n.
A single pair has 16 e ≤ d² without d≤ n/2. -/
namespace PairedCoreFrame32.Frame
open Finset SimpleGraph
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] (p:PairedCoreFrame32.Frame G K)
theorem twoTrials (tri:G.CliqueFree 3) (d n B L:ℕ)
    (hd:d=p.D.card)(hn:n=Fintype.card V)(hB:B=∑i,p.sz i)(hL:L=d/2)(lb:L≤ B)
    (j:K)(mx:∀i,p.sz i≤ p.sz j):
    ∃S:Finset V,S.card=n/2 ∧
       24*(G.induce (S:Set V)).edgeSet.ncard≤ d*(2*n-d) ∧
       (B≤2*p.sz j → 16*(G.induce (S:Set V)).edgeSet.ncard≤ d*n):=by
  classical
  have tot:=p.total
  rw[←hd,←hn,←hB]at tot
  have l2:2*L≤ d:=by omega
  have corelim:L≤∑i,p.sz i:=hB ▸ lb
  obtain ⟨A,ca,ea⟩:=p.trialCore L corelim j mx
  obtain ⟨X,cx,ex⟩:=p.trialMarked tri L (hd ▸ l2) j
  rw[←hB]at ca cx ex
  have eval (T:Finset V) (ct:T.card=B+L)
      (e1:(G.induce (T:Set V)).edgeSet.ncard≤ p.sz j*L)
      (e2:4*(G.induce (T:Set V)).edgeSet.ncard+2*(L*p.sz j)≤ L^2+2*(L*B)):
      T.card=n/2 ∧ 24*(G.induce (T:Set V)).edgeSet.ncard≤ d*(2*n-d) ∧
       (B≤2*p.sz j → 16*(G.induce (T:Set V)).edgeSet.ncard≤ d*n):=by
    have right:2*n-d=4*B+d:=by omega
    have f:6*(G.induce (T:Set V)).edgeSet.ncard≤ L*(2*B+L):=by nlinarith only[e1,e2]
    have prod:=Nat.mul_le_mul l2 (Nat.add_le_add_left l2 (4*B))
    refine ⟨by omega,?_,?_⟩
    · rw[right]
      nlinarith only[f,prod]
    · intro a
      have m:=Nat.mul_le_mul_left L a
      have f2:4*(G.induce (T:Set V)).edgeSet.ncard≤ L*(B+L):=by nlinarith only[e2,m]
      have prod2:=Nat.mul_le_mul l2 (Nat.add_le_add_left l2 (2*B))
      rw[←tot];nlinarith only[f2,prod2]
  by_cases le:(G.induce (A:Set V)).edgeSet.ncard≤(G.induce (X:Set V)).edgeSet.ncard
  · exact ⟨A,eval A ca ea (by omega)⟩
  · exact ⟨X,eval X cx (by omega) ex⟩
theorem profile [Nonempty K] (tri:G.CliqueFree 3) (small:p.D.card/2≤∑i,p.sz i):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
       24*(G.induce (S:Set V)).edgeSet.ncard≤ p.D.card*(2*Fintype.card V-p.D.card):=by
  classical
  obtain ⟨j,_,mx⟩ := Finset.exists_max_image (Finset.univ:Finset K) p.sz Finset.univ_nonempty
  obtain ⟨T,ct,q,_⟩:=p.twoTrials tri _ _ _ _ rfl rfl rfl rfl small j (fun i=>mx i (by simp))
  exact ⟨T,ct,q⟩
theorem sparse [Nonempty K] (tri:G.CliqueFree 3)
    (cap:25*p.D.card*(2*Fintype.card V-p.D.card)≤12*(Fintype.card V)^2):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
       50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  let d:=p.D.card
  let B:=∑i,p.sz i
  have nt:d+2*B=Fintype.card V:=p.total
  have small:d/2≤ B:=by
    by_contra! h
    have hb:2*B< d:=by omega
    have k:2*Fintype.card V-p.D.card=d+4*B:=by change 2*Fintype.card V-d=d+4*B;omega
    rw[k,←nt]at cap
    change 25*d*(d+4*B)≤12*(d+2*B)^2 at cap
    have v:=Nat.mul_lt_mul_of_pos_left hb (show 0< d by omega)
    have w:=Nat.mul_le_mul_left (2*B) (Nat.le_of_lt hb)
    nlinarith only[cap,v,w]
  obtain ⟨S,hs,es⟩:=p.profile tri small
  exact ⟨S,hs,by nlinarith only[cap,es]⟩
theorem sparseTwo (tri:G.CliqueFree 3)(j:K)(mx:∀i,p.sz i≤ p.sz j)
    (two:(∑i,p.sz i)≤2*p.sz j)
    (cap:25*p.D.card≤8*Fintype.card V):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  have nt:=p.total
  have sm:p.D.card/2≤∑i,p.sz i:=by omega
  obtain ⟨S,hs,_,q⟩:=p.twoTrials tri _ _ _ _ rfl rfl rfl rfl sm j mx
  have eq:=q two
  have m:=Nat.mul_le_mul_right (Fintype.card V) cap
  exact ⟨S,hs,by nlinarith only[eq,m]⟩
theorem sparseOne (tri:G.CliqueFree 3)(j:K)(one:(∑i,p.sz i)=p.sz j)
    (cap:25*p.D.card^2≤8*(Fintype.card V)^2):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  let L:=p.D.card/2
  have l2:2*L≤ p.D.card:=by dsimp[L];omega
  obtain ⟨S,hs,q⟩:=p.trialMarked tri L l2 j
  have nt:=p.total
  have lq:=Nat.mul_le_mul l2 l2
  rw[one]at q
  exact ⟨S,by dsimp[L] at hs;omega,by nlinarith only[cap,q,lq]⟩
end PairedCoreFrame32.Frame

/- # Filling selected complementary shores, smallest pairs first. -/
namespace PairedCoreFrame32.Frame
open Finset SimpleGraph PairedCoreCount32
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] (p:PairedCoreFrame32.Frame G K)
private noncomputable def oppositeOn (I:Finset K):Finset V := I.biUnion (fun i=>p.block i true)
omit [DecidableRel G.Adj] in
theorem cardOpposite (I:Finset K):(p.oppositeOn I).card=∑i∈I,p.sz i:=by
  classical
  unfold oppositeOn
  rw[Finset.card_biUnion]
  · simp_rw[p.cards]
  · exact fun i _ j _ ne=>p.dif (fun _=>true) i j ne
omit [DecidableRel G.Adj] in
theorem oppSub (I:Finset K):p.oppositeOn I⊆p.side (fun _=>true):=by
  classical
  intro x hx
  obtain ⟨i,_,hxi⟩:=Finset.mem_biUnion.mp hx
  exact p.mem_side.mpr ⟨i,hxi⟩
theorem edgeToOpp {i:K}{x:V}(xx:x∈p.block i true):
    ((p.side (fun _=>false)).filter (G.Adj x)).card≤ p.sz i:=by
  classical
  rw[←p.cards i false]
  apply Finset.card_le_card
  intro y yy
  obtain ⟨ya,xy⟩:=Finset.mem_filter.mp yy
  obtain ⟨k,hk⟩:=p.mem_side.mp ya
  obtain ⟨e,_⟩:=p.adj _ _ _ _ x xx y hk xy
  simpa [e] using hk
theorem fillCost (X:Finset V)(sub:X⊆p.side (fun _=>true)):
    (p.side (fun _=>false) ∪ X).card=(∑i,p.sz i)+X.card ∧
    (G.induce ((p.side (fun _=>false) ∪ X:Finset V):Set V)).edgeSet.ncard =
      cnt G X (p.side (fun _=>false)):=by
  classical
  let A:=p.side (fun _=>false)
  have ds:Disjoint A X:=Disjoint.mono_right sub p.opposed
  have q:=cnt_square G ds
  have a:cnt G A A=0:=cnt_zero G (p.independent _)
  have x:cnt G X X=0:=cnt_zero G (fun v hv w hw=>p.independent _ v (sub hv) w (sub hw))
  rw[cnt_self,a,x]at q
  exact ⟨by rw[Finset.card_union_of_disjoint ds,p.card_side],by dsimp only[A] at q;omega⟩
theorem fillSelected (I:Finset K)(L b:ℕ)(hL:L≤∑i∈I,p.sz i)(mx:∀i∈I,p.sz i≤ b):
    ∃S:Finset V,S.card=(∑i,p.sz i)+L ∧ (G.induce (S:Set V)).edgeSet.ncard≤ b*L:=by
  classical
  obtain ⟨X,sx,cx⟩:=Finset.exists_subset_card_eq ((p.cardOpposite I) ▸ hL)
  have ⟨hs,e⟩:=p.fillCost X (sx.trans (p.oppSub I))
  refine ⟨_,hs.trans (congrArg _ cx),?_⟩
  rw[e];unfold cnt
  calc ∑x∈X,((p.side (fun _=>false)).filter (G.Adj x)).card≤∑_x∈X,b:=by
          apply Finset.sum_le_sum
          intro x xx
          obtain ⟨i,ii,xi⟩:=Finset.mem_biUnion.mp (sx xx)
          exact (p.edgeToOpp xi).trans (mx i ii)
       _=_:=by simp[cx,Nat.mul_comm]
theorem fillSpill (I:Finset K)(k:K)(nk:k∉I)(s L:ℕ)
    (hs:s=∑i∈I,p.sz i)(sl:s≤ L)(lb:L≤ s+p.sz k):
    ∃S:Finset V,S.card=(∑i,p.sz i)+L ∧ (G.induce (S:Set V)).edgeSet.ncard≤
       s^2+p.sz k*(L-s):=by
  classical
  let A:=p.side (fun _=>false)
  let Y:=p.oppositeOn I
  have cy:Y.card=s:=(p.cardOpposite I).trans hs.symm
  have sz:L-s≤(p.block k true).card:=by rw[p.cards];omega
  obtain ⟨X,sx,cx⟩:=Finset.exists_subset_card_eq sz
  have sb:Y∪X⊆p.side (fun _=>true):=by
    intro x xx
    rcases Finset.mem_union.mp xx with hy|hx
    · exact p.oppSub I hy
    · exact p.mem_side.mpr ⟨k,sx hx⟩
  have ds:Disjoint Y X:=by
    apply Finset.disjoint_left.mpr
    intro x xy xx
    obtain ⟨i,ii,xi⟩:=Finset.mem_biUnion.mp xy
    exact Finset.disjoint_left.mp (p.dif (fun _=>true) i k (fun e=>nk (e ▸ ii))) xi (sx xx)
  have ys:cnt G Y A≤ s^2:=by
    unfold cnt
    calc ∑x∈Y,(A.filter (G.Adj x)).card≤∑_x∈Y,s:=by
           apply Finset.sum_le_sum
           intro x xx
           obtain ⟨i,ii,xi⟩:=Finset.mem_biUnion.mp xx
           have bi: p.sz i≤∑j∈I,p.sz j := Finset.single_le_sum (f:=p.sz) (fun _ _=>Nat.zero_le _) ii
           exact (p.edgeToOpp xi).trans (hs ▸ bi)
         _ = _ := by simp[cy,pow_two]
  have xs:cnt G X A≤ p.sz k*(L-s):=by
    unfold cnt
    calc ∑x∈X,(A.filter (G.Adj x)).card≤∑_x∈X,p.sz k:=by
           apply Finset.sum_le_sum
           exact fun x xx=>p.edgeToOpp (sx xx)
         _ = _ := by simp[cx,Nat.mul_comm]
  have ⟨card,ed⟩:=p.fillCost (Y∪X) sb
  refine ⟨A∪(Y∪X),?_,?_⟩
  · rw[card,Finset.card_union_of_disjoint ds,cy,cx];omega
  · rw[ed,cnt_union G ds];exact Nat.add_le_add ys xs
end PairedCoreFrame32.Frame

/- # Exact homogeneous three-tenths argument for balanced paired cores
The normalized half has size H, with L selected vertices in excess of
one shore per pair. All constants are rational and all inequalities
are non-asymptotic, including the floor convention.
-/
namespace PairedCoreScalar32
theorem shoulder (h l B c:ℚ) (hp:0< h)(lp:0≤ l)(_bc:0≤ c)(total:B+l=h)
    (cap:10*l≤3*h) (bad:799*h^2<10000*c*l)
    (other:3196*h^2+20000*l*c<10000*l^2+20000*l*B):
    133*h<500*c ∧ 500*c<159*h ∧ h<4*l ∧ l+c≤ B:=by
  have H0:=hp.le
  have small:133*h<500*c:=by
    by_contra! no
    nlinarith only[bad,mul_nonneg (sub_nonneg.mpr no) lp,
      mul_nonneg H0 (sub_nonneg.mpr cap),sq_nonneg h]
  have big:500*c<159*h:=by
    by_contra! no
    have hu:125*l≤133*h:=by linarith
    have q:=mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr hu)
    have rr:=mul_nonneg lp (sub_nonneg.mpr no)
    have t:=congrArg (fun z:ℚ => l*z) total
    nlinarith only[other,q,rr,t,sq_nonneg h]
  have wide:h<4*l:=by
    by_contra! no
    nlinarith only[bad,mul_nonneg lp (sub_nonneg.mpr big.le),
      mul_nonneg (sub_nonneg.mpr no) H0,sq_nonneg h]
  exact ⟨small,big,wide,by linarith⟩
theorem lower (h l b:ℚ)(hp:0≤ h)(lp:0≤ l)(cap:10*l≤3*h)(bad:799*h^2<10000*b*l):
    133*h<500*b:=by
  by_contra! no
  nlinarith only[bad,mul_nonneg (sub_nonneg.mpr no) lp,mul_nonneg hp (sub_nonneg.mpr cap),sq_nonneg h]
theorem spill (h l B c b s:ℚ)(hp:0< h)(total:B+l=h)(coverage:s+b+c=B)
    (cap:10*l≤3*h)(bl:133*h<500*b)(bh:b≤ c)(ch:500*c<159*h)(ll:h<4*l):
    s≤ l ∧ l≤ s+b ∧ 10000*(s^2+b*(l-s))≤799*h^2:=by
  have s0:8*h≤125*s:=by linarith
  have s1:500*s≤109*h:=by linarith
  have sl:s≤ l:=by linarith
  have lb:l≤ s+b:=by linarith
  have bh2:500*b≤159*h:=by linarith
  have p:=mul_nonneg (sub_nonneg.mpr s0) (sub_nonneg.mpr s1)
  have q:=mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr bh2)
  have r:=mul_nonneg hp.le (sub_nonneg.mpr cap)
  have ss:=mul_nonneg hp.le (sub_nonneg.mpr s0)
  exact ⟨sl,lb,by nlinarith only[p,q,r,ss,sq_nonneg h]⟩
end PairedCoreScalar32

/- # The 30% marked-vertex theorem for balanced biclique cores
No requirement to avoid the marked set. Uses three actual integer halves
and exactly rational homogeneous inequalities; any missing legal core
edges and any triangle-free internal marked graph are allowed. -/
namespace PairedCoreFrame32.Frame
open Finset SimpleGraph PairedCoreCount32
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] (p:PairedCoreFrame32.Frame G K)
theorem robust [Nonempty K] (tri:G.CliqueFree 3)
    (cap:10*p.D.card≤3*Fintype.card V):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 40000*(G.induce (S:Set V)).edgeSet.ncard≤799*(Fintype.card V)^2:=by
  classical
  let d:=p.D.card
  let n:=Fintype.card V
  let B:=∑i,p.sz i
  let L:=d/2
  let H:=B+L
  have t:d+2*B=n:=p.total
  change 10*d≤3*n at cap
  have l2:2*L≤ d:=by dsimp[L];omega
  have hL:10*L≤3*H:=by dsimp[H,L];omega
  have sm:L≤ B:=by dsimp[L];omega
  have hcard:H=n/2:=by dsimp[H,L];omega
  have nt:2*H≤ n:=by omega
  by_cases zero:H=0
  · have ee:=SeparatorRound32.two_mul_induce G (∅:Finset V)
    simp only[Finset.sum_empty]at ee
    exact ⟨∅,by simp;omega,by omega⟩
  have hp:0< H:=Nat.pos_of_ne_zero zero
  by_contra! hh
  have bad (S:Finset V)(hs:S.card=B+L):799*H^2<10000*(G.induce (S:Set V)).edgeSet.ncard:=by
    have cs:S.card=Fintype.card V/2:=hs.trans hcard
    have rr:=hh S cs
    change 799*n^2<40000*(G.induce (S:Set V)).edgeSet.ncard at rr
    have m:=Nat.mul_le_mul nt nt
    nlinarith only[rr,m]
  obtain ⟨j,_,mx⟩:=Finset.exists_max_image (Finset.univ:Finset K) p.sz Finset.univ_nonempty
  let c:=p.sz j
  obtain ⟨A,ca,ea⟩:=p.trialCore L sm j (fun i=>mx i (by simp))
  obtain ⟨X,cx,ex⟩:=p.trialMarked tri L l2 j
  change (G.induce (A:Set V)).edgeSet.ncard≤ c*L at ea
  change 4*(G.induce (X:Set V)).edgeSet.ncard+2*(L*c) ≤ L^2+2*(L*B) at ex
  have hca:799*H^2<10000*c*L:=by nlinarith only[bad A ca,ea]
  have hcb:3196*H^2+20000*L*c<10000*L^2+20000*L*B:=by nlinarith only[bad X cx,ex]
  have tot':B+L=H:=rfl
  have ⟨_,qcu,ql,qr⟩:=PairedCoreScalar32.shoulder H L B c (by exact_mod_cast hp)
      (by positivity) (by positivity) (by exact_mod_cast tot') (by exact_mod_cast hL)
      (by exact_mod_cast hca) (by exact_mod_cast hcb)
  have cu:500*c<159*H:=by exact_mod_cast qcu
  have ll:H<4*L:=by exact_mod_cast ql
  have lr:L+c≤ B:=by exact_mod_cast qr
  let E:Finset K:=univ.erase j
  have es:(∑i∈E,p.sz i)+c=B:=Finset.sum_erase_add _ _ (by simp)
  have eN:E.Nonempty:=by
    by_contra! no
    have ez:E=∅:=no
    rw[ez,Finset.sum_empty,zero_add]at es;omega
  obtain ⟨k,ke,km⟩:=Finset.exists_max_image E p.sz eN
  let b:=p.sz k
  have bc:b≤ c:=mx k (by simp)
  have ls:L≤∑i∈E,p.sz i:=by omega
  obtain ⟨Z,cz,ez⟩:=p.fillSelected E L b ls km
  have bz:799*H^2<10000*b*L:=by nlinarith only[bad Z cz,ez]
  have qb:=PairedCoreScalar32.lower (H:ℚ) L b (by positivity) (by positivity)
    (by exact_mod_cast hL) (by exact_mod_cast bz)
  have bl:133*H<500*b:=by exact_mod_cast qb
  let I:=E.erase k
  let s:=∑i∈I,p.sz i
  have si:s+b=∑i∈E,p.sz i:=Finset.sum_erase_add _ _ ke
  have sc:s+b+c=B:=by omega
  have ⟨s1,s2,q⟩:=PairedCoreScalar32.spill H L B c b s (by exact_mod_cast hp)
      (by exact_mod_cast tot') (by exact_mod_cast sc) (by exact_mod_cast hL)
      (by exact_mod_cast bl) (by exact_mod_cast bc) (by exact_mod_cast cu) (by exact_mod_cast ll)
  have sl:s≤ L:=by exact_mod_cast s1
  have lb:L≤ s+p.sz k:=by exact_mod_cast s2
  obtain ⟨W,cw,ew⟩:=p.fillSpill I k (by simp[I]) s L rfl sl lb
  have ee:10000*(s^2+b*(L-s))≤799*H^2:=by exact_mod_cast (show 10000*((s:ℚ)^2+(b:ℚ)*((L-s:ℕ):ℚ))≤799*(H:ℚ)^2 by simpa [Nat.cast_sub sl] using q)
  have bw:=bad W cw
  change (G.induce (W:Set V)).edgeSet.ncard≤ s^2+b*(L-s) at ew
  omega
theorem thirty [Nonempty K] (tri:G.CliqueFree 3)(cap:10*p.D.card≤3*Fintype.card V):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨S,cs,es⟩:=p.robust tri cap
  exact ⟨S,cs,by omega⟩
end PairedCoreFrame32.Frame

/- # Trimming arbitrary bipartite pairs, preserving exact cardinalities
The removed surplus cores are not required to be empty. Any vertex
of the graph has a clean side in every complete bipartite pair by
triangle-freeness, even if the vertex is not originally in the core. -/
namespace PairedCoreTrim32
open Finset SimpleGraph PairedCoreFrame32
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
private structure Core (G:SimpleGraph V) (K:Type) where
  B : K→Bool→Finset V
  sep : ∀i j b c,(i,b)≠(j,c)→Disjoint (B i b) (B j c)
  channels : ∀i j b c x,x∈B i b → ∀y,y∈B j c → G.Adj x y → i=j ∧ b≠c
namespace Core
variable {G:SimpleGraph V} (p:Core G K)
private noncomputable def area (o:K→Bool):Finset V:=univ.biUnion (fun i=>p.B i (o i))
private noncomputable def vertices :Finset V:=p.area (fun _=>false) ∪ p.area (fun _=>true)
private noncomputable def outside :Finset V:=p.verticesᶜ
private def mn (i:K):ℕ:=min (p.B i false).card (p.B i true).card
private def mx (i:K):ℕ:=max (p.B i false).card (p.B i true).card
omit [Fintype V] in
theorem areaMem {o:K→Bool}{x:V}:x∈p.area o ↔ ∃i,x∈p.B i (o i):=by classical simp[area]
omit [Fintype V] in
theorem areaCard (o:K→Bool):(p.area o).card=∑i,(p.B i (o i)).card:=by
  classical
  unfold area
  apply Finset.card_biUnion
  exact fun i _ j _ ne =>p.sep i j _ _ (fun e=>ne (congrArg Prod.fst e))
omit [Fintype V] in
theorem areaSep :Disjoint (p.area (fun _=>false)) (p.area (fun _=>true)):=by
  apply Finset.disjoint_left.mpr
  intro x xx yy
  obtain ⟨i,hi⟩:=p.areaMem.mp xx;obtain ⟨j,hj⟩:=p.areaMem.mp yy
  exact Finset.disjoint_left.mp (p.sep i j false true (by simp)) hi hj
theorem splitCard:p.outside.card+(∑i,p.mn i)+(∑i,p.mx i)=Fintype.card V:=by
  classical
  have si:(∑i,p.mn i)+(∑i,p.mx i)=(p.vertices).card:=by
    unfold vertices
    rw[Finset.card_union_of_disjoint p.areaSep,p.areaCard,p.areaCard,
       ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact min_add_max .. 
  rw[Nat.add_assoc,si];exact Finset.card_compl_add_card _
omit [Fintype K] in
theorem fullAvoid (tri:G.CliqueFree 3)
    (full:∀i x,x∈p.B i false → ∀y,y∈p.B i true → G.Adj x y):
    ∀x:V,∀i,∃b,∀y∈p.B i b,¬G.Adj x y:=by
  classical
  intro x i
  by_cases h:∀y∈p.B i false,¬G.Adj x y
  · exact ⟨false,h⟩
  · push Not at h
    obtain ⟨z,hz,xz⟩:=h
    refine ⟨true,?_⟩
    intro y yy xy
    exact ErdosA4Palette30.not_adj_of_cliqueFree_three tri xz (full i z hz y yy) xy
omit [Fintype V] in
theorem bigIndependent:∃S:Finset V,S.card=∑i,p.mx i ∧ ∀x∈S,∀y∈S,¬G.Adj x y:=by
  classical
  let o (i:K):Bool:= decide ((p.B i false).card≤(p.B i true).card)
  refine ⟨p.area o,?_,?_⟩
  · rw[p.areaCard];apply Finset.sum_congr rfl
    intro i _
    by_cases h:(p.B i false).card≤(p.B i true).card
    · simp[o,h,mx]
    · simp[o,h,mx,max_eq_left (Nat.le_of_not_ge h)]
  · intro x xx y yy a
    obtain ⟨i,hi⟩:=p.areaMem.mp xx;obtain ⟨j,hj⟩:=p.areaMem.mp yy
    obtain ⟨rfl,ne⟩:=p.channels _ _ _ _ x hi y hj a
    exact ne rfl
omit [Fintype V] [Fintype K] [DecidableEq V] in
theorem canTrim (i:K)(b:Bool):∃S⊆p.B i b,S.card=p.mn i:=by
  apply Finset.exists_subset_card_eq
  cases b
  · exact min_le_left .. 
  · exact min_le_right ..
private noncomputable def trim : Core G K where
  B i b := (p.canTrim i b).choose
  sep i j b c ne := Disjoint.mono (p.canTrim i b).choose_spec.1 (p.canTrim j c).choose_spec.1 (p.sep i j b c ne)
  channels i j b c x xx y yy a := p.channels i j b c x ((p.canTrim i b).choose_spec.1 xx)
     y ((p.canTrim j c).choose_spec.1 yy) a
omit [Fintype V] [Fintype K] [DecidableEq V] in
theorem trimCard (i:K)(b:Bool):(p.trim.B i b).card=p.mn i:=(p.canTrim i b).choose_spec.2
theorem trimTotal:p.trim.outside.card+2*(∑i,p.mn i)=Fintype.card V:=by
  have eq:=p.trim.splitCard
  have small:∀i,p.trim.mn i=p.mn i:=by intro i;simp[mn,p.trimCard]
  have big:∀i,p.trim.mx i=p.mn i:=by intro i;simp[mx,p.trimCard]
  simp_rw[small,big]at eq
  omega
private noncomputable def asFrame (one:∀x:V,∀i,∃b,∀y∈p.B i b,¬G.Adj x y):Frame G K where
  D:=p.trim.outside
  block:=p.trim.B
  sz:=p.mn
  cards:=p.trimCard
  sep:=p.trim.sep
  marked:=by
    intro i b
    apply Finset.disjoint_left.mpr
    intro x xx hx
    have non:x∉p.trim.vertices:=Finset.mem_compl.mp xx
    apply non
    cases b
    · exact Finset.mem_union_left _ (p.trim.areaMem.mpr ⟨i,hx⟩)
    · exact Finset.mem_union_right _ (p.trim.areaMem.mpr ⟨i,hx⟩)
  total:=p.trimTotal
  adj:=p.trim.channels
  oneSided:=by
    intro x _ i
    obtain ⟨b,hb⟩:=one x i
    exact ⟨b,fun y yy=>hb y ((p.canTrim i b).choose_spec.1 yy)⟩
end Core
end PairedCoreTrim32

/- # Vertex deletion to arbitrary unbalanced biclique components
If at most one quarter of a triangle-free graph is deleted to expose
pairwise anticomplete complete bipartite components, that graph has an
actual sparse floor-half. No equal sizes, minimum size, cardinality of
components or restrictions on the deleted induced graph are assumed.
More generally legal core edges may be missing whenever each marked
vertex has neighbors in at most one shore of every pair. The large
independent set criterion is the prior result formalized in the
Andrásfai branch, credited there to Razborov and its formalizers. -/
namespace PairedCoreTrim32.Core
open Finset SimpleGraph
variable {V K : Type} [Fintype V] [Fintype K] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] (p:PairedCoreTrim32.Core G K)
theorem quarter [Nonempty K] (tri:G.CliqueFree 3)
    (one:∀x:V,∀i,∃b,∀y∈p.B i b,¬G.Adj x y)
    (cap:4*p.outside.card≤ Fintype.card V):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  by_contra! h
  have large (S : Set V)(hs:2*S.ncard+1≥ Fintype.card V):
        50*(G.induce S).edgeSet.ncard>(Fintype.card V)^2:=by
    let X:=S.toFinset
    have co:(X:Set V)=S:=by simp[X]
    have cx:X.card=S.ncard:=by rw[←Set.ncard_coe_finset,co]
    have m:Fintype.card V/2≤ X.card:=by omega
    obtain ⟨T,sub,ct⟩:=Finset.exists_subset_card_eq m
    have mt:=SeparatorRound32.two_mul_induce G T
    have mx:=SeparatorRound32.two_mul_induce G X
    rw[co]at mx
    have mono : ∑u∈T,(T.filter (G.Adj u)).card ≤ ∑u∈X,(X.filter (G.Adj u)).card:=by
      calc _ ≤ ∑u∈T,(X.filter (G.Adj u)).card:=Finset.sum_le_sum
                (fun u _=>Finset.card_le_card (Finset.filter_subset_filter _ sub))
           _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
    have ht:=h T ct
    omega
  obtain ⟨A,ca,ia⟩:=p.bigIndependent
  have ia':G.IsIndepSet (A:Set V):=fun x ha y hb _=>ia x ha y hb
  have ind:=ErdosA4Palette30.five_mul_indep_lt_two_mul_card G tri large (A:Set V) ia'
  rw[Set.ncard_coe_finset,ca]at ind
  have tot:=p.splitCard
  have trim:=p.trimTotal
  let f:=p.asFrame one
  have cap':10*f.D.card≤3*Fintype.card V:=by
    change 10*p.trim.outside.card≤3*Fintype.card V
    omega
  obtain ⟨S,cs,es⟩:=f.thirty tri cap'
  exact (not_lt_of_ge es) (h S cs)
theorem completeQuarter [Nonempty K] (tri:G.CliqueFree 3)
    (full:∀i x,x∈p.B i false → ∀y,y∈p.B i true → G.Adj x y)
    (cap:4*p.outside.card≤ Fintype.card V):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=
  p.quarter tri (p.fullAvoid tri full) cap
end PairedCoreTrim32.Core

/- # From single-vertex reinsertion to one-sided attachments
Two proper Boolean colorings agree on equality of colors inside any
connected component, by parity of the length of a joining walk. -/
namespace DoubleOCTCore32
open Finset SimpleGraph PairedCoreTrim32
variable {V:Type} [Fintype V] [DecidableEq V]
private abbrev Pieces (G:SimpleGraph V)(U:Finset V):=Option (G.induce (U:Set V)).ConnectedComponent
private noncomputable def tag (G:SimpleGraph V)(U:Finset V)(x:V):Pieces G U:=by
  classical
  exact if h:x∈U then some ((G.induce (U:Set V)).connectedComponentMk ⟨x,h⟩) else none
private def proper (G:SimpleGraph V)(U:Finset V)(c:V→Bool):Prop:=
  ∀x∈U,∀y∈U,G.Adj x y → c x≠c y
private noncomputable def core (G:SimpleGraph V)(U:Finset V)(c:V→Bool)(pc:proper G U c):
    Core G (Pieces G U):=by
  classical
  let B (i:Pieces G U)(b:Bool):=U.filter (fun x=>tag G U x=i ∧ c x=b)
  refine ⟨B,?_,?_⟩
  · intro i j b t ne
    apply Finset.disjoint_left.mpr
    intro x xx xy
    obtain ⟨_,i1,c1⟩:=Finset.mem_filter.mp xx
    obtain ⟨_,i2,c2⟩:=Finset.mem_filter.mp xy
    exact ne (Prod.ext (i1.symm.trans i2) (c1.symm.trans c2))
  · intro i j b t x xx y yy a
    obtain ⟨ux,ix,cx⟩:=Finset.mem_filter.mp xx
    obtain ⟨uy,iy,cy⟩:=Finset.mem_filter.mp yy
    have e:tag G U x=tag G U y:=by
      have e':(G.induce (U:Set V)).connectedComponentMk ⟨x,ux⟩=(G.induce (U:Set V)).connectedComponentMk ⟨y,uy⟩:=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show (G.induce (U:Set V)).Adj ⟨x,ux⟩ ⟨y,uy⟩ from a)
      simpa [tag,ux,uy] using congrArg some e'
    exact ⟨ix.symm.trans (e.trans iy),fun eq=>pc x ux y uy a (cx.trans (eq.trans cy.symm))⟩
omit [Fintype V] in
theorem memCore {G:SimpleGraph V}{U:Finset V}{c:V→Bool}{pc:proper G U c}{i b x}:
    x∈(core G U c pc).B i b ↔ x∈U ∧ tag G U x=i ∧ c x=b:=by classical exact Finset.mem_filter
omit [Fintype V] in
theorem coreSet (G:SimpleGraph V)(U:Finset V)(c:V→Bool)(pc:proper G U c)
    [Fintype (Pieces G U)]:(core G U c pc).vertices=U:=by
  classical
  let p:=core G U c pc
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hx|hx <;>
      obtain ⟨i,hi⟩:=p.areaMem.mp hx <;> exact (memCore.mp hi).1
  · intro ux
    cases cx:c x
    · exact Finset.mem_union_left _ (p.areaMem.mpr ⟨_,memCore.mpr ⟨ux,rfl,cx⟩⟩)
    · exact Finset.mem_union_right _ (p.areaMem.mpr ⟨_,memCore.mpr ⟨ux,rfl,cx⟩⟩)
omit [Fintype V] in
theorem extended (G:SimpleGraph V)(U:Finset V)(color:(G.induce (U:Set V)).Colorable 2):
    ∃c:V→Bool,proper G U c:=by
  classical
  obtain ⟨f⟩:=color
  let c (x:V):Bool:=if ux:x∈U then decide (f ⟨x,ux⟩=1) else false
  refine ⟨c,?_⟩
  intro x ux y uy a eq
  have inj:∀i j:Fin 2,decide (i=1)=decide (j=1) → i=j:=by decide
  apply f.valid (show (G.induce (U:Set V)).Adj ⟨x,ux⟩ ⟨y,uy⟩ from a)
  exact inj _ _ (by simpa[c,ux,uy] using eq)
theorem oneSided (G:SimpleGraph V)(U:Finset V)(c:V→Bool)(pc:proper G U c)
    (re:∀x∉U,∃g,proper G (insert x U) g):
    ∀x:V,∀i,∃b,∀y∈(core G U c pc).B i b,¬G.Adj x y:=by
  classical
  intro x i
  by_cases ux:x∈U
  · refine ⟨c x,?_⟩;intro y yy a
    obtain ⟨uy,_,cy⟩:=memCore.mp yy
    exact pc x ux y uy a cy.symm
  obtain ⟨g,pg⟩:=re x ux
  by_cases h:∀y∈(core G U c pc).B i false,¬G.Adj x y
  · exact ⟨false,h⟩
  · push Not at h
    obtain ⟨y,yy,xy⟩:=h
    refine ⟨true,?_⟩
    intro z zz xz
    obtain ⟨uy,iy,cy⟩:=memCore.mp yy
    obtain ⟨uz,iz,cz⟩:=memCore.mp zz
    let A:=G.induce (U:Set V)
    let yn:(U:Set V):=⟨y,uy⟩
    let zn:(U:Set V):=⟨z,uz⟩
    have e:A.connectedComponentMk yn=A.connectedComponentMk zn:=by
      have t:=iy.trans iz.symm
      simpa [tag,uy,uz,A,yn,zn] using t
    obtain ⟨w⟩:=SimpleGraph.ConnectedComponent.exact e
    let c0:A.Coloring Bool:=SimpleGraph.Coloring.mk (fun v=>c v.1)
        (fun {v w} adj=>pc v v.2 w w.2 adj)
    let g0:A.Coloring Bool:=SimpleGraph.Coloring.mk (fun v=>g v.1)
        (fun {v w} adj=>pg v (Finset.mem_insert_of_mem v.2) w (Finset.mem_insert_of_mem w.2) adj)
    have yg:=pg x (Finset.mem_insert_self ..) y (Finset.mem_insert_of_mem uy) xy
    have zg:=pg x (Finset.mem_insert_self ..) z (Finset.mem_insert_of_mem uz) xz
    have sq:∀a b d:Bool,a≠b→a≠d→b=d:=by decide
    have ge:=sq _ _ _ yg zg
    have ev:Even w.length:= (g0.even_length_iff_congr w).mpr (by
      change g y=true ↔ g z=true;rw[ge])
    have co:= (c0.even_length_iff_congr w).mp ev
    change c y=true ↔ c z=true at co
    simp [cy,cz]at co
end DoubleOCTCore32

/- # Sparse halves with a quarter-size double odd-cycle transversal
A finite triangle-free graph has a sparse floor-half if at most n/4 marked
vertices meet every odd cycle at least twice. We use the equivalent,
directly testable criterion that the unmarked graph is bipartite and
remains bipartite after inserting any one marked vertex. No restrictions
on edges among marked vertices or on retained components are imposed.
This is not the general n/4 single odd-cycle-transversal case. -/
namespace DoubleOCTQuarter32
open Finset SimpleGraph DoubleOCTCore32
variable {V:Type} [Fintype V] [DecidableEq V]
theorem reinsertion (G:SimpleGraph V)(tri:G.CliqueFree 3)(D:Finset V)
    (cap:4*D.card≤ Fintype.card V)
    (base:(G.induce ((Dᶜ:Finset V):Set V)).Colorable 2)
    (re:∀x∈D,(G.induce ((insert x Dᶜ:Finset V):Set V)).Colorable 2):
    ∃S:Finset V,S.card=Fintype.card V/2 ∧
        50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  classical
  let U:=Dᶜ
  obtain ⟨c,pc⟩:=extended G U base
  let : Fintype (Pieces G U):=Fintype.ofFinite _
  let p:=core G U c pc
  have oc:p.outside=D:=by
    change (p.vertices)ᶜ=D
    rw[coreSet G U c pc];simp[U]
  have sided:=oneSided G U c pc (fun x hx=>extended G (insert x U) (re x (by simpa[U] using hx)))
  exact p.quarter tri sided (by rw[oc];exact cap)
end DoubleOCTQuarter32


open Finset SimpleGraph
/-- Removing at most one quarter of all vertices yields a bipartite graph
which stays bipartite when any single deleted vertex is reinserted.
The choice of two-coloring may change independently on every component. -/
private def Twice {V:Type}[Fintype V](G:SimpleGraph V):Prop:=by
  classical
  exact ∃D:Finset V, 4*D.card≤ Fintype.card V ∧
     (G.induce ((Dᶜ:Finset V):Set V)).Colorable 2 ∧
     ∀x∈D,(G.induce ((insert x Dᶜ:Finset V):Set V)).Colorable 2
/-- A quarter-size ordinary transversal whose retained bipartite graph is
connected. This case and the case in which every eligible core disconnects
have different possible obstructions to reinserting a marked vertex. -/
private def SingleCore {V:Type}[Fintype V](G:SimpleGraph V):Prop:=by
  classical
  exact ∃D:Finset V, 4*D.card≤ Fintype.card V ∧
     (G.induce ((Dᶜ:Finset V):Set V)).Colorable 2 ∧ (G.induce ((Dᶜ:Finset V):Set V)).Connected
private def Remaining (loc:Bool):Prop:=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ¬(∃ C : Finset V, 10000*C.card ≤ 2001*Fintype.card V ∧ ∃ f : V → Bool, ∀ x ∉ C, ∀ y ∉ C, G.Adj x y → f x ≠ f y) →
    (∃ C : Finset V, 4*C.card ≤ Fintype.card V ∧ ∃ f : V → Bool, ∀ x ∉ C, ∀ y ∉ C, G.Adj x y → f x ≠ f y) →
    ¬Twice G → (loc=true ↔ SingleCore G) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- Still-open single-transversal graphs with a connected bipartite core;
every candidate double transversal in the quarter range has been removed. -/
def H1 : Prop := Remaining true
/-- Remaining graphs for which every quarter-size ordinary transversal
has disconnected (or empty) retained bipartite core. -/
def H2 : Prop := Remaining false
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R2.H1 :=by
  intro con many V inst G tri p2 p1 hd hc oldFar no8 low dense indep expand pair perm small wide
  classical
  by_cases twin:Twice G
  · obtain ⟨D,cap,base,re⟩:=twin
    obtain ⟨S,hs,es⟩:=DoubleOCTQuarter32.reinsertion G tri D cap base re
    exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,hs];omega,es⟩
  by_cases sc:SingleCore G
  · exact con V G tri p2 p1 hd hc oldFar no8 low dense indep expand pair perm small wide twin (by simp[sc])
  · exact many V G tri p2 p1 hd hc oldFar no8 low dense indep expand pair perm small wide twin (by simp[sc])

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R2_H1_R1
