import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4

open Metric Finset OMA.S_mo_196319 SimpleGraph
open scoped Classical
private def ShortGraph (Y : Finset (Space 7)) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ dist x.1 y.1 < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private abbrev Remainder {Y : Finset (Space 7)} (S : Set Y) :=
  ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).coe
private lemma across_components {Y : Finset (Space 7)} {S : Set Y}
    (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 1)
    {C D : (Remainder S).ConnectedComponent} (hCD : C ≠ D)
    {x y} (hx : x ∈ C.supp) (hy : y ∈ D.supp) :
    dist x.val.val y.val.val = 1 := by
  have hxy : x.val ≠ y.val := fun h =>
    hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx (by rw [Subtype.ext h]; exact hy))
  refine le_antisymm (hdiam x.val.val x.val.prop y.val.val y.val.prop) (le_of_not_gt ?_)
  intro hd
  have hsx : x.val ∉ S := x.prop.2
  have hsy : y.val ∉ S := y.prop.2
  have hadj : (Remainder S).Adj x y :=
    SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨x.prop.1, hsx, y.prop.1, hsy, hxy, hd⟩)
  exact hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx
    ((D.mem_supp_congr_adj hadj).mpr hy))

set_option maxHeartbeats 800000 in
private theorem result :
    OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
  classical
  intro X Y hYX hdiam hcl hsh S hG ⟨C, hC⟩
  let G := Remainder S
  let V := ↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts)
  change G.ConnectedComponent at C
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsize : 6 ≤ Fintype.card G.ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact hG
  let f (a : V) : Space 7 := a.val.val
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  let v (D : G.ConnectedComponent) := D.nonempty_supp.choose
  have hv (D : G.ConnectedComponent) : v D ∈ D.supp := D.nonempty_supp.choose_spec
  let b (D : G.ConnectedComponent) : Space 7 := f (v D)
  have hb : Function.Injective b := by
    intro D E he
    exact ConnectedComponent.eq_of_common_vertex (hv D) (by rw [hf he]; exact hv E)
  have ho : 5 ≤ ((univ : Finset G.ConnectedComponent).erase C).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ]
    omega
  obtain ⟨B, hB, hBcard⟩ := Finset.exists_subset_card_eq ho
  let K := B.image b
  let A := (Set.toFinite C.supp).toFinset.image f
  have hK : K ⊆ X := by
    intro z hz
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hz
    exact hYX (v D).val.prop
  have hA : A ⊆ X := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact hYX a.val.prop
  have hKcard : K.card = 5 := by
    rwa [Finset.card_image_of_injective _ hb]
  have hAcard : 7 ≤ A.card := by
    rwa [Finset.card_image_of_injective _ hf, ← Set.ncard_eq_toFinset_card]
  have hdY : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 1 :=
    fun a ha b hb => hdiam a (hYX ha) b (hYX hb)
  have hKK (x) (hx : x ∈ K) (y) (hy : y ∈ K) (hne : x ≠ y) : dist x y = 1 := by
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hy
    exact across_components hdY (fun he => hne (congrArg b he)) (hv D) (hv E)
  have hKA (x) (hx : x ∈ K) (a) (ha : a ∈ A) : dist x a = 1 := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have hDC := (Finset.mem_erase.mp (hB hD)).1
    exact across_components hdY hDC (hv D) (by simpa only [Set.Finite.mem_toFinset] using hu)
  have hAK (a) (ha : a ∈ A) : a ∉ K := by
    intro hk
    simpa using hKA a hk a ha
  have hshortA (x) (hx : x ∈ A) (y) (hy : y ∈ A) : dist x y < 1 := by
    refine lt_of_le_of_ne (hdiam x (hA hx) y (hA hy)) ?_
    intro hxy
    have hne : x ≠ y := by rintro rfl; simp at hxy
    let J := insert x (insert y K)
    have hJ : J ⊆ X := Finset.insert_subset (hA hx) (Finset.insert_subset (hA hy) hK)
    have hJcard : J.card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hAK y hy), hKcard]
      simp [hne, hAK x hx]
    have hClique : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → dist a b = 1 := by
      intro a ha b hb hab
      simp only [J, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact (hab rfl).elim
      · exact hxy
      · rw [_root_.dist_comm]
        exact hKA b hb _ hx
      · rw [_root_.dist_comm]
        exact hxy
      · exact (hab rfl).elim
      · rw [_root_.dist_comm]
        exact hKA b hb _ hy
      · exact hKA a ha _ hx
      · exact hKA a ha _ hy
      · exact hKK a ha b hb hab
    exact (Nat.not_lt_of_ge hJcard.ge) (hcl J hJ hClique)
  exact (Nat.not_lt_of_ge hAcard) (hsh A hA hshortA)

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4.result
