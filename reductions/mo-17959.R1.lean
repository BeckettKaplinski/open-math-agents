import OMAStatements.S_mo_17959
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi

-- Reduction mo-17959.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_17959_R1
open OMA.S_mo_17959

/-- Batched incidence-span queries. The program still gets only the original
raw words. No input matrix, choice of paths, or preprocessing advice. -/
def H1 : Prop :=
  ∃ (program : RAMProgram) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
    ∀ I : GraphInput, I.Connected →
      ∃ answer : List ℕ,
        runRAM program (wordFactor * (Nat.log2 I.serialize.length + 1))
          I.serialize (timeFactor * (I.n + I.edges.length)) = some answer ∧
        answer.Nodup ∧ ∀ j : ℕ, j ∈ answer ↔ ∃ c : Fin I.k, c.val = j ∧
          (I.color I.s = c ∨ I.color I.t = c ∨
            (Pi.single I.s (1 : ℚ) - Pi.single I.t (1 : ℚ)) ∉
              Submodule.span ℚ {z : Fin I.n → ℚ | ∃ u v, (u,v) ∈ I.edges ∧
                I.color u ≠ c ∧ I.color v ≠ c ∧
                z = Pi.single u (1 : ℚ) - Pi.single v (1 : ℚ)})

/-- Linear extension of arbitrary weights on the coordinate vectors. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℚ), ∃ L : (Fin n → ℚ) →ₗ[ℚ] ℚ,
    ∀ u, L (Pi.single u 1) = w u

lemma incidence (extw : H2) (I : GraphInput) (c : Fin I.k) :
    I.survives c ↔ I.color I.s ≠ c ∧ I.color I.t ≠ c ∧
      (Pi.single I.s (1 : ℚ) - Pi.single I.t (1 : ℚ)) ∈
        Submodule.span ℚ {z : Fin I.n → ℚ | ∃ u v, (u,v) ∈ I.edges ∧
          I.color u ≠ c ∧ I.color v ≠ c ∧
          z = Pi.single u (1 : ℚ) - Pi.single v (1 : ℚ)} := by
  classical
  let e : Fin I.n → Fin I.n → ℚ := fun u => Pi.single u (1 : ℚ)
  let A := {z : Fin I.n → ℚ | ∃ u v, (u,v) ∈ I.edges ∧
    I.color u ≠ c ∧ I.color v ≠ c ∧ z = e u - e v}
  let W := Submodule.span ℚ A
  let G := I.graph.induce (I.remaining c)
  have edge (x y : I.remaining c) (h : G.Adj x y) : e x.val - e y.val ∈ W := by
    change (x.val,y.val) ∈ I.edges ∨ (y.val,x.val) ∈ I.edges at h
    rcases h with h | h
    · exact Submodule.subset_span (s := A) ⟨_,_,h,x.property,y.property,rfl⟩
    · have back : e y.val - e x.val ∈ W :=
        Submodule.subset_span (s := A) ⟨_,_,h,y.property,x.property,rfl⟩
      simpa only [neg_sub] using W.neg_mem back
  have walk {x y : I.remaining c} (p : G.Walk x y) : e x.val - e y.val ∈ W := by
    induction p with
    | nil => rw [sub_self]; exact W.zero_mem
    | cons h _ ih => simpa only [sub_add_sub_cancel] using W.add_mem (edge _ _ h) ih
  constructor
  · rintro ⟨hs,ht,⟨p⟩⟩
    exact ⟨hs,ht,walk p⟩
  rintro ⟨hs,ht,z⟩
  refine ⟨hs,ht,?_⟩
  let s : I.remaining c := ⟨I.s,hs⟩
  let t : I.remaining c := ⟨I.t,ht⟩
  let R (v : Fin I.n) := ∃ h : v ∈ I.remaining c, G.Reachable s ⟨v,h⟩
  obtain ⟨L,hL⟩ := extw I.n (fun v => if R v then 1 else 0)
  have kills : W ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,uv,hu,hv,rfl⟩
    have adj : G.Adj ⟨u,hu⟩ ⟨v,hv⟩ := Or.inl uv
    have same : R u ↔ R v :=
      ⟨fun ⟨_,p⟩ => ⟨hv,p.trans adj.reachable⟩,
       fun ⟨_,p⟩ => ⟨hu,p.trans adj.symm.reachable⟩⟩
    apply LinearMap.mem_ker.mpr
    dsimp only [e]
    rw [map_sub, hL, hL, if_congr same rfl rfl, sub_self]
  have hz := LinearMap.mem_ker.mp (kills z)
  have src : R I.s := ⟨hs,SimpleGraph.Reachable.rfl⟩
  by_contra no
  have dst : ¬ R I.t := fun ⟨_,p⟩ => no p
  rw [map_sub, hL, hL, if_pos src, if_neg dst, sub_zero] at hz
  exact one_ne_zero hz

theorem main : H1 → H2 → type_of% @OMA.S_mo_17959.main := by
  rintro ⟨P,w,t,hw,h⟩ extw
  refine ⟨P,w,t,hw,?_⟩
  intro I hc
  obtain ⟨ans,run,nd,spec⟩ := h I hc
  refine ⟨ans,run,nd,?_⟩
  intro j
  rw [spec]
  apply exists_congr
  intro c
  rw [incidence extw]
  simp only [not_and_or, not_not, ne_eq]

end OMA.R_mo_17959_R1
