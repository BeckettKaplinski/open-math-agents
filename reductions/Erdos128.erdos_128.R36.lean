import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-
# Sharp three-selected-matching occupancy reduction

The three six-label masks 159, 359, 633 allow precisely the matched pairs
(0,7)(1,4)(2,3), (0,8)(1,6)(2,5), (0,9)(3,6)(4,5). A finite graph may
have arbitrary edges outside each selected mask. This reduction lifts a
real sparse half supported on one mask by proportional occupancy within
its ten labels and exact finite rounding. The auxiliary branch H1 asks
only for such a half for oriented nonnegative real weights no larger than
19/160 of their total. The symmetry proof here removes orientation from
the actual graph implication. The weighted and variance helpers are fully
formal conditional on H1. H2 contains the remaining counterexamples.
The auxiliary exact chart of @damred has 259 terminal chambers and is being
checked separately. Earlier independent @damred matching result uses the
23/220 cap and more general largest-containing matching selection; the
present 19/160 concerns this particular three-mask structure. Real rounding
adapted from merged @bigdegenenergy #260573 and @iskamag #1798. Neither a
full Erdős #128 solution nor a first-priority claim is made.
-/
namespace OMA.R_Erdos128_erdos_128_R36
namespace H14Moment
open Finset
private abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
private abbrev Wt (n:ℕ):=Fin n→ℝ
variable {n:ℕ}
private abbrev totalW (w:Wt n):ℝ:=∑i,w i
private def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
end H14Moment
namespace HostPhysical29
open Finset
variable {n:ℕ}
private def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
end HostPhysical29

namespace ThreeMatchPhysical37
open Finset H14Moment HostPhysical29
private abbrev W:=Wt 10
private def G(i:Fin 10):Nat:=#[896,80,40,68,34,20,10,1,1,1][i.val]!
private def A:Mat 10:=fun i j=> if (G i).testBit j.val then 1 else 0
private def M(i:Fin 3):Nat:=#[159,359,633][i.val]!
private def Goal(w:W):Prop:=∃m:Fin 3,∃x:W,(∀i,0≤ x i∧x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2∧∀i∉sites (M m),x i=0
private abbrev Cap(w:W):Prop:=∀i,160*w i≤19*totalW w
end ThreeMatchPhysical37

namespace ThreeMatchContext37
private def Orient(w:H14Moment.Wt 10):Prop:=w 8≤ w 7∧w 9≤ w 8∧w 2≤ w 1
end ThreeMatchContext37

namespace ThreeMatchSymmetry37
open Finset H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37
private def P: Array (Array Nat):=#[#[0,1,2,3,4,5,6,7,8,9],#[0,2,1,4,3,6,5,7,8,9],#[0,3,4,1,2,5,6,7,9,8],#[0,4,3,2,1,6,5,7,9,8],#[0,1,2,5,6,3,4,8,7,9],#[0,2,1,6,5,4,3,8,7,9],#[0,5,6,1,2,3,4,8,9,7],#[0,6,5,2,1,4,3,8,9,7],#[0,3,4,5,6,1,2,9,7,8],#[0,4,3,6,5,2,1,9,7,8],#[0,5,6,3,4,1,2,9,8,7],#[0,6,5,4,3,2,1,9,8,7]]
private def perm(k:Fin 12)(i:Fin 10):Fin 10:=⟨((P[k.val]?.getD #[])[i.val]?.getD 0)%10,by omega⟩
lemma inj:∀k:Fin 12,∀i j,perm k i=perm k j→ i=j:=by decide +kernel
lemma onto:∀k:Fin 12,∀j:Fin 10,∃i,perm k i=j:=by decide +kernel
lemma keep:∀k:Fin 12,∀i j,A (perm k i) (perm k j)=A i j:=by decide +kernel
lemma support:∀k:Fin 12,∀m:Fin 3,∃n:Fin 3,∀i:Fin 10,i∈sites (M m)↔perm k i∈sites (M n):=by decide +kernel
private noncomputable def equ(k:Fin 12):Fin 10≃Fin 10:=Equiv.ofBijective (perm k) ⟨inj k,onto k⟩
lemma equApp(k:Fin 12)(i:Fin 10):equ k i=perm k i:=rfl
lemma pick(w:Wt 10):∃k:Fin 12,Orient (fun i=> w (perm k i)):=by
 rcases le_total (w 8) (w 7) with h87|h78
 · rcases le_total (w 9) (w 8) with h98|h89
   ·
     by_cases hflip:w 2≤ w 1
     · refine ⟨0,?_⟩
       change w (perm 0 8) ≤ w (perm 0 7) ∧ w (perm 0 9) ≤ w (perm 0 8) ∧ w (perm 0 2) ≤ w (perm 0 1)
       rw[show perm 0 8=8 by decide +kernel,show perm 0 7=7 by decide +kernel,show perm 0 9=9 by decide +kernel,show perm 0 2=2 by decide +kernel,show perm 0 1=1 by decide +kernel]
       exact ⟨h87,h98,hflip⟩
     · refine ⟨1,?_⟩
       change w (perm 1 8) ≤ w (perm 1 7) ∧ w (perm 1 9) ≤ w (perm 1 8) ∧ w (perm 1 2) ≤ w (perm 1 1)
       rw[show perm 1 8=8 by decide +kernel,show perm 1 7=7 by decide +kernel,show perm 1 9=9 by decide +kernel,show perm 1 2=1 by decide +kernel,show perm 1 1=2 by decide +kernel]
       exact ⟨h87,h98,le_of_not_ge hflip⟩
   · rcases le_total (w 9) (w 7) with h97|h79
     ·
       by_cases hflip:w 4≤ w 3
       · refine ⟨2,?_⟩
         change w (perm 2 8) ≤ w (perm 2 7) ∧ w (perm 2 9) ≤ w (perm 2 8) ∧ w (perm 2 2) ≤ w (perm 2 1)
         rw[show perm 2 8=9 by decide +kernel,show perm 2 7=7 by decide +kernel,show perm 2 9=8 by decide +kernel,show perm 2 2=4 by decide +kernel,show perm 2 1=3 by decide +kernel]
         exact ⟨h97,h89,hflip⟩
       · refine ⟨3,?_⟩
         change w (perm 3 8) ≤ w (perm 3 7) ∧ w (perm 3 9) ≤ w (perm 3 8) ∧ w (perm 3 2) ≤ w (perm 3 1)
         rw[show perm 3 8=9 by decide +kernel,show perm 3 7=7 by decide +kernel,show perm 3 9=8 by decide +kernel,show perm 3 2=3 by decide +kernel,show perm 3 1=4 by decide +kernel]
         exact ⟨h97,h89,le_of_not_ge hflip⟩
     ·
       by_cases hflip:w 4≤ w 3
       · refine ⟨8,?_⟩
         change w (perm 8 8) ≤ w (perm 8 7) ∧ w (perm 8 9) ≤ w (perm 8 8) ∧ w (perm 8 2) ≤ w (perm 8 1)
         rw[show perm 8 8=7 by decide +kernel,show perm 8 7=9 by decide +kernel,show perm 8 9=8 by decide +kernel,show perm 8 2=4 by decide +kernel,show perm 8 1=3 by decide +kernel]
         exact ⟨h79,h87,hflip⟩
       · refine ⟨9,?_⟩
         change w (perm 9 8) ≤ w (perm 9 7) ∧ w (perm 9 9) ≤ w (perm 9 8) ∧ w (perm 9 2) ≤ w (perm 9 1)
         rw[show perm 9 8=7 by decide +kernel,show perm 9 7=9 by decide +kernel,show perm 9 9=8 by decide +kernel,show perm 9 2=3 by decide +kernel,show perm 9 1=4 by decide +kernel]
         exact ⟨h79,h87,le_of_not_ge hflip⟩
 · rcases le_total (w 9) (w 7) with h97|h79
   ·
     by_cases hflip:w 2≤ w 1
     · refine ⟨4,?_⟩
       change w (perm 4 8) ≤ w (perm 4 7) ∧ w (perm 4 9) ≤ w (perm 4 8) ∧ w (perm 4 2) ≤ w (perm 4 1)
       rw[show perm 4 8=7 by decide +kernel,show perm 4 7=8 by decide +kernel,show perm 4 9=9 by decide +kernel,show perm 4 2=2 by decide +kernel,show perm 4 1=1 by decide +kernel]
       exact ⟨h78,h97,hflip⟩
     · refine ⟨5,?_⟩
       change w (perm 5 8) ≤ w (perm 5 7) ∧ w (perm 5 9) ≤ w (perm 5 8) ∧ w (perm 5 2) ≤ w (perm 5 1)
       rw[show perm 5 8=7 by decide +kernel,show perm 5 7=8 by decide +kernel,show perm 5 9=9 by decide +kernel,show perm 5 2=1 by decide +kernel,show perm 5 1=2 by decide +kernel]
       exact ⟨h78,h97,le_of_not_ge hflip⟩
   · rcases le_total (w 9) (w 8) with h98|h89
     ·
       by_cases hflip:w 6≤ w 5
       · refine ⟨6,?_⟩
         change w (perm 6 8) ≤ w (perm 6 7) ∧ w (perm 6 9) ≤ w (perm 6 8) ∧ w (perm 6 2) ≤ w (perm 6 1)
         rw[show perm 6 8=9 by decide +kernel,show perm 6 7=8 by decide +kernel,show perm 6 9=7 by decide +kernel,show perm 6 2=6 by decide +kernel,show perm 6 1=5 by decide +kernel]
         exact ⟨h98,h79,hflip⟩
       · refine ⟨7,?_⟩
         change w (perm 7 8) ≤ w (perm 7 7) ∧ w (perm 7 9) ≤ w (perm 7 8) ∧ w (perm 7 2) ≤ w (perm 7 1)
         rw[show perm 7 8=9 by decide +kernel,show perm 7 7=8 by decide +kernel,show perm 7 9=7 by decide +kernel,show perm 7 2=5 by decide +kernel,show perm 7 1=6 by decide +kernel]
         exact ⟨h98,h79,le_of_not_ge hflip⟩
     ·
       by_cases hflip:w 6≤ w 5
       · refine ⟨10,?_⟩
         change w (perm 10 8) ≤ w (perm 10 7) ∧ w (perm 10 9) ≤ w (perm 10 8) ∧ w (perm 10 2) ≤ w (perm 10 1)
         rw[show perm 10 8=8 by decide +kernel,show perm 10 7=9 by decide +kernel,show perm 10 9=7 by decide +kernel,show perm 10 2=6 by decide +kernel,show perm 10 1=5 by decide +kernel]
         exact ⟨h89,h78,hflip⟩
       · refine ⟨11,?_⟩
         change w (perm 11 8) ≤ w (perm 11 7) ∧ w (perm 11 9) ≤ w (perm 11 8) ∧ w (perm 11 2) ≤ w (perm 11 1)
         rw[show perm 11 8=8 by decide +kernel,show perm 11 7=9 by decide +kernel,show perm 11 9=7 by decide +kernel,show perm 11 2=5 by decide +kernel,show perm 11 1=6 by decide +kernel]
         exact ⟨h89,h78,le_of_not_ge hflip⟩
lemma restore(w:Wt 10)(nn:∀i,0≤ w i)(cap:Cap w)
 (solve:∀v:Wt 10,(∀i,0≤ v i)→ Cap v→ Orient v→ Goal v):Goal w:=by
 obtain ⟨k,or⟩:=pick w
 let E:=equ k
 let v:Wt 10:=fun i=> w (E i)
 have tv:totalW v=totalW w:=Equiv.sum_comp E w
 have vv:Orient v:=by simpa only[v,E,equApp] using or
 have cp:Cap v:=by intro i;rw[tv];exact cap (E i)
 obtain ⟨m,x,bd,sz,pay,supp⟩:=solve v (fun i=> nn (E i)) cp vv
 obtain ⟨n,hs⟩:=support k m
 let y:Wt 10:=fun i=> x (E.symm i)
 have yt:totalW y=totalW x:=Equiv.sum_comp E.symm x
 have e(i:Fin 10):y (E i)=x i:=by simp[y]
 refine ⟨n,y,?_,?_,?_,?_⟩
 · intro i;have h:=bd (E.symm i);simpa[y,v]using h
 · rw[yt,sz,tv]
 · have bill:qval A y=qval A x:=by
    unfold qval
    rw[←Equiv.sum_comp E];apply sum_congr rfl;intro i _
    rw[←Equiv.sum_comp E];apply sum_congr rfl;intro j _
    rw[e,e];have a:=keep k i j;simpa only[E,equApp] using congrArg (fun z:ℤ=>(z:ℝ)*x i*x j) a
   rw[bill,←tv];exact pay
 · intro i hi;have h:E.symm i∉sites (M m):=by
    intro a;apply hi;have b:perm k (E.symm i)∈sites (M n):=(hs _).mp a
    simpa only[←equApp,E,Equiv.apply_symm_apply]using b
   exact supp _ h
end ThreeMatchSymmetry37

/- Real-valued extension of merged @bigdegenenergy/#260573 rounding,
 adapted from the Apache-2.0 OMA pentagon-edit proof. -/
namespace ErdosRealHalfRound29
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
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]

end ErdosRealHalfRound29


namespace ErdosRealGraphTemplate29
open Finset SimpleGraph
open scoped Classical
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq W]
private noncomputable def fibreMass(C:V→ W)(f:V→ℝ)(i:W):ℝ:=∑v:V,if C v=i then f v else 0
lemma massSum(C:V→ W)(f:V→ℝ):∑i:W,fibreMass C f i=∑v:V,f v:=by unfold fibreMass;rw[sum_comm];simp
lemma modelFubini(near:W→ W→ Bool)(C:V→ W)(f:V→ℝ):
 (∑u:V,∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑i:W,∑j:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
 have one(u:V):(∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if near (C u) j=true then f u*fibreMass C f j else 0:=by
  have t(v:V):(if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if C v=j then (if near (C u) j=true then f u*f v else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro j _;unfold fibreMass
  by_cases e:near (C u) j=true
  · simp only[e,if_true,mul_sum];apply sum_congr rfl;intro v _;by_cases he:C v=j <;> simp[he]
  · simp[e]
 simp_rw[one];rw[sum_comm]
 have two(j:W):(∑u:V,if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
  have t(u:V):(if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if C u=i then (if near i j=true then f u*fibreMass C f j else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro i _;unfold fibreMass
  by_cases e:near i j=true
  · simp only[e,if_true,sum_mul];apply sum_congr rfl;intro u _;by_cases he:C u=i <;> simp[he]
  · simp[e]
 simp_rw[two];rw[sum_comm]

private def goal(G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
end ErdosRealGraphTemplate29

namespace ThreeMatchAggregate37
open scoped Classical
open Finset H14Moment HostPhysical29 ThreeMatchPhysical37 ErdosRealGraphTemplate29
variable {V:Type} [Fintype V]
private def near(i j:Fin 10):Bool:=(G i).testBit j.val
lemma matrixVal(p:Wt 10):H14Moment.qval A p=∑i:Fin 10,∑j:Fin 10,if near i j=true then p i*p j else 0:=by
 unfold H14Moment.qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;unfold near A;split_ifs <;> simp
private noncomputable def agg(C:V→ Fin 10)(w:V→ℝ):Wt 10:=fibreMass C w
lemma aggNN(C:V→ Fin 10)(w:V→ℝ)(nn:∀i,0≤ w i)(j:Fin 10):0≤ agg C w j:=by
 unfold agg fibreMass;exact sum_nonneg (fun i _=> by by_cases e:C i=j <;> simp[e,nn i])
lemma aggMass(C:V→ Fin 10)(w:V→ℝ):totalW (agg C w)=∑i,w i:=massSum C w
/- Edges outside the selected matching masks need not preserve a
homomorphism at all. The supported half is lifted proportionally through the
original labels; only the edges with both endpoints selected are charged. -/
theorem weighted(C:V→ Fin 10)(D:V→ V→ Bool)(map:∀m:Fin 3,∀u v,D u v=true→ C u∈sites (M m)→ C v∈sites (M m)→ near (C u) (C v)=true)
 (w:V→ℝ)(nn:∀i,0≤ w i)(cap:∀i:Fin 10,160*agg C w i≤19*(∑j,w j))
 (solve:∀p:Wt 10,(∀i,0≤ p i)→ Cap p→ Goal p):
 ∃x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧25*(∑i,∑j,if D i j=true then x i*x j else 0)≤(∑i,w i)^2:=by
 let p:=agg C w
 have pnn:=aggNN C w nn
 have pt:totalW p=∑i,w i:=aggMass C w
 have cp:Cap p:=by intro i;rw[pt];exact cap i
 obtain ⟨m,y,bd,sz,pay,supp⟩:=solve p pnn cp
 let x:V→ℝ:=fun i=> w i*(y (C i)/p (C i))
 have xb(i:V):0≤ x i∧x i≤ w i:=by
  have nn1:0≤ y (C i)/p (C i):=div_nonneg (bd _).1 (pnn _)
  have le: y (C i)/p (C i)≤1:=by
   by_cases e:p (C i)=0
   · simp[e]
   · exact (div_le_one₀ (lt_of_le_of_ne (pnn _) (Ne.symm e))).mpr (bd _).2
  exact ⟨mul_nonneg (nn i) nn1,by simpa only[mul_one] using mul_le_mul_of_nonneg_left le (nn i)⟩
 have fm(j:Fin 10):fibreMass C x j=y j:=by
  unfold fibreMass x
  have e(i:V):(if C i=j then w i*(y (C i)/p (C i)) else 0)=(if C i=j then w i else 0)*(y j/p j):=by split_ifs with h <;> simp[h]
  simp_rw[e];rw[←sum_mul];change p j*(y j/p j)=y j
  by_cases z:p j=0
  · have yz:y j=0:=le_antisymm (z ▸ (bd j).2) (bd j).1;simp[z,yz]
  · field_simp [z]
 have supportZero(i:V)(h:C i∉sites (M m)):x i=0:=by simp[x,supp _ h]
 refine ⟨x,xb,?_,?_⟩
 · rw[←massSum C x];simp_rw[fm];exact sz.trans (congrArg (fun t:ℝ=> t/2) pt)
 · have cmp(i j:V):(if D i j=true then x i*x j else 0)≤(if near (C i) (C j)=true then x i*x j else 0):=by
    by_cases h:D i j=true
    · by_cases hi:C i∈sites (M m)
      · by_cases hj:C j∈sites (M m)
        · simp[h,map m i j h hi hj]
        · simp[supportZero j hj]
      · simp[supportZero i hi]
    · simp[h];split_ifs
      · exact mul_nonneg (xb i).1 (xb j).1
      · exact le_rfl
   have cmp0:=sum_le_sum (s:=univ) (fun i _=> sum_le_sum (s:=univ) (fun j _=> cmp i j))
   rw[modelFubini near C x]at cmp0;simp_rw[fm]at cmp0
   rw[matrixVal,pt]at pay;linarith only[cmp0,pay]
lemma variance(C:V→ Fin 10)(D:V→ V→ Bool)(map:∀m:Fin 3,∀u v,D u v=true→ C u∈sites (M m)→ C v∈sites (M m)→ near (C u) (C v)=true)
 (w:V→ℝ)(nn:∀i,0≤ w i)(bad:∀x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)→(∑i,x i)=(∑i,w i)/2→(∑i,w i)^2<25*(∑i,∑j,if D i j=true then x i*x j else 0))
 (solve:∀p:Wt 10,(∀i,0≤ p i)→ Cap p→ Goal p):257*(∑i,w i)^2<2560*∑j:Fin 10,(agg C w j)^2:=by
 have notcap:¬ ∀j:Fin 10,160*agg C w j≤19*(∑i,w i):=by
  intro h;obtain ⟨x,bd,sz,pay⟩:=weighted C D map w nn h solve;exact (not_lt_of_ge pay) (bad x bd sz)
 obtain ⟨k,big0⟩:=not_forall.mp notcap
 have big:19*(∑i,w i)<160*agg C w k:=lt_of_not_ge big0
 let R:Finset (Fin 10):=univ.erase k
 have cd:R.card=9:=by simp[R]
 have pSum:(∑j∈R,agg C w j)+agg C w k=∑i,w i:=by
  calc _=totalW (agg C w):=sum_erase_add (s:=univ) (agg C w) (mem_univ k)
       _=_:=aggMass C w
 have pSq:(∑j∈R,(agg C w j)^2)+(agg C w k)^2=∑j:Fin 10,(agg C w j)^2:=sum_erase_add (s:=univ) (fun j=>(agg C w j)^2) (mem_univ k)
 have cs:=sq_sum_le_card_mul_sum_sq (s:=R) (f:=agg C w)
 rw[cd]at cs;norm_num at cs
 rw[show (∑j∈R,agg C w j)=(∑i,w i)-agg C w k by linarith only[pSum],show (∑j∈R,(agg C w j)^2)=(∑j:Fin 10,(agg C w j)^2)-(agg C w k)^2 by linarith only[pSq]] at cs
 have tp:0≤∑i,w i:=sum_nonneg (fun i _=> nn i)
 have pos:=mul_pos (show 0<160*agg C w k-19*(∑i,w i) by linarith) (show 0<160*agg C w k-13*(∑i,w i) by linarith)
 nlinarith only[cs,pSum,pSq,pos]
/- Actual floor-half theorem for arbitrary labels satisfying only the three
selected matching promises. No triangle-free hypothesis is needed. -/
theorem graph(G:SimpleGraph V)(C:V→ Fin 10)(map:∀m:Fin 3,∀u v,G.Adj u v→ C u∈sites (M m)→ C v∈sites (M m)→ near (C u) (C v)=true)
 (cap:∀i:Fin 10,160*agg C (fun _=>1) i≤19*(Fintype.card V:ℝ))
 (solve:∀p:Wt 10,(∀i,0≤ p i)→ Cap p→ Goal p):ErdosRealGraphTemplate29.goal G:=by
 classical
 let D:V→ V→ Bool:=fun i j=> decide (G.Adj i j)
 have map0:∀m:Fin 3,∀u v,D u v=true→ C u∈sites (M m)→ C v∈sites (M m)→ near (C u) (C v)=true:=by intro m u v h;exact map m u v (of_decide_eq_true h)
 obtain ⟨x,b,sz,pay⟩:=weighted C D map0 (fun _=>1) (fun _=> by norm_num) (by simpa using cap) solve
 have ms:(∑i,x i)=(Fintype.card V:ℝ)/2:=by simpa using sz
 have pay0:(∑u:V,∑v:V,if G.Adj u v then x u*x v else 0)≤(Fintype.card V:ℝ)^2/25:=by
  simp only[D,decide_eq_true_eq,sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]at pay;linarith only[pay]
 obtain ⟨S,hs,he⟩:=ErdosRealHalfRound29.round_to G x ((Fintype.card V:ℝ)^2/50) (by positivity) b ms.ge (by linarith only[pay0])
 refine ⟨S,hs,?_⟩;have c:(50:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2:=by linarith only[he]
 exact_mod_cast c
end ThreeMatchAggregate37

open Finset SimpleGraph H14Moment HostPhysical29 ThreeMatchPhysical37 ThreeMatchContext37
open scoped Classical
private def Bad {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∀ S:Set V,2*S.ncard+1≥ Fintype.card V→50*(G.induce S).edgeSet.ncard> Fintype.card V^2
private def MatchModel {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃C:V→ Fin 10,
 (∀m:Fin 3,∀u v,G.Adj u v→ C u∈sites (M m)→ C v∈sites (M m)→ ThreeMatchAggregate37.near (C u) (C v)=true)∧
 (∀i:Fin 10,160*ThreeMatchAggregate37.agg C (fun _=>1) i≤19*(Fintype.card V:ℝ))
def H1 : Prop := ∀w:Wt 10,(∀i,0≤ w i)→ Cap w→ Orient w→ Goal w
def H2 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),Bad G→ G.CliqueFree 3→ ¬ MatchModel G→ False

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 classical
 intro h h2 V _ G bad tri
 by_cases e:MatchModel G
 · obtain ⟨C,map,cap⟩:=e
   have solve(w:Wt 10)(nn:∀i,0≤ w i)(cp:Cap w):Goal w:=ThreeMatchSymmetry37.restore w nn cp h
   obtain ⟨S,hs,he⟩:=ThreeMatchAggregate37.graph G C map cap solve
   have v:2*(S:Set V).ncard+1≥ Fintype.card V:=by rw[Set.ncard_coe_finset,hs];omega
   exact (not_lt_of_ge he) (bad (S:Set V) v)
 · exact h2 V G bad tri e
end OMA.R_Erdos128_erdos_128_R36
