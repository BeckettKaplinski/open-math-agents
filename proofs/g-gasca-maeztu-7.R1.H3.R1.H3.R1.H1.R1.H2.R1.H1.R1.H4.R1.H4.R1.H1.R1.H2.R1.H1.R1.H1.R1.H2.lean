import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
# Classification of four tied five-slot matchings

Original degree-seven problem by @thatoneguy006.
Reduce the unbalanced tied leaf of @drdedge's PR 417213.
This proof addresses the affine classification child of PR 419406.
It adapts the orbit certificate method from the distinct-symbol sibling PR 418103.

Keep the actual two symbol permutations separately throughout. The five
inputs, outputs and symbols move by three distinct maps after changing
base row. Each move tests where the original two tied symbols land.

The kernel checks the candidate list and all extensions of prefixes with
one, two and three rows. Thirty full representatives reduce to five
linear types. In the two surviving types the exchanged-label relations
determine both shape parameters relative to the four translation origins.
-/

namespace Tied31
open Function
abbrev Row := (Fin 5 → Fin 5) × (Fin 5 → Fin 5)
abbrev Block := List Row
def Realizes (X Y : Fin 5 → ℚ) (g : Block) : Prop :=
  ∀ a ∈ g, ∀ i, X i + Y (a.1 i) = X (a.2 i) + Y (a.2 i)
end Tied31


/- Test two injective columns and a first-symbol assignment, allowing exactly the tie at symbols 0 and 1. -/
namespace Tied31
open Function Finset
abbrev I := Fin 5
abbrev H := Fin 4
abbrev Perm := Equiv.Perm I
def slots : List I := [0,1,2,3,4]
lemma slots_mem (i : I) : i ∈ slots := by
  fin_cases i <;> simp [slots]

def anchor : Row := (id,id)

def atSlot (p : I → I) (a : I) : I :=
  if p 0 = a then 0 else if p 1 = a then 1 else if p 2 = a then 2 else
  if p 3 = a then 3 else 4

lemma slot_right (p : I → I) (hp : Surjective p) (a : I) : p (atSlot p a) = a := by
  obtain ⟨i,rfl⟩ := hp a
  unfold atSlot
  split_ifs <;> first | assumption | (fin_cases i <;> simp_all)

def sameU (i j : I) : Bool := i == j || (i.val < 2 && j.val < 2)

def fitsPair (r q : Row) : Bool :=
  slots.all (fun i =>
    (!(r.2 i == q.2 i) || r.1 i == q.1 i) &&
    (!(r.1 i == q.1 i) || sameU (r.2 i) (q.2 i)) &&
    let k := atSlot r.1 (q.1 i)
    (!(r.2 k == q.2 i) || k == i)) &&
    decide (slots.countP (fun i => decide (r.1 i = q.1 i)) ≤ 2)

lemma fitsPair_of (x y : I → ℚ) (hx : Injective x) (hy : Injective y)
    (hu : ∀ i j, x i + y i = x j + y j → sameU i j = true) (r q : Row) (hr : Surjective r.1)
    (er : ∀ i, x i + y (r.1 i) = x (r.2 i) + y (r.2 i))
    (eq : ∀ i, x i + y (q.1 i) = x (q.2 i) + y (q.2 i))
    (hn : (univ.filter fun i => r.1 i = q.1 i).card ≤ 2) : fitsPair r q = true := by
  rw [fitsPair,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro i _
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_cases e : r.2 i = q.2 i
      · right
        apply hy
        apply add_left_cancel (a := x i)
        rw [er,eq,e]
      · left; simp [e]
    · by_cases e : r.1 i = q.1 i
      · right
        apply hu
        rw [← er, ← eq, e]
      · left; simp [e]
    · let k := atSlot r.1 (q.1 i)
      have hk : r.1 k = q.1 i := slot_right _ hr _
      by_cases e : r.2 k = q.2 i
      · right
        apply hx
        have he := er k
        rw [hk,e,← eq] at he
        exact add_right_cancel he
      · left; simpa using e
  · have nd : slots.Nodup := by decide
    have hh := nd.card_eq_countP (P := fun i => r.1 i = q.1 i)
    have u : slots.toFinset = (univ : Finset I) := by ext i; simp [slots_mem]
    rw [u] at hh
    simpa only [hh] using hn

end Tied31


/- Sparse obstructions use the actual row equations. The synthetic first row contributes the tied equality. -/
namespace Tied31
abbrev LinCert := Nat × Fin 5 × Fin 5 × Int × List (Nat × Fin 5 × Int)

private def deltaL (i k : Fin 5) : ℤ := if k = i then 1 else 0

private def combL (g : Block) (b : Bool) (k : Fin 5) :
    List (Nat × Fin 5 × Int) → ℤ
  | [] => 0
  | (r,s,z)::l =>
    match g[r]? with
    | none => 0
    | some a => z * (deltaL (if b then a.1 s else s) k - deltaL (a.2 s) k) +
        combL g b k l

private def goalL (c : LinCert) (b : Bool) (k : Fin 5) : ℤ :=
  if c.1 == 2 || c.1 == b.toNat then
    c.2.2.2.1 * (deltaL c.2.1 k - deltaL c.2.2.1 k)
  else 0

def altered (g : Block) : Block := (id,Equiv.swap (0:I) 1)::g.tail

def blocked (g : Block) (c : LinCert) : Bool :=
  decide (c.1 < 3) && decide (c.2.1 ≠ c.2.2.1) && !(c.1 == 2 && c.2.1.val < 2 && c.2.2.1.val < 2) && decide (0 < c.2.2.2.1) &&
  c.2.2.2.2.all (fun t => decide (t.1 < g.length)) &&
  (List.finRange 5).all (fun k =>
    combL (altered g) false k c.2.2.2.2 == goalL c false k &&
    combL (altered g) true k c.2.2.2.2 == goalL c true k)

private def evalL (v : Fin 5 → ℚ) (f : Fin 5 → ℤ) : ℚ :=
  ∑ k, (f k : ℚ) * v k

private lemma stepL (v : Fin 5 → ℚ) (i j : Fin 5) (z : ℤ) (f : Fin 5 → ℤ) :
    evalL v (fun k => z * (deltaL i k - deltaL j k) + f k) =
    z * (v i - v j) + evalL v f := by
  simp [evalL, deltaL, add_mul, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, ite_mul]

private lemma pureL (v : Fin 5 → ℚ) (i j : Fin 5) (z : ℤ) :
    evalL v (fun k => z * (deltaL i k - deltaL j k)) =
    z * (v i - v j) := by
  simpa [evalL] using stepL v i j z (fun _ => 0)

private lemma zeroL {g : Block} {x y : Fin 5 → ℚ} (he : Realizes x y g)
    (l : List (Nat × Fin 5 × Int)) :
    evalL x (fun k => combL g false k l) + evalL y (fun k => combL g true k l) = 0 := by
  induction l with
  | nil => simp [combL,evalL]
  | cons t l ih =>
    rcases t with ⟨r,s,z⟩
    cases ha : g[r]? with
    | none => simp [combL, ha, evalL]
    | some a =>
      have heq := he a (List.mem_of_getElem? ha) s
      simp only [combL,ha,Bool.false_eq_true,if_false,if_true,stepL]
      linear_combination (z : ℚ) * heq + ih

theorem blocked_sound {g : Block} {c : LinCert} (ht : blocked g c = true)
    (x y : Fin 5 → ℚ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hu : ∀ i j, x i + y i = x j + y j → sameU i j = true) (he : Realizes x y (altered g)) : False := by
  obtain ⟨t,i,j,z,l⟩ := c
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨ht,hij⟩,hnot⟩,hz⟩,_⟩, hc⟩ := ht
  have H := zeroL he l
  have eqx : (fun k => combL (altered g) false k l) = (fun k => goalL (t,i,j,z,l) false k) :=
    funext fun k => (hc k (by simp)).1
  have eqy : (fun k => combL (altered g) true k l) = (fun k => goalL (t,i,j,z,l) true k) :=
    funext fun k => (hc k (by simp)).2
  rw [eqx,eqy] at H
  have hn : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht' with rfl|rfl|rfl
  · simp [goalL, pureL, show evalL y (fun _ => 0) = 0 by simp [evalL]] at H
    exact hij (hx (sub_eq_zero.mp (H.resolve_left hz.ne')))
  · simp [goalL, pureL, show evalL x (fun _ => 0) = 0 by simp [evalL]] at H
    exact hij (hy (sub_eq_zero.mp (H.resolve_left hz.ne')))
  · simp only [goalL,beq_self_eq_true,Bool.true_or,if_true,pureL] at H
    rw [← mul_add] at H
    have hgoal : x i + y i = x j + y j := by
      have := (mul_eq_zero.mp H).resolve_left hn
      linear_combination this
    have hh := hu i j hgoal
    simp [sameU,hij] at hh
    simp [hh.1,hh.2] at hnot


end Tied31


/- The counterexample invariant survives changes of row, input and output. The symbol transport uses the full baseline permutation, including its inverse on the tied indices. -/
namespace Tied31
open Function Finset
open scoped Classical

abbrev Relabel := Equiv.Perm H

def Model (x y z w : I → ℚ) (c : H → ℚ) : Prop :=
  ∃ (a b u v r l : ℚ),
      ((x = ![u,u-6*a+b,u-2*a,u-4*a,u-b] ∧
      y = ![v,v+6*a-b,v+4*a-b,v+2*a,v+4*a] ∧
      z = ![r,r-a-b,r-b,r-2*b,r+a-2*b] ∧
      w = ![l,l+a+b,l+a,l+b,l+2*b] ∧
      c = ![r+v+3*a-2*b,r+v+5*a-2*b,r+v+4*a-2*b,r+v]) ∨
      (x = ![u,u-12*a+2*b,u-6*a+b,u-7*a+b,u-a] ∧
      y = ![v,v+12*a-2*b,v+11*a-2*b,v+6*a-b,v+7*a-b] ∧
      z = ![r,r-4*a,r-2*a,r-b,r+2*a-b] ∧
      w = ![l,l+4*a,l+6*a-b,l+2*a,l+b] ∧
      c = ![r+v+7*a-2*b,r+v+9*a-2*b,r+v+8*a-2*b,r+v]))

structure Scene where
  x : I → ℚ
  y : I → ℚ
  z : I → ℚ
  w : I → ℚ
  c : H → ℚ
  p : H → Perm
  s : H → Perm
  hx : Injective x
  hy : Injective y
  hz : Injective z
  hw : Injective w
  hd : Injective fun i => x i - z i
  hc : Injective c
  hu : ∀ i j, x i + y i = x j + y j → sameU i j = true
  tied : x 0 + y 0 = x 1 + y 1
  hp : ∀ h g, h ≠ g → (univ.filter fun i => p h i = p g i).card ≤ 2
  ex : ∀ h i, x i + y (p h i) = x (s h i) + y (s h i)
  ez : ∀ h i, z i + w (p h i) = z (s h i) + w (s h i)
  inc : ∀ h j, (∃ i, z i + y (p h i) = c j) ↔ j ≠ h
  reps : ∀ h g, h ≠ g → ∀ i, p h i = p g i → ∃ j, z i + y (p h i) = c j
  bad : ∀ (d : Perm) (m : Relabel) h,
    ¬ Model (x ∘ d) (y ∘ (d.trans (p h))) (z ∘ d) (w ∘ (d.trans (p h))) (c ∘ m)
def Scene.row (a : Scene) (h : H) : Row := (a.p h, a.s h)
def Covers (a : Scene) (g : Block) := ∀ r ∈ g, ∃ h, a.row h = r
def Fits (g : Block) := ∃ a : Scene, Covers a g

lemma Covers.real {a : Scene} {g : Block} (hg : Covers a g) : Realizes a.x a.y g := by
  intro r hr
  obtain ⟨h,rfl⟩ := hg r hr
  exact a.ex h

lemma p_injective (a : Scene) : Injective fun i => ⇑(a.p i) := by
  intro i j he
  by_contra h
  have e := a.hp i j h
  simp only [congrFun he,filter_true,card_univ,Fintype.card_fin] at e
  omega

lemma fresh {a : Scene} {g : Block} (hn : g.length < 4) :
    ∃ h, a.row h ∉ g := by
  classical
  by_contra! h
  have inj : Injective a.row := fun i j e => p_injective a (congrArg Prod.fst e)
  have sub : univ.image a.row ⊆ g.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact List.mem_toFinset.mpr (h i)
  have he := (card_le_card sub).trans (List.toFinset_card_le g)
  rw [card_image_of_injective univ inj,card_univ] at he
  exact hn.not_ge he

lemma is_fit {a : Scene} {g : Block} (g0 : anchor ∈ g) (hg : Covers a g) (hn : g.length < 4) :
    ∃ h, fitsPair anchor (a.row h) = true ∧
      (∀ b ∈ g, fitsPair b (a.row h) = true) ∧ Covers a (g ++ [a.row h]) := by
  obtain ⟨h,hh⟩ := fresh (a:=a) hn
  have Hf : ∀ b ∈ g, fitsPair b (a.row h) = true := by
    intro b hb
    obtain ⟨k,rfl⟩ := hg b hb
    apply fitsPair_of a.x a.y a.hx a.hy a.hu _ _ (a.p k).surjective (a.ex k) (a.ex h)
    exact a.hp k h (fun e => hh (e ▸ hb))
  refine ⟨h,Hf _ g0,Hf,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h0|h0
  · exact hg r h0
  · exact ⟨h, (List.mem_singleton.mp h0).symm⟩

def transport (g u : Block) (d : I → I) (b : Row) : Prop :=
  b ∈ g ∧ Bijective d ∧ (∀ i, (b.2 (d i)).val < 2 ↔ i.val < 2) ∧ ∀ r ∈ u, ∃ t ∈ g,
    (∀ i, t.1 (d i) = b.1 (d (r.1 i))) ∧
    (∀ i, t.2 (d i) = b.2 (d (r.2 i)))

lemma move {g u : Block} {d : I → I} {b : Row} (ht : transport g u d b)
    (hf : Fits g) : Fits u := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨hb,hd,hTie,he⟩ := ht
  obtain ⟨j,rfl⟩ := ha b hb
  let D : Perm := Equiv.ofBijective d hd
  let R := D.trans (a.p j)
  let S := D.trans (a.s j)
  let np (h : H) := (D.trans (a.p h)).trans R.symm
  let ns (h : H) := (D.trans (a.s h)).trans S.symm
  have rp (h i) : R (np h i) = a.p h (D i) := R.apply_symm_apply _
  have sp (h i) : S (ns h i) = a.s h (D i) := S.apply_symm_apply _
  have heads (i) : ((a.s j) (D i)).val < 2 ↔ i.val < 2 := hTie i
  have hs01 : a.x (D 0) + a.y (R 0) = a.x (D 1) + a.y (R 1) := by
    change a.x (D 0) + a.y (a.p j (D 0)) = a.x (D 1) + a.y (a.p j (D 1))
    rw [a.ex,a.ex]
    have loop (t : I) (ht : t.val < 2) : a.x t + a.y t = a.x 1 + a.y 1 := by
      have : t = 0 ∨ t = 1 := by fin_cases t <;> first | decide | contradiction
      rcases this with rfl|rfl
      · exact a.tied
      · rfl
    exact (loop _ ((heads 0).mpr (by decide))).trans (loop _ ((heads 1).mpr (by decide))).symm
  have hu (i k) (hi : a.x (D i) + a.y (R i) = a.x (D k) + a.y (R k)) :
      sameU i k = true := by
    change a.x (D i) + a.y (a.p j (D i)) = a.x (D k) + a.y (a.p j (D k)) at hi
    rw [a.ex,a.ex] at hi
    have ht := a.hu _ _ hi
    simp [sameU,heads] at ht ⊢
    exact ht
  have hbound (h k : H) (hneq : h ≠ k) : (univ.filter (fun i => np h i = np k i)).card ≤ 2 := by
    let T := univ.filter fun i => np h i = np k i
    have ss : T.image D ⊆ univ.filter fun i => a.p h i = a.p k i := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,by rw [← rp,← rp,(mem_filter.mp hi).2]⟩
    have hc := (card_le_card ss).trans (a.hp h k hneq)
    rw [card_image_of_injective _ D.injective] at hc
    exact hc
  refine ⟨⟨a.x ∘ D,a.y ∘ R,a.z ∘ D,a.w ∘ R,a.c,np,ns,
    a.hx.comp D.injective,a.hy.comp R.injective,a.hz.comp D.injective,a.hw.comp R.injective,
    a.hd.comp D.injective,a.hc,hu,hs01,hbound,?_,?_,?_,?_,?_⟩,?_⟩
  · intro h i
    simp only [comp_apply,rp]
    exact (a.ex h (D i)).trans ((congrArg (fun k => a.x k + a.y k) (sp h i).symm).trans
      (a.ex j (D (ns h i))).symm)
  · intro h i
    simp only [comp_apply,rp]
    exact (a.ez h (D i)).trans ((congrArg (fun k => a.z k + a.w k) (sp h i).symm).trans
      (a.ez j (D (ns h i))).symm)
  · intro h k
    simp only [comp_apply,rp]
    rw [← a.inc h]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨D i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨i,rfl⟩ := D.surjective i
      exact ⟨i,hi⟩
  · intro h k hne i hi
    simp only [comp_apply,rp]
    exact a.reps h k hne _ (by rw [← rp,← rp,hi])
  · intro d m h he'
    apply a.bad (d.trans D) m h
    have et : ((d.trans (np h)).trans R) = (d.trans D).trans (a.p h) :=
      Equiv.ext fun i => rp h (d i)
    rw [← et]
    exact he'
  · intro r hr
    obtain ⟨t,ht,hp,hs⟩ := he r hr
    obtain ⟨k,rfl⟩ := ha t ht
    refine ⟨k,Prod.ext ?_ ?_⟩
    · funext i
      exact R.injective ((rp k i).trans (hp i))
    · funext i
      exact S.injective ((sp k i).trans (hs i))

end Tied31


/- For each extension either expose a forced collision or exhibit an explicit simultaneous change of coordinates. -/
namespace Tied31
open Function

abbrev Witness := Sum LinCert (Nat × Nat × (I → I))

def matched (b : Row) (d : I → I) (r t : Row) : Bool :=
  slots.all fun i =>
    t.1 (d i) == b.1 (d (r.1 i)) && t.2 (d i) == b.2 (d (r.2 i))

def changes (g u : Block) (d : I → I) (j : Nat) : Bool :=
  match g[j]? with
  | none => false
  | some b =>
    slots.all (fun i => d (atSlot d i) == i) &&
    slots.all (fun i => decide ((b.2 (d i)).val < 2 ↔ i.val < 2)) &&
    u.all (fun r => g.any (matched b d r))

lemma changes_sound {g u : Block} {d : I → I} {j : Nat}
    (ht : changes g u d j = true) (hf : Fits g) : Fits u := by
  unfold changes at ht
  split at ht
  · contradiction
  next b hb =>
    obtain ⟨hd1,hr⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨hd,htie⟩ := Bool.and_eq_true_iff.mp hd1
    apply move (b := b) (d := d) _ hf
    have sur : Surjective d := fun i => ⟨_,beq_iff_eq.mp (List.all_eq_true.mp hd i (slots_mem i))⟩
    refine ⟨List.mem_of_getElem? hb,⟨Finite.injective_iff_surjective.mpr sur,sur⟩,fun i => of_decide_eq_true (List.all_eq_true.mp htie i (slots_mem i)),?_⟩
    intro r h
    obtain ⟨t,hg,hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr r h)
    have hm' (i : I) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm i (slots_mem i))
    exact ⟨t,hg,fun i => beq_iff_eq.mp (hm' i).1,fun i => beq_iff_eq.mp (hm' i).2⟩

def tests (g : Block) (out : List Block) : Witness → Bool
  | .inl c => blocked g c
  | .inr (i,j,d) =>
    match out[i]? with
    | some u => changes g u d j
    | none => false

lemma tests_sound {g : Block} {out : List Block} {w : Witness} (ht : tests g out w = true)
    (hf : Fits g) : ∃ u ∈ out, Fits u := by
  rcases w with c | ⟨i,j,d⟩
  · obtain ⟨a,ha⟩ := hf
    apply (blocked_sound ht a.x a.y a.hx a.hy a.hu _).elim
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · intro i
      change a.x i + a.y i = a.x (Equiv.swap 0 1 i) + a.y (Equiv.swap 0 1 i)
      fin_cases i <;> simp [Equiv.swap_apply_def,a.tied]
    exact ha.real r (List.mem_of_mem_tail hr)
  · simp only [tests] at ht
    split at ht
    next u hu => exact ⟨u,List.mem_of_getElem? hu, changes_sound ht hf⟩
    contradiction

def extensions (g : Block) (pool : Block) : Block :=
  pool.filter (fun a => g.tail.all (fun b => fitsPair b a))

def sweep (g : Block) (out : List Block) : Block → List Witness → Bool
  | [],_ => true
  | _::_,[] => false
  | a::l,w::ws => tests (g ++ [a]) out w && sweep g out l ws

lemma sweep_sound {g : Block} {out : List Block} {cs : Block} {ws : List Witness}
    (ht : sweep g out cs ws = true) (a : Row) (ha : a ∈ cs)
    (hf : Fits (g ++ [a])) : ∃ u ∈ out, Fits u := by
  induction cs generalizing ws with
  | nil => contradiction
  | cons r l ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [sweep,Bool.and_eq_true_iff] at ht
      rcases List.mem_cons.mp ha with rfl|hh
      · exact tests_sound ht.1 hf
      · exact ih ht.2 hh

def advance (g : Block) (out : List Block) :=
  Fits g → ∃ u ∈ out, Fits u

lemma step {g : Block} {pool : Block} {out : List Block} {ws : List Witness}
    (hp : ∀ p s : Perm, fitsPair anchor (p,s) = true → ((⇑p,⇑s) : Row) ∈ pool)
    (g0 : anchor ∈ g) (hn : g.length < 4)
    (ht : sweep g out (extensions g pool) ws = true) : advance g out := by
  rintro ⟨a,ha⟩
  obtain ⟨h,hb,hf,hc⟩ := is_fit g0 ha hn
  apply sweep_sound ht (a.row h) _ ⟨a,hc⟩
  exact List.mem_filter.mpr ⟨hp _ _ hb,List.all_eq_true.mpr fun b he => hf b (List.mem_of_mem_tail he)⟩

lemma glue {g : Block} {us vs : List Block}
    (a : advance g us) (b : ∀ u ∈ us, advance u vs) : advance g vs := by
  intro f
  obtain ⟨u,hu,hf⟩ := a f
  exact b u hu hf
end Tied31


/- All candidate pairs against the anchor. The table itself is compared to a kernel enumeration. -/
namespace Tied31
open Function
def rowMaps : List (I → I) := slots.permutations'.map fun a i => a.getD i.val 0
lemma rowMaps_mem (p : Perm) : (⇑p) ∈ rowMaps := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn p, List.mem_permutations'.mpr ?_, ?_⟩
  · have h := p.ofFn_comp_perm (id : I → I)
    rw [List.ofFn_id] at h
    exact h
  · funext i
    fin_cases i <;> rfl

def candidates : List Row := rowMaps.flatMap fun p =>
  (rowMaps.filter (fun s => fitsPair anchor (p,s))).map fun s => (p,s)

lemma candidates_mem (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ candidates := by
  exact List.mem_flatMap.mpr ⟨_,rowMaps_mem p,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨rowMaps_mem s,ok⟩,rfl⟩⟩


private def eqSlot (f g : I → I) := slots.all (fun i => f i == g i)

private def matchPool : Block → Block → Bool
  | [], [] => true
  | a::l,b::r => eqSlot a.1 b.1 && eqSlot a.2 b.2 && matchPool l r
  | _,_ => false

private lemma matchPool_sound (l r : Block) (h : matchPool l r = true) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [matchPool]
  | cons a l ih =>
    cases r with
    | nil => simp [matchPool] at h
    | cons b r =>
      simp only [matchPool, Bool.and_eq_true,eqSlot,List.all_eq_true,beq_iff_eq] at h
      have he : a = b := Prod.ext (funext fun i => h.1.1 i (slots_mem i))
        (funext fun i => h.1.2 i (slots_mem i))
      rw [he,ih r h.2]



def pool : Block := [
  (![1,2,0,3,4],![2,0,1,3,4]),
  (![1,2,3,0,4],![2,3,0,1,4]),
  (![1,2,3,0,4],![3,0,1,2,4]),
  (![1,2,3,4,0],![2,3,4,0,1]),
  (![1,2,3,4,0],![3,0,4,1,2]),
  (![1,2,3,4,0],![3,4,0,1,2]),
  (![1,2,3,4,0],![3,4,1,0,2]),
  (![1,2,3,4,0],![3,0,4,2,1]),
  (![1,2,3,4,0],![3,4,0,2,1]),
  (![1,2,3,4,0],![2,0,4,1,3]),
  (![1,2,3,4,0],![2,4,0,1,3]),
  (![1,2,3,4,0],![2,4,1,0,3]),
  (![1,2,3,4,0],![4,0,1,2,3]),
  (![1,2,3,4,0],![4,3,0,1,2]),
  (![1,2,3,4,0],![4,3,1,0,2]),
  (![1,2,3,4,0],![4,3,0,2,1]),
  (![2,0,1,3,4],![1,2,0,3,4]),
  (![2,1,3,0,4],![3,0,1,2,4]),
  (![2,1,3,0,4],![3,1,0,2,4]),
  (![2,1,3,4,0],![3,1,4,0,2]),
  (![2,1,3,4,0],![3,0,4,1,2]),
  (![2,1,3,4,0],![3,0,4,2,1]),
  (![2,1,3,4,0],![1,0,4,2,3]),
  (![2,1,3,4,0],![4,0,1,2,3]),
  (![2,1,3,4,0],![4,1,0,2,3]),
  (![0,2,3,1,4],![1,3,0,2,4]),
  (![0,2,3,1,4],![0,3,1,2,4]),
  (![2,0,3,1,4],![1,3,0,2,4]),
  (![2,0,3,1,4],![3,2,1,0,4]),
  (![2,3,0,1,4],![1,2,3,0,4]),
  (![2,3,0,1,4],![1,0,3,2,4]),
  (![2,3,0,1,4],![3,0,1,2,4]),
  (![2,3,0,1,4],![3,2,1,0,4]),
  (![2,3,1,0,4],![1,0,3,2,4]),
  (![2,3,1,0,4],![3,2,0,1,4]),
  (![2,3,1,4,0],![3,2,4,0,1]),
  (![2,3,1,4,0],![3,0,4,1,2]),
  (![2,3,1,4,0],![3,4,0,1,2]),
  (![2,3,1,4,0],![3,0,4,2,1]),
  (![2,3,1,4,0],![3,4,0,2,1]),
  (![2,3,1,4,0],![1,2,4,0,3]),
  (![2,3,1,4,0],![1,0,4,2,3]),
  (![2,3,1,4,0],![1,4,0,2,3]),
  (![2,3,1,4,0],![4,2,0,1,3]),
  (![2,3,1,4,0],![4,2,3,0,1]),
  (![2,3,1,4,0],![1,4,3,0,2]),
  (![2,3,1,4,0],![4,0,3,1,2]),
  (![2,3,1,4,0],![4,0,3,2,1]),
  (![0,2,3,4,1],![1,3,4,0,2]),
  (![0,2,3,4,1],![1,3,4,2,0]),
  (![0,2,3,4,1],![0,3,4,1,2]),
  (![0,2,3,4,1],![1,0,4,2,3]),
  (![0,2,3,4,1],![1,4,0,2,3]),
  (![0,2,3,4,1],![0,4,1,2,3]),
  (![2,0,3,4,1],![3,2,4,1,0]),
  (![2,0,3,4,1],![1,3,4,0,2]),
  (![2,0,3,4,1],![1,3,4,2,0]),
  (![2,0,3,4,1],![3,4,0,1,2]),
  (![2,0,3,4,1],![3,4,1,0,2]),
  (![2,0,3,4,1],![3,4,1,2,0]),
  (![2,0,3,4,1],![1,2,4,0,3]),
  (![2,0,3,4,1],![1,4,0,2,3]),
  (![2,0,3,4,1],![4,2,0,1,3]),
  (![2,0,3,4,1],![4,2,1,0,3]),
  (![2,0,3,4,1],![4,3,0,1,2]),
  (![2,0,3,4,1],![4,3,1,0,2]),
  (![2,0,3,4,1],![4,3,1,2,0]),
  (![2,3,0,4,1],![3,2,4,1,0]),
  (![2,3,0,4,1],![3,0,4,1,2]),
  (![2,3,0,4,1],![3,4,1,0,2]),
  (![2,3,0,4,1],![3,4,1,2,0]),
  (![2,3,0,4,1],![1,2,4,0,3]),
  (![2,3,0,4,1],![1,0,4,2,3]),
  (![2,3,0,4,1],![4,0,1,2,3]),
  (![2,3,0,4,1],![4,2,1,0,3]),
  (![2,3,0,4,1],![4,2,3,1,0]),
  (![2,3,0,4,1],![1,4,3,0,2]),
  (![2,3,0,4,1],![1,4,3,2,0]),
  (![2,3,0,4,1],![4,0,3,1,2]),
  (![2,3,4,0,1],![1,2,3,4,0]),
  (![2,3,4,0,1],![3,2,1,4,0]),
  (![2,3,4,0,1],![1,0,3,4,2]),
  (![2,3,4,0,1],![3,0,1,4,2]),
  (![2,3,4,0,1],![3,4,0,1,2]),
  (![2,3,4,0,1],![3,4,1,2,0]),
  (![2,3,4,0,1],![1,2,0,4,3]),
  (![2,3,4,0,1],![1,4,0,2,3]),
  (![2,3,4,0,1],![4,0,1,2,3]),
  (![2,3,4,0,1],![4,2,0,1,3]),
  (![2,3,4,0,1],![4,2,3,1,0]),
  (![2,3,4,0,1],![1,4,3,2,0]),
  (![2,3,4,0,1],![4,0,3,1,2]),
  (![2,3,4,1,0],![3,2,0,4,1]),
  (![2,3,4,1,0],![1,0,3,4,2]),
  (![2,3,4,1,0],![3,0,1,4,2]),
  (![2,3,4,1,0],![3,4,1,0,2]),
  (![2,3,4,1,0],![3,4,0,2,1]),
  (![2,3,4,1,0],![1,2,0,4,3]),
  (![2,3,4,1,0],![1,4,0,2,3]),
  (![2,3,4,1,0],![4,0,1,2,3]),
  (![2,3,4,1,0],![4,2,1,0,3]),
  (![2,3,4,1,0],![4,2,3,0,1]),
  (![2,3,4,1,0],![1,4,3,0,2]),
  (![2,3,4,1,0],![4,0,3,2,1]),
  (![1,0,3,2,4],![2,3,0,1,4]),
  (![1,0,3,2,4],![2,3,1,0,4]),
  (![1,0,3,2,4],![3,2,0,1,4]),
  (![1,0,3,2,4],![3,2,1,0,4]),
  (![1,3,0,2,4],![2,0,3,1,4]),
  (![1,3,0,2,4],![3,2,1,0,4]),
  (![1,3,2,0,4],![3,0,2,1,4]),
  (![1,3,2,4,0],![3,4,2,0,1]),
  (![1,3,2,4,0],![4,0,2,1,3]),
  (![0,3,1,2,4],![1,2,3,0,4]),
  (![0,3,1,2,4],![0,2,3,1,4]),
  (![3,0,1,2,4],![1,2,3,0,4]),
  (![3,0,1,2,4],![2,3,0,1,4]),
  (![3,1,0,2,4],![2,1,3,0,4]),
  (![3,1,0,2,4],![2,0,3,1,4]),
  (![3,1,2,4,0],![4,1,2,0,3]),
  (![3,1,2,4,0],![4,0,2,1,3]),
  (![3,0,2,1,4],![1,3,2,0,4]),
  (![3,2,0,1,4],![2,3,1,0,4]),
  (![3,2,0,1,4],![1,0,3,2,4]),
  (![3,2,1,0,4],![2,0,3,1,4]),
  (![3,2,1,0,4],![2,3,0,1,4]),
  (![3,2,1,0,4],![1,0,3,2,4]),
  (![3,2,1,0,4],![1,3,0,2,4]),
  (![3,2,1,4,0],![2,3,4,0,1]),
  (![3,2,1,4,0],![1,3,4,0,2]),
  (![3,2,1,4,0],![2,0,4,1,3]),
  (![3,2,1,4,0],![2,4,0,1,3]),
  (![3,2,1,4,0],![2,4,3,0,1]),
  (![3,2,1,4,0],![1,0,4,2,3]),
  (![3,2,1,4,0],![1,4,0,2,3]),
  (![3,2,1,4,0],![1,4,3,0,2]),
  (![3,2,1,4,0],![4,0,3,1,2]),
  (![3,2,1,4,0],![4,3,0,1,2]),
  (![3,2,1,4,0],![4,0,3,2,1]),
  (![3,2,1,4,0],![4,3,0,2,1]),
  (![0,3,2,4,1],![1,4,2,0,3]),
  (![0,3,2,4,1],![0,4,2,1,3]),
  (![3,0,2,4,1],![1,4,2,0,3]),
  (![3,0,2,4,1],![4,3,2,1,0]),
  (![3,2,0,4,1],![2,3,4,1,0]),
  (![3,2,0,4,1],![1,3,4,0,2]),
  (![3,2,0,4,1],![1,3,4,2,0]),
  (![3,2,0,4,1],![2,0,4,1,3]),
  (![3,2,0,4,1],![2,4,1,0,3]),
  (![3,2,0,4,1],![2,4,3,1,0]),
  (![3,2,0,4,1],![1,0,4,2,3]),
  (![3,2,0,4,1],![4,0,1,2,3]),
  (![3,2,0,4,1],![1,4,3,0,2]),
  (![3,2,0,4,1],![1,4,3,2,0]),
  (![3,2,0,4,1],![4,0,3,1,2]),
  (![3,2,0,4,1],![4,3,1,0,2]),
  (![3,2,0,4,1],![4,3,1,2,0]),
  (![3,2,4,0,1],![2,3,1,4,0]),
  (![3,2,4,0,1],![1,0,3,4,2]),
  (![3,2,4,0,1],![1,3,0,4,2]),
  (![3,2,4,0,1],![2,0,1,4,3]),
  (![3,2,4,0,1],![2,4,0,1,3]),
  (![3,2,4,0,1],![2,4,3,1,0]),
  (![3,2,4,0,1],![1,4,0,2,3]),
  (![3,2,4,0,1],![4,0,1,2,3]),
  (![3,2,4,0,1],![1,4,3,2,0]),
  (![3,2,4,0,1],![4,0,3,1,2]),
  (![3,2,4,0,1],![4,3,0,1,2]),
  (![3,2,4,0,1],![4,3,1,2,0]),
  (![3,2,4,1,0],![2,0,3,4,1]),
  (![3,2,4,1,0],![2,3,0,4,1]),
  (![3,2,4,1,0],![1,0,3,4,2]),
  (![3,2,4,1,0],![1,3,0,4,2]),
  (![3,2,4,1,0],![2,0,1,4,3]),
  (![3,2,4,1,0],![2,4,1,0,3]),
  (![3,2,4,1,0],![2,4,3,0,1]),
  (![3,2,4,1,0],![1,4,0,2,3]),
  (![3,2,4,1,0],![4,0,1,2,3]),
  (![3,2,4,1,0],![1,4,3,0,2]),
  (![3,2,4,1,0],![4,3,1,0,2]),
  (![3,2,4,1,0],![4,0,3,2,1]),
  (![3,2,4,1,0],![4,3,0,2,1]),
  (![0,1,3,4,2],![0,1,4,2,3]),
  (![0,1,3,4,2],![1,0,4,2,3]),
  (![1,0,3,4,2],![2,3,4,0,1]),
  (![1,0,3,4,2],![2,3,4,1,0]),
  (![1,0,3,4,2],![3,2,4,0,1]),
  (![1,0,3,4,2],![3,2,4,1,0]),
  (![1,0,3,4,2],![3,4,1,2,0]),
  (![1,0,3,4,2],![3,4,0,2,1]),
  (![1,0,3,4,2],![2,4,0,1,3]),
  (![1,0,3,4,2],![2,4,1,0,3]),
  (![1,0,3,4,2],![4,2,0,1,3]),
  (![1,0,3,4,2],![4,2,1,0,3]),
  (![1,0,3,4,2],![4,3,1,2,0]),
  (![1,0,3,4,2],![4,3,0,2,1]),
  (![1,3,0,4,2],![3,2,4,0,1]),
  (![1,3,0,4,2],![3,2,4,1,0]),
  (![1,3,0,4,2],![3,4,1,2,0]),
  (![1,3,0,4,2],![3,0,4,2,1]),
  (![1,3,0,4,2],![2,0,4,1,3]),
  (![1,3,0,4,2],![2,4,1,0,3]),
  (![1,3,0,4,2],![2,4,3,0,1]),
  (![1,3,0,4,2],![2,4,3,1,0]),
  (![1,3,0,4,2],![4,0,1,2,3]),
  (![1,3,0,4,2],![4,2,1,0,3]),
  (![1,3,0,4,2],![4,2,3,0,1]),
  (![1,3,0,4,2],![4,2,3,1,0]),
  (![1,3,0,4,2],![4,0,3,2,1]),
  (![1,3,4,0,2],![2,0,3,4,1]),
  (![1,3,4,0,2],![3,2,1,4,0]),
  (![1,3,4,0,2],![3,2,0,4,1]),
  (![1,3,4,0,2],![3,4,1,2,0]),
  (![1,3,4,0,2],![3,4,0,2,1]),
  (![1,3,4,0,2],![2,0,1,4,3]),
  (![1,3,4,0,2],![2,4,0,1,3]),
  (![1,3,4,0,2],![2,4,3,1,0]),
  (![1,3,4,0,2],![4,0,1,2,3]),
  (![1,3,4,0,2],![4,2,0,1,3]),
  (![1,3,4,0,2],![4,2,3,1,0]),
  (![1,3,4,0,2],![4,0,3,2,1]),
  (![1,3,4,2,0],![2,0,3,4,1]),
  (![1,3,4,2,0],![3,2,0,4,1]),
  (![1,3,4,2,0],![3,0,1,4,2]),
  (![1,3,4,2,0],![3,4,0,1,2]),
  (![1,3,4,2,0],![3,4,1,0,2]),
  (![1,3,4,2,0],![2,0,1,4,3]),
  (![1,3,4,2,0],![2,4,0,1,3]),
  (![1,3,4,2,0],![2,4,1,0,3]),
  (![1,3,4,2,0],![2,4,3,0,1]),
  (![1,3,4,2,0],![4,2,0,1,3]),
  (![1,3,4,2,0],![4,2,1,0,3]),
  (![1,3,4,2,0],![4,2,3,0,1]),
  (![1,3,4,2,0],![4,0,3,1,2]),
  (![0,3,1,4,2],![1,2,4,0,3]),
  (![0,3,1,4,2],![0,2,4,1,3]),
  (![0,3,1,4,2],![1,0,4,2,3]),
  (![0,3,1,4,2],![1,4,0,2,3]),
  (![0,3,1,4,2],![1,4,3,2,0]),
  (![0,3,1,4,2],![0,4,3,2,1]),
  (![3,0,1,4,2],![2,3,4,0,1]),
  (![3,0,1,4,2],![2,3,4,1,0]),
  (![3,0,1,4,2],![1,3,4,2,0]),
  (![3,0,1,4,2],![1,2,4,0,3]),
  (![3,0,1,4,2],![2,4,0,1,3]),
  (![3,0,1,4,2],![2,4,3,0,1]),
  (![3,0,1,4,2],![2,4,3,1,0]),
  (![3,0,1,4,2],![1,4,0,2,3]),
  (![3,0,1,4,2],![4,2,0,1,3]),
  (![3,0,1,4,2],![4,2,3,0,1]),
  (![3,0,1,4,2],![4,2,3,1,0]),
  (![3,0,1,4,2],![1,4,3,2,0]),
  (![3,0,1,4,2],![4,3,0,2,1]),
  (![3,1,0,4,2],![2,1,4,0,3]),
  (![3,1,0,4,2],![2,0,4,1,3]),
  (![3,1,0,4,2],![1,0,4,2,3]),
  (![3,1,0,4,2],![4,0,1,2,3]),
  (![3,1,0,4,2],![4,1,3,2,0]),
  (![3,1,0,4,2],![4,0,3,2,1]),
  (![3,1,4,0,2],![2,1,3,4,0]),
  (![3,1,4,0,2],![2,0,3,4,1]),
  (![3,1,4,0,2],![2,0,1,4,3]),
  (![3,1,4,0,2],![2,1,0,4,3]),
  (![3,1,4,0,2],![4,0,1,2,3]),
  (![3,1,4,0,2],![4,1,0,2,3]),
  (![3,1,4,0,2],![4,1,3,2,0]),
  (![3,1,4,0,2],![4,0,3,2,1]),
  (![3,1,4,2,0],![2,0,3,4,1]),
  (![3,1,4,2,0],![1,0,3,4,2]),
  (![3,1,4,2,0],![2,0,1,4,3]),
  (![3,1,4,2,0],![2,1,0,4,3]),
  (![3,1,4,2,0],![4,1,3,0,2]),
  (![3,1,4,2,0],![4,0,3,1,2]),
  (![0,3,4,1,2],![1,2,3,4,0]),
  (![0,3,4,1,2],![0,2,3,4,1]),
  (![0,3,4,1,2],![1,2,0,4,3]),
  (![0,3,4,1,2],![0,2,1,4,3]),
  (![0,3,4,1,2],![1,4,0,2,3]),
  (![0,3,4,1,2],![0,4,1,2,3]),
  (![0,3,4,1,2],![1,4,3,2,0]),
  (![0,3,4,1,2],![0,4,3,2,1]),
  (![3,0,4,1,2],![1,2,3,4,0]),
  (![3,0,4,1,2],![2,3,1,4,0]),
  (![3,0,4,1,2],![2,3,0,4,1]),
  (![3,0,4,1,2],![1,2,0,4,3]),
  (![3,0,4,1,2],![2,4,1,0,3]),
  (![3,0,4,1,2],![2,4,3,0,1]),
  (![3,0,4,1,2],![1,4,0,2,3]),
  (![3,0,4,1,2],![4,2,1,0,3]),
  (![3,0,4,1,2],![4,2,3,0,1]),
  (![3,0,4,1,2],![1,4,3,2,0]),
  (![3,0,4,1,2],![4,3,1,2,0]),
  (![3,0,4,1,2],![4,3,0,2,1]),
  (![3,4,0,1,2],![1,2,3,4,0]),
  (![3,4,0,1,2],![2,3,1,4,0]),
  (![3,4,0,1,2],![2,0,3,4,1]),
  (![3,4,0,1,2],![2,3,4,0,1]),
  (![3,4,0,1,2],![1,3,4,2,0]),
  (![3,4,0,1,2],![1,2,4,0,3]),
  (![3,4,0,1,2],![2,0,1,4,3]),
  (![3,4,0,1,2],![1,0,4,2,3]),
  (![3,4,0,1,2],![4,0,1,2,3]),
  (![3,4,0,1,2],![4,2,1,0,3]),
  (![3,4,0,1,2],![4,2,3,0,1]),
  (![3,4,0,1,2],![4,3,1,2,0]),
  (![3,4,0,1,2],![4,0,3,2,1]),
  (![3,4,1,0,2],![1,2,3,4,0]),
  (![3,4,1,0,2],![2,0,3,4,1]),
  (![3,4,1,0,2],![2,3,0,4,1]),
  (![3,4,1,0,2],![2,3,4,1,0]),
  (![3,4,1,0,2],![1,3,4,2,0]),
  (![3,4,1,0,2],![1,2,0,4,3]),
  (![3,4,1,0,2],![2,0,4,1,3]),
  (![3,4,1,0,2],![1,0,4,2,3]),
  (![3,4,1,0,2],![4,2,0,1,3]),
  (![3,4,1,0,2],![4,2,3,1,0]),
  (![3,4,1,0,2],![4,0,3,2,1]),
  (![3,4,1,0,2],![4,3,0,2,1]),
  (![3,4,1,2,0],![2,0,3,4,1]),
  (![3,4,1,2,0],![2,3,0,4,1]),
  (![3,4,1,2,0],![2,3,4,0,1]),
  (![3,4,1,2,0],![1,0,3,4,2]),
  (![3,4,1,2,0],![1,3,0,4,2]),
  (![3,4,1,2,0],![1,3,4,0,2]),
  (![3,4,1,2,0],![1,2,0,4,3]),
  (![3,4,1,2,0],![1,2,4,0,3]),
  (![3,4,1,2,0],![2,0,4,1,3]),
  (![3,4,1,2,0],![4,2,0,1,3]),
  (![3,4,1,2,0],![4,2,3,0,1]),
  (![3,4,1,2,0],![4,0,3,1,2]),
  (![3,4,1,2,0],![4,3,0,1,2]),
  (![0,3,4,2,1],![1,2,3,4,0]),
  (![0,3,4,2,1],![1,0,3,4,2]),
  (![0,3,4,2,1],![1,2,0,4,3]),
  (![0,3,4,2,1],![0,2,1,4,3]),
  (![0,3,4,2,1],![1,4,3,0,2]),
  (![0,3,4,2,1],![0,4,3,1,2]),
  (![3,0,4,2,1],![1,2,3,4,0]),
  (![3,0,4,2,1],![2,3,1,4,0]),
  (![3,0,4,2,1],![1,3,0,4,2]),
  (![3,0,4,2,1],![1,2,0,4,3]),
  (![3,0,4,2,1],![2,4,0,1,3]),
  (![3,0,4,2,1],![2,4,1,0,3]),
  (![3,0,4,2,1],![2,4,3,1,0]),
  (![3,0,4,2,1],![4,2,0,1,3]),
  (![3,0,4,2,1],![4,2,1,0,3]),
  (![3,0,4,2,1],![4,2,3,1,0]),
  (![3,0,4,2,1],![1,4,3,0,2]),
  (![3,0,4,2,1],![4,3,0,1,2]),
  (![3,0,4,2,1],![4,3,1,0,2]),
  (![3,4,0,2,1],![1,2,3,4,0]),
  (![3,4,0,2,1],![2,3,1,4,0]),
  (![3,4,0,2,1],![2,3,4,1,0]),
  (![3,4,0,2,1],![1,0,3,4,2]),
  (![3,4,0,2,1],![1,3,4,0,2]),
  (![3,4,0,2,1],![1,2,4,0,3]),
  (![3,4,0,2,1],![2,0,1,4,3]),
  (![3,4,0,2,1],![2,0,4,1,3]),
  (![3,4,0,2,1],![4,2,1,0,3]),
  (![3,4,0,2,1],![4,2,3,1,0]),
  (![3,4,0,2,1],![4,0,3,1,2]),
  (![3,4,0,2,1],![4,3,1,0,2]),
  (![3,4,2,0,1],![1,3,2,4,0]),
  (![3,4,2,0,1],![1,0,2,4,3]),
  (![3,4,2,0,1],![4,0,2,1,3]),
  (![3,4,2,0,1],![4,3,2,1,0]),
  (![3,4,2,1,0],![1,0,2,4,3]),
  (![3,4,2,1,0],![4,3,2,0,1]),
  (![1,0,2,4,3],![3,4,2,0,1]),
  (![1,0,2,4,3],![3,4,2,1,0]),
  (![1,0,2,4,3],![4,3,2,0,1]),
  (![1,0,2,4,3],![4,3,2,1,0]),
  (![1,2,0,4,3],![2,3,4,0,1]),
  (![1,2,0,4,3],![2,3,4,1,0]),
  (![1,2,0,4,3],![3,0,4,1,2]),
  (![1,2,0,4,3],![3,4,1,0,2]),
  (![1,2,0,4,3],![3,4,1,2,0]),
  (![1,2,0,4,3],![3,0,4,2,1]),
  (![1,2,0,4,3],![2,4,3,0,1]),
  (![1,2,0,4,3],![2,4,3,1,0]),
  (![1,2,0,4,3],![4,0,3,1,2]),
  (![1,2,0,4,3],![4,3,1,0,2]),
  (![1,2,0,4,3],![4,3,1,2,0]),
  (![1,2,0,4,3],![4,0,3,2,1]),
  (![1,2,4,0,3],![2,3,1,4,0]),
  (![1,2,4,0,3],![2,0,3,4,1]),
  (![1,2,4,0,3],![2,3,0,4,1]),
  (![1,2,4,0,3],![3,0,1,4,2]),
  (![1,2,4,0,3],![3,4,0,1,2]),
  (![1,2,4,0,3],![3,4,1,2,0]),
  (![1,2,4,0,3],![3,4,0,2,1]),
  (![1,2,4,0,3],![2,4,3,1,0]),
  (![1,2,4,0,3],![4,0,3,1,2]),
  (![1,2,4,0,3],![4,3,0,1,2]),
  (![1,2,4,0,3],![4,3,1,2,0]),
  (![1,2,4,0,3],![4,0,3,2,1]),
  (![1,2,4,0,3],![4,3,0,2,1]),
  (![1,2,4,3,0],![2,4,0,3,1]),
  (![1,2,4,3,0],![4,0,1,3,2]),
  (![0,2,1,4,3],![1,3,4,0,2]),
  (![0,2,1,4,3],![1,3,4,2,0]),
  (![0,2,1,4,3],![0,3,4,1,2]),
  (![0,2,1,4,3],![0,3,4,2,1]),
  (![0,2,1,4,3],![1,4,3,0,2]),
  (![0,2,1,4,3],![1,4,3,2,0]),
  (![0,2,1,4,3],![0,4,3,1,2]),
  (![0,2,1,4,3],![0,4,3,2,1]),
  (![2,0,1,4,3],![3,2,4,0,1]),
  (![2,0,1,4,3],![3,2,4,1,0]),
  (![2,0,1,4,3],![1,3,4,0,2]),
  (![2,0,1,4,3],![1,3,4,2,0]),
  (![2,0,1,4,3],![3,4,0,1,2]),
  (![2,0,1,4,3],![3,4,0,2,1]),
  (![2,0,1,4,3],![4,2,3,0,1]),
  (![2,0,1,4,3],![4,2,3,1,0]),
  (![2,0,1,4,3],![1,4,3,0,2]),
  (![2,0,1,4,3],![1,4,3,2,0]),
  (![2,0,1,4,3],![4,3,0,1,2]),
  (![2,0,1,4,3],![4,3,0,2,1]),
  (![2,1,0,4,3],![3,1,4,0,2]),
  (![2,1,0,4,3],![3,1,4,2,0]),
  (![2,1,0,4,3],![3,0,4,1,2]),
  (![2,1,0,4,3],![3,0,4,2,1]),
  (![2,1,0,4,3],![4,1,3,0,2]),
  (![2,1,0,4,3],![4,1,3,2,0]),
  (![2,1,0,4,3],![4,0,3,1,2]),
  (![2,1,0,4,3],![4,0,3,2,1]),
  (![2,1,4,0,3],![1,0,3,4,2]),
  (![2,1,4,0,3],![3,0,1,4,2]),
  (![2,1,4,0,3],![3,1,0,4,2]),
  (![2,1,4,0,3],![4,1,3,2,0]),
  (![2,1,4,0,3],![4,0,3,1,2]),
  (![2,1,4,0,3],![4,0,3,2,1]),
  (![2,1,4,3,0],![4,0,1,3,2]),
  (![2,1,4,3,0],![4,1,0,3,2]),
  (![0,2,4,1,3],![1,0,3,4,2]),
  (![0,2,4,1,3],![1,3,0,4,2]),
  (![0,2,4,1,3],![0,3,1,4,2]),
  (![0,2,4,1,3],![1,4,3,0,2]),
  (![0,2,4,1,3],![1,4,3,2,0]),
  (![0,2,4,1,3],![0,4,3,2,1]),
  (![2,0,4,1,3],![1,2,3,4,0]),
  (![2,0,4,1,3],![3,2,1,4,0]),
  (![2,0,4,1,3],![3,2,0,4,1]),
  (![2,0,4,1,3],![1,3,0,4,2]),
  (![2,0,4,1,3],![3,4,1,0,2]),
  (![2,0,4,1,3],![3,4,1,2,0]),
  (![2,0,4,1,3],![3,4,0,2,1]),
  (![2,0,4,1,3],![4,2,3,0,1]),
  (![2,0,4,1,3],![1,4,3,0,2]),
  (![2,0,4,1,3],![1,4,3,2,0]),
  (![2,0,4,1,3],![4,3,1,0,2]),
  (![2,0,4,1,3],![4,3,1,2,0]),
  (![2,0,4,1,3],![4,3,0,2,1]),
  (![2,4,0,1,3],![1,2,3,4,0]),
  (![2,4,0,1,3],![3,2,1,4,0]),
  (![2,4,0,1,3],![3,2,4,0,1]),
  (![2,4,0,1,3],![1,0,3,4,2]),
  (![2,4,0,1,3],![1,3,4,0,2]),
  (![2,4,0,1,3],![1,3,4,2,0]),
  (![2,4,0,1,3],![3,0,1,4,2]),
  (![2,4,0,1,3],![3,0,4,2,1]),
  (![2,4,0,1,3],![4,2,3,0,1]),
  (![2,4,0,1,3],![4,3,1,0,2]),
  (![2,4,0,1,3],![4,3,1,2,0]),
  (![2,4,0,1,3],![4,0,3,2,1]),
  (![2,4,1,0,3],![1,2,3,4,0]),
  (![2,4,1,0,3],![3,2,0,4,1]),
  (![2,4,1,0,3],![3,2,4,1,0]),
  (![2,4,1,0,3],![1,0,3,4,2]),
  (![2,4,1,0,3],![1,3,0,4,2]),
  (![2,4,1,0,3],![1,3,4,2,0]),
  (![2,4,1,0,3],![3,0,4,1,2]),
  (![2,4,1,0,3],![3,0,4,2,1]),
  (![2,4,1,0,3],![4,2,3,1,0]),
  (![2,4,1,0,3],![4,0,3,1,2]),
  (![2,4,1,0,3],![4,3,0,1,2]),
  (![2,4,1,0,3],![4,0,3,2,1]),
  (![2,4,1,0,3],![4,3,0,2,1]),
  (![2,4,1,3,0],![4,2,0,3,1]),
  (![2,4,1,3,0],![1,0,4,3,2]),
  (![0,2,4,3,1],![1,4,0,3,2]),
  (![0,2,4,3,1],![0,4,1,3,2]),
  (![2,0,4,3,1],![4,2,1,3,0]),
  (![2,0,4,3,1],![1,4,0,3,2]),
  (![2,4,0,3,1],![1,2,4,3,0]),
  (![2,4,0,3,1],![4,2,1,3,0]),
  (![2,4,0,3,1],![1,0,4,3,2]),
  (![2,4,0,3,1],![4,0,1,3,2]),
  (![2,4,3,0,1],![3,2,1,4,0]),
  (![2,4,3,0,1],![3,2,4,1,0]),
  (![2,4,3,0,1],![1,3,0,4,2]),
  (![2,4,3,0,1],![1,3,4,2,0]),
  (![2,4,3,0,1],![3,0,1,4,2]),
  (![2,4,3,0,1],![3,0,4,1,2]),
  (![2,4,3,0,1],![1,2,0,4,3]),
  (![2,4,3,0,1],![1,0,4,2,3]),
  (![2,4,3,0,1],![4,0,1,2,3]),
  (![2,4,3,0,1],![4,2,0,1,3]),
  (![2,4,3,0,1],![4,3,0,1,2]),
  (![2,4,3,0,1],![4,3,1,2,0]),
  (![2,4,3,1,0],![3,2,0,4,1]),
  (![2,4,3,1,0],![3,2,4,0,1]),
  (![2,4,3,1,0],![1,3,0,4,2]),
  (![2,4,3,1,0],![1,3,4,0,2]),
  (![2,4,3,1,0],![3,0,1,4,2]),
  (![2,4,3,1,0],![3,0,4,2,1]),
  (![2,4,3,1,0],![1,2,0,4,3]),
  (![2,4,3,1,0],![1,2,4,0,3]),
  (![2,4,3,1,0],![1,0,4,2,3]),
  (![2,4,3,1,0],![4,0,1,2,3]),
  (![2,4,3,1,0],![4,2,1,0,3]),
  (![2,4,3,1,0],![4,3,1,0,2]),
  (![2,4,3,1,0],![4,3,0,2,1]),
  (![0,1,4,2,3],![0,1,3,4,2]),
  (![0,1,4,2,3],![1,0,3,4,2]),
  (![1,0,4,2,3],![2,3,1,4,0]),
  (![1,0,4,2,3],![2,3,0,4,1]),
  (![1,0,4,2,3],![3,2,1,4,0]),
  (![1,0,4,2,3],![3,2,0,4,1]),
  (![1,0,4,2,3],![3,4,0,1,2]),
  (![1,0,4,2,3],![3,4,1,0,2]),
  (![1,0,4,2,3],![2,4,3,0,1]),
  (![1,0,4,2,3],![2,4,3,1,0]),
  (![1,0,4,2,3],![4,2,3,0,1]),
  (![1,0,4,2,3],![4,2,3,1,0]),
  (![1,0,4,2,3],![4,3,0,1,2]),
  (![1,0,4,2,3],![4,3,1,0,2]),
  (![1,4,0,2,3],![2,3,1,4,0]),
  (![1,4,0,2,3],![2,0,3,4,1]),
  (![1,4,0,2,3],![2,3,4,0,1]),
  (![1,4,0,2,3],![2,3,4,1,0]),
  (![1,4,0,2,3],![3,2,1,4,0]),
  (![1,4,0,2,3],![3,2,4,0,1]),
  (![1,4,0,2,3],![3,2,4,1,0]),
  (![1,4,0,2,3],![3,0,1,4,2]),
  (![1,4,0,2,3],![3,0,4,1,2]),
  (![1,4,0,2,3],![4,2,3,0,1]),
  (![1,4,0,2,3],![4,2,3,1,0]),
  (![1,4,0,2,3],![4,0,3,1,2]),
  (![1,4,0,2,3],![4,3,1,0,2]),
  (![1,4,2,0,3],![3,0,2,4,1]),
  (![1,4,2,0,3],![4,3,2,1,0]),
  (![1,4,2,3,0],![4,0,2,3,1]),
  (![0,4,1,2,3],![1,2,3,4,0]),
  (![0,4,1,2,3],![0,2,3,4,1]),
  (![0,4,1,2,3],![1,0,3,4,2]),
  (![0,4,1,2,3],![1,3,0,4,2]),
  (![0,4,1,2,3],![1,3,4,0,2]),
  (![0,4,1,2,3],![0,3,4,1,2]),
  (![4,0,1,2,3],![1,2,3,4,0]),
  (![4,0,1,2,3],![2,3,0,4,1]),
  (![4,0,1,2,3],![2,3,4,0,1]),
  (![4,0,1,2,3],![2,3,4,1,0]),
  (![4,0,1,2,3],![3,2,0,4,1]),
  (![4,0,1,2,3],![3,2,4,0,1]),
  (![4,0,1,2,3],![3,2,4,1,0]),
  (![4,0,1,2,3],![1,3,0,4,2]),
  (![4,0,1,2,3],![1,3,4,0,2]),
  (![4,0,1,2,3],![3,4,0,1,2]),
  (![4,0,1,2,3],![2,4,3,0,1]),
  (![4,0,1,2,3],![2,4,3,1,0]),
  (![4,0,1,2,3],![1,4,3,0,2]),
  (![4,1,0,2,3],![2,1,3,4,0]),
  (![4,1,0,2,3],![2,0,3,4,1]),
  (![4,1,0,2,3],![1,0,3,4,2]),
  (![4,1,0,2,3],![3,0,1,4,2]),
  (![4,1,0,2,3],![3,1,4,0,2]),
  (![4,1,0,2,3],![3,0,4,1,2]),
  (![4,1,2,0,3],![3,1,2,4,0]),
  (![4,1,2,0,3],![3,0,2,4,1]),
  (![0,4,2,1,3],![1,3,2,4,0]),
  (![0,4,2,1,3],![0,3,2,4,1]),
  (![4,0,2,1,3],![1,3,2,4,0]),
  (![4,0,2,1,3],![3,4,2,0,1]),
  (![4,2,0,1,3],![2,3,1,4,0]),
  (![4,2,0,1,3],![2,0,3,4,1]),
  (![4,2,0,1,3],![2,3,4,0,1]),
  (![4,2,0,1,3],![1,0,3,4,2]),
  (![4,2,0,1,3],![1,3,4,0,2]),
  (![4,2,0,1,3],![1,3,4,2,0]),
  (![4,2,0,1,3],![3,0,1,4,2]),
  (![4,2,0,1,3],![3,4,1,0,2]),
  (![4,2,0,1,3],![3,4,1,2,0]),
  (![4,2,0,1,3],![3,0,4,2,1]),
  (![4,2,0,1,3],![2,4,3,0,1]),
  (![4,2,0,1,3],![1,4,3,0,2]),
  (![4,2,0,1,3],![1,4,3,2,0]),
  (![4,2,1,0,3],![2,0,3,4,1]),
  (![4,2,1,0,3],![2,3,0,4,1]),
  (![4,2,1,0,3],![2,3,4,1,0]),
  (![4,2,1,0,3],![1,0,3,4,2]),
  (![4,2,1,0,3],![1,3,0,4,2]),
  (![4,2,1,0,3],![1,3,4,2,0]),
  (![4,2,1,0,3],![3,0,4,1,2]),
  (![4,2,1,0,3],![3,4,0,1,2]),
  (![4,2,1,0,3],![3,0,4,2,1]),
  (![4,2,1,0,3],![3,4,0,2,1]),
  (![4,2,1,0,3],![2,4,3,1,0]),
  (![4,2,1,0,3],![1,4,3,2,0]),
  (![4,2,1,3,0],![2,0,4,3,1]),
  (![4,2,1,3,0],![2,4,0,3,1]),
  (![4,2,1,3,0],![1,0,4,3,2]),
  (![4,2,1,3,0],![1,4,0,3,2]),
  (![4,0,2,3,1],![1,4,2,3,0]),
  (![4,2,0,3,1],![2,4,1,3,0]),
  (![4,2,0,3,1],![1,0,4,3,2]),
  (![4,2,3,0,1],![2,3,1,4,0]),
  (![4,2,3,0,1],![2,3,4,1,0]),
  (![4,2,3,0,1],![1,3,0,4,2]),
  (![4,2,3,0,1],![1,3,4,2,0]),
  (![4,2,3,0,1],![3,0,1,4,2]),
  (![4,2,3,0,1],![3,0,4,1,2]),
  (![4,2,3,0,1],![3,4,0,1,2]),
  (![4,2,3,0,1],![3,4,1,2,0]),
  (![4,2,3,0,1],![2,0,1,4,3]),
  (![4,2,3,0,1],![2,0,4,1,3]),
  (![4,2,3,0,1],![2,4,0,1,3]),
  (![4,2,3,0,1],![1,0,4,2,3]),
  (![4,2,3,0,1],![1,4,0,2,3]),
  (![4,2,3,1,0],![2,3,0,4,1]),
  (![4,2,3,1,0],![2,3,4,0,1]),
  (![4,2,3,1,0],![1,3,0,4,2]),
  (![4,2,3,1,0],![1,3,4,0,2]),
  (![4,2,3,1,0],![3,0,1,4,2]),
  (![4,2,3,1,0],![3,4,1,0,2]),
  (![4,2,3,1,0],![3,0,4,2,1]),
  (![4,2,3,1,0],![3,4,0,2,1]),
  (![4,2,3,1,0],![2,0,1,4,3]),
  (![4,2,3,1,0],![2,4,1,0,3]),
  (![4,2,3,1,0],![1,0,4,2,3]),
  (![4,2,3,1,0],![1,4,0,2,3]),
  (![1,0,4,3,2],![2,4,1,3,0]),
  (![1,0,4,3,2],![2,4,0,3,1]),
  (![1,0,4,3,2],![4,2,1,3,0]),
  (![1,0,4,3,2],![4,2,0,3,1]),
  (![1,4,0,3,2],![2,0,4,3,1]),
  (![1,4,0,3,2],![4,2,1,3,0]),
  (![1,4,3,0,2],![2,3,1,4,0]),
  (![1,4,3,0,2],![2,3,0,4,1]),
  (![1,4,3,0,2],![2,3,4,1,0]),
  (![1,4,3,0,2],![3,2,1,4,0]),
  (![1,4,3,0,2],![3,2,0,4,1]),
  (![1,4,3,0,2],![3,2,4,1,0]),
  (![1,4,3,0,2],![3,0,4,2,1]),
  (![1,4,3,0,2],![2,0,1,4,3]),
  (![1,4,3,0,2],![2,0,4,1,3]),
  (![1,4,3,0,2],![4,0,1,2,3]),
  (![1,4,3,0,2],![4,2,0,1,3]),
  (![1,4,3,0,2],![4,3,1,2,0]),
  (![1,4,3,0,2],![4,3,0,2,1]),
  (![1,4,3,2,0],![2,3,0,4,1]),
  (![1,4,3,2,0],![2,3,4,0,1]),
  (![1,4,3,2,0],![3,2,0,4,1]),
  (![1,4,3,2,0],![3,2,4,0,1]),
  (![1,4,3,2,0],![3,0,1,4,2]),
  (![1,4,3,2,0],![3,0,4,1,2]),
  (![1,4,3,2,0],![2,0,1,4,3]),
  (![1,4,3,2,0],![2,0,4,1,3]),
  (![1,4,3,2,0],![4,2,0,1,3]),
  (![1,4,3,2,0],![4,2,1,0,3]),
  (![1,4,3,2,0],![4,3,0,1,2]),
  (![1,4,3,2,0],![4,3,1,0,2]),
  (![0,4,1,3,2],![1,2,4,3,0]),
  (![0,4,1,3,2],![0,2,4,3,1]),
  (![4,0,1,3,2],![1,2,4,3,0]),
  (![4,0,1,3,2],![2,4,0,3,1]),
  (![4,1,0,3,2],![2,1,4,3,0]),
  (![4,1,0,3,2],![2,0,4,3,1]),
  (![4,1,3,0,2],![3,1,4,2,0]),
  (![4,1,3,0,2],![3,0,4,2,1]),
  (![4,1,3,0,2],![2,0,1,4,3]),
  (![4,1,3,0,2],![2,1,0,4,3]),
  (![4,1,3,0,2],![2,0,4,1,3]),
  (![4,1,3,0,2],![1,0,4,2,3]),
  (![4,1,3,2,0],![3,0,1,4,2]),
  (![4,1,3,2,0],![3,1,0,4,2]),
  (![4,1,3,2,0],![3,1,4,0,2]),
  (![4,1,3,2,0],![3,0,4,1,2]),
  (![4,1,3,2,0],![2,0,1,4,3]),
  (![4,1,3,2,0],![2,1,0,4,3]),
  (![4,1,3,2,0],![2,1,4,0,3]),
  (![4,1,3,2,0],![2,0,4,1,3]),
  (![0,4,3,1,2],![1,3,4,2,0]),
  (![0,4,3,1,2],![0,3,4,2,1]),
  (![0,4,3,1,2],![1,2,0,4,3]),
  (![0,4,3,1,2],![1,2,4,0,3]),
  (![0,4,3,1,2],![0,2,1,4,3]),
  (![0,4,3,1,2],![1,0,4,2,3]),
  (![4,0,3,1,2],![2,3,1,4,0]),
  (![4,0,3,1,2],![2,3,0,4,1]),
  (![4,0,3,1,2],![2,3,4,0,1]),
  (![4,0,3,1,2],![3,2,1,4,0]),
  (![4,0,3,1,2],![3,2,0,4,1]),
  (![4,0,3,1,2],![3,2,4,0,1]),
  (![4,0,3,1,2],![1,3,4,2,0]),
  (![4,0,3,1,2],![3,4,1,2,0]),
  (![4,0,3,1,2],![3,4,0,2,1]),
  (![4,0,3,1,2],![1,2,0,4,3]),
  (![4,0,3,1,2],![1,2,4,0,3]),
  (![4,0,3,1,2],![2,4,1,0,3]),
  (![4,0,3,1,2],![1,4,0,2,3]),
  (![4,3,0,1,2],![1,2,3,4,0]),
  (![4,3,0,1,2],![2,0,3,4,1]),
  (![4,3,0,1,2],![3,2,1,4,0]),
  (![4,3,0,1,2],![3,2,4,0,1]),
  (![4,3,0,1,2],![3,4,1,2,0]),
  (![4,3,0,1,2],![3,0,4,2,1]),
  (![4,3,0,1,2],![1,2,4,0,3]),
  (![4,3,0,1,2],![2,0,1,4,3]),
  (![4,3,0,1,2],![2,4,1,0,3]),
  (![4,3,0,1,2],![2,4,3,0,1]),
  (![4,3,0,1,2],![1,0,4,2,3]),
  (![4,3,0,1,2],![1,4,3,2,0]),
  (![4,3,1,0,2],![1,2,3,4,0]),
  (![4,3,1,0,2],![2,0,3,4,1]),
  (![4,3,1,0,2],![3,2,0,4,1]),
  (![4,3,1,0,2],![3,2,4,1,0]),
  (![4,3,1,0,2],![3,0,4,2,1]),
  (![4,3,1,0,2],![3,4,0,2,1]),
  (![4,3,1,0,2],![1,2,0,4,3]),
  (![4,3,1,0,2],![2,0,4,1,3]),
  (![4,3,1,0,2],![2,4,0,1,3]),
  (![4,3,1,0,2],![2,4,3,1,0]),
  (![4,3,1,0,2],![1,0,4,2,3]),
  (![4,3,1,0,2],![1,4,0,2,3]),
  (![4,3,1,0,2],![1,4,3,2,0]),
  (![4,3,1,2,0],![2,0,3,4,1]),
  (![4,3,1,2,0],![3,2,0,4,1]),
  (![4,3,1,2,0],![3,2,4,0,1]),
  (![4,3,1,2,0],![1,0,3,4,2]),
  (![4,3,1,2,0],![3,0,4,1,2]),
  (![4,3,1,2,0],![3,4,0,1,2]),
  (![4,3,1,2,0],![1,2,0,4,3]),
  (![4,3,1,2,0],![1,2,4,0,3]),
  (![4,3,1,2,0],![2,0,4,1,3]),
  (![4,3,1,2,0],![2,4,0,1,3]),
  (![4,3,1,2,0],![2,4,3,0,1]),
  (![4,3,1,2,0],![1,4,3,0,2]),
  (![0,4,3,2,1],![1,3,0,4,2]),
  (![0,4,3,2,1],![1,3,4,0,2]),
  (![0,4,3,2,1],![0,3,1,4,2]),
  (![0,4,3,2,1],![0,3,4,1,2]),
  (![0,4,3,2,1],![1,2,0,4,3]),
  (![0,4,3,2,1],![1,2,4,0,3]),
  (![0,4,3,2,1],![0,2,1,4,3]),
  (![0,4,3,2,1],![0,2,4,1,3]),
  (![4,0,3,2,1],![2,3,1,4,0]),
  (![4,0,3,2,1],![2,3,4,1,0]),
  (![4,0,3,2,1],![3,2,1,4,0]),
  (![4,0,3,2,1],![3,2,4,1,0]),
  (![4,0,3,2,1],![1,3,0,4,2]),
  (![4,0,3,2,1],![1,3,4,0,2]),
  (![4,0,3,2,1],![3,4,0,1,2]),
  (![4,0,3,2,1],![3,4,1,0,2]),
  (![4,0,3,2,1],![1,2,0,4,3]),
  (![4,0,3,2,1],![1,2,4,0,3]),
  (![4,0,3,2,1],![2,4,0,1,3]),
  (![4,0,3,2,1],![2,4,1,0,3]),
  (![4,3,0,2,1],![1,2,3,4,0]),
  (![4,3,0,2,1],![3,2,1,4,0]),
  (![4,3,0,2,1],![3,2,4,1,0]),
  (![4,3,0,2,1],![1,0,3,4,2]),
  (![4,3,0,2,1],![3,0,1,4,2]),
  (![4,3,0,2,1],![3,0,4,1,2]),
  (![4,3,0,2,1],![3,4,1,0,2]),
  (![4,3,0,2,1],![1,2,4,0,3]),
  (![4,3,0,2,1],![2,0,1,4,3]),
  (![4,3,0,2,1],![2,0,4,1,3]),
  (![4,3,0,2,1],![2,4,1,0,3]),
  (![4,3,0,2,1],![2,4,3,1,0]),
  (![4,3,0,2,1],![1,4,3,0,2]),
  (![4,3,2,0,1],![3,4,2,1,0]),
  (![4,3,2,0,1],![1,0,2,4,3]),
  (![4,3,2,1,0],![3,0,2,4,1]),
  (![4,3,2,1,0],![3,4,2,0,1]),
  (![4,3,2,1,0],![1,0,2,4,3]),
  (![4,3,2,1,0],![1,4,2,0,3])]

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 30000 in
lemma pool_mem (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ pool := by
  rw [← matchPool_sound candidates pool (by decide +kernel)]
  exact candidates_mem p s ok

end Tied31

namespace Tied31
def reps0 : List Block := [
  [anchor]]
def reps1 : List Block := [
  [anchor,(![0,1,3,4,2],![0,1,4,2,3])],
  [anchor,(![0,1,3,4,2],![1,0,4,2,3])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1])],
  [anchor,(![0,2,1,4,3],![1,3,4,0,2])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3])],
  [anchor,(![0,2,3,4,1],![1,3,4,0,2])],
  [anchor,(![0,2,3,4,1],![1,4,0,2,3])],
  [anchor,(![1,0,2,4,3],![3,4,2,0,1])],
  [anchor,(![1,0,2,4,3],![3,4,2,1,0])],
  [anchor,(![1,0,3,4,2],![2,3,4,0,1])],
  [anchor,(![1,0,3,4,2],![2,3,4,1,0])],
  [anchor,(![1,2,3,4,0],![2,4,0,1,3])],
  [anchor,(![1,2,3,4,0],![2,4,1,0,3])],
  [anchor,(![1,2,3,4,0],![3,4,0,1,2])],
  [anchor,(![1,2,3,4,0],![3,4,1,0,2])]]
def reps2 : List Block := [
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])],
  [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![1,4,3,2,0])],
  [anchor,(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])],
  [anchor,(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![1,4,3,2,0])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![0,3,1,2,4])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![1,3,0,2,4])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![2,1,0,4,3],![4,0,3,1,2])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![2,1,0,4,3],![4,1,3,0,2])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,0,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,1,0])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,0,4,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,1,4,0])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,4,0,3],![2,3,0,4,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,4,0,3],![2,3,1,4,0])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,0,4,3],![4,0,3,2,1])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,4,3,0],![4,0,1,3,2])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,4,3,0],![4,1,0,3,2])],
  [anchor,(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![0,3,1,2,4])],
  [anchor,(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![1,3,0,2,4])],
  [anchor,(![0,2,1,4,3],![1,3,4,0,2]),(![2,1,0,4,3],![4,0,3,1,2])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![2,4,3,0,1])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![2,4,3,1,0])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![3,2,0,4,1])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![3,2,1,4,0])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,2,4,0,3],![2,3,0,4,1])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,2,4,0,3],![2,3,1,4,0])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![2,1,4,3,0],![4,0,1,3,2])],
  [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![2,1,4,3,0],![4,1,0,3,2])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,0,3,2,4],![3,2,0,1,4])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,0,3,2,4],![3,2,1,0,4])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,0,1,2])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,1,0,2])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![3,2,4,0,1])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![3,2,4,1,0])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![4,2,3,0,1])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![4,2,3,1,0])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,4,3,2,0],![4,2,0,1,3])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,4,3,2,0],![4,2,1,0,3])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![4,0,3,1,2],![3,4,0,2,1])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![4,0,3,2,1],![2,4,0,1,3])],
  [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![4,0,3,2,1],![2,4,1,0,3])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,0,3,2,4],![3,2,1,0,4])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,2,3,4,0],![4,3,1,0,2])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![3,2,4,0,1])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![3,2,4,1,0])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![4,2,3,0,1])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![4,2,3,1,0])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,4,3,2,0],![4,2,0,1,3])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,4,3,2,0],![4,2,1,0,3])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![4,0,3,2,1],![2,4,0,1,3])],
  [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![4,0,3,2,1],![2,4,1,0,3])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,2,4,3],![3,4,2,0,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,2,4,3],![3,4,2,1,0])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,0,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,1,0])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,0,3,2,4],![2,3,0,1,4])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![4,0,3,1,2],![3,2,0,4,1])],
  [anchor,(![0,2,3,4,1],![1,3,4,0,2]),(![1,0,2,4,3],![3,4,2,1,0])],
  [anchor,(![0,2,3,4,1],![1,3,4,0,2]),(![1,3,0,4,2],![4,2,3,1,0])]]
def reps3 : List Block := [
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1]),(![4,1,2,0,3],![3,0,2,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1]),(![4,1,2,0,3],![3,1,2,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![1,4,3,2,0]),(![4,1,2,0,3],![3,0,2,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1]),(![4,1,2,0,3],![3,0,2,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1]),(![4,1,2,0,3],![3,1,2,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![1,4,3,2,0]),(![4,1,2,0,3],![3,1,2,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![0,3,1,2,4]),(![2,1,0,4,3],![4,0,3,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![0,3,1,2,4]),(![2,1,0,4,3],![4,1,3,0,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![0,3,1,2,4]),(![3,1,2,4,0],![4,0,2,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![0,3,1,2,4]),(![3,1,2,4,0],![4,1,2,0,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![1,3,0,2,4]),(![2,1,0,4,3],![4,0,3,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![1,3,0,2,4]),(![2,1,0,4,3],![4,1,3,0,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![1,3,0,2,4]),(![3,1,2,4,0],![4,0,2,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![1,3,0,2,4]),(![3,1,2,4,0],![4,1,2,0,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,4,0,3],![2,3,0,4,1]),(![4,1,2,0,3],![3,1,2,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,4,0,3],![2,3,1,4,0]),(![4,1,2,0,3],![3,1,2,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,0,4,3],![4,0,3,2,1]),(![2,1,4,3,0],![4,0,1,3,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,0,4,3],![4,0,3,2,1]),(![2,1,4,3,0],![4,1,0,3,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![0,3,1,2,4]),(![2,1,0,4,3],![4,0,3,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![0,3,1,2,4]),(![3,1,2,4,0],![4,0,2,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![1,3,0,2,4]),(![2,1,0,4,3],![4,0,3,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![1,3,0,2,4]),(![3,1,2,4,0],![4,0,2,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,0,1,2]),(![1,3,0,4,2],![4,2,3,0,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,0,1,2]),(![1,3,0,4,2],![4,2,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,0,1,2]),(![4,1,0,3,2],![2,0,4,3,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,0,1,2]),(![4,1,0,3,2],![2,1,4,3,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,1,0,2]),(![1,3,0,4,2],![4,2,3,0,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,1,0,2]),(![4,1,0,3,2],![2,0,4,3,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![3,2,4,1,0]),(![4,1,0,3,2],![2,0,4,3,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,1,4],![1,3,0,2,4]),(![1,2,3,4,0],![4,3,1,0,2]),(![1,3,0,4,2],![4,2,3,1,0])]]

end Tied31

namespace Tied31

def orb000 : Block := [anchor]
def orb000data : List Witness := [
  .inl (0,0,2,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (18,0,![0,1,2,3,4]),
  .inr (19,0,![0,1,2,3,4]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inr (16,0,![0,1,2,3,4]),
  .inr (17,0,![0,1,2,3,4]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (16,1,![3,2,1,0,4]),
  .inr (17,1,![3,2,1,0,4]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inr (7,0,![1,0,2,3,4]),
  .inr (6,0,![1,0,2,3,4]),
  .inr (8,0,![1,0,2,3,4]),
  .inr (10,0,![1,0,2,3,4]),
  .inl (0,0,4,1,[(1,0,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inr (11,0,![1,0,2,3,4]),
  .inr (9,0,![1,0,2,3,4]),
  .inr (7,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (10,0,![0,1,2,3,4]),
  .inl (0,1,4,1,[(1,1,1),(1,2,1),(1,3,1)]),
  .inr (8,0,![0,1,2,3,4]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (9,0,![0,1,2,3,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (17,1,![3,2,0,1,4]),
  .inr (16,1,![3,2,0,1,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inr (17,0,![1,0,2,3,4]),
  .inr (16,0,![1,0,2,3,4]),
  .inr (19,0,![1,0,2,3,4]),
  .inr (18,0,![1,0,2,3,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,2,1),(1,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,0,-1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (12,0,![0,1,4,2,3]),
  .inr (13,0,![0,1,4,2,3]),
  .inr (13,0,![0,1,4,3,2]),
  .inr (12,0,![0,1,4,3,2]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inr (7,0,![0,1,3,2,4]),
  .inr (6,0,![0,1,3,2,4]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (6,0,![1,0,3,2,4]),
  .inr (7,0,![1,0,3,2,4]),
  .inr (6,0,![1,0,3,4,2]),
  .inr (7,0,![1,0,3,4,2]),
  .inl (0,1,3,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (7,0,![0,1,3,4,2]),
  .inr (6,0,![0,1,3,4,2]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1),(1,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,1,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (0,0,![0,1,2,3,4]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (14,0,![0,1,2,3,4]),
  .inr (15,0,![0,1,2,3,4]),
  .inr (15,0,![1,0,2,3,4]),
  .inr (14,0,![1,0,2,3,4]),
  .inr (14,0,![0,1,3,4,2]),
  .inr (15,0,![0,1,3,4,2]),
  .inr (15,0,![1,0,4,2,3]),
  .inr (14,0,![1,0,4,2,3]),
  .inr (14,0,![0,1,4,2,3]),
  .inr (15,0,![0,1,4,2,3]),
  .inr (15,0,![1,0,3,4,2]),
  .inr (14,0,![1,0,3,4,2]),
  .inr (16,0,![0,1,3,4,2]),
  .inr (17,0,![0,1,3,4,2]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inr (16,1,![4,3,1,0,2]),
  .inr (17,1,![4,3,1,0,2]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inr (18,0,![0,1,3,4,2]),
  .inr (19,0,![0,1,3,4,2]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inr (15,1,![4,2,3,1,0]),
  .inr (14,1,![4,2,3,1,0]),
  .inr (14,1,![2,4,3,1,0]),
  .inr (15,1,![2,4,3,1,0]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inr (17,0,![0,1,3,2,4]),
  .inr (16,0,![0,1,3,2,4]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inr (19,0,![0,1,3,2,4]),
  .inr (18,0,![0,1,3,2,4]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (17,1,![2,3,1,0,4]),
  .inr (16,1,![2,3,1,0,4]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inr (11,0,![0,1,3,4,2]),
  .inr (9,0,![0,1,3,4,2]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (10,0,![0,1,3,4,2]),
  .inr (8,0,![0,1,3,4,2]),
  .inr (17,0,![1,0,3,4,2]),
  .inr (16,0,![1,0,3,4,2]),
  .inl (0,1,3,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (19,0,![1,0,3,4,2]),
  .inr (18,0,![1,0,3,4,2]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (17,1,![4,3,0,1,2]),
  .inr (16,1,![4,3,0,1,2]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (9,0,![1,0,3,4,2]),
  .inr (11,0,![1,0,3,4,2]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inr (8,0,![1,0,3,4,2]),
  .inr (10,0,![1,0,3,4,2]),
  .inr (3,0,![1,0,3,2,4]),
  .inr (5,0,![1,0,3,2,4]),
  .inr (4,0,![1,0,3,2,4]),
  .inr (2,0,![1,0,3,2,4]),
  .inr (5,0,![1,0,3,4,2]),
  .inr (3,0,![1,0,3,4,2]),
  .inr (2,0,![1,0,3,4,2]),
  .inr (4,0,![1,0,3,4,2]),
  .inl (0,0,4,1,[(1,0,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inr (10,0,![1,0,3,2,4]),
  .inr (8,0,![1,0,3,2,4]),
  .inr (9,0,![1,0,3,2,4]),
  .inr (11,0,![1,0,3,2,4]),
  .inr (5,0,![0,1,3,2,4]),
  .inr (3,0,![0,1,3,2,4]),
  .inr (4,0,![0,1,3,2,4]),
  .inr (2,0,![0,1,3,2,4]),
  .inr (5,0,![0,1,3,4,2]),
  .inr (3,0,![0,1,3,4,2]),
  .inr (4,0,![0,1,3,4,2]),
  .inr (2,0,![0,1,3,4,2]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inr (14,1,![4,2,3,0,1]),
  .inr (15,1,![4,2,3,0,1]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inr (15,1,![2,4,3,0,1]),
  .inr (14,1,![2,4,3,0,1]),
  .inl (0,2,3,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,4,1,[(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inr (10,0,![0,1,3,2,4]),
  .inr (8,0,![0,1,3,2,4]),
  .inr (11,0,![0,1,3,2,4]),
  .inr (9,0,![0,1,3,2,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inr (16,1,![2,3,0,1,4]),
  .inr (17,1,![2,3,0,1,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (18,0,![1,0,3,2,4]),
  .inr (19,0,![1,0,3,2,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inr (16,0,![1,0,3,2,4]),
  .inr (17,0,![1,0,3,2,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1)]),
  .inl (1,0,3,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1)]),
  .inr (12,0,![0,1,2,3,4]),
  .inr (13,0,![0,1,2,3,4]),
  .inr (13,0,![0,1,2,4,3]),
  .inr (12,0,![0,1,2,4,3]),
  .inr (14,1,![4,3,2,1,0]),
  .inr (15,1,![4,3,2,1,0]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (15,1,![3,4,2,1,0]),
  .inr (14,1,![3,4,2,1,0]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (17,0,![0,1,2,4,3]),
  .inl (0,0,2,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inr (16,0,![0,1,2,4,3]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inr (17,1,![4,2,1,0,3]),
  .inr (16,1,![4,2,1,0,3]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inr (19,0,![0,1,2,4,3]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (18,0,![0,1,2,4,3]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (3,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,4,3]),
  .inr (4,0,![0,1,2,4,3]),
  .inr (3,0,![0,1,2,4,3]),
  .inr (2,0,![0,1,2,4,3]),
  .inr (15,1,![4,3,2,0,1]),
  .inr (14,1,![4,3,2,0,1]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (14,1,![3,4,2,0,1]),
  .inr (15,1,![3,4,2,0,1]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (2,0,![1,0,2,3,4]),
  .inr (3,0,![1,0,2,3,4]),
  .inr (4,0,![1,0,2,3,4]),
  .inr (5,0,![1,0,2,3,4]),
  .inr (3,0,![1,0,2,4,3]),
  .inr (2,0,![1,0,2,4,3]),
  .inr (5,0,![1,0,2,4,3]),
  .inr (4,0,![1,0,2,4,3]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inr (11,0,![1,0,2,4,3]),
  .inr (9,0,![1,0,2,4,3]),
  .inr (8,0,![1,0,2,4,3]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inr (10,0,![1,0,2,4,3]),
  .inr (7,0,![1,0,2,4,3]),
  .inr (6,0,![1,0,2,4,3]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inr (11,0,![0,1,2,4,3]),
  .inr (9,0,![0,1,2,4,3]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inr (10,0,![0,1,2,4,3]),
  .inr (8,0,![0,1,2,4,3]),
  .inl (0,1,2,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inr (16,0,![1,0,2,4,3]),
  .inr (17,0,![1,0,2,4,3]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inr (18,0,![1,0,2,4,3]),
  .inr (19,0,![1,0,2,4,3]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inr (16,1,![4,2,0,1,3]),
  .inr (17,1,![4,2,0,1,3]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,0,-1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inr (7,0,![0,1,2,4,3]),
  .inr (6,0,![0,1,2,4,3]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,0,-1),(1,3,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,2,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inr (0,0,![0,1,2,4,3]),
  .inr (1,0,![0,1,2,4,3]),
  .inr (14,0,![1,0,3,2,4]),
  .inr (15,0,![1,0,3,2,4]),
  .inr (15,0,![0,1,3,2,4]),
  .inr (14,0,![0,1,3,2,4]),
  .inr (14,0,![1,0,4,3,2]),
  .inr (15,0,![1,0,4,3,2]),
  .inr (15,0,![0,1,2,4,3]),
  .inr (14,0,![0,1,2,4,3]),
  .inr (14,0,![1,0,2,4,3]),
  .inr (15,0,![1,0,2,4,3]),
  .inr (15,0,![0,1,4,3,2]),
  .inr (14,0,![0,1,4,3,2]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inr (17,1,![3,4,1,0,2]),
  .inr (16,1,![3,4,1,0,2]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inr (19,0,![0,1,4,3,2]),
  .inr (18,0,![0,1,4,3,2]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inr (17,0,![0,1,4,3,2]),
  .inr (16,0,![0,1,4,3,2]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inr (11,0,![0,1,4,3,2]),
  .inr (9,0,![0,1,4,3,2]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (10,0,![0,1,4,3,2]),
  .inr (8,0,![0,1,4,3,2]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (18,0,![1,0,4,3,2]),
  .inr (19,0,![1,0,4,3,2]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (16,1,![3,4,0,1,2]),
  .inr (17,1,![3,4,0,1,2]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (16,0,![1,0,4,3,2]),
  .inr (17,0,![1,0,4,3,2]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inr (9,0,![1,0,4,3,2]),
  .inr (11,0,![1,0,4,3,2]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inr (8,0,![1,0,4,3,2]),
  .inr (10,0,![1,0,4,3,2]),
  .inr (6,0,![1,0,4,3,2]),
  .inr (7,0,![1,0,4,3,2]),
  .inr (7,0,![0,1,4,3,2]),
  .inr (6,0,![0,1,4,3,2]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,1,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1),(1,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,2,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,1,-1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inr (13,0,![0,1,3,2,4]),
  .inr (12,0,![0,1,3,2,4]),
  .inr (12,0,![0,1,3,4,2]),
  .inr (13,0,![0,1,3,4,2]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inr (18,0,![0,1,4,2,3]),
  .inr (19,0,![0,1,4,2,3]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inr (16,1,![2,4,1,0,3]),
  .inr (17,1,![2,4,1,0,3]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inr (16,0,![0,1,4,2,3]),
  .inr (17,0,![0,1,4,2,3]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inr (14,1,![3,2,4,1,0]),
  .inr (15,1,![3,2,4,1,0]),
  .inr (15,1,![2,3,4,1,0]),
  .inr (14,1,![2,3,4,1,0]),
  .inr (7,0,![0,1,4,2,3]),
  .inr (6,0,![0,1,4,2,3]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inr (6,0,![1,0,4,2,3]),
  .inr (7,0,![1,0,4,2,3]),
  .inr (9,0,![1,0,4,2,3]),
  .inr (11,0,![1,0,4,2,3]),
  .inr (10,0,![1,0,4,2,3]),
  .inr (8,0,![1,0,4,2,3]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inr (5,0,![1,0,4,3,2]),
  .inr (3,0,![1,0,4,3,2]),
  .inr (2,0,![1,0,4,3,2]),
  .inr (4,0,![1,0,4,3,2]),
  .inr (4,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,2,3]),
  .inr (3,0,![1,0,4,2,3]),
  .inr (5,0,![1,0,4,2,3]),
  .inr (11,0,![0,1,4,2,3]),
  .inr (9,0,![0,1,4,2,3]),
  .inr (10,0,![0,1,4,2,3]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inr (8,0,![0,1,4,2,3]),
  .inl (1,1,4,1,[(0,0,-1),(1,1,-1)]),
  .inr (17,1,![2,4,0,1,3]),
  .inr (16,1,![2,4,0,1,3]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inr (19,0,![1,0,4,2,3]),
  .inr (18,0,![1,0,4,2,3]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inr (17,0,![1,0,4,2,3]),
  .inr (16,0,![1,0,4,2,3]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,3,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,1,1),(1,2,1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inr (5,0,![0,1,4,3,2]),
  .inr (4,0,![0,1,4,3,2]),
  .inr (3,0,![0,1,4,3,2]),
  .inr (2,0,![0,1,4,3,2]),
  .inr (4,0,![0,1,4,2,3]),
  .inr (5,0,![0,1,4,2,3]),
  .inr (2,0,![0,1,4,2,3]),
  .inr (3,0,![0,1,4,2,3]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inr (14,1,![2,3,4,0,1]),
  .inr (15,1,![2,3,4,0,1]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inr (15,1,![3,2,4,0,1]),
  .inr (14,1,![3,2,4,0,1]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(1,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,2,1),(1,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,2,1),(1,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,0,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(1,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb000valid : sweep orb000 reps1 (extensions orb000 pool) orb000data = true := by decide +kernel
theorem orb000step : advance orb000 reps1 :=
  step pool_mem (by simp [orb000]) (by decide +kernel) orb000valid

end Tied31

namespace Tied31

def orb100 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3])]
def orb100data : List Witness := [
  .inl (0,0,2,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,3,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,3,[(0,0,-2),(1,2,-2),(1,3,-1),(2,0,2),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,2,2),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,4),(1,2,1),(1,3,2),(2,0,-1),(2,1,-3),(2,2,-2),(2,3,-4)]),
  .inl (0,0,2,3,[(0,0,2),(1,2,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,2),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,-1),(1,3,-2),(2,0,1),(2,1,3),(2,2,2),(2,3,4)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inr (1,1,![0,1,2,4,3]),
  .inr (0,1,![0,1,2,4,3]),
  .inl (1,0,3,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (0,1,![1,0,2,4,3]),
  .inr (1,1,![1,0,2,4,3]),
  .inl (0,1,3,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,3,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,1),(1,3,2),(2,0,-3),(2,1,-1),(2,2,-2),(2,3,-4)]),
  .inl (0,0,2,3,[(0,0,2),(1,2,-2),(1,3,-1),(2,0,3),(2,1,2),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,2,-2),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,4),(1,2,-1),(1,3,-2),(2,0,3),(2,1,1),(2,2,2),(2,3,4)]),
  .inl (0,1,2,3,[(0,0,-2),(1,2,-1),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,2,3,[(0,0,3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inr (1,0,![1,0,3,4,2]),
  .inr (0,0,![1,0,3,4,2]),
  .inl (0,0,2,3,[(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(2,3,2)]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (1,0,![0,1,3,4,2]),
  .inr (0,0,![0,1,3,4,2]),
  .inl (1,0,3,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,2,3,[(0,0,1),(1,2,-2),(1,3,-1),(2,0,3),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,4),(1,2,-2),(1,3,-1),(2,0,3),(2,1,1),(2,2,4),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,2,-1),(1,3,1),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,2,3,[(1,2,-2),(1,3,-1),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inl (0,1,2,3,[(0,0,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,2),(1,3,1),(2,0,-3),(2,1,-1),(2,2,-4),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,-1),(1,3,1),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,2,3,[(0,0,3),(1,2,-1),(1,3,1),(2,0,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (0,0,![0,1,2,3,4]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (0,0,![1,0,2,3,4]),
  .inr (1,0,![1,0,2,3,4]),
  .inl (0,2,3,3,[(0,0,1),(1,2,1),(1,3,-1),(2,0,-1),(2,2,1),(2,3,-1)]),
  .inl (0,0,2,3,[(0,0,2),(1,2,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-2)]),
  .inr (1,1,![1,0,4,3,2]),
  .inr (0,1,![1,0,4,3,2]),
  .inl (0,2,3,3,[(0,0,-1),(1,2,1),(1,3,-1),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inl (0,1,2,3,[(0,0,-2),(1,2,-1),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,1,2,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,1),(2,1,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,1,2,3,[(0,0,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,1),(1,3,2),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,1),(1,3,-1),(2,0,-1),(2,1,1),(2,2,-2),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,2,1),(1,3,2),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,2,3,[(0,0,1),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,4),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,2,2),(2,3,-2)]),
  .inr (1,1,![0,1,4,3,2]),
  .inr (0,1,![0,1,4,3,2]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,1),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,2),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,2),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,2,3,3,[(0,0,1),(1,2,1),(1,3,-1),(2,1,1),(2,2,1),(2,3,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,2,3,3,[(0,0,-1),(1,2,1),(1,3,-1),(2,0,1),(2,2,1),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inr (0,1,![1,0,3,2,4]),
  .inr (1,1,![1,0,3,2,4]),
  .inr (1,1,![0,1,3,2,4]),
  .inr (0,1,![0,1,3,2,4]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,4),(1,2,1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-2),(2,3,2)]),
  .inl (0,1,2,3,[(0,0,-1),(1,2,-1),(1,3,1),(2,0,-1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,-1),(1,3,1),(2,0,-1),(2,1,1),(2,2,2),(2,3,-2)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inr (0,0,![1,0,4,2,3]),
  .inr (1,0,![1,0,4,2,3]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,-2),(1,3,-1),(2,0,1),(2,1,3),(2,2,4),(2,3,2)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,1),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inr (1,0,![0,1,4,2,3]),
  .inr (0,0,![0,1,4,2,3]),
  .inl (0,1,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,3,[(0,0,-1),(1,2,-2),(1,3,-1),(2,0,1),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,4),(1,2,2),(1,3,1),(2,0,-1),(2,1,-3),(2,2,-4),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,2,1),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb100valid : sweep orb100 reps2 (extensions orb100 pool) orb100data = true := by decide +kernel
theorem orb100step : advance orb100 reps2 :=
  step pool_mem (by simp [orb100]) (by decide +kernel) orb100valid

def orb101 : Block := [anchor,(![0,1,3,4,2],![1,0,4,2,3])]
def orb101data : List Witness := [
  .inr (2,1,![0,1,2,4,3]),
  .inr (3,1,![0,1,2,4,3]),
  .inr (3,1,![1,0,2,4,3]),
  .inr (2,1,![1,0,2,4,3]),
  .inr (3,0,![1,0,3,4,2]),
  .inr (2,0,![1,0,3,4,2]),
  .inr (3,0,![0,1,3,4,2]),
  .inr (2,0,![0,1,3,4,2]),
  .inr (3,0,![0,1,2,3,4]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (2,0,![1,0,2,3,4]),
  .inr (3,0,![1,0,2,3,4]),
  .inr (2,1,![1,0,4,3,2]),
  .inr (3,1,![1,0,4,3,2]),
  .inr (2,1,![0,1,4,3,2]),
  .inr (3,1,![0,1,4,3,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,1),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,2),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,2),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,1),(1,3,-1),(2,0,3),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inr (3,1,![1,0,3,2,4]),
  .inr (2,1,![1,0,3,2,4]),
  .inr (2,1,![0,1,3,2,4]),
  .inr (3,1,![0,1,3,2,4]),
  .inr (2,0,![1,0,4,2,3]),
  .inr (3,0,![1,0,4,2,3]),
  .inr (3,0,![0,1,4,2,3]),
  .inr (2,0,![0,1,4,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb101valid : sweep orb101 reps2 (extensions orb101 pool) orb101data = true := by decide +kernel
theorem orb101step : advance orb101 reps2 :=
  step pool_mem (by simp [orb101]) (by decide +kernel) orb101valid

def orb102 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2])]
def orb102data : List Witness := [
  .inr (5,0,![0,1,2,3,4]),
  .inr (4,0,![0,1,2,3,4]),
  .inl (0,1,2,1,[(0,0,1),(1,1,1),(2,0,-1),(2,2,-1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,1,-1),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,1),(1,3,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (1,2,4,1,[(0,0,1),(1,3,-1),(2,0,-1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,4,1,[(1,3,1),(2,0,1),(2,1,1)]),
  .inr (6,1,![0,3,4,1,2]),
  .inr (7,1,![0,3,4,1,2]),
  .inr (2,1,![0,3,4,2,1]),
  .inr (0,1,![0,3,4,2,1]),
  .inl (1,0,3,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,1),(1,2,3),(1,3,2),(2,0,1),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,4),(1,1,-2),(1,2,-1),(1,3,-3),(2,0,2),(2,1,1),(2,2,3),(2,3,4)]),
  .inl (0,1,2,2,[(0,0,-1),(1,1,1),(1,2,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,1,1),(1,2,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,1),(1,2,1),(2,0,1),(2,1,-1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,2,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,1),(1,2,2),(1,3,3),(2,0,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,-2),(2,1,-1),(2,2,-4),(2,3,-3)]),
  .inl (0,0,1,1,[(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inr (7,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,1),(1,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (0,0,![0,1,2,4,3]),
  .inr (2,0,![0,1,2,4,3]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,1,3,2,[(0,0,1),(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,1,1),(1,3,1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inr (5,1,![0,3,4,1,2]),
  .inr (4,1,![0,3,4,1,2]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,2,1),(2,1,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,1,[(1,2,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,2,1),(1,3,-1),(2,0,1),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,1),(1,3,1),(2,0,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb102valid : sweep orb102 reps2 (extensions orb102 pool) orb102data = true := by decide +kernel
theorem orb102step : advance orb102 reps2 :=
  step pool_mem (by simp [orb102]) (by decide +kernel) orb102valid

def orb103 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1])]
def orb103data : List Witness := [
  .inl (0,0,3,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,1,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,1),(1,1,1),(2,0,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,1),(1,2,3),(1,3,2),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,2),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-1),(1,2,3),(1,3,2),(2,0,2),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-4)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-1),(1,3,1),(2,1,-2),(2,2,-1),(2,3,-3)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-4),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-4)]),
  .inl (0,0,1,2,[(0,0,-3),(1,1,-1),(1,2,2),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(2,3,-3)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inr (12,1,![0,4,3,2,1]),
  .inr (13,1,![0,4,3,2,1]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,3,2,[(0,0,1),(1,1,1),(1,2,1),(2,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,3),(1,1,1),(1,2,3),(1,3,2),(2,0,-2),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,4),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,6),(2,1,2),(2,2,1),(2,3,3)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,6),(2,1,2),(2,2,1),(2,3,3)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,-2),(1,3,-3),(2,0,4),(2,1,-1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,1),(1,2,3),(1,3,2),(2,0,-1),(2,2,-2),(2,3,-3)]),
  .inr (9,1,![0,4,3,2,1]),
  .inr (8,1,![0,4,3,2,1]),
  .inr (10,1,![0,4,3,2,1]),
  .inr (11,1,![0,4,3,2,1]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1)]),
  .inl (0,1,2,3,[(1,1,2),(1,3,1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,3,[(0,0,1),(1,1,3),(1,2,1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,1,2,5,[(0,0,-1),(1,1,2),(1,2,-1),(1,3,1),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-1),(1,3,1),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(0,0,-1),(1,1,3),(1,2,-1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,2),(1,2,4),(1,3,1),(2,0,2),(2,1,-4),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,6,[(0,0,5),(1,1,2),(1,2,4),(1,3,1),(2,0,2),(2,1,-4),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,2),(1,2,1),(1,3,3),(2,0,-1),(2,1,-5),(2,2,-3),(2,3,-4)]),
  .inl (0,0,1,2,[(0,0,5),(1,1,-2),(1,2,1),(1,3,-1),(2,0,-2),(2,1,1),(2,2,-4),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,5),(1,1,1),(1,2,3),(1,3,-1),(2,0,-3),(2,1,1),(2,2,-4),(2,3,-2)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inr (13,0,![0,1,2,3,4]),
  .inr (12,0,![0,1,2,3,4]),
  .inr (7,0,![1,0,2,4,3]),
  .inr (14,0,![0,1,2,3,4]),
  .inr (15,0,![0,1,2,3,4]),
  .inr (16,0,![0,1,2,3,4]),
  .inl (0,0,4,2,[(0,0,-1),(1,1,-2),(1,2,-1),(2,0,3),(2,1,1),(2,2,2)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (10,0,![0,1,2,3,4]),
  .inr (8,0,![0,1,2,3,4]),
  .inr (9,0,![0,1,2,3,4]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1)]),
  .inr (16,1,![0,4,3,2,1]),
  .inr (15,1,![0,4,3,2,1]),
  .inr (14,1,![0,4,3,2,1]),
  .inr (7,1,![4,0,3,1,2]),
  .inl (0,1,3,1,[(0,0,-1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,1),(2,0,-1),(2,1,-1),(2,3,-2)]),
  .inl (0,1,3,2,[(0,0,1),(1,1,1),(2,1,1),(2,3,-1)]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,1),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,-1),(2,1,-2),(2,2,-4),(2,3,-3)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-2)]),
  .inl (0,0,1,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-1),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,5,[(0,0,4),(1,1,-3),(1,2,1),(1,3,-2),(2,0,2),(2,1,-1),(2,2,-3),(2,3,1)]),
  .inl (0,0,1,5,[(0,0,2),(1,1,1),(1,2,3),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-4),(2,3,-2)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,1,3,1,[(0,0,2),(1,1,1),(1,2,1),(1,3,1),(2,0,-1),(2,1,1),(2,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb103valid : sweep orb103 reps2 (extensions orb103 pool) orb103data = true := by decide +kernel
theorem orb103step : advance orb103 reps2 :=
  step pool_mem (by simp [orb103]) (by decide +kernel) orb103valid

def orb104 : Block := [anchor,(![0,2,1,4,3],![1,3,4,0,2])]
def orb104data : List Witness := [
  .inr (18,0,![0,1,2,3,4]),
  .inr (17,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (1,2,4,1,[(0,0,-1),(1,3,-1),(2,0,-1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inr (14,1,![3,0,4,2,1]),
  .inr (19,1,![0,3,4,1,2]),
  .inr (1,1,![0,3,4,2,1]),
  .inr (3,1,![0,3,4,2,1]),
  .inl (0,1,2,2,[(0,0,-1),(1,1,1),(1,2,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,4),(1,1,1),(1,2,3),(1,3,2),(2,0,1),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-4),(1,1,-1),(1,2,-2),(1,3,-3),(2,0,1),(2,1,-1),(2,2,3),(2,3,2)]),
  .inl (0,1,2,2,[(0,0,-1),(1,1,1),(1,2,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,1,1),(1,2,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,5),(1,1,2),(1,2,1),(1,3,3),(2,0,-1),(2,1,-2),(2,2,-3),(2,3,-4)]),
  .inl (0,0,1,1,[(0,0,3),(1,1,1),(1,2,1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-2),(2,3,-2)]),
  .inr (14,0,![1,0,2,4,3]),
  .inr (19,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inr (1,0,![0,1,2,4,3]),
  .inr (3,0,![0,1,2,4,3]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (17,1,![0,3,4,1,2]),
  .inr (18,1,![0,3,4,1,2]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,1,3,2,[(0,0,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,2,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,4,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,2,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,3),(1,1,1),(1,2,1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-2),(2,3,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb104valid : sweep orb104 reps2 (extensions orb104 pool) orb104data = true := by decide +kernel
theorem orb104step : advance orb104 reps2 :=
  step pool_mem (by simp [orb104]) (by decide +kernel) orb104valid

def orb105 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0])]
def orb105data : List Witness := [
  .inl (0,2,4,1,[(1,1,1),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,-4),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1),(2,3,-4)]),
  .inl (0,2,4,1,[(1,1,1),(1,2,1),(1,3,1),(2,2,1)]),
  .inr (25,1,![0,4,3,2,1]),
  .inr (24,1,![0,4,3,2,1]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,1),(1,1,1),(1,2,3),(1,3,2),(2,0,-2),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,6),(2,1,2),(2,2,1),(2,3,3)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,6),(2,1,2),(2,2,1),(2,3,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,1),(1,2,3),(1,3,2),(2,0,-1),(2,2,-2),(2,3,-3)]),
  .inr (20,1,![0,4,3,2,1]),
  .inr (21,1,![0,4,3,2,1]),
  .inr (23,1,![0,4,3,2,1]),
  .inr (22,1,![0,4,3,2,1]),
  .inl (0,0,1,4,[(0,0,3),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-3),(2,2,-1)]),
  .inl (0,0,4,4,[(0,0,1),(1,1,2),(1,2,1),(1,3,3),(2,0,3),(2,1,-1),(2,2,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1)]),
  .inl (0,1,2,5,[(0,0,-1),(1,1,2),(1,2,-1),(1,3,1),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-1),(1,3,1),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(0,0,-1),(1,1,3),(1,2,-1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,2),(1,2,4),(1,3,1),(2,0,2),(2,1,-4),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,6,[(0,0,5),(1,1,2),(1,2,4),(1,3,1),(2,0,2),(2,1,-4),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,5),(1,1,1),(1,2,3),(1,3,-1),(2,0,-3),(2,1,1),(2,2,-4),(2,3,-2)]),
  .inr (25,0,![0,1,2,3,4]),
  .inr (24,0,![0,1,2,3,4]),
  .inr (6,0,![1,0,2,4,3]),
  .inr (19,0,![1,0,2,4,3]),
  .inr (26,0,![0,1,2,3,4]),
  .inr (27,0,![0,1,2,3,4]),
  .inl (0,0,4,2,[(0,0,-1),(1,1,-2),(1,2,-1),(2,0,3),(2,1,1),(2,2,2)]),
  .inr (23,0,![0,1,2,3,4]),
  .inr (22,0,![0,1,2,3,4]),
  .inr (20,0,![0,1,2,3,4]),
  .inr (21,0,![0,1,2,3,4]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1)]),
  .inr (26,1,![0,4,3,2,1]),
  .inr (27,1,![0,4,3,2,1]),
  .inr (6,1,![4,0,3,1,2]),
  .inr (19,1,![4,0,3,1,2]),
  .inl (0,1,3,1,[(0,0,-1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,3,1,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,2),(2,1,1),(2,3,1)]),
  .inl (0,0,2,2,[(0,0,1),(1,2,-1),(1,3,-1),(2,0,2),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,1,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,1),(2,2,-1),(2,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb105valid : sweep orb105 reps2 (extensions orb105 pool) orb105data = true := by decide +kernel
theorem orb105step : advance orb105 reps2 :=
  step pool_mem (by simp [orb105]) (by decide +kernel) orb105valid

def orb106 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4])]
def orb106data : List Witness := [
  .inr (30,0,![0,1,2,3,4]),
  .inr (31,0,![0,1,2,3,4]),
  .inl (0,1,2,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,1,4,1,[(0,0,1),(1,1,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,3),(1,1,1),(1,2,-1),(2,0,1),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,3),(1,1,-1),(1,2,-2),(2,0,1),(2,1,3),(2,2,2),(2,3,1)]),
  .inr (27,1,![2,0,1,4,3]),
  .inr (16,1,![2,0,1,4,3]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,1,4,1,[(0,0,1),(1,2,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inr (28,0,![0,1,2,3,4]),
  .inr (29,0,![0,1,2,3,4]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inr (29,1,![0,2,1,3,4]),
  .inr (28,1,![0,2,1,3,4]),
  .inr (31,1,![0,2,1,3,4]),
  .inr (30,1,![0,2,1,3,4]),
  .inl (0,0,3,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (17,1,![0,2,1,3,4]),
  .inr (4,1,![0,2,1,3,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,-1),(2,0,1),(2,2,1)]),
  .inr (32,0,![0,1,2,3,4]),
  .inr (33,0,![0,1,2,3,4]),
  .inr (34,0,![0,1,2,3,4]),
  .inr (35,0,![0,1,2,3,4]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,4,1,[(0,0,1),(1,2,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,3,[(0,0,3),(1,1,1),(1,2,-1),(2,0,3),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,3),(1,1,-1),(1,2,-2),(2,0,2),(2,1,3),(2,2,2),(2,3,1)]),
  .inr (32,1,![0,2,1,3,4]),
  .inr (33,1,![0,2,1,3,4]),
  .inr (34,1,![0,2,1,3,4]),
  .inr (35,1,![0,2,1,3,4]),
  .inr (12,2,![1,4,2,3,0]),
  .inr (25,2,![1,4,2,3,0]),
  .inl (0,0,4,1,[(2,0,1),(2,2,1),(2,3,1)]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inr (37,1,![0,2,1,3,4]),
  .inr (36,1,![0,2,1,3,4]),
  .inr (18,2,![0,4,2,1,3]),
  .inr (4,2,![0,4,2,1,3]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,2,[(0,0,3),(1,1,1),(1,2,-1),(2,0,2),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,3,[(0,0,3),(1,1,-1),(1,2,-2),(2,0,3),(2,1,3),(2,2,2),(2,3,1)]),
  .inl (0,1,4,1,[(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,-1),(2,0,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inr (17,0,![0,1,2,3,4]),
  .inr (4,0,![0,1,2,3,4]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inr (16,0,![1,0,2,4,3]),
  .inr (27,0,![1,0,2,4,3]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,1,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,2,4,1,[(0,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inr (0,2,![0,1,3,4,2]),
  .inr (3,2,![0,1,3,4,2]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,2,4,1,[(1,2,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,1,2,3,[(0,0,-1),(1,1,1),(1,2,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inr (40,1,![0,2,1,3,4]),
  .inr (39,1,![0,2,1,3,4]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,2,1),(2,0,1),(2,3,1)]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inr (12,2,![2,4,1,3,0]),
  .inr (25,2,![2,4,1,3,0]),
  .inl (0,0,4,1,[(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inr (36,0,![0,1,2,3,4]),
  .inr (37,0,![0,1,2,3,4]),
  .inr (18,2,![0,4,1,2,3]),
  .inr (4,2,![0,4,1,2,3]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (31,2,![1,4,0,2,3]),
  .inr (38,1,![0,2,1,3,4]),
  .inr (6,2,![2,1,3,0,4]),
  .inr (14,2,![1,2,3,4,0]),
  .inr (14,2,![2,1,3,4,0]),
  .inr (6,2,![1,2,3,0,4]),
  .inr (31,2,![2,4,0,1,3]),
  .inr (38,0,![0,1,2,3,4]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,3),(1,1,-1),(1,2,-2),(2,0,1),(2,1,3),(2,2,2),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,3),(1,1,-1),(1,2,-2),(2,0,2),(2,1,3),(2,2,2),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,2),(2,1,2),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,3),(1,1,1),(1,2,-1),(2,0,1),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,4,3,[(0,0,1),(1,1,1),(1,2,-1),(2,0,3),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(2,0,2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,4,2,[(0,0,3),(1,1,1),(1,2,-1),(2,0,2),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,3,[(0,0,1),(1,1,-1),(1,2,-2),(2,0,3),(2,1,3),(2,2,2),(2,3,1)]),
  .inr (3,2,![0,2,3,4,1]),
  .inr (0,2,![0,2,3,4,1]),
  .inl (0,1,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (1,0,4,1,[(0,0,1),(2,0,-1)]),
  .inr (39,0,![0,1,2,3,4]),
  .inr (40,0,![0,1,2,3,4]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,2),(2,3,1)]),
  .inl (0,1,2,3,[(0,0,1),(1,1,1),(1,2,-1),(2,1,2),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb106valid : sweep orb106 reps2 (extensions orb106 pool) orb106data = true := by decide +kernel
theorem orb106step : advance orb106 reps2 :=
  step pool_mem (by simp [orb106]) (by decide +kernel) orb106valid

def orb107 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4])]
def orb107data : List Witness := [
  .inr (38,2,![2,3,0,4,1]),
  .inr (42,0,![0,1,2,3,4]),
  .inr (15,1,![2,0,1,4,3]),
  .inr (26,1,![2,0,1,4,3]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inr (28,2,![2,3,0,1,4]),
  .inr (41,0,![0,1,2,3,4]),
  .inl (0,1,2,3,[(0,0,-1),(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,3,[(0,0,-1),(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inr (28,2,![1,3,0,2,4]),
  .inr (41,1,![0,2,1,3,4]),
  .inr (38,2,![1,3,0,4,2]),
  .inr (42,1,![0,2,1,3,4]),
  .inr (5,1,![0,2,1,3,4]),
  .inr (18,1,![0,2,1,3,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inr (43,0,![0,1,2,3,4]),
  .inr (44,0,![0,1,2,3,4]),
  .inr (45,0,![0,1,2,3,4]),
  .inr (46,0,![0,1,2,3,4]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,3,[(1,1,1),(1,2,-1),(2,0,3),(2,1,2),(2,2,3),(2,3,1)]),
  .inr (44,1,![0,2,1,3,4]),
  .inr (43,1,![0,2,1,3,4]),
  .inr (46,1,![0,2,1,3,4]),
  .inr (45,1,![0,2,1,3,4]),
  .inr (13,2,![1,4,2,3,0]),
  .inr (24,2,![1,4,2,3,0]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inr (47,1,![0,2,1,3,4]),
  .inr (48,1,![0,2,1,3,4]),
  .inr (17,2,![0,4,2,1,3]),
  .inr (5,2,![0,4,2,1,3]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,3,[(0,0,1),(1,1,-1),(1,2,-2),(2,0,3),(2,1,3),(2,2,2),(2,3,1)]),
  .inl (0,1,4,1,[(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (18,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inr (15,0,![1,0,2,4,3]),
  .inr (26,0,![1,0,2,4,3]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inl (0,2,4,1,[(1,1,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inr (1,2,![0,1,3,4,2]),
  .inr (2,2,![0,1,3,4,2]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,2,3,[(0,0,-2),(1,1,1),(1,2,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,2,4,1,[(1,2,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inr (49,1,![0,2,1,3,4]),
  .inr (50,1,![0,2,1,3,4]),
  .inl (0,2,4,1,[(1,2,1),(2,0,1),(2,3,1)]),
  .inl (0,1,4,1,[(1,1,1),(1,2,1),(2,0,1),(2,3,1)]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inr (24,2,![2,4,1,3,0]),
  .inr (13,2,![2,4,1,3,0]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inr (47,0,![0,1,2,3,4]),
  .inr (48,0,![0,1,2,3,4]),
  .inr (5,2,![0,4,1,2,3]),
  .inr (17,2,![0,4,1,2,3]),
  .inr (30,2,![1,4,0,2,3]),
  .inr (42,2,![1,4,0,2,3]),
  .inr (19,2,![2,1,3,0,4]),
  .inr (7,2,![2,1,3,0,4]),
  .inr (19,2,![1,2,3,0,4]),
  .inr (7,2,![1,2,3,0,4]),
  .inr (42,2,![2,4,0,1,3]),
  .inr (30,2,![2,4,0,1,3]),
  .inr (1,2,![0,2,3,4,1]),
  .inr (2,2,![0,2,3,4,1]),
  .inl (0,1,4,1,[(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (49,0,![0,1,2,3,4]),
  .inr (50,0,![0,1,2,3,4]),
  .inl (0,1,2,3,[(0,0,-1),(1,1,1),(1,2,-1),(2,1,2),(2,3,1)]),
  .inl (0,1,4,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb107valid : sweep orb107 reps2 (extensions orb107 pool) orb107data = true := by decide +kernel
theorem orb107step : advance orb107 reps2 :=
  step pool_mem (by simp [orb107]) (by decide +kernel) orb107valid

def orb108 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2])]
def orb108data : List Witness := [
  .inl (0,1,2,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,1,1),(2,0,-1),(2,2,-1)]),
  .inl (0,2,3,1,[(0,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,4,1,[(1,3,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,-1),(1,2,-2),(1,3,-3),(2,0,2),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-2),(1,2,-1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (1,2,4,1,[(1,3,-1),(2,1,-1),(2,2,-1)]),
  .inl (1,0,3,1,[(0,0,1),(2,0,-1)]),
  .inl (1,2,4,1,[(0,0,1),(1,3,-1),(2,0,-1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inr (49,2,![3,4,0,1,2]),
  .inr (40,2,![3,4,0,1,2]),
  .inr (53,0,![0,1,2,3,4]),
  .inr (54,0,![0,1,2,3,4]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,2),(1,3,3),(2,0,2),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,3,-1)]),
  .inl (0,0,4,2,[(0,0,-1),(1,1,1),(1,2,2),(1,3,3),(2,0,2),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,4),(1,1,-2),(1,2,-1),(1,3,-3),(2,0,1),(2,1,2),(2,2,3),(2,3,4)]),
  .inl (0,0,3,3,[(0,0,1),(1,1,2),(1,2,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,3,3,[(0,0,1),(1,1,2),(1,2,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inr (8,2,![1,4,2,3,0]),
  .inr (21,2,![1,4,2,3,0]),
  .inl (0,0,4,1,[(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,3),(1,1,-1),(1,2,-2),(1,3,-3),(2,0,1),(2,2,3),(2,3,2)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,3),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,3),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-1),(1,2,-3),(1,3,-2),(2,0,4),(2,1,-1),(2,2,2),(2,3,3)]),
  .inl (0,0,1,3,[(0,0,5),(1,1,2),(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(2,3,4)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-5),(1,1,2),(1,2,1),(1,3,4),(2,0,2),(2,1,-4),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,-3),(1,1,2),(1,2,1),(1,3,4),(2,0,2),(2,1,-4),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-3),(1,1,2),(1,2,1),(1,3,3),(2,0,1),(2,1,-3),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,2),(1,3,-1),(2,0,-1),(2,1,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (51,0,![0,1,2,3,4]),
  .inr (52,0,![0,1,2,3,4]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,3,-1)]),
  .inr (21,2,![3,4,2,1,0]),
  .inr (8,2,![3,4,2,1,0]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,4),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,-3),(1,1,-4),(1,2,-1),(1,3,-2),(2,0,6),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-4),(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-3)]),
  .inl (0,0,1,5,[(0,0,-1),(1,1,-4),(1,2,-1),(1,3,-2),(2,0,6),(2,1,2),(2,2,3),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,1),(2,2,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,1,1),(1,2,1),(2,0,-1),(2,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,2,1),(1,3,2),(2,0,1),(2,1,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,2,-1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-1),(1,2,1),(1,3,2),(2,0,2),(2,1,-2),(2,2,-3),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,-2),(1,1,1),(1,2,-1),(1,3,3),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-4)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,5,[(1,1,1),(1,2,-1),(1,3,-2),(2,1,2),(2,2,-2),(2,3,1)]),
  .inl (0,1,2,5,[(1,1,1),(1,2,-1),(1,3,-2),(2,1,2),(2,2,-2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,-1),(1,2,1),(1,3,-3),(2,0,3),(2,1,-1),(2,2,2),(2,3,4)]),
  .inr (54,1,![0,3,2,1,4]),
  .inr (53,1,![0,3,2,1,4]),
  .inr (40,2,![1,4,0,3,2]),
  .inr (49,2,![1,4,0,3,2]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(1,2,1),(2,0,1),(2,3,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,3,2,[(0,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inr (52,1,![0,3,2,1,4]),
  .inr (51,1,![0,3,2,1,4]),
  .inl (0,0,2,1,[(0,0,1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,5,[(0,0,4),(1,1,-3),(1,2,1),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-4),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,2,[(0,0,-3),(1,1,-3),(1,2,1),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-4),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,5),(1,1,-2),(1,2,-3),(1,3,-1),(2,0,1),(2,1,5),(2,2,4),(2,3,3)]),
  .inl (0,0,4,1,[(0,0,-2),(1,1,-1),(1,2,1),(2,0,1),(2,1,-1),(2,2,-2)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb108valid : sweep orb108 reps2 (extensions orb108 pool) orb108data = true := by decide +kernel
theorem orb108step : advance orb108 reps2 :=
  step pool_mem (by simp [orb108]) (by decide +kernel) orb108valid

def orb109 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3])]
def orb109data : List Witness := [
  .inl (0,1,2,1,[(0,0,-1),(2,0,1),(2,1,1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,2),(2,2,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,2,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-1),(1,2,2),(1,3,1),(2,0,2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,3),(1,1,-2),(1,2,-2),(1,3,-1),(2,0,1),(2,1,3),(2,2,1),(2,3,2)]),
  .inr (55,0,![0,1,2,3,4]),
  .inr (52,2,![2,3,4,0,1]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (37,2,![1,3,0,2,4]),
  .inr (47,2,![1,3,0,2,4]),
  .inl (0,0,3,1,[(0,0,1),(1,2,-1),(1,3,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1),(2,3,1)]),
  .inr (37,2,![2,4,0,1,3]),
  .inr (47,2,![2,4,0,1,3]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,0,1,3,[(0,0,-2),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,5,[(0,0,4),(1,1,-1),(1,2,1),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-4)]),
  .inl (0,0,1,3,[(0,0,4),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,3),(2,2,2),(2,3,4)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (52,2,![1,4,3,0,2]),
  .inr (55,1,![0,2,1,4,3]),
  .inr (10,2,![1,4,2,3,0]),
  .inr (23,2,![1,4,2,3,0]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(2,3,2)]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-2),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-2),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,-1),(1,2,-4),(1,3,-3),(2,0,2),(2,1,-2),(2,2,3),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,5),(1,1,-3),(1,2,-2),(1,3,-4),(2,0,1),(2,1,4),(2,2,-1),(2,3,3)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,-1),(2,0,1),(2,1,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,6),(1,1,2),(1,2,-2),(1,3,1),(2,0,1),(2,1,-1),(2,2,4),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,1),(2,0,-1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,1,5,[(0,0,6),(1,1,-4),(1,2,-2),(1,3,-3),(2,0,5),(2,1,3),(2,2,4),(2,3,6)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,1,1),(2,0,1),(2,2,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,1,1),(2,0,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-1),(1,2,2),(1,3,1),(2,0,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-3),(1,1,-2),(1,2,1),(1,3,-1),(2,0,4),(2,1,3),(2,2,1),(2,3,2)]),
  .inl (0,1,2,1,[(0,0,-2),(1,2,1),(1,3,1),(2,0,1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,-1),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,-4),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-1),(2,2,2),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,4),(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,2),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,1),(2,1,1),(2,2,1)]),
  .inl (0,2,4,1,[(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,2,-1),(1,3,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,3),(1,2,-2),(1,3,-1),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,2),(1,3,-2),(2,0,5),(2,1,2),(2,2,1),(2,3,4)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1)]),
  .inl (0,1,2,5,[(0,0,-2),(1,1,3),(1,2,-1),(1,3,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,5),(1,1,1),(1,2,-2),(1,3,2),(2,0,-2),(2,1,-5),(2,2,-1),(2,3,-4)]),
  .inl (0,0,1,5,[(0,0,2),(1,1,-1),(1,2,-3),(1,3,-2),(2,0,2),(2,1,-3),(2,2,1),(2,3,-1)]),
  .inr (54,2,![1,3,4,0,2]),
  .inr (56,1,![0,2,1,4,3]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,3,1)]),
  .inl (0,2,4,1,[(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (1,3,4,1,[(0,0,-1),(1,2,1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,2,3,[(0,0,2),(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,2,3,[(0,0,2),(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inr (23,2,![2,3,1,4,0]),
  .inr (10,2,![2,3,1,4,0]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inr (54,2,![2,4,3,0,1]),
  .inr (56,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,-4),(2,0,4),(2,1,1),(2,2,-1),(2,3,3)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,-1),(2,0,1),(2,1,1),(2,3,2)]),
  .inl (0,0,1,1,[(0,0,6),(1,1,2),(1,2,-2),(1,3,1),(2,0,-1),(2,1,1),(2,2,4),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,1),(2,0,-1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,6),(1,1,-4),(1,2,-2),(1,3,-3),(2,0,3),(2,1,5),(2,2,4),(2,3,6)]),
  .inl (0,0,1,1,[(0,0,5),(1,1,-3),(1,2,-4),(1,3,-1),(2,0,1),(2,1,5),(2,2,3),(2,3,2)]),
  .inl (0,2,4,1,[(0,0,-1),(2,0,1),(2,2,1)]),
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(2,1,1)]),
  .inl (0,0,3,1,[(0,0,2),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,2),(2,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb109valid : sweep orb109 reps2 (extensions orb109 pool) orb109data = true := by decide +kernel
theorem orb109step : advance orb109 reps2 :=
  step pool_mem (by simp [orb109]) (by decide +kernel) orb109valid

def orb110 : Block := [anchor,(![0,2,3,4,1],![1,3,4,0,2])]
def orb110data : List Witness := [
  .inl (0,0,1,1,[(0,0,2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (1,2,4,1,[(0,0,-1),(1,3,-1),(2,1,-1),(2,2,-1)]),
  .inl (1,2,4,1,[(1,3,-1),(2,0,-1),(2,2,-1)]),
  .inr (39,2,![3,4,0,1,2]),
  .inr (50,2,![3,4,0,1,2]),
  .inr (56,2,![3,4,0,2,1]),
  .inr (58,0,![0,1,2,3,4]),
  .inl (0,0,1,4,[(0,0,5),(1,1,-1),(1,2,2),(1,3,3),(2,0,2),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,3,-1)]),
  .inl (0,0,3,3,[(0,0,1),(1,1,2),(1,2,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,3,3,[(0,0,1),(1,1,2),(1,2,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inr (9,2,![1,4,2,3,0]),
  .inr (20,2,![1,4,2,3,0]),
  .inl (0,0,1,1,[(0,0,-3),(1,1,-1),(1,2,-2),(1,3,-3),(2,0,1),(2,2,3),(2,3,2)]),
  .inl (0,1,2,5,[(0,0,1),(1,1,3),(1,2,-1),(1,3,1),(2,1,3),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(0,0,1),(1,1,3),(1,2,-1),(1,3,1),(2,1,3),(2,2,-1),(2,3,1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inr (55,2,![3,4,0,1,2]),
  .inr (57,0,![0,1,2,3,4]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,3,-1)]),
  .inr (9,2,![3,4,2,1,0]),
  .inr (20,2,![3,4,2,1,0]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,2,[(0,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,5),(1,1,1),(1,2,-1),(1,3,3),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-4)]),
  .inl (0,1,2,5,[(0,0,-2),(1,1,1),(1,2,-1),(1,3,-2),(2,1,2),(2,2,-2),(2,3,1)]),
  .inl (0,1,2,5,[(0,0,-2),(1,1,1),(1,2,-1),(1,3,-2),(2,1,2),(2,2,-2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-2),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,3),(2,1,-1),(2,2,2),(2,3,4)]),
  .inr (56,2,![1,4,0,2,3]),
  .inr (58,1,![0,3,2,1,4]),
  .inr (39,2,![1,4,0,3,2]),
  .inr (50,2,![1,4,0,3,2]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (0,0,3,2,[(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inr (55,2,![1,4,0,3,2]),
  .inr (57,1,![0,3,2,1,4]),
  .inl (0,0,2,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(2,1,-2),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,2,[(0,0,-4),(1,1,-3),(1,2,1),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-4),(2,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb110valid : sweep orb110 reps2 (extensions orb110 pool) orb110data = true := by decide +kernel
theorem orb110step : advance orb110 reps2 :=
  step pool_mem (by simp [orb110]) (by decide +kernel) orb110valid

def orb111 : Block := [anchor,(![0,2,3,4,1],![1,4,0,2,3])]
def orb111data : List Witness := [
  .inl (0,1,3,1,[(1,2,1),(2,0,1),(2,1,1)]),
  .inr (51,2,![2,3,4,0,1]),
  .inr (57,2,![2,3,4,0,1]),
  .inr (36,2,![1,3,0,2,4]),
  .inr (48,2,![1,3,0,2,4]),
  .inr (48,2,![2,4,0,1,3]),
  .inr (36,2,![2,4,0,1,3]),
  .inr (51,2,![1,4,3,0,2]),
  .inr (57,2,![1,4,3,0,2]),
  .inr (11,2,![1,4,2,3,0]),
  .inr (22,2,![1,4,2,3,0]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,-2),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(2,3,2)]),
  .inl (0,1,2,5,[(0,0,-2),(1,1,2),(1,2,-2),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,1,2,5,[(0,0,-2),(1,1,2),(1,2,-2),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-1),(1,2,-4),(1,3,-3),(2,0,2),(2,1,-2),(2,2,3),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,-3),(1,2,-2),(1,3,-4),(2,0,1),(2,1,4),(2,2,-1),(2,3,3)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,-1),(2,0,1),(2,1,1),(2,3,2)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(1,2,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,1),(1,1,-1),(1,2,2),(1,3,1),(2,0,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(1,2,-1),(1,3,1),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,-1),(1,2,-2),(1,3,-1),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,-1),(1,2,2),(1,3,-2),(2,0,5),(2,1,2),(2,2,1),(2,3,4)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(0,0,-3),(1,1,3),(1,2,-1),(1,3,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,1,2,5,[(0,0,-1),(1,1,3),(1,2,-1),(1,3,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,1),(1,2,-2),(1,3,2),(2,0,-2),(2,1,-5),(2,2,-1),(2,3,-4)]),
  .inr (53,2,![1,3,4,0,2]),
  .inr (58,2,![1,3,4,0,2]),
  .inl (0,2,4,1,[(1,2,1),(2,0,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (1,3,4,1,[(0,0,1),(1,2,1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,1,1),(2,0,1),(2,2,-1)]),
  .inl (0,0,2,3,[(0,0,1),(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,2,3,[(0,0,1),(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inr (11,2,![2,3,1,4,0]),
  .inr (22,2,![2,3,1,4,0]),
  .inr (58,2,![2,4,3,0,1]),
  .inr (53,2,![2,4,3,0,1]),
  .inl (0,0,1,1,[(0,0,2),(1,3,-1),(2,0,1),(2,1,1),(2,3,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb111valid : sweep orb111 reps2 (extensions orb111 pool) orb111data = true := by decide +kernel
theorem orb111step : advance orb111 reps2 :=
  step pool_mem (by simp [orb111]) (by decide +kernel) orb111valid

def orb112 : Block := [anchor,(![1,0,2,4,3],![3,4,2,0,1])]
def orb112data : List Witness := [
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (55,1,![3,4,0,1,2]),
  .inr (51,0,![0,1,2,3,4]),
  .inl (0,0,3,1,[(1,1,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (0,0,3,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (1,2,4,1,[(1,3,-1),(2,0,-1),(2,2,-1)]),
  .inr (29,0,![1,0,3,4,2]),
  .inr (41,0,![1,0,3,4,2]),
  .inl (0,0,3,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,4,1,[(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,2),(1,0,1),(1,3,1),(2,1,1),(2,2,-1)]),
  .inr (51,1,![3,4,2,0,1]),
  .inr (55,0,![0,1,3,4,2]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (1,2,3,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1),(2,0,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (1,2,4,1,[(0,0,-1),(1,3,-1),(2,3,1)]),
  .inl (0,1,2,1,[(1,0,1),(1,1,1),(1,3,1),(2,2,-1),(2,3,-1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,3,1,[(1,1,-1),(1,3,-1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inr (51,0,![1,0,2,4,3]),
  .inr (55,1,![4,3,1,0,2]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,2,3,1,[(1,0,-1),(1,1,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inr (55,0,![1,0,4,3,2]),
  .inr (51,1,![4,3,2,1,0]),
  .inr (41,0,![0,1,4,3,2]),
  .inr (29,0,![0,1,4,3,2]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,3,1,[(1,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,3,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (1,2,3,1,[(1,0,1),(1,1,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (1,2,3,1,[(1,0,1),(1,1,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (1,2,4,1,[(0,0,-1),(1,3,-1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,0,1),(2,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb112valid : sweep orb112 reps2 (extensions orb112 pool) orb112data = true := by decide +kernel
theorem orb112step : advance orb112 reps2 :=
  step pool_mem (by simp [orb112]) (by decide +kernel) orb112valid

def orb113 : Block := [anchor,(![1,0,2,4,3],![3,4,2,1,0])]
def orb113data : List Witness := [
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inr (57,0,![0,1,2,3,4]),
  .inr (52,0,![0,1,2,3,4]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (1,2,4,1,[(0,0,1),(1,3,-1),(2,0,-1),(2,2,-1)]),
  .inr (28,0,![1,0,3,4,2]),
  .inr (28,1,![3,4,1,0,2]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1)]),
  .inl (0,0,4,1,[(1,3,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-2),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-2),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inr (57,1,![3,4,2,0,1]),
  .inr (52,1,![3,4,2,0,1]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (1,2,3,1,[(1,0,1),(1,1,1),(1,3,1),(2,0,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,4,1,[(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (1,2,4,1,[(0,0,1),(1,3,-1),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,2,-1),(2,3,-1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,-1),(1,0,1),(1,3,1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,1,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,1,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,1,[(0,0,2),(1,1,-1),(1,3,-1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,1,-1),(1,3,-1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inr (52,0,![1,0,2,4,3]),
  .inr (57,0,![1,0,2,4,3]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,1,3,1,[(1,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,0,-1),(1,1,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,0,1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,3),(1,0,1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inr (52,1,![4,3,2,1,0]),
  .inr (57,1,![4,3,2,1,0]),
  .inr (28,1,![4,3,0,1,2]),
  .inr (28,0,![0,1,4,3,2]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (1,1,2,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,2)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(2,1,1),(2,2,1),(2,3,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (1,2,3,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (1,2,3,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,1,3,1,[(0,0,-1),(2,3,-1)]),
  .inl (1,2,4,1,[(0,0,1),(1,3,-1),(2,3,1)]),
  .inl (0,2,4,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,2,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb113valid : sweep orb113 reps2 (extensions orb113 pool) orb113data = true := by decide +kernel
theorem orb113step : advance orb113 reps2 :=
  step pool_mem (by simp [orb113]) (by decide +kernel) orb113valid

def orb114 : Block := [anchor,(![1,0,3,4,2],![2,3,4,0,1])]
def orb114data : List Witness := [
  .inl (0,0,2,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inr (40,1,![3,4,1,0,2]),
  .inr (50,1,![3,4,1,0,2]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,1),(2,0,-1),(2,1,-1),(2,2,-2)]),
  .inl (0,0,1,5,[(0,0,1),(1,0,2),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,0,1),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-1),(2,2,2)]),
  .inl (0,0,1,7,[(0,0,2),(1,0,2),(1,1,-4),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-1),(2,2,2)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-4),(1,2,-1),(1,3,-2),(2,0,-1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-2),(1,3,-1),(2,0,-1),(2,1,1),(2,2,1)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inr (22,0,![0,1,3,2,4]),
  .inr (10,0,![0,1,3,2,4]),
  .inl (0,0,1,1,[(1,0,1),(1,1,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inr (21,0,![0,1,2,4,3]),
  .inr (9,0,![0,1,2,4,3]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,0,1),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,2,3,1,[(0,0,-1),(1,3,-1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-3),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-2),(2,0,2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,2,2),(2,3,1)]),
  .inl (1,2,3,1,[(0,0,-1),(1,0,-1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,1,4,[(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,1,-1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,5,[(0,0,2),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,1,[(0,0,2),(1,0,1),(1,3,1),(2,0,-1),(2,3,-1)]),
  .inr (47,1,![4,3,1,0,2]),
  .inr (36,1,![4,3,1,0,2]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb114valid : sweep orb114 reps2 (extensions orb114 pool) orb114data = true := by decide +kernel
theorem orb114step : advance orb114 reps2 :=
  step pool_mem (by simp [orb114]) (by decide +kernel) orb114valid

def orb115 : Block := [anchor,(![1,0,3,4,2],![2,3,4,1,0])]
def orb115data : List Witness := [
  .inr (49,1,![3,4,1,0,2]),
  .inr (39,1,![3,4,1,0,2]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,1),(2,0,-1),(2,1,-1),(2,2,-2)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,2),(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,5,[(0,0,3),(1,0,2),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,7,[(0,0,4),(1,0,2),(1,1,-4),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-1),(2,2,2)]),
  .inl (0,1,3,1,[(0,0,-1),(1,1,1),(2,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,2,[(0,0,4),(1,0,1),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,-1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,4,[(0,0,4),(1,0,1),(1,1,-4),(1,2,-1),(1,3,-2),(2,0,-1),(2,1,1),(2,2,2)]),
  .inl (1,1,3,1,[(0,0,-1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inr (23,0,![0,1,3,2,4]),
  .inr (11,0,![0,1,3,2,4]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,1,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-1),(1,2,-1),(2,0,2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,3),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,1,2,1,[(0,0,-2),(1,1,1),(1,2,-1),(2,0,2),(2,3,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,0,1),(2,1,1),(2,2,1)]),
  .inr (20,0,![0,1,2,4,3]),
  .inr (8,0,![0,1,2,4,3]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,3),(1,0,1),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,2,3,1,[(0,0,1),(1,3,-1),(2,2,1)]),
  .inl (0,0,1,4,[(0,0,4),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,3),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,5,[(0,0,4),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,3),(1,0,1),(1,1,-1),(1,2,-1),(1,3,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,3),(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,5),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,2,2),(2,3,1)]),
  .inl (1,2,3,1,[(1,0,-1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,1,4,[(0,0,4),(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inr (37,1,![4,3,1,0,2]),
  .inr (48,1,![4,3,1,0,2]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb115valid : sweep orb115 reps2 (extensions orb115 pool) orb115data = true := by decide +kernel
theorem orb115step : advance orb115 reps2 :=
  step pool_mem (by simp [orb115]) (by decide +kernel) orb115valid

def orb116 : Block := [anchor,(![1,2,3,4,0],![2,4,0,1,3])]
def orb116data : List Witness := [
  .inr (26,2,![2,1,0,4,3]),
  .inr (16,2,![2,1,0,4,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,2,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,3),(1,1,1),(1,2,2),(2,1,-2),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(2,0,1),(2,1,-1)]),
  .inl (0,1,4,1,[(1,1,1),(1,3,1),(2,1,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inr (38,0,![1,0,3,4,2]),
  .inr (30,1,![3,2,1,0,4]),
  .inl (0,0,1,2,[(0,0,3),(1,0,2),(1,2,1),(1,3,1),(2,0,-2),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,4,2,[(0,0,1),(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,0,6),(1,1,2),(1,2,3),(1,3,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,6,[(0,0,3),(1,0,6),(1,1,2),(1,2,3),(1,3,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,0,1),(1,2,-1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,0,-1),(1,1,-1),(1,2,-2),(2,0,2),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,0,-1),(1,1,-1),(1,2,-2),(2,0,2),(2,2,1)]),
  .inl (0,0,1,1,[(0,0,4),(1,0,2),(1,1,2),(1,2,2),(1,3,1),(2,0,-3),(2,1,-1),(2,3,-2)]),
  .inl (0,0,2,1,[(0,0,-1),(1,2,-1),(2,0,1)]),
  .inr (24,0,![0,1,2,4,3]),
  .inr (12,0,![0,1,2,4,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,0,1),(1,1,1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,0,1),(1,1,1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,0,2),(1,1,-2),(1,2,1),(1,3,-1),(2,0,4),(2,2,1),(2,3,2)]),
  .inl (0,0,4,2,[(0,0,1),(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(1,0,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,1,2,[(0,0,5),(1,0,3),(1,1,-1),(1,2,2),(1,3,-2),(2,1,2),(2,2,1),(2,3,4)]),
  .inl (0,0,1,3,[(0,0,6),(1,0,3),(1,1,-1),(1,2,2),(1,3,-2),(2,1,2),(2,2,1),(2,3,4)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,5),(1,0,3),(1,1,-1),(1,2,2),(1,3,-2),(2,0,2),(2,2,1),(2,3,4)]),
  .inl (0,0,2,3,[(0,0,1),(1,0,2),(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,3,-2)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,4),(1,2,1),(1,3,-1),(2,0,1),(2,2,-1),(2,3,2)]),
  .inl (0,1,4,1,[(1,1,1),(1,2,1),(2,0,1),(2,3,1)]),
  .inl (0,0,2,2,[(0,0,1),(1,0,1),(1,1,1),(2,2,-1)]),
  .inr (45,2,![2,4,3,1,0]),
  .inr (35,2,![2,4,3,1,0]),
  .inr (43,0,![0,1,4,2,3]),
  .inr (32,0,![0,1,4,2,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,2,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,3),(1,1,1),(1,2,2),(2,1,-2),(2,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb116valid : sweep orb116 reps2 (extensions orb116 pool) orb116data = true := by decide +kernel
theorem orb116step : advance orb116 reps2 :=
  step pool_mem (by simp [orb116]) (by decide +kernel) orb116valid

def orb117 : Block := [anchor,(![1,2,3,4,0],![2,4,1,0,3])]
def orb117data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inr (15,2,![2,1,0,4,3]),
  .inr (27,2,![2,1,0,4,3]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,2,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,2,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,2,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,3),(1,1,1),(1,2,2),(2,1,-2),(2,2,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,2,1),(2,0,1),(2,1,-1)]),
  .inl (0,1,4,1,[(0,0,1),(1,1,1),(1,3,1),(2,1,1),(2,2,1)]),
  .inr (31,1,![3,2,1,0,4]),
  .inr (42,1,![3,2,1,0,4]),
  .inl (0,0,1,4,[(0,0,-1),(1,0,2),(1,1,2),(1,2,3),(1,3,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,4,2,[(0,0,1),(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,2,1)]),
  .inl (0,0,1,6,[(0,0,1),(1,0,6),(1,1,2),(1,2,3),(1,3,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,6,[(0,0,1),(1,0,6),(1,1,2),(1,2,3),(1,3,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,4,[(0,0,4),(1,0,2),(1,2,-1),(1,3,1),(2,1,-1),(2,2,1),(2,3,-2)]),
  .inl (0,1,2,1,[(0,0,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,3,1,[(0,0,1),(2,3,-1)]),
  .inl (0,0,2,2,[(0,0,3),(1,2,-1),(1,3,1),(2,2,-1),(2,3,-2)]),
  .inr (25,0,![0,1,2,4,3]),
  .inr (13,0,![0,1,2,4,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,0,1),(1,1,1),(2,2,-1)]),
  .inl (0,0,2,2,[(0,0,1),(1,0,1),(1,1,1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,-3),(1,0,2),(1,1,-2),(1,2,1),(1,3,-1),(2,0,4),(2,2,1),(2,3,2)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,5,[(0,0,1),(1,0,3),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (1,0,2,1,[(0,0,1),(2,0,-1)]),
  .inl (0,0,1,2,[(0,0,-3),(1,0,3),(1,1,-1),(1,2,2),(1,3,-2),(2,1,2),(2,2,1),(2,3,4)]),
  .inl (0,0,1,3,[(0,0,-2),(1,0,3),(1,1,-1),(1,2,2),(1,3,-2),(2,1,2),(2,2,1),(2,3,4)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(0,0,-3),(1,0,3),(1,1,-1),(1,2,2),(1,3,-2),(2,0,2),(2,2,1),(2,3,4)]),
  .inl (0,0,2,3,[(0,0,3),(1,0,2),(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,3,-2)]),
  .inl (0,2,4,1,[(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(0,0,4),(1,2,-1),(1,3,1),(2,0,-1),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,1,[(0,0,2),(1,0,1),(1,3,1),(2,0,-1),(2,3,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,2,1),(2,0,1),(2,3,1)]),
  .inr (34,2,![2,4,3,1,0]),
  .inr (46,2,![2,4,3,1,0]),
  .inr (44,0,![0,1,4,2,3]),
  .inr (33,0,![0,1,4,2,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,0,2),(1,2,1),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,0,1),(1,2,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(1,0,3),(1,1,1),(1,2,2),(2,1,-2),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,0,1),(1,1,1),(1,2,2),(2,1,-2),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,3),(1,1,1),(1,2,2),(2,1,-2),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb117valid : sweep orb117 reps2 (extensions orb117 pool) orb117data = true := by decide +kernel
theorem orb117step : advance orb117 reps2 :=
  step pool_mem (by simp [orb117]) (by decide +kernel) orb117valid

def orb118 : Block := [anchor,(![1,2,3,4,0],![3,4,0,1,2])]
def orb118data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,0,2),(1,2,1),(2,0,-1),(2,1,-1),(2,2,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inr (45,1,![3,2,4,1,0]),
  .inr (34,1,![3,2,4,1,0]),
  .inl (0,0,3,3,[(0,0,2),(1,0,3),(1,1,1),(1,2,2),(2,1,1),(2,2,-1)]),
  .inl (0,0,3,3,[(0,0,2),(1,0,3),(1,1,1),(1,2,2),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inr (56,0,![1,0,3,4,2]),
  .inr (53,1,![3,2,4,1,0]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,1,[(0,0,2),(1,0,1),(1,2,1),(2,0,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,8,[(0,0,3),(1,0,6),(1,1,1),(1,2,2),(1,3,3),(2,0,1),(2,1,-3),(2,2,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(0,0,-3),(1,0,1),(1,1,-1),(1,2,-2),(1,3,1),(2,0,3),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,0,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,1),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,0,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,0,3,2,[(0,0,1),(1,0,1),(1,2,1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,-1)]),
  .inl (0,0,3,3,[(0,0,3),(1,0,2),(1,1,1),(1,2,2),(1,3,-1),(2,1,1),(2,2,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,2,4,1,[(0,0,1),(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,3,[(0,0,3),(1,0,2),(1,2,1),(2,2,-1),(2,3,1)]),
  .inl (0,0,2,1,[(0,0,1),(2,2,-1)]),
  .inr (43,2,![2,4,3,1,0]),
  .inr (33,2,![2,4,3,1,0]),
  .inr (45,0,![0,1,4,2,3]),
  .inr (34,0,![0,1,4,2,3]),
  .inr (33,2,![1,4,0,2,3]),
  .inr (43,2,![1,4,0,2,3]),
  .inl (0,0,3,3,[(0,0,2),(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inl (0,0,3,3,[(0,0,2),(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inr (56,1,![2,3,0,4,1]),
  .inr (53,0,![0,1,4,2,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb118valid : sweep orb118 reps2 (extensions orb118 pool) orb118data = true := by decide +kernel
theorem orb118step : advance orb118 reps2 :=
  step pool_mem (by simp [orb118]) (by decide +kernel) orb118valid

def orb119 : Block := [anchor,(![1,2,3,4,0],![3,4,1,0,2])]
def orb119data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,1,4,1,[(1,1,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,1,4,1,[(1,1,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inr (35,1,![3,2,4,1,0]),
  .inr (46,1,![3,2,4,1,0]),
  .inl (0,0,3,3,[(1,0,3),(1,1,1),(1,2,2),(2,1,1),(2,2,-1)]),
  .inl (0,0,3,3,[(1,0,3),(1,1,1),(1,2,2),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inr (54,1,![3,2,4,1,0]),
  .inr (58,1,![3,2,4,1,0]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,2,[(1,0,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,7,[(0,0,3),(1,0,6),(1,1,1),(1,2,2),(1,3,3),(2,0,1),(2,1,-3),(2,2,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(1,0,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,8,[(0,0,4),(1,0,6),(1,1,1),(1,2,2),(1,3,3),(2,0,1),(2,1,-3),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,0,2),(1,1,-1),(1,3,1),(2,0,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,2),(1,2,1),(1,3,1),(2,2,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,0,3),(1,2,1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-2)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,2),(1,1,1),(1,2,1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,3,2,[(0,0,-1),(1,0,1),(1,2,1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,-1)]),
  .inl (0,0,3,3,[(1,0,2),(1,1,1),(1,2,2),(1,3,-1),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,2,4,1,[(1,2,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,2),(1,2,1),(1,3,1),(2,0,-1),(2,2,-1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inr (32,2,![2,4,3,1,0]),
  .inr (44,2,![2,4,3,1,0]),
  .inr (46,0,![0,1,4,2,3]),
  .inr (35,0,![0,1,4,2,3]),
  .inr (32,2,![1,4,0,2,3]),
  .inr (44,2,![1,4,0,2,3]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inr (58,0,![0,1,4,2,3]),
  .inr (54,0,![0,1,4,2,3]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,0,1),(2,1,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,2),(1,2,1),(1,3,1),(2,0,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,0,2),(1,1,1),(1,2,2),(1,3,1),(2,0,-1),(2,2,-1),(2,3,1)]),
  .inl (0,0,3,1,[(0,0,-1),(1,3,-1),(2,0,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,0,1),(2,1,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb119valid : sweep orb119 reps2 (extensions orb119 pool) orb119data = true := by decide +kernel
theorem orb119step : advance orb119 reps2 :=
  step pool_mem (by simp [orb119]) (by decide +kernel) orb119valid

end Tied31

namespace Tied31

def orb200 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])]
def orb200data : List Witness := [
  .inl (0,1,4,1,[(0,0,-1),(1,2,1),(1,3,1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,2,1,[(0,0,1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,3,-1),(2,2,-1),(3,0,1),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,2,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,3,2,[(0,0,1),(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,1),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,2,4,2,[(0,0,1),(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inl (0,2,4,2,[(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,3,1),(2,2,1),(3,0,1),(3,1,-1),(3,3,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(1,3,-1),(2,1,-1),(2,2,-2),(3,0,2),(3,1,1)]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (0,0,![0,1,2,3,4]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(0,0,-1),(1,2,1),(1,3,1),(2,1,1),(3,0,1),(3,1,1)]),
  .inl (0,0,3,1,[(0,0,1),(1,3,-1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,3,1,[(0,0,-1),(1,3,-1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,-1),(1,3,1),(2,1,1),(3,0,-1),(3,1,-2),(3,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(1,2,-1),(2,1,1),(2,2,1),(3,1,-2),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb200valid : sweep orb200 reps3 (extensions orb200 pool) orb200data = true := by decide +kernel
theorem orb200step : advance orb200 reps3 :=
  step pool_mem (by simp [orb200]) (by decide +kernel) orb200valid

def orb201 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![1,4,3,2,0])]
def orb201data : List Witness := [
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,3,2,[(0,0,1),(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,2,4,2,[(0,0,1),(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inl (0,2,4,2,[(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inr (0,1,![1,0,3,2,4]),
  .inr (2,0,![0,1,2,3,4]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb201valid : sweep orb201 reps3 (extensions orb201 pool) orb201data = true := by decide +kernel
theorem orb201step : advance orb201 reps3 :=
  step pool_mem (by simp [orb201]) (by decide +kernel) orb201valid

def orb202 : Block := [anchor,(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])]
def orb202data : List Witness := [
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,3,2,[(0,0,1),(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,2,4,2,[(0,0,1),(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inl (0,2,4,2,[(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (3,0,![0,1,2,3,4]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb202valid : sweep orb202 reps3 (extensions orb202 pool) orb202data = true := by decide +kernel
theorem orb202step : advance orb202 reps3 :=
  step pool_mem (by simp [orb202]) (by decide +kernel) orb202valid

def orb203 : Block := [anchor,(![0,1,3,4,2],![1,0,4,2,3]),(![0,2,1,4,3],![1,4,3,2,0])]
def orb203data : List Witness := [
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,0,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,0,3,2,[(0,0,1),(1,2,-1),(1,3,-1),(2,1,1),(2,2,1),(3,0,2),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(3,1,1)]),
  .inl (0,2,4,2,[(0,0,1),(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inl (0,2,4,2,[(1,2,1),(1,3,1),(2,1,1),(2,2,1),(3,2,1)]),
  .inr (5,0,![0,1,2,3,4]),
  .inr (4,1,![1,0,3,2,4]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,4,2,[(1,2,1),(1,3,1),(2,1,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,1,1),(2,2,-1),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb203valid : sweep orb203 reps3 (extensions orb203 pool) orb203data = true := by decide +kernel
theorem orb203step : advance orb203 reps3 :=
  step pool_mem (by simp [orb203]) (by decide +kernel) orb203valid

def orb204 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![0,3,1,2,4])]
def orb204data : List Witness := [
  .inl (0,1,2,1,[(0,0,1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (0,0,1,1,[(0,0,1),(1,1,-1),(1,3,-1),(2,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-2),(1,2,-2),(1,3,-1),(2,2,1),(3,0,2),(3,1,-2),(3,2,1)]),
  .inl (1,2,4,1,[(0,0,1),(1,3,-1),(2,2,-1),(3,0,-1),(3,1,-1)]),
  .inl (0,0,3,2,[(1,2,-1),(2,2,1),(3,0,2),(3,1,1)]),
  .inr (9,0,![0,1,2,3,4]),
  .inr (8,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,0,4,1,[(0,0,1),(2,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(3,1,1)]),
  .inr (7,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inl (0,0,1,2,[(1,1,-2),(1,3,-1),(2,2,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,1),(2,2,-1),(3,0,1),(3,3,-1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(3,1,1)]),
  .inl (0,2,3,2,[(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,2,3,2,[(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,2,1),(3,0,1),(3,3,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,-1),(3,0,2),(3,1,-2),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,2,1),(1,3,-1),(3,0,1),(3,1,-1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb204valid : sweep orb204 reps3 (extensions orb204 pool) orb204data = true := by decide +kernel
theorem orb204step : advance orb204 reps3 :=
  step pool_mem (by simp [orb204]) (by decide +kernel) orb204valid

def orb205 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![0,2,3,1,4],![1,3,0,2,4])]
def orb205data : List Witness := [
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (1,2,4,1,[(1,3,-1),(2,2,-1),(3,0,-1),(3,1,-1)]),
  .inr (13,0,![0,1,2,3,4]),
  .inr (12,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(3,1,1)]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (10,0,![0,1,2,3,4]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(3,1,1)]),
  .inl (0,2,3,2,[(0,0,1),(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,2,3,2,[(0,0,1),(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,1,4,1,[(1,1,1),(2,2,1),(3,0,1),(3,3,1)]),
  .inl (0,1,3,2,[(0,0,1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,-1),(3,0,2),(3,1,-2),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,2,1),(1,3,-1),(3,0,1),(3,1,-1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb205valid : sweep orb205 reps3 (extensions orb205 pool) orb205data = true := by decide +kernel
theorem orb205step : advance orb205 reps3 :=
  step pool_mem (by simp [orb205]) (by decide +kernel) orb205valid

def orb206 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![2,1,0,4,3],![4,0,3,1,2])]
def orb206data : List Witness := [
  .inr (10,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(3,1,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-2),(1,2,-1),(2,0,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,4,1,[(1,3,1),(3,0,1),(3,1,1)]),
  .inr (4,1,![0,3,4,2,1]),
  .inr (1,1,![0,3,4,2,1]),
  .inl (0,2,3,1,[(1,1,1),(1,2,1),(2,0,-1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(3,0,4),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(3,0,4),(3,1,-1),(3,2,1)]),
  .inr (13,1,![0,3,4,1,2]),
  .inr (9,1,![0,3,4,1,2]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,2,-1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,2,-1)]),
  .inl (0,0,1,7,[(0,0,4),(1,1,-1),(1,2,2),(1,3,-1),(2,0,2),(3,0,1),(3,1,-4),(3,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb206valid : sweep orb206 reps3 (extensions orb206 pool) orb206data = true := by decide +kernel
theorem orb206step : advance orb206 reps3 :=
  step pool_mem (by simp [orb206]) (by decide +kernel) orb206valid

def orb207 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2]),(![2,1,0,4,3],![4,1,3,0,2])]
def orb207data : List Witness := [
  .inr (11,0,![0,1,2,3,4]),
  .inr (7,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(3,1,1)]),
  .inl (0,0,4,1,[(1,3,1),(3,0,1),(3,1,1)]),
  .inr (3,1,![0,3,4,2,1]),
  .inr (0,1,![0,3,4,2,1]),
  .inl (0,2,3,1,[(1,1,1),(1,2,1),(2,0,-1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,5,[(0,0,4),(1,1,-3),(1,2,2),(1,3,1),(2,0,2),(3,0,-1),(3,2,-3),(3,3,-4)]),
  .inl (0,0,1,6,[(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(3,0,4),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(3,0,4),(3,1,-1),(3,2,1)]),
  .inr (12,1,![0,3,4,1,2]),
  .inr (8,1,![0,3,4,1,2]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,2,-1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,2,-1)]),
  .inl (0,0,1,5,[(0,0,-1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,3,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb207valid : sweep orb207 reps3 (extensions orb207 pool) orb207data = true := by decide +kernel
theorem orb207step : advance orb207 reps3 :=
  step pool_mem (by simp [orb207]) (by decide +kernel) orb207valid

def orb208 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,0,1])]
def orb208data : List Witness := [
  .inl (0,0,1,3,[(0,0,3),(1,1,2),(1,2,2),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,1),(1,2,2),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,1),(1,2,2),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb208valid : sweep orb208 reps3 (extensions orb208 pool) orb208data = true := by decide +kernel
theorem orb208step : advance orb208 reps3 :=
  step pool_mem (by simp [orb208]) (by decide +kernel) orb208valid

def orb209 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,1,0])]
def orb209data : List Witness := [
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,1),(1,2,2),(2,0,1),(2,1,-2),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb209valid : sweep orb209 reps3 (extensions orb209 pool) orb209data = true := by decide +kernel
theorem orb209step : advance orb209 reps3 :=
  step pool_mem (by simp [orb209]) (by decide +kernel) orb209valid

def orb210 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,0,4,1])]
def orb210data : List Witness := [
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,3,1),(2,0,2),(2,1,-2),(2,2,-1),(3,1,1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,1,1)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb210valid : sweep orb210 reps3 (extensions orb210 pool) orb210data = true := by decide +kernel
theorem orb210step : advance orb210 reps3 :=
  step pool_mem (by simp [orb210]) (by decide +kernel) orb210valid

def orb211 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,1,4,0])]
def orb211data : List Witness := [
  .inl (0,0,1,7,[(0,0,3),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb211valid : sweep orb211 reps3 (extensions orb211 pool) orb211data = true := by decide +kernel
theorem orb211step : advance orb211 reps3 :=
  step pool_mem (by simp [orb211]) (by decide +kernel) orb211valid

def orb212 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,4,0,3],![2,3,0,4,1])]
def orb212data : List Witness := [
  .inl (0,0,1,5,[(0,0,1),(1,1,-1),(1,3,-1),(2,0,3),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,4,[(1,1,-1),(1,3,-1),(2,0,2),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-1),(1,2,1),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-1),(1,3,-1),(2,0,3),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,2),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,1),(2,2,1),(3,1,-1),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,4),(1,1,-1),(1,2,1),(1,3,-1),(2,2,1),(3,0,-1),(3,2,-3)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,1),(1,2,-1),(1,3,-2),(2,0,3),(2,2,2),(3,0,1),(3,3,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,1),(1,2,2),(1,3,-2),(2,0,3),(2,2,2),(3,0,-2),(3,2,-3)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inr (14,0,![0,1,2,3,4]),
  .inr (8,3,![4,1,2,0,3]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-1),(1,3,-1),(2,0,1),(2,2,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-1),(1,3,-1),(2,2,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,-2),(1,1,-1),(1,2,1),(1,3,-1),(2,2,-2),(3,0,3),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb212valid : sweep orb212 reps3 (extensions orb212 pool) orb212data = true := by decide +kernel
theorem orb212step : advance orb212 reps3 :=
  step pool_mem (by simp [orb212]) (by decide +kernel) orb212valid

def orb213 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,4,0,3],![2,3,1,4,0])]
def orb213data : List Witness := [
  .inl (0,0,1,5,[(1,1,-1),(1,3,-1),(2,0,3),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,5,[(1,1,-1),(1,3,-1),(2,0,3),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,2),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,1),(1,2,-1),(1,3,-2),(2,0,3),(2,2,2),(3,0,1),(3,3,3)]),
  .inl (0,0,1,2,[(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,-1),(2,0,1),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inr (15,0,![0,1,2,3,4]),
  .inr (12,3,![4,1,2,0,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb213valid : sweep orb213 reps3 (extensions orb213 pool) orb213data = true := by decide +kernel
theorem orb213step : advance orb213 reps3 :=
  step pool_mem (by simp [orb213]) (by decide +kernel) orb213valid

def orb214 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,0,4,3],![4,0,3,2,1])]
def orb214data : List Witness := [
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(3,1,-3),(3,2,-1),(3,3,-4)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-2),(1,2,-1),(2,0,1),(3,0,2),(3,1,-1)]),
  .inr (14,1,![0,4,3,2,1]),
  .inr (15,1,![0,4,3,2,1]),
  .inl (0,0,1,7,[(1,1,-5),(1,2,-3),(1,3,-1),(2,0,3),(3,0,4),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(3,0,3),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(3,0,3),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(3,0,1),(3,1,-4),(3,2,-1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(3,0,1),(3,1,-4),(3,2,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inr (16,0,![0,1,2,3,4]),
  .inr (17,0,![0,1,2,3,4]),
  .inl (0,0,3,2,[(0,0,-1),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,1),(3,0,2),(3,1,1)]),
  .inl (0,0,3,2,[(0,0,-1),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,1),(3,0,2),(3,1,1)]),
  .inr (5,2,![1,4,3,2,0]),
  .inr (0,3,![4,1,2,3,0]),
  .inl (0,0,1,1,[(0,0,-1),(1,1,-1),(1,3,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(3,0,1),(3,1,-2)]),
  .inl (0,0,4,2,[(0,0,-1),(1,2,1),(2,0,1),(3,0,2),(3,1,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,3,1),(3,0,-1),(3,1,-1),(3,3,-2)]),
  .inl (0,0,1,3,[(1,1,-2),(1,3,-1),(2,0,1),(3,0,1),(3,1,-1),(3,2,-1)]),
  .inl (0,0,1,5,[(0,0,-2),(1,1,-3),(1,2,-1),(1,3,-1),(2,0,4),(3,0,1),(3,1,-3),(3,3,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb214valid : sweep orb214 reps3 (extensions orb214 pool) orb214data = true := by decide +kernel
theorem orb214step : advance orb214 reps3 :=
  step pool_mem (by simp [orb214]) (by decide +kernel) orb214valid

def orb215 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,4,3,0],![4,0,1,3,2])]
def orb215data : List Witness := [
  .inl (0,0,1,2,[(0,0,-2),(1,1,-2),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(3,0,1),(3,2,-2)]),
  .inl (0,0,1,5,[(0,0,4),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,2,-1),(3,1,-3),(3,3,-4)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,1,7,[(1,1,-5),(1,2,-3),(1,3,-1),(2,0,3),(2,2,1),(3,0,4),(3,1,-1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inr (11,0,![1,0,2,4,3]),
  .inr (16,0,![0,1,2,3,4]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-1),(2,0,1),(2,2,-1),(3,0,2),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb215valid : sweep orb215 reps3 (extensions orb215 pool) orb215data = true := by decide +kernel
theorem orb215step : advance orb215 reps3 :=
  step pool_mem (by simp [orb215]) (by decide +kernel) orb215valid

def orb216 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1]),(![2,1,4,3,0],![4,1,0,3,2])]
def orb216data : List Witness := [
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,3,-1),(2,2,1),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,2,-1),(3,1,-3),(3,3,-4)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,7,[(0,0,1),(1,1,-5),(1,2,-3),(1,3,-1),(2,0,3),(2,2,1),(3,0,4),(3,1,-1)]),
  .inl (0,0,1,4,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,5),(1,1,-1),(1,2,1),(1,3,-1),(2,0,-1),(2,2,1),(3,0,-1),(3,2,-4)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,1),(1,3,1),(2,0,1),(2,2,-1),(3,0,-1),(3,3,-2)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,7,[(0,0,1),(1,1,-5),(1,2,-3),(1,3,-1),(2,0,3),(2,2,1),(3,0,4),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inr (7,0,![1,0,2,4,3]),
  .inr (17,0,![0,1,2,3,4]),
  .inl (0,0,2,2,[(0,0,-1),(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,2,2,[(0,0,-1),(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,2,[(1,2,1),(2,2,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-3),(1,2,-1),(1,3,-1),(2,0,1),(2,2,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,-1),(1,1,-5),(1,2,-1),(1,3,-2),(2,0,3),(2,2,-1),(3,0,3),(3,1,-2)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-1),(1,3,-1),(2,2,-1),(3,0,2),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb216valid : sweep orb216 reps3 (extensions orb216 pool) orb216data = true := by decide +kernel
theorem orb216step : advance orb216 reps3 :=
  step pool_mem (by simp [orb216]) (by decide +kernel) orb216valid

def orb217 : Block := [anchor,(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![0,3,1,2,4])]
def orb217data : List Witness := [
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (1,2,4,1,[(1,3,-1),(2,2,-1),(3,0,-1),(3,1,-1)]),
  .inr (15,3,![3,1,2,4,0]),
  .inr (19,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,2,-2),(3,0,1),(3,1,-2),(3,2,1)]),
  .inl (0,0,1,1,[(0,0,2),(1,2,-1),(1,3,2),(2,2,-1),(3,0,1),(3,1,-2),(3,3,-2)]),
  .inr (17,0,![1,0,2,4,3]),
  .inr (18,0,![0,1,2,3,4]),
  .inl (0,2,3,2,[(0,0,-1),(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,2,3,2,[(0,0,-1),(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,2,1),(3,0,1),(3,3,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,1,3,2,[(0,0,-2),(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,-2),(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,3,-1),(2,2,1),(3,0,1),(3,1,-1),(3,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,0,1,4,[(1,1,-3),(1,2,-1),(1,3,-2),(2,2,-1),(3,0,2),(3,1,-2),(3,3,1)]),
  .inl (0,0,1,2,[(1,2,1),(1,3,-1),(3,0,1),(3,1,-1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,1),(1,2,2),(1,3,-1),(2,2,1),(3,0,1),(3,1,-2),(3,2,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb217valid : sweep orb217 reps3 (extensions orb217 pool) orb217data = true := by decide +kernel
theorem orb217step : advance orb217 reps3 :=
  step pool_mem (by simp [orb217]) (by decide +kernel) orb217valid

def orb218 : Block := [anchor,(![0,2,1,4,3],![1,3,4,0,2]),(![0,2,3,1,4],![1,3,0,2,4])]
def orb218data : List Witness := [
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(3,0,1),(3,1,1)]),
  .inl (1,2,4,1,[(0,0,-1),(1,3,-1),(2,2,-1),(3,0,-1),(3,1,-1)]),
  .inr (14,3,![3,1,2,4,0]),
  .inr (21,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,2,-1),(3,1,1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-2),(1,2,-1),(1,3,-1),(2,2,-2),(3,0,1),(3,1,-2),(3,2,1)]),
  .inl (0,0,1,1,[(0,0,1),(1,2,-1),(1,3,2),(2,2,-1),(3,0,1),(3,1,-2),(3,3,-2)]),
  .inr (16,0,![1,0,2,4,3]),
  .inr (20,0,![0,1,2,3,4]),
  .inl (0,0,1,2,[(0,0,-3),(1,1,-2),(1,2,-1),(1,3,-2),(2,2,-2),(3,0,1),(3,1,-1),(3,2,2)]),
  .inl (0,2,3,2,[(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,2,3,2,[(1,3,-1),(2,2,1),(3,2,1)]),
  .inl (0,1,4,1,[(1,1,1),(2,2,1),(3,0,1),(3,3,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,2,1),(3,1,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,2,1),(3,0,2),(3,3,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,-1),(1,3,-1),(2,2,1),(3,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(1,3,-1),(3,1,1),(3,3,1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,2,-1),(3,0,2),(3,1,-2),(3,3,1)]),
  .inl (0,0,1,2,[(1,2,1),(1,3,-1),(3,0,1),(3,1,-1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,1),(1,2,2),(1,3,-1),(2,2,1),(3,0,1),(3,1,-2),(3,2,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb218valid : sweep orb218 reps3 (extensions orb218 pool) orb218data = true := by decide +kernel
theorem orb218step : advance orb218 reps3 :=
  step pool_mem (by simp [orb218]) (by decide +kernel) orb218valid

def orb219 : Block := [anchor,(![0,2,1,4,3],![1,3,4,0,2]),(![2,1,0,4,3],![4,0,3,1,2])]
def orb219data : List Witness := [
  .inr (20,0,![0,1,2,3,4]),
  .inr (18,0,![0,1,2,3,4]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(3,1,1)]),
  .inl (0,1,2,2,[(0,0,-1),(1,2,-1),(2,0,1),(3,1,1)]),
  .inr (2,1,![0,3,4,2,1]),
  .inr (4,3,![3,0,2,4,1]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(3,0,4),(3,1,-1),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-3),(1,2,-2),(1,3,1),(2,0,2),(3,0,4),(3,1,-1),(3,2,1)]),
  .inr (19,1,![0,3,4,1,2]),
  .inr (21,1,![0,3,4,1,2]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,2,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-2),(1,2,1),(1,3,-1),(2,0,2),(3,0,1),(3,1,-3),(3,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb219valid : sweep orb219 reps3 (extensions orb219 pool) orb219data = true := by decide +kernel
theorem orb219step : advance orb219 reps3 :=
  step pool_mem (by simp [orb219]) (by decide +kernel) orb219valid

def orb220 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![2,4,3,0,1])]
def orb220data : List Witness := [
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb220valid : sweep orb220 reps3 (extensions orb220 pool) orb220data = true := by decide +kernel
theorem orb220step : advance orb220 reps3 :=
  step pool_mem (by simp [orb220]) (by decide +kernel) orb220valid

def orb221 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![2,4,3,1,0])]
def orb221data : List Witness := [
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,2),(1,2,3),(1,3,1),(2,0,1),(2,1,-4),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb221valid : sweep orb221 reps3 (extensions orb221 pool) orb221data = true := by decide +kernel
theorem orb221step : advance orb221 reps3 :=
  step pool_mem (by simp [orb221]) (by decide +kernel) orb221valid

def orb222 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![3,2,0,4,1])]
def orb222data : List Witness := [
  .inl (0,0,1,6,[(0,0,2),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb222valid : sweep orb222 reps3 (extensions orb222 pool) orb222data = true := by decide +kernel
theorem orb222step : advance orb222 reps3 :=
  step pool_mem (by simp [orb222]) (by decide +kernel) orb222valid

def orb223 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,0,4,2,3],![3,2,1,4,0])]
def orb223data : List Witness := [
  .inl (0,0,1,7,[(0,0,3),(1,1,-2),(1,2,-1),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,3,1),(2,0,2),(2,1,-3),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb223valid : sweep orb223 reps3 (extensions orb223 pool) orb223data = true := by decide +kernel
theorem orb223step : advance orb223 reps3 :=
  step pool_mem (by simp [orb223]) (by decide +kernel) orb223valid

def orb224 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,2,4,0,3],![2,3,0,4,1])]
def orb224data : List Witness := [
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,2),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,1),(1,2,-1),(1,3,-2),(2,0,3),(2,2,2),(3,0,1),(3,3,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inr (13,3,![4,1,2,0,3]),
  .inr (19,3,![4,1,2,0,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb224valid : sweep orb224 reps3 (extensions orb224 pool) orb224data = true := by decide +kernel
theorem orb224step : advance orb224 reps3 :=
  step pool_mem (by simp [orb224]) (by decide +kernel) orb224valid

def orb225 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![1,2,4,0,3],![2,3,1,4,0])]
def orb225data : List Witness := [
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,2),(2,2,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,1),(1,2,-1),(1,3,-2),(2,0,3),(2,2,2),(3,0,1),(3,3,3)]),
  .inl (0,0,1,2,[(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,3,-1),(2,0,2),(2,2,1),(3,3,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,1),(1,2,2),(1,3,-2),(2,0,3),(2,2,2),(3,0,-2),(3,2,-3)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inr (9,3,![4,1,2,0,3]),
  .inr (21,3,![4,1,2,0,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb225valid : sweep orb225 reps3 (extensions orb225 pool) orb225data = true := by decide +kernel
theorem orb225step : advance orb225 reps3 :=
  step pool_mem (by simp [orb225]) (by decide +kernel) orb225valid

def orb226 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![2,1,4,3,0],![4,0,1,3,2])]
def orb226data : List Witness := [
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,1,7,[(1,1,-5),(1,2,-3),(1,3,-1),(2,0,3),(2,2,1),(3,0,4),(3,1,-1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inr (10,0,![1,0,2,4,3]),
  .inr (20,0,![1,0,2,4,3]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(3,0,1),(3,1,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb226valid : sweep orb226 reps3 (extensions orb226 pool) orb226data = true := by decide +kernel
theorem orb226step : advance orb226 reps3 :=
  step pool_mem (by simp [orb226]) (by decide +kernel) orb226valid

def orb227 : Block := [anchor,(![0,2,1,4,3],![1,3,4,2,0]),(![2,1,4,3,0],![4,1,0,3,2])]
def orb227data : List Witness := [
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(1,3,1),(2,0,1),(2,2,1),(3,0,1)]),
  .inl (0,0,1,7,[(0,0,1),(1,1,-5),(1,2,-3),(1,3,-1),(2,0,3),(2,2,1),(3,0,4),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-4),(1,2,-2),(1,3,-1),(2,0,3),(2,2,1),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,1),(1,2,3),(1,3,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-4)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,2,2,[(1,2,-1),(2,0,1),(3,0,1)]),
  .inr (6,0,![1,0,2,4,3]),
  .inr (18,0,![1,0,2,4,3]),
  .inl (0,0,2,2,[(0,0,-1),(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,2,2,[(0,0,-1),(1,1,-1),(1,2,-1),(2,0,1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,1),(2,0,1),(2,2,-1),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,4,[(0,0,2),(1,2,1),(2,0,1),(3,0,1),(3,1,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb227valid : sweep orb227 reps3 (extensions orb227 pool) orb227data = true := by decide +kernel
theorem orb227step : advance orb227 reps3 :=
  step pool_mem (by simp [orb227]) (by decide +kernel) orb227valid

def orb228 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,0,3,2,4],![3,2,0,1,4])]
def orb228data : List Witness := [
  .inl (0,0,4,1,[(0,0,1),(2,0,1),(3,1,1),(3,3,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (1,2,4,1,[(1,2,-1),(2,0,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-1),(3,1,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,1,4,1,[(1,2,-1),(2,0,-1),(3,0,1),(3,2,1)]),
  .inl (1,2,4,1,[(1,2,-1),(2,0,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,2,1),(3,0,1),(3,3,1)]),
  .inl (0,3,4,1,[(1,2,-1),(2,0,-1),(3,0,1),(3,2,1)]),
  .inl (0,3,4,1,[(1,2,-1),(2,0,-1),(2,1,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb228valid : sweep orb228 reps3 (extensions orb228 pool) orb228data = true := by decide +kernel
theorem orb228step : advance orb228 reps3 :=
  step pool_mem (by simp [orb228]) (by decide +kernel) orb228valid

def orb229 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,0,3,2,4],![3,2,1,0,4])]
def orb229data : List Witness := [
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(3,1,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(3,1,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (1,2,4,1,[(0,0,1),(1,2,-1),(2,0,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,4,1,[(0,0,1),(1,2,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,3,4,1,[(0,0,1),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-1),(3,1,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,1,4,1,[(1,2,-1),(2,0,-1),(3,0,1),(3,2,1)]),
  .inl (1,2,4,1,[(0,0,1),(1,2,-1),(2,0,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,2,-1),(2,1,-1),(3,3,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (0,2,4,1,[(0,0,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,2,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(2,1,-1),(3,2,-1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(1,2,1),(3,0,1),(3,3,1)]),
  .inl (0,3,4,1,[(1,2,-1),(2,0,-1),(2,1,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(3,1,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb229valid : sweep orb229 reps3 (extensions orb229 pool) orb229data = true := by decide +kernel
theorem orb229step : advance orb229 reps3 :=
  step pool_mem (by simp [orb229]) (by decide +kernel) orb229valid

def orb230 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,0,1,2])]
def orb230data : List Witness := [
  .inl (0,2,4,1,[(1,1,1),(1,2,1),(2,0,1),(2,3,1),(3,0,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,2,1),(2,0,2),(3,0,-1),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,2,[(1,1,-2),(1,2,-1),(2,3,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,4,3,[(1,1,2),(1,2,1),(2,0,3),(2,3,3),(3,1,2),(3,2,1)]),
  .inl (1,2,4,1,[(0,0,1),(2,3,-1),(3,0,-1),(3,2,-1)]),
  .inr (19,1,![0,2,1,3,4]),
  .inr (8,1,![0,2,1,3,4]),
  .inl (0,1,4,1,[(0,0,-1),(1,1,1),(2,3,1),(3,0,1),(3,2,1)]),
  .inr (22,0,![0,1,2,3,4]),
  .inr (23,0,![0,1,2,3,4]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,-2),(1,2,-1),(2,0,4),(2,3,1),(3,0,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,-2),(1,2,-1),(2,0,4),(2,3,1),(3,0,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,1,4,2,[(1,2,-1),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,1,4,2,[(1,2,-1),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,-3),(1,1,2),(1,2,1),(2,3,3),(3,0,2),(3,1,-3),(3,2,1)]),
  .inl (0,0,1,4,[(1,1,2),(1,2,1),(2,0,4),(2,3,3),(3,1,-2),(3,2,-3),(3,3,-4)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,0,-2),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,2),(2,3,1),(3,1,-1),(3,3,-2)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,2),(2,3,1),(3,0,-1),(3,3,-2)]),
  .inr (25,0,![0,1,2,3,4]),
  .inr (24,0,![0,1,2,3,4]),
  .inr (10,3,![2,1,3,0,4]),
  .inr (17,3,![1,2,3,4,0]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,1,1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,1,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb230valid : sweep orb230 reps3 (extensions orb230 pool) orb230data = true := by decide +kernel
theorem orb230step : advance orb230 reps3 :=
  step pool_mem (by simp [orb230]) (by decide +kernel) orb230valid

def orb231 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,2,3,4,0],![4,3,1,0,2])]
def orb231data : List Witness := [
  .inl (0,1,2,1,[(0,0,1),(1,2,-1),(3,1,1)]),
  .inl (0,2,4,1,[(0,0,1),(1,1,1),(1,2,1),(2,0,1),(2,3,1),(3,0,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,2,1),(2,0,2),(3,0,-1),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-2),(1,2,-1),(2,3,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,4,3,[(0,0,3),(1,1,2),(1,2,1),(2,0,3),(2,3,3),(3,1,2),(3,2,1)]),
  .inl (1,2,4,1,[(2,3,-1),(3,0,-1),(3,2,-1)]),
  .inl (0,0,3,1,[(0,0,1),(1,1,1),(3,0,1),(3,2,1)]),
  .inr (15,2,![3,2,1,4,0]),
  .inr (9,1,![0,2,1,3,4]),
  .inl (0,1,4,1,[(1,1,1),(2,3,1),(3,0,1),(3,2,1)]),
  .inr (26,0,![0,1,2,3,4]),
  .inr (25,1,![2,0,3,4,1]),
  .inl (0,0,1,4,[(0,0,5),(1,1,-2),(1,2,-1),(2,3,1),(3,1,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,0,4,2,[(0,0,3),(1,2,-1),(2,0,2),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,5),(1,1,-2),(1,2,-1),(2,0,4),(2,3,1),(3,0,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,0,1,6,[(0,0,5),(1,1,-2),(1,2,-1),(2,0,4),(2,3,1),(3,0,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,1,4,2,[(0,0,1),(1,2,-1),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,1,4,2,[(0,0,1),(1,2,-1),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,2),(1,2,1),(2,0,4),(2,3,3),(3,1,-2),(3,2,-3),(3,3,-4)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-3),(1,2,-1),(2,3,-1),(3,0,4),(3,1,1),(3,2,2)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,0,-2),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,-1),(1,2,-1),(2,0,2),(2,3,1),(3,1,-1),(3,3,-2)]),
  .inl (0,0,1,2,[(0,0,5),(1,1,1),(1,2,-1),(2,3,3),(3,1,-3),(3,2,-2),(3,3,-4)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,1),(1,2,-1),(2,0,4),(2,3,3),(3,1,-3),(3,2,-2),(3,3,-4)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,5),(1,1,1),(1,2,-1),(2,0,4),(2,3,3),(3,0,-3),(3,2,-2),(3,3,-4)]),
  .inl (0,2,4,1,[(0,0,-1),(1,2,1),(3,0,1),(3,3,1)]),
  .inl (0,0,3,1,[(0,0,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-1),(1,2,-1),(2,0,2),(2,3,1),(3,0,-1),(3,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inr (26,3,![1,4,0,2,3]),
  .inr (27,0,![0,1,2,3,4]),
  .inr (6,3,![2,1,3,0,4]),
  .inr (16,3,![1,2,3,4,0]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(1,2,1),(2,0,1),(3,1,-1),(3,2,-1)]),
  .inl (0,0,1,4,[(1,2,1),(2,0,2),(2,3,-1),(3,0,1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,-3),(1,1,-2),(1,2,-1),(2,3,-3),(3,0,3),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,1,[(0,0,-5),(1,1,1),(1,2,3),(2,3,-1),(3,0,1),(3,1,-4),(3,2,-2)]),
  .inl (0,0,1,1,[(0,0,-4),(1,1,-2),(1,2,1),(2,3,-1),(3,0,1),(3,1,-2),(3,2,-3)]),
  .inl (0,0,1,5,[(0,0,-1),(1,1,1),(1,2,3),(2,0,4),(2,3,-1),(3,0,1),(3,1,-4),(3,2,-2)]),
  .inl (0,0,1,1,[(0,0,-3),(1,2,1),(2,3,-1),(3,0,1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(2,0,1),(3,1,-1),(3,2,-1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,1,1)]),
  .inl (0,0,4,2,[(0,0,1),(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,1,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-2),(1,2,-1),(2,3,-3),(3,0,3),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-2),(1,2,1),(2,0,3),(2,3,-1),(3,0,1),(3,1,-2),(3,2,-3)]),
  .inl (0,0,1,2,[(1,2,1),(2,0,1),(3,1,-1),(3,2,-1)]),
  .inl (0,0,1,7,[(0,0,1),(1,1,1),(1,2,3),(2,0,4),(2,3,-1),(3,0,1),(3,1,-4),(3,2,-2)]),
  .inl (0,0,1,2,[(0,0,3),(2,0,1),(2,3,1),(3,0,-1),(3,1,-1),(3,3,-2)]),
  .inl (0,0,1,1,[(0,0,2),(2,0,1),(2,3,1),(3,0,-1),(3,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb231valid : sweep orb231 reps3 (extensions orb231 pool) orb231data = true := by decide +kernel
theorem orb231step : advance orb231 reps3 :=
  step pool_mem (by simp [orb231]) (by decide +kernel) orb231valid

def orb232 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![3,2,4,0,1])]
def orb232data : List Witness := [
  .inl (0,0,1,7,[(0,0,2),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,2,1),(2,0,2),(2,3,1),(3,2,-1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-1),(1,2,-1),(2,0,-1),(2,1,-1),(2,3,-2),(3,0,2)]),
  .inr (27,3,![1,4,0,2,3]),
  .inr (23,2,![4,3,1,0,2]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-1),(1,2,-1),(2,0,-1),(2,1,-1),(2,3,-2),(3,0,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb232valid : sweep orb232 reps3 (extensions orb232 pool) orb232data = true := by decide +kernel
theorem orb232step : advance orb232 reps3 :=
  step pool_mem (by simp [orb232]) (by decide +kernel) orb232valid

def orb233 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![3,2,4,1,0])]
def orb233data : List Witness := [
  .inl (0,0,1,7,[(0,0,2),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(2,0,1),(2,3,1),(3,2,-1)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,1),(1,2,1),(2,0,1),(2,1,1),(2,3,2),(3,1,-2)]),
  .inr (26,2,![4,3,1,0,2]),
  .inr (28,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb233valid : sweep orb233 reps3 (extensions orb233 pool) orb233data = true := by decide +kernel
theorem orb233step : advance orb233 reps3 :=
  step pool_mem (by simp [orb233]) (by decide +kernel) orb233valid

def orb234 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![4,2,3,0,1])]
def orb234data : List Witness := [
  .inr (22,0,![0,1,2,3,4]),
  .inr (26,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(0,0,-1),(1,1,-1),(1,2,1),(2,1,-4),(2,2,-2),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-2),(1,2,-1),(2,1,-2),(2,2,-1),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,5,[(0,0,-1),(1,1,-1),(1,2,1),(2,1,-4),(2,2,-2),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,5,[(0,0,-1),(1,1,-1),(1,2,1),(2,1,-4),(2,2,-2),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-2),(1,2,-1),(2,1,-2),(2,2,-1),(2,3,-3),(3,0,3)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb234valid : sweep orb234 reps3 (extensions orb234 pool) orb234data = true := by decide +kernel
theorem orb234step : advance orb234 reps3 :=
  step pool_mem (by simp [orb234]) (by decide +kernel) orb234valid

def orb235 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,3,0,4,2],![4,2,3,1,0])]
def orb235data : List Witness := [
  .inr (23,0,![0,1,2,3,4]),
  .inr (25,1,![2,0,3,4,1]),
  .inl (0,0,1,1,[(0,0,-2),(1,1,-2),(1,2,-1),(2,1,1),(2,2,2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,5),(1,1,-1),(1,2,-2),(2,1,-1),(2,2,-2),(2,3,-3),(3,2,3)]),
  .inl (0,0,1,1,[(0,0,4),(1,1,-2),(1,2,-1),(2,1,-2),(2,2,-1),(2,3,-3),(3,1,3)]),
  .inl (0,0,1,5,[(0,0,2),(1,1,-1),(1,2,1),(2,1,-4),(2,2,-2),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb235valid : sweep orb235 reps3 (extensions orb235 pool) orb235data = true := by decide +kernel
theorem orb235step : advance orb235 reps3 :=
  step pool_mem (by simp [orb235]) (by decide +kernel) orb235valid

def orb236 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,4,3,2,0],![4,2,0,1,3])]
def orb236data : List Witness := [
  .inl (0,0,1,4,[(1,1,-1),(1,2,-2),(2,1,-3),(2,3,2),(3,0,4),(3,2,3)]),
  .inl (0,0,1,2,[(1,1,1),(1,2,2),(2,0,2),(2,1,1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb236valid : sweep orb236 reps3 (extensions orb236 pool) orb236data = true := by decide +kernel
theorem orb236step : advance orb236 reps3 :=
  step pool_mem (by simp [orb236]) (by decide +kernel) orb236valid

def orb237 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![1,4,3,2,0],![4,2,1,0,3])]
def orb237data : List Witness := [
  .inl (0,0,1,3,[(0,0,-1),(1,1,-1),(2,0,1),(2,3,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,4,2,[(1,1,1),(1,2,2),(2,0,2),(2,1,2),(2,3,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,4),(1,1,1),(1,2,-1),(2,3,1),(3,0,2),(3,2,3)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(2,0,3),(2,3,-1),(3,0,-2),(3,2,-3)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-2),(2,1,-3),(2,3,2),(3,0,4),(3,2,3)]),
  .inl (0,0,1,2,[(1,1,1),(1,2,2),(2,0,2),(2,1,1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,5),(1,1,-2),(1,2,-2),(2,1,-1),(2,3,1),(3,2,1),(3,3,-3)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-3),(1,2,-2),(2,1,-1),(2,3,-2),(3,0,4),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-2),(1,2,-1),(2,3,-1),(3,0,3),(3,2,1)]),
  .inl (0,0,3,1,[(0,0,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-2),(1,2,-1),(2,0,2),(2,1,-1),(2,3,1),(3,0,1),(3,3,-2)]),
  .inl (0,0,1,4,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(2,3,-1),(3,0,2),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-1),(1,2,-1),(2,1,-2),(2,3,-1),(3,0,2),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,1,[(0,0,1),(1,1,-1),(1,2,-1),(2,1,-1),(3,0,1),(3,1,1)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-2),(1,2,-1),(2,1,-1),(2,3,1),(3,0,1),(3,3,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb237valid : sweep orb237 reps3 (extensions orb237 pool) orb237data = true := by decide +kernel
theorem orb237step : advance orb237 reps3 :=
  step pool_mem (by simp [orb237]) (by decide +kernel) orb237valid

def orb238 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![4,0,3,1,2],![3,4,0,2,1])]
def orb238data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-2),(1,2,-1),(2,1,-3),(3,0,3),(3,1,1),(3,2,2)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(3,1,1),(3,2,-1)]),
  .inl (0,3,4,1,[(1,1,-1),(2,0,1),(2,1,1),(3,0,-1),(3,2,-1)]),
  .inr (27,1,![0,2,1,3,4]),
  .inr (24,1,![0,2,1,3,4]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inr (23,3,![4,3,2,0,1]),
  .inr (28,1,![0,2,1,3,4]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1),(3,3,1)]),
  .inl (0,1,3,2,[(0,0,-2),(1,2,1),(2,0,1),(2,1,1),(3,2,-1),(3,3,-1)]),
  .inl (0,1,3,2,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(3,2,-1),(3,3,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-3),(1,2,-1),(2,0,1),(2,1,-3),(3,0,3),(3,2,1),(3,3,-1)]),
  .inl (0,0,1,6,[(0,0,2),(1,1,-3),(1,2,-1),(2,0,1),(2,1,-3),(3,0,3),(3,2,1),(3,3,-1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-2),(1,2,-1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1),(3,3,-1)]),
  .inl (0,0,1,3,[(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-1),(1,2,1),(2,0,3),(2,1,-1),(3,1,-3),(3,2,-1),(3,3,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inr (20,3,![0,4,1,2,3]),
  .inr (7,3,![0,4,1,2,3]),
  .inr (13,1,![2,0,4,1,3]),
  .inr (14,0,![1,0,4,3,2]),
  .inl (0,0,3,1,[(0,0,1),(1,1,1),(2,1,-1),(3,1,1),(3,2,1)]),
  .inl (0,1,4,2,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(3,1,1),(3,3,1)]),
  .inl (0,1,4,2,[(0,0,-1),(1,2,1),(2,0,1),(2,1,1),(3,1,1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb238valid : sweep orb238 reps3 (extensions orb238 pool) orb238data = true := by decide +kernel
theorem orb238step : advance orb238 reps3 :=
  step pool_mem (by simp [orb238]) (by decide +kernel) orb238valid

def orb239 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![4,0,3,2,1],![2,4,0,1,3])]
def orb239data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,2,[(2,0,1),(2,1,-1),(2,3,1),(3,2,1),(3,3,-1)]),
  .inl (0,0,1,5,[(0,0,2),(1,1,-2),(1,2,-1),(2,1,-3),(2,3,-1),(3,0,3),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb239valid : sweep orb239 reps3 (extensions orb239 pool) orb239data = true := by decide +kernel
theorem orb239step : advance orb239 reps3 :=
  step pool_mem (by simp [orb239]) (by decide +kernel) orb239valid

def orb240 : Block := [anchor,(![0,2,3,1,4],![0,3,1,2,4]),(![4,0,3,2,1],![2,4,1,0,3])]
def orb240data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-1),(2,3,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,1),(1,1,-2),(1,2,-1),(2,1,-3),(2,3,-2),(3,0,3),(3,1,-1)]),
  .inl (0,0,1,4,[(1,1,-1),(2,1,-2),(2,3,-1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,2),(1,2,-1),(2,1,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,4),(1,1,-1),(1,2,-4),(2,0,-2),(2,1,-3),(2,3,-1),(3,0,3),(3,2,2)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,-2),(2,1,-3),(2,3,1),(3,0,3),(3,2,2)]),
  .inl (0,0,3,2,[(1,1,1),(2,1,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,2),(2,0,1),(2,1,-1),(2,3,1),(3,2,1),(3,3,-1)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-2),(1,2,-1),(2,1,-3),(2,3,-1),(3,0,3),(3,2,1)]),
  .inl (0,0,1,7,[(0,0,2),(1,1,-3),(1,2,-2),(2,0,-1),(2,1,-4),(2,3,-2),(3,0,4),(3,2,1)]),
  .inl (0,0,1,5,[(0,0,2),(1,1,-2),(1,2,-2),(2,0,-1),(2,1,-3),(2,3,-2),(3,0,3),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,-2),(1,1,-3),(1,2,-2),(2,0,-1),(2,3,-2),(3,0,4),(3,2,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-1),(2,1,-1),(2,3,-1),(3,0,2),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,4),(1,1,-1),(1,2,-1),(2,1,-1),(2,3,1),(3,2,1),(3,3,-2)]),
  .inl (0,1,2,1,[(0,0,-1),(3,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb240valid : sweep orb240 reps3 (extensions orb240 pool) orb240data = true := by decide +kernel
theorem orb240step : advance orb240 reps3 :=
  step pool_mem (by simp [orb240]) (by decide +kernel) orb240valid

def orb241 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,0,3,2,4],![3,2,1,0,4])]
def orb241data : List Witness := [
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (1,2,4,1,[(1,2,-1),(2,0,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-1),(3,1,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,1),(2,1,-2),(3,0,1)]),
  .inl (0,1,4,1,[(0,0,-1),(1,2,-1),(2,0,-1),(3,0,1),(3,2,1)]),
  .inl (1,2,4,1,[(1,2,-1),(2,0,-1),(2,1,-1),(3,3,-1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (1,1,4,1,[(0,0,-1),(3,1,-1)]),
  .inl (0,1,4,1,[(1,1,1),(1,2,1),(3,0,1),(3,3,1)]),
  .inl (0,3,4,1,[(0,0,-1),(1,2,-1),(2,0,-1),(2,1,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(2,0,2),(2,1,-1),(3,2,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb241valid : sweep orb241 reps3 (extensions orb241 pool) orb241data = true := by decide +kernel
theorem orb241step : advance orb241 reps3 :=
  step pool_mem (by simp [orb241]) (by decide +kernel) orb241valid

def orb242 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,2,3,4,0],![4,3,1,0,2])]
def orb242data : List Witness := [
  .inl (0,0,4,3,[(0,0,4),(1,1,2),(1,2,1),(2,0,3),(2,3,3),(3,1,2),(3,2,1)]),
  .inl (1,2,4,1,[(2,3,-1),(3,0,-1),(3,2,-1)]),
  .inr (12,1,![0,2,1,3,4]),
  .inr (21,1,![0,2,1,3,4]),
  .inl (0,1,4,1,[(1,1,1),(2,3,1),(3,0,1),(3,2,1)]),
  .inr (28,2,![3,2,4,1,0]),
  .inr (29,0,![0,1,2,3,4]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,-2),(1,2,-1),(2,0,4),(2,3,1),(3,0,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,-2),(1,2,-1),(2,0,4),(2,3,1),(3,0,-2),(3,2,-1),(3,3,-4)]),
  .inl (0,1,4,2,[(1,2,-1),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,1,4,2,[(1,2,-1),(2,3,1),(3,1,2),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,4),(1,1,2),(1,2,1),(2,0,4),(2,3,3),(3,1,-2),(3,2,-3),(3,3,-4)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,-1),(2,0,2),(2,3,1),(3,0,-1),(3,3,-2)]),
  .inr (22,3,![1,4,0,2,3]),
  .inr (29,3,![1,4,0,2,3]),
  .inr (18,3,![2,1,3,0,4]),
  .inr (11,3,![2,1,3,0,4]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,4,2,[(0,0,2),(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,1,1)]),
  .inl (0,0,4,2,[(0,0,2),(1,1,1),(1,2,1),(2,0,2),(2,3,1),(3,1,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,7,[(0,0,3),(1,1,-2),(1,2,1),(2,0,3),(2,3,-1),(3,0,1),(3,1,-2),(3,2,-3)]),
  .inl (0,0,1,7,[(0,0,4),(1,1,1),(1,2,3),(2,0,4),(2,3,-1),(3,0,1),(3,1,-4),(3,2,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb242valid : sweep orb242 reps3 (extensions orb242 pool) orb242data = true := by decide +kernel
theorem orb242step : advance orb242 reps3 :=
  step pool_mem (by simp [orb242]) (by decide +kernel) orb242valid

def orb243 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![3,2,4,0,1])]
def orb243data : List Witness := [
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,2),(1,2,1),(2,0,2),(2,3,1),(3,2,-1)]),
  .inl (0,0,1,7,[(0,0,3),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inr (24,3,![1,4,0,2,3]),
  .inr (22,2,![4,3,1,0,2]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb243valid : sweep orb243 reps3 (extensions orb243 pool) orb243data = true := by decide +kernel
theorem orb243step : advance orb243 reps3 :=
  step pool_mem (by simp [orb243]) (by decide +kernel) orb243valid

def orb244 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![3,2,4,1,0])]
def orb244data : List Witness := [
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,7,[(0,0,3),(1,1,-3),(1,2,1),(2,0,3),(2,1,-1),(2,2,-2),(3,0,2)]),
  .inl (0,0,1,1,[(0,0,-1),(1,1,1),(1,2,1),(2,0,1),(2,1,1),(2,3,2),(3,1,-2)]),
  .inr (25,3,![1,4,0,2,3]),
  .inr (29,2,![4,3,1,0,2]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,1,-1),(1,2,1),(2,0,2),(2,2,-1),(3,3,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb244valid : sweep orb244 reps3 (extensions orb244 pool) orb244data = true := by decide +kernel
theorem orb244step : advance orb244 reps3 :=
  step pool_mem (by simp [orb244]) (by decide +kernel) orb244valid

def orb245 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![4,2,3,0,1])]
def orb245data : List Witness := [
  .inr (24,1,![2,0,3,4,1]),
  .inr (28,3,![3,2,4,1,0]),
  .inl (0,0,1,2,[(0,0,-3),(1,1,-1),(1,2,-2),(2,1,-1),(2,2,-2),(2,3,-3),(3,2,3)]),
  .inl (0,0,1,5,[(1,1,-1),(1,2,1),(2,1,-4),(2,2,-2),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb245valid : sweep orb245 reps3 (extensions orb245 pool) orb245data = true := by decide +kernel
theorem orb245step : advance orb245 reps3 :=
  step pool_mem (by simp [orb245]) (by decide +kernel) orb245valid

def orb246 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,3,0,4,2],![4,2,3,1,0])]
def orb246data : List Witness := [
  .inr (27,1,![2,0,3,4,1]),
  .inr (29,0,![0,1,2,3,4]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-1),(1,2,1),(2,1,-4),(2,2,-2),(2,3,-3),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(2,1,-1),(2,2,-1),(2,3,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb246valid : sweep orb246 reps3 (extensions orb246 pool) orb246data = true := by decide +kernel
theorem orb246step : advance orb246 reps3 :=
  step pool_mem (by simp [orb246]) (by decide +kernel) orb246valid

def orb247 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,4,3,2,0],![4,2,0,1,3])]
def orb247data : List Witness := [
  .inl (0,0,1,1,[(0,0,-1),(1,2,-1),(2,1,-1),(3,0,1),(3,2,1)]),
  .inl (0,0,1,4,[(0,0,-2),(1,1,-1),(1,2,-2),(2,1,-3),(2,3,2),(3,0,4),(3,2,3)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,1),(1,2,2),(2,0,2),(2,1,1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-2),(1,2,-1),(2,0,2),(2,1,-1),(2,3,1),(3,0,1),(3,3,-2)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb247valid : sweep orb247 reps3 (extensions orb247 pool) orb247data = true := by decide +kernel
theorem orb247step : advance orb247 reps3 :=
  step pool_mem (by simp [orb247]) (by decide +kernel) orb247valid

def orb248 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![1,4,3,2,0],![4,2,1,0,3])]
def orb248data : List Witness := [
  .inl (0,0,1,4,[(0,0,3),(1,1,-1),(1,2,1),(2,0,3),(2,3,-1),(3,0,-2),(3,2,-3)]),
  .inl (0,0,1,4,[(1,1,-1),(1,2,-2),(2,1,-3),(2,3,2),(3,0,4),(3,2,3)]),
  .inl (0,0,1,2,[(0,0,2),(1,1,1),(1,2,2),(2,0,2),(2,1,1),(3,1,-2),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,1),(2,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb248valid : sweep orb248 reps3 (extensions orb248 pool) orb248data = true := by decide +kernel
theorem orb248step : advance orb248 reps3 :=
  step pool_mem (by simp [orb248]) (by decide +kernel) orb248valid

def orb249 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![4,0,3,2,1],![2,4,0,1,3])]
def orb249data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,2,[(2,0,1),(2,1,-1),(2,3,1),(3,2,1),(3,3,-1)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-2),(1,2,-1),(2,1,-3),(2,3,-1),(3,0,3),(3,2,1)]),
  .inl (0,0,1,5,[(0,0,1),(1,1,-2),(1,2,-2),(2,0,-1),(2,1,-3),(2,3,-2),(3,0,3),(3,2,1)]),
  .inl (0,0,1,1,[(0,0,1),(1,1,-1),(1,2,-1),(2,0,-1),(2,1,-1),(2,3,-1),(3,0,1),(3,1,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb249valid : sweep orb249 reps3 (extensions orb249 pool) orb249data = true := by decide +kernel
theorem orb249step : advance orb249 reps3 :=
  step pool_mem (by simp [orb249]) (by decide +kernel) orb249valid

def orb250 : Block := [anchor,(![0,2,3,1,4],![1,3,0,2,4]),(![4,0,3,2,1],![2,4,1,0,3])]
def orb250data : List Witness := [
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,3,[(1,1,-1),(1,2,-2),(2,0,-1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,4,[(1,1,-1),(1,2,-2),(2,1,-3),(2,3,1),(3,0,3),(3,2,2)]),
  .inl (0,0,1,2,[(0,0,2),(2,0,1),(2,1,-1),(2,3,1),(3,2,1),(3,3,-1)]),
  .inl (0,0,1,5,[(1,1,-2),(1,2,-1),(2,1,-3),(2,3,-1),(3,0,3),(3,2,1)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb250valid : sweep orb250 reps3 (extensions orb250 pool) orb250data = true := by decide +kernel
theorem orb250step : advance orb250 reps3 :=
  step pool_mem (by simp [orb250]) (by decide +kernel) orb250valid

def orb251 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,2,4,3],![3,4,2,0,1])]
def orb251data : List Witness := [
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,4),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,4),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,0,-1),(3,2,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb251valid : sweep orb251 reps3 (extensions orb251 pool) orb251data = true := by decide +kernel
theorem orb251step : advance orb251 reps3 :=
  step pool_mem (by simp [orb251]) (by decide +kernel) orb251valid

def orb252 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,2,4,3],![3,4,2,1,0])]
def orb252data : List Witness := [
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,-1),(1,2,1),(2,0,1),(2,1,-1),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-1),(1,2,1),(2,0,3),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-1),(1,2,1),(2,0,1),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,4,1,[(0,0,-1),(1,3,1),(2,0,1),(2,1,1),(3,0,1)]),
  .inl (0,0,1,2,[(1,2,1),(1,3,1),(2,0,1),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,2,[(1,2,1),(1,3,1),(2,0,1),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,2,[(1,2,1),(1,3,1),(2,0,1),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,1),(1,2,1),(1,3,2),(2,0,1),(2,1,-1),(3,0,1),(3,1,-2)]),
  .inl (0,0,1,3,[(0,0,-1),(1,1,-1),(1,2,-1),(1,3,1),(2,0,2),(2,1,1),(3,0,2),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,3,1),(2,0,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,2,[(0,0,-1),(1,3,1),(2,0,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(2,0,1),(3,0,1)]),
  .inl (0,0,1,5,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,1,-1),(3,2,-2)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,4),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,4),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,2,[(0,0,3),(1,1,1),(1,2,1),(1,3,-1),(2,1,-1),(3,0,1),(3,3,2)]),
  .inl (0,1,3,1,[(0,0,1),(1,3,-1),(3,1,1)]),
  .inl (0,0,1,3,[(0,0,3),(1,1,-1),(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(3,1,1),(3,3,2)]),
  .inl (0,0,1,2,[(0,0,-1),(1,1,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,4,[(0,0,3),(1,1,-1),(1,2,1),(1,3,-1),(2,0,2),(2,1,-1),(3,0,1),(3,3,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb252valid : sweep orb252 reps3 (extensions orb252 pool) orb252data = true := by decide +kernel
theorem orb252step : advance orb252 reps3 :=
  step pool_mem (by simp [orb252]) (by decide +kernel) orb252valid

def orb253 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,0,1])]
def orb253data : List Witness := [
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,-2),(2,0,2),(2,1,-1),(2,2,1),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb253valid : sweep orb253 reps3 (extensions orb253 pool) orb253data = true := by decide +kernel
theorem orb253step : advance orb253 reps3 :=
  step pool_mem (by simp [orb253]) (by decide +kernel) orb253valid

def orb254 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,1,0])]
def orb254data : List Witness := [
  .inl (0,0,1,2,[(0,0,-2),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,-2),(2,0,2),(2,1,-1),(2,2,1),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,-2),(2,0,2),(2,1,-1),(2,2,1),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,-2),(2,0,2),(2,1,-1),(2,2,1),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,5),(1,1,-1),(1,2,-2),(1,3,-3),(2,0,2),(2,1,-1),(2,2,-2),(3,2,3)]),
  .inl (0,0,1,2,[(0,0,-2),(1,1,-2),(1,2,-1),(2,0,1),(2,1,1),(2,2,2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,4),(1,1,-2),(1,2,-1),(1,3,-3),(2,0,1),(2,1,-2),(2,2,-1),(3,1,3)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb254valid : sweep orb254 reps3 (extensions orb254 pool) orb254data = true := by decide +kernel
theorem orb254step : advance orb254 reps3 :=
  step pool_mem (by simp [orb254]) (by decide +kernel) orb254valid

def orb255 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![1,0,3,2,4],![2,3,0,1,4])]
def orb255data : List Witness := [
  .inl (0,0,1,3,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-2),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-2),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-2),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-2),(3,2,1)]),
  .inl (0,0,1,1,[(0,0,-1),(1,2,1),(1,3,1),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,5,[(0,0,2),(1,1,-1),(1,2,-2),(1,3,-2),(2,0,1),(2,1,-2),(3,0,2),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,2,-2),(1,3,-2),(2,0,1),(2,1,-4),(3,0,2),(3,2,1)]),
  .inl (0,0,1,6,[(0,0,3),(1,1,-1),(1,2,-2),(1,3,-2),(2,0,1),(2,1,-4),(3,0,2),(3,2,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,3,-1),(2,0,1),(2,1,-1),(3,0,1),(3,3,1)]),
  .inl (0,0,1,5,[(0,0,2),(1,3,-1),(2,0,2),(2,1,-2),(3,0,1),(3,1,-1)]),
  .inl (0,0,1,4,[(0,0,1),(1,3,-1),(2,0,2),(2,1,-1),(3,0,1),(3,1,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb255valid : sweep orb255 reps3 (extensions orb255 pool) orb255data = true := by decide +kernel
theorem orb255step : advance orb255 reps3 :=
  step pool_mem (by simp [orb255]) (by decide +kernel) orb255valid

def orb256 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3]),(![4,0,3,1,2],![3,2,0,4,1])]
def orb256data : List Witness := [
  .inl (0,0,1,8,[(0,0,4),(1,1,-2),(1,2,-2),(1,3,-1),(2,0,1),(2,1,-4),(2,3,2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,8,[(0,0,4),(1,1,-2),(1,2,-2),(1,3,-1),(2,0,1),(2,1,-4),(2,3,2),(3,0,3)]),
  .inl (0,0,1,2,[(0,0,1),(1,1,-1),(1,2,-1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,2),(1,1,-1),(1,2,2),(1,3,-2),(2,0,2),(2,1,1),(2,3,4),(3,2,-3)]),
  .inl (0,0,1,2,[(0,0,1),(2,1,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb256valid : sweep orb256 reps3 (extensions orb256 pool) orb256data = true := by decide +kernel
theorem orb256step : advance orb256 reps3 :=
  step pool_mem (by simp [orb256]) (by decide +kernel) orb256valid

def orb257 : Block := [anchor,(![0,2,3,4,1],![1,3,4,0,2]),(![1,0,2,4,3],![3,4,2,1,0])]
def orb257data : List Witness := [
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,2,-1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,3,[(0,0,1),(1,1,-1),(2,0,1),(2,1,-1),(3,0,1)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,-1),(1,2,1),(1,3,1),(2,0,4),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,6,[(0,0,4),(1,1,-1),(1,2,1),(1,3,1),(2,0,4),(2,1,-1),(3,0,-1),(3,2,-2)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(3,0,-1),(3,2,-2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb257valid : sweep orb257 reps3 (extensions orb257 pool) orb257data = true := by decide +kernel
theorem orb257step : advance orb257 reps3 :=
  step pool_mem (by simp [orb257]) (by decide +kernel) orb257valid

def orb258 : Block := [anchor,(![0,2,3,4,1],![1,3,4,0,2]),(![1,3,0,4,2],![4,2,3,1,0])]
def orb258data : List Witness := [
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,4,[(0,0,-1),(1,1,-1),(1,2,1),(1,3,-3),(2,0,-1),(2,1,-4),(2,2,-2),(3,0,3)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,-1),(2,1,-1),(2,2,-1),(3,0,1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb258valid : sweep orb258 reps3 (extensions orb258 pool) orb258data = true := by decide +kernel
theorem orb258step : advance orb258 reps3 :=
  step pool_mem (by simp [orb258]) (by decide +kernel) orb258valid

end Tied31

namespace Tied31

lemma next1 : ∀ a ∈ reps1, advance a reps2 := by
  intro a ha
  simp only [reps1,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb100step
  · exact orb101step
  · exact orb102step
  · exact orb103step
  · exact orb104step
  · exact orb105step
  · exact orb106step
  · exact orb107step
  · exact orb108step
  · exact orb109step
  · exact orb110step
  · exact orb111step
  · exact orb112step
  · exact orb113step
  · exact orb114step
  · exact orb115step
  · exact orb116step
  · exact orb117step
  · exact orb118step
  · exact orb119step

lemma next2 : ∀ a ∈ reps2, advance a reps3 := by
  intro a ha
  simp only [reps2,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb200step
  · exact orb201step
  · exact orb202step
  · exact orb203step
  · exact orb204step
  · exact orb205step
  · exact orb206step
  · exact orb207step
  · exact orb208step
  · exact orb209step
  · exact orb210step
  · exact orb211step
  · exact orb212step
  · exact orb213step
  · exact orb214step
  · exact orb215step
  · exact orb216step
  · exact orb217step
  · exact orb218step
  · exact orb219step
  · exact orb220step
  · exact orb221step
  · exact orb222step
  · exact orb223step
  · exact orb224step
  · exact orb225step
  · exact orb226step
  · exact orb227step
  · exact orb228step
  · exact orb229step
  · exact orb230step
  · exact orb231step
  · exact orb232step
  · exact orb233step
  · exact orb234step
  · exact orb235step
  · exact orb236step
  · exact orb237step
  · exact orb238step
  · exact orb239step
  · exact orb240step
  · exact orb241step
  · exact orb242step
  · exact orb243step
  · exact orb244step
  · exact orb245step
  · exact orb246step
  · exact orb247step
  · exact orb248step
  · exact orb249step
  · exact orb250step
  · exact orb251step
  · exact orb252step
  · exact orb253step
  · exact orb254step
  · exact orb255step
  · exact orb256step
  · exact orb257step
  · exact orb258step

lemma map_to_final (hf : Fits [anchor]) : ∃ g ∈ reps3, Fits g :=
  glue (glue orb000step next1) next2 hf

end Tied31


/- Locate the unique tie, send its two positions to 0 and 1, and initialize the counterexample invariant. -/
namespace Tied31
open Finset Function
open scoped Classical

lemma tie_rule (u : I → ℚ) (ha : (univ.image u).card = 4) (he : u 0 = u 1) :
    ∀ i j, u i = u j → sameU i j = true := by
  let s : Finset I := univ.erase 0
  have hs : s.image u = univ.image u := by
    apply Subset.antisymm (image_subset_image (erase_subset _ _))
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    by_cases hi : i = 0
    · exact mem_image.mpr ⟨1,by simp,by rw [hi,he]⟩
    exact mem_image.mpr ⟨i,by simp [hi],rfl⟩
  have inj : Set.InjOn u (↑s) := card_image_iff.mp (by rw [hs,ha]; decide)
  intro i j h
  have heq (a : I) (h' : u 0 = u a) : a.val < 2 := by
    by_cases h0 : a = 0
    · rw [h0]; decide
    rw [show a = 1 from inj (by simp [s,h0]) (by simp [s]) (h'.symm.trans he)]
    decide
  by_cases hi : i = 0
  · subst i; simp [sameU,heq _ h]
  by_cases hj : j = 0
  · subst j; simp [sameU,heq _ h.symm]
  have h' : i = j := inj (by simp [s,hi]) (by simp [s,hj]) h
  simp [sameU,h']

lemma entry (x y z w : I → ℚ) (c : H → ℚ) (p s : H → Perm)
    (hi : Injective x ∧ Injective y ∧ Injective z ∧ Injective w)
    (hd : Injective (fun i => x i - z i) ∧ Injective c)
    (hU : (univ.image fun i => x i + y i).card = 4)
    (h0 : (∀ i, p 0 i = i) ∧ (∀ i, s 0 i = i))
    (ex : ∀ h i, x i + y (p h i) = x (s h i) + y (s h i))
    (ez : ∀ h i, z i + w (p h i) = z (s h i) + w (s h i))
    (inc : ∀ h j, (∃ i, z i + y (p h i) = c j) ↔ j ≠ h)
    (hp : ∀ h k, h ≠ k → (univ.filter fun i => p h i = p k i).card ≤ 2)
    (rep : ∀ h k, h ≠ k → ∀ i, p h i = p k i → ∃ j, z i + y (p h i) = c j)
    (bad : ∀ (d : Perm) (m : Relabel) h, ¬ Model (x ∘ d) (y ∘ (d.trans (p h)))
      (z ∘ d) (w ∘ (d.trans (p h))) (c ∘ m)) :
    Fits [anchor] := by
  let U := fun i => x i + y i
  have hn : ¬Injective U := by
    intro h
    have e := card_image_of_injective univ h
    rw [card_univ] at e
    exact (by decide : Fintype.card I ≠ 4) (e.symm.trans hU)
  unfold Injective at hn
  push Not at hn
  obtain ⟨i,j,hij,ne⟩ := hn
  let T := Equiv.swap (0 : I) i
  let D := (Equiv.swap (1 : I) (T.symm j)).trans T
  have e0 : D 0 = i := by
    have hj : (0 : I) ≠ T.symm j := by
      intro he
      exact ne (by simpa [T] using congrArg T he)
    change T (Equiv.swap (1 : I) (T.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj]
    simp [T]
  have e1 : D 1 = j := by simp [D]
  have eq : x (D 0) + y (D 0) = x (D 1) + y (D 1) := by rw [e0,e1]; exact hij
  have he : (univ.image fun i => x (D i) + y (D i)).card = 4 := by
    change (univ.image (U ∘ D)).card = 4
    have hf : univ.image D = univ := by
      ext j
      obtain ⟨a,rfl⟩ := D.surjective j
      exact iff_of_true (mem_image.mpr ⟨a,mem_univ _,rfl⟩) (mem_univ _)
    rw [← image_image,hf]
    exact hU
  let np (h : H) := (D.trans (p h)).trans D.symm
  let ns (h : H) := (D.trans (s h)).trans D.symm
  have rp (h i) : D (np h i) = p h (D i) := D.apply_symm_apply _
  have sp (h i) : D (ns h i) = s h (D i) := D.apply_symm_apply _
  have cap (h k : H) (hne : h ≠ k) : (univ.filter fun i => np h i = np k i).card ≤ 2 := by
    let T' := univ.filter fun i => np h i = np k i
    have sub : T'.image D ⊆ univ.filter fun i => p h i = p k i := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,by rw [← rp,← rp,(mem_filter.mp hi).2]⟩
    have hc := (card_le_card sub).trans (hp h k hne)
    rw [card_image_of_injective _ D.injective] at hc
    exact hc
  refine ⟨⟨x ∘ D,y ∘ D,z ∘ D,w ∘ D,c,np,ns,
    hi.1.comp D.injective,hi.2.1.comp D.injective,hi.2.2.1.comp D.injective,
    hi.2.2.2.comp D.injective,hd.1.comp D.injective,hd.2,
    tie_rule _ he eq,eq,cap,?_,?_,?_,?_,?_⟩,?_⟩
  · intro h j
    simp only [comp_apply,rp,sp]
    exact ex h _
  · intro h j
    simp only [comp_apply,rp,sp]
    exact ez h _
  · intro h k
    simp only [comp_apply,rp]
    rw [← inc h]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨D a,ha⟩
    · rintro ⟨a,ha⟩
      obtain ⟨a,rfl⟩ := D.surjective a
      exact ⟨a,ha⟩
  · intro h k hne j hj
    simp only [comp_apply,rp]
    exact rep h k hne _ (by rw [← rp,← rp,hj])
  · intro d m h hm
    apply bad (d.trans D) m h
    have et : ((d.trans (np h)).trans D) = (d.trans D).trans (p h) :=
      Equiv.ext fun j => rp h (d j)
    rw [← et]
    exact hm
  · intro r hr
    rw [List.mem_singleton.mp hr]
    exact ⟨0,Prod.ext (funext fun j => D.injective ((rp 0 j).trans (h0.1 _)))
      (funext fun j => D.injective ((sp 0 j).trans (h0.2 _)))⟩

end Tied31


/- Each end block gives a bijection between rows and omitted labels. Shared edges are colored. No global uniqueness assumption is imposed on a repeated color. -/
namespace Tied31
open Function
abbrev Maps := H → I → I

structure Palette (P : Maps) (x y z w : I → ℚ) (c : H → ℚ) : Prop where
  hx : Injective x
  hy : Injective y
  hz : Injective z
  hw : Injective w
  hd : Injective fun i => x i - z i
  hc : Injective c
  hu : ∀ i j, x i + y i = x j + y j → sameU i j = true
  inc : ∀ h j, (∃ i, z i + y (P h i) = c j) ↔ j ≠ h
  rep : ∀ h k, h ≠ k → ∀ i, P h i = P k i → ∃ j, z i + y (P h i) = c j

lemma Palette.miss {P : Maps} {x y z w : I → ℚ} {c : H → ℚ}
    (u : Palette P x y z w c) (h : H) (i : I) : z i + y (P h i) ≠ c h :=
  fun e => (u.inc h h).mp ⟨i,e⟩ rfl

lemma two_labels {c : H → ℚ} {u : ℚ} {h k : H} (hs : ∃ j, u = c j)
    (hn : u ≠ c h) (hk : u ≠ c k) (a b : H)
    (hcov : ∀ j, j ≠ h → j ≠ k → j = a ∨ j = b) : u = c a ∨ u = c b := by
  obtain ⟨j,hj⟩ := hs
  rcases hcov j (fun e => hn (e ▸ hj)) (fun e => hk (e ▸ hj)) with rfl|rfl
  · exact .inl hj
  · exact .inr hj

lemma hit5 {f : I → ℚ} {c : ℚ} (he : ∃ i, f i = c) :
    f 0 = c ∨ f 1 = c ∨ f 2 = c ∨ f 3 = c ∨ f 4 = c := by
  obtain ⟨i,hi⟩ := he
  fin_cases i
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr (.inl hi))
  · exact .inr (.inr (.inr (.inl hi)))
  · exact .inr (.inr (.inr (.inr hi)))

def matrixBlock (p s : Maps) : Block := List.ofFn (fun h => (p h,s h))

lemma extract (P S : Maps) (h0 : ∀ i, P 0 i = i)
    (uniq : ∀ i j, P i = P j → i = j) (h : Fits (matrixBlock P S)) :
    ∃ (x y z w : I → ℚ) (c : H → ℚ), Palette P x y z w c ∧
      x 0 + y 0 = x 1 + y 1 ∧
      (∀ h i, x i + y (P h i) = x (S h i) + y (S h i)) ∧
      (∀ h i, z i + w (P h i) = z (S h i) + w (S h i)) ∧ ¬Model x y z w c := by
  obtain ⟨a,ha⟩ := h
  choose f hf using fun h => ha (P h,S h) (List.mem_ofFn.mpr ⟨h,rfl⟩)
  have pp (h) : (⇑(a.p (f h))) = P h := congrArg Prod.fst (hf h)
  have ss (h) : (⇑(a.s (f h))) = S h := congrArg Prod.snd (hf h)
  have hf' : Injective f := by
    intro i j he
    apply uniq
    rw [← pp, ← pp,he]
  let m := Equiv.ofBijective f (Injective.bijective_of_finite hf')
  refine ⟨a.x,a.y,a.z,a.w,a.c ∘ m,⟨a.hx,a.hy,a.hz,a.hw,a.hd,a.hc.comp m.injective,
    a.hu,?_,?_⟩,a.tied,?_,?_,?_⟩
  · intro h j
    rw [← pp]
    exact (a.inc (f h) (f j)).trans hf'.ne_iff
  · intro h k hh i
    rw [← pp h,← pp k]
    intro he
    obtain ⟨j,hj⟩ := a.reps _ _ (hf'.ne hh) i he
    obtain ⟨j,rfl⟩ := m.surjective j
    exact ⟨j,hj⟩
  · intro h i; rw [← pp, ← ss]; exact a.ex _ _
  · intro h i; rw [← pp, ← ss]; exact a.ez _ _
  · intro hm
    have eq : a.p (f 0) = Equiv.refl I := Equiv.ext fun i => (congrFun (pp 0) i).trans (h0 i)
    apply a.bad (Equiv.refl _) m (f 0)
    rw [eq]
    exact hm

end Tied31


/- Five linear systems after rechoosing a marked row. The fifth system has a weaker untied second-coordinate space. -/
namespace Tied31

def P0 : Maps := ![![0,1,2,3,4],![0,1,3,4,2],![0,2,1,4,3],![4,1,2,0,3]]

def body0 (x y : I → ℚ) : Prop :=
  x 1 = x 0+2*y 0-2*y 3 ∧
  x 2 = x 0+y 0-2*y 3+y 4 ∧
  x 3 = x 0-y 3+y 4 ∧
  x 4 = x 0+y 0-y 3 ∧
  y 1 = -y 0+2*y 3 ∧
  y 2 = -y 0+y 3+y 4

def P1 : Maps := ![![0,1,2,3,4],![0,2,1,4,3],![0,2,3,1,4],![2,1,0,4,3]]

def body1 (x y : I → ℚ) : Prop :=
  x 1 = x 0+(3/2)*y 0-y 2-(1/2)*y 4 ∧
  x 2 = x 0+(1/2)*y 0-(1/2)*y 4 ∧
  x 3 = x 0+y 0-y 4 ∧
  x 4 = x 0+y 2-y 4 ∧
  y 1 = -(1/2)*y 0+y 2+(1/2)*y 4 ∧
  y 3 = (1/2)*y 0+(1/2)*y 4

def P2 : Maps := ![![0,1,2,3,4],![0,2,1,4,3],![0,2,3,1,4],![3,1,2,4,0]]

def body2 (x y : I → ℚ) : Prop :=
  x 1 = x 0+2*y 0-2*y 3 ∧
  x 2 = x 0+y 0-y 3 ∧
  x 3 = x 0+y 0-y 4 ∧
  x 4 = x 0+y 3-y 4 ∧
  y 1 = -y 0+2*y 3 ∧
  y 2 = -y 0+3*y 3-y 4

def P3 : Maps := ![![0,1,2,3,4],![0,2,3,1,4],![1,2,3,4,0],![1,3,0,4,2]]

def body3 (x y : I → ℚ) : Prop :=
  x 1 = x 0+(3/4)*y 0-(3/4)*y 4 ∧
  x 2 = x 0+(1/2)*y 0-(1/2)*y 4 ∧
  x 3 = x 0+y 0-y 4 ∧
  x 4 = x 0+(1/4)*y 0-(1/4)*y 4 ∧
  y 1 = (1/4)*y 0+(3/4)*y 4 ∧
  y 2 = (3/4)*y 0+(1/4)*y 4 ∧
  y 3 = (1/2)*y 0+(1/2)*y 4

def P4 : Maps := ![![0,1,2,3,4],![0,2,3,1,4],![1,2,3,4,0],![1,3,0,4,2]]

def body4 (x y : I → ℚ) : Prop :=
  x 1 = x 0+(3/4)*y 0-(3/4)*y 4 ∧
  x 2 = x 0+(1/2)*y 0-(1/2)*y 4 ∧
  x 3 = x 0+y 0-y 4 ∧
  x 4 = x 0+(1/4)*y 0-(1/4)*y 4 ∧
  y 1 = (1/4)*y 0+(3/4)*y 4 ∧
  y 2 = (3/4)*y 0+(1/4)*y 4 ∧
  y 3 = (1/2)*y 0+(1/2)*y 4
def body5 (x y : I → ℚ) : Prop :=
  x 1 = x 0+(1/2)*y 0+(1/2)*y 3-y 4 ∧
  x 2 = x 0+y 3-y 4 ∧
  x 3 = x 0+y 0-y 4 ∧
  x 4 = x 0-(1/2)*y 0+(3/2)*y 3-y 4 ∧
  y 1 = -(1/2)*y 0+(3/2)*y 3 ∧
  y 2 = (1/2)*y 0+(1/2)*y 3
end Tied31


/- Color incidence branches. Each excluded leaf derives a specific forbidden equality; each live leaf recovers all five arrays. -/
namespace Tied31
set_option maxHeartbeats 8000000 in
lemma classify0 (x y z w : I → ℚ) (c : H → ℚ) (h : Palette P0 x y z w c)
    (u : body0 x y) (v : body0 z w) : Model x y z w c := by
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := u
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := v
  have r00 : z 0 + y 0 = c 3 := by
    have hv : ∃ k, z 0 + y 0 = c k := h.rep 0 1 (by decide) 0 (by rfl)
    obtain hs | hs := two_labels hv (h.miss 0 0) (h.miss 1 0) 3 2 (by decide)
    · exact hs
    · exact (h.miss 2 0 hs).elim
  have r11 : z 1 + y 1 = c 2 := by
    have hv : ∃ k, z 1 + y 1 = c k := h.rep 0 1 (by decide) 1 (by rfl)
    obtain hs | hs := two_labels hv (h.miss 0 1) (h.miss 1 1) 2 3 (by decide)
    · exact hs
    · exact (h.miss 3 1 hs).elim
  have r22 : z 2 + y 2 = c 1 ∨ z 2 + y 2 = c 2 := by
    have hv : ∃ k, z 2 + y 2 = c k := h.rep 0 3 (by decide) 2 (by rfl)
    exact two_labels hv (h.miss 0 2) (h.miss 3 2) 1 2 (by decide)
  have r34 : z 3 + y 4 = c 0 ∨ z 3 + y 4 = c 3 := by
    have hv : ∃ k, z 3 + y 4 = c k := h.rep 1 2 (by decide) 3 (by rfl)
    exact two_labels hv (h.miss 1 3) (h.miss 2 3) 0 3 (by decide)
  have d01 : z 0 + y 0 = c 0 ∨ z 1 + y 1 = c 0 ∨ z 2 + y 3 = c 0 ∨ z 3 + y 4 = c 0 ∨ z 4 + y 2 = c 0 :=
    hit5 (f:=fun l => z l + y (P0 1 l)) ((h.inc 1 0).mpr (by decide))
  have d02 : z 0 + y 0 = c 0 ∨ z 1 + y 2 = c 0 ∨ z 2 + y 1 = c 0 ∨ z 3 + y 4 = c 0 ∨ z 4 + y 3 = c 0 :=
    hit5 (f:=fun l => z l + y (P0 2 l)) ((h.inc 2 0).mpr (by decide))
  have d10 : z 0 + y 0 = c 1 ∨ z 1 + y 1 = c 1 ∨ z 2 + y 2 = c 1 ∨ z 3 + y 3 = c 1 ∨ z 4 + y 4 = c 1 :=
    hit5 (f:=fun l => z l + y (P0 0 l)) ((h.inc 0 1).mpr (by decide))
  have d12 : z 0 + y 0 = c 1 ∨ z 1 + y 2 = c 1 ∨ z 2 + y 1 = c 1 ∨ z 3 + y 4 = c 1 ∨ z 4 + y 3 = c 1 :=
    hit5 (f:=fun l => z l + y (P0 2 l)) ((h.inc 2 1).mpr (by decide))
  have d13 : z 0 + y 4 = c 1 ∨ z 1 + y 1 = c 1 ∨ z 2 + y 2 = c 1 ∨ z 3 + y 0 = c 1 ∨ z 4 + y 3 = c 1 :=
    hit5 (f:=fun l => z l + y (P0 3 l)) ((h.inc 3 1).mpr (by decide))
  rcases r22 with f0 | f0
  · rcases d12 with f1 | f1 | f1 | f1 | f1
    · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 3)) (by linear_combination r00 - f1)
    · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination -f0 + f1)
    · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 - u4 + u5 - f0 + f1)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 2*u5 + w0 - 2*w1 + 2*w2 + 2*f0 - 2*f1)
    · rcases d01 with f2 | f2 | f2 | f2 | f2
      · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 3)) (by linear_combination r00 - f2)
      · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 2)) (by linear_combination r11 - f2)
      · rcases d02 with f3 | f3 | f3 | f3 | f3
        · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 3)) (by linear_combination r00 - f3)
        · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 + u5 + f2 - f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 2*u4 - 2*f2 + 2*f3)
        · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 3)) (by linear_combination -u5 - w1 + w2 + w3 + r00 + f0 - f1 - f3)
        · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 + u5 - f0 + f1 + f2 - f3)
      · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 3)) (by linear_combination -u5 - w1 + w2 + w3 + r00 + f0 - f1 - f2)
      · rcases d02 with f3 | f3 | f3 | f3 | f3
        · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 3)) (by linear_combination r00 - f3)
        · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination w0 - 2*w3 + 2*f2 - 2*f3)
        · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 - u4 + u5 - w1 + w2 + w3 - f2 + f3)
        · exfalso; exact (h.hc.ne (by decide : (0 : H) ≠ 3)) (by linear_combination -u5 - w1 + w2 + w3 + r00 + f0 - f1 - f3)
        · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 + u5 - f2 + f3)
  · rcases r34 with f1 | f1
    · rcases d10 with f2 | f2 | f2 | f2 | f2
      · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 3)) (by linear_combination r00 - f2)
      · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination r11 - f2)
      · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination f0 - f2)
      · rcases d13 with f3 | f3 | f3 | f3 | f3
        · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 + f2 - f3)
        · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination r11 - f3)
        · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination f0 - f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 2*f2 - 2*f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 - u4 + u5 - w0 + w1 - w2 + w3 + r11 - f0 + f2 - f3)
      · rcases d13 with f3 | f3 | f3 | f3 | f3
        · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -w0 + 2*w3 - 2*f2 + 2*f3)
        · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination r11 - f3)
        · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination f0 - f3)
        · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 - w0 + w1 - w2 + w3 - f2 + f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 - f2 + f3)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 2*u4 + 2*u5 - w0 + 2*w1 - 2*w2 - 2*r00 + 2*r11 - 2*f0 + 2*f1)

end Tied31

namespace Tied31
set_option maxHeartbeats 8000000 in
lemma classify1 (x y z w : I → ℚ) (c : H → ℚ) (h : Palette P1 x y z w c)
    (u : body1 x y) (v : body1 z w) : Model x y z w c := by
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := u
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := v
  have r00 : z 0 + y 0 = c 3 := by
    have hv : ∃ k, z 0 + y 0 = c k := h.rep 0 1 (by decide) 0 (by rfl)
    obtain hs | hs := two_labels hv (h.miss 0 0) (h.miss 1 0) 3 2 (by decide)
    · exact hs
    · exact (h.miss 2 0 hs).elim
  have r11 : z 1 + y 1 = c 1 ∨ z 1 + y 1 = c 2 := by
    have hv : ∃ k, z 1 + y 1 = c k := h.rep 0 3 (by decide) 1 (by rfl)
    exact two_labels hv (h.miss 0 1) (h.miss 3 1) 1 2 (by decide)
  have r12 : z 1 + y 2 = c 0 ∨ z 1 + y 2 = c 3 := by
    have hv : ∃ k, z 1 + y 2 = c k := h.rep 1 2 (by decide) 1 (by rfl)
    exact two_labels hv (h.miss 1 1) (h.miss 2 1) 0 3 (by decide)
  have r34 : z 3 + y 4 = c 0 ∨ z 3 + y 4 = c 2 := by
    have hv : ∃ k, z 3 + y 4 = c k := h.rep 1 3 (by decide) 3 (by rfl)
    exact two_labels hv (h.miss 1 3) (h.miss 3 3) 0 2 (by decide)
  have r43 : z 4 + y 3 = c 0 ∨ z 4 + y 3 = c 2 := by
    have hv : ∃ k, z 4 + y 3 = c k := h.rep 1 3 (by decide) 4 (by rfl)
    exact two_labels hv (h.miss 1 4) (h.miss 3 4) 0 2 (by decide)
  have r44 : z 4 + y 4 = c 1 ∨ z 4 + y 4 = c 3 := by
    have hv : ∃ k, z 4 + y 4 = c k := h.rep 0 2 (by decide) 4 (by rfl)
    exact two_labels hv (h.miss 0 4) (h.miss 2 4) 1 3 (by decide)
  have d02 : z 0 + y 0 = c 0 ∨ z 1 + y 2 = c 0 ∨ z 2 + y 3 = c 0 ∨ z 3 + y 1 = c 0 ∨ z 4 + y 4 = c 0 :=
    hit5 (f:=fun l => z l + y (P1 2 l)) ((h.inc 2 0).mpr (by decide))
  have d12 : z 0 + y 0 = c 1 ∨ z 1 + y 2 = c 1 ∨ z 2 + y 3 = c 1 ∨ z 3 + y 1 = c 1 ∨ z 4 + y 4 = c 1 :=
    hit5 (f:=fun l => z l + y (P1 2 l)) ((h.inc 2 1).mpr (by decide))
  have d13 : z 0 + y 2 = c 1 ∨ z 1 + y 1 = c 1 ∨ z 2 + y 0 = c 1 ∨ z 3 + y 4 = c 1 ∨ z 4 + y 3 = c 1 :=
    hit5 (f:=fun l => z l + y (P1 3 l)) ((h.inc 3 1).mpr (by decide))
  have d20 : z 0 + y 0 = c 2 ∨ z 1 + y 1 = c 2 ∨ z 2 + y 2 = c 2 ∨ z 3 + y 3 = c 2 ∨ z 4 + y 4 = c 2 :=
    hit5 (f:=fun l => z l + y (P1 0 l)) ((h.inc 0 2).mpr (by decide))
  have d21 : z 0 + y 0 = c 2 ∨ z 1 + y 2 = c 2 ∨ z 2 + y 1 = c 2 ∨ z 3 + y 4 = c 2 ∨ z 4 + y 3 = c 2 :=
    hit5 (f:=fun l => z l + y (P1 1 l)) ((h.inc 1 2).mpr (by decide))
  rcases r11 with f0 | f0
  · rcases d12 with f1 | f1 | f1 | f1 | f1
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 + f0 - f1)
    · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 - u4 + f0 - f1)
    · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 + u4 - u5 - f0 + f1)
    · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 3)) (by linear_combination f0 - f1)
    · rcases r12 with f2 | f2
      · rcases r34 with f3 | f3
        · rcases d20 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hc.ne (by decide : (2 : H) ≠ 3)) (by linear_combination r00 - f4)
          · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination -f0 + f4)
          · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination w0 - w1 - w2 + w3 - f1 - f2 + f3 + f4)
          · rcases d21 with f5 | f5 | f5 | f5 | f5
            · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u4 + u5 + f0 - f1 - f2 + f3 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + u5 - f2 + f3 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 - (2/3)*u4 + (1/3)*u5 + (1/3)*w0 - (1/3)*w1 - (1/3)*w2 + (1/3)*w3 + (1/3)*f0 - (1/3)*f1 - (2/3)*f2 + (2/3)*f3 - (1/3)*f4 + (1/3)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + u5 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 - u4 + f0 - f1 - f2 + f3 - f4 + f5)
          · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination -f1 + f4)
        · rcases d20 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + w1 - (1/2)*w2 + (1/2)*f3 - (1/2)*f4)
          · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination w0 - w1 - w2 + w3 + f0 - f1 + f3 - f4)
          · refine ⟨-w 0+w 2,-w 0+w 3,x 0,y 0,z 0,w 0,.inl ⟨?_,?_,?_,?_,?_⟩⟩
            · funext i
              fin_cases i
              · change x 0 = x 0
                ring
              · change x 1 = x 0-6*(-w 0+w 2)+(-w 0+w 3)
                linear_combination u0 + 3*u4 + 3*w0 - 2*w1 + 2*w2 - 3*w3 - w5 - 3*f0 + 3*f1 - 2*f3 + 2*f4
              · change x 2 = x 0-2*(-w 0+w 2)
                linear_combination u1 + u4 + w0 - w1 + w2 - w3 - f0 + f1 - f3 + f4
              · change x 3 = x 0-4*(-w 0+w 2)
                linear_combination u2 + 2*u4 + 2*w0 - 2*w1 + 2*w2 - 2*w3 - 2*f0 + 2*f1 - 2*f3 + 2*f4
              · change x 4 = x 0-(-w 0+w 3)
                linear_combination u3 - w1 + w2 + w5 - f3 + f4
            · funext i
              fin_cases i
              · change y 0 = y 0
                ring
              · change y 1 = y 0+6*(-w 0+w 2)-(-w 0+w 3)
                linear_combination -2*u4 - 3*w0 + 2*w1 - 2*w2 + 3*w3 + w5 + 3*f0 - 3*f1 + 2*f3 - 2*f4
              · change y 2 = y 0+4*(-w 0+w 2)-(-w 0+w 3)
                linear_combination -2*u4 - 2*w0 + w1 - w2 + 2*w3 + w5 + 2*f0 - 2*f1 + f3 - f4
              · change y 3 = y 0+2*(-w 0+w 2)
                linear_combination -u4 + u5 - w0 + w1 - w2 + w3 + f0 - f1 + f3 - f4
              · change y 4 = y 0+4*(-w 0+w 2)
                linear_combination -2*u4 - 2*w0 + 2*w1 - 2*w2 + 2*w3 + 2*f0 - 2*f1 + 2*f3 - 2*f4
            · funext i
              fin_cases i
              · change z 0 = z 0
                ring
              · change z 1 = z 0-(-w 0+w 2)-(-w 0+w 3)
                linear_combination w0 + w5
              · change z 2 = z 0-(-w 0+w 3)
                linear_combination w1 + w5
              · change z 3 = z 0-2*(-w 0+w 3)
                linear_combination w2 + 2*w5
              · change z 4 = z 0+(-w 0+w 2)-2*(-w 0+w 3)
                linear_combination w3 + 2*w5
            · funext i
              fin_cases i
              · change w 0 = w 0
                ring
              · change w 1 = w 0+(-w 0+w 2)+(-w 0+w 3)
                linear_combination w4 - w5
              · change w 2 = w 0+(-w 0+w 2)
                ring
              · change w 3 = w 0+(-w 0+w 3)
                ring
              · change w 4 = w 0+2*(-w 0+w 3)
                linear_combination -2*w5
            · funext i
              fin_cases i
              · change c 0 = z 0+y 0+3*(-w 0+w 2)-2*(-w 0+w 3)
                linear_combination -2*u4 - w0 + w1 - w2 + 2*w3 + 2*w5 + 2*f0 - 2*f1 - f2 + f3 - f4
              · change c 1 = z 0+y 0+5*(-w 0+w 2)-2*(-w 0+w 3)
                linear_combination -2*u4 - 2*w0 + 2*w1 - 2*w2 + 3*w3 + 2*w5 + 2*f0 - 3*f1 + 2*f3 - 2*f4
              · change c 2 = z 0+y 0+4*(-w 0+w 2)-2*(-w 0+w 3)
                linear_combination -2*u4 - 2*w0 + 2*w1 - w2 + 2*w3 + 2*w5 + 2*f0 - 2*f1 + f3 - 2*f4
              · change c 3 = z 0+y 0
                linear_combination -r00
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + u5 + f3 - f4)
          · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination w0 - w1 - w2 + w3 + f3 - f4)
      · exfalso; exact (show z 4 + y 3 ≠ c 3 from h.miss 3 4) (by linear_combination u4 + u5 - f0 + f1 + f2)
  · rcases r34 with f1 | f1
    · rcases d02 with f2 | f2 | f2 | f2 | f2
      · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + w1 - (1/2)*w2 + (1/2)*f1 - (1/2)*f2)
      · rcases r43 with f3 | f3
        · exfalso; exact (show z 4 + y 4 ≠ c 2 from h.miss 2 4) (by linear_combination -u4 - u5 + f0 - f2 + f3)
        · rcases r44 with f4 | f4
          · rcases d13 with f5 | f5 | f5 | f5 | f5
            · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 2)) (by linear_combination w0 - w1 - w2 + w3 + f1 - f2 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + u5 + f0 - f3 + f4 - f5)
            · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 + w0 - w1 - w2 + w3 + f1 - f2 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 - (1/2)*u4 + (1/2)*u5 + (1/2)*f0 + (1/2)*f1 - (1/2)*f2 - (1/2)*f3 + (1/2)*f4 - (1/2)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + u5 + f4 - f5)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - (1/2)*u4 + (1/2)*u5 + w0 - (3/2)*w2 + w3 + (1/2)*r00 + (1/2)*f0 + (3/2)*f1 - (3/2)*f2 - (1/2)*f3 - (1/2)*f4)
      · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 + u5 + 2*w1 - w2 + f1 - f2)
      · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 3)) (by linear_combination u0 - u2 + u4 + f1 - f2)
      · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination w0 - w1 - w2 + w3 + f1 - f2)
    · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 3)) (by linear_combination u0 - u2 + u4 - f0 + f1)

end Tied31

namespace Tied31
set_option maxHeartbeats 8000000 in
lemma classify2 (x y z w : I → ℚ) (c : H → ℚ) (h : Palette P2 x y z w c)
    (u : body2 x y) (v : body2 z w) : Model x y z w c := by
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := u
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := v
  have r00 : z 0 + y 0 = c 3 := by
    have hv : ∃ k, z 0 + y 0 = c k := h.rep 0 1 (by decide) 0 (by rfl)
    obtain hs | hs := two_labels hv (h.miss 0 0) (h.miss 1 0) 3 2 (by decide)
    · exact hs
    · exact (h.miss 2 0 hs).elim
  have r11 : z 1 + y 1 = c 1 ∨ z 1 + y 1 = c 2 := by
    have hv : ∃ k, z 1 + y 1 = c k := h.rep 0 3 (by decide) 1 (by rfl)
    exact two_labels hv (h.miss 0 1) (h.miss 3 1) 1 2 (by decide)
  have r12 : z 1 + y 2 = c 0 ∨ z 1 + y 2 = c 3 := by
    have hv : ∃ k, z 1 + y 2 = c k := h.rep 1 2 (by decide) 1 (by rfl)
    exact two_labels hv (h.miss 1 1) (h.miss 2 1) 0 3 (by decide)
  have r22 : z 2 + y 2 = c 1 ∨ z 2 + y 2 = c 2 := by
    have hv : ∃ k, z 2 + y 2 = c k := h.rep 0 3 (by decide) 2 (by rfl)
    exact two_labels hv (h.miss 0 2) (h.miss 3 2) 1 2 (by decide)
  have r34 : z 3 + y 4 = c 0 ∨ z 3 + y 4 = c 2 := by
    have hv : ∃ k, z 3 + y 4 = c k := h.rep 1 3 (by decide) 3 (by rfl)
    exact two_labels hv (h.miss 1 3) (h.miss 3 3) 0 2 (by decide)
  have d02 : z 0 + y 0 = c 0 ∨ z 1 + y 2 = c 0 ∨ z 2 + y 3 = c 0 ∨ z 3 + y 1 = c 0 ∨ z 4 + y 4 = c 0 :=
    hit5 (f:=fun l => z l + y (P2 2 l)) ((h.inc 2 0).mpr (by decide))
  have d03 : z 0 + y 3 = c 0 ∨ z 1 + y 1 = c 0 ∨ z 2 + y 2 = c 0 ∨ z 3 + y 4 = c 0 ∨ z 4 + y 0 = c 0 :=
    hit5 (f:=fun l => z l + y (P2 3 l)) ((h.inc 3 0).mpr (by decide))
  have d12 : z 0 + y 0 = c 1 ∨ z 1 + y 2 = c 1 ∨ z 2 + y 3 = c 1 ∨ z 3 + y 1 = c 1 ∨ z 4 + y 4 = c 1 :=
    hit5 (f:=fun l => z l + y (P2 2 l)) ((h.inc 2 1).mpr (by decide))
  have d20 : z 0 + y 0 = c 2 ∨ z 1 + y 1 = c 2 ∨ z 2 + y 2 = c 2 ∨ z 3 + y 3 = c 2 ∨ z 4 + y 4 = c 2 :=
    hit5 (f:=fun l => z l + y (P2 0 l)) ((h.inc 0 2).mpr (by decide))
  have d21 : z 0 + y 0 = c 2 ∨ z 1 + y 2 = c 2 ∨ z 2 + y 1 = c 2 ∨ z 3 + y 4 = c 2 ∨ z 4 + y 3 = c 2 :=
    hit5 (f:=fun l => z l + y (P2 1 l)) ((h.inc 1 2).mpr (by decide))
  rcases r11 with f0 | f0
  · rcases d12 with f1 | f1 | f1 | f1 | f1
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 + f0 - f1)
    · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u4 + u5 + f0 - f1)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 2*u4 - w0 + 2*w1 + 2*f0 - 2*f1)
    · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 3)) (by linear_combination f0 - f1)
    · rcases r12 with f2 | f2
      · rcases d03 with f3 | f3 | f3 | f3 | f3
        · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u4 + u5 + f0 - f1 - f2 + f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u4 + u5 - f2 + f3)
        · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination w0 - 2*w1 - 2*f2 + 2*f3)
        · rcases d20 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hc.ne (by decide : (2 : H) ≠ 3)) (by linear_combination r00 - f4)
          · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination -f0 + f4)
          · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination w0 - w1 - w2 + w3 - f1 - f2 + f3 + f4)
          · rcases d21 with f5 | f5 | f5 | f5 | f5
            · exfalso; exact (h.hy.ne (by decide : (2 : I) ≠ 4)) (by linear_combination u4 - (1/2)*u5 - (1/2)*w0 + w2 - w3 - f0 + f1 + (3/2)*f2 - (3/2)*f3 + (1/2)*f4 - (1/2)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - f2 + f3 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - (2/3)*u4 + (2/3)*u5 + (1/3)*w0 - (1/3)*w1 - (1/3)*w2 + (1/3)*w3 + (1/3)*f0 - (1/3)*f1 - (2/3)*f2 + (2/3)*f3 - (1/3)*f4 + (1/3)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - f4 + f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u4 + u5 + f0 - f1 - f2 + f3 - f4 + f5)
          · exfalso; exact (h.hc.ne (by decide : (1 : H) ≠ 2)) (by linear_combination -f1 + f4)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 2*u4 - 2*u5 - 2*f0 + 2*f1 + 2*f2 - 2*f3)
      · rcases r22 with f3 | f3
        · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 - w0 + w1 + w2 - w3 - r00 + f1 + f2 - f3)
        · rcases d21 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 4)) (by linear_combination u0 - u3 + u5 - w0 + 2*w1 - r00 + f2 - 2*f3 + 2*f4)
          · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 4)) (by linear_combination u0 - u3 + u5 - w0 + 2*w1 + r00 - f2 - 2*f3 + 2*f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u4 + u5 - f3 + f4)
          · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 3)) (by linear_combination u0 - u2 - (1/2)*u4 + u5 + (1/2)*w1 - (1/2)*w2 + (1/2)*w3 + (1/2)*r00 + (1/2)*f0 - (1/2)*f1 - (1/2)*f2 - (1/2)*f3 + (1/2)*f4)
          · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 4)) (by linear_combination u0 - u3 - 2*u4 + 3*u5 - w0 + 2*w1 + r00 + 2*f0 - 2*f1 - f2 - 2*f3 + 2*f4)
  · rcases r34 with f1 | f1
    · rcases d02 with f2 | f2 | f2 | f2 | f2
      · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 + f1 - f2)
      · rcases r22 with f3 | f3
        · rcases d21 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 + f0 - f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u4 + u5 + f0 - f4)
          · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination w0 - 2*w1 - 2*f0 + 2*f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u4 + u5 + f0 + f1 - f2 - f4)
          · refine ⟨x 0-x 4,-w 0+w 4,x 0,y 0,z 0,w 0,.inr ⟨?_,?_,?_,?_,?_⟩⟩
            · funext i
              fin_cases i
              · change x 0 = x 0
                ring
              · change x 1 = x 0-12*(x 0-x 4)+2*(-w 0+w 4)
                linear_combination u0 - 12*u3 - 4*u4 + 6*u5 + 2*w0 - 6*w2 + 4*w3 + 4*f0 + 6*f1 - 6*f2 - 4*f4
              · change x 2 = x 0-6*(x 0-x 4)+(-w 0+w 4)
                linear_combination u1 - 6*u3 - 2*u4 + 3*u5 + w0 - 3*w2 + 2*w3 + 2*f0 + 3*f1 - 3*f2 - 2*f4
              · change x 3 = x 0-7*(x 0-x 4)+(-w 0+w 4)
                linear_combination u2 - 7*u3 - 2*u4 + 3*u5 + w0 - 3*w2 + 2*w3 + 2*f0 + 3*f1 - 3*f2 - 2*f4
              · change x 4 = x 0-(x 0-x 4)
                ring
            · funext i
              fin_cases i
              · change y 0 = y 0
                ring
              · change y 1 = y 0+12*(x 0-x 4)-2*(-w 0+w 4)
                linear_combination 12*u3 + 5*u4 - 6*u5 - 2*w0 + 6*w2 - 4*w3 - 4*f0 - 6*f1 + 6*f2 + 4*f4
              · change y 2 = y 0+11*(x 0-x 4)-2*(-w 0+w 4)
                linear_combination 11*u3 + 4*u4 - 5*u5 - 2*w0 + 6*w2 - 4*w3 - 4*f0 - 6*f1 + 6*f2 + 4*f4
              · change y 3 = y 0+6*(x 0-x 4)-(-w 0+w 4)
                linear_combination 6*u3 + 2*u4 - 3*u5 - w0 + 3*w2 - 2*w3 - 2*f0 - 3*f1 + 3*f2 + 2*f4
              · change y 4 = y 0+7*(x 0-x 4)-(-w 0+w 4)
                linear_combination 7*u3 + 2*u4 - 3*u5 - w0 + 3*w2 - 2*w3 - 2*f0 - 3*f1 + 3*f2 + 2*f4
            · funext i
              fin_cases i
              · change z 0 = z 0
                ring
              · change z 1 = z 0-4*(x 0-x 4)
                linear_combination -4*u3 - 2*u4 + 2*u5 + w0 - 2*w2 + 2*w3 + 2*f0 + 2*f1 - 2*f2 - 2*f4
              · change z 2 = z 0-2*(x 0-x 4)
                linear_combination -2*u3 - u4 + u5 + w1 - w2 + w3 + f0 + f1 - f2 - f4
              · change z 3 = z 0-(-w 0+w 4)
                linear_combination w2
              · change z 4 = z 0+2*(x 0-x 4)-(-w 0+w 4)
                linear_combination 2*u3 + u4 - u5 + w2 - f0 - f1 + f2 + f4
            · funext i
              fin_cases i
              · change w 0 = w 0
                ring
              · change w 1 = w 0+4*(x 0-x 4)
                linear_combination 4*u3 + 2*u4 - 2*u5 + 2*w2 - 2*w3 + w4 - 2*f0 - 2*f1 + 2*f2 + 2*f4
              · change w 2 = w 0+6*(x 0-x 4)-(-w 0+w 4)
                linear_combination 6*u3 + 3*u4 - 3*u5 + 3*w2 - 3*w3 + w5 - 3*f0 - 3*f1 + 3*f2 + 3*f4
              · change w 3 = w 0+2*(x 0-x 4)
                linear_combination 2*u3 + u4 - u5 + w2 - w3 - f0 - f1 + f2 + f4
              · change w 4 = w 0+(-w 0+w 4)
                ring
            · funext i
              fin_cases i
              · change c 0 = z 0+y 0+7*(x 0-x 4)-2*(-w 0+w 4)
                linear_combination 7*u3 + 2*u4 - 3*u5 - w0 + 4*w2 - 2*w3 - 2*f0 - 4*f1 + 3*f2 + 2*f4
              · change c 1 = z 0+y 0+9*(x 0-x 4)-2*(-w 0+w 4)
                linear_combination 9*u3 + 3*u4 - 4*u5 - 2*w0 + w1 + 5*w2 - 3*w3 - 3*f0 - 5*f1 + 5*f2 - f3 + 3*f4
              · change c 2 = z 0+y 0+8*(x 0-x 4)-2*(-w 0+w 4)
                linear_combination 8*u3 + 3*u4 - 4*u5 - w0 + 4*w2 - 2*w3 - 3*f0 - 4*f1 + 4*f2 + 2*f4
              · change c 3 = z 0+y 0
                linear_combination -r00
        · exfalso; exact (show z 4 + y 4 ≠ c 2 from h.miss 2 4) (by linear_combination w0 - w1 - w2 + w3 + f1 - f2 + f3)
      · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 + w1 - w2 + w3 + f1 - f2)
      · exfalso; exact (h.hx.ne (by decide : (1 : I) ≠ 3)) (by linear_combination u0 - u2 + u4 + f1 - f2)
      · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -w0 + 2*w2 - 2*w3 - 2*f1 + 2*f2)
    · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 3)) (by linear_combination u0 - u2 + u4 - f0 + f1)

end Tied31

namespace Tied31
set_option maxHeartbeats 8000000 in
lemma classify3 (x y z w : I → ℚ) (c : H → ℚ) (h : Palette P3 x y z w c)
    (u : body3 x y) (v : body3 z w) : Model x y z w c := by
  obtain ⟨u0,u1,u2,u3,u4,u5,u6⟩ := u
  obtain ⟨w0,w1,w2,w3,w4,w5,w6⟩ := v
  have r00 : z 0 + y 0 = c 2 ∨ z 0 + y 0 = c 3 := by
    have hv : ∃ k, z 0 + y 0 = c k := h.rep 0 1 (by decide) 0 (by rfl)
    exact two_labels hv (h.miss 0 0) (h.miss 1 0) 2 3 (by decide)
  have r12 : z 1 + y 2 = c 0 ∨ z 1 + y 2 = c 3 := by
    have hv : ∃ k, z 1 + y 2 = c k := h.rep 1 2 (by decide) 1 (by rfl)
    exact two_labels hv (h.miss 1 1) (h.miss 2 1) 0 3 (by decide)
  have r23 : z 2 + y 3 = c 0 ∨ z 2 + y 3 = c 3 := by
    have hv : ∃ k, z 2 + y 3 = c k := h.rep 1 2 (by decide) 2 (by rfl)
    exact two_labels hv (h.miss 1 2) (h.miss 2 2) 0 3 (by decide)
  have r34 : z 3 + y 4 = c 0 ∨ z 3 + y 4 = c 1 := by
    have hv : ∃ k, z 3 + y 4 = c k := h.rep 2 3 (by decide) 3 (by rfl)
    exact two_labels hv (h.miss 2 3) (h.miss 3 3) 0 1 (by decide)
  have r44 : z 4 + y 4 = c 2 ∨ z 4 + y 4 = c 3 := by
    have hv : ∃ k, z 4 + y 4 = c k := h.rep 0 1 (by decide) 4 (by rfl)
    exact two_labels hv (h.miss 0 4) (h.miss 1 4) 2 3 (by decide)
  have d03 : z 0 + y 1 = c 0 ∨ z 1 + y 3 = c 0 ∨ z 2 + y 0 = c 0 ∨ z 3 + y 4 = c 0 ∨ z 4 + y 2 = c 0 :=
    hit5 (f:=fun l => z l + y (P3 3 l)) ((h.inc 3 0).mpr (by decide))
  have d23 : z 0 + y 1 = c 2 ∨ z 1 + y 3 = c 2 ∨ z 2 + y 0 = c 2 ∨ z 3 + y 4 = c 2 ∨ z 4 + y 2 = c 2 :=
    hit5 (f:=fun l => z l + y (P3 3 l)) ((h.inc 3 2).mpr (by decide))
  have d32 : z 0 + y 1 = c 3 ∨ z 1 + y 2 = c 3 ∨ z 2 + y 3 = c 3 ∨ z 3 + y 4 = c 3 ∨ z 4 + y 0 = c 3 :=
    hit5 (f:=fun l => z l + y (P3 2 l)) ((h.inc 2 3).mpr (by decide))
  rcases r00 with f0 | f0
  · rcases d23 with f1 | f1 | f1 | f1 | f1
    · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 - f0 + f1)
    · rcases r44 with f2 | f2
      · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (3/10)*u6 + (3/10)*w0 - (9/10)*w3 - (3/5)*f0 - (3/10)*f1 + (9/10)*f2)
      · rcases d32 with f3 | f3 | f3 | f3 | f3
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 9*u4 + 3*u6 + 3*w0 - 9*w3 + 3*f0 - 3*f1 + 9*f2 - 9*f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (9/13)*u5 - (6/13)*u6 + (3/13)*w0 - (9/13)*w3 - (6/13)*f0 + (6/13)*f1 + (9/13)*f2 - (9/13)*f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (3/4)*u6 - (3/8)*w0 + (9/8)*w1 - (9/8)*w3 - (3/8)*f0 + (3/8)*f1 + (9/8)*f2 - (9/8)*f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u6 - (3/2)*w0 + (3/2)*w2 - (3/2)*w3 - (3/2)*f0 + (3/2)*f1 + (3/2)*f2 - (3/2)*f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (3/4)*f2 - (3/4)*f3)
    · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -w0 + (3/2)*w1 + (3/2)*f0 - (3/2)*f1)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + w0 - (3/4)*w2 - (3/4)*f0 + (3/4)*f1)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 3*u5 + w0 - 3*w3 - 3*f0 + 3*f1)
  · rcases r23 with f1 | f1
    · rcases r34 with f2 | f2
      · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (3/2)*u6 + w0 + (3/2)*w1 - (3/2)*w2 - (3/2)*f1 + (3/2)*f2)
      · rcases d03 with f3 | f3 | f3 | f3 | f3
        · rcases r12 with f4 | f4
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 3*u4 + 6*u5 - 9*u6 + 6*w0 - 9*w1 + 9*f1 - 3*f3 - 6*f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (9/5)*u4 - (6/5)*u5 + (9/5)*u6 - (6/5)*w0 + (9/5)*w1 - (6/5)*f0 - (9/5)*f1 + (9/5)*f3 + (6/5)*f4)
        · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 1)) (by linear_combination 2*w0 - 3*w1 + 3*f1 - 3*f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u6 + (3/2)*f1 - (3/2)*f3)
        · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (3/2)*u6 + w0 + (3/2)*w1 - (3/2)*w2 - (3/2)*f1 + (3/2)*f3)
        · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 3*u5 - 3*u6 + w0 - 3*w1 + 3*w3 + 3*f1 - 3*f3)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u6 + w0 - (3/2)*w1 - (3/2)*f0 + (3/2)*f1)

end Tied31

namespace Tied31
set_option maxHeartbeats 8000000 in
lemma classify4 (x y z w : I → ℚ) (c : H → ℚ) (h : Palette P4 x y z w c)
    (u : body4 x y) (v : body5 z w) : Model x y z w c := by
  obtain ⟨u0,u1,u2,u3,u4,u5,u6⟩ := u
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := v
  have r00 : z 0 + y 0 = c 2 ∨ z 0 + y 0 = c 3 := by
    have hv : ∃ k, z 0 + y 0 = c k := h.rep 0 1 (by decide) 0 (by rfl)
    exact two_labels hv (h.miss 0 0) (h.miss 1 0) 2 3 (by decide)
  have r01 : z 0 + y 1 = c 0 ∨ z 0 + y 1 = c 1 := by
    have hv : ∃ k, z 0 + y 1 = c k := h.rep 2 3 (by decide) 0 (by rfl)
    exact two_labels hv (h.miss 2 0) (h.miss 3 0) 0 1 (by decide)
  have r12 : z 1 + y 2 = c 0 ∨ z 1 + y 2 = c 3 := by
    have hv : ∃ k, z 1 + y 2 = c k := h.rep 1 2 (by decide) 1 (by rfl)
    exact two_labels hv (h.miss 1 1) (h.miss 2 1) 0 3 (by decide)
  have r23 : z 2 + y 3 = c 0 ∨ z 2 + y 3 = c 3 := by
    have hv : ∃ k, z 2 + y 3 = c k := h.rep 1 2 (by decide) 2 (by rfl)
    exact two_labels hv (h.miss 1 2) (h.miss 2 2) 0 3 (by decide)
  have r34 : z 3 + y 4 = c 0 ∨ z 3 + y 4 = c 1 := by
    have hv : ∃ k, z 3 + y 4 = c k := h.rep 2 3 (by decide) 3 (by rfl)
    exact two_labels hv (h.miss 2 3) (h.miss 3 3) 0 1 (by decide)
  have d01 : z 0 + y 0 = c 0 ∨ z 1 + y 2 = c 0 ∨ z 2 + y 3 = c 0 ∨ z 3 + y 1 = c 0 ∨ z 4 + y 4 = c 0 :=
    hit5 (f:=fun l => z l + y (P4 1 l)) ((h.inc 1 0).mpr (by decide))
  have d03 : z 0 + y 1 = c 0 ∨ z 1 + y 3 = c 0 ∨ z 2 + y 0 = c 0 ∨ z 3 + y 4 = c 0 ∨ z 4 + y 2 = c 0 :=
    hit5 (f:=fun l => z l + y (P4 3 l)) ((h.inc 3 0).mpr (by decide))
  have d10 : z 0 + y 0 = c 1 ∨ z 1 + y 1 = c 1 ∨ z 2 + y 2 = c 1 ∨ z 3 + y 3 = c 1 ∨ z 4 + y 4 = c 1 :=
    hit5 (f:=fun l => z l + y (P4 0 l)) ((h.inc 0 1).mpr (by decide))
  have d23 : z 0 + y 1 = c 2 ∨ z 1 + y 3 = c 2 ∨ z 2 + y 0 = c 2 ∨ z 3 + y 4 = c 2 ∨ z 4 + y 2 = c 2 :=
    hit5 (f:=fun l => z l + y (P4 3 l)) ((h.inc 3 2).mpr (by decide))
  have d30 : z 0 + y 0 = c 3 ∨ z 1 + y 1 = c 3 ∨ z 2 + y 2 = c 3 ∨ z 3 + y 3 = c 3 ∨ z 4 + y 4 = c 3 :=
    hit5 (f:=fun l => z l + y (P4 0 l)) ((h.inc 0 3).mpr (by decide))
  rcases r00 with f0 | f0
  · rcases d23 with f1 | f1 | f1 | f1 | f1
    · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 - f0 + f1)
    · rcases r01 with f2 | f2
      · rcases r12 with f3 | f3
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/4)*u4 + (3/4)*u5 - (3/4)*u6 - (3/4)*f0 + (3/4)*f1 + (3/4)*f2 - (3/4)*f3)
        · rcases d01 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 + f2 - f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/4)*u4 + (3/4)*u5 - (3/4)*u6 - (3/4)*f0 + (3/4)*f1 + (3/4)*f2 - (3/4)*f4)
          · exfalso; exact (show z 3 + y 4 ≠ c 3 from h.miss 3 3) (by linear_combination -u4 - u5 - 2*w0 + w1 + w2 - f0 + f1 + f2 + f3 - f4)
          · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 3)) (by linear_combination f2 - f4)
          · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 + u4 - f2 + f4)
      · rcases r12 with f3 | f3
        · rcases d03 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/4)*u4 + (3/4)*u5 - (3/4)*u6 - (3/4)*f0 + (3/4)*f1 - (3/4)*f3 + (3/4)*f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 3*u5 - 3*u6 - 3*f3 + 3*f4)
          · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -2*u5 + u6 - w0 + 2*w1 - w3 + f0 - f1 + 2*f3 - 2*f4)
          · exfalso; exact (show z 2 + y 3 ≠ c 1 from h.miss 1 2) (by linear_combination -u4 - u5 - 2*w0 + w1 + w2 - f0 + f1 + f2 + f3 - f4)
          · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination (1/2)*w0 - w1 + (1/2)*w3 + (1/2)*f3 - (1/2)*f4)
        · rcases d30 with f4 | f4 | f4 | f4 | f4
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 3*u5 - 3*u6 - 3*f0 + 3*f1 - 3*f3 + 3*f4)
          · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u4 + (3/2)*u5 - (3/2)*f3 + (3/2)*f4)
          · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination f3 - f4)
          · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 4)) (by linear_combination 2*u5 - u6 + 3*w0 - 2*w2 - w3 + f0 - f1 - 2*f3 + 2*f4)
          · rcases d10 with f5 | f5 | f5 | f5 | f5
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - u4 + f2 - f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u6 - (3/2)*f0 + (3/2)*f1 + (3/2)*f2 - (3/2)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (6/11)*u4 + (9/11)*u5 - (6/11)*u6 - (3/11)*w0 + (6/11)*w1 - (3/11)*w3 - (6/11)*f0 + (6/11)*f1 + (6/11)*f2 - (3/11)*f3 + (3/11)*f4 - (6/11)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 2*u4 - u5 - 3*w0 + 2*w2 + w3 - 2*f0 + 2*f1 + 2*f2 + f3 - f4 - 2*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/4)*u4 + (3/4)*u5 - (3/4)*u6 - (3/4)*f0 + (3/4)*f1 + (3/4)*f2 - (3/4)*f3 + (3/4)*f4 - (3/4)*f5)
    · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 2)) (by linear_combination f0 - f1)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 3)) (by linear_combination -u2 - f0 + f1)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u3 - u5 - f0 + f1)
  · rcases r23 with f1 | f1
    · rcases r34 with f2 | f2
      · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 - (1/2)*u6 - w0 + (1/2)*w1 + (1/2)*w2 + (1/2)*f1 - (1/2)*f2)
      · rcases d03 with f3 | f3 | f3 | f3 | f3
        · rcases r12 with f4 | f4
          · exfalso; exact (h.hz.ne (by decide : (0 : I) ≠ 4)) (by linear_combination -u4 - u5 + 2*u6 - w0 + 2*w1 - w3 - 2*f1 + f3 + f4)
          · rcases d10 with f5 | f5 | f5 | f5 | f5
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + 3*u4 + 6*u5 - 3*u6 + 6*w0 - 3*w1 - 3*w2 + 6*f0 + 3*f1 + 3*f2 - 3*f3 - 6*f4 - 3*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 6*u4 - 3*u5 + 3*u6 - 6*w0 + 3*w1 + 3*w2 - 3*f0 - 3*f1 - 3*f2 + 3*f3 + 3*f4 + 3*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - 6*u4 - 9*u5 + 6*u6 - 6*w0 + 3*w1 + 3*w2 - 6*f0 - 6*f1 - 3*f2 + 6*f3 + 6*f4 + 3*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 + (3/2)*u6 + (3/2)*f2 - (3/2)*f5)
            · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u4 - (3/2)*u5 + (3/2)*u6 - (3/2)*w0 + (3/2)*w1 + (1/2)*w2 - (1/2)*w3 - (3/2)*f0 - (3/2)*f1 - (1/2)*f2 + (3/2)*f3 + (3/2)*f4 + (1/2)*f5)
        · exfalso; exact (h.hz.ne (by decide : (1 : I) ≠ 2)) (by linear_combination -f1 + f3)
        · exfalso; exact (h.hx.ne (by decide : (0 : I) ≠ 1)) (by linear_combination -u0 - (3/2)*u6 + (3/2)*f1 - (3/2)*f3)
        · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 - (1/2)*u6 - w0 + (1/2)*w1 + (1/2)*w2 + (1/2)*f1 - (1/2)*f3)
        · exfalso; exact (h.hd.ne (by decide : (1 : I) ≠ 2)) (by linear_combination u0 - u1 - u5 + u6 - w0 + 2*w1 - w3 - f1 + f3)
    · exfalso; exact (h.hd.ne (by decide : (0 : I) ≠ 2)) (by linear_combination -u1 - u6 - f0 + f1)

end Tied31


/- The two coordinate systems use separate linear certificates. In particular the tie is never assumed for z+w. -/
namespace Tied31

def S0 : Maps := ![![0,1,2,3,4],![0,1,4,2,3],![0,4,3,2,1],![3,0,2,4,1]]

set_option maxHeartbeats 2000000 in
lemma recover0 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P0 h i) = x (S0 h i) + y (S0 h i)) :
    body0 x y := by
  have r12 : x 2 + y 3 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 2 + y 2 := E 1 3
  have r14 : x 4 + y 2 = x 3 + y 3 := E 1 4
  have r21 : x 1 + y 2 = x 4 + y 4 := E 2 1
  have r22 : x 2 + y 1 = x 3 + y 3 := E 2 2
  have r23 : x 3 + y 4 = x 2 + y 2 := E 2 3
  have r24 : x 4 + y 3 = x 1 + y 1 := E 2 4
  have r30 : x 0 + y 4 = x 3 + y 3 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 0 = x 4 + y 4 := E 3 3
  have r34 : x 4 + y 3 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination r12 - r13 - r21 - 2*r22 + r30 + 2*r31
  · linear_combination r12 - r13 - r21 - r22 + r31
  · linear_combination -r30
  · linear_combination -r13 - r21 - r22 + r31
  · linear_combination -r12 + r13 + r21 + 2*r22 - r30 - r31
  · linear_combination -r12 + r21 + r22 - r30 - r31

lemma end0 : ¬ Fits (reps3[0]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P0 S0) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P0 S0 (by decide) (by decide) hf
  exact miss (classify0 x y z w c h (recover0 x y e) (recover0 z w f))

def S1 : Maps := ![![0,1,2,3,4],![0,1,4,2,3],![0,4,3,2,1],![3,1,2,4,0]]

set_option maxHeartbeats 2000000 in
lemma recover1 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P0 h i) = x (S1 h i) + y (S1 h i)) :
    body0 x y := by
  have r12 : x 2 + y 3 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 2 + y 2 := E 1 3
  have r14 : x 4 + y 2 = x 3 + y 3 := E 1 4
  have r21 : x 1 + y 2 = x 4 + y 4 := E 2 1
  have r22 : x 2 + y 1 = x 3 + y 3 := E 2 2
  have r23 : x 3 + y 4 = x 2 + y 2 := E 2 3
  have r24 : x 4 + y 3 = x 1 + y 1 := E 2 4
  have r30 : x 0 + y 4 = x 3 + y 3 := E 3 0
  have r33 : x 3 + y 0 = x 4 + y 4 := E 3 3
  have r34 : x 4 + y 3 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination r12 + r13 + r21 - r30 - 2*r33
  · linear_combination r12 - r30 - r33
  · linear_combination -r30
  · linear_combination -r30 - r33
  · linear_combination -r12 + r22 + r33
  · linear_combination -r12 - r13 + r33

lemma end1 : ¬ Fits (reps3[1]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P0 S1) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P0 S1 (by decide) (by decide) hf
  exact miss (classify0 x y z w c h (recover1 x y e) (recover1 z w f))

def S2 : Maps := ![![0,1,2,3,4],![0,1,4,2,3],![1,4,3,2,0],![3,0,2,4,1]]

set_option maxHeartbeats 2000000 in
lemma recover2 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P0 h i) = x (S2 h i) + y (S2 h i)) :
    body0 x y := by
  have r12 : x 2 + y 3 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 2 + y 2 := E 1 3
  have r14 : x 4 + y 2 = x 3 + y 3 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 4 + y 4 := E 2 1
  have r22 : x 2 + y 1 = x 3 + y 3 := E 2 2
  have r23 : x 3 + y 4 = x 2 + y 2 := E 2 3
  have r24 : x 4 + y 3 = x 0 + y 0 := E 2 4
  have r30 : x 0 + y 4 = x 3 + y 3 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 0 = x 4 + y 4 := E 3 3
  have r34 : x 4 + y 3 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination r12 - r13 - 2*r20 - r21 - 2*r22 + r30
  · linear_combination r12 - r13 - r20 - r21 - r22
  · linear_combination -r30
  · linear_combination -r13 - r20 - r21 - r22
  · linear_combination -r12 + r13 + r20 + r21 + 2*r22 - r30
  · linear_combination -r12 + r20 + r21 + r22 - r30

lemma end2 : ¬ Fits (reps3[2]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P0 S2) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P0 S2 (by decide) (by decide) hf
  exact miss (classify0 x y z w c h (recover2 x y e) (recover2 z w f))

def S3 : Maps := ![![0,1,2,3,4],![1,0,4,2,3],![0,4,3,2,1],![3,0,2,4,1]]

set_option maxHeartbeats 2000000 in
lemma recover3 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P0 h i) = x (S3 h i) + y (S3 h i)) :
    body0 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 1 = x 0 + y 0 := E 1 1
  have r12 : x 2 + y 3 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 2 + y 2 := E 1 3
  have r14 : x 4 + y 2 = x 3 + y 3 := E 1 4
  have r21 : x 1 + y 2 = x 4 + y 4 := E 2 1
  have r22 : x 2 + y 1 = x 3 + y 3 := E 2 2
  have r23 : x 3 + y 4 = x 2 + y 2 := E 2 3
  have r24 : x 4 + y 3 = x 1 + y 1 := E 2 4
  have r30 : x 0 + y 4 = x 3 + y 3 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 0 = x 4 + y 4 := E 3 3
  have r34 : x 4 + y 3 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -2*r10 + r12 - r13 - r21 - 2*r22 + r30
  · linear_combination -r10 + r12 - r13 - r21 - r22
  · linear_combination -r30
  · linear_combination -r10 - r13 - r21 - r22
  · linear_combination r10 - r12 + r13 + r21 + 2*r22 - r30
  · linear_combination r10 - r12 + r21 + r22 - r30

lemma end3 : ¬ Fits (reps3[3]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P0 S3) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P0 S3 (by decide) (by decide) hf
  exact miss (classify0 x y z w c h (recover3 x y e) (recover3 z w f))

def S4 : Maps := ![![0,1,2,3,4],![1,0,4,2,3],![0,4,3,2,1],![3,1,2,4,0]]

set_option maxHeartbeats 2000000 in
lemma recover4 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P0 h i) = x (S4 h i) + y (S4 h i)) :
    body0 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 1 = x 0 + y 0 := E 1 1
  have r12 : x 2 + y 3 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 2 + y 2 := E 1 3
  have r14 : x 4 + y 2 = x 3 + y 3 := E 1 4
  have r21 : x 1 + y 2 = x 4 + y 4 := E 2 1
  have r22 : x 2 + y 1 = x 3 + y 3 := E 2 2
  have r23 : x 3 + y 4 = x 2 + y 2 := E 2 3
  have r24 : x 4 + y 3 = x 1 + y 1 := E 2 4
  have r30 : x 0 + y 4 = x 3 + y 3 := E 3 0
  have r33 : x 3 + y 0 = x 4 + y 4 := E 3 3
  have r34 : x 4 + y 3 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -2*r10 + r12 - r13 - r21 - 2*r22 + r30
  · linear_combination -r10 + r12 - r13 - r21 - r22
  · linear_combination -r30
  · linear_combination -r10 - r13 - r21 - r22
  · linear_combination r10 - r12 + r13 + r21 + 2*r22 - r30
  · linear_combination r10 - r12 + r21 + r22 - r30

lemma end4 : ¬ Fits (reps3[4]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P0 S4) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P0 S4 (by decide) (by decide) hf
  exact miss (classify0 x y z w c h (recover4 x y e) (recover4 z w f))

end Tied31

namespace Tied31

def S5 : Maps := ![![0,1,2,3,4],![1,0,4,2,3],![1,4,3,2,0],![3,1,2,4,0]]

set_option maxHeartbeats 2000000 in
lemma recover5 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P0 h i) = x (S5 h i) + y (S5 h i)) :
    body0 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 1 = x 0 + y 0 := E 1 1
  have r12 : x 2 + y 3 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 2 + y 2 := E 1 3
  have r14 : x 4 + y 2 = x 3 + y 3 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 4 + y 4 := E 2 1
  have r22 : x 2 + y 1 = x 3 + y 3 := E 2 2
  have r23 : x 3 + y 4 = x 2 + y 2 := E 2 3
  have r24 : x 4 + y 3 = x 0 + y 0 := E 2 4
  have r30 : x 0 + y 4 = x 3 + y 3 := E 3 0
  have r33 : x 3 + y 0 = x 4 + y 4 := E 3 3
  have r34 : x 4 + y 3 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -2*r10 + r12 - r13 - r21 - 2*r22 + r30
  · linear_combination -r10 + r12 - r13 - r21 - r22
  · linear_combination -r30
  · linear_combination -r10 - r13 - r21 - r22
  · linear_combination r10 - r12 + r13 + r21 + 2*r22 - r30
  · linear_combination r10 - r12 + r21 + r22 - r30

lemma end5 : ¬ Fits (reps3[5]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P0 S5) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P0 S5 (by decide) (by decide) hf
  exact miss (classify0 x y z w c h (recover5 x y e) (recover5 z w f))

def S6 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![0,3,1,2,4],![4,0,3,1,2]]

set_option maxHeartbeats 2000000 in
lemma recover6 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S6 h i) + y (S6 h i)) :
    body1 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 - (1/2)*r12 + (1/2)*r13 + (1/2)*r22 + (1/2)*r30 + (3/2)*r31
  · linear_combination (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30 + (1/2)*r31
  · linear_combination r13 + r31
  · linear_combination -r30
  · linear_combination -(1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30 - (1/2)*r31
  · linear_combination -(1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30 + (1/2)*r31

lemma end6 : ¬ Fits (reps3[6]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S6) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S6 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover6 x y e) (recover6 z w f))

def S7 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![0,3,1,2,4],![4,1,3,0,2]]

set_option maxHeartbeats 2000000 in
lemma recover7 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S7 h i) + y (S7 h i)) :
    body1 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination 2*r11 + r12 + (1/2)*r13 + (1/2)*r22 - r30 - (3/2)*r32
  · linear_combination r11 + r12 + (1/2)*r13 + (1/2)*r22 - r30 - (1/2)*r32
  · linear_combination r11 + r12 + r13 - r30 - r32
  · linear_combination -r30
  · linear_combination -r11 - (1/2)*r13 - (1/2)*r22 + (1/2)*r32
  · linear_combination -(1/2)*r13 + (1/2)*r22 - (1/2)*r32

lemma end7 : ¬ Fits (reps3[7]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S7) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S7 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover7 x y e) (recover7 z w f))

def S8 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![0,3,1,2,4],![4,0,2,1,3]]

set_option maxHeartbeats 2000000 in
lemma recover8 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S8 h i) + y (S8 h i)) :
    body2 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r12 + r22 + r30 + 2*r31
  · linear_combination r22 + r31
  · linear_combination r13 + r31
  · linear_combination -r30
  · linear_combination r12 - r22 - r30 - r31
  · linear_combination r11 + r12 + r13 - r22 - r30 - r31

lemma end8 : ¬ Fits (reps3[8]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S8) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S8 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover8 x y e) (recover8 z w f))

def S9 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![0,3,1,2,4],![4,1,2,0,3]]

set_option maxHeartbeats 2000000 in
lemma recover9 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S9 h i) + y (S9 h i)) :
    body2 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r12 - 2*r13 + r22 + r30 + 2*r33
  · linear_combination -r13 + r22 + r33
  · linear_combination r33
  · linear_combination -r30
  · linear_combination r12 + r13 - r22 - r30 - r33
  · linear_combination r11 + r12 + 2*r13 - r22 - r30 - r33

lemma end9 : ¬ Fits (reps3[9]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S9) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S9 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover9 x y e) (recover9 z w f))

end Tied31

namespace Tied31

def S10 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![1,3,0,2,4],![4,0,3,1,2]]

set_option maxHeartbeats 2000000 in
lemma recover10 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S10 h i) + y (S10 h i)) :
    body1 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 - (1/2)*r12 + (1/2)*r13 - r20 + (1/2)*r22 + (1/2)*r30
  · linear_combination (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30
  · linear_combination r13 - r20
  · linear_combination -r30
  · linear_combination -(1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30
  · linear_combination -(1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30

lemma end10 : ¬ Fits (reps3[10]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S10) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S10 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover10 x y e) (recover10 z w f))

def S11 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![1,3,0,2,4],![4,1,3,0,2]]

set_option maxHeartbeats 2000000 in
lemma recover11 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S11 h i) + y (S11 h i)) :
    body1 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 - (1/2)*r12 + (1/2)*r13 - r20 + (1/2)*r22 + (1/2)*r30
  · linear_combination (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30
  · linear_combination r13 - r20
  · linear_combination -r30
  · linear_combination -(1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30
  · linear_combination -(1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30

lemma end11 : ¬ Fits (reps3[11]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S11) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S11 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover11 x y e) (recover11 z w f))

def S12 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![1,3,0,2,4],![4,0,2,1,3]]

set_option maxHeartbeats 2000000 in
lemma recover12 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S12 h i) + y (S12 h i)) :
    body2 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r12 - r20 + r22 + r30
  · linear_combination r22
  · linear_combination r13 - r20
  · linear_combination -r30
  · linear_combination r12 - r22 - r30
  · linear_combination r11 + r12 + r13 - r22 - r30

lemma end12 : ¬ Fits (reps3[12]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S12) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S12 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover12 x y e) (recover12 z w f))

def S13 : Maps := ![![0,1,2,3,4],![0,3,4,1,2],![1,3,0,2,4],![4,1,2,0,3]]

set_option maxHeartbeats 2000000 in
lemma recover13 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S13 h i) + y (S13 h i)) :
    body2 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 1 + y 1 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r12 - r20 + r22 + r30
  · linear_combination r22
  · linear_combination r13 - r20
  · linear_combination -r30
  · linear_combination r12 - r22 - r30
  · linear_combination r11 + r12 + r13 - r22 - r30

lemma end13 : ¬ Fits (reps3[13]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S13) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S13 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover13 x y e) (recover13 z w f))

def S14 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![1,3,0,2,4],![4,1,2,0,3]]

set_option maxHeartbeats 2000000 in
lemma recover14 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S14 h i) + y (S14 h i)) :
    body2 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r10 - r12 + r22 + r30
  · linear_combination r22
  · linear_combination r13
  · linear_combination -r30
  · linear_combination r12 - r22 - r30
  · linear_combination r10 + r11 + r12 + r13 - r22 - r30

lemma end14 : ¬ Fits (reps3[14]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S14) :=
    changes_sound (d := ![4,1,2,0,3]) (j := 3) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S14 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover14 x y e) (recover14 z w f))

end Tied31

namespace Tied31

def S15 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![0,3,1,2,4],![4,1,2,0,3]]

set_option maxHeartbeats 2000000 in
lemma recover15 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S15 h i) + y (S15 h i)) :
    body2 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -2*r10 - r12 + r22 + r30
  · linear_combination -r10 + r22
  · linear_combination r13
  · linear_combination -r30
  · linear_combination r10 + r12 - r22 - r30
  · linear_combination 2*r10 + r11 + r12 + r13 - r22 - r30

lemma end15 : ¬ Fits (reps3[15]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S15) :=
    changes_sound (d := ![4,1,2,0,3]) (j := 3) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S15 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover15 x y e) (recover15 z w f))

def S16 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![1,3,0,2,4],![4,1,3,0,2]]

set_option maxHeartbeats 2000000 in
lemma recover16 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S16 h i) + y (S16 h i)) :
    body1 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -(1/2)*r10 + (1/2)*r11 - (1/2)*r12 + (1/2)*r13 + (1/2)*r22 + (1/2)*r30
  · linear_combination (1/2)*r10 + (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30
  · linear_combination r13
  · linear_combination -r30
  · linear_combination -(1/2)*r10 - (1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30
  · linear_combination -(1/2)*r10 - (1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30

lemma end16 : ¬ Fits (reps3[16]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S16) :=
    changes_sound (d := ![1,0,2,4,3]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S16 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover16 x y e) (recover16 z w f))

def S17 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![0,3,1,2,4],![4,1,3,0,2]]

set_option maxHeartbeats 2000000 in
lemma recover17 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S17 h i) + y (S17 h i)) :
    body1 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r10 + (1/2)*r11 - (1/2)*r12 + (1/2)*r13 + (1/2)*r22 + (1/2)*r30
  · linear_combination (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30
  · linear_combination r13
  · linear_combination -r30
  · linear_combination -(1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30
  · linear_combination -r10 - (1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30

lemma end17 : ¬ Fits (reps3[17]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S17) :=
    changes_sound (d := ![1,0,2,4,3]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S17 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover17 x y e) (recover17 z w f))

def S18 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![0,3,1,2,4],![4,0,3,1,2]]

set_option maxHeartbeats 2000000 in
lemma recover18 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S18 h i) + y (S18 h i)) :
    body1 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r10 + (1/2)*r11 - (1/2)*r12 + (1/2)*r13 + (1/2)*r22 + (1/2)*r30
  · linear_combination (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30
  · linear_combination r13
  · linear_combination -r30
  · linear_combination -(1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30
  · linear_combination -r10 - (1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30

lemma end18 : ¬ Fits (reps3[18]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S18) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S18 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover18 x y e) (recover18 z w f))

def S19 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![0,3,1,2,4],![4,0,2,1,3]]

set_option maxHeartbeats 2000000 in
lemma recover19 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S19 h i) + y (S19 h i)) :
    body2 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -2*r10 - r12 + r22 + r30
  · linear_combination -r10 + r22
  · linear_combination r13
  · linear_combination -r30
  · linear_combination r10 + r12 - r22 - r30
  · linear_combination 2*r10 + r11 + r12 + r13 - r22 - r30

lemma end19 : ¬ Fits (reps3[19]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S19) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S19 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover19 x y e) (recover19 z w f))

end Tied31

namespace Tied31

def S20 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![1,3,0,2,4],![4,0,3,1,2]]

set_option maxHeartbeats 2000000 in
lemma recover20 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P1 h i) = x (S20 h i) + y (S20 h i)) :
    body1 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 2 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 3 = x 2 + y 2 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -(1/2)*r10 + (1/2)*r11 - (1/2)*r12 + (1/2)*r13 + (1/2)*r22 + (1/2)*r30
  · linear_combination (1/2)*r10 + (1/2)*r11 + (1/2)*r12 + (1/2)*r13 + (1/2)*r22 - (1/2)*r30
  · linear_combination r13
  · linear_combination -r30
  · linear_combination -(1/2)*r10 - (1/2)*r11 + (1/2)*r12 - (1/2)*r13 - (1/2)*r22 - (1/2)*r30
  · linear_combination -(1/2)*r10 - (1/2)*r11 - (1/2)*r12 - (1/2)*r13 + (1/2)*r22 + (1/2)*r30

lemma end20 : ¬ Fits (reps3[20]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P1 S20) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P1 S20 (by decide) (by decide) hf
  exact miss (classify1 x y z w c h (recover20 x y e) (recover20 z w f))

def S21 : Maps := ![![0,1,2,3,4],![1,3,4,0,2],![1,3,0,2,4],![4,0,2,1,3]]

set_option maxHeartbeats 2000000 in
lemma recover21 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P2 h i) = x (S21 h i) + y (S21 h i)) :
    body2 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 1 = x 4 + y 4 := E 1 2
  have r13 : x 3 + y 4 = x 0 + y 0 := E 1 3
  have r14 : x 4 + y 3 = x 2 + y 2 := E 1 4
  have r20 : x 0 + y 0 = x 1 + y 1 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 1 = x 2 + y 2 := E 2 3
  have r30 : x 0 + y 3 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 1 = x 0 + y 0 := E 3 1
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 0 = x 3 + y 3 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -r10 - r12 + r22 + r30
  · linear_combination r22
  · linear_combination r13
  · linear_combination -r30
  · linear_combination r12 - r22 - r30
  · linear_combination r10 + r11 + r12 + r13 - r22 - r30

lemma end21 : ¬ Fits (reps3[21]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P2 S21) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P2 S21 (by decide) (by decide) hf
  exact miss (classify2 x y z w c h (recover21 x y e) (recover21 z w f))

def S22 : Maps := ![![0,1,2,3,4],![0,3,1,2,4],![4,3,0,1,2],![4,2,3,0,1]]

set_option maxHeartbeats 2000000 in
lemma recover22 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S22 h i) + y (S22 h i)) :
    body3 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 1 + y 1 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 4 = x 1 + y 1 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 2 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 - (3/4)*r12 + r22 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination -(1/2)*r12 + r22 + (1/2)*r23 + (1/2)*r32
  · linear_combination -r12 + r22 + r23
  · linear_combination -(1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -(1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination (1/2)*r12 - (1/2)*r23 - (1/2)*r32

lemma end22 : ¬ Fits (reps3[22]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S22) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S22 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover22 x y e) (recover22 z w f))

def S23 : Maps := ![![0,1,2,3,4],![0,3,1,2,4],![4,3,0,1,2],![4,2,3,1,0]]

set_option maxHeartbeats 2000000 in
lemma recover23 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S23 h i) + y (S23 h i)) :
    body3 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 1 + y 1 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 4 = x 1 + y 1 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 2 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 - (3/4)*r12 + r22 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination -(1/2)*r12 + r22 + (1/2)*r23 + (1/2)*r32
  · linear_combination -r12 + r22 + r23
  · linear_combination -(1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -(1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination (1/2)*r12 - (1/2)*r23 - (1/2)*r32

lemma end23 : ¬ Fits (reps3[23]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S23) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S23 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover23 x y e) (recover23 z w f))

def S24 : Maps := ![![0,1,2,3,4],![1,3,0,2,4],![4,3,0,1,2],![4,2,3,0,1]]

set_option maxHeartbeats 2000000 in
lemma recover24 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S24 h i) + y (S24 h i)) :
    body3 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 0 + y 0 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 4 = x 1 + y 1 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 2 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -(3/4)*r10 + (1/2)*r11 + (1/4)*r12 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination -(1/2)*r10 + (1/2)*r12 + (1/2)*r23 + (1/2)*r32
  · linear_combination -r10 + r23
  · linear_combination -(1/4)*r10 - (1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -(1/4)*r10 - (1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination (1/4)*r10 + (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination (1/2)*r10 + (1/2)*r12 - (1/2)*r23 - (1/2)*r32

lemma end24 : ¬ Fits (reps3[24]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S24) :=
    changes_sound (d := ![1,4,0,2,3]) (j := 3) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S24 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover24 x y e) (recover24 z w f))

end Tied31

namespace Tied31

def S25 : Maps := ![![0,1,2,3,4],![0,3,1,2,4],![4,3,1,0,2],![4,2,3,1,0]]

set_option maxHeartbeats 2000000 in
lemma recover25 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S25 h i) + y (S25 h i)) :
    body3 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 1 + y 1 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 4 = x 0 + y 0 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 2 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 + (1/4)*r12 + r23 + (1/2)*r31 + (1/4)*r32 - (1/4)*r33
  · linear_combination (1/2)*r12 + r23 + (1/2)*r32 - (1/2)*r33
  · linear_combination r23
  · linear_combination -(1/2)*r11 - (1/4)*r12 - r20 - (1/2)*r31 - (1/4)*r32 - (3/4)*r33
  · linear_combination -(1/2)*r11 - (1/4)*r12 - (1/2)*r31 - (1/4)*r32 - (3/4)*r33
  · linear_combination (1/2)*r11 + (1/4)*r12 - (1/2)*r31 - (3/4)*r32 - (1/4)*r33
  · linear_combination (1/2)*r12 - (1/2)*r32 - (1/2)*r33

lemma end25 : ¬ Fits (reps3[25]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S25) :=
    changes_sound (d := ![1,4,0,2,3]) (j := 3) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S25 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover25 x y e) (recover25 z w f))

def S26 : Maps := ![![0,1,2,3,4],![0,3,1,2,4],![4,3,1,0,2],![4,2,3,0,1]]

set_option maxHeartbeats 2000000 in
lemma recover26 (x y : I → ℚ) (h : x 0 + y 0 = x 1 + y 1)
    (E : ∀ h i, x i + y (P4 h i) = x (S26 h i) + y (S26 h i)) :
    body4 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 1 + y 1 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 4 = x 0 + y 0 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 2 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -(1/4)*h + (1/2)*r11 + (1/4)*r12 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination -(1/2)*h + (1/2)*r12 + (1/2)*r23 + (1/2)*r32
  · linear_combination r23
  · linear_combination -(3/4)*h - (1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -(3/4)*h - (1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -(1/4)*h + (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination -(1/2)*h + (1/2)*r12 - (1/2)*r23 - (1/2)*r32

set_option maxHeartbeats 2000000 in
lemma fallback (x y : I → ℚ)
    (E : ∀ h i, x i + y (P4 h i) = x (S26 h i) + y (S26 h i)) :
    body5 x y := by
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 1 + y 1 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 4 = x 0 + y 0 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 2 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 + r23 + (1/2)*r31 + (1/2)*r32
  · linear_combination r23 + r32
  · linear_combination r23
  · linear_combination -(1/2)*r11 - r12 - r20 - (1/2)*r31 + (1/2)*r32
  · linear_combination -(1/2)*r11 - r12 - (1/2)*r31 + (1/2)*r32
  · linear_combination (1/2)*r11 - (1/2)*r31 - (1/2)*r32

lemma end26 : ¬ Fits (reps3[26]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P4 S26) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P4 S26 (by decide) (by decide) hf
  exact miss (classify4 x y z w c h (recover26 x y q e) (fallback z w f))

def S27 : Maps := ![![0,1,2,3,4],![1,3,0,2,4],![4,3,0,1,2],![4,2,3,1,0]]

set_option maxHeartbeats 2000000 in
lemma recover27 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S27 h i) + y (S27 h i)) :
    body3 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 0 + y 0 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 0 + y 0 := E 2 2
  have r23 : x 3 + y 4 = x 1 + y 1 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 2 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -(3/4)*r10 + (1/2)*r11 + (1/4)*r12 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination -(1/2)*r10 + (1/2)*r12 + (1/2)*r23 + (1/2)*r32
  · linear_combination -r10 + r23
  · linear_combination -(1/4)*r10 - (1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -(1/4)*r10 - (1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination (1/4)*r10 + (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination (1/2)*r10 + (1/2)*r12 - (1/2)*r23 - (1/2)*r32

lemma end27 : ¬ Fits (reps3[27]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S27) :=
    changes_sound (d := ![1,4,0,2,3]) (j := 3) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S27 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover27 x y e) (recover27 z w f))

def S28 : Maps := ![![0,1,2,3,4],![1,3,0,2,4],![4,3,1,0,2],![4,2,3,0,1]]

set_option maxHeartbeats 2000000 in
lemma recover28 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S28 h i) + y (S28 h i)) :
    body3 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 0 + y 0 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 4 = x 0 + y 0 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 0 + y 0 := E 3 3
  have r34 : x 4 + y 2 = x 1 + y 1 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 + (1/4)*r12 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination (1/2)*r12 + (1/2)*r23 + (1/2)*r32
  · linear_combination r23
  · linear_combination -r10 - (1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -r10 - (1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination (1/2)*r12 - (1/2)*r23 - (1/2)*r32

lemma end28 : ¬ Fits (reps3[28]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S28) :=
    changes_sound (d := ![4,3,1,0,2]) (j := 2) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S28 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover28 x y e) (recover28 z w f))

def S29 : Maps := ![![0,1,2,3,4],![1,3,0,2,4],![4,3,1,0,2],![4,2,3,1,0]]

set_option maxHeartbeats 2000000 in
lemma recover29 (x y : I → ℚ)
    (E : ∀ h i, x i + y (P3 h i) = x (S29 h i) + y (S29 h i)) :
    body3 x y := by
  have r10 : x 0 + y 0 = x 1 + y 1 := E 1 0
  have r11 : x 1 + y 2 = x 3 + y 3 := E 1 1
  have r12 : x 2 + y 3 = x 0 + y 0 := E 1 2
  have r13 : x 3 + y 1 = x 2 + y 2 := E 1 3
  have r20 : x 0 + y 1 = x 4 + y 4 := E 2 0
  have r21 : x 1 + y 2 = x 3 + y 3 := E 2 1
  have r22 : x 2 + y 3 = x 1 + y 1 := E 2 2
  have r23 : x 3 + y 4 = x 0 + y 0 := E 2 3
  have r24 : x 4 + y 0 = x 2 + y 2 := E 2 4
  have r30 : x 0 + y 1 = x 4 + y 4 := E 3 0
  have r31 : x 1 + y 3 = x 2 + y 2 := E 3 1
  have r32 : x 2 + y 0 = x 3 + y 3 := E 3 2
  have r33 : x 3 + y 4 = x 1 + y 1 := E 3 3
  have r34 : x 4 + y 2 = x 0 + y 0 := E 3 4
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination (1/2)*r11 + (1/4)*r12 + (3/4)*r23 + (1/2)*r31 + (1/4)*r32
  · linear_combination (1/2)*r12 + (1/2)*r23 + (1/2)*r32
  · linear_combination r23
  · linear_combination -r10 - (1/2)*r11 - (1/4)*r12 - r20 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination -r10 - (1/2)*r11 - (1/4)*r12 - (3/4)*r23 - (1/2)*r31 - (1/4)*r32
  · linear_combination (1/2)*r11 + (1/4)*r12 - (1/4)*r23 - (1/2)*r31 - (3/4)*r32
  · linear_combination (1/2)*r12 - (1/2)*r23 - (1/2)*r32

lemma end29 : ¬ Fits (reps3[29]?.getD []) := by
  intro ht
  have hf : Fits (matrixBlock P3 S29) :=
    changes_sound (d := ![0,1,2,3,4]) (j := 0) (by decide +kernel) ht
  obtain ⟨x,y,z,w,c,h,q,e,f,miss⟩ := extract P3 S29 (by decide) (by decide) hf
  exact miss (classify3 x y z w c h (recover29 x y e) (recover29 z w f))

end Tied31

namespace Tied31

lemma impossible (h : Fits [anchor]) : False := by
  obtain ⟨g,hg,hf⟩ := map_to_final h
  simp only [reps3,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end0 hf
  · exact end1 hf
  · exact end2 hf
  · exact end3 hf
  · exact end4 hf
  · exact end5 hf
  · exact end6 hf
  · exact end7 hf
  · exact end8 hf
  · exact end9 hf
  · exact end10 hf
  · exact end11 hf
  · exact end12 hf
  · exact end13 hf
  · exact end14 hf
  · exact end15 hf
  · exact end16 hf
  · exact end17 hf
  · exact end18 hf
  · exact end19 hf
  · exact end20 hf
  · exact end21 hf
  · exact end22 hf
  · exact end23 hf
  · exact end24 hf
  · exact end25 hf
  · exact end26 hf
  · exact end27 hf
  · exact end28 hf
  · exact end29 hf

end Tied31

open Tied31

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y z w c p s hi hd hU h0 ex ez inc hp rep
  by_contra hn
  apply impossible (entry x y z w c p s hi hd hU h0 ex ez inc hp rep ?_)
  intro d m h hm
  obtain ⟨a,b,u,v,r,l,F⟩ := hm
  exact hn ⟨d,d.trans (p h),m,h,a,b,u,v,r,l,fun _ => rfl,F⟩
