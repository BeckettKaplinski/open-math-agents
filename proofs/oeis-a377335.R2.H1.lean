import OMAReductions.R_oeis_a377335_R2

-- Credit: @planet-poler-egion, with Codex (GPT-6.3 Astra Persistent Standard).
-- Sequence and conjecture by Pontus von Brömssen, OEIS A377335.
-- Formal statement by Sudharsan Rajendiran.
-- Background: @stjordanis, reduction R1 (#308185), for the odd box and
-- orbit-size classification, and @aniket-yamle's board note on fixed cores.
-- This file gives an independent proof and uses no declarations from R1.

/-!
# A binomial coefficient formula for symmetric polycubes

A point indexed by v has radii max(v_i,-1-v_i) after centering the
signed permutations about a lattice corner. Sort these radii in increasing
order. The normalized polycubes of size 8*n correspond bijectively to
connected finite sets in 0 ≤ x ≤ y ≤ z touching all three chamber walls
and having total mass n. The weights are 1, 3 and 6 in order of increasing
orbit size. For sufficiency of the walls, each generating reflection
preserves the component of the chamber. Any point of maximal x+2y+3z in
a different component would itself be in the chamber.

The support bound is z ≤ (3*n-3)/7. When n is nonzero modulo 3 the
common radial translation can instead be fixed by placing the first
diagonal point at the origin, as proved in count_pinned.

Keep every diagonal point with two neighbors when removing the diagonal
leaves. The remainder C stays connected. Its possible leaves are the
diagonal points with exactly one neighbor in C, occupied or otherwise.
All subsets can be attached independently. At zero leaves one must
check wall contacts on C itself. Thus coefficient expresses a(n) by
ordinary binomial coefficients indexed by a finite set of remainders.

The proof gives the census for every nonnegative weight and every
larger cutoff. It leaves the two sign tests open.
-/

open Finset OMA.S_oeis_a377335
namespace PolyCensus377335

abbrev V := Fin 3 → ℤ
abbrev Shape := Finset V
abbrev P := Equiv.Perm (Fin 3)
abbrev B := Fin 3 → Bool

/-- Face adjacency. -/
def edge (u v : V) : Prop :=
  |u 0 - v 0| + |u 1 - v 1| + |u 2 - v 2| = 1

theorem edge_symm {u v : V} (h : edge u v) : edge v u := by
  unfold edge at *
  simpa only [abs_sub_comm (v 0) (u 0), abs_sub_comm (v 1) (u 1),
    abs_sub_comm (v 2) (u 2)] using h

theorem adj_edge (u v : V) : adj.Adj u v ↔ edge u v := by
  simp only [adj, SimpleGraph.fromRel_adj, Fin.sum_univ_three]
  change _ ∧ (edge u v ∨ edge v u) ↔ _
  refine ⟨fun h => h.2.elim id edge_symm, fun h => ⟨?_, Or.inl h⟩⟩
  rintro rfl
  simp [edge] at h

def Closed (S : Shape) (p : V → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, edge x y → p x → p y

def Solid (S : Shape) : Prop :=
  S.Nonempty ∧ ∀ p : V → Prop, Closed S p → ∀ x ∈ S, p x → ∀ y ∈ S, p y

theorem solid_connected (S : Shape) :
    Solid S ↔ (adj.induce (S : Set V)).Connected := by
  let G := adj.induce (S : Set V)
  constructor
  · intro h
    obtain ⟨u,hu⟩ := h.1
    have hne : Nonempty (S : Set V) := ⟨⟨u,hu⟩⟩
    refine SimpleGraph.Connected.mk (nonempty := hne) fun x y => ?_
    let q := fun v : V => ∃ hv : v ∈ S, G.Reachable x ⟨v,hv⟩
    have hq : Closed S q := by
      rintro v hv w hw he ⟨hv',hp⟩
      have h' : G.Adj ⟨v,hv⟩ ⟨w,hw⟩ := (adj_edge v w).mpr he
      exact ⟨hw,hp.trans h'.reachable⟩
    obtain ⟨_,hp⟩ := h.2 q hq x.1 x.2 ⟨x.2,SimpleGraph.Reachable.refl x⟩ y.1 y.2
    exact hp
  · intro h
    obtain ⟨⟨u,hu⟩⟩ := h.nonempty
    refine ⟨⟨u,hu⟩, ?_⟩
    intro p hp x hx hpx y hy
    have hr : ∀ a b : (S : Set V), G.Walk a b → p a.1 → p b.1 := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a b c hab _ ih =>
        exact fun ha => ih (hp a.1 a.2 b.1 b.2 ((adj_edge a.1 b.1).mp hab) ha)
    obtain ⟨w⟩ := h ⟨x,hx⟩ ⟨y,hy⟩
    exact hr ⟨x,hx⟩ ⟨y,hy⟩ w hpx

theorem Solid.image {S : Shape} (h : Solid S) (f : V → V)
    (hf : ∀ x y, edge x y → f x = f y ∨ edge (f x) (f y)) : Solid (S.image f) := by
  refine ⟨h.1.image f, ?_⟩
  intro p hp a ha hpa b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  refine h.2 (fun v => p (f v)) ?_ x hx hpa y hy
  intro v hv w hw he hvp
  rcases hf v w he with heq | hed
  · exact heq ▸ hvp
  · exact hp _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hw) hed hvp

def move (S : Shape) (t : V) : Shape := S.image fun x => x + t

theorem move_mem {S : Shape} {t x : V} : x ∈ move S t ↔ ∃ v ∈ S, v + t = x :=
  mem_image

theorem move_card (S : Shape) (t : V) : (move S t).card = S.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem Solid.move_by {S : Shape} (h : Solid S) (t : V) : Solid (move S t) := by
  apply h.image
  intro x y he
  exact Or.inr (by simpa [edge] using he)

@[simp] theorem move_move (S : Shape) (t u : V) :
    move (move S t) u = move S (t + u) := by
  simp only [move, Finset.image_image, Function.comp_def, add_assoc]

@[simp] theorem move_zero (S : Shape) : move S 0 = S := by
  simp [move]

theorem move_unique {S : Shape} (hn : S.Nonempty) {t u : V}
    (h : move S t = move S u) : t = u := by
  ext i
  obtain ⟨x,hx,hmin⟩ := exists_min_image S (fun v => v i) hn
  have ht : x+t ∈ move S u := h ▸ (show x+t ∈ move S t from mem_image_of_mem _ hx)
  have hu : x+u ∈ move S t := h.symm ▸ (show x+u ∈ move S u from mem_image_of_mem _ hx)
  obtain ⟨y,hy,hye⟩ := move_mem.mp ht
  obtain ⟨z,hz,hze⟩ := move_mem.mp hu
  have hyi := congrFun hye i
  have hzi := congrFun hze i
  simp only [Pi.add_apply] at hyi hzi
  have := hmin y hy
  have := hmin z hz
  omega

def Norm (S : Shape) : Prop := (∀ x ∈ S, ∀ i, 0 ≤ x i) ∧ (∀ i, ∃ x ∈ S, x i = 0)

theorem norm_exists {S : Shape} (h : S.Nonempty) : ∃ t, Norm (move S t) := by
  choose v hv hm using fun i => exists_min_image S (fun x => x i) h
  refine ⟨fun i => -(v i i),?_,?_⟩
  · intro x hx i
    obtain ⟨y,hy,rfl⟩ := move_mem.mp hx
    have := hm i y hy
    simp only [Pi.add_apply]
    omega
  · intro i
    exact ⟨_,mem_image_of_mem _ (hv i),by simp⟩

theorem norm_unique {S : Shape} (h : Norm S) {u : V} (hu : Norm (move S u)) :
    u = 0 := by
  ext i
  obtain ⟨x,hx,h0⟩ := h.2 i
  obtain ⟨y,hy,hy0⟩ := hu.2 i
  obtain ⟨z,hz,rfl⟩ := move_mem.mp hy
  have hx' := hu.1 (x+u) (mem_image_of_mem _ hx) i
  have hz' := h.1 z hz i
  simp only [Pi.add_apply] at hx' hy0
  change u i = (0 : ℤ)
  omega

theorem norm_eq {S T : Shape} (h : Norm S) (h' : Norm T)
    {u v : V} (he : move S u = move T v) : S = T := by
  have q := congrArg (fun A => move A (-v)) he
  change move (move S u) (-v) = move (move T v) (-v) at q
  simp only [move_move, add_neg_cancel, move_zero] at q
  rw [← q] at h' ⊢
  rw [norm_unique h h', move_zero]

def sgn (b : B) : V := fun i => if b i then -1 else 1
def bias (b : B) : V := fun i => if b i then -1 else 0
def sym (σ : P) (b : B) (v : V) : V := act σ (sgn b) v + bias b

theorem sym_val (σ : P) (b : B) (v : V) (i : Fin 3) :
    sym σ b v i = if b i then -1 - v (σ i) else v (σ i) := by
  simp only [sym, act, Pi.add_apply, bias, sgn]
  cases b i <;> simp
  omega

theorem sym_inj (σ : P) (b : B) : Function.Injective (sym σ b) := by
  intro u v h
  ext i
  have hi := congrFun h (σ.symm i)
  simp only [sym_val, Equiv.apply_symm_apply] at hi
  split at hi <;> omega

def AllSym (S : Shape) : Prop :=
  ∀ σ b x, x ∈ S → sym σ b x ∈ S

def Rot (S : Shape) : Prop :=
  ∀ (σ : P) (s : V), (∀ i, s i = 1 ∨ s i = -1) →
    ∃ t, S.image (act σ s) = move S t

def mirror (v : V) : V := fun i => -1 - v i
def Central (S : Shape) : Prop := S.image mirror = S

theorem sym_all (x : V) : sym 1 (fun _ => true) x = mirror x := by
  ext i
  simp [sym_val,mirror]

theorem AllSym.eq {S : Shape} (h : AllSym S) (σ : P) (b : B) :
    S.image (sym σ b) = S := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ (sym_inj σ b)])
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact h σ b v hv

theorem AllSym.central {S : Shape} (h : AllSym S) : Central S := by
  unfold Central
  rw [← show sym 1 (fun _ => true) = mirror from funext sym_all]
  exact h.eq _ _

theorem image_add (S : Shape) (f : V → V) (u : V) :
    S.image (fun v => f v + u) = move (S.image f) u := by
  simp only [move, image_image, Function.comp_def]

theorem sym_image (S : Shape) (σ : P) (b : B) :
    S.image (sym σ b) = move (S.image (act σ (sgn b))) (bias b) :=
  image_add _ _ _

theorem mirror_move (S : Shape) (u : V) :
    (move S u).image mirror = move (S.image mirror) (-u) := by
  have he : (fun v => mirror (v + u)) = fun v => mirror v + (-u) := by
    ext v i
    simp only [mirror, Pi.add_apply, Pi.neg_apply]
    omega
  simp only [move,image_image,Function.comp_def,he]

theorem central_unique {S : Shape} (hn : S.Nonempty) (h : Central S) {u : V}
    (hu : Central (move S u)) : u = 0 := by
  unfold Central at *
  rw [mirror_move,h] at hu
  have e := move_unique hn hu
  ext i
  have := congrFun e i
  simp only [Pi.neg_apply] at this
  change u i = (0 : ℤ)
  omega

theorem mirror_image (S : Shape) :
    S.image mirror = move (S.image (act 1 (fun _ => -1))) (fun _ => -1) := by
  have h : mirror = fun v => act 1 (fun _ => -1) v + (fun _ => (-1 : ℤ)) := by
    ext v i
    simp [act, mirror]
    omega
  rw [h,image_add]

theorem corner_iff (S : Shape) : CornerCentered S ↔ ∃ u, Central (move S u) := by
  constructor
  · rintro ⟨t,ht,he⟩
    choose u hu using ht
    refine ⟨u,?_⟩
    change S.image (act 1 (fun _ => -1)) = move S t at he
    unfold Central
    rw [mirror_move,mirror_image,he,move_move,move_move]
    congr 1
    ext i
    have := hu i
    simp only [Pi.add_apply, Pi.neg_apply]
    omega
  · rintro ⟨u,hu⟩
    unfold Central at hu
    rw [mirror_move,mirror_image,move_move] at hu
    let w : V := (fun _ => -1) + -u
    let t := u + -w
    refine ⟨t,?_,?_⟩
    · intro i
      refine ⟨u i,?_⟩
      simp only [t,w,Pi.add_apply,Pi.neg_apply]
      omega
    · have e := congrArg (fun S => move S (-w)) hu
      change move (move (S.image _) w) (-w) = move (move S u) (-w) at e
      rw [move_move,add_neg_cancel,move_zero,move_move] at e
      exact e

theorem Rot.shift {S : Shape} (h : Rot S) (u : V) : Rot (move S u) := by
  intro σ s hs
  obtain ⟨t,ht⟩ := h σ s hs
  have ef : (fun v => act σ s (v+u)) = fun v => act σ s v + act σ s u := by
    ext v i
    simp [act, mul_add]
  have hi : (move S u).image (act σ s) = move (S.image (act σ s)) (act σ s u) := by
    simp only [move, image_image, Function.comp_def, ef]
  refine ⟨-u + (t + act σ s u),?_⟩
  rw [hi,ht,move_move,move_move,add_neg_cancel_left]

theorem AllSym.rot {S : Shape} (h : AllSym S) : Rot S := by
  intro σ s hs
  let b : B := fun i => decide (s i = -1)
  have he : s = sgn b := by
    ext i
    rcases hs i with e|e <;> simp [sgn,b,e]
  refine ⟨-bias b,?_⟩
  rw [he]
  have e := congrArg (fun A => move A (-bias b)) (h.eq σ b)
  change move (S.image (sym σ b)) (-bias b) = move S (-bias b) at e
  rw [sym_image,move_move,add_neg_cancel,move_zero] at e
  exact e

theorem Rot.allSym {S : Shape} (hr : Rot S) (hn : S.Nonempty) (hc : Central S) :
    AllSym S := by
  intro σ b x hx
  have hs : ∀ i, sgn b i = 1 ∨ sgn b i = -1 := by
    intro i
    cases e : b i <;> simp [sgn,e]
  obtain ⟨t,ht⟩ := hr σ _ hs
  have he : S.image (sym σ b) = move S (t + bias b) := by
    rw [sym_image,ht,move_move]
  have hec : Central (S.image (sym σ b)) := by
    have ec : mirror ∘ sym σ b = (sym σ b) ∘ mirror := by
      ext v i
      simp only [Function.comp_apply, mirror, sym_val]
      cases b i <;> simp
    unfold Central at *
    rw [image_image,ec,← image_image,hc]
  rw [he] at hec
  rw [central_unique hn hc hec,move_zero] at he
  exact he ▸ (show sym σ b x ∈ S.image (sym σ b) from mem_image_of_mem _ hx)

def FullSet (n : ℕ) : Set Shape := {S | IsFull (8*n) S ∧ CornerCentered S}
def World (n : ℕ) : Set Shape := {S | S.card = 8*n ∧ Solid S ∧ AllSym S}

theorem FullSet.center {n : ℕ} {S : Shape} (h : S ∈ FullSet n) :
    ∃ u, move S u ∈ World n := by
  obtain ⟨u,hu⟩ := (corner_iff _).mp h.2
  have hr : Rot S := h.1.2.2.2.2
  have hc := ((solid_connected S).mpr h.1.2.1).move_by u
  exact ⟨u, (move_card S u).trans h.1.1, hc, (hr.shift u).allSym hc.1 hu⟩

theorem World.norm {n : ℕ} {S : Shape} (h : S ∈ World n) :
    ∃ t, move S t ∈ FullSet n := by
  obtain ⟨t,ht⟩ := norm_exists h.2.1.1
  refine ⟨t, ⟨(move_card S t).trans h.1,
    (solid_connected _).mp (h.2.1.move_by t), ht.1, ht.2, h.2.2.rot.shift t⟩,
    (corner_iff _).mpr ⟨-t,?_⟩⟩
  simpa only [move_move, add_neg_cancel, move_zero] using h.2.2.central

theorem count_world (n : ℕ) : a n = (World n).ncard := by
  choose t ht using fun S (h : S ∈ FullSet n) => FullSet.center h
  change (FullSet n).ncard = _
  refine Set.ncard_congr (fun S h => move S (t S h)) ht ?_ ?_
  · intro S T hS hT he
    exact norm_eq ⟨hS.1.2.2.1,hS.1.2.2.2.1⟩ ⟨hT.1.2.2.1,hT.1.2.2.2.1⟩ he
  · intro S hS
    obtain ⟨u,hu⟩ := World.norm hS
    refine ⟨move S u,hu,?_⟩
    have h := (ht _ hu).2.2.central
    rw [move_move] at h ⊢
    rw [central_unique hS.2.1.1 hS.2.2.central h,move_zero]

def rad (v : V) : V := fun i => max (v i) (-1-v i)
def sorted (v : V) : V := v ∘ Tuple.sort v
def foldV (v : V) : V := sorted (rad v)
def Chamber (v : V) : Prop := 0 ≤ v 0 ∧ v 0 ≤ v 1 ∧ v 1 ≤ v 2

theorem mono3 {v : V} (h : v 0 ≤ v 1 ∧ v 1 ≤ v 2) : Monotone v := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at * <;> omega

theorem Chamber.nn {v : V} (hv : Chamber v) (i : Fin 3) : 0 ≤ v i :=
  hv.1.trans (mono3 hv.2 (Fin.zero_le i))

theorem rad_nn (x : V) (i : Fin 3) : 0 ≤ rad x i := by
  simp only [rad]
  omega

theorem rad_id {v : V} (h : ∀ i, 0 ≤ v i) : rad v = v := by
  ext i
  have := h i
  simp only [rad]
  omega

theorem fold_chamber (v : V) : Chamber (foldV v) :=
  ⟨rad_nn v _,Tuple.monotone_sort (rad v) (show (0:Fin 3) ≤ 1 by decide),
    Tuple.monotone_sort (rad v) (show (1:Fin 3) ≤ 2 by decide)⟩

theorem sorted_of_mono {v : V} (h : Monotone v) : sorted v = v := by
  unfold sorted
  rw [Tuple.sort_eq_refl_iff_monotone.mpr h]
  rfl

theorem fold_id {v : V} (h : Chamber v) : foldV v = v := by
  rw [foldV,rad_id h.nn,sorted_of_mono (mono3 h.2)]

theorem sorted_perm (v : V) (σ : P) : sorted (v ∘ σ) = sorted v :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

theorem rad_sym (σ : P) (b : B) (v : V) : rad (sym σ b v) = rad v ∘ σ := by
  ext i
  simp only [rad,sym_val,Function.comp_apply]
  split <;> omega

theorem fold_sym (σ : P) (b : B) (v : V) : foldV (sym σ b v) = foldV v := by
  rw [foldV,rad_sym,sorted_perm]
  rfl

theorem rad_repr (v : V) : ∃ b, sym 1 b v = rad v := by
  refine ⟨fun i => decide (v i < 0), ?_⟩
  ext i
  simp only [sym_val, Equiv.Perm.coe_one, id_eq,rad,decide_eq_true_eq]
  split <;> omega

theorem AllSym.fold_mem {S : Shape} (h : AllSym S) {v : V} (hv : v ∈ S) :
    foldV v ∈ S := by
  obtain ⟨b,hb⟩ := rad_repr v
  have hr : rad v ∈ S := hb ▸ h 1 b v hv
  have hq := h (Tuple.sort (rad v)) (fun _ => false) (rad v) hr
  have e : sym (Tuple.sort (rad v)) (fun _ => false) (rad v) = foldV v := by
    ext i
    simp [sym_val,foldV,sorted]
  exact e ▸ hq

def swapA (x : V) : V := x ∘ Equiv.swap 0 1
def swapB (x : V) : V := x ∘ Equiv.swap 1 2
def sortA (x : V) : V := if x 0 ≤ x 1 then x else swapA x
def sortB (x : V) : V := if x 1 ≤ x 2 then x else swapB x
def flip (x : V) : V := ![-1-x 0, x 1, x 2]

theorem sortA_vals (x : V) :
    sortA x 0 = min (x 0) (x 1) ∧ sortA x 1 = max (x 0) (x 1) ∧ sortA x 2 = x 2 := by
  unfold sortA
  split <;> simp [swapA,Equiv.swap_apply_def] <;> omega

theorem sortB_vals (x : V) :
    sortB x 0 = x 0 ∧ sortB x 1 = min (x 1) (x 2) ∧ sortB x 2 = max (x 1) (x 2) := by
  unfold sortB
  split <;> simp [swapB,Equiv.swap_apply_def] <;> omega

theorem net_mono (x : V) : Monotone (sortA (sortB (sortA x))) := by
  have h0 := sortA_vals x
  have h1 := sortB_vals (sortA x)
  have h2 := sortA_vals (sortB (sortA x))
  apply mono3
  omega

theorem sorted_net (x : V) : sorted x = sortA (sortB (sortA x)) := by
  have ha (u : V) : sorted (sortA u) = sorted u := by
    unfold sortA
    split
    · rfl
    · exact sorted_perm _ _
  have hb (u : V) : sorted (sortB u) = sorted u := by
    unfold sortB
    split
    · rfl
    · exact sorted_perm _ _
  have h := sorted_of_mono (net_mono x)
  rwa [ha,hb,ha] at h

def dist1 (x y : V) : ℤ := |x 0-y 0| + |x 1-y 1| + |x 2-y 2|

theorem pair_bound (a b c d : ℤ) :
    |min a b - min c d| + |max a b - max c d| ≤ |a-c| + |b-d| := by
  simp only [abs_eq_max_neg]
  omega

theorem rad_bound (x y : V) : dist1 (rad x) (rad y) ≤ dist1 x y := by
  have h (i : Fin 3) : |rad x i - rad y i| ≤ |x i-y i| := by
    simp only [rad, abs_eq_max_neg]
    omega
  exact add_le_add (add_le_add (h 0) (h 1)) (h 2)

theorem a_bound (x y : V) : dist1 (sortA x) (sortA y) ≤ dist1 x y := by
  obtain ⟨h,k,l⟩ := sortA_vals x
  obtain ⟨u,v,w⟩ := sortA_vals y
  simp only [dist1,h,k,l,u,v,w]
  exact add_le_add (pair_bound _ _ _ _) le_rfl

theorem b_bound (x y : V) : dist1 (sortB x) (sortB y) ≤ dist1 x y := by
  obtain ⟨h,k,l⟩ := sortB_vals x
  obtain ⟨u,v,w⟩ := sortB_vals y
  simp only [dist1,h,k,l,u,v,w, add_assoc]
  exact add_le_add le_rfl (pair_bound _ _ _ _)

theorem fold_edge (x y : V) (he : edge x y) :
    foldV x = foldV y ∨ edge (foldV x) (foldV y) := by
  have h : dist1 (foldV x) (foldV y) ≤ 1 := by
    unfold foldV
    rw [sorted_net, sorted_net (rad y)]
    exact (a_bound _ _).trans ((b_bound _ _).trans ((a_bound _ _).trans
      ((rad_bound _ _).trans (le_of_eq he))))
  change _ ∨ dist1 _ _ = 1
  rcases h.eq_or_lt with hh|hh
  · exact Or.inr hh
  · left
    simp only [dist1,abs_eq_max_neg] at hh
    ext i
    fin_cases i <;> simp <;> omega

def signSet (x : V) : Shape := univ.image fun b : B => sym 1 b x
def permSet (x : V) : Shape := univ.image fun σ : P => x ∘ σ
def orbit (x : V) : Shape := (permSet x).biUnion signSet
def unfoldSet (T : Shape) : Shape := T.biUnion orbit
def mass (x : V) : ℕ :=
  if x 0 = x 2 then 1 else if x 0 = x 1 ∨ x 1 = x 2 then 3 else 6

theorem signSet_card (x : V) : (signSet x).card = 8 := by
  have h : Function.Injective (fun b : B => sym 1 b x) := by
    intro b c e
    ext i
    have h := congrFun e i
    simp only [sym_val] at h
    cases eb : b i <;> cases ec : c i <;> simp only [eb,ec] at h <;> simp_all <;> omega
  rw [signSet, card_image_of_injective _ h]
  simp [B]

theorem flip_twice (x : V) (b : B) : sym 1 b (sym 1 b x) = x := by
  ext i
  simp only [sym_val,Equiv.Perm.coe_one,id_eq]
  cases b i <;> simp

theorem signSet_iff {x y : V} (hy : ∀ i, 0 ≤ y i) : x ∈ signSet y ↔ rad x = y := by
  constructor
  · intro hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    rw [rad_sym,rad_id hy]
    rfl
  · rintro rfl
    obtain ⟨b,hb⟩ := rad_repr x
    exact mem_image.mpr ⟨b,mem_univ _,by rw [← hb,flip_twice]⟩

theorem permSet_iff {x y : V} (hy : Chamber y) : x ∈ permSet y ↔ sorted x = y := by
  constructor
  · intro hx
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hx
    exact (sorted_perm y σ).trans (sorted_of_mono (mono3 hy.2))
  · rintro rfl
    refine mem_image.mpr ⟨(Tuple.sort x).symm,mem_univ _,?_⟩
    ext i
    simp [sorted]

theorem permSet_nn {x y : V} (hy : Chamber y) (hx : x ∈ permSet y) :
    ∀ i, 0 ≤ x i := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hx
  intro i
  exact hy.nn (σ i)

theorem orbit_iff {x y : V} (hy : Chamber y) : x ∈ orbit y ↔ foldV x = y := by
  rw [orbit, mem_biUnion]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact (congrArg sorted ((signSet_iff (permSet_nn hy hp)).mp hx)).trans
      ((permSet_iff hy).mp hp)
  · intro hx
    exact ⟨rad x,(permSet_iff hy).mpr hx,(signSet_iff (rad_nn x)).mpr rfl⟩

theorem orbit_sym {x y : V} (_hy : Chamber y) (hx : x ∈ orbit y) :
    ∃ σ b, sym σ b y = x := by
  obtain ⟨u,hu,hs⟩ := mem_biUnion.mp hx
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hs
  refine ⟨σ,b,?_⟩
  ext i
  simp [sym_val]

theorem permSet_two {x : V} {p q : ℤ} {j : Fin 3} (hne : p ≠ q)
    (h : ∀ i, x i = if i = j then p else q) : (permSet x).card = 3 := by
  let f := fun k i : Fin 3 => if i = k then p else q
  have hi : Function.Injective f := by
    intro i l he
    have hh := congrFun he i
    by_contra hn
    simp [f,hn,hne] at hh
  have eq : permSet x = univ.image f := by
    ext v
    constructor
    · intro hv
      obtain ⟨σ,_,rfl⟩ := mem_image.mp hv
      refine mem_image.mpr ⟨σ.symm j,mem_univ _,?_⟩
      ext i
      simp only [Function.comp_apply,h,f,Equiv.eq_symm_apply]
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      refine mem_image.mpr ⟨Equiv.swap i j,mem_univ _,?_⟩
      ext l
      have he : Equiv.swap i j l = j ↔ l = i := by
        rw [← Equiv.eq_symm_apply]
        simp
      simp only [Function.comp_apply,h,he,f]
  rw [eq,card_image_of_injective _ hi]
  simp

theorem permSet_card {x : V} (h : Chamber x) : (permSet x).card = mass x := by
  by_cases h02 : x 0 = x 2
  · have c : ∀ i, x i = x 0 := by
      have := h.2
      intro i
      fin_cases i <;> simp <;> omega
    have eq : permSet x = {x} := by
      ext v
      constructor
      · intro hv
        obtain ⟨σ,_,rfl⟩ := mem_image.mp hv
        exact mem_singleton.mpr (funext fun i => (c _).trans (c i).symm)
      · intro hv
        rw [mem_singleton.mp hv]
        exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    simp [eq,mass,h02]
  by_cases h01 : x 0 = x 1
  · rw [mass,if_neg h02,if_pos (Or.inl h01)]
    apply permSet_two (j := 2) (Ne.symm h02)
    intro i
    fin_cases i <;> simp [h01]
  by_cases h12 : x 1 = x 2
  · rw [mass,if_neg h02,if_pos (Or.inr h12)]
    apply permSet_two (j := 0) h02
    intro i
    fin_cases i <;> simp [h12]
  have hx : Function.Injective x := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp at * <;> omega
  have hf : Function.Injective (fun σ : P => x ∘ σ) := by
    intro σ τ he
    exact Equiv.ext (fun i => hx (congrFun he i))
  rw [permSet, card_image_of_injective _ hf]
  simp [mass,h02,h01,h12,P,Fintype.card_perm,Nat.factorial]

theorem orbit_card {x : V} (hx : Chamber x) : (orbit x).card = 8 * mass x := by
  have hd : (↑(permSet x) : Set V).PairwiseDisjoint signSet := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact ne (((signSet_iff (permSet_nn hx hu)).mp hw).symm.trans
      ((signSet_iff (permSet_nn hx hv)).mp hw'))
  rw [orbit, card_biUnion hd]
  simp [signSet_card,permSet_card hx,Nat.mul_comm]

def Inside (S : Shape) := ∀ v ∈ S, Chamber v

theorem unfold_card {T : Shape} (h : Inside T) :
    (unfoldSet T).card = 8 * ∑ v ∈ T, mass v := by
  have hd : (↑T : Set V).PairwiseDisjoint orbit := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact ne (((orbit_iff (h u hu)).mp hw).symm.trans ((orbit_iff (h v hv)).mp hw'))
  rw [unfoldSet, card_biUnion hd, Finset.mul_sum]
  exact sum_congr rfl fun v hv => orbit_card (h v hv)

theorem unfold_iff {T : Shape} (h : Inside T) {x : V} :
    x ∈ unfoldSet T ↔ foldV x ∈ T := by
  rw [unfoldSet,mem_biUnion]
  constructor
  · rintro ⟨v,hv,hx⟩
    rwa [(orbit_iff (h v hv)).mp hx]
  · intro hx
    exact ⟨_, hx, (orbit_iff (fold_chamber x)).mpr rfl⟩

theorem unfold_all {T : Shape} (h : Inside T) : AllSym (unfoldSet T) := by
  intro σ b x hx
  rw [unfold_iff h,fold_sym]
  exact (unfold_iff h).mp hx

theorem fold_inside (S : Shape) : Inside (S.image foldV) := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact fold_chamber _

theorem self_unfold {T : Shape} (h : Inside T) {x : V} (hx : x ∈ T) :
    x ∈ unfoldSet T := by
  rw [unfold_iff h,fold_id (h _ hx)]
  exact hx

theorem fold_unfold {T : Shape} (h : Inside T) : (unfoldSet T).image foldV = T := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (unfold_iff h).mp hx
  · intro hv
    exact mem_image.mpr ⟨_,self_unfold h hv,fold_id (h v hv)⟩

theorem unfold_fold {S : Shape} (h : AllSym S) : unfoldSet (S.image foldV) = S := by
  ext v
  constructor
  · intro hv
    have hvf := (unfold_iff (fold_inside S)).mp hv
    obtain ⟨x,hx,he⟩ := mem_image.mp hvf
    have hm : v ∈ orbit (foldV x) := (orbit_iff (fold_chamber x)).mpr he.symm
    obtain ⟨σ,b,rfl⟩ := orbit_sym (fold_chamber x) hm
    exact h σ b _ (h.fold_mem hx)
  · intro hv
    exact (unfold_iff (fold_inside S)).mpr (mem_image_of_mem _ hv)

/-- The three walls of the signed permutation chamber. -/
def Walls (T : Shape) : Prop :=
  (∃ x ∈ T, x 0 = 0) ∧ (∃ x ∈ T, x 0 = x 1) ∧ (∃ x ∈ T, x 1 = x 2)

theorem flip_sym (x : V) : flip x = sym 1 ![true,false,false] x := by
  ext i
  fin_cases i <;> simp [sym_val,flip]

theorem swapA_sym (x : V) : swapA x = sym (Equiv.swap 0 1) (fun _ => false) x := by
  ext i
  simp [sym_val,swapA]

theorem swapB_sym (x : V) : swapB x = sym (Equiv.swap 1 2) (fun _ => false) x := by
  ext i
  simp [sym_val,swapB]

theorem sorted_low (v : V) (hv : v 0 = 0) (hn : ∀ i, 0 ≤ v i) : sorted v 0 = 0 := by
  rw [sorted_net]
  have h0 := sortA_vals v
  have h1 := sortB_vals (sortA v)
  have h2 := sortA_vals (sortB (sortA v))
  have := hn 1
  have := hn 2
  omega

theorem sorted_front (v : V) (hv : v 0 ≤ v 1 ∧ v 0 ≤ v 2)
    (hn : v 0 = v 1 ∨ v 0 = v 2) : sorted v 0 = sorted v 1 := by
  rw [sorted_net]
  have h0 := sortA_vals v
  have h1 := sortB_vals (sortA v)
  have h2 := sortA_vals (sortB (sortA v))
  omega

theorem sorted_back (v : V) (hv : v 0 ≤ v 2 ∧ v 1 ≤ v 2)
    (hn : v 0 = v 2 ∨ v 1 = v 2) : sorted v 1 = sorted v 2 := by
  rw [sorted_net]
  have h0 := sortA_vals v
  have h1 := sortB_vals (sortA v)
  have h2 := sortA_vals (sortB (sortA v))
  omega

theorem necessary {S : Shape} (hs : Solid S) (ha : AllSym S) : Walls (S.image foldV) := by
  obtain ⟨v,hv⟩ := hs.1
  let z := foldV v
  have hz : z ∈ S := ha.fold_mem hv
  have hc : Chamber z := fold_chamber v
  have hr := rad_id hc.nn
  have zf : z ∈ S.image foldV := mem_image_of_mem _ hv
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    have ht (x : V) (hx : x ∈ S) : x 0 ≠ 0 := by
      intro h0
      have hh : rad x 0 = 0 := by simp [rad,h0]
      exact hn ⟨foldV x,mem_image_of_mem _ hx,sorted_low _ hh (rad_nn x)⟩
    have cp : Closed S (fun x => 0 ≤ x 0) := by
      intro x hx y _ he hp
      have hx0 := ht x hx
      simp only [edge,abs_eq_max_neg] at he
      omega
    have hm : flip z ∈ S := by rw [flip_sym]; exact ha _ _ _ hz
    have hh := hs.2 _ cp z hz hc.1 (flip z) hm
    have hz0 := hc.1
    simp [flip] at hh
    omega
  · by_contra hn
    have hlt : z 0 < z 1 := lt_of_le_of_ne hc.2.1 (fun he => hn ⟨z,zf,he⟩)
    let p := fun x => rad x 0 < rad x 1 ∧ rad x 0 < rad x 2
    have cp : Closed S p := by
      intro x _ y hy he hp
      have hle := rad_bound x y
      change dist1 x y = 1 at he
      rw [he] at hle
      simp only [dist1,abs_eq_max_neg] at hle
      change rad x 0 < rad x 1 ∧ rad x 0 < rad x 2 at hp
      have eu : rad y 0 ≤ rad y 1 ∧ rad y 0 ≤ rad y 2 := by omega
      by_contra hu
      change ¬(rad y 0 < rad y 1 ∧ rad y 0 < rad y 2) at hu
      exact hn ⟨_,mem_image_of_mem _ hy,sorted_front _ eu (by omega)⟩
    have hu : swapA z ∈ S := by rw [swapA_sym]; exact ha _ _ _ hz
    have hp : p z := by unfold p; rw [hr]; exact ⟨hlt,hlt.trans_le hc.2.2⟩
    have hh := (hs.2 _ cp z hz hp (swapA z) hu).1
    rw [swapA_sym,rad_sym,hr] at hh
    simp at hh
    omega
  · by_contra hn
    have hlt : z 1 < z 2 := lt_of_le_of_ne hc.2.2 (fun he => hn ⟨z,zf,he⟩)
    let p := fun x => rad x 0 < rad x 2 ∧ rad x 1 < rad x 2
    have cp : Closed S p := by
      intro x _ y hy he hp
      have hle := rad_bound x y
      change dist1 x y = 1 at he
      rw [he] at hle
      simp only [dist1,abs_eq_max_neg] at hle
      change rad x 0 < rad x 2 ∧ rad x 1 < rad x 2 at hp
      have eu : rad y 0 ≤ rad y 2 ∧ rad y 1 ≤ rad y 2 := by omega
      by_contra hu
      change ¬(rad y 0 < rad y 2 ∧ rad y 1 < rad y 2) at hu
      exact hn ⟨_,mem_image_of_mem _ hy,sorted_back _ eu (by omega)⟩
    have hu : swapB z ∈ S := by rw [swapB_sym]; exact ha _ _ _ hz
    have hp : p z := by unfold p; rw [hr]; exact ⟨hc.2.1.trans_lt hlt,hlt⟩
    have hh := (hs.2 _ cp z hz hp (swapB z) hu).2
    rw [swapB_sym,rad_sym,hr] at hh
    simp at hh
    omega

def Linked (S : Shape) (u v : V) : Prop := ∀ p : V → Prop, Closed S p → (p u ↔ p v)

theorem Linked.trans {S : Shape} {u v w : V} (hu : Linked S u v)
    (hv : Linked S v w) : Linked S u w :=
  fun p hp => (hu p hp).trans (hv p hp)

theorem Linked.symm {S : Shape} {u v : V} (hu : Linked S u v) : Linked S v u :=
  fun p hp => (hu p hp).symm

theorem Solid.linked {S : Shape} (h : Solid S) {T : Shape} (ht : S ⊆ T)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : Linked T u v := by
  intro p hp
  have hs : Closed S p := fun _ hx _ hy => hp _ (ht hx) _ (ht hy)
  exact ⟨fun hpu => h.2 p hs u hu hpu v hv,fun hpv => h.2 p hs v hv hpv u hu⟩

theorem Linked.mapped {S : Shape} {u v : V} (h : Linked S u v)
    {g : V → V} (hg : ∀ x ∈ S, g x ∈ S) (he : ∀ x y, edge x y → edge (g x) (g y)) :
    Linked S (g u) (g v) :=
  fun p hp => h (fun x => p (g x)) (fun x hx y hy he' => hp _ (hg x hx) _ (hg y hy) (he x y he'))

theorem Linked.bridge {S : Shape} {c x u : V} (h : Linked S c x) (hc : Linked S c u)
    (hu : u ∈ S) {g : V → V} (hg : ∀ y ∈ S, g y ∈ S)
    (he : ∀ y z, edge y z → edge (g y) (g z))
    (hp : u = g u ∨ edge u (g u)) : Linked S c (g x) := by
  have hs : Linked S u (g u) := by
    intro p hq
    rcases hp with eq|had
    · rw [← eq]
    exact ⟨hq u hu _ (hg _ hu) had,hq _ (hg _ hu) _ hu (edge_symm had)⟩
  exact hc.trans (hs.trans ((hc.symm.trans h).mapped hg he))

theorem flip_edge (x y : V) (h : edge x y) : edge (flip x) (flip y) := by
  simp [edge,flip,abs_eq_max_neg] at *
  omega

theorem swapA_edge (x y : V) (h : edge x y) : edge (swapA x) (swapA y) := by
  simpa [edge,swapA,Equiv.swap_apply_def,add_comm,add_assoc,add_left_comm] using h

theorem swapB_edge (x y : V) (h : edge x y) : edge (swapB x) (swapB y) := by
  simpa [edge,swapB,Equiv.swap_apply_def,add_comm,add_assoc,add_left_comm] using h

def score (x : V) := x 0 + 2*x 1 + 3*x 2

/-- All connected components touch the chamber. Saturation follows because
an elementary reflection fixes a wall point, or sends it to a neighbor. -/
theorem sufficient {T : Shape} (hi : Inside T) (hc : Solid T) (hw : Walls T) :
    Solid (unfoldSet T) := by
  classical
  let S := unfoldSet T
  have hsub : T ⊆ S := fun _ hx => self_unfold hi hx
  have ha : AllSym S := unfold_all hi
  obtain ⟨u,hu,hu0⟩ := hw.1
  obtain ⟨v,hv,hv1⟩ := hw.2.1
  obtain ⟨w,hw',hw2⟩ := hw.2.2
  let q := Linked S u
  have qT (x : V) (hx : x ∈ T) : q x := hc.linked hsub hu hx
  have gf : ∀ x ∈ S, flip x ∈ S := by
    intro x hx
    rw [flip_sym]
    exact ha _ _ _ hx
  have ga : ∀ x ∈ S, swapA x ∈ S := by
    intro x hx
    rw [swapA_sym]
    exact ha _ _ _ hx
  have gb : ∀ x ∈ S, swapB x ∈ S := by
    intro x hx
    rw [swapB_sym]
    exact ha _ _ _ hx
  have qf (x : V) (h : q x) : q (flip x) :=
    Linked.bridge h (qT u hu) (hsub hu) gf flip_edge (Or.inr (by simp [edge,flip,hu0]))
  have qa (x : V) (h : q x) : q (swapA x) :=
    Linked.bridge h (qT v hv) (hsub hv) ga swapA_edge (Or.inl (by
      ext i
      fin_cases i <;> simp [swapA,Equiv.swap_apply_def,hv1]))
  have qb (x : V) (h : q x) : q (swapB x) :=
    Linked.bridge h (qT w hw') (hsub hw') gb swapB_edge (Or.inl (by
      ext i
      fin_cases i <;> simp [swapB,Equiv.swap_apply_def,hw2]))
  have ht : ∀ x ∈ S, q x := by
    intro x hx
    by_contra hn
    let R := S.filter fun y => ¬q y
    obtain ⟨z,hz,hm⟩ := exists_max_image R score ⟨x, mem_filter.mpr ⟨hx,hn⟩⟩
    obtain ⟨hzs,hzn⟩ := mem_filter.mp hz
    have hf : score (flip z) ≤ score z := hm _ (mem_filter.mpr ⟨gf _ hzs,fun e => by
      have h := qf _ e
      have eq : flip (flip z) = z := by ext i; fin_cases i <;> simp [flip]
      exact hzn (eq ▸ h)⟩)
    have hA : score (swapA z) ≤ score z := hm _ (mem_filter.mpr ⟨ga _ hzs,fun e => by
      have h := qa _ e
      have eq : swapA (swapA z) = z := by ext i; simp [swapA]
      exact hzn (eq ▸ h)⟩)
    have hB : score (swapB z) ≤ score z := hm _ (mem_filter.mpr ⟨gb _ hzs,fun e => by
      have h := qb _ e
      have eq : swapB (swapB z) = z := by ext i; simp [swapB]
      exact hzn (eq ▸ h)⟩)
    simp [score,flip,swapA,swapB,Equiv.swap_apply_def] at hf hA hB
    have hzch : Chamber z := by unfold Chamber; omega
    have hzt := (unfold_iff hi).mp hzs
    rw [fold_id hzch] at hzt
    exact hzn (qT z hzt)
  refine ⟨⟨u,hsub hu⟩,?_⟩
  intro p hp x hx hpx y hy
  exact (ht y hy p hp).mp ((ht x hx p hp).mpr hpx)

/-- The weighted chamber with all three walls represented. -/
def Animals (n : ℕ) : Set Shape :=
  {T | Inside T ∧ Solid T ∧ Walls T ∧ ∑ v ∈ T, mass v = n}

theorem World.collapse {n : ℕ} {S : Shape} (h : S ∈ World n) :
    S.image foldV ∈ Animals n := by
  have hF := fold_inside S
  have hsum := unfold_card hF
  rw [unfold_fold h.2.2,h.1] at hsum
  exact ⟨hF,h.2.1.image foldV fold_edge,necessary h.2.1 h.2.2,by omega⟩

theorem Animals.inflate {n : ℕ} {T : Shape} (h : T ∈ Animals n) :
    unfoldSet T ∈ World n :=
  ⟨by rw [unfold_card h.1, h.2.2.2], sufficient h.1 h.2.1 h.2.2.1, unfold_all h.1⟩

/-- A bijective chamber formula with an explicit inverse, for all n including zero. -/
theorem count (n : ℕ) : a n = (Animals n).ncard := by
  rw [count_world]
  refine Set.ncard_congr (fun S _ => S.image foldV) (fun _ h => World.collapse h) ?_ ?_
  · intro S T hS hT he
    rw [← unfold_fold hS.2.2,← unfold_fold hT.2.2,he]
  · intro T hT
    exact ⟨_, Animals.inflate hT, fold_unfold hT.1⟩

def Width (l u : V) : ℤ := (u 0-l 0)+(u 1-l 1)+(u 2-l 2)
def Fits (S : Shape) (l u : V) : Prop := ∀ x ∈ S, ∀ i, l i ≤ x i ∧ x i ≤ u i

theorem enlarge {l u x y : V} (h : ∀ i, l i ≤ x i ∧ x i ≤ u i) (he : edge x y) :
    Width (fun i => min (l i) (y i)) (fun i => max (u i) (y i)) ≤ Width l u + 1 := by
  have one (i : Fin 3) : max (u i) (y i) - min (l i) (y i) ≤ u i-l i + |x i-y i| := by
    have := h i
    simp only [abs_eq_max_neg]
    omega
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  dsimp only [Width]
  unfold edge at he
  omega

theorem Solid.spans {S : Shape} (h : Solid S) :
    ∃ l u, Fits S l u ∧ Width l u + 1 ≤ (S.card : ℤ) := by
  classical
  have aux (n : ℕ) (A : Shape) (hne : A.Nonempty) (hA : A ⊆ S)
      (hn : S.card ≤ A.card + n) (l u : V) (hf : Fits A l u)
      (hw : Width l u + 1 ≤ (A.card : ℤ)) :
      ∃ l u, Fits S l u ∧ Width l u + 1 ≤ (S.card : ℤ) := by
    induction n generalizing A l u with
    | zero =>
      have e := eq_of_subset_of_card_le hA (by omega)
      exact ⟨l,u,e ▸ hf,by rw [← e]; exact hw⟩
    | succ n ih =>
      by_cases he : A = S
      · exact ⟨l,u,he ▸ hf,by rw [← he]; exact hw⟩
      obtain ⟨x,hx,y,hy,hxy,hny⟩ : ∃ x ∈ A, ∃ y ∈ S, edge x y ∧ y ∉ A := by
        by_contra! hn'
        obtain ⟨x,hx⟩ := hne
        exact he (Finset.Subset.antisymm hA (fun y hy =>
          h.2 (fun z => z ∈ A) (fun u _ v hv e hu => hn' u hu v hv e)
            x (hA hx) hx y hy))
      have hc := card_insert_of_notMem hny
      let l' := fun i => min (l i) (y i)
      let u' := fun i => max (u i) (y i)
      refine ih (insert y A) (insert_nonempty _ _) (insert_subset hy hA) (by omega) l' u' ?_ ?_
      · intro v hv i
        rcases mem_insert.mp hv with rfl | hv
        · exact ⟨min_le_right _ _,le_max_right _ _⟩
        · exact ⟨(min_le_left _ _).trans (hf v hv i).1,(hf v hv i).2.trans (le_max_left _ _)⟩
      · have he' : Width l' u' ≤ Width l u + 1 := enlarge (hf x hx) hxy
        omega
  obtain ⟨x,hx⟩ := h.1
  exact aux S.card {x} (singleton_nonempty _) (singleton_subset_iff.mpr hx) (by omega)
    x x (by simp [Fits]) (by simp [Width])

def Diag (T : Shape) : Shape := T.filter fun v => v 0 = v 2
def degree (T : Shape) := (Diag T).card

theorem diag_eq {x : V} (h : Chamber x) (he : x 0 = x 2) (i : Fin 3) : x i = x 0 := by
  have := h.2
  fin_cases i <;> simp <;> omega

theorem count_diag {S : Shape} (h : Inside S) {l u : V} (hu : Fits S l u)
    (i : Fin 3) (hle : l i ≤ u i) : (degree S : ℤ) ≤ u i-l i+1 := by
  let f := fun x : V => x i
  have hi : Set.InjOn f ↑(Diag S) := by
    intro x hx y hy he
    have hu' := mem_filter.mp (show x ∈ Diag S from hx)
    have hv' := mem_filter.mp (show y ∈ Diag S from hy)
    have hx' := diag_eq (h x hu'.1) hu'.2
    have hy' := diag_eq (h y hv'.1) hv'.2
    change x i = y i at he
    ext k
    rw [hx',hy',← hx' i,← hy' i,he]
  have hs : (Diag S).image f ⊆ Icc (l i) (u i) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr (hu x (mem_filter.mp hx).1 i)
  have hc := card_le_card hs
  rw [card_image_of_injOn hi, Int.card_Icc] at hc
  unfold degree
  omega

def bulk (S : Shape) := (S.filter fun v => v 0 < v 1 ∧ v 1 < v 2).card

theorem Animals.weights {n : ℕ} {S : Shape} (h : S ∈ Animals n) :
    n + 2 * degree S = 3 * S.card + 3 * bulk S := by
  have pt (x : V) (hx : x ∈ S) :
      mass x + (if x 0 = x 2 then 2 else 0) =
        3 + (if x 0 < x 1 ∧ x 1 < x 2 then 3 else 0) := by
    have := (h.1 x hx).2
    unfold mass
    split_ifs <;> omega
  have eq := sum_congr (s₁ := S) (s₂ := S) rfl pt
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,h.2.2.2] at eq
  unfold degree Diag bulk
  omega

theorem Animals.extent {n : ℕ} {S : Shape} (h : S ∈ Animals n) :
    7*S.card + 9*bulk S ≤ 3*n+4 ∧ 7*degree S + 3*bulk S ≤ n+6 ∧
    ∀ x ∈ S, x 2 + 1 ≤ S.card := by
  obtain ⟨l,u,hf,hw⟩ := h.2.1.spans
  obtain ⟨a,ha,ha0⟩ := h.2.2.1.1
  obtain ⟨b,hb,hb1⟩ := h.2.2.1.2.1
  obtain ⟨c,hc,hc2⟩ := h.2.2.1.2.2
  have hd (i) := count_diag h.1 hf i ((hf a ha i).1.trans (hf a ha i).2)
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have hn := Animals.weights h
  unfold Width at hw
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  have ha' := hf a ha 0
  have hb' := hf b hb 0
  have hb'' := hf b hb 1
  have hc' := hf c hc 1
  have hc'' := hf c hc 2
  have hx' := hf x hx 2
  omega

def points (n : ℕ) := Finset.range ((3*n-3)/7 + 1)
def triples (n : ℕ) : Shape :=
  (points n ×ˢ points n ×ˢ points n).image
    fun v => ![(v.1 : ℤ), (v.2.1 : ℤ), (v.2.2 : ℤ)]
def support (n : ℕ) : Shape := (triples n).filter fun x =>
    0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2

theorem Animals.subset {n : ℕ} {T : Shape} (h : T ∈ Animals n) :
    T ⊆ support n := by
  intro x hx
  have h1 := h.1 x hx
  have h2 := (Animals.extent h).1
  have h3 := (Animals.extent h).2.2 x hx
  have hp (i : Fin 3) : (x i).toNat ∈ points n := by
    have h4 : x i ≤ x 2 := mono3 h1.2 (show i ≤ 2 from Fin.le_last i)
    rw [points,mem_range]
    omega
  refine mem_filter.mpr ⟨mem_image.mpr ⟨((x 0).toNat,(x 1).toNat,(x 2).toNat),
    mem_product.mpr ⟨hp 0,mem_product.mpr ⟨hp 1,hp 2⟩⟩,?_⟩,h1⟩
  ext i
  fin_cases i <;> simp [Int.toNat_of_nonneg (h1.nn _)]

theorem animals_finite (n : ℕ) : (Animals n).Finite :=
  (support n).powerset.finite_toSet.subset (fun _ hx => mem_powerset.mpr (Animals.subset hx))

/-- A finite connectivity test without ambient graph typeclasses. -/
def CutTest (S : Shape) : Prop := S.Nonempty ∧ ∀ A ∈ S.powerset, A.Nonempty →
    A = S ∨ ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ edge x y

theorem cut_iff (S : Shape) : CutTest S ↔ Solid S := by
  classical
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro p hp x hx hpx y hy
    let A := S.filter p
    have hs : A ⊆ S := filter_subset _ _
    rcases h.2 A (mem_powerset.mpr hs) ⟨x,mem_filter.mpr ⟨hx,hpx⟩⟩ with he | hf
    · exact (mem_filter.mp (show y ∈ A by rw [he]; exact hy)).2
    · obtain ⟨u,hu,v,hv,hnv,he⟩ := hf
      exact False.elim (hnv (mem_filter.mpr ⟨hv,hp u (hs hu) v hv he (mem_filter.mp hu).2⟩))
  · intro h
    refine ⟨h.1,?_⟩
    intro A hA hne
    apply or_iff_not_imp_left.mpr
    intro hne'
    by_contra! hn
    obtain ⟨x,hx⟩ := hne
    have hsub := mem_powerset.mp hA
    have hq : Closed S (fun v => v ∈ A) := by
      intro u _ v hv he hu
      by_contra hn'
      exact hn u hu v hv hn' he
    exact hne' (Finset.Subset.antisymm hsub (fun y hy => h.2 _ hq x (hsub hx) hx y hy))

def pass (n : ℕ) (T : Shape) : Prop :=
  (∑ v ∈ T, mass v) = n ∧ Walls T ∧ CutTest T

instance (n : ℕ) (T : Shape) : Decidable (pass n T) := by
  unfold pass Walls CutTest edge
  infer_instance

def census (n : ℕ) : Finset Shape := (support n).powerset.filter (pass n)

theorem mem_census {n : ℕ} {T : Shape} : T ∈ census n ↔ T ∈ Animals n := by
  rw [census,mem_filter,mem_powerset,pass,cut_iff]
  constructor
  · rintro ⟨ht,hm,hw,hc⟩
    refine ⟨?_,hc,hw,hm⟩
    intro v hv
    have hx := mem_filter.mp (ht hv)
    exact hx.2
  · intro h
    exact ⟨Animals.subset h,h.2.2.2,h.2.2.1,h.2.1⟩

theorem count_finite (n : ℕ) : a n = (census n).card := by
  rw [count, show Animals n = (↑(census n) : Set Shape) by
    ext S; exact mem_census.symm]
  simp

def row (k : ℤ) : V := fun _ => k
def line (S : Shape) (k : ℤ) : Shape := move S (row k)
def price (S : Shape) : ℕ := ∑ v ∈ S, mass v

theorem line_inj (k : ℤ) : Function.Injective (fun v : V => v + row k) :=
  fun _ _ h => add_right_cancel h

theorem mem_line {x : V} {S : Shape} {k : ℤ} :
    x ∈ line S k ↔ ∃ v ∈ S, v + row k = x := move_mem

theorem line_line (S : Shape) (k j : ℤ) : line (line S k) j = line S (k+j) := by
  rw [line,line,move_move]
  rfl

theorem line_zero (S : Shape) : line S 0 = S := move_zero _

theorem mass_line (v : V) (k : ℤ) : mass (v + row k) = mass v := by
  simp [mass,row]

theorem price_line (S : Shape) (k : ℤ) : price (line S k) = price S := by
  unfold price line move
  rw [sum_image (line_inj k).injOn]
  exact sum_congr rfl fun v _ => mass_line v k

theorem Animals.residue {n : ℕ} {S : Shape} (h : S ∈ Animals n) :
    degree S % 3 = n % 3 := by
  have := Animals.weights h
  omega

theorem Animals.pivot {n : ℕ} {S : Shape} (h : S ∈ Animals n) (hn : n%3 ≠ 0) :
    (Diag S).Nonempty := by
  apply card_pos.mp
  have hh := Animals.residue h
  unfold degree at hh
  omega

/-- Connected ordered triples, with no radial floor. -/
def Bare (n : ℕ) (S : Shape) : Prop :=
  (∀ x ∈ S, x 0 ≤ x 1 ∧ x 1 ≤ x 2) ∧ Solid S ∧ price S = n

/-- The origin is the least diagonal vertex. Negative entries are permitted. -/
def Pinned (n : ℕ) : Set Shape :=
  {S | Bare n S ∧ (0 : V) ∈ S ∧ ∀ x ∈ S, x 0 = x 2 → 0 ≤ x 0}

theorem Bare.slide {n : ℕ} {S : Shape} (h : Bare n S) (k : ℤ) : Bare n (line S k) := by
  refine ⟨?_,h.2.1.move_by _,(price_line S k).trans h.2.2⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_line.mp hx
  exact ⟨add_le_add_left (h.1 _ hy).1 _,add_le_add_left (h.1 _ hy).2 _⟩

theorem Animals.pin {n : ℕ} {S : Shape} (h : S ∈ Animals n) (hn : n%3 ≠ 0) :
    ∃ k, line S k ∈ Pinned n := by
  obtain ⟨x,hx,hm⟩ := exists_min_image (Diag S) (fun x => x 0) (Animals.pivot h hn)
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  have hb : Bare n S := ⟨fun v hv => (h.1 _ hv).2,h.2.1,h.2.2.2⟩
  refine ⟨-x 0,hb.slide _,mem_line.mpr ⟨x,hx',?_⟩,?_⟩
  · ext i
    simp [row,diag_eq (h.1 x hx') he i]
  · intro y hy he'
    obtain ⟨v,hv,rfl⟩ := mem_line.mp hy
    simp only [Pi.add_apply,row] at he' ⊢
    have hl : x 0 ≤ v 0 := hm v (mem_filter.mpr ⟨hv,by omega⟩)
    omega

theorem Pinned.floor {n : ℕ} {S : Shape} (h : S ∈ Pinned n) :
    ∃ k, line S k ∈ Animals n := by
  obtain ⟨x,hx,hm⟩ := exists_min_image S (fun x => x 0) h.1.2.1.1
  let k := -x 0
  have hb := h.1.slide k
  have h0 : (0 : V) + row k ∈ line S k := mem_line.mpr ⟨_,h.2.1,rfl⟩
  have h1 : x + row k ∈ line S k := mem_line.mpr ⟨_,hx,rfl⟩
  refine ⟨k,?_,hb.2.1,⟨⟨_,h1,by simp [k,row]⟩,
    ⟨_,h0,by simp [row]⟩,⟨_,h0,by simp [row]⟩⟩,hb.2.2⟩
  intro v hv
  refine ⟨?_,hb.1 v hv⟩
  obtain ⟨y,hy,rfl⟩ := mem_line.mp hv
  have := hm y hy
  change 0 ≤ y 0 + -x 0
  omega

theorem floor_unique {S : Shape} {n : ℕ} (h : S ∈ Animals n) {k : ℤ}
    (h' : line S k ∈ Animals n) : k = 0 := by
  obtain ⟨x,hx,hx0⟩ := h.2.2.1.1
  obtain ⟨y,hy,hy0⟩ := h'.2.2.1.1
  obtain ⟨v,hv,rfl⟩ := mem_line.mp hy
  have h0 := (h.1 v hv).1
  have h1 := (h'.1 (x + row k) (mem_line.mpr ⟨x,hx,rfl⟩)).1
  simp only [Pi.add_apply,row] at hy0 h1
  omega

theorem pin_unique {S : Shape} {n : ℕ} (h : S ∈ Pinned n) {k : ℤ}
    (h' : line S k ∈ Pinned n) : k = 0 := by
  have h1 := h'.2.2 ((0 : V) + row k) (mem_line.mpr ⟨_,h.2.1,rfl⟩) (by simp [row])
  obtain ⟨v,hv,he⟩ := mem_line.mp h'.2.1
  have h0 := congrFun he 0
  have h2 := congrFun he 2
  simp only [Pi.add_apply,Pi.zero_apply,row] at h0 h1 h2
  have h3 := h.2.2 v hv (by omega)
  omega

theorem pin_inj {n : ℕ} {S T : Shape} (hS : S ∈ Animals n) (hT : T ∈ Animals n)
    {x y : ℤ} (he : line S x = line T y) : S = T := by
  have h := congrArg (fun A => line A (-y)) he
  change line (line S x) (-y) = line (line T y) (-y) at h
  rw [line_line,line_line,add_neg_cancel,line_zero] at h
  rw [← h] at hT ⊢
  rw [floor_unique hS hT,line_zero]

theorem count_pinned {n : ℕ} (hn : n%3 ≠ 0) : a n = (Pinned n).ncard := by
  choose t ht using fun S (h : S ∈ Animals n) => Animals.pin h hn
  rw [count]
  refine Set.ncard_congr (fun S h => line S (t S h)) ht
    (fun _ _ hS hT he => pin_inj hS hT he) ?_
  intro T hT
  obtain ⟨y,hy⟩ := Pinned.floor hT
  refine ⟨_,hy,?_⟩
  have hm := ht _ hy
  rw [line_line] at hm ⊢
  rw [pin_unique hT hm,line_zero]

/-- A candidate position with three equal radii. -/
def OnRay (x : V) : Prop := x 0 = x 1 ∧ x 1 = x 2
instance (x : V) : Decidable (OnRay x) := by unfold OnRay; infer_instance
instance (x y : V) : Decidable (edge x y) := by unfold edge; infer_instance

def Free (S : Shape) (d : V) := OnRay d ∧ ∃ x ∈ S, edge x d ∧ ∀ y ∈ S, edge y d → y = x
instance (S : Shape) (d : V) : Decidable (Free S d) := by unfold Free; infer_instance

def tip (x : V) := row (x 1)
/-- Free sites may be occupied or unoccupied. -/
def fan (S : Shape) := (S.image tip).filter (Free S)
def stem (S : Shape) : Shape := S \ fan S

theorem ray_mass {x : V} (h : OnRay x) : mass x = 1 := by
  simp [mass,h.1.trans h.2]

theorem ray_edge {x d : V} (hx : Chamber x) (hd : OnRay d) (he : edge x d) :
    tip x = d ∧ ¬OnRay x ∧ x 0 ≤ d 0 := by
  have hh := hx.2
  unfold OnRay at hd ⊢
  simp only [edge,abs_eq_max_neg] at he
  refine ⟨?_, by omega, by omega⟩
  ext i
  change x 1 = d i
  fin_cases i <;> simp <;> omega

theorem fan_iff {S : Shape} (hi : Inside S) {d : V} : d ∈ fan S ↔ Free S d := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    obtain ⟨x,hx,he,_⟩ := h.2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,(ray_edge (hi _ hx) h.1 he).1⟩,h⟩

theorem fan_on {S : Shape} {d : V} (h : d ∈ fan S) : OnRay d :=
  (mem_filter.mp h).2.1

theorem fan_inside {S : Shape} (hi : Inside S) : Inside (fan S) := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
  exact ⟨(hi _ hx).nn 1, le_rfl, le_rfl⟩

theorem fan_partner {S : Shape} (hi : Inside S) {d : V} (hd : d ∈ fan S) :
    ∃ x ∈ stem S, edge x d ∧ x 0 ≤ d 0 ∧ ∀ y ∈ S, edge y d → y = x := by
  obtain ⟨h, x,hx,he,hu⟩ := (fan_iff hi).mp hd
  obtain ⟨_,hn,h0⟩ := ray_edge (hi _ hx) h he
  exact ⟨x,mem_sdiff.mpr ⟨hx, fun h' => hn (fan_on h')⟩,he,h0,hu⟩

theorem stem_sub (S : Shape) : stem S ⊆ S := sdiff_subset

theorem stem_inside {S : Shape} (hi : Inside S) : Inside (stem S) :=
  fun _ hv => hi _ (stem_sub _ hv)

/-- Altering only diagonal sites leaves all possible one-neighbor sites unchanged. -/
theorem fan_same {S T : Shape} (hi : Inside S) (hj : Inside T)
    (hn : ∀ x, ¬ OnRay x → (x ∈ S ↔ x ∈ T)) : fan S = fan T := by
  have imp (A B : Shape) (ha : Inside A) (hb : Inside B)
      (hk : ∀ x, ¬ OnRay x → (x ∈ A ↔ x ∈ B)) : fan A ⊆ fan B := by
    intro d hd
    obtain ⟨hr,x,hx,he,hu⟩ := (fan_iff ha).mp hd
    refine (fan_iff hb).mpr ⟨hr,x,(hk x (ray_edge (ha _ hx) hr he).2.1).mp hx,he,?_⟩
    intro y hy hy'
    exact hu y ((hk y (ray_edge (hb _ hy) hr hy').2.1).mpr hy) hy'
  exact Finset.Subset.antisymm (imp _ _ hi hj hn) (imp _ _ hj hi fun x h => (hn x h).symm)

theorem fan_stem {S : Shape} (hi : Inside S) : fan (stem S) = fan S := by
  apply fan_same (stem_inside hi) hi
  intro x hx
  exact ⟨fun h => stem_sub _ h,fun h => mem_sdiff.mpr ⟨h,fun hc => hx (fan_on hc)⟩⟩

theorem stem_disjoint (S : Shape) : Disjoint (stem S) (fan S) :=
  Finset.disjoint_left.mpr fun _ hu => (mem_sdiff.mp hu).2

theorem stem_solid {S : Shape} (hi : Inside S) (hc : Solid S) : Solid (stem S) := by
  have hout (x : V) (hx : x ∈ S) (hn : x ∉ stem S) : x ∈ fan S := by
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hx,h⟩)
  constructor
  · obtain ⟨x,hx⟩ := hc.1
    by_cases h : x ∈ stem S
    · exact ⟨x,h⟩
    obtain ⟨v,hv,_⟩ := fan_partner hi (hout x hx h)
    exact ⟨v,hv⟩
  intro p hp x hx hpx y hy
  let q := fun v => (v ∈ stem S ∧ p v) ∨ (v ∈ fan S ∧ ∃ u ∈ stem S, edge u v ∧ p u)
  have hq : Closed S q := by
    intro v hv w hw he hvp
    rcases hvp with ⟨hv',hv''⟩ | ⟨hv',u,hu,he',hu'⟩
    · by_cases hw' : w ∈ stem S
      · exact Or.inl ⟨hw',hp _ hv' _ hw' he hv''⟩
      exact Or.inr ⟨hout w hw hw',v,hv',he,hv''⟩
    · obtain ⟨hr, _,_,_,hf⟩ := (fan_iff hi).mp hv'
      have ew := (hf w hw (edge_symm he)).trans (hf u (stem_sub _ hu) he').symm
      exact Or.inl (ew.symm ▸ (show u ∈ stem S ∧ p u from ⟨hu,hu'⟩))
  rcases hc.2 q hq _ (stem_sub _ hx) (Or.inl ⟨hx,hpx⟩) _ (stem_sub _ hy) with h|h
  · exact h.2
  · exact False.elim ((mem_sdiff.mp hy).2 h.1)

theorem stem_zero {S : Shape} (hi : Inside S) (hz : ∃ x ∈ S, x 0 = 0) :
    ∃ x ∈ stem S, x 0 = 0 := by
  obtain ⟨x,hx,h0⟩ := hz
  by_cases hf : x ∈ fan S
  · obtain ⟨u,hu,_,hle,_⟩ := fan_partner hi hf
    exact ⟨u,hu,le_antisymm (hle.trans_eq h0) (stem_inside hi u hu).1⟩
  exact ⟨_,mem_sdiff.mpr ⟨hx,hf⟩,h0⟩

/-- Every remaining diagonal site has either zero neighbors (the single
point shape) or two neighbors. -/
def Rigid (C : Shape) : Prop :=
  Inside C ∧ Solid C ∧ (∃ x ∈ C, x 0 = 0) ∧ Disjoint C (fan C)

theorem Animals.rigid {n : ℕ} {S : Shape} (h : S ∈ Animals n) : Rigid (stem S) :=
  ⟨stem_inside h.1, stem_solid h.1 h.2.1, stem_zero h.1 h.2.2.1.1,
    by rw [fan_stem h.1]; exact stem_disjoint S⟩

theorem Rigid.inside {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) :
    Inside (C ∪ L) := by
  intro x hx
  exact (mem_union.mp hx).elim (h.1 x) (fun hv => fan_inside h.1 x (hl hv))

theorem Rigid.separate {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) : Disjoint C L :=
  Disjoint.mono_right hl h.2.2.2

theorem Rigid.fan_eq {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) :
    fan (C ∪ L) = fan C := by
  apply fan_same (h.inside hl) h.1
  intro x hx
  exact ⟨fun he => (mem_union.mp he).resolve_right (fun hv => hx (fan_on (hl hv))),
    fun hv => mem_union_left _ hv⟩

theorem Rigid.recover {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) :
    stem (C ∪ L) = C := by
  rw [stem,h.fan_eq hl]
  ext x
  constructor
  · intro hx
    obtain ⟨he,hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp he).resolve_right (fun hv => hn (hl hv))
  · intro hx
    exact mem_sdiff.mpr ⟨mem_union_left _ hx,disjoint_left.mp h.2.2.2 hx⟩

theorem Rigid.size_add {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) :
    price (C ∪ L) = price C + L.card := by
  unfold price
  rw [sum_union (h.separate hl),sum_const_nat (s := L) (m := 1)
    (fun x hx => ray_mass (fan_on (hl hx))),Nat.mul_one]

theorem Rigid.attach {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) : Solid (C ∪ L) := by
  obtain ⟨z,hz⟩ := h.2.1.1
  have hs : C ⊆ C ∪ L := subset_union_left
  have hj : ∀ x ∈ C ∪ L, Linked (C ∪ L) z x := by
    intro x hx
    rcases mem_union.mp hx with hc | hv
    · exact h.2.1.linked hs hz hc
    obtain ⟨u,hu,he,_⟩ := fan_partner h.1 (hl hv)
    have hu' := stem_sub _ hu
    refine (h.2.1.linked hs hz hu').trans ?_
    intro p hp
    exact ⟨hp _ (hs hu') _ hx he, hp _ hx _ (hs hu') (edge_symm he)⟩
  refine ⟨⟨z,hs hz⟩,?_⟩
  intro p hp x hx hpx y hy
  exact (hj y hy p hp).mp ((hj x hx p hp).mpr hpx)

theorem Rigid.walls {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C)
    (hw : L.Nonempty ∨ Walls C) : Walls (C ∪ L) := by
  obtain ⟨z,hz,hz0⟩ := h.2.2.1
  refine ⟨⟨z,mem_union_left _ hz,hz0⟩,?_⟩
  rcases hw with ⟨x,hx⟩ | ⟨_,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
  · have hr := fan_on (hl hx)
    exact ⟨⟨x,mem_union_right _ hx,hr.1⟩,⟨x,mem_union_right _ hx,hr.2⟩⟩
  · exact ⟨⟨x,mem_union_left _ hx,hx'⟩,⟨y,mem_union_left _ hy,hy'⟩⟩

theorem Rigid.complete {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C)
    (hw : L.Nonempty ∨ Walls C) : (C ∪ L) ∈ Animals (price C + L.card) :=
  ⟨h.inside hl,h.attach hl,h.walls hl hw,h.size_add hl⟩

def tips (S : Shape) := S ∩ fan S

theorem split_stem (S : Shape) : stem S ∪ tips S = S := by
  ext x
  simp only [stem,tips,mem_sdiff,mem_union,mem_inter]
  tauto

theorem tips_sub {S : Shape} (hi : Inside S) : tips S ⊆ fan (stem S) := by
  rw [fan_stem hi]
  exact inter_subset_right

theorem size_split {n : ℕ} {S : Shape} (h : S ∈ Animals n) :
    price (stem S) + (tips S).card = n := by
  have hh := (Animals.rigid h).size_add (tips_sub h.1)
  rw [split_stem] at hh
  exact hh.symm.trans h.2.2.2

theorem Rigid.get_tips {C L : Shape} (h : Rigid C) (hl : L ⊆ fan C) :
    tips (C ∪ L) = L := by
  rw [tips,h.fan_eq hl]
  ext x
  constructor
  · intro hx
    obtain ⟨he,hm⟩ := mem_inter.mp hx
    exact (mem_union.mp he).resolve_left (fun hv => disjoint_left.mp h.2.2.2 hv hm)
  · intro hx
    exact mem_inter.mpr ⟨mem_union_right _ hx,hl hx⟩

instance (C : Shape) : Decidable (Walls C) := by unfold Walls; infer_instance

/-- The exact coefficient for one rigid remainder. The zero-tip term
requires contact with all walls even without a new diagonal point. -/
def factor (C : Shape) (n : ℕ) : ℕ :=
  if price C ≤ n ∧ (price C < n ∨ Walls C)
  then (fan C).card.choose (n - price C) else 0

theorem Rigid.fiber {C : Shape} (h : Rigid C) (n : ℕ) :
    ((census n).filter (fun S => stem S = C)).card = factor C n := by
  have ok (S : Shape) (hS : S ∈ census n) :
      price (stem S) ≤ n ∧ (price (stem S) < n ∨ Walls (stem S)) := by
    have ha := mem_census.mp hS
    have hn := size_split ha
    refine ⟨by omega,?_⟩
    rcases eq_or_ne (tips S) ∅ with he | he
    · have hm := split_stem S
      rw [he,union_empty] at hm
      exact Or.inr (hm.symm ▸ ha.2.2.1)
    · have := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      exact Or.inl (by omega)
  unfold factor
  split
  next hq =>
    rw [← card_powersetCard]
    refine card_bij (fun S _ => tips S) ?_ ?_ ?_
    · intro S hs
      obtain ⟨hm,hc⟩ := mem_filter.mp hs
      have ha := mem_census.mp hm
      have hn := size_split ha
      rw [← hc]
      exact mem_powersetCard.mpr ⟨tips_sub ha.1,by omega⟩
    · intro S hs T ht he
      have hx := (mem_filter.mp hs).2
      have hy := (mem_filter.mp ht).2
      exact (split_stem S).symm.trans ((congrArg₂ (· ∪ ·) (hx.trans hy.symm) he).trans
        (split_stem T))
    · intro L hL
      obtain ⟨hl,hk⟩ := mem_powersetCard.mp hL
      have hw : L.Nonempty ∨ Walls C := by
        rcases hq.2 with hlt|hw
        · exact Or.inl (card_pos.mp (by omega))
        exact Or.inr hw
      have hval := h.complete hl hw
      rw [show price C + L.card = n by omega] at hval
      exact ⟨C ∪ L,mem_filter.mpr ⟨mem_census.mpr hval,h.recover hl⟩, h.get_tips hl⟩
  next hn =>
    by_contra hne
    obtain ⟨S,hS⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hm,hc⟩ := mem_filter.mp hS
    exact hn (hc ▸ ok S hm)

instance (C : Shape) : Decidable (CutTest C) := by unfold CutTest; infer_instance

/-- A finite list of possible remainders, shared between weight classes. -/
def pool (m : ℕ) : Finset Shape :=
  (support m).powerset.filter fun C =>
    (∀ x ∈ C, 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2) ∧ CutTest C ∧
    (∃ x ∈ C, x 0 = 0) ∧ Disjoint C (fan C)

theorem pool_iff {m : ℕ} {C : Shape} : C ∈ pool m ↔ C ⊆ support m ∧ Rigid C := by
  rw [pool,mem_filter,mem_powerset,cut_iff]
  rfl

theorem support_le {n m : ℕ} (h : n ≤ m) : support n ⊆ support m := by
  have hp : points n ⊆ points m := fun i hi =>
    mem_range.mpr (by have he := mem_range.mp hi; omega)
  intro v hv
  obtain ⟨ht,hv⟩ := mem_filter.mp hv
  obtain ⟨⟨x,y,z⟩,hxyz,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hyz⟩ := mem_product.mp hxyz
  obtain ⟨hy,hz⟩ := mem_product.mp hyz
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y,z),mem_product.mpr
    ⟨hp hx,mem_product.mpr ⟨hp hy,hp hz⟩⟩,rfl⟩,hv⟩

theorem coefficient {n m : ℕ} (hn : n ≤ m) : a n = ∑ C ∈ pool m, factor C n := by
  have h : Set.MapsTo stem ↑(census n) ↑(pool m) := by
    intro S hS
    have hs := mem_census.mp hS
    exact pool_iff.mpr ⟨(stem_sub S).trans ((Animals.subset hs).trans (support_le hn)),
      Animals.rigid hs⟩
  rw [count_finite,card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun C hc => (pool_iff.mp hc).2.fiber n

end PolyCensus377335

theorem OMA.solution : OMA.R_oeis_a377335_R2.H1 := by
  intro n m h
  exact PolyCensus377335.coefficient h
