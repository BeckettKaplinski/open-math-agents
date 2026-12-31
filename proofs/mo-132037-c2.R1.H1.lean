import OMAReductions.R_mo_132037_c2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Source: https://mathoverflow.net/questions/132037
-- Credit: @max-otc
-- Credit: @MonMothma1ABY

namespace Smith132037
noncomputable section
open Classical OMA.S_mo_132037_c2
open scoped Topology

abbrev F := ZMod 2
abbrev C (K X : Type) [CommRing K] := List X →₀ K

variable {K X Y Z : Type} [CommRing K]

def e (l : List X) : C K X := Finsupp.single l 1

def lin {M : Type} [AddCommGroup M] [Module K M] (f : List X → M) :
    C K X →ₗ[K] M := Finsupp.linearCombination K f

@[simp] lemma lin_e {M : Type} [AddCommGroup M] [Module K M] (f : List X → M)
    (l : List X) : lin (K := K) f (e l) = f l := by
  simp [lin, e]

def On (P : List X → Prop) (x : C K X) := ∀ l, x l ≠ 0 → P l

variable {P Q : List X → Prop} {x y : C K X}

lemma On.weaken (h : On P x) (f : ∀ l, P l → Q l) : On Q x :=
  fun l hl => f l (h l hl)

lemma On.both (h : On P x) (g : On Q x) : On (fun l => P l ∧ Q l) x :=
  fun l hl => ⟨h l hl, g l hl⟩

lemma On.zero : On P (0 : C K X) := fun _ h => (h rfl).elim

lemma On.atom {l : List X} (h : P l) : On P (e l : C K X) := by
  intro m hm
  by_cases a : l = m
  · exact a ▸ h
  · exact (hm (by simp [e, a])).elim

lemma On.add (a : On P x) (b : On P y) : On P (x + y) := by
  intro l hl
  by_contra h
  have hx : x l = 0 := by by_contra hn; exact h (a l hn)
  have hy : y l = 0 := by by_contra hn; exact h (b l hn)
  exact hl (by simp [hx, hy])

lemma On.sub (a : On P x) (b : On P y) : On P (x - y) := by
  intro l hl
  by_contra h
  have hx : x l = 0 := by by_contra hn; exact h (a l hn)
  have hy : y l = 0 := by by_contra hn; exact h (b l hn)
  exact hl (by simp [hx, hy])

lemma On.smul (a : On P x) (k : K) : On P (k • x) := by
  intro l hl
  apply a l
  intro h
  exact hl (by simp [h])

lemma On.ind {T : C K X → Prop} (hx : On P x) (hz : T 0)
    (ha : ∀ a b, T a → T b → T (a + b))
    (hs : ∀ l, P l → ∀ k : K, T (k • e l)) : T x := by
  have hsum (s : Finset (List X)) (h : s ⊆ x.support) :
      T (∑ l ∈ s, Finsupp.single l (x l)) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert a s ha' ih =>
      rw [Finset.sum_insert ha']
      apply ha
      · simpa [e, Finsupp.smul_single] using
          hs a (hx a (Finsupp.mem_support_iff.mp (h (by simp)))) (x a)
      · exact ih (fun l hl => h (Finset.mem_insert_of_mem hl))
  have out : T (x.sum Finsupp.single) := hsum x.support (Finset.Subset.refl _)
  rwa [Finsupp.sum_single] at out

lemma On.map {Q : List Y → Prop} (hx : On P x) (g : C K X →ₗ[K] C K Y)
    (h : ∀ l, P l → On Q (g (e l))) : On Q (g x) :=
  hx.ind (T := fun z => On Q (g z)) (by rw [map_zero]; exact .zero)
    (by intro a b u v; rw [map_add]; exact u.add v)
    (by intro l hl k; rw [map_smul]; exact (h l hl).smul k)

lemma On.eq {M : Type} [AddCommGroup M] [Module K M] (hx : On P x)
    (g h : C K X →ₗ[K] M) (a : ∀ l, P l → g (e l) = h (e l)) : g x = h x :=
  hx.ind (T := fun z => g z = h z) (by simp)
    (by intro i j u v; rw [map_add, map_add, u, v])
    (by intro l hl k; rw [map_smul, map_smul, a l hl])

lemma allOn (x : C K X) : On (fun _ => True) x := fun _ _ => trivial

def cone (v : X) : C K X →ₗ[K] C K X := lin fun l => e (v :: l)
def push (f : X → Y) : C K X →ₗ[K] C K Y := lin fun l => e (l.map f)

@[simp] lemma cone_e (v : X) (l : List X) : cone v (e l : C K X) = e (v :: l) :=
  lin_e _ _
@[simp] lemma push_e (f : X → Y) (l : List X) :
    push f (e l : C K X) = e (l.map f) := lin_e _ _

def bd : List X → C K X
  | [] => 0
  | v :: l => e l - cone v (bd l)

def D : C K X →ₗ[K] C K X := lin bd

@[simp] lemma d_nil : D (e [] : C K X) = 0 := lin_e _ _
lemma d_cons (v : X) (l : List X) :
    D (e (v :: l) : C K X) = e l - cone v (D (e l)) := by
  simp only [D, lin_e, bd]

lemma d_cone (v : X) (x : C K X) : D (cone v x) = x - cone v (D x) := by
  refine (allOn x).eq (D.comp (cone v)) (LinearMap.id - (cone v).comp D) ?_
  intro l _
  simp [d_cons]

lemma dd (x : C K X) : D (D x) = 0 := by
  apply (allOn x).eq (D.comp D) 0
  intro l _
  change D (D (e l : C K X)) = 0
  induction l with
  | nil => simp
  | cons v l ih => rw [d_cons, map_sub, d_cone, ih]; simp

lemma push_cone (f : X → Y) (v : X) (x : C K X) :
    push f (cone v x) = cone (f v) (push f x) := by
  apply (allOn x).eq ((push f).comp (cone v)) ((cone (f v)).comp (push f))
  intro l _
  simp

lemma d_push (f : X → Y) (x : C K X) : D (push f x) = push f (D x) := by
  apply (allOn x).eq (D.comp (push f)) ((push f).comp D)
  intro l _
  change D (push f (e l : C K X)) = push f (D (e l))
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [push_e] at ih
    rw [push_e, List.map_cons, d_cons, ih, d_cons, map_sub, push_cone, push_e]

lemma push_push (g : Y → Z) (f : X → Y) (x : C K X) :
    push g (push f x) = push (g ∘ f) x := by
  apply (allOn x).eq ((push g).comp (push f)) (push (g ∘ f))
  intro l _
  simp

lemma push_fix (f : X → X) (h : On (fun l => ∀ a ∈ l, f a = a) x) :
    push f x = x := by
  apply h.eq (push f) LinearMap.id
  intro l hl
  have he : l.map f = l.map id := by apply List.map_congr_left; exact hl
  rw [push_e, he, List.map_id]
  rfl

def vs (l : List X) : Set X := {a | a ∈ l}
@[simp] lemma vs_map (f : X → Y) (l : List X) : vs (l.map f) = f '' vs l := by
  ext a
  simp [vs]

lemma faces (l : List X) :
    On (fun m => vs m ⊆ vs l ∧ m.length + 1 = l.length) (D (e l : C K X)) := by
  induction l with
  | nil => rw [d_nil]; exact .zero
  | cons v l ih =>
    rw [d_cons]
    refine On.sub (.atom ⟨fun a ha => List.mem_cons_of_mem _ ha, rfl⟩) ?_
    refine On.map ih (cone v) ?_
    intro m hm
    rw [cone_e]
    refine .atom ⟨?_, congrArg Nat.succ hm.2⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons_of_mem _ (hm.1 h)

def Good (S : Set (Set X)) (l : List X) := vs l = ∅ ∨ vs l ∈ S
def Down (S : Set (Set X)) := ∀ s ∈ S, ∀ t : Set X, t ⊆ s → t.Nonempty → t ∈ S
variable {S : Set (Set X)}

lemma Good.subset (hs : Down S) {l m : List X} (h : Good S l) (hm : vs m ⊆ vs l) :
    Good S m := by
  by_cases a : vs m = ∅
  · exact .inl a
  have b := Set.nonempty_iff_ne_empty.mpr a
  exact .inr (hs _ (h.resolve_left (b.mono hm).ne_empty) _ hm b)

lemma On.d (hs : Down S) (h : On (Good S) x) : On (Good S) (D x) :=
  h.map _ fun l hl => (faces l).weaken fun _ hm => Good.subset hs hl hm.1

def cut (P : List X → Prop) : C K X →ₗ[K] C K X :=
  lin fun l => if P l then e l else 0

lemma cut_apply (P : List X → Prop) (x : C K X) (l : List X) :
    cut P x l = if P l then x l else 0 := by
  apply (allOn x).ind (T := fun z => cut P z l = if P l then z l else 0)
  · simp
  · intro a b ha hb
    by_cases h : P l <;> simp [ha, hb, h]
  · intro m _ k
    by_cases h : m = l
    · subst m; by_cases hp : P l <;> simp [cut, hp]
    · by_cases hp : P m <;> rw [map_smul, cut, lin_e] <;> simp [hp, e, h]

lemma cut_on (P : List X → Prop) (x : C K X) : On P (cut P x) := by
  intro l hl
  by_contra h
  exact hl (by simp [cut_apply, h])

def part (n : ℕ) : C K X →ₗ[K] C K X := cut (fun l => l.length = n)

lemma d_part (n : ℕ) (x : C K X) : D (part (n+1) x) = part n (D x) := by
  apply (allOn x).eq (D.comp (part (n+1))) ((part n).comp D)
  intro l _
  have ev : part (n+1) (e l : C K X) = if l.length = n+1 then e l else 0 := by
    rw [part, cut, lin_e]
    by_cases h : l.length = n+1 <;> simp [h]
  simp only [LinearMap.comp_apply, ev]
  apply Finsupp.ext; intro m
  rw [part, cut_apply]
  by_cases h : l.length = n + 1
  · rw [if_pos h]
    split
    · rfl
    · by_contra hh
      rename_i hn
      exact hn (Nat.succ.inj ((faces l m hh).2.trans h))
  · rw [if_neg h, map_zero]
    split
    · rename_i hn
      by_contra hh
      exact h ((faces l m (Ne.symm hh)).2.symm.trans (congrArg Nat.succ hn))
    · rfl


def Gr (S : Set (Set X)) (n : ℕ) (x : C K X) :=
  On (fun l => Good S l ∧ l.length = n) x

def ExactAt (S : Set (Set X)) (n : ℕ) :=
  ∀ x : C F X, Gr S n x → D x = 0 → ∃ y, Gr S (n+1) y ∧ D y = x

lemma grade {n : ℕ} (h : Gr S n x) : part n x = x := by
  apply Finsupp.ext; intro l
  rw [part, cut_apply]
  split
  · rfl
  · rename_i hn
    exact (show x l = 0 by by_contra a; exact hn (h l a).2).symm

lemma project {n : ℕ} (h : On (Good S) x) : Gr S n (part n x) := by
  intro l hl
  refine ⟨h l ?_, cut_on _ _ _ hl⟩
  intro a
  exact hl (by simp [part, cut_apply, a])

lemma Gr.d {n : ℕ} (hs : Down S) (h : Gr S (n+1) x) : Gr S n (D x) := by
  unfold Gr at *
  refine On.map h D ?_
  intro l hl
  exact (faces l).weaken fun _ hm =>
    ⟨Good.subset hs hl.1 hm.1, Nat.succ.inj (hm.2.trans hl.2)⟩

lemma twice (x : C F X) : x + x = 0 := by
  apply Finsupp.ext; intro l
  exact CharTwo.add_self_eq_zero _

section Smith

structure Invol (S : Set (Set X)) where
  t : X → X
  sq : Function.Involutive t
  down : Down S
  stable : ∀ s ∈ S, t '' s ∈ S
  rigid : ∀ s ∈ S, t '' s = s → ∀ v ∈ s, t v = v

namespace Invol
variable (A : Invol S)
def fixed (l : List X) := ∀ v ∈ l, A.t v = v
def rho (x : C F X) := x + push A.t x

lemma turn (l : List X) : (l.map A.t).map A.t = l := by
  rw [List.map_map, A.sq.comp_self, List.map_id]

lemma coeff (x : C F X) (l : List X) : push A.t x l = x (l.map A.t) := by
  apply (allOn x).ind (T := fun y => push A.t y l = y (l.map A.t))
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro m _ k
    rw [map_smul, push_e]
    have h : m.map A.t = l ↔ m = l.map A.t :=
      ⟨fun a => by rw [← a, A.turn], fun a => by rw [a, A.turn]⟩
    simp [e, Finsupp.single_apply, h]

lemma rho_inv (x : C F X) : push A.t (A.rho x) = A.rho x := by
  apply Finsupp.ext; intro l
  rw [A.coeff]
  simp [rho, A.coeff, A.turn, add_comm]

lemma rho_d (x : C F X) : D (A.rho x) = A.rho (D x) := by
  rw [rho, map_add, d_push]; rfl

lemma rho_fixed (x : C F X) (l : List X) (h : A.fixed l) : A.rho x l = 0 := by
  have hi : l.map A.t = l.map id := by apply List.map_congr_left; exact h
  have hh : l.map A.t = l := hi.trans (List.map_id l)
  simp [rho, A.coeff, hh, CharTwo.add_self_eq_zero]

lemma good {l : List X} (h : Good S l) : Good S (l.map A.t) := by
  unfold Good
  rw [vs_map]
  rcases h with h | h
  · left; rw [h, Set.image_empty]
  · exact .inr (A.stable _ h)

lemma rg {n : ℕ} {x : C F X} (h : Gr S n x) : Gr S n (A.rho x) := by
  unfold Gr at *
  apply h.add
  refine On.map h (push A.t) ?_
  intro l hl
  rw [push_e]
  exact .atom ⟨A.good hl.1, (List.length_map ..).trans hl.2⟩

lemma splitInv {n : ℕ} {x : C F X} (h : Gr S n x) (hi : push A.t x = x) :
    ∃ a b, Gr S n a ∧ On A.fixed a ∧ Gr S n b ∧ x = a + A.rho b := by
  let p := fun l : List X => WellOrderingRel l (l.map A.t)
  have hc (q : List X → Prop) : Gr S n (cut q x) := by
    intro l hl
    exact h l (fun a => hl (by simp [cut_apply, a]))
  refine ⟨cut A.fixed x, cut p x, hc _, cut_on _ _, hc _, ?_⟩
  apply Finsupp.ext; intro l
  by_cases hl : A.fixed l
  · rw [Finsupp.add_apply, A.rho_fixed _ _ hl, add_zero, cut_apply, if_pos hl]
  have ne : l ≠ l.map A.t := by
    intro he
    have hs : ∀ v ∈ l, A.t v = v := by
      clear hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.cons.injEq] at he
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact he.1.symm
        · exact ih he.2 _ hv
    exact hl hs
  have hh : x (l.map A.t) = x l := by rw [← A.coeff, hi]
  rcases trichotomous_of WellOrderingRel l (l.map A.t) with lt | eq | gt
  · simp [rho, A.coeff, cut_apply, hl, p, A.turn, lt, asymm_of WellOrderingRel lt]
  · exact (ne eq).elim
  · simp [rho, A.coeff, cut_apply, hl, p, A.turn, gt, asymm_of WellOrderingRel gt, hh]

lemma apex [Nonempty X] : ∃ a : Set X → X, ∀ s ∈ S,
    s.Nonempty → a s ∈ s ∧ a (A.t '' s) = A.t (a s) := by
  let b := fun s : Set X => if h : s.Nonempty then h.choose else Classical.arbitrary X
  have hb (s : Set X) (h : s.Nonempty) : b s ∈ s := by simp [b, h, h.choose_spec]
  refine ⟨fun s => if WellOrderingRel (A.t '' s) s then A.t (b (A.t '' s)) else b s, ?_⟩
  intro s hs hn
  have hh : A.t '' (A.t '' s) = s := by
    rw [Set.image_image]
    change (A.t ∘ A.t) '' s = s
    rw [A.sq.comp_self, Set.image_id]
  have hm : A.t (b (A.t '' s)) ∈ s := by
    have hmem := Set.mem_image_of_mem A.t (hb _ (hn.image A.t))
    rwa [hh] at hmem
  beta_reduce
  rw [hh]
  rcases trichotomous_of WellOrderingRel s (A.t '' s) with h | h | h
  · rw [if_neg (asymm_of WellOrderingRel h), if_pos h]
    exact ⟨hb s hn, rfl⟩
  · simp only [← h, if_neg (irrefl_of WellOrderingRel s)]
    exact ⟨hb s hn, (A.rigid _ hs h.symm _ (hb s hn)).symm⟩
  · rw [if_pos h, if_neg (asymm_of WellOrderingRel h)]
    exact ⟨hm, (A.sq _).symm⟩

-- K is the carrier homotopy. The residual map on a simplex is cone ∘ D.
def carrier (a : Set X → X) : ℕ → C F X →ₗ[F] C F X
  | 0 => 0
  | n+1 => lin fun l => cone (a (vs l)) (e l - carrier a n (D (e l)))

def remap (a : Set X → X) (n : ℕ) (x : C F X) :=
  x - D (carrier a (n+1) x) - carrier a n (D x)

lemma remap_e (a : Set X → X) (n : ℕ) (l : List X) :
    remap a n (e l) = cone (a (vs l)) (D (e l - carrier a n (D (e l)))) := by
  unfold remap
  rw [carrier, lin_e, d_cone]
  abel

lemma remap_d (a : Set X → X) (n : ℕ) (x : C F X) :
    D (remap a (n+1) x) = remap a n (D x) := by
  simp only [remap, map_sub, dd, map_zero, sub_zero]

lemma remap_high (a : Set X → X) (n : ℕ) (l : List X)
    (hl : l.length = n+1) (hc : (vs l).ncard < n+1) : remap a n (e l) = 0 := by
  induction n generalizing l with
  | zero =>
    have fin : (vs l).Finite := List.finite_toSet l
    have hn : (vs l).Nonempty := by
      cases l with
      | nil => simp at hl
      | cons v l => exact ⟨v, by simp [vs]⟩
    have hp := (Set.ncard_pos fin).mpr hn
    omega
  | succ n ih =>
    have fin : (vs l).Finite := List.finite_toSet l
    let B : C F X →ₗ[F] C F X :=
      LinearMap.id - D.comp (carrier a (n+1)) - (carrier a n).comp D
    have hb (z : C F X) : B z = remap a n z := rfl
    have he : B (D (e l)) = cone (a (vs l)) (D (B (D (e l)))) := by
      apply (faces l).eq B ((cone (a (vs l))).comp (D.comp B))
      intro m hm
      change B (e m) = cone _ (D (B (e m)))
      rw [hb]
      by_cases heq : vs m = vs l
      · rw [remap_e, heq, d_cone, dd, map_zero, sub_zero]
      · have lt : (vs m).ncard < n+1 := by
          by_contra! hn
          exact heq (Set.eq_of_subset_of_ncard_le hm.1 (by omega) fin)
        rw [ih m (Nat.succ.inj (hm.2.trans hl)) lt, map_zero, map_zero]
    simp only [hb] at he
    have dh : D (remap a n (D (e l))) = 0 := by simp [remap, dd]
    rw [dh, map_zero] at he
    rw [remap_e, map_sub]
    have hz : D (e l : C F X) - D (carrier a (n+1) (D (e l))) = 0 := by
      simpa only [remap, dd, map_zero, sub_zero] using he
    rw [hz, map_zero]


lemma carrier_spec (a : Set X → X)
    (ha : ∀ s ∈ S, s.Nonempty → a s ∈ s ∧ a (A.t '' s) = A.t (a s))
    (n : ℕ) (l : List X) (hl : Good S l) (hn : l.length = n) :
    On (fun m => vs m ⊆ vs l ∧ m.length = n+1) (carrier a n (e l)) ∧
    carrier a n (push A.t (e l)) = push A.t (carrier a n (e l)) := by
  induction n generalizing l with
  | zero => simp only [carrier, LinearMap.zero_apply, map_zero]; exact ⟨.zero, trivial⟩
  | succ n ih =>
    have ne : (vs l).Nonempty := by
      cases l with
      | nil => simp at hn
      | cons v l => exact ⟨v, by simp [vs]⟩
    obtain ⟨hav, he⟩ := ha _ (hl.resolve_left ne.ne_empty) ne
    have hi (m : List X) (hm : vs m ⊆ vs l ∧ m.length + 1 = l.length) :=
      ih m (Good.subset A.down hl hm.1) (Nat.succ.inj (hm.2.trans hn))
    constructor
    · rw [carrier, lin_e]
      have hy : On (fun m => vs m ⊆ vs l ∧ m.length = n+1)
          (e l - carrier a n (D (e l))) := by
        refine On.sub (.atom ⟨Set.Subset.rfl, hn⟩) ?_
        refine On.map (faces l) (carrier a n) ?_
        exact fun m hm => (hi m hm).1.weaken fun _ hp => ⟨hp.1.trans hm.1, hp.2⟩
      refine On.map hy (cone (a (vs l))) ?_
      intro m hm
      rw [cone_e]
      refine .atom ⟨?_, congrArg Nat.succ hm.2⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact hav
      · exact hm.1 h
    · have hcomm : carrier a n (push A.t (D (e l))) = push A.t (carrier a n (D (e l))) :=
        (faces l).eq ((carrier a n).comp (push A.t)) ((push A.t).comp (carrier a n))
          fun m hm => (hi m hm).2
      rw [push_e, carrier, lin_e, lin_e, vs_map, he, push_cone]
      simp only [← push_e]
      rw [d_push, hcomm]
      have hp : push A.t (e l - carrier a n (D (e l))) =
          push A.t (e l) - push A.t (carrier a n (D (e l))) := by
        rw [map_sub]
      rw [hp]

def Paired (n : ℕ) := ∀ x : C F X, Gr S n x → D (A.rho x) = 0 →
  ∃ w, Gr S (n+1) w ∧ D (A.rho w) = A.rho x

lemma high [Nonempty X] (N : ℕ) (hb : ∀ s ∈ S, s.ncard ≤ N)
    (n : ℕ) (hn : N ≤ n) : A.Paired (n+1) := by
  obtain ⟨a, ha⟩ := A.apex
  intro x hx hc
  let L := carrier a (n+1)
  have hh (l : List X) (hl : Good S l ∧ l.length = n+1) :=
    A.carrier_spec a ha _ l hl.1 hl.2
  refine ⟨L x, ?_, ?_⟩
  · refine On.map hx L ?_
    intro l hl
    exact (hh l hl).1.weaken fun _ hm => ⟨Good.subset A.down hl.1 hm.1, hm.2⟩
  · have he : L (push A.t x) = push A.t (L x) :=
      On.eq hx (L.comp (push A.t)) ((push A.t).comp L) fun l hl => (hh l hl).2
    have hz : A.rho (L x) = L (A.rho x) := by rw [rho, rho, map_add, he]
    have hr : remap a n (A.rho x) = 0 := by
      have hmap : ∀ y : C F X, remap a n y =
          ((LinearMap.id - D.comp L - (carrier a n).comp D :
            C F X →ₗ[F] C F X)) y := fun y => rfl
      rw [hmap]
      refine On.eq (A.rg hx) (LinearMap.id - D.comp L - (carrier a n).comp D) 0 ?_
      intro l hl
      apply remap_high a n l hl.2
      rcases hl.1 with h | h
      · simp [h]
      · exact Nat.lt_succ_of_le ((hb _ h).trans hn)
    rw [hz]
    have hm : A.rho x - D (L (A.rho x)) = 0 := by
      simpa only [remap, hc, map_zero, sub_zero, L] using hr
    exact (sub_eq_zero.mp hm).symm

lemma liftInv (n : ℕ) (hex : ExactAt S n) (ih : A.Paired (n+1))
    (x : C F X) (hx : Gr S n x) (hc : D x = 0) (hi : push A.t x = x) :
    ∃ a b, Gr S (n+1) a ∧ On A.fixed a ∧ Gr S (n+1) b ∧ x = D a + D (A.rho b) := by
  obtain ⟨y, hy, he⟩ := hex x hx hc
  obtain ⟨w, hw, hd⟩ := ih y hy (by rw [A.rho_d, he, rho, hi, twice])
  have hg : Gr S (n+1) (y - D w) := On.sub hy (Gr.d A.down hw)
  have hin : push A.t (y - D w) = y - D w := by
    have hz : A.rho (y - D w) = 0 := by
      rw [A.rho_d] at hd
      unfold rho at hd ⊢
      rw [map_sub, sub_add_sub_comm, hd, sub_self]
    exact add_left_cancel (hz.trans (twice _).symm)
  obtain ⟨a,b,ha,hf,hb,hab⟩ := A.splitInv hg hin
  refine ⟨a,b,ha,hf,hb,?_⟩
  rw [← map_add, ← hab, map_sub, dd, sub_zero, he]

lemma descend (n : ℕ) (hex : ExactAt S n) (ih : A.Paired (n+1)) : A.Paired n := by
  intro x hx hc
  obtain ⟨a,b,_,hf,hb,he⟩ := A.liftInv n hex ih _ (A.rg hx) hc (A.rho_inv x)
  refine ⟨b,hb,?_⟩
  have hd : On A.fixed (D a) := hf.map _ fun l hl =>
    (faces l).weaken fun _ hm v hv => hl v (hm.1 hv)
  apply Finsupp.ext; intro l
  by_cases h : A.fixed l
  · rw [A.rho_d, A.rho_fixed _ _ h, A.rho_fixed _ _ h]
  · have ha : D a l = 0 := by by_contra hn; exact h (hd l hn)
    have eq := congrArg (fun z : C F X => z l) he
    simpa only [Finsupp.add_apply,ha,zero_add] using eq.symm

lemma smith [Nonempty X] (N : ℕ) (hb : ∀ s ∈ S, s.ncard ≤ N)
    (hex : ∀ n, ExactAt S n) (n : ℕ) (x : C F X)
    (hx : Gr S n x) (hf : On A.fixed x) (hc : D x = 0) :
    ∃ y, Gr S (n+1) y ∧ On A.fixed y ∧ D y = x := by
  have aux (k m : ℕ) (hm : N ≤ m+k) : A.Paired (m+1) := by
    induction k generalizing m with
    | zero => exact A.high N hb m hm
    | succ k ih => exact A.descend _ (hex _) (ih (m+1) (by omega))
  obtain ⟨a,b,ha,hf',_,he⟩ :=
    A.liftInv n (hex n) (aux N n (by omega)) _ hx hc (push_fix _ hf)
  refine ⟨a,ha,hf',?_⟩
  have hd : On A.fixed (D a) := hf'.map _ fun l hl =>
    (faces l).weaken fun _ hm v hv => hl v (hm.1 hv)
  apply Finsupp.ext; intro l
  by_cases h : A.fixed l
  · rw [he, Finsupp.add_apply, A.rho_d, A.rho_fixed _ _ h, add_zero]
  · have h1 : D a l = 0 := by by_contra hn; exact h (hd l hn)
    have h2 : x l = 0 := by by_contra hn; exact h (hf l hn)
    rw [h1, h2]

end Invol
end Smith


section Prism
variable (f g : X → Y)

def prismAux : List X → C K Y
  | [] => 0
  | v :: l => cone (f v) (e ((v :: l).map g) - prismAux l)

def prism : C K X →ₗ[K] C K Y := lin (prismAux f g)

lemma prism_cone (v : X) (x : C K X) :
    prism f g (cone v x) = cone (f v) (push g (cone v x) - prism f g x) := by
  have h := (allOn x).eq ((prism f g).comp (cone v))
    ((cone (f v)).comp ((push g).comp (cone v) - prism f g)) (by
      intro l _
      simp [prism, prismAux])
  exact h

lemma d_prism (x : C K X) :
    D (prism f g x) = push g x - push f x - prism f g (D x) := by
  refine (allOn x).eq (D.comp (prism f g))
    (push g - push f - (prism f g).comp D) ?_
  intro l _
  change D (prism f g (e l : C K X)) =
    push g (e l) - push f (e l) - prism f g (D (e l))
  induction l with
  | nil => simp [prism, prismAux]
  | cons v l ih =>
    rw [← cone_e]
    simp only [prism_cone, d_cone, map_sub, d_push, ih, push_cone]
    abel

lemma prism_on (l : List X) :
    On (fun m => vs m ⊆ f '' vs l ∪ g '' vs l) (prism f g (e l : C K X)) := by
  induction l with
  | nil => simp only [prism, lin_e, prismAux]; exact .zero
  | cons v l ih =>
    rw [← cone_e, prism_cone, cone_e, push_e]
    have hs : vs l ⊆ vs (v :: l) := fun _ h => List.mem_cons_of_mem v h
    have hy : On (fun m => vs m ⊆ f '' vs (v :: l) ∪ g '' vs (v :: l))
        (e ((v :: l).map g) - prism f g (e l : C K X)) := by
      refine On.sub (.atom ?_) (ih.weaken fun _ h => h.trans
        (Set.union_subset_union (Set.image_mono hs) (Set.image_mono hs)))
      rw [vs_map]
      exact Set.subset_union_right
    refine On.map hy (cone (f v)) ?_
    intro m hm
    rw [cone_e]
    apply On.atom
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact .inl ⟨v, by simp [vs], rfl⟩
    · exact hm h

end Prism

open Filter

def Fills (P : List X → Prop) (x : C F X) := ∃ y, On P y ∧ D y = x

lemma cone_fill {x : C F X} (hx : On P x) (hd : D x = 0) (v : X)
    (h : ∀ l, P l → Q (v :: l)) : Fills Q x := by
  refine ⟨cone v x, hx.map _ ?_, by simp [d_cone, hd]⟩
  intro l hl
  rw [cone_e]
  exact .atom (h l hl)

lemma walk {x : C F X} (hx : D x = 0) (f : unitInterval → X → Y)
    (Q : List Y → Prop)
    (step : ∀ t, ∀ᶠ u in 𝓝 t, ∀ l ∈ x.support, ∀ m,
      vs m ⊆ f t '' vs l ∪ f u '' vs l → Q m)
    (last : Fills Q (push (f 1) x)) : Fills Q (push (f 0) x) := by
  let B := {t | Fills Q (push (f t) x)}
  have h (t : unitInterval) : ∀ᶠ u in 𝓝 t, (t ∈ B ↔ u ∈ B) := by
    filter_upwards [step t] with u hu
    let w := prism (f t) (f u) x
    have hw : On Q w := (show On (fun l => l ∈ x.support) x from
      fun _ a => Finsupp.mem_support_iff.mpr a).map _ fun l hl =>
        (prism_on _ _ l).weaken (hu l hl)
    have hd : D w = push (f u) x - push (f t) x := by simp [w, d_prism, hx]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y+w, hy.add hw, by rw [map_add, he, hd]; abel⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y-w, hy.sub hw, by rw [map_sub, he, hd]; abel⟩
  have hc : IsClopen B := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht => (h t).mono fun _ hu a => ht (hu.mpr a)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (h t).mono fun _ hu => hu.mp ht
  exact (show (0 : unitInterval) ∈ B by rw [hc.eq_univ ⟨1,last⟩]; trivial)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Small (s : Set E) (r : ℝ) (l : List E) :=
  vs l ⊆ s ∧ ∀ a ∈ vs l, ∀ b ∈ vs l, dist a b < r

lemma small_fill {s : Set E} (hs : Convex ℝ s) {r : ℝ} (hr : 0 < r)
    (a : E) (ha : a ∈ s) {x : C F E} (hx : On (Small s r) x) (hd : D x = 0) :
    Fills (Small s r) x := by
  let f := fun (t : unitInterval) (b : E) => (1 - (t : ℝ)) • b + (t : ℝ) • a
  have mem (t : unitInterval) (b : E) (hb : b ∈ s) : f t b ∈ s :=
    hs hb ha (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have near (t : unitInterval) (b c : E) (h : dist b c < r) :
      dist (f t b) (f t c) < r := by
    unfold f
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg
      (sub_le_self _ t.property.1)) h
  have h0 : push (f 0) x = x := push_fix _ fun l _ v _ => by simp [f]
  rw [← h0]
  apply walk hd f
  · intro t
    apply (eventually_all_finset _).mpr
    intro l hl
    obtain ⟨hl', hdist⟩ := hx l (Finsupp.mem_support_iff.mp hl)
    have ev : ∀ᶠ u in 𝓝 t, ∀ b ∈ vs l, ∀ c ∈ vs l, dist (f t b) (f u c) < r := by
      apply (eventually_all_finite (List.finite_toSet l)).mpr
      intro b hb
      apply (eventually_all_finite (List.finite_toSet l)).mpr
      intro c hc
      have con : Continuous (fun u => dist (f t b) (f u c)) := by unfold f; fun_prop
      exact con.continuousAt.eventually (gt_mem_nhds (near t b c (hdist b hb c hc)))
    filter_upwards [ev] with u hu
    intro m hm
    constructor
    · intro b hb
      rcases hm hb with ⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩ <;> exact mem _ c (hl' hc)
    · intro b hb c hc
      rcases hm hb with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
        rcases hm hc with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact near t _ _ (hdist i hi j hj)
      · exact hu i hi j hj
      · rw [dist_comm]; exact hu j hj i hi
      · exact near u _ _ (hdist i hi j hj)
  · have h1 : On (fun l => ∀ b ∈ vs l, b = a) (push (f 1) x) := by
      refine On.map hx (push (f 1)) ?_
      intro l _
      rw [push_e]
      apply On.atom
      rw [vs_map]
      rintro _ ⟨b,_,rfl⟩
      simp [f]
    apply cone_fill h1 (by rw [d_push, hd, map_zero]) a
    intro l hl
    have he : vs (a :: l) = {a} := by
      ext b
      exact ⟨fun h => (List.mem_cons.mp h).elim id (hl b), fun h =>
        List.mem_cons.mpr (.inl h)⟩
    simp [Small, he, ha, hr]

-- Subdivide only the chains in a single degree and their faces.
def Inside (B : Set E) (p : X → E) (l : List X) :=
  convexHull ℝ (p '' vs l) ⊆ B

lemma subdivide (B : Set E) (p : X → E) (q : E → X)
    (hq : ∀ l, Inside B p l → ∀ v ∈ convexHull ℝ (p '' vs l), q v ∈ vs l)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ (T : C F X →ₗ[F] C F E) (H : C F X →ₗ[F] C F X),
    (∀ l, Inside B p l → l.length = n →
      On (Small (convexHull ℝ (p '' vs l)) r) (T (e l)) ∧
      On (fun m => vs m ⊆ vs l) (H (e l))) ∧
    ∀ x, On (fun l => Inside B p l ∧ l.length = n) x → D x = 0 →
      D (T x) = 0 ∧ D (H x) = x - push q (T x) := by
  induction n with
  | zero =>
    let T : C F X →ₗ[F] C F E := lin fun _ => e []
    refine ⟨T,0,?_,?_⟩
    · intro l _ _
      simp only [T, lin_e, LinearMap.zero_apply]
      exact ⟨.atom (by simp [Small, vs]), .zero⟩
    · intro x hx _
      constructor
      · apply hx.eq (D.comp T) 0
        intro l _
        simp [T]
      · have he : x = push q (T x) := by
          apply hx.eq LinearMap.id ((push q).comp T)
          intro l hl
          simp [T, List.length_eq_zero_iff.mp hl.2]
        simp [← he]
  | succ n ih =>
    obtain ⟨T,H,hs,he⟩ := ih
    let P := fun l => Inside B p l ∧ l.length = n+1
    have aux (l : List X) (hl : P l) :
        ∃ (y : C F E) (z : C F X),
          On (Small (convexHull ℝ (p '' vs l)) r) y ∧
          On (fun m => vs m ⊆ vs l) z ∧ D y = T (D (e l)) ∧
          D z = e l - push q y - H (D (e l)) := by
      have hv : (vs l).Nonempty := by
        have hn := hl.2
        cases l with
        | nil => simp at hn
        | cons v l => exact ⟨v, by simp [vs]⟩
      obtain ⟨v,hv⟩ := hv
      have sub (m : List X) (hm : vs m ⊆ vs l) :
          convexHull ℝ (p '' vs m) ⊆ convexHull ℝ (p '' vs l) :=
        convexHull_mono (Set.image_mono hm)
      have hf := (faces (K := F) l).weaken (Q := fun m =>
          (Inside B p m ∧ m.length = n) ∧ vs m ⊆ vs l) fun m hm =>
        ⟨⟨(sub _ hm.1).trans hl.1, Nat.succ.inj (hm.2.trans hl.2)⟩, hm.1⟩
      obtain ⟨hT,hH⟩ := he _ (hf.weaken fun _ h => h.1) (dd _)
      have ht : On (Small (convexHull ℝ (p '' vs l)) r) (T (D (e l))) := by
        refine On.map hf T ?_
        intro m hm
        exact (hs m hm.1.1 hm.1.2).1.weaken fun _ h => ⟨h.1.trans (sub _ hm.2), h.2⟩
      obtain ⟨y,hy,dy⟩ := small_fill (convex_convexHull ℝ _) hr (p v)
        (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hv)) ht hT
      have hw : On (fun m => vs m ⊆ vs l) (e l - push q y - H (D (e l))) := by
        refine On.sub (.sub (.atom Set.Subset.rfl) ?_) ?_
        · refine On.map hy (push q) ?_
          intro m hm
          rw [push_e]
          apply On.atom
          rw [vs_map]
          rintro _ ⟨u,hu,rfl⟩
          exact hq l hl.1 u (hm.1 hu)
        · refine On.map hf H ?_
          intro m hm
          exact (hs m hm.1.1 hm.1.2).2.weaken fun _ h => h.trans hm.2
      have dc : D (e l - push q y - H (D (e l))) = 0 := by
        rw [map_sub, map_sub, d_push, dy, hH, sub_self]
      obtain ⟨z,hz,dz⟩ := cone_fill (Q := fun m => vs m ⊆ vs l) hw dc v
        (fun m hm u hu => by rcases List.mem_cons.mp hu with rfl | h; exact hv; exact hm h)
      exact ⟨y,z,hy,hz,dy,dz⟩
    choose! y z hy hz dy dz using aux
    refine ⟨lin y, lin z, ?_, ?_⟩
    · intro l hl hn
      rw [lin_e, lin_e]
      exact ⟨hy l ⟨hl,hn⟩, hz l ⟨hl,hn⟩⟩
    · intro x hx hd
      have h1 : D (lin y x) = T (D x) := by
        apply hx.eq (D.comp (lin y)) (T.comp D)
        intro l hl
        simp only [LinearMap.comp_apply, lin_e, dy l hl]
      have h2 : D (lin z x) = x - push q (lin y x) - H (D x) := by
        refine hx.eq (D.comp (lin z)) (LinearMap.id - (push q).comp (lin y) - H.comp D) ?_
        intro l hl
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, lin_e, dz l hl]
      simp [h1, h2, hd]


abbrev Space (X : Type) := lp (fun _ : X => ℝ) 1
def vertex (v : X) : Space X := lp.single 1 v 1

lemma hull (l : List X) (x : Space X) (h : x ∈ convexHull ℝ (vertex '' vs l)) :
    (∀ v, 0 ≤ x v) ∧ HasSum (fun v => x v) 1 ∧ ∀ v, x v ≠ 0 → v ∈ vs l := by
  let s : Set (Space X) := {y | (∀ v, 0 ≤ y v) ∧ HasSum (fun v => y v) 1 ∧
    ∀ v, y v ≠ 0 → v ∈ vs l}
  suffices convexHull ℝ (vertex '' vs l) ⊆ s from this h
  apply convexHull_min
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨?_, hasSum_pi_single v (1 : ℝ), ?_⟩
    · intro u
      by_cases he : u = v
      · subst u; simp [vertex]
      · simp [vertex, Pi.single_eq_of_ne he]
    · intro u hu
      by_cases he : u = v
      · subst u; exact hv
      · exact (hu (lp.single_apply_ne _ _ _ he)).elim
  · intro a ha b hb c d hc hd he
    obtain ⟨ha,ta,sa⟩ := ha
    obtain ⟨hb,tb,sb⟩ := hb
    refine ⟨fun v => add_nonneg (mul_nonneg hc (ha v)) (mul_nonneg hd (hb v)), ?_, ?_⟩
    · have hh := (ta.const_smul c).add (tb.const_smul d)
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, he] at hh
      exact hh
    · intro v hv
      by_contra hn
      have h1 : a v = 0 := by by_contra hh; exact hn (sa v hh)
      have h2 : b v = 0 := by by_contra hh; exact hn (sb v hh)
      exact hv (by change c * a v + d * b v = 0; simp [h1,h2])

lemma support_ne {x : Space X} (h : ∑' v, x v = 1) : ∃ v, x v ≠ 0 := by
  by_contra! hn
  simp [hn] at h

lemma top_exact (hs : Down S) [ContractibleSpace (Realization X S)] (n : ℕ) :
    ExactAt S n := by
  intro x hx hd
  obtain ⟨o,⟨H⟩⟩ := id_nullhomotopic (Realization X S)
  obtain ⟨v0,hv0⟩ := support_ne o.property.2.1
  let B := ⋃ l ∈ x.support, convexHull ℝ (vertex '' vs l)
  have compact : IsCompact B := x.support.finite_toSet.isCompact_biUnion
    fun l _ => ((List.finite_toSet l).image vertex).isCompact_convexHull ℝ
  have valid : B ⊆ Set.range (Subtype.val : Realization X S → Space X) := by
    intro y hy
    obtain ⟨l,hl,hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hp,ht,hm⟩ := hull l y hy
    have hn : {v | y v ≠ 0}.Nonempty := support_ne ht.tsum_eq
    have sub : {v | y v ≠ 0} ⊆ vs l := fun v hv => hm v hv
    have hl' := (hx l (Finsupp.mem_support_iff.mp hl)).1
    exact ⟨⟨y,hp,ht.tsum_eq,hs _ (hl'.resolve_left (hn.mono sub).ne_empty) _ sub hn⟩,rfl⟩
  let point := fun y : Space X => if h : y ∈ B then (valid h).choose else o
  have pv (y : Space X) (hy : y ∈ B) : (point y).val = y := by
    rw [show point y = (valid hy).choose by simp only [point, dif_pos hy]]
    exact (valid hy).choose_spec
  let O := fun v : X => {p : unitInterval × Realization X S | (H p).val v ≠ 0}
  have op (v : X) : IsOpen (O v) := by
    have c : Continuous (fun p => (H p).val v) :=
      (lp.evalCLM ℝ (fun _ : X => ℝ) 1 v).continuous.comp
        (continuous_subtype_val.comp H.continuous)
    exact isOpen_ne_fun c continuous_const
  have cp : IsCompact (Subtype.val ⁻¹' B : Set (Realization X S)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff valid).mpr compact
  obtain ⟨r,hr,cover⟩ := lebesgue_number_lemma_of_metric
    ((isCompact_univ (X := unitInterval)).prod cp) op
    (fun p _ => Set.mem_iUnion.mpr (support_ne (H p).property.2.1))
  have labels (t : unitInterval) (y : Space X) (hy : y ∈ B) :
      ∃ v, Metric.ball (t, point y) r ⊆ O v :=
    cover _ ⟨Set.mem_univ _, show (point y).val ∈ B by rwa [pv y hy]⟩
  let : Nonempty X := ⟨v0⟩
  choose! f hf using labels
  have star (t u : unitInterval) (a b : Space X) (ha : a ∈ B) (hb : b ∈ B)
      (ht : dist u t < r) (hd' : dist b a < r) :
      (H (u,point b)).val (f t a) ≠ 0 := by
    apply hf t a ha
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ht ?_
    change dist (point b).val (point a).val < r
    rwa [pv _ ha, pv _ hb]
  have lab (l : List X) (hl : Inside B vertex l) (a : Space X)
      (ha : a ∈ convexHull ℝ (vertex '' vs l)) : f 0 a ∈ vs l := by
    have he := star 0 0 a a (hl ha) (hl ha) (by simpa using hr) (by simpa using hr)
    rw [H.apply_zero] at he
    change (point a).val (f 0 a) ≠ 0 at he
    rw [pv _ (hl ha)] at he
    exact (hull _ _ ha).2.2 _ he
  obtain ⟨T,L,hT,he⟩ := subdivide B vertex (f 0) lab hr n
  have hc : On (fun l => (Inside B vertex l ∧ l.length = n) ∧ Good S l) x :=
    fun l hl => ⟨⟨fun _ h => Set.mem_iUnion₂.mpr ⟨l,Finsupp.mem_support_iff.mpr hl,h⟩,
      (hx l hl).2⟩,(hx l hl).1⟩
  obtain ⟨dt,dl⟩ := he x (hc.weaken fun _ h => h.1) hd
  have ht : On (Small B r) (T x) := hc.map _ fun l h =>
    (hT l h.1.1 h.1.2).1.weaken fun _ a => ⟨a.1.trans h.1.1,a.2⟩
  have hl : On (Good S) (L x) := hc.map _ fun l h =>
    (hT l h.1.1 h.1.2).2.weaken fun _ a => Good.subset hs h.2 a
  have fill : Fills (Good S) (push (f 0) (T x)) := by
    apply walk dt f
    · intro t
      filter_upwards [Metric.ball_mem_nhds t hr] with u hu
      intro l h m hm
      obtain ⟨ha,hd'⟩ := ht l (Finsupp.mem_support_iff.mp h)
      by_cases ne : (vs l).Nonempty
      · obtain ⟨b,hb⟩ := ne
        have sub : vs m ⊆ {v | (H (t, point b)).val v ≠ 0} := by
          intro v hv
          rcases hm hv with ⟨a,h',rfl⟩ | ⟨a,h',rfl⟩
          · exact star _ _ _ _ (ha h') (ha hb) (by simpa using hr) (hd' _ hb _ h')
          · exact star _ _ _ _ (ha h') (ha hb) (by rw [dist_comm]; exact hu) (hd' _ hb _ h')
        by_cases hne : (vs m).Nonempty
        · exact .inr (hs _ (H (t,point b)).property.2.2 _ sub hne)
        · exact .inl (Set.not_nonempty_iff_eq_empty.mp hne)
      · left
        simpa [Set.not_nonempty_iff_eq_empty.mp ne] using hm
    · have h1 : On (fun l => vs l ⊆ {v | o.val v ≠ 0}) (push (f 1) (T x)) := by
        refine On.map ht (push (f 1)) ?_
        intro l h
        rw [push_e]
        apply On.atom
        rw [vs_map]
        rintro _ ⟨a,ha,rfl⟩
        have hh := star 1 1 a a (h.1 ha) (h.1 ha) (by simpa using hr) (by simpa using hr)
        rw [H.apply_one] at hh
        exact hh
      apply cone_fill h1 (by rw [d_push, dt, map_zero]) v0
      intro l h
      right
      refine hs _ o.property.2.2 _ ?_ ⟨v0, by simp [vs]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hh
      · exact hv0
      · exact h hh
  obtain ⟨w,hw,dw⟩ := fill
  refine ⟨part (n+1) (L x + w), project (hl.add hw), ?_⟩
  rw [d_part, map_add, dl, dw, sub_add_cancel, grade hx]


lemma fixed_exact {G : Type} [Group G] [MulAction G X]
    (f : Multiplicative F →* G) (hs : IsGComplex G X S)
    [ContractibleSpace (Realization X S)] :
    let U := {v : X // ∀ a, f a • v = v}
    let R : Set (Set U) := {s | Subtype.val '' s ∈ S}
    ∀ n, ExactAt R n := by
  intro U R
  obtain ⟨o, _⟩ := id_nullhomotopic (Realization X S)
  obtain ⟨v,_⟩ := support_ne o.property.2.1
  let : Nonempty X := ⟨v⟩
  let b := Multiplicative.ofAdd (1 : F)
  have hb : b * b = 1 := by change (1 : F) + 1 = 0; decide
  let A : Invol S := {
    t := fun v => f b • v
    sq := fun v => by
      change f b • (f b • v) = v
      rw [← mul_smul, ← map_mul, hb, map_one, one_smul]
    down := hs.2.1
    stable := hs.2.2.2.1 _
    rigid := hs.2.2.2.2.1 _
  }
  have fixed (v : X) (h : A.t v = v) : ∀ a, f a • v = v := by
    intro a
    have he : ∀ a : Multiplicative F, a = 1 ∨ a = b := by
      change ∀ a : Fin 2, a = 0 ∨ a = 1
      decide
    rcases he a with rfl | rfl
    · simp
    · exact h
  obtain ⟨N,hN⟩ := hs.2.2.2.2.2.1
  have smith := A.smith N hN (top_exact hs.2.1)
  have non : Nonempty U := by
    obtain ⟨y,hy,hf,hd⟩ := smith 0 (e []) (On.atom ⟨.inl (by simp [vs]),rfl⟩)
      (On.atom (by simp [Invol.fixed])) d_nil
    by_contra h
    have hz : y = 0 := by
      apply Finsupp.ext; intro l
      by_contra hl
      have hn := (hy l hl).2
      cases l with
      | nil => simp at hn
      | cons a l => exact h ⟨⟨a,fixed a (hf _ hl a (by simp))⟩⟩
    have bad := congrArg (fun z : C F X => z []) hd
    simp [hz, e] at bad
  let i : U → X := Subtype.val
  let j : X → U := Function.invFun i
  have ji : Function.LeftInverse j i := Function.leftInverse_invFun Subtype.val_injective
  intro n x hx hd
  have hg : Gr S n (push i x) := by
    refine On.map hx (push i) ?_
    intro l hl
    rw [push_e]
    apply On.atom
    refine ⟨?_, (List.length_map ..).trans hl.2⟩
    unfold Good
    rw [vs_map]
    rcases hl.1 with h | h
    · simp [h]
    · exact .inr h
  have hf : On A.fixed (push i x) := by
    refine On.map hx (push i) ?_
    intro l _
    rw [push_e]
    apply On.atom
    intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property b
  obtain ⟨y,hy,hfy,dy⟩ := smith n _ hg hf (by rw [d_push,hd,map_zero])
  refine ⟨push j y, ?_, ?_⟩
  · refine On.map (On.both hy hfy) (push j) ?_
    intro l hl
    rw [push_e]
    apply On.atom
    refine ⟨?_, (List.length_map ..).trans hl.1.2⟩
    unfold Good
    rw [vs_map]
    rcases hl.1.1 with h | h
    · simp [h]
    · right
      change i '' (j '' vs l) ∈ S
      have he : i '' (j '' vs l) = vs l := by
        rw [Set.image_image]
        refine (Set.image_congr ?_).trans (Set.image_id _)
        intro a ha
        exact congrArg i (ji ⟨a,fixed a (hl.2 a ha)⟩)
      rwa [he]
  · rw [d_push, dy, push_push]
    exact push_fix _ fun _ _ u _ => ji u

section Actions
variable {W : Type} [Group W] [MulAction W X]

structure Frame (W X : Type) [Group W] [MulAction W X] where
  tag : X → W
  equiv : ∀ w u, tag (w • u) = w * tag u

lemma frame_exists (W : Type) [Group W] [MulAction W X]
    (free : ∀ w : W, ∀ u : X, w • u = u → w = 1) : Nonempty (Frame W X) := by
  let q := Quotient.mk (MulAction.orbitRel W X)
  have h (u : X) : ∃ w : W, w • (q u).out = u := by
    have he : q u = q (q u).out := (Quotient.out_eq _).symm
    exact (MulAction.orbitRel_apply.mp (Quotient.exact he))
  choose t ht using h
  refine ⟨⟨t, ?_⟩⟩
  intro w u
  have he : q (w • u) = q u := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨w,rfl⟩)
  have h1 := ht (w • u)
  rw [he] at h1
  have h2 := free ((w * t u)⁻¹ * t (w • u)) (q u).out (by
    rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, ht])
  exact (inv_mul_eq_one.mp h2).symm

def act (w : W) : X → X := fun u => w • u
def tr (w : W) : C K X →ₗ[K] C K X := push (act w)
@[simp] lemma tr_e (w : W) (l : List X) : tr w (e l : C K X) = e (l.map (act w)) :=
  push_e _ _
lemma d_tr (w : W) (x : C K X) : D (tr w x) = tr w (D x) := d_push _ _
lemma tr_tr (a b : W) (x : C K X) : tr a (tr b x) = tr (a*b) x := by
  unfold tr
  rw [push_push, show (act a ∘ act b : X → X) = act (a*b) by funext u; exact (mul_smul a b u).symm]

namespace Frame
variable (A : Frame W X)

def root : List X → W
  | [] => 1
  | u :: _ => A.tag u

def normal (l : List X) := l.map (act (A.root l)⁻¹)
def q : C K X →ₗ[K] C K X := lin fun l => e (A.normal l)
@[simp] lemma q_e (l : List X) : A.q (e l : C K X) = e (A.normal l) := lin_e _ _

lemma normal_tr (w : W) (l : List X) : A.normal (l.map (act w)) = A.normal l := by
  cases l with
  | nil => rfl
  | cons u l =>
    unfold normal
    rw [List.map_map]
    have he : A.root ((u :: l).map (act w)) = w * A.root (u :: l) := A.equiv w u
    rw [he]
    apply List.map_congr_left
    intro v _
    simp [act, mul_smul]

lemma q_tr (w : W) (x : C K X) : A.q (tr w x) = A.q x := by
  apply (allOn x).eq (A.q.comp (tr w)) A.q
  intro l _
  simp [A.normal_tr]

lemma descend {M : Type} [AddCommGroup M] [Module K M] (L : C K X →ₗ[K] M)
    (h : ∀ w : W, ∀ x, L (tr w x) = L x) (x : C K X) : L (A.q x) = L x := by
  apply (allOn x).eq (L.comp A.q) L
  intro l _
  rw [LinearMap.comp_apply, q_e]
  exact (congrArg L (tr_e (A.root l)⁻¹ l)).symm.trans (h _ _)

@[simp] lemma qq (x : C K X) : A.q (A.q x) = A.q x := A.descend A.q A.q_tr x

@[simp] lemma qdq (x : C K X) : A.q (D (A.q x)) = A.q (D x) :=
  A.descend (A.q.comp D) (by intro w y; simp [d_tr, A.q_tr]) x

lemma qdim {n : ℕ} (h : On (fun l => l.length = n) x) :
    On (fun l => l.length = n) (A.q x) := by
  refine On.map h A.q ?_
  intro l hl
  rw [q_e]
  exact .atom (by simpa [normal] using hl)

lemma stable (hs : IsGComplex W X S) (w : W) {l : List X} (hl : Good S l) :
    Good S (l.map (act w)) := by
  unfold Good
  rw [vs_map]
  rcases hl with h | h
  · simp [h]
  · exact .inr (hs.2.2.2.1 w _ h)

lemma qgood (hs : IsGComplex W X S) (h : On (Good S) x) : On (Good S) (A.q x) := by
  refine On.map h A.q ?_
  intro l hl
  rw [q_e]
  exact .atom (stable hs _ hl)

-- A relative contraction of all lists modulo the lists of the subcomplex.
def Dim (n : ℕ) (x : C K X) := On (fun l => l.length = n) x

lemma dim_d {n : ℕ} (h : Dim (n+1) x) : Dim n (D x) :=
  On.map h _ fun l hl => (faces l).weaken fun _ hm => Nat.succ.inj (hm.2.trans hl)

lemma relative [Nonempty X] (A : Frame W X) (hs : IsGComplex W X S)
    (hex : ∀ n, ExactAt S n) (n : ℕ) :
    ∃ H : C F X →ₗ[F] C F X,
      (∀ w : W, ∀ z, H (tr w z) = tr w (H z)) ∧
      (∀ z, Dim n z → Dim (n+1) (H z)) ∧
      (∀ z, Dim n z → On (Good S) z → H z = 0) ∧
      (∀ z, Dim n z → On (Good S) (D z) → On (Good S) (z - D (H z))) ∧
      (∀ z, Dim n z → On (Good S) (A.q (D z)) → On (Good S) (A.q (z - D (H z)))) := by
  induction n with
  | zero =>
    have h (z : C F X) (hz : Dim 0 z) : On (Good S) z :=
      On.weaken hz fun l hl => .inl (by simp [List.length_eq_zero_iff.mp hl, vs])
    refine ⟨0, by simp, fun _ _ => On.zero, by simp, ?_, ?_⟩
    · intro z hz _; simpa using h z hz
    · intro z hz _; simpa using A.qgood hs (h z hz)
  | succ n ih =>
    obtain ⟨H,he,hd,hg,hr,_⟩ := ih
    have aux (l : List X) (hl : l.length = n+1) :
        ∃ y : C F X, Dim (n+2) y ∧ (Good S l → y = 0) ∧
          On (Good S) (e l - D y - H (D (e l))) := by
      have hdl : Dim n (D (e l : C F X)) := dim_d (n := n) (On.atom hl)
      by_cases h : Good S l
      · refine ⟨0, On.zero, fun _ => rfl, ?_⟩
        rw [hg _ hdl (On.d hs.2.1 (.atom h)), map_zero, sub_zero, sub_zero]
        exact .atom h
      let a : C F X := e l - H (D (e l))
      have da : Gr S n (D a) := by
        have ha : Dim (n+1) a := On.sub (.atom hl) (hd _ hdl)
        refine On.both ?_ (dim_d ha)
        unfold a
        rw [map_sub]
        exact hr _ hdl (by rw [dd]; exact .zero)
      obtain ⟨b,hb,db⟩ := hex _ _ da (dd _)
      let v := Classical.arbitrary X
      refine ⟨cone v (a-b), ?_, fun g => (h g).elim, ?_⟩
      · have hab : Dim (n+1) (a-b) :=
          On.sub (On.sub (.atom hl) (hd _ hdl)) (On.weaken hb fun _ h => h.2)
        refine On.map hab (cone v) ?_
        intro m hm
        rw [cone_e]
        exact .atom (congrArg Nat.succ hm)
      · rw [d_cone, map_sub, db, sub_self, map_zero, sub_zero]
        have eq : e l - (a-b) - H (D (e l)) = b := by unfold a; abel
        rw [eq]
        exact On.weaken hb fun _ h => h.1
    choose! y hy gy by' using aux
    let L : C F X →ₗ[F] C F X := lin fun l =>
      if l = [] then 0 else tr (A.root l) (y (A.normal l))
    have spec (l : List X) (hl : l.length = n+1) :
        Dim (n+2) (L (e l)) ∧ (Good S l → L (e l) = 0) ∧
          On (Good S) (e l - D (L (e l)) - H (D (e l))) := by
      have hn : (A.normal l).length = n+1 := by simp [normal,hl]
      have ne : l ≠ [] := by intro h; simp [h] at hl
      simp only [L,lin_e,if_neg ne]
      refine ⟨?_, ?_, ?_⟩
      · refine On.map (hy _ hn) (tr (A.root l)) ?_
        intro m hm
        rw [tr_e]
        exact .atom ((List.length_map ..).trans hm)
      · intro h
        rw [gy _ hn (stable hs _ h),map_zero]
      · have hh : tr (A.root l) (e (A.normal l) : C F X) = e l := by
          rw [tr_e, normal, List.map_map]
          simp [act, Function.comp_def]
        have a : On (Good S) (tr (A.root l)
            (e (A.normal l) - D (y (A.normal l)) - H (D (e (A.normal l))))) := by
          refine On.map (by' _ hn) (tr (A.root l)) ?_
          intro m hm
          rw [tr_e]
          exact .atom (stable hs _ hm)
        rw [map_sub, map_sub, ← he, ← d_tr, ← d_tr, hh] at a
        exact a
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro w z
      apply (allOn z).eq (L.comp (tr w)) ((tr w).comp L)
      intro l _
      cases l with
      | nil => simp [L]
      | cons u l =>
        simp only [LinearMap.comp_apply, tr_e, L, lin_e, A.normal_tr]
        simp [root, act, A.equiv, tr_tr]
    · intro z hz
      exact On.map hz _ fun l hl => (spec l hl).1
    · intro z hz h
      exact (On.both hz h).eq L 0 fun l hl => (spec l hl.1).2.1 hl.2
    · intro z hz h
      have a : On (Good S) (z - D (L z) - H (D z)) :=
        On.map hz (LinearMap.id - D.comp L - H.comp D) fun l hl => (spec l hl).2.2
      rwa [hg _ (dim_d hz) h, sub_zero] at a
    · intro z hz h
      have a : On (Good S) (z - D (L z) - H (D z)) :=
        On.map hz (LinearMap.id - D.comp L - H.comp D) fun l hl => (spec l hl).2.2
      have b := A.qgood hs a
      have hh : A.q (H (A.q (D z))) = A.q (H (D z)) :=
        A.descend (A.q.comp H) (by intro w u; simp [he,A.q_tr]) _
      rw [hg _ (A.qdim (dim_d hz)) h, map_zero] at hh
      rw [map_sub, ← hh, sub_zero] at b
      exact b


def red : C ℤ X →+ C F X where
  toFun := Finsupp.mapRange (fun a : ℤ => (a : F)) (by simp)
  map_zero' := Finsupp.mapRange_zero
  map_add' := by intro x y; apply Finsupp.ext; intro l; simp

lemma red_apply (z : C ℤ X) (l : List X) : red z l = (z l : F) := rfl
lemma red_e (l : List X) : red (e l) = e l := by
  apply Finsupp.ext; intro m
  by_cases h : l = m <;> simp [red_apply,e,h]

lemma red_on {z : C ℤ X} (hz : On P z) : On P (red z) :=
  fun l hl => hz l (fun he => hl (by simp [red_apply, he]))

lemma red_lift {z : C F X} (hz : On P z) : ∃ w : C ℤ X, On P w ∧ red w = z := by
  let w := Finsupp.mapRange (fun a : F => (a.val : ℤ)) (by simp) z
  refine ⟨w, fun l hl => hz l (fun he => hl (by simp [w,he])), ?_⟩
  apply Finsupp.ext; intro l
  simp [red_apply,w]

lemma red_nat (L : C ℤ X →ₗ[ℤ] C ℤ X) (M : C F X →ₗ[F] C F X)
    (h : ∀ l, red (L (e l)) = M (e l)) (z : C ℤ X) : red (L z) = M (red z) := by
  apply (allOn z).ind (T := fun x => red (L x) = M (red x))
  · simp
  · intro x y a b; simp [a,b]
  · intro l _ k; rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, h, red_e]

lemma red_d (z : C ℤ X) : red (D z) = D (red z) := by
  apply red_nat
  intro l
  induction l with
  | nil => simp
  | cons v l ih =>
    have hc := red_nat (cone v) (cone v) (by intro m; rw [cone_e, red_e, cone_e])
    rw [d_cons, d_cons, map_sub, red_e, hc, ih]

lemma red_q (z : C ℤ X) : red (A.q z) = A.q (red z) :=
  red_nat A.q A.q (by intro l; rw [q_e,red_e,q_e]) z

lemma halves {z : C ℤ X} (hz : On P z) (hg : On Q (red z)) :
    ∃ t : C ℤ X, On P t ∧ On Q (z - (t+t)) := by
  let t := Finsupp.mapRange (fun a : ℤ => a / 2) (by decide) z
  refine ⟨t, fun l hl => hz l (fun he => hl (by simp [t,he])), ?_⟩
  intro l hl
  apply hg l
  intro h0
  apply hl
  have h0' : ((z l : ℤ) : F) = 0 := h0
  have he : Even (z l) := ZMod.intCast_eq_zero_iff_even.mp h0'
  obtain ⟨k, hk⟩ := he
  change z l - (z l / 2 + z l / 2) = 0
  clear * - hk
  omega

lemma bockstein [Nonempty X] (hs : IsGComplex W X S) (hex : ∀ n, ExactAt S n)
    (z c w : C ℤ X) (_hz : Dim 4 z) (hw : Dim 5 w) (hc : On (Good S) c)
    (he : A.q z + A.q z = A.q c + A.q (D w)) :
    ∃ t : C ℤ X, Dim 5 t ∧ On (Good S) (A.q (z - D t)) := by
  obtain ⟨H,_,hH,_,_,hr⟩ := A.relative hs hex 5
  have a := congrArg (red (X := X)) he
  simp only [map_add, red_q, red_d, twice] at a
  have hg : On (Good S) (A.q (D (red w))) := by
    have h : A.q (D (red w)) = A.q (red c) := add_left_cancel (a.symm.trans (twice _).symm)
    rw [h]
    exact A.qgood hs (red_on hc)
  have b := hr _ (red_on hw) hg
  obtain ⟨u,hu,eu⟩ := red_lift (hH _ (red_on hw))
  have hmod : On (Good S) (red (A.q (w - D u))) := by
    rwa [red_q,map_sub,red_d,eu]
  obtain ⟨t,ht,good⟩ := halves (A.qdim (On.sub hw (dim_d hu))) hmod
  refine ⟨t,ht,?_⟩
  have hsum := (A.qgood hs hc).add (A.qgood hs (On.d hs.2.1 good))
  have eq : A.q c + A.q (D (A.q (w - D u) - (t+t))) =
      A.q (z - D t) + A.q (z - D t) := by
    rw [map_sub, map_sub, qdq, map_sub, dd, sub_zero, map_add, map_add,
      map_sub, ← add_sub_assoc, ← he]
    abel
  rw [eq] at hsum
  intro l hl
  apply hsum l
  rw [Finsupp.add_apply]
  clear * - hl
  omega


abbrev Bar (W : Type) (n : ℕ) := (Fin n → W) →₀ ℤ
abbrev trivRep (W : Type) [Group W] := Rep.trivial ℤ W ℤ
abbrev chains (W : Type) [Group W] := groupHomology.inhomogeneousChains (trivRep W)
abbrev diff (W : Type) [Group W] (n : ℕ) : Bar W (n+1) →ₗ[ℤ] Bar W n :=
  (groupHomology.inhomogeneousChains.d (trivRep W) n).hom

def gen {n : ℕ} (g : Fin n → W) : Bar W n := Finsupp.single g 1

omit [Group W] in
lemma bar_ind {n : ℕ} {P : Bar W n → Prop} (z : Bar W n)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hg : ∀ g, ∀ k : ℤ, P (k • gen g)) : P z := by
  have hs (s : Finset (Fin n → W)) : P (∑ g ∈ s, Finsupp.single g (z g)) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert a s h ih =>
      rw [Finset.sum_insert h]
      exact ha _ _ (by simpa [gen,Finsupp.smul_single_one] using hg a (z a)) ih
  have h : P (z.sum Finsupp.single) := hs z.support
  rwa [Finsupp.sum_single] at h

lemma diff3 (a b c : W) :
    diff W 2 (gen ![a,b,c]) =
      gen ![b,c] - gen ![a * b,c] + gen ![a,b * c] - gen ![a,b] := by
  let g : Fin 3 → W := ![a,b,c]
  change groupHomology.inhomogeneousChains.d (trivRep W) 2 (Finsupp.single g (1 : ℤ)) = _
  rw [groupHomology.inhomogeneousChains.d_single, Rep.trivial_ρ_apply]
  have h : (fun i : Fin 2 => g i.succ) = ![b,c] := by
    funext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth 0 (· * ·) g = ![a * b,c] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth 1 (· * ·) g = ![a,b * c] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth 2 (· * ·) g = ![a,b] := by
    funext i; fin_cases i <;> rfl
  rw [h, Fin.sum_univ_three, h0, h1, h2]
  norm_num [gen]
  abel

lemma diff4 (a b c d : W) :
    diff W 3 (gen ![a,b,c,d]) =
      gen ![b,c,d] - gen ![a * b,c,d] + gen ![a,b * c,d] - gen ![a,b,c * d] + gen ![a,b,c] := by
  let g : Fin 4 → W := ![a,b,c,d]
  change groupHomology.inhomogeneousChains.d (trivRep W) 3 (Finsupp.single g (1 : ℤ)) = _
  rw [groupHomology.inhomogeneousChains.d_single, Rep.trivial_ρ_apply]
  have h : (fun i : Fin 3 => g i.succ) = ![b,c,d] := by
    funext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth 0 (· * ·) g = ![a * b,c,d] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth 1 (· * ·) g = ![a,b * c,d] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth 2 (· * ·) g = ![a,b,c * d] := by
    funext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth 3 (· * ·) g = ![a,b,c] := by
    funext i; fin_cases i <;> rfl
  rw [h, Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num [gen]
  abel



def read3 : C ℤ X →ₗ[ℤ] Bar W 3 := lin fun l => match l with
  | [a,b,c,d] => gen ![(A.tag a)⁻¹ * A.tag b, (A.tag b)⁻¹ * A.tag c, (A.tag c)⁻¹ * A.tag d]
  | _ => 0

def read4 : C ℤ X →ₗ[ℤ] Bar W 4 := lin fun l => match l with
  | [a,b,c,d,u] => gen ![(A.tag a)⁻¹ * A.tag b, (A.tag b)⁻¹ * A.tag c,
      (A.tag c)⁻¹ * A.tag d, (A.tag d)⁻¹ * A.tag u]
  | _ => 0

def j2 (p : X) : Bar W 2 →ₗ[ℤ] C ℤ X :=
  Finsupp.linearCombination ℤ fun g => e [p, g 0 • p, (g 0 * g 1) • p]
def j3 (p : X) : Bar W 3 →ₗ[ℤ] C ℤ X :=
  Finsupp.linearCombination ℤ fun g =>
    e [p, g 0 • p, (g 0 * g 1) • p, (g 0 * g 1 * g 2) • p]
def j4 (p : X) : Bar W 4 →ₗ[ℤ] C ℤ X :=
  Finsupp.linearCombination ℤ fun g =>
    e [p, g 0 • p, (g 0 * g 1) • p, (g 0 * g 1 * g 2) • p,
      (g 0 * g 1 * g 2 * g 3) • p]

lemma len4 {l : List X} (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  rcases l with _ | ⟨a,l⟩
  · simp at h
  rcases l with _ | ⟨b,l⟩
  · simp at h
  rcases l with _ | ⟨c,l⟩
  · simp at h
  rcases l with _ | ⟨d,l⟩
  · simp at h
  have he : l.length = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
  exact ⟨a,b,c,d,by rw [List.length_eq_zero_iff.mp he]⟩

lemma read_d {z : C ℤ X} (hz : Dim 5 z) :
    A.read3 (D z) = diff W 3 (A.read4 z) := by
  apply On.eq hz (A.read3.comp D) ((diff W 3).comp A.read4)
  intro l hl
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨b,c,d,u,rfl⟩ := len4 (Nat.succ.inj hl)
    simp only [LinearMap.comp_apply,read4,lin_e, d_cons, d_nil, map_zero,
      sub_zero, map_sub, cone_e, read3]
    rw [diff4]
    simp only [mul_assoc, mul_inv_cancel_left]
    abel

lemma read_tr (w : W) (z : C ℤ X) : A.read3 (tr w z) = A.read3 z := by
  apply (allOn z).eq (A.read3.comp (tr w)) A.read3
  intro l _
  simp only [LinearMap.comp_apply, tr_e, read3, lin_e]
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l =>
        cases l with
        | nil => rfl
        | cons d l =>
          cases l with
          | nil => simp [act,A.equiv,mul_assoc]
          | cons => rfl

lemma read_q (z : C ℤ X) : A.read3 (A.q z) = A.read3 z :=
  A.descend A.read3 A.read_tr z

lemma j3dim (p : X) (z : Bar W 3) : Dim 4 (j3 p z) := by
  induction z using bar_ind with
  | hz => rw [map_zero]; exact On.zero
  | ha x y hx hy => rw [map_add]; exact On.add hx hy
  | hg g k =>
    rw [map_smul]
    simp only [j3,gen,Finsupp.linearCombination_single,one_smul]
    exact On.smul (On.atom (P := fun l => l.length = 4) rfl) k

lemma j4dim (p : X) (z : Bar W 4) : Dim 5 (j4 p z) := by
  induction z using bar_ind with
  | hz => rw [map_zero]; exact On.zero
  | ha x y hx hy => rw [map_add]; exact On.add hx hy
  | hg g k =>
    rw [map_smul]
    simp only [j4,gen,Finsupp.linearCombination_single,one_smul]
    exact On.smul (On.atom (P := fun l => l.length = 5) rfl) k

lemma j3d (p : X) (z : Bar W 3) :
    A.q (D (j3 p z)) = A.q (j2 p (diff W 2 z)) := by
  induction z using bar_ind with
  | hz => simp
  | ha x y hx hy => simp [hx,hy]
  | hg g k =>
    have eta : ∃ a b c, g = ![a,b,c] :=
      ⟨g 0,g 1,g 2,by funext i; fin_cases i <;> rfl⟩
    obtain ⟨a,b,c,rfl⟩ := eta
    have h := A.q_tr a (e [p,b • p,(b*c) • p] : C ℤ X)
    simp only [tr_e,List.map_cons,List.map_nil,act,← mul_smul] at h
    simp only [map_smul,diff3,map_add,map_sub]
    simp only [j2,j3,gen,Finsupp.linearCombination_single,
      one_smul, Matrix.cons_val,
      d_cons,d_nil,map_zero,map_sub,sub_zero,cone_e,mul_assoc]
    rw [h]
    congr 1
    abel

lemma j4d (p : X) (z : Bar W 4) :
    A.q (D (j4 p z)) = A.q (j3 p (diff W 3 z)) := by
  induction z using bar_ind with
  | hz => simp
  | ha x y hx hy => simp [hx,hy]
  | hg g k =>
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, g = ![a,b,c,d] :=
      ⟨g 0,g 1,g 2,g 3,by funext i; fin_cases i <;> rfl⟩
    have h := A.q_tr a (e [p,b • p,(b*c) • p,(b*c*d) • p] : C ℤ X)
    simp only [tr_e,List.map_cons,List.map_nil,act,← mul_smul,mul_assoc] at h
    simp only [map_smul,diff4,map_add,map_sub]
    simp only [j3,j4,gen,Finsupp.linearCombination_single,
      one_smul, Matrix.cons_val,
      d_cons,d_nil,map_zero,map_sub,sub_zero,cone_e,mul_assoc]
    rw [h]
    congr 1
    abel

lemma read_j3 (p : X) (hp : A.tag p = 1) (z : Bar W 3) :
    A.read3 (j3 p z) = z := by
  induction z using bar_ind with
  | hz => simp
  | ha x y hx hy => simp [hx,hy]
  | hg g k =>
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, g = ![a,b,c] :=
      ⟨g 0,g 1,g 2,by funext i; fin_cases i <;> rfl⟩
    simp only [map_smul, j3,gen,Finsupp.linearCombination_single,one_smul,
      Matrix.cons_val,read3,lin_e,A.equiv,hp,mul_one,inv_one,one_mul,inv_mul_cancel_left]

def retract (p : X) (u : X) := A.tag u • p

lemma j3_read (p : X) {z : C ℤ X} (hz : Dim 4 z) :
    A.q (j3 p (A.read3 z)) = A.q (push (A.retract p) z) := by
  apply On.eq hz (A.q.comp ((j3 p).comp A.read3)) (A.q.comp (push (A.retract p)))
  intro l hl
  obtain ⟨a,b,c,d,rfl⟩ := len4 hl
  have h := A.q_tr (A.tag a)⁻¹ (e [A.tag a • p,A.tag b • p,A.tag c • p,A.tag d • p] : C ℤ X)
  simp only [tr_e,List.map_cons,List.map_nil,act,← mul_smul,inv_mul_cancel,one_smul] at h
  simp only [LinearMap.comp_apply, read3,lin_e,j3,gen,Finsupp.linearCombination_single,
    one_smul, Matrix.cons_val,
    push_e,List.map_cons,List.map_nil,retract,mul_assoc,mul_inv_cancel_left]
  exact h

def bridge (p : X) : C ℤ X →ₗ[ℤ] C ℤ X := prism id (A.retract p)

lemma bridge_tr (p : X) (w : W) (z : C ℤ X) :
    A.bridge p (tr w z) = tr w (A.bridge p z) := by
  apply (allOn z).eq ((A.bridge p).comp (tr w)) ((tr w).comp (A.bridge p))
  intro l _
  change A.bridge p (tr w (e l)) = tr w (A.bridge p (e l))
  induction l with
  | nil => simp [bridge,prism,prismAux]
  | cons a l ih =>
    have hh (x : C ℤ X) : push (A.retract p) (tr w x) = tr w (push (A.retract p) x) := by
      unfold tr
      rw [push_push, push_push]
      have hc : A.retract p ∘ act w = act w ∘ A.retract p := by
        funext u
        simp [act,retract,A.equiv,mul_smul]
      rw [hc]
    unfold bridge at ih ⊢
    unfold tr at ih hh ⊢
    rw [← cone_e,push_cone,prism_cone,prism_cone,ih,push_cone (act w) (id a),
      map_sub (push (act w) : C ℤ X →ₗ[ℤ] C ℤ X)]
    rw [← push_cone (act w) a, hh]
    rfl

lemma bridge_dim (p : X) {z : C ℤ X} (hz : Dim 4 z) : Dim 5 (A.bridge p z) := by
  refine On.map hz (A.bridge p) ?_
  intro l hl
  obtain ⟨a,b,c,d,rfl⟩ := len4 hl
  simp only [bridge, prism,lin_e,prismAux,map_sub,sub_zero,cone_e]
  exact On.sub (.atom rfl) (.sub (.atom rfl) (.sub (.atom rfl) (.atom rfl)))

lemma bridge_d (p : X) {z : C ℤ X} (hz : Dim 4 z) (hd : A.q (D z) = 0) :
    A.q (D (A.bridge p z)) = A.q (j3 p (A.read3 z)) - A.q z := by
  have hh : A.q (A.bridge p (A.q (D z))) = A.q (A.bridge p (D z)) :=
    A.descend (A.q.comp (A.bridge p)) (by intro w x; simp [A.bridge_tr,A.q_tr]) _
  rw [hd,map_zero,map_zero] at hh
  have hi : push id z = z := push_fix _ fun _ _ _ _ => rfl
  unfold bridge at hh ⊢
  rw [A.j3_read p hz, d_prism, hi, map_sub, map_sub, ← hh, sub_zero]


def cycles4 (S : Set (Set X)) : Submodule ℤ (C ℤ X) where
  carrier := {z | Dim 4 z ∧ On (Good S) z ∧ A.q z = z ∧ A.q (D z) = 0}
  zero_mem' := ⟨On.zero,.zero,map_zero _,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,ga,ea,da⟩ ⟨hb,gb,eb,db⟩
    exact ⟨On.add ha hb,ga.add gb,by rw [map_add,ea,eb],by rw [map_add,map_add,da,db,add_zero]⟩
  smul_mem' := by
    rintro k a ⟨ha,ga,ea,da⟩
    exact ⟨On.smul ha _,ga.smul _,by rw [map_smul,ea],by rw [map_smul,map_smul,da,smul_zero]⟩

lemma finite4 (hs : IsGComplex W X S) : (A.cycles4 S).FG := by
  obtain ⟨T,hT⟩ := hs.2.2.2.2.2.2
  let B := ⋃ s ∈ T, if s.Finite then s else ∅
  have hb : B.Finite := T.finite_toSet.biUnion fun s _ => by
    split
    · assumption
    · exact Set.finite_empty
  let : Finite B := hb.to_subtype
  let L : B × B × B × B → C ℤ X := fun t =>
    A.q (e [t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.val])
  apply (Submodule.fg_span (Set.finite_range L)).of_le
  intro z hz
  obtain ⟨hd,hg,he,_⟩ := hz
  rw [← he]
  apply (On.both hd hg).ind (T := fun y => A.q y ∈ Submodule.span ℤ (Set.range L))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b ha hb'
    rw [map_add]
    exact Submodule.add_mem _ ha hb'
  · intro l hl k
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    obtain ⟨a,b,c,d,rfl⟩ := len4 hl.1
    have h := hl.2.resolve_left (by
      apply Set.nonempty_iff_ne_empty.mp
      exact ⟨a, by simp [vs]⟩)
    obtain ⟨s,hs',w,hw⟩ := hT _ h
    have fin : s.Finite := Set.Finite.of_finite_image
      (show ((fun v => w • v) '' s).Finite by rw [hw]; exact (hs.1 _ h).1)
      (MulAction.injective w).injOn
    have sub : s ⊆ B := by
      intro v hv
      exact Set.mem_iUnion₂.mpr ⟨s,hs',by simpa [fin]⟩
    have aux (v : X) (hv : v ∈ vs [a,b,c,d]) : ∃ u : B, w • u.val = v := by
      rw [← hw] at hv
      obtain ⟨u,hu,he⟩ := hv
      exact ⟨⟨u,sub hu⟩,he⟩
    obtain ⟨i,rfl⟩ := aux a (by simp [vs])
    obtain ⟨j,rfl⟩ := aux b (by simp [vs])
    obtain ⟨k',rfl⟩ := aux c (by simp [vs])
    obtain ⟨u,rfl⟩ := aux d (by simp [vs])
    refine ⟨(i,j,k',u), ?_⟩
    change A.q (e [i.val, j.val, k'.val, u.val]) =
      A.q (e [w • i.val, w • j.val, w • k'.val, w • u.val])
    rw [← A.q_tr w (e [i.val, j.val, k'.val, u.val])]
    rw [tr_e]
    rfl

open CategoryTheory

abbrev Hthree (W : Type) [Group W] := groupHomology (trivRep W) 3
abbrev Op (W : Type) [Group W] := (chains W).opcycles 3
def incl (W : Type) [Group W] : Hthree W →ₗ[ℤ] Op W := ((chains W).homologyι 3).hom
def proj (W : Type) [Group W] : Bar W 3 →ₗ[ℤ] Op W := ((chains W).pOpcycles 3).hom

lemma proj_eq (x y : Bar W 3) :
    proj W x = proj W y ↔ ∃ w : Bar W 4, diff W 3 w = x-y := by
  let K := chains W
  have h : proj W x = proj W y ↔
      ∃ w : K.X ((ComplexShape.down ℕ).prev 3), K.d ((ComplexShape.down ℕ).prev 3) 3 w = x-y :=
    (K.sc 3).moduleCat_pOpcycles_eq_iff x y
  rw [ChainComplex.prev ℕ 3] at h
  have he : K.d (3+1) 3 = groupHomology.inhomogeneousChains.d (trivRep W) 3 :=
    groupHomology.inhomogeneousChains.d_def _ _
  rw [he] at h
  exact h

lemma representatives (x : Hthree W) :
    ∃ z : Bar W 3, diff W 2 z = 0 ∧ proj W z = incl W x := by
  let K := chains W
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 3)).mp inferInstance x
  refine ⟨K.iCycles 3 y, ?_, ?_⟩
  · have h : K.d 3 2 (K.iCycles 3 y) = 0 :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d 3 2)) y
    have he : K.d 3 2 = groupHomology.inhomogeneousChains.d (trivRep W) 2 :=
      groupHomology.inhomogeneousChains.d_def _ _
    rw [he] at h
    exact h
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.homology_π_ι (K := K) (i := 3)).symm) y

def target (S : Set (Set X)) : Submodule ℤ (Hthree W) :=
  ((A.cycles4 S).map ((proj W).comp A.read3)).comap (incl W)

lemma target_fg (hs : IsGComplex W X S) : (A.target S).FG := by
  have hi : Function.Injective (incl W) :=
    (ModuleCat.mono_iff_injective ((chains W).homologyι 3)).mp inferInstance
  apply Submodule.fg_of_fg_map_injective (incl W) hi
  exact ((A.finite4 hs).map ((proj W).comp A.read3)).of_le (Submodule.map_comap_le _ _)

lemma saturated [Nonempty X] (hs : IsGComplex W X S) (hex : ∀ n, ExactAt S n)
    (x : Hthree W) (hx : (2 : ℤ) • x ∈ A.target S) : x ∈ A.target S := by
  let u := Classical.arbitrary X
  let p := (A.tag u)⁻¹ • u
  have hp : A.tag p = 1 := by simp [p,A.equiv]
  obtain ⟨z,hz,ez⟩ := representatives x
  obtain ⟨c,⟨hc,gc,ec,dc⟩,he⟩ := hx
  change proj W (A.read3 c) = incl W ((2 : ℤ) • x) at he
  have hh : proj W (z+z) = proj W (A.read3 c) := by
    rw [he,two_zsmul,map_add,map_add,ez]
  obtain ⟨w,hw⟩ := (proj_eq _ _).mp hh
  have eq : A.q (j3 p z) + A.q (j3 p z) =
      A.q c + A.q (D (j4 p w + A.bridge p c)) := by
    rw [map_add D,map_add A.q,A.j4d,A.bridge_d p hc dc,hw,map_sub,map_add,map_sub,map_add]
    abel
  obtain ⟨t,ht,gt⟩ := A.bockstein hs hex _ _ _ (j3dim p z)
    (On.add (j4dim p w) (A.bridge_dim p hc)) gc eq
  refine ⟨A.q (j3 p z - D t), ⟨A.qdim (On.sub (j3dim p z) (dim_d ht)),gt,A.qq _,?_⟩,?_⟩
  · rw [qdq,map_sub,dd,sub_zero,A.j3d,hz,map_zero,map_zero]
  · change proj W (A.read3 (A.q (j3 p z - D t))) = incl W x
    rw [A.read_q,map_sub,A.read_j3 p hp,A.read_d ht,← ez]
    exact (proj_eq _ _).mpr ⟨-A.read4 t, by rw [map_neg]; abel⟩

end Frame
end Actions

private lemma submodule_toAddSubgroup_fg {M : Type*} [AddCommGroup M] (m : Module ℤ M)
    (P : @Submodule ℤ M _ _ m) (h : @Submodule.FG ℤ M _ _ m P) : P.toAddSubgroup.FG := by
  have hm : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst hm
  exact (Submodule.fg_iff_addSubgroup_fg P).mp h

lemma finish {W : Type} [Group W] [MulAction W X] (hs : IsGComplex W X S)
    (hf : ∀ s ∈ S, ∀ w : W, (∀ u ∈ s, w • u = u) → w = 1)
    (hex : ∀ n, ExactAt S n) :
    ∃ M : AddSubgroup (groupHomology (Rep.trivial ℤ W ℤ) 3),
      M.FG ∧ ∀ x, (2 : ℤ) • x ∈ M → x ∈ M := by
  have hn : Nonempty X := by
    obtain ⟨y,hy,dy⟩ := hex 0 (e []) (On.atom ⟨.inl (by simp [vs]),rfl⟩) d_nil
    by_contra h
    have hz : y = 0 := by
      apply Finsupp.ext; intro l
      by_contra hl
      have hh := (hy l hl).2
      cases l with
      | nil => simp at hh
      | cons v l => exact h ⟨v⟩
    have bad := congrArg (fun z : C F X => z []) dy
    simp [hz, e] at bad
  obtain ⟨A⟩ := frame_exists W (X := X) (by
    intro w u he
    exact hf {u} (hs.2.2.1 u) w (by simpa using he))
  have hfg : (A.target S).toAddSubgroup.FG :=
    submodule_toAddSubgroup_fg _ (A.target S) (A.target_fg hs)
  exact ⟨(A.target S).toAddSubgroup, hfg, A.saturated hs hex⟩

end
end Smith132037

theorem OMA.solution : OMA.R_mo_132037_c2_R1.H1 := by
  intro G V _ _ S f hs hc U R W _ _ hw hf
  exact Smith132037.finish hw hf (Smith132037.fixed_exact f hs)

