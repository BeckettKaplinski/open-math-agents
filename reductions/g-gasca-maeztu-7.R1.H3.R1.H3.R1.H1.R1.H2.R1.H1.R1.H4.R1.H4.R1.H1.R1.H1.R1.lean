import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
# A rank obstruction and a nine-pivot chart for the connected case

Original GC7 statement adapted by @thatoneguy006. This refines the connected
chart of PR 406069 (see the imported reduction). The row argument
adapts its finite_model proof and uses sweep, and all_support supplies each of the three
lower bounds on the number of distinct coordinate pairs.

Use three matching coordinates A, B and C and the symmetric law
 X(A p) + Y(B p) + Z(C p) = 0. If every unit vector extends in the
first slot, transitivity normalizes the second-slot responses to bits.
Viewed by columns they have common cardinality b. The complementary
responses have cardinality 6-b. Invertibility follows from transitivity
of the other projection, so we may also prescribe second-slot units.

A star of degree three forces b ≥ 2. For b = 2 two stars force identical
third-slot columns by parity after the change of basis, which contradicts
invertibility of the complementary response matrix. This leaves b = 3.
Its seven triple columns are independent, and inclusion in seven
four-element columns has capacity at most 17 by the overlap count below.
The cover and spare conditions demand at least 18 incidences. Thus some
unit vector cannot extend.

After removing translations, a single pair of coordinate lists therefore
has dimension at most five. Two such pairs have total dimension at most
ten. Removing precisely the skipped pivot rows preserves the entire
chart M, and at least one normalized direction survives. Nine links
suffice in both residual cases. They distinguish whether the tied
first-coordinate family has vanishing two-by-two minors after subtracting
its initial value. These cases remain open.
-/
open Finset Function
open scoped Classical
namespace Rigid
theorem graph_symm {A B : (Fin 6 × Fin 7) → (Fin 7)} (h : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ A p ∈ T) → T = ∅ ∨ T = univ) :=
  fun T ht => h T fun p => (ht p).symm
theorem graph_transfer {A B : (Fin 6 × Fin 7) → (Fin 7)} (h : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) (f : (Fin 7) → Prop)
    (same : ∀ p, f (A p) ↔ f (B p)) (i : (Fin 7)) (hi : f i) (j : (Fin 7)) : f j := by
  let T := univ.filter f
  have mem (x) : x ∈ T ↔ f x := by simp [T]
  rcases h T (fun p => by rw [mem,mem,same p]) with H|H
  · exact absurd ((mem i).mpr hi) (by simp [H])
  · exact (mem j).mp (by simp [H])
theorem graph_const {A B : (Fin 6 × Fin 7) → (Fin 7)} (h : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) (f : (Fin 7 → ℚ))
    (same : ∀ p, f (A p) = f (B p)) (i j : (Fin 7)) : f j = f i :=
  graph_transfer h (fun x => f x = f i) (fun p => by rw [same]) i rfl j
theorem graph_back {A B : (Fin 6 × Fin 7) → (Fin 7)} (h : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) (a : (∀ h : Fin 6, Bijective (fun i => A (h,i)))) (b : (∀ h : Fin 6, Bijective (fun i => B (h,i))))
    (f : (Fin 7) → Prop) (step : ∀ p, f (B p) → f (A p))
    (i : (Fin 7)) (hi : f i) (j : (Fin 7)) : f j := by
  apply graph_transfer h f _ i hi j
  rintro ⟨l,x⟩
  let u := fun i => A (l,i)
  let v := fun i => B (l,i)
  have sub : (univ.filter (fun i => f (v i))) ⊆ (univ.filter (fun i => f (u i))) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, step (l,i) (mem_filter.mp hi).2⟩
  have eq : (univ.filter (fun i => f (v i))) = (univ.filter (fun i => f (u i))) := by
    apply eq_of_subset_of_card_le sub
    have cf (w : (Fin 7) → (Fin 7)) (hw : Bijective w) :
        (univ.filter (fun i => f (w i))).card = (univ.filter f).card := by
      rw [← card_image_of_injective _ hw.1, ← filter_image (f:=w) (p:=f) (s:=univ), image_univ_of_surjective hw.2]
    rw [cf u (a l), cf v (b l)]
  simpa using (show x ∈ univ.filter (fun i => f (u i)) ↔ x ∈ univ.filter (fun i => f (v i)) by rw [eq])
theorem unit_normal {A B C : (Fin 6 × Fin 7) → (Fin 7)} (d : ∀ i, ∃ p, A p = i ∧ B p = i ∧ C p = i)
    (b : (∀ h : Fin 6, Bijective (fun i => B (h,i)))) (c : (∀ h : Fin 6, Bijective (fun i => C (h,i)))) (h : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (t : (Fin 7)) {Y Z : (Fin 7 → ℚ)} (m : ∀ p, (if t=(A p) then (1:ℚ) else 0) + Y (B p) + Z (C p) = 0) :
    ∃ f : (Fin 7 → ℚ), (∀ i, f i = 0 ∨ f i = 1) ∧ f t = 0 ∧
      ∀ p, (if t=(A p) then (1:ℚ) else 0) + f (B p) = (if t=(C p) then (1:ℚ) else 0) + f (C p) := by
  have law (p) : (if t=(A p) then (1:ℚ) else 0) + Y (B p) = (if t=(C p) then (1:ℚ) else 0) + Y (C p) := by
    obtain ⟨q,u,v,w⟩ := d (C p)
    have a := m q
    rw [u,v,w] at a
    linarith only [a,m p]
  refine ⟨fun i => Y i - Y t, ?_, sub_self _, fun p => by linarith only [law p]⟩
  have lo (i) : Y t ≤ Y i := by
    by_contra! ht
    apply lt_irrefl (Y t)
    apply graph_back h b c (fun j => Y j < Y t) _ i ht t
    intro p hp
    have a := law p
    simp only [if_neg (show t ≠ C p from fun E => hp.ne (congrArg Y E.symm))] at a
    split_ifs at a <;> linarith only [a,hp]
  refine graph_back h b c (fun i => Y i - Y t = 0 ∨ Y i - Y t = 1) ?_ t (Or.inl (sub_self _))
  intro p hp
  have a := law p
  split_ifs at a with u v w
  · left; rw [v]; linarith only [a]
  · left; rcases hp with z|z <;> linarith only [z,a,lo (B p)]
  · right; rw [w]; linarith only [a]
  · rw [show Y (B p) = Y (C p) by linarith only [a]]
    exact hp

variable {A B C : (Fin 6 × Fin 7) → (Fin 7)} {F : (Fin 7) → (Fin 7 → ℚ)} {b : ℕ}
theorem getBase (d : (∀ i, ∃ p, A p = i ∧ B p = i ∧ C p = i)) (bR : (∀ h : Fin 6, Bijective (fun i => B (h,i)))) (cR : (∀ h : Fin 6, Bijective (fun i => C (h,i))))
    (bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (free : (∀ t : (Fin 7), ∃ Y Z : (Fin 7 → ℚ), ∀ p, (if t=(A p) then (1:ℚ) else 0) + Y (B p) + Z (C p) = 0)) :
    ∃ (F : (Fin 7) → (Fin 7 → ℚ)) (b : ℕ), ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ))) := by
  choose Y Z m using free
  choose F bit zero law using fun t => unit_normal d bR cR bc t (m t)
  have wt (p) : ∑ t, F t (B p) = ∑ t, F t (C p) := by
    have h := sum_congr (s₁:=univ) rfl (fun t _ => law t p)
    simpa [sum_add_distrib] using h
  let T := univ.filter fun t => F t 0 = 1
  refine ⟨F,T.card,bit,law,zero,fun i => ?_⟩
  rw [graph_const bc (fun j => ∑ t, F t j) wt 0 i]
  have eq (t) : F t 0 = if F t 0 = 1 then (1:ℚ) else 0 := by
    rcases bit t 0 with a|a <;> simp [a]
  exact (sum_congr rfl (fun t _ => eq t)).trans (by simp [T])

theorem columns_pos (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ)))) (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) : 0 < b := by
  by_contra! h
  have z (t i) : F t i = 0 := by
    have r := single_le_sum (f:=fun j => F j i) (s:=univ)
      (fun j _ => by rcases a.1 j i with e'|e' <;> simp [e']) (mem_univ t)
    rw [a.2.2.2,show b=0 by omega,Nat.cast_zero] at r
    rcases a.1 t i with H|H
    · exact H
    · linarith
  have bad := graph_const ac (fun row : Fin 7 => if 0=row then (1:ℚ) else 0) (fun p => by simpa [z] using a.2.1 0 p) 0 1
  norm_num at bad

theorem columns_apply (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ)))) (X : (Fin 7 → ℚ)) (p : (Fin 6 × Fin 7)) :
    X (A p) + (∑ j, X j * F j (B p)) = X (C p) + (∑ j, X j * F j (C p)) := by
  have H := sum_congr (s₁:=univ) rfl (fun t _ => congrArg (fun x => X t * x) (a.2.1 t p))
  simpa [mul_add,sum_add_distrib,mul_ite] using H

theorem columns_reverse (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ)))) (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) : (∀ t : (Fin 7), ∃ Y Z : (Fin 7 → ℚ), ∀ p, (if t=(B p) then (1:ℚ) else 0) + Y (A p) + Z (C p) = 0) := by
  have nz : (b:ℚ) ≠ 0 := by exact_mod_cast (columns_pos a ac).ne'
  let Mtx : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) := {
    toFun := fun X i => ∑ t, X t * F t i
    map_add' := by intros; ext i; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; ext i; simp [mul_sum,mul_assoc] }
  have inj : Injective (Mtx) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X h
    have eq (i) : X i = X 0 := by
      apply graph_const ac X _ 0 i
      intro p
      change Mtx X = 0 at h
      have u := columns_apply a X p
      change X (A p) + Mtx X (B p) = X (C p) + Mtx X (C p) at u
      simpa [h] using u
    have z : (Mtx X) 0 = 0 := congrFun h _
    change (∑ t, X t * F t 0) = 0 at z
    simp_rw [eq,← mul_sum,a.2.2.2] at z
    exact funext fun i => (eq i).trans ((mul_eq_zero.mp z).resolve_right nz)
  intro t
  obtain ⟨X,h⟩ := (Mtx).surjective_of_injective inj (fun row : Fin 7 => if t=row then (1:ℚ) else 0)
  refine ⟨X,fun i => -(X i + (if t=i then (1:ℚ) else 0)),fun p => ?_⟩
  have r := columns_apply a X p
  change X (A p) + Mtx X (B p) = X (C p) + Mtx X (C p) at r
  rw [h] at r
  dsimp
  linarith only [r]

theorem znaturals (f : (Fin 7 → ℚ)) (bit : ∀ t, f t = 0 ∨ f t = 1) :
    ∃ n : ℕ, n ≤ 7 ∧ ∑ t, f t = (n:ℚ) := by
  have eq (t) : f t = if f t = 1 then (1:ℚ) else 0 := by
    rcases bit t with a|a <;> simp [a]
  refine ⟨(univ.filter fun t => f t = 1).card,?_,?_⟩
  · simpa using card_le_univ (univ.filter fun t => f t = 1)
  · exact (sum_congr rfl (fun t _ => eq t)).trans (by simp)

theorem columns_compl (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ))))  : ∃ (G : (Fin 7) → (Fin 7 → ℚ)) (c : ℕ), ((∀ t i, G t i = 0 ∨ G t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + G t (C p) = (if t=(B p) then (1:ℚ) else 0) + G t (B p)) ∧
      (∀ t, G t t = 0) ∧ (∀ i, ∑ t, G t i = (c:ℚ))) ∧ b+c=6 ∧ ∀ t i, G t i + F t i + (if t=i then (1:ℚ) else 0) = 1 := by
  let G := fun t i => 1 - (if t=i then (1:ℚ) else 0) - F t i
  have bits (t i) : G t i = 0 ∨ G t i = 1 := by
    by_cases h : t = i
    · subst i; simp [G,a.2.2.1]
    · rcases a.1 t i with v|v <;> simp [G,h,v]
  obtain ⟨n,_,eq⟩ := znaturals (fun t => G t 0) (fun t => bits t 0)
  have weigh (i) : ∑ t, G t i = 6 - (b:ℚ) := by
    simp [G,sum_sub_distrib,a.2.2.2]
    ring
  have e' : b+n=6 := by
    have k : (b:ℚ)+n=6 := by linarith only [weigh 0,eq]
    exact_mod_cast k
  refine ⟨G,n,⟨bits,?_,by intro t; simp [G,a.2.2.1],fun i => (weigh i).trans ((weigh 0).symm.trans eq)⟩,e',by intros; unfold G; ring⟩
  intro t p
  unfold G
  linarith only [a.2.1 t p]

theorem columns_eqinv {G : (Fin 7) → (Fin 7 → ℚ)} {g : ℕ} (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ)))) (u : ((∀ t i, G t i = 0 ∨ G t i = 1) ∧
      (∀ t p, (if t=(B p) then (1:ℚ) else 0) + G t (A p) = (if t=(C p) then (1:ℚ) else 0) + G t (C p)) ∧
      (∀ t, G t t = 0) ∧ (∀ i, ∑ t, G t i = (g:ℚ))))
    (bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (t i j : (Fin 7)) :
    (fun i => ∑ j, G t j * F j i) j - (if t=j then (1:ℚ) else 0) = (fun i => ∑ j, G t j * F j i) i - (if t=i then (1:ℚ) else 0) := by
  apply graph_const bc (fun j => (fun i => ∑ j, G t j * F j i) j - (if t=j then (1:ℚ) else 0)) _ i j
  intro p
  linarith only [columns_apply a (G t) p,u.2.1 t p]

theorem columns_two {G : (Fin 7) → (Fin 7 → ℚ)} {g : ℕ} (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ)))) (_u : ((∀ t i, G t i = 0 ∨ G t i = 1) ∧
      (∀ t p, (if t=(B p) then (1:ℚ) else 0) + G t (A p) = (if t=(C p) then (1:ℚ) else 0) + G t (C p)) ∧
      (∀ t, G t t = 0) ∧ (∀ i, ∑ t, G t i = (g:ℚ))))
    (_bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (p q r : (Fin 6 × Fin 7))
    (kq : C p = C q) (kr : C p = C r)
    (pq : A p ≠ A q) (pr : A p ≠ A r) (qr : A q ≠ A r)
    (le : b ≤ 2) :
    b = 2 ∧ ∀ t, (fun i => ∑ j, G t j * F j i) (B p) + (fun i => ∑ j, G t j * F j i) (B q) + (fun i => ∑ j, G t j * F j i) (B r) =
       2 * (G t (C p) + (fun i => ∑ j, G t j * F j i) (C p)) := by
  let U := fun i => (if i=(C p) then (1:ℚ) else 0) + F i (C p)
  have nonneg (i j) : 0 ≤ F i j := by rcases a.1 i j with h|h <;> simp [h]
  have law (i) : (if i=(A p) then (1:ℚ) else 0) + F i (B p) = U i ∧
      (if i=(A q) then (1:ℚ) else 0) + F i (B q) = U i ∧ (if i=(A r) then (1:ℚ) else 0) + F i (B r) = U i := by
    exact ⟨a.2.1 i p,by rw [a.2.1,← kq],by rw [a.2.1,← kr]⟩
  have pos (i) : (if i=(A p) then (1:ℚ) else 0) + (if i=(A q) then (1:ℚ) else 0) + (if i=(A r) then (1:ℚ) else 0) ≤ U i := by
    by_cases x : i = A p
    · subst i
      have m := (law (A p)).1
      simp only [if_neg pq,if_neg pr] at m ⊢
      linarith only [m,nonneg (A p) (B p)]
    by_cases y : i = A q
    · subst i
      have m := (law (A q)).2.1
      simp only [if_neg x,if_neg qr] at m ⊢
      linarith only [m,nonneg (A q) (B q)]
    have m := (law i).2.2
    simp only [if_neg x,if_neg y] at m ⊢
    linarith only [m,nonneg i (B r)]
  have hs : (∑ i, (U i - ((if i=(A p) then (1:ℚ) else 0) + (if i=(A q) then (1:ℚ) else 0) + (if i=(A r) then (1:ℚ) else 0)))) = (b:ℚ) - 2 := by
    simp [U,sum_sub_distrib,sum_add_distrib,a.2.2.2]; ring
  have zn := sum_nonneg (s:=univ) (fun i _ => sub_nonneg.mpr (pos i))
  rw [hs] at zn
  have h : b = 2 := le_antisymm le (by exact_mod_cast (sub_nonneg.mp zn))
  rw [h] at hs
  norm_num only [Nat.cast_ofNat,sub_self] at hs
  have eq := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => sub_nonneg.mpr (pos i))).mp hs
  refine ⟨h,fun t => ?_⟩
  have fixed (i) : F i (B p) + F i (B q) + F i (B r) = 2 * U i := by
    linarith only [(law i).1,(law i).2.1,(law i).2.2,eq i (mem_univ _)]
  have dist : ∑ i, G t i * U i = G t (C p) + (fun i => ∑ j, G t j * F j i) (C p) := by
    simp [U,mul_add,mul_ite,sum_add_distrib]
  rw [← dist, mul_sum]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by linarith only [congrArg (fun x => G t i * x) (fixed i)] 

theorem twoStars (ac : (18 ≤ (univ.image (fun p => (A p,C p))).card)) (bounded : ∀ k T, (∀ i ∈ T, ∃ p, A p = i ∧ C p = k) →
    (T : Finset (Fin 7)).card ≤ 3) : ∃ k l, k ≠ l ∧ (∃ p q r, C p = k ∧ C q = k ∧ C r = k ∧ A p ≠ A q ∧ A p ≠ A r ∧ A q ≠ A r) ∧ (∃ p q r, C p = l ∧ C q = l ∧ C r = l ∧ A p ≠ A q ∧ A p ≠ A r ∧ A q ≠ A r) := by
  let W := univ.image (fun p => (A p,C p))
  let T := fun k => univ.filter fun i => (i,k) ∈ W
  have eq (k i) : i ∈ T k ↔ ∃ p, A p = i ∧ C p = k := by simp [T,W]
  have bound (k) : (T k).card ≤ 3 := bounded k _ (fun i => (eq k i).mp)
  have star (k) (h : 3 ≤ (T k).card) : (∃ p q r, C p = k ∧ C q = k ∧ C r = k ∧ A p ≠ A q ∧ A p ≠ A r ∧ A q ≠ A r) := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (T k).card by omega)
    obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1 < ((T k).erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨p,hp,x⟩ := (eq k a).mp ha
    obtain ⟨q,hq,y⟩ := (eq k b).mp (mem_erase.mp hb).2
    obtain ⟨r,hr,z⟩ := (eq k c).mp (mem_erase.mp hc).2
    exact ⟨p,q,r,x,y,z,by rw [hp,hq]; exact (mem_erase.mp hb).1.symm,
      by rw [hp,hr]; exact (mem_erase.mp hc).1.symm, by rwa [hq,hr]⟩
  have tot : 18 ≤ ∑ k, (T k).card := by
    have sum := card_eq_sum_card_fiberwise (s:=W) (t:=univ) (f:=Prod.snd)
      (fun _ _ => mem_univ _)
    apply le_trans ac
    rw [sum]
    apply sum_le_sum
    intro k _
    rw [← card_image_of_injOn (f:=Prod.fst) (by
      intro x hx y hy hh
      exact Prod.ext hh ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))]
    apply card_le_card
    rintro _ h
    obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨m,he⟩ := mem_filter.mp hh
    change j = k at he
    subst j
    exact mem_filter.mpr ⟨mem_univ _,m⟩
  obtain ⟨k,_,m⟩ := exists_max_image univ (fun i => (T i).card) univ_nonempty
  have hk : 3 ≤ (T k).card := by
    by_contra! h
    have t := tot.trans (sum_le_sum (fun i hi => (m i hi).trans (show (T k).card ≤ 2 by omega)))
    norm_num at t
  by_contra bad
  rw [← add_sum_erase _ _ (mem_univ k)] at tot
  have u : ∑ i ∈ univ.erase k, (T i).card ≤ ∑ _i ∈ univ.erase k, 2 := by
    refine sum_le_sum fun i hi => ?_
    by_contra! h
    exact bad ⟨k,i,(mem_erase.mp hi).1.symm,star k hk,star i h⟩
  have e0 : (univ.erase k).card = 6 := by simp
  rw [sum_const,e0,smul_eq_mul] at u
  have := bound k
  omega

theorem columns_min {G : (Fin 7) → (Fin 7 → ℚ)} {g : ℕ} (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ))))
    (u : ((∀ t i, G t i = 0 ∨ G t i = 1) ∧
      (∀ t p, (if t=(B p) then (1:ℚ) else 0) + G t (A p) = (if t=(C p) then (1:ℚ) else 0) + G t (C p)) ∧
      (∀ t, G t t = 0) ∧ (∀ i, ∑ t, G t i = (g:ℚ)))) (bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (ac_conn : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (ab : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) (data_d : (∀ i, ∃ p, A p = i ∧ B p = i ∧ C p = i)) (ac : (18 ≤ (univ.image (fun p => (A p,C p))).card)) : 3 ≤ b := by
  by_contra! h
  have bound (k : (Fin 7)) (T : Finset (Fin 7)) (ht : ∀ i ∈ T, ∃ p, A p = i ∧ C p = k) :
      T.card ≤ 3 := by
    have pos (i) : 0 ≤ F i k := by rcases a.1 i k with z|z <;> simp [z]
    have sub : (T.card:ℚ) ≤ ∑ i, ((if i=k then (1:ℚ) else 0) + F i k) := by
      rw [show (T.card:ℚ) = ∑ i, if i ∈ T then (1:ℚ) else 0 by simp]
      apply sum_le_sum
      intro i _
      by_cases ht' : i ∈ T
      · rw [if_pos ht']
        obtain ⟨p,x,y⟩ := ht i ht'
        have m := a.2.1 i p
        rw [x,y,show (if i=i then (1:ℚ) else 0) = 1 by simp] at m
        rcases a.1 i (B p) with z|z <;> linarith only [m,z]
      · rw [if_neg ht']; split <;> linarith only [pos i]
    simp [sum_add_distrib,a.2.2.2] at sub
    exact_mod_cast sub.trans (show 1 + (b:ℚ) ≤ (3:ℚ) by exact_mod_cast (show 1+b≤3 by omega))
  obtain ⟨k,l,kl,r,s⟩ := twoStars ac bound
  have star (i : (Fin 7)) (hi : (∃ p q r, C p = i ∧ C q = i ∧ C r = i ∧ A p ≠ A q ∧ A p ≠ A r ∧ A q ≠ A r)) :
      ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ t, (fun i => ∑ j, G t j * F j i) x + (fun i => ∑ j, G t j * F j i) y + (fun i => ∑ j, G t j * F j i) z =
        2 * (G t i + (fun i => ∑ j, G t j * F j i) i) := by
    obtain ⟨p,q,v,pp,qq,vv,pq,pv,qv⟩ := hi
    have unique (a1 a2 : (Fin 6 × Fin 7)) (m1 : C a1 = i) (m2 : C a2 = i) (ne : A a1 ≠ A a2) : B a1 ≠ B a2 := by
      intro e'
      have t := a.2.1 (A a1) a1
      have w := a.2.1 (A a1) a2
      rw [e',m1] at t
      rw [m2] at w
      simp only [if_neg ne,if_true] at t w
      linarith only [t,w]
    refine ⟨B p,B q,B v,unique p q pp qq pq,unique p v pp vv pv,unique q v qq vv qv,?_⟩
    rw [← pp]
    exact (columns_two a u bc p q v (pp.trans qq.symm) (pp.trans vv.symm) pq pv qv (by omega)).2
  obtain ⟨x,y,z,xy,xz,yz,first⟩ := star k r
  obtain ⟨x',y',z',xy',xz',yz',second⟩ := star l s
  have same (t : (Fin 7)) : (fun i => ∑ j, G t j * F j i) k - (fun i => ∑ j, G t j * F j i) l = (if t=k then (1:ℚ) else 0) - (if t=l then (1:ℚ) else 0) := by
    linarith only [columns_eqinv a u bc t l k]
  have val (t : (Fin 7)) :
      ((if t=x then (1:ℚ) else 0) + (if t=y then (1:ℚ) else 0) + (if t=z then (1:ℚ) else 0)) - ((if t=x' then (1:ℚ) else 0) + (if t=y' then (1:ℚ) else 0) + (if t=z' then (1:ℚ) else 0)) =
      2 * ((G t k + (if t=k then (1:ℚ) else 0)) - (G t l + (if t=l then (1:ℚ) else 0))) := by
    linarith only [first t, second t, columns_eqinv a u bc t k x, columns_eqinv a u bc t k y,
      columns_eqinv a u bc t k z, columns_eqinv a u bc t k x', columns_eqinv a u bc t k y', columns_eqinv a u bc t k z',same t]
  have per (x₁ x₂ x₃ : (Fin 7)) (ab : x₁ ≠ x₂) (af : x₁ ≠ x₃) (bf : x₂ ≠ x₃)
      (t : (Fin 7)) : (fun row : Fin 7 => if t=row then (1:ℚ) else 0) x₁ + (fun row : Fin 7 => if t=row then (1:ℚ) else 0) x₂ + (fun row : Fin 7 => if t=row then (1:ℚ) else 0) x₃ = 0 ∨ (fun row : Fin 7 => if t=row then (1:ℚ) else 0) x₁ + (fun row : Fin 7 => if t=row then (1:ℚ) else 0) x₂ + (fun row : Fin 7 => if t=row then (1:ℚ) else 0) x₃ = 1 := by
    dsimp only; split_ifs <;> norm_num <;> grind
  have bits (i : (Fin 7)) : G i k + (if i=k then (1:ℚ) else 0) = 0 ∨ G i k + (if i=k then (1:ℚ) else 0) = 1 := by
    by_cases e' : i = k
    · subst i; simp [u.2.2.1]
    · simpa [e'] using u.1 i k
  have force (t : (Fin 7)) : G t k + (if t=k then (1:ℚ) else 0) = G t l + (if t=l then (1:ℚ) else 0) := by
    have bits' : G t l + (if t=l then (1:ℚ) else 0) = 0 ∨ G t l + (if t=l then (1:ℚ) else 0) = 1 := by
      by_cases e' : t = l
      · subst t; simp [u.2.2.1]
      · simpa [e'] using u.1 t l
    rcases per x y z xy xz yz t with a1|a1 <;>
      rcases per x' y' z' xy' xz' yz' t with a2|a2 <;>
      rcases bits t with a3|a3 <;> rcases bits' with a4|a4 <;> linarith only [a1,a2,a3,a4,val t]
  have contra (t) : (if t=k then (1:ℚ) else 0) + F t k = (if t=l then (1:ℚ) else 0) + F t l := by
    have h' := sum_congr (s₁:=univ) rfl (fun i _ => congrArg (fun x => F t i * x) (force i))
    have eq (i) : ∑ j, F t j * (G j i + (if j=i then (1:ℚ) else 0)) = (fun i => ∑ j, F t j * G j i) i + F t i := by
      simp [mul_add,sum_add_distrib,mul_ite]
    rw [eq,eq] at h'
    linarith only [h',columns_eqinv u a (show (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ) by exact ac_conn) t k l]
  obtain ⟨L,c,f,_,_⟩ := columns_compl a
  obtain ⟨X,Z,m⟩ := columns_reverse f ab k
  have eq : (fun i => ∑ j, X j * L j i) k = (fun i => ∑ j, X j * L j i) l := by
    change (∑ t, X t * L t k) = (∑ t, X t * L t l)
    apply sum_congr rfl
    intro t _
    have E := f.2.1 t
    have cst := graph_const bc (fun i => L t i + F t i + (if t=i then (1:ℚ) else 0))
      (fun p => by linarith only [E p,a.2.1 t p]) l k
    rw [show L t k = L t l by linarith only [cst,contra t]]
  have u' := graph_const (graph_symm bc) (fun i => (fun i => ∑ j, X j * L j i) i - (if k=i then (1:ℚ) else 0)) (by
    intro p
    have v (i) : (if k=i then (1:ℚ) else 0) + X i + Z i = 0 := by
      obtain ⟨q,qa,qb,qc⟩ := data_d i
      simpa [qa,qb,qc] using m q
    linarith only [columns_apply f X p,m p,v (B p)]) k l
  rw [eq, show (if k=k then (1:ℚ) else 0) = 1 by simp,show (if k=l then (1:ℚ) else 0) = 0 by simp [kl]] at u'
  linarith

theorem balanced (d : (∀ i, ∃ p, A p = i ∧ B p = i ∧ C p = i)) (ar : (∀ h : Fin 6, Bijective (fun i => A (h,i)))) (br : (∀ h : Fin 6, Bijective (fun i => B (h,i)))) (cr : (∀ h : Fin 6, Bijective (fun i => C (h,i))))
    (ab : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ))
    (lab : (18 ≤ (univ.image (fun p => (A p,B p))).card)) (lac : (18 ≤ (univ.image (fun p => (A p,C p))).card)) (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ)))) : b = 3 := by
  obtain ⟨G,g,z⟩ := getBase (A:=B) (B:=A) (C:=C) (by
    intro i; obtain ⟨p,x,y,w⟩ := d i; exact ⟨p,y,x,w⟩) ar cr ac (columns_reverse a ac)
  have h := columns_min a z bc ac ab d lac
  obtain ⟨L,c,f,bc',_⟩ := columns_compl a
  have d' : (∀ i, ∃ p, A p = i ∧ C p = i ∧ B p = i) := by intro i; obtain ⟨p,x,y,w⟩ := d i; exact ⟨p,x,w,y⟩
  obtain ⟨U,m,v⟩ := getBase (A:=C) (B:=A) (C:=B) (by
    intro i; obtain ⟨p,x,y,w⟩ := d i; exact ⟨p,w,x,y⟩) ar br ab (columns_reverse f ab)
  have h' := columns_min f v (graph_symm bc) ab ac d' lab
  omega

open Finset Function
open scoped Classical
variable {A B C : (Fin 6 × Fin 7) → (Fin 7)} {F : (Fin 7) → (Fin 7 → ℚ)}
theorem hall (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (3:ℚ)))) (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ))
    (R T : Finset (Fin 7)) (cover : ∀ i ∈ R, ∀ t, F t i ≠ 0 → t ∈ T) :
    R.card ≤ T.card := by
  by_contra! h
  have miss := fun t => show t ∉ T → ∀ i ∈ R, F t i = 0 from fun n i m =>
    by_contra fun u => n (cover i m t u)
  let Mtx : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) := {
    toFun := fun X i => ∑ t, X t * F t i
    map_add' := by intros; ext i; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; ext i; simp [mul_sum,mul_assoc] }
  let V0 := fun X : (Fin 7 → ℚ) => fun i : T => X i
  let m : (Fin 7 → ℚ) →ₗ[ℚ] ((T → ℚ) × ((univ \ R : Finset (Fin 7)) → ℚ)) :=
    { toFun := fun X => (V0 X, fun i => Mtx X i)
      map_add' := by intros; ext <;> simp [V0]
      map_smul' := by intros; ext <;> simp [V0] }
  have inj : Injective m := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X ex
    have zx (i) (hi : i ∈ T) : X i = 0 := congrFun (congrArg Prod.fst ex) ⟨i,hi⟩
    have zy : Mtx X = 0 := by
      ext i
      by_cases z : i ∈ R
      · change (∑ t, X t * F t i) = 0
        apply sum_eq_zero
        intro t _
        by_cases u : t ∈ T
        · rw [zx _ u,zero_mul]
        · rw [miss _ u i z,mul_zero]
      · exact congrFun (congrArg Prod.snd ex) ⟨i,mem_sdiff.mpr ⟨mem_univ _,z⟩⟩
    have inj' : Injective (Mtx) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro W w
      have rel (i) : W i = W 0 := by
        apply graph_const ac W _ 0 i
        intro p
        have u := columns_apply a W p
        change W (A p) + Mtx W (B p) = W (C p) + Mtx W (C p) at u
        simpa [w] using u
      have z : (Mtx W) 0 = 0 := congrFun w _
      change (∑ t, W t * F t 0) = 0 at z
      simp_rw [rel,← mul_sum,a.2.2.2] at z
      exact funext fun i => by rw [rel]; change W 0 = 0; norm_num at z; exact z
    exact (injective_iff_map_eq_zero _).mp inj' X zy
  have h' := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ R),card_univ,Fintype.card_fin] at h'
  have sz : R.card ≤ 7 := by simpa using card_le_univ R
  omega

namespace Packet
theorem memN (B U : (Fin 7) → Finset (Fin 7)) (k i) : i ∈ (univ.filter fun row => B row ⊆ U k) ↔ B i ⊆ U k := by simp

theorem small (B U : (Fin 7) → Finset (Fin 7))
    (_three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (_bi : Injective B) (_ui : Injective U)
    (full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) (k) : ((univ.filter fun row => B row ⊆ U k)).card ≤ 4 :=
  (full _ _ (fun i => (memN B U k i).mp)).trans_eq (four _)

theorem common (B U : (Fin 7) → Finset (Fin 7))
    (_three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (_bi : Injective B) (ui : Injective U)
    (_full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) {k l} (ne : k ≠ l) : (U k ∩ U l).card ≤ 3 := by
  by_contra! h
  have le : U k ∩ U l ⊆ U k := inter_subset_left
  have r : U k ∩ U l ⊆ U l := inter_subset_right
  exact ne (ui ((eq_of_subset_of_card_le le (by rw [four]; omega)).symm.trans
    (eq_of_subset_of_card_le r (by rw [four]; omega))))
theorem once (B U : (Fin 7) → Finset (Fin 7))
    (three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (bi : Injective B) (ui : Injective U)
    (full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) {k l} (ne : k ≠ l) : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)).card ≤ 1 := by
  have fix (i) (hi : i ∈ (univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)) : B i = U k ∩ U l := by
    obtain ⟨x,y⟩ := mem_inter.mp hi
    apply eq_of_subset_of_card_le (subset_inter ((memN B U _ _).mp x) ((memN B U _ _).mp y))
    exact (common B U three four bi ui full ne).trans_eq (three i).symm
  exact card_le_one.mpr fun i hi j hj => bi ((fix i hi).trans (fix j hj).symm)

theorem overlap (B U : (Fin 7) → Finset (Fin 7))
    (three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (_bi : Injective B) (_ui : Injective U)
    (_full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) {k l} (h : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)).Nonempty) : (U k ∪ U l).card ≤ 5 := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨x,y⟩ := mem_inter.mp hi
  have le := card_le_card (subset_inter ((memN B U _ _).mp x) ((memN B U _ _).mp y))
  rw [three] at le
  have eq := card_union_add_card_inter (U k) (U l)
  rw [four,four] at eq
  omega

theorem joined (B U : (Fin 7) → Finset (Fin 7))
    (three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (bi : Injective B) (ui : Injective U)
    (full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) {k l} (ne : k ≠ l) (h : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)).Nonempty)
    (x : 3 ≤ ((univ.filter fun row => B row ⊆ U k)).card) (y : 3 ≤ ((univ.filter fun row => B row ⊆ U l)).card) :
    ((univ.filter fun row => B row ⊆ U k)).card = 3 ∧ ((univ.filter fun row => B row ⊆ U l)).card = 3 ∧ ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l)).card = 5 := by
  have le := full ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l)) (U k ∪ U l) (by
    intro i hi
    rcases mem_union.mp hi with z|z
    · exact Subset.trans ((memN B U _ _).mp z) subset_union_left
    · exact Subset.trans ((memN B U _ _).mp z) subset_union_right)
  have a1 := overlap B U three four bi ui full h
  have a2 := once B U three four bi ui full ne
  have a3 := card_union_add_card_inter ((univ.filter fun row => B row ⊆ U k)) ((univ.filter fun row => B row ⊆ U l))
  omega

theorem no_three (B U : (Fin 7) → Finset (Fin 7))
    (three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (bi : Injective B) (ui : Injective U)
    (full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) {k l m} (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m)
    (x : 3 ≤ ((univ.filter fun row => B row ⊆ U k)).card) (y : 3 ≤ ((univ.filter fun row => B row ⊆ U l)).card) (z : 3 ≤ ((univ.filter fun row => B row ⊆ U m)).card)
    (h : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)).Nonempty) (w : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U m)).Nonempty) : False := by
  let R := ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l)) ∪ (univ.filter fun row => B row ⊆ U m)
  let T := (U k ∪ U l) ∪ U m
  have le : R.card ≤ T.card := full R T (by
    intro i hi
    rcases mem_union.mp hi with a|a
    · rcases mem_union.mp a with t|t
      · exact ((memN B U _ _).mp t).trans (subset_union_left.trans subset_union_left)
      · exact ((memN B U _ _).mp t).trans (subset_union_right.trans subset_union_left)
    · exact ((memN B U _ _).mp a).trans subset_union_right)
  have uc : T.card ≤ 6 := by
    have sub : T ⊆ (U k ∪ U l) ∪ (U m \ U k) := by unfold T; grind
    have sz := card_sdiff_add_card_eq_card (show U k ⊆ U k ∪ U m from subset_union_left)
    rw [union_sdiff_left, four] at sz
    have up := (card_le_card sub).trans (card_union_le _ _)
    have := overlap B U three four bi ui full w
    have := overlap B U three four bi ui full h
    omega
  have ub := (joined B U three four bi ui full kl h x y).2.2
  have e0 := card_union_add_card_inter ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l)) ((univ.filter fun row => B row ⊆ U m))
  change R.card + _ = _ at e0
  have one := once B U three four bi ui full km
  have two := once B U three four bi ui full lm
  have inter : ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l)) ∩ (univ.filter fun row => B row ⊆ U m) ⊆ ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U m)) ∪ ((univ.filter fun row => B row ⊆ U l) ∩ (univ.filter fun row => B row ⊆ U m)) := by grind
  have ineq := (card_le_card inter).trans (card_union_le _ _)
  have next : R.card = 6 := by omega
  obtain ⟨i,hi,hn⟩ : ∃ i ∈ (univ.filter fun row => B row ⊆ U l) ∩ (univ.filter fun row => B row ⊆ U m), i ∉ (univ.filter fun row => B row ⊆ U k) := by
    by_contra! u
    have sub : ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l)) ∩ (univ.filter fun row => B row ⊆ U m) ⊆ (univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U m) := by grind
    have := card_le_card sub
    omega
  have miss : ¬ B i ⊆ U k := fun z => hn ((memN B U k i).mpr z)
  obtain ⟨t,ht,nt⟩ := not_subset.mp miss
  have mem : t ∈ U l ∧ t ∈ U m := ⟨(memN B U l i).mp (mem_inter.mp hi).1 ht,
    (memN B U m i).mp (mem_inter.mp hi).2 ht⟩
  have same (j) (n : t ∈ U j) (s : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U j)).Nonempty) : U j ⊆ insert t (U k) := by
    have sub : insert t (U k) ⊆ U k ∪ U j := by grind
    have lim := overlap B U three four bi ui full s
    have eq := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem nt,four]; exact lim)
    exact subset_union_right.trans (le_of_eq eq.symm)
  have sub : T ⊆ insert t (U k) := by
    have a1 := same l mem.1 h
    have a2 := same m mem.2 w
    unfold T; grind
  have endgame := card_le_card sub
  rw [card_insert_of_notMem nt,four] at endgame
  omega

theorem center_free (B U : (Fin 7) → Finset (Fin 7))
    (three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (bi : Injective B) (ui : Injective U)
    (full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) {k l m} (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m)
    (x : 3 ≤ ((univ.filter fun row => B row ⊆ U k)).card) (y : 3 ≤ ((univ.filter fun row => B row ⊆ U l)).card) (z : 3 ≤ ((univ.filter fun row => B row ⊆ U m)).card) : False := by
  have far (i j) (h : ¬((univ.filter fun row => B row ⊆ U i) ∩ (univ.filter fun row => B row ⊆ U j)).Nonempty) : ((univ.filter fun row => B row ⊆ U i) ∩ (univ.filter fun row => B row ⊆ U j)).card = 0 :=
    card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  have stuck (i j k) (a : 3 ≤ ((univ.filter fun row => B row ⊆ U i)).card) (b : 3 ≤ ((univ.filter fun row => B row ⊆ U j)).card)
      (c : 3 ≤ ((univ.filter fun row => B row ⊆ U k)).card) (h : ¬ ((univ.filter fun row => B row ⊆ U i) ∩ (univ.filter fun row => B row ⊆ U j)).Nonempty) (r : ¬ ((univ.filter fun row => B row ⊆ U i) ∩ (univ.filter fun row => B row ⊆ U k)).Nonempty)
      (t : j ≠ k) : False := by
    have e := card_union_add_card_inter ((univ.filter fun row => B row ⊆ U j)) ((univ.filter fun row => B row ⊆ U k))
    have q := once B U three four bi ui full t
    have sub : (univ.filter fun row => B row ⊆ U i) ∪ ((univ.filter fun row => B row ⊆ U j) ∪ (univ.filter fun row => B row ⊆ U k)) ⊆ univ := subset_univ _
    have sz := card_le_card sub
    have top : (univ : Finset (Fin 7)).card = 7 := by simp
    have both : ((univ.filter fun row => B row ⊆ U i) ∩ ((univ.filter fun row => B row ⊆ U j) ∪ (univ.filter fun row => B row ⊆ U k))).card = 0 := by
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      intro hu
      obtain ⟨v,hv⟩ := hu
      obtain ⟨m1,m2⟩ := mem_inter.mp hv
      exact (mem_union.mp m2).elim (fun u => h ⟨v,mem_inter.mpr ⟨m1,u⟩⟩)
        (fun u => r ⟨v,mem_inter.mpr ⟨m1,u⟩⟩)
    have count := card_union_add_card_inter ((univ.filter fun row => B row ⊆ U i)) ((univ.filter fun row => B row ⊆ U j) ∪ (univ.filter fun row => B row ⊆ U k))
    omega
  have symm (i j) (e : ((univ.filter fun row => B row ⊆ U i) ∩ (univ.filter fun row => B row ⊆ U j)).Nonempty) : ((univ.filter fun row => B row ⊆ U j) ∩ (univ.filter fun row => B row ⊆ U i)).Nonempty := by rwa [inter_comm]
  by_cases h : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)).Nonempty
  · by_cases w : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U m)).Nonempty
    · exact no_three B U three four bi ui full kl km lm x y z h w
    by_cases v : ((univ.filter fun row => B row ⊆ U l) ∩ (univ.filter fun row => B row ⊆ U m)).Nonempty
    · exact no_three B U three four bi ui full kl.symm lm km y x z (symm _ _ h) v
    exact stuck m k l z x y (fun n => w (symm _ _ n)) (fun n => v (symm _ _ n)) kl
  by_cases w : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U m)).Nonempty
  · by_cases v : ((univ.filter fun row => B row ⊆ U l) ∩ (univ.filter fun row => B row ⊆ U m)).Nonempty
    · exact no_three B U three four bi ui full km.symm lm.symm kl z x y (symm _ _ w) (symm _ _ v)
    exact stuck l k m y x z (fun n => h (symm _ _ n)) v km
  exact stuck k l m x y z h w lm

theorem cap (B U : (Fin 7) → Finset (Fin 7))
    (three : ∀ i, (B i).card = 3) (four : ∀ k, (U k).card = 4)
    (bi : Injective B) (ui : Injective U)
    (full : ∀ R T : Finset (Fin 7), (∀ i ∈ R, B i ⊆ T) → R.card ≤ T.card) : ∑ k, ((univ.filter fun row => B row ⊆ U k)).card < 18 := by
  let deg := fun k => ((univ.filter fun row => B row ⊆ U k)).card
  obtain ⟨k,_,hk⟩ := exists_max_image univ deg univ_nonempty
  let U0 := univ.erase k
  obtain ⟨l,hl,top⟩ := exists_max_image U0 deg (by
    rw [← card_pos,card_erase_of_mem (mem_univ k)]; simp)
  have kl := (mem_erase.mp hl).1.symm
  let W := U0.erase l
  have wc : W.card = 5 := by
    rw [show W=U0.erase l from rfl,card_erase_of_mem hl,show U0=univ.erase k from rfl,
      card_erase_of_mem (mem_univ k)]
    simp
  have low (m) (hm : m ∈ W) : ((univ.filter fun row => B row ⊆ U m)).card ≤ 2 := by
    by_contra! h
    have mU := (mem_erase.mp hm).2
    have b := top m mU
    have c := hk m (mem_univ m)
    exact center_free B U three four bi ui full kl (mem_erase.mp mU).1.symm (mem_erase.mp hm).1.symm
      ((Nat.succ_le_of_lt h).trans c) ((Nat.succ_le_of_lt h).trans b) h
  have sm := sum_le_sum low
  rw [sum_const,wc,smul_eq_mul] at sm
  have pair : ((univ.filter fun row => B row ⊆ U k)).card + ((univ.filter fun row => B row ⊆ U l)).card ≤ 7 := by
    by_cases h : ((univ.filter fun row => B row ⊆ U k) ∩ (univ.filter fun row => B row ⊆ U l)).Nonempty
    · have := once B U three four bi ui full kl
      have := overlap B U three four bi ui full h
      by_contra! bad
      have k4 := small B U three four bi ui full k
      have l4 := small B U three four bi ui full l
      obtain ⟨ek,_,_⟩ := joined B U three four bi ui full kl h (by omega) (by omega)
      omega
    · have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      have e := card_union_add_card_inter ((univ.filter fun row => B row ⊆ U k)) ((univ.filter fun row => B row ⊆ U l))
      have m := card_le_univ ((univ.filter fun row => B row ⊆ U k) ∪ (univ.filter fun row => B row ⊆ U l))
      rw [show Fintype.card (Fin 7) = 7 by rfl] at m
      omega
  rw [← add_sum_erase _ _ (mem_univ k),← add_sum_erase U0 _ hl]
  change _ + (_ + ∑ k ∈ W, ((univ.filter fun row => B row ⊆ U k)).card) < 18
  omega

end Packet
theorem columns_mat_card (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (3:ℚ)))) (i) : ((fun i => univ.filter (fun t => F t i ≠ 0)) i).card = 3 := by
  have eq (t) : F t i = if F t i ≠ 0 then (1:ℚ) else 0 := by
    rcases a.1 t i with u|u <;> simp [u]
  have h : (∑ t, F t i) = (((fun i => univ.filter (fun t => F t i ≠ 0)) i).card:ℚ) :=
    (sum_congr rfl (fun t _ => eq t)).trans (by rw [← sum_filter]; simp)
  rw [a.2.2.2] at h
  exact_mod_cast h.symm
theorem columns_mat_inj {b : ℕ} (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (b:ℚ))))
    (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) : Injective ((fun i => univ.filter (fun t => F t i ≠ 0))) := by
  intro i j h
  let Mtx : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) := {
    toFun := fun X i => ∑ t, X t * F t i
    map_add' := by intros; ext i; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; ext i; simp [mul_sum,mul_assoc] }
  obtain ⟨X,z⟩ := (Mtx).surjective_of_injective (show Injective (Mtx) by
    apply (injective_iff_map_eq_zero _).mpr
    intro W w
    have eq (i) : W i = W 0 := by
      apply graph_const ac W _ 0 i
      intro p
      have u := columns_apply a W p
      change W (A p) + Mtx W (B p) = W (C p) + Mtx W (C p) at u
      simpa [w] using u
    have z : Mtx W 0 = 0 := congrFun w _
    change (∑ t, W t * F t 0) = 0 at z
    simp_rw [eq,← mul_sum,a.2.2.2] at z
    have nz : (b:ℚ) ≠ 0 := by exact_mod_cast (columns_pos a ac).ne'
    exact funext fun i => (eq i).trans ((mul_eq_zero.mp z).resolve_right nz)) (fun row : Fin 7 => if i=row then (1:ℚ) else 0)
  by_contra ne
  have eq : Mtx X i = Mtx X j := by
    change (∑ t, X t * F t i) = (∑ t, X t * F t j)
    apply sum_congr rfl
    intro t _
    have r : F t i ≠ 0 ↔ F t j ≠ 0 := by
      simpa using (show t ∈ (fun i => univ.filter (fun t => F t i ≠ 0)) i ↔ t ∈ (fun i => univ.filter (fun t => F t i ≠ 0)) j by rw [h])
    rcases a.1 t i with v|v <;> rcases a.1 t j with w|w <;> simp [v,w] at r ⊢
  simp [z,ne] at eq

theorem no_balanced (a : ((∀ t i, F t i = 0 ∨ F t i = 1) ∧
      (∀ t p, (if t=(A p) then (1:ℚ) else 0) + F t (B p) = (if t=(C p) then (1:ℚ) else 0) + F t (C p)) ∧
      (∀ t, F t t = 0) ∧ (∀ i, ∑ t, F t i = (3:ℚ)))) (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (ab : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ))
    (lar : (18 ≤ (univ.image (fun p => (B p,C p))).card)) : False := by
  obtain ⟨L,c,f,g,bit⟩ := columns_compl a
  have g' : 3 + c = 6 := g
  have co (k) : ((fun i => univ.filter (fun t => L t i ≠ 0)) k).card = 3 := by
    have hc : c = 3 := by omega
    subst c; exact columns_mat_card f k
  let U := fun k : (Fin 7) => univ \ (fun i => univ.filter (fun t => L t i ≠ 0)) k
  have four (k) : (U k).card = 4 := by
    unfold U; rw [card_sdiff_of_subset (subset_univ _),co]; simp
  have ui : Injective U := by
    intro i j eq
    apply columns_mat_inj f ab
    ext t
    simpa [U] using not_congr (show t ∈ U i ↔ t ∈ U j by rw [eq])
  have cap := Packet.cap ((fun i => univ.filter (fun t => F t i ≠ 0))) U (columns_mat_card a) four (columns_mat_inj a ac) ui
    (fun R T sub => hall a ac R T fun i hi t ht => sub i hi (mem_filter.mpr ⟨mem_univ _,ht⟩))
  let W := univ.image (fun q => (B q,C q))
  have decomp := card_eq_sum_card_fiberwise (s:=W) (t:=univ) (f:=Prod.snd)
    (fun _ _ => mem_univ _)
  apply cap.not_ge
  apply le_trans lar
  rw [decomp]
  apply sum_le_sum
  intro k _
  rw [← card_image_of_injOn (f:=Prod.fst) (by
    intro x hx y hy hh
    exact Prod.ext hh ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))]
  apply card_le_card
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨raw,key⟩ := mem_filter.mp hx
  obtain ⟨q,_,rfl⟩ := mem_image.mp raw
  apply (Packet.memN ((fun i => univ.filter (fun t => F t i ≠ 0))) U _ _).mpr
  change (fun i => univ.filter (fun t => F t i ≠ 0)) (B q) ⊆ univ \ (fun i => univ.filter (fun t => L t i ≠ 0)) k
  change C q = k at key
  subst k
  intro t ht
  obtain ⟨_,ne⟩ := mem_filter.mp ht
  refine mem_sdiff.mpr ⟨mem_univ _,fun no => ?_⟩
  obtain ⟨_,bad⟩ := mem_filter.mp no
  have z1 := (a.1 t _).resolve_left ne
  have z2 := (f.1 t _).resolve_left bad
  have law := a.2.1 t q
  have u : 0 ≤ (if t=(A q) then (1:ℚ) else 0) := by split <;> norm_num
  linarith only [bit t (C q),law,z1,z2,u]

theorem exclude (d : (∀ i, ∃ p, A p = i ∧ B p = i ∧ C p = i)) (ar : (∀ h : Fin 6, Bijective (fun i => A (h,i)))) (br : (∀ h : Fin 6, Bijective (fun i => B (h,i)))) (cr : (∀ h : Fin 6, Bijective (fun i => C (h,i))))
    (ab : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ B p ∈ T) → T = ∅ ∨ T = univ)) (ac : (∀ T : Finset (Fin 7), (∀ p, A p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ)) (bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ))
    (lab : (18 ≤ (univ.image (fun p => (A p,B p))).card)) (lac : (18 ≤ (univ.image (fun p => (A p,C p))).card)) (lbc : (18 ≤ (univ.image (fun p => (B p,C p))).card)) : ¬ (∀ t : (Fin 7), ∃ Y Z : (Fin 7 → ℚ), ∀ p, (fun i => if t=i then (1:ℚ) else 0) (A p) + Y (B p) + Z (C p) = 0) := by
  intro f
  obtain ⟨L,b,z⟩ := getBase d br cr bc f
  have e' := balanced d ar br cr ab ac bc lab lac z
  subst b
  exact no_balanced z ac ab lbc
end Rigid

open Finset Function Module
open scoped Classical
namespace Rigid

theorem low (P S : Fin 6 → Equiv.Perm (Fin 7))
    (_eqP : P 0 = Equiv.refl _) (_eqS : S 0 = Equiv.refl _)
    (conn : ∀ T : Finset (Fin 7), (∀ h i, S h ((P h).symm i) ∈ T ↔ i ∈ T) →
      T = ∅ ∨ T = Finset.univ)
    (miss : ∃ t : Fin 7, ¬∃ Y : Fin 7 → ℚ, ∀ h i,
      (if t=i then (1:ℚ) else 0)+Y (P h i)=(if t=S h i then (1:ℚ) else 0)+Y (S h i))
    (V : Submodule ℚ (Fin 4 → Fin 7 → ℚ))
    (ok : ∀ v ∈ V, v 0 0=0 ∧ v 1 0=0 ∧ v 2 0=0 ∧ v 3 0=0 ∧
      (∀ h i, v 0 i+v 1 (P h i)=v 0 (S h i)+v 1 (S h i)) ∧
      (∀ h i, v 2 i+v 3 (P h i)=v 2 (S h i)+v 3 (S h i))) :
    finrank ℚ V ≤ 10 := by
  obtain ⟨t, missing⟩ := miss
  let T := (univ : Finset (Fin 7)).erase 0
  let proj (j : Fin 4) : V →ₗ[ℚ] (T → ℚ) := {
    toFun := fun v i => v.val j i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hsmall (j k : Fin 4)
      (good : ∀ v : V, v.val j 0 = 0 ∧
        ∀ h i, v.val j i + v.val k (P h i) = v.val j (S h i) + v.val k (S h i)) :
      finrank ℚ (LinearMap.range (proj j)) ≤ 5 := by
    let delta := fun i : Fin 7 => if t=i then (1:ℚ) else 0
    have lt : LinearMap.range (proj j) < ⊤ := by
      apply lt_of_le_not_ge le_top
      intro eq
      obtain ⟨v,hv⟩ := eq (show (fun i : T => delta i - delta 0) ∈
        (⊤ : Submodule ℚ (T → ℚ)) from Submodule.mem_top)
      have row (i) : v.val j i = delta i - delta 0 := by
        by_cases hi : i = 0
        · rw [hi,(good v).1,sub_self]
        exact congrFun hv ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩
      apply missing
      refine ⟨v.val k, fun h i => ?_⟩
      have u := (good v).2 h i
      rw [row,row] at u
      change delta i + _ = delta (S h i) + _
      linarith only [u]
    have small := Submodule.finrank_lt_finrank_of_lt lt
    simp only [finrank_top,finrank_pi,Fintype.card_coe,T,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at small
    exact Nat.le_of_lt_succ small
  have x := hsmall 0 1 (fun v => ⟨(ok _ v.property).1,(ok _ v.property).2.2.2.2.1⟩)
  have z := hsmall 2 3 (fun v => ⟨(ok _ v.property).2.2.1,(ok _ v.property).2.2.2.2.2⟩)
  let φ := (proj 0).rangeRestrict.prod (proj 2).rangeRestrict
  have inj : Injective φ := by
    intro v w eq
    obtain ⟨a,b,c,d,e,f⟩ := ok _ v.property
    obtain ⟨i,j,k,l,m,n⟩ := ok _ w.property
    have vx : v.val 0 = w.val 0 := by
      funext q
      by_cases h : q = 0
      · rw [h,a,i]
      exact congrFun (congrArg Subtype.val (congrArg Prod.fst eq)) ⟨q,mem_erase.mpr ⟨h,mem_univ _⟩⟩
    have vz : v.val 2 = w.val 2 := by
      funext q
      by_cases h : q = 0
      · rw [h,c,k]
      exact congrFun (congrArg Subtype.val (congrArg Prod.snd eq)) ⟨q,mem_erase.mpr ⟨h,mem_univ _⟩⟩
    have uniq (A B : Fin 7 → ℚ) (zero : A 0 = B 0)
        (same : ∀ h q, A (P h q) - B (P h q) = A (S h q) - B (S h q)) :
        A = B := by
      let U := univ.filter fun q => A q = B q
      have stay (h q) : S h ((P h).symm q) ∈ U ↔ q ∈ U := by
        have u := same h ((P h).symm q)
        rw [Equiv.apply_symm_apply] at u
        simp only [U,mem_filter,mem_univ,true_and]
        constructor <;> intro h' <;> linarith only [u,h']
      have hu : U = univ := (conn U stay).resolve_left
        (ne_empty_of_mem (show 0 ∈ U from mem_filter.mpr ⟨mem_univ _,zero⟩))
      exact funext fun q => (mem_filter.mp (show q ∈ U by rw [hu]; exact mem_univ _)).2
    have vy : v.val 1 = w.val 1 := by
      apply uniq _ _ (b.trans j.symm)
      intro h q
      have r := e h q
      rw [vx] at r
      linarith only [r,m h q]
    have vw : v.val 3 = w.val 3 := by
      apply uniq _ _ (d.trans l.symm)
      intro h q
      have r := f h q
      rw [vz] at r
      linarith only [r,n h q]
    apply Subtype.ext
    funext q
    fin_cases q
    · exact vx
    · exact vy
    · exact vz
    · exact vw
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod] at dim
  omega
end Rigid

namespace Rigid
open Finset Function Module
open scoped Classical

/-- Keep precisely the effective pivot rows, charging each to one dimension of
the translation-normalized space. Identical output preserves the parent's
column tests, including both symbol comparisons and the orientation. -/
theorem trim {I E X : Type} [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X] [Fintype I] [DecidableEq I]
    (keys : List I) (full : ∀ i, i ∈ keys)
    (w : E → (I → ℚ) →ₗ[ℚ] ℚ) (z : E → X →ₗ[ℚ] ℚ) (T : (I → ℚ) →ₗ[ℚ] X)
    (stable : ∀ x d, z d (T x) = w d x)
    (L : List E) (B : I → I → ℚ) (V : Submodule ℚ X)
    (ok : ∀ i, T (B i) ∈ V) :
    let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
      match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none => Q
      | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
    let rows := fun K : List E => K.map fun d x => w d x
    let M := (rows L).foldl step B
    (∃ i, T (M i) ≠ 0) →
    ∃ K : List E, K.length < finrank ℚ V ∧ (rows K).foldl step B = M := by
  intro step rows M pos
  induction L generalizing B V with
  | nil =>
    obtain ⟨i,nz⟩ := pos
    exact ⟨[],finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨T (B i),ok i⟩,fun h => nz (congrArg Subtype.val h)⟩,rfl⟩
  | cons d l ih =>
    let U := step B (w d)
    have formula : M = (rows l).foldl step U := rfl
    rw [formula] at pos ⊢
    by_cases h : ∀ i, w d (B i) = 0
    · have fix : U = B := by
        simp [U,step,h]
        split <;> rfl
      rw [fix] at pos ⊢
      exact ih B V ok pos
    push Not at h
    obtain ⟨x,nz⟩ := h
    let W := V ⊓ LinearMap.ker (z d)
    have strict : W < V := lt_of_le_not_ge inf_le_left (fun sub =>
      nz ((stable (B x) d).symm.trans (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (sub (ok x))).2)))
    have drop := Submodule.finrank_lt_finrank_of_lt strict
    have valid (i) : T (U i) ∈ W := by
      unfold U step
      cases h : keys.find? (fun j => decide (w d (B j) ≠ 0)) with
      | none => exact absurd (show w d (B x) = 0 by simpa using List.find?_eq_none.mp h x (full x)) nz
      | some j =>
        have jn : w d (B j) ≠ 0 := by simpa using List.find?_some h
        refine Submodule.mem_inf.mpr ⟨?_,?_⟩
        · rw [map_sub,map_smul]
          exact V.sub_mem (ok i) (V.smul_mem _ (ok j))
        · rw [LinearMap.mem_ker,stable,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ jn,sub_self]
    obtain ⟨K,sz,eq⟩ := ih U W valid pos
    exact ⟨d::K,by rw [List.length_cons]; omega,eq⟩

theorem shorter (P S : Fin 6 → Equiv.Perm (Fin 7))
    (ep : P 0 = Equiv.refl _) (es : S 0 = Equiv.refl _)
    (conn : ∀ T : Finset (Fin 7), (∀ h i, S h ((P h).symm i) ∈ T ↔ i ∈ T) →
      T = ∅ ∨ T = Finset.univ)
    (miss : ∃ t : Fin 7, ¬∃ Y : Fin 7 → ℚ, ∀ h i,
      (if t=i then (1:ℚ) else 0)+Y (P h i)=(if t=S h i then (1:ℚ) else 0)+Y (S h i))
    (K : List (Fin 4 × Fin 7)) (full : ∀ i, i ∈ K)
    (B : (Fin 4 × Fin 7) → (Fin 4 × Fin 7) → ℚ)
    (law : ∀ k, (∀ h i, B k (0,i) + B k (1,P h i) = B k (0,S h i) + B k (1,S h i)) ∧
       (∀ h i, B k (2,i) + B k (3,P h i) = B k (2,S h i) + B k (3,S h i)))
    (L : List ((Fin 6 × Fin 7) × (Fin 6 × Fin 7))) :
    let I := Fin 4 × Fin 7
    let A := Fin 6 × Fin 7
    let v := fun (x : I → ℚ) (p : A) => x (2,p.2)+x (1,P p.1 p.2)
    let rows := fun U : List (A × A) => U.map (fun e x => v x e.1-v x e.2)
    let f := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
      match K.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none => Q
      | some j => fun i => Q i - (f (Q i)/f (Q j)) • Q j
    let M := (rows L).foldl f B
    Injective (fun i k => M k (1,i)) →
    ∃ U : List (A × A), U.length ≤ 9 ∧ (rows U).foldl f B = M := by
  intro I A v rows f M inj
  let V : Submodule ℚ (Fin 4 → Fin 7 → ℚ) := {
    carrier := {v | v 0 0 = 0 ∧ v 1 0 = 0 ∧ v 2 0 = 0 ∧ v 3 0 = 0 ∧
      (∀ h i, v 0 i + v 1 (P h i) = v 0 (S h i) + v 1 (S h i)) ∧
      (∀ h i, v 2 i + v 3 (P h i) = v 2 (S h i) + v 3 (S h i))}
    zero_mem' := by simp
    add_mem' := by
      rintro v w ⟨a,b,c,d,e,f⟩ ⟨i,j,k,l,m,n⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply,a,b,c,d,i,j,k,l,zero_add,true_and]
      constructor
      · intro h t
        rw [add_add_add_comm, e, m, add_add_add_comm]
      · intro h t
        rw [add_add_add_comm, f, n, add_add_add_comm]
    smul_mem' := by
      rintro t v ⟨a,b,c,d,e,f⟩
      simp only [Set.mem_ofPred_eq, Pi.smul_apply,a,b,c,d,smul_zero,true_and]
      constructor
      · intro h i
        rw [← smul_add, ← smul_add, e]
      · intro h i
        rw [← smul_add, ← smul_add, f] }

  have dim := low P S ep es conn miss V (fun _ h => h)
  let proj (i : I) := (LinearMap.proj i : (I → ℚ) →ₗ[ℚ] ℚ)
  let norm : (I → ℚ) →ₗ[ℚ] (Fin 4 → Fin 7 → ℚ) := {
    toFun := fun z n i => z (n,i) - z (n,0)
    map_add' := by intros; ext; simp; ring
    map_smul' := by intros; ext; simp [mul_sub] }
  let edge := fun p : A => proj (2,p.2) + proj (1,P p.1 p.2)
  let pair := fun e : A × A => edge e.1 - edge e.2
  let w : (A × A) → (Fin 4 → Fin 7 → ℚ) →ₗ[ℚ] ℚ := fun d => {
    toFun := fun X => X 2 d.1.2 + X 1 (P d.1.1 d.1.2) - (X 2 d.2.2 + X 1 (P d.2.1 d.2.2))
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  have eq (x d) : w d (norm x) = pair d x := by
    simp [pair,edge,proj,norm,w]
    ring
  have valid (k) : norm (B k) ∈ V := by
    refine ⟨sub_self _,sub_self _,sub_self _,sub_self _,?_,?_⟩
    · intro h i
      change B k (0,i) - B k (0,0) + (B k (1,P h i) - B k (1,0)) =
        B k (0,S h i) - B k (0,0) + (B k (1,S h i) - B k (1,0))
      linarith only [(law k).1 h i]
    · intro h i
      change B k (2,i) - B k (2,0) + (B k (3,P h i) - B k (3,0)) =
        B k (2,S h i) - B k (2,0) + (B k (3,S h i) - B k (3,0))
      linarith only [(law k).2 h i]
  have nz : ∃ i, norm (M i) ≠ 0 := by
    by_contra! n
    apply one_ne_zero (α:=Fin 7)
    apply inj
    exact funext fun k => sub_eq_zero.mp (congrFun (congrFun (n k) 1) 1)
  obtain ⟨U,le,identical⟩ := trim K full pair w norm eq L B V valid nz
  exact ⟨U,by omega,identical⟩
end Rigid


namespace Rigid
open Finset Function
open scoped Classical
open OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

/-- The row-satisfaction argument from the parent’s finite_model gives both
laws for each output vector of the chart. -/
theorem chart_modes (P S : Fin 6 → Equiv.Perm (Fin 7))
    (links : List ((Fin 6 × Fin 7) × (Fin 6 × Fin 7))) :
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let keys := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i,j)).flatten
  let cells := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h,i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I → ℚ) =>
    x (j,a.2) + x (k,P a.1 a.2) - (x (j,S a.1 a.2) + x (k,S a.1 a.2))
  let v := fun (x : I → ℚ) (a : A) => x (2,a.2) + x (1,P a.1 a.2)
  let rows := cells.map (law 0 1) ++ cells.map (law 2 3) ++
    links.map (fun e x => v x e.1 - v x e.2)
  let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
  let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  ∀ k, (∀ h i, M k (0,i) + M k (1,P h i) = M k (0,S h i) + M k (1,S h i)) ∧
       (∀ h i, M k (2,i) + M k (3,P h i) = M k (2,S h i) + M k (3,S h i)) := by
  intro I A keys cells law v rows unit step M
  have flat (i j k l : I) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ,
      ∀ y : I → ℚ, y i + y j - (y k + y l) = F y := by
    let p := fun t : I => (LinearMap.proj t : (I → ℚ) →ₗ[ℚ] ℚ)
    exact ⟨p i + p j - (p k + p l),fun _ => rfl⟩
  have lin (f) (hf : f ∈ rows) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ y, f y = F y := by
    simp only [rows,List.mem_append,List.mem_map] at hf
    rcases hf with ((⟨a,_,rfl⟩ | ⟨a,_,rfl⟩) | ⟨e,_,rfl⟩)
    · exact flat (0,a.2) (1,P a.1 a.2) (0,S a.1 a.2) (1,S a.1 a.2)
    · exact flat (2,a.2) (3,P a.1 a.2) (2,S a.1 a.2) (3,S a.1 a.2)
    · exact flat (2,e.1.2) (1,P e.1.1 e.1.2) (2,e.2.2) (1,P e.2.1 e.2.2)
  have sat (x : I → ℚ) : (∀ f ∈ rows, f x = 0) ↔
      (∀ h i, x (0,i) + x (1,P h i) = x (0,S h i) + x (1,S h i)) ∧
      (∀ h i, x (2,i) + x (3,P h i) = x (2,S h i) + x (3,S h i)) ∧
      (∀ e ∈ links, v x e.1 = v x e.2) := by
    simp only [rows,List.forall_mem_append,List.forall_mem_map,law,sub_eq_zero]
    have allCells : ∀ a : A, a ∈ cells := by
      rintro ⟨i,j⟩
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      exact ⟨fun h i => p (h,i) (allCells _),fun h i => q (h,i) (allCells _),r⟩
    · rintro ⟨p,q,r⟩
      exact ⟨⟨fun a _ => p a.1 a.2,fun a _ => q a.1 a.2⟩,r⟩
  have full : ∀ i : I, i ∈ keys := by
    rintro ⟨i,j⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  obtain ⟨good,recoverB⟩ := sweep keys full rows lin

  intro k
  exact ⟨((sat _).mp (good k)).1,((sat _).mp (good k)).2.1⟩

theorem compressVals {I : Type} [Fintype I] (v : (Fin 6 × Fin 7) → I → ℚ) :
    ∃ L : (I → ℚ) →ₗ[ℚ] ℚ, ∀ i j, L (v i) = L (v j) ↔ v i = v j := by
  let Q := {p : (Fin 6 × Fin 7) × (Fin 6 × Fin 7) // v p.1 ≠ v p.2}
  obtain ⟨L,h⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℚ)
    (fun p : Q => v p.val.1 - v p.val.2) (fun p => sub_ne_zero.mpr p.property)
  refine ⟨L,fun i j => ⟨fun t => ?_,fun t => congrArg _ t⟩⟩
  by_contra ne
  exact h ⟨(i,j),ne⟩ (by rw [map_sub]; exact sub_eq_zero.mpr t)


theorem missing (P S : Fin 6 → Equiv.Perm (Fin 7)) (ep : P 0 = Equiv.refl _)
    (es : S 0 = Equiv.refl _) (ss : (∀ T : Finset (Fin 7), (∀ h i, S h i ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ))
    (se : (∀ T : Finset (Fin 7), (∀ h i, S h ((P h).symm i) ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ)) (sp : (∀ T : Finset (Fin 7), (∀ h i, P h i ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ))
    (M : (Fin 4 × (Fin 7)) → (Fin 4 × (Fin 7)) → ℚ)
    (law : ∀ k, (∀ h i, M k (0,i) + M k (1,P h i) = M k (0,S h i) + M k (1,S h i)) ∧
       (∀ h i, M k (2,i) + M k (3,P h i) = M k (2,S h i) + M k (3,S h i)))
    (d : Fin 6 → (Fin 6 × Fin 7))
    (g : (Fin 6 × Fin 7) → (Fin 4 × (Fin 7)) → ℚ) (eval : ∀ t k, g t k = M k (2,t.2) + M k (1,P t.1 t.2))
    (hits : ∀ h j, (∃ i, g (h,i) = g (d j)) ↔ j ≠ h)
    (gap : ∀ h k, h ≠ k → ∀ i l, g (h,i) = g (k,l) →
      (∃ j, g (h,i) = g (d j)) ∧
      ((∀ a, g (h,a) = g (h,i) → a = i) ∨ (∀ a, g (k,a) = g (k,l) → a = l))) :
    ∃ t : (Fin 7), ¬∃ Y : (Fin 7 → ℚ), ∀ h i, (if t=i then (1:ℚ) else 0) + Y (P h i) = (if t=S h i then (1:ℚ) else 0) + Y (S h i) := by
  obtain ⟨L,inj⟩ := compressVals g
  let x := fun (n : Fin 4) (i : (Fin 7)) (k : Fin 4 × (Fin 7)) => M k (n,i)
  have aa (h i) : L (x 0 i) + L (x 1 (P h i)) = L (x 0 (S h i)) + L (x 1 (S h i)) := by
    rw [← map_add,← map_add]
    exact congrArg L (funext fun k => (law k).1 h i)
  have bb (h i) : L (x 2 i) + L (x 3 (P h i)) = L (x 2 (S h i)) + L (x 3 (S h i)) := by
    rw [← map_add,← map_add]
    exact congrArg L (funext fun k => (law k).2 h i)
  let u := fun (h : Fin 6) (i : (Fin 7)) => L (g (h,i))
  let c := fun j => L (g (d j))
  have rep (h i) : u h i = L (x 2 i) + L (x 1 (P h i)) := by
    rw [← map_add]; exact congrArg L (funext (eval (h,i)))
  have cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h := by
    intro h j; simp only [u,c,inj,hits]
  have apart (h k) (ne : h ≠ k) (i)
      (v : (∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i)
      (occ : ∃ b, u k b = u h i)
      (w : (∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) :
      False := by
    obtain ⟨l,ll⟩ := occ
    obtain ⟨⟨j,hit⟩,side⟩ := gap h k ne i l ((inj _ _).mp ll.symm)
    have eq : c j = u h i := (inj _ _).mpr hit.symm
    rcases side with z|z
    · rcases v with bad|⟨a,b,t,f,w'⟩
      · exact bad _ eq
      · exact t ((z a ((inj _ _).mp f)).trans (z b ((inj _ _).mp w')).symm)
    · rcases w with bad|⟨a,b,t,f,w'⟩
      · exact bad _ eq
      · exact t ((z a ((inj _ _).mp (f.trans ll.symm))).trans (z b ((inj _ _).mp (w'.trans ll.symm))).symm)
  obtain ⟨lp,ls,le⟩ := all_support (L ∘ x 0) (L ∘ x 1) (L ∘ x 2) (L ∘ x 3) c P S aa bb u rep cover apart
  let A : (Fin 6 × Fin 7) → (Fin 7) := Prod.snd
  let B : (Fin 6 × Fin 7) → (Fin 7) := fun p => P p.1 p.2
  let C : (Fin 6 × Fin 7) → (Fin 7) := fun p => S p.1 p.2
  have bc : (∀ T : Finset (Fin 7), (∀ p, B p ∈ T ↔ C p ∈ T) → T = ∅ ∨ T = univ) := by
    intro T ht
    apply se T
    intro h j
    simpa [B,C] using (ht (h,(P h).symm j)).symm
  have lc : 18 ≤ (univ.image (fun p => (B p,C p))).card := by
    apply le_trans le
    apply card_le_card
    rintro _ hz
    obtain ⟨⟨h,i⟩,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(h,(P h).symm i),mem_univ _,Prod.ext ((P h).apply_symm_apply i) rfl⟩
  by_contra! bad
  apply exclude (A:=A) (B:=B) (C:=C)
    (fun i => ⟨(0,i),rfl,by simp [B,ep],by simp [C,es]⟩)
    (fun _ => bijective_id) (fun h => (P h).bijective) (fun h => (S h).bijective)
    (fun T w => sp T fun h i => (w (h,i)).symm)
    (fun T w => ss T fun h i => (w (h,i)).symm) bc lp ls lc
  intro t
  obtain ⟨Y,eq⟩ := bad t
  exact ⟨Y,fun i => -((if t=i then (1:ℚ) else 0) + Y i),fun p => add_neg_eq_zero.mpr (eq p.1 p.2)⟩



end Rigid

open Finset Function Rigid
open scoped Classical
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  let J:=Fin 7
  ¬∃P S:Fin 6→Equiv.Perm J,
  P 0=Equiv.refl _∧S 0=Equiv.refl _∧
  let single:=fun L:Fin 6→Equiv.Perm J =>
    ∀T:Finset J,(∀h i,L h i∈T↔i∈T)→T=∅∨T=univ
  single S∧single (fun h=>(P h).symm.trans (S h))∧single P∧
  let I:=Fin 4×J
  let A:=Fin 6×J
  (∃t,¬∃Y:J→ℚ,∀h i,(if t=i then (1:ℚ) else 0)+Y (P h i)=(if t=S h i then (1:ℚ) else 0)+Y (S h i))∧
  ∃L:List (A×A),L.length≤9∧
  let e:=fun n=>(List.ofFn fun i:Fin n=>List.ofFn fun j:J=>(i,j)).flatten
  let law:=fun (j k:Fin 4) (a:A) (x:I→ℚ) =>
    x (j,a.2)+x (k,P a.1 a.2)-(x (j,S a.1 a.2)+x (k,S a.1 a.2))
  let v:=fun (x:I→ℚ) (a:A)=>x (2,a.2)+x (1,P a.1 a.2)
  let rows:=(e 6).map (law 0 1)++(e 6).map (law 2 3)++
    L.map (fun e x=>v x e.1-v x e.2)
  let b:=fun (i j:I)=>if i=j then (1:ℚ) else 0
  let f:=fun (Q:I→I→ℚ) (f:(I→ℚ)→ℚ) =>
    match (e 4).find? (fun j=>decide (f (Q j)≠0)) with
    | none=>Q
    | some j=>fun i=>Q i-(f (Q i)/f (Q j))•Q j
  let M:=rows.foldl f b
  let g:=fun (a:A) (k:I)=>v (M k) a
  let N:=((e 6).map (law 0 1)++[fun x:I→ℚ=>x (0,0)-x (0,1)]).foldl f b
  let z:=fun k i=>N k (0,i)-N k (0,0)
  (∃k i,z k i≠0∨N k (1,i)≠N k (1,0))∧
  (∀k l i j,z k i*z l j=z k j*z l i)∧
  (∃pos:Bool,
    let x:=fun (n:Fin 4) (i:J) (k:I)=>M k (n,i)
    let m:=fun i k=>x 0 i k+x 1 i k
    let r:=fun (p:I) (a b:I→ℚ)=>∀q,a p*b q=b p*a q
    let t:=fun (x y:ℚ)=>if pos then 0≤x*y else x*y≤0
    let o:=fun (L N:J→I→ℚ)=>∀i j,i≠j→∀p,
      let a:=L i-L j
      let b:=N i-N j
      r p a b→t (a p) (b p)
    ((∀n,Injective (x n))∧
    Injective (fun i k=>x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3))∧
    (let d:=x 0 0-x 0 1
     let n:=fun i k=>x 2 i k+x 3 i k
     ∀i j p,d p≠0→
      let a:=m i-m j
      let b:=n i-n j
      (∀q,a p*d q=a q*d p)→(∀q,b p*d q=b q*d p)→
      (m i p=m j p↔n i p=n j p)∧t (a p) (b p)))∧
  ∃d:Fin 6→A,
  (∀h j,(∃i,g (h,i)=g (d j))↔j≠h)∧
  (∀h k,h≠k→∀i l,g (h,i)=g (k,l)→
    (∃j,g (h,i)=g (d j))∧
    ((∀a,g (h,a)=g (h,i)→a=i)∨
      (∀a,g (k,a)=g (k,l)→a=l)))

def H2 : Prop :=
  let J:=Fin 7
  ¬∃P S:Fin 6→Equiv.Perm J,
  P 0=Equiv.refl _∧S 0=Equiv.refl _∧
  let single:=fun L:Fin 6→Equiv.Perm J =>
    ∀T:Finset J,(∀h i,L h i∈T↔i∈T)→T=∅∨T=univ
  single S∧single (fun h=>(P h).symm.trans (S h))∧single P∧
  let I:=Fin 4×J
  let A:=Fin 6×J
  (∃t,¬∃Y:J→ℚ,∀h i,(if t=i then (1:ℚ) else 0)+Y (P h i)=(if t=S h i then (1:ℚ) else 0)+Y (S h i))∧
  ∃L:List (A×A),L.length≤9∧
  let e:=fun n=>(List.ofFn fun i:Fin n=>List.ofFn fun j:J=>(i,j)).flatten
  let law:=fun (j k:Fin 4) (a:A) (x:I→ℚ) =>
    x (j,a.2)+x (k,P a.1 a.2)-(x (j,S a.1 a.2)+x (k,S a.1 a.2))
  let v:=fun (x:I→ℚ) (a:A)=>x (2,a.2)+x (1,P a.1 a.2)
  let rows:=(e 6).map (law 0 1)++(e 6).map (law 2 3)++
    L.map (fun e x=>v x e.1-v x e.2)
  let b:=fun (i j:I)=>if i=j then (1:ℚ) else 0
  let f:=fun (Q:I→I→ℚ) (f:(I→ℚ)→ℚ) =>
    match (e 4).find? (fun j=>decide (f (Q j)≠0)) with
    | none=>Q
    | some j=>fun i=>Q i-(f (Q i)/f (Q j))•Q j
  let M:=rows.foldl f b
  let g:=fun (a:A) (k:I)=>v (M k) a
  let N:=((e 6).map (law 0 1)++[fun x:I→ℚ=>x (0,0)-x (0,1)]).foldl f b
  let z:=fun k i=>N k (0,i)-N k (0,0)
  (∃k i,z k i≠0∨N k (1,i)≠N k (1,0))∧
  (¬∀k l i j,z k i*z l j=z k j*z l i)∧
  (∃pos:Bool,
    let x:=fun (n:Fin 4) (i:J) (k:I)=>M k (n,i)
    let m:=fun i k=>x 0 i k+x 1 i k
    let r:=fun (p:I) (a b:I→ℚ)=>∀q,a p*b q=b p*a q
    let t:=fun (x y:ℚ)=>if pos then 0≤x*y else x*y≤0
    let o:=fun (L N:J→I→ℚ)=>∀i j,i≠j→∀p,
      let a:=L i-L j
      let b:=N i-N j
      r p a b→t (a p) (b p)
    ((∀n,Injective (x n))∧
    Injective (fun i k=>x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3))∧
    (let d:=x 0 0-x 0 1
     let n:=fun i k=>x 2 i k+x 3 i k
     ∀i j p,d p≠0→
      let a:=m i-m j
      let b:=n i-n j
      (∀q,a p*d q=a q*d p)→(∀q,b p*d q=b q*d p)→
      (m i p=m j p↔n i p=n j p)∧t (a p) (b p)))∧
  ∃d:Fin 6→A,
  (∀h j,(∃i,g (h,i)=g (d j))↔j≠h)∧
  (∀h k,h≠k→∀i l,g (h,i)=g (k,l)→
    (∃j,g (h,i)=g (d j))∧
    ((∀a,g (h,a)=g (h,i)→a=i)∨
      (∀a,g (k,a)=g (k,l)→a=l)))

open scoped Classical
set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  rintro small big ⟨P,S,ep,es,_,ss,se,sp,L,_,tie,angle,d,hit,gap⟩
  let I:=Fin 4×Fin 7
  let A:=Fin 6×Fin 7
  let e:=fun n=>(List.ofFn fun i:Fin n=>List.ofFn fun j:Fin 7=>(i,j)).flatten
  let K:=e 4
  let C:=e 6
  let law:=fun (j k:Fin 4) (a:A) (x:I→ℚ) =>
    x (j,a.2)+x (k,P a.1 a.2)-(x (j,S a.1 a.2)+x (k,S a.1 a.2))
  let v:=fun (x:I→ℚ) (a:A)=>x (2,a.2)+x (1,P a.1 a.2)
  let rows:=C.map (law 0 1)++C.map (law 2 3)++
    L.map (fun e x=>v x e.1-v x e.2)
  let b:=fun (i j:I)=>if i=j then (1:ℚ) else 0
  let f:=fun (Q:I→I→ℚ) (f:(I→ℚ)→ℚ) =>
    match K.find? (fun j=>decide (f (Q j)≠0)) with
    | none=>Q
    | some j=>fun i=>Q i-(f (Q i)/f (Q j))•Q j
  let M:=rows.foldl f b
  let g:=fun (a:A) (k:I)=>v (M k) a
  let N:=(C.map (law 0 1)++[fun x:I→ℚ=>x (0,0)-x (0,1)]).foldl f b

  have laws := chart_modes P S L
  have bad := missing P S ep es ss se sp M laws d g (fun _ _ => rfl) hit gap
  have full : ∀ i, i ∈ K := by
    rintro ⟨i,j⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  let R:=C.map (law 0 1)++C.map (law 2 3)
  let B:=R.foldl f b
  have valid :
      ∀ k, (∀ h i, B k (0,i) + B k (1,P h i) = B k (0,S h i) + B k (1,S h i)) ∧
       (∀ h i, B k (2,i) + B k (3,P h i) = B k (2,S h i) + B k (3,S h i)) := by
    have eq : B = (R ++ []).foldl f b := by rw [List.append_nil]
    rw [eq]
    exact chart_modes P S []
  obtain ⟨pos,tests,symb⟩ := angle
  obtain ⟨a,c,y,z,more⟩ := tests
  have jn (n : Fin 4) : Injective (fun i k => M k (n,i)) := by
    fin_cases n
    · exact a
    · exact c
    · exact y
    · exact z
  let links := fun U : List (A × A) => U.map (fun e x=>v x e.1-v x e.2)
  have append (U) : (R ++ links U).foldl f b = (links U).foldl f B :=
    List.foldl_append
  have raw : M = (links L).foldl f B := append L
  have stepInj : Injective (fun i k => (links L).foldl f B k (1,i)) := by
    rw [←raw]
    exact c
  obtain ⟨U,width,ident⟩ := shorter P S ep es se bad K full B valid L stepInj
  let B' := (R++U.map (fun e x=>v x e.1-v x e.2)).foldl f b
  have same : B' = M := by
    unfold B' M rows
    exact (append U).trans (ident.trans raw.symm)
  let t := fun k i => N k (0,i) - N k (0,0)
  have side : ∃k i, t k i ≠ 0 ∨ N k (1,i) ≠ N k (1,0) := by
    obtain ⟨k,i,q⟩ := tie
    exact ⟨k,i,q.imp_left (fun n => sub_ne_zero.mpr n)⟩
  let good := fun (M : I → I → ℚ) =>
    let g:=fun (a:A) (k:I)=>v (M k) a
    (∃pos:Bool,
      let x:=fun (n:Fin 4) (i:Fin 7) (k:I)=>M k (n,i)
      let m:=fun i k=>x 0 i k+x 1 i k
      let r:=fun (p:I) (a b:I→ℚ)=>∀q,a p*b q=b p*a q
      let t:=fun (x y:ℚ)=>if pos then 0≤x*y else x*y≤0
      let o:=fun (L N:Fin 7→I→ℚ)=>∀i j,i≠j→∀p,
        let a:=L i-L j
        let b:=N i-N j
        r p a b→t (a p) (b p)
      ((∀n,Injective (x n))∧
      Injective (fun i k=>x 0 i k-x 2 i k)∧
      6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3))∧
      (let d:=x 0 0-x 0 1
       let n:=fun i k=>x 2 i k+x 3 i k
       ∀i j p,d p≠0→
        let a:=m i-m j
        let b:=n i-n j
        (∀q,a p*d q=a q*d p)→(∀q,b p*d q=b q*d p)→
        (m i p=m j p↔n i p=n j p)∧t (a p) (b p)))∧
    ∃d:Fin 6→A,
    (∀h j,(∃i,g (h,i)=g (d j))↔j≠h)∧
    (∀h k,h≠k→∀i l,g (h,i)=g (k,l)→
      (∃j,g (h,i)=g (d j))∧
      ((∀a,g (h,a)=g (h,i)→a=i)∨
        (∀a,g (k,a)=g (k,l)→a=l)))
  have result : good B' := by
    rw [same]
    exact ⟨⟨pos,⟨jn,more⟩,symb⟩,d,hit,gap⟩
  by_cases rank : ∀ k l i j, t k i * t l j = t k j * t l i
  · apply small
    refine ⟨P,S,ep,es,ss,se,sp,bad,U,width,side,rank,?_⟩
    exact result
  · apply big
    refine ⟨P,S,ep,es,ss,se,sp,bad,U,width,side,rank,?_⟩
    exact result
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1









