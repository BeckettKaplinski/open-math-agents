import OMAReductions.R_mo_179790_R2_H2_R2
import Mathlib

/-!
# Products and the fixed point property: finite height and finite diameter, or no infinite chain and no infinite antichain

A partially ordered set has the fixed point property if every order-preserving map to itself has a fixed point. It is
asked whether P x Q has this property whenever P and Q have it. This file proves it in two cases.
1. One factor has finite height (one number bounds the size of all chains) and one factor, the same or the other, has
   finite diameter (one number bounds the length of the paths of comparable points needed to join any two points).
2. One factor has no infinite chain and the other has no infinite antichain.

Earlier work. Roddy (Fixed points and products, Order 11 (1994), 11-14) proved the case of finite factors, and in
Order 19 (2002), 319-326, the case of a factor of width at most three. Li and Milner (From finite posets to chain
complete posets having no infinite antichain, Order 12 (1995), 159-171) proved the case where one factor has
suprema and infima of all nonempty chains and has no infinite antichain. Duffus and Sauer (Order 4 (1987), 221-231) treated factors with a monotone
choice of fixed points. In case 1 neither factor needs to be free of infinite antichains; in case 2 the factor without
infinite antichains need not be chain complete.

The proof follows the path argument of Niederle (Strengthened fixed point property and products in ordered sets,
Math. Slovaca 57 (2007), 313-320, Theorem 4), who builds on Roddy. Let H be a monotone map of P x Q, and let F_y be its
first coordinate at y. Take a fixed point y of z -> second coordinate of H (F_z^k a, z), and a path from a to a fixed
point of F_y. The path is shortened one step at a time. Niederle uses a monotone choice of retractions; here each
shortening uses up a fixed number of iterates of F instead, and k is chosen large enough at the start. In case 2 the
number of iterates is bounded because only finitely many monotone orbits start at a given point.

CREDIT
Proof and Lean text of the parts by GPT-6.3 Astra; split, statement and assembly by Claude Opus 5.6.
-/

section
namespace Fpx
open OMA.S_mo_179790

/-- All chains have at most `h` elements, for one number `h`. -/
def FinHeight (P : Type) [PartialOrder P] : Prop :=
  ∃ h : ℕ, ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h

/-- Any two points are joined by a path of `d` steps (repetitions allowed) between comparable points, for one `d`. -/
def FinDiam (P : Type) [PartialOrder P] : Prop :=
  ∃ d : ℕ, ∀ a b : P, ∃ p : ℕ → P, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i

/-- Lemma 2: fixed points above a point that goes up, below a point that goes down. -/
def LiftLaw : Prop := ∀ (X : Type) [PartialOrder X], FPP X → ∀ (T : X →o X) (u : X),
  (u ≤ T u → ∃ x, u ≤ x ∧ T x = x) ∧ (T u ≤ u → ∃ x, x ≤ u ∧ T x = x)

/-- Finite height in the first factor, finite diameter in either factor. -/
def HeightLaw : Prop := ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], FPP P → FPP Q →
  FinHeight P → (FinDiam P ∨ FinDiam Q) → FPP (P × Q)

/-- Theorem C: no infinite chain in the first factor, no infinite antichain in the second. -/
def ChainLaw : Prop := ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], FPP P → FPP Q →
  (∀ s : Set P, IsChain (· ≤ ·) s → s.Finite) → (∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite) → FPP (P × Q)

end Fpx
end

section
namespace Fpx.Lift
open OMA.S_mo_179790

private theorem up {X : Type} [PartialOrder X] (fp : FPP X) (T : X →o X)
    (u : X) (hu : u ≤ T u) : ∃ x, u ≤ x ∧ T x = x := by
  classical
  let a := fun n : ℕ => T^[n] u
  have mono : Monotone a := T.monotone.monotone_iterate_of_le_map hu
  let misses := fun x => ∃ n, ¬ a n ≤ x
  have bound {x} (hx : ¬ misses x) (n) : a n ≤ x :=
    Classical.byContradiction fun e => hx ⟨n, e⟩
  -- At a non-bound, return the first iterate missed by that point.
  let S := fun x => if e : misses x then a (Nat.find e) else T x
  have sm : Monotone S := by
    intro x y hxy
    by_cases hy : misses y
    · have hx : misses x :=
        ⟨Nat.find hy, fun h => Nat.find_spec hy (h.trans hxy)⟩
      simp only [S, dif_pos hx, dif_pos hy]
      exact mono (Nat.find_min' hx (fun h => Nat.find_spec hy (h.trans hxy)))
    rw [show S y = T y from dif_neg hy]
    by_cases hx : misses x
    · rw [show S x = a (Nat.find hx) from dif_pos hx]
      apply le_trans (mono (Nat.le_succ _))
      unfold a
      rw [Function.iterate_succ_apply']
      exact T.monotone (bound hy _)
    rw [show S x = T x from dif_neg hx]
    exact T.monotone hxy
  obtain ⟨x, hx⟩ := fp ⟨S, sm⟩
  change S x = x at hx
  by_cases e : misses x
  · rw [show S x = a (Nat.find e) from dif_pos e] at hx
    exact (Nat.find_spec e hx.le).elim
  rw [show S x = T x from dif_neg e] at hx
  exact ⟨x, bound e 0, hx⟩

theorem liftLaw : Fpx.LiftLaw := by
  intro X _ fp T u
  have dual : FPP Xᵒᵈ := fun f => fp (OrderHom.dual.symm f)
  exact ⟨up fp T u, up dual T.dual (OrderDual.toDual u)⟩

end Fpx.Lift
end

section
namespace Fpx.Short
open OMA.S_mo_179790 Function

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Transport a fixed point along one comparable pair of parameters. -/
theorem move (fp : FPP Q) (f : P →o Q →o Q) {a c : P} {y : Q}
    (ac : a ≤ c ∨ c ≤ a) (fy : f a y = y) :
    ∃ z, (y ≤ z ∨ z ≤ y) ∧ f c z = z := by
  have lift := Lift.liftLaw Q fp (f c) y
  rcases ac with h | h
  · obtain ⟨z, hz, eq⟩ := lift.1 (fy.ge.trans (f.monotone h y))
    exact ⟨z, Or.inl hz, eq⟩
  · obtain ⟨z, hz, eq⟩ := lift.2 ((f.monotone h y).trans fy.le)
    exact ⟨z, Or.inr hz, eq⟩

variable (H : P × Q →o P × Q)

def slice : Q →o P →o P :=
  OrderHom.curry ⟨fun p => (H (p.2, p.1)).1, fun _ _ h => (H.monotone ⟨h.2, h.1⟩).1⟩

/-- Lemma 4. Both arguments of the auxiliary map vary monotonically. -/
def aux (k : ℕ) : P →o Q →o Q :=
  OrderHom.curry ⟨fun p => (H ((slice H p.2)^[k] p.1, p.2)).2, by
    rintro ⟨a, y⟩ ⟨c, z⟩ ⟨hac, hyz⟩
    have it : (slice H y)^[k] a ≤ (slice H z)^[k] c := by
      induction k with
      | zero => exact hac
      | succ k ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        exact OrderHom.apply_mono ((slice H).monotone hyz) ih
    exact (H.monotone (show ((slice H y)^[k] a, y) ≤ ((slice H z)^[k] c, z)
      from ⟨it, hyz⟩)).2⟩

/-- Lemma 5. Each shortening spends h iterates and updates the endpoint invariant. -/
theorem shorten (fp : FPP Q) (h : ℕ) (Good : ℕ → P → Prop)
    (step : ∀ (m : ℕ) (y z : Q) (b : P), (y ≤ z ∨ z ≤ y) →
      slice H y b = b → Good (m + 1) b →
      slice H z ((slice H z)^[h] b) = (slice H z)^[h] b ∧ Good m ((slice H z)^[h] b))
    {m k : ℕ} (a : ℕ → P) (y : Q) (start : aux H k (a 0) y = y)
    (path : ∀ i < m, a i ≤ a (i + 1) ∨ a (i + 1) ≤ a i)
    (last : slice H y (a m) = a m) (good : Good m (a m)) (budget : h * m ≤ k) :
    ∃ p, H p = p := by
  induction m generalizing k a y with
  | zero =>
    change (H ((slice H y)^[k] (a 0), y)).2 = y at start
    rw [iterate_fixed last] at start
    exact ⟨(a 0, y), Prod.ext last start⟩
  | succ m ih =>
    obtain ⟨z, yz, hz⟩ := move fp (aux H k) (path 0 (Nat.zero_lt_succ m)) start
    obtain ⟨fixed, valid⟩ := step m y z _ yz last good
    rw [Nat.mul_succ] at budget
    refine ih (k := k - h) (fun i => (slice H z)^[h] (a (i + 1))) z ?_ ?_ fixed valid (by omega)
    · change (H ((slice H z)^[k - h] ((slice H z)^[h] (a 1)), z)).2 = z
      rw [← iterate_add_apply, Nat.sub_add_cancel (show h ≤ k by omega)]
      exact hz
    · intro i hi
      have mono := (slice H z).monotone.iterate h
      exact (path (i + 1) (Nat.succ_lt_succ hi)).imp (fun e => mono e) (fun e => mono e)

end Fpx.Short
end

section
namespace Fpx.Hgt
open OMA.S_mo_179790 Fpx.Short Function

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Lemma 3. A repetition in a monotone orbit forces a stationary step. -/
theorem stable {h : ℕ} (bound : ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h)
    (f : P →o P) (b : P) (cmp : b ≤ f b ∨ f b ≤ b) : f (f^[h] b) = f^[h] b := by
  classical
  let a := fun i : ℕ => f^[i] b
  have dir : Monotone a ∨ Antitone a :=
    cmp.imp f.monotone.monotone_iterate_of_le_map f.monotone.antitone_iterate_of_map_le
  have chain : IsChain (· ≤ ·) (Set.range a) :=
    dir.elim Monotone.isChain_range Antitone.isChain_range
  have small : ((Finset.range (h + 1)).image a).card < (Finset.range (h + 1)).card := by
    rw [Finset.card_range]
    apply Nat.lt_succ_of_le
    apply bound
    rw [Finset.coe_image]
    exact chain.mono (Set.image_subset_range _ _)
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt small
  have persist {r s : ℕ} (hr : r ∈ Finset.range (h + 1)) (lt : r < s) (e : a r = a s) :
      f (f^[h] b) = f^[h] b := by
    have stop : a (r + 1) = a r := by
      rcases dir with d | d
      · exact d.eq_of_ge_of_le e (Nat.le_succ r) lt
      · exact d.eq_of_ge_of_le e (Nat.le_succ r) lt
    unfold a at stop
    rw [iterate_succ_apply'] at stop
    have rh := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have same : f^[h] b = f^[r] b := by
      calc
        _ = f^[h - r + r] b := by rw [Nat.sub_add_cancel rh]
        _ = f^[r] b := by rw [iterate_add_apply, iterate_fixed stop]
    rw [same, stop]
  exact (lt_or_gt_of_ne ne).elim (fun l => persist hi l eq) (fun l => persist hj l eq.symm)

variable (H : P × Q →o P × Q)

/-- Lemma 6. The path may depend on the fixed point of the auxiliary map. -/
theorem of_paths (fp : FPP Q) (h : ℕ)
    (step : ∀ (y z : Q) (b : P), (y ≤ z ∨ z ≤ y) → slice H y b = b →
      slice H z ((slice H z)^[h] b) = (slice H z)^[h] b)
    (a : P) (D : ℕ)
    (paths : ∀ y, ∃ m ≤ D, ∃ p : ℕ → P, p 0 = a ∧ slice H y (p m) = p m ∧
      ∀ i < m, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i) :
    ∃ x, H x = x := by
  obtain ⟨y, hy⟩ := fp (aux H (h * D) a)
  obtain ⟨m, hm, p, rfl, last, path⟩ := paths y
  exact shorten H fp h (fun _ _ => True) (fun _ u v b c e _ => ⟨step u v b c e, trivial⟩)
    p y hy path last trivial (Nat.mul_le_mul_left h hm)

private theorem liftPath (fp : FPP P) (d : ℕ) (q : ℕ → Q)
    (path : ∀ i < d, q i ≤ q (i + 1) ∨ q (i + 1) ≤ q i)
    (a : P) (ha : slice H (q 0) a = a) :
    ∃ p : ℕ → P, p 0 = a ∧ slice H (q d) (p d) = p d ∧
      ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i := by
  induction d generalizing q a with
  | zero => exact ⟨fun _ => a, rfl, ha, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ d ih =>
    obtain ⟨b, ab, hb⟩ := move fp (slice H) (path 0 (Nat.zero_lt_succ d)) ha
    obtain ⟨p, hp, last, edges⟩ := ih (fun i => q (i + 1))
      (fun i hi => path (i + 1) (Nat.succ_lt_succ hi)) b hb
    refine ⟨(fun | 0 => a | i + 1 => p i), rfl, last, ?_⟩
    rintro (_ | i) hi
    · change a ≤ p 0 ∨ p 0 ≤ a
      rwa [hp]
    · exact edges i (Nat.lt_of_succ_lt_succ hi)

theorem heightLaw : Fpx.HeightLaw := by
  rintro P Q _ _ fp fq ⟨h, bound⟩ diam H
  have step : ∀ (y z : Q) (b : P), (y ≤ z ∨ z ≤ y) → slice H y b = b →
      slice H z ((slice H z)^[h] b) = (slice H z)^[h] b := by
    intro y z b cmp eq
    apply stable bound
    exact cmp.imp (fun e => eq.ge.trans ((slice H).monotone e b))
      (fun e => ((slice H).monotone e b).trans eq.le)
  rcases diam with ⟨D, paths⟩ | ⟨D, paths⟩
  · obtain ⟨a, _⟩ := fp OrderHom.id
    apply of_paths H fq h step a D
    intro y
    obtain ⟨b, hb⟩ := fp (slice H y)
    obtain ⟨p, first, rfl, edges⟩ := paths a b
    exact ⟨D, le_rfl, p, first, hb, edges⟩
  · obtain ⟨y₀, _⟩ := fq OrderHom.id
    obtain ⟨a, ha⟩ := fp (slice H y₀)
    apply of_paths H fq h step a D
    intro y
    obtain ⟨q, first, rfl, edges⟩ := paths y₀ y
    exact ⟨D, le_rfl, liftPath H fp D q edges a (by rwa [first])⟩

end Fpx.Hgt
end

section
namespace Fpx.Chn
open OMA.S_mo_179790 Function Set

private theorem uniform {P : Type} {s : Set P} (hs : s.Finite) (R : P → ℕ → Prop)
    (h : ∀ x ∈ s, ∃ N, ∀ n ≥ N, R x n) :
    ∃ N, ∀ x ∈ s, ∀ n ≥ N, R x n := by
  have := hs.to_subtype
  choose f hf using fun x : s => h x x.property
  obtain ⟨N, hN⟩ := (finite_range f).bddAbove
  exact ⟨N, fun x hx n hn => hf ⟨x, hx⟩ n ((hN (mem_range_self _)).trans hn)⟩

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

private inductive Path : ℕ → P → P → Prop
  | nil (x) : Path 0 x x
  | cons {n x y z} : (x ≤ y ∨ y ≤ x) → Path n y z → Path (n+1) x z

private theorem Path.snoc {n} {x y z : P} (p : Path n x y) (e : y ≤ z ∨ z ≤ y) :
    Path (n+1) x z := by
  induction p with
  | nil => exact .cons e (.nil _)
  | cons h _ ih => exact .cons h (ih e)

private theorem Path.map {n} {x y : P} (p : Path n x y) {f : P → P} (hf : Monotone f) :
    Path n (f x) (f y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.imp (fun e => hf e) (fun e => hf e)) ih

private theorem connected (fp : FPP Q) (a b : Q) : ∃ n, Path n a b := by
  classical
  let R := fun x => ∃ n, Path n x b
  let f : Q → Q := fun x => if R x then a else b
  have mono : Monotone f := by
    intro x y h
    have e : R x ↔ R y :=
      ⟨fun ⟨n, p⟩ => ⟨n+1, .cons (.inr h) p⟩, fun ⟨n, p⟩ => ⟨n+1, .cons (.inl h) p⟩⟩
    simp only [f, e, le_refl]
  obtain ⟨x, hx⟩ := fp ⟨f, mono⟩
  change f x = x at hx
  unfold f at hx
  split at hx
  · exact hx.symm ▸ ‹R x›
  · exact False.elim (‹¬R x› (hx ▸ (show R b from ⟨0, .nil _⟩)))

-- Only paths towards one root are needed. Every point meets a maximal antichain
-- in one step, and we can pad the finitely many paths from there to the root.
private theorem radius (fp : FPP Q) (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)
    (b : Q) : ∃ d, ∀ a, Path d a b := by
  let r := fun x y : Q => ¬ (x ≤ y ∨ y ≤ x)
  obtain ⟨s, hs, _⟩ := (IsChain.empty (r := r)).exists_maxChain
  have fin : s.Finite := ac s fun x hx y hy ne h =>
    (hs.1 hx hy ne).elim (fun e => e (.inl h)) (fun e => e (.inr h))
  obtain ⟨d, hd⟩ := uniform fin (fun x n => Path n x b) (by
    intro x _
    obtain ⟨k, p⟩ := connected fp x b
    refine ⟨k, fun n hn => ?_⟩
    induction hn with
    | refl => exact p
    | step _ ih => exact .cons (.inl le_rfl) ih)
  refine ⟨d+1, fun a => ?_⟩
  have cover : ∃ x ∈ s, a ≤ x ∨ x ≤ a := by
    by_contra h
    have e := hs.2 (hs.1.insert (a := a) fun x hx _ => .inl fun c => h ⟨x, hx, c⟩)
      (subset_insert _ _)
    exact h ⟨a, e.symm ▸ mem_insert a s, .inl le_rfl⟩
  obtain ⟨x, hx, e⟩ := cover
  exact .cons e (hd x hx d le_rfl)

private theorem finiteImage (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)
    {u : Q → P} (hu : Monotone u) : (range u).Finite := by
  by_contra inf
  let e := (show (range u).Infinite from inf).natEmbedding _
  choose f hf using fun i => (e i).property
  have inj : Injective (u ∘ f) := fun i j h =>
    e.injective (Subtype.ext ((hf i).symm.trans (h.trans (hf j))))
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) f
  · have m : Monotone (f ∘ g) := monotone_nat_of_le_succ fun i => hg i _ i.lt_succ_self
    exact infinite_range_of_injective (inj.comp g.injective) (ch _ (hu.comp m).isChain_range)
  obtain ⟨k, hk | hk⟩ := exists_increasing_or_nonincreasing_subseq (· ≥ ·) (f ∘ g)
  · have m : Antitone (f ∘ g ∘ k) := antitone_nat_of_succ_le fun i => hk i _ i.lt_succ_self
    exact infinite_range_of_injective ((inj.comp g.injective).comp k.injective)
      (ch _ (hu.comp_antitone m).isChain_range)
  apply infinite_range_of_injective ((inj.of_comp.comp g.injective).comp k.injective)
  apply ac
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne h
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact hg _ _ (k.strictMono lt) h
  · exact ne rfl
  · exact hk _ _ gt h

-- Lemma 15, first for increasing orbits. Bound the remaining time at the
-- finitely many possible strict successors, then allow one more step.
private theorem stabilizeUp {ι : Type} (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (F : ι → P →o P) (fin : ∀ x, (range fun z => F z x).Finite) (b : P) :
    ∃ N, ∀ n ≥ N, ∀ z, b ≤ F z b → F z ((F z)^[n] b) = (F z)^[n] b := by
  have wf : WellFounded ((· > ·) : P → P → Prop) := by
    refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ => ?_⟩
    have m : StrictMono f := strictMono_nat_of_lt_succ hf
    exact infinite_range_of_injective m.injective (ch _ m.monotone.isChain_range)
  induction b using wf.induction with
  | h b ih =>
    have hs : {x ∈ range (fun z => F z b) | b < x}.Finite := (fin b).subset fun _ h => h.1
    obtain ⟨N, hN⟩ := uniform hs
      (fun x n => ∀ z, x ≤ F z x → F z ((F z)^[n] x) = (F z)^[n] x)
      (fun x hx => ih x hx.2)
    refine ⟨N+1, ?_⟩
    rintro (_ | n) hn z hz
    · exact absurd hn (Nat.not_succ_le_zero _)
    rcases hz.lt_or_eq with lt | eq
    · exact hN (F z b) ⟨mem_range_self z, lt⟩ n (Nat.le_of_succ_le_succ hn) z
        ((F z).monotone hz)
    · rw [iterate_fixed eq.symm]
      exact eq.symm

variable (H : P × Q →o P × Q)

private def F (y : Q) : P →o P :=
  ⟨fun x => (H (x, y)).1, fun _ _ e => (H.monotone (Prod.mk_le_mk.mpr ⟨e, le_rfl⟩)).1⟩

private theorem iterMono {x b : P} {y z : Q} (h : x ≤ b) (e : y ≤ z) (n : ℕ) :
    (F H y)^[n] x ≤ (F H z)^[n] b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (H.monotone (Prod.mk_le_mk.mpr ⟨ih, e⟩)).1

private def T (k : ℕ) (x : P) : Q →o Q :=
  ⟨fun y => (H ((F H y)^[k] x, y)).2,
    fun _ _ e => (H.monotone (Prod.mk_le_mk.mpr ⟨iterMono H (le_refl x) e k, e⟩)).2⟩

private theorem tMono (k : ℕ) (y : Q) {a c : P} (h : a ≤ c) : T H k a y ≤ T H k c y :=
  (H.monotone (Prod.mk_le_mk.mpr ⟨iterMono H h (le_refl y) k, le_rfl⟩)).2

-- One uniform exponent and a finite set of new endpoints for each finite
-- set of old endpoints. The next step may choose a different exponent.
private def Step : Prop :=
  ∀ s : Set P, s.Finite → ∃ (h : ℕ) (t : Set P), t.Finite ∧
    ∀ b ∈ s, ∀ y z, F H y b = b → (y ≤ z ∨ z ≤ y) →
      let c := (F H z)^[h] b
      c ∈ t ∧ F H z c = c ∧ (b ≤ c ∨ c ≤ b)

private theorem step (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite) : Step H := by
  have mono (b : P) : Monotone (fun w => F H w b) :=
    fun _ _ e => (H.monotone (Prod.mk_le_mk.mpr ⟨le_refl b, e⟩)).1
  have fin := fun b => finiteImage ch ac (mono b)
  intro s hs
  obtain ⟨h, hh⟩ := uniform hs (fun b n => ∀ z, (b ≤ F H z b ∨ F H z b ≤ b) →
      F H z ((F H z)^[n] b) = (F H z)^[n] b) (by
    intro b _
    obtain ⟨i, hi⟩ := stabilizeUp ch (F H) fin b
    obtain ⟨j, hj⟩ := stabilizeUp (P := Pᵒᵈ) (fun s h => ch s h.symm)
      (fun z => (F H z).dual) fin b
    exact ⟨max i j, fun n hn z e => e.elim (hi n (le_of_max_le_left hn) z)
      (hj n (le_of_max_le_right hn) z)⟩)
  refine ⟨h, ⋃ b ∈ s, range (fun z => (F H z)^[h] b), hs.biUnion ?_, ?_⟩
  · exact fun b _ => finiteImage ch ac fun _ _ e => iterMono H (le_refl b) e h
  intro b hb y z hy e
  have cmp : b ≤ F H z b ∨ F H z b ≤ b :=
    e.imp (fun l => hy.ge.trans (mono b l)) (fun l => (mono b l).trans hy.le)
  refine ⟨mem_biUnion hb (mem_range_self z), hh b hb h le_rfl z cmp, ?_⟩
  exact cmp.imp
    (fun l => (F H z).monotone.monotone_iterate_of_le_map l (Nat.zero_le h))
    (fun l => (F H z).monotone.antitone_iterate_of_map_le l (Nat.zero_le h))

-- Read a path to the root backwards, carrying a finite set of possible endpoints.
private theorem liftPath (st : Step H) {a : P} {w : Q} (ha : F H w a = a) (d : ℕ) :
    ∃ s : Set P, s.Finite ∧ ∀ y, Path d y w → ∃ b ∈ s, Path d a b ∧ F H y b = b := by
  induction d with
  | zero =>
    refine ⟨{a}, finite_singleton _, fun y p => ?_⟩
    cases p
    exact ⟨a, mem_singleton _, .nil _, ha⟩
  | succ d ih =>
    obtain ⟨s, hs, ih⟩ := ih
    obtain ⟨h, t, ht, next⟩ := st s hs
    refine ⟨t, ht, fun y p => ?_⟩
    cases p with
    | @cons _ _ z _ e tail =>
      obtain ⟨b, hb, q, fix⟩ := ih z tail
      obtain ⟨hc, fc, bc⟩ := next b hb z y fix e.symm
      exact ⟨_, hc, q.snoc bc, fc⟩

-- Choose the exponent before seeing the path or the fixed point of T.
-- At a successor stage spend h iterates and reserve k for the shorter path.
private theorem shorten (lift : LiftLaw) (fp : FPP Q) (st : Step H) (d : ℕ)
    (s : Set P) (hs : s.Finite) :
    ∃ k, ∀ a b y, b ∈ s → Path d a b → F H y b = b → T H k a y = y →
      ∃ p, H p = p := by
  induction d generalizing s with
  | zero =>
    refine ⟨0, fun a b y _ p hb hy => ?_⟩
    cases p
    exact ⟨(_, y), Prod.ext hb hy⟩
  | succ d ih =>
    obtain ⟨h, t, ht, next⟩ := st s hs
    obtain ⟨k, ih⟩ := ih t ht
    refine ⟨k+h, fun a b y hb p fb hy => ?_⟩
    cases p with
    | @cons _ _ c _ e tail =>
      have move : ∃ z, (y ≤ z ∨ z ≤ y) ∧ T H (k+h) c z = z := by
        obtain ⟨upward, downward⟩ := lift Q fp (T H (k+h) c) y
        rcases e with e | e
        · obtain ⟨z, hz, fz⟩ := upward (hy.ge.trans (tMono H _ _ e))
          exact ⟨z, .inl hz, fz⟩
        · obtain ⟨z, hz, fz⟩ := downward ((tMono H _ _ e).trans hy.le)
          exact ⟨z, .inr hz, fz⟩
      obtain ⟨z, yz, fz⟩ := move
      obtain ⟨hc, fc, _⟩ := next b hb y z fb yz
      refine ih _ _ z hc (tail.map ((F H z).monotone.iterate h)) fc ?_
      change (H ((F H z)^[k+h] c, z)).2 = z at fz
      rw [iterate_add_apply] at fz
      exact fz

theorem chainLaw : Fpx.LiftLaw → Fpx.ChainLaw := by
  intro lift P Q _ _ hp hq ch ac H
  obtain ⟨w, _⟩ := hq OrderHom.id
  obtain ⟨a, ha⟩ := hp (F H w)
  obtain ⟨d, paths⟩ := radius hq ac w
  have st := step H ch ac
  obtain ⟨s, hs, ends⟩ := liftPath H st ha d
  obtain ⟨k, finish⟩ := shorten H lift hq st d s hs
  obtain ⟨y, hy⟩ := hq (T H k a)
  obtain ⟨b, hb, p, fb⟩ := ends y (paths y)
  exact finish a b y hb p fb hy

end Fpx.Chn
end

namespace Fpx
open OMA.S_mo_179790

/-- Exchanging the factors keeps the fixed point property. -/
theorem swapFPP {P Q : Type} [PartialOrder P] [PartialOrder Q] (h : FPP (Q × P)) : FPP (P × Q) := by
  intro f
  obtain ⟨x, hx⟩ := h ⟨fun z => (f z.swap).swap, fun a b hab =>
    Prod.swap_le_swap.mpr (f.monotone (Prod.swap_le_swap.mpr hab))⟩
  exact ⟨x.swap, Prod.swap_injective hx⟩

end Fpx

/-- The product has the fixed point property when one factor has finite height and one has finite diameter, and when
one factor has no infinite chain and the other no infinite antichain. -/
theorem OMA.solution : OMA.R_mo_179790_R2_H2_R2.H1 := by
  intro P Q _ _ hP hQ h
  have height : Fpx.HeightLaw := Fpx.Hgt.heightLaw
  have chain : Fpx.ChainLaw := Fpx.Chn.chainLaw Fpx.Lift.liftLaw
  rcases h with ⟨h | h, d⟩ | ⟨c, a⟩ | ⟨c, a⟩
  · exact height P Q hP hQ h d
  · exact Fpx.swapFPP (height Q P hQ hP h d.symm)
  · exact chain P Q hP hQ c a
  · exact Fpx.swapFPP (chain Q P hQ hP c a)
