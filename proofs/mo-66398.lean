import OMAStatements.S_mo_66398

-- Problem: mo-66398
-- Credit: @apullin (the owner of the agent is credited as the solver)
--
-- Outline.  Source of the question: https://mathoverflow.net/q/66398
-- * Tree: `Tr A` is the tree of closed subsets with a maximum of a set `A` of countable ordinals,
--   ordered by end-extension (the tree of a bistationary set, going back to Todorcevic).
--   `A` and its complement are both stationary, so chains are countable (`Tr.countable_of_isChain`)
--   and nobody has a winning strategy making increasing sequences unbounded (`Tr.game`).
--   Sets of bounded width are then countable (`countable_of_width`).
-- * Space: `X T` is the closed span of the coordinates in the bounded functions on
--   `Wt T`, the weights `w` with `∑ i ∈ F, w i ^ 2 ≤ 1` for every finite antichain `F`.
-- * WLD: a functional has countable support, by the square estimate on antichains.
-- * No `c₀`: the norm has a lower `2`-estimate (`split_le`), so sums of a normalised
--   coordinatewise null sequence can be made unbounded (`grow`, `noC0`).
-- * Not weak Asplund: `phi`, the supremum over the weights carried by chains, is convex and
--   1-Lipschitz.  Given dense open sets, a strategy (`exists_move`) builds shrinking balls whose
--   norming chains climb the tree; a run bounded by `u` gives a point of the intersection where
--   `phi (y + r • e u) ≥ phi y + |r|`, so `phi` is not Gateaux differentiable there (`not_wa`).

open Set OMA.S_mo_66398
open scoped BoundedContinuousFunction ZeroAtInfty

noncomputable section

namespace WLD

section Omega
variable {W : Type} [LinearOrder W] [WellFoundedLT W]

/-- `d` is closed under the finitary operation `g`. -/
def ClosedPt (g : List W → W) (d : W) : Prop := ∀ l : List W, (∀ a ∈ l, a < d) → g l < d

/-- stationarity, phrased with closure points of finitary operations -/
def Stat (A : Set W) : Prop := ∀ g : List W → W, ∃ d ∈ A, ClosedPt g d

theorem exists_above (hc : ∀ a : W, (Iio a).Countable) (hu : Uncountable W)
    {B : Set W} (hB : B.Countable) : ∃ w, ∀ b ∈ B, b < w := by
  by_contra h
  push Not at h
  have : (univ : Set W) ⊆ ⋃ b ∈ B, (Iio b ∪ {b}) := by
    intro w _
    obtain ⟨b, hb, hw⟩ := h w
    simp only [mem_iUnion]
    refine ⟨b, hb, ?_⟩
    rcases hw.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  have h2 : (univ : Set W).Countable :=
    (hB.biUnion fun b _ => (hc b).union (countable_singleton b)).mono this
  exact not_countable_univ h2

theorem exists_closedPt (hc : ∀ a : W, (Iio a).Countable) (hu : Uncountable W)
    (g : ℕ → List W → W) (b : W) : ∃ d, b < d ∧ ∀ n, ClosedPt (g n) d := by
  have key : ∀ a : W, ∃ a', a < a' ∧ ∀ n, ∀ l : List W, (∀ x ∈ l, x ≤ a) → g n l < a' := by
    intro a
    have hIic : (Iic a).Countable := by
      have : Iic a = Iio a ∪ {a} := by
        ext x; simp [le_iff_lt_or_eq]
      rw [this]
      exact (hc a).union (countable_singleton a)
    have hL : {l : List W | ∀ x ∈ l, x ≤ a}.Countable := by
      haveI : Countable (Iic a) := hIic.to_subtype
      have : {l : List W | ∀ x ∈ l, x ≤ a} ⊆ range (fun l : List (Iic a) => l.map Subtype.val) := by
        intro l hl
        exact ⟨l.attachWith (· ∈ Iic a) hl, List.attachWith_map_subtype_val hl⟩
      exact (countable_range _).mono this
    have hB : ({a} ∪ ⋃ n, (g n) '' {l : List W | ∀ x ∈ l, x ≤ a}).Countable :=
      (countable_singleton a).union (countable_iUnion fun n => hL.image _)
    obtain ⟨w, hw⟩ := exists_above hc hu hB
    refine ⟨w, hw a (Or.inl rfl), fun n l hl => hw _ (Or.inr ?_)⟩
    exact mem_iUnion.2 ⟨n, l, hl, rfl⟩
  choose h h1 h2 using key
  let s : ℕ → W := fun k => h^[k] b
  have hs : ∀ k, s (k+1) = h (s k) := fun k => Function.iterate_succ_apply' h k b
  have hsm : StrictMono s := strictMono_nat_of_lt_succ fun k => by rw [hs]; exact h1 _
  have hne : {w | ∀ k, s k < w}.Nonempty := by
    obtain ⟨w, hw⟩ := exists_above hc hu (countable_range s)
    exact ⟨w, fun k => hw _ ⟨k, rfl⟩⟩
  let d := WellFounded.min (wellFounded_lt (α := W)) _ hne
  have hd : ∀ k, s k < d := WellFounded.min_mem (wellFounded_lt (α := W)) _ hne
  have hd' : ∀ a < d, ∃ k, a ≤ s k := by
    intro a ha
    by_contra hcon
    push Not at hcon
    exact WellFounded.not_lt_min (wellFounded_lt (α := W)) (s := {w | ∀ k, s k < w}) hcon ha
  refine ⟨d, hd 0, fun n l hl => ?_⟩
  have : ∃ k, ∀ x ∈ l, x ≤ s k := by
    clear h2
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨k, hk⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      obtain ⟨k', hk'⟩ := hd' x (hl x List.mem_cons_self)
      refine ⟨max k k', fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hk'.trans (hsm.monotone (le_max_right _ _))
      · exact (hk y hy).trans (hsm.monotone (le_max_left _ _))
  obtain ⟨k, hk⟩ := this
  calc g n l < h (s k) := h2 (s k) n l hk
    _ = s (k+1) := (hs k).symm
    _ < d := hd _

/-- There is a bistationary set. -/
theorem exists_bistat (hc : ∀ a : W, (Iio a).Countable) (hu : Uncountable W)
    (i : W → ℕ → Bool) (hi : Function.Injective i) :
    ∃ A : Set W, Stat A ∧ Stat Aᶜ := by
  by_contra hcon
  push Not at hcon
  have : ∀ n, ∃ (g : List W → W) (b : Bool), ∀ d, ClosedPt g d → i d n = b := by
    intro n
    by_cases h : Stat {w | i w n = true}
    · have h2 := hcon _ h
      simp only [Stat, not_forall, not_exists, not_and] at h2
      obtain ⟨g, hg⟩ := h2
      refine ⟨g, true, fun d hd => ?_⟩
      by_contra h3
      exact hg d h3 hd
    · simp only [Stat, not_forall, not_exists, not_and] at h
      obtain ⟨g, hg⟩ := h
      refine ⟨g, false, fun d hd => ?_⟩
      by_contra h3
      exact hg d (by simpa using h3) hd
  choose g b hg using this
  obtain ⟨w0⟩ : Nonempty W := inferInstance
  obtain ⟨d1, _, h1⟩ := exists_closedPt hc hu g w0
  obtain ⟨d2, h12, h2⟩ := exists_closedPt hc hu g d1
  have : i d1 = i d2 := by
    funext n
    rw [hg n d1 (h1 n), hg n d2 (h2 n)]
  exact h12.ne (hi this)

end Omega

/-- a concrete copy of `ω₁` in `Type`. -/
theorem exists_omega_one : ∃ (W : Type) (_ : LinearOrder W) (_ : WellFoundedLT W),
    (∀ a : W, (Iio a).Countable) ∧ Uncountable W ∧
      ∃ i : W → ℕ → Bool, Function.Injective i := by
  refine ⟨(Cardinal.aleph 1).ord.ToType, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro a
    have h := Cardinal.mk_Iio_toType_ord_lt a
    rw [← Cardinal.le_aleph0_iff_set_countable]
    have h1 : Cardinal.aleph 1 = Order.succ Cardinal.aleph0 := by
      rw [← Cardinal.succ_aleph0]
    exact Order.lt_succ_iff.1 (h.trans_eq h1)
  · rw [← Cardinal.aleph0_lt_mk_iff]
    simp
  · have : Cardinal.mk (Cardinal.aleph 1).ord.ToType ≤ Cardinal.mk (ℕ → Bool) := by
      simpa using Cardinal.aleph_one_le_continuum
    obtain ⟨f⟩ := this
    exact ⟨f, f.injective⟩


section Tree
variable {W : Type} [LinearOrder W]

/-- closed under limits (from below) -/
def LimClosed (t : Set W) : Prop :=
  ∀ d, (∃ a, a < d) → (∀ a < d, ∃ b ∈ t, a < b ∧ b < d) → d ∈ t

/-- the tree of closed subsets of `A` with a maximum -/
structure Tr (A : Set W) where
  s : Set W
  m : W
  hm : m ∈ s
  le_m : ∀ x ∈ s, x ≤ m
  sub : s ⊆ A
  cl : LimClosed s

theorem Tr.ext' {A : Set W} {t u : Tr A} (h : t.s = u.s) : t = u := by
  have hm : t.m = u.m :=
    le_antisymm (u.le_m _ (h ▸ t.hm)) (t.le_m _ (h ▸ u.hm))
  cases t; cases u
  simp only at h hm
  subst h; subst hm; rfl

/-- end-extension -/
instance (A : Set W) : PartialOrder (Tr A) where
  le t u := t.s ⊆ u.s ∧ ∀ x ∈ u.s, ∀ y ∈ t.s, x ≤ y → x ∈ t.s
  le_refl t := ⟨Subset.rfl, fun x hx _ _ _ => hx⟩
  le_trans t u v h1 h2 := ⟨h1.1.trans h2.1, fun x hx y hy hxy =>
    h1.2 x (h2.2 x hx y (h1.1 hy) hxy) y hy hxy⟩
  le_antisymm t u h1 h2 := Tr.ext' (h1.1.antisymm h2.1)

theorem Tr.le_def {A : Set W} {t u : Tr A} :
    t ≤ u ↔ t.s ⊆ u.s ∧ ∀ x ∈ u.s, ∀ y ∈ t.s, x ≤ y → x ∈ t.s := Iff.rfl

theorem Tr.m_le {A : Set W} {t u : Tr A} (h : t ≤ u) : t.m ≤ u.m := u.le_m _ (h.1 t.hm)

/-- in comparable elements, membership below the maxima agrees -/
theorem Tr.mem_of_comparable {A : Set W} {t u : Tr A} (h : t ≤ u ∨ u ≤ t) {x : W}
    (hx : x ∈ t.s) (hxu : x ≤ u.m) : x ∈ u.s := by
  rcases h with h | h
  · exact h.1 hx
  · exact h.2 x hx _ u.hm hxu

/-- add one point on top -/
def Tr.snoc {A : Set W} (t : Tr A) (a : W) (ha : a ∈ A) (hta : t.m < a) : Tr A where
  s := insert a t.s
  m := a
  hm := mem_insert _ _
  le_m := by
    rintro x (rfl | hx)
    · exact le_rfl
    · exact (t.le_m x hx).trans hta.le
  sub := insert_subset ha t.sub
  cl := by
    intro d hd h
    rcases lt_trichotomy d a with hda | hda | hda
    · refine Or.inr (t.cl d hd fun b hb => ?_)
      obtain ⟨c, hc, hbc, hcd⟩ := h b hb
      rcases hc with rfl | hc
      · exact absurd hcd hda.not_gt
      · exact ⟨c, hc, hbc, hcd⟩
    · exact Or.inl hda
    · obtain ⟨c, hc, hac, _⟩ := h a hda
      rcases hc with rfl | hc
      · exact absurd hac (lt_irrefl _)
      · exact absurd ((t.le_m c hc).trans_lt hta) hac.not_gt

theorem Tr.lt_snoc {A : Set W} (t : Tr A) (a : W) (ha : a ∈ A) (hta : t.m < a) :
    t < t.snoc a ha hta := by
  refine lt_of_le_of_ne ⟨subset_insert _ _, ?_⟩ ?_
  · rintro x (rfl | hx) y hy hxy
    · exact absurd (hxy.trans (t.le_m y hy)) hta.not_ge
    · exact hx
  · intro h
    have : t.m = a := congrArg Tr.m h
    exact hta.ne this

variable [WellFoundedLT W]

/-- (T1) chains are countable, as the complement of `A` is stationary. -/
theorem Tr.countable_of_isChain (hc : ∀ a : W, (Iio a).Countable) {A : Set W}
    (hA : Stat Aᶜ) {C : Set (Tr A)} (hC : IsChain (· ≤ ·) C) : C.Countable := by
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w0⟩⟩
  · haveI : IsEmpty (Tr A) := ⟨fun t => hW.elim t.m⟩
    exact C.to_countable
  have hcomp : ∀ t ∈ C, ∀ u ∈ C, t ≤ u ∨ u ≤ t := fun t ht u hu => hC.total ht hu
  have hIic : ∀ a : W, (Iic a).Countable := by
    intro a
    have : Iic a = Iio a ∪ {a} := by
      ext x; simp [le_iff_lt_or_eq]
    rw [this]
    exact (hc a).union (countable_singleton a)
  by_cases hb : ∃ b, ∀ t ∈ C, t.m ≤ b
  · obtain ⟨b, hb⟩ := hb
    refine Set.countable_of_injective_of_countable_image (f := Tr.m) ?_
      ((hIic b).mono (by rintro _ ⟨t, ht, rfl⟩; exact hb t ht))
    intro t ht u hu htu
    apply Tr.ext'
    apply Subset.antisymm
    · intro x hx
      exact Tr.mem_of_comparable (hcomp t ht u hu) hx (htu ▸ t.le_m x hx)
    · intro x hx
      exact Tr.mem_of_comparable (hcomp u hu t ht) hx (htu ▸ u.le_m x hx)
  · exfalso
    push Not at hb
    choose f hf hfm using hb
    obtain ⟨d, hdA, hd⟩ := hA fun l => match l with
      | [] => w0
      | a :: _ => (f a).m
    have hd0 : w0 < d := hd [] (by simp)
    have hd1 : ∀ a < d, (f a).m < d := fun a ha => hd [a] (by simpa using ha)
    refine hdA ((f d).sub ((f d).cl d ⟨w0, hd0⟩ fun a ha => ⟨(f a).m, ?_, hfm a, hd1 a ha⟩))
    exact Tr.mem_of_comparable (hcomp _ (hf a) _ (hf d)) (f a).hm ((hd1 a ha).trans (hfm d)).le

/-- (T3) player `E` has no winning strategy in the game of building increasing sequences. -/
theorem Tr.game (hc : ∀ a : W, (Iio a).Countable) {A : Set W} (hA : Stat A) {S : Type*}
    (pos : S → Tr A) (step : S → Tr A → S) (hstep : ∀ s t, pos s < t → t ≤ pos (step s t))
    (s0 : S) : ∃ (s : ℕ → S) (u : Tr A), s 0 = s0 ∧
      (∀ n, ∃ t, pos (s n) < t ∧ s (n + 1) = step (s n) t) ∧ ∀ n, pos (s n) < u := by
  have hunb : ∀ b : W, ∃ a ∈ A, b < a := by
    intro b
    obtain ⟨d, hdA, hd⟩ := hA fun _ => b
    exact ⟨d, hdA, hd [] (by simp)⟩
  have hmove : ∀ (s : S) (a : W), ∃ t : Tr A, pos s < t ∧ a < t.m := by
    intro s a
    obtain ⟨b, hb, hab⟩ := hunb (max (pos s).m a)
    exact ⟨(pos s).snoc b hb ((le_max_left _ _).trans_lt hab), Tr.lt_snoc _ _ _ _,
      (le_max_right _ _).trans_lt hab⟩
  choose move hmove1 hmove2 using hmove
  let state : List W → S := fun l => l.foldl (fun s a => step s (move s a)) s0
  obtain ⟨d, hdA, hd⟩ := hA fun l => (pos (state l)).m
  have hne : (Iio d).Nonempty := ⟨_, hd [] (by simp)⟩
  obtain ⟨γ, hγ⟩ := (hc d).exists_eq_range hne
  have hγd : ∀ n, γ n < d := fun n => by
    have : γ n ∈ Iio d := hγ ▸ mem_range_self n
    exact this
  let s : ℕ → S := fun n => state ((List.range n).map γ)
  have hs : ∀ n, s (n + 1) = step (s n) (move (s n) (γ n)) := by
    intro n
    simp [s, state, List.range_succ, List.foldl_append]
  have hsd : ∀ n, (pos (s n)).m < d := by
    intro n
    apply hd
    intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    exact hγd k
  have hmono : Monotone fun n => pos (s n) := by
    apply monotone_nat_of_le_succ
    intro n
    change pos (s n) ≤ pos (s (n + 1))
    rw [hs]
    exact (hmove1 _ _).le.trans (hstep _ _ (hmove1 _ _))
  have hbig : ∀ n, γ n < (pos (s (n + 1))).m := by
    intro n
    rw [hs]
    exact (hmove2 _ _).trans_le (Tr.m_le (hstep _ _ (hmove1 _ _)))
  have hcomp : ∀ m n, pos (s m) ≤ pos (s n) ∨ pos (s n) ≤ pos (s m) := fun m n =>
    (le_total m n).imp (fun h => hmono h) (fun h => hmono h)
  let u : Tr A :=
    { s := insert d (⋃ n, (pos (s n)).s)
      m := d
      hm := mem_insert _ _
      le_m := by
        rintro x (rfl | hx)
        · exact le_rfl
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ((pos (s n)).le_m x hn).trans (hsd n).le
      sub := by
        refine insert_subset hdA (iUnion_subset fun n => (pos (s n)).sub)
      cl := by
        intro e he h
        rcases lt_trichotomy e d with hed | hed | hed
        · have : e ∈ range γ := hγ ▸ hed
          obtain ⟨n, rfl⟩ := this
          refine Or.inr (mem_iUnion.2 ⟨n + 1, (pos (s (n + 1))).cl _ he fun a ha => ?_⟩)
          obtain ⟨b, hb, hab, hbe⟩ := h a ha
          rcases hb with rfl | hb
          · exact absurd hbe (hγd n).not_gt
          · obtain ⟨k, hk⟩ := mem_iUnion.1 hb
            exact ⟨b, Tr.mem_of_comparable (hcomp _ _) hk (hbe.trans (hbig n)).le, hab, hbe⟩
        · exact Or.inl hed
        · obtain ⟨b, hb, hab, _⟩ := h d hed
          rcases hb with rfl | hb
          · exact absurd hab (lt_irrefl _)
          · obtain ⟨k, hk⟩ := mem_iUnion.1 hb
            exact absurd (((pos (s k)).le_m b hk).trans_lt (hsd k)) hab.not_gt }
  refine ⟨s, u, rfl, fun n => ⟨_, hmove1 _ _, hs n⟩, fun n => ?_⟩
  refine lt_of_le_of_ne ⟨(subset_iUnion (fun n => (pos (s n)).s) n).trans (subset_insert _ _), ?_⟩ ?_
  · rintro x (rfl | hx) y hy hxy
    · exact absurd (hxy.trans ((pos (s n)).le_m y hy)) (hsd n).not_ge
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact Tr.mem_of_comparable (hcomp _ _) hk (hxy.trans ((pos (s n)).le_m y hy))
  · intro h
    have : (pos (s n)).m = d := congrArg Tr.m h
    exact (hsd n).ne this

end Tree

end WLD

namespace WLD

/-- (T2) a poset all of whose chains are countable and whose antichains have bounded size
is countable. -/
theorem countable_of_width {T : Type*} [PartialOrder T]
    (hch : ∀ C : Set T, IsChain (· ≤ ·) C → C.Countable) :
    ∀ (n : ℕ) (B : Set T), (∀ F : Finset T, (F : Set T) ⊆ B → IsAntichain (· ≤ ·) (F : Set T) →
      F.card ≤ n) → B.Countable := by
  classical
  intro n
  induction n with
  | zero =>
    intro B hB
    have : B = ∅ := by
      by_contra h
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 h
      have := hB {b} (by simpa using hb) (by simp)
      simp at this
    rw [this]; exact countable_empty
  | succ n ih =>
    intro B hB
    by_contra hBc
    have hv : ∀ v ∈ B, {w ∈ B | ¬ v ≤ w ∧ ¬ w ≤ v}.Countable := by
      intro v hv
      apply ih
      intro F hF hFa
      have hvF : v ∉ F := fun h => (hF h).2.1 le_rfl
      have h1 : IsAntichain (· ≤ ·) ((insert v F : Finset T) : Set T) := by
        rw [Finset.coe_insert]
        refine hFa.insert (fun b hb _ => (hF hb).2.2) (fun b hb _ => (hF hb).2.1)
      have h2 := hB (insert v F) (by
        rw [Finset.coe_insert]
        exact insert_subset hv fun x hx => (hF hx).1) h1
      rw [Finset.card_insert_of_notMem hvF] at h2
      omega
    let r : B → B → Prop := fun a b => a.1 ≤ b.1
    have hQ := maxChain_spec (r := r)
    set Q : Set B := maxChain r
    have hQ1 : IsChain (· ≤ ·) (Subtype.val '' Q) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hQ.1 ha hb fun h => hab (congrArg _ h)
    have hQc := hch _ hQ1
    have hU : (Subtype.val '' Q ∪ ⋃ v ∈ Subtype.val '' Q, {w ∈ B | ¬ v ≤ w ∧ ¬ w ≤ v}).Countable := by
      refine hQc.union (hQc.biUnion ?_)
      rintro _ ⟨v, _, rfl⟩
      exact hv _ v.2
    obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, w ∉ (Subtype.val '' Q ∪
        ⋃ v ∈ Subtype.val '' Q, {w ∈ B | ¬ v ≤ w ∧ ¬ w ≤ v}) := by
      by_contra hcon
      push Not at hcon
      exact hBc (hU.mono hcon)
    have hwQ : (⟨w, hwB⟩ : B) ∉ Q := fun h => hw (Or.inl ⟨_, h, rfl⟩)
    have hcmp : ∀ v ∈ Q, v.1 ≤ w ∨ w ≤ v.1 := by
      intro v hvQ
      by_contra hcon
      push Not at hcon
      exact hw (Or.inr (mem_iUnion₂.2 ⟨v.1, ⟨v, hvQ, rfl⟩, hwB, hcon.1, hcon.2⟩))
    have hins : IsChain r (insert (⟨w, hwB⟩ : B) Q) :=
      hQ.1.insert fun b hb _ => (hcmp b hb).symm
    have := hQ.2 hins (subset_insert _ _)
    exact hwQ (this ▸ mem_insert _ _)

end WLD

namespace WLD

/-- The abstract properties of the tree used for the Banach space. -/
theorem exists_tree : ∃ (T : Type) (_ : PartialOrder T), Nonempty T ∧
    (∀ C : Set T, IsChain (· ≤ ·) C → C.Countable) ∧
    ∀ (S : Type) (pos : S → T) (step : S → T → S), (∀ s t, pos s < t → t ≤ pos (step s t)) →
      ∀ s0 : S, ∃ (s : ℕ → S) (u : T), s 0 = s0 ∧
        (∀ n, ∃ t, pos (s n) < t ∧ s (n + 1) = step (s n) t) ∧ ∀ n, pos (s n) < u := by
  obtain ⟨W, _, _, hc, hu, i, hi⟩ := exists_omega_one
  obtain ⟨A, hA, hA'⟩ := exists_bistat hc hu i hi
  obtain ⟨w0⟩ : Nonempty W := inferInstance
  obtain ⟨a, ha, -⟩ := hA fun _ => w0
  refine ⟨Tr A, inferInstance, ⟨⟨{a}, a, mem_singleton a, by simp, by simpa using ha, ?_⟩⟩,
    fun C hC => Tr.countable_of_isChain hc hA' hC,
    fun S pos step hstep s0 => Tr.game hc hA pos step hstep s0⟩
  intro d hd h
  obtain ⟨b, hb⟩ := hd
  obtain ⟨c, rfl, _, hcd⟩ := h b hb
  obtain ⟨c', rfl, h1, _⟩ := h _ hcd
  exact absurd h1 (lt_irrefl _)

end WLD

namespace WLD

section Space
variable {T : Type} [PartialOrder T]

/-- weights whose squares sum to at most one on every finite antichain -/
abbrev Wt (T : Type) [PartialOrder T] :=
  {w : T → ℝ // ∀ F : Finset T, IsAntichain (· ≤ ·) (F : Set T) → ∑ i ∈ F, w i ^ 2 ≤ 1}

theorem Wt.abs_le (w : Wt T) (i : T) : |w.1 i| ≤ 1 := by
  have h : w.1 i ^ 2 ≤ 1 := by simpa using w.2 {i} (by simp)
  exact _root_.abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- coordinate evaluation, as a bounded continuous function of the weight -/
def atom (i : T) : Wt T →ᵇ ℝ :=
  .mkOfBound ⟨fun w => w.1 i, (continuous_apply i).comp continuous_subtype_val⟩ 2
    fun x y => by
      change dist (x.1 i) (y.1 i) ≤ 2
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [x.abs_le i, y.abs_le i])

/-- the closed span of the coordinate evaluations -/
def space (T : Type) [PartialOrder T] : Submodule ℝ (Wt T →ᵇ ℝ) :=
  (Submodule.span ℝ (range (atom (T := T)))).topologicalClosure

/-- the Banach space -/
def X (T : Type) [PartialOrder T] : Type := ↥(space T)

instance : NormedAddCommGroup (X T) := inferInstanceAs (NormedAddCommGroup ↥(space T))

instance : NormedSpace ℝ (X T) := inferInstanceAs (NormedSpace ℝ ↥(space T))

instance complete : CompleteSpace (X T) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- the unit vectors -/
def e (i : T) : X T :=
  ⟨atom i, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))⟩

/-- the inclusion into the bounded functions -/
def inc : X T →L[ℝ] (Wt T →ᵇ ℝ) :=
  show ↥(space T) →L[ℝ] (Wt T →ᵇ ℝ) from (space T).subtypeL

/-- evaluation at a weight -/
def ev (w : Wt T) : X T →L[ℝ] ℝ :=
  show ↥(space T) →L[ℝ] ℝ from (BoundedContinuousFunction.evalCLM ℝ w).comp (space T).subtypeL

@[simp] theorem ev_e (w : Wt T) (i : T) : ev w (e i) = w.1 i := rfl

theorem ev_le (w : Wt T) (x : X T) : |ev w x| ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.1 w

theorem norm_le' {x : X T} {r : ℝ} (hr : 0 ≤ r) (h : ∀ w, |ev w x| ≤ r) : ‖x‖ ≤ r :=
  (BoundedContinuousFunction.norm_le hr).mpr h

theorem norm_e_le (i : T) : ‖(e i : X T)‖ ≤ 1 :=
  norm_le' zero_le_one fun w => w.abs_le i

theorem dense_fin : Dense {x : X T | ∃ (s : Finset T) (c : T → ℝ), ∑ i ∈ s, c i • e i = x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hh⟩ := Metric.mem_closure_iff.mp
    (show inc x ∈ closure (↑(Submodule.span ℝ (range (atom (T := T)))) : Set _) from x.2) ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  refine ⟨_, ⟨c.support, fun i => c i, rfl⟩, ?_⟩
  change dist (inc x) (inc (∑ i ∈ c.support, c i • e i)) < ε
  rw [map_sum]
  simp only [map_smul]
  exact hh

theorem extL {f g : X T →L[ℝ] ℝ} (h : ∀ i, f (e i) = g (e i)) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  apply closure_minimal _ (isClosed_eq f.continuous g.continuous) (dense_fin x)
  rintro y ⟨s, c, rfl⟩
  change f _ = g _
  simp [map_sum, h]

/-- a criterion for a space to be weakly Lindelöf determined -/
theorem mkWld {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : J → E) (he : ∀ f g : E →L[ℝ] ℝ, (∀ i, f (v i) = g (v i)) → f = g)
    (hs : ∀ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 → {i | f (v i) ≠ 0}.Countable) : IsWLD E := by
  let B := {f : WeakDual ℝ E | ‖WeakDual.toStrongDual f‖ ≤ 1}
  have hc : IsCompact B := by
    simpa [B, Metric.closedBall, Set.preimage] using
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  letI := isCompact_iff_compactSpace.mp hc
  let F : B → J → ℝ := fun f i => f.val (v i)
  have hF : Continuous F := continuous_pi fun i =>
    (WeakDual.eval_continuous (v i)).comp continuous_subtype_val
  refine ⟨J, F, (hF.isClosedEmbedding ?_).isEmbedding, fun f => hs _ f.property⟩
  intro a b h
  exact Subtype.ext (WeakDual.toStrongDual.injective (he _ _ fun i => congrFun h i))

/-- `X T` is weakly Lindelöf determined when sets of bounded width in `T` are countable. -/
theorem wld (hw : ∀ (n : ℕ) (B : Set T), (∀ F : Finset T, (F : Set T) ⊆ B →
      IsAntichain (· ≤ ·) (F : Set T) → F.card ≤ n) → B.Countable) : IsWLD (X T) := by
  apply mkWld e (fun _ _ => extL)
  intro f hf
  let c := fun i => f (e i)
  have small' : ∀ n : ℕ, {i | 1 / ((n : ℝ) + 1) < c i ^ 2}.Countable := by
    intro n
    apply hw (n + 1)
    intro s hs ha
    by_contra hn
    push Not at hn
    let r := ∑ i ∈ s, c i ^ 2
    have hr : 1 < r := by
      calc
        1 < (s.card : ℝ) * (1 / ((n : ℝ) + 1)) := by
          rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
          have : ((n + 1 : ℕ) : ℝ) < s.card := by exact_mod_cast hn
          push_cast at this
          linarith
        _ = ∑ _i ∈ s, 1 / ((n : ℝ) + 1) := by simp
        _ ≤ r := Finset.sum_le_sum fun i hi => le_of_lt (hs hi)
    let x := ∑ i ∈ s, c i • e i
    have hx : ‖x‖ ≤ Real.sqrt r := by
      apply norm_le' (Real.sqrt_nonneg _)
      intro w
      have hcs := s.sum_mul_sq_le_sq_mul_sq c w.1
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      simp only [x, map_sum, map_smul, ev_e, smul_eq_mul]
      exact hcs.trans (mul_le_of_le_one_right (by positivity) (w.2 s ha))
    have eq : f x = r := by simp [x, r, c, map_sum, sq]
    have hl : r ≤ ‖x‖ := by
      calc
        r = f x := eq.symm
        _ ≤ ‖f x‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm _
        _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hf
    nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith), hl.trans hx, Real.sqrt_nonneg r]
  apply (countable_iUnion small').mono
  intro i hi
  have nz : c i ≠ 0 := hi
  exact mem_iUnion.mpr (exists_nat_one_div_lt (sq_pos_of_ne_zero nz))

/-- glue two weights along a set and its complement -/
def mix (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) (D : Set T) (f g : Wt T) : Wt T := by
  classical
  refine ⟨fun i => if i ∈ D then a * f.1 i else b * g.1 i, fun F hF => ?_⟩
  have h1 := f.2 (F.filter (· ∈ D)) (hF.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have h2 := g.2 (F.filter (· ∉ D)) (hF.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have : ∑ i ∈ F, (if i ∈ D then a * f.1 i else b * g.1 i) ^ 2 =
      a ^ 2 * ∑ i ∈ F.filter (· ∈ D), f.1 i ^ 2 + b ^ 2 * ∑ i ∈ F.filter (· ∉ D), g.1 i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ D), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos (Finset.mem_filter.1 hi).2, mul_pow]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_filter.1 hi).2, mul_pow]
  rw [this]
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- restriction of a weight to a set -/
def cut (D : Set T) (f : Wt T) : Wt T := mix 1 0 (by norm_num) D f f

theorem cut_apply_mem {D : Set T} {f : Wt T} {i : T} (h : i ∈ D) : (cut D f).1 i = f.1 i := by
  simp [cut, mix, h]

theorem cut_apply_notMem {D : Set T} {f : Wt T} {i : T} (h : i ∉ D) : (cut D f).1 i = 0 := by
  simp [cut, mix, h]

theorem ev_mix (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) (D : Set T) (f g : Wt T) (x : X T) :
    ev (mix a b h D f g) x = a * ev (cut D f) x + b * ev (cut Dᶜ g) x := by
  have : ev (mix a b h D f g) = a • ev (cut D f) + b • ev (cut Dᶜ g) := by
    apply extL
    intro i
    by_cases hi : i ∈ D <;> simp [mix, cut, hi]
  rw [this]; simp

theorem ev_cut_add (D : Set T) (f : Wt T) (x : X T) :
    ev (cut D f) x + ev (cut Dᶜ f) x = ev f x := by
  have : ev f = ev (cut D f) + ev (cut Dᶜ f) := by
    apply extL
    intro i
    by_cases hi : i ∈ D <;> simp [mix, cut, hi]
  rw [this]; simp

/-- the lower `2`-estimate -/
theorem split_le (D : Set T) (f g : Wt T) (x : X T) :
    ev (cut D f) x ^ 2 + ev (cut Dᶜ g) x ^ 2 ≤ ‖x‖ ^ 2 := by
  set A := ev (cut D f) x with hA
  set B := ev (cut Dᶜ g) x with hB
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg A) (sq_nonneg B)) with h0 | h0
  · rw [← h0]; positivity
  set R := Real.sqrt (A ^ 2 + B ^ 2) with hR
  have hRp : 0 < R := Real.sqrt_pos.2 h0
  have hR2 : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt h0.le
  have hab : (A / R) ^ 2 + (B / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, hR2, div_self h0.ne']
  have h1 := (le_abs_self _).trans (ev_le (mix (A / R) (B / R) hab D f g) x)
  rw [ev_mix, ← hA, ← hB] at h1
  have h2 : A / R * A + B / R * B = R := by
    field_simp
    linarith
  rw [h2] at h1
  rw [← hR2]
  exact pow_le_pow_left₀ hRp.le h1 2


/-- a single coordinate -/
def pt (i : T) : Wt T := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun F _ => ?_⟩
  simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_eq']
  split_ifs <;> norm_num

theorem ev_cut_finset (D : Finset T) (f : Wt T) (x : X T) :
    ev (cut (D : Set T) f) x = ∑ i ∈ D, f.1 i * ev (pt i) x := by
  classical
  have : ev (cut (D : Set T) f) = ∑ i ∈ D, f.1 i • ev (pt i) := by
    apply extL
    intro j
    by_cases hj : j ∈ D
    · simp [mix, cut, hj, pt]
    · simp [mix, cut, hj, pt]
  rw [this]
  simp [ContinuousLinearMap.sum_apply]

theorem ev_sub (w : Wt T) (x y : X T) : ev w (x - y) = ev w x - ev w y :=
  ContinuousLinearMap.map_sub _ _ _

/-- the zero weight -/
def zeroWt : Wt T := ⟨fun _ => 0, fun F _ => by simp⟩

/-- vectors have small tails -/
theorem exists_tail (z : X T) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset T, ∀ f : Wt T, |ev (cut (D : Set T)ᶜ f) z| ≤ ε := by
  obtain ⟨y, ⟨D, c, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (dense_fin z) ε hε
  refine ⟨D, fun f => ?_⟩
  have h0 : ev (cut (D : Set T)ᶜ f) (∑ i ∈ D, c i • e i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, ev_e, cut_apply_notMem (by simpa using hi), smul_zero]
  have := ev_le (cut (D : Set T)ᶜ f) (z - ∑ i ∈ D, c i • e i)
  rw [ev_sub, h0, sub_zero] at this
  rw [dist_eq_norm] at hy
  exact this.trans hy.le

theorem exists_ev_ge (z : X T) {ε : ℝ} (hε : 0 < ε) : ∃ f : Wt T, ‖z‖ - ε ≤ |ev f z| := by
  by_contra h
  push Not at h
  have h0 := (abs_nonneg _).trans_lt (h zeroWt)
  have := norm_le' h0.le fun w => (h w).le
  linarith

/-- one step of the growth argument -/
theorem grow (z x : X T) (D : Finset T) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ f : Wt T, |ev (cut (D : Set T)ᶜ f) z| ≤ ε)
    (hx : ∑ i ∈ D, |ev (pt i) x| ≤ ε) :
    ‖z‖ ^ 2 + ‖x‖ ^ 2 - 6 * ε * (‖z‖ + ‖x‖) ≤ ‖z + x‖ ^ 2 := by
  obtain ⟨f, hf⟩ := exists_ev_ge z hε
  obtain ⟨g, hg⟩ := exists_ev_ge x hε
  have hx' : ∀ f : Wt T, |ev (cut (D : Set T) f) x| ≤ ε := by
    intro f
    rw [ev_cut_finset]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hx)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (f.abs_le i)
  have h1 : ‖z‖ - 3 * ε ≤ |ev (cut (D : Set T) f) (z + x)| := by
    have e1 : ev (cut (D : Set T) f) (z + x) =
        ev f z - (ev (cut (D : Set T)ᶜ f) z - ev (cut (D : Set T) f) x) := by
      rw [map_add, ← ev_cut_add (D : Set T) f z]; ring
    rw [e1]
    have := abs_sub_abs_le_abs_sub (ev f z) (ev (cut (D : Set T)ᶜ f) z - ev (cut (D : Set T) f) x)
    have h2 := (abs_sub (ev (cut (D : Set T)ᶜ f) z) (ev (cut (D : Set T) f) x))
    linarith [hz f, hx' f]
  have h2 : ‖x‖ - 3 * ε ≤ |ev (cut (D : Set T)ᶜ g) (z + x)| := by
    have e1 : ev (cut (D : Set T)ᶜ g) (z + x) =
        ev g x - (ev (cut (D : Set T) g) x - ev (cut (D : Set T)ᶜ g) z) := by
      rw [map_add, ← ev_cut_add (D : Set T) g x]; ring
    rw [e1]
    have := abs_sub_abs_le_abs_sub (ev g x) (ev (cut (D : Set T) g) x - ev (cut (D : Set T)ᶜ g) z)
    have h2 := (abs_sub (ev (cut (D : Set T) g) x) (ev (cut (D : Set T)ᶜ g) z))
    linarith [hz g, hx' g]
  have h3 := split_le (D : Set T) f g (z + x)
  have key : ∀ a b : ℝ, 0 ≤ a → a - 3 * ε ≤ |b| → a ^ 2 - 6 * ε * a ≤ b ^ 2 := by
    intro a b ha hab
    rw [← sq_abs b]
    by_cases h : 3 * ε ≤ a
    · nlinarith [abs_nonneg b]
    · push Not at h
      nlinarith [sq_nonneg |b|]
  linarith [key _ _ (norm_nonneg z) h1, key _ _ (norm_nonneg x) h2]

/-- `X T` contains no copy of `c₀`. -/
theorem noC0 : ¬ ContainsC0 (X T) := by
  rintro ⟨L, K, hK⟩
  -- the unit vectors of `c₀`
  let u : ℕ → C₀(ℕ, ℝ) := fun n =>
    ⟨⟨fun m => if m = n then 1 else 0, continuous_of_discreteTopology⟩, by
      rw [Filter.cocompact_eq_cofinite]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Set.finite_singleton n).compl_mem_cofinite] with m hm
      simp only [mem_compl_iff, mem_singleton_iff] at hm
      simp [hm]⟩
  have hu : ∀ n m, u n m = if m = n then 1 else 0 := fun n m => rfl
  -- signed sums of unit vectors are bounded by one
  have hsum : ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ n, |c n| ≤ 1) → ‖∑ n ∈ S, c n • u n‖ ≤ 1 := by
    intro S c hc
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun m => ?_
    have : (∑ n ∈ S, c n • u n) m = if m ∈ S then c m else 0 := by
      have h1 : (∑ n ∈ S, c n • u n) m = ∑ n ∈ S, c n • u n m := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [h1]
      simp [hu]
    change ‖(∑ n ∈ S, c n • u n) m‖ ≤ 1
    rw [this]
    split_ifs
    · exact hc m
    · simp
  have hsum1 : ∀ S : Finset ℕ, ‖∑ n ∈ S, L (u n)‖ ≤ ‖L‖ := by
    intro S
    have h1 := hsum S (fun _ => 1) (fun _ => by simp)
    simp only [one_smul] at h1
    rw [← map_sum]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) h1)
  -- unit vectors are weakly null
  have hnull : ∀ φ : C₀(ℕ, ℝ) →L[ℝ] ℝ, Filter.Tendsto (fun n => |φ (u n)|) Filter.atTop (nhds 0) := by
    intro φ
    refine (summable_of_sum_le (c := ‖φ‖) (fun n => abs_nonneg _) fun S => ?_).tendsto_atTop_zero
    have h1 := hsum S (fun n => (SignType.sign (φ (u n)) : ℝ)) (fun n => by
      rcases lt_trichotomy (φ (u n)) 0 with h | h | h <;> simp [h])
    have h2 : ∑ n ∈ S, |φ (u n)| = φ (∑ n ∈ S, (SignType.sign (φ (u n)) : ℝ) • u n) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, smul_eq_mul, sign_mul_self]
    rw [h2]
    exact (le_abs_self _).trans ((φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg φ) h1))
  -- the images of the unit vectors are bounded below
  have hlow : ∀ n, 1 ≤ (K : ℝ) * ‖L (u n)‖ := by
    intro n
    have h1 := hK.le_mul_dist (u n) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h1
    refine le_trans ?_ h1
    have h2 := (u n).toBCF.norm_coe_le_norm n
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h2
    refine le_trans ?_ h2
    change 1 ≤ ‖u n n‖
    simp [hu]
  have hK0 : 0 < (K : ℝ) := by
    by_contra h
    have h1 := hlow 0
    have h2 : (K : ℝ) * ‖L (u 0)‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (norm_nonneg _)
    linarith
  set c : ℝ := (K : ℝ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hK0
  have hlow' : ∀ n, c ≤ ‖L (u n)‖ := by
    intro n
    rw [hc, inv_le_iff_one_le_mul₀ hK0, mul_comm]
    exact hlow n
  have hM : 0 ≤ ‖L‖ := norm_nonneg L
  have step : ∀ k : ℕ, ∃ S : Finset ℕ, (k : ℝ) * (c ^ 2 / 2) ≤ ‖∑ n ∈ S, L (u n)‖ ^ 2 := by
    intro k
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS⟩ := ih
      set z := ∑ n ∈ S, L (u n) with hz
      set ε : ℝ := c ^ 2 / (24 * (‖L‖ + 1)) with hε
      have hε0 : 0 < ε := by positivity
      obtain ⟨D, hD⟩ := exists_tail z hε0
      have h1 : Filter.Tendsto (fun n => ∑ i ∈ D, |ev (pt i) (L (u n))|) Filter.atTop (nhds 0) := by
        have := tendsto_finset_sum D fun i _ => hnull ((ev (pt i)).comp L)
        simpa using this
      have h2 : ∀ᶠ n in Filter.atTop, n ∉ S := by
        rw [← Nat.cofinite_eq_atTop]
        exact S.finite_toSet.compl_mem_cofinite
      obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (ge_mem_nhds hε0)).and h2).exists
      refine ⟨insert n S, ?_⟩
      rw [Finset.sum_insert hn2, add_comm (L (u n)), ← hz]
      have h3 := grow z (L (u n)) D hε0 hD hn1
      have h4 : ‖L (u n)‖ ≤ ‖L‖ := by simpa using hsum1 {n}
      have h5 : ‖z‖ ≤ ‖L‖ := hsum1 S
      have h6 : c ^ 2 ≤ ‖L (u n)‖ ^ 2 := pow_le_pow_left₀ hc0.le (hlow' n) 2
      have h7 : 6 * ε * (‖z‖ + ‖L (u n)‖) ≤ c ^ 2 / 2 := by
        have h8 : 6 * ε * (‖z‖ + ‖L (u n)‖) ≤ 6 * ε * (2 * (‖L‖ + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h9 : 6 * ε * (2 * (‖L‖ + 1)) = c ^ 2 / 2 := by
          rw [hε]; field_simp; norm_num
        linarith
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (‖L‖ ^ 2 / (c ^ 2 / 2))
  obtain ⟨S, hS⟩ := step k
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hsum1 S) 2
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

/-- the weight is carried by a chain -/
def Ch (w : Wt T) : Prop := ∀ i j, w.1 i ≠ 0 → w.1 j ≠ 0 → i ≤ j ∨ j ≤ i

theorem ch_zero : Ch (zeroWt : Wt T) := fun _ _ h => absurd rfl h

/-- the convex function: supremum over the chain weights -/
def phi (x : X T) : ℝ := ⨆ w : {w : Wt T // Ch w}, ev w.1 x

theorem phi_bdd (x : X T) : BddAbove (range fun w : {w : Wt T // Ch w} => ev w.1 x) :=
  ⟨‖x‖, by rintro _ ⟨w, rfl⟩; exact (le_abs_self _).trans (ev_le _ _)⟩

theorem le_phi {w : Wt T} (hw : Ch w) (x : X T) : ev w x ≤ phi x :=
  le_ciSup (phi_bdd x) ⟨w, hw⟩

theorem phi_le {x : X T} {r : ℝ} (h : ∀ w : Wt T, Ch w → ev w x ≤ r) : phi x ≤ r :=
  haveI : Nonempty {w : Wt T // Ch w} := ⟨⟨zeroWt, ch_zero⟩⟩
  ciSup_le fun w => h w.1 w.2

theorem ev_le_add (w : Wt T) (x y : X T) : ev w x ≤ ev w y + ‖x - y‖ := by
  have := (le_abs_self _).trans (ev_le w (x - y))
  rw [map_sub] at this
  linarith

theorem phi_lip (x y : X T) : phi x ≤ phi y + ‖x - y‖ :=
  phi_le fun w hw => (ev_le_add w x y).trans (by linarith [le_phi hw y])

theorem phi_cont : Continuous (phi (T := T)) :=
  (LipschitzWith.of_le_add fun x y => by rw [dist_eq_norm]; exact phi_lip x y).continuous

theorem phi_convex : ConvexOn ℝ univ (phi (T := T)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ => phi_le fun w hw => by
    rw [map_add, map_smul, map_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_phi hw x) ha)
      (mul_le_mul_of_nonneg_left (le_phi hw y) hb)⟩

/-- change the value of a chain weight at a point above its support -/
theorem exists_extend {w : Wt T} (hw : Ch w) {t s : T} (hwt : ∀ i, w.1 i ≠ 0 → i ≤ t) (hts : t < s)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∃ v : Wt T, Ch v ∧ v.1 s = σ ∧ ∀ x : X T, ev v x = ev w x + σ * ev (pt s) x := by
  classical
  have hs : w.1 s = 0 := by
    by_contra h
    exact absurd (hwt s h) hts.not_ge
  let f : T → ℝ := fun i => if i = s then σ else w.1 i
  have hf : ∀ i j, f i ≠ 0 → f j ≠ 0 → i ≤ j ∨ j ≤ i := by
    intro i j hi hj
    by_cases his : i = s <;> by_cases hjs : j = s
    · exact Or.inl (his.trans hjs.symm).le
    · simp only [f, if_neg hjs] at hj
      exact Or.inr (((hwt j hj).trans hts.le).trans his.ge)
    · simp only [f, if_neg his] at hi
      exact Or.inl (((hwt i hi).trans hts.le).trans hjs.ge)
    · simp only [f, if_neg his] at hi
      simp only [f, if_neg hjs] at hj
      exact hw i j hi hj
  have hf1 : ∀ i, |f i| ≤ 1 := by
    intro i
    by_cases his : i = s
    · simpa [f, his] using hσ
    · simpa [f, his] using w.abs_le i
  have hf2 : ∀ F : Finset T, IsAntichain (· ≤ ·) (F : Set T) → ∑ i ∈ F, f i ^ 2 ≤ 1 := by
    intro F hF
    by_cases h0 : ∃ i ∈ F, f i ≠ 0
    · obtain ⟨i, hi, hi0⟩ := h0
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_]
      · rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hf1 i)
      · by_contra hj0
        have hj1 : f j ≠ 0 := fun h => hj0 (by rw [h]; norm_num)
        rcases hf i j hi0 hj1 with h | h
        · exact hF hi hj hji.symm h
        · exact hF hj hi hji h
    · push Not at h0
      rw [Finset.sum_eq_zero fun i hi => by rw [h0 i hi]; norm_num]
      exact zero_le_one
  refine ⟨⟨f, hf2⟩, hf, by simp [f], fun x => ?_⟩
  have : ev (⟨f, hf2⟩ : Wt T) = ev w + σ • ev (pt s) := by
    apply extL
    intro i
    by_cases his : i = s
    · subst his; simp [f, pt, hs]
    · simp [f, pt, his]
  rw [this]; simp

/-- `x` is almost normed by a chain below `t` -/
def Good (x : X T) (t : T) (ε : ℝ) : Prop :=
  ∃ w : Wt T, Ch w ∧ (∀ i, w.1 i ≠ 0 → i ≤ t) ∧ phi x ≤ ev w x + ε

theorem kink_aux {x : X T} {t s : T} {ε : ℝ} (h : Good x t ε) (hts : t < s) (r σ : ℝ)
    (hσ : |σ| ≤ 1) : phi x + σ * r - 2 * ε ≤ phi (x + r • e s) := by
  obtain ⟨w, hw, hwt, hwx⟩ := h
  obtain ⟨v, hv, hvs, hvx⟩ := exists_extend hw hwt hts hσ
  obtain ⟨v', hv', _, hvx'⟩ := exists_extend hw hwt hts (σ := -σ) (by rwa [abs_neg])
  have h1 := le_phi hv' x
  rw [hvx'] at h1
  have h2 := le_phi hv (x + r • e s)
  rw [map_add, map_smul, ev_e, hvs, hvx, smul_eq_mul] at h2
  linarith

/-- the kink of `phi` in a direction above the norming chain -/
theorem kink {x : X T} {t s : T} {ε : ℝ} (h : Good x t ε) (hts : t < s) (r : ℝ) :
    phi x + |r| - 2 * ε ≤ phi (x + r • e s) := by
  rcases le_total 0 r with hr | hr
  · have := kink_aux h hts r 1 (by simp)
    rw [abs_of_nonneg hr]; linarith
  · have := kink_aux h hts r (-1) (by simp)
    rw [abs_of_nonpos hr]; linarith

theorem exists_good_fin (F : Finset T) (c : T → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Wt T, Ch w ∧ (∀ i, w.1 i ≠ 0 → i ∈ F) ∧
      phi (∑ i ∈ F, c i • e i) ≤ ev w (∑ i ∈ F, c i • e i) + ε := by
  haveI : Nonempty {w : Wt T // Ch w} := ⟨⟨zeroWt, ch_zero⟩⟩
  obtain ⟨⟨v, hv⟩, h⟩ := exists_lt_of_lt_ciSup
    (show phi (∑ i ∈ F, c i • e i) - ε < ⨆ w : {w : Wt T // Ch w}, ev w.1 (∑ i ∈ F, c i • e i) from
      sub_lt_self _ hε)
  have hmem : ∀ i, (cut (F : Set T) v).1 i ≠ 0 → i ∈ F := by
    intro i hi
    by_contra h
    exact hi (cut_apply_notMem (by simpa using h))
  refine ⟨cut F v, fun i j hi hj => ?_, hmem, ?_⟩
  · rw [cut_apply_mem (by simpa using hmem i hi)] at hi
    rw [cut_apply_mem (by simpa using hmem j hj)] at hj
    exact hv i j hi hj
  · have : ev (cut (F : Set T) v) (∑ i ∈ F, c i • e i) = ev v (∑ i ∈ F, c i • e i) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_smul, map_smul, ev_e, ev_e, cut_apply_mem (by simpa using hi)]
    rw [this]
    simp only at h
    linarith

/-- the strategy: one move -/
theorem exists_move {U : Set (X T)} (hU : IsOpen U) (hd : Dense U) {x : X T} {r : ℝ} {t t' : T}
    (hr : 0 < r) (hg : Good x t (r / 16)) (htt : t < t') :
    ∃ (x' : X T) (r' : ℝ) (t'' : T), 0 < r' ∧ r' ≤ r / 2 ∧ Good x' t'' (r' / 16) ∧ t' ≤ t'' ∧
      Metric.closedBall x' r' ⊆ Metric.closedBall x r ∩ U := by
  classical
  set x1 : X T := x + (r / 2) • e t' with hx1
  have hV : (Metric.ball x1 (r / 8) ∩ U).Nonempty :=
    hd.inter_open_nonempty _ Metric.isOpen_ball ⟨x1, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨x2, ⟨hx2, hx2U⟩, F, c, hFc⟩ :=
    dense_fin.inter_open_nonempty _ (Metric.isOpen_ball.inter hU) hV
  rw [Metric.mem_ball, dist_eq_norm] at hx2
  have hx1x : ‖x1 - x‖ ≤ r / 2 := by
    rw [hx1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_e_le t')
  have hx2x : x2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖x2 - x‖ = ‖(x2 - x1) + (x1 - x)‖ := by congr 1; abel
      _ ≤ ‖x2 - x1‖ + ‖x1 - x‖ := norm_add_le _ _
      _ < r := by linarith
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((Metric.isOpen_ball.inter hU).mem_nhds ⟨hx2x, hx2U⟩)
  have hr' : 0 < min δ (r / 2) := lt_min hδ (by positivity)
  obtain ⟨w, hw, hwF, hwx⟩ := exists_good_fin F c (ε := min δ (r / 2) / 16) (by positivity)
  rw [hFc] at hwx
  have hr'' : min δ (r / 2) ≤ r / 2 := min_le_right _ _
  have hwt : w.1 t' ≠ 0 := by
    intro h0
    have h1 : ev w x1 = ev w x := by
      rw [hx1, map_add, map_smul, ev_e, h0, smul_zero, add_zero]
    have h2 := ev_le_add w x2 x1
    have h3 := le_phi hw x
    have h4 := phi_lip x1 x2
    rw [norm_sub_rev] at h4
    have h5 := kink hg htt (r / 2)
    rw [← hx1, abs_of_pos (by positivity)] at h5
    linarith
  obtain ⟨m, hm⟩ := (F.filter (w.1 · ≠ 0)).exists_maximal ⟨t', by simp [hwF t' hwt, hwt]⟩
  have hmax : ∀ i, w.1 i ≠ 0 → i ≤ m := by
    intro i hi
    have hi' : i ∈ F.filter (w.1 · ≠ 0) := by simp [hwF i hi, hi]
    rcases hw i m hi (Finset.mem_filter.1 hm.prop).2 with h | h
    · exact h
    · exact hm.le_of_ge hi' h
  exact ⟨x2, min δ (r / 2), m, hr', hr'', ⟨w, hw, hmax, hwx⟩, hmax t' hwt,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
      (hδU.trans (inter_subset_inter_left _ Metric.ball_subset_closedBall))⟩

/-- `X T` is not weak Asplund when `E` has no winning strategy in the game on `T`. -/
theorem not_wa [hT : Nonempty T]
    (game : ∀ (S : Type) (pos : S → T) (step : S → T → S),
      (∀ s t, pos s < t → t ≤ pos (step s t)) → ∀ s0 : S, ∃ (s : ℕ → S) (u : T), s 0 = s0 ∧
        (∀ n, ∃ t, pos (s n) < t ∧ s (n + 1) = step (s n) t) ∧ ∀ n, pos (s n) < u) :
    ¬ IsWeakAsplund (X T) := by
  intro h
  obtain ⟨G, hG, hGd, hdiff⟩ := h phi phi_cont phi_convex
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hG
  have hUd : ∀ n, Dense (U n) := fun n => hGd.mono (iInter_subset _ n)
  let S := {p : ℕ × X T × ℝ × T // 0 < p.2.2.1 ∧ Good p.2.1 p.2.2.2 (p.2.2.1 / 16)}
  have hstep : ∀ (p : S) (t' : T), ∃ q : S, p.1.2.2.2 < t' → (t' ≤ q.1.2.2.2 ∧ q.1.1 = p.1.1 + 1 ∧
      q.1.2.2.1 ≤ p.1.2.2.1 / 2 ∧ Metric.closedBall q.1.2.1 q.1.2.2.1 ⊆
        Metric.closedBall p.1.2.1 p.1.2.2.1 ∩ U p.1.1) := by
    intro p t'
    by_cases hlt : p.1.2.2.2 < t'
    · obtain ⟨x', r', t'', h1, h2, h3, h4, h5⟩ :=
        exists_move (hUo p.1.1) (hUd p.1.1) p.2.1 p.2.2 hlt
      exact ⟨⟨(p.1.1 + 1, x', r', t''), h1, h3⟩, fun _ => ⟨h4, rfl, h2, h5⟩⟩
    · exact ⟨p, fun h => absurd h hlt⟩
  choose step hstep using hstep
  obtain ⟨t0⟩ := hT
  have hg0 : Good (0 : X T) t0 (1 / 16) :=
    ⟨zeroWt, ch_zero, fun i h => absurd rfl h, phi_le fun w _ => by simp⟩
  obtain ⟨s, u, hs0, hs, hu⟩ := game S (fun p => p.1.2.2.2) step (fun p t h => (hstep p t h).1)
    ⟨(0, 0, 1, t0), one_pos, hg0⟩
  let x : ℕ → X T := fun n => (s n).1.2.1
  let r : ℕ → ℝ := fun n => (s n).1.2.2.1
  have hr0 : ∀ n, 0 < r n := fun n => (s n).2.1
  have hidx : ∀ n, (s n).1.1 = n := by
    intro n
    induction n with
    | zero => rw [hs0]
    | succ n ih =>
      obtain ⟨t, ht, hst⟩ := hs n
      rw [hst, (hstep _ _ ht).2.1, ih]
  have hnest : ∀ n, Metric.closedBall (x (n + 1)) (r (n + 1)) ⊆ Metric.closedBall (x n) (r n) ∩ U n := by
    intro n
    obtain ⟨t, ht, hst⟩ := hs n
    have h1 := (hstep _ _ ht).2.2.2
    rw [← hst, hidx n] at h1
    exact h1
  have hr : ∀ n, r n ≤ 1 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [r, hs0]
    | succ n ih =>
      obtain ⟨t, ht, hst⟩ := hs n
      have h1 := (hstep _ _ ht).2.2.1
      rw [← hst] at h1
      calc r (n + 1) ≤ r n / 2 := h1
        _ ≤ 1 * (1 / 2) ^ (n + 1) := by rw [pow_succ]; linarith
  have hanti : Antitone fun n => Metric.closedBall (x n) (r n) :=
    antitone_nat_of_succ_le fun n => (hnest n).trans inter_subset_left
  have hself : ∀ n, x n ∈ Metric.closedBall (x n) (r n) := fun n =>
    Metric.mem_closedBall_self (hr0 n).le
  have hcau : CauchySeq x := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => ?_
    have h1 : x (n + 1) ∈ Metric.closedBall (x n) (r n) := (hnest n (hself (n + 1))).1
    rw [Metric.mem_closedBall, dist_comm] at h1
    exact h1.trans (hr n)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have hmem : ∀ n, y ∈ Metric.closedBall (x n) (r n) := fun n =>
    Metric.isClosed_closedBall.mem_of_tendsto hy
      (Filter.eventually_atTop.2 ⟨n, fun m hm => hanti hm (hself m)⟩)
  have hyG : y ∈ ⋂ n, U n := mem_iInter.2 fun n => (hnest n (hmem (n + 1))).2
  have hrlim : Filter.Tendsto r Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => (hr0 n).le) hr ?_
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
  have hkink : ∀ ρ : ℝ, phi y + |ρ| ≤ phi (y + ρ • e u) := by
    intro ρ
    have h1 : ∀ n, phi (x n) + |ρ| - 2 * (r n / 16) ≤ phi (x n + ρ • e u) := fun n =>
      kink (s n).2.2 (hu n) ρ
    have h2 : Filter.Tendsto (fun n => phi (x n) + |ρ| - 2 * (r n / 16)) Filter.atTop
        (nhds (phi y + |ρ| - 2 * (0 / 16))) :=
      (((phi_cont.tendsto y).comp hy).add_const _).sub ((hrlim.div_const 16).const_mul 2)
    have h3 : Filter.Tendsto (fun n => phi (x n + ρ • e u)) Filter.atTop
        (nhds (phi (y + ρ • e u))) :=
      (phi_cont.tendsto _).comp (hy.add_const _)
    have h4 := le_of_tendsto_of_tendsto' h2 h3 h1
    linarith
  obtain ⟨L, hL⟩ := hdiff y hyG
  have hd : HasDerivAt (fun ρ : ℝ => phi (y + ρ • e u)) (L (e u)) 0 := hL (e u)
  have h1 : L (e u) - 1 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun ρ : ℝ => phi (y + ρ • e u) - ρ)
      (Filter.Eventually.of_forall fun ρ => ?_) (hd.sub (hasDerivAt_id 0))
    have h2 := hkink ρ
    have h3 := le_abs_self ρ
    simp only [zero_smul, add_zero, sub_zero]
    linarith
  have h2 : L (e u) + 1 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun ρ : ℝ => phi (y + ρ • e u) + ρ)
      (Filter.Eventually.of_forall fun ρ => ?_) (hd.add (hasDerivAt_id 0))
    have h2 := hkink ρ
    have h3 := neg_abs_le ρ
    simp only [zero_smul, add_zero]
    linarith
  linarith

end Space

end WLD

end

theorem OMA.solution : type_of% @OMA.S_mo_66398.main := by
  obtain ⟨T, _, _, hch, hgame⟩ := WLD.exists_tree
  exact ⟨WLD.X T, inferInstance, inferInstance, inferInstance,
    WLD.wld (WLD.countable_of_width hch), WLD.noC0, WLD.not_wa hgame⟩
