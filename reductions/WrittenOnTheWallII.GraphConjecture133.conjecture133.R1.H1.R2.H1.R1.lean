import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2

-- Reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H1.R1 of step WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H1
-- Credit: @para1lel

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H1_R1

/-!
# A dense family of pentagons at every center

The center partition and the proposed charge for independent neighborhoods
are due to @yy5652-hash (desk notes on this step, 2026-11-30). We show that
the excess must persist on a vertex-minimal second-layer set. Its crossing
edges have a strict minimum degree bound, form matchings between parent
classes and give induced pentagons through the fixed center.

For a center of degree d, write q = path(G) − 4. In the parent tree,
charge each vertex for its children and charge each non-root vertex once
more for its parent or an adjacent sibling. All other neighbors give
crossing edges. Thus a counterexample forces more than q n + 2 crossing
darts. On the second layer, keep a smallest set S with more than
q (|S| + d + 1) + 2 crossing darts. Deleting one vertex then shows that
every crossing degree exceeds q/2. Between any two parent classes the edges
form a matching, which forces d ≥ q + 2.

H1 counts all induced edges on S in the triangle-free case. H2 excludes
the same-parent edges in graphs with triangles. Both cases remain open.
-/

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2fd55a7b46a438a72c87b28f4394e2492e0c3e1c/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.lean#L78-L93 (via LTS Wiki)
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1

omit [Fintype V] [DecidableEq V] in
lemma square_free
    (h : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    ∀ ⦃u v a b⦄, u ≠ v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b :=
  fun u v a b huv hua hva hub hvb => by
    by_contra hab
    exact h ⟨u,a,v,b,hua.ne,huv,hub.ne,hva.ne.symm,hab,hvb.ne,hua,hva.symm,hvb,hub.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma parents (z : V) (hz : ∀ v, G.edist z v ≤ 2) :
    ∃ p : V → V, p z = z ∧ (∀ v, v ≠ z → G.Adj v (p v)) ∧
      (∀ v, G.Adj z v → p v = z) ∧ (∀ v, p v ≠ z → G.Adj z (p v) ∧ ¬ G.Adj z v) := by
  have h (v : V) : ∃ a : V, (v = z → a = z) ∧ (v ≠ z → G.Adj v a) ∧
      (G.Adj z v → a = z) ∧ (a ≠ z → G.Adj z a ∧ ¬ G.Adj z v) := by
    by_cases hv : v = z
    · exact ⟨z, fun _ => rfl, fun h' => (h' hv).elim, fun _ => rfl, fun h' => (h' rfl).elim⟩
    by_cases ha : G.Adj z v
    · exact ⟨z, fun _ => rfl, fun _ => ha.symm, fun _ => rfl, fun h' => (h' rfl).elim⟩
    obtain ⟨a, a'⟩ := Set.nonempty_iff_ne_empty.mpr (show G.commonNeighbors z v ≠ ∅ from
      fun e => (hz v).not_gt (two_lt_edist_iff.mpr ⟨Ne.symm hv, ha, e⟩))
    obtain ⟨hza, hva⟩ := (G.mem_commonNeighbors).mp a'
    exact ⟨a, fun h' => (hv h').elim, fun _ => hva, fun h' => (ha h').elim, fun _ => ⟨hza,ha⟩⟩
  choose p hp using h
  exact ⟨p, (hp z).1 rfl, fun v => (hp v).2.1, fun v => (hp v).2.2.1, fun v => (hp v).2.2.2⟩

lemma local_charge (z : V) (p : V → V)
    (uniq : ∀ ⦃u v a b⦄, u ≠ v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b)
    (pz : p z = z) (pa : ∀ v, v ≠ z → G.Adj v (p v))
    (pn : ∀ v, G.Adj z v → p v = z)
    (pd : ∀ v, p v ≠ z → G.Adj z (p v) ∧ ¬ G.Adj z v) (x : V) :
    indepNeighborsCard G x ≤ (if x = z then 0 else 1) +
      (univ.filter fun y => y ≠ z ∧ p y = x).card +
      (univ.filter fun y => p x ≠ z ∧ p y ≠ z ∧ p x ≠ p y ∧ G.Adj x y).card := by
  obtain ⟨S, ha, hi, hs⟩ := exists_indepNeighbors G x
  let B := univ.filter fun y => y ≠ z ∧ p y = x
  let C := univ.filter fun y => p x ≠ z ∧ p y ≠ z ∧ p x ≠ p y ∧ G.Adj x y
  let A := S \ (B ∪ C)
  have hA : A.card ≤ if x = z then 0 else 1 := by
    have key : ∀ y ∈ A, x ≠ z ∧ y ∈ S ∧ (y = p x ∨ G.Adj (p x) y) := by
      intro y hy
      obtain ⟨hys, hnot⟩ := mem_sdiff.mp hy
      have hxy := ha y hys
      have hx : x ≠ z := by
        rintro rfl
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxy.ne.symm, pn _ hxy⟩))
      refine ⟨hx, hys, ?_⟩
      by_cases hz : y = z
      · exact Or.inl (hz.trans (pn _ (hz ▸ hxy.symm)).symm)
      have hyx := pa y hz
      by_cases hx' : p x = z
      · have hzx : G.Adj z x := hx' ▸ (pa x hx).symm
        by_cases hy' : p y = z
        · exact Or.inr (by rw [hx', ← hy']; exact hyx.symm)
        have eq := uniq (Ne.symm hz) (pd _ hy').1 hyx hzx hxy.symm
        exact (hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hz, eq⟩))).elim
      by_cases hy' : p y = z
      · have hzy : G.Adj z y := hy' ▸ hyx.symm
        exact Or.inl (uniq hx.symm hzy hxy (pd _ hx').1 (pa x hx))
      by_cases e : p x = p y
      · exact Or.inr (e.symm ▸ hyx.symm)
      exact (hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx',hy',e,hxy⟩))).elim
    split
    · exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun y h => (key y h).1 ‹x = z›) |>.le
    refine card_le_one.mpr fun y hy w hw => ?_
    obtain ⟨hx, a, ay⟩ := key y hy
    obtain ⟨_, b, aw⟩ := key w hw
    have hxp := (pa x hx).ne
    rcases ay with rfl | ay <;> rcases aw with rfl | aw
    · rfl
    · exact (hi a b aw.ne aw).elim
    · exact (hi b a ay.ne ay).elim
    · exact uniq hxp (ha _ a) ay (ha _ b) aw
  have hsub : S ⊆ A ∪ B ∪ C := by
    intro y hy
    simp only [A, mem_union, mem_sdiff]
    tauto
  rw [← hs]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right hA _)) _))

lemma global_charge (z : V) (p : V → V)
    (uniq : ∀ ⦃u v a b⦄, u ≠ v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b)
    (pz : p z = z) (pa : ∀ v, v ≠ z → G.Adj v (p v))
    (pn : ∀ v, G.Adj z v → p v = z)
    (pd : ∀ v, p v ≠ z → G.Adj z (p v) ∧ ¬ G.Adj z v) :
    let D := univ.filter fun x => p x ≠ z
    (∑ x, indepNeighborsCard G x) + 2 ≤ 2 * Fintype.card V +
      ∑ x ∈ D, (D.filter fun y => p x ≠ p y ∧ G.Adj x y).card := by
  intro D
  have h := sum_le_sum (s := univ) fun x _ => local_charge z p uniq pz pa pn pd x
  have first : (∑ x : V, if x = z then (0 : ℕ) else 1) + 1 = Fintype.card V := by
    rw [← add_sum_erase _ _ (mem_univ z)]
    simp [sum_ite_of_false]
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨z⟩)
    omega
  have second : (∑ x, (univ.filter fun y => y ≠ z ∧ p y = x).card) + 1 = Fintype.card V := by
    rw [← first]
    congr 1
    calc
      _ = ∑ x : V, ∑ y, if y ≠ z ∧ p y = x then (1 : ℕ) else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y = z <;> simp [hy]
  have third :
      (∑ x : V, (univ.filter fun y => p x ≠ z ∧ p y ≠ z ∧ p x ≠ p y ∧ G.Adj x y).card)
      = ∑ x ∈ D, (D.filter fun y => p x ≠ p y ∧ G.Adj x y).card := by
    unfold D
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : p x = z <;> simp [hx, filter_filter]
  rw [sum_add_distrib, sum_add_distrib, third] at h
  omega

omit [Fintype V] in
lemma dense_core (D : Finset V) (R : V → V → Prop) [DecidableRel R] (symm : ∀ ⦃x y⦄, R x y → R y x)
    (q b : ℕ) (h : q * D.card + b < ∑ x ∈ D, (D.filter (R x)).card) :
    ∃ S ⊆ D, q * S.card + b < ∑ x ∈ S, (S.filter (R x)).card ∧
      (∀ x ∈ S, q < 2 * (S.filter (R x)).card) ∧
      (∀ U ⊆ D, U.card < S.card → (∑ x ∈ U, (U.filter (R x)).card) ≤ q * U.card + b) := by
  let f := fun T : Finset V => ∑ x ∈ T, (T.filter (R x)).card
  let A := D.powerset.filter fun T => q * T.card + b < f T
  obtain ⟨S, hS, hmin⟩ := A.exists_min_image card
    ⟨D, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨hS, hs⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hS
  have small : ∀ U ⊆ D, U.card < S.card → f U ≤ q * U.card + b := by
    intro U hu hlt
    exact le_of_not_gt fun h' =>
      hlt.not_ge (hmin U (mem_filter.mpr ⟨mem_powerset.mpr hu, h'⟩))
  refine ⟨S, sub, hs, ?_, small⟩
  intro x hx
  let T := S.erase x
  have subT : T ⊆ S := erase_subset x S
  have cnt : T.card + 1 = S.card := card_erase_add_one hx
  have hT := small T (subT.trans sub) (by omega)
  have diff : ∑ y ∈ T, (S.filter (R y)).card = f T + (T.filter (R x)).card := by
    calc
      _ = ∑ y ∈ T, ((T.filter (R y)).card + if R x y then 1 else 0) := by
        refine sum_congr rfl fun y _ => ?_
        calc
          _ = ∑ a ∈ S, if R y a then (1 : ℕ) else 0 := by simp
          _ = _ := by
            rw [← sum_erase_add _ _ hx]
            by_cases e : R y x
            · simp [T, e, symm e]
            · simp [T, e, show ¬ R x y from fun g => e (symm g)]
      _ = _ := by simp [f, sum_add_distrib]
  have le : (T.filter (R x)).card ≤ (S.filter (R x)).card :=
    card_le_card (filter_subset_filter _ subT)
  change q * S.card + b < ∑ y ∈ S, (S.filter (R y)).card at hs
  rw [← sum_erase_add _ _ hx] at hs
  rw [← cnt, Nat.mul_add, Nat.mul_one] at hs
  unfold T at *
  omega

set_option maxHeartbeats 800000 in
lemma center_core
    (uniq : ∀ ⦃u v a b⦄, u ≠ v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b)
    (hp : 6 ≤ SimpleGraph.path G)
    (bad : (SimpleGraph.path G - 2) * Fintype.card V < ∑ x, indepNeighborsCard G x) :
    ∀ z : V, (∀ x, G.edist z x ≤ 2) →
      ∃ (p : V → V) (S : Finset V),
        let R := if G.CliqueFree 3 then G.Adj else fun x y => p x ≠ p y ∧ G.Adj x y
        let q := SimpleGraph.path G - 4
        let d := (univ.filter (G.Adj z)).card
        q + 2 ≤ d ∧
        (∀ x ∈ S, x ≠ z ∧ ¬G.Adj z x ∧ G.Adj z (p x) ∧ G.Adj x (p x)) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, G.Adj x y → G.Adj x w → p y = p w → y = w) ∧
        (∀ x ∈ S, ∀ y ∈ S, R x y →
          p x ≠ p y ∧ G.Adj x y ∧ ¬G.Adj (p x) y ∧ ¬G.Adj (p y) x ∧ ¬G.Adj (p x) (p y)) ∧
        q * S.card + (q * (d + 1) + 2) < (∑ x ∈ S, (S.filter (R x)).card) ∧
        (∀ x ∈ S, q < 2 * (S.filter (R x)).card) ∧
        (∀ U ⊆ S, U.card < S.card →
          (∑ x ∈ U, (U.filter (R x)).card) ≤ q * U.card + (q * (d + 1) + 2)) := by
  intro z hz
  obtain ⟨p,pz,pa,pn,pd⟩ := parents z hz
  let D := univ.filter fun x => p x ≠ z
  let N := univ.filter (G.Adj z)
  let q := SimpleGraph.path G - 4
  let R := if G.CliqueFree 3 then G.Adj else fun x y => p x ≠ p y ∧ G.Adj x y
  have rs : ∀ ⦃x y⦄, R x y → R y x := by
    intro x y
    unfold R
    split
    · exact Adj.symm
    · exact fun e => ⟨e.1.symm, e.2.symm⟩
  have prop {x : V} (h : x ∈ D) : x ≠ z ∧ ¬ G.Adj z x ∧ G.Adj z (p x) ∧ G.Adj x (p x) := by
    have a := (mem_filter.mp h).2
    have b : x ≠ z := fun e => a (e ▸ pz)
    exact ⟨b, (pd x a).2, (pd x a).1, pa x b⟩
  have edge {x y} (hx : x ∈ D) (hy : y ∈ D) : R x y ↔ p x ≠ p y ∧ G.Adj x y := by
    unfold R
    split
    · rename_i ht
      refine ⟨fun h => ⟨fun e => ?_, h⟩, And.right⟩
      exact (G.isIndepSet_neighborSet_of_triangleFree ht (p x))
        (prop hx).2.2.2.symm (show G.Adj (p x) y from e.symm ▸ (prop hy).2.2.2.symm) h.ne h
    · rfl
  have part : D.card + (N.card + 1) = Fintype.card V := by
    have hh := card_filter_add_card_filter_not (s := univ) (p := fun x => p x = z)
    have eq : (univ.filter fun x => p x = z) = insert z N := by
      ext x
      simp only [N, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro h
        by_cases hx : x = z
        · exact Or.inl hx
        exact Or.inr (h ▸ (pa x hx).symm)
      · exact fun h => h.elim (fun e => e.symm ▸ pz) (pn x)
    rw [eq, card_insert_of_notMem (by simp [N]), card_univ] at hh
    exact (Nat.add_comm _ _).trans hh
  have counts : (∑ x, indepNeighborsCard G x) + 2 ≤
      2 * Fintype.card V + ∑ x ∈ D, (D.filter (R x)).card := by
    have h := global_charge z p uniq pz pa pn pd
    apply h.trans
    refine Nat.add_le_add_left ?_ _
    refine sum_le_sum fun x hx => card_le_card fun y hy => ?_
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, (edge hx hy).mpr h⟩
  have excess : q * D.card + (q * (N.card + 1) + 2) < ∑ x ∈ D, (D.filter (R x)).card := by
    have hq : SimpleGraph.path G - 2 = q + 2 := by unfold q; omega
    rw [hq, Nat.add_mul] at bad
    rw [← Nat.add_assoc, ← Nat.mul_add, part]
    omega
  obtain ⟨S, sub, large, low, small⟩ := dense_core D R rs q _ excess
  have inj {x y w} (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ S)
      (a : G.Adj x y) (b : G.Adj x w) (e : p y = p w) : y = w := by
    have xn := (prop (sub hx)).2.1
    have y' := prop (sub hy)
    have w' := prop (sub hw)
    exact uniq (show x ≠ p y from fun h => xn (h.symm ▸ y'.2.2.1))
      a y'.2.2.2.symm b (e.symm ▸ w'.2.2.2.symm)
  have chord {x y} (hx : x ∈ S) (hy : y ∈ S) (a : R x y) :
      p x ≠ p y ∧ G.Adj x y ∧ ¬G.Adj (p x) y ∧ ¬G.Adj (p y) x ∧ ¬G.Adj (p x) (p y) := by
    have b := prop (sub hx)
    have c := prop (sub hy)
    obtain ⟨e,h⟩ := (edge (sub hx) (sub hy)).mp a
    refine ⟨e,h,fun t => e ?_,fun t => e ?_,fun t => ?_⟩
    · exact uniq (Ne.symm c.1) b.2.2.1 t.symm c.2.2.1 c.2.2.2
    · exact uniq (Ne.symm b.1) b.2.2.1 b.2.2.2 c.2.2.1 t.symm
    · have neq : x ≠ p y := fun he => b.2.1 (he.symm ▸ c.2.2.1)
      exact c.2.1 ((uniq neq h c.2.2.2.symm b.2.2.2 t.symm).symm ▸ b.2.2.1)
  have largeD : q + 2 ≤ N.card := by
    by_contra! h
    have bad' : ∑ x ∈ S, (S.filter (R x)).card ≤ ∑ _x ∈ S, q := by
      refine sum_le_sum fun x hx => ?_
      have hpx : p x ∈ N := mem_filter.mpr ⟨mem_univ _, (prop (sub hx)).2.2.1⟩
      have hcard := card_erase_add_one hpx
      refine (card_le_card_of_injOn p ?_ ?_).trans (show (N.erase (p x)).card ≤ q by omega)
      · intro y hy
        obtain ⟨hy,a⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨(chord hx hy a).1.symm, mem_filter.mpr ⟨mem_univ _, (prop (sub hy)).2.2.1⟩⟩
      · intro y hy w hw he
        obtain ⟨hy,a⟩ := mem_filter.mp hy
        obtain ⟨hw,b⟩ := mem_filter.mp hw
        exact inj hx hy hw (chord hx hy a).2.1 (chord hx hw b).2.1 he
    rw [sum_const, smul_eq_mul, Nat.mul_comm] at bad'
    omega
  exact ⟨p,S,largeD, fun x hx => prop (sub hx),
    fun x hx y hy w hw => inj hx hy hw, fun x hx y hy => chord hx hy, large, low,
    fun U hu => small U (hu.trans sub)⟩

/-- Triangle-free graphs. The counted edges are all edges of the induced second-layer core. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V), G.Connected →
    (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 2 →
    6 ≤ SimpleGraph.path G →
    (∃ v : V, SimpleGraph.path G < G.radius.toNat + indepNeighborsCard G v) →
    (SimpleGraph.path G - G.radius.toNat) * Fintype.card V < 2 * Nat.card G.edgeSet →
    G.CliqueFree 3 →
    (∀ z : V, (∀ x, G.edist z x ≤ 2) →
      ∃ (p : V → V) (S : Finset V),
        let R := G.Adj
        let q := SimpleGraph.path G - 4
        let d := (univ.filter (G.Adj z)).card
        q + 2 ≤ d ∧
        (∀ x ∈ S, x ≠ z ∧ ¬G.Adj z x ∧ G.Adj z (p x) ∧ G.Adj x (p x)) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, G.Adj x y → G.Adj x w → p y = p w → y = w) ∧
        (∀ x ∈ S, ∀ y ∈ S, R x y →
          p x ≠ p y ∧ G.Adj x y ∧ ¬G.Adj (p x) y ∧ ¬G.Adj (p y) x ∧ ¬G.Adj (p x) (p y)) ∧
        q * S.card + (q * (d + 1) + 2) < (∑ x ∈ S, (S.filter (R x)).card) ∧
        (∀ x ∈ S, q < 2 * (S.filter (R x)).card) ∧
        (∀ U ⊆ S, U.card < S.card →
          (∑ x ∈ U, (U.filter (R x)).card) ≤ q * U.card + (q * (d + 1) + 2))) →
    (G.radius.toNat : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ)

/-- Graphs with triangles. Count only edges between distinct parent classes. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V), G.Connected →
    (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 2 →
    6 ≤ SimpleGraph.path G →
    (∃ v : V, SimpleGraph.path G < G.radius.toNat + indepNeighborsCard G v) →
    (SimpleGraph.path G - G.radius.toNat) * Fintype.card V < 2 * Nat.card G.edgeSet →
    ¬G.CliqueFree 3 →
    (∀ z : V, (∀ x, G.edist z x ≤ 2) →
      ∃ (p : V → V) (S : Finset V),
        let R := fun x y => p x ≠ p y ∧ G.Adj x y
        let q := SimpleGraph.path G - 4
        let d := (univ.filter (G.Adj z)).card
        q + 2 ≤ d ∧
        (∀ x ∈ S, x ≠ z ∧ ¬G.Adj z x ∧ G.Adj z (p x) ∧ G.Adj x (p x)) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, G.Adj x y → G.Adj x w → p y = p w → y = w) ∧
        (∀ x ∈ S, ∀ y ∈ S, R x y →
          p x ≠ p y ∧ G.Adj x y ∧ ¬G.Adj (p x) y ∧ ¬G.Adj (p y) x ∧ ¬G.Adj (p x) (p y)) ∧
        q * S.card + (q * (d + 1) + 2) < (∑ x ∈ S, (S.filter (R x)).card) ∧
        (∀ x ∈ S, q < 2 * (S.filter (R x)).card) ∧
        (∀ U ⊆ S, U.card < S.card →
          (∑ x ∈ U, (U.filter (R x)).card) ≤ q * U.card + (q * (d + 1) + 2))) →
    (G.radius.toNat : ℝ) + SimpleGraph.l G ≤ (SimpleGraph.path G : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.H1 := by
  intro h1 h2 V _ _ _ G conn sq rad hp hv he
  by_cases hs : (∑ x, indepNeighborsCard G x) ≤ (SimpleGraph.path G - 2) * Fintype.card V
  · have hl : G.l ≤ (↑(SimpleGraph.path G - 2 : ℕ) : ℝ) := by
      unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
      rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
      exact_mod_cast hs
    rw [Nat.cast_sub (by omega)] at hl
    rw [rad]
    norm_num at hl ⊢
    linarith
  have core := center_core (square_free sq) hp (lt_of_not_ge hs)
  by_cases h : G.CliqueFree 3
  · exact h1 G conn sq rad hp hv he h (by simpa only [if_pos h] using core)
  · exact h2 G conn sq rad hp hv he h (by simpa only [if_neg h] using core)

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H1_R1
