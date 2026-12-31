import FormalConjectures.ErdosProblems.«619»
import Mathlib.Combinatorics.SimpleGraph.Hasse

-- Credit: @Genbox

open Finset SimpleGraph

namespace OMA619

variable {V : Type*} [Fintype V]

private def d (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : ℕ :=
  ∑ x ∈ U, if G.Adj v x then 1 else 0

omit [Fintype V] in
private lemma comm (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    ∑ i ∈ U, d G W i = ∑ j ∈ W, d G U j := by
  unfold d
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [adj_comm]

private lemma split_d (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) [DecidableEq V]
    (v : V) : d G X v + d G Xᶜ v = d G univ v :=
  sum_add_sum_compl X _

omit [Fintype V] in
private lemma d_pos (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {v w : V}
    (h : w ∈ X) (ha : G.Adj v w) : 0 < d G X v := by
  simp only [d, sum_boole, Nat.cast_id, card_pos]
  exact ⟨w, mem_filter.mpr ⟨h, ha⟩⟩

private lemma darts (R : SimpleGraph V) [DecidableRel R.Adj] : ∑ i, d R univ i = 2 * R.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  change _ = 2 * R.edgeFinset.card
  refine Eq.trans ?_ R.two_mul_card_edgeFinset.symm
  calc
    _ = ∑ ij ∈ (univ : Finset V) ×ˢ univ, if R.Adj ij.1 ij.2 then 1 else 0 := by
      rw [sum_product]; rfl
    _ = _ := by simp

/-- For a set X hitting the open neighborhood of every outside vertex of degree
at most three, charge each outside vertex twice to incident new edges. A crossing
edge is available twice, while an old crossing edge is paid by its endpoint in X. -/
private lemma budget (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : ∀ v, d G univ v ≤ 2) (X : Finset V)
    (hit : ∀ v ∉ X, d H univ v ≤ 3 → ∃ x ∈ X, H.Adj v x) :
    2 * Fintype.card V + ∑ i ∈ X, d H X i ≤ 2 * (H \ G).edgeSet.ncard + 6 * X.card := by
  classical
  let R := H \ G
  have sub (U : Finset V) (i : V) : d H U i ≤ d R U i + d G U i := by
    unfold d
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [R, sdiff_adj]
    split_ifs <;> grind
  have hx : ∑ i ∈ X, (d H X i + d R Xᶜ i + 2 * d G Xᶜ i) ≤ ∑ i ∈ X, (d R univ i + 4) := by
    refine sum_le_sum fun i _ => ?_
    have := sub X i
    have := split_d R X i
    have := split_d G X i
    have := hg i
    omega
  have hy : ∑ _i ∈ Xᶜ, 2 ≤ ∑ i ∈ Xᶜ, (d R univ i + d R X i + 2 * d G X i) := by
    refine sum_le_sum fun i hi => ?_
    have := split_d R X i
    by_cases h : d H univ i ≤ 3
    · obtain ⟨x, hx, hix⟩ := hit i (mem_compl.mp hi) h
      have := d_pos H hx hix
      have := sub X i
      omega
    · have := sub univ i
      have := hg i
      omega
  have he := darts R
  rw [← sum_add_sum_compl X] at he
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hx hy
  rw [comm R Xᶜ X, comm G Xᶜ X] at hy
  have hc := card_add_card_compl X
  change _ ≤ 2 * R.edgeSet.ncard + _
  omega

omit [Fintype V] in
private lemma inside_bound (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq V]
    (T X : Finset V) (ht : T ⊆ X) (hc : ∀ x ∈ X \ T, ∃ y ∈ T, H.Adj x y)
    (hp : T.offDiag.card ≤ ∑ i ∈ X \ T, d H (X \ T) i) :
    T.card * T.card + 2 * X.card ≤ (∑ i ∈ X, d H X i) + 3 * T.card := by
  let U := X \ T
  have hu : U.card ≤ ∑ i ∈ U, d H T i := by
    calc
      _ = ∑ _i ∈ U, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => by
        obtain ⟨y, hy, ha⟩ := hc i hi
        exact d_pos H hy ha
  have e (i : V) : d H X i = d H U i + d H T i := (sum_sdiff ht).symm
  rw [← sum_sdiff ht]
  simp only [e, sum_add_distrib]
  rw [comm H T U]
  have := card_sdiff_add_card_eq_card ht
  rw [offDiag_card] at hp
  unfold U at *
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0c1cd66e7c7d767322e8b050ddf519c1ced23ee/proofs/Erdos619.erdos_619.variants.h_three_lower.lean#L111-L215 (via LTS Wiki)
set_option maxHeartbeats 800000 in
/-- Every diameter-three graph on a nonempty finite vertex set needs at least
n−45 edges outside any given graph of maximum degree at most two. -/
theorem extension_edges [Nonempty V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : ∀ v, (univ.filter (G.Adj v)).card ≤ 2) (hd : H.ediam ≤ 3) :
    Fintype.card V ≤ (H \ G).edgeSet.ncard + 45 := by
  classical
  let B := fun x => insert x (univ.filter (H.Adj x))
  have mc {x y : V} : y ∈ B x ↔ x = y ∨ H.Adj x y := by simp [B, eq_comm]
  have mcs {x y : V} (hy : y ∈ B x) : x ∈ B y :=
    mc.2 ((mc.1 hy).imp Eq.symm SimpleGraph.Adj.symm)
  let ok := fun T : Finset V =>
    (∀ x ∈ T, d H univ x ≤ 3) ∧
    ∀ u ∈ T, ∀ v ∈ T, ∀ a ∈ B u, a ∈ B v → u = v
  let C := univ.filter ok
  obtain ⟨T, ht, hmax⟩ := C.exists_max_image card ⟨∅, by simp [C, ok]⟩
  obtain ⟨hlow, dis⟩ := (mem_filter.mp ht).2
  let X := T.biUnion B
  have sub {x} (hx : x ∈ T) : B x ⊆ X := fun y hy => mem_biUnion.mpr ⟨x, hx, hy⟩
  have tx : T ⊆ X := fun x hx => sub hx (mem_insert_self _ _)
  have hit : ∀ v ∉ X, d H univ v ≤ 3 → ∃ x ∈ X, H.Adj v x := by
    intro v hv hdv
    by_contra! hno
    have avoid : ∀ x ∈ T, ∀ a ∈ B v, a ∉ B x := by
      intro x hx a ha ha'
      rcases mc.mp ha with rfl | h
      · exact hv (sub hx ha')
      · exact hno a (sub hx ha') h
    have add : insert v T ∈ C := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simpa using And.intro hdv hlow
      · intro u hu w hw a ha hb
        rcases mem_insert.mp hu with rfl | hu₀ <;> rcases mem_insert.mp hw with rfl | hw₀
        · rfl
        · exact (avoid w hw₀ a ha hb).elim
        · exact (avoid u hu₀ a hb ha).elim
        · exact dis u hu₀ w hw₀ a ha hb
    have h := hmax _ add
    rw [card_insert_of_notMem (fun h => hv (tx h))] at h
    omega
  have hX : X.card ≤ T.card * 4 := by
    refine card_biUnion_le_card_mul _ _ _ fun i hi => ?_
    have := hlow i hi
    simp only [d, sum_boole, Nat.cast_id] at this
    exact (card_insert_le _ _).trans (Nat.add_le_add_right this 1)
  let U := X \ T
  let A := (U ×ˢ U).filter fun p => H.Adj p.1 p.2
  have hcov : ∀ p ∈ T.offDiag, ∃ q ∈ A, q.1 ∈ B p.1 ∧ q.2 ∈ B p.2 := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hp
    have hvd := ediam_le_iff.1 hd u v
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top fun he => by rw [he] at hvd; exact not_le.2 (ENat.natCast_lt_top 3) hvd
    have hw3 : w.length ≤ 3 := by rw [← hw] at hvd; exact_mod_cast hvd
    have hpad : ∃ a b, a ∈ B u ∧ b ∈ B a ∧ v ∈ B b := by
      cases w with
      | nil => exact ⟨_, _, mc.2 (Or.inl rfl), mc.2 (Or.inl rfl), mc.2 (Or.inl rfl)⟩
      | cons h w => cases w with
        | nil => exact ⟨_, _, mc.2 (Or.inr h), mc.2 (Or.inl rfl), mc.2 (Or.inl rfl)⟩
        | cons ha w => cases w with
          | nil => exact ⟨_, _, mc.2 (Or.inr h), mc.2 (Or.inr ha), mc.2 (Or.inl rfl)⟩
          | cons hb w => cases w with
            | nil => exact ⟨_, _, mc.2 (Or.inr h), mc.2 (Or.inr ha), mc.2 (Or.inr hb)⟩
            | cons _ _ => simp only [Walk.length_cons] at hw3; omega
    obtain ⟨a, b, ha, hab, hb⟩ := hpad
    have hb' := mcs hb
    have hne : a ≠ b := fun h => huv (dis u hu v hv a ha (h.symm ▸ hb'))
    have he := (mc.mp hab).resolve_left hne
    have haU : a ∈ U := by
      refine mem_sdiff.mpr ⟨sub hu ha, fun h => ?_⟩
      have hua := dis u hu a h a ha (mem_insert_self _ _)
      exact huv (hua.trans (dis a h v hv b hab hb'))
    have hbU : b ∈ U := by
      refine mem_sdiff.mpr ⟨sub hv hb', fun h => ?_⟩
      have hbv := dis b h v hv b (mem_insert_self _ _) hb'
      exact huv ((dis u hu b h a ha (mcs hab)).trans hbv)
    exact ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨haU,hbU⟩, he⟩, ha, hb'⟩
  have hp : T.offDiag.card ≤ ∑ i ∈ U, d H U i := by
    choose! f hf hm using hcov
    have hc : A.card = ∑ i ∈ U, d H U i := by
      calc
        _ = ∑ p ∈ U ×ˢ U, if H.Adj p.1 p.2 then 1 else 0 := by simp [A]
        _ = _ := by rw [sum_product]; rfl
    rw [← hc]
    refine card_le_card_of_injOn f hf ?_
    intro p h q k e
    have a := hm p h
    rw [e] at a
    have b := hm q k
    obtain ⟨hp, hp', _⟩ := mem_offDiag.mp h
    obtain ⟨hq, hq', _⟩ := mem_offDiag.mp k
    exact Prod.ext (dis _ hp _ hq _ a.1 b.1) (dis _ hp' _ hq' _ a.2 b.2)
  have hc : ∀ x ∈ U, ∃ y ∈ T, H.Adj x y := by
    intro x hx
    obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨y, hy, h⟩ := mem_biUnion.mp hx
    exact ⟨y, hy, (mc.mp (mcs h)).resolve_left fun e => hnot (e.symm ▸ hy)⟩
  have h1 := inside_bound H T X tx hc hp
  have h2 := budget G H (fun v => by simpa [d] using hg v) X hit
  have hh : 19 * T.card ≤ T.card * T.card + 90 := by
    rcases le_or_gt T.card 9 with h | h
    · nlinarith
    · have : 10 ≤ T.card := h
      nlinarith
  omega

end OMA619

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0c1cd66e7c7d767322e8b050ddf519c1ced23ee/proofs/Erdos619.erdos_619.variants.h_three_lower.lean#L219-L246 (via LTS Wiki)
theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.h_three_lower := by
  refine ⟨45, by norm_num, fun n hn => ?_⟩
  let P : SimpleGraph (Fin n) := ⟨fun x y => x.1 % 2 ≠ y.1 % 2, ⟨fun _ _ h => h.symm⟩, ⟨fun _ h => h rfl⟩⟩
  have hle : pathGraph n ≤ P := fun x y h => by change x.1 % 2 ≠ y.1 % 2; rcases pathGraph_adj.1 h with h | h <;> omega
  have htf : P.CliqueFree 3 := fun _ hT => by
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.1 hT
    change x.1 % 2 ≠ y.1 % 2 at hxy; change x.1 % 2 ≠ z.1 % 2 at hxz; change y.1 % 2 ≠ z.1 % 2 at hyz; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨Fin (k + 1), inferInstance, pathGraph (k + 1), Fintype.card_fin _, pathGraph_connected k, htf.anti hle, ?_⟩
  by_cases hsmall : k + 1 ≤ 45
  · have : ((k + 1 : ℕ) : ℝ) ≤ 45 := by exact_mod_cast hsmall
    linarith [Nat.cast_nonneg (α := ℝ) (Erdos619.minNewEdges 3 (pathGraph (k + 1)))]
  · have hdiam : P.ediam ≤ 3 := ediam_le_of_edist_le fun x y => by
      by_cases hxy : x.1 % 2 = y.1 % 2
      · obtain ⟨z, hxz⟩ : ∃ z : Fin (k + 1), x.1 % 2 ≠ z.1 % 2 :=
          if hx : x.1 % 2 = 0 then ⟨⟨1, by omega⟩, by change x.1 % 2 ≠ 1; omega⟩ else ⟨⟨0, by omega⟩, hx⟩
        have hzy : z.1 % 2 ≠ y.1 % 2 := fun he => hxz (hxy.trans he.symm)
        calc P.edist x y ≤ P.edist x z + P.edist z y := P.edist_triangle
          _ ≤ 3 := by rw [edist_eq_one_iff_adj.2 hxz, edist_eq_one_iff_adj.2 hzy]; decide
      · rw [edist_eq_one_iff_adj.2 hxy]; decide
    have hne : {m : ℕ | ∃ H : SimpleGraph (Fin (k + 1)), pathGraph (k + 1) ≤ H ∧ H.CliqueFree 3 ∧
        H.ediam ≤ 3 ∧ (H \ pathGraph (k + 1)).edgeSet.ncard = m}.Nonempty := ⟨_, P, hle, htf, hdiam, rfl⟩
    obtain ⟨H, _, _, hd, hEq⟩ := Nat.sInf_mem hne
    classical
    have h := OMA619.extension_edges (pathGraph (k + 1)) H (fun v => by
      refine (card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn).trans
        (show ({v.val - 1, v.val + 1} : Finset ℕ).card ≤ 2 from
          (card_insert_le _ _).trans (by simp))
      intro w hw
      have hw' := pathGraph_adj.mp (mem_filter.mp hw).2
      simp only [mem_coe, mem_insert, mem_singleton]
      omega) hd
    rw [Fintype.card_fin] at h
    change (H \ pathGraph (k + 1)).edgeSet.ncard = Erdos619.minNewEdges 3 (pathGraph (k + 1)) at hEq
    rw [hEq] at h
    have : ((k + 1 : ℕ) : ℝ) ≤ (Erdos619.minNewEdges 3 (pathGraph (k + 1)) : ℝ) + 45 := by exact_mod_cast h
    linarith
