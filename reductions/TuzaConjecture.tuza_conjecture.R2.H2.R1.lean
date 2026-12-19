import OMAReductions.R_TuzaConjecture_tuza_conjecture_R2

-- Reduction TuzaConjecture.tuza_conjecture.R2.H2.R1 of step TuzaConjecture.tuza_conjecture.R2.H2
-- Credit: @GTXFerrari

/-
# Minimum covers of tight graphs with two marked nonadjacent vertices

Delete an edge ab of a smallest counterexample. The remaining graph J
satisfies τ = 2ν. For each common neighbor x of a and b, removing the
path axb drops ν by one and τ by two. In particular, some minimum cover
of J contains both edges of that path.

The open question is whether *one* minimum cover meets *all* these paths,
even if it uses just one edge per path. Restoring ab would then create no
uncovered triangle. The two cases distinguish independent common neighbors
from a pair that spans an edge, which forms a K₄ upon restoring ab.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1

open TuzaConjecture

/-- Simultaneous coverage when the common neighborhood is independent. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) (a b : V), a ≠ b → ¬ J.Adj a b →
    triangleCoverNumber J = 2 * trianglePackingNumber J →
    (∀ x, J.Adj a x → J.Adj b x →
      let K := J.deleteEdges {s(a, x), s(b, x)}
      trianglePackingNumber K + 1 = trianglePackingNumber J ∧
      triangleCoverNumber K + 2 = triangleCoverNumber J ∧
      ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
        s(a, x) ∈ C ∧ s(b, x) ∈ C) →
    (∀ x y, J.Adj a x → J.Adj b x → J.Adj a y → J.Adj b y → ¬ J.Adj x y) →
    ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
      ∀ x, J.Adj a x → J.Adj b x → s(a, x) ∈ C ∨ s(b, x) ∈ C

/-- Simultaneous coverage when the common neighborhood contains an edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) (a b : V), a ≠ b → ¬ J.Adj a b →
    triangleCoverNumber J = 2 * trianglePackingNumber J →
    (∀ x, J.Adj a x → J.Adj b x →
      let K := J.deleteEdges {s(a, x), s(b, x)}
      trianglePackingNumber K + 1 = trianglePackingNumber J ∧
      triangleCoverNumber K + 2 = triangleCoverNumber J ∧
      ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
        s(a, x) ∈ C ∧ s(b, x) ∈ C) →
    (∃ x y, J.Adj a x ∧ J.Adj b x ∧ J.Adj a y ∧ J.Adj b y ∧ J.Adj x y) →
    ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
      ∀ x, J.Adj a x → J.Adj b x → s(a, x) ∈ C ∨ s(b, x) ∈ C

variable {V : Type} [Fintype V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.lean#L49-L51 (via LTS Wiki)
lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.lean#L53-L55 (via LTS Wiki)
lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.lean#L57-L62 (via LTS Wiki)
lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.lean#L69-L79 (via LTS Wiki)
omit [Fintype V] in
/-- The whole edge set is a triangle cover, so a minimum cover exists. -/
lemma exists_cover (G : SimpleGraph V) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = triangleCoverNumber G := by
  have hne : {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}.Nonempty := by
    classical
    refine ⟨_, G.edgeSet, ⟨subset_rfl, fun t ht => ?_⟩, rfl⟩
    obtain ⟨a, b, c, hab, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    refine ⟨s(a, b), hab, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  exact Nat.sInf_mem hne

lemma packing_mono {J G : SimpleGraph V} (h : J ≤ G) :
    trianglePackingNumber J ≤ trianglePackingNumber G := by
  obtain ⟨P, hP, he⟩ := exists_packing J
  rw [← he]
  exact packing_le G ⟨fun t ht => (hP.1 t ht).mono h, hP.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.lean#L59-L90 (via LTS Wiki)
/-- Extend a minimum cover and record the added edges as members of the result. -/
lemma cover_extend (G : SimpleGraph V) (D : Set (Sym2 V)) (hD : D ⊆ G.edgeSet) :
    ∃ C, IsTriangleCover G C ∧ D ⊆ C ∧
      C.ncard ≤ triangleCoverNumber (G.deleteEdges D) + D.ncard := by
  obtain ⟨C, hC, he⟩ := exists_cover (G.deleteEdges D)
  refine ⟨C ∪ D, ⟨Set.union_subset (hC.1.trans
    (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le D))) hD, ?_⟩,
    Set.subset_union_right, he ▸ Set.ncard_union_le C D⟩
  intro t ht
  by_cases h : ∃ e ∈ D, ∀ x ∈ e, x ∈ t
  · obtain ⟨e, hd, het⟩ := h
    exact ⟨e, Or.inr hd, het⟩
  have ht' : (G.deleteEdges D).IsNClique 3 t := by
    refine ⟨fun u hu v hv huv => ?_, ht.2⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨ht.1 hu hv huv, fun hmem => h ⟨s(u, v), hmem, fun x hx => ?_⟩⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Finset.mem_coe.1 hu
    · exact Finset.mem_coe.1 hv
  obtain ⟨e, heC, het⟩ := hC.2 t ht'
  exact ⟨e, Or.inl heC, het⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a70c86cbfa1c74c86bcbbc4273642955b19d8cc2/reductions/TuzaConjecture.tuza_conjecture.R1.H2.R1.lean#L117-L176 (via LTS Wiki)
/-- Add a triangle to a maximum packing after deleting its three edges. -/
lemma packing_step {G : SimpleGraph V} {a b x : V} (hab : G.Adj a b)
    (hax : G.Adj a x) (hbx : G.Adj b x) :
    trianglePackingNumber ((G.deleteEdges {s(a, b)}).deleteEdges {s(a, x), s(b, x)}) + 1 ≤
      trianglePackingNumber G := by
  classical
  let T : Finset V := {a, b, x}
  let K := (G.deleteEdges {s(a, b)}).deleteEdges {s(a, x), s(b, x)}
  have hle : K ≤ G := (SimpleGraph.deleteEdges_le _).trans (SimpleGraph.deleteEdges_le _)
  have hT : G.IsNClique 3 T := SimpleGraph.is3Clique_iff.mpr ⟨a, b, x, hab, hax, hbx, rfl⟩
  have hind : ∀ u ∈ T, ∀ v ∈ T, ¬ K.Adj u v := by
    intro u hu v hv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp [K, SimpleGraph.deleteEdges_adj]
  obtain ⟨P, hP, he⟩ := exists_packing K
  have hd : ∀ t ∈ P, ((t : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
    intro t ht
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro u hu v hv
    by_contra huv
    exact hind u hu.2 v hv.2 ((hP.1 t ht).1 hu.1 hv.1 huv)
  have hn : T ∉ P := by
    intro hm
    have h := hd T hm
    rw [Set.inter_self, Set.ncard_coe_finset, hT.card_eq] at h
    omega
  have hpack : IsTrianglePacking G (insert T P) := by
    refine ⟨?_, ?_⟩
    · rintro t (rfl | ht)
      · exact hT
      · exact (hP.1 t ht).mono hle
    · rintro t (rfl | ht) u (rfl | hu) hne
      · exact absurd rfl hne
      · rw [Set.inter_comm]
        exact hd u hu
      · exact hd t ht
      · exact hP.2 t ht u hu hne
  have h := packing_le G hpack
  rw [Set.ncard_insert_of_notMem hn, he] at h
  exact h

/-- A cover meeting all two-edge paths still covers the graph after restoring ab. -/
lemma restore {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    {C : Set (Sym2 V)} (hC : IsTriangleCover (G.deleteEdges {s(a, b)}) C)
    (hpaths : ∀ x, (G.deleteEdges {s(a, b)}).Adj a x →
      (G.deleteEdges {s(a, b)}).Adj b x → s(a, x) ∈ C ∨ s(b, x) ∈ C) :
    IsTriangleCover G C := by
  classical
  refine ⟨hC.1.trans (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)), ?_⟩
  intro t ht
  by_cases h : a ∈ t ∧ b ∈ t
  · have hlt : ({a, b} : Finset V).card < t.card := by
      rw [ht.card_eq, Finset.card_pair hab.ne]
      decide
    obtain ⟨x, hxt, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have ha : (G.deleteEdges {s(a, b)}).Adj a x := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨ht.1 h.1 hxt (Ne.symm hx.1), by simp [hx.2, hab.ne]⟩
    have hb : (G.deleteEdges {s(a, b)}).Adj b x := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨ht.1 h.2 hxt (Ne.symm hx.2), by simp [hx.1, hab.ne.symm]⟩
    rcases hpaths x ha hb with haC | hbC
    · refine ⟨_, haC, fun y hy => ?_⟩
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact h.1
      · exact hxt
    · refine ⟨_, hbC, fun y hy => ?_⟩
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact h.2
      · exact hxt
  · apply hC.2
    refine ⟨fun u hu v hv huv => ?_, ht.2⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨ht.1 hu hv huv, fun he => h ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩

lemma bound (h₁ : H1) (h₂ : H2) (G : SimpleGraph V) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  classical
  have wf : WellFounded (fun A B : SimpleGraph V => A < B) := wellFounded_lt
  induction G using wf.induction with
  | h G ih =>
    by_cases hfree : G.CliqueFree 3
    · rw [triangleCoverNumber_eq_zero G hfree]
      exact Nat.zero_le _
    obtain ⟨t, ht⟩ := not_forall_not.mp hfree
    obtain ⟨a, b, _, hab, _, _, _⟩ := SimpleGraph.is3Clique_iff.mp ht
    let J := G.deleteEdges {s(a, b)}
    have hle : J ≤ G := SimpleGraph.deleteEdges_le _
    have hn : ¬ J.Adj a b := by simp [J, SimpleGraph.deleteEdges_adj]
    have hlt : J < G := lt_of_le_of_ne hle (fun he => hn (he.symm ▸ hab))
    have hj := ih J hlt
    have hp := packing_mono hle
    obtain ⟨D, hD, _, hd⟩ := cover_extend G {s(a, b)} (Set.singleton_subset_iff.mpr hab)
    rw [Set.ncard_singleton] at hd
    have hmin : triangleCoverNumber G ≤ D.ncard := Nat.sInf_le ⟨D, hD, rfl⟩
    change D.ncard ≤ triangleCoverNumber J + 1 at hd
    by_contra hbad
    have htight : triangleCoverNumber J = 2 * trianglePackingNumber J := by omega
    have hsame : trianglePackingNumber J = trianglePackingNumber G := by omega
    have hlocal : ∀ x, J.Adj a x → J.Adj b x →
        let K := J.deleteEdges {s(a, x), s(b, x)}
        trianglePackingNumber K + 1 = trianglePackingNumber J ∧
        triangleCoverNumber K + 2 = triangleCoverNumber J ∧
        ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
          s(a, x) ∈ C ∧ s(b, x) ∈ C := by
      intro x ha hb
      let F : Set (Sym2 V) := {s(a, x), s(b, x)}
      let K := J.deleteEdges F
      have hk : K ≤ J := SimpleGraph.deleteEdges_le _
      have hkbound := ih K (lt_of_le_of_lt hk hlt)
      have hkpack : trianglePackingNumber K + 1 ≤ trianglePackingNumber G :=
        packing_step hab (hle ha) (hle hb)
      have hF : F ⊆ J.edgeSet := by
        rintro e (rfl | h)
        · exact ha
        · rw [Set.mem_singleton_iff.mp h]
          exact hb
      obtain ⟨C, hC, hFC, hc⟩ := cover_extend J F hF
      have hsize : F.ncard ≤ 2 := by
        have h := Set.ncard_insert_le s(a, x) ({s(b, x)} : Set (Sym2 V))
        rw [Set.ncard_singleton] at h
        exact h
      have hminJ : triangleCoverNumber J ≤ C.ncard := Nat.sInf_le ⟨C, hC, rfl⟩
      change C.ncard ≤ triangleCoverNumber K + F.ncard at hc
      have hstep : trianglePackingNumber K + 1 = trianglePackingNumber J := by omega
      have hdrop : triangleCoverNumber K + 2 = triangleCoverNumber J := by omega
      exact ⟨hstep, hdrop, C, hC, by omega, hFC (Set.mem_insert _ _),
        hFC (Set.mem_insert_of_mem _ rfl)⟩
    have hcov : ∃ C, IsTriangleCover J C ∧ C.ncard = triangleCoverNumber J ∧
        ∀ x, J.Adj a x → J.Adj b x → s(a, x) ∈ C ∨ s(b, x) ∈ C := by
      by_cases he : ∃ x y, J.Adj a x ∧ J.Adj b x ∧ J.Adj a y ∧ J.Adj b y ∧ J.Adj x y
      · exact h₂ V J a b hab.ne hn htight hlocal he
      · exact h₁ V J a b hab.ne hn htight hlocal
          (fun x y hax hbx hay hby hxy => he ⟨x, y, hax, hbx, hay, hby, hxy⟩)
    obtain ⟨C, hC, he, hpaths⟩ := hcov
    have hfinal : triangleCoverNumber G ≤ C.ncard :=
      Nat.sInf_le ⟨C, restore hab hC hpaths, rfl⟩
    omega

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R2.H2 := by
  intro h₁ h₂ V _ G _
  exact bound h₁ h₂ G

end OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1
