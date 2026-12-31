import OMAStatements.S_arxiv_1809_10355

/-!
# Suzuki's Conjecture 2.8, reduction arxiv-1809.10355.R2

Credit: @PythonProgrammer77

This proves the block refinement lemma posed in PR 247784 and further reduces the
rainbow problem. The proof of the quota calculation below is adapted from that PR
by survexman, which credits LDJAI for the splitting idea in desk note 937465.

H1 has exactly 2n−1 classes, all full. In H2 more classes are prescribed, but no
pair can be merged and no singleton is present. For *each* prescribed edge, a
partition already exists in which only this edge is exempt from the restrictions.
Here exemption leaves the edge in the graph and in exactly one tree.
-/

namespace OMA.R_arxiv_1809_10355_R2

open Classical in
/-- An edge partition into full colour classes admits a rainbow tree decomposition. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), B.card = 2 * n - 1 →
    (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card = n) →
    (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
    ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
      (∀ i, (T i).IsTree) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
      ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

open Classical in
/-- Repair a rainbow decomposition given one-edge relaxations for every prescribed edge. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    let good := fun C : Finset (Finset (Sym2 (Fin (2 * n)))) =>
      ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
        (∀ i, (T i).IsTree) ∧
        (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
        ∀ b ∈ C, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1
    ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), 2 * n - 1 < B.card →
    (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ 2 ≤ b.card ∧ b.card ≤ n) →
    (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → n < b.card + c.card) →
    (∀ b ∈ B, ∀ e ∈ b, good (insert (b.erase e) (B.erase b))) → good B



open Classical in
private lemma pad {α : Type} [DecidableEq α] [Fintype α] (U : Finset α) (n t : ℕ)
    (hu : U.card = t * n) (hn : 0 < n) (good : Finset (Finset α) → Prop)
    (down : ∀ B C, (∀ b ∈ B, ∃ c ∈ C, b ⊆ c) → good C → good B)
    (full : ∀ B : Finset (Finset α), B.card = t →
      (∀ b ∈ B, b ⊆ U ∧ b.card = n) → (↑B : Set (Finset α)).PairwiseDisjoint id → good B)
    (B : Finset (Finset α)) (ht : B.card ≤ t)
    (hv : ∀ b ∈ B, b ⊆ U ∧ b.card ≤ n) (hp : (↑B : Set (Finset α)).PairwiseDisjoint id) :
    good B := by
  -- Among all extensions by at most t blocks maximize the number of covered edges.
  let F : Finset (Finset (Finset α)) := Finset.univ.filter (fun C =>
    C.card ≤ t ∧ (∀ b ∈ C, b ⊆ U ∧ b.card ≤ n) ∧ (↑C : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ b ∈ B, ∃ c ∈ C, b ⊆ c))
  have hB : B ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ht, hv, hp, fun b hb => ⟨b, hb, Finset.Subset.refl _⟩⟩
  obtain ⟨C, hC, hm⟩ := F.exists_max_image (fun D => (D.biUnion id).card) ⟨B,hB⟩
  obtain ⟨htc, hvc, hpc, he⟩ := (Finset.mem_filter.mp hC).2
  apply down B C he
  have hs : C.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := Finset.mem_biUnion.mp hx
    exact (hvc b hb).1 hx
  by_cases hall : (C.biUnion id).card = U.card
  · have hsum : ∑ b ∈ C, b.card = t * n := by
      rw [Finset.card_biUnion hpc] at hall
      exact hall.trans hu
    have hle : ∑ b ∈ C, b.card ≤ ∑ _b ∈ C, n :=
      Finset.sum_le_sum (fun b hb => (hvc b hb).2)
    have hcn : (∑ _b ∈ C, n) ≤ t * n := by
      simpa using Nat.mul_le_mul_right n htc
    have hct : C.card = t := by
      rw [hsum, Finset.sum_const, smul_eq_mul] at hle
      exact le_antisymm htc (le_of_mul_le_mul_right hle hn)
    refine full C hct (fun b hb => ⟨(hvc b hb).1, ?_⟩) hpc
    by_contra hne
    have hlt : ∑ a ∈ C, a.card < ∑ _a ∈ C, n := by
      apply Finset.sum_lt_sum (fun a ha => (hvc a ha).2)
      exact ⟨b, hb, lt_of_le_of_ne (hvc b hb).2 hne⟩
    omega
  obtain ⟨x, hx, hx'⟩ := (Finset.ssubset_iff_of_subset hs).mp
    ⟨hs, fun heq => hall (congrArg Finset.card (Finset.Subset.antisymm hs heq))⟩
  have hfree : ∀ c ∈ C, x ∉ c :=
    fun c hc h => hx' (Finset.mem_biUnion.mpr ⟨c, hc, h⟩)
  -- Add a new singleton if there is room, or enlarge an existing short block.
  obtain ⟨b,D,hb,hsize,hd,hsep,hcD,heq⟩ :
      ∃ (b : Finset α) (D : Finset (Finset α)), b ⊆ U ∧ b.card < n ∧ D ⊆ C ∧
        (∀ d ∈ D, Disjoint b d) ∧ D.card < t ∧ (C = insert b D ∨ (D = C ∧ D.card < t)) := by
    by_cases ht' : C.card < t
    · exact ⟨∅, C, Finset.empty_subset _, by simpa using hn, Finset.Subset.refl _,
        fun d _ => by simp, ht', Or.inr ⟨rfl,ht'⟩⟩
    have hshort : ∃ b ∈ C, b.card < n := by
      by_contra! h
      apply hall
      rw [Finset.card_biUnion hpc, hu]
      calc
        _ = ∑ _b ∈ C, n := Finset.sum_congr rfl fun a ha => le_antisymm (hvc a ha).2 (h a ha)
        _ = t * n := by simp [show C.card = t by omega]
    obtain ⟨b,hb,hlt⟩ := hshort
    refine ⟨b, C.erase b, (hvc b hb).1, hlt, Finset.erase_subset _ _, ?_,
      by rw [Finset.card_erase_of_mem hb]; have := Finset.card_pos.mpr ⟨_,hb⟩; omega,
      Or.inl (Finset.insert_erase hb).symm⟩
    intro d hd
    obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hd
    exact hpc hb hm' (Ne.symm hne)
  let A := insert (insert x b) D
  have href : ∀ c ∈ C, ∃ a ∈ A, c ⊆ a := by
    intro c hc
    rcases heq with h | h
    · rw [h] at hc
      rcases Finset.mem_insert.mp hc with rfl | hd'
      · exact ⟨_, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
      · exact ⟨c, Finset.mem_insert_of_mem hd', Finset.Subset.refl _⟩
    · exact ⟨c, Finset.mem_insert_of_mem (h.1.symm ▸ hc), Finset.Subset.refl _⟩
  have ha : A ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_insert_le _ _).trans hcD,
      ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨Finset.insert_subset hx hb, (Finset.card_insert_le _ _).trans hsize⟩
      · exact hvc a (hd ha)
    · have hdj : ∀ d ∈ D, Disjoint (insert x b) d := fun d h =>
        Finset.disjoint_insert_left.mpr ⟨hfree d (hd h), hsep d h⟩
      intro a ha d hd' hne
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hd' with rfl | hd'
      · exact False.elim (hne rfl)
      · exact hdj d hd'
      · exact (hdj a ha).symm
      · exact hpc (hd ha) (hd hd') hne
    · intro a ha
      obtain ⟨c,hc,hac⟩ := he a ha
      obtain ⟨d,hd',hcd⟩ := href c hc
      exact ⟨d,hd',hac.trans hcd⟩
  have hlu : insert x (C.biUnion id) ⊆ A.biUnion id := by
    apply Finset.insert_subset
    · exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · intro y hy
      obtain ⟨c,hc,hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨a,ha',hca⟩ := href c hc
      exact Finset.mem_biUnion.mpr ⟨a,ha',hca hy⟩
  have := (Finset.card_le_card hlu).trans (hm A ha)
  rw [Finset.card_insert_of_notMem hx'] at this
  omega



open Classical in
private lemma cost_insert {α : Type} [DecidableEq α] (D : Finset (Finset α)) (b : Finset α) :
    (insert b D).card + (∑ x ∈ insert b D, x.card) ≤
      D.card + 1 + b.card + (∑ x ∈ D, x.card) := by
  by_cases h : b ∈ D
  · rw [Finset.insert_eq_of_mem h]
    omega
  rw [Finset.card_insert_of_notMem h, Finset.sum_insert h]
  omega

open Classical in
private lemma critical {α : Type} [DecidableEq α] [Fintype α] (U : Finset α) (n t : ℕ)
    (good : Finset (Finset α) → Prop)
    (down : ∀ B C, (∀ b ∈ B, ∃ c ∈ C, b ⊆ c) → good C → good B)
    (small : ∀ (B : Finset (Finset α)) (b : Finset α), b.card ≤ 1 → good B → good (insert b B))
    (few : ∀ B : Finset (Finset α), B.card ≤ t →
      (∀ b ∈ B, b ⊆ U ∧ b.card ≤ n) → (↑B : Set (Finset α)).PairwiseDisjoint id → good B)
    (many : ∀ B : Finset (Finset α), t < B.card →
      (∀ b ∈ B, b ⊆ U ∧ 2 ≤ b.card ∧ b.card ≤ n) →
      (↑B : Set (Finset α)).PairwiseDisjoint id →
      (∀ b ∈ B, ∀ c ∈ B, b ≠ c → n < b.card + c.card) →
      (∀ b ∈ B, ∀ e ∈ b, good (insert (b.erase e) (B.erase b))) → good B)
    (P : Finset (Finset α))
    (hv : ∀ b ∈ P, b ⊆ U ∧ b.card ≤ n) (hp : (↑P : Set (Finset α)).PairwiseDisjoint id) :
    good P := by
  by_contra h
  let F : Finset (Finset (Finset α)) := Finset.univ.filter (fun C =>
    (∀ b ∈ C, b ⊆ U ∧ b.card ≤ n) ∧ (↑C : Set (Finset α)).PairwiseDisjoint id ∧ ¬ good C)
  have hP : P ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hp, h⟩
  let cost := fun C : Finset (Finset α) => C.card + (∑ a ∈ C, a.card)
  obtain ⟨B, hB, hm⟩ := F.exists_min_image cost ⟨P,hP⟩
  obtain ⟨hb, hd, hbad⟩ := (Finset.mem_filter.mp hB).2
  have less : ∀ C : Finset (Finset α), cost C < cost B →
      (∀ b ∈ C, b ⊆ U ∧ b.card ≤ n) → (↑C : Set (Finset α)).PairwiseDisjoint id → good C := by
    intro C hc hv' hp'
    by_contra ha
    exact hc.not_ge (hm C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv', hp', ha⟩))
  have replaceBlock (D : Finset (Finset α)) (hs : D ⊆ B) (a : Finset α)
      (ha : a ⊆ U) (hn : a.card ≤ n) (hsep : ∀ d ∈ D, Disjoint a d)
      (hlt : D.card + 1 + a.card + (∑ x ∈ D, x.card) < cost B) : good (insert a D) := by
    apply less _ (lt_of_le_of_lt (cost_insert D a) hlt)
    · intro b hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact ⟨ha,hn⟩
      · exact hb _ (hs hmem)
    · intro b hmem c hc hne
      rcases Finset.mem_insert.mp hmem with rfl | hmemD <;>
        rcases Finset.mem_insert.mp hc with rfl | hc
      · exact False.elim (hne rfl)
      · exact hsep c hc
      · exact (hsep b hmemD).symm
      · exact hd (hs hmemD) (hs hc) hne
  have hbig : ∀ b ∈ B, 2 ≤ b.card := by
    intro b hmem
    by_contra! hsmall
    apply hbad
    have : good (B.erase b) := by
      apply less
      · have hx := Finset.sum_erase_add B Finset.card hmem
        have hy := Finset.card_pos.mpr ⟨b,hmem⟩
        simp only [cost, Finset.card_erase_of_mem hmem]
        omega
      · exact fun c hc => hb c (Finset.mem_erase.mp hc).2
      · exact fun _ ha _ hc hne => hd (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hc).2 hne
    simpa only [Finset.insert_erase hmem] using small _ _ (show b.card ≤ 1 by omega) this
  apply hbad
  apply many B (lt_of_not_ge fun ht => hbad (few B ht hb hd))
    (fun b hmem => ⟨(hb b hmem).1, hbig b hmem, (hb b hmem).2⟩) hd
  · intro b h₁ c h₂ hne
    by_contra! hs
    let D := (B.erase b).erase c
    have hc : c ∈ B.erase b := Finset.mem_erase.mpr ⟨hne.symm,h₂⟩
    have hdsub : D ⊆ B := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hmerge : good (insert (b ∪ c) D) := by
      apply replaceBlock D hdsub _ (Finset.union_subset (hb b h₁).1 (hb c h₂).1)
        ((Finset.card_union_le _ _).trans hs)
      · intro d hd'
        obtain ⟨h₃,hmem⟩ := Finset.mem_erase.mp hd'
        obtain ⟨h₄,hmem⟩ := Finset.mem_erase.mp hmem
        exact Finset.disjoint_union_left.mpr ⟨hd h₁ hmem h₄.symm, hd h₂ hmem h₃.symm⟩
      · have hx := Finset.sum_erase_add B Finset.card h₁
        have hy := Finset.sum_erase_add (B.erase b) Finset.card hc
        have hz := Finset.card_pos.mpr ⟨_,hc⟩
        have hu := Finset.card_union_le b c
        simp only [D, cost, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem h₁] at *
        omega
    apply hbad (down _ _ ?_ hmerge)
    intro a ha
    by_cases hab : a = b
    · exact ⟨_, Finset.mem_insert_self _ _, hab.symm ▸ Finset.subset_union_left⟩
    by_cases hac : a = c
    · exact ⟨_, Finset.mem_insert_self _ _, hac.symm ▸ Finset.subset_union_right⟩
    exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hac, Finset.mem_erase.mpr ⟨hab,ha⟩⟩), Finset.Subset.refl _⟩
  · intro b hmem e he
    apply replaceBlock _ (Finset.erase_subset _ _) _
      ((Finset.erase_subset _ _).trans (hb b hmem).1)
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans (hb b hmem).2)
    · intro d hd'
      obtain ⟨hne,hmem'⟩ := Finset.mem_erase.mp hd'
      exact Disjoint.mono_left (Finset.erase_subset _ _) (hd hmem hmem' hne.symm)
    · have hx := Finset.sum_erase_add B Finset.card hmem
      have hy := hbig b hmem
      have hz := Finset.card_pos.mpr ⟨b,hmem⟩
      simp only [cost, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem he]
      omega



open Classical in
private lemma splitFibers (α : Type) (S : Finset α) (n : ℕ) (hn : 0 < n) :
    ∃ g : α → ℕ,
    (∀ k, (S.filter (fun a => g a = k)).card ≤ n) ∧
    (∀ k, k < S.card / n → (S.filter (fun a => g a = k)).card = n) ∧
    (∀ a ∈ S, g a ≤ S.card / n) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card < n
    · refine ⟨fun _ => 0, fun k => ?_, fun k hk => ?_, fun _ _ => Nat.zero_le _⟩
      · exact (Finset.card_filter_le _ _).trans h.le
      · rw [Nat.div_eq_of_lt h] at hk
        omega
    obtain ⟨T, hs, ht⟩ := Finset.exists_subset_card_eq (le_of_not_gt h)
    have hdiff := Finset.card_sdiff_of_subset hs
    have hlt : S \ T ⊂ S :=
      Finset.ssubset_iff_of_subset (Finset.sdiff_subset) |>.mpr (by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
        exact ⟨a, hs ha, fun had => (Finset.mem_sdiff.mp had).2 ha⟩)
    obtain ⟨f, hf, hfull, hbound⟩ := ih _ hlt
    have hd : S.card / n = (S \ T).card / n + 1 :=
      calc
        _ = ((S \ T).card + n) / n := congrArg (· / n) (by omega)
        _ = _ := Nat.add_div_right _ hn
    let g := fun a => if a ∈ T then 0 else f a + 1
    have hz : S.filter (fun a => g a = 0) = T := by
      ext a
      by_cases ha : a ∈ T
      · simp [g, ha, hs ha]
      · simp [g, ha]
    have hu (k : ℕ) : S.filter (fun a => g a = k+1) = (S \ T).filter (fun a => f a = k) := by
      ext a
      by_cases ha : a ∈ T <;> simp [g, ha]
    refine ⟨g, ?_, ?_, ?_⟩
    · rintro (_ | k)
      · exact (congrArg Finset.card hz).le.trans ht.le
      · rw [hu]
        exact hf k
    · rintro (_ | k) hk
      · rw [hz, ht]
      · rw [hu]
        exact hfull k (by omega)
    · intro a ha
      by_cases ht' : a ∈ T
      · simp [g, ht']
      · simp only [g, if_neg ht', hd]
        exact Nat.succ_le_succ (hbound a (Finset.mem_sdiff.mpr ⟨ha, ht'⟩))


open Classical in
private lemma rainbow (full : H1) (repair : H2) (n : ℕ) (hn : 3 ≤ n)
    (B : Finset (Finset (Sym2 (Fin (2*n)))))
    (hv : ∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card ≤ n)
    (hp : (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id) :
    ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
      (∀ i, (T i).IsTree) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
      ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1 := by
  let good := fun C : Finset (Finset (Sym2 (Fin (2 * n)))) =>
    ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
      (∀ i, (T i).IsTree) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
      ∀ b ∈ C, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1
  have down : ∀ P C, (∀ b ∈ P, ∃ c ∈ C, b ⊆ c) → good C → good P := by
    rintro P C h ⟨T,ht,he,hr⟩
    refine ⟨T,ht,he,fun b hb i => ?_⟩
    obtain ⟨c,hc,hsub⟩ := h b hb
    refine le_trans ?_ (hr c hc i)
    exact Set.ncard_le_ncard (fun _ he => ⟨hsub he.1, he.2⟩)
  have hu : (⊤ : SimpleGraph (Fin (2*n))).edgeFinset.card = (2*n-1)*n := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_comm]
  refine critical _ n (2*n-1) good down ?_ (pad _ n _ hu (by omega) good down (full n hn))
    (repair n hn) B hv hp
  rintro P b hb ⟨T,ht,he,hr⟩
  refine ⟨T,ht,he,fun c hc i => ?_⟩
  rcases Finset.mem_insert.mp hc with rfl | hmem
  · refine (Set.ncard_le_ncard Set.inter_subset_left).trans ?_
    rwa [Set.ncard_coe_finset]
  · exact hr c hmem i

open Classical in
private lemma ncard_eq {V : Type} [Fintype V] (G : SimpleGraph V) (P : Sym2 V → Prop) :
    {e ∈ G.edgeSet | P e}.ncard = (Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ P e)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_10355.main := by
  intro h1 h2 n hn Color color
  classical
  have hn0 : 0 < n := by omega
  let E : Finset (Sym2 (Fin (2 * n))) :=
    Finset.univ.filter (fun e => e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet)
  let S : Color → Finset (Sym2 (Fin (2 * n))) := fun c => E.filter (fun e => color e = c)
  choose G hG1 hG2 hG3 using fun c => splitFibers (Sym2 (Fin (2 * n))) (S c) n hn0
  let g : Sym2 (Fin (2 * n)) → ℕ := fun e => G (color e) e
  let A := fun (c : Color) (k : ℕ) => (S c).filter (fun e => g e = k)
  let B : Finset (Finset (Sym2 (Fin (2 * n)))) :=
    Finset.univ.filter fun b => ∃ c k, b = A c k
  have hA : ∀ c k, A c k = (S c).filter (fun e => G c e = k) := by
    intro c k
    apply Finset.filter_congr
    intro e he
    simp only [g, (Finset.mem_filter.mp he).2]
  have hv : ∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card ≤ n := by
    intro b hb
    obtain ⟨c,k,rfl⟩ := (Finset.mem_filter.mp hb).2
    rw [hA]
    refine ⟨?_, hG1 c k⟩
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
  have hp : (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id := by
    intro b hb d hd hne
    obtain ⟨c,k,rfl⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨c',k',rfl⟩ := (Finset.mem_filter.mp hd).2
    apply Finset.disjoint_left.mpr
    intro e hmem he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hmem
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp he
    have hc : c = c' := (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₃).2
    exact hne (congrArg₂ A hc (h₂.symm.trans h₄))
  obtain ⟨T, hT, hpart, hrain⟩ := rainbow h1 h2 n hn B hv hp
  refine ⟨T, hT, hpart, fun i c => ?_⟩
  let F : Fin n → Finset (Sym2 (Fin (2 * n))) :=
    fun i => Finset.univ.filter (fun e => e ∈ (T i).edgeSet)
  have hmono : ∀ i e, e ∈ (T i).edgeSet → e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet :=
    fun i e he => SimpleGraph.edgeSet_mono le_top he
  have hx : ∀ i k, ((F i).filter (fun e => color e = c ∧ g e = k)).card ≤ 1 := by
    intro i k
    have ht := hrain (A c k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, k, rfl⟩) i
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_).trans ht
    intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, F, Finset.mem_univ, true_and] at he
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hmono i e he.1⟩, he.2.1⟩, he.2.2⟩, he.1⟩
  let f : Sym2 (Fin (2 * n)) → Fin n := fun e =>
    if h : e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet then (hpart e h).exists.choose
    else ⟨0, hn0⟩
  have hsum : ∀ P : Sym2 (Fin (2 * n)) → Prop,
      ∑ j, ((F j).filter P).card = (E.filter P).card := by
    intro P
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext e
    simp only [Finset.mem_filter, F, E, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hP⟩
      have htop := hmono j e he
      refine ⟨⟨htop, hP⟩, ?_⟩
      simp only [f, dif_pos htop]
      exact ((hpart e htop).unique (hpart e htop).exists.choose_spec he)
    · rintro ⟨⟨htop, hP⟩, hf⟩
      refine ⟨?_, hP⟩
      have := (hpart e htop).exists.choose_spec
      simp only [f, dif_pos htop] at hf
      rw [hf] at this
      exact this
  set m := (S c).card with hm
  set q := m / n with hq
  have hq' : q = (S c).card / n := by rw [hq, hm]
  -- sizes of the blocks of colour `c`
  have hm_sum : m = ∑ k ∈ Finset.range (q + 1), ((S c).filter (fun e => G c e = k)).card := by
    rw [hm, Finset.card_eq_sum_card_fiberwise (f := G c) (t := Finset.range (q + 1))]
    intro e he
    have := hG3 c e he
    exact Finset.mem_range.2 (by omega)
  have hm_split : m = q * n + ((S c).filter (fun e => G c e = q)).card := by
    rw [hm_sum, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => n), Finset.sum_const, Finset.card_range, smul_eq_mul]
    intro k hk
    exact hG2 c k (Finset.mem_range.1 hk)
  -- counts in tree `i`
  let y : Fin n → ℕ → ℕ := fun j k => ((F j).filter (fun e => color e = c ∧ g e = k)).card
  have hy_full : ∀ k, k < q → y i k = 1 := by
    intro k hk
    have htot : ∑ j, y j k = n := by
      have hs := hsum (fun e => color e = c ∧ g e = k)
      refine Eq.trans (b := (E.filter (fun e => color e = c ∧ g e = k)).card)
        (by simp only [y]; convert hs) ?_
      refine Eq.trans ?_ (hG2 c k hk)
      congr 1
      ext e
      simp only [Finset.mem_filter, S, E, g, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl, h2⟩; exact ⟨⟨h, rfl⟩, h2⟩
      · rintro ⟨⟨h, rfl⟩, h2⟩; exact ⟨h, rfl, h2⟩
    have hle : ∑ j ∈ Finset.univ.erase i, y j k ≤ n - 1 := by
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun j _ => hx j k)
        _ = n - 1 := by simp
    have := Finset.add_sum_erase Finset.univ (fun j => y j k) (Finset.mem_univ i)
    have h1 := hx i k
    simp only [y] at this h1 hle htot ⊢
    omega
  have hy_last : y i q ≤ ((S c).filter (fun e => G c e = q)).card := by
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter, F, S, E, g, Finset.mem_univ, true_and] at he ⊢
    exact ⟨⟨hmono i e he.1, he.2.1⟩, by rw [← he.2.1]; exact he.2.2⟩
  have hcount_i : ((F i).filter (fun e => color e = c)).card = q + y i q := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.range (q + 1))]
    · rw [Finset.sum_range_succ]
      congr 1
      · rw [Finset.sum_congr rfl (g := fun _ => 1)]
        · simp
        intro k hk
        have := hy_full k (Finset.mem_range.1 hk)
        simp only [y, Finset.filter_filter] at this ⊢
        exact this
      · simp only [y, Finset.filter_filter]
    · intro e he
      have he1 : e ∈ (T i).edgeSet := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
      have he2 : color e = c := (Finset.mem_filter.1 he).2
      have hS : e ∈ S c := Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono i e he1⟩, he2⟩
      have := hG3 c e hS
      have hge : g e = G c e := by simp only [g, he2]
      exact Finset.mem_range.2 (by omega)
  have htop : {e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard = m := by
    rw [ncard_eq, hm]
    congr 1
    ext e
    simp [S, E]
  have hti : {e ∈ (T i).edgeSet | color e = c}.ncard = q + y i q := by
    rw [ncard_eq, ← hcount_i]
    congr 1
    ext e
    simp [F]
  show ⌊(({e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard : ℕ) : ℚ) / n⌋ ≤
      (({e ∈ (T i).edgeSet | color e = c}.ncard : ℕ) : ℤ) ∧
    (({e ∈ (T i).edgeSet | color e = c}.ncard : ℕ) : ℤ) ≤
      ⌈(({e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard : ℕ) : ℚ) / n⌉
  rw [htop, hti]
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  have hy1 : y i q ≤ 1 := hx i q
  have hlt : m < (q + 1) * n := by
    have := Nat.lt_div_mul_add (a := m) hn0
    rw [← hq] at this
    linarith
  constructor
  · rw [Int.floor_le_iff, div_lt_iff₀ hnq]
    push_cast
    have : (m : ℚ) < ((q : ℚ) + 1) * n := by exact_mod_cast hlt
    nlinarith
  · rw [Int.le_ceil_iff, lt_div_iff₀ hnq]
    push_cast
    rcases Nat.eq_zero_or_pos (y i q) with h0 | hpos
    · rw [h0]
      have : (q : ℚ) * n ≤ m := by exact_mod_cast (show q * n ≤ m by omega)
      push_cast
      nlinarith
    · have hy : y i q = 1 := by omega
      rw [hy]
      have : (q : ℚ) * n < m := by exact_mod_cast (show q * n < m by omega)
      push_cast
      nlinarith

end OMA.R_arxiv_1809_10355_R2
