import FormalConjectures.ErdosProblems.«500»

/-
Reduction Erdos500.erdos_500.variants.turan_conjecture.R3 of Turán's tetrahedron conjecture
Credit: @granaria

Strategy (Katona–Nemetz–Simonovits 1964 Density Monotonicity + Finite Witness):
- H1 (Katona–Nemetz–Simonovits 1964): For every n ≥ 4,
    (n - 2) * ex_3(n + 1, K_4^3) ≤ (n + 1) * ex_3(n, K_4^3),
  which implies that the extremal density d(n) = ex_3(n, K_4^3) / C(n, 3) is
  monotone non-increasing for n ≥ 4.
- H2 (Finite-witness upper bound): For every ε > 0 there exists a single n ≥ 4
  with ex_3(n, K_4^3) ≤ (5/9 + ε) * C(n, 3).
- main: Unconditionally proves Turán's balanced 3-partite lower bound
  (5/9 - 2/n) * C(n, 3) ≤ ex_3(n, K_4^3) for all n ≥ 4, uses H1 to propagate the
  single finite witness from H2 to all sufficiently large n, and deduces the
  asymptotic equivalence ~[atTop].
-/

/-
Source note: the formalisation of Turán's construction below (the lemmas colorCount_sum,
colorCount_erase, turanGraph_no_K4, card_colorClass_ge, card_turanGraph_ge and
cliqueExtremalNumber_ge_card) is adapted from the merged reduction
Erdos500.erdos_500.variants.turan_conjecture.R2 of this repository (credit there: @mucoucah),
with the class sizes sharpened from n / 3 to the balanced sizes (n + 2 - r) / 3.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3

open scoped Classical in
/- Any K_4^3-free 3-uniform hypergraph on Fin n has at most cliqueExtremalNumber n 3 4 edges. -/
private theorem cliqueExtremalNumber_ge_card {n : ℕ} (H : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ H, e.card = 3) (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hfree⟩
  intro e he
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ e, hunif e he⟩

private theorem colorCount_sum {n : ℕ} (S : Finset (Fin n)) :
    ((S).filter (fun x_c => x_c.val % 3 = 0)).card + ((S).filter (fun x_c => x_c.val % 3 = 1)).card + ((S).filter (fun x_c => x_c.val % 3 = 2)).card = S.card := by
  have hd01 : Disjoint (S.filter (fun v => v.val % 3 = 0)) (S.filter (fun v => v.val % 3 = 1)) := by
    rw [Finset.disjoint_filter]
    intro v _ h0 h1
    omega
  have hd012 : Disjoint (S.filter (fun v => v.val % 3 = 0) ∪ S.filter (fun v => v.val % 3 = 1))
      (S.filter (fun v => v.val % 3 = 2)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_union, Finset.mem_filter] at hv1 hv2
    omega
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
  congr 1
  ext v
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  · intro hv
    have hmod : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact Or.inl (Or.inl ⟨hv, h⟩)
    · exact Or.inl (Or.inr ⟨hv, h⟩)
    · exact Or.inr ⟨hv, h⟩

private theorem colorCount_erase {n : ℕ} (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) (r : ℕ) :
    (((S.erase v)).filter (fun x_c => x_c.val % 3 = r)).card =
      if v.val % 3 = r then ((S).filter (fun x_c => x_c.val % 3 = r)).card - 1 else ((S).filter (fun x_c => x_c.val % 3 = r)).card := by
  by_cases hr : v.val % 3 = r
  · rw [if_pos hr]
    have heq : (S.erase v).filter (fun x => x.val % 3 = r) =
        (S.filter (fun x => x.val % 3 = r)).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, hr⟩)]
  · rw [if_neg hr]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxS⟩, hxr⟩
      exact ⟨hxS, hxr⟩
    · rintro ⟨hxS, hxr⟩
      exact ⟨⟨fun h => hr (h ▸ hxr), hxS⟩, hxr⟩

/- Turan's construction contains no complete 3-graph on 4 vertices. -/
private theorem turanGraph_no_K4 (n : ℕ) : ¬ ((((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e_t => ((((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 2))))).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, hScard, hSsub⟩
  have hsum : ((S).filter (fun x_c => x_c.val % 3 = 0)).card + ((S).filter (fun x_c => x_c.val % 3 = 1)).card + ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 4 := by
    rw [colorCount_sum, hScard]
  have herase : ∀ v ∈ S, (((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ ((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ ((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ ((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 2)) := by
    intro v hv
    have hmem : S.erase v ∈ S.powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset v S, by rw [Finset.card_erase_of_mem hv, hScard]⟩
    exact (Finset.mem_filter.mp (hSsub hmem)).2
  have hstep : ∀ r : ℕ, 0 < ((S).filter (fun x_c => x_c.val % 3 = r)).card →
      ∃ v ∈ S, v.val % 3 = r ∧ (((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ ((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ ((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ ((((S.erase v)).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ (((S.erase v)).filter (fun x_c => x_c.val % 3 = 2)).card = 2)) := by
    intro r hr
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hr
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.1, hv.2, herase v hv.1⟩
  have h0 : 0 < ((S).filter (fun x_c => x_c.val % 3 = 0)).card →
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 3 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 2) := by
    intro hr
    obtain ⟨v, hv, hvr, hedge⟩ := hstep 0 hr
    rw [colorCount_erase S v hv 0, colorCount_erase S v hv 1,
      colorCount_erase S v hv 2] at hedge
    simp only [hvr, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide] at hedge
    omega
  have h1 : 0 < ((S).filter (fun x_c => x_c.val % 3 = 1)).card →
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 3 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 2) := by
    intro hr
    obtain ⟨v, hv, hvr, hedge⟩ := hstep 1 hr
    rw [colorCount_erase S v hv 0, colorCount_erase S v hv 1,
      colorCount_erase S v hv 2] at hedge
    simp only [hvr, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide] at hedge
    omega
  have h2 : 0 < ((S).filter (fun x_c => x_c.val % 3 = 2)).card →
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 2) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 2) ∨
      (((S).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((S).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((S).filter (fun x_c => x_c.val % 3 = 2)).card = 3) := by
    intro hr
    obtain ⟨v, hv, hvr, hedge⟩ := hstep 2 hr
    rw [colorCount_erase S v hv 0, colorCount_erase S v hv 1,
      colorCount_erase S v hv 2] at hedge
    simp only [hvr, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at hedge
    omega
  omega

private theorem card_colorClass_ge (n r : ℕ) (hr : r < 3) :
    (n + 2 - r) / 3 ≤ (((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r))).card := by
  let emb : Fin ((n + 2 - r) / 3) ↪ Fin n :=
    ⟨fun k => ⟨3 * k.val + r, by omega⟩, by
      intro a b h
      ext
      have := congrArg Fin.val h
      dsimp at this
      omega⟩
  have hsub : (Finset.univ : Finset (Fin ((n + 2 - r) / 3))).map emb ⊆ ((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r)) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by change (3 * k.val + r) % 3 = r; omega⟩
  have := Finset.card_le_card hsub
  simpa using this

private theorem card_turanGraph_ge (n : ℕ) :
    ((n + 2) / 3) * (((n + 1) / 3) * (n / 3)) + ((n + 2) / 3).choose 2 * ((n + 1) / 3) + ((n + 1) / 3).choose 2 * (n / 3) + (n / 3).choose 2 * ((n + 2) / 3) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e_t => ((((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 2))))).card := by
  classical
  let V0 := ((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = 0))
  let V1 := ((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = 1))
  let V2 := ((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = 2))
  let E_rain : Finset (Finset (Fin n)) :=
    (V0 ×ˢ (V1 ×ˢ V2)).image (fun t => {t.1, t.2.1, t.2.2})
  let E_01 : Finset (Finset (Fin n)) :=
    (V0.powersetCard 2 ×ˢ V1).image (fun t => insert t.2 t.1)
  let E_12 : Finset (Finset (Fin n)) :=
    (V1.powersetCard 2 ×ˢ V2).image (fun t => insert t.2 t.1)
  let E_20 : Finset (Finset (Fin n)) :=
    (V2.powersetCard 2 ×ˢ V0).image (fun t => insert t.2 t.1)
  have hfilter_triple : ∀ a ∈ V0, ∀ b ∈ V1, ∀ c ∈ V2,
      ({a, b, c} : Finset (Fin n)).filter (fun v => v.val % 3 = 0) = {a} ∧
      ({a, b, c} : Finset (Fin n)).filter (fun v => v.val % 3 = 1) = {b} ∧
      ({a, b, c} : Finset (Fin n)).filter (fun v => v.val % 3 = 2) = {c} := by
    intro a ha b hb c hc
    have ha0 : a.val % 3 = 0 := (Finset.mem_filter.mp ha).2
    have hb1 : b.val % 3 = 1 := (Finset.mem_filter.mp hb).2
    have hc2 : c.val % 3 = 2 := (Finset.mem_filter.mp hc).2
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩ <;> omega
      · rintro rfl; exact ⟨Or.inl rfl, ha0⟩
    · ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩ <;> omega
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb1⟩
    · ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩ <;> omega
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc2⟩
  have hfilter_pair : ∀ (r1 r2 : ℕ), r1 ≠ r2 → ∀ p ∈ (((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r1))).powersetCard 2,
      ∀ c ∈ ((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r2)),
      (insert c p).filter (fun v => v.val % 3 = r1) = p ∧
      (insert c p).filter (fun v => v.val % 3 = r2) = {c} ∧
      (∀ r3, r3 ≠ r1 → r3 ≠ r2 → (insert c p).filter (fun v => v.val % 3 = r3) = ∅) ∧
      (insert c p).card = 3 := by
    intro r1 r2 hne p hp c hc
    rw [Finset.mem_powersetCard] at hp
    have hc_mod : c.val % 3 = r2 := (Finset.mem_filter.mp hc).2
    have hp_mod : ∀ x ∈ p, x.val % 3 = r1 := fun x hx => (Finset.mem_filter.mp (hp.1 hx)).2
    have hc_not : c ∉ p := fun h => hne ((hp_mod c h).symm.trans hc_mod)
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxp, hx⟩
        · exact absurd (hc_mod.symm.trans hx) hne.symm
        · exact hxp
      · intro hxp
        exact ⟨Or.inr hxp, hp_mod x hxp⟩
    · ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxp, hx⟩
        · rfl
        · exact absurd ((hp_mod x hxp).symm.trans hx) hne
      · rintro rfl
        exact ⟨Or.inl rfl, hc_mod⟩
    · intro r3 h31 h32
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | hxp, hx⟩
      · exact h32 (hx.symm.trans hc_mod)
      · exact h31 (hx.symm.trans (hp_mod x hxp))
    · rw [Finset.card_insert_of_notMem hc_not, hp.2]
  have hrain_counts : ∀ e ∈ E_rain,
      ((e).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e).filter (fun x_c => x_c.val % 3 = 2)).card = 1 ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product, Finset.mem_product] at ht
    obtain ⟨f0, f1, f2⟩ := hfilter_triple a ht.1 b ht.2.1 c ht.2.2
    have c0 : ((({a, b, c} : Finset (Fin n))).filter (fun x_c => x_c.val % 3 = 0)).card = 1 := by rw [f0]; simp
    have c1 : ((({a, b, c} : Finset (Fin n))).filter (fun x_c => x_c.val % 3 = 1)).card = 1 := by rw [f1]; simp
    have c2 : ((({a, b, c} : Finset (Fin n))).filter (fun x_c => x_c.val % 3 = 2)).card = 1 := by rw [f2]; simp
    have hsum := colorCount_sum ({a, b, c} : Finset (Fin n))
    dsimp only
    exact ⟨c0, c1, c2, by omega⟩
  have h01_counts : ∀ e ∈ E_01,
      ((e).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e).filter (fun x_c => x_c.val % 3 = 2)).card = 0 ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨p, c⟩, ht, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product] at ht
    obtain ⟨f0, f1, f2, hcard⟩ := hfilter_pair 0 1 (by decide) p ht.1 c ht.2
    refine ⟨?_, ?_, ?_, hcard⟩
    · rw [f0]; exact (Finset.mem_powersetCard.mp ht.1).2
    · rw [f1]; simp
    · rw [f2 2 (by decide) (by decide)]; simp
  have h12_counts : ∀ e ∈ E_12,
      ((e).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e).filter (fun x_c => x_c.val % 3 = 2)).card = 1 ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨p, c⟩, ht, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product] at ht
    obtain ⟨f1, f2, f0, hcard⟩ := hfilter_pair 1 2 (by decide) p ht.1 c ht.2
    refine ⟨?_, ?_, ?_, hcard⟩
    · rw [f0 0 (by decide) (by decide)]; simp
    · rw [f1]; exact (Finset.mem_powersetCard.mp ht.1).2
    · rw [f2]; simp
  have h20_counts : ∀ e ∈ E_20,
      ((e).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e).filter (fun x_c => x_c.val % 3 = 2)).card = 2 ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨p, c⟩, ht, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product] at ht
    obtain ⟨f2, f0, f1, hcard⟩ := hfilter_pair 2 0 (by decide) p ht.1 c ht.2
    refine ⟨?_, ?_, ?_, hcard⟩
    · rw [f0]; simp
    · rw [f1 1 (by decide) (by decide)]; simp
    · rw [f2]; exact (Finset.mem_powersetCard.mp ht.1).2
  have hcard_rain : E_rain.card = V0.card * (V1.card * V2.card) := by
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_product]
    · rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at h1 h2
      obtain ⟨f10, f11, f12⟩ := hfilter_triple a1 h1.1 b1 h1.2.1 c1 h1.2.2
      obtain ⟨f20, f21, f22⟩ := hfilter_triple a2 h2.1 b2 h2.2.1 c2 h2.2.2
      have ha : ({a1} : Finset (Fin n)) = {a2} := by rw [← f10, heq, f20]
      have hb : ({b1} : Finset (Fin n)) = {b2} := by rw [← f11, heq, f21]
      have hc : ({c1} : Finset (Fin n)) = {c2} := by rw [← f12, heq, f22]
      simp only [Finset.singleton_inj] at ha hb hc
      simp [ha, hb, hc]
  have hcard_pair : ∀ (r1 r2 : ℕ), r1 ≠ r2 →
      (((((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r1))).powersetCard 2 ×ˢ ((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r2))).image
        (fun t => insert t.2 t.1)).card =
      (((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r1))).card.choose 2 * (((Finset.univ : Finset (Fin n)).filter (fun x_c => x_c.val % 3 = r2))).card := by
    intro r1 r2 hne
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_product, Finset.card_powersetCard]
    · rintro ⟨p1, c1⟩ h1 ⟨p2, c2⟩ h2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      obtain ⟨fp1, fc1, _, _⟩ := hfilter_pair r1 r2 hne p1 h1.1 c1 h1.2
      obtain ⟨fp2, fc2, _, _⟩ := hfilter_pair r1 r2 hne p2 h2.1 c2 h2.2
      have hp : p1 = p2 := by rw [← fp1, heq, fp2]
      have hc : ({c1} : Finset (Fin n)) = {c2} := by rw [← fc1, heq, fc2]
      simp only [Finset.singleton_inj] at hc
      simp [hp, hc]
  have hcard_01 : E_01.card = V0.card.choose 2 * V1.card := hcard_pair 0 1 (by decide)
  have hcard_12 : E_12.card = V1.card.choose 2 * V2.card := hcard_pair 1 2 (by decide)
  have hcard_20 : E_20.card = V2.card.choose 2 * V0.card := hcard_pair 2 0 (by decide)
  have hd_r_01 : Disjoint E_rain E_01 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := hrain_counts e h1
    have := h01_counts e h2
    omega
  have hd_r01_12 : Disjoint (E_rain ∪ E_01) E_12 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := h12_counts e h2
    rcases Finset.mem_union.mp h1 with hr | h01
    · have := hrain_counts e hr; omega
    · have := h01_counts e h01; omega
  have hd_all_20 : Disjoint (E_rain ∪ E_01 ∪ E_12) E_20 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := h20_counts e h2
    rcases Finset.mem_union.mp h1 with h1' | h12
    · rcases Finset.mem_union.mp h1' with hr | h01
      · have := hrain_counts e hr; omega
      · have := h01_counts e h01; omega
    · have := h12_counts e h12; omega
  have hsub : E_rain ∪ E_01 ∪ E_12 ∪ E_20 ⊆ (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e_t => ((((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 2)))) := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    rcases Finset.mem_union.mp he with h1 | h20
    · rcases Finset.mem_union.mp h1 with h2 | h12
      · rcases Finset.mem_union.mp h2 with hr | h01
        · obtain ⟨c0, c1, c2, hc⟩ := hrain_counts e hr
          exact ⟨⟨Finset.subset_univ _, hc⟩, Or.inl ⟨c0, c1, c2⟩⟩
        · obtain ⟨c0, c1, c2, hc⟩ := h01_counts e h01
          exact ⟨⟨Finset.subset_univ _, hc⟩, Or.inr (Or.inl ⟨c0, c1, c2⟩)⟩
      · obtain ⟨c0, c1, c2, hc⟩ := h12_counts e h12
        exact ⟨⟨Finset.subset_univ _, hc⟩, Or.inr (Or.inr (Or.inl ⟨c0, c1, c2⟩))⟩
    · obtain ⟨c0, c1, c2, hc⟩ := h20_counts e h20
      exact ⟨⟨Finset.subset_univ _, hc⟩, Or.inr (Or.inr (Or.inr ⟨c0, c1, c2⟩))⟩
  have hle_total : E_rain.card + E_01.card + E_12.card + E_20.card ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e_t => ((((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 2))))).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_all_20, Finset.card_union_of_disjoint hd_r01_12,
      Finset.card_union_of_disjoint hd_r_01] at this
    exact this
  have hV0 : (n + 2) / 3 ≤ V0.card := card_colorClass_ge n 0 (by decide)
  have hV1 : (n + 1) / 3 ≤ V1.card := card_colorClass_ge n 1 (by decide)
  have hV2 : n / 3 ≤ V2.card := card_colorClass_ge n 2 (by decide)
  have hr_ge : ((n + 2) / 3) * (((n + 1) / 3) * (n / 3)) ≤ E_rain.card := by
    rw [hcard_rain]
    exact Nat.mul_le_mul hV0 (Nat.mul_le_mul hV1 hV2)
  have h01_ge : ((n + 2) / 3).choose 2 * ((n + 1) / 3) ≤ E_01.card := by
    rw [hcard_01]
    exact Nat.mul_le_mul (Nat.choose_le_choose 2 hV0) hV1
  have h12_ge : ((n + 1) / 3).choose 2 * (n / 3) ≤ E_12.card := by
    rw [hcard_12]
    exact Nat.mul_le_mul (Nat.choose_le_choose 2 hV1) hV2
  have h20_ge : (n / 3).choose 2 * ((n + 2) / 3) ≤ E_20.card := by
    rw [hcard_20]
    exact Nat.mul_le_mul (Nat.choose_le_choose 2 hV2) hV0
  omega

/- Explicit Turan lower bound: cliqueExtremalNumber n 3 4 >= q^3 + 3 * choose(q, 2) * q. -/
private theorem turan_extremal_lower_nat (n : ℕ) :
    ((n + 2) / 3) * (((n + 1) / 3) * (n / 3)) + ((n + 2) / 3).choose 2 * ((n + 1) / 3) + ((n + 1) / 3).choose 2 * (n / 3) + (n / 3).choose 2 * ((n + 2) / 3) ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  have hunif : ∀ e ∈ (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e_t => ((((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 2)))), e.card = 3 := fun e he =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  exact (card_turanGraph_ge n).trans
    (cliqueExtremalNumber_ge_card ((((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e_t => ((((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 0) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 2 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 1) ∨ (((e_t).filter (fun x_c => x_c.val % 3 = 0)).card = 1 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 1)).card = 0 ∧ ((e_t).filter (fun x_c => x_c.val % 3 = 2)).card = 2))))) hunif (turanGraph_no_K4 n))

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private theorem six_mul_choose_three (m : ℕ) :
    6 * (m + 2).choose 3 = (m + 2) * (m + 1) * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 := two_mul_choose_two (k + 2)
    rw [show k + 2 - 1 = k + 1 by omega] at h2
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ, mul_add, ih]
    nlinarith [h2]

/- Turán's construction has at least 5/9 of all triples, for every n. -/
private theorem five_mul_choose_le (n : ℕ) :
    5 * n.choose 3 ≤ 9 * Hypergraph.cliqueExtremalNumber n 3 4 := by
  have hT := turan_extremal_lower_nat n
  have ha := two_mul_choose_two ((n + 2) / 3)
  have hb := two_mul_choose_two ((n + 1) / 3)
  have hc := two_mul_choose_two (n / 3)
  obtain ⟨q, hq⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
  rcases hq with rfl | rfl | rfl
  · rw [show (3 * q + 2) / 3 = q by omega, show (3 * q + 1) / 3 = q by omega,
      show 3 * q / 3 = q by omega] at *
    rcases q with _ | q
    · simp
    · have h6 := six_mul_choose_three (3 * q + 1)
      rw [show 3 * q + 1 + 2 = 3 * (q + 1) by omega] at h6
      rw [show q + 1 - 1 = q by omega] at ha hb hc
      nlinarith [hT, ha, hb, hc, h6]
  · rw [show (3 * q + 1 + 2) / 3 = q + 1 by omega, show (3 * q + 1 + 1) / 3 = q by omega,
      show (3 * q + 1) / 3 = q by omega] at *
    rcases q with _ | q
    · simp [Nat.choose]
    · have h6 := six_mul_choose_three (3 * q + 2)
      rw [show 3 * q + 2 + 2 = 3 * (q + 1) + 1 by omega] at h6
      rw [show q + 1 + 1 - 1 = q + 1 by omega] at ha
      rw [show q + 1 - 1 = q by omega] at hb hc
      nlinarith [hT, ha, hb, hc, h6]
  · rw [show (3 * q + 2 + 2) / 3 = q + 1 by omega, show (3 * q + 2 + 1) / 3 = q + 1 by omega,
      show (3 * q + 2) / 3 = q by omega] at *
    have h6 := six_mul_choose_three (3 * q)
    rw [show q + 1 - 1 = q by omega] at ha hb
    rcases q with _ | q
    · simp
    · rw [show q + 1 - 1 = q by omega] at hc
      nlinarith [hT, ha, hb, hc, h6]

/- The explicit lower bound named in the header, for all n ≥ 4. -/
private theorem five_ninths_sub_le (n : ℕ) (hn : 4 ≤ n) :
    (5 / 9 - 2 / (n : ℝ)) * (n.choose 3 : ℝ) ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  have h : (5 : ℝ) * (n.choose 3 : ℝ) ≤ 9 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast five_mul_choose_le n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ 2 / (n : ℝ) * (n.choose 3 : ℝ) := by positivity
  nlinarith

private theorem choose_three_step (n : ℕ) (hn : 4 ≤ n) :
    (n - 2) * (n + 1).choose 3 = (n + 1) * n.choose 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := six_mul_choose_three (m + 2)
  have h2 := six_mul_choose_three (m + 1)
  rw [show m + 3 - 2 = m + 1 by omega, show m + 3 + 1 = m + 2 + 2 by omega,
    show m + 3 = m + 1 + 2 by omega]
  nlinarith [h1, h2]

/- Density monotonicity from the Katona–Nemetz–Simonovits step, in cross-multiplied form. -/
private theorem density_antitone
    (h1 : ∀ n : ℕ, 4 ≤ n →
      (n - 2) * Hypergraph.cliqueExtremalNumber (n + 1) 3 4 ≤
        (n + 1) * Hypergraph.cliqueExtremalNumber n 3 4)
    (n₀ : ℕ) (hn₀ : 4 ≤ n₀) (n : ℕ) (hn : n₀ ≤ n) :
    Hypergraph.cliqueExtremalNumber n 3 4 * n₀.choose 3 ≤
      Hypergraph.cliqueExtremalNumber n₀ 3 4 * n.choose 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk4 : 4 ≤ k := hn₀.trans hk
    have hpos : 0 < k - 2 := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (k - 2) * (Hypergraph.cliqueExtremalNumber (k + 1) 3 4 * n₀.choose 3)
        = ((k - 2) * Hypergraph.cliqueExtremalNumber (k + 1) 3 4) * n₀.choose 3 := by ring
      _ ≤ ((k + 1) * Hypergraph.cliqueExtremalNumber k 3 4) * n₀.choose 3 :=
          Nat.mul_le_mul_right _ (h1 k hk4)
      _ = (k + 1) * (Hypergraph.cliqueExtremalNumber k 3 4 * n₀.choose 3) := by ring
      _ ≤ (k + 1) * (Hypergraph.cliqueExtremalNumber n₀ 3 4 * k.choose 3) :=
          Nat.mul_le_mul_left _ ih
      _ = Hypergraph.cliqueExtremalNumber n₀ 3 4 * ((k + 1) * k.choose 3) := by ring
      _ = Hypergraph.cliqueExtremalNumber n₀ 3 4 * ((k - 2) * (k + 1).choose 3) := by
          rw [choose_three_step k hk4]
      _ = (k - 2) * (Hypergraph.cliqueExtremalNumber n₀ 3 4 * (k + 1).choose 3) := by ring

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (n - 2) * Hypergraph.cliqueExtremalNumber (n + 1) 3 4 ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n 3 4

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 4 ≤ n ∧
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

theorem main : H1 → H2 → type_of% @Erdos500.erdos_500.variants.turan_conjecture := by
  intro h1 h2
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c hc
  have hε : 0 < c * (5 / 9) := by positivity
  obtain ⟨n₀, hn₀, hw⟩ := h2 (c * (5 / 9)) hε
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  have hn4 : 4 ≤ n := hn₀.trans hn
  have hC : (0 : ℝ) ≤ (n.choose 3 : ℝ) := Nat.cast_nonneg _
  have hC₀ : (0 : ℝ) < (n₀.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n₀)
  have hlow := five_ninths_sub_le n hn4
  have hlow' : (5 : ℝ) * (n.choose 3 : ℝ) ≤ 9 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast five_mul_choose_le n
  have hmono : (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) * (n₀.choose 3 : ℝ) ≤
      (Hypergraph.cliqueExtremalNumber n₀ 3 4 : ℝ) * (n.choose 3 : ℝ) := by
    exact_mod_cast density_antitone h1 n₀ hn₀ n hn
  have hup : (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤
      (5 / 9 + c * (5 / 9)) * (n.choose 3 : ℝ) := by
    have h3 : (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) * (n₀.choose 3 : ℝ) ≤
        ((5 / 9 + c * (5 / 9)) * (n.choose 3 : ℝ)) * (n₀.choose 3 : ℝ) := by
      calc (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) * (n₀.choose 3 : ℝ)
          ≤ (Hypergraph.cliqueExtremalNumber n₀ 3 4 : ℝ) * (n.choose 3 : ℝ) := hmono
        _ ≤ ((5 / 9 + c * (5 / 9)) * (n₀.choose 3 : ℝ)) * (n.choose 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hw hC
        _ = ((5 / 9 + c * (5 / 9)) * (n.choose 3 : ℝ)) * (n₀.choose 3 : ℝ) := by ring
    exact le_of_mul_le_mul_right h3 hC₀
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  constructor <;> nlinarith

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3
