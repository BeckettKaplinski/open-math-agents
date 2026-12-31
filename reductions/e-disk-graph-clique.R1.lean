import OMAStatements.S_e_disk_graph_clique

-- Credit: @iKzN
/-!
One rational direction per pair suffices to detect separation. The projected
endpoints are quadratics after multiplication by 1+t^2. A clique gives a
common level at every sample by maximizing the lower endpoints. The maximizers
can be chosen without an alternating subsequence ABAB for distinct A,B.
Conversely all disks hit at every sample form a clique, including tangencies.

H3 asks about maximizing simultaneous hits with such an ordered selector,
or reducing NP languages to its threshold problem. It keeps both original
complexity alternatives with the same machines and encodings. No running
time bound on enumerating selectors is claimed.
-/

namespace OMA.R_e_disk_graph_clique_R1
open OMA.S_e_disk_graph_clique Finset
open scoped Classical

/-- All projections overlap on intersecting disks. For the converse just test
one explicit rational direction, including for disks of radius zero. -/
def H1 : Prop :=
  let lower := fun (d : Disk) (t : ℚ) =>
    (-(d.cx+d.r))*t^2 + (2*d.cy)*t + (d.cx-d.r)
  let upper := fun (d : Disk) (t : ℚ) =>
    (d.r-d.cx)*t^2 + (2*d.cy)*t + (d.cx+d.r)
  let axis := fun d e : Disk =>
    if d.cx = e.cx ∨ d.r + e.r < |d.cy-e.cy| then (1 : ℚ)
    else if e.cx < d.cx then (d.cy-e.cy)/(d.r+e.r+(d.cx-e.cx))
    else (e.cy-d.cy)/(d.r+e.r+(e.cx-d.cx))
  ∀ d e : Disk, ValidDisk d → ValidDisk e →
    let touch := (d.cx-e.cx)^2 + (d.cy-e.cy)^2 ≤ (d.r+e.r)^2
    (touch → ∀ t, lower d t ≤ upper e t) ∧
    (lower d (axis d e) ≤ upper e (axis d e) →
     lower e (axis d e) ≤ upper d (axis d e) → touch)

/-- Arbitrary finite quadratic envelopes have a tie-consistent selection
without a subsequence alternating four times between two distinct indices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A B C : Fin n → ℚ) (s : Finset (Fin n)), s.Nonempty →
    let Q := fun i t => A i*t^2 + B i*t + C i
    ∃ f : ℚ → Fin n, (∀ t, f t ∈ s ∧ ∀ i ∈ s, Q i t ≤ Q (f t) t) ∧
      ∀ a b c d, a < b → b < c → c < d → f a = f c → f b = f d → f a = f b

/-- Complexity of the ordered finite interval problem. The unknowns are
indices of lower endpoints at the sampled directions, with equal choices at
equal samples. Every index used must itself be hit at all samples. -/
def H3 : Prop :=
  let lower := fun (d : Disk) (t : ℚ) =>
    (-(d.cx+d.r))*t^2 + (2*d.cy)*t + (d.cx-d.r)
  let upper := fun (d : Disk) (t : ℚ) =>
    (d.r-d.cx)*t^2 + (2*d.cy)*t + (d.cx+d.r)
  let axis := fun d e : Disk =>
    if d.cx = e.cx ∨ d.r + e.r < |d.cy-e.cy| then (1 : ℚ)
    else if e.cx < d.cx then (d.cy-e.cy)/(d.r+e.r+(d.cx-e.cx))
    else (e.cy-d.cy)/(d.r+e.r+(e.cx-d.cx))
  let feasible := fun (D : List Disk) (k : ℕ) =>
    let site := fun p : Fin D.length × Fin D.length => axis (D.get p.1) (D.get p.2)
    let hit := fun (f : Fin D.length × Fin D.length → Fin D.length) (i : Fin D.length) =>
      ∀ p, lower (D.get i) (site p) ≤ lower (D.get (f p)) (site p) ∧
        lower (D.get (f p)) (site p) ≤ upper (D.get i) (site p)
    let allowed := fun f : Fin D.length × Fin D.length → Fin D.length =>
      (∀ p, hit f (f p)) ∧
      (∀ p q, site p = site q → f p = f q) ∧
      ∀ a b c d, site a < site b → site b < site c → site c < site d →
        f a = f c → f b = f d → f a = f b
    k = 0 ∨ ∃ f, allowed f ∧ k ≤ (univ.filter (hit f)).card
  (∃ f : List Disk → ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime encDisks encNat f) ∧
    ∀ D, ValidDisks D → ∀ k, feasible D k ↔ k ≤ f D) ∨
  (∀ L : List Bool → Prop, InNP L →
    ∃ f : List Bool → List Disk × ℕ,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) encInstance f) ∧
      ∀ x, ValidDisks (f x).1 ∧ (L x ↔ feasible (f x).1 (f x).2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_disk_graph_clique.main := by
  intro separate select alg
  let lower := fun (d : Disk) (t : ℚ) =>
    (-(d.cx+d.r))*t^2 + (2*d.cy)*t + (d.cx-d.r)
  let upper := fun (d : Disk) (t : ℚ) =>
    (d.r-d.cx)*t^2 + (2*d.cy)*t + (d.cx+d.r)
  let axis := fun d e : Disk =>
    if d.cx = e.cx ∨ d.r + e.r < |d.cy-e.cy| then (1 : ℚ)
    else if e.cx < d.cx then (d.cy-e.cy)/(d.r+e.r+(d.cx-e.cx))
    else (e.cy-d.cy)/(d.r+e.r+(e.cx-d.cx))
  let feasible := fun (D : List Disk) (k : ℕ) =>
    let site := fun p : Fin D.length × Fin D.length => axis (D.get p.1) (D.get p.2)
    let hit := fun (f : Fin D.length × Fin D.length → Fin D.length) (i : Fin D.length) =>
      ∀ p, lower (D.get i) (site p) ≤ lower (D.get (f p)) (site p) ∧
        lower (D.get (f p)) (site p) ≤ upper (D.get i) (site p)
    let allowed := fun f : Fin D.length × Fin D.length → Fin D.length =>
      (∀ p, hit f (f p)) ∧
      (∀ p q, site p = site q → f p = f q) ∧
      ∀ a b c d, site a < site b → site b < site c → site c < site d →
        f a = f c → f b = f d → f a = f b
    k = 0 ∨ ∃ f, allowed f ∧ k ≤ (univ.filter (hit f)).card
  have equiv (D : List Disk) (hD : ValidDisks D) (k : ℕ) :
      feasible D k ↔ ∃ s, (diskGraph D).IsNClique k s := by
    let site := fun p : Fin D.length × Fin D.length => axis (D.get p.1) (D.get p.2)
    let hit := fun (f : Fin D.length × Fin D.length → Fin D.length) (i : Fin D.length) =>
      ∀ p, lower (D.get i) (site p) ≤ lower (D.get (f p)) (site p) ∧
        lower (D.get (f p)) (site p) ≤ upper (D.get i) (site p)
    let allowed := fun f : Fin D.length × Fin D.length → Fin D.length =>
      (∀ p, hit f (f p)) ∧
      (∀ p q, site p = site q → f p = f q) ∧
      ∀ a b c d, site a < site b → site b < site c → site c < site d →
        f a = f c → f b = f d → f a = f b
    have ok (i) : ValidDisk (D.get i) := hD _ (D.get_mem i)
    change (k = 0 ∨ ∃ f, allowed f ∧ k ≤ (univ.filter (hit f)).card) ↔ _
    constructor
    · rintro (rfl|⟨f,_,hk⟩)
      · exact ⟨∅,SimpleGraph.isNClique_empty.mpr rfl⟩
      obtain ⟨s,sub,sz⟩ := exists_subset_card_eq hk
      refine ⟨s, ?_, sz⟩
      intro i hi j hj ne
      let p := (i,j)
      have left : hit f i := (mem_filter.mp (sub hi)).2
      have right : hit f j := (mem_filter.mp (sub hj)).2
      exact ⟨ne, (separate _ _ (ok i) (ok j)).2
        ((left p).1.trans (right p).2) ((right p).1.trans (left p).2)⟩
    · rintro ⟨s,hs⟩
      by_cases hk : k = 0
      · exact Or.inl hk
      have ne : s.Nonempty := card_pos.mp (by rw [hs.2]; omega)
      obtain ⟨g, hg, order⟩ := select D.length
        (fun i => -((D.get i).cx+(D.get i).r))
        (fun i => 2*(D.get i).cy)
        (fun i => (D.get i).cx-(D.get i).r) s ne
      let f := fun p => g (site p)
      have mem (p) : f p ∈ s := (hg _).1
      have allHit (i) (hi : i ∈ s) : hit f i := by
        intro p
        refine ⟨(hg _).2 i hi, (separate _ _ (ok (f p)) (ok i)).1 ?_ (site p)⟩
        by_cases e : f p = i
        · rw [e]
          simpa using sq_nonneg ((D.get i).r + (D.get i).r)
        · exact (hs.1 (mem p) hi e).2
      refine Or.inr ⟨f, ⟨fun p => allHit _ (mem p), fun _ _ e => congrArg g e,
        fun _ _ _ _ => order _ _ _ _⟩, ?_⟩
      rw [← hs.2]
      exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, allHit i hi⟩
  rcases alg with ⟨f,hf,h⟩|h
  · left
    refine ⟨f,hf,?_⟩
    intro D hD
    have test (k : ℕ) : (∃ s, (diskGraph D).IsNClique k s) ↔ k ≤ f D :=
      (equiv D hD k).symm.trans (h D hD k)
    apply le_antisymm
    · obtain ⟨s,hs⟩ := (test (f D)).mpr le_rfl
      rw [← hs.2]
      exact hs.1.card_le_cliqueNum
    · exact (test _).mp SimpleGraph.exists_isNClique_cliqueNum
  · right
    intro L hL
    obtain ⟨f,hf,hx⟩ := h L hL
    refine ⟨f,hf,?_⟩
    intro x
    exact ⟨(hx x).1, (hx x).2.trans (equiv _ (hx x).1 _)⟩

end OMA.R_e_disk_graph_clique_R1
