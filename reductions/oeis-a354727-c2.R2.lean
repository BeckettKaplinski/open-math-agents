import OMAStatements.S_oeis_a354727_c2

-- Credit: @al5ar8
/-!
# A354727. Separating source values from earlier drops

Write x(i) = a(i+2). Three open size estimates suffice, with no hypothesis
on the distribution of any residue class. A missing m forces each divisor
column into two exceptional sets and at most 13m further visits. This uses
the earlier-drop observation in @YutaViriato's R1. We separate the sizes
using the time order of a blocking drop and its later source.

Counting odd slots gives a lower bound for even visits. This forces many
multiples of 2m, which in turn force m. All hypotheses concern magnitudes
only. The finite inequalities below are unconditional.
-/

namespace OMA.R_oeis_a354727_c2_R2

open OMA.S_oeis_a354727_c2 Finset

/-- Sources at most three quarters of their index have density zero. -/
def H1 : Prop := ∀ C : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    C * ((range N).filter (fun i => 4 * a (i+2) ≤ 3*i)).card ≤ N

/-- Drops larger than two thirds of their source index have density zero. -/
def H2 : Prop := ∀ C : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    C * ((range N).filter (fun i => 2*i < 3 * (a (i+2) - a (i+1+2)))).card ≤ N

/-- Arbitrarily late prefixes have at most N/8 sources above 3N/2. -/
def H3 : Prop := ∀ B : ℕ, ∃ N ≥ B,
    8 * ((range N).filter (fun i => 3*N < 2 * a (i+2))).card ≤ N

-- The prefix lemmas are adapted from @YutaViriato's verified R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a7c49deb0fa20f02c6520c7a98a7ccc3a61b5187/reductions/oeis-a354727-c2.R1.lean#L26-L116 (via LTS Wiki)
theorem x_eq (i : ℕ) : a (i + 2) = (terms i).headD 0 := by
  have len (k : ℕ) : (terms k).length = k+2 := by induction k <;> simp_all [terms]
  simp only [a, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse' (j := 2) (by rw [len]; omega)]
  cases i <;> simp [terms]

theorem x_step (i : ℕ) : (terms (i+1)).headD 0 = OMA.S_oeis_a354727_c2.next (terms i) := rfl

theorem shared {d m n : ℕ} (hd : 1 < d) (hm : d ∣ m) (hn : d ∣ n) (hp : 0 < m) :
    1 < Nat.gcd m n :=
  lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp) (Nat.dvd_gcd hm hn))

-- Adapted from @csjune (different gcd condition and initial pair).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe2c8b74d5db61135e73ce200ab54549c41d3861/reductions/oeis-a354575.R1.H2.R1.lean#L8-L72 (via LTS Wiki)
private theorem step_spec (i : ℕ) (hh : 1 < (terms i).headD 0) :
    0 < (terms (i+1)).headD 0 ∧ (terms (i+1)).headD 0 ∉ terms i ∧
    1 < Nat.gcd ((terms (i+1)).headD 0) ((terms i).headD 0) ∧
    ((terms (i+1)).headD 0 : ℤ) - (terms i).headD 0 ∉ diffs (terms i) := by
  let L := terms i
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m ((terms i).headD 0) ∧
    (m : ℤ) - (terms i).headD 0 ∉ diffs L}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  obtain ⟨A, hA⟩ := L.toFinset.finite_toSet.bddAbove
  obtain ⟨D, hD⟩ := (diffs L).toFinset.finite_toSet.bddAbove
  let m := (A + (terms i).headD 0 + D.toNat + 1) * (terms i).headD 0
  have hb : A + (terms i).headD 0 + D.toNat + 1 ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨m, by omega, ?_, shared hh (dvd_mul_left _ _) dvd_rfl (by omega), ?_⟩
  · intro h
    have := hA (List.mem_toFinset.mpr h)
    omega
  · intro h
    have := hD (List.mem_toFinset.mpr h)
    omega

theorem large (i : ℕ) : 1 < (terms i).headD 0 := by
  induction i with
  | zero => exact Nat.lt_succ_self 1
  | succ i ih =>
    obtain ⟨hp, -, hg, -⟩ := step_spec i ih
    exact lt_of_lt_of_le hg (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))

theorem history (m i : ℕ) : m ∈ terms i ↔ m = 1 ∨ ∃ j ≤ i, (terms j).headD 0 = m := by
  induction i with
  | zero => simp [terms, or_comm, eq_comm]
  | succ i ih =>
    rw [terms, List.mem_cons, ih, ← x_step]
    constructor
    · rintro (h | h | ⟨j,hj,he⟩)
      · exact Or.inr ⟨i+1,le_rfl,h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, he⟩
    · rintro (h | ⟨j,hj,he⟩)
      · exact Or.inr (Or.inl h)
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact Or.inl he.symm
      · exact Or.inr (Or.inr ⟨j, by omega, he⟩)

theorem distinct {i j : ℕ} (h : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  exact (step_spec k (large k)).2.1 ((history _ k).mpr (Or.inr ⟨i, by omega, he⟩))

theorem inj : Function.Injective (fun i => (terms i).headD 0) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct h he).elim
  · exact h
  · exact (distinct h he.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe2c8b74d5db61135e73ce200ab54549c41d3861/proofs/oeis-a354575.R1.H2.R1.H1.lean#L8-L24 (via LTS Wiki)
private theorem diff_is_edge {d : ℤ} {n : ℕ} (hd : d ∈ diffs (terms n)) :
    d = 1 ∨ ∃ i < n, d = ((terms (i+1)).headD 0 : ℤ) - (terms i).headD 0 := by
  induction n with
  | zero =>
    change d ∈ [(1 : ℤ)] at hd
    simpa using hd
  | succ n ih =>
    have hn : terms n ≠ [] := by cases n <;> simp [terms]
    have aux (m : ℕ) (l : List ℕ) (h : l ≠ []) :
        diffs (m :: l) = ((m : ℤ) - l.headD 0) :: diffs l := by
      cases l with
      | nil => contradiction
      | cons => rfl
    rw [terms, aux _ _ hn, List.mem_cons, ← x_step] at hd
    rcases hd with h | h
    · exact Or.inr ⟨n,by omega,h⟩
    rcases ih h with h | ⟨i,hi,he⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,he⟩

/-- If an unused smaller choice is skipped, its signed step appeared previously. -/
theorem prior {i t : ℕ} (ht : 1 < t) (lt : t < (terms (i+1)).headD 0)
    (hg : 1 < Nat.gcd t ((terms i).headD 0))
    (fresh : ∀ k ≤ i, (terms k).headD 0 ≠ t) :
    (t : ℤ) - (terms i).headD 0 = 1 ∨
      ∃ j < i, (t : ℤ) - (terms i).headD 0 = ((terms (j+1)).headD 0 : ℤ) - (terms j).headD 0 := by
  apply diff_is_edge
  by_contra hf
  have ha : t ∉ terms i := by
    intro h
    rcases (history _ _).mp h with rfl | ⟨k,hk,he⟩
    · omega
    exact fresh _ hk he
  apply Nat.not_le.mpr lt
  exact Nat.sInf_le ⟨by omega, ha, hg, hf⟩

/-- For a missed multiple, each visit not covered by the low sources,
the first 12m indices or the small successors gives a large earlier drop. -/
theorem separator {p m N B : ℕ} (hm : 1 < m) (hp : 1 < p) (hd : p ∣ m)
    (hB : ((range N).filter (fun i => 4 * (terms i).headD 0 ≤ 3*i)).card +
      ((range N).filter (fun i => 2*i < 3 * ((terms i).headD 0 - (terms (i+1)).headD 0))).card ≤ B)
    (miss : m ∉ (range N).image (fun i => (terms i).headD 0)) :
    (((range N).image (fun i => (terms i).headD 0)).filter (fun v => p ∣ v)).card ≤ B + 13*m := by
  let L := (range N).filter (fun i => 4 * (terms i).headD 0 ≤ 3*i)
  let D := (range N).filter (fun i => 2*i < 3 * ((terms i).headD 0 - (terms (i+1)).headD 0))
  change L.card + D.card ≤ B at hB
  let short := (range N).filter fun i => (terms (i+1)).headD 0 ≤ m
  let exc := short ∪ range (12*m)
  have hs : short.card ≤ m := by
    have hf : Function.Injective (fun i => (terms (i+1)).headD 0 - 1) := by
      intro i j he
      change (terms (i+1)).headD 0 - 1 = (terms (j+1)).headD 0 - 1 at he
      have h₁ : 1 < (terms (i+1)).headD 0 := large (i+1)
      have h₂ : 1 < (terms (j+1)).headD 0 := large (j+1)
      exact Nat.succ.inj (inj (show (terms (i+1)).headD 0 = (terms (j+1)).headD 0 by omega))
    have hsub : short.image (fun i => (terms (i+1)).headD 0 - 1) ⊆ range m := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hf, card_range] at hc
    exact hc
  let g := fun j => m + ((terms j).headD 0 - (terms (j+1)).headD 0)
  have sub : (((range N).image (fun i => (terms i).headD 0)).filter (fun v => p ∣ v)) ⊆
      (L.image (fun i => (terms i).headD 0) ∪ D.image g) ∪
        exc.image (fun i => (terms i).headD 0) := by
    intro v hv
    obtain ⟨hv,hp'⟩ := mem_filter.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases hy : (terms (i+1)).headD 0 ≤ m
    · exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _ (mem_filter.mpr ⟨hi,hy⟩)))
    by_cases hstart : i < 12*m
    · exact mem_union_right _ (mem_image_of_mem _ (mem_union_right _ (mem_range.mpr hstart)))
    apply mem_union_left
    by_cases hx : 4 * (terms i).headD 0 ≤ 3*i
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩))
    apply mem_union_right
    have hn := mem_range.mp hi
    have hf : ∀ k ≤ i, (terms k).headD 0 ≠ m := by
      intro k hk he
      exact miss (mem_image.mpr ⟨k,mem_range.mpr (by omega),he⟩)
    obtain he | ⟨j,hj,he⟩ := prior hm (by omega : m < (terms (i+1)).headD 0)
      (shared hp hd hp' (by omega)) hf
    · omega
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by unfold g; omega⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  have hu := card_union_le (L.image (fun i => (terms i).headD 0)) (D.image g)
  have h₁ : (L.image (fun i => (terms i).headD 0)).card ≤ L.card := card_image_le
  have h₂ : (D.image g).card ≤ D.card := card_image_le
  have h₃ : (exc.image (fun i => (terms i).headD 0)).card ≤ exc.card := card_image_le
  have hexc : exc.card ≤ short.card + 12*m := by
    simpa only [card_range] using card_union_le short (range (12*m))
  omega

/-- A finite test using only even sources. First force 2m,4m,... into the prefix, then use
the column of m itself. No distribution hypothesis on any prime is needed. -/
theorem finite_test {m N B : ℕ} (hm : 1 < m)
    (hB : ((range N).filter (fun i => 4 * (terms i).headD 0 ≤ 3*i)).card +
      ((range N).filter (fun i => 2*i < 3 * ((terms i).headD 0 - (terms (i+1)).headD 0))).card ≤ B)
    (hE : B + 26*m*(B + 13*m + 1) <
      (((range N).image (fun i => (terms i).headD 0)).filter (fun v => 2 ∣ v)).card) :
    m ∈ (range N).image (fun i => (terms i).headD 0) := by
  let L := B + 13*m + 1
  have hE' : B + 26*m*L <
      (((range N).image (fun i => (terms i).headD 0)).filter (fun v => 2 ∣ v)).card := hE
  let g := fun k : ℕ => 2*m*(k+1)
  have hi : Function.Injective g := by
    intro i j he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (show 0 < 2*m by omega) he)
  have hs : (range L).image g ⊆
      (((range N).image (fun i => (terms i).headD 0)).filter (fun v => m ∣ v)) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    have ht : g k ≤ 2*m*L := Nat.mul_le_mul_left _ (mem_range.mp hk)
    have hgt : 1 < g k := by unfold g; nlinarith
    have h2 : 2 ∣ g k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hd : m ∣ g k := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine mem_filter.mpr ⟨?_,hd⟩
    by_contra h
    have := separator hgt (by decide : 1 < 2) h2 hB h
    have hu : 13*g k ≤ 26*m*L := by nlinarith
    omega
  have hbound := card_le_card hs
  rw [card_image_of_injective _ hi, card_range] at hbound
  by_contra h
  have := separator hm hm dvd_rfl hB h
  unfold L at hbound
  omega

/-- Below 3N/2 there are at most 3N/4 + 1 odd slots. -/
theorem even_count {N : ℕ}
    (ht : 8 * ((range N).filter (fun i => 3*N < 2 * (terms i).headD 0)).card ≤ N) :
    N ≤ 8 * (((range N).image (fun i => (terms i).headD 0)).filter (fun v => 2 ∣ v)).card + 8 := by
  let V := (range N).image (fun i => (terms i).headD 0)
  let E := V.filter (fun v => 2 ∣ v)
  let T := (range N).filter (fun i => 3*N < 2 * (terms i).headD 0)
  let O := (range (3*N/4+1)).image (fun i => 2*i+1)
  change 8 * T.card ≤ N at ht
  change N ≤ 8 * E.card + 8
  have hv : V.card = N := by
    unfold V
    rw [card_image_of_injective _ inj, card_range]
  have sub : V ⊆ (E ∪ O) ∪ T.image (fun i => (terms i).headD 0) := by
    intro v h
    by_cases he : 2 ∣ v
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,he⟩))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    by_cases ht' : 3*N < 2 * (terms i).headD 0
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,ht'⟩))
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(terms i).headD 0 / 2, mem_range.mpr (by omega), by omega⟩))
  have hu := (card_le_card sub).trans (card_union_le _ _)
  have h₁ := card_union_le E O
  have h₂ : O.card ≤ 3*N/4+1 := card_image_le.trans (le_of_eq (card_range _))
  have h₃ : (T.image (fun i => (terms i).headD 0)).card ≤ T.card := card_image_le
  omega

/-- Choose a common prefix where the two exceptional sets are small
and the odd-slot count gives enough even sources for the finite test. -/
theorem hit (h₁ : H1) (h₂ : H2) (h₃ : H3) {m : ℕ} (hm : 1 < m) :
    ∃ i, (terms i).headD 0 = m := by
  let C := 26*m+1
  obtain ⟨P,hP⟩ := h₁ (32*C)
  obtain ⟨Q,hQ⟩ := h₂ (32*C)
  obtain ⟨N,hN,hT⟩ := h₃ (P+Q+16*(26*m*(13*m+1)+1)+1)
  have hL := hP N (by omega)
  have hD := hQ N (by omega)
  simp only [x_eq] at hL hD hT
  have hE := even_count hT
  let L := ((range N).filter (fun i => 4 * (terms i).headD 0 ≤ 3*i)).card
  let D := ((range N).filter (fun i => 2*i < 3 * ((terms i).headD 0 - (terms (i+1)).headD 0))).card
  change 32*C*L ≤ N at hL
  change 32*C*D ≤ N at hD
  have hcost : 16*C*(L+D) ≤ N := by nlinarith
  have hsize : L+D + 26*m*(L+D + 13*m + 1) <
      (((range N).image (fun i => (terms i).headD 0)).filter (fun v => 2 ∣ v)).card := by
    unfold C at hcost
    nlinarith
  obtain ⟨i,_,he⟩ := mem_image.mp (finite_test (B := L+D) hm le_rfl hsize)
  exact ⟨i,he⟩

-- The final BijOn conversion is adapted from @YutaViriato's R1, lines 193–228.
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354727_c2.main := by
  intro hv hd ht
  have h₁ : a 1 = 1 := rfl
  have split (t : ℕ) (ht : 1 ≤ t) : t = 1 ∨ ∃ k, t = k+2 := by
    by_cases he : t = 1
    · exact Or.inl he
    exact Or.inr ⟨t-2, by omega⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain rfl|⟨k,rfl⟩ := split n hn
    · omega
    rw [x_eq]
    exact (large k).le
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain rfl|⟨k,rfl⟩ := split i hi
    · obtain rfl|⟨l,rfl⟩ := split j hj
      · rfl
      rw [x_eq] at he
      have := large l
      omega
    obtain rfl|⟨l,rfl⟩ := split j hj
    · rw [x_eq] at he
      have := large k
      omega
    rw [x_eq,x_eq] at he
    rw [inj he]
  · intro m hm
    change 1 ≤ m at hm
    rcases Nat.eq_or_lt_of_le hm with rfl | h
    · exact ⟨1,show 1 ≤ (1 : ℕ) from le_rfl,h₁⟩
    obtain ⟨i,he⟩ := hit hv hd ht h
    exact ⟨i+2,show 1 ≤ i+2 by omega,(x_eq i).trans he⟩

end OMA.R_oeis_a354727_c2_R2
