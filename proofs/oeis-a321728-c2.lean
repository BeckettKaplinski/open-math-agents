import OMAStatements.S_oeis_a321728_c2

open Finset

namespace SectionProof

variable {V : Type} {s : Finset V} {d : V → ℕ}
  {M : V → V → ℕ} {v i j : V}

def Fits (s : Finset V) (d : V → ℕ) (M : V → V → ℕ) : Prop :=
  (∀ x y, M x y ≤ 1) ∧ (∀ x ∈ s, ∑ y ∈ s, M x y = d x) ∧
    (∀ y ∈ s, ∑ x ∈ s, M x y = d y)

def overlap (s : Finset V) (v : V) (M : V → V → ℕ) :=
  ∑ x ∈ s, M v x * M x v

lemma bounded (h : Fits s d M) : overlap s v M ≤ s.card := by
  calc
    _ ≤ ∑ _x ∈ s, 1 := sum_le_sum fun x _ => by
      simpa using Nat.mul_le_mul (h.1 v x) (h.1 x v)
    _ = _ := by simp

lemma reverseEntry {f g : V → ℕ} (h : (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x)
    (hi : i ∈ s) (hlt : g i < f i) : ∃ j ∈ s, f j < g j := by
  by_contra! hn
  exact (not_lt_of_ge h) (sum_lt_sum hn ⟨i, hi, hlt⟩)

variable [DecidableEq V]

lemma twoEntries (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i)
    (f g : V → ℕ) (pair : f i + f j = g i + g j)
    (rest : ∀ x, x ≠ i → x ≠ j → f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  have hj' := mem_erase.mpr ⟨ne, hj⟩
  have he : ∑ x ∈ (s.erase i).erase j, f x = ∑ x ∈ (s.erase i).erase j, g x :=
    sum_congr rfl fun x hx => rest x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
  rw [← add_sum_erase s f hi, ← add_sum_erase s g hi,
    ← add_sum_erase _ f hj', ← add_sum_erase _ g hj', ← add_assoc, ← add_assoc, pair, he]

/-- Switch a checkerboard in rows v,w and columns i,j. Neither column is v. -/
lemma improve (h : Fits s d M) (hv : v ∈ s) (hi : i ∈ s) (hj : j ∈ s)
    (a : M i v < M v i) (b : M v j < M j v) (le : d i ≤ d j) :
    ∃ N, Fits s d N ∧ overlap s v M < overlap s v N := by
  have iv : i ≠ v := by rintro rfl; omega
  have jv : j ≠ v := by rintro rfl; omega
  have ji : j ≠ i := by rintro rfl; omega
  have ai := h.1 v i
  have bj := h.1 j v
  have hc : (∑ x ∈ s, M x i) ≤ ∑ x ∈ s, M x j := by
    rw [h.2.2 i hi, h.2.2 j hj]; exact le
  obtain ⟨w, hw, c⟩ := reverseEntry hc hv (by omega)
  have cw := h.1 w j
  have wv : w ≠ v := by rintro rfl; omega
  have e₁ : M v i = 1 := by omega
  have e₂ : M v j = 0 := by omega
  have e₃ : M w i = 0 := by omega
  have e₄ : M w j = 1 := by omega
  let N := fun x y =>
    if x = v then (if y = i then 0 else if y = j then 1 else M x y)
    else if x = w then (if y = i then 1 else if y = j then 0 else M x y)
    else M x y
  refine ⟨N, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    unfold N
    split_ifs <;> first | exact h.1 x y | decide
  · intro x hx
    rw [← h.2.1 x hx]
    apply twoEntries hi hj ji
    · by_cases xv : x = v
      · subst x; simp [N, ji, e₁, e₂]
      by_cases xw : x = w
      · subst x; simp [N, ji, wv, e₃, e₄]
      simp [N, xv, xw]
    · intro y yi yj
      simp [N, yi, yj]
  · intro y hy
    rw [← h.2.2 y hy]
    apply twoEntries hv hw wv
    · by_cases yi : y = i
      · subst y; simp [N, wv, e₁, e₃]
      by_cases yj : y = j
      · subst y; simp [N, ji, wv, e₂, e₄]
      simp [N, yi, yj, wv]
    · intro x xv xw
      simp [N, xv, xw]
  · have col : ∀ x, N x v = M x v := by
      intro x; simp [N, Ne.symm iv, Ne.symm jv]
    have z : M i v = 0 := by omega
    have o : M j v = 1 := by omega
    unfold overlap
    apply sum_lt_sum
    · intro x _
      rw [col]
      by_cases xi : x = i
      · subst x; simp [z]
      by_cases xj : x = j
      · subst x; simp [e₂]
      simp [N, xi, xj]
    · exact ⟨j, hj, by rw [col]; simp [N, ji, e₂, o]⟩

lemma align (h : Fits s d M) (hv : v ∈ s) :
    ∃ A, Fits s d A ∧ ∀ x ∈ s, A v x = A x v := by
  classical
  let P := fun k => ∃ A, Fits s d A ∧ overlap s v A = k
  have init : P (overlap s v M) := ⟨M, h, rfl⟩
  obtain ⟨A, ha, top⟩ := Nat.findGreatest_spec (bounded h) init
  have optimal : ∀ B, Fits s d B → overlap s v B ≤ overlap s v A := by
    intro B hb
    rw [top]
    exact Nat.le_findGreatest (bounded hb) (show P _ from ⟨B, hb, rfl⟩)
  have conflict : ∀ x ∈ s, ∀ y ∈ s, A x v < A v x → A v y < A y v → False := by
    intro x hx y hy ax ay
    rcases le_total (d x) (d y) with le | le
    · obtain ⟨B, hb, lt⟩ := improve ha hv hx hy ax ay le
      exact (optimal B hb).not_gt lt
    · let T := fun i j => A j i
      have ht : Fits s d T := ⟨fun i j => ha.1 j i, ha.2.2, ha.2.1⟩
      obtain ⟨B, hb, lt⟩ := improve ht hv hy hx ay ax le
      have eq : overlap s v T = overlap s v A :=
        sum_congr rfl fun x _ => Nat.mul_comm _ _
      rw [eq] at lt
      exact (optimal B hb).not_gt lt
  refine ⟨A, ha, ?_⟩
  intro x hx
  have eq : (∑ y ∈ s, A v y) = ∑ y ∈ s, A y v :=
    (ha.2.1 v hv).trans (ha.2.2 v hv).symm
  rcases lt_trichotomy (A v x) (A x v) with lt | e | gt
  · obtain ⟨y, hy, b⟩ := reverseEntry eq.ge hx lt
    exact (conflict y hy x hx b lt).elim
  · exact e
  · obtain ⟨y, hy, b⟩ := reverseEntry eq.le hx gt
    exact (conflict x hx y hy gt b).elim

/-- Freeze one matched row and column, then symmetrize the remaining submatrix. -/
lemma symmetrize (h : Fits s d M) :
    ∃ B : V → V → ℕ, (∀ x y, B x y ≤ 1) ∧ (∀ x y, B x y = B y x) ∧
      ∀ x ∈ s, ∑ y ∈ s, B x y = d x := by
  induction s using Finset.induction_on generalizing d M with
  | empty => exact ⟨fun _ _ => 0, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨A, ha, matchV⟩ := align h (mem_insert_self v s)
    let e := fun x => ∑ y ∈ s, A x y
    have sub : Fits s e A := by
      refine ⟨ha.1, fun _ _ => rfl, ?_⟩
      intro x hx
      have hx' : x ∈ insert v s := mem_insert.mpr (Or.inr hx)
      have eq := (ha.2.2 x hx').trans (ha.2.1 x hx').symm
      rw [sum_insert hv, sum_insert hv, matchV x hx'] at eq
      exact Nat.add_left_cancel eq
    obtain ⟨B, hb, sym, rows⟩ := ih sub
    let C := fun x y => if x = v then A v y else if y = v then A v x else B x y
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x y
      unfold C
      split_ifs <;> first | apply ha.1 | apply hb
    · intro x y
      by_cases xv : x = v
      · subst x; by_cases yv : y = v <;> simp [C, yv]
      by_cases yv : y = v
      · subst y; simp [C, xv]
      simp [C, xv, yv, sym x y]
    · intro x hx
      rw [← ha.2.1 x hx]
      rcases mem_insert.mp hx with rfl | hxs
      · simp [C]
      have xv : x ≠ v := fun eq => hv (eq ▸ hxs)
      rw [sum_insert hv, sum_insert hv]
      apply congrArg₂ Nat.add
      · simpa [C, xv] using matchV x hx
      · exact (sum_congr rfl (fun y hy => show C x y = B x y by
          have yv : y ≠ v := fun eq => hv (eq ▸ hy)
          simp [C, xv, yv])).trans (rows x hxs)

end SectionProof

open OMA.S_oeis_a321728_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a321728_c2.main := by
  classical
  intro n
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  apply not_congr
  constructor
  · rintro ⟨M, binary, rows, cols⟩
    have h : SectionProof.Fits univ (part p) M :=
      ⟨binary, fun i _ => rows i, fun j _ => cols j⟩
    obtain ⟨B, hb, sym, deg⟩ := SectionProof.symmetrize h
    exact ⟨B, hb, sym, fun i => deg i (mem_univ _)⟩
  · rintro ⟨A, binary, sym, deg⟩
    refine ⟨A, binary, deg, fun j => ?_⟩
    rw [← deg j]
    exact sum_congr rfl fun i _ => sym i j
