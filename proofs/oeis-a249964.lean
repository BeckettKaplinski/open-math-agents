import OMAStatements.S_oeis_a249964
import Mathlib

/-!
# Nine-letter arrays with four six-letter window constraints

This proves Barker's formulas for Hardin's A249964, https://oeis.org/A249964.
The native comparison of a pair maximum to the infimum over the other four
positions is equivalent to a tied split into two lower and four upper entries.
We adapt the six-entry criterion from A249963 and the ranked-transfer argument
from A250392 (#32394). The four window masks on nine positions are checked
independently, and the generating function begins with a(1).
-/

namespace Six964
def zCount (n : ℕ) : ℤ := OMA.S_oeis_a249964.a n
end Six964

/-! Six-entry threshold criterion from the proof of OEIS A249963. -/

namespace Six964
open Finset

/-! ### The window condition -/

/-- The condition of the statement on 6 values (without the bound on `v`). -/
def Cy (y : Fin 6 → ℕ) : Prop :=
  ∃ S ∈ (univ : Finset (Fin 6)).powersetCard 2, ∃ v, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
    (∀ t ∉ S, v ≤ y t) ∧ (∃ t ∉ S, y t = v)

theorem cy_to (y : Fin 6 → ℕ) (h : Cy y) (w : ℕ) : (univ.filter (fun t => y t ≤ w)).card ≠ 2 := by
  obtain ⟨S, hS, v, h1, ⟨s, hs, hsv⟩, h3, ⟨t0, ht0, ht0v⟩⟩ := h
  have hc : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
  by_cases hw : w < v
  · have hsub : univ.filter (fun t => y t ≤ w) ⊆ S.erase s := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htS : t ∈ S := by
        by_contra hn
        have := h3 t hn
        omega
      refine Finset.mem_erase.2 ⟨?_, htS⟩
      rintro rfl
      omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hs, hc] at h1'
    omega
  · have hsub : insert t0 S ⊆ univ.filter (fun t => y t ≤ w) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · have := h1 t ht'
        omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ht0, hc] at h1'
    omega

theorem cy_of (y : Fin 6 → ℕ) (h : ∀ w : ℕ, (univ.filter (fun t => y t ≤ w)).card ≠ 2) :
    Cy y := by
  set U := univ.filter (fun s => 2 ≤ (univ.filter (fun t => y t ≤ y s)).card) with hU
  have hUne : U.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image (univ : Finset (Fin 6)) y Finset.univ_nonempty
    refine ⟨m, ?_⟩
    rw [hU, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : univ.filter (fun t => y t ≤ y m) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      exact hm t (Finset.mem_univ t)
    rw [this]
    simp
  obtain ⟨s, hsU, hmin⟩ := Finset.exists_min_image U y hUne
  have hs2 : 2 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    rw [hU, Finset.mem_filter] at hsU
    exact hsU.2
  have hs3 : 3 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    have := h (y s)
    omega
  set L := univ.filter (fun t => y t < y s) with hL
  set E := univ.filter (fun t => y t = y s) with hE
  have hLc : L.card ≤ 1 := by
    by_cases hLne : L.Nonempty
    · obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image L y hLne
      have hyl : y l < y s := by
        rw [hL, Finset.mem_filter] at hl
        exact hl.2
      have hlU : l ∉ U := by
        intro hlU
        have := hmin l hlU
        omega
      have hcl : (univ.filter (fun t => y t ≤ y l)).card ≤ 1 := by
        rw [hU, Finset.mem_filter] at hlU
        have : ¬ 2 ≤ (univ.filter (fun t => y t ≤ y l)).card :=
          fun h2 => hlU ⟨Finset.mem_univ _, h2⟩
        omega
      have hsub : L ⊆ univ.filter (fun t => y t ≤ y l) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlmax t ht
      exact le_trans (Finset.card_le_card hsub) hcl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hLne]
      simp
  have hsplit : (univ.filter (fun t => y t ≤ y s)) ⊆ L ∪ E := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_union, hL, hE, Finset.mem_filter, Finset.mem_filter]
    rcases Nat.lt_or_ge (y t) (y s) with h' | h'
    · exact Or.inl ⟨Finset.mem_univ _, h'⟩
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  have hcard := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le L E)
  have hsE : s ∈ E := by
    rw [hE, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hnotL : ∀ t, ¬ y t < y s → t ∉ L := by
    intro t ht htL
    rw [hL, Finset.mem_filter] at htL
    exact ht htL.2
  rcases Nat.lt_or_ge 0 L.card with hpos | hzero
  · -- one value below `y s`
    obtain ⟨l, hLl⟩ := Finset.card_eq_one.1 (by omega : L.card = 1)
    have hlL : l ∈ L := by rw [hLl]; exact Finset.mem_singleton_self l
    have hyl : y l < y s := by
      rw [hL, Finset.mem_filter] at hlL
      exact hlL.2
    have hE1 : 1 ≤ (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (E.erase s).card)
    have hes : e ≠ s := (Finset.mem_erase.1 he).1
    have hye : y e = y s := by
      have := (Finset.mem_erase.1 he).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hls : l ≠ s := by
      rintro rfl
      omega
    refine ⟨{l, s}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e, ?_, hye⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hls⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · rw [Finset.mem_singleton.1 ht']
    · intro t ht
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLl, Finset.mem_singleton] at htL
      apply ht
      rw [htL]
      exact Finset.mem_insert_self l {s}
    · intro he'
      rcases Finset.mem_insert.1 he' with rfl | he''
      · omega
      · exact hes (Finset.mem_singleton.1 he'')
  · -- no value below `y s`
    have hL0 : L.card = 0 := by omega
    have hE3 : 3 ≤ E.card := by omega
    have hE2 : 1 < (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hE2
    have he1s : e1 ≠ s := (Finset.mem_erase.1 he1).1
    have he2s : e2 ≠ s := (Finset.mem_erase.1 he2).1
    have hye1 : y e1 = y s := by
      have := (Finset.mem_erase.1 he1).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hye2 : y e2 = y s := by
      have := (Finset.mem_erase.1 he2).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hLempty : L = ∅ := Finset.card_eq_zero.1 hL0
    refine ⟨{s, e1}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e2, ?_, hye2⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair he1s.symm⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact le_rfl
      · rw [Finset.mem_singleton.1 ht', hye1]
    · intro t _
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLempty] at htL
      exact Finset.notMem_empty t htL
    · intro he'
      rcases Finset.mem_insert.1 he' with h' | h'
      · exact he2s h'
      · exact he12 (Finset.mem_singleton.1 h').symm

theorem window_iff (y : Fin 6 → ℕ) :
    Cy y ↔ ∀ v : ℕ, (univ.filter (fun t => y t ≤ v)).card ≠ 2 :=
  ⟨cy_to y, cy_of y⟩

/-! ### Negated window condition as a condition on consecutive strict threshold counts -/

theorem not_cy_iff (y : Fin 6 → ℕ) :
    ¬ Cy y ↔ ∀ v : ℕ, ¬ ((univ.filter (fun t => y t < v)).card ≤ 1 ∧
      3 ≤ (univ.filter (fun t => y t < v + 1)).card) := by
  rw [window_iff, not_forall]
  simp only [ne_eq, not_not]
  constructor
  · rintro ⟨w, hw⟩ v ⟨h1, h3⟩
    rcases Nat.lt_or_ge w v with h | h
    · have hsub : univ.filter (fun t => y t ≤ w) ⊆ univ.filter (fun t => y t < v) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
    · have hsub : univ.filter (fun t => y t < v + 1) ⊆ univ.filter (fun t => y t ≤ w) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
  · intro h
    by_contra hne
    simp only [not_exists] at hne
    have key : ∀ v, (univ.filter (fun t => y t < v)).card ≤ 1 := by
      intro v
      induction v with
      | zero => simp
      | succ v ih =>
        have h1 := h v
        have h2 := hne v
        have e : univ.filter (fun t => y t < v + 1) = univ.filter (fun t => y t ≤ v) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [e] at h1 ⊢
        by_contra hc
        exact h1 ⟨ih, by omega⟩
    have hall : univ.filter (fun t => y t < univ.sup y + 1) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      have := Finset.le_sup (f := y) (Finset.mem_univ t)
      omega
    have := key (univ.sup y + 1)
    rw [hall] at this
    simp at this

end Six964

namespace Six964
open Finset OMA.S_oeis_a249964

/-- An attained minimum on the complement of a pair is equivalent to the subset formulation. -/
theorem maxPair_iff_cy (w : Fin 6 → ℕ) : MaxPairEqMinRest w ↔ Cy w := by
  classical
  constructor
  · rintro ⟨i, j, hij, h⟩
    let v := max (w i) (w j)
    change (v : WithTop ℕ) = _ at h
    have lower (t : Fin 6) (ht : t ∉ ({i,j} : Finset (Fin 6))) : v ≤ w t := by
      have h' : (v : WithTop ℕ) ≤ (w t : WithTop ℕ) := h.le.trans <|
        Finset.inf_le (f := fun k => (w k : WithTop ℕ)) (mem_compl.mpr ht)
      exact_mod_cast h'
    refine ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩, v, ?_, ?_, lower, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact le_max_left _ _
      · exact (mem_singleton.mp ht) ▸ le_max_right _ _
    · rcases le_total (w i) (w j) with hij' | hji'
      · exact ⟨j, by simp, (max_eq_right hij').symm⟩
      · exact ⟨i, by simp, (max_eq_left hji').symm⟩
    · by_contra! hn
      have hplus : ((v+1 : ℕ) : WithTop ℕ) ≤ v := by
        rw [h]
        apply Finset.le_inf
        intro t ht
        have ht' := mem_compl.mp ht
        have hlow := lower t ht'
        have hne := hn t ht'
        exact_mod_cast (show v+1 ≤ w t by omega)
      have : v+1 ≤ v := by exact_mod_cast hplus
      omega
  · rintro ⟨S,hS,v,hlo,⟨t,ht,het⟩,hhi,⟨k,hk,hek⟩⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hS).2
    have hv : max (w i) (w j) = v := by
      have h₁ := hlo i (by simp)
      have h₂ := hlo j (by simp)
      rcases mem_insert.mp ht with rfl | ht
      · omega
      · rw [mem_singleton.mp ht] at het
        omega
    refine ⟨i,j,hij,?_⟩
    rw [hv]
    refine le_antisymm (Finset.le_inf fun t ht => WithTop.coe_le_coe.mpr (hhi t (mem_compl.mp ht))) ?_
    rw [← hek]
    exact Finset.inf_le (f := fun t => (w t : WithTop ℕ)) (mem_compl.mpr hk)

end Six964

/-!
The nine-position threshold-chain recursion is adapted from A250062 (PR #32716)
and A250392 (PR #32394), following the A250391 and A250064 proofs.
-/

namespace Six964
open OMA.S_oeis_a249964 Finset

/-! ### Strict threshold sets -/

/-- Entry `k` of a set of positions (`false` past the end). -/
def fget (f : Fin 9 → Bool) (k : ℕ) : Bool := if h : k < 9 then f ⟨k, h⟩ else false

/-- Number of positions of window `i` lying in the set `f`. -/
def cntW (f : Fin 9 → Bool) (i : ℕ) : ℕ :=
  (univ.filter (fun t : Fin 6 => fget f (i + t) = true)).card

/-- Two consecutive strict threshold sets: no window goes from at most one position to at least
three positions. -/
def Comp (S T : Fin 9 → Bool) : Prop := ∀ i < (4 : ℕ), ¬ (cntW S i ≤ 1 ∧ 3 ≤ cntW T i)

instance decComp (S T : Fin 9 → Bool) : Decidable (Comp S T) := by
  unfold Comp
  infer_instance

/-- The positions where `x` is below `v`. -/
def Lt {n : ℕ} (x : Fin 9 → Fin (n + 1)) (v : ℕ) : Fin 9 → Bool :=
  fun p => decide ((x p : ℕ) < v)

theorem cnt_univ : ∀ i < (4 : ℕ), cntW (fun _ => true) i = 6 := by
  decide

theorem good_iff {n : ℕ} (x : Fin 9 → Fin (n + 1)) :
    (∀ i : Fin 4, ¬ MaxPairEqMinRest (window x i)) ↔ ∀ v ≤ n, Comp (Lt x v) (Lt x (v + 1)) := by
  have step2 (i : Fin 4) (v : ℕ) :
      (univ.filter (fun t : Fin 6 => window x i t < v)).card = cntW (Lt x v) i.val := by
    unfold cntW
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : i.val+t.val < 9 := by have := i.isLt; have := t.isLt; omega
    unfold window fget Lt
    rw [dif_pos ht,decide_eq_true_iff]
  have hfull : ∀ w, n < w → Lt x w = fun _ => true := by
    intro w hw
    funext p
    unfold Lt
    have := (x p).isLt
    simp only [decide_eq_true_iff]
    omega
  constructor
  · intro h v _ i hi
    let j : Fin 4 := ⟨i,hi⟩
    have hcy : ¬ Cy (window x j) := fun hc => h j ((maxPair_iff_cy _).2 hc)
    simpa only [step2 j v, step2 j (v+1)] using (not_cy_iff _).1 hcy v
  · intro h i hm
    have hn : ¬ Cy (window x i) := by
      apply (not_cy_iff _).2
      intro v
      rw [step2 i v,step2 i (v+1)]
      by_cases hv : v ≤ n
      · exact h v hv i i.isLt
      · rw [hfull v (by omega),cnt_univ i i.isLt]
        omega
    exact hn ((maxPair_iff_cy _).1 hm)

/-! ### Chains of strict threshold sets -/

/-- Arrays with entries in `0..n` whose consecutive strict threshold sets are compatible, with
`Lt x n ⊆ T` and `Lt x n` compatible with `T`. -/
noncomputable def M (n : ℕ) (T : Fin 9 → Bool) : ℕ := by
  classical
  exact ((univ : Finset (Fin 9 → Fin (n + 1))).filter
    (fun x => (∀ p, Lt x n p = true → T p = true) ∧ (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧
      Comp (Lt x n) T)).card

theorem Lt_zero {n : ℕ} (x : Fin 9 → Fin (n + 1)) : Lt x 0 = fun _ => false := by
  funext p
  unfold Lt
  simp

theorem M_zero (T : Fin 9 → Bool) : M 0 T = if Comp (fun _ => false) T then 1 else 0 := by
  classical
  unfold M
  split_ifs with h
  · rw [Finset.filter_true_of_mem]
    · simp
    · intro x _
      refine ⟨fun p hp => ?_, fun v hv => absurd hv (Nat.not_lt_zero _), ?_⟩
      · rw [Lt_zero] at hp
        exact absurd hp (by simp)
      · rw [Lt_zero]
        exact h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply h
    rw [← Lt_zero x]
    exact hx.2.2

/-- Restriction of an array with entries in `0..n+1` to entries in `0..n`. -/
def lower {n : ℕ} (x : Fin 9 → Fin (n + 2)) : Fin 9 → Fin (n + 1) :=
  fun p => ⟨min (x p : ℕ) n, by omega⟩

/-- Extension of an array with entries in `0..n` by the top value `n + 1` outside `S`. -/
def raise {n : ℕ} (S : Fin 9 → Bool) (x : Fin 9 → Fin (n + 1)) : Fin 9 → Fin (n + 2) :=
  fun p => if S p = true then ⟨x p, by omega⟩ else ⟨n + 1, by omega⟩

theorem Lt_lower {n : ℕ} (x : Fin 9 → Fin (n + 2)) (v : ℕ) (hv : v ≤ n) :
    Lt (lower x) v = Lt x v := by
  funext p
  show decide (min (x p : ℕ) n < v) = decide ((x p : ℕ) < v)
  rw [decide_eq_decide]
  constructor <;> intro h <;> omega

theorem raise_val {n : ℕ} (S : Fin 9 → Bool) (x : Fin 9 → Fin (n + 1)) (p : Fin 9) :
    ((raise S x p : Fin (n + 2)) : ℕ) = if S p = true then (x p : ℕ) else n + 1 := by
  unfold raise
  split_ifs <;> rfl

theorem M_succ (n : ℕ) (T : Fin 9 → Bool) :
    M (n + 1) T = ∑ S : Fin 9 → Bool,
      if Comp S T ∧ (∀ p, S p = true → T p = true) then M n S else 0 := by
  classical
  unfold M
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Lt x (n + 1)) (t := univ)
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hS
  · apply Finset.card_bij' (fun x _ => lower x) (fun x _ => raise S x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨_, h2, _⟩, h3⟩ := hx
      refine ⟨fun p hp => ?_, fun v hv => ?_, ?_⟩
      · rw [Lt_lower x n le_rfl] at hp
        rw [← h3]
        have hp' : (x p : ℕ) < n := of_decide_eq_true hp
        exact decide_eq_true (by omega)
      · rw [Lt_lower x v (by omega), Lt_lower x (v + 1) (by omega)]
        exact h2 v (by omega)
      · rw [Lt_lower x n le_rfl, ← h3]
        exact h2 n (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2, h3⟩ := hx
      have hTS : Lt (raise S x) (n + 1) = S := by
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < n + 1) = S p
        rw [raise_val]
        by_cases hp : S p = true
        · rw [if_pos hp, hp]
          have := (x p).isLt
          exact decide_eq_true (by omega)
        · rw [if_neg hp]
          simp only [Bool.not_eq_true] at hp
          rw [hp]
          exact decide_eq_false (by omega)
      have hlow : ∀ v ≤ n, Lt (raise S x) v = Lt x v := by
        intro v hv
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < v) = decide ((x p : ℕ) < v)
        rw [raise_val]
        split_ifs with hp
        · rfl
        · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
          rw [decide_eq_decide]
          omega
      refine ⟨⟨?_, fun v hv => ?_, ?_⟩, hTS⟩
      · rw [hTS]
        exact hS.2
      · rcases Nat.lt_or_ge v n with hv' | hv'
        · rw [hlow v (by omega), hlow (v + 1) (by omega)]
          exact h2 v hv'
        · obtain rfl : v = n := by omega
          rw [hlow v le_rfl, hTS]
          exact h3
      · rw [hTS]
        exact hS.1
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨_, h3⟩ := hx
      funext p
      apply Fin.ext
      rw [raise_val]
      have hiff : S p = true ↔ (x p : ℕ) < n + 1 := by
        rw [← h3]
        exact decide_eq_true_iff
      split_ifs with hp
      · show min (x p : ℕ) n = x p
        have := hiff.1 hp
        omega
      · have : ¬ (x p : ℕ) < n + 1 := fun h => hp (hiff.2 h)
        have := (x p).isLt
        omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h1, _⟩ := hx
      funext p
      apply Fin.ext
      show min ((raise S x p : Fin (n + 2)) : ℕ) n = x p
      rw [raise_val]
      split_ifs with hp
      · have := (x p).isLt
        omega
      · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
        have := (x p).isLt
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rintro ⟨⟨h1, _, h3⟩, h4⟩
    apply hS
    rw [← h4]
    exact ⟨h3, h1⟩

/-! ### Codes -/

/-- The set of positions with code `u`: position `p` is in it iff bit `p` of `u` is set. -/
def row (u : Fin 512) : Fin 9 → Bool := fun p => Nat.testBit u.val p.val

/-- The code of a set of positions. -/
def code (f : Fin 9 → Bool) : ℕ := ∑ p : Fin 9, if f p = true then 2 ^ p.val else 0

theorem code_row : ∀ u : Fin 512, code (row u) = u.val := by
  decide +kernel

theorem row_injective : Function.Injective row := by
  intro a b h
  apply Fin.ext
  rw [← code_row a, ← code_row b, h]

theorem row_bijective : Function.Bijective row := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨row_injective, by simp⟩

/-- Number of set bits among the low 9 bits. -/
def pcb (m : ℕ) : ℕ :=
  m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2 + m / 64 % 2 + m / 128 % 2 + m / 256 % 2

theorem cnt_row : ∀ u : Fin 512, cntW (row u) 0 = pcb (u.val &&& 63) ∧
    cntW (row u) 1 = pcb (u.val &&& 126) ∧
    cntW (row u) 2 = pcb (u.val &&& 252) ∧
    cntW (row u) 3 = pcb (u.val &&& 504) := by
  decide +kernel

def compc (s t : ℕ) : Bool :=
  decide (¬ (pcb (s &&& 63) ≤ 1 ∧ 3 ≤ pcb (t &&& 63)) ∧
    ¬ (pcb (s &&& 126) ≤ 1 ∧ 3 ≤ pcb (t &&& 126)) ∧
    ¬ (pcb (s &&& 252) ≤ 1 ∧ 3 ≤ pcb (t &&& 252)) ∧
    ¬ (pcb (s &&& 504) ≤ 1 ∧ 3 ≤ pcb (t &&& 504)))

theorem forall_lt_nw (P : ℕ → Prop) : (∀ i < (4 : ℕ), P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    interval_cases i <;> assumption

theorem compc_iff (s t : Fin 512) : Comp (row s) (row t) ↔ compc s.val t.val = true := by
  obtain ⟨a0,a1,a2,a3⟩ := cnt_row s
  obtain ⟨b0,b1,b2,b3⟩ := cnt_row t
  unfold Comp compc
  refine (forall_lt_nw _).trans ?_
  rw [decide_eq_true_iff,a0,a1,a2,a3,b0,b1,b2,b3]

theorem sub_iff (w u : Fin 512) : (∀ p, row w p = true → row u p = true) ↔
    (w.val &&& u.val == w.val) = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 9
    · have := h ⟨i, hi⟩
      unfold row at this
      cases hw : w.val.testBit i <;> simp_all
    · have hw : w.val.testBit i = false := by
        apply Nat.testBit_eq_false_of_lt
        have h1 : (512 : ℕ) ≤ 2 ^ i := by
          calc (512 : ℕ) = 2 ^ 9 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := w.isLt
        omega
      simp [hw]
  · intro h p hp
    unfold row at hp ⊢
    rw [← h, Nat.testBit_land] at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.2

/-- The codes of the subsets of the set with code `u`. -/
def subs (u : Fin 512) : Finset (Fin 512) :=
  univ.filter (fun w : Fin 512 => (w.val &&& u.val == w.val) = true)

/-- The chain recursion on codes. -/
def G : ℕ → Fin 512 → ℕ
  | 0, u => if compc 0 u.val = true then 1 else 0
  | n + 1, u => ∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0

theorem row_zero : row 0 = fun _ => false := by
  funext p
  simp [row]

theorem M_eq_G (n : ℕ) : ∀ u : Fin 512, M n (row u) = G n u := by
  induction n with
  | zero =>
    intro u
    rw [M_zero, ← row_zero, G]
    exact if_congr (compc_iff 0 u) rfl rfl
  | succ n ih =>
    intro u
    rw [M_succ, ← row_bijective.sum_comp]
    simp only [G, subs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w]
    by_cases h1 : (w.val &&& u.val == w.val) = true
    · rw [if_pos h1]
      exact if_congr ((and_iff_left ((sub_iff w u).2 h1)).trans (compc_iff w u)) rfl rfl
    · rw [if_neg h1, if_neg (fun h => h1 ((sub_iff w u).1 h.2))]

theorem row_full : ∀ p, row 511 p = true := by
  decide

theorem a_eq_G (n : ℕ) : zCount n = (G n 511 : ℤ) := by
  classical
  have h1 : (univ.filter (fun x : Fin 9 → Fin (n + 1) => ∀ i : Fin 4, ¬ MaxPairEqMinRest (window x i))) =
      univ.filter (fun x => (∀ p, Lt x n p = true → row 511 p = true) ∧
        (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧ Comp (Lt x n) (row 511)) := by
    apply Finset.filter_congr
    intro x _
    rw [good_iff]
    have hr : row 511 = fun _ => true := funext row_full
    have hn : Lt x (n + 1) = row 511 := by
      rw [hr]
      funext p
      unfold Lt
      have := (x p).isLt
      simp only [decide_eq_true_iff]
      omega
    constructor
    · intro h
      refine ⟨fun p _ => row_full p, fun v hv => h v (by omega), ?_⟩
      rw [← hn]
      exact h n le_rfl
    · rintro ⟨_, h2, h3⟩ v hv
      rcases Nat.lt_or_ge v n with h | h
      · exact h2 v h
      · obtain rfl : v = n := by omega
        rw [hn]
        exact h3
  unfold zCount a
  rw [h1, ← M_eq_G]
  unfold M
  congr 2

/-! ### The recurrence -/

theorem G_succ (n : ℕ) (u : Fin 512) :
    G (n + 1) u = ∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0 :=
  rfl

end Six964

namespace Six964
open Finset

/-- Repeated strict transitions produce the coefficients of the binomial
expansion. A chain arriving at a state cannot have more steps than its rank. -/
theorem binomial_transfer {ι : Type*} (pred : ι → Finset ι) (rank : ι → ℕ)
    (d : ℕ) (hr : ∀ x, ∀ y ∈ pred x, rank y < rank x)
    (M : ℕ → ι → ℕ)
    (step : ∀ n x, M (n+1) x = M n x + ∑ y ∈ pred x, M n y)
    (x : ι) (hx : rank x ≤ d) :
    ∃ c : Fin (d+1) → ℤ, ∀ n : ℕ, (M n x : ℤ) = ∑ j, c j * (n.choose j.val : ℤ) := by
  classical
  let C : ℕ → ι → ℕ := Nat.rec (M 0) (fun _ prev z => ∑ y ∈ pred z, prev y)
  have cstep (k : ℕ) (z : ι) : C (k+1) z = ∑ y ∈ pred z, C k y := rfl
  have vanish (k : ℕ) (z : ι) (hk : rank z < k) : C k z = 0 := by
    induction k generalizing z with
    | zero => omega
    | succ k ih =>
      rw [cstep]
      exact sum_eq_zero (fun y hy => ih y (by have := hr z y hy; omega))
  have expand (n : ℕ) (z : ι) :
      M n z = ∑ j ∈ range (n+1), C j z * n.choose j := by
    induction n generalizing z with
    | zero => simp [C]
    | succ n ih =>
      have shift : (∑ j ∈ range (n+1), C (j+1) z * n.choose (j+1)) + C 0 z =
          ∑ j ∈ range (n+1), C j z * n.choose j := by
        calc
          _ = ∑ j ∈ range (n+1+1), C j z * n.choose j := by
            rw [sum_range_succ' (fun j => C j z * n.choose j)]; simp
          _ = _ := by rw [sum_range_succ]; simp
      rw [step,ih,sum_range_succ' (fun j => C j z * (n+1).choose j)]
      simp only [Nat.choose_succ_succ,Nat.choose_zero_right,mul_one,mul_add,sum_add_distrib]
      have sub (k : ℕ) : (∑ y ∈ pred z, C k y * n.choose k) = C (k+1) z * n.choose k := by
        rw [cstep,sum_mul]
      calc
        _ = (∑ j ∈ range (n+1), C j z * n.choose j) +
            ∑ k ∈ range (n+1), C (k+1) z * n.choose k := by
              simp_rw [ih]
              rw [sum_comm (s := pred z),show (∑ k ∈ range (n+1), ∑ y ∈ pred z, C k y * n.choose k) =
                  ∑ k ∈ range (n+1), C (k+1) z * n.choose k from sum_congr rfl (fun k _ => sub k)]
        _ = _ := by rw [← shift]; ac_rfl
  refine ⟨fun j => Int.ofNat (C j.val x),?_⟩
  intro n
  rw [Fin.sum_univ_eq_sum_range (fun j => Int.ofNat (C j x) * (n.choose j : ℤ))]
  suffices h : M n x = ∑ j ∈ range (d+1), C j x * n.choose j by
    rw [h,Nat.cast_sum]
    simp only [Nat.cast_mul]
    rfl
  rw [expand]
  rcases le_total n d with hn | hd
  · apply sum_subset (range_mono (by omega))
    intro j hj hnj
    simp only [mem_range] at hnj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro j hj hdj
    simp only [mem_range] at hdj
    simp [vanish j x (by omega)]

end Six964

namespace Six964
open Finset
open scoped Classical

/-- Transfers between increasing threshold sets have degree at most the number of positions. -/
theorem threshold_polynomial {d : ℕ}
    (edge : (Fin d → Bool) → (Fin d → Bool) → Prop) [DecidableRel edge]
    (refl : ∀ T, edge T T)
    (incl : ∀ {S T}, edge S T → ∀ p, S p = true → T p = true)
    (A : ℕ → (Fin d → Bool) → ℕ)
    (advance : ∀ n T, A (n+1) T = ∑ S, if edge S T then A n S else 0)
    (T : Fin d → Bool) :
    ∃ c : Fin (d+1) → ℤ, ∀ n : ℕ, (A n T : ℤ) = ∑ j, c j * (n.choose j.val : ℤ) := by
  let members (U : Fin d → Bool) := univ.filter (fun p => U p = true)
  let allowed (U : Fin d → Bool) := univ.filter (fun V => edge V U)
  let pred (U : Fin d → Bool) := (allowed U).erase U
  have ident : Function.Injective members := by
    intro U V huv
    funext p
    have e : p ∈ members U ↔ p ∈ members V := by rw [huv]
    apply Bool.eq_iff_iff.mpr
    simpa only [members,mem_filter,mem_univ,true_and] using e
  refine binomial_transfer pred (fun U => (members U).card) d ?_ A ?_ T ?_
  · intro U V hv
    obtain ⟨hne, he⟩ : V ≠ U ∧ edge V U := by
      simpa only [pred,allowed,mem_erase,mem_filter,mem_univ,true_and] using hv
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => hne (ident e)⟩)
    intro p hp
    simpa only [members,mem_filter,mem_univ,true_and] using incl he p
      (by simpa only [members,mem_filter,mem_univ,true_and] using hp)
  · intro n U
    have hu : U ∈ allowed U := by simp [allowed,refl]
    have h := Finset.add_sum_erase (allowed U) (A n) hu
    rw [advance]
    simpa only [pred,allowed,sum_filter] using h.symm
  · simpa [members] using (Finset.card_filter_le (s:=univ) (fun p => T p=true))

end Six964

namespace Six964
open OMA.S_oeis_a249964
open scoped Classical

theorem count_shape : ∃ c : Fin 10 → ℤ, ∀ n : ℕ,
    zCount (n+1) = ∑ j, c j * (n.choose j.val : ℤ) := by
  let edge (S T : Fin 9 → Bool) := Comp S T ∧ ∀ p, S p = true → T p = true
  let : DecidableRel edge := fun S T => inferInstanceAs
    (Decidable (Comp S T ∧ ∀ p, S p = true → T p = true))
  have refl (T : Fin 9 → Bool) : edge T T := by
    refine ⟨?_, fun p hp => hp⟩
    intro i hi bad
    omega
  have next (n : ℕ) (T : Fin 9 → Bool) :
      M (n+1+1) T = ∑ S, if edge S T then M (n+1) S else 0 := by
    exact M_succ (n+1) T
  obtain ⟨c,hc⟩ := threshold_polynomial (d := 9) edge refl (fun h => h.2)
    (fun n => M (n+1)) next (row 511)
  refine ⟨c,fun n => ?_⟩
  rw [a_eq_G,←M_eq_G]
  exact hc n
end Six964

namespace Six964

open OMA.S_oeis_a249964 Finset

/- The packed certificate follows the method used for A249849, which credits
@Salofe's A250064 threshold-chain proof in project PR #23285. Each word stores
512 entries, indexed by the nine-bit subset mask, with each row recording its own slot width. -/
def tb (T : ℕ × ℕ) (w : ℕ) : ℕ := (T.2 >>> (T.1 * w)) % 2 ^ T.1

def tabT : ℕ → ℕ × ℕ
  | 0 => (1, 0x7F000000000000003F000000170017177F000000000000000F000000070007077F000000030003033F000101170117177F)
  | 1 => (5, 0x7A946518C3518C330C63518C330C6330C6318CC3518C330C6330C6318CC330C6318CC318CC3618C3528C6318633186318C633186318C6318C63298C33186318C6318C63298C318C63298C364208821045194630CC330CC31846330CC3184631846318CC330CC3184631846318CC31846318CC331A0882104318C618C6318C6318C6318C6318C63318C83210418C6318C63318C832104318C8321043210441082518C3518C330C6130C6330C6130C631842118CC330C6130C631842118CC31842118CC318CC382104318633186318C2118C6318C2118C6318C633210418C2118C6318C633210418C6332104321044108230CC330CC3184611846318461184631846318D0418461184631846318D041846318D0418D044108218C6318C6318C6318C6418C6318C6418C641908218C6318C6418C641908218C64190821908220841)
  | 2 => (11, 0xC72A2D519055704448E86351A3FC8585B22A1843283351A3FC8585B22A18432833224180320330CE0D42881B51A3FC8585B22A18432833224180320330CE0D42881B224180320330CE0D42881B0D80E02B81D10E0B41680F57059C8888D23424C3183322A248308330C60D41A81B22A248308330C60D41A81B0CE0E01C01D09A0B41680F22A248308330C60D41A81B0CE0E01C01D09A0B41680F0CE0E01C01D09A0B41680F10E1442881B0A206C0D809546444B388D2221A44983321619C490330C20841A81B21619C490330C20841A81B0C80881C01D0700741680F21619C490330C20841A81B0C80881C01D0700741680F0C80881C01D0700741680F0AE0B42881B0A206C0D80923A24C4984E0C60CC1981B0CA0D41A81D06A0740E80F0CA0D41A81D06A0740E80F0A20B41681B05A06C0D8090CA0D41A81D06A0740E80F0A20B41681B05A06C0D8090A20B41681B05A06C0D80905A06C0D80903602404803516408888662CE234498331FE178338211240CC1A81B1FE178338211240CC1A81B0C0074110110700741680F1FE178338211240CC1A81B0C0074110110700741680F0C0074110110700741680F0700741680F0A206C0D809222234348361261381981B0C20CC1081106A0740E80F0C20CC1081106A0740E80F06A0740E80F05A06C0D8090C20CC1081106A0740E80F06A0740E80F05A06C0D80906A0740E80F05A06C0D80905A06C0D8090360240480320A1984683611A0D82701B0B6084198110660440E80F0B6084198110660440E80F0660440E80F03A03C0D8090B6084198110660440E80F0660440E80F03A03C0D8090660440E80F03A03C0D80903A03C0D809036024048030C60CC1981B06606C0D80F06606C0D80F03603C0780906606C0D80F03603C0780903603C0780901E0240480306606C0D80F03603C0780903603C0780901E0240480303603C0780901E0240480301E0240480301200C01801)
  | 3 => (16, 0x92D02B382C8D0C992DA40D140D8F038A2B2C0C590CE603580D57038A03B0013E2B2C0C590CE603580D57038A03B0013E0D38038203AF014003D2015001C800722B2C0C590CE603580D57038A03B0013E0D38038203AF014003D2015001C800720D38038203AF014003D2015001C800720402016201E8007A02A000A800A8002A2DA40FE00D29048F0D8604BF039C013E0D5704B80394014003AA0150015000720D5704B80394014003AA01500150007203D201620162007A01BE00A800A8002A0D5704B80394014003AA01500150007203D201620162007A01BE00A800A8002A03D201620162007A01BE00A800A8002A02A001000100004001000040004000102C8D0D2C0FE0048F0D2903C904BF013E0CE603BB04B80140039400F8015000720CE603BB04B80140039400F80150007203AF01000162007A0162007A00A8002A0CE603BB04B80140039400F80150007203AF01000162007A0162007A00A8002A03AF01000162007A0162007A00A8002A01E800A80100004001000040004000100D8F04BF04BF01B0039C01440144007203B001500150007A0150007A007A002A03B001500150007A0150007A007A002A01C800A800A8004000A800400040001003B001500150007A0150007A007A002A01C800A800A8004000A800400040001001C800A800A8004000A800400040001000A800400040001000400010001000042B380C8C0D2C03AE0FE0048F04BF013E0C59037003BB00F204B80140015000720C59037003BB00F204B8014001500072038200DE010000560162007A00A8002A0C59037003BB00F204B8014001500072038200DE010000560162007A00A8002A038200DE010000560162007A00A8002A0162007A00A8002A01000040004000100D14048F03C9015004BF01B001440072038A014000F800560150007A007A002A038A014000F800560150007A007A002A0150007A007A002A00A8004000400010038A014000F800560150007A007A002A0150007A007A002A00A80040004000100150007A007A002A00A800400040001000A800400040001000400010001000040C9903AE048F0150048F015001B00072035800F20140005601400056007A002A035800F20140005601400056007A002A01400056007A002A007A002A00400010035800F20140005601400056007A002A01400056007A002A007A002A0040001001400056007A002A007A002A00400010007A002A004000100040001000100004038A013E013E0072013E00720072002A013E00720072002A0072002A002A0010013E00720072002A0072002A002A00100072002A002A0010002A001000100004013E00720072002A0072002A002A00100072002A002A0010002A0010001000040072002A002A0010002A001000100004002A0010001000040010000400040001)
  | 4 => (19, 0xC44B45A0E8B8C2851F92F1B81527C2B968122A2D03C1434829FA811780ACCE049500985004CE2D03C1434829FA811780ACCE049500985004CE0AB7C048C8098A804D8027880145003390014A2D03C1434829FA811780ACCE049500985004CE0AB7C048C8098A804D8027880145003390014A0AB7C048C8098A804D8027880145003390014A0294001540036B0015E011940070800E10005A2F1B8189D82AB7016290AEB405BD40957004CE0ACCE05B60094E004D80261401450028A0014A0ACCE05B60094E004D80261401450028A0014A027880154002A80015E00CBC0070800E10005A0ACCE05B60094E004D80261401450028A0014A027880154002A80015E00CBC0070800E10005A027880154002A80015E00CBC0070800E10005A01194009C401388007D004E2001F4003E800192E30A15600313B016290AADC04D7C0B7A804CE0A7EA04C940B6C004D80253801040028A0014A0A7EA04C940B6C004D80253801040028A0014A0262A010B802A80015E00AA00057800E10005A0A7EA04C940B6C004D80253801040028A0014A0262A010B802A80015E00AA00057800E10005A0262A010B802A80015E00AA00057800E10005A00DAC0070801388007D004E2001F4003E800190AE5A05BD40B7A806180255C013B002760014A0261401450028A0015E00A280057800AF0005A0261401450028A0015E00A280057800AF0005A00CE40070800E10007D00384001F4003E800190261401450028A0015E00A280057800AF0005A00CE40070800E10007D00384001F4003E8001900CE40070800E10007D00384001F4003E8001900384001F4003E80019000FA00064000C800052D074148182AC0012E40C4EC058A40B7A804CE0A1A4047780992803F202DB001360028A0014A0A1A4047780992803F202DB001360028A0014A0246400ED802170010E00AA00057800E10005A0A1A4047780992803F202DB001360028A0014A0246400ED802170010E00AA00057800E10005A0246400ED802170010E00AA00057800E10005A00AA00057800E10005A004E2001F4003E800190A93E058A409AF8050A02DEA0186002760014A024A80136002080010E00A280057800AF0005A024A80136002080010E00A280057800AF0005A00A280057800AF0005A00384001F4003E80019024A80136002080010E00A280057800AF0005A00A280057800AF0005A00384001F4003E8001900A280057800AF0005A00384001F4003E8001900384001F4003E80019000FA00064000C800050A3F204B900B148050A02C5201428030C0014A022F000FC8026C0010E009B00043800AF0005A022F000FC8026C0010E009B00043800AF0005A009B00043800AF0005A002BC00168003E80019022F000FC8026C0010E009B00043800AF0005A009B00043800AF0005A002BC00168003E80019009B00043800AF0005A002BC00168003E80019002BC00168003E80019000FA00064000C80005024540133802670014A0099C0052800A50005A0099C0052800A50005A0029400168002D000190099C0052800A50005A0029400168002D000190029400168002D00019000B400064000C800050099C0052800A50005A0029400168002D000190029400168002D00019000B400064000C800050029400168002D00019000B400064000C80005000B400064000C800050003200014000280001)
  | 5 => (22, 0xA27A5C79E5A1F263C16B2D1FABE01755005FB2C042451E7F181678B05CE980406705F39C043190115CC00E011E7F181678B05CE980406705F39C043190115CC00E0105E988042B10116C000E1F011FE400EBF0047B8002FD1E7F181678B05CE980406705F39C043190115CC00E0105E988042B10116C000E1F011FE400EBF0047B8002FD05E988042B10116C000E1F011FE400EBF0047B8002FD012AD400F55004B7800325005CD0003DE000F78000A51FABE01A6DA05E56C04E0F0601B00507F01113C00E0105F39C050260110CC00E1F01169400EBF003AFC002FD05F39C050260110CC00E1F01169400EBF003AFC002FD011FE400F55003D540032500472C003DE000F78000A505F39C050260110CC00E1F01169400EBF003AFC002FD011FE400F55003D540032500472C003DE000F78000A5011FE400F55003D540032500472C003DE000F78000A5005CD000510001440000D8001440000D8000360000241F263C1799A069B6804E0F05E56C0464A0141FC00E0105CE980459801409800E1F0110CC00C5D003AFC002FD05CE980459801409800E1F0110CC00C5D003AFC002FD0116C000CAD003D5400325003D5400325000F78000A505CE980459801409800E1F0110CC00C5D003AFC002FD0116C000CAD003D5400325003D5400325000F78000A50116C000CAD003D5400325003D5400325000F78000A5004B78003DE001440000D8001440000D80003600002405FB2C0507F0141FC010FE01113C00E5B00396C002FD0115CC00EBF003AFC00325003AFC00325000C94000A50115CC00EBF003AFC00325003AFC00325000C94000A50047B8003DE000F78000D8000F78000D8000360000240115CC00EBF003AFC00325003AFC00325000C94000A50047B8003DE000F78000D8000F78000D8000360000240047B8003DE000F78000D8000F78000D800036000024000F78000D80003600002400036000024000090000061E796816C4A05E668044C1069B6804E0F0141FC00E01059E2C0419F01166000C0301409800E1F003AFC002FD059E2C0419F01166000C0301409800E1F003AFC002FD010AC400B770032B40028F003D5400325000F78000A5059E2C0419F01166000C0301409800E1F003AFC002FD010AC400B770032B40028F003D5400325000F78000A5010AC400B770032B40028F003D5400325000F78000A5003D5400325000F78000A5001440000D80003600002405D54004E0F01192800E970141FC010FE00396C002FD010C6400E1F0031740028F003AFC00325000C94000A5010C6400E1F0031740028F003AFC00325000C94000A5003AFC00325000C94000A5000F78000D800036000024010C6400E1F0031740028F003AFC00325000C94000A5003AFC00325000C94000A5000F78000D800036000024003AFC00325000C94000A5000F78000D800036000024000F78000D800036000024000360000240000900000605ACB4044C101383C00E9701383C00E970043F8002FD01019C00C0300387C0028F00387C0028F000C94000A501019C00C0300387C0028F00387C0028F000C94000A500387C0028F000C94000A5000C94000A50003600002401019C00C0300387C0028F00387C0028F000C94000A500387C0028F000C94000A5000C94000A50003600002400387C0028F000C94000A5000C94000A500036000024000C94000A500036000024000360000240000900000601091400E01003804002FD003804002FD000BF4000A5003804002FD000BF4000A5000BF4000A500029400024003804002FD000BF4000A5000BF4000A500029400024000BF4000A5000294000240002940002400009000006003804002FD000BF4000A5000BF4000A500029400024000BF4000A5000294000240002940002400009000006000BF4000A500029400024000294000240000900000600029400024000090000060000900000600001800001)
  | 6 => (24, 0xC32D971EED451F86D004DE381FFBE204FCBC0518A000C1051EF87304D50F04F99000BCCF05151200C3A500C9D30021E11EF87304D50F04F99000BCCF05151200C3A500C9D30021E1050D7800C2A200CA9700222700D09B0023850029EB0005FD1EF87304D50F04F99000BCCF05151200C3A500C9D30021E1050D7800C2A200CA9700222700D09B0023850029EB0005FD050D7800C2A200CA9700222700D09B0023850029EB0005FD00D7940024C0002BD50006430034410007770007770001111FFBE2058B55050AED00DDD0051F8400E3E200C6ED0021E105151200E30200C6D100222700CAA50023850023850005FD05151200E30200C6D100222700CAA50023850023850005FD00D09B0024C00024C00006430029B300077700077700011105151200E30200C6D100222700CAA50023850023850005FD00D09B0024C00024C00006430029B300077700077700011100D09B0024C00024C00006430029B30007770007770001110034410009610009610001570009610001570001570000311F86D0050B95058B5500DDD0050AED00CB9A00E3E20021E104F99000C9DA00E30200222700C6D1001EB50023850005FD04F99000C9DA00E30200222700C6D1001EB50023850005FD00CA97001F640024C00006430024C000064300077700011104F99000C9DA00E30200222700C6D1001EB50023850005FD00CA97001F640024C00006430024C000064300077700011100CA97001F640024C00006430024C0000643000777000111002BD50007770009610001570009610001570001570000310518A000E3E200E3E20027DE00C6ED0022B30022B30005FD00C9D300238500238500064300238500064300064300011100C9D30023850023850006430023850006430006430001110029EB00077700077700015700077700015700015700003100C9D30023850023850006430023850006430006430001110029EB0007770007770001570007770001570001570000310029EB0007770007770001570007770001570001570000310007770001570001570000310001570000310000310000071EED4504E394050B9500C7AA058B5500DDD000E3E20021E104D50F00BFD800C9DA001DE300E3020022270023850005FD04D50F00BFD800C9DA001DE300E3020022270023850005FD00C2A2001CCB001F640005470024C000064300077700011104D50F00BFD800C9DA001DE300E3020022270023850005FD00C2A2001CCB001F640005470024C000064300077700011100C2A2001CCB001F640005470024C00006430007770001110024C000064300077700011100096100015700015700003104FCBC00DDD000CB9A00231C00E3E20027DE0022B30005FD00C3A5002227001EB500054700238500064300064300011100C3A5002227001EB500054700238500064300064300011100238500064300064300011100077700015700015700003100C3A5002227001EB500054700238500064300064300011100238500064300064300011100077700015700015700003100238500064300064300011100077700015700015700003100077700015700015700003100015700003100003100000704DE3800C7AA00DDD000231C00DDD000231C0027DE0005FD00BCCF001DE300222700054700222700054700064300011100BCCF001DE300222700054700222700054700064300011100222700054700064300011100064300011100015700003100BCCF001DE300222700054700222700054700064300011100222700054700064300011100064300011100015700003100222700054700064300011100064300011100015700003100064300011100015700003100015700003100003100000700C1050021E10021E10005FD0021E10005FD0005FD0001110021E10005FD0005FD0001110005FD0001110001110000310021E10005FD0005FD0001110005FD0001110001110000310005FD0001110001110000310001110000310000310000070021E10005FD0005FD0001110005FD0001110001110000310005FD0001110001110000310001110000310000310000070005FD000111000111000031000111000031000031000007000111000031000031000007000031000007000007000001)
  | 7 => (26, 0xBA78AE0663E801A005D80DEDE61A557800E3B8003A04E801DF64199B6E00DD9FE038DB3001D6F8039EFE801E5F4007CF600047DC199B6E00DD9FE038DB3001D6F8039EFE801E5F4007CF600047DC039A24001E3C4007D7080048680080D10004B080015A80000AD4199B6E00DD9FE038DB3001D6F8039EFE801E5F4007CF600047DC039A24001E3C4007D7080048680080D10004B080015A80000AD4039A24001E3C4007D7080048680080D10004B080015A80000AD40084A50004D540016880000B44001A400000D2000034800001A41A557800F9AD00398D78021CEA03A5990022A0A007B6000047DC039EFE8022820007B600004868007D890004B080012C20000AD4039EFE8022820007B600004868007D890004B080012C20000AD40080D10004D540013550000B440015930000D2000034800001A4039EFE8022820007B600004868007D890004B080012C20000AD40080D10004D540013550000B440015930000D2000034800001A40080D10004D540013550000B440015930000D2000034800001A4001A4000010000004000000200000400000020000008000000401A005D80E64D803E6B40021CEA0398D7801F72E008A8280047DC038DB3001F35A008A080004868007B6000042480012C20000AD4038DB3001F35A008A080004868007B6000042480012C20000AD4007D7080043980013550000B440013550000B4400034800001A4038DB3001F35A008A080004868007B6000042480012C20000AD4007D7080043980013550000B440013550000B4400034800001A4007D7080043980013550000B440013550000B4400034800001A40016880000D2000040000002000004000000200000080000004003A04E8022A0A008A8280052B0007B6000049800012600000AD4007CF60004B080012C20000B440012C20000B440002D100001A4007CF60004B080012C20000B440012C20000B440002D100001A40015A80000D20000348000020000034800002000000800000040007CF60004B080012C20000B440012C20000B440002D100001A40015A80000D200003480000200000348000020000008000000400015A80000D200003480000200000348000020000008000000400003480000200000080000004000008000000400000100000008198FA000DFF58039936001EE7C03E6B40021CEA008A8280047DC03767F801DD88007CD680040A4008A0800048680012C20000AD403767F801DD88007CD680040A4008A0800048680012C20000AD40078F10003EAC0010E600009BC0013550000B4400034800001A403767F801DD88007CD680040A4008A0800048680012C20000AD40078F10003EAC0010E600009BC0013550000B4400034800001A40078F10003EAC0010E600009BC0013550000B4400034800001A40013550000B4400034800001A400040000002000000800000040038EE00021CEA007DCB8004A28008A8280052B00012600000AD400797D000486800109200009BC0012C20000B440002D100001A400797D000486800109200009BC0012C20000B440002D100001A40012C20000B440002D100001A40003480000200000080000004000797D000486800109200009BC0012C20000B440002D100001A40012C20000B440002D100001A4000348000020000008000000400012C20000B440002D100001A4000348000020000008000000400003480000200000080000004000008000000400000100000008037B79801EE7C00873A8004A2800873A8004A280014AC0000AD40075BE00040A400121A00009BC00121A00009BC0002D100001A40075BE00040A400121A00009BC00121A00009BC0002D100001A400121A00009BC0002D100001A40002D100001A400008000000400075BE00040A400121A00009BC00121A00009BC0002D100001A400121A00009BC0002D100001A40002D100001A4000080000004000121A00009BC0002D100001A40002D100001A400008000000400002D100001A40000800000040000080000004000001000000080077D900047DC0011F70000AD40011F70000AD40002B500001A40011F70000AD40002B500001A40002B500001A400006900000400011F70000AD40002B500001A40002B500001A400006900000400002B500001A40000690000040000069000004000001000000080011F70000AD40002B500001A40002B500001A400006900000400002B500001A40000690000040000069000004000001000000080002B500001A40000690000040000069000004000001000000080000690000040000010000000800001000000080000020000001)
  | 8 => (28, 0x96173C4121EF241266CAE022CDEE129C9F00237C2A02416B600421A4122844C022A70C023773E004123802411220042FC00044BA40008A3C122844C022A70C023773E004123802411220042FC00044BA40008A3C023E5540042B7C0044FBE0008B380046AD00008FD0000A3440001224122844C022A70C023773E004123802411220042FC00044BA40008A3C023E5540042B7C0044FBE0008B380046AD00008FD0000A3440001224023E5540042B7C0044FBE0008B380046AD00008FD0000A3440001224004890000093C0000A92C00012CC000C1A4000158400015840000264129C9F00267EAC023DC2400498AE0244C5C004B2460043F2C0008A3C0241122004AE800043F800008B3800450E40008FD00008FD000012240241122004AE800043F800008B3800450E40008FD00008FD000012240046AD000093C000093C000012CC000A2CC0001584000158400002640241122004AE800043F800008B3800450E40008FD00008FD000012240046AD000093C000093C000012CC000A2CC0001584000158400002640046AD000093C000093C000012CC000A2CC000158400015840000264000C1A400019A100019A100002D900019A100002D900002D900000511266CAE023DF180267EAC00498AE023DC240045162004B2460008A3C023773E00449D6004AE800008B380043F8000081180008FD00001224023773E00449D6004AE800008B380043F8000081180008FD000012240044FBE000836400093C000012CC00093C000012CC00015840000264023773E00449D6004AE800008B380043F8000081180008FD000012240044FBE000836400093C000012CC00093C000012CC000158400002640044FBE000836400093C000012CC00093C000012CC00015840000264000A92C000158400019A100002D900019A100002D900002D9000005102416B6004B246004B2460009C600043F2C0008D300008D3000012240044BA40008FD00008FD000012CC0008FD000012CC00012CC00002640044BA40008FD00008FD000012CC0008FD000012CC00012CC0000264000A3440001584000158400002D9000158400002D900002D900000510044BA40008FD00008FD000012CC0008FD000012CC00012CC0000264000A3440001584000158400002D9000158400002D900002D90000051000A3440001584000158400002D9000158400002D900002D90000051000158400002D900002D9000005100002D9000005100000510000009121EF24022FBB4023DF1800440280267EAC00498AE004B2460008A3C022A70C0041F0400449D60007E24004AE800008B380008FD00001224022A70C0041F0400449D60007E24004AE800008B380008FD000012240042B7C0007ADC0008364000108C00093C000012CC00015840000264022A70C0041F0400449D60007E24004AE800008B380008FD000012240042B7C0007ADC0008364000108C00093C000012CC000158400002640042B7C0007ADC0008364000108C00093C000012CC0001584000026400093C000012CC0001584000026400019A100002D900002D900000510237C2A00498AE00451620008E2C004B2460009C600008D3000012240042FC00008B380008118000108C0008FD000012CC00012CC00002640042FC00008B380008118000108C0008FD000012CC00012CC00002640008FD000012CC00012CC0000264000158400002D900002D900000510042FC00008B380008118000108C0008FD000012CC00012CC00002640008FD000012CC00012CC0000264000158400002D900002D900000510008FD000012CC00012CC0000264000158400002D900002D90000051000158400002D900002D9000005100002D9000005100000510000009022CDEE004402800498AE0008E2C00498AE0008E2C0009C60000122400412380007E240008B38000108C0008B38000108C00012CC000026400412380007E240008B38000108C0008B38000108C00012CC00002640008B38000108C00012CC000026400012CC000026400002D9000005100412380007E240008B38000108C0008B38000108C00012CC00002640008B38000108C00012CC000026400012CC000026400002D900000510008B38000108C00012CC000026400012CC000026400002D9000005100012CC000026400002D9000005100002D900000510000051000000900421A40008A3C0008A3C00012240008A3C0001224000122400002640008A3C00012240001224000026400012240000264000026400000510008A3C0001224000122400002640001224000026400002640000051000122400002640000264000005100002640000051000005100000090008A3C0001224000122400002640001224000026400002640000051000122400002640000264000005100002640000051000005100000090001224000026400002640000051000026400000510000051000000900002640000051000005100000090000051000000900000090000001)
  | 9 => (29, 0xD389E238B6807E85C88A5004E4E18175F503013EC6A80A1D3D8008519716DC5710138201009F60FC008373302874120021B37C0114096000F69F16DC5710138201009F60FC008373302874120021B37C0114096000F69F0284727002194BC0115062000F8430046CFF8003FF0C0023D0C0001CA716DC5710138201009F60FC008373302874120021B37C0114096000F69F0284727002194BC0115062000F8430046CFF8003FF0C0023D0C0001CA70284727002194BC0115062000F8430046CFF8003FF0C0023D0C0001CA7004886B8004185C0024FCC0001D97000A6FE0000859800042CC0000357175F5030156E8680A0FFC800926F4028B08D002554500111366000F69F0287412002538D80111576000F843004556B8003FF0C001FF860001CA70287412002538D80111576000F843004556B8003FF0C001FF860001CA70046CFF8004185C0020C2E0001D970008EF08000859800042CC00003570287412002538D80111576000F843004556B8003FF0C001FF860001CA70046CFF8004185C0020C2E0001D970008EF08000859800042CC00003570046CFF8004185C0020C2E0001D970008EF08000859800042CC0000357000A6FE00009C400004E2000003E8000138800000FA000007D000000641722294014215380AB743400926F40283FF20022A634012AA28000F69F027D83F00226F440129C6C000F843004455D8003A1C4001FF860001CA7027D83F00226F440129C6C000F843004455D8003A1C4001FF860001CA700454188003B0C40020C2E0001D97000830B8000765C00042CC0000357027D83F00226F440129C6C000F843004455D8003A1C4001FF860001CA700454188003B0C40020C2E0001D97000830B8000765C00042CC000035700454188003B0C40020C2E0001D97000830B8000765C00042CC000035700093F3000085980004E2000003E8000138800000FA000007D0000006402874F600255450012AA28001134600444D98003EE2C001F7160001CA700450258003FF0C001FF860001D970007FE18000765C0003B2E000035700450258003FF0C001FF860001D970007FE18000765C0003B2E00003570008F430000859800042CC00003E800010B300000FA000007D0000006400450258003FF0C001FF860001D970007FE18000765C0003B2E00003570008F430000859800042CC00003E800010B300000FA000007D000000640008F430000859800042CC00003E800010B300000FA000007D0000006400010B300000FA000007D0000006400001F40000019000000C8000000A16D00FD013AD8B80A10A9C0088A1F02ADD0D00249BD0012AA28000F69F02704020021390C01137A2000E385004A71B0003E10C001FF860001CA702704020021390C01137A2000E385004A71B0003E10C001FF860001CA7004329780037974001D8620001A6D000830B8000765C00042CC000035702704020021390C01137A2000E385004A71B0003E10C001FF860001CA7004329780037974001D8620001A6D000830B8000765C00042CC0000357004329780037974001D8620001A6D000830B8000765C00042CC0000357000830B8000765C00042CC0000357000138800000FA000007D00000064027D8D500249BD0011531A000FCF3004AA8A00044D18001F7160001CA7004366F8003E10C001D0E20001A6D0007FE18000765C0003B2E0000357004366F8003E10C001D0E20001A6D0007FE18000765C0003B2E00003570007FE18000765C0003B2E000035700010B300000FA000007D00000064004366F8003E10C001D0E20001A6D0007FE18000765C0003B2E00003570007FE18000765C0003B2E000035700010B300000FA000007D000000640007FE18000765C0003B2E000035700010B300000FA000007D0000006400010B300000FA000007D0000006400001F40000019000000C8000000A027270C0022287C0124DE8000FCF3004937A0003F3CC002268C0001CA70041B9980038E14001F0860001A6D0007C21800069B40003B2E00003570041B9980038E14001F0860001A6D0007C21800069B40003B2E00003570007C21800069B40003B2E00003570000ECB80000D5C00007D000000640041B9980038E14001F0860001A6D0007C21800069B40003B2E00003570007C21800069B40003B2E00003570000ECB80000D5C00007D000000640007C21800069B40003B2E00003570000ECB80000D5C00007D000000640000ECB80000D5C00007D0000006400001F40000019000000C8000000A00428CB8003DA7C001ED3E0001CA70007B4F8000729C000394E00003570007B4F8000729C000394E00003570000E5380000D5C00006AE00000640007B4F8000729C000394E00003570000E5380000D5C00006AE00000640000E5380000D5C00006AE000006400001AB8000019000000C8000000A0007B4F8000729C000394E00003570000E5380000D5C00006AE00000640000E5380000D5C00006AE000006400001AB8000019000000C8000000A0000E5380000D5C00006AE000006400001AB8000019000000C8000000A00001AB8000019000000C8000000A00000320000002800000140000001)
  | 10 => (31, 0x8613152A1A1F943C34EB39480A210170D5AB2780292C3EC0537D9F800F93B70D16E7D2028665FC0525E08800F68EB014E0C26003F11C40080E9080019E6F0D16E7D2028665FC0525E08800F68EB014E0C26003F11C40080E9080019E6F014CB68C003EDDB000815970001A103002101CE0006B274000ED8280002B2F0D16E7D2028665FC0525E08800F68EB014E0C26003F11C40080E9080019E6F014CB68C003EDDB000815970001A103002101CE0006B274000ED8280002B2F014CB68C003EDDB000815970001A103002101CE0006B274000ED8280002B2F0021BCB80006D920000F49980002C79000443D60000C68400018D0800004830D5AB27802BFCA8C05323848010FB9F014FD6CC004526F4007FB5B80019E6F014E0C260044F808007FC848001A103002060EE0006B274000D64E80002B2F014E0C260044F808007FC848001A103002060EE0006B274000D64E80002B2F002101CE0006D920000DB2400002C790003B4520000C68400018D080000483014E0C260044F808007FC848001A103002060EE0006B274000D64E80002B2F002101CE0006D920000DB2400002C790003B4520000C68400018D080000483002101CE0006D920000DB2400002C790003B4520000C68400018D080000483000443D60000E4C40001C988000053300007262000014CC0000299800000790D3ACE5202994144057F9518010FB9F014C8E120040AD3C008A4DE80019E6F0149782200404F640089F010001A103001FF21200062584000D64E80002B2F0149782200404F640089F010001A103001FF21200062584000D64E80002B2F0020565C00063CB8000DB2400002C7900036C900000B1E400018D0800004830149782200404F640089F010001A103001FF21200062584000D64E80002B2F0020565C00063CB8000DB2400002C7900036C900000B1E400018D0800004830020565C00063CB8000DB2400002C7900036C900000B1E400018D0800004830003D2660000C6840001C988000053300007262000014CC000029980000079014DF67E004526F4008A4DE8001C99E001FED6E000698AC000D31580002B2F00203A420006B274000D64E80002C790003593A0000B1E4000163C8000048300203A420006B274000D64E80002C790003593A0000B1E4000163C800004830003B60A0000C68400018D08000053300006342000014CC00002998000007900203A420006B274000D64E80002C790003593A0000B1E4000163C800004830003B60A0000C68400018D08000053300006342000014CC0000299800000790003B60A0000C68400018D08000053300006342000014CC00002998000007900006342000014CC00002998000007900000A66000001E4000003C8000000B0D0FCA1E028B95B80532828800FF58E015FE5460043EE7C008A4DE80019E6F014332FE003E3FE800809EC800181A500227C040006840C000D64E80002B2F014332FE003E3FE800809EC800181A500227C040006840C000D64E80002B2F001F6ED80005E7A4000C7970000282D00036C900000B1E400018D080000483014332FE003E3FE800809EC800181A500227C040006840C000D64E80002B2F001F6ED80005E7A4000C7970000282D00036C900000B1E400018D080000483001F6ED80005E7A4000C7970000282D00036C900000B1E400018D08000048300036C900000B1E400018D08000048300007262000014CC000029980000079014961F60043EE7C00815A78001A81A0022937A00072678000D31580002B2F001F88E20006840C000C4B08000282D0003593A0000B1E4000163C80000483001F88E20006840C000C4B08000282D0003593A0000B1E4000163C800004830003593A0000B1E4000163C8000048300006342000014CC000029980000079001F88E20006840C000C4B08000282D0003593A0000B1E4000163C800004830003593A0000B1E4000163C8000048300006342000014CC0000299800000790003593A0000B1E4000163C8000048300006342000014CC00002998000007900006342000014CC00002998000007900000A66000001E4000003C8000000B0144202E003FD6380087DCF8001A81A0021F73E0006A068000E4CF00002B2F001ED1D600060694000D0818000282D000342060000A0B4000163C80000483001ED1D600060694000D0818000282D000342060000A0B4000163C80000483000342060000A0B4000163C80000483000058F20000120C000029980000079001ED1D600060694000D0818000282D000342060000A0B4000163C80000483000342060000A0B4000163C80000483000058F20000120C000029980000079000342060000A0B4000163C80000483000058F20000120C000029980000079000058F20000120C00002998000007900000A66000001E4000003C8000000B001F276E000679BC000CF3780002B2F00033CDE0000ACBC00015978000048300033CDE0000ACBC0001597800004830000565E0000120C00002418000007900033CDE0000ACBC0001597800004830000565E0000120C0000241800000790000565E0000120C00002418000007900000906000001E4000003C8000000B00033CDE0000ACBC0001597800004830000565E0000120C0000241800000790000565E0000120C00002418000007900000906000001E4000003C8000000B0000565E0000120C00002418000007900000906000001E4000003C8000000B00000906000001E4000003C8000000B000000F20000002C000000580000001)
  | _ => (1, 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem base_T : ∀ u : Fin 512, G 0 u = tb (tabT 0) u.val := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem chunk (g : Fin 32) : ∀ u : Fin 512, u.val / 16 = g.val → ∀ n < (10 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (tabT n) w.val else 0) =
      tb (tabT (n + 1)) u.val := by
  fin_cases g <;> decide +kernel


theorem step_all (n : ℕ) (hn : n < 10) (u : Fin 512) :
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (tabT n) w.val else 0) =
      tb (tabT (n + 1)) u.val := by
  have hc : u.val / 16 < 32 := by omega
  exact chunk ⟨u.val / 16, hc⟩ u rfl n hn

theorem G_eq_T (n : ℕ) (hn : n ≤ 10) : ∀ u : Fin 512, G n u = tb (tabT n) u.val := by
  induction n with
  | zero => exact base_T
  | succ n ih =>
    intro u
    rw [G_succ]
    have ih' := ih (by omega)
    simp only [ih']
    exact step_all n (by omega) u

/-- The full-mask counts after one through ten levels. -/
def samples : Fin 10 → ℤ := ![15, 1593, 37584, 402010, 2662039, 12791191, 48882360, 157381572, 443628615, 1124698773]

theorem samples_valid (n : Fin 10) : zCount (n.val + 1) = samples n := by
  rw [a_eq_G, G_eq_T (n.val + 1) (by omega)]
  have check : ∀ i : Fin 10, (tb (tabT (i.val + 1)) 511 : ℤ) = samples i := by
    decide +kernel
  exact check n

end Six964

namespace Six964
open PowerSeries
open OMA.S_oeis_a249964

def observations : Fin 10 → ℤ := ![15, 1593, 37584, 402010, 2662039, 12791191, 48882360, 157381572, 443628615, 1124698773]
def weights : Fin 10 → ℤ := ![15, 1578, 34413, 294022, 1273146, 3133206, 4579816, 3940920, 1845216, 362880]

/-- The square matrix of binomial coefficients is unit lower triangular. -/
theorem binomial_unique {D : ℕ} {c t : Fin D → ℤ}
    (h : ∀ n : Fin D, ∑ d, c d * ((n.val.choose d.val : ℕ):ℤ) =
      ∑ d, t d * ((n.val.choose d.val : ℕ):ℤ)) : c=t := by
  funext i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have hz : ∑ d : Fin D, (c d-t d) * ((i.val.choose d.val : ℕ):ℤ) = 0 := by
      simp only [sub_mul,Finset.sum_sub_distrib,h i,sub_self]
    rw [Finset.sum_eq_single i] at hz
    · simpa using sub_eq_zero.mp (by simpa using hz : c i-t i=0)
    · intro d _ hdi
      by_cases lt : d.val < i.val
      · have e := ih d.val (by omega) d rfl
        simp [e]
      · have hn : i.val < d.val := by
          have ne : d.val≠i.val := fun h => hdi (Fin.ext h)
          omega
        simp [Nat.choose_eq_zero_of_lt hn]
    · simp

theorem weights_observations (n : Fin 10) :
    ∑ d : Fin 10, weights d * ((n.val.choose d.val : ℕ):ℤ) = observations n := by
  revert n
  decide +kernel

/-- The explicit binomial-basis polynomial valid at every positive parameter. -/
theorem explicit_counts
    (shape : ∃ c : Fin 10 → ℤ, ∀ n : ℕ, zCount (n+1) = ∑ d, c d * ((n.choose d.val : ℕ):ℤ))
    (data : ∀ n : Fin 10, zCount (n.val+1)=observations n) (n : ℕ) :
    zCount (n+1)= ∑ d : Fin 10, weights d * ((n.choose d.val : ℕ):ℤ) := by
  obtain ⟨c,hc⟩ := shape
  have ht : c=weights := binomial_unique (fun i => by rw [← hc,data,weights_observations])
  simpa [ht] using hc n

noncomputable def binSeries (d : ℕ) : PowerSeries ℚ := mk fun n => (n.choose d : ℚ)

theorem binSeries_one_sub (d : ℕ) : binSeries d * (1-X)^(d+1) = X^d := by
  induction d with
  | zero =>
    ext n
    cases n with
    | zero => simp [binSeries]
    | succ n => simp [binSeries,mul_sub,coeff_succ_mul_X,coeff_one]
  | succ d ih =>
    have step : binSeries (d+1)*(1-X)=X*binSeries d := by
      ext n
      cases n with
      | zero => simp [binSeries,mul_sub]
      | succ n =>
        simp [binSeries,mul_sub,coeff_succ_mul_X,coeff_succ_X_mul,Nat.choose_succ_succ]
    calc
      _ = (binSeries (d+1)*(1-X))*(1-X)^(d+1) := by ring
      _ = X*(binSeries d*(1-X)^(d+1)) := by rw [step]; ring
      _ = X^(d+1) := by rw [ih,pow_succ]; ring

noncomputable def series : PowerSeries ℚ := mk fun n => if n < 1 then 0 else (zCount n:ℚ)

theorem rational_binomial_series {D : ℕ} (v : Fin (D+1) → ℤ) (b : ℕ → ℤ)
    (h : ∀ n : ℕ, b (n+1)= ∑ d : Fin (D+1), v d * ((n.choose d.val : ℕ):ℤ)) :
    mk (fun n => if n<1 then 0 else (b n : ℚ)) * (1-X)^(D+1) =
      X*∑ d : Fin (D+1), C ((v d:ℤ):ℚ)*(X^d.val*(1-X)^(D-d.val)) := by
  have rep : mk (fun n => if n<1 then 0 else (b n : ℚ)) =
      X * ∑ d : Fin (D+1), C ((v d:ℤ):ℚ)*binSeries d.val := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul]
      simp only [coeff_mk,if_neg (by omega : ¬n+1<1),map_sum,coeff_C_mul,binSeries]
      exact_mod_cast h n
  have reduce (d : Fin (D+1)) : binSeries d.val*(1-X)^(D+1) = X^d.val*(1-X)^(D-d.val) := by
    have add : D+1=d.val+1+(D-d.val) := by omega
    have ep := congrArg (fun e : ℕ => (1-X : PowerSeries ℚ)^e) add
    rw [pow_add _ (d.val+1) (D-d.val)] at ep
    rw [ep,← mul_assoc,binSeries_one_sub]
  rw [rep,mul_assoc,Finset.sum_mul]
  simp_rw [mul_assoc,reduce]

theorem gf_of_explicit
    (h : ∀ n : ℕ, zCount (n+1)= ∑ d : Fin 10, weights d * ((n.choose d.val : ℕ):ℤ)) :
    series * (1-X)^10 = X*(15+1443*X+22329*X^2+96055*X^3+145209*X^4+81921*X^5+15359*X^6+549*X^7) := by
  have hf := rational_binomial_series (D:=9) weights zCount h
  change series*(1-X)^10 = _ at hf
  rw [hf]
  norm_num [weights,Fin.sum_univ_succ]
  ring

end Six964

namespace Six964
open PowerSeries
open OMA.S_oeis_a249964

/-- Read the tenth finite difference off the numerator. -/
theorem recurrence_of_gf
    (h : series * (1-X)^10 = X*(15+1443*X+22329*X^2+96055*X^3+145209*X^4+81921*X^5+15359*X^6+549*X^7))
    (n : ℕ) (hn : 11≤n) :
    (zCount n : ℚ) = 10*zCount (n-1) - 45*zCount (n-2) + 120*zCount (n-3) - 210*zCount (n-4) +
      252*zCount (n-5) - 210*zCount (n-6) + 120*zCount (n-7) - 45*zCount (n-8) + 10*zCount (n-9) - zCount (n-10) := by
  have eqn : series - C 10*(series*X^1) + C 45*(series*X^2) - C 120*(series*X^3) +
      C 210*(series*X^4) - C 252*(series*X^5) + C 210*(series*X^6) - C 120*(series*X^7) +
      C 45*(series*X^8) - C 10*(series*X^9) + series*X^10 =
      C 15*X^1+C 1443*X^2+C 22329*X^3+C 96055*X^4+C 145209*X^5+
      C 81921*X^6+C 15359*X^7+C 549*X^8 := by
    simp only [map_ofNat]
    linear_combination h
  have atn := congrArg (coeff n) eqn
  simp only [map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_C,series,coeff_mk] at atn
  simp (disch := omega) only [if_pos, if_neg, add_zero] at atn
  linarith only [atn]

end Six964

namespace Six964
open PowerSeries OMA.S_oeis_a249964

theorem shift_native : X * PowerSeries.mk (fun k => (a (k+1) : ℚ)) = series := by
  ext k
  cases k with
  | zero => simp [series]
  | succ k => simp [coeff_succ_X_mul,series,zCount]

theorem finish (shape : ∃ c : Fin 10 → ℤ, ∀ n : ℕ, zCount (n+1) =
    ∑ j, c j * (n.choose j.val : ℤ)) (data : ∀ n : Fin 10, zCount (n.val+1)=observations n) :
    type_of% @OMA.S_oeis_a249964.main := by
  have gf := gf_of_explicit (explicit_counts shape data)
  constructor
  · rw [←shift_native,mul_assoc] at gf
    exact mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=ℚ)) gf
  · intro n hn
    have h := recurrence_of_gf gf n (by omega)
    push_cast [zCount] at h
    exact_mod_cast h

end Six964

open Six964 in
theorem OMA.solution : type_of% @OMA.S_oeis_a249964.main :=
  finish count_shape samples_valid
