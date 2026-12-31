import OMAStatements.S_arxiv_2002_00062_c2

namespace Arxiv200200062Proof

open Finset

/-! ### Part 1: Five-dimensional binary cube and unate sets -/

abbrev Q5 := Fin 5 → Bool

def zero5 : Q5 := fun _ => false

def single5 (i : Fin 5) : Q5 := fun j => decide (j = i)

def pair5 (i j : Fin 5) : Q5 := fun k => decide (k = i ∨ k = j)

def triple5 (i j k : Fin 5) : Q5 := fun l => decide (l = i ∨ l = j ∨ l = k)

def flip (x : Q5) (i : Fin 5) : Q5 := Function.update x i (!x i)

def refl (a x : Q5) : Q5 := fun i => xor (a i) (x i)

def wt (x : Q5) : ℕ := (univ.filter fun i : Fin 5 => x i = true).card

def ham1 (x y : Q5) : Prop := (univ.filter fun i : Fin 5 => x i ≠ y i).card = 1

instance : DecidableRel ham1 := fun _ _ => inferInstanceAs (Decidable (_ = _))

lemma flip_apply_self (x : Q5) (i : Fin 5) : flip x i i = !x i := by simp [flip]

lemma flip_apply_ne (x : Q5) {i j : Fin 5} (h : j ≠ i) : flip x i j = x j := by simp [flip, h]

lemma flip_flip (x : Q5) (i : Fin 5) : flip (flip x i) i = x := by
  funext j; by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

lemma refl_refl (a x : Q5) : refl a (refl a x) = x := by
  funext i; simp only [refl]; cases a i <;> cases x i <;> rfl

lemma refl_injective (a : Q5) : Function.Injective (refl a) :=
  fun x y h => by simpa [refl_refl] using congrArg (refl a) h

lemma refl_self (a : Q5) : refl a a = zero5 := by
  funext i; simp [refl, zero5]

lemma refl_zero (a : Q5) : refl a zero5 = a := by
  funext i; simp [refl, zero5]

lemma refl_flip (a x : Q5) (i : Fin 5) : refl a (flip x i) = flip (refl a x) i := by
  funext j; by_cases h : j = i
  · subst h; simp only [refl, flip, Function.update_self]; cases a j <;> cases x j <;> rfl
  · simp [refl, flip, h]

lemma card_image_refl (a : Q5) (S : Finset Q5) : (S.image (refl a)).card = S.card :=
  Finset.card_image_of_injective S (refl_injective a)

lemma mem_image_refl (a x : Q5) (S : Finset Q5) : x ∈ S.image (refl a) ↔ refl a x ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [refl_refl] using hy
  · intro hx; exact ⟨refl a x, hx, refl_refl a x⟩

lemma ham1_iff_exists_flip (x y : Q5) : ham1 x y ↔ ∃ i : Fin 5, y = flip x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, ?_⟩
    funext j; by_cases hji : j = i
    · subst hji
      have hm : j ∈ univ.filter (fun k : Fin 5 => x k ≠ y k) := by rw [hi]; simp
      simp only [mem_filter, mem_univ, true_and] at hm
      simp only [flip_apply_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · have hn : j ∉ univ.filter (fun k : Fin 5 => x k ≠ y k) := by rw [hi]; simp [hji]
      simp only [mem_filter, mem_univ, true_and, not_not] at hn
      rw [flip_apply_ne x hji, hn]
  · rintro ⟨i, rfl⟩
    unfold ham1
    have heq : univ.filter (fun k : Fin 5 => x k ≠ flip x i k) = {i} := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hki : k = i
      · subst hki; simp [flip]
      · simp [flip, hki]
    rw [heq, card_singleton]

lemma ham1_refl (a : Q5) {x y : Q5} : ham1 (refl a x) (refl a y) ↔ ham1 x y := by
  unfold ham1
  have heq : univ.filter (fun i : Fin 5 => refl a x i ≠ refl a y i) =
      univ.filter (fun i : Fin 5 => x i ≠ y i) := by
    ext i; simp only [mem_filter, mem_univ, true_and, refl]
    cases ha : a i <;> cases hx : x i <;> cases hy : y i <;> simp [ha, hx, hy]
  rw [heq]

lemma single5_ne_zero (i : Fin 5) : single5 i ≠ zero5 := by
  intro h; have := congrFun h i; simp [single5, zero5] at this

lemma single5_injective : Function.Injective single5 := by
  intro i j h; have := congrFun h i; simp [single5] at this; exact this

lemma pair5_comm (i j : Fin 5) : pair5 i j = pair5 j i := by
  funext k; simp [pair5, or_comm]

lemma flip_zero (i : Fin 5) : flip zero5 i = single5 i := by
  funext j; by_cases h : j = i
  · subst h; simp [flip, zero5, single5]
  · simp [flip, zero5, single5, h]

lemma flip_single_self (i : Fin 5) : flip (single5 i) i = zero5 := by
  rw [← flip_zero, flip_flip]

lemma flip_single_ne {i j : Fin 5} (h : i ≠ j) : flip (single5 i) j = pair5 i j := by
  funext k; by_cases hkj : k = j
  · subst hkj; simp [flip, single5, pair5, h.symm]
  · simp [flip, single5, pair5, hkj]

lemma wt_zero : wt zero5 = 0 := by simp [wt, zero5]

lemma wt_single (i : Fin 5) : wt (single5 i) = 1 := by
  unfold wt
  have heq : univ.filter (fun j : Fin 5 => single5 i j = true) = {i} := by
    ext j; simp [single5]
  rw [heq, card_singleton]

lemma wt_pair {i j : Fin 5} (h : i ≠ j) : wt (pair5 i j) = 2 := by
  unfold wt
  have heq : univ.filter (fun k : Fin 5 => pair5 i j k = true) = {i, j} := by
    ext k; simp [pair5]
  rw [heq, card_pair h]

lemma wt_triple {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wt (triple5 i j k) = 3 := by
  unfold wt
  have heq : univ.filter (fun l : Fin 5 => triple5 i j k l = true) = {i, j, k} := by
    ext l; simp [triple5]
  rw [heq, card_insert_of_notMem (by simp [hij, hik]), card_pair hjk]

lemma wt_flip_true {x : Q5} {i : Fin 5} (h : x i = true) : wt (flip x i) + 1 = wt x := by
  unfold wt
  have hsub : univ.filter (fun j : Fin 5 => x j = true) =
      insert i (univ.filter (fun j : Fin 5 => flip x i j = true)) := by
    ext j; by_cases hji : j = i
    · subst hji; simp [h]
    · simp only [mem_insert, hji, false_or, mem_filter, mem_univ, true_and, flip_apply_ne x hji]
  have hnot : i ∉ univ.filter (fun j : Fin 5 => flip x i j = true) := by simp [flip, h]
  rw [hsub, card_insert_of_notMem hnot]

lemma wt_flip_false {x : Q5} {i : Fin 5} (h : x i = false) : wt (flip x i) = wt x + 1 := by
  have ht : flip x i i = true := by simp [flip, h]
  have := wt_flip_true ht
  rw [flip_flip] at this; exact this.symm

lemma wt_eq_zero_iff (x : Q5) : wt x = 0 ↔ x = zero5 := by
  constructor
  · intro h; funext i
    have hn : i ∉ univ.filter (fun j : Fin 5 => x j = true) := by rw [card_eq_zero.mp h]; simp
    simpa [zero5] using hn
  · rintro rfl; exact wt_zero

lemma wt_eq_one_iff (x : Q5) : wt x = 1 ↔ ∃ i : Fin 5, x = single5 i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, ?_⟩
    funext j; by_cases hji : j = i
    · subst hji
      have hm : j ∈ univ.filter (fun k : Fin 5 => x k = true) := by rw [hi]; simp
      simp only [mem_filter, mem_univ, true_and] at hm; simp [single5, hm]
    · have hm : j ∉ univ.filter (fun k : Fin 5 => x k = true) := by rw [hi]; simp [hji]
      simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true] at hm; simp [single5, hji, hm]
  · rintro ⟨i, rfl⟩; exact wt_single i

lemma wt_eq_two_iff (x : Q5) : wt x = 2 ↔ ∃ i j : Fin 5, i ≠ j ∧ x = pair5 i j := by
  constructor
  · intro h
    obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp h
    refine ⟨i, j, hij, ?_⟩
    funext k; by_cases hk : k = i ∨ k = j
    · have hm : k ∈ univ.filter (fun l : Fin 5 => x l = true) := by rw [heq]; simp [hk]
      simp only [mem_filter, mem_univ, true_and] at hm; simp [pair5, hk, hm]
    · have hm : k ∉ univ.filter (fun l : Fin 5 => x l = true) := by rw [heq]; simp [hk]
      simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true] at hm; simp [pair5, hk, hm]
  · rintro ⟨i, j, hij, rfl⟩; exact wt_pair hij

lemma wt_eq_two_not_ham1 {x y : Q5} (hx : wt x = 2) (hy : wt y = 2) : ¬ ham1 x y := by
  intro h; obtain ⟨i, rfl⟩ := (ham1_iff_exists_flip x y).mp h
  cases hxi : x i
  · have := wt_flip_false hxi; omega
  · have := wt_flip_true hxi; omega

lemma wt_ne_ham1_eq_wt {x y : Q5} (h : wt x = wt y) : ¬ ham1 x y := by
  intro hm; obtain ⟨i, rfl⟩ := (ham1_iff_exists_flip x y).mp hm
  cases hxi : x i
  · have := wt_flip_false hxi; omega
  · have := wt_flip_true hxi; omega

lemma ham1_wt_diff {x y : Q5} (h : ham1 x y) : wt x + 1 = wt y ∨ wt y + 1 = wt x := by
  obtain ⟨i, rfl⟩ := (ham1_iff_exists_flip x y).mp h
  cases hxi : x i
  · exact Or.inl (wt_flip_false hxi).symm
  · exact Or.inr (wt_flip_true hxi)

def IsDown (S : Finset Q5) : Prop :=
  ∀ x ∈ S, ∀ i : Fin 5, x i = true → flip x i ∈ S

def IsUnate (a : Q5) (S : Finset Q5) : Prop :=
  ∀ x ∈ S, ∀ i : Fin 5, x i ≠ a i → flip x i ∈ S

def unateHull (a : Q5) (S : Finset Q5) : Finset Q5 :=
  univ.filter fun z => ∃ y ∈ S, ∀ i : Fin 5, y i = a i → z i = a i

def downHull (S : Finset Q5) : Finset Q5 := unateHull zero5 S

lemma isUnate_iff_isDown_refl (a : Q5) (S : Finset Q5) :
    IsUnate a S ↔ IsDown (S.image (refl a)) := by
  constructor
  · intro h x hx i hxi
    rw [mem_image_refl] at hx ⊢; rw [refl_flip]
    apply h _ hx i; intro heq
    have : x i = false := by
      simp only [refl] at heq; cases ha : a i <;> cases hxx : x i <;> simp_all
    rw [hxi] at this; cases this
  · intro h x hx i hxi
    have hx' : refl a x ∈ S.image (refl a) := by rw [mem_image_refl, refl_refl]; exact hx
    have hti : refl a x i = true := by
      simp only [refl]; cases ha : a i <;> cases hxi' : x i <;> simp_all
    have := h _ hx' i hti
    rwa [mem_image_refl, refl_flip, refl_refl] at this

lemma isDown_le_mem {S : Finset Q5} (hd : IsDown S) {x0 y : Q5} (hx0 : x0 ∈ S)
    (hle0 : ∀ i : Fin 5, x0 i = false → y i = false) : y ∈ S := by
  suffices ∀ n : ℕ, ∀ x ∈ S, (∀ i : Fin 5, x i = false → y i = false) →
      (univ.filter fun i : Fin 5 => x i ≠ y i).card = n → y ∈ S by
    exact this _ x0 hx0 hle0 rfl
  intro n; induction n with
  | zero =>
    intro x hx _ h0
    have heq : x = y := by
      funext i
      have hn : i ∉ univ.filter (fun j : Fin 5 => x j ≠ y j) := by rw [card_eq_zero.mp h0]; simp
      simpa using hn
    rwa [← heq]
  | succ k ih =>
    intro x hx hle hk
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (univ.filter fun j : Fin 5 => x j ≠ y j).card)
    simp only [mem_filter, mem_univ, true_and] at hi
    have hxi : x i = true := by
      cases hx_i : x i
      · exact absurd (hle i hx_i) (by simpa [hx_i] using hi.symm)
      · rfl
    have hyi : y i = false := by
      cases hy_i : y i
      · rfl
      · exact absurd (hxi.trans hy_i.symm) hi
    have hle' : ∀ j : Fin 5, flip x i j = false → y j = false := by
      intro j hj; by_cases hji : j = i
      · subst hji; exact hyi
      · rw [flip_apply_ne x hji] at hj; exact hle j hj
    have hcard : (univ.filter fun j : Fin 5 => flip x i j ≠ y j).card = k := by
      have heq : univ.filter (fun j : Fin 5 => x j ≠ y j) =
          insert i (univ.filter (fun j : Fin 5 => flip x i j ≠ y j)) := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hxi, hyi]
        · simp only [mem_insert, hji, false_or, mem_filter, mem_univ, true_and, flip_apply_ne x hji]
      have hnot : i ∉ univ.filter (fun j : Fin 5 => flip x i j ≠ y j) := by simp [flip, hxi, hyi]
      rw [heq, card_insert_of_notMem hnot] at hk; omega
    exact ih (flip x i) (hd x hx i hxi) hle' hcard

lemma isDown_zero_mem {S : Finset Q5} (hd : IsDown S) (hne : S.Nonempty) : zero5 ∈ S :=
  let ⟨_, hx⟩ := hne; isDown_le_mem hd hx (fun _ _ => rfl)

lemma isUnate_self_mem {a : Q5} {S : Finset Q5} (hu : IsUnate a S) (hne : S.Nonempty) : a ∈ S := by
  have hd := (isUnate_iff_isDown_refl a S).mp hu
  have h0 := isDown_zero_mem hd (hne.image _)
  rwa [mem_image_refl, refl_zero] at h0

lemma isDown_single_mem {S : Finset Q5} (hd : IsDown S) {x : Q5} (hx : x ∈ S) {i : Fin 5}
    (hxi : x i = true) : single5 i ∈ S := by
  apply isDown_le_mem hd hx; intro j hj
  by_cases hji : j = i
  · subst hji; simp [hxi] at hj
  · simp [single5, hji]

lemma isDown_pair_mem {S : Finset Q5} (hd : IsDown S) {x : Q5} (hx : x ∈ S) {i j : Fin 5}
    (hxi : x i = true) (hxj : x j = true) : pair5 i j ∈ S := by
  apply isDown_le_mem hd hx; intro k hk
  by_cases hki : k = i
  · subst hki; simp [hxi] at hk
  · by_cases hkj : k = j
    · subst hkj; simp [hxj] at hk
    · simp [pair5, hki, hkj]

lemma subset_unateHull (a : Q5) (S : Finset Q5) : S ⊆ unateHull a S := by
  intro y hy; simp only [unateHull, mem_filter, mem_univ, true_and]; exact ⟨y, hy, fun _ h => h⟩

lemma isUnate_unateHull (a : Q5) (S : Finset Q5) : IsUnate a (unateHull a S) := by
  intro x hx i hxi
  simp only [unateHull, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨y, hy, hya⟩ := hx
  refine ⟨y, hy, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji; rw [flip_apply_self]; cases ha : a j <;> cases hx_j : x j <;> simp_all
  · rw [flip_apply_ne x hji]; exact hya j hj

lemma unateHull_union (a : Q5) (S T : Finset Q5) :
    unateHull a (S ∪ T) = unateHull a S ∪ unateHull a T := by
  ext z; simp only [unateHull, mem_union, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨y, hy, h⟩ => hy.elim (fun h1 => Or.inl ⟨y, h1, h⟩) (fun h2 => Or.inr ⟨y, h2, h⟩),
    fun h => h.elim (fun ⟨y, h1, hp⟩ => ⟨y, Or.inl h1, hp⟩) (fun ⟨y, h2, hp⟩ => ⟨y, Or.inr h2, hp⟩)⟩

lemma unateHull_image_refl (a b : Q5) (S : Finset Q5) :
    (unateHull a S).image (refl b) = unateHull (refl b a) (S.image (refl b)) := by
  ext z; simp only [mem_image_refl, unateHull, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨refl b y, by simpa [refl_refl] using hy, fun i hi => ?_⟩
    have hyi : y i = a i := by
      simp only [refl] at hi; cases hb : b i <;> cases hy_i : y i <;> cases ha : a i <;> simp_all
    have hzi := h i hyi
    simp only [refl] at hzi ⊢; cases hb : b i <;> cases hz_i : z i <;> cases ha : a i <;> simp_all
  · rintro ⟨y, hy, h⟩
    refine ⟨refl b y, hy, fun i hi => ?_⟩
    have hyi : y i = refl b a i := by
      simp only [refl] at hi ⊢; cases hb : b i <;> cases hy_i : y i <;> cases ha : a i <;> simp_all
    have hzi := h i hyi
    simp only [refl] at hzi ⊢; cases hb : b i <;> cases hz_i : z i <;> cases ha : a i <;> simp_all

lemma isUnate_ham1_neighbor_of_ne {a : Q5} {S : Finset Q5} (hu : IsUnate a S) {x : Q5}
    (hx : x ∈ S) (hxa : x ≠ a) : ∃ y ∈ S, ham1 x y := by
  have ⟨i, hi⟩ : ∃ i : Fin 5, x i ≠ a i := by
    by_contra hall; push Not at hall; exact hxa (funext hall)
  exact ⟨flip x i, hu x hx i hi, (ham1_iff_exists_flip x _).mpr ⟨i, rfl⟩⟩

lemma isUnate_exists_ham1_neighbor {a : Q5} {S : Finset Q5} (hu : IsUnate a S)
    (hcard : 2 ≤ S.card) {x : Q5} (hx : x ∈ S) : ∃ y ∈ S, ham1 x y := by
  by_cases hxa : x = a
  · rw [hxa]
    obtain ⟨w, hwS, hwa⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
    have ⟨i, hi⟩ : ∃ i : Fin 5, w i ≠ a i := by
      by_contra hall; push Not at hall; exact hwa (funext hall)
    have hd := (isUnate_iff_isDown_refl a S).mp hu
    have hw' : refl a w ∈ S.image (refl a) := by rw [mem_image_refl, refl_refl]; exact hwS
    have hti : refl a w i = true := by simp only [refl]; cases ha : a i <;> cases hw : w i <;> simp_all
    have hsi := isDown_single_mem hd hw' hti
    rw [mem_image_refl] at hsi
    refine ⟨refl a (single5 i), hsi, (ham1_iff_exists_flip a _).mpr ⟨i, ?_⟩⟩
    rw [← flip_zero, refl_flip, refl_zero]
  · exact isUnate_ham1_neighbor_of_ne hu hx hxa

lemma isUnate_zero_not_isolated {a : Q5} {S : Finset Q5} (hu : IsUnate a S)
    (hcard : 2 ≤ S.card) {x : Q5} (hx : x ∈ S)
    (huniq : ∀ y, ham1 x y → y ∈ S → y = zero5) : zero5 ∈ S := by
  obtain ⟨y, hyS, hxy⟩ := isUnate_exists_ham1_neighbor hu hcard hx
  rwa [huniq y hxy hyS] at hyS

/-! ### Part 2: Counts, faces, and Lemma 7 -/

def countOne (S : Finset Q5) (i : Fin 5) : ℕ := (S.filter fun x => x i = true).card
def countZero (S : Finset Q5) (i : Fin 5) : ℕ := (S.filter fun x => x i = false).card
def minCount (S : Finset Q5) (i : Fin 5) : ℕ := min (countZero S i) (countOne S i)

lemma countZero_add_countOne (S : Finset Q5) (i : Fin 5) :
    countZero S i + countOne S i = S.card := by
  unfold countZero countOne
  have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x : Q5 => x i = false)
  rw [← h]; congr 2; ext x; simp [Bool.not_eq_false]

lemma countOne_image_refl_of_false {a : Q5} {S : Finset Q5} {i : Fin 5} (h : a i = false) :
    countOne (S.image (refl a)) i = countOne S i := by
  unfold countOne
  refine Finset.card_bij (fun x _ => refl a x) ?_ (fun _ _ _ _ h => refl_injective a h) ?_
  · intro x hx; simp only [mem_filter, mem_image_refl] at hx ⊢
    exact ⟨hx.1, by simpa [refl, h] using hx.2⟩
  · intro y hy; simp only [mem_filter] at hy
    exact ⟨refl a y, mem_filter.mpr ⟨(mem_image_refl a _ S).mpr (by simpa [refl_refl] using hy.1), by simp [refl, h, hy.2]⟩, refl_refl a y⟩

lemma countOne_image_refl_of_true {a : Q5} {S : Finset Q5} {i : Fin 5} (h : a i = true) :
    countOne (S.image (refl a)) i = countZero S i := by
  unfold countOne countZero
  refine Finset.card_bij (fun x _ => refl a x) ?_ (fun _ _ _ _ h => refl_injective a h) ?_
  · intro x hx; simp only [mem_filter, mem_image_refl] at hx ⊢
    exact ⟨hx.1, by have := hx.2; simp [refl, h] at this ⊢; exact this⟩
  · intro y hy; simp only [mem_filter] at hy
    exact ⟨refl a y, mem_filter.mpr ⟨(mem_image_refl a _ S).mpr (by simpa [refl_refl] using hy.1), by simp [refl, h, hy.2]⟩, refl_refl a y⟩

lemma minCount_image_refl (a : Q5) (S : Finset Q5) (i : Fin 5) :
    minCount (S.image (refl a)) i = minCount S i := by
  unfold minCount
  cases ha : a i
  · have h1 := countOne_image_refl_of_false (S := S) ha
    have := countZero_add_countOne (S.image (refl a)) i
    have := countZero_add_countOne S i
    rw [card_image_refl] at *; omega
  · have h1 := countOne_image_refl_of_true (S := S) ha
    have := countZero_add_countOne (S.image (refl a)) i
    have := countZero_add_countOne S i
    rw [card_image_refl] at *; omega

lemma countOne_le_countZero_of_isDown {S : Finset Q5} (hd : IsDown S) (i : Fin 5) :
    countOne S i ≤ countZero S i := by
  unfold countOne countZero
  refine Finset.card_le_card_of_injOn (fun x => flip x i) ?_ ?_
  · intro x hx; simp only [mem_coe, mem_filter] at hx ⊢
    exact ⟨hd x hx.1 i hx.2, by simp [flip, hx.2]⟩
  · intro x _ y _ hxy; simpa [flip_flip] using congrArg (fun z => flip z i) hxy

lemma minCount_eq_countOne_of_isDown {S : Finset Q5} (hd : IsDown S) (i : Fin 5) :
    minCount S i = countOne S i :=
  min_eq_right (countOne_le_countZero_of_isDown hd i)

lemma sum_countOne_eq_sum_wt (S : Finset Q5) :
    ∑ i : Fin 5, countOne S i = ∑ x ∈ S, wt x := by
  unfold countOne wt; simp_rw [Finset.card_filter]; exact Finset.sum_comm

lemma minCount_le_half (S : Finset Q5) (i : Fin 5) : 2 * minCount S i ≤ S.card := by
  have := countZero_add_countOne S i; unfold minCount; omega

lemma countOne_eq_or_sub (S : Finset Q5) (i : Fin 5) :
    countOne S i = minCount S i ∨ countOne S i = S.card - minCount S i := by
  have := countZero_add_countOne S i; unfold minCount; omega

def faceThrough (a : Q5) (I : Finset (Fin 5)) : Finset Q5 :=
  univ.filter fun z => ∀ i : Fin 5, i ∉ I → z i = a i

def IsFace (r : ℕ) (S : Finset Q5) : Prop :=
  ∃ (a : Q5) (I : Finset (Fin 5)), I.card = r ∧ S = faceThrough a I

lemma mem_faceThrough (a : Q5) (I : Finset (Fin 5)) (z : Q5) :
    z ∈ faceThrough a I ↔ ∀ i : Fin 5, i ∉ I → z i = a i := by simp [faceThrough]

lemma self_mem_faceThrough (a : Q5) (I : Finset (Fin 5)) : a ∈ faceThrough a I := by
  simp [faceThrough]

lemma card_faceThrough (a : Q5) (I : Finset (Fin 5)) :
    (faceThrough a I).card = 2 ^ I.card := by
  have heq : (faceThrough a I).card = Fintype.card (I → Bool) := by
    refine Finset.card_bij (fun z _ (i : I) => z i.val) (fun _ _ => mem_univ _) ?_ ?_
    · intro x hx y hy hxy; rw [mem_faceThrough] at hx hy; funext i
      by_cases hi : i ∈ I
      · exact congrFun hxy ⟨i, hi⟩
      · rw [hx i hi, hy i hi]
    · intro g _
      refine ⟨fun i => if h : i ∈ I then g ⟨i, h⟩ else a i, ?_, ?_⟩
      · rw [mem_faceThrough]; intro i hi; simp [hi]
      · funext ⟨i, hi⟩; simp [hi]
  rw [heq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

lemma faceThrough_image_refl (b a : Q5) (I : Finset (Fin 5)) :
    (faceThrough a I).image (refl b) = faceThrough (refl b a) I := by
  ext z; simp only [mem_image_refl, mem_faceThrough]
  constructor
  · intro h i hi; have := h i hi; simp only [refl] at this ⊢; cases hb : b i <;> cases hz : z i <;> cases ha : a i <;> simp_all
  · intro h i hi; have := h i hi; simp only [refl] at this ⊢; cases hb : b i <;> cases hz : z i <;> cases ha : a i <;> simp_all

lemma faceThrough_zero_isDown (I : Finset (Fin 5)) : IsDown (faceThrough zero5 I) := by
  intro x hx i hxi; rw [mem_faceThrough] at hx ⊢; intro j hj
  have hji : j ≠ i := by intro he; subst he; have := hx j hj; simp [hxi, zero5] at this
  rw [flip_apply_ne x hji]; exact hx j hj

lemma faceThrough_subset_unateHull_expand {a b : Q5} {I : Finset (Fin 5)} {i : Fin 5}
    (hi : i ∉ I) (hdiff : b i ≠ a i) :
    faceThrough a (insert i I) ⊆ unateHull a (faceThrough b I) := by
  intro z hz; rw [mem_faceThrough] at hz
  simp only [unateHull, mem_filter, mem_univ, true_and]
  refine ⟨fun j => if j ∈ I then z j else b j, ?_, ?_⟩
  · rw [mem_faceThrough]; intro j hj; simp [hj]
  · intro j hj; by_cases hji : j ∈ I
    · simp only [hji, ite_true] at hj; exact hj
    · by_cases heq : j = i
      · subst heq; simp [hi] at hj; exact absurd hj hdiff
      · exact hz j (by simp [heq, hji])

lemma faceThrough_zero_subset_of_isDown_mem {U : Finset Q5} (hd : IsDown U)
    {w : Q5} (hw : w ∈ U) : faceThrough zero5 (univ.filter fun i : Fin 5 => w i = true) ⊆ U := by
  intro z hz; rw [mem_faceThrough] at hz
  refine isDown_le_mem hd hw fun i hi => ?_
  exact hz i (by simp [hi])

lemma faceThrough_zero_eq_of_wt_mem {U : Finset Q5} (hd : IsDown U) {w : Q5} (hw : w ∈ U)
    (hwt : wt w = 3) (hc : U.card = 8) :
    U = faceThrough zero5 (univ.filter fun i : Fin 5 => w i = true) := by
  have hsub := faceThrough_zero_subset_of_isDown_mem hd hw
  have hcard : (faceThrough zero5 (univ.filter fun i : Fin 5 => w i = true)).card = 8 := by
    rw [card_faceThrough]; change 2 ^ wt w = 8; rw [hwt]; norm_num
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma faceThrough_contains_zero_of_isDown {U : Finset Q5} (hd : IsDown U)
    {b : Q5} {I : Finset (Fin 5)} (hsub : faceThrough b I ⊆ U)
    (hlt : U.card < 2 * 2 ^ I.card) : zero5 ∈ faceThrough b I := by
  by_contra h0; rw [mem_faceThrough] at h0; push Not at h0
  obtain ⟨j, hjI, hbj⟩ := h0
  have hbj_t : b j = true := by cases h : b j <;> simp_all [zero5]
  have hsub2 : faceThrough (flip b j) I ⊆ U := by
    intro z hz; rw [mem_faceThrough] at hz
    have hz' : flip z j ∈ faceThrough b I := by
      rw [mem_faceThrough]; intro k hk; by_cases hkj : k = j
      · subst hkj; rw [flip_apply_self, hz k hk, flip_apply_self, Bool.not_not]
      · rw [flip_apply_ne z hkj, hz k hk, flip_apply_ne b hkj]
    have hzj : z j = false := by have := hz j hjI; simp [flip, hbj_t] at this; exact this
    have hzt : flip z j j = true := by simp [flip, hzj]
    simpa [flip_flip] using hd (flip z j) (hsub hz') j hzt
  have hdisj : Disjoint (faceThrough b I) (faceThrough (flip b j) I) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2; rw [mem_faceThrough] at hz1 hz2
    have h1 := hz1 j hjI; have h2 := hz2 j hjI; rw [flip_apply_self, h1] at h2
    exact (Bool.eq_not_self _).mp h2
  have hle := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdisj, card_faceThrough, card_faceThrough] at hle; omega

lemma faceThrough_zero_eq_of_mem {b : Q5} {I : Finset (Fin 5)} (h0 : zero5 ∈ faceThrough b I) :
    faceThrough b I = faceThrough zero5 I := by
  rw [mem_faceThrough] at h0
  ext z; simp only [mem_faceThrough]
  exact ⟨fun h i hi => (h i hi).trans (h0 i hi).symm, fun h i hi => (h i hi).trans (h0 i hi)⟩

lemma countOne_faceThrough_zero_mem {I : Finset (Fin 5)} {i : Fin 5} (hi : i ∈ I) :
    countOne (faceThrough zero5 I) i = 2 ^ (I.card - 1) := by
  have heq : ((faceThrough zero5 I).filter fun x => x i = true).card =
      (faceThrough (single5 i) (I.erase i)).card := by
    refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
    · intro x hx; obtain ⟨hxf, hxi⟩ := mem_filter.mp hx
      rw [mem_faceThrough] at hxf ⊢; intro j hj
      by_cases hji : j = i
      · subst hji; simp [single5, hxi]
      · simp [single5, hji]; exact hxf j (by intro h; exact hj (mem_erase.mpr ⟨hji, h⟩))
    · intro y hy; refine ⟨y, ?_, rfl⟩
      rw [mem_faceThrough] at hy
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_faceThrough]; intro j hj
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        simpa [single5, hji, zero5] using hy j (by intro h; exact hj (mem_of_mem_erase h))
      · simpa [single5] using hy i (notMem_erase i I)
  change ((faceThrough zero5 I).filter fun x => x i = true).card = _
  rw [heq, card_faceThrough, card_erase_of_mem hi]

lemma countOne_faceThrough_zero_notMem {I : Finset (Fin 5)} {i : Fin 5} (hi : i ∉ I) :
    countOne (faceThrough zero5 I) i = 0 := by
  unfold countOne; rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx; rw [mem_faceThrough] at hx; simp [hx i hi, zero5]

lemma face_child_factorization {U C : Finset Q5} {c : Q5} {I : Finset (Fin 5)}
    (hd : IsDown U) (hdisj : Disjoint (faceThrough zero5 I) C)
    (hun : U = faceThrough zero5 I ∪ C) (hCne : C.Nonempty) (hCu : IsUnate c C) :
    ∃ (J : Finset (Fin 5)) (D : Finset Q5),
      J.Nonempty ∧ Disjoint I J ∧ D.Nonempty ∧ D ⊆ faceThrough zero5 I ∧ IsDown D ∧
      C.card = (2 ^ J.card - 1) * D.card ∧
      C = univ.filter fun x =>
        (∃ j ∈ J, x j = true) ∧ (∀ k : Fin 5, k ∉ I → k ∉ J → x k = false) ∧
        (fun i => if i ∈ I then x i else false) ∈ D := by
  let J : Finset (Fin 5) := univ.filter fun j => j ∉ I ∧ ∃ x ∈ C, x j = true
  have hJdisj : Disjoint I J := by
    rw [Finset.disjoint_left]; intro i hi hj; exact (mem_filter.mp hj).2.1 hi
  have hJne : J.Nonempty := by
    obtain ⟨x, hx⟩ := hCne
    have hnot : x ∉ faceThrough zero5 I := Finset.disjoint_right.mp hdisj hx
    rw [mem_faceThrough] at hnot; push Not at hnot
    obtain ⟨j, hjI, hxj⟩ := hnot
    have hxj_t : x j = true := by cases h : x j <;> simp_all [zero5]
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hjI, x, hx, hxj_t⟩⟩
  have hcj : ∀ j ∈ J, c j = true := by
    intro j hj; obtain ⟨hjI, x, hxC, hxj⟩ := (mem_filter.mp hj).2
    have hsingleU : single5 j ∈ U := isDown_single_mem hd (hun ▸ mem_union_right _ hxC) hxj
    have hsingleNF : single5 j ∉ faceThrough zero5 I := by
      rw [mem_faceThrough]; intro h; have := h j hjI; simp [single5, zero5] at this
    have hsingleC : single5 j ∈ C := by
      rw [hun, mem_union] at hsingleU; exact hsingleU.resolve_left hsingleNF
    by_contra hc_not
    have hcf : c j = false := Bool.eq_false_iff.mpr hc_not
    have h0C : zero5 ∈ C := by
      have := hCu (single5 j) hsingleC j (by simp [single5, hcf])
      rwa [flip_single_self] at this
    exact Finset.disjoint_left.mp hdisj (self_mem_faceThrough zero5 I) h0C
  let proj : Q5 → Q5 := fun x i => if i ∈ I then x i else false
  let fullJ : Q5 → Q5 := fun x i => if i ∈ I then x i else decide (i ∈ J)
  have hmemC_iff : ∀ x : Q5,
      x ∈ C ↔ (∃ j ∈ J, x j = true) ∧ (∀ k : Fin 5, k ∉ I → k ∉ J → x k = false) ∧
        fullJ x ∈ C := by
    intro x; constructor
    · intro hx
      have hnotF : x ∉ faceThrough zero5 I := Finset.disjoint_right.mp hdisj hx
      rw [mem_faceThrough] at hnotF; push Not at hnotF
      obtain ⟨j, hjI, hxj⟩ := hnotF
      have hxj_t : x j = true := by cases h : x j <;> simp_all [zero5]
      have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ _, hjI, x, hx, hxj_t⟩
      have hout : ∀ k : Fin 5, k ∉ I → k ∉ J → x k = false := by
        intro k hkI hkJ; cases hxk : x k
        · rfl
        · exact absurd (mem_filter.mpr ⟨mem_univ _, hkI, x, hx, hxk⟩ : k ∈ J) hkJ
      have hfull : fullJ x ∈ C := by
        have huc := (isUnate_iff_isDown_refl c C).mp hCu
        have hx' : refl c x ∈ C.image (refl c) := by rw [mem_image_refl, refl_refl]; exact hx
        have hf' : refl c (fullJ x) ∈ C.image (refl c) := by
          apply isDown_le_mem huc hx'; intro i hi
          by_cases hiI : i ∈ I
          · simp [fullJ, hiI, refl] at hi ⊢; exact hi
          · by_cases hiJ : i ∈ J
            · simp [fullJ, hiI, hiJ, refl, hcj i hiJ]
            · simp [fullJ, hiI, hiJ, refl, hout i hiI hiJ] at hi ⊢; exact hi
        rwa [mem_image_refl, refl_refl] at hf'
      exact ⟨⟨j, hjJ, hxj_t⟩, hout, hfull⟩
    · rintro ⟨⟨j, hjJ, hxj⟩, hout, hfull⟩
      have hxU : x ∈ U := by
        apply isDown_le_mem hd (hun ▸ mem_union_right _ hfull); intro i hi
        by_cases hiI : i ∈ I
        · simp [fullJ, hiI] at hi; exact hi
        · by_cases hiJ : i ∈ J
          · simp [fullJ, hiI, hiJ] at hi
          · exact hout i hiI hiJ
      have hxNF : x ∉ faceThrough zero5 I := by
        rw [mem_faceThrough]; intro h
        have := h j (mem_filter.mp hjJ).2.1; simp [hxj, zero5] at this
      rw [hun, mem_union] at hxU; exact hxU.resolve_left hxNF
  let D : Finset Q5 := (faceThrough zero5 I).filter fun d => fullJ d ∈ C
  have hfull_proj : ∀ x : Q5, fullJ (proj x) = fullJ x := by
    intro x; funext i; by_cases hi : i ∈ I <;> simp [fullJ, proj, hi]
  have hCeq : C = univ.filter fun x =>
      (∃ j ∈ J, x j = true) ∧ (∀ k : Fin 5, k ∉ I → k ∉ J → x k = false) ∧ proj x ∈ D := by
    ext x; simp only [mem_filter, mem_univ, true_and, D, proj, mem_faceThrough, zero5]
    rw [hmemC_iff x]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => by simp [hi], by rw [show (fun i => if i ∈ I then x i else false) = proj x from rfl, hfull_proj x]; exact h3⟩,
      fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, by rw [show (fun i => if i ∈ I then x i else false) = proj x from rfl, hfull_proj x] at h3; exact h3⟩⟩
  have hDsub : D ⊆ faceThrough zero5 I := filter_subset _ _
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hCne; rw [hCeq] at hx; exact ⟨proj x, (mem_filter.mp hx).2.2.2⟩
  have hDdown : IsDown D := by
    intro d hdD i hdi; obtain ⟨hdF, hfullC⟩ := mem_filter.mp hdD
    have hiI : i ∈ I := by
      by_contra hni; have := (mem_faceThrough zero5 I d).mp hdF i hni; simp [hdi, zero5] at this
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_faceThrough]; intro k hk
      rw [flip_apply_ne d (fun h : k = i => hk (h ▸ hiI))]
      exact (mem_faceThrough zero5 I d).mp hdF k hk
    · have hfdU : fullJ (flip d i) ∈ U := by
        have hfl : fullJ (flip d i) = flip (fullJ d) i := by
          funext k; by_cases hki : k = i
          · subst hki; simp [fullJ, hiI, flip]
          · simp [fullJ, flip, hki]
        rw [hfl]; exact hd (fullJ d) (hun ▸ mem_union_right _ hfullC) i (by simp [fullJ, hiI, hdi])
      have hfdNF : fullJ (flip d i) ∉ faceThrough zero5 I := by
        rw [mem_faceThrough]; intro h; obtain ⟨j, hjJ⟩ := hJne
        have hjI : j ∉ I := (mem_filter.mp hjJ).2.1
        have := h j hjI; simp [fullJ, hjI, hjJ, zero5] at this
      rw [hun, mem_union] at hfdU; exact hfdU.resolve_left hfdNF
  have hcard : C.card = (2 ^ J.card - 1) * D.card := by
    let nonZeroJ : Finset (J → Bool) := univ.filter fun g => ∃ j : J, g j = true
    have hnzCard : nonZeroJ.card = 2 ^ J.card - 1 := by
      have hcomp : univ.filter (fun g : J → Bool => ¬ ∃ j : J, g j = true) = {fun _ => false} := by
        ext g; simp only [mem_filter, mem_univ, true_and, mem_singleton, not_exists, Bool.not_eq_true]
        exact ⟨fun h => funext h, fun h => by subst h; intro _; rfl⟩
      have htot := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (J → Bool))) (p := fun g => ∃ j : J, g j = true)
      rw [hcomp, card_singleton, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe] at htot; change nonZeroJ.card + 1 = 2 ^ J.card at htot; omega
    have hbij : C.card = (nonZeroJ ×ˢ D).card := by
      refine Finset.card_bij (fun x _ => (fun j : J => x j.val, proj x)) ?_ ?_ ?_
      · intro x hx; rw [hCeq] at hx
        obtain ⟨⟨j, hjJ, hxj⟩, _, hxD⟩ := (mem_filter.mp hx).2
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨⟨j, hjJ⟩, hxj⟩⟩, hxD⟩
      · intro x hx y hy hxy; rw [hCeq] at hx hy
        have hxout := (mem_filter.mp hx).2.2.1; have hyout := (mem_filter.mp hy).2.2.1
        have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
        funext i; by_cases hiI : i ∈ I
        · simpa [proj, hiI] using congrFun h2 i
        · by_cases hiJ : i ∈ J
          · exact congrFun h1 ⟨i, hiJ⟩
          · rw [hxout i hiI hiJ, hyout i hiI hiJ]
      · rintro ⟨g, d⟩ hgd; obtain ⟨hg, hdD⟩ := mem_product.mp hgd
        obtain ⟨j0, hj0⟩ := (mem_filter.mp hg).2
        have hdF : d ∈ faceThrough zero5 I := hDsub hdD
        let x : Q5 := fun i =>
          if hI : i ∈ I then d i else if hJ : i ∈ J then g ⟨i, hJ⟩ else false
        have hpx : proj x = d := by
          funext i; by_cases hiI : i ∈ I
          · simp [proj, x, hiI]
          · simp [proj, x, hiI, (mem_faceThrough zero5 I d).mp hdF i hiI, zero5]
        refine ⟨x, ?_, Prod.ext (funext fun ⟨j, hjJ⟩ => by
            simp [x, (mem_filter.mp hjJ).2.1, hjJ]) hpx⟩
        rw [hCeq]; exact mem_filter.mpr ⟨mem_univ _,
          ⟨j0.val, j0.prop, by simpa [x, (mem_filter.mp j0.prop).2.1, j0.prop] using hj0⟩,
          fun k hkI hkJ => by simp [x, hkI, hkJ], by rwa [hpx]⟩
    rw [hbij, card_product, hnzCard]
  exact ⟨J, D, hJne, hJdisj, hDne, hDsub, hDdown, hcard, hCeq⟩

/-! ### Part 3: Unate sets of sizes 2, 3, and Lemma 6 -/

lemma down_two_eq {S : Finset Q5} (hd : IsDown S) (hc : S.card = 2) :
    ∃ i : Fin 5, S = {zero5, single5 i} := by
  have h0 : zero5 ∈ S := isDown_zero_mem hd (card_pos.mp (by omega))
  have her : (S.erase zero5).card = 1 := by rw [card_erase_of_mem h0, hc]
  obtain ⟨y, hy⟩ := card_eq_one.mp her
  have hyS : y ∈ S := mem_of_mem_erase (by rw [hy]; simp)
  have hy0 : y ≠ zero5 := ne_of_mem_erase (by rw [hy]; simp)
  have hwy : wt y = 1 := by
    by_contra hw; have hge : 2 ≤ wt y := by have := mt (wt_eq_zero_iff y).mp hy0; omega
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < wt y by omega)
    have hsi := isDown_single_mem hd hyS (mem_filter.mp hi).2
    have hmem : single5 i ∈ S.erase zero5 := mem_erase.mpr ⟨single5_ne_zero i, hsi⟩
    rw [hy, mem_singleton] at hmem; rw [← hmem, wt_single] at hge; omega
  obtain ⟨i, rfl⟩ := (wt_eq_one_iff y).mp hwy
  refine ⟨i, ?_⟩
  ext z; by_cases hz : z = zero5
  · subst hz; simp [h0]
  · rw [show z ∈ S ↔ z ∈ S.erase zero5 by simp [hz], hy]; simp [hz]

lemma unate_two_edge {a : Q5} {S : Finset Q5} (hu : IsUnate a S) (hc : S.card = 2) :
    ∃ (x : Q5) (i : Fin 5), S = {x, flip x i} := by
  have hd := (isUnate_iff_isDown_refl a S).mp hu
  obtain ⟨i, heq⟩ := down_two_eq hd (by rw [card_image_refl]; exact hc)
  refine ⟨a, i, ?_⟩
  ext z
  have hz : z ∈ S ↔ refl a z ∈ S.image (refl a) := by rw [mem_image_refl, refl_refl]
  rw [hz, heq]; simp only [mem_insert, mem_singleton]
  constructor
  · rintro (h | h)
    · left; simpa [refl_refl, refl_zero] using congrArg (refl a) h
    · right; rw [← flip_zero] at h
      simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl a) h
  · rintro (h | h)
    · rw [h]; left; exact refl_self a
    · rw [h]; right; rw [refl_flip, refl_self, flip_zero]

lemma down_three_exact {S : Finset Q5} (hd : IsDown S) (hc : S.card = 3) :
    ∃ i j : Fin 5, i ≠ j ∧ S = {zero5, single5 i, single5 j} := by
  have h0 : zero5 ∈ S := isDown_zero_mem hd (card_pos.mp (by omega))
  have hwt1 : ∀ x ∈ S, wt x ≤ 1 := by
    intro x hx; by_contra hw; push Not at hw
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < wt x by omega)
    have hsi := isDown_single_mem hd hx (mem_filter.mp hi).2
    have hsj := isDown_single_mem hd hx (mem_filter.mp hj).2
    have hsub : ({zero5, single5 i, single5 j, x} : Finset Q5) ⊆ S := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({zero5, single5 i, single5 j, x} : Finset Q5).card = 4 := by
      have h3 : zero5 ≠ x := fun h => by rw [← h, wt_zero] at hw; omega
      have h5 : single5 i ≠ x := fun h => by rw [← h, wt_single] at hw; omega
      have h6 : single5 j ≠ x := fun h => by rw [← h, wt_single] at hw; omega
      rw [card_insert_of_notMem (by simp [(single5_ne_zero i).symm, (single5_ne_zero j).symm, h3]),
          card_insert_of_notMem (by simp [single5_injective.ne hij, h5]),
          card_pair h6]
    have := Finset.card_le_card hsub; omega
  have her : (S.erase zero5).card = 2 := by rw [card_erase_of_mem h0, hc]
  obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp her
  have huS : u ∈ S := mem_of_mem_erase (by rw [heq]; simp)
  have hvS : v ∈ S := mem_of_mem_erase (by rw [heq]; simp)
  have hu0 : u ≠ zero5 := ne_of_mem_erase (by rw [heq]; simp)
  have hv0 : v ≠ zero5 := ne_of_mem_erase (by rw [heq]; simp)
  obtain ⟨i, rfl⟩ := (wt_eq_one_iff u).mp (by have := hwt1 u huS; have := mt (wt_eq_zero_iff u).mp hu0; omega)
  obtain ⟨j, rfl⟩ := (wt_eq_one_iff v).mp (by have := hwt1 v hvS; have := mt (wt_eq_zero_iff v).mp hv0; omega)
  refine ⟨i, j, fun h => huv (by rw [h]), ?_⟩
  ext z; by_cases hz : z = zero5
  · subst hz; simp [h0]
  · rw [show z ∈ S ↔ z ∈ S.erase zero5 by simp [hz], heq]; simp [hz]

lemma unate_three_punctured {a : Q5} {S : Finset Q5} (hu : IsUnate a S) (hc : S.card = 3) :
    ∃ i j : Fin 5, i ≠ j ∧ S = {a, flip a i, flip a j} := by
  have hd := (isUnate_iff_isDown_refl a S).mp hu
  obtain ⟨i, j, hij, heq⟩ := down_three_exact hd (by rw [card_image_refl]; exact hc)
  refine ⟨i, j, hij, ?_⟩
  ext z
  have hz : z ∈ S ↔ refl a z ∈ S.image (refl a) := by rw [mem_image_refl, refl_refl]
  rw [hz, heq]; simp only [mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h)
    · left; simpa [refl_refl, refl_zero] using congrArg (refl a) h
    · right; left; rw [← flip_zero] at h
      simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl a) h
    · right; right; rw [← flip_zero] at h
      simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl a) h
  · rintro (h | h | h)
    · rw [h]; left; exact refl_self a
    · rw [h]; right; left; rw [refl_flip, refl_self, flip_zero]
    · rw [h]; right; right; rw [refl_flip, refl_self, flip_zero]

lemma small_face_6_shape {U F E : Finset Q5} {b e : Q5} {I : Finset (Fin 5)}
    (hd : IsDown U) (hU : U.card = 6) (hI : I.card = 2)
    (hdisj : Disjoint (faceThrough b I) E) (hun : U = faceThrough b I ∪ E)
    (hEu : IsUnate e E) (hEc : E.card = 2) :
    ∃ a b1 c : Fin 5, a ≠ b1 ∧ a ≠ c ∧ b1 ≠ c ∧
      U = {zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} := by
  have hsubF : faceThrough b I ⊆ U := hun ▸ subset_union_left
  have h0F : zero5 ∈ faceThrough b I :=
    faceThrough_contains_zero_of_isDown hd hsubF (by rw [hU, hI]; norm_num)
  have hFeq : faceThrough b I = faceThrough zero5 I := faceThrough_zero_eq_of_mem h0F
  rw [hFeq] at hdisj hun
  obtain ⟨J, D, hJne, hJdisj, hDne, hDsub, hDdown, hcard, hEeq⟩ :=
    face_child_factorization hd hdisj hun (card_pos.mp (by omega)) hEu
  have hJ1 : J.card = 1 := by
    have h1 : 1 ≤ D.card := card_pos.mpr hDne
    have h2 : 1 ≤ J.card := card_pos.mpr hJne
    have h3 : 2 ^ J.card - 1 ≤ 2 := by rw [hEc] at hcard; nlinarith
    have h4 : 2 ^ J.card ≤ 3 := by omega
    by_contra hne; have : 2 ≤ J.card := by omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) this; omega
  have hD2 : D.card = 2 := by rw [hEc, hJ1] at hcard; omega
  obtain ⟨c, rfl⟩ := card_eq_one.mp hJ1
  obtain ⟨a, hDeq⟩ := down_two_eq hDdown hD2
  have haI : a ∈ I := by
    by_contra hna
    have hm : single5 a ∈ faceThrough zero5 I := hDsub (by rw [hDeq]; simp)
    have := (mem_faceThrough zero5 I _).mp hm a hna; simp [single5, zero5] at this
  have hIer : (I.erase a).card = 1 := by rw [card_erase_of_mem haI, hI]
  obtain ⟨b1, hb1⟩ := card_eq_one.mp hIer
  have hb1I : b1 ∈ I := mem_of_mem_erase (by rw [hb1]; simp)
  have hab1 : a ≠ b1 := (ne_of_mem_erase (by rw [hb1]; simp)).symm
  have hIeq : I = {a, b1} := by
    ext k; by_cases hk : k = a
    · subst hk; simp [haI]
    · rw [show k ∈ I ↔ k ∈ I.erase a by simp [hk], hb1]; simp [hk]
  have hac : a ≠ c := fun h => Finset.disjoint_left.mp hJdisj haI (by simp [h])
  have hb1c : b1 ≠ c := fun h => Finset.disjoint_left.mp hJdisj hb1I (by simp [h])
  refine ⟨a, b1, c, hab1, hac, hb1c, ?_⟩
  rw [hun, hIeq, hEeq, hDeq]
  ext z
  simp only [mem_union, mem_faceThrough, mem_filter, mem_univ, true_and,
    mem_singleton, mem_insert, zero5, mem_insert, mem_singleton]
  constructor
  · rintro (hzF | ⟨⟨j0, hzc_eq, hzc⟩, hout, hproj⟩)
    · cases hza : z a <;> cases hzb : z b1
      · left; funext k; by_cases h1 : k = a
        · subst h1; exact hza
        · by_cases h2 : k = b1
          · subst h2; exact hzb
          · exact hzF k (by simp [h1, h2])
      · right; right; left; funext k; by_cases h1 : k = a
        · subst h1; simp [single5, hza, hab1]
        · by_cases h2 : k = b1
          · subst h2; simp [single5, hzb]
          · simp [single5, h1, h2]; exact hzF k (by simp [h1, h2])
      · right; left; funext k; by_cases h1 : k = a
        · subst h1; simp [single5, hza]
        · by_cases h2 : k = b1
          · subst h2; simp [single5, hzb, hab1.symm]
          · simp [single5, h1, h2]; exact hzF k (by simp [h1, h2])
      · right; right; right; right; left; funext k; by_cases h1 : k = a
        · subst h1; simp [pair5, hza]
        · by_cases h2 : k = b1
          · subst h2; simp [pair5, hzb]
          · simp [pair5, h1, h2]; exact hzF k (by simp [h1, h2])
    · rw [hzc_eq] at hzc; rcases hproj with h0 | ha_eq
      · right; right; right; left; funext k
        by_cases hkc : k = c
        · rw [hkc]; simp [single5, hzc]
        · by_cases hka : k = a
          · rw [hka]; have hz := congrFun h0 a; rw [if_pos haI] at hz
            simp [single5, hac, hz, zero5]
          · by_cases hkb : k = b1
            · rw [hkb]; have hz := congrFun h0 b1; rw [if_pos hb1I] at hz
              simp [single5, hb1c, hz, zero5]
            · simp only [single5, hkc, decide_false]; exact hout k (by intro hm; rw [hIeq, mem_insert, mem_singleton] at hm; exact hm.elim hka hkb) hkc
      · right; right; right; right; right; funext k
        by_cases hkc : k = c
        · rw [hkc]; simp [pair5, hzc]
        · by_cases hka : k = a
          · rw [hka]; have hz := congrFun ha_eq a; rw [if_pos haI] at hz
            simp [pair5, single5] at hz ⊢; exact hz
          · by_cases hkb : k = b1
            · rw [hkb]; have hz := congrFun ha_eq b1; rw [if_pos hb1I] at hz
              simp [pair5, single5, hab1.symm, hb1c] at hz ⊢; exact hz
            · simp only [pair5, hka, hkc, decide_false, Bool.false_or]; exact hout k (by intro hm; rw [hIeq, mem_insert, mem_singleton] at hm; exact hm.elim hka hkb) hkc
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · left; intro _ _; rfl
    · left; intro k hk; simp only [mem_insert, mem_singleton, not_or] at hk; simp [single5, hk.1]
    · left; intro k hk; simp only [mem_insert, mem_singleton, not_or] at hk; simp [single5, hk.2]
    · right; refine ⟨⟨c, rfl, by simp [single5]⟩, fun k _ hkc => by simp [single5, hkc], Or.inl ?_⟩
      funext k; by_cases h1 : k = a
      · rw [h1]; simp [single5, hac, zero5]
      · by_cases h2 : k = b1
        · rw [h2]; simp [single5, hb1c, zero5]
        · simp [h1, h2, single5, zero5]; exact fun hm => by rw [hIeq, mem_insert, mem_singleton] at hm; exact (hm.elim h1 h2).elim
    · left; intro k hk; simp only [not_or] at hk; simp [pair5, hk.1, hk.2]
    · right; refine ⟨⟨c, rfl, by simp [pair5]⟩, fun k hk hkc => by rw [hIeq, mem_insert, mem_singleton, not_or] at hk; simp [pair5, hk.1, hkc], Or.inr ?_⟩
      funext k; by_cases h1 : k = a
      · rw [h1]; simp [pair5, single5, haI]
      · by_cases h2 : k = b1
        · rw [h2]; simp [pair5, single5, hab1.symm, hb1c]
        · simp [h1, h2, pair5, single5]; exact fun hm => by rw [hIeq, mem_insert, mem_singleton] at hm; exact (hm.elim h1 h2).elim

def H8_minDeg2 (S : Finset Q5) : Prop :=
  ∀ x ∈ S, 2 ≤ (S.filter fun y => ham1 x y).card

lemma h8_shape_minDeg2 {a b1 c d x : Fin 5}
    (hab : a ≠ b1) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b1 ≠ c) (hbd : b1 ≠ d) (hcd : c ≠ d)
    (hx : x = a ∨ x = b1 ∨ x = c) :
    H8_minDeg2 {zero5, single5 a, single5 b1, single5 c, single5 d,
      pair5 a b1, pair5 a c, pair5 d x} := by
  
  have hpair_card : ∀ u v1 v2 : Q5,
      v1 ≠ v2 → ham1 u v1 → ham1 u v2 →
      v1 ∈ ({zero5, single5 a, single5 b1, single5 c, single5 d,
        pair5 a b1, pair5 a c, pair5 d x} : Finset Q5) →
      v2 ∈ ({zero5, single5 a, single5 b1, single5 c, single5 d,
        pair5 a b1, pair5 a c, pair5 d x} : Finset Q5) →
      2 ≤ (({zero5, single5 a, single5 b1, single5 c, single5 d,
        pair5 a b1, pair5 a c, pair5 d x} : Finset Q5).filter fun y => ham1 u y).card := by
    intro u v1 v2 hne h1 h2 hm1 hm2
    calc 2 = ({v1, v2} : Finset Q5).card := (card_pair hne).symm
      _ ≤ _ := card_le_card fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨hm1, h1⟩
          · exact mem_filter.mpr ⟨hm2, h2⟩
  have h0s : ∀ i : Fin 5, ham1 zero5 (single5 i) := fun i =>
    (ham1_iff_exists_flip _ _).mpr ⟨i, (flip_zero i).symm⟩
  have hs0 : ∀ i : Fin 5, ham1 (single5 i) zero5 := fun i =>
    (ham1_iff_exists_flip _ _).mpr ⟨i, (flip_single_self i).symm⟩
  have hsp : ∀ {i j : Fin 5}, i ≠ j → ham1 (single5 i) (pair5 i j) := fun {i j} h =>
    (ham1_iff_exists_flip _ _).mpr ⟨j, (flip_single_ne h).symm⟩
  have hps : ∀ {i j : Fin 5}, i ≠ j → ham1 (pair5 i j) (single5 i) := fun {i j} h =>
    (ham1_iff_exists_flip _ _).mpr ⟨j, by rw [← flip_single_ne h, flip_flip]⟩
  have hdx : d ≠ x := by rcases hx with rfl | rfl | rfl; exact had.symm; exact hbd.symm; exact hcd.symm
  have hsx : single5 x ∈ ({zero5, single5 a, single5 b1, single5 c, single5 d,
      pair5 a b1, pair5 a c, pair5 d x} : Finset Q5) := by
    rcases hx with rfl | rfl | rfl <;> simp
  intro u hu; simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpair_card _ (single5 a) (single5 b1) (fun h => hab (single5_injective h))
      (h0s a) (h0s b1) (by simp) (by simp)
  · exact hpair_card _ zero5 (pair5 a b1) (fun h => by have := congrArg wt h; rw [wt_zero, wt_pair hab] at this; omega)
      (hs0 a) (hsp hab) (by simp) (by simp)
  · exact hpair_card _ zero5 (pair5 a b1) (fun h => by have := congrArg wt h; rw [wt_zero, wt_pair hab] at this; omega)
      (hs0 b1) (by rw [pair5_comm]; exact hsp hab.symm) (by simp) (by simp)
  · exact hpair_card _ zero5 (pair5 a c) (fun h => by have := congrArg wt h; rw [wt_zero, wt_pair hac] at this; omega)
      (hs0 c) (by rw [pair5_comm]; exact hsp hac.symm) (by simp) (by simp)
  · exact hpair_card _ zero5 (pair5 d x) (fun h => by have := congrArg wt h; rw [wt_zero, wt_pair hdx] at this; omega)
      (hs0 d) (hsp hdx) (by simp) (by simp)
  · exact hpair_card _ (single5 a) (single5 b1) (fun h => hab (single5_injective h))
      (hps hab) (by rw [pair5_comm]; exact hps hab.symm) (by simp) (by simp)
  · exact hpair_card _ (single5 a) (single5 c) (fun h => hac (single5_injective h))
      (hps hac) (by rw [pair5_comm]; exact hps hac.symm) (by simp) (by simp)
  · exact hpair_card _ (single5 d) (single5 x) (fun h => hdx (single5_injective h))
      (hps hdx) (by rw [pair5_comm]; exact hps hdx.symm) (by simp) hsx

lemma face3_minDeg2 {a : Q5} {I : Finset (Fin 5)} (hI : I.card = 3) :
    H8_minDeg2 (faceThrough a I) := by
  intro u hu
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hmem : ∀ k ∈ I, flip u k ∈ faceThrough a I := fun k hk => by
    rw [mem_faceThrough] at hu ⊢; intro l hl
    rw [flip_apply_ne u (fun h : l = k => hl (h ▸ hk))]; exact hu l hl
  have hne : flip u i ≠ flip u j := fun h => by
    have := congrFun h i; simp [flip, hij] at this
  calc 2 = ({flip u i, flip u j} : Finset Q5).card := (card_pair hne).symm
    _ ≤ _ := card_le_card fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨hmem i hi, (ham1_iff_exists_flip u _).mpr ⟨i, rfl⟩⟩
        · exact mem_filter.mpr ⟨hmem j hj, (ham1_iff_exists_flip u _).mpr ⟨j, rfl⟩⟩

lemma h8_minDeg2_refl (a : Q5) {S : Finset Q5} (h : H8_minDeg2 S) :
    H8_minDeg2 (S.image (refl a)) := by
  intro x hx; rw [mem_image_refl] at hx
  have heq : ((S.image (refl a)).filter fun y => ham1 x y).card =
      (S.filter fun y => ham1 (refl a x) y).card := by
    refine Finset.card_bij (fun y _ => refl a y) ?_ (fun _ _ _ _ h => refl_injective a h) ?_
    · intro y hy; obtain ⟨hyS, hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_image_refl a y S).mp hyS, (ham1_refl a).mpr hxy⟩
    · intro y hy; obtain ⟨hyS, hxy⟩ := mem_filter.mp hy
      exact ⟨refl a y, mem_filter.mpr ⟨by rw [mem_image_refl, refl_refl]; exact hyS,
        by simpa [refl_refl] using (ham1_refl a).mpr hxy⟩, refl_refl a y⟩
  rw [heq]; exact h _ hx

lemma refl_preserves_i6_wt_le2 {a b1 c : Fin 5} {r : Q5} (hab : a ≠ b1) (hac : a ≠ c) (hbc : b1 ≠ c)
    (hwt : ∀ z ∈ ({zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} : Finset Q5),
      wt (refl r z) ≤ 2) :
    r = zero5 ∨ r = single5 a := by
  -- Every coordinate outside {a, b1, c} must be false in r (else flip pair5 a b1 has wt >= 3)
  have hout : ∀ k : Fin 5, k ≠ a → k ≠ b1 → k ≠ c → r k = false := by
    intro k hka hkb hkc; cases hrk : r k
    · rfl
    · exfalso
      have h1 := hwt (pair5 a b1) (by simp)
      have h2 := hwt (pair5 a c) (by simp)
      have h3 := hwt (single5 b1) (by simp)
      have h4 := hwt (single5 c) (by simp)
      have h5 := hwt zero5 (by simp)
      -- check (r a, r b1, r c)
      have hge3 : ∀ z : Q5, z ∈ ({zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} : Finset Q5) →
          wt (refl r z) ≤ 2 := hwt
      cases hra : r a <;> cases hrb : r b1 <;> cases hrc : r c
      · have hw : 3 ≤ wt (refl r (pair5 a b1)) := by
          calc 3 = ({a, b1, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hab, hka.symm]), card_pair hkb.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;>
                  simp [refl, pair5, hra, hrb, hrk, hka, hkb]
        omega
      · have hw : 3 ≤ wt (refl r (pair5 a b1)) := by
          calc 3 = ({a, b1, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hab, hka.symm]), card_pair hkb.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;>
                  simp [refl, pair5, hra, hrb, hrk, hka, hkb]
        omega
      · have hw : 3 ≤ wt (refl r (pair5 a c)) := by
          calc 3 = ({a, c, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hac, hka.symm]), card_pair hkc.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with hl | hl | hl <;> rw [hl] <;>
                  simp [refl, pair5, hra, hrc, hrk, hka, hkc]
        omega
      · have hw : 3 ≤ wt (refl r (pair5 a c)) := by
          calc 3 = ({a, b1, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hab, hka.symm]), card_pair hkb.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl
                refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rcases hl with hl | hl | hl
                · rw [hl]; simp [refl, pair5, hra]
                · rw [hl]; simp [refl, pair5, hrb, hab.symm, hbc]
                · rw [hl]; simp [refl, pair5, hrk, hka, hkc]
        omega
      · have hw : 3 ≤ wt (refl r (single5 b1)) := by
          calc 3 = ({a, b1, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hab, hka.symm]), card_pair hkb.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with hl | hl | hl <;> rw [hl] <;>
                  simp [refl, single5, hra, hrb, hrk, hab, hka, hkb]
        omega
      · have hw : 3 ≤ wt (refl r (pair5 a b1)) := by
          calc 3 = ({b1, c, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hbc, hkb.symm]), card_pair hkc.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl
                refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rcases hl with hl | hl | hl
                · rw [hl]; simp [refl, pair5, hrb]
                · rw [hl]; simp [refl, pair5, hrc, hac.symm, hbc.symm]
                · rw [hl]; simp [refl, pair5, hrk, hka, hkb]
        omega
      · have hw : 3 ≤ wt (refl r (pair5 a c)) := by
          calc 3 = ({b1, c, k} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hbc, hkb.symm]), card_pair hkc.symm]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl
                refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rcases hl with hl | hl | hl
                · rw [hl]; simp [refl, pair5, hrb, hab.symm, hbc]
                · rw [hl]; simp [refl, pair5, hrc]
                · rw [hl]; simp [refl, pair5, hrk, hka, hkc]
        omega
      · have hw : 3 ≤ wt (refl r zero5) := by
          calc 3 = ({a, b1, c} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;>
                  simp [refl, zero5, hra, hrb, hrc]
        omega

  have h3_card : ∀ (u : Q5), u a = true → u b1 = true → u c = true → 3 ≤ wt u := by
    intro u h1 h2 h3
    calc 3 = ({a, b1, c} : Finset (Fin 5)).card := by
          rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      _ ≤ _ := card_le_card fun l hl => by
          simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;>
            simp [h1, h2, h3]
  cases hra : r a <;> cases hrb : r b1 <;> cases hrc : r c
  · left; funext k; by_cases h1 : k = a
    · subst h1; exact hra
    · by_cases h2 : k = b1
      · subst h2; exact hrb
      · by_cases h3 : k = c
        · subst h3; exact hrc
        · exact hout k h1 h2 h3
  · exfalso; have := hwt (pair5 a b1) (by simp)
    have := h3_card (refl r (pair5 a b1)) (by simp [refl, pair5, hra])
      (by simp [refl, pair5, hrb]) (by simp [refl, pair5, hrc, hac.symm, hbc.symm]); omega
  · exfalso; have := hwt (pair5 a c) (by simp)
    have := h3_card (refl r (pair5 a c)) (by simp [refl, pair5, hra])
      (by simp [refl, pair5, hrb, hab.symm, hbc]) (by simp [refl, pair5, hrc]); omega
  · exfalso; have := hwt (single5 a) (by simp)
    have := h3_card (refl r (single5 a)) (by simp [refl, single5, hra])
      (by simp [refl, single5, hrb, hab.symm]) (by simp [refl, single5, hrc, hac.symm]); omega
  · right; funext k; by_cases h1 : k = a
    · subst h1; simp [single5, hra]
    · by_cases h2 : k = b1
      · subst h2; simp [single5, hrb, hab.symm]
      · by_cases h3 : k = c
        · subst h3; simp [single5, hrc, hac.symm]
        · simp [single5, h1]; exact hout k h1 h2 h3
  · exfalso; have := hwt (single5 b1) (by simp)
    have := h3_card (refl r (single5 b1)) (by simp [refl, single5, hra, hab])
      (by simp [refl, single5, hrb]) (by simp [refl, single5, hrc, hbc.symm]); omega
  · exfalso; have := hwt (single5 c) (by simp)
    have := h3_card (refl r (single5 c)) (by simp [refl, single5, hra, hac])
      (by simp [refl, single5, hrb, hbc]) (by simp [refl, single5, hrc]); omega
  · exfalso; have := hwt zero5 (by simp)
    have := h3_card (refl r zero5) (by simp [refl, zero5, hra])
      (by simp [refl, zero5, hrb]) (by simp [refl, zero5, hrc]); omega

lemma refl_a_fixes_i6 (a b1 c : Fin 5) :
    (({zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} : Finset Q5).image
      (refl (single5 a))) =
    {zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} := by
  by_cases hab : a = b1
  · subst hab; by_cases hac : a = c
    · subst hac; ext z; simp only [mem_image_refl, mem_insert, mem_singleton]
      have hpa : pair5 a a = single5 a := by funext k; simp [pair5, single5]
      rw [hpa]; constructor
      · rintro (h | h | h | h | h | h)
        · right; left; simpa [refl_refl, refl_zero] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, refl_self] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, refl_self] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, refl_self] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, refl_self] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, refl_self] using congrArg (refl (single5 a)) h
      · rintro (rfl | h)
        · right; left; exact refl_zero (single5 a)
        · simp only [or_self] at h; rw [h]; left; exact refl_self (single5 a)
    · ext z; simp only [mem_image_refl, mem_insert, mem_singleton]
      have hpa : pair5 a a = single5 a := by funext k; simp [pair5, single5]
      rw [hpa]
      have h0 : refl (single5 a) zero5 = single5 a := refl_zero _
      have ha : refl (single5 a) (single5 a) = zero5 := refl_self _
      have hc : refl (single5 a) (single5 c) = pair5 a c := by
        rw [← flip_zero c, refl_flip, refl_zero, flip_single_ne hac]
      have hac' : refl (single5 a) (pair5 a c) = single5 c := by
        rw [← hc, refl_refl]
      constructor
      · intro h; rcases h with h | h | h | h | h | h
        · right; left; simpa [refl_refl, h0] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
        · right; right; right; right; right; simpa [refl_refl, hc] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
        · right; right; right; left; simpa [refl_refl, hac'] using congrArg (refl (single5 a)) h
      · rintro (h | h | h | h | h | h) <;> rw [h] <;> simp [h0, ha, hc, hac']
  · by_cases hac : a = c
    · subst hac; ext z; simp only [mem_image_refl, mem_insert, mem_singleton]
      have hpa : pair5 a a = single5 a := by funext k; simp [pair5, single5]
      rw [hpa]
      have h0 : refl (single5 a) zero5 = single5 a := refl_zero _
      have ha : refl (single5 a) (single5 a) = zero5 := refl_self _
      have hb : refl (single5 a) (single5 b1) = pair5 a b1 := by
        rw [← flip_zero b1, refl_flip, refl_zero, flip_single_ne hab]
      have hab' : refl (single5 a) (pair5 a b1) = single5 b1 := by rw [← hb, refl_refl]
      constructor
      · intro h; rcases h with h | h | h | h | h | h
        · right; left; simpa [refl_refl, h0] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
        · right; right; right; right; left; simpa [refl_refl, hb] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
        · right; right; left; simpa [refl_refl, hab'] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
      · rintro (h | h | h | h | h | h) <;> rw [h] <;> simp [h0, ha, hb, hab']
    · have h0 : refl (single5 a) zero5 = single5 a := refl_zero _
      have ha : refl (single5 a) (single5 a) = zero5 := refl_self _
      have hb : refl (single5 a) (single5 b1) = pair5 a b1 := by
        rw [← flip_zero b1, refl_flip, refl_zero, flip_single_ne hab]
      have hab' : refl (single5 a) (pair5 a b1) = single5 b1 := by rw [← hb, refl_refl]
      have hc : refl (single5 a) (single5 c) = pair5 a c := by
        rw [← flip_zero c, refl_flip, refl_zero, flip_single_ne hac]
      have hac' : refl (single5 a) (pair5 a c) = single5 c := by rw [← hc, refl_refl]
      ext z; simp only [mem_image_refl, mem_insert, mem_singleton]
      constructor
      · intro h; rcases h with h | h | h | h | h | h
        · right; left; simpa [refl_refl, h0] using congrArg (refl (single5 a)) h
        · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
        · right; right; right; right; left; simpa [refl_refl, hb] using congrArg (refl (single5 a)) h
        · right; right; right; right; right; simpa [refl_refl, hc] using congrArg (refl (single5 a)) h
        · right; right; left; simpa [refl_refl, hab'] using congrArg (refl (single5 a)) h
        · right; right; right; left; simpa [refl_refl, hac'] using congrArg (refl (single5 a)) h
      · rintro (h | h | h | h | h | h) <;> rw [h] <;> simp [h0, ha, hb, hab', hc, hac']

/-- For `H = (E, (E, F))` normalized downward: either `U` is a 3-face through `zero5`,
or `U = {0, a, b, c, d, ab, ac, dx}` with `x ∈ {a, b, c}`. -/
lemma branch_8_down_shape {U S6 E2 : Finset Q5} {r6 r2 : Q5}
    (hd : IsDown U) (hU : U.card = 8)
    (hdisj : Disjoint S6 E2) (hun : U = S6 ∪ E2)
    (hS6u : IsUnate r6 S6) (hS6c : S6.card = 6)
    (hS6s : ∃ a b1 c : Fin 5, a ≠ b1 ∧ a ≠ c ∧ b1 ≠ c ∧
      S6.image (refl r6) = {zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c})
    (hE2u : IsUnate r2 E2) (hE2c : E2.card = 2) :
    (∃ I : Finset (Fin 5), I.card = 3 ∧ U = faceThrough zero5 I) ∨
    (∃ a b1 c d x : Fin 5, a ≠ b1 ∧ a ≠ c ∧ a ≠ d ∧ b1 ≠ c ∧ b1 ≠ d ∧ c ≠ d ∧
      (x = a ∨ x = b1 ∨ x = c) ∧
      U = {zero5, single5 a, single5 b1, single5 c, single5 d,
        pair5 a b1, pair5 a c, pair5 d x}) := by
  by_cases hw3 : ∃ w ∈ U, 3 ≤ wt w
  · left; obtain ⟨w, hw, hwt⟩ := hw3
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :
        ∃ i : Fin 5, w i = true ∧ ∃ j : Fin 5, w j = true ∧ ∃ k : Fin 5, w k = true ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      have hc3 : 3 ≤ (univ.filter fun l : Fin 5 => w l = true).card := hwt
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (univ.filter fun l : Fin 5 => w l = true).card by omega)
      let s1 := (univ.filter fun l : Fin 5 => w l = true).erase i
      have hcard1 : 2 ≤ s1.card := by change 2 ≤ ((univ.filter fun l : Fin 5 => w l = true).erase i).card; rw [card_erase_of_mem hi]; omega
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (show 1 < s1.card by omega)
      exact ⟨i, (mem_filter.mp hi).2, j, (mem_filter.mp (mem_of_mem_erase hj)).2,
        k, (mem_filter.mp (mem_of_mem_erase hk)).2,
        (ne_of_mem_erase hj).symm, (ne_of_mem_erase hk).symm, hjk⟩
    have htr : triple5 i j k ∈ U := by
      refine isDown_le_mem hd hw fun l hl => ?_
      by_cases h1 : l = i
      · rw [h1, hi] at hl; cases hl
      · by_cases h2 : l = j
        · rw [h2, hj] at hl; cases hl
        · by_cases h3 : l = k
          · rw [h3, hk] at hl; cases hl
          · simp [triple5, h1, h2, h3]
    refine ⟨univ.filter fun l : Fin 5 => triple5 i j k l = true, ?_, ?_⟩
    · change wt (triple5 i j k) = 3; exact wt_triple hij hik hjk
    · exact faceThrough_zero_eq_of_wt_mem hd htr (wt_triple hij hik hjk) hU
  · right; push Not at hw3
    obtain ⟨a, b1, c, hab, hac, hbc, hI6⟩ := hS6s
    have hr6 : r6 = zero5 ∨ r6 = single5 a := by
      apply refl_preserves_i6_wt_le2 hab hac hbc
      intro z hz
      have hzm : refl r6 z ∈ S6 := (mem_image_refl r6 z S6).mp (by rw [hI6]; exact hz)
      have := hw3 (refl r6 z) (hun ▸ mem_union_left E2 hzm)
      omega
    have hS6eq : S6 = {zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} := by
      rcases hr6 with rfl | rfl
      · have hzero : S6.image (refl zero5) = S6 := by
          ext z; rw [mem_image_refl]
          have : refl zero5 z = z := by funext i; simp [refl, zero5]
          rw [this]
        rwa [hzero] at hI6
      · have h1 := congrArg (fun S => S.image (refl (single5 a))) hI6
        rw [refl_a_fixes_i6] at h1
        have hinv : (S6.image (refl (single5 a))).image (refl (single5 a)) = S6 := by
          ext z; simp [mem_image_refl, refl_refl]
        rw [hinv] at h1; exact h1
    obtain ⟨u, i, hE2eq⟩ := unate_two_edge hE2u hE2c
    have hmemE : ∀ z, z ∈ E2 ↔ z = u ∨ z = flip u i := fun z => by rw [hE2eq]; simp
    have hwt_le2_E : ∀ z ∈ E2, 1 ≤ wt z ∧ wt z ≤ 2 := fun z hz => by
      have hzU : z ∈ U := hun ▸ mem_union_right _ hz
      have h0S : zero5 ∈ S6 := by rw [hS6eq]; simp
      have hz0 : z ≠ zero5 := fun h => Finset.disjoint_left.mp hdisj h0S (h ▸ hz)
      have := hw3 z hzU; have := mt (wt_eq_zero_iff z).mp hz0; omega
    -- One element of E2 must have weight 1, the other weight 2 (since two wt-2 points aren't ham1, two wt-1 aren't ham1)
    have h12 : ∃ (p q : Q5), E2 = {p, q} ∧ wt p = 1 ∧ wt q = 2 ∧ ham1 p q := by
      have huE : u ∈ E2 := (hmemE u).mpr (Or.inl rfl)
      have hfE : flip u i ∈ E2 := (hmemE _).mpr (Or.inr rfl)
      have hhm : ham1 u (flip u i) := (ham1_iff_exists_flip _ _).mpr ⟨i, rfl⟩
      have hne_wt : wt u ≠ wt (flip u i) := fun h => wt_ne_ham1_eq_wt h hhm
      have := hwt_le2_E u huE; have := hwt_le2_E (flip u i) hfE
      by_cases hwu : wt u = 1
      · exact ⟨u, flip u i, hE2eq, hwu, by omega, hhm⟩
      · exact ⟨flip u i, u, by rw [hE2eq, pair_comm], by omega, by omega, by
          obtain ⟨j, hj⟩ := (ham1_iff_exists_flip _ _).mp hhm
          exact (ham1_iff_exists_flip _ _).mpr ⟨j, by rw [hj, flip_flip]⟩⟩
    obtain ⟨p, q, hE2pq, hwp, hwq, hpq⟩ := h12
    obtain ⟨d, rfl⟩ := (wt_eq_one_iff p).mp hwp
    have hd_not : d ≠ a ∧ d ≠ b1 ∧ d ≠ c := by
      have hdE : single5 d ∈ E2 := by rw [hE2pq]; simp
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
        exact Finset.disjoint_left.mp hdisj (by rw [hS6eq]; simp) hdE
    obtain ⟨x, hx_eq⟩ := (ham1_iff_exists_flip (single5 d) q).mp hpq
    have hdx : d ≠ x := by
      intro h; subst h; rw [flip_single_self] at hx_eq; rw [hx_eq, wt_zero] at hwq; omega
    have hqeq : q = pair5 d x := by rw [hx_eq, flip_single_ne hdx]
    have hxS : single5 x ∈ U := by
      have hqU : pair5 d x ∈ U := hun ▸ mem_union_right _ (by rw [hE2pq, hqeq]; simp)
      exact isDown_single_mem hd hqU (by simp [pair5])
    have hx_abc : x = a ∨ x = b1 ∨ x = c := by
      rw [hun, mem_union, hS6eq, hE2pq, hqeq] at hxS
      simp only [mem_insert, mem_singleton] at hxS
      rcases hxS with (h | h | h | h | h | h) | (h | h)
      · exact absurd h (single5_ne_zero x)
      · exact Or.inl (single5_injective h)
      · exact Or.inr (Or.inl (single5_injective h))
      · exact Or.inr (Or.inr (single5_injective h))
      · have := congrArg wt h; rw [wt_single, wt_pair hab] at this; omega
      · have := congrArg wt h; rw [wt_single, wt_pair hac] at this; omega
      · exact absurd (single5_injective h).symm hdx
      · have := congrArg wt h; rw [wt_single, wt_pair hdx] at this; omega
    refine ⟨a, b1, c, d, x, hab, hac, hd_not.1.symm, hbc, hd_not.2.1.symm, hd_not.2.2.symm, hx_abc, ?_⟩
    rw [hun, hS6eq, hE2pq, hqeq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ((h|h|h|h|h|h)|(h|h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · rintro (h|h|h|h|h|h|h|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr h)

lemma branch_8_minDeg2 {H : Finset Q5} {r : Q5} (hu : IsUnate r H) (hc : H.card = 8)
    (hshape : (∃ I : Finset (Fin 5), I.card = 3 ∧ H.image (refl r) = faceThrough zero5 I) ∨
      (∃ a b1 c d x : Fin 5, a ≠ b1 ∧ a ≠ c ∧ a ≠ d ∧ b1 ≠ c ∧ b1 ≠ d ∧ c ≠ d ∧
        (x = a ∨ x = b1 ∨ x = c) ∧
        H.image (refl r) = {zero5, single5 a, single5 b1, single5 c, single5 d,
          pair5 a b1, pair5 a c, pair5 d x})) :
    H8_minDeg2 H := by
  have hmd : H8_minDeg2 (H.image (refl r)) := by
    rcases hshape with ⟨I, hI, heq⟩ | ⟨a, b1, c, d, x, hab, hac, had, hbc, hbd, hcd, hx, heq⟩
    · rw [heq]; exact face3_minDeg2 hI
    · rw [heq]; exact h8_shape_minDeg2 hab hac had hbc hbd hcd hx
  have := h8_minDeg2_refl r hmd
  have hinv : (H.image (refl r)).image (refl r) = H := by ext z; simp [mem_image_refl, refl_refl]
  rwa [hinv] at this

lemma refl_h8_wt_le2 {a b1 c d x : Fin 5} {r : Q5}
    (hab : a ≠ b1) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b1 ≠ c) (hbd : b1 ≠ d) (hcd : c ≠ d)
    (hx : x = a ∨ x = b1 ∨ x = c)
    (hwt : ∀ z ∈ ({zero5, single5 a, single5 b1, single5 c, single5 d,
      pair5 a b1, pair5 a c, pair5 d x} : Finset Q5), wt (refl r z) ≤ 2) :
    r = zero5 ∨ (x = a ∧ r = single5 a) := by
  -- First, r must be zero5 or single5 a since I6 is a subset!
  have hr6 : r = zero5 ∨ r = single5 a := by
    apply refl_preserves_i6_wt_le2 hab hac hbc
    intro z hz; apply hwt z; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
  rcases hr6 with rfl | rfl
  · exact Or.inl rfl
  · right; refine ⟨?_, rfl⟩
    rcases hx with hxa | hxb | hxc
    · exact hxa
    · exfalso; have := hwt (pair5 d x) (by simp)
      rw [hxb] at this
      have hw : 3 ≤ wt (refl (single5 a) (pair5 d b1)) := by
        calc 3 = ({a, d, b1} : Finset (Fin 5)).card := by
              rw [card_insert_of_notMem (by simp [had, hab]), card_pair hbd.symm]
          _ ≤ _ := card_le_card fun l hl => by
              simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;>
                simp [refl, single5, pair5, had, had.symm, hab, hab.symm, hbd, hbd.symm]
      omega
    · exfalso; have := hwt (pair5 d x) (by simp)
      rw [hxc] at this
      have hw : 3 ≤ wt (refl (single5 a) (pair5 d c)) := by
        calc 3 = ({a, d, c} : Finset (Fin 5)).card := by
              rw [card_insert_of_notMem (by simp [had, hac]), card_pair hcd.symm]
          _ ≤ _ := card_le_card fun l hl => by
              simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl | rfl <;>
                simp [refl, single5, pair5, had, had.symm, hac, hac.symm, hcd, hcd.symm]
      omega

lemma isUnate_not_in_Uminus {I : Finset (Fin 5)} {d e : Fin 5}
    (hI : I.card = 3) (hdI : d ∉ I) (heI : e ∉ I) (hde : d ≠ e)
    {H : Finset Q5} {a8 : Q5} (hu : IsUnate a8 H) (hc : H.card = 8) (hmd : H8_minDeg2 H)
    (hsub : H ⊆ (faceThrough zero5 I).erase zero5 ∪
      ({single5 e} ∪ I.image (fun i => pair5 e i))) : False := by
  let Umin : Finset Q5 := (faceThrough zero5 I).erase zero5 ∪
    ({single5 e} ∪ I.image (fun i => pair5 e i))
  have ha8 : a8 ∈ H := isUnate_self_mem hu (card_pos.mp (by omega))
  have ha8U : a8 ∈ Umin := hsub ha8
  have hcard_le_7 : ∀ S : Finset Q5, H ⊆ S → S.card ≤ 7 → False := fun S hHS hSc => by
    have := Finset.card_le_card hHS; omega
  have he_layer : ∀ x ∈ Umin, x e = true → x ∈ ({single5 e} ∪ I.image (fun i => pair5 e i)) := by
    intro x hx hxe
    rcases mem_union.mp hx with h1 | h2
    · have := (mem_faceThrough zero5 I x).mp (mem_of_mem_erase h1) e heI
      simp [hxe, zero5] at this
    · exact h2
  have hno_e_out : ∀ x ∈ Umin, x e = false → x ∈ (faceThrough zero5 I).erase zero5 := by
    intro x hx hxe
    rcases mem_union.mp hx with h1 | h2
    · exact h1
    · rcases mem_union.mp h2 with h21 | h22
      · rw [mem_singleton] at h21; subst h21; simp [single5] at hxe
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h22; simp [pair5] at hxe
  by_cases hae : a8 e = true
  · -- H ⊆ {single5 e} ∪ I.image (pair5 e ·) ∪ I.image single5, card ≤ 1 + 3 + 3 = 7
    have hHS : H ⊆ ({single5 e} ∪ I.image (fun i => pair5 e i)) ∪ I.image single5 := by
      intro x hx
      cases hxe : x e
      · refine mem_union_right _ ?_
        have hfx : flip x e ∈ H := hu x hx e (by simp [hxe, hae])
        have hfe := he_layer (flip x e) (hsub hfx) (by simp [flip, hxe])
        rcases mem_union.mp hfe with h1 | h2
        · rw [mem_singleton] at h1
          have hx0 : x = zero5 := by
            have := congrArg (fun z => flip z e) h1
            rwa [flip_flip, flip_single_self] at this
          exfalso; have := hno_e_out x (hsub hx) hxe; exact (mem_erase.mp this).1 hx0
        · obtain ⟨i, hi, heq⟩ := mem_image.mp h2
          have hxi : x = single5 i := by
            have hfeq : x = flip (pair5 e i) e := by
              have := congrArg (fun z => flip z e) heq; simpa [flip_flip] using this.symm
            rw [hfeq]; funext k; by_cases hke : k = e
            · rw [hke]; simp [flip, pair5, single5, show e ≠ i from fun h => heI (h ▸ hi)]
            · simp [flip, pair5, single5, hke]
          exact mem_image.mpr ⟨i, hi, hxi.symm⟩
      · exact mem_union_left _ (he_layer x (hsub hx) hxe)
    refine hcard_le_7 _ hHS ?_
    calc _ ≤ ({single5 e} ∪ I.image (fun i => pair5 e i)).card + (I.image single5).card := card_union_le _ _
      _ ≤ (1 + (I.image (fun i => pair5 e i)).card) + I.card := by
          gcongr; · exact (card_union_le _ _).trans (by simp)
          · exact card_image_le
      _ ≤ (1 + I.card) + I.card := by gcongr; exact card_image_le
      _ ≤ 7 := by rw [hI]
  · have haef : a8 e = false := Bool.eq_false_iff.mpr hae
    have ha8F : a8 ∈ (faceThrough zero5 I).erase zero5 := hno_e_out a8 ha8U haef
    have ⟨i0, hi0I, ha8i0⟩ : ∃ i0 ∈ I, a8 i0 = true := by
      by_contra hall; push Not at hall
      have : a8 = zero5 := by
        funext k; by_cases hk : k ∈ I
        · exact Bool.eq_false_iff.mpr (hall k hk)
        · exact (mem_faceThrough zero5 I a8).mp (mem_of_mem_erase ha8F) k hk
      exact (mem_erase.mp ha8F).1 this
    -- For any j ∈ I with j ≠ i0, pair5 e j ∉ H (since flip i0 gives wt 3 outside Umin)
    have hno_other : ∀ j ∈ I, j ≠ i0 → pair5 e j ∉ H := by
      intro j hjI hji hmem
      have hei0 : j ≠ e := fun h => heI (h ▸ hjI)
      have hfl : flip (pair5 e j) i0 ∈ H := hu _ hmem i0 (by simp [pair5, ha8i0, hji.symm, show i0 ≠ e from fun h => heI (h ▸ hi0I)])
      have hflU := hsub hfl
      have hfle : flip (pair5 e j) i0 e = true := by
        rw [flip_apply_ne _ (fun h : e = i0 => heI (h ▸ hi0I))]; simp [pair5]
      have hflL := he_layer _ hflU hfle
      have hw : wt (flip (pair5 e j) i0) = 3 := by
        rw [wt_flip_false (by simp [pair5, hji.symm, show i0 ≠ e from fun h => heI (h ▸ hi0I)]), wt_pair hei0.symm]
      rcases mem_union.mp hflL with h1 | h2
      · rw [mem_singleton] at h1; rw [h1, wt_single] at hw; omega
      · obtain ⟨k, hkI, hk⟩ := mem_image.mp h2
        have hke : e ≠ k := fun h => heI (h ▸ hkI)
        rw [← hk, wt_pair hke] at hw; omega
    -- single5 e cannot be in H (only neighbor possibly in H is pair5 e i0)
    have hno_e : single5 e ∉ H := by
      intro heH
      have hle1 : (H.filter fun y => ham1 (single5 e) y).card ≤ 1 := by
        calc _ ≤ ({pair5 e i0} : Finset Q5).card := card_le_card fun y hy => by
              obtain ⟨hyH, hhy⟩ := mem_filter.mp hy
              rw [mem_singleton]
              obtain ⟨k, rfl⟩ := (ham1_iff_exists_flip _ _).mp hhy
              by_cases hke : k = e
              · rw [hke, flip_single_self] at hyH
                exfalso; rcases mem_union.mp (hsub hyH) with h1 | h2
                · exact (mem_erase.mp h1).1 rfl
                · rcases mem_union.mp h2 with h21 | h22
                  · rw [mem_singleton] at h21; exact single5_ne_zero _ h21.symm
                  · obtain ⟨j, hjI, hj⟩ := mem_image.mp h22
                    have := congrArg wt hj; rw [wt_pair (fun h : e = j => heI (h ▸ hjI)), wt_zero] at this; omega
              · have hfl := flip_single_ne (Ne.symm hke)
                rw [hfl] at hyH ⊢
                have hkI : k ∈ I := by
                  rcases mem_union.mp (hsub hyH) with h1 | h2
                  · have := (mem_faceThrough zero5 I _).mp (mem_of_mem_erase h1) e heI
                    simp [pair5, zero5] at this
                  · rcases mem_union.mp h2 with h21 | h22
                    · rw [mem_singleton] at h21; have := congrArg wt h21
                      rw [wt_pair (Ne.symm hke), wt_single] at this; omega
                    · obtain ⟨j, hjI, hj⟩ := mem_image.mp h22
                      have hk' : pair5 e j k = true := by rw [hj]; simp [pair5]
                      simp only [pair5, decide_eq_true_eq] at hk'
                      rcases hk' with rfl | rfl
                      · exact absurd rfl hke
                      · exact hjI
                by_cases hki : k = i0
                · rw [hki]
                · exact absurd hyH (hno_other k hkI hki)
          _ = 1 := card_singleton _
      have := hmd _ heH; omega
    -- pair5 e i0 cannot be in H (only neighbor possibly in H is single5 i0)
    have hno_ei0 : pair5 e i0 ∉ H := by
      intro hei0H
      have hei0 : e ≠ i0 := fun h => heI (h ▸ hi0I)
      have hle1 : (H.filter fun y => ham1 (pair5 e i0) y).card ≤ 1 := by
        calc _ ≤ ({single5 i0} : Finset Q5).card := card_le_card fun y hy => by
              obtain ⟨hyH, hhy⟩ := mem_filter.mp hy
              rw [mem_singleton]
              obtain ⟨k, rfl⟩ := (ham1_iff_exists_flip _ _).mp hhy
              by_cases hke : k = e
              · rw [hke]; funext l; by_cases hl : l = e
                · rw [hl]; simp [flip, pair5, single5, hei0]
                · simp [flip, pair5, single5, hl]
              · by_cases hki : k = i0
                · subst hki; exfalso
                  have heq : flip (pair5 e k) k = single5 e := by
                    funext l; by_cases hl : l = k
                    · subst hl; simp [flip, pair5, single5, hei0.symm]
                    · simp [flip, pair5, single5, hl]
                  rw [heq] at hyH; exact hno_e hyH
                · exfalso
                  have hye : flip (pair5 e i0) k e = true := by
                    rw [flip_apply_ne _ (Ne.symm hke)]; simp [pair5]
                  have hyL := he_layer _ (hsub hyH) hye
                  have hw : wt (flip (pair5 e i0) k) = 3 := by
                    rw [wt_flip_false (by simp [pair5, hke, hki]), wt_pair hei0]
                  rcases mem_union.mp hyL with h1 | h2
                  · rw [mem_singleton] at h1; rw [h1, wt_single] at hw; omega
                  · obtain ⟨j, hjI, hj⟩ := mem_image.mp h2
                    rw [← hj, wt_pair (fun h : e = j => heI (h ▸ hjI))] at hw; omega
          _ = 1 := card_singleton _
      have := hmd _ hei0H; omega
    -- Hence H ⊆ (faceThrough zero5 I).erase zero5, card = 7 < 8
    have hHS : H ⊆ (faceThrough zero5 I).erase zero5 := by
      intro x hx
      cases hxe : x e
      · exact hno_e_out x (hsub hx) hxe
      · exfalso
        have hL := he_layer x (hsub hx) hxe
        rcases mem_union.mp hL with h1 | h2
        · rw [mem_singleton] at h1; exact hno_e (h1 ▸ hx)
        · obtain ⟨j, hjI, rfl⟩ := mem_image.mp h2
          by_cases hji : j = i0
          · subst hji; exact hno_ei0 hx
          · exact hno_other j hjI hji hx
    refine hcard_le_7 _ hHS ?_
    rw [card_erase_of_mem (self_mem_faceThrough zero5 I), card_faceThrough, hI]; norm_num

lemma faceThrough_eq_downHull_max (I : Finset (Fin 5)) :
    faceThrough zero5 I = downHull {fun i => decide (i ∈ I)} := by
  ext z
  simp only [mem_faceThrough, downHull, unateHull, mem_filter, mem_univ, true_and, mem_singleton, zero5]
  constructor
  · intro h; exact ⟨_, rfl, fun i hi => h i (by simpa using hi)⟩
  · rintro ⟨_, rfl, h⟩ i hi; exact h i (by simp [hi])

lemma card_two_wt3_ge12 {w1 w2 : Q5} (hw1 : wt w1 = 3) (hw2 : wt w2 = 3) (hne : w1 ≠ w2) :
    12 ≤ (downHull {w1} ∪ downHull {w2}).card ∧
    ((downHull {w1} ∪ downHull {w2}).card = 12 →
      ∃ I : Finset (Fin 5), ∃ c d : Fin 5,
        I.card = 2 ∧ c ∉ I ∧ d ∉ I ∧ c ≠ d ∧
        (univ.filter fun i : Fin 5 => w1 i = true) = insert c I ∧
        (univ.filter fun i : Fin 5 => w2 i = true) = insert d I) := by
  let I1 := univ.filter fun i : Fin 5 => w1 i = true
  let I2 := univ.filter fun i : Fin 5 => w2 i = true
  have h1 : I1.card = 3 := hw1
  have h2 : I2.card = 3 := hw2
  have hd1 : downHull {w1} = faceThrough zero5 I1 := by
    convert (faceThrough_eq_downHull_max I1).symm using 2
    ext z; simp [I1]
  have hd2 : downHull {w2} = faceThrough zero5 I2 := by
    convert (faceThrough_eq_downHull_max I2).symm using 2
    ext z; simp [I2]
  have hinter : faceThrough zero5 I1 ∩ faceThrough zero5 I2 = faceThrough zero5 (I1 ∩ I2) := by
    ext z; simp only [mem_inter, mem_faceThrough, zero5]
    constructor
    · rintro ⟨ha, hb⟩ i hi; by_cases hi1 : i ∈ I1
      · exact hb i (fun hi2 => hi ⟨hi1, hi2⟩)
      · exact ha i hi1
    · intro h; exact ⟨fun i hi => h i (fun hm => hi hm.1),
        fun i hi => h i (fun hm => hi hm.2)⟩
  have hcard_u : (downHull {w1} ∪ downHull {w2}).card + 2 ^ (I1 ∩ I2).card = 16 := by
    have hcu := Finset.card_union_add_card_inter (faceThrough zero5 I1) (faceThrough zero5 I2)
    rw [hinter, card_faceThrough, card_faceThrough, card_faceThrough, h1, h2] at hcu
    rw [hd1, hd2]; omega
  have hinter_le : (I1 ∩ I2).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have heq1 : I1 ∩ I2 = I1 := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    have heq2 : I1 ∩ I2 = I2 := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    have heq : I1 = I2 := heq1.symm.trans heq2
    apply hne; funext i
    have := congrArg (fun S => decide (i ∈ S)) heq
    simp [I1, I2] at this; exact this
  constructor
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hinter_le; omega
  · intro hc12
    have hpow : 2 ^ (I1 ∩ I2).card = 4 := by omega
    have hi2 : (I1 ∩ I2).card = 2 := by
      by_contra hne2; have : (I1 ∩ I2).card ≤ 1 := by omega
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) this; omega
    have hc1 : (I1 \ (I1 ∩ I2)).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_left, h1, hi2]
    have hc2 : (I2 \ (I1 ∩ I2)).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_right, h2, hi2]
    obtain ⟨c, hc_eq⟩ := card_eq_one.mp hc1
    obtain ⟨d, hd_eq⟩ := card_eq_one.mp hc2
    have hc1m : c ∈ I1 := (mem_sdiff.mp (by rw [hc_eq]; simp)).1
    have hcni : c ∉ I1 ∩ I2 := (mem_sdiff.mp (by rw [hc_eq]; simp)).2
    have hd2m : d ∈ I2 := (mem_sdiff.mp (by rw [hd_eq]; simp)).1
    have hdni : d ∉ I1 ∩ I2 := (mem_sdiff.mp (by rw [hd_eq]; simp)).2
    have hcd : c ≠ d := fun h => by
      subst h; exact hcni (mem_inter.mpr ⟨hc1m, hd2m⟩)
    refine ⟨I1 ∩ I2, c, d, hi2, hcni, hdni, hcd, ?_, ?_⟩
    · ext k; by_cases hk : k ∈ I1 ∩ I2
      · exact ⟨fun _ => mem_insert_of_mem hk, fun _ => (mem_inter.mp hk).1⟩
      · simp only [mem_insert, hk, or_false]
        constructor
        · intro hk1; have : k ∈ I1 \ (I1 ∩ I2) := mem_sdiff.mpr ⟨hk1, hk⟩
          rwa [hc_eq, mem_singleton] at this
        · rintro rfl; exact hc1m
    · ext k; by_cases hk : k ∈ I1 ∩ I2
      · exact ⟨fun _ => mem_insert_of_mem hk, fun _ => (mem_inter.mp hk).2⟩
      · simp only [mem_insert, hk, or_false]
        constructor
        · intro hk2; have : k ∈ I2 \ (I1 ∩ I2) := mem_sdiff.mpr ⟨hk2, hk⟩
          rwa [hd_eq, mem_singleton] at this
        · rintro rfl; exact hd2m

lemma card_three_wt3_ge14 {U : Finset Q5} (hd : IsDown U) (hU : U.card ≤ 13)
    {w1 w2 w3 : Q5} (hw1 : w1 ∈ U) (hw2 : w2 ∈ U) (hw3 : w3 ∈ U)
    (ht1 : wt w1 = 3) (ht2 : wt w2 = 3) (ht3 : wt w3 = 3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) : False := by
  -- Helper: downHull {w} ⊆ U
  have hsub1 : downHull {w1} ⊆ U := fun z hz => by
    rw [downHull, unateHull, mem_filter] at hz; obtain ⟨_, y, hy, h⟩ := hz
    rw [mem_singleton] at hy; subst hy; exact isDown_le_mem hd hw1 h
  have hsub2 : downHull {w2} ⊆ U := fun z hz => by
    rw [downHull, unateHull, mem_filter] at hz; obtain ⟨_, y, hy, h⟩ := hz
    rw [mem_singleton] at hy; subst hy; exact isDown_le_mem hd hw2 h
  have hsub3 : downHull {w3} ⊆ U := fun z hz => by
    rw [downHull, unateHull, mem_filter] at hz; obtain ⟨_, y, hy, h⟩ := hz
    rw [mem_singleton] at hy; subst hy; exact isDown_le_mem hd hw3 h
  have h12_ge := (card_two_wt3_ge12 ht1 ht2 h12).1
  have h12_le : (downHull {w1} ∪ downHull {w2}).card ≤ 13 := (card_le_card (union_subset hsub1 hsub2)).trans hU
  have h12_eq : (downHull {w1} ∪ downHull {w2}).card = 12 ∨
      (downHull {w1} ∪ downHull {w2}).card = 13 := by omega
  rcases h12_eq with hc12 | hc12
  · obtain ⟨I, c, d, hI, hcI, hdI, hcd, hI1, hI2⟩ := (card_two_wt3_ge12 ht1 ht2 h12).2 hc12
    have hI_mem : ∀ z, z ∈ downHull {w1} ∪ downHull {w2} ↔
        (∀ k : Fin 5, k ∉ I → k ≠ c → k ≠ d → z k = false) ∧ ¬ (z c = true ∧ z d = true) := by
      intro z
      have hd1 : downHull {w1} = faceThrough zero5 (insert c I) := by
        convert (faceThrough_eq_downHull_max (insert c I)).symm using 2
        ext y; simp [← hI1]
      have hd2 : downHull {w2} = faceThrough zero5 (insert d I) := by
        convert (faceThrough_eq_downHull_max (insert d I)).symm using 2
        ext y; simp [← hI2]
      rw [hd1, hd2, mem_union, mem_faceThrough, mem_faceThrough]
      constructor
      · rintro (h1 | h2)
        · exact ⟨fun k hkI hkc hkd => h1 k (by simp [hkI, hkc]),
            fun ⟨_, hzd⟩ => by have := h1 d (by simp [hdI, hcd.symm]); simp [hzd, zero5] at this⟩
        · exact ⟨fun k hkI hkc hkd => h2 k (by simp [hkI, hkd]),
            fun ⟨hzc, _⟩ => by have := h2 c (by simp [hcI, hcd]); simp [hzc, zero5] at this⟩
      · rintro ⟨hout, hncd⟩
        cases hzc : z c
        · right; intro k hk; simp only [mem_insert, not_or] at hk
          by_cases hkc : k = c
          · subst hkc; exact hzc
          · exact hout k hk.2 hkc hk.1
        · left; intro k hk; simp only [mem_insert, not_or] at hk
          by_cases hkd : k = d
          · subst hkd; cases hzd : z k
            · rfl
            · exact absurd ⟨hzc, hzd⟩ hncd
          · exact hout k hk.2 hk.1 hkd
    let I3 := univ.filter fun i : Fin 5 => w3 i = true
    have hI3_card : I3.card = 3 := ht3
    have hI3_ne1 : I3 ≠ insert c I := fun h => h13 (by
      rw [← hI1] at h; funext i; have := congrArg (fun S => decide (i ∈ S)) h
      simp [I3] at this; exact this.symm)
    have hI3_ne2 : I3 ≠ insert d I := fun h => h23 (by
      rw [← hI2] at h; funext i; have := congrArg (fun S => decide (i ∈ S)) h
      simp [I3] at this; exact this.symm)
    have hw3_not : w3 ∉ downHull {w1} ∪ downHull {w2} := by
      intro hm; rw [hI_mem] at hm
      have hsubI3 : I3 ⊆ insert c (insert d I) := by
        intro k hk; by_contra hn; simp only [mem_insert, not_or] at hn
        have := hm.1 k hn.2.2 hn.1 hn.2.1; simp [I3, this] at hk
      have hsub_or : c ∉ I3 ∨ d ∉ I3 := by
        by_contra hb; push Not at hb
        exact hm.2 ⟨(mem_filter.mp hb.1).2, (mem_filter.mp hb.2).2⟩
      rcases hsub_or with hnc | hnd
      · have : I3 ⊆ insert d I := fun k hk => by
          have := hsubI3 hk; simp only [mem_insert] at this ⊢
          rcases this with rfl | h'
          · exact absurd hk hnc
          · exact h'
        exact hI3_ne2 (Finset.eq_of_subset_of_card_le this (by rw [card_insert_of_notMem hdI, hI, hI3_card]))
      · have : I3 ⊆ insert c I := fun k hk => by
          have := hsubI3 hk; simp only [mem_insert] at this ⊢
          rcases this with rfl | rfl | h'
          · exact Or.inl rfl
          · exact absurd hk hnd
          · exact Or.inr h'
        exact hI3_ne1 (Finset.eq_of_subset_of_card_le this (by rw [card_insert_of_notMem hcI, hI, hI3_card]))
    -- Need a SECOND element of downHull {w3} not in R!
    have htwo_out : ∃ z ∈ downHull {w3}, z ≠ w3 ∧ z ∉ downHull {w1} ∪ downHull {w2} := by
      by_cases hout : ∃ e ∈ I3, e ∉ I ∧ e ≠ c ∧ e ≠ d
      · obtain ⟨e, he3, heI, hec, hed⟩ := hout
        refine ⟨single5 e, ?_, ?_, ?_⟩
        · rw [downHull, unateHull, mem_filter]; refine ⟨mem_univ _, w3, mem_singleton_self _, fun k hk => ?_⟩
          have hkne : k ≠ e := fun h => by rw [h, (mem_filter.mp he3).2] at hk; simp [zero5] at hk
          simp [single5, hkne, zero5]
        · intro h; have := congrArg wt h; rw [wt_single, ht3] at this; omega
        · intro hm; rw [hI_mem] at hm; have := hm.1 e heI hec hed; simp [single5] at this
      · push Not at hout
        have hc3 : c ∈ I3 := by
          by_contra hnc; apply hI3_ne2
          refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by rw [card_insert_of_notMem hdI, hI, hI3_card])
          by_cases hkI : k ∈ I
          · exact mem_insert_of_mem hkI
          · by_cases hkd : k = d
            · exact hkd ▸ mem_insert_self _ _
            · exact absurd (hout k hk hkI (fun h => hnc (h ▸ hk))) hkd
        have hd3 : d ∈ I3 := by
          by_contra hnd; apply hI3_ne1
          refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by rw [card_insert_of_notMem hcI, hI, hI3_card])
          by_cases hkI : k ∈ I
          · exact mem_insert_of_mem hkI
          · by_cases hkc : k = c
            · exact hkc ▸ mem_insert_self _ _
            · exact absurd (by rw [← hout k hk hkI hkc]; exact hk) hnd
        refine ⟨pair5 c d, ?_, ?_, ?_⟩
        · rw [downHull, unateHull, mem_filter]; refine ⟨mem_univ _, w3, mem_singleton_self _, fun k hk => ?_⟩
          have hkc : k ≠ c := fun h => by rw [h, (mem_filter.mp hc3).2] at hk; simp [zero5] at hk
          have hkd : k ≠ d := fun h => by rw [h, (mem_filter.mp hd3).2] at hk; simp [zero5] at hk
          simp [pair5, hkc, hkd, zero5]
        · intro h; have := congrArg wt h; rw [wt_pair hcd, ht3] at this; omega
        · intro hm; rw [hI_mem] at hm; exact hm.2 ⟨by simp [pair5], by simp [pair5]⟩
    obtain ⟨z, hz3, hzw3, hzR⟩ := htwo_out
    have hsub14 : (downHull {w1} ∪ downHull {w2}) ∪ {w3, z} ⊆ U := by
      intro x hx; rcases mem_union.mp hx with h | h
      · exact (union_subset hsub1 hsub2) h
      · simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl
        · exact hw3
        · exact hsub3 hz3
    have hdisj14 : Disjoint (downHull {w1} ∪ downHull {w2}) {w3, z} := by
      rw [Finset.disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub14
    rw [Finset.card_union_of_disjoint hdisj14, hc12, card_pair hzw3.symm] at hle; omega
  · -- hc12 = 13 impossible since 16 - 2^k is even for k >= 1 (16 - 1 = 15, 16 - 2 = 14, 16 - 4 = 12)
    have h12_eq16 := (card_two_wt3_ge12 ht1 ht2 h12).1
    let I1 := univ.filter fun i : Fin 5 => w1 i = true
    let I2 := univ.filter fun i : Fin 5 => w2 i = true
    have hd1 : downHull {w1} = faceThrough zero5 I1 := by
      rw [faceThrough_eq_downHull_max I1]; congr 1; ext z; simp only [mem_singleton]; constructor <;> (intro h; subst h; funext i; simp [I1])
    have hd2 : downHull {w2} = faceThrough zero5 I2 := by
      rw [faceThrough_eq_downHull_max I2]; congr 1; ext z; simp only [mem_singleton]; constructor <;> (intro h; subst h; funext i; simp [I2])
    have hinter : faceThrough zero5 I1 ∩ faceThrough zero5 I2 = faceThrough zero5 (I1 ∩ I2) := by
      ext z; simp only [mem_inter, mem_faceThrough, zero5]
      exact ⟨fun ⟨ha, hb⟩ i hi => by by_cases h : i ∈ I1; exact hb i (fun h2 => hi ⟨h, h2⟩); exact ha i h,
        fun h => ⟨fun i hi => h i (fun hm => hi hm.1), fun i hi => h i (fun hm => hi hm.2)⟩⟩
    have hsum := Finset.card_union_add_card_inter (faceThrough zero5 I1) (faceThrough zero5 I2)
    rw [hinter, card_faceThrough, card_faceThrough, card_faceThrough,
      show I1.card = 3 from ht1, show I2.card = 3 from ht2, ← hd1, ← hd2, hc12] at hsum
    have : 2 ^ (I1 ∩ I2).card = 3 := by omega
    cases hkk : (I1 ∩ I2).card <;> rw [hkk] at this
    · omega
    · next k => have : Even (2 ^ (k + 1)) := ⟨2 ^ k, by ring⟩; obtain ⟨m, hm⟩ := this; omega

/-- Helper: in `Q5`, a down-set `U` of size 13 with `countOne U e = 0` has `minCount` `(0,5,5,6,6)`. -/
lemma branch_13_four_axes {U : Finset Q5} (hd : IsDown U) (hU : U.card = 13)
    {e : Fin 5} (he : ∀ x ∈ U, x e = false) :
    ∀ i : Fin 5, i = e → minCount U i = 0 ∧
      ∃ j1 j2 j3 j4 : Fin 5,
        j1 ≠ e ∧ j2 ≠ e ∧ j3 ≠ e ∧ j4 ≠ e ∧
        j1 ≠ j2 ∧ j1 ≠ j3 ∧ j1 ≠ j4 ∧ j2 ≠ j3 ∧ j2 ≠ j4 ∧ j3 ≠ j4 ∧
        minCount U j1 = 5 ∧ minCount U j2 = 5 ∧ minCount U j3 = 6 ∧ minCount U j4 = 6 := by
  intro i hi; rw [hi]
  refine ⟨by rw [minCount_eq_countOne_of_isDown hd]; unfold countOne
             rw [card_eq_zero, filter_eq_empty_iff]; intro x hx; simp [he x hx], ?_⟩
  let Q4 : Finset Q5 := faceThrough zero5 (univ.erase e)
  have hUQ4 : U ⊆ Q4 := fun x hx => (mem_faceThrough zero5 _ x).mpr fun k hk => by
    have : k = e := by by_contra hne; exact hk (mem_erase.mpr ⟨hne, mem_univ _⟩)
    subst this; exact he x hx
  have hQ4c : Q4.card = 16 := by rw [card_faceThrough, card_erase_of_mem (mem_univ e)]; norm_num
  let C : Finset Q5 := Q4 \ U
  have hCc : C.card = 3 := by rw [card_sdiff_of_subset hUQ4, hQ4c, hU]
  let top : Q5 := fun k => decide (k ≠ e)
  have hCup : IsDown (C.image (refl top)) := by
    intro x hx k hxk; rw [mem_image_refl] at hx ⊢; rw [refl_flip]
    obtain ⟨hxQ, hxNU⟩ := mem_sdiff.mp hx
    have hke : k ≠ e := by
      rintro rfl; have hz0 : refl top x k = false := (mem_faceThrough zero5 _ _).mp hxQ k (notMem_erase k univ)
      have hx' : x k = false := by
        simp only [refl, top, ne_eq, not_true_eq_false, decide_false] at hz0
        cases h : x k <;> simp [h] at hz0 ⊢
      rw [hx'] at hxk; cases hxk
    have hxk_f : refl top x k = false := by
      simp [refl, top, hke] at hxk ⊢; exact hxk
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_faceThrough]; intro l hl
      have : l = e := by by_contra hne; exact hl (mem_erase.mpr ⟨hne, mem_univ _⟩)
      subst this; rw [flip_apply_ne _ (Ne.symm hke)]
      exact (mem_faceThrough zero5 _ _).mp hxQ l hl
    · intro hmem; apply hxNU
      have htk : flip (refl top x) k k = true := by simp [flip, hxk_f]
      simpa [flip_flip] using hd _ hmem k htk
  obtain ⟨j1, j2, hj12, hCeq⟩ := down_three_exact hCup (by rw [card_image_refl]; exact hCc)
  have hne_e : ∀ j, single5 j ∈ C.image (refl top) → j ≠ e := by
    intro j hj hje; subst hje
    rw [mem_image_refl] at hj
    have h1 := (mem_faceThrough zero5 _ _).mp (mem_sdiff.mp hj).1 j (notMem_erase j univ)
    simp [refl, top, single5, zero5] at h1
  have hj1e : j1 ≠ e := hne_e j1 (by rw [hCeq]; simp)
  have hj2e : j2 ≠ e := hne_e j2 (by rw [hCeq]; simp)
  have hrem2 : ((univ.erase e).erase j1 |>.erase j2).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hj12.symm, mem_erase.mpr ⟨hj2e, mem_univ _⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hj1e, mem_univ _⟩),
        card_erase_of_mem (mem_univ _)]; norm_num
  obtain ⟨j3, j4, hj34, hrem_eq⟩ := card_eq_two.mp hrem2
  have hj3m : j3 ∈ ((univ.erase e).erase j1).erase j2 := by rw [hrem_eq]; simp
  have hj4m : j4 ∈ ((univ.erase e).erase j1).erase j2 := by rw [hrem_eq]; simp
  have hj3e : j3 ≠ e := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj3m))).1
  have hj31 : j1 ≠ j3 := (ne_of_mem_erase (mem_of_mem_erase hj3m)).symm
  have hj32 : j2 ≠ j3 := (ne_of_mem_erase hj3m).symm
  have hj4e : j4 ≠ e := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj4m))).1
  have hj41 : j1 ≠ j4 := (ne_of_mem_erase (mem_of_mem_erase hj4m)).symm
  have hj42 : j2 ≠ j4 := (ne_of_mem_erase hj4m).symm
  have hcnt : ∀ k : Fin 5, k ≠ e → countOne Q4 k = 8 ∧
      countOne U k + countOne C k = 8 := by
    intro k hke
    have hq8 : countOne Q4 k = 8 := by
      have := countOne_faceThrough_zero_mem (I := univ.erase e) (mem_erase.mpr ⟨hke, mem_univ _⟩)
      rw [card_erase_of_mem (mem_univ e)] at this; norm_num at this; exact this
    have hun : Q4 = U ∪ C := (union_sdiff_of_subset hUQ4).symm
    have hsum : countOne Q4 k = countOne U k + countOne C k := by
      unfold countOne; rw [hun, filter_union, card_union_of_disjoint]
      exact Finset.disjoint_filter_filter disjoint_sdiff_self_right
    exact ⟨hq8, by omega⟩
  have hCcnt : ∀ k : Fin 5, k ≠ e → countOne C k = 3 - (if k = j1 ∨ k = j2 then 1 else 0) := by
    intro k hke
    have hCeq' : C = {top, flip top j1, flip top j2} := by
      ext z
      have hz : z ∈ C ↔ refl top z ∈ C.image (refl top) := by rw [mem_image_refl, refl_refl]
      rw [hz, hCeq]; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        · left; simpa [refl_refl, refl_zero] using congrArg (refl top) h
        · right; left; rw [← flip_zero] at h
          simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl top) h
        · right; right; rw [← flip_zero] at h
          simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl top) h
      · rintro (rfl | rfl | rfl)
        · left; exact refl_self top
        · right; left; rw [refl_flip, refl_self, flip_zero]
        · right; right; rw [refl_flip, refl_self, flip_zero]
    rw [hCeq']; unfold countOne
    have hne1 : top ≠ flip top j1 := fun h => by
      have := congrFun h j1; simp [flip, top, hj1e] at this
    have hne2 : top ≠ flip top j2 := fun h => by
      have := congrFun h j2; simp [flip, top, hj2e] at this
    have hne12 : flip top j1 ≠ flip top j2 := fun h => by
      have := congrFun h j1; simp [flip, top, hj1e, hj12] at this
    by_cases h1 : k = j1
    · subst h1; simp [filter_insert, filter_singleton, flip, top, hke, hj12]
    · by_cases h2 : k = j2
      · subst h2; simp [filter_insert, filter_singleton, flip, top, hke, hj12.symm]
      · simp only [h1, h2, or_self, ↓reduceIte, Nat.sub_zero]
        have ht1 : top k = true := by simp [top, hke]
        have ht2 : flip top j1 k = true := by rw [flip_apply_ne _ h1]; exact ht1
        have ht3 : flip top j2 k = true := by rw [flip_apply_ne _ h2]; exact ht1
        rw [filter_insert, if_pos ht1, filter_insert, if_pos ht2, filter_singleton, if_pos ht3]
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne12]
  refine ⟨j3, j4, j1, j2, hj3e, hj4e, hj1e, hj2e, hj34, hj31.symm, hj32.symm, hj41.symm, hj42.symm, hj12, ?_, ?_, ?_, ?_⟩
  · rw [minCount_eq_countOne_of_isDown hd]
    have hs := (hcnt j3 hj3e).2; have hc := hCcnt j3 hj3e; simp only [hj31.symm, hj32.symm, or_self, ↓reduceIte] at hc; omega
  · rw [minCount_eq_countOne_of_isDown hd]
    have hs := (hcnt j4 hj4e).2; have hc := hCcnt j4 hj4e; simp only [hj41.symm, hj42.symm, or_self, ↓reduceIte] at hc; omega
  · rw [minCount_eq_countOne_of_isDown hd]
    have hs := (hcnt j1 hj1e).2; have hc := hCcnt j1 hj1e; simp only [true_or, ↓reduceIte] at hc; omega
  · rw [minCount_eq_countOne_of_isDown hd]
    have hs := (hcnt j2 hj2e).2; have hc := hCcnt j2 hj2e; simp only [or_true, ↓reduceIte] at hc; omega

def ValidACounts (m : Fin 5 → ℕ) : Prop :=
  (∃ e j1 j2 j3 j4 : Fin 5,
    e ≠ j1 ∧ e ≠ j2 ∧ e ≠ j3 ∧ e ≠ j4 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j1 ≠ j4 ∧
    j2 ≠ j3 ∧ j2 ≠ j4 ∧ j3 ≠ j4 ∧
    m e = 0 ∧ m j1 = 5 ∧ m j2 = 5 ∧ m j3 = 6 ∧ m j4 = 6) ∨
  ((∀ i : Fin 5, 2 ≤ m i) ∧ (∑ i : Fin 5, m i = 20) ∧
    (univ.filter fun i : Fin 5 => m i = 6).card ≤ 1)

def ValidBCounts (m : Fin 5 → ℕ) : Prop :=
  (∃ a b1 c d e : Fin 5,
    a ≠ b1 ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b1 ≠ c ∧ b1 ≠ d ∧ b1 ≠ e ∧
    c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    ((m a = 0 ∧ m b1 = 7 ∧ m c = 7 ∧ m d = 7 ∧ m e = 7) ∨
     (m a = 2 ∧ m b1 = 5 ∧ m c = 5 ∧ m d = 6 ∧ m e = 7) ∨
     (m a = 2 ∧ m b1 = 5 ∧ m c = 6 ∧ m d = 6 ∧ m e = 6)))

lemma branch_13_counts {A H P E : Finset Q5} {rA rH rP rE : Q5}
    (hAu : IsUnate rA A) (hAc : A.card = 13)
    (hHP_disj : Disjoint H P) (hHPE_disj : Disjoint (H ∪ P) E)
    (hAeq : A = (H ∪ P) ∪ E)
    (hHu : IsUnate rH H) (hHc : H.card = 8) (hHmd : H8_minDeg2 H)
    (hHsh : (∃ I : Finset (Fin 5), I.card = 3 ∧ H.image (refl rH) = faceThrough zero5 I) ∨
      (∃ a b1 c d x : Fin 5, a ≠ b1 ∧ a ≠ c ∧ a ≠ d ∧ b1 ≠ c ∧ b1 ≠ d ∧ c ≠ d ∧
        (x = a ∨ x = b1 ∨ x = c) ∧
        H.image (refl rH) = {zero5, single5 a, single5 b1, single5 c, single5 d,
          pair5 a b1, pair5 a c, pair5 d x}))
    (hPu : IsUnate rP P) (hPc : P.card = 3)
    (hEu : IsUnate rE E) (hEc : E.card = 2)
    (hPEu : IsUnate (rP) (H ∪ P) ∨ ∃ rHP, IsUnate rHP (H ∪ P)) :
    ValidACounts (minCount A) := by
  -- Actually we pass `rHP : Q5` directly in the caller; normalize everything by `refl rA`!
  let U := A.image (refl rA)
  let H' := H.image (refl rA)
  let P' := P.image (refl rA)
  let E' := E.image (refl rA)
  have hd : IsDown U := (isUnate_iff_isDown_refl rA A).mp hAu
  have hUc : U.card = 13 := by rw [card_image_refl]; exact hAc
  have hH'c : H'.card = 8 := by rw [card_image_refl]; exact hHc
  have hP'c : P'.card = 3 := by rw [card_image_refl]; exact hPc
  have hE'c : E'.card = 2 := by rw [card_image_refl]; exact hEc
  have hH'u : IsUnate (refl rA rH) H' := by
    rw [isUnate_iff_isDown_refl]
    have heq : H'.image (refl (refl rA rH)) = H.image (refl rH) := by
      ext z; simp only [H', mem_image_refl]
      convert Iff.rfl using 2; funext i; simp only [refl]
      cases rA i <;> cases rH i <;> cases z i <;> rfl
    rw [heq]; exact (isUnate_iff_isDown_refl rH H).mp hHu
  have hP'u : IsUnate (refl rA rP) P' := by
    rw [isUnate_iff_isDown_refl]
    have heq : P'.image (refl (refl rA rP)) = P.image (refl rP) := by
      ext z; simp only [P', mem_image_refl]
      convert Iff.rfl using 2; funext i; simp only [refl]
      cases rA i <;> cases rP i <;> cases z i <;> rfl
    rw [heq]; exact (isUnate_iff_isDown_refl rP P).mp hPu
  have hE'u : IsUnate (refl rA rE) E' := by
    rw [isUnate_iff_isDown_refl]
    have heq : E'.image (refl (refl rA rE)) = E.image (refl rE) := by
      ext z; simp only [E', mem_image_refl]
      convert Iff.rfl using 2; funext i; simp only [refl]
      cases rA i <;> cases rE i <;> cases z i <;> rfl
    rw [heq]; exact (isUnate_iff_isDown_refl rE E).mp hEu
  have hH'md : H8_minDeg2 H' := h8_minDeg2_refl rA hHmd
  have hH'sh : (∃ I : Finset (Fin 5), I.card = 3 ∧ H'.image (refl (refl rA rH)) = faceThrough zero5 I) ∨
      (∃ a b1 c d x : Fin 5, a ≠ b1 ∧ a ≠ c ∧ a ≠ d ∧ b1 ≠ c ∧ b1 ≠ d ∧ c ≠ d ∧
        (x = a ∨ x = b1 ∨ x = c) ∧
        H'.image (refl (refl rA rH)) = {zero5, single5 a, single5 b1, single5 c, single5 d,
          pair5 a b1, pair5 a c, pair5 d x}) := by
    have heq : H'.image (refl (refl rA rH)) = H.image (refl rH) := by
      ext z; simp only [H', mem_image_refl]
      convert Iff.rfl using 2; funext i; simp only [refl]
      cases rA i <;> cases rH i <;> cases z i <;> rfl
    rwa [heq]
  have hUeq : U = (H' ∪ P') ∪ E' := by
    simp only [U, H', P', E', hAeq, image_union]
  have hHP'd : Disjoint H' P' := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp hHP_disj ((mem_image_refl ..).mp hx1) ((mem_image_refl ..).mp hx2)
  have hHPE'd : Disjoint (H' ∪ P') E' := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_union.mp hx1 with h1 | h2
    · exact Finset.disjoint_left.mp hHPE_disj (mem_union_left _ ((mem_image_refl ..).mp h1)) ((mem_image_refl ..).mp hx2)
    · exact Finset.disjoint_left.mp hHPE_disj (mem_union_right _ ((mem_image_refl ..).mp h2)) ((mem_image_refl ..).mp hx2)
  have hHP'u : ∃ rHP', IsUnate rHP' (H' ∪ P') := by
    rcases hPEu with h1 | ⟨rHP, h1⟩
    · refine ⟨refl rA rP, ?_⟩; rw [isUnate_iff_isDown_refl]
      have heq : (H' ∪ P').image (refl (refl rA rP)) = (H ∪ P).image (refl rP) := by
        ext z; simp only [H', P', mem_image_refl, mem_union]
        have hr : refl rA (refl (refl rA rP) z) = refl rP z := funext fun i => by
          simp only [refl]; cases rA i <;> cases rP i <;> cases z i <;> rfl
        rw [hr]
      rw [heq]; exact (isUnate_iff_isDown_refl rP (H ∪ P)).mp h1
    · refine ⟨refl rA rHP, ?_⟩; rw [isUnate_iff_isDown_refl]
      have heq : (H' ∪ P').image (refl (refl rA rHP)) = (H ∪ P).image (refl rHP) := by
        ext z; simp only [H', P', mem_image_refl, mem_union]
        have hr : refl rA (refl (refl rA rHP) z) = refl rHP z := funext fun i => by
          simp only [refl]; cases rA i <;> cases rHP i <;> cases z i <;> rfl
        rw [hr]
      rw [heq]; exact (isUnate_iff_isDown_refl rHP (H ∪ P)).mp h1
  have hm_eq : minCount A = minCount U := funext fun i => (minCount_image_refl rA A i).symm
  rw [hm_eq]
  -- No weight >= 4 point in U
  have hwt_le3 : ∀ w ∈ U, wt w ≤ 3 := by
    intro w hw; by_contra hgt; push Not at hgt
    have hsub := faceThrough_zero_subset_of_isDown_mem hd hw
    have hle := Finset.card_le_card hsub
    rw [card_faceThrough] at hle
    change 2 ^ wt w ≤ U.card at hle
    have : 16 ≤ 2 ^ wt w := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ wt w := Nat.pow_le_pow_right (by decide) hgt
    exact absurd (hle.trans hUc.le) (by omega)
  -- Split by number of weight-3 points in U
  let tf := U.filter fun w => wt w = 3
  have htf_le2 : tf.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (show 0 < tf.card by omega)
    have h1 := mem_filter.mp hw1
    have hc1 : 2 ≤ (tf.erase w1).card := by rw [card_erase_of_mem hw1]; omega
    obtain ⟨w2, hw2, w3, hw3, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < (tf.erase w1).card)
    have h2 := mem_filter.mp (mem_of_mem_erase hw2)
    have h3 := mem_filter.mp (mem_of_mem_erase hw3)
    exact card_three_wt3_ge14 hd (by omega) h1.1 h2.1 h3.1 h1.2 h2.2 h3.2
      (ne_of_mem_erase hw2).symm (ne_of_mem_erase hw3).symm h23
  have htf_cases : tf.card = 0 ∨ tf.card = 1 ∨ tf.card = 2 := by omega
  rcases htf_cases with htf0 | htf1 | htf2
  · -- Case 0: no weight-3 points in U => contradiction!
    exfalso
    have hwt_le2 : ∀ w ∈ U, wt w ≤ 2 := fun w hw => by
      have h3 := hwt_le3 w hw
      have hne3 : wt w ≠ 3 := fun he => by
        have hm : w ∈ tf := mem_filter.mpr ⟨hw, he⟩
        rw [card_eq_zero.mp htf0] at hm; simp at hm
      omega
    rcases hH'sh with ⟨I, hI, heq⟩ | ⟨a, b1, c, d, x, hab, hac, had, hbc, hbd, hcd, hx, heq⟩
    · have hw3I : (fun k : Fin 5 => decide (k ∈ I)) ∈ faceThrough zero5 I := by
        rw [mem_faceThrough]; intro k hk; simp [hk, zero5]
      have hwt_m : wt (fun k : Fin 5 => decide (k ∈ I)) = 3 := by
        unfold wt; convert hI using 2; ext k; simp
      have hmemH : refl (refl rA rH) (fun k => decide (k ∈ I)) ∈ H' := by
        rw [← mem_image_refl, heq]; exact hw3I
      have hwt_rm := hwt_le2 _ (hUeq ▸ mem_union_left _ (mem_union_left _ hmemH))
      -- Actually any 3-face contains a weight-3 point!
      have : ∃ z ∈ faceThrough (refl rA rH) I, 3 ≤ wt z := by
        let z : Q5 := fun k => if k ∈ I then true else refl rA rH k
        refine ⟨z, (mem_faceThrough ..).mpr fun k hk => by simp [z, hk], ?_⟩
        calc 3 = I.card := hI.symm
          _ ≤ wt z := card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _, by simp [z, hk]⟩
      obtain ⟨z, hzF, hzw⟩ := this
      have hzH : z ∈ H' := by
        have : z ∈ (H'.image (refl (refl rA rH))).image (refl (refl rA rH)) := by
          rw [heq, faceThrough_image_refl, refl_zero]; exact hzF
        have hinv : (H'.image (refl (refl rA rH))).image (refl (refl rA rH)) = H' := by
          ext y; rw [mem_image_refl, mem_image_refl, refl_refl]
        rwa [hinv] at this
      have := hwt_le2 z (hUeq ▸ mem_union_left _ (mem_union_left _ hzH)); omega
    · have hr := refl_h8_wt_le2 hab hac had hbc hbd hcd hx fun z hz => by
        have hzm : refl (refl rA rH) z ∈ H' := by
          have : refl (refl rA rH) z ∈ H' ↔ z ∈ H'.image (refl (refl rA rH)) :=
            (mem_image_refl ..).symm
          rw [this, heq]; exact hz
        exact hwt_le2 _ (hUeq ▸ mem_union_left _ (mem_union_left _ hzm))
      have hH'eq : H' = {zero5, single5 a, single5 b1, single5 c, single5 d,
          pair5 a b1, pair5 a c, pair5 d x} := by
        have hinv : (H'.image (refl (refl rA rH))).image (refl (refl rA rH)) = H' := by
          ext z; simp [mem_image_refl, refl_refl]
        rw [← hinv, heq]
        rcases hr with hr0 | ⟨hxa, hr1⟩
        · rw [hr0]; ext z; rw [mem_image_refl]
          have hz : refl zero5 z = z := by funext i; simp [refl, zero5]
          rw [hz]
        · rw [hr1, hxa]
          -- refl (single5 a) fixes star {0,a,b,c,d,ab,ac,ad}
          have h0 : refl (single5 a) zero5 = single5 a := refl_zero _
          have ha : refl (single5 a) (single5 a) = zero5 := refl_self _
          have hb : refl (single5 a) (single5 b1) = pair5 a b1 := by rw [← flip_zero b1, refl_flip, refl_zero, flip_single_ne hab]
          have hc' : refl (single5 a) (single5 c) = pair5 a c := by rw [← flip_zero c, refl_flip, refl_zero, flip_single_ne hac]
          have hd' : refl (single5 a) (single5 d) = pair5 d a := by rw [pair5_comm, ← flip_zero d, refl_flip, refl_zero, flip_single_ne had]
          have hab' : refl (single5 a) (pair5 a b1) = single5 b1 := by rw [← hb, refl_refl]
          have hac' : refl (single5 a) (pair5 a c) = single5 c := by rw [← hc', refl_refl]
          have hda' : refl (single5 a) (pair5 d a) = single5 d := by rw [← hd', refl_refl]
          ext z; simp only [mem_image_refl, mem_insert, mem_singleton]
          constructor
          · rintro (h | h | h | h | h | h | h | h)
            · right; left; simpa [refl_refl, h0] using congrArg (refl (single5 a)) h
            · left; simpa [refl_refl, ha] using congrArg (refl (single5 a)) h
            · right; right; right; right; right; left; simpa [refl_refl, hb] using congrArg (refl (single5 a)) h
            · right; right; right; right; right; right; left; simpa [refl_refl, hc'] using congrArg (refl (single5 a)) h
            · right; right; right; right; right; right; right; simpa [refl_refl, hd'] using congrArg (refl (single5 a)) h
            · right; right; left; simpa [refl_refl, hab'] using congrArg (refl (single5 a)) h
            · right; right; right; left; simpa [refl_refl, hac'] using congrArg (refl (single5 a)) h
            · right; right; right; right; left; simpa [refl_refl, hda'] using congrArg (refl (single5 a)) h
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [h0, ha, hb, hc', hd', hab', hac', hda']
      -- Find 5th axis e ∉ {a, b1, c, d}
      have h5 : (univ \ ({a, b1, c, d} : Finset (Fin 5))).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
      obtain ⟨e, he_eq⟩ := card_eq_one.mp h5
      have he_ne : e ≠ a ∧ e ≠ b1 ∧ e ≠ c ∧ e ≠ d := by
        have hm : e ∈ univ \ ({a, b1, c, d} : Finset (Fin 5)) := by rw [he_eq]; simp
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hm
        exact hm
      have he_in_U : single5 e ∈ U := by
        by_contra hne_in
        -- All 5 elements of P' ∪ E' are weight-2 pairs on {a, b1, c, d}, but only 3 remain!
        let allP : Finset Q5 := {pair5 b1 c, pair5 b1 d, pair5 c d}
        have hsub : P' ∪ E' ⊆ ({pair5 a b1, pair5 a c, pair5 a d, pair5 b1 c, pair5 b1 d, pair5 c d} : Finset Q5) := by
          intro z hz
          have hzU : z ∈ U := by rw [hUeq]; exact (mem_union.mp hz).elim (fun h => mem_union_left _ (mem_union_right _ h)) (fun h => mem_union_right _ h)
          have hzNH : z ∉ H' := fun h => by
            rcases mem_union.mp hz with hP | hE
            · exact Finset.disjoint_left.mp hHP'd h hP
            · exact Finset.disjoint_left.mp hHPE'd (mem_union_left _ h) hE
          have hwt2 : wt z = 2 := by
            have := hwt_le2 z hzU
            have h0 : z ≠ zero5 := fun h => hzNH (h ▸ by rw [hH'eq]; simp)
            have h1 : wt z ≠ 1 := fun h => by
              obtain ⟨k, rfl⟩ := (wt_eq_one_iff z).mp h
              by_cases hke : k = e
              · exact hne_in (hke ▸ hzU)
              · have hk4 : k ∈ ({a, b1, c, d} : Finset (Fin 5)) := by
                  by_contra hn
                  have : k ∈ univ \ ({a, b1, c, d} : Finset (Fin 5)) := mem_sdiff.mpr ⟨mem_univ _, hn⟩
                  rw [he_eq, mem_singleton] at this; exact hke this
                simp only [mem_insert, mem_singleton] at hk4
                apply hzNH; rw [hH'eq]; rcases hk4 with rfl | rfl | rfl | rfl <;> simp
            have := mt (wt_eq_zero_iff z).mp h0; omega
          obtain ⟨i, j, hij, rfl⟩ := (wt_eq_two_iff z).mp hwt2
          have hi4 : i ∈ ({a, b1, c, d} : Finset (Fin 5)) := by
            by_contra hn
            have hie : i = e := by
              have : i ∈ univ \ ({a, b1, c, d} : Finset (Fin 5)) := mem_sdiff.mpr ⟨mem_univ _, hn⟩
              rwa [he_eq, mem_singleton] at this
            exact hne_in (hie ▸ isDown_single_mem hd hzU (by simp [pair5]))
          have hj4 : j ∈ ({a, b1, c, d} : Finset (Fin 5)) := by
            by_contra hn
            have hje : j = e := by
              have : j ∈ univ \ ({a, b1, c, d} : Finset (Fin 5)) := mem_sdiff.mpr ⟨mem_univ _, hn⟩
              rwa [he_eq, mem_singleton] at this
            exact hne_in (hje ▸ isDown_single_mem hd hzU (by simp [pair5]))
          simp only [mem_insert, mem_singleton] at hi4 hj4 ⊢
          rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl
          · exact absurd rfl hij
          · left; rfl
          · right; left; rfl
          · right; right; left; rfl
          · left; exact pair5_comm _ _
          · exact absurd rfl hij
          · right; right; right; left; rfl
          · right; right; right; right; left; rfl
          · right; left; exact pair5_comm _ _
          · right; right; right; left; exact pair5_comm _ _
          · exact absurd rfl hij
          · right; right; right; right; right; rfl
          · right; right; left; exact pair5_comm _ _
          · right; right; right; right; left; exact pair5_comm _ _
          · right; right; right; right; right; exact pair5_comm _ _
          · exact absurd rfl hij
        have hsub3 : P' ∪ E' ⊆ ({pair5 a b1, pair5 a c, pair5 a d, pair5 b1 c, pair5 b1 d, pair5 c d} : Finset Q5) \
            {pair5 a b1, pair5 a c, pair5 d x} := by
          intro z hz; refine mem_sdiff.mpr ⟨hsub hz, fun hm => ?_⟩
          have hzNH : z ∉ H' := fun h => by
            rcases mem_union.mp hz with hP | hE
            · exact Finset.disjoint_left.mp hHP'd h hP
            · exact Finset.disjoint_left.mp hHPE'd (mem_union_left _ h) hE
          apply hzNH; rw [hH'eq]; simp only [mem_insert, mem_singleton] at hm ⊢; rcases hm with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        have hsub_sdiff : ({pair5 a b1, pair5 a c, pair5 d x} : Finset Q5) ⊆
            {pair5 a b1, pair5 a c, pair5 a d, pair5 b1 c, pair5 b1 d, pair5 c d} := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · rcases hx with rfl | rfl | rfl
            · right; right; left; exact pair5_comm _ _
            · right; right; right; right; left; exact pair5_comm _ _
            · right; right; right; right; right; exact pair5_comm _ _
        have hc3_H : ({pair5 a b1, pair5 a c, pair5 d x} : Finset Q5).card = 3 := by
          have h1 : pair5 a b1 ≠ pair5 a c := fun h => by
            have := congrFun h b1; simp [pair5, hab.symm, hbc] at this
          have h2 : pair5 a b1 ≠ pair5 d x := fun h => by
            have := congrFun h d; simp [pair5, had.symm, hbd.symm] at this
          have h3 : pair5 a c ≠ pair5 d x := fun h => by
            have := congrFun h d; simp [pair5, had.symm, hcd.symm] at this
          rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
        have hc6 : ({pair5 a b1, pair5 a c, pair5 a d, pair5 b1 c, pair5 b1 d, pair5 c d} : Finset Q5).card ≤ 6 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
              (card_le_two))))))))
        have hpe5 : (P' ∪ E').card = 5 := by
          rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hHPE'd (mem_union_right _ h1) h2), hP'c, hE'c]
        have hle := card_le_card hsub3
        rw [card_sdiff_of_subset hsub_sdiff, hc3_H, hpe5] at hle; omega
      -- Now single5 e ∈ P' ∪ E'! The other piece (P' or E') consists only of wt-2 points -> contradiction!
      have he_NH : single5 e ∉ H' := by
        rw [hH'eq]; simp only [mem_insert, mem_singleton, not_or]
        refine ⟨single5_ne_zero e, fun h => he_ne.1 (single5_injective h),
          fun h => he_ne.2.1 (single5_injective h), fun h => he_ne.2.2.1 (single5_injective h),
          fun h => he_ne.2.2.2 (single5_injective h),
          fun h => by have := congrArg wt h; rw [wt_single, wt_pair hab] at this; omega,
          fun h => by have := congrArg wt h; rw [wt_single, wt_pair hac] at this; omega,
          fun h => by have hdx : d ≠ x := by rcases hx with rfl | rfl | rfl; exact had.symm; exact hbd.symm; exact hcd.symm
                      have := congrArg wt h; rw [wt_single, wt_pair hdx] at this; omega⟩
      have hwt2_other : ∀ z ∈ P' ∪ E', z ≠ single5 e → wt z = 2 := by
        intro z hz hze
        have hzU : z ∈ U := by rw [hUeq]; exact (mem_union.mp hz).elim (fun h => mem_union_left _ (mem_union_right _ h)) (fun h => mem_union_right _ h)
        have hzNH : z ∉ H' := fun h => by
          rcases mem_union.mp hz with hP | hE
          · exact Finset.disjoint_left.mp hHP'd h hP
          · exact Finset.disjoint_left.mp hHPE'd (mem_union_left _ h) hE
        have := hwt_le2 z hzU
        have h0 : z ≠ zero5 := fun h => hzNH (h ▸ by rw [hH'eq]; simp)
        have h1 : wt z ≠ 1 := fun h => by
          obtain ⟨k, rfl⟩ := (wt_eq_one_iff z).mp h
          have hk4 : k ∈ ({a, b1, c, d} : Finset (Fin 5)) := by
            by_contra hn
            have : k ∈ univ \ ({a, b1, c, d} : Finset (Fin 5)) := mem_sdiff.mpr ⟨mem_univ _, hn⟩
            rw [he_eq, mem_singleton] at this; exact hze (by rw [this])
          simp only [mem_insert, mem_singleton] at hk4
          apply hzNH; rw [hH'eq]; rcases hk4 with rfl | rfl | rfl | rfl <;> simp
        have := mt (wt_eq_zero_iff z).mp h0; omega
      have he_in_PE : single5 e ∈ P' ∨ single5 e ∈ E' := by
        have := he_in_U; rw [hUeq, mem_union, mem_union] at this
        exact this.elim (fun h => Or.inl (h.resolve_left he_NH)) Or.inr
      rcases he_in_PE with heP | heE
      · obtain ⟨u, i, hE2eq⟩ := unate_two_edge hE'u hE'c
        have h1 : wt u = 2 := hwt2_other u (mem_union_right _ (by rw [hE2eq]; simp))
          (fun h => Finset.disjoint_left.mp hHPE'd (mem_union_right _ heP) (by rw [hE2eq, ← h]; simp))
        have h2 : wt (flip u i) = 2 := hwt2_other (flip u i) (mem_union_right _ (by rw [hE2eq]; simp))
          (fun h => Finset.disjoint_left.mp hHPE'd (mem_union_right _ heP) (by rw [hE2eq, ← h]; simp))
        exact wt_eq_two_not_ham1 h1 h2 ((ham1_iff_exists_flip _ _).mpr ⟨i, rfl⟩)
      · obtain ⟨i, j, hij, hP3eq⟩ := unate_three_punctured hP'u hP'c
        have h1 : wt (refl rA rP) = 2 := hwt2_other _ (mem_union_left _ (by rw [hP3eq]; simp))
          (fun h => Finset.disjoint_left.mp hHPE'd (mem_union_right _ (by rw [hP3eq, ← h]; simp)) heE)
        have h2 : wt (flip (refl rA rP) i) = 2 := hwt2_other _ (mem_union_left _ (by rw [hP3eq]; simp))
          (fun h => Finset.disjoint_left.mp hHPE'd (mem_union_right _ (by rw [hP3eq, ← h]; simp)) heE)
        exact wt_eq_two_not_ham1 h1 h2 ((ham1_iff_exists_flip _ _).mpr ⟨i, rfl⟩)
  · -- Case 1: unique weight-3 point w in U
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp htf1
    have hw_mem : w ∈ tf := by rw [hw_eq]; exact mem_singleton_self w
    have hwU : w ∈ U := (mem_filter.mp hw_mem).1
    have hwwt : wt w = 3 := (mem_filter.mp hw_mem).2
    let I : Finset (Fin 5) := univ.filter fun k : Fin 5 => w k = true
    have hI : I.card = 3 := hwwt
    have hQIsub : faceThrough zero5 I ⊆ U := faceThrough_zero_subset_of_isDown_mem hd hwU
    have hQIc : (faceThrough zero5 I).card = 8 := by rw [card_faceThrough, hI]; norm_num
    let R := U \ faceThrough zero5 I
    have hRc : R.card = 5 := by rw [card_sdiff_of_subset hQIsub, hUc, hQIc]
    have hRwt : ∀ x ∈ R, wt x = 1 ∨ wt x = 2 := by
      intro x hx; obtain ⟨hxU, hxNF⟩ := mem_sdiff.mp hx
      have h0 : x ≠ zero5 := fun h => hxNF (h ▸ self_mem_faceThrough zero5 I)
      have hle := hwt_le3 x hxU
      have hne3 : wt x ≠ 3 := fun he => by
        have hm : x ∈ tf := mem_filter.mpr ⟨hxU, he⟩
        rw [hw_eq, mem_singleton] at hm; exact hxNF ((mem_faceThrough zero5 I x).mpr fun k hk => by cases hxk : x k; exact rfl; exact absurd (mem_filter.mpr ⟨mem_univ _, hm ▸ hxk⟩) hk)
      have := mt (wt_eq_zero_iff x).mp h0; omega
    have hout2 : (univ \ I).card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hI]
    obtain ⟨d, e, hde, hde_eq⟩ := card_eq_two.mp hout2
    have hdI : d ∉ I := (mem_sdiff.mp (by rw [hde_eq]; simp)).2
    have heI : e ∉ I := (mem_sdiff.mp (by rw [hde_eq]; simp)).2
    have hnot_in_I : ∀ k : Fin 5, k ∉ I → k = d ∨ k = e := fun k hk => by
      have : k ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, hk⟩
      rwa [hde_eq, mem_insert, mem_singleton] at this
    by_cases hde_in : single5 d ∈ U ∧ single5 e ∈ U
    · -- Subcase 1b: all 5 axes active!
      right
      have hSdR : single5 d ∈ R := mem_sdiff.mpr ⟨hde_in.1, fun h => by
        have := (mem_faceThrough zero5 I _).mp h d hdI; simp [single5, zero5] at this⟩
      have hSeR : single5 e ∈ R := mem_sdiff.mpr ⟨hde_in.2, fun h => by
        have := (mem_faceThrough zero5 I _).mp h e heI; simp [single5, zero5] at this⟩
      let Rp := R.erase (single5 d) |>.erase (single5 e)
      have hRpc : Rp.card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hde (single5_injective h).symm, hSeR⟩),
            card_erase_of_mem hSdR, hRc]
      have hRp_wt2 : ∀ x ∈ Rp, wt x = 2 := by
        intro x hx; have hxR := mem_of_mem_erase (mem_of_mem_erase hx)
        rcases hRwt x hxR with h1 | h2
        · obtain ⟨k, rfl⟩ := (wt_eq_one_iff x).mp h1
          by_cases hkI : k ∈ I
          · exfalso; refine (mem_sdiff.mp hxR).2 ((mem_faceThrough zero5 I _).mpr fun l hl => ?_)
            have hlk : l ≠ k := fun h => hl (h ▸ hkI)
            simp [single5, zero5, hlk]
          · rcases hnot_in_I k hkI with rfl | rfl
            · exact absurd rfl (ne_of_mem_erase (mem_of_mem_erase hx))
            · exact absurd rfl (ne_of_mem_erase hx)
        · exact h2
      have hsum20 : ∑ i : Fin 5, minCount U i = 20 := by
        simp_rw [minCount_eq_countOne_of_isDown hd]
        rw [sum_countOne_eq_sum_wt]
        have hun : U = faceThrough zero5 I ∪ R := (union_sdiff_of_subset hQIsub).symm
        rw [hun, sum_union disjoint_sdiff_self_right]
        have hsumQI : ∑ x ∈ faceThrough zero5 I, wt x = 12 := by
          rw [← sum_countOne_eq_sum_wt]
          calc ∑ i : Fin 5, countOne (faceThrough zero5 I) i
              = ∑ i ∈ I, countOne (faceThrough zero5 I) i := by
                refine (Finset.sum_subset (subset_univ I) fun i _ hi => countOne_faceThrough_zero_notMem hi).symm
            _ = ∑ i ∈ I, 4 := Finset.sum_congr rfl fun i hi => by
                rw [countOne_faceThrough_zero_mem hi, hI]; norm_num
            _ = 12 := by rw [sum_const, hI]; norm_num
        have hsumR : ∑ x ∈ R, wt x = 8 := by
          have hRsplit : R = {single5 d, single5 e} ∪ Rp := by
            ext x; simp only [Rp, mem_union, mem_insert, mem_singleton, mem_erase]
            constructor
            · intro hx; by_cases h1 : x = single5 d; exact Or.inl (Or.inl h1)
              by_cases h2 : x = single5 e; exact Or.inl (Or.inr h2)
              exact Or.inr ⟨h2, h1, hx⟩
            · rintro ((rfl | rfl) | ⟨_, _, hx⟩) <;> assumption
          rw [hRsplit, sum_union (by
              rw [Finset.disjoint_right]; intro x hx1 hx2; simp only [mem_insert, mem_singleton] at hx2
              rcases hx2 with rfl | rfl
              · exact absurd rfl (ne_of_mem_erase (mem_of_mem_erase hx1))
              · exact absurd rfl (ne_of_mem_erase hx1)),
            sum_pair (fun h => hde (single5_injective h)), wt_single, wt_single,
            show ∑ x ∈ Rp, wt x = ∑ _ ∈ Rp, 2 from sum_congr rfl hRp_wt2, sum_const, hRpc]
          norm_num
        omega
      -- Helper: for any outside axis d' ∈ {d, e}, countOne U d' ≥ 2
      have hge2_out : ∀ d' e' : Fin 5, d' ∉ I → e' ∉ I → d' ≠ e' → 2 ≤ countOne U d' := by
        intro d' e' hd'I he'I hd'e'
        by_contra hlt2; push Not at hlt2
        have hSd'U : single5 d' ∈ U := by
          rcases hnot_in_I d' hd'I with rfl | rfl
          · exact hde_in.1
          · exact hde_in.2
        have hcnt1 : countOne U d' = 1 := by
          have : 1 ≤ countOne U d' := card_pos.mpr ⟨single5 d', mem_filter.mpr ⟨hSd'U, by simp [single5]⟩⟩
          omega
        -- Every element of U with x d' = true equals single5 d'
        have huniq_d' : ∀ x ∈ U, x d' = true → x = single5 d' := by
          intro x hx hxd'
          by_contra hne
          have h2 : 2 ≤ countOne U d' := by
            calc 2 = ({single5 d', x} : Finset Q5).card := (card_pair (Ne.symm hne)).symm
              _ ≤ countOne U d' := card_le_card fun z hz => by
                  simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                  · exact mem_filter.mpr ⟨hSd'U, by simp [single5]⟩
                  · exact mem_filter.mpr ⟨hx, hxd'⟩
          omega
        -- Therefore single5 d' has unique ham1 neighbor zero5 in U
        have hd'_nbr : ∀ y, ham1 (single5 d') y → y ∈ U → y = zero5 := by
          intro y hy hyU
          obtain ⟨k, rfl⟩ := (ham1_iff_exists_flip _ _).mp hy
          by_cases hk : k = d'
          · subst hk; exact flip_single_self k
          · exfalso
            have hfl := flip_single_ne (Ne.symm hk)
            rw [hfl] at hyU
            have heq := huniq_d' (pair5 d' k) hyU (by simp [pair5])
            have := congrArg wt heq; rw [wt_pair (Ne.symm hk), wt_single] at this; omega
        -- Hence single5 d' ∉ H'
        have hd'_NH : single5 d' ∉ H' := fun h => by
          have hle1 : (H'.filter fun y => ham1 (single5 d') y).card ≤ 1 := by
            calc _ ≤ ({zero5} : Finset Q5).card := card_le_card fun y hy => by
                  obtain ⟨hyH, hhy⟩ := mem_filter.mp hy
                  exact mem_singleton.mpr (hd'_nbr y hhy (hUeq ▸ mem_union_left _ (mem_union_left _ hyH)))
              _ = 1 := card_singleton _
          have := hH'md _ h; omega
        -- And single5 d' ∈ P' ∪ E' implies zero5 ∈ P' ∪ E', so zero5 ∉ H'
        have h0_NH : zero5 ∉ H' := by
          have hm : single5 d' ∈ P' ∨ single5 d' ∈ E' := by
            have := hSd'U; rw [hUeq, mem_union, mem_union] at this
            exact this.elim (fun h => Or.inl (h.resolve_left hd'_NH)) Or.inr
          rcases hm with hP | hE
          · have h0P := isUnate_zero_not_isolated hP'u (by omega) hP fun y hy hyP =>
              hd'_nbr y hy (hUeq ▸ mem_union_left _ (mem_union_right _ hyP))
            exact fun h => Finset.disjoint_left.mp hHP'd h h0P
          · have h0E := isUnate_zero_not_isolated hE'u (by omega) hE fun y hy hyE =>
              hd'_nbr y hy (hUeq ▸ mem_union_right _ hyE)
            exact fun h => Finset.disjoint_left.mp hHPE'd (mem_union_left _ h) h0E
        -- Show H' ⊆ (faceThrough zero5 I).erase zero5 ∪ ({single5 e'} ∪ I.image (pair5 e'))
        refine isUnate_not_in_Uminus hI hd'I he'I hd'e' hH'u hH'c hH'md fun x hx => ?_
        have hxU : x ∈ U := hUeq ▸ mem_union_left _ (mem_union_left _ hx)
        by_cases hxF : x ∈ faceThrough zero5 I
        · exact mem_union_left _ (mem_erase.mpr ⟨fun h => h0_NH (h ▸ hx), hxF⟩)
        · refine mem_union_right _ ?_
          have hxR : x ∈ R := mem_sdiff.mpr ⟨hxU, hxF⟩
          rcases hRwt x hxR with h1 | h2
          · obtain ⟨k, rfl⟩ := (wt_eq_one_iff x).mp h1
            have hkNI : k ∉ I := fun hkI => hxF ((mem_faceThrough zero5 I _).mpr fun l hl => by
              have hlk : l ≠ k := fun h => hl (h ▸ hkI)
              simp [single5, zero5, hlk])
            rcases hnot_in_I k hkNI with hkd | hke
            · rw [hkd]; rcases hnot_in_I d' hd'I with heq | heq
              · rw [← heq] at hkd; rw [hkd] at hx; exact absurd hx hd'_NH
              · have hde_k : d = e' := by rcases hnot_in_I e' he'I with h' | h'; exact h'.symm; exact absurd (heq.trans h'.symm) hd'e'
                rw [hde_k]; exact mem_union_left _ (mem_singleton_self _)
            · rw [hke]; rcases hnot_in_I d' hd'I with heq | heq
              · have hke' : e = e' := by rcases hnot_in_I e' he'I with h' | h'; exact absurd (heq.trans h'.symm) hd'e'; exact h'.symm
                rw [hke']; exact mem_union_left _ (mem_singleton_self _)
              · rw [← heq] at hke; rw [hke] at hx; exact absurd hx hd'_NH
          · obtain ⟨i, j, hij, rfl⟩ := (wt_eq_two_iff x).mp h2
            have hid' : i ≠ d' := fun h => by
              subst h; have := huniq_d' (pair5 i j) hxU (by simp [pair5])
              have := congrArg wt this; rw [wt_pair hij, wt_single] at this; omega
            have hjd' : j ≠ d' := fun h => by
              subst h; have := huniq_d' (pair5 i j) hxU (by simp [pair5])
              have := congrArg wt this; rw [wt_pair hij, wt_single] at this; omega
            have hout_eq : ∀ z : Fin 5, z ∉ I → z = d' ∨ z = e' := fun z hz => by
              rcases hnot_in_I z hz with hzd | hze
              · rcases hnot_in_I d' hd'I with h1 | h1
                · exact Or.inl (hzd.trans h1.symm)
                · rcases hnot_in_I e' he'I with h2 | h2
                  · exact Or.inr (hzd.trans h2.symm)
                  · exact absurd (h1.trans h2.symm) hd'e'
              · rcases hnot_in_I d' hd'I with h1 | h1
                · rcases hnot_in_I e' he'I with h2 | h2
                  · exact absurd (h1.trans h2.symm) hd'e'
                  · exact Or.inr (hze.trans h2.symm)
                · exact Or.inl (hze.trans h1.symm)
            have hneed : i = e' ∨ j = e' := by
              by_contra hn; push Not at hn
              have hiI : i ∈ I := by by_contra hni; exact (hout_eq i hni).elim hid' hn.1
              have hjI : j ∈ I := by by_contra hnj; exact (hout_eq j hnj).elim hjd' hn.2
              exact hxF ((mem_faceThrough zero5 I _).mpr fun l hl => by
                have hli : l ≠ i := fun h => hl (h ▸ hiI)
                have hlj : l ≠ j := fun h => hl (h ▸ hjI)
                simp [pair5, zero5, hli, hlj])
            rcases hneed with rfl | rfl
            · have hjI : j ∈ I := by by_contra hnj; exact (hout_eq j hnj).elim hjd' hij.symm
              exact mem_union_right _ (mem_image.mpr ⟨j, hjI, rfl⟩)
            · have hiI : i ∈ I := by by_contra hni; exact (hout_eq i hni).elim hid' hij
              exact mem_union_right _ (mem_image.mpr ⟨i, hiI, pair5_comm _ _⟩)
      have hge2_all : ∀ i : Fin 5, 2 ≤ minCount U i := by
        intro i; rw [minCount_eq_countOne_of_isDown hd]
        by_cases hiI : i ∈ I
        · have h4 : 4 ≤ countOne (faceThrough zero5 I) i := by
            rw [countOne_faceThrough_zero_mem hiI, hI]; norm_num
          exact (by omega : 2 ≤ 4).trans (h4.trans (card_le_card (filter_subset_filter _ hQIsub)))
        · rcases hnot_in_I i hiI with rfl | rfl
          · exact hge2_out i e hdI heI hde
          · exact hge2_out i d heI hdI hde.symm
      -- Show at most one coordinate has minCount U i = 6
      have hle1_6 : (univ.filter fun i : Fin 5 => minCount U i = 6).card ≤ 1 := by
        have hcount_eq : ∀ i : Fin 5, countOne U i =
            countOne (faceThrough zero5 I) i + countOne {single5 d, single5 e} i + countOne Rp i := by
          intro i
          have hun : U = (faceThrough zero5 I ∪ {single5 d, single5 e}) ∪ Rp := by
            ext x; simp only [Rp, R, mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase]
            constructor
            · intro hx; by_cases hF : x ∈ faceThrough zero5 I; exact Or.inl (Or.inl hF)
              by_cases h1 : x = single5 d; exact Or.inl (Or.inr (Or.inl h1))
              by_cases h2 : x = single5 e; exact Or.inl (Or.inr (Or.inr h2))
              exact Or.inr ⟨h2, h1, hx, hF⟩
            · rintro ((hF | rfl | rfl) | ⟨_, _, hx, _⟩)
              · exact hQIsub hF
              · exact hde_in.1
              · exact hde_in.2
              · exact hx
          have hd1 : Disjoint (faceThrough zero5 I) {single5 d, single5 e} := by
            rw [Finset.disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · intro h; have := (mem_faceThrough zero5 I _).mp h d hdI; simp [single5, zero5] at this
            · intro h; have := (mem_faceThrough zero5 I _).mp h e heI; simp [single5, zero5] at this
          have hd2 : Disjoint (faceThrough zero5 I ∪ {single5 d, single5 e}) Rp := by
            rw [Finset.disjoint_right]; intro x hx
            have hxR := mem_of_mem_erase (mem_of_mem_erase hx)
            have hxd := ne_of_mem_erase (mem_of_mem_erase hx)
            have hxe := ne_of_mem_erase hx
            intro h; rcases mem_union.mp h with hF | hde'
            · exact (mem_sdiff.mp hxR).2 hF
            · simp only [mem_insert, mem_singleton] at hde'; rcases hde' with rfl | rfl <;> contradiction
          unfold countOne
          rw [hun, filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
          rw [filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hd1)]
        have hnot6_out : ∀ i : Fin 5, i ∉ I → minCount U i ≠ 6 := by
          intro i hiI; rw [minCount_eq_countOne_of_isDown hd, hcount_eq,
            countOne_faceThrough_zero_notMem hiI]
          have hpair_le1 : countOne {single5 d, single5 e} i ≤ 1 := by
            have hne : single5 d ≠ single5 e := fun h => hde (single5_injective h)
            rcases hnot_in_I i hiI with rfl | rfl <;>
              simp [countOne, filter_insert, filter_singleton, single5, hde, hde.symm]
          have hRp_le3 : countOne Rp i ≤ 3 := (card_filter_le ..).trans (le_of_eq hRpc)
          omega
        -- Sum over I of countOne Rp i ≤ 3 (since each x ∈ Rp has wt 2 and touches d or e!)
        have hsumRp_I : ∑ i ∈ I, countOne Rp i ≤ 3 := by
          have h1 : ∀ x ∈ Rp, (I.filter fun i => x i = true).card ≤ 1 := by
            intro x hx; have hxR := mem_of_mem_erase (mem_of_mem_erase hx)
            have hwt := hRp_wt2 x hx
            have hnotF : x ∉ faceThrough zero5 I := (mem_sdiff.mp hxR).2
            rw [mem_faceThrough] at hnotF; push Not at hnotF
            obtain ⟨j, hjI, hxj⟩ := hnotF
            have hxj_t : x j = true := by cases h : x j <;> simp_all [zero5]
            have hpart := Finset.card_filter_add_card_filter_not
              (s := univ.filter fun k : Fin 5 => x k = true) (p := fun k => k ∈ I)
            change (univ.filter fun k : Fin 5 => x k = true).card = 2 at hwt
            have hge1 : 1 ≤ ((univ.filter fun k : Fin 5 => x k = true).filter fun k => k ∉ I).card :=
              card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxj_t⟩, hjI⟩⟩
            have heqI : (I.filter fun i => x i = true) =
                (univ.filter fun k : Fin 5 => x k = true).filter fun k => k ∈ I := by
              ext k; simp [and_comm]
            rw [heqI]; omega
          calc ∑ i ∈ I, countOne Rp i
              = ∑ x ∈ Rp, (I.filter fun i => x i = true).card := by
                  unfold countOne; simp_rw [Finset.card_filter]; exact Finset.sum_comm
            _ ≤ ∑ _ ∈ Rp, 1 := Finset.sum_le_sum h1
            _ = 3 := by rw [sum_const, hRpc]; norm_num
        by_contra hgt; push Not at hgt
        obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hgt
        have hi1I : i1 ∈ I := by by_contra hn; exact hnot6_out i1 hn (mem_filter.mp hi1).2
        have hi2I : i2 ∈ I := by by_contra hn; exact hnot6_out i2 hn (mem_filter.mp hi2).2
        have hc_ge2 : ∀ i ∈ I, minCount U i = 6 → 2 ≤ countOne Rp i := by
          intro i hiI hm6; rw [minCount_eq_countOne_of_isDown hd, hcount_eq,
            countOne_faceThrough_zero_mem hiI, hI] at hm6
          have h0 : countOne {single5 d, single5 e} i = 0 := by
            unfold countOne; rw [card_eq_zero, filter_eq_empty_iff]; intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [single5, show i ≠ d from fun h => hdI (h ▸ hiI),
              show i ≠ e from fun h => heI (h ▸ hiI)]
          omega
        have hsum_ge4 : 4 ≤ ∑ i ∈ I, countOne Rp i := by
          calc 4 ≤ countOne Rp i1 + countOne Rp i2 := by
                have h1 := hc_ge2 i1 hi1I (mem_filter.mp hi1).2
                have h2 := hc_ge2 i2 hi2I (mem_filter.mp hi2).2; omega
            _ ≤ ∑ i ∈ ({i1, i2} : Finset (Fin 5)), countOne Rp i := by rw [sum_pair hne]
            _ ≤ ∑ i ∈ I, countOne Rp i := Finset.sum_le_sum_of_subset fun k hk => by
                simp only [mem_insert, mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption
        omega
      exact ⟨hge2_all, hsum20, hle1_6⟩
    · -- Subcase 1a: at least one of d, e is not in U => 4 axes, counts (0,5,5,6,6)
      left
      have hmiss : (∀ x ∈ U, x d = false) ∨ (∀ x ∈ U, x e = false) := by
        by_contra hb; push Not at hb
        obtain ⟨⟨x, hx, hxd⟩, ⟨y, hy, hye⟩⟩ := hb
        exact hde_in ⟨isDown_single_mem hd hx (Bool.eq_true_of_not_eq_false hxd),
          isDown_single_mem hd hy (Bool.eq_true_of_not_eq_false hye)⟩
      rcases hmiss with hd0 | he0
      · obtain ⟨_, j1, j2, j3, j4, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34, m1, m2, m3, m4⟩ :=
          branch_13_four_axes hd hUc hd0 d rfl
        exact ⟨d, j1, j2, j3, j4, h1.symm, h2.symm, h3.symm, h4.symm, h12, h13, h14, h23, h24, h34,
          (branch_13_four_axes hd hUc hd0 d rfl).1, m1, m2, m3, m4⟩
      · obtain ⟨_, j1, j2, j3, j4, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34, m1, m2, m3, m4⟩ :=
          branch_13_four_axes hd hUc he0 e rfl
        exact ⟨e, j1, j2, j3, j4, h1.symm, h2.symm, h3.symm, h4.symm, h12, h13, h14, h23, h24, h34,
          (branch_13_four_axes hd hUc he0 e rfl).1, m1, m2, m3, m4⟩
  · -- Case 2: exactly two weight-3 points w1, w2 in U
    obtain ⟨w1, w2, h12, htf_eq⟩ := card_eq_two.mp htf2
    have h1 := mem_filter.mp (by rw [htf_eq]; simp : w1 ∈ tf)
    have h2 := mem_filter.mp (by rw [htf_eq]; simp : w2 ∈ tf)
    have hsub1 : downHull {w1} ⊆ U := fun z hz => by
      rw [downHull, unateHull, mem_filter] at hz; obtain ⟨_, y, hy, h⟩ := hz
      rw [mem_singleton] at hy; subst hy; exact isDown_le_mem hd h1.1 h
    have hsub2 : downHull {w2} ⊆ U := fun z hz => by
      rw [downHull, unateHull, mem_filter] at hz; obtain ⟨_, y, hy, h⟩ := hz
      rw [mem_singleton] at hy; subst hy; exact isDown_le_mem hd h2.1 h
    let R := downHull {w1} ∪ downHull {w2}
    have hRsub : R ⊆ U := union_subset hsub1 hsub2
    have hRc12 : R.card = 12 := by
      have hge : 12 ≤ R.card := (card_two_wt3_ge12 h1.2 h2.2 h12).1
      have hle : R.card ≤ 13 := (card_le_card hRsub).trans (le_of_eq hUc)
      by_contra hne12
      have hc13 : R.card = 13 := by omega
      let I1 := univ.filter fun i : Fin 5 => w1 i = true
      let I2 := univ.filter fun i : Fin 5 => w2 i = true
      have hd1 : downHull {w1} = faceThrough zero5 I1 := by
        convert (faceThrough_eq_downHull_max I1).symm using 2; ext z; simp [I1]
      have hd2 : downHull {w2} = faceThrough zero5 I2 := by
        convert (faceThrough_eq_downHull_max I2).symm using 2; ext z; simp [I2]
      have hinter : faceThrough zero5 I1 ∩ faceThrough zero5 I2 = faceThrough zero5 (I1 ∩ I2) := by
        ext z; simp only [mem_inter, mem_faceThrough, zero5]
        exact ⟨fun ⟨ha, hb⟩ i hi => by by_cases h : i ∈ I1; exact hb i (fun h2 => hi ⟨h, h2⟩); exact ha i h,
          fun h => ⟨fun i hi => h i (fun hm => hi hm.1), fun i hi => h i (fun hm => hi hm.2)⟩⟩
      have hsum := Finset.card_union_add_card_inter (faceThrough zero5 I1) (faceThrough zero5 I2)
      rw [hinter, card_faceThrough, card_faceThrough, card_faceThrough,
        show I1.card = 3 from h1.2, show I2.card = 3 from h2.2, ← hd1, ← hd2] at hsum
      change R.card + _ = _ at hsum
      rw [hc13] at hsum
      have : 2 ^ (I1 ∩ I2).card = 3 := by omega
      cases hkk : (I1 ∩ I2).card <;> rw [hkk] at this
      · omega
      · next k => obtain ⟨m, hm⟩ := (⟨2 ^ k, by ring⟩ : Even (2 ^ (k + 1))); omega
    obtain ⟨I, c, d, hI, hcI, hdI, hcd, hI1, hI2⟩ := (card_two_wt3_ge12 h1.2 h2.2 h12).2 hRc12
    have hIer : (univ \ insert c (insert d I)).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hcd, hcI]), card_insert_of_notMem hdI, hI]
    obtain ⟨e, he_eq⟩ := card_eq_one.mp hIer
    have he_m : e ∈ univ \ insert c (insert d I) := by rw [he_eq]; simp
    have heI : e ∉ I := fun h => (mem_sdiff.mp he_m).2 (by simp [h])
    have hec : e ≠ c := fun h => (mem_sdiff.mp he_m).2 (by simp [h])
    have hed : e ≠ d := fun h => (mem_sdiff.mp he_m).2 (by simp [h])
    have hRmem : ∀ z, z ∈ R ↔ z e = false ∧ ¬ (z c = true ∧ z d = true) := by
      intro z
      have hd1 : downHull {w1} = faceThrough zero5 (insert c I) := by
        convert (faceThrough_eq_downHull_max (insert c I)).symm using 2; ext y; simp [← hI1]
      have hd2 : downHull {w2} = faceThrough zero5 (insert d I) := by
        convert (faceThrough_eq_downHull_max (insert d I)).symm using 2; ext y; simp [← hI2]
      change z ∈ downHull {w1} ∪ downHull {w2} ↔ _
      rw [hd1, hd2, mem_union, mem_faceThrough, mem_faceThrough]
      have honly : ∀ k : Fin 5, k ∉ I → k ≠ c → k ≠ d → k = e := fun k hkI hkc hkd => by
        have : k ∈ univ \ insert c (insert d I) := mem_sdiff.mpr ⟨mem_univ _, by simp [hkI, hkc, hkd]⟩
        rwa [he_eq, mem_singleton] at this
      constructor
      · rintro (ha | hb)
        · exact ⟨ha e (by simp [heI, hec]), fun ⟨_, hzd⟩ => by have := ha d (by simp [hdI, hcd.symm]); simp [hzd, zero5] at this⟩
        · exact ⟨hb e (by simp [heI, hed]), fun ⟨hzc, _⟩ => by have := hb c (by simp [hcI, hcd]); simp [hzc, zero5] at this⟩
      · rintro ⟨hze, hncd⟩
        cases hzc : z c
        · right; intro k hk; simp only [mem_insert, not_or] at hk
          by_cases hkc : k = c
          · subst hkc; exact hzc
          · rw [honly k hk.2 hkc hk.1]; exact hze
        · left; intro k hk; simp only [mem_insert, not_or] at hk
          by_cases hkd : k = d
          · subst hkd; cases hzd : z k; rfl; exact absurd ⟨hzc, hzd⟩ hncd
          · rw [honly k hk.2 hk.1 hkd]; exact hze
    -- The unique element of U \ R must be single5 e!
    have hdiff1 : (U \ R).card = 1 := by rw [card_sdiff_of_subset hRsub, hUc, hRc12]
    obtain ⟨z0, hz0_eq⟩ := card_eq_one.mp hdiff1
    have hz0U : z0 ∈ U := (mem_sdiff.mp (by rw [hz0_eq]; simp)).1
    have hz0NR : z0 ∉ R := (mem_sdiff.mp (by rw [hz0_eq]; simp)).2
    by_cases hse_in : single5 e ∈ U
    · exfalso
      have hseNR : single5 e ∉ R := fun h => by have := ((hRmem _).mp h).1; simp [single5] at this
      have hz0_eq_e : z0 = single5 e := by
        have hm : single5 e ∈ U \ R := mem_sdiff.mpr ⟨hse_in, hseNR⟩
        rw [hz0_eq, mem_singleton] at hm; exact hm.symm
      have hU_eq_Re : U = R ∪ {single5 e} := by
        have := (union_sdiff_of_subset hRsub).symm; rwa [hz0_eq, hz0_eq_e] at this
      -- single5 e has unique neighbor zero5 in U!
      have he_nbr : ∀ y, ham1 (single5 e) y → y ∈ U → y = zero5 := by
        intro y hy hyU
        obtain ⟨k, rfl⟩ := (ham1_iff_exists_flip _ _).mp hy
        by_cases hke : k = e
        · subst hke; exact flip_single_self k
        · exfalso; rw [flip_single_ne (Ne.symm hke), hU_eq_Re, mem_union, mem_singleton] at hyU
          rcases hyU with hR | hs
          · have := ((hRmem _).mp hR).1; simp [pair5] at this
          · have := congrArg wt hs; rw [wt_pair (Ne.symm hke), wt_single] at this; omega
      have he_NH : single5 e ∉ H' := fun h => by
        have hle1 : (H'.filter fun y => ham1 (single5 e) y).card ≤ 1 := by
          calc _ ≤ ({zero5} : Finset Q5).card := card_le_card fun y hy => by
                obtain ⟨hyH, hhy⟩ := mem_filter.mp hy
                exact mem_singleton.mpr (he_nbr y hhy (hUeq ▸ mem_union_left _ (mem_union_left _ hyH)))
            _ = 1 := card_singleton _
        have := hH'md _ h; omega
      have he_PE : single5 e ∈ P' ∨ single5 e ∈ E' := by
        have hmem : single5 e ∈ U := by rw [hU_eq_Re]; simp
        rw [hUeq, mem_union, mem_union] at hmem
        exact hmem.elim (fun h => Or.inl (h.resolve_left he_NH)) Or.inr
      obtain ⟨a, b1, hab, hIeq⟩ := card_eq_two.mp hI
      have ha_ne : a ≠ c ∧ a ≠ d ∧ a ≠ e :=
        ⟨fun h => hcI (h ▸ (by rw [hIeq]; simp)), fun h => hdI (h ▸ (by rw [hIeq]; simp)),
         fun h => heI (h ▸ (by rw [hIeq]; simp))⟩
      have hb_ne : b1 ≠ c ∧ b1 ≠ d ∧ b1 ≠ e :=
        ⟨fun h => hcI (h ▸ (by rw [hIeq]; simp)), fun h => hdI (h ▸ (by rw [hIeq]; simp)),
         fun h => heI (h ▸ (by rw [hIeq]; simp))⟩
      obtain ⟨rHP', hHP'un⟩ := hHP'u
      rcases he_PE with heP | heE
      · -- Case 2b: e ∈ P' => P' = {0, e, x}, E' is removed upper edge of R leaving H'∪P' unate
        have h0P : zero5 ∈ P' := isUnate_zero_not_isolated hP'u (by omega) heP fun y hy hyP =>
          he_nbr y hy (hUeq ▸ mem_union_left _ (mem_union_right _ hyP))
        -- H' ∪ P' contains single5 e, so check rHP' = zero5!
        have hrHP_e : rHP' e = false := by
          by_contra ht; have hte : rHP' e = true := by cases h : rHP' e; exact absurd h ht; rfl
          -- For every x ∈ R, x e = false, so if x ∈ H' ∪ P' then flip x e ∈ H' ∪ P' ⊆ U!
          -- But only zero5 has flip zero5 e ∈ U! So H' ∪ P' ⊆ {zero5, single5 e}, card ≤ 2 < 11!
          have hsub2 : H' ∪ P' ⊆ {zero5, single5 e} := by
            intro x hx; by_cases hxe : x = single5 e; exact mem_insert_of_mem (mem_singleton.mpr hxe)
            have hxR : x ∈ R := by
              have := (hUeq ▸ mem_union_left _ hx : x ∈ U)
              rw [hU_eq_Re, mem_union, mem_singleton] at this; exact this.resolve_right hxe
            have hxf := ((hRmem x).mp hxR).1
            have hfx := hHP'un x hx e (by simp [hxf, hte])
            have hfxU : flip x e ∈ U := hUeq ▸ mem_union_left _ hfx
            rw [hU_eq_Re, mem_union, mem_singleton] at hfxU
            rcases hfxU with hR' | hse
            · exfalso; have := ((hRmem _).mp hR').1; simp [flip, hxf] at this
            · rw [mem_insert, mem_singleton]; left; have := congrArg (fun z => flip z e) hse
              rwa [flip_flip, flip_single_self] at this
          have hc11 : (H' ∪ P').card = 11 := by rw [card_union_of_disjoint hHP'd, hH'c, hP'c]
          have := (card_le_card hsub2).trans card_le_two; omega
        -- Since single5 e ∈ H' ∪ P' and rHP' e = false, wait: single5 e ∈ H' ∪ P' forces rHP' k = false for ALL k ≠ e!
        have hrHP_all : rHP' = zero5 := by
          funext k; by_cases hke : k = e; · subst hke; exact hrHP_e
          cases hk : rHP' k
          · rfl
          · exfalso
            have hfl := hHP'un (single5 e) (mem_union_right _ heP) k (by simp [single5, hke, hk])
            have hflU : flip (single5 e) k ∈ U := hUeq ▸ mem_union_left _ hfl
            rw [flip_single_ne (Ne.symm hke), hU_eq_Re, mem_union, mem_singleton] at hflU
            rcases hflU with hR' | hs
            · have := ((hRmem _).mp hR').1; simp [pair5] at this
            · have := congrArg wt hs; rw [wt_pair (Ne.symm hke), wt_single] at this; omega
        have hHP_down : IsDown (H' ∪ P') := by
          rw [hrHP_all, isUnate_iff_isDown_refl] at hHP'un
          convert hHP'un using 1; ext z; rw [mem_image_refl]
          have hz : refl zero5 z = z := by funext i; simp [refl, zero5]
          rw [hz]
        -- Since E' = U \ (H' ∪ P') is an edge of R (disjoint from {0, e}), H' ∪ P' = R \ E' ∪ {e} is down-closed!
        -- So E' is an upper-ideal edge of R!
        have hR_sub : ∀ y ∈ R, y ∉ E' → y ∈ H' ∪ P' := fun y hy hyNE => by
          have hyU : y ∈ U := hU_eq_Re ▸ mem_union_left _ hy
          rw [hUeq, mem_union] at hyU; exact hyU.resolve_right hyNE
        have hup_edge : ∀ y ∈ E', ∀ k : Fin 5, y k = false → flip y k ∈ R → flip y k ∈ E' := by
          intro y hy k hyk hfkR
          by_contra hnfE
          have hfkHP := hR_sub _ hfkR hnfE
          have hyHP : y ∈ H' ∪ P' := by
            simpa [flip_flip] using hHP_down _ hfkHP k (by simp [flip, hyk])
          exact Finset.disjoint_left.mp hHPE'd hyHP hy
        have hE_disj_e : single5 e ∉ E' := fun h => Finset.disjoint_left.mp hHPE'd (mem_union_right _ heP) h
        have hE_in_R : E' ⊆ R := fun y hy => by
          have hyU : y ∈ U := hUeq ▸ mem_union_right _ hy
          rw [hU_eq_Re, mem_union, mem_singleton] at hyU
          exact hyU.resolve_right fun h => hE_disj_e (h ▸ hy)
        -- Therefore E' contains either triple5 a b1 c or triple5 a b1 d, and its neighbor pair5 a c / pair5 b1 c / pair5 a d / pair5 b1 d
        obtain ⟨p, q, hE2eq, hwp_lt⟩ : ∃ p q : Q5, E' = {p, q} ∧ ham1 p q ∧ wt p + 1 = wt q := by
          obtain ⟨u, i, hEeq'⟩ := unate_two_edge hE'u hE'c
          have hhm : ham1 u (flip u i) := (ham1_iff_exists_flip _ _).mpr ⟨i, rfl⟩
          rcases ham1_wt_diff hhm with h | h
          · exact ⟨u, flip u i, hEeq', hhm, h⟩
          · exact ⟨flip u i, u, by rw [hEeq', pair_comm], (ham1_iff_exists_flip _ _).mpr ⟨i, by rw [flip_flip]⟩, h⟩
        -- q must be a maximal element of R, i.e., triple5 a b1 c or triple5 a b1 d!
        have hq_max : q = triple5 a b1 c ∨ q = triple5 a b1 d := by
          have hqR := hE_in_R (by rw [hE2eq]; exact mem_insert_of_mem (mem_singleton_self q))
          have hq_up : ∀ k : Fin 5, q k = false → flip q k ∉ R := by
            intro k hqk hfkR
            have hfkE := hup_edge q (by rw [hE2eq]; simp) k hqk hfkR
            rw [hE2eq, mem_insert, mem_singleton] at hfkE
            rcases hfkE with hp_eq | hq_eq
            · have := wt_flip_false hqk; rw [hp_eq] at this; omega
            · have := congrFun hq_eq k; simp [flip, hqk] at this
          have hqe := ((hRmem q).mp hqR).1
          have hqncd := ((hRmem q).mp hqR).2
          have hqa : q a = true := by
            cases h : q a; · exact absurd ((hRmem _).mpr ⟨by rw [flip_apply_ne _ ha_ne.2.2.symm]; exact hqe,
                by simp [flip, ha_ne.1.symm, ha_ne.2.1.symm, hqncd]⟩) (hq_up a h)
            · rfl
          have hqb : q b1 = true := by
            cases h : q b1; · exact absurd ((hRmem _).mpr ⟨by rw [flip_apply_ne _ hb_ne.2.2.symm]; exact hqe,
                by simp [flip, hb_ne.1.symm, hb_ne.2.1.symm, hqncd]⟩) (hq_up b1 h)
            · rfl
          cases hqc : q c <;> cases hqd : q d
          · exfalso; exact absurd ((hRmem _).mpr ⟨by rw [flip_apply_ne _ hec]; exact hqe,
              by intro ⟨_, hfd⟩; rw [flip_apply_ne _ hcd.symm, hqd] at hfd; cases hfd⟩) (hq_up c hqc)
          · right; funext k
            have : k = a ∨ k = b1 ∨ k = c ∨ k = d ∨ k = e := by
              by_contra hn; push Not at hn
              have : k ∈ univ \ insert c (insert d I) := mem_sdiff.mpr ⟨mem_univ _, by
                rw [hIeq]; simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1]⟩
              rw [he_eq, mem_singleton] at this; exact hn.2.2.2.2 this
            rcases this with rfl | rfl | rfl | rfl | rfl <;>
              simp [triple5, hqa, hqb, hqc, hqd, hqe, hab, hab.symm, ha_ne.1, ha_ne.1.symm, ha_ne.2.1, ha_ne.2.1.symm, ha_ne.2.2, ha_ne.2.2.symm, hb_ne.1, hb_ne.1.symm, hb_ne.2.1, hb_ne.2.1.symm, hb_ne.2.2, hb_ne.2.2.symm, hcd, hcd.symm, hec, hec.symm, hed, hed.symm]
          · left; funext k
            have : k = a ∨ k = b1 ∨ k = c ∨ k = d ∨ k = e := by
              by_contra hn; push Not at hn
              have : k ∈ univ \ insert c (insert d I) := mem_sdiff.mpr ⟨mem_univ _, by
                rw [hIeq]; simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1]⟩
              rw [he_eq, mem_singleton] at this; exact hn.2.2.2.2 this
            rcases this with rfl | rfl | rfl | rfl | rfl <;>
              simp [triple5, hqa, hqb, hqc, hqd, hqe, hab, hab.symm, ha_ne.1, ha_ne.1.symm, ha_ne.2.1, ha_ne.2.1.symm, ha_ne.2.2, ha_ne.2.2.symm, hb_ne.1, hb_ne.1.symm, hb_ne.2.1, hb_ne.2.1.symm, hb_ne.2.2, hb_ne.2.2.symm, hcd, hcd.symm, hec, hec.symm, hed, hed.symm]
          · exact absurd ⟨hqc, hqd⟩ hqncd
        -- Helper to kill H' = R \ ({0, x} ∪ E') via opposing boundary directions!
        have hP_eq : ∃ x : Fin 5, (x = a ∨ x = b1 ∨ x = c ∨ x = d) ∧
            P' = {zero5, single5 e, single5 x} := by
          obtain ⟨i, j, hij, hP3⟩ := unate_three_punctured hP'u hP'c
          -- refl rA rP must be zero5 (since single5 e ∈ P' and P' ⊆ U)
          have hrP0 : refl rA rP = zero5 := by
            have hrP_ne_k : ∀ k : Fin 5, k ≠ e → refl rA rP k = false := by
              intro k hke; cases hk : refl rA rP k
              · rfl
              · exfalso
                have hfl := hP'u (single5 e) heP k (by simp [single5, hke, hk])
                have hflU : flip (single5 e) k ∈ U := hUeq ▸ mem_union_left _ (mem_union_right _ hfl)
                rw [flip_single_ne (Ne.symm hke), hU_eq_Re, mem_union, mem_singleton] at hflU
                rcases hflU with hR' | hs
                · have := ((hRmem _).mp hR').1; simp [pair5] at this
                · have := congrArg wt hs; rw [wt_pair (Ne.symm hke), wt_single] at this; omega
            cases hre : refl rA rP e
            · funext k; by_cases hke : k = e
              · subst hke; exact hre
              · exact hrP_ne_k k hke
            · exfalso
              have hrP_eq_e : refl rA rP = single5 e := by
                funext k; by_cases hke : k = e
                · subst hke; simp [single5, hre]
                · simp [single5, hke, hrP_ne_k k hke]
              rw [hrP_eq_e] at hP3
              have hne_pair : i ≠ e ∨ j ≠ e := by
                by_contra hb; push Not at hb; exact hij (hb.1.trans hb.2.symm)
              rcases hne_pair with hie | hje
              · have hfl : flip (single5 e) i ∈ U := hUeq ▸ mem_union_left _ (mem_union_right _ (by rw [hP3]; simp))
                rw [flip_single_ne hie.symm, hU_eq_Re, mem_union, mem_singleton] at hfl
                rcases hfl with hR' | hs
                · have := ((hRmem _).mp hR').1; simp [pair5] at this
                · have := congrArg wt hs; rw [wt_pair hie.symm, wt_single] at this; omega
              · have hfl : flip (single5 e) j ∈ U := hUeq ▸ mem_union_left _ (mem_union_right _ (by rw [hP3]; simp))
                rw [flip_single_ne hje.symm, hU_eq_Re, mem_union, mem_singleton] at hfl
                rcases hfl with hR' | hs
                · have := ((hRmem _).mp hR').1; simp [pair5] at this
                · have := congrArg wt hs; rw [wt_pair hje.symm, wt_single] at this; omega
          -- Wait: using `h0P`, `heP`, `hP'u`, let's get P' = {0, e, x} directly from `hP3`!
          obtain ⟨i', j', hi'j', hP3'⟩ := down_three_exact (by
            intro x hx l hxl; rw [hrP0] at hP'u; exact hP'u x hx l (by simp [hxl, zero5])) hP'c
          have he_ij : i' = e ∨ j' = e := by
            rw [hP3'] at heP; simp only [mem_insert, mem_singleton] at heP
            rcases heP with h | h | h
            · exact absurd h (single5_ne_zero e)
            · exact Or.inl (single5_injective h).symm
            · exact Or.inr (single5_injective h).symm
          have hax : ∀ x : Fin 5, x ≠ e → x = a ∨ x = b1 ∨ x = c ∨ x = d := fun x hxe => by
            by_contra hn; push Not at hn
            have : x ∈ univ \ insert c (insert d I) := mem_sdiff.mpr ⟨mem_univ _, by simp [hIeq, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]⟩
            rw [he_eq, mem_singleton] at this; exact hxe this
          rcases he_ij with rfl | rfl
          · exact ⟨j', hax j' hi'j'.symm, hP3'⟩
          · exact ⟨i', hax i' hi'j', by rw [hP3']; ext z; simp only [mem_insert, mem_singleton]; exact or_congr_right or_comm⟩
        -- Now H' = R \ ({0, x} ∪ {p, q}) is NOT unate in every single (q, p, x) case!
        obtain ⟨x, hx4, hP'eq⟩ := hP_eq
        have hH'_mem : ∀ z : Q5, z ∈ H' ↔ z ∈ R ∧ z ≠ zero5 ∧ z ≠ single5 x ∧ z ≠ p ∧ z ≠ q := by
          intro z
          have : z ∈ H' ↔ z ∈ U ∧ z ∉ P' ∧ z ∉ E' := by
            rw [hUeq]; constructor
            · intro h; exact ⟨mem_union_left _ (mem_union_left _ h),
                fun hp => Finset.disjoint_left.mp hHP'd h hp,
                fun he => Finset.disjoint_left.mp hHPE'd (mem_union_left _ h) he⟩
            · rintro ⟨hu, hnp, hne⟩; rw [mem_union, mem_union] at hu
              exact (hu.resolve_right hne).resolve_right hnp
          rw [this, hU_eq_Re, hP'eq, hE2eq]; simp only [mem_union, mem_insert, mem_singleton, not_or]
          constructor
          · rintro ⟨hr | rfl, ⟨_, hne, hnx⟩, hnp, hnq⟩
            · exact ⟨hr, by assumption, hnx, hnp, hnq⟩
            · exact absurd rfl hne
          · rintro ⟨hr, h0, hnx, hnp, hnq⟩
            exact ⟨Or.inl hr, ⟨h0, fun h => by have := ((hRmem _).mp hr).1; rw [h] at this; simp [single5] at this, hnx⟩, hnp, hnq⟩
        -- Exhibit opposing boundaries in `H'` for any direction `dir`:
        -- `u1 ∈ H', flip u1 dir ∉ H'` with `u1 dir = false`, and `u2 ∈ H', flip u2 dir ∉ H'` with `u2 dir = true`!
        have hnot_unate : ∀ (dir : Fin 5) (u1 u2 : Q5),
            u1 dir = false → u1 ∈ H' → flip u1 dir ∉ H' →
            u2 dir = true → u2 ∈ H' → flip u2 dir ∉ H' → False := by
          intro dir u1 u2 h1f h1m h1n h2t h2m h2n
          cases hr : refl rA rH dir
          · exact h2n (hH'u u2 h2m dir (by simp [h2t, hr]))
          · exact h1n (hH'u u1 h1m dir (by simp [h1f, hr]))
        -- Check q ∈ {triple5 a b1 c, triple5 a b1 d}, p ∈ {pair5 a c, pair5 b1 c} (resp. d)!
        have hkill : ∀ (c' d' a' b' : Fin 5),
            (c' = c ∧ d' = d ∨ c' = d ∧ d' = c) →
            (a' = a ∧ b' = b1 ∨ a' = b1 ∧ b' = a) →
            q = triple5 a' b' c' → p = pair5 a' c' → False := by
          intro c' d' a' b' hcd_p hab_p hq_e hp_e
          have ha'_ne : a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ a' ≠ e := by
            rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hab, ha_ne.1, ha_ne.2.1, ha_ne.2.2⟩
            · exact ⟨hab.symm, hb_ne.1, hb_ne.2.1, hb_ne.2.2⟩
            · exact ⟨hab, ha_ne.2.1, ha_ne.1, ha_ne.2.2⟩
            · exact ⟨hab.symm, hb_ne.2.1, hb_ne.1, hb_ne.2.2⟩
          have hb'_ne : b' ≠ c' ∧ b' ≠ d' ∧ b' ≠ e := by
            rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hb_ne
            · exact ha_ne
            · exact ⟨hb_ne.2.1, hb_ne.1, hb_ne.2.2⟩
            · exact ⟨ha_ne.2.1, ha_ne.1, ha_ne.2.2⟩
          have hc'd' : c' ≠ d' := by rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcd; exact hcd.symm
          have hc'e : c' ≠ e := by rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hec.symm; exact hed.symm
          have hd'e : d' ≠ e := by rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hed.symm; exact hec.symm
          have hR' : ∀ z : Q5, z ∈ R ↔ z e = false ∧ ¬ (z c' = true ∧ z d' = true) := by
            intro z; rw [hRmem]; rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Iff.rfl
            · exact and_congr_right fun _ => not_congr and_comm
          have hx4' : x = a' ∨ x = b' ∨ x = c' ∨ x = d' := by
            rcases hcd_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx4
            · rcases hx4 with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
            · rcases hx4 with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))
            · rcases hx4 with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))
          have hne_s : ∀ i j : Fin 5, i ≠ j → single5 i ≠ single5 j := fun i j h hh => h (single5_injective hh)
          have hne_sw : ∀ i j k : Fin 5, j ≠ k → single5 i ≠ pair5 j k := fun i j k h hh => by
            have := congrArg wt hh; rw [wt_single, wt_pair h] at this; omega
          have hne_st : ∀ i j k l : Fin 5, j ≠ k → j ≠ l → k ≠ l → single5 i ≠ triple5 j k l := fun i j k l h1 h2 h3 hh => by
            have := congrArg wt hh; rw [wt_single, wt_triple h1 h2 h3] at this; omega
          have hne_pw : ∀ i j k l m : Fin 5, i ≠ j → k ≠ l → k ≠ m → l ≠ m → pair5 i j ≠ triple5 k l m := fun i j k l m h1 h2 h3 h4 hh => by
            have := congrArg wt hh; rw [wt_pair h1, wt_triple h2 h3 h4] at this; omega
          rcases hx4' with hx_e | hx_e | hx_e | hx_e <;> subst x
          · -- x = a': oppose on c' at (d' -> c'd') and (b' -> b'c')? Wait: 0->c' fails since 0∉H', use (b' -> b'c') and (d' -> c'd')!
            -- Check: d' ∈ H', flip d' c' = pair5 d' c' ∉ R; flip (pair5 a' b') c' = triple5 a' b' c' = q ∉ H'!
            -- Wait: use (c' -> 0) for dir=c' (u2 = c', flip = 0 ∉ H'), and u1 = pair5 a' b' (flip = q ∉ H')!
            exact hnot_unate c' (pair5 a' b') (single5 c')
              (by simp [pair5, ha'_ne.2.1.symm, hb'_ne.1.symm])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [pair5, ha'_ne.2.2.2.symm, hb'_ne.2.2.symm], by simp [pair5, ha'_ne.2.1.symm, hb'_ne.1.symm]⟩,
                fun h => by have := congrArg wt h; rw [wt_pair ha'_ne.1, wt_zero] at this; omega,
                (hne_sw _ _ _ ha'_ne.1).symm,
                by rw [hp_e]; intro h; have := congrFun h b'; simp [pair5, ha'_ne.1.symm, hb'_ne.1] at this,
                by rw [hq_e]; exact hne_pw _ _ _ _ _ ha'_ne.1 ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => by
                have hfl : flip (pair5 a' b') c' = q := by
                  rw [hq_e]; funext k; by_cases hk : k = c'
                  · subst hk; simp [flip, pair5, triple5, ha'_ne.2.1.symm, hb'_ne.1.symm]
                  · simp [flip, pair5, triple5, hk]
                exact ((hH'_mem _).mp h).2.2.2.2 hfl)
              (by simp [single5])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [single5, hc'e.symm], by simp [single5, hc'd'.symm]⟩,
                single5_ne_zero _, hne_s _ _ ha'_ne.2.1.symm,
                by rw [hp_e]; exact hne_sw _ _ _ ha'_ne.2.1,
                by rw [hq_e]; exact hne_st _ _ _ _ ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => ((hH'_mem _).mp h).2.1 (flip_single_self c'))
          · -- x = b': same! u1 = pair5 a' b' (flip c' = q), u2 = single5 c' (flip c' = 0)!
            exact hnot_unate c' (pair5 a' b') (single5 c')
              (by simp [pair5, ha'_ne.2.1.symm, hb'_ne.1.symm])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [pair5, ha'_ne.2.2.2.symm, hb'_ne.2.2.symm], by simp [pair5, ha'_ne.2.1.symm, hb'_ne.1.symm]⟩,
                fun h => by have := congrArg wt h; rw [wt_pair ha'_ne.1, wt_zero] at this; omega,
                (hne_sw _ _ _ ha'_ne.1).symm,
                by rw [hp_e]; intro h; have := congrFun h b'; simp [pair5, ha'_ne.1.symm, hb'_ne.1] at this,
                by rw [hq_e]; exact hne_pw _ _ _ _ _ ha'_ne.1 ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => by
                have hfl : flip (pair5 a' b') c' = q := by
                  rw [hq_e]; funext k; by_cases hk : k = c'
                  · subst hk; simp [flip, pair5, triple5, ha'_ne.2.1.symm, hb'_ne.1.symm]
                  · simp [flip, pair5, triple5, hk]
                exact ((hH'_mem _).mp h).2.2.2.2 hfl)
              (by simp [single5])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [single5, hc'e.symm], by simp [single5, hc'd'.symm]⟩,
                single5_ne_zero _, hne_s _ _ hb'_ne.1.symm,
                by rw [hp_e]; exact hne_sw _ _ _ ha'_ne.2.1,
                by rw [hq_e]; exact hne_st _ _ _ _ ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => ((hH'_mem _).mp h).2.1 (flip_single_self c'))
          · -- x = c': oppose on d' at u1 = pair5 a' b' (flip d' = a'b'd' ∈ H'?) NO! Use u1 = single5 a' (flip c' = p ∉ H') vs u2 = pair5 b' c' (flip c' = b')?
            -- Paper uses d'-boundary at (0 -> d') and (ac -> acd); since 0 ∉ H', use (single5 a' -> pair5 a' d')? Wait: 0 is missing,
            -- check u1 = single5 d' (flip a' = pair5 a' d' ∈ H')? For dir = d':
            --   u1 = single5 a', flip d' = pair5 a' d' ∈ H'.
            --   What about u2 = pair5 b' d', flip d' = b' ∈ H'.
            --   Use dir = c' instead!
            --   u1 = single5 a' (c' = false, flip c' = pair5 a' c' = p ∉ H'!)
            --   u2 = pair5 b' c' (c' = true, wait flip c' = b' ∈ H'!)
            --   Check dir = c', u2 = pair5 b' c' -> nope; check dir = d': u2 = single5 d' (flip d' = 0 ∉ H'!), u1 = pair5 a' b' (flip d' = a'b'd' ∈ H')
            --   WAIT: check ALL 8 vertices of H' when x = c', p = a'c', q = a'b'c':
            --   H' = {a', b', d', a'b', a'd', b'd', b'c', a'b'd'}!
            --   Notice on dir = c': ONLY b'c' has c'=true, b' has c'=false -> flip c' of b'c' IS b' ∈ H', and flip c' of a' is a'c' ∉ H', flip c' of d' is c'd' ∉ H', flip c' of a'b' is a'b'c' ∉ H'!
            --   WAIT: check H' = {a', b', d', a'b', a'd', b'd', b'c', a'b'd'} for unateness!
            --   On dir = c': ALL true -> false stay in H', so r_c' = false!
            --   On dir = d': u1 = single5 b' (d'=false), u2 = single5 d' (d'=true, flip d'=0 ∉ H'!), u1' = pair5 b' c' (d'=false, flip d'=b'c'd' ∉ H'!) -> r_d' = false!
            --   So (r_c', r_d') = (false, false), check flip c' of d' = c'd' ∉ H'!
            --   Check dir = a': a' ∈ H', flip a' = 0 ∉ H' -> r_a' = false! Wait: b'c' has a'=false, flip a' = a'b'c' ∉ H'!
            --   So a' -> 0 ∉ H' AND b'c' -> a'b'c' ∉ H'!! OPPOSING ON DIR = a'!!
            exact hnot_unate a' (pair5 b' c') (single5 a')
              (by simp [pair5, ha'_ne.1, ha'_ne.2.1])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [pair5, hb'_ne.2.2.symm, hc'e.symm], by simp [pair5, hb'_ne.2.1.symm, hc'd'.symm]⟩,
                fun h => by have := congrArg wt h; rw [wt_pair hb'_ne.1, wt_zero] at this; omega,
                hne_sw _ _ _ hb'_ne.1 |>.symm,
                by rw [hp_e]; intro h; have := congrFun h b'; simp [pair5, ha'_ne.1.symm, hb'_ne.1] at this,
                by rw [hq_e]; exact hne_pw _ _ _ _ _ hb'_ne.1 ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => by
                have hfl : flip (pair5 b' c') a' = q := by
                  rw [hq_e]; funext k; by_cases hk : k = a'
                  · subst hk; simp [flip, pair5, triple5, ha'_ne.1, ha'_ne.2.1]
                  · simp [flip, pair5, triple5, hk]
                exact ((hH'_mem _).mp h).2.2.2.2 hfl)
              (by simp [single5])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [single5, ha'_ne.2.2.2.symm], by simp [single5, ha'_ne.2.1.symm]⟩,
                single5_ne_zero _, hne_s _ _ ha'_ne.2.1,
                by rw [hp_e]; exact hne_sw _ _ _ ha'_ne.2.1,
                by rw [hq_e]; exact hne_st _ _ _ _ ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => ((hH'_mem _).mp h).2.1 (flip_single_self a'))
          · -- x = d': H' = {a', b', c', a'b', a'd', b'd', b'c', a'b'd'}!
            -- Check dir = c': u1 = pair5 a' b' (c'=false, flip c' = a'b'c' = q ∉ H'!), u2 = single5 c' (c'=true, flip c' = 0 ∉ H'!)!
            exact hnot_unate c' (pair5 a' b') (single5 c')
              (by simp [pair5, ha'_ne.2.1.symm, hb'_ne.1.symm])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [pair5, ha'_ne.2.2.2.symm, hb'_ne.2.2.symm], by simp [pair5, ha'_ne.2.1.symm, hb'_ne.1.symm]⟩,
                fun h => by have := congrArg wt h; rw [wt_pair ha'_ne.1, wt_zero] at this; omega,
                (hne_sw _ _ _ ha'_ne.1).symm,
                by rw [hp_e]; intro h; have := congrFun h b'; simp [pair5, ha'_ne.1.symm, hb'_ne.1] at this,
                by rw [hq_e]; exact hne_pw _ _ _ _ _ ha'_ne.1 ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => by
                have hfl : flip (pair5 a' b') c' = q := by
                  rw [hq_e]; funext k; by_cases hk : k = c'
                  · subst hk; simp [flip, pair5, triple5, ha'_ne.2.1.symm, hb'_ne.1.symm]
                  · simp [flip, pair5, triple5, hk]
                exact ((hH'_mem _).mp h).2.2.2.2 hfl)
              (by simp [single5])
              ((hH'_mem _).mpr ⟨(hR' _).mpr ⟨by simp [single5, hc'e.symm], by simp [single5, hc'd'.symm]⟩,
                single5_ne_zero _, hne_s _ _ hc'd',
                by rw [hp_e]; exact hne_sw _ _ _ ha'_ne.2.1,
                by rw [hq_e]; exact hne_st _ _ _ _ ha'_ne.1 ha'_ne.2.1 hb'_ne.1⟩)
              (fun h => ((hH'_mem _).mp h).2.1 (flip_single_self c'))
        -- Extract `p` from `q` and apply `hkill`!
        rcases hq_max with hq_c | hq_d
        · obtain ⟨k, hk⟩ := (ham1_iff_exists_flip q p).mp (by
            obtain ⟨i, hi⟩ := (ham1_iff_exists_flip p q).mp hwp_lt.1
            exact (ham1_iff_exists_flip q p).mpr ⟨i, by rw [hi, flip_flip]⟩)
          have hqk : q k = true := by
            cases h : q k
            · have := wt_flip_false h; rw [← hk] at this; omega
            · rfl
          rw [hq_c] at hqk
          have hk3 : k = a ∨ k = b1 ∨ k = c := by simpa [triple5] using hqk
          rcases hk3 with hk_e | hk_e | hk_e <;> subst k
          · refine hkill c d b1 a (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              (by rw [hq_c]; funext l; simp [triple5, or_comm, or_left_comm]) ?_
            rw [hk, hq_c]; funext l; by_cases hl : l = a
            · subst hl; simp [flip, triple5, pair5, hab, ha_ne.1]
            · simp [flip, triple5, pair5, hl]
          · refine hkill c d a b1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hq_c ?_
            rw [hk, hq_c]; funext l; by_cases hl : l = b1
            · subst hl; simp [flip, triple5, pair5, hab.symm, hb_ne.1]
            · simp [flip, triple5, pair5, hl]
          · exfalso -- p = pair5 a b1, impossible because flip (pair5 a b1) d = triple5 a b1 d ∈ R!
            have hp_ab : p = pair5 a b1 := by
              rw [hk, hq_c]; funext l; by_cases hl : l = c
              · subst hl; simp [flip, triple5, pair5, ha_ne.1.symm, hb_ne.1.symm]
              · simp [flip, triple5, pair5, hl]
            have hflR : flip p d ∈ R := by
              rw [hp_ab, hRmem]
              refine ⟨?_, ?_⟩
              · rw [flip_apply_ne _ hed]; simp [pair5, ha_ne.2.2.symm, hb_ne.2.2.symm]
              · intro ⟨hfc, _⟩; rw [flip_apply_ne _ hcd] at hfc; simp [pair5, ha_ne.1.symm, hb_ne.1.symm] at hfc
            have hflE := hup_edge p (by rw [hE2eq]; simp) d (by rw [hp_ab]; simp [pair5, ha_ne.2.1.symm, hb_ne.2.1.symm]) hflR
            rw [hE2eq, mem_insert, mem_singleton] at hflE
            rcases hflE with hp_eq | hq_eq
            · have := congrFun hp_eq d; simp [flip, hp_ab, pair5, ha_ne.2.1.symm, hb_ne.2.1.symm] at this
            · have := congrFun hq_eq d; rw [hq_c] at this
              simp [flip, hp_ab, pair5, triple5, ha_ne.2.1.symm, hb_ne.2.1.symm, hcd.symm] at this
        · obtain ⟨k, hk⟩ := (ham1_iff_exists_flip q p).mp (by
            obtain ⟨i, hi⟩ := (ham1_iff_exists_flip p q).mp hwp_lt.1
            exact (ham1_iff_exists_flip q p).mpr ⟨i, by rw [hi, flip_flip]⟩)
          have hqk : q k = true := by
            cases h : q k
            · have := wt_flip_false h; rw [← hk] at this; omega
            · rfl
          rw [hq_d] at hqk
          have hk3 : k = a ∨ k = b1 ∨ k = d := by simpa [triple5] using hqk
          rcases hk3 with hk_e | hk_e | hk_e <;> subst k
          · refine hkill d c b1 a (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
              (by rw [hq_d]; funext l; simp [triple5, or_comm, or_left_comm]) ?_
            rw [hk, hq_d]; funext l; by_cases hl : l = a
            · subst hl; simp [flip, triple5, pair5, hab, ha_ne.2.1]
            · simp [flip, triple5, pair5, hl]
          · refine hkill d c a b1 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hq_d ?_
            rw [hk, hq_d]; funext l; by_cases hl : l = b1
            · subst hl; simp [flip, triple5, pair5, hab.symm, hb_ne.2.1]
            · simp [flip, triple5, pair5, hl]
          · exfalso
            have hp_ab : p = pair5 a b1 := by
              rw [hk, hq_d]; funext l; by_cases hl : l = d
              · subst hl; simp [flip, triple5, pair5, ha_ne.2.1.symm, hb_ne.2.1.symm]
              · simp [flip, triple5, pair5, hl]
            have hflR : flip p c ∈ R := by
              rw [hp_ab, hRmem]
              refine ⟨?_, ?_⟩
              · rw [flip_apply_ne _ hec]; simp [pair5, ha_ne.2.2.symm, hb_ne.2.2.symm]
              · intro ⟨_, hfd⟩; rw [flip_apply_ne _ hcd.symm] at hfd; simp [pair5, ha_ne.2.1.symm, hb_ne.2.1.symm] at hfd
            have hflE := hup_edge p (by rw [hE2eq]; simp) c (by rw [hp_ab]; simp [pair5, ha_ne.1.symm, hb_ne.1.symm]) hflR
            rw [hE2eq, mem_insert, mem_singleton] at hflE
            rcases hflE with hp_eq | hq_eq
            · have := congrFun hp_eq c; simp [flip, hp_ab, pair5, ha_ne.1.symm, hb_ne.1.symm] at this
            · have := congrFun hq_eq c; rw [hq_d] at this
              simp [flip, hp_ab, pair5, triple5, ha_ne.1.symm, hb_ne.1.symm, hcd] at this
      · -- Case 2a: e ∈ E' => E' = {0, e}, so R \ {0} = H' ∪ P' is NOT unate!
        have h0E : zero5 ∈ E' := isUnate_zero_not_isolated hE'u (by omega) heE fun y hy hyE =>
          he_nbr y hy (hUeq ▸ mem_union_right _ hyE)
        have hE2eq : E' = {zero5, single5 e} := by
          refine (Finset.eq_of_subset_of_card_le (fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [hE'c, card_pair (single5_ne_zero e).symm])).symm
        have hHP_mem : ∀ z : Q5, z ∈ H' ∪ P' ↔ z ∈ R ∧ z ≠ zero5 := by
          intro z
          have : z ∈ H' ∪ P' ↔ z ∈ U ∧ z ∉ E' := by
            rw [hUeq]; constructor
            · intro h; exact ⟨mem_union_left _ h, fun he => Finset.disjoint_left.mp hHPE'd h he⟩
            · rintro ⟨hu, hne⟩; exact (mem_union.mp hu).resolve_right hne
          rw [this, hU_eq_Re, hE2eq]; simp only [mem_union, mem_insert, mem_singleton, not_or]
          exact ⟨fun ⟨hr, h0, hne⟩ => ⟨hr.resolve_right hne, h0⟩,
            fun ⟨hr, h0⟩ => ⟨Or.inl hr, h0, fun h => by have := ((hRmem _).mp hr).1; rw [h] at this; simp [single5] at this⟩⟩
        cases hrc : rHP' c
        · -- rHP' c = false: pair5 c ... wait: single5 c ∈ H' ∪ P', flip c = 0 ∉ H' ∪ P'!
          have hsc : single5 c ∈ H' ∪ P' := (hHP_mem _).mpr
            ⟨(hRmem _).mpr ⟨by simp [single5, hec], by simp [single5, hcd.symm]⟩, single5_ne_zero c⟩
          have h0 := hHP'un (single5 c) hsc c (by simp [single5, hrc])
          rw [flip_single_self] at h0; exact ((hHP_mem _).mp h0).2 rfl
        · -- rHP' c = true: single5 d ∈ H' ∪ P', flip c = pair5 c d ∉ R!
          have hsd : single5 d ∈ H' ∪ P' := (hHP_mem _).mpr
            ⟨(hRmem _).mpr ⟨by simp [single5, hed], by simp [single5, hcd]⟩, single5_ne_zero d⟩
          have hfl := hHP'un (single5 d) hsd c (by simp [single5, hcd, hrc])
          rw [flip_single_ne hcd.symm] at hfl
          exact ((hRmem _).mp ((hHP_mem _).mp hfl).1).2 ⟨by simp [pair5], by simp [pair5]⟩
    · left
      have he0 : ∀ x ∈ U, x e = false := fun x hx => by
        cases hxe : x e
        · rfl
        · exact absurd (isDown_single_mem hd hx hxe) hse_in
      obtain ⟨h0e, j1, j2, j3, j4, h1e, h2e, h3e, h4e, h12', h13', h14', h23', h24', h34',
        m1, m2, m3, m4⟩ := branch_13_four_axes hd hUc he0 e rfl
      exact ⟨e, j1, j2, j3, j4, h1e.symm, h2e.symm, h3e.symm, h4e.symm,
        h12', h13', h14', h23', h24', h34', h0e, m1, m2, m3, m4⟩

/-! ### Part 4: The 15-leaf branch and the 32-leaf obstruction -/

lemma perfect_2_has_face {U L R : Finset Q5} {a rL rR : Q5}
    (hdisj : Disjoint L R) (hU : U = unateHull a (L ∪ R))
    (hL : ∃ IL : Finset (Fin 5), IL.card = 1 ∧ faceThrough rL IL ⊆ L)
    (hR : ∃ IR : Finset (Fin 5), IR.card = 1 ∧ faceThrough rR IR ⊆ R) :
    ∃ I : Finset (Fin 5), I.card = 2 ∧ faceThrough a I ⊆ U := by
  obtain ⟨IL, hIL, hsL⟩ := hL
  obtain ⟨IR, hIR, hsR⟩ := hR
  by_cases h1 : ∃ i : Fin 5, i ∉ IL ∧ rL i ≠ a i
  · obtain ⟨i, hi, hdiff⟩ := h1
    refine ⟨insert i IL, by rw [card_insert_of_notMem hi, hIL], ?_⟩
    intro z hz
    have := faceThrough_subset_unateHull_expand hi hdiff hz
    rw [hU, unateHull_union]
    refine mem_union_left _ ?_
    rw [unateHull, mem_filter] at this ⊢
    obtain ⟨_, y, hy, hyh⟩ := this
    exact ⟨mem_univ _, y, hsL hy, hyh⟩
  · by_cases h2 : ∃ i : Fin 5, i ∉ IR ∧ rR i ≠ a i
    · obtain ⟨i, hi, hdiff⟩ := h2
      refine ⟨insert i IR, by rw [card_insert_of_notMem hi, hIR], ?_⟩
      intro z hz
      have := faceThrough_subset_unateHull_expand hi hdiff hz
      rw [hU, unateHull_union]
      refine mem_union_right _ ?_
      rw [unateHull, mem_filter] at this ⊢
      obtain ⟨_, y, hy, hyh⟩ := this
      exact ⟨mem_univ _, y, hsR hy, hyh⟩
    · exfalso; push Not at h1 h2
      have haL : a ∈ L := hsL ((mem_faceThrough ..).mpr fun i hi => (h1 i hi).symm)
      have haR : a ∈ R := hsR ((mem_faceThrough ..).mpr fun i hi => (h2 i hi).symm)
      exact Finset.disjoint_left.mp hdisj haL haR

lemma branch_1_has_face {U L R : Finset Q5} {a rL rR : Q5}
    (hdisj : Disjoint L R) (hU : U = unateHull a (L ∪ R))
    (hL : rL ∈ L) (hR : rR ∈ R) :
    ∃ I : Finset (Fin 5), I.card = 1 ∧ faceThrough a I ⊆ U := by
  have h1 : ∃ IL : Finset (Fin 5), IL.card = 0 ∧ faceThrough rL IL ⊆ L :=
    ⟨∅, card_empty, fun z hz => by
      have heq : z = rL := funext fun i => (mem_faceThrough ..).mp hz i (notMem_empty i)
      rwa [heq]⟩
  have h2 : ∃ IR : Finset (Fin 5), IR.card = 0 ∧ faceThrough rR IR ⊆ R :=
    ⟨∅, card_empty, fun z hz => by
      have heq : z = rR := funext fun i => (mem_faceThrough ..).mp hz i (notMem_empty i)
      rwa [heq]⟩
  obtain ⟨IL, hIL, hsL⟩ := h1
  obtain ⟨IR, hIR, hsR⟩ := h2
  by_cases d1 : ∃ i : Fin 5, i ∉ IL ∧ rL i ≠ a i
  · obtain ⟨i, hi, hdiff⟩ := d1
    refine ⟨insert i IL, by rw [card_insert_of_notMem hi, hIL], fun z hz => ?_⟩
    have := faceThrough_subset_unateHull_expand hi hdiff hz
    rw [hU, unateHull_union]; refine mem_union_left _ ?_
    rw [unateHull, mem_filter] at this ⊢; obtain ⟨_, y, hy, hh⟩ := this
    exact ⟨mem_univ _, y, hsL hy, hh⟩
  · by_cases d2 : ∃ i : Fin 5, i ∉ IR ∧ rR i ≠ a i
    · obtain ⟨i, hi, hdiff⟩ := d2
      refine ⟨insert i IR, by rw [card_insert_of_notMem hi, hIR], fun z hz => ?_⟩
      have := faceThrough_subset_unateHull_expand hi hdiff hz
      rw [hU, unateHull_union]; refine mem_union_right _ ?_
      rw [unateHull, mem_filter] at this ⊢; obtain ⟨_, y, hy, hh⟩ := this
      exact ⟨mem_univ _, y, hsR hy, hh⟩
    · exfalso; push Not at d1 d2
      have haL : a ∈ L := hsL ((mem_faceThrough ..).mpr fun i hi => (d1 i hi).symm)
      have haR : a ∈ R := hsR ((mem_faceThrough ..).mpr fun i hi => (d2 i hi).symm)
      exact Finset.disjoint_left.mp hdisj haL haR

lemma f8_is_face3 {F8 C4 F4 : Finset Q5} {r8 rC4 rF4 : Q5} {IF : Finset (Fin 5)}
    (hF8u : IsUnate r8 F8) (hF8c : F8.card = 8)
    (hdisj : Disjoint C4 F4) (heq : F8 = F4 ∪ C4)
    (hIF : IF.card = 2) (hF4eq : F4 = faceThrough rF4 IF)
    (hC4u : IsUnate rC4 C4) (hC4c : C4.card = 4) :
    ∃ I : Finset (Fin 5), I.card = 3 ∧ F8 = faceThrough r8 I := by
  let U := F8.image (refl r8)
  have hd : IsDown U := (isUnate_iff_isDown_refl r8 F8).mp hF8u
  have hUc : U.card = 8 := by rw [card_image_refl]; exact hF8c
  have hUeq : U = faceThrough (refl r8 rF4) IF ∪ C4.image (refl r8) := by
    simp only [U, heq, image_union, hF4eq, faceThrough_image_refl]
  by_cases h0F : zero5 ∈ faceThrough (refl r8 rF4) IF
  swap
  · -- Then r := refl r8 rF4 has weight ≥ 1; weight ≥ 2 gives 3 disjoint 4-faces (12 > 8)!
    let rf := refl r8 rF4
    have hsubF : faceThrough rf IF ⊆ U := by rw [hUeq]; exact subset_union_left
    have hpos : ∃ j : Fin 5, j ∉ IF ∧ rf j = true := by
      by_contra hall; push Not at hall
      apply h0F; rw [mem_faceThrough]; intro k hk; simp [zero5]; exact Bool.eq_false_iff.mpr (hall k hk)
    obtain ⟨j, hjI, hrfj⟩ := hpos
    let rf' := flip rf j
    have hsubF' : faceThrough rf' IF ⊆ U := by
      intro x hx; rw [mem_faceThrough] at hx
      have hfx : flip x j ∈ faceThrough rf IF := (mem_faceThrough ..).mpr fun k hk => by
        by_cases hkj : k = j
        · subst hkj; simp [flip, hrfj, rf', hx k hk]
        · rw [flip_apply_ne _ hkj, hx k hk]; exact flip_apply_ne rf hkj
      have hxj_t : flip x j j = true := by rw [flip_apply_self, hx j hjI]; simp [rf', flip, hrfj]
      simpa [flip_flip] using hd _ (hsubF hfx) j hxj_t
    have hdisjF : Disjoint (faceThrough rf IF) (faceThrough rf' IF) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have a1 := (mem_faceThrough ..).mp h1 j hjI
      have a2 := (mem_faceThrough ..).mp h2 j hjI
      have heq_rf : rf j = rf' j := a1.symm.trans a2
      have hrf'j : rf' j = !(rf j) := by show flip rf j j = !(rf j); exact flip_apply_self rf j
      rw [hrf'j] at heq_rf
      exact (Bool.eq_not_self _).mp heq_rf
    have hU8 : U = faceThrough rf IF ∪ faceThrough rf' IF :=
      (Finset.eq_of_subset_of_card_le (union_subset hsubF hsubF') (by
        rw [card_union_of_disjoint hdisjF, card_faceThrough, card_faceThrough, hIF, hUc]; norm_num)).symm
    have hrf_other : ∀ k : Fin 5, k ∉ IF → k ≠ j → rf k = false := by
      intro k hkI hkj; cases hrfk : rf k; · rfl
      exfalso
      let x0 : Q5 := fun m => if m ∈ IF then false else flip rf k m
      have hx0_rfk : flip x0 k ∈ faceThrough rf IF := (mem_faceThrough ..).mpr fun m hm => by
        by_cases hmk : m = k
        · rw [hmk]; simp [x0, flip, hkI, hrfk]
        · simp [x0, flip, hm, hmk]
      have hx0U : x0 ∈ U := by
        simpa [flip_flip] using hd _ (hsubF hx0_rfk) k (by simp [x0, flip, hkI, hrfk])
      rw [hU8, mem_union] at hx0U
      rcases hx0U with h1 | h2
      · have := (mem_faceThrough ..).mp h1 k hkI; simp [x0, flip, hkI, hrfk] at this
      · have := (mem_faceThrough ..).mp h2 j hjI; simp [x0, rf', flip, hjI, hkj.symm, hrfj] at this
    have hUface : U = faceThrough zero5 (insert j IF) := by
      rw [hU8]; ext z; simp only [mem_union, mem_faceThrough, zero5]
      constructor
      · rintro (h | h) m hm
        · simp only [mem_insert, not_or] at hm; rw [h m hm.2]; exact hrf_other m hm.2 hm.1
        · simp only [mem_insert, not_or] at hm; rw [h m hm.2]; simp [rf', flip, hm.1, hrf_other m hm.2 hm.1]
      · intro h; cases hzj : z j
        · right; intro m hm; by_cases hmj : m = j
          · subst hmj; simp [rf', flip, hrfj, hzj]
          · simp [rf', flip, hmj, hrf_other m hm hmj]; exact h m (by simp [hmj, hm])
        · left; intro m hm; by_cases hmj : m = j
          · subst hmj; rw [hzj, hrfj]
          · rw [hrf_other m hm hmj]; exact h m (by simp [hmj, hm])
    refine ⟨insert j IF, by rw [card_insert_of_notMem hjI, hIF], ?_⟩
    ext z; have hz : z ∈ F8 ↔ refl r8 z ∈ U := by simp only [U, mem_image_refl, refl_refl]
    rw [hz, hUface, mem_faceThrough, mem_faceThrough]
    constructor
    · intro h k hk; have := h k hk; simp only [refl, zero5] at this
      cases hr : r8 k <;> cases hzk : z k <;> simp_all
    · intro h k hk; simp [refl, h k hk, zero5]
  have hFeq := faceThrough_zero_eq_of_mem h0F
  rw [hFeq] at hUeq
  have hdisj' : Disjoint (faceThrough zero5 IF) (C4.image (refl r8)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [← hFeq, ← faceThrough_image_refl, ← hF4eq, mem_image_refl] at hx1
    exact Finset.disjoint_left.mp hdisj ((mem_image_refl ..).mp hx2) hx1
  have hC4u' : IsUnate (refl r8 rC4) (C4.image (refl r8)) := by
    rw [isUnate_iff_isDown_refl]
    have : (C4.image (refl r8)).image (refl (refl r8 rC4)) = C4.image (refl rC4) := by
      ext z; simp only [mem_image_refl]; convert Iff.rfl using 2; funext i; simp only [refl]
      cases r8 i <;> cases rC4 i <;> cases z i <;> rfl
    rw [this]; exact (isUnate_iff_isDown_refl rC4 C4).mp hC4u
  have hC4c' : (C4.image (refl r8)).card = 4 := by rw [card_image_refl]; exact hC4c
  obtain ⟨J, D, hJne, hJdisj, hDne, hDsub, _, hcard, hCeq⟩ :=
    face_child_factorization hd hdisj' hUeq (card_pos.mp (by omega)) hC4u'
  have hDle4 : D.card ≤ 4 := (card_le_card hDsub).trans (by rw [card_faceThrough, hIF]; norm_num)
  have hJ1 : J.card = 1 := by
    have hge1 : 1 ≤ J.card := card_pos.mpr hJne
    by_contra hne; have hge2 : 2 ≤ J.card := by omega
    have hpow : 3 ≤ 2 ^ J.card - 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge2; omega
    rw [hC4c'] at hcard
    have h1 : 2 ^ J.card - 1 ∣ 4 := ⟨D.card, hcard⟩
    have hlt5 : 2 ^ J.card - 1 ≤ 4 := by
      have : 1 ≤ D.card := card_pos.mpr hDne; nlinarith
    have hval : 2 ^ J.card - 1 = 3 ∨ 2 ^ J.card - 1 = 4 := by omega
    rcases hval with hv | hv
    · rw [hv] at h1; omega
    · have : 2 ^ J.card = 5 := by omega
      have hodd : 2 ^ J.card % 2 = 1 := by omega
      have hne0 : J.card ≠ 0 := by omega
      have h2dvd : 2 ∣ 2 ^ J.card := dvd_pow_self 2 hne0
      omega
  have hD4 : D.card = 4 := by rw [hC4c', hJ1] at hcard; omega
  have hDeq : D = faceThrough zero5 IF :=
    Finset.eq_of_subset_of_card_le hDsub (by rw [hD4, card_faceThrough, hIF]; norm_num)
  obtain ⟨j, rfl⟩ := card_eq_one.mp hJ1
  have hjI : j ∉ IF := fun h => Finset.disjoint_left.mp hJdisj h (mem_singleton_self j)
  refine ⟨insert j IF, by rw [card_insert_of_notMem hjI, hIF], ?_⟩
  have hUface : U = faceThrough zero5 (insert j IF) := by
    rw [hUeq, hCeq, hDeq]; ext z
    simp only [mem_union, mem_faceThrough, mem_filter, mem_univ, true_and, mem_singleton,
      exists_eq_left, zero5]
    constructor
    · rintro (hz | ⟨hzj, hout, _⟩) k hk
      · simp only [mem_insert, not_or] at hk; exact hz k hk.2
      · simp only [mem_insert, not_or] at hk; exact hout k hk.2 hk.1
    · intro hz; cases hzj : z j
      · left; intro k hk; by_cases hkj : k = j
        · subst hkj; exact hzj
        · exact hz k (by simp [hkj, hk])
      · right; exact ⟨rfl, fun k hk hkj => hz k (by simp [hkj, hk]), fun k hk => by simp [hk]⟩
  ext z
  have hz : z ∈ F8 ↔ refl r8 z ∈ U := by simp only [U, mem_image_refl, refl_refl]
  rw [hz, hUface, mem_faceThrough, mem_faceThrough]
  constructor
  · intro h k hk; have := h k hk; simp only [refl, zero5] at this
    cases hr : r8 k <;> cases hzk : z k <;> simp_all
  · intro h k hk; simp [refl, h k hk, zero5]

set_option maxHeartbeats 800000 in
lemma branch_15_counts {B C13 E2 F8 C5 : Finset Q5} {rB r13 r2 r8 r5 : Q5} {I : Finset (Fin 5)}
    (hBu : IsUnate rB B) (hBc : B.card = 15)
    (h132_d : Disjoint C13 E2) (hBeq : B = C13 ∪ E2)
    (h13u : IsUnate r13 C13) (h13c : C13.card = 13)
    (h85_d : Disjoint F8 C5) (h13eq : C13 = F8 ∪ C5)
    (hI : I.card = 3) (hF8eq : F8 = faceThrough r8 I)
    (h5u : IsUnate r5 C5) (h5c : C5.card = 5)
    (h2u : IsUnate r2 E2) (h2c : E2.card = 2) :
    ValidBCounts (minCount B) := by
  let U := B.image (refl rB)
  let C13' := C13.image (refl rB)
  let E2' := E2.image (refl rB)
  let F8' := F8.image (refl rB)
  let C5' := C5.image (refl rB)
  let r13' := refl rB r13
  let r5' := refl rB r5
  let r2' := refl rB r2
  let r8' := refl rB r8
  have hd : IsDown U := (isUnate_iff_isDown_refl rB B).mp hBu
  have hUc : U.card = 15 := by rw [card_image_refl]; exact hBc
  have hUeq : U = C13' ∪ E2' := by simp only [U, C13', E2', hBeq, image_union]
  have h13'eq : C13' = F8' ∪ C5' := by simp only [C13', F8', C5', h13eq, image_union]
  have hF8'eq : F8' = faceThrough r8' I := by simp only [F8', r8', hF8eq, faceThrough_image_refl]
  have h132'd : Disjoint C13' E2' := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp h132_d ((mem_image_refl ..).mp h1) ((mem_image_refl ..).mp h2)
  have h85'd : Disjoint F8' C5' := Finset.disjoint_left.mpr fun x h1 h2 =>
    Finset.disjoint_left.mp h85_d ((mem_image_refl ..).mp h1) ((mem_image_refl ..).mp h2)
  have h13'c : C13'.card = 13 := by rw [card_image_refl]; exact h13c
  have h5'c : C5'.card = 5 := by rw [card_image_refl]; exact h5c
  have h2'c : E2'.card = 2 := by rw [card_image_refl]; exact h2c
  have hrefl_unate : ∀ (r : Q5) (S : Finset Q5), IsUnate r S → IsUnate (refl rB r) (S.image (refl rB)) := by
    intro r S hu; rw [isUnate_iff_isDown_refl]
    have : (S.image (refl rB)).image (refl (refl rB r)) = S.image (refl r) := by
      ext z; simp only [mem_image_refl]; convert Iff.rfl using 2; funext i; simp only [refl]
      cases rB i <;> cases r i <;> cases z i <;> rfl
    rw [this]; exact (isUnate_iff_isDown_refl r S).mp hu
  have h13'u : IsUnate r13' C13' := hrefl_unate r13 C13 h13u
  have h5'u : IsUnate r5' C5' := hrefl_unate r5 C5 h5u
  have h2'u : IsUnate r2' E2' := hrefl_unate r2 E2 h2u
  have hm_eq : minCount B = minCount U := funext fun i => (minCount_image_refl rB B i).symm
  rw [hm_eq]
  -- No weight >= 4 point in U (else down-hull has size >= 16 > 15)
  have hno_wt4 : ∀ w ∈ U, wt w ≤ 3 := fun w hw => by
    by_contra hgt; push Not at hgt
    have hle := card_le_card (faceThrough_zero_subset_of_isDown_mem hd hw)
    rw [card_faceThrough] at hle
    change 2 ^ wt w ≤ U.card at hle
    have : 16 ≤ 2 ^ wt w := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ wt w := Nat.pow_le_pow_right (by decide) hgt
    exact absurd (hle.trans hUc.le) (by omega)
  -- F8' ⊆ U has size 8 > 7, so 0 ∈ F8', hence F8' = faceThrough zero5 I
  have hF8'sub : F8' ⊆ U := hUeq ▸ h13'eq ▸ (subset_union_left.trans subset_union_left)
  have h0F8 : zero5 ∈ faceThrough r8' I :=
    faceThrough_contains_zero_of_isDown hd (hF8'eq ▸ hF8'sub) (by rw [hUc, hI]; norm_num)
  have hF8'z : F8' = faceThrough zero5 I := hF8'eq.trans (faceThrough_zero_eq_of_mem h0F8)
  -- r13' ∈ F8' (apply faceThrough_contains_zero_of_isDown to C13'.image (refl r13'))
  have hr13_F8 : r13' ∈ F8' := by
    have h0 := faceThrough_contains_zero_of_isDown
      ((isUnate_iff_isDown_refl r13' C13').mp h13'u)
      (by rw [← faceThrough_image_refl, ← hF8'z]
          exact image_subset_image (h13'eq ▸ subset_union_left))
      (by rw [card_image_refl, h13'c, hI]; norm_num)
    rw [← faceThrough_image_refl, ← hF8'z, mem_image_refl, refl_zero] at h0
    exact h0
  -- Factor C13'.image (refl r13') = faceThrough zero5 I ∪ C5'.image (refl r13')
  have hF8_fix : F8'.image (refl r13') = faceThrough zero5 I := by
    rw [hF8'z, faceThrough_image_refl]
    exact faceThrough_zero_eq_of_mem ((mem_faceThrough ..).mpr fun k hk => by
      have := (mem_faceThrough ..).mp (hF8'z ▸ hr13_F8) k hk; simp [refl, this, zero5])
  have hC13_fac : C13'.image (refl r13') = faceThrough zero5 I ∪ C5'.image (refl r13') := by
    rw [h13'eq, image_union, hF8_fix]
  have hdisj_fac : Disjoint (faceThrough zero5 I) (C5'.image (refl r13')) := by
    rw [← hF8_fix]; exact Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp h85'd ((mem_image_refl ..).mp h1) ((mem_image_refl ..).mp h2)
  have h5_r13_u : IsUnate (refl r13' r5') (C5'.image (refl r13')) := by
    rw [isUnate_iff_isDown_refl]
    have : (C5'.image (refl r13')).image (refl (refl r13' r5')) = C5'.image (refl r5') := by
      ext z; simp only [mem_image_refl]; convert Iff.rfl using 2; funext i; simp only [refl]
      cases r13' i <;> cases r5' i <;> cases z i <;> rfl
    rw [this]; exact (isUnate_iff_isDown_refl r5' C5').mp h5'u
  obtain ⟨J, D0, hJne, hJdisj, hD0ne, hD0sub, hD0down, hcard5, hC5fac_eq⟩ :=
    face_child_factorization ((isUnate_iff_isDown_refl r13' C13').mp h13'u)
      hdisj_fac hC13_fac (card_pos.mp (by rw [card_image_refl]; omega)) h5_r13_u
  have hJ1 : J.card = 1 := by
    have hge1 : 1 ≤ J.card := card_pos.mpr hJne
    have hD1 : 1 ≤ D0.card := card_pos.mpr hD0ne
    rw [card_image_refl, h5'c] at hcard5
    by_contra hne; have hge2 : 2 ≤ J.card := by omega
    have hle5 : 2 ^ J.card - 1 ≤ 5 := by nlinarith
    have hge3 : 3 ≤ 2 ^ J.card - 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge2; omega
    have hlt3 : J.card < 3 := by
      by_contra hge3; push Not at hge3
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge3
      norm_num at this; omega
    have hJ2 : J.card = 2 := by omega
    rw [hJ2] at hcard5; norm_num at hcard5; omega
  have hD0_5 : D0.card = 5 := by rw [card_image_refl, h5'c, hJ1] at hcard5; omega
  obtain ⟨j, rfl⟩ := card_eq_one.mp hJ1
  have hjI : j ∉ I := fun h => Finset.disjoint_left.mp hJdisj h (mem_singleton_self j)
  have hrem1 : ((univ \ I).erase j).card = 1 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hjI⟩),
        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hI]
  obtain ⟨k, hk_eq⟩ := card_eq_one.mp hrem1
  have hkm : k ∈ (univ \ I).erase j := by rw [hk_eq]; simp
  have hkj : k ≠ j := ne_of_mem_erase hkm
  have hkI : k ∉ I := (mem_sdiff.mp (mem_of_mem_erase hkm)).2
  have honly : ∀ l : Fin 5, l ∉ I → l = j ∨ l = k := fun l hl => by
    by_cases hlj : l = j
    · exact Or.inl hlj
    · right; have : l ∈ (univ \ I).erase j := mem_erase.mpr ⟨hlj, mem_sdiff.mpr ⟨mem_univ _, hl⟩⟩
      rwa [hk_eq, mem_singleton] at this
  -- Complement of D0 in Q_I is an up-set of size 3 => {topI, flip topI a, flip topI b1}
  let topI : Q5 := fun l => decide (l ∈ I)
  let compD0 := faceThrough zero5 I \ D0
  have hcomp_c : compD0.card = 3 := by rw [card_sdiff_of_subset hD0sub, card_faceThrough, hI, hD0_5]; norm_num
  have hcomp_down : IsDown (compD0.image (refl topI)) := by
    intro x hx l hxl; rw [mem_image_refl] at hx ⊢; rw [refl_flip]
    obtain ⟨hxF, hxND⟩ := mem_sdiff.mp hx
    have hlI : l ∈ I := by
      by_contra hn; have hxf := (mem_faceThrough ..).mp hxF l hn
      simp only [refl, topI, hn, decide_false, zero5] at hxf
      have : x l = false := by cases h : x l <;> simp [h] at hxf ⊢
      rw [this] at hxl; cases hxl
    have hxl_f : refl topI x l = false := by simp [refl, topI, hlI] at hxl ⊢; exact hxl
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_faceThrough]; intro m hm
      rw [flip_apply_ne _ (show m ≠ l from fun h => hm (h ▸ hlI))]; exact (mem_faceThrough ..).mp hxF m hm
    · intro hm; apply hxND
      simpa [flip_flip] using hD0down _ hm l (by simp [flip, hxl_f])
  obtain ⟨a, b1, hab, hcomp_eq⟩ := down_three_exact hcomp_down (by rw [card_image_refl]; exact hcomp_c)
  have hmemI : ∀ i : Fin 5, single5 i ∈ compD0.image (refl topI) → i ∈ I := fun i hi => by
    by_contra hn; rw [mem_image_refl] at hi
    have := (mem_faceThrough ..).mp (mem_sdiff.mp hi).1 i hn
    simp [refl, topI, hn, single5, zero5] at this
  have haI : a ∈ I := hmemI a (by rw [hcomp_eq]; simp)
  have hbI : b1 ∈ I := hmemI b1 (by rw [hcomp_eq]; simp)
  have hIrem1 : ((I.erase a).erase b1).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbI⟩), card_erase_of_mem haI, hI]
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp hIrem1
  have hcm : c ∈ (I.erase a).erase b1 := by rw [hc_eq]; simp
  have hcI : c ∈ I := mem_of_mem_erase (mem_of_mem_erase hcm)
  have hbc : b1 ≠ c := (ne_of_mem_erase hcm).symm
  have hac : a ≠ c := (ne_of_mem_erase (mem_of_mem_erase hcm)).symm
  have hIeq : I = {a, b1, c} := by
    ext l; by_cases h1 : l = a; · subst h1; simp [haI]
    by_cases h2 : l = b1; · subst h2; simp [hbI]
    constructor
    · intro hl; have : l ∈ (I.erase a).erase b1 := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hl⟩⟩
      rw [hc_eq, mem_singleton] at this; simp [this]
    · simp only [mem_insert, mem_singleton, h1, h2, false_or]; rintro rfl; exact hcI
  -- Exact membership of D0: z ∈ Q_I and NOT (z c = true ∧ (z a = true ∨ z b1 = true))
  have hD0_mem : ∀ z : Q5, z ∈ D0 ↔ z ∈ faceThrough zero5 I ∧
      (z c = false ∨ (z a = false ∧ z b1 = false)) := by
    intro z
    have hcomp_iff : z ∈ compD0 ↔ z = topI ∨ z = flip topI a ∨ z = flip topI b1 := by
      rw [show z ∈ compD0 ↔ refl topI z ∈ compD0.image (refl topI) by rw [mem_image_refl, refl_refl],
        hcomp_eq]; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        · left; simpa [refl_refl, refl_zero] using congrArg (refl topI) h
        · right; left; rw [← flip_zero] at h
          simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl topI) h
        · right; right; rw [← flip_zero] at h
          simpa [refl_refl, refl_flip, refl_zero] using congrArg (refl topI) h
      · rintro (rfl | rfl | rfl)
        · left; exact refl_self topI
        · right; left; rw [refl_flip, refl_self, flip_zero]
        · right; right; rw [refl_flip, refl_self, flip_zero]
    have hno_c : ∀ x : Q5, x ∈ faceThrough zero5 I →
        (x = topI ∨ x = flip topI a ∨ x = flip topI b1 ↔ x c = true ∧ (x a = true ∨ x b1 = true)) := by
      intro x hxF; constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨by simp [topI, hcI], Or.inl (by simp [topI, haI])⟩
        · exact ⟨by simp [flip, topI, hac.symm, hcI], Or.inr (by simp [flip, topI, hab.symm, hbI])⟩
        · exact ⟨by simp [flip, topI, hbc.symm, hcI], Or.inl (by simp [flip, topI, hab, haI])⟩
      · rintro ⟨hxc, hxa | hxb⟩
        · cases hxb' : x b1
          · right; right; funext l; by_cases hl : l ∈ I
            · rw [hIeq] at hl; simp only [mem_insert, mem_singleton] at hl
              rcases hl with rfl | rfl | rfl <;> simp [flip, topI, hxa, hxb', hxc, haI, hbI, hcI, hab, hbc.symm]
            · have hlb : l ≠ b1 := fun h => hl (h ▸ hbI)
              rw [flip_apply_ne _ hlb]; simp only [topI, decide_eq_false hl]; exact (mem_faceThrough ..).mp hxF l hl
          · left; funext l; by_cases hl : l ∈ I
            · rw [hIeq] at hl; simp only [mem_insert, mem_singleton] at hl
              rcases hl with rfl | rfl | rfl <;> simp [topI, hxa, hxb', hxc, haI, hbI, hcI]
            · simp [topI, hl]; exact (mem_faceThrough ..).mp hxF l hl
        · cases hxa' : x a
          · right; left; funext l; by_cases hl : l ∈ I
            · rw [hIeq] at hl; simp only [mem_insert, mem_singleton] at hl
              rcases hl with rfl | rfl | rfl <;> simp [flip, topI, hxa', hxb, hxc, haI, hbI, hcI, hab.symm, hac.symm]
            · have hla : l ≠ a := fun h => hl (h ▸ haI)
              rw [flip_apply_ne _ hla]; simp only [topI, decide_eq_false hl]; exact (mem_faceThrough ..).mp hxF l hl
          · left; funext l; by_cases hl : l ∈ I
            · rw [hIeq] at hl; simp only [mem_insert, mem_singleton] at hl
              rcases hl with rfl | rfl | rfl <;> simp [topI, hxa', hxb, hxc, haI, hbI, hcI]
            · simp [topI, hl]; exact (mem_faceThrough ..).mp hxF l hl
    constructor
    · intro hzD
      have hzF := hD0sub hzD
      have hzNC : z ∉ compD0 := fun h => (mem_sdiff.mp h).2 hzD
      rw [hcomp_iff, hno_c z hzF] at hzNC
      refine ⟨hzF, ?_⟩
      cases hzc : z c <;> cases hza : z a <;> cases hzb : z b1 <;> simp [hzc, hza, hzb] at hzNC ⊢
    · rintro ⟨hzF, hcond⟩
      by_contra hn
      have hc' : z ∈ compD0 := mem_sdiff.mpr ⟨hzF, hn⟩
      rw [hcomp_iff, hno_c z hzF] at hc'
      cases hzc : z c <;> cases hza : z a <;> cases hzb : z b1 <;> simp [hzc, hza, hzb] at hc' hcond
  -- Exact membership of C5': x ∈ C5' ↔ x j = !r13' j ∧ x k = false ∧ refl r13' (flip x j) ∈ D0!
  -- Wait: check `x ∈ C5'.image (refl r13')`!
  -- `y ∈ C5'.image (refl r13') ↔ y j = true ∧ y k = false ∧ projI y ∈ D0`!
  -- Rewrite `y = refl r13' x`: since `r13' ∈ F8' = faceThrough zero5 I`, `r13' j = false` and `r13' k = false`!
  have hr13_j : r13' j = false := (mem_faceThrough ..).mp (hF8'z ▸ hr13_F8) j hjI
  have hr13_k : r13' k = false := (mem_faceThrough ..).mp (hF8'z ▸ hr13_F8) k hkI
  have hC5'_mem : ∀ x : Q5, x ∈ C5' ↔ x j = true ∧ x k = false ∧
      refl r13' (flip x j) ∈ D0 := by
    intro x
    have hx : x ∈ C5' ↔ refl r13' x ∈ C5'.image (refl r13') := by
      have h := mem_image_refl r13' (refl r13' x) C5'; rw [refl_refl] at h; exact h.symm
    rw [hx, hC5fac_eq]; simp only [mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left]
    have hproj_eq : (fun i => if i ∈ I then refl r13' x i else false) = refl r13' (flip x j) ↔ x j = true ∧ x k = false := by
      constructor
      · intro he
        have h1 := congrFun he j; simp [hjI, refl, flip, hr13_j] at h1
        have h2 := congrFun he k; simp [hkI, refl, flip, hr13_k, hkj] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hxj, hxk⟩; funext i; by_cases hi : i ∈ I
        · simp only [if_pos hi, refl]; rw [flip_apply_ne x (show i ≠ j from fun h => hjI (h ▸ hi))]
        · rcases honly i hi with rfl | rfl
          · simp [hjI, refl, flip, hr13_j, hxj]
          · simp [hkI, refl, flip, hr13_k, hkj, hxk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hxj : x j = true := by simpa [refl, hr13_j] using h1
      have hxk : x k = false := by simpa [refl, hr13_k] using h2 k hkI hkj
      exact ⟨hxj, hxk, by rwa [← hproj_eq.mpr ⟨hxj, hxk⟩]⟩
    · rintro ⟨hxj, hxk, h3⟩
      refine ⟨by simp [refl, hr13_j, hxj], fun l hl hlj => ?_, ?_⟩
      · rcases honly l hl with rfl | rfl
        · exact absurd rfl hlj
        · simp [refl, hr13_k, hxk]
      · rwa [hproj_eq.mpr ⟨hxj, hxk⟩]
  -- Helper: no element of C5' has a, b1, c all true (else wt = 4 in U!)
  have hno_abcj : ∀ d0 ∈ D0, ¬ (refl r13' d0 a = true ∧ refl r13' d0 b1 = true ∧ refl r13' d0 c = true) := by
    intro d0 hd0 ⟨ha1, hb1, hc1⟩
    let x := flip (refl r13' d0) j
    have hd0F := (mem_faceThrough ..).mp (hD0sub hd0)
    have hxj : x j = true := by simp [x, flip, refl, hr13_j, hd0F j hjI, zero5]
    have hxk : x k = false := by simp [x, flip, refl, hr13_k, hd0F k hkI, hkj, zero5]
    have hxC5 : x ∈ C5' := (hC5'_mem x).mpr ⟨hxj, hxk, by simpa [x, flip_flip, refl_refl] using hd0⟩
    have hxU : x ∈ U := hUeq ▸ mem_union_left _ (h13'eq ▸ mem_union_right _ hxC5)
    have hw4 : 4 ≤ wt x := by
      have haj : a ≠ j := fun h => hjI (h ▸ haI)
      have hbj : b1 ≠ j := fun h => hjI (h ▸ hbI)
      have hcj : c ≠ j := fun h => hjI (h ▸ hcI)
      calc 4 = ({a, b1, c, j} : Finset (Fin 5)).card := by
            rw [card_insert_of_notMem (by simp [hab, hac, haj]),
                card_insert_of_notMem (by simp [hbc, hbj]),
                card_pair hcj]
        _ ≤ wt x := card_le_card fun l hl => by
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with hl | hl | hl | hl <;> rw [hl]
            · exact mem_filter.mpr ⟨mem_univ _, by show flip (refl r13' d0) j a = true; rw [flip_apply_ne _ haj]; exact ha1⟩
            · exact mem_filter.mpr ⟨mem_univ _, by show flip (refl r13' d0) j b1 = true; rw [flip_apply_ne _ hbj]; exact hb1⟩
            · exact mem_filter.mpr ⟨mem_univ _, by show flip (refl r13' d0) j c = true; rw [flip_apply_ne _ hcj]; exact hc1⟩
            · exact mem_filter.mpr ⟨mem_univ _, hxj⟩
    have := hno_wt4 x hxU; omega
  -- Helper: construct element of D0 from (va, vb, vc)
  let mkI : Bool → Bool → Bool → Q5 := fun va vb vc l =>
    if l = a then va else if l = b1 then vb else if l = c then vc else false
  have hmkI_D0 : ∀ va vb vc : Bool, (vc = false ∨ (va = false ∧ vb = false)) → mkI va vb vc ∈ D0 := by
    intro va vb vc hcond; rw [hD0_mem]
    refine ⟨(mem_faceThrough ..).mpr fun l hl => by
      have hla : l ≠ a := fun h => hl (h ▸ haI)
      have hlb : l ≠ b1 := fun h => hl (h ▸ hbI)
      have hlc : l ≠ c := fun h => hl (h ▸ hcI)
      simp [mkI, hla, hlb, hlc, zero5], ?_⟩
    simpa [mkI, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] using hcond
  have hr13_c : r13' c = false := by
    cases hrc : r13' c
    · rfl
    · exfalso
      have hd0 := hmkI_D0 (!r13' a) (!r13' b1) false (Or.inl rfl)
      exact hno_abcj _ hd0 ⟨by simp [refl, mkI], by simp [refl, mkI, hab.symm],
        by simp [refl, mkI, hac.symm, hbc.symm, hrc]⟩
  -- Since r13' c = false, check (r13' a, r13' b1)!
  -- (true, true) gives abc in refl r13' (single5 c) -> forbidden!
  have hnot_tt : ¬ (r13' a = true ∧ r13' b1 = true) := fun ⟨hra, hrb⟩ =>
    hno_abcj _ (hmkI_D0 false false true (Or.inr ⟨rfl, rfl⟩))
      ⟨by simp [refl, mkI, hra], by simp [refl, mkI, hab.symm, hrb],
       by simp [refl, mkI, hac.symm, hbc.symm, hr13_c]⟩
  -- Helper: compute countOne of a known 15-element set!
  have hdistinct5 : a ≠ b1 ∧ a ≠ c ∧ a ≠ j ∧ a ≠ k ∧ b1 ≠ c ∧ b1 ≠ j ∧ b1 ≠ k ∧ c ≠ j ∧ c ≠ k ∧ j ≠ k :=
    ⟨hab, hac, fun h => hjI (h ▸ haI), fun h => hkI (h ▸ haI),
     hbc, fun h => hjI (h ▸ hbI), fun h => hkI (h ▸ hbI),
     fun h => hjI (h ▸ hcI), fun h => hkI (h ▸ hcI), hkj.symm⟩
  -- Helper: exact membership of U when r13' a = true, r13' b1 = false (symmetric to false, true)!
  have hcase_tf : ∀ (p1 p2 : Fin 5),
      (p1 = a ∧ p2 = b1 ∨ p1 = b1 ∧ p2 = a) →
      r13' p1 = true → r13' p2 = false → ValidBCounts (minCount U) := by
    intro p1 p2 hp hrp1 hrp2
    have hI_p : I = {p1, p2, c} := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hIeq
      · rw [hIeq]; ext l; simp only [mem_insert, mem_singleton]; exact or_left_comm
    have hpd : p1 ≠ p2 ∧ p1 ≠ c ∧ p1 ≠ j ∧ p1 ≠ k ∧ p2 ≠ c ∧ p2 ≠ j ∧ p2 ≠ k ∧ c ≠ j ∧ c ≠ k ∧ j ≠ k := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdistinct5
      · refine ⟨hdistinct5.1.symm, hdistinct5.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.1,
          hdistinct5.2.1, hdistinct5.2.2.1, hdistinct5.2.2.2.1,
          hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.2⟩
    have hC5_exact : ∀ x : Q5, x ∈ C5' ↔ x k = false ∧ x j = true ∧
        (x c = false ∨ (x p1 = true ∧ x p2 = false)) := by
      intro x; rw [hC5'_mem, hD0_mem, mem_faceThrough]
      have hcond_d : (refl r13' (flip x j) c = false ∨
          (refl r13' (flip x j) a = false ∧ refl r13' (flip x j) b1 = false)) ↔
          (x c = false ∨ (x p1 = true ∧ x p2 = false)) := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [refl, flip, hpd.2.2.1, hpd.2.2.2.2.2.1, hpd.2.2.2.2.2.2.2.1, hr13_c, hrp1, hrp2] <;>
          tauto
      constructor
      · rintro ⟨hxj, hxk, hF, hcd⟩
        exact ⟨hxk, hxj, hcond_d.mp hcd⟩
      · rintro ⟨hxk, hxj, hcd⟩
        refine ⟨hxj, hxk, fun l hl => ?_, hcond_d.mpr hcd⟩
        rcases honly l hl with rfl | rfl
        · simp [refl, flip, hr13_j, hxj, zero5]
        · simp [refl, flip, hr13_k, hkj, hxk, zero5]
    -- Show pair5 c j ∈ U \ C13' (hence in E2'!)
    have hpcj_U : pair5 c j ∈ U := by
      have hmem : flip (triple5 p1 c j) c = pair5 c j ∨ True := Or.inr trivial
      have ht : triple5 p1 c j ∈ C5' := (hC5_exact _).mpr
        ⟨by simp [triple5, hpd.2.2.2.1.symm, hpd.2.2.2.2.2.2.2.2.1.symm, hkj],
         by simp [triple5], Or.inr ⟨by simp [triple5], by simp [triple5, hpd.1.symm, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1]⟩⟩
      refine isDown_le_mem hd (hUeq ▸ mem_union_left _ (h13'eq ▸ mem_union_right _ ht)) fun l hl => ?_
      by_cases h1 : l = c; · subst h1; simp [triple5] at hl
      by_cases h2 : l = j; · subst h2; simp [triple5] at hl
      simp [pair5, h1, h2]
    have hpcj_NC13 : pair5 c j ∉ C13' := by
      rw [h13'eq, mem_union, hF8'z, mem_faceThrough, hC5_exact]
      rintro (hF | ⟨_, _, hc0 | ⟨hp1t, _⟩⟩)
      · have := hF j hjI; simp [pair5, zero5] at this
      · simp [pair5] at hc0
      · simp [pair5, hpd.2.1, hpd.2.2.1] at hp1t
    have hpcj_E2 : pair5 c j ∈ E2' := by
      have := hpcj_U; rw [hUeq, mem_union] at this; exact this.resolve_left hpcj_NC13
    -- E2' = {pair5 c j, w} with ham1 (pair5 c j) w and w ∉ C13'!
    obtain ⟨w, hE2eq, hhm⟩ : ∃ w : Q5, E2' = {pair5 c j, w} ∧ ham1 (pair5 c j) w := by
      obtain ⟨u, i, hu⟩ := unate_two_edge h2'u h2'c
      have hm : pair5 c j ∈ ({u, flip u i} : Finset Q5) := hu ▸ hpcj_E2
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact ⟨flip u i, by rw [h, hu], (ham1_iff_exists_flip _ _).mpr ⟨i, by rw [h]⟩⟩
      · exact ⟨u, by rw [h, hu, pair_comm], (ham1_iff_exists_flip _ _).mpr ⟨i, by rw [h, flip_flip]⟩⟩
    obtain ⟨dir, rfl⟩ := (ham1_iff_exists_flip _ _).mp hhm
    have hfl_NC13 : flip (pair5 c j) dir ∉ C13' := fun h =>
      Finset.disjoint_left.mp h132'd h (by rw [hE2eq]; simp)
    have hfl_U : flip (pair5 c j) dir ∈ U := hUeq ▸ mem_union_right _ (by rw [hE2eq]; simp)
    have honly5 : ∀ l : Fin 5, l = p1 ∨ l = p2 ∨ l = c ∨ l = j ∨ l = k := fun l => by
      by_cases hl : l ∈ I
      · rw [hI_p, mem_insert, mem_insert, mem_singleton] at hl
        rcases hl with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases honly l hl with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hdir_p2 : dir = p2 := by
      rcases honly5 dir with hd_eq | hd_eq | hd_eq | hd_eq | hd_eq <;> rw [hd_eq] at hfl_NC13 hfl_U ⊢
      · exfalso; apply hfl_NC13; rw [h13'eq, mem_union, hC5_exact]; right
        exact ⟨by simp [flip, pair5, hpd.2.2.2.1.symm, hpd.2.2.2.2.2.2.2.2.1.symm, hkj],
          by simp [flip, pair5, hpd.2.2.1.symm],
          Or.inr ⟨by simp [flip, pair5, hpd.2.1, hpd.2.2.1], by simp [flip, pair5, hpd.1.symm, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1]⟩⟩
      · exfalso; apply hfl_NC13; rw [h13'eq, mem_union, hC5_exact]; right
        exact ⟨by rw [flip_apply_ne _ hpd.2.2.2.2.2.2.2.2.1.symm]; simp [pair5, hpd.2.2.2.2.2.2.2.2.1.symm, hkj],
          by rw [flip_apply_ne _ hpd.2.2.2.2.2.2.2.1.symm]; simp [pair5],
          Or.inl (by rw [flip_apply_self]; simp [pair5])⟩
      · exfalso; apply hfl_NC13; rw [h13'eq, mem_union, hF8'z, mem_faceThrough]; left
        intro l hl; rcases honly l hl with hlj | hlk
        · rw [hlj, flip_apply_self]; simp [pair5, hpd.2.2.2.2.2.2.2.1.symm, zero5]
        · rw [hlk, flip_apply_ne _ hkj]; simp [pair5, hkj, hpd.2.2.2.2.2.2.2.2.1.symm, zero5]
      · exfalso
        have hsk : single5 k ∈ U := isDown_single_mem hd hfl_U (by rw [flip_apply_self]; simp [pair5, hpd.2.2.2.2.2.2.2.2.1.symm, hkj])
        have hsk_NC13 : single5 k ∉ C13' := by
          rw [h13'eq, mem_union, hF8'z, mem_faceThrough, hC5_exact]
          rintro (hF | ⟨hkf, _, _⟩)
          · have := hF k hkI; simp [single5, zero5] at this
          · simp [single5] at hkf
        have hsk_E2 : single5 k ∈ E2' := (mem_union.mp (hUeq ▸ hsk)).resolve_left hsk_NC13
        rw [hE2eq, mem_insert, mem_singleton] at hsk_E2
        rcases hsk_E2 with h1 | h2
        · have := congrArg wt h1; rw [wt_single, wt_pair hpd.2.2.2.2.2.2.2.1] at this; omega
        · have := congrArg wt h2; rw [hd_eq] at this; rw [wt_single, wt_flip_false (by simp [pair5, hpd.2.2.2.2.2.2.2.2.1.symm, hkj]),
            wt_pair hpd.2.2.2.2.2.2.2.1] at this; omega
    rw [hdir_p2] at hE2eq
    -- Hence U = faceThrough zero5 {p1, p2, c, j} \ {flip (triple5 p1 p2 c) j}, counts (0,7,7,7,7)!
    let Q4 := faceThrough zero5 (insert j I)
    let miss : Q5 := fun l => decide (l ∈ insert j I)
    have hU_exact : U = Q4.erase miss := by
      have hsub : U ⊆ Q4.erase miss := by
        intro x hx; refine mem_erase.mpr ⟨fun h => ?_, ?_⟩
        · have hsub16 := faceThrough_zero_subset_of_isDown_mem hd (h ▸ hx)
          have hle := card_le_card hsub16
          rw [card_faceThrough] at hle
          have hcard4 : (univ.filter fun l : Fin 5 => miss l = true).card = 4 := by
            have : (univ.filter fun l : Fin 5 => miss l = true) = insert j I := by
              ext l; simp [miss]
            rw [this, card_insert_of_notMem hjI, hI]
          rw [hcard4, hUc] at hle; norm_num at hle
        · rw [mem_faceThrough]; intro l hl
          have hlk : l = k := by
            rcases honly l (fun h => hl (mem_insert_of_mem h)) with hlj | hlk
            · rw [hlj] at hl; exact absurd (mem_insert_self j I) hl
            · exact hlk
          rw [hlk]
          rw [hUeq, h13'eq, hF8'z, hE2eq] at hx
          simp only [mem_union, mem_faceThrough, hC5_exact, mem_insert, mem_singleton] at hx
          rcases hx with (hF | ⟨hkf, _, _⟩) | (rfl | rfl)
          · exact hF k hkI
          · exact hkf
          · simp [pair5, hpd.2.2.2.2.2.2.2.2.1.symm, hkj, zero5]
          · rw [flip_apply_ne _ hpd.2.2.2.2.2.2.1.symm]; simp [pair5, hpd.2.2.2.2.2.2.2.2.1.symm, hkj, zero5]
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_erase_of_mem ((mem_faceThrough ..).mpr fun l hl => by
            simp only [mem_insert, not_or] at hl; simp [miss, hl.1, hl.2, zero5]),
          card_faceThrough, card_insert_of_notMem hjI, hI, hUc]; norm_num
    have hmc_k : minCount U k = 0 := by
      rw [minCount_eq_countOne_of_isDown hd, hU_exact]; unfold countOne
      rw [card_eq_zero, filter_eq_empty_iff]; intro x hx
      have := (mem_faceThrough ..).mp (mem_of_mem_erase hx) k (by simp [hkI, hkj])
      simp [this, zero5]
    have hmc_in : ∀ l ∈ insert j I, minCount U l = 7 := by
      intro l hl; rw [minCount_eq_countOne_of_isDown hd, hU_exact]; unfold countOne
      have hmiss_t : miss l = true := by simp only [miss, decide_eq_true_eq]; exact hl
      have hmiss_m : miss ∈ Q4 := (mem_faceThrough ..).mpr fun m hm => by
        simp only [mem_insert, not_or] at hm; simp [miss, hm.1, hm.2, zero5]
      have hsub_f : (Q4.erase miss).filter (fun x => x l = true) = (Q4.filter fun x => x l = true).erase miss := by
        ext x; simp only [mem_filter, mem_erase]; tauto
      rw [hsub_f, card_erase_of_mem (mem_filter.mpr ⟨hmiss_m, hmiss_t⟩)]
      change countOne Q4 l - 1 = 7
      rw [countOne_faceThrough_zero_mem hl, card_insert_of_notMem hjI, hI]; norm_num
    exact ⟨k, p1, p2, c, j, hpd.2.2.2.1.symm, hpd.2.2.2.2.2.2.1.symm, hpd.2.2.2.2.2.2.2.2.1.symm, hkj,
      hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, hpd.2.2.2.2.2.2.2.1,
      Or.inl ⟨hmc_k, hmc_in p1 (by simp [hI_p]), hmc_in p2 (by simp [hI_p]),
        hmc_in c (by simp [hI_p]), hmc_in j (by simp)⟩⟩
  cases hra : r13' a <;> cases hrb : r13' b1
  · -- Case (false, false): C13' is down-closed, counts (0, 5, 6, 6, 5) on (k, j, a, b1, c)!
    have hC5_exact : ∀ x : Q5, x ∈ C5' ↔ x k = false ∧ x j = true ∧
        (x c = false ∨ (x a = false ∧ x b1 = false)) := by
      intro x; rw [hC5'_mem, hD0_mem, mem_faceThrough]
      have hcond : (refl r13' (flip x j) c = false ∨
          (refl r13' (flip x j) a = false ∧ refl r13' (flip x j) b1 = false)) ↔
          (x c = false ∨ (x a = false ∧ x b1 = false)) := by
        simp [refl, flip, hdistinct5.2.2.1, hdistinct5.2.2.2.2.2.1,
          hdistinct5.2.2.2.2.2.2.2.1, hr13_c, hra, hrb]
      constructor
      · rintro ⟨hxj, hxk, _, hcd⟩; exact ⟨hxk, hxj, hcond.mp hcd⟩
      · rintro ⟨hxk, hxj, hcd⟩
        refine ⟨hxj, hxk, fun l hl => ?_, hcond.mpr hcd⟩
        rcases honly l hl with rfl | rfl
        · simp [refl, flip, hr13_j, hxj, zero5]
        · simp [refl, flip, hr13_k, hkj, hxk, zero5]
    -- Show E2' contains single5 k!
    have honly5 : ∀ l : Fin 5, l = a ∨ l = b1 ∨ l = c ∨ l = j ∨ l = k := fun l => by
      by_cases hl : l ∈ I
      · rw [hIeq, mem_insert, mem_insert, mem_singleton] at hl
        rcases hl with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases honly l hl with h|h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hsk_E2 : single5 k ∈ E2' := by
      by_contra hn
      have hk0 : ∀ x ∈ U, x k = false := fun x hx => by
        cases hxk : x k; · rfl
        exfalso; have hskU := isDown_single_mem hd hx hxk
        have hskNC : single5 k ∉ C13' := by
          rw [h13'eq, mem_union, hF8'z, mem_faceThrough, hC5_exact]
          rintro (hF | ⟨hkf, _, _⟩); exact absurd (hF k hkI) (by simp [single5, zero5]); simp [single5] at hkf
        exact hn ((mem_union.mp (hUeq ▸ hskU)).resolve_left hskNC)
      obtain ⟨u, dir, hE2eq⟩ := unate_two_edge h2'u h2'c
      have hrem : ∀ z ∈ E2', z = flip (pair5 a c) j ∨ z = flip (pair5 b1 c) j := by
        intro z hz; have hzU := hUeq ▸ mem_union_right _ hz
        have hzNC : z ∉ C13' := fun h => Finset.disjoint_left.mp h132'd h hz
        rw [h13'eq, mem_union, hF8'z, mem_faceThrough, hC5_exact] at hzNC; push Not at hzNC
        have hzk := hk0 z hzU
        have hzj : z j = true := by
          cases h : z j
          · exfalso; obtain ⟨l, hl, hzl⟩ := hzNC.1
            rcases honly l hl with rfl | rfl
            · exact hzl (by simp [h, zero5])
            · exact hzl (by simp [hzk, zero5])
          · rfl
        have hzc : z c = true := by
          cases h : z c
          · exact absurd h (hzNC.2 hzk hzj).1
          · rfl
        have hab_or : z a = true ∨ z b1 = true := by
          by_contra hnb; push Not at hnb
          exact (hzNC.2 hzk hzj).2 (Bool.eq_false_iff.mpr hnb.1) (Bool.eq_false_iff.mpr hnb.2)
        have hnot_both : ¬ (z a = true ∧ z b1 = true) := fun ⟨hza, hzb⟩ => by
          have hw4 : 4 ≤ wt z := by
            calc 4 = ({a, b1, c, j} : Finset (Fin 5)).card := by
                  rw [card_insert_of_notMem (by simp [hab, hac, hdistinct5.2.2.1]),
                      card_insert_of_notMem (by simp [hbc, hdistinct5.2.2.2.2.2.1]),
                      card_pair hdistinct5.2.2.2.2.2.2.2.1]
              _ ≤ wt z := card_le_card fun l hl => by
                  simp only [mem_insert, mem_singleton] at hl
                  rcases hl with rfl | rfl | rfl | rfl <;> simp [hza, hzb, hzc, hzj]
          have := hno_wt4 z hzU; omega
        rcases hab_or with hza | hzb
        · left; have hzbf : z b1 = false := by
            cases h : z b1
            · rfl
            · exact absurd ⟨hza, h⟩ hnot_both
          have hd := hdistinct5
          funext l; rcases honly5 l with hl | hl | hl | hl | hl <;> rw [hl]
          · rw [hza, flip_apply_ne _ hd.2.2.1]; simp [pair5]
          · rw [hzbf, flip_apply_ne _ hd.2.2.2.2.2.1]; simp [pair5, hd.1.symm, hd.2.2.2.2.1]
          · rw [hzc, flip_apply_ne _ hd.2.2.2.2.2.2.2.1]; simp [pair5]
          · rw [hzj, flip_apply_self]; simp [pair5, hd.2.2.1.symm, hd.2.2.2.2.2.2.2.1.symm]
          · rw [hzk, flip_apply_ne _ hkj]; simp [pair5, hd.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.1.symm]
        · right; have hzaf : z a = false := by
            cases h : z a
            · rfl
            · exact absurd ⟨h, hzb⟩ hnot_both
          have hd := hdistinct5
          funext l; rcases honly5 l with hl | hl | hl | hl | hl <;> rw [hl]
          · rw [hzaf, flip_apply_ne _ hd.2.2.1]; simp [pair5, hd.1, hd.2.1]
          · rw [hzb, flip_apply_ne _ hd.2.2.2.2.2.1]; simp [pair5]
          · rw [hzc, flip_apply_ne _ hd.2.2.2.2.2.2.2.1]; simp [pair5]
          · rw [hzj, flip_apply_self]; simp [pair5, hd.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.1.symm]
          · rw [hzk, flip_apply_ne _ hkj]; simp [pair5, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.1.symm]
      have h1 := hrem u (by rw [hE2eq]; simp)
      have h2 := hrem (flip u dir) (by rw [hE2eq]; simp)
      have hhm := (ham1_iff_exists_flip u (flip u dir)).mpr ⟨dir, rfl⟩
      have hne_u : u ≠ flip u dir := fun h => by
        have := congrFun h dir; simp [flip] at this
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne_u (h1.trans h2.symm)
      · have hhm : ham1 (flip (pair5 a c) j) (flip (pair5 b1 c) j) := by rwa [← h1, ← h2]
        have h2a : 2 ≤ (univ.filter fun l : Fin 5 => flip (pair5 a c) j l ≠ flip (pair5 b1 c) j l).card := by
          calc 2 = ({a, b1} : Finset (Fin 5)).card := (card_pair hab).symm
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl <;>
                  simp [flip, pair5, hdistinct5.1, hdistinct5.2.1, hdistinct5.2.2.1,
                    hdistinct5.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.1.symm]
        unfold ham1 at hhm; omega
      · have hhm : ham1 (flip (pair5 b1 c) j) (flip (pair5 a c) j) := by rwa [← h1, ← h2]
        have h2a : 2 ≤ (univ.filter fun l : Fin 5 => flip (pair5 b1 c) j l ≠ flip (pair5 a c) j l).card := by
          calc 2 = ({a, b1} : Finset (Fin 5)).card := (card_pair hab).symm
            _ ≤ _ := card_le_card fun l hl => by
                simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl <;>
                  simp [flip, pair5, hdistinct5.1, hdistinct5.2.1, hdistinct5.2.2.1,
                    hdistinct5.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.1.symm]
        unfold ham1 at hhm; omega
      · exact hne_u (h1.trans h2.symm)
    -- Therefore E2' = {single5 k, pair5 k dir} for some dir ≠ k!
    obtain ⟨dir, hE2eq, hdirk⟩ : ∃ dir : Fin 5, E2' = {single5 k, pair5 k dir} ∧ dir ≠ k := by
      obtain ⟨u, i, hu⟩ := unate_two_edge h2'u h2'c
      have hm : single5 k ∈ ({u, flip u i} : Finset Q5) := by rw [← hu]; exact hsk_E2
      simp only [mem_insert, mem_singleton] at hm
      have hne0 : ∀ w : Q5, w ∈ E2' → w ≠ zero5 := fun w hw h =>
        Finset.disjoint_left.mp h132'd (h ▸ (h13'eq ▸ mem_union_left _ (hF8'z ▸ self_mem_faceThrough zero5 I))) hw
      rcases hm with h_eq | h_eq
      · have hik : i ≠ k := fun h => hne0 (flip u i) (by rw [hu]; simp) (by rw [← h_eq, h, flip_single_self])
        exact ⟨i, by rw [hu, ← h_eq, flip_single_ne hik.symm], hik⟩
      · have hik : i ≠ k := fun h => hne0 u (by rw [hu]; simp) (by
          have h1 : flip (flip u i) i = flip (single5 k) i := congrArg (fun z => flip z i) h_eq.symm
          rw [flip_flip, h, flip_single_self] at h1; exact h1)
        refine ⟨i, ?_, hik⟩
        have hueq : u = pair5 k i := by
          have h1 := congrArg (fun z => flip z i) h_eq.symm
          rw [flip_flip, flip_single_ne hik.symm] at h1; exact h1
        rw [hu, ← h_eq, hueq, pair_comm]
    -- Compute countOne of U = F8' ∪ C5' ∪ {single5 k, pair5 k dir} on each axis!
    have hcount_split : ∀ l : Fin 5, countOne U l =
        countOne F8' l + countOne C5' l + countOne E2' l := by
      intro l; unfold countOne
      have hd_u : Disjoint (F8' ∪ C5') E2' := by have h := h132'd; rw [h13'eq] at h; exact h
      rw [hUeq, h13'eq, filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hd_u)]
      rw [filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter h85'd)]
    have hC5_eq : C5' = {single5 j, pair5 j a, pair5 j b1, flip (pair5 a b1) j, pair5 j c} := by
      ext x; rw [hC5_exact]; simp only [mem_insert, mem_singleton]
      have hd1 := hdistinct5
      constructor
      · rintro ⟨hxk, hxj, hcond⟩
        rcases hcond with hxc | ⟨hxa, hxb⟩
        · cases ha' : x a <;> cases hb' : x b1
          · left; funext m; rcases honly5 m with hm | hm | hm | hm | hm <;> rw [hm]
            · rw [ha']; simp [single5, hd1.2.2.1]
            · rw [hb']; simp [single5, hd1.2.2.2.2.2.1]
            · rw [hxc]; simp [single5, hd1.2.2.2.2.2.2.2.1]
            · rw [hxj]; simp [single5]
            · rw [hxk]; simp [single5, hkj]
          · right; right; left; funext m; rcases honly5 m with hm | hm | hm | hm | hm <;> rw [hm]
            · rw [ha']; simp [pair5, hd1.2.2.1, hd1.1]
            · rw [hb']; simp [pair5]
            · rw [hxc]; simp [pair5, hd1.2.2.2.2.2.2.2.1, hd1.2.2.2.2.1.symm]
            · rw [hxj]; simp [pair5]
            · rw [hxk]; simp [pair5, hkj, hd1.2.2.2.2.2.2.1.symm]
          · right; left; funext m; rcases honly5 m with hm | hm | hm | hm | hm <;> rw [hm]
            · rw [ha']; simp [pair5]
            · rw [hb']; simp [pair5, hd1.2.2.2.2.2.1, hd1.1.symm]
            · rw [hxc]; simp [pair5, hd1.2.2.2.2.2.2.2.1, hd1.2.1.symm]
            · rw [hxj]; simp [pair5]
            · rw [hxk]; simp [pair5, hkj, hd1.2.2.2.1.symm]
          · right; right; right; left; funext m; rcases honly5 m with hm | hm | hm | hm | hm <;> rw [hm]
            · rw [ha', flip_apply_ne _ hd1.2.2.1]; simp [pair5]
            · rw [hb', flip_apply_ne _ hd1.2.2.2.2.2.1]; simp [pair5]
            · rw [hxc, flip_apply_ne _ hd1.2.2.2.2.2.2.2.1]; simp [pair5, hd1.2.1.symm, hd1.2.2.2.2.1.symm]
            · rw [hxj, flip_apply_self]; simp [pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm]
            · rw [hxk, flip_apply_ne _ hkj]; simp [pair5, hd1.2.2.2.1.symm, hd1.2.2.2.2.2.2.1.symm]
        · cases hc' : x c
          · left; funext m; rcases honly5 m with hm | hm | hm | hm | hm <;> rw [hm]
            · rw [hxa]; simp [single5, hd1.2.2.1]
            · rw [hxb]; simp [single5, hd1.2.2.2.2.2.1]
            · rw [hc']; simp [single5, hd1.2.2.2.2.2.2.2.1]
            · rw [hxj]; simp [single5]
            · rw [hxk]; simp [single5, hkj]
          · right; right; right; right; funext m; rcases honly5 m with hm | hm | hm | hm | hm <;> rw [hm]
            · rw [hxa]; simp [pair5, hd1.2.2.1, hd1.2.1]
            · rw [hxb]; simp [pair5, hd1.2.2.2.2.2.1, hd1.2.2.2.2.1]
            · rw [hc']; simp [pair5]
            · rw [hxj]; simp [pair5]
            · rw [hxk]; simp [pair5, hkj, hd1.2.2.2.2.2.2.2.2.1.symm]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨by simp [single5, hkj], by simp [single5], Or.inl (by simp [single5, hd1.2.2.2.2.2.2.2.1])⟩
        · exact ⟨by simp [pair5, hkj, hd1.2.2.2.1.symm], by simp [pair5], Or.inl (by simp [pair5, hd1.2.2.2.2.2.2.2.1, hd1.2.1.symm])⟩
        · exact ⟨by simp [pair5, hkj, hd1.2.2.2.2.2.2.1.symm], by simp [pair5], Or.inl (by simp [pair5, hd1.2.2.2.2.2.2.2.1, hd1.2.2.2.2.1.symm])⟩
        · exact ⟨by simp [flip, pair5, hkj, hd1.2.2.2.1.symm, hd1.2.2.2.2.2.2.1.symm],
            by simp [flip, pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm],
            Or.inl (by rw [flip_apply_ne _ hd1.2.2.2.2.2.2.2.1]; simp [pair5, hd1.2.1.symm, hd1.2.2.2.2.1.symm])⟩
        · exact ⟨by simp [pair5, hkj, hd1.2.2.2.2.2.2.2.2.1.symm], by simp [pair5],
            Or.inr ⟨by simp [pair5, hd1.2.2.1, hd1.2.1], by simp [pair5, hd1.2.2.2.2.2.1, hd1.2.2.2.2.1]⟩⟩
    have hC5_cnt : ∀ l : Fin 5, countOne C5' l =
        if l = k then 0 else if l = j then 5 else if l = c then 1 else 2 := by
      intro l; rw [hC5_eq]; unfold countOne
      have hd1 := hdistinct5
      have hn12 : single5 j ≠ pair5 j a := fun h => by have := congrArg wt h; rw [wt_single, wt_pair hd1.2.2.1.symm] at this; omega
      have hn13 : single5 j ≠ pair5 j b1 := fun h => by have := congrArg wt h; rw [wt_single, wt_pair hd1.2.2.2.2.2.1.symm] at this; omega
      have hn14 : single5 j ≠ flip (pair5 a b1) j := fun h => by
        have := congrArg wt h; rw [wt_single, wt_flip_false (by simp [pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm]), wt_pair hd1.1] at this; omega
      have hn15 : single5 j ≠ pair5 j c := fun h => by have := congrArg wt h; rw [wt_single, wt_pair hd1.2.2.2.2.2.2.2.1.symm] at this; omega
      have hn23 : pair5 j a ≠ pair5 j b1 := fun h => by have := congrFun h a; simp [pair5, hd1.2.2.1, hd1.1] at this
      have hn24 : pair5 j a ≠ flip (pair5 a b1) j := fun h => by
        have := congrArg wt h; rw [wt_pair hd1.2.2.1.symm, wt_flip_false (by simp [pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm]), wt_pair hd1.1] at this; omega
      have hn25 : pair5 j a ≠ pair5 j c := fun h => by have := congrFun h a; simp [pair5, hd1.2.2.1, hd1.2.1] at this
      have hn34 : pair5 j b1 ≠ flip (pair5 a b1) j := fun h => by
        have := congrArg wt h; rw [wt_pair hd1.2.2.2.2.2.1.symm, wt_flip_false (by simp [pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm]), wt_pair hd1.1] at this; omega
      have hn35 : pair5 j b1 ≠ pair5 j c := fun h => by have := congrFun h b1; simp [pair5, hd1.2.2.2.2.2.1, hd1.2.2.2.2.1] at this
      have hn45 : flip (pair5 a b1) j ≠ pair5 j c := fun h => by
        have := congrArg wt h; rw [wt_flip_false (by simp [pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm]), wt_pair hd1.1, wt_pair hd1.2.2.2.2.2.2.2.1.symm] at this; omega
      have h1a : single5 j a = false := by simp [single5, hd1.2.2.1]
      have h1b : single5 j b1 = false := by simp [single5, hd1.2.2.2.2.2.1]
      have h1c : single5 j c = false := by simp [single5, hd1.2.2.2.2.2.2.2.1]
      have h1j : single5 j j = true := by simp [single5]
      have h1k : single5 j k = false := by simp [single5, hkj]
      have h2a : pair5 j a a = true := by simp [pair5]
      have h2b : pair5 j a b1 = false := by simp [pair5, hd1.2.2.2.2.2.1, hd1.1.symm]
      have h2c : pair5 j a c = false := by simp [pair5, hd1.2.2.2.2.2.2.2.1, hd1.2.1.symm]
      have h2j : pair5 j a j = true := by simp [pair5]
      have h2k : pair5 j a k = false := by simp [pair5, hkj, hd1.2.2.2.1.symm]
      have h3a : pair5 j b1 a = false := by simp [pair5, hd1.2.2.1, hd1.1]
      have h3b : pair5 j b1 b1 = true := by simp [pair5]
      have h3c : pair5 j b1 c = false := by simp [pair5, hd1.2.2.2.2.2.2.2.1, hd1.2.2.2.2.1.symm]
      have h3j : pair5 j b1 j = true := by simp [pair5]
      have h3k : pair5 j b1 k = false := by simp [pair5, hkj, hd1.2.2.2.2.2.2.1.symm]
      have h4a : flip (pair5 a b1) j a = true := by rw [flip_apply_ne _ hd1.2.2.1]; simp [pair5]
      have h4b : flip (pair5 a b1) j b1 = true := by rw [flip_apply_ne _ hd1.2.2.2.2.2.1]; simp [pair5]
      have h4c : flip (pair5 a b1) j c = false := by rw [flip_apply_ne _ hd1.2.2.2.2.2.2.2.1]; simp [pair5, hd1.2.1.symm, hd1.2.2.2.2.1.symm]
      have h4j : flip (pair5 a b1) j j = true := by rw [flip_apply_self]; simp [pair5, hd1.2.2.1.symm, hd1.2.2.2.2.2.1.symm]
      have h4k : flip (pair5 a b1) j k = false := by rw [flip_apply_ne _ hkj]; simp [pair5, hd1.2.2.2.1.symm, hd1.2.2.2.2.2.2.1.symm]
      have h5a : pair5 j c a = false := by simp [pair5, hd1.2.2.1, hd1.2.1]
      have h5b : pair5 j c b1 = false := by simp [pair5, hd1.2.2.2.2.2.1, hd1.2.2.2.2.1]
      have h5c : pair5 j c c = true := by simp [pair5]
      have h5j : pair5 j c j = true := by simp [pair5]
      have h5k : pair5 j c k = false := by simp [pair5, hkj, hd1.2.2.2.2.2.2.2.2.1.symm]
      rcases honly5 l with hl | hl | hl | hl | hl <;> rw [hl]
      · rw [if_neg hd1.2.2.2.1, if_neg hd1.2.2.1, if_neg hd1.2.1,
          filter_insert, if_neg (by simp [h1a]), filter_insert, if_pos h2a,
          filter_insert, if_neg (by simp [h3a]), filter_insert, if_pos h4a,
          filter_singleton, if_neg (by simp [h5a]), card_insert_of_notMem (by simp [hn24]), card_insert_of_notMem (notMem_empty _), card_empty]
      · rw [if_neg hd1.2.2.2.2.2.2.1, if_neg hd1.2.2.2.2.2.1, if_neg hd1.2.2.2.2.1,
          filter_insert, if_neg (by simp [h1b]), filter_insert, if_neg (by simp [h2b]),
          filter_insert, if_pos h3b, filter_insert, if_pos h4b,
          filter_singleton, if_neg (by simp [h5b]), card_insert_of_notMem (by simp [hn34]), card_insert_of_notMem (notMem_empty _), card_empty]
      · rw [if_neg hd1.2.2.2.2.2.2.2.2.1, if_neg hd1.2.2.2.2.2.2.2.1, if_pos rfl,
          filter_insert, if_neg (by simp [h1c]), filter_insert, if_neg (by simp [h2c]),
          filter_insert, if_neg (by simp [h3c]), filter_insert, if_neg (by simp [h4c]),
          filter_singleton, if_pos h5c, card_singleton]
      · rw [if_neg hkj.symm, if_pos rfl,
          filter_insert, if_pos h1j, filter_insert, if_pos h2j,
          filter_insert, if_pos h3j, filter_insert, if_pos h4j,
          filter_singleton, if_pos h5j,
          card_insert_of_notMem (by simp [hn12, hn13, hn14, hn15]),
          card_insert_of_notMem (by simp [hn23, hn24, hn25]),
          card_insert_of_notMem (by simp [hn34, hn35]),
          card_pair hn45]
      · rw [if_pos rfl,
          filter_insert, if_neg (by simp [h1k]), filter_insert, if_neg (by simp [h2k]),
          filter_insert, if_neg (by simp [h3k]), filter_insert, if_neg (by simp [h4k]),
          filter_singleton, if_neg (by simp [h5k]), card_empty]
    have hE2_cnt : ∀ l : Fin 5, countOne E2' l =
        if l = k then 2 else if l = dir then 1 else 0 := by
      intro l; rw [hE2eq]; unfold countOne
      have hne : single5 k ≠ pair5 k dir := fun h => by
        have := congrArg wt h; rw [wt_single, wt_pair hdirk.symm] at this; omega
      by_cases h1 : l = k
      · subst h1; simp [filter_insert, filter_singleton, single5, pair5, hne]
      · by_cases h2 : l = dir
        · subst h2; simp [filter_insert, filter_singleton, single5, pair5, h1]
        · simp [filter_insert, filter_singleton, single5, pair5, h1, h2]
    have hmc : ∀ l : Fin 5, minCount U l =
        (if l = k then 0 else if l = j then 5 else if l = c then 5 else 6) +
        (if l = k then 2 else if l = dir then 1 else 0) := by
      intro l; rw [minCount_eq_countOne_of_isDown hd, hcount_split, hC5_cnt, hE2_cnt, hF8'z]
      by_cases hlI : l ∈ I
      · rw [countOne_faceThrough_zero_mem hlI, hI]
        rw [hIeq] at hlI; simp only [mem_insert, mem_singleton] at hlI
        rcases hlI with rfl | rfl | rfl <;>
          simp [hdistinct5.1, hdistinct5.2.1, hdistinct5.2.2.1, hdistinct5.2.2.2.1,
            hdistinct5.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.1,
            hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.1, hkj]
      · rw [countOne_faceThrough_zero_notMem hlI]
        rcases honly l hlI with rfl | rfl <;> simp [hkj]
    rcases honly5 dir with hd_eq | hd_eq | hd_eq | hd_eq | hd_eq <;> rw [hd_eq] at hmc hdirk
    · exact ⟨k, c, j, b1, a, hdistinct5.2.2.2.2.2.2.2.2.1.symm, hkj, hdistinct5.2.2.2.2.2.2.1.symm, hdistinct5.2.2.2.1.symm,
        hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.1.symm, hdistinct5.2.1.symm,
        hdistinct5.2.2.2.2.2.1.symm, hdistinct5.2.2.1.symm, hdistinct5.1.symm,
        Or.inr (Or.inl ⟨by simp [hmc], by simp [hmc, hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.1, hdistinct5.2.1.symm],
          by simp [hmc, hkj.symm, hdistinct5.2.2.1.symm],
          by simp [hmc, hdistinct5.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.2.2.2.2.1, hdistinct5.1.symm],
          by simp [hmc, hdistinct5.2.2.2.1, hdistinct5.2.2.1, hdistinct5.2.1]⟩)⟩
    · exact ⟨k, c, j, a, b1, hdistinct5.2.2.2.2.2.2.2.2.1.symm, hkj, hdistinct5.2.2.2.1.symm, hdistinct5.2.2.2.2.2.2.1.symm,
        hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.1.symm, hdistinct5.2.2.2.2.1.symm,
        hdistinct5.2.2.1.symm, hdistinct5.2.2.2.2.2.1.symm, hdistinct5.1,
        Or.inr (Or.inl ⟨by simp [hmc], by simp [hmc, hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.1.symm],
          by simp [hmc, hkj.symm, hdistinct5.2.2.2.2.2.1.symm],
          by simp [hmc, hdistinct5.2.2.2.1, hdistinct5.2.2.1, hdistinct5.2.1, hdistinct5.1],
          by simp [hmc, hdistinct5.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.2.2.2.2.1]⟩)⟩
    · exact ⟨k, j, a, b1, c, hkj, hdistinct5.2.2.2.1.symm, hdistinct5.2.2.2.2.2.2.1.symm, hdistinct5.2.2.2.2.2.2.2.2.1.symm,
        hdistinct5.2.2.1.symm, hdistinct5.2.2.2.2.2.1.symm, hdistinct5.2.2.2.2.2.2.2.1.symm,
        hdistinct5.1, hdistinct5.2.1, hdistinct5.2.2.2.2.1,
        Or.inr (Or.inr ⟨by simp [hmc], by simp [hmc, hkj.symm, hdistinct5.2.2.2.2.2.2.2.1.symm],
          by simp [hmc, hdistinct5.2.2.2.1, hdistinct5.2.2.1, hdistinct5.2.1],
          by simp [hmc, hdistinct5.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.2.2.2.2.1],
          by simp [hmc, hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.1]⟩)⟩
    · exact ⟨k, c, a, b1, j, hdistinct5.2.2.2.2.2.2.2.2.1.symm, hdistinct5.2.2.2.1.symm, hdistinct5.2.2.2.2.2.2.1.symm, hkj,
        hdistinct5.2.1.symm, hdistinct5.2.2.2.2.1.symm, hdistinct5.2.2.2.2.2.2.2.1,
        hdistinct5.1, hdistinct5.2.2.1, hdistinct5.2.2.2.2.2.1,
        Or.inr (Or.inr ⟨by simp [hmc], by simp [hmc, hdistinct5.2.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.2.2.2.1],
          by simp [hmc, hdistinct5.2.2.2.1, hdistinct5.2.2.1, hdistinct5.2.1],
          by simp [hmc, hdistinct5.2.2.2.2.2.2.1, hdistinct5.2.2.2.2.2.1, hdistinct5.2.2.2.2.1],
          by simp [hmc, hkj.symm]⟩)⟩
    · exact absurd rfl hdirk
  · exact hcase_tf b1 a (Or.inr ⟨rfl, rfl⟩) hrb hra
  · exact hcase_tf a b1 (Or.inl ⟨rfl, rfl⟩) hra hrb
  · exact absurd ⟨hra, hrb⟩ hnot_tt

lemma no_five_partition {F A B : Finset Q5} {rF : Q5} {IF : Finset (Fin 5)}
    (hFA : Disjoint F A) (hFB : Disjoint F B) (hAB : Disjoint A B)
    (hun : F ∪ A ∪ B = univ)
    (hFc : F.card = 4) (hAc : A.card = 13) (hBc : B.card = 15)
    (hIF : IF.card = 2) (hFface : F = faceThrough rF IF)
    (hA : ValidACounts (minCount A)) (hB : ValidBCounts (minCount B)) : False := by
  have hsum16 : ∀ i : Fin 5, countOne F i + countOne A i + countOne B i = 16 := by
    intro i; unfold countOne
    have hd1 : Disjoint (F ∪ A) B := Finset.disjoint_union_left.mpr ⟨hFB, hAB⟩
    rw [← card_union_of_disjoint (Finset.disjoint_filter_filter hFA),
        ← filter_union,
        ← card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
        ← filter_union, hun]
    change countOne (univ : Finset Q5) i = 16
    have heq : (univ : Finset Q5) = faceThrough zero5 univ := by ext x; simp [faceThrough]
    rw [heq, countOne_faceThrough_zero_mem (mem_univ i), card_univ, Fintype.card_fin]; norm_num
  have hF_free : ∀ i ∈ IF, countOne F i = 2 := by
    intro i hi; rw [hFface]
    have h2 : (faceThrough rF IF).image (refl rF) = faceThrough zero5 IF := by
      rw [faceThrough_image_refl, refl_self]
    cases hr : rF i
    · rw [← countOne_image_refl_of_false hr, h2, countOne_faceThrough_zero_mem hi, hIF]; norm_num
    · have h0 : countOne (faceThrough zero5 IF) i = 2 := by
        rw [countOne_faceThrough_zero_mem hi, hIF]; norm_num
      have h3 : countZero (faceThrough rF IF) i = 2 := by
        rw [← countOne_image_refl_of_true hr, h2, h0]
      have := countZero_add_countOne (faceThrough rF IF) i
      rw [card_faceThrough, hIF] at this; norm_num at this; omega
  have hF_fixed : ∀ i ∉ IF, countOne F i = 0 ∨ countOne F i = 4 := by
    intro i hi; rw [hFface]
    cases hr : rF i
    · left; unfold countOne; rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx; rw [(mem_faceThrough ..).mp hx i hi, hr]; decide
    · right; unfold countOne
      have : (faceThrough rF IF).filter (fun x => x i = true) = faceThrough rF IF :=
        filter_true_of_mem fun x hx => (mem_faceThrough ..).mp hx i hi |>.trans hr
      rw [this, card_faceThrough, hIF]; norm_num
  have hfree_rel : ∀ i ∈ IF, minCount B i = minCount A i + 1 := by
    intro i hi
    have h16 := hsum16 i; rw [hF_free i hi] at h16
    have ha := minCount_le_half A i; have hb := minCount_le_half B i
    rcases countOne_eq_or_sub A i with hA1 | hA1 <;> rcases countOne_eq_or_sub B i with hB1 | hB1 <;> omega
  have hfix_rel : ∀ i ∉ IF,
      minCount A i + minCount B i = 12 ∨ minCount B i = minCount A i + 3 ∨
        minCount A i = minCount B i + 1 := by
    intro i hi
    have h16 := hsum16 i
    have ha := minCount_le_half A i; have hb := minCount_le_half B i
    rcases hF_fixed i hi with hF0 | hF4 <;>
      rcases countOne_eq_or_sub A i with hA1 | hA1 <;>
      rcases countOne_eq_or_sub B i with hB1 | hB1 <;> omega
  -- Helper: get sum and max-occurrence bounds for B
  have hB_props : (∃ z : Fin 5, minCount B z = 0) ∨
      ((∀ i : Fin 5, 2 ≤ minCount B i) ∧ (∀ i : Fin 5, minCount B i ≠ 1) ∧
       (∀ i : Fin 5, minCount B i ≠ 3) ∧ (∑ i : Fin 5, minCount B i = 25) ∧
       (univ.filter fun i : Fin 5 => minCount B i = 7).card ≤ 1) := by
    obtain ⟨p1, p2, p3, p4, p5, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45, hcases⟩ := hB
    have huniv : (univ : Finset (Fin 5)) = {p1, p2, p3, p4, p5} := by
      refine (Finset.eq_of_subset_of_card_le (subset_univ _) ?_).symm
      rw [card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [d12, d13, d14, d15]),
          card_insert_of_notMem (by simp [d23, d24, d25]),
          card_insert_of_notMem (by simp [d34, d35]), card_pair d45]
    rcases hcases with ⟨m1, m2, m3, m4, m5⟩ | ⟨m1, m2, m3, m4, m5⟩ | ⟨m1, m2, m3, m4, m5⟩
    · exact Or.inl ⟨p1, m1⟩
    · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i; have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro i; have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro i; have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [huniv, sum_insert (by simp [d12, d13, d14, d15]),
            sum_insert (by simp [d23, d24, d25]), sum_insert (by simp [d34, d35]),
            sum_pair d45]; omega
      · calc (univ.filter fun i : Fin 5 => minCount B i = 7).card
            ≤ ({p5} : Finset (Fin 5)).card := card_le_card fun i hi => by
                have hv := (mem_filter.mp hi).2
                have hm : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
                simp only [mem_insert, mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
          _ = 1 := card_singleton _
    · right; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i; have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro i; have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro i; have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
        simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · rw [huniv, sum_insert (by simp [d12, d13, d14, d15]),
            sum_insert (by simp [d23, d24, d25]), sum_insert (by simp [d34, d35]),
            sum_pair d45]; omega
      · calc (univ.filter fun i : Fin 5 => minCount B i = 7).card
            ≤ (∅ : Finset (Fin 5)).card := card_le_card fun i hi => by
                have hv := (mem_filter.mp hi).2
                have hm : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
          _ ≤ 1 := by simp
  have hA_ne1 : ∀ i : Fin 5, minCount A i ≠ 1 := fun i => by
    rcases hA with ⟨p1, p2, p3, p4, p5, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45, m1, m2, m3, m4, m5⟩ | ⟨h2, _, _⟩
    · have huniv : (univ : Finset (Fin 5)) = {p1, p2, p3, p4, p5} := by
        refine (Finset.eq_of_subset_of_card_le (subset_univ _) ?_).symm
        rw [card_univ, Fintype.card_fin,
            card_insert_of_notMem (by simp [d12, d13, d14, d15]),
            card_insert_of_notMem (by simp [d23, d24, d25]),
            card_insert_of_notMem (by simp [d34, d35]), card_pair d45]
      have : i ∈ ({p1, p2, p3, p4, p5} : Finset (Fin 5)) := huniv ▸ mem_univ i
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    · have := h2 i; omega
  rcases hB_props with ⟨z, hz0⟩ | ⟨_, hBne1, hBne3, hBsum, hB7le1⟩
  · by_cases hzI : z ∈ IF
    · have := hfree_rel z hzI; omega
    · have := hfix_rel z hzI; have := hA_ne1 z; have := minCount_le_half A z; omega
  · rcases hA with ⟨z, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hz0, _, _, _, _⟩ | ⟨_, hAsum, hA6le1⟩
    · by_cases hzI : z ∈ IF
      · have := hfree_rel z hzI; exact hBne1 z (by omega)
      · have hfr := hfix_rel z hzI; have := minCount_le_half B z
        rcases hfr with h | h | h
        · omega
        · exact hBne3 z (by omega)
        · omega
    · -- Sum of diffs on IF is 2; sum over all 5 is 25 - 20 = 5; so sum on univ \ IF is 3!
      have hdiff_tot : ∑ i : Fin 5, ((minCount B i : ℤ) - minCount A i) = 5 := by
        rw [sum_sub_distrib]
        have hB' : (∑ i : Fin 5, (minCount B i : ℤ)) = 25 := by exact_mod_cast hBsum
        have hA' : (∑ i : Fin 5, (minCount A i : ℤ)) = 20 := by exact_mod_cast hAsum
        omega
      have hdiff_free : ∑ i ∈ IF, ((minCount B i : ℤ) - minCount A i) = 2 := by
        calc ∑ i ∈ IF, ((minCount B i : ℤ) - minCount A i)
            = ∑ _ ∈ IF, (1 : ℤ) := sum_congr rfl fun i hi => by have := hfree_rel i hi; omega
          _ = 2 := by rw [sum_const, hIF]; norm_num
      have hdiff_fix : ∑ i ∈ univ \ IF, ((minCount B i : ℤ) - minCount A i) = 3 := by
        have hun := sum_union (s₁ := IF) (s₂ := univ \ IF) (f := fun i => (minCount B i : ℤ) - minCount A i)
          disjoint_sdiff_self_right
        rw [union_sdiff_of_subset (subset_univ IF)] at hun; omega
      have hfix3 : (univ \ IF).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hIF]
      obtain ⟨i1, i2, i3, h12, h13, h23, heq3⟩ := card_eq_three.mp hfix3
      have hstep : ∀ i ∈ univ \ IF,
          let d : ℤ := (minCount B i : ℤ) - minCount A i
          d = -1 ∨ (d = 0 ∧ minCount A i = 6) ∨ (d = 2 ∧ minCount B i = 7) ∨ d = 3 := by
        intro i hi; have hni : i ∉ IF := (mem_sdiff.mp hi).2
        have ha := minCount_le_half A i; have hb := minCount_le_half B i
        rcases hfix_rel i hni with h | h | h
        · omega
        · omega
        · omega
      have hs1 := hstep i1 (by rw [heq3]; simp)
      have hs2 := hstep i2 (by rw [heq3]; simp)
      have hs3 := hstep i3 (by rw [heq3]; simp)
      have hsum3 : ((minCount B i1 : ℤ) - minCount A i1) +
          ((minCount B i2 : ℤ) - minCount A i2) +
          ((minCount B i3 : ℤ) - minCount A i3) = 3 := by
        rw [heq3, sum_insert (by simp [h12, h13]), sum_pair h23] at hdiff_fix; omega
      have hno_two6 : ∀ x y : Fin 5, x ≠ y → minCount A x = 6 → minCount A y = 6 → False := by
        intro x y hxy hx hy
        have h2 : 2 ≤ (univ.filter fun i : Fin 5 => minCount A i = 6).card := by
          calc 2 = ({x, y} : Finset (Fin 5)).card := (card_pair hxy).symm
            _ ≤ _ := card_le_card fun z hz => by
                simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [hx, hy]
        omega
      have hno_two7 : ∀ x y : Fin 5, x ≠ y → minCount B x = 7 → minCount B y = 7 → False := by
        intro x y hxy hx hy
        have h2 : 2 ≤ (univ.filter fun i : Fin 5 => minCount B i = 7).card := by
          calc 2 = ({x, y} : Finset (Fin 5)).card := (card_pair hxy).symm
            _ ≤ _ := card_le_card fun z hz => by
                simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [hx, hy]
        omega
      rcases hs1 with h1 | ⟨h1, a1⟩ | ⟨h1, b1⟩ | h1 <;>
        rcases hs2 with h2 | ⟨h2, a2⟩ | ⟨h2, b2⟩ | h2 <;>
        rcases hs3 with h3 | ⟨h3, a3⟩ | ⟨h3, b3⟩ | h3 <;>
        try omega
      all_goals first
        | omega
        | exact hno_two6 i1 i2 h12 ‹_› ‹_›
        | exact hno_two6 i1 i3 h13 ‹_› ‹_›
        | exact hno_two6 i2 i3 h23 ‹_› ‹_›
        | exact hno_two7 i1 i2 h12 ‹_› ‹_›
        | exact hno_two7 i1 i3 h13 ‹_› ‹_›
        | exact hno_two7 i2 i3 h23 ‹_› ‹_›

/-! ### Part 5: The 32-leaf trivalent tree `S` and reduction from isometries -/

inductive Shape : Type
  | leaf : Shape
  | node : Shape → Shape → Shape

def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

abbrev Node : Shape → Type
  | .leaf => Unit
  | .node l r => Option (Node l ⊕ Node r)

instance nodeFintype (s : Shape) : Fintype (Node s) :=
  match s with
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r => @instFintypeOption _ (@instFintypeSum _ _ (nodeFintype l) (nodeFintype r))

noncomputable instance nodeDecEq (s : Shape) : DecidableEq (Node s) := Classical.decEq _

def Node.root : (s : Shape) → Node s
  | .leaf => ()
  | .node _ _ => none

def Node.isLeaf : {s : Shape} → Node s → Bool
  | .leaf, () => true
  | .node _ _, none => false
  | .node _ _, some (.inl u) => u.isLeaf
  | .node _ _, some (.inr v) => v.isLeaf

def Node.parent? : {s : Shape} → Node s → Option (Node s)
  | .leaf, () => none
  | .node _ _, none => none
  | .node _ _, some (.inl u) =>
      match u.parent? with
      | none => some none
      | some p => some (some (.inl p))
  | .node _ _, some (.inr v) =>
      match v.parent? with
      | none => some none
      | some p => some (some (.inr p))

def Node.depth : {s : Shape} → Node s → ℕ
  | .leaf, () => 0
  | .node _ _, none => 0
  | .node _ _, some (.inl u) => u.depth + 1
  | .node _ _, some (.inr v) => v.depth + 1

lemma node_parent_depth : ∀ {s : Shape} (u p : Node s), u.parent? = some p → p.depth + 1 = u.depth
  | .leaf, (), _, h => by cases h
  | .node _ _, none, _, h => by cases h
  | .node l _, some (.inl u), p, h => by
      simp only [Node.parent?] at h
      cases hp : u.parent? with
      | none =>
        rw [hp] at h; cases h; simp only [Node.depth]
        have : u.depth = 0 := by
          cases l with
          | leaf => rfl
          | node _ _ => cases u with | none => rfl | some x => cases x with
            | inl w => simp only [Node.parent?] at hp; cases hw : w.parent? <;> simp [hw] at hp
            | inr w => simp only [Node.parent?] at hp; cases hw : w.parent? <;> simp [hw] at hp
        omega
      | some q =>
        rw [hp] at h; cases h; simp only [Node.depth]
        have := node_parent_depth u q hp; omega
  | .node _ r, some (.inr v), p, h => by
      simp only [Node.parent?] at h
      cases hp : v.parent? with
      | none =>
        rw [hp] at h; cases h; simp only [Node.depth]
        have : v.depth = 0 := by
          cases r with
          | leaf => rfl
          | node _ _ => cases v with | none => rfl | some x => cases x with
            | inl w => simp only [Node.parent?] at hp; cases hw : w.parent? <;> simp [hw] at hp
            | inr w => simp only [Node.parent?] at hp; cases hw : w.parent? <;> simp [hw] at hp
        omega
      | some q =>
        rw [hp] at h; cases h; simp only [Node.depth]
        have := node_parent_depth v q hp; omega

lemma node_parent_none_iff : ∀ {s : Shape} (u : Node s), u.parent? = none ↔ u = Node.root s
  | .leaf, () => ⟨fun _ => rfl, fun _ => rfl⟩
  | .node _ _, none => ⟨fun _ => rfl, fun _ => rfl⟩
  | .node _ _, some (.inl u) => by
      constructor
      · intro h; simp only [Node.parent?] at h; cases hp : u.parent? <;> rw [hp] at h <;> cases h
      · intro h; cases h
  | .node _ _, some (.inr v) => by
      constructor
      · intro h; simp only [Node.parent?] at h; cases hp : v.parent? <;> rw [hp] at h <;> cases h
      · intro h; cases h

lemma node_depth_zero_iff : ∀ {s : Shape} (u : Node s), u.depth = 0 ↔ u = Node.root s
  | .leaf, () => ⟨fun _ => rfl, fun _ => rfl⟩
  | .node _ _, none => ⟨fun _ => rfl, fun _ => rfl⟩
  | .node _ _, some (.inl _) => by simp [Node.depth, Node.root]
  | .node _ _, some (.inr _) => by simp [Node.depth, Node.root]

open scoped Classical in
lemma node_card_children : ∀ {s : Shape} (u : Node s),
    (univ.filter fun v : Node s => v.parent? = some u).card = if u.isLeaf then 0 else 2
  | .leaf, () => by
      simp only [Node.isLeaf, ↓reduceIte, card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; cases x; simp [Node.parent?]
  | .node l r, none => by
      have heq : (univ.filter fun v : Node (.node l r) => v.parent? = some (none : Node (.node l r))) =
          {(some (Sum.inl (Node.root l)) : Node (.node l r)), some (Sum.inr (Node.root r))} := by
        ext v; cases v with
        | none => simp [Node.parent?]
        | some x => cases x with
          | inl u =>
            simp only [mem_filter, mem_univ, true_and, Node.parent?, mem_insert, mem_singleton,
              reduceCtorEq, or_false, Option.some.injEq, Sum.inl.injEq]
            cases hp : u.parent?
            · simp [(node_parent_none_iff u).mp hp]
            · simp [show u ≠ Node.root l from fun h => by rw [h, (node_parent_none_iff _).mpr rfl] at hp; cases hp]
          | inr w =>
            simp only [mem_filter, mem_univ, true_and, Node.parent?, mem_insert, mem_singleton,
              reduceCtorEq, false_or, Option.some.injEq, Sum.inr.injEq]
            cases hp : w.parent?
            · simp [(node_parent_none_iff w).mp hp]
            · simp [show w ≠ Node.root r from fun h => by rw [h, (node_parent_none_iff _).mpr rfl] at hp; cases hp]
      have hc := congrArg Finset.card heq
      rw [card_pair (by simp)] at hc
      change _ = 2; rw [← hc]; congr 1; ext v; simp only [mem_filter]
  | .node l r, some (.inl u) => by
      have hbij : (univ.filter fun v : Node (.node l r) => v.parent? = some (some (Sum.inl u))).card =
          (univ.filter fun v : Node l => v.parent? = some u).card := by
        refine Finset.card_bij
          (fun (v : Node (.node l r)) _ => match v with | some (Sum.inl w) => w | _ => Node.root l) ?_ ?_ ?_
        · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
          cases v with
          | none => simp [Node.parent?] at hv
          | some x => cases x with
            | inl w => simp only [Node.parent?] at hv; cases hp : w.parent? <;> rw [hp] at hv <;> cases hv; rfl
            | inr w => simp only [Node.parent?] at hv; cases hp : w.parent? <;> rw [hp] at hv <;> cases hv
        · intro v1 hv1 v2 hv2 he
          simp only [mem_filter, mem_univ, true_and] at hv1 hv2
          cases v1 with
          | none => simp [Node.parent?] at hv1
          | some x1 => cases x1 with
            | inr w => simp only [Node.parent?] at hv1; cases hp : w.parent? <;> rw [hp] at hv1 <;> cases hv1
            | inl w1 => cases v2 with
              | none => simp [Node.parent?] at hv2
              | some x2 => cases x2 with
                | inr w => simp only [Node.parent?] at hv2; cases hp : w.parent? <;> rw [hp] at hv2 <;> cases hv2
                | inl w2 => dsimp only at he; subst he; rfl
        · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
          exact ⟨some (.inl w), by simp [Node.parent?, hw], rfl⟩
      trans (univ.filter fun v : Node l => v.parent? = some u).card
      · rw [← hbij]; congr 1; ext v; simp only [mem_filter]
      · rw [node_card_children u]; rfl
  | .node l r, some (.inr u) => by
      have hbij : (univ.filter fun v : Node (.node l r) => v.parent? = some (some (Sum.inr u))).card =
          (univ.filter fun v : Node r => v.parent? = some u).card := by
        refine Finset.card_bij
          (fun (v : Node (.node l r)) _ => match v with | some (Sum.inr w) => w | _ => Node.root r) ?_ ?_ ?_
        · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
          cases v with
          | none => simp [Node.parent?] at hv
          | some x => cases x with
            | inr w => simp only [Node.parent?] at hv; cases hp : w.parent? <;> rw [hp] at hv <;> cases hv; rfl
            | inl w => simp only [Node.parent?] at hv; cases hp : w.parent? <;> rw [hp] at hv <;> cases hv
        · intro v1 hv1 v2 hv2 he
          simp only [mem_filter, mem_univ, true_and] at hv1 hv2
          cases v1 with
          | none => simp [Node.parent?] at hv1
          | some x1 => cases x1 with
            | inl w => simp only [Node.parent?] at hv1; cases hp : w.parent? <;> rw [hp] at hv1 <;> cases hv1
            | inr w1 => cases v2 with
              | none => simp [Node.parent?] at hv2
              | some x2 => cases x2 with
                | inl w => simp only [Node.parent?] at hv2; cases hp : w.parent? <;> rw [hp] at hv2 <;> cases hv2
                | inr w2 => dsimp only at he; subst he; rfl
        · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
          exact ⟨some (.inr w), by simp [Node.parent?, hw], rfl⟩
      trans (univ.filter fun v : Node r => v.parent? = some u).card
      · rw [← hbij]; congr 1; ext v; simp only [mem_filter]
      · rw [node_card_children u]; rfl

open scoped Classical in
lemma node_card_leaves : ∀ (s : Shape),
    (univ.filter fun u : Node s => u.isLeaf = true).card = s.leaves
  | .leaf => by
      have : (univ.filter fun u : Node .leaf => u.isLeaf = true) = {()} := by ext u; cases u; simp [Node.isLeaf]
      rw [this, card_singleton]; rfl
  | .node l r => by
      have heq : (univ.filter fun u : Node (.node l r) => u.isLeaf = true) =
          (univ.filter fun u : Node l => u.isLeaf = true).image (fun u => (some (Sum.inl u) : Node (.node l r))) ∪
          (univ.filter fun v : Node r => v.isLeaf = true).image (fun v => (some (Sum.inr v) : Node (.node l r))) := by
        ext u; cases u with
        | none => simp [Node.isLeaf]
        | some x => cases x <;> simp [Node.isLeaf]
      have hd : Disjoint
          ((univ.filter fun u : Node l => u.isLeaf = true).image (fun u => (some (Sum.inl u) : Node (.node l r))))
          ((univ.filter fun v : Node r => v.isLeaf = true).image (fun v => (some (Sum.inr v) : Node (.node l r)))) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
      rw [heq, card_union_of_disjoint hd,
          card_image_of_injective _ (fun _ _ h => by cases h; rfl),
          card_image_of_injective _ (fun _ _ h => by cases h; rfl),
          node_card_leaves l, node_card_leaves r]; rfl

def sE : Shape := .node .leaf .leaf
def sP : Shape := .node .leaf sE
def sC4 : Shape := .node .leaf sP
def sC5 : Shape := .node .leaf sC4
def sF : Shape := .node sE sE
def sH : Shape := .node sE (.node sE sF)
def sA : Shape := .node sE (.node sP sH)
def sB : Shape := .node sE (.node sC5 (.node sC4 sF))

abbrev VS : Type := Option (Node sF ⊕ Node sA ⊕ Node sB)

def vsParent? : VS → Option VS
  | none => none
  | some (.inl u) =>
      match u.parent? with
      | none => some none
      | some p => some (some (.inl p))
  | some (.inr (.inl u)) =>
      match u.parent? with
      | none => some none
      | some p => some (some (.inr (.inl p)))
  | some (.inr (.inr u)) =>
      match u.parent? with
      | none => some none
      | some p => some (some (.inr (.inr p)))

def vsDepth : VS → ℕ
  | none => 0
  | some (.inl u) => u.depth + 1
  | some (.inr (.inl u)) => u.depth + 1
  | some (.inr (.inr u)) => u.depth + 1

def vsIsLeaf : VS → Bool
  | none => false
  | some (.inl u) => u.isLeaf
  | some (.inr (.inl u)) => u.isLeaf
  | some (.inr (.inr u)) => u.isLeaf

lemma vs_parent_depth (u p : VS) (h : vsParent? u = some p) : vsDepth p + 1 = vsDepth u := by
  cases u with
  | none => cases h
  | some x => cases x with
    | inl u =>
      simp only [vsParent?] at h; cases hp : u.parent? with
      | none => rw [hp] at h; cases h; simp [vsDepth, (node_depth_zero_iff u).mpr ((node_parent_none_iff u).mp hp)]
      | some q => rw [hp] at h; cases h; simp only [vsDepth]; have := node_parent_depth u q hp; omega
    | inr y => cases y with
      | inl u =>
        simp only [vsParent?] at h; cases hp : u.parent? with
        | none => rw [hp] at h; cases h; simp [vsDepth, (node_depth_zero_iff u).mpr ((node_parent_none_iff u).mp hp)]
        | some q => rw [hp] at h; cases h; simp only [vsDepth]; have := node_parent_depth u q hp; omega
      | inr u =>
        simp only [vsParent?] at h; cases hp : u.parent? with
        | none => rw [hp] at h; cases h; simp [vsDepth, (node_depth_zero_iff u).mpr ((node_parent_none_iff u).mp hp)]
        | some q => rw [hp] at h; cases h; simp only [vsDepth]; have := node_parent_depth u q hp; omega

lemma vs_depth_zero_iff (u : VS) : vsDepth u = 0 ↔ u = none := by
  cases u with
  | none => simp [vsDepth]
  | some x => cases x with
    | inl _ => simp [vsDepth]
    | inr y => cases y <;> simp [vsDepth]

def GS : SimpleGraph VS where
  Adj u v := vsParent? u = some v ∨ vsParent? v = some u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> (have := vs_parent_depth u u h; omega)⟩

noncomputable instance : DecidableRel GS.Adj := Classical.decRel _

lemma GS_reachable_none : ∀ (d : ℕ) (v : VS), vsDepth v = d → GS.Reachable none v
  | 0, v, h => by rw [(vs_depth_zero_iff v).mp h]
  | d + 1, v, h => by
      cases hp : vsParent? v with
      | none =>
        exfalso; cases v with
        | none => simp [vsDepth] at h
        | some x => cases x with
          | inl u => simp only [vsParent?] at hp; cases hu : u.parent? <;> rw [hu] at hp <;> simp at hp
          | inr y => cases y with
            | inl u => simp only [vsParent?] at hp; cases hu : u.parent? <;> rw [hu] at hp <;> simp at hp
            | inr u => simp only [vsParent?] at hp; cases hu : u.parent? <;> rw [hu] at hp <;> simp at hp
      | some p =>
        have hpd : vsDepth p = d := by have := vs_parent_depth v p hp; omega
        exact (GS_reachable_none d p hpd).trans (SimpleGraph.Adj.reachable (G := GS) (Or.inr hp))

lemma GS_isTree : GS.IsTree := by
  refine ⟨@SimpleGraph.Connected.mk VS GS (fun u v => (GS_reachable_none _ u rfl).symm.trans (GS_reachable_none _ v rfl)) ⟨none⟩, ?_⟩
  intro u c hc
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c.support.toFinset vsDepth
    ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  have hm_s : m ∈ c.support := List.mem_toFinset.mp hm
  let c' : GS.Walk m m := c.rotate m hm_s
  have hc' : c'.IsCycle := SimpleGraph.Walk.IsCycle.rotate hm_s hc
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have h1_adj : GS.Adj m (c'.getVert 1) := by
    have := c'.adj_getVert_succ (i := 0) (by omega); simpa using this
  have hlast_adj : GS.Adj (c'.getVert (c'.length - 1)) m := by
    have := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    simpa [show c'.length - 1 + 1 = c'.length by omega, SimpleGraph.Walk.getVert_length] using this
  have hdep1 : vsDepth (c'.getVert 1) ≤ vsDepth m :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm_s).mp (c'.getVert_mem_support 1)))
  have hdepl : vsDepth (c'.getVert (c'.length - 1)) ≤ vsDepth m :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm_s).mp (c'.getVert_mem_support (c'.length - 1))))
  have hp1 : vsParent? m = some (c'.getVert 1) := by
    rcases h1_adj with h | h
    · exact h
    · have := vs_parent_depth _ _ h; omega
  have hpl : vsParent? m = some (c'.getVert (c'.length - 1)) := by
    rcases hlast_adj with h | h
    · have := vs_parent_depth _ _ h; omega
    · exact h
  have heq : c'.getVert 1 = c'.getVert (c'.length - 1) := Option.some.inj (hp1.symm.trans hpl)
  -- Contradicts `c'.support.tail.Nodup` since `1 ≠ c'.length - 1`
  have hnd : c'.support.tail.Nodup := hc'.support_nodup
  have htail_eq : ∀ i : ℕ, 1 ≤ i → i ≤ c'.length →
      c'.support.tail.getD (i - 1) m = c'.getVert i := by
    intro i h1 h2
    have hlt_s : i < c'.support.length := by rw [c'.length_support]; omega
    have hlt_t : i - 1 < c'.support.tail.length := by rw [List.length_tail, c'.length_support]; omega
    rw [List.getD_eq_getElem _ _ hlt_t, List.getElem_tail]
    have := c'.getVert_eq_support_getElem (n := i) (by omega)
    simpa [show i - 1 + 1 = i by omega] using this.symm
  have hidx := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨0, by rw [List.length_tail, c'.length_support]; omega⟩)
    (a₂ := ⟨c'.length - 2, by rw [List.length_tail, c'.length_support]; omega⟩)
    (by
      have e1 := htail_eq 1 (by omega) (by omega)
      have e2 := htail_eq (c'.length - 1) (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_tail, c'.length_support]; omega)] at e1
      rw [List.getD_eq_getElem _ _ (by rw [List.length_tail, c'.length_support]; omega)] at e2
      dsimp only at e1 e2 ⊢
      have h0 : 0 < c'.support.tail.length := by rw [List.length_tail, c'.length_support]; omega
      have hm : c'.length - 2 < c'.support.tail.length := by rw [List.length_tail, c'.length_support]; omega
      calc c'.support.tail[0]'h0 = c'.getVert 1 := e1
        _ = c'.getVert (c'.length - 1) := heq
        _ = c'.support.tail[c'.length - 2]'hm := by
            have : c'.length - 2 = c'.length - 1 - 1 := by omega
            convert e2.symm using 2)
  have : (0 : ℕ) = c'.length - 2 := congrArg Fin.val hidx
  omega

lemma GS_degree_eq (v : VS) : GS.degree v = if v = none then 3 else if vsIsLeaf v then 1 else 3 := by
  have hnbr : GS.neighborFinset v =
      (univ.filter fun w : VS => vsParent? v = some w) ∪
      (univ.filter fun w : VS => vsParent? w = some v) := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]; rfl
  have hd_disj : Disjoint
      (univ.filter fun w : VS => vsParent? v = some w)
      (univ.filter fun w : VS => vsParent? w = some v) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    have := vs_parent_depth v w h1; have := vs_parent_depth w v h2; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, card_union_of_disjoint hd_disj]
  cases v with
  | none =>
    have h1 : (univ.filter fun w : VS => vsParent? none = some w) = ∅ := by simp [vsParent?]
    have h2 : (univ.filter fun w : VS => vsParent? w = some none) =
        {some (.inl (Node.root sF)), some (.inr (.inl (Node.root sA))),
         some (.inr (.inr (Node.root sB)))} := by
      ext w; cases w with
      | none =>
        constructor
        · intro h; exact absurd ((mem_filter.mp h).2) (by simp [vsParent?])
        · intro h; simp at h
      | some x => cases x with
        | inl u =>
          rw [mem_filter, mem_insert, mem_insert, mem_singleton]
          simp only [mem_univ, true_and, vsParent?, Option.some.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
          cases hp : u.parent?
          · exact Iff.intro (fun _ => (node_parent_none_iff u).mp hp) (fun _ => rfl)
          · exact Iff.intro (fun h => by cases h) (fun h => by rw [h, (node_parent_none_iff _).mpr rfl] at hp; cases hp)
        | inr y => cases y with
          | inl u =>
            rw [mem_filter, mem_insert, mem_insert, mem_singleton]
            simp only [mem_univ, true_and, vsParent?, Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or, or_false]
            cases hp : u.parent?
            · exact Iff.intro (fun _ => (node_parent_none_iff u).mp hp) (fun _ => rfl)
            · exact Iff.intro (fun h => by cases h) (fun h => by rw [h, (node_parent_none_iff _).mpr rfl] at hp; cases hp)
          | inr u =>
            rw [mem_filter, mem_insert, mem_insert, mem_singleton]
            simp only [mem_univ, true_and, vsParent?, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, false_or]
            cases hp : u.parent?
            · exact Iff.intro (fun _ => (node_parent_none_iff u).mp hp) (fun _ => rfl)
            · exact Iff.intro (fun h => by cases h) (fun h => by rw [h, (node_parent_none_iff _).mpr rfl] at hp; cases hp)
    rw [h1, h2, card_empty, zero_add]; simp
  | some x =>
    have hpar1 : (univ.filter fun w : VS => vsParent? (some x) = some w).card = 1 := by
      cases hx : vsParent? (some x) with
      | none =>
        exfalso; cases x with
        | inl u => simp only [vsParent?] at hx; cases hu : u.parent? <;> rw [hu] at hx <;> simp at hx
        | inr y => cases y with
          | inl u => simp only [vsParent?] at hx; cases hu : u.parent? <;> rw [hu] at hx <;> simp at hx
          | inr u => simp only [vsParent?] at hx; cases hu : u.parent? <;> rw [hu] at hx <;> simp at hx
      | some p =>
        have : (univ.filter fun w : VS => some p = some w) = {p} := by ext w; simp [eq_comm]
        rw [this, card_singleton]
    rw [hpar1]
    cases x with
    | inl u =>
      have hch : (univ.filter fun w : VS => vsParent? w = some (some (.inl u))).card =
          (univ.filter fun w : Node sF => w.parent? = some u).card := by
        refine Finset.card_bij (fun w _ => match w with | some (.inl q) => q | _ => Node.root sF) ?_ ?_ ?_
        · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
          cases w with
          | none => simp [vsParent?] at hw
          | some y => cases y with
            | inl q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw; rfl
            | inr z => cases z with
              | inl q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw
              | inr q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw
        · intro w1 h1 w2 h2 he; simp only [mem_filter, mem_univ, true_and] at h1 h2
          cases w1 with
          | none => simp [vsParent?] at h1
          | some y1 => cases y1 with
            | inr z1 => cases z1 with
              | inl q => simp only [vsParent?] at h1; cases hp : q.parent? <;> rw [hp] at h1 <;> cases h1
              | inr q => simp only [vsParent?] at h1; cases hp : q.parent? <;> rw [hp] at h1 <;> cases h1
            | inl q1 => cases w2 with
              | none => simp [vsParent?] at h2
              | some y2 => cases y2 with
                | inr z2 => cases z2 with
                  | inl q => simp only [vsParent?] at h2; cases hp : q.parent? <;> rw [hp] at h2 <;> cases h2
                  | inr q => simp only [vsParent?] at h2; cases hp : q.parent? <;> rw [hp] at h2 <;> cases h2
                | inl q2 => dsimp only at he; subst he; rfl
        · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
          exact ⟨some (.inl q), mem_filter.mpr ⟨mem_univ _, by simp [vsParent?, hq]⟩, rfl⟩
      rw [hch, node_card_children u]; simp only [vsIsLeaf, reduceCtorEq, ite_false]; by_cases h : u.isLeaf = true <;> simp [h]
    | inr y => cases y with
      | inl u =>
        have hch : (univ.filter fun w : VS => vsParent? w = some (some (.inr (.inl u)))).card =
            (univ.filter fun w : Node sA => w.parent? = some u).card := by
          refine Finset.card_bij (fun w _ => match w with | some (.inr (.inl q)) => q | _ => Node.root sA) ?_ ?_ ?_
          · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
            cases w with
            | none => simp [vsParent?] at hw
            | some z => cases z with
              | inl q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw
              | inr t => cases t with
                | inl q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw; rfl
                | inr q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw
          · intro w1 h1 w2 h2 he; simp only [mem_filter, mem_univ, true_and] at h1 h2
            cases w1 with
            | none => simp [vsParent?] at h1
            | some z1 => cases z1 with
              | inl q => simp only [vsParent?] at h1; cases hp : q.parent? <;> rw [hp] at h1 <;> cases h1
              | inr t1 => cases t1 with
                | inr q => simp only [vsParent?] at h1; cases hp : q.parent? <;> rw [hp] at h1 <;> cases h1
                | inl q1 => cases w2 with
                  | none => simp [vsParent?] at h2
                  | some z2 => cases z2 with
                    | inl q => simp only [vsParent?] at h2; cases hp : q.parent? <;> rw [hp] at h2 <;> cases h2
                    | inr t2 => cases t2 with
                      | inr q => simp only [vsParent?] at h2; cases hp : q.parent? <;> rw [hp] at h2 <;> cases h2
                      | inl q2 => dsimp only at he; subst he; rfl
          · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
            exact ⟨some (.inr (.inl q)), mem_filter.mpr ⟨mem_univ _, by simp [vsParent?, hq]⟩, rfl⟩
        rw [hch, node_card_children u]; simp only [vsIsLeaf, reduceCtorEq, ite_false]; by_cases h : u.isLeaf = true <;> simp [h]
      | inr u =>
        have hch : (univ.filter fun w : VS => vsParent? w = some (some (.inr (.inr u)))).card =
            (univ.filter fun w : Node sB => w.parent? = some u).card := by
          refine Finset.card_bij (fun w _ => match w with | some (.inr (.inr q)) => q | _ => Node.root sB) ?_ ?_ ?_
          · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
            cases w with
            | none => simp [vsParent?] at hw
            | some z => cases z with
              | inl q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw
              | inr t => cases t with
                | inl q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw
                | inr q => simp only [vsParent?] at hw; cases hp : q.parent? <;> rw [hp] at hw <;> cases hw; rfl
          · intro w1 h1 w2 h2 he; simp only [mem_filter, mem_univ, true_and] at h1 h2
            cases w1 with
            | none => simp [vsParent?] at h1
            | some z1 => cases z1 with
              | inl q => simp only [vsParent?] at h1; cases hp : q.parent? <;> rw [hp] at h1 <;> cases h1
              | inr t1 => cases t1 with
                | inl q => simp only [vsParent?] at h1; cases hp : q.parent? <;> rw [hp] at h1 <;> cases h1
                | inr q1 => cases w2 with
                  | none => simp [vsParent?] at h2
                  | some z2 => cases z2 with
                    | inl q => simp only [vsParent?] at h2; cases hp : q.parent? <;> rw [hp] at h2 <;> cases h2
                    | inr t2 => cases t2 with
                      | inl q => simp only [vsParent?] at h2; cases hp : q.parent? <;> rw [hp] at h2 <;> cases h2
                      | inr q2 => dsimp only at he; subst he; rfl
          · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
            exact ⟨some (.inr (.inr q)), mem_filter.mpr ⟨mem_univ _, by simp [vsParent?, hq]⟩, rfl⟩
        rw [hch, node_card_children u]; simp only [vsIsLeaf, reduceCtorEq, ite_false]; by_cases h : u.isLeaf = true <;> simp [h]

lemma GS_deg_ne_two (v : VS) : GS.degree v ≠ 2 := by
  rw [GS_degree_eq]; split_ifs <;> omega

lemma GS_leaves_card : (univ.filter fun v : VS => GS.degree v = 1).card = 32 := by
  have heq : (univ.filter fun v : VS => GS.degree v = 1) =
      (univ.filter fun u : Node sF => u.isLeaf = true).image (fun u => some (.inl u)) ∪
      ((univ.filter fun u : Node sA => u.isLeaf = true).image (fun u => some (.inr (.inl u))) ∪
       (univ.filter fun u : Node sB => u.isLeaf = true).image (fun u => some (.inr (.inr u)))) := by
    ext v; simp only [mem_filter, mem_univ, true_and, GS_degree_eq, mem_union, mem_image]
    cases v with
    | none => simp
    | some x => cases x with
      | inl u => simp [vsIsLeaf]; by_cases h : u.isLeaf = true <;> simp [h]
      | inr y => cases y with
        | inl u => simp [vsIsLeaf]; by_cases h : u.isLeaf = true <;> simp [h]
        | inr u => simp [vsIsLeaf]; by_cases h : u.isLeaf = true <;> simp [h]
  rw [heq, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      node_card_leaves, node_card_leaves, node_card_leaves]
  · decide
  · rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
  · rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    rcases mem_union.mp h2 with h2 | h2 <;> (obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h)

/-! ### Part 6: From an `ℓ_∞^5` isometry on `GS` to a tight partition of `Q5` -/

lemma real_steps_eq_of_abs_sum_eq : ∀ {L : ℕ} (a : ℕ → ℝ),
    (∀ t < L, |a (t + 1) - a t| ≤ 1) →
    |a L - a 0| = (L : ℝ) →
    (∀ t < L, a (t + 1) - a t = 1) ∨ (∀ t < L, a (t + 1) - a t = -1)
  | 0, _, _, _ => Or.inl fun _ h => absurd h (Nat.not_lt_zero _)
  | k + 1, a, hstep, heq => by
      have htri : |a (k + 1) - a 0| ≤ |a (k + 1) - a k| + |a k - a 0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (a (k + 1) - a k) (a k - a 0)
      have hsum_le : |a k - a 0| ≤ (k : ℝ) := by
        clear htri heq
        induction k with
        | zero => simp
        | succ m ih =>
          calc |a (m + 1) - a 0| ≤ |a (m + 1) - a m| + |a m - a 0| := by
                simpa [sub_add_sub_cancel] using abs_add_le (a (m + 1) - a m) (a m - a 0)
            _ ≤ 1 + (m : ℝ) := add_le_add (hstep m (by omega)) (ih fun t ht => hstep t (by omega))
            _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hlast_le := hstep k (by omega)
      have hlast_eq : |a (k + 1) - a k| = 1 := by push_cast at heq; linarith
      have hk_eq : |a k - a 0| = (k : ℝ) := by push_cast at heq; linarith
      have hsgn : (a (k + 1) - a k = 1 ∧ a k - a 0 = (k : ℝ)) ∨
          (a (k + 1) - a k = -1 ∧ a k - a 0 = -(k : ℝ)) := by
        push_cast at heq
        rcases eq_or_eq_neg_of_abs_eq hlast_eq with h1 | h1 <;>
          rcases eq_or_eq_neg_of_abs_eq hk_eq with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · have : a (k + 1) - a 0 = 1 - (k : ℝ) := by linarith
          rw [this] at heq; rcases eq_or_eq_neg_of_abs_eq heq with hh | hh
          · have : (k : ℝ) = 0 := by linarith
            have hk0 : k = 0 := Nat.cast_eq_zero.mp this
            subst hk0; exact Or.inl ⟨h1, by simp⟩
          · exfalso; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
        · have : a (k + 1) - a 0 = -1 + (k : ℝ) := by linarith
          rw [this] at heq; rcases eq_or_eq_neg_of_abs_eq heq with hh | hh
          · exfalso; linarith
          · have : (k : ℝ) = 0 := by linarith
            have hk0 : k = 0 := Nat.cast_eq_zero.mp this
            subst hk0; exact Or.inr ⟨h1, by simp⟩
        · exact Or.inr ⟨h1, h2⟩
      rcases real_steps_eq_of_abs_sum_eq a (fun t ht => hstep t (by omega)) hk_eq with ih | ih
      · rcases hsgn with ⟨hl, _⟩ | ⟨hl, hkn⟩
        · left; intro t ht; by_cases htk : t = k
          · rw [htk]; exact hl
          · exact ih t (by omega)
        · have hk0 : k = 0 := by
            have : a k - a 0 = (k : ℝ) := by
              have htel : ∀ m ≤ k, a m - a 0 = (m : ℝ) := by
                intro m; induction m with
                | zero => intro _; simp
                | succ m ihm => intro hm; have := ihm (by omega); have := ih m (by omega); push_cast; linarith
              exact htel k le_rfl
            have : (k : ℝ) = 0 := by linarith
            exact Nat.cast_eq_zero.mp this
          subst hk0; right; intro t ht; have : t = 0 := by omega
          rw [this]; exact hl
      · rcases hsgn with ⟨hl, hkp⟩ | ⟨hl, _⟩
        · have hk0 : k = 0 := by
            have : a k - a 0 = -(k : ℝ) := by
              have htel : ∀ m ≤ k, a m - a 0 = -(m : ℝ) := by
                intro m; induction m with
                | zero => intro _; simp
                | succ m ihm => intro hm; have := ihm (by omega); have := ih m (by omega); push_cast; linarith
              exact htel k le_rfl
            have : (k : ℝ) = 0 := by linarith
            exact Nat.cast_eq_zero.mp this
          subst hk0; left; intro t ht; have : t = 0 := by omega
          rw [this]; exact hl
        · right; intro t ht; by_cases htk : t = k
          · rw [htk]; exact hl
          · exact ih t (by omega)

lemma GS_dist_of_isPath {u v : VS} (p : GS.Walk u v) (hp : p.IsPath) :
    GS.dist u v = p.length := by
  obtain ⟨q, hqlen⟩ := GS_isTree.1.exists_walk_length_eq_dist u v
  have hpeq : q.bypass = p :=
    (GS_isTree.existsUnique_path u v).unique q.bypass_isPath hp
  have h1 : p.length ≤ q.length := by rw [← hpeq]; exact q.length_bypass_le_length
  have h2 : q.length ≤ p.length := by rw [hqlen]; exact GS.dist_le p
  omega

/-- Word of edge `(p → v)` relative to `f`: `true` iff `f v i < f p i`. -/
noncomputable def edgeWord (f : VS → (Fin 5 → ℝ)) (p v : VS) : Q5 :=
  fun i => decide (f v i < f p i)

/-- Path of vertices from root `none` down to `v`, ending at `v`, starting just below `pw`. -/
def pathUp (v : VS) : List VS :=
  let rec go : ℕ → VS → List VS
    | 0, _ => []
    | n + 1, x =>
      match vsParent? x with
      | none => []
      | some p => x :: go n p
  go (vsDepth v) v

def LeafType : Shape → Type
  | .leaf => Unit
  | .node l r => LeafType l ⊕ LeafType r

def leafToNode : {s : Shape} → LeafType s → Node s
  | .leaf, () => ()
  | .node _ _, .inl x => some (.inl (leafToNode x))
  | .node _ _, .inr y => some (.inr (leafToNode y))

lemma leafToNode_isLeaf : ∀ {s : Shape} (x : LeafType s), (leafToNode x).isLeaf = true
  | .leaf, () => rfl
  | .node _ _, .inl x => leafToNode_isLeaf x
  | .node _ _, .inr y => leafToNode_isLeaf y

/-- Recursive orientation extracted from `f` on a branch rooted at `emb (Node.root s)` with parent `pw`. -/
noncomputable def branchU (f : VS → (Fin 5 → ℝ)) : (s : Shape) → (emb : Node s → VS) → (pw : VS) → Finset Q5
  | .leaf, emb, pw => {edgeWord f pw (emb ())}
  | .node l r, emb, pw =>
      unateHull (edgeWord f pw (emb none))
        (branchU f l (fun u => emb (some (.inl u))) (emb none) ∪
         branchU f r (fun v => emb (some (.inr v))) (emb none))

/-- Edge words along the path from `pw` down to `emb (leafToNode x)`. -/
noncomputable def branchPathWords (f : VS → (Fin 5 → ℝ)) :
    (s : Shape) → (emb : Node s → VS) → (pw : VS) → LeafType s → List Q5
  | .leaf, emb, pw, () => [edgeWord f pw (emb ())]
  | .node l _, emb, pw, .inl x =>
      edgeWord f pw (emb none) :: branchPathWords f l (fun u => emb (some (.inl u))) (emb none) x
  | .node _ r, emb, pw, .inr y =>
      edgeWord f pw (emb none) :: branchPathWords f r (fun v => emb (some (.inr v))) (emb none) y

/-- Pairs `(parent, child)` along the path from `pw` down to `emb (leafToNode x)`. -/
def branchPathEdges :
    (s : Shape) → (emb : Node s → VS) → (pw : VS) → LeafType s → List (VS × VS)
  | .leaf, emb, pw, () => [(pw, emb ())]
  | .node l _, emb, pw, .inl x =>
      (pw, emb none) :: branchPathEdges l (fun u => emb (some (.inl u))) (emb none) x
  | .node _ r, emb, pw, .inr y =>
      (pw, emb none) :: branchPathEdges r (fun v => emb (some (.inr v))) (emb none) y

lemma branchU_isUnate (f : VS → (Fin 5 → ℝ)) (s : Shape) (emb : Node s → VS) (pw : VS) :
    IsUnate (edgeWord f pw (emb (Node.root s))) (branchU f s emb pw) := by
  cases s with
  | leaf =>
    intro x hx i hxi; rw [branchU, mem_singleton] at hx; subst hx; exact absurd rfl hxi
  | node l r =>
    exact isUnate_unateHull _ _

lemma mem_branchU_iff (f : VS → (Fin 5 → ℝ)) : ∀ (s : Shape) (emb : Node s → VS) (pw : VS) (z : Q5),
    z ∈ branchU f s emb pw ↔ ∃ x : LeafType s, ∀ i : Fin 5,
      (∀ w ∈ branchPathWords f s emb pw x, w i = edgeWord f pw (emb (Node.root s)) i) →
      z i = edgeWord f pw (emb (Node.root s)) i
  | .leaf, emb, pw, z => by
      simp only [branchU, mem_singleton, branchPathWords, List.mem_singleton, forall_eq, Node.root]
      constructor
      · rintro rfl; exact ⟨(), fun _ _ => rfl⟩
      · rintro ⟨⟨⟩, h⟩; funext i; exact h i fun w hw => by simp only [branchPathWords, List.mem_singleton] at hw; rw [hw]
  | .node l r, emb, pw, z => by
      simp only [branchU, unateHull, mem_filter, mem_univ, true_and, mem_union, Node.root]
      constructor
      · rintro ⟨y, hy | hy, hya⟩
        · obtain ⟨x, hx⟩ := (mem_branchU_iff f l (fun u => emb (some (.inl u))) (emb none) y).mp hy
          refine ⟨.inl x, fun i hi => hya i ?_⟩
          have ha_eq : edgeWord f (emb none) (emb (some (.inl (Node.root l)))) i =
              edgeWord f pw (emb none) i := by
            apply hi; simp only [branchPathWords, List.mem_cons]; right
            cases l with | leaf => cases x; simp [branchPathWords, Node.root] | node _ _ => cases x <;> simp [branchPathWords, Node.root]
          exact (hx i fun w hw => (hi w (List.mem_cons_of_mem _ hw)).trans ha_eq.symm).trans ha_eq
        · obtain ⟨x, hx⟩ := (mem_branchU_iff f r (fun v => emb (some (.inr v))) (emb none) y).mp hy
          refine ⟨.inr x, fun i hi => hya i ?_⟩
          have ha_eq : edgeWord f (emb none) (emb (some (.inr (Node.root r)))) i =
              edgeWord f pw (emb none) i := by
            apply hi; simp only [branchPathWords, List.mem_cons]; right
            cases r with | leaf => cases x; simp [branchPathWords, Node.root] | node _ _ => cases x <;> simp [branchPathWords, Node.root]
          exact (hx i fun w hw => (hi w (List.mem_cons_of_mem _ hw)).trans ha_eq.symm).trans ha_eq
      · rintro ⟨x | x, hx⟩
        · let a := edgeWord f pw (emb none)
          let al := edgeWord f (emb none) (emb (some (.inl (Node.root l))))
          let y : Q5 := fun i =>
            if ∀ w ∈ branchPathWords f l (fun u => emb (some (.inl u))) (emb none) x, w i = al i
            then al i else z i
          have hy : y ∈ branchU f l (fun u => emb (some (.inl u))) (emb none) :=
            (mem_branchU_iff f l _ _ y).mpr ⟨x, fun i hi => by change (if _ then al i else z i) = al i; exact if_pos hi⟩
          refine ⟨y, Or.inl hy, fun i hyi => ?_⟩
          by_cases hcond : ∀ w ∈ branchPathWords f l (fun u => emb (some (.inl u))) (emb none) x, w i = al i
          · have hal_eq : al i = a i := by change (if _ then al i else z i) = a i at hyi; rwa [if_pos hcond] at hyi
            exact hx i fun w hw => by
              simp only [branchPathWords, List.mem_cons] at hw
              rcases hw with rfl | hw
              · rfl
              · exact (hcond w hw).trans hal_eq
          · simpa [y, hcond] using hyi
        · let a := edgeWord f pw (emb none)
          let ar := edgeWord f (emb none) (emb (some (.inr (Node.root r))))
          let y : Q5 := fun i =>
            if ∀ w ∈ branchPathWords f r (fun v => emb (some (.inr v))) (emb none) x, w i = ar i
            then ar i else z i
          have hy : y ∈ branchU f r (fun v => emb (some (.inr v))) (emb none) :=
            (mem_branchU_iff f r _ _ y).mpr ⟨x, fun i hi => by change (if _ then ar i else z i) = ar i; exact if_pos hi⟩
          refine ⟨y, Or.inr hy, fun i hyi => ?_⟩
          by_cases hcond : ∀ w ∈ branchPathWords f r (fun v => emb (some (.inr v))) (emb none) x, w i = ar i
          · have har_eq : ar i = a i := by change (if _ then ar i else z i) = a i at hyi; rwa [if_pos hcond] at hyi
            exact hx i fun w hw => by
              simp only [branchPathWords, List.mem_cons] at hw
              rcases hw with rfl | hw
              · rfl
              · exact (hcond w hw).trans har_eq
          · simpa [y, hcond] using hyi

/-- Valid embedding of a subtree into `VS` attached below `pw`. -/
structure ValidEmb (s : Shape) (emb : Node s → VS) (pw : VS) : Prop where
  par_root : vsParent? (emb (Node.root s)) = some pw
  par_step : ∀ u p : Node s, u.parent? = some p → vsParent? (emb u) = some (emb p)
  inj : Function.Injective emb

lemma branchPath_len_depth : ∀ {s : Shape} {emb : Node s → VS} {pw : VS} (he : ValidEmb s emb pw)
    (x : LeafType s), (branchPathEdges s emb pw x).length = (leafToNode x).depth + 1
  | .leaf, _, _, _, () => rfl
  | .node l _, emb, pw, he, .inl x => by
      have he' : ValidEmb l (fun u => emb (some (.inl u))) (emb none) :=
        ⟨he.par_step (some (.inl (Node.root l))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
         fun u p h => he.par_step (some (.inl u)) (some (.inl p)) (by simp [Node.parent?, h]),
         fun u v h => by have := he.inj h; cases this; rfl⟩
      simp only [branchPathEdges, List.length_cons, leafToNode, Node.depth]
      rw [branchPath_len_depth he' x]
  | .node _ r, emb, pw, he, .inr y => by
      have he' : ValidEmb r (fun v => emb (some (.inr v))) (emb none) :=
        ⟨he.par_step (some (.inr (Node.root r))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
         fun u p h => he.par_step (some (.inr u)) (some (.inr p)) (by simp [Node.parent?, h]),
         fun u v h => by have := he.inj h; cases this; rfl⟩
      simp only [branchPathEdges, List.length_cons, leafToNode, Node.depth]
      rw [branchPath_len_depth he' y]

lemma branchPath_map_edgeWord (f : VS → (Fin 5 → ℝ)) :
    ∀ (s : Shape) (emb : Node s → VS) (pw : VS) (x : LeafType s),
      (branchPathEdges s emb pw x).map (fun e => edgeWord f e.1 e.2) =
      branchPathWords f s emb pw x
  | .leaf, _, _, () => rfl
  | .node l _, emb, pw, .inl x => by
      simp only [branchPathEdges, branchPathWords, List.map_cons]
      rw [branchPath_map_edgeWord f l]
  | .node _ r, emb, pw, .inr y => by
      simp only [branchPathEdges, branchPathWords, List.map_cons]
      rw [branchPath_map_edgeWord f r]

lemma validEmb_depth_gt : ∀ {s : Shape} {emb : Node s → VS} {pw : VS} (he : ValidEmb s emb pw)
    (u : Node s), vsDepth (emb u) = vsDepth pw + u.depth + 1 := by
  intro s emb pw he u
  suffices ∀ d : ℕ, ∀ v : Node s, v.depth = d → vsDepth (emb v) = vsDepth pw + d + 1 from this _ u rfl
  intro d; induction d with
  | zero =>
    intro v hv; rw [(node_depth_zero_iff v).mp hv]
    have := vs_parent_depth _ _ he.par_root; omega
  | succ k ih =>
    intro v hv
    cases hp : v.parent? with
    | none => have := (node_depth_zero_iff v).mpr ((node_parent_none_iff v).mp hp); omega
    | some p =>
      have hpd : p.depth = k := by have := node_parent_depth v p hp; omega
      have hvp := vs_parent_depth _ _ (he.par_step v p hp)
      have := ih p hpd; omega

lemma branchPath_walk : ∀ {s : Shape} {emb : Node s → VS} {pw : VS} (he : ValidEmb s emb pw)
    (x : LeafType s),
    ∃ w : GS.Walk pw (emb (leafToNode x)),
      w.length = (branchPathEdges s emb pw x).length ∧
      (∀ v ∈ w.support, v = pw ∨ ∃ u : Node s, v = emb u) ∧
      (∀ t (ht : t < (branchPathEdges s emb pw x).length),
        let e := (branchPathEdges s emb pw x)[t]
        w.getVert t = e.1 ∧ w.getVert (t + 1) = e.2) ∧
      w.IsPath
  | .leaf, emb, pw, he, () => by
      have hadj : GS.Adj pw (emb ()) := Or.inr he.par_root
      refine ⟨.cons hadj .nil, rfl, fun v hv => by
          change v ∈ pw :: [emb ()] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          exact hv.elim Or.inl (fun h => Or.inr ⟨(), h⟩),
        fun t ht => by
          have : t = 0 := by simp only [branchPathEdges, List.length_singleton] at ht; omega
          subst this; exact ⟨rfl, rfl⟩, ?_⟩
      refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil fun h => ?_
      exact hadj.ne (List.mem_singleton.mp h)
  | .node l _, emb, pw, he, .inl x => by
      have he' : ValidEmb l (fun u => emb (some (.inl u))) (emb none) :=
        ⟨he.par_step (some (.inl (Node.root l))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
         fun u p h => he.par_step (some (.inl u)) (some (.inl p)) (by simp [Node.parent?, h]),
         fun u v h => by have := he.inj h; cases this; rfl⟩
      obtain ⟨w', hl', hsup', hgv', hp'⟩ := branchPath_walk he' x
      have hadj : GS.Adj pw (emb none) := Or.inr he.par_root
      have hpw_not : pw ∉ w'.support := by
        intro hm; rcases hsup' pw hm with h | ⟨u, hu⟩
        · exact hadj.ne h
        · have hd1 := validEmb_depth_gt he (some (.inl u)); have h1 := hd1; rw [← hu] at h1; omega
      refine ⟨.cons hadj w', by change w'.length + 1 = _ + 1; exact congrArg (· + 1) hl', fun v hv => ?_, fun t ht => ?_,
        SimpleGraph.Walk.IsPath.cons hp' hpw_not⟩
      · change v ∈ pw :: w'.support at hv
        rw [List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact Or.inl rfl
        · rcases hsup' v hv' with rfl | ⟨u, rfl⟩
          · exact Or.inr ⟨none, rfl⟩
          · exact Or.inr ⟨some (.inl u), rfl⟩
      · cases t with
        | zero => exact ⟨rfl, by change w'.getVert 0 = emb none; exact w'.getVert_zero⟩
        | succ m =>
          have hm : m < (branchPathEdges l (fun u => emb (some (.inl u))) (emb none) x).length := by
            simp [branchPathEdges] at ht; omega
          exact hgv' m hm
  | .node _ r, emb, pw, he, .inr y => by
      have he' : ValidEmb r (fun v => emb (some (.inr v))) (emb none) :=
        ⟨he.par_step (some (.inr (Node.root r))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
         fun u p h => he.par_step (some (.inr u)) (some (.inr p)) (by simp [Node.parent?, h]),
         fun u v h => by have := he.inj h; cases this; rfl⟩
      obtain ⟨w', hl', hsup', hgv', hp'⟩ := branchPath_walk he' y
      have hadj : GS.Adj pw (emb none) := Or.inr he.par_root
      have hpw_not : pw ∉ w'.support := by
        intro hm; rcases hsup' pw hm with h | ⟨u, hu⟩
        · exact hadj.ne h
        · have hd1 := validEmb_depth_gt he (some (.inr u)); have h1 := hd1; rw [← hu] at h1; omega
      refine ⟨.cons hadj w', by change w'.length + 1 = _ + 1; exact congrArg (· + 1) hl', fun v hv => ?_, fun t ht => ?_,
        SimpleGraph.Walk.IsPath.cons hp' hpw_not⟩
      · change v ∈ pw :: w'.support at hv
        rw [List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact Or.inl rfl
        · rcases hsup' v hv' with rfl | ⟨u, rfl⟩
          · exact Or.inr ⟨none, rfl⟩
          · exact Or.inr ⟨some (.inr u), rfl⟩
      · cases t with
        | zero => exact ⟨rfl, by change w'.getVert 0 = emb none; exact w'.getVert_zero⟩
        | succ m =>
          have hm : m < (branchPathEdges r (fun v => emb (some (.inr v))) (emb none) y).length := by
            simp [branchPathEdges] at ht; omega
          exact hgv' m hm

lemma branches_disjoint (f : VS → (Fin 5 → ℝ))
    (hf : ∀ u v : VS, dist (f u) (f v) = (GS.dist u v : ℝ))
    {s₁ s₂ : Shape} {emb₁ : Node s₁ → VS} {emb₂ : Node s₂ → VS} {pw : VS}
    (he₁ : ValidEmb s₁ emb₁ pw) (he₂ : ValidEmb s₂ emb₂ pw)
    (hsep : ∀ u₁ u₂, emb₁ u₁ ≠ emb₂ u₂) :
    Disjoint (branchU f s₁ emb₁ pw) (branchU f s₂ emb₂ pw) := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  obtain ⟨x₁, hx₁⟩ := (mem_branchU_iff f s₁ emb₁ pw z).mp hz1
  obtain ⟨x₂, hx₂⟩ := (mem_branchU_iff f s₂ emb₂ pw z).mp hz2
  obtain ⟨w₁, hl₁, hsup₁, hgv₁, hp₁⟩ := branchPath_walk he₁ x₁
  obtain ⟨w₂, hl₂, hsup₂, hgv₂, hp₂⟩ := branchPath_walk he₂ x₂
  let w : GS.Walk (emb₁ (leafToNode x₁)) (emb₂ (leafToNode x₂)) := w₁.reverse.append w₂
  have hwp : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨by rw [SimpleGraph.Walk.support_reverse]; exact hp₁.support_nodup.reverse.imp (fun h => h.symm),
      hp₂.support_nodup.tail, fun v hv1 v' hv2 hveq => ?_⟩
    subst hveq
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv1
    have hv2_s : v ∈ w₂.support := List.mem_of_mem_tail hv2
    rcases hsup₁ v hv1 with hpw1 | ⟨u₁, rfl⟩
    · rw [hpw1] at hv2
      have hnd : (pw :: w₂.support.tail).Nodup := by
        have h := hp₂.support_nodup
        rwa [SimpleGraph.Walk.support_eq_cons] at h
      exact (List.nodup_cons.mp hnd).1 hv2
    · rcases hsup₂ (emb₁ u₁) hv2_s with hpw | ⟨u₂, hu₂⟩
      · have := validEmb_depth_gt he₁ u₁; rw [hpw] at this; omega
      · exact False.elim (hsep u₁ u₂ hu₂)
  have hdist : GS.dist (emb₁ (leafToNode x₁)) (emb₂ (leafToNode x₂)) = w₁.length + w₂.length := by
    rw [GS_dist_of_isPath w hwp, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  have hfdist : dist (f (emb₁ (leafToNode x₁))) (f (emb₂ (leafToNode x₂))) =
      ((w₁.length + w₂.length : ℕ) : ℝ) := by rw [hf, hdist]
  -- Extract coordinate i achieving the sup distance!
  have hcoord : ∃ i : Fin 5, |f (emb₂ (leafToNode x₂)) i - f (emb₁ (leafToNode x₁)) i| =
      ((w₁.length + w₂.length : ℕ) : ℝ) := by
    have hle : ∀ i : Fin 5, |f (emb₂ (leafToNode x₂)) i - f (emb₁ (leafToNode x₁)) i| ≤
        ((w₁.length + w₂.length : ℕ) : ℝ) := fun i => by
      have := dist_le_pi_dist (f (emb₁ (leafToNode x₁))) (f (emb₂ (leafToNode x₂))) i
      rw [Real.dist_eq, abs_sub_comm] at this; exact this.trans (le_of_eq hfdist)
    by_contra hall; push Not at hall
    have hlt : ∀ i : Fin 5, dist (f (emb₁ (leafToNode x₁)) i) (f (emb₂ (leafToNode x₂)) i) <
        ((w₁.length + w₂.length : ℕ) : ℝ) := fun i => by
      rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_ne (hle i) (hall i)
    have hsup := (dist_pi_lt_iff (by
      have hpos : 0 < w₁.length + w₂.length := by rw [hl₁, branchPath_len_depth he₁]; omega
      exact Nat.cast_pos.mpr hpos)).mpr hlt
    linarith [hfdist]
  obtain ⟨i, hi⟩ := hcoord
  have hstep : ∀ t < w₁.length + w₂.length,
      |f (w.getVert (t + 1)) i - f (w.getVert t) i| ≤ 1 := fun t ht => by
    have hadj := w.adj_getVert_succ (by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; exact ht)
    have h1 := (dist_le_pi_dist (f (w.getVert t)) (f (w.getVert (t + 1))) i).trans (le_of_eq (hf _ _))
    rw [Real.dist_eq, abs_sub_comm, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h1; simpa using h1
  have h0 : w.getVert 0 = emb₁ (leafToNode x₁) := w.getVert_zero
  have hend : w.getVert (w₁.length + w₂.length) = emb₂ (leafToNode x₂) := by
    have := w.getVert_length
    rwa [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at this
  have hmono := real_steps_eq_of_abs_sum_eq (fun t => f (w.getVert t) i) hstep (by rw [h0, hend, hi])
  -- Get edge words on branch 1 (reversed!) and branch 2 (forward!)
  have he1_all : ∀ e ∈ branchPathEdges s₁ emb₁ pw x₁,
      (∀ t < w₁.length + w₂.length, f (w.getVert (t + 1)) i - f (w.getVert t) i = 1) →
        edgeWord f e.1 e.2 i = true := by
    intro e he hpos
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
    let t := w₁.length - 1 - idx
    have hge := hgv₁ idx hidx
    have hv_t : w.getVert t = e.2 := by
      rw [SimpleGraph.Walk.getVert_append', if_pos (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse, show w₁.length - t = idx + 1 by omega, hge.2, heq]
    have hv_t1 : w.getVert (t + 1) = e.1 := by
      rw [SimpleGraph.Walk.getVert_append', if_pos (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse, show w₁.length - (t + 1) = idx by omega, hge.1, heq]
    have := hpos t (by omega); rw [hv_t, hv_t1] at this
    simp [edgeWord]; linarith
  have he1_neg : ∀ e ∈ branchPathEdges s₁ emb₁ pw x₁,
      (∀ t < w₁.length + w₂.length, f (w.getVert (t + 1)) i - f (w.getVert t) i = -1) →
        edgeWord f e.1 e.2 i = false := by
    intro e he hneg
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
    let t := w₁.length - 1 - idx
    have hge := hgv₁ idx hidx
    have hv_t : w.getVert t = e.2 := by
      rw [SimpleGraph.Walk.getVert_append', if_pos (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse, show w₁.length - t = idx + 1 by omega, hge.2, heq]
    have hv_t1 : w.getVert (t + 1) = e.1 := by
      rw [SimpleGraph.Walk.getVert_append', if_pos (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse, show w₁.length - (t + 1) = idx by omega, hge.1, heq]
    have := hneg t (by omega); rw [hv_t, hv_t1] at this
    simp [edgeWord]; linarith
  have he2_all : ∀ e ∈ branchPathEdges s₂ emb₂ pw x₂,
      (∀ t < w₁.length + w₂.length, f (w.getVert (t + 1)) i - f (w.getVert t) i = 1) →
        edgeWord f e.1 e.2 i = false := by
    intro e he hpos
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
    let t := w₁.length + idx
    have hge := hgv₂ idx hidx
    have hv_t : w.getVert t = e.1 := by
      rw [SimpleGraph.Walk.getVert_append, if_neg (by rw [SimpleGraph.Walk.length_reverse]; omega),
          show t - w₁.reverse.length = idx by rw [SimpleGraph.Walk.length_reverse]; omega, hge.1, heq]
    have hv_t1 : w.getVert (t + 1) = e.2 := by
      rw [SimpleGraph.Walk.getVert_append, if_neg (by rw [SimpleGraph.Walk.length_reverse]; omega),
          show t + 1 - w₁.reverse.length = idx + 1 by rw [SimpleGraph.Walk.length_reverse]; omega, hge.2, heq]
    have := hpos t (by omega); rw [hv_t, hv_t1] at this
    simp [edgeWord]; linarith
  have he2_neg : ∀ e ∈ branchPathEdges s₂ emb₂ pw x₂,
      (∀ t < w₁.length + w₂.length, f (w.getVert (t + 1)) i - f (w.getVert t) i = -1) →
        edgeWord f e.1 e.2 i = true := by
    intro e he hneg
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp he
    let t := w₁.length + idx
    have hge := hgv₂ idx hidx
    have hv_t : w.getVert t = e.1 := by
      rw [SimpleGraph.Walk.getVert_append, if_neg (by rw [SimpleGraph.Walk.length_reverse]; omega),
          show t - w₁.reverse.length = idx by rw [SimpleGraph.Walk.length_reverse]; omega, hge.1, heq]
    have hv_t1 : w.getVert (t + 1) = e.2 := by
      rw [SimpleGraph.Walk.getVert_append, if_neg (by rw [SimpleGraph.Walk.length_reverse]; omega),
          show t + 1 - w₁.reverse.length = idx + 1 by rw [SimpleGraph.Walk.length_reverse]; omega, hge.2, heq]
    have := hneg t (by omega); rw [hv_t, hv_t1] at this
    simp [edgeWord]; linarith
  have hr1_mem : (pw, emb₁ (Node.root s₁)) ∈ branchPathEdges s₁ emb₁ pw x₁ := by
    cases s₁ <;> cases x₁ <;> simp [branchPathEdges, Node.root]
  have hr2_mem : (pw, emb₂ (Node.root s₂)) ∈ branchPathEdges s₂ emb₂ pw x₂ := by
    cases s₂ <;> cases x₂ <;> simp [branchPathEdges, Node.root]
  rcases hmono with hpos | hneg
  · have h1 := hx₁ i fun w' hw' => by
      rw [← branchPath_map_edgeWord f] at hw'; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw'
      rw [he1_all e he hpos, he1_all _ hr1_mem hpos]
    have h2 := hx₂ i fun w' hw' => by
      rw [← branchPath_map_edgeWord f] at hw'; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw'
      rw [he2_all e he hpos, he2_all _ hr2_mem hpos]
    rw [he1_all _ hr1_mem hpos] at h1; rw [he2_all _ hr2_mem hpos] at h2
    rw [h1] at h2; cases h2
  · have h1 := hx₁ i fun w' hw' => by
      rw [← branchPath_map_edgeWord f] at hw'; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw'
      rw [he1_neg e he hneg, he1_neg _ hr1_mem hneg]
    have h2 := hx₂ i fun w' hw' => by
      rw [← branchPath_map_edgeWord f] at hw'; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw'
      rw [he2_neg e he hneg, he2_neg _ hr2_mem hneg]
    rw [he1_neg _ hr1_mem hneg] at h1; rw [he2_neg _ hr2_mem hneg] at h2
    rw [h1] at h2; cases h2

lemma branchU_card_ge (f : VS → (Fin 5 → ℝ))
    (hf : ∀ u v : VS, dist (f u) (f v) = (GS.dist u v : ℝ)) :
    ∀ (s : Shape) (emb : Node s → VS) (pw : VS), ValidEmb s emb pw →
      s.leaves ≤ (branchU f s emb pw).card
  | .leaf, _, _, _ => by simp [branchU, Shape.leaves]
  | .node l r, emb, pw, he => by
      have hel : ValidEmb l (fun u => emb (some (.inl u))) (emb none) :=
        ⟨he.par_step (some (.inl (Node.root l))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
         fun u p h => he.par_step (some (.inl u)) (some (.inl p)) (by simp [Node.parent?, h]),
         fun u v h => by have := he.inj h; cases this; rfl⟩
      have her : ValidEmb r (fun v => emb (some (.inr v))) (emb none) :=
        ⟨he.par_step (some (.inr (Node.root r))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
         fun u p h => he.par_step (some (.inr u)) (some (.inr p)) (by simp [Node.parent?, h]),
         fun u v h => by have := he.inj h; cases this; rfl⟩
      have hd := branches_disjoint f hf hel her fun u v h => by have := he.inj h; cases this
      have h1 := branchU_card_ge f hf l _ _ hel
      have h2 := branchU_card_ge f hf r _ _ her
      calc (Shape.node l r).leaves = l.leaves + r.leaves := rfl
        _ ≤ (branchU f l _ _).card + (branchU f r _ _).card := add_le_add h1 h2
        _ = (branchU f l _ _ ∪ branchU f r _ _).card := (card_union_of_disjoint hd).symm
        _ ≤ (branchU f (.node l r) emb pw).card := card_le_card (subset_unateHull _ _)

lemma branchU_tight_split (f : VS → (Fin 5 → ℝ))
    (hf : ∀ u v : VS, dist (f u) (f v) = (GS.dist u v : ℝ))
    {l r : Shape} {emb : Node (.node l r) → VS} {pw : VS} (he : ValidEmb (.node l r) emb pw)
    (ht : (branchU f (.node l r) emb pw).card = l.leaves + r.leaves) :
    let U₁ := branchU f l (fun u => emb (some (.inl u))) (emb none)
    let U₂ := branchU f r (fun v => emb (some (.inr v))) (emb none)
    U₁.card = l.leaves ∧ U₂.card = r.leaves ∧ Disjoint U₁ U₂ ∧
    branchU f (.node l r) emb pw = U₁ ∪ U₂ ∧
    ValidEmb l (fun u => emb (some (.inl u))) (emb none) ∧
    ValidEmb r (fun v => emb (some (.inr v))) (emb none) := by
  have hel : ValidEmb l (fun u => emb (some (.inl u))) (emb none) :=
    ⟨he.par_step (some (.inl (Node.root l))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
     fun u p h => he.par_step (some (.inl u)) (some (.inl p)) (by simp [Node.parent?, h]),
     fun u v h => by have := he.inj h; cases this; rfl⟩
  have her : ValidEmb r (fun v => emb (some (.inr v))) (emb none) :=
    ⟨he.par_step (some (.inr (Node.root r))) none (by simp [Node.parent?, (node_parent_none_iff _).mpr rfl]),
     fun u p h => he.par_step (some (.inr u)) (some (.inr p)) (by simp [Node.parent?, h]),
     fun u v h => by have := he.inj h; cases this; rfl⟩
  have hd := branches_disjoint f hf hel her fun u v h => by have := he.inj h; cases this
  have h1 := branchU_card_ge f hf l _ _ hel
  have h2 := branchU_card_ge f hf r _ _ her
  have hsub : branchU f l (fun u => emb (some (.inl u))) (emb none) ∪
      branchU f r (fun v => emb (some (.inr v))) (emb none) ⊆ branchU f (.node l r) emb pw :=
    subset_unateHull _ _
  have hcu := card_le_card hsub
  rw [card_union_of_disjoint hd] at hcu
  have heq1 : (branchU f l (fun u => emb (some (.inl u))) (emb none)).card = l.leaves := by omega
  have heq2 : (branchU f r (fun v => emb (some (.inr v))) (emb none)).card = r.leaves := by omega
  have hequ : branchU f (.node l r) emb pw = branchU f l (fun u => emb (some (.inl u))) (emb none) ∪
      branchU f r (fun v => emb (some (.inr v))) (emb none) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hd, heq1, heq2, ht])).symm
  exact ⟨heq1, heq2, hd, hequ, hel, her⟩

lemma branch_F_face (f : VS → (Fin 5 → ℝ))
    (hf : ∀ u v : VS, dist (f u) (f v) = (GS.dist u v : ℝ))
    {emb : Node sF → VS} {pw : VS} (he : ValidEmb sF emb pw)
    (ht : (branchU f sF emb pw).card = 4) :
    ∃ IF : Finset (Fin 5), IF.card = 2 ∧
      branchU f sF emb pw = faceThrough (edgeWord f pw (emb none)) IF := by
  have h0 := branchU_tight_split f hf he ht
  have hl := branchU_tight_split f hf h0.2.2.2.2.1 h0.1
  have hr := branchU_tight_split f hf h0.2.2.2.2.2 h0.2.1
  have hfl := branch_1_has_face hl.2.2.1 (rfl : branchU f (Shape.leaf.node Shape.leaf) (fun u => emb (some (.inl u))) (emb none) = _) (mem_singleton_self _) (mem_singleton_self _)
  have hfr := branch_1_has_face hr.2.2.1 (rfl : branchU f (Shape.leaf.node Shape.leaf) (fun v => emb (some (.inr v))) (emb none) = _) (mem_singleton_self _) (mem_singleton_self _)
  obtain ⟨IF, hIF, hsub⟩ := perfect_2_has_face h0.2.2.1 (rfl : branchU f sF emb pw = _) hfl hfr
  exact ⟨IF, hIF, (Finset.eq_of_subset_of_card_le hsub (by rw [card_faceThrough, hIF, ht]; norm_num)).symm⟩

lemma no_isometry_GS (f : VS → (Fin 5 → ℝ))
    (hf : ∀ u v : VS, dist (f u) (f v) = (GS.dist u v : ℝ)) : False := by
  have heF : ValidEmb sF (fun u => some (.inl u)) none :=
    ⟨by simp [vsParent?, (node_parent_none_iff (Node.root sF)).mpr rfl],
     fun u p h => by simp [vsParent?, h], fun _ _ h => by cases h; rfl⟩
  have heA : ValidEmb sA (fun u => some (.inr (.inl u))) none :=
    ⟨by simp [vsParent?, (node_parent_none_iff (Node.root sA)).mpr rfl],
     fun u p h => by simp [vsParent?, h], fun _ _ h => by cases h; rfl⟩
  have heB : ValidEmb sB (fun u => some (.inr (.inr u))) none :=
    ⟨by simp [vsParent?, (node_parent_none_iff (Node.root sB)).mpr rfl],
     fun u p h => by simp [vsParent?, h], fun _ _ h => by cases h; rfl⟩
  let UF := branchU f sF (fun u => some (.inl u)) none
  let UA := branchU f sA (fun u => some (.inr (.inl u))) none
  let UB := branchU f sB (fun u => some (.inr (.inr u))) none
  have hFA := branches_disjoint f hf heF heA fun _ _ h => by cases h
  have hFB := branches_disjoint f hf heF heB fun _ _ h => by cases h
  have hAB := branches_disjoint f hf heA heB fun _ _ h => by cases h
  have hgF : 4 ≤ UF.card := branchU_card_ge f hf sF _ _ heF
  have hgA : 13 ≤ UA.card := branchU_card_ge f hf sA _ _ heA
  have hgB : 15 ≤ UB.card := branchU_card_ge f hf sB _ _ heB
  have htot : UF.card + UA.card + UB.card ≤ 32 := by
    have h1 : (UF ∪ UA ∪ UB).card ≤ 32 := (card_le_univ _).trans (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num)
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hFB, hAB⟩),
        card_union_of_disjoint hFA] at h1
    exact h1
  have hcF : UF.card = 4 := by omega
  have hcA : UA.card = 13 := by omega
  have hcB : UB.card = 15 := by omega
  have hun : UF ∪ UA ∪ UB = univ :=
    Finset.eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hFB, hAB⟩),
          card_union_of_disjoint hFA, hcF, hcA, hcB]; norm_num)
  obtain ⟨IF, hIF, hFface⟩ := branch_F_face f hf heF hcF
  -- Decompose A = (H ∪ P) ∪ E
  have hA_sp := branchU_tight_split f hf heA hcA
  have hPH_sp := branchU_tight_split f hf hA_sp.2.2.2.2.2 hA_sp.2.1
  have hH_sp := branchU_tight_split f hf hPH_sp.2.2.2.2.2 hPH_sp.2.1
  have hEF_sp := branchU_tight_split f hf hH_sp.2.2.2.2.2 hH_sp.2.1
  obtain ⟨I_AF, hI_AF, hAF_face⟩ := branch_F_face f hf hEF_sp.2.2.2.2.2 hEF_sp.2.1
  let eA : Node sA → VS := fun u => some (.inr (.inl u))
  let pPH : VS := eA none
  let ePH : Node (.node sP sH) → VS := fun u => eA (some (.inr u))
  let eAE : Node sE → VS := fun u => eA (some (.inl u))
  let pH : VS := ePH none
  let eP : Node sP → VS := fun u => ePH (some (.inl u))
  let eH : Node sH → VS := fun u => ePH (some (.inr u))
  let pEF : VS := eH none
  let eHE : Node sE → VS := fun u => eH (some (.inl u))
  let eEF : Node (.node sE sF) → VS := fun u => eH (some (.inr u))
  let pAF : VS := eEF none
  let eAFE : Node sE → VS := fun u => eEF (some (.inl u))
  let eAF : Node sF → VS := fun u => eEF (some (.inr u))
  let r6 : Q5 := edgeWord f pEF pAF
  let rH : Q5 := edgeWord f pH (eH none)
  let rAF : Q5 := edgeWord f pAF (eAF none)
  let rAFE : Q5 := edgeWord f pAF (eAFE none)
  let rHE : Q5 := edgeWord f pEF (eHE none)
  have hrefl_u : ∀ (r0 r : Q5) (S : Finset Q5), IsUnate r S → IsUnate (refl r0 r) (S.image (refl r0)) := by
    intro r0 r S hu; rw [isUnate_iff_isDown_refl]
    have : (S.image (refl r0)).image (refl (refl r0 r)) = S.image (refl r) := by
      ext z; simp only [mem_image_refl]; convert Iff.rfl using 2; funext i; simp only [refl]
      cases r0 i <;> cases r i <;> cases z i <;> rfl
    rw [this]; exact (isUnate_iff_isDown_refl r S).mp hu
  let U_AE := branchU f sE eAE pPH
  let U_PH := branchU f (.node sP sH) ePH pPH
  let U_P := branchU f sP eP pH
  let U_H := branchU f sH eH pH
  let U_HE := branchU f sE eHE pEF
  let U_EF := branchU f (.node sE sF) eEF pEF
  let U_AFE := branchU f sE eAFE pAF
  let U_AF := branchU f sF eAF pAF
  have hEF_6 : ∃ a b1 c : Fin 5, a ≠ b1 ∧ a ≠ c ∧ b1 ≠ c ∧
      U_EF.image (refl r6) = {zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} := by
    have hd6 : IsDown (U_EF.image (refl r6)) := (isUnate_iff_isDown_refl r6 U_EF).mp (branchU_isUnate f (.node sE sF) eEF pEF)
    have hdisj6 : Disjoint (U_AF.image (refl r6)) (U_AFE.image (refl r6)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hEF_sp.2.2.1 ((mem_image_refl ..).mp h2) ((mem_image_refl ..).mp h1)
    have hAF_eq : U_AF = faceThrough rAF I_AF := hAF_face
    rw [hAF_eq, faceThrough_image_refl] at hdisj6
    have hun6 : U_EF.image (refl r6) = faceThrough (refl r6 rAF) I_AF ∪ U_AFE.image (refl r6) := by
      have h1 : U_EF = U_AFE ∪ U_AF := hEF_sp.2.2.2.1
      rw [h1, image_union, hAF_eq, faceThrough_image_refl, union_comm]
    have hEu6 : IsUnate (refl r6 rAFE) (U_AFE.image (refl r6)) :=
      hrefl_u r6 rAFE U_AFE (branchU_isUnate f sE eAFE pAF)
    exact @small_face_6_shape (U_EF.image (refl r6)) (faceThrough (refl r6 rAF) I_AF) (U_AFE.image (refl r6)) (refl r6 rAF) (refl r6 rAFE) I_AF hd6 (by rw [card_image_refl]; exact hH_sp.2.1) hI_AF hdisj6 hun6 hEu6 (by rw [card_image_refl]; exact hEF_sp.1)
  let H_norm := U_H.image (refl rH)
  have hH_sh : (∃ I : Finset (Fin 5), I.card = 3 ∧ H_norm = faceThrough zero5 I) ∨
      (∃ a b1 c d x : Fin 5, a ≠ b1 ∧ a ≠ c ∧ a ≠ d ∧ b1 ≠ c ∧ b1 ≠ d ∧ c ≠ d ∧
        (x = a ∨ x = b1 ∨ x = c) ∧
        H_norm = {zero5, single5 a, single5 b1, single5 c, single5 d, pair5 a b1, pair5 a c, pair5 d x}) := by
    have hdH : IsDown H_norm := (isUnate_iff_isDown_refl rH U_H).mp (branchU_isUnate f sH eH pH)
    have hdisjH : Disjoint (U_EF.image (refl rH)) (U_HE.image (refl rH)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hH_sp.2.2.1 ((mem_image_refl ..).mp h2) ((mem_image_refl ..).mp h1)
    have hunH : H_norm = U_EF.image (refl rH) ∪ U_HE.image (refl rH) := by
      have h1 : U_H = U_HE ∪ U_EF := hH_sp.2.2.2.1
      change U_H.image (refl rH) = _
      rw [h1, image_union, union_comm]
    obtain ⟨a, b1, c, hab, hac, hbc, hI6⟩ := hEF_6
    have hS6s' : ∃ a b1 c : Fin 5, a ≠ b1 ∧ a ≠ c ∧ b1 ≠ c ∧
        (U_EF.image (refl rH)).image (refl (refl rH r6)) =
          {zero5, single5 a, single5 b1, single5 c, pair5 a b1, pair5 a c} := by
      refine ⟨a, b1, c, hab, hac, hbc, ?_⟩
      convert hI6 using 1; ext z; simp only [mem_image_refl]
      convert Iff.rfl using 2; funext i; simp only [refl]
      cases rH i <;> cases r6 i <;> cases z i <;> rfl
    exact branch_8_down_shape hdH (by rw [card_image_refl]; exact hPH_sp.2.1) hdisjH hunH
      (hrefl_u rH r6 U_EF (branchU_isUnate f (.node sE sF) eEF pEF)) (by rw [card_image_refl]; exact hH_sp.2.1)
      hS6s' (hrefl_u rH rHE U_HE (branchU_isUnate f sE eHE pEF)) (by rw [card_image_refl]; exact hH_sp.1)
  have hH_md : H8_minDeg2 U_H := branch_8_minDeg2 (branchU_isUnate f sH eH pH) hPH_sp.2.1 hH_sh
  have hA_valid : ValidACounts (minCount UA) :=
    branch_13_counts (branchU_isUnate f sA eA none) hcA hPH_sp.2.2.1.symm
      (by have h2 : U_PH = U_P ∪ U_H := hPH_sp.2.2.2.1; rw [union_comm U_H U_P, ← h2]; exact hA_sp.2.2.1.symm)
      (by have h1 : UA = U_AE ∪ U_PH := hA_sp.2.2.2.1
          have h2 : U_PH = U_P ∪ U_H := hPH_sp.2.2.2.1
          rw [h1, h2, union_comm U_P U_H, union_comm U_AE (U_H ∪ U_P)])
      (branchU_isUnate f sH eH pH) hPH_sp.2.1 hH_md hH_sh
      (branchU_isUnate f sP eP pH) hPH_sp.1
      (branchU_isUnate f sE eAE pPH) hA_sp.1
      (Or.inr ⟨edgeWord f pPH pH, by
        have h1 := branchU_isUnate f (.node sP sH) ePH pPH
        have h2 : branchU f (.node sP sH) ePH pPH = U_P ∪ U_H := hPH_sp.2.2.2.1
        rw [h2, union_comm] at h1; exact h1⟩)
  -- Decompose B = (C13 = (C5 ∪ (C4 ∪ F))) ∪ E
  let eB : Node sB → VS := fun u => some (.inr (.inr u))
  let pC13 : VS := eB none
  let eBE : Node sE → VS := fun u => eB (some (.inl u))
  let eC13 : Node (.node sC5 (.node sC4 sF)) → VS := fun u => eB (some (.inr u))
  let p8 : VS := eC13 none
  let eC5 : Node sC5 → VS := fun u => eC13 (some (.inl u))
  let e8 : Node (.node sC4 sF) → VS := fun u => eC13 (some (.inr u))
  let pBF : VS := e8 none
  let eC4 : Node sC4 → VS := fun u => e8 (some (.inl u))
  let eBF : Node sF → VS := fun u => e8 (some (.inr u))
  let U_BE := branchU f sE eBE pC13
  let U_C13 := branchU f (.node sC5 (.node sC4 sF)) eC13 pC13
  let U_C5 := branchU f sC5 eC5 p8
  let U_8 := branchU f (.node sC4 sF) e8 p8
  let U_C4 := branchU f sC4 eC4 pBF
  let U_BF := branchU f sF eBF pBF
  have hB_sp := branchU_tight_split f hf heB hcB
  have hC13_sp := branchU_tight_split f hf hB_sp.2.2.2.2.2 hB_sp.2.1
  have h8_sp := branchU_tight_split f hf hC13_sp.2.2.2.2.2 hC13_sp.2.1
  obtain ⟨I_BF, hI_BF, hBF_face⟩ := branch_F_face f hf h8_sp.2.2.2.2.2 h8_sp.2.1
  obtain ⟨I_8, hI_8, h8_face⟩ := f8_is_face3 (branchU_isUnate f (.node sC4 sF) e8 p8) hC13_sp.2.1
    h8_sp.2.2.1 (by have h1 : branchU f (.node sC4 sF) e8 p8 = U_C4 ∪ U_BF := h8_sp.2.2.2.1; rw [h1, union_comm]) hI_BF hBF_face
    (branchU_isUnate f sC4 eC4 pBF) h8_sp.1
  have hB_valid : ValidBCounts (minCount UB) :=
    branch_15_counts (branchU_isUnate f sB eB none) hcB hB_sp.2.2.1.symm
      (by have h1 : UB = U_BE ∪ U_C13 := hB_sp.2.2.2.1; rw [h1, union_comm])
      (branchU_isUnate f (.node sC5 (.node sC4 sF)) eC13 pC13) hB_sp.2.1
      hC13_sp.2.2.1.symm (by have h1 : branchU f (.node sC5 (.node sC4 sF)) eC13 pC13 = U_C5 ∪ U_8 := hC13_sp.2.2.2.1; rw [h1, union_comm])
      hI_8 h8_face (branchU_isUnate f sC5 eC5 p8) hC13_sp.1
      (branchU_isUnate f sE eBE pC13) hB_sp.1
  exact no_five_partition hFA hFB hAB hun hcF hcA hcB hIF hFface hA_valid hB_valid

end Arxiv200200062Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2002_00062_c2.main) := by
  intro h
  obtain ⟨f, hf⟩ := h 5 Arxiv200200062Proof.VS Arxiv200200062Proof.GS (by decide)
    Arxiv200200062Proof.GS_isTree Arxiv200200062Proof.GS_deg_ne_two
    (by rw [Arxiv200200062Proof.GS_leaves_card]; decide)
  exact Arxiv200200062Proof.no_isometry_GS f hf
