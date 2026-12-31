import OMAStatements.S_mo_263389_c2

open OMA.S_mo_263389_c2

namespace Lot

variable {n m : ℕ} {M e : ℝ} {d x s y : ℕ → ℝ}

lemma nextPref (a : ℕ → ℝ) (j : ℕ) : pref a (j+1) = pref a j + a j :=
  Finset.sum_range_succ _ _

lemma inc {a : ℕ → ℝ} (ha : ∀ t < n, 0 ≤ a t) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ n) : pref a i ≤ pref a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [nextPref]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (ha t hj))

def Steps (R : ℕ → ℕ → ℝ) (d y : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i, R i i = 0) ∧ ∀ i t, i ≤ t → t < n →
    R i (t+1) ≤ R i t + d t * (1 - (pref y (t+1) - pref y i))

lemma stepsBoth (hd : ∀ t < n, 0 ≤ d t) (hy : ∀ t < n, 0 ≤ y t) :
    Steps (product d y) d y n ∧ Steps (weighted d y) d y n := by
  constructor
  · refine ⟨by simp [product], ?_⟩
    intro i t hit ht
    unfold product
    rw [nextPref, nextPref]
    linarith only [mul_nonneg (sub_nonneg.mpr (inc hd hit ht.le)) (hy t ht)]
  · refine ⟨by simp [weighted], ?_⟩
    intro i t _ _
    simp only [weighted, nextPref]
    linarith

variable {R : ℕ → ℕ → ℝ}

lemma valid (h : Steps R d y n) (hd : ∀ t < n, 0 ≤ d t)
    (root : Root n M d x s y) (bin : ∀ t < n, y t = 0 ∨ y t = 1)
    (i j : ℕ) (hij : i < j) (hj : j ≤ n) : R i j ≤ s i := by
  suffices (pref y j = pref y i ∧ R i j + s j ≤ s i) ∨
      (pref y i + 1 ≤ pref y j ∧ R i j ≤ s i) by
    rcases this with ⟨_, hs⟩ | ⟨_, hs⟩
    · linarith [root.1 j hj]
    · exact hs
  have ij := hij.le
  clear hij
  induction j, ij using Nat.le_induction with
  | base => simp [h.1]
  | succ t hit ih =>
    have step := h.2 i t hit hj
    obtain ⟨_, hy, _, bal, cap⟩ := root.2 t hj
    have pos := hd t hj
    rw [nextPref] at step ⊢
    rcases ih (by omega) with ⟨he, hs⟩ | ⟨he, hs⟩
    · rcases bin t hj with hz | ho
      · left
        rw [hz, he] at step
        rw [hz] at cap
        exact ⟨by linarith, by linarith⟩
      · right
        rw [ho, he] at step
        exact ⟨by linarith, by linarith [root.1 t (by omega)]⟩
    · have hn : 1 - (pref y t + y t - pref y i) ≤ 0 := by linarith
      exact Or.inr ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos pos hn]⟩

lemma tailBound (h : Steps R d y n) (hd : ∀ t < n, 0 ≤ d t)
    (hy : ∀ t < n, 0 ≤ y t) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j)
    (hj : j ≤ n) : R i j ≤ R i k + (pref d j - pref d k) := by
  induction j, hkj using Nat.le_induction with
  | base => simp
  | succ t hkt ih =>
    have hit := hik.trans hkt
    have low := inc hy (Nat.le_succ_of_le hit) hj
    have hs := mul_le_of_le_one_right (hd t hj)
      (show 1 - (pref y (t+1) - pref y i) ≤ 1 by linarith)
    rw [nextPref]
    linarith [ih (by omega), h.2 i t hit hj]

lemma sparse (h : Steps R d y n) (hd : ∀ t < n, 0 ≤ d t)
    (root : Root n M d x s y) (he : 0 < e) (budget : pref d n ≤ (m : ℝ) * e)
    (cuts : ∀ p ∈ selected n m d e, R p.1 p.2 ≤ s p.1)
    (i j : ℕ) (hij : i < j) (hj : j ≤ n) : R i j ≤ s i + e := by
  have hy := fun t ht => (root.2 t ht).2.1
  let b := ⌊pref d j / e⌋₊
  have hp : 0 ≤ pref d j := by simpa [pref] using inc hd (Nat.zero_le j) hj
  have lo : (b : ℝ) * e ≤ pref d j :=
    (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hp he.le))
  have hi : pref d j < ((b : ℝ) + 1) * e :=
    (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  have bm : b ≤ m := by
    have hm := (le_of_mul_le_mul_right
      (lo.trans ((inc hd hj le_rfl).trans budget)) he)
    exact_mod_cast hm
  let k := endpoint d e b
  have mem : j ∈ {r : ℕ | (b : ℝ) * e ≤ pref d r} := lo
  have kj : k ≤ j := Nat.sInf_le mem
  have lk : (b : ℝ) * e ≤ pref d k := Nat.sInf_mem ⟨j, mem⟩
  by_cases ik : i < k
  · have bp : 1 ≤ b := by
      by_contra! hzero
      have bz : b = 0 := by omega
      have z : 0 ∈ {r : ℕ | (b : ℝ) * e ≤ pref d r} := by simp [bz, pref]
      have : k ≤ 0 := Nat.sInf_le z
      omega
    have sel : (i,k) ∈ selected n m d e := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨(i,b), ?_, rfl⟩, ik, kj.trans hj⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hij.trans_le hj),
        Finset.mem_Icc.mpr ⟨bp, bm⟩⟩
    have cut : R i k ≤ s i := cuts (i,k) sel
    linarith [tailBound h hd hy ik.le kj hj]
  · have di := inc hd (le_of_not_gt ik) (hij.le.trans hj)
    linarith [tailBound h hd hy (le_refl i) hij.le hj, h.1 i, root.1 i (hij.le.trans hj)]

noncomputable def setup (t : ℕ) : ℝ := if t = 0 then 1/2 else 1

lemma otherRows (h : Steps R (fun _ => 1) setup n) (first : R 0 1 = 1/2)
    (i j : ℕ) (ij : i < j) (jn : j ≤ n) (ne : (i,j) ≠ (0,1)) : R i j ≤ 0 := by
  induction j with
  | zero => omega
  | succ t ih =>
    have it : i ≤ t := by omega
    have step := h.2 i t it jn
    have tp : t ≠ 0 := by
      intro eq
      have : i = 0 := by omega
      exact ne (by simp [eq, this])
    rw [nextPref, show setup t = 1 by simp [setup, tp]] at step
    have hy : ∀ r < n, 0 ≤ setup r := by
      intro r _
      unfold setup
      split <;> norm_num
    have mono := inc hy it (by omega)
    rcases it.eq_or_lt with eq | lt
    · subst t
      linarith [h.1 i]
    by_cases bad : (i,t) = (0,1)
    · simp only [Prod.mk.injEq] at bad
      obtain ⟨rfl, rfl⟩ := bad
      rw [nextPref setup 0, show setup 0 = 1/2 by simp [setup]] at step
      linarith
    · linarith [ih lt (by omega) bad]

end Lot

open Lot

theorem OMA.solution : type_of% @OMA.S_mo_263389_c2.main := by
  constructor
  · intro n m M e d _ he hd budget
    dsimp only
    refine ⟨?_, fun p hp => (Finset.mem_filter.mp hp).2, ?_, ?_⟩
    · unfold selected
      exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
        (by simp [Finset.card_product, Nat.card_Icc]))
    · intro x s y root
      have h := (stepsBoth hd (fun t ht => (root.2 t ht).2.1)).1
      exact ⟨valid h hd root, sparse h hd root he budget⟩
    · intro x s y root
      have h := (stepsBoth hd (fun t ht => (root.2 t ht).2.1)).2
      exact ⟨valid h hd root, sparse h hd root he budget⟩
  · intro n _
    refine ⟨fun _ => 1, fun _ => 0, setup, ?_, ?_⟩
    · refine ⟨fun _ _ => le_rfl, ?_⟩
      intro t _
      unfold setup
      split <;> norm_num
    intro R hR
    have both := stepsBoth (n := n) (d := fun _ => 1) (y := setup)
      (by intros; norm_num) (by intro t _; unfold setup; split <;> norm_num)
    have aux : Steps (R setup) (fun _ => 1) setup n := by
      rcases hR with rfl | hR
      · exact both.1
      · rw [Set.mem_singleton_iff.mp hR]
        exact both.2
    have first : R setup 0 1 = 1/2 := by
      rcases hR with rfl | hR
      · norm_num [product, pref, setup]
      · rw [Set.mem_singleton_iff.mp hR]
        norm_num [weighted, pref, setup]
    exact ⟨by simpa using first, otherRows aux first⟩
