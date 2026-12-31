import OMAStatements.S_arxiv_2003_10940_c2

namespace Arxiv200310940C2

open Finset OMA.S_arxiv_2003_10940_c2

private lemma elem_ext {M : ℕ} {a b : Elem M} (hm : a.m = b.m) (hg : a.g = b.g) (hi : a.i = b.i) :
    a = b := by cases a; cases b; simp_all

/-- Dyadic descendant relation: the interval `f` is contained in `e`. -/
def isDesc {M : ℕ} (e f : Elem M) : Prop :=
  f.m = e.m ∧ e.g ≤ f.g ∧ e.i * 2 ^ (f.g - e.g) ≤ f.i ∧ f.i < (e.i + 1) * 2 ^ (f.g - e.g)

instance instDecidableIsDesc {M : ℕ} (e f : Elem M) : Decidable (isDesc e f) := by
  unfold isDesc; infer_instance

private lemma isDesc_refl {M : ℕ} (e : Elem M) : isDesc e e := by
  refine ⟨rfl, le_refl _, ?_, ?_⟩ <;> simp

private lemma isDesc_trans {M : ℕ} {e₁ e₂ e₃ : Elem M}
    (h1 : isDesc e₁ e₂) (h2 : isDesc e₂ e₃) : isDesc e₁ e₃ := by
  rcases h1 with ⟨hm1, hg1, hl1, hr1⟩
  rcases h2 with ⟨hm2, hg2, hl2, hr2⟩
  refine ⟨hm2.trans hm1, hg1.trans hg2, ?_, ?_⟩
  · have hsub : e₃.g - e₁.g = (e₂.g - e₁.g) + (e₃.g - e₂.g) := by omega
    rw [hsub, pow_add, ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ hl1) hl2
  · have hsub : e₃.g - e₁.g = (e₂.g - e₁.g) + (e₃.g - e₂.g) := by omega
    rw [hsub, pow_add, ← mul_assoc]
    exact lt_of_lt_of_le hr2 (Nat.mul_le_mul_right _ hr1)

private lemma isDesc_leftChild {M : ℕ} (e : Elem M) : isDesc e (leftChild e) := by
  refine ⟨rfl, Nat.le_succ _, ?_, ?_⟩ <;> simp [leftChild] <;> omega

private lemma isDesc_rightChild {M : ℕ} (e : Elem M) : isDesc e (rightChild e) := by
  refine ⟨rfl, Nat.le_succ _, ?_, ?_⟩ <;> simp [rightChild] <;> omega

private lemma leftChild_ne_rightChild {M : ℕ} (e : Elem M) : leftChild e ≠ rightChild e := by
  intro h; have := congrArg Elem.i h; simp [leftChild, rightChild] at this

private lemma child_disjoint {M : ℕ} (e f : Elem M) :
    ¬ (isDesc (leftChild e) f ∧ isDesc (rightChild e) f) := by
  rintro ⟨⟨_, hg, hl1, hr1⟩, ⟨_, _, hl2, hr2⟩⟩
  simp only [leftChild, rightChild] at hg hl1 hr1 hl2 hr2
  have hpow : 0 < 2 ^ (f.g - (e.g + 1)) := Nat.two_pow_pos _
  nlinarith

private lemma isDesc_children_iff {M : ℕ} {e f : Elem M} (h : isDesc e f) (hne : f ≠ e) :
    isDesc (leftChild e) f ∨ isDesc (rightChild e) f := by
  rcases h with ⟨hm, hg, hl, hr⟩
  have hlt : e.g < f.g := by
    refine lt_of_le_of_ne hg ?_
    intro heq
    apply hne
    apply elem_ext hm heq.symm
    simp [← heq] at hl hr; omega
  have hsub : f.g - e.g = (f.g - (e.g + 1)) + 1 := by omega
  rw [hsub, pow_succ] at hl hr
  set k := 2 ^ (f.g - (e.g + 1))
  by_cases hmid : f.i < (2 * e.i + 1) * k
  · left; refine ⟨hm, by change e.g + 1 ≤ f.g; omega, ?_, ?_⟩
    · change 2 * e.i * k ≤ f.i; linarith
    · change f.i < (2 * e.i + 1) * k; exact hmid
  · right; refine ⟨hm, by change e.g + 1 ≤ f.g; omega, ?_, ?_⟩
    · change (2 * e.i + 1) * k ≤ f.i; linarith
    · change f.i < (2 * e.i + 1 + 1) * k; linarith

/-- Structural invariant satisfied by every admissible partition. -/
private structure Inv {M : ℕ} (T : Finset (Elem M)) : Prop where
  bound : ∀ e ∈ T, e.i < 2 ^ e.g
  disj : ∀ e₁ ∈ T, ∀ e₂ ∈ T, ∀ f : Elem M, isDesc e₁ f → isDesc e₂ f → e₁ = e₂
  hasZero : ∀ m : Fin (M + 1), ∃ e ∈ T, e.m = m ∧ e.i = 0

private lemma isDesc_eq_of_le {M : ℕ} {e₁ e₂ f : Elem M}
    (h1 : isDesc e₁ f) (h2 : isDesc e₂ f) : isDesc e₁ e₂ ∨ isDesc e₂ e₁ := by
  rcases h1 with ⟨hm1, hg1, hl1, hr1⟩
  rcases h2 with ⟨hm2, hg2, hl2, hr2⟩
  by_cases hle : e₁.g ≤ e₂.g
  · left
    have hsub : f.g - e₁.g = (e₂.g - e₁.g) + (f.g - e₂.g) := by omega
    rw [hsub, pow_add, ← mul_assoc] at hl1 hr1
    have hpos : 0 < 2 ^ (f.g - e₂.g) := Nat.two_pow_pos _
    exact ⟨hm2.symm.trans hm1, hle, by nlinarith, by nlinarith⟩
  · right
    have hle' : e₂.g ≤ e₁.g := by omega
    have hsub : f.g - e₂.g = (e₁.g - e₂.g) + (f.g - e₁.g) := by omega
    rw [hsub, pow_add, ← mul_assoc] at hl2 hr2
    have hpos : 0 < 2 ^ (f.g - e₁.g) := Nat.two_pow_pos _
    exact ⟨hm1.symm.trans hm2, hle', by nlinarith, by nlinarith⟩

private lemma children_not_mem {M : ℕ} {T : Finset (Elem M)} (hinv : Inv T) {e : Elem M} (he : e ∈ T) :
    leftChild e ∉ T ∧ rightChild e ∉ T := by
  constructor
  · intro hl
    have := hinv.disj e he (leftChild e) hl (leftChild e) (isDesc_leftChild e) (isDesc_refl _)
    have hg := congrArg Elem.g this; simp [leftChild] at hg
  · intro hr
    have := hinv.disj e he (rightChild e) hr (rightChild e) (isDesc_rightChild e) (isDesc_refl _)
    have hg := congrArg Elem.g this; simp [rightChild] at hg

private lemma inv_init (M : ℕ) : Inv (initPart M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
    simp
  · intro e₁ h1 e₂ h2 f hf1 hf2
    rcases Finset.mem_image.mp h1 with ⟨m1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨m2, _, rfl⟩
    have hm : m1 = m2 := hf1.1.symm.trans hf2.1
    subst hm; rfl
  · intro m
    exact ⟨⟨m, 0, 0⟩, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩, rfl, rfl⟩

private lemma inv_refineOne {M : ℕ} {T : Finset (Elem M)} (hinv : Inv T) {e : Elem M} (he : e ∈ T) :
    Inv (refineOne T e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [refineOne, mem_union, mem_erase, mem_insert, mem_singleton] at hx
    rcases hx with ⟨_, hxT⟩ | rfl | rfl
    · exact hinv.bound x hxT
    · have := hinv.bound e he; simp only [leftChild, pow_succ]; omega
    · have := hinv.bound e he; simp only [rightChild, pow_succ]; omega
  · intro e₁ h1 e₂ h2 f hf1 hf2
    simp only [refineOne, mem_union, mem_erase, mem_insert, mem_singleton] at h1 h2
    rcases h1 with ⟨hne1, h1T⟩ | rfl | rfl <;> rcases h2 with ⟨hne2, h2T⟩ | rfl | rfl
    · exact hinv.disj e₁ h1T e₂ h2T f hf1 hf2
    · exact absurd (hinv.disj e₁ h1T e he f hf1 (isDesc_trans (isDesc_leftChild e) hf2)) hne1
    · exact absurd (hinv.disj e₁ h1T e he f hf1 (isDesc_trans (isDesc_rightChild e) hf2)) hne1
    · exact absurd (hinv.disj e he e₂ h2T f (isDesc_trans (isDesc_leftChild e) hf1) hf2).symm hne2
    · rfl
    · exact absurd ⟨hf1, hf2⟩ (child_disjoint e f)
    · exact absurd (hinv.disj e he e₂ h2T f (isDesc_trans (isDesc_rightChild e) hf1) hf2).symm hne2
    · exact absurd ⟨hf2, hf1⟩ (child_disjoint e f)
    · rfl
  · intro m
    rcases hinv.hasZero m with ⟨x, hxT, hxm, hxi⟩
    by_cases hxe : x = e
    · subst hxe
      refine ⟨leftChild x, ?_, hxm, by simp [leftChild, hxi]⟩
      simp [refineOne]
    · refine ⟨x, ?_, hxm, hxi⟩
      simp [refineOne, hxe, hxT]

private lemma inv_of_admissible {M : ℕ} {T : Finset (Elem M)} (h : Admissible M T) : Inv T := by
  induction h with
  | init => exact inv_init M
  | step _ he ih => exact inv_refineOne ih he

private lemma admissible_of_refines {M : ℕ} {T Tstar : Finset (Elem M)}
    (hT : Admissible M T) (hr : Refines M T Tstar) : Admissible M Tstar := by
  induction hr with
  | refl => exact hT
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, rfl⟩
    exact Admissible.step ih he

private lemma unique_zero {M : ℕ} {T : Finset (Elem M)} (hinv : Inv T) :
    ∃ e₀ ∈ T, e₀.m.val = 0 ∧ e₀.i = 0 ∧
      ∀ e ∈ T, e.m.val = 0 → e.i = 0 → e = e₀ := by
  rcases hinv.hasZero ⟨0, Nat.zero_lt_succ M⟩ with ⟨e₀, he₀T, he₀m, he₀i⟩
  refine ⟨e₀, he₀T, by simpa using congrArg Fin.val he₀m, he₀i, ?_⟩
  intro e heT hem hei
  let f : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, max e.g e₀.g, 0⟩
  have h1 : isDesc e f :=
    ⟨Fin.ext (by simp [f, hem]), le_max_left _ _, by simp [f, hei],
      by simp only [f, hei, zero_add, one_mul]; exact Nat.two_pow_pos _⟩
  have h2 : isDesc e₀ f :=
    ⟨he₀m.symm, le_max_right _ _, by simp [f, he₀i],
      by simp only [f, he₀i, zero_add, one_mul]; exact Nat.two_pow_pos _⟩
  exact hinv.disj e heT e₀ he₀T f h1 h2

private lemma gZero_eq {M : ℕ} {T : Finset (Elem M)} (hinv : Inv T) {e₀ : Elem M}
    (he₀T : e₀ ∈ T) (he₀m : e₀.m.val = 0) (he₀i : e₀.i = 0) :
    gZero T = e₀.g := by
  rcases unique_zero hinv with ⟨e₁, he₁T, he₁m, he₁i, huniq⟩
  have heq : e₀ = e₁ := huniq e₀ he₀T he₀m he₀i
  have hfilt : T.filter (fun e => e.m.val = 0 ∧ e.i = 0) = {e₀} := by
    ext e; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨heT, hem, hei⟩; exact (huniq e heT hem hei).trans heq.symm
    · rintro rfl; exact ⟨he₀T, he₀m, he₀i⟩
  unfold gZero
  rw [show T.filter (fun e => e.m.val = 0 ∧ e.i = 0) = {e₀} from hfilt, Finset.sup_singleton]

private lemma gZero_mem {M : ℕ} {T : Finset (Elem M)} (hinv : Inv T) :
    (⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩ : Elem M) ∈ T := by
  rcases unique_zero hinv with ⟨e₀, he₀T, he₀m, he₀i, _⟩
  have hg := gZero_eq hinv he₀T he₀m he₀i
  have : e₀ = ⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩ :=
    elem_ext (Fin.ext he₀m) hg.symm he₀i
  rwa [← this]

private lemma gZero_refineOne {M : ℕ} {T : Finset (Elem M)} (hinv : Inv T) {e : Elem M} (he : e ∈ T) :
    gZero (refineOne T e) = if e.m.val = 0 ∧ e.i = 0 then e.g + 1 else gZero T := by
  have hinv' := inv_refineOne hinv he
  split_ifs with hz
  · have hmem : leftChild e ∈ refineOne T e := by simp [refineOne]
    have hg := gZero_eq hinv' hmem hz.1 (by simp [leftChild, hz.2])
    simpa [leftChild] using hg
  · let e₀ : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩
    have he₀T : e₀ ∈ T := gZero_mem hinv
    have hne : e₀ ≠ e := by
      intro heq; apply hz; rw [← heq]; exact ⟨rfl, rfl⟩
    have hmem : e₀ ∈ refineOne T e := by simp [refineOne, hne, he₀T]
    exact gZero_eq hinv' hmem rfl rfl

private lemma refines_props {M : ℕ} {T Tstar : Finset (Elem M)}
    (hT : Admissible M T) (hr : Refines M T Tstar) :
    (∀ f ∈ Tstar, ∃ e ∈ T, isDesc e f) ∧
    gZero T ≤ gZero Tstar ∧
    ((⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩ : Elem M) ∉ Tstar ↔ gZero T + 1 ≤ gZero Tstar) ∧
    (∀ e ∈ T, ∑ f ∈ Tstar.filter (isDesc e), (2 : ℝ) ^ (-(f.g : ℝ)) = (2 : ℝ) ^ (-(e.g : ℝ))) ∧
    (∀ e ∈ T, (Tstar.filter (isDesc e)).Nonempty) ∧
    (∀ e ∈ T, e ∈ Tstar → Tstar.filter (isDesc e) = {e}) ∧
    (∀ e ∈ T, e ∉ Tstar → ∀ f ∈ Tstar.filter (isDesc e), e.g + 1 ≤ f.g) := by
  have hinvT := inv_of_admissible hT
  induction hr with
  | refl =>
    refine ⟨fun f hf => ⟨f, hf, isDesc_refl f⟩, le_refl _, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro h; exact absurd (gZero_mem hinvT) h
      · omega
    · intro e he
      have hfilt : T.filter (isDesc e) = {e} := by
        ext f; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hf, hdesc⟩; exact hinvT.disj f hf e he f (isDesc_refl f) hdesc
        · intro h; subst h; exact ⟨he, isDesc_refl _⟩
      simp [hfilt]
    · intro e he; exact ⟨e, mem_filter.mpr ⟨he, isDesc_refl e⟩⟩
    · intro e he _
      ext f; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hf, hdesc⟩; exact hinvT.disj f hf e he f (isDesc_refl f) hdesc
      · intro h; subst h; exact ⟨he, isDesc_refl _⟩
    · intro e he hne; exact absurd he hne
  | @tail A B hTA hstep ih =>
    rcases hstep with ⟨a, haA, rfl⟩
    have hinvA := inv_of_admissible (admissible_of_refines hT hTA)
    have hinvB := inv_refineOne hinvA haA
    have ⟨hcovA, hgA, hzeroA, hlenA, hneA, hmemA, hnotmemA⟩ := ih
    have ⟨hl_nmem, hr_nmem⟩ := children_not_mem hinvA haA
    have hcovB : ∀ f ∈ refineOne A a, ∃ e ∈ T, isDesc e f := by
      intro f hf
      simp only [refineOne, mem_union, mem_erase, mem_insert, mem_singleton] at hf
      rcases hf with ⟨_, hfA⟩ | rfl | rfl
      · exact hcovA f hfA
      · rcases hcovA a haA with ⟨e, heT, hea⟩
        exact ⟨e, heT, isDesc_trans hea (isDesc_leftChild a)⟩
      · rcases hcovA a haA with ⟨e, heT, hea⟩
        exact ⟨e, heT, isDesc_trans hea (isDesc_rightChild a)⟩
    have hgB : gZero T ≤ gZero (refineOne A a) := by
      rw [gZero_refineOne hinvA haA]
      split_ifs with hz
      · have := gZero_eq hinvA haA hz.1 hz.2; omega
      · omega
    have hzeroB : (⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩ : Elem M) ∉ refineOne A a ↔
        gZero T + 1 ≤ gZero (refineOne A a) := by
      let e₀T : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩
      let e₀B : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero (refineOne A a), 0⟩
      have he₀B_mem : e₀B ∈ refineOne A a := gZero_mem hinvB
      constructor
      · intro hnm
        by_contra hle
        have heq_g : gZero T = gZero (refineOne A a) := by omega
        have : e₀T = e₀B := elem_ext rfl heq_g rfl
        exact hnm (by change e₀T ∈ _; rw [this]; exact he₀B_mem)
      · intro hlt hm
        have heq := gZero_eq hinvB hm rfl rfl
        dsimp [e₀T] at heq; omega
    have hfilt_child : ∀ e ∈ T,
        (if isDesc e a then
          (refineOne A a).filter (isDesc e) =
            insert (leftChild a) (insert (rightChild a) ((A.filter (isDesc e)).erase a))
        else (refineOne A a).filter (isDesc e) = A.filter (isDesc e)) := by
      intro e heT
      rcases hcovA a haA with ⟨ea, heaT, heaa⟩
      split_ifs with hea
      · ext f; simp only [refineOne, mem_filter, mem_union, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨hne, hfA⟩ | rfl | rfl, hef⟩
          · exact Or.inr (Or.inr ⟨hne, hfA, hef⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | ⟨hne, hfA, hef⟩)
          · exact ⟨Or.inr (Or.inl rfl), isDesc_trans hea (isDesc_leftChild a)⟩
          · exact ⟨Or.inr (Or.inr rfl), isDesc_trans hea (isDesc_rightChild a)⟩
          · exact ⟨Or.inl ⟨hne, hfA⟩, hef⟩
      · ext f; simp only [refineOne, mem_filter, mem_union, mem_erase, mem_insert, mem_singleton]
        have hnea : ¬ isDesc e (leftChild a) ∧ ¬ isDesc e (rightChild a) := by
          constructor
          · intro hl
            have hge : e = ea := hinvT.disj e heT ea heaT (leftChild a) hl
              (isDesc_trans heaa (isDesc_leftChild a))
            exact hea (hge ▸ heaa)
          · intro hr'
            have hge : e = ea := hinvT.disj e heT ea heaT (rightChild a) hr'
              (isDesc_trans heaa (isDesc_rightChild a))
            exact hea (hge ▸ heaa)
        constructor
        · rintro ⟨⟨_, hfA⟩ | rfl | rfl, hef⟩
          · exact ⟨hfA, hef⟩
          · exact absurd hef hnea.1
          · exact absurd hef hnea.2
        · rintro ⟨hfA, hef⟩
          have hne_a : f ≠ a := fun heq => hea (heq ▸ hef)
          exact ⟨Or.inl ⟨hne_a, hfA⟩, hef⟩
    have hlenB : ∀ e ∈ T,
        ∑ f ∈ (refineOne A a).filter (isDesc e), (2 : ℝ) ^ (-(f.g : ℝ)) = (2 : ℝ) ^ (-(e.g : ℝ)) := by
      intro e heT
      have hfc := hfilt_child e heT
      by_cases hea : isDesc e a
      · rw [if_pos hea] at hfc; rw [hfc]
        have hlr := leftChild_ne_rightChild a
        have hl_n : leftChild a ∉ (A.filter (isDesc e)).erase a := fun h =>
          hl_nmem (mem_of_mem_filter _ (mem_of_mem_erase h))
        have hr_n : rightChild a ∉ (A.filter (isDesc e)).erase a := fun h =>
          hr_nmem (mem_of_mem_filter _ (mem_of_mem_erase h))
        have hl_n' : leftChild a ∉ insert (rightChild a) ((A.filter (isDesc e)).erase a) := by
          simp [hlr, hl_n]
        rw [sum_insert hl_n', sum_insert hr_n]
        have hhalf : (2 : ℝ) ^ (-((leftChild a).g : ℝ)) + (2 : ℝ) ^ (-((rightChild a).g : ℝ)) =
            (2 : ℝ) ^ (-(a.g : ℝ)) := by
          simp only [leftChild, rightChild, Nat.cast_add, Nat.cast_one]
          have hstep : (2 : ℝ) ^ (-((a.g : ℝ) + 1)) = (2 : ℝ) ^ (-(a.g : ℝ)) * (2 : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          rw [hstep, show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]; ring
        have ha_mem : a ∈ A.filter (isDesc e) := mem_filter.mpr ⟨haA, hea⟩
        calc (2 : ℝ) ^ (-((leftChild a).g : ℝ)) +
              ((2 : ℝ) ^ (-((rightChild a).g : ℝ)) +
                ∑ f ∈ (A.filter (isDesc e)).erase a, (2 : ℝ) ^ (-(f.g : ℝ)))
            = ((2 : ℝ) ^ (-((leftChild a).g : ℝ)) + (2 : ℝ) ^ (-((rightChild a).g : ℝ))) +
                ∑ f ∈ (A.filter (isDesc e)).erase a, (2 : ℝ) ^ (-(f.g : ℝ)) := by ring
          _ = (2 : ℝ) ^ (-(a.g : ℝ)) + ∑ f ∈ (A.filter (isDesc e)).erase a, (2 : ℝ) ^ (-(f.g : ℝ)) := by
                rw [hhalf]
          _ = ∑ f ∈ A.filter (isDesc e), (2 : ℝ) ^ (-(f.g : ℝ)) :=
                add_sum_erase (A.filter (isDesc e)) (fun f => (2 : ℝ) ^ (-(f.g : ℝ))) ha_mem
          _ = (2 : ℝ) ^ (-(e.g : ℝ)) := hlenA e heT
      · rw [if_neg hea] at hfc; rw [hfc]; exact hlenA e heT
    have hneB : ∀ e ∈ T, ((refineOne A a).filter (isDesc e)).Nonempty := by
      intro e heT
      have hfc := hfilt_child e heT
      by_cases hea : isDesc e a
      · rw [if_pos hea] at hfc; rw [hfc]; exact ⟨leftChild a, by simp⟩
      · rw [if_neg hea] at hfc; rw [hfc]; exact hneA e heT
    have hmemB : ∀ e ∈ T, e ∈ refineOne A a → (refineOne A a).filter (isDesc e) = {e} := by
      intro e heT heB
      ext f; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hfB, hef⟩; exact hinvB.disj f hfB e heB f (isDesc_refl f) hef
      · intro h; subst h; exact ⟨heB, isDesc_refl _⟩
    have hnotmemB : ∀ e ∈ T, e ∉ refineOne A a →
        ∀ f ∈ (refineOne A a).filter (isDesc e), e.g + 1 ≤ f.g := by
      intro e heT he_nm f hf
      have hfB := (mem_filter.mp hf).1
      have hef := (mem_filter.mp hf).2
      have hne : f ≠ e := fun heq => he_nm (heq ▸ hfB)
      have hlt : e.g < f.g := by
        refine lt_of_le_of_ne hef.2.1 ?_
        intro heq
        apply hne; apply elem_ext hef.1 heq.symm
        have hl := hef.2.2.1; have hr := hef.2.2.2
        simp [← heq] at hl hr; omega
      omega
    exact ⟨hcovB, hgB, hzeroB, hlenB, hneB, hmemB, hnotmemB⟩

private lemma etaSqPos_nonneg {M : ℕ} (α β : ℝ) (T : Finset (Elem M)) (e : Elem M) :
    0 ≤ etaSqPos α β T e := by
  unfold etaSqPos; positivity

private lemma etaSq_nonneg {M : ℕ} {α β K : ℝ} (hK : 1 < K) (T : Finset (Elem M)) (e : Elem M) :
    0 ≤ etaSq α β K T e := by
  unfold etaSq
  split_ifs
  · exact etaSqPos_nonneg α β T e
  · apply mul_nonneg (div_nonneg zero_le_one (by linarith))
    exact Finset.sum_nonneg (fun f _ => etaSqPos_nonneg α β T f)
  · exact le_refl 0

private lemma totalEtaSq_eq {M : ℕ} {α β K : ℝ} (hK : 1 < K) {T : Finset (Elem M)} (hinv : Inv T) :
    totalEtaSq α β K T = (K / (K - 1)) * ∑ f ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T f := by
  unfold totalEtaSq
  rw [← sum_filter_add_sum_filter_not T (fun f => 1 ≤ f.m.val)]
  have hpos : ∑ e ∈ T.filter (fun f => 1 ≤ f.m.val), etaSq α β K T e =
      ∑ e ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T e := by
    apply sum_congr rfl; intro e he
    simp [etaSq, (mem_filter.mp he).2]
  rcases unique_zero hinv with ⟨e₀, he₀T, he₀m, he₀i, huniq⟩
  have hzero : ∑ e ∈ T.filter (fun f => ¬ 1 ≤ f.m.val), etaSq α β K T e =
      (1 / (K - 1)) * ∑ f ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T f := by
    have he₀_mem : e₀ ∈ T.filter (fun f => ¬ 1 ≤ f.m.val) :=
      mem_filter.mpr ⟨he₀T, by omega⟩
    rw [Finset.sum_eq_single e₀]
    · have hnm : ¬ 1 ≤ e₀.m.val := by omega
      unfold etaSq; rw [if_neg hnm, if_pos he₀i]
    · intro e he hne
      have hm0 : e.m.val = 0 := by have := (mem_filter.mp he).2; omega
      have hi_ne : e.i ≠ 0 := fun hi0 => hne (huniq e (mem_filter.mp he).1 hm0 hi0)
      simp [etaSq, hm0, hi_ne]
    · intro h; exact absurd he₀_mem h
  rw [hpos, hzero]
  have hK1 : K - 1 ≠ 0 := by linarith
  field_simp [hK1]; ring

private lemma desc_pos_sum_le {M : ℕ} {α β : ℝ} (_hα : 0 < α) (hβ : 0 < β)
    {T Tstar : Finset (Elem M)} (hT : Admissible M T) (hr : Refines M T Tstar)
    {e : Elem M} (he : e ∈ T) :
    ∑ f ∈ Tstar.filter (isDesc e), etaSqPos α β Tstar f ≤
      (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
        (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) * etaSqPos α β T e := by
  have ⟨_, hg_le, _, hlen, _, hmem, hnotmem⟩ := refines_props hT hr
  have hcast_g : ((gZero Tstar - gZero T : ℕ) : ℝ) = (gZero Tstar : ℝ) - (gZero T : ℝ) := by
    rw [Nat.cast_sub hg_le]
  have hterm : ∀ f ∈ Tstar.filter (isDesc e),
      etaSqPos α β Tstar f ≤
        (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
          (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) *
          (2 : ℝ) ^ (-α * (gZero T : ℝ) - β * ((e.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
          (2 : ℝ) ^ (-(f.g : ℝ)) := by
    intro f hf
    have hdesc := (mem_filter.mp hf).2
    have hfe_m : f.m.val = e.m.val := congrArg Fin.val hdesc.1
    unfold etaSqPos
    rw [hfe_m]
    have hexp_bound :
        -α * (gZero Tstar : ℝ) - β * ((f.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ)) ≤
        -α * ((gZero Tstar - gZero T : ℕ) : ℝ) +
          (if e ∈ Tstar then 0 else -β) +
          (-α * (gZero T : ℝ) - β * ((e.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) := by
      rw [hcast_g]
      split_ifs with hem
      · have hfg : (e.g : ℝ) ≤ (f.g : ℝ) := by exact_mod_cast hdesc.2.1
        nlinarith
      · have hfg : (e.g : ℝ) + 1 ≤ (f.g : ℝ) := by exact_mod_cast hnotmem e he hem f hf
        nlinarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_bound
    have hsplit : (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ) +
        (if e ∈ Tstar then 0 else -β) +
        (-α * (gZero T : ℝ) - β * ((e.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ)))) =
        (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
          (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) *
          (2 : ℝ) ^ (-α * (gZero T : ℝ) - β * ((e.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      split_ifs <;> simp
    rw [hsplit] at hpow
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  calc ∑ f ∈ Tstar.filter (isDesc e), etaSqPos α β Tstar f
      ≤ ∑ f ∈ Tstar.filter (isDesc e),
          ((2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
            (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) *
            (2 : ℝ) ^ (-α * (gZero T : ℝ) - β * ((e.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
            (2 : ℝ) ^ (-(f.g : ℝ))) := sum_le_sum hterm
    _ = (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
          (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) *
          (2 : ℝ) ^ (-α * (gZero T : ℝ) - β * ((e.g : ℝ) + ((e.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
          ∑ f ∈ Tstar.filter (isDesc e), (2 : ℝ) ^ (-(f.g : ℝ)) := (mul_sum _ _ _).symm
    _ = (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
          (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) * etaSqPos α β T e := by
        rw [hlen e he]; unfold etaSqPos; ring

private lemma sumPos_partition {M : ℕ} {T Tstar : Finset (Elem M)}
    (hT : Admissible M T) (hr : Refines M T Tstar) (g : Elem M → ℝ) :
    ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), g f =
      ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), ∑ f ∈ Tstar.filter (isDesc e), g f := by
  have hinvT := inv_of_admissible hT
  have ⟨hcov, _, _, _, _, _, _⟩ := refines_props hT hr
  rw [← sum_biUnion]
  · congr 1
    ext f; simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hf, hm⟩
      rcases hcov f hf with ⟨e, heT, hef⟩
      refine ⟨e, ⟨heT, ?_⟩, hf, hef⟩
      have : f.m.val = e.m.val := congrArg Fin.val hef.1
      omega
    · rintro ⟨e, ⟨_, hm⟩, hf, hef⟩
      have : f.m.val = e.m.val := congrArg Fin.val hef.1
      exact ⟨hf, by omega⟩
  · intro e₁ h1 e₂ h2 hne
    exact Finset.disjoint_left.mpr fun f hf1 hf2 =>
      hne (hinvT.disj e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 f
        (mem_filter.mp (by simpa using hf1)).2 (mem_filter.mp (by simpa using hf2)).2)

private lemma pos_total_le {M : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T Tstar : Finset (Elem M)} (hT : Admissible M T) (hr : Refines M T Tstar) :
    ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f ≤
      (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
        ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e := by
  rw [sumPos_partition hT hr, mul_sum]
  apply sum_le_sum; intro e he
  have h1 := desc_pos_sum_le hα hβ hT hr (mem_filter.mp he).1
  have hfac : (if e ∈ Tstar then (1 : ℝ) else (2 : ℝ) ^ (-β)) ≤ 1 := by
    split_ifs
    · exact le_refl 1
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  calc ∑ f ∈ Tstar.filter (isDesc e), etaSqPos α β Tstar f
      ≤ (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
          (if e ∈ Tstar then 1 else (2 : ℝ) ^ (-β)) * etaSqPos α β T e := h1
    _ ≤ (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) * 1 * etaSqPos α β T e := by
        apply mul_le_mul_of_nonneg_right _ (etaSqPos_nonneg α β T e)
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) * etaSqPos α β T e := by ring

private lemma totalEtaSq_mono {M : ℕ} {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 1 < K)
    {T Tstar : Finset (Elem M)} (hT : Admissible M T) (hr : Refines M T Tstar) :
    totalEtaSq α β K Tstar ≤ totalEtaSq α β K T := by
  have hinvT := inv_of_admissible hT
  have hinvS := inv_of_admissible (admissible_of_refines hT hr)
  rw [totalEtaSq_eq hK hinvS, totalEtaSq_eq hK hinvT]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
  calc ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f
      ≤ (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
          ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e := pos_total_le hα hβ hT hr
    _ ≤ 1 * ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e := by
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun e _ => etaSqPos_nonneg α β T e))
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have : 0 ≤ ((gZero Tstar - gZero T : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith)
    _ = _ := one_mul _

private lemma etaSq_unref_le {M : ℕ} {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 1 < K)
    {T Tstar : Finset (Elem M)} (hT : Admissible M T) (hr : Refines M T Tstar)
    {e : Elem M} (_he : e ∈ T ∩ Tstar) :
    etaSq α β K Tstar e ≤ etaSq α β K T e := by
  have ⟨_, hg_le, _, _, _, _, _⟩ := refines_props hT hr
  unfold etaSq
  split_ifs with hm hi
  · unfold etaSqPos
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have : (gZero T : ℝ) ≤ (gZero Tstar : ℝ) := by exact_mod_cast hg_le
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (by linarith))
    calc ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f
        ≤ (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) *
            ∑ f ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T f := pos_total_le hα hβ hT hr
      _ ≤ 1 * ∑ f ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T f := by
          apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun f _ => etaSqPos_nonneg α β T f))
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
            have : 0 ≤ ((gZero Tstar - gZero T : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith)
      _ = _ := one_mul _
  · exact le_refl 0

private lemma sum_sdiff_pos_eq {M : ℕ} {T Tstar : Finset (Elem M)}
    (hT : Admissible M T) (hr : Refines M T Tstar) (g : Elem M → ℝ) :
    ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), g f =
      ∑ e ∈ (T \ Tstar).filter (fun e => 1 ≤ e.m.val), ∑ f ∈ Tstar.filter (isDesc e), g f := by
  have hinvT := inv_of_admissible hT
  have ⟨hcov, _, _, _, _, hmem, _⟩ := refines_props hT hr
  rw [← sum_biUnion]
  · congr 1
    ext f; simp only [mem_filter, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨⟨hfS, hfT⟩, hm⟩
      rcases hcov f hfS with ⟨e, heT, hef⟩
      have heS : e ∉ Tstar := by
        intro heS'
        have hfe : f ∈ ({e} : Finset (Elem M)) := by
          rw [← hmem e heT heS']; exact mem_filter.mpr ⟨hfS, hef⟩
        exact hfT (mem_singleton.mp hfe ▸ heT)
      have hm_eq : f.m.val = e.m.val := congrArg Fin.val hef.1
      exact ⟨e, ⟨⟨heT, heS⟩, by omega⟩, hfS, hef⟩
    · rintro ⟨e, ⟨⟨heT, heS⟩, hm⟩, hfS, hef⟩
      have hfT : f ∉ T := by
        intro hfT'
        have : e = f := hinvT.disj e heT f hfT' f hef (isDesc_refl f)
        exact heS (this ▸ hfS)
      have hm_eq : f.m.val = e.m.val := congrArg Fin.val hef.1
      exact ⟨⟨hfS, hfT⟩, by omega⟩
  · intro e₁ h1 e₂ h2 hne
    exact Finset.disjoint_left.mpr fun f hf1 hf2 =>
      hne (hinvT.disj e₁ (mem_sdiff.mp (mem_filter.mp h1).1).1
        e₂ (mem_sdiff.mp (mem_filter.mp h2).1).1 f
        (mem_filter.mp (by simpa using hf1)).2 (mem_filter.mp (by simpa using hf2)).2)

private lemma axiom_A2 {M : ℕ} {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 1 < K)
    {T Tstar : Finset (Elem M)} (hT : Admissible M T) (hr : Refines M T Tstar) :
    Real.sqrt (∑ e ∈ Tstar \ T, etaSq α β K Tstar e) ≤
      (2 : ℝ) ^ (-min α β / 2) * Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e) := by
  have hinvT := inv_of_admissible hT
  have hinvS := inv_of_admissible (admissible_of_refines hT hr)
  have ⟨_, hg_le, hzero_iff, _, _, _, _⟩ := refines_props hT hr
  let e₀T : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩
  let e₀S : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero Tstar, 0⟩
  have he₀T_mem : e₀T ∈ T := gZero_mem hinvT
  have he₀S_mem : e₀S ∈ Tstar := gZero_mem hinvS
  have hsq : ∑ e ∈ Tstar \ T, etaSq α β K Tstar e ≤
      (2 : ℝ) ^ (-min α β) * ∑ e ∈ T \ Tstar, etaSq α β K T e := by
    let U := (T ∩ Tstar).filter (fun e => 1 ≤ e.m.val)
    let R := (T \ Tstar).filter (fun e => 1 ≤ e.m.val)
    have hsplit_T_pos : ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e =
        ∑ e ∈ U, etaSqPos α β T e + ∑ e ∈ R, etaSqPos α β T e := by
      have hun : T.filter (fun e => 1 ≤ e.m.val) = U ∪ R := by
        ext e; simp [U, R]; tauto
      have hdis : Disjoint U R := by
        apply Finset.disjoint_left.mpr; intro e h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_filter.mp h1).1).2
      rw [hun, sum_union hdis]
    have hsplit_S_pos : ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f =
        ∑ f ∈ U, etaSqPos α β Tstar f +
          ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f := by
      have hun : Tstar.filter (fun f => 1 ≤ f.m.val) = U ∪ (Tstar \ T).filter (fun f => 1 ≤ f.m.val) := by
        ext f; simp [U]; tauto
      have hdis : Disjoint U ((Tstar \ T).filter (fun f => 1 ≤ f.m.val)) := by
        apply Finset.disjoint_left.mpr; intro f h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_filter.mp h1).1).1
      rw [hun, sum_union hdis]
    have hS_sdiff_split : ∑ f ∈ Tstar \ T, etaSq α β K Tstar f =
        ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f +
          ∑ f ∈ (Tstar \ T).filter (fun f => ¬ 1 ≤ f.m.val), etaSq α β K Tstar f := by
      rw [← sum_filter_add_sum_filter_not (Tstar \ T) (fun f => 1 ≤ f.m.val)]
      congr 1; apply sum_congr rfl; intro f hf
      simp [etaSq, (mem_filter.mp hf).2]
    have hT_sdiff_split : ∑ e ∈ T \ Tstar, etaSq α β K T e =
        ∑ e ∈ R, etaSqPos α β T e +
          ∑ e ∈ (T \ Tstar).filter (fun e => ¬ 1 ≤ e.m.val), etaSq α β K T e := by
      rw [← sum_filter_add_sum_filter_not (T \ Tstar) (fun e => 1 ≤ e.m.val)]
      congr 1; apply sum_congr rfl; intro e he
      simp [etaSq, (mem_filter.mp he).2]
    have hR_bound : ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f ≤
        (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) * (2 : ℝ) ^ (-β) *
          ∑ e ∈ R, etaSqPos α β T e := by
      rw [sum_sdiff_pos_eq hT hr, mul_sum]
      apply sum_le_sum; intro e he
      have he_mem := mem_filter.mp he
      have heT := (mem_sdiff.mp he_mem.1).1
      have heS := (mem_sdiff.mp he_mem.1).2
      have h := desc_pos_sum_le hα hβ hT hr heT
      simpa [heS] using h
    by_cases hz : e₀T ∈ Tstar
    · have hg_eq : gZero Tstar = gZero T := by
        have := mt hzero_iff.mpr; push Not at this; have := this hz; omega
      have hS_zero : ∑ f ∈ (Tstar \ T).filter (fun f => ¬ 1 ≤ f.m.val), etaSq α β K Tstar f = 0 := by
        apply sum_eq_zero; intro f hf
        have hfm := (mem_filter.mp hf).2
        have hf0 : f.m.val = 0 := by omega
        have hfS := (mem_sdiff.mp (mem_filter.mp hf).1).1
        have hfT := (mem_sdiff.mp (mem_filter.mp hf).1).2
        have hi_ne : f.i ≠ 0 := by
          intro hi0
          rcases unique_zero hinvS with ⟨e₁, _, _, _, huniq⟩
          have h1 := huniq f hfS hf0 hi0
          have h2 := huniq e₀T hz rfl rfl
          exact hfT ((h1.trans h2.symm) ▸ he₀T_mem)
        simp [etaSq, hf0, hi_ne]
      rw [hS_sdiff_split, hS_zero, add_zero, hT_sdiff_split]
      have hT_z_nn : 0 ≤ ∑ e ∈ (T \ Tstar).filter (fun e => ¬ 1 ≤ e.m.val), etaSq α β K T e :=
        sum_nonneg (fun e _ => etaSq_nonneg hK T e)
      have h1 : (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) = 1 := by simp [hg_eq]
      rw [h1, one_mul] at hR_bound
      calc ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f
          ≤ (2 : ℝ) ^ (-β) * ∑ e ∈ R, etaSqPos α β T e := hR_bound
        _ ≤ (2 : ℝ) ^ (-min α β) * ∑ e ∈ R, etaSqPos α β T e := by
            apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun e _ => etaSqPos_nonneg α β T e))
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [min_le_right α β])
        _ ≤ (2 : ℝ) ^ (-min α β) *
              (∑ e ∈ R, etaSqPos α β T e +
                ∑ e ∈ (T \ Tstar).filter (fun e => ¬ 1 ≤ e.m.val), etaSq α β K T e) := by
            apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT_z_nn) (by positivity)
    · have hg_ge : gZero T + 1 ≤ gZero Tstar := hzero_iff.mp hz
      have h2a_le : (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-α) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (1 : ℝ) ≤ ((gZero Tstar - gZero T : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ gZero Tstar - gZero T)
        nlinarith
      have h2b_le : (2 : ℝ) ^ (-β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have he₀S_nT : e₀S ∉ T := by
        intro hm
        have := gZero_eq hinvT hm rfl rfl
        dsimp [e₀S] at this; omega
      have hS_zero : ∑ f ∈ (Tstar \ T).filter (fun f => ¬ 1 ≤ f.m.val), etaSq α β K Tstar f =
          (1 / (K - 1)) * ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f := by
        have hmem : e₀S ∈ (Tstar \ T).filter (fun f => ¬ 1 ≤ f.m.val) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨he₀S_mem, he₀S_nT⟩, by dsimp [e₀S]; omega⟩
        rw [sum_eq_single e₀S]
        · unfold etaSq; rw [if_neg (by dsimp [e₀S]; omega), if_pos rfl]
        · intro f hf hne
          have hf0 : f.m.val = 0 := by have := (mem_filter.mp hf).2; omega
          have hfS := (mem_sdiff.mp (mem_filter.mp hf).1).1
          have hi_ne : f.i ≠ 0 := by
            intro hi0
            rcases unique_zero hinvS with ⟨e₁, _, _, _, huniq⟩
            exact hne ((huniq f hfS hf0 hi0).trans (huniq e₀S he₀S_mem rfl rfl).symm)
          simp [etaSq, hf0, hi_ne]
        · intro h; exact absurd hmem h
      have hT_zero : ∑ e ∈ (T \ Tstar).filter (fun e => ¬ 1 ≤ e.m.val), etaSq α β K T e =
          (1 / (K - 1)) * ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e := by
        have hmem : e₀T ∈ (T \ Tstar).filter (fun e => ¬ 1 ≤ e.m.val) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨he₀T_mem, hz⟩, by dsimp [e₀T]; omega⟩
        rw [sum_eq_single e₀T]
        · unfold etaSq; rw [if_neg (by dsimp [e₀T]; omega), if_pos rfl]
        · intro e he hne
          have he0 : e.m.val = 0 := by have := (mem_filter.mp he).2; omega
          have heT := (mem_sdiff.mp (mem_filter.mp he).1).1
          have hi_ne : e.i ≠ 0 := by
            intro hi0
            rcases unique_zero hinvT with ⟨e₁, _, _, _, huniq⟩
            exact hne ((huniq e heT he0 hi0).trans (huniq e₀T he₀T_mem rfl rfl).symm)
          simp [etaSq, he0, hi_ne]
        · intro h; exact absurd hmem h
      have hU_le : ∑ f ∈ U, etaSqPos α β Tstar f ≤
          (2 : ℝ) ^ (-α) * ∑ e ∈ U, etaSqPos α β T e := by
        rw [mul_sum]; apply sum_le_sum; intro f _
        unfold etaSqPos
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have : (gZero T : ℝ) + 1 ≤ (gZero Tstar : ℝ) := by exact_mod_cast hg_ge
        nlinarith
      have hR_le : ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f ≤
          (2 : ℝ) ^ (-α) * ∑ e ∈ R, etaSqPos α β T e := by
        calc ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f
            ≤ (2 : ℝ) ^ (-α * ((gZero Tstar - gZero T : ℕ) : ℝ)) * (2 : ℝ) ^ (-β) *
                ∑ e ∈ R, etaSqPos α β T e := hR_bound
          _ ≤ (2 : ℝ) ^ (-α) * 1 * ∑ e ∈ R, etaSqPos α β T e := by
              apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun e _ => etaSqPos_nonneg α β T e))
              exact mul_le_mul h2a_le h2b_le (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (-α) * ∑ e ∈ R, etaSqPos α β T e := by ring
      have hK1_pos : 0 < 1 / (K - 1) := div_pos zero_lt_one (by linarith)
      rw [hS_sdiff_split, hS_zero, hsplit_S_pos, hT_sdiff_split, hT_zero, hsplit_T_pos]
      have hlhs : ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f +
            (1 / (K - 1)) * (∑ f ∈ U, etaSqPos α β Tstar f +
              ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f) =
          (1 / (K - 1)) * ∑ f ∈ U, etaSqPos α β Tstar f +
            (1 + 1 / (K - 1)) * ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f := by
        ring
      have hrhs : ∑ e ∈ R, etaSqPos α β T e +
            (1 / (K - 1)) * (∑ e ∈ U, etaSqPos α β T e + ∑ e ∈ R, etaSqPos α β T e) =
          (1 / (K - 1)) * ∑ e ∈ U, etaSqPos α β T e +
            (1 + 1 / (K - 1)) * ∑ e ∈ R, etaSqPos α β T e := by ring
      rw [hlhs, hrhs]
      calc (1 / (K - 1)) * ∑ f ∈ U, etaSqPos α β Tstar f +
              (1 + 1 / (K - 1)) * ∑ f ∈ (Tstar \ T).filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f
          ≤ (1 / (K - 1)) * ((2 : ℝ) ^ (-α) * ∑ e ∈ U, etaSqPos α β T e) +
              (1 + 1 / (K - 1)) * ((2 : ℝ) ^ (-α) * ∑ e ∈ R, etaSqPos α β T e) :=
            add_le_add (mul_le_mul_of_nonneg_left hU_le hK1_pos.le)
              (mul_le_mul_of_nonneg_left hR_le (by linarith))
        _ = (2 : ℝ) ^ (-α) * ((1 / (K - 1)) * ∑ e ∈ U, etaSqPos α β T e +
              (1 + 1 / (K - 1)) * ∑ e ∈ R, etaSqPos α β T e) := by ring
        _ ≤ (2 : ℝ) ^ (-min α β) * ((1 / (K - 1)) * ∑ e ∈ U, etaSqPos α β T e +
              (1 + 1 / (K - 1)) * ∑ e ∈ R, etaSqPos α β T e) := by
            apply mul_le_mul_of_nonneg_right _ (by
              have h1 : 0 ≤ ∑ e ∈ U, etaSqPos α β T e := sum_nonneg (fun e _ => etaSqPos_nonneg α β T e)
              have h2 : 0 ≤ ∑ e ∈ R, etaSqPos α β T e := sum_nonneg (fun e _ => etaSqPos_nonneg α β T e)
              nlinarith)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [min_le_left α β])
  calc Real.sqrt (∑ e ∈ Tstar \ T, etaSq α β K Tstar e)
      ≤ Real.sqrt ((2 : ℝ) ^ (-min α β) * ∑ e ∈ T \ Tstar, etaSq α β K T e) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((2 : ℝ) ^ (-min α β)) * Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e) :=
        Real.sqrt_mul (by positivity) _
    _ = (2 : ℝ) ^ (-min α β / 2) * Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e) := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring

private lemma refine_zero_iter {M : ℕ} (T : Finset (Elem M)) (k : ℕ)
    (hinv : Inv T) :
    ∃ T' : Finset (Elem M), Refines M T T' ∧
      T'.card = T.card + k ∧
      gZero T' = gZero T + k ∧
      T'.filter (fun e => 1 ≤ e.m.val) = T.filter (fun e => 1 ≤ e.m.val) := by
  induction k with
  | zero => exact ⟨T, Relation.ReflTransGen.refl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨T', hr, hcard, hg, hpos⟩
    have hinv' : Inv T' := by
      have : ∀ A B, Refines M A B → Inv A → Inv B := by
        intro A B hab hA
        induction hab with
        | refl => exact hA
        | tail _ hst ih' => rcases hst with ⟨e, he, rfl⟩; exact inv_refineOne ih' he
      exact this T T' hr hinv
    let e₀ : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero T', 0⟩
    have he₀ : e₀ ∈ T' := gZero_mem hinv'
    have ⟨hl_n, hr_n⟩ := children_not_mem hinv' he₀
    refine ⟨refineOne T' e₀, Relation.ReflTransGen.tail hr ⟨e₀, he₀, rfl⟩, ?_, ?_, ?_⟩
    · have hlr := leftChild_ne_rightChild e₀
      have hl_n' : leftChild e₀ ∉ T'.erase e₀ := fun h => hl_n (mem_of_mem_erase h)
      have hr_n' : rightChild e₀ ∉ T'.erase e₀ := fun h => hr_n (mem_of_mem_erase h)
      have hcard' : (refineOne T' e₀).card = T'.card + 1 := by
        have heq_s : refineOne T' e₀ =
            insert (leftChild e₀) (insert (rightChild e₀) (T'.erase e₀)) := by
          ext x; simp only [refineOne, mem_union, mem_insert, mem_singleton]; tauto
        rw [heq_s, card_insert_of_notMem (by simp [hlr, hl_n']),
          card_insert_of_notMem hr_n', card_erase_of_mem he₀]
        have : 1 ≤ T'.card := card_pos.mpr ⟨e₀, he₀⟩
        omega
      omega
    · rw [gZero_refineOne hinv' he₀, if_pos ⟨rfl, rfl⟩]; dsimp [e₀]; omega
    · rw [← hpos]; ext f
      simp only [mem_filter, refineOne, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨_, hf⟩ | rfl | rfl, hm⟩
        · exact ⟨hf, hm⟩
        · simp [e₀, leftChild] at hm
        · simp [e₀, rightChild] at hm
      · rintro ⟨hf, hm⟩
        refine ⟨Or.inl ⟨?_, hf⟩, hm⟩
        intro heq; subst heq; simp [e₀] at hm

private lemma geom_sum_rpow {x : ℝ} (hx : x ≠ 1) (n : ℕ) :
    ∑ j ∈ range n, x ^ j = (1 - x ^ n) / (1 - x) := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [eq_div_iff h1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma S_val_eq {β : ℝ} (hβ : 0 < β) {M : ℕ} (hM : 0 < M) :
    ∑ j ∈ range M, (2 : ℝ) ^ (-β * (j : ℝ) / (M : ℝ)) =
      (1 - (2 : ℝ) ^ (-β)) / (1 - (2 : ℝ) ^ (-β / (M : ℝ))) := by
  set x : ℝ := (2 : ℝ) ^ (-β / (M : ℝ))
  have hx_lt : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    exact div_neg_of_neg_of_pos (by linarith) (Nat.cast_pos.mpr hM))
  have hpow : ∀ j : ℕ, x ^ j = (2 : ℝ) ^ (-β * (j : ℝ) / (M : ℝ)) := by
    intro j
    rw [← Real.rpow_natCast x j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hsum : ∑ j ∈ range M, (2 : ℝ) ^ (-β * (j : ℝ) / (M : ℝ)) = ∑ j ∈ range M, x ^ j :=
    sum_congr rfl (fun j _ => (hpow j).symm)
  rw [hsum, geom_sum_rpow hx_lt.ne M, hpow M]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  congr 2; congr 1; field_simp [hMne]

private lemma exists_large_M {β L : ℝ} (hβ : 0 < β) :
    ∃ M : ℕ, 2 ≤ M ∧ L < ∑ j ∈ range M, (2 : ℝ) ^ (-β * (j : ℝ) / (M : ℝ)) := by
  have hnum_pos : 0 < 1 - (2 : ℝ) ^ (-β) := by
    have : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have htarget_pos : 0 < max L 1 := by positivity
  let δ : ℝ := (1 - (2 : ℝ) ^ (-β)) / (max L 1 + 1)
  have hδ_pos : 0 < δ := div_pos hnum_pos (by positivity)
  have htend : Filter.Tendsto (fun M : ℕ => 1 - (2 : ℝ) ^ (-β / (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ => -β / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun M : ℕ => (2 : ℝ) ^ (-β / (M : ℝ)))
        Filter.atTop (nhds ((2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.tendsto.comp h0
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hev : ∀ᶠ M : ℕ in Filter.atTop, 1 - (2 : ℝ) ^ (-β / (M : ℝ)) < δ :=
    (Metric.tendsto_nhds.mp htend δ hδ_pos).mono (fun M hM => by
      rw [Real.dist_eq, sub_zero] at hM; linarith [(abs_lt.mp hM).2])
  rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
  let M : ℕ := max M₀ 2
  refine ⟨M, le_max_right _ _, ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) (le_max_right _ _)
  rw [S_val_eq hβ hM_pos]
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-β / (M : ℝ)) := by
    have : (2 : ℝ) ^ (-β / (M : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by linarith) (Nat.cast_pos.mpr hM_pos))
    linarith
  have hlt_δ : 1 - (2 : ℝ) ^ (-β / (M : ℝ)) < δ := hM₀ M (le_max_left _ _)
  have hL_le : L ≤ max L 1 := le_max_left _ _
  have hcalc : max L 1 + 1 < (1 - (2 : ℝ) ^ (-β)) / (1 - (2 : ℝ) ^ (-β / (M : ℝ))) := by
    rw [lt_div_iff₀ hden_pos]
    have hmul : (max L 1 + 1) * (1 - (2 : ℝ) ^ (-β / (M : ℝ))) < (max L 1 + 1) * δ :=
      mul_lt_mul_of_pos_left hlt_δ (by positivity)
    have hδ_eq : (max L 1 + 1) * δ = 1 - (2 : ℝ) ^ (-β) := by
      dsimp [δ]; field_simp
    linarith
  linarith

/-- Explicit sequence `seq k` generated by Algorithm 1 with optimal Doerfler marking. -/
private def algSeq (M k : ℕ) : Finset (Elem M) :=
  let ℓ := k / M
  let m := k % M
  let zeroPart : Finset (Elem M) :=
    insert (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M)
      ((range k).image (fun t => ⟨⟨0, Nat.zero_lt_succ M⟩, t + 1, 1⟩))
  let posPart : Finset (Elem M) :=
    (Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val)).biUnion (fun j =>
      let g := if j.val ≤ m then ℓ + 1 else ℓ
      (range (2 ^ g)).image (fun i => ⟨j, g, i⟩))
  zeroPart ∪ posPart


private lemma mem_algSeq {M k : ℕ} {e : Elem M} :
    e ∈ algSeq M k ↔
      e = ⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ ∨
      (∃ t < k, e = ⟨⟨0, Nat.zero_lt_succ M⟩, t + 1, 1⟩) ∨
      (∃ j : Fin (M + 1), 1 ≤ j.val ∧
        ∃ i < 2 ^ (if j.val ≤ k % M then k / M + 1 else k / M),
          e = ⟨j, if j.val ≤ k % M then k / M + 1 else k / M, i⟩) := by
  simp only [algSeq, mem_union, mem_insert, mem_image, mem_range, mem_biUnion, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ((rfl | ⟨t, ht, rfl⟩) | ⟨j, hj, i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, i, hi, rfl⟩)
  · rintro (rfl | ⟨t, ht, rfl⟩ | ⟨j, hj, i, hi, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨j, hj, i, hi, rfl⟩

private lemma algSeq_zero (M : ℕ) : algSeq M 0 = initPart M := by
  ext e; rw [mem_algSeq]; simp only [initPart, mem_image, mem_univ, true_and,
    Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, false_and, exists_false, false_or]
  constructor
  · rintro (rfl | ⟨j, hj, i, hi, rfl⟩)
    · exact ⟨⟨0, Nat.zero_lt_succ M⟩, rfl⟩
    · have hnj : ¬ j.val ≤ 0 := by omega
      simp only [hnj, ↓reduceIte, pow_zero, Nat.lt_one_iff] at hi
      exact ⟨j, by simp [hnj, hi]⟩
  · rintro ⟨m, rfl⟩
    by_cases hm : m.val = 0
    · left; exact elem_ext (Fin.ext hm) rfl rfl
    · right
      have hnj : ¬ m.val ≤ 0 := by omega
      exact ⟨m, by omega, 0, by simp [hnj], by simp [hnj]⟩

private lemma algSeq_gZero {M : ℕ} (k : ℕ) : gZero (algSeq M k) = k := by
  have hfilt : (algSeq M k).filter (fun e => e.m.val = 0 ∧ e.i = 0) =
      {⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩} := by
    ext e; rw [mem_filter, mem_algSeq, mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩, hm, hi⟩
      · rfl
      · simp at hi
      · dsimp at hm; omega
    · rintro rfl; exact ⟨Or.inl rfl, rfl, rfl⟩
  unfold gZero
  rw [hfilt, Finset.sup_singleton]

private lemma algSeq_pos_card {M : ℕ} (k : ℕ) (j : Fin (M + 1)) (hj : 1 ≤ j.val) :
    let g := if j.val ≤ k % M then k / M + 1 else k / M
    ((algSeq M k).filter (fun e => e.m = j)).card = 2 ^ g := by
  dsimp only
  set g := if j.val ≤ k % M then k / M + 1 else k / M
  have hfilt : (algSeq M k).filter (fun e => e.m = j) = (range (2 ^ g)).image (fun i => ⟨j, g, i⟩) := by
    ext e; rw [mem_filter, mem_algSeq, mem_image]
    constructor
    · rintro ⟨rfl | ⟨_, _, rfl⟩ | ⟨j', _, i, hi, rfl⟩, hm⟩
      · have : (0 : ℕ) = j.val := congrArg Fin.val hm; omega
      · have : (0 : ℕ) = j.val := congrArg Fin.val hm; omega
      · subst hm; exact ⟨i, mem_range.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Or.inr (Or.inr ⟨j, hj, i, mem_range.mp hi, rfl⟩), rfl⟩
  rw [hfilt, card_image_of_injective _ (fun _ _ h => congrArg Elem.i h), card_range]

private lemma algSeq_pos_sum {M : ℕ} (_hM : 0 < M) (α β : ℝ) (k : ℕ) (j : Fin (M + 1)) (hj : 1 ≤ j.val) :
    let g := if j.val ≤ k % M then k / M + 1 else k / M
    ∑ e ∈ (algSeq M k).filter (fun e => e.m = j), etaSqPos α β (algSeq M k) e =
      (2 : ℝ) ^ (-α * (k : ℝ) - β * ((g : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ))) := by
  dsimp only
  set g := if j.val ≤ k % M then k / M + 1 else k / M
  have hfilt : (algSeq M k).filter (fun e => e.m = j) = (range (2 ^ g)).image (fun i => ⟨j, g, i⟩) := by
    ext e; rw [mem_filter, mem_algSeq, mem_image]
    constructor
    · rintro ⟨rfl | ⟨_, _, rfl⟩ | ⟨j', _, i, hi, rfl⟩, hm⟩
      · have : (0 : ℕ) = j.val := congrArg Fin.val hm; omega
      · have : (0 : ℕ) = j.val := congrArg Fin.val hm; omega
      · subst hm; exact ⟨i, mem_range.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Or.inr (Or.inr ⟨j, hj, i, mem_range.mp hi, rfl⟩), rfl⟩
  rw [hfilt, sum_image (fun _ _ _ _ h => congrArg Elem.i h)]
  have hconst : ∀ i ∈ range (2 ^ g),
      etaSqPos α β (algSeq M k) ⟨j, g, i⟩ =
        (2 : ℝ) ^ (-α * (k : ℝ) - β * ((g : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
          (2 : ℝ) ^ (-(g : ℝ)) := by
    intro i _
    simp [etaSqPos, algSeq_gZero]
  rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcancel : (2 : ℝ) ^ (g : ℕ) * (2 : ℝ) ^ (-(g : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero]
  calc (2 : ℝ) ^ g * ((2 : ℝ) ^ (-α * (k : ℝ) - β * ((g : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
          (2 : ℝ) ^ (-(g : ℝ)))
      = (2 : ℝ) ^ (-α * (k : ℝ) - β * ((g : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
          ((2 : ℝ) ^ g * (2 : ℝ) ^ (-(g : ℝ))) := by ring
    _ = _ := by rw [hcancel, mul_one]

private lemma algSeq_card {M : ℕ} (k : ℕ) :
    (algSeq M k).card = (k + 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val),
        2 ^ (if j.val ≤ k % M then k / M + 1 else k / M) := by
  unfold algSeq
  have hdis : Disjoint
      (insert (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M)
        ((range k).image (fun t => (⟨⟨0, Nat.zero_lt_succ M⟩, t + 1, 1⟩ : Elem M))))
      ((Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val)).biUnion (fun j =>
        (range (2 ^ (if j.val ≤ k % M then k / M + 1 else k / M))).image
          (fun i => (⟨j, if j.val ≤ k % M then k / M + 1 else k / M, i⟩ : Elem M)))) := by
    apply Finset.disjoint_left.mpr; intro e h1 h2
    simp only [mem_insert, mem_image, mem_range, mem_biUnion, mem_filter, mem_univ, true_and] at h1 h2
    rcases h2 with ⟨j, hj, _, _, rfl⟩
    rcases h1 with h | ⟨_, _, h⟩ <;> (have hm := congrArg (fun x => x.m.val) h; dsimp at hm; omega)
  rw [card_union_of_disjoint hdis]
  congr 1
  · have hnm : (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M) ∉
        (range k).image (fun t => ⟨⟨0, Nat.zero_lt_succ M⟩, t + 1, 1⟩) := by
      simp only [mem_image, mem_range, not_exists, not_and]
      intro t _ h; have := congrArg Elem.i h; simp at this
    rw [card_insert_of_notMem hnm,
      card_image_of_injective _ (fun a b h => by
        have := congrArg Elem.g h; simp at this; exact this),
      card_range]
  · rw [card_biUnion]
    · apply sum_congr rfl; intro j _
      rw [card_image_of_injective _ (fun _ _ h => congrArg Elem.i h), card_range]
    · intro j₁ _ j₂ _ hne
      apply Finset.disjoint_left.mpr; intro e h1 h2
      simp only [mem_image, mem_range] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne (congrArg Elem.m h).symm

private lemma algSeq_step {M : ℕ} (hM : 0 < M) (k : ℕ) :
    let jstar : Fin (M + 1) := ⟨k % M + 1, Nat.succ_lt_succ (Nat.mod_lt k hM)⟩
    let Mk : Finset (Elem M) :=
      insert (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M)
        ((range (2 ^ (k / M))).image (fun i => ⟨jstar, k / M, i⟩))
    Mk ⊆ algSeq M k ∧ Mk.Nonempty ∧ Mk.card = 1 + 2 ^ (k / M) ∧
    algSeq M (k + 1) = refineSet (algSeq M k) Mk := by
  dsimp only
  set ℓ := k / M
  set m := k % M
  have hm_lt : m < M := Nat.mod_lt k hM
  set jstar : Fin (M + 1) := ⟨m + 1, by omega⟩
  set Mk : Finset (Elem M) :=
    insert (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M)
      ((range (2 ^ ℓ)).image (fun i => ⟨jstar, ℓ, i⟩))
  have hMk_sub : Mk ⊆ algSeq M k := by
    intro e he; rw [mem_algSeq]
    simp only [Mk, mem_insert, mem_image, mem_range] at he
    rcases he with rfl | ⟨i, hi, rfl⟩
    · exact Or.inl rfl
    · have hnot : ¬ jstar.val ≤ m := by dsimp [jstar]; omega
      exact Or.inr (Or.inr ⟨jstar, by dsimp [jstar]; omega, i, by simpa [hnot, ℓ, m] using hi,
        by simp [hnot, ℓ, m]⟩)
  have hMk_ne : Mk.Nonempty := ⟨⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩, by simp [Mk]⟩
  have hMk_card : Mk.card = 1 + 2 ^ ℓ := by
    have hnm : (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M) ∉
        (range (2 ^ ℓ)).image (fun i => ⟨jstar, ℓ, i⟩) := by
      simp only [mem_image, mem_range, not_exists, not_and]
      intro i _ h; have := congrArg (fun x => x.m.val) h; dsimp [jstar] at this; omega
    rw [card_insert_of_notMem hnm,
      card_image_of_injective _ (fun _ _ h => congrArg Elem.i h), card_range]
    omega
  have hstep : algSeq M (k + 1) = refineSet (algSeq M k) Mk := by
    have hdivmod : (k + 1) / M = (if m + 1 = M then ℓ + 1 else ℓ) ∧
        (k + 1) % M = (if m + 1 = M then 0 else m + 1) := by
      have hk_eq : k = M * ℓ + m := (Nat.div_add_mod k M).symm
      by_cases hwrap : m + 1 = M
      · rw [if_pos hwrap, if_pos hwrap]
        have : k + 1 = M * (ℓ + 1) + 0 := by linarith
        rw [this, Nat.mul_add_div hM, Nat.mul_add_mod]; simp
      · rw [if_neg hwrap, if_neg hwrap]
        have hlt : m + 1 < M := by omega
        have : k + 1 = M * ℓ + (m + 1) := by linarith
        rw [this, Nat.mul_add_div hM, Nat.mul_add_mod,
          Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp
    have hchild_range : ∀ (j : Fin (M + 1)) (g : ℕ),
        ((range (2 ^ g)).image (fun i => (⟨j, g, i⟩ : Elem M))).biUnion
            (fun e => ({leftChild e, rightChild e} : Finset (Elem M))) =
          (range (2 ^ (g + 1))).image (fun i => ⟨j, g + 1, i⟩) := by
      intro j g; ext f
      simp only [mem_biUnion, mem_image, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl | rfl⟩
        · exact ⟨2 * i, by rw [pow_succ]; omega, rfl⟩
        · exact ⟨2 * i + 1, by rw [pow_succ]; omega, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨j, g, q / 2⟩, ⟨q / 2, by rw [pow_succ] at hq; omega, rfl⟩, ?_⟩
        by_cases hmod : q % 2 = 0
        · left; simp [leftChild]; omega
        · right; simp [rightChild]; omega
    ext e
    simp only [refineSet, mem_union, mem_sdiff, mem_biUnion, mem_insert, mem_singleton]
    have hzero_iff : (e.m.val = 0) →
        (e ∈ algSeq M (k + 1) ↔
          (e ∈ algSeq M k ∧ e ∉ Mk) ∨ ∃ a ∈ Mk, e = leftChild a ∨ e = rightChild a) := by
      intro hm0
      rw [mem_algSeq, mem_algSeq]
      simp only [Mk, mem_insert, mem_image, mem_range]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩ | ⟨j, hj, _, _, rfl⟩)
        · right; exact ⟨⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩, Or.inl rfl, Or.inl rfl⟩
        · by_cases htk : t = k
          · right; exact ⟨⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩, Or.inl rfl, Or.inr (by simp [htk, rightChild])⟩
          · left
            refine ⟨Or.inr (Or.inl ⟨t, by omega, rfl⟩), ?_⟩
            rintro (h | ⟨_, _, h⟩)
            · have := congrArg Elem.i h; simp at this
            · have := congrArg (fun x => x.m.val) h; dsimp [jstar] at this; omega
        · dsimp at hm0; omega
      · rintro (⟨rfl | ⟨t, ht, rfl⟩ | ⟨j, hj, _, _, rfl⟩, hnm⟩ | ⟨a, rfl | ⟨i, _, rfl⟩, hch⟩)
        · exact absurd (Or.inl rfl) hnm
        · exact Or.inr (Or.inl ⟨t, by omega, rfl⟩)
        · dsimp at hm0; omega
        · rcases hch with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨k, Nat.lt_succ_self k, rfl⟩)
        · rcases hch with rfl | rfl <;> (simp [leftChild, rightChild, jstar] at hm0)
    have hpos_iff : (1 ≤ e.m.val) →
        (e ∈ algSeq M (k + 1) ↔
          (e ∈ algSeq M k ∧ e ∉ Mk) ∨ ∃ a ∈ Mk, e = leftChild a ∨ e = rightChild a) := by
      intro hm1
      have hj_eq : ∀ j : Fin (M + 1), 1 ≤ j.val →
          (if j.val ≤ (k + 1) % M then (k + 1) / M + 1 else (k + 1) / M) =
            if j = jstar then ℓ + 1 else (if j.val ≤ m then ℓ + 1 else ℓ) := by
        intro j hj
        rw [hdivmod.1, hdivmod.2]
        by_cases hwrap : m + 1 = M
        · rw [if_pos hwrap, if_pos hwrap, if_neg (by omega : ¬ j.val ≤ 0)]
          split_ifs with hjeq hjle
          · rfl
          · rfl
          · have hneq : j.val ≠ m + 1 := fun h => hjeq (Fin.ext h)
            have hlt := j.isLt; omega
        · rw [if_neg hwrap, if_neg hwrap]
          by_cases hjeq : j = jstar
          · subst hjeq; simp [jstar]
          · have hne_v : j.val ≠ m + 1 := fun h => hjeq (Fin.ext h)
            simp only [hjeq, ↓reduceIte]
            by_cases hle : j.val ≤ m
            · rw [if_pos (by omega), if_pos hle]
            · rw [if_neg (by omega), if_neg hle]
      rw [mem_algSeq, mem_algSeq]
      simp only [Mk, mem_insert, mem_image, mem_range]
      constructor
      · rintro (rfl | ⟨_, _, rfl⟩ | ⟨j, hj, i, hi, rfl⟩)
        · simp at hm1
        · simp at hm1
        · have hge := hj_eq j hj
          rw [hge] at hi
          by_cases hjj : j = jstar
          · subst hjj
            simp only [↓reduceIte] at hi hge
            right
            refine ⟨⟨jstar, ℓ, i / 2⟩, Or.inr ⟨i / 2, by rw [pow_succ] at hi; omega, rfl⟩, ?_⟩
            by_cases hmod : i % 2 = 0
            · left; exact elem_ext rfl hge (by simp [leftChild]; omega)
            · right; exact elem_ext rfl hge (by simp [rightChild]; omega)
          · simp only [hjj, ↓reduceIte] at hi hge
            left
            refine ⟨Or.inr (Or.inr ⟨j, hj, i, by simpa [ℓ, m] using hi, by simp [hge, ℓ, m]⟩), ?_⟩
            rintro (h | ⟨_, _, h⟩)
            · have := congrArg (fun x => x.m.val) h; dsimp at this; omega
            · exact hjj (congrArg Elem.m h).symm
      · rintro (⟨rfl | ⟨_, _, rfl⟩ | ⟨j, hj, i, hi, rfl⟩, hnm⟩ | ⟨a, rfl | ⟨i, hi, rfl⟩, hch⟩)
        · dsimp at hm1; omega
        · dsimp at hm1; omega
        · have hne : j ≠ jstar := by
            intro heq; subst heq
            have hnot : ¬ jstar.val ≤ m := by dsimp [jstar]; omega
            change i < 2 ^ (if jstar.val ≤ m then ℓ + 1 else ℓ) at hi
            rw [if_neg hnot] at hi
            exact hnm (Or.inr ⟨i, hi, elem_ext rfl (by change ℓ = if jstar.val ≤ m then ℓ + 1 else ℓ; rw [if_neg hnot]) rfl⟩)
          have hge := hj_eq j hj
          simp only [hne, ↓reduceIte] at hge
          exact Or.inr (Or.inr ⟨j, hj, i, by simpa [hge, ℓ, m] using hi, elem_ext rfl (by simp [hge, ℓ, m]) rfl⟩)
        · rcases hch with rfl | rfl <;> simp [leftChild, rightChild] at hm1
        · have hge := hj_eq jstar (by dsimp [jstar]; omega)
          simp only [↓reduceIte] at hge
          rcases hch with rfl | rfl
          · exact Or.inr (Or.inr ⟨jstar, by dsimp [jstar]; omega, 2 * i,
              by simp only [hge]; rw [pow_succ]; omega,
              elem_ext rfl (by simp [leftChild, hge]) rfl⟩)
          · exact Or.inr (Or.inr ⟨jstar, by dsimp [jstar]; omega, 2 * i + 1,
              by simp only [hge]; rw [pow_succ]; omega,
              elem_ext rfl (by simp [rightChild, hge]) rfl⟩)
    by_cases hm0 : e.m.val = 0
    · exact hzero_iff hm0
    · exact hpos_iff (by omega)
  exact ⟨hMk_sub, hMk_ne, hMk_card, hstep⟩


private lemma refineSet_empty {M : ℕ} (T : Finset (Elem M)) : refineSet T ∅ = T := by
  simp [refineSet]

private lemma refineSet_insert {M : ℕ} {T S : Finset (Elem M)} (hinv : Inv T)
    {e : Elem M} (heT : e ∈ T) (hS : S ⊆ T) (heS : e ∉ S) :
    refineSet T (insert e S) = refineOne (refineSet T S) e := by
  have ⟨hl_n, hr_n⟩ := children_not_mem hinv heT
  have hch_dis : ∀ a ∈ S, leftChild a ≠ e ∧ rightChild a ≠ e := by
    intro a ha; constructor
    · intro h
      have := hinv.disj a (hS ha) e heT e (h ▸ isDesc_leftChild a) (isDesc_refl e)
      have := congrArg Elem.g (this ▸ h); simp [leftChild] at this
    · intro h
      have := hinv.disj a (hS ha) e heT e (h ▸ isDesc_rightChild a) (isDesc_refl e)
      have := congrArg Elem.g (this ▸ h); simp [rightChild] at this
  ext f
  simp only [refineSet, refineOne, mem_union, mem_sdiff, mem_biUnion, mem_insert, mem_singleton,
    mem_erase]
  constructor
  · rintro (⟨hfT, hfn⟩ | ⟨a, rfl | haS, hch⟩)
    · push Not at hfn; exact Or.inl ⟨hfn.1, Or.inl ⟨hfT, hfn.2⟩⟩
    · exact Or.inr hch
    · have hne : f ≠ e := by rcases hch with rfl | rfl; exact (hch_dis a haS).1; exact (hch_dis a haS).2
      exact Or.inl ⟨hne, Or.inr ⟨a, haS, hch⟩⟩
  · rintro (⟨hne, ⟨hfT, hfS⟩ | ⟨a, haS, hch⟩⟩ | hch)
    · exact Or.inl ⟨hfT, by simp [hne, hfS]⟩
    · exact Or.inr ⟨a, Or.inr haS, hch⟩
    · exact Or.inr ⟨e, Or.inl rfl, hch⟩

private lemma admissible_refineSet {M : ℕ} {T S : Finset (Elem M)}
    (hT : Admissible M T) (hS : S ⊆ T) : Admissible M (refineSet T S) := by
  have hinv := inv_of_admissible hT
  induction S using Finset.induction_on with
  | empty => simpa [refineSet_empty] using hT
  | @insert e S heS ih =>
    have heT : e ∈ T := hS (mem_insert_self e S)
    have hS' : S ⊆ T := fun x hx => hS (mem_insert_of_mem hx)
    rw [refineSet_insert hinv heT hS' heS]
    refine Admissible.step (ih hS') ?_
    simp [refineSet, heT, heS]

private lemma admissible_algSeq {M : ℕ} (hM : 0 < M) (k : ℕ) : Admissible M (algSeq M k) := by
  induction k with
  | zero => rw [algSeq_zero]; exact Admissible.init
  | succ k ih =>
    rcases algSeq_step hM k with ⟨hsub, _, _, hst⟩
    rw [hst]
    exact admissible_refineSet ih hsub

private lemma algSeq_thm10 (M : ℕ) (hM : 0 < M) (θ s₀ α β K γ S : ℝ)
    (hs₀ : 0 < s₀) (hβ : β = s₀) (hαM : α * (M : ℝ) = s₀ / 2)
    (hK_gt1 : 1 < K) (hS_pos : 0 < S) (hγ_pos : 0 < γ) (hγ_lt_half : γ < θ / 2)
    (hK_inv : 1 / K = θ - γ) (_hθγ_pos : 0 < θ - γ)
    (hS_def : S = ∑ j ∈ range M, (2 : ℝ) ^ (-β * (j : ℝ) / (M : ℝ)))
    (hS_eq_doerfler : 1 / K + (1 - 1 / K) / S = θ)
    (hKS : γ * (K / (K - 1) * S) = 1) :
    ∃ seq : ℕ → Finset (Elem M),
      seq 0 = initPart M ∧
      (∀ k : ℕ, ∃ Mk : Finset (Elem M), Mk ⊆ seq k ∧ Mk.Nonempty ∧
        θ * totalEtaSq α β K (seq k) ≤ ∑ e ∈ Mk, etaSq α β K (seq k) e ∧
        (∀ M' : Finset (Elem M), M' ⊆ seq k →
          θ * totalEtaSq α β K (seq k) ≤ ∑ e ∈ M', etaSq α β K (seq k) e →
          Mk.card ≤ M'.card) ∧
        seq (k + 1) = refineSet (seq k) Mk) ∧
      (∀ B : ℝ, ∃ k : ℕ,
        B < ((seq k).card - (initPart M).card : ℝ) ^ s₀ *
          Real.sqrt (totalEtaSq α β K (seq k))) := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨algSeq M, algSeq_zero M, ?_, ?_⟩
  · intro k
    obtain ⟨hMk_sub, hMk_ne, hMk_card, hstep⟩ := algSeq_step hM k
    set ℓ := k / M
    set m := k % M
    have hm_lt : m < M := Nat.mod_lt k hM
    set jstar : Fin (M + 1) := ⟨m + 1, by omega⟩
    set Mk : Finset (Elem M) :=
      insert (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M)
        ((range (2 ^ ℓ)).image (fun i => ⟨jstar, ℓ, i⟩))
    set w0 : ℝ := (2 : ℝ) ^ (-α * (k : ℝ) - β * ((ℓ : ℝ) + (m : ℝ) / (M : ℝ))) *
      (2 : ℝ) ^ (-(ℓ : ℝ))
    have hw0_pos : 0 < w0 := by positivity
    have hpos_sum_tot :
        ∑ f ∈ (algSeq M k).filter (fun f => 1 ≤ f.m.val), etaSqPos α β (algSeq M k) f =
          S * ((2 : ℝ) ^ ℓ * w0) := by
      have hpart : (algSeq M k).filter (fun f => 1 ≤ f.m.val) =
          (Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val)).biUnion
            (fun j => (algSeq M k).filter (fun f => f.m = j)) := by
        ext f; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨hf, hm1⟩; exact ⟨f.m, hm1, hf, rfl⟩
        · rintro ⟨j, hj, hf, rfl⟩; exact ⟨hf, hj⟩
      rw [hpart, sum_biUnion]
      · have heach : ∀ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val),
            ∑ f ∈ (algSeq M k).filter (fun f => f.m = j), etaSqPos α β (algSeq M k) f =
              (2 : ℝ) ^ (-β * (((if j.val ≤ m then j.val + M - 1 - m else j.val - 1 - m : ℕ) : ℝ) / (M : ℝ))) *
                ((2 : ℝ) ^ ℓ * w0) := by
          intro j hj
          have hj1 : 1 ≤ j.val := (mem_filter.mp hj).2
          rw [algSeq_pos_sum hM α β k j hj1]
          have h2w : (2 : ℝ) ^ ℓ * w0 =
              (2 : ℝ) ^ (-α * (k : ℝ) - β * ((ℓ : ℝ) + (m : ℝ) / (M : ℝ))) := by
            dsimp [w0]
            have hcancel : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℝ)) = 1 := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                add_neg_cancel, Real.rpow_zero]
            calc (2 : ℝ) ^ ℓ *
                  ((2 : ℝ) ^ (-α * (k : ℝ) - β * ((ℓ : ℝ) + (m : ℝ) / (M : ℝ))) *
                    (2 : ℝ) ^ (-(ℓ : ℝ)))
                = (2 : ℝ) ^ (-α * (k : ℝ) - β * ((ℓ : ℝ) + (m : ℝ) / (M : ℝ))) *
                    ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℝ))) := by ring
              _ = _ := by rw [hcancel, mul_one]
          rw [h2w, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hMne : (M : ℝ) ≠ 0 := hM_rpos.ne'
          change (-α * (k : ℝ) - β * (((if j.val ≤ m then ℓ + 1 else ℓ : ℕ) : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ))) =
            -β * (((if j.val ≤ m then j.val + M - 1 - m else j.val - 1 - m : ℕ) : ℝ) / (M : ℝ)) +
            (-α * (k : ℝ) - β * ((ℓ : ℝ) + (m : ℝ) / (M : ℝ)))
          by_cases hle : j.val ≤ m
          · simp only [hle, ↓reduceIte]
            have hc1 : ((j.val + M - 1 - m : ℕ) : ℝ) = (j.val : ℝ) + (M : ℝ) - 1 - (m : ℝ) := by
              have h1 : j.val + M - 1 - m + m + 1 = j.val + M := by omega
              have h1r : ((j.val + M - 1 - m : ℕ) : ℝ) + m + 1 = j.val + M := by exact_mod_cast h1
              linarith
            have hc2 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
              have h1 : j.val - 1 + 1 = j.val := by omega
              have h1r : ((j.val - 1 : ℕ) : ℝ) + 1 = j.val := by exact_mod_cast h1
              linarith
            rw [hc1, hc2]; push_cast
            field_simp [hMne]; ring
          · simp only [hle, ↓reduceIte]
            have hc1 : ((j.val - 1 - m : ℕ) : ℝ) = (j.val : ℝ) - 1 - (m : ℝ) := by
              have h1 : j.val - 1 - m + m + 1 = j.val := by omega
              have h1r : ((j.val - 1 - m : ℕ) : ℝ) + m + 1 = j.val := by exact_mod_cast h1
              linarith
            have hc2 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
              have h1 : j.val - 1 + 1 = j.val := by omega
              have h1r : ((j.val - 1 : ℕ) : ℝ) + 1 = j.val := by exact_mod_cast h1
              linarith
            rw [hc1, hc2]
            field_simp [hMne]; ring
        rw [sum_congr rfl heach, ← sum_mul]
        congr 1
        rw [hS_def]
        refine Finset.sum_bij
          (fun j _ => if j.val ≤ m then j.val + M - 1 - m else j.val - 1 - m)
          ?_ ?_ ?_ ?_
        · intro j hj; have hj1 := (mem_filter.mp hj).2; rw [mem_range]
          split_ifs <;> omega
        · intro j₁ h1 j₂ h2 heq
          have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
          ext; split_ifs at heq <;> omega
        · intro r hr; rw [mem_range] at hr
          let jv := if r + m < M then r + m + 1 else r + m + 1 - M
          refine ⟨⟨jv, by dsimp [jv]; split_ifs <;> omega⟩,
            by simp [jv]; split_ifs <;> omega, ?_⟩
          dsimp [jv]; split_ifs <;> omega
        · intro j _; congr 1; ring
      · intro j₁ _ j₂ _ hne
        apply Finset.disjoint_left.mpr; intro f h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have htot_eq : totalEtaSq α β K (algSeq M k) = (K / (K - 1)) * S * ((2 : ℝ) ^ ℓ * w0) := by
      have hinv : Inv (algSeq M k) := inv_of_admissible (admissible_algSeq hM k)
      rw [totalEtaSq_eq hK_gt1 hinv, hpos_sum_tot]; ring
    have hMk_sum : ∑ e ∈ Mk, etaSq α β K (algSeq M k) e =
        θ * totalEtaSq α β K (algSeq M k) := by
      have hnm : (⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ : Elem M) ∉
          (range (2 ^ ℓ)).image (fun i => (⟨jstar, ℓ, i⟩ : Elem M)) := by
        intro h
        rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
        have hm0 := congrArg (fun x => x.m.val) heq
        dsimp [jstar] at hm0; omega
      rw [sum_insert hnm, sum_image (fun _ _ _ _ h => congrArg Elem.i h)]
      have h0 : etaSq α β K (algSeq M k) ⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩ =
          (1 / (K - 1)) * (S * ((2 : ℝ) ^ ℓ * w0)) := by
        unfold etaSq; rw [if_neg (by decide : ¬ 1 ≤ (0 : ℕ)), if_pos rfl, hpos_sum_tot]
      have h1 : ∑ i ∈ range (2 ^ ℓ), etaSq α β K (algSeq M k) ⟨jstar, ℓ, i⟩ =
          (2 : ℝ) ^ ℓ * w0 := by
        have hc : ∀ i ∈ range (2 ^ ℓ), etaSq α β K (algSeq M k) ⟨jstar, ℓ, i⟩ = w0 := by
          intro i _
          unfold etaSq
          rw [if_pos (show 1 ≤ jstar.val by dsimp [jstar]; omega)]
          unfold etaSqPos
          rw [algSeq_gZero]
          dsimp only [jstar, w0]
          rw [Nat.add_sub_cancel]
        rw [sum_congr rfl hc, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [h0, h1, htot_eq]
      have hKne : K ≠ 0 := by linarith
      have hK1ne : K - 1 ≠ 0 := by linarith
      have hSne : S ≠ 0 := hS_pos.ne'
      have hrel : 1 / (K - 1) * S + 1 = θ * (K / (K - 1) * S) := by
        have hmul := congrArg (fun x => x * (K / (K - 1) * S)) hS_eq_doerfler
        calc 1 / (K - 1) * S + 1
            = (1 / K + (1 - 1 / K) / S) * (K / (K - 1) * S) := by
                field_simp [hKne, hK1ne, hSne]
          _ = θ * (K / (K - 1) * S) := hmul
      calc 1 / (K - 1) * (S * ((2 : ℝ) ^ ℓ * w0)) + (2 : ℝ) ^ ℓ * w0
          = (1 / (K - 1) * S + 1) * ((2 : ℝ) ^ ℓ * w0) := by ring
        _ = θ * (K / (K - 1) * S * ((2 : ℝ) ^ ℓ * w0)) := by rw [hrel]; ring
    have helem_le : ∀ e ∈ algSeq M k, e.m.val ≠ 0 → etaSq α β K (algSeq M k) e ≤ w0 := by
      intro e he hm_ne
      have hm1 : 1 ≤ e.m.val := by omega
      simp only [etaSq, hm1, ↓reduceIte, etaSqPos, algSeq_gZero]
      rw [mem_algSeq] at he
      rcases he with rfl | ⟨_, _, rfl⟩ | ⟨j, _, i, _, rfl⟩
      · simp at hm1
      · simp at hm1
      · dsimp [w0]
        change (2 : ℝ) ^ (-α * (k : ℝ) - β * (((if j.val ≤ m then ℓ + 1 else ℓ : ℕ) : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ))) *
            (2 : ℝ) ^ (-((if j.val ≤ m then ℓ + 1 else ℓ : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-α * (k : ℝ) - β * ((ℓ : ℝ) + (m : ℝ) / (M : ℝ))) * (2 : ℝ) ^ (-(ℓ : ℝ))
        by_cases hle : j.val ≤ m
        · simp only [hle, ↓reduceIte]
          apply mul_le_mul
          · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (m : ℝ) / (M : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) + ((j.val - 1 : ℕ) : ℝ) / (M : ℝ) - (ℓ : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one]
              have hmlt : (m : ℝ) < (M : ℝ) := by exact_mod_cast hm_lt
              have hjm : (m : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_rpos).mpr hmlt
              have hnn : 0 ≤ ((j.val - 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
              linarith
            nlinarith
          · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (ℓ : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ ℓ
            linarith
          · positivity
          · positivity
        · simp only [hle, ↓reduceIte]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (m : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ j.val - 1)
          have hdiv : (m : ℝ) / (M : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right this hM_rpos.le
          nlinarith
    refine ⟨Mk, hMk_sub, hMk_ne, hMk_sum.ge, ?_, hstep⟩
    intro M' hM'_sub hM'_sum
    let e₀ : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, k, 0⟩
    by_cases hz : e₀ ∈ M'
    · have he₀_val : etaSq α β K (algSeq M k) e₀ = (1 / K) * totalEtaSq α β K (algSeq M k) := by
        rw [htot_eq]
        unfold etaSq; rw [if_neg (by dsimp [e₀]; decide), if_pos rfl, hpos_sum_tot]
        have hKne : K ≠ 0 := by linarith
        have hK1ne : K - 1 ≠ 0 := by linarith
        field_simp [hKne, hK1ne]
      have hrest_ge : (2 : ℝ) ^ ℓ * w0 ≤ ∑ e ∈ M'.erase e₀, etaSq α β K (algSeq M k) e := by
        have hsplit := add_sum_erase M' (etaSq α β K (algSeq M k)) hz
        have hgap : (θ - 1 / K) * totalEtaSq α β K (algSeq M k) = (2 : ℝ) ^ ℓ * w0 := by
          rw [htot_eq, hK_inv]
          have hK1ne : K - 1 ≠ 0 := by linarith
          have hS_ne : S ≠ 0 := hS_pos.ne'
          have hθγ : θ - (θ - γ) = γ := by ring
          rw [hθγ]

          calc γ * (K / (K - 1) * S * ((2 : ℝ) ^ ℓ * w0))
              = (γ * (K / (K - 1) * S)) * ((2 : ℝ) ^ ℓ * w0) := by ring
            _ = _ := by rw [hKS, one_mul]
        linarith
      have hrest_le : ∑ e ∈ M'.erase e₀, etaSq α β K (algSeq M k) e ≤
          ((M'.erase e₀).card : ℝ) * w0 := by
        calc ∑ e ∈ M'.erase e₀, etaSq α β K (algSeq M k) e
            ≤ ∑ _e ∈ M'.erase e₀, w0 := by
              apply sum_le_sum; intro e he
              have he_ne := (mem_erase.mp he).1
              have he_alg := hM'_sub (mem_erase.mp he).2
              by_cases hm0 : e.m.val = 0
              · have hi_ne : e.i ≠ 0 := by
                  intro hi0
                  rw [mem_algSeq] at he_alg
                  rcases he_alg with rfl | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩
                  · exact he_ne rfl
                  · simp at hi0
                  · dsimp at hm0; omega
                simp [etaSq, hm0, hi_ne, hw0_pos.le]
              · exact helem_le e he_alg hm0
          _ = ((M'.erase e₀).card : ℝ) * w0 := by rw [sum_const, nsmul_eq_mul]
      have hcard_ge : (2 : ℝ) ^ ℓ ≤ ((M'.erase e₀).card : ℝ) :=
        le_of_mul_le_mul_right (le_trans hrest_ge hrest_le) hw0_pos
      have hcard_nat : 2 ^ ℓ ≤ (M'.erase e₀).card := by exact_mod_cast hcard_ge
      rw [card_erase_of_mem hz] at hcard_nat
      have hpos_card : 1 ≤ M'.card := card_pos.mpr ⟨e₀, hz⟩
      omega
    · have hM'_le : ∑ e ∈ M', etaSq α β K (algSeq M k) e ≤ (M'.card : ℝ) * w0 := by
        calc ∑ e ∈ M', etaSq α β K (algSeq M k) e
            ≤ ∑ _e ∈ M', w0 := by
              apply sum_le_sum; intro e he
              have he_alg := hM'_sub he
              by_cases hm0 : e.m.val = 0
              · have hi_ne : e.i ≠ 0 := by
                  intro hi0
                  rw [mem_algSeq] at he_alg
                  rcases he_alg with rfl | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩
                  · exact hz he
                  · simp at hi0
                  · dsimp at hm0; omega
                simp [etaSq, hm0, hi_ne, hw0_pos.le]
              · exact helem_le e he_alg hm0
          _ = (M'.card : ℝ) * w0 := by rw [sum_const, nsmul_eq_mul]
      have hθ_tot : θ * totalEtaSq α β K (algSeq M k) = (θ / γ) * ((2 : ℝ) ^ ℓ * w0) := by
        rw [htot_eq]

        have hγne : γ ≠ 0 := hγ_pos.ne'
        calc θ * (K / (K - 1) * S * ((2 : ℝ) ^ ℓ * w0))
            = (θ / γ) * (γ * (K / (K - 1) * S)) * ((2 : ℝ) ^ ℓ * w0) := by field_simp [hγne]
          _ = (θ / γ) * ((2 : ℝ) ^ ℓ * w0) := by rw [hKS, mul_one]
      have hcard_gt : 2 * (2 : ℝ) ^ ℓ < (M'.card : ℝ) := by
        have h2 : 2 < θ / γ := by rw [lt_div_iff₀ hγ_pos]; linarith
        have h3 : (θ / γ) * ((2 : ℝ) ^ ℓ * w0) ≤ (M'.card : ℝ) * w0 := by
          linarith [hθ_tot, hM'_sum, hM'_le]
        have h4 : (θ / γ) * (2 : ℝ) ^ ℓ ≤ (M'.card : ℝ) :=
          le_of_mul_le_mul_right (by linarith) hw0_pos
        have h5 : 2 * (2 : ℝ) ^ ℓ < (θ / γ) * (2 : ℝ) ^ ℓ :=
          mul_lt_mul_of_pos_right h2 (by positivity)
        linarith
      have hcard_nat : 2 * 2 ^ ℓ < M'.card := by exact_mod_cast hcard_gt
      have hpow_ge : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide)
      omega
  · intro B
    have hinit_card : (initPart M).card = M + 1 := by
      rw [initPart, card_image_of_injective _ (fun _ _ h => congrArg Elem.m h), card_univ,
        Fintype.card_fin]
    let E₀ := Real.sqrt (totalEtaSq α β K (initPart M))
    have hE₀_pos : 0 < E₀ := by
      apply Real.sqrt_pos_of_pos
      rw [totalEtaSq_eq hK_gt1 (inv_init M)]
      apply mul_pos (div_pos (by linarith) (by linarith))
      apply sum_pos (fun f _ => by unfold etaSqPos; positivity)
      refine ⟨⟨⟨1, by omega⟩, 0, 0⟩, mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨⟨1, by omega⟩, mem_univ _, rfl⟩, by simp⟩⟩
    have hpos_M : 0 < (M : ℝ) ^ s₀ * E₀ := by positivity
    have hc_pos : 0 < (s₀ / 4) * Real.log 2 := mul_pos (by linarith) (Real.log_pos (by norm_num))
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (max B 0 / ((M : ℝ) ^ s₀ * E₀ * ((s₀ / 4) * Real.log 2)))
    let ℓ := max ℓ₀ 1
    have hℓ_ge1 : 1 ≤ ℓ := le_max_right _ _
    refine ⟨ℓ * M, ?_⟩
    have hcard_ℓM : (algSeq M (ℓ * M)).card = (ℓ * M + 1) + M * 2 ^ ℓ := by
      rw [algSeq_card, Nat.mul_div_cancel ℓ hM, Nat.mul_mod_left]
      congr 1
      have hfilt_c : (Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val)).card = M := by
        have : Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val) =
            Finset.univ.erase ⟨0, Nat.zero_lt_succ M⟩ := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
          exact ⟨fun h heq => by subst heq; exact absurd h (by simp),
                 fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))⟩
        rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      have heach : ∀ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val),
          2 ^ (if j.val ≤ 0 then ℓ + 1 else ℓ) = 2 ^ ℓ := by
        intro j hj; have := (mem_filter.mp hj).2; simp [show ¬ j.val ≤ 0 by omega]
      rw [sum_congr rfl heach, sum_const, hfilt_c, smul_eq_mul]
    have hdiff_ge : (M : ℝ) * (2 : ℝ) ^ ℓ ≤
        ((algSeq M (ℓ * M)).card - (initPart M).card : ℝ) := by
      rw [hcard_ℓM, hinit_card]; push_cast
      have : (M : ℝ) ≤ (ℓ : ℝ) * (M : ℝ) := by
        have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
        nlinarith
      linarith
    have htot_ℓM : totalEtaSq α β K (algSeq M (ℓ * M)) =
        (2 : ℝ) ^ (-(α * (M : ℝ) + β) * (ℓ : ℝ)) * totalEtaSq α β K (initPart M) := by
      have hinv_ℓ : Inv (algSeq M (ℓ * M)) := inv_of_admissible (admissible_algSeq hM (ℓ * M))
      rw [totalEtaSq_eq hK_gt1 hinv_ℓ, totalEtaSq_eq hK_gt1 (inv_init M)]
      suffices h : ∑ f ∈ (algSeq M (ℓ * M)).filter (fun f => 1 ≤ f.m.val),
            etaSqPos α β (algSeq M (ℓ * M)) f =
          (2 : ℝ) ^ (-(α * (M : ℝ) + β) * (ℓ : ℝ)) *
            ∑ f ∈ (initPart M).filter (fun f => 1 ≤ f.m.val), etaSqPos α β (initPart M) f by
        rw [h]; ring
      have hpart : (algSeq M (ℓ * M)).filter (fun f => 1 ≤ f.m.val) =
          (Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val)).biUnion
            (fun j => (algSeq M (ℓ * M)).filter (fun f => f.m = j)) := by
        ext f; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨hf, hm1⟩; exact ⟨f.m, hm1, hf, rfl⟩
        · rintro ⟨j, hj, hf, rfl⟩; exact ⟨hf, hj⟩
      rw [hpart, sum_biUnion]
      · have hinit_f : (initPart M).filter (fun f => 1 ≤ f.m.val) =
            (Finset.univ.filter (fun j : Fin (M + 1) => 1 ≤ j.val)).image (fun j => ⟨j, 0, 0⟩) := by
          ext f; simp only [mem_filter, initPart, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl⟩, hm⟩; exact ⟨j, hm, rfl⟩
          · rintro ⟨j, hm, rfl⟩; exact ⟨⟨j, rfl⟩, hm⟩
        rw [hinit_f, sum_image (fun _ _ _ _ h => congrArg Elem.m h), mul_sum]
        apply sum_congr rfl; intro j hj
        have hj1 := (mem_filter.mp hj).2
        rw [algSeq_pos_sum hM α β (ℓ * M) j hj1, Nat.mul_div_cancel ℓ hM, Nat.mul_mod_left]
        simp only [show ¬ j.val ≤ 0 by omega, ↓reduceIte]
        have hg0_init : gZero (initPart M) = 0 := by
          rw [← algSeq_zero M]; exact algSeq_gZero 0
        unfold etaSqPos; rw [hg0_init]
        simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, mul_zero, zero_add, zero_sub]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      · intro j₁ _ j₂ _ hne
        apply Finset.disjoint_left.mpr; intro f h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hpow_ge : (M : ℝ) ^ s₀ * (2 : ℝ) ^ (s₀ * (ℓ : ℝ)) ≤
        ((algSeq M (ℓ * M)).card - (initPart M).card : ℝ) ^ s₀ := by
      calc (M : ℝ) ^ s₀ * (2 : ℝ) ^ (s₀ * (ℓ : ℝ))
          = ((M : ℝ) * (2 : ℝ) ^ ℓ) ^ s₀ := by
            rw [Real.mul_rpow hM_rpos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) ℓ,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 2; ring
        _ ≤ ((algSeq M (ℓ * M)).card - (initPart M).card : ℝ) ^ s₀ :=
            Real.rpow_le_rpow (by positivity) hdiff_ge hs₀.le
    have hsqrt_ℓM : Real.sqrt (totalEtaSq α β K (algSeq M (ℓ * M))) =
        (2 : ℝ) ^ (-(α * (M : ℝ) + β) * (ℓ : ℝ) / 2) * E₀ := by
      rw [htot_ℓM, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have hexp_comb : (2 : ℝ) ^ (s₀ * (ℓ : ℝ)) * (2 : ℝ) ^ (-(α * (M : ℝ) + β) * (ℓ : ℝ) / 2) =
        (2 : ℝ) ^ ((s₀ / 4) * (ℓ : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hαM, hβ]; congr 1; ring
    have hexp_big : (s₀ / 4) * Real.log 2 * (ℓ : ℝ) < (2 : ℝ) ^ ((s₀ / 4) * (ℓ : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (Real.log 2 * ((s₀ / 4) * (ℓ : ℝ)))]
    have hB_lt : B < (M : ℝ) ^ s₀ * E₀ * ((s₀ / 4) * Real.log 2 * (ℓ : ℝ)) := by
      have h1 : max B 0 / ((M : ℝ) ^ s₀ * E₀ * ((s₀ / 4) * Real.log 2)) < (ℓ : ℝ) :=
        lt_of_lt_of_le hℓ₀ (by exact_mod_cast le_max_left ℓ₀ 1)
      have h2 := (div_lt_iff₀ (mul_pos hpos_M hc_pos)).mp h1
      have h3 : B ≤ max B 0 := le_max_left _ _
      linarith
    calc B < (M : ℝ) ^ s₀ * E₀ * ((s₀ / 4) * Real.log 2 * (ℓ : ℝ)) := hB_lt
      _ < (M : ℝ) ^ s₀ * E₀ * (2 : ℝ) ^ ((s₀ / 4) * (ℓ : ℝ)) :=
          mul_lt_mul_of_pos_left hexp_big hpos_M
      _ = (M : ℝ) ^ s₀ * (2 : ℝ) ^ (s₀ * (ℓ : ℝ)) *
            ((2 : ℝ) ^ (-(α * (M : ℝ) + β) * (ℓ : ℝ) / 2) * E₀) := by
          rw [← hexp_comb]; ring
      _ ≤ ((algSeq M (ℓ * M)).card - (initPart M).card : ℝ) ^ s₀ *
            Real.sqrt (totalEtaSq α β K (algSeq M (ℓ * M))) := by
          rw [hsqrt_ℓM]
          exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)


end Arxiv200310940C2

open Finset OMA.S_arxiv_2003_10940_c2 Arxiv200310940C2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10940_c2.main := by
  intro θ ε s₀ hθ0 hθ1 hε hs₀
  let β : ℝ := s₀
  have hβ : 0 < β := hs₀
  let δ₀ : ℝ := min ε (θ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hε (by linarith)
  let L : ℝ := 1 + (1 - θ) / δ₀
  rcases exists_large_M hβ (L := L) with ⟨M, hM2, hS_gt⟩
  have hM : 0 < M := by omega
  set S : ℝ := ∑ j ∈ range M, (2 : ℝ) ^ (-β * (j : ℝ) / (M : ℝ))
  have hS_pos : 0 < S := by
    have : 0 < (1 - θ) / δ₀ := div_pos (by linarith) hδ₀_pos
    linarith
  have hS_sub_pos : 0 < S - 1 := by
    have : 0 < (1 - θ) / δ₀ := div_pos (by linarith) hδ₀_pos
    linarith
  let γ : ℝ := (1 - θ) / (S - 1)
  have hγ_pos : 0 < γ := div_pos (by linarith) hS_sub_pos
  have hγ_lt_δ : γ < δ₀ := by
    dsimp [γ]; rw [div_lt_iff₀ hS_sub_pos]
    have : (1 - θ) / δ₀ < S - 1 := by linarith
    have := mul_lt_mul_of_pos_right this hδ₀_pos
    have hd : (1 - θ) / δ₀ * δ₀ = 1 - θ := by field_simp
    linarith
  have hγ_lt_ε : γ < ε := lt_of_lt_of_le hγ_lt_δ (min_le_left _ _)
  have hγ_lt_half : γ < θ / 2 := lt_of_lt_of_le hγ_lt_δ (min_le_right _ _)
  let K : ℝ := 1 / (θ - γ)
  have hθγ_pos : 0 < θ - γ := by linarith
  have hθγ_lt1 : θ - γ < 1 := by linarith
  have hK_gt1 : 1 < K := by dsimp [K]; rw [one_lt_div hθγ_pos]; exact hθγ_lt1
  have hK_inv : 1 / K = θ - γ := by dsimp [K]; field_simp
  have hK_lt_θ : 1 / K < θ := by linarith
  have hθ_lt_Kε : θ < 1 / K + ε := by linarith
  have hS_eq_doerfler : 1 / K + (1 - 1 / K) / S = θ := by
    rw [hK_inv]
    have hγS : γ * (S - 1) = 1 - θ := by dsimp [γ]; field_simp
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp [hS_ne]; linarith
  have hKS : γ * (K / (K - 1) * S) = 1 := by
    have h2 : γ * (S - 1) = 1 - θ := by dsimp [γ]; field_simp
    have h3 : γ * S = 1 - θ + γ := by linarith
    have hd : 1 - θ + γ ≠ 0 := by linarith
    have hK_eq : K / (K - 1) = 1 / (1 - θ + γ) := by
      have hK1 : K - 1 = (1 - θ + γ) / (θ - γ) := by
        dsimp [K]; field_simp [hθγ_pos.ne']; ring
      rw [hK1]; dsimp [K]; field_simp [hθγ_pos.ne', hd]
    rw [hK_eq]; field_simp [hd]; exact h3
  let α : ℝ := s₀ / (2 * (M : ℝ))
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hα : 0 < α := div_pos hs₀ (by positivity)
  have hA1 : ∀ T Tstar, Admissible M T → Refines M T Tstar →
      |Real.sqrt (∑ e ∈ T ∩ Tstar, etaSq α β K T e) -
        Real.sqrt (∑ e ∈ T ∩ Tstar, etaSq α β K Tstar e)| ≤
        Real.sqrt (distSq α β K T Tstar) := by
    intro T Tstar hT hr
    set a := ∑ e ∈ T ∩ Tstar, etaSq α β K T e
    set b := ∑ e ∈ T ∩ Tstar, etaSq α β K Tstar e
    have hb_nn : 0 ≤ b := sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 Tstar e)
    have hba : b ≤ a := sum_le_sum (fun e he => etaSq_unref_le hα hβ hK_gt1 hT hr he)
    have hdiff_le : a - b ≤ distSq α β K T Tstar := by
      have hinvT := inv_of_admissible hT
      have hinvS := inv_of_admissible (admissible_of_refines hT hr)
      have hTA : totalEtaSq α β K T = a + ∑ e ∈ T \ Tstar, etaSq α β K T e := by
        unfold totalEtaSq
        have h := (sum_filter_add_sum_filter_not T (· ∈ Tstar) (etaSq α β K T)).symm
        have h1 : T.filter (· ∈ Tstar) = T ∩ Tstar := by ext e; simp [mem_inter]
        have h2 : T.filter (· ∉ Tstar) = T \ Tstar := by ext e; simp [mem_sdiff]
        rw [h1, h2] at h; exact h
      have hSB : totalEtaSq α β K Tstar = b + ∑ e ∈ Tstar \ T, etaSq α β K Tstar e := by
        unfold totalEtaSq
        have h := (sum_filter_add_sum_filter_not Tstar (· ∈ T) (etaSq α β K Tstar)).symm
        have h1 : Tstar.filter (· ∈ T) = T ∩ Tstar := by ext e; simp [mem_inter, and_comm]
        have h2 : Tstar.filter (· ∉ T) = Tstar \ T := by ext e; simp [mem_sdiff]
        rw [h1, h2] at h; exact h
      unfold distSq; rw [hTA, hSB]
      have hrem : ∑ e ∈ Tstar \ T, etaSq α β K Tstar e ≤ ∑ e ∈ T \ Tstar, etaSq α β K T e := by
        have hA2 := axiom_A2 hα hβ hK_gt1 hT hr
        have hρ_le : (2 : ℝ) ^ (-min α β / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
            have : 0 < min α β := lt_min hα hβ; linarith)
        have hsqrt_le : Real.sqrt (∑ e ∈ Tstar \ T, etaSq α β K Tstar e) ≤
            Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e) :=
          le_trans hA2 (by
            calc (2 : ℝ) ^ (-min α β / 2) * Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e)
                ≤ 1 * Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e) :=
                  mul_le_mul_of_nonneg_right hρ_le (Real.sqrt_nonneg _)
              _ = _ := one_mul _)
        exact (Real.sqrt_le_sqrt_iff (sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 T e))).mp hsqrt_le
      linarith
    have hsqrt_sub : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
      have ha_nn : 0 ≤ a := le_trans hb_nn hba
      have h1 : 0 ≤ Real.sqrt a - Real.sqrt b := sub_nonneg.mpr (Real.sqrt_le_sqrt hba)
      rw [← Real.sqrt_sq h1]
      apply Real.sqrt_le_sqrt
      have hmul : Real.sqrt b * Real.sqrt b ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)
      have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_nn
      have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_nn
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))]
    exact le_trans hsqrt_sub (Real.sqrt_le_sqrt hdiff_le)
  have hA2 : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ T Tstar, Admissible M T → Refines M T Tstar →
        Real.sqrt (∑ e ∈ Tstar \ T, etaSq α β K Tstar e) ≤
          ρ * Real.sqrt (∑ e ∈ T \ Tstar, etaSq α β K T e) :=
    ⟨(2 : ℝ) ^ (-min α β / 2), by positivity,
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by have := lt_min hα hβ; linarith),
      fun T Tstar hT hr => axiom_A2 hα hβ hK_gt1 hT hr⟩
  have hA3 : ∀ T Tstar, Admissible M T → Refines M T Tstar →
      distSq α β K T Tstar ≤ max K (K / (K - 1)) * ∑ e ∈ T \ Tstar, etaSq α β K T e := by
    intro T Tstar hT hr
    have hinvT := inv_of_admissible hT
    have hinvS := inv_of_admissible (admissible_of_refines hT hr)
    let e₀T : Elem M := ⟨⟨0, Nat.zero_lt_succ M⟩, gZero T, 0⟩
    have he₀T_mem : e₀T ∈ T := gZero_mem hinvT
    by_cases hz : e₀T ∈ Tstar
    · have ⟨_, _, hzero_iff, _, _, _, _⟩ := refines_props hT hr
      have hg_eq : gZero Tstar = gZero T := by
        have := mt hzero_iff.mpr; push Not at this; have := this hz; omega
      let U := (T ∩ Tstar).filter (fun e => 1 ≤ e.m.val)
      let R := (T \ Tstar).filter (fun e => 1 ≤ e.m.val)
      have hsplit_T : ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e =
          ∑ e ∈ U, etaSqPos α β T e + ∑ e ∈ R, etaSqPos α β T e := by
        have hun : T.filter (fun e => 1 ≤ e.m.val) = U ∪ R := by ext e; simp [U, R]; tauto
        have hdis : Disjoint U R := by
          apply Finset.disjoint_left.mpr; intro e h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_filter.mp h1).1).2
        rw [hun, sum_union hdis]
      have hU_eq : ∑ e ∈ U, etaSqPos α β Tstar e = ∑ e ∈ U, etaSqPos α β T e :=
        sum_congr rfl (fun e _ => by simp [etaSqPos, hg_eq])
      have hS_ge_U : ∑ e ∈ U, etaSqPos α β T e ≤
          ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f := by
        rw [← hU_eq]
        exact sum_le_sum_of_subset_of_nonneg (fun f hf => mem_filter.mpr
          ⟨(mem_inter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2⟩)
          (fun f _ _ => etaSqPos_nonneg α β Tstar f)
      have hR_le_sdiff : ∑ e ∈ R, etaSqPos α β T e ≤ ∑ e ∈ T \ Tstar, etaSq α β K T e := by
        calc ∑ e ∈ R, etaSqPos α β T e
            = ∑ e ∈ R, etaSq α β K T e := sum_congr rfl (fun e he => by simp [etaSq, (mem_filter.mp he).2])
          _ ≤ ∑ e ∈ T \ Tstar, etaSq α β K T e :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => etaSq_nonneg hK_gt1 T e)
      unfold distSq
      rw [totalEtaSq_eq hK_gt1 hinvT, totalEtaSq_eq hK_gt1 hinvS]
      have hC_nn : 0 ≤ K / (K - 1) := div_nonneg (by linarith) (by linarith)
      calc K / (K - 1) * ∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e -
              K / (K - 1) * ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f
          = K / (K - 1) * (∑ e ∈ T.filter (fun e => 1 ≤ e.m.val), etaSqPos α β T e -
              ∑ f ∈ Tstar.filter (fun f => 1 ≤ f.m.val), etaSqPos α β Tstar f) := by ring
        _ ≤ K / (K - 1) * ∑ e ∈ R, etaSqPos α β T e :=
            mul_le_mul_of_nonneg_left (by linarith [hsplit_T, hS_ge_U]) hC_nn
        _ ≤ K / (K - 1) * ∑ e ∈ T \ Tstar, etaSq α β K T e :=
            mul_le_mul_of_nonneg_left hR_le_sdiff hC_nn
        _ ≤ max K (K / (K - 1)) * ∑ e ∈ T \ Tstar, etaSq α β K T e :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 T e))
    · have he₀_sd : e₀T ∈ T \ Tstar := mem_sdiff.mpr ⟨he₀T_mem, hz⟩
      have hsingle : etaSq α β K T e₀T ≤ ∑ e ∈ T \ Tstar, etaSq α β K T e :=
        single_le_sum (fun e _ => etaSq_nonneg hK_gt1 T e) he₀_sd
      have he₀_eq : K * etaSq α β K T e₀T = totalEtaSq α β K T := by
        rw [totalEtaSq_eq hK_gt1 hinvT]
        simp only [etaSq, e₀T, show ¬ 1 ≤ (0 : ℕ) by decide, ↓reduceIte]; ring
      have hS_nn : 0 ≤ totalEtaSq α β K Tstar :=
        sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 Tstar e)
      unfold distSq
      calc totalEtaSq α β K T - totalEtaSq α β K Tstar
          ≤ totalEtaSq α β K T := by linarith
        _ = K * etaSq α β K T e₀T := he₀_eq.symm
        _ ≤ K * ∑ e ∈ T \ Tstar, etaSq α β K T e :=
            mul_le_mul_of_nonneg_left hsingle (by linarith : 0 ≤ K)
        _ ≤ max K (K / (K - 1)) * ∑ e ∈ T \ Tstar, etaSq α β K T e :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 T e))
  have hA3_half : θ ≤ 1 / 2 → max K (K / (K - 1)) = K := by
    intro hhalf
    apply max_eq_left
    have hK_ge2 : 2 ≤ K := by
      dsimp [K]; rw [le_div_iff₀ hθγ_pos]; linarith
    rw [div_le_iff₀ (by linarith : 0 < K - 1)]
    nlinarith
  have hA4 : ∀ seq : ℕ → Finset (Elem M), Admissible M (seq 0) →
      (∀ k, Refines M (seq k) (seq (k + 1))) →
      (∀ k, 0 ≤ distSq α β K (seq k) (seq (k + 1))) ∧
      (∀ ℓ N : ℕ, ∑ k ∈ range N, distSq α β K (seq (ℓ + k)) (seq (ℓ + k + 1)) ≤
        totalEtaSq α β K (seq ℓ)) := by
    intro seq h0 hstep
    have hadm : ∀ k, Admissible M (seq k) := by
      intro k; induction k with
      | zero => exact h0
      | succ k ih => exact admissible_of_refines ih (hstep k)
    refine ⟨fun k => sub_nonneg.mpr (totalEtaSq_mono hα hβ hK_gt1 (hadm k) (hstep k)), ?_⟩
    intro ℓ N
    have htele : ∑ k ∈ range N, distSq α β K (seq (ℓ + k)) (seq (ℓ + k + 1)) =
        totalEtaSq α β K (seq ℓ) - totalEtaSq α β K (seq (ℓ + N)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]; unfold distSq; ring
    rw [htele]
    have hnn : 0 ≤ totalEtaSq α β K (seq (ℓ + N)) := sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 _ e)
    linarith
  have hA1' : ∀ T, Admissible M T →
      (∀ Tstar, Refines M T Tstar →
        0 ≤ distSq α β K T Tstar ∧ distSq α β K T Tstar ≤ totalEtaSq α β K T) ∧
      (∀ δ : ℝ, 0 < δ → ∃ Tstar, Refines M T Tstar ∧
        totalEtaSq α β K T - δ < distSq α β K T Tstar) := by
    intro T hT
    refine ⟨fun Tstar hr => ⟨sub_nonneg.mpr (totalEtaSq_mono hα hβ hK_gt1 hT hr), by
        unfold distSq
        have hnn : 0 ≤ totalEtaSq α β K Tstar := sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 _ e)
        linarith⟩, ?_⟩
    intro δ hδ
    have hinvT := inv_of_admissible hT
    set E := totalEtaSq α β K T
    have hE_nn : 0 ≤ E := sum_nonneg (fun e _ => etaSq_nonneg hK_gt1 T e)
    have htend : ∃ k : ℕ, (2 : ℝ) ^ (-α * (k : ℝ)) * E < δ := by
      have hc : 0 < α * Real.log 2 := mul_pos hα (Real.log_pos (by norm_num))
      obtain ⟨k, hk⟩ := exists_nat_gt (E / (δ * (α * Real.log 2)))
      refine ⟨k, ?_⟩
      have hexp : (2 : ℝ) ^ (-α * (k : ℝ)) = (Real.exp (α * Real.log 2 * (k : ℝ)))⁻¹ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
      have hge : α * Real.log 2 * (k : ℝ) < Real.exp (α * Real.log 2 * (k : ℝ)) := by
        linarith [Real.add_one_le_exp (α * Real.log 2 * (k : ℝ))]
      have hE_lt : E < δ * (α * Real.log 2 * (k : ℝ)) := by
        have := (div_lt_iff₀ (mul_pos hδ hc)).mp hk; linarith
      have hpos_e : 0 < Real.exp (α * Real.log 2 * (k : ℝ)) := Real.exp_pos _
      rw [hexp, inv_mul_eq_div, div_lt_iff₀ hpos_e]
      nlinarith
    rcases htend with ⟨k, hk⟩
    rcases refine_zero_iter T k hinvT with ⟨T', hr, _, hg, hpos⟩
    have hinvT' := inv_of_admissible (admissible_of_refines hT hr)
    have htot' : totalEtaSq α β K T' = (2 : ℝ) ^ (-α * (k : ℝ)) * E := by
      rw [totalEtaSq_eq hK_gt1 hinvT', show E = _ from totalEtaSq_eq hK_gt1 hinvT, hpos]
      have hfac : ∑ f ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T' f =
          (2 : ℝ) ^ (-α * (k : ℝ)) *
            ∑ f ∈ T.filter (fun f => 1 ≤ f.m.val), etaSqPos α β T f := by
        rw [mul_sum]; apply sum_congr rfl; intro f _
        unfold etaSqPos; rw [hg, Nat.cast_add]
        rw [show -α * ((gZero T : ℝ) + (k : ℝ)) - β * ((f.g : ℝ) + ((f.m.val - 1 : ℕ) : ℝ) / (M : ℝ)) =
          -α * (k : ℝ) + (-α * (gZero T : ℝ) - β * ((f.g : ℝ) + ((f.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) by ring]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      rw [hfac]; ring
    exact ⟨T', hr, by unfold distSq; linarith⟩
  have hA4' : ∀ T Tstar Tcirc, Refines M T Tstar → Refines M Tstar Tcirc →
      distSq α β K Tstar Tcirc + distSq α β K T Tstar = distSq α β K T Tcirc := by
    intro T Tstar Tcirc _ _; unfold distSq; ring
  have hLem5 : ∀ k : ℕ, ∃ T, Refines M (initPart M) T ∧
      T.card - (initPart M).card = k ∧
      totalEtaSq α β K T = (2 : ℝ) ^ (-α * (k : ℝ)) * totalEtaSq α β K (initPart M) := by
    intro k
    rcases refine_zero_iter (initPart M) k (inv_init M) with ⟨T', hr, hcard, hg, hpos⟩
    have hinvT' := inv_of_admissible (admissible_of_refines Admissible.init hr)
    have htot' : totalEtaSq α β K T' = (2 : ℝ) ^ (-α * (k : ℝ)) * totalEtaSq α β K (initPart M) := by
      rw [totalEtaSq_eq hK_gt1 hinvT', totalEtaSq_eq hK_gt1 (inv_init M), hpos]
      have hfac : ∑ f ∈ (initPart M).filter (fun f => 1 ≤ f.m.val), etaSqPos α β T' f =
          (2 : ℝ) ^ (-α * (k : ℝ)) *
            ∑ f ∈ (initPart M).filter (fun f => 1 ≤ f.m.val), etaSqPos α β (initPart M) f := by
        rw [mul_sum]; apply sum_congr rfl; intro f _
        unfold etaSqPos; rw [hg, Nat.cast_add]
        rw [show -α * ((gZero (initPart M) : ℝ) + (k : ℝ)) -
              β * ((f.g : ℝ) + ((f.m.val - 1 : ℕ) : ℝ) / (M : ℝ)) =
            -α * (k : ℝ) + (-α * (gZero (initPart M) : ℝ) -
              β * ((f.g : ℝ) + ((f.m.val - 1 : ℕ) : ℝ) / (M : ℝ))) by ring]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      rw [hfac]; ring
    exact ⟨T', hr, by omega, htot'⟩
  have hExpRate : ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ k : ℕ, ∃ T, Refines M (initPart M) T ∧
      T.card - (initPart M).card ≤ k ∧
      (k : ℝ) ^ s * Real.sqrt (totalEtaSq α β K T) ≤ C := by
    intro s hs
    let E₀ := Real.sqrt (totalEtaSq α β K (initPart M))
    have hE₀_nn : 0 ≤ E₀ := Real.sqrt_nonneg _
    let n : ℕ := Nat.ceil s
    have hc : 0 < α / 2 * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    refine ⟨E₀ * max 1 (((n.factorial : ℝ) / (α / 2 * Real.log 2) ^ n)), ?_⟩
    intro k
    rcases hLem5 k with ⟨T, hr, hcard, htot⟩
    refine ⟨T, hr, by omega, ?_⟩
    have hsqrt : Real.sqrt (totalEtaSq α β K T) = (2 : ℝ) ^ (-α / 2 * (k : ℝ)) * E₀ := by
      rw [htot, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    rw [hsqrt]
    by_cases hk0 : k = 0
    · subst hk0; simp [Real.zero_rpow hs.ne']; positivity
    · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      have hks_le : (k : ℝ) ^ s ≤ (k : ℝ) ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (Nat.le_ceil s)
      have hexp_ge : (α / 2 * Real.log 2 * (k : ℝ)) ^ n / (n.factorial : ℝ) ≤
          Real.exp (α / 2 * Real.log 2 * (k : ℝ)) :=
        Real.pow_div_factorial_le_exp _ (by positivity) n
      have hpow_le : (k : ℝ) ^ n * (2 : ℝ) ^ (-α / 2 * (k : ℝ)) ≤
          (n.factorial : ℝ) / (α / 2 * Real.log 2) ^ n := by
        have h2eq : (2 : ℝ) ^ (-α / 2 * (k : ℝ)) = (Real.exp (α / 2 * Real.log 2 * (k : ℝ)))⁻¹ := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
        rw [h2eq, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have h1 := (div_le_iff₀ hfac_pos).mp hexp_ge
        rw [mul_pow] at h1; linarith
      calc (k : ℝ) ^ s * ((2 : ℝ) ^ (-α / 2 * (k : ℝ)) * E₀)
          = E₀ * ((k : ℝ) ^ s * (2 : ℝ) ^ (-α / 2 * (k : ℝ))) := by ring
        _ ≤ E₀ * ((k : ℝ) ^ n * (2 : ℝ) ^ (-α / 2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hks_le (by positivity)) hE₀_nn
        _ ≤ E₀ * ((n.factorial : ℝ) / (α / 2 * Real.log 2) ^ n) :=
            mul_le_mul_of_nonneg_left hpow_le hE₀_nn
        _ ≤ E₀ * max 1 ((n.factorial : ℝ) / (α / 2 * Real.log 2) ^ n) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hE₀_nn
  have hThm10 := algSeq_thm10 M hM θ s₀ α β K γ S hs₀ rfl (by dsimp [α]; field_simp [hM_rpos.ne']) hK_gt1 hS_pos hγ_pos hγ_lt_half hK_inv hθγ_pos rfl hS_eq_doerfler hKS
  exact ⟨M, α, β, K, hM, hα, hβ, hK_gt1, hK_lt_θ, hθ_lt_Kε,
    hA1, hA2, hA3, hA3_half, hA4, hA1', hA4', hLem5, hExpRate, hThm10⟩

