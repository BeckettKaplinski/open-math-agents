import OMAStatements.S_mo_290953_c2

open OMA.S_mo_290953_c2

namespace OMA.P_mo_290953_c2

open scoped BigOperators

/-! ### Part 1: Parent Feasibility Statement -/

private lemma parent_feasible {I J : Type*} [Fintype J] (r : J → ℝ) (q : I → J → ℝ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : ∀ j, 0 ≤ r j) (hq : ∀ i j, 0 ≤ q i j)
    (hrs : ∑ j, r j = 1) (hqs : ∀ i, ∑ j, q i j = 1) (i : I) :
    (∀ j, 0 ≤ α * r j + (1 - α) * q i j) ∧ (∑ j, (α * r j + (1 - α) * q i j)) = 1 := by
  refine ⟨fun j => add_nonneg (mul_nonneg hα0 (hr j)) (mul_nonneg (by linarith) (hq i j)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrs, hqs i]
  ring

private lemma mix_isProb {I J : Type*} [Fintype J] {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf : IsFeasible r q) (i : I) :
    IsProb (mix α r q i) :=
  parent_feasible r q α hα0 hα1 hf.1.1 (fun k => (hf.2 k).1) hf.1.2 (fun k => (hf.2 k).2) i

private lemma hasFullPosSupp_imp_hasPosSupp {I J : Type*} {phat : I → J → ℝ} {α : ℝ}
    {r : J → ℝ} {q : I → J → ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hfull : HasFullPosSupp phat r q) :
    HasPosSupp phat α r q := by
  intro i j hp
  rcases hfull i j hp with ⟨hr, hq⟩
  dsimp [mix]
  by_cases h0 : α = 0
  · subst h0; linarith
  · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    nlinarith

/-! ### Part 2: Gibbs' Inequality and `EReal` Evaluation -/

private lemma kl_term_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hpos : 0 < a → 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · subst ha0; simp; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := hpos hap
    have hlog := Real.log_le_sub_one_of_pos (div_pos hbp hap)
    have hneg : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hbp.ne' hap.ne', Real.log_div hap.ne' hbp.ne']; ring
    rw [hneg] at hlog
    have := mul_le_mul_of_nonneg_left hlog hap.le
    have hcancel : a * (b / a - 1) = b - a := by field_simp
    linarith

private lemma klDivReal_nonneg {J : Type*} [Fintype J] {a b : J → ℝ}
    (ha : IsProb a) (hb : IsProb b) (hpos : ∀ j, 0 < a j → 0 < b j) :
    0 ≤ klDivReal a b := by
  calc (0 : ℝ) = ∑ j : J, a j - ∑ j : J, b j := by rw [ha.2, hb.2, sub_self]
    _ = ∑ j : J, (a j - b j) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ j : J, a j * Real.log (a j / b j) :=
        Finset.sum_le_sum fun j _ => kl_term_ge_sub (ha.1 j) (hb.1 j) (hpos j)

private lemma klObjReal_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {phat : I → J → ℝ} {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i))
    (hf : IsFeasible r q) (hsupp : HasPosSupp phat α r q) :
    0 ≤ klObjReal phat α r q :=
  Finset.sum_nonneg fun i _ =>
    klDivReal_nonneg (hp i) (mix_isProb hα0 hα1 hf i) (hsupp i)

private lemma ereal_coe_sum {K : Type*} (s : Finset K) (f : K → ℝ) :
    ((∑ k ∈ s, f k : ℝ) : EReal) = ∑ k ∈ s, (f k : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_ne_bot {K : Type*} (s : Finset K) (f : K → EReal)
    (hnb : ∀ k ∈ s, f k ≠ ⊥) : ∑ k ∈ s, f k ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hnb a (Finset.mem_insert_self a t), ih fun k hk => hnb k (Finset.mem_insert_of_mem hk)⟩

private lemma ereal_sum_eq_top {K : Type*} (s : Finset K) (f : K → EReal) (k₀ : K)
    (hk₀ : k₀ ∈ s) (htop : f k₀ = ⊤) (hnb : ∀ k ∈ s, f k ≠ ⊥) :
    ∑ k ∈ s, f k = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hk₀, htop]
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot (s.erase k₀) f
    fun k hk => hnb k (Finset.mem_of_mem_erase hk))

private lemma klObj_eq_coe {I J : Type*} [Fintype I] [Fintype J]
    {phat : I → J → ℝ} {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (hp : ∀ i, IsProb (phat i)) (_hf : IsFeasible r q) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1)
    (hsupp : HasPosSupp phat α r q) :
    klObj phat α r q = (klObjReal phat α r q : EReal) := by
  unfold klObj klObjReal
  rw [ereal_coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ereal_coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold klTermE
  by_cases ha : phat i j = 0
  · simp [ha]
  · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm ha)
    have hbp : 0 < mix α r q i j := hsupp i j hap
    simp [ha, hbp.ne']

private lemma klObj_eq_top {I J : Type*} [Fintype I] [Fintype J]
    {phat : I → J → ℝ} {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (_hp : ∀ i, IsProb (phat i)) (hf : IsFeasible r q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hns : ¬ HasPosSupp phat α r q) :
    klObj phat α r q = ⊤ := by
  unfold HasPosSupp at hns
  push Not at hns
  rcases hns with ⟨i₀, j₀, hp₀, hmix_le⟩
  have hmix0 : mix α r q i₀ j₀ = 0 :=
    le_antisymm hmix_le ((mix_isProb hα0 hα1 hf i₀).1 j₀)
  have hne_bot : ∀ i j, klTermE (phat i j) (mix α r q i j) ≠ ⊥ := by
    intro i j; unfold klTermE
    split_ifs
    · exact EReal.coe_ne_bot 0
    · exact by simp
    · exact EReal.coe_ne_bot _
  unfold klObj
  exact ereal_sum_eq_top Finset.univ _ i₀ (Finset.mem_univ _)
    (ereal_sum_eq_top Finset.univ _ j₀ (Finset.mem_univ _)
      (by simp [klTermE, hp₀.ne', hmix0]) (fun j _ => hne_bot i₀ j))
    (fun i _ => ereal_sum_ne_bot Finset.univ _ (fun j _ => hne_bot i j))

private lemma part2_gibbs {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i)) (hf : IsFeasible r q) :
    (0 : EReal) ≤ klObj phat α r q ∧
    (HasPosSupp phat α r q → klObj phat α r q = (klObjReal phat α r q : EReal)) ∧
    (¬ HasPosSupp phat α r q → klObj phat α r q = ⊤) := by
  refine ⟨?_, klObj_eq_coe hp hf hα0 hα1, klObj_eq_top hp hf hα0 hα1⟩
  by_cases hs : HasPosSupp phat α r q
  · rw [klObj_eq_coe hp hf hα0 hα1 hs]
    exact_mod_cast klObjReal_nonneg hα0 hα1 hp hf hs
  · rw [klObj_eq_top hp hf hα0 hα1 hs]; exact le_top

/-! ### Part 3: Exact Zero-KL Criterion -/

private lemma klObjReal_eq_zero_iff {I J : Type*} [Fintype I] [Fintype J]
    {phat : I → J → ℝ} {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i))
    (hf : IsFeasible r q) (hsupp : HasPosSupp phat α r q) :
    klObjReal phat α r q = 0 ↔ ∀ i j, mix α r q i j = phat i j := by
  constructor
  · intro hz
    have hrow : ∀ i : I, klDivReal (phat i) (mix α r q i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        klDivReal_nonneg (hp i) (mix_isProb hα0 hα1 hf i) (hsupp i)).mp hz
      exact fun i => this i (Finset.mem_univ i)
    intro i j
    have hgap : ∑ k : J, (phat i k * Real.log (phat i k / mix α r q i k) -
        (phat i k - mix α r q i k)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, (hp i).2,
        (mix_isProb hα0 hα1 hf i).2, sub_self, sub_zero]
      exact hrow i
    have hnn : ∀ k ∈ (Finset.univ : Finset J),
        0 ≤ phat i k * Real.log (phat i k / mix α r q i k) - (phat i k - mix α r q i k) :=
      fun k _ => sub_nonneg.mpr (kl_term_ge_sub ((hp i).1 k) ((mix_isProb hα0 hα1 hf i).1 k)
        (hsupp i k))
    have hpt : ∀ k : J, phat i k * Real.log (phat i k / mix α r q i k) =
        phat i k - mix α r q i k := fun k =>
      sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hgap k (Finset.mem_univ k))
    have hpos_eq : ∀ k : J, 0 < phat i k → mix α r q i k = phat i k := by
      intro k hak
      have hbk : 0 < mix α r q i k := hsupp i k hak
      have heq := hpt k
      have hlog : Real.log (mix α r q i k / phat i k) = mix α r q i k / phat i k - 1 := by
        have hneg' : Real.log (phat i k / mix α r q i k) =
            -Real.log (mix α r q i k / phat i k) := by
          rw [Real.log_div hak.ne' hbk.ne', Real.log_div hbk.ne' hak.ne']; ring
        have : phat i k * (-Real.log (mix α r q i k / phat i k)) = phat i k - mix α r q i k := by
          rwa [hneg'] at heq
        have hcancel : mix α r q i k / phat i k - 1 = (mix α r q i k - phat i k) / phat i k := by
          field_simp
        rw [hcancel, eq_div_iff hak.ne']; linarith
      have hx : mix α r q i k / phat i k = 1 := by
        by_contra hne
        have := Real.log_lt_sub_one_of_pos (div_pos hbk hak) hne
        linarith
      exact (div_eq_one_iff_eq hak.ne').mp hx
    by_cases h0 : 0 < phat i j
    · exact hpos_eq j h0
    · have hpj0 : phat i j = 0 := le_antisymm (le_of_not_gt h0) ((hp i).1 j)
      have := hpt j
      rw [hpj0] at this; simp at this; linarith
  · intro heq
    unfold klObjReal
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [heq i j]
    by_cases h0 : phat i j = 0
    · simp [h0]
    · simp [div_self h0]

private lemma part3_zero_iff {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i)) :
    (∃ r q, IsFeasible r q ∧ klObj phat α r q = 0) ↔
      α ≤ ∑ j : J, Finset.univ.inf' Finset.univ_nonempty (fun i => phat i j) := by
  let m : J → ℝ := fun j => Finset.univ.inf' Finset.univ_nonempty (fun i => phat i j)
  have hm_nn : ∀ j, 0 ≤ m j := fun j =>
    Finset.le_inf' _ _ fun i _ => (hp i).1 j
  have hm_le : ∀ i j, m j ≤ phat i j := fun i j =>
    Finset.inf'_le _ (Finset.mem_univ i)
  have hm_sum_le : ∑ j : J, m j ≤ 1 := by
    let i0 : I := Classical.arbitrary I
    calc ∑ j : J, m j ≤ ∑ j : J, phat i0 j := Finset.sum_le_sum fun j _ => hm_le i0 j
      _ = 1 := (hp i0).2
  constructor
  · rintro ⟨r, q, hf, hzero⟩
    have hsupp : HasPosSupp phat α r q := by
      by_contra hns
      rw [klObj_eq_top hp hf hα0 hα1 hns] at hzero
      simp at hzero
    rw [klObj_eq_coe hp hf hα0 hα1 hsupp] at hzero
    have hreal : klObjReal phat α r q = 0 := by exact_mod_cast hzero
    have heq := (klObjReal_eq_zero_iff hα0 hα1 hp hf hsupp).mp hreal
    have hle : ∀ j, α * r j ≤ m j := fun j =>
      Finset.le_inf' _ _ fun i _ => by
        have := heq i j
        dsimp [mix] at this
        have hnn : 0 ≤ (1 - α) * q i j := mul_nonneg (by linarith) ((hf.2 i).1 j)
        linarith
    calc α = α * ∑ j : J, r j := by rw [hf.1.2, mul_one]
      _ = ∑ j : J, α * r j := Finset.mul_sum _ _ _
      _ ≤ ∑ j : J, m j := Finset.sum_le_sum fun j _ => hle j
  · intro hα_le
    by_cases hα0' : α = 0
    · subst hα0'
      have hJ : Nonempty J := by
        let i0 : I := Classical.arbitrary I
        by_contra hne; rw [not_nonempty_iff] at hne
        have : ∑ j : J, phat i0 j = 0 := by simp
        linarith [(hp i0).2]
      let j0 : J := Classical.arbitrary J
      classical
      let r : J → ℝ := fun j => if j = j0 then 1 else 0
      refine ⟨r, phat, ⟨⟨fun j => by dsimp [r]; split_ifs <;> norm_num, by simp [r]⟩, hp⟩, ?_⟩
      have hs : HasPosSupp phat 0 r phat := fun i j h => by simpa [mix] using h
      rw [klObj_eq_coe hp ⟨⟨fun j => by dsimp [r]; split_ifs <;> norm_num, by simp [r]⟩, hp⟩
        le_rfl zero_le_one hs]
      have hz := (klObjReal_eq_zero_iff le_rfl zero_le_one hp
        ⟨⟨fun j => by dsimp [r]; split_ifs <;> norm_num, by simp [r]⟩, hp⟩ hs).mpr
        (fun i j => by simp [mix])
      exact_mod_cast hz
    · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0')
      have hS_pos : 0 < ∑ j : J, m j := lt_of_lt_of_le hαp hα_le
      by_cases hα1' : α = 1
      · subst hα1'
        have hS1 : ∑ j : J, m j = 1 := le_antisymm hm_sum_le hα_le
        have hmeq : ∀ i j, m j = phat i j := by
          intro i j
          have hsum0 : ∑ k : J, (phat i k - m k) = 0 := by
            rw [Finset.sum_sub_distrib, (hp i).2, hS1, sub_self]
          exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
            sub_nonneg.mpr (hm_le i k)).mp hsum0 j (Finset.mem_univ j))).symm
        let hf : IsFeasible m phat := ⟨⟨hm_nn, hS1⟩, hp⟩
        have hs : HasPosSupp phat 1 m phat := fun i j h => by simpa [mix, hmeq i j] using h
        refine ⟨m, phat, hf, ?_⟩
        rw [klObj_eq_coe hp hf zero_le_one le_rfl hs]
        exact_mod_cast (klObjReal_eq_zero_iff zero_le_one le_rfl hp hf hs).mpr
          (fun i j => by simp [mix, hmeq i j])
      · have hαlt : α < 1 := lt_of_le_of_ne hα1 hα1'
        have h1αp : 0 < 1 - α := by linarith
        let r : J → ℝ := fun j => m j / ∑ k : J, m k
        let q : I → J → ℝ := fun i j => (phat i j - α * r j) / (1 - α)
        have hr_prob : IsProb r := ⟨fun j => div_nonneg (hm_nn j) hS_pos.le, by
          simp only [r, ← Finset.sum_div]; exact div_self hS_pos.ne'⟩
        have hq_prob : ∀ i, IsProb (q i) := fun i => ⟨fun j => by
          refine div_nonneg ?_ h1αp.le
          have h1 : α * r j ≤ m j := by
            dsimp [r]
            rw [mul_div_assoc', div_le_iff₀ hS_pos, mul_comm (m j)]
            exact mul_le_mul_of_nonneg_right hα_le (hm_nn j)
          linarith [hm_le i j], by
          simp only [q, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            (hp i).2, hr_prob.2, mul_one]
          exact div_self h1αp.ne'⟩
        let hf : IsFeasible r q := ⟨hr_prob, hq_prob⟩
        have hmix_eq : ∀ i j, mix α r q i j = phat i j := fun i j => by
          dsimp [mix, q]; field_simp; ring
        have hs : HasPosSupp phat α r q := fun i j h => by rwa [hmix_eq i j]
        refine ⟨r, q, hf, ?_⟩
        rw [klObj_eq_coe hp hf hα0 hα1 hs]
        exact_mod_cast (klObjReal_eq_zero_iff hα0 hα1 hp hf hs).mpr hmix_eq

/-! ### Part 4: Non-Identifiability -/

private lemma part4_nonident :
    (∀ {I J : Type*} (α : ℝ) (r₁ r₂ : J → ℝ) (q₁ q₂ : I → J → ℝ),
      0 < α → α < 1 →
      ((∀ i j, mix α r₁ q₁ i j = mix α r₂ q₂ i j) ↔
        ∀ i j, q₁ i j - q₂ i j = -(α / (1 - α)) * (r₁ j - r₂ j))) ∧
    (∀ {I J : Type*} [Fintype I] [Fintype J] (s : J → ℝ) (α : ℝ),
      0 < α → α < 1 → IsProb s →
      (∃ j₁ j₂ : J, j₁ ≠ j₂ ∧ 0 < s j₁ ∧ 0 < s j₂) →
      Set.Infinite {p : (J → ℝ) × (I → J → ℝ) |
        IsFeasible p.1 p.2 ∧ klObj (fun _ => s) α p.1 p.2 = 0}) := by
  constructor
  · intro I J α r₁ r₂ q₁ q₂ hα0 hα1
    have h1 : 1 - α ≠ 0 := by linarith
    refine ⟨fun h i j => ?_, fun h i j => ?_⟩
    · have := h i j; dsimp [mix] at this; field_simp; linarith
    · have := h i j; dsimp [mix]; field_simp at this; linarith
  · intro I J _ _ s α hα0 hα1 hs ⟨j₁, j₂, hjne, hs₁, hs₂⟩
    classical
    let εmax : ℝ := min (min (s j₁) (s j₂)) (min (1 - α) α * min (s j₁) (s j₂)) / 2
    have hε_pos : 0 < εmax := by
      have : 0 < min (s j₁) (s j₂) := lt_min hs₁ hs₂
      have : 0 < min (1 - α) α := lt_min (by linarith) hα0
      positivity
    let φ : ℝ → (J → ℝ) × (I → J → ℝ) := fun t =>
      let r : J → ℝ := fun j => s j + (if j = j₁ then t else if j = j₂ then -t else 0)
      let q : I → J → ℝ := fun _ j => (s j - α * r j) / (1 - α)
      (r, q)
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) εmax,
        IsFeasible (φ t).1 (φ t).2 ∧ klObj (fun _ => s) α (φ t).1 (φ t).2 = 0 := by
      intro t ⟨ht0, ht1⟩
      have h1α : 0 < 1 - α := by linarith
      have ht_le_m : t ≤ min (s j₁) (s j₂) := by
        have : εmax ≤ min (s j₁) (s j₂) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith [lt_min hs₁ hs₂]
      have ht_le_a : t ≤ min (1 - α) α * min (s j₁) (s j₂) := by
        have : εmax ≤ min (1 - α) α * min (s j₁) (s j₂) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hpos2 : 0 < min (1 - α) α * min (s j₁) (s j₂) :=
          mul_pos (lt_min h1α hα0) (lt_min hs₁ hs₂)
        linarith
      have hr_nn : ∀ j, 0 ≤ (φ t).1 j := fun j => by
        dsimp [φ]; split_ifs with h1 h2
        · linarith [hs.1 j]
        · subst h2; linarith [ht_le_m.trans (min_le_right _ _)]
        · linarith [hs.1 j]
      have hr_sum : ∑ j : J, (φ t).1 j = 1 := by
        dsimp [φ]
        rw [Finset.sum_add_distrib, hs.2]
        have hzero : ∑ j : J, (if j = j₁ then t else if j = j₂ then -t else 0) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
          rw [if_pos rfl]
          have hmem2 : j₂ ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₂⟩
          rw [← Finset.add_sum_erase _ _ hmem2]
          rw [if_neg hjne.symm, if_pos rfl]
          have hrest : ∑ x ∈ (Finset.univ.erase j₁).erase j₂,
              (if x = j₁ then t else if x = j₂ then -t else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have h2 := (Finset.mem_erase.mp hx).1
              have h1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
              simp [h1, h2]
          rw [hrest]; ring
        linarith
      have hq_nn : ∀ i j, 0 ≤ (φ t).2 i j := fun _ j => by
        dsimp [φ]
        refine div_nonneg ?_ h1α.le
        split_ifs with h1 h2
        · rw [h1]
          have hle1 : α * t ≤ (1 - α) * s j₁ := by
            have ht1' : t ≤ (1 - α) * min (s j₁) (s j₂) :=
              ht_le_a.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
                (le_of_lt (lt_min hs₁ hs₂)))
            have hmin1 : min (s j₁) (s j₂) ≤ s j₁ := min_le_left _ _
            nlinarith
          nlinarith
        · rw [h2]; nlinarith
        · nlinarith [hs.1 j]
      have hq_sum : ∀ i, ∑ j : J, (φ t).2 i j = 1 := fun _ => by
        dsimp [φ]
        simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hs.2]
        have hr_sum' : ∑ i : J, (s i + if i = j₁ then t else if i = j₂ then -t else 0) = 1 := hr_sum
        rw [hr_sum', mul_one]; exact div_self h1α.ne'
      let hf : IsFeasible (φ t).1 (φ t).2 := ⟨⟨hr_nn, hr_sum⟩, fun i => ⟨hq_nn i, hq_sum i⟩⟩
      have hmix_eq : ∀ i j, mix α (φ t).1 (φ t).2 i j = s j := fun _ j => by
        dsimp [mix, φ]; field_simp; ring
      have hsupp : HasPosSupp (fun _ => s) α (φ t).1 (φ t).2 := fun i j h => by rwa [hmix_eq i j]
      refine ⟨hf, ?_⟩
      rw [klObj_eq_coe (fun _ => hs) hf hα0.le hα1.le hsupp]
      exact_mod_cast (klObjReal_eq_zero_iff hα0.le hα1.le (fun _ => hs) hf hsupp).mpr hmix_eq
    have hinj : Function.Injective φ := fun t₁ t₂ h => by
      have := congrFun (congrArg Prod.fst h) j₁
      dsimp [φ] at this; simp at this; exact this
    exact ((Set.Icc_infinite hε_pos).image hinj.injOn).mono (by
      rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)

/-! ### Part 5: Joint Convexity of `klObjReal` -/

private lemma part5_convex {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i)) :
    ConvexOn ℝ
      {p : (J → ℝ) × (I → J → ℝ) | IsFeasible p.1 p.2 ∧ HasPosSupp phat α p.1 p.2}
      (fun p => klObjReal phat α p.1 p.2) := by
  have hmix_aff : ∀ (a b : ℝ) (p₁ p₂ : (J → ℝ) × (I → J → ℝ)) (i : I) (j : J),
      mix α (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 i j =
        a * mix α p₁.1 p₁.2 i j + b * mix α p₂.1 p₂.2 i j := by
    intro a b p₁ p₂ i j
    simp only [mix, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hr_prob : IsProb (a • p₁ + b • p₂).1 :=
      ⟨fun j => add_nonneg (mul_nonneg ha (hp₁.1.1.1 j)) (mul_nonneg hb (hp₂.1.1.1 j)), by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hp₁.1.1.2, hp₂.1.1.2, mul_one, hab]⟩
    have hq_prob : ∀ i, IsProb ((a • p₁ + b • p₂).2 i) := fun i =>
      ⟨fun j => add_nonneg (mul_nonneg ha ((hp₁.1.2 i).1 j)) (mul_nonneg hb ((hp₂.1.2 i).1 j)), by
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, (hp₁.1.2 i).2, (hp₂.1.2 i).2, mul_one, hab]⟩
    refine ⟨⟨hr_prob, hq_prob⟩, fun i j hpos => ?_⟩
    rw [hmix_aff]
    have h1 := hp₁.2 i j hpos
    have h2 := hp₂.2 i j hpos
    by_cases ha0 : a = 0
    · rw [ha0, show b = 1 by linarith]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) h1)
        (mul_nonneg hb h2.le)
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [smul_eq_mul, klObjReal, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hp0 : phat i j = 0
    · simp [hp0]
    · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
      have hx1 : 0 < mix α p₁.1 p₁.2 i j := hp₁.2 i j hap
      have hx2 : 0 < mix α p₂.1 p₂.2 i j := hp₂.2 i j hap
      have hmix_pos : 0 < a * mix α p₁.1 p₁.2 i j + b * mix α p₂.1 p₂.2 i j := by
        by_cases ha0 : a = 0
        · rw [ha0, show b = 1 by linarith]; linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx1)
            (mul_nonneg hb hx2.le)
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hx2 ha hb hab
      simp only [smul_eq_mul] at hconc
      rw [hmix_aff, Real.log_div hap.ne' hmix_pos.ne',
        Real.log_div hap.ne' hx1.ne', Real.log_div hap.ne' hx2.ne']
      calc phat i j * (Real.log (phat i j) - Real.log (a * mix α p₁.1 p₁.2 i j + b * mix α p₂.1 p₂.2 i j))
          ≤ phat i j * (Real.log (phat i j) - (a * Real.log (mix α p₁.1 p₁.2 i j) + b * Real.log (mix α p₂.1 p₂.2 i j))) :=
            mul_le_mul_of_nonneg_left (by linarith) hap.le
        _ = phat i j * ((a + b) * Real.log (phat i j) - (a * Real.log (mix α p₁.1 p₁.2 i j) + b * Real.log (mix α p₂.1 p₂.2 i j))) := by
            rw [hab, one_mul]
        _ = a * (phat i j * (Real.log (phat i j) - Real.log (mix α p₁.1 p₁.2 i j))) +
            b * (phat i j * (Real.log (phat i j) - Real.log (mix α p₂.1 p₂.2 i j))) := by ring

/-! ### Part 6: Existence of a Global Minimizer -/

private lemma part6_exists_min {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (phat : I → J → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i)) :
    ∃ rstar qstar, IsFeasible rstar qstar ∧ HasPosSupp phat α rstar qstar ∧
      ∀ r q, IsFeasible r q → klObj phat α rstar qstar ≤ klObj phat α r q := by
  classical
  let c : ℝ := 1 / (Fintype.card J : ℝ)
  have hc_pos : 0 < c := by positivity
  let p0 : (J → ℝ) × (I → J → ℝ) := (fun _ => c, fun _ _ => c)
  have hp0_feas : IsFeasible p0.1 p0.2 :=
    ⟨⟨fun _ => hc_pos.le, by simp [p0, c, Fintype.card_ne_zero]⟩,
     fun _ => ⟨fun _ => hc_pos.le, by simp [p0, c, Fintype.card_ne_zero]⟩⟩
  have hp0_mix : ∀ i j, mix α p0.1 p0.2 i j = c := fun _ _ => by dsimp [mix, p0]; ring
  have hp0_supp : HasPosSupp phat α p0.1 p0.2 := fun i j _ => by rw [hp0_mix]; exact hc_pos
  let L0 : ℝ := klObjReal phat α p0.1 p0.2
  have hL0_nn : 0 ≤ L0 := klObjReal_nonneg hα0 hα1 hp hp0_feas hp0_supp
  -- Lower bound `mix α r q i j` on the sublevel set `{klObjReal ≤ L0}`!
  let δof : I × J → ℝ := fun ⟨i, j⟩ =>
    if h : 0 < phat i j then
      min c (Real.exp (-(L0 + (Fintype.card I : ℝ) - phat i j * Real.log (phat i j)) / phat i j))
    else c
  have hδof_pos : ∀ z : I × J, 0 < δof z := fun ⟨i, j⟩ => by
    dsimp [δof]; split_ifs with h
    · exact lt_min hc_pos (Real.exp_pos _)
    · exact hc_pos
  let δ : ℝ := if hne : Nonempty I then
    Finset.univ.inf' (⟨(Classical.arbitrary I, Classical.arbitrary J), Finset.mem_univ _⟩) δof
    else c
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff _).mpr fun z _ => hδof_pos z
    · exact hc_pos
  have hδ_le_c : δ ≤ c := by
    dsimp [δ]; split_ifs with hne
    · have hle := Finset.inf'_le δof (Finset.mem_univ (Classical.arbitrary I, Classical.arbitrary J))
      dsimp [δof] at hle; split_ifs at hle
      · exact hle.trans (min_le_left _ _)
      · exact hle
    · exact le_rfl
  let K : Set ((J → ℝ) × (I → J → ℝ)) :=
    {p | IsFeasible p.1 p.2 ∧ ∀ i j, 0 < phat i j → δ ≤ mix α p.1 p.2 i j}
  have hp0_mem : p0 ∈ K := ⟨hp0_feas, fun i j _ => by rw [hp0_mix]; exact hδ_le_c⟩
  have hK_compact : IsCompact K := by
    have hbox : IsCompact
        (Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 1) ×ˢ
         Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 1))) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {p : (J → ℝ) × (I → J → ℝ) | ∀ j, 0 ≤ p.1 j} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)
      have h2 : IsClosed {p : (J → ℝ) × (I → J → ℝ) | ∑ j, p.1 j = 1} :=
        isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst) continuous_const
      have h3 : IsClosed {p : (J → ℝ) × (I → J → ℝ) | ∀ i j, 0 ≤ p.2 i j} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
      have h4 : IsClosed {p : (J → ℝ) × (I → J → ℝ) | ∀ i, ∑ j, p.2 i j = 1} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_eq
          (continuous_finsetSum _ fun j _ => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
          continuous_const
      have h5 : IsClosed {p : (J → ℝ) × (I → J → ℝ) | ∀ i j, 0 < phat i j → δ ≤ mix α p.1 p.2 i j} := by
        simp_rw [Set.ofPred_forall]
        refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const ?_
        exact (continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
          (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))
      have heq : K = ({p | ∀ j, 0 ≤ p.1 j} ∩ {p | ∑ j, p.1 j = 1}) ∩
          (({p | ∀ i j, 0 ≤ p.2 i j} ∩ {p | ∀ i, ∑ j, p.2 i j = 1}) ∩
           {p | ∀ i j, 0 < phat i j → δ ≤ mix α p.1 p.2 i j}) := by
        ext p; simp only [K, IsFeasible, IsProb, Set.mem_inter_iff, Set.mem_ofPred_eq, forall_and]
        tauto
      rw [heq]; exact (h1.inter h2).inter ((h3.inter h4).inter h5)
    · intro p hp
      refine ⟨fun j _ => ⟨hp.1.1.1 j, ?_⟩, fun i _ j _ => ⟨(hp.1.2 i).1 j, ?_⟩⟩
      · have := Finset.single_le_sum (fun k _ => hp.1.1.1 k) (Finset.mem_univ j)
        linarith [hp.1.1.2]
      · have := Finset.single_le_sum (fun k _ => (hp.1.2 i).1 k) (Finset.mem_univ j)
        linarith [(hp.1.2 i).2]
  have hcont : ContinuousOn (fun p : (J → ℝ) × (I → J → ℝ) => klObjReal phat α p.1 p.2) K := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    by_cases hp0 : phat i j = 0
    · simpa [hp0] using continuousOn_const
    · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
      have hmix_cont : Continuous (fun p : (J → ℝ) × (I → J → ℝ) => mix α p.1 p.2 i j) :=
        (continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
          (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))
      exact continuousOn_const.mul
        ((continuousOn_const.div hmix_cont.continuousOn fun p hpK =>
          (lt_of_lt_of_le hδ_pos (hpK.2 i j hap)).ne').log fun p hpK =>
          (div_pos hap (lt_of_lt_of_le hδ_pos (hpK.2 i j hap))).ne')
  rcases hK_compact.exists_isMinOn ⟨p0, hp0_mem⟩ hcont with ⟨⟨rstar, qstar⟩, hstar_mem, hstar_min⟩
  have hstar_supp : HasPosSupp phat α rstar qstar :=
    fun i j h => lt_of_lt_of_le hδ_pos (hstar_mem.2 i j h)
  refine ⟨rstar, qstar, hstar_mem.1, hstar_supp, fun r q hf => ?_⟩
  by_cases hs : HasPosSupp phat α r q
  · rw [klObj_eq_coe hp hstar_mem.1 hα0 hα1 hstar_supp, klObj_eq_coe hp hf hα0 hα1 hs]
    have hstar_le_L0 : klObjReal phat α rstar qstar ≤ L0 := hstar_min hp0_mem
    by_cases hmemK : (r, q) ∈ K
    · exact_mod_cast hstar_min hmemK
    · have hgt : L0 < klObjReal phat α r q := by
        by_contra hle; push Not at hle
        apply hmemK
        refine ⟨hf, fun i j hap => ?_⟩
        have hneI : Nonempty I := ⟨i⟩
        have hδ_le_ij : δ ≤ δof (i, j) := by
          dsimp [δ]; rw [dif_pos hneI]; exact Finset.inf'_le δof (Finset.mem_univ (i, j))
        have hterm_le : phat i j * Real.log (phat i j / mix α r q i j) -
            (phat i j - mix α r q i j) ≤ L0 := by
          have hsum_gap : ∑ i' : I, ∑ j' : J,
              (phat i' j' * Real.log (phat i' j' / mix α r q i' j') -
                (phat i' j' - mix α r q i' j')) = klObjReal phat α r q := by
            unfold klObjReal
            simp_rw [Finset.sum_sub_distrib, (hp _).2, (mix_isProb hα0 hα1 hf _).2, sub_self, sub_zero]
          have hnn : ∀ i' j', 0 ≤ phat i' j' * Real.log (phat i' j' / mix α r q i' j') -
              (phat i' j' - mix α r q i' j') :=
            fun i' j' => sub_nonneg.mpr (kl_term_ge_sub ((hp i').1 j')
              ((mix_isProb hα0 hα1 hf i').1 j') (hs i' j'))
          have h1 : phat i j * Real.log (phat i j / mix α r q i j) - (phat i j - mix α r q i j) ≤
              ∑ j' : J, (phat i j' * Real.log (phat i j' / mix α r q i j') -
                (phat i j' - mix α r q i j')) :=
            Finset.single_le_sum (fun j' _ => hnn i j') (Finset.mem_univ j)
          have h2 : ∑ j' : J, (phat i j' * Real.log (phat i j' / mix α r q i j') -
              (phat i j' - mix α r q i j')) ≤
              ∑ i' : I, ∑ j' : J, (phat i' j' * Real.log (phat i' j' / mix α r q i' j') -
                (phat i' j' - mix α r q i' j')) :=
            Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j')
              (Finset.mem_univ i)
          linarith
        have hmix_pos : 0 < mix α r q i j := hs i j hap
        have hlog_eq : Real.log (phat i j / mix α r q i j) =
            Real.log (phat i j) - Real.log (mix α r q i j) :=
          Real.log_div hap.ne' hmix_pos.ne'
        have hphat_le1 : phat i j ≤ 1 := by
          have := Finset.single_le_sum (fun j' _ => (hp i).1 j') (Finset.mem_univ j)
          linarith [(hp i).2]
        have hI_ge1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.mpr hneI
        have hneg_log : -Real.log (mix α r q i j) ≤
            (L0 + (Fintype.card I : ℝ) - phat i j * Real.log (phat i j)) / phat i j := by
          rw [le_div_iff₀ hap]
          rw [hlog_eq] at hterm_le
          linarith [(mix_isProb hα0 hα1 hf i).1 j]
        have hexp_le : Real.exp (-(L0 + (Fintype.card I : ℝ) - phat i j * Real.log (phat i j)) /
            phat i j) ≤ mix α r q i j := by
          have : -(L0 + (Fintype.card I : ℝ) - phat i j * Real.log (phat i j)) / phat i j ≤
              Real.log (mix α r q i j) := by rw [neg_div]; linarith
          calc _ ≤ Real.exp (Real.log (mix α r q i j)) := Real.exp_le_exp.mpr this
            _ = mix α r q i j := Real.exp_log hmix_pos
        refine hδ_le_ij.trans ?_
        simp only [δof, hap, ↓reduceDIte]
        exact (min_le_right _ _).trans hexp_le
      exact_mod_cast hstar_le_L0.trans hgt.le
  · rw [klObj_eq_top hp hf hα0 hα1 hs]; exact le_top

/-! ### Part 7: Necessary and Sufficient KKT Conditions -/

private lemma emMassR_eq_sum_grad {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) :
    emMassR phat α r q = ∑ j : J, r j * gradR phat α r q j := rfl

private lemma emMassQ_eq_sum_grad {I J : Type*} [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (i : I) :
    emMassQ phat α r q i = ∑ j : J, q i j * gradQ phat α r q i j := rfl

private lemma kkt_suff {I J : Type*} [Fintype I] [Fintype J]
    {phat : I → J → ℝ} {α : ℝ} {rstar : J → ℝ} {qstar : I → J → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i))
    (hfstar : IsFeasible rstar qstar) (hsstar : HasPosSupp phat α rstar qstar)
    (hgr : ∀ j, gradR phat α rstar qstar j ≤ emMassR phat α rstar qstar)
    (hgq : ∀ i j, gradQ phat α rstar qstar i j ≤ emMassQ phat α rstar qstar i) :
    ∀ r q, IsFeasible r q → klObj phat α rstar qstar ≤ klObj phat α r q := by
  intro r q hf
  by_cases hs : HasPosSupp phat α r q
  · rw [klObj_eq_coe hp hfstar hα0 hα1 hsstar, klObj_eq_coe hp hf hα0 hα1 hs]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hdiff : klObjReal phat α rstar qstar - klObjReal phat α r q ≤
        (∑ j : J, r j * gradR phat α rstar qstar j - emMassR phat α rstar qstar) +
        ∑ i : I, (∑ j : J, q i j * gradQ phat α rstar qstar i j - emMassQ phat α rstar qstar i) := by
      calc klObjReal phat α rstar qstar - klObjReal phat α r q
          = ∑ i : I, ∑ j : J, phat i j * Real.log (mix α r q i j / mix α rstar qstar i j) := by
            unfold klObjReal
            simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hp0 : phat i j = 0
            · simp [hp0]
            · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
              have h1 := hsstar i j hap
              have h2 := hs i j hap
              rw [Real.log_div hap.ne' h1.ne', Real.log_div hap.ne' h2.ne',
                Real.log_div h2.ne' h1.ne']; ring
        _ ≤ ∑ i : I, ∑ j : J, phat i j * (mix α r q i j / mix α rstar qstar i j - 1) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            by_cases hp0 : phat i j = 0
            · simp [hp0]
            · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hs i j hap) (hsstar i j hap))) hap.le
        _ = ∑ i : I, ∑ j : J, (mix α r q i j - mix α rstar qstar i j) *
              (phat i j / mix α rstar qstar i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hp0 : phat i j = 0
            · simp [hp0]
            · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
              have h1 := (hsstar i j hap).ne'
              field_simp
        _ = (∑ j : J, r j * gradR phat α rstar qstar j - emMassR phat α rstar qstar) +
            ∑ i : I, (∑ j : J, q i j * gradQ phat α rstar qstar i j - emMassQ phat α rstar qstar i) := by
            have hexp : ∀ i j, (mix α r q i j - mix α rstar qstar i j) *
                (phat i j / mix α rstar qstar i j) =
                (r j - rstar j) * (α * (phat i j / mix α rstar qstar i j)) +
                (q i j - qstar i j) * ((1 - α) * (phat i j / mix α rstar qstar i j)) := by
              intro i j; dsimp [mix]; ring
            simp_rw [hexp, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
              unfold emMassR emNumR
              congr 1
              · exact Finset.sum_congr rfl fun j _ => by unfold gradR; rw [Finset.mul_sum]
              · exact Finset.sum_congr rfl fun j _ => by unfold gradR; rw [Finset.mul_sum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              unfold emMassQ emNumQ
              congr 1
              · exact Finset.sum_congr rfl fun j _ => by unfold gradQ; ring
              · exact Finset.sum_congr rfl fun j _ => by unfold gradQ; ring
    have hR : ∑ j : J, r j * gradR phat α rstar qstar j ≤ emMassR phat α rstar qstar := by
      calc ∑ j : J, r j * gradR phat α rstar qstar j
          ≤ ∑ j : J, r j * emMassR phat α rstar qstar :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgr j) (hf.1.1 j)
        _ = emMassR phat α rstar qstar := by rw [← Finset.sum_mul, hf.1.2, one_mul]
    have hQ : ∀ i : I, ∑ j : J, q i j * gradQ phat α rstar qstar i j ≤ emMassQ phat α rstar qstar i := by
      intro i
      calc ∑ j : J, q i j * gradQ phat α rstar qstar i j
          ≤ ∑ j : J, q i j * emMassQ phat α rstar qstar i :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgq i j) ((hf.2 i).1 j)
        _ = emMassQ phat α rstar qstar i := by rw [← Finset.sum_mul, (hf.2 i).2, one_mul]
    have hQsum : ∑ i : I, (∑ j : J, q i j * gradQ phat α rstar qstar i j -
        emMassQ phat α rstar qstar i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => sub_nonpos.mpr (hQ i)
    linarith
  · rw [klObj_eq_top hp hf hα0 hα1 hs]; exact le_top

private lemma log_dir_le_zero {K : Type*} [Fintype K] {a b d : K → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < a k → 0 < b k)
    (hmin : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ ∑ k : K, a k * Real.log (b k / (b k + t * d k)))
    (_hpos : ∀ k, 0 < a k → ∀ t : ℝ, 0 < t → t < 1 → 0 < b k + t * d k) :
    ∑ k : K, d k * (a k / b k) ≤ 0 := by
  by_contra hgt; push Not at hgt
  let S : ℝ := ∑ k : K, d k * (a k / b k)
  let f : ℝ → ℝ := fun t => ∑ k : K, a k * Real.log (b k / (b k + t * d k))
  have hderiv : HasDerivAt f (-S) 0 := by
    have hev : f =ᶠ[nhds 0] fun t => ∑ k : K, a k * (Real.log (b k) - Real.log (b k + t * d k)) := by
      have hopen : IsOpen {t : ℝ | ∀ k : K, 0 < a k → 0 < b k + t * d k} := by
        simp_rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      have hmem0 : (0 : ℝ) ∈ {t : ℝ | ∀ k : K, 0 < a k → 0 < b k + t * d k} :=
        fun k hk => by simpa using hb k hk
      filter_upwards [hopen.mem_nhds hmem0] with t ht
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hak : a k = 0
      · simp [hak]
      · have hap : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hak)
        rw [Real.log_div (hb k hap).ne' (ht k hap).ne']
    refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ k : K, a k * (Real.log (b k) - Real.log (b k + t * d k)))
        (∑ k : K, -(d k * (a k / b k))) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      by_cases hak : a k = 0
      · simp [hak]; exact hasDerivAt_const 0 0
      · have hap : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hak)
        have hbp : 0 < b k := hb k hap
        have hlin : HasDerivAt (fun t : ℝ => b k + t * d k) (d k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d k)).const_add (b k)
        have hlog : HasDerivAt (fun t : ℝ => Real.log (b k + t * d k)) (d k / b k) 0 := by
          simpa using hlin.log (by simpa using hbp.ne')
        have hsub : HasDerivAt (fun t : ℝ => Real.log (b k) - Real.log (b k + t * d k))
            (-(d k / b k)) 0 :=
          hlog.const_sub (Real.log (b k))
        have hmul := hsub.const_mul (a k)
        exact hmul.congr_deriv (by ring)
    simpa [S, Finset.sum_neg_distrib] using hsum
  have hslope := hderiv.tendsto_slope_zero_right
  have hneg : -S < 0 := by linarith
  have hev_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (f (0 + t) - f 0) < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  have hev_Ioo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  rcases (hev_neg.and hev_Ioo).exists with ⟨t, htslope, ht0, ht1⟩
  have hf0 : f 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hak : a k = 0
    · simp [hak]
    · have hap : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hak)
      simp [div_self (hb k hap).ne']
  have hft_nn : 0 ≤ f t := hmin t ht0 ht1
  simp only [zero_add, hf0, sub_zero, smul_eq_mul] at htslope
  have : 0 ≤ t⁻¹ * f t := mul_nonneg (inv_nonneg.mpr ht0.le) hft_nn
  linarith

private lemma part7_kkt {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (rstar : J → ℝ) (qstar : I → J → ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i))
    (hfstar : IsFeasible rstar qstar) (hsstar : HasPosSupp phat α rstar qstar) :
    ((∀ r q, IsFeasible r q → klObj phat α rstar qstar ≤ klObj phat α r q) ↔
      ((∀ j, gradR phat α rstar qstar j ≤ emMassR phat α rstar qstar) ∧
       (∀ j, 0 < rstar j → gradR phat α rstar qstar j = emMassR phat α rstar qstar) ∧
       (∀ i j, gradQ phat α rstar qstar i j ≤ emMassQ phat α rstar qstar i) ∧
       (∀ i j, 0 < qstar i j → gradQ phat α rstar qstar i j = emMassQ phat α rstar qstar i))) := by
  constructor
  · intro hmin
    have hgr : ∀ j₀ : J, gradR phat α rstar qstar j₀ ≤ emMassR phat α rstar qstar := by
      intro j₀
      classical
      let e : J → ℝ := fun j => if j = j₀ then 1 else 0
      let d : I × J → ℝ := fun p => α * (e p.2 - rstar p.2)
      have hfeas_t : ∀ t : ℝ, 0 < t → t < 1 →
          IsFeasible (fun j => (1 - t) * rstar j + t * e j) qstar := fun t ht0 ht1 =>
        ⟨⟨fun j => add_nonneg (mul_nonneg (by linarith) (hfstar.1.1 j))
            (mul_nonneg ht0.le (by dsimp [e]; split_ifs <;> norm_num)), by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfstar.1.2]
          simp [e]⟩, hfstar.2⟩
      have hpos_t : ∀ p : I × J, 0 < phat p.1 p.2 → ∀ t : ℝ, 0 < t → t < 1 →
          0 < mix α rstar qstar p.1 p.2 + t * d p := by
        intro ⟨i, j⟩ hap t ht0 ht1
        have hmix_eq : mix α rstar qstar i j + t * d (i, j) =
            (1 - t) * mix α rstar qstar i j + t * mix α e qstar i j := by
          dsimp [mix, d]; ring
        rw [hmix_eq]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hsstar i j hap))
          (mul_nonneg ht0.le (add_nonneg (mul_nonneg hα0 (by dsimp [e]; split_ifs <;> norm_num))
            (mul_nonneg (by linarith) ((hfstar.2 i).1 j))))
      have hineq := log_dir_le_zero (K := I × J)
        (a := fun p => phat p.1 p.2)
        (b := fun p => mix α rstar qstar p.1 p.2)
        (d := d)
        (fun p => (hp p.1).1 p.2)
        (fun p hp0 => hsstar p.1 p.2 hp0)
        (fun t ht0 ht1 => by
          let rt : J → ℝ := fun j => (1 - t) * rstar j + t * e j
          have hft := hfeas_t t ht0 ht1
          have hst : HasPosSupp phat α rt qstar := fun i j hap => by
            have := hpos_t (i, j) hap t ht0 ht1
            have heq : mix α rt qstar i j = mix α rstar qstar i j + t * d (i, j) := by
              dsimp [mix, rt, d]; ring
            rwa [heq]
          have hle := hmin rt qstar hft
          rw [klObj_eq_coe hp hfstar hα0 hα1 hsstar, klObj_eq_coe hp hft hα0 hα1 hst] at hle
          have hrle : klObjReal phat α rstar qstar ≤ klObjReal phat α rt qstar :=
            EReal.coe_le_coe_iff.mp hle
          have hsub : 0 ≤ klObjReal phat α rt qstar - klObjReal phat α rstar qstar := by linarith
          calc (0 : ℝ) ≤ klObjReal phat α rt qstar - klObjReal phat α rstar qstar := hsub
            _ = ∑ p : I × J, phat p.1 p.2 *
                  Real.log (mix α rstar qstar p.1 p.2 / (mix α rstar qstar p.1 p.2 + t * d p)) := by
                rw [Fintype.sum_prod_type]
                unfold klObjReal
                simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                by_cases hp0 : phat i j = 0
                · simp [hp0]
                · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
                  have heq : mix α rt qstar i j = mix α rstar qstar i j + t * d (i, j) := by
                    dsimp [mix, rt, d]; ring
                  rw [heq, Real.log_div hap.ne' (hpos_t (i, j) hap t ht0 ht1).ne',
                    Real.log_div hap.ne' (hsstar i j hap).ne',
                    Real.log_div (hsstar i j hap).ne' (hpos_t (i, j) hap t ht0 ht1).ne']; ring)
        hpos_t
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hineq
      have hsimp : ∑ j : J, ∑ i : I, d (i, j) * (phat i j / mix α rstar qstar i j) =
          gradR phat α rstar qstar j₀ - emMassR phat α rstar qstar := by
        calc ∑ j : J, ∑ i : I, α * (e j - rstar j) * (phat i j / mix α rstar qstar i j)
            = ∑ j : J, (e j - rstar j) * gradR phat α rstar qstar j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              unfold gradR; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j : J, e j * gradR phat α rstar qstar j - emMassR phat α rstar qstar := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]; rfl
          _ = gradR phat α rstar qstar j₀ - emMassR phat α rstar qstar := by
              congr 1; simp [e]
      linarith
    have hgq : ∀ i₀ j₀, gradQ phat α rstar qstar i₀ j₀ ≤ emMassQ phat α rstar qstar i₀ := by
      intro i₀ j₀
      classical
      let e : J → ℝ := fun j => if j = j₀ then 1 else 0
      let d : J → ℝ := fun j => (1 - α) * (e j - qstar i₀ j)
      have hfeas_t : ∀ t : ℝ, 0 < t → t < 1 →
          IsFeasible rstar (fun i j => if i = i₀ then (1 - t) * qstar i₀ j + t * e j else qstar i j) :=
        fun t ht0 ht1 => ⟨hfstar.1, fun i => by
          by_cases hi : i = i₀
          · subst hi; simp only [↓reduceIte]
            exact ⟨fun j => add_nonneg (mul_nonneg (by linarith) ((hfstar.2 i).1 j))
              (mul_nonneg ht0.le (by dsimp [e]; split_ifs <;> norm_num)), by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hfstar.2 i).2]
              simp [e]⟩
          · simp [hi, hfstar.2 i]⟩
      have hpos_t : ∀ j : J, 0 < phat i₀ j → ∀ t : ℝ, 0 < t → t < 1 →
          0 < mix α rstar qstar i₀ j + t * d j := fun j hap t ht0 ht1 => by
        have hmix_eq : mix α rstar qstar i₀ j + t * d j =
            (1 - t) * mix α rstar qstar i₀ j + t * (α * rstar j + (1 - α) * e j) := by
          dsimp [mix, d]; ring
        rw [hmix_eq]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hsstar i₀ j hap))
          (mul_nonneg ht0.le (add_nonneg (mul_nonneg hα0 (hfstar.1.1 j))
            (mul_nonneg (by linarith) (by dsimp [e]; split_ifs <;> norm_num))))
      have hineq := log_dir_le_zero (K := J)
        (a := phat i₀) (b := mix α rstar qstar i₀) (d := d)
        (hp i₀).1 (hsstar i₀)
        (fun t ht0 ht1 => by
          let qt : I → J → ℝ := fun i j =>
            if i = i₀ then (1 - t) * qstar i₀ j + t * e j else qstar i j
          have hft := hfeas_t t ht0 ht1
          have hst : HasPosSupp phat α rstar qt := fun i j hap => by
            by_cases hi : i = i₀
            · subst hi
              have := hpos_t j hap t ht0 ht1
              have heq : mix α rstar qt i j = mix α rstar qstar i j + t * d j := by
                dsimp [mix, qt, d]; simp; ring
              rwa [heq]
            · have heq : mix α rstar qt i j = mix α rstar qstar i j := by
                dsimp [mix, qt]; simp [hi]
              rw [heq]; exact hsstar i j hap
          have hle := hmin rstar qt hft
          rw [klObj_eq_coe hp hfstar hα0 hα1 hsstar, klObj_eq_coe hp hft hα0 hα1 hst] at hle
          have hrle : klObjReal phat α rstar qstar ≤ klObjReal phat α rstar qt :=
            EReal.coe_le_coe_iff.mp hle
          have hsub : 0 ≤ klObjReal phat α rstar qt - klObjReal phat α rstar qstar := by linarith
          calc (0 : ℝ) ≤ klObjReal phat α rstar qt - klObjReal phat α rstar qstar := hsub
            _ = ∑ j : J, phat i₀ j *
                  Real.log (mix α rstar qstar i₀ j / (mix α rstar qstar i₀ j + t * d j)) := by
                unfold klObjReal
                rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
                · rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hp0 : phat i₀ j = 0
                  · simp [hp0]
                  · have hap : 0 < phat i₀ j := lt_of_le_of_ne ((hp i₀).1 j) (Ne.symm hp0)
                    have heq : mix α rstar qt i₀ j = mix α rstar qstar i₀ j + t * d j := by
                      dsimp [mix, qt, d]; simp; ring
                    rw [heq, ← mul_sub,
                      Real.log_div hap.ne' (hpos_t j hap t ht0 ht1).ne',
                      Real.log_div hap.ne' (hsstar i₀ j hap).ne',
                      Real.log_div (hsstar i₀ j hap).ne' (hpos_t j hap t ht0 ht1).ne']; ring
                · intro i _ hi
                  rw [sub_eq_zero]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp [mix, qt, hi]
                · intro h; exact absurd (Finset.mem_univ _) h)
        hpos_t
      have hsimp : ∑ j : J, d j * (phat i₀ j / mix α rstar qstar i₀ j) =
          gradQ phat α rstar qstar i₀ j₀ - emMassQ phat α rstar qstar i₀ := by
        calc ∑ j : J, (1 - α) * (e j - qstar i₀ j) * (phat i₀ j / mix α rstar qstar i₀ j)
            = ∑ j : J, (e j - qstar i₀ j) * gradQ phat α rstar qstar i₀ j :=
              Finset.sum_congr rfl fun j _ => by dsimp [gradQ]; ring
          _ = ∑ j : J, e j * gradQ phat α rstar qstar i₀ j - emMassQ phat α rstar qstar i₀ := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]; rfl
          _ = gradQ phat α rstar qstar i₀ j₀ - emMassQ phat α rstar qstar i₀ := by
              congr 1; simp [e]
      linarith
    refine ⟨hgr, fun j hrpos => ?_, hgq, fun i j hqpos => ?_⟩
    · have hsum0 : ∑ k : J, rstar k * (emMassR phat α rstar qstar - gradR phat α rstar qstar k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hfstar.1.2, one_mul]
        exact sub_self _
      have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hfstar.1.1 k) (sub_nonneg.mpr (hgr k))).mp hsum0 j (Finset.mem_univ j)
      have := (mul_eq_zero.mp hpt).resolve_left hrpos.ne'
      linarith
    · have hsum0 : ∑ k : J, qstar i k *
          (emMassQ phat α rstar qstar i - gradQ phat α rstar qstar i k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hfstar.2 i).2, one_mul]
        exact sub_self _
      have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg ((hfstar.2 i).1 k) (sub_nonneg.mpr (hgq i k))).mp hsum0 j (Finset.mem_univ j)
      have := (mul_eq_zero.mp hpt).resolve_left hqpos.ne'
      linarith
  · rintro ⟨hgr, _, hgq, _⟩
    exact kkt_suff hα0 hα1 hp hfstar hsstar hgr hgq

/-! ### Part 8: Closed-Form EM Multiplicative Updates -/

private lemma emNumR_nonneg {I J : Type*} [Fintype I]
    {phat : I → J → ℝ} {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (hα0 : 0 ≤ α) (hp : ∀ i j, 0 ≤ phat i j) (hr : ∀ j, 0 ≤ r j)
    (hmix : ∀ i j, 0 ≤ mix α r q i j) (j : J) :
    0 ≤ emNumR phat α r q j :=
  mul_nonneg (hr j) (Finset.sum_nonneg fun i _ =>
    mul_nonneg hα0 (div_nonneg (hp i j) (hmix i j)))

private lemma emNumQ_nonneg {I J : Type*}
    {phat : I → J → ℝ} {α : ℝ} {r : J → ℝ} {q : I → J → ℝ}
    (hα1 : α ≤ 1) (hp : ∀ i j, 0 ≤ phat i j) (hq : ∀ i j, 0 ≤ q i j)
    (hmix : ∀ i j, 0 ≤ mix α r q i j) (i : I) (j : J) :
    0 ≤ emNumQ phat α r q i j :=
  mul_nonneg (hq i j) (mul_nonneg (by linarith) (div_nonneg (hp i j) (hmix i j)))

private lemma em_step_props {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i, IsProb (phat i))
    (hf : IsFeasible r q) (hfull : HasFullPosSupp phat r q) :
    let r' := emStepR phat α r q
    let q' := emStepQ phat α r q
    IsFeasible r' q' ∧ HasFullPosSupp phat r' q' ∧
    0 ≤ emMassR phat α r q * klDivReal r' r +
        ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ∧
    emMassR phat α r q * klDivReal r' r +
        ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ≤
      klObjReal phat α r q - klObjReal phat α r' q' := by
  intro r' q'
  have hs : HasPosSupp phat α r q := hasFullPosSupp_imp_hasPosSupp hα0 hα1 hfull
  have hmix_nn : ∀ i j, 0 ≤ mix α r q i j := fun i j => (mix_isProb hα0 hα1 hf i).1 j
  have hp_nn : ∀ i j, 0 ≤ phat i j := fun i j => (hp i).1 j
  have hnr_nn : ∀ j, 0 ≤ emNumR phat α r q j := emNumR_nonneg hα0 hp_nn hf.1.1 hmix_nn
  have hnq_nn : ∀ i j, 0 ≤ emNumQ phat α r q i j := emNumQ_nonneg hα1 hp_nn (fun i => (hf.2 i).1) hmix_nn
  have hmr_nn : 0 ≤ emMassR phat α r q := Finset.sum_nonneg fun j _ => hnr_nn j
  have hmq_nn : ∀ i, 0 ≤ emMassQ phat α r q i := fun i => Finset.sum_nonneg fun j _ => hnq_nn i j
  have hr'_prob : IsProb r' := by
    by_cases hm : emMassR phat α r q = 0
    · have heq : r' = r := by ext j; simp [r', emStepR, hm]
      rw [heq]; exact hf.1
    · have heq : r' = fun j => emNumR phat α r q j / emMassR phat α r q := by
        ext j; simp [r', emStepR, hm]
      rw [heq]
      exact ⟨fun j => div_nonneg (hnr_nn j) hmr_nn, by
        rw [← Finset.sum_div]; exact div_self hm⟩
  have hq'_prob : ∀ i, IsProb (q' i) := fun i => by
    by_cases hm : emMassQ phat α r q i = 0
    · have heq : q' i = q i := by ext j; simp [q', emStepQ, hm]
      rw [heq]; exact hf.2 i
    · have heq : q' i = fun j => emNumQ phat α r q i j / emMassQ phat α r q i := by
        ext j; simp [q', emStepQ, hm]
      rw [heq]
      exact ⟨fun j => div_nonneg (hnq_nn i j) (hmq_nn i), by
        rw [← Finset.sum_div]; exact div_self hm⟩
  have hf' : IsFeasible r' q' := ⟨hr'_prob, hq'_prob⟩
  have hfull' : HasFullPosSupp phat r' q' := by
    intro i j hap
    rcases hfull i j hap with ⟨hrp, hqp⟩
    have hmp : 0 < mix α r q i j := hs i j hap
    constructor
    · dsimp [r', emStepR]
      by_cases hm : emMassR phat α r q = 0
      · simpa [hm] using hrp
      · simp only [hm, ↓reduceIte]
        have hαne : α ≠ 0 := by
          intro h0; apply hm; unfold emMassR emNumR gradR; simp [h0]
        have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαne)
        have hnum_pos : 0 < emNumR phat α r q j := by
          refine mul_pos hrp ?_
          calc (0 : ℝ) < α * (phat i j / mix α r q i j) := mul_pos hαp (div_pos hap hmp)
            _ ≤ ∑ i' : I, α * (phat i' j / mix α r q i' j) :=
                Finset.single_le_sum (fun i' _ => mul_nonneg hα0 (div_nonneg (hp_nn i' j) (hmix_nn i' j)))
                  (Finset.mem_univ i)
        exact div_pos hnum_pos (lt_of_le_of_ne hmr_nn (Ne.symm hm))
    · dsimp [q', emStepQ]
      by_cases hm : emMassQ phat α r q i = 0
      · simpa [hm] using hqp
      · simp only [hm, ↓reduceIte]
        have h1αne : 1 - α ≠ 0 := by
          intro h0; apply hm; unfold emMassQ emNumQ gradQ; simp [h0]
        have h1αp : 0 < 1 - α := lt_of_le_of_ne (by linarith) (Ne.symm h1αne)
        have hnum_pos : 0 < emNumQ phat α r q i j :=
          mul_pos hqp (mul_pos h1αp (div_pos hap hmp))
        exact div_pos hnum_pos (lt_of_le_of_ne (hmq_nn i) (Ne.symm hm))
  have hs' : HasPosSupp phat α r' q' := hasFullPosSupp_imp_hasPosSupp hα0 hα1 hfull'
  have hr'_pos_imp : ∀ j, 0 < r' j → 0 < r j := fun j hj => by
    dsimp [r', emStepR] at hj
    by_cases hm : emMassR phat α r q = 0
    · simpa [hm] using hj
    · simp only [hm, ↓reduceIte] at hj
      have hnum_pos : 0 < emNumR phat α r q j := by
        by_contra hle; push Not at hle
        have : emNumR phat α r q j / emMassR phat α r q ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle hmr_nn
        linarith
      by_contra hr0; push Not at hr0
      have : r j = 0 := le_antisymm hr0 (hf.1.1 j)
      simp [emNumR, this] at hnum_pos
  have hq'_pos_imp : ∀ i j, 0 < q' i j → 0 < q i j := fun i j hj => by
    dsimp [q', emStepQ] at hj
    by_cases hm : emMassQ phat α r q i = 0
    · simpa [hm] using hj
    · simp only [hm, ↓reduceIte] at hj
      have hnum_pos : 0 < emNumQ phat α r q i j := by
        by_contra hle; push Not at hle
        have : emNumQ phat α r q i j / emMassQ phat α r q i ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle (hmq_nn i)
        linarith
      by_contra hq0; push Not at hq0
      have : q i j = 0 := le_antisymm hq0 ((hf.2 i).1 j)
      simp [emNumQ, this] at hnum_pos
  have hgap_nn : 0 ≤ emMassR phat α r q * klDivReal r' r +
      ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) :=
    add_nonneg (mul_nonneg hmr_nn (klDivReal_nonneg hr'_prob hf.1 hr'_pos_imp))
      (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hmq_nn i) (klDivReal_nonneg (hq'_prob i) (hf.2 i) (hq'_pos_imp i)))
  have hdescent : emMassR phat α r q * klDivReal r' r +
      ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ≤
      klObjReal phat α r q - klObjReal phat α r' q' := by
    have hR_eq : emMassR phat α r q * klDivReal r' r =
        ∑ j : J, emNumR phat α r q j * Real.log (r' j / r j) := by
      by_cases hm : emMassR phat α r q = 0
      · rw [hm, zero_mul]
        have hzero : ∀ j, emNumR phat α r q j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnr_nn k).mp hm j (Finset.mem_univ j)
        exact (Finset.sum_eq_zero fun j _ => by simp [hzero j]).symm
      · unfold klDivReal; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [r', emStepR]; simp only [hm, ↓reduceIte]; field_simp
    have hQ_eq : ∀ i, emMassQ phat α r q i * klDivReal (q' i) (q i) =
        ∑ j : J, emNumQ phat α r q i j * Real.log (q' i j / q i j) := fun i => by
      by_cases hm : emMassQ phat α r q i = 0
      · rw [hm, zero_mul]
        have hzero : ∀ j, emNumQ phat α r q i j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnq_nn i k).mp hm j (Finset.mem_univ j)
        exact (Finset.sum_eq_zero fun j _ => by simp [hzero j]).symm
      · unfold klDivReal; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [q', emStepQ]; simp only [hm, ↓reduceIte]; field_simp
    rw [hR_eq]
    simp_rw [hQ_eq]
    have hlhs_eq : ∑ j : J, emNumR phat α r q j * Real.log (r' j / r j) +
        ∑ i : I, ∑ j : J, emNumQ phat α r q i j * Real.log (q' i j / q i j) =
        ∑ i : I, ∑ j : J, phat i j *
          ((α * r j / mix α r q i j) * Real.log (r' j / r j) +
           ((1 - α) * q i j / mix α r q i j) * Real.log (q' i j / q i j)) := by
      have h1 : ∑ j : J, emNumR phat α r q j * Real.log (r' j / r j) =
          ∑ i : I, ∑ j : J, phat i j * ((α * r j / mix α r q i j) * Real.log (r' j / r j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold emNumR gradR; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : I, ∑ j : J, emNumQ phat α r q i j * Real.log (q' i j / q i j) =
          ∑ i : I, ∑ j : J, phat i j * (((1 - α) * q i j / mix α r q i j) * Real.log (q' i j / q i j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          unfold emNumQ gradQ; ring
      rw [h1, h2]
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
    have hrhs_eq : klObjReal phat α r q - klObjReal phat α r' q' =
        ∑ i : I, ∑ j : J, phat i j * Real.log (mix α r' q' i j / mix α r q i j) := by
      unfold klObjReal
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hp0 : phat i j = 0
      · simp [hp0]
      · have hap : 0 < phat i j := lt_of_le_of_ne (hp_nn i j) (Ne.symm hp0)
        rw [Real.log_div hap.ne' (hs i j hap).ne', Real.log_div hap.ne' (hs' i j hap).ne',
          Real.log_div (hs' i j hap).ne' (hs i j hap).ne']; ring
    rw [hlhs_eq, hrhs_eq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hp0 : phat i j = 0
    · simp [hp0]
    · have hap : 0 < phat i j := lt_of_le_of_ne (hp_nn i j) (Ne.symm hp0)
      rcases hfull i j hap with ⟨hrp, hqp⟩
      rcases hfull' i j hap with ⟨hrp', hqp'⟩
      have hmp : 0 < mix α r q i j := hs i j hap
      let wr : ℝ := α * r j / mix α r q i j
      let wq : ℝ := (1 - α) * q i j / mix α r q i j
      have hwr_nn : 0 ≤ wr := div_nonneg (mul_nonneg hα0 hrp.le) hmp.le
      have hwq_nn : 0 ≤ wq := div_nonneg (mul_nonneg (by linarith) hqp.le) hmp.le
      have hw_sum : wr + wq = 1 := by
        dsimp [wr, wq, mix]
        rw [← add_div]; exact div_self hmp.ne'
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2
        (div_pos hrp' hrp) (div_pos hqp' hqp) hwr_nn hwq_nn hw_sum
      simp only [smul_eq_mul] at hconc
      have hratio : wr * (r' j / r j) + wq * (q' i j / q i j) = mix α r' q' i j / mix α r q i j := by
        dsimp [wr, wq, mix]; field_simp
      rw [hratio] at hconc
      exact mul_le_mul_of_nonneg_left hconc hap.le
  exact ⟨hf', hfull', hgap_nn, hdescent⟩

private lemma part8_em :
    (∀ {I J : Type*} [Fintype I] [Fintype J]
      (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      IsFeasible r q → HasFullPosSupp phat r q →
      let r' := emStepR phat α r q
      let q' := emStepQ phat α r q
      IsFeasible r' q' ∧ HasFullPosSupp phat r' q' ∧
      0 ≤ emMassR phat α r q * klDivReal r' r +
          ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ∧
      emMassR phat α r q * klDivReal r' r +
          ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ≤
        klObjReal phat α r q - klObjReal phat α r' q') ∧
    (∀ {I J : Type*} [Fintype I] [Fintype J]
      (phat : I → J → ℝ) (α : ℝ) (r0 : J → ℝ) (q0 : I → J → ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      IsFeasible r0 q0 → HasFullPosSupp phat r0 q0 →
      let seq := emIter phat α r0 q0
      ∃ L : ℝ, 0 ≤ L ∧
        Filter.Tendsto (fun t => klObjReal phat α (seq t).1 (seq t).2)
          Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun t =>
          emMassR phat α (seq t).1 (seq t).2 * klDivReal (seq (t + 1)).1 (seq t).1)
          Filter.atTop (nhds 0) ∧
        ∀ i : I, Filter.Tendsto (fun t =>
          emMassQ phat α (seq t).1 (seq t).2 i * klDivReal ((seq (t + 1)).2 i) ((seq t).2 i))
          Filter.atTop (nhds 0)) ∧
    (∀ {I J : Type*} [Fintype I] [Fintype J]
      (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      IsFeasible r q → HasFullPosSupp phat r q →
      emStepR phat α r q = r → emStepQ phat α r q = q →
      ∀ r' q', IsFeasible r' q' → klObj phat α r q ≤ klObj phat α r' q') ∧
    (let phat : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
     let r : Fin 2 → ℝ := ![1, 0]
     let q : Fin 2 → Fin 2 → ℝ := phat
     let rstar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     (∀ i, IsProb (phat i)) ∧ IsFeasible r q ∧ HasPosSupp phat (1 / 2) r q ∧
     emStepR phat (1 / 2) r q = r ∧ emStepQ phat (1 / 2) r q = q ∧
     IsFeasible rstar phat ∧
     klObj phat (1 / 2) rstar phat < klObj phat (1 / 2) r q) := by
  refine ⟨em_step_props, ?_, ?_, ?_⟩
  · intro I J _ _ phat α r0 q0 hα0 hα1 hp hf0 hfull0 seq
    have hinv : ∀ t : ℕ, IsFeasible (seq t).1 (seq t).2 ∧ HasFullPosSupp phat (seq t).1 (seq t).2 := by
      intro t; induction t with
      | zero => exact ⟨hf0, hfull0⟩
      | succ t ih =>
        have hstep := em_step_props phat α (seq t).1 (seq t).2 hα0 hα1 hp ih.1 ih.2
        exact ⟨hstep.1, hstep.2.1⟩
    let val : ℕ → ℝ := fun t => klObjReal phat α (seq t).1 (seq t).2
    have hanti : Antitone val := antitone_nat_of_succ_le fun t => by
      have hstep := em_step_props phat α (seq t).1 (seq t).2 hα0 hα1 hp (hinv t).1 (hinv t).2
      have hle : 0 ≤ val t - val (t + 1) := hstep.2.2.1.trans hstep.2.2.2
      linarith
    have hbdd : BddBelow (Set.range val) := ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact klObjReal_nonneg hα0 hα1 hp (hinv t).1
        (hasFullPosSupp_imp_hasPosSupp hα0 hα1 (hinv t).2)⟩
    have htend : Filter.Tendsto val Filter.atTop (nhds (⨅ t, val t)) :=
      tendsto_atTop_ciInf hanti hbdd
    have hL_nn : 0 ≤ ⨅ t, val t := le_ciInf fun t =>
      klObjReal_nonneg hα0 hα1 hp (hinv t).1
        (hasFullPosSupp_imp_hasPosSupp hα0 hα1 (hinv t).2)
    have hdiff_tend : Filter.Tendsto (fun t => val t - val (t + 1)) Filter.atTop (nhds 0) := by
      have h1 := htend.sub (htend.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using h1
    have hpos_imp : ∀ t : ℕ, (∀ j, 0 < (seq (t + 1)).1 j → 0 < (seq t).1 j) ∧
        (∀ i j, 0 < (seq (t + 1)).2 i j → 0 < (seq t).2 i j) := by
      intro t
      have hmix_nn : ∀ i j, 0 ≤ mix α (seq t).1 (seq t).2 i j :=
        fun i j => (mix_isProb hα0 hα1 (hinv t).1 i).1 j
      constructor
      · intro j hj
        change 0 < emStepR phat α (seq t).1 (seq t).2 j at hj
        unfold emStepR at hj
        split_ifs at hj with hm
        · exact hj
        · have hmr_nn : 0 ≤ emMassR phat α (seq t).1 (seq t).2 :=
            Finset.sum_nonneg fun k _ => emNumR_nonneg hα0 (fun i => (hp i).1) (hinv t).1.1.1 hmix_nn k
          have hnum : 0 < emNumR phat α (seq t).1 (seq t).2 j := by
            by_contra hle; push Not at hle
            linarith [div_nonpos_of_nonpos_of_nonneg hle hmr_nn]
          by_contra hr0; push Not at hr0
          have : (seq t).1 j = 0 := le_antisymm hr0 ((hinv t).1.1.1 j)
          simp [emNumR, this] at hnum
      · intro i j hj
        change 0 < emStepQ phat α (seq t).1 (seq t).2 i j at hj
        unfold emStepQ at hj
        split_ifs at hj with hm
        · exact hj
        · have hmq_nn : 0 ≤ emMassQ phat α (seq t).1 (seq t).2 i :=
            Finset.sum_nonneg fun k _ => emNumQ_nonneg hα1 (fun i' => (hp i').1)
              (fun i' => ((hinv t).1.2 i').1) hmix_nn i k
          have hnum : 0 < emNumQ phat α (seq t).1 (seq t).2 i j := by
            by_contra hle; push Not at hle
            linarith [div_nonpos_of_nonpos_of_nonneg hle hmq_nn]
          by_contra hq0; push Not at hq0
          have : (seq t).2 i j = 0 := le_antisymm hq0 (((hinv t).1.2 i).1 j)
          simp [emNumQ, this] at hnum
    have hR_nn : ∀ t, 0 ≤ emMassR phat α (seq t).1 (seq t).2 * klDivReal (seq (t + 1)).1 (seq t).1 :=
      fun t => mul_nonneg (Finset.sum_nonneg fun k _ =>
        emNumR_nonneg hα0 (fun i => (hp i).1) (hinv t).1.1.1
          (fun i j => (mix_isProb hα0 hα1 (hinv t).1 i).1 j) k)
        (klDivReal_nonneg (hinv (t + 1)).1.1 (hinv t).1.1 (hpos_imp t).1)
    have hQ_nn : ∀ t i, 0 ≤ emMassQ phat α (seq t).1 (seq t).2 i *
        klDivReal ((seq (t + 1)).2 i) ((seq t).2 i) :=
      fun t i => mul_nonneg (Finset.sum_nonneg fun k _ =>
        emNumQ_nonneg hα1 (fun i' => (hp i').1) (fun i' => ((hinv t).1.2 i').1)
          (fun i' j => (mix_isProb hα0 hα1 (hinv t).1 i').1 j) i k)
        (klDivReal_nonneg ((hinv (t + 1)).1.2 i) ((hinv t).1.2 i) ((hpos_imp t).2 i))
    refine ⟨⨅ t, val t, hL_nn, htend, ?_, fun i => ?_⟩
    · refine squeeze_zero hR_nn (fun t => ?_) hdiff_tend
      have hstep := em_step_props phat α (seq t).1 (seq t).2 hα0 hα1 hp (hinv t).1 (hinv t).2
      dsimp only at hstep
      have hsum_nn : 0 ≤ ∑ i : I, emMassQ phat α (seq t).1 (seq t).2 i *
          klDivReal ((seq (t + 1)).2 i) ((seq t).2 i) := Finset.sum_nonneg fun i _ => hQ_nn t i
      change _ ≤ val t - val (t + 1)
      have hdesc : emMassR phat α (seq t).1 (seq t).2 * klDivReal (seq (t + 1)).1 (seq t).1 +
          ∑ i : I, emMassQ phat α (seq t).1 (seq t).2 i *
            klDivReal ((seq (t + 1)).2 i) ((seq t).2 i) ≤ val t - val (t + 1) := hstep.2.2.2
      linarith
    · refine squeeze_zero (fun t => hQ_nn t i) (fun t => ?_) hdiff_tend
      have hstep := em_step_props phat α (seq t).1 (seq t).2 hα0 hα1 hp (hinv t).1 (hinv t).2
      dsimp only at hstep
      have hle_sum : emMassQ phat α (seq t).1 (seq t).2 i *
          klDivReal ((seq (t + 1)).2 i) ((seq t).2 i) ≤
          ∑ i' : I, emMassQ phat α (seq t).1 (seq t).2 i' *
            klDivReal ((seq (t + 1)).2 i') ((seq t).2 i') :=
        Finset.single_le_sum (fun i' _ => hQ_nn t i') (Finset.mem_univ i)
      have hdesc : emMassR phat α (seq t).1 (seq t).2 * klDivReal (seq (t + 1)).1 (seq t).1 +
          ∑ i' : I, emMassQ phat α (seq t).1 (seq t).2 i' *
            klDivReal ((seq (t + 1)).2 i') ((seq t).2 i') ≤ val t - val (t + 1) := hstep.2.2.2
      linarith [hR_nn t]
  · intro I J _ _ phat α r q hα0 hα1 hp hf hfull hfixR hfixQ
    have hs : HasPosSupp phat α r q := hasFullPosSupp_imp_hasPosSupp hα0 hα1 hfull
    have hmix_nn : ∀ i j, 0 ≤ mix α r q i j := fun i j => (mix_isProb hα0 hα1 hf i).1 j
    have hgr : ∀ j, gradR phat α r q j ≤ emMassR phat α r q := fun j => by
      by_cases hm : emMassR phat α r q = 0
      · have hzero : ∀ k, emNumR phat α r q k = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
            emNumR_nonneg hα0 (fun i => (hp i).1) hf.1.1 hmix_nn l).mp hm k (Finset.mem_univ k)
        have hgj : gradR phat α r q j = 0 := by
          unfold gradR
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hp0 : phat i j = 0
          · simp [hp0]
          · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
            have hrp : 0 < r j := (hfull i j hap).1
            have : r j * gradR phat α r q j = 0 := hzero j
            have hg0 : gradR phat α r q j = 0 := (mul_eq_zero.mp this).resolve_left hrp.ne'
            have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
              mul_nonneg hα0 (div_nonneg ((hp i').1 j) (hmix_nn i' j))).mp hg0 i (Finset.mem_univ i)
            exact hterm0
        linarith
      · have hmp : 0 < emMassR phat α r q :=
          lt_of_le_of_ne (Finset.sum_nonneg fun k _ =>
            emNumR_nonneg hα0 (fun i => (hp i).1) hf.1.1 hmix_nn k) (Ne.symm hm)
        by_cases hany : ∃ i, 0 < phat i j
        · rcases hany with ⟨i₀, hi₀⟩
          have hrp : 0 < r j := (hfull i₀ j hi₀).1
          have heq := congrFun hfixR j
          dsimp [emStepR, emNumR] at heq
          simp only [hm, ↓reduceIte] at heq
          rw [div_eq_iff hmp.ne'] at heq
          have : r j * gradR phat α r q j = r j * emMassR phat α r q := by linarith
          exact le_of_eq (mul_left_cancel₀ hrp.ne' this)
        · push Not at hany
          have hgj : gradR phat α r q j = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [le_antisymm (hany i) ((hp i).1 j)]
          linarith
    have hgq : ∀ i j, gradQ phat α r q i j ≤ emMassQ phat α r q i := fun i j => by
      by_cases hm : emMassQ phat α r q i = 0
      · have hzero : ∀ k, emNumQ phat α r q i k = 0 := fun k =>
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
            emNumQ_nonneg hα1 (fun i' => (hp i').1) (fun i' => (hf.2 i').1) hmix_nn i l).mp hm k (Finset.mem_univ k)
        by_cases hp0 : phat i j = 0
        · simp [gradQ, hp0, hm]
        · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
          have hqp : 0 < q i j := (hfull i j hap).2
          have : q i j * gradQ phat α r q i j = 0 := hzero j
          rw [(mul_eq_zero.mp this).resolve_left hqp.ne', hm]
      · have hmp : 0 < emMassQ phat α r q i :=
          lt_of_le_of_ne (Finset.sum_nonneg fun k _ =>
            emNumQ_nonneg hα1 (fun i' => (hp i').1) (fun i' => (hf.2 i').1) hmix_nn i k) (Ne.symm hm)
        by_cases hp0 : phat i j = 0
        · simp [gradQ, hp0]; exact hmp.le
        · have hap : 0 < phat i j := lt_of_le_of_ne ((hp i).1 j) (Ne.symm hp0)
          have hqp : 0 < q i j := (hfull i j hap).2
          have heq := congrFun (congrFun hfixQ i) j
          dsimp [emStepQ, emNumQ] at heq
          simp only [hm, ↓reduceIte] at heq
          rw [div_eq_iff hmp.ne'] at heq
          have : q i j * gradQ phat α r q i j = q i j * emMassQ phat α r q i := by linarith
          exact le_of_eq (mul_left_cancel₀ hqp.ne' this)
    exact kkt_suff hα0 hα1 hp hf hs hgr hgq
  · intro phat r q rstar
    have hp : ∀ i, IsProb (phat i) := fun i =>
      ⟨fun j => by fin_cases i <;> fin_cases j <;> simp [phat],
       by fin_cases i <;> simp [phat]⟩
    have hf : IsFeasible r q :=
      ⟨⟨fun j => by fin_cases j <;> norm_num [r], by simp [r, Fin.sum_univ_two]⟩, hp⟩
    have hs : HasPosSupp phat (1 / 2) r q := fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [mix, phat, r, q] at h ⊢
      norm_num
    have hfr : emStepR phat (1 / 2) r q = r := by
      ext j; fin_cases j <;>
        norm_num [emStepR, emMassR, emNumR, gradR, mix, phat, r, q, Fin.sum_univ_two]
    have hfq : emStepQ phat (1 / 2) r q = q := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [emStepQ, emMassQ, emNumQ, gradQ, mix, phat, r, q, Fin.sum_univ_two]
    have hfs : IsFeasible rstar phat :=
      ⟨⟨fun j => by fin_cases j <;> norm_num [rstar], by norm_num [rstar, Fin.sum_univ_two]⟩, hp⟩
    have hss : HasPosSupp phat (1 / 2) rstar phat := fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [mix, phat, rstar] at h ⊢ <;> norm_num at h ⊢
    have hlt : klObjReal phat (1 / 2) rstar phat < klObjReal phat (1 / 2) r q := by
      have h1 : klObjReal phat (1 / 2) rstar phat = Real.log ((16 : ℝ) / 9) := by
        unfold klObjReal
        simp only [Fin.sum_univ_two, phat, mix, rstar, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        norm_num
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have h2 : klObjReal phat (1 / 2) r q = Real.log 2 := by
        unfold klObjReal
        simp only [Fin.sum_univ_two, phat, q, mix, r, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        norm_num
      rw [h1, h2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    refine ⟨hp, hf, hs, hfr, hfq, hfs, ?_⟩
    rw [klObj_eq_coe hp hfs (by norm_num) (by norm_num) hss,
        klObj_eq_coe hp hf (by norm_num) (by norm_num) hs]
    exact_mod_cast hlt

end OMA.P_mo_290953_c2

open OMA.S_mo_290953_c2 OMA.P_mo_290953_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_290953_c2.main :=
  ⟨parent_feasible, part2_gibbs, part3_zero_iff, part4_nonident,
   part5_convex, part6_exists_min, part7_kkt, part8_em⟩
