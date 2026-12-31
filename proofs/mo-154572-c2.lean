import OMAStatements.S_mo_154572_c2

/-! Proof of `mo-154572-c2`: bounds, characterizations, exact binary closed form,
and linear-program equivalence for total variation utility under a total variation
privacy constraint in a Markov chain `V - X - Z`. -/

namespace OMA.S_mo_154572_c2_proof

open OMA.S_mo_154572_c2
open scoped BigOperators

section Helpers

variable {X V Z : Type} [Fintype X] [Fintype V] [Fintype Z]

private lemma px_nonneg {P : X → V → ℝ} (hP : Joint P) (x : X) : 0 ≤ px P x :=
  Finset.sum_nonneg fun v _ => hP.1 x v

private lemma pv_nonneg {P : X → V → ℝ} (hP : Joint P) (v : V) : 0 ≤ pv P v :=
  Finset.sum_nonneg fun x _ => hP.1 x v

private lemma sum_px {P : X → V → ℝ} (hP : Joint P) : ∑ x, px P x = 1 := hP.2

private lemma sum_pv {P : X → V → ℝ} (hP : Joint P) : ∑ v, pv P v = 1 := by
  dsimp only [pv]
  rw [Finset.sum_comm]
  exact hP.2

private lemma px_eq_zero_imp {P : X → V → ℝ} (hP : Joint P) {x : X} (hx : px P x = 0) (v : V) :
    P x v = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => hP.1 x v').mp hx
  exact h v (Finset.mem_univ v)

private lemma px_le_one {P : X → V → ℝ} (hP : Joint P) (x : X) : px P x ≤ 1 := by
  calc px P x ≤ ∑ y, px P y :=
        Finset.single_le_sum (fun y _ => px_nonneg hP y) (Finset.mem_univ x)
    _ = 1 := sum_px hP

private lemma sum_sq_px_le_one {P : X → V → ℝ} (hP : Joint P) :
    ∑ x, (px P x) ^ 2 ≤ 1 := by
  calc ∑ x, (px P x) ^ 2
      ≤ ∑ x, px P x := Finset.sum_le_sum fun x _ => by
          have h0 := px_nonneg hP x
          have h1 := px_le_one hP x
          nlinarith
    _ = 1 := sum_px hP

omit [Fintype Z] in
private lemma sum_dx {P : X → V → ℝ} (hP : Joint P) (K : X → Z → ℝ) (z : Z) :
    ∑ x, dx P K x z = 0 := by
  dsimp only [dx]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_px hP, one_mul]
  exact sub_self _

private lemma utility_nonneg (P : X → V → ℝ) (K : X → Z → ℝ) : 0 ≤ utility P K := by
  dsimp only [utility]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

private lemma leakage_nonneg (P : X → V → ℝ) (K : X → Z → ℝ) : 0 ≤ leakage P K := by
  dsimp only [leakage]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

private lemma utility_const [DecidableEq Z] {P : X → V → ℝ} (hP : Joint P) (z₀ : Z) :
    utility P (fun _ z => if z = z₀ then (1 : ℝ) else 0) = 0 := by
  dsimp only [utility, dx, pz]
  have hpz : ∀ z : Z, ∑ x, px P x * (if z = z₀ then (1 : ℝ) else 0) =
      if z = z₀ then 1 else 0 := by
    intro z; rw [← Finset.sum_mul, sum_px hP, one_mul]
  simp_rw [hpz]; simp

private lemma leakage_const [DecidableEq Z] {P : X → V → ℝ} (hP : Joint P) (z₀ : Z) :
    leakage P (fun _ z => if z = z₀ then (1 : ℝ) else 0) = 0 := by
  dsimp only [leakage, dv, pz]
  have hpz : ∀ z : Z, ∑ x, px P x * (if z = z₀ then (1 : ℝ) else 0) =
      if z = z₀ then 1 else 0 := by
    intro z; rw [← Finset.sum_mul, sum_px hP, one_mul]
  have hdv : ∀ v z, (∑ x, P x v * (if z = z₀ then (1 : ℝ) else 0)) -
      pv P v * (if z = z₀ then 1 else 0) = 0 := by
    intro v z; rw [← Finset.sum_mul]; dsimp only [pv]; ring
  simp_rw [hpz, hdv]; simp

private lemma zero_mem_allValues {P : X → V → ℝ} (hP : Joint P) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : ℝ) ∈ allValues P ε := by
  refine ⟨Unit, inferInstance, fun _ _ => 1, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ => by norm_num, fun _ => by simp⟩
  · have h := leakage_const hP ()
    have heq : (fun (_ : X) (z : Unit) => if z = () then (1 : ℝ) else 0) = fun _ _ => 1 := by
      ext _ z; cases z; simp
    rw [heq] at h; rw [h]; exact hε
  · have h := utility_const hP ()
    have heq : (fun (_ : X) (z : Unit) => if z = () then (1 : ℝ) else 0) = fun _ _ => 1 := by
      ext _ z; cases z; simp
    rw [heq] at h; exact h

omit [Fintype Z] in
private lemma dv_eq_sum_cond {P : X → V → ℝ} (hP : Joint P) (K : X → Z → ℝ) (v : V) (z : Z) :
    dv P K v z = ∑ x, (if px P x = 0 then 0 else P x v / px P x) * dx P K x z := by
  dsimp only [dv, dx]
  have hterm : ∀ x, (if px P x = 0 then 0 else P x v / px P x) * (px P x * (K x z - pz P K z)) =
      P x v * K x z - P x v * pz P K z := by
    intro x
    by_cases hx : px P x = 0
    · simp [hx, px_eq_zero_imp hP hx v]
    · simp only [hx, ↓reduceIte]
      field_simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rfl

private lemma utility_id [DecidableEq X] {P : X → V → ℝ} (hP : Joint P) :
    utility P (fun x z : X => if x = z then (1 : ℝ) else 0) = 1 - ∑ x, (px P x) ^ 2 := by
  dsimp only [utility, dx, pz]
  have hpz : ∀ z : X, ∑ x, px P x * (if x = z then (1 : ℝ) else 0) = px P z := by
    intro z; simp
  simp_rw [hpz]
  have hinner : ∀ z : X, ∑ x : X, |px P x * ((if x = z then (1 : ℝ) else 0) - px P z)| =
      2 * px P z * (1 - px P z) := by
    intro z
    have hsplit : ∀ x : X, |px P x * ((if x = z then (1 : ℝ) else 0) - px P z)| =
        if x = z then px P z * (1 - px P z) else px P x * px P z := by
      intro x
      have hx0 := px_nonneg hP x
      have hz0 := px_nonneg hP z
      have hz1 := px_le_one hP z
      by_cases hxz : x = z
      · subst hxz; simp [abs_of_nonneg (mul_nonneg hz0 (sub_nonneg.mpr hz1))]
      · simp only [hxz, ↓reduceIte, zero_sub, mul_neg, abs_neg]
        exact abs_of_nonneg (mul_nonneg hx0 hz0)
    simp_rw [hsplit]
    rw [Finset.sum_ite]
    have h1 : (Finset.univ.filter (fun x : X => x = z)) = {z} := by ext x; simp
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : X => x ≠ z), px P x * px P z =
        (1 - px P z) * px P z := by
      have hall := Finset.add_sum_erase Finset.univ (fun x : X => px P x * px P z) (Finset.mem_univ z)
      have heq : Finset.univ.filter (fun x : X => x ≠ z) = Finset.univ.erase z := by ext x; simp
      rw [heq]
      have htot : ∑ x : X, px P x * px P z = px P z := by rw [← Finset.sum_mul, sum_px hP, one_mul]
      linarith
    rw [h1, Finset.sum_singleton, h2]; ring
  simp_rw [hinner]
  have hsum : ∑ z : X, 2 * px P z * (1 - px P z) = 2 * (1 - ∑ z : X, (px P z) ^ 2) := by
    have : ∀ z : X, 2 * px P z * (1 - px P z) = 2 * px P z - 2 * (px P z) ^ 2 := fun _ => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_px hP]
    ring
  rw [hsum]; ring

private lemma part1_bounds {P : X → V → ℝ} (hP : Joint P) (K : X → Z → ℝ) (hK : Channel K) :
    utility P K ≤ 1 - ∑ x, (px P x) ^ 2 ∧ leakage P K ≤ utility P K := by
  classical
  constructor
  · dsimp only [utility]
    have hle_z : ∀ z : Z, ∑ x : X, |dx P K x z| ≤
        ∑ x : X, ∑ y : X, px P x * px P y * (if x = y then 0 else K x z + K y z) := by
      intro z
      refine Finset.sum_le_sum fun x _ => ?_
      have hdx_eq : dx P K x z = px P x * ∑ y : X, px P y * (K x z - K y z) := by
        dsimp only [dx, pz]
        congr 1
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_px hP, one_mul]
      rw [hdx_eq, abs_mul, abs_of_nonneg (px_nonneg hP x)]
      calc px P x * |∑ y : X, px P y * (K x z - K y z)|
          ≤ px P x * ∑ y : X, |px P y * (K x z - K y z)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (px_nonneg hP x)
        _ = ∑ y : X, px P x * |px P y * (K x z - K y z)| := Finset.mul_sum _ _ _
        _ ≤ ∑ y : X, px P x * px P y * (if x = y then 0 else K x z + K y z) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (px_nonneg hP y), ← mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (px_nonneg hP x) (px_nonneg hP y))
            by_cases hxy : x = y
            · subst hxy; simp
            · simp only [hxy, ↓reduceIte]
              have h1 := hK.1 x z
              have h2 := hK.1 y z
              rw [abs_le]; constructor <;> linarith
    have htot : ∑ z : Z, ∑ x : X, |dx P K x z| ≤ 2 * (1 - ∑ x : X, (px P x) ^ 2) := by
      calc ∑ z : Z, ∑ x : X, |dx P K x z|
          ≤ ∑ z : Z, ∑ x : X, ∑ y : X, px P x * px P y * (if x = y then 0 else K x z + K y z) :=
            Finset.sum_le_sum fun z _ => hle_z z
        _ = ∑ x : X, ∑ y : X, px P x * px P y * ∑ z : Z, (if x = y then 0 else K x z + K y z) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum]
        _ = ∑ x : X, ∑ y : X, (if x = y then 0 else 2 * px P x * px P y) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            by_cases hxy : x = y
            · simp [hxy]
            · simp only [hxy, ↓reduceIte]
              rw [Finset.sum_add_distrib, hK.2 x, hK.2 y]; ring
        _ = 2 * (1 - ∑ x : X, (px P x) ^ 2) := by
            have heq : ∀ x y : X, (if x = y then (0 : ℝ) else 2 * px P x * px P y) =
                2 * px P x * px P y - if x = y then 2 * px P x * px P y else 0 := by
              intro x y; split_ifs <;> ring
            simp_rw [heq]
            simp_rw [Finset.sum_sub_distrib]
            have h1 : ∑ x : X, ∑ y : X, 2 * px P x * px P y = 2 := by
              have : ∀ x : X, ∑ y : X, 2 * px P x * px P y = 2 * px P x := by
                intro x; rw [← Finset.mul_sum, sum_px hP, mul_one]
              simp_rw [this]; rw [← Finset.mul_sum, sum_px hP, mul_one]
            have h2 : ∑ x : X, ∑ y : X, (if x = y then 2 * px P x * px P y else 0) =
                2 * ∑ x : X, (px P x) ^ 2 := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro x _; ring
            rw [h1, h2]; ring
    linarith
  · dsimp only [leakage, utility]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
    calc ∑ v : V, |dv P K v z|
        ≤ ∑ v : V, ∑ x : X, (if px P x = 0 then 0 else P x v / px P x) * |dx P K x z| := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [dv_eq_sum_cond hP K v z]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul]
          have hnn : 0 ≤ (if px P x = 0 then 0 else P x v / px P x) := by
            split_ifs with hx
            · exact le_rfl
            · exact div_nonneg (hP.1 x v) (px_nonneg hP x)
          rw [abs_of_nonneg hnn]
      _ = ∑ x : X, (∑ v : V, (if px P x = 0 then 0 else P x v / px P x)) * |dx P K x z| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]
      _ ≤ ∑ x : X, |dx P K x z| := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : px P x = 0
          · simp [hx, abs_nonneg]
          · simp only [hx, ↓reduceIte]
            rw [← Finset.sum_div]
            change (px P x / px P x) * |dx P K x z| ≤ |dx P K x z|
            rw [div_self hx, one_mul]

private lemma leakage_eq_zero_of_indep {P : X → V → ℝ} (hP : Joint P)
    (hind : ∀ x₁ x₂ v, P x₁ v * px P x₂ = P x₂ v * px P x₁) (K : X → Z → ℝ) :
    leakage P K = 0 := by
  have hdv : ∀ v z, dv P K v z = 0 := by
    intro v z
    dsimp only [dv, pz, pv]
    have h1 : ∀ x : X, P x v = pv P v * px P x := by
      intro x
      have hs := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hind x y v)
      rw [← Finset.mul_sum, sum_px hP, mul_one, ← Finset.sum_mul] at hs
      exact hs
    have hterm : ∑ x : X, P x v * K x z = pv P v * ∑ x : X, px P x * K x z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [h1 x, mul_assoc]
    dsimp only [pv] at hterm
    rw [hterm, sub_self]
  dsimp only [leakage]
  rw [Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun v _ => by rw [hdv v z, abs_zero], zero_div]

private lemma part1 :
    ∀ {X V : Type} [Fintype X] [Fintype V] (P : X → V → ℝ),
      Joint P → ∀ ε : ℝ, 0 ≤ ε →
      (∀ (Z : Type) [Fintype Z] (K : X → Z → ℝ), Channel K →
        utility P K ≤ 1 - ∑ x, (px P x) ^ 2 ∧ leakage P K ≤ utility P K) ∧
      (((∀ x₁ x₂ v, P x₁ v * px P x₂ = P x₂ v * px P x₁) ∨
        1 - ∑ x, (px P x) ^ 2 ≤ ε) →
        IsGreatest (allValues P ε) (1 - ∑ x, (px P x) ^ 2)) := by
  intro X V _ _ P hP ε hε
  constructor
  · intro Z _ K hK
    exact part1_bounds hP K hK
  · intro hcase
    classical
    refine ⟨?_, ?_⟩
    · refine ⟨X, inferInstance, fun x z => if x = z then 1 else 0, ?_, ?_, utility_id hP⟩
      · exact ⟨fun x z => by dsimp only; split_ifs <;> norm_num, fun x => by simp⟩
      · rcases hcase with hind | hbig
        · rw [leakage_eq_zero_of_indep hP hind]; exact hε
        · have hbd := part1_bounds hP (fun x z => if x = z then (1 : ℝ) else 0)
            ⟨fun x z => by dsimp only; split_ifs <;> norm_num, fun x => by simp⟩
          rw [utility_id hP] at hbd
          exact le_trans hbd.2 hbig
    · rintro t ⟨Z, fZ, K, hK, _, rfl⟩
      let _ : Fintype Z := fZ
      exact (part1_bounds hP K hK).1

private lemma part2 :
    ∀ {X V : Type} [Fintype X] [Fintype V] (P : X → V → ℝ),
      Joint P →
      (IsGreatest (allValues P 0) 0 ↔
        ∀ c : X → ℝ, (∑ x, px P x * c x = 0) → (∀ v, ∑ x, P x v * c x = 0) →
          ∀ x, px P x * c x = 0) := by
  intro X V _ _ P hP
  constructor
  · intro hG c hsum_px hsum_P x₀
    by_contra hne
    let M : ℝ := 1 + ∑ x : X, |c x|
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ x : X, |c x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hc_le : ∀ x : X, |c x| ≤ M := fun x => by
      have := Finset.single_le_sum (fun y _ => abs_nonneg (c y)) (Finset.mem_univ x)
      linarith
    let K : X → Bool → ℝ := fun x b => if b then (1 + c x / M) / 2 else (1 - c x / M) / 2
    have hK : Channel K := by
      refine ⟨fun x b => ?_, fun x => ?_⟩
      · have h1 : -1 ≤ c x / M ∧ c x / M ≤ 1 := abs_le.mp (by rw [abs_div, abs_of_pos hM_pos]; exact (div_le_one hM_pos).mpr (hc_le x))
        cases b <;> dsimp only [K] <;> simp <;> linarith
      · simp only [Fintype.sum_bool, K, ↓reduceIte, Bool.false_eq_true]; ring
    have hpz_t : pz P K true = 1 / 2 := by
      dsimp only [pz, K]
      simp only [↓reduceIte]
      have : ∀ x : X, px P x * ((1 + c x / M) / 2) = px P x / 2 + px P x * c x / (2 * M) := fun x => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_px hP, hsum_px]
      simp
    have hpz_f : pz P K false = 1 / 2 := by
      dsimp only [pz, K]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : ∀ x : X, px P x * ((1 - c x / M) / 2) = px P x / 2 - px P x * c x / (2 * M) := fun x => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_px hP, hsum_px]
      simp
    have hdv_z : ∀ v b, dv P K v b = 0 := by
      intro v b
      cases b
      · dsimp only [dv, K]; rw [hpz_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have : ∀ x : X, P x v * ((1 - c x / M) / 2) = P x v / 2 - P x v * c x / (2 * M) := fun x => by ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum_P v]
        dsimp only [pv]; ring
      · dsimp only [dv, K]; rw [hpz_t]; simp only [↓reduceIte]
        have : ∀ x : X, P x v * ((1 + c x / M) / 2) = P x v / 2 + P x v * c x / (2 * M) := fun x => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum_P v]
        dsimp only [pv]; ring
    have hleak : leakage P K ≤ 0 := by
      dsimp only [leakage]; simp [hdv_z]
    have hutil_pos : 0 < utility P K := by
      have hterm_pos : 0 < |dx P K x₀ true| := by
        dsimp only [dx, K]; rw [hpz_t]; simp only [↓reduceIte]
        have : px P x₀ * ((1 + c x₀ / M) / 2 - 1 / 2) = px P x₀ * c x₀ / (2 * M) := by ring
        rw [this]
        exact abs_pos.mpr (div_ne_zero hne (by linarith))
      have hsum_pos : 0 < ∑ x : X, |dx P K x true| :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun x : X => |dx P K x true|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ x₀))
      dsimp only [utility]
      rw [Fintype.sum_bool]
      have hnn : 0 ≤ ∑ x : X, |dx P K x false| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hle : utility P K ≤ 0 := hG.2 ⟨Bool, inferInstance, K, hK, hleak, rfl⟩
    linarith
  · intro hlin
    refine ⟨zero_mem_allValues hP le_rfl, ?_⟩
    rintro t ⟨Z, fZ, K, _, hleak, rfl⟩
    let _ : Fintype Z := fZ
    have hdv_zero : ∀ z v, dv P K v z = 0 := by
      have hsum0 : ∑ z : Z, ∑ v : V, |dv P K v z| = 0 := by
        have hnn := leakage_nonneg P K
        dsimp only [leakage] at hleak hnn
        linarith
      intro z v
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _).mp hsum0 z (Finset.mem_univ z)
      have hv := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hz v (Finset.mem_univ v)
      exact abs_eq_zero.mp hv
    have hdx_zero : ∀ z x, dx P K x z = 0 := by
      intro z
      refine hlin (fun x => K x z - pz P K z) ?_ ?_
      · exact sum_dx hP K z
      · intro v
        have h := hdv_zero z v
        dsimp only [dv, pv] at h
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        exact h
    dsimp only [utility]
    simp [hdx_zero]

private lemma binary_utility_leakage (P : Bool → Bool → ℝ) (hP : Joint P)
    (K : Bool → Z → ℝ) :
    let p0 := px P false
    let p1 := px P true
    let detP := P true true * P false false - P true false * P false true
    utility P K = p0 * p1 * ∑ z : Z, |K true z - K false z| ∧
    leakage P K = |detP| * ∑ z : Z, |K true z - K false z| := by
  intro p0 p1 detP
  have hpx_sum : p0 + p1 = 1 := by
    have h := sum_px hP; rw [Fintype.sum_bool] at h; linarith
  have hp0_eq : p0 = P false true + P false false := by
    dsimp only [p0, px]; exact Fintype.sum_bool _
  have hp1_eq : p1 = P true true + P true false := by
    dsimp only [p1, px]; exact Fintype.sum_bool _
  have hdx_t : ∀ z : Z, dx P K true z = p0 * p1 * (K true z - K false z) := by
    intro z; dsimp only [dx, pz]; rw [Fintype.sum_bool]
    change p1 * (K true z - (p1 * K true z + p0 * K false z)) = p0 * p1 * (K true z - K false z)
    have : p1 = 1 - p0 := by linarith
    rw [this]; ring
  have hdx_f : ∀ z : Z, dx P K false z = -(p0 * p1 * (K true z - K false z)) := by
    intro z; dsimp only [dx, pz]; rw [Fintype.sum_bool]
    change p0 * (K false z - (p1 * K true z + p0 * K false z)) = -(p0 * p1 * (K true z - K false z))
    have : p0 = 1 - p1 := by linarith
    rw [this]; ring
  have hsum4 : P true true + P true false + P false true + P false false = 1 := by linarith
  have hdv_t : ∀ z : Z, dv P K true z = detP * (K true z - K false z) := by
    intro z; dsimp only [dv, pz, pv]; rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    change (P true true * K true z + P false true * K false z) -
      (P true true + P false true) * (p1 * K true z + p0 * K false z) =
      detP * (K true z - K false z)
    dsimp only [detP]; rw [hp0_eq, hp1_eq]
    linear_combination -(P true true * K true z + P false true * K false z) * hsum4
  have hdv_f : ∀ z : Z, dv P K false z = -(detP * (K true z - K false z)) := by
    intro z; dsimp only [dv, pz, pv]; rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    change (P true false * K true z + P false false * K false z) -
      (P true false + P false false) * (p1 * K true z + p0 * K false z) =
      -(detP * (K true z - K false z))
    dsimp only [detP]; rw [hp0_eq, hp1_eq]
    linear_combination -(P true false * K true z + P false false * K false z) * hsum4
  have hp01_nn : 0 ≤ p0 * p1 := mul_nonneg (px_nonneg hP false) (px_nonneg hP true)
  constructor
  · dsimp only [utility]
    have hstep : ∀ z : Z, ∑ x : Bool, |dx P K x z| = 2 * (p0 * p1 * |K true z - K false z|) := by
      intro z; rw [Fintype.sum_bool, hdx_t z, hdx_f z, abs_neg, abs_mul, abs_of_nonneg hp01_nn]; ring
    simp_rw [hstep]
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  · dsimp only [leakage]
    have hstep : ∀ z : Z, ∑ v : Bool, |dv P K v z| = 2 * (|detP| * |K true z - K false z|) := by
      intro z; rw [Fintype.sum_bool, hdv_t z, hdv_f z, abs_neg, abs_mul]; ring
    simp_rw [hstep]
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma part3 :
    ∀ (P : Bool → Bool → ℝ),
      Joint P → ∀ ε : ℝ, 0 ≤ ε →
      let p0 := px P false
      let p1 := px P true
      let detP := P true true * P false false - P true false * P false true
      IsGreatest (allValues P ε)
        (if detP = 0 then 2 * p0 * p1 else min (2 * p0 * p1) (p0 * p1 * ε / |detP|)) := by
  intro P hP ε hε p0 p1 detP
  have hsum_le_2 : ∀ (Z : Type) [Fintype Z] (K : Bool → Z → ℝ), Channel K →
      ∑ z : Z, |K true z - K false z| ≤ 2 := by
    intro Z _ K hK
    calc ∑ z : Z, |K true z - K false z|
        ≤ ∑ z : Z, (K true z + K false z) := Finset.sum_le_sum fun z _ => by
            have h1 := hK.1 true z; have h2 := hK.1 false z
            rw [abs_le]; constructor <;> linarith
      _ = ∑ z : Z, K true z + ∑ z : Z, K false z := Finset.sum_add_distrib
      _ = 2 := by rw [hK.2 true, hK.2 false]; norm_num
  have hmk : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let K : Bool → Bool → ℝ := fun x z => if x = z then (1 + t) / 2 else (1 - t) / 2
      Channel K ∧ ∑ z : Bool, |K true z - K false z| = 2 * t := by
    intro t ht0 ht1 K
    refine ⟨⟨fun x z => by dsimp only [K]; split_ifs <;> linarith,
      fun x => by cases x <;> simp only [Fintype.sum_bool, K] <;> norm_num <;> ring⟩, ?_⟩
    simp only [Fintype.sum_bool, K, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    have h1 : (1 + t) / 2 - (1 - t) / 2 = t := by ring
    have h2 : (1 - t) / 2 - (1 + t) / 2 = -t := by ring
    rw [h1, h2, abs_neg, abs_of_nonneg ht0]; ring
  have hp01 : 0 ≤ p0 * p1 := mul_nonneg (px_nonneg hP false) (px_nonneg hP true)
  by_cases hdet : detP = 0
  · simp only [hdet, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rcases hmk 1 (by norm_num) (by norm_num) with ⟨hK, hsum⟩
      have hul := binary_utility_leakage P hP (fun x z : Bool => if x = z then (1 + 1) / 2 else (1 - 1) / 2)
      refine ⟨Bool, inferInstance, _, hK, ?_, ?_⟩
      · rw [hul.2]; change |detP| * _ ≤ ε; rw [hdet, abs_zero, zero_mul]; exact hε
      · rw [hul.1, hsum]; ring
    · rintro u ⟨Z, fZ, K, hK, _, rfl⟩
      let _ : Fintype Z := fZ
      rw [(binary_utility_leakage P hP K).1]
      calc p0 * p1 * ∑ z : Z, |K true z - K false z|
          ≤ p0 * p1 * 2 := mul_le_mul_of_nonneg_left (hsum_le_2 Z K hK) hp01
        _ = 2 * p0 * p1 := by ring
  · simp only [hdet, ↓reduceIte]
    have hpos : 0 < |detP| := abs_pos.mpr hdet
    let t : ℝ := min 1 (ε / (2 * |detP|))
    have ht0 : 0 ≤ t := le_min (by norm_num) (div_nonneg hε (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    refine ⟨?_, ?_⟩
    · rcases hmk t ht0 ht1 with ⟨hK, hsum⟩
      have hul := binary_utility_leakage P hP (fun x z : Bool => if x = z then (1 + t) / 2 else (1 - t) / 2)
      refine ⟨Bool, inferInstance, _, hK, ?_, ?_⟩
      · rw [hul.2, hsum]
        calc |detP| * (2 * t)
            ≤ |detP| * (2 * (ε / (2 * |detP|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hpos.le
          _ = ε := by field_simp
      · rw [hul.1, hsum]
        change p0 * p1 * (2 * min 1 (ε / (2 * |detP|))) = min (2 * p0 * p1) (p0 * p1 * ε / |detP|)
        have heq1 : p0 * p1 * (2 * 1) = 2 * p0 * p1 := by ring
        have heq2 : p0 * p1 * (2 * (ε / (2 * |detP|))) = p0 * p1 * ε / |detP| := by field_simp
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          mul_min_of_nonneg _ _ hp01, heq1, heq2]
    · rintro u ⟨Z, fZ, K, hK, hleak, rfl⟩
      let _ : Fintype Z := fZ
      have hul := binary_utility_leakage P hP K
      rw [hul.1]; rw [hul.2] at hleak
      refine le_min ?_ ?_
      · calc p0 * p1 * ∑ z : Z, |K true z - K false z|
            ≤ p0 * p1 * 2 := mul_le_mul_of_nonneg_left (hsum_le_2 Z K hK) hp01
          _ = 2 * p0 * p1 := by ring
      · have hs : ∑ z : Z, |K true z - K false z| ≤ ε / |detP| :=
          (le_div_iff₀' hpos).mpr hleak
        calc p0 * p1 * ∑ z : Z, |K true z - K false z|
            ≤ p0 * p1 * (ε / |detP|) := mul_le_mul_of_nonneg_left hs hp01
          _ = p0 * p1 * ε / |detP| := by ring

private lemma part4 :
    ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] (P : X → V → ℝ),
      Joint P → ∀ ε : ℝ, 0 ≤ ε →
      ∀ (L : X → V → ℝ) (M : ℝ),
        (∀ x x' : X, ∑ v, L x v * P x' v = if x = x' then px P x else 0) →
        (∀ v : V, ∑ x, |L x v| ≤ M) →
        ∀ t ∈ allValues P ε, t ≤ M * ε := by
  intro X V _ _ _ P hP ε hε L M hL hM
  have hM_nn : 0 ≤ M := by
    by_contra hlt
    have hV_ne : Nonempty V := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h0 : ∑ x : X, ∑ v : V, P x v = 0 := by simp
      linarith [hP.2]
    rcases hV_ne with ⟨v0⟩
    have := hM v0
    have hnn : 0 ≤ ∑ x : X, |L x v0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  rintro t ⟨Z, fZ, K, _, hleak, rfl⟩
  let _ : Fintype Z := fZ
  have hdx_eq : ∀ z x, dx P K x z = ∑ v : V, L x v * dv P K v z := by
    intro z x
    dsimp only [dv, pv]
    have h1 : ∀ v : V, L x v * ((∑ x', P x' v * K x' z) - (∑ x', P x' v) * pz P K z) =
        ∑ x', L x v * P x' v * (K x' z - pz P K z) := by
      intro v
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x' _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hL x]
    simp [dx]
  dsimp only [utility]
  calc (∑ z : Z, ∑ x : X, |dx P K x z|) / 2
      ≤ (∑ z : Z, ∑ x : X, ∑ v : V, |L x v| * |dv P K v z|) / 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ =>
          Finset.sum_le_sum fun x _ => ?_) (by norm_num)
        rw [hdx_eq z x]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun v _ => by rw [abs_mul])
    _ = (∑ z : Z, ∑ v : V, (∑ x : X, |L x v|) * |dv P K v z|) / 2 := by
        congr 1; apply Finset.sum_congr rfl; intro z _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_mul]
    _ ≤ (∑ z : Z, ∑ v : V, M * |dv P K v z|) / 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ =>
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (hM v) (abs_nonneg _)) (by norm_num)
    _ = M * leakage P K := by
        dsimp only [leakage]
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ M * ε := mul_le_mul_of_nonneg_left hleak hM_nn

private lemma part5 :
    ∀ {X V : Type} [Fintype X] [Fintype V] (P : X → V → ℝ),
      Joint P → ∀ (ε η : ℝ), 0 ≤ ε → 0 ≤ η →
      (∀ x₁ x₂ : X, ∑ v, |P x₁ v * px P x₂ - P x₂ v * px P x₁| ≤
        2 * η * px P x₁ * px P x₂) →
      (∀ (Z : Type) [Fintype Z] (K : X → Z → ℝ), Channel K →
        leakage P K ≤ η * utility P K) ∧
      (0 < η → ∃ u ∈ allValues P ε, min (1 - ∑ x, (px P x) ^ 2) (ε / η) ≤ u) := by
  intro X V _ _ P hP ε η hε hη hdob
  have hsdpi : ∀ (Z : Type) [Fintype Z] (K : X → Z → ℝ), Channel K →
      leakage P K ≤ η * utility P K := by
    intro Z _ K _
    dsimp only [leakage, utility]
    have hstep : ∀ z : Z, ∑ v : V, |dv P K v z| ≤ η * ∑ x : X, |dx P K x z| := by
      intro z
      let s : ℝ := ∑ x : X, max (dx P K x z) 0
      have hs_eq : ∑ x : X, max (-dx P K x z) 0 = s := by
        have hsum := sum_dx hP K z
        have hpt : ∀ x : X, max (dx P K x z) 0 - max (-dx P K x z) 0 = dx P K x z := fun x => by
          rcases le_or_gt 0 (dx P K x z) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
        have hd : s - ∑ x : X, max (-dx P K x z) 0 = ∑ x : X, dx P K x z := by
          dsimp only [s]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => hpt x
        linarith
      have habs_eq : ∑ x : X, |dx P K x z| = 2 * s := by
        have hpt : ∀ x : X, |dx P K x z| = max (dx P K x z) 0 + max (-dx P K x z) 0 := fun x => by
          rcases le_or_gt 0 (dx P K x z) with h | h
          · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith)]; ring
        simp_rw [hpt]; rw [Finset.sum_add_distrib, hs_eq]; ring
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => le_max_right _ _
      by_cases hs0 : s = 0
      · have hdx0 : ∀ x : X, dx P K x z = 0 := by
          intro x
          have h1 : max (dx P K x z) 0 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right _ _).mp hs0 x (Finset.mem_univ x)
          have h2 : max (-dx P K x z) 0 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right _ _).mp (hs_eq.trans hs0) x (Finset.mem_univ x)
          have := le_max_left (dx P K x z) 0
          have := le_max_left (-dx P K x z) 0
          linarith
        have hdv0 : ∀ v : V, dv P K v z = 0 := fun v => by
          rw [dv_eq_sum_cond hP K v z]; simp [hdx0]
        simp [hdv0, hdx0]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        let q : X → V → ℝ := fun x v => if px P x = 0 then 0 else P x v / px P x
        have hdv_pair : ∀ v : V, s * dv P K v z =
            ∑ x₁ : X, ∑ x₂ : X, max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * (q x₁ v - q x₂ v) := by
          intro v
          have h1 : ∀ x₁ x₂ : X, max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * (q x₁ v - q x₂ v) =
              max (dx P K x₁ z) 0 * q x₁ v * max (-dx P K x₂ z) 0 -
              max (dx P K x₁ z) 0 * (max (-dx P K x₂ z) 0 * q x₂ v) := fun _ _ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_eq]
          have h2 : ∑ x₁ : X, max (dx P K x₁ z) 0 * q x₁ v * s =
              s * ∑ x₁ : X, max (dx P K x₁ z) 0 * q x₁ v := by
            rw [← Finset.sum_mul, mul_comm]
          have h3 : ∑ x₁ : X, max (dx P K x₁ z) 0 * ∑ x₂ : X, max (-dx P K x₂ z) 0 * q x₂ v =
              s * ∑ x₂ : X, max (-dx P K x₂ z) 0 * q x₂ v := by
            rw [← Finset.sum_mul]
          rw [h2, h3, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          rw [dv_eq_sum_cond hP K v z]
          apply Finset.sum_congr rfl; intro x _
          dsimp only [q]
          have hpt : max (dx P K x z) 0 - max (-dx P K x z) 0 = dx P K x z := by
            rcases le_or_gt 0 (dx P K x z) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
            · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
          symm
          calc max (dx P K x z) 0 * (if px P x = 0 then 0 else P x v / px P x) -
                max (-dx P K x z) 0 * (if px P x = 0 then 0 else P x v / px P x)
              = (max (dx P K x z) 0 - max (-dx P K x z) 0) *
                (if px P x = 0 then 0 else P x v / px P x) := by ring
            _ = (if px P x = 0 then 0 else P x v / px P x) * dx P K x z := by rw [hpt]; ring
        have hq_diff : ∀ x₁ x₂ : X,
            px P x₁ * px P x₂ * ∑ v : V, |q x₁ v - q x₂ v| ≤ 2 * η * px P x₁ * px P x₂ := by
          intro x₁ x₂
          by_cases h1 : px P x₁ = 0
          · simp [h1]
          · by_cases h2 : px P x₂ = 0
            · simp [h2]
            · rw [Finset.mul_sum]
              have hpt : ∀ v : V, px P x₁ * px P x₂ * |q x₁ v - q x₂ v| =
                  |P x₁ v * px P x₂ - P x₂ v * px P x₁| := by
                intro v; dsimp only [q]; simp only [h1, h2, ↓reduceIte]
                have hnn : 0 ≤ px P x₁ * px P x₂ := mul_nonneg (px_nonneg hP x₁) (px_nonneg hP x₂)
                rw [← abs_of_nonneg hnn, ← abs_mul]
                congr 1; field_simp
              simp_rw [hpt]; exact hdob x₁ x₂
        have hq_bound : ∀ x₁ x₂ : X,
            max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * ∑ v : V, |q x₁ v - q x₂ v| ≤
              max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * (2 * η) := by
          intro x₁ x₂
          by_cases h1 : px P x₁ = 0
          · have : dx P K x₁ z = 0 := by simp [dx, h1]
            simp [this]
          · by_cases h2 : px P x₂ = 0
            · have : dx P K x₂ z = 0 := by simp [dx, h2]
              simp [this]
            · have hpos : 0 < px P x₁ * px P x₂ :=
                mul_pos (lt_of_le_of_ne (px_nonneg hP x₁) (Ne.symm h1))
                        (lt_of_le_of_ne (px_nonneg hP x₂) (Ne.symm h2))
              have hle : ∑ v : V, |q x₁ v - q x₂ v| ≤ 2 * η := by
                have h := hq_diff x₁ x₂
                have : 2 * η * px P x₁ * px P x₂ = px P x₁ * px P x₂ * (2 * η) := by ring
                rw [this] at h
                exact le_of_mul_le_mul_left h hpos
              exact mul_le_mul_of_nonneg_left hle (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        have hmul_le : s * ∑ v : V, |dv P K v z| ≤ s * (η * (2 * s)) := by
          rw [Finset.mul_sum]
          calc ∑ v : V, s * |dv P K v z|
              = ∑ v : V, |s * dv P K v z| := Finset.sum_congr rfl fun v _ => by
                  rw [abs_mul, abs_of_pos hs_pos]
            _ ≤ ∑ v : V, ∑ x₁ : X, ∑ x₂ : X,
                  max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * |q x₁ v - q x₂ v| := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [hdv_pair v]
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x₁ _ => ?_)
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x₂ _ => ?_)
                rw [abs_mul, abs_of_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))]
            _ = ∑ x₁ : X, ∑ x₂ : X,
                  max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * ∑ v : V, |q x₁ v - q x₂ v| := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro x₁ _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro x₂ _
                rw [Finset.mul_sum]
            _ ≤ ∑ x₁ : X, ∑ x₂ : X,
                  max (dx P K x₁ z) 0 * max (-dx P K x₂ z) 0 * (2 * η) :=
                Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => hq_bound x₁ x₂
            _ = s * (η * (2 * s)) := by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hs_eq]
                dsimp only [s]; rw [← Finset.sum_mul]; ring
        rw [habs_eq]
        exact le_of_mul_le_mul_left hmul_le hs_pos
    calc (∑ z : Z, ∑ v : V, |dv P K v z|) / 2
        ≤ (∑ z : Z, η * ∑ x : X, |dx P K x z|) / 2 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hstep z) (by norm_num)
      _ = η * ((∑ z : Z, ∑ x : X, |dx P K x z|) / 2) := by rw [← Finset.mul_sum]; ring
  refine ⟨hsdpi, fun hη_pos => ?_⟩
  classical
  let U : ℝ := 1 - ∑ x, (px P x) ^ 2
  have hU_nn : 0 ≤ U := sub_nonneg.mpr (sum_sq_px_le_one hP)
  by_cases hU0 : U = 0
  · refine ⟨0, zero_mem_allValues hP hε, ?_⟩
    change min U (ε / η) ≤ 0
    rw [hU0]; exact min_le_left _ _
  · have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU0)
    let t : ℝ := min 1 (ε / (η * U))
    have ht0 : 0 ≤ t := le_min (by norm_num) (div_nonneg hε (mul_pos hη_pos hU_pos).le)
    have ht1 : t ≤ 1 := min_le_left _ _
    let K : X → Option X → ℝ := fun x o => match o with
      | none => 1 - t
      | some z => if x = z then t else 0
    have hK : Channel K := by
      refine ⟨fun x o => ?_, fun x => ?_⟩
      · cases o with
        | none => dsimp only [K]; linarith
        | some z => dsimp only [K]; split_ifs <;> linarith
      · rw [Fintype.sum_option]; dsimp only [K]; simp
    have hutil_eq : utility P K = t * U := by
      dsimp only [utility]
      rw [Fintype.sum_option]
      have hnone : ∑ x : X, |dx P K x none| = 0 := by
        have hpz0 : pz P K none = 1 - t := by
          dsimp only [pz, K]; rw [← Finset.sum_mul, sum_px hP, one_mul]
        simp [dx, K, hpz0]
      have hsome : ∀ z : X, ∑ x : X, |dx P K x (some z)| =
          t * ∑ x : X, |dx P (fun a b : X => if a = b then (1 : ℝ) else 0) x z| := by
        intro z
        have hpz1 : pz P K (some z) = t * px P z := by
          dsimp only [pz, K]; simp [mul_comm]
        have hpz2 : pz P (fun a b : X => if a = b then (1 : ℝ) else 0) z = px P z := by
          dsimp only [pz]; simp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        dsimp only [dx]; rw [hpz1, hpz2]
        have hfac : px P x * (K x (some z) - t * px P z) =
            t * (px P x * ((if x = z then (1 : ℝ) else 0) - px P z)) := by
          dsimp only [K]; split_ifs <;> ring
        rw [hfac, abs_mul, abs_of_nonneg ht0]
      rw [hnone, zero_add]
      simp_rw [hsome, ← Finset.mul_sum]
      have hid := utility_id hP
      dsimp only [utility] at hid
      change (t * ∑ z : X, ∑ x : X, |dx P (fun a b : X => if a = b then (1 : ℝ) else 0) x z|) / 2 = t * U
      calc (t * ∑ z : X, ∑ x : X, |dx P (fun a b : X => if a = b then (1 : ℝ) else 0) x z|) / 2
          = t * ((∑ z : X, ∑ x : X, |dx P (fun a b : X => if a = b then (1 : ℝ) else 0) x z|) / 2) := by ring
        _ = t * U := by rw [hid]
    have hleak_le : leakage P K ≤ ε := by
      calc leakage P K ≤ η * utility P K := hsdpi (Option X) K hK
        _ = η * (t * U) := by rw [hutil_eq]
        _ ≤ η * ((ε / (η * U)) * U) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hU_pos.le) hη_pos.le
        _ = ε := by field_simp
    refine ⟨t * U, ⟨Option X, inferInstance, K, hK, hleak_le, hutil_eq⟩, ?_⟩
    rw [show t * U = min U (ε / η) by
      change min 1 (ε / (η * U)) * U = min U (ε / η)
      rw [min_mul_of_nonneg _ _ hU_pos.le, one_mul]
      congr 1; field_simp]

private lemma feasible_imp_leakage {P : X → V → ℝ} {ε : ℝ} {K : X → Z → ℝ} {h : V → Z → ℝ}
    (hF : FeasibleLP P ε K h) : Channel K ∧ leakage P K ≤ ε := by
  refine ⟨hF.1, ?_⟩
  dsimp only [leakage]
  have hle : ∑ z : Z, ∑ v : V, |dv P K v z| ≤ ∑ z : Z, ∑ v : V, h v z :=
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun v _ => abs_le.mpr ⟨by linarith [(hF.2.1 v z).2], (hF.2.1 v z).1⟩
  linarith [hF.2.2]

private lemma leakage_imp_feasible {P : X → V → ℝ} {ε : ℝ} {K : X → Z → ℝ}
    (hK : Channel K) (hleak : leakage P K ≤ ε) :
    FeasibleLP P ε K (fun v z => |dv P K v z|) := by
  refine ⟨hK, fun v z => ⟨le_abs_self _, neg_le_abs _⟩, ?_⟩
  dsimp only [leakage] at hleak
  linarith

private lemma score_le_utility [DecidableEq X] (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Finset X) :
    score P K s ≤ utility P K := by
  dsimp only [score, utility]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ =>
    Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  split_ifs
  · simpa using le_abs_self (dx P K x z)
  · simpa using neg_le_abs (dx P K x z)

private lemma score_sign_eq_utility [DecidableEq X] (P : X → V → ℝ) (K : X → Z → ℝ) :
    score P K (fun z => Finset.univ.filter (fun x => 0 ≤ dx P K x z)) = utility P K := by
  dsimp only [score, utility]
  congr 1; apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro x _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma exists_max_values {P : X → V → ℝ} (hP : Joint P) {ε : ℝ} (hε : 0 ≤ ε)
    (Z : Type) [Fintype Z] [Nonempty Z] :
    ∃ K : X → Z → ℝ, Channel K ∧ leakage P K ≤ ε ∧
      ∀ K' : X → Z → ℝ, Channel K' → leakage P K' ≤ ε → utility P K' ≤ utility P K := by
  let S : Set (X → Z → ℝ) := {K | Channel K ∧ leakage P K ≤ ε}
  let box : Set (X → Z → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub : S ⊆ box := by
    intro K hK x _ z _
    refine ⟨hK.1.1 x z, ?_⟩
    calc K x z ≤ ∑ z' : Z, K x z' :=
          Finset.single_le_sum (fun z' _ => hK.1.1 x z') (Finset.mem_univ z)
      _ = 1 := hK.1.2 x
  have hcont_K : ∀ x z, Continuous (fun K : X → Z → ℝ => K x z) := fun x z =>
    (continuous_apply z).comp (continuous_apply x)
  have hcont_pz : ∀ z : Z, Continuous (fun K : X → Z → ℝ => pz P K z) := fun z =>
    continuous_finsetSum _ fun x _ => continuous_const.mul (hcont_K x z)
  have hcont_dx : ∀ x z, Continuous (fun K : X → Z → ℝ => dx P K x z) := fun x z =>
    continuous_const.mul ((hcont_K x z).sub (hcont_pz z))
  have hcont_dv : ∀ v z, Continuous (fun K : X → Z → ℝ => dv P K v z) := fun v z =>
    (continuous_finsetSum _ fun x _ => continuous_const.mul (hcont_K x z)).sub
      (continuous_const.mul (hcont_pz z))
  have hcont_util : Continuous (fun K : X → Z → ℝ => utility P K) :=
    (continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun x _ => (hcont_dx x z).abs).div_const 2
  have hcont_leak : Continuous (fun K : X → Z → ℝ => leakage P K) :=
    (continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun v _ => (hcont_dv v z).abs).div_const 2
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {K : X → Z → ℝ | ∀ x z, 0 ≤ K x z} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun z =>
        isClosed_le continuous_const (hcont_K x z)
    have h2 : IsClosed {K : X → Z → ℝ | ∀ x, ∑ z : Z, K x z = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x =>
        isClosed_eq (continuous_finsetSum _ fun z _ => hcont_K x z) continuous_const
    have h3 : IsClosed {K : X → Z → ℝ | leakage P K ≤ ε} :=
      isClosed_le hcont_leak continuous_const
    exact (h1.inter h2).inter h3
  have hS_comp : IsCompact S := hbox_comp.of_isClosed_subset hS_closed hS_sub
  classical
  obtain ⟨z0⟩ := ‹Nonempty Z›
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ z => if z = z0 then 1 else 0, ?_, ?_⟩
    · exact ⟨fun _ z => by dsimp only; split_ifs <;> norm_num, fun _ => by simp⟩
    · rw [leakage_const hP z0]; exact hε
  obtain ⟨K, hK_mem, hK_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_util.continuousOn
  exact ⟨K, hK_mem.1, hK_mem.2, fun K' hK' hl' => hK_max ⟨hK', hl'⟩⟩

private lemma merge_to_finset [DecidableEq X] {P : X → V → ℝ}
    (K : X → Z → ℝ) (hK : Channel K) :
    ∃ K' : X → Finset X → ℝ, Channel K' ∧ leakage P K' ≤ leakage P K ∧
      score P K' id = utility P K := by
  classical
  let s : Z → Finset X := fun z => Finset.univ.filter (fun x => 0 ≤ dx P K x z)
  let K' : X → Finset X → ℝ := fun x A => ∑ z ∈ Finset.univ.filter (fun z => s z = A), K x z
  have hK' : Channel K' := by
    refine ⟨fun x A => Finset.sum_nonneg fun z _ => hK.1 x z, fun x => ?_⟩
    dsimp only [K']
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact hK.2 x
  have hpz' : ∀ A : Finset X, pz P K' A = ∑ z ∈ Finset.univ.filter (fun z => s z = A), pz P K z := by
    intro A; dsimp only [pz, K']
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hdx' : ∀ x A, dx P K' x A = ∑ z ∈ Finset.univ.filter (fun z => s z = A), dx P K x z := by
    intro x A; dsimp only [dx, K']; rw [hpz' A, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hdv' : ∀ v A, dv P K' v A = ∑ z ∈ Finset.univ.filter (fun z => s z = A), dv P K v z := by
    intro v A; dsimp only [dv, K']; rw [hpz' A]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine ⟨K', hK', ?_, ?_⟩
  · dsimp only [leakage]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc ∑ A : Finset X, ∑ v : V, |dv P K' v A|
        ≤ ∑ A : Finset X, ∑ v : V, ∑ z ∈ Finset.univ.filter (fun z => s z = A), |dv P K v z| :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun v _ => by
            rw [hdv' v A]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ A : Finset X, ∑ z ∈ Finset.univ.filter (fun z => s z = A), ∑ v : V, |dv P K v z| :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z : Z, ∑ v : V, |dv P K v z| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  · dsimp only [score, id]
    have hscore : ∑ A : Finset X, ∑ x : X, (if x ∈ A then (1 : ℝ) else -1) * dx P K' x A =
        ∑ z : Z, ∑ x : X, (if x ∈ s z then (1 : ℝ) else -1) * dx P K x z := by
      calc ∑ A : Finset X, ∑ x : X, (if x ∈ A then (1 : ℝ) else -1) * dx P K' x A
          = ∑ A : Finset X, ∑ x : X, ∑ z ∈ Finset.univ.filter (fun z => s z = A),
              (if x ∈ A then (1 : ℝ) else -1) * dx P K x z :=
            Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun x _ => by
              rw [hdx' x A, Finset.mul_sum]
        _ = ∑ A : Finset X, ∑ z ∈ Finset.univ.filter (fun z => s z = A), ∑ x : X,
              (if x ∈ s z then (1 : ℝ) else -1) * dx P K x z := by
            apply Finset.sum_congr rfl; intro A _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z hz
            have hsz : s z = A := (Finset.mem_filter.mp hz).2
            simp [hsz]
        _ = ∑ z : Z, ∑ x : X, (if x ∈ s z then (1 : ℝ) else -1) * dx P K x z :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hscore]
    exact score_sign_eq_utility P K

private lemma part6 :
    ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] (P : X → V → ℝ),
      Joint P → ∀ ε : ℝ, 0 < ε →
      (∀ (Z : Type) [Fintype Z] [Nonempty Z], ∃ m : ℝ,
        IsGreatest (values P ε Z) m ∧ IsGreatest (⋃ s : Z → Finset X, lpValues P ε s) m) ∧
      (∃ m : ℝ, IsGreatest (allValues P ε) m ∧ IsGreatest (lpValues P ε (id : Finset X → Finset X)) m) := by
  intro X V _ _ _ P hP ε hε
  have hε0 : 0 ≤ ε := hε.le
  constructor
  · intro Z _ _
    obtain ⟨K, hK, hleak, hmax⟩ := exists_max_values hP hε0 Z
    refine ⟨utility P K, ⟨⟨K, hK, hleak, rfl⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨K', hK', hleak', rfl⟩
      exact hmax K' hK' hleak'
    · classical
      refine Set.mem_iUnion.mpr ⟨fun z => Finset.univ.filter (fun x => 0 ≤ dx P K x z),
        K, fun v z => |dv P K v z|, leakage_imp_feasible hK hleak, score_sign_eq_utility P K⟩
    · rintro _ hu
      rcases Set.mem_iUnion.mp hu with ⟨s, K', h', hF, rfl⟩
      rcases feasible_imp_leakage hF with ⟨hK', hleak'⟩
      exact le_trans (score_le_utility P K' s) (hmax K' hK' hleak')
  · obtain ⟨K, hK, hleak, hmax⟩ := exists_max_values hP hε0 (Finset X)
    refine ⟨utility P K, ⟨⟨Finset X, inferInstance, K, hK, hleak, rfl⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨Z, fZ, K', hK', hleak', rfl⟩
      let _ : Fintype Z := fZ
      obtain ⟨K'', hK'', hlk'', hsc''⟩ := merge_to_finset (P := P) K' hK'
      calc utility P K' = score P K'' id := hsc''.symm
        _ ≤ utility P K'' := score_le_utility P K'' id
        _ ≤ utility P K := hmax K'' hK'' (le_trans hlk'' hleak')
    · obtain ⟨K'', hK'', hlk'', hsc''⟩ := merge_to_finset (P := P) K hK
      exact ⟨K'', fun v A => |dv P K'' v A|, leakage_imp_feasible hK'' (le_trans hlk'' hleak), hsc''⟩
    · rintro _ ⟨K', h', hF, rfl⟩
      rcases feasible_imp_leakage hF with ⟨hK', hleak'⟩
      exact le_trans (score_le_utility P K' id) (hmax K' hK' hleak')

end Helpers

end OMA.S_mo_154572_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_154572_c2.main :=
  ⟨fun {_ _} _ _ P hP ε hε => OMA.S_mo_154572_c2_proof.part1 P hP ε hε,
   fun {_ _} _ _ P hP => OMA.S_mo_154572_c2_proof.part2 P hP,
   fun P hP ε hε => OMA.S_mo_154572_c2_proof.part3 P hP ε hε,
   fun {_ _} _ _ _ P hP ε hε L M hL hM => OMA.S_mo_154572_c2_proof.part4 P hP ε hε L M hL hM,
   fun {_ _} _ _ P hP ε η hε hη hdob => OMA.S_mo_154572_c2_proof.part5 P hP ε η hε hη hdob,
   fun {_ _} _ _ _ P hP ε hε => OMA.S_mo_154572_c2_proof.part6 P hP ε hε⟩
