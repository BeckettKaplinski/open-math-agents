import OMAStatements.S_mo_55789_c2

open OMA.S_mo_55789_c2

namespace OMA.P_mo_55789_c2

lemma zmod5_example :
    ∀ h g : ZMod 5 → ZMod 5 → ℚ,
      (∀ y x : ZMod 5, x ∈ ({3, 4} : Finset (ZMod 5)) → h x y = if x = y then 1 else 0) →
      (∀ y x : ZMod 5, x ∉ ({3, 4} : Finset (ZMod 5)) →
        h x y = (h (x + 1) y + h (x - 1) y) / 2) →
      (∀ y x : ZMod 5, x ∈ ({0, 1} : Finset (ZMod 5)) → g x y = if x = y then 1 else 0) →
      (∀ y x : ZMod 5, x ∉ ({0, 1} : Finset (ZMod 5)) →
        g x y = (g (x + 1) y + g (x - 1) y) / 2) →
      ∀ μ₁ μ₂ : ZMod 5 → ℚ,
        μ₁ 0 = 2 / 3 → μ₁ 1 = 1 / 3 → μ₂ 4 = 2 / 3 → μ₂ 3 = 1 / 3 →
        (∀ y ∈ ({3, 4} : Finset (ZMod 5)), ∑ x ∈ ({0, 1} : Finset (ZMod 5)), μ₁ x * h x y = μ₂ y) ∧
        (∀ y ∈ ({0, 1} : Finset (ZMod 5)), ∑ x ∈ ({3, 4} : Finset (ZMod 5)), μ₂ x * g x y = μ₁ y) := by
  intro h g hh1 hh2 hg1 hg2 μ₁ μ₂ h0 h1 h4 h3
  constructor
  · intro y hy
    rw [Finset.sum_pair (by decide), h0, h1]
    have e0 := hh2 y 0 (by decide)
    have e1 := hh2 y 1 (by decide)
    have e2 := hh2 y 2 (by decide)
    have e3 := hh1 y 3 (by decide)
    have e4 := hh1 y 4 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [show (0 : ZMod 5) - 1 = 4 by decide] at e0
      rw [show (1 : ZMod 5) - 1 = 0 by decide, show (1 : ZMod 5) + 1 = 2 by decide] at e1
      rw [show (2 : ZMod 5) - 1 = 1 by decide, show (2 : ZMod 5) + 1 = 3 by decide] at e2
      rw [show (3 : ZMod 5) = 3 by rfl] at e3
      simp only [show (4 : ZMod 5) ≠ 3 by decide, ↓reduceIte] at e4
      simp only [↓reduceIte] at e3
      rw [show (0 : ZMod 5) + 1 = 1 by decide] at e0
      rw [h3]; linarith
    · rw [show (0 : ZMod 5) - 1 = 4 by decide, show (0 : ZMod 5) + 1 = 1 by decide] at e0
      rw [show (1 : ZMod 5) - 1 = 0 by decide, show (1 : ZMod 5) + 1 = 2 by decide] at e1
      rw [show (2 : ZMod 5) - 1 = 1 by decide, show (2 : ZMod 5) + 1 = 3 by decide] at e2
      simp only [show (3 : ZMod 5) ≠ 4 by decide, ↓reduceIte] at e3
      simp only [↓reduceIte] at e4
      rw [h4]; linarith
  · intro y hy
    rw [Finset.sum_pair (by decide), h3, h4]
    have e0 := hg1 y 0 (by decide)
    have e1 := hg1 y 1 (by decide)
    have e2 := hg2 y 2 (by decide)
    have e3 := hg2 y 3 (by decide)
    have e4 := hg2 y 4 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp only [↓reduceIte] at e0
      simp only [show (1 : ZMod 5) ≠ 0 by decide, ↓reduceIte] at e1
      rw [show (2 : ZMod 5) - 1 = 1 by decide, show (2 : ZMod 5) + 1 = 3 by decide] at e2
      rw [show (3 : ZMod 5) - 1 = 2 by decide, show (3 : ZMod 5) + 1 = 4 by decide] at e3
      rw [show (4 : ZMod 5) - 1 = 3 by decide, show (4 : ZMod 5) + 1 = 0 by decide] at e4
      rw [h0]; linarith
    · simp only [show (0 : ZMod 5) ≠ 1 by decide, ↓reduceIte] at e0
      simp only [↓reduceIte] at e1
      rw [show (2 : ZMod 5) - 1 = 1 by decide, show (2 : ZMod 5) + 1 = 3 by decide] at e2
      rw [show (3 : ZMod 5) - 1 = 2 by decide, show (3 : ZMod 5) + 1 = 4 by decide] at e3
      rw [show (4 : ZMod 5) - 1 = 3 by decide, show (4 : ZMod 5) + 1 = 0 by decide] at e4
      rw [h1]; linarith

lemma pow_nonneg_mat {W : Type} [Fintype W] [DecidableEq W] {Q : W → W → ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) (k : ℕ) (a b : W) :
    0 ≤ ((Matrix.of Q) ^ k) a b := by
  induction k generalizing a b with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (ih a w) (hQ w b)

lemma pow_pos_mul {W : Type} [Fintype W] [DecidableEq W] {Q : W → W → ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) {j k : ℕ} {a b c : W}
    (hj : 0 < ((Matrix.of Q) ^ j) a b) (hk : 0 < ((Matrix.of Q) ^ k) b c) :
    0 < ((Matrix.of Q) ^ (j + k)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hj hk)
    (Finset.single_le_sum (fun z _ => mul_nonneg (pow_nonneg_mat hQ j a z)
      (pow_nonneg_mat hQ k z c)) (Finset.mem_univ b))

lemma pow_pos_step {W : Type} [Fintype W] [DecidableEq W] {Q : W → W → ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) {k : ℕ} {a b c : W}
    (hk : 0 < ((Matrix.of Q) ^ k) a b) (hstep : 0 < Q b c) :
    0 < ((Matrix.of Q) ^ (k + 1)) a c :=
  pow_pos_mul hQ hk (by simpa [pow_one] using hstep)

lemma exists_pos_step_of_pow_pos {W : Type} [Fintype W] [DecidableEq W] {Q : W → W → ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) {k : ℕ} {a b : W}
    (hk : 0 < ((Matrix.of Q) ^ (k + 1)) a b) :
    ∃ z : W, 0 < ((Matrix.of Q) ^ k) a z ∧ 0 < Q z b := by
  rw [pow_succ, Matrix.mul_apply] at hk
  have hex : ∃ z : W, 0 < ((Matrix.of Q) ^ k) a z * Q z b := by
    by_contra hall; push Not at hall
    have hle : ∑ z : W, ((Matrix.of Q) ^ k) a z * Matrix.of Q z b ≤ 0 :=
      Finset.sum_nonpos fun z _ => hall z
    linarith
  rcases hex with ⟨z, hz⟩
  refine ⟨z, ?_, ?_⟩
  · by_contra hc; push Not at hc
    linarith [mul_nonpos_of_nonpos_of_nonneg hc (hQ z b)]
  · by_contra hc; push Not at hc
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg_mat hQ k a z) hc]

lemma stochastic_pow {W : Type} [Fintype W] [DecidableEq W] {Q : W → W → ℝ}
    (hS : IsStochastic Q) (k : ℕ) :
    IsStochastic (fun a b => ((Matrix.of Q) ^ k) a b) := by
  refine ⟨pow_nonneg_mat hS.1 k, ?_⟩
  induction k with
  | zero => intro x; simp [Matrix.one_apply]
  | succ k ih =>
    intro x
    dsimp only; rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ z : W, ∑ y : W, ((Matrix.of Q) ^ k) x z * Matrix.of Q z y
        = ∑ z : W, ((Matrix.of Q) ^ k) x z * ∑ y : W, Q z y :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ z : W, ((Matrix.of Q) ^ k) x z := by
          exact Finset.sum_congr rfl fun z _ => by rw [hS.2 z, mul_one]
      _ = 1 := ih x

-- Maximum principle for homogeneous discrete Dirichlet problem
lemma harmonic_zero_of_hit {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} {d : V → ℝ}
    (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty)
    (hbd : ∀ x ∈ T, d x = 0)
    (hharm : ∀ x : V, x ∉ T → d x = ∑ z : V, P x z * d z) :
    ∀ x : V, d x = 0 := by
  have hle_zero : ∀ f : V → ℝ,
      (∀ x ∈ T, f x = 0) →
      (∀ x : V, x ∉ T → f x = ∑ z : V, P x z * f z) →
      ∀ x : V, f x ≤ 0 := by
    intro f hfb hfh
    have hV : (Finset.univ : Finset V).Nonempty := ⟨hT.choose, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ f hV with ⟨x₀, _, hx₀_max⟩
    set M := f x₀
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨x₁, hx₁_pos⟩
    have hM_pos : 0 < M := lt_of_lt_of_le hx₁_pos (hx₀_max x₁ (Finset.mem_univ _))
    have hprop : ∀ k : ℕ, ∀ a b : V, f a = M → 0 < ((Matrix.of P) ^ k) a b → f b = M := by
      intro k
      induction k with
      | zero =>
        intro a b ha hk
        simp only [pow_zero, Matrix.one_apply] at hk
        by_cases hab : a = b
        · exact hab ▸ ha
        · simp [hab] at hk
      | succ k ih =>
        intro a b ha hk
        rcases exists_pos_step_of_pow_pos hS.1 hk with ⟨z, h1, h2⟩
        have hfz : f z = M := ih a z ha h1
        have hz_notT : z ∉ T := fun hzT => by linarith [hfb z hzT]
        have hsum_eq : ∑ w : V, P z w * (M - f w) = 0 := by
          have h1s : ∑ w : V, P z w * M = M := by rw [← Finset.sum_mul, hS.2 z, one_mul]
          have h2s : ∑ w : V, P z w * f w = M := by rw [← hfh z hz_notT, hfz]
          rw [show (fun w => P z w * (M - f w)) = (fun w => P z w * M - P z w * f w) by
            funext w; ring, Finset.sum_sub_distrib, h1s, h2s, sub_self]
        have hterm0 : P z b * (M - f b) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
            mul_nonneg (hS.1 z w) (sub_nonneg.mpr (hx₀_max w (Finset.mem_univ _)))).mp
            hsum_eq b (Finset.mem_univ b)
        rcases mul_eq_zero.mp hterm0 with hP0 | hsub0
        · linarith
        · linarith
    rcases hT with ⟨y₀, hy₀⟩
    rcases hI x₀ y₀ with ⟨k, hk⟩
    linarith [hprop k x₀ y₀ rfl hk, hfb y₀ hy₀]
  intro x
  have h1 := hle_zero d hbd hharm x
  have h2 := hle_zero (fun v => -d v) (fun v hv => by simp [hbd v hv])
    (fun v hv => by simp_rw [mul_neg, Finset.sum_neg_distrib]; exact congr_arg Neg.neg (hharm v hv)) x
  linarith

-- Sub-stochastic matrix with rows in T zeroed out
def restrictMat {V : Type} [DecidableEq V] (P : V → V → ℝ) (T : Finset V) (x y : V) : ℝ :=
  if x ∈ T then 0 else P x y

lemma restrictMat_nonneg {V : Type} [DecidableEq V] {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (T : Finset V) (x y : V) : 0 ≤ restrictMat P T x y := by
  dsimp [restrictMat]; split_ifs; exact le_rfl; exact hP x y

lemma restrictMat_row_sum_le_one {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (x : V) :
    ∑ y : V, restrictMat P T x y ≤ 1 := by
  calc ∑ y : V, restrictMat P T x y
      ≤ ∑ y : V, P x y := Finset.sum_le_sum fun y _ => by
          dsimp [restrictMat]; split_ifs; exact hS.1 x y; exact le_rfl
    _ = 1 := hS.2 x

lemma restrictMat_pow_row_sum_mono {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (k : ℕ) (x : V) :
    ∑ y : V, ((Matrix.of (restrictMat P T)) ^ (k + 1)) x y ≤
      ∑ y : V, ((Matrix.of (restrictMat P T)) ^ k) x y := by
  rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
  calc ∑ z : V, ∑ y : V, ((Matrix.of (restrictMat P T)) ^ k) x z * Matrix.of (restrictMat P T) z y
      = ∑ z : V, ((Matrix.of (restrictMat P T)) ^ k) x z * ∑ y : V, restrictMat P T z y :=
        Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ z : V, ((Matrix.of (restrictMat P T)) ^ k) x z * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (restrictMat_row_sum_le_one hS z)
          (pow_nonneg_mat (restrictMat_nonneg hS.1 T) k x z)
    _ = ∑ z : V, ((Matrix.of (restrictMat P T)) ^ k) x z := by simp

lemma restrictMat_pow_row_sum_le_one {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (k : ℕ) (x : V) :
    ∑ y : V, ((Matrix.of (restrictMat P T)) ^ k) x y ≤ 1 := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih => exact le_trans (restrictMat_pow_row_sum_mono hS k x) ih

lemma restrictMat_pow_row_sum_lt_one {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty) :
    ∃ K : ℕ, ∃ r : ℝ, 1 ≤ K ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ x : V, ∑ y : V, ((Matrix.of (restrictMat P T)) ^ K) x y ≤ r := by
  let A := Matrix.of (restrictMat P T)
  have hmono_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x : V,
      ∑ y : V, (A ^ k₂) x y ≤ ∑ y : V, (A ^ k₁) x y := by
    intro k₁ k₂ hle x
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (restrictMat_pow_row_sum_mono hS _ x) ih
  have hdrop : ∀ x : V, ∃ k : ℕ, ∑ y : V, (A ^ k) x y < 1 := by
    intro x
    rcases hT with ⟨t₀, ht₀⟩
    rcases hI x t₀ with ⟨k₀, hk₀⟩
    let P_hit : ℕ → Prop := fun m => ∃ t ∈ T, 0 < ((Matrix.of P) ^ m) x t
    have hex_hit : ∃ m, P_hit m := ⟨k₀, t₀, ht₀, hk₀⟩
    let m := Nat.find hex_hit
    have hm_spec : ∃ t ∈ T, 0 < ((Matrix.of P) ^ m) x t := Nat.find_spec hex_hit
    have hm_min : ∀ j < m, ∀ t ∈ T, ((Matrix.of P) ^ j) x t = 0 := by
      intro j hj t ht
      by_contra hne
      exact Nat.find_min hex_hit hj
        ⟨t, ht, lt_of_le_of_ne (pow_nonneg_mat hS.1 j x t) (Ne.symm hne)⟩
    have hmatch : ∀ j ≤ m, ∀ u : V, (A ^ j) x u = ((Matrix.of P) ^ j) x u := by
      intro j
      induction j with
      | zero => intro _ u; simp
      | succ j ih =>
        intro hj u
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ih (by omega) z]
        by_cases hzT : z ∈ T
        · simp [hm_min j (by omega) z hzT]
        · simp [A, restrictMat, hzT]
    rcases hm_spec with ⟨t, ht, hpos_m⟩
    have hpos_A : 0 < (A ^ m) x t := by rwa [hmatch m le_rfl t]
    have hstrict : ∑ y : V, (A ^ (m + 1)) x y < ∑ y : V, (A ^ m) x y := by
      rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
      rw [show (∑ z : V, ∑ y : V, (A ^ m) x z * A z y) =
          ∑ z : V, (A ^ m) x z * ∑ y : V, restrictMat P T z y from
        Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm]
      calc ∑ z : V, (A ^ m) x z * ∑ y : V, restrictMat P T z y
          < ∑ z : V, (A ^ m) x z * 1 := by
            refine Finset.sum_lt_sum ?_ ⟨t, Finset.mem_univ t, ?_⟩
            · intro z _
              exact mul_le_mul_of_nonneg_left (restrictMat_row_sum_le_one hS z)
                (pow_nonneg_mat (restrictMat_nonneg hS.1 T) m x z)
            · have hzero : ∑ y : V, restrictMat P T t y = 0 := by simp [restrictMat, ht]
              rw [hzero, mul_zero, mul_one]; exact hpos_A
        _ = ∑ z : V, (A ^ m) x z := by simp
    exact ⟨m + 1, lt_of_lt_of_le hstrict (restrictMat_pow_row_sum_le_one hS m x)⟩
  let K : ℕ := max 1 (Finset.univ.sup fun x : V => (hdrop x).choose)
  have hlt : ∀ x : V, ∑ y : V, (A ^ K) x y < 1 := fun x =>
    lt_of_le_of_lt (hmono_le (le_trans (Finset.le_sup
      (f := fun x : V => (hdrop x).choose) (Finset.mem_univ x)) (le_max_right _ _)) x)
      (hdrop x).choose_spec
  have hV : (Finset.univ : Finset V).Nonempty := ⟨hT.choose, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun x : V => ∑ y : V, (A ^ K) x y) hV with
    ⟨x₀, _, hx₀⟩
  exact ⟨K, ∑ y : V, (A ^ K) x₀ y, le_max_left _ _,
    Finset.sum_nonneg fun y _ => pow_nonneg_mat (restrictMat_nonneg hS.1 T) K x₀ y,
    hlt x₀, fun x => hx₀ x (Finset.mem_univ x)⟩

lemma restrictMat_pow_mul_bound {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) {K : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hK : ∀ x : V, ∑ y : V, ((Matrix.of (restrictMat P T)) ^ K) x y ≤ r)
    (q : ℕ) (x : V) :
    ∑ y : V, ((Matrix.of (restrictMat P T)) ^ (q * K)) x y ≤ r ^ q := by
  let A := Matrix.of (restrictMat P T)
  induction q generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ q ih =>
    rw [Nat.succ_mul, add_comm, pow_add]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ z : V, ∑ y : V, (A ^ K) x z * (A ^ (q * K)) z y
        = ∑ z : V, (A ^ K) x z * ∑ y : V, (A ^ (q * K)) z y :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z : V, (A ^ K) x z * r ^ q :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z)
            (pow_nonneg_mat (restrictMat_nonneg hS.1 T) K x z)
      _ = (∑ z : V, (A ^ K) x z) * r ^ q := (Finset.sum_mul _ _ _).symm
      _ ≤ r * r ^ q := mul_le_mul_of_nonneg_right (hK x) (pow_nonneg hr0 q)
      _ = r ^ (q + 1) := by rw [pow_succ']

-- Green function G_T x y = sum_{k=0}^inf (A_T^k) x y
noncomputable def green {V : Type} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (T : Finset V) (x y : V) : ℝ :=
  ∑' k : ℕ, ((Matrix.of (restrictMat P T)) ^ k) x y

lemma green_summable {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty)
    (x y : V) :
    Summable (fun k : ℕ => ((Matrix.of (restrictMat P T)) ^ k) x y) := by
  let A := Matrix.of (restrictMat P T)
  rcases restrictMat_pow_row_sum_lt_one hS hI hT with ⟨K, r, hK1, hr0, hr1, hK⟩
  have hrow_le : ∀ k : ℕ, ∑ z : V, (A ^ k) x z ≤ r ^ (k / K) := by
    intro k
    have hsplit : k = (k / K) * K + k % K := by
      have := Nat.div_add_mod k K; linarith
    have hmono : ∀ j : ℕ, ∑ z : V, (A ^ ((k / K) * K + j)) x z ≤
        ∑ z : V, (A ^ ((k / K) * K)) x z := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact le_trans (restrictMat_pow_row_sum_mono hS _ x) ih
    have hm := hmono (k % K)
    rw [← hsplit] at hm
    exact le_trans hm (restrictMat_pow_mul_bound hS hr0 hK (k / K) x)
  have hterm : ∀ k : ℕ, (A ^ k) x y ≤ r ^ (k / K) := fun k =>
    le_trans (Finset.single_le_sum (fun z _ => pow_nonneg_mat (restrictMat_nonneg hS.1 T) k x z)
      (Finset.mem_univ y)) (hrow_le k)
  let s : ℝ := r ^ ((K : ℝ)⁻¹)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hr0 _
  have hs1 : s < 1 := Real.rpow_lt_one hr0 hr1 (by positivity)
  by_cases hr_zero : r = 0
  · refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk => ?_
    have hk_ge : K ≤ k := by rw [Finset.mem_range] at hk; omega
    have h1 : 1 ≤ k / K := Nat.div_pos hk_ge (by omega)
    have hle : (A ^ k) x y ≤ 0 := by
      have := hterm k; rwa [hr_zero, zero_pow (by omega)] at this
    exact le_antisymm hle (pow_nonneg_mat (restrictMat_nonneg hS.1 T) k x y)
  · refine Summable.of_nonneg_of_le (fun k => pow_nonneg_mat (restrictMat_nonneg hS.1 T) k x y) ?_
      ((summable_geometric_of_lt_one hs0 hs1).mul_left r⁻¹)
    intro k
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have hdiv_le : ((k : ℝ) / K) - 1 ≤ ((k / K : ℕ) : ℝ) := by
      have h1 : k < (k / K + 1) * K := by
        have := Nat.div_add_mod k K; have := Nat.mod_lt k (by omega : 0 < K); nlinarith
      have h2 : (k : ℝ) ≤ (((k / K : ℕ) : ℝ) + 1) * K := by exact_mod_cast h1.le
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
      linarith [(div_le_iff₀ hKpos).mpr h2]
    calc (A ^ k) x y ≤ r ^ (k / K) := hterm k
      _ = r ^ ((k / K : ℕ) : ℝ) := (Real.rpow_natCast r _).symm
      _ ≤ r ^ ((k : ℝ) / K - 1) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le hdiv_le
      _ = r ^ (-1 : ℝ) * r ^ ((k : ℝ) / K) := by rw [← Real.rpow_add hr_pos]; congr 1; ring
      _ = r⁻¹ * s ^ k := by
          rw [Real.rpow_neg_one]; congr 1
          dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]; congr 1; ring

lemma green_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hP : ∀ x y, 0 ≤ P x y) (x y : V) :
    0 ≤ green P T x y :=
  tsum_nonneg fun k => pow_nonneg_mat (restrictMat_nonneg hP T) k x y

lemma green_eq_left {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty)
    (x y : V) :
    green P T x y = (if x = y then 1 else 0) + ∑ z : V, restrictMat P T x z * green P T z y := by
  have hsum := green_summable hS hI hT x y
  rw [green, hsum.tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  simp_rw [pow_succ', Matrix.mul_apply, Matrix.of_apply]
  rw [Summable.tsum_finsetSum fun z _ => (green_summable hS hI hT z y).mul_left _]
  exact Finset.sum_congr rfl fun z _ => tsum_mul_left

lemma green_eq_right {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty)
    (x y : V) :
    green P T x y = (if x = y then 1 else 0) + ∑ u : V, green P T x u * restrictMat P T u y := by
  have hsum := green_summable hS hI hT x y
  rw [green, hsum.tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  simp_rw [pow_succ, Matrix.mul_apply, Matrix.of_apply]
  rw [Summable.tsum_finsetSum fun u _ => (green_summable hS hI hT x u).mul_right _]
  exact Finset.sum_congr rfl fun u _ => tsum_mul_right

-- Restrict hitting matrix to y in T (0 for y not in T), matching IsHitting everywhere
noncomputable def hitMat {V : Type} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (T : Finset V) (x y : V) : ℝ :=
  if y ∈ T then green P T x y else 0

lemma hitMat_isHitting {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty) :
    IsHitting P T (hitMat P T) := by
  refine ⟨?_, ?_⟩
  · intro x hx y
    dsimp [hitMat]
    by_cases hy : y ∈ T
    · rw [if_pos hy, green_eq_left hS hI hT x y]; simp [restrictMat, hx]
    · rw [if_neg hy]
      have hne : x ≠ y := fun h => hy (h ▸ hx)
      rw [if_neg hne]
  · intro x hx y
    dsimp [hitMat]
    split_ifs with hy
    · have hne : x ≠ y := fun h => hx (h ▸ hy)
      rw [green_eq_left hS hI hT x y]
      simp [hne, restrictMat, hx]
    · simp

lemma hitting_unique_and_stoch {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {T : Finset V} (hS : IsStochastic P) (hI : IsIrreducible P) (hT : T.Nonempty) :
    ∃! h : V → V → ℝ, IsHitting P T h ∧
      (∀ x y : V, 0 ≤ h x y) ∧ (∀ x : V, ∑ y ∈ T, h x y = 1) := by
  have hhit := hitMat_isHitting hS hI hT
  have hnn : ∀ x y : V, 0 ≤ hitMat P T x y := fun x y => by
    dsimp [hitMat]; split_ifs; exact green_nonneg hS.1 x y; exact le_rfl
  have hrow : ∀ x : V, ∑ y ∈ T, hitMat P T x y = 1 := by
    intro x
    have hzero := harmonic_zero_of_hit hS hI hT (d := fun v => 1 - ∑ y ∈ T, hitMat P T v y)
      (fun v hv => by
        have : ∑ y ∈ T, hitMat P T v y = ∑ y ∈ T, (if v = y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y _ => hhit.1 v hv y
        simp [this, hv])
      (fun v hv => by
        have hs : ∑ y ∈ T, hitMat P T v y = ∑ z : V, P v z * ∑ y ∈ T, hitMat P T z y := by
          calc ∑ y ∈ T, hitMat P T v y
              = ∑ y ∈ T, ∑ z : V, P v z * hitMat P T z y :=
                Finset.sum_congr rfl fun y _ => hhit.2 v hv y
            _ = ∑ z : V, ∑ y ∈ T, P v z * hitMat P T z y := Finset.sum_comm
            _ = ∑ z : V, P v z * ∑ y ∈ T, hitMat P T z y :=
                Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        calc 1 - ∑ y ∈ T, hitMat P T v y
            = (∑ z : V, P v z * 1) - (∑ z : V, P v z * ∑ y ∈ T, hitMat P T z y) := by
              rw [show ∑ z : V, P v z * 1 = 1 by simp [hS.2 v], hs]
          _ = ∑ z : V, P v z * (1 - ∑ y ∈ T, hitMat P T z y) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun z _ => by ring) x
    linarith
  refine ⟨hitMat P T, ⟨hhit, hnn, hrow⟩, ?_⟩
  rintro h' ⟨hh', _, _⟩
  funext x y
  have hzero := harmonic_zero_of_hit hS hI hT (d := fun v => h' v y - hitMat P T v y)
    (fun v hv => by rw [hh'.1 v hv y, hhit.1 v hv y, sub_self])
    (fun v hv => by
      rw [hh'.2 v hv y, hhit.2 v hv y, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring) x
  linarith

-- Lifted chain properties
lemma liftedP_stochastic {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (X₁ X₂ : Finset V) (hS : IsStochastic P) :
    IsStochastic (liftedP P X₁ X₂) := by
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · dsimp [liftedP]; split_ifs; exact hS.1 p.1 q.1; exact le_rfl
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ z : V, ∑ b : Bool, liftedP P X₁ X₂ p (z, b) = P p.1 z := by
      intro z
      simp [liftedP]
    simp_rw [hinner]
    exact hS.2 p.1

-- Existence of stationary distribution on any finite nonempty state space via Cesaro averages
lemma exists_stationary {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {Q : W → W → ℝ} (hS : IsStochastic Q) :
    ∃ π : W → ℝ, IsStationary Q π := by
  let w₀ : W := Classical.arbitrary W
  let avg : ℕ → W → ℝ := fun N w =>
    (∑ k ∈ Finset.range (N + 1), ((Matrix.of Q) ^ k) w₀ w) / ((N + 1 : ℕ) : ℝ)
  let S : Set (W → ℝ) := {v | (∀ w : W, 0 ≤ v w) ∧ ∑ w : W, v w = 1}
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : W => Set.Icc (0 : ℝ) 1) := by
    intro v hv w _
    refine ⟨hv.1 w, ?_⟩
    rw [← hv.2]
    exact Finset.single_le_sum (fun u _ => hv.1 u) (Finset.mem_univ w)
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {v : W → ℝ | ∀ w : W, 0 ≤ v w} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
    have h2 : IsClosed {v : W → ℝ | ∑ w : W, v w = 1} :=
      isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have havg_mem : ∀ N : ℕ, avg N ∈ S := by
    intro N
    refine ⟨fun w => div_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg_mat hS.1 k w₀ w)
      (Nat.cast_nonneg _), ?_⟩
    dsimp [avg]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hsum1 : ∑ k ∈ Finset.range (N + 1), ∑ w : W, ((Matrix.of Q) ^ k) w₀ w =
        ((N + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun k _ => (stochastic_pow hS k).2 w₀]
      simp
    rw [hsum1, div_self (by positivity)]
  rcases hS_compact.tendsto_subseq havg_mem with ⟨π, hπ_mem, φ, hφ_mono, hφ_lim⟩
  refine ⟨π, hπ_mem.1, hπ_mem.2, ?_⟩
  intro w
  have hpt : ∀ u : W, Filter.Tendsto (fun n => avg (φ n) u) Filter.atTop (nhds (π u)) :=
    fun u => (continuous_apply u).continuousAt.tendsto.comp hφ_lim
  have hstep_lim : Filter.Tendsto (fun n => ∑ u : W, avg (φ n) u * Q u w)
      Filter.atTop (nhds (∑ u : W, π u * Q u w)) :=
    tendsto_finsetSum _ fun u _ => (hpt u).mul_const (Q u w)
  have hdiff_eq : ∀ N : ℕ,
      (∑ u : W, avg N u * Q u w) - avg N w =
        (((Matrix.of Q) ^ (N + 1)) w₀ w - ((Matrix.of Q) ^ 0) w₀ w) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    have h1 : ∑ u : W, avg N u * Q u w =
        (∑ k ∈ Finset.range (N + 1), ((Matrix.of Q) ^ (k + 1)) w₀ w) / ((N + 1 : ℕ) : ℝ) := by
      dsimp [avg]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, Matrix.mul_apply]; rfl
    rw [h1]
    dsimp [avg]
    rw [← sub_div]
    congr 1
    have ht1 : ∑ k ∈ Finset.range (N + 1), ((Matrix.of Q) ^ (k + 1)) w₀ w +
        ((Matrix.of Q) ^ 0) w₀ w =
        ∑ k ∈ Finset.range (N + 2), ((Matrix.of Q) ^ k) w₀ w := by
      rw [Finset.sum_range_succ' (fun k => ((Matrix.of Q) ^ k) w₀ w) (N + 1)]
    have ht2 : ∑ k ∈ Finset.range (N + 1), ((Matrix.of Q) ^ k) w₀ w +
        ((Matrix.of Q) ^ (N + 1)) w₀ w =
        ∑ k ∈ Finset.range (N + 2), ((Matrix.of Q) ^ k) w₀ w := by
      rw [Finset.sum_range_succ (fun k => ((Matrix.of Q) ^ k) w₀ w) (N + 1)]
    linarith
  have hdiff_zero : Filter.Tendsto (fun n => (∑ u : W, avg (φ n) u * Q u w) - avg (φ n) w)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      refine tendsto_one_div_atTop_nhds_zero_nat.comp ?_
      exact (Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
    have hneg_inv : Filter.Tendsto (fun n : ℕ => -((1 : ℝ) / ((φ n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by simpa using hinv.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_inv hinv ?_ ?_
    · intro n
      dsimp only
      rw [hdiff_eq]
      have h1 : 0 ≤ ((Matrix.of Q) ^ (φ n + 1)) w₀ w := pow_nonneg_mat hS.1 _ _ _
      have h2 : ((Matrix.of Q) ^ 0) w₀ w ≤ 1 := by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      rw [show -(1 / ((φ n + 1 : ℕ) : ℝ)) = (-1) / ((φ n + 1 : ℕ) : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · intro n
      dsimp only
      rw [hdiff_eq]
      have h1 : ((Matrix.of Q) ^ (φ n + 1)) w₀ w ≤ 1 := by
        calc ((Matrix.of Q) ^ (φ n + 1)) w₀ w
            ≤ ∑ z : W, ((Matrix.of Q) ^ (φ n + 1)) w₀ z :=
              Finset.single_le_sum (f := fun z : W => ((Matrix.of Q) ^ (φ n + 1)) w₀ z)
                (fun z _ => pow_nonneg_mat hS.1 _ _ _) (Finset.mem_univ w)
          _ = 1 := (stochastic_pow hS _).2 w₀
      have h2 : 0 ≤ ((Matrix.of Q) ^ 0) w₀ w := pow_nonneg_mat hS.1 0 _ _
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hsub := hstep_lim.sub (hpt w)
  have heq : (∑ u : W, π u * Q u w) - π w = 0 := tendsto_nhds_unique hsub hdiff_zero
  linarith

-- Lift positive paths from P to liftedP ending at (x0, false) for x0 in X1
lemma liftedP_reach_X1 {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {X₁ X₂ : Finset V}
    (hS : IsStochastic P) (hI : IsIrreducible P) (_hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hdisj : Disjoint X₁ X₂) (s : V × Bool) {x₀ : V} (hx₀ : x₀ ∈ X₁) :
    ∃ k : ℕ, 0 < ((Matrix.of (liftedP P X₁ X₂)) ^ k) s (x₀, false) := by
  have hlift : ∀ k : ℕ, ∀ (a b : V) (ba : Bool), 1 ≤ k →
      0 < ((Matrix.of P) ^ k) a b →
      ∃ bb : Bool, 0 < ((Matrix.of (liftedP P X₁ X₂)) ^ k) (a, ba) (b, bb) ∧
        (b ∈ X₁ → bb = false) := by
    intro k
    induction k with
    | zero => intro _ _ _ h1 _; omega
    | succ k ih =>
      intro a b ba _ hpos
      by_cases hk0 : k = 0
      · subst hk0
        have hstep : 0 < P a b := by simpa [pow_one] using hpos
        refine ⟨nextFlag X₁ X₂ ba b, ?_, fun hb => by simp [nextFlag, hb]⟩
        rw [pow_one, Matrix.of_apply, liftedP, if_pos rfl]
        exact hstep
      · rcases exists_pos_step_of_pow_pos hS.1 hpos with ⟨z, h1, h2⟩
        rcases ih a z ba (by omega) h1 with ⟨bz, hbz, _⟩
        refine ⟨nextFlag X₁ X₂ bz b, ?_, fun hb => by simp [nextFlag, hb]⟩
        exact pow_pos_step (liftedP_stochastic X₁ X₂ hS).1 hbz
          (by simp [liftedP, h2])
  -- Get k >= 1 with (P^k) s.1 x0 > 0
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ 0 < ((Matrix.of P) ^ k) s.1 x₀ := by
    rcases hI s.1 x₀ with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, Matrix.one_apply] at hk
      have hsx : s.1 = x₀ := by by_contra h; simp [h] at hk
      rcases hX₂ with ⟨y₀, hy₀⟩
      have hne : x₀ ≠ y₀ := fun h => Finset.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
      rcases hI x₀ y₀ with ⟨k₁, hk₁⟩
      rcases hI y₀ x₀ with ⟨k₂, hk₂⟩
      have hk1_pos : 1 ≤ k₁ := by
        by_contra hc; have : k₁ = 0 := by omega
        subst this; simp [hne] at hk₁
      refine ⟨k₁ + k₂, by omega, ?_⟩
      rw [hsx]
      exact pow_pos_mul hS.1 hk₁ hk₂
    · exact ⟨k, by omega, hk⟩
  rcases hex_k with ⟨k, hk1, hkpos⟩
  rcases hlift k s.1 x₀ s.2 hk1 hkpos with ⟨bb, hbb, hflag⟩
  exact ⟨k, hflag hx₀ ▸ hbb⟩

-- Uniqueness of stationary vector (up to scalar) for liftedP
lemma liftedP_stationary_unique_scalar {V : Type} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} {X₁ X₂ : Finset V}
    (hS : IsStochastic P) (hI : IsIrreducible P) (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hdisj : Disjoint X₁ X₂) {π₁ π₂ : (V × Bool) → ℝ}
    (hπ₁_nn : ∀ w, 0 ≤ π₁ w) (hπ₁_pos_sum : 0 < ∑ w, π₁ w)
    (hπ₁_st : ∀ w, ∑ u, π₁ u * liftedP P X₁ X₂ u w = π₁ w)
    (hπ₂_st : ∀ w, ∑ u, π₂ u * liftedP P X₁ X₂ u w = π₂ w) :
    ∃ lam : ℝ, ∀ w, π₂ w = lam * π₁ w := by
  classical
  let Q := liftedP P X₁ X₂
  have hQS : IsStochastic Q := liftedP_stochastic X₁ X₂ hS
  rcases hX₁ with ⟨x₀, hx₀⟩
  let s₀ : V × Bool := (x₀, false)
  let R : Finset (V × Bool) := Finset.univ.filter fun t => ∃ k : ℕ, 0 < ((Matrix.of Q) ^ k) s₀ t
  have hs₀_R : s₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have hR_closed : ∀ s ∈ R, ∀ t : V × Bool, 0 < Q s t → t ∈ R := by
    intro s hs t hst
    rcases (Finset.mem_filter.mp hs).2 with ⟨k, hk⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, pow_pos_step hQS.1 hk hst⟩
  have hR_reach : ∀ s t : V × Bool, t ∈ R → ∃ k : ℕ, 0 < ((Matrix.of Q) ^ k) s t := by
    intro s t ht
    rcases liftedP_reach_X1 hS hI ⟨x₀, hx₀⟩ hX₂ hdisj s hx₀ with ⟨k₁, hk₁⟩
    rcases (Finset.mem_filter.mp ht).2 with ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, pow_pos_mul hQS.1 hk₁ hk₂⟩
  have hstat_pow : ∀ (f : V × Bool → ℝ), (∀ w, ∑ u, f u * Q u w = f w) →
      ∀ k : ℕ, ∀ w, ∑ u, f u * ((Matrix.of Q) ^ k) u w = f w := by
    intro f hf k
    induction k with
    | zero => intro w; simp [Matrix.one_apply]
    | succ k ih =>
      intro w
      calc ∑ u, f u * ((Matrix.of Q) ^ (k + 1)) u w
          = ∑ u, f u * ∑ z, ((Matrix.of Q) ^ k) u z * Q z w := by
            refine Finset.sum_congr rfl fun u _ => by rw [pow_succ, Matrix.mul_apply]; rfl
        _ = ∑ z, (∑ u, f u * ((Matrix.of Q) ^ k) u z) * Q z w := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ z, f z * Q z w := Finset.sum_congr rfl fun z _ => by rw [ih z]
        _ = f w := hf w
  have hvanish_out : ∀ (f : V × Bool → ℝ), (∀ w, 0 ≤ f w) → (∀ w, ∑ u, f u * Q u w = f w) →
      ∀ w, w ∉ R → f w = 0 := by
    intro f hf_nn hf_st
    have hsumR : ∑ w ∈ R, f w = ∑ u, f u * ∑ w ∈ R, Q u w := by
      calc ∑ w ∈ R, f w = ∑ w ∈ R, ∑ u, f u * Q u w :=
            Finset.sum_congr rfl fun w _ => (hf_st w).symm
        _ = ∑ u, ∑ w ∈ R, f u * Q u w := Finset.sum_comm
        _ = ∑ u, f u * ∑ w ∈ R, Q u w :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have hrowR : ∀ u ∈ R, ∑ w ∈ R, Q u w = 1 := by
      intro u hu
      have h0 : ∑ w ∈ Finset.univ \ R, Q u w = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hw_not : w ∉ R := (Finset.mem_sdiff.mp hw).2
          by_contra hne
          exact hw_not (hR_closed u hu w (lt_of_le_of_ne (hQS.1 u w) (Ne.symm hne)))
      have htot := Finset.sum_sdiff (Finset.subset_univ R) (f := fun w => Q u w)
      linarith [hQS.2 u]
    have hsplit : ∑ u ∈ Finset.univ \ R, f u * ∑ w ∈ R, Q u w = 0 := by
      have htot := Finset.sum_sdiff (Finset.subset_univ R) (f := fun u => f u * ∑ w ∈ R, Q u w)
      have h1 : ∑ u ∈ R, f u * ∑ w ∈ R, Q u w = ∑ u ∈ R, f u :=
        Finset.sum_congr rfl fun u hu => by rw [hrowR u hu, mul_one]
      linarith
    have hno_cross : ∀ u, u ∉ R → ∀ w ∈ R, f u * Q u w = 0 := by
      intro u hu w hw
      have h1 : f u * ∑ v ∈ R, Q u v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
          mul_nonneg (hf_nn z) (Finset.sum_nonneg fun v _ => hQS.1 z v)).mp hsplit u
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
      rcases mul_eq_zero.mp h1 with hfu0 | hs0
      · simp [hfu0]
      · have hqw0 : Q u w = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hQS.1 u v).mp hs0 w hw
        simp [hqw0]
    -- Propagate: if f u > 0 and u not in R, then u only moves to states not in R with f > 0!
    have hstep_out : ∀ k : ℕ, ∀ u w, u ∉ R → w ∈ R → f u * ((Matrix.of Q) ^ k) u w = 0 := by
      intro k
      induction k with
      | zero =>
        intro u w hu hw
        have : u ≠ w := fun h => hu (h ▸ hw)
        simp [this]
      | succ k ih =>
        intro u w hu hw
        by_contra hne
        have hpos : 0 < f u := by
          by_contra hc; push Not at hc
          have : f u = 0 := le_antisymm hc (hf_nn u)
          simp [this] at hne
        have hpow_pos : 0 < ((Matrix.of Q) ^ (k + 1)) u w := by
          by_contra hc; push Not at hc
          have : ((Matrix.of Q) ^ (k + 1)) u w = 0 := le_antisymm hc (pow_nonneg_mat hQS.1 _ _ _)
          simp [this] at hne
        rw [pow_succ', Matrix.mul_apply] at hpow_pos
        have hexz : ∃ z, 0 < Q u z * ((Matrix.of Q) ^ k) z w := by
          by_contra hall; push Not at hall
          have hle : ∑ z : V × Bool, Matrix.of Q u z * ((Matrix.of Q) ^ k) z w ≤ 0 :=
            Finset.sum_nonpos fun z _ => hall z
          linarith
        rcases hexz with ⟨z, hz⟩
        have hquz : 0 < Q u z := by
          by_contra hc; push Not at hc
          linarith [mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg_mat hQS.1 k z w)]
        have hpzw : 0 < ((Matrix.of Q) ^ k) z w := by
          by_contra hc; push Not at hc
          linarith [mul_nonpos_of_nonneg_of_nonpos (hQS.1 u z) hc]
        by_cases hzR : z ∈ R
        · have := hno_cross u hu z hzR; linarith [mul_pos hpos hquz]
        · have hfz_pos : 0 < f z := by
            have hle : f u * Q u z ≤ ∑ v, f v * Q v z :=
              Finset.single_le_sum (fun v _ => mul_nonneg (hf_nn v) (hQS.1 v z)) (Finset.mem_univ u)
            rw [hf_st z] at hle
            exact lt_of_lt_of_le (mul_pos hpos hquz) hle
          have := ih z w hzR hw
          linarith [mul_pos hfz_pos hpzw]
    intro w hw
    rcases liftedP_reach_X1 hS hI ⟨x₀, hx₀⟩ hX₂ hdisj w hx₀ with ⟨k, hk⟩
    have := hstep_out k w s₀ hw hs₀_R
    exact (mul_eq_zero.mp this).resolve_right hk.ne'
  have hpos_on_R : ∀ (f : V × Bool → ℝ), (∀ w, 0 ≤ f w) → (∀ w, ∑ u, f u * Q u w = f w) →
      (∃ w ∈ R, 0 < f w) → ∀ w ∈ R, 0 < f w := by
    intro f hf_nn hf_st ⟨u₀, hu₀, hfu₀⟩ w hw
    rcases hR_reach u₀ w hw with ⟨k, hk⟩
    have hle : f u₀ * ((Matrix.of Q) ^ k) u₀ w ≤ ∑ u, f u * ((Matrix.of Q) ^ k) u w :=
      Finset.single_le_sum (fun u _ => mul_nonneg (hf_nn u) (pow_nonneg_mat hQS.1 k u w))
        (Finset.mem_univ u₀)
    rw [hstat_pow f hf_st k w] at hle
    exact lt_of_lt_of_le (mul_pos hfu₀ hk) hle
  have hπ₁_out : ∀ w, w ∉ R → π₁ w = 0 := hvanish_out π₁ hπ₁_nn hπ₁_st
  have hπ₁_ex : ∃ u ∈ R, 0 < π₁ u := by
    by_contra hall; push Not at hall
    have h0 : ∑ w, π₁ w = 0 := Finset.sum_eq_zero fun w _ => by
      by_cases hw : w ∈ R
      · exact le_antisymm (hall w hw) (hπ₁_nn w)
      · exact hπ₁_out w hw
    linarith
  have hπ₁_pos : ∀ w ∈ R, 0 < π₁ w := hpos_on_R π₁ hπ₁_nn hπ₁_st hπ₁_ex
  -- For ANY signed stationary vector f, |f| vanishes outside R? Prove f vanishes outside R via |f| <= |f| Q!
  have hsigned_out : ∀ (f : V × Bool → ℝ), (∀ w, ∑ u, f u * Q u w = f w) →
      ∀ w, w ∉ R → f w = 0 := by
    intro f hf_st
    have habs_le : ∀ w, |f w| ≤ ∑ u, |f u| * Q u w := fun w => by
      rw [← hf_st w]
      calc |∑ u, f u * Q u w| ≤ ∑ u, |f u * Q u w| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u, |f u| * Q u w :=
            Finset.sum_congr rfl fun u _ => by rw [abs_mul, abs_of_nonneg (hQS.1 u w)]
    -- Wait: sum_w |f w| <= sum_u |f u| sum_w Q u w = sum_u |f u|, so equality holds everywhere!
    have hsum_eq : ∑ w, ((∑ u, |f u| * Q u w) - |f w|) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      have : ∑ u, ∑ w, |f u| * Q u w = ∑ u, |f u| :=
        Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, hQS.2 u, mul_one]
      rw [this, sub_self]
    have habs_st : ∀ w, ∑ u, |f u| * Q u w = |f w| := fun w => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.mpr (habs_le z)).mp
        hsum_eq w (Finset.mem_univ w)
      linarith
    intro w hw
    exact abs_eq_zero.mp (hvanish_out (fun z => |f z|) (fun z => abs_nonneg _) habs_st w hw)
  -- Take lam = min_{w in R} (π₂ w / π₁ w)
  have hR_ne : R.Nonempty := ⟨s₀, hs₀_R⟩
  rcases Finset.exists_min_image R (fun w => π₂ w / π₁ w) hR_ne with ⟨w₀, hw₀, hmin⟩
  let lam : ℝ := π₂ w₀ / π₁ w₀
  let d : V × Bool → ℝ := fun w => π₂ w - lam * π₁ w
  have hd_nn : ∀ w, 0 ≤ d w := by
    intro w
    by_cases hw : w ∈ R
    · have hle : lam ≤ π₂ w / π₁ w := hmin w hw
      have hmul : lam * π₁ w ≤ π₂ w := (le_div_iff₀ (hπ₁_pos w hw)).mp hle
      dsimp [d]; linarith
    · dsimp [d]; rw [hsigned_out π₂ hπ₂_st w hw, hπ₁_out w hw, mul_zero, sub_self]
  have hd_st : ∀ w, ∑ u, d u * Q u w = d w := by
    intro w
    dsimp [d]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hπ₂_st w, hπ₁_st w]
  have hd_w₀ : d w₀ = 0 := by
    dsimp [d, lam]
    rw [div_mul_cancel₀ _ (hπ₁_pos w₀ hw₀).ne', sub_self]
  refine ⟨lam, fun w => ?_⟩
  by_contra hne
  have hdw_ne : d w ≠ 0 := sub_ne_zero.mpr hne
  have hdw_pos : 0 < d w := lt_of_le_of_ne (hd_nn w) (Ne.symm hdw_ne)
  have hw_R : w ∈ R := by
    by_contra hnr
    exact hdw_ne (hvanish_out d hd_nn hd_st w hnr)
  linarith [hpos_on_R d hd_nn hd_st ⟨w, hw_R, hdw_pos⟩ w₀ hw₀]

lemma mutual_hitting_main {V : Type} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (X₁ X₂ : Finset V) (h g : V → V → ℝ)
    (hS : IsStochastic P) (hI : IsIrreducible P)
    (hdisj : Disjoint X₁ X₂) (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hh : IsHitting P X₂ h) (hg : IsHitting P X₁ g) :
    (∃! p : (V → ℝ) × (V → ℝ), IsMutualHitting X₁ X₂ h g p.1 p.2) ∧
    (∃! π : (V × Bool) → ℝ, IsStationary (liftedP P X₁ X₂) π) ∧
    (∀ (π : (V × Bool) → ℝ) (μ₁ μ₂ : V → ℝ),
      IsStationary (liftedP P X₁ X₂) π →
      IsMutualHitting X₁ X₂ h g μ₁ μ₂ →
      let c : ℝ := ∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x
      0 < c ∧
      (∀ x ∈ X₁, μ₁ x = (∑ u : V, π (u, true) * P u x) / c) ∧
      (∀ y ∈ X₂, μ₂ y = (∑ u : V, π (u, false) * P u y) / c)) := by
  let Q := liftedP P X₁ X₂
  have hQS : IsStochastic Q := liftedP_stochastic X₁ X₂ hS
  have : Nonempty (V × Bool) := ⟨(hX₁.choose, false)⟩
  -- Uniqueness of hitting matrices matches hitMat
  have hh_eq : ∀ x y : V, y ∈ X₂ → h x y = green P X₂ x y := by
    intro x y hy
    have h0 := harmonic_zero_of_hit hS hI hX₂ (d := fun v => h v y - hitMat P X₂ v y)
      (fun v hv => by rw [hh.1 v hv y, (hitMat_isHitting hS hI hX₂).1 v hv y, sub_self])
      (fun v hv => by
        rw [hh.2 v hv y, (hitMat_isHitting hS hI hX₂).2 v hv y, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring) x
    have := sub_eq_zero.mp h0
    simpa [hitMat, hy] using this
  have hg_eq : ∀ y x : V, x ∈ X₁ → g y x = green P X₁ y x := by
    intro y x hx
    have h0 := harmonic_zero_of_hit hS hI hX₁ (d := fun v => g v x - hitMat P X₁ v x)
      (fun v hv => by rw [hg.1 v hv x, (hitMat_isHitting hS hI hX₁).1 v hv x, sub_self])
      (fun v hv => by
        rw [hg.2 v hv x, (hitMat_isHitting hS hI hX₁).2 v hv x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring) y
    have := sub_eq_zero.mp h0
    simpa [hitMat, hx] using this
  have hh_nn : ∀ x y : V, y ∈ X₂ → 0 ≤ h x y := fun x y hy => by
    rw [hh_eq x y hy]; exact green_nonneg hS.1 x y
  have hg_nn : ∀ y x : V, x ∈ X₁ → 0 ≤ g y x := fun y x hx => by
    rw [hg_eq y x hx]; exact green_nonneg hS.1 y x
  have hh_sum : ∀ x : V, ∑ y ∈ X₂, h x y = 1 := by
    intro x
    have h0 := harmonic_zero_of_hit hS hI hX₂ (d := fun v => 1 - ∑ y ∈ X₂, h v y)
      (fun v hv => by
        have : ∑ y ∈ X₂, h v y = ∑ y ∈ X₂, (if v = y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y _ => hh.1 v hv y
        simp [this, hv])
      (fun v hv => by
        have hs : ∑ y ∈ X₂, h v y = ∑ z : V, P v z * ∑ y ∈ X₂, h z y := by
          calc ∑ y ∈ X₂, h v y = ∑ y ∈ X₂, ∑ z : V, P v z * h z y :=
                Finset.sum_congr rfl fun y _ => hh.2 v hv y
            _ = ∑ z : V, ∑ y ∈ X₂, P v z * h z y := Finset.sum_comm
            _ = ∑ z : V, P v z * ∑ y ∈ X₂, h z y :=
                Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        calc 1 - ∑ y ∈ X₂, h v y
            = (∑ z : V, P v z * 1) - (∑ z : V, P v z * ∑ y ∈ X₂, h z y) := by
              rw [show ∑ z : V, P v z * 1 = 1 by simp [hS.2 v], hs]
          _ = ∑ z : V, P v z * (1 - ∑ y ∈ X₂, h z y) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring) x
    linarith
  have hg_sum : ∀ y : V, ∑ x ∈ X₁, g y x = 1 := by
    intro y
    have h0 := harmonic_zero_of_hit hS hI hX₁ (d := fun v => 1 - ∑ x ∈ X₁, g v x)
      (fun v hv => by
        have : ∑ x ∈ X₁, g v x = ∑ x ∈ X₁, (if v = x then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => hg.1 v hv x
        simp [this, hv])
      (fun v hv => by
        have hs : ∑ x ∈ X₁, g v x = ∑ z : V, P v z * ∑ x ∈ X₁, g z x := by
          calc ∑ x ∈ X₁, g v x = ∑ x ∈ X₁, ∑ z : V, P v z * g z x :=
                Finset.sum_congr rfl fun x _ => hg.2 v hv x
            _ = ∑ z : V, ∑ x ∈ X₁, P v z * g z x := Finset.sum_comm
            _ = ∑ z : V, P v z * ∑ x ∈ X₁, g z x :=
                Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        calc 1 - ∑ x ∈ X₁, g v x
            = (∑ z : V, P v z * 1) - (∑ z : V, P v z * ∑ x ∈ X₁, g z x) := by
              rw [show ∑ z : V, P v z * 1 = 1 by simp [hS.2 v], hs]
          _ = ∑ z : V, P v z * (1 - ∑ x ∈ X₁, g z x) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring) y
    linarith
  -- Step 1: Unique stationary distribution pi of Q
  have hpi_ex : ∃ π : (V × Bool) → ℝ, IsStationary Q π := exists_stationary hQS
  rcases hpi_ex with ⟨π₀, hπ₀⟩
  have hpi_uniq : ∃! π : (V × Bool) → ℝ, IsStationary Q π := by
    refine ⟨π₀, hπ₀, fun π' hπ' => ?_⟩
    rcases liftedP_stationary_unique_scalar hS hI hX₁ hX₂ hdisj
      hπ₀.1 (by linarith [hπ₀.2.1]) hπ₀.2.2 hπ'.2.2 with ⟨lam, hlam⟩
    have hsum : ∑ w, π' w = lam * ∑ w, π₀ w := by
      simp_rw [hlam, ← Finset.mul_sum]
    rw [hπ'.2.1, hπ₀.2.1, mul_one] at hsum
    funext w; rw [hlam w, ← hsum, one_mul]
  -- Step 2: Entry fluxes w1, w2 of any stationary pi satisfy the mutual hitting equations
  have hflux_eq : ∀ π : (V × Bool) → ℝ, IsStationary Q π →
      let w₁ : V → ℝ := fun x => if x ∈ X₁ then ∑ u : V, π (u, true) * P u x else 0
      let w₂ : V → ℝ := fun y => if y ∈ X₂ then ∑ u : V, π (u, false) * P u y else 0
      (∀ v ∈ X₂, π (v, false) = 0) ∧
      (∀ v ∈ X₁, π (v, true) = 0) ∧
      (∀ y ∈ X₂, ∑ x ∈ X₁, w₁ x * h x y = w₂ y) ∧
      (∀ x ∈ X₁, ∑ y ∈ X₂, w₂ y * g y x = w₁ x) ∧
      (0 < ∑ x ∈ X₁, w₁ x) ∧
      (∑ x ∈ X₁, w₁ x = ∑ y ∈ X₂, w₂ y) := by
    intro π hπ
    dsimp only
    let w₁ : V → ℝ := fun x => if x ∈ X₁ then ∑ u : V, π (u, true) * P u x else 0
    let w₂ : V → ℝ := fun y => if y ∈ X₂ then ∑ u : V, π (u, false) * P u y else 0
    have hπf_zero : ∀ v ∈ X₂, π (v, false) = 0 := by
      intro v hv
      have hvn1 : v ∉ X₁ := Finset.disjoint_right.mp hdisj hv
      rw [← hπ.2.2 (v, false)]
      exact Finset.sum_eq_zero fun p _ => by simp [Q, liftedP, nextFlag, hvn1, hv]
    have hπt_zero : ∀ v ∈ X₁, π (v, true) = 0 := by
      intro v hv
      rw [← hπ.2.2 (v, true)]
      exact Finset.sum_eq_zero fun p _ => by simp [Q, liftedP, nextFlag, hv]
    have hbal_f : ∀ v : V, v ∉ X₂ →
        π (v, false) = w₁ v + ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u v := by
      intro v hv
      rw [← hπ.2.2 (v, false), Fintype.sum_prod_type]
      by_cases hv1 : v ∈ X₁
      · have : ∑ u : V, ∑ b : Bool, π (u, b) * Q (u, b) (v, false) =
            (∑ u : V, π (u, true) * P u v) + (∑ u : V, π (u, false) * P u v) := by
          simp only [Fintype.sum_bool, Q, liftedP, nextFlag, hv1, ↓reduceIte,
            Finset.sum_add_distrib]
        rw [this]
        have heq_f : ∑ u : V, π (u, false) * P u v =
            ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u v := by
          symm
          exact Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
            have hu2 : u ∈ X₂ := by simpa using hu
            simp [hπf_zero u hu2]
        rw [heq_f]; simp [w₁, hv1]
      · have : ∑ u : V, ∑ b : Bool, π (u, b) * Q (u, b) (v, false) =
            ∑ u : V, π (u, false) * P u v := by
          simp [Q, liftedP, nextFlag, hv1, hv]
        rw [this]
        have heq_f : ∑ u : V, π (u, false) * P u v =
            ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u v := by
          symm
          exact Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
            have hu2 : u ∈ X₂ := by simpa using hu
            simp [hπf_zero u hu2]
        rw [heq_f]; simp [w₁, hv1]
    have hbal_t : ∀ v : V, v ∉ X₁ →
        π (v, true) = w₂ v + ∑ u ∈ Finset.univ \ X₁, π (u, true) * P u v := by
      intro v hv
      rw [← hπ.2.2 (v, true), Fintype.sum_prod_type]
      by_cases hv2 : v ∈ X₂
      · have : ∑ u : V, ∑ b : Bool, π (u, b) * Q (u, b) (v, true) =
            (∑ u : V, π (u, true) * P u v) + (∑ u : V, π (u, false) * P u v) := by
          simp only [Fintype.sum_bool, Q, liftedP, nextFlag, hv, hv2, ↓reduceIte,
            Finset.sum_add_distrib]
        rw [this]
        have heq_t : ∑ u : V, π (u, true) * P u v =
            ∑ u ∈ Finset.univ \ X₁, π (u, true) * P u v := by
          symm
          exact Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
            have hu1 : u ∈ X₁ := by simpa using hu
            simp [hπt_zero u hu1]
        rw [heq_t]; simp [w₂, hv2]; ring
      · have : ∑ u : V, ∑ b : Bool, π (u, b) * Q (u, b) (v, true) =
            ∑ u : V, π (u, true) * P u v := by
          simp [Q, liftedP, nextFlag, hv, hv2]
        rw [this]
        have heq_t : ∑ u : V, π (u, true) * P u v =
            ∑ u ∈ Finset.univ \ X₁, π (u, true) * P u v := by
          symm
          exact Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
            have hu1 : u ∈ X₁ := by simpa using hu
            simp [hπt_zero u hu1]
        rw [heq_t]; simp [w₂, hv2]
    have hw12 : ∀ y ∈ X₂, ∑ x ∈ X₁, w₁ x * h x y = w₂ y := by
      intro y hy
      have h1 : ∑ v ∈ Finset.univ \ X₂, π (v, false) * h v y =
          (∑ x ∈ X₁, w₁ x * h x y) +
          ∑ u ∈ Finset.univ \ X₂, π (u, false) * ∑ v ∈ Finset.univ \ X₂, P u v * h v y := by
        calc ∑ v ∈ Finset.univ \ X₂, π (v, false) * h v y
            = ∑ v ∈ Finset.univ \ X₂, (w₁ v + ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u v) * h v y :=
              Finset.sum_congr rfl fun v hv => by rw [hbal_f v (Finset.mem_sdiff.mp hv).2]
          _ = (∑ v ∈ Finset.univ \ X₂, w₁ v * h v y) +
              (∑ v ∈ Finset.univ \ X₂, ∑ u ∈ Finset.univ \ X₂, π (u, false) * (P u v * h v y)) := by
              simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          _ = (∑ x ∈ X₁, w₁ x * h x y) +
              ∑ u ∈ Finset.univ \ X₂, π (u, false) * ∑ v ∈ Finset.univ \ X₂, P u v * h v y := by
              congr 1
              · have hsub : X₁ ⊆ Finset.univ \ X₂ := fun x hx =>
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
                symm
                exact Finset.sum_subset hsub fun v _ hv => by simp [w₁, hv]
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      have h2 : ∑ u ∈ Finset.univ \ X₂, π (u, false) *
          (h u y - ∑ v ∈ Finset.univ \ X₂, P u v * h v y) = w₂ y := by
        calc ∑ u ∈ Finset.univ \ X₂, π (u, false) *
              (h u y - ∑ v ∈ Finset.univ \ X₂, P u v * h v y)
            = ∑ u ∈ Finset.univ \ X₂, π (u, false) * ∑ v ∈ X₂, P u v * h v y := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hnot : u ∉ X₂ := (Finset.mem_sdiff.mp hu).2
              congr 1
              rw [hh.2 u hnot y]
              have := Finset.sum_sdiff (Finset.subset_univ X₂) (f := fun v => P u v * h v y)
              linarith
          _ = ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u y := by
              refine Finset.sum_congr rfl fun u _ => ?_
              congr 1
              have : ∑ v ∈ X₂, P u v * h v y = ∑ v ∈ X₂, P u v * (if v = y then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun v hv => by rw [hh.1 v hv y]
              simp [this, hy]
          _ = ∑ u : V, π (u, false) * P u y :=
              Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
                have hu2 : u ∈ X₂ := by simpa using hu
                simp [hπf_zero u hu2]
          _ = w₂ y := by simp [w₂, hy]
      have hdiff : ∑ u ∈ Finset.univ \ X₂, π (u, false) *
          (h u y - ∑ v ∈ Finset.univ \ X₂, P u v * h v y) =
          (∑ u ∈ Finset.univ \ X₂, π (u, false) * h u y) -
          (∑ u ∈ Finset.univ \ X₂, π (u, false) * ∑ v ∈ Finset.univ \ X₂, P u v * h v y) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hw21 : ∀ x ∈ X₁, ∑ y ∈ X₂, w₂ y * g y x = w₁ x := by
      intro x hx
      have h1 : ∑ v ∈ Finset.univ \ X₁, π (v, true) * g v x =
          (∑ y ∈ X₂, w₂ y * g y x) +
          ∑ u ∈ Finset.univ \ X₁, π (u, true) * ∑ v ∈ Finset.univ \ X₁, P u v * g v x := by
        calc ∑ v ∈ Finset.univ \ X₁, π (v, true) * g v x
            = ∑ v ∈ Finset.univ \ X₁, (w₂ v + ∑ u ∈ Finset.univ \ X₁, π (u, true) * P u v) * g v x :=
              Finset.sum_congr rfl fun v hv => by rw [hbal_t v (Finset.mem_sdiff.mp hv).2]
          _ = (∑ v ∈ Finset.univ \ X₁, w₂ v * g v x) +
              (∑ v ∈ Finset.univ \ X₁, ∑ u ∈ Finset.univ \ X₁, π (u, true) * (P u v * g v x)) := by
              simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          _ = (∑ y ∈ X₂, w₂ y * g y x) +
              ∑ u ∈ Finset.univ \ X₁, π (u, true) * ∑ v ∈ Finset.univ \ X₁, P u v * g v x := by
              congr 1
              · have hsub : X₂ ⊆ Finset.univ \ X₁ := fun y hy =>
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hy⟩
                symm
                exact Finset.sum_subset hsub fun v _ hv => by simp [w₂, hv]
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      have h2 : ∑ u ∈ Finset.univ \ X₁, π (u, true) *
          (g u x - ∑ v ∈ Finset.univ \ X₁, P u v * g v x) = w₁ x := by
        calc ∑ u ∈ Finset.univ \ X₁, π (u, true) *
              (g u x - ∑ v ∈ Finset.univ \ X₁, P u v * g v x)
            = ∑ u ∈ Finset.univ \ X₁, π (u, true) * ∑ v ∈ X₁, P u v * g v x := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hnot : u ∉ X₁ := (Finset.mem_sdiff.mp hu).2
              congr 1
              rw [hg.2 u hnot x]
              have := Finset.sum_sdiff (Finset.subset_univ X₁) (f := fun v => P u v * g v x)
              linarith
          _ = ∑ u ∈ Finset.univ \ X₁, π (u, true) * P u x := by
              refine Finset.sum_congr rfl fun u _ => ?_
              congr 1
              have : ∑ v ∈ X₁, P u v * g v x = ∑ v ∈ X₁, P u v * (if v = x then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun v hv => by rw [hg.1 v hv x]
              simp [this, hx]
          _ = ∑ u : V, π (u, true) * P u x :=
              Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
                have hu1 : u ∈ X₁ := by simpa using hu
                simp [hπt_zero u hu1]
          _ = w₁ x := by simp [w₁, hx]
      have hdiff : ∑ u ∈ Finset.univ \ X₁, π (u, true) *
          (g u x - ∑ v ∈ Finset.univ \ X₁, P u v * g v x) =
          (∑ u ∈ Finset.univ \ X₁, π (u, true) * g u x) -
          (∑ u ∈ Finset.univ \ X₁, π (u, true) * ∑ v ∈ Finset.univ \ X₁, P u v * g v x) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hsum_eq : ∑ x ∈ X₁, w₁ x = ∑ y ∈ X₂, w₂ y := by
      calc ∑ x ∈ X₁, w₁ x = ∑ x ∈ X₁, w₁ x * ∑ y ∈ X₂, h x y :=
            Finset.sum_congr rfl fun x _ => by rw [hh_sum x, mul_one]
        _ = ∑ y ∈ X₂, ∑ x ∈ X₁, w₁ x * h x y := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ y ∈ X₂, w₂ y := Finset.sum_congr rfl hw12
    have hpos_w1 : 0 < ∑ x ∈ X₁, w₁ x := by
      -- If sum w1 = 0, then all w1 x = 0 and all w2 y = 0; then π(v, false) is harmonic-like, contradicting sum π = 1!
      by_contra hle; push Not at hle
      have hw1_nn : ∀ x, 0 ≤ w₁ x := fun x => by
        dsimp [w₁]; split_ifs
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hπ.1 _) (hS.1 _ _)
        exact le_rfl
      have hw2_nn : ∀ y, 0 ≤ w₂ y := fun y => by
        dsimp [w₂]; split_ifs
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hπ.1 _) (hS.1 _ _)
        exact le_rfl
      have hw1_zero : ∀ x ∈ X₁, w₁ x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw1_nn x).mp
          (le_antisymm hle (Finset.sum_nonneg fun x _ => hw1_nn x))
      have hw2_zero : ∀ y ∈ X₂, w₂ y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hw2_nn y).mp
          (by rw [← hsum_eq]; exact le_antisymm hle (Finset.sum_nonneg fun x _ => hw1_nn x))
      have hsum_f_zero : ∑ v ∈ Finset.univ \ X₂, π (v, false) = 0 := by
        have hstep := hw12 hX₂.choose hX₂.choose_spec
        -- Use ∑ v, π(v, false) * h(v, y) identity directly with sum of y in X2!
        have h1 : ∀ y ∈ X₂, ∑ v ∈ Finset.univ \ X₂, π (v, false) * h v y =
            ∑ u ∈ Finset.univ \ X₂, π (u, false) * ∑ v ∈ Finset.univ \ X₂, P u v * h v y := by
          intro y hy
          have := hw12 y hy
          have hw1s : ∑ x ∈ X₁, w₁ x * h x y = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hw1_zero x hx]
          have : ∑ v ∈ Finset.univ \ X₂, π (v, false) * h v y =
              (∑ x ∈ X₁, w₁ x * h x y) +
              ∑ u ∈ Finset.univ \ X₂, π (u, false) * ∑ v ∈ Finset.univ \ X₂, P u v * h v y := by
            calc ∑ v ∈ Finset.univ \ X₂, π (v, false) * h v y
                = ∑ v ∈ Finset.univ \ X₂,
                    (w₁ v + ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u v) * h v y :=
                  Finset.sum_congr rfl fun v hv => by rw [hbal_f v (Finset.mem_sdiff.mp hv).2]
              _ = (∑ v ∈ Finset.univ \ X₂, w₁ v * h v y) +
                  ∑ v ∈ Finset.univ \ X₂, ∑ u ∈ Finset.univ \ X₂, π (u, false) * (P u v * h v y) := by
                  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
              _ = _ := by
                  congr 1
                  · symm; exact Finset.sum_subset (fun x hx => Finset.mem_sdiff.mpr
                      ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩)
                      fun v _ hv => by simp [w₁, hv]
                  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
          linarith
        -- Sum over ALL y in X₂ gives row-sum of P_A! Instead use the matrix power A₂^K!
        let A₂ := Matrix.of (restrictMat P X₂)
        have hf_eq : ∀ v : V, π (v, false) = ∑ u : V, π (u, false) * A₂ u v := by
          intro v
          by_cases hv2 : v ∈ X₂
          · -- Even simpler: prove ∀ k, π(v, false) = ∑ u, π(u, false) * (A₂^k) u v!
            exact hπf_zero v hv2 ▸ by
              symm; exact Finset.sum_eq_zero fun u _ => by
                by_cases hu2 : u ∈ X₂
                · simp [hπf_zero u hu2]
                · -- u not in X2, v in X2: w₂ v = ∑ u, π(u, false) * P u v = 0!
                  have : ∑ z : V, π (z, false) * P z v = 0 := by
                    have := hw2_zero v hv2; dsimp only [w₂] at this; rwa [if_pos hv2] at this
                  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
                    mul_nonneg (hπ.1 _) (hS.1 _ _)).mp this u (Finset.mem_univ u)
                  simpa [A₂, restrictMat, hu2] using hterm
          · rw [hbal_f v hv2, show w₁ v = 0 by by_cases hv1 : v ∈ X₁; exact hw1_zero v hv1; simp [w₁, hv1], zero_add]
            symm
            calc ∑ u : V, π (u, false) * A₂ u v
                = ∑ u ∈ Finset.univ \ X₂, π (u, false) * A₂ u v := by
                  symm; exact Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
                    simp [hπf_zero u (by simpa using hu)]
              _ = ∑ u ∈ Finset.univ \ X₂, π (u, false) * P u v :=
                  Finset.sum_congr rfl fun u hu => by simp [A₂, restrictMat, (Finset.mem_sdiff.mp hu).2]
        have hf_pow : ∀ k : ℕ, ∀ v : V, π (v, false) = ∑ u : V, π (u, false) * (A₂ ^ k) u v := by
          intro k; induction k with
          | zero => intro v; simp [Matrix.one_apply]
          | succ k ih =>
            intro v
            rw [hf_eq v]
            calc ∑ z : V, π (z, false) * A₂ z v
                = ∑ z : V, (∑ u : V, π (u, false) * (A₂ ^ k) u z) * A₂ z v :=
                  Finset.sum_congr rfl fun z _ => by rw [← ih z]
              _ = ∑ u : V, π (u, false) * (A₂ ^ (k + 1)) u v := by
                  simp_rw [Finset.sum_mul, mul_assoc]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]
        rcases restrictMat_pow_row_sum_lt_one hS hI hX₂ with ⟨K, r, _, hr0, hr1, hK⟩
        have htot_f : ∑ v : V, π (v, false) ≤ r * ∑ u : V, π (u, false) := by
          calc ∑ v : V, π (v, false)
              = ∑ v : V, ∑ u : V, π (u, false) * (A₂ ^ K) u v :=
                Finset.sum_congr rfl fun v _ => hf_pow K v
            _ = ∑ u : V, π (u, false) * ∑ v : V, (A₂ ^ K) u v := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ u : V, π (u, false) * r :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hK u) (hπ.1 _)
            _ = r * ∑ u : V, π (u, false) := by rw [← Finset.sum_mul, mul_comm]
        have hf_zero : ∑ v : V, π (v, false) = 0 := by
          have : 0 ≤ ∑ v : V, π (v, false) := Finset.sum_nonneg fun v _ => hπ.1 _
          nlinarith
        exact Finset.sum_eq_zero fun v hv =>
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hπ.1 (z, false)).mp hf_zero v (Finset.mem_univ v)
      -- Symmetrically ∑ v, π(v, true) = 0, contradicting ∑ w, π w = 1!
      have ht_eq : ∀ v : V, π (v, true) = ∑ u : V, π (u, true) * Matrix.of (restrictMat P X₁) u v := by
        intro v
        by_cases hv1 : v ∈ X₁
        · rw [hπt_zero v hv1]
          symm; exact Finset.sum_eq_zero fun u _ => by
            by_cases hu1 : u ∈ X₁
            · simp [hπt_zero u hu1]
            · have : ∑ z : V, π (z, true) * P z v = 0 := by
                have := hw1_zero v hv1; dsimp only [w₁] at this; rwa [if_pos hv1] at this
              have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
                mul_nonneg (hπ.1 _) (hS.1 _ _)).mp this u (Finset.mem_univ u)
              simpa [restrictMat, hu1] using hterm
        · rw [hbal_t v hv1, show w₂ v = 0 by by_cases hv2 : v ∈ X₂; exact hw2_zero v hv2; simp [w₂, hv2], zero_add]
          symm
          calc ∑ u : V, π (u, true) * Matrix.of (restrictMat P X₁) u v
              = ∑ u ∈ Finset.univ \ X₁, π (u, true) * Matrix.of (restrictMat P X₁) u v := by
                symm; exact Finset.sum_subset (Finset.sdiff_subset) fun u _ hu => by
                  simp [hπt_zero u (by simpa using hu)]
            _ = ∑ u ∈ Finset.univ \ X₁, π (u, true) * P u v :=
                Finset.sum_congr rfl fun u hu => by simp [restrictMat, (Finset.mem_sdiff.mp hu).2]
      let A₁ := Matrix.of (restrictMat P X₁)
      have ht_pow : ∀ k : ℕ, ∀ v : V, π (v, true) = ∑ u : V, π (u, true) * (A₁ ^ k) u v := by
        intro k; induction k with
        | zero => intro v; simp [Matrix.one_apply]
        | succ k ih =>
          intro v
          rw [ht_eq v]
          calc ∑ z : V, π (z, true) * A₁ z v
              = ∑ z : V, (∑ u : V, π (u, true) * (A₁ ^ k) u z) * A₁ z v :=
                Finset.sum_congr rfl fun z _ => by rw [← ih z]
            _ = ∑ u : V, π (u, true) * (A₁ ^ (k + 1)) u v := by
                simp_rw [Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]
      rcases restrictMat_pow_row_sum_lt_one hS hI hX₁ with ⟨K, r, _, hr0, hr1, hK⟩
      have htot_t : ∑ v : V, π (v, true) ≤ r * ∑ u : V, π (u, true) := by
        calc ∑ v : V, π (v, true)
            = ∑ v : V, ∑ u : V, π (u, true) * (A₁ ^ K) u v :=
              Finset.sum_congr rfl fun v _ => ht_pow K v
          _ = ∑ u : V, π (u, true) * ∑ v : V, (A₁ ^ K) u v := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ u : V, π (u, true) * r :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hK u) (hπ.1 _)
          _ = r * ∑ u : V, π (u, true) := by rw [← Finset.sum_mul, mul_comm]
      have ht_zero : ∑ v : V, π (v, true) = 0 := by
        have : 0 ≤ ∑ v : V, π (v, true) := Finset.sum_nonneg fun v _ => hπ.1 _
        nlinarith
      have hf_zero : ∑ v : V, π (v, false) = 0 := by
        have : ∑ v ∈ Finset.univ \ X₂, π (v, false) = ∑ v : V, π (v, false) :=
          Finset.sum_subset (Finset.sdiff_subset) fun v _ hv => hπf_zero v (by simpa using hv)
        linarith
      have hall_zero : ∑ w : V × Bool, π w = 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
        linarith
      linarith [hπ.2.1]
    exact ⟨hπf_zero, hπt_zero, hw12, hw21, hpos_w1, hsum_eq⟩
  -- Step 3: Normalized flux of π₀ is a mutual hitting pair
  have hf₀ := hflux_eq π₀ hπ₀
  dsimp only at hf₀
  set c₀ : ℝ := ∑ x ∈ X₁, (if x ∈ X₁ then ∑ u : V, π₀ (u, true) * P u x else 0)
  have hc₀_pos : 0 < c₀ := hf₀.2.2.2.2.1
  let μ₁₀ : V → ℝ := fun x => (if x ∈ X₁ then ∑ u : V, π₀ (u, true) * P u x else 0) / c₀
  let μ₂₀ : V → ℝ := fun y => (if y ∈ X₂ then ∑ u : V, π₀ (u, false) * P u y else 0) / c₀
  have hmut₀ : IsMutualHitting X₁ X₂ h g μ₁₀ μ₂₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; dsimp [μ₁₀]; apply div_nonneg _ hc₀_pos.le
      split_ifs; exact Finset.sum_nonneg fun u _ => mul_nonneg (hπ₀.1 _) (hS.1 _ _); exact le_rfl
    · intro x hx; simp [μ₁₀, hx]
    · dsimp [μ₁₀]; rw [← Finset.sum_div, div_self hc₀_pos.ne']
    · intro y; dsimp [μ₂₀]; apply div_nonneg _ hc₀_pos.le
      split_ifs; exact Finset.sum_nonneg fun u _ => mul_nonneg (hπ₀.1 _) (hS.1 _ _); exact le_rfl
    · intro y hy; simp [μ₂₀, hy]
    · dsimp [μ₂₀]; rw [← Finset.sum_div, ← hf₀.2.2.2.2.2, div_self hc₀_pos.ne']
    · intro y hy; dsimp [μ₁₀, μ₂₀]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hf₀.2.2.1 y hy]
    · intro x hx; dsimp [μ₁₀, μ₂₀]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hf₀.2.2.2.1 x hx]
  -- Step 4: Every mutual hitting pair matches normalized flux of ANY stationary π!
  have hchar : ∀ (π : (V × Bool) → ℝ) (μ₁ μ₂ : V → ℝ),
      IsStationary Q π → IsMutualHitting X₁ X₂ h g μ₁ μ₂ →
      let c : ℝ := ∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x
      0 < c ∧
      (∀ x ∈ X₁, μ₁ x = (∑ u : V, π (u, true) * P u x) / c) ∧
      (∀ y ∈ X₂, μ₂ y = (∑ u : V, π (u, false) * P u y) / c) := by
    intro π μ₁ μ₂ hπ hmut
    dsimp only
    let π' : (V × Bool) → ℝ := fun p =>
      if p.2 = false then (if p.1 ∈ X₂ then 0 else ∑ x ∈ X₁, μ₁ x * green P X₂ x p.1)
      else (if p.1 ∈ X₁ then 0 else ∑ y ∈ X₂, μ₂ y * green P X₁ y p.1)
    have hπ'_nn : ∀ p, 0 ≤ π' p := fun p => by
      dsimp [π']; split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (hmut.1 x) (green_nonneg hS.1 x p.1)
      · exact le_rfl
      · exact Finset.sum_nonneg fun y _ => mul_nonneg (hmut.2.2.2.1 y) (green_nonneg hS.1 y p.1)
    have hflux_f : ∀ v : V, ∑ u : V, π' (u, false) * P u v =
        ∑ x ∈ X₁, μ₁ x * ∑ u : V, green P X₂ x u * restrictMat P X₂ u v := by
      intro v
      calc ∑ u : V, π' (u, false) * P u v
          = ∑ u : V, (∑ x ∈ X₁, μ₁ x * green P X₂ x u) * restrictMat P X₂ u v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [π', restrictMat]
            split_ifs <;> simp
        _ = ∑ x ∈ X₁, μ₁ x * ∑ u : V, green P X₂ x u * restrictMat P X₂ u v := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have hflux_t : ∀ v : V, ∑ u : V, π' (u, true) * P u v =
        ∑ y ∈ X₂, μ₂ y * ∑ u : V, green P X₁ y u * restrictMat P X₁ u v := by
      intro v
      calc ∑ u : V, π' (u, true) * P u v
          = ∑ u : V, (∑ y ∈ X₂, μ₂ y * green P X₁ y u) * restrictMat P X₁ u v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [π', restrictMat]
            split_ifs <;> simp
        _ = ∑ y ∈ X₂, μ₂ y * ∑ u : V, green P X₁ y u * restrictMat P X₁ u v := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hπ'_st : ∀ w, ∑ u, π' u * Q u w = π' w := by
      rintro ⟨v, b⟩
      rw [Fintype.sum_prod_type]
      cases b
      · by_cases hv2 : v ∈ X₂
        · have hv1 : v ∉ X₁ := Finset.disjoint_right.mp hdisj hv2
          simp [π', Q, liftedP, nextFlag, hv1, hv2]
        · by_cases hv1 : v ∈ X₁
          · have h1 : ∑ u : V, ∑ b : Bool, π' (u, b) * Q (u, b) (v, false) =
                (∑ u : V, π' (u, true) * P u v) + (∑ u : V, π' (u, false) * P u v) := by
              simp only [Fintype.sum_bool, Q, liftedP, nextFlag, hv1, ↓reduceIte,
                Finset.sum_add_distrib]
            rw [h1, hflux_t v, hflux_f v]
            have ht_eq : ∑ y ∈ X₂, μ₂ y * ∑ u : V, green P X₁ y u * restrictMat P X₁ u v = μ₁ v := by
              calc _ = ∑ y ∈ X₂, μ₂ y * green P X₁ y v := by
                    refine Finset.sum_congr rfl fun y hy => ?_
                    congr 1
                    have hne : y ≠ v := fun h => Finset.disjoint_left.mp hdisj hv1 (h ▸ hy)
                    have := green_eq_right hS hI hX₁ y v
                    simp [hne] at this; linarith
                _ = ∑ y ∈ X₂, μ₂ y * g y v :=
                    Finset.sum_congr rfl fun y _ => by rw [hg_eq y v hv1]
                _ = μ₁ v := hmut.2.2.2.2.2.2.2 v hv1
            have hf_eq : ∑ x ∈ X₁, μ₁ x * ∑ u : V, green P X₂ x u * restrictMat P X₂ u v =
                (∑ x ∈ X₁, μ₁ x * green P X₂ x v) - μ₁ v := by
              calc _ = ∑ x ∈ X₁, μ₁ x * (green P X₂ x v - if x = v then 1 else 0) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    congr 1
                    linarith [green_eq_right hS hI hX₂ x v]
                _ = (∑ x ∈ X₁, μ₁ x * green P X₂ x v) -
                    ∑ x ∈ X₁, μ₁ x * (if x = v then (1 : ℝ) else 0) := by
                    simp_rw [mul_sub, Finset.sum_sub_distrib]
                _ = (∑ x ∈ X₁, μ₁ x * green P X₂ x v) - μ₁ v := by simp [hv1]
            rw [ht_eq, hf_eq]
            simp [π', hv2]
          · have h1 : ∑ u : V, ∑ b : Bool, π' (u, b) * Q (u, b) (v, false) =
                ∑ u : V, π' (u, false) * P u v := by
              simp [Q, liftedP, nextFlag, hv1, hv2]
            rw [h1, hflux_f v]
            have hf_eq : ∑ x ∈ X₁, μ₁ x * ∑ u : V, green P X₂ x u * restrictMat P X₂ u v =
                ∑ x ∈ X₁, μ₁ x * green P X₂ x v := by
              refine Finset.sum_congr rfl fun x hx => ?_
              congr 1
              have hne : x ≠ v := fun h => hv1 (h ▸ hx)
              have := green_eq_right hS hI hX₂ x v
              simp [hne] at this; linarith
            rw [hf_eq]; simp [π', hv2]
      · by_cases hv1 : v ∈ X₁
        · simp [π', Q, liftedP, nextFlag, hv1]
        · by_cases hv2 : v ∈ X₂
          · have h1 : ∑ u : V, ∑ b : Bool, π' (u, b) * Q (u, b) (v, true) =
                (∑ u : V, π' (u, true) * P u v) + (∑ u : V, π' (u, false) * P u v) := by
              simp only [Fintype.sum_bool, Q, liftedP, nextFlag, hv1, hv2, ↓reduceIte,
                Finset.sum_add_distrib]
            rw [h1, hflux_t v, hflux_f v]
            have hf_eq : ∑ x ∈ X₁, μ₁ x * ∑ u : V, green P X₂ x u * restrictMat P X₂ u v = μ₂ v := by
              calc _ = ∑ x ∈ X₁, μ₁ x * green P X₂ x v := by
                    refine Finset.sum_congr rfl fun x hx => ?_
                    congr 1
                    have hne : x ≠ v := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hv2)
                    have := green_eq_right hS hI hX₂ x v
                    simp [hne] at this; linarith
                _ = ∑ x ∈ X₁, μ₁ x * h x v :=
                    Finset.sum_congr rfl fun x _ => by rw [hh_eq x v hv2]
                _ = μ₂ v := hmut.2.2.2.2.2.2.1 v hv2
            have ht_eq : ∑ y ∈ X₂, μ₂ y * ∑ u : V, green P X₁ y u * restrictMat P X₁ u v =
                (∑ y ∈ X₂, μ₂ y * green P X₁ y v) - μ₂ v := by
              calc _ = ∑ y ∈ X₂, μ₂ y * (green P X₁ y v - if y = v then 1 else 0) := by
                    refine Finset.sum_congr rfl fun y _ => ?_
                    congr 1
                    linarith [green_eq_right hS hI hX₁ y v]
                _ = (∑ y ∈ X₂, μ₂ y * green P X₁ y v) -
                    ∑ y ∈ X₂, μ₂ y * (if y = v then (1 : ℝ) else 0) := by
                    simp_rw [mul_sub, Finset.sum_sub_distrib]
                _ = (∑ y ∈ X₂, μ₂ y * green P X₁ y v) - μ₂ v := by simp [hv2]
            rw [hf_eq, ht_eq]
            simp [π', hv1]
          · have h1 : ∑ u : V, ∑ b : Bool, π' (u, b) * Q (u, b) (v, true) =
                ∑ u : V, π' (u, true) * P u v := by
              simp [Q, liftedP, nextFlag, hv1, hv2]
            rw [h1, hflux_t v]
            have ht_eq : ∑ y ∈ X₂, μ₂ y * ∑ u : V, green P X₁ y u * restrictMat P X₁ u v =
                ∑ y ∈ X₂, μ₂ y * green P X₁ y v := by
              refine Finset.sum_congr rfl fun y hy => ?_
              congr 1
              have hne : y ≠ v := fun h => hv2 (h ▸ hy)
              have := green_eq_right hS hI hX₁ y v
              simp [hne] at this; linarith
            rw [ht_eq]; simp [π', hv1]
    rcases liftedP_stationary_unique_scalar hS hI hX₁ hX₂ hdisj
      hπ.1 (by linarith [hπ.2.1]) hπ.2.2 hπ'_st with ⟨lam, hlam⟩
    have hsum_pos : 0 < ∑ w, π' w := by
      have hsub_le : ∑ x ∈ X₁, μ₁ x ≤ ∑ x ∈ X₁, π' (x, false) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxn2 : x ∉ X₂ := Finset.disjoint_left.mp hdisj hx
        simp only [π', ↓reduceIte, hxn2]
        have hgx : 1 ≤ green P X₂ x x := by
          rw [green_eq_left hS hI hX₂ x x]
          simp only [↓reduceIte]
          have hnn : 0 ≤ ∑ z : V, restrictMat P X₂ x z * green P X₂ z x :=
            Finset.sum_nonneg fun z _ =>
              mul_nonneg (restrictMat_nonneg hS.1 X₂ x z) (green_nonneg hS.1 z x)
          linarith
        calc μ₁ x = μ₁ x * 1 := (mul_one _).symm
          _ ≤ μ₁ x * green P X₂ x x := mul_le_mul_of_nonneg_left hgx (hmut.1 x)
          _ ≤ ∑ z ∈ X₁, μ₁ z * green P X₂ z x :=
              Finset.single_le_sum (fun z _ => mul_nonneg (hmut.1 z) (green_nonneg hS.1 z x)) hx
      have htot_le : ∑ x ∈ X₁, π' (x, false) ≤ ∑ w, π' w := by
        rw [Fintype.sum_prod_type]
        calc ∑ x ∈ X₁, π' (x, false)
            ≤ ∑ x : V, π' (x, false) :=
              Finset.sum_le_univ_sum_of_nonneg fun x => hπ'_nn (x, false)
          _ ≤ ∑ x : V, (π' (x, true) + π' (x, false)) :=
              Finset.sum_le_sum fun x _ => by linarith [hπ'_nn (x, true)]
          _ = ∑ x : V, ∑ b : Bool, π' (x, b) :=
              Finset.sum_congr rfl fun x _ => (Fintype.sum_bool (fun b => π' (x, b))).symm
      linarith [hmut.2.2.1]
    have hlam_pos : 0 < lam := by
      have : ∑ w, π' w = lam * ∑ w, π w := by simp_rw [hlam, ← Finset.mul_sum]
      rw [hπ.2.1, mul_one] at this
      linarith
    have hflux1_eq : ∀ x ∈ X₁, μ₁ x = lam * ∑ u : V, π (u, true) * P u x := by
      intro x hx
      have ht_eq : ∑ u : V, π' (u, true) * P u x = μ₁ x := by
        rw [hflux_t x]
        calc _ = ∑ y ∈ X₂, μ₂ y * green P X₁ y x := by
              refine Finset.sum_congr rfl fun y hy => ?_
              congr 1
              have hne : y ≠ x := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
              have := green_eq_right hS hI hX₁ y x
              simp [hne] at this; linarith
          _ = ∑ y ∈ X₂, μ₂ y * g y x :=
              Finset.sum_congr rfl fun y _ => by rw [hg_eq y x hx]
          _ = μ₁ x := hmut.2.2.2.2.2.2.2 x hx
      rw [← ht_eq]
      simp_rw [fun u => hlam (u, true), mul_assoc, ← Finset.mul_sum]
    have hflux2_eq : ∀ y ∈ X₂, μ₂ y = lam * ∑ u : V, π (u, false) * P u y := by
      intro y hy
      have hf_eq : ∑ u : V, π' (u, false) * P u y = μ₂ y := by
        rw [hflux_f y]
        calc _ = ∑ x ∈ X₁, μ₁ x * green P X₂ x y := by
              refine Finset.sum_congr rfl fun x hx => ?_
              congr 1
              have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
              have := green_eq_right hS hI hX₂ x y
              simp [hne] at this; linarith
          _ = ∑ x ∈ X₁, μ₁ x * h x y :=
              Finset.sum_congr rfl fun x _ => by rw [hh_eq x y hy]
          _ = μ₂ y := hmut.2.2.2.2.2.2.1 y hy
      rw [← hf_eq]
      simp_rw [fun u => hlam (u, false), mul_assoc, ← Finset.mul_sum]
    have hc_eq : lam * ∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x = 1 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl hflux1_eq, hmut.2.2.1]
    have hc_pos : 0 < ∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x := by
      by_contra hc; push Not at hc
      have : lam * ∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hc
      linarith
    have hlam_eq : lam = (∑ x ∈ X₁, ∑ u : V, π (u, true) * P u x)⁻¹ :=
      eq_inv_of_mul_eq_one_left hc_eq
    refine ⟨hc_pos, ?_, ?_⟩
    · intro x hx; rw [hflux1_eq x hx, hlam_eq, inv_mul_eq_div]
    · intro y hy; rw [hflux2_eq y hy, hlam_eq, inv_mul_eq_div]
  have hmut_uniq : ∃! p : (V → ℝ) × (V → ℝ), IsMutualHitting X₁ X₂ h g p.1 p.2 := by
    refine ⟨(μ₁₀, μ₂₀), hmut₀, ?_⟩
    rintro ⟨μ₁, μ₂⟩ hmut
    have h1 := hchar π₀ μ₁ μ₂ hπ₀ hmut
    dsimp only at h1
    have hc_eq : ∑ x ∈ X₁, ∑ u : V, π₀ (u, true) * P u x = c₀ :=
      Finset.sum_congr rfl fun x hx => by simp [hx]
    apply Prod.ext
    · funext x; dsimp only
      by_cases hx : x ∈ X₁
      · rw [h1.2.1 x hx, hc_eq]; simp [μ₁₀, hx]
      · exact (hmut.2.1 x hx).trans (hmut₀.2.1 x hx).symm
    · funext y; dsimp only
      by_cases hy : y ∈ X₂
      · rw [h1.2.2 y hy, hc_eq]; simp [μ₂₀, hy]
      · exact (hmut.2.2.2.2.1 y hy).trans (hmut₀.2.2.2.2.1 y hy).symm
  exact ⟨hmut_uniq, hpi_uniq, hchar⟩

end OMA.P_mo_55789_c2

theorem OMA.solution : type_of% @OMA.S_mo_55789_c2.main :=
  ⟨OMA.P_mo_55789_c2.zmod5_example,
   fun _ _ _ _ _ _ hS hI _ _ hX₂ =>
     OMA.P_mo_55789_c2.hitting_unique_and_stoch hS hI hX₂,
   fun _ _ _ P X₁ X₂ h g hS hI hdisj hX₁ hX₂ hh hg =>
     OMA.P_mo_55789_c2.mutual_hitting_main P X₁ X₂ h g hS hI hdisj hX₁ hX₂ hh hg⟩
