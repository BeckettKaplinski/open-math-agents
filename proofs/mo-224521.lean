import OMAStatements.S_mo_224521
import Mathlib
open OMA.S_mo_224521
-- Everything is transported to complex norms; the power bound is the mean value inequality on a disk, and both series use one summand lemma.

noncomputable def C (z : QComplex) : ℂ := ⟨z.re, z.im⟩
@[simp] lemma A : C qcOne = 1 ∧ ∀ z, (qcNormSq z : ℝ) = ‖C z‖ ^ 2 ∧ ∀ w, C (qcAdd z w) = C z + C w ∧ C (qcSub z w) = C z - C w ∧ C (qcMul z w) = C z * C w := by
  simp [Complex.ext_iff, C, qcAdd, qcSub, qcMul, qcOne, Complex.sq_norm, Complex.normSq_apply, qcNormSq]
@[simp] lemma B z n : C (qcPow z n) = C z ^ n := by
  induction n <;> simp_all [qcPow, pow_succ]
lemma H {z r} (h : 0 ≤ r) : qcNormSq z ≤ r * r ↔ ‖C z‖ ≤ r := by
  simp (disch := positivity) [← Rat.cast_le (K := ℝ), ← sq, pow_le_pow_iff_left₀]
variable {D : QComplex → Prop} {f g : QComplex → QComplex} {L K M T : ℚ}
@[simp] lemma U z w (m : ℕ) : qcNormSq (qcSub z w) * ((m : ℚ) * m) ≤ 1 ↔ ‖C z - C w‖ * m ≤ 1 := by
  simp (disch := positivity) [← Rat.cast_le (K := ℝ), ← sq, ← mul_pow, pow_le_one_iff_of_nonneg]
lemma V : IsLipschitzOn D f L ↔ 0 ≤ L ∧ ∀ z w, D z → D w →
      ‖C (f z) - C (f w)‖ ≤ L * ‖C z - C w‖ :=
  and_congr_right fun h => by
    simp (disch := positivity) [← Rat.cast_le (K := ℝ), ← sq, ← mul_pow, pow_le_pow_iff_left₀]
lemma W {l : ℕ} (h : IsLipschitzOn D f l) : IsLipschitzOn D f l ∧ HasUniformModulus D f (lipModulus l) := ⟨h, fun k z w a b t => by
  have := (V.1 h).2 z w a b
  simp only [U, lipModulus] at *
  push_cast at *
  nlinarith [norm_nonneg (C z - C w)]⟩
lemma S {a} (F : IsLipschitzOn D f L) (G : IsLipschitzOn D g M) (k : 0 ≤ K) (A : qcNormSq a ≤ K * K)
    (t : L + K * M ≤ T) : IsLipschitzOn D (fun z => qcAdd (f z) (qcMul a (g z))) T := by
  rw [V] at *
  rw [H k] at A
  have t : (L + K * M : ℝ) ≤ T := mod_cast t
  refine ⟨by linarith [mul_nonneg k G.1], fun z w x y => ?_⟩
  simp only [_root_.A, add_sub_add_comm, ← mul_sub]
  grw [norm_add_le, norm_mul, A, F.2 z w x y, G.2 z w x y, ← t]
  linarith
lemma Z {a} {B : ℕ → ℚ} {R : ℚ} {N : ℕ}
    (r : 0 ≤ R) (h : ∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) (t : polyLipBound B R N ≤ T) :
    IsLipschitzOn (closedDisk R) (evalPoly a N) T := by
  induction N generalizing T with
  | zero => simp_all [V, evalPoly, polyLipBound]; intros; positivity
  | succ n i =>
    have ⟨p, q⟩ := h n (by simp)
    refine S (i (fun i _ => h i (by omega)) le_rfl) (V.2 ⟨by positivity, fun z w a b => ?_⟩) p q (M := n * R ^ (n-1)) (by rw [polyLipBound] at t; linarith)
    simp only [closedDisk, H r] at a b
    simpa using (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := (· ^ n)) (C := n * R ^ (n-1)) (fun _ _ => by fun_prop) (fun x _ => by simp at *; gcongr) (by simpa) (by simpa)
lemma Y (f : ℚ → ℚ) (m j : ℕ) : IsGreatest ((fun i : ℕ => f (i / m)) '' .Iic j) (gridMax f m j) := by
  induction j with
  | zero => simp [gridMax, IsGreatest, upperBounds]
  | succ j i => 
    rw [gridMax, max_comm, ← Order.succ_eq_add_one, Order.Iic_succ, Set.image_insert_eq]; exact i.insert _
lemma Q n : polyLipBound (fun n => 1 / natFact n) 1 (n+1) + 2 / natFact n ≤ 3 := by
  induction n with
  | zero => norm_num [polyLipBound, natFact]
  | succ n i =>
    have : 0 < natFact n := by clear i; induction n <;> simp_all [natFact]
    cases n with
    | zero => norm_num [polyLipBound, natFact]
    | succ n =>
      grw [polyLipBound, ← i, add_assoc, natFact]
      simp
      field_simp
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_224521.main := by
  refine ⟨⟨fun _ _ _ h => (W h).2, ?_, ?_, ?_⟩, fun _ _ _ _ r h => Z r h le_rfl, ?_, ⟨fun n => ?_, ?_⟩, ?_⟩
  · simp only [HasUniformModulus, U, A, sumModulus]
    intro D f g h l F G k z w a b t
    have := F (2*k+1) z w a b (by grw [← t, ← le_max_left])
    have := G (2*k+1) z w a b (by grw [← t, ← le_max_right])
    push_cast at *
    grw [add_sub_add_comm, norm_add_le]
    linarith
  · exact fun D E f g h l H F G k z w a b t => G k _ _ (H z a) (H w b) (F (l k) z w a b t)
  · intro D f g m h l F G
    simp only [HasUniformModulus, U, A, mulModulus]
    intro I J k z w a b t
    have := I (2*m*(k+1)) z w a b (by grw [← t, ← le_max_left])
    have := J (2*m*(k+1)) z w a b (by grw [← t, ← le_max_right])
    have F := (H (by simp)).1 (F z a)
    have G := (H (by simp)).1 (G w b)
    push_cast at *
    rw [show C (f z) * C (g z) - C (f w) * C (g w) =
      C (f z) * (C (g z) - C (g w)) + C (g w) * (C (f z) - C (f w)) by ring]
    grw [norm_add_le, norm_mul, norm_mul, F, G]
    linarith [norm_nonneg (C (f z) - C (f w)), norm_nonneg (C (g z) - C (g w))]
  · simp only [HasUniformModulus, U]
    intro D f s r h H S k z w a b t
    have := S (r k) (3*k+2) z w a b t
    have := H k z a
    have := H k w b
    grw [norm_sub_le_norm_sub_add_norm_sub _ (C (s (r k) z)), norm_sub_le_norm_sub_add_norm_sub (C (s (r k) z)) (C (s (r k) w)), norm_sub_rev _ (C (f w))]
    push_cast at *
    linarith
  · exact W (l := 3) (Z (B := fun n => 1 / natFact n) zero_le_one (fun i _ => ⟨by positivity, by simp [qcNormSq, qcOfRat]⟩) (by
      cases n with
      | zero => simp [polyLipBound]
      | succ n => exact (le_add_of_nonneg_right (by positivity)).trans (Q n)))
  · intro D a p B N F G
    have (T : ℚ) (t : 2 * B - 2 * B / (N + 1) ≤ T) : IsLipschitzOn D (dirichletPartial a p N) T := by
      induction N generalizing T with
      | zero => simp_all [V, dirichletPartial]; intros; positivity
      | succ n i => 
        refine S (i (fun i a _ => F i a (by omega)) (fun i a _ => G i a (by omega)) _ le_rfl) (G _ (by simp) le_rfl) (by simp) (F _ (by simp) le_rfl) (t.trans' ?_)
        push_cast
        field_simp
        nlinarith
    exact W (this _ (by simp; positivity))
  · intro f h F
    refine ⟨fun k => ?_, fun k x a b => ?_⟩
    · obtain ⟨⟨i, c, e⟩, _⟩ := Y f (h k + 1) (h k + 1)
      exact ⟨_, by positivity, div_le_one_of_le₀ (Nat.cast_le.2 c) (by positivity), e⟩
    · have c := Nat.floor_le (by positivity : 0 ≤ x * (h k + 1 : ℕ))
      have d := Nat.lt_floor_add_one (x * (h k + 1 : ℕ))
      have e := (Y f (h k + 1) (h k + 1)).2 ⟨⌊x * (h k + 1 : ℕ)⌋₊, Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) b), rfl⟩
      grw [approxSup, ← e, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      dsimp only
      generalize ⌊x * (h k + 1 : ℕ)⌋₊ = i at *
      have g := (div_le_iff₀ (by positivity)).2 c
      have := F k x (i / (h k + 1 : ℕ)) a b (by positivity) (g.trans b) (by
        field_simp
        nlinarith)
      nlinarith
