import OMAStatements.S_mo_512004
import Mathlib
-- Credit: @pankajarm

-- Idea: coefficient functions embed into iterated power series, which gives the ring laws; elements of the maximal ideal
-- vanish in all degrees below n, so products vanish below 2n; multiplying by a monomial shifts the coefficients.
open OMA.S_mo_512004 Finset PowerSeries

variable {n : ℕ} {f g : FPS2}

noncomputable def E (f : FPS2) : PowerSeries (PowerSeries ℚ) := mk fun i => mk fun j => f (i, j)

lemma I : E f = E g ↔ f = g :=
  ⟨fun h => funext fun ⟨i, j⟩ => by simpa [E] using congrArg (coeff j <| coeff i ·) h, congrArg E⟩

lemma M : E (fpsMul f g) = E f * E g := by
  ext
  simp [E, fpsMul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma N (i j : ℕ) (p) : fpsMul (fpsMonom i j) f p = if i ≤ p.1 ∧ j ≤ p.2 then f (p.1 - i, p.2 - j) else 0 := by
  simp [fpsMul, fpsMonom, ite_and, sum_ite_irrel]

lemma V (h : InMaxIdeal n f) {a b : ℕ} (k : a + b < n) : f (a, b) = 0 := by
  by_contra c
  have := Nat.eq_zero_of_dvd_of_lt (not_not.1 (mt (h.1 a b) c)) k
  simp_all [InMaxIdeal]

lemma G {r : ℕ} (h : 1 ≤ n) (k : r ≤ n) : InMaxIdeal n (veroneseGen n r) :=
  ⟨fun i j d => if_neg fun ⟨a, b⟩ => by simp_all, if_neg (by omega)⟩

lemma K {r s t u : ℕ} (a : r ≤ n) (b : s ≤ n) (c : t ≤ n) (d : u ≤ n) (e : r + s = t + u) :
    fpsMul (veroneseGen n r) (veroneseGen n s) = fpsMul (veroneseGen n t) (veroneseGen n u) := by
  ext
  simp [veroneseGen, N, fpsMonom, ← ite_and]
  grind

lemma L (h : InMaxIdealSq n f) (i j : ℕ) (k : i + j < 2 * n) : f (i, j) = 0 := by
  obtain ⟨_, g, h, a, b, rfl⟩ := h
  refine sum_eq_zero fun x _ => sum_eq_zero fun c l => sum_eq_zero fun d m => ?_
  simp at l m
  by_cases e : c + d < n
  · simp [V (a x) e]
  · simp [V (b x) (show i - c + (j - d) < n by omega)]

lemma D (l : 1 ≤ n) (h : InVeroneseRing n f) (k : ∀ i j, i + j < 2 * n → f (i, j) = 0) : ∃ g h, InMaxIdeal n g ∧ InMaxIdeal n h ∧
    f = fpsAdd (fpsMul (veroneseGen n 0) g) (fpsMul (veroneseGen n n) h) := by
  refine ⟨fun p => f (p.1 + n, p.2), fun p => if p.1 < n then f (p.1, p.2 + n) else 0,
    ⟨fun i j d => h _ _ (by rwa [add_right_comm, Nat.dvd_add_self_right]), k _ _ (by simp; omega)⟩,
    ⟨fun i j d => ?_, by simpa using fun _ => k 0 n (by omega)⟩, ?_⟩
  · simp
    exact fun _ => h _ _ (by rwa [← add_assoc, Nat.dvd_add_self_right])
  · ext ⟨i, j⟩
    simp [fpsAdd, veroneseGen, N]
    grind

lemma Q (l : 1 ≤ n) (h : InVeroneseRing n f) : InMaxIdealSq n f ↔ ∀ i j, i + j < 2 * n → f (i, j) = 0 := by
  refine ⟨L, fun k => ?_⟩
  obtain ⟨a, b, c, d, rfl⟩ := D l h k
  exact ⟨2, ![veroneseGen n 0, veroneseGen n n], ![a, b], by simp [Fin.forall_fin_two, G l], by simp [Fin.forall_fin_two, c, d], by ext; simp [fpsAdd]⟩

theorem OMA.solution : type_of% @OMA.S_mo_512004.main := by
  refine ⟨fun n h => ⟨fun m a k => ?_, fun i j k => ?_, fun m => ⟨by omega, fun i j k => ⟨⟨j, by omega⟩, by simp; omega, fun r h => Fin.ext h.2⟩⟩⟩,
    ⟨?_, ?_, ?_, ?_, fun n => ⟨fun _ _ _ => rfl, fun i j h => if_neg fun ⟨a, b⟩ => by simp_all, fun f g a b => ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩⟩,
      fun f i j h => by simp at h⟩, fun _ _ _ _ _ => K, K (by simp) (by simp) (by simp) (by simp) rfl, fun n h f k => ⟨Q h k, D h k⟩,
    fun n h => ⟨fun _ _ => rfl, fun _ _ => rfl, fun v => ⟨⟨fun i j d => ?_, ?_⟩, ?_⟩, fun f k => ?_, by omega⟩,
    fun n k a b => ⟨Nat.add_le_add_left (Nat.mul_pos b a) 2, by simp⟩⟩
  · simp [chartToExp, expToChart, k, Nat.mul_div_cancel m h]
  · simp [chartToExp, expToChart, Nat.div_mul_cancel k]
  · simp [← I, M, mul_assoc]
  · simp [← I, M, mul_comm]
  · intro
    ext
    exact (N 0 0 _).trans (by simp)
  · intros
    ext
    simp [fpsMul, fpsAdd, mul_add, sum_add_distrib]
  · simp [fpsAdd, a i j h, b i j h]
  · simp [fpsNeg, a i j h]
  · refine sum_eq_zero fun c l => sum_eq_zero fun d m => ?_
    simp at l m
    by_cases e : n ∣ c + d
    · simp [b _ _ (by rwa [← Nat.dvd_add_right e, show c + d + (i - c + (j - d)) = i + j by omega])]
    · simp [a _ _ e]
  · exact sum_eq_zero fun r _ => by simp [fpsSmul, (G h r.is_le).1 i j d]
  · exact sum_eq_zero fun r _ => by simp [fpsSmul, (G h r.is_le).2]
  · ext r
    simp [degNMap, degNSection, fpsSmul, veroneseGen, fpsMonom, Fin.val_inj]
    rw [sum_eq_single r] <;> grind
  · rw [Q h k.1]
    refine ⟨fun l i j m => ?_, fun l => funext fun r => l _ _ (by omega)⟩
    rcases lt_trichotomy (i + j) n with e | e | e
    · exact V k e
    · simpa [degNMap, ← e] using congrFun l ⟨j, by omega⟩
    · exact k.1 _ _ (Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (by omega) (by omega))
