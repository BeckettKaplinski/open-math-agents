-- corrects: mo-135036
import Mathlib

namespace OMA.S_mo_135036_c2

/-!
MathOverflow 135036 编辑版的一个充分条件。允许所有系数依赖空间，
扩散矩阵无需按半正定序递增。代价是在每个下方正交区域内，
当解非负时，空间一、二阶导数的绝对值之和至多随解的值线性增长。
这个条件允许解在负方向无界，例如指数增长。
-/

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def partialX {n : ℕ} (g : Space n → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

noncomputable def spatialSize {n : ℕ} (g : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, ((∑ j, |partialX (partialX g j) i x|) + |partialX g i x|)

noncomputable def spatialOp {n : ℕ} (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (c : ℝ) (g : Space n → ℝ) (x : Space n) : ℝ :=
  (∑ i, ((∑ j, a i j * partialX (partialX g j) i x) + b i * partialX g i x)) + c * g x

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (T : ℝ), 0 < T →
    ∀ (a : ℝ → Space n → Fin n → Fin n → ℝ) (b : ℝ → Space n → Fin n → ℝ)
      (c u f : ℝ → Space n → ℝ),
    (∀ g ∈ ({(fun p : ℝ × Space n => c p.1 p.2)} ∪
      Set.range (fun i (p : ℝ × Space n) => b p.1 p.2 i) ∪
      Set.range (fun ij : Fin n × Fin n => fun (p : ℝ × Space n) => a p.1 p.2 ij.1 ij.2)),
      ContinuousOn g (Set.Ioo 0 T ×ˢ Set.univ)) →
    (∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Ioo 0 T, ∀ x,
      (∀ i j, |a t x i j| ≤ B) ∧ (∀ i, |b t x i| ≤ B) ∧ |c t x| ≤ B) →
    (∃ μ : ℝ, 0 < μ ∧ ∀ t ∈ Set.Ioo 0 T, ∀ x (v : Space n),
      μ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a t x i j * v i * v j) →
    (∀ x, ContinuousOn (fun s => u s x) (Set.Ico 0 T) ∧
      ContinuousOn (fun s => f s x) (Set.Ico 0 T)) →
    (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (u t) ∧ ∀ x,
      HasDerivAt (fun s => u s x) (spatialOp (a t x) (b t x) (c t x) (u t) x - f t x) t) →
    (∀ t ∈ Set.Ioo 0 T, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → -ε ≤ u t x) →
    Monotone (u 0) →
    (∀ t ∈ Set.Ioo 0 T, Antitone (f t)) →
    (∀ t ∈ Set.Ioo 0 T, ConvexOn ℝ Set.univ (u t)) →
    (∀ y : Space n, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Ioo 0 T, ∀ x ≤ y, 0 ≤ u t x →
      spatialSize (u t) x ≤ K * (1 + u t x)) →
    ∀ t ∈ Set.Ioo 0 T, Monotone (u t) := by sorry

end OMA.S_mo_135036_c2
