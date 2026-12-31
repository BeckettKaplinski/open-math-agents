-- corrects: mo-223869
import Mathlib

namespace OMA.S_mo_223869_c2

noncomputable section

abbrev Vec (m : ℕ) := Fin m → ℝ

def payoff {m : ℕ} (c a : Vec m) : ℝ := |∑ j, c j * a j|

def score {m : ℕ} (K : Set (Vec m)) (c : Vec m) : ℝ :=
  sInf (payoff c '' K)

/- 每个坐标向下取整到 1/N 的倍数，把剩余质量放到第一个坐标。 -/
open Classical in
def mesh {m : ℕ} [NeZero m] (N : ℕ) : Finset (Vec m) :=
  let raw := fun k : Fin m → Fin (N+1) => fun j => (k j : ℝ) / N
  let fill := fun v : Vec m => fun j => v j + if j = 0 then 1 - ∑ i, v i else 0
  (Finset.univ.image (fun k => fill (raw k))).filter (· ∈ stdSimplex ℝ (Fin m))

def attained {m : ℕ} (K : Set (Vec m)) : Prop :=
  ∃ c ∈ stdSimplex ℝ (Fin m), (∃ a ∈ K, payoff c a = score K c) ∧
    IsMaxOn (score K) (stdSimplex ℝ (Fin m)) c

/- 对所有有限搜索的最优解给出双侧证书。B 只需界住样本矩阵。 -/
def certified {m : ℕ} [NeZero m] (K S : Set (Vec m)) (δ : ℝ) : Prop :=
  S.Finite ∧ S.Nonempty ∧ S ⊆ K ∧
  ∀ N : ℕ, 0 < N →
    (∃ q ∈ mesh (m := m) N, IsMaxOn (score S) ↑(mesh (m := m) N) q) ∧
    ∀ q ∈ mesh (m := m) N, IsMaxOn (score S) ↑(mesh (m := m) N) q →
      q ∈ stdSimplex ℝ (Fin m) ∧ score S q - δ ≤ score K q ∧
      ∀ B : ℝ, 0 ≤ B → (∀ a ∈ S, ∀ j, |a j| ≤ B) →
        ∀ c ∈ stdSimplex ℝ (Fin m), score K c ≤ score S q + 2 * (m : ℝ) * B / N

/- 在任意紧集上用相对导数和一阶余项控制采样，无需凸性。 -/
def patches {d m : ℕ} (X : Set (Vec d)) (F : Vec d → Vec m)
    (δ : ℝ) (T : Finset (Vec d)) : Prop :=
  (∀ y ∈ T, y ∈ X) ∧ ∀ x ∈ X, ∃ y ∈ T,
    let D := fderivWithin ℝ F X y
    (‖D‖ + 1) * ‖x - y‖ ≤ δ ∧ ‖F x - F y - D (x - y)‖ ≤ ‖x - y‖

theorem main :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin m) ℝ),
      attained (Set.range A) ∧ certified (Set.range A) (Set.range A) 0) ∧
    (∀ (d m : ℕ) [NeZero m] (X : Set (Vec d)), IsCompact X → X.Nonempty →
      ∀ F : Vec d → Vec m, (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F x j) X) →
      attained (F '' X) ∧ ∀ δ : ℝ, 0 < δ →
        (∃ T, patches X F δ T) ∧
        ∀ T, patches X F δ T → certified (F '' X) (F '' (T : Set (Vec d))) δ) := by
  sorry

end
end OMA.S_mo_223869_c2
