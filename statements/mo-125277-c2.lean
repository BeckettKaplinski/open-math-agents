-- corrects: mo-125277
import Mathlib

namespace OMA.S_mo_125277_c2

/-!
对任意互异非零实节点（例如 1 到 n+1），一次性在实对称矩阵
diag(d) + xₖ B 上取行列式和所需的上三角伴随矩阵元素。
节点处允许奇异。每个参数只需形成 n+1 个重心因子，分母可共享，
每个所选元素再作一次长度 n+1 的标量求和和一次除法。
这里验证精确算术下的算法，不给出浮点舍入误差保证。
-/

open Matrix
noncomputable section
variable {n : ℕ}

def affine (A B : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  z • B.map Complex.ofReal + A.map Complex.ofReal

def pencil (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :=
  affine (diagonal d) B (t * Complex.I)

def samples (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :=
  x k • B + diagonal d

def detTable (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n+1) → ℝ) (k : Fin (n+1)) : ℝ :=
  (samples d B x k).det

def entryTable (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n+1) → ℝ) (i j : Fin n) (k : Fin (n+1)) : ℝ :=
  (samples d B x k).adjugate (min i j) (max i j)

def weights (x : Fin (n+1) → ℝ) :=
  Lagrange.nodalWeight Finset.univ (fun k => (x k : ℂ))

def query (x : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ)
    (t : ℝ) (data : Fin (n+1) → ℝ) : ℂ :=
  ∑ k, w k * ((t : ℂ) * Complex.I - (x k : ℂ))⁻¹ * (data k : ℂ)

theorem main : ∀ (n : ℕ) (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    B.IsSymm → ∀ x : Fin (n+1) → ℝ, Function.Injective x → (∀ k, x k ≠ 0) →
    ∀ t : ℝ, let q := query x (weights x) t (detTable d B x)
             (q = 0 ↔ (pencil d B t).det = 0) ∧
             (q ≠ 0 → ∀ i j, (pencil d B t)⁻¹ i j =
               query x (weights x) t (entryTable d B x i j) / q) := by sorry

end
end OMA.S_mo_125277_c2
