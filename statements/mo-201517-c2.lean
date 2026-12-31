-- corrects: mo-201517
import Mathlib

/-!
# 有限域加法特征的 t-对称幂与 Gauss 和

原题 https://mathoverflow.net/questions/201517 提问这些对称幂有何数论意义。
这里给出乘法特征展开及其逆向应用。以 X 表示形式变量 t，令 N = q - 1。
对任意非平凡加法特征 ψ，初值和卷积递推只用通常的 Gauss 和就能算出
所有阶的 Mellin 变换。反演公式再给出每个非零域元素处的完整多项式。

反过来，正整数 m 阶变换中 X^(m-1) 的系数乘 m，等于 χ 的所有 m 次根
对应的 Gauss 和之和。若 m 与 N 互素，取 χ = ρ^m 即可恢复单个 Gauss 和，
并得到该系数经此缩放后的模平方。
-/

namespace OMA.S_mo_201517_c2

open Polynomial

/-- 原题在乘法群上的递推。求和下标 k 从零开始，对应原式的 k+1。 -/
noncomputable def symT {F : Type} [Field F] (ψ : AddChar F ℂ) (x : Fˣ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => C ((↑(n + 1) : ℂ)⁻¹) *
      ∑ k : Fin (n + 1), X ^ k.val *
        (C (ψ ((x : F) ^ (k.val + 1))) * symT ψ x (n - k.val))
termination_by n => n

/-- 未归一化的 Mellin 变换，特征的方向与 Mathlib 的 gaussSum 一致。 -/
noncomputable def moment {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (n : ℕ) (χ : MulChar F ℂ) : ℂ[X] :=
  ∑ x : Fˣ, C (χ x) * symT ψ x n

open Classical in
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ), ψ ≠ 1 →
    letI := Fintype.ofFinite (MulChar F ℂ)
    let N : ℂ := Fintype.card Fˣ
    (∀ χ, moment ψ 0 χ = if χ = 1 then C N else 0) ∧
    (∀ (n : ℕ) (x : Fˣ), C N * symT ψ x n =
      ∑ χ : MulChar F ℂ, C (χ⁻¹ x) * moment ψ n χ) ∧
    (∀ (n : ℕ) (χ : MulChar F ℂ), C (N * ↑(n + 1)) * moment ψ (n + 1) χ =
      ∑ k : Fin (n + 1), X ^ k.val *
        ∑ ρ : MulChar F ℂ, C (gaussSum ρ ψ) *
          moment ψ (n - k.val) (χ * (ρ ^ (k.val + 1))⁻¹)) ∧
    (∀ (n : ℕ) (χ : MulChar F ℂ), (↑(n + 1) : ℂ) * (moment ψ (n + 1) χ).coeff n =
      ∑ ρ : MulChar F ℂ, if ρ ^ (n + 1) = χ then gaussSum ρ ψ else 0) ∧
    (∀ n : ℕ, (Fintype.card Fˣ).Coprime (n + 1) → ∀ ρ : MulChar F ℂ,
      let a := (↑(n + 1) : ℂ) * (moment ψ (n + 1) (ρ ^ (n + 1))).coeff n
      a = gaussSum ρ ψ ∧ a * star a = if ρ = 1 then 1 else (Fintype.card F : ℂ)) := by
  sorry

end OMA.S_mo_201517_c2
