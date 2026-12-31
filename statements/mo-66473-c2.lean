-- corrects: mo-66473
import Mathlib

/-!
# 有限交换群非平凡作用下的二阶群上同调

原题 https://mathoverflow.net/questions/66473

给定群表和作用表，计算 H²(G,A) 的初等因子。只需考虑整除
gcd(|G|, |A|) 的素数幂。对每个 n，联立求解 d₂c = 0 和 d₁b = n c，
把解数除以 |A|^|G| 就得到被 n 消去的上同调类数。令 n 依次为
p 的相邻三个幂，取以 p 为底的对数再取负二阶差分，即得循环因子的重数。
算法只用有限方程的解数，不需要构造陪集或选择上同调类的代表。
-/

namespace OMA.S_mo_66473_c2

/-- 可能出现的初等因子以 (素数, 正指数) 编号。 -/
def blocks (N : ℕ) : Finset (ℕ × ℕ) :=
  N.primeFactors.biUnion fun p =>
    (Finset.Icc 1 (N.factorization p)).image fun k => (p, k)

variable (G A : Type) [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
  [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A]

/-- 直接从作用表计算联立方程的解数，并除去一阶上链的数量。 -/
def torsionCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : (G × G → A) × (G → A) =>
    (∀ g h j : G, x.1 (g * h, j) + x.1 (g, h) =
      g • x.1 (h, j) + x.1 (g, h * j)) ∧
    (∀ g h : G, g • x.2 h - x.2 (g * h) + x.2 g = n • x.1 (g, h))).card /
      Fintype.card (G → A)

/-- k ≥ 1 时，给出阶恰为 p^k 的循环因子个数。 -/
def multiplicity (p k : ℕ) : ℕ :=
  let L := fun j : ℕ => Nat.log p (torsionCount G A (p ^ j))
  2 * L k - (L (k - 1) + L (k + 1))

theorem main :
    ∀ (G A : Type) [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
      [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A],
      (∃ (g : G) (a : A), g • a ≠ a) →
      Nonempty (groupCohomology.H2 (Rep.ofDistribMulAction ℤ G A) ≃+
        ((b : ↥(blocks (Nat.gcd (Fintype.card G) (Fintype.card A)))) →
          Fin (multiplicity G A b.val.1 b.val.2) → ZMod (b.val.1 ^ b.val.2))) := by
  sorry

end OMA.S_mo_66473_c2
