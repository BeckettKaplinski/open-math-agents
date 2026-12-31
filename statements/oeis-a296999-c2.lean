-- corrects: oeis-a296999
import Mathlib

/-!
# A296999

在 n × n 点阵中选取四个不同的点，同一行或同一列上不能出现三项等差数列。
正方形的八个对称由交换坐标及分别反转两个坐标得到。
用八个像组成的有限集表示轨道，重复的轨道在取像时合并。
这里的零号项为空点阵的计数。生成函数清除常数项为 1 的分母。

Heinrich Ludwig, OEIS A296999, https://oeis.org/A296999
Colin Barker, 2018-01-21.
-/

namespace OMA.S_oeis_a296999_c2

open Finset PowerSeries
noncomputable section

abbrev Pt := ℕ × ℕ

def grid (n : ℕ) : Finset Pt := range n ×ˢ range n

def rowAP (s : Finset Pt) : Prop :=
  ∃ r x d : ℕ, 0 < d ∧ (x,r) ∈ s ∧ (x+d,r) ∈ s ∧ (x+2*d,r) ∈ s

open Classical in
def placements (n : ℕ) : Finset (Finset Pt) :=
  (powersetCard 4 (grid n)).filter fun s => ¬rowAP s ∧ ¬rowAP (s.image Prod.swap)

def flipCoord (n : ℕ) (b : Bool) (i : ℕ) : ℕ := if b then n - 1 - i else i

def axes (n : ℕ) (b c : Bool) (p : Pt) : Pt :=
  (flipCoord n b p.1, flipCoord n c p.2)

abbrev Motion := Bool × Bool × Bool

def motion (n : ℕ) (m : Motion) (p : Pt) : Pt :=
  axes n m.2.1 m.2.2 (if m.1 then p.swap else p)

def orbitSet (n : ℕ) (s : Finset Pt) : Finset (Finset Pt) :=
  (univ : Finset Motion).image fun m => s.image (motion n m)

def a (n : ℕ) : ℚ := ((placements n).image (orbitSet n)).card

theorem main :
    (PowerSeries.mk a * ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 *
        (1 + X + X ^ 2) ^ 2) =
      X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 +
        12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 +
        33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 +
        2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21)) ∧
    (∀ n : ℕ, 25 ≤ n → a n = 3 * a (n - 1) - a (n - 2) - 4 * a (n - 3) + 4 * a (n - 4) -
      4 * a (n - 5) + 5 * a (n - 6) + a (n - 7) - 5 * a (n - 8) + 6 * a (n - 9) -
      10 * a (n - 10) + 8 * a (n - 11) - 8 * a (n - 13) + 10 * a (n - 14) - 6 * a (n - 15) +
      5 * a (n - 16) - a (n - 17) - 5 * a (n - 18) + 4 * a (n - 19) - 4 * a (n - 20) +
      4 * a (n - 21) + a (n - 22) - 3 * a (n - 23) + a (n - 24)) := by
  sorry

end
end OMA.S_oeis_a296999_c2
