-- corrects: oeis-a285964
import Mathlib

/-!
# OEIS A285964 (Clark Kimberling), offset 1
https://oeis.org/A285964 and https://oeis.org/A285963

The substitution 0 ↦ 01, 1 ↦ 10 generates the Thue–Morse word.
In A285963 every 11 becomes a single 0. These pairs cannot overlap since
every aligned two-letter block has complementary letters. In the input
through index k inclusive, zeros (k+1) counts original zeros and pairs k
counts replacements completed so far. The first prefix reaching n output
zeros ends exactly at an original zero or the second letter of a pair.
Its compressed length is the one-based position of the n-th zero.
The conjectured 4/5 is the zero density, so the position ratio is 5/4.
-/

namespace OMA.S_oeis_a285964_c2

def tm (i : ℕ) : Bool :=
  if i = 0 then false else
    if i % 2 = 0 then tm (i / 2) else !(tm (i / 2))
termination_by i
decreasing_by all_goals omega

def zeros : ℕ → ℕ
  | 0 => 0
  | i+1 => zeros i + if tm i then 0 else 1

def pairs : ℕ → ℕ
  | 0 => 0
  | i+1 => pairs i + if tm i && tm (i+1) then 1 else 0

def outputZeros (k : ℕ) := zeros (k+1) + pairs k

noncomputable def endpoint (n : ℕ) := sInf {k : ℕ | n ≤ outputZeros k}

noncomputable def a (n : ℕ) := endpoint n + 1 - pairs (endpoint n)

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
    (nhds (5 / 4)) := by sorry

end OMA.S_oeis_a285964_c2
