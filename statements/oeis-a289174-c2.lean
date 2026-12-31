-- corrects: oeis-a289174
import Mathlib

/-!
Clark Kimberling, https://oeis.org/A289174 and https://oeis.org/A289177.

A289177 has offset zero. Its explicit rules and Mathematica program use
10 -> 011, despite the title's cross-reference to A289165 (10 -> 001).
We give its StringReplace / StringLength program an independent character
implementation. The conjecture compares it with the binary substitution.
-/

namespace OMA.S_oeis_a289174_c2

def substitute : List Bool → List Bool
  | false :: false :: w => [false, false, true, false] ++ substitute w
  | false :: true :: w => [true, false, false] ++ substitute w
  | true :: false :: w => [false, true, true] ++ substitute w
  | true :: true :: w => true :: substitute (true :: w)
  | w => w

def word (n : ℕ) : List Bool := substitute^[n] [false, false]

/-- The scanner stores emitted characters in reverse and at most one pending
character. A failed match emits only the older character. -/
def scan : List Char × Option Char → Char → List Char × Option Char
  | (out, none), c => (out, some c)
  | (out, some '0'), '0' => (['0', '0', '1', '0'].reverse ++ out, none)
  | (out, some '0'), '1' => (['1', '0', '0'].reverse ++ out, none)
  | (out, some '1'), '0' => (['0', '1', '1'].reverse ++ out, none)
  | (out, some a), c => (a :: out, some c)

def replacePairs (s : String) : String :=
  let (out, pending) := s.toList.foldl scan ([], none)
  String.ofList (out.reverse ++ pending.toList)

def a289177 (n : ℕ) : ℕ := (replacePairs^[n] (String.ofList ['0', '0'])).length

theorem main : ∀ n : ℕ,
    (word n).count false + (word n).count true = a289177 n := by sorry

end OMA.S_oeis_a289174_c2
