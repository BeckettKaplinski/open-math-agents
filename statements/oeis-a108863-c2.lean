-- corrects: oeis-a108863
import Mathlib

/-!
# Dyck paths containing exactly one UUUD (OEIS A108863)

OEIS A108863 counts Dyck paths of semilength `n` (words of length `2 * n` over
`{U, D}` with balanced counts and every prefix having at least as many `U`s as
`D`s) containing exactly one contiguous occurrence of `UUUD`.

The parent statement `oeis-a108863` replaced the Dyck path count with
hand-derived recursions (`short`, `forest`, `a`) without proving that they
count Dyck paths with zero or one occurrence of `UUUD`. This corrected edition
defines `IsDyck` and `countUUUD` directly on `List Bool` (with `true` for `U`
and `false` for `D`), defines `a n` as the cardinality of Dyck paths of
semilength `n` with `countUUUD w = 1`, and states R. J. Mathar's Motzkin
transform conjecture `A * (1 - t)^2 * (1 + t) = t^3 * (1 + t + t^2)` where
`M` is the Motzkin generating function (A001006, satisfying
`M = 1 + X * M + X^2 * M^2`) and `t = X * M`. (Since `1 - t` and `1 + t` have
constant term `1`, this polynomial identity is equivalent coefficient by
coefficient to `A = (t^3 * (1 + t + t^2)) / ((1 - t)^2 * (1 + t))`, the
Motzkin transform of `(0, 0, 0, A001651)`.)

Not covered: Vaclav Kotesovec's recurrence and asymptotic formula.

Source: https://oeis.org/A108863, https://oeis.org/A001006, https://oeis.org/A001651
Credit: @yhay81
-/

namespace OMA.S_oeis_a108863_c2

/-- `IsDyck w` holds when `w` is a Dyck word (`true = U`, `false = D`):
every prefix has at least as many `true`s as `false`s, and the total counts agree. -/
def isBalancedPrefix : ℕ → List Bool → Prop
  | h, [] => h = 0
  | h, true :: rest => isBalancedPrefix (h + 1) rest
  | 0, false :: _ => False
  | h + 1, false :: rest => isBalancedPrefix h rest

def IsDyck (w : List Bool) : Prop := isBalancedPrefix 0 w

/-- Number of contiguous occurrences of `UUUD` (`[true, true, true, false]`). -/
def countUUUD : List Bool → ℕ
  | true :: true :: true :: false :: rest => countUUUD rest + 1
  | _ :: rest => countUUUD rest
  | [] => 0

noncomputable def a (n : ℕ) : ℤ :=
  (Nat.card {w : Fin (2 * n) → Bool //
    IsDyck (List.ofFn w) ∧ countUUUD (List.ofFn w) = 1} : ℤ)

/-- Motzkin numbers A001006. -/
def motzkin : ℕ → ℤ
  | 0 => 1
  | n + 1 => motzkin n + ∑ i : Fin n, motzkin i.val * motzkin (n - 1 - i.val)
termination_by n => n
decreasing_by all_goals omega

noncomputable def M : PowerSeries ℤ := PowerSeries.mk motzkin
noncomputable def t : PowerSeries ℤ := PowerSeries.X * M
noncomputable def A : PowerSeries ℤ := PowerSeries.mk a

theorem main : A * (1 - t) ^ 2 * (1 + t) = t ^ 3 * (1 + t + t ^ 2) := by
  sorry

end OMA.S_oeis_a108863_c2
