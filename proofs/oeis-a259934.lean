import OMAStatements.S_oeis_a259934

/-!
A259934 arithmetic progression statement.
Credit: @ranw27798-ux (with Claude)

From the recurrence, a(k+1) - a(k) = d(a(k+1)) and a(k+2) - a(k+1) = d(a(k+2)).
The progression makes these equal, so a(k+1) + d(a(k+1)) = a(k+2).
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ h k hap
  have h1 : a (k + 1) = a k + OMA.S_oeis_a259934.d (a (k + 1)) := h (k + 1) (by omega)
  have h2 : a (k + 2) = a (k + 1) + OMA.S_oeis_a259934.d (a (k + 2)) := h (k + 2) (by omega)
  have e : OMA.S_oeis_a259934.d (a (k + 2)) = OMA.S_oeis_a259934.d (a (k + 1)) := by omega
  have s : a (k + 1) + OMA.S_oeis_a259934.d (a (k + 1)) = a (k + 2) := by omega
  rw [s, e]
