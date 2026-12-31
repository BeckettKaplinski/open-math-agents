-- corrects: mo-467344
import Mathlib

namespace OMA.S_mo_467344_c2

/-!
Online subset sums in the unit-cost RAM model. Entries store the sum and
a pointer to a shared list of selected weights. Returning a pointer, cons,
addition and comparison each take constant time. Lists in a stage denote
the contents of two private FIFO queues (tail enqueue and head dequeue
are unit operations, implementable with linked cells and a tail pointer).
The equations describe abstract queue transitions, not the runtime of
Lean's immutable List.append. States are threaded linearly.

One work unit is a visit to a live stage, including its bounded local
queue and arithmetic operations and the test for a stopped child.
A stopped child is a sentinel. The final unsuccessful call is charged too.
Initialization allocates one cell per input and one seed.
-/

abbrev Entry := ℕ × List ℕ

def addItem (w : ℕ) (x : Entry) : Entry := (w + x.1, w :: x.2)

inductive Machine where
  | stopped
  | seed
  | stage (w : ℕ) (left right : List Entry) (child : Machine)

def start : List ℕ → Machine
  | [] => .seed
  | w :: ws => .stage w [] [] (start ws)

def pop (w : ℕ) (child : Machine) :
    List Entry → List Entry → Option Entry × Machine
  | [], [] => (none, .stopped)
  | x :: xs, [] => (some x, .stage w xs [] child)
  | [], y :: ys => (some y, .stage w [] ys child)
  | x :: xs, y :: ys =>
    if x.1 ≤ y.1 then (some x, .stage w xs (y :: ys) child)
    else (some y, .stage w (x :: xs) ys child)

def tick : Machine → (Option Entry × Machine) × ℕ
  | .stopped => ((none, .stopped), 0)
  | .seed => ((some (0, []), .stopped), 1)
  | .stage w a b m =>
    let t := tick m
    let p := match t.1.1 with
      | none => pop w t.1.2 a b
      | some x => pop w t.1.2 (a ++ [x]) (b ++ [addItem w x])
    (p, t.2 + 1)

inductive Run (delay : ℕ) : Machine → List Entry → ℕ → Prop where
  | done {m k} : tick m = ((none, .stopped), k) → k ≤ delay → Run delay m [] k
  | emit {m k x m' xs c} : tick m = ((some x, m'), k) → k ≤ delay →
      Run delay m' xs c → Run delay m (x :: xs) (k + c)

theorem main : ∀ ws : List ℕ, ws.Nodup → (∀ w ∈ ws, 0 < w) →
    ∃ out cost, Run (ws.length + 1) (start ws) out cost ∧
      cost + (ws.length + 1) ≤ 5 * 2 ^ ws.length ∧
      out.Perm (ws.sublists.map fun s => (s.sum, s)) ∧
      out.Pairwise (fun x y => x.1 ≤ y.1) ∧
      (out.map Prod.snd).Nodup ∧
      (∀ x ∈ out, x.2 ≠ [] → 0 < x.1) := by sorry

end OMA.S_mo_467344_c2
