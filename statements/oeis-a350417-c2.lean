-- corrects: oeis-a350417
import Mathlib

/-!
OEIS A350417 的前五项。每列从底部连续填充，所以完整行数等于最矮列的高度。
-/

namespace OMA.S_oeis_a350417_c2

/-- 在第 x 列开始放一个边长为 s 的正方形。底边必须完全落在等高的 s 列上。 -/
def place (h : List ℕ) (x s : ℕ) : Option (List ℕ) :=
  let base := (h.drop x).take s
  match base with
  | [] => none
  | b :: rest =>
    if base.length == s && rest.all (· == b) then
      some (h.take x ++ List.replicate s (b + s) ++ h.drop (x + s))
    else none

/-- 可以随时停止，也可以任选一个剩余边长和一个起始列继续堆叠。
每次移除所用边长，故初始步数取边长总数即可覆盖所有合法堆叠。 -/
def best (h sizes : List ℕ) : ℕ → ℕ
  | 0 => (h.min?).getD 0
  | k + 1 =>
    sizes.foldl (fun ans s =>
      (List.range h.length).foldl (fun acc x =>
        match place h x s with
        | none => acc
        | some next => max acc (best next (sizes.erase s) k)) ans)
      ((h.min?).getD 0)

/-- 宽度 n，初始每列高零，边长 1 至 n 各有一个。 -/
def a (n : ℕ) : ℕ :=
  best (List.replicate n 0) ((List.range n).map Nat.succ) n

theorem main : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 7 := by sorry

end OMA.S_oeis_a350417_c2
