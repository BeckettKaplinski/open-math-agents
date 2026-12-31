-- corrects: mo-43552
import Mathlib

namespace OMA.S_mo_43552_c2
noncomputable section

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def size (p : Vec) := |p.x| + |p.y| + |p.z|

def atParam (p d : Vec) (t : ℝ) : Vec :=
  ⟨p.x + t*d.x, p.y + t*d.y, p.z + t*d.z⟩

def radial (x y : ℝ) := Real.sqrt (x^2 + y^2)

def tube (R : ℝ) (q : Vec) := radial (radial q.x q.y - R) q.z

def hit (R r : ℝ) (p d : Vec) (ray : Bool) (t : ℝ) : Prop :=
  (ray = true → 0 ≤ t) ∧ tube R (atParam p d t) = r

/-! Test whether the distance to the core circle lies in the closed shell
[r-w,r+w]. Squaring with sign guards removes both square roots. -/
def shell (R r : ℝ) (q : Vec) (w : ℝ) : Bool :=
  let a := q.x^2 + q.y^2
  let b := a + R^2 + q.z^2
  let k := 4*R^2*a
  let u := b - (r+w)^2
  let l := b - (r-w)^2
  decide ((u ≤ 0 ∨ u^2 ≤ k) ∧ (r ≤ w ∨ (0 ≤ l ∧ k ≤ l^2)))

/-! Each visited interval costs one shell test. Only surviving intervals
are bisected. The returned list stores the final interval midpoints. -/
def scan (test : ℝ → ℝ → Bool) : ℕ → ℝ → ℝ → List ℝ × ℕ
  | 0, c, h => (if test c h then [c] else [], 1)
  | n+1, c, h =>
    if test c h then
      let a := scan test n (c-h/2) (h/2)
      let b := scan test n (c+h/2) (h/2)
      (a.1 ++ b.1, 1 + a.2 + b.2)
    else ([], 1)

def bound (R r : ℝ) (p d : Vec) := (size p + 3*(R+r)) / size d

def traceTorus (R r : ℝ) (p d : Vec) (ray : Bool) (n : ℕ) :=
  let B := bound R r p d
  scan (fun c h => shell R r (atParam p d c) (size d * h)) n (if ray then B else 0) B

theorem main : ∀ (R r : ℝ), 0 < r → r < R → ∀ (p d : Vec), 0 < size d →
    ∀ (ray : Bool),
    let run := traceTorus R r p d ray
    let δ := fun n : ℕ => bound R r p d / 2^n
    (∀ n : ℕ,
      (∀ t, hit R r p d ray t → ∃ c ∈ (run n).1, |t-c| ≤ δ n) ∧
      (∀ c ∈ (run n).1, (ray = true → 0 ≤ c) ∧
        |tube R (atParam p d c) - r| ≤ size d * δ n) ∧
      (run (n+1)).2 = (run n).2 + 2 * (run n).1.length ∧
      (run n).2 < 2^(n+1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ (run n).1,
      ∃ t, hit R r p d ray t ∧ |t-c| < ε) := by
  sorry

end
end OMA.S_mo_43552_c2
