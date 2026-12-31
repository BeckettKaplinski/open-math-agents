-- corrects: oeis-a231270
import Mathlib

/-!
A231270 (M. F. Hasler), https://oeis.org/A231270 and A227857.
Use American short-scale names without “and”, ignoring punctuation and spaces.
Following review #188122, use the finite vocabulary through centillion
(0 ≤ n < 10^306), with no recursive extension beyond it. The table is a
relation on natural numbers, so rows outside this vocabulary are empty.
-/

namespace OMA.S_oeis_a231270_c2

abbrev Word := List Char

def small (n : ℕ) : Word :=
  ([[],
    ['o', 'n', 'e'],
    ['t', 'w', 'o'],
    ['t', 'h', 'r', 'e', 'e'],
    ['f', 'o', 'u', 'r'],
    ['f', 'i', 'v', 'e'],
    ['s', 'i', 'x'],
    ['s', 'e', 'v', 'e', 'n'],
    ['e', 'i', 'g', 'h', 't'],
    ['n', 'i', 'n', 'e'],
    ['t', 'e', 'n'],
    ['e', 'l', 'e', 'v', 'e', 'n'],
    ['t', 'w', 'e', 'l', 'v', 'e'],
    ['t', 'h', 'i', 'r', 't', 'e', 'e', 'n'],
    ['f', 'o', 'u', 'r', 't', 'e', 'e', 'n'],
    ['f', 'i', 'f', 't', 'e', 'e', 'n'],
    ['s', 'i', 'x', 't', 'e', 'e', 'n'],
    ['s', 'e', 'v', 'e', 'n', 't', 'e', 'e', 'n'],
    ['e', 'i', 'g', 'h', 't', 'e', 'e', 'n'],
    ['n', 'i', 'n', 'e', 't', 'e', 'e', 'n']] : List Word)[n]?.getD []

def tens (n : ℕ) : Word :=
  ([[],
    [],
    ['t', 'w', 'e', 'n', 't', 'y'],
    ['t', 'h', 'i', 'r', 't', 'y'],
    ['f', 'o', 'r', 't', 'y'],
    ['f', 'i', 'f', 't', 'y'],
    ['s', 'i', 'x', 't', 'y'],
    ['s', 'e', 'v', 'e', 'n', 't', 'y'],
    ['e', 'i', 'g', 'h', 't', 'y'],
    ['n', 'i', 'n', 'e', 't', 'y']] : List Word)[n]?.getD []

def scaleStem (n : ℕ) : Word :=
  ([['m'],
    ['b'],
    ['t', 'r'],
    ['q', 'u', 'a', 'd', 'r'],
    ['q', 'u', 'i', 'n', 't'],
    ['s', 'e', 'x', 't'],
    ['s', 'e', 'p', 't'],
    ['o', 'c', 't'],
    ['n', 'o', 'n'],
    ['d', 'e', 'c'],
    ['u', 'n', 'd', 'e', 'c'],
    ['d', 'u', 'o', 'd', 'e', 'c'],
    ['t', 'r', 'e', 'd', 'e', 'c'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'd', 'e', 'c'],
    ['q', 'u', 'i', 'n', 'd', 'e', 'c'],
    ['s', 'e', 'x', 'd', 'e', 'c'],
    ['s', 'e', 'p', 't', 'e', 'n', 'd', 'e', 'c'],
    ['o', 'c', 't', 'o', 'd', 'e', 'c'],
    ['n', 'o', 'v', 'e', 'm', 'd', 'e', 'c'],
    ['v', 'i', 'g', 'i', 'n', 't'],
    ['u', 'n', 'v', 'i', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 'v', 'i', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 'v', 'i', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'v', 'i', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 'v', 'i', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 'v', 'i', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 'v', 'i', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 'v', 'i', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 'v', 'i', 'g', 'i', 'n', 't'],
    ['t', 'r', 'i', 'g', 'i', 'n', 't'],
    ['u', 'n', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 't', 'r', 'i', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['u', 'n', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 'q', 'u', 'a', 'd', 'r', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['u', 'n', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 'q', 'u', 'i', 'n', 'q', 'u', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['u', 'n', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 's', 'e', 'x', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['u', 'n', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 's', 'e', 'p', 't', 'u', 'a', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['u', 'n', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 'o', 'c', 't', 'o', 'g', 'i', 'n', 't'],
    ['n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['u', 'n', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['d', 'u', 'o', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['t', 'r', 'e', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['q', 'u', 'i', 'n', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'x', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['s', 'e', 'p', 't', 'e', 'n', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['o', 'c', 't', 'o', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['n', 'o', 'v', 'e', 'm', 'n', 'o', 'n', 'a', 'g', 'i', 'n', 't'],
    ['c', 'e', 'n', 't']] : List Word)[n]?.getD []

def underHundred (n : ℕ) : Word :=
  if n < 20 then small n else tens (n / 10) ++ small (n % 10)

def chunk (n : ℕ) : Word :=
  if n < 100 then underHundred n
  else small (n / 100) ++ ['h','u','n','d','r','e','d'] ++ underHundred (n % 100)

def scale (i : ℕ) : Word :=
  if i = 0 then [] else if i = 1 then ['t','h','o','u','s','a','n','d']
  else scaleStem (i - 2) ++ ['i','l','l','i','o','n']

/-- Sparse base-1000 digits (place, coefficient), with no repeated place. -/
abbrev Numeral := Finset (ℕ × ℕ)

def valid (s : Numeral) : Prop :=
  Set.InjOn Prod.fst (↑s : Set (ℕ × ℕ)) ∧
  ∀ p ∈ s, p.1 < 102 ∧ 0 < p.2 ∧ p.2 < 1000

def value (s : Numeral) : ℕ := ∑ p ∈ s, p.2 * 1000 ^ p.1

def occurs (s : Numeral) (c : Char) : Prop :=
  (s = ∅ ∧ c ∈ ['z','e','r','o']) ∨
  ∃ p ∈ s, c ∈ chunk p.2 ++ scale p.1

def inRow (r x : ℕ) : Prop :=
  ∃ s t, valid s ∧ valid t ∧ value s = r ∧ value t = x ∧
    ∀ c, occurs s c → ¬ occurs t c

def lastRow : ℕ := 6000000000000000000006006000006

theorem main :
    Set.Finite {p : ℕ × ℕ | inRow p.1 p.2} ∧
    (∀ x, inRow lastRow x ↔ x = 3) ∧
    (∀ r x, lastRow < r → ¬ inRow r x) := by sorry

end OMA.S_oeis_a231270_c2
