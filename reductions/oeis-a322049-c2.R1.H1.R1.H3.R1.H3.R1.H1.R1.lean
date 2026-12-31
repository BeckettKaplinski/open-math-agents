import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
Reduction oeis-a322049-c2.R1.H1.R1.H3.R1.H3.R1.H1.R1
of step oeis-a322049-c2.R1.H1.R1.H3.R1.H3.R1.H1.
Credit: @Zihanbubu
The board and the parent lemma are due to @GuillaumeBAUD-coder
(#399975) and @Valdemar1703 (#406273), with the prior credits there.
The initial-snapshot barrier argument builds on the mark and exterior
cut method of #414198. The polygon, snapshot time and descending
triangular chart here address the diagonal gap.
-/

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1

open OMA.S_oeis_a322049_c2
open OMA.R_oeis_a322049_c2_R1.Corner

/-- Translation on a triangle between two sloping sides.
A large-board birth there descends one scale, stopping before q=64. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let q := (2:ℕ)^k
    64 ≤ q → ∀ a b : ℤ, b ≤ a → b ≤ 2*(q:ℤ) →
      5*(q:ℤ)+4 < 2*a+b → 2*a-b < 3*(q:ℤ) →
      (a+3*(q:ℤ),b+3*(q:ℤ)) ∈ gen (4*q-1) \ gen (4*q-2) →
      128 ≤ q ∧ (a,b) ∈ gen (2*q-1) \ gen (2*q-2)

/-- Absence of fresh seeds in a buffered polygon at one earlier time.
Six extra units cover a complete knight neighbourhood of its boundary. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let q := (2:ℕ)^k
    let t := 3*q+q/2+2
    let w : ℤ := ((q/4:ℕ):ℤ)+6
    64 ≤ q → ∀ x y : ℤ,
      2*(q:ℤ)-w ≤ x → 2*(q:ℤ)-w ≤ y →
      2*x-y ≤ 6*(q:ℤ)+w → 2*y-x ≤ 6*(q:ℤ)+w →
      2*x+y ≤ 14*(q:ℤ)+w → 2*y+x ≤ 14*(q:ℤ)+w →
      (x,y) ∉ gen t \ gen (t-1)

/-- The marks at the same snapshot cut all edges across some contour
in a prescribed collar. The contour can have holes, and no information
about the later evolution or the fresh seeds is assumed here. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let q := (2:ℕ)^k
    let t := 3*q+q/2+2
    let region : ℤ → ℤ × ℤ → Prop := fun w p =>
      2*(q:ℤ)-w ≤ p.1 ∧ 2*(q:ℤ)-w ≤ p.2 ∧
      2*p.1-p.2 ≤ 6*(q:ℤ)+w ∧ 2*p.2-p.1 ≤ 6*(q:ℤ)+w ∧
      2*p.1+p.2 ≤ 14*(q:ℤ)+w ∧ 2*p.2+p.1 ≤ 14*(q:ℤ)+w
    let marked : ℤ × ℤ → Prop := fun p =>
      p ∈ gen t ∨ ∃ d ∈ nbrs p, d ∈ gen (t-1)
    64 ≤ q → ∃ S : Set (ℤ × ℤ),
      (∀ p, region 4 p → p ∈ S) ∧
      (∀ p ∈ S, region ((q/4:ℕ):ℤ) p) ∧
      ∀ p ∈ S, ∀ z ∈ nbrs p, z ∉ S → marked p ∨ marked z

lemma included {i j : ℕ} (h : i ≤ j) : gen i ⊆ gen j := by
  induction j, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ t _ ih => exact Finset.Subset.trans ih (gen_mono t)

lemma avoids_marks {t n : ℕ} (ht : 0 < t) (hn : t < n) {p : ℤ × ℤ}
    (hf : p ∈ gen n \ gen (n-1)) :
    ¬ (p ∈ gen t ∨ ∃ d ∈ nbrs p, d ∈ gen (t-1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  change p ∈ gen (j+2) \ gen (j+1) at hf
  rintro (hp|⟨d,hd,hg⟩)
  · exact (Finset.mem_sdiff.mp hf).2 (included (by omega : t ≤ j+1) hp)
  · have h := parent_new hf (included (by omega : t-1 ≤ j+1) hg) (reverse_step hd)
    exact (Finset.mem_sdiff.mp h).2 (included (by omega : t-1 ≤ j) hg)

/-- The fresh-seed test only needs to include the vertices of S and
their immediate neighbours. The resulting exclusion is permanent. -/
lemma seal_keeps_empty {t : ℕ} (ht : 0 < t) (S : Set (ℤ × ℤ))
    (hs : ∀ p ∈ S, ∀ z : ℤ × ℤ, z=p ∨ z ∈ nbrs p → z ∉ gen t \ gen (t-1))
    (hc : ∀ p ∈ S, ∀ z ∈ nbrs p, z ∉ S →
      (p ∈ gen t ∨ ∃ d ∈ nbrs p, d ∈ gen (t-1)) ∨
      (z ∈ gen t ∨ ∃ d ∈ nbrs z, d ∈ gen (t-1))) :
    ∀ n ≥ t, ∀ p ∈ S, p ∉ gen n \ gen (n-1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun p hp => hs p hp p (Or.inl rfl)
  | succ n hn ih =>
    intro p hp hf
    have h := Finset.mem_sdiff.mp hf
    have e := ((mem_gen_succ n p).mp h.1).resolve_left h.2
    obtain ⟨z,hz,hd⟩ := e.1
    have fr : z ∈ gen n \ gen (n-1) := by
      obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
      exact parent_new (t:=j) hf hz hd
    by_cases inside : z ∈ S
    · exact ih z inside fr
    have hz' := reverse_step hd
    rcases hn.eq_or_lt with hnt|hnt
    · subst n
      exact hs p hp z (Or.inr hz') fr
    rcases hc p hp z hz' inside with a|a
    · exact avoids_marks ht (by omega : t < n+1) hf a
    · exact avoids_marks ht hnt fr a

set_option maxHeartbeats 800000 in
lemma polygon (seeds : H2) (cut : H3) (k : ℕ) :
    let q := (2:ℕ)^k
    64 ≤ q → ∀ x y : ℤ, 2*(q:ℤ) ≤ y → y ≤ x →
      2*x-y < 6*(q:ℤ) → 2*x+y ≤ 14*(q:ℤ)+4 →
      (x,y) ∉ gen (4*q-1) \ gen (4*q-2) := by
  intro q hq x y hy hx hu hl
  let t := 3*q+q/2+2
  have ht : 0 < t := by unfold t; omega
  obtain ⟨S,hi,ho,hcut⟩ := cut k hq
  have hxy : (x,y) ∈ S := by
    apply hi
    change 2*(q:ℤ)-4 ≤ x ∧ 2*(q:ℤ)-4 ≤ y ∧
      2*x-y ≤ 6*(q:ℤ)+4 ∧ 2*y-x ≤ 6*(q:ℤ)+4 ∧
      2*x+y ≤ 14*(q:ℤ)+4 ∧ 2*y+x ≤ 14*(q:ℤ)+4
    omega
  have hs : ∀ p ∈ S, ∀ z : ℤ × ℤ, z=p ∨ z ∈ nbrs p → z ∉ gen t \ gen (t-1) := by
    rintro ⟨a,b⟩ hp ⟨u,v⟩ huv
    have h0 := ho (a,b) hp
    let w : ℤ := ((q/4:ℕ):ℤ)
    change 2*(q:ℤ)-w ≤ a ∧ 2*(q:ℤ)-w ≤ b ∧
      2*a-b ≤ 6*(q:ℤ)+w ∧ 2*b-a ≤ 6*(q:ℤ)+w ∧
      2*a+b ≤ 14*(q:ℤ)+w ∧ 2*b+a ≤ 14*(q:ℤ)+w at h0
    have d : -2 ≤ u-a ∧ u-a ≤ 2 ∧ -2 ≤ v-b ∧ v-b ≤ 2 := by
      rw [mem_nbrs',Prod.mk.injEq] at huv
      dsimp only at huv
      omega
    exact seeds k hq u v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← show 4*q-1-1=4*q-2 by omega]
  exact seal_keeps_empty ht S hs hcut (4*q-1) (by unfold t; omega) (x,y) hxy

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro down seeds cut
  unfold OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1.H1
  intro k
  induction k with
  | zero => intro m h; exact False.elim ((by decide : ¬128 ≤ (2:ℕ)^0) h)
  | succ k ih =>
    intro m hm x y hy hx hd hs hu hf
    let q := (2:ℕ)^k
    have h : m=2*q := pow_succ' _ _
    have hq : 64 ≤ q := by omega
    rw [show 2*m-1=4*q-1 by omega,show 2*m-2=4*q-2 by omega] at hf
    by_cases hlow : 2*x+y ≤ 14*(q:ℤ)+4
    · exact polygon seeds cut k hq x y (by omega) hx (by omega) hlow hf
    let a := x-3*(q:ℤ)
    let b := y-3*(q:ℤ)
    have ha : a+3*(q:ℤ)=x := by simp [a]
    have hb : b+3*(q:ℤ)=y := by simp [b]
    have hp := down k hq a b (by omega) (by omega) (by omega) (by omega)
    rw [ha,hb] at hp
    obtain ⟨hq',hf'⟩ := hp hf
    exact ih hq' a b (by omega) (by omega) (by omega) (by omega) (by omega) hf'

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1
