import OMAReductions.R_oeis_a109875_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A109875

/-!
# Inhomogeneous golden-ratio approximation in two residue classes

The Fibonacci matrix sends (q,r) to (r,q+r). It acts invertibly on pairs
of residues for any modulus, takes (t,φt) to (φt,φ²t), and multiplies
the absolute transverse error by 1/φ. Pull the desired center and residues
back, round once, and push forward until the error is strictly below one.
-/

open Real
open scoped goldenRatio

namespace GoldenWindow

lemma nearest {m : ℕ} (hm : 0 < (m:ℝ)) (a : ℤ) (t : ℝ) :
    ∃ q : ℤ, q ≡ a [ZMOD m] ∧ |(q:ℝ) - t| ≤ (m:ℝ)/2 := by
  let v := (t - a) / (m:ℝ)
  refine ⟨a + m * round v, Int.modEq_iff_dvd.mpr ⟨-round v,by ring⟩,?_⟩
  push_cast
  have hv : (m:ℝ) * v = t - a := mul_div_cancel₀ _ hm.ne'
  rw [show (a:ℝ) + m * (round v : ℝ) - t = (m:ℝ) * ((round v:ℝ) - v) by
    rw [mul_sub,hv]; ring, abs_mul, abs_of_pos hm, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_sub_round v) hm.le]

lemma iterate {m : ℕ} (hm : 0 < (m:ℝ)) (n : ℕ) (a b : ℤ) (t : ℝ) :
    ∃ q r : ℤ, q ≡ a [ZMOD m] ∧ r ≡ b [ZMOD m] ∧
      |(q:ℝ) - t| ≤ φ^n * m/2 ∧ |(r:ℝ) - t*φ| ≤ φ^(n+1) * m/2 ∧
      |(q:ℝ)*φ - r| * φ^n ≤ 3*(m:ℝ)/2 := by
  have hp := goldenRatio_pos
  induction n generalizing a b t with
  | zero =>
    obtain ⟨q,hq,dq⟩ := nearest hm a t
    obtain ⟨r,hr,dr⟩ := nearest hm b (t*φ)
    refine ⟨q,r,hq,hr,by simpa,?_,?_⟩
    · simp only [zero_add,pow_one]
      linarith [mul_le_mul_of_nonneg_right one_lt_goldenRatio.le hm.le]
    · rw [pow_zero,mul_one]
      have qb : |(q:ℝ)*φ - t*φ| ≤ m/2*φ := by
        rw [← sub_mul,abs_mul,abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right dq hp.le
      rw [abs_sub_comm] at dr
      linarith [abs_sub_le ((q:ℝ)*φ) (t*φ) (r:ℝ),
        mul_le_mul_of_nonneg_left goldenRatio_lt_two.le hm.le]
  | succ n ih =>
    obtain ⟨q,r,hq,hr,dq,dr,bound⟩ := ih (b-a) a (t/φ)
    rw [div_mul_cancel₀ _ hp.ne'] at dr
    refine ⟨r,q+r,hr,by simpa using hq.add hr,dr,?_,?_⟩
    · push_cast
      have tt : t/φ + t = t*φ := by
        apply mul_right_cancel₀ hp.ne'
        rw [add_mul,div_mul_cancel₀ _ hp.ne',mul_assoc t φ φ,← sq,goldenRatio_sq]
        ring
      rw [show (q:ℝ)+r - t*φ = ((q:ℝ)-t/φ) + ((r:ℝ)-t) by linarith]
      have inc : φ^(n+1+1) = φ^n + φ^(n+1) := by
        rw [pow_succ,pow_succ, mul_assoc,← sq,goldenRatio_sq]
        ring
      rw [inc]
      exact (abs_add_le _ _).trans (by linarith)
    · push_cast
      rw [pow_succ, mul_comm (φ^n), ← mul_assoc, ← abs_of_pos hp, ← abs_mul]
      rw [abs_of_pos hp]
      have eq : ((r:ℝ)*φ - (q+r))*φ = -((q:ℝ)*φ - r) := by
        nlinarith [congrArg (fun s : ℝ => (r:ℝ)*s) goldenRatio_sq]
      rwa [eq,abs_neg]

end GoldenWindow

theorem OMA.solution : OMA.R_oeis_a109875_R1.H1 := by
  intro m hm a b x hx
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have lo : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨n,upper,lower⟩ := exists_nat_pow_near (show 1 ≤ 3*(m:ℝ)/2 by linarith) one_lt_goldenRatio
  have step : φ^(n+1) < 3*(m:ℝ) := by
    rw [pow_succ]
    linarith [mul_lt_mul_of_pos_left goldenRatio_lt_two (pow_pos goldenRatio_pos n)]
  obtain ⟨q,r,hq,hr,dq,_,bound⟩ := GoldenWindow.iterate pos (n+1) a b (x + 3*(m:ℝ)^2/2)
  have small : |(q:ℝ)*φ - r| < 1 := by
    apply lt_of_mul_lt_mul_right _ (pow_pos goldenRatio_pos (n+1)).le
    rw [one_mul]
    exact bound.trans_lt lower
  rw [abs_le] at dq
  have sz := mul_lt_mul_of_pos_right step pos
  have left : x < (q:ℝ) := by linarith
  have qpos : 0 < (q:ℝ) := hx.trans_lt left
  have qi : 0 < q := by exact_mod_cast qpos
  have ri : 0 ≤ r := by
    have h : (-1:ℝ) < (r:ℝ) := by
      linarith [(abs_lt.mp small).2, mul_pos qpos goldenRatio_pos]
    have e : (-1:ℤ) < r := by exact_mod_cast h
    omega
  lift q to ℕ using qi.le
  lift r to ℕ using ri
  push_cast at left dq small
  exact ⟨q,r,Int.natCast_modEq_iff.mp hq,Int.natCast_modEq_iff.mp hr,left.le,by linarith,small⟩
