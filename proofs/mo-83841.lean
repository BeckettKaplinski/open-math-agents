import OMAStatements.S_mo_83841

-- Problem: mo-83841
-- Upstream: https://mathoverflow.net/questions/83841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- Everything is read off coefficientwise: four simp lemmas compute the coefficients of sums, monomials, shifts and
-- of the matrix action, and a nilpotent 2x2 matrix has square zero by Cayley-Hamilton.
open OMA.S_mo_83841

lemma ex {x y : W} (h : ∀ n, coeffVec x n = coeffVec y n) : x = y := by
  ext i n
  exact congrFun (h n) i

@[simp] lemma cp (x y n) : coeffVec (x + y) n = coeffVec x n + coeffVec y n := rfl
@[simp] lemma cn (x y n) : coeffVec (x - y) n = coeffVec x n - coeffVec y n := rfl
@[simp] lemma cm (m n u) : coeffVec (monomial m u) n = if n = m then u else 0 := by
  ext
  simp [coeffVec, monomial, HahnSeries.coeff_single]
  split <;> simp_all
@[simp] lemma cs (m n x) : coeffVec (shift m x) n = coeffVec x (n - m) := by
  ext
  simp [coeffVec, shift, HahnSeries.coeff_single_mul]
@[simp] lemma ca (A x n) : coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
  ext
  simp [coeffVec, act, Matrix.mulVec, dotProduct]

theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  have s : standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) := by
    ext x
    refine ⟨fun h => ⟨fun i => .mk fun n => (x i).coeff n, ?_⟩, ?_⟩
    · ext i n
      simp [PowerSeries.coeff_coe]
      split
      · exact (congrFun (h n ‹_›) i).symm
      · simp_all [abs_of_nonneg]
    · rintro ⟨y, rfl⟩ n h
      ext
      simp [coeffVec, PowerSeries.coeff_coe, h]
  refine ⟨s, ?_, fun x h u => ⟨fun k => ?_, fun k n m => ?_⟩, fun u => ⟨fun n h => ?_, by simp⟩, fun x h n m => ?_, fun u => by simp [quotientT], fun A h => ?_⟩
  · ext x
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨y, k⟩ := s.subset (fun n m => by simpa using h _ (by omega) : shift 1 x ∈ standardLattice)
      exact ⟨y, ex fun n => by simp [show (fun i => (y i : K)) = _ from k]⟩
    · rintro ⟨y, rfl⟩ n h
      simpa using s.superset ⟨y, rfl⟩ (n + 1) (by omega)
  · simpa [sub_eq_zero] using k (-1)
  · simp
    grind [h n]
  · simp; omega
  · simp
    exact h _ (by omega)
  have q := Matrix.aeval_self_charpoly A
  simp [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero, pow_two] at q
  have v (u) : A.mulVec (A.mulVec u) = 0 := by simp [q, -Matrix.mulVec_fin_two]
  have g x : x ∈ graphLattice A ↔ (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
          coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
    constructor
    · rintro ⟨u, w, h, rfl⟩
      exact ⟨fun n m => by simp [h n (by omega)]; grind, by simp [h (-1), h (-2), -Matrix.mulVec_fin_two]⟩
    · rintro ⟨h, k⟩
      refine ⟨coeffVec x (-1), _, fun n m => ?_, sub_eq_iff_eq_add.1 (sub_eq_iff_eq_add.1 rfl)⟩
      simp [-Matrix.mulVec_fin_two]
      grind
  have i x : loop (-A) (loop A x) = x ∧ loop A (loop (-A) x) = x := by
    constructor <;> exact ex fun n => by simp [loop, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, q, -Matrix.mulVec_fin_two]
  have t k x : ambientTerm A k x = shift (-1) (act A x) := by
    have (n : ℤ) : A.mulVec (coeffVec (ambientPower A x k) n) = A.mulVec (coeffVec x (n - k)) := by
      induction k generalizing n <;> simp_all [ambientPower, -Matrix.mulVec_fin_two, Matrix.mulVec_add, sub_sub, add_comm]
    exact ex fun n => by simp [ambientTerm, this, -Matrix.mulVec_fin_two]; ring_nf
  refine ⟨?_, fun x => by simp [Matrix.add_mulVec, Matrix.smul_mulVec, -Matrix.mulVec_fin_two]; rfl, i, g, fun x m => ?_, fun u => ⟨by simp [graphTerm], fun k => ?_⟩, t, fun u j m => ?_⟩
  · ext x
    rw [g]
    constructor
    · rintro ⟨h, k⟩
      refine ⟨loop (-A) x, fun n m => ?_, (i x).2⟩
      simp [loop, Matrix.neg_mulVec, -Matrix.mulVec_fin_two]
      grind [Matrix.mulVec_zero, h n, h (n+1)]
    · rintro ⟨y, h, rfl⟩
      exact ⟨fun n m => by simp [loop, h n (by omega), h (n+1) (by omega)], by simp [loop, h (-2), Matrix.mulVec_add, q, -Matrix.mulVec_fin_two]⟩
  · rw [g] at *
    simp [m.2, q, -Matrix.mulVec_fin_two]
    exact ⟨fun n h => m.1 _ (by omega), m.1 _ (by omega)⟩
  · ext
    simp [graphTerm, pow_succ', ← mul_assoc, q, monomial]
  · have k : coeffVec (shift (-1) (act A (monomial 0 u))) (-1) j = A.mulVec u j := by simp
    simp only [coeffVec] at k
    simpa [t, k, summable_const_iff, -Matrix.mulVec_fin_two]
