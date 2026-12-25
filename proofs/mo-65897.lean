import OMAStatements.S_mo_65897
import Mathlib
-- Problem: mo-65897
-- Upstream: https://mathoverflow.net/questions/65897
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Cardinal OMA.S_mo_65897 AddCircle

lemma R {k : ℕ} (h : 1 ≤ k) : Module.rank ℚ (Fin k → ℝ) = 𝔠 := by
  simp [Real.rank_rat_real, nat_mul_continuum (Nat.one_le_iff_ne_zero.1 h)]

abbrev C := AddCircle (1 : ℝ)

-- the circle absorbs a real vector space: move 1 to (1, 0) by a rational-linear isomorphism
lemma S (k : ℕ) : Nonempty (C ≃+ C × (Fin k → ℝ)) := by
  have ⟨f⟩ : Nonempty (ℝ ≃ₗ[ℚ] ℝ × (Fin k → ℝ)) := nonempty_linearEquiv_of_rank_eq (by
    rw [rank_prod', Real.rank_rat_real]
    cases k
    · simp
    · rw [R (by omega)]
      simp)
  have ⟨g, hg⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) (x := f 1) (y := (1, 0)) (by simp) (by simp)
  let e := f.toAddEquiv.trans g.toLinearEquiv.toAddEquiv
  have he : e 1 = (1, 0) := hg
  let q := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).prodMap (.id (Fin k → ℝ))
  let p := q.comp e.toAddMonoidHom
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ?_).trans (QuotientAddGroup.quotientKerEquivOfSurjective p ?_)⟩
  · refine le_antisymm (AddSubgroup.zmultiples_le_of_mem ((congrArg q he).trans (by simp [q]))) fun x h => ?_
    have ⟨h, h'⟩ := Prod.ext_iff.1 h
    have ⟨k, h⟩ := (AddCircle.coe_eq_zero_iff _).1 h
    exact ⟨k, e.injective (by
      simp only [map_zsmul, he]
      exact Prod.ext h ((smul_zero k).trans h'.symm))⟩
  · exact ((QuotientAddGroup.mk'_surjective _).prodMap Function.surjective_id).comp e.surjective

lemma T {n k : ℕ} (h : 1 ≤ n) : Nonempty ((Fin n → C) ≃+ AbelianLieGroup n k) := by
  obtain _ | n := n
  · omega
  have ⟨e⟩ := S k
  let s := (Fin.consLinearEquiv ℤ fun _ : Fin (n + 1) => C).symm.toAddEquiv.trans .prodComm
  exact ⟨s.trans (((AddEquiv.refl _).prodCongr e).trans (AddEquiv.prodAssoc.symm.trans (s.symm.prodCongr (.refl _))))⟩

lemma N (n k : ℕ) : Nat.card {x : AbelianLieGroup n k // x + x = 0} = 2 ^ n := by
  let t : C := (1 / 2 : ℝ)
  have ht : t ≠ 0 := by
    intro h
    have ⟨n, h⟩ := (AddCircle.coe_eq_zero_iff _).1 h
    rw [zsmul_one] at h
    have : (n * 2 : ℝ) = 1 := by linarith
    norm_cast at this
    omega
  have h2 : t + t = 0 := by
    rw [← AddCircle.coe_add]
    norm_num
  have H (x : C) (h : x + x = 0) : x = 0 ∨ x = t := by
    have ⟨m, hm, h⟩ := (AddCircle.nsmul_eq_zero_iff two_pos).1 ((two_nsmul x).trans h)
    interval_cases m <;> simp_all [t]
  classical
  refine (Nat.card_congr (.ofBijective (fun x => {i | x.1.1 i = 0}) ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ h => ?_, fun s => ⟨⟨(fun i => if i ∈ s then 0 else t, 0), ?_⟩, ?_⟩⟩)).trans (by simp : Nat.card (Set (Fin n)) = _)
  · simp [ht]
  · ext i
    · have := H _ congr($hx.1 i)
      have := H _ congr($hy.1 i)
      have := Set.ext_iff.1 h i
      simp at this
      grind
    · have := congr($hx.2 i)
      have := congr($hy.2 i)
      simp at *
      linarith
  · ext i
    · by_cases i ∈ s <;> simp_all
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_65897.main := by
  have r {m n} (hm : 1 ≤ m) (hn : 1 ≤ n) : Nonempty ((Fin m → ℝ) ≃+ (Fin n → ℝ)) :=
    (nonempty_linearEquiv_of_rank_eq ((R hm).trans (R hn).symm)).map (·.toAddEquiv)
  refine ⟨fun _ _ => r, N, fun n k hn hk => ⟨T hn, ⟨fun e => ?_⟩⟩, fun n k m l h h' => ⟨fun ⟨e⟩ => ?_, ?_⟩⟩
  · have : Nonempty (Fin k) := ⟨0, hk⟩
    exact not_compactSpace_iff.2 inferInstance e.compactSpace
  · have := Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun x => x + x = 0) (q := fun x => x + x = 0) fun x => by simp [← map_add])
    simpa [N] using this
  · rintro rfl
    obtain _ | n := n
    · exact (r (by omega) (by omega)).map fun e => AddEquiv.uniqueProd.trans (e.trans AddEquiv.uniqueProd.symm)
    · have ⟨e⟩ := T (k := k) (Nat.succ_pos n)
      exact (T (Nat.succ_pos n)).map e.symm.trans
