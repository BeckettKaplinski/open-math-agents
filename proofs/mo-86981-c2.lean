import OMAStatements.S_mo_86981_c2
open OMA.S_mo_86981_c2
open scoped RealInnerProductSpace

private lemma coefficients {a b c u v w : ℝ} (huv : u < v) (hvw : v < w)
    (hu : a + u*b + u^2*c = 0) (hv : a + v*b + v^2*c = 0)
    (hw : a + w*b + w^2*c = 0) : a = 0 ∧ c = 0 := by
  have hd := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv.ne)
    (sub_ne_zero.mpr (huv.trans hvw).ne)) (sub_ne_zero.mpr hvw.ne)
  constructor
  · apply (mul_eq_zero.mp (show (u-v)*(u-w)*(v-w)*a = 0 by
      linear_combination v*w*(v-w)*hu + w*u*(w-u)*hv + u*v*(u-v)*hw)).resolve_left hd
  · apply (mul_eq_zero.mp (show (u-v)*(u-w)*(v-w)*c = 0 by
      linear_combination (v-w)*hu + (w-u)*hv + (u-v)*hw)).resolve_left hd

variable {n : ℕ}

private lemma diagonal (P : Plane n) (x : Ambient n) :
    reading P x = ⟪P.val.starProjection x, x⟫ :=
  (P.val.re_inner_starProjection_eq_normSq x).symm

private lemma expandReading (P : Plane n) (x y : Ambient n) (t : ℝ) :
    reading P (x + t • y) = reading P x + t * (2 * ⟪P.val.starProjection x, y⟫)
      + t^2 * reading P y := by
  simp only [diagonal, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x (P.val.starProjection y),
    ← P.val.inner_starProjection_left_eq_right x y]
  ring

private lemma onLine (P Q : Plane n) (x y : Ambient n) (s : Set ℕ) (hs : s.Infinite)
    (h : ∀ k ∈ s, reading P (x + (k : ℝ) • y) = reading Q (x + (k : ℝ) • y)) :
    reading P x = reading Q x ∧ reading P y = reading Q y := by
  have e (k : ℕ) (hk : k ∈ s) :
      reading P x - reading Q x + (k : ℝ) *
        (2 * ⟪P.val.starProjection x, y⟫ - 2 * ⟪Q.val.starProjection x, y⟫) +
        (k : ℝ)^2 * (reading P y - reading Q y) = 0 := by
    have eq := h k hk
    rw [expandReading, expandReading] at eq
    linear_combination eq
  obtain ⟨u, hu⟩ := hs.nonempty
  obtain ⟨v, hv, huv⟩ := hs.exists_gt u
  obtain ⟨w, hw, hvw⟩ := hs.exists_gt v
  obtain ⟨ha, hc⟩ := coefficients (Nat.cast_lt.mpr huv) (Nat.cast_lt.mpr hvw)
    (e u hu) (e v hv) (e w hw)
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hc⟩

private lemma uniformMatch (Γ : Submodule ℤ (Ambient n)) (P Q : Fin n → Plane n)
    (s : Finset (Equiv.Perm (Fin n)))
    (h : ∀ x ∈ Γ, ∃ σ ∈ s, ∀ i, reading (P i) x = reading (Q (σ i)) x) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ Γ, ∀ i, reading (P i) x = reading (Q (σ i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨σ, hσ, _⟩ := h 0 Γ.zero_mem; simp at hσ
  | @insert τ s _ ih =>
    by_cases good : ∀ y ∈ Γ, ∀ i, reading (P i) y = reading (Q (τ i)) y
    · exact ⟨τ, good⟩
    push Not at good
    obtain ⟨y, hy, j, hj⟩ := good
    apply ih
    intro x hx
    have cover (k : ℕ) := h (x + (k : ℝ) • y) (by
      rw [Nat.cast_smul_eq_nsmul]; exact Γ.add_mem hx (Γ.nsmul_mem hy k))
    choose f hf he using cover
    obtain ⟨σ, hσ⟩ := Finite.exists_infinite_fiber f
    have inf : (f ⁻¹' {σ}).Infinite := Set.infinite_coe_iff.mp hσ
    have both (i : Fin n) := onLine (P i) (Q (σ i)) x y _ inf (by
      intro k hk
      change f k = σ at hk
      rw [← hk]
      exact he k i)
    obtain ⟨k, hk⟩ := inf.nonempty
    change f k = σ at hk
    have hm := hf k
    rw [hk, Finset.mem_insert] at hm
    refine ⟨σ, hm.resolve_left ?_, fun i => (both i).1⟩
    rintro rfl
    exact hj (both j).2

private lemma recover (Γ : Submodule ℤ (Ambient n)) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (P Q : Plane n) (h : ∀ x ∈ Γ, reading P x = reading Q x) :
    P = Q := by
  have span : Submodule.span ℝ (Γ : Set (Ambient n)) = ⊤ := IsZLattice.span_top
  have maps : P.val.starProjection.toLinearMap = Q.val.starProjection.toLinearMap := by
    apply LinearMap.ext_on span
    intro x hx
    change P.val.starProjection x = Q.val.starProjection x
    apply ext_inner_right ℝ
    intro y
    have hy : y ∈ Submodule.span ℝ (Γ : Set (Ambient n)) := by rw [span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have e := h (x + (1 : ℝ) • y) (by rw [one_smul]; exact Γ.add_mem hx hy)
      rw [expandReading, expandReading, h x hx, h y hy] at e
      linarith
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, inner_add_right, ha, hb]
    | smul r a _ ha => rw [real_inner_smul_right, real_inner_smul_right, ha]
  apply Subtype.ext
  ext x
  have e : P.val.starProjection x = Q.val.starProjection x := LinearMap.congr_fun maps x
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, e]

theorem OMA.solution : type_of% @OMA.S_mo_86981_c2.main := by
  intro n Γ _ _ P Q
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := uniformMatch Γ P Q Finset.univ (by
      intro x hx
      obtain ⟨τ, ht⟩ := h x hx
      exact ⟨τ, Finset.mem_univ _, ht⟩)
    exact ⟨σ, fun i => recover Γ _ _ (fun x hx => hσ x hx i)⟩
  · rintro ⟨σ, hσ⟩ x _
    exact ⟨σ, fun i => congrArg (fun R => reading R x) (hσ i)⟩
