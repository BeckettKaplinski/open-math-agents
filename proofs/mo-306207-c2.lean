import OMAStatements.S_mo_306207_c2

open Matrix OMA.S_mo_306207_c2

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma expansion (k : ℕ) (t : ℝ) (f : Fin n → ℝ)
    (h : G.adjMatrix ℝ *ᵥ f = t • f) (x : Fin n) :
    mass k t f x =
      ∑ y, (Fintype.card {p : G.Walk x y // p.length = k} : ℝ) * f y * f x := by
  have hp : (G.adjMatrix ℝ ^ k) *ᵥ f = t ^ k • f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ' t]
  have count (y : Fin n) : (G.adjMatrix ℝ ^ k) x y =
      (Fintype.card {p : G.Walk x y // p.length = k} : ℝ) :=
    G.adjMatrix_pow_apply_eq_card_walk k x y
  simp_rw [← count]
  rw [← Finset.sum_mul]
  change mass k t f x = ((G.adjMatrix ℝ ^ k) *ᵥ f) x * f x
  rw [hp, Pi.smul_apply, smul_eq_mul, mass]
  ring

private lemma local_iff (B : Matrix (Fin n) (Fin n) ℝ) :
    LocalAction G B ↔ ∀ C : Matrix (Fin n) (Fin n) ℝ,
      Commute (G.adjMatrix ℝ) C → Commute B C := by
  let A := G.adjMatrix ℝ
  have hs : Aᵀ = A := G.isSymm_adjMatrix
  constructor
  · intro h C hc
    have ha : A.IsHermitian := by
      change Aᴴ = A
      simpa using hs
    change B * C = C * B
    apply Matrix.toEuclideanLin.injective
    apply ha.eigenvectorBasis.toBasis.ext
    intro i
    let v := (ha.eigenvectorBasis i).ofLp
    let t : ℝ := ha.eigenvalues i
    have hv : A *ᵥ v = t • v := ha.mulVec_eigenvectorBasis i
    have hw : A *ᵥ (C *ᵥ v) = t • (C *ᵥ v) := by
      rw [mulVec_mulVec, show A * C = C * A from hc.eq, ← mulVec_mulVec, hv, mulVec_smul]
    obtain ⟨s, hs'⟩ := h t
    change WithLp.toLp 2 ((B * C) *ᵥ v) = WithLp.toLp 2 ((C * B) *ᵥ v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, hs' _ hw, hs' _ hv, mulVec_smul]
  · intro h t
    by_cases e : ∃ f : Fin n → ℝ, A *ᵥ f = t • f ∧ ∃ y, f y ≠ 0
    · obtain ⟨f, hf, y, hy⟩ := e
      refine ⟨(f ᵥ* B) y / f y, ?_⟩
      intro g hg
      have hf' : f ᵥ* A = t • f := by
        simpa only [hs] using (vecMul_transpose A f).trans hf
      have hc : A * vecMulVec g f = vecMulVec g f * A := by
        rw [mul_vecMulVec, vecMulVec_mul, hf', show A *ᵥ g = t • g from hg]
        ext i j
        simp [vecMulVec, mul_assoc, mul_left_comm]
      have hb := (h _ hc).eq
      rw [mul_vecMulVec, vecMulVec_mul] at hb
      funext x
      have he : (B *ᵥ g) x * f y = g x * (f ᵥ* B) y :=
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M x y) hb
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hy, he, mul_comm]
    · refine ⟨0, ?_⟩
      intro g hg
      have gz : g = 0 := by
        funext y
        by_contra hy
        exact e ⟨g, hg, y, hy⟩
      simp [gz]

theorem OMA.solution : type_of% @OMA.S_mo_306207_c2.main := by
  intro n d G inst hd
  refine ⟨?_, ?_, local_iff G, ?_⟩
  · intro k t f hf hu
    refine ⟨?_, expansion G k t f hf, ?_⟩
    · simp only [mass, ← Finset.mul_sum, hu, mul_one]
    constructor
    · rintro ⟨w, hw⟩ x hx
      by_contra! he
      exact hx (by rw [← hw]; simp)
    · intro h
      refine ⟨fun x _ => mass k t f x / Fintype.card (Returns G k x), ?_⟩
      intro x
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases hz : mass k t f x = 0
      · simp [hz]
      have := h x hz
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro t f hf hc k x
    simp_rw [fun i => expansion G k (t i) (f i) (hf i) x]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hc]
    simp [Returns]
  · intro t r μ f hn hf hq
    constructor
    · intro x y _
      have he := congrFun hf y
      rw [G.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at he
      unfold transition liftMode
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, he, Finset.sum_const,
        G.card_neighborFinset_eq_degree, hd y, nsmul_eq_mul]
      linear_combination -f y * hq
    · intro hd' hm
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
      have hp : 0 < (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree, hd x]
        exact hd'
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hp
      have ha := (G.mem_neighborFinset x y).mp hy
      by_contra! hz
      have h₁ := hz x y ha
      have h₂ := hz y x ha.symm
      unfold liftMode at h₁ h₂
      apply hm
      apply mul_right_cancel₀ (show f x ≠ 0 from hx)
      linear_combination μ * h₂ - r * h₁
