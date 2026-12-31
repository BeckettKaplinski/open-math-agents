import OMAStatements.S_arxiv_2210_14023_c2

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
open Matrix Filter Topology

section Sec1_Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mrpow (A : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ := CFC.rpow A y

private lemma eigenvalues₀_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card ι)) : 0 ≤ hA.isHermitian.eigenvalues₀ i := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  have h := hA.eigenvalues_nonneg (e.symm i)
  have heq : hA.isHermitian.eigenvalues (e.symm i) = hA.isHermitian.eigenvalues₀ i := by
    change hA.isHermitian.eigenvalues₀ (e (e.symm i)) = hA.isHermitian.eigenvalues₀ i
    simp
  rwa [heq] at h

private lemma star_mulVec_dot {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (x : β → ℂ) (y : α → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Aᴴ *ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq ι] in
private lemma euc_inner_eq (x y : EuclideanSpace ℂ ι) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq ι] in
private lemma euc_norm_sq_eq (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = (star x.ofLp ⬝ᵥ x.ofLp).re := by
  have h : (inner ℂ x x : ℂ) = ((‖x‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  have hre := congrArg Complex.re h
  rw [euc_inner_eq] at hre
  simpa [sq] using hre.symm

omit [DecidableEq ι] in
private lemma dot_self_nonneg (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have h := euc_norm_sq_eq (WithLp.toLp 2 x)
  rw [← h]; positivity

omit [DecidableEq ι] in
private lemma dot_self_eq_zero_iff (x : ι → ℂ) : (star x ⬝ᵥ x).re = 0 ↔ x = 0 := by
  have h := euc_norm_sq_eq (WithLp.toLp 2 x)
  rw [← h, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h0 => congrArg WithLp.ofLp h0, fun h0 => by ext i; exact congrFun h0 i⟩

private lemma unitary_mul_ct (U : unitary (Matrix ι ι ℂ)) :
    (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self U

private lemma unitary_ct_mul (U : unitary (Matrix ι ι ℂ)) :
    (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self U

private lemma unitary_of_ct_mul_eq_one {U : Matrix ι ι ℂ} (h : Uᴴ * U = 1) :
    U ∈ unitary (Matrix ι ι ℂ) :=
  ⟨by simpa [Matrix.star_eq_conjTranspose] using h,
   by simpa [Matrix.star_eq_conjTranspose] using (mul_eq_one_comm.mp h)⟩

private lemma star_dot_mulVec_conj {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (x : α → ℂ) (y : β → ℂ) :
    star x ⬝ᵥ A *ᵥ y = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dot_mul_conj_same {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℂ) (A : Matrix β β ℂ) (x : α → ℂ) :
    star x ⬝ᵥ (B * A * Bᴴ) *ᵥ x = star (Bᴴ *ᵥ x) ⬝ᵥ A *ᵥ (Bᴴ *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      star_dot_mulVec_conj]

private lemma posSemidef_conj_unitary {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (U : unitary (Matrix ι ι ℂ)) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).PosSemidef :=
  hA.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)

private lemma posDef_conj_unitary {A : Matrix ι ι ℂ} (hA : A.PosDef)
    (U : unitary (Matrix ι ι ℂ)) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_conj_unitary hA.posSemidef U).1, fun x hx => ?_⟩
  have hy : (U : Matrix ι ι ℂ)ᴴ *ᵥ x ≠ 0 := by
    intro h0; apply hx
    have := congrArg ((U : Matrix ι ι ℂ) *ᵥ ·) h0
    simpa [Matrix.mulVec_mulVec, unitary_mul_ct] using this
  rw [dot_mul_conj_same]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy

private lemma posDef_conj_posDef {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A * B * A).PosDef := by
  have h0 : Aᴴ = A := hA.1
  have h1 : (A * B * Aᴴ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hB.posSemidef.mul_mul_conjTranspose_same A).1, fun x hx => ?_⟩
    have hy : Aᴴ *ᵥ x ≠ 0 := by
      rw [h0]; intro h; apply hx
      exact Matrix.mulVec_injective_of_isUnit hA.isUnit (by simpa using h)
    rw [dot_mul_conj_same]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hy
  rwa [h0] at h1

private lemma spectral_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  exact h

private lemma antitone_eq_of_map_eq {m : ℕ} (f g : Fin m → ℝ) (hf : Antitone f) (hg : Antitone g)
    (hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  have hlf : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (Fin.le_iff_val_le_val.mpr hij.le)
  have hlg : (List.ofFn g).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hg (Fin.le_iff_val_le_val.mpr hij.le)
  have hof : ∀ h : Fin m → ℝ, (↑(List.ofFn h) : Multiset ℝ) = Multiset.map h Finset.univ.val := by
    intro h
    have heq : (List.finRange m).map h = List.ofFn h := by
      apply List.ext_getElem <;> simp
    rw [← heq]
    exact (Multiset.map_coe h (List.finRange m)).symm
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, hof f, hof g, hm]
  have hlist : List.ofFn f = List.ofFn g :=
    List.Perm.eq_of_pairwise' hlf hlg hperm
  funext i
  have := congrArg (fun l => l[i.val]?) hlist
  simpa [List.getElem?_ofFn, i.isLt] using this

private lemma multiset_map_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → γ) :
    Multiset.map (f ∘ e) Finset.univ.val = Multiset.map f Finset.univ.val := by
  rw [← Multiset.map_map]
  congr 1
  have := Finset.map_univ_equiv e
  exact congrArg Finset.val this

private lemma multiset_eigs_eq_eigs0 {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map hA.eigenvalues₀ Finset.univ.val :=
  multiset_map_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm hA.eigenvalues₀

private lemma posSemidef_eigs0_eq_of_charpoly {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hc : Fintype.card α = Fintype.card β)
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hcp : A.charpoly = B.charpoly) :
    ∀ i : Fin (Fintype.card α), hA.isHermitian.eigenvalues₀ i =
      hB.isHermitian.eigenvalues₀ (i.cast hc) := by
  have hr : Multiset.map (Complex.ofReal ∘ hA.isHermitian.eigenvalues) Finset.univ.val =
      Multiset.map (Complex.ofReal ∘ hB.isHermitian.eigenvalues) Finset.univ.val := by
    have h1 := hA.isHermitian.roots_charpoly_eq_eigenvalues
    have h2 := hB.isHermitian.roots_charpoly_eq_eigenvalues
    rw [hcp] at h1
    exact h1.symm.trans h2
  have hre := congrArg (Multiset.map Complex.re) hr
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  rw [multiset_eigs_eq_eigs0 hA.isHermitian, multiset_eigs_eq_eigs0 hB.isHermitian] at hre
  have hmg : Multiset.map (fun i : Fin (Fintype.card α) => hB.isHermitian.eigenvalues₀ (i.cast hc))
      Finset.univ.val = Multiset.map hB.isHermitian.eigenvalues₀ Finset.univ.val :=
    multiset_map_equiv (finCongr hc) hB.isHermitian.eigenvalues₀
  exact congrFun (antitone_eq_of_map_eq _ _ hA.isHermitian.eigenvalues₀_antitone
    (fun a b hab => hB.isHermitian.eigenvalues₀_antitone hab) (hre.trans hmg.symm))

private lemma posSemidef_eigs0_conj_unitary {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (U : unitary (Matrix ι ι ℂ)) :
    (posSemidef_conj_unitary hA U).isHermitian.eigenvalues₀ = hA.isHermitian.eigenvalues₀ := by
  funext i
  refine posSemidef_eigs0_eq_of_charpoly rfl (posSemidef_conj_unitary hA U) hA ?_ i
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul, one_mul]

private lemma cfc_eq_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hA.cfc_eq]
  change Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)) = _
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma mrpow_eq_spectral {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (y : ℝ) :
    mrpow A y = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  change A ^ y = _
  rw [CFC.rpow_eq_cfc_real hA.nonneg, cfc_eq_spectral hA.isHermitian]

/-- Basis-independent spectral formula: if `A = U * diag(d) * Uᴴ` with `d ≥ 0`, then
`mrpow A y = U * diag(d^y) * Uᴴ` (6-line intertwiner proof, zero `StarAlgHom.map_cfc`!). -/
private lemma mrpow_eq_conj_diagonal {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (U : unitary (Matrix ι ι ℂ)) (d : ι → ℝ)
    (heq : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ)
    (y : ℝ) :
    mrpow A y = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((d i ^ y : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  rw [mrpow_eq_spectral hA y]
  set Um : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)
  set Vm : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set P : Matrix ι ι ℂ := Umᴴ * Vm
  have hcomm : Matrix.diagonal (fun i => (d i : ℂ)) * P =
      P * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    have h1 := heq.symm.trans (spectral_eq hA.isHermitian)
    have h2 := congrArg (fun M => Umᴴ * M * Vm) h1
    calc Matrix.diagonal (fun i => (d i : ℂ)) * P
        = Umᴴ * (Um * Matrix.diagonal (fun i => (d i : ℂ)) * Umᴴ) * Vm := by
            simp only [P, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Umᴴ Um, unitary_ct_mul, one_mul]
      _ = Umᴴ * (Vm * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Vmᴴ) * Vm := h2
      _ = P * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
            simp only [P, Matrix.mul_assoc]
            rw [unitary_ct_mul hA.isHermitian.eigenvectorUnitary, mul_one]
  have hcomm_f : Matrix.diagonal (fun i => ((d i ^ y : ℝ) : ℂ)) * P =
      P * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ)) := by
    ext i j
    have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hp : P i j = 0
    · simp [hp]
    · have hdeq : d i = hA.isHermitian.eigenvalues j := by
        have hce : (d i : ℂ) = (hA.isHermitian.eigenvalues j : ℂ) :=
          mul_right_cancel₀ hp (by simpa [mul_comm] using hij)
        exact_mod_cast hce
      rw [hdeq, mul_comm]
  calc Vm * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ)) * Vmᴴ
      = Um * (P * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ))) * Vmᴴ := by
          have hUm : Um * P = Vm := by
            dsimp [P]; rw [← Matrix.mul_assoc Um Umᴴ, unitary_mul_ct U, one_mul]
          rw [← Matrix.mul_assoc Um P, hUm]
    _ = Um * (Matrix.diagonal (fun i => ((d i ^ y : ℝ) : ℂ)) * P) * Vmᴴ := by rw [← hcomm_f]
    _ = Um * Matrix.diagonal (fun i => ((d i ^ y : ℝ) : ℂ)) * Umᴴ := by
          dsimp [P]; simp only [Matrix.mul_assoc]
          rw [unitary_mul_ct hA.isHermitian.eigenvectorUnitary, mul_one]

private lemma mrpow_conj_unitary {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (U : unitary (Matrix ι ι ℂ)) (y : ℝ) :
    mrpow ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) y =
      (U : Matrix ι ι ℂ) * mrpow A y * (U : Matrix ι ι ℂ)ᴴ := by
  have hsp : (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ =
      ((U * hA.isHermitian.eigenvectorUnitary : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
      ((U * hA.isHermitian.eigenvectorUnitary : unitary (Matrix ι ι ℂ)) : Matrix ι ι ℂ)ᴴ := by
    have h0 := spectral_eq hA.isHermitian
    calc (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ
        = (U : Matrix ι ι ℂ) *
          ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ)ᴴ := by
            rw [← h0]
      _ = _ := by simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]
  rw [mrpow_eq_conj_diagonal (posSemidef_conj_unitary hA U)
      (U * hA.isHermitian.eigenvectorUnitary) hA.isHermitian.eigenvalues hsp y,
      mrpow_eq_spectral hA y]
  simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]

private lemma mrpow_diagonal (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (y : ℝ) :
    mrpow (Matrix.diagonal (fun i => (d i : ℂ))) y =
      Matrix.diagonal (fun i => ((d i ^ y : ℝ) : ℂ)) := by
  have hD : (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast hd i
  simpa using mrpow_eq_conj_diagonal hD 1 d (by simp) y

private lemma posDef_iff_eigs_pos {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i, 0 < hA.eigenvalues i := by
  constructor
  · intro hp i
    have hne : (hA.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have h1 := hA.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hA.eigenvectorBasis i‖ = 0 := by
        rw [← sq_eq_zero_iff, euc_norm_sq_eq, h0]; simp
      linarith
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hp).2 hne
    rw [hA.eigenvalues_eq i]
    exact (Complex.lt_def.mp hpos).1
  · intro hpos
    rw [spectral_eq hA]
    refine posDef_conj_unitary ?_ _
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast hpos i

private lemma mrpow_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ℝ) : (mrpow A x).PosDef := by
  rw [mrpow_eq_spectral hA.posSemidef]
  refine posDef_conj_unitary ?_ _
  rw [Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast Real.rpow_pos_of_pos ((posDef_iff_eigs_pos hA.1).mp hA i) x

private lemma mrpow_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ℝ) :
    (mrpow A x).PosSemidef := by
  rw [mrpow_eq_spectral hA]
  refine posSemidef_conj_unitary ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast Real.rpow_nonneg (hA.eigenvalues_nonneg i) x

private lemma mrpow_add {A : Matrix ι ι ℂ} (hA : A.PosDef) (x y : ℝ) :
    mrpow A (x + y) = mrpow A x * mrpow A y :=
  CFC.rpow_add hA.isUnit

private lemma mrpow_mul {A : Matrix ι ι ℂ} (hA : A.PosDef) (x y : ℝ) :
    mrpow (mrpow A x) y = mrpow A (x * y) := by
  rw [mrpow_eq_conj_diagonal (mrpow_posDef hA x).posSemidef
      hA.isHermitian.eigenvectorUnitary
      (fun i => (hA.isHermitian.eigenvalues i) ^ x)
      (mrpow_eq_spectral hA.posSemidef x) y,
      mrpow_eq_spectral hA.posSemidef (x * y)]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; congr 1
    exact (Real.rpow_mul (hA.posSemidef.eigenvalues_nonneg i) x y).symm
  · simp [hij]

private lemma mrpow_one {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : mrpow A 1 = A :=
  CFC.rpow_one A hA.nonneg

private lemma mrpow_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : mrpow A 0 = 1 :=
  CFC.rpow_zero A hA.nonneg

private lemma mrpow_two {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : mrpow A 2 = A ^ 2 := by
  unfold mrpow
  have h := CFC.rpow_natCast A 2 hA.nonneg
  simpa using h

private lemma mrpow_half_eq_sqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    mrpow A (1 / 2 : ℝ) = CFC.sqrt A := by
  have hsq : mrpow A (1 / 2 : ℝ) * mrpow A (1 / 2 : ℝ) = A := by
    rw [mrpow_eq_spectral hA]
    set U := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    set D := Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    have hU : Uᴴ * U = 1 := unitary_ct_mul _
    calc U * D * Uᴴ * (U * D * Uᴴ) = U * (D * (Uᴴ * U) * D) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU, mul_one]
      _ = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
            dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]; congr 1
              rw [← Real.rpow_add' (hA.eigenvalues_nonneg i) (by norm_num)]; norm_num
            · simp [hij]
      _ = A := (spectral_eq hA.isHermitian).symm
  exact (CFC.sqrt_unique hsq (mrpow_posSemidef hA _).nonneg).symm

private lemma mrpow_neg_one_eq_inv {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    mrpow A (-1 : ℝ) = A⁻¹ := by
  have hm : mrpow A (-1 : ℝ) * A = 1 := by
    calc mrpow A (-1 : ℝ) * A = mrpow A (-1 : ℝ) * mrpow A (1 : ℝ) := by rw [mrpow_one hA.posSemidef]
      _ = mrpow A ((-1 : ℝ) + 1) := (mrpow_add hA (-1) 1).symm
      _ = 1 := by rw [neg_add_cancel, mrpow_zero hA.posSemidef]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  calc mrpow A (-1 : ℝ) = mrpow A (-1 : ℝ) * (A * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv A hdet, mul_one]
    _ = (mrpow A (-1 : ℝ) * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = A⁻¹ := by rw [hm, one_mul]

private lemma mrpow_eigs0 {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {y : ℝ} (hy : 0 ≤ y)
    (i : Fin (Fintype.card ι)) :
    (mrpow_posSemidef hA y).isHermitian.eigenvalues₀ i = (hA.isHermitian.eigenvalues₀ i) ^ y := by
  have heq := mrpow_eq_spectral hA y
  have hcp : (mrpow A y).charpoly =
      (Matrix.diagonal (fun j => (((hA.isHermitian.eigenvalues j) ^ y : ℝ) : ℂ))).charpoly := by
    rw [heq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul, one_mul]
  have hr : Multiset.map (Complex.ofReal ∘ (mrpow_posSemidef hA y).isHermitian.eigenvalues)
      Finset.univ.val =
      Multiset.map (fun j : ι => (((hA.isHermitian.eigenvalues j) ^ y : ℝ) : ℂ)) Finset.univ.val := by
    have h1 := (mrpow_posSemidef hA y).isHermitian.roots_charpoly_eq_eigenvalues
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · simpa using h1.symm
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hre := congrArg (Multiset.map Complex.re) hr
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  rw [multiset_eigs_eq_eigs0 (mrpow_posSemidef hA y).isHermitian] at hre
  have hme : Multiset.map (fun j : ι => (hA.isHermitian.eigenvalues j) ^ y) Finset.univ.val =
      Multiset.map (fun j : Fin (Fintype.card ι) => (hA.isHermitian.eigenvalues₀ j) ^ y)
        Finset.univ.val :=
    multiset_map_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
      (fun j => (hA.isHermitian.eigenvalues₀ j) ^ y)
  have hanti : Antitone (fun j : Fin (Fintype.card ι) => (hA.isHermitian.eigenvalues₀ j) ^ y) :=
    fun a b hab => Real.rpow_le_rpow (eigenvalues₀_nonneg hA b)
      (hA.isHermitian.eigenvalues₀_antitone hab) hy
  exact congrFun (antitone_eq_of_map_eq _ _ (mrpow_posSemidef hA y).isHermitian.eigenvalues₀_antitone
    hanti (hre.trans hme)) i

private lemma continuous_mrpow_exp {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Continuous (fun y : ℝ => mrpow A y) := by
  have heq : (fun y : ℝ => mrpow A y) = fun y =>
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := funext (mrpow_eq_spectral hA.posSemidef)
  rw [heq]
  have hd : Continuous (fun y : ℝ =>
      Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · subst hij
      have hp := (posDef_iff_eigs_pos hA.1).mp hA i
      have hc : Continuous (fun y : ℝ => Complex.ofReal ((hA.isHermitian.eigenvalues i) ^ y)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.rpow continuous_id fun _ => Or.inl hp.ne')
      simpa using hc
    · simpa [hij] using continuous_const
  exact (continuous_const.mul hd).mul continuous_const

private lemma lemma_2_3 (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ U ∈ unitary (Matrix ι ι ℂ),
      OMA.S_arxiv_2210_14023_c2.geometricMean A B = CFC.sqrt A * U * CFC.sqrt B := by
  set P := CFC.sqrt A
  set Q := CFC.sqrt B
  have hP_pos : P.PosDef := by
    rw [show P = mrpow A (1 / 2 : ℝ) from (mrpow_half_eq_sqrt hA.posSemidef).symm]
    exact mrpow_posDef hA _
  have hQ_pos : Q.PosDef := by
    rw [show Q = mrpow B (1 / 2 : ℝ) from (mrpow_half_eq_sqrt hB.posSemidef).symm]
    exact mrpow_posDef hB _
  have hP_sq : P * P = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hQ_sq : Q * Q = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pos.isUnit
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_pos.isUnit
  have hM_arg : (P⁻¹ * B * P⁻¹).PosDef := posDef_conj_posDef hP_pos.inv hB
  set M := CFC.sqrt (P⁻¹ * B * P⁻¹)
  have hM_pos : M.PosDef := by
    rw [show M = mrpow (P⁻¹ * B * P⁻¹) (1 / 2 : ℝ) from (mrpow_half_eq_sqrt hM_arg.posSemidef).symm]
    exact mrpow_posDef hM_arg _
  have hM_sq : M * M = P⁻¹ * B * P⁻¹ := CFC.sqrt_mul_sqrt_self _ hM_arg.posSemidef.nonneg
  refine ⟨M * P * Q⁻¹, unitary_of_ct_mul_eq_one ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_pos.inv.1, hP_pos.1, hM_pos.1]
    calc Q⁻¹ * (P * M) * (M * P * Q⁻¹)
        = Q⁻¹ * P * (M * M) * P * Q⁻¹ := by simp [Matrix.mul_assoc]
      _ = Q⁻¹ * (P * P⁻¹) * B * (P⁻¹ * P) * Q⁻¹ := by rw [hM_sq]; simp [Matrix.mul_assoc]
      _ = Q⁻¹ * B * Q⁻¹ := by
            rw [Matrix.mul_nonsing_inv P hP_det, Matrix.nonsing_inv_mul P hP_det]; simp
      _ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by rw [← hQ_sq]; simp [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul Q hQ_det, Matrix.mul_nonsing_inv Q hQ_det, one_mul]
  · change P * M * P = P * (M * P * Q⁻¹) * Q
    calc P * M * P = P * M * P * (Q⁻¹ * Q) := by rw [Matrix.nonsing_inv_mul Q hQ_det, mul_one]
      _ = P * (M * P * Q⁻¹) * Q := by simp [Matrix.mul_assoc]

private lemma geometricMean_posDef {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A).PosDef := by
  have hP : (CFC.sqrt A).PosDef := by
    rw [← mrpow_half_eq_sqrt hA.posSemidef]; exact mrpow_posDef hA _
  have hM_arg : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosDef := posDef_conj_posDef hP.inv hB
  have hM : (CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)).PosDef := by
    rw [← mrpow_half_eq_sqrt hM_arg.posSemidef]; exact mrpow_posDef hM_arg _
  exact posDef_conj_posDef hP hM

private lemma mrpow_polar_conj {B : Matrix ι ι ℂ} (hB : IsUnit B) (r : ℝ) :
    B * mrpow (Bᴴ * B) (r - 1) * Bᴴ = mrpow (B * Bᴴ) r := by
  set S : Matrix ι ι ℂ := Bᴴ * B
  have hBB : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_conjTranspose_mul_self B).1, fun x hx => ?_⟩
    have hy : B *ᵥ x ≠ 0 := fun h => hx (Matrix.mulVec_injective_of_isUnit hB (by simpa using h))
    have heq : star x ⬝ᵥ S *ᵥ x = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      dsimp [S]; rw [← Matrix.mulVec_mulVec, ← star_mulVec_dot]
    rw [heq]
    have hre := dot_self_nonneg (B *ᵥ x)
    have hne := (dot_self_eq_zero_iff (B *ᵥ x)).not.mpr hy
    have hpos : 0 < (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re := lt_of_le_of_ne hre (Ne.symm hne)
    rw [Complex.lt_def]
    refine ⟨hpos, ?_⟩
    have him : (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).im = 0 := by
      simp [dotProduct, Pi.star_apply, Complex.mul_im]
      refine Finset.sum_eq_zero fun i _ => ?_
      ring
    exact him.symm
  set P := mrpow S (1 / 2 : ℝ)
  have hP : P.PosDef := mrpow_posDef hBB _
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hP2 : P * P = S := by
    dsimp [P]; rw [← mrpow_add hBB]; norm_num; exact mrpow_one hBB.posSemidef
  let U : Matrix ι ι ℂ := B * P⁻¹
  have hU_mem : U ∈ unitary (Matrix ι ι ℂ) := unitary_of_ct_mul_eq_one <| by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, hP.inv.1]
    calc P⁻¹ * Bᴴ * (B * P⁻¹) = P⁻¹ * S * P⁻¹ := by dsimp [S]; simp [Matrix.mul_assoc]
      _ = (P⁻¹ * P) * (P * P⁻¹) := by rw [← hP2]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul P hP_det, Matrix.mul_nonsing_inv P hP_det, one_mul]
  let Uu : unitary (Matrix ι ι ℂ) := ⟨U, hU_mem⟩
  have hB_eq : B = U * P := by
    dsimp [U]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_det, mul_one]
  have hBBt : B * Bᴴ = (Uu : Matrix ι ι ℂ) * S * (Uu : Matrix ι ι ℂ)ᴴ := by
    calc B * Bᴴ = (U * P) * (U * P)ᴴ := by rw [← hB_eq]
      _ = U * (P * P) * Uᴴ := by rw [Matrix.conjTranspose_mul, hP.1]; simp [Matrix.mul_assoc]
      _ = (Uu : Matrix ι ι ℂ) * S * (Uu : Matrix ι ι ℂ)ᴴ := by rw [hP2]
  have hmid : P * mrpow S (r - 1) * P = mrpow S r := by
    dsimp [P]
    rw [← mrpow_add hBB, ← mrpow_add hBB]; congr 1; ring
  calc B * mrpow S (r - 1) * Bᴴ
      = (U * P) * mrpow S (r - 1) * (U * P)ᴴ := by rw [← hB_eq]
    _ = U * (P * mrpow S (r - 1) * P) * Uᴴ := by
          rw [Matrix.conjTranspose_mul, hP.1]; simp [Matrix.mul_assoc]
    _ = (Uu : Matrix ι ι ℂ) * mrpow S r * (Uu : Matrix ι ι ℂ)ᴴ := by rw [hmid]
    _ = mrpow (B * Bᴴ) r := by rw [hBBt, mrpow_conj_unitary hBB.posSemidef Uu r]

end Sec1_Spectral

section Sec2_SingularValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sval (A : Matrix ι ι ℂ) (i : Fin (Fintype.card ι)) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ i)

private lemma sval_nonneg (A : Matrix ι ι ℂ) (i : Fin (Fintype.card ι)) : 0 ≤ sval A i :=
  Real.sqrt_nonneg _

private lemma sval_antitone (A : Matrix ι ι ℂ) : Antitone (sval A) :=
  fun _ _ hab => Real.sqrt_le_sqrt
    ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀_antitone hab)

private lemma sval_sq (A : Matrix ι ι ℂ) (i : Fin (Fintype.card ι)) :
    sval A i ^ 2 = (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ i :=
  Real.sq_sqrt (eigenvalues₀_nonneg (Matrix.posSemidef_conjTranspose_mul_self A) i)

private lemma sval_eq_eigs0_of_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    sval A i = hA.isHermitian.eigenvalues₀ i := by
  have hsq : Aᴴ * A = mrpow A 2 := by
    rw [hA.1, mrpow_two hA, sq]
  have hcp : (Aᴴ * A).charpoly = (mrpow A 2).charpoly := by rw [hsq]
  have he := posSemidef_eigs0_eq_of_charpoly rfl
    (Matrix.posSemidef_conjTranspose_mul_self A) (mrpow_posSemidef hA 2) hcp i
  rw [sval, show (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ i =
        (mrpow_posSemidef hA 2).isHermitian.eigenvalues₀ i from by simpa using he,
      mrpow_eigs0 hA (by norm_num : (0 : ℝ) ≤ 2) i, Real.rpow_two,
      Real.sqrt_sq (eigenvalues₀_nonneg hA i)]

private lemma sval_mrpow_of_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {y : ℝ} (hy : 0 ≤ y)
    (i : Fin (Fintype.card ι)) :
    sval (mrpow A y) i = (sval A i) ^ y := by
  rw [sval_eq_eigs0_of_psd (mrpow_posSemidef hA y) i, mrpow_eigs0 hA hy i,
      sval_eq_eigs0_of_psd hA i]

private lemma sval_eq_stmt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    OMA.S_arxiv_2210_14023_c2.singularValues A i = sval A (i.cast (Fintype.card_fin n).symm) := rfl

private lemma sval_conj_unitary (A : Matrix ι ι ℂ) (U V : unitary (Matrix ι ι ℂ)) :
    sval ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) = sval A := by
  funext i
  unfold sval
  congr 1
  set W : unitary (Matrix ι ι ℂ) := V⁻¹
  have hM : ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ))ᴴ *
      ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) =
      (W : Matrix ι ι ℂ) * (Aᴴ * A) * (W : Matrix ι ι ℂ)ᴴ := by
    have hW : (W : Matrix ι ι ℂ) = (V : Matrix ι ι ℂ)ᴴ := by
      change (V⁻¹ : unitary (Matrix ι ι ℂ)).val = (star V).val; rfl
    rw [hW, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (V : Matrix ι ι ℂ)ᴴ * (Aᴴ * (U : Matrix ι ι ℂ)ᴴ) * ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ))
        = (V : Matrix ι ι ℂ)ᴴ * Aᴴ * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * A * (V : Matrix ι ι ℂ) := by
            simp [Matrix.mul_assoc]
      _ = (V : Matrix ι ι ℂ)ᴴ * (Aᴴ * A) * (V : Matrix ι ι ℂ) := by
            rw [unitary_ct_mul, mul_one]; simp [Matrix.mul_assoc]
  have he := posSemidef_eigs0_eq_of_charpoly rfl
    (Matrix.posSemidef_conjTranspose_mul_self _)
    (posSemidef_conj_unitary (Matrix.posSemidef_conjTranspose_mul_self A) W)
    (by rw [hM]) i
  rw [show (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.eigenvalues₀ i =
        (posSemidef_conj_unitary (Matrix.posSemidef_conjTranspose_mul_self A) W).isHermitian.eigenvalues₀ i
      from by simpa using he,
      posSemidef_eigs0_conj_unitary (Matrix.posSemidef_conjTranspose_mul_self A) W]

private lemma sval_diagonal_eq_eigs0 (d : ι → ℂ) (i : Fin (Fintype.card ι)) :
    (Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal d)).isHermitian.eigenvalues₀ i =
      sval (Matrix.diagonal d) i ^ 2 := (sval_sq _ i).symm

/-- Largest singular value `s_0(A)` (equals `0` if `IsEmpty ι`). -/
noncomputable def s0 (A : Matrix ι ι ℂ) : ℝ :=
  if h : 0 < Fintype.card ι then sval A ⟨0, h⟩ else 0

private lemma s0_nonneg (A : Matrix ι ι ℂ) : 0 ≤ s0 A := by
  unfold s0; split_ifs with h
  · exact sval_nonneg A ⟨0, h⟩
  · exact le_rfl

private lemma psd_quad_le_eigs0 {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : 0 < Fintype.card ι)
    (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).re ≤ hA.isHermitian.eigenvalues₀ ⟨0, h⟩ * (star v ⬝ᵥ v).re := by
  set U := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set w := Uᴴ *ᵥ v
  have h1 : star v ⬝ᵥ A *ᵥ v = star w ⬝ᵥ Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *ᵥ w := by
    have h0 := spectral_eq hA.isHermitian
    conv_lhs => rw [h0]
    exact dot_mul_conj_same U _ v
  have h2 : (star w ⬝ᵥ Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *ᵥ w).re =
      ∑ i : ι, hA.isHermitian.eigenvalues i * Complex.normSq (w i) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show star (w i) * ((hA.isHermitian.eigenvalues i : ℂ) * w i) =
        (hA.isHermitian.eigenvalues i : ℂ) * (star (w i) * w i) by ring]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : (star v ⬝ᵥ v).re = ∑ i : ι, Complex.normSq (w i) := by
    have hw : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      dsimp [w]; rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec, unitary_mul_ct, Matrix.one_mulVec]
    rw [← hw]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  rw [h1, h2, h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : hA.isHermitian.eigenvalues i ≤ hA.isHermitian.eigenvalues₀ ⟨0, h⟩ :=
    hA.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
  exact mul_le_mul_of_nonneg_right hle (Complex.normSq_nonneg _)

private lemma mulVec_norm_sq_le_s0_sq (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ s0 A ^ 2 * (star v ⬝ᵥ v).re := by
  by_cases h : 0 < Fintype.card ι
  · have heq : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ (Aᴴ * A) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, star_mulVec_dot]
    rw [heq, s0, dif_pos h, sval_sq]
    exact psd_quad_le_eigs0 (Matrix.posSemidef_conjTranspose_mul_self A) h v
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp [dotProduct]

private lemma s0_mul_le (A B : Matrix ι ι ℂ) : s0 (A * B) ≤ s0 A * s0 B := by
  by_cases h : 0 < Fintype.card ι
  · have hP := Matrix.posSemidef_conjTranspose_mul_self (A * B)
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
    let i0 : ι := e.symm ⟨0, h⟩
    set v : ι → ℂ := (hP.isHermitian.eigenvectorBasis i0).ofLp
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      have hn : ‖hP.isHermitian.eigenvectorBasis i0‖ = 1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i0
      rw [← euc_norm_sq_eq (hP.isHermitian.eigenvectorBasis i0), hn, one_pow]
    have hv_eig : (star ((A * B) *ᵥ v) ⬝ᵥ ((A * B) *ᵥ v)).re = s0 (A * B) ^ 2 := by
      have heq : star ((A * B) *ᵥ v) ⬝ᵥ ((A * B) *ᵥ v) =
          star v ⬝ᵥ ((A * B)ᴴ * (A * B)) *ᵥ v := by
        rw [star_mulVec_dot, Matrix.mulVec_mulVec]
      rw [heq, show (star v ⬝ᵥ ((A * B)ᴴ * (A * B)) *ᵥ v).re =
            RCLike.re (star v ⬝ᵥ ((A * B)ᴴ * (A * B)) *ᵥ v) from rfl,
          ← hP.isHermitian.eigenvalues_eq i0]
      change hP.isHermitian.eigenvalues₀ (e i0) = _
      simp [i0, s0, dif_pos h, sval_sq]
    have hsq : s0 (A * B) ^ 2 ≤ (s0 A * s0 B) ^ 2 := by
      rw [← hv_eig, ← Matrix.mulVec_mulVec]
      calc (star (A *ᵥ (B *ᵥ v)) ⬝ᵥ (A *ᵥ (B *ᵥ v))).re
          ≤ s0 A ^ 2 * (star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)).re := mulVec_norm_sq_le_s0_sq A (B *ᵥ v)
        _ ≤ s0 A ^ 2 * (s0 B ^ 2 * (star v ⬝ᵥ v).re) :=
            mul_le_mul_of_nonneg_left (mulVec_norm_sq_le_s0_sq B v) (sq_nonneg _)
        _ = (s0 A * s0 B) ^ 2 := by rw [hv_norm]; ring
    nlinarith [s0_nonneg (A * B), mul_nonneg (s0_nonneg A) (s0_nonneg B)]
  · simp [s0, dif_neg h]

private lemma norm_entry_le_s0 (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ s0 A := by
  have h := mulVec_norm_sq_le_s0_sq A (Pi.single j (1 : ℂ))
  have hr : (star (Pi.single j (1 : ℂ)) ⬝ᵥ Pi.single j (1 : ℂ)).re = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hl : ‖A i j‖ ^ 2 ≤ (star (A *ᵥ Pi.single j (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℂ))).re := by
    have hsum : (star (A *ᵥ Pi.single j (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℂ))).re =
        ∑ k : ι, ‖A k j‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_single_one, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; rfl
    rw [hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖A k j‖) (Finset.mem_univ i)
  have hsq : ‖A i j‖ ^ 2 ≤ s0 A ^ 2 := by rw [hr, mul_one] at h; linarith
  nlinarith [norm_nonneg (A i j), s0_nonneg A]

private lemma s0_conj_unitary (A : Matrix ι ι ℂ) (U V : unitary (Matrix ι ι ℂ)) :
    s0 ((U : Matrix ι ι ℂ) * A * (V : Matrix ι ι ℂ)) = s0 A := by
  simp only [s0, sval_conj_unitary]

private lemma s0_diagonal (d : ι → ℂ) (h : 0 < Fintype.card ι) :
    s0 (Matrix.diagonal d) = Finset.univ.sup'
      (Finset.card_pos.mp h) (fun i => ‖d i‖) := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal d)
  have hctd : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have heq : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
      Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hctd, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hr : Multiset.map hP.isHermitian.eigenvalues₀ Finset.univ.val =
      Multiset.map (fun i : ι => ‖d i‖ ^ 2) Finset.univ.val := by
    have h1 := hP.isHermitian.roots_charpoly_eq_eigenvalues
    have hcp : ((Matrix.diagonal d)ᴴ * Matrix.diagonal d).charpoly =
        (Matrix.diagonal (fun i => ((‖d i‖ ^ 2 : ℝ) : ℂ))).charpoly := by rw [heq]
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · have hre := congrArg (Multiset.map Complex.re) h1
      simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
        Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hre
      rw [← multiset_eigs_eq_eigs0 hP.isHermitian]
      exact hre.symm
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hsup_eq : hP.isHermitian.eigenvalues₀ ⟨0, h⟩ =
      Finset.univ.sup' (Finset.card_pos.mp h) (fun i => ‖d i‖ ^ 2) := by
    apply le_antisymm
    · have hmem : hP.isHermitian.eigenvalues₀ ⟨0, h⟩ ∈
          Multiset.map (fun i : ι => ‖d i‖ ^ 2) Finset.univ.val := by
        rw [← hr]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))
      rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
      rw [← hj]
      exact Finset.le_sup' (fun i => ‖d i‖ ^ 2) (Finset.mem_univ j)
    · refine Finset.sup'_le _ _ fun j _ => ?_
      have hmem : ‖d j‖ ^ 2 ∈ Multiset.map hP.isHermitian.eigenvalues₀ Finset.univ.val := by
        rw [hr]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ j))
      rcases Multiset.mem_map.mp hmem with ⟨a, _, ha⟩
      rw [← ha]
      exact hP.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
  apply le_antisymm
  · rw [s0, dif_pos h, sval, hsup_eq]
    rcases Finset.card_pos.mp h with ⟨i0, hi0⟩
    refine Real.sqrt_le_iff.mpr
      ⟨le_trans (norm_nonneg (d i0)) (Finset.le_sup' (fun i => ‖d i‖) hi0), ?_⟩
    refine Finset.sup'_le _ _ fun j _ => ?_
    have hj := Finset.le_sup' (fun i => ‖d i‖) (Finset.mem_univ j)
    exact pow_le_pow_left₀ (norm_nonneg _) hj 2
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hj := Finset.le_sup' (fun i => ‖d i‖ ^ 2) (Finset.mem_univ j)
    rw [s0, dif_pos h, sval, hsup_eq]
    exact Real.le_sqrt_of_sq_le hj

/-- Eigenvalues of `P * Q` and `Q * P` (both PSD) agree on indices `< min |α| |β|`, and vanish above. -/
private lemma eigs0_mul_comm_pad {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (P : Matrix α β ℂ) (Q : Matrix β α ℂ)
    (hPQ : (P * Q).PosSemidef) (hQP : (Q * P).PosSemidef) :
    (∀ i : Fin (Fintype.card α),
      hPQ.isHermitian.eigenvalues₀ i =
        if h : i.val < Fintype.card β then hQP.isHermitian.eigenvalues₀ ⟨i.val, h⟩ else 0) := by
  have hcp := Matrix.charpoly_mul_comm' P Q
  have hroots := congrArg Polynomial.roots hcp
  have hp_ne : ∀ (m : ℕ) (p : Polynomial ℂ), p.Monic → (Polynomial.X ^ m * p) ≠ 0 :=
    fun m p hp => mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) hp.ne_zero
  rw [Polynomial.roots_mul (hp_ne _ _ (Matrix.charpoly_monic _)),
      Polynomial.roots_mul (hp_ne _ _ (Matrix.charpoly_monic _)),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow,
      hPQ.isHermitian.roots_charpoly_eq_eigenvalues,
      hQP.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at hre
  have hre' : Multiset.replicate (Fintype.card β) (0 : ℝ) +
        Multiset.map hPQ.isHermitian.eigenvalues₀ Finset.univ.val =
      Multiset.replicate (Fintype.card α) (0 : ℝ) +
        Multiset.map hQP.isHermitian.eigenvalues₀ Finset.univ.val := by
    rw [← multiset_eigs_eq_eigs0 hPQ.isHermitian, ← multiset_eigs_eq_eigs0 hQP.isHermitian]
    have hrep : ∀ k : ℕ, Multiset.map Complex.re (k • ({0} : Multiset ℂ)) =
        Multiset.replicate k (0 : ℝ) := fun k => by
      simp [Multiset.nsmul_singleton]
    have hre1 := hre
    rw [hrep (Fintype.card β), hrep (Fintype.card α)] at hre1
    have hof : ∀ r : ℝ, (RCLike.ofReal r : ℂ).re = r := fun _ => rfl
    simpa only [hof] using hre1
  set a := Fintype.card α
  set b := Fintype.card β
  let f : Fin (a + b) → ℝ := fun i =>
    if h : i.val < a then hPQ.isHermitian.eigenvalues₀ ⟨i.val, h⟩ else 0
  let g : Fin (a + b) → ℝ := fun i =>
    if h : i.val < b then hQP.isHermitian.eigenvalues₀ ⟨i.val, h⟩ else 0
  have hfa : Antitone f := by
    intro i j hij; dsimp [f]
    by_cases h1 : i.val < a <;> by_cases h2 : j.val < a
    · simp only [dif_pos h1, dif_pos h2]
      exact hPQ.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
    · simp only [dif_pos h1, dif_neg h2]; exact eigenvalues₀_nonneg hPQ _
    · omega
    · simp only [dif_neg h1, dif_neg h2, le_rfl]
  have hga : Antitone g := by
    intro i j hij; dsimp [g]
    by_cases h1 : i.val < b <;> by_cases h2 : j.val < b
    · simp only [dif_pos h1, dif_pos h2]
      exact hQP.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
    · simp only [dif_pos h1, dif_neg h2]; exact eigenvalues₀_nonneg hQP _
    · omega
    · simp only [dif_neg h1, dif_neg h2, le_rfl]
  have hmap_pad : ∀ (m k : ℕ) (u : Fin m → ℝ),
      Multiset.map (fun i : Fin (m + k) => if h : i.val < m then u ⟨i.val, h⟩ else 0)
        Finset.univ.val = Multiset.replicate k 0 + Multiset.map u Finset.univ.val := by
    intro m k u
    have hsplit : (Finset.univ : Finset (Fin (m + k))) =
        (Finset.univ.image (Fin.castAdd k)) ∪ (Finset.univ.image (Fin.natAdd m)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, true_iff]
      by_cases hi : i.val < m
      · exact Or.inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨i.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hdisj : Disjoint (Finset.univ.image (Fin.castAdd k)) (Finset.univ.image (Fin.natAdd m)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨q, _, hq⟩
      have := congrArg Fin.val hq; simp at this; omega
    have hv : (Finset.univ : Finset (Fin (m + k))).val =
        (Finset.univ.image (Fin.castAdd k)).val + (Finset.univ.image (Fin.natAdd m)).val := by
      have hdu : (Finset.univ : Finset (Fin (m + k))) =
          Finset.disjUnion (Finset.univ.image (Fin.castAdd k)) (Finset.univ.image (Fin.natAdd m)) hdisj := by
        rw [Finset.disjUnion_eq_union]; exact hsplit
      rw [hdu, Finset.disjUnion_val]
    rw [hv, Multiset.map_add, add_comm]
    congr 1
    · rw [Finset.image_val_of_injOn (fun x _ y _ h => Fin.natAdd_injective k m h),
          Multiset.map_map]
      have hc : (fun i : Fin (m + k) => if h : i.val < m then u ⟨i.val, h⟩ else 0) ∘
          Fin.natAdd m = fun _ : Fin k => (0 : ℝ) := by
        funext j; simp
      rw [hc, Multiset.map_const', show (Finset.univ : Finset (Fin k)).val.card = k from Finset.card_fin k]
    · rw [Finset.image_val_of_injOn (fun x _ y _ h => Fin.castAdd_injective m k h),
          Multiset.map_map]
      congr 1; funext j; simp [j.isLt]
  have hmf := hmap_pad a b hPQ.isHermitian.eigenvalues₀
  have hgm : Multiset.map g Finset.univ.val =
      Multiset.replicate a 0 + Multiset.map hQP.isHermitian.eigenvalues₀ Finset.univ.val := by
    have hswap : Multiset.map g Finset.univ.val =
        Multiset.map (fun i : Fin (b + a) => if h : i.val < b then hQP.isHermitian.eigenvalues₀ ⟨i.val, h⟩ else 0)
          Finset.univ.val :=
      multiset_map_equiv (finCongr (Nat.add_comm a b))
        (fun i : Fin (b + a) => if h : i.val < b then hQP.isHermitian.eigenvalues₀ ⟨i.val, h⟩ else 0)
    rw [hswap]; exact hmap_pad b a hQP.isHermitian.eigenvalues₀
  have hfg := antitone_eq_of_map_eq f g hfa hga (by rw [hmf, hgm, hre'])
  intro i
  have hi := congrFun hfg (Fin.castAdd b i)
  simpa [f, g, i.isLt] using hi

end Sec2_SingularValues

section Sec3_Compound_Horn_Weyl

/-- Ordered `k`-element subsets of `Fin n`, indexing the `k`-th compound matrix. -/
abbrev KIdx (n k : ℕ) := Fin k ↪o Fin n

/-- The `k`-th compound matrix `C_k(M)` with entries `det(M.submatrix I J)`. -/
def compound {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (KIdx n k) (KIdx n k) ℂ :=
  fun I J => (M.submatrix I J).det

/-- Every injective `f : Fin k → Fin n` factors uniquely as `K ∘ τ` with `K : Fin k ↪o Fin n`
and `τ : Equiv.Perm (Fin k)`. -/
private noncomputable def injEquivOrderPerm (n k : ℕ) :
    {f : Fin k → Fin n // Function.Injective f} ≃ KIdx n k × Equiv.Perm (Fin k) where
  toFun f :=
    let s : Finset (Fin n) := Finset.univ.image f.val
    have hcard : s.card = k := by
      rw [Finset.card_image_of_injective _ f.property, Finset.card_fin]
    let K : KIdx n k := s.orderEmbOfFin hcard
    have hex : ∀ a : Fin k, ∃ b : Fin k, K b = f.val a := fun a => by
      have hmem : f.val a ∈ (s : Set (Fin n)) := Finset.mem_image_of_mem _ (Finset.mem_univ a)
      rw [← Finset.range_orderEmbOfFin s hcard] at hmem
      exact Set.mem_range.mp hmem
    let τ_fun : Fin k → Fin k := fun a => Classical.choose (hex a)
    have hτ_eq : ∀ a, K (τ_fun a) = f.val a := fun a => Classical.choose_spec (hex a)
    have hτ_inj : Function.Injective τ_fun := fun a b hab =>
      f.property (by rw [← hτ_eq a, ← hτ_eq b, hab])
    (K, Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj))
  invFun p := ⟨fun a => p.1 (p.2 a), p.1.injective.comp p.2.injective⟩
  left_inv f := by
    apply Subtype.ext; funext a
    dsimp only
    exact Classical.choose_spec (show ∃ b : Fin k,
      (Finset.univ.image f.val).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ f.property, Finset.card_fin]) b = f.val a by
      have hmem : f.val a ∈ ((Finset.univ.image f.val) : Set (Fin n)) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ a)
      rw [← Finset.range_orderEmbOfFin _
        (by rw [Finset.card_image_of_injective _ f.property, Finset.card_fin])] at hmem
      exact Set.mem_range.mp hmem)
  right_inv p := by
    rcases p with ⟨K, τ⟩
    have hs : Finset.univ.image (fun a => K (τ a)) = Finset.univ.image K := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ⟨τ a, ha⟩, fun ⟨b, hb⟩ => ⟨τ.symm b, by simpa using hb⟩⟩
    have hcard : (Finset.univ.image (fun a => K (τ a))).card = k := by
      rw [hs, Finset.card_image_of_injective _ K.injective, Finset.card_fin]
    have hKeq : (Finset.univ.image (fun a => K (τ a))).orderEmbOfFin hcard = K := by
      apply DFunLike.ext _ _
      have := (Finset.orderEmbOfFin_unique hcard
        (fun i => by rw [hs]; exact Finset.mem_image_of_mem K (Finset.mem_univ i))
        K.strictMono).symm
      intro i; exact congrFun this i
    have hKeq_coe : ∀ i, (Finset.univ.image (fun a => K (τ a))).orderEmbOfFin hcard i = K i :=
      fun i => by rw [hKeq]
    apply Prod.ext
    · exact hKeq
    · refine Equiv.ext fun a => K.injective ?_
      change K (Classical.choose _) = K (τ a)
      have hsp := Classical.choose_spec (show ∃ b : Fin k,
        (Finset.univ.image (fun a => K (τ a))).orderEmbOfFin hcard b = K (τ a) by
        have hmem : K (τ a) ∈ ((Finset.univ.image (fun a => K (τ a))) : Set (Fin n)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ a)
        rw [← Finset.range_orderEmbOfFin _ hcard] at hmem
        exact Set.mem_range.mp hmem)
      exact (hKeq_coe _).symm.trans hsp

/-- Cauchy–Binet formula: `compound k (A * B) = compound k A * compound k B`. -/
private lemma compound_mul {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    compound k (A * B) = compound k A * compound k B := by
  ext I J
  unfold compound
  have hL : ((A * B).submatrix I J).det =
      ∑ f : Fin k → Fin n, (A.submatrix I f).det * ∏ a : Fin k, B (f a) (J a) := by
    rw [Matrix.det_apply]
    have h1 : ∀ σ : Equiv.Perm (Fin k),
        ∏ a : Fin k, (A * B).submatrix I J (σ a) a =
        ∑ f : Fin k → Fin n, (∏ a : Fin k, A (I (σ a)) (f a)) * ∏ a : Fin k, B (f a) (J a) := by
      intro σ
      calc ∏ a : Fin k, (A * B).submatrix I J (σ a) a
          = ∏ a : Fin k, ∑ l : Fin n, A (I (σ a)) l * B l (J a) := rfl
        _ = ∑ f : Fin k → Fin n, ∏ a : Fin k, A (I (σ a)) (f a) * B (f a) (J a) :=
              Fintype.prod_sum _
        _ = _ := Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    simp_rw [h1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, mul_assoc]
  rw [hL]
  have hdrop : ∑ f : Fin k → Fin n, (A.submatrix I f).det * ∏ a : Fin k, B (f a) (J a) =
      ∑ f : {f : Fin k → Fin n // Function.Injective f},
        (A.submatrix I f.val).det * ∏ a : Fin k, B (f.val a) (J a) := by
    have h1 : ∑ f : {f : Fin k → Fin n // Function.Injective f},
        (A.submatrix I f.val).det * ∏ a : Fin k, B (f.val a) (J a) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f),
          (A.submatrix I f).det * ∏ a : Fin k, B (f a) (J a) :=
      Finset.sum_nbij Subtype.val
        (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun f hf => ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    have hni : ¬ Function.Injective f := by simpa using hf
    unfold Function.Injective at hni; push Not at hni
    rcases hni with ⟨a, b, hab, hne⟩
    have hd : (A.submatrix I f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hab])
    simp [hd]
  rw [hdrop]
  trans ∑ K : KIdx n k, ∑ τ : Equiv.Perm (Fin k),
      (A.submatrix I (fun a => K (τ a))).det * ∏ a : Fin k, B (K (τ a)) (J a)
  · rw [← (injEquivOrderPerm n k).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun τ _ => ?_
    rfl
  · change ∑ K : KIdx n k, ∑ τ : Equiv.Perm (Fin k),
        (A.submatrix I (fun a => K (τ a))).det * ∏ a : Fin k, B (K (τ a)) (J a) =
      ∑ K : KIdx n k, (A.submatrix I K).det * (B.submatrix K J).det
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Matrix.det_apply (B.submatrix K J), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hdet : (A.submatrix I (fun a => K (τ a))).det =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * (A.submatrix I K).det := by
      have : A.submatrix I (fun a => K (τ a)) = (A.submatrix I K).submatrix id τ := rfl
      rw [this, Matrix.det_permute']
    rw [hdet]
    simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
    ring

private lemma compound_one {n : ℕ} (k : ℕ) :
    compound k (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext I J; unfold compound
  by_cases h : I = J
  · subst h; simp only [Matrix.one_apply_eq]
    have : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix I I = 1 := by
      ext a b; simp [Matrix.one_apply, I.injective.eq_iff]
    rw [this, Matrix.det_one]
  · simp only [Matrix.one_apply_ne h]
    have hex : ∃ a : Fin k, I a ∉ Set.range J := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases hall a with ⟨b, hb⟩; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
        simp [Finset.card_image_of_injective _ I.injective,
              Finset.card_image_of_injective _ J.injective]
      have heq : Finset.univ.image I = Finset.univ.image J := Finset.eq_of_subset_of_card_le hsub hcard.ge
      apply h; apply DFunLike.ext _ _
      have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image I)
        (by simp [Finset.card_image_of_injective _ I.injective])
        (fun a => Finset.mem_image_of_mem I (Finset.mem_univ a)) I.strictMono
      have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image I)
        (by simp [Finset.card_image_of_injective _ I.injective])
        (fun a => by rw [heq]; exact Finset.mem_image_of_mem J (Finset.mem_univ a)) J.strictMono
      exact congrFun (h1.trans h2.symm)
    rcases hex with ⟨a, ha⟩
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp [show I a ≠ J b from fun he => ha ⟨b, he.symm⟩]

private lemma compound_conjTranspose {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    compound k Mᴴ = (compound k M)ᴴ := by
  ext I J
  change ((Mᴴ).submatrix I J).det = star ((M.submatrix J I).det)
  have heq : (Mᴴ).submatrix I J = (M.submatrix J I)ᴴ := rfl
  rw [heq, Matrix.det_conjTranspose]

private lemma compound_diagonal {n : ℕ} (k : ℕ) (d : Fin n → ℂ) :
    compound k (Matrix.diagonal d) = Matrix.diagonal (fun I : KIdx n k => ∏ a : Fin k, d (I a)) := by
  ext I J; unfold compound
  by_cases h : I = J
  · subst h; simp only [Matrix.diagonal_apply_eq]
    have : (Matrix.diagonal d).submatrix I I = Matrix.diagonal (fun a => d (I a)) := by
      ext a b; by_cases hab : a = b <;> simp [hab, I.injective.eq_iff]
    rw [this, Matrix.det_diagonal]
  · simp only [Matrix.diagonal_apply_ne _ h]
    have hex : ∃ a : Fin k, I a ∉ Set.range J := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases hall a with ⟨b, hb⟩; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        simp [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ J.injective])
      apply h; apply DFunLike.ext _ _
      have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image I)
        (by simp [Finset.card_image_of_injective _ I.injective])
        (fun a => Finset.mem_image_of_mem I (Finset.mem_univ a)) I.strictMono
      have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image I)
        (by simp [Finset.card_image_of_injective _ I.injective])
        (fun a => by rw [heq]; exact Finset.mem_image_of_mem J (Finset.mem_univ a)) J.strictMono
      exact congrFun (h1.trans h2.symm)
    rcases hex with ⟨a, ha⟩
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp [show I a ≠ J b from fun he => ha ⟨b, he.symm⟩]

private lemma compound_unitary {n : ℕ} (k : ℕ) (U : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    compound k (U : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (KIdx n k) (KIdx n k) ℂ) :=
  unitary_of_ct_mul_eq_one <| by
    rw [← compound_conjTranspose, ← compound_mul, unitary_ct_mul, compound_one]

private lemma compound_posSemidef {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : (compound k A).PosSemidef := by
  rw [spectral_eq hA.isHermitian, compound_mul, compound_mul, compound_conjTranspose,
      compound_diagonal]
  refine posSemidef_conj_unitary ?_ ⟨compound k _, compound_unitary k _⟩
  rw [Matrix.posSemidef_diagonal_iff]
  intro I
  have : ∏ a : Fin k, ((hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ) =
      ((∏ a : Fin k, hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast Finset.prod_nonneg fun a _ => hA.eigenvalues_nonneg (I a)

private lemma compound_posDef {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : (compound k A).PosDef := by
  rw [spectral_eq hA.1, compound_mul, compound_mul, compound_conjTranspose, compound_diagonal]
  refine posDef_conj_unitary ?_ ⟨compound k _, compound_unitary k _⟩
  rw [Matrix.posDef_diagonal_iff]
  intro I
  have : ∏ a : Fin k, ((hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ) =
      ((∏ a : Fin k, hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast Finset.prod_pos fun a _ => (posDef_iff_eigs_pos hA.1).mp hA (I a)

private lemma compound_mrpow {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (y : ℝ) :
    compound k (mrpow A y) = mrpow (compound k A) y := by
  have hsp : compound k A =
      (⟨compound k _, compound_unitary k hA.isHermitian.eigenvectorUnitary⟩ :
        unitary (Matrix (KIdx n k) (KIdx n k) ℂ)).val *
      Matrix.diagonal (fun I : KIdx n k => ((∏ a : Fin k, hA.isHermitian.eigenvalues (I a) : ℝ) : ℂ)) *
      (⟨compound k _, compound_unitary k hA.isHermitian.eigenvectorUnitary⟩ :
        unitary (Matrix (KIdx n k) (KIdx n k) ℂ)).valᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    rw [compound_mul, compound_mul, compound_conjTranspose, compound_diagonal]
    congr 2; ext I J; by_cases h : I = J <;> simp [h]
  rw [mrpow_eq_conj_diagonal (compound_posSemidef k hA)
      ⟨compound k _, compound_unitary k hA.isHermitian.eigenvectorUnitary⟩
      (fun I => ∏ a : Fin k, hA.isHermitian.eigenvalues (I a)) hsp y]
  rw [mrpow_eq_spectral hA y, compound_mul, compound_mul, compound_conjTranspose, compound_diagonal]
  congr 2; ext I J; by_cases h : I = J
  · subst h; simp only [Matrix.diagonal_apply_eq]
    rw [← Complex.ofReal_prod]; congr 1
    exact Real.finsetProd_rpow Finset.univ _ (fun a _ => hA.eigenvalues_nonneg (I a)) y
  · simp [h]

/-- Key formula: `s0 (compound k M) = ∏_{i < k} sval M i` for `k ≤ n`. -/
private lemma s0_compound {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    s0 (compound k M) =
      ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval M i := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self M
  have hpos_card : 0 < Fintype.card (KIdx n k) :=
    Fintype.card_pos_iff.mpr ⟨Fin.castLEOrderEmb hk⟩
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  set U := hP.isHermitian.eigenvectorUnitary
  let CU : unitary (Matrix (KIdx n k) (KIdx n k) ℂ) := ⟨compound k U, compound_unitary k U⟩
  let dC : KIdx n k → ℝ := fun I => ∏ a : Fin k, hP.isHermitian.eigenvalues (I a)
  have hsp : (compound k M)ᴴ * compound k M =
      (CU : Matrix (KIdx n k) (KIdx n k) ℂ) *
      Matrix.diagonal (fun I : KIdx n k => ((dC I : ℝ) : ℂ)) *
      (CU : Matrix (KIdx n k) (KIdx n k) ℂ)ᴴ := by
    have hd : compound k (Matrix.diagonal (fun i : Fin n => ((hP.isHermitian.eigenvalues i : ℝ) : ℂ))) =
        Matrix.diagonal (fun I : KIdx n k => ((dC I : ℝ) : ℂ)) := by
      rw [compound_diagonal]
      congr 1; funext I; dsimp [dC]; push_cast; rfl
    rw [← compound_conjTranspose, ← compound_mul]
    conv_lhs => rw [spectral_eq hP.isHermitian]
    rw [compound_mul, compound_mul, compound_conjTranspose, hd]
  have hdiag_nn : ∀ I : KIdx n k, 0 ≤ ∏ a : Fin k, hP.isHermitian.eigenvalues (I a) :=
    fun I => Finset.prod_nonneg fun a _ => hP.eigenvalues_nonneg (I a)
  have hs0_eq : s0 (compound k M) =
      Real.sqrt (Finset.univ.sup' (Finset.card_pos.mp hpos_card)
        (fun I : KIdx n k => ∏ a : Fin k, hP.isHermitian.eigenvalues (I a))) := by
    have hD : (Matrix.diagonal (fun I : KIdx n k =>
        ((∏ a : Fin k, hP.isHermitian.eigenvalues (I a) : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro I; exact_mod_cast hdiag_nn I
    have hcp : ((compound k M)ᴴ * compound k M).charpoly =
        (Matrix.diagonal (fun I : KIdx n k => ((dC I : ℝ) : ℂ))).charpoly := by
      rw [hsp, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul CU, one_mul]
    have hCP := Matrix.posSemidef_conjTranspose_mul_self (compound k M)
    have hr := hCP.isHermitian.roots_charpoly_eq_eigenvalues
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod] at hr
    · have hre := congrArg (Multiset.map Complex.re) hr
      simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
        Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hre
      have hre' : Multiset.map dC Finset.univ.val =
          Multiset.map hCP.isHermitian.eigenvalues₀ Finset.univ.val := by
        rw [← multiset_eigs_eq_eigs0 hCP.isHermitian]
        simpa [Multiset.map_map, Function.comp_def] using hre
      have hsup : hCP.isHermitian.eigenvalues₀ ⟨0, hpos_card⟩ =
          Finset.univ.sup' (Finset.card_pos.mp hpos_card) dC := by
        apply le_antisymm
        · have hm : hCP.isHermitian.eigenvalues₀ ⟨0, hpos_card⟩ ∈
              Multiset.map dC Finset.univ.val := by
            rw [hre']; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))
          rcases Multiset.mem_map.mp hm with ⟨I, _, hI⟩
          rw [← hI]; exact Finset.le_sup' _ (Finset.mem_univ I)
        · refine Finset.sup'_le _ _ fun I _ => ?_
          have hm : dC I ∈ Multiset.map hCP.isHermitian.eigenvalues₀ Finset.univ.val := by
            rw [← hre']; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ I))
          rcases Multiset.mem_map.mp hm with ⟨j, _, hj⟩
          rw [← hj]; exact hCP.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
      rw [s0, dif_pos hpos_card, sval, hsup]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  -- Wait: hP.isHermitian.eigenvalues (I a) might not be ordered on Fin n! Reindex by e!
  -- Actually `hP.isHermitian.eigenvalues = hP.isHermitian.eigenvalues₀ ∘ e`.
  have hmax : Finset.univ.sup' (Finset.card_pos.mp hpos_card)
      (fun I : KIdx n k => ∏ a : Fin k, hP.isHermitian.eigenvalues (I a)) =
      ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
        hP.isHermitian.eigenvalues₀ i := by
    let f₀ : Fin (Fintype.card (Fin n)) → ℝ := hP.isHermitian.eigenvalues₀
    have hprod_eq : ∀ I : KIdx n k,
        ∃ J : Fin k ↪o Fin (Fintype.card (Fin n)),
          ∏ a : Fin k, hP.isHermitian.eigenvalues (I a) = ∏ a : Fin k, f₀ (J a) := by
      intro I
      let p := (injEquivOrderPerm (Fintype.card (Fin n)) k)
        ⟨fun a => e (I a), e.injective.comp I.injective⟩
      refine ⟨p.1, ?_⟩
      have hheq : ∀ a, p.1 (p.2 a) = e (I a) := fun a => by
        have hli := (injEquivOrderPerm (Fintype.card (Fin n)) k).left_inv
          ⟨fun a => e (I a), e.injective.comp I.injective⟩
        exact congrFun (congrArg Subtype.val hli) a
      calc ∏ a : Fin k, hP.isHermitian.eigenvalues (I a)
          = ∏ a : Fin k, f₀ (e (I a)) := rfl
        _ = ∏ a : Fin k, f₀ (p.1 (p.2 a)) := by simp_rw [← hheq]
        _ = ∏ a : Fin k, f₀ (p.1 a) := Equiv.prod_comp p.2 (fun a => f₀ (p.1 a))
    have hprod_rev : ∀ J : Fin k ↪o Fin (Fintype.card (Fin n)),
        ∃ I : KIdx n k, ∏ a : Fin k, f₀ (J a) = ∏ a : Fin k, hP.isHermitian.eigenvalues (I a) := by
      intro J
      let p := (injEquivOrderPerm n k) ⟨fun a => e.symm (J a), e.symm.injective.comp J.injective⟩
      refine ⟨p.1, ?_⟩
      have hheq : ∀ a, p.1 (p.2 a) = e.symm (J a) := fun a => by
        have hli := (injEquivOrderPerm n k).left_inv
          ⟨fun a => e.symm (J a), e.symm.injective.comp J.injective⟩
        exact congrFun (congrArg Subtype.val hli) a
      calc ∏ a : Fin k, f₀ (J a)
          = ∏ a : Fin k, hP.isHermitian.eigenvalues (e.symm (J a)) := by
              congr 1; funext a; change f₀ (J a) = f₀ (e (e.symm (J a))); simp
        _ = ∏ a : Fin k, hP.isHermitian.eigenvalues (p.1 (p.2 a)) := by simp_rw [← hheq]
        _ = ∏ a : Fin k, hP.isHermitian.eigenvalues (p.1 a) :=
              Equiv.prod_comp p.2 (fun a => hP.isHermitian.eigenvalues (p.1 a))
    let J0 : Fin k ↪o Fin (Fintype.card (Fin n)) := Fin.castLEOrderEmb (by rw [Fintype.card_fin]; exact hk)
    have hJ0_prod : ∏ a : Fin k, f₀ (J0 a) =
        ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), f₀ i := by
      refine Finset.prod_nbij (fun a : Fin k => J0 a) ?_ ?_ ?_ ?_
      · intro a _; simp [J0, a.isLt]
      · intro a _ b _ h; exact J0.injective h
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun I _ => ?_
      rcases hprod_eq I with ⟨J, hJ⟩
      rw [hJ, ← hJ0_prod]
      refine Finset.prod_le_prod (fun a _ => eigenvalues₀_nonneg hP _) fun a _ => ?_
      have hge : a.val ≤ (J a).val := by
        have hind : ∀ (m : ℕ) (hm : m < k), m ≤ (J ⟨m, hm⟩).val := fun m => by
          induction m with
          | zero => intro _; exact Nat.zero_le _
          | succ m ih =>
              intro hm
              have hlt : (J ⟨m, by omega⟩).val < (J ⟨m + 1, hm⟩).val :=
                J.strictMono (Fin.lt_def.mpr (by dsimp; omega))
              have := ih (by omega); omega
        exact hind a.val a.isLt
      exact hP.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hge)
    · rcases hprod_rev J0 with ⟨I0, hI0⟩
      rw [← hJ0_prod, hI0]
      exact Finset.le_sup' (fun I : KIdx n k => ∏ a : Fin k, hP.isHermitian.eigenvalues (I a))
        (Finset.mem_univ I0)
  rw [hs0_eq, hmax, Real.sqrt_prod _ (fun i _ => eigenvalues₀_nonneg hP i)]
  rfl

/-- Horn's product inequality: `∏_{i < k} s_i(A * B) ≤ ∏_{i < k} (s_i(A) * s_i(B))`. -/
private lemma horn_prod {n k : ℕ} (hk : k ≤ n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval (A * B) i ≤
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      (sval A i * sval B i) := by
  rw [Finset.prod_mul_distrib, ← s0_compound hk A, ← s0_compound hk B, ← s0_compound hk (A * B),
      compound_mul]
  exact s0_mul_le _ _

/-- Schur upper triangularization with diagonal sorted by nonincreasing modulus. -/
private lemma schur_sorted : ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℂ,
    ∃ (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (T : Matrix (Fin n) (Fin n) ℂ),
      M = (U : Matrix (Fin n) (Fin n) ℂ) * T * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      (∀ i j : Fin n, j < i → T i j = 0) ∧
      (∀ i j : Fin n, i ≤ j → ‖T j j‖ ≤ ‖T i i‖) ∧
      Multiset.map (fun i => T i i) Finset.univ.val = M.charpoly.roots
  | 0, M => by
      refine ⟨1, 0, by ext i; exact Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      simp [Matrix.charpoly]
  | n + 1, M => by
      have hdeg : M.charpoly.natDegree = n + 1 := by
        simp [Matrix.charpoly_natDegree_eq_dim M]
      have hsplit : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
      have hr_card : M.charpoly.roots.card = n + 1 := by
        rw [hsplit.natDegree_eq_card_roots.symm, hdeg]
      have hr_ne : M.charpoly.roots.toFinset.Nonempty := by
        have hpos : 0 < M.charpoly.roots.card := by omega
        rcases Multiset.card_pos_iff_exists_mem.mp hpos with ⟨μ, hμ⟩
        exact ⟨μ, Multiset.mem_toFinset.mpr hμ⟩
      rcases Finset.exists_max_image M.charpoly.roots.toFinset (fun z : ℂ => ‖z‖) hr_ne with
        ⟨μ, hμ_mem, hμ_max⟩
      have hμ_root : M.charpoly.IsRoot μ :=
        (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp (Multiset.mem_toFinset.mp hμ_mem)
      have hdet0 : (M - Matrix.scalar (Fin (n + 1)) μ).det = 0 := by
        have := Matrix.eval_charpoly M μ
        rw [Polynomial.IsRoot] at hμ_root
        rw [hμ_root] at this
        have hneg : (M - Matrix.scalar (Fin (n + 1)) μ).det =
            (-1 : ℂ) ^ (n + 1) * (Matrix.scalar (Fin (n + 1)) μ - M).det := by
          rw [← neg_sub, Matrix.det_neg, Fintype.card_fin]
        rw [hneg, ← this, mul_zero]
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv_eq⟩
      have heig : M *ᵥ v = μ • v := by
        have hsub : M *ᵥ v - μ • v = 0 := by
          simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq
        exact sub_eq_zero.mp hsub
      set nv : ℝ := ‖WithLp.toLp 2 v‖
      have hnv_pos : 0 < nv := norm_pos_iff.mpr (by
        intro h0; apply hv_ne; ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
      let u : EuclideanSpace ℂ (Fin (n + 1)) := (nv⁻¹ : ℝ) • WithLp.toLp 2 v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le)]
        exact inv_mul_cancel₀ hnv_pos.ne'
      have hu_orth : Orthonormal ℂ (fun _ : Fin 1 => u) := by
        rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp [hu_norm]
      have hsub_ext : ∃ b : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))),
          b 0 = u := by
        have hcard_e : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
          simp
        have hdom : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict (fun _ => u)) := by
          rw [orthonormal_iff_ite]
          intro ⟨i, hi⟩ ⟨j, hj⟩
          simp only [Set.mem_singleton_iff] at hi hj
          subst hi; subst hj; simp [hu_norm]
        rcases hdom.exists_orthonormalBasis_extension_of_card_eq hcard_e with ⟨b, hb⟩
        exact ⟨b, hb 0 (Set.mem_singleton 0)⟩
      rcases hsub_ext with ⟨b, hb0⟩
      let U0m : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j => (b j).ofLp i
      have hU0_mem : U0m ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
        unitary_of_ct_mul_eq_one <| by
          ext i j
          have hi := (orthonormal_iff_ite.mp b.orthonormal) i j
          rw [euc_inner_eq] at hi
          rw [Matrix.mul_apply, Matrix.one_apply]
          have : ∑ x : Fin (n + 1), U0mᴴ i x * U0m x j =
              ∑ x : Fin (n + 1), star ((b i).ofLp x) * (b j).ofLp x := rfl
          rw [this]; simpa [dotProduct, Complex.star_def] using hi
      let U0 : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := ⟨U0m, hU0_mem⟩
      let M1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U0mᴴ * M * U0m
      have hM1_col0 : ∀ i : Fin (n + 1), M1 i 0 = if i = 0 then μ else 0 := by
        intro i
        have hu_eig : M *ᵥ u.ofLp = μ • u.ofLp := by
          change M *ᵥ ((nv⁻¹ : ℝ) • v) = μ • ((nv⁻¹ : ℝ) • v)
          rw [Matrix.mulVec_smul, heig, smul_comm]
        have hcol : (M * U0m) *ᵥ Pi.single 0 (1 : ℂ) = μ • (U0m *ᵥ Pi.single 0 (1 : ℂ)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
          change M *ᵥ (b 0).ofLp = μ • (b 0).ofLp
          rw [hb0]; exact hu_eig
        have hM1_mul := congrArg (U0mᴴ *ᵥ ·) hcol
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            unitary_ct_mul U0, Matrix.one_mulVec] at hM1_mul
        have := congrFun hM1_mul i
        simpa [M1, Matrix.mulVec_single_one, Pi.single_apply, Matrix.mul_assoc] using this
      let Mbr : Matrix (Fin n) (Fin n) ℂ := fun i j => M1 i.succ j.succ
      rcases schur_sorted n Mbr with ⟨V, Tbr, hMbr_eq, hTbr_ut, hTbr_anti, hTbr_roots⟩
      let Vemb : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => (V : Matrix (Fin n) (Fin n) ℂ) i' j') j) i
      have hVemb_mem : Vemb ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
        unitary_of_ct_mul_eq_one <| by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [Matrix.conjTranspose_apply]
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ j
            · simp [Vemb]
            · intro j'; simp [Vemb, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
          · intro i'
            refine Fin.cases ?_ ?_ j
            · simp [Vemb, Matrix.one_apply, Fin.succ_ne_zero i']
            · intro j'
              have hV := congrFun (congrFun (unitary_ct_mul V) i') j'
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hV
              simpa [Vemb, Matrix.one_apply, Fin.succ_inj] using hV
      let U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := U0 * ⟨Vemb, hVemb_mem⟩
      let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Vembᴴ * M1 * Vemb
      have hT_col0 : ∀ i : Fin (n + 1), T i 0 = if i = 0 then μ else 0 := by
        intro i
        have hV0 : ∀ k : Fin (n + 1), Vemb k 0 = if k = 0 then 1 else 0 := by
          intro k; refine Fin.cases ?_ ?_ k <;> simp [Vemb]
        have h1 : ∀ r : Fin (n + 1), (M1 * Vemb) r 0 = if r = 0 then μ else 0 := fun r => by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have hrest : ∑ x : Fin n, M1 r x.succ * Vemb x.succ 0 = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [Vemb]
          rw [hrest, add_zero, show Vemb 0 0 = 1 from rfl, mul_one, hM1_col0]
        have h2 : T i 0 = star (Vemb 0 i) * μ := by
          have hass : T = Vembᴴ * (M1 * Vemb) := by dsimp [T]; rw [Matrix.mul_assoc]
          rw [hass, Matrix.mul_apply, Fin.sum_univ_succ]
          have h00 : (M1 * Vemb) 0 0 = μ := by simpa using h1 0
          have hrest : ∑ x : Fin n, star (Vemb x.succ i) * (M1 * Vemb) x.succ 0 = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [h1 x.succ, if_neg (Fin.succ_ne_zero x), mul_zero]
          simp only [Matrix.conjTranspose_apply, h00, hrest, add_zero]
        rw [h2]
        refine Fin.cases ?_ ?_ i
        · change star (1 : ℂ) * μ = μ; simp
        · intro i'; change star (0 : ℂ) * μ = 0; simp
      have hT_br : ∀ i j : Fin n, T i.succ j.succ = Tbr i j := by
        intro i j
        have hMbr_T : Tbr = (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Mbr * (V : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [hMbr_eq]
          simp only [Matrix.mul_assoc]
          rw [unitary_ct_mul V, mul_one, ← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℂ)ᴴ,
              unitary_ct_mul V, one_mul]
        have hLHS : T i.succ j.succ = ∑ a : Fin n, star ((V : Matrix (Fin n) (Fin n) ℂ) a i) * (Mbr * (V : Matrix (Fin n) (Fin n) ℂ)) a j := by
          rw [show T = Vembᴴ * (M1 * Vemb) by dsimp [T]; rw [Matrix.mul_assoc],
              Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : Vembᴴ i.succ 0 = 0 := by change star (Vemb 0 i.succ) = 0; simp [Vemb]
          rw [h0, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h1 : Vembᴴ i.succ a.succ = star ((V : Matrix (Fin n) (Fin n) ℂ) a i) := by
            change star (Vemb a.succ i.succ) = _; simp [Vemb]
          have h2 : (M1 * Vemb) a.succ j.succ = (Mbr * (V : Matrix (Fin n) (Fin n) ℂ)) a j := by
            rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]; simp [Vemb, Mbr]
          rw [h1, h2]
        rw [hLHS, hMbr_T, Matrix.mul_apply]; rfl
      have hM_conj : M = (U : Matrix _ _ ℂ) * T * (U : Matrix _ _ ℂ)ᴴ := by
        have hV1 : Vemb * Vembᴴ = 1 := hVemb_mem.2
        have hU01 : U0m * U0mᴴ = 1 := unitary_mul_ct U0
        dsimp [U, T, M1]
        simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        change M = U0m * (Vemb * (Vembᴴ * (U0mᴴ * (M * (U0m * (Vemb * (Vembᴴ * U0mᴴ)))))))
        rw [← Matrix.mul_assoc Vemb Vembᴴ U0mᴴ, hV1, one_mul,
            ← Matrix.mul_assoc Vemb Vembᴴ, hV1, one_mul,
            hU01, mul_one,
            ← Matrix.mul_assoc U0m U0mᴴ M, hU01, one_mul]
      have hcp_M : M.charpoly = (Polynomial.X - Polynomial.C μ) * Mbr.charpoly := by
        have hcp1 : M.charpoly = T.charpoly := by
          rw [hM_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul, one_mul]
        rw [hcp1]
        have hcp_Tbr : Tbr.charpoly = Mbr.charpoly := by
          rw [hMbr_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul, one_mul]
        rw [← hcp_Tbr]
        unfold Matrix.charpoly
        rw [Matrix.det_succ_column_zero]
        have h0 : ∀ i : Fin (n + 1), Matrix.charmatrix T i 0 =
            if i = 0 then Polynomial.X - Polynomial.C μ else 0 := by
          intro i; refine Fin.cases ?_ ?_ i
          · simp [Matrix.charmatrix, hT_col0]
          · intro i'; simp [Matrix.charmatrix, hT_col0]
        simp only [h0, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, Fin.val_zero, pow_zero, one_mul]
        congr 2; ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix_apply, hT_br,
          Matrix.diagonal_apply, Fin.succ_inj]
      have hroots_M : M.charpoly.roots = μ ::ₘ Mbr.charpoly.roots := by
        rw [hcp_M, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero μ)
          (Matrix.charpoly_monic Mbr).ne_zero), Polynomial.roots_X_sub_C]
        simp
      refine ⟨U, T, hM_conj, ?_, ?_, ?_⟩
      · intro i j hji
        refine Fin.cases (fun h => absurd h (Fin.not_lt_zero j)) ?_ i hji
        intro i' hji'
        refine Fin.cases ?_ ?_ j hji'
        · intro _; simp [hT_col0]
        · intro j' hlt
          rw [hT_br]
          exact hTbr_ut i' j' (Fin.succ_lt_succ_iff.mp hlt)
      · intro i j hij
        refine Fin.cases ?_ ?_ i hij
        · intro hj
          refine Fin.cases (fun _ => le_rfl) ?_ j hj
          intro j' _
          rw [hT_br, hT_col0]; simp only [if_true]
          have hmem : Tbr j' j' ∈ Mbr.charpoly.roots := by
            rw [← hTbr_roots]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ j'))
          have hmemM : Tbr j' j' ∈ M.charpoly.roots.toFinset := by
            rw [Multiset.mem_toFinset, hroots_M]; exact Multiset.mem_cons_of_mem hmem
          exact hμ_max _ hmemM
        · intro i' hi
          refine Fin.cases (fun h => absurd h (Fin.not_le.mpr (Fin.succ_pos i'))) ?_ j hi
          intro j' hle
          rw [hT_br, hT_br]
          exact hTbr_anti i' j' (Fin.succ_le_succ_iff.mp hle)
      · have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
            (0 : Fin (n + 1)) ::ₘ Multiset.map Fin.succ (Finset.univ : Finset (Fin n)).val := by
          have h1 : (Finset.univ : Finset (Fin (n + 1))) =
              insert 0 (Finset.univ.image Fin.succ) := by
            ext x; refine Fin.cases ?_ ?_ x <;> simp
          have hnd : (0 : Fin (n + 1)) ∉ Finset.univ.image Fin.succ := by simp
          rw [h1, Finset.insert_val_of_notMem hnd,
              Finset.image_val_of_injOn (fun a _ b _ h => Fin.succ_injective n h)]
        rw [hroots_M, huniv, Multiset.map_cons, hT_col0, if_pos rfl]
        congr 1
        rw [Multiset.map_map]
        have : Multiset.map ((fun i : Fin (n + 1) => T i i) ∘ Fin.succ) Finset.univ.val =
            Multiset.map (fun i : Fin n => Tbr i i) Finset.univ.val := by
          congr 1; funext i; exact hT_br i i
        rw [this, hTbr_roots]

/-- Weyl's product inequality: if `μ : Fin n → ℂ` lists the eigenvalues of `M` in decreasing
modulus order, then `∏_{i < k} ‖μ i‖ ≤ ∏_{i < k} sval M i` for all `k ≤ n`. -/
private lemma weyl_prod {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin n → ℂ) (hμ_anti : Antitone (fun i => ‖μ i‖))
    (hμ_roots : Multiset.map μ Finset.univ.val = M.charpoly.roots) :
    ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), ‖μ i‖ ≤
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval M i := by
  rcases schur_sorted n M with ⟨U, T, hM, hTut, hTanti, hTroots⟩
  have hdiag_eq : (fun i : Fin n => ‖T i i‖) = (fun i : Fin n => ‖μ i‖) := by
    refine antitone_eq_of_map_eq _ _ hTanti hμ_anti ?_
    have h1 := congrArg (Multiset.map norm) (hTroots.trans hμ_roots.symm)
    simpa [Multiset.map_map, Function.comp_def] using h1
  let I0 : KIdx n k := Fin.castLEOrderEmb hk
  have hdet : (compound k T) I0 I0 = ∏ a : Fin k, T (I0 a) (I0 a) := by
    unfold compound
    have htri : (T.submatrix I0 I0).BlockTriangular id := by
      intro a b hba
      exact hTut (I0 a) (I0 b) (I0.strictMono hba)
    rw [Matrix.det_of_isUpperTriangular htri]
    rfl
  have hnorm_prod : ∏ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), ‖μ i‖ =
      ‖(compound k T) I0 I0‖ := by
    rw [hdet, norm_prod]
    symm
    refine Finset.prod_nbij (fun a : Fin k => I0 a) ?_ ?_ ?_ ?_
    · intro a _; simp [I0, a.isLt]
    · intro a _ b _ h; exact I0.injective h
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _
      have := congrFun hdiag_eq (I0 a)
      exact this
  rw [hnorm_prod]
  calc ‖(compound k T) I0 I0‖
      ≤ s0 (compound k T) := norm_entry_le_s0 _ I0 I0
    _ = s0 (compound k M) := by
          have hT : T = (U⁻¹ : unitary _).val * M * (U : Matrix _ _ ℂ) := by
            have hinv : (U⁻¹ : unitary _).val = (U : Matrix _ _ ℂ)ᴴ := rfl
            rw [hinv, hM]
            symm
            calc (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * T * (U : Matrix _ _ ℂ)ᴴ) * (U : Matrix _ _ ℂ)
                = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * T *
                    ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by simp [Matrix.mul_assoc]
              _ = T := by rw [unitary_ct_mul, one_mul, mul_one]
          rw [hT, compound_mul, compound_mul]
          exact s0_conj_unitary _ ⟨compound k _, compound_unitary k _⟩
            ⟨compound k _, compound_unitary k _⟩
    _ = ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval M i :=
          s0_compound hk M

end Sec3_Compound_Horn_Weyl


section Sec4_LoewnerHeinz_ALT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posDef_smul_real {A : Matrix ι ι ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by change ((c : ℂ) • A)ᴴ = (c : ℂ) • A; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1], fun x hx => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.lt_def]
  have hx0 := Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx)
  exact ⟨by simpa [Complex.mul_re] using mul_pos hc hx0.1,
         by simp [Complex.mul_im, ← hx0.2]⟩

private lemma posSemidef_smul_real {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by change ((c : ℂ) • A)ᴴ = (c : ℂ) • A; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1], fun x => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.le_def]
  have hx0 := Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)
  exact ⟨by simpa [Complex.mul_re] using mul_nonneg hc hx0.1,
         by simp [Complex.mul_im, ← hx0.2]⟩

private lemma mrpow_smul {A : Matrix ι ι ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    mrpow ((c : ℂ) • A) y = ((c ^ y : ℝ) : ℂ) • mrpow A y := by
  have hcA := (posDef_smul_real hA hc).posSemidef
  have hsp : (c : ℂ) • A =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    have h1 : (c : ℂ) •
        ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) =
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          ((c : ℂ) • Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [h1]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [mrpow_eq_conj_diagonal hcA hA.isHermitian.eigenvectorUnitary
      (fun i => c * hA.isHermitian.eigenvalues i) hsp y,
      mrpow_eq_spectral hA.posSemidef y]
  symm
  have h1 : ((c ^ y : ℝ) : ℂ) •
      ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        (((c ^ y : ℝ) : ℂ) • Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ y : ℝ) : ℂ))) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [h1]; congr 2; ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1; exact (Real.mul_rpow hc.le (hA.posSemidef.eigenvalues_nonneg i)).symm
  · simp [h]

private lemma posDef_le_iff_quad {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    X ≤ Y ↔ ∀ v : ι → ℂ, (star v ⬝ᵥ X *ᵥ v).re ≤ (star v ⬝ᵥ Y *ᵥ v).re := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, h⟩ v
    have hv := (Complex.le_def.mp (h v)).1
    simp only [Complex.zero_re, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hv
    linarith
  · intro h
    have hH : (Y - X).IsHermitian := hY.sub hX
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨by simp only [Complex.zero_re, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; linarith [h v], ?_⟩
    have hself : star (star v ⬝ᵥ (Y - X) *ᵥ v) = star v ⬝ᵥ (Y - X) *ᵥ v := by
      calc star (star v ⬝ᵥ (Y - X) *ᵥ v)
          = star ((Y - X) *ᵥ v) ⬝ᵥ v := by
              simp [dotProduct, star_sum, star_mul', mul_comm]
        _ = star v ⬝ᵥ (Y - X)ᴴ *ᵥ v := star_mulVec_dot _ _ _
        _ = star v ⬝ᵥ (Y - X) *ᵥ v := by rw [hH.eq]
    have him := congrArg Complex.im hself
    simp [Complex.star_def] at him
    have h0 : (star v ⬝ᵥ (Y - X) *ᵥ v).im = 0 := by linarith
    exact h0.symm

private lemma psd_le_smul_one_iff_s0_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    A ≤ (c : ℂ) • 1 ↔ s0 A ≤ c := by
  have hcone : ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
  rw [posDef_le_iff_quad hA.isHermitian hcone]
  by_cases h : 0 < Fintype.card ι
  · constructor
    · intro hq
      let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
      let i0 : ι := e.symm ⟨0, h⟩
      set v : ι → ℂ := (hA.isHermitian.eigenvectorBasis i0).ofLp
      have hv_norm : (star v ⬝ᵥ v).re = 1 := by
        have hn : ‖hA.isHermitian.eigenvectorBasis i0‖ = 1 :=
          hA.isHermitian.eigenvectorBasis.orthonormal.1 i0
        rw [← euc_norm_sq_eq (hA.isHermitian.eigenvectorBasis i0), hn, one_pow]
      have hv_eig : (star v ⬝ᵥ A *ᵥ v).re = s0 A := by
        rw [show (star v ⬝ᵥ A *ᵥ v).re = RCLike.re (star v ⬝ᵥ A *ᵥ v) from rfl,
            ← hA.isHermitian.eigenvalues_eq i0]
        change hA.isHermitian.eigenvalues₀ (e i0) = _
        simp [i0, s0, dif_pos h, sval_eq_eigs0_of_psd hA]
      have := hq v
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv_norm, mul_one] at this
      linarith
    · intro hs v
      have h1 := psd_quad_le_eigs0 hA h v
      rw [← sval_eq_eigs0_of_psd hA ⟨0, h⟩] at h1
      have h2 : s0 A = sval A ⟨0, h⟩ := by simp [s0, dif_pos h]
      rw [h2] at hs
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hs (dot_self_nonneg v))
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp [s0, dif_neg h, hc, dotProduct]

private lemma s0_pos_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (h : 0 < Fintype.card ι) :
    0 < s0 A := by
  rw [s0, dif_pos h, sval_eq_eigs0_of_psd hA.posSemidef ⟨0, h⟩]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  have hp := (posDef_iff_eigs_pos hA.1).mp hA (e.symm ⟨0, h⟩)
  change 0 < hA.isHermitian.eigenvalues₀ (e (e.symm ⟨0, h⟩)) at hp
  simpa using hp

private lemma s0_conjTranspose (A : Matrix ι ι ℂ) : s0 Aᴴ = s0 A := by
  unfold s0; split_ifs with h
  · unfold sval; congr 1
    have h1 := eigs0_mul_comm_pad A Aᴴ
      (by simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ)
      (Matrix.posSemidef_conjTranspose_mul_self A) ⟨0, h⟩
    simpa [h, Matrix.conjTranspose_conjTranspose] using h1
  · rfl

private lemma s0_smul_real (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c) :
    s0 ((c : ℂ) • A) = c * s0 A := by
  by_cases h : 0 < Fintype.card ι
  · -- direct quadratic characterization of s0
    have hbound : ∀ M : Matrix ι ι ℂ, ∀ b : ℝ, 0 ≤ b →
        (s0 M ≤ b ↔ ∀ v : ι → ℂ, (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re ≤ b ^ 2 * (star v ⬝ᵥ v).re) := by
      intro M b hb
      constructor
      · intro hm v
        exact le_trans (mulVec_norm_sq_le_s0_sq M v)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s0_nonneg M) hm 2) (dot_self_nonneg v))
      · intro hq
        have hPM := Matrix.posSemidef_conjTranspose_mul_self M
        have hle : Mᴴ * M ≤ ((b ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          rw [posDef_le_iff_quad hPM.isHermitian (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one])]
          intro v; rw [← Matrix.mulVec_mulVec, ← star_mulVec_dot]
          simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.mul_re,
            ← Complex.ofReal_pow] using hq v
        have h1 := (psd_le_smul_one_iff_s0_le hPM (sq_nonneg b)).mp hle
        rw [s0, dif_pos h, sval_eq_eigs0_of_psd hPM ⟨0, h⟩] at h1
        rw [s0, dif_pos h, sval, Real.sqrt_le_iff]
        exact ⟨hb, h1⟩
    apply le_antisymm
    · rw [hbound _ _ (mul_nonneg hc (s0_nonneg A))]
      intro v
      have h1 := mulVec_norm_sq_le_s0_sq A v
      rw [Matrix.smul_mulVec]
      have h2 : (star ((c : ℂ) • (A *ᵥ v)) ⬝ᵥ ((c : ℂ) • (A *ᵥ v))).re =
          c ^ 2 * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re := by
        have : star ((c : ℂ) • (A *ᵥ v)) ⬝ᵥ ((c : ℂ) • (A *ᵥ v)) =
            ((c ^ 2 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
          simp [dotProduct, Finset.mul_sum, Complex.star_def, Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h2]; nlinarith
    · by_cases hc0 : c = 0
      · subst hc0; simp [s0_nonneg]
      · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hb := (hbound _ _ (s0_nonneg ((c : ℂ) • A))).mp le_rfl
        have ha : s0 A ≤ s0 ((c : ℂ) • A) / c := by
          rw [hbound _ _ (div_nonneg (s0_nonneg _) hc)]
          intro v
          have hv := hb v
          rw [Matrix.smul_mulVec] at hv
          have h2 : (star ((c : ℂ) • (A *ᵥ v)) ⬝ᵥ ((c : ℂ) • (A *ᵥ v))).re =
              c ^ 2 * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re := by
            have : star ((c : ℂ) • (A *ᵥ v)) ⬝ᵥ ((c : ℂ) • (A *ᵥ v)) =
                ((c ^ 2 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
              simp [dotProduct, Finset.mul_sum, Complex.star_def, Complex.conj_ofReal]
              refine Finset.sum_congr rfl fun i _ => by push_cast; ring
            rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [h2] at hv
          have hc2 : 0 < c ^ 2 := sq_pos_of_pos hcp
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hc2]
          linarith
        exact (le_div_iff₀ hcp).mp ha |> fun h => by linarith
  · simp [s0, dif_neg h]

private lemma s0_le_one_iff_quad {M : Matrix ι ι ℂ} :
    s0 M ≤ 1 ↔ ∀ v : ι → ℂ, (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self M
  have heq : (∀ v : ι → ℂ, (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re ≤ (star v ⬝ᵥ v).re) ↔
      Mᴴ * M ≤ ((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [posDef_le_iff_quad hP.isHermitian (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one])]
    refine forall_congr' fun v => ?_
    rw [← Matrix.mulVec_mulVec, star_mulVec_dot]; simp
  rw [heq, psd_le_smul_one_iff_s0_le hP zero_le_one]
  by_cases h : 0 < Fintype.card ι
  · rw [s0, dif_pos h, s0, dif_pos h, sval_eq_eigs0_of_psd hP ⟨0, h⟩, sval]
    constructor
    · intro hs; nlinarith [Real.sqrt_nonneg (hP.isHermitian.eigenvalues₀ ⟨0, h⟩),
        Real.sq_sqrt (eigenvalues₀_nonneg hP ⟨0, h⟩)]
    · intro hs; rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by nlinarith⟩
  · simp [s0, dif_neg h]

private lemma posDef_le_iff_s0_le_one {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    X ≤ Y ↔ s0 (mrpow X (1 / 2) * mrpow Y (-1 / 2)) ≤ 1 := by
  rw [s0_le_one_iff_quad, posDef_le_iff_quad hX.1 hY.1]
  have hXh : (mrpow X (1 / 2)).PosDef := mrpow_posDef hX _
  have hYh : (mrpow Y (-1 / 2)).PosDef := mrpow_posDef hY _
  have hXsq : mrpow X (1 / 2) * mrpow X (1 / 2) = X := by
    rw [← mrpow_add hX]; norm_num; exact mrpow_one hX.posSemidef
  have hYsq : mrpow Y (-1 / 2) * mrpow Y (1 / 2) = 1 := by
    rw [← mrpow_add hY]; norm_num; exact mrpow_zero hY.posSemidef
  have hYsq2 : mrpow Y (-1 / 2) * Y * mrpow Y (-1 / 2) = 1 := by
    calc mrpow Y (-1 / 2) * Y * mrpow Y (-1 / 2)
        = mrpow Y (-1 / 2) * mrpow Y 1 * mrpow Y (-1 / 2) := by rw [mrpow_one hY.posSemidef]
      _ = mrpow Y ((-1 / 2) + 1 + (-1 / 2)) := by rw [← mrpow_add hY, ← mrpow_add hY]
      _ = 1 := by norm_num; exact mrpow_zero hY.posSemidef
  have hlhs : ∀ v : ι → ℂ,
      star ((mrpow X (1 / 2) * mrpow Y (-1 / 2)) *ᵥ v) ⬝ᵥ
        ((mrpow X (1 / 2) * mrpow Y (-1 / 2)) *ᵥ v) =
      star (mrpow Y (-1 / 2) *ᵥ v) ⬝ᵥ X *ᵥ (mrpow Y (-1 / 2) *ᵥ v) := fun v => by
    rw [← Matrix.mulVec_mulVec, star_mulVec_dot, hXh.1, Matrix.mulVec_mulVec, hXsq]
  have hrhs : ∀ v : ι → ℂ,
      star v ⬝ᵥ v = star (mrpow Y (-1 / 2) *ᵥ v) ⬝ᵥ Y *ᵥ (mrpow Y (-1 / 2) *ᵥ v) := fun v => by
    calc star v ⬝ᵥ v
        = star v ⬝ᵥ (mrpow Y (-1 / 2) * Y * mrpow Y (-1 / 2)) *ᵥ v := by rw [hYsq2, Matrix.one_mulVec]
      _ = star v ⬝ᵥ mrpow Y (-1 / 2) *ᵥ (Y *ᵥ (mrpow Y (-1 / 2) *ᵥ v)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = star (mrpow Y (-1 / 2) *ᵥ v) ⬝ᵥ Y *ᵥ (mrpow Y (-1 / 2) *ᵥ v) := by
            rw [star_mulVec_dot, hYh.1]
  constructor
  · intro hle v; rw [hlhs, hrhs]; exact hle (mrpow Y (-1 / 2) *ᵥ v)
  · intro hs w
    have hw : mrpow Y (-1 / 2) *ᵥ (mrpow Y (1 / 2) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, hYsq, Matrix.one_mulVec]
    have h0 := hs (mrpow Y (1 / 2) *ᵥ w)
    rw [hlhs, hrhs, hw] at h0; exact h0

private lemma eig_norm_le_s0 {M : Matrix ι ι ℂ} {v : ι → ℂ} {μ : ℂ}
    (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) : ‖μ‖ ≤ s0 M := by
  have h := mulVec_norm_sq_le_s0_sq M v
  rw [heig] at h
  have hl : (star (μ • v) ⬝ᵥ (μ • v)).re = ‖μ‖ ^ 2 * (star v ⬝ᵥ v).re := by
    have : star (μ • v) ⬝ᵥ (μ • v) = (star μ * μ) * (star v ⬝ᵥ v) := by
      simp [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hl] at h
  have hvpos : 0 < (star v ⬝ᵥ v).re :=
    lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm ((dot_self_eq_zero_iff v).not.mpr hv))
  have hsq : ‖μ‖ ^ 2 ≤ s0 M ^ 2 := by nlinarith
  nlinarith [norm_nonneg μ, s0_nonneg M]

private lemma posDef_conj_le_conj {A X Y : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hle : X ≤ Y) :
    A * X * A ≤ A * Y * A := by
  have hAX : (A * X * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hX.eq,
        Matrix.mul_assoc]
  have hAY : (A * Y * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hY.eq,
        Matrix.mul_assoc]
  rw [posDef_le_iff_quad hAX hAY]
  rw [posDef_le_iff_quad hX hY] at hle
  intro v
  have h1 : star v ⬝ᵥ (A * X * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ X *ᵥ (A *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_mulVec_dot, hA.eq]
  have h2 : star v ⬝ᵥ (A * Y * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Y *ᵥ (A *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_mulVec_dot, hA.eq]
  rw [h1, h2]; exact hle (A *ᵥ v)

private lemma loewner_heinz_mid {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef)
    {s t : ℝ} (hs : mrpow X s ≤ mrpow Y s) (ht : mrpow X t ≤ mrpow Y t) :
    mrpow X ((s + t) / 2) ≤ mrpow Y ((s + t) / 2) := by
  set u : ℝ := (s + t) / 2
  have hXs_s0 : s0 (mrpow X (s / 2) * mrpow Y (-s / 2)) ≤ 1 := by
    have h0 := (posDef_le_iff_s0_le_one (mrpow_posDef hX s) (mrpow_posDef hY s)).mp hs
    rw [mrpow_mul hX, mrpow_mul hY,
        show s * (1 / 2) = s / 2 by ring, show s * (-1 / 2) = -s / 2 by ring] at h0
    exact h0
  have hXt_s0 : s0 (mrpow X (t / 2) * mrpow Y (-t / 2)) ≤ 1 := by
    have h0 := (posDef_le_iff_s0_le_one (mrpow_posDef hX t) (mrpow_posDef hY t)).mp ht
    rw [mrpow_mul hX, mrpow_mul hY,
        show t * (1 / 2) = t / 2 by ring, show t * (-1 / 2) = -t / 2 by ring] at h0
    exact h0
  have hYs_s0 : s0 (mrpow Y (-s / 2) * mrpow X (s / 2)) ≤ 1 := by
    have hct : (mrpow X (s / 2) * mrpow Y (-s / 2))ᴴ = mrpow Y (-s / 2) * mrpow X (s / 2) := by
      rw [Matrix.conjTranspose_mul, (mrpow_posDef hY _).1, (mrpow_posDef hX _).1]
    rw [← hct, s0_conjTranspose]; exact hXs_s0
  set M : Matrix ι ι ℂ := mrpow Y (-u / 2) * mrpow X u * mrpow Y (-u / 2)
  have hM : M.PosDef := posDef_conj_posDef (mrpow_posDef hY (-u / 2)) (mrpow_posDef hX u)
  have hM_le_one : M ≤ (1 : Matrix ι ι ℂ) := by
    have h1 : M ≤ ((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [psd_le_smul_one_iff_s0_le hM.posSemidef zero_le_one]
      by_cases hcard : 0 < Fintype.card ι
      · rw [s0, dif_pos hcard, sval_eq_eigs0_of_psd hM.posSemidef ⟨0, hcard⟩]
        let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
        let i0 : ι := e.symm ⟨0, hcard⟩
        set v : ι → ℂ := (hM.isHermitian.eigenvectorBasis i0).ofLp
        have hv_ne : v ≠ 0 := by
          intro h0
          have hn := hM.isHermitian.eigenvectorBasis.orthonormal.1 i0
          have : ‖hM.isHermitian.eigenvectorBasis i0‖ = 0 := by
            rw [← sq_eq_zero_iff, euc_norm_sq_eq]
            change (star v ⬝ᵥ v).re = 0; rw [h0]; simp
          linarith
        have hMv : M *ᵥ v = ((hM.isHermitian.eigenvalues₀ ⟨0, hcard⟩ : ℝ) : ℂ) • v := by
          have := hM.isHermitian.mulVec_eigenvectorBasis i0
          have he : hM.isHermitian.eigenvalues i0 = hM.isHermitian.eigenvalues₀ ⟨0, hcard⟩ := by
            change hM.isHermitian.eigenvalues₀ (e i0) = _; simp [i0]
          rw [he] at this; exact this
        set R : Matrix ι ι ℂ := mrpow Y ((u - s) / 2)
        have hR : R.PosDef := mrpow_posDef hY _
        set w : ι → ℂ := R *ᵥ v
        have hw_ne : w ≠ 0 := fun h0 => hv_ne (Matrix.mulVec_injective_of_isUnit hR.isUnit (by simpa using h0))
        set P : Matrix ι ι ℂ := (mrpow Y (-s / 2) * mrpow X (s / 2)) * (mrpow X (t / 2) * mrpow Y (-t / 2))
        have hPR : P * R = R * M := by
          dsimp [P, R, M]
          have hL : mrpow Y (-s / 2) * mrpow X (s / 2) * (mrpow X (t / 2) * mrpow Y (-t / 2)) *
              mrpow Y ((u - s) / 2) = mrpow Y (-s / 2) * mrpow X u * mrpow Y (-u / 2) := by
            calc mrpow Y (-s / 2) * mrpow X (s / 2) * (mrpow X (t / 2) * mrpow Y (-t / 2)) * mrpow Y ((u - s) / 2)
                = mrpow Y (-s / 2) * (mrpow X (s / 2) * mrpow X (t / 2)) *
                    (mrpow Y (-t / 2) * mrpow Y ((u - s) / 2)) := by simp [Matrix.mul_assoc]
              _ = mrpow Y (-s / 2) * mrpow X (s / 2 + t / 2) *
                    mrpow Y (-t / 2 + (u - s) / 2) := by rw [← mrpow_add hX, ← mrpow_add hY]
              _ = mrpow Y (-s / 2) * mrpow X u * mrpow Y (-u / 2) := by
                    have h1 : s / 2 + t / 2 = u := by dsimp [u]; ring
                    have h2 : -t / 2 + (u - s) / 2 = -u / 2 := by dsimp [u]; ring
                    rw [h1, h2]
          have hRh : mrpow Y ((u - s) / 2) * (mrpow Y (-u / 2) * mrpow X u * mrpow Y (-u / 2)) =
              mrpow Y (-s / 2) * mrpow X u * mrpow Y (-u / 2) := by
            calc mrpow Y ((u - s) / 2) * (mrpow Y (-u / 2) * mrpow X u * mrpow Y (-u / 2))
                = (mrpow Y ((u - s) / 2) * mrpow Y (-u / 2)) * mrpow X u * mrpow Y (-u / 2) := by
                    simp [Matrix.mul_assoc]
              _ = mrpow Y ((u - s) / 2 + (-u / 2)) * mrpow X u * mrpow Y (-u / 2) := by rw [← mrpow_add hY]
              _ = mrpow Y (-s / 2) * mrpow X u * mrpow Y (-u / 2) := by
                    rw [show (u - s) / 2 + -u / 2 = -s / 2 by ring]
          exact hL.trans hRh.symm
        have hPw : P *ᵥ w = ((hM.isHermitian.eigenvalues₀ ⟨0, hcard⟩ : ℝ) : ℂ) • w := by
          calc P *ᵥ (R *ᵥ v) = (P * R) *ᵥ v := Matrix.mulVec_mulVec _ _ _
            _ = (R * M) *ᵥ v := by rw [hPR]
            _ = R *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = R *ᵥ (((hM.isHermitian.eigenvalues₀ ⟨0, hcard⟩ : ℝ) : ℂ) • v) := by rw [hMv]
            _ = ((hM.isHermitian.eigenvalues₀ ⟨0, hcard⟩ : ℝ) : ℂ) • (R *ᵥ v) := Matrix.mulVec_smul _ _ _
        have hnorm := eig_norm_le_s0 hw_ne hPw
        rw [Complex.norm_real, Real.norm_of_nonneg (eigenvalues₀_nonneg hM.posSemidef ⟨0, hcard⟩)] at hnorm
        calc hM.isHermitian.eigenvalues₀ ⟨0, hcard⟩
            ≤ s0 P := hnorm
          _ ≤ s0 (mrpow Y (-s / 2) * mrpow X (s / 2)) * s0 (mrpow X (t / 2) * mrpow Y (-t / 2)) :=
                s0_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hYs_s0 hXt_s0 (s0_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · simp [s0, dif_neg hcard]
    rw [Complex.ofReal_one, one_smul] at h1; exact h1
  have hconj := posDef_conj_le_conj (mrpow_posDef hY (u / 2)).1 hM.1 Matrix.isHermitian_one hM_le_one
  have hl : mrpow Y (u / 2) * M * mrpow Y (u / 2) = mrpow X u := by
    dsimp [M]
    calc mrpow Y (u / 2) * (mrpow Y (-u / 2) * mrpow X u * mrpow Y (-u / 2)) * mrpow Y (u / 2)
        = (mrpow Y (u / 2) * mrpow Y (-u / 2)) * mrpow X u *
            (mrpow Y (-u / 2) * mrpow Y (u / 2)) := by simp [Matrix.mul_assoc]
      _ = mrpow Y (u / 2 + (-u / 2)) * mrpow X u * mrpow Y (-u / 2 + u / 2) := by
            rw [← mrpow_add hY, ← mrpow_add hY]
      _ = mrpow X u := by
            rw [show u / 2 + -u / 2 = 0 by ring, show -u / 2 + u / 2 = 0 by ring,
                mrpow_zero hY.posSemidef, one_mul, mul_one]
  have hr : mrpow Y (u / 2) * (1 : Matrix ι ι ℂ) * mrpow Y (u / 2) = mrpow Y u := by
    rw [mul_one, ← mrpow_add hY, show u / 2 + u / 2 = u by ring]
  rwa [hl, hr] at hconj

private lemma loewner_heinz_dyadic {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : X ≤ Y) : ∀ d k : ℕ, k ≤ 2 ^ d →
      mrpow X ((k : ℝ) / (2 : ℝ) ^ d) ≤ mrpow Y ((k : ℝ) / (2 : ℝ) ^ d)
  | 0, k, hk => by
      interval_cases k
      · simp [mrpow_zero hX.posSemidef, mrpow_zero hY.posSemidef]
      · simpa [mrpow_one hX.posSemidef, mrpow_one hY.posSemidef] using hXY
  | d + 1, k, hk => by
      by_cases he : Even k
      · rcases he with ⟨m, rfl⟩
        have hm : m ≤ 2 ^ d := by
          have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
          omega
        have h := loewner_heinz_dyadic hX hY hXY d m hm
        have heq : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1) = (m : ℝ) / (2 : ℝ) ^ d := by
          push_cast; rw [pow_succ]; ring
        rwa [heq]
      · rcases Nat.not_even_iff_odd.mp he with ⟨m, rfl⟩
        have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        have hm : m ≤ 2 ^ d := by omega
        have hm1 : m + 1 ≤ 2 ^ d := by omega
        have hmid := loewner_heinz_mid hX hY
          (loewner_heinz_dyadic hX hY hXY d m hm)
          (loewner_heinz_dyadic hX hY hXY d (m + 1) hm1)
        have heq : ((m : ℝ) / (2 : ℝ) ^ d + ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) / 2 =
            ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (d + 1) := by
          push_cast; rw [pow_succ]; ring
        rwa [heq] at hmid

private lemma loewner_heinz {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : X ≤ Y) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : mrpow X s ≤ mrpow Y s := by
  let q : ℕ → ℝ := fun d => ((Nat.floor (s * (2 : ℝ) ^ d) : ℕ) : ℝ) / (2 : ℝ) ^ d
  have hq_le : ∀ d, mrpow X (q d) ≤ mrpow Y (q d) := fun d => by
    apply loewner_heinz_dyadic hX hY hXY d
    exact Nat.floor_le_of_le (by push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d])
  have hq_tend : Tendsto q atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun d : ℕ => s - (1 / 2 : ℝ) ^ d) (h := fun _ => s) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := s)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    · intro d; dsimp [q]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hf : s * (2 : ℝ) ^ d - 1 < (Nat.floor (s * (2 : ℝ) ^ d) : ℝ) := Nat.sub_one_lt_floor _
      rw [one_div, inv_pow, le_div_iff₀ hpow]
      have : (s - ((2 : ℝ) ^ d)⁻¹) * (2 : ℝ) ^ d = s * (2 : ℝ) ^ d - 1 := by field_simp
      linarith
    · intro d; dsimp [q]; rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  rw [posDef_le_iff_quad (mrpow_posDef hX s).1 (mrpow_posDef hY s).1]
  intro v
  have hcont_quad : ∀ Z : Matrix ι ι ℂ, Z.PosDef →
      Continuous (fun y : ℝ => (star v ⬝ᵥ mrpow Z y *ᵥ v).re) := fun Z hZ => by
    have hcM := continuous_mrpow_exp hZ
    have hmul : Continuous (fun y : ℝ => mrpow Z y *ᵥ v) :=
      continuous_pi fun i => continuous_finset_sum _ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp hcM)).mul continuous_const
    exact Complex.continuous_re.comp
      (continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hmul))
  exact le_of_tendsto_of_tendsto
    ((hcont_quad X hX).continuousAt.tendsto.comp hq_tend)
    ((hcont_quad Y hY).continuousAt.tendsto.comp hq_tend)
    (Eventually.of_forall fun d =>
      (posDef_le_iff_quad (mrpow_posDef hX _).1 (mrpow_posDef hY _).1).mp (hq_le d) v)

private lemma cordes_op {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {r : ℝ} (hr : 1 ≤ r) :
    s0 (A * B * A) ^ r ≤ s0 (mrpow A r * mrpow B r * mrpow A r) := by
  by_cases h : 0 < Fintype.card ι
  · set M : Matrix ι ι ℂ := mrpow A r * mrpow B r * mrpow A r
    have hM : M.PosDef := posDef_conj_posDef (mrpow_posDef hA r) (mrpow_posDef hB r)
    set c : ℝ := s0 M
    have hc_pos : 0 < c := s0_pos_of_posDef hM h
    have hM_le : M ≤ (c : ℂ) • 1 := (psd_le_smul_one_iff_s0_le hM.posSemidef hc_pos.le).mpr le_rfl
    have h1 := posDef_conj_le_conj (mrpow_posDef hA (-r)).1 hM.1
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.conjTranspose_one]) hM_le
    have hl1 : mrpow A (-r) * M * mrpow A (-r) = mrpow B r := by
      dsimp [M]
      calc mrpow A (-r) * (mrpow A r * mrpow B r * mrpow A r) * mrpow A (-r)
          = (mrpow A (-r) * mrpow A r) * mrpow B r * (mrpow A r * mrpow A (-r)) := by
              simp [Matrix.mul_assoc]
        _ = mrpow B r := by
              rw [← mrpow_add hA, ← mrpow_add hA, neg_add_cancel, add_neg_cancel,
                  mrpow_zero hA.posSemidef, one_mul, mul_one]
    have hr1 : mrpow A (-r) * ((c : ℂ) • 1) * mrpow A (-r) = (c : ℂ) • mrpow A (-2 * r) := by
      rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, ← mrpow_add hA]; congr 2; ring
    rw [hl1, hr1] at h1
    have hcp : ((c : ℂ) • mrpow A (-2 * r)).PosDef := posDef_smul_real (mrpow_posDef hA (-2 * r)) hc_pos
    have hlh := loewner_heinz (mrpow_posDef hB r) hcp h1
      (by positivity : 0 ≤ 1 / r) (div_le_one_of_le₀ hr (by linarith))
    have hB_le : B ≤ ((c ^ (1 / r) : ℝ) : ℂ) • mrpow A (-2) := by
      rw [mrpow_mul hB, mul_one_div_cancel (by linarith : r ≠ 0), mrpow_one hB.posSemidef,
          mrpow_smul (mrpow_posDef hA (-2 * r)) hc_pos (1 / r), mrpow_mul hA,
          show (-2 * r) * (1 / r) = -2 by field_simp] at hlh
      exact hlh
    have h2 := posDef_conj_le_conj hA.1 hB.1 (posDef_smul_real (mrpow_posDef hA (-2)) (Real.rpow_pos_of_pos hc_pos _)).1 hB_le
    have hr2 : A * (((c ^ (1 / r) : ℝ) : ℂ) • mrpow A (-2)) * A = ((c ^ (1 / r) : ℝ) : ℂ) • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc A * mrpow A (-2) * A = mrpow A 1 * mrpow A (-2) * mrpow A 1 := by rw [mrpow_one hA.posSemidef]
        _ = mrpow A (1 + (-2) + 1) := by rw [← mrpow_add hA, ← mrpow_add hA]
        _ = 1 := by norm_num; exact mrpow_zero hA.posSemidef
    rw [hr2] at h2
    have hs := (psd_le_smul_one_iff_s0_le (posDef_conj_posDef hA hB).posSemidef
      (Real.rpow_nonneg hc_pos.le _)).mp h2
    calc s0 (A * B * A) ^ r
        ≤ (c ^ (1 / r)) ^ r := Real.rpow_le_rpow (s0_nonneg _) hs (by linarith)
      _ = c := by rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel (by linarith : r ≠ 0), Real.rpow_one]
  · simp [s0, dif_neg h, Real.zero_rpow (by linarith : r ≠ 0)]

private lemma alt_prod {n k : ℕ} (hk : k ≤ n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : 1 ≤ r) :
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow (A * B * A) r) i ≤
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow A r * mrpow B r * mrpow A r) i := by
  have hABA : (A * B * A).PosDef := posDef_conj_posDef hA hB
  have hl : ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow (A * B * A) r) i = s0 (compound k (A * B * A)) ^ r := by
    rw [s0_compound hk (A * B * A), ← Real.finsetProd_rpow _ _ (fun i _ => sval_nonneg _ i) r]
    refine Finset.prod_congr rfl fun i _ => sval_mrpow_of_psd hABA.posSemidef (by linarith) i
  have hrhs : ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow A r * mrpow B r * mrpow A r) i =
      s0 (mrpow (compound k A) r * mrpow (compound k B) r * mrpow (compound k A) r) := by
    rw [← s0_compound hk, compound_mul, compound_mul,
        compound_mrpow k hA.posSemidef r, compound_mrpow k hB.posSemidef r]
  rw [hl, hrhs, compound_mul, compound_mul]
  exact cordes_op (compound_posDef k hA) (compound_posDef k hB) hr

/-- Generalized geometric mean using `mrpow`, polymorphic in `{ι : Type*}`. -/
private noncomputable def gmR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  mrpow A (1 / 2) * mrpow (mrpow A (-1 / 2) * B * mrpow A (-1 / 2)) (1 / 2) * mrpow A (1 / 2)

private lemma gmR_eq_stmt {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    gmR A B = OMA.S_arxiv_2210_14023_c2.geometricMean A B := by
  have hP : CFC.sqrt A = mrpow A (1 / 2) := (mrpow_half_eq_sqrt hA.posSemidef).symm
  have hPi : (CFC.sqrt A)⁻¹ = mrpow A (-1 / 2) := by
    rw [hP, ← mrpow_neg_one_eq_inv (mrpow_posDef hA (1 / 2)), mrpow_mul hA]; norm_num
  have hM : (mrpow A (-1 / 2) * B * mrpow A (-1 / 2)).PosDef :=
    posDef_conj_posDef (mrpow_posDef hA (-1 / 2)) hB
  unfold gmR OMA.S_arxiv_2210_14023_c2.geometricMean
  dsimp only; rw [hPi, hP, mrpow_half_eq_sqrt hM.posSemidef]

private lemma gmR_posDef {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (gmR A B).PosDef :=
  posDef_conj_posDef (mrpow_posDef hA (1 / 2))
    (mrpow_posDef (posDef_conj_posDef (mrpow_posDef hA (-1 / 2)) hB) (1 / 2))

private lemma gmR_op_le_half {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    s0 (gmR A B) ≤ s0 (mrpow (mrpow A (1 / 2) * B * mrpow A (1 / 2)) (1 / 2)) := by
  by_cases h : 0 < Fintype.card ι
  · set M : Matrix ι ι ℂ := mrpow A (1 / 2) * B * mrpow A (1 / 2)
    have hM : M.PosDef := posDef_conj_posDef (mrpow_posDef hA (1 / 2)) hB
    set c : ℝ := s0 M
    have hc_pos : 0 < c := s0_pos_of_posDef hM h
    have hM_le : M ≤ (c : ℂ) • 1 := (psd_le_smul_one_iff_s0_le hM.posSemidef hc_pos.le).mpr le_rfl
    have h1 := posDef_conj_le_conj (mrpow_posDef hA (-1)).1 hM.1
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.conjTranspose_one]) hM_le
    have hl1 : mrpow A (-1) * M * mrpow A (-1) = mrpow A (-1 / 2) * B * mrpow A (-1 / 2) := by
      dsimp [M]
      calc mrpow A (-1) * (mrpow A (1 / 2) * B * mrpow A (1 / 2)) * mrpow A (-1)
          = (mrpow A (-1) * mrpow A (1 / 2)) * B * (mrpow A (1 / 2) * mrpow A (-1)) := by
              simp [Matrix.mul_assoc]
        _ = mrpow A (-1 / 2) * B * mrpow A (-1 / 2) := by
              rw [← mrpow_add hA, ← mrpow_add hA]; congr 2 <;> norm_num
    have hr1 : mrpow A (-1) * ((c : ℂ) • 1) * mrpow A (-1) = (c : ℂ) • mrpow A (-2) := by
      rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, ← mrpow_add hA]; congr 2; norm_num
    rw [hl1, hr1] at h1
    have hlh := loewner_heinz (posDef_conj_posDef (mrpow_posDef hA (-1 / 2)) hB)
      (posDef_smul_real (mrpow_posDef hA (-2)) hc_pos) h1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [mrpow_smul (mrpow_posDef hA (-2)) hc_pos (1 / 2), mrpow_mul hA,
        show (-2 : ℝ) * (1 / 2) = -1 by norm_num] at hlh
    have h2 := posDef_conj_le_conj (mrpow_posDef hA (1 / 2)).1
      (mrpow_posDef (posDef_conj_posDef (mrpow_posDef hA (-1 / 2)) hB) (1 / 2)).1
      (posDef_smul_real (mrpow_posDef hA (-1)) (Real.rpow_pos_of_pos hc_pos _)).1 hlh
    have hr2 : mrpow A (1 / 2) * (((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) • mrpow A (-1)) * mrpow A (1 / 2) =
        ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      rw [← mrpow_add hA, ← mrpow_add hA]; norm_num; exact mrpow_zero hA.posSemidef
    rw [hr2] at h2
    have hgm := (psd_le_smul_one_iff_s0_le (gmR_posDef hA hB).posSemidef (Real.rpow_nonneg hc_pos.le _)).mp h2
    have hrhs_eq : s0 (mrpow M (1 / 2)) = c ^ (1 / 2 : ℝ) := by
      rw [s0, dif_pos h, sval_mrpow_of_psd hM.posSemidef (by norm_num)]
      dsimp [c]; rw [s0, dif_pos h]
    rwa [hrhs_eq]
  · simp [s0, dif_neg h]

private lemma gmR_le_half_prod {n k : ℕ} (hk : k ≤ n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (gmR A B) i ≤
    ∏ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow (mrpow A (1 / 2) * B * mrpow A (1 / 2)) (1 / 2)) i := by
  have hcomp_gm : compound k (gmR A B) = gmR (compound k A) (compound k B) := by
    unfold gmR
    rw [compound_mul, compound_mul, compound_mrpow k hA.posSemidef,
        compound_mrpow k (posDef_conj_posDef (mrpow_posDef hA (-1 / 2)) hB).posSemidef,
        compound_mul, compound_mul, compound_mrpow k hA.posSemidef]
  have hcomp_r : compound k (mrpow (mrpow A (1 / 2) * B * mrpow A (1 / 2)) (1 / 2)) =
      mrpow (mrpow (compound k A) (1 / 2) * compound k B * mrpow (compound k A) (1 / 2)) (1 / 2) := by
    rw [compound_mrpow k (posDef_conj_posDef (mrpow_posDef hA (1 / 2)) hB).posSemidef,
        compound_mul, compound_mul, compound_mrpow k hA.posSemidef]
  rw [← s0_compound hk, ← s0_compound hk, hcomp_gm, hcomp_r]
  exact gmR_op_le_half (compound_posDef k hA) (compound_posDef k hB)

private lemma ando_concavity_sum {m n : ℕ} (hm : 1 ≤ m) (A B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) :
    ∑ i : Fin m, gmR (A i) (B i) ≤ gmR (∑ i : Fin m, A i) (∑ i : Fin m, B i) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have posDef_sum : ∀ F : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ i, (F i).PosDef) →
      (∑ i : Fin m, F i).PosDef := fun F hF => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hF i).1
    · rw [Matrix.sum_mulVec, dotProduct_sum]
      have hpos : ∀ i ∈ Finset.univ, (0 : ℂ) < star x ⬝ᵥ F i *ᵥ x :=
        fun i _ => (Matrix.posDef_iff_dotProduct_mulVec.mp (hF i)).2 hx
      rw [Complex.lt_def]
      refine ⟨by simpa [Complex.re_sum] using Finset.sum_pos (fun i hi => (Complex.lt_def.mp (hpos i hi)).1) Finset.univ_nonempty,
              by simpa [Complex.im_sum] using (Finset.sum_eq_zero fun i hi => (Complex.lt_def.mp (hpos i hi)).2.symm).symm⟩
  set SA := ∑ i : Fin m, A i
  set SB := ∑ i : Fin m, B i
  set G := ∑ i : Fin m, gmR (A i) (B i)
  have hSA : SA.PosDef := posDef_sum A hA
  have hSB : SB.PosDef := posDef_sum B hB
  have hG : G.PosDef := posDef_sum (fun i => gmR (A i) (B i)) (fun i => gmR_posDef (hA i) (hB i))
  have hquad_i : ∀ (i : Fin m) (x y : Fin n → ℂ),
      0 ≤ (star x ⬝ᵥ A i *ᵥ x).re + 2 * (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y).re + (star y ⬝ᵥ B i *ᵥ y).re := by
    intro i x y
    set Pi := mrpow (A i) (1 / 2)
    set Mi := mrpow (mrpow (A i) (-1 / 2) * B i * mrpow (A i) (-1 / 2)) (1 / 2)
    have hPi : Pi.PosDef := mrpow_posDef (hA i) _
    have hMi : Mi.PosDef := mrpow_posDef (posDef_conj_posDef (mrpow_posDef (hA i) _) (hB i)) _
    have hPisq : Pi * Pi = A i := by
      dsimp [Pi]; rw [← mrpow_add (hA i)]; norm_num; exact mrpow_one (hA i).posSemidef
    have hMisq : Mi * Mi = mrpow (A i) (-1 / 2) * B i * mrpow (A i) (-1 / 2) := by
      dsimp [Mi]; rw [← mrpow_add (posDef_conj_posDef (mrpow_posDef (hA i) _) (hB i))]
      norm_num; exact mrpow_one (posDef_conj_posDef (mrpow_posDef (hA i) _) (hB i)).posSemidef
    set z : Fin n → ℂ := Pi *ᵥ x + (Mi * Pi) *ᵥ y
    have hnn := dot_self_nonneg z
    have hexp : star z ⬝ᵥ z =
        star x ⬝ᵥ A i *ᵥ x + star x ⬝ᵥ gmR (A i) (B i) *ᵥ y +
        star (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y) + star y ⬝ᵥ B i *ᵥ y := by
      dsimp [z]
      simp only [star_add, add_dotProduct, dotProduct_add]
      have ht1 : star (Pi *ᵥ x) ⬝ᵥ (Pi *ᵥ x) = star x ⬝ᵥ A i *ᵥ x := by
        rw [star_mulVec_dot, hPi.1, Matrix.mulVec_mulVec, hPisq]
      have ht2 : star (Pi *ᵥ x) ⬝ᵥ ((Mi * Pi) *ᵥ y) = star x ⬝ᵥ gmR (A i) (B i) *ᵥ y := by
        rw [star_mulVec_dot, hPi.1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        rfl
      have ht3 : star ((Mi * Pi) *ᵥ y) ⬝ᵥ (Pi *ᵥ x) = star (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y) := by
        rw [← ht2]; simp [dotProduct, star_sum, star_mul', mul_comm]
      have ht4 : star ((Mi * Pi) *ᵥ y) ⬝ᵥ ((Mi * Pi) *ᵥ y) = star y ⬝ᵥ B i *ᵥ y := by
        rw [star_mulVec_dot, Matrix.conjTranspose_mul, hPi.1, hMi.1, Matrix.mulVec_mulVec]
        have hprod : Pi * Mi * (Mi * Pi) = B i := by
          calc Pi * Mi * (Mi * Pi) = Pi * (Mi * Mi) * Pi := by simp [Matrix.mul_assoc]
            _ = (Pi * mrpow (A i) (-1 / 2)) * B i * (mrpow (A i) (-1 / 2) * Pi) := by
                  rw [hMisq]; simp [Matrix.mul_assoc]
            _ = B i := by
                  dsimp [Pi]
                  rw [← mrpow_add (hA i), ← mrpow_add (hA i)]; norm_num
                  rw [mrpow_zero (hA i).posSemidef, one_mul, mul_one]
        rw [hprod]
      rw [ht1, ht2, ht3, ht4]; simp only [Complex.star_def]; ring
    rw [hexp] at hnn
    have hre_conj : ∀ w : ℂ, (w + star w).re = 2 * w.re := fun w => by
      simp [Complex.star_def]; ring
    simp only [Complex.add_re] at hnn
    have h2 : (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y).re + (star (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y)).re =
        2 * (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y).re := by
      have : (star (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y)).re = (star x ⬝ᵥ gmR (A i) (B i) *ᵥ y).re := by
        simp [Complex.star_def]
      linarith
    linarith
  have hquad : ∀ x y : Fin n → ℂ,
      0 ≤ (star x ⬝ᵥ SA *ᵥ x).re + 2 * (star x ⬝ᵥ G *ᵥ y).re + (star y ⬝ᵥ SB *ᵥ y).re := by
    intro x y
    have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hquad_i i x y
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    simpa [SA, SB, G, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] using hs
  have hG_inv_le : G * SA⁻¹ * G ≤ SB := by
    have hL_herm : (G * SA⁻¹ * G).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hG.1, hSA.inv.1, Matrix.mul_assoc]
    rw [posDef_le_iff_quad hL_herm hSB.1]
    intro y
    have h0 := hquad (-(SA⁻¹ *ᵥ (G *ᵥ y))) y
    have hdet : IsUnit SA.det := (Matrix.isUnit_iff_isUnit_det SA).mp hSA.isUnit
    have h1 : star (-(SA⁻¹ *ᵥ (G *ᵥ y))) ⬝ᵥ SA *ᵥ (-(SA⁻¹ *ᵥ (G *ᵥ y))) =
        star y ⬝ᵥ (G * SA⁻¹ * G) *ᵥ y := by
      simp only [star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      have hSAinv : SA *ᵥ (SA⁻¹ *ᵥ (G *ᵥ y)) = G *ᵥ y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv SA hdet, Matrix.one_mulVec]
      rw [hSAinv, star_mulVec_dot, hSA.inv.1, Matrix.mulVec_mulVec,
          star_mulVec_dot, hG.1, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : star (-(SA⁻¹ *ᵥ (G *ᵥ y))) ⬝ᵥ G *ᵥ y = -(star y ⬝ᵥ (G * SA⁻¹ * G) *ᵥ y) := by
      simp only [star_neg, neg_dotProduct]
      congr 1
      rw [star_mulVec_dot, hSA.inv.1, Matrix.mulVec_mulVec, star_mulVec_dot, hG.1,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h2, Complex.neg_re] at h0; linarith
  have hconj := posDef_conj_le_conj (mrpow_posDef hSA (-1 / 2)).1
    (posDef_conj_posDef hG hSA.inv).1 hSB.1 hG_inv_le
  set Z : Matrix (Fin n) (Fin n) ℂ := mrpow SA (-1 / 2) * G * mrpow SA (-1 / 2)
  have hZ : Z.PosDef := posDef_conj_posDef (mrpow_posDef hSA (-1 / 2)) hG
  have hZsq : Z * Z = mrpow SA (-1 / 2) * (G * SA⁻¹ * G) * mrpow SA (-1 / 2) := by
    have hinv : mrpow SA (-1 / 2) * mrpow SA (-1 / 2) = SA⁻¹ := by
      rw [← mrpow_add hSA]; norm_num; exact mrpow_neg_one_eq_inv hSA
    dsimp [Z]
    calc mrpow SA (-1 / 2) * G * mrpow SA (-1 / 2) * (mrpow SA (-1 / 2) * G * mrpow SA (-1 / 2))
        = mrpow SA (-1 / 2) * (G * (mrpow SA (-1 / 2) * mrpow SA (-1 / 2)) * G) * mrpow SA (-1 / 2) := by
            simp [Matrix.mul_assoc]
      _ = mrpow SA (-1 / 2) * (G * SA⁻¹ * G) * mrpow SA (-1 / 2) := by rw [hinv]
  rw [← hZsq] at hconj
  have hZ2_pos : (Z * Z).PosDef := by
    rw [← sq, ← mrpow_two hZ.posSemidef]; exact mrpow_posDef hZ 2
  have hW_pos : (mrpow SA (-1 / 2) * SB * mrpow SA (-1 / 2)).PosDef :=
    posDef_conj_posDef (mrpow_posDef hSA (-1 / 2)) hSB
  have hlh := loewner_heinz hZ2_pos hW_pos hconj
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hZ_eq : mrpow (Z * Z) (1 / 2) = Z := by
    rw [← sq, ← mrpow_two hZ.posSemidef, mrpow_mul hZ]; norm_num; exact mrpow_one hZ.posSemidef
  rw [hZ_eq] at hlh
  have hfin := posDef_conj_le_conj (mrpow_posDef hSA (1 / 2)).1 hZ.1
    (mrpow_posDef (posDef_conj_posDef (mrpow_posDef hSA (-1 / 2)) hSB) (1 / 2)).1 hlh
  have hl_fin : mrpow SA (1 / 2) * Z * mrpow SA (1 / 2) = G := by
    dsimp [Z]
    calc mrpow SA (1 / 2) * (mrpow SA (-1 / 2) * G * mrpow SA (-1 / 2)) * mrpow SA (1 / 2)
        = (mrpow SA (1 / 2) * mrpow SA (-1 / 2)) * G * (mrpow SA (-1 / 2) * mrpow SA (1 / 2)) := by
            simp [Matrix.mul_assoc]
      _ = G := by rw [← mrpow_add hSA, ← mrpow_add hSA]; norm_num; simp [mrpow_zero hSA.posSemidef]
  rw [hl_fin] at hfin; exact hfin

end Sec4_LoewnerHeinz_ALT


section Sec5_Majorization

private lemma abel_sum_nonneg : ∀ (m : ℕ) (w d : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → Antitone w →
    (∀ k : ℕ, k ≤ m → 0 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin m => j.val < k), d i) →
    0 ≤ ∑ i : Fin m, w i * d i
  | 0, _, _, _, _, _ => by simp
  | m + 1, w, d, hw_nn, hw_anti, hS => by
      have hsplit : ∑ i : Fin (m + 1), w i * d i =
          (∑ i : Fin m, (w i.castSucc - w (Fin.last m)) * d i.castSucc) +
          w (Fin.last m) * ∑ i : Fin (m + 1), d i := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_add, ← add_assoc]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]
      have h1 : 0 ≤ ∑ i : Fin m, (w i.castSucc - w (Fin.last m)) * d i.castSucc := by
        refine abel_sum_nonneg m (fun i => w i.castSucc - w (Fin.last m)) (fun i => d i.castSucc)
          (fun i => sub_nonneg.mpr (hw_anti (Fin.le_last _)))
          (fun i j hij => sub_le_sub_right (hw_anti (Fin.castSucc_le_castSucc_iff.mpr hij)) _) ?_
        intro k hk
        have h0 := hS k (by omega)
        have heq : ∑ i ∈ Finset.univ.filter (fun j : Fin m => j.val < k), d i.castSucc =
            ∑ i ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < k), d i := by
          refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · intro a _ b _ h; exact Fin.castSucc_injective m h
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rwa [heq]
      have h2 : 0 ≤ w (Fin.last m) * ∑ i : Fin (m + 1), d i := by
        refine mul_nonneg (hw_nn _) ?_
        have h0 := hS (m + 1) le_rfl
        have : Finset.univ.filter (fun j : Fin (m + 1) => j.val < m + 1) = Finset.univ :=
          Finset.filter_eq_self.mpr fun j _ => j.isLt
        rwa [this] at h0
      exact add_nonneg h1 h2

private lemma weakLogMaj_imp_weakMaj {k : ℕ} (a b : Fin k → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a)
    (hprod : ∀ j : ℕ, j ≤ k →
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), a i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), b i) :
    ∑ i : Fin k, a i ≤ ∑ i : Fin k, b i := by
  let Spos : Finset (Fin k) := Finset.univ.filter (fun i => 0 < a i)
  set m : ℕ := Spos.card
  have hm_le : m ≤ k := by
    calc m = Spos.card := rfl
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := Finset.card_fin k
  have ha_pos : ∀ i : Fin m, 0 < a (i.castLE hm_le) := by
    intro i; by_contra hle; push Not at hle
    have hai0 : a (i.castLE hm_le) = 0 := le_antisymm hle (ha_nn _)
    have hsub : Spos ⊆ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by
      intro j hj
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge
      have hle' : a j ≤ a (i.castLE hm_le) := ha_anti (Fin.le_iff_val_le_val.mpr hge)
      linarith
    have hcard_le : m ≤ i.val := by
      calc m = Spos.card := rfl
        _ ≤ (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card := Finset.card_le_card hsub
        _ = i.val := by
              have : Finset.univ.filter (fun j : Fin k => j.val < i.val) =
                  Finset.univ.image (Fin.castLE (by omega : i.val ≤ k)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.isLt⟩
              rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
    omega
  have ha_zero : ∀ j : Fin k, m ≤ j.val → a j = 0 := by
    intro j hj; by_contra hne
    have hpos : 0 < a j := lt_of_le_of_ne (ha_nn j) (Ne.symm hne)
    have hsub : Finset.univ.image (Fin.castLE (by omega : m + 1 ≤ k)) ⊆ Spos := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle' : a j ≤ a (t.castLE (by omega)) := ha_anti (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      linarith
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin] at hc
    omega
  have hb_pos : ∀ i : Fin m, 0 < b (i.castLE hm_le) := by
    intro i
    have h0 := hprod (i.val + 1) (by omega)
    have hlp : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val + 1), a j :=
      Finset.prod_pos fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ha_pos ⟨j.val, by omega⟩
    have hrp : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val + 1), b j :=
      lt_of_lt_of_le hlp h0
    by_contra hle; push Not at hle
    have hbi0 : b (i.castLE hm_le) = 0 := le_antisymm hle (hb_nn _)
    have hmem : i.castLE hm_le ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val + 1) := by simp
    have hprod0 := Finset.prod_eq_zero hmem hbi0
    linarith
  have hlog_sum : ∀ r : ℕ, r ≤ m →
      0 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
        (Real.log (b (i.castLE hm_le)) - Real.log (a (i.castLE hm_le))) := by
    intro r hr
    have h0 := hprod r (by omega)
    have hpa : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), 0 < a j := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact ha_pos ⟨j.val, by omega⟩
    have hpb : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), 0 < b j := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hb_pos ⟨j.val, by omega⟩
    have hle := Real.log_le_log (Finset.prod_pos hpa) h0
    rw [Real.log_prod (fun j hj => (hpa j hj).ne'), Real.log_prod (fun j hj => (hpb j hj).ne')] at hle
    have hconv : ∀ f : Fin k → ℝ,
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => j.val < r), Real.log (f (i.castLE hm_le)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), Real.log (f j) := fun f => by
      refine Finset.sum_nbij (Fin.castLE hm_le) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro x _ y _ h; exact Fin.castLE_injective hm_le h
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, by omega⟩, by simp [hj], Fin.ext rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_sub_distrib, hconv b, hconv a]; linarith
  have habel := abel_sum_nonneg m (fun i => a (i.castLE hm_le))
    (fun i => Real.log (b (i.castLE hm_le)) - Real.log (a (i.castLE hm_le)))
    (fun i => (ha_pos i).le)
    (fun i j hij => ha_anti (Fin.le_iff_val_le_val.mpr hij))
    hlog_sum
  have hstep : ∀ i : Fin m,
      a (i.castLE hm_le) * (Real.log (b (i.castLE hm_le)) - Real.log (a (i.castLE hm_le))) ≤
      b (i.castLE hm_le) - a (i.castLE hm_le) := by
    intro i
    have hap := ha_pos i
    have hbp := hb_pos i
    have he := Real.add_one_le_exp (Real.log (b (i.castLE hm_le)) - Real.log (a (i.castLE hm_le)))
    rw [Real.exp_sub, Real.exp_log hbp, Real.exp_log hap] at he
    have hm := mul_le_mul_of_nonneg_left he hap.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ hap.ne'] at hm
    linarith
  have hsum_m : ∑ i : Fin m, a (i.castLE hm_le) ≤ ∑ i : Fin m, b (i.castLE hm_le) := by
    have := le_trans habel (Finset.sum_le_sum fun i _ => hstep i)
    rw [Finset.sum_sub_distrib] at this; linarith
  have hsum_a' : ∑ i : Fin k, a i = ∑ i : Fin m, a (i.castLE hm_le) := by
    have h1 : ∑ i : Fin m, a (i.castLE hm_le) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), a j := by
      refine Finset.sum_nbij (Fin.castLE hm_le) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro x _ y _ h; exact Fin.castLE_injective hm_le h
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [h1]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact ha_zero j hj).symm
  have hsum_b' : ∑ i : Fin m, b (i.castLE hm_le) ≤ ∑ i : Fin k, b i := by
    have h1 : ∑ i : Fin m, b (i.castLE hm_le) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), b j := by
      refine Finset.sum_nbij (Fin.castLE hm_le) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro x _ y _ h; exact Fin.castLE_injective hm_le h
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hb_nn j
  linarith

private lemma weakLogMaj_rpow_imp_weakMaj {k : ℕ} (a b : Fin k → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a) {r : ℝ} (hr : 0 ≤ r)
    (hprod : ∀ j : ℕ, j ≤ k →
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), a i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), b i) :
    ∑ i : Fin k, (a i) ^ r ≤ ∑ i : Fin k, (b i) ^ r := by
  refine weakLogMaj_imp_weakMaj (fun i => (a i) ^ r) (fun i => (b i) ^ r)
    (fun i => Real.rpow_nonneg (ha_nn i) r) (fun i => Real.rpow_nonneg (hb_nn i) r)
    (fun i j hij => Real.rpow_le_rpow (ha_nn j) (ha_anti hij) hr) fun j hj => ?_
  rw [Real.finsetProd_rpow _ _ (fun i _ => ha_nn i) r,
      Real.finsetProd_rpow _ _ (fun i _ => hb_nn i) r]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => ha_nn i) (hprod j hj) hr

private lemma rpow_sub_ge_tangent {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    r * a ^ (r - 1) * (b - a) ≤ b ^ r - a ^ r := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have : r - 1 ≠ 0 := by intro h; apply hr1; linarith
      rw [Real.zero_rpow this, Real.zero_rpow (by linarith : r ≠ 0)]
      simp [Real.rpow_nonneg hb r]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hrp : 0 < r := by linarith
    have hw1 : 0 ≤ 1 / r := by positivity
    have hw2 : 0 ≤ 1 - 1 / r := sub_nonneg.mpr (div_le_one_of_le₀ hr hrp.le)
    have hsum : 1 / r + (1 - 1 / r) = 1 := by ring
    have hx := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg (div_nonneg hb hap.le) r) zero_le_one hsum
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul (div_nonneg hb hap.le),
        mul_one_div_cancel hrp.ne', Real.rpow_one] at hx
    have h2 : r * (b / a) - r + 1 ≤ (b / a) ^ r := by
      have hm := mul_le_mul_of_nonneg_left hx hrp.le
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hrp.ne', one_mul] at hm
      have : r * (1 - 1 / r) = r - 1 := by field_simp
      rw [mul_one] at hm; linarith
    have hm2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hap.le r)
    have hl : a ^ r * (r * (b / a) - r + 1) = r * a ^ (r - 1) * (b - a) + a ^ r := by
      have hpow : a ^ r / a = a ^ (r - 1) := by
        rw [← Real.rpow_sub_one hap.ne']
      calc a ^ r * (r * (b / a) - r + 1)
          = r * (a ^ r / a) * (b - a) + a ^ r := by field_simp
        _ = r * a ^ (r - 1) * (b - a) + a ^ r := by rw [hpow]
    have hr' : a ^ r * (b / a) ^ r = b ^ r := by
      rw [Real.div_rpow hb hap.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hap r).ne']
    linarith

private lemma weakMaj_rpow {k : ℕ} (a b : Fin k → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a) {r : ℝ} (hr : 1 ≤ r)
    (hsum : ∀ j : ℕ, j ≤ k →
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), a i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), b i) :
    ∑ i : Fin k, (a i) ^ r ≤ ∑ i : Fin k, (b i) ^ r := by
  have habel := abel_sum_nonneg k (fun i => r * (a i) ^ (r - 1)) (fun i => b i - a i)
    (fun i => mul_nonneg (by linarith) (Real.rpow_nonneg (ha_nn i) _))
    (fun i j hij => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha_nn j) (ha_anti hij) (by linarith)) (by linarith))
    (fun j hj => by rw [Finset.sum_sub_distrib]; linarith [hsum j hj])
  have hle := le_trans habel (Finset.sum_le_sum fun i _ => rpow_sub_ge_tangent (ha_nn i) (hb_nn i) hr)
  rw [Finset.sum_sub_distrib] at hle; linarith

private lemma holder_sum_rpow {k : ℕ} (a b : Fin k → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i) {r : ℝ} (hr : 1 < r) :
    ∑ i : Fin k, (a i) ^ (r - 1) * b i ≤
    (∑ i : Fin k, (a i) ^ r) ^ ((r - 1) / r) * (∑ i : Fin k, (b i) ^ r) ^ (1 / r) := by
  set A := ∑ i : Fin k, (a i) ^ r
  set B := ∑ i : Fin k, (b i) ^ r
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha_nn i) r
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hb_nn i) r
  have hrp : 0 < r := by linarith
  by_cases hA0 : A = 0
  · have ha0 : ∀ i, a i = 0 := fun i => by
      have h1 : (a i) ^ r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (ha_nn j) r)).mp hA0 i (Finset.mem_univ i)
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (ha_nn i) (Ne.symm hne)) r
      linarith
    simp [ha0, Real.zero_rpow (by linarith : r - 1 ≠ 0), hA0,
          Real.zero_rpow (div_ne_zero (by linarith : r - 1 ≠ 0) hrp.ne')]
  by_cases hB0 : B = 0
  · have hb0 : ∀ i, b i = 0 := fun i => by
      have h1 : (b i) ^ r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hb_nn j) r)).mp hB0 i (Finset.mem_univ i)
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hb_nn i) (Ne.symm hne)) r
      linarith
    simp [hb0, hB0, Real.zero_rpow (one_div_ne_zero hrp.ne')]
    exact mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg le_rfl _)
  have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  set α : ℝ := (r - 1) / r
  set β : ℝ := 1 / r
  have hα : 0 ≤ α := div_nonneg (by linarith) hrp.le
  have hβ : 0 ≤ β := by positivity
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
  have hterm : ∀ i : Fin k,
      (a i) ^ (r - 1) * b i / (A ^ α * B ^ β) ≤ α * ((a i) ^ r / A) + β * ((b i) ^ r / B) := by
    intro i
    have hgm := Real.geom_mean_le_arith_mean2_weighted hα hβ
      (div_nonneg (Real.rpow_nonneg (ha_nn i) r) hAp.le)
      (div_nonneg (Real.rpow_nonneg (hb_nn i) r) hBp.le) hαβ
    have hl : ((a i) ^ r / A) ^ α * ((b i) ^ r / B) ^ β = (a i) ^ (r - 1) * b i / (A ^ α * B ^ β) := by
      rw [Real.div_rpow (Real.rpow_nonneg (ha_nn i) r) hAp.le,
          Real.div_rpow (Real.rpow_nonneg (hb_nn i) r) hBp.le,
          ← Real.rpow_mul (ha_nn i), ← Real.rpow_mul (hb_nn i),
          show r * α = r - 1 by dsimp [α]; field_simp,
          show r * β = 1 by dsimp [β]; field_simp, Real.rpow_one]
      ring
    rwa [hl] at hgm
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div, div_self hAp.ne', div_self hBp.ne', mul_one, mul_one, hαβ] at hsum_le
  exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hAp α) (Real.rpow_pos_of_pos hBp β))).mp hsum_le

/-- Coordinatewise monotonicity from sign-flip invariance + triangle inequality + homogeneity. -/
private lemma diag_norm_mono_coord {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = |c| * f x)
    (hsign : ∀ (s : Fin n → ℝ) x, (∀ i, s i = 1 ∨ s i = -1) → f (fun i => s i * x i) = f x)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : f x ≤ f y := by
  have hstep : ∀ (i : Fin n) (u : Fin n → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      f (Function.update u i (t * u i)) ≤ f u := by
    intro i u t ht0 ht1
    let uflip : Fin n → ℝ := fun j => (if j = i then (-1 : ℝ) else 1) * u j
    have heq : Function.update u i (t * u i) = ((1 + t) / 2) • u + ((1 - t) / 2) • uflip := by
      funext j; by_cases hj : j = i
      · subst hj; simp [uflip]; ring
      · simp [uflip, hj]; ring
    rw [heq]
    calc f (((1 + t) / 2) • u + ((1 - t) / 2) • uflip)
        ≤ f (((1 + t) / 2) • u) + f (((1 - t) / 2) • uflip) := hadd _ _
      _ = |(1 + t) / 2| * f u + |(1 - t) / 2| * f uflip := by rw [hsmul, hsmul]
      _ = ((1 + t) / 2) * f u + ((1 - t) / 2) * f u := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                hsign (fun j => if j = i then -1 else 1) u (fun j => by by_cases h : j = i <;> simp [h])]
      _ = f u := by ring
  suffices h : ∀ (S : Finset (Fin n)),
      f (fun i => if i ∈ S then x i else y i) ≤ f y by
    simpa using h Finset.univ
  intro S
  refine Finset.induction_on S (by simp) fun a s ha ih => ?_
  set u : Fin n → ℝ := fun i => if i ∈ s then x i else y i
  have hua : u a = y a := by simp [u, ha]
  have htarget : (fun i => if i ∈ insert a s then x i else y i) = Function.update u a (x a) := by
    funext i; by_cases hi : i = a
    · subst hi; simp
    · simp [u, hi]
  rw [htarget]
  by_cases hya : y a = 0
  · have hxa : x a = 0 := le_antisymm (hya ▸ hxy a) (hx a)
    have : Function.update u a (x a) = u := by
      funext i; by_cases hi : i = a
      · subst hi; simp [hua, hya, hxa]
      · simp [hi]
    rw [this]; exact ih
  · have hyp : 0 < y a := lt_of_le_of_ne (le_trans (hx a) (hxy a)) (Ne.symm hya)
    have heq : x a = (x a / y a) * u a := by rw [hua, div_mul_cancel₀ _ hyp.ne']
    rw [heq]
    exact le_trans (hstep a u (x a / y a) (div_nonneg (hx a) hyp.le) (div_le_one_of_le₀ (hxy a) hyp.le)) ih

/-- Majorization dominance for exact majorization via Robin-Hood transfer. -/
private lemma diag_norm_exact_maj {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = |c| * f x)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) :
    ∀ (d : ℕ) (a b : Fin n → ℝ),
      (Finset.univ.filter (fun i => a i ≠ b i)).card ≤ d →
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → Antitone a → Antitone b →
      (∀ k : ℕ, k ≤ n →
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), a i ≤
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), b i) →
      (∑ i : Fin n, a i = ∑ i : Fin n, b i) →
      f a ≤ f b
  | 0, a, b, hcard, _, _, _, _, _, _ => by
      have hne : ∀ i : Fin n, a i = b i := fun i => by
        by_contra h
        have hmem : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simp [h]
        have := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have : a = b := funext hne
      rw [this]
  | d + 1, a, b, hcard, ha_nn, hb_nn, ha_anti, hb_anti, hpref, htot => by
      by_cases heq : a = b
      · rw [heq]
      · have hne_pos : (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).Nonempty := by
          by_contra hem; apply heq; funext i; by_contra h
          exact hem ⟨i, by simp [h]⟩
        have hneg_ne : (Finset.univ.filter (fun i : Fin n => b i < a i)).Nonempty := by
          by_contra hem
          have hall : ∀ i : Fin n, a i ≤ b i := fun i => by
            by_contra h; exact hem ⟨i, by simp [lt_of_not_ge h]⟩
          have hsum_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => hall i).mp htot
          exact heq (funext fun i => hsum_eq i (Finset.mem_univ i))
        let q : Fin n := (Finset.univ.filter (fun i : Fin n => b i < a i)).min' hneg_ne
        have hq_lt : b q < a q := by
          have := Finset.min'_mem _ hneg_ne; simpa using this
        have hbefore_q : ∀ i : Fin n, i < q → a i ≤ b i := fun i hi => by
          by_contra hlt; push Not at hlt
          have hmem : i ∈ Finset.univ.filter (fun i : Fin n => b i < a i) := by simp [hlt]
          exact not_le_of_gt hi (Finset.min'_le _ i hmem)
        have hpos_ne : (Finset.univ.filter (fun i : Fin n => i < q ∧ a i < b i)).Nonempty := by
          by_contra hem
          have hall : ∀ i : Fin n, i.val < q.val + 1 → a i ≤ b i := fun i hi => by
            by_cases h : i = q
            · subst h; exact False.elim (by
                have h0 := hpref (q.val + 1) (by omega)
                have hle_eq : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j.val < q.val), a j = b j := fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  have h1 := hbefore_q j hj
                  by_contra hne
                  exact hem ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.lt_def.mpr hj, lt_of_le_of_ne h1 hne⟩⟩
                have hsplit : ∀ g : Fin n → ℝ,
                    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < q.val + 1), g j =
                    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < q.val), g j + g q := fun g => by
                  have hset : Finset.univ.filter (fun j : Fin n => j.val < q.val + 1) =
                      insert q (Finset.univ.filter (fun j : Fin n => j.val < q.val)) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Fin.ext_iff]; omega
                  rw [hset, Finset.sum_insert (by simp)]; ring
                rw [hsplit a, hsplit b, Finset.sum_congr rfl hle_eq] at h0; linarith)
            · exact hbefore_q i (lt_of_le_of_ne (by exact Fin.le_iff_val_le_val.mpr (by omega)) h)
          have := hall q (by omega); linarith
        let p : Fin n := (Finset.univ.filter (fun i : Fin n => i < q ∧ a i < b i)).max' hpos_ne
        have hp_mem := Finset.max'_mem _ hpos_ne
        have hp_lt_q : p < q := (Finset.mem_filter.mp hp_mem).2.1
        have hp_gt : a p < b p := (Finset.mem_filter.mp hp_mem).2.2
        have hmid_eq : ∀ i : Fin n, p < i → i < q → a i = b i := fun i h1 h2 => by
          have hle := hbefore_q i h2
          by_contra hne
          have hmem : i ∈ Finset.univ.filter (fun i : Fin n => i < q ∧ a i < b i) :=
            by simp [h2, lt_of_le_of_ne hle hne]
          exact not_le_of_gt h1 (Finset.le_max' _ i hmem)
        set ε : ℝ := min (b p - a p) (a q - b q)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        have hε_p : ε ≤ b p - a p := min_le_left _ _
        have hε_q : ε ≤ a q - b q := min_le_right _ _
        have hbp_gt_bq : b q < b p := by linarith [ha_anti hp_lt_q.le]
        let b' : Fin n → ℝ := fun i =>
          if i = p then b p - ε else if i = q then b q + ε else b i
        have hfb' : f b' ≤ f b := by
          set t : ℝ := ε / (b p - b q)
          have ht0 : 0 ≤ t := div_nonneg hε_pos.le (by linarith)
          have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith [ha_anti hp_lt_q.le]) (by linarith)
          have hlin : b' = (1 - t) • b + t • (b ∘ Equiv.swap p q) := by
            funext i
            by_cases hip : i = p
            · subst hip; simp only [b', if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Function.comp_apply, Equiv.swap_apply_left]
              have : t * (b p - b q) = ε := div_mul_cancel₀ ε (by linarith : b p - b q ≠ 0)
              linarith
            · by_cases hiq : i = q
              · subst hiq; simp only [b', if_neg hp_lt_q.ne', if_true, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Function.comp_apply, Equiv.swap_apply_right]
                have : t * (b p - b q) = ε := div_mul_cancel₀ ε (by linarith : b p - b q ≠ 0)
                linarith
              · simp [b', hip, hiq, Equiv.swap_apply_of_ne_of_ne hip hiq]; ring
          rw [hlin]
          calc f ((1 - t) • b + t • (b ∘ Equiv.swap p q))
              ≤ f ((1 - t) • b) + f (t • (b ∘ Equiv.swap p q)) := hadd _ _
            _ = |1 - t| * f b + |t| * f (b ∘ Equiv.swap p q) := by rw [hsmul, hsmul]
            _ = (1 - t) * f b + t * f b := by
                  rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0, hperm]
            _ = f b := by ring
        have hb'_nn : ∀ i, 0 ≤ b' i := fun i => by
          dsimp [b']; split_ifs
          · linarith [ha_nn p]
          · linarith [hb_nn q]
          · exact hb_nn i
        have hb'_anti : Antitone b' := by
          intro i j hij
          dsimp [b']
          by_cases hip : i = p
          · subst hip; simp only [if_true]
            by_cases hjp : j = p
            · subst hjp; simp
            · rw [if_neg hjp]
              by_cases hjq : j = q
              · subst hjq; simp only [if_true]; linarith [ha_anti hp_lt_q.le]
              · rw [if_neg hjq]
                have hlt : p < j := lt_of_le_of_ne hij (Ne.symm hjp)
                by_cases hjlt : j < q
                · have := hmid_eq j hlt hjlt; linarith [ha_anti hlt.le]
                · have hqle : q ≤ j := le_of_not_gt hjlt
                  have h1 : b j ≤ b q := hb_anti hqle
                  have h2 : a q ≤ a p := ha_anti hp_lt_q.le
                  linarith
          · rw [if_neg hip]
            by_cases hiq : i = q
            · subst hiq; simp only [if_true]
              have hne_p : j ≠ p := (lt_of_lt_of_le hp_lt_q hij).ne'
              rw [if_neg hne_p]
              by_cases hjq : j = q
              · subst hjq; simp
              · rw [if_neg hjq]; linarith [hb_anti hij]
            · rw [if_neg hiq]
              by_cases hjp : j = p
              · subst hjp; simp only [if_true]; linarith [hb_anti hij]
              · rw [if_neg hjp]
                by_cases hjq : j = q
                · subst hjq; simp only [if_true]
                  have hlt : i < q := lt_of_le_of_ne hij hiq
                  by_cases hpgt : p < i
                  · have := hmid_eq i hpgt hlt; linarith [ha_anti hlt.le]
                  · have hile : i ≤ p := le_of_not_gt hpgt
                    have h1 : b p ≤ b i := hb_anti hile
                    have h2 : a q ≤ a p := ha_anti hp_lt_q.le
                    linarith
                · rw [if_neg hjq]; exact hb_anti hij
        have htot' : ∑ i : Fin n, a i = ∑ i : Fin n, b' i := by
          rw [htot]
          have hsub : ∑ i : Fin n, (b' i - b i) = 0 := by
            have : ∑ i : Fin n, (b' i - b i) = (b' p - b p) + (b' q - b q) := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
                  ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hp_lt_q.ne', Finset.mem_univ q⟩)]
              have hrest : ∑ i ∈ (Finset.univ.erase p).erase q, (b' i - b i) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hne_q := (Finset.mem_erase.mp hi).1
                  have hne_p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  simp [b', hne_p, hne_q]
              rw [hrest, zero_add, add_comm]
            rw [this]; simp [b', hp_lt_q.ne']
          rw [Finset.sum_sub_distrib] at hsub; linarith
        have hpref' : ∀ k : ℕ, k ≤ n →
            ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), a i ≤
            ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), b' i := by
          intro k hk
          have hdiff : ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (b' i - b i) =
              (if p.val < k then -ε else 0) + (if q.val < k then ε else 0) := by
            have h1 : ∀ i : Fin n, b' i - b i = (if i = p then -ε else 0) + (if i = q then ε else 0) := fun i => by
              by_cases hip : i = p
              · subst hip; simp [b', hp_lt_q.ne]
              · by_cases hiq : i = q
                · subst hiq; simp [b', hp_lt_q.ne']
                · simp [b', hip, hiq]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.sum_sub_distrib] at hdiff
          by_cases hpk : p.val < k
          · by_cases hqk : q.val < k
            · simp only [if_pos hpk, if_pos hqk, neg_add_cancel] at hdiff
              linarith [hpref k hk]
            · simp only [if_pos hpk, if_neg hqk, add_zero] at hdiff
              have h0 := hpref (p.val + 1) (by omega)
              have htail : ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (b i - a i) =
                  ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < p.val + 1), (b i - a i) := by
                symm
                refine Finset.sum_subset (fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega) fun j hj1 hj2 => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj1 hj2
                have := hmid_eq j (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
                linarith
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htail
              have hsplit_p : ∀ g : Fin n → ℝ,
                  ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < p.val + 1), g i =
                  ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < p.val), g i + g p := fun g => by
                have hset : Finset.univ.filter (fun j : Fin n => j.val < p.val + 1) =
                    insert p (Finset.univ.filter (fun j : Fin n => j.val < p.val)) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]; omega
                rw [hset, Finset.sum_insert (by simp)]; ring
              have hp0 := hpref p.val (by omega)
              linarith [hsplit_p a, hsplit_p b]
          · have hqk : ¬ q.val < k := by intro h; exact hpk (lt_trans hp_lt_q h)
            simp only [if_neg hpk, if_neg hqk, add_zero] at hdiff
            linarith [hpref k hk]
        have hcard' : (Finset.univ.filter (fun i : Fin n => a i ≠ b' i)).card ≤ d := by
          have hsub : Finset.univ.filter (fun i : Fin n => a i ≠ b' i) ⊂
              Finset.univ.filter (fun i : Fin n => a i ≠ b i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => ?_, fun he => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hip : i = p
              · subst hip; exact hp_gt.ne
              · by_cases hiq : i = q
                · subst hiq; exact hq_lt.ne'
                · simpa [b', hip, hiq] using hi
            · rcases min_choice (b p - a p) (a q - b q) with hm | hm
              · have hp' : a p = b' p := by simp [b', ε, hm]
                have hm1 : p ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simp [hp_gt.ne]
                rw [← he] at hm1; simp [hp'] at hm1
              · have hq' : a q = b' q := by simp [b', hp_lt_q.ne', ε, hm]
                have hm1 : q ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simp [hq_lt.ne']
                rw [← he] at hm1; simp [hq'] at hm1
          have := Finset.card_lt_card hsub; omega
        exact le_trans (diag_norm_exact_maj f hadd hsmul hperm d a b' hcard'
          ha_nn hb'_nn ha_anti hb'_anti hpref' htot') hfb'

private lemma kyFan_dominance_diag {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = |c| * f x)
    (hsign : ∀ (s : Fin n → ℝ) x, (∀ i, s i = 1 ∨ s i = -1) → f (fun i => s i * x i) = f x)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x)
    {a b : Fin n → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a) (hb_anti : Antitone b)
    (hpref : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), a i ≤
      ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), b i) : f a ≤ f b := by
  have hred : ∀ (m : ℕ) (c : Fin n → ℝ),
      (Finset.univ.filter (fun i => 0 < c i)).card ≤ m →
      (∀ i, 0 ≤ c i) → Antitone c →
      (∀ k : ℕ, k ≤ n →
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), a i ≤
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c i) →
      f a ≤ f c := by
    intro m; induction m with
    | zero =>
        intro c hc hc_nn _ hp
        have hc0 : ∀ i, c i = 0 := fun i => by
          by_contra h
          have : i ∈ Finset.univ.filter (fun i => 0 < c i) := by simp [lt_of_le_of_ne (hc_nn i) (Ne.symm h)]
          have := Finset.card_pos.mpr ⟨i, this⟩; omega
        have htot : ∑ i : Fin n, a i = ∑ i : Fin n, c i := by
          have h0 := hp n le_rfl
          have hf : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by ext j; simp [j.isLt]
          rw [hf] at h0
          linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ha_nn i,
                    show ∑ i : Fin n, c i = 0 by simp [hc0]]
        exact diag_norm_exact_maj f hadd hsmul hperm n a c
          (le_trans (Finset.card_le_univ _) (by simp)) ha_nn hc_nn ha_anti (fun _ _ _ => by simp [hc0]) hp htot
    | succ m ih =>
        intro c hc hc_nn hc_anti hp
        have htot_le : ∑ i : Fin n, a i ≤ ∑ i : Fin n, c i := by
          have h0 := hp n le_rfl
          have hf : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by ext j; simp [j.isLt]
          rwa [hf] at h0
        by_cases heq : ∑ i : Fin n, a i = ∑ i : Fin n, c i
        · exact diag_norm_exact_maj f hadd hsmul hperm n a c
            (le_trans (Finset.card_le_univ _) (by simp)) ha_nn hc_nn ha_anti hc_anti hp heq
        · have hpos_ne : (Finset.univ.filter (fun i : Fin n => 0 < c i)).Nonempty := by
            by_contra hem
            have hc0 : ∀ i, c i = 0 := fun i => by
              by_contra h; exact hem ⟨i, by simp [lt_of_le_of_ne (hc_nn i) (Ne.symm h)]⟩
            have h0 : ∑ i : Fin n, c i = 0 := by simp [hc0]
            have ha0 : 0 ≤ ∑ i : Fin n, a i := Finset.sum_nonneg fun i _ => ha_nn i
            exact heq (by linarith)
          let j : Fin n := (Finset.univ.filter (fun i : Fin n => 0 < c i)).max' hpos_ne
          have hj_pos : 0 < c j := by simpa using Finset.max'_mem _ hpos_ne
          have hgt_zero : ∀ i : Fin n, j < i → c i = 0 := fun i hi => by
            by_contra hne
            have hmem : i ∈ Finset.univ.filter (fun i => 0 < c i) :=
              by simp [lt_of_le_of_ne (hc_nn i) (Ne.symm hne)]
            exact not_le_of_gt hi (Finset.le_max' _ i hmem)
          set δ : ℝ := ∑ i : Fin n, c i - ∑ i : Fin n, a i
          have hδ_pos : 0 < δ := by linarith [lt_of_le_of_ne htot_le heq]
          set ε : ℝ := min (c j) δ
          have hε_pos : 0 < ε := lt_min hj_pos hδ_pos
          let c' : Fin n → ℝ := Function.update c j (c j - ε)
          have hfc' : f c' ≤ f c :=
            diag_norm_mono_coord f hadd hsmul hsign
              (fun i => by dsimp [c']; by_cases h : i = j
                           · subst h; simp; exact min_le_left _ _
                           · simp [h, hc_nn i])
              (fun i => by dsimp [c']; by_cases h : i = j
                           · subst h; simp; linarith
                           · simp [h])
          have hc'_nn : ∀ i, 0 ≤ c' i := fun i => by
            dsimp [c']; by_cases h : i = j
            · subst h; simp; exact min_le_left _ _
            · simp [h, hc_nn i]
          have hc'_anti : Antitone c' := fun i l hil => by
            dsimp [c']
            by_cases hi : i = j <;> by_cases hl : l = j
            · subst hi; subst hl; simp
            · subst hi; simp only [Function.update_self, Function.update_of_ne hl]
              rw [hgt_zero l (lt_of_le_of_ne hil (Ne.symm hl))]
              linarith [min_le_left (c j) δ]
            · subst hl; simp only [Function.update_self, Function.update_of_ne hi]
              linarith [hc_anti hil]
            · simp only [Function.update_of_ne hi, Function.update_of_ne hl]; exact hc_anti hil
          have hp' : ∀ k : ℕ, k ≤ n →
              ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), a i ≤
              ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c' i := by
            intro k hk
            by_cases hjk : j.val < k
            · have hsum_c' : ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c' i =
                  ∑ i : Fin n, c i - ε := by
                have h1 : ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c' i =
                    ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c i - ε := by
                  have hsub : ∀ i : Fin n, c' i = c i - if i = j then ε else 0 := fun i => by
                    dsimp [c']; by_cases h : i = j <;> simp [h]
                  simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq',
                    Finset.mem_filter, Finset.mem_univ, true_and, if_pos hjk]
                have h2 : ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c i =
                    ∑ i : Fin n, c i :=
                  Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
                    exact hgt_zero i (Fin.lt_def.mpr (by omega))
                linarith
              have ha_le : ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), a i ≤
                  ∑ i : Fin n, a i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => ha_nn i
              linarith [min_le_right (c j) δ]
            · have hsame : ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c' i =
                  ∑ i ∈ Finset.univ.filter (fun l : Fin n => l.val < k), c i :=
                Finset.sum_congr rfl fun i hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact Function.update_of_ne (fun h => hjk (by subst h; exact hi)) _ _
              rw [hsame]; exact hp k hk
          rcases min_choice (c j) δ with hm | hm
          · have hcj' : c' j = 0 := by simp [c', ε, hm]
            have hcard' : (Finset.univ.filter (fun i : Fin n => 0 < c' i)).card ≤ m := by
              have hsub : Finset.univ.filter (fun i : Fin n => 0 < c' i) ⊂
                  Finset.univ.filter (fun i : Fin n => 0 < c i) := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun i hi => ?_, fun he => ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  by_cases h : i = j
                  · subst h; linarith
                  · simpa [c', h] using hi
                · have hm1 : j ∈ Finset.univ.filter (fun i : Fin n => 0 < c i) := by simp [hj_pos]
                  rw [← he] at hm1; simp [hcj'] at hm1
              have := Finset.card_lt_card hsub; omega
            exact le_trans (ih c' hcard' hc'_nn hc'_anti hp') hfc'
          · have htot' : ∑ i : Fin n, a i = ∑ i : Fin n, c' i := by
              have hsub : ∀ i : Fin n, c' i = c i - if i = j then ε else 0 := fun i => by
                dsimp [c']; by_cases h : i = j <;> simp [h]
              simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              dsimp [ε, δ] at hm ⊢; linarith
            exact le_trans (diag_norm_exact_maj f hadd hsmul hperm n a c'
              (le_trans (Finset.card_le_univ _) (by simp)) ha_nn hc'_nn ha_anti hc'_anti hp' htot') hfc'
  exact hred n b (le_trans (Finset.card_le_univ _) (by simp)) hb_nn hb_anti hpref

end Sec5_Majorization

section Sec6_KyFan_Pinching_BU_SVD

private lemma kyFan_sum_le_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (v : Fin k → ι → ℂ)
    (horth : ∀ a b : Fin k, star (v a) ⬝ᵥ v b = if a = b then 1 else 0) :
    ∑ a : Fin k, (star (v a) ⬝ᵥ A *ᵥ v a).re ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      hA.isHermitian.eigenvalues₀ i := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  let U := hA.isHermitian.eigenvectorUnitary
  let c : Fin k → ι → ℂ := fun a j => ((U : Matrix ι ι ℂ)ᴴ *ᵥ v a) j
  let w : Fin (Fintype.card ι) → ℝ := fun i => ∑ a : Fin k, Complex.normSq (c a (e.symm i))
  have hw_nn : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
  have hw_le_one : ∀ i, w i ≤ 1 := by
    intro i
    let u_i : EuclideanSpace ℂ ι := hA.isHermitian.eigenvectorBasis (e.symm i)
    have hnorm_u : ‖u_i‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 _
    let vv : Fin k → EuclideanSpace ℂ ι := fun a => WithLp.toLp 2 (v a)
    have hvv : Orthonormal ℂ vv := by
      rw [orthonormal_iff_ite]; intro a b; rw [euc_inner_eq]; exact horth a b
    have hbessel := hvv.sum_inner_products_le (s := Finset.univ) u_i
    rw [hnorm_u, one_pow] at hbessel
    have heq : ∑ a : Fin k, ‖inner ℂ (vv a) u_i‖ ^ 2 = w i := by
      dsimp [w]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Complex.normSq_eq_norm_sq]
      have hinner : inner ℂ u_i (vv a) = c a (e.symm i) := by
        rw [euc_inner_eq]; dsimp [c, U, u_i, vv]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [show Complex.normSq (inner ℂ (vv a) u_i) = Complex.normSq (inner ℂ u_i (vv a)) by
            rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_inner_symm],
          hinner]
    rw [← heq]; exact hbessel
  have hsum_w : ∑ i : Fin (Fintype.card ι), w i = (k : ℝ) := by
    dsimp [w]; rw [Finset.sum_comm]
    have ha : ∀ a : Fin k, ∑ i : Fin (Fintype.card ι), Complex.normSq (c a (e.symm i)) = 1 := fun a => by
      rw [Equiv.sum_comp e.symm (fun j => Complex.normSq (c a j))]
      have hw : star (c a) ⬝ᵥ c a = star (v a) ⬝ᵥ v a := by
        dsimp [c]; rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, unitary_mul_ct U, Matrix.one_mulVec]
      have hre := congrArg Complex.re hw
      rw [horth a a, if_pos rfl, Complex.one_re] at hre
      rw [← hre]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
    simp [ha]
  have hquad_eq : ∑ a : Fin k, (star (v a) ⬝ᵥ A *ᵥ v a).re =
      ∑ i : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ i * w i := by
    have ha : ∀ a : Fin k, (star (v a) ⬝ᵥ A *ᵥ v a).re =
        ∑ i : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ i * Complex.normSq (c a (e.symm i)) := fun a => by
      have h1 : star (v a) ⬝ᵥ A *ᵥ v a =
          star (c a) ⬝ᵥ Matrix.diagonal (fun j => (hA.isHermitian.eigenvalues j : ℂ)) *ᵥ c a := by
        conv_lhs => rw [spectral_eq hA.isHermitian]
        exact dot_mul_conj_same (U : Matrix ι ι ℂ) _ (v a)
      rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      rw [← Equiv.sum_comp e.symm (fun j => (star (c a j) * ((hA.isHermitian.eigenvalues j : ℂ) * c a j)).re)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : hA.isHermitian.eigenvalues (e.symm i) = hA.isHermitian.eigenvalues₀ i := by
        change hA.isHermitian.eigenvalues₀ (e (e.symm i)) = _; simp
      rw [he, show star (c a (e.symm i)) * ((hA.isHermitian.eigenvalues₀ i : ℂ) * c a (e.symm i)) =
          (hA.isHermitian.eigenvalues₀ i : ℂ) * (star (c a (e.symm i)) * c a (e.symm i)) by ring,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [ha]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  rw [hquad_eq]
  set lam := hA.isHermitian.eigenvalues₀
  set μ : ℝ := lam ⟨k - 1, by omega⟩
  set S_top := Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k)
  set S_bot := Finset.univ.filter (fun j : Fin (Fintype.card ι) => ¬ j.val < k)
  have hdiff : ∑ i ∈ S_top, lam i - ∑ i : Fin (Fintype.card ι), lam i * w i =
      ∑ i ∈ S_top, lam i * (1 - w i) - ∑ i ∈ S_bot, lam i * w i := by
    have hsplit : ∀ g : Fin (Fintype.card ι) → ℝ,
        ∑ i : Fin (Fintype.card ι), g i = ∑ i ∈ S_top, g i + ∑ i ∈ S_bot, g i := fun g =>
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j.val < k) g).symm
    rw [hsplit (fun i => lam i * w i)]
    have htop : ∑ i ∈ S_top, lam i - ∑ i ∈ S_top, lam i * w i = ∑ i ∈ S_top, lam i * (1 - w i) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h1 : μ * ∑ i ∈ S_top, (1 - w i) ≤ ∑ i ∈ S_top, lam i * (1 - w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hw_le_one i))
    simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hA.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  have h2 : ∑ i ∈ S_bot, lam i * w i ≤ μ * ∑ i ∈ S_bot, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hw_nn i)
    simp only [S_bot, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hA.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  have hbal : ∑ i ∈ S_top, (1 - w i) = ∑ i ∈ S_bot, w i := by
    have hcard_top : S_top.card = k := by
      have : S_top = Finset.univ.image (Fin.castLEOrderEmb hk) := by
        ext j; simp only [S_top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.isLt⟩
      rw [this, Finset.card_image_of_injective _ (Fin.castLEOrderEmb hk).injective, Finset.card_fin]
    have hsplit_w : ∑ i ∈ S_top, w i + ∑ i ∈ S_bot, w i = (k : ℝ) := by
      rw [← hsum_w]; exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_top]
    linarith
  have hmu_eq : μ * ∑ i ∈ S_top, (1 - w i) = μ * ∑ i ∈ S_bot, w i := congrArg (μ * ·) hbal
  linarith

private lemma kyFan_sum_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      (hA.add hB).isHermitian.eigenvalues₀ i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      hA.isHermitian.eigenvalues₀ i +
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      hB.isHermitian.eigenvalues₀ i := by
  let hAB := hA.add hB
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  let v : Fin k → ι → ℂ := fun a => (hAB.isHermitian.eigenvectorBasis (e.symm (a.castLE hk))).ofLp
  have horth : ∀ a b : Fin k, star (v a) ⬝ᵥ v b = if a = b then 1 else 0 := fun a b => by
    have h := orthonormal_iff_ite.mp hAB.isHermitian.eigenvectorBasis.orthonormal
      (e.symm (a.castLE hk)) (e.symm (b.castLE hk))
    rw [euc_inner_eq] at h
    simpa [v, e.symm.injective.eq_iff, (Fin.castLE_injective hk).eq_iff] using h
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      hAB.isHermitian.eigenvalues₀ i = ∑ a : Fin k, (star (v a) ⬝ᵥ (A + B) *ᵥ v a).re := by
    symm
    refine Finset.sum_nbij (Fin.castLE hk) ?_ ?_ ?_ ?_
    · intro a _; simp [a.isLt]
    · intro a _ b _ h; exact Fin.castLE_injective hk h
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _
      rw [show (star (v a) ⬝ᵥ (A + B) *ᵥ v a).re = RCLike.re (star (v a) ⬝ᵥ (A + B) *ᵥ v a) from rfl,
          ← hAB.isHermitian.eigenvalues_eq (e.symm (a.castLE hk))]
      change hAB.isHermitian.eigenvalues₀ (e (e.symm (a.castLE hk))) = _; simp
  rw [hsum_eq]
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Finset.sum_add_distrib]
  exact add_le_add (kyFan_sum_le_of_orthonormal hA hk v horth)
    (kyFan_sum_le_of_orthonormal hB hk v horth)

private lemma posSemidef_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (F : α → Matrix ι ι ℂ) (hF : ∀ x ∈ s, (F x).PosSemidef) :
    (∑ x ∈ s, F x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Matrix.PosSemidef.zero
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a t)).add (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private lemma kyFan_sum_finset_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (F : α → Matrix ι ι ℂ) (hF : ∀ x ∈ s, (F x).PosSemidef)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      sval (∑ x ∈ s, F x) i ≤
    ∑ x ∈ s, ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
      sval (F x) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine Finset.sum_nonpos fun i _ => ?_
      have h0 : (0 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.zero
      rw [sval_eq_eigs0_of_psd h0 i]
      have hr : Multiset.map h0.isHermitian.eigenvalues₀ Finset.univ.val =
          Multiset.replicate (Fintype.card ι) 0 := by
        rw [← multiset_eigs_eq_eigs0 h0.isHermitian]
        have h1 := h0.isHermitian.roots_charpoly_eq_eigenvalues
        rw [show (0 : Matrix ι ι ℂ).charpoly = Polynomial.X ^ Fintype.card ι by
              simp [Matrix.charpoly_zero], Polynomial.roots_X_pow] at h1
        have hre := congrArg (Multiset.map Complex.re) h1
        simpa [Multiset.map_nsmul, Multiset.nsmul_singleton, Multiset.map_map,
          Function.comp_def, Complex.ofReal_re] using hre.symm
      have hm : h0.isHermitian.eigenvalues₀ i ∈ Multiset.replicate (Fintype.card ι) 0 := by
        rw [← hr]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i))
      rw [Multiset.eq_of_mem_replicate hm]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hFa := hF a (Finset.mem_insert_self a t)
      have hFt := posSemidef_finset_sum t F (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      have hadd := kyFan_sum_add_le hFa hFt hk
      have heq : ∀ (M : Matrix ι ι ℂ) (hM : M.PosSemidef),
          ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k), sval M i =
          ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
            hM.isHermitian.eigenvalues₀ i := fun M hM =>
        Finset.sum_congr rfl fun i _ => sval_eq_eigs0_of_psd hM i
      rw [heq _ (hFa.add hFt), heq _ hFa, heq _ hFt] at *
      linarith [ih fun x hx => hF x (Finset.mem_insert_of_mem hx)]

private lemma sval_smul_real_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (i : Fin (Fintype.card ι)) :
    sval ((c : ℂ) • A) i = c * sval A i := by
  have hcA := posSemidef_smul_real hA hc
  rw [sval_eq_eigs0_of_psd hcA i, sval_eq_eigs0_of_psd hA i]
  have hsp : (c : ℂ) • A =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j => ((c * hA.isHermitian.eigenvalues j : ℝ) : ℂ)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [spectral_eq hA.isHermitian]
    have h1 : (c : ℂ) •
        ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) =
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          ((c : ℂ) • Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ))) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [h1]; congr 2; ext x y; by_cases h : x = y <;> simp [h]
  have hcp : ((c : ℂ) • A).charpoly =
      (Matrix.diagonal (fun j => ((c * hA.isHermitian.eigenvalues j : ℝ) : ℂ))).charpoly := by
    rw [hsp, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul, one_mul]
  have h1 := hcA.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)] at h1
  have hre := congrArg (Multiset.map Complex.re) h1
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
    Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hre
  have hm : Multiset.map hcA.isHermitian.eigenvalues₀ Finset.univ.val =
      Multiset.map (fun j : Fin (Fintype.card ι) => c * hA.isHermitian.eigenvalues₀ j) Finset.univ.val := by
    rw [← multiset_eigs_eq_eigs0 hcA.isHermitian]
    have hme := multiset_map_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
      (fun j => c * hA.isHermitian.eigenvalues₀ j)
    rw [← hme]; exact hre.symm
  exact congrFun (antitone_eq_of_map_eq _ _ hcA.isHermitian.eigenvalues₀_antitone
    (fun x y hxy => mul_le_mul_of_nonneg_left (hA.isHermitian.eigenvalues₀_antitone hxy) hc) hm) i

/-- Block-diagonal pinching on `Fin m × Fin n`. -/
def blockPinch {m n : ℕ} (T : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun p q => if p.1 = q.1 then T p q else 0

private lemma pinching_weakMaj {m n : ℕ} (hm : 1 ≤ m)
    {T : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hT : T.PosSemidef)
    {k : ℕ} (hk : k ≤ Fintype.card (Fin m × Fin n)) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m × Fin n)) => j.val < k),
      sval (blockPinch T) i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m × Fin n)) => j.val < k),
      sval T i := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [show (2 * Real.pi * Complex.I / (m : ℂ)) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hω_pow_m : ω ^ m = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)), Complex.exp_two_pi_mul_I]
  have hω_sum : ∀ i j : Fin m, ∑ l : Fin m, ω ^ (i.val * l.val) * star (ω ^ (j.val * l.val)) =
      if i = j then (m : ℂ) else 0 := by
    intro i j
    have hterm : ∀ l : Fin m, ω ^ (i.val * l.val) * star (ω ^ (j.val * l.val)) =
        (ω ^ ((i.val : ℤ) - (j.val : ℤ))) ^ l.val := fun l => by
      have hst : star (ω ^ (j.val * l.val)) = (ω ^ (j.val * l.val))⁻¹ := by
        have hm1 : ω ^ (j.val * l.val) * star (ω ^ (j.val * l.val)) = 1 := by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_pow, hω_norm,
              one_pow, one_pow, Complex.ofReal_one]
        exact eq_inv_of_mul_eq_one_right hm1
      rw [hst, ← zpow_natCast ω (i.val * l.val), ← zpow_natCast ω (j.val * l.val),
          ← _root_.zpow_neg, ← _root_.zpow_add₀ (Complex.exp_ne_zero _),
          ← zpow_natCast (ω ^ ((i.val : ℤ) - j.val)) l.val, ← _root_.zpow_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      set z : ℂ := ω ^ ((i.val : ℤ) - (j.val : ℤ))
      have hz_pow : z ^ m = 1 := by
        dsimp [z]; rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hω_pow_m, _root_.one_zpow]
      have hz_ne : z ≠ 1 := by
        intro h1; dsimp [z, ω] at h1
        rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨q, hq⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlin : (((i.val : ℤ) - (j.val : ℤ)) : ℂ) / (m : ℂ) = (q : ℂ) := by
          have : (((i.val : ℤ) - (j.val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
              (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast at hq ⊢; exact hq
          apply mul_right_cancel₀ hpi
          calc (((i.val : ℤ) - (j.val : ℤ)) : ℂ) / (m : ℂ) * (2 * Real.pi * Complex.I)
              = (((i.val : ℤ) - (j.val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := this
        have hint : (i.val : ℤ) - (j.val : ℤ) = q * (m : ℤ) := by
          have := (div_eq_iff hm0).mp hlin
          exact_mod_cast this
        have hlt1 : (i.val : ℤ) - (j.val : ℤ) < (m : ℤ) := by omega
        have hlt2 : -(m : ℤ) < (i.val : ℤ) - (j.val : ℤ) := by omega
        have hq0 : q = 0 := by nlinarith
        subst hq0; simp at hint; exact hij (Fin.ext (by omega))
      have hg : ∑ l ∈ Finset.range m, z ^ l = 0 := by
        have := geom_sum_mul z m
        rw [hz_pow, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz_ne)
      rw [← hg]
      exact Finset.sum_nbij Fin.val (fun l _ => Finset.mem_range.mpr l.isLt) (fun a _ b _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  let D : Fin m → unitary (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := fun l =>
    ⟨Matrix.diagonal (fun p => ω ^ (p.1.val * l.val)),
      unitary_of_ct_mul_eq_one <| by
        ext p q
        have hctd : (Matrix.diagonal (fun r : Fin m × Fin n => ω ^ (r.1.val * l.val)))ᴴ =
            Matrix.diagonal (fun r => star (ω ^ (r.1.val * l.val))) := by
          ext x y; by_cases h : x = y <;> simp [h, Ne.symm]
        rw [hctd, Matrix.diagonal_mul_diagonal]
        by_cases h : p = q
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, norm_pow, hω_norm,
              one_pow, one_pow, Complex.ofReal_one]
        · simp [h]⟩
  have hpinch_eq : blockPinch T =
      (((m : ℝ)⁻¹ : ℝ) : ℂ) • ∑ l : Fin m, (D l : Matrix _ _ ℂ) * T * (D l : Matrix _ _ ℂ)ᴴ := by
    ext p q
    simp only [blockPinch, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    have hterm : ∀ l : Fin m,
        ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * T *
          (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ᴴ) p q =
        ω ^ (p.1.val * l.val) * star (ω ^ (q.1.val * l.val)) * T p q := fun l => by
      have hctd : (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ᴴ =
          Matrix.diagonal (fun r : Fin m × Fin n => star (ω ^ (r.1.val * l.val))) := by
        ext x y; by_cases h : x = y <;> simp [D, h, Ne.symm]
      rw [hctd]; dsimp [D]
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
    have hsum_eq : (∑ l : Fin m, ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * T *
        (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ᴴ) p q) =
        ∑ l : Fin m, ω ^ (p.1.val * l.val) * star (ω ^ (q.1.val * l.val)) * T p q :=
      Finset.sum_congr rfl fun l _ => hterm l
    have hmul_eq : ∀ l : Fin m,
        (∑ x : Fin m × Fin n, ∑ x_1 : Fin m × Fin n,
          (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p x_1 * T x_1 x *
            star ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) q x)) =
        ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * T *
          (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ᴴ) p q := fun l => by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    have hrew : (∑ l : Fin m, ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * T *
          (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ᴴ) p q) =
        ∑ l : Fin m, ω ^ (p.1.val * l.val) * star (ω ^ (q.1.val * l.val)) * T p q :=
      Finset.sum_congr rfl fun l _ => hterm l
    symm
    calc (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l : Fin m, ∑ x : Fin m × Fin n, (∑ x_1 : Fin m × Fin n,
            (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p x_1 * T x_1 x) *
              star ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) q x)
        = (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l : Fin m, ((D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) * T *
            (D l : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)ᴴ) p q := by
              congr 1
      _ = (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l : Fin m, ω ^ (p.1.val * l.val) * star (ω ^ (q.1.val * l.val)) * T p q := by
            rw [hrew]
      _ = if p.1 = q.1 then T p q else 0 := by
            rw [← Finset.sum_mul, hω_sum p.1 q.1]
            by_cases hpq : p.1 = q.1
            · rw [if_pos hpq, if_pos hpq]
              have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
            · rw [if_neg hpq, if_neg hpq, zero_mul, mul_zero]

  have hsum_psd : (∑ l : Fin m, (D l : Matrix _ _ ℂ) * T * (D l : Matrix _ _ ℂ)ᴴ).PosSemidef :=
    posSemidef_finset_sum Finset.univ _ fun l _ => posSemidef_conj_unitary hT (D l)
  rw [hpinch_eq]
  simp_rw [sval_smul_real_psd hsum_psd (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
  rw [← Finset.mul_sum]
  have hkf := kyFan_sum_finset_sum_le Finset.univ
    (fun l : Fin m => (D l : Matrix _ _ ℂ) * T * (D l : Matrix _ _ ℂ)ᴴ)
    (fun l _ => posSemidef_conj_unitary hT (D l)) hk
  have hconj : ∀ l : Fin m,
      sval ((D l : Matrix _ _ ℂ) * T * (D l : Matrix _ _ ℂ)ᴴ) = sval T := fun l =>
    sval_conj_unitary T (D l) ((D l)⁻¹)
  simp_rw [hconj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hkf
  have hmul := mul_le_mul_of_nonneg_left hkf (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
  rwa [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)), one_mul] at hmul

/-- Block-diagonal matrix on `Fin m × Fin n`. -/
def bDiag {m n : ℕ} (F : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

/-- Embed an `n × n` matrix into block `(0, 0)` of `Fin m × Fin n`. -/
def padBlock0 {m n : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun p q => if p.1 = ⟨0, hm⟩ ∧ q.1 = ⟨0, hm⟩ then A p.2 q.2 else 0

private lemma bDiag_mul {m n : ℕ} (F G : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    bDiag F * bDiag G = bDiag (fun i => F i * G i) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.mul_apply, bDiag, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij; simp [Matrix.mul_apply]
  · simp [hij, Finset.sum_eq_zero]

private lemma bDiag_conjTranspose {m n : ℕ} (F : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    (bDiag F)ᴴ = bDiag (fun i => (F i)ᴴ) := by
  ext ⟨i, r⟩ ⟨j, s⟩; by_cases h : i = j <;> simp [bDiag, h, Ne.symm]

private lemma bDiag_posSemidef {m n : ℕ} (F : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hF : ∀ i, (F i).PosSemidef) : (bDiag F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, bDiag_conjTranspose]; congr 1; funext i; exact (hF i).1,
    fun x => ?_⟩
  have heq : star x ⬝ᵥ (bDiag F) *ᵥ x = ∑ i : Fin m, star (fun r => x (i, r)) ⬝ᵥ F i *ᵥ (fun r => x (i, r)) := by
    simp [dotProduct, Matrix.mulVec, bDiag, Fintype.sum_prod_type]
  rw [heq]
  have hpos : ∀ i ∈ Finset.univ, (0 : ℂ) ≤ star (fun r => x (i, r)) ⬝ᵥ F i *ᵥ (fun r => x (i, r)) :=
    fun i _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF i)).2 _
  rw [Complex.le_def]
  exact ⟨by simpa [Complex.re_sum] using Finset.sum_nonneg fun i hi => (Complex.le_def.mp (hpos i hi)).1,
         by simpa [Complex.im_sum] using (Finset.sum_eq_zero fun i hi => (Complex.le_def.mp (hpos i hi)).2.symm).symm⟩

private lemma bDiag_posDef {m n : ℕ} (F : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hF : ∀ i, (F i).PosDef) : (bDiag F).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(bDiag_posSemidef F fun i => (hF i).posSemidef).1, fun x hx => ?_⟩
  have hex : ∃ i0 : Fin m, (fun r => x (i0, r)) ≠ 0 := by
    by_contra h; push Not at h; apply hx; funext ⟨i, r⟩; exact congrFun (h i) r
  rcases hex with ⟨i0, hi0⟩
  have heq : star x ⬝ᵥ (bDiag F) *ᵥ x = ∑ i : Fin m, star (fun r => x (i, r)) ⬝ᵥ F i *ᵥ (fun r => x (i, r)) := by
    simp [dotProduct, Matrix.mulVec, bDiag, Fintype.sum_prod_type]
  rw [heq, Complex.lt_def]
  have hnn : ∀ i : Fin m, 0 ≤ (star (fun r => x (i, r)) ⬝ᵥ F i *ᵥ (fun r => x (i, r))).re :=
    fun i => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF i).posSemidef).2 _)).1
  have him : ∀ i : Fin m, (star (fun r => x (i, r)) ⬝ᵥ F i *ᵥ (fun r => x (i, r))).im = 0 :=
    fun i => ((Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF i).posSemidef).2 _)).2).symm
  have hp0 : 0 < (star (fun r => x (i0, r)) ⬝ᵥ F i0 *ᵥ (fun r => x (i0, r))).re :=
    (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp (hF i0)).2 hi0)).1
  exact ⟨by rw [Complex.re_sum]
            exact lt_of_lt_of_le hp0 (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)),
         by rw [Complex.im_sum]; exact (Finset.sum_eq_zero fun i _ => him i).symm⟩

private lemma bDiag_mrpow {m n : ℕ} (F : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hF : ∀ i, (F i).PosSemidef) (y : ℝ) :
    mrpow (bDiag F) y = bDiag (fun i => mrpow (F i) y) := by
  let U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    bDiag (fun i => ((hF i).isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ))
  have hU_mem : U ∈ unitary (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
    unitary_of_ct_mul_eq_one <| by
      rw [bDiag_conjTranspose, bDiag_mul]
      ext ⟨i, r⟩ ⟨j, s⟩; by_cases h : i = j
      · subst h; simp [bDiag, unitary_ct_mul, Matrix.one_apply]
      · simp [bDiag, h]
  let d : Fin m × Fin n → ℝ := fun p => (hF p.1).isHermitian.eigenvalues p.2
  have hsp : bDiag F = U * Matrix.diagonal (fun p => (d p : ℂ)) * Uᴴ := by
    have hD : Matrix.diagonal (fun p : Fin m × Fin n => (d p : ℂ)) =
        bDiag (fun i => Matrix.diagonal (fun r => ((hF i).isHermitian.eigenvalues r : ℂ))) := by
      ext ⟨i, r⟩ ⟨j, s⟩; by_cases h1 : i = j <;> by_cases h2 : r = s <;> simp [bDiag, d, h1, h2]
    rw [hD, bDiag_conjTranspose, bDiag_mul, bDiag_mul]
    congr 1; funext i; exact spectral_eq (hF i).isHermitian
  rw [mrpow_eq_conj_diagonal (bDiag_posSemidef F hF) ⟨U, hU_mem⟩ d hsp y]
  have hDy : Matrix.diagonal (fun p : Fin m × Fin n => ((d p ^ y : ℝ) : ℂ)) =
      bDiag (fun i => Matrix.diagonal (fun r => ((((hF i).isHermitian.eigenvalues r) ^ y : ℝ) : ℂ))) := by
    ext ⟨i, r⟩ ⟨j, s⟩; by_cases h1 : i = j <;> by_cases h2 : r = s <;> simp [bDiag, d, h1, h2]
  rw [hDy, bDiag_conjTranspose, bDiag_mul, bDiag_mul]
  congr 1; funext i; exact (mrpow_eq_spectral (hF i) y).symm

private lemma padBlock0_posSemidef {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : (padBlock0 hm A).PosSemidef := by
  have heq : padBlock0 hm A = bDiag (fun i : Fin m => if i = ⟨0, hm⟩ then A else 0) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases h1 : i = ⟨0, hm⟩ <;> by_cases h2 : j = ⟨0, hm⟩
    · subst h1; subst h2; simp [padBlock0, bDiag]
    · subst h1; simp [padBlock0, bDiag, h2, Ne.symm h2]
    · subst h2; simp [padBlock0, bDiag, h1, Ne.symm h1]
    · simp [padBlock0, bDiag, h1, h2]
  rw [heq]; refine bDiag_posSemidef _ fun i => by split_ifs; exact hA; exact Matrix.PosSemidef.zero

private lemma padBlock0_sval {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (i : Fin (Fintype.card (Fin m × Fin n))) :
    sval (padBlock0 hm A) i =
      if h : i.val < Fintype.card (Fin n) then sval A ⟨i.val, h⟩ else 0 := by
  let P : Matrix (Fin m × Fin n) (Fin n) ℂ := fun p r => if p.1 = ⟨0, hm⟩ then A p.2 r else 0
  let Q : Matrix (Fin n) (Fin m × Fin n) ℂ := fun r q => if q.1 = ⟨0, hm⟩ ∧ r = q.2 then 1 else 0
  have hPQ : P * Q = padBlock0 hm A := by
    ext ⟨a, r⟩ ⟨b, s⟩
    rw [Matrix.mul_apply]; simp only [padBlock0]
    by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp [P, Q]
    · simp only [if_neg h]; refine Finset.sum_eq_zero fun x _ => ?_
      by_cases ha : a = ⟨0, hm⟩
      · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩; simp [P, Q, ha, hb]
      · simp [P, Q, ha]
  have hQP : Q * P = A := by
    ext r s
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [P, Q]
    · intro l _ hl; exact Finset.sum_eq_zero fun z _ => by simp [Q, hl]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have h := eigs0_mul_comm_pad P Q (hPQ.symm ▸ padBlock0_posSemidef hm hA) (hQP.symm ▸ hA) i
  rw [sval_eq_eigs0_of_psd (padBlock0_posSemidef hm hA) i]
  have h1 : (padBlock0_posSemidef hm hA).isHermitian.eigenvalues₀ i =
      if h : i.val < Fintype.card (Fin n) then hA.isHermitian.eigenvalues₀ ⟨i.val, h⟩ else 0 := by
    simpa [hPQ, hQP] using h
  rw [h1]; split_ifs with hi
  · exact (sval_eq_eigs0_of_psd hA ⟨i.val, hi⟩).symm
  · rfl

private lemma padBlock0_mrpow {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {y : ℝ} (hy : 0 < y) :
    mrpow (padBlock0 hm A) y = padBlock0 hm (mrpow A y) := by
  have heq : padBlock0 hm A = bDiag (fun i : Fin m => if i = ⟨0, hm⟩ then A else 0) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases h1 : i = ⟨0, hm⟩ <;> by_cases h2 : j = ⟨0, hm⟩
    · subst h1; subst h2; simp [padBlock0, bDiag]
    · subst h1; simp [padBlock0, bDiag, h2, Ne.symm h2]
    · subst h2; simp [padBlock0, bDiag, h1, Ne.symm h1]
    · simp [padBlock0, bDiag, h1, h2]
  rw [heq, bDiag_mrpow _ (fun i => by split_ifs; exact hA; exact Matrix.PosSemidef.zero) y]
  have h0 : mrpow (0 : Matrix (Fin n) (Fin n) ℂ) y = 0 := by
    rw [mrpow_eq_spectral Matrix.PosSemidef.zero y]
    have hdiag : ∀ i : Fin n, (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef).isHermitian.eigenvalues i = 0 := by
      intro i; rw [Matrix.IsHermitian.eigenvalues_eq]; simp
    simp [hdiag, Real.zero_rpow hy.ne']
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases h1 : i = ⟨0, hm⟩ <;> by_cases h2 : j = ⟨0, hm⟩
  · subst h1; subst h2; simp [bDiag, padBlock0]
  · subst h1; simp [bDiag, padBlock0, h2, Ne.symm h2]
  · subst h2; simp [bDiag, padBlock0, h1, Ne.symm h1]
  · simp [bDiag, padBlock0, h1, h2, h0]

private lemma eigs0_eq_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℂ} (h : M₁ = M₂) (h1 : M₁.PosSemidef) (h2 : M₂.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    h1.isHermitian.eigenvalues₀ i = h2.isHermitian.eigenvalues₀ i := by
  subst h; rfl

private lemma bourin_uchiyama_rpow {m n : ℕ} (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).PosDef)
    {r : ℝ} (hr : 1 ≤ r) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (∑ l : Fin m, mrpow (A l) r) i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow (∑ l : Fin m, A l) r) i := by
  by_cases hr1 : r = 1
  · subst hr1
    simp_rw [mrpow_one (hA _).posSemidef, mrpow_one (posSemidef_finset_sum _ _ fun l _ => (hA l).posSemidef)]
    exact le_rfl
  have hrgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set S : Matrix (Fin n) (Fin n) ℂ := ∑ l : Fin m, A l
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_finset_sum _ _ fun l _ => (hA l).posSemidef).1, fun x hx => ?_⟩
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.lt_def]
    have hpos : ∀ l ∈ Finset.univ, (0 : ℂ) < star x ⬝ᵥ A l *ᵥ x :=
      fun l _ => (Matrix.posDef_iff_dotProduct_mulVec.mp (hA l)).2 hx
    exact ⟨by simpa [Complex.re_sum] using Finset.sum_pos (fun l hl => (Complex.lt_def.mp (hpos l hl)).1) Finset.univ_nonempty,
           by simpa [Complex.im_sum] using (Finset.sum_eq_zero fun l hl => (Complex.lt_def.mp (hpos l hl)).2.symm).symm⟩
  let X : Fin m → Matrix (Fin n) (Fin n) ℂ := fun l => mrpow S (-1 / 2) * A l * mrpow S (-1 / 2)
  have hX : ∀ l, (X l).PosDef := fun l => posDef_conj_posDef (mrpow_posDef hS _) (hA l)
  have hXsum : ∑ l : Fin m, X l = 1 := by
    simp only [X, ← Finset.mul_sum, ← Finset.sum_mul]
    calc mrpow S (-1 / 2) * S * mrpow S (-1 / 2)
        = mrpow S (-1 / 2) * mrpow S 1 * mrpow S (-1 / 2) := by rw [mrpow_one hS.posSemidef]
      _ = 1 := by rw [← mrpow_add hS, ← mrpow_add hS]; norm_num; exact mrpow_zero hS.posSemidef
  let E : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := fun p q =>
    if q.1 = ⟨0, hm⟩ then (mrpow (X p.1) (1 / 2) * mrpow S (1 / 2)) p.2 q.2 else 0
  let T : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := E * Eᴴ
  have hT_psd : T.PosSemidef := by
    simpa [T, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Eᴴ
  have hk_mn_val : k ≤ m * n := le_trans hk (Nat.le_mul_of_pos_left n hm)
  have hEtE : Eᴴ * E = padBlock0 hm S := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb
      have hterm : ∀ (l : Fin m) (z : Fin n),
          Eᴴ (⟨0, hm⟩, x) (l, z) * E (l, z) (⟨0, hm⟩, y) =
          (mrpow (X l) (1 / 2) * mrpow S (1 / 2))ᴴ x z *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2)) z y := fun l z => by
        change star (E (l, z) (⟨0, hm⟩, x)) * E (l, z) (⟨0, hm⟩, y) =
          star ((mrpow (X l) (1 / 2) * mrpow S (1 / 2)) z x) * (mrpow (X l) (1 / 2) * mrpow S (1 / 2)) z y
        dsimp [E]
      simp_rw [hterm, ← Matrix.mul_apply]
      have hsum_m : ∑ l : Fin m, ((mrpow (X l) (1 / 2) * mrpow S (1 / 2))ᴴ *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2))) x y =
          (∑ l : Fin m, (mrpow (X l) (1 / 2) * mrpow S (1 / 2))ᴴ *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2))) x y := by rw [Matrix.sum_apply]
      rw [hsum_m]
      have heq : ∑ l : Fin m, (mrpow (X l) (1 / 2) * mrpow S (1 / 2))ᴴ *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2)) = S := by
        have ht : ∀ l : Fin m, (mrpow (X l) (1 / 2) * mrpow S (1 / 2))ᴴ *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2)) = mrpow S (1 / 2) * X l * mrpow S (1 / 2) := fun l => by
          rw [Matrix.conjTranspose_mul, (mrpow_posDef hS _).1, (mrpow_posDef (hX l) _).1]
          calc mrpow S (1 / 2) * mrpow (X l) (1 / 2) * (mrpow (X l) (1 / 2) * mrpow S (1 / 2))
              = mrpow S (1 / 2) * (mrpow (X l) (1 / 2) * mrpow (X l) (1 / 2)) * mrpow S (1 / 2) := by
                  simp [Matrix.mul_assoc]
            _ = mrpow S (1 / 2) * X l * mrpow S (1 / 2) := by
                  rw [← mrpow_add (hX l)]; norm_num; rw [mrpow_one (hX l).posSemidef]
        simp_rw [ht, ← Finset.sum_mul, ← Finset.mul_sum, hXsum, mul_one, ← mrpow_add hS]
        norm_num; exact mrpow_one hS.posSemidef
      rw [heq]; simp [padBlock0]
    · simp only [padBlock0, if_neg h]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases ha : a = ⟨0, hm⟩
      · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩
        rw [show E (l, z) (b, y) = 0 by simp [E, hb], mul_zero]
      · rw [show Eᴴ (a, x) (l, z) = 0 by change star (E (l, z) (a, x)) = 0; simp [E, ha], zero_mul]
  have hD_eq : blockPinch T = bDiag (fun l => mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [blockPinch, bDiag]
    by_cases hab : a = b
    · subst hab; simp only [if_true]
      have : (mrpow (X a) (1 / 2) * S * mrpow (X a) (1 / 2)) x y =
          ((mrpow (X a) (1 / 2) * mrpow S (1 / 2)) * (mrpow (X a) (1 / 2) * mrpow S (1 / 2))ᴴ) x y := by
        rw [Matrix.conjTranspose_mul, (mrpow_posDef hS _).1, (mrpow_posDef (hX a) _).1]
        refine congrFun (congrFun ?_ x) y
        calc mrpow (X a) (1 / 2) * S * mrpow (X a) (1 / 2)
            = mrpow (X a) (1 / 2) * (mrpow S (1 / 2) * mrpow S (1 / 2)) * mrpow (X a) (1 / 2) := by
                rw [← mrpow_add hS]; norm_num; rw [mrpow_one hS.posSemidef]
          _ = mrpow (X a) (1 / 2) * mrpow S (1 / 2) * (mrpow S (1 / 2) * mrpow (X a) (1 / 2)) := by
                simp [Matrix.mul_assoc]
      rw [this]
      change (∑ q : Fin m × Fin n, E (a, x) q * star (E (a, y) q)) =
        ((mrpow (X a) (1 / 2) * mrpow S (1 / 2)) * (mrpow (X a) (1 / 2) * mrpow S (1 / 2))ᴴ) x y
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
      · rw [Matrix.mul_apply]; simp [E, Matrix.conjTranspose_apply]
      · intro l _ hl; exact Finset.sum_eq_zero fun z _ => by simp [E, hl]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp [hab]
  let D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := blockPinch T
  have hD_eq' : D = bDiag (fun l => mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) := hD_eq
  have hD_pos : D.PosDef := by
    rw [hD_eq']; exact bDiag_posDef _ fun l => posDef_conj_posDef (mrpow_posDef (hX l) _) hS
  have hLHS_eq : Eᴴ * mrpow D (r - 1) * E = padBlock0 hm (∑ l : Fin m, mrpow (A l) r) := by
    have hDr : mrpow D (r - 1) =
        bDiag (fun l => mrpow (mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) (r - 1)) := by
      rw [hD_eq']; exact bDiag_mrpow _ (fun l => (posDef_conj_posDef (mrpow_posDef (hX l) _) hS).posSemidef) (r - 1)
    rw [hDr]
    ext ⟨a, x⟩ ⟨b, y⟩
    by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb
      simp only [padBlock0, if_true, and_self]
      have hterm : ∀ l : Fin m,
          (mrpow S (1 / 2) * mrpow (X l) (1 / 2)) *
            mrpow (mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) (r - 1) *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2)) = mrpow (A l) r := fun l => by
        let B := mrpow S (1 / 2) * mrpow (X l) (1 / 2)
        have hBu : IsUnit B := (mrpow_posDef hS _).isUnit.mul (mrpow_posDef (hX l) _).isUnit
        have hB1 : Bᴴ * B = mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2) := by
          dsimp [B]; rw [Matrix.conjTranspose_mul, (mrpow_posDef (hX l) _).1, (mrpow_posDef hS _).1]
          calc mrpow (X l) (1 / 2) * mrpow S (1 / 2) * (mrpow S (1 / 2) * mrpow (X l) (1 / 2))
              = mrpow (X l) (1 / 2) * (mrpow S (1 / 2) * mrpow S (1 / 2)) * mrpow (X l) (1 / 2) := by
                  simp [Matrix.mul_assoc]
            _ = _ := by rw [← mrpow_add hS]; norm_num; rw [mrpow_one hS.posSemidef]
        have hB2 : B * Bᴴ = A l := by
          dsimp [B, X]; rw [Matrix.conjTranspose_mul, (mrpow_posDef (hX l) _).1, (mrpow_posDef hS _).1]
          calc mrpow S (1 / 2) * mrpow (X l) (1 / 2) * (mrpow (X l) (1 / 2) * mrpow S (1 / 2))
              = mrpow S (1 / 2) * (mrpow (X l) (1 / 2) * mrpow (X l) (1 / 2)) * mrpow S (1 / 2) := by
                  simp [Matrix.mul_assoc]
            _ = (mrpow S (1 / 2) * mrpow S (-1 / 2)) * A l * (mrpow S (-1 / 2) * mrpow S (1 / 2)) := by
                  rw [← mrpow_add (hX l)]; norm_num; rw [mrpow_one (hX l).posSemidef]
                  simp only [X, neg_div, Matrix.mul_assoc]
            _ = A l := by rw [← mrpow_add hS, ← mrpow_add hS]; norm_num; simp [mrpow_zero hS.posSemidef]
        have hp := mrpow_polar_conj hBu r
        rw [hB1, hB2] at hp
        have hBct : Bᴴ = mrpow (X l) (1 / 2) * mrpow S (1 / 2) := by
          dsimp [B]; rw [Matrix.conjTranspose_mul, (mrpow_posDef (hX l) _).1, (mrpow_posDef hS _).1]
        rwa [hBct] at hp
      have hmat : (Eᴴ * bDiag (fun l => mrpow (mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) (r - 1)) * E)
          (⟨0, hm⟩, x) (⟨0, hm⟩, y) =
          (∑ l : Fin m, (mrpow S (1 / 2) * mrpow (X l) (1 / 2)) *
            mrpow (mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) (r - 1) *
            (mrpow (X l) (1 / 2) * mrpow S (1 / 2))) x y := by
        let G : Fin m → Matrix (Fin n) (Fin n) ℂ :=
          fun l => mrpow (mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) (r - 1)
        let B : Fin m → Matrix (Fin n) (Fin n) ℂ :=
          fun l => mrpow (X l) (1 / 2) * mrpow S (1 / 2)
        have hBE : ∀ (l : Fin m) (z : Fin n),
            (bDiag G * E) (l, z) (⟨0, hm⟩, y) = (G l * B l) z y := fun l z => by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
          · rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun w _ => by simp [bDiag, E, G, B]
          · intro l' _ hl'; exact Finset.sum_eq_zero fun w _ => by
              rw [show bDiag G (l, z) (l', w) = 0 by simp [bDiag, hl'.symm], zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hBct : ∀ (l : Fin m), (B l)ᴴ = mrpow S (1 / 2) * mrpow (X l) (1 / 2) := fun l => by
          dsimp [B]; rw [Matrix.conjTranspose_mul, (mrpow_posDef hS _).1, (mrpow_posDef (hX l) _).1]
        rw [Matrix.mul_assoc]; change (Eᴴ * (bDiag G * E)) (⟨0, hm⟩, x) (⟨0, hm⟩, y) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : ∀ z : Fin n, Eᴴ (⟨0, hm⟩, x) (l, z) * (bDiag G * E) (l, z) (⟨0, hm⟩, y) =
            (B l)ᴴ x z * (G l * B l) z y := fun z => by
          rw [hBE]
          congr 1
        simp_rw [h1, ← Matrix.mul_apply, hBct l]
        rw [← Matrix.mul_assoc]
      rw [hmat]; simp_rw [hterm]
    · rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [padBlock0, if_neg h]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases ha : a = ⟨0, hm⟩
      · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩
        have hDE : (bDiag (fun l => mrpow (mrpow (X l) (1 / 2) * S * mrpow (X l) (1 / 2)) (r - 1)) * E) (l, z) (b, y) = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun q _ => by simp [E, hb]
        rw [hDE, mul_zero]
      · rw [show Eᴴ (a, x) (l, z) = 0 by change star (E (l, z) (a, x)) = 0; simp [E, ha], zero_mul]
  have hk_mn : k ≤ Fintype.card (Fin m × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_trans hk (Nat.le_mul_of_pos_left n hm)
  -- Transfer via padBlock0 to Fin m × Fin n (equiv to Fin (m * n))
  let emn : Fin (m * n) ≃ Fin m × Fin n :=
    (finProdFinEquiv (m := m) (n := n)).symm
  let Pmn : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := (mrpow D (r - 1)).reindex emn.symm emn.symm
  let Tmn : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := T.reindex emn.symm emn.symm
  let Qmn : Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
    (mrpow D ((r - 1) / 2) * T * mrpow D ((r - 1) / 2)).reindex emn.symm emn.symm
  have hQ_psd : Qmn.PosSemidef := by
    have h0 := hT_psd.mul_mul_conjTranspose_same (mrpow D ((r - 1) / 2))
    rw [show (mrpow D ((r - 1) / 2))ᴴ = mrpow D ((r - 1) / 2) from (mrpow_posDef hD_pos _).1] at h0
    exact h0.submatrix emn
  have hsval_reidx : ∀ (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ),
      (∀ i : Fin (Fintype.card (Fin m × Fin n)),
        sval M i = sval (M.reindex emn.symm emn.symm) (i.cast (by simp))) := fun M i => by
    unfold sval; congr 1
    refine posSemidef_eigs0_eq_of_charpoly (by simp) (Matrix.posSemidef_conjTranspose_mul_self M)
      (Matrix.posSemidef_conjTranspose_mul_self _) ?_ i
    have hsub : (M.reindex emn.symm emn.symm)ᴴ * (M.reindex emn.symm emn.symm) =
        (Mᴴ * M).reindex emn.symm emn.symm := by
      ext x y; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        ← Equiv.sum_comp emn]
    rw [hsub, Matrix.charpoly_reindex]
  have heq_LHS_Q : ∀ i : Fin (Fintype.card (Fin m × Fin n)),
      sval (Eᴴ * mrpow D (r - 1) * E) i = hQ_psd.isHermitian.eigenvalues₀ (i.cast (by simp)) := by
    intro i
    let A1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Eᴴ * mrpow D ((r - 1) / 2)
    let A2 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := mrpow D ((r - 1) / 2) * E
    have h1 : A1 * A2 = Eᴴ * mrpow D (r - 1) * E := by
      dsimp [A1, A2]
      calc Eᴴ * mrpow D ((r - 1) / 2) * (mrpow D ((r - 1) / 2) * E)
          = Eᴴ * (mrpow D ((r - 1) / 2) * mrpow D ((r - 1) / 2)) * E := by simp [Matrix.mul_assoc]
        _ = Eᴴ * mrpow D (r - 1) * E := by rw [← mrpow_add hD_pos]; congr 2; ring
    have h2 : A2 * A1 = mrpow D ((r - 1) / 2) * T * mrpow D ((r - 1) / 2) := by
      dsimp [A1, A2, T]; simp [Matrix.mul_assoc]
    have hP1 : (A1 * A2).PosSemidef := by
      rw [h1, hLHS_eq]
      exact padBlock0_posSemidef hm (posSemidef_finset_sum _ _ fun l _ => (mrpow_posDef (hA l) r).posSemidef)
    have hP2 : (A2 * A1).PosSemidef := by
      rw [h2]; have h0 := hT_psd.mul_mul_conjTranspose_same (mrpow D ((r - 1) / 2))
      rwa [(mrpow_posDef hD_pos _).1] at h0
    have hc := eigs0_mul_comm_pad A1 A2 hP1 hP2 i
    rw [← h1, sval_eq_eigs0_of_psd hP1 i]
    have hcp : (A2 * A1).charpoly = Qmn.charpoly := by
      rw [h2]; have : Qmn = (mrpow D ((r - 1) / 2) * T * mrpow D ((r - 1) / 2)).reindex emn.symm emn.symm := rfl
      rw [this, Matrix.charpoly_reindex]
    have hq := posSemidef_eigs0_eq_of_charpoly (by simp) hP2 hQ_psd hcp i
    have hc' : hP1.isHermitian.eigenvalues₀ i = hP2.isHermitian.eigenvalues₀ i := by
      rw [dif_pos i.isLt] at hc; exact hc
    exact hc'.trans hq
  have hQ_cp : Qmn.charpoly = (Pmn * Tmn).charpoly := by
    have h1 : (mrpow D ((r - 1) / 2) * T * mrpow D ((r - 1) / 2)).charpoly = (mrpow D (r - 1) * T).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← mrpow_add hD_pos]; congr 2; ring
    have h2 : Pmn * Tmn = (mrpow D (r - 1) * T).reindex emn.symm emn.symm := by
      ext x y; simp [Pmn, Tmn, Matrix.mul_apply, Matrix.reindex_apply, ← Equiv.sum_comp emn]
    rw [show Qmn = (mrpow D ((r - 1) / 2) * T * mrpow D ((r - 1) / 2)).reindex emn.symm emn.symm from rfl,
        h2, Matrix.charpoly_reindex, Matrix.charpoly_reindex, h1]
  have hlog : ∀ j : ℕ, j ≤ k →
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
        hQ_psd.isHermitian.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; omega⟩ ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
        (sval D ⟨i.val, by omega⟩ ^ (r - 1) * sval T ⟨i.val, by omega⟩) := by
    intro j hj
    have hj_mn : j ≤ m * n := by have := hk_mn; simp at this; omega
    let μ : Fin (m * n) → ℂ := fun i => (hQ_psd.isHermitian.eigenvalues₀ (i.cast (by simp)) : ℂ)
    have hμ_anti : Antitone (fun i => ‖μ i‖) := fun x y hxy => by
      simp only [μ, Complex.norm_real, Real.norm_of_nonneg (eigenvalues₀_nonneg hQ_psd _)]
      exact hQ_psd.isHermitian.eigenvalues₀_antitone hxy
    have hμ_roots : Multiset.map μ Finset.univ.val = (Pmn * Tmn).charpoly.roots := by
      rw [← hQ_cp, hQ_psd.isHermitian.roots_charpoly_eq_eigenvalues]
      have h1 := congrArg (Multiset.map Complex.ofReal) (multiset_eigs_eq_eigs0 hQ_psd.isHermitian)
      simp only [Multiset.map_map, Function.comp_def] at h1
      have h2 : Multiset.map (RCLike.ofReal ∘ hQ_psd.isHermitian.eigenvalues) Finset.univ.val =
          Multiset.map (fun x => (hQ_psd.isHermitian.eigenvalues₀ x : ℂ)) Finset.univ.val := h1
      rw [h2]
      exact multiset_map_equiv (finCongr (Fintype.card_fin (m * n)).symm)
        (fun x => (hQ_psd.isHermitian.eigenvalues₀ x : ℂ))
    have hw := weyl_prod hj_mn (Pmn * Tmn) μ hμ_anti hμ_roots
    have hh := horn_prod hj_mn Pmn Tmn
    have hchain := le_trans hw hh
    have hPmn_sval : ∀ i : Fin (Fintype.card (Fin (m * n))),
        sval Pmn i = sval D (i.cast (by simp)) ^ (r - 1) := fun i => by
      have h0 := (hsval_reidx (mrpow D (r - 1)) (i.cast (by simp))).symm
      exact h0.trans (sval_mrpow_of_psd hD_pos.posSemidef (by linarith) _)
    have hTmn_sval : ∀ i : Fin (Fintype.card (Fin (m * n))),
        sval Tmn i = sval T (i.cast (by simp)) := fun i =>
      (hsval_reidx T (i.cast (by simp))).symm
    have hL : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
          hQ_psd.isHermitian.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; omega⟩ =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m * n) => i.val < j), ‖μ i‖ := by
      refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
      · intro i _; simp [μ, Real.norm_of_nonneg (eigenvalues₀_nonneg hQ_psd _)]
    have hR : ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin (m * n))) => i.val < j),
          (sval Pmn i * sval Tmn i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
          (sval D ⟨i.val, by omega⟩ ^ (r - 1) * sval T ⟨i.val, by omega⟩) := by
      symm
      refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
      · intro i _; rw [hPmn_sval, hTmn_sval]; rfl
    rw [hL, ← hR]; exact hchain
  have hsum_maj := weakLogMaj_imp_weakMaj
    (fun i : Fin k => hQ_psd.isHermitian.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
    (fun i : Fin k => sval D ⟨i.val, by omega⟩ ^ (r - 1) * sval T ⟨i.val, by omega⟩)
    (fun i => eigenvalues₀_nonneg hQ_psd _)
    (fun i => mul_nonneg (Real.rpow_nonneg (sval_nonneg _ _) _) (sval_nonneg _ _))
    (fun a b hab => hQ_psd.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hab))
    hlog
  have hhold := holder_sum_rpow
    (fun i : Fin k => sval D ⟨i.val, by omega⟩)
    (fun i : Fin k => sval T ⟨i.val, by omega⟩)
    (fun i => sval_nonneg _ _) (fun i => sval_nonneg _ _) hrgt
  have hpinch_r : ∑ i : Fin k, sval D ⟨i.val, by omega⟩ ^ r ≤ ∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r :=
    weakMaj_rpow (fun i : Fin k => sval D ⟨i.val, by omega⟩) (fun i : Fin k => sval T ⟨i.val, by omega⟩)
      (fun i => sval_nonneg _ _) (fun i => sval_nonneg _ _)
      (fun a b hab => sval_antitone D (Fin.le_iff_val_le_val.mpr hab)) hr fun j hj => by
      have hp := pinching_weakMaj hm hT_psd (k := j) (le_trans hj hk_mn)
      have hconv : ∀ M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval M ⟨i.val, by omega⟩ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin m × Fin n)) => i.val < j), sval M i :=
        fun M => Finset.sum_nbij (fun i : Fin k => ⟨i.val, by omega⟩)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hconv D, hconv T]; exact hp
  have hsum_DT : ∑ i : Fin k, sval D ⟨i.val, by omega⟩ ^ (r - 1) * sval T ⟨i.val, by omega⟩ ≤
      ∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r := by
    have hTn : 0 ≤ ∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) r
    calc ∑ i : Fin k, sval D ⟨i.val, by omega⟩ ^ (r - 1) * sval T ⟨i.val, by omega⟩
        ≤ (∑ i : Fin k, sval D ⟨i.val, by omega⟩ ^ r) ^ ((r - 1) / r) *
            (∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r) ^ (1 / r) := hhold
      _ ≤ (∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r) ^ ((r - 1) / r) *
            (∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r) ^ (1 / r) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) r)
              hpinch_r (div_nonneg (by linarith) (by linarith)))
            (Real.rpow_nonneg hTn _)
      _ = ∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r := by
          rw [← Real.rpow_add' hTn (by have hsum : (r - 1) / r + 1 / r = 1 := by { field_simp; ring }; rw [hsum]; norm_num),
              show (r - 1) / r + 1 / r = 1 by field_simp; ring, Real.rpow_one]
  have hT_eq_S : ∀ i : Fin k, sval T ⟨i.val, by omega⟩ = sval S ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := fun i => by
    have hcard_mn : Fintype.card (Fin m × Fin n) = m * n := by simp
    have hilt : i.val < Fintype.card (Fin m × Fin n) := by rw [hcard_mn]; exact lt_of_lt_of_le i.isLt hk_mn_val
    have hin : i.val < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hk
    have h1 := eigs0_mul_comm_pad E Eᴴ hT_psd (hEtE.symm ▸ padBlock0_posSemidef hm hS.posSemidef) ⟨i.val, hilt⟩
    rw [sval_eq_eigs0_of_psd hT_psd ⟨i.val, hilt⟩]
    have h2 : sval (padBlock0 hm S) ⟨i.val, hilt⟩ = sval S ⟨i.val, hin⟩ := by
      rw [padBlock0_sval hm hS.posSemidef, dif_pos hin]
    rw [← h2, sval_eq_eigs0_of_psd (padBlock0_posSemidef hm hS.posSemidef)]
    have h1' : hT_psd.isHermitian.eigenvalues₀ ⟨i.val, hilt⟩ =
        (padBlock0_posSemidef hm hS.posSemidef).isHermitian.eigenvalues₀ ⟨i.val, hilt⟩ := by
      rw [dif_pos hilt] at h1
      exact h1.trans (eigs0_eq_of_eq hEtE (hEtE.symm ▸ padBlock0_posSemidef hm hS.posSemidef) (padBlock0_posSemidef hm hS.posSemidef) ⟨i.val, hilt⟩)
    exact h1'
  have hL_fin : ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (∑ l : Fin m, mrpow (A l) r) i =
      ∑ i : Fin k, hQ_psd.isHermitian.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := by
    symm
    refine Finset.sum_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      have h1 := heq_LHS_Q ⟨i.val, by omega⟩
      rw [hLHS_eq, padBlock0_sval hm (posSemidef_finset_sum _ _ fun l _ => (mrpow_posDef (hA l) r).posSemidef),
          dif_pos (by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hk)] at h1
      exact h1.symm
  have hR_fin : ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (mrpow S r) i = ∑ i : Fin k, sval T ⟨i.val, by omega⟩ ^ r := by
    symm
    refine Finset.sum_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rw [hT_eq_S, sval_mrpow_of_psd hS.posSemidef (by linarith)]
  rw [hL_fin, hR_fin]; exact le_trans hsum_maj hsum_DT

/-- Singular value decomposition: `M = U * diagonal(sval M) * V` with `U, V` unitary. -/
private lemma svd_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (U V : unitary (Matrix (Fin n) (Fin n) ℂ)),
      M = (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => ((sval M (i.cast (Fintype.card_fin n).symm) : ℝ) : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ) := by
  have hP := Matrix.posSemidef_conjTranspose_mul_self M
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  let σ : Fin n → ℝ := fun i => sval M (i.cast (Fintype.card_fin n).symm)
  let v : Fin n → EuclideanSpace ℂ (Fin n) :=
    fun i => hP.isHermitian.eigenvectorBasis (e.symm (i.cast (Fintype.card_fin n).symm))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    have := orthonormal_iff_ite.mp hP.isHermitian.eigenvectorBasis.orthonormal
      (e.symm (i.cast (Fintype.card_fin n).symm)) (e.symm (j.cast (Fintype.card_fin n).symm))
    simpa [v, e.symm.injective.eq_iff, Fin.ext_iff] using this
  have hMv_inner : ∀ i j : Fin n,
      inner ℂ (WithLp.toLp 2 (M *ᵥ (v i).ofLp)) (WithLp.toLp 2 (M *ᵥ (v j).ofLp)) =
      if i = j then ((σ i ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    rw [euc_inner_eq, star_mulVec_dot, Matrix.mulVec_mulVec]
    have heig := hP.isHermitian.mulVec_eigenvectorBasis (e.symm (j.cast (Fintype.card_fin n).symm))
    have heval : hP.isHermitian.eigenvalues (e.symm (j.cast (Fintype.card_fin n).symm)) = σ j ^ 2 := by
      change hP.isHermitian.eigenvalues₀ (e (e.symm (j.cast _))) = _; simp [σ, sval_sq]
    rw [heval] at heig
    change star (v i).ofLp ⬝ᵥ (Mᴴ * M) *ᵥ (v j).ofLp = _
    rw [heig, dotProduct_smul, Complex.real_smul, ← euc_inner_eq, orthonormal_iff_ite.mp hv_orth i j]
    by_cases hij : i = j <;> simp [hij]
  let Spos : Set (Fin n) := {i | 0 < σ i}
  let u0 : Fin n → EuclideanSpace ℂ (Fin n) :=
    fun i => ((σ i)⁻¹ : ℝ) • WithLp.toLp 2 (M *ᵥ (v i).ofLp)
  have hu0_orth : Orthonormal ℂ (Spos.domRestrict u0) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, u0, hMv_inner]
    change inner ℂ ((((σ i)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (M *ᵥ (v i).ofLp))
        ((((σ j)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (M *ᵥ (v j).ofLp)) = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hMv_inner]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, Subtype.mk.injEq]
      have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
      push_cast; field_simp [hne]
    · simp [hij, Subtype.mk.injEq]
  have hcard_e : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  rcases hu0_orth.exists_orthonormalBasis_extension_of_card_eq hcard_e with ⟨u, hu⟩
  let Um : Matrix (Fin n) (Fin n) ℂ := fun r c => (u c).ofLp r
  let Vm : Matrix (Fin n) (Fin n) ℂ := fun r c => star ((v r).ofLp c)
  have hU_mem : Um ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    unitary_of_ct_mul_eq_one <| by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hi := orthonormal_iff_ite.mp u.orthonormal i j
      rw [euc_inner_eq] at hi
      have hsum : ∑ x : Fin n, Umᴴ i x * Um x j = star (u i).ofLp ⬝ᵥ (u j).ofLp := by
        refine Finset.sum_congr rfl fun x _ => by
          change star (Um x i) * Um x j = star ((u i).ofLp x) * (u j).ofLp x; rfl
      rw [hsum, hi]
  have hV_mem : Vm ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hi := orthonormal_iff_ite.mp hv_orth i j
    rw [euc_inner_eq] at hi
    have hsum : ∑ k : Fin n, Vm i k * Vmᴴ k j = star (v i).ofLp ⬝ᵥ (v j).ofLp := by
      refine Finset.sum_congr rfl fun k _ => by
        change Vm i k * star (Vm j k) = star ((v i).ofLp k) * (v j).ofLp k
        dsimp [Vm]; rw [Complex.conj_conj]
    change (∑ k : Fin n, Vm i k * Vmᴴ k j) = if i = j then 1 else 0
    rw [hsum, hi]
  have hMU : M * Vmᴴ = Um * Matrix.diagonal (fun i => (σ i : ℂ)) := by
    ext r c
    have hcol : (M * Vmᴴ) r c = (M *ᵥ (v c).ofLp) r := by
      rw [Matrix.mul_apply]; change _ = ∑ j : Fin n, M r j * (v c).ofLp j
      refine Finset.sum_congr rfl fun j _ => by
        change M r j * star (Vm c j) = M r j * (v c).ofLp j; dsimp [Vm]; rw [Complex.conj_conj]
    rw [hcol, Matrix.mul_diagonal]
    by_cases hp : 0 < σ c
    · have huc : u c = u0 c := hu c hp
      have := congrFun (congrArg WithLp.ofLp huc) r
      simp only [u0, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul] at this
      change (M *ᵥ (v c).ofLp) r = (u c).ofLp r * (σ c : ℂ)
      rw [this]
      have hne : (σ c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      push_cast; field_simp [hne]
    · have h0 : σ c = 0 := le_antisymm (not_lt.mp hp) (sval_nonneg M _)
      have hnorm : (star (M *ᵥ (v c).ofLp) ⬝ᵥ (M *ᵥ (v c).ofLp)).re = 0 := by
        have := congrArg Complex.re (hMv_inner c c)
        rw [euc_inner_eq] at this; simp [h0] at this; exact this
      have hvec0 : M *ᵥ (v c).ofLp = 0 := (dot_self_eq_zero_iff _).mp hnorm
      simp [hvec0, h0]
  refine ⟨⟨Um, hU_mem⟩, ⟨Vm, hV_mem⟩, ?_⟩
  calc M = M * (Vmᴴ * Vm) := by rw [show Vmᴴ * Vm = 1 from hV_mem.1, mul_one]
    _ = (M * Vmᴴ) * Vm := (Matrix.mul_assoc _ _ _).symm
    _ = Um * Matrix.diagonal (fun i => (σ i : ℂ)) * Vm := by rw [hMU]

/-- Ky Fan dominance theorem for arbitrary unitarily invariant norms on `M_n(ℂ)`. -/
private lemma kyFan_dominance {n : ℕ} (ν : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hν : OMA.S_arxiv_2210_14023_c2.IsUnitarilyInvariantNorm ν)
    (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hmaj : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
        OMA.S_arxiv_2210_14023_c2.singularValues X i ≤
      ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
        OMA.S_arxiv_2210_14023_c2.singularValues Y i) :
    ν X ≤ ν Y := by
  let f : (Fin n → ℝ) → ℝ := fun d => ν (Matrix.diagonal (fun i => (d i : ℂ)))
  have hadd : ∀ x y, f (x + y) ≤ f x + f y := fun x y => by
    dsimp [f]
    have : Matrix.diagonal (fun i : Fin n => (((x i + y i : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => (x i : ℂ)) + Matrix.diagonal (fun i => (y i : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this]; exact hν.2.2.2.1 _ _
  have hsmul : ∀ (c : ℝ) x, f (c • x) = |c| * f x := fun c x => by
    dsimp [f]
    have : Matrix.diagonal (fun i : Fin n => (((c * x i : ℝ) : ℂ))) =
        (c : ℂ) • Matrix.diagonal (fun i => (x i : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this, hν.2.2.1, Complex.norm_real, Real.norm_eq_abs]
  have hsign : ∀ (s : Fin n → ℝ) x, (∀ i, s i = 1 ∨ s i = -1) →
      f (fun i => s i * x i) = f x := fun s x hs => by
    dsimp [f]
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (s i : ℂ))
    have hD_mem : D ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
      unitary_of_ct_mul_eq_one <| by
        ext i j; by_cases h : i = j
        · subst h; simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Matrix.one_apply_eq, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          rcases hs i with h1 | h1 <;> simp [h1]
        · simp [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h]
    have heq : Matrix.diagonal (fun i : Fin n => ((s i * x i : ℝ) : ℂ)) =
        D * Matrix.diagonal (fun i => (x i : ℂ)) * 1 := by
      rw [mul_one, Matrix.diagonal_mul_diagonal]; congr 1; funext i; push_cast; rfl
    rw [heq]; exact hν.2.2.2.2 D 1 _ hD_mem (OneMemClass.one_mem _)
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x := fun σ x => by
    dsimp [f]
    let P : Matrix (Fin n) (Fin n) ℂ := fun i j => if σ i = j then 1 else 0
    have hP_mem : P ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
      unitary_of_ct_mul_eq_one <| by
        ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
        have heq_s : ∑ k : Fin n, Pᴴ i k * P k j = if σ.symm i = σ.symm j then 1 else 0 := by
          rw [Finset.sum_eq_single (σ.symm i)]
          · by_cases h : σ.symm i = σ.symm j
            · have hij : i = j := σ.symm.injective h
              subst hij; rw [if_pos rfl]
              change star (P (σ.symm i) i) * P (σ.symm i) i = 1
              simp [P, Equiv.apply_symm_apply]
            · rw [if_neg h]
              have hne : i ≠ j := fun hij => h (by rw [hij])
              rw [show P (σ.symm i) j = 0 by simp [P, Equiv.apply_symm_apply, hne], mul_zero]
          · intro k _ hk
            have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
            rw [show Pᴴ i k = 0 by change star (P k i) = 0; simp [P, hne], zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        simpa [σ.symm.injective.eq_iff] using heq_s
    have hPc_mem : Pᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
      unitary_of_ct_mul_eq_one <| by
        rw [Matrix.conjTranspose_conjTranspose]; exact hP_mem.2
    have heq : Matrix.diagonal (fun i : Fin n => (x (σ i) : ℂ)) =
        P * Matrix.diagonal (fun i => (x i : ℂ)) * Pᴴ := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
        · by_cases hij : i = j
          · subst hij
            rw [show Pᴴ (σ i) i = 1 by change star (P i (σ i)) = 1; simp [P],
                show P i (σ i) = 1 by simp [P]]
            simp
          · rw [Matrix.diagonal_apply_ne _ hij,
                show P i (σ j) = 0 by dsimp [P]; exact if_neg (fun h => hij (σ.injective h)),
                zero_mul, zero_mul]
        · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro k _ hk
        rw [show Pᴴ k j = 0 by change star (P j k) = 0; simp [P, hk.symm], mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    change ν (Matrix.diagonal (fun i : Fin n => (x (σ i) : ℂ))) = _
    rw [heq]; exact hν.2.2.2.2 P Pᴴ _ hP_mem hPc_mem
  have hν_eq : ∀ M : Matrix (Fin n) (Fin n) ℂ, ν M = f (OMA.S_arxiv_2210_14023_c2.singularValues M) := by
    intro M; rcases svd_matrix M with ⟨U, V, hM⟩
    dsimp [f]; conv_lhs => rw [hM]
    exact hν.2.2.2.2 (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.diagonal (fun i : Fin n => ((sval M (i.cast (Fintype.card_fin n).symm) : ℝ) : ℂ)))
      U.property V.property
  rw [hν_eq X, hν_eq Y]
  exact kyFan_dominance_diag f hadd hsmul hsign hperm
    (fun i => sval_nonneg X _) (fun i => sval_nonneg Y _)
    (fun a b hab => sval_antitone X hab) (fun a b hab => sval_antitone Y hab)
    hmaj

end Sec6_KyFan_Pinching_BU_SVD


section Sec7_MainTheorems

private lemma posDef_finset_sum_fin {m n : ℕ} (hm : 1 ≤ m)
    (F : Fin m → Matrix (Fin n) (Fin n) ℂ) (hF : ∀ i, (F i).PosDef) :
    (∑ i : Fin m, F i).PosDef := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_finset_sum _ _ fun i _ => (hF i).posSemidef).1, fun x hx => ?_⟩
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.lt_def]
  have hpos : ∀ i ∈ Finset.univ, (0 : ℂ) < star x ⬝ᵥ F i *ᵥ x :=
    fun i _ => (Matrix.posDef_iff_dotProduct_mulVec.mp (hF i)).2 hx
  exact ⟨by simpa [Complex.re_sum] using Finset.sum_pos
              (fun i hi => (Complex.lt_def.mp (hpos i hi)).1) Finset.univ_nonempty,
         by simpa [Complex.im_sum] using
              (Finset.sum_eq_zero fun i hi => (Complex.lt_def.mp (hpos i hi)).2.symm).symm⟩

private lemma kyFan_sum_mono_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hle : A ≤ B)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k), sval A i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k), sval B i := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  let v : Fin k → ι → ℂ := fun a => (hA.isHermitian.eigenvectorBasis (e.symm (a.castLE hk))).ofLp
  have horth : ∀ a b : Fin k, star (v a) ⬝ᵥ v b = if a = b then 1 else 0 := fun a b => by
    have h := orthonormal_iff_ite.mp hA.isHermitian.eigenvectorBasis.orthonormal
      (e.symm (a.castLE hk)) (e.symm (b.castLE hk))
    rw [euc_inner_eq] at h
    simpa [v, e.symm.injective.eq_iff, (Fin.castLE_injective hk).eq_iff] using h
  have hsumA : ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k), sval A i =
      ∑ a : Fin k, (star (v a) ⬝ᵥ A *ᵥ v a).re := by
    symm; refine Finset.sum_nbij (Fin.castLE hk) ?_ ?_ ?_ ?_
    · intro a _; simp [a.isLt]
    · intro a _ b _ h; exact Fin.castLE_injective hk h
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _
      rw [sval_eq_eigs0_of_psd hA,
          show (star (v a) ⬝ᵥ A *ᵥ v a).re = RCLike.re (star (v a) ⬝ᵥ A *ᵥ v a) from rfl,
          ← hA.isHermitian.eigenvalues_eq (e.symm (a.castLE hk))]
      change hA.isHermitian.eigenvalues₀ (e (e.symm (a.castLE hk))) = _; simp
  have hsumB : ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k), sval B i =
      ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k),
        hB.isHermitian.eigenvalues₀ i :=
    Finset.sum_congr rfl fun i _ => sval_eq_eigs0_of_psd hB i
  rw [hsumA, hsumB]
  refine le_trans (Finset.sum_le_sum fun a _ =>
    (posDef_le_iff_quad hA.isHermitian hB.isHermitian).mp hle (v a))
    (kyFan_sum_le_of_orthonormal hB hk v horth)

private lemma A299_gen {m n : ℕ} (hm : 1 ≤ m) (H : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (H i).PosSemidef) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m × Fin n)) => j.val < k),
      sval (bDiag H) i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k),
      sval (∑ l : Fin m, H l) i := by
  let K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := fun p q =>
    if q.1 = ⟨0, hm⟩ then (mrpow (H p.1) (1 / 2)) p.2 q.2 else 0
  have hKKh_psd : (K * Kᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Kᴴ
  have hpinch : blockPinch (K * Kᴴ) = bDiag H := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [blockPinch, bDiag]
    by_cases hab : a = b
    · subst hab; simp only [if_true, Matrix.mul_apply, Matrix.conjTranspose_apply, K,
        Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hsq : mrpow (H a) (1 / 2) * (mrpow (H a) (1 / 2))ᴴ = H a := by
        rw [(mrpow_posSemidef (hH a) _).1, mrpow_half_eq_sqrt (hH a),
            CFC.sqrt_mul_sqrt_self _ (hH a).nonneg]
      have hxy := congrFun (congrFun hsq x) y
      rw [Matrix.mul_apply] at hxy
      change (∑ q : Fin m × Fin n, K (a, x) q * star (K (a, y) q)) = H a x y
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hm⟩]
      · simpa only [K, if_true, Matrix.conjTranspose_apply, Complex.star_def] using hxy
      · intro l _ hl; exact Finset.sum_eq_zero fun z _ => by simp [K, hl]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp [hab]
  have hKhK : Kᴴ * K = padBlock0 hm (∑ l : Fin m, H l) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [padBlock0]
    by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp only [if_true, and_self, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsq : (mrpow (H l) (1 / 2))ᴴ * mrpow (H l) (1 / 2) = H l := by
        rw [(mrpow_posSemidef (hH l) _).1, mrpow_half_eq_sqrt (hH l),
            CFC.sqrt_mul_sqrt_self _ (hH l).nonneg]
      have hxy := congrFun (congrFun hsq x) y
      rw [Matrix.mul_apply] at hxy
      simp only [K, Matrix.conjTranspose_apply, if_true, Complex.star_def] at hxy ⊢
      exact hxy
    · simp only [if_neg h]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases ha : a = ⟨0, hm⟩
      · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩; simp [K, Matrix.conjTranspose_apply, ha, hb]
      · rw [show Kᴴ (a, x) (l, z) = 0 by change star (K (l, z) (a, x)) = 0; simp [K, ha], zero_mul]
  have hk_mn : k ≤ Fintype.card (Fin m × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_trans hk (Nat.le_mul_of_pos_left n hm)
  have h1 := pinching_weakMaj hm hKKh_psd hk_mn
  rw [hpinch] at h1
  refine le_trans h1 ?_
  have hS_psd := posSemidef_finset_sum Finset.univ H fun l _ => hH l
  refine le_of_eq ?_
  symm
  refine Finset.sum_nbij (fun j : Fin (Fintype.card (Fin n)) =>
      ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Fintype.card_fin] at *; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_mul_of_pos_left n hm)⟩) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.val, by rw [Fintype.card_fin]; exact lt_of_lt_of_le hi hk⟩, by simp [hi], Fin.ext rfl⟩
  · intro j _
    let i : Fin (Fintype.card (Fin m × Fin n)) :=
      ⟨j.val, lt_of_lt_of_le j.isLt (by rw [Fintype.card_fin]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_mul_of_pos_left n hm)⟩
    have he := eigs0_mul_comm_pad K Kᴴ hKKh_psd (hKhK.symm ▸ padBlock0_posSemidef hm hS_psd) i
    rw [sval_eq_eigs0_of_psd hKKh_psd i]
    have h2 : sval (padBlock0 hm (∑ l : Fin m, H l)) i = sval (∑ l : Fin m, H l) j := by
      rw [padBlock0_sval hm hS_psd, dif_pos j.isLt]
    rw [← h2, sval_eq_eigs0_of_psd (padBlock0_posSemidef hm hS_psd)]
    rw [dif_pos i.isLt] at he
    exact (he.trans (eigs0_eq_of_eq hKhK (hKhK.symm ▸ padBlock0_posSemidef hm hS_psd) (padBlock0_posSemidef hm hS_psd) i)).symm

private lemma sval_reidx_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) (M : Matrix α α ℂ) (i : Fin (Fintype.card α)) :
    sval M i = sval (M.reindex e.symm e.symm) (i.cast (Fintype.card_congr e.symm)) := by
  unfold sval; congr 1
  refine posSemidef_eigs0_eq_of_charpoly (Fintype.card_congr e.symm)
    (Matrix.posSemidef_conjTranspose_mul_self M)
    (Matrix.posSemidef_conjTranspose_mul_self _) ?_ i
  have hsub : (M.reindex e.symm e.symm)ᴴ * (M.reindex e.symm e.symm) =
      (Mᴴ * M).reindex e.symm e.symm := by
    ext x y; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      ← Equiv.sum_comp e]
  rw [hsub, Matrix.charpoly_reindex]

private lemma ASAS1_gen {m n : ℕ} (hm : 1 ≤ m) (A B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    {p r : ℝ} (hp : 0 < p) (hr : 1 ≤ r) (hpr : 1 ≤ p * r)
    (k : ℕ) (hk : k ≤ n) :
    let X := ∑ i : Fin m, mrpow (gmR (A i ^ 2) (B i ^ 2)) r
    let SA := ∑ i : Fin m, A i
    let SB := ∑ i : Fin m, B i
    let Y := mrpow (mrpow SA (r * p / 2) * mrpow SB (r * p) * mrpow SA (r * p / 2)) (1 / p)
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval X i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval Y i := by
  intro X SA SB Y
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hA2 : ∀ i, (A i ^ 2).PosDef := fun i => by
    rw [← mrpow_two (hA i).posSemidef]; exact mrpow_posDef (hA i) 2
  have hB2 : ∀ i, (B i ^ 2).PosDef := fun i => by
    rw [← mrpow_two (hB i).posSemidef]; exact mrpow_posDef (hB i) 2
  have hsqrt_sq : ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z.PosDef), CFC.sqrt (Z ^ 2) = Z :=
    fun Z hZ => CFC.sqrt_unique (sq Z).symm hZ.posSemidef.nonneg
  have hfact : ∀ i : Fin m, ∃ U : unitary (Matrix (Fin n) (Fin n) ℂ),
      gmR (A i ^ 2) (B i ^ 2) = A i * (U : Matrix (Fin n) (Fin n) ℂ) * B i := by
    intro i
    rcases lemma_2_3 (Fin n) (A i ^ 2) (B i ^ 2) (hA2 i) (hB2 i) with ⟨U, hU, heq⟩
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [gmR_eq_stmt (hA2 i) (hB2 i), heq, hsqrt_sq _ (hA i), hsqrt_sq _ (hB i)]
  choose U hU_eq using hfact
  let G_i : Fin m → Matrix (Fin n) (Fin n) ℂ := fun i => gmR (A i ^ 2) (B i ^ 2)
  have hG_pos : ∀ i, (G_i i).PosDef := fun i => gmR_posDef (hA2 i) (hB2 i)
  have hSA : SA.PosDef := posDef_finset_sum_fin hm A hA
  have hSB : SB.PosDef := posDef_finset_sum_fin hm B hB
  have hX_psd : X.PosSemidef := posSemidef_finset_sum Finset.univ _ fun i _ => (mrpow_posDef (hG_pos i) r).posSemidef
  have hY_pos : Y.PosDef := mrpow_posDef (posDef_conj_posDef (mrpow_posDef hSA _) (mrpow_posDef hSB _)) _
  let H : Matrix (Fin n) (Fin n) ℂ := ∑ i : Fin m, G_i i
  have hH_pos : H.PosDef := posDef_finset_sum_fin hm G_i hG_pos
  set SX : ℝ := ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval X i
  set SY : ℝ := ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval Y i
  have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun i _ => sval_nonneg _ _
  have hSY_nn : 0 ≤ SY := Finset.sum_nonneg fun i _ => sval_nonneg _ _
  -- Step 1: Bourin–Uchiyama `A389`
  have hstep1 : SX ≤ ∑ i : Fin k, sval H ⟨i.val, by rw [Fintype.card_fin]; omega⟩ ^ r := by
    have hbu := bourin_uchiyama_rpow hm G_i hG_pos hr k hk
    refine le_trans hbu (le_of_eq ?_)
    symm; refine Finset.sum_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; exact (sval_mrpow_of_psd hH_pos.posSemidef (by linarith) _).symm
  -- Block matrices on `Fin m × Fin n`
  let P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := fun a b =>
    if a.1 = ⟨0, hm⟩ then (mrpow (A b.1) (1 / 2)) a.2 b.2 else 0
  let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    bDiag (fun i => mrpow (A i) (1 / 2) * (U i : Matrix (Fin n) (Fin n) ℂ) * mrpow (B i) (1 / 2))
  let Q : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := fun a b =>
    if b.1 = ⟨0, hm⟩ then (mrpow (B a.1) (1 / 2)) a.2 b.2 else 0
  have hPMQ : P * (M * Q) = padBlock0 hm H := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [padBlock0]
    by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp only [if_true, and_self]
      have hcalc : (P * (M * Q)) (⟨0, hm⟩, x) (⟨0, hm⟩, y) =
          (∑ i : Fin m, A i * (U i : Matrix (Fin n) (Fin n) ℂ) * B i) x y := by
        have hMQ : ∀ (i : Fin m) (z : Fin n),
            (M * Q) (i, z) (⟨0, hm⟩, y) =
            ((mrpow (A i) (1 / 2) * (U i : Matrix (Fin n) (Fin n) ℂ) * mrpow (B i) (1 / 2)) *
              mrpow (B i) (1 / 2)) z y := fun i z => by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
          · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun w _ => by simp [M, bDiag, Q]
          · intro i' _ hi'; exact Finset.sum_eq_zero fun w _ => by
              rw [show M (i, z) (i', w) = 0 by simp [M, bDiag, hi'.symm], zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hAi : mrpow (A i) (1 / 2) * mrpow (A i) (1 / 2) = A i := by
          rw [← mrpow_add (hA i)]; norm_num; exact mrpow_one (hA i).posSemidef
        have hBi : mrpow (B i) (1 / 2) * mrpow (B i) (1 / 2) = B i := by
          rw [← mrpow_add (hB i)]; norm_num; exact mrpow_one (hB i).posSemidef
        have heq : mrpow (A i) (1 / 2) *
            ((mrpow (A i) (1 / 2) * (U i : Matrix (Fin n) (Fin n) ℂ) * mrpow (B i) (1 / 2)) *
              mrpow (B i) (1 / 2)) = A i * (U i : Matrix (Fin n) (Fin n) ℂ) * B i := by
          calc _ = (mrpow (A i) (1 / 2) * mrpow (A i) (1 / 2)) * (U i : Matrix _ _ ℂ) *
                    (mrpow (B i) (1 / 2) * mrpow (B i) (1 / 2)) := by simp [Matrix.mul_assoc]
            _ = _ := by rw [hAi, hBi]
        rw [← congrFun (congrFun heq x) y, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => by rw [hMQ]; simp [P]
      rw [hcalc]; simp_rw [← hU_eq]; rfl
    · rw [if_neg h, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨i, z⟩ _ => ?_
      by_cases ha : a = ⟨0, hm⟩
      · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩
        have hMQ0 : (M * Q) (i, z) (b, y) = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun q _ => by
            rw [show Q q (b, y) = 0 by simp [Q, hb], mul_zero]
        rw [hMQ0, mul_zero]
      · rw [show P (a, x) (i, z) = 0 by simp [P, ha], zero_mul]
  let emn : Fin (m * n) ≃ Fin m × Fin n := (finProdFinEquiv (m := m) (n := n)).symm
  have hk_mn : k ≤ m * n := le_trans hk (Nat.le_mul_of_pos_left n hm)
  have hk_card : k ≤ Fintype.card (Fin m × Fin n) := by simp [hk_mn]
  -- Step 2: Cyclic shift `P(MQ)` → `(MQ)P` via Weyl
  have hstep2 : ∑ i : Fin k, sval H ⟨i.val, by rw [Fintype.card_fin]; omega⟩ ^ r ≤
      ∑ i : Fin k, sval (M * (Q * P)) ⟨i.val, by omega⟩ ^ r := by
    let Mmn := M.reindex emn.symm emn.symm
    let QPmn := (Q * P).reindex emn.symm emn.symm
    let Hmn := (padBlock0 hm H).reindex emn.symm emn.symm
    have hHmn_psd : Hmn.PosSemidef := (padBlock0_posSemidef hm hH_pos.posSemidef).submatrix emn
    have hcp : Hmn.charpoly = (Mmn * QPmn).charpoly := by
      have h1 : Mmn * QPmn = (M * (Q * P)).reindex emn.symm emn.symm := by
        ext x y; simp [Mmn, QPmn, Matrix.mul_apply, Matrix.reindex_apply, ← Equiv.sum_comp emn]
      rw [h1, Matrix.charpoly_reindex, Matrix.charpoly_reindex, ← hPMQ, Matrix.charpoly_mul_comm,
          Matrix.mul_assoc]
    refine weakLogMaj_rpow_imp_weakMaj
      (fun i : Fin k => sval H ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
      (fun i : Fin k => sval (M * (Q * P)) ⟨i.val, by omega⟩)
      (fun i => sval_nonneg _ _) (fun i => sval_nonneg _ _)
      (fun a b hab => sval_antitone H (Fin.le_iff_val_le_val.mpr hab)) (by linarith) fun j hj => ?_
    have hj_mn : j ≤ m * n := le_trans hj hk_mn
    let μ : Fin (m * n) → ℂ := fun i => (hHmn_psd.isHermitian.eigenvalues₀ (i.cast (by simp)) : ℂ)
    have hμ_anti : Antitone (fun i => ‖μ i‖) := fun a b hab => by
      simp only [μ, Complex.norm_real, Real.norm_of_nonneg (eigenvalues₀_nonneg hHmn_psd _)]
      exact hHmn_psd.isHermitian.eigenvalues₀_antitone hab
    have hμ_roots : Multiset.map μ Finset.univ.val = (Mmn * QPmn).charpoly.roots := by
      rw [← hcp, hHmn_psd.isHermitian.roots_charpoly_eq_eigenvalues]
      have h1 := congrArg (Multiset.map Complex.ofReal) (multiset_eigs_eq_eigs0 hHmn_psd.isHermitian)
      simp only [Multiset.map_map, Function.comp_def] at h1
      rw [show Multiset.map (RCLike.ofReal ∘ hHmn_psd.isHermitian.eigenvalues) Finset.univ.val =
            Multiset.map (fun x => (hHmn_psd.isHermitian.eigenvalues x : ℂ)) Finset.univ.val from rfl, h1]
      exact multiset_map_equiv (finCongr (by simp : m * n = Fintype.card (Fin (m * n))))
        (fun x => (hHmn_psd.isHermitian.eigenvalues₀ x : ℂ))
    have hw := weyl_prod hj_mn (Mmn * QPmn) μ hμ_anti hμ_roots
    have hL : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval H ⟨i.val, by rw [Fintype.card_fin]; omega⟩ =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m * n) => i.val < j), ‖μ i‖ := by
      refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
      · intro i _
        simp only [μ, Complex.norm_real, Real.norm_of_nonneg (eigenvalues₀_nonneg hHmn_psd _)]
        have hi_mn : i.val < Fintype.card (Fin m × Fin n) := by have := hk_mn; simp; omega
        rw [← sval_eq_eigs0_of_psd hHmn_psd]
        have hr0 := (sval_reidx_equiv emn (padBlock0 hm H) ⟨i.val, hi_mn⟩).symm
        have hin : i.val < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hk
        exact (hr0.trans (by rw [padBlock0_sval hm hH_pos.posSemidef, dif_pos hin])).symm
    have hR : ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin (m * n))) => i.val < j),
          sval (Mmn * QPmn) i =
        ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval (M * (Q * P)) ⟨i.val, by omega⟩ := by
      symm; refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
      · intro i _
        have h1 : Mmn * QPmn = (M * (Q * P)).reindex emn.symm emn.symm := by
          ext x y; simp [Mmn, QPmn, Matrix.mul_apply, Matrix.reindex_apply, ← Equiv.sum_comp emn]
        rw [h1]; exact sval_reidx_equiv emn (M * (Q * P)) ⟨i.val, by have := hk_mn; simp; omega⟩
    rw [hL, ← hR]; exact hw
  -- Step 3: Horn + Cauchy–Schwarz
  have hstep3 : ∑ i : Fin k, sval (M * (Q * P)) ⟨i.val, by omega⟩ ^ r ≤
      Real.sqrt (∑ i : Fin k, sval M ⟨i.val, by omega⟩ ^ (2 * r)) *
      Real.sqrt (∑ i : Fin k, sval (Q * P) ⟨i.val, by omega⟩ ^ (2 * r)) := by
    have hhorn : ∑ i : Fin k, sval (M * (Q * P)) ⟨i.val, by omega⟩ ^ r ≤
        ∑ i : Fin k, (sval M ⟨i.val, by omega⟩ * sval (Q * P) ⟨i.val, by omega⟩) ^ r := by
      let Mmn := M.reindex emn.symm emn.symm
      let QPmn := (Q * P).reindex emn.symm emn.symm
      have h1 : Mmn * QPmn = (M * (Q * P)).reindex emn.symm emn.symm := by
        ext x y; simp [Mmn, QPmn, Matrix.mul_apply, Matrix.reindex_apply, ← Equiv.sum_comp emn]
      refine weakLogMaj_rpow_imp_weakMaj
        (fun i : Fin k => sval (M * (Q * P)) ⟨i.val, by omega⟩)
        (fun i : Fin k => sval M ⟨i.val, by omega⟩ * sval (Q * P) ⟨i.val, by omega⟩)
        (fun i => sval_nonneg _ _) (fun i => mul_nonneg (sval_nonneg _ _) (sval_nonneg _ _))
        (fun a b hab => sval_antitone _ (Fin.le_iff_val_le_val.mpr hab)) (by linarith) fun j hj => ?_
      have hh := horn_prod (le_trans hj hk_mn) Mmn QPmn
      have hL : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval (M * (Q * P)) ⟨i.val, by omega⟩ =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin (m * n))) => i.val < j),
            sval (Mmn * QPmn) i := by
        refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun i _ => by rw [h1]; exact sval_reidx_equiv emn (M * (Q * P)) ⟨i.val, by omega⟩)
      have hR : ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin (m * n))) => i.val < j),
            (sval Mmn i * sval QPmn i) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
            (sval M ⟨i.val, by omega⟩ * sval (Q * P) ⟨i.val, by omega⟩) := by
        symm; refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun i _ => by
            have himn : i.val < Fintype.card (Fin m × Fin n) := by simp; exact lt_of_lt_of_le i.isLt hk_mn
            exact congrArg₂ (· * ·) (sval_reidx_equiv emn M ⟨i.val, himn⟩)
              (sval_reidx_equiv emn (Q * P) ⟨i.val, himn⟩))
      rw [hL, ← hR]; exact hh
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin k => sval M ⟨i.val, by omega⟩ ^ r)
      (fun i : Fin k => sval (Q * P) ⟨i.val, by omega⟩ ^ r)
    have hpow2 : ∀ (x : ℝ), 0 ≤ x → (x ^ r) ^ 2 = x ^ (2 * r) := fun x hx => by
      rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring
    simp_rw [hpow2 _ (sval_nonneg _ _)] at hcs
    have hcs_sqrt : ∑ i : Fin k, sval M ⟨i.val, by omega⟩ ^ r * sval (Q * P) ⟨i.val, by omega⟩ ^ r ≤
        Real.sqrt (∑ i : Fin k, sval M ⟨i.val, by omega⟩ ^ (2 * r)) *
        Real.sqrt (∑ i : Fin k, sval (Q * P) ⟨i.val, by omega⟩ ^ (2 * r)) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg _ _) _)]
      exact Real.le_sqrt_of_sq_le hcs
    refine le_trans hhorn (le_trans (le_of_eq ?_) hcs_sqrt)
    refine Finset.sum_congr rfl fun i _ => Real.mul_rpow (sval_nonneg _ _) (sval_nonneg _ _)
  -- Step 4: `C50_gen` + `A299_gen`
  have hstep4 : ∑ i : Fin k, sval M ⟨i.val, by omega⟩ ^ (2 * r) ≤ SX := by
    let G : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := bDiag G_i
    have hG_bd : G.PosDef := bDiag_posDef G_i hG_pos
    let W : unitary (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
      ⟨bDiag (fun i => (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ),
        unitary_of_ct_mul_eq_one <| by
          rw [bDiag_conjTranspose, bDiag_mul]
          ext ⟨i, x⟩ ⟨j, y⟩; by_cases h : i = j
          · subst h; simp [bDiag, unitary_mul_ct, Matrix.one_apply]
          · simp [bDiag, h]⟩
    have hMM_psd := Matrix.posSemidef_conjTranspose_mul_self M
    have hcp_M : (Mᴴ * M).charpoly = ((W : Matrix _ _ ℂ) * G).charpoly := by
      let P1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := bDiag (fun i => mrpow (B i) (1 / 2))
      let P2 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
        bDiag (fun i => (U i : Matrix (Fin n) (Fin n) ℂ)ᴴ * A i *
          (U i : Matrix (Fin n) (Fin n) ℂ) * mrpow (B i) (1 / 2))
      have h1 : P1 * P2 = Mᴴ * M := by
        dsimp [P1, P2, M]; rw [bDiag_conjTranspose, bDiag_mul, bDiag_mul]
        congr 1; funext i
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (mrpow_posDef (hB i) _).1,
            (mrpow_posDef (hA i) _).1]
        have hAi : mrpow (A i) (1 / 2) * mrpow (A i) (1 / 2) = A i := by
          rw [← mrpow_add (hA i)]; norm_num; exact mrpow_one (hA i).posSemidef
        calc mrpow (B i) (1 / 2) * ((U i : Matrix _ _ ℂ)ᴴ * A i * (U i : Matrix _ _ ℂ) * mrpow (B i) (1 / 2))
            = mrpow (B i) (1 / 2) * ((U i : Matrix _ _ ℂ)ᴴ * (mrpow (A i) (1 / 2) * mrpow (A i) (1 / 2)) *
                (U i : Matrix _ _ ℂ) * mrpow (B i) (1 / 2)) := by rw [hAi]
          _ = _ := by simp [Matrix.mul_assoc]
      have h2 : P2 * P1 = (W : Matrix _ _ ℂ) * G := by
        dsimp [P1, P2, W, G, G_i]; rw [bDiag_mul, bDiag_mul]
        congr 1; funext i; rw [hU_eq i]
        have hBi : mrpow (B i) (1 / 2) * mrpow (B i) (1 / 2) = B i := by
          rw [← mrpow_add (hB i)]; norm_num; exact mrpow_one (hB i).posSemidef
        calc (U i : Matrix _ _ ℂ)ᴴ * A i * (U i : Matrix _ _ ℂ) * mrpow (B i) (1 / 2) * mrpow (B i) (1 / 2)
            = (U i : Matrix _ _ ℂ)ᴴ * A i * (U i : Matrix _ _ ℂ) *
                (mrpow (B i) (1 / 2) * mrpow (B i) (1 / 2)) := by simp [Matrix.mul_assoc]
          _ = _ := by rw [hBi]; simp [Matrix.mul_assoc]
      rw [← h1, ← h2, Matrix.charpoly_mul_comm]
    have hc50 : ∑ i : Fin k, sval M ⟨i.val, by omega⟩ ^ (2 * r) ≤
        ∑ i : Fin k, sval G ⟨i.val, by omega⟩ ^ r := by
      have hsq : ∀ i : Fin k, sval M ⟨i.val, by omega⟩ ^ (2 * r) =
          (sval M ⟨i.val, by omega⟩ ^ 2) ^ r := fun i => by
        rw [← Real.rpow_natCast (sval M _) 2, ← Real.rpow_mul (sval_nonneg _ _)]; norm_num
      simp_rw [hsq]
      refine weakLogMaj_rpow_imp_weakMaj
        (fun i : Fin k => sval M ⟨i.val, by omega⟩ ^ 2)
        (fun i : Fin k => sval G ⟨i.val, by omega⟩)
        (fun i => sq_nonneg _) (fun i => sval_nonneg _ _)
        (fun a b hab => pow_le_pow_left₀ (sval_nonneg _ _)
          (sval_antitone M (Fin.le_iff_val_le_val.mpr hab)) 2) (by linarith) fun j hj => ?_
      let Mmn := (Mᴴ * M).reindex emn.symm emn.symm
      let WGmn := ((W : Matrix _ _ ℂ) * G).reindex emn.symm emn.symm
      have hMmn_psd : Mmn.PosSemidef := hMM_psd.submatrix emn
      have hcp_mn : Mmn.charpoly = WGmn.charpoly := by
        rw [Matrix.charpoly_reindex, Matrix.charpoly_reindex, hcp_M]
      let μ : Fin (m * n) → ℂ := fun i => (hMmn_psd.isHermitian.eigenvalues₀ (i.cast (by simp)) : ℂ)
      have hμ_anti : Antitone (fun i => ‖μ i‖) := fun a b hab => by
        simp only [μ, Complex.norm_real, Real.norm_of_nonneg (eigenvalues₀_nonneg hMmn_psd _)]
        exact hMmn_psd.isHermitian.eigenvalues₀_antitone hab
      have hμ_roots : Multiset.map μ Finset.univ.val = WGmn.charpoly.roots := by
        rw [← hcp_mn, hMmn_psd.isHermitian.roots_charpoly_eq_eigenvalues]
        have h1 := congrArg (Multiset.map Complex.ofReal) (multiset_eigs_eq_eigs0 hMmn_psd.isHermitian)
        simp only [Multiset.map_map, Function.comp_def] at h1
        rw [show Multiset.map (RCLike.ofReal ∘ hMmn_psd.isHermitian.eigenvalues) Finset.univ.val =
              Multiset.map (fun x => (hMmn_psd.isHermitian.eigenvalues x : ℂ)) Finset.univ.val from rfl, h1]
        exact multiset_map_equiv (finCongr (by simp : m * n = Fintype.card (Fin (m * n))))
          (fun x => (hMmn_psd.isHermitian.eigenvalues₀ x : ℂ))
      have hw := weyl_prod (le_trans hj hk_mn) WGmn μ hμ_anti hμ_roots
      have hL : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval M ⟨i.val, by omega⟩ ^ 2 =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (m * n) => i.val < j), ‖μ i‖ := by
        refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by omega⟩)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun i _ => by
            simp only [μ, Complex.norm_real, Real.norm_of_nonneg (eigenvalues₀_nonneg hMmn_psd _)]
            rw [← sval_eq_eigs0_of_psd hMmn_psd]
            have hr0 := sval_reidx_equiv emn (Mᴴ * M) ⟨i.val, by have := hk_mn; simp; omega⟩
            rw [sval_sq M _, ← sval_eq_eigs0_of_psd hMM_psd]
            exact hr0)
      have hR : ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin (m * n))) => i.val < j),
            sval WGmn i =
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval G ⟨i.val, by omega⟩ := by
        symm; refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun i _ => by
            have himn : i.val < Fintype.card (Fin m × Fin n) := by simp; exact lt_of_lt_of_le i.isLt hk_mn
            have hr0 := sval_reidx_equiv emn ((W : Matrix _ _ ℂ) * G) ⟨i.val, himn⟩
            have hWG := congrFun (sval_conj_unitary G W 1) ⟨i.val, himn⟩
            exact (hr0.symm.trans (by simpa using hWG)).symm)
      rw [hL, ← hR]; exact hw
    have ha299 := A299_gen hm (fun i => mrpow (G_i i) r)
      (fun i => (mrpow_posDef (hG_pos i) r).posSemidef) hk
    have hGr : bDiag (fun i => mrpow (G_i i) r) = mrpow G r :=
      (bDiag_mrpow G_i (fun i => (hG_pos i).posSemidef) r).symm
    have hL299 : ∑ i : Fin k, sval G ⟨i.val, by omega⟩ ^ r =
        ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m × Fin n)) => j.val < k),
          sval (bDiag (fun i => mrpow (G_i i) r)) i := by
      refine Finset.sum_nbij (fun i : Fin k => ⟨i.val, by omega⟩)
        (fun i _ => by simp [i.isLt])
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                        exact ⟨⟨x.val, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by rw [hGr]; exact (sval_mrpow_of_psd hG_bd.posSemidef (by linarith) _).symm)
    exact le_trans hc50 (by rw [hL299]; exact ha299)
  -- Step 5: `C51_gen`
  have hstep5 : ∑ i : Fin k, sval (Q * P) ⟨i.val, by omega⟩ ^ (2 * r) ≤ SY := by
    have hPP : P * Pᴴ = padBlock0 hm SA := by
      ext ⟨a, x⟩ ⟨b, y⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [padBlock0]
      by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
      · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp only [if_true, and_self, SA, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq : mrpow (A i) (1 / 2) * (mrpow (A i) (1 / 2))ᴴ = A i := by
          rw [(mrpow_posDef (hA i) _).1, ← mrpow_add (hA i)]; norm_num; exact mrpow_one (hA i).posSemidef
        have hxy := congrFun (congrFun hsq x) y
        rw [Matrix.mul_apply] at hxy
        simp only [P, Matrix.conjTranspose_apply, if_true, Complex.star_def] at hxy ⊢
        exact hxy
      · simp only [if_neg h]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
        by_cases ha : a = ⟨0, hm⟩
        · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩
          rw [show Pᴴ (i, z) (b, y) = 0 by change star (P (b, y) (i, z)) = 0; simp [P, hb], mul_zero]
        · rw [show P (a, x) (i, z) = 0 by simp [P, ha], zero_mul]
    have hQQ : Qᴴ * Q = padBlock0 hm SB := by
      ext ⟨a, x⟩ ⟨b, y⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [padBlock0]
      by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
      · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp only [if_true, and_self, SB, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq : (mrpow (B i) (1 / 2))ᴴ * mrpow (B i) (1 / 2) = B i := by
          rw [(mrpow_posDef (hB i) _).1, ← mrpow_add (hB i)]; norm_num; exact mrpow_one (hB i).posSemidef
        have hxy := congrFun (congrFun hsq x) y
        rw [Matrix.mul_apply] at hxy
        simp only [Q, Matrix.conjTranspose_apply, if_true, Complex.star_def] at hxy ⊢
        exact hxy
      · simp only [if_neg h]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
        by_cases ha : a = ⟨0, hm⟩
        · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩
          rw [show Q (i, z) (b, y) = 0 by simp [Q, hb], mul_zero]
        · rw [show Qᴴ (a, x) (i, z) = 0 by change star (Q (i, z) (a, x)) = 0; simp [Q, ha], zero_mul]
    have hQP_sval : ∀ i : Fin k, sval (Q * P) ⟨i.val, by omega⟩ ^ 2 =
        sval (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := fun i => by
      let R1 := Pᴴ * padBlock0 hm (mrpow SB (1 / 2))
      let R2 := padBlock0 hm (mrpow SB (1 / 2)) * P
      have hpad_mul : ∀ U V : Matrix (Fin n) (Fin n) ℂ,
          padBlock0 hm U * padBlock0 hm V = padBlock0 hm (U * V) := fun U V => by
        ext ⟨a, x⟩ ⟨b, y⟩; simp [padBlock0, Matrix.mul_apply, Fintype.sum_prod_type]
        by_cases h : a = ⟨0, hm⟩ ∧ b = ⟨0, hm⟩
        · rcases h with ⟨ha, hb⟩; subst ha; subst hb; simp [Matrix.mul_apply]
        · simp [h]; by_cases ha : a = ⟨0, hm⟩
          · have hb : b ≠ ⟨0, hm⟩ := fun hb' => h ⟨ha, hb'⟩; simp [ha, hb]
          · simp [ha]
      have hR12 : R1 * R2 = (Q * P)ᴴ * (Q * P) := by
        dsimp [R1, R2]
        calc Pᴴ * padBlock0 hm (mrpow SB (1 / 2)) * (padBlock0 hm (mrpow SB (1 / 2)) * P)
            = Pᴴ * (padBlock0 hm (mrpow SB (1 / 2)) * padBlock0 hm (mrpow SB (1 / 2))) * P := by
                simp [Matrix.mul_assoc]
          _ = Pᴴ * padBlock0 hm SB * P := by
                rw [hpad_mul, ← mrpow_add hSB]; norm_num; rw [mrpow_one hSB.posSemidef]
          _ = (Q * P)ᴴ * (Q * P) := by rw [← hQQ, Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      have hR21 : R2 * R1 = padBlock0 hm (mrpow SB (1 / 2) * SA * mrpow SB (1 / 2)) := by
        dsimp [R1, R2]
        calc padBlock0 hm (mrpow SB (1 / 2)) * P * (Pᴴ * padBlock0 hm (mrpow SB (1 / 2)))
            = padBlock0 hm (mrpow SB (1 / 2)) * (P * Pᴴ) * padBlock0 hm (mrpow SB (1 / 2)) := by
                simp [Matrix.mul_assoc]
          _ = _ := by rw [hPP, hpad_mul, hpad_mul]
      have hS1_psd : (mrpow SB (1 / 2) * SA * mrpow SB (1 / 2)).PosSemidef :=
        (posDef_conj_posDef (mrpow_posDef hSB _) hSA).posSemidef
      have hS2_psd : (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)).PosSemidef :=
        (posDef_conj_posDef (mrpow_posDef hSA _) hSB).posSemidef
      have he1 := eigs0_mul_comm_pad R1 R2 (hR12.symm ▸ Matrix.posSemidef_conjTranspose_mul_self (Q * P))
        (hR21.symm ▸ padBlock0_posSemidef hm hS1_psd) ⟨i.val, by omega⟩
      have hswap : sval (mrpow SB (1 / 2) * SA * mrpow SB (1 / 2)) ⟨i.val, by rw [Fintype.card_fin]; omega⟩ =
          sval (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := by
        let T1 := mrpow SB (1 / 2) * mrpow SA (1 / 2)
        let T2 := mrpow SA (1 / 2) * mrpow SB (1 / 2)
        have hT12 : T1 * T2 = mrpow SB (1 / 2) * SA * mrpow SB (1 / 2) := by
          dsimp [T1, T2]
          calc mrpow SB (1 / 2) * mrpow SA (1 / 2) * (mrpow SA (1 / 2) * mrpow SB (1 / 2))
              = mrpow SB (1 / 2) * (mrpow SA (1 / 2) * mrpow SA (1 / 2)) * mrpow SB (1 / 2) := by
                  simp [Matrix.mul_assoc]
            _ = _ := by rw [← mrpow_add hSA]; norm_num; rw [mrpow_one hSA.posSemidef]
        have hT21 : T2 * T1 = mrpow SA (1 / 2) * SB * mrpow SA (1 / 2) := by
          dsimp [T1, T2]
          calc mrpow SA (1 / 2) * mrpow SB (1 / 2) * (mrpow SB (1 / 2) * mrpow SA (1 / 2))
              = mrpow SA (1 / 2) * (mrpow SB (1 / 2) * mrpow SB (1 / 2)) * mrpow SA (1 / 2) := by
                  simp [Matrix.mul_assoc]
            _ = _ := by rw [← mrpow_add hSB]; norm_num; rw [mrpow_one hSB.posSemidef]
        have he2 := eigs0_mul_comm_pad T1 T2 (hT12.symm ▸ hS1_psd) (hT21.symm ▸ hS2_psd) ⟨i.val, by rw [Fintype.card_fin]; omega⟩
        rw [sval_eq_eigs0_of_psd hS1_psd, sval_eq_eigs0_of_psd hS2_psd]
        split_ifs at he2 with hh
        · exact (eigs0_eq_of_eq hT12.symm hS1_psd (hT12.symm ▸ hS1_psd) _).trans
            (he2.trans (eigs0_eq_of_eq hT21 (hT21.symm ▸ hS2_psd) hS2_psd _))
        · exfalso; apply hh; exact lt_of_lt_of_le i.isLt (by rw [Fintype.card_fin]; exact hk)
      have hsq_eq : sval (Q * P) ⟨i.val, by omega⟩ ^ 2 =
          (Matrix.posSemidef_conjTranspose_mul_self (Q * P)).isHermitian.eigenvalues₀ ⟨i.val, by omega⟩ :=
        sval_sq _ _
      rw [hsq_eq, ← hswap]
      have h2 := padBlock0_sval hm hS1_psd ⟨i.val, by omega⟩
      rw [dif_pos (by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hk)] at h2
      rw [← h2, sval_eq_eigs0_of_psd (padBlock0_posSemidef hm hS1_psd)]
      split_ifs at he1 with hh
      · exact (eigs0_eq_of_eq hR12.symm (Matrix.posSemidef_conjTranspose_mul_self (Q * P)) (hR12.symm ▸ Matrix.posSemidef_conjTranspose_mul_self (Q * P)) _).trans
          (he1.trans (eigs0_eq_of_eq hR21 (hR21.symm ▸ padBlock0_posSemidef hm hS1_psd) (padBlock0_posSemidef hm hS1_psd) _))
      · exfalso; apply hh; exact lt_of_lt_of_le i.isLt hk_card
    have hL51 : ∑ i : Fin k, sval (Q * P) ⟨i.val, by omega⟩ ^ (2 * r) =
        ∑ i : Fin k, sval (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) ⟨i.val, by rw [Fintype.card_fin]; omega⟩ ^ r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hQP_sval i, ← Real.rpow_natCast (sval (Q * P) _) 2, ← Real.rpow_mul (sval_nonneg _ _)]
      push_cast; rfl
    rw [hL51]
    have hSY_eq : SY = ∑ i : Fin k, sval Y ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := by
      symm; refine Finset.sum_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
        (fun i _ => by simp [i.isLt]) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hSY_eq]
    refine weakLogMaj_imp_weakMaj
      (fun i : Fin k => sval (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) ⟨i.val, by rw [Fintype.card_fin]; omega⟩ ^ r)
      (fun i : Fin k => sval Y ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
      (fun i => Real.rpow_nonneg (sval_nonneg _ _) r) (fun i => sval_nonneg _ _)
      (fun a b hab => Real.rpow_le_rpow (sval_nonneg _ _)
        (sval_antitone _ (Fin.le_iff_val_le_val.mpr hab)) (by linarith)) fun j hj => ?_
    have halt := alt_prod (le_trans hj hk) (mrpow_posDef hSA (1 / 2)) hSB (by linarith [mul_comm p r] : 1 ≤ r * p)
    have hpow := Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ => sval_nonneg _ _) halt (by positivity : 0 ≤ 1 / p)
    rw [← Real.finsetProd_rpow _ _ (fun i _ => sval_nonneg _ _) (1 / p),
        ← Real.finsetProd_rpow _ _ (fun i _ => sval_nonneg _ _) (1 / p)] at hpow
    have hM1_psd := (posDef_conj_posDef (mrpow_posDef hSA (1 / 2)) hSB).posSemidef
    have hM2_psd := (posDef_conj_posDef (mrpow_posDef hSA (r * p / 2)) (mrpow_posDef hSB (r * p))).posSemidef
    have hL_p : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j),
          sval (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) ⟨i.val, by rw [Fintype.card_fin]; omega⟩ ^ r =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < j),
          sval (mrpow (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) (r * p)) i ^ (1 / p) := by
      refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
        (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                        exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
        (fun i _ => by
          rw [sval_mrpow_of_psd hM1_psd (by linarith), ← Real.rpow_mul (sval_nonneg _ _),
              show r * p * (1 / p) = r by field_simp [hp.ne']])
    have hR_p : ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < j),
          sval (mrpow (mrpow SA (1 / 2)) (r * p) * mrpow SB (r * p) * mrpow (mrpow SA (1 / 2)) (r * p)) i ^ (1 / p) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval Y ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := by
      symm; refine Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
        (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                        exact ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
        (fun i _ => by
          have he : mrpow (mrpow SA (1 / 2)) (r * p) = mrpow SA (r * p / 2) := by
            rw [mrpow_mul hSA]; congr 1; ring
          rw [he]; exact sval_mrpow_of_psd hM2_psd (by positivity) _)
    rw [hL_p, ← hR_p]; exact hpow
  -- Step 6: Bootstrap `SX ≤ √SX * √SY ⇒ SX ≤ SY`
  have hboot : SX ≤ Real.sqrt SX * Real.sqrt SY :=
    le_trans hstep1 (le_trans hstep2 (le_trans hstep3
      (mul_le_mul (Real.sqrt_le_sqrt hstep4) (Real.sqrt_le_sqrt hstep5)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  have hsq : SX ^ 2 ≤ SX * SY := by
    have := pow_le_pow_left₀ hSX_nn hboot 2
    rwa [mul_pow, Real.sq_sqrt hSX_nn, Real.sq_sqrt hSY_nn] at this
  by_cases h0 : SX = 0
  · linarith
  · have hpos : 0 < SX := lt_of_le_of_ne hSX_nn (Ne.symm h0)
    nlinarith

private lemma A340_gen {m n : ℕ} (hm : 1 ≤ m) (A B : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) (k : ℕ) (hk : k ≤ n) :
    let X := ∑ i : Fin m, gmR (A i) (B i)
    let SA := ∑ i : Fin m, A i
    let SB := ∑ i : Fin m, B i
    let Y := mrpow (mrpow SA (1 / 2) * SB * mrpow SA (1 / 2)) (1 / 2)
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval X i ≤
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval Y i := by
  intro X SA SB Y
  have hSA : SA.PosDef := posDef_finset_sum_fin hm A hA
  have hSB : SB.PosDef := posDef_finset_sum_fin hm B hB
  have hX : X.PosDef := posDef_finset_sum_fin hm (fun i => gmR (A i) (B i)) (fun i => gmR_posDef (hA i) (hB i))
  have hG : (gmR SA SB).PosDef := gmR_posDef hSA hSB
  have h1 := kyFan_sum_mono_psd hX.posSemidef hG.posSemidef
    (ando_concavity_sum hm A B hA hB) (k := k) (by rw [Fintype.card_fin]; exact hk)
  refine le_trans h1 ?_
  have hconv : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval M i =
      ∑ i : Fin k, sval M ⟨i.val, by rw [Fintype.card_fin]; omega⟩ := fun M => by
    symm; refine Finset.sum_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
      (fun i _ => by simp [i.isLt]) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hconv, hconv]
  refine weakLogMaj_imp_weakMaj
    (fun i : Fin k => sval (gmR SA SB) ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
    (fun i : Fin k => sval Y ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
    (fun i => sval_nonneg _ _) (fun i => sval_nonneg _ _)
    (fun a b hab => sval_antitone _ (Fin.le_iff_val_le_val.mpr hab)) fun j hj => ?_
  have hp := gmR_le_half_prod (le_trans hj hk) hSA hSB
  have hcp : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), sval M ⟨i.val, by rw [Fintype.card_fin]; omega⟩ =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < j), sval M i :=
    fun M => Finset.prod_nbij (fun i : Fin k => ⟨i.val, by rw [Fintype.card_fin]; omega⟩)
      (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                      exact ⟨⟨x.val, lt_of_lt_of_le hx hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hcp, hcp]; exact hp

end Sec7_MainTheorems

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023_c2.main := by
  refine ⟨lemma_2_3, ?_, ?_⟩
  · intro m n hm A B hA hB p r hp hr hpr
    have hX_eq : ∑ i : Fin m, CFC.rpow (OMA.S_arxiv_2210_14023_c2.geometricMean (A i ^ 2) (B i ^ 2)) r =
        ∑ i : Fin m, mrpow (gmR (A i ^ 2) (B i ^ 2)) r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hAi2 : (A i ^ 2).PosDef := by rw [← mrpow_two (hA i).posSemidef]; exact mrpow_posDef (hA i) 2
      have hBi2 : (B i ^ 2).PosDef := by rw [← mrpow_two (hB i).posSemidef]; exact mrpow_posDef (hB i) 2
      rw [← gmR_eq_stmt hAi2 hBi2]; rfl
    have hSA : (∑ i : Fin m, A i).PosDef := posDef_finset_sum_fin hm A hA
    have hY_eq : CFC.rpow (CFC.rpow (∑ i : Fin m, A i) (r * p / 2) *
          CFC.rpow (∑ i : Fin m, B i) (r * p) * CFC.rpow (∑ i : Fin m, A i) (r * p / 2)) (1 / p) =
        mrpow (mrpow (∑ i : Fin m, A i) (r * p / 2) *
          mrpow (∑ i : Fin m, B i) (r * p) * mrpow (∑ i : Fin m, A i) (r * p / 2)) (1 / p) := rfl
    have hmaj : ∀ k : ℕ, k ≤ n →
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          OMA.S_arxiv_2210_14023_c2.singularValues
            (∑ i : Fin m, CFC.rpow (OMA.S_arxiv_2210_14023_c2.geometricMean (A i ^ 2) (B i ^ 2)) r) i ≤
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          OMA.S_arxiv_2210_14023_c2.singularValues
            (CFC.rpow (CFC.rpow (∑ i : Fin m, A i) (r * p / 2) *
              CFC.rpow (∑ i : Fin m, B i) (r * p) * CFC.rpow (∑ i : Fin m, A i) (r * p / 2)) (1 / p)) i := by
      intro k hk
      rw [hX_eq, hY_eq]
      have hconv : ∀ M : Matrix (Fin n) (Fin n) ℂ,
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
            OMA.S_arxiv_2210_14023_c2.singularValues M i =
          ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval M i :=
        fun M => Finset.sum_nbij (fun i : Fin n => i.cast (Fintype.card_fin n).symm)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨x.cast (Fintype.card_fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hconv, hconv]
      exact ASAS1_gen hm A B hA hB hp hr hpr k hk
    exact ⟨fun k => hmaj k.val (Nat.lt_succ_iff.mp k.isLt),
           fun ν hν => kyFan_dominance ν hν _ _ hmaj⟩
  · intro m n hm A B hA hB
    have hX_eq : ∑ i : Fin m, OMA.S_arxiv_2210_14023_c2.geometricMean (A i) (B i) =
        ∑ i : Fin m, gmR (A i) (B i) :=
      Finset.sum_congr rfl fun i _ => (gmR_eq_stmt (hA i) (hB i)).symm
    have hSA : (∑ i : Fin m, A i).PosDef := posDef_finset_sum_fin hm A hA
    have hSB : (∑ i : Fin m, B i).PosDef := posDef_finset_sum_fin hm B hB
    have hY_eq : CFC.sqrt (CFC.sqrt (∑ i : Fin m, A i) * (∑ i : Fin m, B i) * CFC.sqrt (∑ i : Fin m, A i)) =
        mrpow (mrpow (∑ i : Fin m, A i) (1 / 2) * (∑ i : Fin m, B i) * mrpow (∑ i : Fin m, A i) (1 / 2)) (1 / 2) := by
      rw [← mrpow_half_eq_sqrt hSA.posSemidef,
          ← mrpow_half_eq_sqrt (posDef_conj_posDef (mrpow_posDef hSA _) hSB).posSemidef]
    have hmaj : ∀ k : ℕ, k ≤ n →
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          OMA.S_arxiv_2210_14023_c2.singularValues
            (∑ i : Fin m, OMA.S_arxiv_2210_14023_c2.geometricMean (A i) (B i)) i ≤
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
          OMA.S_arxiv_2210_14023_c2.singularValues
            (CFC.sqrt (CFC.sqrt (∑ i : Fin m, A i) * (∑ i : Fin m, B i) * CFC.sqrt (∑ i : Fin m, A i))) i := by
      intro k hk
      rw [hX_eq, hY_eq]
      have hconv : ∀ M : Matrix (Fin n) (Fin n) ℂ,
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
            OMA.S_arxiv_2210_14023_c2.singularValues M i =
          ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val < k), sval M i :=
        fun M => Finset.sum_nbij (fun i : Fin n => i.cast (Fintype.card_fin n).symm)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x hx => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                          exact ⟨x.cast (Fintype.card_fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hconv, hconv]
      exact A340_gen hm A B hA hB k hk
    exact ⟨fun k => hmaj k.val (Nat.lt_succ_iff.mp k.isLt),
           fun ν hν => kyFan_dominance ν hν _ _ hmaj⟩
