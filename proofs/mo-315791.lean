import OMAStatements.S_mo_315791

-- Idea: if X vanishes at p but not at q, look at the point t X(q) for large t: seen from the image of a
-- zero vector over q it is |(t-1) X(q)| away, seen from p at least |t X(q)|, but both differ by a bounded amount.

open OMA.S_mo_315791

section
variable {B : Type*} [MetricSpace B] {E : B → Type*} [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
  (G : SasakiData E)

lemma U (a b : Σ p, E p) (c) : G.distSq a b ≤ G.length c ^ 2 + ‖G.transport c a.2 - b.2‖ ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact add_nonneg (sq_nonneg _) (sq_nonneg _)⟩ ⟨c, rfl⟩

lemma L (p) (b : Σ p, E p) : ‖b.2‖ ^ 2 ≤ G.distSq ⟨p, 0⟩ b :=
  have := G.path_nonempty p b.1
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨c, rfl⟩; simp [SasakiData.cost, sq_nonneg])
end

theorem OMA.solution : type_of% @OMA.S_mo_315791.main := by
  intro I _ M _ _ V _ _ G d s e u X g z
  have a i p (h : X i p = 0) q : X i q = 0 := by
    obtain ⟨i, rfl⟩ := s.surjective i
    have ⟨a, j⟩ := (g i).ge ⟨p, rfl⟩
    have ⟨b, k⟩ := (g i).ge ⟨q, rfl⟩
    have ⟨D, _, l⟩ := d i
    by_contra n
    have n := norm_pos_iff.2 n
    obtain ⟨t, m⟩ : ∃ t, t * ‖X (s i) q‖ ^ 2 = (D + 1) ^ 2 + ‖X (s i) q‖ ^ 2 := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have ⟨y, o⟩ := (e i).surjective ⟨q, t • X _ q⟩
    have ⟨_, ⟨c, r⟩, v⟩ := (isGLB_lt_iff ((G i).length_glb a y.1)).1 ((l _ _).trans_lt (lt_add_one D))
    have w := dist_nonneg.trans (((G i).length_glb a y.1).1 ⟨c, r⟩)
    have f := U (G i) ⟨a, 0⟩ y c
    have x := U (G _) ⟨q, X _ q⟩ ⟨q, t • X _ q⟩ ((G _).constant q)
    have A := u i ⟨a, 0⟩ y
    have B := u i ⟨b, 0⟩ y
    simp only [zeroSection, h] at j k
    simp only [j, k, o] at A B
    rw [(G _).length_constant, (G _).transport_constant, norm_sub_rev, show t • X (s i) q - X _ q = (t - 1) • X _ q by module, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at x
    have C := L (G _) p ⟨q, t • X _ q⟩
    simp [norm_smul, mul_pow] at C f r
    nlinarith [L (G i) b y]
  have b i p (h : X i p = 0) (q) : q = p :=
    have ⟨r, l, k⟩ := z i p h
    (IsClopen.eq_univ ⟨isClosed_singleton, Metric.isOpen_singleton_iff.2 ⟨r, l, fun q l => k q l (a i p h q)⟩⟩ ⟨p, rfl⟩).ge ⟨⟩
  have f : Function.Injective fun p : {p : (Σ i, M i) // X p.1 p.2 = 0} => p.1.1 := by
    rintro ⟨⟨i, p⟩, h⟩ ⟨⟨_, q⟩, _⟩ ⟨⟩
    cases b i p h q
    rfl
  exact ⟨fun i ⟨x, y, h⟩ p k => h (by rw [b i p k x, b i p k y]), .of_injective _ f, by simpa using Nat.card_le_card_of_injective _ f⟩
