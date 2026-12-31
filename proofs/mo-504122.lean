import OMAStatements.S_mo_504122

-- Problem: mo-504122
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_504122

namespace RouteProof

variable {G : Type} [Group G] {D : Bundle G} {p q : Pt D}

theorem shift_unit (p : Pt D) : shift p 1 = p := by
  simp [shift, D.unit]

theorem shift_mul (p : Pt D) (g h : G) : shift (shift p g) h = shift p (g * h) := by
  simp [shift, D.mul]

theorem move (r : Route D p q) (g : G) : Route D (shift p g) (shift q g) := by
  induction r with
  | stay => exact .stay _
  | along s t x y h => exact .along s t _ _ (D.translate s x t y h g)
  | glue θ s x =>
    simpa only [shift, D.equiv] using Route.glue (D := D) θ s (D.right x g)
  | rev _ ih => exact ih.rev
  | join _ _ ih ik => exact ih.join ik

theorem invariant (f : Pt D → Prop)
    (ha : ∀ n (s t : Δ n) x y, D.arc s x t y → (f ⟨n,s,x⟩ ↔ f ⟨n,t,y⟩))
    (hg : ∀ m n (θ : Sim m n) s x, f ⟨n,stdSimplex.map θ s,x⟩ ↔ f ⟨m,s,D.pull θ x⟩)
    (r : Route D p q) : f p ↔ f q := by
  induction r with
  | stay => exact Iff.rfl
  | along s t x y h => exact ha _ s t x y h
  | glue θ s x => exact hg _ _ θ s x
  | rev _ ih => exact ih.symm
  | join _ _ ih ik => exact ih.trans ik

theorem same_class (p : Pt D) {a b : Pt D} (r : Route D a b) :
    Route D p a ↔ Route D p b :=
  ⟨fun h => h.join r, fun h => h.join r.rev⟩

theorem subgroup (p : Pt D) : ∃ S : Subgroup G, (S : Set G) = hol p := by
  refine ⟨{ carrier := hol p, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, rfl⟩
  · intro g h hg hh
    change Route D p (shift p (g * h))
    rw [← shift_mul]
    exact Route.join hh (move hg h)
  · change Route D p (shift p 1)
    rw [shift_unit]
    exact .stay _
  · intro g hg
    change Route D p (shift p g⁻¹)
    simpa only [shift_mul, mul_inv_cancel, shift_unit] using (move hg g⁻¹).rev

theorem transport (r : Route D p q) : hol p = hol q := by
  ext h
  change Route D p (shift p h) ↔ Route D q (shift q h)
  exact ⟨fun s => r.rev.join (s.join (move r h)), fun s => r.join (s.join (move r h).rev)⟩

theorem conjugate (p : Pt D) (g h : G) :
    h ∈ hol (shift p g) ↔ g * h * g⁻¹ ∈ hol p := by
  change Route D (shift p g) (shift (shift p g) h) ↔ Route D p (shift p (g * h * g⁻¹))
  rw [shift_mul]
  constructor
  · intro r
    simpa only [shift_mul, mul_inv_cancel, shift_unit] using move r g⁻¹
  · intro r
    simpa only [shift_mul, inv_mul_cancel_right] using move r g

variable {Γ : Type} [Group Γ] (ρ : Γ →* G)

theorem in_range {a : G} (h : a ∈ hol (tip ρ)) : a ∈ ρ.range := by
  let f : Pt (bar ρ) → Prop := fun p => p.x.2 ∈ ρ.range
  have hi : f (tip ρ) ↔ f (shift (tip ρ) a) := by
    apply invariant f _ _ h
    · intro n s t x y he
      change x = y at he
      rw [he]
    · intro m n θ s x
      exact (ρ.range.mul_mem_cancel_left (ρ.range.inv_mem
        (MonoidHom.mem_range.mpr ⟨x.1.val (θ 0), rfl⟩))).symm
  have ha : 1 * a ∈ ρ.range := hi.mp ρ.range.one_mem
  rwa [one_mul] at ha

-- At a vertex, the normalized restriction has just one entry, necessarily one.
theorem vertex (w : Word Γ 1) (a : G) (i : Ind 1) :
    Route (bar ρ)
      ⟨1, stdSimplex.map (OrderHom.const (Ind 0) i) (tip ρ).t, (w,a)⟩
      (shift (tip ρ) ((ρ (w.val i))⁻¹ * a)) := by
  let θ : Sim 0 1 := OrderHom.const (Ind 0) i
  have hw : restrictWord θ w = (tip ρ).x.1 := by
    apply Subtype.ext
    funext j
    rw [Fin.eq_zero j]
    exact (restrictWord θ w).property
  have r := Route.glue (D := bar ρ) θ (tip ρ).t (w,a)
  change Route (bar ρ) _ ⟨0, (tip ρ).t, (restrictWord θ w, (ρ (w.val i))⁻¹ * a)⟩ at r
  rw [hw] at r
  simpa only [shift, tip, bar, one_mul] using r

theorem edge (γ : Γ) : ρ γ ∈ hol (tip ρ) := by
  let w : Word Γ 1 := ⟨fun i => if i = 0 then 1 else γ, by simp⟩
  have r := vertex ρ w (ρ γ) 1
  have s := vertex ρ w (ρ γ) 0
  have h1 : w.val 1 = γ := rfl
  rw [h1, inv_mul_cancel, shift_unit] at r
  rw [w.property, map_one, inv_one, one_mul] at s
  exact r.rev.join ((Route.along (D := bar ρ) _ _ (w,ρ γ) (w,ρ γ) rfl).join s)

end RouteProof

open RouteProof

theorem OMA.solution : type_of% @OMA.S_mo_504122.main := by
  intro G instG
  constructor
  · intro D p
    refine ⟨subgroup p, fun _ r => transport r, conjugate p, ?_⟩
    intro h
    constructor
    · intro r f ha hg
      exact invariant f ha hg r
    · intro hf
      exact (hf (Route D p)
        (fun _ s t x y hxy => same_class p (.along s t x y hxy))
        (fun _ _ θ s x => same_class p (.glue θ s x))).mp (.stay p)
  · intro Γ instΓ ρ
    ext a
    change a ∈ hol (tip ρ) ↔ a ∈ ρ.range
    refine ⟨in_range ρ, ?_⟩
    rintro ⟨γ, rfl⟩
    exact edge ρ γ
