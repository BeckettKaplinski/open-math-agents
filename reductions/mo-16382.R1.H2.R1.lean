import OMAReductions.R_mo_16382_R1

-- Reduction mo-16382.R1.H2.R1 of step mo-16382.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_16382_R1_H2_R1
open OMA.S_mo_16382

/-- The exact root-string cutoff in a single presentation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsGCM A →
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (e : Fin n → L),
      (∃ (H : Submodule ℂ L) (α : Fin n → Module.Dual ℂ H) (c : Fin n → H) (f : Fin n → L),
        (Module.Finite ℂ H ∧ Module.finrank ℂ H + (A.map (Int.cast : ℤ → ℂ)).rank = 2 * n) ∧
        LinearIndependent ℂ α ∧ LinearIndependent ℂ c ∧ (∀ i j, α j (c i) = A i j) ∧
        (∀ h h' : H, ⁅(h : L), (h' : L)⁆ = 0) ∧
        (∀ i j, ⁅e i, f j⁆ = if i = j then (c i : L) else 0) ∧
        (∀ (h : H) i, ⁅(h : L), e i⁆ = α i h • e i) ∧
        (∀ (h : H) i, ⁅(h : L), f i⁆ = -(α i h • f i)) ∧
        LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤ ∧
        ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥) →
      ∀ i j, i ≠ j → ∀ k : ℕ, ((fun x : L => ⁅e i, x⁆)^[k] (e j) = 0 ↔ -A i j < (k : ℤ))

/-- Align the positive simple generator lines, allowing arbitrary rescalings.
No identification of negative generators or coroots is required. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ),
    IsGCM A → IsGCM B →
    ∀ (L M : Type) [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
      (e : Fin n → L) (d : Fin m → M),
      (∃ (H : Submodule ℂ L) (α : Fin n → Module.Dual ℂ H) (c : Fin n → H) (f : Fin n → L),
        (Module.Finite ℂ H ∧ Module.finrank ℂ H + (A.map (Int.cast : ℤ → ℂ)).rank = 2 * n) ∧
        LinearIndependent ℂ α ∧ LinearIndependent ℂ c ∧ (∀ i j, α j (c i) = A i j) ∧
        (∀ h h' : H, ⁅(h : L), (h' : L)⁆ = 0) ∧
        (∀ i j, ⁅e i, f j⁆ = if i = j then (c i : L) else 0) ∧
        (∀ (h : H) i, ⁅(h : L), e i⁆ = α i h • e i) ∧
        (∀ (h : H) i, ⁅(h : L), f i⁆ = -(α i h • f i)) ∧
        LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤ ∧
        ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥) →
      (∃ (H : Submodule ℂ M) (α : Fin m → Module.Dual ℂ H) (c : Fin m → H) (f : Fin m → M),
        (Module.Finite ℂ H ∧ Module.finrank ℂ H + (B.map (Int.cast : ℤ → ℂ)).rank = 2 * m) ∧
        LinearIndependent ℂ α ∧ LinearIndependent ℂ c ∧ (∀ i j, α j (c i) = B i j) ∧
        (∀ h h' : H, ⁅(h : M), (h' : M)⁆ = 0) ∧
        (∀ i j, ⁅d i, f j⁆ = if i = j then (c i : M) else 0) ∧
        (∀ (h : H) i, ⁅(h : M), d i⁆ = α i h • d i) ∧
        (∀ (h : H) i, ⁅(h : M), f i⁆ = -(α i h • f i)) ∧
        LieSubalgebra.lieSpan ℂ M ((H : Set M) ∪ Set.range d ∪ Set.range f) = ⊤ ∧
        ∀ I : LieIdeal ℂ M, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥) →
      (L ≃ₗ⁅ℂ⁆ M) → ∃ (φ : M ≃ₗ⁅ℂ⁆ L) (r : Fin m → Fin n) (u : Fin m → ℂ),
        (∀ i, u i ≠ 0) ∧ ∀ i, φ (d i) = u i • e (r i)

theorem main : H1 → H2 → OMA.R_mo_16382_R1.H2 := by
  intro strings align n m A B ha hb L M _ _ _ _ hl hm iso
  obtain ⟨H, α, c, e, f, he⟩ := hl
  obtain ⟨J, β, b, d, g, hd⟩ := hm
  obtain ⟨φ, r, u, hu, matchE⟩ := align n m A B ha hb L M e d
    ⟨H, α, c, f, he⟩ ⟨J, β, b, g, hd⟩ iso
  have inj : Function.Injective φ := φ.injective
  have first := strings n A ha L e ⟨H, α, c, f, he⟩
  have second := strings m B hb M d ⟨J, β, b, g, hd⟩
  obtain ⟨_, _, indep, _, _, rel, _⟩ := hd
  refine ⟨r, r, ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    rw [ha.1, hb.1]
  have distinct : r i ≠ r j := by
    intro eq
    have cross : u j • d i = u i • d j := by
      apply inj
      rw [map_smul, map_smul, matchE, matchE, eq, smul_comm]
    have z := congrArg (fun v : M => ⁅v, g j⁆) cross
    rw [smul_lie, smul_lie, rel, rel, if_neg h, if_pos rfl, smul_zero] at z
    have bz : (b j : M) = 0 := (smul_eq_zero.mp z.symm).resolve_left (hu i)
    exact indep.ne_zero j (Subtype.ext bz)
  have transport (k : ℕ) :
      φ ((fun x : M => ⁅d i, x⁆)^[k] (d j)) =
        (u i ^ k * u j) • (fun x : L => ⁅e (r i), x⁆)^[k] (e (r j)) := by
    induction k with
    | zero => simpa using matchE j
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change φ ⁅d i, _⁆ = _ • ⁅e (r i), _⁆
      rw [φ.map_lie, matchE, ih, smul_lie, lie_smul, smul_smul, pow_succ', mul_assoc]
  have cut (k : ℕ) : -B i j < (k : ℤ) ↔ -A (r i) (r j) < (k : ℤ) := by
    rw [← second i j h k, ← first _ _ distinct k]
    have unit : u i ^ k * u j ≠ 0 := mul_ne_zero (pow_ne_zero _ (hu i)) (hu j)
    constructor
    · intro z
      have t := transport k
      rw [z, map_zero] at t
      exact (smul_eq_zero.mp t.symm).resolve_left unit
    · intro z
      apply inj
      rw [transport, z, smul_zero, map_zero]
  have ba := hb.2.1 i j h
  have aa := ha.2.1 _ _ distinct
  have u₁ := cut (-B i j).toNat
  have u₂ := cut (-A (r i) (r j)).toNat
  omega

end OMA.R_mo_16382_R1_H2_R1
