import OMAReductions.R_arxiv_2604_04505_R1_H3_R1

/-!
# Step proof for `arxiv-2604.04505.R1.H3.R1.H2`

Rank additivity on an idempotent summand of an intertwining linear map,
proved by rank-nullity for the restriction of the map to the image of the
first idempotent.
-/

-- Step arxiv-2604.04505.R1.H3.R1.H2: hypothesis H2 of reduction arxiv-2604.04505.R1.H3.R1
-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_arxiv_2604_04505_R1_H3_R1.H2 := by
  intro K _ m n T S f hT _ hf
  let U : Submodule K (Fin m → K) := (⊤ : Submodule K (Fin m → K)).map T
  let g : U →ₗ[K] (Fin n → K) := f.comp U.subtype
  have hrange : LinearMap.range g = (LinearMap.range f).map S := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have hzU : z.1 ∈ (⊤ : Submodule K (Fin m → K)).map T := by
        simpa [U] using z.2
      rw [Submodule.mem_map] at hzU
      obtain ⟨x, -, hx⟩ := hzU
      refine ⟨f x, ⟨x, rfl⟩, ?_⟩
      change S (f x) = g z
      rw [show g z = f z.1 from rfl, ← hx]
      exact (hf x).symm
    · rintro ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_range] at hv
      obtain ⟨x, rfl⟩ := hv
      refine ⟨⟨T x, ?_⟩, ?_⟩
      · rw [Submodule.mem_map]
        exact ⟨x, trivial, rfl⟩
      · change f (T x) = S (f x)
        exact hf x
  have hmapker : (LinearMap.ker g).map U.subtype = (LinearMap.ker f).map T := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hz
      have hfz : f z.1 = 0 := by
        simpa [g] using hz
      have hzU : z.1 ∈ (⊤ : Submodule K (Fin m → K)).map T := by
        simpa [U] using z.2
      rw [Submodule.mem_map] at hzU
      obtain ⟨x, -, hx⟩ := hzU
      have hTT : T (T x) = T x := by
        have h := congrArg (fun L : Module.End K (Fin m → K) => L x) hT
        simpa [Module.End.mul_apply] using h
      have hTz : T z.1 = z.1 := by
        rw [← hx]
        exact hTT
      rw [Submodule.mem_map]
      refine ⟨z.1, ?_, hTz⟩
      rw [LinearMap.mem_ker]
      exact hfz
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
      have hxU : T x ∈ (⊤ : Submodule K (Fin m → K)).map T := by
        rw [Submodule.mem_map]
        exact ⟨x, trivial, rfl⟩
      refine ⟨⟨T x, hxU⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change f (T x) = 0
      rw [hf x, hx, map_zero]
  have hker : Module.finrank K (LinearMap.ker g) =
      Module.finrank K ((LinearMap.ker f).map T) := by
    calc
      Module.finrank K (LinearMap.ker g)
          = Module.finrank K ((LinearMap.ker g).map U.subtype) :=
              (Submodule.finrank_map_subtype_eq U (LinearMap.ker g)).symm
      _ = Module.finrank K ((LinearMap.ker f).map T) := by rw [hmapker]
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  rw [← hrange, ← hker]
  exact hrank.symm.trans (Nat.add_comm _ _)
