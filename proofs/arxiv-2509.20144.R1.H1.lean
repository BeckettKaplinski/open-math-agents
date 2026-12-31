import OMAReductions.R_arxiv_2509_20144_R1

/-! Finiteness and nonemptiness of the monic irreducible p-adic factors of a monic irreducible polynomial over the rationals, obtained from unique factorization in the polynomial ring over the p-adic numbers. -/

-- Step arxiv-2509.20144.R1.H1: hypothesis H1 of reduction arxiv-2509.20144.R1
-- Credit: @Qwert-ly

open Polynomial OMA.S_arxiv_2509_20144

theorem OMA.solution : OMA.R_arxiv_2509_20144_R1.H1 := by
  classical
  intro p _ g hg hi
  let gp : Polynomial ℚ_[p] := g.map (algebraMap ℚ ℚ_[p])
  have hgp_monic : gp.Monic := hg.map (algebraMap ℚ ℚ_[p])
  have hgp_ne_zero : gp ≠ 0 := hgp_monic.ne_zero
  have hdeg : 0 < g.natDegree := by
    by_contra h
    have h0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos h
    have hcoeff : g.coeff 0 = 1 := by
      have hlc : g.leadingCoeff = 1 := hg
      simpa [Polynomial.leadingCoeff, h0] using hlc
    have hg1 : g = 1 := by
      rw [eq_C_of_natDegree_eq_zero h0, hcoeff, map_one]
    exact hi.not_isUnit (by rw [hg1]; exact isUnit_one)
  have hgp_deg : gp.natDegree = g.natDegree := hg.natDegree_map (algebraMap ℚ ℚ_[p])
  have hgp_not_unit : ¬ IsUnit gp := by
    rw [hgp_monic.isUnit_iff]
    intro h1
    have hzero : gp.natDegree = 0 := by rw [h1]; simp
    rw [hgp_deg] at hzero
    omega
  have hnonempty : Nonempty (LocalFactor p g) := by
    obtain ⟨q, hq_irr, hq_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hgp_not_unit hgp_ne_zero
    have hq_ne_zero : q ≠ 0 := hq_irr.ne_zero
    have hlc_ne_zero : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne_zero
    refine ⟨⟨q * C q.leadingCoeff⁻¹, ?_, ?_, ?_⟩⟩
    · exact monic_mul_leadingCoeff_inv hq_ne_zero
    · exact irreducible_mul_leadingCoeff_inv.mpr hq_irr
    · obtain ⟨r, hr⟩ := hq_dvd
      refine ⟨C q.leadingCoeff * r, ?_⟩
      change gp = (q * C q.leadingCoeff⁻¹) * (C q.leadingCoeff * r)
      calc
        gp = q * r := hr
        _ = q * 1 * r := by ring
        _ = q * (C q.leadingCoeff⁻¹ * C q.leadingCoeff) * r := by
          rw [← map_mul, inv_mul_cancel₀ hlc_ne_zero, map_one]
        _ = (q * C q.leadingCoeff⁻¹) * (C q.leadingCoeff * r) := by ring
  have hfinite : Finite (LocalFactor p g) := by
    let s := (UniqueFactorizationMonoid.normalizedFactors gp).toFinset
    have hmem : ∀ f : LocalFactor p g, f.val ∈ s := by
      intro f
      rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hgp_ne_zero]
      exact ⟨f.property.2.1, f.property.1, f.property.2.2⟩
    have hinj : Function.Injective (fun f : LocalFactor p g => (⟨f.val, hmem f⟩ : s)) := by
      intro a b h
      exact Subtype.ext (congrArg (fun x : s => x.val) h)
    exact Finite.of_injective (fun f : LocalFactor p g => (⟨f.val, hmem f⟩ : s)) hinj
  exact ⟨hfinite, hnonempty⟩
