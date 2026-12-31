import OMAStatements.S_mo_208732_c2

open OMA.S_mo_208732_c2 Polynomial
open scoped BigOperators

private theorem matchFactor {m : ℕ} {e f : Fin m → ℕ} {w v : Fin m → ℝ}
    {s t : Finset (Fin m)} {i : Fin m} (hi : i ∈ s)
    (he : 2 ≤ e i) (hw : 0 < w i) (hf : ∀ j, 2 ≤ f j)
    (hv : ∀ j, 0 < v j) (hb : ∀ j ∈ t, f j ≤ e i)
    (hp : (∏ k ∈ s, (X ^ e k - C (w k ^ e k))) =
          ∏ k ∈ t, (X ^ f k - C (v k ^ f k))) :
    ∃ j ∈ t, e i = f j ∧ w i = v j := by
  letI : NeZero (e i) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (e i)
  let z : ℂ := (w i : ℂ) * ζ
  let φ : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom z
  have hz : z ^ e i = ((w i : ℂ) ^ e i) := by
    simp [z, mul_pow, hζ.pow_eq_one]
  have hl : φ (∏ k ∈ s, (X ^ e k - C (w k ^ e k))) = 0 := by
    rw [map_prod]
    apply Finset.prod_eq_zero hi
    simp [φ, hz, eval₂_pow]
  rw [hp, map_prod] at hl
  obtain ⟨j, hj, hjz⟩ := Finset.prod_eq_zero_iff.mp hl
  have hjpow : z ^ f j = (v j : ℂ) ^ f j := by
    simpa [φ, sub_eq_zero, eval₂_pow] using hjz
  have hnorm (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) (n : ℕ) (hn : 0 < n)
      (h : a ^ n = b ^ n) : a = b :=
    (pow_left_inj₀ ha hb' hn.ne').mp h
  have hζnorm : ‖ζ‖ = 1 := by
    apply hnorm _ _ (norm_nonneg _) zero_le_one (e i) (by omega)
    simpa only [norm_pow, norm_one, one_pow] using congrArg norm hζ.pow_eq_one
  have hwv : w i = v j := by
    apply hnorm _ _ hw.le (hv j).le (f j) (by have := hf j; omega)
    simpa [z, norm_pow, norm_mul, hζnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw, abs_of_pos (hv j)] using congrArg norm hjpow
  have hpow : ζ ^ f j = 1 := by
    have hne : (w i : ℂ) ^ f j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw.ne')
    apply mul_left_cancel₀ hne
    simpa [z, mul_pow, ← hwv] using hjpow
  have hd : e i ∣ f j := hζ.dvd_of_pow_eq_one _ hpow
  have hle := Nat.le_of_dvd (by have := hf j; omega) hd
  exact ⟨j, hj, le_antisymm hle (hb j hj), hwv⟩

private theorem uniqueFactors {m : ℕ} {e f : Fin m → ℕ} {w v : Fin m → ℝ}
    (he : ∀ i, 2 ≤ e i) (hf : ∀ i, 2 ≤ f i)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (s t : Finset (Fin m))
    (hp : (∏ k ∈ s, (X ^ e k - C (w k ^ e k))) =
          ∏ k ∈ t, (X ^ f k - C (v k ^ f k))) :
    s.val.map e = t.val.map f := by
  classical
  let u := s.image e ∪ t.image f
  by_cases hu : u.Nonempty
  · let n := u.max' hu
    have hmem : n ∈ u := Finset.max'_mem _ _
    have hs k (hk : k ∈ s) : e k ≤ n :=
      Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem e hk))
    have ht k (hk : k ∈ t) : f k ≤ n :=
      Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f hk))
    have hm : ∃ i ∈ s, ∃ j ∈ t, e i = f j ∧ w i = v j := by
      rcases Finset.mem_union.mp hmem with h | h
      · obtain ⟨i, hi, hin⟩ := Finset.mem_image.mp h
        exact ⟨i, hi, matchFactor hi (he i) (hw i) hf hv (by simpa [hin] using ht) hp⟩
      · obtain ⟨j, hj, hjn⟩ := Finset.mem_image.mp h
        obtain ⟨i, hi, hji, hvw⟩ :=
          matchFactor hj (hf j) (hv j) he hw (by simpa [hjn] using hs) hp.symm
        exact ⟨i, hi, j, hj, hji.symm, hvw.symm⟩
    obtain ⟨i, hi, j, hj, hij, hwv⟩ := hm
    have hne : (X ^ e i - C (w i ^ e i) : ℝ[X]) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : ℝ[X] => p.coeff (e i)) h
      simpa [coeff_sub, coeff_X_pow, ← map_pow, coeff_C, show e i ≠ 0 by have := he i; omega] using hc
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj,
      ← hij, ← hwv] at hp
    have hrec := uniqueFactors he hf hw hv (s.erase i) (t.erase j) (mul_left_cancel₀ hne hp)
    have hleft : (s.erase i).val.cons i = s.val := by
      exact Multiset.cons_erase hi
    have hright : (t.erase j).val.cons j = t.val := by
      exact Multiset.cons_erase hj
    rw [← hleft, ← hright, Multiset.map_cons, Multiset.map_cons, hrec, hij]
  · have hs : s = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨i, hi⟩
      exact hu ⟨e i, Finset.mem_union_left _ (Finset.mem_image_of_mem e hi)⟩
    have ht : t = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨j, hj⟩
      exact hu ⟨f j, Finset.mem_union_right _ (Finset.mem_image_of_mem f hj)⟩
    simp [hs, ht]
termination_by s.card + t.card
decreasing_by
  have h₁ := Finset.card_erase_lt_of_mem hi
  have h₂ := Finset.card_erase_lt_of_mem hj
  omega

theorem OMA.solution : type_of% @OMA.S_mo_208732_c2.main := by
  classical
  let good (m : ℕ) (p : ℝ[X]) (e : Fin m → ℕ) :=
    Monotone e ∧ (∀ i, 2 ≤ e i) ∧
      ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ factorProduct m e w = p
  let extract (m : ℕ) (p : ℝ[X]) : Fin m → ℕ :=
    if h : ∃ e, good m p e then h.choose else fun _ => 0
  refine ⟨extract, ?_⟩
  intro m e w he hw hmono
  have h : ∃ f, good m (factorProduct m e w) f := ⟨e, hmono, he, w, hw, rfl⟩
  change (if h' : ∃ f, good m (factorProduct m e w) f then h'.choose else fun _ => 0) = e
  rw [dif_pos h]
  obtain ⟨hmf, hf, v, hv, hp⟩ := h.choose_spec
  have hmul := uniqueFactors hf he hv hw Finset.univ Finset.univ hp
  have hperm : (List.ofFn h.choose).Perm (List.ofFn e) := by
    apply Multiset.coe_eq_coe.mp
    simpa [List.ofFn_eq_map, Finset.val_univ_fin] using hmul
  have hsorted {f : Fin m → ℕ} (hm : Monotone f) :
      (List.ofFn f).Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr fun i j hij => hm hij.le
  have hl := hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (hsorted hmf) (hsorted hmono)
  funext i
  simpa using congrArg (fun l : List ℕ => l[i.val]?) hl
