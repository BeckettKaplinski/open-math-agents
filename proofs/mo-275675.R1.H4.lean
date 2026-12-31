import OMAReductions.R_mo_275675_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Lower bound: every realized order type has a generic realization, and the lowest vertex of each
cell of the line arrangement shows that at least about n^4 cells exist for one more point.
Upper bound: a Warren type count. Each component gives a nearest point to a generic centre on the
part where all determinants are bounded away from zero. This point is a nondegenerate zero of a
quadratic system of size at most 4n (Sard), and an elementary Bezout bound counts such zeros.
-/


namespace OMA.P_mo_275675_R1_H4

section AB
open MvPolynomial Filter Topology
section Bezout
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- exponents of total degree at most `N` -/
noncomputable def expo (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι →₀ ℕ) :=
  (Finset.range (N + 1)).biUnion (fun k => (Finset.univ : Finset ι).finsuppAntidiag k)

lemma mem_expo {N : ℕ} {a : ι →₀ ℕ} : a ∈ expo ι N ↔ ∑ i, a i ≤ N := by
  simp only [expo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨k, hk, h, -⟩
    have h' : ∑ i, a i = k := h
    omega
  · intro h
    exact ⟨_, Nat.lt_succ_of_le h, rfl, Finset.subset_univ _⟩

lemma expo_card (N : ℕ) : (expo ι (3 * N)).card ≤ 3 ^ Fintype.card ι * (expo ι N).card := by
  have h : (expo ι (3 * N)).card ≤ ((Finset.univ : Finset (ι → Fin 3)) ×ˢ expo ι N).card := by
    apply Finset.card_le_card_of_injOn
      (fun a => (fun i => ⟨a i % 3, Nat.mod_lt _ (by norm_num)⟩,
        a.mapRange (fun x => x / 3) (by norm_num)))
    · intro a ha
      have ha' := mem_expo.mp (Finset.mem_coe.mp ha)
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and]
      rw [mem_expo]
      simp only [Finsupp.mapRange_apply]
      have : 3 * ∑ i, a i / 3 ≤ ∑ i, a i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => Nat.mul_div_le _ _)
      omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      ext i
      have h1 := congrFun hab.1 i
      have h2 := DFunLike.congr_fun hab.2 i
      simp only [Fin.mk.injEq] at h1
      simp only [Finsupp.mapRange_apply] at h2
      omega
  simpa [Finset.card_product] using h

lemma interp (Z : Finset (ι → ℝ)) (z : ι → ℝ) :
    ∃ g : MvPolynomial ι ℝ, eval z g = 1 ∧ ∀ w ∈ Z, w ≠ z → eval w g = 0 := by
  classical
  have h : ∀ w : ι → ℝ, ∃ g : MvPolynomial ι ℝ, eval z g = 1 ∧ (w ≠ z → eval w g = 0) := by
    intro w
    by_cases hw : w = z
    · exact ⟨1, by simp, fun h => absurd hw h⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      refine ⟨C ((z i - w i)⁻¹) * (X i - C (w i)), ?_, fun _ => by simp⟩
      have : z i - w i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      simp [this]
  choose g h1 h2 using h
  refine ⟨∏ w ∈ Z, g w, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one (fun w _ => h1 w)
  · intro w hw hne
    rw [map_prod]
    exact Finset.prod_eq_zero hw (h2 w hne)

lemma bez_core (F : ι → MvPolynomial ι ℝ) (Z : Finset (ι → ℝ))
    (hz : ∀ z ∈ Z, ∀ i, eval z (F i) = 0)
    (hJ : ∀ z ∈ Z, ∃ J : (ι → ℝ) →L[ℝ] (ι → ℝ),
      HasFDerivAt (fun x i => eval x (F i)) J z ∧ Function.Surjective J)
    (g : (ι → ℝ) → MvPolynomial ι ℝ) (hg1 : ∀ z, eval z (g z) = 1)
    (hg0 : ∀ z, ∀ w ∈ Z, w ≠ z → eval w (g z) = 0) (E : Finset (ι →₀ ℕ))
    (c : (ι → ℝ) × (ι →₀ ℕ) → ℝ)
    (h : ∑ p ∈ Z ×ˢ E, c p • (g p.1 * ∏ i, F i ^ p.2 i) = 0) :
    ∀ a : ℕ, ∀ p ∈ Z ×ˢ E, ∑ i, p.2 i = a → c p = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  rintro ⟨w, β⟩ hp hβ
  obtain ⟨hw, hβE⟩ := Finset.mem_product.mp hp
  simp only at hw hβE hβ
  obtain ⟨J, hJd, hJs⟩ := hJ w hw
  have key : ∀ y : ι → ℝ, ∑ p ∈ Z ×ˢ E, c p * (eval w (g p.1) *
      (∏ i, y i ^ p.2 i) * 0 ^ (∑ i, p.2 i - a)) = 0 := by
    intro y
    obtain ⟨v, rfl⟩ := hJs y
    have hline : HasDerivAt (fun t : ℝ => (fun i => eval (w + t • v) (F i))) (J v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
      have h2 : HasFDerivAt (fun x i => eval x (F i)) J (w + (0 : ℝ) • v) := by simpa using hJd
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hF : ∀ i, Tendsto (fun t : ℝ => t⁻¹ * eval (w + t • v) (F i)) (𝓝[≠] 0) (𝓝 (J v i)) := by
      intro i
      have h3 := (hasDerivAt_pi.mp hline i).tendsto_slope_zero
      simpa [hz w hw i] using h3
    have hgc : ∀ q : MvPolynomial ι ℝ,
        Tendsto (fun t : ℝ => eval (w + t • v) q) (𝓝[≠] 0) (𝓝 (eval w q)) := by
      intro q
      have : Continuous (fun t : ℝ => eval (w + t • v) q) :=
        (MvPolynomial.continuous_eval q).comp (by fun_prop)
      have h4 := this.tendsto 0
      simp only [zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => ∑ p ∈ Z ×ˢ E, c p * (eval (w + t • v) (g p.1) *
        (∏ i, (t⁻¹ * eval (w + t • v) (F i)) ^ p.2 i) * t ^ (∑ i, p.2 i - a))) (𝓝[≠] 0)
        (𝓝 (∑ p ∈ Z ×ˢ E, c p * (eval w (g p.1) *
          (∏ i, (J v i) ^ p.2 i) * 0 ^ (∑ i, p.2 i - a)))) := by
      apply tendsto_finsetSum
      intro p _
      exact (((hgc _).mul (tendsto_finsetProd _ (fun i _ => (hF i).pow _))).mul
        (hid.pow _)).const_mul _
    refine tendsto_nhds_unique hlim ?_
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have h5 := congrArg (eval (w + t • v)) h
    simp only [map_sum, smul_eval, map_mul, map_prod, map_pow, map_zero] at h5
    have h6 : (t ^ a)⁻¹ * ∑ p ∈ Z ×ˢ E, c p * (eval (w + t • v) (g p.1) *
        ∏ i, eval (w + t • v) (F i) ^ p.2 i) = 0 := by rw [h5, mul_zero]
    rw [← h6, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hpm
    by_cases hlt : ∑ i, p.2 i < a
    · rw [IH _ hlt p hpm rfl]
      simp
    · have h7 : t ^ (∑ i, p.2 i) = t ^ a * t ^ (∑ i, p.2 i - a) := by
        rw [← pow_add]; congr 1; omega
      have h8 : ∏ i, (t⁻¹ * eval (w + t • v) (F i)) ^ p.2 i =
          (t ^ (∑ i, p.2 i))⁻¹ * ∏ i, eval (w + t • v) (F i) ^ p.2 i := by
        simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, inv_pow]
      rw [h8, h7]
      have := pow_ne_zero a ht'
      have := pow_ne_zero (∑ i, p.2 i - a) ht'
      field_simp
  have hQ : (∑ p ∈ Z ×ˢ E, monomial p.2 (c p * eval w (g p.1) * 0 ^ (∑ i, p.2 i - a)) :
      MvPolynomial ι ℝ) = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_sum, map_zero]
    refine Eq.trans ?_ (key y)
    apply Finset.sum_congr rfl
    intro p _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    ring
  have hcoef := congrArg (coeff β) hQ
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single (w, β)] at hcoef
  · simpa [hβ, hg1] using hcoef
  · rintro ⟨z, α⟩ hzα hne
    obtain ⟨-, -⟩ := Finset.mem_product.mp hzα
    rw [coeff_monomial]
    split_ifs with hα
    · simp only at hα
      subst hα
      have : w ≠ z := fun h => hne (by rw [h])
      simp [hg0 z w hw this]
    · rfl
  · intro hn
    exact absurd hp hn

lemma mem_span_expo (D : ℕ) (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ D) :
    p ∈ Submodule.span ℝ
      (((expo ι D).image (fun s => (monomial s (1 : ℝ) : MvPolynomial ι ℝ)) :
        Finset (MvPolynomial ι ℝ)) : Set (MvPolynomial ι ℝ)) := by
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro s hs
  have : (monomial s (coeff s p) : MvPolynomial ι ℝ) = coeff s p • monomial s (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨s, ?_, rfl⟩
  rw [mem_expo]
  have h := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hp

theorem bezout (F : ι → MvPolynomial ι ℝ) (hF : ∀ i, (F i).totalDegree ≤ 2)
    (Z : Finset (ι → ℝ)) (hz : ∀ z ∈ Z, ∀ i, eval z (F i) = 0)
    (hJ : ∀ z ∈ Z, ∃ J : (ι → ℝ) →L[ℝ] (ι → ℝ),
      HasFDerivAt (fun x i => eval x (F i)) J z ∧ Function.Surjective J) :
    Z.card ≤ 3 ^ Fintype.card ι := by
  classical
  choose g hg1 hg0 using interp Z
  let N := Z.sup (fun z => (g z).totalDegree)
  let v : (ι → ℝ) × (ι →₀ ℕ) → MvPolynomial ι ℝ := fun p => g p.1 * ∏ i, F i ^ p.2 i
  have hli : LinearIndepOn ℝ v (↑(Z ×ˢ expo ι N) : Set _) := by
    rw [linearIndepOn_finset_iff]
    intro c hc p hp
    exact bez_core F Z hz hJ g hg1 hg0 (expo ι N) c hc _ p hp rfl
  let W := (expo ι (3 * N)).image (fun s => (monomial s (1 : ℝ) : MvPolynomial ι ℝ))
  have hle := linearIndependent_le_span_aux' (ι := (↑(Z ×ˢ expo ι N) : Set ((ι → ℝ) × (ι →₀ ℕ))))
    (fun x => v x.1) hli
    (W : Set (MvPolynomial ι ℝ)) (by
      rintro _ ⟨⟨⟨z, α⟩, hp⟩, rfl⟩
      obtain ⟨hzZ, hα⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      apply mem_span_expo
      have h1 : (g z).totalDegree ≤ N := Finset.le_sup (f := fun z => (g z).totalDegree) hzZ
      have h2 : (∏ i, F i ^ α i).totalDegree ≤ ∑ i, 2 * α i := by
        refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (totalDegree_pow _ _).trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (hF i)
      have h3 := mem_expo.mp hα
      simp only at h3
      rw [← Finset.mul_sum] at h2
      refine (totalDegree_mul _ _).trans ?_
      simp only
      omega)
  have h1 : Z.card * (expo ι N).card ≤ (expo ι (3 * N)).card := by
    rw [← Finset.card_product]
    have e1 : Fintype.card ((↑(Z ×ˢ expo ι N) : Set ((ι → ℝ) × (ι →₀ ℕ)))) = (Z ×ˢ expo ι N).card :=
      (Set.toFinset_card _).symm.trans (by rw [Finset.toFinset_coe])
    have e2 : Fintype.card (W : Set (MvPolynomial ι ℝ)) = W.card :=
      (Set.toFinset_card _).symm.trans (by rw [Finset.toFinset_coe])
    rw [← e1]
    refine hle.trans ?_
    rw [e2]
    exact Finset.card_image_le
  have h2 := h1.trans (expo_card N)
  have h3 : 0 < (expo ι N).card := Finset.card_pos.mpr ⟨0, by rw [mem_expo]; simp⟩
  exact Nat.le_of_mul_le_mul_right h2 h3
end Bezout

section Crit
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma hasFDerivAt_eval (p : MvPolynomial κ ℝ) (x : κ → ℝ) :
    HasFDerivAt (fun y : κ → ℝ => eval y p)
      (∑ i, eval x (pderiv i p) • (ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p n hp =>
    have h := hp.mul (hasFDerivAt_apply (𝕜 := ℝ) n x)
    simp only [map_mul, eval_X]
    refine h.congr_fderiv ?_
    ext v
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb
        simp [Pi.single_apply, hb.symm, hb]
      · simp
    · apply Finset.sum_congr rfl
      intro i _
      ring

lemma hasDerivAt_line (p : MvPolynomial κ ℝ) (x v : κ → ℝ) :
    HasDerivAt (fun t : ℝ => eval (x + t • v) p) (∑ i, eval x (pderiv i p) * v i) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt (fun y : κ → ℝ => eval y p)
      (∑ i, eval x (pderiv i p) • (ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ))
      (x + (0 : ℝ) • v) := by simpa using hasFDerivAt_eval p x
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  exact h3.congr_deriv (by simp)

lemma pos_deriv {φ : ℝ → ℝ} {d : ℝ} (h : HasDerivAt φ d 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 < φ t := by
  have h1 := h.tendsto_slope_zero_right
  filter_upwards [h1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  simp only [zero_add, smul_eq_mul] at ht
  have := (mul_pos_iff_of_pos_left (inv_pos.mpr ht0')).mp ht
  linarith

lemma kkt {J : Type} [DecidableEq J] (g : J → MvPolynomial κ ℝ)
    (hg : ∀ j, (g j).IsHomogeneous 2) (A S : Finset J) (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (x a : κ → ℝ) (hA : ∀ j ∈ A, j ∉ S → ε j < eval x (g j))
    (hS : ∀ j ∈ S, eval x (g j) = ε j)
    (hmin : ∀ᶠ y in 𝓝 x, (∀ j ∈ A, ε j ≤ eval y (g j)) →
      ∑ i, (x i - a i) ^ 2 ≤ ∑ i, (y i - a i) ^ 2) :
    ∃ μ : S → ℝ, ∀ i, x i - ∑ j : S, μ j * eval x (pderiv i (g j)) = a i := by
  let b : Option S → (κ → ℝ) := fun o => o.elim (a - x) (fun j i => eval x (pderiv i (g j)))
  let L : (Option S → ℝ) →ₗ[ℝ] (κ → ℝ) := Fintype.linearCombination ℝ b
  have hL : ∀ w i, L w i = w none * (a i - x i) +
      ∑ j : S, w (some j) * eval x (pderiv i (g j)) := by
    intro w i
    simp [L, b, Fintype.linearCombination_apply, Fintype.sum_option, Finset.sum_apply]
  by_cases h0 : (0 : κ → ℝ) ∈ L '' stdSimplex ℝ (Option S)
  · obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := h0
    have hwi : ∀ i, w none * (a i - x i) + ∑ j : S, w (some j) * eval x (pderiv i (g j)) = 0 := by
      intro i
      rw [← hL, hw]; rfl
    have hne : w none ≠ 0 := by
      intro hn
      have h1 : ∑ i, x i * (∑ j : S, w (some j) * eval x (pderiv i (g j))) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have := hwi i
        rw [hn, zero_mul, zero_add] at this
        rw [this, mul_zero]
      have h2 : ∀ j : S, ∑ i, x i * eval x (pderiv i (g j)) = 2 * ε j := by
        intro j
        have := congrArg (eval x) (hg j).sum_X_mul_pderiv
        simp only [map_sum, map_mul, eval_X, map_nsmul, hS j j.2] at this
        simpa using this
      have h3 : ∑ j : S, w (some j) * (2 * ε j) = 0 := by
        rw [← h1]
        simp_rw [← h2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h4 : ∀ j : S, w (some j) = 0 := by
        intro j
        have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (hw0 (some j)) (by have := hε j; positivity))).mp h3 j (Finset.mem_univ _)
        have := hε j
        rcases mul_eq_zero.mp h5 with h | h
        · exact h
        · linarith
      rw [Fintype.sum_option, hn] at hw1
      simp [h4] at hw1
    refine ⟨fun j => w (some j) / w none, fun i => ?_⟩
    have h1 : ∑ j : S, w (some j) / w none * eval x (pderiv i (g j)) =
        (∑ j : S, w (some j) * eval x (pderiv i (g j))) / w none := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have := hwi i
    field_simp
    linarith
  · exfalso
    have hcomp : IsCompact (L '' stdSimplex ℝ (Option S)) :=
      (isCompact_stdSimplex ℝ _).image L.continuous_of_finiteDimensional
    have hconv : Convex ℝ (L '' stdSimplex ℝ (Option S)) :=
      (convex_stdSimplex ℝ _).linear_image L
    obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed h0
    rw [map_zero] at hf0
    let v : κ → ℝ := fun i => f (fun j => if i = j then 1 else 0)
    have hfv : ∀ y : κ → ℝ, f y = ∑ i, y i * v i := by
      intro y
      have := LinearMap.pi_apply_eq_sum_univ (f : (κ → ℝ) →ₗ[ℝ] ℝ) y
      simpa [v] using this
    have hb : ∀ o, 0 < ∑ i, b o i * v i := by
      intro o
      rw [← hfv]
      refine hf0.trans (hfu _ ⟨Pi.single o 1, single_mem_stdSimplex ℝ o, ?_⟩)
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ∈ A, ε j ≤ eval (x + t • v) (g j) := by
      rw [Filter.eventually_all_finset]
      intro j hj
      by_cases hjS : j ∈ S
      · have := pos_deriv (hasDerivAt_line (g j) x v) (hb (some ⟨j, hjS⟩))
        filter_upwards [this] with t ht
        simp only [zero_smul, add_zero, hS j hjS] at ht
        exact ht.le
      · have h1 : Tendsto (fun t : ℝ => eval (x + t • v) (g j)) (𝓝[>] 0) (𝓝 (eval x (g j))) :=
          ((MvPolynomial.continuous_eval (g j)).tendsto x).comp hcont
        filter_upwards [h1.eventually (lt_mem_nhds (hA j hj hjS))] with t ht using ht.le
    have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i, ((x + t • v) i - a i) ^ 2 < ∑ i, (x i - a i) ^ 2 := by
      have hd : HasDerivAt (fun t : ℝ => ∑ i, -((x i + t * v i - a i) ^ 2))
          (∑ i, 2 * ((a i - x i) * v i)) 0 := by
        apply HasDerivAt.fun_sum
        intro i _
        have h1 : HasDerivAt (fun t : ℝ => x i + t * v i - a i) (v i) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)).sub_const (a i)
        have h2 := (h1.pow 2).neg
        refine h2.congr_deriv ?_
        simp
        ring
      have h3 : 0 < ∑ i, 2 * ((a i - x i) * v i) := by
        rw [← Finset.mul_sum]
        have := hb none
        simp only [b, Option.elim, Pi.sub_apply] at this
        linarith
      filter_upwards [pos_deriv hd h3] with t ht
      simp only [Finset.sum_neg_distrib, zero_mul, add_zero] at ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    obtain ⟨t, h1, h2, h3⟩ := (hall.and (hq.and (hcont.eventually hmin))).exists
    exact absurd (h3 h1) (not_le.mpr h2)

end Crit

section Warren
open MeasureTheory
variable {κ : Type} [Fintype κ] [DecidableEq κ]

noncomputable def sg {T : Type} (f : T → MvPolynomial κ ℝ) : T × Bool → MvPolynomial κ ℝ :=
  fun j => if j.2 then f j.1 else - f j.1

lemma sg_hom {T : Type} (f : T → MvPolynomial κ ℝ) (hf : ∀ t, (f t).IsHomogeneous 2)
    (j : T × Bool) : (sg f j).IsHomogeneous 2 := by
  unfold sg
  split_ifs
  · exact hf _
  · exact (hf _).neg

lemma comp_min {T : Type} [Fintype T] [DecidableEq T] (f : T → MvPolynomial κ ℝ)
    (hf : ∀ t, (f t).IsHomogeneous 2) (x0 : κ → ℝ) (hx0 : ∀ t, eval x0 (f t) ≠ 0)
    (a : κ → ℝ) (ε : T × Bool → ℝ) (hε : ∀ j, 0 < ε j)
    (hle : ∀ j, ε j ≤ |eval x0 (f j.1)|) :
    ∃ x ∈ connectedComponentIn {x : κ → ℝ | ∀ t, eval x (f t) ≠ 0} x0,
      ∃ S : Finset (T × Bool), ∃ μ : T × Bool → ℝ, (∀ j ∈ S, eval x (sg f j) = ε j) ∧
        ∀ i, x i - ∑ j : S, μ j * eval x (pderiv i (sg f j)) = a i := by
  classical
  let U : Set (κ → ℝ) := {x | ∀ t, eval x (f t) ≠ 0}
  let K := connectedComponentIn U x0
  have hx0U : x0 ∈ U := hx0
  have hUo : IsOpen U := by
    have : U = ⋂ t, {x | eval x (f t) ≠ 0} := by ext x; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hKo : IsOpen K := hUo.connectedComponentIn
  let A : Finset (T × Bool) := Finset.univ.image (fun t => (t, decide (0 < eval x0 (f t))))
  let Cs : Set (κ → ℝ) := {x | ∀ j ∈ A, ε j ≤ eval x (sg f j)}
  have hCc : IsClosed Cs := by
    have : Cs = ⋂ j ∈ A, {x | ε j ≤ eval x (sg f j)} := by ext x; simp [Cs]
    rw [this]
    exact isClosed_biInter fun j _ => isClosed_le continuous_const (MvPolynomial.continuous_eval _)
  have hCU : Cs ⊆ U := by
    intro x hx t
    have h1 := hx (t, decide (0 < eval x0 (f t))) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have h2 := hε (t, decide (0 < eval x0 (f t)))
    have h3 := h2.trans_le h1
    unfold sg at h3
    split_ifs at h3
    · exact h3.ne'
    · rw [map_neg] at h3
      intro h
      simp only at h3
      rw [h] at h3
      simp at h3
  have hx0C : x0 ∈ Cs := by
    intro j hj
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
    refine (hle _).trans (le_of_eq ?_)
    unfold sg
    by_cases h : 0 < eval x0 (f t)
    · simp [h, abs_of_pos h]
    · simp [h, abs_of_nonpos (not_lt.mp h)]
  have hKC : IsClosed (K ∩ Cs) := by
    apply isClosed_of_closure_subset
    intro y hy
    have hyC : y ∈ Cs := by
      have := closure_mono Set.inter_subset_right hy
      rwa [hCc.closure_eq] at this
    have hyK : y ∈ closure K := closure_mono Set.inter_subset_left hy
    refine ⟨?_, hyC⟩
    have hp : IsPreconnected (insert y K) :=
      isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset hyK subset_closure)
    exact hp.subset_connectedComponentIn
      (Set.mem_insert_of_mem _ (mem_connectedComponentIn hx0U))
      (Set.insert_subset (hCU hyC) (connectedComponentIn_subset _ _)) (Set.mem_insert _ _)
  let q : (κ → ℝ) → ℝ := fun y => ∑ i, (y i - a i) ^ 2
  have hq : Continuous q := by fun_prop
  have hM : IsCompact ((K ∩ Cs) ∩ {y | q y ≤ q x0}) := by
    apply Metric.isCompact_of_isClosed_isBounded
      (hKC.inter (isClosed_le hq continuous_const))
    apply (Metric.isBounded_closedBall (x := a) (r := Real.sqrt (q x0))).subset
    rintro y ⟨-, hy⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i
    rw [Real.dist_eq]
    apply Real.abs_le_sqrt
    have h1 : (y i - a i) ^ 2 ≤ q y :=
      Finset.single_le_sum (f := fun i => (y i - a i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact h1.trans hy
  obtain ⟨x, ⟨⟨hxK, hxC⟩, hxq⟩, hxmin⟩ := hM.exists_isMinOn
    ⟨x0, ⟨mem_connectedComponentIn hx0U, hx0C⟩, le_refl (q x0)⟩ hq.continuousOn
  let S := A.filter (fun j => eval x (sg f j) = ε j)
  obtain ⟨μ, hμ⟩ := kkt (sg f) (sg_hom f hf) A S ε hε x a
    (fun j hj hjS => lt_of_le_of_ne (hxC j hj)
      (fun h => hjS (Finset.mem_filter.mpr ⟨hj, h.symm⟩)))
    (fun j hj => (Finset.mem_filter.mp hj).2) (by
      filter_upwards [hKo.mem_nhds hxK] with y hy hyC
      by_cases h : q y ≤ q x0
      · exact hxmin ⟨⟨hy, hyC⟩, h⟩
      · exact le_trans hxq (not_le.mp h).le)
  refine ⟨x, hxK, S, fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0,
    fun j hj => (Finset.mem_filter.mp hj).2, fun i => ?_⟩
  rw [← hμ i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [j.2, dif_pos]

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def sys (g : J → MvPolynomial κ ℝ) (S : Finset J) :
    κ ⊕ S → MvPolynomial (κ ⊕ S) ℝ :=
  Sum.elim (fun i => X (Sum.inl i) - ∑ j : S, X (Sum.inr j) * rename Sum.inl (pderiv i (g j)))
    (fun j => rename Sum.inl (g j))

omit [Fintype κ] [Fintype J] in
lemma sys_inl (g : J → MvPolynomial κ ℝ) (S : Finset J) (y : κ ⊕ S → ℝ) (i : κ) :
    eval y (sys g S (Sum.inl i)) =
      y (Sum.inl i) - ∑ j : S, y (Sum.inr j) * eval (y ∘ Sum.inl) (pderiv i (g j)) := by
  simp [sys, eval_rename]

omit [Fintype κ] [Fintype J] in
lemma sys_inr (g : J → MvPolynomial κ ℝ) (S : Finset J) (y : κ ⊕ S → ℝ) (j : S) :
    eval y (sys g S (Sum.inr j)) = eval (y ∘ Sum.inl) (g j) := by
  simp [sys, eval_rename]

omit [Fintype κ] [Fintype J] in
lemma sys_deg (g : J → MvPolynomial κ ℝ) (hg : ∀ j, (g j).IsHomogeneous 2) (S : Finset J)
    (i : κ ⊕ S) : (sys g S i).totalDegree ≤ 2 := by
  rcases i with i | j
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; norm_num
    · refine totalDegree_finsetSum_le fun j _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (rename Sum.inl (pderiv i (g j)) : MvPolynomial (κ ⊕ S) ℝ).totalDegree ≤ 1 :=
        (totalDegree_rename_le _ _).trans ((hg j).pderiv (i := i)).totalDegree_le
      rw [totalDegree_X]
      omega
  · exact (totalDegree_rename_le _ _).trans (hg j).totalDegree_le

noncomputable def polD {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → MvPolynomial ι ℝ)
    (y : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => ∑ k, eval y (pderiv k (F i)) •
    (ContinuousLinearMap.proj k : (ι → ℝ) →L[ℝ] ℝ))

lemma hasFDerivAt_pol {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → MvPolynomial ι ℝ)
    (y : ι → ℝ) : HasFDerivAt (fun x i => eval x (F i)) (polD F y) y :=
  hasFDerivAt_pi.mpr fun i => hasFDerivAt_eval (F i) y

lemma exists_generic (g : J → MvPolynomial κ ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (a : κ → ℝ) (ε : J → ℝ), (∀ j, 0 < ε j ∧ ε j < δ) ∧
      ∀ (S : Finset J) (y : κ ⊕ S → ℝ), (∀ i, eval y (sys g S (Sum.inl i)) = a i) →
        (∀ j : S, eval y (sys g S (Sum.inr j)) = ε j) → (polD (sys g S) y).det ≠ 0 := by
  classical
  let m : (S : Finset J) → κ ⊕ S → κ ⊕ J := fun S => Sum.map id Subtype.val
  have hm : ∀ S, Function.Injective (m S) := fun S =>
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  let N : (S : Finset J) → Set (κ ⊕ S → ℝ) := fun S =>
    toMeasurable volume ((fun x i => eval x (sys g S i)) '' {y | (polD (sys g S) y).det = 0})
  have hN : ∀ S, volume (N S) = 0 := by
    intro S
    simp only [N, measure_toMeasurable]
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => (hasFDerivAt_pol (sys g S) x).hasFDerivWithinAt) (fun x hx => hx)
  have hae : ∀ᵐ v : κ ⊕ J → ℝ, ∀ S, LinearMap.funLeft ℝ ℝ (m S) v ∈ (N S)ᶜ := by
    rw [ae_all_iff]
    intro S
    rw [ae_comp_linearMap_mem_iff (LinearMap.funLeft ℝ ℝ (m S)) volume volume
      (LinearMap.funLeft_surjective_of_injective _ _ _ (hm S))
      (measurableSet_toMeasurable _ _).compl]
    exact compl_mem_ae_iff.mpr (hN S)
  have hd := Measure.dense_of_ae hae
  have hO : IsOpen {v : κ ⊕ J → ℝ | ∀ j, v (Sum.inr j) ∈ Set.Ioo 0 δ} := by
    have : {v : κ ⊕ J → ℝ | ∀ j, v (Sum.inr j) ∈ Set.Ioo 0 δ} =
        ⋂ j, (fun v : κ ⊕ J → ℝ => v (Sum.inr j)) ⁻¹' Set.Ioo 0 δ := by ext v; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply _)
  obtain ⟨v, hv1, hv2⟩ := hd.exists_mem_open hO
    ⟨fun _ => δ / 2, fun j => ⟨by positivity, by simp only; linarith⟩⟩
  refine ⟨fun i => v (Sum.inl i), fun j => v (Sum.inr j), hv2, ?_⟩
  intro S y h1 h2 hdet
  apply hv1 S
  apply subset_toMeasurable
  refine ⟨y, hdet, ?_⟩
  funext i
  rcases i with i | j
  · exact h1 i
  · exact h2 j

lemma bij_of_det {ι : Type} [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (h : L.det ≠ 0) : Function.Bijective L := by
  have h1 : IsUnit (LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))) := isUnit_iff_ne_zero.mpr h
  exact (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr h1)

omit [Fintype J] in
lemma small_S (g : J → MvPolynomial κ ℝ) (S : Finset J) (y : κ ⊕ S → ℝ)
    (h : (polD (sys g S) y).det ≠ 0) : S.card ≤ Fintype.card κ := by
  by_contra hcon
  rw [not_le] at hcon
  let L : (S → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    Fintype.linearCombination ℝ (fun (j : S) i => eval (y ∘ Sum.inl) (pderiv i (g j)))
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hcon)
  obtain ⟨μ, hμ, hμ0⟩ := (Submodule.ne_bot_iff _).mp hk
  have hμi : ∀ i, ∑ j : S, μ j * eval (y ∘ Sum.inl) (pderiv i (g j)) = 0 := by
    intro i
    have := congrFun (LinearMap.mem_ker.mp hμ) i
    simpa [L, Fintype.linearCombination_apply, Finset.sum_apply] using this
  let w : κ ⊕ S → ℝ := Sum.elim 0 μ
  have h1 : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h2 : HasFDerivAt (fun x i => eval x (sys g S i)) (polD (sys g S) y) (y + (0 : ℝ) • w) := by
    simpa using hasFDerivAt_pol (sys g S) y
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have hinl : ∀ t : ℝ, (y + t • w) ∘ Sum.inl = y ∘ Sum.inl := by
    intro t; funext i; simp [w]
  have h4 : ((fun x i => eval x (sys g S i)) ∘ fun t : ℝ => y + t • w) =
      fun _ => fun i => eval y (sys g S i) := by
    funext t i
    rcases i with i | j
    · simp only [Function.comp_apply]
      rw [sys_inl, sys_inl, hinl]
      have : ∑ j : S, (y + t • w) (Sum.inr j) * eval (y ∘ Sum.inl) (pderiv i (g j)) =
          ∑ j : S, y (Sum.inr j) * eval (y ∘ Sum.inl) (pderiv i (g j)) +
          t * ∑ j : S, μ j * eval (y ∘ Sum.inl) (pderiv i (g j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [w]; ring
      rw [this, hμi i]
      simp [w]
    · simp only [Function.comp_apply]
      rw [sys_inr, sys_inr, hinl]
  rw [h4] at h3
  have h5 := h3.unique (hasDerivAt_const (0 : ℝ) _)
  have h6 : w = 0 := (bij_of_det _ h).1 (by rw [h5, map_zero])
  apply hμ0
  funext j
  exact congrFun h6 (Sum.inr j)

theorem warren {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] (f : T → MvPolynomial κ ℝ)
    (hf : ∀ t, (f t).IsHomogeneous 2) (x0 : I → κ → ℝ) (hx0 : ∀ i t, eval (x0 i) (f t) ≠ 0)
    (hd : ∀ i i', connectedComponentIn {x : κ → ℝ | ∀ t, eval x (f t) ≠ 0} (x0 i) =
      connectedComponentIn {x : κ → ℝ | ∀ t, eval x (f t) ≠ 0} (x0 i') → i = i') :
    Fintype.card I ≤ ((Finset.univ : Finset (Finset (T × Bool))).filter
      (fun S => S.card ≤ Fintype.card κ)).card * 9 ^ Fintype.card κ := by
  classical
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e : I × T, δ < |eval (x0 e.1) (f e.2)| := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e : I × T, δ < |eval (x0 e.1) (f e.2)| := by
      rw [eventually_all]
      intro e
      exact (gt_mem_nhds (abs_pos.mpr (hx0 e.1 e.2))).filter_mono nhdsWithin_le_nhds
    have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨δ, h, h'⟩ := (h0.and h1).exists
    exact ⟨δ, h, h'⟩
  obtain ⟨a, ε, hε, hgen⟩ := exists_generic (sg f) δ hδ
  choose x hxK S μ hS hx using fun i => comp_min f hf (x0 i) (hx0 i) a ε (fun j => (hε j).1)
    (fun j => ((hε j).2.trans (hδ' (i, j.1))).le)
  let z : (S : Finset (T × Bool)) → I → (κ ⊕ S → ℝ) := fun S i =>
    Sum.elim (x i) (fun j => μ i j)
  have hz1 : ∀ i k, eval (z (S i) i) (sys (sg f) (S i) (Sum.inl k)) = a k := by
    intro i k
    rw [sys_inl]
    exact hx i k
  have hz2 : ∀ i (j : S i), eval (z (S i) i) (sys (sg f) (S i) (Sum.inr j)) = ε j := by
    intro i j
    rw [sys_inr]
    exact hS i j j.2
  have hdet : ∀ i, (polD (sys (sg f) (S i)) (z (S i) i)).det ≠ 0 := fun i =>
    hgen (S i) (z (S i) i) (hz1 i) (hz2 i)
  have hinj : ∀ i i', x i = x i' → i = i' := by
    intro i i' h
    apply hd
    rw [connectedComponentIn_eq (hxK i), connectedComponentIn_eq (hxK i'), h]
  have hcard := Finset.card_eq_sum_card_fiberwise (f := S) (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset (Finset (T × Bool))).filter (fun S => S.card ≤ Fintype.card κ))
    (by
      intro i _
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact small_S (sg f) (S i) _ (hdet i))
  rw [← Finset.card_univ, hcard]
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro R hR
  have hRc : R.card ≤ Fintype.card κ := (Finset.mem_filter.mp hR).2
  have hb := bezout (fun k : κ ⊕ R => sys (sg f) R k -
      C (Sum.elim a (fun j : R => ε j) k)) (by
        intro k
        refine (totalDegree_sub _ _).trans (max_le (sys_deg _ (sg_hom f hf) R k) ?_)
        rw [totalDegree_C]; norm_num)
    ((Finset.univ.filter (fun i => S i = R)).image (z R)) (by
      intro y hy k
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain rfl := (Finset.mem_filter.mp hi).2
      rcases k with k | j
      · simp [hz1 i k]
      · simp [hz2 i j]) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain rfl := (Finset.mem_filter.mp hi).2
      refine ⟨polD (sys (sg f) (S i)) (z (S i) i), ?_, (bij_of_det _ (hdet i)).2⟩
      have h1 := (hasFDerivAt_pol (sys (sg f) (S i)) (z (S i) i)).sub_const
        (fun k => Sum.elim a (fun j : S i => ε j) k)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      funext k
      simp)
  rw [Finset.card_image_of_injective _ (fun i i' h => hinj i i' (by
    funext k
    exact congrFun h (Sum.inl k)))] at hb
  refine hb.trans ?_
  rw [Fintype.card_sum, Fintype.card_coe]
  calc 3 ^ (Fintype.card κ + R.card) ≤ 3 ^ (2 * Fintype.card κ) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 9 ^ Fintype.card κ := by rw [pow_mul]; norm_num

lemma small_sets_card (J : Type) [Fintype J] [DecidableEq J] (n k : ℕ) (hn : 0 < n)
    (hJ : Fintype.card J ≤ 2 * n ^ 3) :
    ((((Finset.univ : Finset (Finset J)).filter (fun S => S.card ≤ k)).card : ℕ) : ℝ) ≤
      ((n : ℝ) ^ 2) ^ k * Real.exp (2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have h1 : ∑ S : Finset J, (((n : ℝ) ^ 2)⁻¹) ^ S.card = (((n : ℝ) ^ 2)⁻¹ + 1) ^ Fintype.card J := by
    have := Fintype.sum_pow_mul_eq_add_pow J (((n : ℝ) ^ 2)⁻¹) 1
    simpa using this
  have h2 : (((Finset.univ : Finset (Finset J)).filter (fun S => S.card ≤ k)).card : ℝ) *
      (((n : ℝ) ^ 2)⁻¹) ^ k ≤ (((n : ℝ) ^ 2)⁻¹ + 1) ^ Fintype.card J := by
    rw [← h1, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ (fun S : Finset J => (((n : ℝ) ^ 2)⁻¹) ^ S.card) _ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity))
    intro S hS
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn1)
      (Finset.mem_filter.mp hS).2
  have h3 : (((n : ℝ) ^ 2)⁻¹ + 1) ^ Fintype.card J ≤ Real.exp (2 * n) := by
    calc (((n : ℝ) ^ 2)⁻¹ + 1) ^ Fintype.card J ≤ (Real.exp (((n : ℝ) ^ 2)⁻¹)) ^ Fintype.card J :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ ≤ (Real.exp (((n : ℝ) ^ 2)⁻¹)) ^ (2 * n ^ 3) :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hJ
      _ = Real.exp (2 * n) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  have h4 := h2.trans h3
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h4
  linarith
end Warren
end AB

section Lower
open Filter Topology OMA.S_mo_275675

def la (a b : Point) : ℝ := -(b.2 - a.2)
def lb (a b : Point) : ℝ := b.1 - a.1
def lc (a b : Point) : ℝ := -(b.1 - a.1) * a.2 + (b.2 - a.2) * a.1
def conc (a b c d e f : Point) : ℝ :=
  la a b * (lb c d * lc e f - lb e f * lc c d) - lb a b * (la c d * lc e f - la e f * lc c d)
    + lc a b * (la c d * lb e f - la e f * lb c d)
def par (a b c d : Point) : ℝ := (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

lemma conc_zero {a b c d e f x : Point} (h1 : areaDet a b x = 0) (h2 : areaDet c d x = 0)
    (h3 : areaDet e f x = 0) : conc a b c d e f = 0 := by
  simp only [conc, la, lb, lc, areaDet] at *
  linear_combination
    ((-(d.2 - c.2)) * (f.1 - e.1) - (-(f.2 - e.2)) * (d.1 - c.1)) * h1
    - ((-(b.2 - a.2)) * (f.1 - e.1) - (-(f.2 - e.2)) * (b.1 - a.1)) * h2
    + ((-(b.2 - a.2)) * (d.1 - c.1) - (-(d.2 - c.2)) * (b.1 - a.1)) * h3

lemma exists_cross {a b c d : Point} (h : par a b c d ≠ 0) :
    ∃ x : Point, areaDet a b x = 0 ∧ areaDet c d x = 0 := by
  refine ⟨(a.1 + (areaDet c d a / par a b c d) * (b.1 - a.1),
    a.2 + (areaDet c d a / par a b c d) * (b.2 - a.2)), ?_, ?_⟩
  · simp only [areaDet]; ring
  · have h' : areaDet c d a / par a b c d * par a b c d = areaDet c d a := div_mul_cancel₀ _ h
    generalize areaDet c d a / par a b c d = s at *
    simp only [areaDet, par] at *
    linear_combination -h'

lemma dense_ne {n : ℕ} (Q : (Fin n → Point) → ℝ)
    (han : ∀ p0 p1 : Fin n → Point, ∀ t : ℝ,
      AnalyticAt ℝ (fun t : ℝ => Q (fun m => p0 m + t • (p1 m - p0 m))) t)
    (p1 : Fin n → Point) (h : Q p1 ≠ 0) : Dense {p | Q p ≠ 0} := by
  intro p0
  have hcont : Tendsto (fun t : ℝ => (fun m => p0 m + t • (p1 m - p0 m))) (𝓝[≠] 0) (𝓝 p0) := by
    have hc : Continuous (fun t : ℝ => (fun m => p0 m + t • (p1 m - p0 m))) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hcont ?_
  rcases (han p0 p1 0).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    have h1 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun t : ℝ => Q (fun m => p0 m + t • (p1 m - p0 m))) (U := Set.univ)
      (fun t _ => han p0 p1 t) isPreconnected_univ (Set.mem_univ 0) h0 (Set.mem_univ 1)
    apply h
    simpa using h1
  · exact h0

noncomputable def wit {n : ℕ} (i j k l : Fin n) : Fin n → Point := fun m =>
  if m = i then (1, 0) else if m = j then (2, 0) else if m = k then (0, 1) else
    if m = l then (0, 2) else (3 + (m.val : ℝ), 1)

lemma wit_cross {n : ℕ} {i j k l u w : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (huw : u < w) (h1 : ¬ (u = i ∧ w = j)) (h2 : ¬ (u = k ∧ w = l)) :
    (wit i j k l u).1 * (wit i j k l w).2 - (wit i j k l u).2 * (wit i j k l w).1 ≠ 0 := by
  have hu : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ (w.val : ℝ) := Nat.cast_nonneg _
  have huw' : (u.val : ℝ) < w.val := by exact_mod_cast huw
  unfold wit
  split_ifs <;> first
    | (exfalso; subst_vars; simp_all; done)
    | (exfalso; subst_vars; omega)
    | (norm_num; done)
    | (norm_num; intro h; linarith)
    | (intro h; norm_num at h; linarith)

lemma wit_vals {n : ℕ} {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    wit i j k l i = (1, 0) ∧ wit i j k l j = (2, 0) ∧ wit i j k l k = (0, 1) ∧
      wit i j k l l = (0, 2) := by
  have a1 := hij.ne'
  have a2 := (hij.trans hjk).ne'
  have a3 := (hij.trans (hjk.trans hkl)).ne'
  have a4 := hjk.ne'
  have a5 := (hjk.trans hkl).ne'
  have a6 := hkl.ne'
  simp [wit, a1, a2, a3, a4, a5, a6]

def Good {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ e : Fin n × Fin n × Fin n × Fin n × Fin n × Fin n,
    (e.1 < e.2.1 ∧ e.2.1 < e.2.2.1 ∧ e.2.2.1 < e.2.2.2.1) →
    (par (p e.1) (p e.2.1) (p e.2.2.1) (p e.2.2.2.1) ≠ 0 ∧
    ((e.2.2.2.2.1 < e.2.2.2.2.2 ∧ ¬ (e.2.2.2.2.1 = e.1 ∧ e.2.2.2.2.2 = e.2.1) ∧
      ¬ (e.2.2.2.2.1 = e.2.2.1 ∧ e.2.2.2.2.2 = e.2.2.2.1)) →
      conc (p e.1) (p e.2.1) (p e.2.2.1) (p e.2.2.2.1) (p e.2.2.2.2.1) (p e.2.2.2.2.2) ≠ 0))

lemma dense_imp {n : ℕ} (P : Prop) (Q : (Fin n → Point) → ℝ) (hQ : Continuous Q)
    (h : P → Dense {p | Q p ≠ 0}) :
    IsOpen {p | P → Q p ≠ 0} ∧ Dense {p | P → Q p ≠ 0} := by
  by_cases hP : P
  · have : {p | P → Q p ≠ 0} = {p | Q p ≠ 0} := by ext p; simp [hP]
    rw [this]
    exact ⟨isOpen_ne_fun hQ continuous_const, h hP⟩
  · have : {p | P → Q p ≠ 0} = Set.univ := by ext p; simp [hP]
    rw [this]
    exact ⟨isOpen_univ, dense_univ⟩

lemma dense_good (n : ℕ) : Dense {p : Fin n → Point | Good p} := by
  have hA := fun e : Fin n × Fin n × Fin n × Fin n × Fin n × Fin n =>
    dense_imp (e.1 < e.2.1 ∧ e.2.1 < e.2.2.1 ∧ e.2.2.1 < e.2.2.2.1)
      (fun p => par (p e.1) (p e.2.1) (p e.2.2.1) (p e.2.2.2.1))
      (by unfold par; fun_prop) (by
        rintro ⟨h1, h2, h3⟩
        apply dense_ne _ _ (wit e.1 e.2.1 e.2.2.1 e.2.2.2.1)
        · obtain ⟨a, b, c, d⟩ := wit_vals h1 h2 h3
          rw [a, b, c, d]
          norm_num [par]
        · intro p0 p1 t
          simp only [par, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          fun_prop)
  have hB := fun e : Fin n × Fin n × Fin n × Fin n × Fin n × Fin n =>
    dense_imp ((e.1 < e.2.1 ∧ e.2.1 < e.2.2.1 ∧ e.2.2.1 < e.2.2.2.1) ∧
      (e.2.2.2.2.1 < e.2.2.2.2.2 ∧ ¬ (e.2.2.2.2.1 = e.1 ∧ e.2.2.2.2.2 = e.2.1) ∧
      ¬ (e.2.2.2.2.1 = e.2.2.1 ∧ e.2.2.2.2.2 = e.2.2.2.1)))
      (fun p => conc (p e.1) (p e.2.1) (p e.2.2.1) (p e.2.2.2.1) (p e.2.2.2.2.1) (p e.2.2.2.2.2))
      (by unfold conc la lb lc; fun_prop) (by
        rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        apply dense_ne _ _ (wit e.1 e.2.1 e.2.2.1 e.2.2.2.1)
        · obtain ⟨a, b, c, d⟩ := wit_vals h1 h2 h3
          have hx := wit_cross h1 h2 h3 h4 h5 h6
          rw [a, b, c, d]
          intro h
          apply hx
          simp only [conc, la, lb, lc] at h
          norm_num at h
          first | linarith | (rcases h with h | h <;> linarith)
        · intro p0 p1 t
          simp only [conc, la, lb, lc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]
          fun_prop)
  have h1 := dense_iInter_of_isOpen (fun e => (hA e).1) (fun e => (hA e).2)
  have h2 := dense_iInter_of_isOpen (fun e => (hB e).1) (fun e => (hB e).2)
  have h3 := h1.inter_of_isOpen_left h2 (isOpen_iInter_of_finite (fun e => (hA e).1))
  refine h3.mono ?_
  rintro p ⟨hp1, hp2⟩ e he
  exact ⟨Set.mem_iInter.mp hp1 e he, fun h => Set.mem_iInter.mp hp2 e ⟨he, h⟩⟩

lemma continuous_area {n : ℕ} (a b c : Fin n) :
    Continuous (fun p : Fin n → Point => areaDet (p a) (p b) (p c)) := by
  unfold areaDet; fun_prop

lemma open_real {n : ℕ} (s : OrientationPattern n) : IsOpen (realization s) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hg, hs⟩
  have h : ∀ᶠ q in 𝓝 p, ∀ t : IncreasingTriple n,
      areaDet (q t.val.1) (q t.val.2.1) (q t.val.2.2) ≠ 0 ∧
      decide (0 < areaDet (q t.val.1) (q t.val.2.1) (q t.val.2.2)) = s t := by
    rw [eventually_all]
    intro t
    have ht := (continuous_area t.val.1 t.val.2.1 t.val.2.2).tendsto p
    have hst : decide (0 < areaDet (p t.val.1) (p t.val.2.1) (p t.val.2.2)) = s t := congrFun hs t
    rcases lt_or_gt_of_ne (hg t) with h | h
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with q hq
      refine ⟨hq.ne, ?_⟩
      rw [← hst]
      simp [not_lt.mpr hq.le, not_lt.mpr h.le]
    · filter_upwards [ht.eventually (lt_mem_nhds h)] with q hq
      refine ⟨hq.ne', ?_⟩
      rw [← hst]
      simp [hq, h]
  filter_upwards [h] with q hq
  exact ⟨fun t => (hq t).1, funext fun t => (hq t).2⟩

abbrev Quad (n : ℕ) := {q : Fin n × Fin n × Fin n × Fin n //
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}

/-- the linear functional used to order the vertices -/
def lf (s : ℝ) (x : Point) : ℝ := x.1 + s * x.2

lemma exists_lf (D : Finset Point) (hD : ∀ d ∈ D, d ≠ 0) : ∃ s : ℝ, ∀ d ∈ D, lf s d ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (D.image (fun d => -d.1 / d.2))
  refine ⟨s, fun d hd h => hs ?_⟩
  rw [Finset.mem_image]
  refine ⟨d, hd, ?_⟩
  unfold lf at h
  by_cases h2 : d.2 = 0
  · exfalso
    apply hD d hd
    rw [h2, mul_zero, add_zero] at h
    exact Prod.ext h h2
  · field_simp
    linarith

lemma wedge {a b c d x y w : Point} {s t : ℝ} (hx1 : areaDet a b x = 0)
    (hx2 : areaDet c d x = 0) (hp : par a b c d ≠ 0) (ht : 0 < t)
    (hw : w = x + t • (lf s (b - a) • (b - a) + lf s (d - c) • (d - c)))
    (h1 : 0 < areaDet a b y * areaDet a b w) (h2 : 0 < areaDet c d y * areaDet c d w) :
    lf s x < lf s y := by
  have e1 : areaDet a b w = t * lf s (d - c) * par a b c d := by
    rw [hw]
    simp only [areaDet, par, lf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination hx1
  have e2 : areaDet c d w = - (t * lf s (b - a) * par a b c d) := by
    rw [hw]
    simp only [areaDet, par, lf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination hx2
  have e3 : (lf s y - lf s x) * par a b c d =
      areaDet a b y * lf s (d - c) - areaDet c d y * lf s (b - a) := by
    simp only [areaDet, par, lf, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination (-(d.1 - c.1) - s * (d.2 - c.2)) * hx1 + ((b.1 - a.1) + s * (b.2 - a.2)) * hx2
  have e4 : 0 < t * ((lf s y - lf s x) * par a b c d ^ 2) := by
    have : t * ((lf s y - lf s x) * par a b c d ^ 2) =
        areaDet a b y * areaDet a b w + areaDet c d y * areaDet c d w := by
      rw [e1, e2]
      linear_combination t * par a b c d * e3
    rw [this]
    exact add_pos h1 h2
  have e5 := (mul_pos_iff_of_pos_left ht).mp e4
  have e6 := (mul_pos_iff_of_pos_right (by positivity : 0 < par a b c d ^ 2)).mp e5
  linarith

lemma area_ne {n : ℕ} {p : Fin n → Point} (hg : Good p) (Q : Quad n) {x : Point}
    (hx1 : areaDet (p Q.1.1) (p Q.1.2.1) x = 0) (hx2 : areaDet (p Q.1.2.2.1) (p Q.1.2.2.2) x = 0)
    {u w : Fin n} (huw : u < w) (hx : areaDet (p u) (p w) x = 0) :
    (u = Q.1.1 ∧ w = Q.1.2.1) ∨ (u = Q.1.2.2.1 ∧ w = Q.1.2.2.2) := by
  by_contra hcon
  rw [not_or] at hcon
  exact (hg (Q.1.1, Q.1.2.1, Q.1.2.2.1, Q.1.2.2.2, u, w) Q.2).2 ⟨huw, hcon.1, hcon.2⟩
    (conc_zero hx1 hx2 hx)

lemma ext_exists {n : ℕ} (p : Fin n → Point) (hg : Good p) :
    ∃ q : Quad n → Point, (∀ Q, ∀ u w, u < w → areaDet (p u) (p w) (q Q) ≠ 0) ∧
      ∀ Q Q', (∀ u w, u < w → (0 < areaDet (p u) (p w) (q Q) ↔ 0 < areaDet (p u) (p w) (q Q'))) →
        Q = Q' := by
  classical
  have hpar : ∀ Q : Quad n, par (p Q.1.1) (p Q.1.2.1) (p Q.1.2.2.1) (p Q.1.2.2.2) ≠ 0 :=
    fun Q => (hg (Q.1.1, Q.1.2.1, Q.1.2.2.1, Q.1.2.2.2, Q.1.1, Q.1.1) Q.2).1
  choose x hx1 hx2 using fun Q => exists_cross (hpar Q)
  have hinj : ∀ Q Q' : Quad n, x Q = x Q' → Q = Q' := by
    intro Q Q' h
    have a1 := area_ne hg Q (hx1 Q) (hx2 Q) Q'.2.1 (by rw [h]; exact hx1 Q')
    have a2 := area_ne hg Q (hx1 Q) (hx2 Q) Q'.2.2.2 (by rw [h]; exact hx2 Q')
    obtain ⟨⟨i, j, k, l⟩, h1, h2, h3⟩ := Q
    obtain ⟨⟨i', j', k', l'⟩, h1', h2', h3'⟩ := Q'
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    simp only [Fin.ext_iff, Fin.lt_def] at a1 a2 h1 h2 h3 h1' h2' h3' ⊢
    omega
  let D : Finset Point :=
    (Finset.univ.image (fun Q : Quad n => p Q.1.2.1 - p Q.1.1) ∪
      Finset.univ.image (fun Q : Quad n => p Q.1.2.2.2 - p Q.1.2.2.1)) ∪
    ((Finset.univ.filter (fun e : Quad n × Quad n => e.1 ≠ e.2)).image
      (fun e => x e.1 - x e.2))
  obtain ⟨s, hs⟩ := exists_lf D (by
    intro d hd
    simp only [D, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hd
    rcases hd with (⟨Q, rfl⟩ | ⟨Q, rfl⟩) | ⟨e, he, rfl⟩
    · intro h
      apply hpar Q
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at h1 h2
      simp [par, h1, h2]
    · intro h
      apply hpar Q
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at h1 h2
      simp [par, h1, h2]
    · intro h
      exact he (hinj _ _ (sub_eq_zero.mp h)))
  have hs1 : ∀ Q : Quad n, lf s (p Q.1.2.1 - p Q.1.1) ≠ 0 := fun Q => hs _ (by simp [D])
  have hs2 : ∀ Q : Quad n, lf s (p Q.1.2.2.2 - p Q.1.2.2.1) ≠ 0 := fun Q => hs _ (by simp [D])
  have hs3 : ∀ Q Q' : Quad n, Q ≠ Q' → lf s (x Q) ≠ lf s (x Q') := by
    intro Q Q' h h'
    apply hs (x Q - x Q') (by
      simp only [D, Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨(Q, Q'), by simp [h], rfl⟩)
    simp only [lf, Prod.fst_sub, Prod.snd_sub] at *
    linarith
  let dir : Quad n → Point := fun Q =>
    lf s (p Q.1.2.1 - p Q.1.1) • (p Q.1.2.1 - p Q.1.1) +
      lf s (p Q.1.2.2.2 - p Q.1.2.2.1) • (p Q.1.2.2.2 - p Q.1.2.2.1)
  have hchoose : ∀ Q : Quad n, ∃ t : ℝ, 0 < t ∧
      (∀ u w : Fin n, u < w → areaDet (p u) (p w) (x Q + t • dir Q) ≠ 0) ∧
      ∀ Q' : Quad n, lf s (x Q) < lf s (x Q') → lf s (x Q + t • dir Q) < lf s (x Q') := by
    intro Q
    have hcont : Tendsto (fun t : ℝ => x Q + t • dir Q) (𝓝[>] 0) (𝓝 (x Q)) := by
      have : Continuous (fun t : ℝ => x Q + t • dir Q) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have c1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u w : Fin n, u < w →
        areaDet (p u) (p w) (x Q + t • dir Q) ≠ 0 := by
      rw [eventually_all]
      intro u
      rw [eventually_all]
      intro w
      by_cases huw : u < w
      · by_cases h0 : areaDet (p u) (p w) (x Q) = 0
        · filter_upwards [self_mem_nhdsWithin] with t ht _
          have ht' : (0 : ℝ) < t := ht
          rcases area_ne hg Q (hx1 Q) (hx2 Q) huw h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have e : areaDet (p Q.1.1) (p Q.1.2.1) (x Q + t • dir Q) =
                t * lf s (p Q.1.2.2.2 - p Q.1.2.2.1) *
                  par (p Q.1.1) (p Q.1.2.1) (p Q.1.2.2.1) (p Q.1.2.2.2) := by
              simp only [dir, areaDet, par, lf, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
                Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at *
              linear_combination h0
            rw [e]
            exact mul_ne_zero (mul_ne_zero ht'.ne' (hs2 Q)) (hpar Q)
          · have e : areaDet (p Q.1.2.2.1) (p Q.1.2.2.2) (x Q + t • dir Q) =
                -(t * lf s (p Q.1.2.1 - p Q.1.1) *
                  par (p Q.1.1) (p Q.1.2.1) (p Q.1.2.2.1) (p Q.1.2.2.2)) := by
              simp only [dir, areaDet, par, lf, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
                Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at *
              linear_combination h0
            rw [e]
            exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht'.ne' (hs1 Q)) (hpar Q))
        · have hc : Continuous (fun y : Point => areaDet (p u) (p w) y) := by
            unfold areaDet; fun_prop
          filter_upwards [((hc.tendsto (x Q)).comp hcont).eventually_ne h0] with t ht _ using ht
      · filter_upwards with t h using absurd h huw
    have c2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ Q' : Quad n, lf s (x Q) < lf s (x Q') →
        lf s (x Q + t • dir Q) < lf s (x Q') := by
      rw [eventually_all]
      intro Q'
      by_cases h : lf s (x Q) < lf s (x Q')
      · have hc : Continuous (lf s) := by unfold lf; fun_prop
        filter_upwards [((hc.tendsto (x Q)).comp hcont).eventually (gt_mem_nhds h)] with t ht _
          using ht
      · filter_upwards with t h' using absurd h' h
    have c0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨t, h0, h1, h2⟩ := (c0.and (c1.and c2)).exists
    exact ⟨t, h0, h1, h2⟩
  choose t ht0 ht1 ht2 using hchoose
  refine ⟨fun Q => x Q + t Q • dir Q, ht1, ?_⟩
  have main : ∀ Q Q' : Quad n, (∀ u w, u < w → (0 < areaDet (p u) (p w) (x Q + t Q • dir Q) ↔
      0 < areaDet (p u) (p w) (x Q' + t Q' • dir Q'))) →
      lf s (x Q) < lf s (x Q' + t Q' • dir Q') := by
    intro Q Q' h
    have hpos : ∀ u w, u < w → 0 < areaDet (p u) (p w) (x Q' + t Q' • dir Q') *
        areaDet (p u) (p w) (x Q + t Q • dir Q) := by
      intro u w huw
      have h1 := ht1 Q u w huw
      have h2 := ht1 Q' u w huw
      have h3 := h u w huw
      rcases lt_or_gt_of_ne h1 with h4 | h4
      · have : ¬ 0 < areaDet (p u) (p w) (x Q' + t Q' • dir Q') :=
          fun h5 => absurd (h3.mpr h5) (not_lt.mpr h4.le)
        exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp this) h2) h4
      · exact mul_pos (h3.mp h4) h4
    exact wedge (hx1 Q) (hx2 Q) (hpar Q) (ht0 Q) rfl (hpos _ _ Q.2.1) (hpos _ _ Q.2.2.2)
  intro Q Q' h
  by_contra hne
  have m1 := main Q Q' h
  have m2 := main Q' Q (fun u w huw => (h u w huw).symm)
  rcases lt_or_gt_of_ne (hs3 Q Q' hne) with h1 | h1
  · exact absurd (ht2 Q Q' h1) (not_lt.mpr m2.le)
  · exact absurd (ht2 Q' Q h1) (not_lt.mpr m1.le)

lemma quad_card (n : ℕ) : (n / 4) ^ 4 ≤ Fintype.card (Quad n) := by
  have h : Fintype.card (Fin (n / 4) × Fin (n / 4) × Fin (n / 4) × Fin (n / 4)) ≤
      Fintype.card (Quad n) := by
    apply Fintype.card_le_of_injective (fun q => ⟨(⟨q.1.val, by have := q.1.isLt; omega⟩,
      ⟨n / 4 + q.2.1.val, by have := q.2.1.isLt; omega⟩,
      ⟨2 * (n / 4) + q.2.2.1.val, by have := q.2.2.1.isLt; omega⟩,
      ⟨3 * (n / 4) + q.2.2.2.val, by have := q.2.2.2.isLt; omega⟩), by
        have h1 := q.1.isLt
        have h2 := q.2.1.isLt
        have h3 := q.2.2.1.isLt
        simp only [Fin.mk_lt_mk]
        omega⟩)
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    simp only [Fin.ext_iff]
    omega
  refine le_trans (le_of_eq ?_) h
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

lemma type_step (n : ℕ) : (n / 4) ^ 4 * labeledTypeCount n ≤ labeledTypeCount (n + 1) := by
  classical
  have hgood : ∀ s : {s : OrientationPattern n // (realization s).Nonempty},
      ∃ p : Fin n → Point, p ∈ realization s.1 ∧ Good p := by
    intro s
    obtain ⟨p, hp, hr⟩ := (dense_good n).exists_mem_open (open_real s.1) s.2
    exact ⟨p, hr, hp⟩
  choose p hp hg using hgood
  choose q hq1 hq2 using fun s => ext_exists (p s) (hg s)
  have hGP : ∀ s Q, GeneralPosition (Fin.snoc (p s) (q s Q) : Fin (n + 1) → Point) := by
    rintro s Q ⟨⟨a, b, c⟩, hab, hbc⟩
    simp only at hab hbc ⊢
    obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_of_lt_of_le (hab.trans hbc) (Fin.le_last c)))
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_of_lt_of_le hbc (Fin.le_last c)))
    induction c using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hq1 s Q a b (by simpa using hab)
    | cast c =>
      simp only [Fin.snoc_castSucc]
      exact (hp s).1 ⟨(a, b, c), by simpa using hab, by simpa using hbc⟩
  let Φ : {s : OrientationPattern n // (realization s).Nonempty} × Quad n →
      {s : OrientationPattern (n + 1) // (realization s).Nonempty} := fun e =>
    ⟨orientationPattern (Fin.snoc (p e.1) (q e.1 e.2) : Fin (n + 1) → Point),
      ⟨_, hGP e.1 e.2, rfl⟩⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨s, Q⟩ ⟨s', Q'⟩ h
    have h' : orientationPattern (Fin.snoc (p s) (q s Q) : Fin (n + 1) → Point) =
        orientationPattern (Fin.snoc (p s') (q s' Q') : Fin (n + 1) → Point) :=
      congrArg Subtype.val h
    have hs : s = s' := by
      apply Subtype.ext
      rw [← (hp s).2, ← (hp s').2]
      funext t
      have := congrFun h' ⟨(t.1.1.castSucc, t.1.2.1.castSucc, t.1.2.2.castSucc),
        by simpa using t.2.1, by simpa using t.2.2⟩
      simpa only [orientationPattern, Fin.snoc_castSucc] using this
    subst hs
    have hQ : Q = Q' := by
      apply hq2 s
      intro u w huw
      have := congrFun h' ⟨(u.castSucc, w.castSucc, Fin.last n),
        by simpa using huw, Fin.castSucc_lt_last w⟩
      simpa only [orientationPattern, Fin.snoc_castSucc, Fin.snoc_last, decide_eq_decide] using this
    rw [hQ]
  have h1 := Nat.card_le_card_of_injective Φ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Quad n), mul_comm] at h1
  exact (Nat.mul_le_mul_right _ (quad_card n)).trans h1

lemma type_pos (n : ℕ) : 0 < labeledTypeCount n := by
  let p : Fin n → Point := fun i => ((i.val : ℝ), (i.val : ℝ) ^ 2)
  have hp : GeneralPosition p := by
    rintro ⟨⟨i, j, k⟩, hij, hjk⟩
    have h₁ : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have h₂ : (j.val : ℝ) < k.val := by exact_mod_cast hjk
    have hdet : areaDet (p i) (p j) (p k) =
        ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) := by
      simp only [areaDet, p]
      ring
    change areaDet (p i) (p j) (p k) ≠ 0
    rw [hdet]
    exact (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂)).ne'
  exact Finite.card_pos_iff.mpr ⟨⟨orientationPattern p, p, hp, rfl⟩⟩

theorem lower_bound (n : ℕ) (hn : 3 ≤ n) :
    4 * (n : ℝ) * Real.log n - 40 * n ≤ Real.log (labeledTypeCount n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : Real.log (3 : ℝ) ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : 0 ≤ Real.log (labeledTypeCount 3 : ℝ) := Real.log_natCast_nonneg _
    push_cast
    linarith
  | succ n hn ih =>
    by_cases h3 : n = 3
    · subst h3
      have h1 : Real.log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : 0 ≤ Real.log (labeledTypeCount (3 + 1) : ℝ) := Real.log_natCast_nonneg _
      norm_num at h2 ⊢
      linarith
    · have hn4 : 4 ≤ n := by omega
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hm : (n : ℝ) / 7 ≤ ((n / 4 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by omega : n ≤ n / 4 * 7)
      have hm0 : (0 : ℝ) < (n : ℝ) / 7 := by positivity
      have hT : (0 : ℝ) < (labeledTypeCount n : ℝ) := by exact_mod_cast type_pos n
      have h1 : ((n / 4 : ℕ) : ℝ) ^ 4 * (labeledTypeCount n : ℝ) ≤ (labeledTypeCount (n + 1) : ℝ) := by
        exact_mod_cast type_step n
      have h2 : ((n : ℝ) / 7) ^ 4 * (labeledTypeCount n : ℝ) ≤ (labeledTypeCount (n + 1) : ℝ) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hm 4) hT.le).trans h1
      have h4 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by positivity) hT.ne', Real.log_pow, Real.log_div hn0.ne' (by norm_num)] at h4
      have h7 : Real.log (7 : ℝ) ≤ 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h5 : ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 2 := by
        rw [← Real.log_div (by positivity) hn0.ne']
        have h6 : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h8 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
        rw [h8] at h6
        calc ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) * (1 / n) :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
          _ ≤ 2 := by
              rw [mul_one_div, div_le_iff₀ hn0]
              have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
              linarith
      push_cast at h4 ⊢
      nlinarith
end Lower

section Upper
open MvPolynomial Filter Topology OMA.S_mo_275675

noncomputable def tpoly {n : ℕ} (t : IncreasingTriple n) : MvPolynomial (Fin n × Bool) ℝ :=
  (X (t.1.2.1, false) - X (t.1.1, false)) * (X (t.1.2.2, true) - X (t.1.1, true)) -
    (X (t.1.2.1, true) - X (t.1.1, true)) * (X (t.1.2.2, false) - X (t.1.1, false))

lemma tpoly_hom {n : ℕ} (t : IncreasingTriple n) : (tpoly t).IsHomogeneous 2 := by
  have h : ∀ i j : Fin n × Bool, (X i - X j : MvPolynomial (Fin n × Bool) ℝ).IsHomogeneous 1 :=
    fun i j => (isHomogeneous_X ℝ i).sub (isHomogeneous_X ℝ j)
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

def toC {n : ℕ} (x : Fin n × Bool → ℝ) : Fin n → Point := fun m => (x (m, false), x (m, true))
def frC {n : ℕ} (p : Fin n → Point) : Fin n × Bool → ℝ :=
  fun k => if k.2 then (p k.1).2 else (p k.1).1

lemma toC_frC {n : ℕ} (p : Fin n → Point) : toC (frC p) = p := by
  funext m; simp [toC, frC]

lemma eval_tpoly {n : ℕ} (t : IncreasingTriple n) (x : Fin n × Bool → ℝ) :
    eval x (tpoly t) = areaDet (toC x t.1.1) (toC x t.1.2.1) (toC x t.1.2.2) := by
  simp [tpoly, areaDet, toC]

lemma comp_bound (n : ℕ) (hn : 0 < n) :
    (componentCount n : ℝ) ≤ ((n : ℝ) ^ 2) ^ (n * 2) * Real.exp (2 * n) * 9 ^ (n * 2) := by
  classical
  unfold componentCount
  rcases finite_or_infinite (ConnectedComponents (Configuration n)) with hfin | hinf
  swap
  · rw [Nat.card_eq_zero_of_infinite]
    push_cast
    positivity
  let _ : Fintype (ConnectedComponents (Configuration n)) := Fintype.ofFinite _
  choose r hr using fun c : ConnectedComponents (Configuration n) =>
    ConnectedComponents.surjective_coe c
  let U : Set (Fin n × Bool → ℝ) := {x | ∀ t : IncreasingTriple n, eval x (tpoly t) ≠ 0}
  have hU : ∀ x ∈ U, GeneralPosition (toC x) := by
    intro x hx t
    rw [← eval_tpoly]
    exact hx t
  have hr0 : ∀ c, frC (r c).1 ∈ U := by
    intro c t
    rw [eval_tpoly, toC_frC]
    exact (r c).2 t
  let φ : U → Configuration n := fun x => ⟨toC x.1, hU x.1 x.2⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    unfold toC
    exact continuous_pi fun m =>
      ((continuous_apply (m, false)).comp continuous_subtype_val).prodMk
        ((continuous_apply (m, true)).comp continuous_subtype_val)
  have hφr : ∀ c, φ ⟨frC (r c).1, hr0 c⟩ = r c := fun c => Subtype.ext (toC_frC _)
  have h := warren (κ := Fin n × Bool) (T := IncreasingTriple n)
    (I := ConnectedComponents (Configuration n)) tpoly tpoly_hom (fun c => frC (r c).1)
    (fun c => hr0 c) (by
      intro c c' hcc
      have h1 : frC (r c').1 ∈ connectedComponentIn U (frC (r c).1) := by
        have : connectedComponentIn U (frC (r c).1) = connectedComponentIn U (frC (r c').1) := hcc
        rw [this]
        exact mem_connectedComponentIn (hr0 c')
      rw [connectedComponentIn_eq_image (hr0 c)] at h1
      obtain ⟨y, hy, hy'⟩ := h1
      have hy2 : y = ⟨frC (r c').1, hr0 c'⟩ := Subtype.ext hy'
      rw [hy2] at hy
      have h2 := hφ.mapsTo_connectedComponent _ hy
      rw [hφr, hφr] at h2
      rw [← hr c, ← hr c']
      exact (ConnectedComponents.coe_eq_coe'.mpr h2).symm)
  have hk : Fintype.card (Fin n × Bool) = n * 2 := by simp
  have hT : Fintype.card (IncreasingTriple n × Bool) ≤ 2 * n ^ 3 := by
    have h1 : Fintype.card (IncreasingTriple n) ≤ Fintype.card (Fin n × Fin n × Fin n) :=
      Fintype.card_subtype_le _
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    rw [Fintype.card_prod, Fintype.card_bool]
    nlinarith
  have hs := small_sets_card (IncreasingTriple n × Bool) n (n * 2) hn hT
  rw [hk] at h
  rw [Nat.card_eq_fintype_card]
  have h' : (Fintype.card (ConnectedComponents (Configuration n)) : ℝ) ≤
      (((Finset.univ : Finset (Finset (IncreasingTriple n × Bool))).filter
        (fun S => S.card ≤ n * 2)).card : ℝ) * 9 ^ (n * 2) := by exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_right hs (by positivity))

theorem upper_bound (n : ℕ) (hn : 3 ≤ n) :
    Real.log (componentCount n : ℝ) ≤ 4 * (n : ℝ) * Real.log n + 20 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  rcases Nat.eq_zero_or_pos (componentCount n) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have h1 := Real.log_le_log (by exact_mod_cast h0) (comp_bound n (by omega))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow] at h1
    have h9 : Real.log (9 : ℝ) ≤ 9 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast at h1
    nlinarith
end Upper

end OMA.P_mo_275675_R1_H4

theorem OMA.solution : OMA.R_mo_275675_R1.H4 :=
  ⟨⟨40, by norm_num, fun n hn => OMA.P_mo_275675_R1_H4.lower_bound n hn⟩,
    ⟨20, by norm_num, fun n hn => OMA.P_mo_275675_R1_H4.upper_bound n hn⟩⟩
