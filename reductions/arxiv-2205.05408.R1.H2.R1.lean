import OMAReductions.R_arxiv_2205_05408_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_arxiv_2205_05408_R1_H2_R1
open OMA.S_arxiv_2205_05408 Finset MvPolynomial
open scoped Classical TensorProduct

section Relations
variable {ι A : Type} [CommRing A] (x : ι → A)

lemma split_elementary {s : Finset ι} {a : ι} (ha : a ∉ s) (k : ℕ) :
    (∑ t ∈ powersetCard (k+1) (insert a s), ∏ i ∈ t, x i) =
      (∑ t ∈ powersetCard (k+1) s, ∏ i ∈ t, x i) +
        x a * ∑ t ∈ powersetCard k s, ∏ i ∈ t, x i := by
  have hout {t : Finset ι} (h : t ∈ powersetCard k s) : a ∉ t :=
    fun ht => ha ((mem_powersetCard.mp h).1 ht)
  have hd : Disjoint (powersetCard (k+1) s) ((powersetCard k s).image (insert a)) := by
    rw [disjoint_left]
    intro t ht hi
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image, mul_sum]
  · congr 1
    exact sum_congr rfl fun t ht => prod_insert (hout ht)
  · intro t ht u hu e
    simpa only [erase_insert (hout ht), erase_insert (hout hu)] using
      congrArg (fun v : Finset ι => v.erase a) e

lemma raise_exponents {s t : Finset ι} (ht : t ⊆ s) (d : ι → ℕ) :
    ∃ e : ι → ℕ, (∑ i ∈ s, e i) = (∑ i ∈ s, d i) + t.card ∧
      (∏ i ∈ s, x i ^ e i) = (∏ i ∈ s, x i ^ d i) * ∏ i ∈ t, x i := by
  refine ⟨fun i => d i + if i ∈ t then 1 else 0, ?_, ?_⟩
  · simp [sum_add_distrib, inter_eq_right.mpr ht]
  · simp_rw [pow_add, prod_mul_distrib]
    have e (i : ι) : x i ^ (if i ∈ t then 1 else 0 : ℕ) = if i ∈ t then x i else 1 := by
      split <;> simp
    simp_rw [e, prod_ite_mem, inter_eq_right.mpr ht]

/-- A homogeneous annihilation criterion over any commutative ring.
The elementary relations need only hold after multiplying by a monomial
of complementary degree or higher. -/
theorem triangular (s : Finset ι) (u : A) (D : ℕ) (hD : s.card.choose 2 < D)
    (h : ∀ (d : ι → ℕ) (k : ℕ), D ≤ (∑ i ∈ s, d i) + (k+1) →
      u * (∏ i ∈ s, x i ^ d i) * (∑ t ∈ powersetCard (k+1) s, ∏ i ∈ t, x i) = 0) :
    ∀ d : ι → ℕ, D ≤ ∑ i ∈ s, d i → u * (∏ i ∈ s, x i ^ d i) = 0 := by
  induction s using Finset.induction_on generalizing D u with
  | empty =>
    intro d hd
    simp only [sum_empty] at hd
    omega
  | @insert a s ha ih =>
    have bound : s.card + s.card.choose 2 < D := by
      simpa [card_insert_of_notMem ha, Nat.choose_succ_succ] using hD
    have rel (r : ℕ) (d : ι → ℕ) (k : ℕ) (hd : D ≤ r + (∑ i ∈ s, d i) + (k+1)) :
        u * x a ^ r * (∏ i ∈ s, x i ^ d i) * (∑ t ∈ powersetCard (k+1) s, ∏ i ∈ t, x i) +
        u * x a ^ (r+1) * (∏ i ∈ s, x i ^ d i) * (∑ t ∈ powersetCard k s, ∏ i ∈ t, x i) = 0 := by
      let e := Function.update d a r
      have he : e a = r := Function.update_self ..
      have hes : ∀ i ∈ s, e i = d i :=
        fun i hi => Function.update_of_ne (show i ≠ a from fun heq => ha (heq ▸ hi)) ..
      have hsum : (∑ i ∈ insert a s, e i) = r + ∑ i ∈ s, d i := by
        rw [sum_insert ha, he, sum_congr rfl hes]
      have hprod : (∏ i ∈ insert a s, x i ^ e i) = x a ^ r * ∏ i ∈ s, x i ^ d i := by
        rw [prod_insert ha, he, prod_congr rfl (fun i hi => congrArg (x i ^ ·) (hes i hi))]
      have ht := h e k (by rw [hsum]; exact hd)
      rw [hprod, split_elementary x ha] at ht
      rw [← ht]
      ring
    have large (r : ℕ) (hr : s.card+1 ≤ r) (d : ι → ℕ) (hd : D ≤ r + ∑ i ∈ s, d i) :
        u * x a ^ r * (∏ i ∈ s, x i ^ d i) = 0 := by
      have aux (k : ℕ) (hk : k ≤ s.card+1) :
          u * x a ^ (r-k) * (∏ i ∈ s, x i ^ d i) * (∑ t ∈ powersetCard k s, ∏ i ∈ t, x i) = 0 := by
        induction hk using Nat.decreasingInduction with
        | self => rw [powersetCard_eq_empty.mpr (by omega), sum_empty, mul_zero]
        | of_succ k hk hprev =>
          have hh := rel (r-(k+1)) d k (by omega)
          rw [hprev, zero_add, show r-(k+1)+1 = r-k by omega] at hh
          exact hh
      simpa using aux 0 (Nat.zero_le _)
    have low (r : ℕ) (hr : r ≤ s.card+1) :
        ∀ d : ι → ℕ, D ≤ r + ∑ i ∈ s, d i → u * x a ^ r * (∏ i ∈ s, x i ^ d i) = 0 := by
      induction hr using Nat.decreasingInduction with
      | self => exact large _ le_rfl
      | of_succ r hr hnext =>
        have ht : ∀ (d : ι → ℕ) (k : ℕ), D-r ≤ (∑ i ∈ s, d i) + (k+1) →
            u * x a ^ r * (∏ i ∈ s, x i ^ d i) *
              (∑ t ∈ powersetCard (k+1) s, ∏ i ∈ t, x i) = 0 := by
          intro d k hd
          have hzero : u * x a ^ (r+1) * (∏ i ∈ s, x i ^ d i) *
              (∑ t ∈ powersetCard k s, ∏ i ∈ t, x i) = 0 := by
            rw [mul_sum]
            apply sum_eq_zero
            intro t hts
            obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hts
            obtain ⟨e, hes, hep⟩ := raise_exponents x hsub d
            rw [mul_assoc, ← hep]
            exact hnext e (by omega)
          have hh := rel r d k (by omega)
          rwa [hzero, add_zero] at hh
        exact fun d hd => ih _ (D-r) (by omega) ht d (by omega)
    intro d hd
    rw [sum_insert ha] at hd
    rw [prod_insert ha, ← mul_assoc]
    rcases le_total (d a) (s.card+1) with hle|hge
    · exact low _ hle d hd
    · exact large _ hge d hd

end Relations

/-- Vanishing above the number of positive roots. -/
def H1 : Prop :=
  ∀ n j : ℕ, n.choose 2 < j → Subsingleton (H n j)

lemma elementary_zero (n k : ℕ) :
    (∑ t ∈ powersetCard (k+1) (univ : Finset (Fin n)),
      ∏ i ∈ t, Ideal.Quotient.mk (I n) (X i)) = 0 := by
  have he : esymm (Fin n) ℚ (k+1) ∈ I n := by
    apply Ideal.subset_span
    refine ⟨esymm_isSymmetric (Fin n) ℚ (k+1), ?_⟩
    rw [esymm, map_sum]
    apply sum_eq_zero
    intro t ht
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by rw [(mem_powersetCard.mp ht).2]; omega)
    rw [map_prod]
    exact prod_eq_zero hi (constantCoeff_X ℚ i)
  simpa only [esymm, map_sum, map_prod] using (Ideal.Quotient.eq_zero_iff_mem.mpr he)

theorem cutoff : H1 := by
  intro n j hj
  have hz (z : H n j) : z = 0 := by
    obtain ⟨p,hp,he⟩ := z.property
    apply Subtype.ext
    change (z : Coinv n) = 0
    rw [← he]
    change Ideal.Quotient.mk (I n) p = 0
    rw [p.as_sum, map_sum]
    apply sum_eq_zero
    intro d hd
    have hdeg : (∑ i, d i) = j := by
      have hh : d.sum (fun _ e => e) = j := by
        simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hd)
      rwa [Finsupp.sum_fintype _ _ (by intros; rfl)] at hh
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, map_prod]
    simp only [map_pow]
    exact triangular (fun i : Fin n => Ideal.Quotient.mk (I n) (X i)) univ _ j (by simpa)
      (fun _ k _ => by rw [elementary_zero n k, mul_zero]) d hdeg.ge
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma finite_piece (n j : ℕ) : Module.Finite ℚ (H n j) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin n) ℚ j).map
    (Ideal.Quotient.mkₐ ℚ (I n)).toLinearMap)

section Linear
variable {G V W : Type}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  (ρ : G → V →ₗ[ℚ] V) (τ : G → W →ₗ[ℚ] W)

/-- Average a generalized inverse. Only the identity f t f = f is needed. -/
lemma averaged_inverse [Group G] [Fintype G]
    (hr : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hs : ∀ g h x, τ (g*h) x = τ g (τ h x))
    (hs1 : ∀ x, τ 1 x = x)
    (f : V →ₗ[ℚ] W) (hf : ∀ g x, f (ρ g x) = τ g (f x)) :
    ∃ t : W →ₗ[ℚ] V, (∀ g y, t (τ g y) = ρ g (t y)) ∧ ∀ x, f (t (f x)) = f x := by
  obtain ⟨s, hs'⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨u, hu⟩ := s.exists_extend
  have hfu (x : V) : f (u (f x)) = f x := by
    have h1 : u (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun hu (f.rangeRestrict x)
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hs' (f.rangeRestrict x))
  let c (g : G) := ρ g ∘ₗ u ∘ₗ τ g⁻¹
  refine ⟨(Fintype.card G : ℚ)⁻¹ • ∑ g, c g, ?_, ?_⟩
  · intro g y
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => c h (τ g y))]
    refine sum_congr rfl fun h _ => ?_
    change ρ (g*h) (u (τ (g*h)⁻¹ (τ g y))) = ρ g (ρ h (u (τ h⁻¹ y)))
    rw [hr, ← hs, mul_inv_rev, inv_mul_cancel_right]
  · intro x
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    have hfix (g : G) : f (c g (f x)) = f x := by
      change f (ρ g (u (τ g⁻¹ (f x)))) = f x
      rw [hf, ← hf g⁻¹, hfu, hf, ← hs, mul_inv_cancel, hs1]
    simp only [hfix, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀
      (by positivity : (Fintype.card G : ℚ) ≠ 0)]

lemma span_maps (e : V →ₗ[ℚ] V) (f : V →ₗ[ℚ] W) :
    f ∈ Submodule.span ℚ {u : V →ₗ[ℚ] W | (∀ g x, u (ρ g x) = τ g (u x)) ∧
      ∀ x, u (e x) = u x} ↔ (∀ g x, f (ρ g x) = τ g (f x)) ∧ ∀ x, f (e x) = f x := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
  | smul a x _ hx => simp [hx.1, hx.2]

/-- A rank criterion using only direct summands of the source. Choose an
intertwiner of maximal rank and test the projector onto its kernel. -/
theorem projector_test [Group G] [Fintype G] [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (hr : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hs : ∀ g h x, τ (g*h) x = τ g (τ h x)) (hs1 : ∀ x, τ 1 x = x) :
    (∃ f : V →ₗ[ℚ] W, Function.Injective f ∧ ∀ g x, f (ρ g x) = τ g (f x)) ↔
    ∀ e : V →ₗ[ℚ] V, (∀ x, e (e x) = e x) → (∀ g x, e (ρ g x) = ρ g (e x)) →
    Module.finrank ℚ (Submodule.span ℚ {u : V →ₗ[ℚ] V |
      (∀ g x, u (ρ g x) = ρ g (u x)) ∧ ∀ x, u (e x) = u x}) ≤
    Module.finrank ℚ (Submodule.span ℚ {u : V →ₗ[ℚ] W |
      (∀ g x, u (ρ g x) = τ g (u x)) ∧ ∀ x, u (e x) = u x}) := by
  let U (e : V →ₗ[ℚ] V) := Submodule.span ℚ {u : V →ₗ[ℚ] V |
    (∀ g x, u (ρ g x) = ρ g (u x)) ∧ ∀ x, u (e x) = u x}
  let Z (e : V →ₗ[ℚ] V) := Submodule.span ℚ {u : V →ₗ[ℚ] W |
    (∀ g x, u (ρ g x) = τ g (u x)) ∧ ∀ x, u (e x) = u x}
  have post (f : V →ₗ[ℚ] W) (hf : ∀ g x, f (ρ g x) = τ g (f x)) (e : V →ₗ[ℚ] V) :
      ∃ L : U e →ₗ[ℚ] Z e, ∀ u : U e, (L u).val = f ∘ₗ u.val := by
    let L := (LinearMap.compRight ℚ f).comp (U e).subtype
    have hL (u : U e) : L u ∈ Z e := by
      obtain ⟨hu,he⟩ := (span_maps ρ ρ e _).mp u.property
      apply (span_maps ρ τ e (f ∘ₗ u.val)).mpr
      simp only [LinearMap.comp_apply, hu, he, hf, implies_true, and_self]
    exact ⟨L.codRestrict (Z e) hL, fun _ => rfl⟩
  constructor
  · rintro ⟨f,hi,hf⟩ e _ _
    obtain ⟨L,hL⟩ := post f hf e
    apply LinearMap.finrank_le_finrank_of_injective (f := L)
    intro u v huv
    apply Subtype.ext
    ext x
    apply hi
    exact LinearMap.congr_fun ((hL u).symm.trans ((congrArg Subtype.val huv).trans (hL v))) x
  intro hdim
  let ranks : Set ℕ := {n | ∃ f : V →ₗ[ℚ] W, (∀ g x, f (ρ g x) = τ g (f x)) ∧
    Module.finrank ℚ f.range = n}
  have hfin : ranks.Finite := by
    apply (Set.finite_Iic (Module.finrank ℚ V)).subset
    rintro _ ⟨f,_,rfl⟩
    exact f.finrank_range_le
  obtain ⟨_,⟨f,hf,rfl⟩,hm⟩ := Set.exists_max_image ranks id hfin
    ⟨_, (0 : V →ₗ[ℚ] W), by simp, rfl⟩
  obtain ⟨t,ht,hft⟩ := averaged_inverse ρ τ hr hs hs1 f hf
  let e := LinearMap.id (R := ℚ) (M := V) - t ∘ₗ f
  have ev (x : V) : e x = x - t (f x) := rfl
  have fe (x : V) : f (e x) = 0 := by rw [ev, map_sub, hft, sub_self]
  have he (x : V) : e (e x) = e x := by rw [ev (e x), fe, map_zero, sub_zero]
  have het (g : G) (x : V) : e (ρ g x) = ρ g (e x) := by
    rw [ev, hf, ht, ev, map_sub]
  obtain ⟨L,hL⟩ := post f hf e
  have surj : Function.Surjective L := by
    intro z
    obtain ⟨hz,hze⟩ := (span_maps ρ τ e _).mp z.property
    have hsub : f.range ≤ (f + z.val).range := by
      rintro _ ⟨x,rfl⟩
      refine ⟨t (f x), ?_⟩
      rw [LinearMap.add_apply, hft, ← hze, ev, hft, sub_self, map_zero, add_zero]
    have heq : f.range = (f+z.val).range := by
      apply Submodule.eq_of_le_of_finrank_le hsub
      exact hm _ ⟨f+z.val, by simp [hf,hz], rfl⟩
    have hfix (x : V) : f (t (z.val x)) = z.val x := by
      have hx : z.val x ∈ f.range := by
        rw [heq]
        refine ⟨e x, ?_⟩
        rw [LinearMap.add_apply, fe, hze, zero_add]
      obtain ⟨y,hy⟩ := hx
      rw [← hy, hft]
    have hmem : t ∘ₗ z.val ∈ U e := by
      apply (span_maps ρ ρ e _).mpr
      simp [hz, hze, ht]
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    rw [hL]
    exact LinearMap.ext hfix
  have inj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (hdim e he het) (LinearMap.finrank_le_finrank_of_surjective surj))).mpr surj
  have hem : e ∈ U e := Submodule.subset_span ⟨het,he⟩
  have hz : L ⟨e,hem⟩ = 0 := by
    apply Subtype.ext
    rw [hL]
    exact LinearMap.ext fe
  have he0 : e = 0 := congrArg Subtype.val (inj (hz.trans (map_zero L).symm))
  refine ⟨f, ?_, hf⟩
  intro x y hxy
  have heq (v : V) : v = t (f v) := sub_eq_zero.mp (show e v = 0 by rw [he0]; rfl)
  exact (heq x).trans ((congrArg t hxy).trans (heq y).symm)

end Linear

/-- Compare solution spaces of linear intertwining equations on each
equivariant projector in the source. Only interior degrees are needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j)),
    (∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j → Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      (act j σ x : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p)) →
    ∀ i : ℕ, 2 ≤ i → i < n.choose 2 →
  let V := (H n (i-1) ⊗[ℚ] H n (i+1))
  let W := (H n i ⊗[ℚ] H n i)
  let ρ := fun σ => TensorProduct.map (act (i-1) σ) (act (i+1) σ)
  let τ := fun σ => TensorProduct.map (act i σ) (act i σ)
  ∀ e : V →ₗ[ℚ] V, (∀ x, e (e x) = e x) → (∀ g x, e (ρ g x) = ρ g (e x)) →
    Module.finrank ℚ (Submodule.span ℚ {u : V →ₗ[ℚ] V |
      (∀ g x, u (ρ g x) = ρ g (u x)) ∧ ∀ x, u (e x) = u x}) ≤
    Module.finrank ℚ (Submodule.span ℚ {u : V →ₗ[ℚ] W |
      (∀ g x, u (ρ g x) = τ g (u x)) ∧ ∀ x, u (e x) = u x})

lemma degree_test {n : ℕ} (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j))
    (ha : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j → Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      (act j σ x : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p)) (i : ℕ) :
  let V := (H n (i-1) ⊗[ℚ] H n (i+1))
  let W := (H n i ⊗[ℚ] H n i)
  let ρ := fun σ => TensorProduct.map (act (i-1) σ) (act (i+1) σ)
  let τ := fun σ => TensorProduct.map (act i σ) (act i σ)
  (∃ f : V →ₗ[ℚ] W, Function.Injective f ∧ ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f) ↔
  ∀ e : V →ₗ[ℚ] V, (∀ x, e (e x) = e x) → (∀ g x, e (ρ g x) = ρ g (e x)) →
    Module.finrank ℚ (Submodule.span ℚ {u : V →ₗ[ℚ] V |
      (∀ g x, u (ρ g x) = ρ g (u x)) ∧ ∀ x, u (e x) = u x}) ≤
    Module.finrank ℚ (Submodule.span ℚ {u : V →ₗ[ℚ] W |
      (∀ g x, u (ρ g x) = τ g (u x)) ∧ ∀ x, u (e x) = u x}) := by
  intro V W ρ τ
  have hmul (j : ℕ) (g h : Equiv.Perm (Fin n)) :
      act j (g*h) = act j g ∘ₗ act j h := by
    apply LinearMap.ext
    intro x
    obtain ⟨p,hp,he⟩ := x.property
    have hp' : p.IsHomogeneous j := hp
    have hh := ha j h x p hp he
    apply Subtype.ext
    rw [LinearMap.comp_apply, ha j (g*h) x p hp he,
      ha j g (act j h x) (rename h p) hp'.rename_isHomogeneous hh.symm, rename_rename]
    rfl
  have hone (j : ℕ) : act j 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨p,hp,he⟩ := x.property
    apply Subtype.ext
    rw [ha j 1 x p hp he]
    change Ideal.Quotient.mk (I n) (rename id p) = (x : Coinv n)
    rw [rename_id]
    exact he
  have hr (g h : Equiv.Perm (Fin n)) (x : V) : ρ (g*h) x = ρ g (ρ h x) := by
    unfold ρ
    rw [hmul, hmul, TensorProduct.map_comp, LinearMap.comp_apply]
  have hs (g h : Equiv.Perm (Fin n)) (x : W) : τ (g*h) x = τ g (τ h x) := by
    unfold τ
    rw [hmul, TensorProduct.map_comp, LinearMap.comp_apply]
  have hs1 (x : W) : τ 1 x = x := by
    unfold τ
    rw [hone, TensorProduct.map_id, LinearMap.id_apply]
  let _ := finite_piece n (i-1)
  let _ := finite_piece n (i+1)
  let _ := finite_piece n i
  refine Iff.trans ?_ (projector_test (G := Equiv.Perm (Fin n)) (V := V) (W := W)
    ρ τ hr hs hs1)
  exact ⟨fun ⟨f,hi,hf⟩ => ⟨f,hi,fun g x => LinearMap.congr_fun (hf g) x⟩,
    fun ⟨f,hi,hf⟩ => ⟨f,hi,fun g => LinearMap.ext (hf g)⟩⟩

theorem main : H1 → H2 → OMA.R_arxiv_2205_05408_R1.H2 := by
  intro high low n hn act ha i hi
  by_cases h : i < n.choose 2
  · exact (degree_test act ha i).mpr (low n hn act ha i hi h)
  · have hz := high n (i+1) (by omega)
    have zero (x : H n (i-1) ⊗[ℚ] H n (i+1)) : x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul u v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx,hy,add_zero]
    exact ⟨0, fun x y _ => (zero x).trans (zero y).symm, by simp⟩

theorem exact_test : OMA.R_arxiv_2205_05408_R1.H2 ↔ H2 := by
  refine ⟨?_, main cutoff⟩
  intro h n hn act ha i hi _
  exact (degree_test act ha i).mp (h n hn act ha i hi)

end OMA.R_arxiv_2205_05408_R1_H2_R1
