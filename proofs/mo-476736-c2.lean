import OMAStatements.S_mo_476736_c2

open OMA.S_mo_476736_c2
open scoped Classical

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by fin_cases c; exact Or.inl rfl; exact Or.inr rfl

/-! ### Helper lemmas for subspaces, Grassmannian counting, and `k`-spanning sets -/

private lemma kSpanning_iff_hyperplane {n p k : ℕ} [Fact p.Prime]
    (hk1 : 1 ≤ k) (_hkn : k ≤ n) (S : Finset (Fin n → ZMod p)) :
    KSpanning n p k S ↔
      ∀ W : Submodule (ZMod p) (Fin n → ZMod p), Module.finrank (ZMod p) W = k →
      ∀ H : Submodule (ZMod p) (Fin n → ZMod p), H ≤ W → Module.finrank (ZMod p) H = k - 1 →
        ∃ v ∈ S, v ∈ W ∧ v ∉ H := by
  constructor
  · intro hS W hW H _ hH
    obtain ⟨v, hvS, hspan⟩ := hS W hW
    by_contra hall
    push Not at hall
    have hle : W ≤ H := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall (v i) (hvS i) (by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩)
    have hfr := Submodule.finrank_mono hle
    omega
  · intro hhyp W hW
    let T : Finset (Fin n → ZMod p) := S.filter (· ∈ W)
    let U : Submodule (ZMod p) (Fin n → ZMod p) := Submodule.span (ZMod p) (T : Set (Fin n → ZMod p))
    have hUW : U ≤ W := by
      rw [Submodule.span_le]
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    have hUeq : U = W := by
      by_contra hne
      have hlt : Module.finrank (ZMod p) U < k := by
        rw [← hW]
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUW hne)
      -- Extend U ≤ W to a (k - 1)-dimensional submodule H ≤ W
      have hexH : ∃ H : Submodule (ZMod p) (Fin n → ZMod p), U ≤ H ∧ H ≤ W ∧
          Module.finrank (ZMod p) H = k - 1 := by
        let U' : Submodule (ZMod p) W := U.comap W.subtype
        have hU'fr : Module.finrank (ZMod p) U' = Module.finrank (ZMod p) U := by
          have : U'.map W.subtype = U := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype]
            exact inf_eq_right.mpr hUW
          rw [← this]
          exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective U').finrank_eq
        obtain ⟨K, hK⟩ := Submodule.exists_isCompl U'
        have hKfr : Module.finrank (ZMod p) K = k - Module.finrank (ZMod p) U := by
          have := Submodule.finrank_sup_add_finrank_inf_eq U' K
          rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU'fr] at this
          have hWf : Module.finrank (ZMod p) W = k := hW
          omega
        let d := (k - 1) - Module.finrank (ZMod p) U
        have hd : d ≤ Module.finrank (ZMod p) K := by omega
        let bK := Module.finBasis (ZMod p) K
        let K' : Submodule (ZMod p) W :=
          Submodule.span (ZMod p) (Set.range (fun i : Fin d => (bK (Fin.castLE hd i) : W)))
        have hK'ind : LinearIndependent (ZMod p) (fun i : Fin d => (bK (Fin.castLE hd i) : W)) := by
          have h1 := bK.linearIndependent.comp (Fin.castLE hd) (Fin.castLE_injective hd)
          exact h1.map' K.subtype (Submodule.ker_subtype K)
        have hK'fr : Module.finrank (ZMod p) K' = d := by
          rw [finrank_span_eq_card hK'ind, Fintype.card_fin]
        have hK'le : K' ≤ K := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact (bK (Fin.castLE hd i)).2
        have hinf : U' ⊓ K' = ⊥ := le_bot_iff.mp (le_trans (inf_le_inf_left U' hK'le) hK.inf_eq_bot.le)
        let H' : Submodule (ZMod p) W := U' ⊔ K'
        let H : Submodule (ZMod p) (Fin n → ZMod p) := H'.map W.subtype
        refine ⟨H, ?_, Submodule.map_subtype_le W H', ?_⟩
        · intro x hx
          exact ⟨⟨x, hUW hx⟩, Submodule.mem_sup_left hx, rfl⟩
        · have heqH : Module.finrank (ZMod p) H = Module.finrank (ZMod p) H' :=
            (Submodule.equivMapOfInjective W.subtype Subtype.val_injective H').finrank_eq.symm
          have := Submodule.finrank_sup_add_finrank_inf_eq U' K'
          rw [hinf, finrank_bot, add_zero, hU'fr, hK'fr] at this
          dsimp only [H'] at heqH; omega
      obtain ⟨H, hUH, hHW, hHfr⟩ := hexH
      obtain ⟨v, hvS, hvW, hvH⟩ := hhyp W hW H hHW hHfr
      exact hvH (hUH (Submodule.subset_span (Finset.mem_filter.mpr ⟨hvS, hvW⟩)))
    -- Extract a basis of W from T
    obtain ⟨s, hsT, hsp, hind⟩ := exists_linearIndependent (ZMod p) (T : Set (Fin n → ZMod p))
    have hs_fin : s.Finite := T.finite_toSet.subset hsT
    let sf : Finset (Fin n → ZMod p) := hs_fin.toFinset
    have hcard : sf.card = k := by
      have hspW : Submodule.span (ZMod p) (s : Set (Fin n → ZMod p)) = W := by
        rw [hsp]; exact hUeq
      have hfr := finrank_span_eq_card hind
      rw [Subtype.range_coe] at hfr
      have heq : Module.finrank (ZMod p) (Submodule.span (ZMod p) s) = k := by
        rw [hspW]; exact hW
      have : Fintype.card s = sf.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, hs_fin.mem_toFinset.mpr hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, hs_fin.mem_toFinset.mp hx⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [← this, ← hfr, heq]
    let e : Fin k ≃ sf := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    refine ⟨fun i => (e i).1, fun i => ?_, ?_⟩
    · have hm : (e i).1 ∈ s := hs_fin.mem_toFinset.mp (e i).2
      exact (Finset.mem_filter.mp (hsT hm)).1
    · have hrg : Set.range (fun i => (e i).1) = s := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; exact hs_fin.mem_toFinset.mp (e i).2
        · intro hx
          refine ⟨e.symm ⟨x, hs_fin.mem_toFinset.mpr hx⟩, ?_⟩
          simp
      rw [hrg, hsp]; exact hUeq

private lemma card_linIndep_fin (n p k : ℕ) [Fact p.Prime] :
    Nat.card {v : Fin k → (Fin n → ZMod p) // LinearIndependent (ZMod p) v} =
      ∏ i ∈ Finset.range k, (p ^ n - p ^ i) := by
  induction k with
  | zero =>
    have : Unique {v : Fin 0 → (Fin n → ZMod p) // LinearIndependent (ZMod p) v} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Fiber over v : Fin k → V linearly independent has size p^n - p^k
    let Base := {v : Fin k → (Fin n → ZMod p) // LinearIndependent (ZMod p) v}
    let Tot := {v : Fin (k + 1) → (Fin n → ZMod p) // LinearIndependent (ZMod p) v}
    have hsplit : Tot ≃ Σ b : Base, {x : Fin n → ZMod p // x ∉ Submodule.span (ZMod p) (Set.range b.1)} :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨⟨v ∘ Fin.castSucc, hv.comp _ (Fin.castSucc_injective k)⟩,
           ⟨v (Fin.last k), fun hmem => by
              have hnot : v (Fin.last k) ∉ Submodule.span (ZMod p) (v '' {j | j ≠ Fin.last k}) :=
                hv.notMem_span_image (by simp)
              have hsub : Submodule.span (ZMod p) (Set.range (v ∘ Fin.castSucc)) ≤
                  Submodule.span (ZMod p) (v '' {j | j ≠ Fin.last k}) := by
                apply Submodule.span_mono
                rintro _ ⟨i, rfl⟩
                exact ⟨i.castSucc, Fin.castSucc_ne_last i, rfl⟩
              exact hnot (hsub hmem)⟩⟩
        invFun := fun ⟨⟨v, hv⟩, ⟨x, hx⟩⟩ =>
          ⟨Fin.snoc v x, by
            rw [Fintype.linearIndependent_iff] at hv ⊢
            intro g hg
            have hsum : ∑ i : Fin k, g i.castSucc • v i + g (Fin.last k) • x = 0 := by
              rw [Fin.sum_univ_castSucc] at hg
              simpa [Fin.snoc_castSucc, Fin.snoc_last] using hg
            have hg_last : g (Fin.last k) = 0 := by
              by_contra hne
              apply hx
              have : x = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by
                have h1 : g (Fin.last k) • x = -∑ i : Fin k, g i.castSucc • v i :=
                  eq_neg_of_add_eq_zero_right hsum
                calc x = (g (Fin.last k))⁻¹ • (g (Fin.last k) • x) := by
                      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                  _ = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by
                      rw [h1, smul_neg, neg_smul]
              rw [this]
              exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
            rw [hg_last, zero_smul, add_zero] at hsum
            have hv0 := hv (fun i => g i.castSucc) hsum
            intro i
            cases i using Fin.lastCases with
            | last => exact hg_last
            | cast j => exact hv0 j⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨v, _⟩, ⟨x, _⟩⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    have hfib : ∀ b : Base,
        Nat.card {x : Fin n → ZMod p // x ∉ Submodule.span (ZMod p) (Set.range b.1)} =
          p ^ n - p ^ k := by
      intro ⟨v, hv⟩
      have hsp_card : Nat.card (Submodule.span (ZMod p) (Set.range v)) = p ^ k := by
        have hfr : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) = k := by
          rw [finrank_span_eq_card hv, Fintype.card_fin]
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), hfr]
        simp [Nat.card_eq_fintype_card, ZMod.card]
      have hV_card : Nat.card (Fin n → ZMod p) = p ^ n := by
        simp [Nat.card_eq_fintype_card, ZMod.card]
      let S := Submodule.span (ZMod p) (Set.range v)
      have hsum : Nat.card {x : Fin n → ZMod p // x ∉ S} + Nat.card S = Nat.card (Fin n → ZMod p) := by
        rw [show Nat.card {x : Fin n → ZMod p // x ∉ S} + Nat.card S = Nat.card ({x : Fin n → ZMod p // x ∉ S} ⊕ S) from Nat.card_sum.symm]
        exact Nat.card_congr
          { toFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
            invFun := fun x => if hx : x ∈ S then Sum.inr ⟨x, hx⟩ else Sum.inl ⟨x, hx⟩
            left_inv := fun s => by rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx]
            right_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx] }
      have hsum' : Nat.card {x : Fin n → ZMod p // x ∉ S} + p ^ k = p ^ n := by
        rw [show Nat.card S = p ^ k from hsp_card, hV_card] at hsum; exact hsum
      have : Nat.card {x : Fin n → ZMod p // x ∉ Submodule.span (ZMod p) (Set.range v)} = p ^ n - p ^ k := by
        dsimp only [S] at hsum'; omega
      exact this
    rw [Nat.card_congr hsplit, Nat.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card]

private lemma grassmannian_mul_eq (n p k : ℕ) [Fact p.Prime] (_hkn : k ≤ n) :
    grassmannian n p k * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) =
      ∏ i ∈ Finset.range k, (p ^ n - p ^ i) := by
  rw [← card_linIndep_fin n p k, ← card_linIndep_fin k p k]
  let Gr := {W : Submodule (ZMod p) (Fin n → ZMod p) // Module.finrank (ZMod p) W = k}
  let Tot := {v : Fin k → (Fin n → ZMod p) // LinearIndependent (ZMod p) v}
  let GLk := {v : Fin k → (Fin k → ZMod p) // LinearIndependent (ZMod p) v}
  have heq : Tot ≃ Σ W : Gr, {v : Fin k → W.1 // LinearIndependent (ZMod p) v} :=
    { toFun := fun ⟨v, hv⟩ =>
        let W : Submodule (ZMod p) (Fin n → ZMod p) := Submodule.span (ZMod p) (Set.range v)
        have hW : Module.finrank (ZMod p) W = k := by
          rw [finrank_span_eq_card hv, Fintype.card_fin]
        ⟨⟨W, hW⟩, ⟨fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, by
          rw [Fintype.linearIndependent_iff] at hv ⊢
          intro g hg
          apply hv g
          have := congrArg Subtype.val hg
          simpa using this⟩⟩
      invFun := fun ⟨⟨W, hW⟩, ⟨v, hv⟩⟩ =>
        ⟨fun i => (v i).1, hv.map' W.subtype (Submodule.ker_subtype W)⟩
      left_inv := fun ⟨v, _⟩ => rfl
      right_inv := fun ⟨⟨W, hW⟩, ⟨v, hv⟩⟩ => by
        have hsp : Submodule.span (ZMod p) (Set.range fun i => (v i).1) = W := by
          have hv' : LinearIndependent (ZMod p) (fun i => (v i).1) :=
            hv.map' W.subtype (Submodule.ker_subtype W)
          refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (v i).2
          · rw [finrank_span_eq_card hv', Fintype.card_fin, hW]
        refine Sigma.ext (Subtype.ext hsp) ?_
        have hpred : ∀ (W₁ W₂ : Submodule (ZMod p) (Fin n → ZMod p)) (heq : W₁ = W₂)
            (h₁ : Module.finrank (ZMod p) W₁ = k) (h₂ : Module.finrank (ZMod p) W₂ = k)
            (f₁ : Fin k → W₁) (f₂ : Fin k → W₂) (hf₁ : LinearIndependent (ZMod p) f₁)
            (hf₂ : LinearIndependent (ZMod p) f₂),
            (∀ i, (f₁ i).1 = (f₂ i).1) →
            HEq (⟨f₁, hf₁⟩ : {w : Fin k → W₁ // LinearIndependent (ZMod p) w})
                (⟨f₂, hf₂⟩ : {w : Fin k → W₂ // LinearIndependent (ZMod p) w}) := by
          intro W₁ W₂ heq; subst heq; intro h₁ h₂ f₁ f₂ hf₁ hf₂ hf
          exact heq_of_eq (Subtype.ext (funext fun i => Subtype.ext (hf i)))
        exact hpred _ _ hsp (by rw [hsp]; exact hW) hW _ _ _ _ (fun _ => rfl) }
  have hfib : ∀ W : Gr,
      Nat.card {v : Fin k → W.1 // LinearIndependent (ZMod p) v} = Nat.card GLk := by
    intro ⟨W, hW⟩
    let e : W ≃ₗ[ZMod p] (Fin k → ZMod p) :=
      (Module.finBasis (ZMod p) W).equivFun.trans
        (LinearEquiv.piCongrLeft' (ZMod p) (fun _ => ZMod p)
          (Fintype.equivFinOfCardEq (by simp [hW])))
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨fun i => e (v i), hv.map' e.toLinearMap e.ker⟩
        invFun := fun ⟨v, hv⟩ => ⟨fun i => e.symm (v i), hv.map' e.symm.toLinearMap e.symm.ker⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => e.symm_apply_apply _)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => e.apply_symm_apply _) }
  unfold grassmannian
  rw [Nat.card_congr heq, Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact congrArg₂ (· * ·) (Fintype.card_congr (Equiv.refl _)) (Fintype.card_congr (Equiv.refl _))

private lemma grassmannian_bounds (n p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    p ^ (k * (n - k)) ≤ grassmannian n p k ∧
    grassmannian n p k ≤ p ^ (k * (n - k + 1)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmul := grassmannian_mul_eq n p k hkn
  have hden_pos : 0 < ∏ i ∈ Finset.range k, (p ^ k - p ^ i) := by
    refine Finset.prod_pos fun i hi => ?_
    rw [Finset.mem_range] at hi
    have : p ^ i < p ^ k := Nat.pow_lt_pow_right (by omega) hi
    omega
  constructor
  · have hstep : ∀ i ∈ Finset.range k, p ^ (n - k) * (p ^ k - p ^ i) ≤ p ^ n - p ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mul_sub, ← Nat.pow_add, show n - k + k = n by omega, ← Nat.pow_add]
      exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by omega) (by omega)) _
    have hprod : p ^ (k * (n - k)) * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) ≤
        ∏ i ∈ Finset.range k, (p ^ n - p ^ i) := by
      calc p ^ (k * (n - k)) * (∏ i ∈ Finset.range k, (p ^ k - p ^ i))
          = (∏ _i ∈ Finset.range k, p ^ (n - k)) * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (n - k) k, mul_comm]
        _ = ∏ i ∈ Finset.range k, (p ^ (n - k) * (p ^ k - p ^ i)) := Finset.prod_mul_distrib.symm
        _ ≤ ∏ i ∈ Finset.range k, (p ^ n - p ^ i) :=
            Finset.prod_le_prod' fun i hi => hstep i hi
    exact Nat.le_of_mul_le_mul_right (by rwa [hmul]) hden_pos
  · have hstep : ∀ i ∈ Finset.range k, p ^ n - p ^ i ≤ p ^ (n - k + 1) * (p ^ k - p ^ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : p ^ (k - 1) ≤ p ^ k - p ^ i := by
        have : p ^ i ≤ p ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : p ^ (k - 1) + p ^ (k - 1) ≤ p ^ k := by
          calc p ^ (k - 1) + p ^ (k - 1) = 2 * p ^ (k - 1) := by ring
            _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ hp2
            _ = p ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
        omega
      calc p ^ n - p ^ i ≤ p ^ n := Nat.sub_le _ _
        _ = p ^ (n - k + 1) * p ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ p ^ (n - k + 1) * (p ^ k - p ^ i) := Nat.mul_le_mul_left _ h1
    have hprod : ∏ i ∈ Finset.range k, (p ^ n - p ^ i) ≤
        p ^ (k * (n - k + 1)) * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) := by
      calc ∏ i ∈ Finset.range k, (p ^ n - p ^ i)
          ≤ ∏ i ∈ Finset.range k, (p ^ (n - k + 1) * (p ^ k - p ^ i)) :=
            Finset.prod_le_prod' fun i hi => hstep i hi
        _ = (∏ _i ∈ Finset.range k, p ^ (n - k + 1)) * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) :=
            Finset.prod_mul_distrib
        _ = p ^ (k * (n - k + 1)) * (∏ i ∈ Finset.range k, (p ^ k - p ^ i)) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (n - k + 1) k]
    exact Nat.le_of_mul_le_mul_right (by rwa [hmul]) hden_pos

private lemma exists_kSpanning (n p k : ℕ) [Fact p.Prime] :
    ∃ S : Finset (Fin n → ZMod p), KSpanning n p k S := by
  refine ⟨Finset.univ, fun W hW => ?_⟩
  let b := Module.finBasis (ZMod p) W
  let e : Fin k ≃ Fin (Module.finrank (ZMod p) W) := finCongr hW.symm
  refine ⟨fun i => (b (e i)).1, fun _ => Finset.mem_univ _, ?_⟩
  have hrg : Set.range (fun i => (b (e i)).1) = Set.range (fun j => (b j).1) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by simp⟩
  rw [hrg]
  have hsp : Submodule.span (ZMod p) (Set.range fun j => (b j).1) =
      (Submodule.span (ZMod p) (Set.range b)).map W.subtype := by
    rw [Submodule.map_span]; congr 1; ext x; simp
  rw [hsp, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private lemma C_mem (n p k : ℕ) [Fact p.Prime] :
    ∃ S : Finset (Fin n → ZMod p), KSpanning n p k S ∧ S.card = C n p k := by
  have hne : {c : ℕ | ∃ S, KSpanning n p k S ∧ S.card = c}.Nonempty := by
    obtain ⟨S, hS⟩ := exists_kSpanning n p k
    exact ⟨S.card, S, hS, rfl⟩
  exact Nat.sInf_mem hne

private lemma C_le_of_kSpanning {n p k : ℕ} {S : Finset (Fin n → ZMod p)}
    (hS : KSpanning n p k S) : C n p k ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

private lemma kSpanning_lower_choose (n p k : ℕ) [Fact p.Prime] (_hk1 : 1 ≤ k) (_hkn : k ≤ n) :
    grassmannian n p k ≤ Nat.choose (C n p k) k := by
  obtain ⟨S, hS, hScard⟩ := C_mem n p k
  rw [← hScard]
  let Gr := Finset.univ.filter (fun W : Submodule (ZMod p) (Fin n → ZMod p) =>
    Module.finrank (ZMod p) W = k)
  let Sub := S.powersetCard k
  have hsub_map : ∀ W ∈ Gr, ∃ T ∈ Sub, Submodule.span (ZMod p) (T : Set (Fin n → ZMod p)) = W := by
    intro W hW
    rw [Finset.mem_filter] at hW
    obtain ⟨v, hvS, hsp⟩ := hS W hW.2
    have hind : LinearIndependent (ZMod p) v := by
      have : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) = k := by
        rw [hsp]; exact hW.2
      exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact this.symm)
    let T : Finset (Fin n → ZMod p) := Finset.univ.image v
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective _ hind.injective, Finset.card_fin]
    have hTS : T ⊆ S := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hvS i
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩, ?_⟩
    rw [show (T : Set (Fin n → ZMod p)) = Set.range v by simp [T]]
    exact hsp
  have hle : Gr.card ≤ Sub.card := by
    refine Finset.card_le_card_of_surjOn (fun T : Finset (Fin n → ZMod p) =>
      Submodule.span (ZMod p) (T : Set (Fin n → ZMod p))) ?_
    intro W hW
    obtain ⟨T, hT, heq⟩ := hsub_map W hW
    exact ⟨T, hT, heq⟩
  rw [Finset.card_powersetCard] at hle
  have hGr_eq : Gr.card = grassmannian n p k := by
    unfold grassmannian
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨W, hW⟩ => ⟨W, (Finset.mem_filter.mp hW).2⟩
        invFun := fun ⟨W, hW⟩ => ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  omega

private lemma choose_le_mul_e_div_pow (m k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose m k : ℝ) ≤ ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hfact_le : ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (by positivity) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem
    exact le_trans hterm hsum
  have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hkf_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_fact : (1 : ℝ) / (Nat.factorial k : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [hexpk] at hfact_le
    rw [div_pow, div_le_div_iff₀ hkf_pos (pow_pos hk_pos k)]
    rw [div_le_iff₀ hkf_pos] at hfact_le
    linarith
  have hch_mul : (Nat.choose m k * Nat.factorial k : ℕ) ≤ m ^ k := by
    have h := Nat.descFactorial_le_pow m k
    rwa [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
  have hch_r : (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    rw [le_div_iff₀ hkf_pos]
    exact_mod_cast (by
      have := Nat.descFactorial_le_pow m k
      rwa [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at this)
  calc (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k * ((1 : ℝ) / (Nat.factorial k : ℝ)) := by
        simpa [div_eq_mul_inv] using hch_r
    _ ≤ (m : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by rw [← mul_pow]; ring

private lemma projLowWeight_kSpanning (n p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ S : Finset (Fin n → ZMod p),
      KSpanning n p k S ∧
      S.card = ∑ j ∈ Finset.Icc 1 (n - k + 1), Nat.choose n j * (p - 1) ^ (j - 1) := by
  let isNorm : (Fin n → ZMod p) → Prop := fun v =>
    ∃ i : Fin n, v i = 1 ∧ ∀ j : Fin n, j < i → v j = 0
  let suppCard : (Fin n → ZMod p) → ℕ := fun v => (Finset.univ.filter (fun i => v i ≠ 0)).card
  let S : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun v => isNorm v ∧ suppCard v ≤ n - k + 1)
  refine ⟨S, ?_, ?_⟩
  · -- Prove S is k-spanning!
    intro W hW
    -- Restrict the n coordinate functionals to W: they span Dual (ZMod p) W
    let φ : Fin n → Module.Dual (ZMod p) W := fun i => (LinearMap.proj i).comp W.subtype
    have hspan_dual : Submodule.span (ZMod p) (Set.range φ) = ⊤ := by
      -- Since W is finite-dimensional, check that any w ∈ W killed by all φ i is 0
      by_contra hne
      have hlt : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range φ)) <
          Module.finrank (ZMod p) (Module.Dual (ZMod p) W) :=
        (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (finrank_top _ _)
      let U := Submodule.span (ZMod p) (Set.range φ)
      -- Existence of nonzero w ∈ W with f w = 0 for all f ∈ U
      let evalMap : W →ₗ[ZMod p] Module.Dual (ZMod p) U :=
        { toFun := fun w =>
            { toFun := fun f => f.1 w
              map_add' := fun f g => rfl
              map_smul' := fun c f => rfl }
          map_add' := fun w₁ w₂ => by ext f; exact map_add f.1 w₁ w₂
          map_smul' := fun c w => by ext f; exact map_smul f.1 c w }
      have hdim_lt : Module.finrank (ZMod p) (Module.Dual (ZMod p) U) < Module.finrank (ZMod p) W := by
        rw [Subspace.dual_finrank_eq] at hlt ⊢; exact hlt
      have hnot_inj : ¬ Function.Injective evalMap := fun hinj =>
        not_lt.mpr (LinearMap.finrank_le_finrank_of_injective hinj) hdim_lt
      have hker_ne : LinearMap.ker evalMap ≠ ⊥ := fun h => hnot_inj (LinearMap.ker_eq_bot.mp h)
      obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      apply hw_ne; ext i
      have := congrArg (fun f : Module.Dual (ZMod p) U => f ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩) hw_ker
      simpa [evalMap, φ] using this
    -- Extract k linearly independent coordinate functionals φ (idx r)
    obtain ⟨s, hs, hsp, hind⟩ := exists_linearIndependent (ZMod p) (Set.range φ)
    have hsp_top : Submodule.span (ZMod p) s = ⊤ := hsp.trans hspan_dual
    have hs_fin : s.Finite := (Set.finite_range φ).subset hs
    let _ : Fintype s := hs_fin.fintype
    have hcard_s : hs_fin.toFinset.card = k := by
      have h1 := finrank_span_eq_card hind
      rw [Subtype.range_coe, hsp_top, finrank_top, Subspace.dual_finrank_eq, hW] at h1
      have h2 : Fintype.card s = hs_fin.toFinset.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, hs_fin.mem_toFinset.mpr hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, hs_fin.mem_toFinset.mp hx⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [← h2, ← h1]
    let e_s : Fin k ≃ hs_fin.toFinset :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_s])).symm
    let idx : Fin k → Fin n := fun r => Classical.choose (hs (hs_fin.mem_toFinset.mp (e_s r).2))
    have hidx_eq : ∀ r : Fin k, φ (idx r) = (e_s r).1 :=
      fun r => Classical.choose_spec (hs (hs_fin.mem_toFinset.mp (e_s r).2))
    have hidx_inj : Function.Injective idx := by
      intro r₁ r₂ h
      have : (e_s r₁).1 = (e_s r₂).1 := by rw [← hidx_eq r₁, ← hidx_eq r₂, h]
      exact e_s.injective (Subtype.ext this)
    -- Map π : W →ₗ (Fin k → ZMod p) sending w ↦ fun r => w.1 (idx r) is surjective hence bijective!
    let π : W →ₗ[ZMod p] (Fin k → ZMod p) :=
      { toFun := fun w r => w.1 (idx r)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπ_inj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hkill : ∀ f : Module.Dual (ZMod p) W, f w = 0 := by
        intro f
        have hmem : f ∈ Submodule.span (ZMod p) s := by rw [hsp_top]; trivial
        induction hmem using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨r, hr⟩ : ∃ r : Fin k, (e_s r).1 = g :=
            ⟨e_s.symm ⟨g, hs_fin.mem_toFinset.mpr hg⟩, by simp⟩
          rw [← hr, ← hidx_eq r]
          exact congrFun hw r
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | smul c _ _ ih => simp [ih]
      by_contra hw_ne
      have hw_ne' : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne'
      exact hi (hkill ((LinearMap.proj i).comp W.subtype))
    have hπ_bij : Function.Bijective π :=
      ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hW, Module.finrank_fin_fun])).mp hπ_inj⟩
    let πe : W ≃ₗ[ZMod p] (Fin k → ZMod p) := LinearEquiv.ofBijective π hπ_bij
    -- Dual basis vectors u r := πe.symm (Pi.single r 1), normalized to v r ∈ S
    let u : Fin k → W := fun r => πe.symm (Pi.single r 1)
    have hu_coord : ∀ r t : Fin k, (u r).1 (idx t) = if t = r then 1 else 0 := by
      intro r t
      have := congrFun (πe.apply_symm_apply (Pi.single r (1 : ZMod p))) t
      simp only [πe, π, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this, Pi.single_apply]
    have hu_ne : ∀ r : Fin k, (u r).1 ≠ 0 := by
      intro r h0; have := hu_coord r r; simp [h0] at this
    -- Normalize each nonzero vector by dividing by its first nonzero coordinate
    let firstIdx : ∀ (x : Fin n → ZMod p), x ≠ 0 → Fin n := fun x hx =>
      Finset.min' (Finset.univ.filter (fun i => x i ≠ 0))
        (by obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    let normVec : (Fin n → ZMod p) → (Fin n → ZMod p) := fun x =>
      if hx : x = 0 then 0 else (x (firstIdx x hx))⁻¹ • x
    have hnorm_mem : ∀ r : Fin k, normVec (u r).1 ∈ S := by
      intro r
      have hr := hu_ne r
      let i0 := firstIdx (u r).1 hr
      have hi0_ne : (u r).1 i0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i => (u r).1 i ≠ 0)) _)).2
      have hsc_ne : ((u r).1 i0)⁻¹ ≠ 0 := inv_ne_zero hi0_ne
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · refine ⟨i0, ?_, ?_⟩
        · simp [normVec, hr, i0, inv_mul_cancel₀ hi0_ne]
        · intro j hj
          have h0 : (u r).1 j = 0 := by
            by_contra hjn
            exact not_lt.mpr (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩)) hj
          simp [normVec, hr, h0]
      · -- Support is disjoint from (univ.erase r).image idx (size k - 1)!
        let zeros : Finset (Fin n) := (Finset.univ.erase r).image idx
        have hzero_card : zeros.card = k - 1 := by
          rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_fin]
        have hdisj : Disjoint (Finset.univ.filter (fun i => normVec (u r).1 i ≠ 0)) zeros := by
          rw [Finset.disjoint_left]
          intro i hi hiz
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hiz
          have htne : t ≠ r := Finset.ne_of_mem_erase ht
          have hval : normVec (u r).1 (idx t) = 0 := by
            simp [normVec, hr, hu_coord r t, htne]
          exact (Finset.mem_filter.mp hi).2 hval
        have hle := Finset.card_le_univ (Finset.univ.filter (fun i => normVec (u r).1 i ≠ 0) ∪ zeros)
        rw [Finset.card_union_of_disjoint hdisj, hzero_card, Fintype.card_fin] at hle
        dsimp only [suppCard]; omega
    refine ⟨fun r => normVec (u r).1, hnorm_mem, ?_⟩
    have hsp_eq : Submodule.span (ZMod p) (Set.range (fun r => normVec (u r).1)) =
        Submodule.span (ZMod p) (Set.range (fun r => (u r).1)) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
        have hr := hu_ne r; simp only [normVec, dif_neg hr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
        have hr := hu_ne r
        have hi0_ne : (u r).1 (firstIdx (u r).1 hr) ≠ 0 :=
          (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i => (u r).1 i ≠ 0)) _)).2
        have hrew : (u r).1 = ((u r).1 (firstIdx (u r).1 hr)) • normVec (u r).1 := by
          simp only [normVec, dif_neg hr, smul_smul, mul_inv_cancel₀ hi0_ne, one_smul]
        change (u r).1 ∈ Submodule.span (ZMod p) (Set.range fun r => normVec (u r).1)
        rw [hrew]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [hsp_eq]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact (u r).2
    · have hind_u : LinearIndependent (ZMod p) (fun r => (u r).1) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg t
        have := congrFun hg (idx t)
        simp [Finset.sum_apply, hu_coord] at this
        exact this
      rw [finrank_span_eq_card hind_u, Fintype.card_fin, hW]
  · -- Count |S| = ∑ j ∈ Icc 1 (n - k + 1), C(n, j) * (p - 1)^(j - 1)
    have hpart : S = (Finset.Icc 1 (n - k + 1)).biUnion
        (fun j => S.filter (fun v => suppCard v = j)) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hv
        have ⟨⟨i, hi1, _⟩, hle⟩ := (Finset.mem_filter.mp hv).2
        have hpos : 1 ≤ suppCard v := Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi1]; exact one_ne_zero⟩⟩
        exact ⟨suppCard v, ⟨hpos, hle⟩, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (n - k + 1) : Set ℕ)
        (fun j => S.filter (fun v => suppCard v = j)) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    -- Count normalized vectors of support size j: choose j-subset A, set min' A to 1, others ∈ (ZMod p)*
    -- Direct count by Finset.card_bij with powersetCard j × (j - 1 nonzero coords)
    have hcard_j : (S.filter (fun v => suppCard v = j)).card =
        Nat.choose n j * (p - 1) ^ (j - 1) := by
      rw [show (S.filter (fun v => suppCard v = j)) =
            (Finset.univ.powersetCard j).biUnion (fun A =>
              S.filter (fun v => Finset.univ.filter (fun i => v i ≠ 0) = A)) by
          ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, suppCard]
          constructor
          · rintro ⟨hvS, hcard⟩; exact ⟨_, hcard, hvS, rfl⟩
          · rintro ⟨A, hA, hvS, hEq⟩; exact ⟨hvS, by rw [hEq, hA]⟩]
      rw [Finset.card_biUnion (by
        intro A₁ _ A₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have heach : ∀ A ∈ Finset.univ.powersetCard j,
          (S.filter (fun v => Finset.univ.filter (fun i => v i ≠ 0) = A)).card = (p - 1) ^ (j - 1) := by
        intro A hA
        have hAcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        let i0 := A.min' hAne
        let rest := A.erase i0
        have hrest_card : rest.card = j - 1 := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem A hAne), hAcard]
        let nz := {x : ZMod p // x ≠ 0}
        have hnz_card : Fintype.card nz = p - 1 := by
          have : Fintype.card nz + 1 = Fintype.card (ZMod p) := by
            rw [← Fintype.card_option]
            exact Fintype.card_congr
              { toFun := fun o => match o with | none => 0 | some a => a.1
                invFun := fun x => if hx : x = 0 then none else some ⟨x, hx⟩
                left_inv := fun o => by cases o with | none => simp | some a => simp [a.2]
                right_inv := fun x => by by_cases hx : x = 0 <;> simp [hx] }
          rw [ZMod.card] at this; omega
        rw [← hrest_card, ← hnz_card, ← Fintype.card_coe rest, ← Fintype.card_fun, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨v, hv⟩ r =>
              have hsupp := (Finset.mem_filter.mp hv).2
              ⟨v r.1, by
                have hm : r.1 ∈ Finset.univ.filter (fun i => v i ≠ 0) := by
                  rw [hsupp]; exact Finset.mem_of_mem_erase r.2
                exact (Finset.mem_filter.mp hm).2⟩
            invFun := fun f =>
              let v : Fin n → ZMod p := fun i =>
                if i = i0 then 1 else if hi : i ∈ rest then (f ⟨i, hi⟩).1 else 0
              ⟨v, by
                have hsupp : Finset.univ.filter (fun i => v i ≠ 0) = A := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hi0 : i = i0
                  · subst hi0; simp only [v, ite_true, ne_eq, one_ne_zero, not_false_eq_true, true_iff]; exact Finset.min'_mem A hAne
                  · by_cases hr : i ∈ rest
                    · simp [v, hi0, hr, (f ⟨i, hr⟩).2, Finset.mem_of_mem_erase hr]
                    · simp [v, hi0, hr]; intro hA'
                      exact hr (Finset.mem_erase.mpr ⟨hi0, hA'⟩)
                have hnorm : isNorm v := ⟨i0, by simp [v], fun i hi => by
                  have hne0 : i ≠ i0 := ne_of_lt hi
                  have hnr : i ∉ rest := fun hr =>
                    not_lt.mpr (Finset.min'_le A i (Finset.mem_of_mem_erase hr)) hi
                  simp [v, hne0, hnr]⟩
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnorm, by
                    dsimp only [suppCard]; rw [hsupp, hAcard]; exact hj.2⟩, hsupp⟩⟩
            left_inv := fun ⟨v, hv⟩ => by
              apply Subtype.ext; funext i
              have ⟨hvS, hsupp⟩ := Finset.mem_filter.mp hv
              have ⟨⟨i1, hi1_eq, hi1_min⟩, _⟩ := (Finset.mem_filter.mp hvS).2
              have hi1_eq_i0 : i1 = i0 := by
                have hmem1 : i1 ∈ A := by
                  rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi1_eq]; exact one_ne_zero⟩
                refine le_antisymm ?_ (Finset.min'_le A i1 hmem1)
                by_contra hgt; push Not at hgt
                have hmem0 : i0 ∈ Finset.univ.filter (fun i => v i ≠ 0) := by
                  rw [hsupp]; exact Finset.min'_mem A hAne
                exact (Finset.mem_filter.mp hmem0).2 (hi1_min i0 hgt)
              by_cases hi0 : i = i0
              · subst hi0; simp [← hi1_eq_i0, hi1_eq]
              · by_cases hr : i ∈ rest
                · simp [hi0, hr]
                · have hnA : i ∉ A := fun hA' => hr (Finset.mem_erase.mpr ⟨hi0, hA'⟩)
                  have hvi0 : v i = 0 := by
                    by_contra hvn
                    have : i ∈ A := by rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩
                    exact hnA this
                  simp [hi0, hr, hvi0]
            right_inv := fun f => by
              funext ⟨i, hi⟩
              simp [Finset.ne_of_mem_erase hi, hi] }
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_fin, smul_eq_mul]
    exact hcard_j

private lemma sum_projLowWeight_eq (n p : ℕ) (hp : 2 ≤ p) :
    (∑ j ∈ Finset.Icc 1 n, Nat.choose n j * (p - 1) ^ (j - 1)) = (p ^ n - 1) / (p - 1) := by
  have hmul : (p - 1) * ∑ j ∈ Finset.Icc 1 n, Nat.choose n j * (p - 1) ^ (j - 1) = p ^ n - 1 := by
    rw [Finset.mul_sum]
    have h1 : ∀ j ∈ Finset.Icc 1 n,
        (p - 1) * (Nat.choose n j * (p - 1) ^ (j - 1)) = Nat.choose n j * (p - 1) ^ j := by
      intro j hj; rw [Finset.mem_Icc] at hj
      calc (p - 1) * (Nat.choose n j * (p - 1) ^ (j - 1))
          = Nat.choose n j * ((p - 1) * (p - 1) ^ (j - 1)) := by ring
        _ = Nat.choose n j * (p - 1) ^ j := by rw [← pow_succ', show j - 1 + 1 = j by omega]
    rw [Finset.sum_congr rfl h1]
    have hbin := add_pow (p - 1) 1 n
    rw [show p - 1 + 1 = p by omega] at hbin
    rw [Finset.sum_range_succ'] at hbin
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right] at hbin
    have hrange : (Finset.Icc 1 n) = (Finset.range n).image (· + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hrange, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hsum_eq : ∑ x ∈ Finset.range n, Nat.choose n (x + 1) * (p - 1) ^ (x + 1) =
        ∑ x ∈ Finset.range n, (p - 1) ^ (x + 1) * Nat.choose n (x + 1) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hsum' : ∑ x ∈ Finset.range n, (p - 1) ^ (x + 1) * Nat.choose n (x + 1) = p ^ n - 1 := by
      have h1 : (∑ x ∈ Finset.range n, (p - 1) ^ (x + 1) * Nat.choose n (x + 1)) + 1 = p ^ n := by
        simpa only [Nat.cast_id, one_mul] using hbin.symm
      omega
    rw [hsum_eq, hsum']
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

private lemma prob_upper_bound (n p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    C n p k ≤
      Nat.floor ((k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
        (p : ℝ) ^ (n - k + 1) / ((p : ℝ) - 1)) + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hpn_pos : 1 < p ^ n := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ p ^ n := Nat.pow_le_pow_left hp2 1 |>.trans (Nat.pow_le_pow_right (by omega) (by omega))
  let m : ℕ :=
    Nat.floor ((k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
      (p : ℝ) ^ (n - k + 1) / ((p : ℝ) - 1)) + 1
  have hm_gt : (k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
      (p : ℝ) ^ (n - k + 1) / ((p : ℝ) - 1) < (m : ℝ) := by
    dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
  let V0 := {x : Fin n → ZMod p // x ≠ 0}
  have hV0_card : Fintype.card V0 = p ^ n - 1 := by
    have : Fintype.card V0 + 1 = Fintype.card (Fin n → ZMod p) := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr
        { toFun := fun o => match o with | none => 0 | some a => a.1
          invFun := fun x => if hx : x = 0 then none else some ⟨x, hx⟩
          left_inv := fun o => by cases o with | none => simp | some a => simp [a.2]
          right_inv := fun x => by by_cases hx : x = 0 <;> simp [hx] }
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at this; omega
  let Pairs := Finset.univ.filter (fun P : Submodule (ZMod p) (Fin n → ZMod p) ×
      Submodule (ZMod p) (Fin n → ZMod p) =>
    Module.finrank (ZMod p) P.1 = k ∧ P.2 ≤ P.1 ∧ Module.finrank (ZMod p) P.2 = k - 1)
  let bad : (Submodule (ZMod p) (Fin n → ZMod p) × Submodule (ZMod p) (Fin n → ZMod p)) →
      Finset (Fin m → V0) := fun P =>
    Finset.univ.filter (fun s : Fin m → V0 => ∀ i : Fin m, ¬ ((s i).1 ∈ P.1 ∧ (s i).1 ∉ P.2))
  -- Count Pairs = grassmannian n p k * ((p^k - 1) / (p - 1)) ≤ p^(k*(n-k+2))
  have hpairs_le : Pairs.card ≤ p ^ (k * (n - k + 2)) := by
    let Gr := Finset.univ.filter (fun W : Submodule (ZMod p) (Fin n → ZMod p) =>
      Module.finrank (ZMod p) W = k)
    have hsplit : Pairs.card = ∑ W ∈ Gr,
        (Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) =>
          H ≤ W ∧ Module.finrank (ZMod p) H = k - 1)).card := by
      rw [show Pairs = Gr.biUnion (fun W =>
            (Finset.univ.filter (fun H => H ≤ W ∧ Module.finrank (ZMod p) H = k - 1)).map
              ⟨fun H : Submodule (ZMod p) (Fin n → ZMod p) => (W, H), fun _ _ h => (Prod.mk.inj h).2⟩) by
          ext ⟨W, H⟩
          simp only [Pairs, Gr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨W, h1, H, ⟨h2, h3⟩, rfl⟩
          · rintro ⟨_, h1, _, ⟨h2, h3⟩, heq⟩; cases heq; exact ⟨h1, h2, h3⟩]
      rw [Finset.card_biUnion (by
        intro W₁ _ W₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro P h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
        exact hne (Prod.mk.inj h2').1.symm)]
      exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    have hhyp_card : ∀ W ∈ Gr,
        (Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) =>
          H ≤ W ∧ Module.finrank (ZMod p) H = k - 1)).card ≤ p ^ k := by
      intro W hW
      have hWf : Module.finrank (ZMod p) W = k := (Finset.mem_filter.mp hW).2
      -- Biject hyperplanes H ≤ W with 1-dim subspaces of Dual (ZMod p) W (cardinality (p^k - 1)/(p - 1) ≤ p^k)
      let eW : W ≃ₗ[ZMod p] (Fin k → ZMod p) :=
        (Module.finBasis (ZMod p) W).equivFun.trans
          (LinearEquiv.piCongrLeft' (ZMod p) (fun _ => ZMod p)
            (Fintype.equivFinOfCardEq (by simp [hWf])))
      let F := Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) =>
        H ≤ W ∧ Module.finrank (ZMod p) H = k - 1)
      let L1 := Finset.univ.filter (fun L : Submodule (ZMod p) (Fin k → ZMod p) =>
        Module.finrank (ZMod p) L = 1)
      have hF_le : F.card ≤ L1.card := by
        -- Map L ∈ L1 to kernel of linear functional v ↦ ∑ i, l i * (eW v) i
        -- Map H ∈ F to orthogonal complement of eW(H) in (Fin k → ZMod p) via standard dot product!
        let orth : Submodule (ZMod p) (Fin k → ZMod p) → Submodule (ZMod p) (Fin k → ZMod p) :=
          fun U =>
            { carrier := {x | ∀ u ∈ U, ∑ i : Fin k, x i * u i = 0}
              add_mem' := fun hx hy u hu => by simp [add_mul, Finset.sum_add_distrib, hx u hu, hy u hu]
              zero_mem' := fun _ _ => by simp
              smul_mem' := fun c _ hx u hu => by
                simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx u hu, mul_zero] }
        have hsurj : Set.SurjOn (fun L => (orth L).map (eW.symm.toLinearMap.comp (LinearMap.id) |> fun f => W.subtype.comp f)) L1 F := by
          intro H hH
          have ⟨hHW, hHf⟩ := (Finset.mem_filter.mp hH).2
          let Hk : Submodule (ZMod p) (Fin k → ZMod p) := (H.comap W.subtype).map eW.toLinearMap
          have hHk_fr : Module.finrank (ZMod p) Hk = k - 1 := by
            have h1 : (H.comap W.subtype).map W.subtype = H := by
              rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hHW]
            rw [← (eW.submoduleMap (H.comap W.subtype)).finrank_eq,
                ← (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (H.comap W.subtype)).finrank_eq.symm,
                h1, hHf]
          -- Find nonzero functional l killing Hk!
          let eval : (Fin k → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) Hk :=
            { toFun := fun x =>
                { toFun := fun u => ∑ i : Fin k, x i * u.1 i
                  map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
                  map_smul' := fun c u => by simp [mul_left_comm, ← Finset.mul_sum] }
              map_add' := fun x y => by ext u; simp [add_mul, Finset.sum_add_distrib]
              map_smul' := fun c x => by ext u; simp [mul_assoc, ← Finset.mul_sum] }
          have hker_eq : LinearMap.ker eval = orth Hk := by
            ext x; simp only [LinearMap.mem_ker, orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
              AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
            constructor
            · intro h u hu; exact congrArg (fun f : Module.Dual (ZMod p) Hk => f ⟨u, hu⟩) h
            · intro h; ext ⟨u, hu⟩; exact h u hu
          have horth_fr : Module.finrank (ZMod p) (orth Hk) = 1 := by
            have hrk := LinearMap.finrank_range_add_finrank_ker eval
            rw [Module.finrank_fin_fun, hker_eq] at hrk
            have hsurj_e : Function.Surjective eval := by
              intro f
              let f' := f -- extend f to Fin k → ZMod p
              obtain ⟨K, hK⟩ := Submodule.exists_isCompl Hk
              let g : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p :=
                LinearMap.coprod f 0 |>.comp (Submodule.prodEquivOfIsCompl Hk K hK).symm.toLinearMap
              refine ⟨fun i => g (Pi.single i 1), ?_⟩
              ext ⟨u, hu⟩
              change ∑ i : Fin k, g (Pi.single i 1) * u i = f ⟨u, hu⟩
              have hu_eq : u = ∑ i : Fin k, u i • Pi.single i (1 : ZMod p) := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              have hgu : g u = f ⟨u, hu⟩ := by
                simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
                have : (Submodule.prodEquivOfIsCompl Hk K hK).symm u = (⟨u, hu⟩, 0) :=
                  (Submodule.prodEquivOfIsCompl Hk K hK).symm_apply_eq.mpr (by simp)
                rw [this]; simp
              rw [← hgu]
              conv_rhs => rw [hu_eq, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul, mul_comm]
            rw [LinearMap.range_eq_top.mpr hsurj_e, finrank_top, Subspace.dual_finrank_eq, hHk_fr] at hrk
            omega
          let L := orth Hk
          have hdouble : orth L = Hk := by
            have hle : Hk ≤ orth L := fun u hu l hl => by
              have := hl u hu; rw [show ∑ i, u i * l i = ∑ i, l i * u i from
                Finset.sum_congr rfl fun _ _ => mul_comm _ _]; exact this
            -- Show finrank (orth L) = k - 1
            let evalL : (Fin k → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) L :=
              { toFun := fun x =>
                  { toFun := fun u => ∑ i : Fin k, x i * u.1 i
                    map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
                    map_smul' := fun c u => by simp [mul_left_comm, ← Finset.mul_sum] }
                map_add' := fun x y => by ext u; simp [add_mul, Finset.sum_add_distrib]
                map_smul' := fun c x => by ext u; simp [mul_assoc, ← Finset.mul_sum] }
            have hsurjL : Function.Surjective evalL := by
              intro f
              obtain ⟨K, hK⟩ := Submodule.exists_isCompl L
              let g : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p :=
                LinearMap.coprod f 0 |>.comp (Submodule.prodEquivOfIsCompl L K hK).symm.toLinearMap
              refine ⟨fun i => g (Pi.single i 1), ?_⟩
              ext ⟨u, hu⟩
              have hu_eq : u = ∑ i : Fin k, u i • Pi.single i (1 : ZMod p) := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              have hgu : g u = f ⟨u, hu⟩ := by
                simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
                have : (Submodule.prodEquivOfIsCompl L K hK).symm u = (⟨u, hu⟩, 0) :=
                  (Submodule.prodEquivOfIsCompl L K hK).symm_apply_eq.mpr (by simp)
                rw [this]; simp
              change ∑ i : Fin k, g (Pi.single i 1) * u i = f ⟨u, hu⟩
              rw [← hgu]; conv_rhs => rw [hu_eq, map_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
            have hkerL : LinearMap.ker evalL = orth L := by
              ext x; simp only [LinearMap.mem_ker, orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
                AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
              exact ⟨fun h u hu => congrArg (fun f : Module.Dual (ZMod p) L => f ⟨u, hu⟩) h,
                fun h => by ext ⟨u, hu⟩; exact h u hu⟩
            have hrkL := LinearMap.finrank_range_add_finrank_ker evalL
            rw [Module.finrank_fin_fun, hkerL, LinearMap.range_eq_top.mpr hsurjL, finrank_top,
              Subspace.dual_finrank_eq, horth_fr] at hrkL
            exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
          refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, horth_fr⟩, ?_⟩
          dsimp only
          rw [hdouble]
          ext x; constructor
          · rintro ⟨y, hy, rfl⟩
            have hy' := hy; simp only [Hk] at hy'
            obtain ⟨z, hz, hzeq⟩ := hy'
            have hzy : eW.symm y = z := by rw [← hzeq]; exact eW.symm_apply_apply z
            simpa [hzy] using hz
          · intro hx
            refine ⟨eW ⟨x, hHW hx⟩, ⟨⟨x, hHW hx⟩, hx, rfl⟩, by simp⟩
        exact Finset.card_le_card_of_surjOn _ hsurj
      have hL1_le : L1.card ≤ p ^ k := by
        have hm := grassmannian_mul_eq k p 1 hk1
        simp only [Finset.prod_range_one, pow_zero, pow_one] at hm
        have hL1_eq : L1.card = grassmannian k p 1 := by
          unfold grassmannian
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨W, hW⟩ => ⟨W, (Finset.mem_filter.mp hW).2⟩
              invFun := fun ⟨W, hW⟩ => ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [hL1_eq]
        have : grassmannian k p 1 ≤ grassmannian k p 1 * (p - 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact le_trans hF_le hL1_le
    rw [hsplit]
    calc ∑ W ∈ Gr, _ ≤ ∑ _W ∈ Gr, p ^ k := Finset.sum_le_sum hhyp_card
      _ = Gr.card * p ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ = grassmannian n p k * p ^ k := by
          congr 1; unfold grassmannian
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨W, hW⟩ => ⟨W, (Finset.mem_filter.mp hW).2⟩
              invFun := fun ⟨W, hW⟩ => ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
      _ ≤ p ^ (k * (n - k + 1)) * p ^ k :=
          Nat.mul_le_mul_right _ (grassmannian_bounds n p k hk1 hkn).2
      _ = p ^ (k * (n - k + 2)) := by rw [← pow_add]; congr 1
  -- Bound |bad P| ≤ (p^n - 1 - (p^k - p^(k-1)))^m
  have hbad_le : ∀ P ∈ Pairs,
      ((bad P).card : ℝ) ≤ ((p ^ n - 1 : ℕ) : ℝ) ^ m *
        Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1))) := by
    intro ⟨W, H⟩ hP
    have ⟨hWfr, hHW, hHfr⟩ := (Finset.mem_filter.mp hP).2
    let good : Finset V0 := Finset.univ.filter (fun x : V0 => x.1 ∈ W ∧ x.1 ∉ H)
    have hgood_card : good.card = p ^ k - p ^ (k - 1) := by
      have hWcard : (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ W)).card = p ^ k := by
        have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
        rw [hWfr, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at this
        have hc : (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ W)).card = Fintype.card W := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        omega
      have hHcard : (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ H)).card = p ^ (k - 1) := by
        have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := H)
        rw [hHfr, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at this
        have hc : (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ H)).card = Fintype.card H := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        omega
      have hdiff_eq : good.card =
          (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ W) \
            Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ H)).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩,
             fun hh => (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hh).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => by
            have ⟨hxW, hxH⟩ := Finset.mem_sdiff.mp hx
            have hxW' := (Finset.mem_filter.mp hxW).2
            have hxH' : x ∉ H := fun h => hxH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hx0 : x ≠ 0 := fun h0 => hxH' (h0 ▸ H.zero_mem)
            exact ⟨⟨x, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxW', hxH'⟩, rfl⟩)
      have hsub : Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ H) ⊆
          Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ W) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHW (Finset.mem_filter.mp hx).2⟩
      rw [hdiff_eq, Finset.card_sdiff_of_subset hsub, hWcard, hHcard]
    let comp := Finset.univ \ good
    have hcomp_card : comp.card = (p ^ n - 1) - (p ^ k - p ^ (k - 1)) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV0_card, hgood_card]
    have hbad_card : (bad (W, H)).card = comp.card ^ m := by
      have : (bad (W, H)).card = Fintype.card (Fin m → comp) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨s, hs⟩ i =>
              ⟨s i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hg => (Finset.mem_filter.mp hs).2 i (Finset.mem_filter.mp hg).2⟩⟩
            invFun := fun f =>
              ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i h =>
                (Finset.mem_sdiff.mp (f i).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
      rw [this, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hbase_le : (comp.card : ℝ) ≤ ((p ^ n - 1 : ℕ) : ℝ) *
        Real.exp (-(((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1))) := by
      have hN_pos : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ n - 1)
      have hgk_le : p ^ k - p ^ (k - 1) ≤ p ^ n - 1 := by
        have : p ^ k ≤ p ^ n := Nat.pow_le_pow_right (by omega) hkn
        have : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hq_ge : ((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1) ≤
          ((p ^ k - p ^ (k - 1) : ℕ) : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hN_pos]
        have hnum_eq : ((p ^ k - p ^ (k - 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ (k - 1) := by
          rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)), Nat.cast_pow, Nat.cast_pow]
          rw [show (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) by
            rw [← pow_succ', show k - 1 + 1 = k by omega]]; ring
        rw [hnum_eq]
        have hle_pn : ((p ^ n - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast Nat.sub_le (p ^ n) 1
        calc ((p : ℝ) - 1) * ((p ^ n - 1 : ℕ) : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hle_pn hp1_pos.le
          _ = ((p : ℝ) - 1) * (p : ℝ) ^ (k - 1) * (p : ℝ) ^ (n - k + 1) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
      have hcomp_r : (comp.card : ℝ) = ((p ^ n - 1 : ℕ) : ℝ) *
          (1 - ((p ^ k - p ^ (k - 1) : ℕ) : ℝ) / ((p ^ n - 1 : ℕ) : ℝ)) := by
        rw [hcomp_card, Nat.cast_sub hgk_le]; field_simp [hN_pos.ne']
      rw [hcomp_r]
      refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      calc 1 - ((p ^ k - p ^ (k - 1) : ℕ) : ℝ) / ((p ^ n - 1 : ℕ) : ℝ)
          ≤ 1 - ((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1) := by linarith
        _ ≤ Real.exp (-(((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1))) := by
            have := Real.add_one_le_exp (-(((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1)))
            linarith
    rw [hbad_card, Nat.cast_pow]
    calc (comp.card : ℝ) ^ m
        ≤ (((p ^ n - 1 : ℕ) : ℝ) * Real.exp (-(((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1)))) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase_le m
      _ = ((p ^ n - 1 : ℕ) : ℝ) ^ m *
          Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1))) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  -- Union bound: |⋃ bad P| < |Fin m → V0|
  have hunion_lt : ((Pairs.biUnion bad).card : ℝ) < ((Fintype.card (Fin m → V0)) : ℝ) := by
    have h1 : ((Pairs.biUnion bad).card : ℝ) ≤ ∑ P ∈ Pairs, ((bad P).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hN_pow_pos : (0 : ℝ) < ((p ^ n - 1 : ℕ) : ℝ) ^ m := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < p ^ n - 1)
    have hexp_lt : (p : ℝ) ^ (k * (n - k + 2)) *
        Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1))) < 1 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have harg : (k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) <
          (m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1)) := by
        have hpos_p : (0 : ℝ) < (p : ℝ) ^ (n - k + 1) := by positivity
        have h1 : (k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) * (p : ℝ) ^ (n - k + 1) <
            (m : ℝ) * ((p : ℝ) - 1) := (div_lt_iff₀ hp1_pos).mp hm_gt
        rw [mul_div_assoc', lt_div_iff₀ hpos_p]
        exact h1
      have hlog_eq : (p : ℝ) ^ (k * (n - k + 2)) =
          Real.exp ((k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
        rw [show (k : ℝ) * ((n - k + 2 : ℕ) : ℝ) * Real.log (p : ℝ) =
              ((k * (n - k + 2) : ℕ) : ℝ) * Real.log (p : ℝ) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hp_pos]
      rw [hlog_eq, ← Real.exp_add]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    calc ((Pairs.biUnion bad).card : ℝ)
        ≤ ∑ P ∈ Pairs, ((bad P).card : ℝ) := h1
      _ ≤ ∑ _P ∈ Pairs, ((p ^ n - 1 : ℕ) : ℝ) ^ m *
            Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1))) :=
          Finset.sum_le_sum hbad_le
      _ = (Pairs.card : ℝ) * (((p ^ n - 1 : ℕ) : ℝ) ^ m *
            Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ (k * (n - k + 2)) * (((p ^ n - 1 : ℕ) : ℝ) ^ m *
            Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hpairs_le
      _ = ((p ^ n - 1 : ℕ) : ℝ) ^ m * ((p : ℝ) ^ (k * (n - k + 2)) *
            Real.exp (-(m : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (n - k + 1)))) := by ring
      _ < ((p ^ n - 1 : ℕ) : ℝ) ^ m * 1 := mul_lt_mul_of_pos_left hexp_lt hN_pow_pos
      _ = ((Fintype.card (Fin m → V0)) : ℝ) := by
          rw [mul_one, Fintype.card_fun, hV0_card, Fintype.card_fin, Nat.cast_pow]
  have hlt_nat : (Pairs.biUnion bad).card < (Finset.univ : Finset (Fin m → V0)).card := by
    rw [Finset.card_univ]; exact_mod_cast hunion_lt
  obtain ⟨s, _, hs_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  let S : Finset (Fin n → ZMod p) := Finset.univ.image (fun i => (s i).1)
  have hS_span : KSpanning n p k S := by
    rw [kSpanning_iff_hyperplane hk1 hkn]
    intro W hW H hHW hH
    have hPmem : (W, H) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW, hHW, hH⟩
    have hnb : s ∉ bad (W, H) := fun hb => hs_good (Finset.mem_biUnion.mpr ⟨(W, H), hPmem, hb⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnb
    obtain ⟨i, hiW, hiH⟩ := hnb
    exact ⟨(s i).1, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hiW, hiH⟩
  calc C n p k ≤ S.card := C_le_of_kSpanning hS_span
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := Finset.card_fin m

theorem OMA.solution : type_of% @OMA.S_mo_476736_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: parent boundary cases k = 1 and k = n
    intro n p hp hn
    have : Fact p.Prime := ⟨hp⟩
    constructor
    · -- C n p 1 = (p^n - 1)/(p - 1)
      have hle : C n p 1 ≤ (p ^ n - 1) / (p - 1) := by
        obtain ⟨S, hS, hcard⟩ := projLowWeight_kSpanning n p 1 le_rfl hn
        rw [show n - 1 + 1 = n by omega] at hcard
        rw [sum_projLowWeight_eq n p hp.two_le] at hcard
        exact (C_le_of_kSpanning hS).trans (by rw [hcard])
      have hge : (p ^ n - 1) / (p - 1) ≤ C n p 1 := by
        have hch := kSpanning_lower_choose n p 1 le_rfl hn
        rw [Nat.choose_one_right] at hch
        have hm := grassmannian_mul_eq n p 1 hn
        simp only [Finset.prod_range_one, pow_zero, pow_one] at hm
        have hgr : grassmannian n p 1 = (p ^ n - 1) / (p - 1) := by
          rw [← hm, Nat.mul_div_cancel _ (by have := hp.two_le; omega)]
        omega
      omega
    · -- C n p n = n
      have hle : C n p n ≤ n := by
        obtain ⟨S, hS, hcard⟩ := projLowWeight_kSpanning n p n hn le_rfl
        simp only [Nat.sub_self, zero_add, Finset.Icc_self, Finset.sum_singleton,
          Nat.choose_one_right, pow_zero, mul_one] at hcard
        exact (C_le_of_kSpanning hS).trans (by rw [hcard])
      have hge : n ≤ C n p n := by
        obtain ⟨S, hS, hcard⟩ := C_mem n p n
        have htop : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin n → ZMod p)) = n := by
          rw [finrank_top, Module.finrank_fin_fun]
        obtain ⟨v, hvS, hsp⟩ := hS ⊤ htop
        have hind : LinearIndependent (ZMod p) v :=
          linearIndependent_iff_card_eq_finrank_span.mpr
            (by rw [Fintype.card_fin]; change _ = Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)); rw [hsp, htop])
        have : (Finset.univ.image v).card ≤ S.card :=
          Finset.card_le_card fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hvS i
        rw [Finset.card_image_of_injective _ hind.injective, Finset.card_fin] at this
        omega
      omega
  · -- Part 2: Grassmannian identity & two-sided bounds
    intro n p k hp hk1 hkn
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨grassmannian_mul_eq n p k hkn, (grassmannian_bounds n p k hk1 hkn).1,
      (grassmannian_bounds n p k hk1 hkn).2⟩
  · -- Part 3: lower bounds
    intro n p k hp hk1 hkn
    have : Fact p.Prime := ⟨hp⟩
    have hgr := kSpanning_lower_choose n p k hk1 hkn
    have hpow := le_trans (grassmannian_bounds n p k hk1 hkn).1 hgr
    refine ⟨hgr, hpow, ?_⟩
    have h1 : (p : ℝ) ^ (k * (n - k)) ≤ ((C n p k : ℝ) * Real.exp 1 / (k : ℝ)) ^ k :=
      le_trans (by exact_mod_cast hpow) (choose_le_mul_e_div_pow (C n p k) k hk1)
    rw [show (p : ℝ) ^ (k * (n - k)) = ((p : ℝ) ^ (n - k)) ^ k by rw [mul_comm, pow_mul]] at h1
    have hbase : (p : ℝ) ^ (n - k) ≤ (C n p k : ℝ) * Real.exp 1 / (k : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) h1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [le_div_iff₀ hk_pos] at hbase
    rw [div_mul_eq_mul_div, div_le_iff₀ he_pos]
    linarith
  · -- Part 4: hyperplane characterization
    intro n p k hp hk1 hkn S
    have : Fact p.Prime := ⟨hp⟩
    exact kSpanning_iff_hyperplane hk1 hkn S
  · -- Part 5: k = 2 characterization
    intro n p hp hn S
    have : Fact p.Prime := ⟨hp⟩
    constructor
    · intro hS W hW
      obtain ⟨v, hvS, hsp⟩ := hS W hW
      have hind : LinearIndependent (ZMod p) v :=
        linearIndependent_iff_card_eq_finrank_span.mpr
          (by rw [Fintype.card_fin]; change _ = Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)); rw [hsp, hW])
      refine ⟨v 0, hvS 0, v 1, hvS 1,
        by rw [← hsp]; exact Submodule.subset_span ⟨0, rfl⟩,
        by rw [← hsp]; exact Submodule.subset_span ⟨1, rfl⟩, ?_⟩
      have heq : (![v 0, v 1] : Fin 2 → Fin n → ZMod p) = v := by funext i; fin_cases i <;> rfl
      rwa [heq]
    · intro h W hW
      obtain ⟨u, huS, v, hvS, huW, hvW, hind⟩ := h W hW
      refine ⟨![u, v], fun i => by fin_cases i <;> assumption, ?_⟩
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      · rw [finrank_span_eq_card hind, Fintype.card_fin, hW]
  · -- Part 6: exact value C n 2 2 = 2^n - 2
    intro n hn
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle : C n 2 2 ≤ 2 ^ n - 2 := by
      obtain ⟨S, hS, hcard⟩ := projLowWeight_kSpanning n 2 2 (by norm_num) hn
      have hsum : ∑ j ∈ Finset.Icc 1 (n - 2 + 1), Nat.choose n j * (2 - 1) ^ (j - 1) = 2 ^ n - 2 := by
        have hfull := sum_projLowWeight_eq n 2 (by norm_num)
        simp only [show 2 - 1 = 1 by norm_num, one_pow, mul_one, Nat.div_one] at hfull ⊢
        rw [show n - 2 + 1 = n - 1 by omega] at *
        have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp; omega), Nat.choose_self] at hfull
        have : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact (C_le_of_kSpanning hS).trans (by rw [hcard, hsum])
    have hge : 2 ^ n - 2 ≤ C n 2 2 := by
      obtain ⟨S, hS, hcard⟩ := C_mem n 2 2
      rw [← hcard]
      let T : Finset (Fin n → ZMod 2) := (Finset.univ.erase 0) \ S
      have hT_le : T.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hx).1
        have hy0 : y ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hy).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        have hind : LinearIndependent (ZMod 2) ![x, y] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i
          rw [Fin.sum_univ_two] at hg
          let hz2 := zmod2_cases
          rcases hz2 (g 0) with h0 | h0 <;> rcases hz2 (g 1) with h1 | h1
          · fin_cases i
            · exact h0
            · exact h1
          · simp [h0, h1] at hg; exact absurd hg hy0
          · simp [h0, h1] at hg; exact absurd hg hx0
          · simp [h0, h1] at hg
            have : x = y := by
              ext j; have := congrFun hg j; simp at this
              have := add_eq_zero_iff_eq_neg.mp this
              have hneg : ∀ c : ZMod 2, -c = c := fun c => by fin_cases c <;> rfl
              rwa [hneg] at this
            exact absurd this hxy
        let W := Submodule.span (ZMod 2) (Set.range ![x, y])
        have hWfr : Module.finrank (ZMod 2) W = 2 := by
          rw [finrank_span_eq_card hind, Fintype.card_fin]
        obtain ⟨v, hvS, hsp⟩ := hS W hWfr
        have hmem_v : ∀ i : Fin 2, v i = x + y := by
          intro i
          have hmem : v i ∈ W := by rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨g, hg⟩ := hmem
          rw [Fin.sum_univ_two] at hg
          have hvi0 : v i ≠ 0 := by
            intro h0
            have hind_v : LinearIndependent (ZMod 2) v :=
              linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; change _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)); rw [hsp, hWfr])
            exact hind_v.ne_zero i h0
          let hz2 := zmod2_cases
          rcases hz2 (g 0) with h0 | h0 <;> rcases hz2 (g 1) with h1 | h1
          · simp [h0, h1] at hg; exact absurd hg.symm hvi0
          · simp [h0, h1] at hg; exact absurd (hg ▸ hvS i) hyS
          · simp [h0, h1] at hg; exact absurd (hg ▸ hvS i) hxS
          · simp [h0, h1] at hg; exact hg.symm
        have hind_v : LinearIndependent (ZMod 2) v :=
          linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; change _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)); rw [hsp, hWfr])
        exact absurd (hind_v.injective ((hmem_v 0).trans (hmem_v 1).symm)) (by decide)
      have huniv : (Finset.univ.erase (0 : Fin n → ZMod 2)).card = 2 ^ n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hsub : (Finset.univ.erase (0 : Fin n → ZMod 2)) ⊆ S ∪ T := fun x hx => by
        by_cases h : x ∈ S; exact Finset.mem_union_left _ h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      have := Finset.card_le_card hsub
      have := Finset.card_union_le S T
      omega
    omega
  · -- Part 7: explicit deterministic low-weight construction
    intro n p k hp hk1 hkn
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hS, hcard⟩ := projLowWeight_kSpanning n p k hk1 hkn
    refine ⟨hcard ▸ C_le_of_kSpanning hS, fun hk2 => ?_⟩
    rw [← sum_projLowWeight_eq n p hp.two_le]
    have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hn_not : n ∉ Finset.Icc 1 (n - k + 1) := by simp; omega
    have hsub : Finset.Icc 1 (n - k + 1) ⊆ Finset.Icc 1 n := fun j hj => by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    have hpos : 0 < Nat.choose n n * (p - 1) ^ (n - 1) := by
      rw [Nat.choose_self, one_mul]; exact Nat.pow_pos (by have := hp.two_le; omega)
    have hle_ins : insert n (Finset.Icc 1 (n - k + 1)) ⊆ Finset.Icc 1 n :=
      Finset.insert_subset hn_mem hsub
    have := Finset.sum_le_sum_of_subset hle_ins (f := fun j => Nat.choose n j * (p - 1) ^ (j - 1))
    rw [Finset.sum_insert hn_not] at this
    omega
  · -- Part 8: non-asymptotic probabilistic upper bound
    intro n p k hp hk1 hkn
    have : Fact p.Prime := ⟨hp⟩
    exact prob_upper_bound n p k hk1 hkn
