import OMAStatements.S_mo_91044_c2

/-!
# Proof of Strassen's coupling theorem and max-flow min-cut on `P(Fin n)`

Proves all five conjuncts of `OMA.S_mo_91044_c2.main`:
1. General finite-preorder Strassen theorem via `geometric_hahn_banach_compact_closed`
   applied to the compact convex image of the product of scaled simplices
   `{w >= 0 : w x y = 0 unless x <= y, sum_x w x y = g y}`, followed by an
   inductive layer-cake decomposition of the monotone function
   `M y = max_{x <= y} alpha x`. Specialized to `Finset (Fin n)` with `⊆`.
2. Max-flow min-cut duality for the bipartite power-set network via a 2-point
   bounded extension `Option (Option (Finset (Fin n)))` (adding bottom `s0`
   and top `t0` with mass `1 - v`) reducing sub-couplings of mass `>= v` to
   Strassen's theorem on the extended preorder.
3. Lower-set complement equivalence and `f - g` negation rewrite.
4. Zero-sum reduction (`h = f - g` and normalized positive/negative parts).
5. Parent Sperner theorem via `IsAntichain.sperner`.

Source: https://mathoverflow.net/questions/91044
Credit: @yhay81
-/

namespace OMA.P_mo_91044_c2

open OMA.S_mo_91044_c2

/-! ### General finite-preorder Strassen theorem -/

private lemma layer_cake_upper {α : Type*} [Fintype α] [DecidableEq α]
    (leR : α → α → Prop) (htrans : ∀ a b c, leR a b → leR b c → leR a c)
    (f g : α → ℝ) (hsum : ∑ a, f a = ∑ a, g a) :
    ∀ (k : ℕ) (M : α → ℝ),
      (Finset.univ.image M).card ≤ k →
      (∀ a b, leR a b → M a ≤ M b) →
      ∑ a, M a * g a < ∑ a, M a * f a →
      ∃ U : Finset α, (∀ a b, a ∈ U → leR a b → b ∈ U) ∧ ∑ a ∈ U, g a < ∑ a ∈ U, f a
  | 0, M, hk, _, hlt => by
    have hpos : 0 < ∑ a, M a * (f a - g a) := by
      have : ∑ a, M a * (f a - g a) = ∑ a, M a * f a - ∑ a, M a * g a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    have hne : (Finset.univ : Finset α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    have : 0 < (Finset.univ.image M).card := Finset.card_pos.mpr (hne.image M)
    omega
  | k + 1, M, hk, hmono, hlt => by
    have hpos : 0 < ∑ a, M a * (f a - g a) := by
      have : ∑ a, M a * (f a - g a) = ∑ a, M a * f a - ∑ a, M a * g a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    have hne : (Finset.univ : Finset α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    let vals := Finset.univ.image M
    have hvals_ne : vals.Nonempty := hne.image M
    let m0 := vals.min' hvals_ne
    have hm0_le : ∀ a, m0 ≤ M a := fun a =>
      Finset.min'_le vals (M a) (Finset.mem_image_of_mem M (Finset.mem_univ a))
    let U : Finset α := Finset.univ.filter fun a => m0 < M a
    have hU_upper : ∀ a b, a ∈ U → leR a b → b ∈ U := fun a b ha hab => by
      have hma : m0 < M a := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma.trans_le (hmono a b hab)⟩
    by_cases hUne : U.Nonempty
    · let valsU := U.image M
      let m1 := valsU.min' (hUne.image M)
      have hm1_gt : m0 < m1 := by
        obtain ⟨a, haU, haeq⟩ := Finset.mem_image.mp (Finset.min'_mem valsU (hUne.image M))
        dsimp only [m1]; rw [← haeq]; exact (Finset.mem_filter.mp haU).2
      have hm1_le : ∀ a ∈ U, m1 ≤ M a := fun a ha =>
        Finset.min'_le valsU (M a) (Finset.mem_image_of_mem M ha)
      have hm1_mem : m1 ∈ vals := by
        obtain ⟨a, _, haeq⟩ := Finset.mem_image.mp (Finset.min'_mem valsU (hUne.image M))
        dsimp only [m1]; rw [← haeq]; exact Finset.mem_image_of_mem M (Finset.mem_univ a)
      let M' : α → ℝ := fun a => if a ∈ U then M a else m1
      have hM'_mono : ∀ a b, leR a b → M' a ≤ M' b := by
        intro a b hab
        by_cases ha : a ∈ U
        · have hb : b ∈ U := hU_upper a b ha hab
          simp only [M', if_pos ha, if_pos hb]; exact hmono a b hab
        · by_cases hb : b ∈ U
          · simp only [M', if_neg ha, if_pos hb]; exact hm1_le b hb
          · simp only [M', if_neg ha, if_neg hb, le_rfl]
      have hsplit : ∑ a, M a * (f a - g a) =
          ∑ a, M' a * (f a - g a) + (m1 - m0) * ∑ a ∈ U, (f a - g a) := by
        have hsum_fg : ∑ a, (f a - g a) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
        have hterm : ∀ a : α, M a * (f a - g a) =
            M' a * (f a - g a) - (m1 - m0) * (f a - g a) +
              if a ∈ U then (m1 - m0) * (f a - g a) else 0 := by
          intro a
          by_cases ha : a ∈ U
          · simp only [M', if_pos ha]; ring
          · have hMa : M a = m0 :=
              le_antisymm (not_lt.mp fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                (hm0_le a)
            simp only [M', if_neg ha, hMa]; ring
        rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hsum_fg, mul_zero, sub_zero, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      by_cases hU_pos : 0 < ∑ a ∈ U, (f a - g a)
      · refine ⟨U, hU_upper, ?_⟩
        rw [Finset.sum_sub_distrib] at hU_pos; linarith
      · have hM'_pos : 0 < ∑ a, M' a * (f a - g a) := by
          have : (m1 - m0) * ∑ a ∈ U, (f a - g a) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hU_pos)
          linarith
        have hM'_lt : ∑ a, M' a * g a < ∑ a, M' a * f a := by
          have : ∑ a, M' a * (f a - g a) = ∑ a, M' a * f a - ∑ a, M' a * g a := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
          linarith
        have hsub : Finset.univ.image M' ⊆ vals.erase m0 := by
          intro y hy
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases ha : a ∈ U
          · simp only [M', if_pos ha]
            exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.ne',
              Finset.mem_image_of_mem M (Finset.mem_univ a)⟩
          · simp only [M', if_neg ha]
            exact Finset.mem_erase.mpr ⟨hm1_gt.ne', hm1_mem⟩
        have hcard_lt : (Finset.univ.image M').card ≤ k := by
          have h1 := Finset.card_le_card hsub
          have h2 : (vals.erase m0).card + 1 = vals.card :=
            Finset.card_erase_add_one (Finset.min'_mem vals hvals_ne)
          have h3 : vals.card ≤ k + 1 := hk
          omega
        exact layer_cake_upper leR htrans f g hsum k M' hcard_lt hM'_mono hM'_lt
    · have hconst : ∀ a, M a = m0 := fun a => by
        by_contra hne'
        have hlt' : m0 < M a := lt_of_le_of_ne (hm0_le a) (Ne.symm hne')
        exact hUne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩
      have hzero : ∑ a, M a * (f a - g a) = 0 := by
        rw [Finset.sum_congr rfl fun a _ => by rw [hconst a], ← Finset.mul_sum,
          Finset.sum_sub_distrib, hsum, sub_self, mul_zero]
      linarith

private lemma strassen_finite {α : Type*} [Fintype α] [DecidableEq α]
    (leR : α → α → Prop) [DecidableRel leR]
    (hrefl : ∀ a, leR a a) (htrans : ∀ a b c, leR a b → leR b c → leR a c)
    (f g : α → ℝ) (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b)
    (hf_sum : ∑ a, f a = 1) (hg_sum : ∑ b, g b = 1) :
    (∀ U : Finset α, (∀ a b, a ∈ U → leR a b → b ∈ U) → ∑ a ∈ U, f a ≤ ∑ a ∈ U, g a) ↔
      ∃ w : α → α → ℝ,
        (∀ a b, 0 ≤ w a b) ∧ (∀ a b, ¬ leR a b → w a b = 0) ∧
        (∀ a, ∑ b, w a b = f a) ∧ (∀ b, ∑ a, w a b = g b) := by
  constructor
  · intro hdom
    by_contra hnone
    -- Compact convex set W of nonnegative kernels supported on leR with right marginal g
    let W : Set (α × α → ℝ) :=
      {w | (∀ p, 0 ≤ w p) ∧ (∀ p, ¬ leR p.1 p.2 → w p = 0) ∧
        (∀ b : α, ∑ a : α, w (a, b) = g b)}
    have hW_box : IsCompact (Set.pi Set.univ fun _ : α × α => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hW_closed : IsClosed W := by
      have h1 : IsClosed {w : α × α → ℝ | ∀ p, 0 ≤ w p} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
      have h2 : IsClosed {w : α × α → ℝ | ∀ p, ¬ leR p.1 p.2 → w p = 0} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun p => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply p) continuous_const
      have h3 : IsClosed {w : α × α → ℝ | ∀ b : α, ∑ a : α, w (a, b) = g b} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun b =>
          isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply (a, b)) continuous_const
      exact h1.inter (h2.inter h3)
    have hW_sub : W ⊆ Set.pi Set.univ fun _ : α × α => Set.Icc (0 : ℝ) 1 := by
      rintro w ⟨hnn, _, hmarg⟩ ⟨a, b⟩ _
      refine ⟨hnn (a, b), ?_⟩
      calc w (a, b) ≤ ∑ a' : α, w (a', b) :=
            Finset.single_le_sum (fun a' _ => hnn (a', b)) (Finset.mem_univ a)
        _ = g b := hmarg b
        _ ≤ ∑ b' : α, g b' := Finset.single_le_sum (fun b' _ => hg_nn b') (Finset.mem_univ b)
        _ = 1 := hg_sum
    have hW_comp : IsCompact W := hW_box.of_isClosed_subset hW_closed hW_sub
    have hW_conv : Convex ℝ W := by
      rintro w₁ ⟨h1a, h1b, h1c⟩ w₂ ⟨h2a, h2b, h2c⟩ s t hs ht hst
      refine ⟨fun p => add_nonneg (mul_nonneg hs (h1a p)) (mul_nonneg ht (h2a p)),
        fun p hp => by simp [Pi.add_apply, Pi.smul_apply, h1b p hp, h2b p hp],
        fun b => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1c b, h2c b, ← add_mul, hst, one_mul]
    let L : (α × α → ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := fun w a => ∑ b : α, w (a, b)
        map_add' := fun w₁ w₂ => funext fun a => Finset.sum_add_distrib
        map_smul' := fun c w => funext fun a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    have hL_cont : Continuous L :=
      continuous_pi fun a => continuous_finsetSum _ fun b _ => continuous_apply (a, b)
    let D : Set (α → ℝ) := L '' W
    have hD_comp : IsCompact D := hW_comp.image hL_cont
    have hD_conv : Convex ℝ D := hW_conv.linear_image L
    have hf_not_D : f ∉ D := by
      rintro ⟨w, ⟨hw1, hw2, hw3⟩, hLf⟩
      apply hnone
      refine ⟨fun a b => w (a, b), fun a b => hw1 (a, b), fun a b h => hw2 (a, b) h,
        fun a => congrFun hLf a, hw3⟩
    -- Separate D from {f} by a continuous linear functional
    obtain ⟨φ, u, u', hφD, huu', hφf⟩ :=
      geometric_hahn_banach_compact_closed hD_conv hD_comp (convex_singleton f)
        isClosed_singleton (Set.disjoint_singleton_right.mpr hf_not_D)
    have hφf' : u' < φ f := hφf f (Set.mem_singleton f)
    let αf : α → ℝ := fun a => φ (Pi.single a 1)
    have hφ_eq : ∀ x : α → ℝ, φ x = ∑ a : α, αf a * x a := by
      intro x
      have hx : x = ∑ a : α, x a • Pi.single a (1 : ℝ) := by
        funext a; simp [Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
    -- Define M b = max_{a <= b} αf a
    have hlow_ne : ∀ b : α, (Finset.univ.filter fun a => leR a b).Nonempty := fun b =>
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl b⟩⟩
    let M : α → ℝ := fun b => (Finset.univ.filter fun a => leR a b).sup' (hlow_ne b) αf
    have hM_mono : ∀ b₁ b₂, leR b₁ b₂ → M b₁ ≤ M b₂ := fun b₁ b₂ h12 => by
      refine Finset.sup'_le _ _ fun a ha => ?_
      have hab : leR a b₂ := htrans a b₁ b₂ (Finset.mem_filter.mp ha).2 h12
      exact Finset.le_sup' (s := Finset.univ.filter fun x => leR x b₂) αf
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
    have hα_le_M : ∀ a, αf a ≤ M a := fun a =>
      Finset.le_sup' (s := Finset.univ.filter fun x => leR x a) αf
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hrefl a⟩)
    -- Construct deterministic coupling putting all mass g b on an argmax a* <= b
    have hargmax : ∀ b : α, ∃ a, leR a b ∧ αf a = M b := fun b => by
      obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' (hlow_ne b) αf
      exact ⟨a, (Finset.mem_filter.mp ha).2, heq.symm⟩
    let pick : α → α := fun b => Classical.choose (hargmax b)
    have hpick_le : ∀ b, leR (pick b) b := fun b => (Classical.choose_spec (hargmax b)).1
    have hpick_eq : ∀ b, αf (pick b) = M b := fun b => (Classical.choose_spec (hargmax b)).2
    let w0 : α × α → ℝ := fun p => if p.1 = pick p.2 then g p.2 else 0
    have hw0_mem : w0 ∈ W := by
      refine ⟨fun p => by dsimp only [w0]; split_ifs <;> [exact hg_nn p.2; exact le_rfl],
        fun p hp => by
          dsimp only [w0]; split_ifs with h
          · exact (hp (h ▸ hpick_le p.2)).elim
          · rfl,
        fun b => by simp [w0]⟩
    have hφ_w0 : φ (L w0) = ∑ b : α, M b * g b := by
      rw [hφ_eq]
      calc ∑ a : α, αf a * ∑ b : α, w0 (a, b)
          = ∑ a : α, ∑ b : α, αf a * w0 (a, b) := Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        _ = ∑ b : α, ∑ a : α, αf a * w0 (a, b) := Finset.sum_comm
        _ = ∑ b : α, M b * g b := Finset.sum_congr rfl fun b _ => by
            simp [w0, hpick_eq b]
    have hlt_Mg : ∑ b : α, M b * g b < ∑ a : α, M a * f a := by
      have h1 : φ (L w0) < u := hφD (L w0) ⟨w0, hw0_mem, rfl⟩
      have h2 : φ f ≤ ∑ a : α, M a * f a := by
        rw [hφ_eq]
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hα_le_M a) (hf_nn a)
      linarith
    obtain ⟨U, hU_up, hU_lt⟩ :=
      layer_cake_upper leR htrans f g (hf_sum.trans hg_sum.symm)
        (Finset.univ.image M).card M le_rfl hM_mono hlt_Mg
    linarith [hdom U hU_up]
  · rintro ⟨w, hnn, hsupp, hleft, hright⟩ U hU
    calc ∑ a ∈ U, f a = ∑ a ∈ U, ∑ b : α, w a b := Finset.sum_congr rfl fun a _ => (hleft a).symm
      _ = ∑ a ∈ U, ∑ b ∈ U, w a b := by
          refine Finset.sum_congr rfl fun a ha => ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
          exact hsupp a b fun hab => hb (hU a b ha hab)
      _ = ∑ b ∈ U, ∑ a ∈ U, w a b := Finset.sum_comm
      _ ≤ ∑ b ∈ U, ∑ a : α, w a b :=
          Finset.sum_le_sum fun b _ =>
            Finset.sum_le_univ_sum_of_nonneg fun a => hnn a b
      _ = ∑ b ∈ U, g b := Finset.sum_congr rfl fun b _ => hright b

/-! ### Two-point extension preorder for max-flow min-cut -/

private abbrev Ext (n : ℕ) := Option (Option (Finset (Fin n)))

private def extLE {n : ℕ} : Ext n → Ext n → Prop
  | none, _ => True
  | _, some none => True
  | some (some A), some (some B) => A ⊆ B
  | _, _ => False

private instance {n : ℕ} : DecidableRel (@extLE n) := fun a b => by
  cases a with
  | none => exact isTrue trivial
  | some oa =>
    cases oa with
    | none =>
      cases b with
      | none => exact isFalse id
      | some ob => cases ob <;> [exact isTrue trivial; exact isFalse id]
    | some A =>
      cases b with
      | none => exact isFalse id
      | some ob =>
        cases ob with
        | none => exact isTrue trivial
        | some B => exact inferInstanceAs (Decidable (A ⊆ B))

private lemma extLE_refl {n : ℕ} (x : Ext n) : extLE x x := by
  cases x with
  | none => trivial
  | some ox => cases ox with
    | none => trivial
    | some A => exact subset_rfl

private lemma extLE_trans {n : ℕ} (x y z : Ext n) : extLE x y → extLE y z → extLE x z := by
  cases x with
  | none => intro _ _; trivial
  | some ox => cases ox with
    | none =>
      cases y with
      | none => intro h; exact h.elim
      | some oy => cases oy with
        | none => intro _ h; exact h
        | some _ => intro h; exact h.elim
    | some A =>
      cases y with
      | none => intro h; exact h.elim
      | some oy => cases oy with
        | none =>
          cases z with
          | none => intro _ h; exact h.elim
          | some oz => cases oz with
            | none => intro _ _; trivial
            | some _ => intro _ h; exact h.elim
        | some B =>
          cases z with
          | none => intro _ h; exact h.elim
          | some oz => cases oz with
            | none => intro _ _; trivial
            | some C => intro h1 h2; exact h1.trans h2

private lemma exists_flow_of_upper_bound {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (hf : IsProb f) (hg : IsProb g) (v : ℝ) (_hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hbound : ∀ U : Finset (Finset (Fin n)), IsUpperSet U →
      v ≤ (∑ A ∈ Finset.univ \ U, f A) + ∑ B ∈ U, g B) :
    ∃ w : Finset (Fin n) → Finset (Fin n) → ℝ,
      IsFeasibleFlow f g w ∧ v ≤ flowVal w := by
  let c : ℝ := 2 - v
  have hc_pos : 0 < c := by linarith
  let f' : Ext n → ℝ
    | none => 1 - v
    | some none => 0
    | some (some A) => f A
  let g' : Ext n → ℝ
    | none => 0
    | some none => 1 - v
    | some (some B) => g B
  have hsum_f' : ∑ x : Ext n, f' x = c := by
    simp [Fintype.sum_option, f', hf.2, c]; ring
  have hsum_g' : ∑ x : Ext n, g' x = c := by
    simp [Fintype.sum_option, g', hg.2, c]; ring
  let f'' : Ext n → ℝ := fun x => f' x / c
  let g'' : Ext n → ℝ := fun x => g' x / c
  have hf''_nn : ∀ x, 0 ≤ f'' x := fun x => by
    cases x with
    | none => exact div_nonneg (by linarith) hc_pos.le
    | some ox => cases ox with
      | none => exact div_nonneg le_rfl hc_pos.le
      | some A => exact div_nonneg (hf.1 A) hc_pos.le
  have hg''_nn : ∀ x, 0 ≤ g'' x := fun x => by
    cases x with
    | none => exact div_nonneg le_rfl hc_pos.le
    | some ox => cases ox with
      | none => exact div_nonneg (by linarith) hc_pos.le
      | some B => exact div_nonneg (hg.1 B) hc_pos.le
  have hdom : ∀ U' : Finset (Ext n), (∀ a b, a ∈ U' → extLE a b → b ∈ U') →
      ∑ x ∈ U', f'' x ≤ ∑ x ∈ U', g'' x := by
    intro U' hU'
    have hmul : ∑ x ∈ U', f' x ≤ ∑ x ∈ U', g' x := by
      by_cases hbot : (none : Ext n) ∈ U'
      · have huniv : U' = Finset.univ := by
          ext x; simp only [Finset.mem_univ, iff_true]
          exact hU' none x hbot trivial
        rw [huniv, hsum_f', hsum_g']
      · by_cases htop : (some none : Ext n) ∈ U'
        · let U : Finset (Finset (Fin n)) :=
            Finset.univ.filter fun A => (some (some A) : Ext n) ∈ U'
          have hU_up : IsUpperSet U := fun A B hA hAB => by
            have hmem : (some (some A) : Ext n) ∈ U' := (Finset.mem_filter.mp hA).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU' _ _ hmem hAB⟩
          have hfU' : ∑ x ∈ U', f' x = ∑ A ∈ U, f A := by
            have hsum_all : ∑ x ∈ U', f' x =
                (if (none : Ext n) ∈ U' then f' none else 0) +
                (if (some none : Ext n) ∈ U' then f' (some none) else 0) +
                ∑ A ∈ U, f A := by
              rw [show ∑ x ∈ U', f' x = ∑ x : Ext n, (if x ∈ U' then f' x else 0) by
                rw [← Finset.sum_filter]; simp]
              simp only [Fintype.sum_option, if_neg hbot, if_pos htop, f', zero_add, add_zero]
              rw [← Finset.sum_filter]
            simp only [hsum_all, if_neg hbot, if_pos htop, f', zero_add, add_zero]
          have hgU' : ∑ x ∈ U', g' x = (1 - v) + ∑ B ∈ U, g B := by
            have hsum_all : ∑ x ∈ U', g' x =
                (if (none : Ext n) ∈ U' then g' none else 0) +
                (if (some none : Ext n) ∈ U' then g' (some none) else 0) +
                ∑ B ∈ U, g B := by
              rw [show ∑ x ∈ U', g' x = ∑ x : Ext n, (if x ∈ U' then g' x else 0) by
                rw [← Finset.sum_filter]; simp]
              simp only [Fintype.sum_option, if_neg hbot, if_pos htop, g', zero_add]
              congr 1
              rw [← Finset.sum_filter]
            simp only [hsum_all, if_neg hbot, if_pos htop, g', zero_add]
          have hsub_eq : ∑ A ∈ Finset.univ \ U, f A = 1 - ∑ A ∈ U, f A := by
            have h1 := Finset.sum_sdiff (Finset.subset_univ U) (f := f)
            linarith [hf.2]
          have hb := hbound U hU_up
          rw [hsub_eq] at hb
          rw [hfU', hgU']; linarith
        · have hempty : U' = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx
            cases x with
            | none => exact hbot hx
            | some ox => cases ox with
              | none => exact htop hx
              | some A => exact htop (hU' _ (some none) hx trivial)
          simp [hempty]
    calc ∑ x ∈ U', f'' x = (∑ x ∈ U', f' x) / c := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ x ∈ U', g' x) / c := div_le_div_of_nonneg_right hmul hc_pos.le
      _ = ∑ x ∈ U', g'' x := Finset.sum_div _ _ _
  have ⟨w', hw'_nn, hw'_supp, hw'_l, hw'_r⟩ :=
    (strassen_finite extLE extLE_refl extLE_trans f'' g'' hf''_nn hg''_nn
      (by rw [show ∑ x, f'' x = (∑ x, f' x) / c from (Finset.sum_div _ _ _).symm, hsum_f', div_self hc_pos.ne'])
      (by rw [show ∑ x, g'' x = (∑ x, g' x) / c from (Finset.sum_div _ _ _).symm, hsum_g', div_self hc_pos.ne'])).mp hdom
  let w : Finset (Fin n) → Finset (Fin n) → ℝ := fun A B => c * w' (some (some A)) (some (some B))
  have hcw_l : ∀ x : Ext n, ∑ y : Ext n, c * w' x y = f' x := fun x => by
    rw [← Finset.mul_sum, hw'_l x]; dsimp only [f'']; field_simp [hc_pos.ne']
  have hcw_r : ∀ y : Ext n, ∑ x : Ext n, c * w' x y = g' y := fun y => by
    rw [← Finset.mul_sum, hw'_r y]; dsimp only [g'']; field_simp [hc_pos.ne']
  have hw_nn : ∀ A B, 0 ≤ w A B := fun A B => mul_nonneg hc_pos.le (hw'_nn _ _)
  have hw_supp : ∀ A B, ¬ A ⊆ B → w A B = 0 := fun A B h => by
    simp [w, hw'_supp (some (some A)) (some (some B)) h]
  have hw_l : ∀ A, ∑ B, w A B ≤ f A := fun A => by
    have h1 := hcw_l (some (some A))
    simp only [Fintype.sum_option, f'] at h1
    have h2 : 0 ≤ c * w' (some (some A)) none := mul_nonneg hc_pos.le (hw'_nn _ _)
    have h3 : 0 ≤ c * w' (some (some A)) (some none) := mul_nonneg hc_pos.le (hw'_nn _ _)
    linarith
  have hw_r : ∀ B, ∑ A, w A B ≤ g B := fun B => by
    have h1 := hcw_r (some (some B))
    simp only [Fintype.sum_option, g'] at h1
    have h2 : 0 ≤ c * w' none (some (some B)) := mul_nonneg hc_pos.le (hw'_nn _ _)
    have h3 : 0 ≤ c * w' (some none) (some (some B)) := mul_nonneg hc_pos.le (hw'_nn _ _)
    linarith
  have hw_le1 : ∀ A B, w A B ≤ 1 := fun A B =>
    calc w A B ≤ ∑ B', w A B' := Finset.single_le_sum (fun B' _ => hw_nn A B') (Finset.mem_univ B)
      _ ≤ f A := hw_l A
      _ ≤ ∑ A', f A' := Finset.single_le_sum (fun A' _ => hf.1 A') (Finset.mem_univ A)
      _ = 1 := hf.2
  have hval_ge : v ≤ flowVal w := by
    have hrow : ∀ A, ∑ B, w A B = f A - c * w' (some (some A)) (some none) := fun A => by
      have h1 := hcw_l (some (some A))
      simp only [Fintype.sum_option, f'] at h1
      have hzero : w' (some (some A)) none = 0 := hw'_supp _ _ id
      rw [hzero, mul_zero, zero_add] at h1
      linarith
    have htop_sum : ∑ A, c * w' (some (some A)) (some none) ≤ 1 - v := by
      have h1 := hcw_r (some none)
      simp only [Fintype.sum_option, g'] at h1
      have h2 : 0 ≤ c * w' none (some none) := mul_nonneg hc_pos.le (hw'_nn _ _)
      have h3 : 0 ≤ c * w' (some none) (some none) := mul_nonneg hc_pos.le (hw'_nn _ _)
      linarith
    have hfval : flowVal w = 1 - ∑ A, c * w' (some (some A)) (some none) := by
      unfold flowVal
      rw [Finset.sum_congr rfl fun A _ => hrow A, Finset.sum_sub_distrib, hf.2]
    linarith
  exact ⟨w, ⟨hw_nn, hw_le1, hw_supp, hw_l, hw_r⟩, hval_ge⟩

/-! ### Conjunct proofs -/

private lemma weak_cut {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (w : Finset (Fin n) → Finset (Fin n) → ℝ) (hw : IsFeasibleFlow f g w)
    (S₁ S₂ : Finset (Finset (Fin n))) :
    flowVal w ≤ cutCap f g S₁ S₂ := by
  have hsplit : flowVal w =
      (∑ A ∈ Finset.univ \ S₁, ∑ B : Finset (Fin n), w A B) +
      (∑ A ∈ S₁, ∑ B ∈ S₂, w A B) +
      (∑ A ∈ S₁, ∑ B ∈ Finset.univ \ S₂, w A B) := by
    unfold flowVal
    have h1 := (Finset.sum_sdiff (Finset.subset_univ S₁) (f := fun A => ∑ B, w A B)).symm
    rw [h1]
    have h2 : ∑ A ∈ S₁, ∑ B, w A B =
        (∑ A ∈ S₁, ∑ B ∈ Finset.univ \ S₂, w A B) + ∑ A ∈ S₁, ∑ B ∈ S₂, w A B := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ =>
        (Finset.sum_sdiff (Finset.subset_univ S₂) (f := fun B => w A B)).symm
    linarith
  have h1 : ∑ A ∈ Finset.univ \ S₁, ∑ B, w A B ≤ ∑ A ∈ Finset.univ \ S₁, f A :=
    Finset.sum_le_sum fun A _ => hw.2.2.2.1 A
  have h2 : ∑ A ∈ S₁, ∑ B ∈ S₂, w A B ≤ ∑ B ∈ S₂, g B := by
    rw [Finset.sum_comm]
    calc ∑ B ∈ S₂, ∑ A ∈ S₁, w A B
        ≤ ∑ B ∈ S₂, ∑ A : Finset (Fin n), w A B :=
          Finset.sum_le_sum fun B _ => Finset.sum_le_univ_sum_of_nonneg fun A => hw.1 A B
      _ ≤ ∑ B ∈ S₂, g B := Finset.sum_le_sum fun B _ => hw.2.2.2.2 B
  have h3 : ∑ A ∈ S₁, ∑ B ∈ Finset.univ \ S₂, w A B ≤
      (((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
        fun p => p.1 ∈ S₁ ∧ p.2 ∉ S₂ ∧ p.1 ⊆ p.2).card : ℝ) := by
    calc ∑ A ∈ S₁, ∑ B ∈ Finset.univ \ S₂, w A B
        = ∑ p ∈ S₁ ×ˢ (Finset.univ \ S₂), w p.1 p.2 :=
          (Finset.sum_product S₁ (Finset.univ \ S₂) (fun p => w p.1 p.2)).symm
      _ ≤ ∑ p ∈ S₁ ×ˢ (Finset.univ \ S₂), (if p.1 ⊆ p.2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun p _ => by
            split_ifs with hsub
            · exact hw.2.1 p.1 p.2
            · exact (hw.2.2.1 p.1 p.2 hsub).le
      _ = (((S₁ ×ˢ (Finset.univ \ S₂)).filter fun p => p.1 ⊆ p.2).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
      _ = (((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
            fun p => p.1 ∈ S₁ ∧ p.2 ∉ S₂ ∧ p.1 ⊆ p.2).card : ℝ) := by
          refine congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_)
          ext p; simp [Finset.mem_product, Finset.mem_sdiff, and_assoc]
  unfold cutCap
  linarith

private lemma cutCap_upper {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (U : Finset (Finset (Fin n))) (hU : IsUpperSet U) :
    cutCap f g U U = (∑ A ∈ Finset.univ \ U, f A) + ∑ B ∈ U, g B := by
  unfold cutCap
  have hempty : ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun p => p.1 ∈ U ∧ p.2 ∉ U ∧ p.1 ⊆ p.2) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2, hsub⟩; exact h2 (hU p.1 p.2 h1 hsub)
  rw [hempty]; simp

private lemma max_flow_min_cut {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (hf : IsProb f) (hg : IsProb g) :
    (∀ w, IsFeasibleFlow f g w →
      ∀ S₁ S₂ : Finset (Finset (Fin n)), flowVal w ≤ cutCap f g S₁ S₂) ∧
    (∃ (w : Finset (Fin n) → Finset (Fin n) → ℝ) (U : Finset (Finset (Fin n))),
      IsFeasibleFlow f g w ∧ OMA.S_mo_91044_c2.IsUpperSet U ∧
      flowVal w = cutCap f g U U ∧
      (∀ S₁ S₂ : Finset (Finset (Fin n)), cutCap f g U U ≤ cutCap f g S₁ S₂)) ∧
    (Dominates f g ↔ ∃ w, IsFeasibleFlow f g w ∧ flowVal w = 1) := by
  classical
  refine ⟨fun w hw S₁ S₂ => weak_cut f g w hw S₁ S₂, ?_, ?_⟩
  · let uppers : Finset (Finset (Finset (Fin n))) :=
      Finset.univ.filter fun U => OMA.S_mo_91044_c2.IsUpperSet U
    have hup_ne : uppers.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => (Finset.notMem_empty _ h).elim⟩⟩
    let cutU : Finset (Finset (Fin n)) → ℝ := fun U => (∑ A ∈ Finset.univ \ U, f A) + ∑ B ∈ U, g B
    obtain ⟨Ustar, hUstar_mem, hUstar_min⟩ := Finset.exists_min_image uppers cutU hup_ne
    have hUstar_up : IsUpperSet Ustar := (Finset.mem_filter.mp hUstar_mem).2
    let v := cutU Ustar
    have hv0 : 0 ≤ v :=
      add_nonneg (Finset.sum_nonneg fun A _ => hf.1 A) (Finset.sum_nonneg fun B _ => hg.1 B)
    have hv1 : v ≤ 1 := by
      have h0 := hUstar_min ∅ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => (Finset.notMem_empty _ h).elim⟩)
      have hcut0 : cutU ∅ = 1 := by simp [cutU, hf.2]
      linarith
    obtain ⟨w, hw, hval_ge⟩ := exists_flow_of_upper_bound f g hf hg v hv0 hv1
      (fun U hU => hUstar_min U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩))
    have hcut_eq : cutCap f g Ustar Ustar = v := cutCap_upper f g Ustar hUstar_up
    have hval_le : flowVal w ≤ cutCap f g Ustar Ustar := weak_cut f g w hw Ustar Ustar
    refine ⟨w, Ustar, hw, hUstar_up, by linarith, fun S₁ S₂ => ?_⟩
    by_cases hcross : ∃ A ∈ S₁, ∃ B, B ∉ S₂ ∧ A ⊆ B
    · obtain ⟨A, hA, B, hB, hAB⟩ := hcross
      have hcard_pos : 1 ≤ ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          fun p => p.1 ∈ S₁ ∧ p.2 ∉ S₂ ∧ p.1 ⊆ p.2).card :=
        Finset.card_pos.mpr ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB, hAB⟩⟩
      have hcard_r : (1 : ℝ) ≤ (((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          fun p => p.1 ∈ S₁ ∧ p.2 ∉ S₂ ∧ p.1 ⊆ p.2).card : ℝ) := by exact_mod_cast hcard_pos
      rw [hcut_eq]
      unfold cutCap
      have h1 := Finset.sum_nonneg (s := Finset.univ \ S₁) fun x _ => hf.1 x
      have h2 := Finset.sum_nonneg (s := S₂) fun x _ => hg.1 x
      linarith
    · push Not at hcross
      let U : Finset (Finset (Fin n)) := Finset.univ.filter fun B => ∃ A ∈ S₁, A ⊆ B
      have hU_up : IsUpperSet U := fun B C hB hBC => by
        obtain ⟨A, hA, hAB⟩ := (Finset.mem_filter.mp hB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, hAB.trans hBC⟩
      have hS1_sub : S₁ ⊆ U := fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, subset_rfl⟩
      have hU_sub : U ⊆ S₂ := fun B hB => by
        obtain ⟨A, hA, hAB⟩ := (Finset.mem_filter.mp hB).2
        by_contra hBN
        exact hcross A hA B hBN hAB
      have hmin_le : v ≤ cutU U := hUstar_min U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_up⟩)
      have hf_le : ∑ A ∈ Finset.univ \ U, f A ≤ ∑ A ∈ Finset.univ \ S₁, f A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff subset_rfl hS1_sub)
          fun A _ _ => hf.1 A
      have hg_le : ∑ B ∈ U, g B ≤ ∑ B ∈ S₂, g B :=
        Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun B _ _ => hg.1 B
      have hcard_nn : (0 : ℝ) ≤ (((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          fun p => p.1 ∈ S₁ ∧ p.2 ∉ S₂ ∧ p.1 ⊆ p.2).card : ℝ) := Nat.cast_nonneg _
      rw [hcut_eq]
      unfold cutCap
      dsimp only [v, cutU] at hmin_le ⊢
      linarith
  · constructor
    · intro hdom
      obtain ⟨w, hw, hval⟩ := exists_flow_of_upper_bound f g hf hg 1 zero_le_one le_rfl
        (fun U hU => by
          have h1 := Finset.sum_sdiff (Finset.subset_univ U) (f := f)
          have h2 := hdom U hU
          linarith [hf.2])
      have hle : flowVal w ≤ 1 := by
        have := weak_cut f g w hw ∅ ∅
        simpa [cutCap, hf.2] using this
      exact ⟨w, hw, le_antisymm hle hval⟩
    · rintro ⟨w, hw, hval⟩ U hU
      have hle := weak_cut f g w hw U U
      rw [hval, cutCap_upper f g U hU] at hle
      have h1 := Finset.sum_sdiff (Finset.subset_univ U) (f := f)
      linarith [hf.2]

private lemma lower_and_neg {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (hf : IsProb f) (hg : IsProb g) :
    (Dominates f g ↔
      ∀ L : Finset (Finset (Fin n)), IsLowerSet L → ∑ A ∈ L, g A ≤ ∑ A ∈ L, f A) ∧
    (¬ Dominates f g ↔
      ∃ U : Finset (Finset (Fin n)), IsUpperSet U ∧ 0 < ∑ A ∈ U, (f A - g A)) := by
  constructor
  · constructor
    · intro hdom L hL
      let U := Finset.univ \ L
      have hU : IsUpperSet U := fun A B hA hAB => by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB => ?_⟩
        exact (Finset.mem_sdiff.mp hA).2 (hL A B hB hAB)
      have h1 := Finset.sum_sdiff (Finset.subset_univ L) (f := f)
      have h2 := Finset.sum_sdiff (Finset.subset_univ L) (f := g)
      have h3 := hdom U hU
      linarith [hf.2, hg.2]
    · intro hlow U hU
      let L := Finset.univ \ U
      have hL : IsLowerSet L := fun A B hB hAB => by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA => ?_⟩
        exact (Finset.mem_sdiff.mp hB).2 (hU A B hA hAB)
      have h1 := Finset.sum_sdiff (Finset.subset_univ U) (f := f)
      have h2 := Finset.sum_sdiff (Finset.subset_univ U) (f := g)
      have h3 := hlow L hL
      linarith [hf.2, hg.2]
  · unfold Dominates
    push Not
    constructor
    · rintro ⟨U, hU, hlt⟩; exact ⟨U, hU, by rw [Finset.sum_sub_distrib]; linarith⟩
    · rintro ⟨U, hU, hlt⟩; exact ⟨U, hU, by rw [Finset.sum_sub_distrib] at hlt; linarith⟩

private lemma zero_sum_reduction {n : ℕ} (h : Finset (Fin n) → ℝ)
    (hsum : ∑ A, h A = 0) (hne : ∃ A, h A ≠ 0) :
    let S := (∑ A, |h A|) / 2
    let f := fun A => max 0 (h A / S)
    let g := fun A => max 0 (-h A / S)
    0 < S ∧ IsProb f ∧ IsProb g ∧
    ((∃ U : Finset (Finset (Fin n)), OMA.S_mo_91044_c2.IsUpperSet U ∧ 0 < ∑ A ∈ U, h A) ↔ ¬ Dominates f g) := by
  intro S f g
  have hS_pos : 0 < S := by
    obtain ⟨A0, hA0⟩ := hne
    have h1 : |h A0| ≤ ∑ A, |h A| :=
      Finset.single_le_sum (fun A _ => abs_nonneg (h A)) (Finset.mem_univ A0)
    have h2 : 0 < |h A0| := abs_pos.mpr hA0
    dsimp only [S]; linarith
  have hpos_neg : ∀ A, max 0 (h A) - max 0 (-h A) = h A := fun A => by
    rcases le_total 0 (h A) with h1 | h1
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
  have hpos_add : ∀ A, max 0 (h A) + max 0 (-h A) = |h A| := fun A => by
    rcases le_total 0 (h A) with h1 | h1
    · rw [max_eq_right h1, max_eq_left (by linarith), abs_of_nonneg h1]; ring
    · rw [max_eq_left h1, max_eq_right (by linarith), abs_of_nonpos h1]; ring
  have hsum_p : ∑ A, max 0 (h A) = S := by
    have hd : ∑ A, max 0 (h A) - ∑ A, max 0 (-h A) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hpos_neg] using hsum
    have ha : ∑ A, max 0 (h A) + ∑ A, max 0 (-h A) = ∑ A, |h A| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ => hpos_add A
    dsimp only [S]; linarith
  have hsum_n : ∑ A, max 0 (-h A) = S := by
    have ha : ∑ A, max 0 (h A) + ∑ A, max 0 (-h A) = ∑ A, |h A| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ => hpos_add A
    dsimp only [S] at hsum_p ⊢; linarith
  have hf_eq : ∀ A, f A = max 0 (h A) / S := fun A => by
    dsimp only [f]
    rcases le_total 0 (h A) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (div_nonneg h1 hS_pos.le)]
    · rw [max_eq_left h1, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h1 hS_pos.le)]
  have hg_eq : ∀ A, g A = max 0 (-h A) / S := fun A => by
    dsimp only [g]
    rcases le_total 0 (-h A) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (div_nonneg h1 hS_pos.le)]
    · rw [max_eq_left h1, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h1 hS_pos.le)]
  have hf_prob : IsProb f :=
    ⟨fun A => le_max_left _ _, by
      rw [Finset.sum_congr rfl fun A _ => hf_eq A, ← Finset.sum_div, hsum_p, div_self hS_pos.ne']⟩
  have hg_prob : IsProb g :=
    ⟨fun A => le_max_left _ _, by
      rw [Finset.sum_congr rfl fun A _ => hg_eq A, ← Finset.sum_div, hsum_n, div_self hS_pos.ne']⟩
  have hfg_diff : ∀ A, f A - g A = h A / S := fun A => by
    rw [hf_eq A, hg_eq A, ← sub_div, hpos_neg A]
  refine ⟨hS_pos, hf_prob, hg_prob, ?_⟩
  rw [(lower_and_neg f g hf_prob hg_prob).2]
  constructor <;> rintro ⟨U, hU, hlt⟩ <;> refine ⟨U, hU, ?_⟩
  · rw [Finset.sum_congr rfl fun A _ => hfg_diff A, ← Finset.sum_div]
    exact div_pos hlt hS_pos
  · rw [Finset.sum_congr rfl fun A _ => hfg_diff A, ← Finset.sum_div] at hlt
    exact (div_pos_iff_of_pos_right hS_pos).mp hlt

end OMA.P_mo_91044_c2

theorem OMA.solution : type_of% @OMA.S_mo_91044_c2.main :=
  ⟨fun n f g hf hg =>
    OMA.P_mo_91044_c2.strassen_finite (fun A B : Finset (Fin n) => A ⊆ B) (fun _ => subset_rfl)
      (fun _ _ _ h1 h2 => h1.trans h2) f g hf.1 hg.1 hf.2 hg.2,
   fun _ f g hf hg => OMA.P_mo_91044_c2.max_flow_min_cut f g hf hg,
   fun _ f g hf hg => OMA.P_mo_91044_c2.lower_and_neg f g hf hg,
   fun _ h hsum hne => OMA.P_mo_91044_c2.zero_sum_reduction h hsum hne,
   fun _ _ hA => by simpa using hA.sperner⟩
