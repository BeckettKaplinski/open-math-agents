import OMAStatements.S_mo_33359_c2

open scoped BigOperators
open OMA.S_mo_33359_c2 Equiv Matrix

namespace OMA.P_mo_33359_c2

open scoped Classical

private lemma fin_Iic_zero {m : ℕ} : Finset.Iic (0 : Fin (m + 1)) = {0} := by
  ext x; simp

private lemma multiset_ofFn_eq_map_univ {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f : Multiset ℕ) = Finset.univ.val.map f := by
  have hl : List.ofFn f = (List.finRange n).map f := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hl]
  change ((List.finRange n : Multiset (Fin n)).map f) = Finset.univ.val.map f
  congr 1

private lemma exists_perm_of_map_eq {n : ℕ} (a b : Fin n → ℕ)
    (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ σ : Perm (Fin n), ∀ i, a i = b (σ i) := by
  have hcard : ∀ v : ℕ,
      Fintype.card {i : Fin n // a i = v} = Fintype.card {i : Fin n // b i = v} := fun v => by
    have hc := congrArg (Multiset.count v) h
    have hcnt : ∀ f : Fin n → ℕ, Multiset.count v (Finset.univ.val.map f) =
        Fintype.card {i : Fin n // f i = v} := fun f => by
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
          Fintype.card_subtype]
      congr 1; ext i; simp [eq_comm]
    rw [hcnt a, hcnt b] at hc; exact hc
  let ev : ∀ v : ℕ, {i : Fin n // a i = v} ≃ {i : Fin n // b i = v} :=
    fun v => Fintype.equivOfCardEq (hcard v)
  have hleft : ∀ {v1 v2 : ℕ} (hv : v1 = v2) (x : {i : Fin n // a i = v1}),
      ((ev v2).symm ⟨(ev v1 x).val, (ev v1 x).property.trans hv⟩).val = x.val := by
    intro v1 v2 hv x; subst hv; simp
  have hright : ∀ {v1 v2 : ℕ} (hv : v1 = v2) (y : {j : Fin n // b j = v1}),
      (ev v2 ⟨((ev v1).symm y).val, ((ev v1).symm y).property.trans hv⟩).val = y.val := by
    intro v1 v2 hv y; subst hv; simp
  let σ : Perm (Fin n) := {
    toFun := fun i => (ev (a i) ⟨i, rfl⟩).val
    invFun := fun j => ((ev (b j)).symm ⟨j, rfl⟩).val
    left_inv := fun i => hleft (ev (a i) ⟨i, rfl⟩).property.symm ⟨i, rfl⟩
    right_inv := fun j => hright ((ev (b j)).symm ⟨j, rfl⟩).property.symm ⟨j, rfl⟩
  }
  exact ⟨σ, fun i => ((ev (a i) ⟨i, rfl⟩).property).symm⟩

private lemma submatrix_pow_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α α ℤ) (e : β ≃ α) :
    ∀ t : ℕ, (M.submatrix e e) ^ t = (M ^ t).submatrix e e := by
  intro t; induction t with
  | zero => ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  | succ t ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl)

/-! ### Part 1: Partitions, Dominance Order, and Kostka Unitriangularity -/

private def domRank {n : ℕ} (lam : Part n) : ℕ :=
  ∑ k : Fin n, ∑ i ∈ Finset.Iic k, lam.toFun i

private lemma dominates_antisymm {n : ℕ} {lam mu : Part n}
    (h1 : Dominates lam mu) (h2 : Dominates mu lam) : lam = mu := by
  apply Subtype.ext; funext k; apply Fin.ext
  have heq : ∀ j : Fin n, ∑ i ∈ Finset.Iic j, mu.toFun i = ∑ i ∈ Finset.Iic j, lam.toFun i :=
    fun j => le_antisymm (h1 j) (h2 j)
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    induction k using Fin.induction with
    | zero =>
      have := heq 0
      simp only [fin_Iic_zero, Finset.sum_singleton] at this
      exact this.symm
    | succ k _ =>
      have hsucc := heq k.succ
      have hcast := heq k.castSucc
      have hIic : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
        ext x; simp only [Finset.mem_Iic, Finset.mem_insert]
        constructor
        · intro hx
          rcases lt_or_eq_of_le hx with hlt | he
          · right; exact Fin.le_castSucc_iff.mpr hlt
          · left; exact he
        · rintro (rfl | hx)
          · exact le_rfl
          · exact le_trans hx k.castSucc_lt_succ.le
      have hnot : k.succ ∉ Finset.Iic k.castSucc := by
        simp only [Finset.mem_Iic, not_le]; exact k.castSucc_lt_succ
      rw [hIic, Finset.sum_insert hnot, Finset.sum_insert hnot, hcast] at hsucc
      exact Nat.add_right_cancel hsucc.symm

private lemma domRank_lt_of_dominates_ne {n : ℕ} {lam mu : Part n}
    (hdom : Dominates lam mu) (hne : lam ≠ mu) : domRank mu < domRank lam := by
  have hex : ∃ k : Fin n, ∑ i ∈ Finset.Iic k, mu.toFun i < ∑ i ∈ Finset.Iic k, lam.toFun i := by
    by_contra h; push Not at h
    exact hne (dominates_antisymm hdom (fun k => h k))
  obtain ⟨k, hk⟩ := hex
  exact Finset.sum_lt_sum (fun j _ => hdom j) ⟨k, Finset.mem_univ k, hk⟩

private lemma nilpotent_of_strict_dom {n : ℕ} (M : Matrix (Part n) (Part n) ℤ)
    (hstrict : ∀ lam mu, M lam mu ≠ 0 → Dominates lam mu ∧ lam ≠ mu) :
    M ^ Fintype.card (Part n) = 0 := by
  have hchain : ∀ (s : ℕ) (a b : Part n), (M ^ s) a b ≠ 0 →
      ∃ f : Fin (s + 1) → Part n, f 0 = a ∧ f ⟨s, Nat.lt_succ_self s⟩ = b ∧
        StrictAnti (fun i => domRank (f i)) := by
    intro s
    induction s with
    | zero =>
      intro a b h
      simp only [pow_zero, Matrix.one_apply] at h
      split_ifs at h with hab
      · subst hab
        exact ⟨fun _ => a, rfl, rfl, fun i j hij => by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)⟩
      · exact absurd rfl h
    | succ s ih =>
      intro a b h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨f, hf0, hfs, hanti⟩ := ih a c (left_ne_zero_of_mul hc)
      have hcb := hstrict c b (right_ne_zero_of_mul hc)
      have hlt := domRank_lt_of_dominates_ne hcb.1 hcb.2
      let g : Fin (s + 2) → Part n := Fin.snoc f b
      have hg_cast : ∀ i : Fin (s + 1), g i.castSucc = f i := fun i => by simp [g]
      have hg_last : g (Fin.last (s + 1)) = b := by simp [g]
      refine ⟨g, ?_, hg_last, ?_⟩
      · change g (0 : Fin (s + 1)).castSucc = a; rw [hg_cast, hf0]
      · intro i j hij; dsimp only
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
          · rw [hg_cast, hg_cast]; exact hanti (Fin.castSucc_lt_castSucc_iff.mp hij)
          · exact absurd hij (not_lt_of_ge (Fin.le_last _))
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
          · rw [hg_last, hg_cast]
            have hle : domRank (f ⟨s, Nat.lt_succ_self s⟩) ≤ domRank (f i') :=
              hanti.antitone (show i' ≤ ⟨s, Nat.lt_succ_self s⟩ from Nat.le_of_lt_succ i'.isLt)
            rw [hfs] at hle; omega
          · exact absurd hij (not_lt_of_ge (Fin.le_last _))
  ext lam mu
  by_contra h
  obtain ⟨f, _, _, hanti⟩ := hchain (Fintype.card (Part n)) lam mu h
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (congrArg domRank hij) (ne_of_gt (hanti hlt))
    · exact absurd (congrArg domRank hij) (ne_of_lt (hanti hgt))
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at this
  omega

private lemma ssyt_entry_ge_row {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam)
    {T : (r : Fin n) × Fin (lam r) → Fin n} (hT : IsSSYT lam T)
    (r : Fin n) (c : Fin (lam r)) : r.val ≤ (T ⟨r, c⟩).val := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    induction r using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have hc' : c.val < lam r.castSucc :=
        lt_of_lt_of_le c.isLt (hlam (show r.castSucc ≤ r.succ by show r.val ≤ r.val + 1; omega))
      have h1 := ih ⟨c.val, hc'⟩
      have h2 : (T ⟨r.castSucc, ⟨c.val, hc'⟩⟩).val < (T ⟨r.succ, c⟩).val :=
        hT.2 r.castSucc r.succ (by show r.val < r.val + 1; omega) ⟨c.val, hc'⟩ c rfl
      change r.val ≤ _ at h1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)

private lemma card_row_eq {n : ℕ} (lam : Fin n → ℕ) (i : Fin n) :
    (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r) => b.1 = i).card = lam i := by
  have hset : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r) => b.1 = i) =
      Finset.univ.image (fun c : Fin (lam i) => (⟨i, c⟩ : (r : Fin n) × Fin (lam r))) := by
    ext ⟨r, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => by subst h; exact ⟨c, rfl⟩, fun ⟨_, hc'⟩ => (congrArg Sigma.fst hc').symm⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h =>
    Fin.ext (congrArg (fun z : (r : Fin n) × Fin (lam r) => z.2.val) h)),
    Finset.card_univ, Fintype.card_fin]

private lemma card_le_eq_sum {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Fin n) (k : Fin n) :
    (Finset.univ.filter fun b : α => f b ≤ k).card =
      ∑ i ∈ Finset.Iic k, (Finset.univ.filter fun b : α => f b = i).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext b; simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hb => ⟨f b, hb, rfl⟩, fun ⟨i, hi, hbi⟩ => hbi ▸ hi⟩
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun b hb1 hb2 =>
      hij ((Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2)

private lemma kostka_dominates {n : ℕ} {lam mu : Part n}
    (h : kostka n lam mu ≠ 0) : Dominates lam mu := by
  have hne : (Finset.univ.filter (p := fun T : (r : Fin n) × Fin (lam.toFun r) → Fin n =>
      IsSSYT lam.toFun T ∧ tabWeight T = mu.toFun)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero (fun hz => h (by
      have hc : kostka n lam mu =
          ((Finset.univ.filter (p := fun T : (r : Fin n) × Fin (lam.toFun r) → Fin n =>
            IsSSYT lam.toFun T ∧ tabWeight T = mu.toFun)).card : ℤ) := by
        unfold kostka
        congr 1; congr 1; ext T; simp
      rw [hc, hz]; rfl)))
  obtain ⟨T, hT⟩ := hne
  have hss := (Finset.mem_filter.mp hT).2
  intro k
  have hmu : ∑ i ∈ Finset.Iic k, mu.toFun i =
      (Finset.univ.filter fun b : (r : Fin n) × Fin (lam.toFun r) => T b ≤ k).card := by
    rw [card_le_eq_sum T k]
    exact Finset.sum_congr rfl fun i _ => (congrFun hss.2 i).symm
  have hlam : ∑ i ∈ Finset.Iic k, lam.toFun i =
      (Finset.univ.filter fun b : (r : Fin n) × Fin (lam.toFun r) => b.1 ≤ k).card := by
    rw [card_le_eq_sum Sigma.fst k]
    exact Finset.sum_congr rfl fun i _ => (card_row_eq lam.toFun i).symm
  rw [hmu, hlam]
  refine Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hge := ssyt_entry_ge_row (fun _ _ hrs => lam.property.1 hrs) hss.1 b.1 b.2
  exact le_trans hge (Finset.mem_filter.mp hb).2

private lemma kostka_diag {n : ℕ} (lam : Part n) : kostka n lam lam = 1 := by
  unfold kostka
  let T0 : (r : Fin n) × Fin (lam.toFun r) → Fin n := fun b => b.1
  have hT0_ss : IsSSYT lam.toFun T0 := ⟨fun _ _ _ _ => le_rfl, fun _ _ hr _ _ _ => hr⟩
  have hT0_wt : tabWeight T0 = lam.toFun := funext fun a => card_row_eq lam.toFun a
  have huniq : ∀ T : (r : Fin n) × Fin (lam.toFun r) → Fin n,
      IsSSYT lam.toFun T ∧ tabWeight T = lam.toFun → T = T0 := by
    intro T ⟨hss, hwt⟩
    have hge : ∀ b, b.1.val ≤ (T b).val := fun b =>
      ssyt_entry_ge_row (fun _ _ hrs => lam.property.1 hrs) hss b.1 b.2
    funext b; apply Fin.ext
    have hsub : (Finset.univ.filter fun x : (r : Fin n) × Fin (lam.toFun r) => T x ≤ b.1) ⊆
        (Finset.univ.filter fun x : (r : Fin n) × Fin (lam.toFun r) => x.1 ≤ b.1) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hge x) (Finset.mem_filter.mp hx).2⟩
    have hcard_l : (Finset.univ.filter fun x : (r : Fin n) × Fin (lam.toFun r) => T x ≤ b.1).card =
        ∑ i ∈ Finset.Iic b.1, lam.toFun i := by
      rw [card_le_eq_sum T b.1]
      exact Finset.sum_congr rfl fun i _ => congrFun hwt i
    have hcard_r : (Finset.univ.filter fun x : (r : Fin n) × Fin (lam.toFun r) => x.1 ≤ b.1).card =
        ∑ i ∈ Finset.Iic b.1, lam.toFun i := by
      rw [card_le_eq_sum Sigma.fst b.1]
      exact Finset.sum_congr rfl fun i _ => card_row_eq lam.toFun i
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_l, hcard_r])
    have hb_in : b ∈ Finset.univ.filter fun x : (r : Fin n) × Fin (lam.toFun r) => x.1 ≤ b.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← heq] at hb_in
    exact le_antisymm (Finset.mem_filter.mp hb_in).2 (hge b)
  have hset : (Finset.univ.filter (p := fun T : (r : Fin n) × Fin (lam.toFun r) → Fin n =>
      IsSSYT lam.toFun T ∧ tabWeight T = lam.toFun)) = {T0} := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq T, fun h => h ▸ ⟨hT0_ss, hT0_wt⟩⟩
  convert congrArg (fun S : Finset _ => (S.card : ℤ)) hset using 2
  · convert rfl
  · simp

/-! ### Part 2: Special Rim-Hook Tableaux ↔ Jacobi–Trudi Permutations -/

private def shiftFun {n : ℕ} (t r : Fin n) (i : Fin n) : Fin n :=
  if i = t then r
  else if h : t < i ∧ i ≤ r then ⟨i.val - 1, by omega⟩
  else i

private def shiftInvFun {n : ℕ} (t r : Fin n) (i : Fin n) : Fin n :=
  if i = r then t
  else if h : t ≤ i ∧ i < r then ⟨i.val + 1, by omega⟩
  else i

private def shiftCyc {n : ℕ} (t r : Fin n) (htr : t ≤ r) : Perm (Fin n) where
  toFun := shiftFun t r
  invFun := shiftInvFun t r
  left_inv i := by
    dsimp only [shiftFun, shiftInvFun]
    by_cases h1 : i = t
    · subst h1; simp
    · simp only [if_neg h1]
      by_cases h2 : t < i ∧ i ≤ r
      · simp only [dif_pos h2]
        have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ r := by
          intro h; have := congrArg Fin.val h; change i.val - 1 = r.val at this; omega
        rw [if_neg hne, dif_pos ⟨by change t.val ≤ i.val - 1; omega, by change i.val - 1 < r.val; omega⟩]
        exact Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      · simp only [dif_neg h2]
        have hne : i ≠ r := by
          intro h; subst h; exact h2 ⟨lt_of_le_of_ne htr (Ne.symm h1), le_rfl⟩
        rw [if_neg hne, dif_neg (fun ⟨a, b⟩ => h2 ⟨lt_of_le_of_ne a (Ne.symm h1), le_of_lt b⟩)]
  right_inv i := by
    dsimp only [shiftFun, shiftInvFun]
    by_cases h1 : i = r
    · subst h1; simp
    · simp only [if_neg h1]
      by_cases h2 : t ≤ i ∧ i < r
      · simp only [dif_pos h2]
        have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ t := by
          intro h; have := congrArg Fin.val h; change i.val + 1 = t.val at this; omega
        rw [if_neg hne, dif_pos ⟨by change t.val < i.val + 1; omega, by change i.val + 1 ≤ r.val; omega⟩]
        exact Fin.ext (by change i.val + 1 - 1 = i.val; omega)
      · simp only [dif_neg h2]
        have hne : i ≠ t := by
          intro h; subst h; exact h2 ⟨le_rfl, lt_of_le_of_ne htr h1⟩
        rw [if_neg hne, dif_neg (fun ⟨a, b⟩ => h2 ⟨le_of_lt a, lt_of_le_of_ne b h1⟩)]

private lemma sign_shiftCyc {n : ℕ} (t r : Fin n) (htr : t ≤ r) :
    Perm.sign (shiftCyc t r htr) = (-1 : ℤˣ) ^ (r.val - t.val) := by
  suffices h : ∀ (d : ℕ) (t r : Fin n) (htr : t ≤ r), r.val - t.val = d →
      Perm.sign (shiftCyc t r htr) = (-1 : ℤˣ) ^ d from h (r.val - t.val) t r htr rfl
  intro d
  induction d with
  | zero =>
    intro t r htr hd
    have heq : t = r := Fin.ext (by omega)
    subst heq
    have h1 : shiftCyc t t htr = 1 := by
      ext i; simp only [shiftCyc, Equiv.coe_fn_mk, shiftFun, Perm.coe_one, id_eq]
      by_cases hi : i = t
      · simp [hi]
      · rw [if_neg hi, dif_neg (by intro ⟨a, b⟩; exact absurd (lt_of_lt_of_le a b) (lt_irrefl _))]
    rw [h1, map_one, pow_zero]
  | succ d ih =>
    intro t r htr hd
    let t' : Fin n := ⟨t.val + 1, by omega⟩
    have ht'r : t' ≤ r := by change t.val + 1 ≤ r.val; omega
    have hfac : shiftCyc t r htr = shiftCyc t' r ht'r * Equiv.swap t t' := by
      ext i
      simp only [Perm.mul_apply, shiftCyc, Equiv.coe_fn_mk, shiftFun]
      by_cases h1 : i = t
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : i = t'
        · subst h2
          rw [Equiv.swap_apply_right,
              if_neg (by intro h; have := congrArg Fin.val h; change t.val + 1 = t.val at this; omega),
              dif_pos ⟨by change t.val < t.val + 1; omega, ht'r⟩,
              if_neg (by intro h; have := congrArg Fin.val h; change t.val = t.val + 1 at this; omega),
              dif_neg (fun ⟨a, _⟩ => by change t.val + 1 < t.val at a; omega)]
          change t.val + 1 - 1 = t.val; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2]
          have hiff : (t < i ∧ i ≤ r) ↔ (t' < i ∧ i ≤ r) := by
            constructor
            · rintro ⟨a, b⟩
              exact ⟨by change t.val + 1 < i.val; have : i.val ≠ t.val + 1 := fun h => h2 (Fin.ext h); omega, b⟩
            · rintro ⟨a, b⟩
              exact ⟨by change t.val < i.val; change t.val + 1 < i.val at a; omega, b⟩
          by_cases h3 : t < i ∧ i ≤ r
          · rw [dif_pos h3, dif_pos (hiff.mp h3)]
          · rw [dif_neg h3, dif_neg (fun h => h3 (hiff.mpr h))]
    rw [hfac, map_mul, ih t' r ht'r (by change r.val - (t.val + 1) = d; omega),
        Perm.sign_swap (by intro h; have := congrArg Fin.val h; change t.val = t.val + 1 at this; omega),
        pow_succ]

private lemma peel_antitone {n : ℕ} {s : Fin n → ℕ} (hs : Antitone s)
    {r t : Fin n} (_htr : t ≤ r) : Antitone (peel s r t) := by
  intro i j hij
  simp only [peel]
  by_cases hi1 : i < t
  · rw [if_pos hi1]
    by_cases hj1 : j < t
    · rw [if_pos hj1]; exact hs hij
    · rw [if_neg hj1]
      by_cases hj2 : j < r
      · rw [dif_pos hj2]
        exact le_trans (Nat.sub_le _ _) (hs (by show i.val ≤ j.val + 1; omega))
      · rw [dif_neg hj2]; exact Nat.zero_le _
  · rw [if_neg hi1]
    by_cases hi2 : i < r
    · rw [dif_pos hi2]
      rw [if_neg (fun h => hi1 (lt_of_le_of_lt hij h))]
      by_cases hj2 : j < r
      · rw [dif_pos hj2]
        exact Nat.sub_le_sub_right (hs (by show i.val + 1 ≤ j.val + 1; omega)) 1
      · rw [dif_neg hj2]; exact Nat.zero_le _
    · rw [dif_neg hi2, if_neg (fun h => hi1 (lt_of_le_of_lt hij h)),
          dif_neg (fun h => hi2 (lt_of_le_of_lt hij h))]

private lemma peel_zero_ge {n : ℕ} {s : Fin n → ℕ} {r t : Fin n} (htr : t ≤ r)
    (i : Fin n) (hi : r ≤ i) : peel s r t i = 0 := by
  simp only [peel]
  rw [if_neg (not_lt.mpr (le_trans htr hi)), dif_neg (not_lt.mpr hi)]

private lemma peel_shift_ineq {n : ℕ} {s : Fin n → ℕ} (hs : Antitone s)
    {r t : Fin n} (htr : t ≤ r) (hpos : 0 < s r) (hz : ∀ j : Fin n, r < j → s j = 0)
    (i : Fin n) :
    peel s r t i + (n - 1 - i.val) =
      if i = r then n - 1 - r.val
      else s (shiftInvFun t r i) + (n - 1 - (shiftInvFun t r i).val) := by
  simp only [peel, shiftInvFun]
  by_cases hir : i = r
  · subst hir
    rw [if_neg (not_lt.mpr htr), dif_neg (lt_irrefl _), if_pos rfl, zero_add]
  · simp only [if_neg hir]
    by_cases h1 : i < t
    · rw [if_pos h1, dif_neg (fun ⟨a, _⟩ => absurd (lt_of_lt_of_le h1 a) (lt_irrefl _))]
    · rw [if_neg h1]
      by_cases h2 : i < r
      · rw [dif_pos h2, dif_pos ⟨not_lt.mp h1, h2⟩]
        have hs1 : 0 < s ⟨i.val + 1, by omega⟩ :=
          lt_of_lt_of_le hpos (hs (by show i.val + 1 ≤ r.val; omega))
        change (s ⟨i.val + 1, by omega⟩ - 1) + (n - 1 - i.val) =
          s ⟨i.val + 1, by omega⟩ + (n - 1 - (i.val + 1))
        omega
      · rw [dif_neg h2, dif_neg (fun ⟨_, b⟩ => h2 b)]
        have hgt : r < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hir)
        rw [hz i hgt]

/-- State starting at top `d` rows (peeling rows `d - 1, d - 2, ..., 0`). -/
private def srhtStateFrom {n : ℕ} (d : ℕ) (s : Fin n → ℕ) (target : Fin n → Fin n) : ℕ → (Fin n → ℕ)
  | 0 => s
  | m + 1 =>
    let st := srhtStateFrom d s target m
    if hm : m < d then
      if hd : d ≤ n then
        let r : Fin n := ⟨d - 1 - m, by omega⟩
        if 0 < st r then peel st r (target r) else st
      else st
    else st

private lemma srhtStateFrom_n {n : ℕ} (lam : Fin n → ℕ) (target : Fin n → Fin n) (m : ℕ) :
    srhtStateFrom n lam target m = srhtState lam target m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [srhtStateFrom, srhtState, ih, dif_pos (le_refl n)]

private lemma srhtStateFrom_succ_step {n : ℕ} (d : ℕ) (hd : d < n)
    (s : Fin n → ℕ) (target : Fin n → Fin n) (m : ℕ) :
    let r : Fin n := ⟨d, hd⟩
    srhtStateFrom (d + 1) s target (m + 1) =
      srhtStateFrom d (if 0 < s r then peel s r (target r) else s) target m := by
  induction m with
  | zero =>
    simp only [srhtStateFrom, dif_pos (Nat.zero_lt_succ d), dif_pos (show d + 1 ≤ n by omega)]
    have hfin : (⟨d + 1 - 1 - 0, by omega⟩ : Fin n) = ⟨d, hd⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin]; rfl
  | succ m ih =>
    change (let st := srhtStateFrom (d + 1) s target (m + 1)
      if hm : m + 1 < d + 1 then
        if hdn : d + 1 ≤ n then
          let r' : Fin n := ⟨d + 1 - 1 - (m + 1), by omega⟩
          if 0 < st r' then peel st r' (target r') else st
        else st
      else st) = _
    rw [ih]
    by_cases hm : m < d
    · simp only [srhtStateFrom, dif_pos (show m + 1 < d + 1 by omega), dif_pos (show d + 1 ≤ n by omega),
        dif_pos hm, dif_pos (show d ≤ n by omega)]
      have hfin : (⟨d + 1 - 1 - (m + 1), by omega⟩ : Fin n) = ⟨d - 1 - m, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
    · simp only [srhtStateFrom, dif_neg (show ¬ m + 1 < d + 1 by omega), dif_neg hm]

private lemma srhtStateFrom_congr {n : ℕ} (d : ℕ) (s : Fin n → ℕ) (t1 t2 : Fin n → Fin n)
    (m : ℕ) (heq : ∀ r : Fin n, d - m ≤ r.val → r.val < d → t1 r = t2 r) :
    srhtStateFrom d s t1 m = srhtStateFrom d s t2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev := ih (fun r h1 h2 => heq r (by omega) h2)
    simp only [srhtStateFrom, hprev]
    split_ifs with hm hd hpos
    · rw [heq ⟨d - 1 - m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
    · rfl
    · rfl
    · rfl

private lemma srht_perm_bijection {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    ∃ e : { target : Fin n → Fin n // IsSRHT lam target } ≃
          { σ : Perm (Fin n) // ∀ i : Fin n, i.val ≤ lam i + (σ i).val },
      ∀ x,
        Perm.sign (e x).val = (-1 : ℤˣ) ^ srhtHt x.val ∧
        (Finset.univ.val.map (srhtLenAt lam x.val)) =
          (Finset.univ.val.map fun i : Fin n => lam i + (e x).val.toFun i - i.val) := by
  have haux : ∀ (d : ℕ), d ≤ n → ∀ (s : Fin n → ℕ), Antitone s →
      (∀ i : Fin n, d ≤ i.val → s i = 0) →
      ∃ e : { target : Fin n → Fin n //
                (∀ i : Fin n, d ≤ i.val → target i = i) ∧
                (∀ r : Fin n, r.val < d →
                  let sr := srhtStateFrom d s target (d - 1 - r.val)
                  if 0 < sr r then target r ≤ r else target r = r) } ≃
            { σ : Perm (Fin n) //
                (∀ i : Fin n, d ≤ i.val → σ i = i) ∧
                (∀ i : Fin n, i.val ≤ s i + (σ i).val) },
        ∀ x,
          Perm.sign (e x).val =
            (-1 : ℤˣ) ^ (∑ r : Fin n, (r.val - (x.val r).val)) ∧
          (Finset.univ.val.map fun r : Fin n =>
            if r.val < d then
              let sr := srhtStateFrom d s x.val (d - 1 - r.val)
              if 0 < sr r then sr (x.val r) + (r.val - (x.val r).val) else 0
            else 0) =
          (Finset.univ.val.map fun i : Fin n =>
            s i + (e x).val.toFun i - i.val) := by
    intro d
    induction d with
    | zero =>
      intro _ s _ hzero
      refine ⟨{
        toFun := fun _ => ⟨1, fun _ _ => rfl, fun i => by simp [hzero i (Nat.zero_le _)]⟩
        invFun := fun _ => ⟨id, fun _ _ => rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
        left_inv := fun ⟨t, ht, _⟩ => Subtype.ext (funext fun i => (ht i (Nat.zero_le _)).symm)
        right_inv := fun ⟨σ, hσ, _⟩ => Subtype.ext (by ext i; exact congrArg Fin.val (hσ i (Nat.zero_le _)).symm)
      }, fun x => ?_⟩
      refine ⟨?_, ?_⟩
      · have ht : x.val = id := funext fun i => x.property.1 i (Nat.zero_le _)
        simp [ht]
      · simp only [Nat.not_lt_zero, ↓reduceIte]
        congr 1; funext i; simp [hzero i (Nat.zero_le _)]
    | succ d ih =>
      intro hd s hs hzero
      let r : Fin n := ⟨d, hd⟩
      have hsr_zero : ∀ i : Fin n, r < i → s i = 0 := fun i hi => hzero i (by change d < i.val at hi; omega)
      -- Choose next state depending on whether s r > 0
      by_cases hpos : 0 < s r
      · -- Branch on t = target r ∈ {t : Fin n // t ≤ r}
        let s' : Fin n → (Fin n → ℕ) := fun t => peel s r t
        have hs'_anti : ∀ t : Fin n, t ≤ r → Antitone (s' t) := fun t htr => peel_antitone hs htr
        have hs'_zero : ∀ t : Fin n, t ≤ r → ∀ i : Fin n, d ≤ i.val → s' t i = 0 := fun t htr i hi =>
          peel_zero_ge htr i (by show d ≤ i.val; exact hi)
        have hIH := fun (t : {t : Fin n // t ≤ r}) =>
          ih (Nat.le_of_succ_le hd) (s' t.val) (hs'_anti t.val t.property) (hs'_zero t.val t.property)
        let eSub := fun t => (hIH t).choose
        have hSub := fun t => (hIH t).choose_spec
        -- Build bijection via Sigma over t : {t // t ≤ r}
        let A := { target : Fin n → Fin n //
          (∀ i : Fin n, d + 1 ≤ i.val → target i = i) ∧
          (∀ q : Fin n, q.val < d + 1 →
            let sq := srhtStateFrom (d + 1) s target (d + 1 - 1 - q.val)
            if 0 < sq q then target q ≤ q else target q = q) }
        let B := { σ : Perm (Fin n) //
          (∀ i : Fin n, d + 1 ≤ i.val → σ i = i) ∧
          (∀ i : Fin n, i.val ≤ s i + (σ i).val) }
        let T := { t : Fin n // t ≤ r }
        let hsig_eq_A : A ≃ Σ t : T, { target' : Fin n → Fin n //
            (∀ i : Fin n, d ≤ i.val → target' i = i) ∧
            (∀ q : Fin n, q.val < d →
              let sq := srhtStateFrom d (s' t.val) target' (d - 1 - q.val)
              if 0 < sq q then target' q ≤ q else target' q = q) } := {
          toFun := fun x =>
            have htr : x.val r ≤ r := by
              have hq := x.property.2 r (by change d < d + 1; omega)
              have hidx : d + 1 - 1 - r.val = 0 := by change d + 1 - 1 - d = 0; omega
              simp only [hidx, srhtStateFrom, if_pos hpos] at hq
              exact hq
            let target' : Fin n → Fin n := fun i => if i = r then i else x.val i
            ⟨⟨x.val r, htr⟩, ⟨target', fun i hi => by
              by_cases hir : i = r
              · simp [target', hir]
              · simp only [target', if_neg hir]
                exact x.property.1 i (by have : i.val ≠ d := fun h => hir (Fin.ext h); omega),
              fun q hq => by
                have hqr : q ≠ r := fun h => by have := congrArg Fin.val h; change q.val = d at this; omega
                have hst : srhtStateFrom d (s' (x.val r)) target' (d - 1 - q.val) =
                    srhtStateFrom (d + 1) s x.val (d + 1 - 1 - q.val) := by
                  have h1 : d + 1 - 1 - q.val = (d - 1 - q.val) + 1 := by omega
                  rw [h1, srhtStateFrom_succ_step d hd s x.val, if_pos hpos]
                  exact srhtStateFrom_congr d (s' (x.val r)) target' x.val (d - 1 - q.val)
                    (fun u _ hu => by
                      have hur : u ≠ r := fun h => by have := congrArg Fin.val h; change u.val = d at this; omega
                      simp [target', hur])
                have hx := x.property.2 q (by omega)
                dsimp only
                rw [hst]
                simpa [target', hqr] using hx⟩⟩
          invFun := fun ⟨t, y⟩ =>
            let target : Fin n → Fin n := fun i => if i = r then t.val else y.val i
            ⟨target, fun i hi => by
              have hir : i ≠ r := fun h => by have := congrArg Fin.val h; change i.val = d at this; omega
              simp only [target, if_neg hir]; exact y.property.1 i (by omega),
              fun q hq => by
                by_cases hqr : q = r
                · subst hqr
                  have hidx : d + 1 - 1 - r.val = 0 := by change d + 1 - 1 - d = 0; omega
                  simp only [hidx, srhtStateFrom, if_pos hpos, target, if_pos rfl]
                  exact t.property
                · have hqd : q.val < d := by have : q.val ≠ d := fun h => hqr (Fin.ext h); omega
                  have hst : srhtStateFrom (d + 1) s target (d + 1 - 1 - q.val) =
                      srhtStateFrom d (s' t.val) y.val (d - 1 - q.val) := by
                    have h1 : d + 1 - 1 - q.val = (d - 1 - q.val) + 1 := by omega
                    rw [h1, srhtStateFrom_succ_step d hd s target, if_pos hpos]
                    have ht_r : target r = t.val := by simp [target]
                    change srhtStateFrom d (peel s r (target r)) target (d - 1 - q.val) = _
                    rw [ht_r]
                    exact srhtStateFrom_congr d (s' t.val) target y.val (d - 1 - q.val)
                      (fun u _ hu => by
                        have hur : u ≠ r := fun h => by have := congrArg Fin.val h; change u.val = d at this; omega
                        simp [target, hur])
                  have hy := y.property.2 q hqd
                  dsimp only
                  rw [hst]
                  simpa [target, hqr] using hy⟩
          left_inv := fun ⟨target, _⟩ => Subtype.ext (funext fun i => by
            by_cases hir : i = r <;> simp [hir])
          right_inv := fun ⟨⟨t, htr⟩, ⟨target', ht'⟩⟩ => by
            have h2 : (fun i : Fin n => if i = r then i else if i = r then t else target' i) = target' :=
              funext fun i => by
                by_cases hir : i = r
                · subst hir; simp [ht'.1 r (le_refl d)]
                · simp [hir]
            have h1 : (if r = r then t else target' r) = t := if_pos rfl
            apply Sigma.ext
            · exact Subtype.ext h1
            · apply (Subtype.heq_iff_coe_eq (fun u => by simp only [ite_true])).mpr
              exact h2
        }
        let hsig_eq_B : (Σ t : T, { σ' : Perm (Fin n) //
            (∀ i : Fin n, d ≤ i.val → σ' i = i) ∧
            (∀ i : Fin n, i.val ≤ s' t.val i + (σ' i).val) }) ≃ B := {
          toFun := fun ⟨t, σ'⟩ =>
            let σ : Perm (Fin n) := σ'.val * shiftCyc t.val r t.property
            ⟨σ, fun i hi => by
              have hfix_cyc : shiftCyc t.val r t.property i = i := by
                simp only [shiftCyc, Equiv.coe_fn_mk, shiftFun]
                have h1 : i ≠ t.val := fun h => by have hv : i.val = t.val.val := congrArg Fin.val h; have := t.property; change t.val.val ≤ d at this; omega
                rw [if_neg h1, dif_neg (fun ⟨_, b⟩ => by change i.val ≤ d at b; omega)]
              change σ'.val (shiftCyc t.val r t.property i) = i
              rw [hfix_cyc]; exact σ'.property.1 i (by omega),
              fun i => by
                let j := shiftCyc t.val r t.property i
                have hinv : shiftInvFun t.val r j = i := (shiftCyc t.val r t.property).left_inv i
                have hpb := peel_shift_ineq hs t.property hpos hsr_zero j
                rw [hinv] at hpb
                by_cases hjr : j = r
                · have hit : i = t.val := by
                    have hleft : shiftInvFun t.val r j = i := hinv
                    rw [hjr] at hleft
                    simpa [shiftInvFun] using hleft.symm
                  have hσi : σ i = r := by
                    change σ'.val j = r; rw [hjr]; exact σ'.property.1 r (le_refl d)
                  rw [hit, show (σ t.val).val = d by
                    have : σ t.val = r := by rwa [← hit]
                    exact congrArg Fin.val this]
                  have := t.property; change t.val.val ≤ d at this; omega
                · rw [if_neg hjr] at hpb
                  have hσ' := σ'.property.2 j
                  have hle : j.val ≤ s' t.val j + (σ'.val j).val := hσ'
                  have hσeq : σ i = σ'.val j := rfl
                  have := (σ'.val j).isLt; have := i.isLt; have := j.isLt
                  rw [hσeq]; change j.val ≤ peel s r t.val j + (σ'.val j).val at hle
                  omega⟩
          invFun := fun σ =>
            let t : Fin n := σ.val.symm r
            have htr : t ≤ r := by
              by_contra hgt; push Not at hgt
              have hfix : σ.val t = t := σ.property.1 t (by change d < t.val at hgt; omega)
              have hrt : σ.val t = r := σ.val.apply_symm_apply r
              exact absurd (hfix.symm.trans hrt) (ne_of_gt hgt)
            let σ' : Perm (Fin n) := σ.val * (shiftCyc t r htr)⁻¹
            ⟨⟨t, htr⟩, ⟨σ', fun i hi => by
              change σ.val (shiftInvFun t r i) = i
              by_cases hir : i = r
              · subst hir; simp only [shiftInvFun]; exact σ.val.apply_symm_apply r
              · have hgt : d < i.val := by have : i.val ≠ d := fun h => hir (Fin.ext h); omega
                have hnot : ¬ (t ≤ i ∧ i < r) := fun ⟨_, b⟩ => by change i.val < d at b; omega
                simp only [shiftInvFun, if_neg hir, dif_neg hnot]
                exact σ.property.1 i (by omega),
              fun j => by
                by_cases hjr : j = r
                · subst hjr
                  have hval : σ' r = r := by
                    change σ.val (shiftInvFun t r r) = r
                    simp only [shiftInvFun]; exact σ.val.apply_symm_apply r
                  rw [hval]; change d ≤ s' t r + d; omega
                · have hpb := peel_shift_ineq hs htr hpos hsr_zero j
                  rw [if_neg hjr] at hpb
                  let i := shiftInvFun t r j
                  have hσi : i.val ≤ s i + (σ.val i).val := σ.property.2 i
                  change j.val ≤ peel s r t j + (σ.val i).val
                  change peel s r t j + (n - 1 - j.val) = s i + (n - 1 - i.val) at hpb
                  have := (σ.val i).isLt; have := i.isLt; have := j.isLt
                  omega⟩⟩
          left_inv := fun ⟨⟨t, htr⟩, ⟨σ', hσ'⟩⟩ => by
            have ht_eq : (σ' * shiftCyc t r htr).symm r = t := by
              apply (σ' * shiftCyc t r htr).injective
              rw [(σ' * shiftCyc t r htr).apply_symm_apply r]
              change r = σ' (shiftFun t r t)
              simp only [shiftFun]; exact (hσ'.1 r (le_refl d)).symm
            refine Sigma.ext (Subtype.ext ht_eq) ?_
            refine (Subtype.heq_iff_coe_eq (fun u => by simp only [ht_eq])).mpr ?_
            have hgen : ∀ (t1 : Fin n) (h1 : t1 ≤ r), t1 = t →
                σ' * shiftCyc t r htr * (shiftCyc t1 r h1)⁻¹ = σ' := fun t1 h1 he => by
              subst he; simp [mul_assoc]
            exact hgen _ _ ht_eq
          right_inv := fun ⟨σ, hσ⟩ => by
            apply Subtype.ext; simp [mul_assoc]
        }
        let eFull := hsig_eq_A.trans ((Equiv.sigmaCongrRight eSub).trans hsig_eq_B)
        refine ⟨eFull, fun x => ?_⟩
        let t := (hsig_eq_A x).1
        let y := (hsig_eq_A x).2
        have hxy : ∀ u : Fin n, u ≠ r → x.val u = y.val u := fun u hur => by
          change x.val u = if u = r then u else x.val u
          rw [if_neg hur]
        have hxr : x.val r = t.val := rfl
        have hspec := hSub t y
        refine ⟨?_, ?_⟩
        · have heq_val : (eFull x).val = (eSub t y).val * shiftCyc t.val r t.property := by dsimp only [eFull, hsig_eq_B, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, t, y]; rfl
          rw [heq_val]
          rw [map_mul, hspec.1, sign_shiftCyc t.val r t.property, ← pow_add]
          congr 1
          have hsum_eq : ∑ q : Fin n, (q.val - (x.val q).val) =
              (∑ q : Fin n, (q.val - (y.val q).val)) + (r.val - t.val.val) := by
            rw [← Finset.add_sum_erase Finset.univ (fun q => q.val - (x.val q).val) (Finset.mem_univ r),
                ← Finset.add_sum_erase Finset.univ (fun q => q.val - (y.val q).val) (Finset.mem_univ r)]
            have hyr : y.val r = r := y.property.1 r (le_refl d)
            rw [hxr]
            have hrest : ∑ q ∈ Finset.univ.erase r, (q.val - (x.val q).val) =
                ∑ q ∈ Finset.univ.erase r, (q.val - (y.val q).val) :=
              Finset.sum_congr rfl fun q hq => by
                have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
                rw [hxy q hqr]
            rw [hyr, Nat.sub_self, zero_add, hrest, add_comm]
          exact hsum_eq.symm
        · -- Hook length multiset equality!
          have hL_split : (Finset.univ.val.map fun q : Fin n =>
              if q.val < d + 1 then
                let sq := srhtStateFrom (d + 1) s x.val (d + 1 - 1 - q.val)
                if 0 < sq q then sq (x.val q) + (q.val - (x.val q).val) else 0
              else 0) =
              (s t.val + (r.val - t.val.val)) ::ₘ
              ((Finset.univ.erase r).val.map fun q : Fin n =>
                if q.val < d then
                  let sq := srhtStateFrom d (s' t.val) y.val (d - 1 - q.val)
                  if 0 < sq q then sq (y.val q) + (q.val - (y.val q).val) else 0
                else 0) := by
            have huniv : Finset.univ.val = r ::ₘ (Finset.univ.erase r).val := by
              rw [← Finset.cons_val (Finset.notMem_erase r Finset.univ), Finset.cons_eq_insert,
                  Finset.insert_erase (Finset.mem_univ r)]
            conv_lhs => rw [huniv, Multiset.map_cons]
            have hhead : (if r.val < d + 1 then
                let sq := srhtStateFrom (d + 1) s x.val (d + 1 - 1 - r.val)
                if 0 < sq r then sq (x.val r) + (r.val - (x.val r).val) else 0
              else 0) = s t.val + (r.val - t.val.val) := by
              have hidx : d + 1 - 1 - r.val = 0 := by change d + 1 - 1 - d = 0; omega
              simp only [show r.val < d + 1 by change d < d + 1; omega, ↓reduceIte, hidx, srhtStateFrom, hpos, hxr]
            rw [hhead]; congr 1
            refine Multiset.map_congr rfl fun q hq => ?_
            have hqr : q ≠ r := (Finset.mem_erase.mp (Finset.mem_def.mpr hq)).1
            have hiff : q.val < d + 1 ↔ q.val < d := by
              have : q.val ≠ d := fun h => hqr (Fin.ext h); omega
            by_cases hqd : q.val < d
            · rw [if_pos (hiff.mpr hqd), if_pos hqd]
              have hst : srhtStateFrom (d + 1) s x.val (d + 1 - 1 - q.val) =
                  srhtStateFrom d (s' t.val) y.val (d - 1 - q.val) := by
                have h1 : d + 1 - 1 - q.val = (d - 1 - q.val) + 1 := by omega
                rw [h1, srhtStateFrom_succ_step d hd s x.val, if_pos hpos]
                change srhtStateFrom d (s' t.val) x.val (d - 1 - q.val) = srhtStateFrom d (s' t.val) y.val (d - 1 - q.val)
                exact srhtStateFrom_congr d (s' t.val) x.val y.val (d - 1 - q.val)
                  (fun u _ hu => by
                    have hur : u ≠ r := fun h => by have := congrArg Fin.val h; change u.val = d at this; omega
                    exact hxy u hur)
              have hqy : x.val q = y.val q := hxy q hqr
              dsimp only; rw [hst, hqy]
            · rw [if_neg (fun h => hqd (hiff.mp h)), if_neg hqd]
          have hL_y : (Finset.univ.val.map fun q : Fin n =>
              if q.val < d then
                let sq := srhtStateFrom d (s' t.val) y.val (d - 1 - q.val)
                if 0 < sq q then sq (y.val q) + (q.val - (y.val q).val) else 0
              else 0) =
              0 ::ₘ ((Finset.univ.erase r).val.map fun q : Fin n =>
                if q.val < d then
                  let sq := srhtStateFrom d (s' t.val) y.val (d - 1 - q.val)
                  if 0 < sq q then sq (y.val q) + (q.val - (y.val q).val) else 0
                else 0) := by
            have huniv : Finset.univ.val = r ::ₘ (Finset.univ.erase r).val := by
              rw [← Finset.cons_val (Finset.notMem_erase r Finset.univ), Finset.cons_eq_insert,
                  Finset.insert_erase (Finset.mem_univ r)]
            conv_lhs => rw [huniv, Multiset.map_cons]
            simp [show ¬ r.val < d by change ¬ d < d; omega]
          have hR_eq : (Finset.univ.val.map fun i : Fin n =>
              s i + ((eSub t y).val * shiftCyc t.val r t.property).toFun i - i.val) =
              (s t.val + (r.val - t.val.val)) ::ₘ
              ((Finset.univ.erase r).val.map fun j : Fin n =>
                s' t.val j + (eSub t y).val.toFun j - j.val) := by
            have hreindex : (Finset.univ.val.map fun i : Fin n =>
                s i + ((eSub t y).val * shiftCyc t.val r t.property).toFun i - i.val) =
                (Finset.univ.val.map fun j : Fin n =>
                  s (shiftInvFun t.val r j) + (eSub t y).val.toFun j - (shiftInvFun t.val r j).val) := by
              have hmap_u : Finset.univ.map (shiftCyc t.val r t.property).symm.toEmbedding = Finset.univ := by
                ext x; simp
              calc _ = ((Finset.univ.map (shiftCyc t.val r t.property).symm.toEmbedding).val.map
                    fun i => s i + ((eSub t y).val * shiftCyc t.val r t.property).toFun i - i.val) :=
                  congrArg (Multiset.map _) (congrArg Finset.val hmap_u).symm
                _ = _ := by
                  rw [Finset.map_val, Multiset.map_map]
                  refine Multiset.map_congr rfl fun j _ => ?_
                  simp only [Function.comp_apply, Equiv.toEmbedding_apply]
                  change s ((shiftCyc t.val r t.property).symm j) +
                    ((eSub t y).val ((shiftCyc t.val r t.property) ((shiftCyc t.val r t.property).symm j))).val -
                    ((shiftCyc t.val r t.property).symm j).val = _
                  rw [(shiftCyc t.val r t.property).apply_symm_apply]
                  rfl
            rw [hreindex]
            have huniv : Finset.univ.val = r ::ₘ (Finset.univ.erase r).val := by
              rw [← Finset.cons_val (Finset.notMem_erase r Finset.univ), Finset.cons_eq_insert,
                  Finset.insert_erase (Finset.mem_univ r)]
            conv_lhs => rw [huniv, Multiset.map_cons]
            congr 1
            · simp only [shiftInvFun]
              have hfix_r : (eSub t y).val r = r := (eSub t y).property.1 r (le_refl d)
              change s t.val + ((eSub t y).val r).val - t.val.val = s t.val + (r.val - t.val.val)
              rw [hfix_r]; have := t.property; change t.val.val ≤ d at this; change s t.val + d - t.val.val = s t.val + (d - t.val.val); omega
            · refine Multiset.map_congr rfl fun j hj => ?_
              have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_def.mpr hj)).1
              have hpb := peel_shift_ineq hs t.property hpos hsr_zero j
              rw [if_neg hjr] at hpb
              change s (shiftInvFun t.val r j) + ((eSub t y).val j).val - (shiftInvFun t.val r j).val =
                s' t.val j + ((eSub t y).val j).val - j.val
              have hjv : j.val < n := j.isLt
              have hsv : (shiftInvFun t.val r j).val < n := (shiftInvFun t.val r j).isLt
              have hle1 : j.val ≤ s' t.val j + ((eSub t y).val j).val := (eSub t y).property.2 j
              have hpb' : s' t.val j + (n - 1 - j.val) =
                  s (shiftInvFun t.val r j) + (n - 1 - (shiftInvFun t.val r j).val) := hpb
              omega
          have hR_y : (Finset.univ.val.map fun j : Fin n =>
              s' t.val j + (eSub t y).val.toFun j - j.val) =
              0 ::ₘ ((Finset.univ.erase r).val.map fun j : Fin n =>
                s' t.val j + (eSub t y).val.toFun j - j.val) := by
            have huniv : Finset.univ.val = r ::ₘ (Finset.univ.erase r).val := by
              rw [← Finset.cons_val (Finset.notMem_erase r Finset.univ), Finset.cons_eq_insert,
                  Finset.insert_erase (Finset.mem_univ r)]
            conv_lhs => rw [huniv, Multiset.map_cons]
            have hsr' : s' t.val r = 0 := hs'_zero t.val t.property r (le_refl d)
            have hfix_r : (eSub t y).val r = r := (eSub t y).property.1 r (le_refl d)
            simp [hsr', hfix_r]
          have hmid : ((Finset.univ.erase r).val.map fun q : Fin n =>
              if q.val < d then
                let sq := srhtStateFrom d (s' t.val) y.val (d - 1 - q.val)
                if 0 < sq q then sq (y.val q) + (q.val - (y.val q).val) else 0
              else 0) =
              ((Finset.univ.erase r).val.map fun j : Fin n =>
                s' t.val j + (eSub t y).val.toFun j - j.val) := by
            have hcons := hspec.2
            rw [hL_y, hR_y] at hcons
            exact (Multiset.cons_inj_right 0).mp hcons
          have heq_val : (eFull x).val = (eSub t y).val * shiftCyc t.val r t.property := by dsimp only [eFull, hsig_eq_B, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, t, y]; rfl
          rw [heq_val, hL_split, hR_eq, hmid]
      · -- Case s r = 0: target r = r and σ r = r forced!
        have hsr0 : s r = 0 := by omega
        have hs_zero' : ∀ i : Fin n, d ≤ i.val → s i = 0 := fun i hi => by
          by_cases hir : i = r
          · subst hir; exact hsr0
          · exact hzero i (by have : i.val ≠ d := fun h => hir (Fin.ext h); omega)
        obtain ⟨eSub, hSub⟩ := ih (Nat.le_of_succ_le hd) s hs hs_zero'
        let heq_A : { target : Fin n → Fin n //
            (∀ i : Fin n, d + 1 ≤ i.val → target i = i) ∧
            (∀ q : Fin n, q.val < d + 1 →
              let sq := srhtStateFrom (d + 1) s target (d + 1 - 1 - q.val)
              if 0 < sq q then target q ≤ q else target q = q) } ≃
            { target : Fin n → Fin n //
              (∀ i : Fin n, d ≤ i.val → target i = i) ∧
              (∀ q : Fin n, q.val < d →
                let sq := srhtStateFrom d s target (d - 1 - q.val)
                if 0 < sq q then target q ≤ q else target q = q) } := {
          toFun := fun x => ⟨x.val, fun i hi => by
            by_cases hir : i = r
            · subst hir
              have hq := x.property.2 r (by change d < d + 1; omega)
              have hidx : d + 1 - 1 - r.val = 0 := by change d + 1 - 1 - d = 0; omega
              simp only [hidx, srhtStateFrom, if_neg hpos] at hq
              exact hq
            · exact x.property.1 i (by have : i.val ≠ d := fun h => hir (Fin.ext h); omega),
            fun q hq => by
              have hst : srhtStateFrom d s x.val (d - 1 - q.val) =
                  srhtStateFrom (d + 1) s x.val (d + 1 - 1 - q.val) := by
                have h1 : d + 1 - 1 - q.val = (d - 1 - q.val) + 1 := by omega
                rw [h1, srhtStateFrom_succ_step d hd s x.val, if_neg hpos]
              simpa [hst] using x.property.2 q (by omega)⟩
          invFun := fun y => ⟨y.val, fun i hi => y.property.1 i (by omega),
            fun q hq => by
              by_cases hqr : q = r
              · subst hqr
                have hidx : d + 1 - 1 - r.val = 0 := by change d + 1 - 1 - d = 0; omega
                simp only [hidx, srhtStateFrom, if_neg hpos]
                exact y.property.1 r (le_refl d)
              · have hqd : q.val < d := by have : q.val ≠ d := fun h => hqr (Fin.ext h); omega
                have hst : srhtStateFrom (d + 1) s y.val (d - q.val) =
                    srhtStateFrom d s y.val (d - 1 - q.val) := by
                  have h1 : d - q.val = (d - 1 - q.val) + 1 := by omega
                  rw [h1, srhtStateFrom_succ_step d hd s y.val, if_neg hpos]
                dsimp only
                rw [show d + 1 - 1 - q.val = d - q.val by omega, hst]
                exact y.property.2 q hqd⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
        }
        let heq_B : { σ : Perm (Fin n) //
            (∀ i : Fin n, d ≤ i.val → σ i = i) ∧
            (∀ i : Fin n, i.val ≤ s i + (σ i).val) } ≃
            { σ : Perm (Fin n) //
              (∀ i : Fin n, d + 1 ≤ i.val → σ i = i) ∧
              (∀ i : Fin n, i.val ≤ s i + (σ i).val) } := {
          toFun := fun x => ⟨x.val, fun i hi => x.property.1 i (by omega), x.property.2⟩
          invFun := fun y => ⟨y.val, fun i hi => by
            by_cases hir : i = r
            · subst hir
              have hge : d ≤ (y.val r).val := by
                have := y.property.2 r; rw [hsr0, zero_add] at this; exact this
              have hlt : (y.val r).val < d + 1 := by
                by_contra hc; push Not at hc
                have := y.property.1 (y.val r) hc
                have heq : y.val r = r := y.val.injective this
                rw [heq] at hc; change d + 1 ≤ d at hc; omega
              exact Fin.ext (by change (y.val r).val = d; change d ≤ (y.val r).val at hge; omega)
            · exact y.property.1 i (by have : i.val ≠ d := fun h => hir (Fin.ext h); omega),
            y.property.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
        }
        refine ⟨heq_A.trans (eSub.trans heq_B), fun x => ?_⟩
        have hspec := hSub (heq_A x)
        have hval_A : (heq_A x).val = x.val := by dsimp only [heq_A]; rfl
        refine ⟨by dsimp only [Equiv.trans_apply, heq_B]; rw [← hval_A]; exact hspec.1, ?_⟩
        have hmap_eq : (Finset.univ.val.map fun q : Fin n =>
            if q.val < d + 1 then
              let sq := srhtStateFrom (d + 1) s x.val (d + 1 - 1 - q.val)
              if 0 < sq q then sq (x.val q) + (q.val - (x.val q).val) else 0
            else 0) =
            (Finset.univ.val.map fun q : Fin n =>
              if q.val < d then
                let sq := srhtStateFrom d s x.val (d - 1 - q.val)
                if 0 < sq q then sq (x.val q) + (q.val - (x.val q).val) else 0
              else 0) := by
          refine Multiset.map_congr rfl fun q _ => ?_
          by_cases hqr : q = r
          · have hqv : q.val = d := congrArg Fin.val hqr
            have hidx : d + 1 - 1 - q.val = 0 := by omega
            have hsr0' : s q = 0 := hqr ▸ hsr0
            have hnotp : ¬ 0 < s r := hpos
            simp only [if_pos (show q.val < d + 1 by omega), if_neg (show ¬ q.val < d by omega), hidx,
              srhtStateFrom, hsr0', lt_self_iff_false, ite_false]
          · have hiff : q.val < d + 1 ↔ q.val < d := by
              have : q.val ≠ d := fun h => hqr (Fin.ext h); omega
            by_cases hqd : q.val < d
            · rw [if_pos (hiff.mpr hqd), if_pos hqd]
              have h1 : d + 1 - 1 - q.val = (d - 1 - q.val) + 1 := by omega
              rw [h1, srhtStateFrom_succ_step d hd s x.val, if_neg hpos]
            · rw [if_neg (fun h => hqd (hiff.mp h)), if_neg hqd]
        rw [hmap_eq]; dsimp only [Equiv.trans_apply, heq_B]; exact hspec.2
  -- Specialize d = n!
  obtain ⟨e, he⟩ := haux n (le_refl n) lam hlam (fun i hi => absurd hi (not_le_of_gt i.isLt))
  let e1 : { target : Fin n → Fin n // IsSRHT lam target } ≃
      { target : Fin n → Fin n //
        (∀ i : Fin n, n ≤ i.val → target i = i) ∧
        (∀ r : Fin n, r.val < n →
          let sr := srhtStateFrom n lam target (n - 1 - r.val)
          if 0 < sr r then target r ≤ r else target r = r) } := {
    toFun := fun x => ⟨x.val, fun i hi => absurd hi (not_le_of_gt i.isLt),
      fun r _ => by simpa [srhtStateFrom_n] using x.property r⟩
    invFun := fun y => ⟨y.val, fun r => by simpa [srhtStateFrom_n] using y.property.2 r r.isLt⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
  }
  let e2 : { σ : Perm (Fin n) //
      (∀ i : Fin n, n ≤ i.val → σ i = i) ∧
      (∀ i : Fin n, i.val ≤ lam i + (σ i).val) } ≃
      { σ : Perm (Fin n) // ∀ i : Fin n, i.val ≤ lam i + (σ i).val } := {
    toFun := fun x => ⟨x.val, x.property.2⟩
    invFun := fun y => ⟨y.val, fun i hi => absurd hi (not_le_of_gt i.isLt), y.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
  }
  refine ⟨e1.trans (e.trans e2), fun x => ?_⟩
  have hspec := he (e1 x)
  refine ⟨hspec.1, ?_⟩
  have hL : (Finset.univ.val.map (srhtLenAt lam x.val)) =
      (Finset.univ.val.map fun r : Fin n =>
        if r.val < n then
          let sr := srhtStateFrom n lam (e1 x).val (n - 1 - r.val)
          if 0 < sr r then sr ((e1 x).val r) + (r.val - ((e1 x).val r).val) else 0
        else 0) :=
    Multiset.map_congr rfl fun r _ => by simp [srhtLenAt, srhtStateFrom_n, e1, r.isLt]
  rw [hL]; exact hspec.2

private def sortDesc {n : ℕ} (f : Fin n → ℕ) : Fin n → ℕ :=
  let s := (Finset.univ.val.map f).sort (· ≥ ·)
  fun i => s.getD i.val 0

private lemma sortDesc_eq_of_map_eq {n : ℕ} {f g : Fin n → ℕ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : sortDesc f = sortDesc g := by
  simp only [sortDesc, h]

private lemma sortDesc_antitone {n : ℕ} (f : Fin n → ℕ) : Antitone (sortDesc f) := by
  intro i j hij
  simp only [sortDesc]
  set s := (Finset.univ.val.map f).sort (· ≥ ·)
  have hlen : s.length = n := by
    rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hpair : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hi : i.val < s.length := by omega
  have hj : j.val < s.length := by omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  rcases lt_or_eq_of_le hij with hlt | heq
  · exact List.pairwise_iff_getElem.mp hpair i.val j.val hi hj hlt
  · subst heq; exact le_rfl

private lemma sortDesc_eq_self_of_antitone {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) :
    sortDesc f = f := by
  have hperm : ((Finset.univ.val.map f).sort (· ≥ ·)).Perm (List.ofFn f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, multiset_ofFn_eq_map_univ]
  have hpair1 : ((Finset.univ.val.map f).sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hpair2 : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hf (show (⟨i, by simpa using hi⟩ : Fin n) ≤ ⟨j, by simpa using hj⟩ from Nat.le_of_lt hij)
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpair1 hpair2
  funext i; simp only [sortDesc, heq]
  have hi : i.val < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

private lemma sortDesc_perm_map {n : ℕ} (f : Fin n → ℕ) :
    Finset.univ.val.map (sortDesc f) = Finset.univ.val.map f := by
  have hlist : List.ofFn (sortDesc f) = (Finset.univ.val.map f).sort (· ≥ ·) := by
    have hlen : ((Finset.univ.val.map f).sort (· ≥ ·)).length = n := by
      rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, sortDesc]
      exact List.getD_eq_getElem _ _ hi2
  calc Finset.univ.val.map (sortDesc f)
      = (List.ofFn (sortDesc f) : Multiset ℕ) := (multiset_ofFn_eq_map_univ _).symm
    _ = ((Finset.univ.val.map f).sort (· ≥ ·) : Multiset ℕ) := by rw [hlist]
    _ = Finset.univ.val.map f := Multiset.sort_eq _ _

private lemma sum_Iic_le_sum_Iic_sortDesc {n : ℕ} (f : Fin n → ℕ) (k : Fin n) :
    ∑ i ∈ Finset.Iic k, f i ≤ ∑ i ∈ Finset.Iic k, sortDesc f i := by
  set s := (Finset.univ.val.map f).sort (· ≥ ·)
  have hmap := sortDesc_perm_map f
  -- Sum of any (k+1)-subset of f is ≤ sum of first (k+1) entries of sortDesc f
  have hsub : (Finset.Iic k).val.map f ≤ Finset.univ.val.map (sortDesc f) := by
    rw [hmap]; exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _))
  -- Prove by contradiction or induction using Finset.Iic k = {0..k}
  suffices h : ∀ (T : Finset (Fin n)), T.card = k.val + 1 →
      ∑ i ∈ T, f i ≤ ∑ i ∈ Finset.Iic k, sortDesc f i by
    exact h (Finset.Iic k) (Fin.card_Iic k)
  intro T hT
  -- Construct bijection between sortDesc f and f via Multiset.coe_eq_coe
  -- Direct bijection using exists_perm_of_map_eq
  -- Actually simpler: ∀ g : Fin n → ℕ antitone, ∀ S : Finset (Fin n), S.card = k+1 → ∑_{i∈S} g i ≤ ∑_{i∈Iic k} g i
  have hanti_top : ∀ (g : Fin n → ℕ), Antitone g → ∀ (S : Finset (Fin n)), S.card = k.val + 1 →
      ∑ i ∈ S, g i ≤ ∑ i ∈ Finset.Iic k, g i := by
    intro g hg S hS
    have hcard_Iic : (Finset.Iic k).card = k.val + 1 := Fin.card_Iic k
    have hcd : (S \ Finset.Iic k).card = (Finset.Iic k \ S).card := by
      have := Finset.card_sdiff_add_card_inter S (Finset.Iic k)
      have := Finset.card_sdiff_add_card_inter (Finset.Iic k) S
      rw [Finset.inter_comm] at this; omega
    have hsplit1 : ∑ i ∈ S, g i = ∑ i ∈ S \ Finset.Iic k, g i + ∑ i ∈ S ∩ Finset.Iic k, g i :=
      (Finset.sum_sdiff (Finset.inter_subset_left : S ∩ Finset.Iic k ⊆ S)).symm
        |> fun h => by rwa [Finset.sdiff_inter_self_left] at h
    have hsplit2 : ∑ i ∈ Finset.Iic k, g i =
        ∑ i ∈ Finset.Iic k \ S, g i + ∑ i ∈ S ∩ Finset.Iic k, g i := by
      have := (Finset.sum_sdiff (f := g) (Finset.inter_subset_right : S ∩ Finset.Iic k ⊆ Finset.Iic k)).symm
      rwa [Finset.sdiff_inter_self_right] at this
    rw [hsplit1, hsplit2]; refine Nat.add_le_add_right ?_ _
    calc ∑ i ∈ S \ Finset.Iic k, g i
        ≤ ∑ _i ∈ S \ Finset.Iic k, g k :=
          Finset.sum_le_sum fun i hi => hg (le_of_lt (not_le.mp fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_Iic.mpr h)))
      _ = (S \ Finset.Iic k).card * g k := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Finset.Iic k \ S).card * g k := by rw [hcd]
      _ = ∑ _i ∈ Finset.Iic k \ S, g k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Iic k \ S, g i :=
          Finset.sum_le_sum fun i hi => hg (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1)
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq f (sortDesc f) hmap.symm
  have hsum_eq : ∑ i ∈ T, f i = ∑ j ∈ T.image σ, sortDesc f j := by
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    exact Finset.sum_congr rfl fun i _ => hσ i
  rw [hsum_eq]
  exact hanti_top (sortDesc f) (sortDesc_antitone f) (T.image σ)
    (by rw [Finset.card_image_of_injective _ σ.injective, hT])

private lemma sum_Iic_le_sum_Iic_perm {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    ∑ i ∈ Finset.Iic k, i.val ≤ ∑ i ∈ Finset.Iic k, (σ i).val := by
  let S := (Finset.Iic k).image σ
  have hS : S.card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic k]
  have hcd : (S \ Finset.Iic k).card = (Finset.Iic k \ S).card := by
    have := Finset.card_sdiff_add_card_inter S (Finset.Iic k)
    have := Finset.card_sdiff_add_card_inter (Finset.Iic k) S
    rw [Finset.inter_comm] at this; rw [hS, Fin.card_Iic k] at *; omega
  rw [← Finset.sum_image (f := Fin.val) (fun _ _ _ _ h => σ.injective h)]
  change ∑ j ∈ Finset.Iic k, j.val ≤ ∑ j ∈ S, j.val
  have h1 : ∑ j ∈ Finset.Iic k, j.val = ∑ j ∈ Finset.Iic k \ S, j.val + ∑ j ∈ Finset.Iic k ∩ S, j.val := by
    have := (Finset.sum_sdiff (f := Fin.val) (Finset.inter_subset_left : Finset.Iic k ∩ S ⊆ Finset.Iic k)).symm
    rwa [Finset.sdiff_inter_self_left] at this
  have h2 : ∑ j ∈ S, j.val = ∑ j ∈ S \ Finset.Iic k, j.val + ∑ j ∈ Finset.Iic k ∩ S, j.val := by
    have := (Finset.sum_sdiff (f := Fin.val) (Finset.inter_subset_right : Finset.Iic k ∩ S ⊆ S)).symm
    rwa [Finset.sdiff_inter_self_right] at this
  rw [h1, h2]; refine Nat.add_le_add_right ?_ _
  calc ∑ j ∈ Finset.Iic k \ S, j.val
      ≤ ∑ _j ∈ Finset.Iic k \ S, k.val :=
        Finset.sum_le_sum fun j hj => show j ≤ k from Finset.mem_Iic.mp (Finset.mem_sdiff.mp hj).1
    _ = (Finset.Iic k \ S).card * k.val := by rw [Finset.sum_const, smul_eq_mul]
    _ = (S \ Finset.Iic k).card * k.val := by rw [hcd]
    _ = ∑ _j ∈ S \ Finset.Iic k, k.val := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ S \ Finset.Iic k, j.val :=
        Finset.sum_le_sum fun j hj => by
          have : ¬ j ≤ k := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_Iic.mpr h)
          exact le_of_lt (not_le.mp this)

private lemma kostkaInv_eq_perm_sum {n : ℕ} (mu lam : Part n) :
    kostkaInv n mu lam =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) =>
        (∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val) ∧
        sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) = mu.toFun),
        ((Perm.sign σ : ℤ)) := by
  unfold kostkaInv
  obtain ⟨e, he⟩ := srht_perm_bijection lam.toFun (fun _ _ hrs => lam.property.1 hrs)
  have hconv : (letI := Classical.decPred (fun target : Fin n → Fin n =>
        IsSRHT lam.toFun target ∧ srhtContent lam.toFun target = mu.toFun)
      ∑ target ∈ Finset.univ.filter (fun target =>
          IsSRHT lam.toFun target ∧ srhtContent lam.toFun target = mu.toFun),
        (-1 : ℤ) ^ srhtHt target) =
      ∑ target ∈ Finset.univ.filter (fun target : Fin n → Fin n =>
          IsSRHT lam.toFun target ∧ srhtContent lam.toFun target = mu.toFun),
        (-1 : ℤ) ^ srhtHt target := by
    refine Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
  rw [hconv]
  refine Finset.sum_bij (fun t ht => (e ⟨t, (Finset.mem_filter.mp ht).2.1⟩).val) ?_ ?_ ?_ ?_
  · intro t ht
    have hmem := (Finset.mem_filter.mp ht).2
    have hspec := he ⟨t, hmem.1⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e ⟨t, hmem.1⟩).property, ?_⟩
    have hm : Finset.univ.val.map (srhtLenAt lam.toFun t) =
        Finset.univ.val.map (fun i : Fin n => lam.toFun i + ((e ⟨t, hmem.1⟩).val i).val - i.val) := hspec.2
    rw [← sortDesc_eq_of_map_eq hm]
    exact hmem.2
  · intro t1 ht1 t2 ht2 hEq
    have h := e.injective (Subtype.ext hEq)
    exact congrArg Subtype.val h
  · intro σ hσ
    have hmem := (Finset.mem_filter.mp hσ).2
    let x := e.symm ⟨σ, hmem.1⟩
    have hx : e x = ⟨σ, hmem.1⟩ := e.apply_symm_apply _
    have hspec := he x
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property, ?_⟩, congrArg Subtype.val hx⟩
    change sortDesc (srhtLenAt lam.toFun x.val) = mu.toFun
    rw [sortDesc_eq_of_map_eq hspec.2, hx]
    exact hmem.2
  · intro t ht
    have hspec := he ⟨t, (Finset.mem_filter.mp ht).2.1⟩
    rw [hspec.1]
    simp

private lemma kostkaInv_dominates {n : ℕ} {lam mu : Part n}
    (h : kostkaInv n lam mu ≠ 0) : Dominates lam mu := by
  rw [kostkaInv_eq_perm_sum] at h
  obtain ⟨σ, hσ, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ⟨hcond, hsort⟩ := (Finset.mem_filter.mp hσ).2
  intro k
  let c : Fin n → ℕ := fun i => mu.toFun i + (σ i).val - i.val
  have h1 : ∑ i ∈ Finset.Iic k, mu.toFun i ≤ ∑ i ∈ Finset.Iic k, c i := by
    have hadd : ∑ i ∈ Finset.Iic k, c i + ∑ i ∈ Finset.Iic k, i.val =
        ∑ i ∈ Finset.Iic k, mu.toFun i + ∑ i ∈ Finset.Iic k, (σ i).val := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hcond i; change (mu.toFun i + (σ i).val - i.val) + i.val = mu.toFun i + (σ i).val; omega
    have hperm := sum_Iic_le_sum_Iic_perm σ k
    omega
  have h2 : ∑ i ∈ Finset.Iic k, c i ≤ ∑ i ∈ Finset.Iic k, sortDesc c i :=
    sum_Iic_le_sum_Iic_sortDesc c k
  rw [hsort] at h2
  exact le_trans h1 h2

private lemma kostkaInv_diag {n : ℕ} (lam : Part n) : kostkaInv n lam lam = 1 := by
  rw [kostkaInv_eq_perm_sum]
  have hset : (Finset.univ.filter fun σ : Perm (Fin n) =>
      (∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val) ∧
      sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) = lam.toFun) = {1} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcond, hsort⟩
      have hsum_eq : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, (σ i).val = ∑ i ∈ Finset.Iic k, i.val := by
        intro k
        let c : Fin n → ℕ := fun i => lam.toFun i + (σ i).val - i.val
        have hadd : ∑ i ∈ Finset.Iic k, c i + ∑ i ∈ Finset.Iic k, i.val =
            ∑ i ∈ Finset.Iic k, lam.toFun i + ∑ i ∈ Finset.Iic k, (σ i).val := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := hcond i; change (lam.toFun i + (σ i).val - i.val) + i.val = lam.toFun i + (σ i).val; omega
        have hle := sum_Iic_le_sum_Iic_sortDesc c k
        rw [hsort] at hle
        have hperm := sum_Iic_le_sum_Iic_perm σ k
        omega
      ext k; change (σ k).val = k.val
      cases n with
      | zero => exact Fin.elim0 k
      | succ m =>
        induction k using Fin.induction with
        | zero =>
          have := hsum_eq 0
          simp only [fin_Iic_zero, Finset.sum_singleton] at this
          exact this
        | succ k _ =>
          have h1 := hsum_eq k.succ
          have h2 := hsum_eq k.castSucc
          have hIic : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
            ext x; simp only [Finset.mem_Iic, Finset.mem_insert]
            exact ⟨fun hx => (lt_or_eq_of_le hx).elim (fun h => Or.inr (Fin.le_castSucc_iff.mpr h)) Or.inl,
              fun h => h.elim (fun h => h ▸ le_rfl) (fun h => le_trans h k.castSucc_lt_succ.le)⟩
          have hnot : k.succ ∉ Finset.Iic k.castSucc := by
            simp only [Finset.mem_Iic, not_le]; exact k.castSucc_lt_succ
          rw [hIic, Finset.sum_insert hnot, Finset.sum_insert hnot, h2] at h1
          exact Nat.add_right_cancel h1
    · rintro rfl
      refine ⟨fun i => by simp, ?_⟩
      simp only [Perm.coe_one, id_eq, Nat.add_sub_cancel]
      exact sortDesc_eq_self_of_antitone (fun _ _ hrs => lam.property.1 hrs)
  rw [hset]; simp

/-! ### Part 3: Symmetric Polynomials, Pieri, Young, Bialternant, Jacobi–Trudi -/

private def IsSSYTK {k : ℕ} (lam : Fin k → ℕ) (T : (r : Fin k) × Fin (lam r) → Fin k) : Prop :=
  (∀ (r : Fin k) (c₁ c₂ : Fin (lam r)), c₁ ≤ c₂ → T ⟨r, c₁⟩ ≤ T ⟨r, c₂⟩) ∧
  (∀ (r₁ r₂ : Fin k), r₁ < r₂ → ∀ (c₁ : Fin (lam r₁)) (c₂ : Fin (lam r₂)),
    c₁.val = c₂.val → T ⟨r₁, c₁⟩ < T ⟨r₂, c₂⟩)

private noncomputable def sPoly (k : ℕ) (lam : Fin k → ℕ) : MvPolynomial (Fin k) ℤ :=
  letI := Classical.decPred (IsSSYTK lam)
  ∑ T ∈ Finset.univ.filter (IsSSYTK lam), ∏ b : (r : Fin k) × Fin (lam r), MvPolynomial.X (T b)

private noncomputable def hPoly (k r : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∑ α ∈ Finset.univ.filter (fun α : Fin k → Fin (r + 1) => ∑ i : Fin k, (α i).val = r),
    ∏ i : Fin k, MvPolynomial.X i ^ (α i).val

private noncomputable def hPolyZ (k : ℕ) (r : ℤ) : MvPolynomial (Fin k) ℤ :=
  if r < 0 then 0 else hPoly k r.toNat

private def IsHorizStrip {k : ℕ} (ν lam : Fin k → ℕ) (r : ℕ) : Prop :=
  Antitone lam ∧ (∑ i : Fin k, lam i = ∑ i : Fin k, ν i + r) ∧
  (∀ i : Fin k, ν i ≤ lam i) ∧
  (∀ (i : Fin k) (h : i.val + 1 < k), lam ⟨i.val + 1, h⟩ ≤ ν i)

private def InterlacesP {m : ℕ} (lam : Fin (m + 1) → ℕ) (mu : Fin m → ℕ) : Prop :=
  ∀ r : Fin m, lam r.succ ≤ mu r ∧ mu r ≤ lam r.castSucc

private lemma interlacesP_antitone {m : ℕ} {lam : Fin (m + 1) → ℕ} {mu : Fin m → ℕ}
    (hlam : Antitone lam) (hmu : InterlacesP lam mu) : Antitone mu := fun r s hrs => by
  rcases lt_or_eq_of_le hrs with hlt | heq
  · have h1 := (hmu r).1
    have h2 := (hmu s).2
    have h3 : lam s.castSucc ≤ lam r.succ := hlam (show r.succ ≤ s.castSucc by show r.val + 1 ≤ s.val; omega)
    omega
  · rw [heq]

private lemma range_union_Ico_eq (a b : ℕ) (h : a ≤ b) :
    Finset.range a ∪ Finset.Ico a b = Finset.range b := by
  ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega

private lemma hPoly_zero_eq_one (k : ℕ) : hPoly k 0 = 1 := by
  unfold hPoly
  have hset : (Finset.univ.filter fun α : Fin k → Fin (0 + 1) => ∑ i : Fin k, (α i).val = 0) =
      {fun _ => 0} := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => funext fun i => Fin.ext (by have := (α i).isLt; omega), fun h => by subst h; simp⟩
  rw [hset]; simp

private lemma hPoly_branching (m r : ℕ) :
    hPoly (m + 1) r =
      ∑ a ∈ Finset.range (r + 1),
        MvPolynomial.X (Fin.last m) ^ a * MvPolynomial.rename Fin.castSucc (hPoly m (r - a)) := by
  simp only [hPoly, map_sum, map_prod, map_pow, MvPolynomial.rename_X, Finset.mul_sum]
  have hrhs_sig : ∑ a ∈ Finset.range (r + 1),
      ∑ α' ∈ Finset.univ.filter (fun α' : Fin m → Fin (r - a + 1) => ∑ i, (α' i).val = r - a),
        MvPolynomial.X (Fin.last m) ^ a * ∏ i : Fin m, MvPolynomial.X i.castSucc ^ (α' i).val =
      ∑ p ∈ (Finset.range (r + 1)).sigma (fun a =>
        Finset.univ.filter (fun α' : Fin m → Fin (r - a + 1) => ∑ i, (α' i).val = r - a)),
        MvPolynomial.X (Fin.last m) ^ p.1 * ∏ i : Fin m, MvPolynomial.X i.castSucc ^ (p.2 i).val :=
    (Finset.sum_sigma (Finset.range (r + 1))
      (fun a => Finset.univ.filter (fun α' : Fin m → Fin (r - a + 1) => ∑ i, (α' i).val = r - a))
      (fun p => (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℤ) ^ p.1 *
        ∏ i : Fin m, MvPolynomial.X i.castSucc ^ (p.2 i).val)).symm
  rw [hrhs_sig]
  refine Finset.sum_bij
    (fun α hα =>
      let a := (α (Fin.last m)).val
      let α' : Fin m → Fin (r - a + 1) := fun i =>
        ⟨(α i.castSucc).val, by
          have hs := (Finset.mem_filter.mp hα).2
          rw [Fin.sum_univ_castSucc] at hs
          have hle : (α i.castSucc).val ≤ ∑ j : Fin m, (α j.castSucc).val :=
            Finset.single_le_sum (f := fun j => (α j.castSucc).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega⟩
      ⟨a, α'⟩)
    ?_ ?_ ?_ ?_
  · intro α hα
    have hs := (Finset.mem_filter.mp hα).2
    rw [Fin.sum_univ_castSucc] at hs
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change ∑ i : Fin m, (α i.castSucc).val = r - (α (Fin.last m)).val; omega
  · intro α1 h1 α2 h2 hEq
    have ha : (α1 (Fin.last m)).val = (α2 (Fin.last m)).val := congrArg Sigma.fst hEq
    funext i
    refine Fin.lastCases (Fin.ext ha) (fun i' => ?_) i
    have hval : (α1 i'.castSucc).val = (α2 i'.castSucc).val := by
      have := congrArg (fun p : (a : ℕ) × (Fin m → Fin (r - a + 1)) => (p.2 i').val) hEq
      exact this
    exact Fin.ext hval
  · intro ⟨a, α'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have ha_lt : a < r + 1 := hp.1
    let α : Fin (m + 1) → Fin (r + 1) :=
      Fin.lastCases ⟨a, ha_lt⟩ (fun i => ⟨(α' i).val, by have := (α' i).isLt; omega⟩)
    refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [α, Fin.lastCases_last, Fin.lastCases_castSucc]
      omega
    · have hfst : (α (Fin.last m)).val = a := by simp [α]
      refine Sigma.ext hfst ?_
      have hcast : ∀ (b : ℕ) (hb : b = a) (f : Fin m → Fin (r - b + 1)),
          (∀ i, (f i).val = (α' i).val) →
          HEq f α' := fun b hb f hf => by subst hb; exact heq_of_eq (funext fun i => Fin.ext (hf i))
      exact hcast _ hfst _ (fun i => by simp [α])
  · intro α _
    rw [Fin.prod_univ_castSucc, mul_comm]

private lemma sPoly_branching {m : ℕ} (lam : Fin (m + 1) → ℕ) (hlam : Antitone lam) :
    sPoly (m + 1) lam =
      ∑ mu ∈ Finset.univ.filter (fun mu : Fin m → Fin (lam 0 + 1) =>
          InterlacesP lam (fun r => (mu r).val)),
        MvPolynomial.rename Fin.castSucc (sPoly m (fun r => (mu r).val)) *
          MvPolynomial.X (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) := by
  let S := Finset.univ.filter (IsSSYTK lam)
  let M := Finset.univ.filter (fun mu : Fin m → Fin (lam 0 + 1) =>
    InterlacesP lam (fun r => (mu r).val))
  let F : ((mu : Fin m → Fin (lam 0 + 1)) × ((r : Fin m) × Fin (mu r).val → Fin m)) →
      ((r : Fin (m + 1)) × Fin (lam r) → Fin (m + 1)) := fun p b =>
    Fin.lastCases (Fin.last m) (fun r' =>
      if hc : b.2.val < (p.1 r').val then (p.2 ⟨r', ⟨b.2.val, hc⟩⟩).castSucc
      else Fin.last m) b.1
  let RHS_set := M.sigma fun mu => Finset.univ.filter (IsSSYTK (fun r => (mu r).val))
  have hrhs_eq : ∑ mu ∈ M,
      MvPolynomial.rename Fin.castSucc (sPoly m (fun r => (mu r).val)) *
        MvPolynomial.X (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) =
      ∑ p ∈ RHS_set,
        (∏ b : (r : Fin m) × Fin (p.1 r).val, MvPolynomial.X (p.2 b).castSucc) *
          MvPolynomial.X (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (p.1 r).val) := by
    dsimp only [RHS_set]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun mu _ => ?_
    simp only [sPoly, map_sum, map_prod, MvPolynomial.rename_X, Finset.sum_mul]
  rw [hrhs_eq]; simp only [sPoly]
  have hinit : ∀ {L : ℕ} (P : Fin L → Prop) (_ : ∀ c₁ c₂ : Fin L, c₁ ≤ c₂ → P c₂ → P c₁) (c : Fin L),
      P c ↔ c.val < (Finset.univ.filter P).card := by
    intro L P hmono c; constructor
    · intro hc
      have hsub : Finset.Iic c ⊆ Finset.univ.filter P := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono x c (Finset.mem_Iic.mp hx) hc⟩
      have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
    · intro hlt; by_contra hnc
      have hsub : Finset.univ.filter P ⊆ Finset.Iio c := fun x hx =>
        Finset.mem_Iio.mpr (by
          by_contra hge; exact hnc (hmono c x (not_lt.mp hge) (Finset.mem_filter.mp hx).2))
      have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega
  have hweight : ∀ (mu : Fin m → Fin (lam 0 + 1)) (hmu : InterlacesP lam (fun r => (mu r).val))
      (T' : (r : Fin m) × Fin (mu r).val → Fin m),
      ∏ b : (r : Fin (m + 1)) × Fin (lam r), (MvPolynomial.X (F ⟨mu, T'⟩ b) : MvPolynomial (Fin (m + 1)) ℤ) =
        (∏ b : (r : Fin m) × Fin (mu r).val, MvPolynomial.X (T' b).castSucc) *
          MvPolynomial.X (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) := by
    intro mu hmu T'
    rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    have hlast_prod : ∏ c : Fin (lam (Fin.last m)), (MvPolynomial.X (F ⟨mu, T'⟩ ⟨Fin.last m, c⟩) : MvPolynomial (Fin (m + 1)) ℤ) =
        MvPolynomial.X (Fin.last m) ^ lam (Fin.last m) := by simp [F]
    have hrow : ∀ r : Fin m,
        ∏ c : Fin (lam r.castSucc), MvPolynomial.X (F ⟨mu, T'⟩ ⟨r.castSucc, c⟩) =
          (∏ c : Fin (mu r).val, MvPolynomial.X (T' ⟨r, c⟩).castSucc) *
            MvPolynomial.X (Fin.last m) ^ (lam r.castSucc - (mu r).val) := fun r => by
      have hle : (mu r).val ≤ lam r.castSucc := (hmu r).2
      have hdisj : Disjoint (Finset.range (mu r).val) (Finset.Ico (mu r).val (lam r.castSucc)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      calc ∏ c : Fin (lam r.castSucc), MvPolynomial.X (F ⟨mu, T'⟩ ⟨r.castSucc, c⟩)
          = ∏ c ∈ Finset.range (lam r.castSucc),
              (if hc : c < (mu r).val then (MvPolynomial.X (T' ⟨r, ⟨c, hc⟩⟩).castSucc : MvPolynomial (Fin (m + 1)) ℤ)
               else MvPolynomial.X (Fin.last m)) := by
            rw [← Fin.prod_univ_eq_prod_range]
            refine Finset.prod_congr rfl fun c _ => ?_
            simp only [F, Fin.lastCases_castSucc]; split_ifs <;> rfl
        _ = (∏ c ∈ Finset.range (mu r).val,
              (if hc : c < (mu r).val then (MvPolynomial.X (T' ⟨r, ⟨c, hc⟩⟩).castSucc : MvPolynomial (Fin (m + 1)) ℤ)
               else MvPolynomial.X (Fin.last m))) *
            (∏ c ∈ Finset.Ico (mu r).val (lam r.castSucc),
              (if hc : c < (mu r).val then (MvPolynomial.X (T' ⟨r, ⟨c, hc⟩⟩).castSucc : MvPolynomial (Fin (m + 1)) ℤ)
               else MvPolynomial.X (Fin.last m))) := by
            rw [← range_union_Ico_eq (mu r).val (lam r.castSucc) hle, Finset.prod_union hdisj]
        _ = (∏ c : Fin (mu r).val, MvPolynomial.X (T' ⟨r, c⟩).castSucc) *
              MvPolynomial.X (Fin.last m) ^ (lam r.castSucc - (mu r).val) := by
            congr 1
            · rw [← Fin.prod_univ_eq_prod_range]
              exact Finset.prod_congr rfl fun c _ => dif_pos c.isLt
            · calc _ = ∏ _c ∈ Finset.Ico (mu r).val (lam r.castSucc), MvPolynomial.X (Fin.last m) :=
                    Finset.prod_congr rfl fun c hc => dif_neg (not_lt.mpr (Finset.mem_Ico.mp hc).1)
                _ = _ := by rw [Finset.prod_const, Nat.card_Ico]
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, hlast_prod, mul_assoc, Finset.prod_pow_eq_pow_sum, ← pow_add,
        ← Fintype.prod_sigma (f := fun b : (r : Fin m) × Fin (mu r).val => MvPolynomial.X (T' b).castSucc)]
    congr 2
    have hsum_sub : ∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val =
        ∑ r : Fin m, lam r.castSucc := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hmu r).2
    calc (∑ r : Fin m, (lam r.castSucc - (mu r).val)) + lam (Fin.last m)
        = (∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val +
            lam (Fin.last m)) - ∑ r : Fin m, (mu r).val := by
          rw [add_right_comm, Nat.add_sub_cancel]
      _ = ∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val := by
          rw [hsum_sub, ← Fin.sum_univ_castSucc]
  have hmu_card : ∀ (p : (mu : Fin m → Fin (lam 0 + 1)) × ((r : Fin m) × Fin (mu r).val → Fin m)),
      InterlacesP lam (fun r => (p.1 r).val) → ∀ r : Fin m,
        (Finset.univ.filter fun c : Fin (lam r.castSucc) => F p ⟨r.castSucc, c⟩ < Fin.last m).card =
          (p.1 r).val := fun p hmu r => by
    have hset : (Finset.univ.filter fun c : Fin (lam r.castSucc) => F p ⟨r.castSucc, c⟩ < Fin.last m) =
        Finset.univ.filter fun c : Fin (lam r.castSucc) => c.val < (p.1 r).val := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Fin.lastCases_castSucc]
      split_ifs with hc <;> simp [hc, Fin.castSucc_lt_last]
    rw [hset]
    let g : Fin (p.1 r).val → Fin (lam r.castSucc) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hmu r).2⟩
    have heq : Finset.univ.filter (fun c : Fin (lam r.castSucc) => c.val < (p.1 r).val) =
        Finset.univ.image g := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
      exact ⟨fun h => ⟨⟨c.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa [g] using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
  have hlb_ssyt : ∀ (T : (r : Fin (m + 1)) × Fin (lam r) → Fin (m + 1)),
      IsSSYTK lam T → ∀ (s : Fin (m + 1)) (d : Fin (lam s)), s.val ≤ (T ⟨s, d⟩).val := fun T hTss s => by
    induction s using Fin.induction with
    | zero => intro _; exact Nat.zero_le _
    | succ s ih =>
      intro d
      have hd' : d.val < lam s.castSucc :=
        lt_of_lt_of_le d.isLt (hlam (show s.castSucc ≤ s.succ by show s.val ≤ s.val + 1; omega))
      have h1 := ih ⟨d.val, hd'⟩
      have h2 := hTss.2 s.castSucc s.succ (by show s.val < s.val + 1; omega) ⟨d.val, hd'⟩ d rfl
      change s.val ≤ (T ⟨s.castSucc, ⟨d.val, hd'⟩⟩).val at h1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  symm
  refine Finset.sum_bij (fun p _ => F p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hmu, hT'⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro r c1 c2 hc
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · simp only [F, Fin.lastCases_castSucc]
        by_cases h1 : c1.val < (p.1 r').val
        · rw [dif_pos h1]
          by_cases h2 : c2.val < (p.1 r').val
          · rw [dif_pos h2]; exact Fin.castSucc_le_castSucc_iff.mpr (hT'.1 r' ⟨c1.val, h1⟩ ⟨c2.val, h2⟩ hc)
          · rw [dif_neg h2]; exact Fin.le_last _
        · rw [dif_neg h1, dif_neg (fun h2 => h1 (lt_of_le_of_lt hc h2))]
      · simp [F]
    · intro r1 r2 hr c1 c2 hc
      rcases Fin.eq_castSucc_or_eq_last r1 with ⟨r1', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last r2 with ⟨r2', rfl⟩ | rfl
        · have hc1 : c1.val < (p.1 r1').val := by
            have hlt' : r1'.val < r2'.val := Fin.castSucc_lt_castSucc_iff.mp hr
            have hle1 : lam r2'.castSucc ≤ lam r1'.succ :=
              hlam (show r1'.succ ≤ r2'.castSucc by show r1'.val + 1 ≤ r2'.val; omega)
            have hle2 : lam r1'.succ ≤ (p.1 r1').val := (hmu r1').1
            omega
          simp only [F, Fin.lastCases_castSucc, dif_pos hc1]
          by_cases hc2 : c2.val < (p.1 r2').val
          · rw [dif_pos hc2]; exact Fin.castSucc_lt_castSucc_iff.mpr
              (hT'.2 r1' r2' (Fin.castSucc_lt_castSucc_iff.mp hr) ⟨c1.val, hc1⟩ ⟨c2.val, hc2⟩ hc)
          · rw [dif_neg hc2]; exact Fin.castSucc_lt_last _
        · have hc1 : c1.val < (p.1 r1').val := by
            have hle1 : lam (Fin.last m) ≤ lam r1'.succ := hlam (Fin.le_last _)
            have hle2 : lam r1'.succ ≤ (p.1 r1').val := (hmu r1').1
            omega
          simp only [F, Fin.lastCases_castSucc, Fin.lastCases_last, dif_pos hc1]
          exact Fin.castSucc_lt_last _
      · exact absurd hr (not_lt_of_ge (Fin.le_last _))
  · intro p1 hp1 p2 hp2 hEq
    simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    cases p1 with | mk mu1 T1 =>
    cases p2 with | mk mu2 T2 =>
    have hmu_eq : mu1 = mu2 := by
      funext r; apply Fin.ext
      rw [← hmu_card ⟨mu1, T1⟩ hp1.1 r, ← hmu_card ⟨mu2, T2⟩ hp2.1 r, hEq]
    subst hmu_eq; congr 1; funext ⟨r, c⟩
    have hcv : c.val < lam r.castSucc := lt_of_lt_of_le c.isLt (hp1.1 r).2
    have h := congrFun hEq ⟨r.castSucc, ⟨c.val, hcv⟩⟩
    simp only [F, Fin.lastCases_castSucc, dif_pos c.isLt] at h
    exact Fin.castSucc_injective m h
  · intro T hT
    have hTss : IsSSYTK lam T := (Finset.mem_filter.mp hT).2
    let mu : Fin m → Fin (lam 0 + 1) := fun r =>
      ⟨(Finset.univ.filter fun c : Fin (lam r.castSucc) => T ⟨r.castSucc, c⟩ < Fin.last m).card,
        Nat.lt_succ_of_le (le_trans (le_trans (Finset.card_filter_le _ _) (by simp)) (hlam (Fin.zero_le r.castSucc)))⟩
    have hiff : ∀ (r : Fin m) (c : Fin (lam r.castSucc)),
        T ⟨r.castSucc, c⟩ < Fin.last m ↔ c.val < (mu r).val := fun r c => by
      dsimp only [mu]
      convert hinit (fun x => T ⟨r.castSucc, x⟩ < Fin.last m)
        (fun c1 c2 hc h2 => lt_of_le_of_lt (hTss.1 r.castSucc c1 c2 hc) h2) c
    have hle_row : ∀ r : Fin m, (mu r).val ≤ lam r.castSucc := fun r => by
      dsimp only [mu]; exact le_trans (Finset.card_filter_le _ _) (by simp)
    let T' : (r : Fin m) × Fin (mu r).val → Fin m := fun b =>
      have hcb : b.2.val < lam b.1.castSucc := lt_of_lt_of_le b.2.isLt (hle_row b.1)
      ⟨(T ⟨b.1.castSucc, ⟨b.2.val, hcb⟩⟩).val, (hiff b.1 ⟨b.2.val, hcb⟩).mpr b.2.isLt⟩
    refine ⟨⟨mu, T'⟩, ?_, ?_⟩
    · simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun r => ⟨?_, hle_row r⟩, ?_, ?_⟩
      · have hsub : (Finset.univ.filter fun _c : Fin (lam r.succ) => True).card ≤
            (Finset.univ.filter fun c : Fin (lam r.castSucc) => T ⟨r.castSucc, c⟩ < Fin.last m).card := by
          refine Finset.card_le_card_of_injOn
            (fun c => ⟨c.val, lt_of_lt_of_le c.isLt (hlam (show r.castSucc ≤ r.succ by show r.val ≤ r.val + 1; omega))⟩)
            (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le
                (hTss.2 r.castSucc r.succ (by show r.val < r.val + 1; omega)
                  ⟨c.val, lt_of_lt_of_le c.isLt (hlam (show r.castSucc ≤ r.succ by show r.val ≤ r.val + 1; omega))⟩ c rfl)
                (Fin.le_last _)⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        simpa [mu] using hsub
      · intro r c1 c2 hc
        exact hTss.1 r.castSucc ⟨c1.val, lt_of_lt_of_le c1.isLt (hle_row r)⟩
          ⟨c2.val, lt_of_lt_of_le c2.isLt (hle_row r)⟩ hc
      · intro r1 r2 hr c1 c2 hc
        exact hTss.2 r1.castSucc r2.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hr)
          ⟨c1.val, lt_of_lt_of_le c1.isLt (hle_row r1)⟩
          ⟨c2.val, lt_of_lt_of_le c2.isLt (hle_row r2)⟩ hc
    · funext ⟨r, c⟩
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · simp only [F, Fin.lastCases_castSucc]
        by_cases hc : c.val < (mu r').val
        · rw [dif_pos hc]; exact Fin.ext rfl
        · rw [dif_neg hc]
          exact (le_antisymm (Fin.le_last _) (not_lt.mp fun hlt => hc ((hiff r' c).mp hlt))).symm
      · simp only [F, Fin.lastCases_last]
        exact (Fin.ext (le_antisymm (Nat.le_of_lt_succ (T ⟨Fin.last m, c⟩).isLt)
          (hlb_ssyt T hTss (Fin.last m) c))).symm
  · intro p hp
    simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (hweight p.1 hp.1 p.2).symm

-- Pieri's rule by induction on k using our 1-line interval reflection bijection!
private lemma pieri_rule :
    ∀ (k : ℕ) (ν : Fin k → ℕ), Antitone ν → ∀ (r : ℕ),
      sPoly k ν * hPoly k r =
        ∑ lam ∈ Finset.univ.filter (fun lam : Fin k → Fin (∑ i, ν i + r + 1) =>
            IsHorizStrip ν (fun i => (lam i).val) r),
          sPoly k (fun i => (lam i).val) := by
  intro k
  induction k with
  | zero =>
    intro ν _ r
    rw [hPoly]
    cases r with
    | zero =>
      simp only [sPoly, Finset.univ_eq_empty, Finset.sum_empty]
      have h1 : (Finset.univ.filter (IsSSYTK ν)).card = 1 := by
        rw [Finset.filter_true_of_mem (fun T _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)]
        simp
      have h2 : (Finset.univ.filter fun α : Fin 0 → Fin 1 => ∑ i : Fin 0, (α i).val = 0).card = 1 := by
        rw [Finset.filter_true_of_mem (fun _ _ => by simp)]; simp
      have h3 : (Finset.univ.filter fun lam : Fin 0 → Fin 1 =>
          IsHorizStrip ν (fun i => (lam i).val) 0).card = 1 := by
        rw [Finset.filter_true_of_mem (fun _ _ =>
          ⟨fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)]; simp
      obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp h1
      obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp h2
      obtain ⟨l0, hl0⟩ := Finset.card_eq_one.mp h3
      have ha_eq : (∑ α ∈ Finset.univ.filter (fun α : Fin 0 → Fin 1 => ∑ i : Fin 0, (α i).val = 0),
          ∏ i : Fin 0, (MvPolynomial.X i : MvPolynomial (Fin 0) ℤ) ^ (α i).val) = 1 := by
        rw [Finset.filter_true_of_mem (fun _ _ => by simp)]
        have : (Finset.univ : Finset (Fin 0 → Fin 1)).card = 1 := by simp
        obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp this
        rw [hx0]; simp
      have hs_eq : ∀ f : Fin 0 → ℕ, sPoly 0 f = 1 := fun f => by
        simp only [sPoly]
        have : (Finset.univ.filter (IsSSYTK f)).card = 1 := by
          rw [Finset.filter_true_of_mem (fun T _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)]; simp
        obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp this
        rw [hx0]; simp
      have hl_eq : (Finset.univ.filter fun lam : Fin 0 → Fin 1 => IsHorizStrip ν (fun i => (lam i).val) 0).card = 1 := h3
      obtain ⟨l0, hl0⟩ := Finset.card_eq_one.mp hl_eq
      have hL1' : (∑ T ∈ Finset.univ.filter (IsSSYTK ν), ∏ b : (r : Fin 0) × Fin (ν r), (MvPolynomial.X (T b) : MvPolynomial (Fin 0) ℤ)) = 1 := by
        have h1 := hs_eq ν; unfold sPoly at h1
        rw [← h1]
      calc (∑ T ∈ Finset.univ.filter (IsSSYTK ν), ∏ b : (r : Fin 0) × Fin (ν r), (MvPolynomial.X (T b) : MvPolynomial (Fin 0) ℤ)) *
              (∑ α ∈ Finset.univ.filter (fun α : Fin 0 → Fin 1 => ∑ i : Fin 0, (α i).val = 0),
                ∏ i : Fin 0, (MvPolynomial.X i : MvPolynomial (Fin 0) ℤ) ^ (α i).val)
          = 1 * 1 := by rw [hL1', ha_eq]
        _ = 1 := mul_one 1
        _ = _ := by
              have hR1' : ∑ lam ∈ Finset.univ.filter (fun lam : Fin 0 → Fin 1 => IsHorizStrip ν (fun i => (lam i).val) 0),
                  sPoly 0 (fun i => (lam i).val) = 1 := by
                rw [Finset.sum_eq_single l0 (fun _ hb hne => absurd (Finset.mem_singleton.mp (hl0 ▸ hb)) hne)
                  (fun h => absurd (hl0.symm ▸ Finset.mem_singleton_self l0) h)]
                exact hs_eq (fun i => (l0 i).val)
              rw [← hR1']; simp only [sPoly]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Finset.univ_eq_empty, Finset.prod_empty]
    | succ r =>
      have h2 : (Finset.univ.filter fun α : Fin 0 → Fin (r + 2) => ∑ i : Fin 0, (α i).val = r + 1) = ∅ := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_eq_empty,
          Finset.sum_empty, Finset.notMem_empty, iff_false]; omega
      have h3 : (Finset.univ.filter fun lam : Fin 0 → Fin (0 + (r + 1) + 1) =>
          IsHorizStrip ν (fun i => (lam i).val) (r + 1)) = ∅ := by
        ext lam; simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsHorizStrip,
          Finset.univ_eq_empty, Finset.sum_empty, Finset.notMem_empty, iff_false]
        intro h; have := h.2.1; omega
      have hL0 : (∑ α ∈ Finset.univ.filter (fun α : Fin 0 → Fin (r + 2) => ∑ i : Fin 0, (α i).val = r + 1),
          ∏ i : Fin 0, (MvPolynomial.X i : MvPolynomial (Fin 0) ℤ) ^ (α i).val) = 0 :=
        Finset.sum_eq_zero fun α hα => by
          have := (Finset.mem_filter.mp hα).2; simp only [Finset.univ_eq_empty, Finset.sum_empty] at this; omega
      have hR0 : (∑ lam ∈ Finset.univ.filter (fun lam : Fin 0 → Fin (0 + (r + 1) + 1) =>
          IsHorizStrip ν (fun i => (lam i).val) (r + 1)), sPoly 0 (fun i => (lam i).val)) = 0 :=
        Finset.sum_eq_zero fun lam hlam => by
          have := (Finset.mem_filter.mp hlam).2.2.1; simp only [Finset.univ_eq_empty, Finset.sum_empty] at this; omega
      rw [hL0, mul_zero]
      exact (Finset.sum_eq_zero fun lam hlam => by
        have := (Finset.mem_filter.mp hlam).2.2.1; simp only [Finset.univ_eq_empty, Finset.sum_empty] at this; omega).symm
  | succ m ih =>
    intro ν hν r
    rw [sPoly_branching ν hν, hPoly_branching m r]
    -- Expand LHS using IH on each (κ, a)
    set N := ∑ i : Fin (m + 1), ν i + r
    have hL :
        (∑ κ ∈ Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) =>
            InterlacesP ν (fun i => (κ i).val)),
          MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (κ i).val)) *
            MvPolynomial.X (Fin.last m) ^ (∑ i : Fin (m + 1), ν i - ∑ i : Fin m, (κ i).val)) *
        (∑ a ∈ Finset.range (r + 1),
          MvPolynomial.X (Fin.last m) ^ a * MvPolynomial.rename Fin.castSucc (hPoly m (r - a))) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) => Antitone ρ ∧ ∑ i, (ρ i).val ≤ N),
          MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
            MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) *
            ((Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) =>
              InterlacesP ν (fun i => (κ i).val) ∧
              IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (∑ i, (ρ i).val - ∑ i, (κ i).val) ∧
              ∑ i, (ρ i).val ≤ ∑ i, (κ i).val + r ∧
              ∑ i, (κ i).val ≤ ∑ i, (ρ i).val)).card : MvPolynomial (Fin (m + 1)) ℤ) := by
      rw [Finset.sum_mul_sum]
      have hterm : ∀ (κ : Fin m → Fin (ν 0 + 1)) (hκ : InterlacesP ν (fun i => (κ i).val)) (a : ℕ) (ha : a ≤ r),
          (MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (κ i).val)) *
            MvPolynomial.X (Fin.last m) ^ (∑ i : Fin (m + 1), ν i - ∑ i : Fin m, (κ i).val)) *
          (MvPolynomial.X (Fin.last m) ^ a * MvPolynomial.rename Fin.castSucc (hPoly m (r - a))) =
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
              IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (r - a)),
            MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
              MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) := by
        intro κ hκ a ha
        have hκ_anti : Antitone (fun i => (κ i).val) := interlacesP_antitone hν hκ
        have hκ_sum_le : ∑ i : Fin m, (κ i).val ≤ ∑ i : Fin (m + 1), ν i := by
          rw [Fin.sum_univ_castSucc]
          exact le_trans (Finset.sum_le_sum fun i _ => (hκ i).2) (Nat.le_add_right _ _)
        calc _ = MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (κ i).val) * hPoly m (r - a)) *
                MvPolynomial.X (Fin.last m) ^ ((∑ i : Fin (m + 1), ν i - ∑ i : Fin m, (κ i).val) + a) := by
              rw [map_mul, pow_add]; ring
          _ = ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (∑ i, (κ i).val + (r - a) + 1) =>
                IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (r - a)),
                MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                  MvPolynomial.X (Fin.last m) ^ ((∑ i : Fin (m + 1), ν i - ∑ i : Fin m, (κ i).val) + a) := by
              rw [ih (fun i => (κ i).val) hκ_anti (r - a), map_sum, Finset.sum_mul]
          _ = _ := by
              refine Finset.sum_bij
                (fun ρ hρ => fun i => ⟨(ρ i).val, by
                  have hs := (Finset.mem_filter.mp hρ).2.2.1
                  have hle : (ρ i).val ≤ ∑ j : Fin m, (ρ j).val := Finset.single_le_sum (f := fun j => (ρ j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  omega⟩)
                ?_ ?_ ?_ ?_
              · intro ρ hρ
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2⟩
              · intro ρ1 _ ρ2 _ hEq
                funext i; exact Fin.ext (congrArg (fun f : Fin m → Fin (N + 1) => (f i).val) hEq)
              · intro ρ hρ
                have hs := (Finset.mem_filter.mp hρ).2
                refine ⟨fun i => ⟨(ρ i).val, by
                  have hle : (ρ i).val ≤ ∑ j : Fin m, (ρ j).val := Finset.single_le_sum (f := fun j => (ρ j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  have hsum_ρ : ∑ j : Fin m, (ρ j).val = ∑ j : Fin m, (κ j).val + (r - a) := hs.2.1
                  omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, by funext i; exact Fin.ext rfl⟩
              · intro ρ hρ
                have hsum := (Finset.mem_filter.mp hρ).2.2.1
                congr 2
                have hκ_le : ∑ i : Fin m, (κ i).val ≤ ∑ i : Fin (m + 1), ν i := by
                  rw [Fin.sum_univ_castSucc]
                  exact le_trans (Finset.sum_le_sum fun i _ => (hκ i).2) (Nat.le_add_right _ _)
                have ha' : a ≤ r := ha
                have hsum_le : ∑ i : Fin m, (ρ i).val = ∑ i : Fin m, (κ i).val + (r - a) := hsum
                change (∑ i : Fin (m + 1), ν i - ∑ i : Fin m, (κ i).val) + a = N - ∑ i : Fin m, (ρ i).val
                dsimp only [N]; omega
      have hrew : ∑ κ ∈ Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) =>
            InterlacesP ν (fun i => (κ i).val)),
          ∑ a ∈ Finset.range (r + 1),
            (MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (κ i).val)) *
              MvPolynomial.X (Fin.last m) ^ (∑ i : Fin (m + 1), ν i - ∑ i : Fin m, (κ i).val)) *
            (MvPolynomial.X (Fin.last m) ^ a * MvPolynomial.rename Fin.castSucc (hPoly m (r - a))) =
          ∑ p ∈ (Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) =>
              InterlacesP ν (fun i => (κ i).val))).sigma (fun κ =>
              Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
                Antitone ρ ∧
                (∀ i : Fin m, (κ i).val ≤ (ρ i).val) ∧
                (∀ (i : Fin m) (h : i.val + 1 < m), (ρ ⟨i.val + 1, h⟩).val ≤ (κ i).val) ∧
                ∑ i, (κ i).val ≤ ∑ i, (ρ i).val ∧
                ∑ i, (ρ i).val ≤ ∑ i, (κ i).val + r)),
            MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (p.2 i).val)) *
              MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (p.2 i).val) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun κ hκ => ?_
        have hκ' := (Finset.mem_filter.mp hκ).2
        calc _ = ∑ a ∈ Finset.range (r + 1),
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
                    IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (r - a)),
                  MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                    MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) :=
              Finset.sum_congr rfl fun a ha => hterm κ hκ' a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
          _ = ∑ q ∈ (Finset.range (r + 1)).sigma (fun a =>
                Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
                  IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (r - a))),
                MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (q.2 i).val)) *
                  MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (q.2 i).val) :=
              (Finset.sum_sigma (Finset.range (r + 1))
                (fun a => Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
                  IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (r - a)))
                (fun q => MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (q.2 i).val)) *
                  MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (q.2 i).val))).symm
          _ = _ := by
              refine Finset.sum_bij (fun q _ => q.2) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro ⟨a, ρ⟩ hq
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hq
                have ha : a < r + 1 := hq.1
                have hanti := hq.2.1
                have hsum : ∑ i : Fin m, (ρ i).val = ∑ i : Fin m, (κ i).val + (r - a) := hq.2.2.1
                have hle1 := hq.2.2.2.1
                have hle2 := hq.2.2.2.2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti, hle1, hle2, by dsimp only; omega, by dsimp only; omega⟩
              · intro ⟨a1, ρ1⟩ h1 ⟨a2, ρ2⟩ h2 hρ
                dsimp only at hρ; subst hρ
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                have ha1 : a1 < r + 1 := h1.1
                have ha2 : a2 < r + 1 := h2.1
                have hs1 : ∑ i : Fin m, (ρ1 i).val = ∑ i : Fin m, (κ i).val + (r - a1) := h1.2.2.1
                have hs2 : ∑ i : Fin m, (ρ1 i).val = ∑ i : Fin m, (κ i).val + (r - a2) := h2.2.2.1
                exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
              · intro ρ hρ
                have ⟨hanti, hle1, hle2, hs1, hs2⟩ := (Finset.mem_filter.mp hρ).2
                let a := r - (∑ i : Fin m, (ρ i).val - ∑ i : Fin m, (κ i).val)
                refine ⟨⟨a, ρ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only [a]; omega),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti, by dsimp only [a]; omega, hle1, hle2⟩⟩, rfl⟩
      rw [hrew]
      -- Swap order of summation (κ, ρ) -> (ρ, κ)
      let Rset := Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) => Antitone ρ ∧ ∑ i, (ρ i).val ≤ N)
      calc _ = ∑ ρ ∈ Rset,
              ∑ κ ∈ Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) =>
                InterlacesP ν (fun i => (κ i).val) ∧
                IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (∑ i, (ρ i).val - ∑ i, (κ i).val) ∧
                ∑ i, (ρ i).val ≤ ∑ i, (κ i).val + r ∧
                ∑ i, (κ i).val ≤ ∑ i, (ρ i).val),
                MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                  MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) := by
            have hL1 := Finset.sum_sigma'
              (Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) => InterlacesP ν (fun i => (κ i).val)))
              (fun κ => Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
                Antitone ρ ∧ (∀ i, (κ i).val ≤ (ρ i).val) ∧ (∀ i (hi : i.val + 1 < m), (ρ ⟨i.val + 1, hi⟩).val ≤ (κ i).val) ∧
                ∑ i, (κ i).val ≤ ∑ i, (ρ i).val ∧ ∑ i, (ρ i).val ≤ ∑ i, (κ i).val + r))
              (fun _ ρ => MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val))
            have hR1 := Finset.sum_sigma'
              Rset
              (fun ρ => Finset.univ.filter (fun κ : Fin m → Fin (ν 0 + 1) =>
                InterlacesP ν (fun i => (κ i).val) ∧
                IsHorizStrip (fun i => (κ i).val) (fun i => (ρ i).val) (∑ i, (ρ i).val - ∑ i, (κ i).val) ∧
                ∑ i, (ρ i).val ≤ ∑ i, (κ i).val + r ∧ ∑ i, (κ i).val ≤ ∑ i, (ρ i).val))
              (fun ρ _ => MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val))
            refine Eq.trans ?_ hR1.symm
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨κ, ρ⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hκ_le : ∑ i : Fin m, (κ i).val ≤ ∑ i : Fin (m + 1), ν i := by
                rw [Fin.sum_univ_castSucc]
                exact le_trans (Finset.sum_le_sum fun i _ => (hp.1 i).2) (Nat.le_add_right _ _)
              exact Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, by
                    have hsum_le : ∑ i : Fin m, (ρ i).val ≤ ∑ i : Fin m, (κ i).val + r := hp.2.2.2.2.2
                    dsimp only [N]; exact le_trans hsum_le (Nat.add_le_add_right hκ_le r)⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1,
                   ⟨hp.2.1, by
                      have h1 : ∑ i : Fin m, (κ i).val ≤ ∑ i : Fin m, (ρ i).val := hp.2.2.2.2.1
                      exact (Nat.add_sub_cancel' h1).symm,
                    hp.2.2.1, hp.2.2.2.1⟩, hp.2.2.2.2.2, hp.2.2.2.2.1⟩⟩
            · intro ⟨κ1, ρ1⟩ _ ⟨κ2, ρ2⟩ _ hEq
              have h1 := congrArg Sigma.fst hEq; have h2 := congrArg Sigma.snd hEq
              exact Sigma.ext h2 (heq_of_eq h1)
            · intro ⟨ρ, κ⟩ hp
              simp only [Rset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨⟨κ, ρ⟩, Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1.1, hp.2.2.1.2.2.1, hp.2.2.1.2.2.2, hp.2.2.2.2, hp.2.2.2.1⟩⟩, rfl⟩
        _ = _ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Expand RHS by branching each lam
    have hR :
        ∑ lam ∈ Finset.univ.filter (fun lam : Fin (m + 1) → Fin (N + 1) =>
            IsHorizStrip ν (fun i => (lam i).val) r),
          sPoly (m + 1) (fun i => (lam i).val) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) => Antitone ρ ∧ ∑ i, (ρ i).val ≤ N),
          MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
            MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) *
            ((Finset.univ.filter (fun lam : Fin (m + 1) → Fin (N + 1) =>
              IsHorizStrip ν (fun i => (lam i).val) r ∧
              InterlacesP (fun i => (lam i).val) (fun i => (ρ i).val))).card : MvPolynomial (Fin (m + 1)) ℤ) := by
      calc _ = ∑ lam ∈ Finset.univ.filter (fun lam : Fin (m + 1) → Fin (N + 1) =>
                  IsHorizStrip ν (fun i => (lam i).val) r),
                ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) =>
                  InterlacesP (fun i => (lam i).val) (fun i => (ρ i).val)),
                  MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                    MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) := by
            refine Finset.sum_congr rfl fun lam hlam => ?_
            have hhs := (Finset.mem_filter.mp hlam).2
            rw [sPoly_branching (fun i => (lam i).val) hhs.1]
            refine Finset.sum_bij
              (fun ρ hρ => fun i => ⟨(ρ i).val, by
                have hle : (ρ i).val ≤ (lam i.castSucc).val := (Finset.mem_filter.mp hρ).2 i |>.2
                have hsum : (lam i.castSucc).val ≤ N := by
                  have h1 : ∑ j : Fin (m + 1), (lam j).val = N := by dsimp only [N]; exact hhs.2.1
                  have h2 : (lam i.castSucc).val ≤ ∑ j : Fin (m + 1), (lam j).val :=
                    Finset.single_le_sum (f := fun j => (lam j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                  omega
                omega⟩)
              (fun ρ hρ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2⟩)
              (fun _ _ _ _ h => funext fun i => Fin.ext (congrArg (fun f : Fin m → Fin (N + 1) => (f i).val) h))
              (fun ρ hρ =>
                have hi := (Finset.mem_filter.mp hρ).2
                ⟨fun i => ⟨(ρ i).val, by
                  have h1 : (ρ i).val ≤ (lam i.castSucc).val := (hi i).2
                  have h2 : (lam i.castSucc).val ≤ (lam 0).val := hhs.1 (Fin.zero_le i.castSucc)
                  omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, funext fun _ => Fin.ext rfl⟩)
              (fun ρ _ => by congr 3; exact hhs.2.1)
        _ = ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) => Antitone ρ ∧ ∑ i, (ρ i).val ≤ N),
              ∑ lam ∈ Finset.univ.filter (fun lam : Fin (m + 1) → Fin (N + 1) =>
                IsHorizStrip ν (fun i => (lam i).val) r ∧
                InterlacesP (fun i => (lam i).val) (fun i => (ρ i).val)),
                MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                  MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val) := by
            have hL_s := Finset.sum_sigma'
              (Finset.univ.filter (fun lam : Fin (m + 1) → Fin (N + 1) => IsHorizStrip ν (fun i => (lam i).val) r))
              (fun lam => Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) => InterlacesP (fun i => (lam i).val) (fun i => (ρ i).val)))
              (fun _ ρ => MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val))
            have hR_s := Finset.sum_sigma'
              (Finset.univ.filter (fun ρ : Fin m → Fin (N + 1) => Antitone ρ ∧ ∑ i, (ρ i).val ≤ N))
              (fun ρ => Finset.univ.filter (fun lam : Fin (m + 1) → Fin (N + 1) =>
                IsHorizStrip ν (fun i => (lam i).val) r ∧ InterlacesP (fun i => (lam i).val) (fun i => (ρ i).val)))
              (fun ρ _ => MvPolynomial.rename Fin.castSucc (sPoly m (fun i => (ρ i).val)) *
                MvPolynomial.X (Fin.last m) ^ (N - ∑ i : Fin m, (ρ i).val))
            refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl).trans (Eq.trans hL_s (Eq.trans ?_ (hR_s.symm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl))))
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨lam, ρ⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hρ_anti : Antitone ρ := interlacesP_antitone hp.1.1 hp.2
              have hρ_le : ∑ i : Fin m, (ρ i).val ≤ N := by
                calc ∑ i : Fin m, (ρ i).val
                    ≤ ∑ i : Fin m, (lam i.castSucc).val := Finset.sum_le_sum fun i _ => (hp.2 i).2
                  _ ≤ ∑ i : Fin (m + 1), (lam i).val := by rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
                  _ = N := hp.1.2.1
              exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ_anti, hρ_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2⟩⟩
            · intro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ hEq
              exact Sigma.ext (congrArg Sigma.snd hEq) (heq_of_eq (congrArg Sigma.fst hEq))
            · intro ⟨ρ, lam⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨⟨lam, ρ⟩, Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩, rfl⟩
        _ = _ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hL, hR]
    -- Match the cardinalities for every fixed ρ via interval reflection bijection!
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have ⟨hρ_anti, _⟩ := (Finset.mem_filter.mp hρ).2
    congr 2
    let Low : Fin (m + 1) → ℕ := fun i =>
      max (ν i) (if h : i.val < m then (ρ ⟨i.val, h⟩).val else 0)
    let Up : Fin m → ℕ := fun i => min (ν i.castSucc) (ρ i).val
    have hLU_sum : ∑ i : Fin (m + 1), Low i + ∑ i : Fin m, Up i =
        ∑ i : Fin (m + 1), ν i + ∑ i : Fin m, (ρ i).val := by
      rw [Fin.sum_univ_castSucc (f := Low), Fin.sum_univ_castSucc (f := ν)]
      have hpair : ∀ i : Fin m, Low i.castSucc + Up i = ν i.castSucc + (ρ i).val := fun i => by
        have hL : Low i.castSucc = max (ν i.castSucc) (ρ i).val := by
          change max (ν i.castSucc) (if h : i.val < m then (ρ ⟨i.val, h⟩).val else 0) = max (ν i.castSucc) (ρ i).val
          rw [dif_pos i.isLt]
        rw [hL]; change max (ν i.castSucc) (ρ i).val + min (ν i.castSucc) (ρ i).val = _
        omega
      have hlast : Low (Fin.last m) = ν (Fin.last m) := by simp [Low]
      calc (∑ i : Fin m, Low i.castSucc) + Low (Fin.last m) + ∑ i : Fin m, Up i
          = (∑ i : Fin m, (Low i.castSucc + Up i)) + ν (Fin.last m) := by
            rw [Finset.sum_add_distrib, hlast, add_right_comm]
        _ = (∑ i : Fin m, (ν i.castSucc + (ρ i).val)) + ν (Fin.last m) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => hpair i
        _ = _ := by rw [Finset.sum_add_distrib]; omega
    refine Finset.card_bij
      (fun κ hκ =>
        let lam_tail : Fin m → ℕ := fun i => Up i + Low i.succ - (κ i).val
        let lam0 : ℕ := N - ∑ i : Fin m, lam_tail i
        fun j : Fin (m + 1) =>
          Fin.cases ⟨lam0, by dsimp only [lam0, N]; omega⟩ (fun i => ⟨lam_tail i, by
            have hmem := (Finset.mem_filter.mp hκ).2
            have hlo : Low i.succ ≤ (κ i).val := by
              change max (ν i.succ) (if h : i.val + 1 < m then (ρ ⟨i.val + 1, h⟩).val else 0) ≤ (κ i).val
              refine max_le (hmem.1 i).1 ?_
              split_ifs with h
              · exact hmem.2.1.2.2.2 i h
              · exact Nat.zero_le _
            have hhi : (κ i).val ≤ Up i := le_min (hmem.1 i).2 (hmem.2.1.2.2.1 i)
            have hle_sum : lam_tail i ≤ ∑ q : Fin m, lam_tail q :=
              Finset.single_le_sum (f := lam_tail) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hsum_tail_le : ∑ q : Fin m, lam_tail q + Low 0 ≤ N := by
              have hLow_eq : ∑ q : Fin (m + 1), Low q = Low 0 + ∑ q : Fin m, Low q.succ :=
                Fin.sum_univ_succ Low
              have htail_add : ∑ q : Fin m, lam_tail q + ∑ q : Fin m, (κ q).val =
                  ∑ q : Fin m, Up q + ∑ q : Fin m, Low q.succ := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q _ => ?_
                have hhq : (κ q).val ≤ Up q := le_min (hmem.1 q).2 (hmem.2.1.2.2.1 q)
                have hlq : Low q.succ ≤ (κ q).val := by
                  change max (ν q.succ) (if h : q.val + 1 < m then (ρ ⟨q.val + 1, h⟩).val else 0) ≤ (κ q).val
                  refine max_le (hmem.1 q).1 ?_
                  split_ifs with h
                  · exact hmem.2.1.2.2.2 q h
                  · exact Nat.zero_le _
                change (Up q + Low q.succ - (κ q).val) + (κ q).val = Up q + Low q.succ; omega
              have hsr := hmem.2.2.1
              dsimp only [N]; omega
            have := hle_sum; have := hsum_tail_le; dsimp only [N] at *; omega⟩) j)
      ?_ ?_ ?_
    · -- hi
      intro κ hκ
      have hmem := (Finset.mem_filter.mp hκ).2
      have hbound : ∀ i : Fin m, Low i.succ ≤ (κ i).val ∧ (κ i).val ≤ Up i := fun i =>
        ⟨by
          change max (ν i.succ) (if h : i.val + 1 < m then (ρ ⟨i.val + 1, h⟩).val else 0) ≤ (κ i).val
          refine max_le (hmem.1 i).1 ?_
          split_ifs with h
          · exact hmem.2.1.2.2.2 i h
          · exact Nat.zero_le _,
         le_min (hmem.1 i).2 (hmem.2.1.2.2.1 i)⟩
      have htail_sum : ∑ i : Fin m, (Up i + Low i.succ - (κ i).val) + ∑ i : Fin m, (κ i).val =
          ∑ i : Fin m, Up i + ∑ i : Fin m, Low i.succ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have ⟨hlo, hhi⟩ := hbound i; omega
      have hLow_succ : ∑ i : Fin (m + 1), Low i = Low 0 + ∑ i : Fin m, Low i.succ :=
        Fin.sum_univ_succ Low
      have hlam0_ge : Low 0 ≤ N - ∑ i : Fin m, (Up i + Low i.succ - (κ i).val) := by
        have := hmem.2.2.1; omega
      have htail_le_N : ∑ i : Fin m, (Up i + Low i.succ - (κ i).val) ≤ N := by omega
      have htail_b : ∀ i : Fin m,
          Low i.succ ≤ Up i + Low i.succ - (κ i).val ∧ Up i + Low i.succ - (κ i).val ≤ Up i := fun i => by
        have ⟨hlo, hhi⟩ := hbound i; omega
      have hU_le_L : ∀ i : Fin m, Up i ≤ Low i.castSucc := fun i => by
        simp only [Up, Low, Fin.val_castSucc, dif_pos i.isLt]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · -- Antitone lam
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact le_refl _
          | succ b' =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          have h1 : Up b' + Low b'.succ - (κ b').val ≤ Up b' := (htail_b b').2
          have h2 : Up b' ≤ Low b'.castSucc := hU_le_L b'
          have h3 : Low b'.castSucc ≤ Low 0 := by
            have hνb : ν b'.castSucc ≤ ν 0 := hν (Fin.zero_le _)
            have h0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) b'.isLt
            have hρb : (ρ b').val ≤ (ρ ⟨0, h0⟩).val := hρ_anti (show (⟨0, h0⟩ : Fin m) ≤ b' from Nat.zero_le _)
            dsimp only [Low]
            rw [dif_pos (show b'.castSucc.val < m from b'.isLt), dif_pos (show (0 : Fin (m + 1)).val < m from h0)]
            exact max_le_max hνb hρb
          omega
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
          | succ b' =>
          simp only [Fin.cases_succ]
          have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
          have h1 : Low a'.succ ≤ Up a' + Low a'.succ - (κ a').val := (htail_b a').1
          have h2 : Up b' + Low b'.succ - (κ b').val ≤ Up b' := (htail_b b').2
          have h3 : Up b' ≤ Low b'.castSucc := hU_le_L b'
          rcases lt_or_eq_of_le hab' with hlt | heq
          · have h4 : Low b'.castSucc ≤ Low a'.succ := by
              have hνb : ν b'.castSucc ≤ ν a'.succ := hν (show a'.succ ≤ b'.castSucc by show a'.val + 1 ≤ b'.val; omega)
              have ha : a'.val + 1 < m := lt_of_le_of_lt hlt b'.isLt
              have hρb : (ρ b').val ≤ (ρ ⟨a'.val + 1, ha⟩).val :=
                hρ_anti (show (⟨a'.val + 1, ha⟩ : Fin m) ≤ b' by show a'.val + 1 ≤ b'.val; omega)
              dsimp only [Low]
              rw [dif_pos (show b'.castSucc.val < m from b'.isLt), dif_pos (show a'.succ.val < m from ha)]
              exact max_le_max hνb hρb
            omega
          · subst heq; exact le_rfl
      · -- ∑ lam = ∑ ν + r
        rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]; omega
      · -- ν i ≤ lam i
        intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Fin.cases_zero]
          have : ν 0 ≤ Low 0 := le_max_left _ _; omega
        · simp only [Fin.cases_succ]
          have h1 := (htail_b i').1
          have h2 : ν i'.succ ≤ Low i'.succ := le_max_left _ _; omega
      · -- lam (i+1) ≤ ν i
        intro i hi
        have hfin : (⟨i.val + 1, hi⟩ : Fin (m + 1)) = (⟨i.val, by omega⟩ : Fin m).succ := rfl
        rw [hfin]; simp only [Fin.cases_succ]
        have h1 := (htail_b ⟨i.val, by omega⟩).2
        have h2 : Up ⟨i.val, by omega⟩ ≤ ν i := min_le_left _ _; omega
      · -- InterlacesP lam ρ
        intro i
        refine ⟨?_, ?_⟩
        · simp only [Fin.cases_succ]
          have h1 := (htail_b i).2
          have h2 : Up i ≤ (ρ i).val := min_le_right _ _; omega
        · by_cases hiz : i.val = 0
          · have hfc : i.castSucc = (0 : Fin (m + 1)) := Fin.ext hiz
            rw [hfc]; dsimp only [Fin.cases_zero]
            have h0 : 0 < m := hiz ▸ i.isLt
            have hρ_eq : ρ i = ρ ⟨0, h0⟩ := congrArg ρ (Fin.ext hiz)
            have hle_L : (ρ ⟨0, h0⟩).val ≤ Low 0 := by
              dsimp only [Low]; rw [dif_pos (show (0 : Fin (m + 1)).val < m from h0)]; exact le_max_right _ _
            rw [hρ_eq]; omega
          · let i' : Fin m := ⟨i.val - 1, by omega⟩
            have hfc : i.castSucc = i'.succ := Fin.ext (by change i.val = i.val - 1 + 1; omega)
            rw [hfc]; dsimp only [Fin.cases_succ]
            have h1 := (htail_b i').1
            have h2 : (ρ i).val ≤ Low i'.succ := by
              have hlt : i'.val + 1 < m := by change i.val - 1 + 1 < m; have := i.isLt; omega
              dsimp only [Low]; rw [dif_pos (show i'.succ.val < m from hlt)]
              have heq_r : (⟨i'.succ.val, hlt⟩ : Fin m) = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
              rw [heq_r]; exact le_max_right _ _
            omega
    · -- i_inj
      intro κ1 h1 κ2 h2 hEq
      have hb1 : ∀ i : Fin m, Low i.succ ≤ (κ1 i).val ∧ (κ1 i).val ≤ Up i := fun i => by
        have hm := (Finset.mem_filter.mp h1).2
        exact ⟨by
          change max (ν i.succ) (if h : i.val + 1 < m then (ρ ⟨i.val + 1, h⟩).val else 0) ≤ (κ1 i).val
          refine max_le (hm.1 i).1 ?_; split_ifs with h
          · exact hm.2.1.2.2.2 i h
          · exact Nat.zero_le _,
         le_min (hm.1 i).2 (hm.2.1.2.2.1 i)⟩
      have hb2 : ∀ i : Fin m, Low i.succ ≤ (κ2 i).val ∧ (κ2 i).val ≤ Up i := fun i => by
        have hm := (Finset.mem_filter.mp h2).2
        exact ⟨by
          change max (ν i.succ) (if h : i.val + 1 < m then (ρ ⟨i.val + 1, h⟩).val else 0) ≤ (κ2 i).val
          refine max_le (hm.1 i).1 ?_; split_ifs with h
          · exact hm.2.1.2.2.2 i h
          · exact Nat.zero_le _,
         le_min (hm.1 i).2 (hm.2.1.2.2.1 i)⟩
      funext i; apply Fin.ext
      have := congrArg (fun f : Fin (m + 1) → Fin (N + 1) => (f i.succ).val) hEq
      simp only [Fin.cases_succ] at this
      have := hb1 i; have := hb2 i; omega
    · -- i_surj
      intro lam hlam
      have ⟨hhs, hint⟩ := (Finset.mem_filter.mp hlam).2
      have hlam_b : ∀ i : Fin m, Low i.succ ≤ (lam i.succ).val ∧ (lam i.succ).val ≤ Up i := fun i => by
        refine ⟨?_, ?_⟩
        · dsimp only [Low]; split_ifs with h
          · have h1 := hhs.2.2.1 i.succ
            have h2 := (hint ⟨i.val + 1, h⟩).2
            have heq_f : (⟨i.val + 1, h⟩ : Fin m).castSucc = i.succ := Fin.ext rfl
            rw [heq_f] at h2
            exact max_le h1 h2
          · exact max_le (hhs.2.2.1 i.succ) (Nat.zero_le _)
        · exact le_min (hhs.2.2.2 i.castSucc (by change i.val + 1 < m + 1; omega)) (hint i).1
      let κ : Fin m → Fin (ν 0 + 1) := fun i =>
        ⟨Up i + Low i.succ - (lam i.succ).val, by
          have ⟨hlo, hhi⟩ := hlam_b i
          have hU : Up i ≤ ν 0 := le_trans (min_le_left _ _) (hν (Fin.zero_le i.castSucc))
          omega⟩
      have hκ_b : ∀ i : Fin m, Low i.succ ≤ (κ i).val ∧ (κ i).val ≤ Up i := fun i => by
        have ⟨hlo, hhi⟩ := hlam_b i; dsimp only [κ]; omega
      have hκ_sum : ∑ i : Fin m, (κ i).val + ∑ i : Fin m, (lam i.succ).val =
          ∑ i : Fin m, Up i + ∑ i : Fin m, Low i.succ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have ⟨hlo, hhi⟩ := hlam_b i; dsimp only [κ]; omega
      have hLow_succ : ∑ i : Fin (m + 1), Low i = Low 0 + ∑ i : Fin m, Low i.succ :=
        Fin.sum_univ_succ Low
      have hlam_succ : ∑ i : Fin (m + 1), (lam i).val = (lam 0).val + ∑ i : Fin m, (lam i.succ).val :=
        Fin.sum_univ_succ (fun i => (lam i).val)
      have hlam0_ge : Low 0 ≤ (lam 0).val := by
        dsimp only [Low]; split_ifs with h0
        · exact max_le (hhs.2.2.1 0) (hint ⟨0, h0⟩).2
        · exact max_le (hhs.2.2.1 0) (Nat.zero_le _)
      refine ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i; have ⟨hlo, hhi⟩ := hκ_b i
        exact ⟨le_trans (le_max_left _ _) hlo, le_trans hhi (min_le_left _ _)⟩
      · refine ⟨fun a b hab => hρ_anti hab, ?_, ?_, ?_⟩
        · have hκ_le_ρ : ∑ i : Fin m, (κ i).val ≤ ∑ i : Fin m, (ρ i).val :=
            Finset.sum_le_sum fun i _ => le_trans (hκ_b i).2 (min_le_right _ _)
          have hlam_s := hhs.2.1
          dsimp only [N] at hlam_s ⊢; omega
        · intro i; exact le_trans (hκ_b i).2 (min_le_right _ _)
        · intro i hi
          have hlo := (hκ_b i).1
          dsimp only [Low] at hlo; rw [dif_pos (show i.succ.val < m from hi)] at hlo
          exact le_trans (le_max_right _ _) hlo
      · have hlam_s := hhs.2.1; dsimp only [N] at hlam_s ⊢; omega
      · exact Finset.sum_le_sum fun i _ => le_trans (hκ_b i).2 (min_le_right _ _)
      · funext j; apply Fin.ext
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cases_zero]
          have hrew : ∑ i : Fin m, (Up i + Low i.succ - (κ i).val) = ∑ i : Fin m, (lam i.succ).val :=
            Finset.sum_congr rfl fun i _ => by have ⟨hlo, hhi⟩ := hlam_b i; dsimp only [κ]; omega
          rw [hrew]; have hlam_s := hhs.2.1; dsimp only [N] at hlam_s ⊢; omega
        · simp only [Fin.cases_succ]
          have ⟨hlo, hhi⟩ := hlam_b i; dsimp only [κ]; omega

private lemma young_rule (n : ℕ) (mu : Part n) :
    ∏ i : Fin n, hPoly n (mu.toFun i) =
      ∑ lam : Part n, (kostka n lam mu : MvPolynomial (Fin n) ℤ) * sPoly n lam.toFun := by
  -- Prove generalized Young rule for any k ≤ n and μ : Fin k → ℕ with ∑ μ ≤ n
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (ν : Fin k → ℕ),
      ∏ i : Fin k, hPoly n (ν i) =
        ∑ lam ∈ Finset.univ.filter (fun lam : Fin n → Fin (∑ i, ν i + 1) => Antitone lam ∧ ∑ i, (lam i).val = ∑ i, ν i),
          ((Finset.univ.filter (fun T : (r : Fin n) × Fin (lam r).val → Fin k =>
            (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) ∧
            (∀ r1 r2, r1 < r2 → ∀ c1 c2, c1.val = c2.val → T ⟨r1, c1⟩ < T ⟨r2, c2⟩) ∧
            (∀ a : Fin k, (Finset.univ.filter fun b => T b = a).card = ν a))).card : MvPolynomial (Fin n) ℤ) *
          sPoly n (fun i => (lam i).val) := by
    intro k
    induction k with
    | zero =>
      intro _ ν
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
      have hset : (Finset.univ.filter fun lam : Fin n → Fin 1 => Antitone lam ∧ ∑ i, (lam i).val = 0) =
          {fun _ => 0} := by
        ext lam; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.ext (by have := (lam i).isLt; omega),
          fun h => by subst h; exact ⟨fun _ _ _ => le_rfl, by simp⟩⟩
      have hsum_single : ∑ lam ∈ Finset.univ.filter (fun lam : Fin n → Fin 1 => Antitone lam ∧ ∑ i, (lam i).val = 0),
          ((Finset.univ.filter fun T : (r : Fin n) × Fin (lam r).val → Fin 0 =>
            (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) ∧
            (∀ r1 r2, r1 < r2 → ∀ c1 c2, c1.val = c2.val → T ⟨r1, c1⟩ < T ⟨r2, c2⟩) ∧
            (∀ a : Fin 0, (Finset.univ.filter fun b => T b = a).card = ν a)).card : MvPolynomial (Fin n) ℤ) *
          sPoly n (fun i => (lam i).val) = 1 := by
        rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 1))
          (fun lam _ hne => absurd (funext fun i => Fin.ext (by have := (lam i).isLt; omega)) hne)
          (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => le_rfl, by simp⟩) h)]
        have hcard1 : (Finset.univ.filter fun T : (r : Fin n) × Fin (0 : ℕ) → Fin 0 =>
            (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) ∧
            (∀ r1 r2, r1 < r2 → ∀ c1 c2, c1.val = c2.val → T ⟨r1, c1⟩ < T ⟨r2, c2⟩) ∧
            (∀ a : Fin 0, (Finset.univ.filter fun b => T b = a).card = ν a)).card = 1 := by
          rw [Finset.filter_true_of_mem (fun T _ => ⟨fun _ c => Fin.elim0 c, fun _ _ _ c => Fin.elim0 c, fun a => Fin.elim0 a⟩)]
          simp
        have hs0 : sPoly n (fun _ => 0) = 1 := by
          simp only [sPoly]
          rw [Finset.filter_true_of_mem (fun T _ => ⟨fun _ c => Fin.elim0 c, fun _ _ _ c => Fin.elim0 c⟩)]
          have : (Finset.univ : Finset ((r : Fin n) × Fin 0 → Fin n)).card = 1 := by simp
          obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp this
          rw [hx0, Finset.sum_singleton]; exact Finset.prod_eq_one fun b _ => Fin.elim0 b.2
        change ((Finset.univ.filter fun T : (r : Fin n) × Fin 0 → Fin 0 =>
            (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) ∧
            (∀ r1 r2, r1 < r2 → ∀ c1 c2, c1.val = c2.val → T ⟨r1, c1⟩ < T ⟨r2, c2⟩) ∧
            (∀ a : Fin 0, (Finset.univ.filter fun b => T b = a).card = ν a)).card : MvPolynomial (Fin n) ℤ) *
            sPoly n (fun _ => 0) = 1
        rw [hcard1, hs0]; simp
      rw [← hsum_single]
      refine Finset.sum_congr rfl fun lam _ => ?_
      congr 2
    | succ k ih =>
      intro hk ν
      rw [Fin.prod_univ_castSucc, ih (Nat.le_of_succ_le hk) (fun i => ν i.castSucc)]
      rw [Finset.sum_mul]
      have hexp : ∀ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1) =>
          Antitone κ ∧ ∑ i, (κ i).val = ∑ i : Fin k, ν i.castSucc),
          sPoly n (fun i => (κ i).val) * hPoly n (ν (Fin.last k)) =
          ∑ lam ∈ Finset.univ.filter (fun lam : Fin n → Fin (∑ i : Fin (k + 1), ν i + 1) =>
              IsHorizStrip (fun i => (κ i).val) (fun i => (lam i).val) (ν (Fin.last k))),
            sPoly n (fun i => (lam i).val) := by
        intro κ hκ
        have ⟨hanti, hsum⟩ := (Finset.mem_filter.mp hκ).2
        rw [pieri_rule n (fun i => (κ i).val) hanti (ν (Fin.last k))]
        have hN : ∑ i : Fin n, (κ i).val + ν (Fin.last k) = ∑ i : Fin (k + 1), ν i := by
          rw [hsum, Fin.sum_univ_castSucc]
        refine Finset.sum_bij (fun lam _ => fun i => ⟨(lam i).val, by have := (lam i).isLt; omega⟩)
          (fun lam hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
          (fun _ _ _ _ h => funext fun i => Fin.ext (congrArg (fun f => (f i).val) h))
          (fun lam hl => ⟨fun i => ⟨(lam i).val, by have := (lam i).isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, funext fun _ => Fin.ext rfl⟩)
          (fun _ _ => rfl)
      calc _ = ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1) =>
                Antitone κ ∧ ∑ i, (κ i).val = ∑ i : Fin k, ν i.castSucc),
                ∑ lam ∈ Finset.univ.filter (fun lam : Fin n → Fin (∑ i : Fin (k + 1), ν i + 1) =>
                  IsHorizStrip (fun i => (κ i).val) (fun i => (lam i).val) (ν (Fin.last k))),
                  ((Finset.univ.filter (fun T : (r : Fin n) × Fin (κ r).val → Fin k =>
                    (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) ∧
                    (∀ r1 r2, r1 < r2 → ∀ c1 c2, c1.val = c2.val → T ⟨r1, c1⟩ < T ⟨r2, c2⟩) ∧
                    (∀ a : Fin k, (Finset.univ.filter fun b => T b = a).card = ν a.castSucc))).card : MvPolynomial (Fin n) ℤ) *
                  sPoly n (fun i => (lam i).val) := by
            refine Finset.sum_congr rfl fun κ hκ => ?_
            rw [mul_assoc, hexp κ hκ, Finset.mul_sum]
        _ = _ := by
            -- Swap sums over κ and lam; biject SSYTs of shape lam, weight ν with (κ, T')!
            let Lset := Finset.univ.filter (fun lam : Fin n → Fin (∑ i : Fin (k + 1), ν i + 1) =>
              Antitone lam ∧ ∑ i, (lam i).val = ∑ i : Fin (k + 1), ν i)
            let Kset := Finset.univ.filter (fun κ : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1) =>
              Antitone κ ∧ ∑ i, (κ i).val = ∑ i : Fin k, ν i.castSucc)
            have hswap : ∀ (f : (Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1)) →
                (Fin n → Fin (∑ i : Fin (k + 1), ν i + 1)) → MvPolynomial (Fin n) ℤ),
                ∑ κ ∈ Kset, ∑ lam ∈ Finset.univ.filter (fun lam =>
                  IsHorizStrip (fun i => (κ i).val) (fun i => (lam i).val) (ν (Fin.last k))), f κ lam =
                ∑ lam ∈ Lset, ∑ κ ∈ Kset.filter (fun κ =>
                  IsHorizStrip (fun i => (κ i).val) (fun i => (lam i).val) (ν (Fin.last k))), f κ lam := by
              intro f
              have hL_y := Finset.sum_sigma' Kset (fun κ => Finset.univ.filter fun lam =>
                    IsHorizStrip (fun i => (κ i).val) (fun i => (lam i).val) (ν (Fin.last k))) (fun κ lam => f κ lam)
              have hR_y := Finset.sum_sigma' Lset (fun lam => Kset.filter fun κ =>
                    IsHorizStrip (fun i => (κ i).val) (fun i => (lam i).val) (ν (Fin.last k))) (fun lam κ => f κ lam)
              refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl).trans (Eq.trans hL_y (Eq.trans ?_ (hR_y.symm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl))))
              refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro ⟨κ, lam⟩ hp
                simp only [Kset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                simp only [Lset, Kset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨⟨hp.2.1, by rw [hp.2.2.1, hp.1.2, Fin.sum_univ_castSucc]⟩, hp.1, hp.2⟩
              · intro ⟨k1, l1⟩ _ ⟨k2, l2⟩ _ hEq
                exact Sigma.ext (congrArg Sigma.snd hEq) (heq_of_eq (congrArg Sigma.fst hEq))
              · intro ⟨lam, κ⟩ hp
                simp only [Lset, Kset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact ⟨⟨κ, lam⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩, rfl⟩
            rw [hswap]
            refine Finset.sum_congr rfl fun lam hlam => ?_
            rw [← Finset.sum_mul]; congr 1
            norm_cast
            -- Biject {T : SSYT(lam, ν)} with Σ κ (horiz strip), {T' : SSYT(κ, ν')}
            have hlam_anti : Antitone (fun i => (lam i).val) := (Finset.mem_filter.mp hlam).2.1
            have hlam_sum : ∑ i, (lam i).val = ∑ i : Fin (k + 1), ν i := (Finset.mem_filter.mp hlam).2.2
            rw [← Finset.card_sigma]
            symm
            refine Finset.card_bij
              (fun (T : (r : Fin n) × Fin (lam r).val → Fin (k + 1)) hT =>
                let hTss := (Finset.mem_filter.mp hT).2
                let κ : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1) := fun r =>
                  ⟨(Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card, by
                    have hsum_le : (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card ≤
                        (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k).card := by
                      refine Finset.card_le_card_of_injOn (fun c => ⟨r, c⟩)
                        (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
                        (fun _ _ _ _ h => by simpa using h)
                    have htot : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k).card =
                        ∑ i : Fin k, ν i.castSucc := by
                      rw [show (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k) =
                          Finset.univ.biUnion (fun a : Fin k => Finset.univ.filter fun b => T b = a.castSucc) by
                        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                        exact ⟨fun hb => ⟨⟨(T b).val, hb⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ Fin.castSucc_lt_last a⟩]
                      rw [Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun x h1 h2 =>
                        hab (Fin.castSucc_injective k ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
                      exact Finset.sum_congr rfl fun a _ => hTss.2.2 a.castSucc
                    omega⟩
                let T' : (r : Fin n) × Fin (κ r).val → Fin k := fun b =>
                  have hcb : b.2.val < (lam b.1).val :=
                    lt_of_lt_of_le b.2.isLt (le_trans (Finset.card_filter_le _ _) (by simp))
                  have hlt : T ⟨b.1, ⟨b.2.val, hcb⟩⟩ < Fin.last k := by
                    by_contra hnc
                    have hsub : Finset.univ.filter (fun c : Fin (lam b.1).val => T ⟨b.1, c⟩ < Fin.last k) ⊆
                        Finset.Iio ⟨b.2.val, hcb⟩ := fun c hc => Finset.mem_Iio.mpr (by
                      by_contra hge
                      exact hnc (lt_of_le_of_lt (hTss.1 b.1 ⟨b.2.val, hcb⟩ c (not_lt.mp hge)) (Finset.mem_filter.mp hc).2))
                    have h1 := Finset.card_le_card hsub; rw [Fin.card_Iio] at h1
                    have h2 : b.2.val < (Finset.univ.filter fun c : Fin (lam b.1).val => T ⟨b.1, c⟩ < Fin.last k).card := b.2.isLt
                    exact absurd h1 (not_le_of_gt h2)
                  ⟨(T ⟨b.1, ⟨b.2.val, hcb⟩⟩).val, hlt⟩
                ⟨κ, T'⟩)
              ?_ ?_ ?_
            · -- hi
              intro T hT
              have hTss := (Finset.mem_filter.mp hT).2
              have hrow_iff : ∀ (r : Fin n) (c : Fin (lam r).val),
                  T ⟨r, c⟩ < Fin.last k ↔ c.val < (Finset.univ.filter fun d : Fin (lam r).val => T ⟨r, d⟩ < Fin.last k).card := by
                intro r c; constructor
                · intro hc
                  have hsub : Finset.Iic c ⊆ Finset.univ.filter fun d : Fin (lam r).val => T ⟨r, d⟩ < Fin.last k :=
                    fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_of_le_of_lt (hTss.1 r d c (Finset.mem_Iic.mp hd)) hc⟩
                  have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
                · intro hlt; by_contra hnc
                  have hsub : Finset.univ.filter (fun d : Fin (lam r).val => T ⟨r, d⟩ < Fin.last k) ⊆
                      Finset.Iio c := fun d hd => Finset.mem_Iio.mpr (by
                    by_contra hge
                    exact hnc (lt_of_le_of_lt (hTss.1 r c d (not_lt.mp hge)) (Finset.mem_filter.mp hd).2))
                  have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega
              have hκ_strip : ∀ (r : Fin n) (h : r.val + 1 < n),
                  (lam ⟨r.val + 1, h⟩).val ≤
                    (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card := by
                intro r h
                have hcard := Finset.card_le_card_of_injOn
                  (s := (Finset.univ : Finset (Fin (lam ⟨r.val + 1, h⟩).val)))
                  (t := Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k)
                  (f := fun c : Fin (lam ⟨r.val + 1, h⟩).val =>
                    (⟨c.val, lt_of_lt_of_le c.isLt (hlam_anti (show r ≤ ⟨r.val + 1, h⟩ by show r.val ≤ r.val + 1; omega))⟩ : Fin (lam r).val))
                  (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_of_lt_of_le
                      (hTss.2.1 r ⟨r.val + 1, h⟩ (by show r.val < r.val + 1; omega)
                        ⟨c.val, lt_of_lt_of_le c.isLt (hlam_anti (show r ≤ ⟨r.val + 1, h⟩ by show r.val ≤ r.val + 1; omega))⟩ c rfl)
                      (Fin.le_last _)⟩)
                  (fun _ _ _ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
                simpa using hcard
              have hκ_le : ∀ r : Fin n,
                  (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card ≤ (lam r).val :=
                fun r => le_trans (Finset.card_filter_le _ _) (by simp)
              have hκ_anti : ∀ r1 r2 : Fin n, r1 ≤ r2 →
                  (Finset.univ.filter fun c : Fin (lam r2).val => T ⟨r2, c⟩ < Fin.last k).card ≤
                  (Finset.univ.filter fun c : Fin (lam r1).val => T ⟨r1, c⟩ < Fin.last k).card := by
                intro r1 r2 hrs
                rcases lt_or_eq_of_le hrs with hlt | heq
                · exact le_trans (hκ_le r2) (le_trans (hlam_anti (show ⟨r1.val + 1, by omega⟩ ≤ r2 by show r1.val + 1 ≤ r2.val; omega)) (hκ_strip r1 (by omega)))
                · rw [heq]
              have hκ_sum : ∑ r : Fin n,
                  (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card =
                  ∑ i : Fin k, ν i.castSucc := by
                have h1 : ∑ r : Fin n, (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card =
                    (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k).card := by
                  have hset_u : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k) =
                      Finset.univ.biUnion (fun r : Fin n =>
                        (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).image (fun c => ⟨r, c⟩)) := by
                    ext ⟨r, c⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
                    exact ⟨fun h => ⟨r, c, h, rfl⟩, fun ⟨r', c', h, he⟩ => by cases he; exact h⟩
                  rw [hset_u]
                  rw [Finset.card_biUnion (fun r1 _ r2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
                    simp only [Finset.mem_image] at h1 h2
                    obtain ⟨_, _, hx1⟩ := h1; obtain ⟨_, _, hx2⟩ := h2
                    exact hne (congrArg Sigma.fst (hx1.trans hx2.symm)))]
                  refine Finset.sum_congr rfl fun r _ =>
                    (Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg (fun x : (r : Fin n) × Fin (lam r).val => x.2.val) h))).symm
                rw [h1, show (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k) =
                    Finset.univ.biUnion (fun a : Fin k => Finset.univ.filter fun b => T b = a.castSucc) by
                  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                  exact ⟨fun hb => ⟨⟨(T b).val, hb⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ Fin.castSucc_lt_last a⟩]
                rw [Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun x h1 h2 =>
                  hab (Fin.castSucc_injective k ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
                exact Finset.sum_congr rfl fun a _ => hTss.2.2 a.castSucc
              refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ_anti, hκ_sum⟩,
                hlam_anti, by rw [hlam_sum, hκ_sum, Fin.sum_univ_castSucc], hκ_le, hκ_strip⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
              · intro r c1 c2 hc
                exact hTss.1 r ⟨c1.val, lt_of_lt_of_le c1.isLt (hκ_le r)⟩ ⟨c2.val, lt_of_lt_of_le c2.isLt (hκ_le r)⟩ hc
              · intro r1 r2 hr c1 c2 hc
                exact hTss.2.1 r1 r2 hr ⟨c1.val, lt_of_lt_of_le c1.isLt (hκ_le r1)⟩ ⟨c2.val, lt_of_lt_of_le c2.isLt (hκ_le r2)⟩ hc
              · intro a
                have hbij : (Finset.univ.filter fun b : (r : Fin n) × Fin (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card =>
                    (⟨(T ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hκ_le b.1)⟩⟩).val,
                      (hrow_iff b.1 ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hκ_le b.1)⟩).mpr b.2.isLt⟩ : Fin k) = a).card =
                    (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b = a.castSucc).card := by
                  refine Finset.card_bij (fun b _ => ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hκ_le b.1)⟩⟩)
                    (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by
                        have hbm : (⟨(T ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hκ_le b.1)⟩⟩).val,
                            (hrow_iff b.1 ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hκ_le b.1)⟩).mpr b.2.isLt⟩ : Fin k) = a :=
                          (Finset.mem_filter.mp hb).2
                        exact Fin.ext (congrArg (fun x : Fin k => x.val) hbm)⟩)
                    (fun b1 _ b2 _ hEq => by
                      have hr := congrArg Sigma.fst hEq
                      cases b1; cases b2; dsimp at hr; subst hr
                      congr 1; exact Fin.ext (congrArg (fun x : (r : Fin n) × Fin (lam r).val => x.2.val) hEq))
                    (fun b hb => by
                      have hba : T b = a.castSucc := (Finset.mem_filter.mp hb).2
                      have hlt : b.2.val < (Finset.univ.filter fun c : Fin (lam b.1).val => T ⟨b.1, c⟩ < Fin.last k).card :=
                        (hrow_iff b.1 b.2).mp (hba ▸ Fin.castSucc_lt_last a)
                      exact ⟨⟨b.1, ⟨b.2.val, hlt⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) hba)⟩, rfl⟩)
                dsimp only; exact hbij.trans (hTss.2.2 a.castSucc)
            · -- i_inj
              intro T1 h1 T2 h2 hEq
              have hκ_eq := congrArg Sigma.fst hEq
              have hTss1 := (Finset.mem_filter.mp h1).2
              have hTss2 := (Finset.mem_filter.mp h2).2
              have hrow_iff : ∀ (T : (r : Fin n) × Fin (lam r).val → Fin (k + 1)),
                  (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) →
                  ∀ (r : Fin n) (c : Fin (lam r).val),
                    T ⟨r, c⟩ < Fin.last k ↔ c.val < (Finset.univ.filter fun d : Fin (lam r).val => T ⟨r, d⟩ < Fin.last k).card := by
                intro T hm r c; constructor
                · intro hc
                  have := Finset.card_le_card (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_of_le_of_lt (hm r d c (Finset.mem_Iic.mp hd)) hc⟩)
                  rw [Fin.card_Iic] at this; omega
                · intro hlt; by_contra hnc
                  have := Finset.card_le_card (s := Finset.univ.filter fun d : Fin (lam r).val => T ⟨r, d⟩ < Fin.last k)
                    (t := Finset.Iio c) (fun d hd => Finset.mem_Iio.mpr (by
                      by_contra hge; exact hnc (lt_of_le_of_lt (hm r c d (not_lt.mp hge)) (Finset.mem_filter.mp hd).2)))
                  rw [Fin.card_Iio] at this; omega
              funext ⟨r, c⟩
              have hcard_eq : (Finset.univ.filter fun d : Fin (lam r).val => T1 ⟨r, d⟩ < Fin.last k).card =
                  (Finset.univ.filter fun d : Fin (lam r).val => T2 ⟨r, d⟩ < Fin.last k).card :=
                congrArg (fun f => (f r).val) hκ_eq
              by_cases hc : c.val < (Finset.univ.filter fun d : Fin (lam r).val => T1 ⟨r, d⟩ < Fin.last k).card
              · have hc2 : c.val < (Finset.univ.filter fun d : Fin (lam r).val => T2 ⟨r, d⟩ < Fin.last k).card :=
                  hcard_eq ▸ hc
                have hval : (T1 ⟨r, c⟩).val = (T2 ⟨r, c⟩).val := by
                  have hgen : ∀ (κ1 κ2 : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1))
                      (S1 : (r : Fin n) × Fin (κ1 r).val → Fin k)
                      (S2 : (r : Fin n) × Fin (κ2 r).val → Fin k),
                      (⟨κ1, S1⟩ : (κ : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1)) × ((r : Fin n) × Fin (κ r).val → Fin k)) = ⟨κ2, S2⟩ →
                      ∀ (cv : ℕ) (h1 : cv < (κ1 r).val) (h2 : cv < (κ2 r).val), (S1 ⟨r, ⟨cv, h1⟩⟩).val = (S2 ⟨r, ⟨cv, h2⟩⟩).val := by
                    intro κ1 κ2 S1 S2 he cv h1 h2; cases he; rfl
                  exact hgen _ _ _ _ hEq c.val hc hc2
                exact Fin.ext hval
              · have h1l : T1 ⟨r, c⟩ = Fin.last k :=
                  le_antisymm (Fin.le_last _) (not_lt.mp fun hlt => hc ((hrow_iff T1 hTss1.1 r c).mp hlt))
                have h2l : T2 ⟨r, c⟩ = Fin.last k :=
                  le_antisymm (Fin.le_last _) (not_lt.mp fun hlt => hc (hcard_eq.symm ▸ (hrow_iff T2 hTss2.1 r c).mp hlt))
                rw [h1l, h2l]
            · -- i_surj
              intro ⟨κ, T'⟩ hp
              simp only [Kset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              obtain ⟨⟨⟨hκ_anti, hκ_sum⟩, hstrip⟩, hT'⟩ := hp
              let T : (r : Fin n) × Fin (lam r).val → Fin (k + 1) := fun b =>
                if hc : b.2.val < (κ b.1).val then (T' ⟨b.1, ⟨b.2.val, hc⟩⟩).castSucc
                else Fin.last k
              have hκ_card : ∀ r : Fin n,
                  (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card = (κ r).val := by
                intro r
                have hset : (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k) =
                    Finset.univ.image (fun i : Fin (κ r).val => (⟨i.val, lt_of_lt_of_le i.isLt (hstrip.2.2.1 r)⟩ : Fin (lam r).val)) := by
                  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
                  constructor
                  · intro hlt; split_ifs at hlt with hc
                    · exact ⟨⟨c.val, hc⟩, Fin.ext rfl⟩
                    · exact absurd hlt (lt_irrefl _)
                  · rintro ⟨i, hi⟩
                    have hc : c.val < (κ r).val := by rw [← hi]; exact i.isLt
                    rw [dif_pos hc]; exact Fin.castSucc_lt_last _
                rw [hset, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)),
                    Finset.card_univ, Fintype.card_fin]
              refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
              · intro r c1 c2 hc; dsimp only [T]
                by_cases h1 : c1.val < (κ r).val
                · rw [dif_pos h1]
                  by_cases h2 : c2.val < (κ r).val
                  · rw [dif_pos h2]; exact Fin.castSucc_le_castSucc_iff.mpr (hT'.1 r ⟨c1.val, h1⟩ ⟨c2.val, h2⟩ hc)
                  · rw [dif_neg h2]; exact Fin.le_last _
                · rw [dif_neg h1, dif_neg (fun h2 => h1 (lt_of_le_of_lt hc h2))]
              · intro r1 r2 hr c1 c2 hc; dsimp only [T]
                have hc1 : c1.val < (κ r1).val := by
                  have h1 : (lam r2).val ≤ (lam ⟨r1.val + 1, by omega⟩).val :=
                    hlam_anti (show ⟨r1.val + 1, by omega⟩ ≤ r2 by show r1.val + 1 ≤ r2.val; omega)
                  have h2 := hstrip.2.2.2 r1 (by omega)
                  have hc2_lt : c2.val < (lam r2).val := c2.isLt
                  have hc' : c1.val = c2.val := hc
                  dsimp only at h2
                  omega
                rw [dif_pos hc1]
                by_cases hc2 : c2.val < (κ r2).val
                · rw [dif_pos hc2]; exact Fin.castSucc_lt_castSucc_iff.mpr (hT'.2.1 r1 r2 hr ⟨c1.val, hc1⟩ ⟨c2.val, hc2⟩ hc)
                · rw [dif_neg hc2]; exact Fin.castSucc_lt_last _
              · intro a
                refine Fin.lastCases ?_ (fun a' => ?_) a
                · have htot : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b = Fin.last k).card +
                      (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k).card =
                      ∑ r : Fin n, (lam r).val := by
                    have hpart := Finset.card_filter_add_card_filter_not
                      (s := (Finset.univ : Finset ((r : Fin n) × Fin (lam r).val)))
                      (p := fun b => T b = Fin.last k)
                    have hnot : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => ¬ T b = Fin.last k) =
                        (Finset.univ.filter fun b => T b < Fin.last k) := by
                      ext b; simp [Fin.lt_last_iff_ne_last]
                    rw [hnot] at hpart
                    simpa [Fintype.card_sigma] using hpart
                  have hlt_card : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k).card =
                      ∑ i : Fin k, ν i.castSucc := by
                    have h1 : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k).card =
                        ∑ r : Fin n, (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card := by
                      have hset_u : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b < Fin.last k) =
                          Finset.univ.biUnion (fun r : Fin n =>
                            (Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).image (fun c => ⟨r, c⟩)) := by
                        ext ⟨r, c⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
                        exact ⟨fun h => ⟨r, c, h, rfl⟩, fun ⟨r', c', h, he⟩ => by cases he; exact h⟩
                      rw [hset_u]
                      rw [Finset.card_biUnion (fun r1 _ r2 _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
                        simp only [Finset.mem_image] at h1 h2
                        obtain ⟨_, _, hx1⟩ := h1; obtain ⟨_, _, hx2⟩ := h2
                        exact hne (congrArg Sigma.fst (hx1.trans hx2.symm)))]
                      exact Finset.sum_congr rfl fun r _ =>
                        Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by simpa using congrArg (fun x : (r : Fin n) × Fin (lam r).val => x.2.val) h))
                    rw [h1]; simp_rw [hκ_card]; exact hκ_sum
                  have hs1 : ∑ i : Fin (k + 1), ν i = (∑ i : Fin k, ν i.castSucc) + ν (Fin.last k) := Fin.sum_univ_castSucc ν
                  omega
                · have hbij : (Finset.univ.filter fun b : (r : Fin n) × Fin (lam r).val => T b = a'.castSucc).card =
                      (Finset.univ.filter fun b : (r : Fin n) × Fin (κ r).val => T' b = a').card := by
                    refine Finset.card_bij
                      (fun b hb => ⟨b.1, ⟨b.2.val, by
                        have hba := (Finset.mem_filter.mp hb).2
                        dsimp only [T] at hba; split_ifs at hba with hc
                        · exact hc
                        · exact absurd hba (Fin.castSucc_ne_last _).symm⟩⟩)
                      (fun b hb => by
                        have hba := (Finset.mem_filter.mp hb).2
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                        dsimp only [T] at hba; split_ifs at hba with hc
                        · exact Fin.castSucc_injective k hba
                        · exact absurd hba (Fin.castSucc_ne_last _).symm)
                      (fun b1 _ b2 _ hEq => by
                        have hr := congrArg Sigma.fst hEq
                        cases b1; cases b2; dsimp at hr; subst hr
                        congr 1; exact Fin.ext (congrArg (fun x : (r : Fin n) × Fin (κ r).val => x.2.val) hEq))
                      (fun b hb => ⟨⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hstrip.2.2.1 b.1)⟩⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                          simp [T, b.2.isLt, (Finset.mem_filter.mp hb).2]⟩, rfl⟩)
                  rw [hbij]; exact hT'.2.2 a'
              · have hκ_eq : (fun r : Fin n =>
                    (⟨(Finset.univ.filter fun c : Fin (lam r).val => T ⟨r, c⟩ < Fin.last k).card, by rw [hκ_card r]; exact (κ r).isLt⟩ :
                      Fin (∑ i : Fin k, ν i.castSucc + 1))) = κ :=
                  funext fun r => Fin.ext (hκ_card r)
                refine Sigma.ext hκ_eq ?_
                have hcast : ∀ (κ1 : Fin n → Fin (∑ i : Fin k, ν i.castSucc + 1)) (h : κ1 = κ)
                    (S1 : (r : Fin n) × Fin (κ1 r).val → Fin k),
                    (∀ (r : Fin n) (c : ℕ) (h1 : c < (κ1 r).val) (h2 : c < (κ r).val),
                      (S1 ⟨r, ⟨c, h1⟩⟩).val = (T' ⟨r, ⟨c, h2⟩⟩).val) →
                    HEq S1 T' := fun κ1 h S1 hS => by
                  subst h; exact heq_of_eq (funext fun ⟨r, c⟩ => Fin.ext (hS r c.val c.isLt c.isLt))
                exact hcast _ hκ_eq _ (fun r c h1 h2 => by simp [T, h2])
  -- Specialize k = n and ν = mu.toFun!
  have h := hgen n (le_refl n) mu.toFun
  have hmu_n : ∑ j : Fin n, mu.toFun j = n := mu.property.2
  have hcard_eq : ∀ (f : Fin n → ℕ),
      (Finset.univ.filter fun T : (r : Fin n) × Fin (f r) → Fin n =>
        (∀ r c1 c2, c1 ≤ c2 → T ⟨r, c1⟩ ≤ T ⟨r, c2⟩) ∧
        (∀ r1 r2, r1 < r2 → ∀ c1 c2, c1.val = c2.val → T ⟨r1, c1⟩ < T ⟨r2, c2⟩) ∧
        (∀ a : Fin n, (Finset.univ.filter fun b => T b = a).card = mu.toFun a)).card =
      (Finset.univ.filter fun T : (r : Fin n) × Fin (f r) → Fin n =>
        IsSSYT f T ∧ tabWeight T = mu.toFun).card := fun f =>
    Finset.card_bij (fun T _ => T)
      (fun T hT => by
        have hm := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hm.1, hm.2.1⟩, funext hm.2.2⟩)
      (fun _ _ _ _ he => he)
      (fun T hT => by
        have hm := (Finset.mem_filter.mp hT).2
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1.1, hm.1.2, fun a => congrFun hm.2 a⟩, rfl⟩)
  let mkP : (lam : Fin n → Fin (∑ i : Fin n, mu.toFun i + 1)) →
      Antitone lam ∧ ∑ i, (lam i).val = ∑ i : Fin n, mu.toFun i → Part n := fun lam hmem =>
    ⟨fun i => ⟨(lam i).val, by
      have hle : (lam i).val ≤ ∑ j : Fin n, (lam j).val :=
        Finset.single_le_sum (f := fun j => (lam j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩,
      fun _ _ hrs => hmem.1 hrs, hmem.2.trans hmu_n⟩
  rw [h]
  refine Finset.sum_bij (fun lam hlam => mkP lam (Finset.mem_filter.mp hlam).2)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hEq => funext fun i => Fin.ext (congrArg (fun p : Part n => p.toFun i) hEq))
    (fun lam _ => ⟨fun i => ⟨lam.toFun i, by rw [show ∑ i : Fin n, mu.toFun i = n from mu.property.2]; exact (lam.val i).isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hrs => lam.property.1 hrs, lam.property.2.trans hmu_n.symm⟩,
      Subtype.ext (funext fun _ => Fin.ext rfl)⟩)
    (fun lam hlam => by
      have h1 := hcard_eq (fun i => (lam i).val)
      have h2 : kostka n (mkP lam (Finset.mem_filter.mp hlam).2) mu = ((Finset.univ.filter fun T : (r : Fin n) × Fin (lam r).val → Fin n =>
          IsSSYT (fun i => (lam i).val) T ∧ tabWeight T = mu.toFun).card : ℤ) := by
        have h2_gen : ∀ (f g : Fin n → ℕ) (hfg : f = g),
            (letI := Classical.decPred fun T : (r : Fin n) × Fin (f r) → Fin n => IsSSYT f T ∧ tabWeight T = mu.toFun
             Finset.univ.filter fun T => IsSSYT f T ∧ tabWeight T = mu.toFun).card =
            (Finset.univ.filter fun T : (r : Fin n) × Fin (g r) → Fin n => IsSSYT g T ∧ tabWeight T = mu.toFun).card :=
          fun f g hfg => by subst hfg; congr 1; ext T; simp
        unfold kostka
        exact congrArg (Nat.cast : ℕ → ℤ) (h2_gen (mkP lam (Finset.mem_filter.mp hlam).2).toFun (fun i => (lam i).val) rfl)
      congr 1
      rw [h2, h1]; push_cast; rfl)

-- Linear independence of {sPoly n lam | lam : Part n} via domRank leading monomial!
private lemma sPoly_coeff_eq_zero_of_not_dom {n : ℕ} (lam mu : Part n)
    (hnot : ¬ Dominates lam mu) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm mu.toFun) (sPoly n lam.toFun) = 0 := by
  simp only [sPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hprod : ∏ b : (r : Fin n) × Fin (lam.toFun r), MvPolynomial.X (T b) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (tabWeight T)) (1 : ℤ) := by
    have heq : ∏ b : (r : Fin n) × Fin (lam.toFun r), MvPolynomial.X (T b) =
        ∏ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) ℤ) ^ (tabWeight T a) := by
      rw [show (Finset.univ : Finset ((r : Fin n) × Fin (lam.toFun r))) =
          Finset.univ.biUnion (fun a : Fin n => Finset.univ.filter fun b => T b = a) by
        ext b; simp]
      rw [Finset.prod_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun x h1 h2 =>
        hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.prod_congr rfl fun a _ => ?_
      calc _ = ∏ _b ∈ Finset.univ.filter fun b => T b = a, MvPolynomial.X a :=
            Finset.prod_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
        _ = _ := by rw [Finset.prod_const, tabWeight]
    rw [heq, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hprod, MvPolynomial.coeff_monomial, if_neg]
  intro hEq
  have hwt : tabWeight T = mu.toFun := funext fun a => by
    simpa using congrArg (fun f : Fin n →₀ ℕ => f a) hEq
  apply hnot
  have hss := (Finset.mem_filter.mp hT).2
  intro k
  have hmu_s : ∑ i ∈ Finset.Iic k, mu.toFun i =
      (Finset.univ.filter fun b : (r : Fin n) × Fin (lam.toFun r) => T b ≤ k).card := by
    rw [card_le_eq_sum T k]; exact Finset.sum_congr rfl fun i _ => (congrFun hwt i).symm
  have hlam_s : ∑ i ∈ Finset.Iic k, lam.toFun i =
      (Finset.univ.filter fun b : (r : Fin n) × Fin (lam.toFun r) => b.1 ≤ k).card := by
    rw [card_le_eq_sum Sigma.fst k]; exact Finset.sum_congr rfl fun i _ => (card_row_eq lam.toFun i).symm
  rw [hmu_s, hlam_s]
  exact Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_trans (ssyt_entry_ge_row (fun _ _ hrs => lam.property.1 hrs) hss b.1 b.2) (Finset.mem_filter.mp hb).2⟩

private lemma sPoly_coeff_self {n : ℕ} (lam : Part n) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm lam.toFun) (sPoly n lam.toFun) = 1 := by
  simp only [sPoly, MvPolynomial.coeff_sum]
  have hterm : ∀ T : (r : Fin n) × Fin (lam.toFun r) → Fin n,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm lam.toFun)
        (∏ b : (r : Fin n) × Fin (lam.toFun r), (MvPolynomial.X (T b) : MvPolynomial (Fin n) ℤ)) =
      if tabWeight T = lam.toFun then 1 else 0 := fun T => by
    have hprod : ∏ b : (r : Fin n) × Fin (lam.toFun r), MvPolynomial.X (T b) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (tabWeight T)) (1 : ℤ) := by
      have heq : ∏ b : (r : Fin n) × Fin (lam.toFun r), MvPolynomial.X (T b) =
          ∏ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) ℤ) ^ (tabWeight T a) := by
        rw [show (Finset.univ : Finset ((r : Fin n) × Fin (lam.toFun r))) =
            Finset.univ.biUnion (fun a : Fin n => Finset.univ.filter fun b => T b = a) by
          ext b; simp]
        rw [Finset.prod_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun x h1 h2 =>
          hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        refine Finset.prod_congr rfl fun a _ => ?_
        calc _ = ∏ _b ∈ Finset.univ.filter fun b => T b = a, MvPolynomial.X a :=
              Finset.prod_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
          _ = _ := by rw [Finset.prod_const, tabWeight]
      rw [heq, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm lam.toFun)
        (∏ b : (r : Fin n) × Fin (lam.toFun r), (MvPolynomial.X (T b) : MvPolynomial (Fin n) ℤ)) = _
    rw [hprod, MvPolynomial.coeff_monomial]
    by_cases h : tabWeight T = lam.toFun
    · simp [h]
    · rw [if_neg (fun he => h (funext fun a => by simpa using congrArg (fun f : Fin n →₀ ℕ => f a) he)), if_neg h]
  have hsum_eq : ∑ T ∈ Finset.univ.filter (IsSSYTK lam.toFun),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm lam.toFun)
        (∏ b : (r : Fin n) × Fin (lam.toFun r), (MvPolynomial.X (T b) : MvPolynomial (Fin n) ℤ)) =
      ∑ T ∈ Finset.univ.filter (IsSSYTK lam.toFun),
        (if tabWeight T = lam.toFun then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun T _ => hterm T
  rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_filter]
  have hk := kostka_diag lam
  unfold kostka at hk
  rw [← hk]
  exact congrArg (Nat.cast : ℕ → ℤ) (Finset.card_bij (fun T _ => T)
    (fun T hT => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢; exact ⟨hT.1, hT.2⟩)
    (fun _ _ _ _ h => h)
    (fun T hT => ⟨T, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢; exact ⟨hT.1, hT.2⟩, rfl⟩))

private lemma sPoly_linearIndep {n : ℕ} (c : Part n → ℤ)
    (h : ∑ lam : Part n, (c lam : MvPolynomial (Fin n) ℤ) * sPoly n lam.toFun = 0) :
    ∀ lam : Part n, c lam = 0 := by
  by_contra hne; push Not at hne
  let S := Finset.univ.filter (fun lam : Part n => c lam ≠ 0)
  have hS : S.Nonempty := by obtain ⟨l, hl⟩ := hne; exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  obtain ⟨lam0, hlam0, hmax⟩ := Finset.exists_max_image S domRank hS
  have hc0 : c lam0 ≠ 0 := (Finset.mem_filter.mp hlam0).2
  have hcoef := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm lam0.toFun)) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, MvPolynomial.coeff_C_mul,
    show ∀ a : ℤ, (a : MvPolynomial (Fin n) ℤ) = MvPolynomial.C a from fun _ => rfl] at hcoef
  rw [Finset.sum_eq_single lam0] at hcoef
  · rw [sPoly_coeff_self, mul_one] at hcoef; exact hc0 hcoef
  · intro lam _ hne'
    by_cases hclam : c lam = 0
    · simp [hclam]
    · have hnd : ¬ Dominates lam lam0 := fun hd =>
        not_lt_of_ge (hmax lam (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclam⟩))
          (domRank_lt_of_dominates_ne hd hne')
      rw [sPoly_coeff_eq_zero_of_not_dom lam lam0 hnd, mul_zero]
  · intro h0; exact absurd (Finset.mem_univ lam0) h0

-- Bialternant identity in MvPolynomial (Fin k) ℤ (direct port from mo-155384-c2!)
private lemma geomSum_mul_sub {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (∑ t ∈ Finset.range n, a ^ t * b ^ (n - 1 - t)) * (a - b) = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hprev : (∑ t ∈ Finset.range n, a ^ t * b ^ (n - t)) =
        b * ∑ t ∈ Finset.range n, a ^ t * b ^ (n - 1 - t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < n := Finset.mem_range.mp ht
      rw [show n - t = (n - 1 - t) + 1 by omega, pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    rw [hprev, mul_assoc, ih, Nat.sub_self, pow_zero, mul_one]; ring

private lemma geomSum_diff {R : Type*} [CommRing R] (a b : R) {p q : ℕ} (hpq : p ≤ q) :
    (∑ t ∈ Finset.range q, a ^ t * b ^ (q - 1 - t)) -
      b ^ (q - p) * ∑ t ∈ Finset.range p, a ^ t * b ^ (p - 1 - t) =
    ∑ t ∈ Finset.Ico p q, a ^ t * b ^ (q - 1 - t) := by
  have hdisj : Disjoint (Finset.range p) (Finset.Ico p q) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
  rw [← range_union_Ico_eq p q hpq, Finset.sum_union hdisj, Finset.mul_sum]
  have hmatch : ∑ t ∈ Finset.range p, b ^ (q - p) * (a ^ t * b ^ (p - 1 - t)) =
      ∑ t ∈ Finset.range p, a ^ t * b ^ (q - 1 - t) :=
    Finset.sum_congr rfl fun t ht => by
      have hlt : t < p := Finset.mem_range.mp ht
      calc _ = a ^ t * (b ^ (q - p) * b ^ (p - 1 - t)) := by ring
        _ = _ := by rw [← pow_add, show q - p + (p - 1 - t) = q - 1 - t by omega]
  rw [hmatch]; ring

private lemma prod_Ioi_succ {R : Type*} [CommRing R] {m : ℕ} (z : Fin (m + 1) → R) :
    (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (z j - z i)) =
      (∏ j : Fin m, (z (Fin.last m) - z j.castSucc)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z j.castSucc - z i.castSucc)) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (Finset.Ioi (Fin.last m) : Finset (Fin (m + 1))) = ∅ := by ext x; simp [Fin.le_last]
  rw [hlast, Finset.prod_empty, mul_one]
  have hsplit : ∀ i : Fin m,
      (∏ j ∈ Finset.Ioi i.castSucc, (z j - z i.castSucc)) =
        (z (Fin.last m) - z i.castSucc) * ∏ j ∈ Finset.Ioi i, (z j.castSucc - z i.castSucc) := fun i => by
    have hset : Finset.Ioi i.castSucc =
        insert (Fin.last m) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
      ext x; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun y => by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]) x
    rw [hset, Finset.prod_insert (by simp [Fin.castSucc_ne_last]), Finset.prod_map]; rfl
  simp_rw [hsplit]; exact Finset.prod_mul_distrib

private lemma prod_sum_piFinset {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (s : Fin m → Finset ℕ) (f : Fin m → ℕ → R),
      ∏ r : Fin m, ∑ t ∈ s r, f r t =
        ∑ γ ∈ Fintype.piFinset s, ∏ r : Fin m, f r (γ r) := by
  intro m; induction m with
  | zero =>
    intro s f; simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hc : (Fintype.piFinset s).card = 1 := by rw [Fintype.card_piFinset]; simp
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
    rw [hg]; simp
  | succ m ih =>
    intro s f
    rw [Fin.prod_univ_succ, ih (fun r => s r.succ) (fun r => f r.succ), Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun (p : ℕ × (Fin m → ℕ)) _ => (Fin.cons p.1 p.2 : Fin (m + 1) → ℕ))
      (fun (γ : Fin (m + 1) → ℕ) _ => (γ 0, fun r : Fin m => γ r.succ))
      (fun p hp => by
        rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]; intro r
        exact Fin.cases (by simpa using hp.1) (fun r' => by simpa using (Fintype.mem_piFinset.mp hp.2) r') r)
      (fun γ hγ => Finset.mem_product.mpr ⟨(Fintype.mem_piFinset.mp hγ) 0,
        Fintype.mem_piFinset.mpr fun r => (Fintype.mem_piFinset.mp hγ) r.succ⟩)
      (fun _ _ => Prod.ext (by simp) (by funext r; simp))
      (fun γ _ => funext fun r => Fin.cases (by simp) (fun _ => by simp) r)
      (fun p _ => by rw [Fin.prod_univ_succ]; simp)

private lemma bialternant_gen {R : Type*} [CommRing R] (k : ℕ) (lam : Fin k → ℕ) (hlam : Antitone lam)
    (z : Fin k → R) :
    (Matrix.of fun r j : Fin k => z j ^ (lam r.rev + r.val)).det =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)) *
      (letI := Classical.decPred (IsSSYTK lam)
       ∑ T ∈ Finset.univ.filter (IsSSYTK lam), ∏ b : (r : Fin k) × Fin (lam r), z (T b)) := by
  induction k with
  | zero =>
    simp only [det_fin_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [Finset.filter_true_of_mem (fun T _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)]; simp
  | succ m ih =>
    let β : Fin (m + 1) → ℕ := fun r => lam r.rev + r.val
    have hβ_mono : StrictMono β := fun r s hrs => by
      have h1 : lam r.rev ≤ lam s.rev := hlam (Fin.rev_le_rev.mpr hrs.le)
      show lam r.rev + r.val < lam s.rev + s.val; omega
    let L : R := z (Fin.last m)
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun r j => z j ^ β r
    let Cmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j => if i = j then 1 else if i = Fin.last m then -1 else 0
    have hCmat_det : Cmat.det = 1 := by
      rw [det_of_isLowerTriangular Cmat (fun i j hij => by
        have hlt : i < j := hij
        simp only [Cmat, Matrix.of_apply, if_neg (ne_of_lt hlt)]
        rw [if_neg (fun h => by subst h; exact absurd hlt (not_lt_of_ge (Fin.le_last j)))])]
      simp [Cmat]
    let M1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun r j => if j = Fin.last m then L ^ β r else z j ^ β r - L ^ β r
    have hM1_eq : M * Cmat = M1 := by
      ext r j; simp only [mul_apply, M, Cmat, M1, Matrix.of_apply]
      by_cases hj : j = Fin.last m
      · subst hj
        calc _ = ∑ i : Fin (m + 1), (if i = Fin.last m then z i ^ β r else 0) :=
              Finset.sum_congr rfl fun i _ => by by_cases hi : i = Fin.last m <;> simp [hi]
          _ = L ^ β r := by simp [L]
          _ = _ := by rw [if_pos rfl]
      · calc _ = ∑ i : Fin (m + 1), ((if i = j then z i ^ β r else 0) + (if i = Fin.last m then -(z i ^ β r) else 0)) :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hij : i = j
                · subst hij; simp [hj]
                · by_cases hil : i = Fin.last m
                  · subst hil; simp [hij]
                  · simp [hij, hil]
          _ = z j ^ β r - L ^ β r := by rw [Finset.sum_add_distrib]; simp [L]; ring
          _ = _ := by rw [if_neg hj]
    let M2 : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun r j =>
        if j = Fin.last m then L ^ β r
        else ∑ t ∈ Finset.range (β r), z j ^ t * L ^ (β r - 1 - t)
    let Dcol : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      diagonal fun j => if j = Fin.last m then 1 else z j - L
    have hM2_eq : M2 * Dcol = M1 := by
      ext r j; simp only [mul_diagonal, M2, Dcol, M1, Matrix.of_apply]
      by_cases hj : j = Fin.last m
      · simp [hj]
      · simp only [if_neg hj]; exact geomSum_mul_sub (z j) L (β r)
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun r i =>
        if r = i then 1 else if r.val = i.val + 1 then -(L ^ (β r - β i)) else 0
    have hE_det : E.det = 1 := by
      rw [det_of_isLowerTriangular E (fun r i hri => by
        have hlt : r < i := hri
        simp only [E, Matrix.of_apply, if_neg (ne_of_lt hlt),
          if_neg (show r.val ≠ i.val + 1 by have : r.val < i.val := hlt; omega)])]
      simp [E]
    let M3 : Matrix (Fin (m + 1)) (Fin (m + 1)) R := E * M2
    have hM3_last : ∀ r : Fin (m + 1), M3 r (Fin.last m) = if r = 0 then L ^ β 0 else 0 := fun r => by
      simp only [M3, mul_apply, E, M2, Matrix.of_apply]
      refine Fin.cases (by simp) (fun r' => ?_) r
      rw [if_neg (Fin.succ_ne_zero r')]
      calc _ = ∑ i : Fin (m + 1), ((if i = r'.succ then L ^ β i else 0) +
                (if i = r'.castSucc then -(L ^ (β r'.succ - β i) * L ^ β i) else 0)) :=
            Finset.sum_congr rfl fun i _ => by
              simp only [if_true]
              by_cases h1 : i = r'.succ
              · subst h1; simp [show r'.succ ≠ r'.castSucc by intro h; have := congrArg Fin.val h; simp at this]
              · by_cases h2 : i = r'.castSucc
                · subst h2; simp [h1, Ne.symm h1]
                · have hne : r'.succ.val ≠ i.val + 1 := fun h => h2 (Fin.ext (by change i.val = r'.val; change r'.val + 1 = i.val + 1 at h; omega))
                  rw [if_neg (Ne.symm h1), if_neg hne, if_neg h1, if_neg h2]; ring
        _ = L ^ β r'.succ - L ^ (β r'.succ - β r'.castSucc) * L ^ β r'.castSucc := by
            rw [Finset.sum_add_distrib]; simp; ring
        _ = 0 := by rw [← pow_add, Nat.sub_add_cancel (hβ_mono r'.castSucc_lt_succ).le, sub_self]
    have hM3_sub : ∀ (r j : Fin m),
        M3 r.succ j.castSucc =
          ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t) := fun r j => by
      simp only [M3, mul_apply, E, M2, Matrix.of_apply, if_neg (Fin.castSucc_ne_last j)]
      calc _ = ∑ i : Fin (m + 1), ((if i = r.succ then ∑ t ∈ Finset.range (β i), z j.castSucc ^ t * L ^ (β i - 1 - t) else 0) +
                (if i = r.castSucc then -(L ^ (β r.succ - β i) * ∑ t ∈ Finset.range (β i), z j.castSucc ^ t * L ^ (β i - 1 - t)) else 0)) :=
            Finset.sum_congr rfl fun i _ => by
              by_cases h1 : i = r.succ
              · subst h1; simp [show r.succ ≠ r.castSucc by intro h; have := congrArg Fin.val h; simp at this]
              · by_cases h2 : i = r.castSucc
                · subst h2; simp [h1, Ne.symm h1]
                · have hne : r.succ.val ≠ i.val + 1 := fun h => h2 (Fin.ext (by change i.val = r.val; change r.val + 1 = i.val + 1 at h; omega))
                  rw [if_neg (Ne.symm h1), if_neg hne, if_neg h1, if_neg h2]; ring
        _ = (∑ t ∈ Finset.range (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)) -
              L ^ (β r.succ - β r.castSucc) * ∑ t ∈ Finset.range (β r.castSucc), z j.castSucc ^ t * L ^ (β r.castSucc - 1 - t) := by
            rw [Finset.sum_add_distrib]; simp; ring
        _ = _ := geomSum_diff (z j.castSucc) L (hβ_mono r.castSucc_lt_succ).le
    have hM3_det : M3.det = (-1 : R) ^ m * L ^ β 0 *
        (Matrix.of fun r j : Fin m =>
          ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det := by
      rw [det_succ_column M3 (Fin.last m), Fin.sum_univ_succ]
      simp only [hM3_last, if_neg (Fin.succ_ne_zero _), zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_zero]
      congr 1
      have hsub : M3.submatrix Fin.succ (Fin.last m).succAbove =
          Matrix.of fun r j : Fin m =>
            ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t) := by
        ext r j; simp only [submatrix_apply, Fin.succAbove_last, Matrix.of_apply]; exact hM3_sub r j
      rw [hsub]
    have hDcol_det : Dcol.det = (-1 : R) ^ m * ∏ j : Fin m, (L - z j.castSucc) := by
      simp only [Dcol, det_diagonal, Fin.prod_univ_castSucc, if_neg (Fin.castSucc_ne_last _), if_true, mul_one]
      have : ∀ j : Fin m, z j.castSucc - L = (-1 : R) * (L - z j.castSucc) := fun _ => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hM_det : M.det = L ^ β 0 * (∏ j : Fin m, (L - z j.castSucc)) *
        (Matrix.of fun r j : Fin m =>
          ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det := by
      have h1 : M.det = M2.det * Dcol.det := by
        calc M.det = M.det * Cmat.det := by rw [hCmat_det, mul_one]
          _ = (M * Cmat).det := (det_mul M Cmat).symm
          _ = M1.det := by rw [hM1_eq]
          _ = (M2 * Dcol).det := by rw [hM2_eq]
          _ = M2.det * Dcol.det := det_mul M2 Dcol
      have h2 : M2.det = M3.det := by
        calc M2.det = E.det * M2.det := by rw [hE_det, one_mul]
          _ = M3.det := (det_mul E M2).symm
      rw [h1, h2, hM3_det, hDcol_det]
      have hsign : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by rw [← mul_pow]; norm_num
      set D := (Matrix.of fun r j : Fin m =>
        ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det
      calc (-1 : R) ^ m * L ^ β 0 * D * ((-1 : R) ^ m * ∏ j : Fin m, (L - z j.castSucc))
          = ((-1 : R) ^ m * (-1 : R) ^ m) * (L ^ β 0 * (∏ j : Fin m, (L - z j.castSucc)) * D) := by ring
        _ = _ := by rw [hsign, one_mul]
    have hmulti :
        (Matrix.of fun r j : Fin m =>
          ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det =
        ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
          (∏ r : Fin m, L ^ (β r.succ - 1 - γ r)) * (Matrix.of fun r j : Fin m => z j.castSucc ^ γ r).det := by
      rw [det_apply]
      calc ∑ σ : Perm (Fin m), Perm.sign σ •
              ∏ r : Fin m, ∑ t ∈ Finset.Ico (β (σ r).castSucc) (β (σ r).succ),
                z r.castSucc ^ t * L ^ (β (σ r).succ - 1 - t)
          = ∑ σ : Perm (Fin m), Perm.sign σ •
              ∏ r : Fin m, ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ),
                z (σ⁻¹ r).castSucc ^ t * L ^ (β r.succ - 1 - t) :=
            Finset.sum_congr rfl fun σ _ => congrArg _ (Fintype.prod_equiv σ⁻¹ _ _ fun r => by simp).symm
        _ = ∑ σ : Perm (Fin m), ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
              Perm.sign σ • ∏ r : Fin m, z (σ⁻¹ r).castSucc ^ γ r * L ^ (β r.succ - 1 - γ r) :=
            Finset.sum_congr rfl fun σ _ => by rw [prod_sum_piFinset, Finset.smul_sum]
        _ = ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
              (∏ r : Fin m, L ^ (β r.succ - 1 - γ r)) *
                ∑ σ : Perm (Fin m), Perm.sign σ • ∏ r : Fin m, z (σ⁻¹ r).castSucc ^ γ r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
        _ = _ := Finset.sum_congr rfl fun γ _ => congrArg _ (by
            rw [← det_transpose (Matrix.of fun r j : Fin m => z j.castSucc ^ γ r), det_apply]
            exact Fintype.sum_equiv (Equiv.inv (Perm (Fin m))) _ _ fun σ => by
              simp only [Equiv.inv_apply, Perm.sign_inv, transpose_apply, Matrix.of_apply])
    let Mset := Finset.univ.filter (fun mu : Fin m → Fin (lam 0 + 1) =>
      InterlacesP lam (fun r => (mu r).val))
    have hbij :
        ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
          (∏ r : Fin m, L ^ (β r.succ - 1 - γ r)) * (Matrix.of fun r j : Fin m => z j.castSucc ^ γ r).det =
        ∑ mu ∈ Mset,
          (∏ r : Fin m, L ^ (β r.succ - 1 - ((mu r.rev).val + r.val))) *
            (Matrix.of fun r j : Fin m => z j.castSucc ^ ((mu r.rev).val + r.val)).det := by
      have hβ_cast : ∀ r : Fin m, β r.castSucc = lam r.rev.succ + r.val := fun r => by
        change lam r.castSucc.rev + r.castSucc.val = lam r.rev.succ + r.val
        rw [Fin.rev_castSucc, Fin.val_castSucc]
      have hβ_succ : ∀ r : Fin m, β r.succ = lam r.rev.castSucc + r.val + 1 := fun r => by
        change lam r.succ.rev + r.succ.val = lam r.rev.castSucc + r.val + 1
        have hrv : r.succ.rev = r.rev.castSucc := Fin.ext (by simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega)
        rw [hrv, Fin.val_succ]; omega
      refine Finset.sum_bij'
        (fun γ hγ r => ⟨γ r.rev - r.rev.val, by
          have hhi := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r.rev)).2
          have hβh := hβ_succ r.rev; simp only [Fin.rev_rev] at hβh
          have h0 := hlam (Fin.zero_le r.castSucc); omega⟩)
        (fun mu _ r => (mu r.rev).val + r.val)
        (fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
          dsimp only
          have hlo := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r.rev)).1
          have hhi := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r.rev)).2
          have hβl := hβ_cast r.rev; have hβh := hβ_succ r.rev
          simp only [Fin.rev_rev] at hβl hβh; omega⟩)
        (fun mu hmu => by
          have hm := (Finset.mem_filter.mp hmu).2
          rw [Fintype.mem_piFinset]; intro r; rw [Finset.mem_Ico]
          have hlo : lam r.rev.succ ≤ (mu r.rev).val := (hm r.rev).1
          have hhi : (mu r.rev).val ≤ lam r.rev.castSucc := (hm r.rev).2
          have hβl := hβ_cast r; have hβh := hβ_succ r; omega)
        (fun γ hγ => funext fun r => by
          dsimp only
          have hlo := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r)).1
          have hβl := hβ_cast r; simp only [Fin.rev_rev]; omega)
        (fun _ _ => funext fun _ => Fin.ext (by dsimp only; simp only [Fin.rev_rev]; omega))
        (fun γ hγ => by
          have hrew : ∀ r : Fin m, γ r - r.val + r.val = γ r := fun r => by
            have hlo := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r)).1
            have hβl := hβ_cast r; omega
          dsimp only; simp only [Fin.rev_rev, hrew])
    -- Branching for general CommRing R via MvPolynomial.eval₂ (RingHom.id) / aeval!
    have hbranchR :
        (letI := Classical.decPred (IsSSYTK lam)
         ∑ T ∈ Finset.univ.filter (IsSSYTK lam), ∏ b : (r : Fin (m + 1)) × Fin (lam r), z (T b)) =
        ∑ mu ∈ Mset,
          (letI := Classical.decPred (IsSSYTK (fun r => (mu r).val))
           ∑ T ∈ Finset.univ.filter (IsSSYTK (fun r => (mu r).val)), ∏ b : (r : Fin m) × Fin (mu r).val, z (T b).castSucc) *
          L ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) := by
      have hpoly := sPoly_branching lam hlam
      let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) z
      have hev : φ (sPoly (m + 1) lam) = φ (∑ mu ∈ Mset,
          MvPolynomial.rename Fin.castSucc (sPoly m (fun r => (mu r).val)) *
          MvPolynomial.X (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val)) :=
        congrArg φ hpoly
      have hL_ev : (letI := Classical.decPred (IsSSYTK lam)
          ∑ T ∈ Finset.univ.filter (IsSSYTK lam), ∏ b : (r : Fin (m + 1)) × Fin (lam r), z (T b)) =
          φ (sPoly (m + 1) lam) := by
        unfold sPoly
        simp only [map_sum, map_prod, φ, MvPolynomial.eval₂Hom_X']
      rw [hL_ev, hev]
      simp only [sPoly, map_sum, map_mul, map_pow, map_prod, φ, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_rename, MvPolynomial.eval₂_X]
      refine Finset.sum_congr rfl fun mu _ => ?_
      congr 1
    rw [hM_det, hmulti, hbij, hbranchR, prod_Ioi_succ z]
    calc _ = ∑ mu ∈ Mset,
            (∏ j : Fin m, (L - z j.castSucc)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z j.castSucc - z i.castSucc)) *
            ((letI := Classical.decPred (IsSSYTK (fun r => (mu r).val))
              ∑ T ∈ Finset.univ.filter (IsSSYTK (fun r => (mu r).val)), ∏ b : (r : Fin m) × Fin (mu r).val, z (T b).castSucc) *
              L ^ (β 0 + ∑ r : Fin m, (β r.succ - 1 - ((mu r.rev).val + r.val)))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mu hmu => ?_
          have hm := (Finset.mem_filter.mp hmu).2
          rw [ih (fun r => (mu r).val) (interlacesP_antitone hlam hm) (fun j => z j.castSucc),
              Finset.prod_pow_eq_pow_sum, pow_add]; ring
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mu hmu => ?_
          have hm := (Finset.mem_filter.mp hmu).2
          congr 2
          have hterm : ∀ r : Fin m,
              β r.succ - 1 - ((mu r.rev).val + r.val) = lam r.rev.castSucc - (mu r.rev).val := fun r => by
            have hhi := (hm r.rev).2
            have hβh : β r.succ = lam r.rev.castSucc + r.val + 1 := by simp only [β, Fin.rev_succ, Fin.val_succ]; omega
            omega
          simp_rw [hterm]
          have hrev : ∑ r : Fin m, (lam r.rev.castSucc - (mu r.rev).val) =
              ∑ r : Fin m, (lam r.castSucc - (mu r).val) :=
            Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
          rw [hrev, show β 0 = lam (Fin.last m) by simp [β]]
          have hsum_sub : ∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val =
              ∑ r : Fin m, lam r.castSucc := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hm r).2
          change z (Fin.last m) ^ (lam (Fin.last m) + ∑ r : Fin m, (lam r.castSucc - (mu r).val)) = _
          congr 1
          calc lam (Fin.last m) + ∑ r : Fin m, (lam r.castSucc - (mu r).val)
              = (∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val +
                  lam (Fin.last m)) - ∑ r : Fin m, (mu r).val := by
                rw [add_right_comm, Nat.add_sub_cancel, add_comm]
            _ = ∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val := by
                rw [hsum_sub, ← Fin.sum_univ_castSucc]

-- Jacobi–Trudi identity via PowerSeries!
private noncomputable def eDel {k : ℕ} (j : Fin k) (r : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∑ s ∈ (Finset.univ.erase j).powersetCard r, ∏ l ∈ s, MvPolynomial.X l

private lemma hPoly_mul_eDel (k : ℕ) (j : Fin k) (d : ℕ) :
    ∑ r : Fin k, hPolyZ k ((d : ℤ) - (r.val : ℤ)) *
      ((-1 : MvPolynomial (Fin k) ℤ) ^ r.val * eDel j r.val) = MvPolynomial.X j ^ d := by
  let R := MvPolynomial (Fin k) ℤ
  let geom : R → PowerSeries R := fun a => PowerSeries.mk fun m => a ^ m
  have hgeom : ∀ a : R, geom a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := fun a => by
    apply PowerSeries.ext; intro m
    rw [mul_sub, mul_one, map_sub]
    cases m with
    | zero => simp [geom]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
          show geom a * (PowerSeries.C a * PowerSeries.X) = PowerSeries.C a * (geom a * PowerSeries.X) by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
      simp only [geom, PowerSeries.coeff_mk, pow_succ]; ring
  have hprod_geom : ∀ (s : Finset (Fin k)),
      ∏ l ∈ s, geom (MvPolynomial.X l) =
      PowerSeries.mk fun m =>
        ∑ α ∈ Finset.univ.filter (fun α : Fin k → Fin (m + 1) =>
            (∀ l, l ∉ s → (α l).val = 0) ∧ ∑ l, (α l).val = m),
          ∏ l : Fin k, MvPolynomial.X l ^ (α l).val := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      ext m; simp only [Finset.prod_empty, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      cases m with
      | zero =>
        rw [if_pos rfl]
        have hs : (Finset.univ.filter fun α : Fin k → Fin 1 =>
            (∀ l, l ∉ (∅ : Finset (Fin k)) → (α l).val = 0) ∧ ∑ l, (α l).val = 0) = {fun _ => 0} := by
          ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => funext fun i => Fin.ext (by have := (α i).isLt; omega), fun h => by subst h; simp⟩
        rw [hs]; simp
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m)]
        have hs : (Finset.univ.filter fun α : Fin k → Fin (m + 2) =>
            (∀ l, l ∉ (∅ : Finset (Fin k)) → (α l).val = 0) ∧ ∑ l, (α l).val = m + 1) = ∅ := by
          ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            not_false_eq_true, forall_true_left, iff_false]
          rintro ⟨h0, hsum⟩
          have : ∑ l : Fin k, (α l).val = 0 := Finset.sum_eq_zero fun l _ => h0 l
          omega
        rw [hs]; simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, ih]
      apply PowerSeries.ext; intro m
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [geom, PowerSeries.coeff_mk]
      rw [show (∑ x ∈ Finset.range (m + 1),
          MvPolynomial.X a ^ x * ∑ α ∈ Finset.univ.filter (fun α : Fin k → Fin (m - x + 1) =>
            (∀ l, l ∉ s → (α l).val = 0) ∧ ∑ l, (α l).val = m - x),
            ∏ l : Fin k, MvPolynomial.X l ^ (α l).val) =
          ∑ x ∈ Finset.range (m + 1),
          ∑ α ∈ Finset.univ.filter (fun α : Fin k → Fin (m - x + 1) =>
            (∀ l, l ∉ s → (α l).val = 0) ∧ ∑ l, (α l).val = m - x),
            MvPolynomial.X a ^ x * ∏ l : Fin k, MvPolynomial.X l ^ (α l).val from
        Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _]
      have hsig_eq : ∑ x ∈ Finset.range (m + 1),
          ∑ α ∈ Finset.univ.filter (fun α : Fin k → Fin (m - x + 1) =>
              (∀ l, l ∉ s → (α l).val = 0) ∧ ∑ l, (α l).val = m - x),
            MvPolynomial.X a ^ x * ∏ l : Fin k, MvPolynomial.X l ^ (α l).val =
          ∑ p ∈ (Finset.range (m + 1)).sigma (fun x =>
            Finset.univ.filter (fun α : Fin k → Fin (m - x + 1) =>
              (∀ l, l ∉ s → (α l).val = 0) ∧ ∑ l, (α l).val = m - x)),
            MvPolynomial.X a ^ p.1 * ∏ l : Fin k, MvPolynomial.X l ^ (p.2 l).val :=
        (Finset.sum_sigma (Finset.range (m + 1))
          (fun x => Finset.univ.filter (fun α : Fin k → Fin (m - x + 1) =>
              (∀ l, l ∉ s → (α l).val = 0) ∧ ∑ l, (α l).val = m - x))
          (fun p => (MvPolynomial.X a : R) ^ p.1 * ∏ l : Fin k, MvPolynomial.X l ^ (p.2 l).val)).symm
      rw [hsig_eq]
      refine Finset.sum_bij
        (fun p hp => fun l : Fin k =>
          if l = a then ⟨p.1, by have := (Finset.mem_sigma.mp hp).1; rw [Finset.mem_range] at this; omega⟩
          else ⟨(p.2 l).val, by
            have := (Finset.mem_sigma.mp hp).1; rw [Finset.mem_range] at this
            have := (p.2 l).isLt; omega⟩)
        (fun p hp => by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l hl => ?_, ?_⟩
          · have hla : l ≠ a := fun h => hl (by simp [h])
            have hls : l ∉ s := fun h => hl (Finset.mem_cons_of_mem h)
            simp only [if_neg hla]; exact hp.2.1 l hls
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have hrest : ∑ l ∈ Finset.univ.erase a, (if l = a then p.1 else (p.2 l).val) =
                ∑ l : Fin k, (p.2 l).val := by
              rw [← Finset.add_sum_erase Finset.univ (fun l => (p.2 l).val) (Finset.mem_univ a),
                  hp.2.1 a ha, zero_add]
              exact Finset.sum_congr rfl fun l hl => if_neg (Finset.mem_erase.mp hl).1
            rw [show (∑ l ∈ Finset.univ.erase a,
                (if l = a then (⟨p.1, _⟩ : Fin (m + 1)) else ⟨(p.2 l).val, _⟩).val) =
                ∑ l ∈ Finset.univ.erase a, (if l = a then p.1 else (p.2 l).val) from
              Finset.sum_congr rfl fun l _ => by by_cases h : l = a <;> simp [h]]
            rw [hrest, hp.2.2]
            have h1 : p.1 < m + 1 := hp.1
            simp only [↓reduceIte]
            omega)
        (fun ⟨x1, α1⟩ h1 ⟨x2, α2⟩ h2 hEq => by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hx : x1 = x2 := by
            have := congrArg (fun f : Fin k → Fin (m + 1) => (f a).val) hEq; simpa using this
          subst hx
          refine Sigma.ext rfl (heq_of_eq (funext fun l => Fin.ext ?_))
          by_cases hl : l = a
          · subst hl; rw [h1.2.1 l ha, h2.2.1 l ha]
          · have := congrArg (fun f : Fin k → Fin (m + 1) => (f l).val) hEq; simpa [hl] using this)
        (fun α hα => by
          have ⟨hz, hsum⟩ := (Finset.mem_filter.mp hα).2
          have hle : (α a).val ≤ m := by
            have h1 : (α a).val ≤ ∑ i : Fin k, (α i).val :=
              Finset.single_le_sum (f := fun i => (α i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            omega
          let α' : Fin k → Fin (m - (α a).val + 1) := fun l =>
            if hl : l = a then 0 else ⟨(α l).val, by
              have hrest := Finset.add_sum_erase Finset.univ (fun l => (α l).val) (Finset.mem_univ a)
              have h1 : (α l).val ≤ ∑ q ∈ Finset.univ.erase a, (α q).val :=
                Finset.single_le_sum (f := fun q => (α q).val) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
              omega⟩
          refine ⟨⟨(α a).val, α'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l hl => by
              by_cases hla : l = a
              · simp [α', hla]
              · simp [α', hla, hz l (by simp [hl, hla])],
              by
                rw [← Finset.add_sum_erase Finset.univ (fun l => (α' l).val) (Finset.mem_univ a)]
                have ha' : (α' a).val = 0 := by simp [α']
                rw [ha', zero_add]
                have hrest := Finset.add_sum_erase Finset.univ (fun l => (α l).val) (Finset.mem_univ a)
                have hcong : ∑ l ∈ Finset.univ.erase a, (α' l).val =
                    ∑ l ∈ Finset.univ.erase a, (α l).val :=
                  Finset.sum_congr rfl fun l hl => by dsimp only [α']; rw [dif_neg (Finset.mem_erase.mp hl).1]
                rw [hcong]; dsimp only; omega⟩⟩, funext fun l => Fin.ext (by
                  by_cases hla : l = a
                  · simp [hla]
                  · simp [α', hla])⟩)
        (fun ⟨x, α⟩ h => by
          have ha0 : (α a).val = 0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2.1 a ha
          rw [← Finset.mul_prod_erase Finset.univ (fun l => MvPolynomial.X l ^ (α l).val) (Finset.mem_univ a),
              ha0, pow_zero, one_mul]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          congr 1
          · simp
          · exact Finset.prod_congr rfl fun l hl => by simp [Finset.mem_erase.mp hl |>.1])
  have hHps : ∏ l : Fin k, geom (MvPolynomial.X l) = PowerSeries.mk fun m => hPoly k m := by
    rw [hprod_geom Finset.univ]; ext m; simp [hPoly]
  have hEprod : ∏ l ∈ Finset.univ.erase j, (1 - PowerSeries.C (MvPolynomial.X l : R) * PowerSeries.X) =
      ∑ r ∈ Finset.range k, PowerSeries.C ((-1 : R) ^ r * eDel j r) * PowerSeries.X ^ r := by
    have h1 : ∏ l ∈ Finset.univ.erase j, (1 + (-(PowerSeries.C (MvPolynomial.X l : R) * PowerSeries.X))) =
        ∑ s ∈ (Finset.univ.erase j).powerset,
          ∏ l ∈ s, (-(PowerSeries.C (MvPolynomial.X l : R) * PowerSeries.X)) := by
      rw [Finset.prod_one_add]
    have hsub : ∏ l ∈ Finset.univ.erase j, (1 - PowerSeries.C (MvPolynomial.X l : R) * PowerSeries.X) =
        ∑ s ∈ (Finset.univ.erase j).powerset,
          ∏ l ∈ s, (-(PowerSeries.C (MvPolynomial.X l : R) * PowerSeries.X)) := by
      simpa only [sub_eq_add_neg] using h1
    rw [hsub]
    have hcard : (Finset.univ.erase j).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hpart : (Finset.univ.erase j).powerset =
        (Finset.range k).biUnion (fun r => (Finset.univ.erase j).powersetCard r) := by
      ext s; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun hs => ⟨s.card, by have := Finset.card_le_card hs; have := j.isLt; omega, hs, rfl⟩,
        fun ⟨_, _, hs, _⟩ => hs⟩
    rw [hpart, Finset.sum_biUnion (fun r1 _ r2 _ hne => Finset.disjoint_left.mpr fun s h1 h2 =>
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [eDel, Finset.sum_mul, Finset.mul_sum, map_mul, map_pow, map_neg, map_one, map_sum, map_prod]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsc := (Finset.mem_powersetCard.mp hs).2
    calc ∏ l ∈ s, (-(PowerSeries.C (MvPolynomial.X l) * PowerSeries.X))
        = ∏ l ∈ s, ((-1 : PowerSeries R) * PowerSeries.C (MvPolynomial.X l) * PowerSeries.X) :=
          Finset.prod_congr rfl fun _ _ => by ring
      _ = (∏ _l ∈ s, (-1 : PowerSeries R)) * (∏ l ∈ s, PowerSeries.C (MvPolynomial.X l)) *
            (∏ _l ∈ s, (PowerSeries.X : PowerSeries R)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (-1 : PowerSeries R) ^ r * (∏ l ∈ s, PowerSeries.C (MvPolynomial.X l)) * PowerSeries.X ^ r := by
          rw [Finset.prod_const, Finset.prod_const, hsc]
  have hps_id : (PowerSeries.mk fun m => hPoly k m) *
      (∑ r ∈ Finset.range k, PowerSeries.C ((-1 : R) ^ r * eDel j r) * PowerSeries.X ^ r) =
      geom (MvPolynomial.X j) := by
    rw [← hHps, ← hEprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_assoc,
        ← Finset.prod_mul_distrib]
    simp_rw [hgeom, Finset.prod_const_one, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff d) hps_id
  simp only [geom, PowerSeries.coeff_mk, map_sum, Finset.mul_sum] at hcoeff
  rw [← hcoeff, Fin.sum_univ_eq_sum_range (f := fun r =>
    hPolyZ k ((d : ℤ) - (r : ℤ)) * ((-1 : R) ^ r * eDel j r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (PowerSeries.mk fun m => hPoly k m) *
        (PowerSeries.C ((-1 : R) ^ r * eDel j r) * PowerSeries.X ^ r) =
      PowerSeries.C ((-1 : R) ^ r * eDel j r) *
        ((PowerSeries.mk fun m => hPoly k m) * PowerSeries.X ^ r) by ring,
      PowerSeries.coeff_C_mul]
  by_cases hle : r ≤ d
  · rw [PowerSeries.coeff_mul_X_pow', if_pos hle, PowerSeries.coeff_mk, hPolyZ,
        if_neg (by omega), show ((d : ℤ) - (r : ℤ)).toNat = d - r by omega, mul_comm]
  · rw [PowerSeries.coeff_mul_X_pow', if_neg hle, mul_zero, hPolyZ, if_pos (by omega), zero_mul]

private lemma jacobi_trudi (n : ℕ) (lam : Part n) :
    sPoly n lam.toFun =
      (Matrix.of fun i c : Fin n => hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + (c.val : ℤ))).det := by
  let R := MvPolynomial (Fin n) ℤ
  let H : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i c => hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + (c.val : ℤ))
  let E : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun c j => (-1 : R) ^ (n - 1 - c.val) * eDel j (n - 1 - c.val)
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => MvPolynomial.X j ^ (lam.toFun i + (n - 1 - i.val))
  have hHM : ∀ (p : Part n),
      (Matrix.of fun i c : Fin n => hPolyZ n ((p.toFun i : ℤ) - (i.val : ℤ) + (c.val : ℤ))) * E =
      Matrix.of fun i j : Fin n => MvPolynomial.X j ^ (p.toFun i + (n - 1 - i.val)) := fun p => by
    apply Matrix.ext; intro i j; simp only [Matrix.mul_apply, E, Matrix.of_apply]
    have hrew := Fintype.sum_equiv Fin.revPerm
      (fun c : Fin n => hPolyZ n ((p.toFun i : ℤ) - (i.val : ℤ) + (c.val : ℤ)) *
        ((-1 : R) ^ (n - 1 - c.val) * eDel j (n - 1 - c.val)))
      (fun r : Fin n => hPolyZ n (((p.toFun i + (n - 1 - i.val) : ℕ) : ℤ) - (r.val : ℤ)) *
        ((-1 : R) ^ r.val * eDel j r.val))
      (fun c => by
        have h1 : (Fin.revPerm c).val = n - 1 - c.val := by change c.rev.val = _; rw [Fin.val_rev]; omega
        have h2 : (p.toFun i : ℤ) - (i.val : ℤ) + (c.val : ℤ) =
            ((p.toFun i + (n - 1 - i.val) : ℕ) : ℤ) - ((Fin.revPerm c).val : ℤ) := by
          rw [h1]; have := c.isLt; have := i.isLt; omega
        rw [h2, h1])
    rw [hrew]; exact hPoly_mul_eDel n j (p.toFun i + (n - 1 - i.val))
  -- Compute det E using lam = 0!
  let H0 : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i c => hPolyZ n ((c.val : ℤ) - (i.val : ℤ))
  have hH0_det : H0.det = 1 := by
    rw [← det_transpose H0, det_of_isLowerTriangular H0.transpose (fun c i hci => by
      have hlt : c < i := hci
      simp only [transpose_apply, H0, Matrix.of_apply, hPolyZ]
      rw [if_pos (by change c.val < i.val at hlt; omega)])]
    simp [H0, hPolyZ, hPoly_zero_eq_one]
  let Δ : R := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
  have hE_eq : H0 * E = Matrix.of fun i j : Fin n => MvPolynomial.X j ^ (n - 1 - i.val) := by
    apply Matrix.ext; intro i j; simp only [Matrix.mul_apply, H0, E, Matrix.of_apply]
    have hrew := Fintype.sum_equiv Fin.revPerm
      (fun c : Fin n => hPolyZ n ((c.val : ℤ) - (i.val : ℤ)) *
        ((-1 : R) ^ (n - 1 - c.val) * eDel j (n - 1 - c.val)))
      (fun r : Fin n => hPolyZ n (((n - 1 - i.val : ℕ) : ℤ) - (r.val : ℤ)) *
        ((-1 : R) ^ r.val * eDel j r.val))
      (fun c => by
        have h1 : (Fin.revPerm c).val = n - 1 - c.val := by change c.rev.val = _; rw [Fin.val_rev]; omega
        have h2 : (c.val : ℤ) - (i.val : ℤ) =
            ((n - 1 - i.val : ℕ) : ℤ) - ((Fin.revPerm c).val : ℤ) := by
          rw [h1]; have := c.isLt; have := i.isLt; omega
        rw [h2, h1])
    rw [hrew]; exact hPoly_mul_eDel n j (n - 1 - i.val)
  have hE_det : E.det = Perm.sign (Fin.revPerm (n := n)) • Δ := by
    have h1 : E.det = (Matrix.of fun i j : Fin n => MvPolynomial.X j ^ (n - 1 - i.val)).det := by
      rw [← hE_eq, det_mul, hH0_det, one_mul]
    rw [h1]
    have hsub : (Matrix.of fun i j : Fin n => (MvPolynomial.X j : R) ^ (n - 1 - i.val)) =
        (Matrix.of fun i j : Fin n => (MvPolynomial.X j : R) ^ i.val).submatrix Fin.revPerm id := by
      apply Matrix.ext; intro i j; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    rw [hsub, det_permute, Units.smul_def, zsmul_eq_mul]
    congr 1
    have hb := bialternant_gen n (fun _ => 0) (fun _ _ _ => le_rfl) (fun j => (MvPolynomial.X j : R))
    simp only [zero_add] at hb
    have hsum1 : (letI := Classical.decPred (IsSSYTK (fun _ : Fin n => 0))
        ∑ T ∈ Finset.univ.filter (IsSSYTK (fun _ : Fin n => 0)),
          ∏ b : (r : Fin n) × Fin (0 : ℕ), (MvPolynomial.X (T b) : R)) = 1 := by
      rw [Finset.filter_true_of_mem (fun T _ => ⟨fun _ c => Fin.elim0 c, fun _ _ _ c => Fin.elim0 c⟩)]
      have hcard : (Finset.univ : Finset ((r : Fin n) × Fin 0 → Fin n)).card = 1 := by simp
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard
      rw [hx0, Finset.sum_singleton]; exact Finset.prod_eq_one fun b _ => Fin.elim0 b.2
    rw [hsum1, mul_one] at hb
    exact hb
  have hM_det : M.det = Perm.sign (Fin.revPerm (n := n)) • (Δ * sPoly n lam.toFun) := by
    have hsub : M = (Matrix.of fun r j : Fin n => (MvPolynomial.X j : R) ^ (lam.toFun r.rev + r.val)).submatrix Fin.revPerm id := by
      apply Matrix.ext; intro i j; simp only [M, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev, Fin.rev_rev]; congr 1; omega
    rw [hsub, det_permute, Units.smul_def, zsmul_eq_mul]
    congr 1
    exact bialternant_gen n lam.toFun (fun _ _ hrs => lam.property.1 hrs) (fun j => (MvPolynomial.X j : R))
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval fun i : Fin n => (i.val : ℤ)) h0
    simp only [Δ, map_prod, map_sub, MvPolynomial.eval_X, map_zero] at hev
    rw [Finset.prod_eq_zero_iff] at hev
    obtain ⟨i, _, hi⟩ := hev
    rw [Finset.prod_eq_zero_iff] at hi
    obtain ⟨j, hj, hij⟩ := hi
    have hlt : (i : Fin n) < j := Finset.mem_Ioi.mp hj
    change i.val < j.val at hlt
    omega
  have hmul : H.det * (Perm.sign (Fin.revPerm (n := n)) • Δ) = Perm.sign (Fin.revPerm (n := n)) • (Δ * sPoly n lam.toFun) := by
    rw [← hE_det, ← det_mul, hHM lam, hM_det]
  have hmul' : (Perm.sign (Fin.revPerm (n := n)) • Δ) * H.det = (Perm.sign (Fin.revPerm (n := n)) • Δ) * sPoly n lam.toFun := by
    calc _ = H.det * (Perm.sign (Fin.revPerm (n := n)) • Δ) := mul_comm _ _
      _ = Perm.sign (Fin.revPerm (n := n)) • (Δ * sPoly n lam.toFun) := hmul
      _ = _ := by rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
  have hsgn_ne : (Perm.sign (Fin.revPerm (n := n)) • Δ) ≠ 0 := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine mul_ne_zero ?_ hΔ_ne
    have := Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := n)))
    rcases this with h | h <;> simp [h]
  exact (mul_left_cancel₀ hsgn_ne hmul').symm

private lemma jacobi_trudi_kostkaInv (n : ℕ) (lam : Part n) :
    sPoly n lam.toFun =
      ∑ mu : Part n, (kostkaInv n mu lam : MvPolynomial (Fin n) ℤ) *
        ∏ i : Fin n, hPoly n (mu.toFun i) := by
    rw [jacobi_trudi n lam, det_apply]
    have hfilt : ∑ σ : Perm (Fin n), Perm.sign σ •
          ∏ i : Fin n, hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) =>
            ∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val),
          (Perm.sign σ : MvPolynomial (Fin n) ℤ) *
          ∏ i : Fin n, hPoly n (lam.toFun i + (σ i).val - i.val) := by
      have hsub := Finset.sum_subset (Finset.filter_subset (fun σ : Perm (Fin n) =>
            ∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val) Finset.univ)
        (f := fun σ : Perm (Fin n) => Perm.sign σ •
            ∏ i : Fin n, hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)))
        (fun σ _ hnot => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
          obtain ⟨i, hi⟩ := hnot
          rw [Units.smul_def, zsmul_eq_mul, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
          simp [hPolyZ, show (lam.toFun i : ℤ) - i.val + (σ i).val < 0 by omega])
      rw [← hsub]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hcond := (Finset.mem_filter.mp hσ).2
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        have := hcond i
        simp only [hPolyZ, if_neg (by omega : ¬ ((lam.toFun i : ℤ) - i.val + (σ i).val < 0))]
        congr 1; omega
    have hsum_eq : ∑ σ : Perm (Fin n), Perm.sign σ •
          ∏ i : Fin n, hPolyZ n ((lam.toFun (σ i) : ℤ) - ((σ i).val : ℤ) + (i.val : ℤ)) =
        ∑ σ : Perm (Fin n), Perm.sign σ •
          ∏ i : Fin n, hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)) :=
      (Fintype.sum_equiv (Equiv.inv (Perm (Fin n))) _ _ fun σ => by
        simp only [Equiv.inv_apply, Perm.sign_inv]
        congr 1
        exact Fintype.prod_equiv σ
          (fun i => hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)))
          (fun i => hPolyZ n ((lam.toFun (σ⁻¹ i) : ℤ) - ((σ⁻¹ i).val : ℤ) + (i.val : ℤ)))
          (fun i => by simp)).symm
    rw [show (∑ σ : Perm (Fin n), Perm.sign σ •
          ∏ i : Fin n, (Matrix.of fun i c : Fin n => hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + (c.val : ℤ))) (σ i) i) =
        ∑ σ : Perm (Fin n), Perm.sign σ •
          ∏ i : Fin n, hPolyZ n ((lam.toFun i : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)) from hsum_eq]
    rw [hfilt]
    -- Group permutations σ by sortDesc (fun i => lam i + σ i - i) = mu!
    have hmk_part : ∀ (σ : Perm (Fin n)), (∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val) →
        Antitone (sortDesc fun i : Fin n => lam.toFun i + (σ i).val - i.val) ∧
        ∑ i : Fin n, sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) i = n := fun σ hcond => by
      refine ⟨sortDesc_antitone _, ?_⟩
      have hmap := sortDesc_perm_map (fun i : Fin n => lam.toFun i + (σ i).val - i.val)
      have hsum_sd : ∑ i : Fin n, sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) i =
          ∑ i : Fin n, (lam.toFun i + (σ i).val - i.val) := by
        exact congrArg Multiset.sum hmap
      rw [hsum_sd]
      have hadd : ∑ i : Fin n, (lam.toFun i + (σ i).val - i.val) + ∑ i : Fin n, i.val =
          ∑ i : Fin n, lam.toFun i + ∑ i : Fin n, (σ i).val := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by have := hcond i; omega
      have hperm : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      rw [hperm, show ∑ i : Fin n, lam.toFun i = n from lam.property.2] at hadd; omega
    have hpart_sum : ∀ (f : Perm (Fin n) → MvPolynomial (Fin n) ℤ),
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) =>
            ∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val), f σ =
        ∑ mu : Part n, ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) =>
            (∀ i : Fin n, i.val ≤ lam.toFun i + (σ i).val) ∧
            sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) = mu.toFun), f σ := by
      intro f
      rw [← Finset.sum_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hc
          have ⟨hanti, hsum⟩ := hmk_part σ hc
          let mu : Part n := ⟨fun i => ⟨sortDesc (fun i => lam.toFun i + (σ i).val - i.val) i, by
            have := Finset.single_le_sum (f := sortDesc (fun i => lam.toFun i + (σ i).val - i.val))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega⟩, hanti, hsum⟩
          exact ⟨mu, hc, rfl⟩
        · rintro ⟨_, hc, _⟩; exact hc
      · intro mu1 _ mu2 _ hne
        exact Finset.disjoint_left.mpr fun σ h1 h2 => by
          have heq1 : sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) = mu1.toFun := (Finset.mem_filter.mp h1).2.2
          have heq2 : sortDesc (fun i : Fin n => lam.toFun i + (σ i).val - i.val) = mu2.toFun := (Finset.mem_filter.mp h2).2.2
          exact hne (Subtype.ext (funext fun i => Fin.ext (congrFun (heq1.symm.trans heq2) i)))
    rw [hpart_sum]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [kostkaInv_eq_perm_sum, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    congr 1
    have hsort := (Finset.mem_filter.mp hσ).2.2
    have hmap := sortDesc_perm_map (fun i : Fin n => lam.toFun i + (σ i).val - i.val)
    rw [hsort] at hmap
    calc ∏ i : Fin n, hPoly n (lam.toFun i + (σ i).val - i.val)
        = (Finset.univ.val.map fun i : Fin n => hPoly n (lam.toFun i + (σ i).val - i.val)).prod := rfl
      _ = ((Finset.univ.val.map fun i : Fin n => lam.toFun i + (σ i).val - i.val).map (hPoly n)).prod := by
          rw [Multiset.map_map]; rfl
      _ = ((Finset.univ.val.map mu.toFun).map (hPoly n)).prod := by rw [← hmap]
      _ = ∏ i : Fin n, hPoly n (mu.toFun i) := by rw [Multiset.map_map]; rfl
private lemma kostka_mul_kostkaInv (n : ℕ) : kostka n * kostkaInv n = 1 := by
  have hJT : ∀ lam : Part n,
      sPoly n lam.toFun =
        ∑ mu : Part n, (kostkaInv n mu lam : MvPolynomial (Fin n) ℤ) *
          ∏ i : Fin n, hPoly n (mu.toFun i) := jacobi_trudi_kostkaInv n
  -- Substitute Young's rule into Jacobi–Trudi and apply linear independence!
  ext nu lam
  have heq : ∑ α : Part n, ((((kostka n * kostkaInv n) α lam - (1 : Matrix (Part n) (Part n) ℤ) α lam : ℤ) : MvPolynomial (Fin n) ℤ)) *
      sPoly n α.toFun = 0 := by
    have hlhs : ∑ α : Part n, ((kostka n * kostkaInv n) α lam : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun =
        sPoly n lam.toFun := by
      refine Eq.trans ?_ (hJT lam).symm
      have hy : ∀ mu : Part n, ∏ i : Fin n, hPoly n (mu.toFun i) =
          ∑ α : Part n, (kostka n α mu : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun := young_rule n
      simp_rw [hy]
      calc _ = ∑ α : Part n, ∑ mu : Part n,
              (kostkaInv n mu lam : MvPolynomial (Fin n) ℤ) *
                ((kostka n α mu : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun) :=
            Finset.sum_congr rfl fun α _ => by
              simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun mu _ => by ring
        _ = ∑ mu : Part n, (kostkaInv n mu lam : MvPolynomial (Fin n) ℤ) *
              ∑ α : Part n, (kostka n α mu : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hrhs : ∑ α : Part n, (((1 : Matrix (Part n) (Part n) ℤ) α lam : ℤ) : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun =
        sPoly n lam.toFun := by
      rw [Finset.sum_eq_single lam]
      · simp
      · intro α _ hne; simp [Matrix.one_apply_ne hne]
      · intro h; exact absurd (Finset.mem_univ lam) h
    have hsub : ∑ α : Part n, ((((kostka n * kostkaInv n) α lam - (1 : Matrix (Part n) (Part n) ℤ) α lam : ℤ) : MvPolynomial (Fin n) ℤ) *
        sPoly n α.toFun) =
        (∑ α : Part n, ((kostka n * kostkaInv n) α lam : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun) -
        (∑ α : Part n, (((1 : Matrix (Part n) (Part n) ℤ) α lam : ℤ) : MvPolynomial (Fin n) ℤ) * sPoly n α.toFun) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ => by push_cast; ring
    rw [hsub, hlhs, hrhs, sub_self]
  have hzero := sPoly_linearIndep (fun α => (kostka n * kostkaInv n) α lam - (1 : Matrix (Part n) (Part n) ℤ) α lam) heq nu
  exact sub_eq_zero.mp hzero

/-! ### Part 4: Sign-Reversing Involutions, Loehr–Mendes Telescoping, and Final Assembly -/

private lemma kostka_pair_involution (n : ℕ) (lam nu : Part n) :
    ∃ φ : KostkaPair n lam nu → KostkaPair n lam nu,
      IsSignRevInv (fun x => (-1 : ℤ) ^ srhtHt x.2.2.val) φ ∧
      (∀ x, φ x = x → (-1 : ℤ) ^ srhtHt x.2.2.val = 1) ∧
      Nat.card {x : KostkaPair n lam nu // φ x = x} = if lam = nu then 1 else 0 := by
  let : DecidableEq (KostkaPair n lam nu) := Classical.decEq _
  let : Fintype (KostkaPair n lam nu) := by unfold KostkaPair; infer_instance
  let sgn : KostkaPair n lam nu → ℤ := fun x => (-1 : ℤ) ^ srhtHt x.2.2.val
  let P := Finset.univ.filter (fun x : KostkaPair n lam nu => sgn x = 1)
  let N := Finset.univ.filter (fun x : KostkaPair n lam nu => sgn x = -1)
  have hsgn_pm : ∀ x : KostkaPair n lam nu, sgn x = 1 ∨ sgn x = -1 := fun x =>
    neg_one_pow_eq_or ℤ (srhtHt x.2.2.val)
  have hsum : ∑ x : KostkaPair n lam nu, sgn x = (kostka n * kostkaInv n) lam nu := by
    rw [Matrix.mul_apply]
    change ∑ x : Σ mu : Part n,
        { S // IsSSYT lam.toFun S ∧ tabWeight S = mu.toFun } ×
        { target // IsSRHT nu.toFun target ∧ srhtContent nu.toFun target = mu.toFun }, sgn x = _
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun mu _ => ?_
    calc ∑ S : { S // IsSSYT lam.toFun S ∧ tabWeight S = mu.toFun },
          ∑ T : { target // IsSRHT nu.toFun target ∧ srhtContent nu.toFun target = mu.toFun },
            (-1 : ℤ) ^ srhtHt T.val
        = (Fintype.card { S // IsSSYT lam.toFun S ∧ tabWeight S = mu.toFun } : ℤ) *
          ∑ T : { target // IsSRHT nu.toFun target ∧ srhtContent nu.toFun target = mu.toFun },
            (-1 : ℤ) ^ srhtHt T.val := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = kostka n lam mu * kostkaInv n mu nu := by
          congr 1
          · unfold kostka; rw [Fintype.card_subtype]
            congr 1; congr 1; ext S; simp
          · unfold kostkaInv
            convert (Finset.sum_subtype
              (Finset.univ.filter fun target : Fin n → Fin n =>
                IsSRHT nu.toFun target ∧ srhtContent nu.toFun target = mu.toFun)
              (p := fun target => IsSRHT nu.toFun target ∧ srhtContent nu.toFun target = mu.toFun)
              (fun _ => by simp)
              (fun target => (-1 : ℤ) ^ srhtHt target)).symm
  have hdiff : (P.card : ℤ) - (N.card : ℤ) = if lam = nu then 1 else 0 := by
    have h1 := congrFun (congrFun (kostka_mul_kostkaInv n) lam) nu
    simp only [Matrix.one_apply] at h1
    rw [← h1, ← hsum]
    have hpart : Finset.univ = P ∪ N := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, P, N, Finset.mem_filter, true_and, true_iff]
      exact hsgn_pm x
    have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_rhs => rw [hpart, Finset.sum_union hdisj]
    have hP : ∑ x ∈ P, sgn x = (P.card : ℤ) := by
      calc _ = ∑ _x ∈ P, (1 : ℤ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = _ := by simp
    have hN : ∑ x ∈ N, sgn x = -(N.card : ℤ) := by
      calc _ = ∑ _x ∈ N, (-1 : ℤ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = _ := by simp
    rw [hP, hN]; ring
  by_cases hln : lam = nu
  · rw [if_pos hln] at hdiff ⊢
    have hcard : P.card = N.card + 1 := by omega
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0⟩ := hPne
    have hcard' : (P.erase p0).card = N.card := by
      rw [Finset.card_erase_of_mem hp0]; omega
    let e : {x // x ∈ P.erase p0} ≃ {x // x ∈ N} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard'])
    let φ : KostkaPair n lam nu → KostkaPair n lam nu := fun x =>
      if h : x ∈ P.erase p0 then (e ⟨x, h⟩).val
      else if h2 : x ∈ N then (e.symm ⟨x, h2⟩).val
      else x
    have hfix_iff : ∀ x, φ x = x ↔ x = p0 := fun x => by
      constructor
      · intro hfx
        by_cases h1 : x ∈ P.erase p0
        · simp only [φ, dif_pos h1] at hfx
          have hinN : x ∈ N := hfx ▸ (e ⟨x, h1⟩).property
          have hs1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2
          have hs2 := (Finset.mem_filter.mp hinN).2
          omega
        · by_cases h2 : x ∈ N
          · simp only [φ, dif_neg h1, dif_pos h2] at hfx
            have hinP : x ∈ P := Finset.mem_of_mem_erase (hfx ▸ (e.symm ⟨x, h2⟩).property)
            have hs1 := (Finset.mem_filter.mp hinP).2
            have hs2 := (Finset.mem_filter.mp h2).2
            omega
          · rcases hsgn_pm x with hpos | hneg
            · have hinP : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
              by_contra hne; exact h1 (Finset.mem_erase.mpr ⟨hne, hinP⟩)
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩ : x ∈ N) h2
      · intro hx; rw [hx]
        have hnot1 : p0 ∉ P.erase p0 := Finset.notMem_erase p0 P
        have hnot2 : p0 ∉ N := fun hn => by
          have ha : sgn p0 = 1 := (Finset.mem_filter.mp hp0).2
          have hb : sgn p0 = -1 := (Finset.mem_filter.mp hn).2; omega
        simp [φ, hnot2]
    refine ⟨φ, ⟨fun x => ?_, fun x hne => ?_⟩, fun x hx => ?_, ?_⟩
    · by_cases h1 : x ∈ P.erase p0
      · have hstep : φ x = (e ⟨x, h1⟩).val := dif_pos h1
        rw [hstep]
        have hyN : (e ⟨x, h1⟩).val ∈ N := (e ⟨x, h1⟩).property
        have hynot : (e ⟨x, h1⟩).val ∉ P.erase p0 := fun h => by
          have ha : sgn (e ⟨x, h1⟩).val = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
          have hb : sgn (e ⟨x, h1⟩).val = -1 := (Finset.mem_filter.mp hyN).2; omega
        change (if h : _ then _ else if h2 : _ then _ else _) = x
        rw [dif_neg hynot, dif_pos hyN]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h1⟩)
      · by_cases h2 : x ∈ N
        · have hstep : φ x = (e.symm ⟨x, h2⟩).val := by dsimp only [φ]; rw [dif_neg h1, dif_pos h2]
          rw [hstep]
          have hyP : (e.symm ⟨x, h2⟩).val ∈ P.erase p0 := (e.symm ⟨x, h2⟩).property
          change (if h : _ then _ else if h2 : _ then _ else _) = x
          rw [dif_pos hyP]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, h2⟩)
        · have hstep : φ x = x := by dsimp only [φ]; rw [dif_neg h1, dif_neg h2]
          rw [hstep, hstep]
    · by_cases h1 : x ∈ P.erase p0
      · have hstep : φ x = (e ⟨x, h1⟩).val := dif_pos h1
        rw [hstep]
        have ha : sgn x = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2
        have hb : sgn (e ⟨x, h1⟩).val = -1 := (Finset.mem_filter.mp (e ⟨x, h1⟩).property).2
        dsimp only [sgn] at ha hb ⊢; rw [hb, ha]
      · by_cases h2 : x ∈ N
        · have hstep : φ x = (e.symm ⟨x, h2⟩).val := by dsimp only [φ]; rw [dif_neg h1, dif_pos h2]
          rw [hstep]
          have ha : sgn x = -1 := (Finset.mem_filter.mp h2).2
          have hb : sgn (e.symm ⟨x, h2⟩).val = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (e.symm ⟨x, h2⟩).property)).2
          dsimp only [sgn] at ha hb ⊢; rw [hb, ha]; norm_num
        · have hstep : φ x = x := by dsimp only [φ]; rw [dif_neg h1, dif_neg h2]
          exact absurd hstep hne
    · rw [(hfix_iff x).mp hx]; exact (Finset.mem_filter.mp hp0).2
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : (Finset.univ.filter fun x => φ x = x) = {p0} := by
        ext x; simp [hfix_iff]
      rw [this]; simp
  · rw [if_neg hln] at hdiff ⊢
    have hcard : P.card = N.card := by omega
    let e : {x // x ∈ P} ≃ {x // x ∈ N} :=
      Fintype.equivOfCardEq (by simp [hcard])
    let φ : KostkaPair n lam nu → KostkaPair n lam nu := fun x =>
      if h : x ∈ P then (e ⟨x, h⟩).val
      else if h2 : x ∈ N then (e.symm ⟨x, h2⟩).val
      else x
    have hnofix : ∀ x, φ x ≠ x := fun x hfx => by
      rcases hsgn_pm x with hpos | hneg
      · have h1 : x ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        simp only [φ, dif_pos h1] at hfx
        have := (Finset.mem_filter.mp (hfx ▸ (e ⟨x, h1⟩).property)).2; omega
      · have h2 : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
        have h1 : x ∉ P := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp only [φ, dif_neg h1, dif_pos h2] at hfx
        have := (Finset.mem_filter.mp (hfx ▸ (e.symm ⟨x, h2⟩).property)).2; omega
    refine ⟨φ, ⟨fun x => ?_, fun x _ => ?_⟩, fun x hx => absurd hx (hnofix x), ?_⟩
    · by_cases h1 : x ∈ P
      · have hstep : φ x = (e ⟨x, h1⟩).val := dif_pos h1
        rw [hstep]
        have hyN : (e ⟨x, h1⟩).val ∈ N := (e ⟨x, h1⟩).property
        have hynot : (e ⟨x, h1⟩).val ∉ P := fun h => by
          have ha : sgn (e ⟨x, h1⟩).val = 1 := (Finset.mem_filter.mp h).2
          have hb : sgn (e ⟨x, h1⟩).val = -1 := (Finset.mem_filter.mp hyN).2; omega
        change (if h : _ then _ else if h2 : _ then _ else _) = x
        rw [dif_neg hynot, dif_pos hyN]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h1⟩)
      · have h2 : x ∈ N := by
          rcases hsgn_pm x with hpos | hneg
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩) h1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hneg⟩
        have hstep : φ x = (e.symm ⟨x, h2⟩).val := by dsimp only [φ]; rw [dif_neg h1, dif_pos h2]
        rw [hstep]
        have hyP : (e.symm ⟨x, h2⟩).val ∈ P := (e.symm ⟨x, h2⟩).property
        change (if h : _ then _ else if h2 : _ then _ else _) = x
        rw [dif_pos hyP]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, h2⟩)
    · by_cases h1 : x ∈ P
      · have hstep : φ x = (e ⟨x, h1⟩).val := dif_pos h1
        rw [hstep]
        have ha : sgn x = 1 := (Finset.mem_filter.mp h1).2
        have hb : sgn (e ⟨x, h1⟩).val = -1 := (Finset.mem_filter.mp (e ⟨x, h1⟩).property).2
        dsimp only [sgn] at ha hb ⊢; rw [hb, ha]
      · have h2 : x ∈ N := by
          rcases hsgn_pm x with hpos | hneg
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩) h1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hneg⟩
        have hstep : φ x = (e.symm ⟨x, h2⟩).val := by dsimp only [φ]; rw [dif_neg h1, dif_pos h2]
        rw [hstep]
        have ha : sgn x = -1 := (Finset.mem_filter.mp h2).2
        have hb : sgn (e.symm ⟨x, h2⟩).val = 1 := (Finset.mem_filter.mp (e.symm ⟨x, h2⟩).property).2
        dsimp only [sgn] at ha hb ⊢; rw [hb, ha]; norm_num
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : (Finset.univ.filter fun x => φ x = x) = ∅ := by
        ext x; simp [hnofix x]
      rw [this]; simp

private lemma loehr_mendes_telescope (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℤ)
    (hB : (1 - B) ^ m = 0) :
    B * A - 1 = ∑ k ∈ Finset.range m, B * (A * B - 1) * (1 - B) ^ k := by
  have hstep : B * (A * B - 1) = (B * A - 1) * B := by noncomm_ring
  symm
  calc ∑ k ∈ Finset.range m, B * (A * B - 1) * (1 - B) ^ k
      = (B * A - 1) * (B * ∑ k ∈ Finset.range m, (1 - B) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hstep, Matrix.mul_assoc]
    _ = (B * A - 1) * (1 - (1 - B) ^ m) := by
        congr 1
        have h1 : (1 - (1 - B)) * ∑ k ∈ Finset.range m, (1 - B) ^ k = 1 - (1 - B) ^ m := by
          have hmg := mul_geom_sum (1 - B) m
          calc (1 - (1 - B)) * ∑ k ∈ Finset.range m, (1 - B) ^ k
              = -(((1 - B) - 1) * ∑ k ∈ Finset.range m, (1 - B) ^ k) := by noncomm_ring
            _ = -((1 - B) ^ m - 1) := by rw [hmg]
            _ = 1 - (1 - B) ^ m := by abel
        simpa [sub_sub_cancel] using h1
    _ = B * A - 1 := by rw [hB, sub_zero, mul_one]

private lemma loehr_mendes_principle (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℤ)
    (hB : (1 - B) ^ m = 0) :
    B * A - 1 = ∑ k ∈ Finset.range m, B * (A * B - 1) * (1 - B) ^ k ∧
    (∀ (W : Fin m → Fin m → Type) [∀ u v, Fintype (W u v)]
       (wt : ∀ u v, W u v → ℤ) (ψ : ∀ u v, W u v → W u v),
      (∀ u v, IsSignRevInv (wt u v) (ψ u v) ∧ ∀ w, ψ u v w ≠ w) →
      (∀ u v, ∑ w : W u v, wt u v w = (A * B - 1) u v) →
      ∀ α β : Fin m,
        let Ω := (_ : Fin m) × (u : Fin m) × (v : Fin m) × W u v
        ∃ (ω : Ω → ℤ) (Φ : Ω → Ω),
          IsSignRevInv ω Φ ∧ (∀ x, Φ x ≠ x) ∧
          ∑ x : Ω, ω x = (B * A - 1) α β ∧
          B * A = 1) := by
  have htel := loehr_mendes_telescope m A B hB
  refine ⟨htel, fun W _ wt ψ hψ hW α β => ?_⟩
  let Ω := (k : Fin m) × (u : Fin m) × (v : Fin m) × W u v
  let ω : Ω → ℤ := fun x =>
    B α x.2.1 * wt x.2.1 x.2.2.1 x.2.2.2 * ((1 - B) ^ x.1.val) x.2.2.1 β
  let Φ : Ω → Ω := fun x => ⟨x.1, x.2.1, x.2.2.1, ψ x.2.1 x.2.2.1 x.2.2.2⟩
  have hΦ_ne : ∀ x : Ω, Φ x ≠ x := fun ⟨k, u, v, w⟩ h => by
    have h1 := eq_of_heq (Sigma.mk.inj h).2
    have h2 := eq_of_heq (Sigma.mk.inj h1).2
    have h3 := eq_of_heq (Sigma.mk.inj h2).2
    exact (hψ u v).2 w h3
  have hΦ_inv : IsSignRevInv ω Φ :=
    ⟨fun ⟨k, u, v, w⟩ => by simp only [Φ, (hψ u v).1.1 w],
     fun ⟨k, u, v, w⟩ _ => by
       simp only [ω, Φ, (hψ u v).1.2 w ((hψ u v).2 w)]; ring⟩
  have hsum : ∑ x : Ω, ω x = (B * A - 1) α β := by
    rw [htel, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
    simp only [Ω, ω, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    calc ∑ u : Fin m, ∑ v : Fin m, ∑ w : W u v,
          B α u * wt u v w * ((1 - B) ^ k.val) v β
        = ∑ u : Fin m, ∑ v : Fin m, B α u * (A * B - 1) u v * ((1 - B) ^ k.val) v β :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hW u v]
      _ = ∑ v : Fin m, (∑ u : Fin m, B α u * (A * B - 1) u v) * ((1 - B) ^ k.val) v β := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ v : Fin m, (B * (A * B - 1)) α v * ((1 - B) ^ k.val) v β :=
          Finset.sum_congr rfl fun v _ => by rw [Matrix.mul_apply]
  have hBA : B * A = 1 := by
    have hAB : A * B = 1 := by
      ext u v; refine sub_eq_zero.mp ?_
      change (A * B - 1) u v = 0
      rw [← hW u v]
      have hneg : ∑ w : W u v, wt u v w = ∑ w : W u v, -(wt u v w) :=
        calc _ = ∑ w : W u v, wt u v (ψ u v w) :=
              (Fintype.sum_equiv (Equiv.ofBijective (ψ u v) (hψ u v).1.1.bijective) _ _ fun _ => rfl).symm
          _ = _ := Finset.sum_congr rfl fun w _ => (hψ u v).1.2 w ((hψ u v).2 w)
      rw [Finset.sum_neg_distrib] at hneg; omega
    have : B * A - 1 = 0 := by rw [htel, hAB, sub_self]; simp
    exact sub_eq_zero.mp this
  exact ⟨ω, Φ, hΦ_inv, hΦ_ne, hsum, hBA⟩

private lemma kostka_final (n : ℕ) :
    kostkaInv n * kostka n = 1 ∧
    (1 - kostka n) ^ Fintype.card (Part n) = 0 ∧
    kostkaInv n = ∑ j ∈ Finset.range (Fintype.card (Part n)), (1 - kostka n) ^ j := by
  have hK_nil : (1 - kostka n) ^ Fintype.card (Part n) = 0 :=
    nilpotent_of_strict_dom (1 - kostka n) fun lam mu h => by
      simp only [Matrix.sub_apply, Matrix.one_apply] at h
      by_cases hlm : lam = mu
      · subst hlm; simp [kostka_diag] at h
      · rw [if_neg hlm, zero_sub, neg_ne_zero] at h
        exact ⟨kostka_dominates h, hlm⟩
  have hKinv_nil : (1 - kostkaInv n) ^ Fintype.card (Part n) = 0 :=
    nilpotent_of_strict_dom (1 - kostkaInv n) fun lam mu h => by
      simp only [Matrix.sub_apply, Matrix.one_apply] at h
      by_cases hlm : lam = mu
      · subst hlm; simp [kostkaInv_diag] at h
      · rw [if_neg hlm, zero_sub, neg_ne_zero] at h
        exact ⟨kostkaInv_dominates h, hlm⟩
  have hKKinv := kostka_mul_kostkaInv n
  -- Reindex along e : Part n ≃ Fin (Fintype.card (Part n)) to apply loehr_mendes_telescope!
  let m := Fintype.card (Part n)
  let e : Part n ≃ Fin m := Fintype.equivFin (Part n)
  let A : Matrix (Fin m) (Fin m) ℤ := (kostka n).submatrix e.symm e.symm
  let B : Matrix (Fin m) (Fin m) ℤ := (kostkaInv n).submatrix e.symm e.symm
  have hBnil : (1 - B) ^ m = 0 := by
    have h1 : (1 - B) ^ m = ((1 - kostkaInv n) ^ m).submatrix e.symm e.symm := by
      have : 1 - B = (1 - kostkaInv n).submatrix e.symm e.symm := by ext i j; simp [B, Matrix.one_apply]
      rw [this]
      exact submatrix_pow_eq (1 - kostkaInv n) e.symm m
    rw [h1, hKinv_nil]; rfl
  have hAB : A * B = 1 := by
    have : A * B = (kostka n * kostkaInv n).submatrix e.symm e.symm := by
      ext i j; simp only [A, B, Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [this, hKKinv]; ext i j; simp [Matrix.one_apply]
  have hBA : B * A = 1 := by
    have htel := loehr_mendes_telescope m A B hBnil
    rw [hAB, sub_self] at htel; simp at htel; exact sub_eq_zero.mp htel
  have hKinvK : kostkaInv n * kostka n = 1 := by
    ext lam mu
    have h := congrFun (congrFun hBA (e lam)) (e mu)
    simp only [A, B, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply] at h
    have hlhs : (∑ k : Part n, kostkaInv n lam k * kostka n k mu) =
        ∑ k : Fin m, kostkaInv n lam (e.symm k) * kostka n (e.symm k) mu :=
      Fintype.sum_equiv e _ _ fun _ => by simp
    rw [Matrix.mul_apply, hlhs, h]
    simp [Matrix.one_apply]
  have hseries : kostkaInv n = ∑ j ∈ Finset.range m, (1 - kostka n) ^ j := by
    have hgeom : (∑ j ∈ Finset.range m, (1 - kostka n) ^ j) * kostka n = 1 := by
      have hg := geom_sum_mul_neg (1 - kostka n) m
      rw [hK_nil, sub_zero] at hg
      have : (1 : Matrix (Part n) (Part n) ℤ) - (1 - kostka n) = kostka n := by abel
      simpa [sub_eq_add_neg, add_comm] using hg
    calc kostkaInv n = 1 * kostkaInv n := (one_mul _).symm
      _ = ((∑ j ∈ Finset.range m, (1 - kostka n) ^ j) * kostka n) * kostkaInv n := by rw [hgeom]
      _ = (∑ j ∈ Finset.range m, (1 - kostka n) ^ j) * (kostka n * kostkaInv n) := Matrix.mul_assoc _ _ _
      _ = ∑ j ∈ Finset.range m, (1 - kostka n) ^ j := by rw [hKKinv, mul_one]
  exact ⟨hKinvK, hK_nil, hseries⟩

end OMA.P_mo_33359_c2

theorem OMA.solution : type_of% @OMA.S_mo_33359_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n lam
    exact ⟨OMA.P_mo_33359_c2.kostka_diag lam, OMA.P_mo_33359_c2.kostkaInv_diag lam⟩
  · intro n lam mu h
    exact h.elim OMA.P_mo_33359_c2.kostka_dominates OMA.P_mo_33359_c2.kostkaInv_dominates
  · intro n lam nu
    exact OMA.P_mo_33359_c2.kostka_pair_involution n lam nu
  · intro n
    exact OMA.P_mo_33359_c2.kostka_mul_kostkaInv n
  · intro m A B hB
    exact OMA.P_mo_33359_c2.loehr_mendes_principle m A B hB
  · intro n
    exact OMA.P_mo_33359_c2.kostka_final n
