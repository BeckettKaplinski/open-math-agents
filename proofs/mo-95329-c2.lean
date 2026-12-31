import OMAStatements.S_mo_95329_c2

/-!
# Proof of the computable Schreier-Sims algorithm (MO 95329)

Proves both conjuncts of the statement theorem:
1. Invariants of `buildTrans` (BFS Schreier transversal): `t k = some 1`,
   `t y = some u -> u k = y ∧ u ∈ ⟨gens⟩`, monotonicity in `gens`, and orbit
   closure `s ∈ gens -> y ∈ dom(t) -> s y ∈ dom(t)`.
2. Backward-induction proof of Schreier's lemma on the sift set
   `H_k = {g | siftAux trans (n - k) g = none}`:
   - `|H_0| = ∏_k |dom(trans k)| = B.order` by disjoint coset decomposition.
   - If `findWitness B = none`, then every `s ∈ gens k` stabilizes `H_k` on the
     left, hence (by finiteness) `H_k = ⟨gens k⟩` as a subgroup, yielding
     `B.order = Nat.card G` and `sift B.trans g = none ↔ g ∈ G`.
3. Termination of `schreierSimsLoop`: each augmentation inserts a residue `h`
   fixing `0..j-1` with `trans j (h j) = none` into levels `0..j`, strictly
   increasing the sum of orbit sizes (bounded above by `n * (n + 1) / 2`).
4. Parent single-generator cyclic order via `Nat.card_zpowers`.

Source: https://mathoverflow.net/questions/95329
Credit: @yhay81
-/

namespace OMA.P_mo_95329_c2

open OMA.S_mo_95329_c2

/-! ### Helper predicates on transversals and generator chains -/

private def domTrans {n : ℕ} (t : Fin n → Option (Equiv.Perm (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun y => (t y).isSome

private def ValidTrans {n : ℕ} (k : Fin n) (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n))) : Prop :=
  t k = some 1 ∧
  (∀ y u, t y = some u → u k = y ∧ u ∈ Subgroup.closure {g | g ∈ gens}) ∧
  (∀ y, (t y).isSome = true → ∀ s ∈ gens, (t (s y)).isSome = true)

private def ValidChain {n : ℕ} (P : List (Equiv.Perm (Fin n)))
    (gens : Fin n → List (Equiv.Perm (Fin n))) : Prop :=
  let G := Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ P}
  (∀ p ∈ P, ∀ k : Fin n, k.1 = 0 → p ∈ gens k) ∧
  (∀ k : Fin n, ∀ s ∈ gens k, s ∈ G ∧ ∀ i : Fin n, i < k → s i = i) ∧
  (∀ k₁ k₂ : Fin n, k₁ ≤ k₂ → ∀ s ∈ gens k₂, s ∈ gens k₁)

private def orbSum {n : ℕ} (trans : Fin n → Fin n → Option (Equiv.Perm (Fin n))) : ℕ :=
  ∑ k : Fin n, (domTrans (trans k)).card

/-! ### BFS transversal invariants -/

private lemma bfsTransStep_preserves_some {n : ℕ} (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n))) (z : Fin n) (u : Equiv.Perm (Fin n))
    (h : t z = some u) : bfsTransStep gens t z = some u := by
  simp [bfsTransStep, h]

private lemma bfsTransStep_sound {n : ℕ} (k : Fin n) (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n)))
    (ht : ∀ y u, t y = some u → u k = y ∧ u ∈ Subgroup.closure {g | g ∈ gens}) :
    ∀ z w, bfsTransStep gens t z = some w → w k = z ∧ w ∈ Subgroup.closure {g | g ∈ gens} := by
  intro z w h
  unfold bfsTransStep at h
  cases htz : t z with
  | some u =>
    rw [htz] at h; cases h; exact ht z w htz
  | none =>
    rw [htz] at h
    have hmem := List.mem_of_head? h
    rw [List.mem_flatMap] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    cases hty : t y with
    | none => simp [hty] at hy
    | some u =>
      rw [hty] at hy
      rw [List.mem_filterMap] at hy
      obtain ⟨s, hs, hcond⟩ := hy
      split_ifs at hcond with hsy
      · cases hcond
        have ⟨huk, huG⟩ := ht y u hty
        refine ⟨?_, Subgroup.mul_mem _ (Subgroup.subset_closure hs) huG⟩
        simp [Equiv.Perm.mul_apply, huk, hsy]

private lemma bfsTransStep_extends {n : ℕ} (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n))) (y z : Fin n) (s : Equiv.Perm (Fin n))
    (hy : (t y).isSome = true) (hs : s ∈ gens) (hsy : s y = z) :
    (bfsTransStep gens t z).isSome = true := by
  unfold bfsTransStep
  cases htz : t z with
  | some _ => rfl
  | none =>
    obtain ⟨u, hty⟩ := Option.isSome_iff_exists.mp hy
    have hmem : s * u ∈ (List.finRange n).flatMap fun y' =>
        match t y' with
        | none => []
        | some u' => gens.filterMap fun s' => if s' y' = z then some (s' * u') else none := by
      rw [List.mem_flatMap]
      refine ⟨y, List.mem_finRange y, ?_⟩
      rw [hty, List.mem_filterMap]
      exact ⟨s, hs, by simp [hsy]⟩
    cases hh : ((List.finRange n).flatMap fun y' =>
        match t y' with
        | none => []
        | some u' => gens.filterMap fun s' => if s' y' = z then some (s' * u') else none).head? with
    | none =>
      have hempty := List.head?_eq_none_iff.mp hh
      simp [hempty] at hmem
    | some val => exact Option.isSome_iff_exists.mpr ⟨val, hh⟩

private lemma bfsTransStep_dom_mono {n : ℕ} (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n))) :
    domTrans t ⊆ domTrans (bfsTransStep gens t) := by
  intro z hz
  have hsome : (t z).isSome = true := (Finset.mem_filter.mp hz).2
  obtain ⟨u, htz⟩ := Option.isSome_iff_exists.mp hsome
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bfsTransStep_preserves_some gens t z u htz]⟩

private lemma buildTrans_valid {n : ℕ} (k : Fin n) (gens : List (Equiv.Perm (Fin n))) :
    ValidTrans k gens (buildTrans k gens) := by
  let t0 : Fin n → Option (Equiv.Perm (Fin n)) := fun y => if y = k then some 1 else none
  let it : ℕ → Fin n → Option (Equiv.Perm (Fin n)) := fun d => (bfsTransStep gens)^[d] t0
  have htk : ∀ d, it d k = some 1 := by
    intro d; induction d with
    | zero => simp [it, t0]
    | succ d ih =>
      rw [show it (d + 1) = bfsTransStep gens (it d) from Function.iterate_succ_apply' _ d t0]
      exact bfsTransStep_preserves_some gens (it d) k 1 ih
  have hsound : ∀ d y u, it d y = some u → u k = y ∧ u ∈ Subgroup.closure {g | g ∈ gens} := by
    intro d; induction d with
    | zero =>
      intro y u h; simp only [it, Function.iterate_zero, id, t0] at h
      split_ifs at h with hy
      · cases h; exact ⟨hy.symm, Subgroup.one_mem _⟩
    | succ d ih =>
      rw [show it (d + 1) = bfsTransStep gens (it d) from Function.iterate_succ_apply' _ d t0]
      exact bfsTransStep_sound k gens (it d) ih
  have hfix : ∃ d ≤ n, domTrans (it d) = domTrans (it (d + 1)) := by
    by_contra hnone; push Not at hnone
    have hcard : ∀ d ≤ n + 1, d ≤ (domTrans (it d)).card := by
      intro d hd; induction d with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        have hstep : it (d + 1) = bfsTransStep gens (it d) :=
          Function.iterate_succ_apply' _ d t0
        have hss : domTrans (it d) ⊂ domTrans (it (d + 1)) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨hstep ▸ bfsTransStep_dom_mono gens (it d), hnone d (by omega)⟩
        have hlt := Finset.card_lt_card hss
        have := ih (by omega); omega
    have h1 := hcard (n + 1) le_rfl
    have h2 : (domTrans (it (n + 1))).card ≤ n := by
      simpa using Finset.card_le_univ (domTrans (it (n + 1)))
    omega
  obtain ⟨d0, hd0, heq⟩ := hfix
  have hdom_mono : ∀ {a b}, a ≤ b → domTrans (it a) ⊆ domTrans (it b) := by
    intro a b hab
    induction hd : b - a generalizing b with
    | zero =>
      intro x hx
      have hba : b = a := by omega
      rw [hba]
      exact hx
    | succ c ih =>
      have hb : b = (b - 1) + 1 := by omega
      have h1 : it b = bfsTransStep gens (it (b - 1)) := by
        rw [hb]; exact Function.iterate_succ_apply' _ (b - 1) t0
      exact (ih (by omega) (by omega)).trans (h1 ▸ bfsTransStep_dom_mono gens (it (b - 1)))
  have hclosed_d0 : ∀ y, (it d0 y).isSome = true → ∀ s ∈ gens, (it d0 (s y)).isSome = true := by
    intro y hy s hs
    have h1 : it (d0 + 1) = bfsTransStep gens (it d0) :=
      Function.iterate_succ_apply' _ d0 t0
    have hmem : s y ∈ domTrans (it (d0 + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ bfsTransStep_extends gens (it d0) y (s y) s hy hs rfl⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hstab : ∀ y, (it n y).isSome = true → ∀ s ∈ gens, (it n (s y)).isSome = true := by
    intro y hy s hs
    have hy_mem : y ∈ domTrans (it n) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    have hclosure : ∀ t, domTrans (it (d0 + t)) = domTrans (it d0) := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        apply Finset.Subset.antisymm
        · intro z hz
          have hz_some : (it (d0 + (t + 1)) z).isSome = true := (Finset.mem_filter.mp hz).2
          have hstep : it (d0 + (t + 1)) = bfsTransStep gens (it (d0 + t)) :=
            Function.iterate_succ_apply' _ (d0 + t) t0
          rw [hstep] at hz_some
          unfold bfsTransStep at hz_some
          cases hprev : it (d0 + t) z with
          | some _ =>
            have hmem0 : z ∈ domTrans (it (d0 + t)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hprev]⟩
            rwa [ih] at hmem0
          | none =>
            rw [hprev] at hz_some
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hz_some
            have hmem := List.mem_of_head? hw
            rw [List.mem_flatMap] at hmem
            obtain ⟨x, _, hx⟩ := hmem
            cases htx : it (d0 + t) x with
            | none => simp [htx] at hx
            | some _ =>
              rw [htx, List.mem_filterMap] at hx
              obtain ⟨s', hs', hcond⟩ := hx
              split_ifs at hcond with hs'x
              · have hx_mem : x ∈ domTrans (it (d0 + t)) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [htx]⟩
                rw [ih] at hx_mem
                have hx_d0 : (it d0 x).isSome = true := (Finset.mem_filter.mp hx_mem).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'x ▸ hclosed_d0 x hx_d0 s' hs'⟩
        · exact hdom_mono (Nat.le_succ _) |> fun h => by rw [← ih]; exact h
    have hdom_eq : domTrans (it n) = domTrans (it d0) :=
      (congrArg (fun d => domTrans (it d)) (Nat.add_sub_of_le hd0).symm).trans (hclosure (n - d0))
    have hy_d0 : (it d0 y).isSome = true := by
      have : y ∈ domTrans (it d0) := hdom_eq ▸ hy_mem
      exact (Finset.mem_filter.mp this).2
    have hsy_d0 : s y ∈ domTrans (it d0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed_d0 y hy_d0 s hs⟩
    have hsy_n : s y ∈ domTrans (it n) := hdom_eq.symm ▸ hsy_d0
    exact (Finset.mem_filter.mp hsy_n).2
  exact ⟨htk n, hsound n, hstab⟩

private lemma domTrans_closed_subgroup {n : ℕ} (k : Fin n) (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n))) (ht : ValidTrans k gens t)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ Subgroup.closure {s | s ∈ gens}) :
    ∀ y ∈ domTrans t, g y ∈ domTrans t := by
  have hmem_s : ∀ s ∈ gens, ∀ y ∈ domTrans t, s y ∈ domTrans t := fun s hs y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2 y (Finset.mem_filter.mp hy).2 s hs⟩
  have hinv_s : ∀ s ∈ gens, ∀ y ∈ domTrans t, s⁻¹ y ∈ domTrans t := fun s hs y hy => by
    have himg : (domTrans t).image s = domTrans t := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact hmem_s s hs x hx
      · rw [Finset.card_image_of_injective _ s.injective]
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
    have : s⁻¹ y = x := by rw [← hxy]; exact Equiv.symm_apply_apply s x
    rwa [this]
  revert g
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hmem_s s hs
  | one => intro y hy; exact hy
  | mul a b _ _ iha ihb => intro y hy; exact iha (b y) (ihb y hy)
  | inv a _ iha =>
    intro y hy
    have himg : (domTrans t).image a = domTrans t := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact iha x hx
      · rw [Finset.card_image_of_injective _ a.injective]
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
    have : a⁻¹ y = x := by rw [← hxy]; exact Equiv.symm_apply_apply a x
    rwa [this]

private lemma domTrans_mono_of_valid {n : ℕ} (k : Fin n)
    (gens₁ gens₂ : List (Equiv.Perm (Fin n)))
    (t₁ t₂ : Fin n → Option (Equiv.Perm (Fin n)))
    (ht₁ : ValidTrans k gens₁ t₁) (ht₂ : ValidTrans k gens₂ t₂)
    (hsub : ∀ s ∈ gens₁, s ∈ gens₂) :
    domTrans t₁ ⊆ domTrans t₂ := by
  intro y hy
  obtain ⟨u, hty⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hy).2
  have ⟨huk, huG₁⟩ := ht₁.2.1 y u hty
  have huG₂ : u ∈ Subgroup.closure {s | s ∈ gens₂} :=
    Subgroup.closure_mono (fun s hs => hsub s hs) huG₁
  have hk_mem : k ∈ domTrans t₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht₂.1]⟩
  have := domTrans_closed_subgroup k gens₂ t₂ ht₂ huG₂ k hk_mem
  rwa [huk] at this

private lemma closure_fixes {n : ℕ} (S : Set (Equiv.Perm (Fin n))) (k : Fin n)
    (hfix : ∀ s ∈ S, ∀ i : Fin n, i < k → s i = i)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ Subgroup.closure S) :
    ∀ i : Fin n, i < k → u i = i := by
  induction hu using Subgroup.closure_induction with
  | mem s hs => exact hfix s hs
  | one => intro _ _; rfl
  | mul a b _ _ iha ihb => intro i hi; simp [Equiv.Perm.mul_apply, ihb i hi, iha i hi]
  | inv a _ iha =>
    intro i hi
    calc a⁻¹ i = a⁻¹ (a i) := by rw [iha i hi]
      _ = i := Equiv.symm_apply_apply a i

private lemma domTrans_card_le {n : ℕ} (k : Fin n) (gens : List (Equiv.Perm (Fin n)))
    (t : Fin n → Option (Equiv.Perm (Fin n))) (ht : ValidTrans k gens t)
    (hfix : ∀ s ∈ gens, ∀ i : Fin n, i < k → s i = i) :
    (domTrans t).card ≤ n - k.1 := by
  have hsub : domTrans t ⊆ Finset.univ.filter fun y : Fin n => k.1 ≤ y.1 := by
    intro y hy
    obtain ⟨u, hty⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hy).2
    have ⟨huk, huG⟩ := ht.2.1 y u hty
    have hufix : ∀ i : Fin n, i < k → u i = i := closure_fixes _ k hfix huG
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt; push Not at hlt
    have heq := hufix y hlt
    have hky : u k = u y := by rw [huk, heq]
    have := u.injective hky
    exact absurd (congrArg Fin.val this) (by omega)
  calc (domTrans t).card ≤ (Finset.univ.filter fun y : Fin n => k.1 ≤ y.1).card :=
        Finset.card_le_card hsub
    _ = n - k.1 := by
        have hbij : (Finset.univ.filter fun y : Fin n => k.1 ≤ y.1).card =
            (Finset.Ico k.1 n).card := by
          refine Finset.card_bij (fun y _ => y.1)
            (fun y hy => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hy).2, y.2⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]

private lemma orbSum_le {n : ℕ} (P : List (Equiv.Perm (Fin n)))
    (gens : Fin n → List (Equiv.Perm (Fin n))) (hc : ValidChain P gens) :
    orbSum (buildAllTrans gens) ≤ n * (n + 1) / 2 := by
  have h1 : orbSum (buildAllTrans gens) ≤ ∑ k : Fin n, (n - k.1) :=
    Finset.sum_le_sum fun k _ =>
      domTrans_card_le k (gens k) (buildTrans k (gens k)) (buildTrans_valid k (gens k))
        (fun s hs => (hc.2.1 k s hs).2)
  have hsum_eq : ∑ k : Fin n, (n - k.1) = ∑ i ∈ Finset.range n, (i + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => n - x) n]
    have hrev := Finset.sum_range_reflect (fun x => x + 1) n
    rw [← hrev]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi; omega
  have htri : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i + 1)) * 2 = m * (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have htri_n := htri n
  omega

/-! ### Sifting invariants -/

private lemma siftAux_spec {n : ℕ} (gens : Fin n → List (Equiv.Perm (Fin n)))
    (trans : Fin n → Fin n → Option (Equiv.Perm (Fin n)))
    (ht : ∀ k : Fin n, ValidTrans k (gens k) (trans k))
    (hfix : ∀ k : Fin n, ∀ s ∈ gens k, ∀ i : Fin n, i < k → s i = i) :
    ∀ (fuel : ℕ) (h : Equiv.Perm (Fin n)),
      fuel ≤ n →
      (∀ i : Fin n, i.1 < n - fuel → h i = i) →
      match siftAux trans fuel h with
      | none => ∀ i : Fin n, i.1 < n → h ∈ Subgroup.closure {s | ∃ k, n - fuel ≤ k.1 ∧ s ∈ gens k}
      | some (j, r) =>
        n - fuel ≤ j.1 ∧
        trans j (r j) = none ∧
        (∀ i : Fin n, i < j → r i = i) ∧
        (∃ c ∈ Subgroup.closure {s | ∃ k, n - fuel ≤ k.1 ∧ s ∈ gens k}, r = c * h)
  | 0, h, _, hinv => by
    have h1 : h = 1 := Equiv.ext fun i => hinv i (by omega)
    subst h1; intro _ _; exact Subgroup.one_mem _
  | fuel + 1, h, hle, hinv => by
    have hk : n - (fuel + 1) < n := by omega
    let kf : Fin n := ⟨n - (fuel + 1), hk⟩
    unfold siftAux
    rw [dif_pos hk]
    cases htr : trans kf (h kf) with
    | none =>
      dsimp only
      rw [show (⟨n - (fuel + 1), hk⟩ : Fin n) = kf from rfl, htr]
      exact ⟨le_rfl, htr, fun i hi => hinv i hi, 1, Subgroup.one_mem _, (one_mul h).symm⟩
    | some u =>
      dsimp only
      rw [show (⟨n - (fuel + 1), hk⟩ : Fin n) = kf from rfl, htr]
      have ⟨huk, huG⟩ := (ht kf).2.1 (h kf) u htr
      have hufix : ∀ i : Fin n, i < kf → u i = i := closure_fixes _ kf (hfix kf) huG
      have hinv' : ∀ i : Fin n, i.1 < n - fuel → (u⁻¹ * h) i = i := by
        intro i hi
        by_cases heq : i.1 = n - (fuel + 1)
        · have hik : i = kf := Fin.ext heq
          subst hik
          change u⁻¹ (h kf) = kf
          rw [← huk]; exact Equiv.symm_apply_apply u kf
        · have hlt : i < kf := by show i.1 < n - (fuel + 1); omega
          have hhi : h i = i := hinv i (by omega)
          have hui : u i = i := hufix i hlt
          change u⁻¹ (h i) = i
          rw [hhi]; conv_lhs => rw [← hui]
          exact Equiv.symm_apply_apply u i
      have hrec := siftAux_spec gens trans ht hfix fuel (u⁻¹ * h) (by omega) hinv'
      have hsub : Subgroup.closure {s | ∃ k : Fin n, n - fuel ≤ k.1 ∧ s ∈ gens k} ≤
          Subgroup.closure {s | ∃ k : Fin n, n - (fuel + 1) ≤ k.1 ∧ s ∈ gens k} :=
        Subgroup.closure_mono fun s ⟨k, hk1, hs⟩ => ⟨k, by omega, hs⟩
      have huG' : u ∈ Subgroup.closure {s | ∃ k : Fin n, n - (fuel + 1) ≤ k.1 ∧ s ∈ gens k} :=
        Subgroup.closure_mono (fun s hs => by exact ⟨kf, le_rfl, hs⟩) huG
      cases hs : siftAux trans fuel (u⁻¹ * h) with
      | none =>
        dsimp only at hrec ⊢
        rw [hs] at hrec ⊢
        dsimp only at hrec ⊢
        intro i hi
        by_cases hn0 : 0 < n
        · have hmem' : u⁻¹ * h ∈ Subgroup.closure {s | ∃ k : Fin n, n - (fuel + 1) ≤ k.1 ∧ s ∈ gens k} :=
            hsub (hrec ⟨0, hn0⟩ hn0)
          have : h = u * (u⁻¹ * h) := by group
          rw [this]; exact Subgroup.mul_mem _ huG' hmem'
        · omega
      | some p =>
        dsimp only at hrec ⊢
        rw [hs] at hrec ⊢
        obtain ⟨hj, htr_r, hrfix, c, hc, hr_eq⟩ := hrec
        dsimp only
        refine ⟨by omega, htr_r, hrfix, c * u⁻¹,
          Subgroup.mul_mem _ (hsub hc) (Subgroup.inv_mem _ huG'), ?_⟩
        rw [hr_eq]; group

/-! ### Exactness of `sift` and `order` when `findWitness B = none` -/

private lemma siftAux_level_eq_none_iff {n : ℕ}
    (trans : Fin n → Fin n → Option (Equiv.Perm (Fin n))) :
    ∀ (fuel : ℕ) (h : Equiv.Perm (Fin n)) (hle : fuel ≤ n),
      match fuel with
      | 0 => siftAux trans 0 h = none
      | fuel' + 1 =>
        let kf : Fin n := ⟨n - (fuel' + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos fuel') hle⟩
        siftAux trans (fuel' + 1) h = none ↔
          ∃ u, trans kf (h kf) = some u ∧ siftAux trans fuel' (u⁻¹ * h) = none
  | 0, _, _ => rfl
  | fuel' + 1, h, hle => by
    have hk : n - (fuel' + 1) < n := Nat.sub_lt_of_pos_le (Nat.succ_pos fuel') hle
    dsimp only
    conv_lhs => unfold siftAux
    rw [dif_pos hk]
    dsimp only
    cases htr : trans ⟨n - (fuel' + 1), hk⟩ (h ⟨n - (fuel' + 1), hk⟩) with
    | none => simp
    | some u => simp

private lemma sift_mem_iff_and_order {n : ℕ} (P : List (Equiv.Perm (Fin n)))
    (gens : Fin n → List (Equiv.Perm (Fin n))) (hc : ValidChain P gens)
    (hw : findWitness (mkBSGS gens) = none) :
    let B := mkBSGS gens
    let G := Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ P}
    B.order = Nat.card G ∧
    (∀ g : Equiv.Perm (Fin n), sift B.trans g = none ↔ g ∈ G) := by
  set B := mkBSGS gens
  set G := Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ P}
  have ht : ∀ k : Fin n, ValidTrans k (gens k) (B.trans k) :=
    fun k => buildTrans_valid k (gens k)
  have hfix : ∀ k : Fin n, ∀ s ∈ gens k, ∀ i : Fin n, i < k → s i = i :=
    fun k s hs => (hc.2.1 k s hs).2
  have hfix_trans : ∀ (k : Fin n) y u, B.trans k y = some u → ∀ i : Fin n, i < k → u i = i :=
    fun k y u htu => closure_fixes _ k (hfix k) ((ht k).2.1 y u htu).2
  -- Helper: if g fixes 0..k-1 and sifts to none at level k, then same at level 0
  have hsift_skip : ∀ (fuel : ℕ) (h : Equiv.Perm (Fin n)),
      fuel ≤ n → (∀ i : Fin n, i.1 < n - fuel → h i = i) →
      (siftAux B.trans fuel h = none ↔ sift B.trans h = none) := by
    have hstep : ∀ d : ℕ, d ≤ n → ∀ h : Equiv.Perm (Fin n),
        (∀ i : Fin n, i.1 < d → h i = i) →
        (siftAux B.trans (n - d) h = none ↔ sift B.trans h = none) := by
      intro d
      induction d with
      | zero => intro _ h _; simp [sift]
      | succ d ih =>
        intro hle h hfh
        have hlt : d < n := by omega
        have heq_s : siftAux B.trans (n - d) h = siftAux B.trans (n - (d + 1)) h := by
          have hsub : n - d = (n - (d + 1)) + 1 := by omega
          conv_lhs => rw [hsub]; unfold siftAux
          have hk : n - ((n - (d + 1)) + 1) = d := by omega
          rw [dif_pos (by omega)]
          have hkf : (⟨n - ((n - (d + 1)) + 1), by omega⟩ : Fin n) = ⟨d, hlt⟩ := Fin.ext hk
          dsimp only
          rw [hkf, hfh ⟨d, hlt⟩ (Nat.lt_succ_self d), (ht ⟨d, hlt⟩).1]
          dsimp only
          rw [inv_one, one_mul]
        rw [← heq_s, ih (by omega) h (fun i hi => hfh i (by omega))]
    intro fuel h hle hfh
    have h1 := hstep (n - fuel) (by omega) h hfh
    have : n - (n - fuel) = fuel := by omega
    rwa [this] at h1
  -- All Schreier generators sift to none
  have hschreier : ∀ (k : Fin n) (s : Equiv.Perm (Fin n)) (y : Fin n) (u v : Equiv.Perm (Fin n)),
      s ∈ gens k → B.trans k y = some u → B.trans k (s y) = some v →
      sift B.trans (v⁻¹ * s * u) = none := by
    intro k s y u v hs htu htv
    have hmem : (k, v⁻¹ * s * u) ∈ allSchreierGens B := by
      unfold allSchreierGens
      rw [List.mem_flatMap]
      refine ⟨k, List.mem_finRange k, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨y, List.mem_finRange y, ?_⟩
      simp [htu, htv]
    have hnone := List.findSome?_eq_none_iff.mp hw (k, v⁻¹ * s * u) hmem
    exact hnone
  -- Backward induction on fuel: H_fuel = {g | (∀ i < n - fuel, g i = i) ∧ siftAux fuel g = none}
  -- equals Subgroup.closure (gens ⟨n - fuel⟩) (or ⊥ at fuel = 0), and has exact product card
  let H (fuel : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun g => (∀ i : Fin n, i.1 < n - fuel → g i = i) ∧ siftAux B.trans fuel g = none
  have hback : ∀ fuel : ℕ, fuel ≤ n →
      (H fuel).card = (∏ k ∈ Finset.univ.filter fun k : Fin n => n - fuel ≤ k.1, (domTrans (B.trans k)).card) ∧
      (∀ (g : Equiv.Perm (Fin n)), g ∈ H fuel ↔
        g ∈ Subgroup.closure {s | ∃ k : Fin n, n - fuel ≤ k.1 ∧ s ∈ gens k}) := by
    intro fuel
    induction fuel with
    | zero =>
      intro _
      have hempty_f : (Finset.univ.filter fun k : Fin n => n - 0 ≤ k.1) = ∅ := by
        ext k; simp
      have hH0 : H 0 = {1} := by
        ext g; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          siftAux, and_true, Nat.sub_zero]
        exact ⟨fun hg => Equiv.ext fun i => hg i i.2, fun hg => by subst hg; intro _ _; rfl⟩
      refine ⟨by rw [hempty_f, hH0]; simp, fun g => ?_⟩
      have hset0 : {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - 0 ≤ k.1 ∧ s ∈ gens k} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Nat.sub_zero, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩; exact absurd hk (not_le_of_gt k.2)
      rw [hH0, hset0, Subgroup.closure_empty]; simp
    | succ fuel ih =>
      intro hle
      have ⟨ih_card, ih_mem⟩ := ih (by omega)
      have hk : n - (fuel + 1) < n := by omega
      let kf : Fin n := ⟨n - (fuel + 1), hk⟩
      -- Characterization of H (fuel + 1): g = u * h with y ∈ domTrans(trans kf), B.trans kf y = some u, h ∈ H fuel
      have hdecomp : ∀ g : Equiv.Perm (Fin n), g ∈ H (fuel + 1) ↔
          ∃ y ∈ domTrans (B.trans kf), ∃ u, B.trans kf y = some u ∧ u⁻¹ * g ∈ H fuel := by
        intro g
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hgfix, hsift⟩
          have h1 := (siftAux_level_eq_none_iff B.trans (fuel + 1) g hle).mp hsift
          obtain ⟨u, htu, hrec_s⟩ := h1
          have hufix := hfix_trans kf (g kf) u htu
          have huk := ((ht kf).2.1 (g kf) u htu).1
          refine ⟨g kf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [htu]; rfl⟩, u, htu,
            fun i hi => ?_, hrec_s⟩
          by_cases heq : i.1 = n - (fuel + 1)
          · have hik : i = kf := Fin.ext heq; subst hik
            change u⁻¹ (g kf) = kf; rw [← huk]; exact Equiv.symm_apply_apply u kf
          · have hlt : i < kf := by show i.1 < n - (fuel + 1); omega
            change u⁻¹ (g i) = i; rw [hgfix i (by omega)]
            conv_lhs => rw [← hufix i hlt]
            exact Equiv.symm_apply_apply u i
        · rintro ⟨y, _, u, htu, hmem_f⟩
          have hufix := hfix_trans kf y u htu
          have huk := ((ht kf).2.1 y u htu).1
          have hmem_f' : (∀ i : Fin n, i.1 < n - fuel → (u⁻¹ * g) i = i) ∧
              siftAux B.trans fuel (u⁻¹ * g) = none := by
            simpa only [H, Finset.mem_filter, Finset.mem_univ, true_and] using hmem_f
          have hgy : g kf = y := by
            have h1 : (u⁻¹ * g) kf = kf := hmem_f'.1 kf (by show kf.1 < n - fuel; dsimp only [kf]; omega)
            have h2 := congrArg u h1
            have h3 : u (u⁻¹ (g kf)) = g kf := Equiv.apply_symm_apply u (g kf)
            change u (u⁻¹ (g kf)) = u kf at h2
            rw [h3, huk] at h2
            exact h2
          refine ⟨fun i hi => ?_, ?_⟩
          · have hlt : i < kf := by show i.1 < n - (fuel + 1); omega
            have h1 : (u⁻¹ * g) i = i := hmem_f'.1 i (by omega)
            have h2 := congrArg u h1
            have h3 : u (u⁻¹ (g i)) = g i := Equiv.apply_symm_apply u (g i)
            change u (u⁻¹ (g i)) = u i at h2
            rw [h3, hufix i hlt] at h2
            exact h2
          · have hiff := siftAux_level_eq_none_iff B.trans (fuel + 1) g hle
            dsimp only at hiff
            exact hiff.mpr ⟨u, by rwa [hgy], hmem_f'.2⟩
      -- Cardinality: disjoint union over y ∈ domTrans (B.trans kf) of size (H fuel).card
      have hcard_eq : (H (fuel + 1)).card = (domTrans (B.trans kf)).card * (H fuel).card := by
        let f : (y : Fin n) → (h : Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) :=
          fun y h => match B.trans kf y with | some u => u * h | none => 1
        have hbij : H (fuel + 1) = (domTrans (B.trans kf) ×ˢ H fuel).image fun p => f p.1 p.2 := by
          ext g; rw [hdecomp g, Finset.mem_image]
          constructor
          · rintro ⟨y, hy, u, htu, hmem⟩
            exact ⟨(y, u⁻¹ * g), Finset.mem_product.mpr ⟨hy, hmem⟩, by simp [f, htu]⟩
          · rintro ⟨⟨y, h⟩, hp, rfl⟩
            have ⟨hy, hh⟩ := Finset.mem_product.mp hp
            obtain ⟨u, htu⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hy).2
            exact ⟨y, hy, u, htu, by simpa [f, htu] using hh⟩
        have hinj : Set.InjOn (fun p : Fin n × Equiv.Perm (Fin n) => f p.1 p.2)
            ((domTrans (B.trans kf) ×ˢ H fuel : Finset _) : Set (Fin n × Equiv.Perm (Fin n))) := by
          rintro ⟨y₁, h₁⟩ hp₁ ⟨y₂, h₂⟩ hp₂ heq
          have ⟨hy₁, hh₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          have ⟨hy₂, hh₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          obtain ⟨u₁, htu₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hy₁).2
          obtain ⟨u₂, htu₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hy₂).2
          simp only [f, htu₁, htu₂] at heq
          have hh₁k : h₁ kf = kf := (Finset.mem_filter.mp hh₁).2.1 kf (by dsimp only [kf]; omega)
          have hh₂k : h₂ kf = kf := (Finset.mem_filter.mp hh₂).2.1 kf (by dsimp only [kf]; omega)
          have hy_eq : y₁ = y₂ := by
            have := congrArg (fun p : Equiv.Perm (Fin n) => p kf) heq
            simp only [Equiv.Perm.mul_apply, hh₁k, hh₂k, ((ht kf).2.1 y₁ u₁ htu₁).1,
              ((ht kf).2.1 y₂ u₂ htu₂).1] at this
            exact this
          subst hy_eq
          rw [htu₁] at htu₂; cases htu₂
          have : h₁ = h₂ := mul_left_cancel heq
          subst this; rfl
        rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product]
      have hprod_eq : (∏ k ∈ Finset.univ.filter fun k : Fin n => n - (fuel + 1) ≤ k.1,
            (domTrans (B.trans k)).card) =
          (domTrans (B.trans kf)).card *
            ∏ k ∈ Finset.univ.filter fun k : Fin n => n - fuel ≤ k.1,
              (domTrans (B.trans k)).card := by
        have hins : (Finset.univ.filter fun k : Fin n => n - (fuel + 1) ≤ k.1) =
            insert kf (Finset.univ.filter fun k : Fin n => n - fuel ≤ k.1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kf]
          omega
        have hnot : kf ∉ Finset.univ.filter fun k : Fin n => n - fuel ≤ k.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, kf]; omega
        rw [hins, Finset.prod_insert hnot]
      -- Subgroup equality: H (fuel + 1) = Subgroup.closure {s | ∃ k ≥ n - (fuel + 1), s ∈ gens k}
      set Kset := {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - (fuel + 1) ≤ k.1 ∧ s ∈ gens k}
      set Ksub := Subgroup.closure Kset
      have hH_sub_K : ∀ g ∈ H (fuel + 1), g ∈ Ksub := by
        intro g hg
        obtain ⟨y, _, u, htu, hmem⟩ := (hdecomp g).mp hg
        have huK : u ∈ Ksub := by
          have hsub : {s | s ∈ gens kf} ⊆ Kset := fun s hs => ⟨kf, le_rfl, hs⟩
          exact Subgroup.closure_mono hsub ((ht kf).2.1 y u htu).2
        have hhK : u⁻¹ * g ∈ Ksub := by
          have hsub : {s | ∃ k : Fin n, n - fuel ≤ k.1 ∧ s ∈ gens k} ⊆ Kset :=
            fun s ⟨k, hk1, hs⟩ => ⟨k, by omega, hs⟩
          exact Subgroup.closure_mono hsub ((ih_mem _).mp hmem)
        have : g = u * (u⁻¹ * g) := by group
        rw [this]; exact Subgroup.mul_mem _ huK hhK
      have hmul_closed : ∀ s ∈ Kset, ∀ g ∈ H (fuel + 1), s * g ∈ H (fuel + 1) := by
        rintro s ⟨k', hk', hs'⟩ g hg
        have hs_kf : s ∈ gens kf := hc.2.2 kf k' (by show kf.1 ≤ k'.1; dsimp only [kf]; omega) s hs'
        obtain ⟨y, hy, u, htu, hmem⟩ := (hdecomp g).mp hg
        have hsy_dom : (B.trans kf (s y)).isSome = true :=
          (ht kf).2.2 y (Finset.mem_filter.mp hy).2 s hs_kf
        obtain ⟨v, htv⟩ := Option.isSome_iff_exists.mp hsy_dom
        have hsch_sift : sift B.trans (v⁻¹ * s * u) = none := hschreier kf s y u v hs_kf htu htv
        have hsch_fix : ∀ i : Fin n, i.1 < n - fuel → (v⁻¹ * s * u) i = i := by
          intro i hi
          by_cases heq : i.1 = n - (fuel + 1)
          · have hik : i = kf := Fin.ext heq; subst hik
            change v⁻¹ (s (u kf)) = kf
            rw [((ht kf).2.1 y u htu).1, ← ((ht kf).2.1 (s y) v htv).1]
            exact Equiv.symm_apply_apply v kf
          · have hlt : i < kf := by show i.1 < n - (fuel + 1); omega
            have hui := hfix_trans kf y u htu i hlt
            have hsi := hfix kf s hs_kf i hlt
            have hvi := hfix_trans kf (s y) v htv i hlt
            change v⁻¹ (s (u i)) = i
            rw [hui, hsi]; conv_lhs => rw [← hvi]
            exact Equiv.symm_apply_apply v i
        have hsch_aux : siftAux B.trans fuel (v⁻¹ * s * u) = none :=
          (hsift_skip fuel (v⁻¹ * s * u) (by omega) hsch_fix).mpr hsch_sift
        have hsch_mem : v⁻¹ * s * u ∈ H fuel :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsch_fix, hsch_aux⟩
        have hprod_mem : v⁻¹ * (s * g) ∈ H fuel := by
          have heq : v⁻¹ * (s * g) = (v⁻¹ * s * u) * (u⁻¹ * g) := by group
          rw [heq, ih_mem]
          exact Subgroup.mul_mem _ ((ih_mem _).mp hsch_mem) ((ih_mem _).mp hmem)
        exact (hdecomp (s * g)).mpr ⟨s y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsy_dom⟩, v, htv, hprod_mem⟩
      have h1_mem : (1 : Equiv.Perm (Fin n)) ∈ H (fuel + 1) :=
        (hdecomp 1).mpr ⟨kf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(ht kf).1]⟩,
          1, (ht kf).1, by
            rw [inv_one, mul_one, ih_mem]; exact Subgroup.one_mem _⟩
      have hK_sub_H : ∀ g ∈ Ksub, g ∈ H (fuel + 1) := by
        have hstep : ∀ g ∈ Ksub, ∀ x ∈ H (fuel + 1), g * x ∈ H (fuel + 1) := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem s hs => exact hmul_closed s hs
          | one => intro x hx; simpa using hx
          | mul a b _ _ iha ihb => intro x hx; rw [mul_assoc]; exact iha _ (ihb _ hx)
          | inv a _ iha =>
            intro x hx
            have himg : (H (fuel + 1)).image (fun z => a * z) = H (fuel + 1) := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; exact iha w hw
              · rw [Finset.card_image_of_injective _ (mul_right_injective a)]
            obtain ⟨w, hw, hwa⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
            have : a⁻¹ * x = w := by rw [← hwa, inv_mul_cancel_left]
            rwa [this]
        intro g hg; simpa using hstep g hg 1 h1_mem
      refine ⟨by rw [hcard_eq, ih_card, hprod_eq], fun g => ⟨hH_sub_K g, hK_sub_H g⟩⟩
  have ⟨hcard_n, hmem_n⟩ := hback n le_rfl
  have hG_eq : Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k} = G := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro s ⟨k, _, hs⟩; exact (hc.2.1 k s hs).1
    · rw [Subgroup.closure_le]
      intro p hp
      by_cases hn : 0 < n
      · exact Subgroup.subset_closure
          (show p ∈ {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k} from
            ⟨⟨0, hn⟩, by simp, hc.1 p hp ⟨0, hn⟩ rfl⟩)
      · have hp1 : p = 1 := Equiv.ext fun i => absurd i.2 (by omega)
        subst hp1; exact Subgroup.one_mem _
  have horder : B.order = Nat.card G := by
    unfold BSGS.order
    have hfilt : (Finset.univ.filter fun k : Fin n => n - n ≤ k.1) = Finset.univ := by
      ext k; simp
    rw [hfilt] at hcard_n
    have hcard_eq : (∏ k : Fin n, ((Finset.univ : Finset (Fin n)).filter fun y => (B.trans k y).isSome).card) =
        (H n).card := hcard_n.symm
    rw [hcard_eq, ← hG_eq]
    have hset : (H n : Set (Equiv.Perm (Fin n))) =
        (Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k} :
          Set (Equiv.Perm (Fin n))) := by
      ext g; exact hmem_n g
    calc (H n).card = (H n : Set (Equiv.Perm (Fin n))).ncard := (Set.ncard_coe_finset (H n)).symm
      _ = (Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k} :
            Set (Equiv.Perm (Fin n))).ncard := by rw [hset]
      _ = Nat.card (Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k}) := rfl
  have hsift : ∀ g : Equiv.Perm (Fin n), sift B.trans g = none ↔ g ∈ G := fun g => by
    have : g ∈ H n ↔ sift B.trans g = none := by
      simp [H, sift]
    rw [← this, hmem_n g, hG_eq]
  exact ⟨horder, hsift⟩

/-! ### Termination & invariant preservation of `schreierSimsLoop` -/

private lemma addGenUpTo_valid {n : ℕ} (P : List (Equiv.Perm (Fin n)))
    (gens : Fin n → List (Equiv.Perm (Fin n))) (hc : ValidChain P gens)
    (j : Fin n) (h : Equiv.Perm (Fin n))
    (hhG : h ∈ Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ P})
    (hhfix : ∀ i : Fin n, i < j → h i = i) :
    ValidChain P (addGenUpTo gens j h) := by
  refine ⟨fun p hp k hk => ?_, fun k s hs => ?_, fun k₁ k₂ hk12 s hs => ?_⟩
  · dsimp only [addGenUpTo]; split_ifs
    · exact List.mem_cons_of_mem h (hc.1 p hp k hk)
    · exact hc.1 p hp k hk
  · dsimp only [addGenUpTo] at hs
    split_ifs at hs with hkj
    · rcases List.mem_cons.mp hs with rfl | hmem
      · exact ⟨hhG, fun i hi => hhfix i (lt_of_lt_of_le hi hkj)⟩
      · exact hc.2.1 k s hmem
    · exact hc.2.1 k s hs
  · dsimp only [addGenUpTo] at hs ⊢
    split_ifs at hs with h2
    · have h1 : k₁ ≤ j := hk12.trans h2
      rw [if_pos h1]
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem h (hc.2.2 k₁ k₂ hk12 s hmem)
    · split_ifs with h1
      · exact List.mem_cons_of_mem h (hc.2.2 k₁ k₂ hk12 s hs)
      · exact hc.2.2 k₁ k₂ hk12 s hs

private lemma schreierSimsLoop_spec {n : ℕ} (P : List (Equiv.Perm (Fin n))) :
    ∀ (fuel : ℕ) (gens : Fin n → List (Equiv.Perm (Fin n))),
      ValidChain P gens →
      orbSum (buildAllTrans gens) + fuel ≥ n * (n + 1) / 2 →
      let B := schreierSimsLoop fuel gens
      let G := Subgroup.closure {g : Equiv.Perm (Fin n) | g ∈ P}
      B.order = Nat.card G ∧
      (∀ g : Equiv.Perm (Fin n), sift B.trans g = none ↔ g ∈ G) ∧
      (∀ k : Fin n, ∀ s ∈ B.gens k, s ∈ G ∧ ∀ i : Fin n, i < k → s i = i) ∧
      (findWitness B = none)
  | 0, gens, hc, hfuel => by
    have hle := orbSum_le P gens hc
    have heq : orbSum (buildAllTrans gens) = n * (n + 1) / 2 := by omega
    have hw : findWitness (mkBSGS gens) = none := by
      by_contra hne
      obtain ⟨⟨j, h⟩, hfw⟩ := Option.ne_none_iff_exists'.mp hne
      have hmem_some := List.exists_of_findSome?_eq_some hfw
      obtain ⟨⟨k, g⟩, hkg, hsift_eq⟩ := hmem_some
      -- g is a Schreier generator, so g ∈ G
      have hgG : g ∈ Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P} := by
        unfold allSchreierGens at hkg
        rw [List.mem_flatMap] at hkg; obtain ⟨k', _, hkg⟩ := hkg
        rw [List.mem_flatMap] at hkg; obtain ⟨s, hs, hkg⟩ := hkg
        rw [List.mem_filterMap] at hkg; obtain ⟨y, _, hkg⟩ := hkg
        cases htu : buildTrans k' (gens k') y with
        | none => simp only [mkBSGS, buildAllTrans, htu] at hkg; simp at hkg
        | some u =>
          cases htv : buildTrans k' (gens k') (s y) with
          | none => simp only [mkBSGS, buildAllTrans, htu, htv] at hkg; simp at hkg
          | some v =>
            simp only [mkBSGS, buildAllTrans, htu, htv, Option.some.injEq] at hkg
            have hgeq : v⁻¹ * s * u = g := (Prod.mk.inj hkg).2
            rw [← hgeq]
            have huG := ((Subgroup.closure_le _).mpr fun t ht => (hc.2.1 k' t ht).1)
              ((buildTrans_valid k' (gens k')).2.1 y u htu).2
            have hvG := ((Subgroup.closure_le _).mpr fun t ht => (hc.2.1 k' t ht).1)
              ((buildTrans_valid k' (gens k')).2.1 (s y) v htv).2
            exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hvG)
              (hc.2.1 k' s hs).1) huG
      have hsp := siftAux_spec gens (buildAllTrans gens)
        (fun k => buildTrans_valid k (gens k)) (fun k s hs => (hc.2.1 k s hs).2)
        n g le_rfl (fun _ hi => by omega)
      have hsp' : n - n ≤ j.1 ∧ buildAllTrans gens j (h j) = none ∧
          (∀ i : Fin n, i < j → h i = i) ∧
          ∃ c ∈ Subgroup.closure {s | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k}, h = c * g := by
        have : siftAux (buildAllTrans gens) n g = some (j, h) := hsift_eq
        simpa only [this] using hsp
      obtain ⟨_, htr_none, hhfix, c, hc_mem, h_eq⟩ := hsp'
      have hcG : c ∈ Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P} :=
        ((Subgroup.closure_le (Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P})).mpr
          fun s hs => by rcases hs with ⟨k', _, hsk⟩; exact (hc.2.1 k' s hsk).1) hc_mem
      have hhG : h ∈ Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P} :=
        h_eq ▸ Subgroup.mul_mem _ hcG hgG
      let gens' := addGenUpTo gens j h
      have hc' := addGenUpTo_valid P gens hc j h hhG hhfix
      have hmono : ∀ k : Fin n,
          domTrans (buildAllTrans gens k) ⊆ domTrans (buildAllTrans gens' k) := fun k =>
        domTrans_mono_of_valid k (gens k) (gens' k) _ _
          (buildTrans_valid k (gens k)) (buildTrans_valid k (gens' k))
          (fun s hs => by dsimp only [gens', addGenUpTo]; split_ifs <;> [exact List.mem_cons_of_mem h hs; exact hs])
      have hlt_j : (domTrans (buildAllTrans gens j)).card < (domTrans (buildAllTrans gens' j)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hmono j, fun heq' => ?_⟩
        have hh_mem : h ∈ gens' j := by simp [gens', addGenUpTo]
        have hj_some : (buildTrans j (gens' j) j).isSome = true := by
          rw [(buildTrans_valid j (gens' j)).1]; rfl
        have hhj_in : h j ∈ domTrans (buildAllTrans gens' j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (buildTrans_valid j (gens' j)).2.2 j hj_some h hh_mem⟩
        rw [← heq'] at hhj_in
        have : ((buildAllTrans gens j) (h j)).isSome = true := (Finset.mem_filter.mp hhj_in).2
        simp [htr_none] at this
      have hlt_sum : orbSum (buildAllTrans gens) < orbSum (buildAllTrans gens') :=
        Finset.sum_lt_sum (fun k _ => Finset.card_le_card (hmono k)) ⟨j, Finset.mem_univ j, hlt_j⟩
      have hle' := orbSum_le P gens' hc'
      omega
    have ⟨hord, hsift⟩ := sift_mem_iff_and_order P gens hc hw
    exact ⟨hord, hsift, hc.2.1, hw⟩
  | fuel + 1, gens, hc, hfuel => by
    unfold schreierSimsLoop
    cases hfw : findWitness (mkBSGS gens) with
    | none =>
      simp only [hfw]
      have ⟨hord, hsift⟩ := sift_mem_iff_and_order P gens hc hfw
      exact ⟨hord, hsift, hc.2.1, trivial⟩
    | some p =>
      rcases p with ⟨j, h⟩
      have hmem_some := List.exists_of_findSome?_eq_some hfw
      obtain ⟨⟨k, g⟩, hkg, hsift_eq⟩ := hmem_some
      have hgG : g ∈ Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P} := by
        unfold allSchreierGens at hkg
        rw [List.mem_flatMap] at hkg; obtain ⟨k', _, hkg⟩ := hkg
        rw [List.mem_flatMap] at hkg; obtain ⟨s, hs, hkg⟩ := hkg
        rw [List.mem_filterMap] at hkg; obtain ⟨y, _, hkg⟩ := hkg
        cases htu : buildTrans k' (gens k') y with
        | none => simp only [mkBSGS, buildAllTrans, htu] at hkg; simp at hkg
        | some u =>
          cases htv : buildTrans k' (gens k') (s y) with
          | none => simp only [mkBSGS, buildAllTrans, htu, htv] at hkg; simp at hkg
          | some v =>
            simp only [mkBSGS, buildAllTrans, htu, htv, Option.some.injEq] at hkg
            have hgeq : v⁻¹ * s * u = g := (Prod.mk.inj hkg).2
            rw [← hgeq]
            have huG := ((Subgroup.closure_le _).mpr fun t ht => (hc.2.1 k' t ht).1)
              ((buildTrans_valid k' (gens k')).2.1 y u htu).2
            have hvG := ((Subgroup.closure_le _).mpr fun t ht => (hc.2.1 k' t ht).1)
              ((buildTrans_valid k' (gens k')).2.1 (s y) v htv).2
            exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hvG)
              (hc.2.1 k' s hs).1) huG
      have hsp := siftAux_spec gens (buildAllTrans gens)
        (fun k => buildTrans_valid k (gens k)) (fun k s hs => (hc.2.1 k s hs).2)
        n g le_rfl (fun _ hi => by omega)
      have hsp' : n - n ≤ j.1 ∧ buildAllTrans gens j (h j) = none ∧
          (∀ i : Fin n, i < j → h i = i) ∧
          ∃ c ∈ Subgroup.closure {s | ∃ k : Fin n, n - n ≤ k.1 ∧ s ∈ gens k}, h = c * g := by
        have : siftAux (buildAllTrans gens) n g = some (j, h) := hsift_eq
        simpa only [this] using hsp
      obtain ⟨_, htr_none, hhfix, c, hc_mem, h_eq⟩ := hsp'
      have hcG : c ∈ Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P} :=
        ((Subgroup.closure_le (Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P})).mpr
          fun s hs => by rcases hs with ⟨k', _, hsk⟩; exact (hc.2.1 k' s hsk).1) hc_mem
      have hhG : h ∈ Subgroup.closure {p : Equiv.Perm (Fin n) | p ∈ P} :=
        h_eq ▸ Subgroup.mul_mem _ hcG hgG
      let gens' := addGenUpTo gens j h
      have hc' := addGenUpTo_valid P gens hc j h hhG hhfix
      have hmono : ∀ k : Fin n,
          domTrans (buildAllTrans gens k) ⊆ domTrans (buildAllTrans gens' k) := fun k =>
        domTrans_mono_of_valid k (gens k) (gens' k) _ _
          (buildTrans_valid k (gens k)) (buildTrans_valid k (gens' k))
          (fun s hs => by dsimp only [gens', addGenUpTo]; split_ifs <;> [exact List.mem_cons_of_mem h hs; exact hs])
      have hlt_j : (domTrans (buildAllTrans gens j)).card < (domTrans (buildAllTrans gens' j)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hmono j, fun heq' => ?_⟩
        have hh_mem : h ∈ gens' j := by simp [gens', addGenUpTo]
        have hj_some : (buildTrans j (gens' j) j).isSome = true := by
          rw [(buildTrans_valid j (gens' j)).1]; rfl
        have hhj_in : h j ∈ domTrans (buildAllTrans gens' j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (buildTrans_valid j (gens' j)).2.2 j hj_some h hh_mem⟩
        rw [← heq'] at hhj_in
        have : ((buildAllTrans gens j) (h j)).isSome = true := (Finset.mem_filter.mp hhj_in).2
        simp [htr_none] at this
      have hlt_sum : orbSum (buildAllTrans gens) < orbSum (buildAllTrans gens') :=
        Finset.sum_lt_sum (fun k _ => Finset.card_le_card (hmono k)) ⟨j, Finset.mem_univ j, hlt_j⟩
      simp only [hfw]
      exact schreierSimsLoop_spec P fuel gens' hc' (by omega)

end OMA.P_mo_95329_c2

theorem OMA.solution : type_of% @OMA.S_mo_95329_c2.main :=
  ⟨fun n P => by
    let init : Fin n → List (Equiv.Perm (Fin n)) := fun k => if k.1 = 0 then P else []
    have hc : OMA.P_mo_95329_c2.ValidChain P init :=
      ⟨fun p hp k hk => by simp [init, hk, hp],
       fun k s hs => by
         dsimp only [init] at hs
         split_ifs at hs with hk0
         · exact ⟨Subgroup.subset_closure hs, fun i hi => absurd (show i.1 < k.1 from hi) (by omega)⟩
         · simp at hs,
       fun k₁ k₂ hk12 s hs => by
         dsimp only [init] at hs ⊢
         split_ifs at hs with h2
         · have h1 : k₁.1 = 0 := by have : k₁.1 ≤ k₂.1 := hk12; omega
           rw [if_pos h1]; exact hs
         · simp at hs⟩
    exact OMA.P_mo_95329_c2.schreierSimsLoop_spec P (n * (n + 1) / 2) init hc (by omega),
   fun _ σ => by rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers]⟩
