import OMAStatements.S_mo_455042_c2

namespace Mo455042Proof

open Finset OMA.S_mo_455042_c2

private def massiasList : List ℕ := [1, 5, 9, 10, 13, 14, 17, 21, 25, 29, 30]

private def massiasFinset : Finset ℕ := massiasList.toFinset

private lemma sq_mod32_mem (k : ℕ) :
    (k * k) % 32 = 0 ∨ (k * k) % 32 = 1 ∨ (k * k) % 32 = 4 ∨
    (k * k) % 32 = 9 ∨ (k * k) % 32 = 16 ∨ (k * k) % 32 = 17 ∨ (k * k) % 32 = 25 := by
  have h : (k * k) % 32 = ((k % 32) * (k % 32)) % 32 := by rw [Nat.mul_mod]
  rw [h]
  set r := k % 32
  have hr : r < 32 := Nat.mod_lt k (by decide)
  interval_cases r <;> decide

private lemma massias_mod_free {x y : ℕ} (hx : x % 32 ∈ massiasFinset) (hy : y % 32 ∈ massiasFinset) :
    ¬ IsSquare (x + y) := by
  rintro ⟨k, hk⟩
  have h1 : (x % 32 + y % 32) % 32 = (k * k) % 32 := by
    rw [← Nat.add_mod, hk]
  have hsq := sq_mod32_mem k
  have ha : x % 32 ∈ massiasFinset := hx
  have hb : y % 32 ∈ massiasFinset := hy
  have hbad : ∀ a ∈ massiasFinset, ∀ b ∈ massiasFinset,
      (a + b) % 32 ≠ 0 ∧ (a + b) % 32 ≠ 1 ∧ (a + b) % 32 ≠ 4 ∧
      (a + b) % 32 ≠ 9 ∧ (a + b) % 32 ≠ 16 ∧ (a + b) % 32 ≠ 17 ∧ (a + b) % 32 ≠ 25 := by
    decide
  have hp := hbad (x % 32) ha (y % 32) hb
  rcases hsq with h | h | h | h | h | h | h <;> rw [h] at h1 <;> tauto

private lemma maxSize_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ IsSquareSumFree A ∧ A.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨A, hAsub, _, rfl⟩
  calc A.card ≤ (Icc 1 n).card := card_le_card hAsub
    _ = n := by simp

private lemma card_le_maxSize {n : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 n) (hfree : IsSquareSumFree A) :
    A.card ≤ maxSize n :=
  le_csSup (maxSize_bddAbove n) ⟨A, hsub, hfree, rfl⟩

private lemma maxSize_lower (n : ℕ) : 11 * (n / 32) ≤ maxSize n := by
  let q := n / 32
  let S : Finset ℕ := (range q ×ˢ massiasFinset).image fun p => 32 * p.1 + p.2
  have hsub : S ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨⟨j, r⟩, hmem, rfl⟩ := mem_image.mp hx
    obtain ⟨hj, hr⟩ := mem_product.mp hmem
    have hjlt : j < q := mem_range.mp hj
    have hr_bounds : 1 ≤ r ∧ r ≤ 30 := by
      have : ∀ a ∈ massiasFinset, 1 ≤ a ∧ a ≤ 30 := by decide
      exact this r hr
    refine mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : IsSquareSumFree S := by
    intro x hx y hy _
    obtain ⟨⟨j1, r1⟩, hm1, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j2, r2⟩, hm2, rfl⟩ := mem_image.mp hy
    have hr1 : r1 ∈ massiasFinset := (mem_product.mp hm1).2
    have hr2 : r2 ∈ massiasFinset := (mem_product.mp hm2).2
    have hmod1 : (32 * j1 + r1) % 32 = r1 := by
      have : r1 < 32 := by
        have : ∀ a ∈ massiasFinset, a < 32 := by decide
        exact this r1 hr1
      omega
    have hmod2 : (32 * j2 + r2) % 32 = r2 := by
      have : r2 < 32 := by
        have : ∀ a ∈ massiasFinset, a < 32 := by decide
        exact this r2 hr2
      omega
    exact massias_mod_free (by rwa [hmod1]) (by rwa [hmod2])
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 32 * p.1 + p.2) (↑(range q ×ˢ massiasFinset)) := by
    rintro ⟨j1, r1⟩ hm1 ⟨j2, r2⟩ hm2 heq
    have hr1 : r1 < 32 := by
      have : ∀ a ∈ massiasFinset, a < 32 := by decide
      exact this r1 (mem_product.mp hm1).2
    have hr2 : r2 < 32 := by
      have : ∀ a ∈ massiasFinset, a < 32 := by decide
      exact this r2 (mem_product.mp hm2).2
    dsimp only at heq
    have h1 : j1 = j2 := by omega
    have h2 : r1 = r2 := by omega
    exact Prod.ext h1 h2
  have hcard : S.card = 11 * q := by
    rw [card_image_of_injOn hinj, card_product, card_range,
      show massiasFinset.card = 11 by decide]
    ring
  calc 11 * q = S.card := hcard.symm
    _ ≤ maxSize n := card_le_maxSize hsub hfree

private lemma maxSize_100_ge_34 : 34 ≤ maxSize 100 := by
  let S : Finset ℕ := ((range 3 ×ˢ massiasFinset).image fun p => 32 * p.1 + p.2) ∪ {97}
  have hsub : S ⊆ Icc 1 100 := by
    intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · obtain ⟨⟨j, r⟩, hmem, rfl⟩ := mem_image.mp hx1
      have hjlt : j < 3 := mem_range.mp (mem_product.mp hmem).1
      have hr : r ∈ massiasFinset := (mem_product.mp hmem).2
      have hrb : 1 ≤ r ∧ r ≤ 30 := (by decide : ∀ a ∈ massiasFinset, 1 ≤ a ∧ a ≤ 30) r hr
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [mem_singleton.mp hx2]; decide
  have hmem_mod : ∀ x ∈ S, x % 32 ∈ massiasFinset := by
    intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · obtain ⟨⟨j, r⟩, hmem, rfl⟩ := mem_image.mp hx1
      have hr : r ∈ massiasFinset := (mem_product.mp hmem).2
      have hrlt : r < 32 := (by decide : ∀ a ∈ massiasFinset, a < 32) r hr
      have : (32 * j + r) % 32 = r := by omega
      rwa [this]
    · rw [mem_singleton.mp hx2]; decide
  have hfree : IsSquareSumFree S := fun x hx y hy _ =>
    massias_mod_free (hmem_mod x hx) (hmem_mod y hy)
  have hcard : S.card = 34 := by
    have hdisj : Disjoint ((range 3 ×ˢ massiasFinset).image fun p => 32 * p.1 + p.2) {97} := by
      rw [disjoint_singleton_right]
      intro hm
      obtain ⟨⟨j, r⟩, hmem, heq⟩ := mem_image.mp hm
      have hjlt : j < 3 := mem_range.mp (mem_product.mp hmem).1
      have hrb : r ≤ 30 := ((by decide : ∀ a ∈ massiasFinset, 1 ≤ a ∧ a ≤ 30) r (mem_product.mp hmem).2).2
      omega
    have hinj : Set.InjOn (fun p : ℕ × ℕ => 32 * p.1 + p.2) (↑(range 3 ×ˢ massiasFinset)) := by
      rintro ⟨j1, r1⟩ hm1 ⟨j2, r2⟩ hm2 heq
      have hr1 : r1 < 32 := (by decide : ∀ a ∈ massiasFinset, a < 32) r1 (mem_product.mp hm1).2
      have hr2 : r2 < 32 := (by decide : ∀ a ∈ massiasFinset, a < 32) r2 (mem_product.mp hm2).2
      dsimp only at heq
      exact Prod.ext (by omega) (by omega)
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_product, card_range,
      card_singleton, show massiasFinset.card = 11 by decide]
  calc 34 = S.card := hcard.symm
    _ ≤ maxSize 100 := card_le_maxSize hsub hfree

private lemma card_bound_of_free {n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 n) (hfree : IsSquareSumFree A) :
    2 * A.card ≤ n + 2 * Nat.sqrt n + 1 := by
  let m := Nat.sqrt n + 1
  have hsq_gt : n < m * m := by
    have := Nat.lt_succ_sqrt n
    simpa [m] using this
  have hsq_le : m * m ≤ n + 2 * Nat.sqrt n + 1 := by
    have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    dsimp [m]; nlinarith
  let t := m * m - n
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ 2 * Nat.sqrt n + 1 := by omega
  by_cases htn : t ≤ n
  swap
  · have hcardA : A.card ≤ n := (card_le_card hsub).trans (by simp)
    omega
  let A1 := A.filter fun x => x < t
  let A2 := A.filter fun x => t ≤ x
  have hsplit : A.card = A1.card + A2.card := by
    have := card_filter_add_card_filter_not (s := A) (p := fun x => x < t)
    have hconv : A.filter (fun x => ¬ x < t) = A2 := by
      ext x; simp [A2]
    rw [hconv] at this; exact this.symm
  have hA1 : A1.card ≤ t - 1 := by
    have h1 : A1 ⊆ Icc 1 (t - 1) := by
      intro x hx
      have hxA := (mem_filter.mp hx).1
      have hlt := (mem_filter.mp hx).2
      have hx1 := (mem_Icc.mp (hsub hxA)).1
      exact mem_Icc.mpr ⟨hx1, by omega⟩
    calc A1.card ≤ (Icc 1 (t - 1)).card := card_le_card h1
      _ = t - 1 := by simp
  let A2' := A2.image fun x => m * m - x
  have hA2'_sub : A2' ⊆ Icc t n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxA := (mem_filter.mp hx).1
    have hxt := (mem_filter.mp hx).2
    have hxn := (mem_Icc.mp (hsub hxA)).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hA2_sub : A2 ⊆ Icc t n := by
    intro x hx
    exact mem_Icc.mpr ⟨(mem_filter.mp hx).2, (mem_Icc.mp (hsub (mem_filter.mp hx).1)).2⟩
  have hA2'_card : A2'.card = A2.card := by
    refine card_image_of_injOn ?_
    intro x hx y hy heq
    dsimp only at heq
    have hxn := (mem_Icc.mp (hsub (mem_filter.mp hx).1)).2
    have hyn := (mem_Icc.mp (hsub (mem_filter.mp hy).1)).2
    omega
  have hinter_le : (A2 ∩ A2').card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y1 hy1 y2 hy2
    obtain ⟨h1a, h1b⟩ := mem_inter.mp hy1
    obtain ⟨h2a, h2b⟩ := mem_inter.mp hy2
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1b
    obtain ⟨x2, hx2, rfl⟩ := mem_image.mp h2b
    have hx1n := (mem_Icc.mp (hsub (mem_filter.mp hx1).1)).2
    have hx2n := (mem_Icc.mp (hsub (mem_filter.mp hx2).1)).2
    have hfix1 : m * m - x1 = x1 := by
      by_contra hne
      exact hfree (m * m - x1) (mem_filter.mp h1a).1 x1 (mem_filter.mp hx1).1 hne
        ⟨m, by omega⟩
    have hfix2 : m * m - x2 = x2 := by
      by_contra hne
      exact hfree (m * m - x2) (mem_filter.mp h2a).1 x2 (mem_filter.mp hx2).1 hne
        ⟨m, by omega⟩
    omega
  have hA2_bound : 2 * A2.card ≤ (n - t + 1) + 1 := by
    have hun : (A2 ∪ A2').card ≤ (Icc t n).card := card_le_card (union_subset hA2_sub hA2'_sub)
    have hcard_un : (A2 ∪ A2').card + (A2 ∩ A2').card = A2.card + A2'.card :=
      card_union_add_card_inter A2 A2'
    have hIcc : (Icc t n).card = n - t + 1 := by
      rw [Nat.card_Icc]; omega
    rw [hIcc] at hun
    rw [hA2'_card] at hcard_un
    omega
  omega

private lemma maxSize_upper (n : ℕ) : 2 * maxSize n ≤ n + 2 * Nat.sqrt n + 1 := by
  have hne : {k : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ IsSquareSumFree A ∧ A.card = k}.Nonempty :=
    ⟨0, ∅, empty_subset _, fun _ h => (notMem_empty _ h).elim, card_empty⟩
  have h2 : maxSize n ≤ (n + 2 * Nat.sqrt n + 1) / 2 := by
    refine csSup_le hne ?_
    rintro k ⟨A, hsub, hfree, rfl⟩
    have := card_bound_of_free hsub hfree
    omega
  omega

private lemma density_sandwich :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (11 : ℝ) / 32 - ε ≤ (maxSize n : ℝ) / (n : ℝ) ∧
      (maxSize n : ℝ) / (n : ℝ) ≤ 1 / 2 + ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (11 / ε)
  refine ⟨max 1 (M * M), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hM2 : M * M ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hM_le_sqrt : M ≤ Nat.sqrt n := Nat.le_sqrt.mpr hM2
  have hsqrt_gt : (11 : ℝ) / ε < (Nat.sqrt n : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast hM_le_sqrt)
  have hsqrt_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := lt_trans (by positivity) hsqrt_gt
  constructor
  · have hlow : 11 * (n / 32) ≤ maxSize n := maxSize_lower n
    have hdiv : n ≤ 32 * (n / 32) + 31 := by omega
    have hlowR : (11 : ℝ) * (n : ℝ) - 11 * 31 ≤ 32 * (maxSize n : ℝ) := by
      have h1 : 11 * n ≤ 32 * maxSize n + 11 * 31 := by omega
      have h1R : (11 : ℝ) * (n : ℝ) ≤ 32 * (maxSize n : ℝ) + 11 * 31 := by exact_mod_cast h1
      linarith
    have hn_ge : (11 : ℝ) / ε < (n : ℝ) := by
      have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      exact lt_of_lt_of_le hsqrt_gt (by exact_mod_cast hsq)
    have herr : (11 : ℝ) * 31 / (32 * (n : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (11 : ℝ) < ε * (n : ℝ) := (div_lt_iff₀ hε).mp hn_ge |>.trans_eq (by ring)
      nlinarith
    have hstep : (11 : ℝ) / 32 - 11 * 31 / (32 * (n : ℝ)) ≤ (maxSize n : ℝ) / (n : ℝ) := by
      rw [sub_le_iff_le_add]
      have : (maxSize n : ℝ) / (n : ℝ) + 11 * 31 / (32 * (n : ℝ)) =
          (32 * (maxSize n : ℝ) + 11 * 31) / (32 * (n : ℝ)) := by field_simp
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    linarith
  · have hup : (2 : ℝ) * (maxSize n : ℝ) ≤ (n : ℝ) + 2 * (Nat.sqrt n : ℝ) + 1 := by
      exact_mod_cast maxSize_upper n
    have hsqrt_le : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le n
    have h1_le_sqrt : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
      have : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn1)
      exact_mod_cast this
    have herr : (2 * (Nat.sqrt n : ℝ) + 1) / (2 * (n : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (11 : ℝ) < ε * (Nat.sqrt n : ℝ) :=
        ((div_lt_iff₀ hε).mp hsqrt_gt).trans_eq (by ring)
      nlinarith
    have hstep : (maxSize n : ℝ) / (n : ℝ) ≤ 1 / 2 + (2 * (Nat.sqrt n : ℝ) + 1) / (2 * (n : ℝ)) := by
      have : (1 : ℝ) / 2 + (2 * (Nat.sqrt n : ℝ) + 1) / (2 * (n : ℝ)) =
          ((n : ℝ) + 2 * (Nat.sqrt n : ℝ) + 1) / (2 * (n : ℝ)) := by field_simp; ring
      rw [this, div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
    linarith

private lemma zmod32_sq_mem (z : ZMod 32) :
    IsSquare z ↔ z ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by
  constructor
  · rintro ⟨w, rfl⟩; revert w; decide
  · intro hz
    have h : ∀ u ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)), ∃ w : ZMod 32, u = w * w := by decide
    exact h z hz

private lemma mod32_max :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod 32), IsMod32SquareSumFree A ∧ A.card = k} 11 := by
  constructor
  · let W : Finset (ZMod 32) := {1, 5, 9, 10, 13, 14, 17, 21, 25, 29, 30}
    refine ⟨W, ?_, by decide⟩
    intro a ha b hb hsq
    have hmem := (zmod32_sq_mem (a + b)).mp hsq
    have hchk : ∀ x ∈ W, ∀ y ∈ W, x + y ∉ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by
      decide
    exact hchk a ha b hb hmem
  · rintro k ⟨A, hfree, rfl⟩
    let S0 : Finset (ZMod 32) := {4, 12, 20, 28}
    let S1 : Finset (ZMod 32) := {1, 9, 17, 25}
    let S2 : Finset (ZMod 32) := {10, 26}
    let S3 : Finset (ZMod 32) := {3, 11, 19, 27}
    let S5 : Finset (ZMod 32) := {5, 13, 21, 29}
    let S6 : Finset (ZMod 32) := {6, 14, 22, 30}
    let S7 : Finset (ZMod 32) := {7, 15, 23, 31}
    let Bad : Finset (ZMod 32) := {0, 2, 8, 16, 18, 24}
    have hcov : (univ : Finset (ZMod 32)) = S0 ∪ S1 ∪ S2 ∪ S3 ∪ S5 ∪ S6 ∪ S7 ∪ Bad := by decide
    have hA_no_bad : ∀ x ∈ Bad, x ∉ A := by
      intro x hx hxA
      apply hfree x hxA x hxA
      rw [zmod32_sq_mem]
      have h : ∀ u ∈ Bad, u + u ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
      exact h x hx
    have hpair_kill : ∀ (u v : ZMod 32), u + v ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) →
        u ∈ A → v ∈ A → False := by
      intro u v huv hu hv
      exact hfree u hu v hv ((zmod32_sq_mem _).mpr huv)
    have hpair_4_12 : ∀ x ∈ ({4, 12} : Finset (ZMod 32)), ∀ y ∈ ({4, 12} : Finset (ZMod 32)),
        x ≠ y → x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hpair_20_28 : ∀ x ∈ ({20, 28} : Finset (ZMod 32)), ∀ y ∈ ({20, 28} : Finset (ZMod 32)),
        x ≠ y → x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hpair_10_26 : ∀ x ∈ S2, ∀ y ∈ S2,
        x ≠ y → x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hpair_6_30 : ∀ x ∈ ({6, 30} : Finset (ZMod 32)), ∀ y ∈ ({6, 30} : Finset (ZMod 32)),
        x ≠ y → x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hpair_14_22 : ∀ x ∈ ({14, 22} : Finset (ZMod 32)), ∀ y ∈ ({14, 22} : Finset (ZMod 32)),
        x ≠ y → x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hspl0 : ∀ x ∈ S0, x ∈ ({4, 12} : Finset (ZMod 32)) ∨ x ∈ ({20, 28} : Finset (ZMod 32)) := by decide
    have hspl6 : ∀ x ∈ S6, x ∈ ({6, 30} : Finset (ZMod 32)) ∨ x ∈ ({14, 22} : Finset (ZMod 32)) := by decide
    have hk05 : ∀ x ∈ S0, ∀ y ∈ S5, x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hk27 : ∀ x ∈ S2, ∀ y ∈ S7, x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hk63 : ∀ x ∈ S6, ∀ y ∈ S3, x + y ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide
    have hc0 : (A ∩ S0).card ≤ 2 := by
      have h1 : (A ∩ ({4, 12} : Finset (ZMod 32))).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        have hxm := mem_inter.mp hx; have hym := mem_inter.mp hy
        by_contra hne
        exact hpair_kill x y (hpair_4_12 x hxm.2 y hym.2 hne) hxm.1 hym.1
      have h2 : (A ∩ ({20, 28} : Finset (ZMod 32))).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        have hxm := mem_inter.mp hx; have hym := mem_inter.mp hy
        by_contra hne
        exact hpair_kill x y (hpair_20_28 x hxm.2 y hym.2 hne) hxm.1 hym.1
      have hsub : A ∩ S0 ⊆ (A ∩ {4, 12}) ∪ (A ∩ {20, 28}) := by
        intro x hx
        have ⟨hxA, hx0⟩ := mem_inter.mp hx
        simp only [mem_union, mem_inter]
        exact (hspl0 x hx0).imp (fun h => ⟨hxA, h⟩) (fun h => ⟨hxA, h⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hc2 : (A ∩ S2).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have hxm := mem_inter.mp hx; have hym := mem_inter.mp hy
      by_contra hne
      exact hpair_kill x y (hpair_10_26 x hxm.2 y hym.2 hne) hxm.1 hym.1
    have hc6 : (A ∩ S6).card ≤ 2 := by
      have h1 : (A ∩ ({6, 30} : Finset (ZMod 32))).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        have hxm := mem_inter.mp hx; have hym := mem_inter.mp hy
        by_contra hne
        exact hpair_kill x y (hpair_6_30 x hxm.2 y hym.2 hne) hxm.1 hym.1
      have h2 : (A ∩ ({14, 22} : Finset (ZMod 32))).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        have hxm := mem_inter.mp hx; have hym := mem_inter.mp hy
        by_contra hne
        exact hpair_kill x y (hpair_14_22 x hxm.2 y hym.2 hne) hxm.1 hym.1
      have hsub : A ∩ S6 ⊆ (A ∩ {6, 30}) ∪ (A ∩ {14, 22}) := by
        intro x hx
        have ⟨hxA, hx6⟩ := mem_inter.mp hx
        simp only [mem_union, mem_inter]
        exact (hspl6 x hx6).imp (fun h => ⟨hxA, h⟩) (fun h => ⟨hxA, h⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hmatch : ∀ (P Q : Finset (ZMod 32)) (c : ZMod 32),
        P.card = 4 → Q.card = 4 → (∀ x ∈ P, c - x ∈ Q) →
        c ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) →
        (A ∩ P).card + (A ∩ Q).card ≤ 4 := by
      intro P Q c _ hQc hmap hcsq
      let img := (A ∩ P).image fun x => c - x
      have hsubQ : img ⊆ Q := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmap x (mem_inter.mp hx).2
      have hdisj : Disjoint img (A ∩ Q) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy1
        exact hpair_kill x (c - x) (by simpa using hcsq) (mem_inter.mp hx).1 (mem_inter.mp hy2).1
      have hcard_img : img.card = (A ∩ P).card :=
        card_image_of_injOn fun x _ y _ h => by
          have := congrArg (fun z => c - z) h; simpa using this
      calc (A ∩ P).card + (A ∩ Q).card = (img ∪ (A ∩ Q)).card := by
            rw [card_union_of_disjoint hdisj, hcard_img]
        _ ≤ Q.card := card_le_card (union_subset hsubQ inter_subset_right)
        _ = 4 := hQc
    have h17 : (A ∩ S1).card + (A ∩ S7).card ≤ 4 := hmatch S1 S7 0 (by decide) (by decide) (by decide) (by decide)
    have h53 : (A ∩ S5).card + (A ∩ S3).card ≤ 4 := hmatch S5 S3 0 (by decide) (by decide) (by decide) (by decide)
    have h13 : (A ∩ S1).card + (A ∩ S3).card ≤ 4 := hmatch S1 S3 4 (by decide) (by decide) (by decide) (by decide)
    have h57 : (A ∩ S5).card + (A ∩ S7).card ≤ 4 := hmatch S5 S7 4 (by decide) (by decide) (by decide) (by decide)
    have hkill05 : 0 < (A ∩ S0).card → (A ∩ S5).card = 0 := by
      intro hpos; obtain ⟨x, hx⟩ := card_pos.mp hpos
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
      exact hpair_kill x y (hk05 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2) (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have hkill27 : 0 < (A ∩ S2).card → (A ∩ S7).card = 0 := by
      intro hpos; obtain ⟨x, hx⟩ := card_pos.mp hpos
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
      exact hpair_kill x y (hk27 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2) (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have hkill63 : 0 < (A ∩ S6).card → (A ∩ S3).card = 0 := by
      intro hpos; obtain ⟨x, hx⟩ := card_pos.mp hpos
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
      exact hpair_kill x y (hk63 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2) (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have htot : A.card ≤ (A ∩ S0).card + (A ∩ S1).card + (A ∩ S2).card +
        (A ∩ S3).card + (A ∩ S5).card + (A ∩ S6).card + (A ∩ S7).card := by
      have hsub : A ⊆ (A ∩ S0) ∪ (A ∩ S1) ∪ (A ∩ S2) ∪ (A ∩ S3) ∪ (A ∩ S5) ∪ (A ∩ S6) ∪ (A ∩ S7) := by
        intro x hx
        have hxu : x ∈ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S5 ∪ S6 ∪ S7 ∪ Bad := by rw [← hcov]; exact mem_univ x
        simp only [mem_union, mem_inter] at hxu ⊢
        rcases hxu with ((((((h | h) | h) | h) | h) | h) | h) | h
        · left; left; left; left; left; left; exact ⟨hx, h⟩
        · left; left; left; left; left; right; exact ⟨hx, h⟩
        · left; left; left; left; right; exact ⟨hx, h⟩
        · left; left; left; right; exact ⟨hx, h⟩
        · left; left; right; exact ⟨hx, h⟩
        · left; right; exact ⟨hx, h⟩
        · right; exact ⟨hx, h⟩
        · exact absurd hx (hA_no_bad x h)
      have h1 := card_le_card hsub
      have h2 := card_union_le ((A ∩ S0) ∪ (A ∩ S1) ∪ (A ∩ S2) ∪ (A ∩ S3) ∪ (A ∩ S5) ∪ (A ∩ S6)) (A ∩ S7)
      have h3 := card_union_le ((A ∩ S0) ∪ (A ∩ S1) ∪ (A ∩ S2) ∪ (A ∩ S3) ∪ (A ∩ S5)) (A ∩ S6)
      have h4 := card_union_le ((A ∩ S0) ∪ (A ∩ S1) ∪ (A ∩ S2) ∪ (A ∩ S3)) (A ∩ S5)
      have h5 := card_union_le ((A ∩ S0) ∪ (A ∩ S1) ∪ (A ∩ S2)) (A ∩ S3)
      have h6 := card_union_le ((A ∩ S0) ∪ (A ∩ S1)) (A ∩ S2)
      have h7 := card_union_le (A ∩ S0) (A ∩ S1)
      omega
    have h1le : (A ∩ S1).card ≤ 4 := (card_le_card inter_subset_right).trans (by decide)
    have h3le : (A ∩ S3).card ≤ 4 := (card_le_card inter_subset_right).trans (by decide)
    have h5le : (A ∩ S5).card ≤ 4 := (card_le_card inter_subset_right).trans (by decide)
    have h7le : (A ∩ S7).card ≤ 4 := (card_le_card inter_subset_right).trans (by decide)
    by_cases h0p : 0 < (A ∩ S0).card <;>
    by_cases h2p : 0 < (A ∩ S2).card <;>
    by_cases h6p : 0 < (A ∩ S6).card
    · have := hkill05 h0p; have := hkill27 h2p; have := hkill63 h6p; omega
    · have := hkill05 h0p; have := hkill27 h2p; omega
    · have := hkill05 h0p; have := hkill63 h6p; omega
    · have := hkill05 h0p; omega
    · have := hkill27 h2p; have := hkill63 h6p; omega
    · have := hkill27 h2p; omega
    · have := hkill63 h6p; omega
    · omega

private def stepBit (m r b : ℕ) : ℕ :=
  if (r + b) * (r + b) ≤ m then r + b else r

private def fastSqrt (m : ℕ) : ℕ :=
  stepBit m (stepBit m (stepBit m (stepBit m (stepBit m (stepBit m 0 32) 16) 8) 4) 2) 1

private lemma stepBit_spec {m r b : ℕ} (hlo : r * r ≤ m) (hhi : m < (r + 2 * b) * (r + 2 * b)) :
    stepBit m r b * stepBit m r b ≤ m ∧ m < (stepBit m r b + b) * (stepBit m r b + b) := by
  unfold stepBit
  split_ifs with h
  · exact ⟨h, by convert hhi using 2 <;> omega⟩
  · exact ⟨hlo, by omega⟩

private lemma fastSqrt_eq (m : ℕ) (hm : m < 4096) : fastSqrt m = Nat.sqrt m := by
  have h0 : 0 * 0 ≤ m ∧ m < (0 + 2 * 32) * (0 + 2 * 32) := by omega
  have h1 := stepBit_spec h0.1 h0.2
  have h2 := stepBit_spec (b := 16) h1.1 (by simpa using h1.2)
  have h3 := stepBit_spec (b := 8) h2.1 (by simpa using h2.2)
  have h4 := stepBit_spec (b := 4) h3.1 (by simpa using h3.2)
  have h5 := stepBit_spec (b := 2) h4.1 (by simpa using h4.2)
  have h6 := stepBit_spec (b := 1) h5.1 (by simpa using h5.2)
  exact Nat.eq_sqrt.mpr ⟨h6.1, by simpa [fastSqrt] using h6.2⟩

private def fastSqSum (x y : ℕ) : Bool := fastSqrt (x + y) * fastSqrt (x + y) == x + y

private lemma sqSum_eq_fast {x y : ℕ} (h : x + y < 4096) : sqSum x y = fastSqSum x y := by
  unfold sqSum fastSqSum; rw [fastSqrt_eq (x + y) h]

private def fastStep (L : List ℕ) (i : ℕ) : List ℕ :=
  if L.all (fun x => !fastSqSum x (i + 1)) then L ++ [i + 1] else L

private def fastGreedyFrom (start count : ℕ) (L : List ℕ) : List ℕ :=
  (List.range' start count).foldl fastStep L

private lemma fastGreedy_eq (n : ℕ) (hn : n ≤ 1000) :
    ∀ k ≤ n,
      (List.range k).foldl (fun L i => if L.all (fun x => !sqSum x (i + 1)) then L ++ [i + 1] else L) [] =
      fastGreedyFrom 0 k [] ∧
      ∀ x ∈ fastGreedyFrom 0 k [], x ≤ k := by
  intro k hk
  induction k with
  | zero => simp [fastGreedyFrom]
  | succ m ih =>
    obtain ⟨heq, hbd⟩ := ih (by omega)
    have hsplit : List.range (m + 1) = List.range m ++ [m] := List.range_succ
    have hsplit2 : List.range' 0 (m + 1) = List.range' 0 m ++ [m] := by
      rw [List.range'_concat]; simp
    have hst : (if (fastGreedyFrom 0 m []).all (fun x => !sqSum x (m + 1))
        then fastGreedyFrom 0 m [] ++ [m + 1] else fastGreedyFrom 0 m []) =
        fastStep (fastGreedyFrom 0 m []) m := by
      unfold fastStep
      have hall : (fastGreedyFrom 0 m []).all (fun x => !sqSum x (m + 1)) =
          (fastGreedyFrom 0 m []).all (fun x => !fastSqSum x (m + 1)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor <;> intro h x hx
        · have hxm := hbd x hx; rw [← sqSum_eq_fast (by omega)]; exact h x hx
        · have hxm := hbd x hx; rw [sqSum_eq_fast (by omega)]; exact h x hx
      rw [hall]
    constructor
    · rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, heq]
      unfold fastGreedyFrom; rw [hsplit2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hst
    · intro x hx
      unfold fastGreedyFrom at hx
      rw [hsplit2, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
      unfold fastStep at hx
      split_ifs at hx with h
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx1 | rfl
        · exact (hbd x hx1).trans (by omega)
        · exact le_rfl
      · exact (hbd x hx).trans (by omega)

private lemma greedy_eq_fast (n : ℕ) (hn : n ≤ 1000) : greedy n = fastGreedyFrom 0 n [] := by
  have := (fastGreedy_eq n hn n le_rfl).1
  simpa [greedy] using this

private lemma fastGreedyFrom_add (s a b : ℕ) (L : List ℕ) :
    fastGreedyFrom s (a + b) L = fastGreedyFrom (s + a) b (fastGreedyFrom s a L) := by
  induction a generalizing s L with
  | zero => simp [fastGreedyFrom]
  | succ k ih =>
    unfold fastGreedyFrom
    rw [show k + 1 + b = (k + b) + 1 by omega, show k + 1 = k + 1 from rfl]
    simp only [List.range'_succ, List.foldl_cons]
    have := ih (s + 1) (fastStep L s)
    unfold fastGreedyFrom at this
    rw [show s + 1 + k = s + (k + 1) by omega] at this
    exact this

private def gL0 : List ℕ := []
private def gL1 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50]
private def gL2 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100]
private def gL3 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148]
private def gL4 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198]
private def gL5 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249]
private def gL6 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299]
private def gL7 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349]
private def gL8 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397]
private def gL9 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449]
private def gL10 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497]
private def gL11 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541]
private def gL12 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598]
private def gL13 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649]
private def gL14 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697]
private def gL15 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697, 705, 706, 713, 721, 722, 724, 726, 729, 733, 737, 746, 748]
private def gL16 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697, 705, 706, 713, 721, 722, 724, 726, 729, 733, 737, 746, 748, 753, 754, 757, 761, 769, 772, 774, 777, 796]
private def gL17 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697, 705, 706, 713, 721, 722, 724, 726, 729, 733, 737, 746, 748, 753, 754, 757, 761, 769, 772, 774, 777, 796, 801, 806, 812, 817, 820, 822, 825, 829, 841, 849]
private def gL18 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697, 705, 706, 713, 721, 722, 724, 726, 729, 733, 737, 746, 748, 753, 754, 757, 761, 769, 772, 774, 777, 796, 801, 806, 812, 817, 820, 822, 825, 829, 841, 849, 853, 865, 868, 870, 873, 877, 881, 884, 886, 892, 897]
private def gL19 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697, 705, 706, 713, 721, 722, 724, 726, 729, 733, 737, 746, 748, 753, 754, 757, 761, 769, 772, 774, 777, 796, 801, 806, 812, 817, 820, 822, 825, 829, 841, 849, 853, 865, 868, 870, 873, 877, 881, 884, 886, 892, 897, 901, 902, 913, 916, 921, 929, 937, 940, 946, 949]
private def gL20 : List ℕ := [1, 2, 4, 6, 9, 11, 13, 17, 18, 20, 22, 26, 28, 33, 37, 39, 41, 49, 50, 52, 54, 56, 57, 66, 73, 76, 81, 85, 86, 97, 100, 102, 106, 109, 114, 121, 129, 134, 137, 145, 148, 153, 161, 162, 164, 166, 172, 177, 181, 182, 191, 193, 196, 198, 201, 211, 220, 225, 226, 229, 231, 241, 242, 244, 246, 249, 257, 262, 265, 281, 282, 284, 289, 290, 297, 299, 301, 308, 310, 316, 321, 325, 329, 337, 340, 342, 349, 353, 354, 358, 362, 364, 369, 373, 388, 390, 393, 397, 401, 406, 407, 409, 416, 417, 433, 436, 438, 441, 446, 449, 452, 457, 460, 469, 481, 486, 489, 497, 505, 506, 508, 513, 517, 521, 529, 530, 532, 534, 541, 561, 566, 577, 580, 582, 585, 587, 589, 594, 596, 598, 604, 606, 609, 613, 625, 628, 633, 641, 642, 646, 649, 652, 657, 661, 676, 681, 685, 686, 694, 697, 705, 706, 713, 721, 722, 724, 726, 729, 733, 737, 746, 748, 753, 754, 757, 761, 769, 772, 774, 777, 796, 801, 806, 812, 817, 820, 822, 825, 829, 841, 849, 853, 865, 868, 870, 873, 877, 881, 884, 886, 892, 897, 901, 902, 913, 916, 921, 929, 937, 940, 946, 949, 961, 964, 966, 969, 973, 977, 978, 982, 993]

private lemma gc0 : fastGreedyFrom 0 50 gL0 = gL1 := by decide +kernel
private lemma gc1 : fastGreedyFrom 50 50 gL1 = gL2 := by decide +kernel
private lemma gc2 : fastGreedyFrom 100 50 gL2 = gL3 := by decide +kernel
private lemma gc3 : fastGreedyFrom 150 50 gL3 = gL4 := by decide +kernel
private lemma gc4 : fastGreedyFrom 200 50 gL4 = gL5 := by decide +kernel
private lemma gc5 : fastGreedyFrom 250 50 gL5 = gL6 := by decide +kernel
private lemma gc6 : fastGreedyFrom 300 50 gL6 = gL7 := by decide +kernel
private lemma gc7 : fastGreedyFrom 350 50 gL7 = gL8 := by decide +kernel
private lemma gc8 : fastGreedyFrom 400 50 gL8 = gL9 := by decide +kernel
private lemma gc9 : fastGreedyFrom 450 50 gL9 = gL10 := by decide +kernel
private lemma gc10 : fastGreedyFrom 500 50 gL10 = gL11 := by decide +kernel
private lemma gc11 : fastGreedyFrom 550 50 gL11 = gL12 := by decide +kernel
private lemma gc12 : fastGreedyFrom 600 50 gL12 = gL13 := by decide +kernel
private lemma gc13 : fastGreedyFrom 650 50 gL13 = gL14 := by decide +kernel
private lemma gc14 : fastGreedyFrom 700 50 gL14 = gL15 := by decide +kernel
private lemma gc15 : fastGreedyFrom 750 50 gL15 = gL16 := by decide +kernel
private lemma gc16 : fastGreedyFrom 800 50 gL16 = gL17 := by decide +kernel
private lemma gc17 : fastGreedyFrom 850 50 gL17 = gL18 := by decide +kernel
private lemma gc18 : fastGreedyFrom 900 50 gL18 = gL19 := by decide +kernel
private lemma gc19 : fastGreedyFrom 950 50 gL19 = gL20 := by decide +kernel

private lemma greedy_20 : greedy 20 = [1, 2, 4, 6, 9, 11, 13, 17, 18, 20] := by
  rw [greedy_eq_fast 20 (by decide)]; decide +kernel

private lemma greedy_100_len : (greedy 100).length = 31 := by
  rw [greedy_eq_fast 100 (by decide)]
  have h1 : fastGreedyFrom 0 50 [] = gL1 := gc0
  have h2 : fastGreedyFrom 0 100 [] = gL2 := by
    rw [show 100 = 50 + 50 from rfl, fastGreedyFrom_add, h1]; simpa using gc1
  rw [h2]; decide +kernel

private lemma greedy_1000_len : (greedy 1000).length = 221 := by
  rw [greedy_eq_fast 1000 le_rfl]
  have h0 : fastGreedyFrom 0 0 [] = gL0 := rfl
  have h1 : fastGreedyFrom 0 50 [] = gL1 := by
    rw [show 50 = 0 + 50 from rfl, fastGreedyFrom_add, h0]
    simpa using gc0
  have h2 : fastGreedyFrom 0 100 [] = gL2 := by
    rw [show 100 = 50 + 50 from rfl, fastGreedyFrom_add, h1]
    simpa using gc1
  have h3 : fastGreedyFrom 0 150 [] = gL3 := by
    rw [show 150 = 100 + 50 from rfl, fastGreedyFrom_add, h2]
    simpa using gc2
  have h4 : fastGreedyFrom 0 200 [] = gL4 := by
    rw [show 200 = 150 + 50 from rfl, fastGreedyFrom_add, h3]
    simpa using gc3
  have h5 : fastGreedyFrom 0 250 [] = gL5 := by
    rw [show 250 = 200 + 50 from rfl, fastGreedyFrom_add, h4]
    simpa using gc4
  have h6 : fastGreedyFrom 0 300 [] = gL6 := by
    rw [show 300 = 250 + 50 from rfl, fastGreedyFrom_add, h5]
    simpa using gc5
  have h7 : fastGreedyFrom 0 350 [] = gL7 := by
    rw [show 350 = 300 + 50 from rfl, fastGreedyFrom_add, h6]
    simpa using gc6
  have h8 : fastGreedyFrom 0 400 [] = gL8 := by
    rw [show 400 = 350 + 50 from rfl, fastGreedyFrom_add, h7]
    simpa using gc7
  have h9 : fastGreedyFrom 0 450 [] = gL9 := by
    rw [show 450 = 400 + 50 from rfl, fastGreedyFrom_add, h8]
    simpa using gc8
  have h10 : fastGreedyFrom 0 500 [] = gL10 := by
    rw [show 500 = 450 + 50 from rfl, fastGreedyFrom_add, h9]
    simpa using gc9
  have h11 : fastGreedyFrom 0 550 [] = gL11 := by
    rw [show 550 = 500 + 50 from rfl, fastGreedyFrom_add, h10]
    simpa using gc10
  have h12 : fastGreedyFrom 0 600 [] = gL12 := by
    rw [show 600 = 550 + 50 from rfl, fastGreedyFrom_add, h11]
    simpa using gc11
  have h13 : fastGreedyFrom 0 650 [] = gL13 := by
    rw [show 650 = 600 + 50 from rfl, fastGreedyFrom_add, h12]
    simpa using gc12
  have h14 : fastGreedyFrom 0 700 [] = gL14 := by
    rw [show 700 = 650 + 50 from rfl, fastGreedyFrom_add, h13]
    simpa using gc13
  have h15 : fastGreedyFrom 0 750 [] = gL15 := by
    rw [show 750 = 700 + 50 from rfl, fastGreedyFrom_add, h14]
    simpa using gc14
  have h16 : fastGreedyFrom 0 800 [] = gL16 := by
    rw [show 800 = 750 + 50 from rfl, fastGreedyFrom_add, h15]
    simpa using gc15
  have h17 : fastGreedyFrom 0 850 [] = gL17 := by
    rw [show 850 = 800 + 50 from rfl, fastGreedyFrom_add, h16]
    simpa using gc16
  have h18 : fastGreedyFrom 0 900 [] = gL18 := by
    rw [show 900 = 850 + 50 from rfl, fastGreedyFrom_add, h17]
    simpa using gc17
  have h19 : fastGreedyFrom 0 950 [] = gL19 := by
    rw [show 950 = 900 + 50 from rfl, fastGreedyFrom_add, h18]
    simpa using gc18
  have h20 : fastGreedyFrom 0 1000 [] = gL20 := by
    rw [show 1000 = 950 + 50 from rfl, fastGreedyFrom_add, h19]
    simpa using gc19
  rw [h20]; decide +kernel

end Mo455042Proof

theorem OMA.solution : type_of% @OMA.S_mo_455042_c2.main := by
  refine ⟨Mo455042Proof.maxSize_lower, Mo455042Proof.maxSize_upper,
    Mo455042Proof.density_sandwich, Mo455042Proof.mod32_max,
    Mo455042Proof.greedy_20, Mo455042Proof.greedy_100_len,
    Mo455042Proof.greedy_1000_len, ?_⟩
  rw [Mo455042Proof.greedy_100_len]
  exact lt_of_lt_of_le (by norm_num) Mo455042Proof.maxSize_100_ge_34
