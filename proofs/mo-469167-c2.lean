import OMAStatements.S_mo_469167_c2

open Finset OMA.S_mo_469167_c2
namespace CapCount

variable {n k : ℕ}

private lemma total (n : ℕ) : Fintype.card (Point n) = 3 ^ n := by
  simp [Point, ZMod.card]

private lemma triple (a : Point n) : a + a + a = 0 := by
  funext i
  exact (show ∀ b : ZMod 3, b + b + b = 0 by decide) (a i)

private lemma member {S : Finset (Point n)} :
    S ∈ caps n k ↔ S.card = k ∧ IsCap S := by
  classical
  simp [caps, mem_powersetCard]

private lemma maximum (n : ℕ) :
    ∃ S : Finset (Point n), S.card = maxSize n ∧ IsCap S ∧ S.Nonempty := by
  classical
  let F := univ.filter (fun S : Finset (Point n) => IsCap S)
  have h : ({0} : Finset (Point n)) ∈ F := by
    exact mem_filter.mpr ⟨mem_univ _, by simp [IsCap]⟩
  obtain ⟨S, hS, he⟩ := exists_mem_eq_sup F ⟨_, h⟩ Finset.card
  refine ⟨S, he.symm, (mem_filter.mp hS).2, card_pos.mp ?_⟩
  rw [← he]
  exact lt_of_lt_of_le (by simp : 0 < ({0} : Finset (Point n)).card) (le_sup h)

private lemma lower (n : ℕ) : 3 ^ n ≤ (caps n (maxSize n)).card := by
  obtain ⟨S, hs, hc, x, hx⟩ := maximum n
  let T := fun a : Point n => S.image (fun y => y + a)
  rw [← total, ← card_univ]
  apply card_le_card_of_injOn T
  · intro a _
    apply member.mpr
    refine ⟨(card_image_of_injective S (add_left_injective a)).trans hs, ?_⟩
    intro u hu v hv w hw he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    have e : p + q + r = 0 := by
      calc
        _ = (p + a + (q + a) + (r + a)) - (a + a + a) := by abel
        _ = 0 := by rw [he, triple, sub_zero]
    rw [hc p hp q hq r hr e]
  · intro a _ b _ hab
    have ha : x + a ∈ T b := hab ▸ (show x + a ∈ T a from mem_image_of_mem _ hx)
    have hb : x + b ∈ T a := by rw [hab]; exact mem_image_of_mem _ hx
    obtain ⟨y,hy,ey⟩ := mem_image.mp ha
    obtain ⟨z,hz,ez⟩ := mem_image.mp hb
    have eq : x + y + z = 0 := by
      calc
        _ = x + (y + b) + (z + a) - (a + b) := by abel
        _ = x + x + x := by rw [ey, ez]; abel
        _ = 0 := triple x
    rw [← hc x hx y hy z hz eq] at ey
    exact (add_left_cancel ey).symm

open Classical in
private noncomputable def extensions (S : Finset (Point n)) :=
  univ.filter (fun x => x ∉ S ∧ IsCap (insert x S))

private lemma choices {S : Finset (Point n)} (hs : S.card = k + 1) (hc : IsCap S) :
    (extensions S).card ≤ 3 ^ n - 1 - 2 * k := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let B := (S.erase a).image (fun y => -(y + a))
  have hb : B.card = k := by
    have inj : Function.Injective (fun y : Point n => -(y + a)) := by
      intro u v h
      exact add_right_cancel (neg_injective h)
    unfold B
    rw [card_image_of_injective _ inj, card_erase_of_mem ha, hs]
    simp
  have forbid (U : Finset (Point n)) (hu : IsCap U) (hsub : S ⊆ U) :
      Disjoint U B := by
    apply disjoint_left.mpr
    intro x hx hxb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hxb
    exact (mem_erase.mp hy).1 (hu y (hsub (mem_erase.mp hy).2) a (hsub ha) _ hx
      (add_neg_cancel _))
  have sub : extensions S ⊆ univ \ (S ∪ B) := by
    intro x hx
    obtain ⟨hxs,hcap⟩ := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact hxs h
    · exact disjoint_left.mp (forbid _ hcap (subset_insert _ _)) (mem_insert_self _ _) h
  apply (card_le_card sub).trans
  rw [card_sdiff_of_subset (subset_univ _), card_univ, total,
    card_union_of_disjoint (forbid S hc (by exact fun _ h => h)), hs, hb]
  omega

private lemma step (n k : ℕ) :
    (caps n (k + 2)).card * (k + 2) ≤ (caps n (k + 1)).card * (3 ^ n - 1 - 2 * k) := by
  classical
  let A := (caps n (k + 2)).sigma (fun S => S : Finset (Point n) → Finset (Point n))
  let D := (caps n (k + 1)).sigma (fun S => extensions S)
  have hAD : A.card ≤ D.card := by
    apply card_le_card_of_injOn (fun p => ⟨p.1.erase p.2, p.2⟩)
    · rintro ⟨S,x⟩ hp
      obtain ⟨hS,hx⟩ := mem_sigma.mp hp
      obtain ⟨hs,hc⟩ := member.mp hS
      change x ∈ S at hx
      change (⟨S.erase x, x⟩ : Σ _ : Finset (Point n), Point n) ∈ D
      apply mem_sigma.mpr
      constructor
      · apply member.mpr
        refine ⟨by rw [card_erase_of_mem hx, hs]; omega, ?_⟩
        intro a ha b hb c hcp
        exact hc a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hcp)
      · apply mem_filter.mpr
        exact ⟨mem_univ _, notMem_erase _ _, by rwa [insert_erase hx]⟩
    · rintro ⟨S,x⟩ hp ⟨T,y⟩ hq he
      have hx : x ∈ S := (mem_sigma.mp hp).2
      have hy : y ∈ T := (mem_sigma.mp hq).2
      have e := congrArg (fun p : Σ _ : Finset (Point n), Point n => insert p.2 p.1) he
      change insert x (S.erase x) = insert y (T.erase y) at e
      rw [insert_erase hx, insert_erase hy] at e
      have ex : x = y := congrArg (fun p : Σ _ : Finset (Point n), Point n => p.2) he
      rw [e, ex]
  calc
    _ = A.card := by
      unfold A
      rw [card_sigma, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun S h => (member.mp h).1.symm)
    _ ≤ D.card := hAD
    _ ≤ _ := by
      unfold D
      rw [card_sigma, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun S h => choices (member.mp h).1 (member.mp h).2)

private lemma upper (n k : ℕ) :
    (caps n (k + 1)).card * (k + 1).factorial ≤
      3 ^ n * ∏ i ∈ range k, (3 ^ n - 1 - 2 * i) := by
  classical
  induction k with
  | zero =>
    have h := card_filter_le (univ.powersetCard 1 : Finset (Finset (Point n))) IsCap
    rw [card_powersetCard, card_univ, total, Nat.choose_one_right] at h
    simpa [caps] using h
  | succ k ih =>
    rw [Nat.factorial_succ, prod_range_succ]
    calc
      _ = ((caps n (k + 2)).card * (k + 2)) * (k + 1).factorial := by rw [mul_assoc]
      _ ≤ _ := (Nat.mul_le_mul_right _ (step n k)).trans (by
        rw [mul_right_comm, ← mul_assoc]
        exact Nat.mul_le_mul_right _ ih)

end CapCount

theorem OMA.solution : type_of% @OMA.S_mo_469167_c2.main := by
  intro n
  refine ⟨CapCount.lower n, ?_⟩
  obtain ⟨S,hs,_,hne⟩ := CapCount.maximum n
  have hp : 0 < maxSize n := hs ▸ card_pos.mpr hne
  have h := CapCount.upper n (maxSize n - 1)
  rw [Nat.sub_add_cancel hp] at h
  exact h
