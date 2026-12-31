import OMAStatements.S_mo_109635_c2

open OMA.S_mo_109635_c2

namespace CodeBound

variable {n : ℕ} {S : Set (Cube n)}

def Good (S : Set (Cube n)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ x ∈ S, x ∘ p ∈ S

def Base (S : Set (Cube n)) (B : Finset (Fin n)) : Prop :=
  ∀ p : Equiv.Perm (Fin n), Good S p → (∀ j ∈ B, p j = j) →
    ∀ x ∈ S, x ∘ p = x

-- If the supports overlap at most at i, the two products differ at most
-- at i and its two preimages. Hence they agree on all codewords.
lemma commuteOnCode (hd : S.Pairwise (fun x y => 5 ≤ hammingDist x y))
    {g h : Equiv.Perm (Fin n)} (hg : Good S g) (hh : Good S h)
    (i : Fin n) (sep : ∀ j, j ≠ i → g j = j ∨ h j = j)
    (x : Cube n) (hx : x ∈ S) :
    (x ∘ g) ∘ h = (x ∘ h) ∘ g := by
  by_contra ne
  have low := hd (hh _ (hg _ hx)) (hg _ (hh _ hx)) ne
  let T : Finset (Fin n) := {i, g.symm i, h.symm i}
  have sub : Finset.univ.filter (fun j => ((x ∘ g) ∘ h) j ≠ ((x ∘ h) ∘ g) j) ⊆ T := by
    intro j hj
    have diff := (Finset.mem_filter.mp hj).2
    by_contra out
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at out
    apply diff
    simp only [Function.comp_apply]
    rcases sep j out.1 with gj | hj'
    · rcases sep (h j) (fun e => out.2.2 (h.eq_symm_apply.mpr e)) with a | a
      · rw [a, gj]
      · simp only [h.injective a, gj]
    · rcases sep (g j) (fun e => out.2.1 (g.eq_symm_apply.mpr e)) with a | a
      · simp only [g.injective a, hj']
      · rw [hj', a]
  have up := Finset.card_le_card sub
  have t : T.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (by simp)) 1)
  exact (by decide : ¬ 5 ≤ 3) (low.trans (up.trans t))

lemma smallBase (hd : S.Pairwise (fun x y => 5 ≤ hammingDist x y)) :
    ∃ B : Finset (Fin n), Base S B ∧ B.card ≤ n / 2 := by
  classical
  let F := Finset.univ.filter (Base S)
  have mem : ∀ B, B ∈ F ↔ Base S B := by simp [F]
  have full : Base S Finset.univ := by
    intro p _ fixp x _
    funext j
    exact congrArg x (fixp j (Finset.mem_univ _))
  obtain ⟨B, hb, hmin⟩ := F.exists_min_image Finset.card ⟨_, (mem _).mpr full⟩
  have base := (mem B).mp hb
  refine ⟨B, base, ?_⟩
  have other : Base S Bᶜ := by
    intro g hg fg y hy
    funext i
    change y (g i) = y i
    by_cases gi : g i = i
    · rw [gi]
    have ib : i ∈ B := by
      by_contra z
      exact gi (fg i (Finset.mem_compl.mpr z))
    have smaller : ¬ Base S (B.erase i) := by
      intro he
      have le := hmin _ ((mem _).mpr he)
      rw [Finset.card_erase_of_mem ib] at le
      have := Finset.card_pos.mpr (show B.Nonempty from ⟨i, ib⟩)
      omega
    unfold Base at smaller
    push Not at smaller
    obtain ⟨h, hh, fh, z, hz, moved⟩ := smaller
    have sep : ∀ j, j ≠ i → g j = j ∨ h j = j := by
      intro j ji
      by_cases jb : j ∈ B
      · exact Or.inr (fh j (Finset.mem_erase.mpr ⟨ji, jb⟩))
      · exact Or.inl (fg j (Finset.mem_compl.mpr jb))
    have hi : h (g.symm i) = g.symm i := by
      have ne : g.symm i ≠ i := fun e => gi (by simpa [e] using g.apply_symm_apply i)
      exact (sep _ ne).resolve_left (fun e => ne (e.symm.trans (g.apply_symm_apply i)))
    have col (x : Cube n) (hx : x ∈ S) : x i = x (h i) := by
      have eq := congrFun (commuteOnCode hd hg hh i sep x hx) (g.symm i)
      simpa only [Function.comp_apply, hi, Equiv.apply_symm_apply] using eq
    -- Correct a possible exchange of identical columns before using minimality.
    let p := h.trans (Equiv.swap i (h i))
    have same (x : Cube n) (hx : x ∈ S) : x ∘ p = x ∘ h := by
      funext j
      change x (Equiv.swap i (h i) (h j)) = x (h j)
      rw [Equiv.swap_apply_def]
      split_ifs with a b
      · rw [a, col x hx]
      · rw [b, col x hx]
      · rfl
    have gp : Good S p := by
      intro x hx
      rw [same x hx]
      exact hh x hx
    have fp : ∀ j ∈ B, p j = j := by
      intro j jb
      change Equiv.swap i (h i) (h j) = j
      by_cases ji : j = i
      · subst j
        simp
      have hj := fh j (Finset.mem_erase.mpr ⟨ji, jb⟩)
      have jne : j ≠ h i := fun e => ji (h.injective (hj.trans e))
      rw [hj, Equiv.swap_apply_def, if_neg ji, if_neg jne]
    exact (moved ((same z hz).symm.trans (base p gp fp z hz))).elim
  have le := hmin _ ((mem _).mpr other)
  rw [Finset.card_compl, Fintype.card_fin] at le
  omega

lemma count (hd : S.Pairwise (fun x y => 5 ≤ hammingDist x y)) :
    Nat.card (CodeAut S) ≤ 2 ^ n * n ^ (n / 2) := by
  classical
  obtain ⟨B, base, size⟩ := smallBase hd
  choose p b spec using (fun e : CodeAut S => e.property)
  let key : CodeAut S → Cube n × (↥B → Fin n) :=
    fun e => (b e, fun i => (p e).symm i.val)
  have inj : Function.Injective key := by
    intro e f eq
    have bits : b e = b f := congrArg Prod.fst eq
    let r := (p f).symm.trans (p e)
    have fixr : ∀ j ∈ B, r j = j := by
      intro j hj
      have a : (p e).symm j = (p f).symm j :=
        congrFun (congrArg Prod.snd eq) (⟨j,hj⟩ : ↥B)
      change p e ((p f).symm j) = j
      rw [← a, Equiv.apply_symm_apply]
    have act (x : S) : (f.val.symm (e.val x)).val = x.val ∘ r := by
      funext j
      have a := spec f (f.val.symm (e.val x)) ((p f).symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, spec e, bits] at a
      exact Bool.xor_left_inj.mp a.symm
    have gr : Good S r := by
      intro x hx
      rw [← show (f.val.symm (e.val ⟨x,hx⟩)).val = x ∘ r from act ⟨x,hx⟩]
      exact Subtype.property _
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply f.val.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext ((act x).trans (base r gr fixr _ x.property))
  apply (Nat.card_le_card_of_injective key inj).trans
  rw [Nat.card_prod, show Nat.card (Cube n) = 2 ^ n by simp [Cube],
    Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe]
  by_cases hn : n = 0
  · subst n
    have : B.card = 0 := by omega
    simp [this]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) size)

lemma estimate (hn : 1296 ≤ n) :
    (2 : ℝ) ^ n * (n : ℝ) ^ (n / 2) ≤
      (n.factorial : ℝ) / (n : ℝ) ^ ((1 / 4 : ℝ) * n) := by
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0 : ℝ) < n := by linarith
  have six : (6 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have a : (6 : ℝ) ^ 4 ≤ n := by norm_num; exact_mod_cast hn
    have b := Real.rpow_le_rpow (by norm_num) a (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast_mul (by norm_num)] at b
    norm_num at b
    exact b
  have h1 : Real.exp n * 2 ^ n ≤ (n : ℝ) ^ ((1 / 4 : ℝ) * n) := by
    rw [Real.rpow_mul_natCast pos.le]
    have ex : Real.exp n = Real.exp 1 ^ n := by simpa using Real.exp_nat_mul 1 n
    rw [ex]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  have h2 : (n : ℝ) ^ (n / 2) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show n / 2 * 2 ≤ n by omega)
  have fac := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp n pos.le n)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (Real.exp_pos (n : ℝ))
  rw [← mul_assoc, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)) ?_
  rw [← Real.rpow_add pos, ← Real.rpow_add pos,
    show (1 / 4 : ℝ) * n + n / 2 + 1 / 4 * n = n by ring, Real.rpow_natCast]
  exact fac

end CodeBound

theorem OMA.solution : type_of% @OMA.S_mo_109635_c2.main := by
  refine ⟨1 / 4, by norm_num, 1296, ?_⟩
  intro n hn S hd
  apply le_trans _ (CodeBound.estimate hn)
  exact_mod_cast CodeBound.count hd
