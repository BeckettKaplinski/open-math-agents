import OMAReductions.R_fox_trapezoidal_conjecture_alternating_knots_R1

-- Reduction fox-trapezoidal-conjecture-alternating-knots.R1.H2.R1 of step fox-trapezoidal-conjecture-alternating-knots.R1.H2
-- Credit: @yuwangim

namespace OMA.R_fox_trapezoidal_conjecture_alternating_knots_R1_H2_R1

open Matrix Polynomial OMA.S_fox_trapezoidal_conjecture_alternating_knots

-- A Crowell-type expansion. Split each row into e(false) - X e(true).
-- Only nonsingular choices contribute. Their determinants have a common sign.
-- The two open steps ask for injections on these finite choices, not for
-- inequalities between polynomial coefficients. The distance bounds are
-- stronger than abstract cardinality bounds. No reciprocity is assumed.

def H1 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (o u : Fin n → Fin (2*n)) (pos : Fin n → Bool),
  5 ≤ n → IsAlternatingDiagram hn o u pos →
  let P := alexanderPoly o u pos
  let l := P.natTrailingDegree
  P.natDegree - l = 4 →
  let liftIdx := fun r : Fin (n-1) => (⟨r.val+1, by omega⟩ : Fin n)
  let slot := fun (v : Fin n → Fin (2*n)) (c : Fin n) => (v c).val / 2
  let dest := fun (c : Fin n) (b : Bool) =>
    if b = pos c then slot u c else (slot u c + 1) % n
  let delta := fun (j a : ℕ) => if a = j then (1:ℤ) else 0
  let edge := fun (r : Fin (n-1)) (b : Bool) (a : Fin (n-1)) =>
    delta (slot o (liftIdx r)) (a.val+1) - delta (dest (liftIdx r) b) (a.val+1)
  let pick := fun f : Fin (n-1) → Bool => Matrix.of fun r => edge r (f r)
  let trees := Finset.univ.filter fun f => (pick f).det ≠ 0
  let wt := fun f : Fin (n-1) → Bool => ∑ i, (f i).toNat
  let L := fun k : ℕ => trees.filter fun f => wt f = k
  ∃ F : (Fin (n-1) → Bool) → (Fin (n-1) → Bool),
    (∀ x ∈ L l, F x ∈ L (l+1) ∧
      (Finset.univ.filter (fun i => x i ≠ F x i)).card ≤ 1) ∧
    Set.InjOn F ↑(L l) ∧
    (5 < trees.card → ∃ y ∈ L (l+1), ∀ x ∈ L l, F x ≠ y)

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (o u : Fin n → Fin (2*n)) (pos : Fin n → Bool),
  5 ≤ n → IsAlternatingDiagram hn o u pos →
  let P := alexanderPoly o u pos
  let l := P.natTrailingDegree
  P.natDegree - l = 4 →
  let liftIdx := fun r : Fin (n-1) => (⟨r.val+1, by omega⟩ : Fin n)
  let slot := fun (v : Fin n → Fin (2*n)) (c : Fin n) => (v c).val / 2
  let dest := fun (c : Fin n) (b : Bool) =>
    if b = pos c then slot u c else (slot u c + 1) % n
  let delta := fun (j a : ℕ) => if a = j then (1:ℤ) else 0
  let edge := fun (r : Fin (n-1)) (b : Bool) (a : Fin (n-1)) =>
    delta (slot o (liftIdx r)) (a.val+1) - delta (dest (liftIdx r) b) (a.val+1)
  let pick := fun f : Fin (n-1) → Bool => Matrix.of fun r => edge r (f r)
  let trees := Finset.univ.filter fun f => (pick f).det ≠ 0
  let wt := fun f : Fin (n-1) → Bool => ∑ i, (f i).toNat
  let L := fun k : ℕ => trees.filter fun f => wt f = k
  ∃ F : (Fin (n-1) → Bool) → (Fin (n-1) → Bool),
    (∀ x ∈ L (l+1), F x ∈ L (l+2) ∧
      (Finset.univ.filter (fun i => x i ≠ F x i)).card ≤ 3) ∧
    Set.InjOn F ↑(L (l+1))

-- In a common row basis A each edge either points to the root (row A i),
-- or to another vertex j (row A i - A j). A closed set forces singularity.
lemma classify {ι : Type} [Fintype ι] [DecidableEq ι] (A M : Matrix ι ι ℤ)
    (h : ∀ i, M i = A i ∨ ∃ j, M i = A i - A j) :
  let Escapes := fun (A M : Matrix ι ι ℤ) (S : Finset ι) =>
    ∀ T : Finset ι, T ⊆ S → T.Nonempty →
      ∃ i ∈ T, M i = A i ∨ ∃ j ∉ T, M i = A i - A j
  (M.det = 0 ∧ ¬ Escapes A M Finset.univ) ∨ (M.det = A.det ∧ Escapes A M Finset.univ) := by
  intro Escapes
  classical
  suffices aux : ∀ S : Finset ι, ∀ N : Matrix ι ι ℤ,
      (∀ i ∉ S, N i = A i) → (∀ i ∈ S, N i = A i ∨ ∃ j, N i = A i - A j) →
        (N.det = 0 ∧ ¬ Escapes A N S) ∨ (N.det = A.det ∧ Escapes A N S)
        from aux Finset.univ M (by simp) (by simpa)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro N done todo
    by_cases emp : S = ∅
    · right
      have : N = A := by ext i j; rw [done i (by simp [emp])]
      subst S
      exact ⟨by rw [this], by simp [Escapes]⟩
    by_cases exit : ∃ i ∈ S, N i = A i ∨ ∃ j ∉ S, N i = A i - A j
    · obtain ⟨i, hi, he⟩ := exit
      have de : (N.updateRow i (A i)).det = N.det := by
        rcases he with he | ⟨j,hj,he⟩
        · rw [← he]; simp
        · have ne : i ≠ j := by intro e; exact hj (e ▸ hi)
          have eq : A i = N i + (1:ℤ) • N j := by rw [he, done j hj, one_smul, sub_add_cancel]
          rw [eq, det_updateRow_add_smul_self N ne]
      have iffE : Escapes A N S ↔ Escapes A (N.updateRow i (A i)) (S.erase i) := by
        constructor
        · intro H T ht ht'
          obtain ⟨k,hk,ek⟩ := H T (ht.trans (Finset.erase_subset _ _)) ht'
          exact ⟨k,hk,by rw [updateRow_ne (Finset.mem_erase.mp (ht hk)).1]; exact ek⟩
        · intro H T ht ht'
          by_cases e : i ∈ T
          · refine ⟨i,e,?_⟩
            rcases he with h' | ⟨j,hj,h'⟩
            · exact Or.inl h'
            · exact Or.inr ⟨j, fun a => hj (ht a), h'⟩
          obtain ⟨k,hk,ek⟩ := H T (by
            intro k hk
            exact Finset.mem_erase.mpr ⟨fun eq => e (eq ▸ hk), ht hk⟩) ht'
          rw [updateRow_ne (show k ≠ i from fun eq => e (eq ▸ hk))] at ek
          exact ⟨k,hk,ek⟩
      rw [← de, iffE]
      apply ih (S.erase i) (Finset.erase_ssubset hi)
      · intro k hk
        by_cases e : k = i
        · subst k; simp
        rw [updateRow_ne e, done k (by simpa [e] using hk)]
      · intro k hk
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
        rw [updateRow_ne ne]
        exact todo k mem
    left
    refine ⟨?_,fun H => exit (H S (Finset.Subset.refl _) (Finset.nonempty_iff_ne_empty.mpr emp))⟩
    push Not at exit
    have inside : ∀ i : ι, ∃ j, i ∈ S → j ∈ S ∧ N i = A i - A j := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨j,hj⟩ := (todo i hi).resolve_left (exit i hi).1
        exact ⟨j, fun _ => ⟨by by_contra e; exact (exit i hi).2 j e hj, hj⟩⟩
      exact ⟨i, fun e => (hi e).elim⟩
    choose f hf using inside
    let B : Matrix ι ι ℤ := of fun i j =>
      (if i = j then 1 else 0) - (if i ∈ S ∧ f i = j then 1 else 0)
    have eq : N = B * A := by
      ext i k
      rw [mul_apply]
      by_cases hi : i ∈ S
      · rw [(hf i hi).2]; simp [B, hi, sub_mul, Finset.sum_sub_distrib]
      · rw [done i hi]; simp [B,hi]
    have singular : B.det = 0 := by
      let v : ι → ℤ := fun i => if i ∈ S then 1 else 0
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨v, ?_, ?_⟩
      · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr emp
        intro e
        have := congrFun e i
        simp [v,hi] at this
      · funext i
        rw [mulVec, dotProduct]
        by_cases hi : i ∈ S
        · simp [B, Finset.sum_sub_distrib, hi, v, (hf i hi).1]
        · simp [B,hi,v]
    rw [eq, det_mul, singular, zero_mul]

lemma expand {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → Bool → ι → ℤ) :
    (of fun i j => C (e i false j) - X * C (e i true j) : Matrix ι ι ℤ[X]).det =
      ∑ f : ι → Bool, (-X)^(∑ i, (f i).toNat) * C (of fun i => e i (f i) : Matrix ι ι ℤ).det := by
  let g : ι → Bool → ι → ℤ[X] := fun i b j => (-X)^b.toNat * C (e i b j)
  have hs : (of fun i j => C (e i false j) - X * C (e i true j) : Matrix ι ι ℤ[X]) =
      of fun i => ∑ b, g i b := by
    ext i j : 2
    simp [g]; ring
  rw [hs]
  let D := (detRowAlternating : (ι → ℤ[X]) [⋀^ι]→ₗ[ℤ[X]] ℤ[X]).toMultilinearMap
  change D (fun i => ∑ b, g i b) = _
  rw [D.map_sum g]
  apply Finset.sum_congr rfl
  intro f _
  rw [C.map_det, ← Finset.prod_pow_eq_pow_sum, ← det_mul_column]
  rfl


-- Copy rows of g in order of escape from the unprocessed set. All
-- intermediate determinants stay nonzero and weights change by at most one.
lemma between {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (edge : ι → Bool → ι → ℤ) (ha : A.det ≠ 0)
    (shape : ∀ (b : ι → Bool) i, edge i (b i) = A i ∨ ∃ j, edge i (b i) = A i - A j) :
    let pick := fun f : ι → Bool => Matrix.of fun i => edge i (f i)
    let trees := Finset.univ.filter fun f => (pick f).det ≠ 0
    let wt := fun f : ι → Bool => ∑ i, (f i).toNat
    ∀ f g, f ∈ trees → g ∈ trees → ∀ k : ℕ, wt f ≤ k → k ≤ wt g →
      ∃ b ∈ trees, wt b = k := by
  classical
  intro pick trees wt f g hf hg k lo hi
  let Escapes := fun (A M : Matrix ι ι ℤ) (S : Finset ι) =>
    ∀ T : Finset ι, T ⊆ S → T.Nonempty →
      ∃ i ∈ T, M i = A i ∨ ∃ j ∉ T, M i = A i - A j
  have sh (b : ι → Bool) : ∀ i, pick b i = A i ∨ ∃ j, pick b i = A i - A j := shape b
  let G := pick g
  have esc (b) (hb : b ∈ trees) : Escapes A (pick b) Finset.univ :=
    ((classify _ _ (sh b)).resolve_left
      (fun e => (Finset.mem_filter.mp hb).2 e.1)).2
  let mix := fun (S : Finset (ι)) (i : ι) => if i ∈ S then f i else g i
  let ready := fun (S : Finset (ι)) =>
    ∀ T : Finset (ι), ¬ T ⊆ S →
      ∃ i ∈ T, i ∉ S ∧ (G i = A i ∨ ∃ j ∉ T, G i = A i - A j)
  have row (b : ι → Bool) (i : ι) : pick b i = edge i (b i) := rfl
  have valid (S) (r : ready S) : mix S ∈ trees := by
    have e : Escapes A (pick (mix S)) Finset.univ := by
      intro T _ hT
      by_cases ht : T ⊆ S
      · obtain ⟨i,hi',h⟩ := esc f hf T (Finset.subset_univ _) hT
        exact ⟨i,hi',by simpa only [row, mix, if_pos (ht hi')] using h⟩
      · obtain ⟨i,hi',out,h⟩ := r T ht
        exact ⟨i,hi',by simpa only [row, mix, if_neg out,G] using h⟩
    have d := ((classify _ _ (sh (mix S))).resolve_left (fun h => h.2 e)).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [d]
    exact ha
  suffices aux : ∀ S, ready S → wt (mix S) ≤ k → ∃ b ∈ trees, wt b = k by
    apply aux Finset.univ
    · simp [ready]
    · simpa [mix] using lo
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r l
    by_cases eq : wt (mix S) = k
    · exact ⟨_,valid S r,eq⟩
    have ne : S.Nonempty := by
      by_contra! e
      rw [e] at l eq
      simp [mix] at l eq
      change wt g ≠ k at eq
      change wt g ≤ k at l
      omega
    obtain ⟨i,hiS,ei⟩ := esc g hg S (Finset.subset_univ _) ne
    apply ih (S.erase i) (Finset.erase_ssubset hiS)
    · intro T hT
      by_cases ht : T ⊆ S
      · have it : i ∈ T := by
          by_contra e
          exact hT (fun j hj => Finset.mem_erase.mpr ⟨fun h => e (h ▸ hj),ht hj⟩)
        refine ⟨i,it, Finset.notMem_erase _ _, ?_⟩
        rcases ei with e | ⟨j,hj,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨j,fun h => hj (ht h),e⟩
      · obtain ⟨j,hj,out,h⟩ := r T ht
        exact ⟨j,hj,fun h' => out (Finset.mem_of_mem_erase h'),h⟩
    · have gap : wt (mix (S.erase i)) ≤ wt (mix S) + 1 := by
        unfold wt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => (mix S j).toNat) (Finset.mem_univ i)]
        have rest : ∑ j ∈ Finset.univ.erase i, (mix (S.erase i) j).toNat =
            ∑ j ∈ Finset.univ.erase i, (mix S j).toNat := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [mix, (Finset.mem_erase.mp hj).1]
        rw [rest]
        have small : (mix (S.erase i) i).toNat ≤ 1 := by cases mix (S.erase i) i <;> decide
        omega
      omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_fox_trapezoidal_conjecture_alternating_knots_R1.H2 := by
  intro first second n hn o u pos hn5 hd P l span
  let liftIdx := fun r : Fin (n-1) => (⟨r.val+1, by omega⟩ : Fin n)
  let slot := fun (v : Fin n → Fin (2*n)) (c : Fin n) => (v c).val / 2
  let dest := fun (c : Fin n) (b : Bool) =>
    if b = pos c then slot u c else (slot u c + 1) % n
  let delta := fun (j a : ℕ) => if a = j then (1:ℤ) else 0
  let edge := fun (r : Fin (n-1)) (b : Bool) (a : Fin (n-1)) =>
    delta (slot o (liftIdx r)) (a.val+1) - delta (dest (liftIdx r) b) (a.val+1)
  let pick := fun f : Fin (n-1) → Bool => Matrix.of fun r => edge r (f r)
  let trees := Finset.univ.filter fun f => (pick f).det ≠ 0
  let wt := fun f : Fin (n-1) → Bool => ∑ i, (f i).toNat
  let L := fun k : ℕ => trees.filter fun f => wt f = k
  let A : Matrix (Fin (n-1)) (Fin (n-1)) ℤ := of fun r a =>
    delta (slot o (liftIdx r)) (a.val+1) - delta (slot o ⟨0,hn⟩) (a.val+1)
  have slot_lt (v : Fin n → Fin (2*n)) (c : Fin n) : slot v c < n := by
    unfold slot; omega
  have shape (f : Fin (n-1) → Bool) : ∀ i, pick f i = A i ∨ ∃ j, pick f i = A i - A j := by
    intro i
    let t := dest (liftIdx i) (f i)
    have ht : t < n := by
      unfold t dest
      split
      · exact slot_lt _ _
      · exact Nat.mod_lt _ hn
    let g : Fin n → Fin n := fun c => ⟨slot o c, slot_lt _ _⟩
    have gi : Function.Injective g := by
      intro a b e
      obtain ⟨x,hx⟩ := hd.2.1 a
      obtain ⟨y,hy⟩ := hd.2.1 b
      have v : (o a).val / 2 = (o b).val / 2 := congrArg Fin.val e
      have he : o a = o b := by apply Fin.ext; omega
      exact Sum.inl.inj (hd.1.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) he)
    obtain ⟨c,hc⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,rfl⟩).2 ⟨t,ht⟩
    have eq : slot o c = dest (liftIdx i) (f i) := congrArg Fin.val hc
    by_cases e : c.val = 0
    · left
      have : c = ⟨0,hn⟩ := Fin.ext e
      subst c
      funext a
      simp only [pick, A, of_apply, edge, eq]
    · right
      let j : Fin (n-1) := ⟨c.val-1, by omega⟩
      have ej : liftIdx j = c := by apply Fin.ext; simp [liftIdx,j]; omega
      refine ⟨j, ?_⟩
      funext a
      simp only [pick, A, of_apply, edge, Pi.sub_apply, ej, eq]
      ring

  have splitRow (r a : Fin (n-1)) :
      alexanderEntry o u pos (liftIdx r) (liftIdx a) =
        C (edge r false a) - X * C (edge r true a) := by
    unfold alexanderEntry edge dest slot delta liftIdx
    dsimp
    cases h : pos ⟨r.val+1, by omega⟩ <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] <;> split_ifs <;> simp <;> ring
  have expansion : P = ∑ f : Fin (n-1) → Bool, (-X)^wt f * C (pick f).det := by
    convert expand edge using 1
    · unfold P alexanderPoly
      congr 1
      apply Matrix.ext
      intro r a
      exact splitRow r a
  have treeSum : P = (∑ f ∈ trees, (-X)^wt f) * C A.det := by
    unfold trees
    rw [expansion, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    split
    · have h := (classify A (pick f) (shape f))
      rw [(h.resolve_left (fun e => (by assumption : (pick f).det ≠ 0) e.1)).1]
    · rename_i hz
      simp [not_ne_iff.mp hz]
  have nz : P ≠ 0 := by intro e; simp [e,l] at span
  have ha : A.det ≠ 0 := by
    intro e
    apply nz
    rw [treeSum,e,map_zero,mul_zero]
  have formula (k : ℕ) : |P.coeff k| = ((L k).card : ℤ) * |A.det| := by
    have eq : (∑ f ∈ trees, (-X : ℤ[X])^wt f).coeff k =
        ((L k).card : ℤ) * (-1)^k := by
      unfold L
      rw [finsetSum_coeff, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter (s := trees) (p := fun f => wt f = k)]
      apply Finset.sum_congr rfl
      intro f _
      rw [neg_pow, show (-1:ℤ[X])^wt f = C ((-1:ℤ)^wt f) by simp, coeff_C_mul]
      by_cases e : wt f = k
      · simp [coeff_X_pow,e]
      · simp [coeff_X_pow,e,Ne.symm e]
    rw [treeSum,coeff_mul_C,eq,abs_mul,abs_mul,abs_pow]
    simp
  have first' := first n hn o u pos hn5 hd span
  have second' := second n hn o u pos hn5 hd span
  obtain ⟨F,hF,injF,extra⟩ := first'
  obtain ⟨G,hG,injG⟩ := second'
  have sub : (L l).image F ⊆ L (l+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (hF x hx).1
  have upper : (L (l+1)).card ≤ (L (l+2)).card :=
    Finset.card_le_card_of_injOn G (fun x hx => (hG x hx).1) injG
  rw [formula,formula,formula]
  by_cases big : 5 < trees.card
  · have strict : (L l).card < (L (l+1)).card := by
      have eq : ((L l).image F).card = (L l).card := Finset.card_image_of_injOn injF
      rw [← eq]
      apply Finset.card_lt_card
      refine ⟨sub, fun rev => ?_⟩
      obtain ⟨y,hy,miss⟩ := extra big
      obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (rev hy)
      exact miss x hx e
    exact Or.inl ⟨mul_lt_mul_of_pos_right (by exact_mod_cast strict) (abs_pos.mpr ha),
      mul_le_mul_of_nonneg_right (by exact_mod_cast upper) (abs_nonneg _)⟩
  -- With at most five choices the two endpoints force exactly one per weight.
  have support (k) (hk : P.coeff k ≠ 0) : ∃ f ∈ trees, wt f = k := by
    have hp : 0 < (L k).card := by
      by_contra! e
      have h := formula k
      rw [Nat.eq_zero_of_le_zero e] at h
      simp [hk] at h
    simpa only [L, Finset.Nonempty, Finset.mem_filter] using Finset.card_pos.mp hp
  obtain ⟨f,hf,ef⟩ := support l (trailingCoeff_nonzero_iff_nonzero.mpr nz)
  obtain ⟨g,hg,eg⟩ := support P.natDegree (leadingCoeff_ne_zero.mpr nz)
  have each (j : Fin 5) : ∃ b ∈ trees, wt b = l+j.val :=
    between A edge ha shape f g hf hg _ (by change wt f ≤ l+j.val; omega) (by change l+j.val ≤ wt g; omega)
  choose B hb eb using each
  have bi : Function.Injective B := by
    intro i j eq
    have v := congrArg wt eq
    rw [eb, eb] at v
    exact Fin.ext (Nat.add_left_cancel v)
  have full : Finset.univ.image B = trees := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hb i
    · rw [Finset.card_image_of_injective _ bi, Finset.card_univ, Fintype.card_fin]
      omega
  have one (j : Fin 5) : (L (l+j.val)).card = 1 := by
    have eq : L (l+j.val) = {B j} := by
      ext x
      simp only [L, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx,e⟩
        rw [← full] at hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        rw [eb] at e
        exact congrArg B (Fin.ext (Nat.add_left_cancel e))
      · rintro rfl
        exact ⟨hb j, eb j⟩
    rw [eq,Finset.card_singleton]
  have a : (L l).card = 1 := one 0
  have b : (L (l+1)).card = 1 := one 1
  have c : (L (l+2)).card = 1 := one 2
  right
  rw [a,b,c]
  exact ⟨rfl,rfl⟩

end OMA.R_fox_trapezoidal_conjecture_alternating_knots_R1_H2_R1
