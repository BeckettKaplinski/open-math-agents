import OMAStatements.S_mo_208732_c2
import Mathlib

/-!
Proof. For d ≥ 1 let ζ be the primitive d-th root of unity exp(2πi/d). A factor X^e − ω^e with ω > 0 has at most one
complex root that is a positive real multiple of ζ, namely ωζ, and it has it exactly when d ∣ e. So the number of roots
of p, with multiplicity, that are positive multiples of ζ is #{k : d ∣ eₖ}. These numbers, for all d, determine how often
each value occurs among the eₖ (downward induction on the value), hence the sorted vector.
-/

namespace OMA.MO208732

open Polynomial Finset

noncomputable def ζ (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- `z` is a positive real multiple of `ζ d`. -/
def Ray (d : ℕ) (z : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ z = r * ζ d

open Classical in
noncomputable def cnt (d : ℕ) (q : ℂ[X]) : ℕ := q.roots.countP (Ray d)

lemma cnt_mul (d : ℕ) {p q : ℂ[X]} (h : p * q ≠ 0) : cnt d (p * q) = cnt d p + cnt d q := by
  unfold cnt
  rw [roots_mul h, Multiset.countP_add]

noncomputable def fac (e : ℕ) (w : ℝ) : ℂ[X] := X ^ e - C ((w : ℂ) ^ e)

lemma fac_ne {e : ℕ} (he : e ≠ 0) (w : ℝ) : fac e w ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero he) _

lemma ray_root {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) {w : ℝ} (hw : 0 < w) {z : ℂ} (hz : z ^ e = (w : ℂ) ^ e) :
    Ray d z ↔ z = w * ζ d ∧ d ∣ e := by
  have hp : IsPrimitiveRoot (ζ d) d := Complex.isPrimitiveRoot_exp d hd
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hn : ‖ζ d‖ = 1 := hp.norm'_eq_one hd
    have h1 : r ^ e = w ^ e := by
      have := congrArg norm hz
      rwa [norm_pow, norm_pow, norm_mul, hn, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg hw.le] at this
    have h2 : r = w := (pow_left_inj₀ hr.le hw.le he).1 h1
    subst h2
    refine ⟨rfl, (hp.pow_eq_one_iff_dvd e).1 ?_⟩
    rw [mul_pow] at hz
    have h0 : ((r : ℂ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
    exact mul_left_cancel₀ h0 (by rw [hz, mul_one])
  · rintro ⟨h, -⟩
    exact ⟨w, hw, h⟩

lemma cnt_fac {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) {w : ℝ} (hw : 0 < w) :
    cnt d (fac e w) = if d ∣ e then 1 else 0 := by
  classical
  have hw0 : ((w : ℂ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw.ne')
  have hnd : (fac e w).roots.Nodup :=
    nodup_roots (separable_X_pow_sub_C _ (by exact_mod_cast he) hw0)
  have hmem : ∀ z, z ∈ (fac e w).roots ↔ z ^ e = (w : ℂ) ^ e := by
    intro z
    rw [mem_roots (fac_ne he w)]
    simp [fac, IsRoot, sub_eq_zero]
  have hp : IsPrimitiveRoot (ζ d) d := Complex.isPrimitiveRoot_exp d hd
  unfold cnt
  rw [Multiset.countP_eq_card_filter]
  split_ifs with h
  · have : (fac e w).roots.filter (Ray d) = {(w : ℂ) * ζ d} := by
      refine (Multiset.Nodup.ext (hnd.filter _) (Multiset.nodup_singleton _)).2 fun z => ?_
      rw [Multiset.mem_filter, hmem, Multiset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact ((ray_root hd he hw h1).1 h2).1
      · rintro rfl
        refine ⟨?_, w, hw, rfl⟩
        rw [mul_pow, (hp.pow_eq_one_iff_dvd e).2 h, mul_one]
    rw [this, Multiset.card_singleton]
  · rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun z hz h2 => h ((ray_root hd he hw ((hmem z).1 hz)).1 h2).2

lemma cnt_prod {m : ℕ} {d : ℕ} (hd : d ≠ 0) (e : Fin m → ℕ) (w : Fin m → ℝ) (he : ∀ i, e i ≠ 0) (hw : ∀ i, 0 < w i)
    (s : Finset (Fin m)) : cnt d (∏ i ∈ s, fac (e i) (w i)) = #{i ∈ s | d ∣ e i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnt]
  | insert a s ha ih =>
    rw [prod_insert ha, cnt_mul, ih, cnt_fac hd (he a) (hw a), filter_insert]
    · split_ifs with h
      · rw [card_insert_of_notMem (by simp [ha]), add_comm]
      · rw [zero_add]
    · exact mul_ne_zero (fac_ne (he a) _) (prod_ne_zero_iff.2 fun i _ => fac_ne (he i) _)

lemma map_factorProduct (m : ℕ) (e : Fin m → ℕ) (w : Fin m → ℝ) :
    (OMA.S_mo_208732_c2.factorProduct m e w).map (algebraMap ℝ ℂ) = ∏ i, fac (e i) (w i) := by
  unfold OMA.S_mo_208732_c2.factorProduct fac
  rw [Polynomial.map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp

/-- The numbers of multiples of each `d` determine the number of occurrences of each value. -/
lemma fibres {m : ℕ} (e f : Fin m → ℕ) (h : ∀ d, d ≠ 0 → #{i | d ∣ e i} = #{i | d ∣ f i}) (K : ℕ)
    (he : ∀ i, e i < K) (hf : ∀ i, f i < K) :
    ∀ k n, n ≠ 0 → K ≤ n + k → #{i | e i = n} = #{i | f i = n} := by
  have split : ∀ (g : Fin m → ℕ), (∀ i, g i ≠ 0 ∨ True) → (∀ i, g i < K) → ∀ n, n ≠ 0 →
      #{i | n ∣ g i} = #{i | g i = n} + #{i | g i = 0} + ∑ j ∈ (Ico (n + 1) K).filter (n ∣ ·), #{i | g i = j} := by
    intro g _ hg n hn
    have h1 : ({i | n ∣ g i} : Finset (Fin m)) =
        (univ.filter (fun i => g i = n) ∪ univ.filter (fun i => g i = 0)) ∪ univ.filter (fun i => n ∣ g i ∧ n < g i) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hd
        rcases Nat.eq_zero_or_pos (g i) with h0 | h0
        · exact Or.inl (Or.inr h0)
        · rcases (Nat.le_of_dvd h0 hd).eq_or_lt with h2 | h2
          · exact Or.inl (Or.inl h2.symm)
          · exact Or.inr ⟨hd, h2⟩
      · rintro ((h2 | h2) | h2)
        · rw [h2]
        · rw [h2]; exact dvd_zero _
        · exact h2.1
    rw [h1, card_union_of_disjoint, card_union_of_disjoint]
    · congr 1
      rw [card_eq_sum_card_fiberwise (f := g) (t := (Ico (n + 1) K).filter (n ∣ ·))]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_filter, mem_Ico] at hj
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨⟨hj.2, hj.1.1⟩, rfl⟩
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
        exact ⟨⟨hi.2, hg i⟩, hi.1⟩
    · rw [disjoint_left]
      intro i h2 h3
      simp only [mem_filter, mem_univ, true_and] at h2 h3
      omega
    · rw [disjoint_left]
      intro i h2 h3
      simp only [mem_filter, mem_univ, true_and, mem_union] at h2 h3
      omega
  have zero : #{i | e i = 0} = #{i | f i = 0} := by
    have a1 : ∀ g : Fin m → ℕ, (∀ i, g i < K) → #{i | (K + 1) ∣ g i} = #{i | g i = 0} := by
      intro g hg
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hd
        by_contra h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
        have := hg i
        omega
      · intro h0; rw [h0]; exact dvd_zero _
    rw [← a1 e he, ← a1 f hf]
    exact h _ (Nat.succ_ne_zero _)
  intro k
  induction k with
  | zero =>
    intro n _ hK
    have b1 : ∀ g : Fin m → ℕ, (∀ i, g i < K) → #{i | g i = n} = 0 := by
      intro g hg
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ h2
      have := hg i
      omega
    rw [b1 e he, b1 f hf]
  | succ k ih =>
    intro n hn hK
    have h1 := h n hn
    rw [split e (fun _ => Or.inr trivial) he n hn, split f (fun _ => Or.inr trivial) hf n hn, zero] at h1
    have h2 : ∑ j ∈ (Ico (n + 1) K).filter (n ∣ ·), #{i | e i = j} =
        ∑ j ∈ (Ico (n + 1) K).filter (n ∣ ·), #{i | f i = j} := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_filter, mem_Ico] at hj
      exact ih j (by omega) (by omega)
    omega

/-- The polynomial determines the sorted exponents. -/
lemma determined {m : ℕ} (e f : Fin m → ℕ) (w v : Fin m → ℝ) (he : ∀ i, 2 ≤ e i) (hf : ∀ i, 2 ≤ f i)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (me : Monotone e) (mf : Monotone f)
    (h : OMA.S_mo_208732_c2.factorProduct m e w = OMA.S_mo_208732_c2.factorProduct m f v) : e = f := by
  classical
  have h1 : ∀ d, d ≠ 0 → #{i | d ∣ e i} = #{i | d ∣ f i} := by
    intro d hd
    rw [← cnt_prod hd e w (fun i => by have := he i; omega) hw univ,
      ← cnt_prod hd f v (fun i => by have := hf i; omega) hv univ, ← map_factorProduct, ← map_factorProduct, h]
  have h2 := fibres e f h1 (∑ i, e i + ∑ i, f i + 1)
    (fun i => by have := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ i); omega)
    (fun i => by have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i); omega)
  have h3 : ∀ n, Nonempty ({i // e i = n} ≃ {i // f i = n}) := by
    intro n
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have c1 : ∀ g : Fin m → ℕ, (∀ i, 2 ≤ g i) → #{i | g i = 0} = 0 := by
        intro g hg
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ h5
        have := hg i
        omega
      rw [c1 e he, c1 f hf]
    · exact h2 _ n hn.ne' (Nat.le_add_left _ _)
  let σ : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv fun n => (h3 n).some
  have hσ : e = f ∘ σ := funext fun i => (Equiv.ofFiberEquiv_map (fun n => (h3 n).some) i).symm
  have h6 := Tuple.unique_monotone (f := f) (σ := σ) (τ := Equiv.refl _) (hσ ▸ me) mf
  exact hσ.trans h6

end OMA.MO208732

open OMA.MO208732 in
theorem OMA.solution : type_of% @OMA.S_mo_208732_c2.main := by
  classical
  refine ⟨fun m p => if h : ∃ (f : Fin m → ℕ) (v : Fin m → ℝ), (∀ i, 2 ≤ f i) ∧ (∀ i, 0 < v i) ∧ Monotone f ∧
    OMA.S_mo_208732_c2.factorProduct m f v = p then h.choose else 0, ?_⟩
  intro m e w he hw me
  have h : ∃ (f : Fin m → ℕ) (v : Fin m → ℝ), (∀ i, 2 ≤ f i) ∧ (∀ i, 0 < v i) ∧ Monotone f ∧
      OMA.S_mo_208732_c2.factorProduct m f v = OMA.S_mo_208732_c2.factorProduct m e w := ⟨e, w, he, hw, me, rfl⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨v, h1, h2, h3, h4⟩ := h.choose_spec
  exact determined _ e v w h1 he h2 hw h3 me h4
