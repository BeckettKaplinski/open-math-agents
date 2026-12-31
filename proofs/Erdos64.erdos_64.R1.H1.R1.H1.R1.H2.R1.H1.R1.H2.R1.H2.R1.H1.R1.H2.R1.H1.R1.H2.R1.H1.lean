import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! The symmetric Dumbbell(16) case of the bipartite Cayley graph split; the edge relation is unchanged when the two generators are exchanged. -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- Subcase H1: ord(ā) >= 10 and b̄ ∉ ⟨ā⟩ in the abelianization A = Q ⧸ commutator Q.
-- Also covers ord(b̄) >= 10 and ā ∉ ⟨b̄⟩ with the same witness, since the edges are symmetric in a and b.
-- Constructs a 47-vertex Dumbbell(16) (l = 4, θ = false) directly in the bipartite Cayley graph on Bool × A.

open scoped Classical commutatorElement

namespace Erdos64BipartiteH1

private def u0 : Bool → Bool × Fin 10 × Fin 3
  | false => (false, 2, 0)
  | true  => (false, 7, 0)

private def w0 : Fin 3 → ℕ → Bool × Fin 10 × Fin 3
  | 0, 0 => (false, 2, 0)
  | 0, 1 => (true, 3, 0)
  | 0, 2 => (false, 3, 0)
  | 0, 3 => (true, 4, 0)
  | 0, 4 => (false, 4, 0)
  | 0, 5 => (true, 5, 0)
  | 0, 6 => (false, 5, 0)
  | 0, 7 => (true, 5, 1)
  | 0, 8 => (false, 4, 1)
  | 0, 9 => (true, 4, 2)
  | 0, 10 => (false, 4, 2)
  | 0, 11 => (true, 5, 2)
  | 0, 12 => (false, 5, 1)
  | 0, 13 => (true, 6, 1)
  | 0, 14 => (false, 6, 0)
  | 0, 15 => (true, 7, 0)
  | 0, _ => (false, 7, 0)
  | 1, 0 => (false, 2, 0)
  | 1, 1 => (true, 2, 0)
  | 1, 2 => (false, 1, 0)
  | 1, 3 => (true, 1, 1)
  | 1, 4 => (false, 0, 1)
  | 1, 5 => (true, 0, 2)
  | 1, 6 => (false, 0, 2)
  | 1, 7 => (true, 1, 2)
  | 1, 8 => (false, 1, 2)
  | 1, 9 => (true, 2, 2)
  | 1, 10 => (false, 2, 2)
  | 1, 11 => (true, 3, 2)
  | 1, 12 => (false, 3, 1)
  | 1, 13 => (true, 3, 1)
  | 1, 14 => (false, 2, 1)
  | 1, 15 => (true, 2, 1)
  | 1, _ => (false, 2, 0)
  | 2, 0 => (false, 7, 0)
  | 2, 1 => (true, 8, 0)
  | 2, 2 => (false, 8, 0)
  | 2, 3 => (true, 9, 0)
  | 2, 4 => (false, 9, 0)
  | 2, 5 => (true, 9, 1)
  | 2, 6 => (false, 9, 1)
  | 2, 7 => (true, 9, 2)
  | 2, 8 => (false, 8, 2)
  | 2, 9 => (true, 8, 2)
  | 2, 10 => (false, 7, 2)
  | 2, 11 => (true, 7, 2)
  | 2, 12 => (false, 6, 2)
  | 2, 13 => (true, 6, 2)
  | 2, 14 => (false, 6, 1)
  | 2, 15 => (true, 7, 1)
  | 2, _ => (false, 7, 0)

private def dir0 (u v : Bool × Fin 10 × Fin 3) : Bool :=
  u.1 == false && v.1 == true &&
    ((v.2 == u.2) ||
     (v.2.2 == u.2.2 && v.2.1.val == u.2.1.val + 1) ||
     (v.2.1 == u.2.1 && v.2.2.val == u.2.2.val + 1))

private def adj0 (u v : Bool × Fin 10 × Fin 3) : Bool :=
  dir0 u v || dir0 v u

private lemma u0_inj : Function.Injective u0 := by
  intro a b h; cases a <;> cases b <;> simp [u0] at h ⊢

private lemma w0_start : ∀ e : Fin 3, w0 e 0 = u0 (![false, false, true] e) := by decide
private lemma w0_end : ∀ e : Fin 3, w0 e 16 = u0 (![true, false, true] e) := by decide
private lemma w0_adj : ∀ (e : Fin 3) (i : Fin 16), adj0 (w0 e i.val) (w0 e (i.val + 1)) = true := by decide
private lemma w0_ne_u0 : ∀ (e : Fin 3) (i : Fin 16), 0 < i.val → ∀ c : Bool, w0 e i.val ≠ u0 c := by decide
private lemma w0_inj : ∀ (e : Fin 3) (i : Fin 16), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 16), 0 < j.val → w0 e i.val = w0 d j.val → e = d ∧ i = j := by decide

end Erdos64BipartiteH1

private abbrev Erdos64BipartiteH1.Goal (Q : Type) [Group Q] (a b : Q) : Prop :=
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

private theorem Erdos64BipartiteH1.symm
    (Q : Type) [Group Q] (a b : Q)
    (h : Erdos64BipartiteH1.Goal Q b a) : Erdos64BipartiteH1.Goal Q a b := by
  obtain ⟨A, instG, instF, f, l, θ, U, W, hsurj, hl1, hl4, hθ,
    hU, hstart, hend, hadj, hWU, hWW⟩ := h
  have hrel : ∀ u v : Bool × A,
      (u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f b * u.2 ∨ v.2 = f a * u.2)) →
      (u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2)) := by
    rintro u v ⟨hu, hv, he⟩
    rcases he with he | he | he
    · exact ⟨hu, hv, Or.inl he⟩
    · exact ⟨hu, hv, Or.inr (Or.inr he)⟩
    · exact ⟨hu, hv, Or.inr (Or.inl he)⟩
  refine ⟨A, instG, instF, f, l, θ, U, W, hsurj, hl1, hl4, hθ,
    hU, hstart, hend, ?_, hWU, hWW⟩
  intro e i hi
  rcases hadj e i hi with ⟨hne, he | he⟩
  · exact ⟨hne, Or.inl (hrel _ _ he)⟩
  · exact ⟨hne, Or.inr (hrel _ _ he)⟩

private theorem Erdos64BipartiteH1.dumbbell
    (Q : Type) [Group Q] [Fintype Q] (a b : Q)
    (hodd : Odd (Nat.card Q))
    (hx10 : 10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a))
    (hy : QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) :
    Erdos64BipartiteH1.Goal Q a b := by
  let A := Q ⧸ commutator Q
  let _instF : Fintype A := Fintype.ofFinite A
  let q : Q →* A := QuotientGroup.mk' (commutator Q)
  set x : A := q a
  set y : A := q b
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective (commutator Q)
  have hcomm : ∀ u v : A, u * v = v * u := by
    intro u v
    obtain ⟨g, rfl⟩ := hsurj u
    obtain ⟨h, rfl⟩ := hsurj v
    have hmem : g * h * g⁻¹ * h⁻¹ ∈ commutator Q := by
      change ⁅g, h⁆ ∈ commutator Q
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    have h1 : q (g * h * g⁻¹ * h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv] at h1
    apply eq_of_mul_inv_eq_one
    rw [mul_inv_rev, ← mul_assoc]
    exact h1
  have hcardA_dvd : Nat.card A ∣ Nat.card Q := by
    have hmul := Subgroup.card_mul_index (commutator Q)
    rw [Subgroup.index_eq_card] at hmul
    exact ⟨Nat.card (commutator Q), by rw [mul_comm]; exact hmul.symm⟩
  have hoddA : Odd (Nat.card A) := Odd.of_dvd_nat hodd hcardA_dvd
  have hodd_y : Odd (orderOf y) := Odd.of_dvd_nat hoddA (orderOf_dvd_natCard y)
  have hy2 : y ^ 2 ∉ Subgroup.zpowers x := by
    intro hy2_mem
    obtain ⟨m, hm⟩ := hodd_y
    have hpow : (y ^ 2) ^ (m + 1) ∈ Subgroup.zpowers x := Subgroup.pow_mem _ hy2_mem (m + 1)
    have heq : (y ^ 2) ^ (m + 1) = y := by
      rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, ← hm, pow_orderOf_eq_one, one_mul]
    rw [heq] at hpow
    exact hy hpow
  let φ : Bool × Fin 10 × Fin 3 → Bool × A := fun p => (p.1, x ^ p.2.1.val * y ^ p.2.2.val)
  have hφ : Function.Injective φ := by
    rintro ⟨s1, i1, j1⟩ ⟨s2, i2, j2⟩ h
    have hs : s1 = s2 := congrArg Prod.fst h
    have hxy : x ^ i1.val * y ^ j1.val = x ^ i2.val * y ^ j2.val := congrArg Prod.snd h
    have hj : j1 = j2 := by
      by_contra hne
      have hval_ne : j1.val ≠ j2.val := fun hv => hne (Fin.ext hv)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hsub : j2.val = j1.val + (j2.val - j1.val) := by omega
        rw [hsub, pow_add] at hxy
        have hxy' : x ^ i1.val * y ^ j1.val = (y ^ (j2.val - j1.val) * x ^ i2.val) * y ^ j1.val := by
          calc x ^ i1.val * y ^ j1.val
              = x ^ i2.val * (y ^ j1.val * y ^ (j2.val - j1.val)) := hxy
            _ = x ^ i2.val * (y ^ (j2.val - j1.val) * y ^ j1.val) := by rw [hcomm (y ^ j1.val)]
            _ = (x ^ i2.val * y ^ (j2.val - j1.val)) * y ^ j1.val := by rw [mul_assoc]
            _ = (y ^ (j2.val - j1.val) * x ^ i2.val) * y ^ j1.val := by rw [hcomm (x ^ i2.val)]
        have hcan : x ^ i1.val = y ^ (j2.val - j1.val) * x ^ i2.val := mul_right_cancel hxy'
        have hyd : y ^ (j2.val - j1.val) = x ^ i1.val * (x ^ i2.val)⁻¹ := by
          rw [hcan, mul_inv_cancel_right]
        have hmem : y ^ (j2.val - j1.val) ∈ Subgroup.zpowers x := by
          rw [hyd]
          exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
        have hd : j2.val - j1.val = 1 ∨ j2.val - j1.val = 2 := by omega
        rcases hd with hd1 | hd2
        · rw [hd1, pow_one] at hmem; exact hy hmem
        · rw [hd2] at hmem; exact hy2 hmem
      · have hsub : j1.val = j2.val + (j1.val - j2.val) := by omega
        rw [hsub, pow_add] at hxy
        have hxy' : (y ^ (j1.val - j2.val) * x ^ i1.val) * y ^ j2.val = x ^ i2.val * y ^ j2.val := by
          calc (y ^ (j1.val - j2.val) * x ^ i1.val) * y ^ j2.val
              = (x ^ i1.val * y ^ (j1.val - j2.val)) * y ^ j2.val := by rw [hcomm (y ^ (j1.val - j2.val))]
            _ = x ^ i1.val * (y ^ (j1.val - j2.val) * y ^ j2.val) := by rw [mul_assoc]
            _ = x ^ i1.val * (y ^ j2.val * y ^ (j1.val - j2.val)) := by rw [hcomm (y ^ (j1.val - j2.val))]
            _ = x ^ i2.val * y ^ j2.val := hxy
        have hcan : y ^ (j1.val - j2.val) * x ^ i1.val = x ^ i2.val := mul_right_cancel hxy'
        have hyd : y ^ (j1.val - j2.val) = x ^ i2.val * (x ^ i1.val)⁻¹ := by
          rw [← hcan, mul_inv_cancel_right]
        have hmem : y ^ (j1.val - j2.val) ∈ Subgroup.zpowers x := by
          rw [hyd]
          exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
        have hd : j1.val - j2.val = 1 ∨ j1.val - j2.val = 2 := by omega
        rcases hd with hd1 | hd2
        · rw [hd1, pow_one] at hmem; exact hy hmem
        · rw [hd2] at hmem; exact hy2 hmem
    subst hs; subst hj
    have hxi : x ^ i1.val = x ^ i2.val := mul_right_cancel hxy
    have hi : i1 = i2 := by
      by_contra hne
      have hval_ne : i1.val ≠ i2.val := fun hv => hne (Fin.ext hv)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 : x ^ (i2.val - i1.val) = 1 := by
          have hsub : i2.val = i1.val + (i2.val - i1.val) := by omega
          rw [hsub, pow_add] at hxi
          exact mul_left_cancel (hxi.symm.trans (mul_one _).symm)
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h1 : x ^ (i1.val - i2.val) = 1 := by
          have hsub : i1.val = i2.val + (i1.val - i2.val) := by omega
          rw [hsub, pow_add] at hxi
          exact mul_left_cancel (hxi.trans (mul_one _).symm)
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    subst hi; rfl
  let G := SimpleGraph.fromRel (fun u v : Bool × A =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x * u.2 ∨ v.2 = y * u.2))
  have hadj_0 : ∀ g : A, G.Adj (false, g) (true, g) := fun g =>
    ⟨by simp, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
  have hadj_x : ∀ g : A, G.Adj (false, g) (true, x * g) := fun g =>
    ⟨by simp, Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩⟩
  have hadj_y : ∀ g : A, G.Adj (false, g) (true, y * g) := fun g =>
    ⟨by simp, Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩⟩
  have hstep_x : ∀ (i j : ℕ), x ^ (i + 1) * y ^ j = x * (x ^ i * y ^ j) := by
    intro i j; rw [pow_succ', mul_assoc]
  have hstep_y : ∀ (i j : ℕ), x ^ i * y ^ (j + 1) = y * (x ^ i * y ^ j) := by
    intro i j; rw [pow_succ', ← mul_assoc, hcomm (x ^ i) y, mul_assoc]
  have hdir : ∀ u v : Bool × Fin 10 × Fin 3, Erdos64BipartiteH1.dir0 u v = true → G.Adj (φ u) (φ v) := by
    rintro ⟨s1, i1, j1⟩ ⟨s2, i2, j2⟩ h
    simp only [Erdos64BipartiteH1.dir0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hs1, hs2⟩, (h0 | ⟨hj, hi⟩) | ⟨hi, hj⟩⟩
    · subst hs1; subst hs2
      have hi : i2 = i1 := congrArg Prod.fst h0
      have hj : j2 = j1 := congrArg Prod.snd h0
      subst hi; subst hj; exact hadj_0 _
    · subst hs1; subst hs2; subst hj; dsimp only [φ]; rw [hi, hstep_x]; exact hadj_x _
    · subst hs1; subst hs2; subst hi; dsimp only [φ]; rw [hj, hstep_y]; exact hadj_y _
  have hφ_adj : ∀ u v : Bool × Fin 10 × Fin 3, Erdos64BipartiteH1.adj0 u v = true → G.Adj (φ u) (φ v) := by
    intro u v h
    simp only [Erdos64BipartiteH1.adj0, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact hdir u v h1
    · exact (hdir v u h2).symm
  refine ⟨A, inferInstance, _instF, q, 4, false,
    fun c => φ (Erdos64BipartiteH1.u0 c),
    fun e i => φ (Erdos64BipartiteH1.w0 e i),
    hsurj, by omega, by omega, by intro _; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp Erdos64BipartiteH1.u0_inj
  · intro e; exact congrArg φ (Erdos64BipartiteH1.w0_start e)
  · intro e; exact congrArg φ (Erdos64BipartiteH1.w0_end e)
  · intro e i hi; exact hφ_adj _ _ (Erdos64BipartiteH1.w0_adj e ⟨i, hi⟩)
  · intro e i hi1 hi2 c h; exact Erdos64BipartiteH1.w0_ne_u0 e ⟨i, hi2⟩ hi1 c (hφ h)
  · intro e i hi1 hi2 d j hj1 hj2 h
    have ⟨he, hij⟩ := Erdos64BipartiteH1.w0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hφ h)
    exact ⟨he, congrArg Fin.val hij⟩

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro Q _ _ a b _ hodd _ _ _ hcase
  rcases hcase with ⟨hx10, hy⟩ | ⟨hy10, hx⟩
  · exact Erdos64BipartiteH1.dumbbell Q a b hodd hx10 hy
  · exact Erdos64BipartiteH1.symm Q a b (Erdos64BipartiteH1.dumbbell Q b a hodd hy10 hx)
