import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! The cyclic Dumbbell(4) case of the bipartite Cayley graph split, proved in the abelianization. -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Subcase H2: (b̄ = ā⁻¹ ∨ b̄ = ā²) and ord(ā) >= 6 in the abelianization A = Q ⧸ commutator Q.
-- Constructs an 11-vertex Dumbbell(4) (l = 2, θ = false) directly in the bipartite Cayley graph on Bool × A.

open scoped Classical commutatorElement

namespace Erdos64BipartiteH2

private def u0 : Bool → Bool × Fin 6
  | false => (false, 1)
  | true  => (false, 4)

private def w0 : Fin 3 → ℕ → Bool × Fin 6
  | 0, 0 => (false, 1)
  | 0, 1 => (true,  2)
  | 0, 2 => (false, 2)
  | 0, 3 => (true,  3)
  | 0, _ => (false, 4)
  | 1, 0 => (false, 1)
  | 1, 1 => (true,  1)
  | 1, 2 => (false, 0)
  | 1, 3 => (true,  0)
  | 1, _ => (false, 1)
  | 2, 0 => (false, 4)
  | 2, 1 => (true,  4)
  | 2, 2 => (false, 5)
  | 2, 3 => (true,  5)
  | 2, _ => (false, 4)

private def dir0 (u v : Bool × Fin 6) : Bool :=
  u.1 == false && v.1 == true &&
    (v.2.val == u.2.val || v.2.val == u.2.val + 1 || u.2.val == v.2.val + 1)

private def adj0 (u v : Bool × Fin 6) : Bool :=
  dir0 u v || dir0 v u

private lemma u0_inj : Function.Injective u0 := by
  intro a b h; cases a <;> cases b <;> simp [u0] at h ⊢

private lemma w0_start : ∀ e : Fin 3, w0 e 0 = u0 (![false, false, true] e) := by decide
private lemma w0_end : ∀ e : Fin 3, w0 e 4 = u0 (![true, false, true] e) := by decide
private lemma w0_adj : ∀ (e : Fin 3) (i : Fin 4), adj0 (w0 e i.val) (w0 e (i.val + 1)) = true := by decide
private lemma w0_ne_u0 : ∀ (e : Fin 3) (i : Fin 4), 0 < i.val → ∀ c : Bool, w0 e i.val ≠ u0 c := by decide
private lemma w0_inj : ∀ (e : Fin 3) (i : Fin 4), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 4), 0 < j.val → w0 e i.val = w0 d j.val → e = d ∧ i = j := by decide

end Erdos64BipartiteH2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro Q _ _ a b _ _ _ _ _ hy hx6
  let A := Q ⧸ commutator Q
  let _instF : Fintype A := Fintype.ofFinite A
  let q : Q →* A := QuotientGroup.mk' (commutator Q)
  set x : A := q a
  set y : A := q b
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective (commutator Q)
  have hpow_inj : ∀ i1 i2 : Fin 6, x ^ i1.val = x ^ i2.val → i1 = i2 := by
    intro i1 i2 hxi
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
  let G := SimpleGraph.fromRel (fun u v : Bool × A =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x * u.2 ∨ v.2 = y * u.2))
  have hadj_0 : ∀ g : A, G.Adj (false, g) (true, g) := fun g =>
    ⟨by simp, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
  have hadj_x : ∀ g : A, G.Adj (false, g) (true, x * g) := fun g =>
    ⟨by simp, Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩⟩
  have hadj_y : ∀ g : A, G.Adj (false, g) (true, y * g) := fun g =>
    ⟨by simp, Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩⟩
  rcases hy with hy_inv | hy_sq
  · let ψ : Bool × Fin 6 → Bool × A := fun p => (p.1, x ^ p.2.val)
    have hψ : Function.Injective ψ := by
      rintro ⟨s1, i1⟩ ⟨s2, i2⟩ h
      have hs : s1 = s2 := congrArg Prod.fst h
      have hi : i1 = i2 := hpow_inj i1 i2 (congrArg Prod.snd h)
      subst hs; subst hi; rfl
    have hdir : ∀ u v : Bool × Fin 6, Erdos64BipartiteH2.dir0 u v = true → G.Adj (ψ u) (ψ v) := by
      rintro ⟨s1, i1⟩ ⟨s2, i2⟩ h
      simp only [Erdos64BipartiteH2.dir0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hs1, hs2⟩, (h0 | h1) | h2⟩
      · subst hs1; subst hs2; dsimp only [ψ]; rw [h0]; exact hadj_0 _
      · subst hs1; subst hs2; dsimp only [ψ]; rw [h1, pow_succ']; exact hadj_x _
      · subst hs1; subst hs2; dsimp only [ψ]
        have hstep : x ^ i2.val = y * x ^ i1.val := by
          rw [hy_inv, h2, pow_succ', inv_mul_cancel_left]
        rw [hstep]; exact hadj_y _
    have hψ_adj : ∀ u v : Bool × Fin 6, Erdos64BipartiteH2.adj0 u v = true → G.Adj (ψ u) (ψ v) := by
      intro u v h
      simp only [Erdos64BipartiteH2.adj0, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact hdir u v h1
      · exact (hdir v u h2).symm
    refine ⟨A, inferInstance, _instF, q, 2, false,
      fun c => ψ (Erdos64BipartiteH2.u0 c),
      fun e i => ψ (Erdos64BipartiteH2.w0 e i),
      hsurj, by omega, by omega, by intro _; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hψ.comp Erdos64BipartiteH2.u0_inj
    · intro e; exact congrArg ψ (Erdos64BipartiteH2.w0_start e)
    · intro e; exact congrArg ψ (Erdos64BipartiteH2.w0_end e)
    · intro e i hi; exact hψ_adj _ _ (Erdos64BipartiteH2.w0_adj e ⟨i, hi⟩)
    · intro e i hi1 hi2 c h; exact Erdos64BipartiteH2.w0_ne_u0 e ⟨i, hi2⟩ hi1 c (hψ h)
    · intro e i hi1 hi2 d j hj1 hj2 h
      have ⟨he, hij⟩ := Erdos64BipartiteH2.w0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hψ h)
      exact ⟨he, congrArg Fin.val hij⟩
  · let ψ : Bool × Fin 6 → Bool × A := fun p =>
      if p.1 then (true, x ^ (p.2.val + 1)) else (false, x ^ p.2.val)
    have hψ : Function.Injective ψ := by
      rintro ⟨s1, i1⟩ ⟨s2, i2⟩ h
      cases s1 <;> cases s2 <;> simp only [ψ, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      · exact Prod.ext rfl (hpow_inj i1 i2 h.2)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · have h2 := h.2
        rw [pow_succ', pow_succ'] at h2
        exact Prod.ext rfl (hpow_inj i1 i2 (mul_left_cancel h2))
    have hdir : ∀ u v : Bool × Fin 6, Erdos64BipartiteH2.dir0 u v = true → G.Adj (ψ u) (ψ v) := by
      rintro ⟨s1, i1⟩ ⟨s2, i2⟩ h
      simp only [Erdos64BipartiteH2.dir0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hs1, hs2⟩, (h0 | h1) | h2⟩
      · subst hs1; subst hs2; dsimp only [ψ]; rw [h0, pow_succ']; exact hadj_x _
      · subst hs1; subst hs2; dsimp only [ψ]
        have hstep : x ^ (i2.val + 1) = y * x ^ i1.val := by
          rw [hy_sq, h1, show i1.val + 1 + 1 = 2 + i1.val by omega, pow_add]
        rw [hstep]; exact hadj_y _
      · subst hs1; subst hs2; dsimp only [ψ]; rw [h2]; exact hadj_0 _
    have hψ_adj : ∀ u v : Bool × Fin 6, Erdos64BipartiteH2.adj0 u v = true → G.Adj (ψ u) (ψ v) := by
      intro u v h
      simp only [Erdos64BipartiteH2.adj0, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact hdir u v h1
      · exact (hdir v u h2).symm
    refine ⟨A, inferInstance, _instF, q, 2, false,
      fun c => ψ (Erdos64BipartiteH2.u0 c),
      fun e i => ψ (Erdos64BipartiteH2.w0 e i),
      hsurj, by omega, by omega, by intro _; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hψ.comp Erdos64BipartiteH2.u0_inj
    · intro e; exact congrArg ψ (Erdos64BipartiteH2.w0_start e)
    · intro e; exact congrArg ψ (Erdos64BipartiteH2.w0_end e)
    · intro e i hi; exact hψ_adj _ _ (Erdos64BipartiteH2.w0_adj e ⟨i, hi⟩)
    · intro e i hi1 hi2 c h; exact Erdos64BipartiteH2.w0_ne_u0 e ⟨i, hi2⟩ hi1 c (hψ h)
    · intro e i hi1 hi2 d j hj1 hj2 h
      have ⟨he, hij⟩ := Erdos64BipartiteH2.w0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hψ h)
      exact ⟨he, congrArg Fin.val hij⟩
