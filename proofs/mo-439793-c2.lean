import OMAStatements.S_mo_439793_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_439793_c2

theorem valid_iff (F : Type) [Field F] (m : ℕ) (A : Matrix (Fin m) (Fin 1) F) :
    (∀ e : Fin 1 ↪ Fin 1, LinearIndependent F (fun i => A.col (e i))) ↔ A ≠ 0 := by
  constructor
  · intro h hA
    have := linearIndependent_unique_iff.1 (h (Function.Embedding.refl _))
    apply this
    subst hA
    ext i
    simp
  · intro hA e
    rw [linearIndependent_unique_iff]
    intro h0
    apply hA
    ext i j
    have := congrFun h0 i
    have hj : j = e default := Subsingleton.elim _ _
    subst hj
    simpa using this

theorem valid_infinite (F : Type) [Field F] [Infinite F] (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hne : Nonempty (Valid F m n k)) : Infinite (Valid F m n k) := by
  classical
  by_cases he : Nonempty (Fin k ↪ Fin n)
  · obtain ⟨e⟩ := he
    obtain ⟨A, hA⟩ := hne
    have hA0 : A ≠ 0 := by
      intro h
      have := (hA e).ne_zero ⟨0, hk⟩
      apply this
      subst h
      ext i
      simp
    have hinf : Set.Infinite {c : F | c ≠ 0} :=
      (Set.infinite_univ.diff (Set.finite_singleton 0)).mono (by intro x hx; simpa using hx)
    haveI := hinf.to_subtype
    refine Infinite.of_injective (β := {c : F | c ≠ 0})
      (fun c => ⟨c.1 • A, fun e' => ?_⟩) ?_
    · have h := (hA e').units_smul (fun _ => Units.mk0 c.1 c.2)
      convert h using 1
      funext i
      ext j
      simp [Matrix.col, Units.smul_def]
    · intro c c' hcc
      have : c.1 • A = c'.1 • A := congrArg Subtype.val hcc
      exact Subtype.ext (smul_left_injective F hA0 this)
  · refine Infinite.of_injective (β := F)
      (fun c => ⟨fun _ _ => c, fun e => (he ⟨e⟩).elim⟩) ?_
    intro c c' hcc
    have := congrArg (fun A : Valid F m n k => A.1 ⟨0, hm⟩ ⟨0, hn⟩) hcc
    simpa using this

theorem no_uniform_pmf {α : Type} [Infinite α] (μ : PMF α) (h : ∀ a b, μ a = μ b) : False := by
  have h1 := μ.tsum_coe
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  have h2 : ∑' x, μ x = ∑' _ : α, μ a := tsum_congr fun x => h x a
  rw [h2] at h1
  by_cases h0 : μ a = 0
  · simp [h0] at h1
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at h1
    simp at h1

end OMA_Helpers

open OMA.S_mo_439793_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_439793_c2.main := by
  intro F _
  refine ⟨?_, ?_⟩
  · rintro ⟨b, s, C, d, M, hb, hS⟩
    by_cases hF : Infinite F
    · have hne : Nonempty (Valid F 1 1 1) :=
        ⟨⟨fun _ _ => 1, (OMA_Helpers.valid_iff F 1 _).2 (by
          intro h; have := congrFun (congrFun h 0) 0; simp at this)⟩⟩
      obtain ⟨out, -, count, hc, hcount⟩ := hS 1 1 1 one_pos one_pos one_pos hne
      have hinf := OMA_Helpers.valid_infinite F 1 1 1 one_pos one_pos one_pos hne
      have hsurj : Function.Surjective out := fun A => by
        have := hcount A ▸ hc
        obtain ⟨⟨⟨r, hr⟩⟩, _⟩ := Nat.card_pos_iff.1 this
        exact ⟨r, hr⟩
      have := Finite.of_surjective out hsurj
      exact not_finite (Valid F 1 1 1)
    · rw [not_infinite_iff_finite] at hF
      classical
      haveI := Fintype.ofFinite F
      set q := Fintype.card F with hq
      have hq2 : 1 < q := Fintype.one_lt_card
      obtain ⟨r, hr1, hrp⟩ := Nat.exists_infinite_primes (b * q + 1)
      have hbr : b < r := by nlinarith
      have hqr : q < r := by nlinarith
      have hr2 := hrp.two_le
      have hne : Nonempty (Valid F (r-1) 1 1) :=
        ⟨⟨fun _ _ => 1, (OMA_Helpers.valid_iff F (r-1) _).2 (by
          intro h; have := congrFun (congrFun h ⟨0, by omega⟩) 0; simp at this)⟩⟩
      have hS' := hS (r-1) 1 1 (by omega) one_pos one_pos hne
      generalize C * (r - 1 + 1 + 1 + 1) ^ d = t at hS'
      obtain ⟨out, -, count, hc, hcount⟩ := hS'
      have hsurj : Function.Surjective out := fun A => by
        have := hcount A ▸ hc
        obtain ⟨⟨⟨r, hr⟩⟩, _⟩ := Nat.card_pos_iff.1 this
        exact ⟨r, hr⟩
      haveI := Finite.of_surjective out hsurj
      haveI := Fintype.ofFinite (Valid F (r-1) 1 1)
      have hcard : b ^ t = Fintype.card (Valid F (r-1) 1 1) * count := by
        have e := Equiv.sigmaFiberEquiv out
        have h1 : Nat.card (Fin t → Fin b) = b ^ t := by simp [Nat.card_eq_fintype_card]
        rw [← h1, ← Nat.card_congr e, Nat.card_sigma]
        simp only [hcount]
        simp
      have hV : Fintype.card (Valid F (r-1) 1 1) = q ^ (r-1) - 1 := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (OMA_Helpers.valid_iff F (r-1)))]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        rw [Fintype.card_eq_nat_card]
        simp only [Matrix]
        rw [Nat.card_fun, Nat.card_fun]
        simp [q, Nat.card_eq_fintype_card]
      have hdvd : r ∣ q ^ (r-1) - 1 := by
        haveI := Fact.mk hrp
        rw [← ZMod.natCast_eq_zero_iff]
        have hq0 : (q : ZMod r) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast
        rw [ZMod.pow_card_sub_one_eq_one hq0, sub_self]
      have : r ∣ b ^ t := by rw [hcard, hV]; exact Dvd.dvd.mul_right hdvd _
      have := Nat.le_of_dvd hb (hrp.dvd_of_dvd_pow this)
      omega
  · intro hF m n k hm hn hk hne ⟨μ, hμ⟩
    haveI := OMA_Helpers.valid_infinite F m n k hm hn hk hne
    exact OMA_Helpers.no_uniform_pmf μ hμ
