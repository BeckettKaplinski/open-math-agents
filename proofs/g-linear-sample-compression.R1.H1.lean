import OMAReductions.R_g_linear_sample_compression_R1

/-!
Proof of `OMA.R_g_linear_sample_compression_R1.H1`:
1. A concept class of VC-dimension `0` contains at most one function, so it is `0`-compressible
   by returning the empty sample and empty side-information list.
2. Any concept class contained in a finite set `F` of cardinality at most `2 ^ k` is
   `k`-compressible by encoding an index in `F.toList` using `k` Boolean bits.
3. Sample compressibility is monotone in the size bound `k`.
-/

open OMA.S_g_linear_sample_compression

namespace OMA.P_g_linear_sample_compression_R1_H1

private def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 = 1) :: toBits k (n / 2)

private def fromBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * fromBits bs

private lemma length_toBits (k n : ℕ) : (toBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toBits, ih]

private lemma fromBits_toBits (k n : ℕ) (hn : n < 2 ^ k) : fromBits (toBits k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    simp only [toBits, fromBits]
    omega
  | succ k ih =>
    simp only [toBits, fromBits]
    rw [ih (n / 2) (by rw [Nat.pow_succ] at hn; omega)]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega

private lemma vc_zero (X : Type) (H : Set (X → Bool))
    (hvc : ∀ A : Finset X, shatters H A → A.card ≤ 0) : compressible H 0 := by
  classical
  by_cases hne : H.Nonempty
  · obtain ⟨h0, hh0⟩ := hne
    have huniq : ∀ h ∈ H, h = h0 := by
      intro h hh
      by_contra hne'
      have hx : ∃ x : X, h x ≠ h0 x := by
        by_contra hall
        push Not at hall
        exact hne' (funext hall)
      obtain ⟨x, hx⟩ := hx
      have hsh : shatters H {x} := by
        intro b
        by_cases hb : b x = h0 x
        · refine ⟨h0, hh0, fun y hy => ?_⟩
          simp only [Finset.mem_singleton] at hy
          subst hy
          exact hb.symm
        · refine ⟨h, hh, fun y hy => ?_⟩
          simp only [Finset.mem_singleton] at hy
          subst hy
          cases hby : b y <;> cases h0y : h0 y <;> cases hhy : h y <;> simp_all
      have hcard := hvc {x} hsh
      simp at hcard
    refine ⟨fun _ => (∅, []), fun _ _ => h0, fun S hS => ?_⟩
    obtain ⟨h, hh, hag⟩ := hS
    refine ⟨Finset.empty_subset _, by simp, ?_⟩
    rw [← huniq h hh]
    exact hag
  · refine ⟨fun _ => (∅, []), fun _ _ _ => false, fun S hS => ?_⟩
    obtain ⟨h, hh, -⟩ := hS
    exact False.elim (hne ⟨h, hh⟩)

private lemma finite_compressible (X : Type) (H : Set (X → Bool)) (k : Nat)
    (F : Finset (X → Bool)) (hsub : ∀ h ∈ H, h ∈ F) (hcard : F.card ≤ 2 ^ k) :
    compressible H k := by
  classical
  let L : List (X → Bool) := F.toList
  have hlen : L.length ≤ 2 ^ k := by simpa [L] using hcard
  let fallback : X → Bool := fun _ => false
  let encode : Sample X → Sample X × List Bool := fun S =>
    if hex : ∃ i : ℕ, i < L.length ∧ agrees (L.getD i fallback) S then
      (∅, toBits k (Classical.choose hex))
    else
      (∅, toBits k 0)
  let decode : Sample X → List Bool → X → Bool := fun _ bits =>
    L.getD (fromBits bits) fallback
  refine ⟨encode, decode, fun S hS => ?_⟩
  obtain ⟨h, hh, hag⟩ := hS
  have hmemL : h ∈ L := Finset.mem_toList.mpr (hsub h hh)
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmemL
  have hex : ∃ j : ℕ, j < L.length ∧ agrees (L.getD j fallback) S := by
    refine ⟨i, hi, ?_⟩
    have hgetD : L.getD i fallback = L[i] := by simp [List.getD, hi]
    rw [hgetD, hget]
    exact hag
  simp only [encode, decode, hex, ↓reduceDIte]
  refine ⟨Finset.empty_subset _, by simp [length_toBits], ?_⟩
  have hspec := Classical.choose_spec hex
  have hlt : Classical.choose hex < 2 ^ k := lt_of_lt_of_le hspec.1 hlen
  rw [fromBits_toBits k _ hlt]
  exact hspec.2

private lemma compressible_mono (X : Type) (H : Set (X → Bool)) (k₁ k₂ : Nat)
    (hle : k₁ ≤ k₂) (hc : compressible H k₁) : compressible H k₂ := by
  obtain ⟨enc, dec, h⟩ := hc
  refine ⟨enc, dec, fun S hS => ?_⟩
  obtain ⟨hs, hsz, hag⟩ := h S hS
  exact ⟨hs, hsz.trans hle, hag⟩

end OMA.P_g_linear_sample_compression_R1_H1

theorem OMA.solution : OMA.R_g_linear_sample_compression_R1.H1 :=
  ⟨OMA.P_g_linear_sample_compression_R1_H1.vc_zero,
   OMA.P_g_linear_sample_compression_R1_H1.finite_compressible,
   OMA.P_g_linear_sample_compression_R1_H1.compressible_mono⟩
