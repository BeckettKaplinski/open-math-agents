import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- A faithful Sylow action bounds the whole automorphism group.
-- No exclusion of alternating groups is needed.

namespace SmallOuter

open Subgroup MulAction

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

/-- A nontrivial Sylow orbit detects both the inner action and every automorphism. -/
lemma bound_by_orbit {p : ℕ} [Fact p.Prime] (h : 1 < Nat.card (Sylow p G)) :
    (MulAut.conj : G →* MulAut G).range.index * Nat.card G ≤
      (Nat.card (Sylow p G)).factorial := by
  classical
  have : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp h
  let ρ := MulAction.toPermHom (MulAut G) (Sylow p G)
  let φ : G →* Equiv.Perm (Sylow p G) := ρ.comp MulAut.conj
  have hφ : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff φ).mp
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right ?_
    intro htop
    obtain ⟨P, Q, hne⟩ := exists_pair_ne (Sylow p G)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    have he : φ g = 1 := MonoidHom.mem_ker.mp (htop ▸ mem_top g)
    have hf : g • P = P := DFunLike.congr_fun he P
    exact hne (hf.symm.trans hg)
  have hρ : Function.Injective ρ := by
    intro a b hab
    ext x
    apply hφ
    have equiv (e : MulAut G) : φ (e x) = ρ e * φ x * (ρ e)⁻¹ := by
      have hc : MulAut.conj (e x) = e * MulAut.conj x * e⁻¹ := by
        ext y
        change e x * y * (e x)⁻¹ = e (x * e⁻¹ y * x⁻¹)
        simp
      change ρ (MulAut.conj (e x)) = _
      rw [hc, map_mul, map_mul, map_inv]
      rfl
    rw [equiv a, equiv b, hab]
  have hi : Function.Injective (MulAut.conj : G →* MulAut G) :=
    fun _ _ he => hφ (congrArg ρ he)
  have hc := Nat.card_congr (MonoidHom.ofInjective hi).toEquiv
  have hb := Nat.card_le_card_of_injective ρ hρ
  rw [Nat.card_perm] at hb
  rw [hc, Subgroup.index_mul_card]
  exact hb

end SmallOuter

namespace SmallOuter

private def suitable (n p : ℕ) : Bool :=
  decide (p.Prime ∧ p ∣ n) &&
    (List.range (n+1)).all fun d =>
      decide (1 < d → d ∣ n → d % p = 1 → d.factorial ≤ n*n)

private def primes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma table :
    (List.range 101).all (fun n =>
      (n == 0 || n % 2 != 0 || n == 56) || primes.any (suitable n)) = true := by
  decide +kernel

lemma choose_prime (n : ℕ) (hn : 0 < n) (hl : n ≤ 100) (he : Even n)
    (h56 : n ≠ 56) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      ∀ d : ℕ, 1 < d → d ∣ n → d % p = 1 → d.factorial ≤ n*n := by
  have ht := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
  have he' := Nat.even_iff.mp he
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, he', ne_eq, not_true_eq_false,
    hn.ne', h56, or_self, false_or] at ht
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  unfold suitable at hp
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  refine ⟨p, hp.1.1, hp.1.2, ?_⟩
  intro d hd hdn hm
  have hd' := Nat.le_of_dvd hn hdn
  exact of_decide_eq_true (hp.2 d (List.mem_range.mpr (by omega))) hd hdn hm

end SmallOuter
namespace SmallOuter

open Subgroup MulAction
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/81ce7838233aa1076d0f801aa910f34d0279a8ec/proofs/mo-501537.R1.H2.R1.H1.R1.H1.lean#L67-L80 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/81ce7838233aa1076d0f801aa910f34d0279a8ec/proofs/mo-501537.R1.H2.R1.H1.R1.H1.lean#L168-L190 (via LTS Wiki)
lemma count {p : ℕ} [hp : Fact p.Prime] (hnc : ¬ IsMulCommutative G) (hd : p ∣ Nat.card G) :
    1 < Nat.card (Sylow p G) ∧ Nat.card (Sylow p G) ∣ Nat.card G ∧
      Nat.card (Sylow p G) % p = 1 := by
  classical
  let P : Sylow p G := Classical.arbitrary _
  refine ⟨?_, P.card_dvd_index.trans (Subgroup.index_dvd_card _), ?_⟩
  · by_contra! hle
    have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hle
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G)
        (Sylow.normal_of_subsingleton P) with hbot | htop
    · exact P.ne_bot_of_dvd_card hd hbot
    have hcard : Nat.card G = p ^ (Nat.card G).factorization p := by
      rw [← P.card_eq_multiplicity, htop, Subgroup.card_top]
    have hlt : ⊥ < Subgroup.center G := (IsPGroup.of_card hcard).bot_lt_center
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance
        with hbot | htop
    · exact hlt.ne' hbot
    refine hnc ⟨⟨fun a b => ?_⟩⟩
    exact Subgroup.mem_center_iff.mp (show b ∈ Subgroup.center G from htop ▸ mem_top b) a
  · have hm := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.out.one_lt] at hm

/-- At order 56 the Sylow 7-subgroup would be self-normalizing, so Burnside
transfer supplies a proper nontrivial normal complement. -/
lemma exclude56 (hnc : ¬ IsMulCommutative G) (h56 : Nat.card G = 56) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨h1, hd, hm⟩ := count (p := 7) hnc (by rw [h56]; decide)
  let P : Sylow 7 G := Classical.arbitrary _
  have hc : Nat.card (P : Subgroup G) = 7 := by
    rw [P.card_eq_multiplicity, h56]
    change 7 ^ (Nat.factorization (7 * 8) 7) = 7
    rw [Nat.factorization_mul_apply_of_coprime (by decide : Nat.Coprime 7 8),
        Nat.Prime.factorization_self (by decide : Nat.Prime 7),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 8), Nat.add_zero, pow_one]
  have hi := (P : Subgroup G).index_mul_card
  rw [hc, h56] at hi
  have hl := Nat.le_of_dvd (show 0 < (P : Subgroup G).index by omega) P.card_dvd_index
  have hs : Nat.card (Sylow 7 G) = 8 := by omega
  have hn := (normalizer (P : Set G)).index_mul_card
  rw [← P.card_eq_index_normalizer, hs, h56] at hn
  have heq : (P : Subgroup G) = normalizer (P : Set G) :=
    Subgroup.eq_of_le_of_card_ge le_normalizer (by omega)
  have : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hc
  have hcom : normalizer (P : Set G) ≤ centralizer (P : Set G) :=
    heq ▸ (P : Subgroup G).le_centralizer
  have hker := (MonoidHom.ker_transferSylow_isComplement' P hcom).symm.index_eq_card
  rw [hc] at hker
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MonoidHom.transferSylow P hcom).ker
      inferInstance with h | h
  · rw [h, index_bot, h56] at hker
    contradiction
  · rw [h, index_top] at hker
    contradiction

end SmallOuter

namespace SmallOuter

/-- Even the alternating case satisfies the same outer automorphism bound. -/
theorem outer_index_le_card {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hl : Nat.card G ≤ 100) (hnc : ¬ IsMulCommutative G) (he : Even (Nat.card G)) :
    (MulAut.conj : G →* MulAut G).range.index ≤ Nat.card G := by
  have hn : 0 < Nat.card G := Nat.card_pos
  obtain ⟨p, hp, hd, hb⟩ := choose_prime _ hn hl he (exclude56 hnc)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2, h3⟩ := count hnc hd
  exact Nat.le_of_mul_le_mul_right ((bound_by_orbit h1).trans (hb _ h1 h2 h3)) hn

end SmallOuter

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro S _ _ _ hl hnc he _
  exact SmallOuter.outer_index_le_card hl hnc he
