import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
/-!
A fixed order in the interval from 301 through 600 gives at most one
nonabelian simple isomorphism class. The count below proves this by
constructing an isomorphism of the representatives of any two classes.
The interval lemmas are from the earlier formalizations cited below.
-/

open CategoryTheory

namespace MidOrder

def Classes (s : ℕ) :=
  {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}

theorem count (s : ℕ)
    (unique : ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
      [IsSimpleGroup G] [IsSimpleGroup H], ¬ IsMulCommutative G →
      ¬ IsMulCommutative H → Nat.card G = s → Nat.card H = s → Nonempty (G ≃* H)) :
    Nat.card (Classes s) ≤ 1 := by
  classical
  have h : Subsingleton (Classes s) := by
    constructor
    intro x y
    let A := x.val.property.choose
    let B := y.val.property.choose
    have hx : Nat.card A = s := x.val.property.choose_spec.1
    have hy : Nat.card B = s := y.val.property.choose_spec.1
    have : IsSimpleGroup A := x.property.1
    have : IsSimpleGroup B := y.property.1
    obtain ⟨e⟩ := unique A B x.property.2 y.property.2 hx hy
    apply Subtype.ext
    apply Subtype.ext
    refine x.val.property.choose_spec.2.symm.trans (Eq.trans ?_ y.val.property.choose_spec.2)
    apply Quotient.sound
    change Nonempty (A ≅ B)
    exact ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
             inv := FiniteGrp.ofHom e.symm.toMonoidHom
             hom_inv_id := by ext a; exact e.symm_apply_apply a
             inv_hom_id := by ext b; exact e.apply_symm_apply b }⟩
  exact Finite.card_le_one_iff_subsingleton.mpr h

end MidOrder

namespace MidOrder
open Subgroup MulAction
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/mo-501537.R1.H2.R1.H1.R1.H1.lean#L7-L117 (via LTS Wiki)
/-- Sign of any involution equals `(-1) ^ (|support| / 2)`. -/
private lemma sign_involution_support {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ k : ℕ, ∀ σ : Equiv.Perm α, σ.support.card = k → (∀ x, σ (σ x) = x) →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (k / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro σ hk hinv
    by_cases h0 : σ.support = ∅
    · have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp h0
      have hk0 : k = 0 := by rw [← hk, h0, Finset.card_empty]
      rw [h1, hk0, map_one]; rfl
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hab : σ a ≠ a := Equiv.Perm.mem_support.mp ha
      let b : α := σ a
      have hba : σ b = a := hinv a
      have hb : b ∈ σ.support := Equiv.Perm.mem_support.mpr (by rw [hba]; exact hab.symm)
      let τ : Equiv.Perm α := Equiv.swap a b * σ
      have hτa : τ a = a := by simp [τ, b]
      have hτb : τ b = b := by simp [τ, hba]
      have hτother : ∀ x, x ≠ a → x ≠ b → τ x = σ x := by
        intro x hxa hxb
        have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
        have hsxb : σ x ≠ b := fun h => hxa (by rw [← hinv x, h, hba])
        simp [τ, Equiv.swap_apply_of_ne_of_ne hsxa hsxb]
      have hτinv : ∀ x, τ (τ x) = x := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [hτa]
        · by_cases hxb : x = b
          · subst hxb; simp [hτb]
          · have hsxa : σ x ≠ a := fun h => hxb (by rw [← hinv x, h])
            have hsxb : σ x ≠ b := fun h => hxa (by rw [← hinv x, h, hba])
            rw [hτother x hxa hxb, hτother (σ x) hsxa hsxb, hinv x]
      have hsupp : τ.support = (σ.support.erase a).erase b := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [hτa]
        · by_cases hxb : x = b
          · subst hxb; simp [hτb]
          · simp [hτother x hxa hxb, hxa, hxb]
      have hba_mem : b ∈ σ.support.erase a := Finset.mem_erase.mpr ⟨hab, hb⟩
      have hcard : τ.support.card + 2 = k := by
        rw [hsupp, Finset.card_erase_of_mem hba_mem, Finset.card_erase_of_mem ha, hk]
        have h2 : 2 ≤ σ.support.card := by
          have hpair : ({a, b} : Finset α) ⊆ σ.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact ha; exact hb
          calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab.symm).symm
            _ ≤ σ.support.card := Finset.card_le_card hpair
        omega
      have hσ : σ = Equiv.swap a b * τ := by
        simp [τ, ← mul_assoc, Equiv.swap_mul_self]
      have hIH := ih τ.support.card (by omega) τ rfl hτinv
      rw [hσ, map_mul, Equiv.Perm.sign_swap hab.symm, hIH]
      have hdiv : k / 2 = τ.support.card / 2 + 1 := by omega
      rw [hdiv, pow_succ']

/-- A finite nonabelian simple group cannot have order `≡ 2 (mod 4)`. -/
private lemma not_card_mod_four_eq_two (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) (hmod : Nat.card G % 4 = 2) : False := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have h2dvd : 2 ∣ Nat.card G := by omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 h2dvd
  have hg2 : g * g = 1 := by rw [← sq, ← hg, pow_orderOf_eq_one]
  have hg1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; norm_num at hg
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hinv : ∀ x : G, φ g (φ g x) = x := fun x => by
    change g * (g * x) = x
    rw [← mul_assoc, hg2, one_mul]
  have hfp : ∀ x : G, φ g x ≠ x := fun x h => by
    change g * x = x at h
    exact hg1 (mul_right_cancel (h.trans (one_mul x).symm))
  have hsupp : (φ g).support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, hfp x]
  have hsign : Equiv.Perm.sign (φ g) = -1 := by
    rw [sign_involution_support (Fintype.card G) (φ g) (by rw [hsupp, Finset.card_univ]) hinv]
    have hodd : Odd (Fintype.card G / 2) := by
      rw [← Nat.card_eq_fintype_card]
      exact ⟨Nat.card G / 4, by omega⟩
    exact hodd.neg_one_pow
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have hgker : g ∈ ψ.ker := htop ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker] at hgker
    change Equiv.Perm.sign (φ g) = 1 at hgker
    rw [hsign] at hgker
    exact absurd hgker (by decide)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
  · have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    exact hna fun a b => hinj (by rw [map_mul, map_mul, mul_comm])
  · exact hker_ne_top htop

end MidOrder

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H1.lean (via LTS Wiki)

/-
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H1`.
-/

namespace OMA.BurnsideMinFacCube

/-- Finiteness of `Sylow p S` for finite `S`. -/
lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

/-- A finite nonabelian simple group cannot have prime-power order `p ^ k`. -/
lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

/-- Helper: `x ^ (n % p) = x ^ n` when `x ^ p = 1`. -/
lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/-- Number of elements of `α` outside a predicate `Q` equals `|α| - |{x // Q x}|`. -/
lemma nat_card_compl_subtype {α : Type*} [Finite α] (Q : α → Prop) :
    Nat.card {x : α // ¬ Q x} = Nat.card α - Nat.card {x : α // Q x} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsum : Fintype.card ({x : α // Q x} ⊕ {x : α // ¬ Q x}) = Fintype.card α :=
    Fintype.card_congr (Equiv.sumCompl Q)
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hsum
  omega

/-- Evaluation homomorphism `Multiplicative (ZMod p × ZMod p) →* G` for commuting `u₁, u₂` of exponent `p`. -/
def evalPairHom {G : Type*} [Group G] (hcomm : IsMulCommutative G) {p : ℕ} [NeZero p]
    (hexp : ∀ x : G, x ^ p = 1) (u₁ u₂ : G) :
    Multiplicative (ZMod p × ZMod p) →* G where
  toFun m := u₁ ^ (Multiplicative.toAdd m).1.val * u₂ ^ (Multiplicative.toAdd m).2.val
  map_one' := by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (0 : ZMod p).val = 1
    simp
  map_mul' m n := by
    let a₁ := (Multiplicative.toAdd m).1
    let b₁ := (Multiplicative.toAdd m).2
    let a₂ := (Multiplicative.toAdd n).1
    let b₂ := (Multiplicative.toAdd n).2
    change u₁ ^ (a₁ + a₂).val * u₂ ^ (b₁ + b₂).val =
      (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_eq_pow (hexp u₁), pow_mod_eq_pow (hexp u₂),
      pow_add, pow_add]
    have hc : u₂ ^ b₁.val * u₁ ^ a₂.val = u₁ ^ a₂.val * u₂ ^ b₁.val :=
      hcomm.is_comm.comm _ _
    calc (u₁ ^ a₁.val * u₁ ^ a₂.val) * (u₂ ^ b₁.val * u₂ ^ b₂.val)
        = u₁ ^ a₁.val * (u₁ ^ a₂.val * u₂ ^ b₁.val) * u₂ ^ b₂.val := by group
      _ = u₁ ^ a₁.val * (u₂ ^ b₁.val * u₁ ^ a₂.val) * u₂ ^ b₂.val := by rw [hc]
      _ = (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val) := by group

/-- `evalPairHom` is bijective when `|G| = p ^ 2`, `u₁ ≠ 1`, and `u₂ ∉ zpowers u₁`. -/
lemma evalPairHom_bijective {G : Type*} [Group G] [Finite G] (hcomm : IsMulCommutative G)
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ x : G, x ^ p = 1) {u₁ u₂ : G} (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ∉ Subgroup.zpowers u₁) :
    Function.Bijective (evalPairHom hcomm hexp u₁ u₂) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Fintype G := Fintype.ofFinite G
  let φ := evalPairHom hcomm hexp u₁ u₂
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro m hm
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    have hprod : u₁ ^ a.val * u₂ ^ b.val = 1 := MonoidHom.mem_ker.mp hm
    have hb0 : b = 0 := by
      by_contra hb_ne
      let c : ZMod p := b⁻¹
      have hbc : b * c = 1 := mul_inv_cancel₀ hb_ne
      have hbc_val : (b.val * c.val) % p = 1 := by
        have h1 := congrArg ZMod.val hbc
        rwa [ZMod.val_mul, ZMod.val_one p] at h1
      have hpow_c : (u₁ ^ a.val * u₂ ^ b.val) ^ c.val = 1 := by rw [hprod, one_pow]
      have hcomm_ab : Commute (u₁ ^ a.val) (u₂ ^ b.val) := hcomm.is_comm.comm _ _
      rw [hcomm_ab.mul_pow, ← pow_mul, ← pow_mul, ← pow_mod_eq_pow (hexp u₂), hbc_val, pow_one] at hpow_c
      have hu₂_eq : u₂ = (u₁ ^ (a.val * c.val))⁻¹ := (inv_eq_of_mul_eq_one_right hpow_c).symm
      rw [hu₂_eq] at hu₂
      exact hu₂ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) _))
    have ha0 : a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hprod
      have hord_u₁ : orderOf u₁ = p := by
        have hd := orderOf_dvd_of_pow_eq_one (hexp u₁)
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) hu₁
        · exact hp_eq
      have hdvd_a : p ∣ a.val := by
        have hd0 := orderOf_dvd_of_pow_eq_one hprod
        rwa [hord_u₁] at hd0
      have ha_val0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a a.val_lt
      exact (ZMod.val_eq_zero a).mp ha_val0
    have hm_zero : Multiplicative.toAdd m = (0, 0) := Prod.ext ha0 hb0
    exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective hm_zero)
  have hcard_dom : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card G := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card,
      ← sq, ← Nat.card_eq_fintype_card, hcard]
  exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_dom⟩

/-- If `G` is a finite group of order `p ^ 2` (`p` prime) that is not cyclic, then
`Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p)`. -/
lemma card_mulAut_of_card_prime_sq_not_cyclic {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2) (hncyc : ¬ IsCyclic G) :
    Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hcard
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Finite (MulAut G) :=
    Finite.of_injective (fun φ : MulAut G => (φ : G → G)) DFunLike.coe_injective
  let _ : Fintype (MulAut G) := Fintype.ofFinite _
  have hexp : ∀ x : G, x ^ p = 1 := by
    intro x
    have hdvd : orderOf x ∣ p ^ 2 := hcard ▸ orderOf_dvd_natCard x
    obtain ⟨i, hi_le, hord⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases i
    · rw [pow_zero] at hord
      rw [orderOf_eq_one_iff.mp hord, one_pow]
    · rw [pow_one] at hord
      rw [← hord]; exact pow_orderOf_eq_one x
    · exfalso; apply hncyc
      have hz_card : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hord]
      have hbij : Function.Bijective (Subgroup.zpowers x).subtype :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subgroup.subtype_injective _,
            by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hcard]⟩
      refine ⟨⟨x, fun y => ?_⟩⟩
      obtain ⟨z, rfl⟩ := hbij.2 y
      exact z.2
  have hord_ne1 : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => by
    have hd := orderOf_dvd_of_pow_eq_one (hexp x)
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hx
    · exact hp_eq
  have hgt1 : 1 < Nat.card G := by
    rw [hcard]; calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨e₁, he₁_ne1⟩ := exists_ne (1 : G)
  have hex_e₂ : ∃ e₂ : G, e₂ ∉ Subgroup.zpowers e₁ := by
    by_contra! hall
    have htop : Subgroup.zpowers e₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
    have hc : Nat.card (Subgroup.zpowers e₁) = p := by rw [Nat.card_zpowers, hord_ne1 e₁ he₁_ne1]
    rw [htop, Subgroup.card_top, hcard] at hc
    have hp2 : p ^ 1 = p ^ 2 := by rw [pow_one]; exact hc.symm
    have := Nat.pow_right_injective hp.one_lt hp2
    omega
  obtain ⟨e₂, he₂_not⟩ := hex_e₂
  let Φ₀ : Multiplicative (ZMod p × ZMod p) ≃* G :=
    MulEquiv.ofBijective (evalPairHom hcomm hexp e₁ e₂)
      (evalPairHom_bijective hcomm hp hcard hexp he₁_ne1 he₂_not)
  let m₁ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (1, 0)
  let m₂ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (0, 1)
  have hval_one : (1 : ZMod p).val = 1 := ZMod.val_one p
  have heval_m₁ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₁ = u₁ := fun u₁ u₂ => by
    change u₁ ^ (1 : ZMod p).val * u₂ ^ (0 : ZMod p).val = u₁
    rw [hval_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have heval_m₂ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₂ = u₂ := fun u₁ u₂ => by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (1 : ZMod p).val = u₂
    rw [ZMod.val_zero, hval_one, pow_zero, pow_one, one_mul]
  let BasisSet := Σ u₁ : {x : G // x ≠ 1}, {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1}
  have basis_ext : ∀ s₁ s₂ : BasisSet, s₁.1.1 = s₂.1.1 → s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ rfl rfl
    rfl
  let toBasis (φ : MulAut G) : BasisSet :=
    ⟨⟨φ e₁, fun h => he₁_ne1 (φ.injective (h.trans (map_one φ).symm))⟩,
     ⟨φ e₂, fun ⟨k, hk⟩ => he₂_not ⟨k, φ.injective (by simpa [map_zpow] using hk)⟩⟩⟩
  let ofBasis (b : BasisSet) : MulAut G :=
    Φ₀.symm.trans (MulEquiv.ofBijective (evalPairHom hcomm hexp b.1.1 b.2.1)
      (evalPairHom_bijective hcomm hp hcard hexp b.1.2 b.2.2))
  have hleft : Function.LeftInverse ofBasis toBasis := by
    intro φ
    apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := Φ₀.surjective x
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    change evalPairHom hcomm hexp (φ e₁) (φ e₂) (Φ₀.symm (Φ₀ m)) = φ (Φ₀ m)
    rw [Φ₀.symm_apply_apply]
    change (φ e₁) ^ a.val * (φ e₂) ^ b.val = φ (e₁ ^ a.val * e₂ ^ b.val)
    rw [map_mul, map_pow, map_pow]
  have hright : Function.RightInverse ofBasis toBasis := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    apply basis_ext
    · have hm₁ : Φ₀ m₁ = e₁ := heval_m₁ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₁ = u₁
      rw [← hm₁]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₁)) = u₁
      rw [Φ₀.symm_apply_apply, heval_m₁]
    · have hm₂ : Φ₀ m₂ = e₂ := heval_m₂ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₂ = u₂
      rw [← hm₂]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₂)) = u₂
      rw [Φ₀.symm_apply_apply, heval_m₂]
  have hcard_u₁ : Fintype.card {x : G // x ≠ 1} = p ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x = 1)
    have hunit : Nat.card {x : G // x = 1} = 1 := Nat.card_unique
    rw [hcard, hunit] at h1
    exact h1
  have hcard_u₂ : ∀ u₁ : {x : G // x ≠ 1},
      Fintype.card {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1} = p ^ 2 - p := fun u₁ => by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x ∈ Subgroup.zpowers u₁.1)
    have hzp : Nat.card {x : G // x ∈ Subgroup.zpowers u₁.1} = p := by
      change Nat.card (Subgroup.zpowers u₁.1) = p
      rw [Nat.card_zpowers, hord_ne1 u₁.1 u₁.2]
    rw [hcard, hzp] at h1
    exact h1
  rw [Nat.card_eq_fintype_card, Fintype.card_congr ⟨toBasis, ofBasis, hleft, hright⟩,
    Fintype.card_sigma, Finset.sum_congr rfl fun u₁ _ => hcard_u₂ u₁,
    Finset.sum_const, Finset.card_univ, hcard_u₁, smul_eq_mul]

/-- **Burnside Normal `p`-Complement Cube-Divisibility Theorem for Odd-Order Simple Groups**:
If `S` is a finite nonabelian simple group of odd order, then `((Nat.card S).minFac) ^ 3 ∣ Nat.card S`. -/
theorem minFac_cubed_dvd_of_odd_simple (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S)) :
    ((Nat.card S).minFac) ^ 3 ∣ Nat.card S := by
  classical
  by_contra hndvd3
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let _ : Finite (Sylow p S) := finite_sylow S p
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  set k := (Nat.card S).factorization p
  have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
  have hP_card : Nat.card P = p ^ k := P.card_eq_multiplicity
  have hpk_dvd : p ^ k ∣ Nat.card S := by
    rw [← show Nat.card P.toSubgroup = p ^ k from hP_card]
    exact P.toSubgroup.card_subgroup_dvd_card
  have hk_le2 : k ≤ 2 := by
    by_contra hk3
    exact hndvd3 ((Nat.pow_dvd_pow p (by omega : 3 ≤ k)).trans hpk_dvd)
  have hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    by_cases hcyc : IsCyclic P
    · exact hcyc.normalizer_le_centralizer hp_def.symm
    · have hk2 : k = 2 := by
        interval_cases k
        · exfalso; apply hcyc
          rw [pow_one] at hP_card
          exact isCyclic_of_prime_card hP_card
        · rfl
      rw [hk2] at hP_card
      have hAut : Nat.card (MulAut P) = (p ^ 2 - 1) * (p ^ 2 - p) :=
        card_mulAut_of_card_prime_sq_not_cyclic hp hP_card hcyc
      have key := Subgroup.card_dvd_of_injective _
        (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
      rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut] at key
      set r := (Subgroup.centralizer (P : Set S)).relIndex (Subgroup.normalizer (P : Set S))
      suffices hr1 : r = 1 by exact Subgroup.relIndex_eq_one.mp hr1
      by_contra hr_ne1
      let q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hr_ne1
      have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
      have hr_dvd_S : r ∣ Nat.card S :=
        (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card _)
      have hq_dvd_S : q ∣ Nat.card S := hq_dvd_r.trans hr_dvd_S
      have hp_le_q : p ≤ q := by
        rw [hp_def]
        exact Nat.minFac_le_of_dvd hq.two_le hq_dvd_S
      have hq_ne2 : q ≠ 2 := by
        intro h2; rw [h2] at hq_dvd_S
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hq_dvd_S)
      have : IsMulCommutative P.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card
      have hr_dvd_idx : r ∣ P.toSubgroup.index :=
        (Subgroup.relIndex_dvd_of_le_left _ P.le_centralizer).trans
          (Subgroup.relIndex_dvd_index_of_le P.le_normalizer)
      have hp_ndvd_r : ¬ p ∣ r := fun hd => P.not_dvd_index (hd.trans hr_dvd_idx)
      have hq_ne_p : q ≠ p := fun h => hp_ndvd_r (h ▸ hq_dvd_r)
      have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hq_ne_p.symm
      have hfac_aut : (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) ^ 2 * (p + 1) := by
        have hp1 : 1 ≤ p := by omega
        have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p (by omega)
        zify [hp1, hp2_ge, show 1 ≤ p ^ 2 by omega]
        ring
      have hq_dvd_aut : q ∣ (p * (p - 1) ^ 2) * (p + 1) :=
        hq_dvd_r.trans (hfac_aut ▸ key)
      rcases hq.dvd_mul.mp hq_dvd_aut with hq_left | hq_p1
      · rcases hq.dvd_mul.mp hq_left with hq_p | hq_pm1_sq
        · have := Nat.le_of_dvd (by omega) hq_p; omega
        · have hq_pm1 : q ∣ p - 1 := hq.dvd_of_dvd_pow hq_pm1_sq
          have := Nat.le_of_dvd (by omega) hq_pm1; omega
      · have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp_ne2
        have h2_dvd_p1 : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp_odd.add_odd odd_one)
        have hcop_2q : Nat.Coprime 2 q :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun hd =>
            hq_ne2 ((hq.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        have h2q_dvd : 2 * q ∣ p + 1 := hcop_2q.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq_p1
        have h2q_le : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q_dvd
        omega
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP_le_CP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_le_CP
  have hK_idx : K.index = p ^ k := hcomp.symm.index_eq_card.trans hP_card
  have hpk_gt1 : 1 < p ^ k :=
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hS_card : Nat.card S = p ^ k := by
    have hm := K.index_mul_card
    rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
    exact hm.symm
  exact not_card_prime_pow hnc p k hp hS_card

end OMA.BurnsideMinFacCube
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H2.lean (via LTS Wiki)

/-
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H1.R1.H3.R1.H2`.
-/

namespace OMA.OddSimpleLt1000

lemma r0 (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

lemma r1 {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {x : H // x.1 ≠ 1} = Nat.card H - 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // x.1 ≠ 1} := Fintype.ofFinite _
  let e : Option {x : H // x.1 ≠ 1} ≃ H :=
    { toFun := fun o => match o with | none => 1 | some x => x.1
      invFun := fun y => if h : y.1 = 1 then none else some ⟨y, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
      right_inv := fun y => by
        by_cases h : y.1 = 1
        · dsimp; rw [dif_pos h]; exact Subtype.ext h.symm
        · dsimp; rw [dif_neg h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  omega

lemma r2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma r3 {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma r4 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card S ∣ H.index.factorial := by
  classical
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hinj : Function.Injective φ := r3 H hH
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_eq : Nat.card S = Nat.card φ.range := Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (S ⧸ H)) := φ.range.card_subgroup_dvd_card
  rw [hcard_eq]
  refine hdvd.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

lemma r5 {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma r6 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (p ^ k * m ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := r5 p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := r4 P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma r7 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := r0 S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact r2 hnc p _ hp hS_card

/-- Sylow uniqueness test: if `|S| = p ^ k * m` with `1 ≤ k`, `p ∤ m`, and every `d ≤ m`
satisfying `d ∣ m` and `d % p = 1` has `d = 1`, then `S` cannot be nonabelian simple. -/
lemma r8 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := r0 S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := r7 hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := r5 p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma r9 {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hP_card : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ Nat.card {g : S // orderOf g = p} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow p S) := r0 S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let Src := Σ P : Sylow p S, {x : P // x.1 ≠ 1}
  let Dst := {g : S // orderOf g = p}
  have hord_p : ∀ (P : Sylow p S) (x : P), x.1 ≠ 1 → orderOf x.1 = p := by
    intro P x hx1
    have hdvd : orderOf x.1 ∣ p := by
      have hd0 : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
      rwa [hP_card P, ← Subgroup.orderOf_coe x] at hd0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso; exact hx1 (orderOf_eq_one_iff.mp h1)
    · exact hp_eq
  let f (s : Src) : Dst := ⟨s.2.1.1, hord_p s.1 s.2.1 s.2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ h
    have hg : x₁.1 = x₂.1 := congrArg Subtype.val h
    have hP_eq : P₁ = P₂ := by
      apply Sylow.ext
      have hz_le₁ : Subgroup.zpowers x₁.1 ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr x₁.2
      have hz_le₂ : Subgroup.zpowers x₁.1 ≤ P₂.toSubgroup := by
        rw [hg]; exact Subgroup.zpowers_le.mpr x₂.2
      have hz_card : Nat.card (Subgroup.zpowers x₁.1) = p := by
        rw [Nat.card_zpowers, hord_p P₁ x₁ hx₁]
      have eq_of_le_card : ∀ (H : Subgroup S), Subgroup.zpowers x₁.1 ≤ H → Nat.card H = p →
          Subgroup.zpowers x₁.1 = H := by
        intro H hle hH
        let _ : Fintype (Subgroup.zpowers x₁.1) := Fintype.ofFinite _
        let _ : Fintype H := Fintype.ofFinite _
        let inc (z : Subgroup.zpowers x₁.1) : H := ⟨z.1, hle z.2⟩
        have hinj : Function.Injective inc := fun a b hab =>
          Subtype.ext (congrArg (Subtype.val : H → S) hab)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hH]⟩
        apply le_antisymm hle
        intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
        have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
      exact (eq_of_le_card P₁.toSubgroup hz_le₁ (hP_card P₁)).symm.trans
        (eq_of_le_card P₂.toSubgroup hz_le₂ (hP_card P₂))
    subst hP_eq
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hg)))
  let _ : ∀ P : Sylow p S, Fintype {x : P // x.1 ≠ 1} := fun _ => Fintype.ofFinite _
  let _ : Fintype Src := Sigma.instFintype
  let _ : Fintype Dst := Fintype.ofFinite Dst
  have hcard_fib : ∀ P : Sylow p S, Fintype.card {x : P // x.1 ≠ 1} = p - 1 := by
    intro P
    rw [← Nat.card_eq_fintype_card]
    exact (r1 P.toSubgroup).trans
      (by rw [show Nat.card P.toSubgroup = p from hP_card P])
  have hSrc_card : Fintype.card Src = Nat.card (Sylow p S) * (p - 1) := by
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun P _ => hcard_fib P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  rw [← hSrc_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

/-- Any subgroup `H ≤ G` of index `3` in a finite group `G` of order `27` is normal in `G`. -/
lemma r10 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 27) (H : Subgroup G) (hidx : H.index = 3) : H.Normal := by
  classical
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hker_le_H : φ.ker ≤ H := by
    intro g hg
    let q1 : G ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact inv_inv g ▸ H.inv_mem hginv
  have hperm_card : Nat.card (Equiv.Perm (G ⧸ H)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, hidx]
    decide
  have hquot_eq : φ.ker.index = Nat.card φ.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ)
  have hidx_dvd6 : φ.ker.index ∣ 6 :=
    hquot_eq ▸ hperm_card ▸ φ.range.card_subgroup_dvd_card
  have hidx_dvd27 : φ.ker.index ∣ 27 := by
    rw [← hG]; exact ⟨Nat.card φ.ker, φ.ker.index_mul_card.symm⟩
  have hmul_rel : φ.ker.relIndex H * H.index = φ.ker.index :=
    Subgroup.relIndex_mul_index hker_le_H
  rw [hidx] at hmul_rel
  have hle6 : φ.ker.index ≤ 6 := Nat.le_of_dvd (by decide) hidx_dvd6
  have hker_idx3 : φ.ker.index = 3 := by
    set ci := φ.ker.index
    interval_cases ci <;> omega
  have hrel1 : φ.ker.relIndex H = 1 := by omega
  have heq : H = φ.ker := le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hker_le_H
  rw [heq]; infer_instance

/-- Rule out order `351 = 3 ^ 3 * 13`. -/
lemma r11 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 351) : False := by
  classical
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Finite (Sylow 13 S) := r0 S 13
  let _ : Finite (Sylow 3 S) := r0 S 3
  have h13_ge2 : 2 ≤ Nat.card (Sylow 13 S) := r7 hnc (by decide) (by omega)
  have h3_ge2 : 2 ≤ Nat.card (Sylow 3 S) := r7 hnc (by decide) (by omega)
  have hP13_card : ∀ P : Sylow 13 S, Nat.card P = 13 := fun P =>
    r5 13 1 27 (by decide) (by decide) (by decide) hcard P
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 27 := fun P =>
    r5 3 3 13 (by decide) (by decide) (by decide) hcard P
  let P13₀ : Sylow 13 S := Classical.arbitrary _
  have h13_idx : P13₀.toSubgroup.index = 27 := by
    have h := P13₀.toSubgroup.index_mul_card
    change P13₀.toSubgroup.index * Nat.card P13₀ = Nat.card S at h
    rw [hP13_card P13₀, hcard] at h; omega
  have h13_dvd : Nat.card (Sylow 13 S) ∣ 27 := h13_idx ▸ Sylow.card_dvd_index P13₀
  have h13_mod : Nat.card (Sylow 13 S) % 13 = 1 := card_sylow_modEq_one 13 S
  have hn13 : Nat.card (Sylow 13 S) = 27 := by
    have hle : Nat.card (Sylow 13 S) ≤ 27 := Nat.le_of_dvd (by decide) h13_dvd
    set c13 := Nat.card (Sylow 13 S)
    interval_cases c13 <;> omega
  have hc13 := r9 (p := 13) (by decide) hP13_card
  rw [hn13] at hc13
  have : Nontrivial (Sylow 3 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P₁, P₂, hP12⟩ := exists_pair_ne (Sylow 3 S)
  have hnot_le : ¬ (P₂.toSubgroup ≤ P₁.toSubgroup) := by
    intro hle; apply hP12; apply Sylow.ext
    let _ : Fintype P₂.toSubgroup := Fintype.ofFinite _
    let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
    let inc (x : P₂.toSubgroup) : P₁.toSubgroup := ⟨x.1, hle x.2⟩
    have hinj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (Subtype.val : P₁.toSubgroup → S) h)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        show Nat.card P₂.toSubgroup = 27 from hP3_card P₂,
        show Nat.card P₁.toSubgroup = 27 from hP3_card P₁]⟩
    apply le_antisymm _ hle
    intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
  obtain ⟨y₀, hy₀P₂, hy₀_notP₁⟩ : ∃ y₀ ∈ P₂.toSubgroup, y₀ ∉ P₁.toSubgroup := by
    by_contra! hall; exact hnot_le hall
  let _ : Fintype S := Fintype.ofFinite S
  let E13 := {g : S // orderOf g = 13}
  let _ : Fintype E13 := Fintype.ofFinite E13
  let _ : Fintype P₁.toSubgroup := Fintype.ofFinite _
  let emb : E13 ⊕ (Unit ⊕ P₁.toSubgroup) → S := fun s =>
    match s with
    | Sum.inl g => g.1
    | Sum.inr (Sum.inl ()) => y₀
    | Sum.inr (Sum.inr x) => x.1
  have hord_dvd27 : ∀ (P : Sylow 3 S) (z : P.toSubgroup), orderOf z.1 ∣ 27 := fun P z => by
    have hd0 : orderOf z ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard z
    rwa [show Nat.card P.toSubgroup = 27 from hP3_card P, ← Subgroup.orderOf_coe z] at hd0
  have hemb_inj : Function.Injective emb := by
    rintro (a | (⟨⟩ | a)) (b | (⟨⟩ | b)) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso; have hd := hord_dvd27 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 27 at hd; rw [← show a.1 = y₀ from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd27 P₁ b
      rw [← show a.1 = b.1 from h, a.2] at hd; omega
    · exfalso; have hd := hord_dvd27 P₂ ⟨y₀, hy₀P₂⟩
      change orderOf y₀ ∣ 27 at hd; rw [show y₀ = b.1 from h, b.2] at hd; omega
    · rfl
    · exfalso; exact hy₀_notP₁ ((show y₀ = b.1 from h) ▸ b.2)
    · exfalso; have hd := hord_dvd27 P₁ a
      rw [show a.1 = b.1 from h, b.2] at hd; omega
    · exfalso; exact hy₀_notP₁ ((show a.1 = y₀ from h) ▸ a.2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
  have hsum := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, show Nat.card P₁.toSubgroup = 27 from hP3_card P₁,
    hcard] at hsum
  change 27 * 12 ≤ Nat.card E13 at hc13
  omega

/-- Rule out order `945 = 3 ^ 3 * 5 * 7`. -/
lemma r12 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 945) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := r0 S 5
  let _ : Finite (Sylow 3 S) := r0 S 3
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := r7 hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have hP5_card : Nat.card P5 = 5 :=
    r5 5 1 189 (by decide) (by decide) (by decide) hcard P5
  have hP3_card : ∀ P : Sylow 3 S, Nat.card P = 27 := fun P =>
    r5 3 3 35 (by decide) (by decide) (by decide) hcard P
  have h5_idx : P5.toSubgroup.index = 189 := by
    have h := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at h
    rw [hP5_card, hcard] at h; omega
  have h5_dvd : Nat.card (Sylow 5 S) ∣ 189 := h5_idx ▸ Sylow.card_dvd_index P5
  have h5_mod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5 : Nat.card (Sylow 5 S) = 21 := by
    have hle : Nat.card (Sylow 5 S) ≤ 189 := Nat.le_of_dvd (by decide) h5_dvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  let N5 := Subgroup.normalizer (P5 : Set S)
  have hN5_idx : N5.index = 21 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have hN5_card : Nat.card N5 = 45 := by
    have hm := N5.index_mul_card; rw [hN5_idx, hcard] at hm; omega
  -- Extract a Sylow 3-subgroup `R3` of `N5` (`|R3| = 9`)!
  let R3_sub : Sylow 3 N5 := Classical.arbitrary _
  have hR3_sub_card : Nat.card R3_sub = 9 :=
    r5 3 2 5 (by decide) (by decide) (by decide) hN5_card R3_sub
  let R3 : Subgroup S := R3_sub.toSubgroup.map N5.subtype
  have hR3_card : Nat.card R3 = 9 := by
    have heq := Subgroup.equivMapOfInjective R3_sub.toSubgroup N5.subtype N5.subtype_injective
    exact (Nat.card_congr heq.toEquiv.symm).trans hR3_sub_card
  have hR3_le_N5 : R3 ≤ N5 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  -- Show `R3` centralizes `P5` because `|MulAut P5| = 4` is coprime to `|R3| = 9`!
  have hcyc5 : IsCyclic P5 := isCyclic_of_prime_card hP5_card
  have hAut5 : Nat.card (MulAut P5) = 4 := by
    rw [hcyc5.card_mulAut, hP5_card]; decide
  let conj5 : R3 →* MulAut P5 := P5.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion hR3_le_N5)
  have hconj5_triv : ∀ r : R3, conj5 r = 1 := by
    intro r
    have hd1 : orderOf (conj5 r) ∣ 9 := by
      have hd_r : orderOf r ∣ 9 := hR3_card ▸ orderOf_dvd_natCard r
      exact (orderOf_map_dvd conj5 r).trans hd_r
    have hd2 : orderOf (conj5 r) ∣ 4 := hAut5 ▸ orderOf_dvd_natCard (conj5 r)
    have hcop : Nat.Coprime 9 4 := by decide
    have h1 : orderOf (conj5 r) ∣ 1 := Nat.dvd_gcd hd1 hd2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  have hP5_le_NR3 : P5.toSubgroup ≤ Subgroup.normalizer (R3 : Set S) := by
    intro x hx y
    have hcomm_xr : ∀ r ∈ R3, x * r = r * x := by
      intro r hr
      have hker : (⟨r, hR3_le_N5 hr⟩ : N5) ∈ P5.toSubgroup.normalizerMonoidHom.ker :=
        MonoidHom.mem_ker.mpr (hconj5_triv ⟨r, hr⟩)
      rw [Subgroup.normalizerMonoidHom_ker] at hker
      exact hker x hx
    constructor
    · intro hy
      have hc := hcomm_xr y hy
      have heq : x * y * x⁻¹ = y := by rw [hc, mul_inv_cancel_right]
      change x * y * x⁻¹ ∈ R3
      rwa [heq]
    · intro hxy
      change x * y * x⁻¹ ∈ R3 at hxy
      have hxinv : x⁻¹ ∈ P5.toSubgroup := P5.toSubgroup.inv_mem hx
      have hc := hcomm_xr (x * y * x⁻¹) hxy
      have heq : y = x * y * x⁻¹ := by
        calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
          _ = x⁻¹ * (x * (x * y * x⁻¹)) := by rw [mul_assoc, ← hc]
          _ = x * y * x⁻¹ := inv_mul_cancel_left _ _
      rwa [heq]
  -- Also `R3 ≤ P3` for some `P3 : Sylow 3 S` (`|P3| = 27`), and `[P3 : R3] = 3` implies `P3 ≤ N(R3)`!
  obtain ⟨P3, hR3_le_P3⟩ :=
    (IsPGroup.of_card (p := 3) (n := 2) hR3_card).exists_le_sylow
  have hP3_le_NR3 : P3.toSubgroup ≤ Subgroup.normalizer (R3 : Set S) := by
    let H3 : Subgroup P3.toSubgroup := R3.subgroupOf P3.toSubgroup
    have hH3_card : Nat.card H3 = 9 := (Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hR3_le_P3 z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hR3_card
    have hH3_idx : H3.index = 3 := by
      have hm := H3.index_mul_card
      rw [hH3_card, show Nat.card P3.toSubgroup = 27 from hP3_card P3] at hm
      omega
    have hH3_norm : H3.Normal :=
      r10 (hP3_card P3) H3 hH3_idx
    intro g hg y
    constructor
    · intro hy
      have hconj := hH3_norm.conj_mem ⟨y, hR3_le_P3 hy⟩ hy ⟨g, hg⟩
      exact hconj
    · intro hgy
      change g * y * g⁻¹ ∈ R3 at hgy
      have hconj := hH3_norm.conj_mem ⟨g * y * g⁻¹, hR3_le_P3 hgy⟩ hgy ⟨g⁻¹, P3.toSubgroup.inv_mem hg⟩
      change g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ ∈ R3 at hconj
      have heq : g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ = y := by group
      rwa [heq] at hconj
  let NR3 := Subgroup.normalizer (R3 : Set S)
  have h5_dvd_N : 5 ∣ Nat.card NR3 := by
    rw [← show Nat.card P5.toSubgroup = 5 from hP5_card]
    exact Subgroup.card_dvd_of_le hP5_le_NR3
  have h27_dvd_N : 27 ∣ Nat.card NR3 := by
    rw [← show Nat.card P3.toSubgroup = 27 from hP3_card P3]
    exact Subgroup.card_dvd_of_le hP3_le_NR3
  have h135_dvd_N : 135 ∣ Nat.card NR3 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h27_dvd_N h5_dvd_N
  have hNR3_ne_top : NR3 ≠ ⊤ := by
    intro htop
    have hR3_norm : R3.Normal := by
      rw [← Subgroup.normalizer_eq_top_iff]; exact htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R3 hR3_norm with hbot | hRtop
    · rw [hbot, Subgroup.card_bot] at hR3_card; omega
    · rw [hRtop, Subgroup.card_top, hcard] at hR3_card; omega
  obtain ⟨d, hd⟩ := h135_dvd_N
  have hmul_N := NR3.index_mul_card
  rw [hd, hcard] at hmul_N
  have hidx_dvd7 : NR3.index ∣ 7 := ⟨d, by
    have h1 : 135 * (NR3.index * d) = 135 * 7 := by
      calc 135 * (NR3.index * d) = NR3.index * (135 * d) := by ring
        _ = 945 := hmul_N
    exact (Nat.eq_of_mul_eq_mul_left (by decide) h1).symm⟩
  have hidx_le7 : NR3.index ≤ 7 := Nat.le_of_dvd (by decide) hidx_dvd7
  have hidx_ne1 : NR3.index ≠ 1 := fun h1 => hNR3_ne_top (Subgroup.index_eq_one.mp h1)
  have hidx7 : NR3.index = 7 := by
    set ci := NR3.index
    interval_cases ci <;> omega
  have hdvd_fact := r4 NR3 hNR3_ne_top
  rw [hcard, hidx7] at hdvd_fact
  revert hdvd_fact; decide

/-- **No odd-order finite nonabelian simple group has order `< 1000`**. -/
theorem r13 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S))
    (hcube : ((Nat.card S).minFac) ^ 3 ∣ Nat.card S) (hlt1000 : Nat.card S < 1000) :
    False := by
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hp_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hp3_lt : p ^ 3 < 10 ^ 3 := (Nat.le_of_dvd (by omega) hcube).trans_lt hlt1000
  have hp_lt10 : p < 10 := by
    by_contra hge10
    have : 10 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hp_357 : p = 3 ∨ p = 5 ∨ p = 7 := by
    have hnp4 : p ≠ 4 := fun h => by rw [h] at hp; revert hp; decide
    have hnp6 : p ≠ 6 := fun h => by rw [h] at hp; revert hp; decide
    have hnp8 : p ≠ 8 := fun h => by rw [h] at hp; revert hp; decide
    have hnp9 : p ≠ 9 := fun h => by rw [h] at hp; revert hp; decide
    omega
  obtain ⟨m, hm_eq⟩ := hcube
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have h0 : m = 0 := by omega
    rw [h0, mul_zero] at hm_eq; omega
  have hm_odd : Odd m := by
    by_contra hmev
    have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hmev)
    have h2S : 2 ∣ Nat.card S := hm_eq ▸ dvd_mul_of_dvd_right h2m _
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2S)
  rcases hp_357 with hp3 | hp5 | hp7
  · -- Case `p = 3`: `Nat.card S = 27 * m`, `1 ≤ m ≤ 37`, `Odd m` (`m = 2 * j + 1`, `j < 19`)!
    rw [hp3] at hm_eq
    change Nat.card S = 27 * m at hm_eq
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj_lt19 : j < 19 := by omega
    interval_cases j
    · exact r2 hnc 3 3 (by decide) (by omega) -- m = 1: 27
    · exact r2 hnc 3 4 (by decide) (by omega) -- m = 3: 81
    · exact r6 (S := S) 3 3 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 5: 135
    · exact r6 (S := S) 3 3 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 7: 189
    · exact r2 hnc 3 5 (by decide) (by omega) -- m = 9: 243
    · exact r8 hnc 11 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 11: 297
    · exact r11 hnc (by omega) -- m = 13: 351
    · exact r6 (S := S) 3 4 5 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 15: 405
    · exact r8 hnc 17 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 17: 459
    · exact r8 hnc 19 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 19: 513
    · exact r6 (S := S) 3 4 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 21: 567
    · exact r8 hnc 23 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 23: 621
    · exact r8 hnc 5 2 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 25: 675
    · exact r2 hnc 3 6 (by decide) (by omega) -- m = 27: 729
    · exact r8 hnc 29 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 29: 783
    · exact r8 hnc 31 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 31: 837
    · exact r8 hnc 11 1 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 33: 891
    · exact r12 hnc (by omega) -- m = 35: 945
    · exact r8 hnc 37 1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 37: 999
  · -- Case `p = 5`: `Nat.card S = 125 * m`, `1 ≤ m ≤ 7`, `Odd m`, `¬ 3 ∣ Nat.card S`!
    rw [hp5] at hm_eq
    change Nat.card S = 125 * m at hm_eq
    have hn3 : ¬ 3 ∣ Nat.card S := fun hd3 => by
      have hle : p ≤ 3 := hp_def ▸ Nat.minFac_le_of_dvd (by decide) hd3
      omega
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj_lt4 : j < 4 := by omega
    interval_cases j
    · exact r2 hnc 5 3 (by decide) (by omega) -- m = 1: 125
    · exfalso; exact hn3 ⟨125, by omega⟩ -- m = 3: 375
    · exact r2 hnc 5 4 (by decide) (by omega) -- m = 5: 625
    · exact r6 (S := S) 5 3 7 (by decide) (by decide) (by decide) (by decide) (by omega) -- m = 7: 875
  · -- Case `p = 7`: `Nat.card S = 343 * m`, `m < 3`, `Odd m` -> `m = 1`!
    rw [hp7] at hm_eq
    change Nat.card S = 343 * m at hm_eq
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj0 : j = 0 := by omega
    exact r2 hnc 7 3 (by decide) (by omega)

end OMA.OddSimpleLt1000
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean (via LTS Wiki)
open Fintype (ofFinite)
open Function (fixedPoints)
open Equiv (sumCompl)
open Nat (card_congr card_eq_fintype_card card_zpowers le_of_dvd mod_lt)
open Finset (le_sup mem_univ sum_const univ)
open Subgroup (card_bot card_dvd_of_le card_le_of_le card_top center centralizer index_eq_card index_top mem_normalizer_iff mem_top mem_zpowers mem_zpowers_iff normalizer zpowers zpowers_le)

namespace OMA.EvenSimple172To356

lemma z7 (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def zo {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma zg {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < center S := hP.bot_lt_center
  have htop : center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ center S := htop ▸ mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma zc {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have zt : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have k5 : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right zt
  exact (MonoidHom.ker_eq_bot_iff φ).mp k5

lemma za {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) {m : ℕ} (hidx : H.index = m) :
    ∃ φ : S →* alternatingGroup (Fin m), Function.Injective φ := by
  classical
  let _ : Fintype S := ofFinite S
  let _ : Fintype (S ⧸ H) := ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← card_eq_fintype_card, ← index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin m := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : Function.Injective φ₀ := zc H hH
  let φ : S →* Equiv.Perm (Fin m) := (zo eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (zo eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have kb : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  refine ⟨{ toFun := fun x => ⟨φ x, kb x⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b => Subtype.ext (map_mul φ a b) },
    fun a b h => hφ_inj (congrArg Subtype.val h)⟩

lemma z5 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let m := H.index
  obtain ⟨φ_alt, hφ_alt_inj⟩ := za hnc H hH (m := m) rfl
  have hS_eq : Nat.card S = Nat.card φ_alt.range :=
    card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have jv : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have jp : Nat.card (alternatingGroup (Fin m)) ≤ 1 := by
      rw [card_eq_fintype_card]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ_alt hφ_alt_inj).trans jp
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have jx : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := jv
  refine ⟨d, ?_⟩
  rw [← jx, hd, mul_assoc]

lemma z1 {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) (hpm : ¬ p ∣ m := by decide) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma z0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime := by decide) (hm1 : 1 < m := by decide) (hpm : ¬ p ∣ m := by decide)
    (hndvd : ¬ (2 * (p ^ k * m) ∣ m.factorial) := by decide) (hcard : Nat.card S = p ^ k * m := by omega) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := z1 p k m hp (by omega) hcard P hpm
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, index_top] at hidx; omega
  have hdvd := z5 hnc P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma z6 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hdvd : p ∣ Nat.card S) (hp : p.Prime := by decide) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := z7 S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have jj : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos jj
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact zg hnc p _ hp hS_card

lemma z3 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime := by decide) (hk : 1 ≤ k := by decide)
    (hm0 : 0 < m := by decide) (hpm : ¬ p ∣ m := by decide)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1 := by decide)
    (hcard : Nat.card S = p ^ k * m := by omega) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := z7 S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := z6 hnc hp_dvd hp
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := z1 p k m hp (by omega) hcard P hpm
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma z2 {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  classical
  let _ : Fintype H := ofFinite _
  let _ : Fintype K := ofFinite _
  let inc (x : H) : K := ⟨x.1, hle x.2⟩
  have hinj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinj, by rw [← card_eq_fintype_card, ← card_eq_fintype_card, hc]⟩
  apply le_antisymm hle
  intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
  have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2

/-- Burnside normal `p`-complement contradiction when `N_S(P) ≤ C_S(P)`. -/
lemma z8 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S)
    (hNP : normalizer (P : Set S) ≤ centralizer (P : Set S)) (hP_gt1 : 1 < Nat.card P := by omega) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = Nat.card P := hcomp.symm.index_eq_card
  have jf : K ≠ ⊤ := by
    intro htop; rw [htop, index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right jf
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, card_bot, mul_one] at hm
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact zg hnc p _ hp hS_card

/-- If `|S| = p * m` (`p` prime, `¬ p ∣ m`) and the only `d > 1` dividing `m` with `d % p = 1`
is `d = m`, then `N_S(P) = P ≤ C_S(P)`, contradicting simplicity by Burnside transfer! -/
lemma zb {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p m : ℕ) (hp : p.Prime := by decide) (hm1 : 1 < m := by decide) (hpm : ¬ p ∣ m := by decide)
    (honly : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1 ∨ d.val = m := by decide)
    (hcard : Nat.card S = p * m := by omega) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := z7 S p
  have hp_dvd : p ∣ Nat.card S := by rw [hcard]; exact dvd_mul_right p m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := z6 hnc hp_dvd hp
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p := by
    simpa [pow_one] using z1 p 1 m hp (by omega) (by simpa [pow_one] using hcard) P hpm
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := le_of_dvd (by omega) hdvd
  have hnp_or : Nat.card (Sylow p S) = 1 ∨ Nat.card (Sylow p S) = m :=
    honly ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  have hnp_eq : Nat.card (Sylow p S) = m := hnp_or.resolve_left (by omega)
  let N := normalizer (P : Set S)
  have hN_idx : N.index = m := (Sylow.card_eq_index_normalizer P).symm.trans hnp_eq
  have hN_card : Nat.card N = p := by
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  have hP_eq_N : P.toSubgroup = N :=
    z2 P.le_normalizer (hP_card.trans hN_card.symm)
  obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  have : IsMulCommutative P.toSubgroup := ⟨⟨fun a b => by
    obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
    exact zpow_mul_comm g₀ u v⟩⟩
  have hNP : normalizer (P : Set S) ≤ centralizer (P : Set S) := by
    change N ≤ centralizer (P : Set S)
    rw [← hP_eq_N]; exact P.le_centralizer
  exact z8 hnc hp P hNP (hP_card.symm ▸ hp.one_lt)

lemma zn {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/- Special Case 1: `|S| = 300 = 5 ^ 2 * 12` (`n_5 = 6` => `600 ∣ 6! = 720` false!) -/

lemma q2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 300) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := z7 S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := z6 hnc (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have zf : Nat.card P5 = 25 :=
    z1 5 2 12 (by decide) (by decide) hcard P5
  have hidx : P5.toSubgroup.index = 12 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [zf, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 12 := hidx ▸ Sylow.card_dvd_index P5
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5 : Nat.card (Sylow 5 S) = 6 := by
    have hle : Nat.card (Sylow 5 S) ≤ 12 := le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 5 S)
    interval_cases c <;> omega
  let N5 := normalizer (P5 : Set S)
  have hN5_idx : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have zl : N5 ≠ ⊤ := by intro htop; rw [htop, index_top] at hN5_idx; omega
  have zr := z5 hnc N5 zl
  rw [hcard, hN5_idx] at zr
  revert zr; decide

/- Special Case 2: `|S| = 180` (`n_5 = 6` => index-2 normal subgroup of `A_6`!) -/

lemma q3 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 180) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := z7 S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := z6 hnc (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have zf : Nat.card P5 = 5 :=
    z1 5 1 36 (by decide) (by decide) hcard P5
  have hidx : P5.toSubgroup.index = 36 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [zf, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 36 := hidx ▸ Sylow.card_dvd_index P5
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have q9 : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 36 := by
    have hle : Nat.card (Sylow 5 S) ≤ 36 := le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 5 S)
    interval_cases c <;> omega
  let N5 := normalizer (P5 : Set S)
  rcases q9 with hn6 | hn36
  · have hN5_idx : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn6
    have zl : N5 ≠ ⊤ := by intro htop; rw [htop, index_top] at hN5_idx; omega
    obtain ⟨φ, hφ_inj⟩ := za hnc N5 zl hN5_idx
    have zu : Nat.card φ.range = 180 :=
      (card_congr (Equiv.ofInjective φ hφ_inj)).symm.trans hcard
    have qu : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      have : Nontrivial (Fin 6) := ⟨0, 1, by decide⟩
      have h2 : 2 * Nat.card (alternatingGroup (Fin 6)) = 720 := by
        rw [card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
        decide
      omega
    have hidx2 : φ.range.index = 2 := by
      have hm := φ.range.index_mul_card
      rw [zu, qu] at hm; omega
    have hnorm : φ.range.Normal := Subgroup.normal_of_index_eq_two hidx2
    have hsimpA6 : IsSimpleGroup (alternatingGroup (Fin 6)) :=
      alternatingGroup.isSimpleGroup (by simp)
    rcases hsimpA6.eq_bot_or_eq_top_of_normal φ.range hnorm with hbot | htop
    · rw [hbot, card_bot] at zu; omega
    · rw [htop, card_top, qu] at zu; omega
  · -- `n_5 = 36` => `|N5| = 5`, so `N5 = P5 ≤ C_S(P5)`, killed by Burnside transfer!
    have hN5_idx : N5.index = 36 := (Sylow.card_eq_index_normalizer P5).symm.trans hn36
    have qb : Nat.card N5 = 5 := by
      have hm := N5.index_mul_card; rw [hN5_idx, hcard] at hm; omega
    have hP5_eq : P5.toSubgroup = N5 :=
      z2 P5.le_normalizer (zf.trans qb.symm)
    obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card zf).exists_generator
    have : IsMulCommutative P5.toSubgroup := ⟨⟨fun a b => by
      obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
      exact zpow_mul_comm g₀ u v⟩⟩
    have hNP : normalizer (P5 : Set S) ≤ centralizer (P5 : Set S) := by
      change N5 ≤ centralizer (P5 : Set S)
      rw [← hP5_eq]; exact P5.le_centralizer
    exact z8 hnc (by decide) P5 hNP

/- Special Case 3: `|S| = 240` (`n_5 = 16` => `|N_5| = 15` => `N_5 ≤ C_S(P_5)` => Burnside!) -/

lemma zz {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 240) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := z7 S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := z6 hnc (by rw [hcard]; decide)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have zf : Nat.card P5 = 5 :=
    z1 5 1 48 (by decide) (by decide) hcard P5
  have hidx : P5.toSubgroup.index = 48 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [zf, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 48 := hidx ▸ Sylow.card_dvd_index P5
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have q9 : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 16 := by
    have hle : Nat.card (Sylow 5 S) ≤ 48 := le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 5 S)
    change c ∣ 48 at hdvd
    change c % 5 = 1 at hmod
    change 2 ≤ c at h5_ge2
    interval_cases c <;> omega
  let N5 := normalizer (P5 : Set S)
  have hn5 : Nat.card (Sylow 5 S) = 16 := q9.resolve_left fun hn6 => by
    have qy : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn6
    have zl : N5 ≠ ⊤ := by intro htop; rw [htop, index_top] at qy; omega
    have zr := z5 hnc N5 zl
    rw [hcard, qy] at zr
    revert zr; decide
  have hN5_idx : N5.index = 16 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have qb : Nat.card N5 = 15 := by
    have hm := N5.index_mul_card; rw [hN5_idx, hcard] at hm; omega
  obtain ⟨x₀, hx₀_gen⟩ := (isCyclic_of_prime_card zf).exists_generator
  let x : S := x₀.1
  have hzpow_x : zpowers x = P5.toSubgroup := by
    apply le_antisymm (zpowers_le.mpr x₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hx₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_x : orderOf x = 5 := by rw [← card_zpowers, hzpow_x]; exact zf
  have hx_pow5 : x ^ 5 = 1 := hord_x ▸ pow_orderOf_eq_one x
  let pow5Map (i : Fin 5) : P5.toSubgroup := ⟨x ^ i.val, P5.toSubgroup.pow_mem x₀.2 i.val⟩
  have qi : Function.Injective pow5Map := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : x ^ i.val = x ^ j.val := congrArg Subtype.val hij
    have hsub : x ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := x ^ i.val)
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    have hd : 5 ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x] at hd0
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
  let _ : Fintype P5.toSubgroup := ofFinite _
  have ji : Function.Bijective pow5Map := (Fintype.bijective_iff_injective_and_card pow5Map).mpr
    ⟨qi, by rw [Fintype.card_fin, ← card_eq_fintype_card,
      show Nat.card P5.toSubgroup = 5 from zf]⟩
  have hNP : N5 ≤ centralizer (P5 : Set S) := by
    intro g hg
    have hg15 : g ^ 15 = 1 := by
      have h1 : (⟨g, hg⟩ : N5) ^ 15 = 1 := by
        have hp := pow_card_eq_one' (x := (⟨g, hg⟩ : N5))
        rwa [qb] at hp
      exact congrArg Subtype.val h1
    have hgx_P5 : g * x * g⁻¹ ∈ P5.toSubgroup := (mem_normalizer_iff.mp hg x).mp x₀.2
    obtain ⟨r, hr⟩ := ji.2 ⟨g * x * g⁻¹, hgx_P5⟩
    have hr_eq : g * x * g⁻¹ = x ^ r.val := (congrArg Subtype.val hr).symm
    have jq : ∀ m : ℕ, ∀ k : ℕ, (g ^ m) * x ^ k * (g ^ m)⁻¹ = x ^ (r.val ^ m * k) := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k
        have hstep1 : ∀ a : ℕ, g * x ^ a * g⁻¹ = (x ^ r.val) ^ a := fun a => by
          induction a with
          | zero => simp
          | succ a iha =>
            calc g * x ^ (a + 1) * g⁻¹ = (g * x ^ a * g⁻¹) * (g * x * g⁻¹) := by group
              _ = (x ^ r.val) ^ a * x ^ r.val := by rw [iha, hr_eq]
              _ = (x ^ r.val) ^ (a + 1) := (pow_succ _ _).symm
        calc g ^ (m + 1) * x ^ k * (g ^ (m + 1))⁻¹
            = g * (g ^ m * x ^ k * (g ^ m)⁻¹) * g⁻¹ := by rw [pow_succ']; group
          _ = g * x ^ (r.val ^ m * k) * g⁻¹ := by rw [ih k]
          _ = (x ^ r.val) ^ (r.val ^ m * k) := hstep1 _
          _ = x ^ (r.val ^ (m + 1) * k) := by rw [← pow_mul, pow_succ', mul_assoc]
    have hr15_x : x ^ (r.val ^ 15) = x := by
      have h := jq 15 1
      rw [hg15, pow_one, mul_one] at h
      simpa using h.symm
    have q5 : r.val ^ 15 % 5 = 1 := by
      have h1 : pow5Map ⟨r.val ^ 15 % 5, mod_lt _ (by decide)⟩ = pow5Map ⟨1, by decide⟩ := by
        apply Subtype.ext
        change x ^ (r.val ^ 15 % 5) = x ^ 1
        rw [zn hx_pow5, hr15_x, pow_one]
      exact congrArg Fin.val (qi h1)
    have hr1 : r = 1 := by
      fin_cases r
      · exact absurd q5 (by decide)
      · rfl
      · exact absurd q5 (by decide)
      · exact absurd q5 (by decide)
      · exact absurd q5 (by decide)
    have k1 : Commute g x := by
      rw [hr1] at hr_eq
      calc g * x = (g * x * g⁻¹) * g := by group
        _ = x * g := by simpa using congrArg (· * g) hr_eq
    rw [Subgroup.mem_centralizer_iff]
    intro p hp
    have hp_x : p ∈ zpowers x := hzpow_x.symm ▸ hp
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hp_x
    exact (k1.zpow_right n).symm
  exact z8 hnc (by decide) P5 hNP

/- Special Cases 4 & 5: `|S| = 264` (`p = 11`) and `|S| = 336` (`p = 7`) via `p ≡ 3 (mod 4)` Normalizer Involution Sign! -/

/-- General lemma: if `p` is an odd prime with `p % 4 = 3`, `P : Sylow p S` has `|P| = p`,
`N := N_S(P)` has index `p + 1` in `S`, `2 ∣ |N|`, and `¬ p ∣ (|N| / p)` (i.e. `P` is the unique
order-`p` subgroup in `N` via `gcd(p, [N : P]) = 1`), then an involution `t ∈ N` acts on
`S ⧸ N` (`p + 1` points) either trivially (`t = 1`) or as `(p - 1) / 2` swaps (`sign = -1`),
contradicting `S ↪ alternatingGroup`! -/
lemma z9 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p q : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hp4 : p % 4 = 3) (hq_even : 2 ∣ q) (hpq_cop : Nat.Coprime p q)
    (P : Sylow p S) (hP_card : Nat.card P = p)
    (hN_idx : (normalizer (P : Set S)).index = p + 1)
    (hN_card : Nat.card (normalizer (P : Set S)) = p * q) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let N := normalizer (P : Set S)
  have zs : N ≠ ⊤ := by
    intro htop
    have h1 : N.index = p + 1 := hN_idx
    rw [htop, index_top] at h1
    have := hp.pos
    omega
  obtain ⟨x₀, hx₀_gen⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  let x : S := x₀.1
  have hzpow_x : zpowers x = P.toSubgroup := by
    apply le_antisymm (zpowers_le.mpr x₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hx₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_x : orderOf x = p := by rw [← card_zpowers, hzpow_x]; exact hP_card
  have hx_powp : x ^ p = 1 := hord_x ▸ pow_orderOf_eq_one x
  have hx_N : x ∈ N := P.le_normalizer x₀.2
  -- Quotient `N ⧸ (P.subgroupOf N)` has card `q`
  let P_N : Subgroup N := P.toSubgroup.subgroupOf N
  have hP_N_norm : P_N.Normal := Subgroup.normal_in_normalizer
  have jg : Nat.card P_N = p :=
    (card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, P.le_normalizer z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hP_card
  have jb : Nat.card (N ⧸ P_N) = q := by
    have hm := P_N.index_mul_card
    rw [index_eq_card, jg, hN_card, mul_comm _ p] at hm
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm
  -- `x` fixes NO coset `q₀ ≠ mk 1` in `S ⧸ N`!
  let q1 : S ⧸ N := QuotientGroup.mk 1
  have jo : ∀ q₀ : S ⧸ N, q₀ ≠ q1 → x • q₀ ≠ q₀ := by
    intro q₀ hq₀_ne hx_fix
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    change QuotientGroup.mk (x * g) = QuotientGroup.mk g at hx_fix
    have hginv : (x * g)⁻¹ * g ∈ N := QuotientGroup.eq.mp hx_fix
    have hu_N : g⁻¹ * x * g ∈ N := by
      have h := N.inv_mem (by simpa [mul_assoc] using hginv)
      simpa [mul_assoc] using h
    let uN : N := ⟨g⁻¹ * x * g, hu_N⟩
    let uQ : N ⧸ P_N := QuotientGroup.mk uN
    have qk : orderOf uQ ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      have hu_p : (g⁻¹ * x * g) ^ p = 1 := by
        let φg : S →* S := MulAut.conj g⁻¹
        have hm := map_pow φg x p
        change g⁻¹ * x ^ p * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ p at hm
        rw [inv_inv, hx_powp] at hm
        simpa [mul_assoc] using hm.symm
      have huN_p : uN ^ p = 1 := Subtype.ext hu_p
      change QuotientGroup.mk (uN ^ p) = QuotientGroup.mk 1
      rw [huN_p]
    have qn : orderOf uQ ∣ q := jb ▸ orderOf_dvd_natCard uQ
    have hu_ord1 : orderOf uQ = 1 := Nat.eq_one_of_dvd_coprimes hpq_cop qk qn
    have huQ_1 : QuotientGroup.mk (s := P_N) uN = QuotientGroup.mk 1 := orderOf_eq_one_iff.mp hu_ord1
    have hu_P : g⁻¹ * x * g ∈ P.toSubgroup := by
      have h1 := P_N.inv_mem (QuotientGroup.eq.mp huQ_1)
      have h2 : uN ∈ P_N := by simpa using h1
      exact h2
    let _ : Fintype P.toSubgroup := ofFinite _
    let conjG (z : P.toSubgroup) : P.toSubgroup :=
      ⟨g⁻¹ * z.1 * g, by
        have hz_x : z.1 ∈ zpowers x := hzpow_x.symm ▸ z.2
        obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hz_x
        rw [← hn]
        let φg : S →* S := MulAut.conj g⁻¹
        have hm := map_zpow φg x n
        change g⁻¹ * x ^ n * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ n at hm
        rw [inv_inv] at hm
        rw [hm]
        exact P.toSubgroup.zpow_mem hu_P n⟩
    have j4 : Function.Injective conjG := fun a b h => by
      have heq : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congrArg Subtype.val h
      apply Subtype.ext
      calc a.1 = g * (g⁻¹ * a.1 * g) * g⁻¹ := by group
        _ = g * (g⁻¹ * b.1 * g) * g⁻¹ := by rw [heq]
        _ = b.1 := by group
    have j6 : Function.Bijective conjG :=
      (Fintype.bijective_iff_injective_and_card conjG).mpr ⟨j4, rfl⟩
    have hg_N : g ∈ N := by
      change g ∈ normalizer (P.toSubgroup : Set S)
      rw [mem_normalizer_iff]
      intro y; constructor
      · intro hy
        obtain ⟨z, hz⟩ := j6.2 ⟨y, hy⟩
        have hzy : g⁻¹ * z.1 * g = y := congrArg Subtype.val hz
        have hgy : g * y * g⁻¹ = z.1 := by rw [← hzy]; group
        rw [hgy]; exact z.2
      · intro hy
        have h := (conjG ⟨g * y * g⁻¹, hy⟩).2
        change g⁻¹ * (g * y * g⁻¹) * g ∈ P.toSubgroup at h
        rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group] at h
    apply hq₀_ne
    change QuotientGroup.mk g = QuotientGroup.mk 1
    rw [QuotientGroup.eq]
    simpa using N.inv_mem hg_N
  -- Pick involution `t ∈ N` (`2 ∣ p * q`)
  let _ : Fintype N := ofFinite _
  have h2_N : 2 ∣ Fintype.card N := by
    rw [← card_eq_fintype_card, hN_card]
    exact dvd_mul_of_dvd_right hq_even p
  obtain ⟨t₀, ht₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_N
  let t : S := t₀.1
  have ht_N : t ∈ N := t₀.2
  have hord_t : orderOf t = 2 :=
    (orderOf_injective N.subtype Subtype.val_injective t₀).trans ht₀_ord
  have ht_ne1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at hord_t; omega
  have ht_sq : t ^ 2 = 1 := hord_t ▸ pow_orderOf_eq_one t
  -- `⟨t⟩` (`2`-group!) fixes `q1` and at least one `q₀ ≠ q1` (since `|(S ⧸ N) \ {q1}| = p` is odd!)
  let T : Subgroup S := zpowers t
  have hT_card : Nat.card T = 2 := by rw [card_zpowers, hord_t]
  have jh : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hT_card)
  have hT_le_N : T ≤ N := zpowers_le.mpr ht_N
  have qh : ∀ g : T, g • q1 = q1 := fun g => by
    change QuotientGroup.mk (g.1 * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using N.inv_mem (hT_le_N g.2)
  let X_compl := {q : S ⧸ N // q ≠ q1}
  let _ : MulAction T X_compl :=
    { smul := fun g q => ⟨g • q.1, fun h => q.2 (by
        have h1 : g⁻¹ • (g • q.1) = g⁻¹ • q1 := congrArg (fun z => g⁻¹ • z) h
        rw [inv_smul_smul, qh g⁻¹] at h1; exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul T q.1)
      mul_smul := fun g₁ g₂ q => Subtype.ext (mul_smul g₁ g₂ q.1) }
  let _ : Fintype (S ⧸ N) := ofFinite _
  let _ : Fintype X_compl := ofFinite _
  have hcard_Q : Fintype.card (S ⧸ N) = p + 1 := by
    rw [← card_eq_fintype_card, ← index_eq_card, hN_idx]
  have hcard_X : Fintype.card X_compl = p := by
    have hsum : Fintype.card ({q : S ⧸ N // q = q1} ⊕ X_compl) = Fintype.card (S ⧸ N) :=
      Fintype.card_congr (sumCompl (fun q : S ⧸ N => q = q1))
    rw [Fintype.card_sum, Fintype.card_unique, hcard_Q] at hsum; omega
  have qq : Fintype.card X_compl ≡ Fintype.card (MulAction.fixedPoints T X_compl) [MOD 2] := by
    simpa [card_eq_fintype_card] using jh.card_modEq_card_fixedPoints X_compl
  have jw : 0 < Fintype.card (MulAction.fixedPoints T X_compl) := by
    rw [hcard_X] at qq
    have hm : p % 2 = Fintype.card (MulAction.fixedPoints T X_compl) % 2 := qq
    omega
  obtain ⟨⟨⟨q₀, hq₀_ne⟩, hq₀_fix⟩⟩ : Nonempty (MulAction.fixedPoints T X_compl) :=
    Fintype.card_pos_iff.mp jw
  have qc₀ : t • q₀ = q₀ :=
    congrArg Subtype.val (hq₀_fix ⟨t, mem_zpowers t⟩)
  have qj : t • q1 = q1 := qh ⟨t, mem_zpowers t⟩
  -- `P` acts transitively on `X_compl` (`p` points: `(x ^ i) • q₀` for `i : Fin p` are distinct!)
  let orbMap (i : Fin p) : X_compl :=
    ⟨(x ^ i.val) • q₀, fun h => hq₀_ne (by
      have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • q1 :=
        congrArg (fun z => (x ^ i.val)⁻¹ • z) h
      rw [inv_smul_smul] at h1
      have hq1 : (x ^ i.val)⁻¹ • q1 = q1 := by
        change QuotientGroup.mk ((x ^ i.val)⁻¹ * 1) = QuotientGroup.mk 1
        rw [mul_one, QuotientGroup.eq]
        simpa using N.pow_mem hx_N i.val
      exact h1.trans hq1)⟩
  have qw : Function.Injective orbMap := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    by_contra hne
    have hdiff_pos : 0 < j.val - i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have jt : j.val - i.val < p := by omega
    have hfix_d : (x ^ (j.val - i.val)) • q₀ = q₀ := by
      have heq : (x ^ i.val) • q₀ = (x ^ j.val) • q₀ := congrArg Subtype.val hij
      have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • ((x ^ j.val) • q₀) :=
        congrArg (fun z => (x ^ i.val)⁻¹ • z) heq
      rw [inv_smul_smul, ← mul_smul] at h1
      have hpow_d : (x ^ i.val)⁻¹ * x ^ j.val = x ^ (j.val - i.val) := by
        apply mul_left_cancel (a := x ^ i.val)
        calc x ^ i.val * ((x ^ i.val)⁻¹ * x ^ j.val) = x ^ j.val := by group
          _ = x ^ (i.val + (j.val - i.val)) := by rw [Nat.add_sub_of_le hle]
          _ = x ^ i.val * x ^ (j.val - i.val) := pow_add _ _ _
      rw [hpow_d] at h1
      exact h1.symm
    -- Since `0 < d < p` and `p` is prime, `gcd(d, p) = 1`, so `orderOf (x ^ d) = p`? Even simpler:
    -- `Subgroup.zpowers (x ^ d) ≤ P` has `x ^ d ≠ 1`, so `zpowers (x ^ d) = P`, hence `x ∈ zpowers (x ^ d)`!
    let d := j.val - i.val
    have hxd_ne1 : x ^ d ≠ 1 := by
      intro h1
      have hdvd : p ∣ d := hord_x ▸ orderOf_dvd_of_pow_eq_one h1
      have := Nat.eq_zero_of_dvd_of_lt hdvd jt
      omega
    have hxd_ord : orderOf (x ^ d) = p := by
      have hp_pow : (x ^ d) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx_powp, one_pow]
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp_pow) with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hxd_ne1
      · exact hp_eq
    have hz_eq : zpowers (x ^ d) = P.toSubgroup :=
      z2 (zpowers_le.mpr (P.toSubgroup.pow_mem x₀.2 d))
        (by rw [card_zpowers, hxd_ord, hP_card])
    have jn : x ∈ zpowers (x ^ d) := hz_eq.symm ▸ x₀.2
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp jn
    have jc : ∀ n : ℤ, ((x ^ d) ^ n) • q₀ = q₀ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, mul_smul, hfix_d, ih]
      | pred k ih =>
        have hinv : (x ^ d)⁻¹ • q₀ = q₀ := by
          have h := congrArg (fun z => (x ^ d)⁻¹ • z) hfix_d
          rw [inv_smul_smul] at h; exact h.symm
        rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    have hx_fix : x • q₀ = q₀ := by rw [← hm]; exact jc m
    exact jo q₀ hq₀_ne hx_fix
  have qt : Function.Bijective orbMap :=
    (Fintype.bijective_iff_injective_and_card orbMap).mpr
      ⟨qw, by rw [Fintype.card_fin, hcard_X]⟩
  -- Determine `t * x * t⁻¹ ∈ P = zpowers x`: since `t^2 = 1`, `r^2 ≡ 1 (mod p)` => `r = 1` or `r = p - 1`!
  let powpMap (i : Fin p) : P.toSubgroup := ⟨x ^ i.val, P.toSubgroup.pow_mem x₀.2 i.val⟩
  have qg : Function.Injective powpMap := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : x ^ i.val = x ^ j.val := congrArg Subtype.val hij
    have hsub : x ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := x ^ i.val)
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    have hd : p ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x] at hd0
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
  let _ : Fintype P.toSubgroup := ofFinite _
  have jk : Function.Bijective powpMap :=
    (Fintype.bijective_iff_injective_and_card powpMap).mpr
      ⟨qg, by rw [Fintype.card_fin, ← card_eq_fintype_card,
        show Nat.card P.toSubgroup = p from hP_card]⟩
  obtain ⟨r, hr⟩ := jk.2 ⟨t * x * t⁻¹, (mem_normalizer_iff.mp ht_N x).mp x₀.2⟩
  have hr_eq : t * x * t⁻¹ = x ^ r.val := (congrArg Subtype.val hr).symm
  have htx_pow : ∀ k : ℕ, t * x ^ k = x ^ (r.val * k) * t := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have htx1 : t * x = x ^ r.val * t := by
        calc t * x = (t * x * t⁻¹) * t := by group
          _ = x ^ r.val * t := by rw [hr_eq]
      calc t * x ^ (k + 1) = (t * x ^ k) * x := by rw [pow_succ, mul_assoc]
        _ = x ^ (r.val * k) * (t * x) := by rw [ih, mul_assoc]
        _ = x ^ (r.val * k) * (x ^ r.val * t) := by rw [htx1]
        _ = x ^ (r.val * (k + 1)) * t := by rw [Nat.mul_succ, pow_add, mul_assoc]
  have hr2_mod : (r.val * r.val) % p = 1 := by
    have h1 : x ^ (r.val * r.val) = x := by
      calc x ^ (r.val * r.val)
          = x ^ (r.val * r.val) * t ^ 2 := by rw [ht_sq, mul_one]
        _ = (x ^ (r.val * r.val) * t) * t := by rw [sq, mul_assoc]
        _ = (t * x ^ r.val) * t := by rw [← htx_pow r.val]
        _ = t * (x ^ (r.val * 1) * t) := by rw [mul_one, mul_assoc]
        _ = t * (t * x ^ 1) := by rw [← htx_pow 1]
        _ = t ^ 2 * x := by rw [pow_one, sq, mul_assoc]
        _ = x := by rw [ht_sq, one_mul]
    have hp_gt1 : 1 < p := hp.one_lt
    have h2 : powpMap ⟨(r.val * r.val) % p, mod_lt _ hp.pos⟩ = powpMap ⟨1, hp_gt1⟩ := by
      apply Subtype.ext
      change x ^ ((r.val * r.val) % p) = x ^ 1
      rw [zn hx_powp, h1, pow_one]
    exact congrArg Fin.val (qg h2)
  -- Since `p` is prime and `r < p`, `p ∣ (r - 1) * (r + 1)` => `r = 1` or `r = p - 1`!
  have k4 : r.val = 1 ∨ r.val = p - 1 := by
    have jm : p ∣ (r.val - 1) * (r.val + 1) := by
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0
        have hr0 : r.val = 0 := by omega
        rw [hr0, zero_mul, Nat.zero_mod] at hr2_mod; omega
      have js : (r.val - 1) * (r.val + 1) = r.val * r.val - 1 := by
        zify [hr_ge1, show 1 ≤ r.val * r.val by nlinarith]; ring
      rw [js]
      have hmod1 : 1 ≡ r.val * r.val [MOD p] :=
        (Nat.mod_eq_of_lt hp.one_lt).trans hr2_mod.symm
      exact (Nat.modEq_iff_dvd' (by nlinarith)).mp hmod1
    rcases hp.dvd_mul.mp jm with hd1 | hd2
    · left
      have hr_lt : r.val < p := r.isLt
      have h0 := Nat.eq_zero_of_dvd_of_lt hd1 (by omega)
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0'; have hr0 : r.val = 0 := by omega
        rw [hr0, zero_mul, Nat.zero_mod] at hr2_mod; omega
      omega
    · right
      have heq_p : r.val + 1 = p := le_antisymm (by have := r.isLt; omega) (le_of_dvd (by omega) hd2)
      omega
  -- Embed `S` into `Equiv.Perm (S ⧸ N)` (`sign = 1`!)
  let φ₀ : S →* Equiv.Perm (S ⧸ N) := MulAction.toPermHom S (S ⧸ N)
  have hφ₀_inj : Function.Injective φ₀ := zc N zs
  have hsign_t : Equiv.Perm.sign (φ₀ t) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ₀
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have ht_ker : t ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp ht_ker
  rcases k4 with hr1 | hr_pm1
  · -- `r.val = 1` => `φ₀ t` fixes `q1` and every `(x ^ i) • q₀`, so `φ₀ t = 1` => `t = 1`!
    have hφt_one : φ₀ t = 1 := by
      apply Equiv.ext; intro q
      by_cases hq : q = q1
      · rw [hq]; exact qj
      · obtain ⟨i, hi⟩ := qt.2 ⟨q, hq⟩
        have hqi : (x ^ i.val) • q₀ = q := congrArg Subtype.val hi
        rw [← hqi]
        change t • ((x ^ i.val) • q₀) = (x ^ i.val) • q₀
        rw [← mul_smul, htx_pow i.val, hr1, one_mul, mul_smul, qc₀]
    exact ht_ne1 (hφ₀_inj (hφt_one.trans (map_one φ₀).symm))
  · -- `r.val = p - 1`: count fixed points of `φ₀ t` on `S ⧸ N`!
    -- On `q1`: fixed! On `(x ^ i) • q₀` (`i : Fin p`): `t • ((x ^ i) • q₀) = (x ^ ((p - 1) * i % p)) • q₀`,
    -- which equals `(x ^ i) • q₀` iff `(p - 1) * i ≡ i (mod p)` iff `2 * i ≡ 0 (mod p)` iff `i = 0`!
    -- So `Function.fixedPoints (φ₀ t)` has EXACTLY `2` elements (`q1` and `q₀`)!
    -- By `Equiv.Perm.sign_of_pow_two_eq_one`, `sign (φ₀ t) = (-1) ^ ((p + 1 - 2) / 2) = (-1) ^ ((p - 1) / 2) = -1` (since `p % 4 = 3`), contradiction!
    have qa : ∀ q : S ⧸ N, φ₀ t q = q ↔ q = q1 ∨ q = q₀ := by
      intro q
      constructor
      · intro hfix
        by_cases hq : q = q1
        · exact Or.inl hq
        · right
          obtain ⟨i, hi⟩ := qt.2 ⟨q, hq⟩
          have hqi : (x ^ i.val) • q₀ = q := congrArg Subtype.val hi
          have hact : (x ^ (((p - 1) * i.val) % p)) • q₀ = (x ^ i.val) • q₀ := by
            rw [zn hx_powp, ← hr_pm1]
            calc x ^ (r.val * i.val) • q₀
                = (x ^ (r.val * i.val) * t) • q₀ := by rw [mul_smul, qc₀]
              _ = (t * x ^ i.val) • q₀ := by rw [htx_pow i.val]
              _ = t • ((x ^ i.val) • q₀) := mul_smul _ _ _
              _ = (x ^ i.val) • q₀ := by rw [hqi]; exact hfix
          have heq_orb : orbMap ⟨((p - 1) * i.val) % p, mod_lt _ hp.pos⟩ = orbMap i :=
            Subtype.ext hact
          have hmod_eq : ((p - 1) * i.val) % p = i.val := congrArg Fin.val (qw heq_orb)
          have hi0 : i.val = 0 := by
            have h2i_dvd : p ∣ 2 * i.val := by
              have hsum : (p - 1) * i.val + i.val = p * i.val := by
                have hp1 : 1 ≤ p := hp.pos
                zify [hp1]; ring
              have h1 : (((p - 1) * i.val) % p + i.val) % p = (p * i.val) % p := by
                rw [Nat.mod_add_mod, hsum]
              rw [hmod_eq, Nat.mul_mod_right, ← two_mul] at h1
              exact Nat.dvd_of_mod_eq_zero h1
            have hcop2p : Nat.Coprime p 2 :=
              (hp.coprime_iff_not_dvd).mpr fun hd => by
                have := le_of_dvd (by decide) hd
                omega
            exact Nat.eq_zero_of_dvd_of_lt (hcop2p.dvd_of_dvd_mul_left h2i_dvd) i.isLt
          rw [← hqi, hi0, pow_zero, one_smul]
      · rintro (rfl | rfl)
        · exact qj
        · exact qc₀
    have j7 : Fintype.card (fixedPoints (φ₀ t)) = 2 := by
      have hq1_fp : q1 ∈ fixedPoints (φ₀ t) := (qa q1).mpr (Or.inl rfl)
      have hq₀_fp : q₀ ∈ fixedPoints (φ₀ t) := (qa q₀).mpr (Or.inr rfl)
      let eFix : Fin 2 ≃ fixedPoints (φ₀ t) :=
        { toFun := fun k => if k = 0 then ⟨q1, hq1_fp⟩ else ⟨q₀, hq₀_fp⟩
          invFun := fun z => if z.1 = q1 then 0 else 1
          left_inv := fun k => by
            fin_cases k
            · simp
            · simp [hq₀_ne]
          right_inv := fun ⟨z, hz⟩ => by
            rcases (qa z).mp hz with rfl | rfl
            · simp
            · simp [hq₀_ne] }
      exact (Fintype.card_congr eFix).symm.trans (Fintype.card_fin 2)
    have hφt_sq : (φ₀ t) ^ 2 = 1 := by rw [← map_pow, ht_sq, map_one]
    have zp := Equiv.Perm.sign_of_pow_two_eq_one hφt_sq
    rw [hcard_Q, j7, hsign_t] at zp
    have jr : Odd ((p + 1 - 2) / 2) := by
      refine ⟨(p - 3) / 4, ?_⟩
      omega
    rw [jr.neg_one_pow] at zp
    exact absurd zp (by decide)

lemma zx {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 264) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Finite (Sylow 11 S) := z7 S 11
  have hge2 : 2 ≤ Nat.card (Sylow 11 S) := z6 hnc (by omega)
  let P : Sylow 11 S := Classical.arbitrary _
  have hP_card : Nat.card P = 11 :=
    z1 11 1 24 (by decide) (by decide) hcard P
  have hidx : P.toSubgroup.index = 24 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 11 S) ∣ 24 := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 11 S) % 11 = 1 := card_sylow_modEq_one 11 S
  have hn11 : Nat.card (Sylow 11 S) = 12 := by
    have hle : Nat.card (Sylow 11 S) ≤ 24 := le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 11 S)
    interval_cases c <;> omega
  let N := normalizer (P : Set S)
  have hN_idx : N.index = 12 := (Sylow.card_eq_index_normalizer P).symm.trans hn11
  have hN_card : Nat.card N = 11 * 2 := by
    have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
  exact z9 hnc (p := 11) (q := 2)
    (by decide) (by decide) (by decide) (by decide) P hP_card hN_idx hN_card

lemma q0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 336) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Finite (Sylow 7 S) := z7 S 7
  have hge2 : 2 ≤ Nat.card (Sylow 7 S) := z6 hnc (by omega)
  let P : Sylow 7 S := Classical.arbitrary _
  have hP_card : Nat.card P = 7 :=
    z1 7 1 48 (by decide) (by decide) hcard P
  have hidx : P.toSubgroup.index = 48 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 7 S) ∣ 48 := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
  have hn7 : Nat.card (Sylow 7 S) = 8 := by
    have hle : Nat.card (Sylow 7 S) ≤ 48 := le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 7 S)
    interval_cases c <;> omega
  let N := normalizer (P : Set S)
  have hN_idx : N.index = 8 := (Sylow.card_eq_index_normalizer P).symm.trans hn7
  have hN_card : Nat.card N = 7 * 6 := by
    have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
  exact z9 hnc (p := 7) (q := 6)
    (by decide) (by decide) (by decide) (by decide) P hP_card hN_idx hN_card

/- Special Case 6: `|S| = 288 = 2 ^ 5 * 3 ^ 2` via Steiner Triple Contradiction (`6 ∣ 20`) on `Fix(d)` -/

lemma z4 {G : Type*} [Group G] {p : ℕ}
    {P K N : Subgroup G} (hP : IsPGroup p P) (hKP : K ≤ P) (hKN : K ≤ N) :
    IsPGroup p (K.subgroupOf N) :=
  (hP.to_subgroup (K.subgroupOf P)).of_equiv
    { toFun := fun z => ⟨⟨z.1.1, hKN z.2⟩, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, hKP z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

lemma zy {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 288) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype S := ofFinite S
  let _ : Finite (Sylow 2 S) := z7 S 2
  let _ : Fintype (Sylow 2 S) := ofFinite _
  -- 1) Every proper subgroup `H < S` has `Nat.card H ≤ 36` (`8 ≤ H.index` since `576 ∣ H.index!`)
  have q7 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 36 := by
    intro H hH
    have hdvd := z5 hnc H hH
    rw [hcard] at hdvd
    have k9 : 8 ≤ H.index := by
      by_contra hlt8
      set idx := H.index
      interval_cases idx <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    have h8 : 8 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ k9
    omega
  -- 2) `n_2 = 9`, and `N_S(P) = P` (`|P| = 32`) for every `P : Sylow 2 S`
  have zd : ∀ P : Sylow 2 S, Nat.card P = 32 := fun P =>
    z1 2 5 9 (by decide) (by decide) hcard P
  have hn2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := z6 hnc (by omega)
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have hP₀_idx : P₀.toSubgroup.index = 9 := by
    have hm := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
    rw [zd P₀, hcard] at hm; omega
  have hn2_eq9 : Nat.card (Sylow 2 S) = 9 := by
    have hdvd : Nat.card (Sylow 2 S) ∣ 9 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hle : Nat.card (Sylow 2 S) ≤ 9 := le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 9 := by
      set c := Nat.card (Sylow 2 S); interval_cases c <;> omega
    rcases hcases with hc3 | hc9
    · exfalso
      let N := normalizer (P₀ : Set S)
      have hN_idx : N.index = 3 := (Sylow.card_eq_index_normalizer P₀).symm.trans hc3
      have zs : N ≠ ⊤ := by intro htop; rw [htop, index_top] at hN_idx; omega
      have hN_card : Nat.card N = 96 := by
        have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
      have := q7 N zs
      omega
    · exact hc9
  have qd : ∀ P : Sylow 2 S, normalizer (P : Set S) = P.toSubgroup := by
    intro P
    let N := normalizer (P : Set S)
    have hN_idx : N.index = 9 := (Sylow.card_eq_index_normalizer P).symm.trans hn2_eq9
    have hN_card : Nat.card N = 32 := by
      have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
    exact (z2 P.le_normalizer ((zd P).trans hN_card.symm)).symm
  -- 3) For ALL `P, Q : Sylow 2 S`, `4 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup)` (product pigeonhole `1024 > 3 * 288`)
  have zw : ∀ P Q : Sylow 2 S, 4 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) := by
    intro P Q
    let _ : Fintype P.toSubgroup := ofFinite _
    let _ : Fintype Q.toSubgroup := ofFinite _
    let mulPQ (ab : P.toSubgroup × Q.toSubgroup) : S := ab.1.1 * ab.2.1
    let fibCard (s : S) : ℕ := Fintype.card {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}
    have hsum : ∑ s : S, fibCard s = 1024 := by
      have hsig : Fintype.card (Σ s : S, {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}) =
          Fintype.card (P.toSubgroup × Q.toSubgroup) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv mulPQ)
      rw [Fintype.card_sigma, Fintype.card_prod, ← card_eq_fintype_card,
        ← card_eq_fintype_card, show Nat.card P.toSubgroup = 32 from zd P,
        show Nat.card Q.toSubgroup = 32 from zd Q] at hsig
      exact hsig
    obtain ⟨s₀, _, hs₀_sup⟩ := Finset.exists_mem_eq_sup univ ⟨1, mem_univ 1⟩ fibCard
    set M := fibCard s₀
    have h1024_le : 1024 ≤ 288 * M := by
      have hcardS : (univ : Finset S).card = 288 := by
        rw [Finset.card_univ, ← card_eq_fintype_card, hcard]
      rw [← hsum, ← hcardS]
      calc ∑ s ∈ univ, fibCard s
          ≤ ∑ _s ∈ (univ : Finset S), M := Finset.sum_le_sum fun s _ => by
              rw [← hs₀_sup]; exact le_sup (f := fibCard) (mem_univ s)
        _ = (univ : Finset S).card * M := by rw [sum_const, smul_eq_mul]
    have hM_ge4 : 4 ≤ fibCard s₀ := by change 4 ≤ M; omega
    obtain ⟨ab₀⟩ : Nonempty {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) hM_ge4)
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    let _ : Fintype D := ofFinite _
    let toD (ab : {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀}) : D :=
      ⟨ab₀.1.1.1⁻¹ * ab.1.1.1, P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ab₀.1.1.2) ab.1.1.2, by
        have h0 : ab₀.1.1.1 * ab₀.1.2.1 = s₀ := ab₀.2
        have h1 : ab.1.1.1 * ab.1.2.1 = s₀ := ab.2
        have heq : ab₀.1.1.1⁻¹ * ab.1.1.1 = ab₀.1.2.1 * ab.1.2.1⁻¹ := by
          apply mul_left_cancel (a := ab₀.1.1.1)
          apply mul_right_cancel (b := ab.1.2.1)
          calc ab₀.1.1.1 * (ab₀.1.1.1⁻¹ * ab.1.1.1) * ab.1.2.1
              = ab.1.1.1 * ab.1.2.1 := by group
            _ = ab₀.1.1.1 * ab₀.1.2.1 := h1.trans h0.symm
            _ = ab₀.1.1.1 * (ab₀.1.2.1 * ab.1.2.1⁻¹) * ab.1.2.1 := by group
        rw [heq]
        exact Q.toSubgroup.mul_mem ab₀.1.2.2 (Q.toSubgroup.inv_mem ab.1.2.2)⟩
    have jz : Function.Injective toD := by
      intro x₁ x₂ hx
      have ha : x₁.1.1.1 = x₂.1.1.1 := mul_left_cancel (congrArg Subtype.val hx)
      have hb : x₁.1.2.1 = x₂.1.2.1 := by
        have h1 : x₁.1.1.1 * x₁.1.2.1 = x₂.1.1.1 * x₂.1.2.1 := x₁.2.trans x₂.2.symm
        rw [ha] at h1
        exact mul_left_cancel h1
      apply Subtype.ext
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    have hM_le_D : fibCard s₀ ≤ Nat.card D := by
      rw [card_eq_fintype_card]
      exact Fintype.card_le_of_injective toD jz
    change 4 ≤ Nat.card D
    omega
  -- Helper: if `D < P.toSubgroup` for `P : Sylow 2 S`, then `2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ N_S(D))`
  have zj : ∀ (P : Sylow 2 S) (D : Subgroup S),
      D ≤ P.toSubgroup → Nat.card D < 32 →
      2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ normalizer (D : Set S) : Subgroup S) := by
    intro P D hDP hD_lt
    let DP : Subgroup P.toSubgroup := D.subgroupOf P.toSubgroup
    have k2 : Nat.card DP = Nat.card D :=
      card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hDP z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have j2 : DP ≠ ⊤ := by
      intro htop
      rw [htop, card_top, show Nat.card P.toSubgroup = 32 from zd P] at k2
      omega
    have : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
    have hnc_P : NormalizerCondition P.toSubgroup := Group.normalizerCondition_of_isNilpotent
    let NP_D : Subgroup P.toSubgroup := normalizer (DP : Set P.toSubgroup)
    have qf : DP < NP_D := lt_of_le_of_ne DP.le_normalizer fun heq =>
      j2 (normalizerCondition_iff_only_full_group_self_normalizing.mp hnc_P DP heq.symm)
    let PN : Subgroup S := P.toSubgroup ⊓ normalizer (D : Set S)
    have hmap_le : NP_D.map P.toSubgroup.subtype ≤ PN := by
      rintro g ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_⟩
      change u.1 ∈ normalizer (D : Set S)
      rw [mem_normalizer_iff]
      intro z; constructor
      · intro hz
        have h1 := (mem_normalizer_iff.mp hu ⟨z, hDP hz⟩).mp hz
        exact h1
      · intro hz
        have huz_P : u.1 * z * u.1⁻¹ ∈ P.toSubgroup := hDP hz
        have hz_P : z ∈ P.toSubgroup := by
          have h := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem u.2) huz_P) u.2
          simpa [mul_assoc] using h
        exact (mem_normalizer_iff.mp hu ⟨z, hz_P⟩).mpr hz
    have hNP_card_lt : Nat.card D < Nat.card PN := by
      obtain ⟨u, hu_NP, hu_not_DP⟩ : ∃ u ∈ NP_D, u ∉ DP := by
        by_contra! hall
        exact qf.ne (le_antisymm qf.le hall)
      have qs : D ≤ PN := le_inf hDP D.le_normalizer
      have hu_PN : u.1 ∈ PN := hmap_le ⟨u, hu_NP, rfl⟩
      have k8 : u.1 ∉ D := hu_not_DP
      by_contra hle_card
      have jy := z2 qs
        (le_antisymm (card_le_of_le qs) (by omega))
      exact k8 (jy ▸ hu_PN)
    have jd : Nat.card D ∣ 32 :=
      (zd P) ▸ card_dvd_of_le hDP
    have j9 : Nat.card PN ∣ 32 :=
      (zd P) ▸ card_dvd_of_le inf_le_left
    have hD_le32 : Nat.card D ≤ 32 := le_of_dvd (by decide) jd
    have hPN_le32 : Nat.card PN ≤ 32 := le_of_dvd (by decide) j9
    set cd := Nat.card D
    set cpn := Nat.card PN
    interval_cases cd <;> interval_cases cpn <;> omega
  -- 4) Maximize `|P ⊓ Q|` over distinct Sylow 2-subgroups: prove EVERY `P ≠ Q` has `|P ⊓ Q| = 4` and `|N_S(P ⊓ Q)| = 24`!
  let DistPQ := {pq : Sylow 2 S × Sylow 2 S // pq.1 ≠ pq.2}
  let _ : Fintype DistPQ := ofFinite _
  have : Nontrivial (Sylow 2 S) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← card_eq_fintype_card, hn2_eq9]; decide)
  obtain ⟨P_a, P_b, hPab⟩ := exists_pair_ne (Sylow 2 S)
  let intCard (pq : DistPQ) : ℕ := Nat.card (pq.1.1.toSubgroup ⊓ pq.1.2.toSubgroup : Subgroup S)
  obtain ⟨pq_m, _, hpq_sup⟩ := Finset.exists_mem_eq_sup univ
    ⟨⟨(P_a, P_b), hPab⟩, mem_univ _⟩ intCard
  set k_max := intCard pq_m
  have zq : ∀ pq : DistPQ, intCard pq ≤ k_max := fun pq => by
    rw [← hpq_sup]; exact le_sup (f := intCard) (mem_univ pq)
  -- For ANY `pq : DistPQ` with `intCard pq = k_max`, `6 * k_max ∣ Nat.card (N_S(P ⊓ Q))` and `Nat.card (N_S(P ⊓ Q)) ≤ 36`!
  have zv : ∀ (P Q : Sylow 2 S) (hne : P ≠ Q),
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = k_max →
      6 * k_max ∣ Nat.card (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ∧
      Nat.card (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ≤ 36 := by
    intro P Q hne hk_eq
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hk_D : Nat.card D = k_max := hk_eq
    have hk_ge4 : 4 ≤ k_max := hk_eq ▸ zw P Q
    have hk_lt32 : k_max < 32 := by
      by_contra hge32
      have hle32 : Nat.card D ≤ 32 :=
        le_of_dvd (by decide) ((zd P) ▸ card_dvd_of_le inf_le_left)
      have hc32 : Nat.card D = 32 := by omega
      have hDP_eq : D = P.toSubgroup := z2 inf_le_left (hc32.trans (zd P).symm)
      have hDQ_eq : D = Q.toSubgroup := z2 inf_le_right (hc32.trans (zd Q).symm)
      exact hne (Sylow.ext (hDP_eq.symm.trans hDQ_eq))
    let N : Subgroup S := normalizer (D : Set S)
    have zs : N ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, card_bot] at hk_D; omega
      · rw [hD_top, card_top, hcard] at hk_D; omega
    have hN_le36 : Nat.card N ≤ 36 := q7 N zs
    let PN : Subgroup S := P.toSubgroup ⊓ N
    let QN : Subgroup S := Q.toSubgroup ⊓ N
    have h2k_PN : 2 * k_max ∣ Nat.card PN := hk_D ▸ zj P D inf_le_left (hk_D.symm ▸ hk_lt32)
    have h2k_QN : 2 * k_max ∣ Nat.card QN := hk_D ▸ zj Q D inf_le_right (hk_D.symm ▸ hk_lt32)
    let _ : Finite (Sylow 2 N) := z7 N 2
    let PN_sub : Subgroup N := PN.subgroupOf N
    let QN_sub : Subgroup N := QN.subgroupOf N
    have hPN_pg : IsPGroup 2 PN_sub := z4 P.isPGroup' inf_le_left inf_le_right
    have hQN_pg : IsPGroup 2 QN_sub := z4 Q.isPGroup' inf_le_left inf_le_right
    obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
    obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
    have hT12_ne : T₁ ≠ T₂ := by
      intro hT_eq
      let U : Subgroup S := T₁.toSubgroup.map N.subtype
      have hU_pg : IsPGroup 2 U := T₁.isPGroup'.map N.subtype
      obtain ⟨R, hU_le_R⟩ := hU_pg.exists_le_sylow
      have ja : PN ≤ P.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
      have jl : QN ≤ Q.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
      have hPN_gt : k_max < Nat.card PN := by
        have hpos : 0 < Nat.card PN := Nat.card_pos
        have := le_of_dvd hpos h2k_PN; omega
      have hQN_gt : k_max < Nat.card QN := by
        have hpos : 0 < Nat.card QN := Nat.card_pos
        have := le_of_dvd hpos h2k_QN; omega
      have hPR_eq : P = R := by
        by_contra hPR
        have hle := zq ⟨(P, R), hPR⟩
        have hgt : k_max < intCard ⟨(P, R), hPR⟩ :=
          lt_of_lt_of_le hPN_gt (card_le_of_le ja)
        omega
      have hQR_eq : Q = R := by
        by_contra hQR
        have hle := zq ⟨(Q, R), hQR⟩
        have hgt : k_max < intCard ⟨(Q, R), hQR⟩ :=
          lt_of_lt_of_le hQN_gt (card_le_of_le jl)
        omega
      exact hne (hPR_eq.trans hQR_eq.symm)
    have hn2_N_ge2 : 2 ≤ Nat.card (Sylow 2 N) := by
      have : Nontrivial (Sylow 2 N) := ⟨T₁, T₂, hT12_ne⟩
      exact Finite.one_lt_card
    have h2k_T₁ : 2 * k_max ∣ Nat.card T₁ := by
      have qp : Nat.card PN_sub = Nat.card PN :=
        card_congr
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact h2k_PN.trans (qp.symm ▸ card_dvd_of_le hPN_le_T₁)
    have hidx_gt1 : 1 < T₁.toSubgroup.index := by
      have ju := Sylow.card_dvd_index T₁
      have hpos : 0 < T₁.toSubgroup.index := by
        have hm := T₁.toSubgroup.index_mul_card
        have hcN : 0 < Nat.card N := Nat.card_pos
        by_contra h0; have hz : T₁.toSubgroup.index = 0 := by omega
        rw [hz, zero_mul] at hm; omega
      have := le_of_dvd hpos ju
      omega
    have hnot2_idx : ¬ 2 ∣ T₁.toSubgroup.index := T₁.not_dvd_index
    have qm : T₁.toSubgroup.index ∣ 288 := by
      have h1 : T₁.toSubgroup.index ∣ Nat.card N := Subgroup.index_dvd_card T₁.toSubgroup
      exact h1.trans (hcard ▸ N.card_subgroup_dvd_card)
    have j3 : 3 ∣ T₁.toSubgroup.index := by
      have hle288 := le_of_dvd (by decide) qm
      set idx := T₁.toSubgroup.index
      interval_cases idx <;> omega
    have h6k_N : 6 * k_max ∣ Nat.card N := by
      rw [← T₁.toSubgroup.index_mul_card]
      obtain ⟨a, ha⟩ := j3
      obtain ⟨b, hb⟩ := h2k_T₁
      refine ⟨a * b, ?_⟩
      rw [ha, hb]; ring
    exact ⟨h6k_N, hN_le36⟩
  obtain ⟨h6k_m, hNm_le36⟩ := zv pq_m.1.1 pq_m.1.2 pq_m.2 rfl
  have zm : k_max = 4 := by
    have hk_ge4 : 4 ≤ k_max := zw pq_m.1.1 pq_m.1.2
    have hpos_Nm : 0 < Nat.card (normalizer ((pq_m.1.1.toSubgroup ⊓ pq_m.1.2.toSubgroup : Subgroup S) : Set S)) :=
      Nat.card_pos
    have h6k_le : 6 * k_max ≤ 36 :=
      (le_of_dvd hpos_Nm h6k_m).trans hNm_le36
    have ka : k_max ∣ 32 :=
      zd pq_m.1.1 ▸ card_dvd_of_le inf_le_left
    set km := k_max
    change 4 ≤ km at hk_ge4
    change 6 * km ≤ 36 at h6k_le
    change km ∣ 32 at ka
    have hkm_le6 : km ≤ 6 := by omega
    interval_cases km <;> omega
  have zh : ∀ (P Q : Sylow 2 S), P ≠ Q →
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 4 ∧
      Nat.card (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) = 24 ∧
      Nat.card (Sylow 2 (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S))) = 3 := by
    intro P Q hne
    have hc4 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 4 :=
      le_antisymm (zm ▸ zq ⟨(P, Q), hne⟩) (zw P Q)
    obtain ⟨h24_dvd, hle36⟩ := zv P Q hne (hc4.trans zm.symm)
    rw [zm] at h24_dvd
    let N := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)
    have hpos : 0 < Nat.card N := Nat.card_pos
    have je : 24 ∣ Nat.card N := h24_dvd
    have hc24 : Nat.card N = 24 := by
      obtain ⟨m, hm⟩ := je
      have hle_N : Nat.card N ≤ 36 := hle36
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
    let _ : Finite (Sylow 2 N) := z7 N 2
    let T₀ : Sylow 2 N := Classical.arbitrary _
    have hT₀_card : Nat.card T₀ = 8 :=
      z1 2 3 3 (by decide) (by decide) hc24 T₀
    have hT₀_idx : T₀.toSubgroup.index = 3 := by
      have hm := T₀.toSubgroup.index_mul_card
      change T₀.toSubgroup.index * Nat.card T₀ = Nat.card N at hm
      rw [hT₀_card, hc24] at hm; omega
    have k3 : Nat.card (Sylow 2 N) ∣ 3 := hT₀_idx ▸ Sylow.card_dvd_index T₀
    have hn2_ge2_N : 2 ≤ Nat.card (Sylow 2 N) := by
      by_contra hlt2
      have hsub : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hPN_dvd : 8 ∣ Nat.card (P.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := zj P (P.toSubgroup ⊓ Q.toSubgroup) inf_le_left (by rw [hc4]; decide)
        rwa [hc4] at h0
      let PN_sub : Subgroup N := (P.toSubgroup ⊓ N).subgroupOf N
      have hPN_pg : IsPGroup 2 PN_sub := z4 P.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
      let QN_sub : Subgroup N := (Q.toSubgroup ⊓ N).subgroupOf N
      have hQN_pg : IsPGroup 2 QN_sub := z4 Q.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
      have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
      obtain ⟨R, hU_le_R⟩ := (T₁.isPGroup'.map N.subtype).exists_le_sylow
      have hPN_card_ge8 : 8 ≤ Nat.card (P.toSubgroup ⊓ N : Subgroup S) :=
        le_of_dvd Nat.card_pos hPN_dvd
      have hQN_dvd : 8 ∣ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := zj Q (P.toSubgroup ⊓ Q.toSubgroup) inf_le_right (by rw [hc4]; decide)
        rwa [hc4] at h0
      have hQN_card_ge8 : 8 ≤ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) :=
        le_of_dvd Nat.card_pos hQN_dvd
      have hPR : P = R := by
        by_contra hnePR
        have hcPR := le_antisymm (zm ▸ zq ⟨(P, R), hnePR⟩) (zw P R)
        have hlePR : P.toSubgroup ⊓ N ≤ P.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
        have := card_le_of_le hlePR
        omega
      have hQR : Q = R := by
        by_contra hneQR
        have hcQR := le_antisymm (zm ▸ zq ⟨(Q, R), hneQR⟩) (zw Q R)
        have hleQR : Q.toSubgroup ⊓ N ≤ Q.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
        have := card_le_of_le hleQR
        omega
      exact hne (hPR.trans hQR.symm)
    have hn2_eq3 : Nat.card (Sylow 2 N) = 3 := by
      have hle3 := le_of_dvd (by decide) k3
      set c := Nat.card (Sylow 2 N); interval_cases c <;> omega
    exact ⟨hc4, hc24, hn2_eq3⟩
  -- 5) Pick involution `d ∈ P_a ⊓ P_b` (`orderOf d = 2`), show `{P : Sylow 2 S | d ∈ P}` has card `5`!
  let D₀ : Subgroup S := P_a.toSubgroup ⊓ P_b.toSubgroup
  let _ : Fintype D₀ := ofFinite _
  have h2_D₀ : 2 ∣ Fintype.card D₀ := by
    rw [← card_eq_fintype_card, (zh P_a P_b hPab).1]; decide
  obtain ⟨d₀, hd₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_D₀
  let d : S := d₀.1
  have hord_d : orderOf d = 2 :=
    (orderOf_injective D₀.subtype Subtype.val_injective d₀).trans hd₀_ord
  have hd_ne1 : d ≠ 1 := fun h => by rw [h, orderOf_one] at hord_d; omega
  have hd_sq : d ^ 2 = 1 := hord_d ▸ pow_orderOf_eq_one d
  -- Conjugation action of `S` on `Sylow 2 S` (`9` points): `g • P = P ↔ g ∈ N_S(P) ↔ g ∈ P`!
  let φ_syl : S →* Equiv.Perm (Sylow 2 S) := MulAction.toPermHom S (Sylow 2 S)
  have ze : ∀ (g : S) (P : Sylow 2 S), φ_syl g P = P ↔ g ∈ P.toSubgroup := by
    intro g P
    change g • P = P ↔ g ∈ P.toSubgroup
    rw [← qd P]
    -- `g • P = P ↔ g ∈ normalizer P` (`Sylow.smul_eq_iff_mem_normalizer`!)
    exact Sylow.smul_eq_iff_mem_normalizer
  have hφ_syl_inj : Function.Injective φ_syl := by
    have zt : φ_syl.ker ≠ ⊤ := by
      intro htop
      -- If `φ_syl.ker = ⊤`, every `g : S` lies in `P_a`, so `P_a = ⊤`, impossible (`32 ≠ 288`)!
      have hP_top : P_a.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ => by
        have hg : φ_syl g P_a = P_a := by rw [MonoidHom.mem_ker.mp (htop ▸ mem_top g)]; rfl
        exact (ze g P_a).mp hg
      have hc := zd P_a
      change Nat.card P_a.toSubgroup = 32 at hc
      rw [hP_top, card_top, hcard] at hc; omega
    have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ_syl.ker inferInstance).resolve_right zt
    exact (MonoidHom.ker_eq_bot_iff φ_syl).mp hbot
  have hsign_d : Equiv.Perm.sign (φ_syl d) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ_syl
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have hd_ker : d ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hd_ker
  let F := fixedPoints (φ_syl d)
  have hPa_F : P_a ∈ F := (ze d P_a).mpr d₀.2.1
  have hPb_F : P_b ∈ F := (ze d P_b).mpr d₀.2.2
  have hr_ge2 : 2 ≤ Fintype.card F := by
    have : Nontrivial F := ⟨⟨P_a, hPa_F⟩, ⟨P_b, hPb_F⟩, fun h => hPab (congrArg Subtype.val h)⟩
    exact Fintype.one_lt_card
  have q4 : Fintype.card (Sylow 2 S) = 9 := by
    rw [← card_eq_fintype_card, hn2_eq9]
  have hr_lt9 : Fintype.card F < 9 := by
    by_contra hge9
    have hge9' : 9 ≤ Fintype.card F := not_lt.mp hge9
    have hle9 : Fintype.card F ≤ 9 := by
      have := Fintype.card_le_of_injective (Subtype.val : F → Sylow 2 S) Subtype.val_injective
      rwa [q4] at this
    have k0 : ∀ P : Sylow 2 S, φ_syl d P = P := by
      have hbij : Function.Bijective (Subtype.val : F → Sylow 2 S) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subtype.val_injective, (le_antisymm hle9 hge9').trans q4.symm⟩
      intro P; obtain ⟨z, rfl⟩ := hbij.2 P; exact z.2
    have hφd_one : φ_syl d = 1 := Equiv.ext k0
    exact hd_ne1 (hφ_syl_inj (hφd_one.trans (map_one φ_syl).symm))
  have hr_odd : Fintype.card F % 2 = 1 := by
    let Td : Subgroup S := zpowers d
    have hTd_pg : IsPGroup 2 Td := IsPGroup.of_card (n := 1) (by rw [pow_one, card_zpowers, hord_d])
    have hmod : Nat.card (Sylow 2 S) ≡ Nat.card (MulAction.fixedPoints Td (Sylow 2 S)) [MOD 2] :=
      hTd_pg.card_modEq_card_fixedPoints (Sylow 2 S)
    have hset_eq : MulAction.fixedPoints Td (Sylow 2 S) = F := by
      ext P; constructor
      · intro hP; exact hP ⟨d, mem_zpowers d⟩
      · intro hP ⟨g, hg⟩
        change g • P = P
        obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hg
        clear hg
        have hdP : d • P = P := hP
        induction n with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, mul_smul, hdP, ih]
        | pred k ih =>
          have hd_inv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by rwa [← sq])
          rw [zpow_sub, zpow_one, mul_smul, hd_inv, hdP, ih]
    rw [hn2_eq9, hset_eq, card_eq_fintype_card] at hmod
    have hm : 9 % 2 = Fintype.card F % 2 := hmod
    omega
  have hr_eq5 : Fintype.card F = 5 := by
    have hφd_sq : (φ_syl d) ^ 2 = 1 := by rw [← map_pow, hd_sq, map_one]
    set r := Fintype.card F
    have qx : (1 : ℤˣ) = (-1) ^ ((9 - r) / 2) := by
      have hs := Equiv.Perm.sign_of_pow_two_eq_one hφd_sq
      rwa [q4, hsign_d] at hs
    interval_cases r
    · exact absurd hr_odd (by decide)
    · exact absurd qx (by decide)
    · exact absurd hr_odd (by decide)
    · rfl
    · exact absurd hr_odd (by decide)
    · exact absurd qx (by decide)
    · exact absurd hr_odd (by decide)
  -- 6) Final Steiner triple contradiction (`6 ∣ 20`):
  -- Let `FPairs := {pq : F × F // pq.1 ≠ pq.2}` (`Fintype.card FPairs = 5 * 4 = 20`)!
  -- Group `FPairs` by `intSub pq := pq.1.1.toSubgroup ⊓ pq.2.1.toSubgroup : Subgroup S`!
  -- Show EVERY nonempty fiber of `intSub` has cardinality `3 * 2 = 6`, so `6 ∣ 20`, contradiction!
  let FPairs := {pq : F × F // pq.1 ≠ pq.2}
  let _ : Fintype FPairs := ofFinite _
  have qo : Fintype.card FPairs = 20 := by
    have hsum : Fintype.card ({pq : F × F // pq.1 = pq.2} ⊕ FPairs) = Fintype.card (F × F) :=
      Fintype.card_congr (sumCompl (fun pq : F × F => pq.1 = pq.2))
    have hdiag : Fintype.card {pq : F × F // pq.1 = pq.2} = Fintype.card F :=
      Fintype.card_congr
        { toFun := fun pq => pq.1.1
          invFun := fun u => ⟨(u, u), rfl⟩
          left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_sum, hdiag, Fintype.card_prod, hr_eq5] at hsum
    omega
  let intSub (pq : FPairs) : Subgroup S := pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup
  let Im := Set.range intSub
  let _ : Fintype Im := ofFinite _
  let q6 (pq : FPairs) : Im := ⟨intSub pq, ⟨pq, rfl⟩⟩
  have j5 : ∀ D_im : Im, Fintype.card {pq : FPairs // q6 pq = D_im} = 6 := by
    rintro ⟨D', pq₀, rfl⟩
    let P₁ := pq₀.1.1.1
    let Q₁ := pq₀.1.2.1
    have k6 : P₁ ≠ Q₁ := fun h => pq₀.2 (Subtype.ext h)
    obtain ⟨hD'_card4, hND'_card24, hn2_ND'_eq3⟩ := zh P₁ Q₁ k6
    let ND' := normalizer ((P₁.toSubgroup ⊓ Q₁.toSubgroup : Subgroup S) : Set S)
    let _ : Finite (Sylow 2 ND') := z7 ND' 2
    let _ : Fintype (Sylow 2 ND') := ofFinite _
    -- Bijection between `{R : F // P₁ ⊓ Q₁ ≤ R.1.toSubgroup}` and `Sylow 2 ND'` (card `3`)!
    let D'_val : Subgroup S := P₁.toSubgroup ⊓ Q₁.toSubgroup
    have hD'_val_card4 : Nat.card D'_val = 4 := hD'_card4
    have hd_mem_D' : d ∈ D'_val :=
      ⟨(ze d P₁).mp pq₀.1.1.2, (ze d Q₁).mp pq₀.1.2.2⟩
    let GoodF := {R : F // D'_val ≤ R.1.toSubgroup}
    let _ : Fintype GoodF := ofFinite _
    -- Every `R : GoodF` has `|(R.1 ⊓ ND')| ≥ 8`, and `|Sylow 2 ND'|` elements of `Sylow 2 ND'` have card `8`, so `(R.1 ⊓ ND').subgroupOf ND'` IS a `Sylow 2 ND'`!
    have zi : ∀ R : GoodF, ∃! T : Sylow 2 ND',
        ((R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = T.toSubgroup := by
      intro R
      have h8_dvd : 8 ∣ Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := zj R.1.1 D'_val R.2 (by rw [hD'_val_card4]; decide)
        rwa [hD'_val_card4] at h0
      let RN_sub : Subgroup ND' := (R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND'
      have ql : 8 ≤ Nat.card RN_sub := by
        have heq : Nat.card RN_sub = Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) :=
          card_congr
            { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [heq]
        exact le_of_dvd Nat.card_pos h8_dvd
      have hRN_pg : IsPGroup 2 RN_sub :=
        z4 R.1.1.isPGroup' inf_le_left inf_le_right
      obtain ⟨T, hRN_le_T⟩ := hRN_pg.exists_le_sylow
      have q8 : Nat.card T = 8 :=
        z1 2 3 3 (by decide) (by decide) hND'_card24 T
      have k7 : Nat.card RN_sub ≤ 8 :=
        (card_le_of_le hRN_le_T).trans (le_of_eq q8)
      have qr : RN_sub = T.toSubgroup :=
        z2 hRN_le_T
          ((le_antisymm k7 ql).trans q8.symm)
      exact ⟨T, qr, fun T' hT' => Sylow.ext (qr.symm.trans hT').symm⟩
    let toSyl (R : GoodF) : Sylow 2 ND' := (zi R).choose
    have j1 : Function.Injective toSyl := by
      intro R₁ R₂ hT
      by_contra hneR
      have hne_syl : R₁.1.1 ≠ R₂.1.1 := fun h => hneR (Subtype.ext (Subtype.ext h))
      have hc4 := (zh R₁.1.1 R₂.1.1 hne_syl).1
      have h1 := (zi R₁).choose_spec.1
      have h2 := (zi R₂).choose_spec.1
      rw [show (zi R₁).choose = toSyl R₁ from rfl, hT] at h1
      have heq_sub : ((R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') =
          ((R₂.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') := h1.trans h2.symm
      have hle_int : (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) ≤ R₁.1.1.toSubgroup ⊓ R₂.1.1.toSubgroup := by
        intro z hz
        refine ⟨hz.1, ?_⟩
        have hz_sub : (⟨z, hz.2⟩ : ND') ∈ (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := hz
        rw [heq_sub] at hz_sub
        exact hz_sub.1
      have h8_dvd : 8 ∣ Nat.card (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := zj R₁.1.1 D'_val R₁.2 (by rw [hD'_val_card4]; decide)
        rwa [hD'_val_card4] at h0
      have h8_le := (le_of_dvd Nat.card_pos h8_dvd).trans (card_le_of_le hle_int)
      omega
    have j0 : Function.Surjective toSyl := by
      intro T
      -- `D'_N := D'_val.subgroupOf ND'` is normal in `ND'` and is a `2`-group (`|D'_N| = 4`), so `D'_N ≤ T` (`sub_normal_le`)!
      let D'_N : Subgroup ND' := D'_val.subgroupOf ND'
      have hD'_N_norm : D'_N.Normal := Subgroup.normal_in_normalizer
      have hD'_pg : IsPGroup 2 D'_N :=
        z4 P₁.isPGroup' inf_le_left D'_val.le_normalizer
      obtain ⟨T_ext, hD'_le_Text⟩ := hD'_pg.exists_le_sylow
      have hD'_le_T : D'_N ≤ T.toSubgroup := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq ND' T_ext T
        intro z hz
        have hgz : g⁻¹ * z * g ∈ D'_N := hD'_N_norm.conj_mem' z hz g
        have h1 : g⁻¹ * z * g ∈ T_ext.toSubgroup := hD'_le_Text hgz
        exact ⟨g⁻¹ * z * g, h1, by simp [MulAut.conj_apply]; group⟩
      obtain ⟨R_syl, hT_le_Rsyl⟩ := (T.isPGroup'.map ND'.subtype).exists_le_sylow
      have hD'_le_Rsyl : D'_val ≤ R_syl.toSubgroup := by
        intro z hz
        exact hT_le_Rsyl ⟨⟨z, D'_val.le_normalizer hz⟩, hD'_le_T hz, rfl⟩
      have hRsyl_F : R_syl ∈ F := (ze d R_syl).mpr (hD'_le_Rsyl hd_mem_D')
      let R_good : GoodF := ⟨⟨R_syl, hRsyl_F⟩, hD'_le_Rsyl⟩
      refine ⟨R_good, ?_⟩
      have qz : T.toSubgroup ≤ (R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := by
        intro z hz
        exact ⟨hT_le_Rsyl ⟨z, hz, rfl⟩, z.2⟩
      have q8 : Nat.card T = 8 :=
        z1 2 3 3 (by decide) (by decide) hND'_card24 T
      have qe : Nat.card (toSyl R_good) = 8 :=
        z1 2 3 3 (by decide) (by decide) hND'_card24 (toSyl R_good)
      have hRN_eq := (zi R_good).choose_spec.1
      change ((R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = (toSyl R_good).toSubgroup at hRN_eq
      rw [hRN_eq] at qz
      exact (Sylow.ext (z2 qz (q8.trans qe.symm))).symm
    have qv : Fintype.card GoodF = 3 := by
      rw [Fintype.card_of_bijective ⟨j1, j0⟩, ← card_eq_fintype_card, hn2_ND'_eq3]
    -- Equivalence `{pq : FPairs // q6 pq = ⟨D'_val, ...⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2}`!
    let eFib : {pq : FPairs // q6 pq = ⟨D'_val, pq₀, rfl⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2} :=
      { toFun := fun ⟨pq, hpq⟩ =>
          have heqD : pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup = D'_val := congrArg Subtype.val hpq
          ⟨(⟨pq.1.1, heqD ▸ inf_le_left⟩, ⟨pq.1.2, heqD ▸ inf_le_right⟩),
            fun h => pq.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ =>
          have hab_F : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hab_syl : a.1.1 ≠ b.1.1 := fun h => hab_F (Subtype.ext h)
          ⟨⟨(a.1, b.1), hab_F⟩, Subtype.ext (by
            change a.1.1.toSubgroup ⊓ b.1.1.toSubgroup = D'_val
            exact (z2 (le_inf a.2 b.2)
              (hD'_card4.trans (zh a.1.1 b.1.1 hab_syl).1.symm)).symm)⟩
        left_inv := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, _⟩ => rfl }
    have j8 : Fintype.card {ab : GoodF × GoodF // ab.1 ≠ ab.2} = 6 := by
      have hsum : Fintype.card ({ab : GoodF × GoodF // ab.1 = ab.2} ⊕ {ab : GoodF × GoodF // ab.1 ≠ ab.2}) =
          Fintype.card (GoodF × GoodF) :=
        Fintype.card_congr (sumCompl (fun ab : GoodF × GoodF => ab.1 = ab.2))
      have hdiag : Fintype.card {ab : GoodF × GoodF // ab.1 = ab.2} = Fintype.card GoodF :=
        Fintype.card_congr
          { toFun := fun ab => ab.1.1
            invFun := fun u => ⟨(u, u), rfl⟩
            left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
            right_inv := fun _ => rfl }
      rw [Fintype.card_sum, hdiag, Fintype.card_prod, qv] at hsum
      omega
    exact (Fintype.card_congr eFib).trans j8
  have hdiv6 : 6 ∣ 20 := by
    have hsig : Fintype.card (Σ D_im : Im, {pq : FPairs // q6 pq = D_im}) = Fintype.card FPairs :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv q6)
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun D_im _ => j5 D_im,
      sum_const, smul_eq_mul, qo] at hsig
    exact ⟨(univ : Finset Im).card, by rw [mul_comm]; exact hsig.symm⟩
  exact absurd hdiv6 (by decide)

/- Master Theorem: No Nonabelian Simple Group of Order `168 < |S| < 360` Divisible by `4` -/

theorem zk (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd4 : 4 ∣ Nat.card S)
    (hgt168 : 168 < Nat.card S) (hlt360 : Nat.card S < 360) : False := by
  obtain ⟨q, hq⟩ := hdvd4
  have hq_gt : 42 < q := by omega
  have hq_lt : q < 90 := by omega
  interval_cases q
  · exact z0 hnc 43 1 4
  · exact z3 hnc 11 1 16
  · exact q3 hnc (by omega)
  · exact z0 hnc 23 1 8
  · exact z0 hnc 47 1 4
  · exact z0 hnc 2 6 3
  · exact z0 hnc 7 2 4
  · exact z0 hnc 5 2 8
  · exact z0 hnc 17 1 12
  · exact z3 hnc 13 1 16
  · exact z0 hnc 53 1 4
  · exact z0 hnc 3 3 8
  · exact z3 hnc 11 1 20
  · exact z0 hnc 2 5 7
  · exact z0 hnc 19 1 12
  · exact z0 hnc 29 1 8
  · exact z0 hnc 59 1 4
  · exact zz hnc (by omega)
  · exact z0 hnc 61 1 4
  · exact z0 hnc 31 1 8
  · exact zb hnc 7 36
  · exact zg hnc 2 8 (by decide) (by omega)
  · exact z3 hnc 13 1 20
  · exact zx hnc (by omega)
  · exact z0 hnc 67 1 4
  · exact z0 hnc 17 1 16
  · exact z0 hnc 23 1 12
  · exact zb hnc 5 56
  · exact z0 hnc 71 1 4
  · exact zy hnc (by omega)
  · exact z0 hnc 73 1 4
  · exact z0 hnc 37 1 8
  · exact q2 hnc (by omega)
  · exact z0 hnc 19 1 16
  · exact z3 hnc 11 1 28
  · exact z3 hnc 13 1 24
  · exact z0 hnc 79 1 4
  · exact z0 hnc 2 6 5
  · exact z0 hnc 3 4 4
  · exact z0 hnc 41 1 8
  · exact z0 hnc 83 1 4
  · exact q0 hnc (by omega)
  · exact z3 hnc 17 1 20
  · exact z0 hnc 43 1 8
  · exact z0 hnc 29 1 12
  · exact z3 hnc 11 1 32
  · exact z0 hnc 89 1 4

end OMA.EvenSimple172To356
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
open Finite renaming card_le_one_iff_subsingleton → 𝒥,one_lt_card → 𝓁,of_injective → 𝓂
open Fintype renaming bijective_iff_injective_and_card → 𝒞,ofFinite → 𝒡,card → 𝒢,card_congr → 𝒧,card_sum → 𝒩,card_fin → 𝒪,card_perm → 𝒵,one_lt_card_iff_nontrivial → 𝒹,equivFinOfCardEq → 𝒺,card_unit → 𝒻,card_sigma → 𝒼,card_prod → 𝒽
open Function renaming Injective → 𝒠,Bijective → 𝒤,Surjective → 𝒴,fixedPoints → 𝒸
open Nat renaming card → 𝒜,card_eq_fintype_card → 𝒝,le_of_dvd → 𝒣,Prime → 𝒨,eq_zero_of_dvd_of_lt → 𝒬,dvd_antisymm → 𝒭,card_pos → 𝒯,add_sub_of_le → 𝒰,card_unique → 𝒲,card_congr → 𝒳,div_add_mod → 𝒶,mod_lt → 𝒷
open Nat.Coprime renaming mul_dvd_of_dvd_of_dvd → 𝒦


namespace OMA.Order360Cole

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) := 𝓂 (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma conj_pow_eq {G : Type*} [Group G] (a b : G) (n : ℕ) :
    (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ := by
  induction n with
  | zero => group
  | succ k ih => rw [pow_succ, ih, pow_succ]; group

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : 𝒜 H = 𝒜 K) : H = K := by
  let _ : Fintype K := 𝒡 K
  let inc : H → K := fun x => ⟨x.1, hle x.2⟩
  have hinc_inj : 𝒠 inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  let _ : Fintype H := 𝒡 H
  have hbij : 𝒤 inc := (𝒞 inc).mpr
    ⟨hinc_inj, by rw [← 𝒝, ← 𝒝, hcard]⟩
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have hxy : y.1 = x := congrArg Subtype.val hy
  exact hxy ▸ y.2

lemma card_subgroupOf_eq {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    𝒜 (A.subgroupOf B) = 𝒜 A := 𝒳
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_dvd_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    𝒜 A ∣ 𝒜 B := by
  rw [← card_subgroupOf_eq h]
  exact (A.subgroupOf B).card_subgroup_dvd_card

lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ} {P A B : Subgroup G}
    (hP : IsPGroup p P) (hAP : A ≤ P) (_hAB : A ≤ B) :
    IsPGroup p (A.subgroupOf B) := by
  intro x
  obtain ⟨k, hk⟩ := hP ⟨x.1.1, hAP x.2⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (Subtype.val : P → G) hk

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    𝒠 (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * 𝒜 S ∣ H.index.factorial := by
  classical
  let _ : Fintype S := 𝒡 S
  let _ : Fintype (S ⧸ H) := 𝒡 (S ⧸ H)
  let m := H.index
  have hcard_Q : 𝒢 (S ⧸ H) = m := by
    rw [← 𝒝, ← Subgroup.index_eq_card]
  let eQ : S ⧸ H ≃ Fin m := 𝒺 hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : 𝒠 φ₀ := toPermHom_quotient_injective H hH
  let φ : S →* Equiv.Perm (Fin m) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : 𝒠 φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : 𝒠 ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  let φ_alt : S →* alternatingGroup (Fin m) :=
    { toFun := fun x => ⟨φ x, hmem_alt x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b) }
  have hφ_alt_inj : 𝒠 φ_alt := fun a b h => hφ_inj (congrArg Subtype.val h)
  have hS_eq : 𝒜 S = 𝒜 φ_alt.range := 𝒳 (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : 𝒜 S ∣ 𝒜 (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : 𝒜 (Equiv.Perm (Fin m)) ≤ 1 := by
      rw [𝒝, 𝒵, 𝒪]
      interval_cases m <;> decide
    have hS_le1 : 𝒜 S ≤ 1 :=
      (Nat.card_le_card_of_injective φ hφ_inj).trans hperm_le1
    have hgt1 : 1 < 𝒜 S := 𝓁
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * 𝒜 (alternatingGroup (Fin m)) = m.factorial := by
    rw [𝒝, two_mul_card_alternatingGroup, 𝒵, 𝒪]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 𝒜 S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ 𝒜 (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := 𝒥.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (𝒜 S).factorization p :=
    hp.factorization_pos_of_dvd 𝒯.ne' hdvd
  have hcardP : 𝒜 P = p ^ (𝒜 S).factorization p := P.card_eq_multiplicity
  have hp_gt1 : 1 < p := hp.one_lt
  have hP_gt1 : 1 < 𝒜 P := by
    rw [hcardP]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (𝒜 S).factorization p := Nat.pow_lt_pow_right hp_gt1 hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change 𝒜 P.toSubgroup > 1 at hP_gt1
    rw [hbot, Subgroup.card_bot] at hP_gt1
    omega
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_pow : 𝒜 S = p ^ (𝒜 S).factorization p := by
    change 𝒜 P.toSubgroup = _ at hcardP
    rw [htop, Subgroup.card_top] at hcardP
    exact hcardP
  have hP_S : IsPGroup p S := IsPGroup.of_card hS_pow
  have hbot_lt : ⊥ < Subgroup.center S := hP_S.bot_lt_center
  have hc_top : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subgroup.mem_center_iff.mp (hc_top ▸ Subgroup.mem_top b) a

lemma sylow_card_of_eq_pow_mul {G : Type*} [Group G] [Finite G]
    (p k m : ℕ) (hp : p.Prime) (hm_pos : 0 < m) (hndvd : ¬ p ∣ m)
    (hcard : 𝒜 G = p ^ k * m) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p G, 𝒜 P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro P
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_pos hp.pos k).ne' hm_pos.ne',
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

lemma not_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (_hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < 𝒜 P)
    (hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = 𝒜 P := hcomp.symm.index_eq_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
  have hS_pow : 𝒜 S = p ^ (𝒜 S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  have hP_S : IsPGroup p S := IsPGroup.of_card hS_pow
  have hbot_lt : ⊥ < Subgroup.center S := hP_S.bot_lt_center
  have hc_top : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subgroup.mem_center_iff.mp (hc_top ▸ Subgroup.mem_top b) a

/- Section 1: Concrete `PSL₂(9) ≅ A₆` permutation model inside `Equiv.Perm (Fin 10)` -/

def mkPerm10 (f g : Fin 10 → Fin 10)
    (hfg : ∀ i : Fin 10, f (g i) = i) (hgf : ∀ i : Fin 10, g (f i) = i) :
    Equiv.Perm (Fin 10) :=
  ⟨f, g, hgf, hfg⟩

def x1_f : Fin 10 → Fin 10 := ![3, 4, 5, 6, 7, 8, 0, 1, 2, 9]
def x1_g : Fin 10 → Fin 10 := ![6, 7, 8, 0, 1, 2, 3, 4, 5, 9]

def x1_p : Equiv.Perm (Fin 10) :=
  mkPerm10 x1_f x1_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def x2_f : Fin 10 → Fin 10 := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9]
def x2_g : Fin 10 → Fin 10 := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 9]

def x2_p : Equiv.Perm (Fin 10) :=
  mkPerm10 x2_f x2_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def z_f : Fin 10 → Fin 10 := ![0, 6, 3, 1, 7, 4, 2, 8, 5, 9]
def z_g : Fin 10 → Fin 10 := ![0, 3, 6, 2, 5, 8, 1, 4, 7, 9]

def z_p : Equiv.Perm (Fin 10) :=
  mkPerm10 z_f z_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def p0_f : Fin 10 → Fin 10 := ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]
def p0_g : Fin 10 → Fin 10 := ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]

def p0_p : Equiv.Perm (Fin 10) :=
  mkPerm10 p0_f p0_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def bad1_f : Fin 10 → Fin 10 := ![9, 1, 2, 6, 7, 8, 3, 4, 5, 0]
def bad1_g : Fin 10 → Fin 10 := ![9, 1, 2, 6, 7, 8, 3, 4, 5, 0]

def bad1_p : Equiv.Perm (Fin 10) :=
  mkPerm10 bad1_f bad1_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def bad2_f : Fin 10 → Fin 10 := ![9, 4, 8, 5, 3, 2, 7, 1, 6, 0]
def bad2_g : Fin 10 → Fin 10 := ![9, 7, 5, 4, 1, 3, 8, 6, 2, 0]

def bad2_p : Equiv.Perm (Fin 10) :=
  mkPerm10 bad2_f bad2_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def bad3_f : Fin 10 → Fin 10 := ![9, 4, 8, 5, 6, 1, 7, 2, 3, 0]
def bad3_g : Fin 10 → Fin 10 := ![9, 5, 7, 8, 1, 3, 4, 6, 2, 0]

def bad3_p : Equiv.Perm (Fin 10) :=
  mkPerm10 bad3_f bad3_g (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

def PSL2_9_Model : Subgroup (Equiv.Perm (Fin 10)) :=
  Subgroup.closure ({x1_p, x2_p, z_p, p0_p} : Set (Equiv.Perm (Fin 10)))

lemma psl2_9_model_two_gen :
    ∃ u v : PSL2_9_Model, Subgroup.closure ({u, v} : Set PSL2_9_Model) = ⊤ := by
  let u0 : Equiv.Perm (Fin 10) := x1_p * p0_p
  let v0 : Equiv.Perm (Fin 10) := z_p
  have hu0_mem : u0 ∈ PSL2_9_Model :=
    PSL2_9_Model.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hv0_mem : v0 ∈ PSL2_9_Model := Subgroup.subset_closure (by simp [v0])
  have hx1_eq : v0 * v0 * u0 * v0 * v0 * u0 * u0 = x1_p := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hx2_eq : v0 * x1_p * (v0 * v0 * v0) = x2_p := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hp0_eq : (x1_p * x1_p) * u0 = p0_p := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hcl_eq : Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10))) = PSL2_9_Model := by
    let K := Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10)))
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hu0_mem
      · exact hv0_mem
    · unfold PSL2_9_Model
      rw [Subgroup.closure_le]
      have huK : u0 ∈ K := Subgroup.subset_closure (by simp)
      have hvK : v0 ∈ K := Subgroup.subset_closure (by simp)
      have hx1K : x1_p ∈ K := by
        rw [← hx1_eq]
        exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hvK hvK) huK) hvK) hvK) huK) huK
      have hx2K : x2_p ∈ K := by
        rw [← hx2_eq]
        exact K.mul_mem (K.mul_mem hvK hx1K) (K.mul_mem (K.mul_mem hvK hvK) hvK)
      have hp0K : p0_p ∈ K := by
        rw [← hp0_eq]
        exact K.mul_mem (K.mul_mem hx1K hx1K) huK
      rintro g (rfl | rfl | rfl | rfl)
      · exact hx1K
      · exact hx2K
      · exact hvK
      · exact hp0K
  refine ⟨⟨u0, hu0_mem⟩, ⟨v0, hv0_mem⟩, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx_cl : x.1 ∈ Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10))) := by
    rw [hcl_eq]; exact x.2
  have hmap : Subgroup.map PSL2_9_Model.subtype (Subgroup.closure ({⟨u0, hu0_mem⟩, ⟨v0, hv0_mem⟩} : Set PSL2_9_Model)) =
      Subgroup.closure ({u0, v0} : Set (Equiv.Perm (Fin 10))) := by
    rw [MonoidHom.map_closure]
    congr 1; ext g; simp [eq_comm]
  rw [← hmap] at hx_cl
  obtain ⟨y, hy, hyx⟩ := hx_cl
  have hy_eq : y = x := Subtype.ext hyx
  exact hy_eq ▸ hy

/- Classification of normalized `s ∈ P2 \ H2` on `Fin 10` -/

def cand1 (a b : Fin 10) : Fin 10 → Fin 10
  | 0 => 9
  | 1 => a
  | 6 => z_p a
  | 2 => z_p (z_p a)
  | 3 => z_p (z_p (z_p a))
  | 4 => b
  | 7 => z_p b
  | 8 => z_p (z_p b)
  | 5 => z_p (z_p (z_p b))
  | 9 => 0

def cand3 (a b : Fin 10) : Fin 10 → Fin 10
  | 0 => 9
  | 1 => a
  | 6 => (z_p ^ 3) a
  | 2 => (z_p ^ 3) ((z_p ^ 3) a)
  | 3 => (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) a))
  | 4 => b
  | 7 => (z_p ^ 3) b
  | 8 => (z_p ^ 3) ((z_p ^ 3) b)
  | 5 => (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) b))
  | 9 => 0

def validCand (f : Fin 10 → Fin 10) : Prop :=
  (∀ i j : Fin 10, f i = f j → i = j) ∧
  ((∀ i : Fin 10, f (f i) = i) ∨
   (∀ i : Fin 10, f (f i) = z_p i) ∨
   (∀ i : Fin 10, f (f i) = (z_p ^ 2) i) ∨
   (∀ i : Fin 10, f (f i) = (z_p ^ 3) i))

instance (f : Fin 10 → Fin 10) : Decidable (validCand f) := by
  unfold validCand; infer_instance

lemma cand1_a1_cases : ∀ b : Fin 10, validCand (cand1 1 b) → b = 4 ∨ b = 8 := by decide
lemma cand1_a4_cases : ∀ b : Fin 10, validCand (cand1 4 b) → b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 := by decide
lemma cand3_a1_cases : ∀ b : Fin 10, validCand (cand3 1 b) → b = 4 ∨ b = 5 ∨ b = 7 ∨ b = 8 := by decide
lemma cand3_a4_cases : ∀ b : Fin 10, validCand (cand3 4 b) → b = 1 ∨ b = 2 := by decide

-- Concrete odd permutations for the 8 sign = -1 cases so `decide` kills their sign in 1 line:
def odd1_14 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 1 4) (cand1 1 4) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd1_18 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 1 8) (cand1 1 8) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd1_41 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 4 1) (cand1 4 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd1_42 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand1 4 2) (cand1 8 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_14 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 1 4) (cand3 1 4) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_18 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 1 8) (cand3 1 8) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_41 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 4 1) (cand3 4 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
def odd3_42 : Equiv.Perm (Fin 10) :=
  mkPerm10 (cand3 4 2) (cand3 8 1) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

lemma classify_normalized_s (p : Equiv.Perm (Fin 10))
    (hp9 : p 9 = 0) (hp0 : p 0 = 9) (hp1 : p 1 = 1 ∨ p 1 = 4)
    (hsq : p * p = 1 ∨ p * p = z_p ∨ p * p = z_p ^ 2 ∨ p * p = z_p ^ 3)
    (hconj : p * z_p * p⁻¹ = z_p ∨ p * z_p * p⁻¹ = z_p ^ 3)
    (hsign : Equiv.Perm.sign p = 1) :
    p = p0_p ∨ p = bad1_p ∨ p = bad2_p ∨ p = bad3_p := by
  have hsq_pt : (∀ i : Fin 10, p (p i) = i) ∨
      (∀ i : Fin 10, p (p i) = z_p i) ∨
      (∀ i : Fin 10, p (p i) = (z_p ^ 2) i) ∨
      (∀ i : Fin 10, p (p i) = (z_p ^ 3) i) := by
    rcases hsq with h | h | h | h
    · left; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
    · right; left; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
    · right; right; left; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
    · right; right; right; intro i; exact congrArg (fun g : Equiv.Perm (Fin 10) => g i) h
  rcases hconj with hc1 | hc3
  · have hcomm : ∀ i : Fin 10, p (z_p i) = z_p (p i) := fun i => by
      have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (p i)) hc1
      simpa using h
    have hp_eq_cand : ∀ i : Fin 10, p i = cand1 (p 1) (p 4) i := fun i => by
      have h6 : p 6 = z_p (p 1) := hcomm 1
      have h2 : p 2 = z_p (z_p (p 1)) := (hcomm 6).trans (congrArg z_p h6)
      have h3 : p 3 = z_p (z_p (z_p (p 1))) := (hcomm 2).trans (congrArg z_p h2)
      have h7 : p 7 = z_p (p 4) := hcomm 4
      have h8 : p 8 = z_p (z_p (p 4)) := (hcomm 7).trans (congrArg z_p h7)
      have h5 : p 5 = z_p (z_p (z_p (p 4))) := (hcomm 8).trans (congrArg z_p h8)
      fin_cases i
      · exact hp0
      · rfl
      · exact h2
      · exact h3
      · rfl
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact hp9
    have hfun : (p : Fin 10 → Fin 10) = cand1 (p 1) (p 4) := funext hp_eq_cand
    have hvc : validCand (cand1 (p 1) (p 4)) := by
      rw [← hfun]
      exact ⟨fun _ _ h => p.injective h, hsq_pt⟩
    rcases hp1 with ha1 | ha4
    · rw [ha1] at hvc hfun
      rcases cand1_a1_cases (p 4) hvc with hb4 | hb8
      · rw [hb4] at hfun
        have hp_odd : p = odd1_14 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb8] at hfun
        have hp_odd : p = odd1_18 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
    · rw [ha4] at hvc hfun
      rcases cand1_a4_cases (p 4) hvc with hb1 | hb2 | hb3 | hb6
      · rw [hb1] at hfun
        have hp_odd : p = odd1_41 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb2] at hfun
        have hp_odd : p = odd1_42 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb3] at hfun
        right; right; left
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
      · rw [hb6] at hfun
        right; right; right
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
  · have hcomm : ∀ i : Fin 10, p (z_p i) = (z_p ^ 3) (p i) := fun i => by
      have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (p i)) hc3
      simpa using h
    have hp_eq_cand : ∀ i : Fin 10, p i = cand3 (p 1) (p 4) i := fun i => by
      have h6 : p 6 = (z_p ^ 3) (p 1) := hcomm 1
      have h2 : p 2 = (z_p ^ 3) ((z_p ^ 3) (p 1)) := (hcomm 6).trans (congrArg (⇑(z_p ^ 3)) h6)
      have h3 : p 3 = (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) (p 1))) := (hcomm 2).trans (congrArg (⇑(z_p ^ 3)) h2)
      have h7 : p 7 = (z_p ^ 3) (p 4) := hcomm 4
      have h8 : p 8 = (z_p ^ 3) ((z_p ^ 3) (p 4)) := (hcomm 7).trans (congrArg (⇑(z_p ^ 3)) h7)
      have h5 : p 5 = (z_p ^ 3) ((z_p ^ 3) ((z_p ^ 3) (p 4))) := (hcomm 8).trans (congrArg (⇑(z_p ^ 3)) h8)
      fin_cases i
      · exact hp0
      · rfl
      · exact h2
      · exact h3
      · rfl
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact hp9
    have hfun : (p : Fin 10 → Fin 10) = cand3 (p 1) (p 4) := funext hp_eq_cand
    have hvc : validCand (cand3 (p 1) (p 4)) := by
      rw [← hfun]
      exact ⟨fun _ _ h => p.injective h, hsq_pt⟩
    rcases hp1 with ha1 | ha4
    · rw [ha1] at hvc hfun
      rcases cand3_a1_cases (p 4) hvc with hb4 | hb5 | hb7 | hb8
      · rw [hb4] at hfun
        have hp_odd : p = odd3_14 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb5] at hfun
        left
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
      · rw [hb7] at hfun
        right; left
        apply Equiv.ext; intro i
        have hi := congrFun hfun i
        fin_cases i <;> exact hi
      · rw [hb8] at hfun
        have hp_odd : p = odd3_18 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
    · rw [ha4] at hvc hfun
      rcases cand3_a4_cases (p 4) hvc with hb1 | hb2
      · rw [hb1] at hfun
        have hp_odd : p = odd3_41 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)
      · rw [hb2] at hfun
        have hp_odd : p = odd3_42 := Equiv.ext (congrFun hfun)
        rw [hp_odd] at hsign; exact absurd hsign (by decide)

lemma z_orbit_norm : ∀ j : Fin 10, j ≠ 0 → j ≠ 9 →
    ∃ k : Fin 4, (z_p ^ k.val) j = 1 ∨ (z_p ^ k.val) j = 4 := by decide

lemma not_in_H2_of_at_one (w : Equiv.Perm (Fin 10))
    (h1 : w 1 ≠ 1 ∧ w 1 ≠ 6 ∧ w 1 ≠ 2 ∧ w 1 ≠ 3) :
    ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  rintro (rfl | rfl | rfl | rfl)
  · exact h1.1 rfl
  · exact h1.2.1 rfl
  · exact h1.2.2.1 rfl
  · exact h1.2.2.2 rfl

-- Witness words killing `bad1_p`, `bad2_p`, `bad3_p`:
lemma bad1_word_props :
    let w := x1_p * bad1_p * x1_p * bad1_p * x1_p * bad1_p
    w 9 = 9 ∧ w 0 = 0 ∧ ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (h | h | h | h)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 4) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)

lemma bad2_word_props :
    let w := x1_p * x1_p * bad2_p * x1_p * x2_p * bad2_p * x2_p * x2_p * bad2_p
    w 9 = 9 ∧ w 0 = 0 ∧ ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (h | h | h | h)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 2) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)

lemma bad3_word_props :
    let w := x1_p * bad3_p * x1_p * x2_p * bad3_p * x2_p * x2_p * bad3_p
    w 9 = 9 ∧ w 0 = 0 ∧ ¬ (w = 1 ∨ w = z_p ∨ w = z_p ^ 2 ∨ w = z_p ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (h | h | h | h)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 2) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 2) h) (by decide)
  · exact absurd (congrArg (fun g : Equiv.Perm (Fin 10) => g 1) h) (by decide)

/- Section 2: Group-Theoretic Proof of Cole's Theorem (`|S| = 360 → S ≃* PSL2_9_Model`) -/

/-- Any group of order `12` with `4` Sylow `3`-subgroups has a unique (hence normal) Sylow `2`-subgroup. -/
lemma unique_sylow2_of_card_12_sylow3_eq_4 {Q : Type*} [Group Q] [Finite Q]
    (hQ12 : 𝒜 Q = 12) :
    haveI : Fact (𝒨 3) := ⟨by decide⟩
    haveI : Fact (𝒨 2) := ⟨by decide⟩
    𝒜 (Sylow 3 Q) = 4 → Subsingleton (Sylow 2 Q) := by
  classical
  haveI : Fact (𝒨 3) := ⟨by decide⟩
  haveI : Fact (𝒨 2) := ⟨by decide⟩
  intro hn3_eq4
  let _ : Fintype Q := 𝒡 Q
  let _ : Finite (Sylow 3 Q) := finite_sylow Q 3
  let _ : Fintype (Sylow 3 Q) := 𝒡 (Sylow 3 Q)
  have hP3_card : ∀ P : Sylow 3 Q, 𝒜 P = 3 :=
    sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide) (by rw [pow_one]; exact hQ12)
  have hV2_card : ∀ V : Sylow 2 Q, 𝒜 V = 4 :=
    sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hQ12
  refine ⟨fun V₀ V₁ => ?_⟩
  by_contra hneV
  have hnot_le : ¬ V₁.toSubgroup ≤ V₀.toSubgroup := fun hle =>
    hneV (Sylow.ext (subgroup_eq_of_le_of_card_eq hle ((hV2_card V₁).trans (hV2_card V₀).symm))).symm
  obtain ⟨y, hy1, hy0⟩ : ∃ y : Q, y ∈ V₁.toSubgroup ∧ y ∉ V₀.toSubgroup := by
    by_contra! hall; exact hnot_le hall
  let NonV0 := {q : Q // q ∉ V₀.toSubgroup}
  have hcard_NonV0 : 𝒢 NonV0 = 8 := by
    have hsum := 𝒧 (Equiv.sumCompl (fun q : Q => q ∈ V₀.toSubgroup))
    rw [𝒩, ← 𝒝, ← 𝒝,
      ← 𝒝, hQ12] at hsum
    have hV0_nat : 𝒜 {q : Q // q ∈ V₀.toSubgroup} = 4 := hV2_card V₀
    rw [hV0_nat, 𝒝] at hsum
    change 4 + 𝒢 NonV0 = 12 at hsum
    omega
  let Src := Σ P : Sylow 3 Q, {x : P.toSubgroup // x.1 ≠ 1}
  have hcard_Src : 𝒢 Src = 8 := by
    rw [𝒼]
    have hfib : ∀ P : Sylow 3 Q, 𝒢 {x : P.toSubgroup // x.1 ≠ 1} = 2 := fun P => by
      have hsum := 𝒧 (Equiv.sumCompl (fun x : P.toSubgroup => x.1 = 1))
      rw [𝒩, ← 𝒝, ← 𝒝,
        ← 𝒝, show 𝒜 P.toSubgroup = 3 from hP3_card P] at hsum
      have hone : 𝒜 {x : P.toSubgroup // x.1 = 1} = 1 :=
        @𝒲 _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
      rw [hone, 𝒝] at hsum
      change 1 + 𝒢 {x : P.toSubgroup // x.1 ≠ 1} = 3 at hsum
      omega
    have hcard4 : 𝒢 (Sylow 3 Q) = 4 := by
      rw [← 𝒝, hn3_eq4]
    have hsum_eq : (∑ P : Sylow 3 Q, 𝒢 {x : P.toSubgroup // x.1 ≠ 1}) = ∑ _P : Sylow 3 Q, 2 :=
      Finset.sum_congr rfl fun P _ => hfib P
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, hcard4]
    rfl
  have hord3_of_src : ∀ s : Src, orderOf s.2.1.1 = 3 := fun ⟨P, ⟨x, hx_ne1⟩⟩ => by
    have hdvd : orderOf x.1 ∣ 3 := by
      have hd := orderOf_dvd_natCard x
      have ho : orderOf x = orderOf x.1 :=
        (orderOf_injective P.toSubgroup.subtype Subtype.val_injective x).symm
      have hp3 : 𝒜 P.toSubgroup = 3 := hP3_card P
      rwa [ho, hp3] at hd
    rcases (by decide : 𝒨 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hx_ne1
    · exact h3
  let f : Src → NonV0 := fun s =>
    ⟨s.2.1.1, fun hmem => by
      have hdvd4 : orderOf s.2.1.1 ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨s.2.1.1, hmem⟩ : V₀.toSubgroup)
        have ho : orderOf (⟨s.2.1.1, hmem⟩ : V₀.toSubgroup) = orderOf s.2.1.1 :=
          (orderOf_injective V₀.toSubgroup.subtype Subtype.val_injective ⟨s.2.1.1, hmem⟩).symm
        have hv0 : 𝒜 V₀.toSubgroup = 4 := hV2_card V₀
        rwa [ho, hv0] at hd
      rw [hord3_of_src s] at hdvd4
      exact absurd hdvd4 (by decide)⟩
  have hf_inj : 𝒠 f := by
    rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ hfeq
    have hval : x₁.1 = x₂.1 := congrArg Subtype.val hfeq
    have hP_eq : P₁ = P₂ := by
      have hx_inf : x₁.1 ∈ (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) :=
        ⟨x₁.2, hval ▸ x₂.2⟩
      have h3_dvd : 3 ∣ 𝒜 (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) := by
        let z : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) := ⟨x₁.1, hx_inf⟩
        have hd := orderOf_dvd_natCard z
        have ho : orderOf z = orderOf x₁.1 :=
          (orderOf_injective (P₁.toSubgroup ⊓ P₂.toSubgroup).subtype Subtype.val_injective z).symm
        rw [ho, hord3_of_src ⟨P₁, ⟨x₁, hx₁⟩⟩] at hd
        exact hd
      have hcard3 : 𝒜 (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) = 3 := by
        have hdvd3 : 𝒜 (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) ∣ 3 := by
          have hd := card_dvd_of_le (inf_le_left : P₁.toSubgroup ⊓ P₂.toSubgroup ≤ P₁.toSubgroup)
          have hp1 : 𝒜 P₁.toSubgroup = 3 := hP3_card P₁
          rwa [hp1] at hd
        exact 𝒭 hdvd3 h3_dvd
      have heq1 : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) = P₁.toSubgroup :=
        subgroup_eq_of_le_of_card_eq inf_le_left (hcard3.trans (hP3_card P₁).symm)
      have heq2 : (P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup Q) = P₂.toSubgroup :=
        subgroup_eq_of_le_of_card_eq inf_le_right (hcard3.trans (hP3_card P₂).symm)
      exact Sylow.ext (heq1.symm.trans heq2)
    subst hP_eq
    congr 1
    exact Subtype.ext (Subtype.ext hval)
  have hf_bij : 𝒤 f := (𝒞 f).mpr
    ⟨hf_inj, hcard_Src.trans hcard_NonV0.symm⟩
  obtain ⟨s, hs⟩ := hf_bij.2 ⟨y, hy0⟩
  have hys : s.2.1.1 = y := congrArg Subtype.val hs
  have hord_y3 : orderOf y = 3 := hys ▸ hord3_of_src s
  have hdvd4 : orderOf y ∣ 4 := by
    have hd := orderOf_dvd_natCard (⟨y, hy1⟩ : V₁.toSubgroup)
    have ho : orderOf (⟨y, hy1⟩ : V₁.toSubgroup) = orderOf y :=
      (orderOf_injective V₁.toSubgroup.subtype Subtype.val_injective ⟨y, hy1⟩).symm
    have hv1 : 𝒜 V₁.toSubgroup = 4 := hV2_card V₁
    rwa [ho, hv1] at hd
  rw [hord_y3] at hdvd4
  exact absurd hdvd4 (by decide)

lemma fin10_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  revert i; decide

lemma sylow3_disjoint_of_card_360 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : 𝒜 S = 360)
    (hproper_le_60 : ∀ H : Subgroup S, H ≠ ⊤ → 𝒜 H ≤ 60)
    [Fact (𝒨 2)] [Fact (𝒨 3)]
    (hP3_card : ∀ P : Sylow 3 S, 𝒜 P = 9)
    (hP3_comm : ∀ (P : Sylow 3 S) (a b : P.toSubgroup), a * b = b * a)
    (Q₁ Q₂ : Sylow 3 S) (hQne : Q₁ ≠ Q₂) :
    (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup S) = ⊥ := by
  classical
  by_contra hD_ne_bot
  let D : Subgroup S := Q₁.toSubgroup ⊓ Q₂.toSubgroup
  have hD_dvd9 : 𝒜 D ∣ 9 := (hP3_card Q₁) ▸ card_dvd_of_le inf_le_left
  have hD_gt1 : 1 < 𝒜 D := by
    by_contra hle1
    have hc1 : 𝒜 D = 1 := le_antisymm (by omega) 𝒯
    exact hD_ne_bot (Subgroup.card_eq_one.mp hc1)
  have hD_ne9 : 𝒜 D ≠ 9 := by
    intro hc9
    have he1 := subgroup_eq_of_le_of_card_eq inf_le_left (hc9.trans (hP3_card Q₁).symm)
    have he2 := subgroup_eq_of_le_of_card_eq inf_le_right (hc9.trans (hP3_card Q₂).symm)
    exact hQne (Sylow.ext (he1.symm.trans he2))
  have hD_card3 : 𝒜 D = 3 := by
    have hle9 := 𝒣 (by decide) hD_dvd9
    set cd := 𝒜 D
    change cd ∣ 9 at hD_dvd9; change 1 < cd at hD_gt1; change cd ≠ 9 at hD_ne9; change cd ≤ 9 at hle9
    interval_cases cd <;> omega
  let C : Subgroup S := Subgroup.centralizer (D : Set S)
  have hQ1_le_C : Q₁.toSubgroup ≤ C := by
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr fun d hd =>
      congrArg Subtype.val (hP3_comm Q₁ ⟨d, hd.1⟩ ⟨g, hg⟩)
  have hQ2_le_C : Q₂.toSubgroup ≤ C := by
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr fun d hd =>
      congrArg Subtype.val (hP3_comm Q₂ ⟨d, hd.2⟩ ⟨g, hg⟩)
  have hC_ne_top : C ≠ ⊤ := by
    intro hC_top
    have hD_center : D ≤ Subgroup.center S := fun d hd =>
      Subgroup.mem_center_iff.mpr fun g =>
        (Subgroup.mem_centralizer_iff.mp (by rw [show Subgroup.centralizer (D : Set S) = C from rfl, hC_top]; trivial) d hd).symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hc_bot | hc_top
    · exact hD_ne_bot (le_bot_iff.mp (hc_bot ▸ hD_center))
    · apply hnc
      exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hc_top ▸ Subgroup.mem_top b) a⟩⟩
  have hC_le60 : 𝒜 C ≤ 60 := hproper_le_60 C hC_ne_top
  have h9_dvd_C : 9 ∣ 𝒜 C := (hP3_card Q₁) ▸ card_dvd_of_le hQ1_le_C
  have hC_dvd_360 : 𝒜 C ∣ 360 := hcard ▸ C.card_subgroup_dvd_card
  let _ : Finite (Sylow 3 C) := finite_sylow C 3
  have hn3_C_ge2 : 2 ≤ 𝒜 (Sylow 3 C) := by
    by_contra hlt2
    have hsub : Subsingleton (Sylow 3 C) := 𝒥.mp (by omega)
    obtain ⟨R₁, hR1⟩ := (isPGroup_subgroupOf_of_le Q₁.isPGroup' le_rfl hQ1_le_C).exists_le_sylow
    obtain ⟨R₂, hR2⟩ := (isPGroup_subgroupOf_of_le Q₂.isPGroup' le_rfl hQ2_le_C).exists_le_sylow
    have hR_eq : R₁ = R₂ := Subsingleton.elim R₁ R₂
    have hR1_dvd9 : 𝒜 R₁.toSubgroup ∣ 9 := by
      obtain ⟨P_ext, hle_ext⟩ := (R₁.isPGroup'.map C.subtype).exists_le_sylow
      have hcard_map : 𝒜 (R₁.toSubgroup.map C.subtype) = 𝒜 R₁.toSubgroup :=
        Subgroup.card_map_of_injective C.subtype_injective
      rw [← hcard_map]
      exact (hP3_card P_ext) ▸ card_dvd_of_le hle_ext
    have hQ1C_card9 : 𝒜 (Q₁.toSubgroup.subgroupOf C) = 9 :=
      (card_subgroupOf_eq hQ1_le_C).trans (hP3_card Q₁)
    have hQ2C_card9 : 𝒜 (Q₂.toSubgroup.subgroupOf C) = 9 :=
      (card_subgroupOf_eq hQ2_le_C).trans (hP3_card Q₂)
    have hR1_card9 : 𝒜 R₁.toSubgroup = 9 := 𝒭 hR1_dvd9 (hQ1C_card9 ▸ card_dvd_of_le hR1)
    have heq1 : Q₁.toSubgroup.subgroupOf C = R₁.toSubgroup :=
      subgroup_eq_of_le_of_card_eq hR1 (hQ1C_card9.trans hR1_card9.symm)
    have heq2 : Q₂.toSubgroup.subgroupOf C = R₁.toSubgroup :=
      subgroup_eq_of_le_of_card_eq (hR_eq ▸ hR2) (hQ2C_card9.trans hR1_card9.symm)
    have hQ1_eq_Q2 : Q₁.toSubgroup = Q₂.toSubgroup := by
      apply le_antisymm
      · intro x hx
        have hxC : (⟨x, hQ1_le_C hx⟩ : C) ∈ Q₁.toSubgroup.subgroupOf C := hx
        rw [heq1, ← heq2] at hxC; exact hxC
      · intro x hx
        have hxC : (⟨x, hQ2_le_C hx⟩ : C) ∈ Q₂.toSubgroup.subgroupOf C := hx
        rw [heq2, ← heq1] at hxC; exact hxC
    exact hQne (Sylow.ext hQ1_eq_Q2)
  -- `9 ∣ |C|`, `|C| ≤ 60`, `|C| ∣ 360`, and `n_3(C) ≥ 2` forces `|C| = 36` and `n_3(C) = 4`
  have hC_cases : 𝒜 C = 9 ∨ 𝒜 C = 18 ∨ 𝒜 C = 36 ∨ 𝒜 C = 45 := by
    set cc := 𝒜 C
    change cc ≤ 60 at hC_le60; change 9 ∣ cc at h9_dvd_C; change cc ∣ 360 at hC_dvd_360
    interval_cases cc <;> omega
  have hC_card36 : 𝒜 C = 36 := by
    let R₀ : Sylow 3 C := Classical.arbitrary (Sylow 3 C)
    have hmod_C : 𝒜 (Sylow 3 C) % 3 = 1 := card_sylow_modEq_one 3 C
    rcases hC_cases with hc9 | hc18 | hc36 | hc45
    · have hR0_9 := sylow_card_of_eq_pow_mul 3 2 1 (by decide) (by decide) (by decide) hc9 R₀
      have hidx1 : R₀.toSubgroup.index = 1 := by
        have hm := R₀.toSubgroup.index_mul_card
        change R₀.toSubgroup.index * 𝒜 R₀ = 𝒜 C at hm
        rw [hR0_9, hc9] at hm; omega
      have hdvd1 : 𝒜 (Sylow 3 C) ∣ 1 := hidx1 ▸ Sylow.card_dvd_index R₀
      have := 𝒣 (by decide) hdvd1; omega
    · have hR0_9 := sylow_card_of_eq_pow_mul 3 2 2 (by decide) (by decide) (by decide) hc18 R₀
      have hidx2 : R₀.toSubgroup.index = 2 := by
        have hm := R₀.toSubgroup.index_mul_card
        change R₀.toSubgroup.index * 𝒜 R₀ = 𝒜 C at hm
        rw [hR0_9, hc18] at hm; omega
      have hdvd2 : 𝒜 (Sylow 3 C) ∣ 2 := hidx2 ▸ Sylow.card_dvd_index R₀
      have hle2 := 𝒣 (by decide) hdvd2
      set n3c := 𝒜 (Sylow 3 C)
      interval_cases n3c <;> omega
    · exact hc36
    · have hR0_9 := sylow_card_of_eq_pow_mul 3 2 5 (by decide) (by decide) (by decide) hc45 R₀
      have hidx5 : R₀.toSubgroup.index = 5 := by
        have hm := R₀.toSubgroup.index_mul_card
        change R₀.toSubgroup.index * 𝒜 R₀ = 𝒜 C at hm
        rw [hR0_9, hc45] at hm; omega
      have hdvd5 : 𝒜 (Sylow 3 C) ∣ 5 := hidx5 ▸ Sylow.card_dvd_index R₀
      have hle5 := 𝒣 (by decide) hdvd5
      set n3c := 𝒜 (Sylow 3 C)
      interval_cases n3c <;> omega
  have hn3_C_eq4 : 𝒜 (Sylow 3 C) = 4 := by
    let R₀ : Sylow 3 C := Classical.arbitrary (Sylow 3 C)
    have hR0_9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC_card36 R₀
    have hidx4 : R₀.toSubgroup.index = 4 := by
      have hm := R₀.toSubgroup.index_mul_card
      change R₀.toSubgroup.index * 𝒜 R₀ = 𝒜 C at hm
      rw [hR0_9, hC_card36] at hm; omega
    have hdvd4 : 𝒜 (Sylow 3 C) ∣ 4 := hidx4 ▸ Sylow.card_dvd_index R₀
    have hmod_C : 𝒜 (Sylow 3 C) % 3 = 1 := card_sylow_modEq_one 3 C
    have hle4 := 𝒣 (by decide) hdvd4
    set n3c := 𝒜 (Sylow 3 C)
    interval_cases n3c <;> omega
  -- `D_C := D.subgroupOf C` is central (hence normal) in `C` of card `3`, quotient `Q := C ⧸ D_C` has card `12`
  have hD_le_C : D ≤ C := le_trans inf_le_left hQ1_le_C
  let D_C : Subgroup C := D.subgroupOf C
  have hDC_card3 : 𝒜 D_C = 3 := (card_subgroupOf_eq hD_le_C).trans hD_card3
  have hDC_central : ∀ z : C, z ∈ D_C → ∀ g : C, g * z = z * g := fun z hz g => by
    ext
    exact (Subgroup.mem_centralizer_iff.mp g.2 z.1 hz).symm
  have hDC_norm : D_C.Normal :=
    ⟨fun z hz g => by
      have hc := hDC_central z hz g
      have heq : g * z * g⁻¹ = z := by rw [hc]; group
      rwa [heq]⟩
  let Q := C ⧸ D_C
  have hQ_card12 : 𝒜 Q = 12 := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup D_C
    change 𝒜 C = 𝒜 Q * 𝒜 D_C at hm
    rw [hC_card36, hDC_card3] at hm; omega
  let mkQ : C →* Q := QuotientGroup.mk' D_C
  have hmkQ_surj : 𝒴 mkQ := QuotientGroup.mk'_surjective D_C
  -- Helper: for any subgroup `U ≤ Q`, `Nat.card (U.comap mkQ) = Nat.card U * 3`
  have hcard_comap_mkQ : ∀ U : Subgroup Q, 𝒜 (U.comap mkQ) = 𝒜 U * 3 := fun U => by
    let M : Subgroup C := U.comap mkQ
    have hDC_le_M : D_C ≤ M := fun z hz => by
      change mkQ z ∈ U
      have hz0 : mkQ z = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' D_C).symm ▸ hz)
      rw [hz0]; exact U.one_mem
    -- Use `Subgroup.card_eq_card_quotient_mul_card_subgroup (D_C.subgroupOf M)`
    let D_M : Subgroup M := D_C.subgroupOf M
    haveI : D_M.Normal := Subgroup.normal_subgroupOf
    have hDM_card3 : 𝒜 D_M = 3 := (card_subgroupOf_eq hDC_le_M).trans hDC_card3
    let ψ : M →* U :=
      { toFun := fun m => ⟨mkQ m.1, m.2⟩
        map_one' := Subtype.ext (map_one mkQ)
        map_mul' := fun a b => Subtype.ext (map_mul mkQ a.1 b.1) }
    have hψ_surj : 𝒴 ψ := fun u => by
      obtain ⟨c, hc⟩ := hmkQ_surj u.1
      exact ⟨⟨c, by change mkQ c ∈ U; rw [hc]; exact u.2⟩, Subtype.ext hc⟩
    have hψ_ker : ψ.ker = D_M := by
      ext m
      change (ψ m = 1) ↔ m.1 ∈ D_C
      rw [Subtype.ext_iff]
      change mkQ m.1 = 1 ↔ m.1 ∈ D_C
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have hquot_eq_U : 𝒜 (M ⧸ D_M) = 𝒜 U := by
      rw [← hψ_ker]
      exact 𝒳 (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup D_M
    rw [hquot_eq_U, hDM_card3] at hm
    exact hm
  -- Show `Nat.card (Sylow 3 Q) = 4`
  let _ : Finite (Sylow 3 Q) := finite_sylow Q 3
  have hn3_Q_eq4 : 𝒜 (Sylow 3 Q) = 4 := by
    let U₀ : Sylow 3 Q := Classical.arbitrary (Sylow 3 Q)
    have hU0_card3 := sylow_card_of_eq_pow_mul 3 1 4 (by decide) (by decide) (by decide)
      (by rw [pow_one]; exact hQ_card12) U₀
    have hU0_idx4 : U₀.toSubgroup.index = 4 := by
      have hm := U₀.toSubgroup.index_mul_card
      change U₀.toSubgroup.index * 𝒜 U₀ = 𝒜 Q at hm
      rw [hU0_card3, hQ_card12] at hm; omega
    have hdvd4 : 𝒜 (Sylow 3 Q) ∣ 4 := hU0_idx4 ▸ Sylow.card_dvd_index U₀
    have hmod3 : 𝒜 (Sylow 3 Q) % 3 = 1 := card_sylow_modEq_one 3 Q
    have hn3_Q_ge2 : 2 ≤ 𝒜 (Sylow 3 Q) := by
      by_contra hlt2
      have hsubQ : Subsingleton (Sylow 3 Q) := 𝒥.mp (by omega)
      have hU0_norm : U₀.toSubgroup.Normal := U₀.normal_of_subsingleton
      let M : Subgroup C := U₀.toSubgroup.comap mkQ
      have hM_norm : M.Normal := hU0_norm.comap mkQ
      have hM_card9 : 𝒜 M = 9 := by
        change 𝒜 (U₀.toSubgroup.comap mkQ) = 9
        rw [hcard_comap_mkQ U₀.toSubgroup, show 𝒜 U₀.toSubgroup = 3 from hU0_card3]
      have hM_pg : IsPGroup 3 M := IsPGroup.of_card (n := 2) hM_card9
      obtain ⟨R_M, hM_le_RM⟩ := hM_pg.exists_le_sylow
      have hRM_card9 := sylow_card_of_eq_pow_mul 3 2 4 (by decide) (by decide) (by decide) hC_card36 R_M
      have hM_eq_RM : M = R_M.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hM_le_RM (hM_card9.trans hRM_card9.symm)
      have hRM_norm : R_M.toSubgroup.Normal := hM_eq_RM ▸ hM_norm
      -- Normal Sylow subgroup means `Subsingleton (Sylow 3 C)`, contradicting `hn3_C_eq4`!
      have hsubC : Subsingleton (Sylow 3 C) :=
        ⟨fun A B => by
          have hA : A = R_M := by
            obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq C R_M A
            apply Sylow.ext; ext x
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hRM_norm.conj_mem y hy c
            · intro hx; exact ⟨c⁻¹ * x * c, hRM_norm.conj_mem' x hx c, by simp [MulAut.conj_apply]; group⟩
          have hB : B = R_M := by
            obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq C R_M B
            apply Sylow.ext; ext x
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hRM_norm.conj_mem y hy c
            · intro hx; exact ⟨c⁻¹ * x * c, hRM_norm.conj_mem' x hx c, by simp [MulAut.conj_apply]; group⟩
          exact hA.trans hB.symm⟩
      have hle1 : 𝒜 (Sylow 3 C) ≤ 1 := 𝒥.mpr hsubC
      omega
    have hle4 := 𝒣 (by decide) hdvd4
    set n3q := 𝒜 (Sylow 3 Q)
    interval_cases n3q <;> omega
  -- Apply `unique_sylow2_of_card_12_sylow3_eq_4` to `Q`
  haveI hsub2Q : Subsingleton (Sylow 2 Q) := unique_sylow2_of_card_12_sylow3_eq_4 hQ_card12 hn3_Q_eq4
  let V₀ : Sylow 2 Q := Classical.arbitrary (Sylow 2 Q)
  have hV0_norm : V₀.toSubgroup.Normal := V₀.normal_of_subsingleton
  have hV0_card4 : 𝒜 V₀ = 4 :=
    sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hQ_card12 V₀
  let K : Subgroup C := V₀.toSubgroup.comap mkQ
  have hK_norm : K.Normal := hV0_norm.comap mkQ
  have hK_card12 : 𝒜 K = 12 := by rw [hcard_comap_mkQ V₀.toSubgroup]; exact congrArg (· * 3) hV0_card4
  -- In `K` (`|K| = 12`), `D_K := D_C.subgroupOf K` (`|D_K| = 3`) is central, so `W_K : Sylow 2 K` (`|W_K| = 4`) is unique!
  have hDC_le_K : D_C ≤ K := fun z hz => by
    change mkQ z ∈ V₀.toSubgroup
    have hz0 : mkQ z = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' D_C).symm ▸ hz)
    rw [hz0]; exact V₀.toSubgroup.one_mem
  let D_K : Subgroup K := D_C.subgroupOf K
  have hDK_card3 : 𝒜 D_K = 3 := (card_subgroupOf_eq hDC_le_K).trans hDC_card3
  let _ : Finite (Sylow 2 K) := finite_sylow K 2
  let W_K : Sylow 2 K := Classical.arbitrary (Sylow 2 K)
  have hWK_card4 : 𝒜 W_K = 4 :=
    sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hK_card12 W_K
  have hDK_le_normWK : D_K ≤ Subgroup.normalizer (W_K : Set K) := fun d hd =>
    Subgroup.mem_normalizer_iff.mpr fun w => by
      have hc : w.1 * d.1 = d.1 * w.1 := hDC_central d.1 hd w.1
      have heq : d * w * d⁻¹ = w := by
        apply Subtype.ext
        change d.1 * w.1 * d.1⁻¹ = w.1
        rw [← hc]; group
      rw [heq]
  have hnormWK_top : Subgroup.normalizer (W_K : Set K) = ⊤ := by
    have h4_dvd : 4 ∣ 𝒜 (Subgroup.normalizer (W_K : Set K)) :=
      hWK_card4 ▸ card_dvd_of_le W_K.le_normalizer
    have h3_dvd : 3 ∣ 𝒜 (Subgroup.normalizer (W_K : Set K)) :=
      hDK_card3 ▸ card_dvd_of_le hDK_le_normWK
    have h12_dvd : 12 ∣ 𝒜 (Subgroup.normalizer (W_K : Set K)) := 𝒦 (by decide) h4_dvd h3_dvd
    have hdvd12 : 𝒜 (Subgroup.normalizer (W_K : Set K)) ∣ 12 :=
      hK_card12 ▸ (Subgroup.normalizer (W_K : Set K)).card_subgroup_dvd_card
    exact subgroup_eq_of_le_of_card_eq le_top (by
      rw [Subgroup.card_top, hK_card12]
      exact 𝒭 hdvd12 h12_dvd)
  have hWK_unique : ∀ U : Subgroup K, IsPGroup 2 U → 𝒜 U = 4 → U = W_K.toSubgroup := by
    intro U hU_pg hU_4
    obtain ⟨T, hU_le_T⟩ := hU_pg.exists_le_sylow
    have hT_4 : 𝒜 T = 4 :=
      sylow_card_of_eq_pow_mul 2 2 3 (by decide) (by decide) (by decide) hK_card12 T
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq K W_K T
    have hk_norm : k ∈ Subgroup.normalizer (W_K : Set K) := hnormWK_top ▸ Subgroup.mem_top k
    have hk_eq : k • W_K = W_K := Sylow.smul_eq_iff_mem_normalizer.mpr hk_norm
    rw [hk_eq] at hU_le_T hT_4
    exact subgroup_eq_of_le_of_card_eq hU_le_T (hU_4.trans hWK_card4.symm)
  -- Map `W_K` into `S` as `W` (`|W| = 4`), show `C ≤ N_S(W)` (`36 ∣ |N_S(W)|`) and `P2 ≤ N_S(W)` (`8 ∣ |N_S(W)|`), `72 ≤ 60`!
  let homKS : K →* S := C.subtype.comp K.subtype
  have hhomKS_inj : 𝒠 homKS := C.subtype_injective.comp K.subtype_injective
  let W : Subgroup S := W_K.toSubgroup.map homKS
  have hW_card4 : 𝒜 W = 4 :=
    (Subgroup.card_map_of_injective hhomKS_inj).trans hWK_card4
  have hW_pg : IsPGroup 2 W := W_K.isPGroup'.map homKS
  have hC_le_NW : C ≤ Subgroup.normalizer (W : Set S) := by
    intro c hc
    -- Conjugate `W_K.toSubgroup` inside `K` by `c₀ := ⟨c, hc⟩ : C` (since `K ◁ C`)
    let c₀ : C := ⟨c, hc⟩
    let conjK : K ≃* K :=
      { toFun := fun k => ⟨c₀ * k.1 * c₀⁻¹, hK_norm.conj_mem k.1 k.2 c₀⟩
        invFun := fun k => ⟨c₀⁻¹ * k.1 * c₀, hK_norm.conj_mem' k.1 k.2 c₀⟩
        left_inv := fun k => by apply Subtype.ext; apply Subtype.ext; change c⁻¹ * (c * k.1.1 * c⁻¹) * c = k.1.1; group
        right_inv := fun k => by apply Subtype.ext; apply Subtype.ext; change c * (c⁻¹ * k.1.1 * c) * c⁻¹ = k.1.1; group
        map_mul' := fun a b => by apply Subtype.ext; apply Subtype.ext; change c * (a.1.1 * b.1.1) * c⁻¹ = (c * a.1.1 * c⁻¹) * (c * b.1.1 * c⁻¹); group }
    let U : Subgroup K := W_K.toSubgroup.map conjK.toMonoidHom
    have hU_pg : IsPGroup 2 U := W_K.isPGroup'.map conjK.toMonoidHom
    have hU_4 : 𝒜 U = 4 :=
      (Subgroup.card_map_of_injective conjK.injective).trans hWK_card4
    have hU_eq : U = W_K.toSubgroup := hWK_unique U hU_pg hU_4
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hs
      have hcw : conjK w ∈ U := ⟨w, hw, rfl⟩
      rw [hU_eq] at hcw
      exact ⟨conjK w, hcw, rfl⟩
    · obtain ⟨w, hw, hw_eq⟩ := hs
      have hcw : conjK.symm w ∈ W_K.toSubgroup := by
        have hwU : w ∈ U := hU_eq.symm ▸ hw
        obtain ⟨w', hw', hw'_eq⟩ := hwU
        have : conjK.symm w = w' := by rw [← hw'_eq]; exact conjK.symm_apply_apply w'
        rwa [this]
      refine ⟨conjK.symm w, hcw, ?_⟩
      change c⁻¹ * (homKS w) * c = s
      rw [hw_eq]; group
  obtain ⟨P2_W, hW_le_P2W⟩ := hW_pg.exists_le_sylow
  have hP2W_card8 : 𝒜 P2_W = 8 :=
    sylow_card_of_eq_pow_mul 2 3 45 (by decide) (by decide) (by decide) hcard P2_W
  let W_P2 : Subgroup P2_W.toSubgroup := W.subgroupOf P2_W.toSubgroup
  have hWP2_idx2 : W_P2.index = 2 := by
    have hm := W_P2.index_mul_card
    rw [card_subgroupOf_eq hW_le_P2W, hW_card4, show 𝒜 P2_W.toSubgroup = 8 from hP2W_card8] at hm
    omega
  have hWP2_norm : W_P2.Normal := Subgroup.normal_of_index_eq_two hWP2_idx2
  have hP2W_le_NW : P2_W.toSubgroup ≤ Subgroup.normalizer (W : Set S) := by
    intro p hp
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · have hc := hWP2_norm.conj_mem ⟨s, hW_le_P2W hs⟩ hs ⟨p, hp⟩
      exact hc
    · have hp_mem : p * s * p⁻¹ ∈ P2_W.toSubgroup := hW_le_P2W hs
      have hc := hWP2_norm.conj_mem ⟨p * s * p⁻¹, hp_mem⟩ hs ⟨p, hp⟩⁻¹
      change p⁻¹ * (p * s * p⁻¹) * (p⁻¹)⁻¹ ∈ W at hc
      have heq : p⁻¹ * (p * s * p⁻¹) * (p⁻¹)⁻¹ = s := by group
      rwa [heq] at hc
  have h36_NW : 36 ∣ 𝒜 (Subgroup.normalizer (W : Set S)) :=
    hC_card36 ▸ card_dvd_of_le hC_le_NW
  have h8_NW : 8 ∣ 𝒜 (Subgroup.normalizer (W : Set S)) :=
    hP2W_card8 ▸ card_dvd_of_le hP2W_le_NW
  have h9_NW : 9 ∣ 𝒜 (Subgroup.normalizer (W : Set S)) := dvd_trans (by decide : 9 ∣ 36) h36_NW
  have h72_NW : 72 ∣ 𝒜 (Subgroup.normalizer (W : Set S)) := 𝒦 (by decide) h8_NW h9_NW
  have hNW_ne_top : Subgroup.normalizer (W : Set S) ≠ ⊤ := by
    intro htop
    have hW_norm : W.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W hW_norm with hbot | hWtop
    · rw [hbot, Subgroup.card_bot] at hW_card4; omega
    · rw [hWtop, Subgroup.card_top, hcard] at hW_card4; omega
  have hNW_le60 := hproper_le_60 _ hNW_ne_top
  have h72_le := 𝒣 𝒯 h72_NW
  omega

theorem order_360_embed_model (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : 𝒜 S = 360) :
    Nonempty (S ≃* PSL2_9_Model) := by
  classical
  haveI : Fact (𝒨 2) := ⟨by decide⟩
  haveI : Fact (𝒨 3) := ⟨by decide⟩
  let _ : Fintype S := 𝒡 S
  -- Step 1: Every proper subgroup `H < S` has `H.index ≥ 6` and `Nat.card H ≤ 60`
  have hproper_le_60 : ∀ H : Subgroup S, H ≠ ⊤ → 𝒜 H ≤ 60 := by
    intro H hH
    have hdvd := two_mul_card_dvd_index_factorial hnc H hH
    rw [hcard] at hdvd
    have hidx_ge6 : 6 ≤ H.index := by
      by_contra hlt6
      have hle5 : H.index ≤ 5 := by omega
      set m := H.index
      change m ≤ 5 at hle5
      change 2 * 360 ∣ m.factorial at hdvd
      interval_cases m <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    nlinarith
  -- Step 2: Sylow 3-subgroups have card 9 (hence commutative), `n_3 = 10`, `|N3| = 36`
  let _ : Finite (Sylow 3 S) := finite_sylow S 3
  have hP3_card : ∀ P : Sylow 3 S, 𝒜 P = 9 :=
    sylow_card_of_eq_pow_mul 3 2 40 (by decide) (by decide) (by decide) hcard
  have hP3_comm : ∀ (P : Sylow 3 S) (a b : P.toSubgroup), a * b = b * a := fun P =>
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP3_card P)).is_comm.comm
  let P3 : Sylow 3 S := Classical.arbitrary (Sylow 3 S)
  let N3 : Subgroup S := Subgroup.normalizer (P3 : Set S)
  have hn3_eq10 : 𝒜 (Sylow 3 S) = 10 := by
    have hn3_ge2 := two_le_card_sylow hnc (by decide : 𝒨 3) (by rw [hcard]; decide)
    have hidx40 : P3.toSubgroup.index = 40 := by
      have hm := P3.toSubgroup.index_mul_card
      change P3.toSubgroup.index * 𝒜 P3 = 𝒜 S at hm
      rw [hP3_card P3, hcard] at hm; omega
    have hdvd40 : 𝒜 (Sylow 3 S) ∣ 40 := hidx40 ▸ Sylow.card_dvd_index P3
    have hmod3 : 𝒜 (Sylow 3 S) % 3 = 1 := card_sylow_modEq_one 3 S
    have hle40 := 𝒣 (by decide) hdvd40
    have hcases : 𝒜 (Sylow 3 S) = 4 ∨ 𝒜 (Sylow 3 S) = 10 ∨ 𝒜 (Sylow 3 S) = 40 := by
      set c := 𝒜 (Sylow 3 S)
      change 2 ≤ c at hn3_ge2; change c ∣ 40 at hdvd40; change c % 3 = 1 at hmod3; change c ≤ 40 at hle40
      interval_cases c <;> omega
    rcases hcases with hc4 | hc10 | hc40
    · exfalso
      have hN3_idx4 : N3.index = 4 := (Sylow.card_eq_index_normalizer P3).symm.trans hc4
      have hne_top : N3 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN3_idx4; omega
      have hle60 := hproper_le_60 N3 hne_top
      have hm := N3.index_mul_card; rw [hN3_idx4, hcard] at hm; omega
    · exact hc10
    · exfalso
      have hN3_idx40 : N3.index = 40 := (Sylow.card_eq_index_normalizer P3).symm.trans hc40
      have hN3_card9 : 𝒜 N3 = 9 := by
        have hm := N3.index_mul_card; rw [hN3_idx40, hcard] at hm; omega
      have hN3_eq_P3 : N3 = P3.toSubgroup :=
        (subgroup_eq_of_le_of_card_eq P3.le_normalizer ((hP3_card P3).trans hN3_card9.symm)).symm
      have hNP_le : N3 ≤ Subgroup.centralizer (P3 : Set S) := by
        rw [hN3_eq_P3]
        intro g hg
        exact Subgroup.mem_centralizer_iff.mpr fun x hx =>
          congrArg Subtype.val (hP3_comm P3 ⟨x, hx⟩ ⟨g, hg⟩)
      exact not_normalizer_le_centralizer hnc (by decide) P3 (by rw [hP3_card P3]; decide) hNP_le
  have hN3_idx10 : N3.index = 10 := (Sylow.card_eq_index_normalizer P3).symm.trans hn3_eq10
  have hN3_card36 : 𝒜 N3 = 36 := by
    have hm := N3.index_mul_card; rw [hN3_idx10, hcard] at hm; omega
  have hN3_ne_top : N3 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN3_idx10; omega
  -- Step 3: Distinct Sylow 3-subgroups intersect trivially (`Q₁ ⊓ Q₂ = ⊥`)
  have hsylow3_disjoint : ∀ Q₁ Q₂ : Sylow 3 S, Q₁ ≠ Q₂ →
      (Q₁.toSubgroup ⊓ Q₂.toSubgroup : Subgroup S) = ⊥ :=
    sylow3_disjoint_of_card_360 S hnc hcard hproper_le_60 hP3_card hP3_comm
  -- Step 4: Action on `X := S ⧸ N3` (`10` points), `P3` acts freely on `X \ {q1}`, `H2 ≤ N3` fixes `q₀ ≠ q1`
  let X := S ⧸ N3
  let _ : Fintype X := 𝒡 X
  have hcard_X : 𝒢 X = 10 := by
    rw [← 𝒝, ← Subgroup.index_eq_card, hN3_idx10]
  let q1 : X := QuotientGroup.mk 1
  have hsmul_q1_eq_iff : ∀ g : S, g • q1 = q1 ↔ g ∈ N3 := fun g => by
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : S) ↔ g ∈ N3
    rw [mul_one, QuotientGroup.eq]
    constructor
    · intro h; rw [mul_one] at h; exact inv_inv g ▸ N3.inv_mem h
    · intro h; rw [mul_one]; exact N3.inv_mem h
  have hP3_free : ∀ u : S, u ∈ P3.toSubgroup → ∀ q : X, q ≠ q1 → u • q = q → u = 1 := by
    intro u hu q hq_ne huq
    by_contra hu_ne1
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_not_N3 : g ∉ N3 := fun hg => hq_ne (by
      rw [← hsmul_q1_eq_iff g] at hg
      change QuotientGroup.mk (g * 1) = q1 at hg
      rwa [mul_one] at hg)
    change QuotientGroup.mk (u * g) = QuotientGroup.mk g at huq
    have hconj_inv : (u * g)⁻¹ * g ∈ N3 := QuotientGroup.eq.mp huq
    have hconj_N3 : g⁻¹ * u * g ∈ N3 := by
      have h := N3.inv_mem hconj_inv
      have heq : ((u * g)⁻¹ * g)⁻¹ = g⁻¹ * u * g := by group
      rwa [heq] at h
    -- `g⁻¹ * u * g` has 9-power order in `N3` (`|N3| = 36`), and `N3 ⧸ P3_N3` has card `4`, so `g⁻¹ * u * g ∈ P3`!
    let P3_N3 : Subgroup N3 := P3.toSubgroup.subgroupOf N3
    haveI : P3_N3.Normal := Subgroup.normal_in_normalizer
    have hP3N3_card9 : 𝒜 P3_N3 = 9 := (card_subgroupOf_eq P3.le_normalizer).trans (hP3_card P3)
    have hquot4 : 𝒜 (N3 ⧸ P3_N3) = 4 := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup P3_N3
      rw [hN3_card36, hP3N3_card9] at hm; omega
    let wN : N3 := ⟨g⁻¹ * u * g, hconj_N3⟩
    have hu9 : u ^ 9 = 1 := by
      have h1 : (⟨u, hu⟩ : P3.toSubgroup) ^ 9 = 1 := by
        have hp := pow_card_eq_one' (x := (⟨u, hu⟩ : P3.toSubgroup))
        rwa [show 𝒜 P3.toSubgroup = 9 from hP3_card P3] at hp
      exact congrArg Subtype.val h1
    have hwN9 : wN ^ 9 = 1 := by
      apply Subtype.ext
      change (g⁻¹ * u * g) ^ 9 = 1
      have hc := conj_pow_eq g⁻¹ u 9
      simp only [inv_inv] at hc
      rw [hc, hu9, mul_one, inv_mul_cancel]
    let bar_w : N3 ⧸ P3_N3 := QuotientGroup.mk' P3_N3 wN
    have hbar9 : bar_w ^ 9 = 1 := by rw [← map_pow, hwN9, map_one]
    have hbar4 : bar_w ^ 4 = 1 := by
      have hp := pow_card_eq_one' (x := bar_w)
      rwa [hquot4] at hp
    have hbar1 : bar_w = 1 := by
      calc bar_w = bar_w ^ 9 * ((bar_w ^ 4) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hbar9, hbar4]; group
    have hwN_mem : wN ∈ P3_N3 := (QuotientGroup.ker_mk' P3_N3) ▸ (MonoidHom.mem_ker.mpr hbar1)
    have hconj_P3 : g⁻¹ * u * g ∈ P3.toSubgroup := hwN_mem
    have hu_gP3 : u ∈ (g • P3).toSubgroup :=
      ⟨g⁻¹ * u * g, hconj_P3, by simp [MulAut.conj_apply]; group⟩
    have hu_inf : u ∈ (P3.toSubgroup ⊓ (g • P3).toSubgroup : Subgroup S) := ⟨hu, hu_gP3⟩
    have hP3_eq : P3 = g • P3 := by
      by_contra hne
      rw [hsylow3_disjoint P3 (g • P3) hne, Subgroup.mem_bot] at hu_inf
      exact hu_ne1 hu_inf
    exact hg_not_N3 (Sylow.smul_eq_iff_mem_normalizer.mp hP3_eq.symm)
  let _ : Finite (Sylow 2 N3) := finite_sylow N3 2
  let H2_N3 : Sylow 2 N3 := Classical.arbitrary (Sylow 2 N3)
  have hH2N3_card4 : 𝒜 H2_N3 = 4 :=
    sylow_card_of_eq_pow_mul 2 2 9 (by decide) (by decide) (by decide) hN3_card36 H2_N3
  let H2 : Subgroup S := H2_N3.toSubgroup.map N3.subtype
  have hH2_le_N3 : H2 ≤ N3 := by rintro _ ⟨h, _, rfl⟩; exact h.2
  have hH2_card4 : 𝒜 H2 = 4 :=
    (Subgroup.card_map_of_injective N3.subtype_injective).trans hH2N3_card4
  have hH2_pg : IsPGroup 2 H2 := H2_N3.isPGroup'.map N3.subtype
  let X_compl := {q : X // q ≠ q1}
  have hcard_Xcompl : 𝒢 X_compl = 9 := by
    have hsum := 𝒧 (Equiv.sumCompl (fun q : X => q = q1))
    rw [𝒩, ← 𝒝, ← 𝒝, hcard_X] at hsum
    haveI : Unique {q : X // q = q1} := ⟨⟨⟨q1, rfl⟩⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
    have hone : 𝒜 {q : X // q = q1} = 1 := 𝒲
    rw [hone, 𝒝] at hsum
    change 1 + 𝒢 X_compl = 10 at hsum
    omega
  -- `H2` acts on `X_compl`, and `9 ≡ |Fix(H2, X_compl)| [MOD 2]`, so `∃ q₀ ≠ q1` fixed by `H2`!
  let actH2 : MulAction H2 X_compl :=
    { smul := fun h q => ⟨h.1 • q.1, fun heq => q.2 (by
        have h1 : h.1⁻¹ • (h.1 • q.1) = h.1⁻¹ • q1 := congrArg (h.1⁻¹ • ·) heq
        rw [inv_smul_smul, (hsmul_q1_eq_iff h.1⁻¹).mpr (N3.inv_mem (hH2_le_N3 h.2))] at h1
        exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul S q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.1 b.1 q.1) }
  letI : MulAction H2 X_compl := actH2
  have hfix_mod : 𝒜 X_compl ≡ 𝒜 (MulAction.fixedPoints H2 X_compl) [MOD 2] :=
    hH2_pg.card_modEq_card_fixedPoints X_compl
  rw [𝒝, hcard_Xcompl] at hfix_mod
  have hfix_pos : 0 < 𝒜 (MulAction.fixedPoints H2 X_compl) := by
    have hm : 9 % 2 = 𝒜 (MulAction.fixedPoints H2 X_compl) % 2 := hfix_mod
    omega
  haveI : Nonempty (MulAction.fixedPoints H2 X_compl) := (Nat.card_pos_iff.mp hfix_pos).1
  obtain ⟨⟨⟨q₀, hq₀_ne⟩, hq₀_H2⟩⟩ := ‹Nonempty (MulAction.fixedPoints H2 X_compl)›
  have hH2_fix_q0 : ∀ h : S, h ∈ H2 → h • q₀ = q₀ := fun h hh =>
    congrArg Subtype.val (hq₀_H2 ⟨h, hh⟩)
  let orbMap : P3.toSubgroup → X_compl := fun u =>
    ⟨u.1 • q₀, fun heq => hq₀_ne (by
      have h1 : u.1⁻¹ • (u.1 • q₀) = u.1⁻¹ • q1 := congrArg (u.1⁻¹ • ·) heq
      rw [inv_smul_smul, (hsmul_q1_eq_iff u.1⁻¹).mpr (N3.inv_mem (P3.le_normalizer u.2))] at h1
      exact h1)⟩
  have horb_inj : 𝒠 orbMap := by
    intro u₁ u₂ heq
    have hsm : u₁.1 • q₀ = u₂.1 • q₀ := congrArg Subtype.val heq
    have hfix : (u₂.1⁻¹ * u₁.1) • q₀ = q₀ := by
      rw [mul_smul, hsm, inv_smul_smul]
    have hmem : u₂.1⁻¹ * u₁.1 ∈ P3.toSubgroup := P3.toSubgroup.mul_mem (P3.toSubgroup.inv_mem u₂.2) u₁.2
    have hone := hP3_free (u₂.1⁻¹ * u₁.1) hmem q₀ hq₀_ne hfix
    exact Subtype.ext (eq_of_inv_mul_eq_one hone).symm
  let _ : Fintype P3.toSubgroup := 𝒡 P3.toSubgroup
  have horb_bij : 𝒤 orbMap := (𝒞 orbMap).mpr
    ⟨horb_inj, by rw [← 𝒝, show 𝒜 P3.toSubgroup = 9 from hP3_card P3, hcard_Xcompl]⟩
  -- Step 5: Every involution `t' ∈ H2` inverts `P3`; `H2 = Subgroup.zpowers z` (`orderOf z = 4`)
  let φ₀ : S →* Equiv.Perm X := MulAction.toPermHom S X
  have hφ₀_inj : 𝒠 φ₀ := toPermHom_quotient_injective N3 hN3_ne_top
  have hsign_φ₀ : ∀ g : S, Equiv.Perm.sign (φ₀ g) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ₀
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : 𝒠 ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    intro g
    have hg : g ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hg
  have hinv_P3_of_invol : ∀ t' : S, t' ∈ H2 → orderOf t' = 2 →
      ∀ u : S, u ∈ P3.toSubgroup → t' * u * t'⁻¹ = u⁻¹ := by
    intro t' ht'_H2 hord_t'
    have ht'_ne1 : t' ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hord_t'; omega
    have ht'_sq : t' ^ 2 = 1 := hord_t' ▸ pow_orderOf_eq_one t'
    have ht'_mul : t' * t' = 1 := by rwa [← sq]
    have ht'_inv : t'⁻¹ = t' := inv_eq_of_mul_eq_one_right ht'_mul
    have ht'_N3 : t' ∈ N3 := hH2_le_N3 ht'_H2
    -- Subgroup `C_t ≤ P3.toSubgroup` of elements centralized by `t'`
    let C_t : Subgroup P3.toSubgroup :=
      { carrier := {u : P3.toSubgroup | t' * u.1 * t'⁻¹ = u.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change t' * (a.1 * b.1) * t'⁻¹ = a.1 * b.1
          calc t' * (a.1 * b.1) * t'⁻¹ = (t' * a.1 * t'⁻¹) * (t' * b.1 * t'⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change t' * a.1⁻¹ * t'⁻¹ = a.1⁻¹
          calc t' * a.1⁻¹ * t'⁻¹ = (t' * a.1 * t'⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    -- Fixed points of `φ₀ t'` on `X` are `{q1} ⊔ orbMap '' C_t`, so `|Fix(φ₀ t')| = 1 + |C_t|`
    have hfix_compl_iff : ∀ u : P3.toSubgroup, φ₀ t' (orbMap u).1 = (orbMap u).1 ↔ u ∈ C_t := fun u => by
      change t' • (u.1 • q₀) = u.1 • q₀ ↔ t' * u.1 * t'⁻¹ = u.1
      have htu_P3 : t' * u.1 * t'⁻¹ ∈ P3.toSubgroup :=
        (Subgroup.mem_normalizer_iff.mp ht'_N3 u.1).mp u.2
      have hcalc : t' • (u.1 • q₀) = (t' * u.1 * t'⁻¹) • q₀ := by
        calc t' • (u.1 • q₀) = (t' * u.1 * t'⁻¹) • (t' • q₀) := by
              rw [mul_smul (t' * u.1) t'⁻¹, mul_smul t' u.1, inv_smul_smul]
          _ = (t' * u.1 * t'⁻¹) • q₀ := by rw [hH2_fix_q0 t' ht'_H2]
      rw [hcalc]
      constructor
      · intro h
        have heq := horb_inj (Subtype.ext h : orbMap ⟨t' * u.1 * t'⁻¹, htu_P3⟩ = orbMap u)
        exact congrArg Subtype.val heq
      · intro h; rw [h]
    let FixX := 𝒸 (φ₀ t')
    have hq1_fix : q1 ∈ FixX := (hsmul_q1_eq_iff t').mpr ht'_N3
    let eFix : Unit ⊕ C_t ≃ FixX :=
      { toFun := Sum.elim (fun _ => ⟨q1, hq1_fix⟩)
          (fun u => ⟨(orbMap u.1).1, (hfix_compl_iff u.1).mpr u.2⟩)
        invFun := fun q =>
          if hq : q.1 = q1 then Sum.inl ()
          else
            let u := (Equiv.ofBijective orbMap horb_bij).symm ⟨q.1, hq⟩
            Sum.inr ⟨u, (hfix_compl_iff u).mp (by
              have hu_eq : (orbMap u).1 = q.1 :=
                congrArg Subtype.val ((Equiv.ofBijective orbMap horb_bij).apply_symm_apply ⟨q.1, hq⟩)
              rw [hu_eq]; exact q.2)⟩
        left_inv := by
          rintro (_ | ⟨u, hu⟩)
          · simp
          · have hne : (orbMap u).1 ≠ q1 := (orbMap u).2
            simp [hne]
        right_inv := fun ⟨q, hq⟩ => by
          by_cases h1 : q = q1
          · subst h1; simp
          · simp only [h1, ↓reduceDIte, Sum.elim_inr]
            apply Subtype.ext
            change Subtype.val ((Equiv.ofBijective orbMap horb_bij) ((Equiv.ofBijective orbMap horb_bij).symm ⟨q, h1⟩)) = q
            rw [Equiv.apply_symm_apply] }
    have hcard_Fix : 𝒢 FixX = 1 + 𝒜 C_t := by
      rw [← 𝒧 eFix, 𝒩, 𝒻, ← 𝒝]
    have hCt_dvd9 : 𝒜 C_t ∣ 9 := by
      have hd := C_t.card_subgroup_dvd_card
      rwa [show 𝒜 P3.toSubgroup = 9 from hP3_card P3] at hd
    have hCt_eq1 : 𝒜 C_t = 1 := by
      have hle9 := 𝒣 (by decide) hCt_dvd9
      have hCt_cases : 𝒜 C_t = 1 ∨ 𝒜 C_t = 3 ∨ 𝒜 C_t = 9 := by
        set cc := 𝒜 C_t
        change cc ∣ 9 at hCt_dvd9; change cc ≤ 9 at hle9
        interval_cases cc <;> omega
      rcases hCt_cases with hc1 | hc3 | hc9
      · exact hc1
      · exfalso
        have hφ_sq : (φ₀ t') ^ 2 = 1 := by rw [← map_pow, ht'_sq, map_one]
        have hs := Equiv.Perm.sign_of_pow_two_eq_one hφ_sq
        rw [hcard_X, hsign_φ₀ t', hcard_Fix, hc3] at hs
        exact absurd hs (by decide)
      · exfalso
        have hFix10 : 𝒢 FixX = 10 := by rw [hcard_Fix, hc9]
        have hbij_Fix : 𝒤 (Subtype.val : FixX → X) :=
          (𝒞 _).mpr ⟨Subtype.val_injective, hFix10.trans hcard_X.symm⟩
        have hφ_one : φ₀ t' = 1 := Equiv.ext fun q => by
          obtain ⟨z, rfl⟩ := hbij_Fix.2 q; exact z.2
        exact ht'_ne1 (hφ₀_inj (hφ_one.trans (map_one φ₀).symm))
    have hCt_bot : C_t = ⊥ := Subgroup.card_eq_one.mp hCt_eq1
    -- For any `u ∈ P3`, `w := (t' * u * t'⁻¹) * u` lies in `C_t = ⊥`, so `t' * u * t'⁻¹ = u⁻¹`!
    intro u hu
    have htu_P3 : t' * u * t'⁻¹ ∈ P3.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp ht'_N3 u).mp hu
    let w : P3.toSubgroup := ⟨(t' * u * t'⁻¹) * u, P3.toSubgroup.mul_mem htu_P3 hu⟩
    have hw_Ct : w ∈ C_t := by
      change t' * ((t' * u * t'⁻¹) * u) * t'⁻¹ = (t' * u * t'⁻¹) * u
      have hcomm_u : u * (t' * u * t'⁻¹) = (t' * u * t'⁻¹) * u :=
        congrArg Subtype.val (hP3_comm P3 ⟨u, hu⟩ ⟨t' * u * t'⁻¹, htu_P3⟩)
      calc t' * ((t' * u * t'⁻¹) * u) * t'⁻¹
          = (t' * t') * u * (t' * t')⁻¹ * (t' * u * t'⁻¹) := by group
        _ = u * (t' * u * t'⁻¹) := by rw [ht'_mul]; group
        _ = (t' * u * t'⁻¹) * u := hcomm_u
    rw [hCt_bot, Subgroup.mem_bot] at hw_Ct
    have hmul1 : (t' * u * t'⁻¹) * u = 1 := congrArg Subtype.val hw_Ct
    exact eq_inv_of_mul_eq_one_left hmul1
  -- Show `H2` has an element `z` of order `4`
  obtain ⟨z, hz_H2, hord_z⟩ : ∃ z : S, z ∈ H2 ∧ orderOf z = 4 := by
    by_contra! hall_ne4
    have hall_invol : ∀ h : S, h ∈ H2 → h ≠ 1 → orderOf h = 2 := by
      intro h hh hh_ne1
      have hdvd4 : orderOf h ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨h, hh⟩ : H2)
        have ho : orderOf (⟨h, hh⟩ : H2) = orderOf h :=
          (orderOf_injective H2.subtype Subtype.val_injective ⟨h, hh⟩).symm
        rw [ho, hH2_card4] at hd; exact hd
      have hle4 := 𝒣 (by decide) hdvd4
      have hne1 : orderOf h ≠ 1 := fun h1 => hh_ne1 (orderOf_eq_one_iff.mp h1)
      have hne4 : orderOf h ≠ 4 := hall_ne4 h hh
      set oh := orderOf h
      change oh ∣ 4 at hdvd4; change oh ≤ 4 at hle4; change oh ≠ 1 at hne1; change oh ≠ 4 at hne4
      interval_cases oh <;> omega
    -- `|H2| = 4` => pick two distinct nontrivial elements `t₁ ≠ t₂` in `H2`
    let _ : Fintype H2 := 𝒡 H2
    have hcard_non1 : 𝒢 {h : H2 // h.1 ≠ 1} = 3 := by
      have hsum := 𝒧 (Equiv.sumCompl (fun h : H2 => h.1 = 1))
      rw [𝒩, ← 𝒝, ← 𝒝,
        ← 𝒝, hH2_card4] at hsum
      have hone : 𝒜 {h : H2 // h.1 = 1} = 1 :=
        @𝒲 _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
      rw [hone, 𝒝] at hsum
      change 1 + 𝒢 {h : H2 // h.1 ≠ 1} = 4 at hsum
      omega
    haveI : Nontrivial {h : H2 // h.1 ≠ 1} := 𝒹.mp (by omega)
    obtain ⟨a, b, hab_ne⟩ := exists_pair_ne {h : H2 // h.1 ≠ 1}
    let t₁ : S := a.1.1
    let t₂ : S := b.1.1
    have ht1_H2 : t₁ ∈ H2 := a.1.2
    have ht2_H2 : t₂ ∈ H2 := b.1.2
    have ht1_ord2 : orderOf t₁ = 2 := hall_invol t₁ ht1_H2 a.2
    have ht2_ord2 : orderOf t₂ = 2 := hall_invol t₂ ht2_H2 b.2
    have ht2_sq : t₂ * t₂ = 1 := by rw [← sq]; exact ht2_ord2 ▸ pow_orderOf_eq_one t₂
    have ht12_ne1 : t₁ * t₂ ≠ 1 := by
      intro h12
      have heq : t₁ = t₂ := by
        calc t₁ = (t₁ * t₂) * t₂ := by rw [mul_assoc, ht2_sq, mul_one]
          _ = t₂ := by rw [h12, one_mul]
      exact hab_ne (Subtype.ext (Subtype.ext heq))
    have ht12_H2 : t₁ * t₂ ∈ H2 := H2.mul_mem ht1_H2 ht2_H2
    -- `t₁ * t₂` fixes `q1`, fixes `q₀`, and centralizes `P3`, so `φ₀ (t₁ * t₂) = 1`!
    have hφ_t12_one : φ₀ (t₁ * t₂) = 1 := Equiv.ext fun q => by
      by_cases hq1 : q = q1
      · rw [hq1]; exact (hsmul_q1_eq_iff (t₁ * t₂)).mpr (hH2_le_N3 ht12_H2)
      · obtain ⟨u, hu_eq⟩ := horb_bij.2 ⟨q, hq1⟩
        have hq_u : q = u.1 • q₀ := (congrArg Subtype.val hu_eq).symm
        rw [hq_u]
        change (t₁ * t₂) • (u.1 • q₀) = u.1 • q₀
        have hcomm_u : (t₁ * t₂) * u.1 * (t₁ * t₂)⁻¹ = u.1 := by
          have h2 := hinv_P3_of_invol t₂ ht2_H2 ht2_ord2 u.1 u.2
          have h1 := hinv_P3_of_invol t₁ ht1_H2 ht1_ord2 u.1⁻¹ (P3.toSubgroup.inv_mem u.2)
          calc (t₁ * t₂) * u.1 * (t₁ * t₂)⁻¹ = t₁ * (t₂ * u.1 * t₂⁻¹) * t₁⁻¹ := by group
            _ = t₁ * u.1⁻¹ * t₁⁻¹ := by rw [h2]
            _ = (u.1⁻¹)⁻¹ := h1
            _ = u.1 := inv_inv u.1
        calc (t₁ * t₂) • (u.1 • q₀)
            = ((t₁ * t₂) * u.1 * (t₁ * t₂)⁻¹) • ((t₁ * t₂) • q₀) := by
                rw [mul_smul ((t₁ * t₂) * u.1) (t₁ * t₂)⁻¹, mul_smul (t₁ * t₂) u.1, inv_smul_smul]
          _ = u.1 • q₀ := by rw [hcomm_u, hH2_fix_q0 (t₁ * t₂) ht12_H2]
    exact ht12_ne1 (hφ₀_inj (hφ_t12_one.trans (map_one φ₀).symm))
  have hz4 : z ^ 4 = 1 := hord_z ▸ pow_orderOf_eq_one z
  have hzpow_z : Subgroup.zpowers z = H2 :=
    subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hz_H2)
      ((Nat.card_zpowers z).trans (hord_z.trans hH2_card4.symm))
  have hord_z2 : orderOf (z ^ 2) = 2 := by
    rw [orderOf_pow' z (by decide : 2 ≠ 0), hord_z]; rfl
  have hz2_inv_P3 : ∀ u : S, u ∈ P3.toSubgroup → z ^ 2 * u * (z ^ 2)⁻¹ = u⁻¹ :=
    hinv_P3_of_invol (z ^ 2) (H2.pow_mem hz_H2 2) hord_z2
  -- Bijection `pow4Map : Fin 4 → H2` (`i ↦ z ^ i.val`)
  let pow4Map (i : Fin 4) : H2 := ⟨z ^ i.val, H2.pow_mem hz_H2 i.val⟩
  have hpow4_inj : 𝒠 pow4Map := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : z ^ i.val = z ^ j.val := congrArg Subtype.val hij
    have hsub : z ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := z ^ i.val)
      rw [← pow_add, 𝒰 hle, heq, mul_one]
    have hd : 4 ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub
      rwa [hord_z] at hd0
    exact Fin.ext (by have := 𝒬 hd (by omega); omega)
  let _ : Fintype H2 := 𝒡 H2
  have hpow4_bij : 𝒤 pow4Map := (𝒞 pow4Map).mpr
    ⟨hpow4_inj, by rw [𝒪, ← 𝒝, hH2_card4]⟩
  have hmem_H2_cases : ∀ h : S, h ∈ H2 → h = 1 ∨ h = z ∨ h = z ^ 2 ∨ h = z ^ 3 := fun h hh => by
    obtain ⟨k, hk⟩ := hpow4_bij.2 ⟨h, hh⟩
    have heq : h = z ^ k.val := (congrArg Subtype.val hk).symm
    fin_cases k
    · left; simpa using heq
    · right; left; simpa using heq
    · right; right; left; exact heq
    · right; right; right; exact heq
  -- Step 6: `P3` has exponent `3` (`C_3 × C_3`), basis `x₁, x₂ := z * x₁ * z⁻¹`, construct `eLabel : Fin 10 ≃ X`
  have hexp3 : ∀ u : S, u ∈ P3.toSubgroup → u ^ 3 = 1 := by
    intro u hu
    by_contra hu3_ne1
    have hdvd9 : orderOf u ∣ 9 := by
      have hd := orderOf_dvd_natCard (⟨u, hu⟩ : P3.toSubgroup)
      have ho : orderOf (⟨u, hu⟩ : P3.toSubgroup) = orderOf u :=
        (orderOf_injective P3.toSubgroup.subtype Subtype.val_injective ⟨u, hu⟩).symm
      have hp3 : 𝒜 P3.toSubgroup = 9 := hP3_card P3
      rwa [ho, hp3] at hd
    have hord9 : orderOf u = 9 := by
      have hle9 := 𝒣 (by decide) hdvd9
      have hndvd3 : ¬ orderOf u ∣ 3 := fun ⟨d, hd⟩ => hu3_ne1 (by
        rw [hd, pow_mul, pow_orderOf_eq_one, one_pow])
      set ou := orderOf u
      change ou ∣ 9 at hdvd9; change ou ≤ 9 at hle9; change ¬ ou ∣ 3 at hndvd3
      interval_cases ou <;> omega
    have hu9 : u ^ 9 = 1 := hord9 ▸ pow_orderOf_eq_one u
    let pow9Map (i : Fin 9) : P3.toSubgroup := ⟨u ^ i.val, P3.toSubgroup.pow_mem hu i.val⟩
    have hpow9_inj : 𝒠 pow9Map := by
      intro i j hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm (by omega)).symm
      have heq : u ^ i.val = u ^ j.val := congrArg Subtype.val hij
      have hsub : u ^ (j.val - i.val) = 1 := by
        apply mul_left_cancel (a := u ^ i.val)
        rw [← pow_add, 𝒰 hle, heq, mul_one]
      have hd : 9 ∣ j.val - i.val := by
        have hd0 := orderOf_dvd_of_pow_eq_one hsub
        rwa [hord9] at hd0
      exact Fin.ext (by have := 𝒬 hd (by omega); omega)
    have hpow9_bij : 𝒤 pow9Map := (𝒞 pow9Map).mpr
      ⟨hpow9_inj, by rw [𝒪, ← 𝒝, show 𝒜 P3.toSubgroup = 9 from hP3_card P3]⟩
    have hzu_P3 : z * u * z⁻¹ ∈ P3.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp (hH2_le_N3 hz_H2) u).mp hu
    obtain ⟨r, hr⟩ := hpow9_bij.2 ⟨z * u * z⁻¹, hzu_P3⟩
    have hr_eq : z * u * z⁻¹ = u ^ r.val := (congrArg Subtype.val hr).symm
    have hz2_pow : z ^ 2 * u * (z ^ 2)⁻¹ = u ^ ((r.val * r.val) % 9) := by
      have hc2 : z ^ 2 * u * (z ^ 2)⁻¹ = u ^ (r.val * r.val) := by
        calc z ^ 2 * u * (z ^ 2)⁻¹ = z * (z * u * z⁻¹) * z⁻¹ := by rw [sq]; group
          _ = z * u ^ r.val * z⁻¹ := by rw [hr_eq]
          _ = (z * u * z⁻¹) ^ r.val := (conj_pow_eq z u r.val).symm
          _ = (u ^ r.val) ^ r.val := by rw [hr_eq]
          _ = u ^ (r.val * r.val) := (pow_mul u r.val r.val).symm
      rw [hc2]
      have hmod_eq : u ^ (r.val * r.val) = u ^ ((r.val * r.val) % 9) := by
        conv_lhs => rw [← 𝒶 (r.val * r.val) 9]
        rw [pow_add, pow_mul, hu9, one_pow, one_mul]
      exact hmod_eq
    have hz2_u8 : z ^ 2 * u * (z ^ 2)⁻¹ = u ^ 8 := by
      rw [hz2_inv_P3 u hu]
      apply mul_left_cancel (a := u)
      rw [mul_inv_cancel, ← pow_succ', hu9]
    have hfin_eq : pow9Map ⟨(r.val * r.val) % 9, 𝒷 _ (by decide)⟩ = pow9Map ⟨8, by decide⟩ :=
      Subtype.ext (hz2_pow.symm.trans hz2_u8)
    have hmod8 : (r.val * r.val) % 9 = 8 := congrArg Fin.val (hpow9_inj hfin_eq)
    fin_cases r <;> revert hmod8 <;> decide
  -- Pick `1 ≠ x₁ ∈ P3` and `x₂ = z * x₁ * z⁻¹ ∈ P3` as plain free variables (not `let`s) so `group` simplifies powers
  have h3_dvd_P3_fin : 3 ∣ 𝒢 P3.toSubgroup := by
    rw [← 𝒝, show 𝒜 P3.toSubgroup = 9 from hP3_card P3]; decide
  obtain ⟨x₁_sub, hx₁_ord_sub⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd_P3_fin
  obtain ⟨x₁, hx1_P3, hord_x1⟩ : ∃ x₁ : S, x₁ ∈ P3.toSubgroup ∧ orderOf x₁ = 3 :=
    ⟨x₁_sub.1, x₁_sub.2,
      (orderOf_injective P3.toSubgroup.subtype Subtype.val_injective x₁_sub).trans hx₁_ord_sub⟩
  have hx1_3 : x₁ ^ 3 = 1 := hexp3 x₁ hx1_P3
  obtain ⟨x₂, hx2_def⟩ : ∃ x₂ : S, x₂ = z * x₁ * z⁻¹ := ⟨z * x₁ * z⁻¹, rfl⟩
  have hx2_P3 : x₂ ∈ P3.toSubgroup := by
    rw [hx2_def]; exact (Subgroup.mem_normalizer_iff.mp (hH2_le_N3 hz_H2) x₁).mp hx1_P3
  have hx2_3 : x₂ ^ 3 = 1 := hexp3 x₂ hx2_P3
  have hz_x2_conj : z * x₂ * z⁻¹ = x₁ ^ 2 := by
    calc z * x₂ * z⁻¹ = z * (z * x₁ * z⁻¹) * z⁻¹ := by rw [hx2_def]
      _ = z ^ 2 * x₁ * (z ^ 2)⁻¹ := by rw [sq]; group
      _ = x₁⁻¹ := hz2_inv_P3 x₁ hx1_P3
      _ = x₁ ^ 2 := by
        apply mul_left_cancel (a := x₁)
        rw [mul_inv_cancel, ← pow_succ', hx1_3]
  have hx12_comm : x₁ * x₂ = x₂ * x₁ :=
    congrArg Subtype.val (hP3_comm P3 ⟨x₁, hx1_P3⟩ ⟨x₂, hx2_P3⟩)
  -- `x₂ ∉ {1, x₁, x₁^2}`
  have hx2_not_pow_x1 : ∀ k : Fin 3, x₂ ≠ x₁ ^ k.val := by
    intro k hk
    have hc : x₁ ^ 2 = x₁ ^ (k.val * k.val) := by
      calc x₁ ^ 2 = z * x₂ * z⁻¹ := hz_x2_conj.symm
        _ = z * x₁ ^ k.val * z⁻¹ := by rw [hk]
        _ = (z * x₁ * z⁻¹) ^ k.val := (conj_pow_eq z x₁ k.val).symm
        _ = (x₁ ^ k.val) ^ k.val := by rw [← hx2_def, hk]
        _ = x₁ ^ (k.val * k.val) := (pow_mul x₁ k.val k.val).symm
    fin_cases k
    · dsimp at hc; rw [pow_zero] at hc
      have hd0 := orderOf_dvd_of_pow_eq_one hc; rw [hord_x1] at hd0; omega
    · dsimp at hc
      have hx1_1 : x₁ = 1 := by
        apply mul_left_cancel (a := x₁)
        simpa [sq] using hc
      rw [hx1_1, orderOf_one] at hord_x1; omega
    · dsimp at hc
      have hx1_4 : x₁ ^ 4 = x₁ := by rw [show 4 = 3 + 1 from rfl, pow_add, hx1_3, one_mul, pow_one]
      rw [hx1_4] at hc
      have hx1_1 : x₁ = 1 := by
        apply mul_left_cancel (a := x₁)
        simpa [sq] using hc
      rw [hx1_1, orderOf_one] at hord_x1; omega
  -- Bijection `gridMap : Fin 9 → P3.toSubgroup` (`i ↦ x₁ ^ (i / 3) * x₂ ^ (i % 3)`)
  let gridMap : Fin 9 → P3.toSubgroup := fun i =>
    ⟨x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3),
      P3.toSubgroup.mul_mem (P3.toSubgroup.pow_mem hx1_P3 _) (P3.toSubgroup.pow_mem hx2_P3 _)⟩
  have hgrid_inj : 𝒠 gridMap := by
    intro i j hij
    have heq : x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3) = x₁ ^ (j.val / 3) * x₂ ^ (j.val % 3) :=
      congrArg Subtype.val hij
    have hmod_eq : i.val % 3 = j.val % 3 := by
      by_contra hne_b
      wlog hlt_b : i.val % 3 < j.val % 3 generalizing i j
      · exact this hij.symm heq.symm (Ne.symm hne_b) (by omega)
      have hpow_b : x₂ ^ (j.val % 3 - i.val % 3) = (x₁ ^ (j.val / 3))⁻¹ * x₁ ^ (i.val / 3) := by
        apply mul_right_cancel (b := x₂ ^ (i.val % 3))
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt_b)]
        symm
        calc (x₁ ^ (j.val / 3))⁻¹ * x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3)
            = (x₁ ^ (j.val / 3))⁻¹ * (x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3)) := by group
          _ = (x₁ ^ (j.val / 3))⁻¹ * (x₁ ^ (j.val / 3) * x₂ ^ (j.val % 3)) := by rw [heq]
          _ = x₂ ^ (j.val % 3) := by group
      -- `(x₁ ^ a₂)⁻¹ * x₁ ^ a₁` is `x₁ ^ c` for some `c : Fin 3`, while `j % 3 - i % 3 ∈ {1, 2}`!
      have hx1_pow : ∃ c : Fin 3, (x₁ ^ (j.val / 3))⁻¹ * x₁ ^ (i.val / 3) = x₁ ^ c.val := by
        have ha1 : i.val / 3 < 3 := by omega
        have ha2 : j.val / 3 < 3 := by omega
        set a1 := i.val / 3; set a2 := j.val / 3
        interval_cases a1 <;> interval_cases a2
        · exact ⟨0, by dsimp; group⟩
        · refine ⟨2, ?_⟩; dsimp; apply mul_left_cancel (a := x₁); rw [← pow_succ', hx1_3]; group
        · refine ⟨1, ?_⟩; dsimp; apply mul_left_cancel (a := x₁ ^ 2); rw [← pow_add, hx1_3]; group
        · exact ⟨1, by dsimp; group⟩
        · exact ⟨0, by dsimp; group⟩
        · refine ⟨2, ?_⟩; dsimp; apply mul_left_cancel (a := x₁ ^ 2); calc x₁ ^ 2 * ((x₁ ^ 2)⁻¹ * x₁ ^ 1) = x₁ := by group
            _ = x₁ ^ 2 * x₁ ^ 2 := by rw [← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_add, hx1_3, one_mul, pow_one]
        · exact ⟨2, by dsimp; group⟩
        · refine ⟨1, ?_⟩; dsimp; rw [show x₁ ^ 2 = x₁ * x₁ from sq x₁]; group
        · exact ⟨0, by dsimp; group⟩
      obtain ⟨c, hc⟩ := hx1_pow
      rw [hc] at hpow_b
      have hd_cases : j.val % 3 - i.val % 3 = 1 ∨ j.val % 3 - i.val % 3 = 2 := by omega
      rcases hd_cases with hd1 | hd2
      · rw [hd1, pow_one] at hpow_b
        exact hx2_not_pow_x1 c hpow_b
      · rw [hd2] at hpow_b
        have hx2_eq : x₂ = x₁ ^ ((2 * c.val) % 3) := by
          calc x₂ = x₂ ^ 4 := by rw [show 4 = 3 + 1 from rfl, pow_add, hx2_3, one_mul, pow_one]
            _ = (x₂ ^ 2) ^ 2 := by group
            _ = (x₁ ^ c.val) ^ 2 := by rw [hpow_b]
            _ = x₁ ^ (2 * c.val) := by rw [← pow_mul, mul_comm]
            _ = x₁ ^ ((2 * c.val) % 3) := by
              conv_lhs => rw [← 𝒶 (2 * c.val) 3]
              rw [pow_add, pow_mul, hx1_3, one_pow, one_mul]
        exact hx2_not_pow_x1 ⟨(2 * c.val) % 3, 𝒷 _ (by decide)⟩ hx2_eq
    have hdiv_eq : i.val / 3 = j.val / 3 := by
      wlog hle_a : i.val / 3 ≤ j.val / 3 generalizing i j
      · exact (this hij.symm heq.symm hmod_eq.symm (by omega)).symm
      rw [hmod_eq] at heq
      have hx1_eq : x₁ ^ (i.val / 3) = x₁ ^ (j.val / 3) := mul_right_cancel heq
      have hsub : x₁ ^ (j.val / 3 - i.val / 3) = 1 := by
        apply mul_left_cancel (a := x₁ ^ (i.val / 3))
        rw [← pow_add, 𝒰 hle_a, hx1_eq, mul_one]
      have hd3 : 3 ∣ j.val / 3 - i.val / 3 := by
        have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x1] at hd0
      have := 𝒬 hd3 (by omega)
      omega
    exact Fin.ext (by omega)
  have hgrid_bij : 𝒤 gridMap := (𝒞 gridMap).mpr
    ⟨hgrid_inj, by rw [𝒪, ← 𝒝, show 𝒜 P3.toSubgroup = 9 from hP3_card P3]⟩
  -- Build `eLabel : Fin 10 ≃ X` (`0..8 ↦ orbMap (gridMap i)`, `9 ↦ q1`)
  let e9 : Fin 9 ≃ X_compl := (Equiv.ofBijective gridMap hgrid_bij).trans (Equiv.ofBijective orbMap horb_bij)
  let eLabel : Fin 10 ≃ X :=
    { toFun := fun i => if hi : i.val < 9 then (e9 ⟨i.val, hi⟩).1 else q1
      invFun := fun q =>
        if hq : q = q1 then 9
        else
          let j := e9.symm ⟨q, hq⟩
          ⟨j.val, by omega⟩
      left_inv := fun i => by
        by_cases hi : i.val < 9
        · simp only [hi, ↓reduceDIte]
          have hne : (e9 ⟨i.val, hi⟩).1 ≠ q1 := (e9 ⟨i.val, hi⟩).2
          simp only [hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hi9 : i = 9 := Fin.ext (by omega)
          subst hi9; simp
      right_inv := fun q => by
        by_cases hq : q = q1
        · subst hq; simp
        · simp only [hq, ↓reduceDIte]
          have hj : (e9.symm ⟨q, hq⟩).val < 9 := (e9.symm ⟨q, hq⟩).isLt
          simp only [hj, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply] }
  let φ : S →* Equiv.Perm (Fin 10) := (permCongrMulEquiv eLabel.symm).toMonoidHom.comp φ₀
  have hφ_inj : 𝒠 φ := (permCongrMulEquiv eLabel.symm).injective.comp hφ₀_inj
  have hsign_φ : ∀ g : S, Equiv.Perm.sign (φ g) = 1 := fun g => by
    change Equiv.Perm.sign (eLabel.symm.permCongr (φ₀ g)) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact hsign_φ₀ g
  have hφ_apply_eq : ∀ (g : S) (i j : Fin 10), g • eLabel i = eLabel j → φ g i = j := fun g i j h => by
    change eLabel.symm (g • eLabel i) = j
    rw [h, eLabel.symm_apply_apply]
  have heLabel_lt9 : ∀ (i : Fin 10) (hi : i.val < 9),
      eLabel i = (x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3)) • q₀ := fun i hi => by
    change (if h : i.val < 9 then (e9 ⟨i.val, h⟩).1 else q1) = _
    simp [hi, e9, gridMap, orbMap]
  have heLabel_9 : eLabel 9 = q1 := by
    change (if h : (9 : Fin 10).val < 9 then (e9 ⟨(9 : Fin 10).val, h⟩).1 else q1) = q1
    simp
  have heLabel_ab : ∀ (i : Fin 10) (a b : ℕ),
      i.val < 9 → i.val / 3 = a → i.val % 3 = b → eLabel i = (x₁ ^ a * x₂ ^ b) • q₀ := by
    intro i a b hi ha hb
    rw [heLabel_lt9 i hi, ha, hb]
  -- Verify `φ x₁ = x1_p`, `φ x₂ = x2_p`, `φ z = z_p`
  have hφ_x1 : φ x₁ = x1_p := by
    apply Equiv.ext; intro i
    apply hφ_apply_eq
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heLabel_ab 0 0 0 (by decide) (by decide) (by decide), heLabel_ab (x1_p 0) 1 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 1 0 1 (by decide) (by decide) (by decide), heLabel_ab (x1_p 1) 1 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 2 0 2 (by decide) (by decide) (by decide), heLabel_ab (x1_p 2) 1 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 3 1 0 (by decide) (by decide) (by decide), heLabel_ab (x1_p 3) 2 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one, sq]
    · rw [heLabel_ab 4 1 1 (by decide) (by decide) (by decide), heLabel_ab (x1_p 4) 2 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_one, sq, mul_assoc]
    · rw [heLabel_ab 5 1 2 (by decide) (by decide) (by decide), heLabel_ab (x1_p 5) 2 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_one, sq x₁, mul_assoc]
    · rw [heLabel_ab 6 2 0 (by decide) (by decide) (by decide), heLabel_ab (x1_p 6) 0 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_zero, mul_one, ← pow_succ', hx1_3, pow_zero, mul_one]
    · rw [heLabel_ab 7 2 1 (by decide) (by decide) (by decide), heLabel_ab (x1_p 7) 0 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [← mul_assoc, ← pow_succ', hx1_3, pow_zero]
    · rw [heLabel_ab 8 2 2 (by decide) (by decide) (by decide), heLabel_ab (x1_p 8) 0 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [← mul_assoc, ← pow_succ', hx1_3, pow_zero]
    · change x₁ • eLabel 9 = eLabel 9
      rw [heLabel_9]; exact (hsmul_q1_eq_iff x₁).mpr (P3.le_normalizer hx1_P3)
  have hx2_x1_comm : x₂ * x₁ = x₁ * x₂ := hx12_comm.symm
  have hx2_x1sq_comm : x₂ * x₁ ^ 2 = x₁ ^ 2 * x₂ := by
    rw [sq, ← mul_assoc, hx2_x1_comm, mul_assoc, hx2_x1_comm, ← mul_assoc]
  have hφ_x2 : φ x₂ = x2_p := by
    apply Equiv.ext; intro i
    apply hφ_apply_eq
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heLabel_ab 0 0 0 (by decide) (by decide) (by decide), heLabel_ab (x2_p 0) 0 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one]
    · rw [heLabel_ab 1 0 1 (by decide) (by decide) (by decide), heLabel_ab (x2_p 1) 0 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀); simp [pow_zero, pow_one, sq]
    · rw [heLabel_ab 2 0 2 (by decide) (by decide) (by decide), heLabel_ab (x2_p 2) 0 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      simp only [pow_zero, one_mul, ← pow_succ', hx2_3]
    · rw [heLabel_ab 3 1 0 (by decide) (by decide) (by decide), heLabel_ab (x2_p 3) 1 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      simp only [pow_zero, pow_one, mul_one, hx2_x1_comm]
    · rw [heLabel_ab 4 1 1 (by decide) (by decide) (by decide), heLabel_ab (x2_p 4) 1 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      simp only [pow_one, sq, ← mul_assoc, hx2_x1_comm]
    · rw [heLabel_ab 5 1 2 (by decide) (by decide) (by decide), heLabel_ab (x2_p 5) 1 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_one, pow_zero, mul_one, ← mul_assoc, hx2_x1_comm, mul_assoc, ← pow_succ', hx2_3, mul_one]
    · rw [heLabel_ab 6 2 0 (by decide) (by decide) (by decide), heLabel_ab (x2_p 6) 2 1 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_zero, pow_one, mul_one, hx2_x1sq_comm]
    · rw [heLabel_ab 7 2 1 (by decide) (by decide) (by decide), heLabel_ab (x2_p 7) 2 2 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_one, ← mul_assoc, hx2_x1sq_comm, mul_assoc, ← sq x₂]
    · rw [heLabel_ab 8 2 2 (by decide) (by decide) (by decide), heLabel_ab (x2_p 8) 2 0 (by decide) (by decide) (by decide), ← mul_smul]
      apply congrArg (· • q₀)
      rw [pow_zero, mul_one, ← mul_assoc, hx2_x1sq_comm, mul_assoc, ← pow_succ', hx2_3, mul_one]
    · change x₂ • eLabel 9 = eLabel 9
      rw [heLabel_9]; exact (hsmul_q1_eq_iff x₂).mpr (P3.le_normalizer hx2_P3)
  have hz_smul_grid : ∀ a b : ℕ,
      z • ((x₁ ^ a * x₂ ^ b) • q₀) = ((x₁ ^ 2) ^ b * x₂ ^ a) • q₀ := fun a b => by
    have hcomm_ab : x₂ ^ a * (x₁ ^ 2) ^ b = (x₁ ^ 2) ^ b * x₂ ^ a :=
      congrArg Subtype.val (hP3_comm P3
        ⟨x₂ ^ a, P3.toSubgroup.pow_mem hx2_P3 a⟩
        ⟨(x₁ ^ 2) ^ b, P3.toSubgroup.pow_mem (P3.toSubgroup.pow_mem hx1_P3 2) b⟩)
    calc z • ((x₁ ^ a * x₂ ^ b) • q₀)
        = (z * (x₁ ^ a * x₂ ^ b) * z⁻¹) • (z • q₀) := by
            rw [mul_smul (z * (x₁ ^ a * x₂ ^ b)) z⁻¹, mul_smul z (x₁ ^ a * x₂ ^ b), inv_smul_smul]
      _ = ((z * x₁ ^ a * z⁻¹) * (z * x₂ ^ b * z⁻¹)) • q₀ := by
          rw [hH2_fix_q0 z hz_H2]
          apply congrArg (· • q₀)
          group
      _ = ((z * x₁ * z⁻¹) ^ a * (z * x₂ * z⁻¹) ^ b) • q₀ := by
          rw [← conj_pow_eq, ← conj_pow_eq]
      _ = (x₂ ^ a * (x₁ ^ 2) ^ b) • q₀ := by rw [← hx2_def, hz_x2_conj]
      _ = ((x₁ ^ 2) ^ b * x₂ ^ a) • q₀ := by rw [hcomm_ab]
  have hx1_4_eq1 : (x₁ ^ 2) ^ 2 = x₁ ^ 1 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hx1_3, one_mul]
  have hφ_z : φ z = z_p := by
    apply Equiv.ext; intro i
    apply hφ_apply_eq
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heLabel_ab 0 0 0 (by decide) (by decide) (by decide), heLabel_ab (z_p 0) 0 0 (by decide) (by decide) (by decide), hz_smul_grid 0 0]
      apply congrArg (· • q₀); simp [pow_zero]
    · rw [heLabel_ab 1 0 1 (by decide) (by decide) (by decide), heLabel_ab (z_p 1) 2 0 (by decide) (by decide) (by decide), hz_smul_grid 0 1]
      apply congrArg (· • q₀); simp [pow_one]
    · rw [heLabel_ab 2 0 2 (by decide) (by decide) (by decide), heLabel_ab (z_p 2) 1 0 (by decide) (by decide) (by decide), hz_smul_grid 0 2, hx1_4_eq1]
    · rw [heLabel_ab 3 1 0 (by decide) (by decide) (by decide), heLabel_ab (z_p 3) 0 1 (by decide) (by decide) (by decide), hz_smul_grid 1 0]
      apply congrArg (· • q₀); simp [pow_zero]
    · rw [heLabel_ab 4 1 1 (by decide) (by decide) (by decide), heLabel_ab (z_p 4) 2 1 (by decide) (by decide) (by decide), hz_smul_grid 1 1]
      apply congrArg (· • q₀); simp [pow_one]
    · rw [heLabel_ab 5 1 2 (by decide) (by decide) (by decide), heLabel_ab (z_p 5) 1 1 (by decide) (by decide) (by decide), hz_smul_grid 1 2, hx1_4_eq1]
    · rw [heLabel_ab 6 2 0 (by decide) (by decide) (by decide), heLabel_ab (z_p 6) 0 2 (by decide) (by decide) (by decide), hz_smul_grid 2 0]
      apply congrArg (· • q₀); simp [pow_zero]
    · rw [heLabel_ab 7 2 1 (by decide) (by decide) (by decide), heLabel_ab (z_p 7) 2 2 (by decide) (by decide) (by decide), hz_smul_grid 2 1]
      apply congrArg (· • q₀); simp [pow_one]
    · rw [heLabel_ab 8 2 2 (by decide) (by decide) (by decide), heLabel_ab (z_p 8) 1 2 (by decide) (by decide) (by decide), hz_smul_grid 2 2, hx1_4_eq1]
    · change z • eLabel 9 = eLabel 9
      rw [heLabel_9]; exact (hsmul_q1_eq_iff z).mpr (hH2_le_N3 hz_H2)
  -- Stabilizer lemma: if `(φ w) 9 = 9` and `(φ w) 0 = 0`, then `w ∈ H2` (`φ w ∈ {1, z_p, z_p^2, z_p^3}`)!
  have hstab_9_0 : ∀ w : S, φ w 9 = 9 → φ w 0 = 0 →
      (φ w = 1 ∨ φ w = z_p ∨ φ w = z_p ^ 2 ∨ φ w = z_p ^ 3) := by
    intro w hw9 hw0
    -- `mulMap : P3.toSubgroup × H2 → N3` is bijective (`9 * 4 = 36`)
    let mulMap : P3.toSubgroup × H2 → N3 := fun uh =>
      ⟨uh.1.1 * uh.2.1, N3.mul_mem (P3.le_normalizer uh.1.2) (hH2_le_N3 uh.2.2)⟩
    have hmul_inj : 𝒠 mulMap := by
      rintro ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ heq
      have hm : u₁.1 * h₁.1 = u₂.1 * h₂.1 := congrArg Subtype.val heq
      have hcommon : u₂.1⁻¹ * u₁.1 = h₂.1 * h₁.1⁻¹ := by
        calc u₂.1⁻¹ * u₁.1 = u₂.1⁻¹ * (u₁.1 * h₁.1) * h₁.1⁻¹ := by group
          _ = u₂.1⁻¹ * (u₂.1 * h₂.1) * h₁.1⁻¹ := by rw [hm]
          _ = h₂.1 * h₁.1⁻¹ := by group
      have memP3 : u₂.1⁻¹ * u₁.1 ∈ P3.toSubgroup := P3.toSubgroup.mul_mem (P3.toSubgroup.inv_mem u₂.2) u₁.2
      have memH2 : u₂.1⁻¹ * u₁.1 ∈ H2 := hcommon ▸ H2.mul_mem h₂.2 (H2.inv_mem h₁.2)
      have hd9 : orderOf (u₂.1⁻¹ * u₁.1) ∣ 9 := by
        have hd := orderOf_dvd_natCard (⟨u₂.1⁻¹ * u₁.1, memP3⟩ : P3.toSubgroup)
        have ho : orderOf (⟨u₂.1⁻¹ * u₁.1, memP3⟩ : P3.toSubgroup) = orderOf (u₂.1⁻¹ * u₁.1) :=
          (orderOf_injective P3.toSubgroup.subtype Subtype.val_injective _).symm
        have hp3 : 𝒜 P3.toSubgroup = 9 := hP3_card P3
        rwa [ho, hp3] at hd
      have hd4 : orderOf (u₂.1⁻¹ * u₁.1) ∣ 4 := by
        have hd := orderOf_dvd_natCard (⟨u₂.1⁻¹ * u₁.1, memH2⟩ : H2)
        have ho : orderOf (⟨u₂.1⁻¹ * u₁.1, memH2⟩ : H2) = orderOf (u₂.1⁻¹ * u₁.1) :=
          (orderOf_injective H2.subtype Subtype.val_injective _).symm
        rw [ho, hH2_card4] at hd; exact hd
      have hord1 : orderOf (u₂.1⁻¹ * u₁.1) = 1 :=
        Nat.dvd_one.mp (show orderOf (u₂.1⁻¹ * u₁.1) ∣ Nat.gcd 9 4 from Nat.dvd_gcd hd9 hd4)
      have hu_eq1 : u₂.1⁻¹ * u₁.1 = 1 := orderOf_eq_one_iff.mp hord1
      have hu_eq : u₁ = u₂ := Subtype.ext (eq_of_inv_mul_eq_one hu_eq1).symm
      subst hu_eq
      rw [inv_mul_cancel] at hcommon
      have hh_eq : h₁ = h₂ := Subtype.ext (eq_of_mul_inv_eq_one hcommon.symm).symm
      exact Prod.ext rfl hh_eq
    let _ : Fintype N3 := 𝒡 N3
    have hmul_bij : 𝒤 mulMap := (𝒞 mulMap).mpr
      ⟨hmul_inj, by
        rw [𝒽, ← 𝒝, ← 𝒝,
          ← 𝒝, show 𝒜 P3.toSubgroup = 9 from hP3_card P3,
          hH2_card4, hN3_card36]⟩
    have hw_q1 : w • q1 = q1 := by
      have h := congrArg eLabel hw9
      change eLabel (eLabel.symm (w • eLabel 9)) = eLabel 9 at h
      rwa [eLabel.apply_symm_apply, heLabel_9] at h
    have hw_N3 : w ∈ N3 := (hsmul_q1_eq_iff w).mp hw_q1
    have hw_q0 : w • q₀ = q₀ := by
      have h := congrArg eLabel hw0
      change eLabel (eLabel.symm (w • eLabel 0)) = eLabel 0 at h
      have he0 : eLabel 0 = q₀ := by
        rw [heLabel_lt9 0 (by decide)]; simp
      rwa [eLabel.apply_symm_apply, he0] at h
    obtain ⟨⟨u, h⟩, huh⟩ := hmul_bij.2 ⟨w, hw_N3⟩
    have hw_eq : w = u.1 * h.1 := (congrArg Subtype.val huh).symm
    have hu_q0 : u.1 • q₀ = q₀ := by
      calc u.1 • q₀ = u.1 • (h.1 • q₀) := by rw [hH2_fix_q0 h.1 h.2]
        _ = w • q₀ := by rw [← mul_smul, ← hw_eq]
        _ = q₀ := hw_q0
    have hu1 : u.1 = 1 := hP3_free u.1 u.2 q₀ hq₀_ne hu_q0
    have hw_H2 : w ∈ H2 := by rw [hw_eq, hu1, one_mul]; exact h.2
    rcases hmem_H2_cases w hw_H2 with rfl | rfl | rfl | rfl
    · left; exact map_one φ
    · right; left; exact hφ_z
    · right; right; left; rw [map_pow, hφ_z]
    · right; right; right; rw [map_pow, hφ_z]
  -- Step 7: Extend `H2` (`|H2| = 4`) to `P2 : Sylow 2 S` (`|P2| = 8`), pick `s₀ ∈ P2 \ H2`, normalize to `s`
  obtain ⟨P2, hH2_le_P2⟩ := hH2_pg.exists_le_sylow
  have hP2_card8 : 𝒜 P2 = 8 :=
    sylow_card_of_eq_pow_mul 2 3 45 (by decide) (by decide) (by decide) hcard P2
  let H2_P2 : Subgroup P2.toSubgroup := H2.subgroupOf P2.toSubgroup
  have hH2P2_idx2 : H2_P2.index = 2 := by
    have hm := H2_P2.index_mul_card
    rw [card_subgroupOf_eq hH2_le_P2, hH2_card4, show 𝒜 P2.toSubgroup = 8 from hP2_card8] at hm
    omega
  have hH2P2_norm : H2_P2.Normal := Subgroup.normal_of_index_eq_two hH2P2_idx2
  have hP2_norm_H2 : ∀ g : S, g ∈ P2.toSubgroup → ∀ h : S, h ∈ H2 → g * h * g⁻¹ ∈ H2 := by
    intro g hg h hh
    exact hH2P2_norm.conj_mem ⟨h, hH2_le_P2 hh⟩ hh ⟨g, hg⟩
  have hP2_sq_H2 : ∀ g : S, g ∈ P2.toSubgroup → g ^ 2 ∈ H2 := by
    intro g hg
    let bar_g : P2.toSubgroup ⧸ H2_P2 := QuotientGroup.mk' H2_P2 ⟨g, hg⟩
    have hq2 : 𝒜 (P2.toSubgroup ⧸ H2_P2) = 2 := by
      rw [← Subgroup.index_eq_card, hH2P2_idx2]
    have hbar2 : bar_g ^ 2 = 1 := by
      have hp := pow_card_eq_one' (x := bar_g)
      rwa [hq2] at hp
    have hmem : (⟨g, hg⟩ : P2.toSubgroup) ^ 2 ∈ H2_P2 :=
      (QuotientGroup.ker_mk' H2_P2) ▸ (MonoidHom.mem_ker.mpr (by rwa [← map_pow] at hbar2))
    exact hmem
  have hP2_not_le_N3 : ¬ P2.toSubgroup ≤ N3 := fun hle => by
    have hd := card_dvd_of_le hle
    have hp8 : 𝒜 P2.toSubgroup = 8 := hP2_card8
    rw [hp8, hN3_card36] at hd
    exact absurd hd (by decide)
  obtain ⟨s₀, hs0_P2, hs0_not_N3⟩ : ∃ s₀ : S, s₀ ∈ P2.toSubgroup ∧ s₀ ∉ N3 := by
    by_contra! hall; exact hP2_not_le_N3 hall
  -- Any `g ∈ P2` conjugating `z` sends `z` to an element of `H2` of order `4`, hence `z` or `z ^ 3`
  have hP2_conj_z : ∀ g : S, g ∈ P2.toSubgroup → g * z * g⁻¹ = z ∨ g * z * g⁻¹ = z ^ 3 := by
    intro g hg
    have hmem := hP2_norm_H2 g hg z hz_H2
    have hord_conj : orderOf (g * z * g⁻¹) = 4 := by
      have ho : orderOf ((MulAut.conj g) z) = orderOf z := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z
      exact ho.trans hord_z
    rcases hmem_H2_cases (g * z * g⁻¹) hmem with h1 | hz1 | hz2 | hz3
    · rw [h1, orderOf_one] at hord_conj; omega
    · left; exact hz1
    · rw [hz2, hord_z2] at hord_conj; omega
    · right; exact hz3
  -- Show `(φ s₀) 9 = 0` and `(φ s₀) 0 = 9`
  have hs0_9_ne9 : φ s₀ 9 ≠ 9 := by
    intro h9
    have hc := congrArg eLabel h9
    change eLabel (eLabel.symm (s₀ • eLabel 9)) = eLabel 9 at hc
    rw [eLabel.apply_symm_apply, heLabel_9] at hc
    exact hs0_not_N3 ((hsmul_q1_eq_iff s₀).mp hc)
  have hs0_z_conj_φ : φ s₀ * z_p * (φ s₀)⁻¹ = z_p ∨ φ s₀ * z_p * (φ s₀)⁻¹ = z_p ^ 3 := by
    rcases hP2_conj_z s₀ hs0_P2 with hc1 | hc3
    · left; calc φ s₀ * z_p * (φ s₀)⁻¹ = φ (s₀ * z * s₀⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p := by rw [hc1, hφ_z]
    · right; calc φ s₀ * z_p * (φ s₀)⁻¹ = φ (s₀ * z * s₀⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p ^ 3 := by rw [hc3, map_pow, hφ_z]
  have hfix_zp_iff : ∀ j : Fin 10, (z_p j = j ∨ (z_p ^ 3) j = j) → j = 0 ∨ j = 9 := by decide
  have hs0_9 : φ s₀ 9 = 0 := by
    have hfix : z_p (φ s₀ 9) = φ s₀ 9 ∨ (z_p ^ 3) (φ s₀ 9) = φ s₀ 9 := by
      rcases hs0_z_conj_φ with hc1 | hc3
      · left
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 9)) hc1.symm
        simpa [show z_p 9 = 9 from rfl] using h
      · right
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 9)) hc3.symm
        simpa [show z_p 9 = 9 from rfl] using h
    exact (hfix_zp_iff (φ s₀ 9) hfix).resolve_right hs0_9_ne9
  have hs0_0 : φ s₀ 0 = 9 := by
    have hfix : z_p (φ s₀ 0) = φ s₀ 0 ∨ (z_p ^ 3) (φ s₀ 0) = φ s₀ 0 := by
      rcases hs0_z_conj_φ with hc1 | hc3
      · left
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 0)) hc1.symm
        simpa [show z_p 0 = 0 from rfl] using h
      · right
        have h := congrArg (fun g : Equiv.Perm (Fin 10) => g (φ s₀ 0)) hc3.symm
        simpa [show z_p 0 = 0 from rfl] using h
    have hne0 : φ s₀ 0 ≠ 0 := fun h0 => by
      have := (φ s₀).injective (h0.trans hs0_9.symm)
      exact absurd this (by decide)
    exact (hfix_zp_iff (φ s₀ 0) hfix).resolve_left hne0
  -- Normalize `s₀` to `s := z ^ k.val * s₀` so `(φ s) 1 = 1 ∨ (φ s) 1 = 4`
  have hs0_1_ne0 : φ s₀ 1 ≠ 0 := fun h => absurd ((φ s₀).injective (h.trans hs0_9.symm)) (by decide)
  have hs0_1_ne9 : φ s₀ 1 ≠ 9 := fun h => absurd ((φ s₀).injective (h.trans hs0_0.symm)) (by decide)
  obtain ⟨k, hk_norm⟩ := z_orbit_norm (φ s₀ 1) hs0_1_ne0 hs0_1_ne9
  let s : S := z ^ k.val * s₀
  have hs_P2 : s ∈ P2.toSubgroup :=
    P2.toSubgroup.mul_mem (P2.toSubgroup.pow_mem (hH2_le_P2 hz_H2) k.val) hs0_P2
  have hφ_s_eq : φ s = z_p ^ k.val * φ s₀ := by simp [s, map_mul, map_pow, hφ_z]
  have hs_9 : φ s 9 = 0 := by
    rw [hφ_s_eq]
    change (z_p ^ k.val) (φ s₀ 9) = 0
    rw [hs0_9]
    fin_cases k <;> rfl
  have hs_0 : φ s 0 = 9 := by
    rw [hφ_s_eq]
    change (z_p ^ k.val) (φ s₀ 0) = 9
    rw [hs0_0]
    fin_cases k <;> rfl
  have hs_1 : φ s 1 = 1 ∨ φ s 1 = 4 := by
    rw [hφ_s_eq]; exact hk_norm
  have hs_sq : φ s * φ s = 1 ∨ φ s * φ s = z_p ∨ φ s * φ s = z_p ^ 2 ∨ φ s * φ s = z_p ^ 3 := by
    have hmem := hP2_sq_H2 s hs_P2
    have hmul : φ s * φ s = φ (s ^ 2) := (map_mul φ s s).symm.trans (congrArg φ (sq s).symm)
    rw [hmul]
    rcases hmem_H2_cases (s ^ 2) hmem with h1 | hz1 | hz2 | hz3
    · left; rw [h1, map_one]
    · right; left; rw [hz1, hφ_z]
    · right; right; left; rw [hz2, map_pow, hφ_z]
    · right; right; right; rw [hz3, map_pow, hφ_z]
  have hs_conj : φ s * z_p * (φ s)⁻¹ = z_p ∨ φ s * z_p * (φ s)⁻¹ = z_p ^ 3 := by
    rcases hP2_conj_z s hs_P2 with hc1 | hc3
    · left; calc φ s * z_p * (φ s)⁻¹ = φ (s * z * s⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p := by rw [hc1, hφ_z]
    · right; calc φ s * z_p * (φ s)⁻¹ = φ (s * z * s⁻¹) := by simp [map_mul, hφ_z]
        _ = z_p ^ 3 := by rw [hc3, map_pow, hφ_z]
  -- Classify `φ s`: eliminate `bad1_p, bad2_p, bad3_p` via `hstab_9_0`, leaving `φ s = p0_p`!
  have hφ_s_p0 : φ s = p0_p := by
    rcases classify_normalized_s (φ s) hs_9 hs_0 hs_1 hs_sq hs_conj (hsign_φ s) with hp0 | hb1 | hb2 | hb3
    · exact hp0
    · exfalso
      let w : S := x₁ * s * x₁ * s * x₁ * s
      have hφw : φ w = x1_p * bad1_p * x1_p * bad1_p * x1_p * bad1_p := by
        simp [w, map_mul, hφ_x1, hb1]
      obtain ⟨hw9, hw0, hnot⟩ := bad1_word_props
      have hst := hstab_9_0 w (by rw [hφw]; exact hw9) (by rw [hφw]; exact hw0)
      rw [hφw] at hst
      exact hnot hst
    · exfalso
      let w : S := x₁ * x₁ * s * x₁ * x₂ * s * x₂ * x₂ * s
      have hφw : φ w = x1_p * x1_p * bad2_p * x1_p * x2_p * bad2_p * x2_p * x2_p * bad2_p := by
        simp [w, map_mul, hφ_x1, hφ_x2, hb2]
      obtain ⟨hw9, hw0, hnot⟩ := bad2_word_props
      have hst := hstab_9_0 w (by rw [hφw]; exact hw9) (by rw [hφw]; exact hw0)
      rw [hφw] at hst
      exact hnot hst
    · exfalso
      let w : S := x₁ * s * x₁ * x₂ * s * x₂ * x₂ * s
      have hφw : φ w = x1_p * bad3_p * x1_p * x2_p * bad3_p * x2_p * x2_p * bad3_p := by
        simp [w, map_mul, hφ_x1, hφ_x2, hb3]
      obtain ⟨hw9, hw0, hnot⟩ := bad3_word_props
      have hst := hstab_9_0 w (by rw [hφw]; exact hw9) (by rw [hφw]; exact hw0)
      rw [hφw] at hst
      exact hnot hst
  -- Finally, `{x₁, x₂, z, s}` generates `S`, so `φ.range = PSL2_9_Model` and `S ≃* PSL2_9_Model`!
  have hgen_S : Subgroup.closure ({x₁, x₂, z, s} : Set S) = ⊤ := by
    let K := Subgroup.closure ({x₁, x₂, z, s} : Set S)
    by_contra hK_ne_top
    have hx1K : x₁ ∈ K := Subgroup.subset_closure (by simp)
    have hx2K : x₂ ∈ K := Subgroup.subset_closure (by simp)
    have hzK : z ∈ K := Subgroup.subset_closure (by simp)
    have hsK : s ∈ K := Subgroup.subset_closure (by simp)
    have hP3_le_K : P3.toSubgroup ≤ K := by
      intro u hu
      obtain ⟨i, hi⟩ := hgrid_bij.2 ⟨u, hu⟩
      have hu_eq : u = x₁ ^ (i.val / 3) * x₂ ^ (i.val % 3) := (congrArg Subtype.val hi).symm
      rw [hu_eq]
      exact K.mul_mem (K.pow_mem hx1K _) (K.pow_mem hx2K _)
    have hH2_le_K : H2 ≤ K := by
      rw [← hzpow_z, Subgroup.zpowers_le]; exact hzK
    have h9_K : 9 ∣ 𝒜 K := (hP3_card P3) ▸ card_dvd_of_le hP3_le_K
    have h4_K : 4 ∣ 𝒜 K := hH2_card4 ▸ card_dvd_of_le hH2_le_K
    have h36_K : 36 ∣ 𝒜 K := 𝒦 (by decide) h9_K h4_K
    -- Wait: `s ∈ K` and `s ∉ N3` (`φ s 9 = 0 ≠ 9`), while `P3, H2 ≤ N3` generate a subgroup of `N3` of card 36 (`= N3`)!
    have hN3_le_K : N3 ≤ K := by
      let N3_sub : Subgroup S := P3.toSubgroup ⊔ H2
      have hsub_le_N3 : N3_sub ≤ N3 := sup_le P3.le_normalizer hH2_le_N3
      have h9_sub : 9 ∣ 𝒜 N3_sub := (hP3_card P3) ▸ card_dvd_of_le le_sup_left
      have h4_sub : 4 ∣ 𝒜 N3_sub := hH2_card4 ▸ card_dvd_of_le le_sup_right
      have h36_sub : 36 ∣ 𝒜 N3_sub := 𝒦 (by decide) h9_sub h4_sub
      have hdvd_36 : 𝒜 N3_sub ∣ 36 := hN3_card36 ▸ card_dvd_of_le hsub_le_N3
      have hN3_eq : N3_sub = N3 :=
        subgroup_eq_of_le_of_card_eq hsub_le_N3 ((𝒭 hdvd_36 h36_sub).trans hN3_card36.symm)
      rw [← hN3_eq]
      exact sup_le hP3_le_K hH2_le_K
    have hs_not_N3 : s ∉ N3 := by
      intro hsN3
      have h9 : φ s 9 = 9 := hφ_apply_eq s 9 9 (by rw [heLabel_9]; exact (hsmul_q1_eq_iff s).mpr hsN3)
      rw [hs_9] at h9; exact absurd h9 (by decide)
    have hK_gt36 : 36 < 𝒜 K := by
      by_contra hle36
      have hc36 : 𝒜 K = 36 := le_antisymm (by omega) (𝒣 𝒯 h36_K)
      have hN3_eq_K : N3 = K := subgroup_eq_of_le_of_card_eq hN3_le_K (hN3_card36.trans hc36.symm)
      exact hs_not_N3 (hN3_eq_K.symm ▸ hsK)
    have hK_le60 := hproper_le_60 K hK_ne_top
    change 36 ∣ 𝒜 K at h36_K
    obtain ⟨m, hm⟩ := h36_K
    omega
  have hrange_eq : φ.range = PSL2_9_Model := by
    rw [MonoidHom.range_eq_map, ← hgen_S, MonoidHom.map_closure]
    unfold PSL2_9_Model
    congr 1; ext g
    simp [Set.mem_image, hφ_x1, hφ_x2, hφ_z, hφ_s_p0, eq_comm]
  have hS_equiv : S ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  exact ⟨hS_equiv.trans (MulEquiv.subgroupCongr hrange_eq)⟩

theorem simple_order_360_unique
    (S₁ : Type*) [Group S₁] [Finite S₁] [IsSimpleGroup S₁]
    (S₂ : Type*) [Group S₂] [Finite S₂] [IsSimpleGroup S₂]
    (hnc₁ : ¬ IsMulCommutative S₁) (hnc₂ : ¬ IsMulCommutative S₂)
    (h₁ : 𝒜 S₁ = 360) (h₂ : 𝒜 S₂ = 360) :
    Nonempty (S₁ ≃* S₂) := by
  obtain ⟨e₁⟩ := order_360_embed_model S₁ hnc₁ h₁
  obtain ⟨e₂⟩ := order_360_embed_model S₂ hnc₂ h₂
  exact ⟨e₁.trans e₂.symm⟩

end OMA.Order360Cole
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H1.lean (via LTS Wiki)
open Finite renaming card_le_one_iff_subsingleton → 𝒿,one_lt_card → 𝓛,of_injective → 𝓜
open Fintype renaming ofFinite → 𝒞,card → 𝒠,bijective_iff_injective_and_card → 𝒢,card_congr → 𝒤,card_sum → 𝒪,card_fin → 𝒬,card_perm → 𝒸,card_unique → 𝒼,equivFinOfCardEq → 𝓄,one_lt_card_iff_nontrivial → 𝓖,card_sigma → 𝓗,card_prod → 𝓘,card_le_of_injective → 𝓙
open Function renaming Injective → 𝒡,Bijective → 𝒽,Surjective → 𝓇
open List renaming finRange → 𝓅,prod_cons → 𝓏,map_cons → 𝓑,range → 𝓢,nodup_finRange → 𝓣,nodup_cons → 𝓥,mem_range → 𝓦,mem_finRange → 𝓧,length_finRange → 𝓨,length_cons → 𝓩,all_eq_true → 𝓪
open Nat renaming card → 𝒜,card_eq_fintype_card → 𝒝,le_of_dvd → 𝒣,eq_of_mul_eq_mul_left → 𝒥,eq_of_mul_eq_mul_right → 𝒦,eq_zero_of_dvd_of_lt → 𝒧,card_pos → 𝒨,add_sub_cancel → 𝒩,ble_eq → 𝒭,card_zpowers → 𝒯,pow_pos → 𝒰,card_congr → 𝒱,add_sub_of_le → 𝒲,mod_eq_zero_of_dvd → 𝒳,Prime → 𝒴,pow_lt_pow_right → 𝒵,not_even_iff_odd → 𝒶,mul_div_cancel' → 𝒷,lt_succ_of_le → 𝒹,mod_eq_of_lt → 𝒺,pos_of_mul_pos_left → 𝒻,pow_le_pow_right → 𝒾,factorization_eq_zero_of_not_dvd → 𝓀,dvd_prime_pow → 𝓁,Coprime → 𝓂,card_unique → 𝓃,prime_two → 𝓆,modEq_zero_iff_dvd → 𝓈,pos_of_dvd_of_pos → 𝓉,factorization_mul → 𝓊,mul_pos → 𝓋,sub_add_cancel → 𝓌,not_prime_zero → 𝓍,pow_dvd_pow → 𝓎,mul_le_mul → 𝓐,sub_self → 𝓒,odd_iff → 𝓓


namespace OMA.EvenSimple364To500

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) := 𝓜 (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : 𝒜 H = 𝒜 K) : H = K := by
  let _ : Fintype K := 𝒞 K
  let inc : H → K := fun x => ⟨x.1, hle x.2⟩
  have hinc_inj : 𝒡 inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  let _ : Fintype H := 𝒞 H
  have hbij : 𝒽 inc := (𝒢 inc).mpr
    ⟨hinc_inj, by rw [← 𝒝, ← 𝒝, hcard]⟩
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have hxy : y.1 = x := congrArg Subtype.val hy
  exact hxy ▸ y.2

lemma card_subgroupOf_eq {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    𝒜 (A.subgroupOf B) = 𝒜 A := 𝒱
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_dvd_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    𝒜 A ∣ 𝒜 B := by
  rw [← card_subgroupOf_eq h]
  exact (A.subgroupOf B).card_subgroup_dvd_card

lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ} {P A B : Subgroup G}
    (hP : IsPGroup p P) (hAP : A ≤ P) (_hAB : A ≤ B) :
    IsPGroup p (A.subgroupOf B) := by
  intro x
  obtain ⟨k, hk⟩ := hP ⟨x.1.1, hAP x.2⟩
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (Subtype.val : P → G) hk

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : 𝒜 S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subgroup.mem_center_iff.mp (by rw [htop]; trivial) a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    𝒡 (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := by rw [htop]; trivial
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * 𝒜 S ∣ H.index.factorial := by
  classical
  let _ : Fintype S := 𝒞 S
  let _ : Fintype (S ⧸ H) := 𝒞 (S ⧸ H)
  let m := H.index
  have hcard_Q : 𝒠 (S ⧸ H) = m := by
    rw [← 𝒝, ← Subgroup.index_eq_card]
  let eQ : S ⧸ H ≃ Fin m := 𝓄 hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : 𝒡 φ₀ := toPermHom_quotient_injective H hH
  let φ : S →* Equiv.Perm (Fin m) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : 𝒡 φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : 𝒡 ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  let φ_alt : S →* alternatingGroup (Fin m) :=
    { toFun := fun x => ⟨φ x, hmem_alt x⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b) }
  have hφ_alt_inj : 𝒡 φ_alt := fun a b h => hφ_inj (congrArg Subtype.val h)
  have hS_eq : 𝒜 S = 𝒜 φ_alt.range := 𝒱 (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : 𝒜 S ∣ 𝒜 (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : 𝒜 (Equiv.Perm (Fin m)) ≤ 1 := by
      rw [𝒝, 𝒸, 𝒬]
      interval_cases m <;> decide
    have hS_le1 : 𝒜 S ≤ 1 :=
      (Nat.card_le_card_of_injective φ hφ_inj).trans hperm_le1
    have hgt1 : 1 < 𝒜 S := 𝓛
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * 𝒜 (alternatingGroup (Fin m)) = m.factorial := by
    rw [𝒝, two_mul_card_alternatingGroup, 𝒸, 𝒬]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 𝒜 S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ 𝒜 (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := 𝒿.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (𝒜 S).factorization p :=
    hp.factorization_pos_of_dvd 𝒨.ne' hdvd
  have hcardP : 𝒜 P = p ^ (𝒜 S).factorization p := P.card_eq_multiplicity
  have hP_gt1 : 1 < 𝒜 P := by
    rw [hcardP]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (𝒜 S).factorization p := 𝒵 hp.one_lt hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    change 𝒜 P.toSubgroup > 1 at hP_gt1
    rw [hbot, Subgroup.card_bot] at hP_gt1; omega
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_pow : 𝒜 S = p ^ (𝒜 S).factorization p := by
    change 𝒜 P.toSubgroup = _ at hcardP
    rw [htop, Subgroup.card_top] at hcardP; exact hcardP
  exact not_card_prime_pow hnc p _ hp hS_pow

lemma sylow_card_of_eq_pow_mul {G : Type*} [Group G] [Finite G]
    (p k m : ℕ) (hp : p.Prime) (hm_pos : 0 < m) (hndvd : ¬ p ∣ m)
    (hcard : 𝒜 G = p ^ k * m) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p G, 𝒜 P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro P
  rw [P.card_eq_multiplicity, hcard, 𝓊 (pow_pos hp.pos k).ne' hm_pos.ne',
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same, 𝓀 hndvd, add_zero]

lemma false_of_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < 𝒜 P)
    (hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = 𝒜 P := hcomp.symm.index_eq_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
  have hS_pow : 𝒜 S = p ^ (𝒜 S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact not_card_prime_pow hnc p _ hp hS_pow

/-- Standard Sylow + `2*|S| ∣ n_p!` filter: if no `d > 1` dividing `m` with `d % p = 1`
satisfies `2 * (p ^ k * m) ∣ d!`, then `|S| ≠ p ^ k * m`. -/
lemma not_card_eq_pow_mul_no_valid_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hno : ∀ d : Fin (m + 1), 1 < d.val → d.val ∣ m → d.val % p = 1 →
      ¬ (2 * (p ^ k * m) ∣ d.val.factorial))
    (hcard : 𝒜 S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ 𝒜 S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ 𝒜 (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : 𝒜 P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * 𝒜 P = 𝒜 S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact 𝒦 (𝒰 hp.pos) hmul
  have hdvd : 𝒜 (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : 𝒜 (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (𝒺 hp.one_lt)
  have hle : 𝒜 (Sylow p S) ≤ m := 𝒣 hm0 hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = 𝒜 (Sylow p S) := (Sylow.card_eq_index_normalizer P).symm
  have hN_ne_top : N ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hdvd_fact
  exact hno ⟨𝒜 (Sylow p S), 𝒹 hle⟩ (by dsimp; omega) hdvd hmod hdvd_fact

/-- Core Burnside-fixed-point structure for `k ∈ {1, 2}`: for `P : Sylow p S`, `N = N_S(P)`,
and `C_N = (C_S(P)).subgroupOf N`, the quotient index `r_idx = [N : C_N]` satisfies `1 < r_idx`,
`r_idx ∣ m / n_p`, `Nat.card N = r_idx * Nat.card C_N`, and every prime `q ∣ r_idx` divides `p^k - 1`. -/
lemma sylow_index_centralizer_primes_dvd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcard : 𝒜 S = p ^ k * m) (P : Sylow p S) :
    let d := 𝒜 (Sylow p S)
    let N := Subgroup.normalizer (P : Set S)
    let C_N := (Subgroup.centralizer (P : Set S)).subgroupOf N
    ∃ r_idx : ℕ, 1 < r_idx ∧ r_idx ∣ (m / d) ∧
      𝒜 N = p ^ k * (m / d) ∧
      𝒜 N = r_idx * 𝒜 C_N ∧
      (∀ q : ℕ, q.Prime → q ∣ r_idx → q ∣ p ^ k - 1) := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ 𝒜 S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by rcases hk12 with rfl | rfl <;> decide)) m
  have hge2 : 2 ≤ 𝒜 (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  have hP_card : 𝒜 P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hP_gt1 : 1 < 𝒜 P := by
    rw [hP_card]
    rcases hk12 with rfl | rfl
    · rw [pow_one]; exact hp.one_lt
    · calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ 2 := 𝒾 hp.pos (by decide)
  have hP_comm : ∀ a b : P.toSubgroup, a * b = b * a := by
    rcases hk12 with rfl | rfl
    · rw [pow_one] at hP_card
      have hc := isCyclic_of_prime_card hP_card
      obtain ⟨g, hg⟩ := hc.exists_generator
      intro a b
      obtain ⟨na, rfl⟩ := hg a
      obtain ⟨nb, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]
    · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card).is_comm.comm
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * 𝒜 P = 𝒜 S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact 𝒦 (𝒰 hp.pos) hmul
  let d := 𝒜 (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hN_card : 𝒜 N = p ^ k * (m / d) := by
    have hm_eq : d * (m / d) = m := 𝒷 hdvd
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, ← hm_eq] at hmul
    have h1 : d * 𝒜 N = d * (p ^ k * (m / d)) := by linarith
    exact 𝒥 (by omega) h1
  let C_N : Subgroup N := (Subgroup.centralizer (P : Set S)).subgroupOf N
  have hP_le_CN : P.toSubgroup.subgroupOf N ≤ C_N := fun x hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (hP_comm ⟨y, hy⟩ ⟨x.1, hx⟩)
  let P_non1 := {u : P.toSubgroup // u.1 ≠ 1}
  let _ : Fintype P.toSubgroup := 𝒞 P.toSubgroup
  have hcard_Pnon1 : 𝒜 P_non1 = p ^ k - 1 := by
    rw [𝒝]
    have hsum := 𝒤 (Equiv.sumCompl (fun u : P.toSubgroup => u.1 = 1))
    rw [𝒪, ← 𝒝, ← 𝒝,
      ← 𝒝, show 𝒜 P.toSubgroup = p ^ k from hP_card] at hsum
    have hone : 𝒜 {u : P.toSubgroup // u.1 = 1} = 1 :=
      @𝓃 _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨_, _⟩, hx⟩ ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Subtype.ext (hx.trans hy.symm))⟩
    rw [hone, 𝒝] at hsum
    change 1 + 𝒠 P_non1 = p ^ k at hsum
    omega
  let conjPerm : N →* Equiv.Perm P_non1 :=
    { toFun := fun g =>
        { toFun := fun u =>
            ⟨⟨g.1 * u.1.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 u.1.1).mp u.1.2⟩,
              fun h1 => u.2 (by
                have := congrArg (fun z : S => g.1⁻¹ * z * g.1) h1
                dsimp at this; group at this; exact this)⟩
          invFun := fun u =>
            ⟨⟨g.1⁻¹ * u.1.1 * g.1, by
                have hm := (Subgroup.mem_normalizer_iff.mp (N.inv_mem g.2) u.1.1).mp u.1.2
                simpa using hm⟩,
              fun h1 => u.2 (by
                have := congrArg (fun z : S => g.1 * z * g.1⁻¹) h1
                dsimp at this; group at this; exact this)⟩
          left_inv := fun u => by apply Subtype.ext; apply Subtype.ext; dsimp; group
          right_inv := fun u => by apply Subtype.ext; apply Subtype.ext; dsimp; group }
      map_one' := by ext; dsimp; group
      map_mul' := fun a b => by ext; dsimp; group }
  have hker_eq : conjPerm.ker = C_N := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro hg
      refine Subgroup.mem_centralizer_iff.mpr fun u hu => ?_
      by_cases hu1 : u = 1
      · subst hu1; group
      · have hfix := congrArg (fun π : Equiv.Perm P_non1 => (π ⟨⟨u, hu⟩, hu1⟩).1.1) hg
        dsimp [conjPerm] at hfix
        calc u * g.1 = g.1 * u * g.1⁻¹ * g.1 := by rw [hfix]
          _ = g.1 * u := by group
    · intro hg
      ext u
      dsimp [conjPerm]
      have hc : u.1.1 * g.1 = g.1 * u.1.1 := Subgroup.mem_centralizer_iff.mp hg u.1.1 u.1.2
      calc g.1 * u.1.1 * g.1⁻¹ = u.1.1 * g.1 * g.1⁻¹ := by rw [hc]
        _ = u.1.1 := by group
  let R := conjPerm.range
  have hquot : 𝒜 (N ⧸ conjPerm.ker) = 𝒜 R := 𝒱 (QuotientGroup.quotientKerEquivRange conjPerm).toEquiv
  have hmul_N := Subgroup.card_eq_card_quotient_mul_card_subgroup conjPerm.ker
  rw [hquot, hker_eq] at hmul_N
  have hR_dvd_md : 𝒜 R ∣ m / d := by
    have hmul_N' := hmul_N
    rw [hN_card] at hmul_N'
    have hpk_dvd_CN : p ^ k ∣ 𝒜 C_N := by
      have hPN_card : 𝒜 (P.toSubgroup.subgroupOf N) = p ^ k :=
        (card_subgroupOf_eq P.le_normalizer).trans hP_card
      exact hPN_card ▸ card_dvd_of_le hP_le_CN
    obtain ⟨c_cn, hcn⟩ := hpk_dvd_CN
    refine ⟨c_cn, ?_⟩
    have h1 : p ^ k * (m / d) = p ^ k * (𝒜 R * c_cn) := by
      rw [hmul_N', hcn]; ring
    exact 𝒥 (𝒰 hp.pos) h1
  have hR_gt1 : 1 < 𝒜 R := by
    by_contra hle1
    have hc1 : 𝒜 R = 1 := le_antisymm (by omega) 𝒨
    have hR_bot : R = ⊥ := Subgroup.card_eq_one.mp hc1
    have hNP : N ≤ Subgroup.centralizer (P : Set S) := by
      intro g hg
      have hmem : conjPerm ⟨g, hg⟩ ∈ R := ⟨⟨g, hg⟩, rfl⟩
      rw [hR_bot, Subgroup.mem_bot] at hmem
      have hker : (⟨g, hg⟩ : N) ∈ C_N := hker_eq ▸ MonoidHom.mem_ker.mpr hmem
      exact hker
    exact false_of_normalizer_le_centralizer hnc hp P hP_gt1 hNP
  refine ⟨𝒜 R, hR_gt1, hR_dvd_md, hN_card, hmul_N, fun q hq_prime hq_dvd_R => ?_⟩
  have hq_dvd_md : q ∣ m / d := dvd_trans hq_dvd_R hR_dvd_md
  have hq_ne_p : q ≠ p := by
    intro hqp
    rw [hqp] at hq_dvd_md
    exact hpm (dvd_trans hq_dvd_md (Nat.div_dvd_of_dvd hdvd))
  let _ : Fintype R := 𝒞 R
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_dvd_Rfin : q ∣ 𝒠 R := by rwa [← 𝒝]
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card q hq_dvd_Rfin
  obtain ⟨g, hg_σ⟩ := σ.2
  let Tq : Subgroup (Equiv.Perm P_non1) := Subgroup.zpowers σ.1
  have hord_σ1 : orderOf σ.1 = q :=
    (orderOf_injective R.subtype Subtype.val_injective σ).trans hσ_ord
  have hTq_pg : IsPGroup q Tq :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, 𝒯, hord_σ1])
  have hmod_fix : 𝒜 P_non1 ≡ 𝒜 (MulAction.fixedPoints Tq P_non1) [MOD q] :=
    hTq_pg.card_modEq_card_fixedPoints P_non1
  let Fix_P : Subgroup P.toSubgroup :=
    { carrier := {u : P.toSubgroup | g.1 * u.1 * g.1⁻¹ = u.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change g.1 * (a.1 * b.1) * g.1⁻¹ = a.1 * b.1
        calc g.1 * (a.1 * b.1) * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹) * (g.1 * b.1 * g.1⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha, hb]
      inv_mem' := fun {a} ha => by
        change g.1 * a.1⁻¹ * g.1⁻¹ = a.1⁻¹
        calc g.1 * a.1⁻¹ * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹)⁻¹ := by group
          _ = a.1⁻¹ := by rw [ha] }
  have hfix_set_eq : MulAction.fixedPoints Tq P_non1 = {u : P_non1 | u.1 ∈ Fix_P} := by
    ext u; constructor
    · intro hu
      have h1 := hu ⟨σ.1, Subgroup.mem_zpowers σ.1⟩
      change σ.1 u = u at h1
      rw [← hg_σ] at h1
      exact congrArg (fun v : P_non1 => v.1.1) h1
    · intro hu ⟨π, hπ⟩
      change π u = u
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hπ
      clear hπ
      have h1 : σ.1 u = u := by
        rw [← hg_σ]; apply Subtype.ext; apply Subtype.ext; exact hu
      induction n with
      | zero => simp
      | succ n' ih =>
        change (σ.1 ^ ((n' : ℤ) + 1)) u = u
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih]
      | pred n' ih =>
        have hinv : σ.1⁻¹ u = u := by
          have := congrArg (fun x => (σ.1⁻¹ : Equiv.Perm P_non1) x) h1
          simpa using this.symm
        change (σ.1 ^ (-(n' : ℤ) - 1)) u = u
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
  have hcard_Fix_non1 : 𝒜 {u : P_non1 // u.1 ∈ Fix_P} = 𝒜 Fix_P - 1 := by
    let e : {u : P_non1 // u.1 ∈ Fix_P} ≃ {v : Fix_P // v.1.1 ≠ 1} :=
      { toFun := fun ⟨⟨u, hu1⟩, huf⟩ => ⟨⟨u, huf⟩, hu1⟩
        invFun := fun ⟨⟨u, huf⟩, hu1⟩ => ⟨⟨u, hu1⟩, huf⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [𝒱 e]
    let _ : Fintype Fix_P := 𝒞 Fix_P
    rw [𝒝]
    have hsum := 𝒤 (Equiv.sumCompl (fun v : Fix_P => v.1.1 = 1))
    rw [𝒪, ← 𝒝, ← 𝒝,
      ← 𝒝] at hsum
    have hone : 𝒜 {v : Fix_P // v.1.1 = 1} = 1 :=
      @𝓃 _ ⟨⟨1, rfl⟩⟩ ⟨fun ⟨⟨⟨_, _⟩, _⟩, hx⟩ ⟨⟨⟨_, _⟩, _⟩, hy⟩ =>
        Subtype.ext (Subtype.ext (Subtype.ext (hx.trans hy.symm)))⟩
    rw [hone, 𝒝] at hsum
    change 1 + 𝒠 {v : Fix_P // v.1.1 ≠ 1} = 𝒜 Fix_P at hsum
    omega
  rw [hcard_Pnon1, hfix_set_eq] at hmod_fix
  change p ^ k - 1 ≡ 𝒜 {u : P_non1 // u.1 ∈ Fix_P} [MOD q] at hmod_fix
  rw [hcard_Fix_non1] at hmod_fix
  have hFix_dvd : 𝒜 Fix_P ∣ p ^ k := by
    have hd := Fix_P.card_subgroup_dvd_card
    rwa [show 𝒜 P.toSubgroup = p ^ k from hP_card] at hd
  have hFix_ne_pk : 𝒜 Fix_P ≠ p ^ k := by
    intro hpk
    have hFix_top : Fix_P = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, show 𝒜 P.toSubgroup = p ^ k from hP_card]; exact hpk)
    have hσ1 : σ.1 = 1 := by
      rw [← hg_σ]; ext u
      have hu : u.1 ∈ Fix_P := by rw [hFix_top]; trivial
      exact hu
    rw [hσ1, orderOf_one] at hord_σ1
    exact absurd hord_σ1 hq_prime.ne_one.symm
  obtain ⟨j, hj_le, hFix_pj⟩ := (𝓁 hp).mp hFix_dvd
  have hj_lt : j < k := lt_of_le_of_ne hj_le (fun hjk => hFix_ne_pk (hjk ▸ hFix_pj))
  rcases hk12 with rfl | rfl
  · have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hFix_pj
    rw [hFix_pj, 𝓒] at hmod_fix
    exact 𝓈.mp hmod_fix
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [pow_zero] at hFix_pj
      rw [hFix_pj, 𝓒] at hmod_fix
      exact 𝓈.mp hmod_fix
    · rw [pow_one] at hFix_pj
      rw [hFix_pj] at hmod_fix
      have hle_sub : p - 1 ≤ p ^ 2 - 1 :=
        Nat.sub_le_sub_right (Nat.le_self_pow (by decide) p) 1
      have hdvd_diff : q ∣ (p ^ 2 - 1) - (p - 1) :=
        (Nat.modEq_iff_dvd' hle_sub).mp hmod_fix.symm
      have hdiff_eq : (p ^ 2 - 1) - (p - 1) = p * (p - 1) := by
        rcases p with _ | p'
        · exact absurd hp 𝓍
        · have hsq : (p' + 1) ^ 2 = p' * p' + 2 * p' + 1 := by ring
          rw [hsq, 𝒩, 𝒩]
          have hsub : p' * p' + 2 * p' - p' = p' * p' + p' := by omega
          rw [hsub]; ring
      rw [hdiff_eq] at hdvd_diff
      rcases hq_prime.dvd_mul.mp hdvd_diff with hqp | hqp1
      · exact absurd ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq_prime.ne_one) hq_ne_p
      · have hmul_sq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          rcases p with _ | p'
          · exact absurd hp 𝓍
          · have hsq : (p' + 1) ^ 2 = p' * (p' + 2) + 1 := by ring
            rw [hsq, 𝒩, 𝒩]
        rw [hmul_sq]
        exact dvd_mul_of_dvd_left hqp1 (p + 1)

lemma sylow_not_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcard : 𝒜 S = p ^ k * m) :
    Nat.gcd (p ^ k - 1) (m / 𝒜 (Sylow p S)) ≠ 1 := by
  let _ : Finite (Sylow p S) := finite_sylow S p
  let P : Sylow p S := Classical.arbitrary _
  obtain ⟨r_idx, hr_gt1, hr_dvd_md, _, _, hr_primes⟩ :=
    sylow_index_centralizer_primes_dvd hnc p k m hp hk12 hm0 hpm hcard P
  intro hgcd1
  let q := r_idx.minFac
  have hq : q.Prime := Nat.minFac_prime hr_gt1.ne'
  have hqr : q ∣ r_idx := Nat.minFac_dvd r_idx
  have hq_gcd : q ∣ Nat.gcd (p ^ k - 1) (m / 𝒜 (Sylow p S)) :=
    Nat.dvd_gcd (hr_primes q hq hqr) (dvd_trans hqr hr_dvd_md)
  rw [hgcd1] at hq_gcd
  exact hq.not_dvd_one hq_gcd

lemma not_card_eq_prime_or_sq_mul_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk12 : k = 1 ∨ k = 2)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hcop : ∀ d : Fin (m + 1), 1 < d.val → d.val ∣ m → d.val % p = 1 →
      2 * (p ^ k * m) ∣ d.val.factorial → Nat.gcd (p ^ k - 1) (m / d.val) = 1)
    (hcard : 𝒜 S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ 𝒜 S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by rcases hk12 with rfl | rfl <;> decide)) m
  have hge2 : 2 ≤ 𝒜 (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : 𝒜 P = p ^ k := sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * 𝒜 P = 𝒜 S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact 𝒦 (𝒰 hp.pos) hmul
  let d := 𝒜 (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (𝒺 hp.one_lt)
  have hle : d ≤ m := 𝒣 hm0 hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hN_ne_top : N ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N hN_ne_top
  rw [hcard, hN_idx] at hdvd_fact
  exact sylow_not_coprime_aut hnc p k m hp hk12 hm0 hpm hcard
    (hcop ⟨d, 𝒹 hle⟩ (by dsimp; omega) hdvd hmod hdvd_fact)

/-- Upgraded Frobenius Sylow Intersection Congruence (`n_p ≡ 1 (mod p^2)` with strict `1 < r < d`
and `k = 2` Burnside coprime-automorphism pre-filter): -/
lemma not_card_eq_pow_mul_frobenius_strict {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk2 : 2 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hfrob : ∀ d : ℕ, d ∣ m → 1 < d → d % p = 1 →
      2 * (p ^ k * m) ∣ d.factorial →
      (k = 2 → Nat.gcd (p ^ 2 - 1) (m / d) ≠ 1) →
      (d - 1) % (p ^ 2) ≠ 0 ∧
      ∀ c : ℕ, c ∣ m → 1 < c → c < m → 2 * (p ^ k * m) ∣ (m / c).factorial →
        ∀ r : ℕ, r ∣ c → 1 < r → r < d → r % p ≠ 1)
    (hcard : 𝒜 S = p ^ k * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := 𝒞 (Sylow p S)
  have hp_dvd : p ∣ 𝒜 S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ 𝒜 (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  have hP_card : ∀ P : Sylow p S, 𝒜 P = p ^ k :=
    sylow_card_of_eq_pow_mul p k m hp hm0 hpm hcard
  let P₀ : Sylow p S := Classical.arbitrary _
  have hidx : P₀.toSubgroup.index = m := by
    have hmul := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * 𝒜 P₀ = 𝒜 S at hmul
    rw [hP_card P₀, hcard, mul_comm (p ^ k) m] at hmul
    exact 𝒦 (𝒰 hp.pos) hmul
  let d := 𝒜 (Sylow p S)
  have hdvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P₀
  have hmod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (𝒺 hp.one_lt)
  have hle : d ≤ m := 𝒣 hm0 hdvd
  let N₀ := Subgroup.normalizer (P₀ : Set S)
  have hN0_idx : N₀.index = d := (Sylow.card_eq_index_normalizer P₀).symm
  have hN0_ne_top : N₀ ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hN0_idx; omega
  have hdvd_fact := two_mul_card_dvd_index_factorial hnc N₀ hN0_ne_top
  rw [hcard, hN0_idx] at hdvd_fact
  have hk2_cop : k = 2 → Nat.gcd (p ^ 2 - 1) (m / d) ≠ 1 := by
    rintro rfl
    exact sylow_not_coprime_aut hnc p 2 m hp (Or.inr rfl) hm0 hpm hcard
  obtain ⟨hnot_mod_sq, hno_proper_c⟩ :=
    hfrob d hdvd (by omega) hmod hdvd_fact hk2_cop
  -- Conjugation action of `P₀.toSubgroup` on `Compl := {Q : Sylow p S // Q ≠ P₀}` (`d - 1` elements)
  let Compl := {Q : Sylow p S // Q ≠ P₀}
  have hcard_Compl : 𝒠 Compl = d - 1 := by
    have hsum := 𝒤 (Equiv.sumCompl (fun Q : Sylow p S => Q = P₀))
    rw [𝒪, ← 𝒝, ← 𝒝,
      ← 𝒝] at hsum
    have hone : 𝒜 {Q : Sylow p S // Q = P₀} = 1 :=
      @𝓃 _ ⟨⟨P₀, rfl⟩⟩ ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ => Subtype.ext (hx.trans hy.symm)⟩
    rw [hone, 𝒝] at hsum
    change 1 + 𝒠 Compl = d at hsum
    omega
  let actP0 : MulAction P₀.toSubgroup Compl :=
    { smul := fun g q => ⟨g.1 • q.1, fun heq => q.2 (by
        have h1 : g.1⁻¹ • (g.1 • q.1) = g.1⁻¹ • P₀ := congrArg (g.1⁻¹ • ·) heq
        rw [inv_smul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr (P₀.le_normalizer (P₀.toSubgroup.inv_mem g.2))] at h1
        exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul S q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.1 b.1 q.1) }
  let _ : MulAction P₀.toSubgroup Compl := actP0
  -- Orbit decomposition of `Compl` under `P₀.toSubgroup`: cannot have `p ^ 2` dividing every orbit size!
  let OrbQuot := Quotient (MulAction.orbitRel P₀.toSubgroup Compl)
  let _ : Fintype OrbQuot := 𝒞 OrbQuot
  obtain ⟨q₀, hnot_p2_orb⟩ : ∃ q₀ : Compl, ¬ (p ^ 2 ∣ 𝒠 (MulAction.orbit P₀.toSubgroup q₀)) := by
    by_contra! hall_p2
    let eSig : (Σ o : OrbQuot, {q : Compl // Quotient.mk _ q = o}) ≃ Compl :=
      Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel P₀.toSubgroup Compl))
    have hsum_eq : 𝒠 Compl = ∑ o : OrbQuot, 𝒠 {q : Compl // Quotient.mk _ q = o} := by
      rw [← 𝒤 eSig, 𝓗]
    have hp2_fib : ∀ o : OrbQuot, p ^ 2 ∣ 𝒠 {q : Compl // Quotient.mk _ q = o} := fun o => by
      obtain ⟨q, rfl⟩ := Quotient.exists_rep o
      have hset : {x : Compl | Quotient.mk (MulAction.orbitRel P₀.toSubgroup Compl) x = Quotient.mk _ q} =
          MulAction.orbit P₀.toSubgroup q := by
        ext x; exact Quotient.eq
      have heq_card : 𝒠 {x : Compl // Quotient.mk _ x = Quotient.mk _ q} = 𝒠 (MulAction.orbit P₀.toSubgroup q) := 𝒤 (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp hset x)
      rw [heq_card]
      exact hall_p2 q
    have hp2_sum : p ^ 2 ∣ 𝒠 Compl := by
      rw [hsum_eq]; exact Finset.dvd_sum fun o _ => hp2_fib o
    rw [hcard_Compl] at hp2_sum
    exact hnot_mod_sq (𝒳 hp2_sum)
  let Q : Sylow p S := q₀.1
  have hQ_ne : Q ≠ P₀ := q₀.2
  -- Show `P₀.toSubgroup ⊓ Subgroup.normalizer (Q : Set S) = P₀.toSubgroup ⊓ Q.toSubgroup`
  let N_Q := Subgroup.normalizer (Q : Set S)
  have hstab_eq_inf : (P₀.toSubgroup ⊓ N_Q : Subgroup S) = P₀.toSubgroup ⊓ Q.toSubgroup := by
    apply le_antisymm
    · intro x hx
      refine ⟨hx.1, ?_⟩
      let Q_NQ : Subgroup N_Q := Q.toSubgroup.subgroupOf N_Q
      have hQNQ_norm : Q_NQ.Normal := Subgroup.normal_in_normalizer
      have hQNQ_card : 𝒜 Q_NQ = p ^ k := (card_subgroupOf_eq Q.le_normalizer).trans (hP_card Q)
      have hQNQ_pg : IsPGroup p Q_NQ := isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl Q.le_normalizer
      obtain ⟨R₀, hQ_le_R0⟩ := hQNQ_pg.exists_le_sylow
      have hR0_dvd_pk : 𝒜 R₀.toSubgroup ∣ p ^ k := by
        obtain ⟨P_ext, hle_ext⟩ := (R₀.isPGroup'.map N_Q.subtype).exists_le_sylow
        have hcm : 𝒜 (R₀.toSubgroup.map N_Q.subtype) = 𝒜 R₀.toSubgroup :=
          Subgroup.card_map_of_injective N_Q.subtype_injective
        rw [← hcm]; exact (hP_card P_ext) ▸ card_dvd_of_le hle_ext
      have hR0_card : 𝒜 R₀.toSubgroup = p ^ k :=
        Nat.dvd_antisymm hR0_dvd_pk (hQNQ_card ▸ card_dvd_of_le hQ_le_R0)
      have hQ_eq_R0 : Q_NQ = R₀.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hQ_le_R0 (hQNQ_card.trans hR0_card.symm)
      have hR0_norm : R₀.toSubgroup.Normal := hQ_eq_R0 ▸ hQNQ_norm
      have hPNQ_pg : IsPGroup p ((P₀.toSubgroup ⊓ N_Q).subgroupOf N_Q) :=
        isPGroup_subgroupOf_of_le P₀.isPGroup' inf_le_left inf_le_right
      obtain ⟨R₁, hle_R1⟩ := hPNQ_pg.exists_le_sylow
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N_Q R₀ R₁
      have hx_gR0 : (⟨x, hx.2⟩ : N_Q) ∈ (g • R₀).toSubgroup := hle_R1 hx
      obtain ⟨y, hy, hyx⟩ := hx_gR0
      have hg_mem : g * y * g⁻¹ ∈ R₀.toSubgroup := hR0_norm.conj_mem y hy g
      have heq_gy : g * y * g⁻¹ = ⟨x, hx.2⟩ := by
        simpa [MulAut.conj_apply] using hyx
      rw [heq_gy, ← hQ_eq_R0] at hg_mem
      exact hg_mem
    · exact inf_le_inf_left P₀.toSubgroup Q.le_normalizer
  -- Orbit-stabilizer gives `Fintype.card (orbit P₀ q₀) = ((P₀ ⊓ Q).subgroupOf P₀).index`!
  let Stab := MulAction.stabilizer P₀.toSubgroup q₀
  have hStab_eq : Stab = (P₀.toSubgroup ⊓ Q.toSubgroup).subgroupOf P₀.toSubgroup := by
    ext g
    change g • q₀ = q₀ ↔ g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ Q.toSubgroup
    rw [Subtype.ext_iff]
    change g.1 • Q = Q ↔ _
    rw [Sylow.smul_eq_iff_mem_normalizer]
    have hmem : (g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ N_Q) ↔ (g.1 ∈ P₀.toSubgroup ∧ g.1 ∈ Q.toSubgroup) :=
      SetLike.ext_iff.mp hstab_eq_inf g.1
    exact ⟨fun hg => (hmem.mp ⟨g.2, hg⟩), fun hg => (hmem.mpr hg).2⟩
  have horb_card : 𝒠 (MulAction.orbit P₀.toSubgroup q₀) = Stab.index := by
    rw [← 𝒝, Subgroup.index_eq_card]
    exact 𝒱 (MulAction.orbitEquivQuotientStabilizer P₀.toSubgroup q₀)
  have hStab_idx_dvd : Stab.index ∣ p ^ k := by
    have hm_s := Stab.index_mul_card
    rw [show 𝒜 P₀.toSubgroup = p ^ k from hP_card P₀] at hm_s
    exact ⟨𝒜 Stab, hm_s.symm⟩
  obtain ⟨j, hj_le, hStab_pj⟩ := (𝓁 hp).mp hStab_idx_dvd
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    rw [hj0, pow_zero] at hStab_pj
    have hStab_top : Stab = ⊤ := Subgroup.index_eq_one.mp hStab_pj
    have hP0_le_Q : P₀.toSubgroup ≤ Q.toSubgroup := fun x hx => by
      have hm_top : (⟨x, hx⟩ : P₀.toSubgroup) ∈ Stab := by rw [hStab_top]; trivial
      rw [hStab_eq] at hm_top
      exact hm_top.2
    exact hQ_ne (Sylow.ext (subgroup_eq_of_le_of_card_eq hP0_le_Q ((hP_card P₀).trans (hP_card Q).symm))).symm
  have hj_lt2 : j < 2 := by
    by_contra hge2_j
    apply hnot_p2_orb
    rw [horb_card, hStab_pj]
    exact 𝓎 p (by omega)
  have hj1 : j = 1 := by omega
  rw [hj1, pow_one] at hStab_pj
  -- Hence `D := P₀ ⊓ Q` has `Nat.card D = p ^ (k - 1)`, index `p` in both `P₀` and `Q`, hence normal in both!
  let D : Subgroup S := P₀.toSubgroup ⊓ Q.toSubgroup
  have hD_card : 𝒜 D = p ^ (k - 1) := by
    have hm_s := Stab.index_mul_card
    rw [hStab_pj, hStab_eq, card_subgroupOf_eq inf_le_left, show 𝒜 P₀.toSubgroup = p ^ k from hP_card P₀] at hm_s
    have hpk_split : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← 𝓌 (by omega : 1 ≤ k), pow_succ']
    rw [hpk_split] at hm_s
    exact 𝒥 hp.pos hm_s
  have hnorm_of_max_p : ∀ R : Sylow p S, D ≤ R.toSubgroup → R.toSubgroup ≤ Subgroup.normalizer (D : Set S) := by
    intro R hDR
    have : Group.IsNilpotent R.toSubgroup := R.isPGroup'.isNilpotent
    have hnc_R := Group.normalizerCondition_of_isNilpotent (G := R.toSubgroup)
    rw [normalizerCondition_iff_only_full_group_self_normalizing] at hnc_R
    let D_R : Subgroup R.toSubgroup := D.subgroupOf R.toSubgroup
    have hDR_card : 𝒜 D_R = p ^ (k - 1) := (card_subgroupOf_eq hDR).trans hD_card
    have hDR_ne_top : D_R ≠ ⊤ := by
      intro ht
      rw [ht, Subgroup.card_top, show 𝒜 R.toSubgroup = p ^ k from hP_card R] at hDR_card
      have hlt_pow : p ^ (k - 1) < p ^ k := 𝒵 hp.one_lt (by omega)
      omega
    have hlt_norm : D_R < Subgroup.normalizer (D_R : Set R.toSubgroup) :=
      lt_of_le_of_ne D_R.le_normalizer (fun heq => hDR_ne_top (hnc_R D_R heq.symm))
    let N_DR := Subgroup.normalizer (D_R : Set R.toSubgroup)
    have hNDR_dvd : 𝒜 N_DR ∣ p ^ k := by
      have hd := N_DR.card_subgroup_dvd_card
      rwa [show 𝒜 R.toSubgroup = p ^ k from hP_card R] at hd
    have hDR_dvd_NDR : p ^ (k - 1) ∣ 𝒜 N_DR := hDR_card ▸ card_dvd_of_le D_R.le_normalizer
    have hNDR_gt : p ^ (k - 1) < 𝒜 N_DR := by
      by_contra hle_c
      have heq_c : 𝒜 D_R = 𝒜 N_DR :=
        le_antisymm (hDR_card ▸ 𝒣 𝒨 hDR_dvd_NDR) (by omega)
      exact hlt_norm.ne (subgroup_eq_of_le_of_card_eq D_R.le_normalizer heq_c)
    obtain ⟨t, ht_le, hNDR_pt⟩ := (𝓁 hp).mp hNDR_dvd
    have ht_eq_k : t = k := by
      by_contra hne_k
      have ht_le1 : t ≤ k - 1 := by omega
      have := hNDR_pt ▸ 𝒾 hp.pos ht_le1
      omega
    rw [ht_eq_k] at hNDR_pt
    have hNDR_top : N_DR = ⊤ :=
      subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, show 𝒜 R.toSubgroup = p ^ k from hP_card R]; exact hNDR_pt)
    intro r hr
    have hr_norm : (⟨r, hr⟩ : R.toSubgroup) ∈ N_DR := by rw [hNDR_top]; trivial
    refine Subgroup.mem_normalizer_iff.mpr fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · exact (Subgroup.mem_normalizer_iff.mp hr_norm ⟨s, hDR hs⟩).mp hs
    · have hrs : r * s * r⁻¹ ∈ R.toSubgroup := hDR hs
      have hs_R : s ∈ R.toSubgroup := by
        have h1 := R.toSubgroup.mul_mem (R.toSubgroup.mul_mem (R.toSubgroup.inv_mem hr) hrs) hr
        have heq : r⁻¹ * (r * s * r⁻¹) * r = s := by group
        rwa [heq] at h1
      exact (Subgroup.mem_normalizer_iff.mp hr_norm ⟨s, hs_R⟩).mpr hs
  let N := Subgroup.normalizer (D : Set S)
  have hP0_le_N : P₀.toSubgroup ≤ N := hnorm_of_max_p P₀ inf_le_left
  have hQ_le_N : Q.toSubgroup ≤ N := hnorm_of_max_p Q inf_le_right
  have hD_gt1 : 1 < 𝒜 D := by
    rw [hD_card]
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ (k - 1) := 𝒵 hp.one_lt (by omega)
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hDtop
    · rw [hbot, Subgroup.card_bot] at hD_gt1; omega
    · rw [hDtop, Subgroup.card_top, hcard] at hD_card
      have hlt_pk : p ^ (k - 1) < p ^ k * m := by
        calc p ^ (k - 1) < p ^ k := 𝒵 hp.one_lt (by omega)
          _ ≤ p ^ k * m := Nat.le_mul_of_pos_right _ hm0
      omega
  have hpk_dvd_N : p ^ k ∣ 𝒜 N := (hP_card P₀) ▸ card_dvd_of_le hP0_le_N
  obtain ⟨c, hN_card_c⟩ := hpk_dvd_N
  have hc_dvd_m : c ∣ m := by
    obtain ⟨idxN, hmulN⟩ := N.card_subgroup_dvd_card
    rw [hcard, hN_card_c] at hmulN
    refine ⟨idxN, ?_⟩
    have h1 : p ^ k * m = p ^ k * (c * idxN) := by linarith
    exact 𝒥 (𝒰 hp.pos) h1
  have hN_idx_eq : N.index = m / c := by
    have hm_n := N.index_mul_card
    rw [hN_card_c, hcard] at hm_n
    have hc_pos : 0 < c := by
      have hpN : 0 < 𝒜 N := 𝒨
      rw [hN_card_c] at hpN
      exact 𝒻 hpN
    have hm_c : m = c * (m / c) := (𝒷 hc_dvd_m).symm
    have h1 : (p ^ k * c) * N.index = (p ^ k * c) * (m / c) := by
      calc (p ^ k * c) * N.index = N.index * (p ^ k * c) := mul_comm _ _
        _ = p ^ k * m := hm_n
        _ = p ^ k * (c * (m / c)) := by rw [← hm_c]
        _ = (p ^ k * c) * (m / c) := by ring
    exact 𝒥 (𝓋 (𝒰 hp.pos) hc_pos) h1
  have hc_lt_m : c < m := by
    have hle_m : c ≤ m := 𝒣 hm0 hc_dvd_m
    refine lt_of_le_of_ne hle_m fun hcm => hN_ne_top ?_
    rw [hcm] at hN_card_c
    exact subgroup_eq_of_le_of_card_eq le_top (by rw [Subgroup.card_top, hcard]; exact hN_card_c)
  have hdvd_mc_fact : 2 * (p ^ k * m) ∣ (m / c).factorial := by
    have hf := two_mul_card_dvd_index_factorial hnc N hN_ne_top
    rwa [hcard, hN_idx_eq] at hf
  -- `n_p(N) > 1` because `P₀` and `Q` are two distinct Sylow `p`-subgroups inside `N`!
  let _ : Finite (Sylow p N) := finite_sylow N p
  have hn_p_N_ge2 : 2 ≤ 𝒜 (Sylow p N) := by
    by_contra hlt2
    have hsubN : Subsingleton (Sylow p N) := 𝒿.mp (by omega)
    obtain ⟨R₁, h1⟩ := (isPGroup_subgroupOf_of_le P₀.isPGroup' le_rfl hP0_le_N).exists_le_sylow
    obtain ⟨R₂, h2⟩ := (isPGroup_subgroupOf_of_le Q.isPGroup' le_rfl hQ_le_N).exists_le_sylow
    have hR12 : R₁ = R₂ := Subsingleton.elim R₁ R₂
    have hnot_p_c : ¬ p ∣ c := fun hpc => hpm (dvd_trans hpc hc_dvd_m)
    have hc_pos : 0 < c := by
      have hpN : 0 < 𝒜 N := 𝒨; rw [hN_card_c] at hpN; exact 𝒻 hpN
    have hR1_card := sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R₁
    have hP0N_card : 𝒜 (P₀.toSubgroup.subgroupOf N) = p ^ k :=
      (card_subgroupOf_eq hP0_le_N).trans (hP_card P₀)
    have hQN_card : 𝒜 (Q.toSubgroup.subgroupOf N) = p ^ k :=
      (card_subgroupOf_eq hQ_le_N).trans (hP_card Q)
    have he1 := subgroup_eq_of_le_of_card_eq h1 (hP0N_card.trans hR1_card.symm)
    have he2 := subgroup_eq_of_le_of_card_eq (hR12 ▸ h2) (hQN_card.trans hR1_card.symm)
    have hPQ : P₀.toSubgroup = Q.toSubgroup := by
      apply le_antisymm
      · intro x hx; have hxN : (⟨x, hP0_le_N hx⟩ : N) ∈ P₀.toSubgroup.subgroupOf N := hx
        rw [he1, ← he2] at hxN; exact hxN
      · intro x hx; have hxN : (⟨x, hQ_le_N hx⟩ : N) ∈ Q.toSubgroup.subgroupOf N := hx
        rw [he2, ← he1] at hxN; exact hxN
    exact hQ_ne (Sylow.ext hPQ).symm
  let R_N : Sylow p N := Classical.arbitrary _
  have hc_pos : 0 < c := by
    have hpN : 0 < 𝒜 N := 𝒨; rw [hN_card_c] at hpN; exact 𝒻 hpN
  have hnot_p_c : ¬ p ∣ c := fun hpc => hpm (dvd_trans hpc hc_dvd_m)
  have hRN_card := sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R_N
  have hRN_idx : R_N.toSubgroup.index = c := by
    have hm_r := R_N.toSubgroup.index_mul_card
    change R_N.toSubgroup.index * 𝒜 R_N = 𝒜 N at hm_r
    rw [hRN_card, hN_card_c, mul_comm (p ^ k) c] at hm_r
    exact 𝒦 (𝒰 hp.pos) hm_r
  let r := 𝒜 (Sylow p N)
  have hr_dvd_c : r ∣ c := hRN_idx ▸ Sylow.card_dvd_index R_N
  have hr_mod : r % p = 1 :=
    Eq.trans (card_sylow_modEq_one p N) (𝒺 hp.one_lt)
  have hc_gt1 : 1 < c := by
    have hr_le_c : r ≤ c := 𝒣 hc_pos hr_dvd_c
    omega
  -- Prove `r < d` strictly by embedding `Sylow p N ↪ Sylow p S`!
  let _ : Fintype (Sylow p N) := 𝒞 (Sylow p N)
  have hfact_S_p : (𝒜 S).factorization p = k := by
    rw [hcard, 𝓊 (pow_pos hp.pos k).ne' hm0.ne',
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same, 𝓀 hpm, add_zero]
  let embedSylow : Sylow p N → Sylow p S := fun R =>
    Sylow.ofCard (R.toSubgroup.map N.subtype) (by
      rw [Subgroup.card_map_of_injective Subtype.val_injective,
        sylow_card_of_eq_pow_mul p k c hp hc_pos hnot_p_c hN_card_c R, hfact_S_p])
  have hembed_inj : 𝒡 embedSylow := by
    intro R₁ R₂ h12
    have hset : ((R₁.toSubgroup.map N.subtype : Subgroup S) : Set S) =
        ((R₂.toSubgroup.map N.subtype : Subgroup S) : Set S) := by
      have hc1 : (embedSylow R₁ : Subgroup S) = R₁.toSubgroup.map N.subtype := Sylow.coe_ofCard _ _
      have hc2 : (embedSylow R₂ : Subgroup S) = R₂.toSubgroup.map N.subtype := Sylow.coe_ofCard _ _
      rw [← hc1, ← hc2, h12]
    apply Sylow.ext; ext x
    constructor
    · intro hx
      have hm : (x : S) ∈ (R₁.toSubgroup.map N.subtype : Set S) := ⟨x, hx, rfl⟩
      rw [hset] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (Subtype.val_injective hyx) ▸ hy
    · intro hx
      have hm : (x : S) ∈ (R₂.toSubgroup.map N.subtype : Set S) := ⟨x, hx, rfl⟩
      rw [← hset] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (Subtype.val_injective hyx) ▸ hy
  have hr_le_d : r ≤ d := by
    dsimp [r, d]
    rw [𝒝, 𝒝]
    exact 𝓙 embedSylow hembed_inj
  have hr_lt_d : r < d := by
    refine lt_of_le_of_ne hr_le_d fun hrd => hN_ne_top ?_
    have hbij : 𝒽 embedSylow :=
      (𝒢 embedSylow).mpr
        ⟨hembed_inj, by rw [← 𝒝, ← 𝒝]; exact hrd⟩
    let S_conj : Set S := {y : S | ∃ (g : S) (x : S), x ∈ P₀ ∧ g * x * g⁻¹ = y}
    let H_conj : Subgroup S := Subgroup.closure S_conj
    have hH_norm : H_conj.Normal := by
      refine ⟨fun n hn g => ?_⟩
      refine Subgroup.closure_induction (p := fun n _ => g * n * g⁻¹ ∈ H_conj)
        (fun y hy => by
          obtain ⟨u, x, hx, rfl⟩ := hy
          exact Subgroup.subset_closure ⟨g * u, x, hx, by group⟩)
        (by simp)
        (fun a b _ _ ha hb => by
          have hm : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [hm]; exact H_conj.mul_mem ha hb)
        (fun a _ ha => by
          have hi : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [hi]; exact H_conj.inv_mem ha) hn
    have hP0_le_H : P₀.toSubgroup ≤ H_conj := fun x hx =>
      Subgroup.subset_closure ⟨1, x, hx, by group⟩
    have hH_ne_bot : H_conj ≠ ⊥ := by
      intro hb
      have hc1 : 𝒜 P₀.toSubgroup ≤ 1 := by
        have hd_card := Subgroup.card_dvd_of_le hP0_le_H
        rw [hb, Subgroup.card_bot] at hd_card
        exact 𝒣 (by decide) hd_card
      rw [show 𝒜 P₀.toSubgroup = p ^ k from hP_card P₀] at hc1
      have hgt1 : 1 < p ^ k := calc
        1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ k := 𝒾 hp.pos (by omega)
      omega
    have hH_top : H_conj = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H_conj hH_norm).resolve_left hH_ne_bot
    have hH_le_N : H_conj ≤ N := by
      rw [Subgroup.closure_le]
      rintro y ⟨g, x, hx, rfl⟩
      obtain ⟨R_g, hRg⟩ := hbij.2 (g • P₀)
      have hmem_smul : g * x * g⁻¹ ∈ (g • P₀).toSubgroup := ⟨x, hx, MulAut.conj_apply g x⟩
      rw [← hRg] at hmem_smul
      have hc_eq : (embedSylow R_g).toSubgroup = R_g.toSubgroup.map N.subtype :=
        Sylow.coe_ofCard _ _
      have hmem_map : g * x * g⁻¹ ∈ R_g.toSubgroup.map N.subtype := hc_eq ▸ hmem_smul
      obtain ⟨z, _, hz⟩ := hmem_map
      rw [← hz]; exact z.2
    exact top_unique (hH_top ▸ hH_le_N)
  exact hno_proper_c c hc_dvd_m hc_gt1 hc_lt_m hdvd_mc_fact r hr_dvd_c hn_p_N_ge2 hr_lt_d hr_mod

/-
Fast `O(√m)` + `q_max` decidable wrappers so `decide` runs in `< 1ms` per candidate!
-/

lemma forall_dvd_of_sqrt {m s : ℕ} (hm0 : 0 < m) (hms : m < (s + 1) ^ 2)
    (P : ℕ → Prop)
    (h : ∀ i : Fin (s + 1), 0 < i.val → i.val ∣ m → P i.val ∧ P (m / i.val)) :
    ∀ d : ℕ, d ∣ m → P d := by
  intro d hdvd
  have hd0 : 0 < d := 𝓉 hdvd hm0
  by_cases hle : d ≤ s
  · exact (h ⟨d, 𝒹 hle⟩ hd0 hdvd).1
  · let e := m / d
    have hmul : d * e = m := 𝒷 hdvd
    have he_dvd : e ∣ m := ⟨d, by rw [mul_comm, hmul]⟩
    have he0 : 0 < e := 𝓉 he_dvd hm0
    have he_le : e ≤ s := by
      by_contra hgt
      have hd_ge : s + 1 ≤ d := by omega
      have he_ge : s + 1 ≤ e := by omega
      have hsq : (s + 1) ^ 2 ≤ d * e := by
        rw [sq]; exact 𝓐 hd_ge he_ge
      omega
    have hd_eq : m / e = d := by
      have h1 : e * (m / e) = e * d :=
        (𝒷 he_dvd).trans (by rw [← hmul, mul_comm])
      exact 𝒥 he0 h1
    rw [← hd_eq]
    exact (h ⟨e, 𝒹 he_le⟩ he0 he_dvd).2

lemma dvd_fact_implies_fast {n q_max d : ℕ} (hq : q_max.Prime) (hqn : q_max ∣ n)
    (hfact : 2 * n ∣ d.factorial) :
    q_max ≤ d ∧ (d ≤ 25 → 2 * n ∣ d.factorial) :=
  ⟨hq.dvd_factorial.mp (dvd_trans hqn (dvd_trans (dvd_mul_left n 2) hfact)), fun _ => hfact⟩

def b_is_valid_sylow (n p q_max d : ℕ) : Bool :=
  Nat.ble 2 d && (d % p == 1) && Nat.ble q_max d &&
    (!(Nat.ble d 25) || (d.factorial % (2 * n) == 0))

lemma b_is_valid_sylow_true {n p q_max d : ℕ}
    (hd1 : 1 < d) (hmod : d % p = 1) (hq : q_max ≤ d)
    (h25 : d ≤ 25 → 2 * n ∣ d.factorial) :
    b_is_valid_sylow n p q_max d = true := by
  unfold b_is_valid_sylow
  have h1 : Nat.ble 2 d = true := 𝒭.mpr hd1
  have h2 : (d % p == 1) = true := beq_iff_eq.mpr hmod
  have h3 : Nat.ble q_max d = true := 𝒭.mpr hq
  have h4 : (!(Nat.ble d 25) || (d.factorial % (2 * n) == 0)) = true := by
    cases hble : Nat.ble d 25
    · rfl
    · have hd25 : d ≤ 25 := 𝒭.mp hble
      have hdv : d.factorial % (2 * n) = 0 := 𝒳 (h25 hd25)
      simp [hdv]
  simp [h1, h2, h3, h4]

def b_forall_dvd (m s : ℕ) (f : ℕ → Bool) : Bool :=
  (𝓢 (s + 1)).all (fun i => !(Nat.ble 1 i && (m % i == 0)) || (f i && f (m / i)))

lemma b_forall_dvd_sound {m s : ℕ} (hm0 : 0 < m) (hms : m < (s + 1) ^ 2)
    (f : ℕ → Bool) (h : b_forall_dvd m s f = true) :
    ∀ d : ℕ, d ∣ m → f d = true := by
  have hall : ∀ i : Fin (s + 1), 0 < i.val → i.val ∣ m → f i.val = true ∧ f (m / i.val) = true := by
    intro i hi0 hid
    have hmem : (!(Nat.ble 1 i.val && (m % i.val == 0)) || (f i.val && f (m / i.val))) = true :=
      𝓪.mp h i.val (𝓦.mpr i.isLt)
    have hb1 : Nat.ble 1 i.val = true := 𝒭.mpr hi0
    have hb2 : (m % i.val == 0) = true := beq_iff_eq.mpr (𝒳 hid)
    rw [hb1, hb2] at hmem
    simpa using hmem
  exact forall_dvd_of_sqrt hm0 hms (fun x => f x = true) hall

def b_kill_no_sylow (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d => !(b_is_valid_sylow n p q_max d))

lemma kill_no_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk : 1 ≤ k) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_no_sylow p k m s q_max = true)
    (hcard : 𝒜 S = p ^ k * m) : False := by
  refine not_card_eq_pow_mul_no_valid_sylow hnc p k m hp hk hm0 hpm ?_ hcard
  intro d hd1 hd_dvd hd_mod hd_fact
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hnot := b_forall_dvd_sound hm0 hms _ hdec d.val hd_dvd
  rw [hval] at hnot
  cases hnot

def b_kill_coprime_aut (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d => !(b_is_valid_sylow n p q_max d) || (Nat.gcd (p ^ k - 1) (m / d) == 1))

lemma kill_coprime_aut {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk12 : k = 1 ∨ k = 2) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_coprime_aut p k m s q_max = true)
    (hcard : 𝒜 S = p ^ k * m) : False := by
  refine not_card_eq_prime_or_sq_mul_coprime_aut hnc p k m hp hk12 hm0 hpm ?_ hcard
  intro d hd1 hd_dvd hd_mod hd_fact
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hor := b_forall_dvd_sound hm0 hms _ hdec d.val hd_dvd
  rw [hval] at hor
  exact beq_iff_eq.mp (by simpa using hor)

def b_kill_frobenius_sq (p k m s q_max : ℕ) : Bool :=
  let n := p ^ k * m
  b_forall_dvd m s (fun d =>
    !(b_is_valid_sylow n p q_max d) ||
    ((k == 2) && (Nat.gcd (p ^ 2 - 1) (m / d) == 1)) ||
    (!(((d - 1) % (p ^ 2)) == 0) &&
      b_forall_dvd m s (fun c =>
        !(Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
          (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * n) == 0))) ||
        b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)))))

lemma kill_frobenius_sq {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m s q_max : ℕ)
    (hp : p.Prime) (hk2 : 2 ≤ k) (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (hms : m < (s + 1) ^ 2) (hq : q_max.Prime) (hq_dvd : q_max ∣ p ^ k * m)
    (hdec : b_kill_frobenius_sq p k m s q_max = true)
    (hcard : 𝒜 S = p ^ k * m) : False := by
  refine not_card_eq_pow_mul_frobenius_strict hnc p k m hp hk2 hm0 hpm ?_ hcard
  intro d hd_dvd hd1 hd_mod hd_fact hk2_cop
  obtain ⟨hq_le, h25⟩ := dvd_fact_implies_fast hq hq_dvd hd_fact
  have hval := b_is_valid_sylow_true hd1 hd_mod hq_le h25
  have hd_row := b_forall_dvd_sound hm0 hms _ hdec d hd_dvd
  have hk2_false : ((k == 2) && (Nat.gcd (p ^ 2 - 1) (m / d) == 1)) = false := by
    cases hk_eq : (k == 2)
    · rfl
    · have hk2' : k = 2 := beq_iff_eq.mp hk_eq
      have hne := hk2_cop hk2'
      cases hg_eq : (Nat.gcd (p ^ 2 - 1) (m / d) == 1)
      · rfl
      · exact absurd (beq_iff_eq.mp hg_eq) hne
  rw [hval, hk2_false] at hd_row
  have hd_and : (!(((d - 1) % (p ^ 2)) == 0) &&
      b_forall_dvd m s (fun c =>
        !(Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
          (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0))) ||
        b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)))) = true := by
    simpa using hd_row
  obtain ⟨hmod_b, hc_b⟩ := Bool.and_eq_true_iff.mp hd_and
  refine ⟨?_, fun c hc_dvd hc1 hcm hc_fact r hr_dvd hr1 hrd => ?_⟩
  · intro h0
    simp [h0] at hmod_b
  obtain ⟨hqc_le, hc25⟩ := dvd_fact_implies_fast hq hq_dvd hc_fact
  have hc_row := b_forall_dvd_sound hm0 hms _ hc_b c hc_dvd
  have hc_cond : (Nat.ble 2 c && Nat.ble (c + 1) m && Nat.ble q_max (m / c) &&
      (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0))) = true := by
    have b1 : Nat.ble 2 c = true := 𝒭.mpr hc1
    have b2 : Nat.ble (c + 1) m = true := 𝒭.mpr hcm
    have b3 : Nat.ble q_max (m / c) = true := 𝒭.mpr hqc_le
    have b4 : (!(Nat.ble (m / c) 25) || ((m / c).factorial % (2 * (p ^ k * m)) == 0)) = true := by
      cases hb25 : Nat.ble (m / c) 25
      · rfl
      · have hdv := 𝒳 (hc25 (𝒭.mp hb25))
        simp [hdv]
    simp [b1, b2, b3, b4]
  rw [hc_cond] at hc_row
  have hc_all : b_forall_dvd c s (fun r => !(Nat.ble 2 r && Nat.ble (r + 1) d) || !((r % p) == 1)) = true := by
    simpa using hc_row
  have hc_pos : 0 < c := by omega
  have hcs : c < (s + 1) ^ 2 := lt_trans hcm hms
  have hr_row := b_forall_dvd_sound hc_pos hcs _ hc_all r hr_dvd
  have hr_cond : (Nat.ble 2 r && Nat.ble (r + 1) d) = true := by
    simp [𝒭.mpr hr1, 𝒭.mpr hrd]
  rw [hr_cond] at hr_row
  intro hrmod
  rw [hrmod] at hr_row
  cases hr_row

def mulRightInvHom (S : Type*) [Group S] : S →* Equiv.Perm S where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by ext y; simp
  map_mul' a b := by ext y; simp [mul_inv_rev, mul_assoc]

lemma sign_mulRightInv_eq_one {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    [Fintype S] [DecidableEq S]
    (hnc : ¬ IsMulCommutative S) (g : S) :
    Equiv.Perm.sign (mulRightInvHom S g) = 1 := by
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp (mulRightInvHom S)
  have htop : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hinj : 𝒡 ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hg_ker : g ∈ ψ.ker := htop ▸ Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg_ker

def cyc4Perm : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 3 * Equiv.swap 0 2) * Equiv.swap 0 1

lemma cyc4Perm_val : ∀ k : Fin 4, cyc4Perm k = ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  intro k; fin_cases k <;> decide

def liftIPerm {m : ℕ} (i : Fin m) : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin m × Fin 4) where
  toFun σ :=
    { toFun := fun p => if p.1 = i then (p.1, σ p.2) else p
      invFun := fun p => if p.1 = i then (p.1, σ.symm p.2) else p
      left_inv := fun ⟨i', k⟩ => by by_cases h : i' = i <;> simp [h]
      right_inv := fun ⟨i', k⟩ => by by_cases h : i' = i <;> simp [h] }
  map_one' := by ext ⟨i', k⟩ <;> by_cases h : i' = i <;> simp [h]
  map_mul' σ₁ σ₂ := by ext ⟨i', k⟩ <;> by_cases h : i' = i <;> simp [h]

lemma liftIPerm_swap {m : ℕ} (i : Fin m) (a b : Fin 4) :
    liftIPerm i (Equiv.swap a b) = Equiv.swap (i, a) (i, b) := by
  apply Equiv.ext
  rintro ⟨i', k⟩
  by_cases hi : i' = i
  · subst hi
    by_cases ha : k = a
    · subst ha; simp [liftIPerm, Equiv.swap_apply_left]
    · by_cases hb : k = b
      · subst hb; simp [liftIPerm, Equiv.swap_apply_right]
      · have hne1 : (i', k) ≠ (i', a) := fun h => ha (Prod.mk.inj h).2
        have hne2 : (i', k) ≠ (i', b) := fun h => hb (Prod.mk.inj h).2
        simp [liftIPerm, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · have hne1 : (i', k) ≠ (i, a) := fun h => hi (Prod.mk.inj h).1
    have hne2 : (i', k) ≠ (i, b) := fun h => hi (Prod.mk.inj h).1
    simp [liftIPerm, hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

lemma sign_liftIPerm_cyc4 {m : ℕ} (i : Fin m) :
    Equiv.Perm.sign (liftIPerm i cyc4Perm) = -1 := by
  have hc : liftIPerm i cyc4Perm =
      (Equiv.swap (i, (0 : Fin 4)) (i, 3) * Equiv.swap (i, 0) (i, 2)) * Equiv.swap (i, 0) (i, 1) := by
    unfold cyc4Perm
    rw [map_mul, map_mul, liftIPerm_swap, liftIPerm_swap, liftIPerm_swap]
  rw [hc, map_mul, map_mul,
    Equiv.Perm.sign_swap (by intro h; have := (Prod.mk.inj h).2; revert this; decide),
    Equiv.Perm.sign_swap (by intro h; have := (Prod.mk.inj h).2; revert this; decide),
    Equiv.Perm.sign_swap (by intro h; have := (Prod.mk.inj h).2; revert this; decide)]
  decide

lemma list_prod_liftIPerm_apply {m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (σ : Equiv.Perm (Fin 4)) (p : Fin m × Fin 4) :
    ((l.map (fun i => liftIPerm i σ)).prod) p = if p.1 ∈ l then (p.1, σ p.2) else p := by
  induction l generalizing p with
  | nil => simp
  | cons i₀ tl ih =>
    obtain ⟨hnot, hnod⟩ := 𝓥.mp hl
    rw [𝓑, 𝓏, Equiv.Perm.mul_apply, ih hnod]
    rcases p with ⟨i', k⟩
    by_cases hmem : i' ∈ tl
    · have hne : i' ≠ i₀ := fun h => hnot (h ▸ hmem)
      simp [liftIPerm, hmem, hne]
    · by_cases hi₀ : i' = i₀
      · subst hi₀; simp [liftIPerm, hmem]
      · simp [liftIPerm, hmem, hi₀]

lemma sign_list_prod_liftIPerm_cyc4 {m : ℕ} (l : List (Fin m)) :
    Equiv.Perm.sign ((l.map (fun i => liftIPerm i cyc4Perm)).prod) = (-1 : ℤˣ) ^ l.length := by
  induction l with
  | nil => simp
  | cons i₀ tl ih =>
    rw [𝓑, 𝓏, map_mul, sign_liftIPerm_cyc4, ih, 𝓩, pow_succ']

lemma not_orderOf_eq_four_of_card_four_mul_odd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {m : ℕ} (hodd : Odd m) (hcard : 𝒜 S = 4 * m)
    (x : S) (hx4 : orderOf x = 4) : False := by
  classical
  let _ : Fintype S := 𝒞 S
  let H := Subgroup.zpowers x
  have hH_card : 𝒜 H = 4 := by rw [𝒯, hx4]
  have hH_idx : H.index = m := by
    have hm := H.index_mul_card
    rw [hH_card, hcard, mul_comm 4 m] at hm
    omega
  let Q := S ⧸ H
  let _ : Fintype Q := 𝒞 Q
  have hQ_card : 𝒠 Q = m := by
    rw [← 𝒝, ← Subgroup.index_eq_card, hH_idx]
  let eQ : Fin m ≃ Q := (𝓄 hQ_card).symm
  let β : Fin m × Fin 4 → S := fun ik => (eQ ik.1).out * x ^ ik.2.val
  have hβ_inj : 𝒡 β := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    dsimp [β] at heq
    have hmem_H : (eQ i₁).out⁻¹ * (eQ i₂).out ∈ H := by
      have h1 : (eQ i₁).out⁻¹ * (eQ i₂).out = x ^ k₁.val * (x ^ k₂.val)⁻¹ := by
        apply mul_left_cancel (a := (eQ i₁).out)
        calc (eQ i₁).out * ((eQ i₁).out⁻¹ * (eQ i₂).out) = (eQ i₂).out := by group
          _ = ((eQ i₂).out * x ^ k₂.val) * (x ^ k₂.val)⁻¹ := by group
          _ = ((eQ i₁).out * x ^ k₁.val) * (x ^ k₂.val)⁻¹ := by rw [heq]
          _ = (eQ i₁).out * (x ^ k₁.val * (x ^ k₂.val)⁻¹) := by group
      rw [h1]
      exact H.mul_mem (H.pow_mem (Subgroup.mem_zpowers x) k₁.val)
        (H.inv_mem (H.pow_mem (Subgroup.mem_zpowers x) k₂.val))
    have hq_eq : eQ i₁ = eQ i₂ := by
      rw [← QuotientGroup.out_eq' (eQ i₁), ← QuotientGroup.out_eq' (eQ i₂)]
      exact QuotientGroup.eq.mpr hmem_H
    have hi_eq : i₁ = i₂ := eQ.injective hq_eq
    subst hi_eq
    have hpow_eq : x ^ k₁.val = x ^ k₂.val := mul_left_cancel heq
    have hk_eq : k₁ = k₂ := by
      by_cases hle : k₁.val ≤ k₂.val
      · have hsub : x ^ (k₂.val - k₁.val) = 1 := by
          apply mul_left_cancel (a := x ^ k₁.val)
          rw [← pow_add, 𝒲 hle, hpow_eq, mul_one]
        have hdvd : 4 ∣ k₂.val - k₁.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hx4] at hd0
        exact Fin.ext (by have := 𝒧 hdvd (by omega); omega)
      · have hle' : k₂.val ≤ k₁.val := by omega
        have hsub : x ^ (k₁.val - k₂.val) = 1 := by
          apply mul_left_cancel (a := x ^ k₂.val)
          rw [← pow_add, 𝒲 hle', hpow_eq, mul_one]
        have hdvd : 4 ∣ k₁.val - k₂.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hx4] at hd0
        exact Fin.ext (by have := 𝒧 hdvd (by omega); omega)
    exact Prod.ext rfl hk_eq
  have hβ_bij : 𝒽 β :=
    (𝒢 β).mpr ⟨hβ_inj, by
      rw [𝓘, 𝒬, 𝒬, ← 𝒝, hcard, mul_comm]⟩
  let eβ : Fin m × Fin 4 ≃ S := Equiv.ofBijective β hβ_bij
  let τ : Equiv.Perm (Fin m × Fin 4) := ((𝓅 m).map (fun i => liftIPerm i cyc4Perm)).prod
  have hsign_τ_neg : Equiv.Perm.sign τ = -1 := by
    have hs := sign_list_prod_liftIPerm_cyc4 (𝓅 m)
    rw [𝓨] at hs
    exact hs.trans hodd.neg_one_pow
  have hx_pow4 : x ^ 4 = 1 := hx4 ▸ pow_orderOf_eq_one x
  have hconj_τ : eβ.permCongr τ = mulRightInvHom S x⁻¹ := by
    ext y
    obtain ⟨⟨i, k⟩, rfl⟩ := eβ.surjective y
    rw [Equiv.permCongr_apply, eβ.symm_apply_apply]
    have hτ_ap : τ (i, k) = (i, cyc4Perm k) := by
      have h1 := list_prod_liftIPerm_apply (𝓅 m) (𝓣 m) cyc4Perm (i, k)
      simpa [𝓧] using h1
    rw [hτ_ap, cyc4Perm_val]
    change (eQ i).out * x ^ ((k.val + 1) % 4) = ((eQ i).out * x ^ k.val) * (x⁻¹)⁻¹
    rw [inv_inv, mul_assoc, ← pow_succ]
    fin_cases k
    · rfl
    · rfl
    · rfl
    · dsimp; rw [hx_pow4, pow_zero]
  have hsign_τ_pos : Equiv.Perm.sign τ = 1 := by
    have h1 := Equiv.Perm.sign_permCongr eβ τ
    rw [hconj_τ, sign_mulRightInv_eq_one hnc x⁻¹] at h1
    exact h1.symm
  have hcontra : (-1 : ℤˣ) = 1 := hsign_τ_neg.symm.trans hsign_τ_pos
  revert hcontra; decide

lemma sylow_two_exp_two_of_card_four_mul_odd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {m : ℕ} (hodd : Odd m) (hcard : 𝒜 S = 4 * m) :
    haveI : Fact (𝒴 2) := ⟨by decide⟩
    ∀ (P : Sylow 2 S) (x : P), x ^ 2 = 1 := by
  have : Fact (𝒴 2) := ⟨by decide⟩
  intro P x
  have hm0 : 0 < m := by obtain ⟨k, rfl⟩ := hodd; omega
  have hnot2 : ¬ 2 ∣ m := fun hd => (𝒶.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hP_card : 𝒜 P = 4 :=
    sylow_card_of_eq_pow_mul 2 2 m (by decide) hm0 hnot2 hcard P
  have hdvd4 : orderOf x.1 ∣ 4 := by
    have hd : orderOf x ∣ 𝒜 P := orderOf_dvd_natCard x
    rw [hP_card, ← Subgroup.orderOf_coe x] at hd
    exact hd
  have hne4 : orderOf x.1 ≠ 4 :=
    not_orderOf_eq_four_of_card_four_mul_odd hnc hodd hcard x.1
  have hle4 : orderOf x.1 ≤ 4 := 𝒣 (by decide) hdvd4
  have hpos : 0 < orderOf x.1 := orderOf_pos x.1
  have h12 : orderOf x.1 = 1 ∨ orderOf x.1 = 2 := by
    set o := orderOf x.1; interval_cases o <;> omega
  apply Subtype.ext
  change x.1 ^ 2 = 1
  rcases h12 with h1 | h2
  · rw [orderOf_eq_one_iff.mp h1, one_pow]
  · calc x.1 ^ 2 = x.1 ^ orderOf x.1 := by rw [h2]
      _ = 1 := pow_orderOf_eq_one x.1

lemma all_involutions_conj_of_card_four_mul_odd {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {m : ℕ} (hodd : Odd m) (hcard : 𝒜 S = 4 * m)
    {u v : S} (hu : orderOf u = 2) (hv : orderOf v = 2) :
    ∃ g : S, g * u * g⁻¹ = v := by
  classical
  have : Fact (𝒴 2) := ⟨by decide⟩
  have hm0 : 0 < m := by obtain ⟨k, rfl⟩ := hodd; omega
  have hnot2 : ¬ 2 ∣ m := fun hd => (𝒶.mpr hodd) (even_iff_two_dvd.mpr hd)
  have hexp2 := sylow_two_exp_two_of_card_four_mul_odd hnc hodd hcard
  have hu_pg : IsPGroup 2 (Subgroup.zpowers u) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, 𝒯, hu])
  have hv_pg : IsPGroup 2 (Subgroup.zpowers v) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, 𝒯, hv])
  obtain ⟨Pu, hu_Pu⟩ := hu_pg.exists_le_sylow
  obtain ⟨Pv, hv_Pv⟩ := hv_pg.exists_le_sylow
  obtain ⟨g₀, rfl⟩ := MulAction.exists_smul_eq S Pu Pv
  set Q : Sylow 2 S := g₀ • Pu
  have hu'_mem : g₀ * u * g₀⁻¹ ∈ Q.toSubgroup := ⟨u, hu_Pu (Subgroup.mem_zpowers u), MulAut.conj_apply g₀ u⟩
  have hv_mem : v ∈ Q.toSubgroup := hv_Pv (Subgroup.mem_zpowers v)
  have hu'_ne1 : g₀ * u * g₀⁻¹ ≠ 1 := by
    intro h1
    have hu1 : u = 1 := by
      calc u = g₀⁻¹ * (g₀ * u * g₀⁻¹) * g₀ := by group
        _ = 1 := by rw [h1]; group
    rw [hu1, orderOf_one] at hu; omega
  have hv_ne1 : v ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hv; omega
  have hQ_card : 𝒜 Q = 4 := sylow_card_of_eq_pow_mul 2 2 m (by decide) hm0 hnot2 hcard Q
  have hQ_comm : IsMulCommutative Q.toSubgroup := ⟨⟨fun a b => by
    have ha : a.1 * a.1 = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 Q a)
    have hb : b.1 * b.1 = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 Q b)
    have hab : (a.1 * b.1) * (a.1 * b.1) = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 Q (a * b))
    have hainv : a.1⁻¹ = a.1 := inv_eq_of_mul_eq_one_right ha
    have hbinv : b.1⁻¹ = b.1 := inv_eq_of_mul_eq_one_right hb
    have habinv : (a.1 * b.1)⁻¹ = a.1 * b.1 := inv_eq_of_mul_eq_one_right hab
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← habinv, mul_inv_rev, hainv, hbinv]⟩⟩
  let NQ := Subgroup.normalizer (Q : Set S)
  let CQ := (Subgroup.centralizer (Q : Set S)).subgroupOf NQ
  have hnot_le : ¬ (NQ ≤ Subgroup.centralizer (Q : Set S)) :=
    fun hle => false_of_normalizer_le_centralizer hnc (by decide) Q (by rw [hQ_card]; decide) hle
  have hCQ_ne_top : CQ ≠ ⊤ := by
    intro htop
    apply hnot_le
    intro n hn
    have hmem : (⟨n, hn⟩ : NQ) ∈ CQ := htop ▸ Subgroup.mem_top _
    exact hmem
  let IQ := {x : Q.toSubgroup // x.1 ≠ 1}
  let _ : Fintype Q.toSubgroup := 𝒞 _
  let _ : Fintype IQ := 𝒞 _
  have hcard_IQ : 𝒠 IQ = 3 := by
    have hsum := 𝒤 (Equiv.sumCompl (fun x : Q.toSubgroup => x.1 = 1))
    have : Unique {x : Q.toSubgroup // x.1 = 1} :=
      ⟨⟨⟨⟨1, Q.toSubgroup.one_mem⟩, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (Subtype.ext ha)⟩
    rw [𝒪, 𝒼, ← 𝒝 (α := Q.toSubgroup),
      show 𝒜 Q.toSubgroup = 4 from hQ_card] at hsum
    change 1 + 𝒠 IQ = 4 at hsum
    omega
  let actNQ : NQ →* Equiv.Perm IQ :=
    { toFun := fun n =>
        { toFun := fun x => ⟨⟨n.1 * x.1.1 * n.1⁻¹, (Subgroup.mem_normalizer_iff.mp n.2 _).mp x.1.2⟩,
            fun h1 => x.2 (by
              have h1' : n.1 * x.1.1 * n.1⁻¹ = 1 := h1
              calc x.1.1 = n.1⁻¹ * (n.1 * x.1.1 * n.1⁻¹) * n.1 := by group
                _ = 1 := by rw [h1']; group)⟩
          invFun := fun x => ⟨⟨n.1⁻¹ * x.1.1 * n.1, by
              have hm := (Subgroup.mem_normalizer_iff.mp (NQ.inv_mem n.2) x.1.1).mp x.1.2
              simpa [inv_inv] using hm⟩,
            fun h1 => x.2 (by
              have h1' : n.1⁻¹ * x.1.1 * n.1 = 1 := h1
              calc x.1.1 = n.1 * (n.1⁻¹ * x.1.1 * n.1) * n.1⁻¹ := by group
                _ = 1 := by rw [h1']; group)⟩
          left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; dsimp; group
          right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; dsimp; group }
      map_one' := by ext x; dsimp; group
      map_mul' := fun a b => by ext x; dsimp; group }
  have hker_CQ : actNQ.ker = CQ := by
    ext n; constructor
    · intro hn
      refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
      by_cases hz1 : z = 1
      · subst hz1; group
      · have hfix := Equiv.congr_fun (MonoidHom.mem_ker.mp hn) ⟨⟨z, hz⟩, hz1⟩
        have heq : n.1 * z * n.1⁻¹ = z := congrArg (fun w : IQ => w.1.1) hfix
        calc z * n.1 = (n.1 * z * n.1⁻¹) * n.1 := by rw [heq]
          _ = n.1 * z := by group
    · intro hn
      apply MonoidHom.mem_ker.mpr
      ext x
      dsimp [actNQ]
      have hc : x.1.1 * n.1 = n.1 * x.1.1 := Subgroup.mem_centralizer_iff.mp hn x.1.1 x.1.2
      calc n.1 * x.1.1 * n.1⁻¹ = (x.1.1 * n.1) * n.1⁻¹ := by rw [hc]
        _ = x.1.1 := by group
  have hCQ_idx_dvd6 : CQ.index ∣ 6 := by
    rw [← hker_CQ, Subgroup.index_ker]
    have hd : 𝒜 actNQ.range ∣ 𝒜 (Equiv.Perm IQ) := actNQ.range.card_subgroup_dvd_card
    rwa [𝒝 (α := Equiv.Perm IQ), 𝒸, hcard_IQ] at hd
  have hQNQ_le_CQ : Q.toSubgroup.subgroupOf NQ ≤ CQ := by
    intro q hq
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    exact congrArg Subtype.val (hQ_comm.is_comm.comm ⟨z, hz⟩ ⟨q.1, hq⟩)
  have hCQ_idx_odd : Odd CQ.index := by
    have hdvd_idx : CQ.index ∣ (Q.toSubgroup.subgroupOf NQ).index :=
      Subgroup.index_dvd_of_le hQNQ_le_CQ
    have hQNQ_card : 𝒜 (Q.toSubgroup.subgroupOf NQ) = 4 :=
      (card_subgroupOf_eq Q.le_normalizer).trans hQ_card
    have hNQ_dvd : 𝒜 NQ ∣ 4 * m := hcard ▸ NQ.card_subgroup_dvd_card
    have hm_NQ := (Q.toSubgroup.subgroupOf NQ).index_mul_card
    rw [hQNQ_card] at hm_NQ
    have hidx_dvd_m : (Q.toSubgroup.subgroupOf NQ).index ∣ m := by
      rw [← hm_NQ] at hNQ_dvd
      rw [mul_comm _ 4] at hNQ_dvd
      exact (mul_dvd_mul_iff_left (by decide : 4 ≠ 0)).mp hNQ_dvd
    exact hodd.of_dvd_nat (dvd_trans hdvd_idx hidx_dvd_m)
  have hCQ_idx3 : CQ.index = 3 := by
    have hne1 : CQ.index ≠ 1 := fun h1 => hCQ_ne_top (Subgroup.index_eq_one.mp h1)
    have hle6 : CQ.index ≤ 6 := 𝒣 (by decide) hCQ_idx_dvd6
    have hod : CQ.index % 2 = 1 := 𝓓.mp hCQ_idx_odd
    set ci := CQ.index; interval_cases ci <;> omega
  obtain ⟨n₀, hn₀_not_CQ⟩ : ∃ n₀ : NQ, n₀ ∉ CQ := by
    by_contra! hall; exact hCQ_ne_top (eq_top_iff.mpr fun x _ => hall x)
  have hact_ne1 : actNQ n₀ ≠ 1 := fun h1 => hn₀_not_CQ (hker_CQ ▸ MonoidHom.mem_ker.mpr h1)
  have hord_act3 : orderOf (actNQ n₀) = 3 := by
    have hdvd3 : orderOf (actNQ n₀) ∣ 3 := by
      have hd : orderOf (⟨actNQ n₀, ⟨n₀, rfl⟩⟩ : actNQ.range) ∣ 𝒜 actNQ.range :=
        orderOf_dvd_natCard _
      have hrc : 𝒜 actNQ.range = 3 := by
        rw [← Subgroup.index_ker, hker_CQ, hCQ_idx3]
      rwa [hrc, ← Subgroup.orderOf_coe] at hd
    rcases (by decide : 𝒴 3).eq_one_or_self_of_dvd _ hdvd3 with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hact_ne1
    · exact h3
  let i_u : IQ := ⟨⟨g₀ * u * g₀⁻¹, hu'_mem⟩, hu'_ne1⟩
  let i_v : IQ := ⟨⟨v, hv_mem⟩, hv_ne1⟩
  have hno_fix : ∀ x : IQ, actNQ n₀ x ≠ x := by
    intro x hfix
    let Rest := {y : IQ // y ≠ x}
    let _ : Fintype Rest := 𝒞 _
    have hRest_card : 𝒠 Rest = 2 := by
      have hs := 𝒤 (Equiv.sumCompl (fun y : IQ => y = x))
      have : Unique {y : IQ // y = x} := ⟨⟨⟨x, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
      rw [𝒪, 𝒼, hcard_IQ] at hs
      change 1 + 𝒠 Rest = 3 at hs; omega
    let σR : Equiv.Perm Rest :=
      { toFun := fun y => ⟨actNQ n₀ y.1, fun h => y.2 ((actNQ n₀).injective (h.trans hfix.symm))⟩
        invFun := fun y => ⟨(actNQ n₀).symm y.1, fun h => y.2 (by
          have h2 := congrArg (actNQ n₀) h
          rw [Equiv.apply_symm_apply, hfix] at h2
          exact h2)⟩
        left_inv := fun y => Subtype.ext ((actNQ n₀).symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext ((actNQ n₀).apply_symm_apply y.1) }
    have hσR_sq : σR ^ 2 = 1 := by
      have hd : σR ^ 𝒠 (Equiv.Perm Rest) = 1 := pow_card_eq_one
      rwa [𝒸, hRest_card] at hd
    have hsq1 : (actNQ n₀) ^ 2 = 1 := by
      ext y
      by_cases hyx : y = x
      · subst hyx; simp [sq, hfix]
      · have h : ((σR ^ 2) ⟨y, hyx⟩).1 = ((1 : Equiv.Perm Rest) ⟨y, hyx⟩).1 :=
          congrArg (fun p : Equiv.Perm Rest => (p ⟨y, hyx⟩).1) hσR_sq
        have h' : (actNQ n₀) ((actNQ n₀) y) = y := by simpa [sq, σR] using h
        simpa [sq] using congrArg (fun z : IQ => z.1.1) h'
    have hd2 : 3 ∣ 2 := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsq1; rwa [hord_act3] at hd0
    omega
  have hact3_one : (actNQ n₀) ^ 3 = 1 := hord_act3 ▸ pow_orderOf_eq_one (actNQ n₀)
  let orbFun : Fin 3 → IQ := fun k => ((actNQ n₀) ^ k.val) i_u
  have horb_inj : 𝒡 orbFun := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab.symm (by simpa [orbFun] using hno_fix i_u)
    · exfalso
      have h1 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = (actNQ n₀) i_u := congrArg (actNQ n₀) hab.symm
      have h3 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = ((actNQ n₀) ^ 3) i_u := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply]
      rw [h3, hact3_one] at h1
      exact hno_fix i_u h1.symm
    · exact absurd hab (by simpa [orbFun] using hno_fix i_u)
    · rfl
    · exfalso
      have h1 : ((actNQ n₀) ^ 2) i_u = (actNQ n₀) ((actNQ n₀) i_u) := by
        rw [sq, Equiv.Perm.mul_apply]
      exact hno_fix ((actNQ n₀) i_u) (h1.symm.trans hab.symm)
    · exfalso
      have h1 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = (actNQ n₀) i_u := congrArg (actNQ n₀) hab
      have h3 : (actNQ n₀) (((actNQ n₀) ^ 2) i_u) = ((actNQ n₀) ^ 3) i_u := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply]
      rw [h3, hact3_one] at h1
      exact hno_fix i_u h1.symm
    · exfalso
      have h1 : ((actNQ n₀) ^ 2) i_u = (actNQ n₀) ((actNQ n₀) i_u) := by
        rw [sq, Equiv.Perm.mul_apply]
      exact hno_fix ((actNQ n₀) i_u) (h1.symm.trans hab)
    · rfl
  have horb_surj : 𝓇 orbFun :=
    ((𝒢 orbFun).mpr
      ⟨horb_inj, by rw [𝒬, hcard_IQ]⟩).2
  obtain ⟨k, hk⟩ := horb_surj i_v
  refine ⟨(n₀.1 ^ k.val) * g₀, ?_⟩
  have hact_pow : ∀ r : ℕ, ((actNQ n₀ ^ r) i_u).1.1 = (n₀.1 ^ r) * (g₀ * u * g₀⁻¹) * (n₀.1 ^ r)⁻¹ := by
    intro r
    induction r with
    | zero => simp; rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change n₀.1 * ((actNQ n₀ ^ r) i_u).1.1 * n₀.1⁻¹ = _
      rw [ih, pow_succ']; group
  have hv_eq := (hact_pow k.val).symm.trans (congrArg (fun z : IQ => z.1.1) hk)
  calc (n₀.1 ^ k.val * g₀) * u * (n₀.1 ^ k.val * g₀)⁻¹
      = (n₀.1 ^ k.val) * (g₀ * u * g₀⁻¹) * (n₀.1 ^ k.val)⁻¹ := by group
    _ = v := hv_eq

lemma odd_prime_dvd_cent_inv_of_odd_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {q u : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hu_odd : Odd u) (hqu : ¬ q ∣ u)
    (hcard : 𝒜 S = 4 * (q * u))
    (hnq_odd : haveI : Fact q.Prime := ⟨hq⟩; Odd (𝒜 (Sylow q S)))
    {t₀ : S} (ht₀ : orderOf t₀ = 2) :
    q ∣ 𝒜 (Subgroup.centralizer ({t₀} : Set S)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (𝒴 2) := ⟨by decide⟩
  have hm_odd : Odd (q * u) := hq_odd.mul hu_odd
  have hexp2 := sylow_two_exp_two_of_card_four_mul_odd hnc hm_odd hcard
  let Pq : Sylow q S := Classical.arbitrary _
  have hu0 : 0 < u := by obtain ⟨k, hk⟩ := hu_odd; omega
  have hq_ge3 : 3 ≤ q := by
    have h2 := hq.two_le
    have hmod := 𝓓.mp hq_odd
    omega
  have hnot_q_4u : ¬ q ∣ 4 * u := by
    intro hd
    rcases hq.dvd_mul.mp hd with hq4 | hqu'
    · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4)
      have hle2 := 𝒣 (by decide) hq2
      omega
    · exact hqu hqu'
  have hPq_card : 𝒜 Pq = q := by
    have hc : 𝒜 S = q ^ 1 * (4 * u) := by rw [pow_one, hcard]; ring
    simpa using sylow_card_of_eq_pow_mul q 1 (4 * u) hq (by omega) hnot_q_4u hc Pq
  let Nq := Subgroup.normalizer (Pq : Set S)
  have hNq_idx : Nq.index = 𝒜 (Sylow q S) := (Sylow.card_eq_index_normalizer Pq).symm
  have h4_dvd_Nq : 4 ∣ 𝒜 Nq := by
    have hm := Nq.index_mul_card
    rw [hcard, hNq_idx] at hm
    have hcop : 𝓂 4 (𝒜 (Sylow q S)) := by
      have hcop2 : 𝓂 2 (𝒜 (Sylow q S)) :=
        𝓆.coprime_iff_not_dvd.mpr fun hd =>
          (𝒶.mpr hnq_odd) (even_iff_two_dvd.mpr hd)
      simpa using hcop2.pow_left 2
    exact hcop.dvd_of_dvd_mul_left ⟨q * u, hm⟩
  let R : Sylow 2 Nq := Classical.arbitrary _
  obtain ⟨P2, hR_le_P2⟩ := (R.isPGroup'.map Nq.subtype).exists_le_sylow
  have hnot2_qu : ¬ 2 ∣ q * u := fun hd => (𝒶.mpr hm_odd) (even_iff_two_dvd.mpr hd)
  have hP2_card : 𝒜 P2 = 4 :=
    sylow_card_of_eq_pow_mul 2 2 (q * u) (by decide) (𝓋 hq.pos hu0) hnot2_qu hcard P2
  have hR_le4 : 𝒜 R ≤ 4 := by
    have hcm : 𝒜 (R.toSubgroup.map Nq.subtype) = 𝒜 R.toSubgroup :=
      Subgroup.card_map_of_injective Nq.subtype_injective
    calc 𝒜 R = 𝒜 R.toSubgroup := rfl
      _ = 𝒜 (R.toSubgroup.map Nq.subtype) := hcm.symm
      _ ≤ 𝒜 P2.toSubgroup := Subgroup.card_le_of_le hR_le_P2
      _ = 4 := hP2_card
  have h4_dvd_R : 4 ∣ 𝒜 R := by
    rw [R.card_eq_multiplicity]
    have h2_le_fac : 2 ≤ (𝒜 Nq).factorization 2 :=
      (𝒴.pow_dvd_iff_le_factorization 𝓆 (𝒨 (α := Nq)).ne').mp
        (show 2 ^ 2 ∣ 𝒜 Nq from h4_dvd_Nq)
    exact (show 4 = 2 ^ 2 by rfl) ▸ 𝓎 2 h2_le_fac
  have hR_card4 : 𝒜 R = 4 := le_antisymm hR_le4 (𝒣 𝒨 h4_dvd_R)
  have hR_exp2 : ∀ r : R, r.1.1 ^ 2 = 1 := fun r => by
    let p2_el : P2 := ⟨r.1.1, hR_le_P2 ⟨r.1, r.2, rfl⟩⟩
    exact congrArg Subtype.val (hexp2 P2 p2_el)
  obtain ⟨y₀, hy₀_gen⟩ := (isCyclic_of_prime_card hPq_card).exists_generator
  let y : S := y₀.1
  have hzpow_y : Subgroup.zpowers y = Pq.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr y₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hy₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_y : orderOf y = q := by rw [← 𝒯, hzpow_y]; exact hPq_card
  have hy_powq : y ^ q = 1 := by
    calc y ^ q = y ^ orderOf y := by rw [hord_y]
      _ = 1 := pow_orderOf_eq_one y
  have hr_act : ∀ r : R, r.1.1 * y * r.1.1⁻¹ = y ∨ r.1.1 * y * r.1.1⁻¹ = y⁻¹ := by
    intro r
    have hry_Pq : r.1.1 * y * r.1.1⁻¹ ∈ Pq.toSubgroup :=
      (Subgroup.mem_normalizer_iff.mp r.1.2 y).mp y₀.2
    let _ : Fintype Pq.toSubgroup := 𝒞 _
    let powQ (i : Fin q) : Pq.toSubgroup := ⟨y ^ i.val, Pq.toSubgroup.pow_mem y₀.2 i.val⟩
    have hpowQ_inj : 𝒡 powQ := by
      intro i j hij
      have heq : y ^ i.val = y ^ j.val := congrArg Subtype.val hij
      by_cases hle : i.val ≤ j.val
      · have hsub : y ^ (j.val - i.val) = 1 := by
          apply mul_left_cancel (a := y ^ i.val)
          rw [← pow_add, 𝒲 hle, heq, mul_one]
        have hd : q ∣ j.val - i.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_y] at hd0
        exact Fin.ext (by have := 𝒧 hd (by omega); omega)
      · have hle' : j.val ≤ i.val := by omega
        have hsub : y ^ (i.val - j.val) = 1 := by
          apply mul_left_cancel (a := y ^ j.val)
          rw [← pow_add, 𝒲 hle', heq, mul_one]
        have hd : q ∣ i.val - j.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_y] at hd0
        exact Fin.ext (by have := 𝒧 hd (by omega); omega)
    have hpowQ_surj : 𝓇 powQ :=
      ((𝒢 powQ).mpr
        ⟨hpowQ_inj, by rw [𝒬, ← 𝒝,
          show 𝒜 Pq.toSubgroup = q from hPq_card]⟩).2
    obtain ⟨k, hk⟩ := hpowQ_surj ⟨r.1.1 * y * r.1.1⁻¹, hry_Pq⟩
    have hk_eq : r.1.1 * y * r.1.1⁻¹ = y ^ k.val := (congrArg Subtype.val hk).symm
    have hstep_pow : ∀ a : ℕ, r.1.1 * y ^ a * r.1.1⁻¹ = (y ^ k.val) ^ a := fun a => by
      induction a with
      | zero => simp
      | succ a ih =>
        calc r.1.1 * y ^ (a + 1) * r.1.1⁻¹ = (r.1.1 * y ^ a * r.1.1⁻¹) * (r.1.1 * y * r.1.1⁻¹) := by group
          _ = (y ^ k.val) ^ a * y ^ k.val := by rw [ih, hk_eq]
          _ = (y ^ k.val) ^ (a + 1) := (pow_succ _ _).symm
    have hy_k2 : y ^ (k.val * k.val) = y := by
      have hr2 : r.1.1 * r.1.1 = 1 := by simpa [sq] using hR_exp2 r
      calc y ^ (k.val * k.val) = (y ^ k.val) ^ k.val := pow_mul y k.val k.val
        _ = r.1.1 * y ^ k.val * r.1.1⁻¹ := (hstep_pow k.val).symm
        _ = r.1.1 * (r.1.1 * y * r.1.1⁻¹) * r.1.1⁻¹ := by rw [← hk_eq]
        _ = (r.1.1 * r.1.1) * y * (r.1.1 * r.1.1)⁻¹ := by group
        _ = y := by rw [hr2]; group
    let kv : ℕ := k.val
    have hkv_lt : kv < q := k.isLt
    have hkv_pos : 1 ≤ kv := by
      by_contra hk0
      have hz : k.val = 0 := by omega
      rw [hz, mul_zero, pow_zero] at hy_k2
      rw [← hy_k2, orderOf_one] at hord_y; omega
    have hqdvd_sub : q ∣ kv * kv - 1 := by
      have hsub : y ^ (kv * kv - 1) = 1 := by
        apply mul_left_cancel (a := y)
        have hge1 : 1 ≤ kv * kv := 𝓋 hkv_pos hkv_pos
        calc y * y ^ (kv * kv - 1) = y ^ (1 + (kv * kv - 1)) := by rw [pow_add, pow_one]
          _ = y ^ (kv * kv) := by rw [𝒲 hge1]
          _ = y * 1 := by rw [hy_k2, mul_one]
      have hd0 := orderOf_dvd_of_pow_eq_one hsub
      rwa [hord_y] at hd0
    have hmul_fac : kv * kv - 1 = (kv - 1) * (kv + 1) := by
      obtain ⟨k', hk'⟩ : ∃ k', kv = k' + 1 := ⟨kv - 1, by omega⟩
      rw [hk']
      have hs : (k' + 1) * (k' + 1) = k' * (k' + 2) + 1 := by ring
      rw [hs, 𝒩, 𝒩]
    rw [hmul_fac] at hqdvd_sub
    rcases hq.dvd_mul.mp hqdvd_sub with hd1 | hd2
    · have hk1 : kv = 1 := by
        have := 𝒧 hd1 (by omega); omega
      left; rw [hk_eq, show k.val = 1 from hk1, pow_one]
    · have hk_q1 : kv = q - 1 := by
        obtain ⟨c, hc⟩ := hd2
        have hc_pos : 1 ≤ c := by
          by_contra hc0; have hz : c = 0 := by omega
          rw [hz, mul_zero] at hc; omega
        have hc_lt2 : c < 2 := by
          by_contra hge2
          have h2q : q * 2 ≤ q * c := Nat.mul_le_mul_left q (by omega)
          omega
        have hc1 : c = 1 := by omega
        rw [hc1, mul_one] at hc
        omega
      right; rw [hk_eq, show k.val = q - 1 from hk_q1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, 𝓌 (by omega), hy_powq]
  let IR := {r : R.toSubgroup // r.1.1 ≠ 1}
  let _ : Fintype R.toSubgroup := 𝒞 R.toSubgroup
  let _ : Fintype IR := 𝒞 _
  have hIR_card : 𝒠 IR = 3 := by
    have hs := 𝒤 (Equiv.sumCompl (fun r : R.toSubgroup => r.1.1 = 1))
    have : Unique {r : R.toSubgroup // r.1.1 = 1} :=
      ⟨⟨⟨1, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (Subtype.ext (Subtype.ext ha))⟩
    rw [𝒪, 𝒼, ← 𝒝 (α := R.toSubgroup),
      show 𝒜 R.toSubgroup = 4 from hR_card4] at hs
    change 1 + 𝒠 IR = 4 at hs; omega
  have : Nontrivial IR := 𝓖.mp (by omega)
  obtain ⟨r₁, r₂, hr12_ne⟩ := exists_pair_ne IR
  obtain ⟨w, hw_ne1, hwy⟩ : ∃ w : R, w.1.1 ≠ 1 ∧ w.1.1 * y * w.1.1⁻¹ = y := by
    rcases hr_act r₁.1 with h1 | h1_inv
    · exact ⟨r₁.1, r₁.2, h1⟩
    · rcases hr_act r₂.1 with h2 | h2_inv
      · exact ⟨r₂.1, r₂.2, h2⟩
      · refine ⟨r₁.1 * r₂.1, ?_, ?_⟩
        · intro hprod1
          apply hr12_ne
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          let s1 : S := r₁.1.1.1
          let s2 : S := r₂.1.1.1
          have hs_prod : s1 * s2 = 1 := hprod1
          have hs1_sq : s1 * s1 = 1 := by simpa [sq] using hR_exp2 r₁.1
          change s1 = s2
          calc s1 = s1 * (s1 * s2) := by rw [hs_prod, mul_one]
            _ = (s1 * s1) * s2 := by group
            _ = s2 := by rw [hs1_sq, one_mul]
        · let s1 : S := r₁.1.1.1
          let s2 : S := r₂.1.1.1
          have hs1 : s1 * y * s1⁻¹ = y⁻¹ := h1_inv
          have hs2 : s2 * y * s2⁻¹ = y⁻¹ := h2_inv
          change (s1 * s2) * y * (s1 * s2)⁻¹ = y
          calc (s1 * s2) * y * (s1 * s2)⁻¹ = s1 * (s2 * y * s2⁻¹) * s1⁻¹ := by group
            _ = s1 * y⁻¹ * s1⁻¹ := by rw [hs2]
            _ = (s1 * y * s1⁻¹)⁻¹ := by group
            _ = (y⁻¹)⁻¹ := by rw [hs1]
            _ = y := inv_inv y
  have hw_ord2 : orderOf w.1.1 = 2 := by
    have hd2 : orderOf w.1.1 ∣ 2 := orderOf_dvd_of_pow_eq_one (hR_exp2 w)
    rcases 𝓆.eq_one_or_self_of_dvd _ hd2 with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hw_ne1
    · exact h2
  let ws : S := w.1.1
  have hy_cw : y ∈ Subgroup.centralizer ({ws} : Set S) := by
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    have hzw : z = ws := hz
    rw [hzw]
    calc ws * y = (ws * y * ws⁻¹) * ws := by group
      _ = y * ws := by rw [hwy]
  have hPq_le_cw : Pq.toSubgroup ≤ Subgroup.centralizer ({ws} : Set S) := by
    rw [← hzpow_y, Subgroup.zpowers_le]
    exact hy_cw
  have hq_dvd_cw : q ∣ 𝒜 (Subgroup.centralizer ({ws} : Set S)) :=
    hPq_card ▸ card_dvd_of_le hPq_le_cw
  obtain ⟨g, hgw⟩ := all_involutions_conj_of_card_four_mul_odd hnc hm_odd hcard hw_ord2 ht₀
  have hcard_eq : 𝒜 (Subgroup.centralizer ({ws} : Set S)) = 𝒜 (Subgroup.centralizer ({t₀} : Set S)) := by
    refine 𝒱
      { toFun := fun x => ⟨g * x.1 * g⁻¹, Subgroup.mem_centralizer_iff.mpr fun z hz => by
          have hzt : z = t₀ := hz
          rw [hzt, ← hgw]
          have hwx : ws * x.1 = x.1 * ws := Subgroup.mem_centralizer_iff.mp x.2 ws rfl
          calc (g * ws * g⁻¹) * (g * x.1 * g⁻¹) = g * (ws * x.1) * g⁻¹ := by group
            _ = g * (x.1 * ws) * g⁻¹ := by rw [hwx]
            _ = (g * x.1 * g⁻¹) * (g * ws * g⁻¹) := by group⟩
        invFun := fun x => ⟨g⁻¹ * x.1 * g, Subgroup.mem_centralizer_iff.mpr fun z hz => by
          have hzw : z = ws := hz
          rw [hzw]
          have htx : t₀ * x.1 = x.1 * t₀ := Subgroup.mem_centralizer_iff.mp x.2 t₀ rfl
          have hw_eq : ws = g⁻¹ * t₀ * g := by change w.1.1 = _; rw [← hgw]; group
          calc ws * (g⁻¹ * x.1 * g) = (g⁻¹ * t₀ * g) * (g⁻¹ * x.1 * g) := by rw [← hw_eq]
            _ = g⁻¹ * (t₀ * x.1) * g := by group
            _ = g⁻¹ * (x.1 * t₀) * g := by rw [htx]
            _ = (g⁻¹ * x.1 * g) * (g⁻¹ * t₀ * g) := by group
            _ = (g⁻¹ * x.1 * g) * ws := by rw [← hw_eq]⟩
        left_inv := fun x => by apply Subtype.ext; dsimp; group
        right_inv := fun x => by apply Subtype.ext; dsimp; group }
  rwa [← hcard_eq]

lemma not_simple_card_420 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : 𝒜 S = 420) : False := by
  classical
  have : Fact (𝒴 7) := ⟨by decide⟩
  have : Fact (𝒴 5) := ⟨by decide⟩
  have : Fact (𝒴 2) := ⟨by decide⟩
  let _ : Fintype S := 𝒞 S
  have h2_S : 2 ∣ 𝒠 S := by rw [← 𝒝, hcard]; decide
  obtain ⟨t₀, ht₀⟩ := exists_prime_orderOf_dvd_card 2 h2_S
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  have h7_ge2 : 2 ≤ 𝒜 (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P7 : Sylow 7 S := Classical.arbitrary _
  have hP7_card : 𝒜 P7 = 7 :=
    sylow_card_of_eq_pow_mul 7 1 60 (by decide) (by decide) (by decide) hcard P7
  have hP7_idx : P7.toSubgroup.index = 60 := by
    have hm := P7.toSubgroup.index_mul_card
    change P7.toSubgroup.index * 𝒜 P7 = 𝒜 S at hm
    rw [hP7_card, hcard] at hm; omega
  have hn7_dvd : 𝒜 (Sylow 7 S) ∣ 60 := hP7_idx ▸ Sylow.card_dvd_index P7
  have hn7_mod : 𝒜 (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
  have hn7_eq15 : 𝒜 (Sylow 7 S) = 15 := by
    have hle := 𝒣 (by decide) hn7_dvd
    set d7 := 𝒜 (Sylow 7 S); interval_cases d7 <;> omega
  have h7_cent : 7 ∣ 𝒜 (Subgroup.centralizer ({t₀} : Set S)) :=
    odd_prime_dvd_cent_inv_of_odd_sylow (u := 15) hnc (by decide) (by decide) (by decide) (by decide)
      (by omega) (by rw [hn7_eq15]; decide) ht₀
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h5_ge2 : 2 ≤ 𝒜 (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have hP5_card : 𝒜 P5 = 5 :=
    sylow_card_of_eq_pow_mul 5 1 84 (by decide) (by decide) (by decide) hcard P5
  have hP5_idx : P5.toSubgroup.index = 84 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * 𝒜 P5 = 𝒜 S at hm
    rw [hP5_card, hcard] at hm; omega
  have hn5_dvd : 𝒜 (Sylow 5 S) ∣ 84 := hP5_idx ▸ Sylow.card_dvd_index P5
  have hn5_mod : 𝒜 (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5_cases : 𝒜 (Sylow 5 S) = 6 ∨ 𝒜 (Sylow 5 S) = 21 := by
    have hle := 𝒣 (by decide) hn5_dvd
    set d5 := 𝒜 (Sylow 5 S); interval_cases d5 <;> omega
  have hn5_eq21 : 𝒜 (Sylow 5 S) = 21 := hn5_cases.resolve_left fun h6 => by
    let N5 := Subgroup.normalizer (P5 : Set S)
    have hidx6 : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans h6
    have hne : N5 ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hidx6; omega
    have hf := two_mul_card_dvd_index_factorial hnc N5 hne
    rw [hcard, hidx6] at hf; revert hf; decide
  have h5_cent : 5 ∣ 𝒜 (Subgroup.centralizer ({t₀} : Set S)) :=
    odd_prime_dvd_cent_inv_of_odd_sylow (u := 21) hnc (by decide) (by decide) (by decide) (by decide)
      (by omega) (by rw [hn5_eq21]; decide) ht₀
  have ht0_pg : IsPGroup 2 (Subgroup.zpowers t₀) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one, 𝒯, ht₀])
  obtain ⟨P2, ht0_P2⟩ := ht0_pg.exists_le_sylow
  have hP2_card : 𝒜 P2 = 4 :=
    sylow_card_of_eq_pow_mul 2 2 105 (by decide) (by decide) (by decide) hcard P2
  have hexp2 := sylow_two_exp_two_of_card_four_mul_odd (m := 105) hnc (by decide) hcard
  have hP2_le_cent : P2.toSubgroup ≤ Subgroup.centralizer ({t₀} : Set S) := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    have hzt : z = t₀ := hz
    rw [hzt]
    have ht_mem : t₀ ∈ P2.toSubgroup := ht0_P2 (Subgroup.mem_zpowers t₀)
    have hx2 : x * x = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 P2 ⟨x, hx⟩)
    have hz2 : t₀ * t₀ = 1 := by simpa [sq] using congrArg Subtype.val (hexp2 P2 ⟨t₀, ht_mem⟩)
    have hzx2 : (t₀ * x) * (t₀ * x) = 1 :=
      by simpa [sq] using congrArg Subtype.val (hexp2 P2 ⟨t₀ * x, P2.toSubgroup.mul_mem ht_mem hx⟩)
    have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
    have hzinv : t₀⁻¹ = t₀ := inv_eq_of_mul_eq_one_right hz2
    have hzxinv : (t₀ * x)⁻¹ = t₀ * x := inv_eq_of_mul_eq_one_right hzx2
    rw [← hzxinv, mul_inv_rev, hxinv, hzinv]
  have h4_cent : 4 ∣ 𝒜 (Subgroup.centralizer ({t₀} : Set S)) :=
    hP2_card ▸ card_dvd_of_le hP2_le_cent
  let C0 := Subgroup.centralizer ({t₀} : Set S)
  have h140_cent : 140 ∣ 𝒜 C0 := by
    have h20 : 20 ∣ 𝒜 C0 :=
      (by decide : 𝓂 4 5).mul_dvd_of_dvd_of_dvd h4_cent h5_cent
    exact (by decide : 𝓂 20 7).mul_dvd_of_dvd_of_dvd h20 h7_cent
  have hC0_ne_top : C0 ≠ ⊤ := by
    intro htop
    have ht0_center : t₀ ∈ Subgroup.center S := by
      refine Subgroup.mem_center_iff.mpr fun g => ?_
      have hg : g ∈ C0 := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_iff.mp hg t₀ rfl).symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hbot | hctop
    · have ht1 : t₀ = 1 := Subgroup.mem_bot.mp (hbot ▸ ht0_center)
      rw [ht1, orderOf_one] at ht₀; omega
    · apply hnc; refine ⟨⟨fun a b => Subgroup.mem_center_iff.mp (hctop ▸ Subgroup.mem_top b) a⟩⟩
  have hC0_ge140 : 140 ≤ 𝒜 C0 := 𝒣 𝒨 h140_cent
  have hC0_idx_le3 : C0.index ≤ 3 := by
    have hm := C0.index_mul_card
    rw [hcard] at hm
    by_contra hgt3
    have hge4 : 4 ≤ C0.index := by omega
    have h560 : 4 * 140 ≤ C0.index * 𝒜 C0 := 𝓐 hge4 hC0_ge140
    omega
  have hC0_idx_ge2 : 2 ≤ C0.index := by
    have hne1 : C0.index ≠ 1 := fun h1 => hC0_ne_top (Subgroup.index_eq_one.mp h1)
    have hpos : 0 < C0.index := by
      by_contra h0; have hz : C0.index = 0 := by omega
      have hm := C0.index_mul_card; rw [hz, zero_mul, hcard] at hm; omega
    omega
  have hf := two_mul_card_dvd_index_factorial hnc C0 hC0_ne_top
  rw [hcard] at hf
  set ci := C0.index
  interval_cases ci
  · revert hf; decide
  · revert hf; decide


set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_q_0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (q : ℕ) (hq_lo : 91 ≤ q) (hq_hi : q ≤ 102)
    (hcard : 𝒜 S = 4 * q) : False := by
  interval_cases q
  · exact kill_no_sylow hnc 7 1 52 7 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 23 1 16 4 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 31 1 12 3 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 47 1 8 2 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 2 2 95 9 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 2 7 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 97 1 4 2 97 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 7 2 8 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 11 1 36 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_coprime_aut hnc 5 2 16 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 101 1 4 2 101 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 17 1 24 4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_q_1 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (q : ℕ) (hq_lo : 103 ≤ q) (hq_hi : q ≤ 114)
    (hcard : 𝒜 S = 4 * q) : False := by
  interval_cases q
  · exact kill_no_sylow hnc 103 1 4 2 103 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 13 1 32 5 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_420 hnc (by omega)
  · exact kill_no_sylow hnc 53 1 8 2 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 107 1 4 2 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_frobenius_sq hnc 3 3 16 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 109 1 4 2 109 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 11 1 40 6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 37 1 12 3 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 2 6 7 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 113 1 4 2 113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 19 1 24 4 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma kill_q_2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (q : ℕ) (hq_lo : 115 ≤ q) (hq_hi : q ≤ 125)
    (hcard : 𝒜 S = 4 * q) : False := by
  interval_cases q
  · exact kill_no_sylow hnc 23 1 20 4 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 29 1 16 4 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 13 1 36 6 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 59 1 8 2 59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 17 1 28 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_frobenius_sq hnc 2 5 15 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 11 2 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 61 1 8 2 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 41 1 12 3 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 31 1 16 4 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact kill_no_sylow hnc 5 3 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)

theorem no_simple_between_360_and_504 (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd4 : 4 ∣ 𝒜 S)
    (hgt360 : 360 < 𝒜 S) (hlt504 : 𝒜 S < 504) : False := by
  obtain ⟨q, hq⟩ := hdvd4
  by_cases h1 : q ≤ 102
  · exact kill_q_0 hnc q (by omega) h1 hq
  · by_cases h2 : q ≤ 114
    · exact kill_q_1 hnc q (by omega) h2 hq
    · exact kill_q_2 hnc q (by omega) (by omega) hq

end OMA.EvenSimple364To500
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.lean (via LTS Wiki)

/-
# Uniqueness of the Finite Nonabelian Simple Group of Order `504`

Proves `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2`:
any two finite nonabelian simple groups of order `504` are isomorphic (to `PSL₂(8)`).

## Proof structure
1. **Explicit target subgroup `G504 ≤ Equiv.Perm (Option (Fin 3 → ZMod 2))`**: generated by the
   three explicit permutations `ePerm` (translation by `(1, 0, 0)`), `tPerm` (multiplication by a
   root of `X³ + X + 1` in `𝔽₈×`), and `wPerm` (inversion on `P¹(𝔽₈)`).
2. **No proper subgroup of index `≤ 8`**:
   - Simple nonabelian `G` of order `504` embeds into `alternatingGroup (G ⧸ H)`, forcing
     `1008 ∣ H.index!`, hence `7 ≤ H.index`.
   - Index `7` is ruled out by acting `A₇` on `A₇ ⧸ G` (size `5`): every `7`-cycle in `A₇` has
     order `7` coprime to `5! = 120`, so all `720` conjugates of the standard `7`-cycle in `S₇`
     lie in `G`, contradicting `|G| = 504 < 720`.
   - Index `8` (`|H| = 63`) is ruled out: `H` has a unique Sylow `7`-subgroup `Q = ⟨g⟩` with
     `N_G(Q) = H`; conjugation `H →* MulAut Q` has kernel containing an element `x` of order `3`
     commuting with `g`; on `G ⧸ H` (size `8`), `g` fixes only `1H` and acts as a `7`-cycle on
     the rest, forcing `x = g^r`, contradiction.
3. **Sylow numbers and trivial intersections**:
   - `n₇ = 36` (`|N_G(P₇)| = 14`, `216` elements of order `7`).
   - `n₃ = 28` (`|N_G(P₃)| = 18`). If two distinct Sylow `3`-subgroups met nontrivially in `x`,
     then `|C_G(x)| = |N_G(⟨x⟩)| = 36`, an involution `τ ∈ N_G(P) \ C_G(x)` decomposes `P ≅ C₃²`
     into `⟨z⟩` (fixed by `τ`) and `⟨w⟩` (inverted by `τ`), yielding `28 · 6 = 168` elements of
     order `6`, `28 · 4 = 112` unique-Sylow order-`3` elements, `14` conjugates of `x`, `216`
     elements of order `7`, and `1`, totaling `511 > 504`. Hence distinct Sylow `3`-subgroups are
     disjoint (`224` non-identity `3`-elements), leaving exactly `63` remaining non-identity
     elements `R`.
   - Counting elements of order `14` (`216 > 63`), order `6` (`≥ 168 > 63`), and order `21`
     (`3 ∤ 14`) shows every element of `R` is a `2`-element and every involution centralizer has
     order dividing `8`. Thus all `63` elements of `R` form a single conjugacy class of
     involutions, every Sylow `2`-subgroup is elementary abelian of order `8` equal to `C_G(x)`
     for each of its involutions, distinct Sylow `2`-subgroups are disjoint, `n₂ = 9`, and
     `|N_G(P₂)| = 56`.
4. **Canonical identification with `G504`**:
   - `G` acts faithfully and sharply `3`-transitively on `Sylow 2 G` (`9` points).
   - Choosing `P₀ ≠ P₁`, `t ∈ N_G(P₀) ∩ N_G(P₁)` of order `7`, and `e ∈ P₀ \ {1}` (replacing
     `(t, e)` by `(t⁻¹, t³ e t⁻³)` if needed) yields `t³ e t⁻³ = e · (t e t⁻¹)`.
   - Identifying `Sylow 2 G` with `Option (Fin 3 → ZMod 2)` sends `e ↦ ePerm`, `t ↦ tPerm`, and
     the unique involution `w` swapping `P₀ ↔ P₁` and fixing `e • P₁` satisfies `w t w⁻¹ = t⁻¹`,
     hence maps to `wPerm`. Since `⟨e, t, w⟩` strictly contains `N_G(P₀)` of index `9`, it equals
     `G`, giving `G ≃* G504`.
-/

namespace SimpleGroup504


abbrev Vec3 := Fin 3 → ZMod 2
abbrev P1 := Option Vec3

private def u0 : Vec3 := ![1, 0, 0]

private def eFun : P1 → P1
  | none => none
  | some v => some (v + u0)

private def ePerm : Equiv.Perm P1 where
  toFun := eFun
  invFun := eFun
  left_inv := by decide
  right_inv := by decide

private def tVec (v : Vec3) : Vec3 := ![v 2, v 0 + v 2, v 1]
private def tVecInv (v : Vec3) : Vec3 := ![v 1 + v 0, v 2, v 0]

private def tPerm : Equiv.Perm P1 where
  toFun := Option.map tVec
  invFun := Option.map tVecInv
  left_inv := by decide
  right_inv := by decide

private def wVec (v : Vec3) : Vec3 :=
  if v = ![1, 0, 0] then ![1, 0, 0]
  else if v = ![0, 1, 0] then ![1, 0, 1]
  else if v = ![0, 0, 1] then ![1, 1, 1]
  else if v = ![1, 1, 0] then ![0, 1, 1]
  else if v = ![0, 1, 1] then ![1, 1, 0]
  else if v = ![1, 1, 1] then ![0, 0, 1]
  else if v = ![1, 0, 1] then ![0, 1, 0]
  else 0

private def wFun : P1 → P1
  | none => some 0
  | some v => if v = 0 then none else some (wVec v)

private def wPerm : Equiv.Perm P1 where
  toFun := wFun
  invFun := wFun
  left_inv := by decide
  right_inv := by decide

private def G504 : Subgroup (Equiv.Perm P1) :=
  Subgroup.closure ({ePerm, tPerm, wPerm} : Set (Equiv.Perm P1))

private lemma wPerm_none : wPerm none = some 0 := by decide
private lemma wPerm_some_zero : wPerm (some 0) = none := by decide
private lemma wPerm_u0 : wPerm (some u0) = some u0 := by decide

private lemma wPerm_tPerm_pow (k : Fin 7) :
    wPerm ((tPerm ^ k.val) (some u0)) = (tPerm⁻¹ ^ k.val) (some u0) := by
  revert k; decide

private lemma exists_tPerm_pow_of_ne_zero (v : Vec3) (hv : v ≠ 0) :
    ∃ k : Fin 7, (tPerm ^ k.val) (some u0) = some v := by
  revert v hv; decide

private lemma card_P1 : Fintype.card P1 = 9 := by decide

private lemma card_distinct_triples_P1 :
    Nat.card {T : P1 × P1 × P1 // T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2} = 504 := by
  let S := Σ a : P1, Σ b : {x : P1 // x ≠ a}, {x : P1 // x ≠ a ∧ x ≠ b.1}
  let e : {T : P1 × P1 × P1 // T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2} ≃ S :=
    { toFun := fun T => ⟨T.1.1, ⟨T.1.2.1, T.2.1.symm⟩, ⟨T.1.2.2, T.2.2.1.symm, T.2.2.2.symm⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1.1, s.2.2.1), s.2.1.2.symm, s.2.2.2.1.symm, s.2.2.2.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib1 : ∀ a : P1, Fintype.card (Σ b : {x : P1 // x ≠ a}, {x : P1 // x ≠ a ∧ x ≠ b.1}) = 56 := by
    intro a
    rw [Fintype.card_sigma]
    have hfib2 : ∀ b : {x : P1 // x ≠ a}, Fintype.card {x : P1 // x ≠ a ∧ x ≠ b.1} = 7 := by
      intro b
      have hset : (Finset.univ.filter fun x : P1 => x ≠ a ∧ x ≠ b.1) =
          (Finset.univ.erase a).erase b.1 := by
        ext x; simp [and_comm]
      rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_P1]
    have hb_card : Fintype.card {x : P1 // x ≠ a} = 8 := by
      have hset : (Finset.univ.filter fun x : P1 => x ≠ a) = Finset.univ.erase a := by
        ext x; simp
      rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_P1]
    simp only [hfib2, Finset.sum_const, Finset.card_univ, smul_eq_mul, hb_card]
  simp only [hfib1, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_P1]

section Helpers

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' σ τ := by ext x; simp [Equiv.permCongr_apply]

private lemma card_ne_one {H : Type*} [Group H] [Finite H] :
    Nat.card {x : H // x ≠ 1} = Nat.card H - 1 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have hset : (Finset.univ.filter fun x : H => x ≠ 1) = Finset.univ.erase (1 : H) := by
    ext x; simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]

private lemma natCard_mul_index {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card H * H.index = Nat.card G :=
  H.card_mul_index

private lemma orderOf_eq_prime_of_ne_one {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {g : G} (hg1 : g ≠ 1) (hgp : g ^ p = 1) : orderOf g = p := by
  have hd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hgp
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hg1
  · exact h2

private lemma exists_elem_order_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  let : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card p hdvd

private lemma card_subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  let : Fintype H := Fintype.ofFinite H
  let : Fintype K := Fintype.ofFinite K
  have hsub : (H : Set G) ⊆ (K : Set G) := hle
  have hfin : (K : Set G).Finite := Set.toFinite _
  have heq : (H : Set G) = (K : Set G) := by
    apply hfin.eq_of_subset_of_card_le hsub
    simpa [Nat.card_eq_fintype_card] using hcard.ge
  exact SetLike.coe_injective heq

private lemma natCard_subgroup_inf_le {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card H := by
  have hle : (H ⊓ K : Subgroup G) ≤ H := inf_le_left
  exact Subgroup.card_dvd_of_le hle

private lemma natCard_subgroup_dvd_of_le {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) : Nat.card H ∣ Nat.card K :=
  Subgroup.card_dvd_of_le hle

private lemma mul_orderOf_comm {G : Type*} [Group G] {a b : G} (hcomm : Commute a b)
    (hcop : (orderOf a).Coprime (orderOf b)) : orderOf (a * b) = orderOf a * orderOf b :=
  hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop

private lemma conj_orderOf {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  MulEquiv.orderOf_eq (MulAut.conj g) x

private lemma card_conjugacy_class {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card {y : G // ∃ g : G, g * x * g⁻¹ = y} = (Subgroup.centralizer ({x} : Set G)).index := by
  let S := {y : G // ∃ g : G, g * x * g⁻¹ = y}
  let C := Subgroup.centralizer ({x} : Set G)
  have hbij : Nonempty (G ⧸ C ≃ S) := by
    let f : G ⧸ C → S := Quotient.lift
      (fun g => ⟨g * x * g⁻¹, ⟨g, rfl⟩⟩)
      (fun g₁ g₂ h => by
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ C := QuotientGroup.leftRel_apply.mp h
        have hcomm : g₁⁻¹ * g₂ * x = x * (g₁⁻¹ * g₂) :=
          (Subgroup.mem_centralizer_iff.mp hmem x rfl).symm
        calc g₁ * x * g₁⁻¹ = g₁ * (x * (g₁⁻¹ * g₂)) * g₂⁻¹ := by group
          _ = g₁ * (g₁⁻¹ * g₂ * x) * g₂⁻¹ := by rw [← hcomm]
          _ = g₂ * x * g₂⁻¹ := by group)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) hq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have heq : g₁ * x * g₁⁻¹ = g₂ * x * g₂⁻¹ := congrArg Subtype.val h
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      calc x * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * x * g₁⁻¹) * g₂ := by group
        _ = g₁⁻¹ * (g₂ * x * g₂⁻¹) * g₂ := by rw [heq]
        _ = g₁⁻¹ * g₂ * x := by group
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩
  rw [← Nat.card_congr hbij.some]
  rfl

private lemma sylow_prime_order_disjoint {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {P Q : Sylow p G} (hcard : Nat.card P = p) (hne : P ≠ Q) :
    (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  have hd : Nat.card (((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) ∣ p := by
    have h0 : Nat.card (((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) ∣ Nat.card (P : Subgroup G) :=
      Subgroup.card_dvd_of_le inf_le_left
    rwa [show Nat.card (P : Subgroup G) = p from hcard] at h0
  rcases (Nat.dvd_prime Fact.out).mp hd with h1 | hp
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have hPQ : (P : Subgroup G) ⊓ (Q : Subgroup G) = (P : Subgroup G) :=
      card_subgroup_eq_of_le_of_card_eq inf_le_left (hp.trans hcard.symm)
    have hle : (P : Subgroup G) ≤ (Q : Subgroup G) := inf_eq_left.mp hPQ
    have hQP : (P : Subgroup G) = (Q : Subgroup G) := by
      have hQcard : Nat.card Q = p := by
        rw [Sylow.card_eq_multiplicity, ← Sylow.card_eq_multiplicity P, hcard]
      exact card_subgroup_eq_of_le_of_card_eq hle (hcard.trans hQcard.symm)
    exact hne (Sylow.ext hQP)

private lemma sylow_orderOf_dvd_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (P : Sylow p G) {x : G} (hx : x ∈ P) : orderOf x ∣ Nat.card (P : Subgroup G) := by
  have h := orderOf_dvd_natCard (⟨x, hx⟩ : P.toSubgroup)
  rwa [← Subgroup.orderOf_coe (⟨x, hx⟩ : P.toSubgroup)] at h

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp_all

end Helpers

section Structure504

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
private lemma not_commutative_center_bot (hnc : ¬ IsMulCommutative G) :
    Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
  · exact h
  · exfalso
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center G := h.symm ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm

omit [Finite G] in
private lemma centralizer_ne_top (hnc : ¬ IsMulCommutative G) {x : G} (hx : x ≠ 1) :
    Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
  intro htop
  have hxZ : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({x} : Set G) := htop.symm ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
  rw [not_commutative_center_bot hnc] at hxZ
  exact hx hxZ

omit [Finite G] in
private lemma hom_injective_of_ne_one {H : Type*} [Group H] (φ : G →* H)
    (hne : ∃ g : G, φ g ≠ 1) : Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff φ]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance with h | h
  · exact h
  · exfalso
    obtain ⟨g, hg⟩ := hne
    have : g ∈ φ.ker := h.symm ▸ Subgroup.mem_top g
    exact hg this

omit [Finite G] in
private lemma sign_comp_eq_one (hG : Nat.card G = 504)
    {α : Type*} [Fintype α] [DecidableEq α] (φ : G →* Equiv.Perm α) (g : G) :
    Equiv.Perm.sign (φ g) = 1 := by
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with h | h
  · exfalso
    have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp h
    have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hinj
    have h2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  · have hg : g ∈ ψ.ker := h.symm ▸ Subgroup.mem_top g
    exact hg

omit [Finite G] in
private lemma coset_action_inj {H : Subgroup G} (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  apply hom_injective_of_ne_one
  have hex : ∃ g : G, g ∉ H := by
    by_contra hall; push Not at hall
    exact hH (top_unique fun g _ => hall g)
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, fun heq => hg ?_⟩
  have h1 : MulAction.toPermHom G (G ⧸ H) g (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) := by
    rw [heq]; rfl
  change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G) at h1
  rw [mul_one, QuotientGroup.eq] at h1
  simpa using h1

private lemma seven_cycle_card :
    Nat.card {σ : Equiv.Perm (Fin 7) //
      σ ∈ alternatingGroup (Fin 7) ∧ σ ^ 7 = 1} ≥ 720 := by
  let c : Equiv.Perm (Fin 7) :=
    { toFun := fun i => i + 1
      invFun := fun i => i - 1
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  have hc_pow : c ^ 7 = 1 := by decide
  have hc_alt : c ∈ alternatingGroup (Fin 7) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    have h7 : Equiv.Perm.sign c ^ 7 = 1 := by rw [← map_pow, hc_pow, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign c) with h | h
    · exact h
    · rw [h] at h7; exact absurd h7 (by decide)
  have hcent : Nat.card (Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 7)))) ≤ 7 := by
    let ev : Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 7))) → Fin 7 := fun τ => τ.1 0
    have hev_inj : Function.Injective ev := by
      intro τ₁ τ₂ h0
      apply Subtype.ext
      ext i
      have hc_comm : ∀ (τ : Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 7)))) (k : ℕ),
          τ.1 ((c ^ k) 0) = (c ^ k) (τ.1 0) := by
        intro τ k
        induction k with
        | zero => rfl
        | succ k ih =>
          have hmul : τ.1 * c = c * τ.1 :=
            (Subgroup.mem_centralizer_iff.mp τ.2 c rfl).symm
          calc τ.1 ((c ^ (k + 1)) 0)
              = τ.1 (c ((c ^ k) 0)) := by rw [pow_succ', Equiv.Perm.mul_apply]
            _ = (τ.1 * c) ((c ^ k) 0) := rfl
            _ = (c * τ.1) ((c ^ k) 0) := by rw [hmul]
            _ = c (τ.1 ((c ^ k) 0)) := rfl
            _ = c ((c ^ k) (τ.1 0)) := by rw [ih]
            _ = (c ^ (k + 1)) (τ.1 0) := by rw [pow_succ', Equiv.Perm.mul_apply]
      have hi : (c ^ i.val) 0 = i := by
        have hstep : ∀ k : ℕ, (c ^ k) 0 = Fin.ofNat 7 k := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            change Fin.ofNat 7 k + 1 = Fin.ofNat 7 (k + 1)
            apply Fin.ext
            simp [Fin.val_add, Nat.add_mod]
        rw [hstep i.val]
        simp [Fin.ofNat_eq_cast]
      have hres : τ₁.1 i = τ₂.1 i := by
        rw [← hi, hc_comm τ₁ i.val, hc_comm τ₂ i.val]
        exact congrArg (fun a : Fin 7 => (c ^ i.val) a) h0
      exact congrArg Fin.val hres
    calc Nat.card (Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 7))))
        ≤ Nat.card (Fin 7) := Nat.card_le_card_of_injective ev hev_inj
      _ = 7 := by simp
  have hclass : 720 ≤ Nat.card {y : Equiv.Perm (Fin 7) // ∃ g, g * c * g⁻¹ = y} := by
    rw [card_conjugacy_class]
    have htot := natCard_mul_index (Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 7))))
    have hperm : Nat.card (Equiv.Perm (Fin 7)) = 5040 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [hperm] at htot
    nlinarith
  have hsub : ∀ y : {y : Equiv.Perm (Fin 7) // ∃ g, g * c * g⁻¹ = y},
      y.1 ∈ alternatingGroup (Fin 7) ∧ y.1 ^ 7 = 1 := by
    rintro ⟨y, g, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup] at hc_alt ⊢
      simp [hc_alt]
    · rw [conj_pow, hc_pow, mul_one, mul_inv_cancel]
  let inc : {y : Equiv.Perm (Fin 7) // ∃ g, g * c * g⁻¹ = y} →
      {σ : Equiv.Perm (Fin 7) // σ ∈ alternatingGroup (Fin 7) ∧ σ ^ 7 = 1} :=
    fun y => ⟨y.1, hsub y⟩
  have hinc_inj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (fun z : {σ : Equiv.Perm (Fin 7) // σ ∈ alternatingGroup (Fin 7) ∧ σ ^ 7 = 1} => z.1) h)
  exact hclass.trans (Nat.card_le_card_of_injective inc hinc_inj)

private lemma no_proper_subgroup_index_le_eight (hG : Nat.card G = 504)
    (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcardQ : Nat.card (G ⧸ H) = H.index := rfl
  have hidx_pos : 0 < H.index := by
    have := natCard_mul_index H
    rw [hG] at this
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
  have hidx_gt1 : 1 < H.index := by
    by_contra hle
    have h1 : H.index = 1 := by omega
    exact hH (Subgroup.index_eq_one.mp h1)
  have : Nontrivial (G ⧸ H) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact hidx_gt1
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hφ_inj : Function.Injective φ := coset_action_inj hH
  let φA : G →* alternatingGroup (G ⧸ H) :=
    φ.codRestrict (alternatingGroup (G ⧸ H)) (fun g =>
      Equiv.Perm.mem_alternatingGroup.mpr (sign_comp_eq_one hG φ g))
  have hφA_inj : Function.Injective φA := fun a b h =>
    hφ_inj (congrArg Subtype.val h)
  have hdvd_alt : 504 ∣ Nat.card (alternatingGroup (G ⧸ H)) := by
    have hr := Subgroup.card_subgroup_dvd_card φA.range
    have hcard_range : Nat.card φA.range = 504 := by
      rw [← hG]
      exact (Nat.card_congr (MonoidHom.ofInjective hφA_inj).toEquiv).symm
    rwa [hcard_range] at hr
  have hge7 : 7 ≤ H.index := by
    rw [nat_card_alternatingGroup, hcardQ] at hdvd_alt
    by_contra hlt
    have hle6 : H.index ≤ 6 := by omega
    interval_cases h : H.index <;> norm_num at hdvd_alt
  -- Rule out H.index = 7
  have hne7 : H.index ≠ 7 := by
    intro h7
    have heq7 : Fintype.card (G ⧸ H) = 7 := by
      rw [← Nat.card_eq_fintype_card, hcardQ, h7]
    let e7 : (G ⧸ H) ≃ Fin 7 := Fintype.equivFinOfCardEq heq7
    let conj7 : Equiv.Perm (G ⧸ H) ≃* Equiv.Perm (Fin 7) := permCongrMulEquiv e7
    let ψ : G →* Equiv.Perm (Fin 7) := conj7.toMonoidHom.comp φ
    have hψ_inj : Function.Injective ψ := conj7.injective.comp hφ_inj
    let ψA : G →* alternatingGroup (Fin 7) :=
      ψ.codRestrict (alternatingGroup (Fin 7)) (fun g =>
        Equiv.Perm.mem_alternatingGroup.mpr (sign_comp_eq_one hG ψ g))
    have hψA_inj : Function.Injective ψA := fun a b h =>
      hψ_inj (congrArg Subtype.val h)
    let K : Subgroup (alternatingGroup (Fin 7)) := ψA.range
    have hK_card : Nat.card K = 504 := by
      rw [← hG]
      exact (Nat.card_congr (MonoidHom.ofInjective hψA_inj).toEquiv).symm
    have hA7_card : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; decide
    have hK_idx : K.index = 5 := by
      have hm := natCard_mul_index K
      rw [hK_card, hA7_card] at hm; omega
    let act : alternatingGroup (Fin 7) →* Equiv.Perm (alternatingGroup (Fin 7) ⧸ K) :=
      MulAction.toPermHom _ _
    have hperm5 : Nat.card (Equiv.Perm (alternatingGroup (Fin 7) ⧸ K)) = 120 := by
      let : Fintype (alternatingGroup (Fin 7) ⧸ K) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
      change K.index.factorial = 120
      rw [hK_idx]; decide
    have hmemK : ∀ σ : alternatingGroup (Fin 7), σ ^ 7 = 1 → σ ∈ K := by
      intro σ hσ7
      have ho1 : orderOf (act σ) ∣ 7 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hσ7, map_one])
      have ho2 : orderOf (act σ) ∣ 120 := by
        rw [← hperm5]; exact orderOf_dvd_natCard (act σ)
      have ho_eq1 : orderOf (act σ) = 1 :=
        Nat.dvd_one.mp ((show Nat.Coprime 7 120 by decide) ▸ Nat.dvd_gcd ho1 ho2)
      have hact1 : act σ = 1 := orderOf_eq_one_iff.mp ho_eq1
      have hfix : act σ (QuotientGroup.mk (1 : alternatingGroup (Fin 7))) =
          QuotientGroup.mk (1 : alternatingGroup (Fin 7)) := by rw [hact1]; rfl
      change QuotientGroup.mk (σ * 1) = QuotientGroup.mk (1 : alternatingGroup (Fin 7)) at hfix
      rw [mul_one, QuotientGroup.eq] at hfix
      simpa using hfix
    let map7 : {σ : Equiv.Perm (Fin 7) // σ ∈ alternatingGroup (Fin 7) ∧ σ ^ 7 = 1} → K :=
      fun σ => ⟨⟨σ.1, σ.2.1⟩, hmemK ⟨σ.1, σ.2.1⟩ (Subtype.ext σ.2.2)⟩
    have hmap7_inj : Function.Injective map7 := fun a b h =>
      Subtype.ext (congrArg (fun z : K => z.1.1) h)
    have hle504 := Nat.card_le_card_of_injective map7 hmap7_inj
    rw [hK_card] at hle504
    have h720 := seven_cycle_card
    omega
  -- Rule out H.index = 8
  have hne8 : H.index ≠ 8 := by
    intro h8
    have hH_card : Nat.card H = 63 := by
      have hm := natCard_mul_index H
      rw [h8, hG] at hm; omega
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hsy7_H : Nat.card (Sylow 7 H) = 1 := by
      have hmod := card_sylow_modEq_one 7 H
      obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := H)
      have hP_card : Nat.card P = 7 := by
        rw [Sylow.card_eq_multiplicity, hH_card]
        have : (63 : ℕ).factorization 7 = 1 := by
          have h63 : (63 : ℕ) = 3 ^ 2 * 7 ^ 1 := by decide
          rw [h63, Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
            Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
          simp
        rw [this, pow_one]
      have hdvd : Nat.card (Sylow 7 H) ∣ 9 := by
        rw [Sylow.card_eq_index_normalizer P]
        have hm := natCard_mul_index (Subgroup.normalizer (P : Set H))
        rw [hH_card] at hm
        have hP_le : P.toSubgroup ≤ (Subgroup.normalizer (P : Set H)) := Subgroup.le_normalizer
        have h7dvd : 7 ∣ Nat.card (Subgroup.normalizer (P : Set H)) := by
          have := Subgroup.card_dvd_of_le hP_le
          rwa [hP_card] at this
        obtain ⟨k, hk⟩ := h7dvd
        rw [hk] at hm
        exact ⟨k, by nlinarith⟩
      have hle9 : Nat.card (Sylow 7 H) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < Nat.card (Sylow 7 H) := Nat.card_pos
      interval_cases h : Nat.card (Sylow 7 H) <;> simp_all [Nat.ModEq]
    obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := H)
    have hP_sub : Subsingleton (Sylow 7 H) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hP_norm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
    have hP_card : Nat.card P = 7 := by
      rw [Sylow.card_eq_multiplicity, hH_card]
      have h63 : (63 : ℕ) = 3 ^ 2 * 7 ^ 1 := by decide
      rw [h63, Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
        Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
      simp
    let Q : Subgroup G := P.toSubgroup.map H.subtype
    have hQ_le_H : Q ≤ H := by
      rintro _ ⟨a, _, rfl⟩; exact a.2
    have hQ_card : Nat.card Q = 7 := by
      have heq := Subgroup.equivMapOfInjective P.toSubgroup H.subtype Subtype.val_injective
      rw [← hP_card]
      exact (Nat.card_congr heq.toEquiv).symm
    have hH_le_N : H ≤ (Subgroup.normalizer (Q : Set G)) := by
      intro h hh
      rw [Subgroup.mem_normalizer_iff]
      intro y
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨h, hh⟩ * a * ⟨h, hh⟩⁻¹, hP_norm.conj_mem a ha ⟨h, hh⟩, rfl⟩
      · intro hy
        obtain ⟨a, ha, hay⟩ := hy
        refine ⟨⟨h, hh⟩⁻¹ * a * ⟨h, hh⟩, ?_, ?_⟩
        · change ⟨h, hh⟩⁻¹ * a * ⟨h, hh⟩ ∈ P.toSubgroup
          have hmem : ⟨h, hh⟩⁻¹ * a * (⟨h, hh⟩⁻¹)⁻¹ ∈ P.toSubgroup := hP_norm.conj_mem a ha ⟨h, hh⟩⁻¹
          simpa using hmem
        · change h⁻¹ * a.1 * h = y
          change a.1 = h * y * h⁻¹ at hay
          rw [hay]; group
    have hN_ne_top : (Subgroup.normalizer (Q : Set G)) ≠ ⊤ := by
      intro htop
      have hQn : Q.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Q hQn with hbot | hQtop
      · rw [hbot, Subgroup.card_bot] at hQ_card; omega
      · rw [hQtop, Subgroup.card_top, hG] at hQ_card; omega
    have hN_eq_H : (Subgroup.normalizer (Q : Set G)) = H := by
      have hdvd : (Subgroup.normalizer (Q : Set G)).index ∣ 8 := by
        rw [← h8]; exact Subgroup.index_dvd_of_le hH_le_N
      have hge7' : 7 ≤ (Subgroup.normalizer (Q : Set G)).index := by
        let : Fintype (G ⧸ (Subgroup.normalizer (Q : Set G))) := Fintype.ofFinite _
        have h1lt : 1 < (Subgroup.normalizer (Q : Set G)).index := by
          by_contra h1
          have hpos : 0 < (Subgroup.normalizer (Q : Set G)).index := by
            rw [Subgroup.index_eq_card]; exact Nat.card_pos
          exact hN_ne_top (Subgroup.index_eq_one.mp (by omega))
        have : Nontrivial (G ⧸ (Subgroup.normalizer (Q : Set G))) := by
          rw [← Finite.one_lt_card_iff_nontrivial]; exact h1lt
        have hQ_alt : 504 ∣ Nat.card (alternatingGroup (G ⧸ (Subgroup.normalizer (Q : Set G)))) := by
          let φN := MulAction.toPermHom G (G ⧸ (Subgroup.normalizer (Q : Set G)))
          let φNA := φN.codRestrict (alternatingGroup (G ⧸ (Subgroup.normalizer (Q : Set G)))) (fun g =>
            Equiv.Perm.mem_alternatingGroup.mpr (sign_comp_eq_one hG φN g))
          have hinj : Function.Injective φNA := fun a b h =>
            coset_action_inj hN_ne_top (congrArg Subtype.val h)
          have hcardR : Nat.card φNA.range = 504 := by
            rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
          rw [← hcardR]; exact Subgroup.card_subgroup_dvd_card φNA.range
        rw [nat_card_alternatingGroup] at hQ_alt
        change 504 ∣ (Subgroup.normalizer (Q : Set G)).index.factorial / 2 at hQ_alt
        by_contra hlt
        have hle6 : (Subgroup.normalizer (Q : Set G)).index ≤ 6 := by omega
        interval_cases h : (Subgroup.normalizer (Q : Set G)).index <;>
          norm_num [Nat.factorial] at hQ_alt
      have hN8 : (Subgroup.normalizer (Q : Set G)).index = 8 := by
        have hle8 : (Subgroup.normalizer (Q : Set G)).index ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : (Subgroup.normalizer (Q : Set G)).index <;> simp at hdvd
        all_goals omega
      have hNcard : Nat.card (Subgroup.normalizer (Q : Set G)) = 63 := by
        have hm := natCard_mul_index (Subgroup.normalizer (Q : Set G))
        rw [hN8, hG] at hm; omega
      exact (card_subgroup_eq_of_le_of_card_eq hH_le_N (hH_card.trans hNcard.symm)).symm
    -- Generator g of Q of order 7
    obtain ⟨gQ, hgQ⟩ := exists_elem_order_prime (p := 7) (G := Q) (by decide) (by rw [hQ_card])
    let g : G := gQ.1
    have hg_mem : g ∈ Q := gQ.2
    have hg_ord : orderOf g = 7 := by
      simpa [g] using (Subgroup.orderOf_coe gQ).trans hgQ
    have hQ_eq_zpowers : Q = Subgroup.zpowers g := by
      have hle : Subgroup.zpowers g ≤ Q := Subgroup.zpowers_le.mpr hg_mem
      have hcard_zp : Nat.card (Subgroup.zpowers g) = 7 := by
        rw [Nat.card_zpowers, hg_ord]
      exact (card_subgroup_eq_of_le_of_card_eq hle (hcard_zp.trans hQ_card.symm)).symm
    -- Conjugation action of H on Q has kernel C_H(g) with 3 ∣ |C_H(g)|
    let Cg : Subgroup H := (Subgroup.centralizer ({g} : Set G)).subgroupOf H
    have hCg_idx : Cg.index ≤ 6 := by
      let ev : H ⧸ Cg → {q : Q // q ≠ 1} := Quotient.lift
        (fun h : H => ⟨⟨h.1 * g * h.1⁻¹,
          (Subgroup.mem_normalizer_iff.mp (hH_le_N h.2) g).mp hg_mem⟩, by
            intro heq
            have h1 : h.1 * g * h.1⁻¹ = 1 := congrArg Subtype.val heq
            have hg1 : g = 1 := by
              calc g = h.1⁻¹ * (h.1 * g * h.1⁻¹) * h.1 := by group
                _ = 1 := by rw [h1]; group
            rw [hg1, orderOf_one] at hg_ord; omega⟩)
        (fun h₁ h₂ hh => by
          apply Subtype.ext; apply Subtype.ext
          have hmem : h₁⁻¹ * h₂ ∈ Cg := QuotientGroup.leftRel_apply.mp hh
          have hcomm : h₁.1⁻¹ * h₂.1 * g = g * (h₁.1⁻¹ * h₂.1) :=
            (Subgroup.mem_centralizer_iff.mp hmem g rfl).symm
          calc h₁.1 * g * h₁.1⁻¹ = h₁.1 * (g * (h₁.1⁻¹ * h₂.1)) * h₂.1⁻¹ := by group
            _ = h₁.1 * (h₁.1⁻¹ * h₂.1 * g) * h₂.1⁻¹ := by rw [← hcomm]
            _ = h₂.1 * g * h₂.1⁻¹ := by group)
      have hev_inj : Function.Injective ev := by
        intro q₁ q₂ hq
        refine Quotient.inductionOn₂' q₁ q₂ (fun h₁ h₂ h => ?_) hq
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have heq : h₁.1 * g * h₁.1⁻¹ = h₂.1 * g * h₂.1⁻¹ :=
          congrArg (fun z : {q : Q // q ≠ 1} => z.1.1) h
        change (h₁⁻¹ * h₂).1 ∈ Subgroup.centralizer ({g} : Set G)
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        change g * (h₁.1⁻¹ * h₂.1) = h₁.1⁻¹ * h₂.1 * g
        calc g * (h₁.1⁻¹ * h₂.1) = h₁.1⁻¹ * (h₁.1 * g * h₁.1⁻¹) * h₂.1 := by group
          _ = h₁.1⁻¹ * (h₂.1 * g * h₂.1⁻¹) * h₂.1 := by rw [heq]
          _ = h₁.1⁻¹ * h₂.1 * g := by group
      have hcard_ne : Nat.card {q : Q // q ≠ 1} = 6 := by
        rw [card_ne_one, hQ_card]
      calc Cg.index = Nat.card (H ⧸ Cg) := rfl
        _ ≤ Nat.card {q : Q // q ≠ 1} := Nat.card_le_card_of_injective ev hev_inj
        _ = 6 := hcard_ne
    have h3dvd_Cg : 3 ∣ Nat.card Cg := by
      have hm := natCard_mul_index Cg
      rw [hH_card] at hm
      have hpos : 0 < Cg.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
      interval_cases h : Cg.index <;> omega
    obtain ⟨xC, hxC⟩ := exists_elem_order_prime (p := 3) (G := Cg) (by decide) h3dvd_Cg
    let x : G := xC.1.1
    have hx_mem : x ∈ H := xC.1.2
    have hx_comm : x * g = g * x :=
      (Subgroup.mem_centralizer_iff.mp xC.2 g rfl).symm
    have hx_ord : orderOf x = 3 := by
      have h1 : orderOf xC.1 = 3 := (Subgroup.orderOf_coe xC).trans hxC
      exact (Subgroup.orderOf_coe xC.1).trans h1
    -- On G ⧸ H (size 8), g fixes only 1H
    let q0 : G ⧸ H := QuotientGroup.mk (1 : G)
    have hg_fix : ∀ q : G ⧸ H, φ g q = q ↔ q = q0 := by
      intro q
      refine Quotient.inductionOn' q fun a => ?_
      constructor
      · intro hfix
        change QuotientGroup.mk (g * a) = QuotientGroup.mk a at hfix
        rw [QuotientGroup.eq] at hfix
        have haga : a⁻¹ * g * a ∈ H := by
          have : (g * a)⁻¹ * a ∈ H := hfix
          have h1 : a⁻¹ * g⁻¹ * a ∈ H := by simpa [mul_assoc] using this
          have h2 : (a⁻¹ * g⁻¹ * a)⁻¹ ∈ H := H.inv_mem h1
          simpa [mul_assoc] using h2
        let Qa : Subgroup G := Q.map (MulAut.conj a⁻¹).toMonoidHom
        have hle_H : Qa ≤ H := by
          rintro y ⟨z, hz, rfl⟩
          rw [hQ_eq_zpowers] at hz
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          change a⁻¹ * g ^ k * (a⁻¹)⁻¹ ∈ H
          rw [← conj_zpow, inv_inv]
          exact H.zpow_mem haga k
        let Q' : Subgroup H := Qa.subgroupOf H
        have hQ'_card : Nat.card Q' = 7 := by
          have heq : Qa.subgroupOf H ≃* Qa := Subgroup.subgroupOfEquivOfLe hle_H
          have hcard_smul : Nat.card Qa = 7 := by
            rw [← hQ_card]
            exact (Nat.card_congr (Subgroup.equivMapOfInjective Q (MulAut.conj a⁻¹).toMonoidHom
              (MulAut.conj a⁻¹).injective).toEquiv).symm
          exact (Nat.card_congr heq.toEquiv).trans hcard_smul
        have hQ'_pg : IsPGroup 7 Q' :=
          IsPGroup.of_card (n := 1) (by rw [hQ'_card, pow_one])
        obtain ⟨R, hR⟩ := hQ'_pg.exists_le_sylow
        have hRP : R = P := Subsingleton.elim R P
        rw [hRP] at hR
        have hQ'_eq_P : Q' = P.toSubgroup :=
          card_subgroup_eq_of_le_of_card_eq hR (hQ'_card.trans hP_card.symm)
        have hQa_eq : Qa = Q := by
          ext y
          constructor
          · intro hy
            have hyH : y ∈ H := hle_H hy
            have hyP : ⟨y, hyH⟩ ∈ P.toSubgroup := hQ'_eq_P ▸ hy
            exact ⟨⟨y, hyH⟩, hyP, rfl⟩
          · intro hy
            obtain ⟨z, hz, rfl⟩ := hy
            have hzQ' : z ∈ Q' := hQ'_eq_P.symm ▸ hz
            exact hzQ'
        have haN : a ∈ (Subgroup.normalizer (Q : Set G)) := by
          rw [Subgroup.mem_normalizer_iff]
          intro y
          constructor
          · intro hy
            have hyQa : y ∈ Qa := hQa_eq.symm ▸ hy
            obtain ⟨z, hz, hzy⟩ := hyQa
            change a⁻¹ * z * (a⁻¹)⁻¹ = y at hzy
            have hzy' : a * y * a⁻¹ = z := by rw [← hzy, inv_inv]; group
            rwa [hzy']
          · intro hy
            have hmem : a⁻¹ * (a * y * a⁻¹) * (a⁻¹)⁻¹ ∈ Qa := ⟨a * y * a⁻¹, hy, rfl⟩
            rw [hQa_eq] at hmem
            simpa [mul_assoc] using hmem
        rw [hN_eq_H] at haN
        change QuotientGroup.mk a = QuotientGroup.mk (1 : G)
        rw [QuotientGroup.eq]
        simpa using haN
      · intro hq
        rw [hq]
        change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G)
        rw [mul_one, QuotientGroup.eq]
        simpa using hQ_le_H hg_mem
    -- Pick any q₁ ≠ q0; orbit of q₁ under ⟨g⟩ has size 7 = all of (G ⧸ H) \ {q0}
    obtain ⟨q₁, hq₁⟩ := exists_ne q0
    have hpow_inj : Function.Injective (fun k : Fin 7 => (φ g ^ k.val) q₁) := by
      have aux : ∀ k₁ k₂ : Fin 7, k₁.val ≤ k₂.val → (φ g ^ k₁.val) q₁ = (φ g ^ k₂.val) q₁ → k₁ = k₂ := by
        intro k₁ k₂ hle hk
        have hfix : (φ g ^ (k₂.val - k₁.val)) q₁ = q₁ := by
          have h1 : (φ g ^ k₁.val) ((φ g ^ (k₂.val - k₁.val)) q₁) = (φ g ^ k₁.val) q₁ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, ← hk]
          exact (φ g ^ k₁.val).injective h1
        by_contra hne
        have hd_pos : 0 < k₂.val - k₁.val := by omega
        have hd_lt : k₂.val - k₁.val < 7 := by omega
        have hex_u : ∃ u : ℕ, u * (k₂.val - k₁.val) % 7 = 1 := by
          generalize hd : k₂.val - k₁.val = d at hd_pos hd_lt
          interval_cases d
          · exact ⟨1, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨2, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨6, by decide⟩
        obtain ⟨u, huv⟩ := hex_u
        have hfix_pow : ∀ m : ℕ, (φ g ^ (m * (k₂.val - k₁.val))) q₁ = q₁ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hfix]
        have hg7_perm : φ g ^ 7 = 1 := by
          rw [← map_pow, ← hg_ord, pow_orderOf_eq_one, map_one]
        have hmod : (u * (k₂.val - k₁.val)) = 7 * (u * (k₂.val - k₁.val) / 7) + 1 := by omega
        have hfix1 : φ g q₁ = q₁ := by
          have := hfix_pow u
          rw [hmod, pow_add, pow_mul, hg7_perm, one_pow, one_mul, pow_one] at this
          exact this
        exact hq₁ ((hg_fix q₁).mp hfix1)
      intro k₁ k₂ hk
      rcases le_total k₁.val k₂.val with hle | hle
      · exact aux k₁ k₂ hle hk
      · exact (aux k₂ k₁ hle hk.symm).symm
    have hpow_ne1 : ∀ k : Fin 7, (φ g ^ k.val) q₁ ≠ q0 := by
      intro k h1
      have h1' : (φ g ^ k.val) q0 = q0 := by
        induction k.val with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, (hg_fix q0).mpr rfl]
      exact hq₁ ((φ g ^ k.val).injective (h1.trans h1'.symm))
    let orb : Fin 7 → {q : G ⧸ H // q ≠ q0} := fun k => ⟨(φ g ^ k.val) q₁, hpow_ne1 k⟩
    have horb_inj : Function.Injective orb := fun a b h => hpow_inj (congrArg Subtype.val h)
    have horb_surj : Function.Surjective orb := by
      have hcard_dom : Fintype.card (Fin 7) = Fintype.card {q : G ⧸ H // q ≠ q0} := by
        have hset : (Finset.univ.filter fun q : G ⧸ H => q ≠ q0) = Finset.univ.erase q0 := by
          ext q; simp
        rw [Fintype.card_fin, Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ← Nat.card_eq_fintype_card, hcardQ, h8]
      exact (Fintype.bijective_iff_injective_and_card orb).mpr ⟨horb_inj, hcard_dom⟩ |>.2
    have hx_fix1 : φ x q0 = q0 := by
      change QuotientGroup.mk (x * 1) = QuotientGroup.mk (1 : G)
      rw [mul_one, QuotientGroup.eq]
      simpa using hx_mem
    have hxq1_ne : φ x q₁ ≠ q0 := fun h => hq₁ ((φ x).injective (h.trans hx_fix1.symm))
    obtain ⟨r, hr⟩ := horb_surj ⟨φ x q₁, hxq1_ne⟩
    have hxr : φ x q₁ = (φ g ^ r.val) q₁ := (congrArg Subtype.val hr).symm
    have hφ_eq : φ x = φ (g ^ r.val) := by
      ext q
      by_cases hq : q = q0
      · rw [hq, hx_fix1, map_pow]
        have h1' : ∀ m : ℕ, (φ g ^ m) q0 = q0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, (hg_fix q0).mpr rfl]
        exact (h1' r.val).symm
      · obtain ⟨k, hk⟩ := horb_surj ⟨q, hq⟩
        have hqk : (φ g ^ k.val) q₁ = q := congrArg Subtype.val hk
        rw [← hqk, map_pow]
        have hcomm_perm : φ x * φ g = φ g * φ x := by
          rw [← map_mul, ← map_mul, hx_comm]
        have hcomm_pow : φ x * φ g ^ k.val = φ g ^ k.val * φ x :=
          (Commute.pow_right hcomm_perm k.val)
        calc φ x ((φ g ^ k.val) q₁)
            = (φ x * φ g ^ k.val) q₁ := rfl
          _ = (φ g ^ k.val * φ x) q₁ := by rw [hcomm_pow]
          _ = (φ g ^ k.val) (φ x q₁) := rfl
          _ = (φ g ^ k.val) ((φ g ^ r.val) q₁) := by rw [hxr]
          _ = (φ g ^ (k.val + r.val)) q₁ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (φ g ^ (r.val + k.val)) q₁ := by rw [add_comm]
          _ = (φ g ^ r.val) ((φ g ^ k.val) q₁) := by rw [pow_add, Equiv.Perm.mul_apply]
    have hx_eq : x = g ^ r.val := hφ_inj hφ_eq
    have hx7 : x ^ 7 = 1 := by
      have hg7 : g ^ 7 = 1 := hg_ord ▸ pow_orderOf_eq_one g
      rw [hx_eq, ← pow_mul, mul_comm, pow_mul, hg7, one_pow]
    have h3dvd7 : 3 ∣ 7 := hx_ord ▸ orderOf_dvd_of_pow_eq_one hx7
    omega
  omega

private lemma card_sylow_seven (hG : Nat.card G = 504) :
    Nat.card (Sylow 7 G) = 36 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := G)
  have hP_card : Nat.card P = 7 := by
    rw [Sylow.card_eq_multiplicity, hG]
    have h504 : (504 : ℕ) = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by decide
    rw [h504, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
    simp
  have hmod := card_sylow_modEq_one 7 G
  have hN_ne : (Subgroup.normalizer (P : Set G)) ≠ ⊤ := by
    intro htop
    have hPn : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hPn with hbot | htop'
    · rw [hbot, Subgroup.card_bot] at hP_card; omega
    · rw [htop', Subgroup.card_top, hG] at hP_card; omega
  have hge9 : 9 ≤ Nat.card (Sylow 7 G) := by
    rw [Sylow.card_eq_index_normalizer P]
    exact no_proper_subgroup_index_le_eight hG (Subgroup.normalizer (P : Set G)) hN_ne
  have hdvd : Nat.card (Sylow 7 G) ∣ 72 := by
    rw [Sylow.card_eq_index_normalizer P]
    have hm := natCard_mul_index (Subgroup.normalizer (P : Set G))
    rw [hG] at hm
    have h7dvd : 7 ∣ Nat.card (Subgroup.normalizer (P : Set G)) := by
      have := Subgroup.card_dvd_of_le (Subgroup.le_normalizer : P.toSubgroup ≤ Subgroup.normalizer (P : Set G))
      rwa [hP_card] at this
    obtain ⟨k, hk⟩ := h7dvd
    rw [hk] at hm
    exact ⟨k, by nlinarith⟩
  have hle72 : Nat.card (Sylow 7 G) ≤ 72 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.card (Sylow 7 G) <;> simp_all [Nat.ModEq]

private lemma card_sylow_three (hG : Nat.card G = 504) :
    Nat.card (Sylow 3 G) = 28 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  have hP_card : Nat.card P = 9 := by
    rw [Sylow.card_eq_multiplicity, hG]
    have h504 : (504 : ℕ) = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by decide
    rw [h504, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow (by decide),
      Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
    simp
  have hmod := card_sylow_modEq_one 3 G
  have hN_ne : (Subgroup.normalizer (P : Set G)) ≠ ⊤ := by
    intro htop
    have hPn : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hPn with hbot | htop'
    · rw [hbot, Subgroup.card_bot] at hP_card; omega
    · rw [htop', Subgroup.card_top, hG] at hP_card; omega
  have hge9 : 9 ≤ Nat.card (Sylow 3 G) := by
    rw [Sylow.card_eq_index_normalizer P]
    exact no_proper_subgroup_index_le_eight hG (Subgroup.normalizer (P : Set G)) hN_ne
  have hdvd : Nat.card (Sylow 3 G) ∣ 56 := by
    rw [Sylow.card_eq_index_normalizer P]
    have hm := natCard_mul_index (Subgroup.normalizer (P : Set G))
    rw [hG] at hm
    have h9dvd : 9 ∣ Nat.card (Subgroup.normalizer (P : Set G)) := by
      have := Subgroup.card_dvd_of_le (Subgroup.le_normalizer : P.toSubgroup ≤ Subgroup.normalizer (P : Set G))
      rwa [hP_card] at this
    obtain ⟨k, hk⟩ := h9dvd
    rw [hk] at hm
    exact ⟨k, by nlinarith⟩
  have hle56 : Nat.card (Sylow 3 G) ≤ 56 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.card (Sylow 3 G) <;> simp_all [Nat.ModEq]

omit [IsSimpleGroup G] in
private lemma card_sylow_seven_sub (hG : Nat.card G = 504) (P : Sylow 7 G) :
    Nat.card P = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Sylow.card_eq_multiplicity, hG]
  have h504 : (504 : ℕ) = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by decide
  rw [h504, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow (by decide),
    Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  simp

omit [IsSimpleGroup G] in
private lemma card_sylow_three_sub (hG : Nat.card G = 504) (P : Sylow 3 G) :
    Nat.card P = 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Sylow.card_eq_multiplicity, hG]
  have h504 : (504 : ℕ) = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by decide
  rw [h504, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow (by decide),
    Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  simp

omit [IsSimpleGroup G] in
private lemma card_sylow_two_sub (hG : Nat.card G = 504) (P : Sylow 2 G) :
    Nat.card P = 8 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [Sylow.card_eq_multiplicity, hG]
  have h504 : (504 : ℕ) = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by decide
  rw [h504, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow (by decide),
    Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
  simp

private lemma card_order_seven_eq (hG : Nat.card G = 504) :
    Nat.card {g : G // orderOf g = 7} = 216 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 7 G) := Fintype.ofFinite (Sylow 7 G)
  let σ : (Σ P : Sylow 7 G, {x : P // x ≠ 1}) → {g : G // orderOf g = 7} := fun ⟨P, x⟩ =>
    ⟨x.1.1, by
      have hcard := card_sylow_seven_sub hG P
      have hpow : x.1 ^ 7 = 1 := by
        let : Fintype P := Fintype.ofFinite P
        have h1 : x.1 ^ Fintype.card P = 1 := pow_card_eq_one
        rwa [← Nat.card_eq_fintype_card, hcard] at h1
      have hpowG : x.1.1 ^ 7 = 1 := by exact_mod_cast congrArg Subtype.val hpow
      have hne1 : x.1.1 ≠ 1 := fun h => x.2 (Subtype.ext h)
      exact orderOf_eq_prime_of_ne_one (by decide) hne1 hpowG⟩
  have hσ_inj : Function.Injective σ := by
    rintro ⟨P₁, x₁⟩ ⟨P₂, x₂⟩ h
    have hval : x₁.1.1 = x₂.1.1 := congrArg Subtype.val h
    have hPQ : P₁ = P₂ := by
      by_contra hne
      have hdisj := sylow_prime_order_disjoint (card_sylow_seven_sub hG P₁) hne
      have hmem : x₁.1.1 ∈ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) := ⟨x₁.1.2, hval ▸ x₂.1.2⟩
      rw [hdisj] at hmem
      exact x₁.2 (Subtype.ext hmem)
    subst hPQ
    congr 1
    exact Subtype.ext (Subtype.ext hval)
  have hσ_surj : Function.Surjective σ := by
    rintro ⟨g, hg⟩
    have hpg : IsPGroup 7 (Subgroup.zpowers g) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    have hgP : g ∈ P := hP (Subgroup.mem_zpowers g)
    have hne1 : (⟨g, hgP⟩ : P) ≠ 1 := by
      intro h1
      have : g = 1 := congrArg Subtype.val h1
      rw [this, orderOf_one] at hg; omega
    exact ⟨⟨P, ⟨⟨g, hgP⟩, hne1⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ P : Sylow 7 G, Fintype.card {x : P // x ≠ 1} = 6 := by
    intro P
    rw [← Nat.card_eq_fintype_card, card_ne_one]
    change Nat.card (P : Subgroup G) - 1 = 6
    rw [card_sylow_seven_sub hG P]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, card_sylow_seven hG]

omit [IsSimpleGroup G] in
private lemma sylow_three_comm (hG : Nat.card G = 504) (P : Sylow 3 G)
    {a b : G} (ha : a ∈ P) (hb : b ∈ P) : a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := P)
    (by simpa using card_sylow_three_sub hG P)
  exact congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

private lemma sylow_three_disjoint_setup (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G)
    {P Q : Sylow 3 G} (hne : P ≠ Q) (hbot : (P : Subgroup G) ⊓ (Q : Subgroup G) ≠ ⊥) :
    ∃ (x τ : G), x ∈ P ∧ x ∈ Q ∧ x ≠ 1 ∧ orderOf x = 3 ∧
      Nat.card (Subgroup.centralizer ({x} : Set G)) = 36 ∧
      τ * τ = 1 ∧ τ ∉ P ∧ (τ * x * τ⁻¹) ∈ P ∧
      (∀ R : Sylow 3 G, x * (τ * x * τ⁻¹) ∈ R → R = P) ∧
      (∀ R : Sylow 3 G, x * (τ * x * τ⁻¹)⁻¹ ∈ R → R = P) ∧
      x * (τ * x * τ⁻¹) ≠ 1 ∧ x * (τ * x * τ⁻¹)⁻¹ ≠ 1 ∧
      orderOf (x * (τ * x * τ⁻¹)) = 3 ∧ orderOf (x * (τ * x * τ⁻¹)⁻¹) = 3 ∧
      τ * (x * (τ * x * τ⁻¹)) * τ⁻¹ = x * (τ * x * τ⁻¹) ∧
      τ * (x * (τ * x * τ⁻¹)⁻¹) * τ⁻¹ = (x * (τ * x * τ⁻¹)⁻¹)⁻¹ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
  have hex : ∃ x : G, x ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) ∧ x ≠ 1 := by
    by_contra hall; push Not at hall
    apply hbot
    rw [Subgroup.eq_bot_iff_forall]
    exact hall
  obtain ⟨x, ⟨hxP, hxQ⟩, hx1⟩ := hex
  have hx_ord : orderOf x = 3 := by
    have hd : orderOf x ∣ 9 := by
      have h1 := sylow_orderOf_dvd_card P hxP
      rwa [card_sylow_three_sub hG P] at h1
    have hgt1 : 1 < orderOf x := by
      by_contra hle
      have ho0 : 0 < orderOf x := orderOf_pos x
      exact hx1 (orderOf_eq_one_iff.mp (by omega))
    have hne9 : orderOf x ≠ 9 := by
      intro h9
      have hleP : Subgroup.zpowers x ≤ P := Subgroup.zpowers_le.mpr hxP
      have hleQ : Subgroup.zpowers x ≤ Q := Subgroup.zpowers_le.mpr hxQ
      have hcz : Nat.card (Subgroup.zpowers x) = 9 := by rw [Nat.card_zpowers, h9]
      have hPeq := card_subgroup_eq_of_le_of_card_eq hleP (hcz.trans (card_sylow_three_sub hG P).symm)
      have hQeq := card_subgroup_eq_of_le_of_card_eq hleQ (hcz.trans (card_sylow_three_sub hG Q).symm)
      exact hne (Sylow.ext (hPeq.symm.trans hQeq))
    have hle9 : orderOf x ≤ 9 := Nat.le_of_dvd (by decide) hd
    interval_cases h : orderOf x <;> simp at hd <;> omega
  let Cx := Subgroup.centralizer ({x} : Set G)
  have hP_le_Cx : (P : Subgroup G) ≤ Cx := by
    intro a ha y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact sylow_three_comm hG P hxP ha
  have hQ_le_Cx : (Q : Subgroup G) ≤ Cx := by
    intro a ha y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact sylow_three_comm hG Q hxQ ha
  have hCx_ne_top : Cx ≠ ⊤ := centralizer_ne_top hnc hx1
  have hCx_idx_ge9 : 9 ≤ Cx.index := no_proper_subgroup_index_le_eight hG Cx hCx_ne_top
  have hCx_card_le : Nat.card Cx ≤ 56 := by
    have hm := natCard_mul_index Cx
    rw [hG] at hm; nlinarith
  have hCx_card_dvd : Nat.card Cx ∣ 504 := by
    rw [← hG]; exact Subgroup.card_subgroup_dvd_card Cx
  have h9_dvd_Cx : 9 ∣ Nat.card Cx := by
    rw [← card_sylow_three_sub hG P]; exact Subgroup.card_dvd_of_le hP_le_Cx
  -- Cx contains two distinct subgroups of order 9, so card (Sylow 3 Cx) > 1
  have hCx_sylow_gt1 : 1 < Nat.card (Sylow 3 Cx) := by
    let P' : Subgroup Cx := (P : Subgroup G).subgroupOf Cx
    let Q' : Subgroup Cx := (Q : Subgroup G).subgroupOf Cx
    have hP'_card : Nat.card P' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Cx).toEquiv).trans (card_sylow_three_sub hG P)
    have hQ'_card : Nat.card Q' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_Cx).toEquiv).trans (card_sylow_three_sub hG Q)
    have hP'_pg : IsPGroup 3 P' := IsPGroup.of_card (n := 2) (by simpa using hP'_card)
    have hQ'_pg : IsPGroup 3 Q' := IsPGroup.of_card (n := 2) (by simpa using hQ'_card)
    obtain ⟨SP, hSP⟩ := hP'_pg.exists_le_sylow
    obtain ⟨SQ, hSQ⟩ := hQ'_pg.exists_le_sylow
    have hSP_card : Nat.card SP = 9 := by
      have hdvd : Nat.card SP ∣ Nat.card Cx := Subgroup.card_subgroup_dvd_card SP.toSubgroup
      have h9dvd : 9 ∣ Nat.card SP := hP'_card ▸ Subgroup.card_dvd_of_le hSP
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp SP.isPGroup'
      have hle56 : 3 ^ k ≤ 56 := hk ▸ (Nat.le_of_dvd Nat.card_pos hdvd).trans hCx_card_le
      have hge9 : 9 ≤ 3 ^ k := hk ▸ Nat.le_of_dvd Nat.card_pos h9dvd
      have h3k_dvd : 3 ^ k ∣ 504 := hk ▸ dvd_trans hdvd hCx_card_dvd
      have hk2 : k = 2 := by
        have : k < 4 := by
          by_contra hk4; push Not at hk4
          have : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk4
          omega
        interval_cases k <;> simp_all
      rw [hk, hk2]; decide
    have hSQ_card : Nat.card SQ = 9 := by
      rw [Sylow.card_eq_multiplicity, ← Sylow.card_eq_multiplicity SP, hSP_card]
    have hP'_eq : P' = SP.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSP (hP'_card.trans hSP_card.symm)
    have hQ'_eq : Q' = SQ.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSQ (hQ'_card.trans hSQ_card.symm)
    have hSP_ne_SQ : SP ≠ SQ := by
      intro heq
      apply hne
      apply Sylow.ext
      ext a
      constructor
      · intro ha
        have haP' : (⟨a, hP_le_Cx ha⟩ : Cx) ∈ P' := ha
        rw [hP'_eq, heq, ← hQ'_eq] at haP'
        exact haP'
      · intro ha
        have haQ' : (⟨a, hQ_le_Cx ha⟩ : Cx) ∈ Q' := ha
        rw [hQ'_eq, ← heq, ← hP'_eq] at haQ'
        exact haQ'
    have : Nontrivial (Sylow 3 Cx) := ⟨⟨SP, SQ, hSP_ne_SQ⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hCx_card : Nat.card Cx = 36 := by
    have hmod := card_sylow_modEq_one 3 Cx
    obtain ⟨SP⟩ := Sylow.nonempty (p := 3) (G := Cx)
    have hSP_card : Nat.card SP = 9 := by
      have h9dvd : 9 ∣ Nat.card Cx := h9_dvd_Cx
      have h27ndvd : ¬ 27 ∣ Nat.card Cx := by
        intro h27
        have := dvd_trans h27 hCx_card_dvd
        omega
      rw [Sylow.card_eq_multiplicity]
      have hfac : (Nat.card Cx).factorization 3 = 2 := by
        have hpos : Nat.card Cx ≠ 0 := Nat.card_pos.ne'
        have hge2 : 2 ≤ (Nat.card Cx).factorization 3 :=
          ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hpos).mp h9dvd)
        have hlt3 : ¬ 3 ≤ (Nat.card Cx).factorization 3 := fun h3 =>
          h27ndvd ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hpos).mpr h3)
        omega
      rw [hfac]; decide
    have hdvd_s : Nat.card (Sylow 3 Cx) ∣ Nat.card Cx / 9 := by
      rw [Sylow.card_eq_index_normalizer SP]
      have hm := natCard_mul_index (Subgroup.normalizer (SP : Set Cx))
      have h9 : 9 ∣ Nat.card (Subgroup.normalizer (SP : Set Cx)) := hSP_card ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
      obtain ⟨k, hk⟩ := h9
      obtain ⟨m, hm'⟩ := h9_dvd_Cx
      rw [hk, hm'] at hm
      have hkm : k * (Subgroup.normalizer (SP : Set Cx)).index = m := by nlinarith
      have hdiv : Nat.card Cx / 9 = m := by rw [hm']; omega
      rw [hdiv]
      exact ⟨k, by linarith⟩
    have hge4 : 4 ≤ Nat.card (Sylow 3 Cx) := by
      have : Nat.card (Sylow 3 Cx) % 3 = 1 := hmod
      omega
    have hdiv_ge4 : 4 ≤ Nat.card Cx / 9 := by
      have hpos : 0 < Nat.card Cx := Nat.card_pos
      have h9le : 9 ≤ Nat.card Cx := Nat.le_of_dvd hpos h9_dvd_Cx
      have hqpos : 0 < Nat.card Cx / 9 := by omega
      have := Nat.le_of_dvd hqpos hdvd_s
      omega
    have hCx_ge36 : 36 ≤ Nat.card Cx := by omega
    interval_cases h : Nat.card Cx <;> simp_all
  -- Hence N_G(⟨x⟩) = Cx (since 36 ∣ |N_G(⟨x⟩)| ≤ 56)
  have hNx_eq_Cx : (Subgroup.normalizer (Subgroup.zpowers x : Set G)) = Cx := by
    have hle : Cx ≤ (Subgroup.normalizer (Subgroup.zpowers x : Set G)) := by
      intro g hg
      rw [Subgroup.mem_normalizer_iff]
      intro y
      have hcomm : Commute g x := (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
      constructor
      · intro hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have : g * x ^ k * g⁻¹ = x ^ k := by
          rw [(hcomm.zpow_right k).eq, mul_inv_cancel_right]
        rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      · intro hy
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
        have : y = x ^ k := by
          calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
            _ = g⁻¹ * x ^ k * g := by rw [← hk]
            _ = x ^ k := by
              have hcomm' : Commute g⁻¹ x := hcomm.inv_left
              rw [(hcomm'.zpow_right k).eq]; group
        rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    have hNx_ne : (Subgroup.normalizer (Subgroup.zpowers x : Set G)) ≠ ⊤ := by
      intro htop
      have hnorm : (Subgroup.zpowers x).Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) hnorm with hbot | htop'
      · have h3 : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hx_ord]
        rw [hbot, Subgroup.card_bot] at h3; omega
      · have h3 : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hx_ord]
        rw [htop', Subgroup.card_top, hG] at h3; omega
    have hge9 := no_proper_subgroup_index_le_eight hG (Subgroup.normalizer (Subgroup.zpowers x : Set G)) hNx_ne
    have hle56 : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set G)) ≤ 56 := by
      have hm := natCard_mul_index (Subgroup.normalizer (Subgroup.zpowers x : Set G))
      rw [hG] at hm; nlinarith
    have h36dvd : 36 ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set G)) :=
      hCx_card ▸ Subgroup.card_dvd_of_le hle
    have hcard_eq : Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set G)) = 36 := by
      obtain ⟨k, hk⟩ := h36dvd
      have hk1 : k = 1 := by
        have hpos : 0 < Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set G)) := Nat.card_pos
        omega
      omega
    exact (card_subgroup_eq_of_le_of_card_eq hle (hCx_card.trans hcard_eq.symm)).symm
  -- |N_G(P)| = 18 and |Cx ⊓ N_G(P)| = 9, so N_G(P) has an involution τ ∉ Cx
  have hNP_card : Nat.card (Subgroup.normalizer (P : Set G)) = 18 := by
    have hm := natCard_mul_index (Subgroup.normalizer (P : Set G))
    rw [← Sylow.card_eq_index_normalizer P, card_sylow_three hG, hG] at hm
    omega
  have hCx_inf_NP : Cx ⊓ (Subgroup.normalizer (P : Set G)) = (P : Subgroup G) := by
    have hle : (P : Subgroup G) ≤ Cx ⊓ (Subgroup.normalizer (P : Set G)) := le_inf hP_le_Cx Subgroup.le_normalizer
    have hcard_dvd : Nat.card (Cx ⊓ (Subgroup.normalizer (P : Set G)) : Subgroup G) ∣ 18 :=
      hNP_card ▸ Subgroup.card_dvd_of_le inf_le_right
    have hcard_ne18 : Nat.card (Cx ⊓ (Subgroup.normalizer (P : Set G)) : Subgroup G) ≠ 18 := by
      intro h18
      let P' : Subgroup Cx := (P : Subgroup G).subgroupOf Cx
      have hP'_card : Nat.card P' = 9 :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Cx).toEquiv).trans (card_sylow_three_sub hG P)
      have hP'_pg : IsPGroup 3 P' := IsPGroup.of_card (n := 2) (by rw [hP'_card]; rfl)
      obtain ⟨SP, hSP⟩ := hP'_pg.exists_le_sylow
      have hSP_card : Nat.card SP = 9 := by
        rw [Sylow.card_eq_multiplicity, hCx_card]
        have h36 : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by decide
        rw [h36, Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
      have hP'_eq : P' = SP.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSP (hP'_card.trans hSP_card.symm)
      have hNP_le_Cx : (Subgroup.normalizer (P : Set G)) ≤ Cx := by
        have heq := card_subgroup_eq_of_le_of_card_eq (inf_le_right : Cx ⊓ (Subgroup.normalizer (P : Set G)) ≤ (Subgroup.normalizer (P : Set G)))
          (h18.trans hNP_card.symm)
        exact (inf_eq_right.mp heq)
      have hleN : (Subgroup.normalizer (P : Set G)).subgroupOf Cx ≤ (Subgroup.normalizer (SP : Set Cx)) := by
        intro g hg
        change g ∈ Subgroup.normalizer (SP.toSubgroup : Set Cx)
        rw [Subgroup.mem_normalizer_iff]
        intro y
        rw [← hP'_eq]
        exact Subgroup.mem_normalizer_iff.mp hg y.1
      have h18_dvd : 18 ∣ Nat.card (Subgroup.normalizer (SP : Set Cx)) := by
        have hcard_sub : Nat.card ((Subgroup.normalizer (P : Set G)).subgroupOf Cx) = 18 :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNP_le_Cx).toEquiv).trans hNP_card
        rw [← hcard_sub]; exact Subgroup.card_dvd_of_le hleN
      have hm := natCard_mul_index (Subgroup.normalizer (SP : Set Cx))
      rw [← Sylow.card_eq_index_normalizer SP, hCx_card] at hm
      have hmod := card_sylow_modEq_one 3 Cx
      have hgt1 := hCx_sylow_gt1
      obtain ⟨k, hk⟩ := h18_dvd
      rw [hk] at hm
      have hkpos : 0 < k := by by_contra h0; simp [show k = 0 by omega] at hm
      have : Nat.card (Sylow 3 Cx) ≤ 2 := by nlinarith
      have : Nat.card (Sylow 3 Cx) % 3 = 1 := hmod
      omega
    have h9dvd : 9 ∣ Nat.card (Cx ⊓ (Subgroup.normalizer (P : Set G)) : Subgroup G) :=
      (card_sylow_three_sub hG P) ▸ Subgroup.card_dvd_of_le hle
    have hcard9 : Nat.card (Cx ⊓ (Subgroup.normalizer (P : Set G)) : Subgroup G) = 9 := by
      have hle18 : Nat.card (Cx ⊓ (Subgroup.normalizer (P : Set G)) : Subgroup G) ≤ 18 := Nat.le_of_dvd (by decide) hcard_dvd
      interval_cases h : Nat.card (Cx ⊓ (Subgroup.normalizer (P : Set G)) : Subgroup G) <;> simp at h9dvd hcard_dvd <;> omega
    exact (card_subgroup_eq_of_le_of_card_eq hle ((card_sylow_three_sub hG P).trans hcard9.symm)).symm
  -- Pick involution τ ∈ N_G(P)
  obtain ⟨τN, hτN⟩ := exists_elem_order_prime (p := 2) (G := Subgroup.normalizer (P : Set G)) (by decide) (by rw [hNP_card]; decide)
  let τ : G := τN.1
  have hτ_mem : τ ∈ (Subgroup.normalizer (P : Set G)) := τN.2
  have hτ_ord : orderOf τ = 2 := (Subgroup.orderOf_coe τN).trans hτN
  have hτ_sq : τ * τ = 1 := by
    have : τ ^ 2 = 1 := hτ_ord ▸ pow_orderOf_eq_one τ
    simpa [sq] using this
  have hτ_inv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hτ_sq
  have hτ_not_P : τ ∉ P := by
    intro hτP
    have hd : orderOf τ ∣ 9 := (card_sylow_three_sub hG P) ▸ sylow_orderOf_dvd_card P hτP
    rw [hτ_ord] at hd; omega
  have hτ_not_Cx : τ ∉ Cx := fun h => hτ_not_P (by
    have hmem : τ ∈ (P : Subgroup G) := by rw [← hCx_inf_NP]; exact ⟨h, hτ_mem⟩
    exact hmem)
  -- y := τ * x * τ⁻¹ ∈ P \ ⟨x⟩
  let y : G := τ * x * τ⁻¹
  have hyP : y ∈ P := (Subgroup.mem_normalizer_iff.mp hτ_mem x).mp hxP
  have hy_not_zp : y ∉ Subgroup.zpowers x := by
    intro hyzp
    apply hτ_not_Cx
    rw [← hNx_eq_Cx, Subgroup.mem_normalizer_iff]
    intro u
    constructor
    · intro hu
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      rw [← conj_zpow]
      exact (Subgroup.zpowers x).zpow_mem hyzp k
    · intro hu
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
      have hu_eq : u = y ^ k := by
        calc u = τ⁻¹ * (τ * u * τ⁻¹) * τ := by group
          _ = τ⁻¹ * x ^ k * τ := by rw [← hk]
          _ = τ * x ^ k * τ⁻¹ := by rw [hτ_inv]
          _ = y ^ k := by rw [← conj_zpow]
      rw [hu_eq]
      exact (Subgroup.zpowers x).zpow_mem hyzp k
  -- Let z := x * y, w := x * y⁻¹
  have hxy_comm : x * y = y * x := sylow_three_comm hG P hxP hyP
  have hx3 : x ^ 3 = 1 := hx_ord ▸ pow_orderOf_eq_one x
  have hy3 : y ^ 3 = 1 := by
    have : orderOf y = 3 := (conj_orderOf τ x).trans hx_ord
    exact this ▸ pow_orderOf_eq_one y
  have hτy : τ * y * τ⁻¹ = x := by
    calc τ * (τ * x * τ⁻¹) * τ⁻¹ = (τ * τ) * x * (τ * τ) := by rw [hτ_inv]; group
      _ = x := by rw [hτ_sq, one_mul, mul_one]
  let z : G := x * y
  let w : G := x * y⁻¹
  have hzP : z ∈ P := P.mul_mem hxP hyP
  have hwP : w ∈ P := P.mul_mem hxP (P.inv_mem hyP)
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right hz1
    exact hy_not_zp (hyx ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers x))
  have hw_ne1 : w ≠ 1 := by
    intro hw1
    have hyx : y = x := (mul_inv_eq_one.mp hw1).symm
    exact hy_not_zp (hyx ▸ Subgroup.mem_zpowers x)
  have hz3 : z ^ 3 = 1 := by
    dsimp [z]; rw [Commute.mul_pow hxy_comm, hx3, hy3, one_mul]
  have hw3 : w ^ 3 = 1 := by
    have hcomm_inv : Commute x y⁻¹ := Commute.inv_right hxy_comm
    dsimp [w]; rw [Commute.mul_pow hcomm_inv, hx3, inv_pow, hy3, inv_one, one_mul]
  have hz_ord : orderOf z = 3 := orderOf_eq_prime_of_ne_one (by decide) hz_ne1 hz3
  have hw_ord : orderOf w = 3 := orderOf_eq_prime_of_ne_one (by decide) hw_ne1 hw3
  have hτz : τ * z * τ⁻¹ = z := by
    calc τ * (x * y) * τ⁻¹ = (τ * x * τ⁻¹) * (τ * y * τ⁻¹) := by group
      _ = y * x := by rw [hτy]
      _ = x * y := hxy_comm.symm
  have hτw : τ * w * τ⁻¹ = w⁻¹ := by
    calc τ * (x * y⁻¹) * τ⁻¹ = (τ * x * τ⁻¹) * (τ * y * τ⁻¹)⁻¹ := by group
      _ = y * x⁻¹ := by rw [hτy]
      _ = (x * y⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
  -- Helper: any element u ∈ P of order 3 whose centralizer has no Sylow 3-subgroup other than P
  -- lies in a UNIQUE Sylow 3-subgroup of G!
  -- Show z lies in unique Sylow 3-subgroup P:
  have hz_uniq : ∀ R : Sylow 3 G, z ∈ R → R = P := by
    intro R hzR
    let Cz := Subgroup.centralizer ({z} : Set G)
    have hP_le_Cz : (P : Subgroup G) ≤ Cz := fun a ha u hu =>
      Set.mem_singleton_iff.mp hu ▸ sylow_three_comm hG P hzP ha
    have hR_le_Cz : (R : Subgroup G) ≤ Cz := fun a ha u hu =>
      Set.mem_singleton_iff.mp hu ▸ sylow_three_comm hG R hzR ha
    have hτ_Cz : τ ∈ Cz := fun u hu => by
      rw [Set.mem_singleton_iff.mp hu]
      calc z * τ = (τ * z * τ⁻¹) * τ := by rw [hτz]
        _ = τ * z := by group
    have hNP_le_Cz : (Subgroup.normalizer (P : Set G)) ≤ Cz := by
      let K := (P : Subgroup G) ⊔ Subgroup.zpowers τ
      have hK_le_NP : K ≤ (Subgroup.normalizer (P : Set G)) := sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hτ_mem)
      have hK_le_Cz : K ≤ Cz := sup_le hP_le_Cz (Subgroup.zpowers_le.mpr hτ_Cz)
      have h9dvd : 9 ∣ Nat.card K := (card_sylow_three_sub hG P) ▸ Subgroup.card_dvd_of_le le_sup_left
      have h18dvd : Nat.card K ∣ 18 := hNP_card ▸ Subgroup.card_dvd_of_le hK_le_NP
      have hne9 : Nat.card K ≠ 9 := by
        intro h9
        have hKP := card_subgroup_eq_of_le_of_card_eq (le_sup_left : (P : Subgroup G) ≤ K)
          ((card_sylow_three_sub hG P).trans h9.symm)
        have hmem : τ ∈ (P : Subgroup G) := hKP.symm ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers τ)
        exact hτ_not_P hmem
      have hK18 : Nat.card K = 18 := by
        have hle18 : Nat.card K ≤ 18 := Nat.le_of_dvd (by decide) h18dvd
        interval_cases h : Nat.card K <;> simp at h9dvd h18dvd <;> omega
      have hK_eq : K = (Subgroup.normalizer (P : Set G)) := card_subgroup_eq_of_le_of_card_eq hK_le_NP (hK18.trans hNP_card.symm)
      exact hK_eq ▸ hK_le_Cz
    have hCz_ne : Cz ≠ ⊤ := centralizer_ne_top hnc hz_ne1
    have hCz_le56 : Nat.card Cz ≤ 56 := by
      have hm := natCard_mul_index Cz
      have h9 := no_proper_subgroup_index_le_eight hG Cz hCz_ne
      rw [hG] at hm; nlinarith
    have h18_dvd_Cz : 18 ∣ Nat.card Cz := hNP_card ▸ Subgroup.card_dvd_of_le hNP_le_Cz
    have hCz_dvd : Nat.card Cz ∣ 504 := by rw [← hG]; exact Subgroup.card_subgroup_dvd_card Cz
    have hCz_card : Nat.card Cz = 18 ∨ Nat.card Cz = 36 := by
      interval_cases h : Nat.card Cz <;> simp at h18_dvd_Cz hCz_dvd <;> omega
    let P' : Subgroup Cz := (P : Subgroup G).subgroupOf Cz
    let R' : Subgroup Cz := (R : Subgroup G).subgroupOf Cz
    have hP'_card : Nat.card P' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Cz).toEquiv).trans (card_sylow_three_sub hG P)
    have hR'_card : Nat.card R' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le_Cz).toEquiv).trans (card_sylow_three_sub hG R)
    obtain ⟨SP, hSP⟩ := (IsPGroup.of_card (p := 3) (n := 2) (by rw [hP'_card]; rfl)).exists_le_sylow
    obtain ⟨SR, hSR⟩ := (IsPGroup.of_card (p := 3) (n := 2) (by rw [hR'_card]; rfl)).exists_le_sylow
    have hSP_card : Nat.card SP = 9 := by
      rw [Sylow.card_eq_multiplicity]
      rcases hCz_card with h18 | h36
      · rw [h18]
        have h18' : (18 : ℕ) = 2 ^ 1 * 3 ^ 2 := by decide
        rw [h18', Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
      · rw [h36]
        have h36' : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by decide
        rw [h36', Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
    have hSR_card : Nat.card SR = 9 := by
      rw [Sylow.card_eq_multiplicity, ← Sylow.card_eq_multiplicity SP, hSP_card]
    have hP'_eq : P' = SP.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSP (hP'_card.trans hSP_card.symm)
    have hR'_eq : R' = SR.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSR (hR'_card.trans hSR_card.symm)
    have h18_dvd_NSP : 18 ∣ Nat.card (Subgroup.normalizer (SP : Set Cz)) := by
      have hle : (Subgroup.normalizer (P : Set G)).subgroupOf Cz ≤ (Subgroup.normalizer (SP : Set Cz)) := by
        intro g hg
        change g ∈ Subgroup.normalizer (SP.toSubgroup : Set Cz)
        rw [Subgroup.mem_normalizer_iff]
        intro u
        rw [← hP'_eq]
        exact Subgroup.mem_normalizer_iff.mp hg u.1
      have hcard_sub : Nat.card ((Subgroup.normalizer (P : Set G)).subgroupOf Cz) = 18 :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNP_le_Cz).toEquiv).trans hNP_card
      rw [← hcard_sub]; exact Subgroup.card_dvd_of_le hle
    have hsy_one : Nat.card (Sylow 3 Cz) = 1 := by
      have hm := natCard_mul_index (Subgroup.normalizer (SP : Set Cz))
      rw [← Sylow.card_eq_index_normalizer SP] at hm
      obtain ⟨k, hk⟩ := h18_dvd_NSP
      rw [hk] at hm
      have hmod := card_sylow_modEq_one 3 Cz
      have hpos : 0 < Nat.card (Sylow 3 Cz) := Nat.card_pos
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rcases hCz_card with h | h <;> rw [h, hk0] at hm <;> omega
      have hle2 : Nat.card (Sylow 3 Cz) ≤ 2 := by
        have h18n : 18 * Nat.card (Sylow 3 Cz) ≤ 36 := by
          have hle_hm : 18 * Nat.card (Sylow 3 Cz) ≤ 18 * k * Nat.card (Sylow 3 Cz) := by
            calc 18 * Nat.card (Sylow 3 Cz) = 18 * 1 * Nat.card (Sylow 3 Cz) := by ring
              _ ≤ 18 * k * Nat.card (Sylow 3 Cz) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkpos)
          rcases hCz_card with h | h <;> rw [h] at hm <;> omega
        omega
      have : Nat.card (Sylow 3 Cz) % 3 = 1 := hmod
      omega
    have hsub : Subsingleton (Sylow 3 Cz) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hSR_eq : SR = SP := Subsingleton.elim SR SP
    apply Sylow.ext
    ext a
    constructor
    · intro ha
      have haR' : (⟨a, hR_le_Cz ha⟩ : Cz) ∈ R' := ha
      rw [hR'_eq, hSR_eq, ← hP'_eq] at haR'
      exact haR'
    · intro ha
      have haP' : (⟨a, hP_le_Cz ha⟩ : Cz) ∈ P' := ha
      rw [hP'_eq, ← hSR_eq, ← hR'_eq] at haP'
      exact haP'
  -- Show w also lies in unique Sylow 3-subgroup P:
  have hw_uniq : ∀ R : Sylow 3 G, w ∈ R → R = P := by
    intro R hwR
    let Cw := Subgroup.centralizer ({w} : Set G)
    have hP_le_Cw : (P : Subgroup G) ≤ Cw := fun a ha u hu =>
      Set.mem_singleton_iff.mp hu ▸ sylow_three_comm hG P hwP ha
    have hR_le_Cw : (R : Subgroup G) ≤ Cw := fun a ha u hu =>
      Set.mem_singleton_iff.mp hu ▸ sylow_three_comm hG R hwR ha
    -- τ ∈ N_G(⟨w⟩) \ Cw, so |Cw| < |N_G(⟨w⟩)| ≤ 56, hence |Cw| ≤ 28, so |Cw| ∈ {9, 18}!
    have hCw_le_Nw : Cw ≤ (Subgroup.normalizer (Subgroup.zpowers w : Set G)) := by
      intro g hg
      rw [Subgroup.mem_normalizer_iff]
      intro u
      have hcomm : Commute g w := (Subgroup.mem_centralizer_iff.mp hg w rfl).symm
      constructor
      · intro hu
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
        have : g * w ^ k * g⁻¹ = w ^ k := by
          rw [(hcomm.zpow_right k).eq, mul_inv_cancel_right]
        rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      · intro hu
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
        have hcomm' : Commute g⁻¹ w := hcomm.inv_left
        have : u = w ^ k := by
          calc u = g⁻¹ * (g * u * g⁻¹) * g := by group
            _ = g⁻¹ * w ^ k * g := by rw [← hk]
            _ = w ^ k := by rw [(hcomm'.zpow_right k).eq]; group
        rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    have hτ_Nw : τ ∈ (Subgroup.normalizer (Subgroup.zpowers w : Set G)) := by
      rw [Subgroup.mem_normalizer_iff]
      intro u
      constructor
      · intro hu
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
        rw [← conj_zpow, hτw]
        exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers w)) k
      · intro hu
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
        have : u = (w⁻¹) ^ k := by
          calc u = τ⁻¹ * (τ * u * τ⁻¹) * τ := by group
            _ = τ⁻¹ * w ^ k * τ := by rw [← hk]
            _ = τ * w ^ k * τ⁻¹ := by rw [hτ_inv]
            _ = (τ * w * τ⁻¹) ^ k := by rw [← conj_zpow]
            _ = (w⁻¹) ^ k := by rw [hτw]
        rw [this]
        exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers w)) k
    have hτ_not_Cw : τ ∉ Cw := by
      intro hτCw
      have hcomm : τ * w = w * τ := (Subgroup.mem_centralizer_iff.mp hτCw w rfl).symm
      have heq : w = w⁻¹ := by
        calc w = τ * w * τ⁻¹ := by rw [hcomm, mul_inv_cancel_right]
          _ = w⁻¹ := hτw
      have hw2 : w ^ 2 = 1 := by
        calc w ^ 2 = w * w := sq w
          _ = w * w⁻¹ := by rw [← heq]
          _ = 1 := mul_inv_cancel w
      have : 3 ∣ 2 := hw_ord ▸ orderOf_dvd_of_pow_eq_one hw2
      omega
    have hNw_ne : (Subgroup.normalizer (Subgroup.zpowers w : Set G)) ≠ ⊤ := by
      intro htop
      have hnorm : (Subgroup.zpowers w).Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers w) hnorm with hbot | htop'
      · have h3 : Nat.card (Subgroup.zpowers w) = 3 := by rw [Nat.card_zpowers, hw_ord]
        rw [hbot, Subgroup.card_bot] at h3; omega
      · have h3 : Nat.card (Subgroup.zpowers w) = 3 := by rw [Nat.card_zpowers, hw_ord]
        rw [htop', Subgroup.card_top, hG] at h3; omega
    have hNw_le56 : Nat.card (Subgroup.normalizer (Subgroup.zpowers w : Set G)) ≤ 56 := by
      have hm := natCard_mul_index (Subgroup.normalizer (Subgroup.zpowers w : Set G))
      have h9 := no_proper_subgroup_index_le_eight hG (Subgroup.normalizer (Subgroup.zpowers w : Set G)) hNw_ne
      rw [hG] at hm; nlinarith
    have hCw_lt : Nat.card Cw < Nat.card (Subgroup.normalizer (Subgroup.zpowers w : Set G)) := by
      have hdvd := Subgroup.card_dvd_of_le hCw_le_Nw
      have hne_eq : Nat.card Cw ≠ Nat.card (Subgroup.normalizer (Subgroup.zpowers w : Set G)) := by
        intro heq
        have hEq := card_subgroup_eq_of_le_of_card_eq hCw_le_Nw heq
        exact hτ_not_Cw (hEq ▸ hτ_Nw)
      exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd) hne_eq
    have hCw_dvd_Nw := Subgroup.card_dvd_of_le hCw_le_Nw
    have hCw_le28 : Nat.card Cw ≤ 28 := by
      obtain ⟨k, hk⟩ := hCw_dvd_Nw
      have hk2 : 2 ≤ k := by
        have hpos : 0 < Nat.card Cw := Nat.card_pos
        nlinarith
      nlinarith
    have h9_dvd_Cw : 9 ∣ Nat.card Cw := (card_sylow_three_sub hG P) ▸ Subgroup.card_dvd_of_le hP_le_Cw
    have hCw_dvd : Nat.card Cw ∣ 504 := by rw [← hG]; exact Subgroup.card_subgroup_dvd_card Cw
    have hCw_card : Nat.card Cw = 9 ∨ Nat.card Cw = 18 := by
      interval_cases h : Nat.card Cw <;> simp at h9_dvd_Cw hCw_dvd <;> omega
    let P' : Subgroup Cw := (P : Subgroup G).subgroupOf Cw
    let R' : Subgroup Cw := (R : Subgroup G).subgroupOf Cw
    have hP'_card : Nat.card P' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_Cw).toEquiv).trans (card_sylow_three_sub hG P)
    have hR'_card : Nat.card R' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le_Cw).toEquiv).trans (card_sylow_three_sub hG R)
    obtain ⟨SP, hSP⟩ := (IsPGroup.of_card (p := 3) (n := 2) (by rw [hP'_card]; rfl)).exists_le_sylow
    obtain ⟨SR, hSR⟩ := (IsPGroup.of_card (p := 3) (n := 2) (by rw [hR'_card]; rfl)).exists_le_sylow
    have hSP_card : Nat.card SP = 9 := by
      rw [Sylow.card_eq_multiplicity]
      rcases hCw_card with h9 | h18
      · rw [h9]
        have h9' : (9 : ℕ) = 3 ^ 2 := by decide
        rw [h9', Nat.Prime.factorization_pow (by decide)]; simp
      · rw [h18]
        have h18' : (18 : ℕ) = 2 ^ 1 * 3 ^ 2 := by decide
        rw [h18', Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
    have hSR_card : Nat.card SR = 9 := by
      rw [Sylow.card_eq_multiplicity, ← Sylow.card_eq_multiplicity SP, hSP_card]
    have hP'_eq : P' = SP.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSP (hP'_card.trans hSP_card.symm)
    have hR'_eq : R' = SR.toSubgroup := card_subgroup_eq_of_le_of_card_eq hSR (hR'_card.trans hSR_card.symm)
    have hsy_one : Nat.card (Sylow 3 Cw) = 1 := by
      have hm := natCard_mul_index (Subgroup.normalizer (SP : Set Cw))
      rw [← Sylow.card_eq_index_normalizer SP] at hm
      have h9dvd : 9 ∣ Nat.card (Subgroup.normalizer (SP : Set Cw)) := by
        have := Subgroup.card_dvd_of_le (Subgroup.le_normalizer : SP.toSubgroup ≤ Subgroup.normalizer (SP : Set Cw))
        rwa [hSP_card] at this
      obtain ⟨k, hk⟩ := h9dvd
      rw [hk] at hm
      have hmod := card_sylow_modEq_one 3 Cw
      have hpos : 0 < Nat.card (Sylow 3 Cw) := Nat.card_pos
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rcases hCw_card with h | h <;> rw [h, hk0] at hm <;> omega
      have hle2 : Nat.card (Sylow 3 Cw) ≤ 2 := by
        have h9n : 9 * Nat.card (Sylow 3 Cw) ≤ 18 := by
          have hle_hm : 9 * Nat.card (Sylow 3 Cw) ≤ 9 * k * Nat.card (Sylow 3 Cw) := by
            calc 9 * Nat.card (Sylow 3 Cw) = 9 * 1 * Nat.card (Sylow 3 Cw) := by ring
              _ ≤ 9 * k * Nat.card (Sylow 3 Cw) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkpos)
          rcases hCw_card with h | h <;> rw [h] at hm <;> omega
        omega
      have : Nat.card (Sylow 3 Cw) % 3 = 1 := hmod
      omega
    have hsub : Subsingleton (Sylow 3 Cw) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hSR_eq : SR = SP := Subsingleton.elim SR SP
    apply Sylow.ext
    ext a
    constructor
    · intro ha
      have haR' : (⟨a, hR_le_Cw ha⟩ : Cw) ∈ R' := ha
      rw [hR'_eq, hSR_eq, ← hP'_eq] at haR'
      exact haR'
    · intro ha
      have haP' : (⟨a, hP_le_Cw ha⟩ : Cw) ∈ P' := ha
      rw [hP'_eq, ← hSR_eq, ← hR'_eq] at haP'
      exact haP'
  exact ⟨x, τ, hxP, hxQ, hx1, hx_ord, hCx_card, hτ_sq, hτ_not_P, hyP,
    hz_uniq, hw_uniq, hz_ne1, hw_ne1, hz_ord, hw_ord, hτz, hτw⟩

private lemma sylow_three_disjoint (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G)
    {P Q : Sylow 3 G} (hne : P ≠ Q) : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
  by_contra hbot
  obtain ⟨x, τ, hxP, hxQ, hx1, hx_ord, hCx_card, hτ_sq, hτ_not_P, hyP,
    hz_uniq, hw_uniq, hz_ne1, hw_ne1, hz_ord, hw_ord, hτz, hτw⟩ :=
    sylow_three_disjoint_setup hG hnc hne hbot
  let Cx := Subgroup.centralizer ({x} : Set G)
  let y : G := τ * x * τ⁻¹
  let z : G := x * y
  let w : G := x * y⁻¹
  have hxy_comm : Commute x y := sylow_three_comm hG P hxP hyP
  have hzP : z ∈ P := P.mul_mem hxP hyP
  have hwP : w ∈ P := P.mul_mem hxP (P.inv_mem hyP)
  have hy3 : y ^ 3 = 1 := ((conj_orderOf τ x).trans hx_ord) ▸ pow_orderOf_eq_one y
  have hz3 : z ^ 3 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hw3 : w ^ 3 = 1 := hw_ord ▸ pow_orderOf_eq_one w
  -- Now count 4 disjoint sets of elements in G totaling ≥ 510 > 504!
  have hzw_comm : Commute z w := sylow_three_comm hG P hzP hwP
  have hτz_comm : Commute τ z := by
    change τ * z = z * τ
    calc τ * z = (τ * z * τ⁻¹) * τ := by group
      _ = z * τ := by rw [hτz]
  have hτw_inv : τ * w = w⁻¹ * τ := by
    calc τ * w = (τ * w * τ⁻¹) * τ := by group
      _ = w⁻¹ * τ := by rw [hτw]
  have hzw_ne : z ≠ w ∧ z ≠ w ^ 2 ∧ z ^ 2 ≠ w ∧ z ^ 2 ≠ w ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hy2 : y ^ 2 = 1 := by
        have h1 : y = y⁻¹ := mul_left_cancel h
        calc y ^ 2 = y * y := sq y
          _ = y * y⁻¹ := by rw [← h1]
          _ = 1 := mul_inv_cancel y
      have : 3 ∣ 2 := ((conj_orderOf τ x).trans hx_ord) ▸ orderOf_dvd_of_pow_eq_one hy2
      omega
    · intro h
      have h1 : x * y = x ^ 2 * (y⁻¹) ^ 2 := by
        dsimp [z, w] at h
        rw [Commute.mul_pow (Commute.inv_right hxy_comm)] at h
        exact h
      have hy3' : (y⁻¹) ^ 2 = y := by
        calc (y⁻¹) ^ 2 = y⁻¹ * y⁻¹ * (y * y * y) := by
              have : y * y * y = 1 := by simpa [pow_succ] using hy3
              rw [this, mul_one, sq]
          _ = y := by group
      rw [hy3'] at h1
      have hx1' : x = 1 := by
        have : x * 1 = x * x := by
          calc x * 1 = x * y * y⁻¹ := by group
            _ = x ^ 2 * y * y⁻¹ := by rw [h1]
            _ = x * x := by rw [pow_two]; group
        exact (mul_left_cancel this).symm
      exact hx1 hx1'
    · intro h
      have h1 : x ^ 2 * y ^ 2 = x * y⁻¹ := by
        dsimp [z, w] at h
        rw [Commute.mul_pow hxy_comm] at h
        exact h
      have hy2' : y ^ 2 = y⁻¹ := by
        calc y ^ 2 = y ^ 3 * y⁻¹ := by group
          _ = y⁻¹ := by rw [hy3, one_mul]
      rw [hy2'] at h1
      have hx1' : x = 1 := by
        have : x * x = x * 1 := by
          calc x * x = x ^ 2 * y⁻¹ * y := by rw [pow_two]; group
            _ = x * y⁻¹ * y := by rw [h1]
            _ = x * 1 := by group
        exact mul_left_cancel this
      exact hx1 hx1'
    · intro h
      have h1 : z = w := by
        have hsq := congrArg (fun u => u ^ 2) h
        rw [← pow_mul, ← pow_mul] at hsq
        have h4 : ∀ u : G, u ^ 3 = 1 → u ^ 4 = u := fun u hu => by
          rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hu, one_mul, pow_one]
        rw [h4 z hz3, h4 w hw3] at hsq
        exact hsq
      have hy2 : y ^ 2 = 1 := by
        have h2 : y = y⁻¹ := mul_left_cancel h1
        calc y ^ 2 = y * y := sq y
          _ = y * y⁻¹ := by rw [← h2]
          _ = 1 := mul_inv_cancel y
      have : 3 ∣ 2 := ((conj_orderOf τ x).trans hx_ord) ▸ orderOf_dvd_of_pow_eq_one hy2
      omega
  have hsq_u : ∀ (i : Fin 3) (j : Fin 2),
      (w ^ i.val * τ * z ^ (j.val + 1)) ^ 2 = z ^ (2 * (j.val + 1)) := by
    intro i j
    have hwi_inv : τ * w ^ i.val = (w⁻¹) ^ i.val * τ := by
      induction i.val with
      | zero => simp
      | succ n ih => rw [pow_succ', ← mul_assoc, hτw_inv, mul_assoc, ih, ← mul_assoc, pow_succ']
    have hwi_sq : (w ^ i.val * τ) ^ 2 = 1 := by
      rw [sq, mul_assoc (w ^ i.val) τ, ← mul_assoc τ (w ^ i.val), hwi_inv]
      calc w ^ i.val * ((w⁻¹) ^ i.val * τ * τ)
          = (w ^ i.val * (w⁻¹) ^ i.val) * (τ * τ) := by group
        _ = 1 := by rw [← Commute.mul_pow (Commute.inv_right (Commute.refl w)),
            mul_inv_cancel, one_pow, hτ_sq, one_mul]
    have hcomm_u : Commute (w ^ i.val * τ) (z ^ (j.val + 1)) :=
      (((hzw_comm.symm).pow_left i.val).mul_left hτz_comm).pow_right (j.val + 1)
    rw [Commute.mul_pow hcomm_u, hwi_sq, one_mul, ← pow_mul, mul_comm]
  have hcube_u : ∀ (i : Fin 3) (j : Fin 2),
      (w ^ i.val * τ * z ^ (j.val + 1)) ^ 3 = w ^ i.val * τ := by
    intro i j
    have hwi_inv : τ * w ^ i.val = (w⁻¹) ^ i.val * τ := by
      induction i.val with
      | zero => simp
      | succ n ih => rw [pow_succ', ← mul_assoc, hτw_inv, mul_assoc, ih, ← mul_assoc, pow_succ']
    have hwi_sq : (w ^ i.val * τ) ^ 2 = 1 := by
      rw [sq, mul_assoc (w ^ i.val) τ, ← mul_assoc τ (w ^ i.val), hwi_inv]
      calc w ^ i.val * ((w⁻¹) ^ i.val * τ * τ)
          = (w ^ i.val * (w⁻¹) ^ i.val) * (τ * τ) := by group
        _ = 1 := by rw [← Commute.mul_pow (Commute.inv_right (Commute.refl w)),
            mul_inv_cancel, one_pow, hτ_sq, one_mul]
    have hcomm_u : Commute (w ^ i.val * τ) (z ^ (j.val + 1)) :=
      (((hzw_comm.symm).pow_left i.val).mul_left hτz_comm).pow_right (j.val + 1)
    have h3l : (w ^ i.val * τ) ^ 3 = w ^ i.val * τ := by rw [pow_succ, hwi_sq, one_mul]
    have h3r : (z ^ (j.val + 1)) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm (j.val + 1) 3, pow_mul, hz3, one_pow]
    rw [Commute.mul_pow hcomm_u, h3l, h3r, mul_one]
  -- Map (R : Sylow 3 G) × (Fin 3 × Fin 2) → {g : G // orderOf g = 6}
  let gOf (R : Sylow 3 G) : G := (MulAction.exists_smul_eq G P R).choose
  have hgOf (R : Sylow 3 G) : gOf R • P = R := (MulAction.exists_smul_eq G P R).choose_spec
  let mk6 : Sylow 3 G × Fin 3 × Fin 2 → {g : G // orderOf g = 6} := fun ⟨R, i, j⟩ =>
    let u := w ^ i.val * τ * z ^ (j.val + 1)
    ⟨gOf R * u * (gOf R)⁻¹, by
      rw [conj_orderOf]
      have hu2 : u ^ 2 = z ^ (2 * (j.val + 1)) := hsq_u i j
      have hu3 : u ^ 3 = w ^ i.val * τ := hcube_u i j
      have hu6 : u ^ 6 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hu2, ← pow_mul,
          show 2 * (j.val + 1) * 3 = 3 * (2 * (j.val + 1)) by ring, pow_mul, hz3, one_pow]
      have hu2_ne : u ^ 2 ≠ 1 := by
        rw [hu2]
        intro h1
        have h3dvd : 3 ∣ 2 * (j.val + 1) := hz_ord ▸ orderOf_dvd_of_pow_eq_one h1
        have hj : j.val < 2 := j.2
        omega
      have hu3_ne : u ^ 3 ≠ 1 := by
        rw [hu3]
        intro h1
        have hτin : τ ∈ P := by
          have hinv : τ = (w ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right h1
          rw [hinv]; exact P.inv_mem (P.pow_mem hwP i.val)
        exact hτ_not_P hτin
      have hd : orderOf u ∣ 6 := orderOf_dvd_of_pow_eq_one hu6
      have hpos : 0 < orderOf u := orderOf_pos u
      have hle6 : orderOf u ≤ 6 := Nat.le_of_dvd (by decide) hd
      interval_cases h : orderOf u
      · exact absurd (by rw [← h, pow_orderOf_eq_one] : u ^ 1 = 1) (fun h1 => hu2_ne (by rw [sq, show u = 1 by simpa using h1, one_mul]))
      · exact absurd (h ▸ pow_orderOf_eq_one u) hu2_ne
      · exact absurd (h ▸ pow_orderOf_eq_one u) hu3_ne
      · omega
      · omega
      · rfl⟩
  have hmk6_inj : Function.Injective mk6 := by
    rintro ⟨R₁, i₁, j₁⟩ ⟨R₂, i₂, j₂⟩ h
    have hval : gOf R₁ * (w ^ i₁.val * τ * z ^ (j₁.val + 1)) * (gOf R₁)⁻¹ =
        gOf R₂ * (w ^ i₂.val * τ * z ^ (j₂.val + 1)) * (gOf R₂)⁻¹ := congrArg Subtype.val h
    have hsq_eq : gOf R₁ * z ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ =
        gOf R₂ * z ^ (2 * (j₂.val + 1)) * (gOf R₂)⁻¹ := by
      have := congrArg (fun a => a ^ 2) hval
      simpa only [conj_pow, hsq_u] using this
    -- z^(2*(j₁+1)) lies in P and generates ⟨z⟩, so its conjugate by gOf R₁ lies in R₁ and R₂!
    have hR12 : R₁ = R₂ := by
      have hmem2 : gOf R₁ * z ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ ∈ R₂ := by
        rw [hsq_eq]
        have : gOf R₂ * z ^ (2 * (j₂.val + 1)) * (gOf R₂)⁻¹ ∈ gOf R₂ • P :=
          ⟨z ^ (2 * (j₂.val + 1)), P.pow_mem hzP _, rfl⟩
        rwa [hgOf R₂] at this
      have hmem_back : z ^ (2 * (j₁.val + 1)) ∈ (gOf R₁)⁻¹ • R₂ := by
        refine ⟨gOf R₁ * z ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹, hmem2, ?_⟩
        change (gOf R₁)⁻¹ * (gOf R₁ * z ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹) * ((gOf R₁)⁻¹)⁻¹ = _
        group
      have hz_in : z ∈ (gOf R₁)⁻¹ • R₂ := by
        rcases j₁ with ⟨j1, hj1⟩
        interval_cases j1
        · -- 2*(0+1) = 2, so z = (z^2)^2
          have : (z ^ 2) ^ 2 = z := by
            rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, hz3, one_mul, pow_one]
          rw [← this]; exact ((gOf R₁)⁻¹ • R₂).pow_mem hmem_back 2
        · -- 2*(1+1) = 4, z^4 = z
          have : z ^ 4 = z := by
            rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hz3, one_mul, pow_one]
          simpa [this] using hmem_back
      have heqP : (gOf R₁)⁻¹ • R₂ = P := hz_uniq ((gOf R₁)⁻¹ • R₂) hz_in
      calc R₁ = gOf R₁ • P := (hgOf R₁).symm
        _ = gOf R₁ • ((gOf R₁)⁻¹ • R₂) := by rw [heqP]
        _ = R₂ := by rw [smul_smul, mul_inv_cancel, one_smul]
    subst hR12
    have hval' : w ^ i₁.val * τ * z ^ (j₁.val + 1) = w ^ i₂.val * τ * z ^ (j₂.val + 1) := by
      have h1 := congrArg (fun a => (gOf R₁)⁻¹ * a * gOf R₁) hval
      simpa [mul_assoc] using h1
    have hcube_eq : w ^ i₁.val * τ = w ^ i₂.val * τ := by
      have := congrArg (fun a => a ^ 3) hval'
      simpa only [hcube_u] using this
    have hwi_eq : w ^ i₁.val = w ^ i₂.val := mul_right_cancel hcube_eq
    have hi_eq : i₁ = i₂ := by
      have aux : ∀ u v : Fin 3, u.val ≤ v.val → w ^ u.val = w ^ v.val → u = v := by
        intro u v hle huv
        have hd : w ^ (v.val - u.val) = 1 := by
          have : w ^ u.val * w ^ (v.val - u.val) = w ^ u.val * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, huv]
          exact mul_left_cancel this
        have h3dvd := hw_ord ▸ orderOf_dvd_of_pow_eq_one hd
        ext; omega
      rcases le_total i₁.val i₂.val with hle | hle
      · exact aux i₁ i₂ hle hwi_eq
      · exact (aux i₂ i₁ hle hwi_eq.symm).symm
    subst hi_eq
    have hzj_eq : z ^ (j₁.val + 1) = z ^ (j₂.val + 1) := mul_left_cancel hval'
    have hj_eq : j₁ = j₂ := by
      have aux : ∀ u v : Fin 2, u.val ≤ v.val → z ^ (u.val + 1) = z ^ (v.val + 1) → u = v := by
        intro u v hle huv
        have hd : z ^ (v.val - u.val) = 1 := by
          have : z ^ (u.val + 1) * z ^ (v.val - u.val) = z ^ (u.val + 1) * 1 := by
            rw [← pow_add, show u.val + 1 + (v.val - u.val) = v.val + 1 by omega, mul_one, huv]
          exact mul_left_cancel this
        have h3dvd := hz_ord ▸ orderOf_dvd_of_pow_eq_one hd
        ext; omega
      rcases le_total j₁.val j₂.val with hle | hle
      · exact aux j₁ j₂ hle hzj_eq
      · exact (aux j₂ j₁ hle hzj_eq.symm).symm
    subst hj_eq
    rfl
  have hcard6 : 168 ≤ Nat.card {g : G // orderOf g = 6} := by
    have hle := Nat.card_le_card_of_injective mk6 hmk6_inj
    have hdom : Nat.card (Sylow 3 G × Fin 3 × Fin 2) = 168 := by
      rw [Nat.card_prod, Nat.card_prod, card_sylow_three hG, Nat.card_fin, Nat.card_fin]
    omega
  -- Map (R : Sylow 3 G) × Fin 4 → {g : G // orderOf g = 3 ∧ ∀ R₁ R₂ : Sylow 3 G, g ∈ R₁ → g ∈ R₂ → R₁ = R₂}
  let uniq3 := {g : G // orderOf g = 3 ∧ ∀ R₁ R₂ : Sylow 3 G, g ∈ R₁ → g ∈ R₂ → R₁ = R₂}
  let el4 : Fin 4 → G
    | ⟨0, _⟩ => z
    | ⟨1, _⟩ => z ^ 2
    | ⟨2, _⟩ => w
    | ⟨3, _⟩ => w ^ 2
  have hel4_mem : ∀ k : Fin 4, el4 k ∈ P := fun k => by
    fin_cases k
    · exact hzP
    · exact P.pow_mem hzP 2
    · exact hwP
    · exact P.pow_mem hwP 2
  have hel4_ord : ∀ k : Fin 4, orderOf (el4 k) = 3 := fun k => by
    fin_cases k
    · exact hz_ord
    · refine orderOf_eq_prime_of_ne_one (by decide) (fun h => ?_) (by rw [← pow_mul, mul_comm, pow_mul, hz3, one_pow])
      have := hz_ord ▸ orderOf_dvd_of_pow_eq_one h; omega
    · exact hw_ord
    · refine orderOf_eq_prime_of_ne_one (by decide) (fun h => ?_) (by rw [← pow_mul, mul_comm, pow_mul, hw3, one_pow])
      have := hw_ord ▸ orderOf_dvd_of_pow_eq_one h; omega
  have hel4_uniq : ∀ k : Fin 4, ∀ R : Sylow 3 G, el4 k ∈ R → R = P := fun k R hR => by
    fin_cases k
    · exact hz_uniq R hR
    · apply hz_uniq R
      change z ∈ R
      have : (z ^ 2) ^ 2 = z := by
        rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, hz3, one_mul, pow_one]
      rw [← this]; exact R.pow_mem hR 2
    · exact hw_uniq R hR
    · apply hw_uniq R
      change w ∈ R
      have : (w ^ 2) ^ 2 = w := by
        rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, hw3, one_mul, pow_one]
      rw [← this]; exact R.pow_mem hR 2
  have hel4_inj : Function.Injective el4 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    · exfalso; dsimp [el4] at hab; rw [sq] at hab
      exact hz_ne1 (mul_left_cancel (hab.symm.trans (mul_one z).symm))
    · exact absurd hab hzw_ne.1
    · exact absurd hab hzw_ne.2.1
    · exfalso; dsimp [el4] at hab; rw [sq] at hab
      exact hz_ne1 (mul_left_cancel (hab.trans (mul_one z).symm))
    · exact absurd hab hzw_ne.2.2.1
    · exact absurd hab hzw_ne.2.2.2
    · exact absurd hab.symm hzw_ne.1
    · exact absurd hab.symm hzw_ne.2.2.1
    · exfalso; dsimp [el4] at hab; rw [sq] at hab
      exact hw_ne1 (mul_left_cancel (hab.symm.trans (mul_one w).symm))
    · exact absurd hab.symm hzw_ne.2.1
    · exact absurd hab.symm hzw_ne.2.2.2
    · exfalso; dsimp [el4] at hab; rw [sq] at hab
      exact hw_ne1 (mul_left_cancel (hab.trans (mul_one w).symm))
  let mkU3 : Sylow 3 G × Fin 4 → uniq3 := fun ⟨R, k⟩ =>
    ⟨gOf R * el4 k * (gOf R)⁻¹, (conj_orderOf _ _).trans (hel4_ord k), fun R₁ R₂ h1 h2 => by
      have h1' : el4 k ∈ (gOf R)⁻¹ • R₁ :=
        ⟨gOf R * el4 k * (gOf R)⁻¹, h1, by
          change (gOf R)⁻¹ * (gOf R * el4 k * (gOf R)⁻¹) * ((gOf R)⁻¹)⁻¹ = _; group⟩
      have h2' : el4 k ∈ (gOf R)⁻¹ • R₂ :=
        ⟨gOf R * el4 k * (gOf R)⁻¹, h2, by
          change (gOf R)⁻¹ * (gOf R * el4 k * (gOf R)⁻¹) * ((gOf R)⁻¹)⁻¹ = _; group⟩
      have e1 := hel4_uniq k ((gOf R)⁻¹ • R₁) h1'
      have e2 := hel4_uniq k ((gOf R)⁻¹ • R₂) h2'
      have := congrArg (gOf R • ·) (e1.trans e2.symm)
      simpa [smul_smul] using this⟩
  have hmkU3_inj : Function.Injective mkU3 := by
    rintro ⟨R₁, k₁⟩ ⟨R₂, k₂⟩ h
    have hval : gOf R₁ * el4 k₁ * (gOf R₁)⁻¹ = gOf R₂ * el4 k₂ * (gOf R₂)⁻¹ := congrArg Subtype.val h
    have hR12 : R₁ = R₂ := by
      have hmem1 : gOf R₁ * el4 k₁ * (gOf R₁)⁻¹ ∈ R₁ := by
        have : gOf R₁ * el4 k₁ * (gOf R₁)⁻¹ ∈ gOf R₁ • P := ⟨el4 k₁, hel4_mem k₁, rfl⟩
        rwa [hgOf R₁] at this
      have hmem2 : gOf R₁ * el4 k₁ * (gOf R₁)⁻¹ ∈ R₂ := by
        rw [hval]
        have : gOf R₂ * el4 k₂ * (gOf R₂)⁻¹ ∈ gOf R₂ • P := ⟨el4 k₂, hel4_mem k₂, rfl⟩
        rwa [hgOf R₂] at this
      exact (mkU3 ⟨R₁, k₁⟩).2.2 R₁ R₂ hmem1 hmem2
    subst hR12
    have heq : el4 k₁ = el4 k₂ := by
      have h1 := congrArg (fun a => (gOf R₁)⁻¹ * a * gOf R₁) hval
      simpa [mul_assoc] using h1
    exact Prod.ext rfl (hel4_inj heq)
  have hcardU3 : 112 ≤ Nat.card uniq3 := by
    have hle := Nat.card_le_card_of_injective mkU3 hmkU3_inj
    have hdom : Nat.card (Sylow 3 G × Fin 4) = 112 := by
      rw [Nat.card_prod, card_sylow_three hG, Nat.card_fin]
    omega
  -- Conjugacy class of x has size 504 / 36 = 14, all of order 3 and NOT in uniq3!
  let nonUniq3 := {g : G // orderOf g = 3 ∧ ∃ R₁ R₂ : Sylow 3 G, R₁ ≠ R₂ ∧ g ∈ R₁ ∧ g ∈ R₂}
  have hcardNU3 : 14 ≤ Nat.card nonUniq3 := by
    let mapC : {y : G // ∃ g : G, g * x * g⁻¹ = y} → nonUniq3 := fun y =>
      ⟨y.1, by
        obtain ⟨g, hgy⟩ := y.2
        refine ⟨by rw [← hgy, conj_orderOf, hx_ord], g • P, g • Q, fun heq => hne ?_,
          ⟨x, hxP, hgy⟩, ⟨x, hxQ, hgy⟩⟩
        have := congrArg (g⁻¹ • ·) heq
        simpa [smul_smul] using this⟩
    have hmapC_inj : Function.Injective mapC := fun a b h => Subtype.ext (congrArg (fun z : nonUniq3 => z.1) h)
    have hcl := card_conjugacy_class x
    have hidx_Cx : Cx.index = 14 := by
      have hm := natCard_mul_index Cx
      rw [hCx_card, hG] at hm; omega
    have hcl14 : Nat.card {y : G // ∃ g : G, g * x * g⁻¹ = y} = 14 := hcl.trans hidx_Cx
    exact hcl14 ▸ Nat.card_le_card_of_injective mapC hmapC_inj
  -- Combine the 4 disjoint subsets of G: 216 + 168 + 112 + 14 = 510 > 504!
  let S7 : Finset G := Finset.univ.filter (fun g => orderOf g = 7)
  let S6 : Finset G := Finset.univ.filter (fun g => orderOf g = 6)
  let SU3 : Finset G := Finset.univ.filter (fun g => orderOf g = 3 ∧ ∀ R₁ R₂ : Sylow 3 G, g ∈ R₁ → g ∈ R₂ → R₁ = R₂)
  let SNU3 : Finset G := Finset.univ.filter (fun g => orderOf g = 3 ∧ ∃ R₁ R₂ : Sylow 3 G, R₁ ≠ R₂ ∧ g ∈ R₁ ∧ g ∈ R₂)
  have hS7_card : S7.card = 216 := by
    simpa [S7, Nat.card_eq_fintype_card, Fintype.card_subtype] using card_order_seven_eq hG
  have hS6_card : 168 ≤ S6.card := by
    simpa [S6, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard6
  have hSU3_card : 112 ≤ SU3.card := by
    simpa [SU3, uniq3, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcardU3
  have hSNU3_card : 14 ≤ SNU3.card := by
    simpa [SNU3, nonUniq3, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcardNU3
  have hd12 : Disjoint S7 S6 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd13 : Disjoint S7 SU3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd14 : Disjoint S7 SNU3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd23 : Disjoint S6 SU3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd24 : Disjoint S6 SNU3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd34 : Disjoint SU3 SNU3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
    obtain ⟨R₁, R₂, hne', hR₁, hR₂⟩ := h2.2
    exact hne' (h1.2 R₁ R₂ hR₁ hR₂)
  have htot : (S7 ∪ S6 ∪ SU3 ∪ SNU3).card ≤ Fintype.card G := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, ← Nat.card_eq_fintype_card, hG] at htot
  omega

private lemma card_order_three_or_nine_eq (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G) :
    Nat.card {g : G // orderOf g = 3 ∨ orderOf g = 9} = 224 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
  let σ : (Σ P : Sylow 3 G, {x : P // x ≠ 1}) → {g : G // orderOf g = 3 ∨ orderOf g = 9} :=
    fun ⟨P, x⟩ => ⟨x.1.1, by
      have hd : orderOf x.1.1 ∣ 9 := by
        have := sylow_orderOf_dvd_card P x.1.2
        rwa [card_sylow_three_sub hG P] at this
      have hne1 : orderOf x.1.1 ≠ 1 := fun h => x.2 (Subtype.ext (orderOf_eq_one_iff.mp h))
      have hpos : 0 < orderOf x.1.1 := orderOf_pos x.1.1
      have hle9 : orderOf x.1.1 ≤ 9 := Nat.le_of_dvd (by decide) hd
      interval_cases h : orderOf x.1.1 <;> simp at hd <;> omega⟩
  have hσ_inj : Function.Injective σ := by
    rintro ⟨P₁, x₁⟩ ⟨P₂, x₂⟩ h
    have hval : x₁.1.1 = x₂.1.1 := congrArg Subtype.val h
    have hPQ : P₁ = P₂ := by
      by_contra hne
      have hdisj := sylow_three_disjoint hG hnc hne
      have hmem : x₁.1.1 ∈ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) := ⟨x₁.1.2, hval ▸ x₂.1.2⟩
      rw [hdisj] at hmem
      exact x₁.2 (Subtype.ext hmem)
    subst hPQ
    congr 1
    exact Subtype.ext (Subtype.ext hval)
  have hσ_surj : Function.Surjective σ := by
    rintro ⟨g, hg⟩
    have hpg : IsPGroup 3 (Subgroup.zpowers g) := by
      rcases hg with h3 | h9
      · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h3, pow_one])
      · exact IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, h9]; decide)
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    have hgP : g ∈ P := hP (Subgroup.mem_zpowers g)
    have hne1 : (⟨g, hgP⟩ : P) ≠ 1 := by
      intro h1
      have : g = 1 := congrArg Subtype.val h1
      rw [this, orderOf_one] at hg; omega
    exact ⟨⟨P, ⟨⟨g, hgP⟩, hne1⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ P : Sylow 3 G, Fintype.card {x : P // x ≠ 1} = 8 := by
    intro P
    rw [← Nat.card_eq_fintype_card, card_ne_one]
    change Nat.card (P : Subgroup G) - 1 = 8
    rw [card_sylow_three_sub hG P]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, card_sylow_three hG]

private lemma card_remaining_eq_63 (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G) :
    Nat.card {g : G // orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 7 ∧ orderOf g ≠ 9} = 63 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S1 : Finset G := Finset.univ.filter (fun g => orderOf g = 1)
  let S7 : Finset G := Finset.univ.filter (fun g => orderOf g = 7)
  let S39 : Finset G := Finset.univ.filter (fun g => orderOf g = 3 ∨ orderOf g = 9)
  let SR : Finset G := Finset.univ.filter (fun g => orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 7 ∧ orderOf g ≠ 9)
  have hS1 : S1.card = 1 := by
    have : S1 = {1} := by ext g; simp [S1, orderOf_eq_one_iff]
    rw [this, Finset.card_singleton]
  have hS7 : S7.card = 216 := by
    simpa [S7, Nat.card_eq_fintype_card, Fintype.card_subtype] using card_order_seven_eq hG
  have hS39 : S39.card = 224 := by
    simpa [S39, Nat.card_eq_fintype_card, Fintype.card_subtype] using card_order_three_or_nine_eq hG hnc
  have hunion : S1 ∪ S7 ∪ S39 ∪ SR = Finset.univ := by
    ext g
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S1, S7, S39, SR]
    tauto
  have hd17 : Disjoint S1 S7 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd13 : Disjoint S1 S39 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd73 : Disjoint S7 S39 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdR : Disjoint (S1 ∪ S7 ∪ S39) SR := by
    refine Finset.disjoint_left.mpr fun g hg hR => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S7, S39, SR] at hg hR
    tauto
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdR,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd73⟩),
      Finset.card_union_of_disjoint hd17, Finset.card_univ, ← Nat.card_eq_fintype_card, hG,
      hS1, hS7, hS39] at htot
  have hSR_eq : SR.card = 63 := by omega
  simpa [SR, Nat.card_eq_fintype_card, Fintype.card_subtype] using hSR_eq

private lemma no_order_14 (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G)
    (g : G) : orderOf g ≠ 14 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hg14
  let a : G := g ^ 2
  let b : G := g ^ 7
  have ha7 : orderOf a = 7 := by
    have : orderOf (g ^ 2) = 14 / Nat.gcd 14 2 := by rw [← hg14]; exact orderOf_pow (n := 2) g
    simpa [a] using this
  have hb2 : orderOf b = 2 := by
    have : orderOf (g ^ 7) = 14 / Nat.gcd 14 7 := by rw [← hg14]; exact orderOf_pow (n := 7) g
    simpa [b] using this
  have hab : Commute a b := Commute.pow_pow_self g 2 7
  have hpg : IsPGroup 7 (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha7, pow_one])
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  have haP : a ∈ P := hP (Subgroup.mem_zpowers a)
  let gOf (R : Sylow 7 G) : G := (MulAction.exists_smul_eq G P R).choose
  have hgOf (R : Sylow 7 G) : gOf R • P = R := (MulAction.exists_smul_eq G P R).choose_spec
  let mk14 : Sylow 7 G × Fin 6 →
      {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9} := fun ⟨R, k⟩ =>
    ⟨gOf R * (a ^ (k.val + 1) * b) * (gOf R)⁻¹, by
      have ho_ak : orderOf (a ^ (k.val + 1)) = 7 := by
        rw [orderOf_pow, ha7]
        have hcop : Nat.Coprime 7 (k.val + 1) :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        rw [hcop.gcd_eq_one, Nat.div_one]
      have ho_prod : orderOf (a ^ (k.val + 1) * b) = 14 := by
        rw [mul_orderOf_comm (hab.pow_left (k.val + 1)) (by rw [ho_ak, hb2]; decide), ho_ak, hb2]
      rw [conj_orderOf, ho_prod]
      decide⟩
  have hmk14_inj : Function.Injective mk14 := by
    rintro ⟨R₁, k₁⟩ ⟨R₂, k₂⟩ h
    have hval : gOf R₁ * (a ^ (k₁.val + 1) * b) * (gOf R₁)⁻¹ =
        gOf R₂ * (a ^ (k₂.val + 1) * b) * (gOf R₂)⁻¹ := congrArg Subtype.val h
    have hb2' : b ^ 2 = 1 := hb2 ▸ pow_orderOf_eq_one b
    have hsq : ∀ k : Fin 6, (a ^ (k.val + 1) * b) ^ 2 = a ^ (2 * (k.val + 1)) := fun k => by
      rw [Commute.mul_pow (hab.pow_left (k.val + 1)), hb2', mul_one, ← pow_mul, mul_comm]
    have hsq_eq : gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹ =
        gOf R₂ * a ^ (2 * (k₂.val + 1)) * (gOf R₂)⁻¹ := by
      have := congrArg (fun u => u ^ 2) hval
      simpa only [conj_pow, hsq] using this
    have hR12 : R₁ = R₂ := by
      by_contra hne
      have hdisj := sylow_prime_order_disjoint (card_sylow_seven_sub hG R₁) hne
      have hmem1 : gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹ ∈ R₁ := by
        have : gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹ ∈ gOf R₁ • P :=
          ⟨a ^ (2 * (k₁.val + 1)), P.pow_mem haP _, rfl⟩
        rwa [hgOf R₁] at this
      have hmem2 : gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹ ∈ R₂ := by
        rw [hsq_eq]
        have : gOf R₂ * a ^ (2 * (k₂.val + 1)) * (gOf R₂)⁻¹ ∈ gOf R₂ • P :=
          ⟨a ^ (2 * (k₂.val + 1)), P.pow_mem haP _, rfl⟩
        rwa [hgOf R₂] at this
      have h1 : gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹ = 1 := by
        have : gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹ ∈ (R₁ : Subgroup G) ⊓ R₂ := ⟨hmem1, hmem2⟩
        rwa [hdisj] at this
      have ha_pow1 : a ^ (2 * (k₁.val + 1)) = 1 := by
        calc a ^ (2 * (k₁.val + 1)) = (gOf R₁)⁻¹ * (gOf R₁ * a ^ (2 * (k₁.val + 1)) * (gOf R₁)⁻¹) * gOf R₁ := by group
          _ = 1 := by rw [h1]; group
      have h7dvd : 7 ∣ 2 * (k₁.val + 1) := ha7 ▸ orderOf_dvd_of_pow_eq_one ha_pow1
      omega
    subst hR12
    have hval' : a ^ (k₁.val + 1) * b = a ^ (k₂.val + 1) * b := by
      have := congrArg (fun u => (gOf R₁)⁻¹ * u * gOf R₁) hval
      simpa [mul_assoc] using this
    have ha_eq : a ^ (k₁.val + 1) = a ^ (k₂.val + 1) := mul_right_cancel hval'
    have hk_eq : k₁ = k₂ := by
      have aux : ∀ u v : Fin 6, u.val ≤ v.val → a ^ (u.val + 1) = a ^ (v.val + 1) → u = v := by
        intro u v hle huv
        have hd : a ^ (v.val - u.val) = 1 := by
          have : a ^ (u.val + 1) * a ^ (v.val - u.val) = a ^ (u.val + 1) * 1 := by
            rw [← pow_add, show u.val + 1 + (v.val - u.val) = v.val + 1 by omega, mul_one, huv]
          exact mul_left_cancel this
        have h7dvd := ha7 ▸ orderOf_dvd_of_pow_eq_one hd
        ext; omega
      rcases le_total k₁.val k₂.val with hle | hle
      · exact aux k₁ k₂ hle ha_eq
      · exact (aux k₂ k₁ hle ha_eq.symm).symm
    exact Prod.ext rfl hk_eq
  have hle := Nat.card_le_card_of_injective mk14 hmk14_inj
  rw [Nat.card_prod, card_sylow_seven hG, Nat.card_fin, card_remaining_eq_63 hG hnc] at hle
  omega

private lemma no_order_6 (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G)
    (g : G) : orderOf g ≠ 6 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hg6
  let a : G := g ^ 2
  let b : G := g ^ 3
  have ha3 : orderOf a = 3 := by
    have : orderOf (g ^ 2) = 6 / Nat.gcd 6 2 := by rw [← hg6]; exact orderOf_pow (n := 2) g
    simpa [a] using this
  have hb2 : orderOf b = 2 := by
    have : orderOf (g ^ 3) = 6 / Nat.gcd 6 3 := by rw [← hg6]; exact orderOf_pow (n := 3) g
    simpa [b] using this
  have hb_sq : b ^ 2 = 1 := hb2 ▸ pow_orderOf_eq_one b
  have hab : Commute a b := Commute.pow_pow_self g 2 3
  have hpg : IsPGroup 3 (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha3, pow_one])
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  have haP : a ∈ P := hP (Subgroup.mem_zpowers a)
  have hb_not_P : b ∉ P := by
    intro hbP
    have hd : orderOf b ∣ 9 := (card_sylow_three_sub hG P) ▸ sylow_orderOf_dvd_card P hbP
    rw [hb2] at hd; omega
  let gOf (R : Sylow 3 G) : G := (MulAction.exists_smul_eq G P R).choose
  have hgOf (R : Sylow 3 G) : gOf R • P = R := (MulAction.exists_smul_eq G P R).choose_spec
  -- Case split: does b commute with all of P?
  by_cases hall : ∀ u : P, Commute u.1 b
  · -- Then every (u * b) for u ∈ P \ {1} has (u * b)^2 = u^2 ∈ P \ {1}, giving 28 * 8 = 224 > 63 elements in R!
    let mkR : Sylow 3 G × {u : P // u ≠ 1} →
        {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9} := fun ⟨R, u⟩ =>
      ⟨gOf R * (u.1.1 * b) * (gOf R)⁻¹, by
        rw [conj_orderOf]
        have hu_ord : orderOf u.1.1 = 3 ∨ orderOf u.1.1 = 9 := by
          have hd : orderOf u.1.1 ∣ 9 := by
            have := sylow_orderOf_dvd_card P u.1.2
            rwa [card_sylow_three_sub hG P] at this
          have hne1 : orderOf u.1.1 ≠ 1 := fun h => u.2 (Subtype.ext (orderOf_eq_one_iff.mp h))
          have hpos : 0 < orderOf u.1.1 := orderOf_pos u.1.1
          have hle9 : orderOf u.1.1 ≤ 9 := Nat.le_of_dvd (by decide) hd
          interval_cases h : orderOf u.1.1 <;> simp at hd <;> omega
        have hcop : (orderOf u.1.1).Coprime (orderOf b) := by
          rw [hb2]; rcases hu_ord with h | h <;> rw [h] <;> decide
        have ho : orderOf (u.1.1 * b) = orderOf u.1.1 * 2 := by
          rw [mul_orderOf_comm (hall u.1) hcop, hb2]
        rcases hu_ord with h | h <;> rw [ho, h] <;> decide⟩
    have hmkR_inj : Function.Injective mkR := by
      rintro ⟨R₁, u₁⟩ ⟨R₂, u₂⟩ h
      have hval : gOf R₁ * (u₁.1.1 * b) * (gOf R₁)⁻¹ = gOf R₂ * (u₂.1.1 * b) * (gOf R₂)⁻¹ :=
        congrArg Subtype.val h
      have hsq : ∀ u : P, (u.1 * b) ^ 2 = u.1 ^ 2 := fun u => by
        rw [Commute.mul_pow (hall u), hb_sq, mul_one]
      have hsq_eq : gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹ = gOf R₂ * u₂.1.1 ^ 2 * (gOf R₂)⁻¹ := by
        have := congrArg (fun z => z ^ 2) hval
        simpa only [conj_pow, hsq] using this
      have hR12 : R₁ = R₂ := by
        by_contra hne
        have hdisj := sylow_three_disjoint hG hnc hne
        have h1 : gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹ ∈ R₁ := by
          have : gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹ ∈ gOf R₁ • P := ⟨u₁.1.1 ^ 2, P.pow_mem u₁.1.2 2, rfl⟩
          rwa [hgOf R₁] at this
        have h2 : gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹ ∈ R₂ := by
          rw [hsq_eq]
          have : gOf R₂ * u₂.1.1 ^ 2 * (gOf R₂)⁻¹ ∈ gOf R₂ • P := ⟨u₂.1.1 ^ 2, P.pow_mem u₂.1.2 2, rfl⟩
          rwa [hgOf R₂] at this
        have h0 : gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹ = 1 := by
          have : gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹ ∈ (R₁ : Subgroup G) ⊓ R₂ := ⟨h1, h2⟩
          rwa [hdisj] at this
        have hu2 : u₁.1.1 ^ 2 = 1 := by
          calc u₁.1.1 ^ 2 = (gOf R₁)⁻¹ * (gOf R₁ * u₁.1.1 ^ 2 * (gOf R₁)⁻¹) * gOf R₁ := by group
            _ = 1 := by rw [h0]; group
        have hd9 : orderOf u₁.1.1 ∣ 9 := by
          have := sylow_orderOf_dvd_card P u₁.1.2
          rwa [card_sylow_three_sub hG P] at this
        have hd2 : orderOf u₁.1.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
        have ho1 : orderOf u₁.1.1 = 1 :=
          Nat.dvd_one.mp ((show Nat.Coprime 9 2 by decide) ▸ Nat.dvd_gcd hd9 hd2)
        exact u₁.2 (Subtype.ext (orderOf_eq_one_iff.mp ho1))
      subst hR12
      have hval' : u₁.1.1 * b = u₂.1.1 * b := by
        have := congrArg (fun z => (gOf R₁)⁻¹ * z * gOf R₁) hval
        simpa [mul_assoc] using this
      exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_right_cancel hval')))
    have hle := Nat.card_le_card_of_injective mkR hmkR_inj
    have hfib : Nat.card {u : P // u ≠ 1} = 8 := by
      rw [card_ne_one]
      change Nat.card (P : Subgroup G) - 1 = 8
      rw [card_sylow_three_sub hG P]
    rw [Nat.card_prod, card_sylow_three hG, hfib, card_remaining_eq_63 hG hnc] at hle
    omega
  · -- Pick v ∈ P not commuting with b. Since b ∈ C_G(a) ≤ N_G(P) and v ∈ P ≤ C_G(a),
    -- b₀ = b, b₁ = v b v⁻¹, b₂ = v² b v⁻² are 3 distinct involutions commuting with a!
    push Not at hall
    obtain ⟨vP, hv_nc⟩ := hall
    let v : G := vP.1
    have hvP' : v ∈ P := vP.2
    have hva : Commute v a := sylow_three_comm hG P hvP' haP
    let bs : Fin 3 → G := fun i => v ^ i.val * b * (v ^ i.val)⁻¹
    have hbs_ord : ∀ i : Fin 3, orderOf (bs i) = 2 := fun i => (conj_orderOf _ _).trans hb2
    have hbs_comm_a : ∀ i : Fin 3, Commute a (bs i) := fun i => by
      dsimp [bs]
      have hva_i : Commute a (v ^ i.val) := hva.symm.pow_right i.val
      calc a * (v ^ i.val * b * (v ^ i.val)⁻¹)
          = v ^ i.val * (a * b) * (v ^ i.val)⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, hva_i.eq]; group
        _ = v ^ i.val * (b * a) * (v ^ i.val)⁻¹ := by rw [hab.eq]
        _ = v ^ i.val * b * (a * (v ^ i.val)⁻¹) := by group
        _ = v ^ i.val * b * ((v ^ i.val)⁻¹ * a) := by rw [(hva_i.inv_right).eq]
        _ = v ^ i.val * b * (v ^ i.val)⁻¹ * a := by group
    have hbs_inj : Function.Injective bs := by
      have aux : ∀ i₁ i₂ : Fin 3, i₁.val ≤ i₂.val → bs i₁ = bs i₂ → i₁ = i₂ := by
        intro i₁ i₂ hle h
        by_contra hne
        have hcomm_diff : Commute (v ^ (i₂.val - i₁.val)) b := by
          have h1 : v ^ (i₂.val - i₁.val) * b * (v ^ (i₂.val - i₁.val))⁻¹ = b := by
            dsimp only [bs] at h
            have hpow : (v ^ i₁.val)⁻¹ * v ^ i₂.val = v ^ (i₂.val - i₁.val) := by
              have : v ^ i₁.val * v ^ (i₂.val - i₁.val) = v ^ i₂.val := by
                rw [← pow_add, Nat.add_sub_cancel' hle]
              rw [← this]; group
            calc v ^ (i₂.val - i₁.val) * b * (v ^ (i₂.val - i₁.val))⁻¹
                = (v ^ i₁.val)⁻¹ * (v ^ i₂.val * b * (v ^ i₂.val)⁻¹) * v ^ i₁.val := by
                  rw [← hpow]; group
              _ = (v ^ i₁.val)⁻¹ * (v ^ i₁.val * b * (v ^ i₁.val)⁻¹) * v ^ i₁.val := by rw [← h]
              _ = b := by group
          calc v ^ (i₂.val - i₁.val) * b = v ^ (i₂.val - i₁.val) * b * (v ^ (i₂.val - i₁.val))⁻¹ * v ^ (i₂.val - i₁.val) := by group
            _ = b * v ^ (i₂.val - i₁.val) := by rw [h1]
        have hd_cases : i₂.val - i₁.val = 1 ∨ i₂.val - i₁.val = 2 := by omega
        rcases hd_cases with hd1 | hd2
        · rw [hd1, pow_one] at hcomm_diff; exact hv_nc hcomm_diff
        · have hv9 : v ^ 9 = 1 := by
            have hd := sylow_orderOf_dvd_card P hvP'
            rw [card_sylow_three_sub hG P] at hd
            exact orderOf_dvd_iff_pow_eq_one.mp hd
          have hv_eq : (v ^ 2) ^ 5 = v := by
            rw [← pow_mul, show (2 * 5 : ℕ) = 9 + 1 by decide, pow_add, hv9, one_mul, pow_one]
          rw [hd2] at hcomm_diff
          have := hcomm_diff.pow_left 5
          rw [hv_eq] at this
          exact hv_nc this
      intro i₁ i₂ h
      rcases le_total i₁.val i₂.val with hle | hle
      · exact aux i₁ i₂ hle h
      · exact (aux i₂ i₁ hle h.symm).symm
    -- Now (R : Sylow 3 G) × Fin 3 × Fin 2 → R gives 28 * 6 = 168 > 63 elements!
    let mk6 : Sylow 3 G × Fin 3 × Fin 2 →
        {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9} := fun ⟨R, i, j⟩ =>
      ⟨gOf R * (a ^ (j.val + 1) * bs i) * (gOf R)⁻¹, by
        have ho_aj : orderOf (a ^ (j.val + 1)) = 3 := by
          rw [orderOf_pow, ha3]
          have hj : j.val < 2 := j.2
          interval_cases j.val <;> decide
        have ho : orderOf (a ^ (j.val + 1) * bs i) = 6 := by
          rw [mul_orderOf_comm ((hbs_comm_a i).pow_left (j.val + 1))
            (by rw [ho_aj, hbs_ord i]; decide), ho_aj, hbs_ord i]
        rw [conj_orderOf, ho]; decide⟩
    have hmk6_inj : Function.Injective mk6 := by
      rintro ⟨R₁, i₁, j₁⟩ ⟨R₂, i₂, j₂⟩ h
      have hval : gOf R₁ * (a ^ (j₁.val + 1) * bs i₁) * (gOf R₁)⁻¹ =
          gOf R₂ * (a ^ (j₂.val + 1) * bs i₂) * (gOf R₂)⁻¹ := congrArg Subtype.val h
      have hsq : ∀ (i : Fin 3) (j : Fin 2), (a ^ (j.val + 1) * bs i) ^ 2 = a ^ (2 * (j.val + 1)) := by
        intro i j
        have hbi2 : bs i ^ 2 = 1 := hbs_ord i ▸ pow_orderOf_eq_one (bs i)
        rw [Commute.mul_pow ((hbs_comm_a i).pow_left (j.val + 1)), hbi2, mul_one, ← pow_mul, mul_comm]
      have hcube : ∀ (i : Fin 3) (j : Fin 2), (a ^ (j.val + 1) * bs i) ^ 3 = bs i := by
        intro i j
        have ha3' : a ^ 3 = 1 := ha3 ▸ pow_orderOf_eq_one a
        have hbi2 : bs i ^ 2 = 1 := hbs_ord i ▸ pow_orderOf_eq_one (bs i)
        rw [Commute.mul_pow ((hbs_comm_a i).pow_left (j.val + 1)), ← pow_mul,
          mul_comm (j.val + 1) 3, pow_mul, ha3', one_pow, one_mul,
          show (3 : ℕ) = 2 + 1 by decide, pow_add, hbi2, one_mul, pow_one]
      have hsq_eq : gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ =
          gOf R₂ * a ^ (2 * (j₂.val + 1)) * (gOf R₂)⁻¹ := by
        have := congrArg (fun z => z ^ 2) hval
        simpa only [conj_pow, hsq] using this
      have hR12 : R₁ = R₂ := by
        by_contra hne
        have hdisj := sylow_three_disjoint hG hnc hne
        have h1 : gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ ∈ R₁ := by
          have : gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ ∈ gOf R₁ • P :=
            ⟨a ^ (2 * (j₁.val + 1)), P.pow_mem haP _, rfl⟩
          rwa [hgOf R₁] at this
        have h2 : gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ ∈ R₂ := by
          rw [hsq_eq]
          have : gOf R₂ * a ^ (2 * (j₂.val + 1)) * (gOf R₂)⁻¹ ∈ gOf R₂ • P :=
            ⟨a ^ (2 * (j₂.val + 1)), P.pow_mem haP _, rfl⟩
          rwa [hgOf R₂] at this
        have h0 : gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ = 1 := by
          have : gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹ ∈ (R₁ : Subgroup G) ⊓ R₂ := ⟨h1, h2⟩
          rwa [hdisj] at this
        have ha1 : a ^ (2 * (j₁.val + 1)) = 1 := by
          calc a ^ (2 * (j₁.val + 1)) = (gOf R₁)⁻¹ * (gOf R₁ * a ^ (2 * (j₁.val + 1)) * (gOf R₁)⁻¹) * gOf R₁ := by group
            _ = 1 := by rw [h0]; group
        have h3dvd := ha3 ▸ orderOf_dvd_of_pow_eq_one ha1
        omega
      subst hR12
      have hval' : a ^ (j₁.val + 1) * bs i₁ = a ^ (j₂.val + 1) * bs i₂ := by
        have := congrArg (fun z => (gOf R₁)⁻¹ * z * gOf R₁) hval
        simpa [mul_assoc] using this
      have hbi_eq : bs i₁ = bs i₂ := by
        have := congrArg (fun z => z ^ 3) hval'
        simpa only [hcube] using this
      have hi_eq : i₁ = i₂ := hbs_inj hbi_eq
      subst hi_eq
      have haj_eq : a ^ (j₁.val + 1) = a ^ (j₂.val + 1) := mul_right_cancel hval'
      have hj_eq : j₁ = j₂ := by
        have aux : ∀ u v : Fin 2, u.val ≤ v.val → a ^ (u.val + 1) = a ^ (v.val + 1) → u = v := by
          intro u v hle huv
          have hd : a ^ (v.val - u.val) = 1 := by
            have : a ^ (u.val + 1) * a ^ (v.val - u.val) = a ^ (u.val + 1) * 1 := by
              rw [← pow_add, show u.val + 1 + (v.val - u.val) = v.val + 1 by omega, mul_one, huv]
            exact mul_left_cancel this
          have h3dvd := ha3 ▸ orderOf_dvd_of_pow_eq_one hd
          ext; omega
        rcases le_total j₁.val j₂.val with hle | hle
        · exact aux j₁ j₂ hle haj_eq
        · exact (aux j₂ j₁ hle haj_eq.symm).symm
      exact Prod.ext rfl (Prod.ext rfl hj_eq)
    have hle := Nat.card_le_card_of_injective mk6 hmk6_inj
    rw [Nat.card_prod, Nat.card_prod, card_sylow_three hG, Nat.card_fin, Nat.card_fin,
      card_remaining_eq_63 hG hnc] at hle
    omega

private lemma centralizer_involution_card (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G)
    {t : G} (ht : orderOf t = 2) :
    Nat.card (Subgroup.centralizer ({t} : Set G)) = 8 := by
  let Ct := Subgroup.centralizer ({t} : Set G)
  have h3ndvd : ¬ 3 ∣ Nat.card Ct := by
    intro h3
    obtain ⟨u, hu⟩ := exists_elem_order_prime (G := Ct) (by decide) h3
    have hu_ord : orderOf u.1 = 3 := (Subgroup.orderOf_coe u).trans hu
    have hcomm : Commute u.1 t := (Subgroup.mem_centralizer_iff.mp u.2 t rfl).symm
    have ho6 : orderOf (u.1 * t) = 6 := by
      rw [mul_orderOf_comm hcomm (by rw [hu_ord, ht]; decide), hu_ord, ht]
    exact no_order_6 hG hnc (u.1 * t) ho6
  have h7ndvd : ¬ 7 ∣ Nat.card Ct := by
    intro h7
    obtain ⟨u, hu⟩ := exists_elem_order_prime (G := Ct) (by decide) h7
    have hu_ord : orderOf u.1 = 7 := (Subgroup.orderOf_coe u).trans hu
    have hcomm : Commute u.1 t := (Subgroup.mem_centralizer_iff.mp u.2 t rfl).symm
    have ho14 : orderOf (u.1 * t) = 14 := by
      rw [mul_orderOf_comm hcomm (by rw [hu_ord, ht]; decide), hu_ord, ht]
    exact no_order_14 hG hnc (u.1 * t) ho14
  have hdvd504 : Nat.card Ct ∣ 504 := by rw [← hG]; exact Subgroup.card_subgroup_dvd_card Ct
  have hle8 : Nat.card Ct ≤ 8 := by
    have hcop : Nat.Coprime (Nat.card Ct) 63 := by
      change Nat.Coprime (Nat.card Ct) (3 ^ 2 * 7)
      refine Nat.Coprime.mul_right ?_ ?_
      · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3ndvd).symm.pow_right 2
      · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7ndvd).symm
    have hdvd8 : Nat.card Ct ∣ 8 := hcop.dvd_of_dvd_mul_right (show Nat.card Ct ∣ 8 * 63 from hdvd504)
    exact Nat.le_of_dvd (by decide) hdvd8
  -- Conjugacy class of t lies inside R (size 63) and has size 504 / |Ct| ≥ 63, forcing |Ct| = 8!
  let inc : {y : G // ∃ g : G, g * t * g⁻¹ = y} →
      {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9} :=
    fun y => ⟨y.1, by obtain ⟨g, hgy⟩ := y.2; rw [← hgy, conj_orderOf, ht]; decide⟩
  have hinc_inj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (fun z : {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9} => z.1) h)
  have hcl_le63 : Ct.index ≤ 63 := by
    rw [← card_conjugacy_class t, ← card_remaining_eq_63 hG hnc]
    exact Nat.card_le_card_of_injective inc hinc_inj
  have hm := natCard_mul_index Ct
  rw [hG] at hm
  nlinarith

private lemma sylow_two_structure (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G) :
    (∀ (P : Sylow 2 G) (x : G), x ∈ P → x ^ 2 = 1) ∧
    (∀ (P : Sylow 2 G) (x : G), x ∈ P → x ≠ 1 → Subgroup.centralizer ({x} : Set G) = P) ∧
    (∀ (P Q : Sylow 2 G), P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) ∧
    Nat.card (Sylow 2 G) = 9 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  -- First show EVERY x ∈ R has order 2 (because conjugacy class of one involution has size 63 = |R|!)
  obtain ⟨t₀, ht₀⟩ := exists_elem_order_prime (p := 2) (G := G) (by decide) (by rw [hG]; decide)
  have hall_ord2 : ∀ x : G, orderOf x ≠ 1 → orderOf x ≠ 3 → orderOf x ≠ 7 → orderOf x ≠ 9 →
      orderOf x = 2 := by
    let RType := {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9}
    let CType := {y : G // ∃ g : G, g * t₀ * g⁻¹ = y}
    let inc : CType → RType := fun y => ⟨y.1, by obtain ⟨g, hgy⟩ := y.2; rw [← hgy, conj_orderOf, ht₀]; decide⟩
    have hinc_inj : Function.Injective inc := fun a b h =>
      Subtype.ext (congrArg (fun z : RType => z.1) h)
    have hC_card : Nat.card CType = 63 := by
      rw [card_conjugacy_class t₀]
      have hm := natCard_mul_index (Subgroup.centralizer ({t₀} : Set G))
      rw [centralizer_involution_card hG hnc ht₀, hG] at hm; omega
    have hinc_surj : Function.Surjective inc := by
      let : Fintype CType := Fintype.ofFinite CType
      let : Fintype RType := Fintype.ofFinite RType
      have hcard_eq : Fintype.card CType = Fintype.card RType := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hC_card,
          card_remaining_eq_63 hG hnc]
      exact ((Fintype.bijective_iff_injective_and_card inc).mpr ⟨hinc_inj, hcard_eq⟩).2
    intro x h1 h3 h7 h9
    obtain ⟨y, hyx⟩ := hinc_surj ⟨x, h1, h3, h7, h9⟩
    obtain ⟨g, hgy⟩ := y.2
    have hx_eq : y.1 = x := congrArg (fun z : RType => z.1) hyx
    rw [← hx_eq, ← hgy, conj_orderOf, ht₀]
  have hsq1 : ∀ (P : Sylow 2 G) (x : G), x ∈ P → x ^ 2 = 1 := by
    intro P x hxP
    by_cases hx1 : x = 1
    · rw [hx1, one_pow]
    · have hd8 : orderOf x ∣ 8 := by
        have := sylow_orderOf_dvd_card P hxP
        rwa [card_sylow_two_sub hG P] at this
      have ho1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
      have ho3 : orderOf x ≠ 3 := fun h => by rw [h] at hd8; omega
      have ho7 : orderOf x ≠ 7 := fun h => by rw [h] at hd8; omega
      have ho9 : orderOf x ≠ 9 := fun h => by rw [h] at hd8; omega
      have ho2 : orderOf x = 2 := hall_ord2 x ho1 ho3 ho7 ho9
      exact ho2 ▸ pow_orderOf_eq_one x
  have hcent : ∀ (P : Sylow 2 G) (x : G), x ∈ P → x ≠ 1 →
      Subgroup.centralizer ({x} : Set G) = P := by
    intro P x hxP hx1
    have hP_comm : ∀ a b : G, a ∈ P → b ∈ P → a * b = b * a := by
      intro a b ha hb
      have h1 : (a * b) * (a * b) = 1 := by simpa [sq] using hsq1 P (a * b) (P.mul_mem ha hb)
      have ha2 : a * a = 1 := by simpa [sq] using hsq1 P a ha
      have hb2 : b * b = 1 := by simpa [sq] using hsq1 P b hb
      have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
      have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
      have habi : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right h1
      rw [← habi, mul_inv_rev, hai, hbi]
    have hle : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) := by
      intro a ha y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hP_comm x a hxP ha
    have ho2 : orderOf x = 2 := orderOf_eq_prime_of_ne_one (by decide) hx1 (hsq1 P x hxP)
    have hcard_C := centralizer_involution_card hG hnc ho2
    exact (card_subgroup_eq_of_le_of_card_eq hle ((card_sylow_two_sub hG P).trans hcard_C.symm)).symm
  have hdisj : ∀ (P Q : Sylow 2 G), P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
    intro P Q hne
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hxP, hxQ⟩
    by_contra hx1
    have h1 := hcent P x hxP hx1
    have h2 := hcent Q x hxQ hx1
    exact hne (Sylow.ext (h1.symm.trans h2))
  have hcard_sy2 : Nat.card (Sylow 2 G) = 9 := by
    let : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
    let σ : (Σ P : Sylow 2 G, {x : P // x ≠ 1}) →
        {x : G // orderOf x ≠ 1 ∧ orderOf x ≠ 3 ∧ orderOf x ≠ 7 ∧ orderOf x ≠ 9} :=
      fun ⟨P, x⟩ => ⟨x.1.1, by
        have ho2 : orderOf x.1.1 = 2 :=
          orderOf_eq_prime_of_ne_one (by decide) (fun h => x.2 (Subtype.ext h)) (hsq1 P x.1.1 x.1.2)
        rw [ho2]; decide⟩
    have hσ_inj : Function.Injective σ := by
      rintro ⟨P₁, x₁⟩ ⟨P₂, x₂⟩ h
      have hval : x₁.1.1 = x₂.1.1 := congrArg Subtype.val h
      have hPQ : P₁ = P₂ := by
        by_contra hne
        have hmem : x₁.1.1 ∈ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) := ⟨x₁.1.2, hval ▸ x₂.1.2⟩
        rw [hdisj P₁ P₂ hne] at hmem
        exact x₁.2 (Subtype.ext hmem)
      subst hPQ
      congr 1
      exact Subtype.ext (Subtype.ext hval)
    have hσ_surj : Function.Surjective σ := by
      rintro ⟨x, h1, h3, h7, h9⟩
      have ho2 : orderOf x = 2 := hall_ord2 x h1 h3 h7 h9
      have hpg : IsPGroup 2 (Subgroup.zpowers x) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ho2, pow_one])
      obtain ⟨P, hP⟩ := hpg.exists_le_sylow
      have hxP : x ∈ P := hP (Subgroup.mem_zpowers x)
      have hne1 : (⟨x, hxP⟩ : P) ≠ 1 := by
        intro h; have : x = 1 := congrArg Subtype.val h; rw [this, orderOf_one] at ho2; omega
      exact ⟨⟨P, ⟨⟨x, hxP⟩, hne1⟩⟩, rfl⟩
    have htot := Nat.card_congr (Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩)
    rw [card_remaining_eq_63 hG hnc, Nat.card_eq_fintype_card, Fintype.card_sigma] at htot
    have hfib : ∀ P : Sylow 2 G, Fintype.card {x : P // x ≠ 1} = 7 := by
      intro P
      rw [← Nat.card_eq_fintype_card, card_ne_one]
      change Nat.card (P : Subgroup G) - 1 = 7
      rw [card_sylow_two_sub hG P]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] at htot
    omega
  exact ⟨hsq1, hcent, hdisj, hcard_sy2⟩

private lemma iso_G504 (hG : Nat.card G = 504) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* G504) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
  obtain ⟨hsq1, hcent, hdisj, hcard_sy2⟩ := sylow_two_structure hG hnc
  have : Nontrivial (Sylow 2 G) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard_sy2]; decide
  obtain ⟨P₀⟩ := Sylow.nonempty (p := 2) (G := G)
  obtain ⟨P₁, hP₁_ne⟩ := exists_ne P₀
  have hNP0_card : Nat.card (Subgroup.normalizer (P₀ : Set G)) = 56 := by
    have hm := natCard_mul_index (Subgroup.normalizer (P₀ : Set G))
    rw [← Sylow.card_eq_index_normalizer P₀, hcard_sy2, hG] at hm; omega
  have hP0_comm : ∀ a b : G, a ∈ P₀ → b ∈ P₀ → a * b = b * a := by
    intro a b ha hb
    have ha2 : a * a = 1 := by simpa [sq] using hsq1 P₀ a ha
    have hb2 : b * b = 1 := by simpa [sq] using hsq1 P₀ b hb
    have hab2 : (a * b) * (a * b) = 1 := by simpa [sq] using hsq1 P₀ (a * b) (P₀.mul_mem ha hb)
    have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
    have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
    have habi : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right hab2
    rw [← habi, mul_inv_rev, hai, hbi]
  -- P₀ acts freely (hence regularly) on (Sylow 2 G) \ {P₀}
  have hP0_free : ∀ (g : G) (Q : Sylow 2 G), g ∈ P₀ → Q ≠ P₀ → g • Q = Q → g = 1 := by
    intro g Q hgP₀ hQ hfix
    have hgNQ : g ∈ (Subgroup.normalizer (Q : Set G)) := Sylow.smul_eq_iff_mem_normalizer.mp hfix
    have hg_inf : g ∈ (P₀ : Subgroup G) ⊓ (Subgroup.normalizer (Q : Set G)) := ⟨hgP₀, hgNQ⟩
    rw [IsPGroup.inf_normalizer_sylow P₀.isPGroup' Q, hdisj P₀ Q hQ.symm] at hg_inf
    exact hg_inf
  have hP0_orb_inj : Function.Injective (fun g : P₀ => (g.1 • P₁ : Sylow 2 G)) := by
    intro g₁ g₂ heq
    dsimp only at heq
    apply Subtype.ext
    have hfix : (g₁.1⁻¹ * g₂.1) • P₁ = P₁ := by
      rw [mul_smul, ← heq, inv_smul_smul]
    have h1 := hP0_free (g₁.1⁻¹ * g₂.1) P₁ (P₀.mul_mem (P₀.inv_mem g₁.2) g₂.2) hP₁_ne hfix
    exact inv_mul_eq_one.mp h1
  have hP0_orb_ne : ∀ g : P₀, g.1 • P₁ ≠ P₀ := by
    intro g heq
    have hgN : g.1 ∈ (Subgroup.normalizer (P₀ : Set G)) := Subgroup.le_normalizer g.2
    have hfix0 : g.1 • P₀ = P₀ := Sylow.smul_eq_iff_mem_normalizer.mpr hgN
    have : P₁ = P₀ := by
      calc P₁ = g.1⁻¹ • (g.1 • P₁) := (inv_smul_smul g.1 P₁).symm
        _ = g.1⁻¹ • (g.1 • P₀) := by rw [heq, hfix0]
        _ = P₀ := inv_smul_smul g.1 P₀
    exact hP₁_ne this
  let orbP₀ : P₀ → {Q : Sylow 2 G // Q ≠ P₀} := fun g => ⟨g.1 • P₁, hP0_orb_ne g⟩
  have horbP₀_bij : Function.Bijective orbP₀ := by
    refine (Fintype.bijective_iff_injective_and_card orbP₀).mpr ⟨fun a b h => hP0_orb_inj (congrArg Subtype.val h), ?_⟩
    have h1 : Fintype.card {Q : Sylow 2 G // Q ≠ P₀} = 8 := by
      have hset : (Finset.univ.filter fun Q : Sylow 2 G => Q ≠ P₀) = Finset.univ.erase P₀ := by
        ext Q; simp
      rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_sy2]
    rw [h1, ← Nat.card_eq_fintype_card]
    change Nat.card (P₀ : Subgroup G) = 8
    exact card_sylow_two_sub hG P₀
  -- H := N_G(P₀) ⊓ N_G(P₁) has order 7
  let H : Subgroup G := (Subgroup.normalizer (P₀ : Set G)) ⊓ (Subgroup.normalizer (P₁ : Set G))
  have hH_card : Nat.card H = 7 := by
    -- N_G(P₀) acts transitively on {Q // Q ≠ P₀} (size 8) with stabilizer H.subgroupOf N_G(P₀)!
    let H' : Subgroup (Subgroup.normalizer (P₀ : Set G)) := H.subgroupOf (Subgroup.normalizer (P₀ : Set G))
    let f : (Subgroup.normalizer (P₀ : Set G)) ⧸ H' → {Q : Sylow 2 G // Q ≠ P₀} := Quotient.lift
      (fun g => ⟨g.1 • P₁, fun heq => hP₁_ne (by
        have hfix0 := Sylow.smul_eq_iff_mem_normalizer.mpr g.2
        calc P₁ = g.1⁻¹ • (g.1 • P₁) := (inv_smul_smul g.1 P₁).symm
          _ = g.1⁻¹ • (g.1 • P₀) := by rw [heq, hfix0]
          _ = P₀ := inv_smul_smul g.1 P₀)⟩)
      (fun g₁ g₂ hh => by
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ H' := QuotientGroup.leftRel_apply.mp hh
        have hfix : (g₁.1⁻¹ * g₂.1) • P₁ = P₁ := Sylow.smul_eq_iff_mem_normalizer.mpr hmem.2
        calc g₁.1 • P₁ = g₁.1 • ((g₁.1⁻¹ * g₂.1) • P₁) := by rw [hfix]
          _ = g₂.1 • P₁ := by rw [← mul_smul]; simp)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) hq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have heq : g₁.1 • P₁ = g₂.1 • P₁ := congrArg Subtype.val h
      refine ⟨(g₁⁻¹ * g₂).2, Sylow.smul_eq_iff_mem_normalizer.mp ?_⟩
      change (g₁.1⁻¹ * g₂.1) • P₁ = P₁
      rw [mul_smul, ← heq, inv_smul_smul]
    have hf_surj : Function.Surjective f := by
      intro Q
      obtain ⟨g, hg⟩ := horbP₀_bij.2 Q
      exact ⟨QuotientGroup.mk ⟨g.1, Subgroup.le_normalizer g.2⟩, hg⟩
    have hidx8 : H'.index = 8 := by
      change Nat.card ((Subgroup.normalizer (P₀ : Set G)) ⧸ H') = 8
      rw [Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card]
      have hset : (Finset.univ.filter fun Q : Sylow 2 G => Q ≠ P₀) = Finset.univ.erase P₀ := by
        ext Q; simp
      rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_sy2]
    have hm := natCard_mul_index H'
    rw [hidx8, hNP0_card] at hm
    have hH_eq : Nat.card H' = Nat.card H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ≤ (Subgroup.normalizer (P₀ : Set G)))).toEquiv
    omega
  obtain ⟨tH, htH⟩ := exists_elem_order_prime (p := 7) (G := H) (by decide) (by rw [hH_card])
  let t₀ : G := tH.1
  have ht₀_H : t₀ ∈ H := tH.2
  have ht₀_ord : orderOf t₀ = 7 := (Subgroup.orderOf_coe tH).trans htH
  -- Pick any e₀ ∈ P₀ \ {1}, normalize (t, e) so t³ e t⁻³ = e * (t e t⁻¹)
  have : Nontrivial P₀ := by
    rw [← Finite.one_lt_card_iff_nontrivial, card_sylow_two_sub hG P₀]; decide
  obtain ⟨e₀P, he₀P⟩ := exists_ne (1 : P₀)
  let e₀ : G := e₀P.1
  have he₀_mem : e₀ ∈ P₀ := e₀P.2
  have he₀_ne1 : e₀ ≠ 1 := fun h => he₀P (Subtype.ext h)
  have hconj_ne : ∀ (t : G), t ∈ H → orderOf t = 7 → ∀ (e : G), e ∈ P₀ → e ≠ 1 →
      ∀ k : ℕ, t ^ k * e * (t ^ k)⁻¹ = e → 7 ∣ k := by
    intro t htH' ht_ord e heP he1 k hfix
    have htkC : t ^ k ∈ Subgroup.centralizer ({e} : Set G) := by
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      calc e * t ^ k = (t ^ k * e * (t ^ k)⁻¹) * t ^ k := by rw [hfix]
        _ = t ^ k * e := by group
    rw [hcent P₀ e heP he1] at htkC
    have htk_H : t ^ k ∈ H := H.pow_mem htH' k
    have htk1 : t ^ k = 1 := by
      have hd7 : orderOf (t ^ k) ∣ 7 := by
        have := orderOf_dvd_natCard (⟨t ^ k, htk_H⟩ : H)
        rwa [← Subgroup.orderOf_coe, hH_card] at this
      have hd8 : orderOf (t ^ k) ∣ 8 := by
        have := sylow_orderOf_dvd_card P₀ htkC
        rwa [card_sylow_two_sub hG P₀] at this
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((show Nat.Coprime 7 8 by decide) ▸ Nat.dvd_gcd hd7 hd8))
    exact ht_ord ▸ orderOf_dvd_of_pow_eq_one htk1
  -- Show there exist t ∈ H (order 7) and e ∈ P₀ \ {1} with t³ e t⁻³ = e * (t e t⁻¹)
  have hex_te : ∃ (t : G) (e : G), t ∈ H ∧ orderOf t = 7 ∧ e ∈ P₀ ∧ e ≠ 1 ∧
      t ^ 3 * e * (t ^ 3)⁻¹ = e * (t * e * t⁻¹) := by
    let f0 := e₀
    let f1 := t₀ * e₀ * t₀⁻¹
    let f2 := t₀ ^ 2 * e₀ * (t₀ ^ 2)⁻¹
    let f3 := t₀ ^ 3 * e₀ * (t₀ ^ 3)⁻¹
    have hf0 : f0 ∈ P₀ := he₀_mem
    have hf1 : f1 ∈ P₀ := (Subgroup.mem_normalizer_iff.mp ht₀_H.1 e₀).mp he₀_mem
    have hf2 : f2 ∈ P₀ := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (P₀ : Set G)).pow_mem ht₀_H.1 2) e₀).mp he₀_mem
    have hf3 : f3 ∈ P₀ := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (P₀ : Set G)).pow_mem ht₀_H.1 3) e₀).mp he₀_mem
    have hne_f : ∀ i j : ℕ, i < j → j < 7 →
        t₀ ^ i * e₀ * (t₀ ^ i)⁻¹ ≠ t₀ ^ j * e₀ * (t₀ ^ j)⁻¹ := by
      intro i j hij hj7 heq
      have hfix : t₀ ^ (j - i) * e₀ * (t₀ ^ (j - i))⁻¹ = e₀ := by
        have h1 : (t₀ ^ i)⁻¹ * t₀ ^ j = t₀ ^ (j - i) := by
          have : t₀ ^ i * t₀ ^ (j - i) = t₀ ^ j := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
          rw [← this]; group
        calc t₀ ^ (j - i) * e₀ * (t₀ ^ (j - i))⁻¹
            = (t₀ ^ i)⁻¹ * (t₀ ^ j * e₀ * (t₀ ^ j)⁻¹) * t₀ ^ i := by rw [← h1]; group
          _ = (t₀ ^ i)⁻¹ * (t₀ ^ i * e₀ * (t₀ ^ i)⁻¹) * t₀ ^ i := by rw [← heq]
          _ = e₀ := by group
      have h7 := hconj_ne t₀ ht₀_H ht₀_ord e₀ he₀_mem he₀_ne1 (j - i) hfix
      omega
    have hf_step : ∀ k : ℕ, t₀ * (t₀ ^ k * e₀ * (t₀ ^ k)⁻¹) * t₀⁻¹ =
        t₀ ^ (k + 1) * e₀ * (t₀ ^ (k + 1))⁻¹ := fun k => by
      rw [pow_succ', mul_inv_rev]; group
    -- Check f2 ≠ f0 * f1 (else conjugating gives f3 = f1 * f2 = f0!)
    have hf2_ne01 : f2 ≠ f0 * f1 := by
      intro heq
      have hconj := congrArg (fun u => t₀ * u * t₀⁻¹) heq
      have hlhs : t₀ * f2 * t₀⁻¹ = f3 := hf_step 2
      have hrhs : t₀ * (f0 * f1) * t₀⁻¹ = f1 * f2 := by
        calc t₀ * (f0 * f1) * t₀⁻¹ = (t₀ * f0 * t₀⁻¹) * (t₀ * f1 * t₀⁻¹) := by group
          _ = f1 * f2 := by
            have h01 : t₀ * f0 * t₀⁻¹ = f1 := rfl
            have h12 : t₀ * f1 * t₀⁻¹ = f2 := by simpa [f1, f2] using hf_step 1
            rw [h01, h12]
      rw [hlhs, hrhs, heq, hP0_comm f1 (f0 * f1) hf1 (P₀.mul_mem hf0 hf1), mul_assoc,
        show f1 * f1 = 1 by simpa [sq] using hsq1 P₀ f1 hf1, mul_one] at hconj
      exact (hne_f 0 3 (by decide) (by decide)) (by simpa [f0, f3] using hconj.symm)
    -- Therefore {f0^a * f1^b * f2^c | a, b, c ∈ Fin 2} covers all 8 elements of P₀!
    let span : Vec3 → P₀ := fun v =>
      ⟨f0 ^ (v 0).val * f1 ^ (v 1).val * f2 ^ (v 2).val,
        P₀.mul_mem (P₀.mul_mem (P₀.pow_mem hf0 _) (P₀.pow_mem hf1 _)) (P₀.pow_mem hf2 _)⟩
    have hspan_inj : Function.Injective span := by
      intro v w hvw
      have hval : f0 ^ (v 0).val * f1 ^ (v 1).val * f2 ^ (v 2).val =
          f0 ^ (w 0).val * f1 ^ (w 1).val * f2 ^ (w 2).val := congrArg Subtype.val hvw
      have hsq : ∀ u ∈ P₀, u * u = 1 := fun u hu => by simpa [sq] using hsq1 P₀ u hu
      have hprod1 : f0 ^ ((v 0 + w 0).val) * f1 ^ ((v 1 + w 1).val) * f2 ^ ((v 2 + w 2).val) = 1 := by
        have hbit : ∀ (u : G) (_ : u ∈ P₀) (a b : ZMod 2),
            u ^ a.val * u ^ b.val = u ^ (a + b).val := fun u hu a b => by
          rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
            simp [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one, hsq u hu]
        calc f0 ^ (v 0 + w 0).val * f1 ^ (v 1 + w 1).val * f2 ^ (v 2 + w 2).val
            = (f0 ^ (v 0).val * f0 ^ (w 0).val) * (f1 ^ (v 1).val * f1 ^ (w 1).val) *
              (f2 ^ (v 2).val * f2 ^ (w 2).val) := by
                rw [hbit f0 hf0, hbit f1 hf1, hbit f2 hf2]
          _ = (f0 ^ (v 0).val * f1 ^ (v 1).val * f2 ^ (v 2).val) *
              (f0 ^ (w 0).val * f1 ^ (w 1).val * f2 ^ (w 2).val) := by
                have c01 := hP0_comm _ _ (P₀.pow_mem hf0 (w 0).val) (P₀.pow_mem hf1 (v 1).val)
                have c02 := hP0_comm _ _ (P₀.pow_mem hf0 (w 0).val) (P₀.pow_mem hf2 (v 2).val)
                have c12 := hP0_comm _ _ (P₀.pow_mem hf1 (w 1).val) (P₀.pow_mem hf2 (v 2).val)
                calc (f0 ^ (v 0).val * f0 ^ (w 0).val) * (f1 ^ (v 1).val * f1 ^ (w 1).val) *
                      (f2 ^ (v 2).val * f2 ^ (w 2).val)
                    = f0 ^ (v 0).val * (f0 ^ (w 0).val * f1 ^ (v 1).val) * f1 ^ (w 1).val *
                      (f2 ^ (v 2).val * f2 ^ (w 2).val) := by group
                  _ = f0 ^ (v 0).val * (f1 ^ (v 1).val * f0 ^ (w 0).val) * f1 ^ (w 1).val *
                      (f2 ^ (v 2).val * f2 ^ (w 2).val) := by rw [c01]
                  _ = f0 ^ (v 0).val * f1 ^ (v 1).val * (f0 ^ (w 0).val * (f1 ^ (w 1).val * f2 ^ (v 2).val)) *
                      f2 ^ (w 2).val := by group
                  _ = f0 ^ (v 0).val * f1 ^ (v 1).val * (f0 ^ (w 0).val * (f2 ^ (v 2).val * f1 ^ (w 1).val)) *
                      f2 ^ (w 2).val := by rw [c12]
                  _ = f0 ^ (v 0).val * f1 ^ (v 1).val * ((f0 ^ (w 0).val * f2 ^ (v 2).val) * f1 ^ (w 1).val) *
                      f2 ^ (w 2).val := by group
                  _ = f0 ^ (v 0).val * f1 ^ (v 1).val * ((f2 ^ (v 2).val * f0 ^ (w 0).val) * f1 ^ (w 1).val) *
                      f2 ^ (w 2).val := by rw [c02]
                  _ = (f0 ^ (v 0).val * f1 ^ (v 1).val * f2 ^ (v 2).val) *
                      (f0 ^ (w 0).val * f1 ^ (w 1).val * f2 ^ (w 2).val) := by group
          _ = 1 := by
                rw [hval]
                exact hsq _ (P₀.mul_mem (P₀.mul_mem (P₀.pow_mem hf0 _) (P₀.pow_mem hf1 _)) (P₀.pow_mem hf2 _))
      have hzero : v + w = 0 := by
        have hz2 : v 2 + w 2 = 0 := by
          by_contra hne2
          have h1 : (v 2 + w 2).val = 1 := by
            rcases zmod2_cases (v 2 + w 2) with h0 | h1
            · exact absurd h0 hne2
            · rw [h1]; rfl
          rw [h1, pow_one] at hprod1
          have hf2_eq : f2 = f0 ^ (v 0 + w 0).val * f1 ^ (v 1 + w 1).val := by
            have h2 := congrArg (fun u => u * f2) hprod1
            rw [mul_assoc, hsq f2 hf2, mul_one, one_mul] at h2
            exact h2.symm
          rcases zmod2_cases (v 0 + w 0) with ha | ha <;> rcases zmod2_cases (v 1 + w 1) with hb | hb <;>
            rw [ha, hb] at hf2_eq <;>
            simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one] at hf2_eq
          · exact he₀_ne1 (by
              have : t₀ ^ 2 * e₀ * (t₀ ^ 2)⁻¹ = 1 := hf2_eq
              calc e₀ = (t₀ ^ 2)⁻¹ * (t₀ ^ 2 * e₀ * (t₀ ^ 2)⁻¹) * t₀ ^ 2 := by group
                _ = 1 := by rw [this]; group)
          · exact (hne_f 1 2 (by decide) (by decide)) (by simpa [f1, f2] using hf2_eq.symm)
          · exact (hne_f 0 2 (by decide) (by decide)) (by simpa [f0, f2] using hf2_eq.symm)
          · exact hf2_ne01 hf2_eq
        rw [hz2, ZMod.val_zero, pow_zero, mul_one] at hprod1
        have hab0 : v 0 + w 0 = 0 ∧ v 1 + w 1 = 0 := by
          rcases zmod2_cases (v 0 + w 0) with ha | ha <;> rcases zmod2_cases (v 1 + w 1) with hb | hb <;>
            rw [ha, hb] at hprod1 ⊢ <;>
            simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one] at hprod1
          · exact ⟨rfl, rfl⟩
          · exfalso; exact he₀_ne1 (by
              have : t₀ * e₀ * t₀⁻¹ = 1 := hprod1
              calc e₀ = t₀⁻¹ * (t₀ * e₀ * t₀⁻¹) * t₀ := by group
                _ = 1 := by rw [this]; group)
          · exact absurd hprod1 he₀_ne1
          · exfalso
            have hf01 : f0 = f1 := by
              have := congrArg (fun u => u * f1) hprod1
              rw [mul_assoc, hsq f1 hf1, mul_one, one_mul] at this
              exact this
            exact (hne_f 0 1 (by decide) (by decide)) (by simpa [f0, f1] using hf01)
        ext i; fin_cases i
        · exact hab0.1
        · exact hab0.2
        · exact hz2
      ext i
      exact zmod2_eq_of_add_eq_zero (congrFun hzero i)
    have hspan_surj : Function.Surjective span := by
      have hcard_eq : Fintype.card Vec3 = Fintype.card P₀ := by
        rw [← Nat.card_eq_fintype_card (α := P₀), card_sylow_two_sub hG P₀]
        rfl
      exact ((Fintype.bijective_iff_injective_and_card span).mpr ⟨hspan_inj, hcard_eq⟩).2
    obtain ⟨c, hc⟩ := hspan_surj ⟨f3, hf3⟩
    have hc_val : f0 ^ (c 0).val * f1 ^ (c 1).val * f2 ^ (c 2).val = f3 := congrArg Subtype.val hc
    have hsq : ∀ u ∈ P₀, u * u = 1 := fun u hu => by simpa [sq] using hsq1 P₀ u hu
    rcases zmod2_cases (c 0) with ha0 | ha0 <;> rcases zmod2_cases (c 1) with ha1 | ha1 <;>
      rcases zmod2_cases (c 2) with ha2 | ha2 <;>
      rw [ha0, ha1, ha2] at hc_val <;>
      simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one] at hc_val
    · -- 1 = f3
      exfalso; exact he₀_ne1 (by
        calc e₀ = (t₀ ^ 3)⁻¹ * f3 * t₀ ^ 3 := by dsimp [f3]; group
          _ = 1 := by rw [← hc_val]; group)
    · -- f2 = f3
      exfalso; exact (hne_f 2 3 (by decide) (by decide)) hc_val
    · -- f1 = f3
      exfalso; exact (hne_f 1 3 (by decide) (by decide)) (by simpa [f1, f3] using hc_val)
    · -- f1 * f2 = f3 → conjugate by t₀⁻¹ gives f0 * f1 = f2!
      exfalso
      have hconj := congrArg (fun u => t₀⁻¹ * u * t₀) hc_val
      have hlhs : t₀⁻¹ * (f1 * f2) * t₀ = f0 * f1 := by
        calc t₀⁻¹ * (f1 * f2) * t₀ = (t₀⁻¹ * f1 * t₀) * (t₀⁻¹ * f2 * t₀) := by group
          _ = f0 * f1 := by
            have h1 : t₀⁻¹ * f1 * t₀ = f0 := by dsimp [f0, f1]; group
            have h2 : t₀⁻¹ * f2 * t₀ = f1 := by dsimp [f1, f2]; rw [pow_two]; group
            rw [h1, h2]
      have hrhs : t₀⁻¹ * f3 * t₀ = f2 := by dsimp [f2, f3]; rw [pow_succ', pow_two]; group
      rw [hlhs, hrhs] at hconj
      exact hf2_ne01 hconj.symm
    · -- f0 = f3
      exfalso; exact (hne_f 0 3 (by decide) (by decide)) (by simpa [f0] using hc_val)
    · -- f0 * f2 = f3! Swap t ↦ t₀⁻¹ and e ↦ f3!
      refine ⟨t₀⁻¹, f3, H.inv_mem ht₀_H, by rw [orderOf_inv, ht₀_ord], hf3, ?_, ?_⟩
      · intro h0; exact he₀_ne1 (by
          calc e₀ = (t₀ ^ 3)⁻¹ * f3 * t₀ ^ 3 := by dsimp [f3]; group
            _ = 1 := by rw [h0]; group)
      · have h1 : t₀⁻¹ * f3 * (t₀⁻¹)⁻¹ = f2 := by dsimp [f2, f3]; rw [inv_inv, pow_succ', pow_two]; group
        have h3 : (t₀⁻¹) ^ 3 * f3 * ((t₀⁻¹) ^ 3)⁻¹ = f0 := by
          dsimp [f0, f3]; rw [inv_pow, inv_inv]; group
        rw [h1, h3]
        have hmul := congrArg (fun u => u * f2) hc_val
        rw [mul_assoc, hsq f2 hf2, mul_one] at hmul
        exact hmul
    · -- f0 * f1 = f3! Already in canonical form!
      exact ⟨t₀, e₀, ht₀_H, ht₀_ord, he₀_mem, he₀_ne1, hc_val.symm⟩
    · -- f0 * f1 * f2 = f3 → conjugate by t₀ gives f1 * f2 * f3 = f4, so f4 = f0!
      exfalso
      have hconj := congrArg (fun u => t₀ * u * t₀⁻¹) hc_val
      have hlhs : t₀ * (f0 * f1 * f2) * t₀⁻¹ = f1 * f2 * f3 := by
        calc t₀ * (f0 * f1 * f2) * t₀⁻¹ =
              (t₀ * f0 * t₀⁻¹) * (t₀ * f1 * t₀⁻¹) * (t₀ * f2 * t₀⁻¹) := by group
          _ = f1 * f2 * f3 := by
            have h01 : t₀ * f0 * t₀⁻¹ = f1 := rfl
            have h12 : t₀ * f1 * t₀⁻¹ = f2 := by simpa [f1, f2] using hf_step 1
            have h23 : t₀ * f2 * t₀⁻¹ = f3 := hf_step 2
            rw [h01, h12, h23]
      have hrhs : t₀ * f3 * t₀⁻¹ = t₀ ^ 4 * e₀ * (t₀ ^ 4)⁻¹ := hf_step 3
      rw [hlhs, hrhs, ← hc_val] at hconj
      have hcancel : f1 * f2 * (f0 * f1 * f2) = f0 := by
        calc f1 * f2 * (f0 * f1 * f2)
            = f0 * ((f1 * f2) * (f1 * f2)) := by
              rw [hP0_comm (f1 * f2) (f0 * f1 * f2) (P₀.mul_mem hf1 hf2)
                (P₀.mul_mem (P₀.mul_mem hf0 hf1) hf2)]
              group
          _ = f0 := by rw [hsq (f1 * f2) (P₀.mul_mem hf1 hf2), mul_one]
      rw [hcancel] at hconj
      exact (hne_f 0 4 (by decide) (by decide)) (by simpa [f0] using hconj)
  obtain ⟨t, e, htH, ht_ord, heP₀, he1, he3_rel⟩ := hex_te
  -- Define basis e0, e1, e2 of P₀
  let e0 : G := e
  let e1 : G := t * e * t⁻¹
  let e2 : G := t ^ 2 * e * (t ^ 2)⁻¹
  have he0_P₀ : e0 ∈ P₀ := heP₀
  have he1_P₀ : e1 ∈ P₀ := (Subgroup.mem_normalizer_iff.mp htH.1 e).mp heP₀
  have he2_P₀ : e2 ∈ P₀ := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (P₀ : Set G)).pow_mem htH.1 2) e).mp heP₀
  have hsq : ∀ u ∈ P₀, u * u = 1 := fun u hu => by simpa [sq] using hsq1 P₀ u hu
  have hbit : ∀ (u : G) (_ : u ∈ P₀) (a b : ZMod 2),
      u ^ a.val * u ^ b.val = u ^ (a + b).val := fun u hu a b => by
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one, hsq u hu]
  let vecElem (v : Vec3) : G := e0 ^ (v 0).val * e1 ^ (v 1).val * e2 ^ (v 2).val
  have hvecElem_mem : ∀ v : Vec3, vecElem v ∈ P₀ := fun v =>
    P₀.mul_mem (P₀.mul_mem (P₀.pow_mem he0_P₀ _) (P₀.pow_mem he1_P₀ _)) (P₀.pow_mem he2_P₀ _)
  have hvecElem_add : ∀ v w : Vec3, vecElem v * vecElem w = vecElem (v + w) := fun v w => by
    dsimp [vecElem]
    have c01 := hP0_comm _ _ (P₀.pow_mem he0_P₀ (w 0).val) (P₀.pow_mem he1_P₀ (v 1).val)
    have c02 := hP0_comm _ _ (P₀.pow_mem he0_P₀ (w 0).val) (P₀.pow_mem he2_P₀ (v 2).val)
    have c12 := hP0_comm _ _ (P₀.pow_mem he1_P₀ (w 1).val) (P₀.pow_mem he2_P₀ (v 2).val)
    calc (e0 ^ (v 0).val * e1 ^ (v 1).val * e2 ^ (v 2).val) *
          (e0 ^ (w 0).val * e1 ^ (w 1).val * e2 ^ (w 2).val)
        = e0 ^ (v 0).val * e1 ^ (v 1).val * ((e2 ^ (v 2).val * e0 ^ (w 0).val) * e1 ^ (w 1).val) *
          e2 ^ (w 2).val := by group
      _ = e0 ^ (v 0).val * e1 ^ (v 1).val * ((e0 ^ (w 0).val * e2 ^ (v 2).val) * e1 ^ (w 1).val) *
          e2 ^ (w 2).val := by rw [← c02]
      _ = e0 ^ (v 0).val * (e1 ^ (v 1).val * e0 ^ (w 0).val) * (e2 ^ (v 2).val * e1 ^ (w 1).val) *
          e2 ^ (w 2).val := by group
      _ = e0 ^ (v 0).val * (e0 ^ (w 0).val * e1 ^ (v 1).val) * (e1 ^ (w 1).val * e2 ^ (v 2).val) *
          e2 ^ (w 2).val := by rw [← c01, ← c12]
      _ = (e0 ^ (v 0).val * e0 ^ (w 0).val) * (e1 ^ (v 1).val * e1 ^ (w 1).val) *
          (e2 ^ (v 2).val * e2 ^ (w 2).val) := by group
      _ = e0 ^ (v 0 + w 0).val * e1 ^ (v 1 + w 1).val * e2 ^ (v 2 + w 2).val := by
          rw [hbit e0 he0_P₀, hbit e1 he1_P₀, hbit e2 he2_P₀]
  have hvecElem_conj_t : ∀ v : Vec3, t * vecElem v * t⁻¹ = vecElem (tVec v) := fun v => by
    have ht_e0 : t * e0 * t⁻¹ = e1 := rfl
    have ht_e1 : t * e1 * t⁻¹ = e2 := by dsimp [e1, e2]; rw [pow_two]; group
    have ht_e2 : t * e2 * t⁻¹ = e0 * e1 := by
      have : t * e2 * t⁻¹ = t ^ 3 * e * (t ^ 3)⁻¹ := by
        dsimp [e2]; rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, mul_inv_rev]; group
      rw [this, he3_rel]
    have hconj_pow : ∀ (u : G) (a : ZMod 2), t * u ^ a.val * t⁻¹ = (t * u * t⁻¹) ^ a.val :=
      fun u a => by rw [conj_pow]
    calc t * vecElem v * t⁻¹
        = (t * e0 ^ (v 0).val * t⁻¹) * (t * e1 ^ (v 1).val * t⁻¹) * (t * e2 ^ (v 2).val * t⁻¹) := by
          dsimp [vecElem]; group
      _ = e1 ^ (v 0).val * e2 ^ (v 1).val * (e0 * e1) ^ (v 2).val := by
          rw [hconj_pow, hconj_pow, hconj_pow, ht_e0, ht_e1, ht_e2]
      _ = e0 ^ (v 2).val * (e1 ^ (v 0).val * e1 ^ (v 2).val) * e2 ^ (v 1).val := by
          rw [Commute.mul_pow (hP0_comm e0 e1 he0_P₀ he1_P₀)]
          have c01 := hP0_comm _ _ (P₀.pow_mem he1_P₀ (v 0).val) (P₀.pow_mem he0_P₀ (v 2).val)
          have c02 := hP0_comm _ _ (P₀.pow_mem he2_P₀ (v 1).val) (P₀.pow_mem he0_P₀ (v 2).val)
          have c12 := hP0_comm _ _ (P₀.pow_mem he2_P₀ (v 1).val) (P₀.pow_mem he1_P₀ (v 2).val)
          calc e1 ^ (v 0).val * e2 ^ (v 1).val * (e0 ^ (v 2).val * e1 ^ (v 2).val)
              = e1 ^ (v 0).val * (e2 ^ (v 1).val * e0 ^ (v 2).val) * e1 ^ (v 2).val := by group
            _ = e1 ^ (v 0).val * (e0 ^ (v 2).val * e2 ^ (v 1).val) * e1 ^ (v 2).val := by rw [c02]
            _ = (e1 ^ (v 0).val * e0 ^ (v 2).val) * (e2 ^ (v 1).val * e1 ^ (v 2).val) := by group
            _ = (e0 ^ (v 2).val * e1 ^ (v 0).val) * (e1 ^ (v 2).val * e2 ^ (v 1).val) := by rw [c01, c12]
            _ = e0 ^ (v 2).val * (e1 ^ (v 0).val * e1 ^ (v 2).val) * e2 ^ (v 1).val := by group
      _ = vecElem (tVec v) := by
          rw [hbit e1 he1_P₀]
          rfl
  have hvecElem_inj : Function.Injective vecElem := by
    intro v w hvw
    have h0 : vecElem (v + w) = 1 := by
      rw [← hvecElem_add, hvw, hsq _ (hvecElem_mem w)]
    have hsum0 : v + w = 0 := by
      by_contra hne0
      obtain ⟨k, hk⟩ := exists_tPerm_pow_of_ne_zero (v + w) hne0
      have hconj_iter : ∀ n : ℕ, (t ^ n) * vecElem u0 * (t ^ n)⁻¹ = vecElem ((tVec^[n]) u0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_inv_rev, Function.iterate_succ_apply']
          calc t * t ^ n * vecElem u0 * ((t ^ n)⁻¹ * t⁻¹)
              = t * (t ^ n * vecElem u0 * (t ^ n)⁻¹) * t⁻¹ := by group
            _ = t * vecElem ((tVec^[n]) u0) * t⁻¹ := by rw [ih]
            _ = vecElem (tVec ((tVec^[n]) u0)) := hvecElem_conj_t _
      have htPerm_iter : ∀ n : ℕ, (tPerm ^ n) (some u0) = some ((tVec^[n]) u0) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
          rfl
      rw [htPerm_iter k.val, Option.some.injEq] at hk
      have he_eq1 : (t ^ k.val) * e * (t ^ k.val)⁻¹ = 1 := by
        have hu0 : vecElem u0 = e := by simp [vecElem, u0, e0, ZMod.val_one, ZMod.val_zero]
        rw [← hu0, hconj_iter k.val, hk, h0]
      exact he1 (by
        calc e = (t ^ k.val)⁻¹ * (t ^ k.val * e * (t ^ k.val)⁻¹) * t ^ k.val := by group
          _ = 1 := by rw [he_eq1]; group)
    ext i
    exact zmod2_eq_of_add_eq_zero (congrFun hsum0 i)
  -- Bijection β : P1 ≃ Sylow 2 G
  let βFun : P1 → Sylow 2 G
    | none => P₀
    | some v => vecElem v • P₁
  have hβ_inj : Function.Injective βFun := by
    rintro (_ | v) (_ | w) h
    · rfl
    · exact absurd h.symm (hP0_orb_ne ⟨vecElem w, hvecElem_mem w⟩)
    · exact absurd h (hP0_orb_ne ⟨vecElem v, hvecElem_mem v⟩)
    · congr 1
      have h1 : (⟨vecElem v, hvecElem_mem v⟩ : P₀) = ⟨vecElem w, hvecElem_mem w⟩ := hP0_orb_inj h
      exact hvecElem_inj (congrArg Subtype.val h1)
  have hβ_bij : Function.Bijective βFun := by
    refine (Fintype.bijective_iff_injective_and_card βFun).mpr ⟨hβ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card (α := Sylow 2 G), hcard_sy2]
    rfl
  let β : P1 ≃ Sylow 2 G := Equiv.ofBijective βFun hβ_bij
  -- Faithful homomorphism Φ : G →* Equiv.Perm P1
  let ρ : G →* Equiv.Perm (Sylow 2 G) := MulAction.toPermHom G (Sylow 2 G)
  have hρ_inj : Function.Injective ρ := by
    apply hom_injective_of_ne_one
    refine ⟨e, fun heq => ?_⟩
    have hfix : e • P₁ = P₁ := by
      have := congrArg (fun f : Equiv.Perm (Sylow 2 G) => f P₁) heq
      exact this
    exact he1 (hP0_free e P₁ heP₀ hP₁_ne hfix)
  let Φ : G →* Equiv.Perm P1 := (permCongrMulEquiv β.symm).toMonoidHom.comp ρ
  have hΦ_inj : Function.Injective Φ := (permCongrMulEquiv β.symm).injective.comp hρ_inj
  have hΦ_apply : ∀ (g : G) (x : P1), β (Φ g x) = g • β x := fun g x => by
    change β (β.symm (g • β x)) = g • β x
    exact β.apply_symm_apply _
  -- Check Φ e = ePerm and Φ t = tPerm
  have hΦe : Φ e = ePerm := by
    refine Equiv.Perm.ext fun x => ?_
    apply β.injective
    rw [hΦ_apply]
    cases x with
    | none =>
      change e • P₀ = P₀
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer heP₀)
    | some v =>
      change e • (vecElem v • P₁) = vecElem (v + u0) • P₁
      have hu0 : vecElem u0 = e := by simp [vecElem, u0, e0, ZMod.val_one, ZMod.val_zero]
      rw [← mul_smul, ← hu0, hvecElem_add, add_comm]
  have hΦt : Φ t = tPerm := by
    refine Equiv.Perm.ext fun x => ?_
    apply β.injective
    rw [hΦ_apply]
    cases x with
    | none =>
      change t • P₀ = P₀
      exact Sylow.smul_eq_iff_mem_normalizer.mpr htH.1
    | some v =>
      change t • (vecElem v • P₁) = vecElem (tVec v) • P₁
      have htP₁ : t • P₁ = P₁ := Sylow.smul_eq_iff_mem_normalizer.mpr htH.2
      calc t • (vecElem v • P₁) = (t * vecElem v * t⁻¹) • (t • P₁) := by
              rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
        _ = vecElem (tVec v) • P₁ := by rw [hvecElem_conj_t, htP₁]
  -- Sharp 3-transitivity: G → distinct triples of P1 is bijective!
  let Triples := {T : P1 × P1 × P1 // T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2}
  let ev3 : G → Triples := fun g =>
    ⟨(Φ g none, Φ g (some 0), Φ g (some u0)),
      ⟨fun h => by have := (Φ g).injective h; simp at this,
       fun h => by have := (Φ g).injective h; simp at this,
       fun h => by
         have h0 : (0 : Vec3) = u0 := Option.some.inj ((Φ g).injective h)
         have h00 := congrFun h0 0
         simp [u0] at h00⟩⟩
  have hev3_inj : Function.Injective ev3 := by
    intro g₁ g₂ h
    have h0 : Φ (g₁⁻¹ * g₂) none = none := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      exact (congrArg (fun T : Triples => T.1.1) h).symm
    have h1 : Φ (g₁⁻¹ * g₂) (some 0) = some 0 := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      exact (congrArg (fun T : Triples => T.1.2.1) h).symm
    have h2 : Φ (g₁⁻¹ * g₂) (some u0) = some u0 := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      exact (congrArg (fun T : Triples => T.1.2.2) h).symm
    let d := g₁⁻¹ * g₂
    have hdP₀ : d ∈ (Subgroup.normalizer (P₀ : Set G)) := by
      rw [← Sylow.smul_eq_iff_mem_normalizer]
      have := hΦ_apply d none
      rw [h0] at this; exact this.symm
    have hdP₁ : d ∈ (Subgroup.normalizer (P₁ : Set G)) := by
      rw [← Sylow.smul_eq_iff_mem_normalizer]
      have := hΦ_apply d (some 0)
      have hv0 : vecElem 0 = 1 := by simp [vecElem, ZMod.val_zero]
      rw [h1] at this
      change vecElem 0 • P₁ = d • (vecElem 0 • P₁) at this
      rw [hv0, one_smul] at this; exact this.symm
    have hdH : d ∈ H := ⟨hdP₀, hdP₁⟩
    have hde : d * e * d⁻¹ = e := by
      have := hΦ_apply d (some u0)
      rw [h2] at this
      have hu0 : vecElem u0 = e := by simp [vecElem, u0, e0, ZMod.val_one, ZMod.val_zero]
      change vecElem u0 • P₁ = d • (vecElem u0 • P₁) at this
      rw [hu0] at this
      have hdP₁' : d • P₁ = P₁ := Sylow.smul_eq_iff_mem_normalizer.mpr hdP₁
      have hdP₁_inv : d⁻¹ • P₁ = P₁ := by rw [inv_smul_eq_iff, hdP₁']
      have hconj : (d * e * d⁻¹) • P₁ = e • P₁ := by
        calc (d * e * d⁻¹) • P₁ = (d * e) • (d⁻¹ • P₁) := by rw [mul_smul]
          _ = (d * e) • P₁ := by rw [hdP₁_inv]
          _ = d • (e • P₁) := by rw [mul_smul]
          _ = e • P₁ := this.symm
      have hdeP₀ : d * e * d⁻¹ ∈ P₀ := (Subgroup.mem_normalizer_iff.mp hdP₀ e).mp heP₀
      have h1' : (⟨d * e * d⁻¹, hdeP₀⟩ : P₀) = ⟨e, heP₀⟩ := hP0_orb_inj hconj
      exact congrArg Subtype.val h1'
    have hdC : d ∈ Subgroup.centralizer ({e} : Set G) := by
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
      calc e * d = (d * e * d⁻¹) * d := by rw [hde]
        _ = d * e := by group
    rw [hcent P₀ e heP₀ he1] at hdC
    have hd1 : d = 1 := by
      have hd7 : orderOf d ∣ 7 := by
        have := orderOf_dvd_natCard (⟨d, hdH⟩ : H)
        rwa [← Subgroup.orderOf_coe, hH_card] at this
      have hd8 : orderOf d ∣ 8 := by
        have := sylow_orderOf_dvd_card P₀ hdC
        rwa [card_sylow_two_sub hG P₀] at this
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((show Nat.Coprime 7 8 by decide) ▸ Nat.dvd_gcd hd7 hd8))
    exact inv_mul_eq_one.mp hd1
  have hev3_surj : Function.Surjective ev3 := by
    let : Fintype Triples := Fintype.ofFinite Triples
    have hcard_eq : Fintype.card G = Fintype.card Triples := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG, card_distinct_triples_P1]
    exact ((Fintype.bijective_iff_injective_and_card ev3).mpr ⟨hev3_inj, hcard_eq⟩).2
  -- Pick unique w ∈ G with Φ w none = some 0, Φ w (some 0) = none, Φ w (some u0) = some u0
  obtain ⟨w, hw⟩ := hev3_surj ⟨(some 0, none, some u0),
    ⟨by simp, fun h => by have := congrFun (Option.some.inj h) 0; simp [u0] at this, by simp⟩⟩
  have hw_none : Φ w none = some 0 := congrArg (fun T : Triples => T.1.1) hw
  have hw_zero : Φ w (some 0) = none := congrArg (fun T : Triples => T.1.2.1) hw
  have hw_u0 : Φ w (some u0) = some u0 := congrArg (fun T : Triples => T.1.2.2) hw
  have hw_sq : w ^ 2 = 1 := by
    apply hev3_inj
    apply Subtype.ext
    dsimp only [ev3]
    simp only [sq, map_mul, Equiv.Perm.mul_apply, hw_none, hw_zero, hw_u0, map_one,
      Equiv.Perm.one_apply]
  have hw_ne1 : w ≠ 1 := by
    intro h1; rw [h1, map_one, Equiv.Perm.one_apply] at hw_none; simp at hw_none
  have hw_ord : orderOf w = 2 := orderOf_eq_prime_of_ne_one (by decide) hw_ne1 hw_sq
  -- w normalizes H = N_G(P₀) ⊓ N_G(P₁)
  have hwP₀ : w • P₀ = P₁ := by
    have := hΦ_apply w none
    rw [hw_none] at this
    have hv0 : vecElem 0 = 1 := by simp [vecElem, ZMod.val_zero]
    change vecElem 0 • P₁ = w • P₀ at this
    rw [hv0, one_smul] at this; exact this.symm
  have hwP₁ : w • P₁ = P₀ := by
    have := hΦ_apply w (some 0)
    rw [hw_zero] at this
    have hv0 : vecElem 0 = 1 := by simp [vecElem, ZMod.val_zero]
    change P₀ = w • (vecElem 0 • P₁) at this
    rw [hv0, one_smul] at this; exact this.symm
  have hwt_H : w * t * w⁻¹ ∈ H := by
    refine ⟨Sylow.smul_eq_iff_mem_normalizer.mp ?_, Sylow.smul_eq_iff_mem_normalizer.mp ?_⟩
    · have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by simpa [sq] using hw_sq)
      rw [hw_inv, mul_smul, mul_smul, hwP₀, Sylow.smul_eq_iff_mem_normalizer.mpr htH.2, hwP₁]
    · have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by simpa [sq] using hw_sq)
      rw [hw_inv, mul_smul, mul_smul, hwP₁, Sylow.smul_eq_iff_mem_normalizer.mpr htH.1, hwP₀]
  have hH_eq_zp : H = Subgroup.zpowers t := by
    have hle : Subgroup.zpowers t ≤ H := Subgroup.zpowers_le.mpr htH
    have hc : Nat.card (Subgroup.zpowers t) = 7 := by rw [Nat.card_zpowers, ht_ord]
    exact (card_subgroup_eq_of_le_of_card_eq hle (hc.trans hH_card.symm)).symm
  have hwt_inv : w * t * w⁻¹ = t⁻¹ := by
    have hmem : w * t * w⁻¹ ∈ Subgroup.zpowers t := hH_eq_zp ▸ hwt_H
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have ha_ex : ∃ a : Fin 7, w * t * w⁻¹ = t ^ a.val := by
      have hm := Int.emod_nonneg k (by decide : (7 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 7)
      refine ⟨⟨(k % 7).toNat, by omega⟩, ?_⟩
      have hdiv : 7 * (k / 7) + k % 7 = k := Int.mul_ediv_add_emod k 7
      have hnat : ((k % 7).toNat : ℤ) = k % 7 := Int.toNat_of_nonneg hm
      have ht7z : t ^ (7 : ℤ) = 1 := by exact_mod_cast (ht_ord ▸ pow_orderOf_eq_one t)
      calc w * t * w⁻¹ = t ^ k := hk.symm
        _ = t ^ (7 * (k / 7) + k % 7) := by rw [hdiv]
        _ = (t ^ (7 : ℤ)) ^ (k / 7) * t ^ (k % 7) := by rw [zpow_add, zpow_mul]
        _ = t ^ ((k % 7).toNat : ℤ) := by rw [ht7z, one_zpow, one_mul, hnat]
        _ = t ^ (k % 7).toNat := zpow_natCast t _
    obtain ⟨a, ha⟩ := ha_ex
    have ha2 : t ^ (a.val * a.val) = t := by
      have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by simpa [sq] using hw_sq)
      have hww : w * w = 1 := by simpa [sq] using hw_sq
      calc t ^ (a.val * a.val) = (t ^ a.val) ^ a.val := pow_mul t a.val a.val
        _ = (w * t * w⁻¹) ^ a.val := by rw [ha]
        _ = w * t ^ a.val * w⁻¹ := by rw [conj_pow]
        _ = w * (w * t * w⁻¹) * w⁻¹ := by rw [ha]
        _ = (w * w) * t * (w * w) := by rw [hw_inv]; group
        _ = t := by rw [hww, one_mul, mul_one]
    have ha2_mod : 7 ∣ (a.val * a.val - 1) ∧ 1 ≤ a.val * a.val := by
      have hpos : 1 ≤ a.val * a.val := by
        by_contra h0
        have ha0 : a.val = 0 := by nlinarith
        rw [ha0, mul_zero, pow_zero] at ha2
        rw [← ha2, orderOf_one] at ht_ord; omega
      have hpow1 : t ^ (a.val * a.val - 1) = 1 := by
        have : t * t ^ (a.val * a.val - 1) = t * 1 := by
          rw [← pow_succ', show a.val * a.val - 1 + 1 = a.val * a.val by omega, ha2, mul_one]
        exact mul_left_cancel this
      refine ⟨?_, hpos⟩
      have := orderOf_dvd_of_pow_eq_one hpow1
      rwa [ht_ord] at this
    have ha_ne1 : a.val ≠ 1 := by
      intro h1
      rw [h1, pow_one] at ha
      have hcomm : Commute t w := by
        calc t * w = (w * t * w⁻¹) * w := by rw [ha]
          _ = w * t := by group
      have ho14 : orderOf (t * w) = 14 := by
        rw [mul_orderOf_comm hcomm (by rw [ht_ord, hw_ord]; decide), ht_ord, hw_ord]
      exact no_order_14 hG hnc (t * w) ho14
    have ha6 : a.val = 6 := by
      rcases a with ⟨av, hav⟩
      obtain ⟨hmod, hpos⟩ := ha2_mod
      dsimp only at hmod hpos ha_ne1 ⊢
      interval_cases av <;> simp at hmod hpos ha_ne1
      rfl
    rw [ha, ha6]
    have ht7 : t ^ 7 = 1 := ht_ord ▸ pow_orderOf_eq_one t
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ht7])
  -- Check Φ w = wPerm!
  have hΦw : Φ w = wPerm := by
    refine Equiv.Perm.ext fun x => ?_
    cases x with
    | none => exact hw_none.trans wPerm_none.symm
    | some v =>
      by_cases hv : v = 0
      · rw [hv]; exact hw_zero.trans wPerm_some_zero.symm
      · obtain ⟨k, hk⟩ := exists_tPerm_pow_of_ne_zero v hv
        rw [← hk]
        have hcomm : w * t ^ k.val = (t⁻¹) ^ k.val * w := by
          calc w * t ^ k.val = (w * t ^ k.val * w⁻¹) * w := by group
            _ = (w * t * w⁻¹) ^ k.val * w := by rw [conj_pow]
            _ = (t⁻¹) ^ k.val * w := by rw [hwt_inv]
        calc Φ w ((tPerm ^ k.val) (some u0))
            = Φ w ((Φ (t ^ k.val)) (some u0)) := by rw [map_pow, hΦt]
          _ = Φ (w * t ^ k.val) (some u0) := by rw [map_mul, Equiv.Perm.mul_apply]
          _ = Φ ((t⁻¹) ^ k.val * w) (some u0) := by rw [hcomm]
          _ = ((tPerm⁻¹) ^ k.val) (some u0) := by
                rw [map_mul, Equiv.Perm.mul_apply, hw_u0, map_pow, map_inv, hΦt]
          _ = wPerm ((tPerm ^ k.val) (some u0)) := (wPerm_tPerm_pow k).symm
  -- Prove Φ.range = G504
  have hclosure_top : Subgroup.closure ({e, t, w} : Set G) = ⊤ := by
    let K := Subgroup.closure ({e, t, w} : Set G)
    have heK : e ∈ K := Subgroup.subset_closure (by simp)
    have htK : t ∈ K := Subgroup.subset_closure (by simp)
    have hwK : w ∈ K := Subgroup.subset_closure (by simp)
    have hP0_le_K : (P₀ : Subgroup G) ≤ K := by
      have he0K : e0 ∈ K := heK
      have he1K : e1 ∈ K := K.mul_mem (K.mul_mem htK heK) (K.inv_mem htK)
      have he2K : e2 ∈ K := K.mul_mem (K.mul_mem (K.pow_mem htK 2) heK) (K.inv_mem (K.pow_mem htK 2))
      have hvec_surj : Function.Surjective (fun v : Vec3 => (⟨vecElem v, hvecElem_mem v⟩ : P₀)) := by
        have hcard_eq : Fintype.card Vec3 = Fintype.card P₀ := by
          rw [← Nat.card_eq_fintype_card (α := P₀), card_sylow_two_sub hG P₀]; rfl
        exact ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b h => hvecElem_inj (congrArg Subtype.val h), hcard_eq⟩).2
      intro g hgP₀
      obtain ⟨v, hv⟩ := hvec_surj ⟨g, hgP₀⟩
      have hg_eq : g = vecElem v := (congrArg Subtype.val hv).symm
      rw [hg_eq]
      exact K.mul_mem (K.mul_mem (K.pow_mem he0K _) (K.pow_mem he1K _)) (K.pow_mem he2K _)
    have hH_le_K : H ≤ K := by rw [hH_eq_zp]; exact Subgroup.zpowers_le.mpr htK
    have hNP0_le_K : (Subgroup.normalizer (P₀ : Set G)) ≤ K := by
      let J := (P₀ : Subgroup G) ⊔ H
      have hJ_le_NP0 : J ≤ (Subgroup.normalizer (P₀ : Set G)) := sup_le Subgroup.le_normalizer inf_le_left
      have hJ_le_K : J ≤ K := sup_le hP0_le_K hH_le_K
      have h8dvd : 8 ∣ Nat.card J := (card_sylow_two_sub hG P₀) ▸ Subgroup.card_dvd_of_le le_sup_left
      have h7dvd : 7 ∣ Nat.card J := hH_card ▸ Subgroup.card_dvd_of_le le_sup_right
      have h56dvd : 56 ∣ Nat.card J :=
        (show Nat.Coprime 8 7 by decide).mul_dvd_of_dvd_of_dvd h8dvd h7dvd
      have hJ_dvd56 : Nat.card J ∣ 56 := hNP0_card ▸ Subgroup.card_dvd_of_le hJ_le_NP0
      have hJ56 : Nat.card J = 56 := Nat.dvd_antisymm hJ_dvd56 h56dvd
      have hJ_eq : J = (Subgroup.normalizer (P₀ : Set G)) := card_subgroup_eq_of_le_of_card_eq hJ_le_NP0 (hJ56.trans hNP0_card.symm)
      exact hJ_eq ▸ hJ_le_K
    have hw_not_NP0 : w ∉ (Subgroup.normalizer (P₀ : Set G)) := fun h =>
      hP₁_ne (hwP₀.symm.trans (Sylow.smul_eq_iff_mem_normalizer.mpr h))
    have hK_gt56 : 56 < Nat.card K := by
      have hd := hNP0_card ▸ Subgroup.card_dvd_of_le hNP0_le_K
      have hne56 : Nat.card K ≠ 56 := fun h56 => by
        have heq := card_subgroup_eq_of_le_of_card_eq hNP0_le_K (hNP0_card.trans h56.symm)
        exact hw_not_NP0 (heq ▸ hwK)
      exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hd) hne56.symm
    by_contra hK_ne
    have hidx9 := no_proper_subgroup_index_le_eight hG K hK_ne
    have hm := natCard_mul_index K
    rw [hG] at hm
    nlinarith
  have hrange : Φ.range = G504 := by
    calc Φ.range = Subgroup.map Φ ⊤ := MonoidHom.range_eq_map Φ
      _ = Subgroup.map Φ (Subgroup.closure ({e, t, w} : Set G)) := by rw [hclosure_top]
      _ = Subgroup.closure (Φ '' {e, t, w}) := MonoidHom.map_closure Φ _
      _ = G504 := by simp [G504, Set.image_insert_eq, hΦe, hΦt, hΦw]
  exact ⟨(MonoidHom.ofInjective hΦ_inj).trans (MulEquiv.subgroupCongr hrange)⟩

end Structure504

end SimpleGroup504
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/714e56be18ed698a1bcc92ebb09166f9402efb27/proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)

/-
# Simple group orders above 504 through 600

Sylow numbers and faithful permutation representations reduce the interval to
four orders. Transfer and Sylow intersections
exclude those orders.
-/

open scoped BigOperators

namespace OMA.EvenSimple504To660

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma exists_inj_hom_alternating_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) {m : ℕ} (hidx : H.index = m) :
    ∃ φ : S →* alternatingGroup (Fin m), Function.Injective φ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin m := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : Function.Injective φ₀ := toPermHom_quotient_injective H hH
  let φ : S →* Equiv.Perm (Fin m) := (permCongrMulEquiv eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (permCongrMulEquiv eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hmem_alt : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  refine ⟨{ toFun := fun x => ⟨φ x, hmem_alt x⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b => Subtype.ext (map_mul φ a b) },
    fun a b h => hφ_inj (congrArg Subtype.val h)⟩

lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let m := H.index
  obtain ⟨φ_alt, hφ_alt_inj⟩ := exists_inj_hom_alternating_of_index hnc H hH (m := m) rfl
  have hS_eq : Nat.card S = Nat.card φ_alt.range :=
    Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have hdvd_alt : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have hperm_le1 : Nat.card (alternatingGroup (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ_alt hφ_alt_inj).trans hperm_le1
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have halt_mul : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := hdvd_alt
  refine ⟨d, ?_⟩
  rw [← halt_mul, hd, mul_assoc]

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma not_card_eq_pow_mul_of_not_dvd_half_fact {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (2 * (p ^ k * m) ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := two_mul_card_dvd_index_factorial hnc P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    have : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

lemma not_card_eq_pow_mul_unique_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := sylow_card_of_eq_pow_mul p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  classical
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  let inc (x : H) : K := ⟨x.1, hle x.2⟩
  have hinj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc]⟩
  apply le_antisymm hle
  intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
  have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2

/-- Burnside normal `p`-complement contradiction when `N_S(P) ≤ C_S(P)`. -/
lemma false_of_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < Nat.card P)
    (hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = Nat.card P := hcomp.symm.index_eq_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If `|S| = p * m` (`p` prime, `¬ p ∣ m`) and the only `d > 1` dividing `m` with `d % p = 1`
is `d = m`, then `N_S(P) = P ≤ C_S(P)`, contradicting simplicity by Burnside transfer! -/
lemma not_card_eq_prime_mul_self_norm {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (honly : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1 ∨ d.val = m)
    (hcard : Nat.card S = p * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hp_dvd : p ∣ Nat.card S := by rw [hcard]; exact dvd_mul_right p m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul p 1 m hp (by omega) hpm (by simpa [pow_one] using hcard) P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hnp_or : Nat.card (Sylow p S) = 1 ∨ Nat.card (Sylow p S) = m :=
    honly ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  have hnp_eq : Nat.card (Sylow p S) = m := hnp_or.resolve_left (by omega)
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = m := (Sylow.card_eq_index_normalizer P).symm.trans hnp_eq
  have hN_card : Nat.card N = p := by
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  have hP_eq_N : P.toSubgroup = N :=
    subgroup_eq_of_le_of_card_eq P.le_normalizer (hP_card.trans hN_card.symm)
  obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  have : IsMulCommutative P.toSubgroup := ⟨⟨fun a b => by
    obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
    exact zpow_mul_comm g₀ u v⟩⟩
  have hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    change N ≤ Subgroup.centralizer (P : Set S)
    rw [← hP_eq_N]; exact P.le_centralizer
  exact false_of_normalizer_le_centralizer hnc hp P (hP_card.symm ▸ hp.one_lt) hNP

lemma isPGroup_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ}
    {P K N : Subgroup G} (hP : IsPGroup p P) (hKP : K ≤ P) (hKN : K ≤ N) :
    IsPGroup p (K.subgroupOf N) :=
  (hP.to_subgroup (K.subgroupOf P)).of_equiv
    { toFun := fun z => ⟨⟨z.1.1, hKN z.2⟩, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, hKP z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- The nine Sylow 2-subgroups must intersect pairwise in order eight.
An involution in such an intersection fixes five Sylow subgroups.
The induced triples through their pairwise intersections would partition
the twenty ordered distinct pairs into classes of size six. -/
lemma not_simple_card_576 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 576) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow 2 S) := finite_sylow S 2
  let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
  have hproper_le72 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 72 := by
    intro H hH
    have hdvd := two_mul_card_dvd_index_factorial hnc H hH
    rw [hcard] at hdvd
    have hidx_ge8 : 8 ≤ H.index := by
      by_contra hlt8
      set idx := H.index
      interval_cases idx <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    have h8 : 8 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hidx_ge8
    omega
  have hP2_card : ∀ P : Sylow 2 S, Nat.card P = 64 := fun P =>
    sylow_card_of_eq_pow_mul 2 6 9 (by decide) (by decide) (by decide) hcard P
  have hn2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := two_le_card_sylow hnc (by decide) (by omega)
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have hP₀_idx : P₀.toSubgroup.index = 9 := by
    have hm := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
    rw [hP2_card P₀, hcard] at hm; omega
  have hn2_eq9 : Nat.card (Sylow 2 S) = 9 := by
    have hdvd : Nat.card (Sylow 2 S) ∣ 9 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hle : Nat.card (Sylow 2 S) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 9 := by
      set c := Nat.card (Sylow 2 S); interval_cases c <;> omega
    rcases hcases with hc3 | hc9
    · exfalso
      let N := Subgroup.normalizer (P₀ : Set S)
      have hN_idx : N.index = 3 := (Sylow.card_eq_index_normalizer P₀).symm.trans hc3
      have hN_ne_top : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
      have hN_card : Nat.card N = 192 := by
        have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
      have := hproper_le72 N hN_ne_top
      omega
    · exact hc9
  have hnorm_eq_self : ∀ P : Sylow 2 S, Subgroup.normalizer (P : Set S) = P.toSubgroup := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 9 := (Sylow.card_eq_index_normalizer P).symm.trans hn2_eq9
    have hN_card : Nat.card N = 64 := by
      have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
    exact (subgroup_eq_of_le_of_card_eq P.le_normalizer ((hP2_card P).trans hN_card.symm)).symm
  have hinf_ge8 : ∀ P Q : Sylow 2 S, 8 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) := by
    intro P Q
    let _ : Fintype P.toSubgroup := Fintype.ofFinite _
    let _ : Fintype Q.toSubgroup := Fintype.ofFinite _
    let mulPQ (ab : P.toSubgroup × Q.toSubgroup) : S := ab.1.1 * ab.2.1
    let fibCard (s : S) : ℕ := Fintype.card {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}
    have hsum : ∑ s : S, fibCard s = 4096 := by
      have hsig : Fintype.card (Σ s : S, {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}) =
          Fintype.card (P.toSubgroup × Q.toSubgroup) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv mulPQ)
      rw [Fintype.card_sigma, Fintype.card_prod, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = 64 from hP2_card P,
        show Nat.card Q.toSubgroup = 64 from hP2_card Q] at hsig
      exact hsig
    obtain ⟨s₀, _, hs₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨1, Finset.mem_univ 1⟩ fibCard
    set M := fibCard s₀
    have h4096_le : 4096 ≤ 576 * M := by
      have hcardS : (Finset.univ : Finset S).card = 576 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
      rw [← hsum, ← hcardS]
      calc ∑ s ∈ Finset.univ, fibCard s
          ≤ ∑ _s ∈ (Finset.univ : Finset S), M := Finset.sum_le_sum fun s _ => by
              rw [← hs₀_sup]; exact Finset.le_sup (f := fibCard) (Finset.mem_univ s)
        _ = (Finset.univ : Finset S).card * M := by rw [Finset.sum_const, smul_eq_mul]
    have hM_ge8 : 8 ≤ fibCard s₀ := by change 8 ≤ M; omega
    obtain ⟨ab₀⟩ : Nonempty {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 8) hM_ge8)
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    let _ : Fintype D := Fintype.ofFinite _
    let toD (ab : {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀}) : D :=
      ⟨ab₀.1.1.1⁻¹ * ab.1.1.1, P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ab₀.1.1.2) ab.1.1.2, by
        have h0 : ab₀.1.1.1 * ab₀.1.2.1 = s₀ := ab₀.2
        have h1 : ab.1.1.1 * ab.1.2.1 = s₀ := ab.2
        have heq : ab₀.1.1.1⁻¹ * ab.1.1.1 = ab₀.1.2.1 * ab.1.2.1⁻¹ := by
          apply mul_left_cancel (a := ab₀.1.1.1)
          apply mul_right_cancel (b := ab.1.2.1)
          calc ab₀.1.1.1 * (ab₀.1.1.1⁻¹ * ab.1.1.1) * ab.1.2.1
              = ab.1.1.1 * ab.1.2.1 := by group
            _ = ab₀.1.1.1 * ab₀.1.2.1 := h1.trans h0.symm
            _ = ab₀.1.1.1 * (ab₀.1.2.1 * ab.1.2.1⁻¹) * ab.1.2.1 := by group
        rw [heq]
        exact Q.toSubgroup.mul_mem ab₀.1.2.2 (Q.toSubgroup.inv_mem ab.1.2.2)⟩
    have htoD_inj : Function.Injective toD := by
      intro x₁ x₂ hx
      have ha : x₁.1.1.1 = x₂.1.1.1 := mul_left_cancel (congrArg Subtype.val hx)
      have hb : x₁.1.2.1 = x₂.1.2.1 := by
        have h1 : x₁.1.1.1 * x₁.1.2.1 = x₂.1.1.1 * x₂.1.2.1 := x₁.2.trans x₂.2.symm
        rw [ha] at h1
        exact mul_left_cancel h1
      apply Subtype.ext
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    have hM_le_D : fibCard s₀ ≤ Nat.card D := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toD htoD_inj
    change 8 ≤ Nat.card D
    omega
  have hnorm_grow : ∀ (P : Sylow 2 S) (D : Subgroup S),
      D ≤ P.toSubgroup → Nat.card D < 64 →
      2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ Subgroup.normalizer (D : Set S) : Subgroup S) := by
    intro P D hDP hD_lt
    let DP : Subgroup P.toSubgroup := D.subgroupOf P.toSubgroup
    have hDP_card : Nat.card DP = Nat.card D :=
      Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hDP z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hDP_ne_top : DP ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.card_top, show Nat.card P.toSubgroup = 64 from hP2_card P] at hDP_card
      omega
    have : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
    have hnc_P : NormalizerCondition P.toSubgroup := Group.normalizerCondition_of_isNilpotent
    let NP_D : Subgroup P.toSubgroup := Subgroup.normalizer (DP : Set P.toSubgroup)
    have hDP_lt_NP : DP < NP_D := lt_of_le_of_ne DP.le_normalizer fun heq =>
      hDP_ne_top (normalizerCondition_iff_only_full_group_self_normalizing.mp hnc_P DP heq.symm)
    let PN : Subgroup S := P.toSubgroup ⊓ Subgroup.normalizer (D : Set S)
    have hmap_le : NP_D.map P.toSubgroup.subtype ≤ PN := by
      rintro g ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_⟩
      change u.1 ∈ Subgroup.normalizer (D : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        have h1 := (Subgroup.mem_normalizer_iff.mp hu ⟨z, hDP hz⟩).mp hz
        exact h1
      · intro hz
        have huz_P : u.1 * z * u.1⁻¹ ∈ P.toSubgroup := hDP hz
        have hz_P : z ∈ P.toSubgroup := by
          have h := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem u.2) huz_P) u.2
          simpa [mul_assoc] using h
        exact (Subgroup.mem_normalizer_iff.mp hu ⟨z, hz_P⟩).mpr hz
    have hNP_card_lt : Nat.card D < Nat.card PN := by
      obtain ⟨u, hu_NP, hu_not_DP⟩ : ∃ u ∈ NP_D, u ∉ DP := by
        by_contra! hall
        exact hDP_lt_NP.ne (le_antisymm hDP_lt_NP.le hall)
      have hD_le_PN : D ≤ PN := le_inf hDP D.le_normalizer
      have hu_PN : u.1 ∈ PN := hmap_le ⟨u, hu_NP, rfl⟩
      have hu_not_D : u.1 ∉ D := hu_not_DP
      by_contra hle_card
      have heq_D_PN := subgroup_eq_of_le_of_card_eq hD_le_PN
        (le_antisymm (Subgroup.card_le_of_le hD_le_PN) (by omega))
      exact hu_not_D (heq_D_PN ▸ hu_PN)
    have hD_dvd_64 : Nat.card D ∣ 64 :=
      (hP2_card P) ▸ Subgroup.card_dvd_of_le hDP
    have hPN_dvd_64 : Nat.card PN ∣ 64 :=
      (hP2_card P) ▸ Subgroup.card_dvd_of_le inf_le_left
    have hD_le64 : Nat.card D ≤ 64 := Nat.le_of_dvd (by decide) hD_dvd_64
    have hPN_le64 : Nat.card PN ≤ 64 := Nat.le_of_dvd (by decide) hPN_dvd_64
    have h : ∀ a b : Fin 65, a.val ∣ 64 → b.val ∣ 64 →
        a.val < b.val → 2 * a.val ∣ b.val := by decide
    exact h ⟨Nat.card D, by omega⟩ ⟨Nat.card PN, by omega⟩
      hD_dvd_64 hPN_dvd_64 hNP_card_lt
  let DistPQ := {pq : Sylow 2 S × Sylow 2 S // pq.1 ≠ pq.2}
  let _ : Fintype DistPQ := Fintype.ofFinite _
  have : Nontrivial (Sylow 2 S) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]; decide)
  obtain ⟨P_a, P_b, hPab⟩ := exists_pair_ne (Sylow 2 S)
  let intCard (pq : DistPQ) : ℕ := Nat.card (pq.1.1.toSubgroup ⊓ pq.1.2.toSubgroup : Subgroup S)
  obtain ⟨pq_m, _, hpq_sup⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨(P_a, P_b), hPab⟩, Finset.mem_univ _⟩ intCard
  set k_max := intCard pq_m
  have hk_max_ge : ∀ pq : DistPQ, intCard pq ≤ k_max := fun pq => by
    rw [← hpq_sup]; exact Finset.le_sup (f := intCard) (Finset.mem_univ pq)
  have hmax_pair_prop : ∀ (P Q : Sylow 2 S) (hne : P ≠ Q),
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = k_max →
      6 * k_max ∣ Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ≤ 72 := by
    intro P Q hne hk_eq
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hk_D : Nat.card D = k_max := hk_eq
    have hk_ge8 : 8 ≤ k_max := hk_eq ▸ hinf_ge8 P Q
    have hk_lt64 : k_max < 64 := by
      by_contra hge64
      have hle64 : Nat.card D ≤ 64 :=
        Nat.le_of_dvd (by decide) ((hP2_card P) ▸ Subgroup.card_dvd_of_le inf_le_left)
      have hc64 : Nat.card D = 64 := by omega
      have hDP_eq : D = P.toSubgroup := subgroup_eq_of_le_of_card_eq inf_le_left (hc64.trans (hP2_card P).symm)
      have hDQ_eq : D = Q.toSubgroup := subgroup_eq_of_le_of_card_eq inf_le_right (hc64.trans (hP2_card Q).symm)
      exact hne (Sylow.ext (hDP_eq.symm.trans hDQ_eq))
    let N : Subgroup S := Subgroup.normalizer (D : Set S)
    have hN_ne_top : N ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hk_D; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hk_D; omega
    have hN_le72 : Nat.card N ≤ 72 := hproper_le72 N hN_ne_top
    let PN : Subgroup S := P.toSubgroup ⊓ N
    let QN : Subgroup S := Q.toSubgroup ⊓ N
    have h2k_PN : 2 * k_max ∣ Nat.card PN := hk_D ▸ hnorm_grow P D inf_le_left (hk_D.symm ▸ hk_lt64)
    have h2k_QN : 2 * k_max ∣ Nat.card QN := hk_D ▸ hnorm_grow Q D inf_le_right (hk_D.symm ▸ hk_lt64)
    let _ : Finite (Sylow 2 N) := finite_sylow N 2
    let PN_sub : Subgroup N := PN.subgroupOf N
    let QN_sub : Subgroup N := QN.subgroupOf N
    have hPN_pg : IsPGroup 2 PN_sub := isPGroup_subgroupOf_of_le P.isPGroup' inf_le_left inf_le_right
    have hQN_pg : IsPGroup 2 QN_sub := isPGroup_subgroupOf_of_le Q.isPGroup' inf_le_left inf_le_right
    obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
    obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
    have hT12_ne : T₁ ≠ T₂ := by
      intro hT_eq
      let U : Subgroup S := T₁.toSubgroup.map N.subtype
      have hU_pg : IsPGroup 2 U := T₁.isPGroup'.map N.subtype
      obtain ⟨R, hU_le_R⟩ := hU_pg.exists_le_sylow
      have hPN_le_PR : PN ≤ P.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
      have hQN_le_QR : QN ≤ Q.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
      have hPN_gt : k_max < Nat.card PN := by
        have hpos : 0 < Nat.card PN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_PN; omega
      have hQN_gt : k_max < Nat.card QN := by
        have hpos : 0 < Nat.card QN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_QN; omega
      have hPR_eq : P = R := by
        by_contra hPR
        have hle := hk_max_ge ⟨(P, R), hPR⟩
        have hgt : k_max < intCard ⟨(P, R), hPR⟩ :=
          lt_of_lt_of_le hPN_gt (Subgroup.card_le_of_le hPN_le_PR)
        omega
      have hQR_eq : Q = R := by
        by_contra hQR
        have hle := hk_max_ge ⟨(Q, R), hQR⟩
        have hgt : k_max < intCard ⟨(Q, R), hQR⟩ :=
          lt_of_lt_of_le hQN_gt (Subgroup.card_le_of_le hQN_le_QR)
        omega
      exact hne (hPR_eq.trans hQR_eq.symm)
    have hn2_N_ge2 : 2 ≤ Nat.card (Sylow 2 N) := by
      have : Nontrivial (Sylow 2 N) := ⟨T₁, T₂, hT12_ne⟩
      exact Finite.one_lt_card
    have h2k_T₁ : 2 * k_max ∣ Nat.card T₁ := by
      have hPN_sub_card : Nat.card PN_sub = Nat.card PN :=
        Nat.card_congr
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact h2k_PN.trans (hPN_sub_card.symm ▸ Subgroup.card_dvd_of_le hPN_le_T₁)
    have hidx_gt1 : 1 < T₁.toSubgroup.index := by
      have hdvd_idx := Sylow.card_dvd_index T₁
      have hpos : 0 < T₁.toSubgroup.index := by
        have hm := T₁.toSubgroup.index_mul_card
        have hcN : 0 < Nat.card N := Nat.card_pos
        by_contra h0; have hz : T₁.toSubgroup.index = 0 := by omega
        rw [hz, zero_mul] at hm; omega
      have := Nat.le_of_dvd hpos hdvd_idx
      omega
    have hnot2_idx : ¬ 2 ∣ T₁.toSubgroup.index := T₁.not_dvd_index
    have hidx_dvd_576 : T₁.toSubgroup.index ∣ 576 := by
      have h1 : T₁.toSubgroup.index ∣ Nat.card N := Subgroup.index_dvd_card T₁.toSubgroup
      exact h1.trans (hcard ▸ N.card_subgroup_dvd_card)
    have h3_dvd_idx : 3 ∣ T₁.toSubgroup.index := by
      have hle := (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card T₁.toSubgroup)).trans hN_le72
      have h : ∀ i : Fin 73, 1 < i.val → ¬ 2 ∣ i.val → i.val ∣ 576 → 3 ∣ i.val := by decide
      exact h ⟨T₁.toSubgroup.index, by omega⟩ hidx_gt1 hnot2_idx hidx_dvd_576
    have h6k_N : 6 * k_max ∣ Nat.card N := by
      rw [← T₁.toSubgroup.index_mul_card]
      obtain ⟨a, ha⟩ := h3_dvd_idx
      obtain ⟨b, hb⟩ := h2k_T₁
      refine ⟨a * b, ?_⟩
      rw [ha, hb]; ring
    exact ⟨h6k_N, hN_le72⟩
  obtain ⟨h6k_m, hNm_le72⟩ := hmax_pair_prop pq_m.1.1 pq_m.1.2 pq_m.2 rfl
  have hk_max_eq8 : k_max = 8 := by
    have hk_ge8 : 8 ≤ k_max := hinf_ge8 pq_m.1.1 pq_m.1.2
    have hpos_Nm : 0 < Nat.card (Subgroup.normalizer ((pq_m.1.1.toSubgroup ⊓ pq_m.1.2.toSubgroup : Subgroup S) : Set S)) :=
      Nat.card_pos
    have h6k_le : 6 * k_max ≤ 72 :=
      (Nat.le_of_dvd hpos_Nm h6k_m).trans hNm_le72
    have hk_dvd64 : k_max ∣ 64 :=
      hP2_card pq_m.1.1 ▸ Subgroup.card_dvd_of_le inf_le_left
    set km := k_max
    change 8 ≤ km at hk_ge8
    change 6 * km ≤ 72 at h6k_le
    change km ∣ 64 at hk_dvd64
    have hkm_le12 : km ≤ 12 := by omega
    interval_cases km <;> omega
  have hall_pair_8_48 : ∀ (P Q : Sylow 2 S), P ≠ Q →
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 8 ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) = 48 ∧
      Nat.card (Sylow 2 (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S))) = 3 := by
    intro P Q hne
    have hc8 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 8 :=
      le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(P, Q), hne⟩) (hinf_ge8 P Q)
    obtain ⟨h48_dvd, hle72⟩ := hmax_pair_prop P Q hne (hc8.trans hk_max_eq8.symm)
    rw [hk_max_eq8] at h48_dvd
    let N := Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)
    have hpos : 0 < Nat.card N := Nat.card_pos
    have h48_dvd_N : 48 ∣ Nat.card N := h48_dvd
    have hc48 : Nat.card N = 48 := by
      obtain ⟨m, hm⟩ := h48_dvd_N
      have hle_N : Nat.card N ≤ 72 := hle72
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
    let _ : Finite (Sylow 2 N) := finite_sylow N 2
    let T₀ : Sylow 2 N := Classical.arbitrary _
    have hT₀_card : Nat.card T₀ = 16 :=
      sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hc48 T₀
    have hT₀_idx : T₀.toSubgroup.index = 3 := by
      have hm := T₀.toSubgroup.index_mul_card
      change T₀.toSubgroup.index * Nat.card T₀ = Nat.card N at hm
      rw [hT₀_card, hc48] at hm; omega
    have hn2_dvd3 : Nat.card (Sylow 2 N) ∣ 3 := hT₀_idx ▸ Sylow.card_dvd_index T₀
    have hn2_ge2_N : 2 ≤ Nat.card (Sylow 2 N) := by
      by_contra hlt2
      have hsub : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hPN_dvd : 16 ∣ Nat.card (P.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := hnorm_grow P (P.toSubgroup ⊓ Q.toSubgroup) inf_le_left (by rw [hc8]; decide)
        rwa [hc8] at h0
      let PN_sub : Subgroup N := (P.toSubgroup ⊓ N).subgroupOf N
      have hPN_pg : IsPGroup 2 PN_sub := isPGroup_subgroupOf_of_le P.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
      let QN_sub : Subgroup N := (Q.toSubgroup ⊓ N).subgroupOf N
      have hQN_pg : IsPGroup 2 QN_sub := isPGroup_subgroupOf_of_le Q.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
      have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
      obtain ⟨R, hU_le_R⟩ := (T₁.isPGroup'.map N.subtype).exists_le_sylow
      have hPN_card_ge16 : 16 ≤ Nat.card (P.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hPN_dvd
      have hQN_dvd : 16 ∣ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := hnorm_grow Q (P.toSubgroup ⊓ Q.toSubgroup) inf_le_right (by rw [hc8]; decide)
        rwa [hc8] at h0
      have hQN_card_ge16 : 16 ≤ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hQN_dvd
      have hPR : P = R := by
        by_contra hnePR
        have hcPR := le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(P, R), hnePR⟩) (hinf_ge8 P R)
        have hlePR : P.toSubgroup ⊓ N ≤ P.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
        have := Subgroup.card_le_of_le hlePR
        omega
      have hQR : Q = R := by
        by_contra hneQR
        have hcQR := le_antisymm (hk_max_eq8 ▸ hk_max_ge ⟨(Q, R), hneQR⟩) (hinf_ge8 Q R)
        have hleQR : Q.toSubgroup ⊓ N ≤ Q.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
        have := Subgroup.card_le_of_le hleQR
        omega
      exact hne (hPR.trans hQR.symm)
    have hn2_eq3 : Nat.card (Sylow 2 N) = 3 := by
      have hle3 := Nat.le_of_dvd (by decide) hn2_dvd3
      set c := Nat.card (Sylow 2 N); interval_cases c <;> omega
    exact ⟨hc8, hc48, hn2_eq3⟩
  let D₀ : Subgroup S := P_a.toSubgroup ⊓ P_b.toSubgroup
  let _ : Fintype D₀ := Fintype.ofFinite _
  have h2_D₀ : 2 ∣ Fintype.card D₀ := by
    rw [← Nat.card_eq_fintype_card, (hall_pair_8_48 P_a P_b hPab).1]; decide
  obtain ⟨d₀, hd₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_D₀
  let d : S := d₀.1
  have hord_d : orderOf d = 2 :=
    (orderOf_injective D₀.subtype Subtype.val_injective d₀).trans hd₀_ord
  have hd_ne1 : d ≠ 1 := fun h => by rw [h, orderOf_one] at hord_d; omega
  have hd_sq : d ^ 2 = 1 := hord_d ▸ pow_orderOf_eq_one d
  let φ_syl : S →* Equiv.Perm (Sylow 2 S) := MulAction.toPermHom S (Sylow 2 S)
  have hfix_syl_iff : ∀ (g : S) (P : Sylow 2 S), φ_syl g P = P ↔ g ∈ P.toSubgroup := by
    intro g P
    change g • P = P ↔ g ∈ P.toSubgroup
    rw [← hnorm_eq_self P]
    exact Sylow.smul_eq_iff_mem_normalizer
  have hφ_syl_inj : Function.Injective φ_syl := by
    have hker_ne_top : φ_syl.ker ≠ ⊤ := by
      intro htop
      have hP_top : P_a.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ => by
        have hg : φ_syl g P_a = P_a := by rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)]; rfl
        exact (hfix_syl_iff g P_a).mp hg
      have hc := hP2_card P_a
      change Nat.card P_a.toSubgroup = 64 at hc
      rw [hP_top, Subgroup.card_top, hcard] at hc; omega
    have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ_syl.ker inferInstance).resolve_right hker_ne_top
    exact (MonoidHom.ker_eq_bot_iff φ_syl).mp hbot
  have hsign_d : Equiv.Perm.sign (φ_syl d) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ_syl
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have hd_ker : d ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hd_ker
  let F := Function.fixedPoints (φ_syl d)
  have hPa_F : P_a ∈ F := (hfix_syl_iff d P_a).mpr d₀.2.1
  have hPb_F : P_b ∈ F := (hfix_syl_iff d P_b).mpr d₀.2.2
  have hr_ge2 : 2 ≤ Fintype.card F := by
    have : Nontrivial F := ⟨⟨P_a, hPa_F⟩, ⟨P_b, hPb_F⟩, fun h => hPab (congrArg Subtype.val h)⟩
    exact Fintype.one_lt_card
  have hcard_Syl9 : Fintype.card (Sylow 2 S) = 9 := by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]
  have hr_lt9 : Fintype.card F < 9 := by
    by_contra hge9
    have hge9' : 9 ≤ Fintype.card F := not_lt.mp hge9
    have hle9 : Fintype.card F ≤ 9 := by
      have := Fintype.card_le_of_injective (Subtype.val : F → Sylow 2 S) Subtype.val_injective
      rwa [hcard_Syl9] at this
    have hall_fix : ∀ P : Sylow 2 S, φ_syl d P = P := by
      have hbij : Function.Bijective (Subtype.val : F → Sylow 2 S) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subtype.val_injective, (le_antisymm hle9 hge9').trans hcard_Syl9.symm⟩
      intro P; obtain ⟨z, rfl⟩ := hbij.2 P; exact z.2
    have hφd_one : φ_syl d = 1 := Equiv.ext hall_fix
    exact hd_ne1 (hφ_syl_inj (hφd_one.trans (map_one φ_syl).symm))
  have hr_odd : Fintype.card F % 2 = 1 := by
    let Td : Subgroup S := Subgroup.zpowers d
    have hTd_pg : IsPGroup 2 Td := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hord_d])
    have hmod : Nat.card (Sylow 2 S) ≡ Nat.card (MulAction.fixedPoints Td (Sylow 2 S)) [MOD 2] :=
      hTd_pg.card_modEq_card_fixedPoints (Sylow 2 S)
    have hset_eq : MulAction.fixedPoints Td (Sylow 2 S) = F := by
      ext P; constructor
      · intro hP; exact hP ⟨d, Subgroup.mem_zpowers d⟩
      · intro hP ⟨g, hg⟩
        change g • P = P
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        clear hg
        have hdP : d • P = P := hP
        induction n with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, mul_smul, hdP, ih]
        | pred k ih =>
          have hd_inv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by rwa [← sq])
          rw [zpow_sub, zpow_one, mul_smul, hd_inv, hdP, ih]
    rw [hn2_eq9, hset_eq, Nat.card_eq_fintype_card] at hmod
    have hm : 9 % 2 = Fintype.card F % 2 := hmod
    omega
  have hr_eq5 : Fintype.card F = 5 := by
    have hφd_sq : (φ_syl d) ^ 2 = 1 := by rw [← map_pow, hd_sq, map_one]
    set r := Fintype.card F
    have hsign_eq : (1 : ℤˣ) = (-1) ^ ((9 - r) / 2) := by
      have hs := Equiv.Perm.sign_of_pow_two_eq_one hφd_sq
      rwa [hcard_Syl9, hsign_d] at hs
    interval_cases r
    · exact absurd hr_odd (by decide)
    · exact absurd hsign_eq (by decide)
    · exact absurd hr_odd (by decide)
    · rfl
    · exact absurd hr_odd (by decide)
    · exact absurd hsign_eq (by decide)
    · exact absurd hr_odd (by decide)
  let FPairs := {pq : F × F // pq.1 ≠ pq.2}
  let _ : Fintype FPairs := Fintype.ofFinite _
  have hcard_FPairs : Fintype.card FPairs = 20 := by
    have hsum : Fintype.card ({pq : F × F // pq.1 = pq.2} ⊕ FPairs) = Fintype.card (F × F) :=
      Fintype.card_congr (Equiv.sumCompl (fun pq : F × F => pq.1 = pq.2))
    have hdiag : Fintype.card {pq : F × F // pq.1 = pq.2} = Fintype.card F :=
      Fintype.card_congr
        { toFun := fun pq => pq.1.1
          invFun := fun u => ⟨(u, u), rfl⟩
          left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_sum, hdiag, Fintype.card_prod, hr_eq5] at hsum
    omega
  let intSub (pq : FPairs) : Subgroup S := pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup
  let Im := Set.range intSub
  let _ : Fintype Im := Fintype.ofFinite _
  let intSubIm (pq : FPairs) : Im := ⟨intSub pq, ⟨pq, rfl⟩⟩
  have hfib_card6 : ∀ D_im : Im, Fintype.card {pq : FPairs // intSubIm pq = D_im} = 6 := by
    rintro ⟨D', pq₀, rfl⟩
    let P₁ := pq₀.1.1.1
    let Q₁ := pq₀.1.2.1
    have hP1Q1_ne : P₁ ≠ Q₁ := fun h => pq₀.2 (Subtype.ext h)
    obtain ⟨hD'_card8, hND'_card48, hn2_ND'_eq3⟩ := hall_pair_8_48 P₁ Q₁ hP1Q1_ne
    let ND' := Subgroup.normalizer ((P₁.toSubgroup ⊓ Q₁.toSubgroup : Subgroup S) : Set S)
    let _ : Finite (Sylow 2 ND') := finite_sylow ND' 2
    let _ : Fintype (Sylow 2 ND') := Fintype.ofFinite _
    let D'_val : Subgroup S := P₁.toSubgroup ⊓ Q₁.toSubgroup
    have hD'_val_card8 : Nat.card D'_val = 8 := hD'_card8
    have hd_mem_D' : d ∈ D'_val :=
      ⟨(hfix_syl_iff d P₁).mp pq₀.1.1.2, (hfix_syl_iff d Q₁).mp pq₀.1.2.2⟩
    let GoodF := {R : F // D'_val ≤ R.1.toSubgroup}
    let _ : Fintype GoodF := Fintype.ofFinite _
    have hGood_to_Syl : ∀ R : GoodF, ∃! T : Sylow 2 ND',
        ((R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = T.toSubgroup := by
      intro R
      have h16_dvd : 16 ∣ Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := hnorm_grow R.1.1 D'_val R.2 (by rw [hD'_val_card8]; decide)
        rwa [hD'_val_card8] at h0
      let RN_sub : Subgroup ND' := (R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND'
      have hRN_card_ge16 : 16 ≤ Nat.card RN_sub := by
        have heq : Nat.card RN_sub = Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) :=
          Nat.card_congr
            { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [heq]
        exact Nat.le_of_dvd Nat.card_pos h16_dvd
      have hRN_pg : IsPGroup 2 RN_sub :=
        isPGroup_subgroupOf_of_le R.1.1.isPGroup' inf_le_left inf_le_right
      obtain ⟨T, hRN_le_T⟩ := hRN_pg.exists_le_sylow
      have hT_card16 : Nat.card T = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 T
      have hRN_le_16 : Nat.card RN_sub ≤ 16 :=
        (Subgroup.card_le_of_le hRN_le_T).trans (le_of_eq hT_card16)
      have hRN_eq_T : RN_sub = T.toSubgroup :=
        subgroup_eq_of_le_of_card_eq hRN_le_T
          ((le_antisymm hRN_le_16 hRN_card_ge16).trans hT_card16.symm)
      exact ⟨T, hRN_eq_T, fun T' hT' => Sylow.ext (hRN_eq_T.symm.trans hT').symm⟩
    let toSyl (R : GoodF) : Sylow 2 ND' := (hGood_to_Syl R).choose
    have htoSyl_inj : Function.Injective toSyl := by
      intro R₁ R₂ hT
      by_contra hneR
      have hne_syl : R₁.1.1 ≠ R₂.1.1 := fun h => hneR (Subtype.ext (Subtype.ext h))
      have hc8 := (hall_pair_8_48 R₁.1.1 R₂.1.1 hne_syl).1
      have h1 := (hGood_to_Syl R₁).choose_spec.1
      have h2 := (hGood_to_Syl R₂).choose_spec.1
      rw [show (hGood_to_Syl R₁).choose = toSyl R₁ from rfl, hT] at h1
      have heq_sub : ((R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') =
          ((R₂.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') := h1.trans h2.symm
      have hle_int : (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) ≤ R₁.1.1.toSubgroup ⊓ R₂.1.1.toSubgroup := by
        intro z hz
        refine ⟨hz.1, ?_⟩
        have hz_sub : (⟨z, hz.2⟩ : ND') ∈ (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := hz
        rw [heq_sub] at hz_sub
        exact hz_sub.1
      have h16_dvd : 16 ∣ Nat.card (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := hnorm_grow R₁.1.1 D'_val R₁.2 (by rw [hD'_val_card8]; decide)
        rwa [hD'_val_card8] at h0
      have h16_le := (Nat.le_of_dvd Nat.card_pos h16_dvd).trans (Subgroup.card_le_of_le hle_int)
      omega
    have htoSyl_surj : Function.Surjective toSyl := by
      intro T
      let D'_N : Subgroup ND' := D'_val.subgroupOf ND'
      have hD'_N_norm : D'_N.Normal := Subgroup.normal_in_normalizer
      have hD'_pg : IsPGroup 2 D'_N :=
        isPGroup_subgroupOf_of_le P₁.isPGroup' inf_le_left D'_val.le_normalizer
      obtain ⟨T_ext, hD'_le_Text⟩ := hD'_pg.exists_le_sylow
      have hD'_le_T : D'_N ≤ T.toSubgroup := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq ND' T_ext T
        intro z hz
        have hgz : g⁻¹ * z * g ∈ D'_N := hD'_N_norm.conj_mem' z hz g
        have h1 : g⁻¹ * z * g ∈ T_ext.toSubgroup := hD'_le_Text hgz
        exact ⟨g⁻¹ * z * g, h1, by simp [MulAut.conj_apply]; group⟩
      obtain ⟨R_syl, hT_le_Rsyl⟩ := (T.isPGroup'.map ND'.subtype).exists_le_sylow
      have hD'_le_Rsyl : D'_val ≤ R_syl.toSubgroup := by
        intro z hz
        exact hT_le_Rsyl ⟨⟨z, D'_val.le_normalizer hz⟩, hD'_le_T hz, rfl⟩
      have hRsyl_F : R_syl ∈ F := (hfix_syl_iff d R_syl).mpr (hD'_le_Rsyl hd_mem_D')
      let R_good : GoodF := ⟨⟨R_syl, hRsyl_F⟩, hD'_le_Rsyl⟩
      refine ⟨R_good, ?_⟩
      have hT_le_RN : T.toSubgroup ≤ (R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := by
        intro z hz
        exact ⟨hT_le_Rsyl ⟨z, hz, rfl⟩, z.2⟩
      have hT_card16 : Nat.card T = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 T
      have hchoose_card16 : Nat.card (toSyl R_good) = 16 :=
        sylow_card_of_eq_pow_mul 2 4 3 (by decide) (by decide) (by decide) hND'_card48 (toSyl R_good)
      have hRN_eq := (hGood_to_Syl R_good).choose_spec.1
      change ((R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = (toSyl R_good).toSubgroup at hRN_eq
      rw [hRN_eq] at hT_le_RN
      exact (Sylow.ext (subgroup_eq_of_le_of_card_eq hT_le_RN (hT_card16.trans hchoose_card16.symm))).symm
    have hcard_GoodF : Fintype.card GoodF = 3 := by
      rw [Fintype.card_of_bijective ⟨htoSyl_inj, htoSyl_surj⟩, ← Nat.card_eq_fintype_card, hn2_ND'_eq3]
    let eFib : {pq : FPairs // intSubIm pq = ⟨D'_val, pq₀, rfl⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2} :=
      { toFun := fun ⟨pq, hpq⟩ =>
          have heqD : pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup = D'_val := congrArg Subtype.val hpq
          ⟨(⟨pq.1.1, heqD ▸ inf_le_left⟩, ⟨pq.1.2, heqD ▸ inf_le_right⟩),
            fun h => pq.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ =>
          have hab_F : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hab_syl : a.1.1 ≠ b.1.1 := fun h => hab_F (Subtype.ext h)
          ⟨⟨(a.1, b.1), hab_F⟩, Subtype.ext (by
            change a.1.1.toSubgroup ⊓ b.1.1.toSubgroup = D'_val
            exact (subgroup_eq_of_le_of_card_eq (le_inf a.2 b.2)
              (hD'_card8.trans (hall_pair_8_48 a.1.1 b.1.1 hab_syl).1.symm)).symm)⟩
        left_inv := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, _⟩ => rfl }
    have hGoodPairs : Fintype.card {ab : GoodF × GoodF // ab.1 ≠ ab.2} = 6 := by
      have hsum : Fintype.card ({ab : GoodF × GoodF // ab.1 = ab.2} ⊕ {ab : GoodF × GoodF // ab.1 ≠ ab.2}) =
          Fintype.card (GoodF × GoodF) :=
        Fintype.card_congr (Equiv.sumCompl (fun ab : GoodF × GoodF => ab.1 = ab.2))
      have hdiag : Fintype.card {ab : GoodF × GoodF // ab.1 = ab.2} = Fintype.card GoodF :=
        Fintype.card_congr
          { toFun := fun ab => ab.1.1
            invFun := fun u => ⟨(u, u), rfl⟩
            left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
            right_inv := fun _ => rfl }
      rw [Fintype.card_sum, hdiag, Fintype.card_prod, hcard_GoodF] at hsum
      omega
    exact (Fintype.card_congr eFib).trans hGoodPairs
  have hdiv6 : 6 ∣ 20 := by
    have hsig : Fintype.card (Σ D_im : Im, {pq : FPairs // intSubIm pq = D_im}) = Fintype.card FPairs :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv intSubIm)
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun D_im _ => hfib_card6 D_im,
      Finset.sum_const, smul_eq_mul, hcard_FPairs] at hsig
    exact ⟨(Finset.univ : Finset Im).card, by rw [mul_comm]; exact hsig.symm⟩
  exact absurd hdiv6 (by decide)



lemma sylow_prime_zpowers {S : Type*} [Group S] [Finite S]
    {p : ℕ} (hp : p.Prime) (P : Sylow p S) (hcard : Nat.card P = p)
    {a : S} (ha : a ∈ P.toSubgroup) (ha_ne : a ≠ 1) :
    Subgroup.zpowers a = P.toSubgroup := by
  have hdiv : orderOf a ∣ p := by
    have h : orderOf (⟨a, ha⟩ : P) ∣ Nat.card P.toSubgroup :=
      orderOf_dvd_natCard (⟨a, ha⟩ : P)
    rw [show Nat.card P.toSubgroup = p from hcard] at h
    have heq : orderOf a = orderOf (⟨a, ha⟩ : P) :=
      orderOf_injective P.toSubgroup.subtype Subtype.val_injective (⟨a, ha⟩ : P)
    exact heq.symm ▸ h
  have hord : orderOf a = p :=
    (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left (fun h => ha_ne (orderOf_eq_one_iff.mp h))
  exact subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr ha)
    (by rw [Nat.card_zpowers, hord, show Nat.card P.toSubgroup = p from hcard])

/-- A Sylow subgroup of prime order acts regularly on the other Sylow subgroups
when their total number is `p + 1`. An involution in its normalizer fixes exactly
two Sylow subgroups and centralizes no nonidentity element of the given Sylow. -/
lemma fixed_sylows_of_involution {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hpodd : p % 2 = 1)
    (P : Sylow p S) (hP : Nat.card P = p) (hn : Nat.card (Sylow p S) = p + 1)
    (hev : 2 ∣ Nat.card (Subgroup.normalizer (P : Set S))) :
    ∃ t : S, orderOf t = 2 ∧ t ∈ Subgroup.normalizer (P : Set S) ∧
      Nat.card (Function.fixedPoints ((MulAction.toPermHom S (Sylow p S)) t)) = 2 ∧
      ∀ a ∈ P.toSubgroup, Commute t a → a = 1 := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite _
  let φ := MulAction.toPermHom S (Sylow p S)
  let N := Subgroup.normalizer (P : Set S)
  let _ : Fintype N := Fintype.ofFinite _
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : 2 ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨t₀, ht₀⟩ := exists_prime_orderOf_dvd_card 2 h2
  let t : S := t₀.1
  have ht : orderOf t = 2 := (orderOf_injective N.subtype Subtype.val_injective t₀).trans ht₀
  have ht_ne : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
  have htP : t • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr t₀.2
  let F := Function.fixedPoints (φ t)
  let _ : Fintype F := Fintype.ofFinite _
  have hPF : P ∈ F := htP
  have hF_even : Fintype.card F % 2 = 0 := by
    let T := Subgroup.zpowers t
    have hT : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, ht])
    have hsets : MulAction.fixedPoints T (Sylow p S) = F := by
      ext R
      constructor
      · intro hR
        exact hR ⟨t, Subgroup.mem_zpowers t⟩
      · intro hR u
        exact (Subgroup.zpowers_le.mpr (show t ∈ MulAction.stabilizer S R from hR)) u.2
    have hm := hT.card_modEq_card_fixedPoints (Sylow p S)
    rw [hsets, hn, Nat.card_eq_fintype_card] at hm
    change (p + 1) % 2 = Fintype.card F % 2 at hm
    omega
  have hF_two : 1 < Fintype.card F := by
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty F from ⟨⟨P, hPF⟩⟩)
    omega
  have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp hF_two
  obtain ⟨Q₀, hQP₀⟩ := exists_ne (⟨P, hPF⟩ : F)
  let Q : Sylow p S := Q₀.1
  have hQP : Q ≠ P := fun h => hQP₀ (Subtype.ext h)
  have htQ : t • Q = Q := Q₀.2
  have hfree : ∀ a ∈ P.toSubgroup, a • Q = Q → a = 1 := by
    intro a ha hfix
    by_contra hne
    have hmem : a ∈ P.toSubgroup ⊓ Subgroup.normalizer (Q : Set S) :=
      ⟨ha, Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q] at hmem
    have hle : P.toSubgroup ≤ Q.toSubgroup := by
      rw [← sylow_prime_zpowers hp P hP ha hne]
      exact Subgroup.zpowers_le.mpr hmem.2
    exact hQP (Sylow.ext (subgroup_eq_of_le_of_card_eq hle (hP.trans
      ((Nat.card_congr (P.equiv Q).toEquiv).symm.trans hP).symm))).symm
  have hPfix : ∀ a ∈ P.toSubgroup, a • P = P := fun a ha =>
    Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer ha)
  let X := {R : Sylow p S // R ≠ P}
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  let _ : Fintype X := Fintype.ofFinite _
  let orb (a : P.toSubgroup) : X := ⟨(a : S) • Q, fun h => hQP (by
    have h' := congrArg (fun R : Sylow p S => (a : S)⁻¹ • R) h
    rwa [inv_smul_smul, hPfix _ (P.toSubgroup.inv_mem a.2)] at h')⟩
  have horb_inj : Function.Injective orb := by
    intro a b h
    have h' : (a : S) • Q = (b : S) • Q := congrArg Subtype.val h
    have h'' := congrArg (fun R : Sylow p S => (a : S)⁻¹ • R) h'
    rw [inv_smul_smul, ← mul_smul] at h''
    exact Subtype.ext (inv_mul_eq_one.mp (hfree _
      (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem a.2) b.2) h''.symm))
  have hX : Fintype.card X = p := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun R : Sylow p S => R = P))
    change Fintype.card ({R : Sylow p S // R = P} ⊕ X) = Fintype.card (Sylow p S) at h
    rw [Fintype.card_sum, Fintype.card_unique, ← Nat.card_eq_fintype_card (α := Sylow p S), hn] at h
    omega
  have horb_surj : Function.Surjective orb :=
    ((Fintype.bijective_iff_injective_and_card orb).mpr
      ⟨horb_inj, by rw [hX, ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = p from hP]⟩).2
  have hfaithful : Function.Injective φ := by
    have hker : φ.ker ≠ ⊤ := by
      intro h
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S P Q
      have hg' : φ g = 1 := MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g)
      exact hQP (hg.symm.trans (by change φ g P = P; rw [hg']; rfl))
    exact (MonoidHom.ker_eq_bot_iff φ).mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker)
  have hcentralizes : ∀ a ∈ P.toSubgroup, Commute t a → a = 1 := by
    intro a ha hcomm
    by_contra hne
    have hz := sylow_prime_zpowers hp P hP ha hne
    have hφ : φ t = 1 := by
      apply Equiv.ext
      intro R
      change t • R = R
      by_cases hR : R = P
      · rwa [hR]
      obtain ⟨u, hu⟩ := horb_surj ⟨R, hR⟩
      have hu' : (u : S) • Q = R := congrArg Subtype.val hu
      have hu_z : (u : S) ∈ Subgroup.zpowers a := by rw [hz]; exact u.2
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu_z
      rw [← hu', ← hk, ← mul_smul, (hcomm.zpow_right k).eq, mul_smul, htQ]
    exact ht_ne (hfaithful (hφ.trans (map_one φ).symm))
  have hfixed : ∀ R : Sylow p S, R ∈ F ↔ R = P ∨ R = Q := by
    intro R
    constructor
    · intro hR
      by_cases hRP : R = P
      · exact Or.inl hRP
      right
      obtain ⟨a, ha⟩ := horb_surj ⟨R, hRP⟩
      have ha' : (a : S) • Q = R := congrArg Subtype.val ha
      have hconj : t * (a : S) * t⁻¹ ∈ P.toSubgroup :=
        (Subgroup.mem_normalizer_iff.mp t₀.2 (a : S)).mp a.2
      have hact : (t * (a : S) * t⁻¹) • Q = (a : S) • Q := by
        have hti : t⁻¹ • Q = Q := by rw [inv_smul_eq_iff, htQ]
        rw [mul_smul, hti, mul_smul, ha']
        exact hR
      have hca : t * (a : S) * t⁻¹ = (a : S) :=
        congrArg Subtype.val (horb_inj (Subtype.ext hact : orb ⟨_, hconj⟩ = orb a))
      have hcomm : Commute t (a : S) := by
        change t * (a : S) = (a : S) * t
        calc t * (a : S) = (t * (a : S) * t⁻¹) * t := by group
          _ = (a : S) * t := by rw [hca]
      have ha1 := hcentralizes (a : S) a.2 hcomm
      rw [← ha', ha1, one_smul]
    · rintro (rfl | rfl)
      · exact hPF
      · exact htQ
  refine ⟨t, ht, t₀.2, ?_, hcentralizes⟩
  change Nat.card F = 2
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ hF_two
  let f (R : F) : Fin 2 := if R.1 = P then 0 else 1
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rcases (hfixed a.1).mp a.2 with ha | ha <;>
      rcases (hfixed b.1).mp b.2 with hb | hb
    · exact ha.trans hb.symm
    · simp [f, ha, hb, hQP] at hab
    · simp [f, ha, hb, hQP] at hab
    · exact ha.trans hb.symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Filter the possible Sylow numbers by divisibility, congruence and the degree
of the faithful action on the cosets of the normalizer. -/
lemma sylow_normalizer_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m r : ℕ) (hp : p.Prime) [Fact p.Prime]
    (hk : k ≠ 0) (hm : 0 < m) (hpm : ¬ p ∣ m) (hcard : Nat.card S = p ^ k * m)
    (P : Sylow p S)
    (honly : ∀ d : Fin (m + 1), 2 ≤ d.val → d.val ∣ m → d.val % p = 1 →
      2 * (p ^ k * m) ∣ d.val.factorial → d.val = r) :
    Nat.card P = p ^ k ∧ (Subgroup.normalizer (P : Set S)).index = r := by
  let _ : Finite (Sylow p S) := finite_sylow S p
  have hc := sylow_card_of_eq_pow_mul p k m hp hm.ne' hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have h := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at h
    rw [hc, hcard, mul_comm (p ^ k) m] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) h
  let N := Subgroup.normalizer (P : Set S)
  let d := Nat.card (Sylow p S)
  have hN : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hd := hidx ▸ Sylow.card_dvd_index P
  have hd2 : 2 ≤ d := two_le_card_sylow hnc hp
    (hcard.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hk) m)
  have hmod : d % p = 1 := Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hN_ne : N ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hN
    omega
  have hfact : 2 * (p ^ k * m) ∣ d.factorial := by
    simpa only [hcard, hN] using two_mul_card_dvd_index_factorial hnc N hN_ne
  refine ⟨hc, hN.trans ?_⟩
  exact honly ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd2 hd hmod hfact

lemma impossible_sylow_involution_sign {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hp4 : p % 4 = 3) (P : Sylow p S) (hc : Nat.card P = p)
    (hn : Nat.card (Sylow p S) = p + 1)
    (hev : 2 ∣ Nat.card (Subgroup.normalizer (P : Set S))) : False := by
  classical
  let _ : Finite (Sylow p S) := finite_sylow S p
  let _ : Fintype (Sylow p S) := Fintype.ofFinite _
  obtain ⟨t, ht, _, hfix, _⟩ := fixed_sylows_of_involution hp (by omega) P hc hn hev
  let φ := MulAction.toPermHom S (Sylow p S)
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hker : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hb | htop
    · exfalso
      apply hnc
      have hinj := (MonoidHom.ker_eq_bot_iff ψ).mp hb
      exact ⟨⟨fun a b => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have hs : Equiv.Perm.sign (φ t) = 1 :=
    show ψ t = 1 from MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top t)
  have hsq : (φ t) ^ 2 = 1 := by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hsign := Equiv.Perm.sign_of_pow_two_eq_one hsq
  change Nat.card (Function.fixedPoints (φ t)) = 2 at hfix
  have hfix' : Fintype.card (Function.fixedPoints (φ t)) = 2 :=
    Nat.card_eq_fintype_card.symm.trans hfix
  rw [hs, ← Nat.card_eq_fintype_card (α := Sylow p S), hn, hfix'] at hsign
  have hodd : Odd ((p + 1 - 2) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [hodd.neg_one_pow] at hsign
  exact absurd hsign (by decide)

lemma not_simple_card_528 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 528) : False := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 11 1 48 12 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  have hn := (Sylow.card_eq_index_normalizer P).trans hidx
  have hN := (Subgroup.normalizer (P : Set S)).index_mul_card
  rw [hidx, hcard] at hN
  exact impossible_sylow_involution_sign hnc (by decide) (by decide) P hc hn (by omega)

lemma not_simple_card_540 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 540) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 5 1 108 36 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  let N := Subgroup.normalizer (P : Set S)
  have hN : Nat.card N = 15 := by
    have h := N.index_mul_card
    rw [show N.index = 36 from hidx, hcard] at h
    omega
  let _ : IsCyclic P.toSubgroup := isCyclic_of_prime_card (show Nat.card P.toSubgroup = 5 from hc)
  let C := Subgroup.centralizer (P : Set S)
  have h4 : C.relIndex N ∣ 4 := by
    have h := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective P.toSubgroup.normalizerMonoidHom)
    rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
      IsCyclic.card_mulAut, show Nat.card P.toSubgroup = 5 from hc] at h
    exact h
  have h15 : C.relIndex N ∣ 15 := hN ▸ Subgroup.relIndex_dvd_card C N
  have hC : N ≤ C := Subgroup.relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes (by decide) h15 h4)
  exact false_of_normalizer_le_centralizer hnc (by decide) P (by rw [hc]; decide) hC

lemma not_simple_card_560 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 560) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 S := Classical.arbitrary _
  obtain ⟨hc, hidx⟩ := sylow_normalizer_index hnc 7 1 80 8 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  have hn := (Sylow.card_eq_index_normalizer P).trans hidx
  have hN := (Subgroup.normalizer (P : Set S)).index_mul_card
  rw [hidx, hcard] at hN
  exact impossible_sylow_involution_sign hnc (by decide) (by decide) P hc hn (by omega)

lemma not_simple_card_600 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 600) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 S := Classical.arbitrary _
  obtain ⟨_, hidx⟩ := sylow_normalizer_index hnc 5 2 24 0 (by decide)
    (by decide) (by decide) (by decide) hcard P (by decide)
  have hN := (Subgroup.normalizer (P : Set S)).index_mul_card
  rw [hidx, hcard, zero_mul] at hN
  exact (by decide : ¬ 0 = 600) hN

theorem exclude_through_600
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd : 4 ∣ Nat.card S)
    (hlo : 504 < Nat.card S) (hhi : Nat.card S ≤ 600) : False := by
  obtain ⟨q, hq⟩ := hdvd
  have hqlo : 126 < q := by omega
  have hqhi : q ≤ 150 := by omega
  interval_cases q
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 127 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_prime_pow hnc 2 9 (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 43 1 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_prime_mul_self_norm hnc 13 40 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 131 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_528 hnc (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 7 1 76 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 67 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_540 hnc (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 17 1 32 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 137 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_prime_mul_self_norm hnc 23 24 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 139 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_560 hnc (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 47 1 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 71 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_unique_sylow hnc 11 1 52 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_576 hnc (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 29 1 20 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 73 1 8 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 7 2 12 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 37 1 16 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_card_eq_pow_mul_of_not_dvd_half_fact hnc 149 1 4 (by norm_num) (by decide) (by decide) (by decide) (by omega)
  · exact not_simple_card_600 hnc (by omega)

end OMA.EvenSimple504To660
end

namespace MidOrder

/-- Among groups in the indicated interval the only possible simple
nonabelian orders are 360 and 504, and both determine the group. -/
theorem unique (s : ℕ) (hl : 300 < s) (hu : s ≤ 600)
    (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup G] [IsSimpleGroup H] (hg : ¬ IsMulCommutative G)
    (hh : ¬ IsMulCommutative H) (hG : Nat.card G = s) (hH : Nat.card H = s) :
    Nonempty (G ≃* H) := by
  have hd : 4 ∣ Nat.card G := by
    rcases Nat.even_or_odd (Nat.card G) with he | ho
    · have hna : ¬ ∀ a b : G, a * b = b * a := fun h => hg ⟨⟨h⟩⟩
      rw [Nat.even_iff] at he
      by_contra h4
      exact not_card_mod_four_eq_two G hna (by omega)
    · exact (OMA.OddSimpleLt1000.r13 G hg ho
        (OMA.BurnsideMinFacCube.minFac_cubed_dvd_of_odd_simple G hg ho) (by omega)).elim
  rcases lt_trichotomy s 360 with h | rfl | h
  · exact (OMA.EvenSimple172To356.zk G hg hd (by omega) (by omega)).elim
  · exact OMA.Order360Cole.simple_order_360_unique G H hg hh hG hH
  rcases lt_trichotomy s 504 with h' | rfl | h'
  · exact (OMA.EvenSimple364To500.no_simple_between_360_and_504 G hg hd
      (by omega) (by omega)).elim
  · obtain ⟨e⟩ := SimpleGroup504.iso_G504 hG hg
    obtain ⟨f⟩ := SimpleGroup504.iso_G504 hH hh
    exact ⟨e.trans f.symm⟩
  · exact (OMA.EvenSimple504To660.exclude_through_600 G hg hd (by omega) (by omega)).elim

end MidOrder

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro s hl hu
  exact (MidOrder.count s (MidOrder.unique s hl hu)).trans (by decide)
