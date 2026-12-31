import OMAReductions.R_mo_198941_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_mo_198941_R1_H1_R1
open MonoidAlgebra
open scoped Classical

/-- Detect trivial action of a single element by one-sided inverses. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (x : G) (K : Type) [Field K],
    (∀ a : MonoidAlgebra K G, ∃ b : MonoidAlgebra K G, b * (1 - a * (of K G x - 1)) = 1) →
    ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra K G) M],
      IsSimpleModule (MonoidAlgebra K G) M → ∀ m : M, of K G x • m = m

/-- Relative generation obstruction and local tests for just one involution.
The coefficient support and the involution must lie in a proper subgroup. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G), IsPGroup 2 G ∧ IsSimpleGroup G ∧ Infinite G ∧
    (∀ H : Subgroup G, H ≠ ⊤ → ∀ y : G, Subgroup.closure ((H : Set G) ∪ {y}) ≠ ⊤) ∧
    ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1 ∧
    ∀ H : Subgroup G, H ≠ ⊤ → x ∈ H →
    ∀ (K : Type) [Field K] [CharP K 2] (a : MonoidAlgebra K G),
      (∀ g ∈ a.coeff.support, g ∈ H) →
      ∃ b : MonoidAlgebra K G, b * (1 - a * (of K G x - 1)) = 1

theorem inverse_test : H1 := by
  intro G _ x K _ hinv M _ _ hs m
  by_contra h
  have hne : (of K G x - 1) • m ≠ 0 := by rw [sub_smul, one_smul]; exact sub_ne_zero.mpr h
  obtain ⟨a, ha⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp hs).2 _ hne m
  change a • ((of K G x - 1) • m) = m at ha
  obtain ⟨b, hb⟩ := hinv a
  have hz : m = 0 := by
    calc
      m = (b * (1 - a * (of K G x - 1))) • m := by rw [hb, one_smul]
      _ = 0 := by rw [mul_smul, sub_smul, one_smul, mul_smul, ha, sub_self, smul_zero]
  exact hne (by rw [hz, smul_zero])

lemma inverse_necessary {G : Type} [Group G] {K : Type} [Field K] (x : G)
    (h : ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra K G) M],
      IsSimpleModule (MonoidAlgebra K G) M → ∀ m : M, of K G x • m = m)
    (a : MonoidAlgebra K G) :
    ∃ b : MonoidAlgebra K G, b * (1 - a * (of K G x - 1)) = 1 := by
  let R := MonoidAlgebra K G
  let u := 1 - a * (of K G x - 1)
  let I : Submodule R R := Submodule.span R {u}
  suffices I = ⊤ by
    have h1 : (1 : R) ∈ I := this.symm ▸ Submodule.mem_top
    exact Submodule.mem_span_singleton.mp h1
  by_contra hn
  obtain ⟨J, hj, hij⟩ := (eq_top_or_exists_le_coatom I).resolve_left hn
  have hx := h (R ⧸ J) (isSimpleModule_iff_isCoatom.mpr hj) (J.mkQ 1)
  have he : J.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero J).mpr
    (hij (Submodule.mem_span_singleton_self _))
  have hu : u = (1 : R) - a • ((of K G x) • (1 : R) - 1) := by simp [u, R]
  rw [hu, map_sub, map_smul, map_sub, map_smul, hx, sub_self, smul_zero, sub_zero] at he
  have h1 := (Submodule.Quotient.mk_eq_zero J).mp he
  apply hj.ne_top
  exact top_unique fun r _ => by simpa using J.smul_mem r h1

/-- Realize H as the stabilizer of the image of 1 in a cyclic module.
We sum coefficients on left cosets. No normality of H is required. -/
lemma coset_module (K G : Type) [Field K] [Group G] (H : Subgroup G) :
    ∃ J : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G),
      ∀ g : G, of K G g - 1 ∈ J ↔ g ∈ H := by
  let π : G → G ⧸ H := fun g => g
  let J : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G) :=
    { carrier := {a | ∀ b : MonoidAlgebra K G, mapDomain π (b*a) = 0}
      zero_mem' := by intro b; rw [mul_zero, mapDomain_zero]
      add_mem' := by
        intro a c ha hc b
        rw [mul_add, mapDomain_add, ha b, hc b, add_zero]
      smul_mem' := by
        intro a c hc b
        change mapDomain π (b * (a*c)) = 0
        rw [← mul_assoc]
        exact hc (b*a) }
  have sub (a b : MonoidAlgebra K G) :
      mapDomain π (a-b) = 0 ↔ mapDomain π a = mapDomain π b := by
    rw [← add_left_inj (mapDomain π b), ← mapDomain_add, sub_add_cancel, zero_add]
  refine ⟨J, fun g => ?_⟩
  constructor
  · intro h
    have e : mapDomain π ((1 : MonoidAlgebra K G) * (of K G g - 1)) = 0 := h 1
    rw [one_mul, sub, ← (of K G).map_one, of_apply, of_apply, mapDomain_single,
      mapDomain_single] at e
    have he : π 1 = π g := by
      by_contra hn
      have hc := congrArg (fun a : MonoidAlgebra K (G ⧸ H) => a.coeff (π 1)) e
      simp [Ne.symm hn] at hc
    simpa using QuotientGroup.eq.mp he
  · intro hg b
    rw [mul_sub, mul_one, sub]
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul]
    | add a b ha hb => rw [add_mul, mapDomain_add, mapDomain_add, ha, hb]
    | single m r =>
      rw [of_apply, single_mul_single, mul_one, mapDomain_single, mapDomain_single]
      exact congrArg (fun t => single t r) (QuotientGroup.mk_mul_of_mem m hg)

/-- A one-generator extension of any subgroup admits a relative additive
character. For K = ZMod 2 this maps the extension onto a group of order two,
kills H and sends the new generator to 1. Only the restriction of χ to the
generated subgroup is required to be additive. -/
theorem character {K G : Type} [Field K] [Group G]
    (triv : ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra K G) M],
      IsSimpleModule (MonoidAlgebra K G) M → ∀ (g : G) (m : M), of K G g • m = m)
    (H : Subgroup G) (x : G) (hn : x ∉ H) :
    ∃ χ : G → K, χ x = 1 ∧ (∀ y ∈ H, χ y = 0) ∧
      ∀ a ∈ Subgroup.closure ((H : Set G) ∪ {x}), ∀ b ∈ Subgroup.closure ((H : Set G) ∪ {x}),
        χ (a*b) = χ a + χ b := by
  obtain ⟨J, hj⟩ := coset_module K G H
  let R := MonoidAlgebra K G
  let v : R ⧸ J := J.mkQ 1
  have fix (g : G) : of K G g • v - v = 0 ↔ g ∈ H := by
    rw [← hj, ← Submodule.Quotient.mk_eq_zero J]
    change of K G g • J.mkQ 1 - J.mkQ 1 = 0 ↔ J.mkQ (of K G g - 1) = 0
    rw [map_sub, ← map_smul]
    simp
  let P := Submodule.span R {of K G x • v - v}
  let S := Subgroup.closure ((H : Set G) ∪ {x})
  have hx : x ∈ S := Subgroup.subset_closure (Or.inr rfl)
  have hall (g : G) (hg : g ∈ S) : of K G g • v - v ∈ P := by
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy|hy
      · rw [(fix y).mpr hy]
        exact P.zero_mem
      · rw [Set.mem_singleton_iff.mp hy]
        exact Submodule.mem_span_singleton_self _
    | one => rw [map_one, one_smul, sub_self]; exact P.zero_mem
    | mul a b _ _ ha hb =>
      rw [map_mul, mul_smul, ← sub_add_sub_cancel _ (of K G a • v) v, ← smul_sub]
      exact P.add_mem (P.smul_mem _ hb) ha
    | inv a _ ha =>
      have h := P.smul_mem (of K G a⁻¹) ha
      rw [smul_sub, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h
      exact sub_mem_comm_iff.mp h
  let d : G → P := fun g => if hg : g ∈ S then ⟨_, hall g hg⟩ else 0
  have hd (g : G) (hg : g ∈ S) : (d g).val = of K G g • v - v := by simp [d, hg]
  have hne : (d x).val ≠ 0 := fun e => hn ((fix x).mp ((hd x hx).symm.trans e))
  let _ : Nontrivial P := ⟨d x, 0, fun e => hne (congrArg Subtype.val e)⟩
  let _ : Module.Finite R P := Module.Finite.span_singleton R _
  obtain ⟨J', hj'⟩ := IsCoatomic.exists_coatom (α := Submodule R P)
  have ht := triv (P ⧸ J') (isSimpleModule_iff_isCoatom.mpr hj')
  have hq : J'.mkQ (d x) ≠ 0 := by
    intro he
    have hxJ := (Submodule.Quotient.mk_eq_zero J').mp he
    apply hj'.ne_top
    refine top_unique fun u _ => ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
    have hu : a • d x = u := by
      apply Subtype.ext
      change a • (d x).val = u.val
      rw [hd x hx]
      exact ha
    exact hu ▸ J'.smul_mem a hxJ
  let _ : Module K (P ⧸ J') := Module.compHom _ (algebraMap K R)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hq
  refine ⟨fun g => f (J'.mkQ (d g)), hf, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ S := Subgroup.subset_closure (Or.inl hy)
    have hz : d y = 0 := Subtype.ext ((hd y hy').trans ((fix y).mpr hy))
    change f (J'.mkQ (d y)) = 0
    rw [hz, map_zero, map_zero]
  · intro a ha b hb
    have cocycle : d (a*b) = of K G a • d b + d a := by
      apply Subtype.ext
      change (d (a*b)).val = of K G a • (d b).val + (d a).val
      rw [hd _ (S.mul_mem ha hb), hd _ ha, hd _ hb, map_mul, mul_smul, smul_sub]
      abel
    change f (J'.mkQ (d (a*b))) = f (J'.mkQ (d a)) + f (J'.mkQ (d b))
    rw [cocycle, map_add, map_smul, ht, map_add, add_comm]

/-- Relative form of the finite generation obstruction (compare Passman,
*Semiprimitivity of group algebras*, Theorem 6.3(ii)). The subgroup H can
be infinite and need not be normal or finitely generated. -/
theorem relative {K G : Type} [Field K] [Group G] [IsSimpleGroup G] [Infinite G]
    (triv : ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra K G) M],
      IsSimpleModule (MonoidAlgebra K G) M → ∀ (g : G) (m : M), of K G g • m = m)
    (H : Subgroup G) (hH : H ≠ ⊤) (x : G) :
    Subgroup.closure ((H : Set G) ∪ {x}) ≠ ⊤ := by
  intro he
  have hx : x ∉ H := by
    intro hx'
    apply hH
    apply top_unique
    rw [← he]
    exact (Subgroup.closure_le H).mpr (Set.union_subset (Set.Subset.refl _) (Set.singleton_subset_iff.mpr hx'))
  obtain ⟨f, hf, _, hm⟩ := character triv H x hx
  rw [he] at hm
  let χ : G →* Multiplicative K :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) (fun g t =>
      congrArg Multiplicative.ofAdd (hm g (by trivial) t (by trivial)))
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker (by infer_instance) with he|he
  · have comm (g t : G) : g*t = t*g := by
      apply (MonoidHom.ker_eq_bot_iff χ).mp he
      rw [map_mul, map_mul, mul_comm]
    let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
    exact (IsSimpleGroup.prime_card (α := G)).ne_zero (Nat.card_eq_zero_of_infinite)
  · have hx : χ x = 1 := MonoidHom.mem_ker.mp (by rw [he]; trivial)
    have hx0 : f x = 0 := congrArg Multiplicative.toAdd hx
    exact one_ne_zero (hf.symm.trans hx0)

lemma finite_extension {G : Type} [Group G]
    (h : ∀ H : Subgroup G, H ≠ ⊤ → ∀ y : G, Subgroup.closure ((H : Set G) ∪ {y}) ≠ ⊤)
    (H : Subgroup G) (hn : H ≠ ⊤) (s : Finset G) :
    ∃ J : Subgroup G, J ≠ ⊤ ∧ H ≤ J ∧ ∀ g ∈ s, g ∈ J := by
  induction s using Finset.induction_on with
  | empty => exact ⟨H, hn, le_rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨J, hj, hle, hs⟩ := ih
    have hl : J ≤ Subgroup.closure ((J : Set G) ∪ {x}) :=
      fun _ hg => Subgroup.subset_closure (Or.inl hg)
    refine ⟨_, h J hj x, hle.trans hl, ?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact Subgroup.subset_closure (Or.inr rfl)
    · exact hl (hs g hg)

lemma involution {G : Type} [Group G] [Nontrivial G] (h : IsPGroup 2 G) :
    ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨k, hk⟩ := h g
  induction k with
  | zero => simp [hg] at hk
  | succ k ih =>
    rw [pow_succ, pow_mul] at hk
    by_cases he : g ^ 2 ^ k = 1
    · exact ih he
    · exact ⟨_, he, hk⟩

theorem main : H1 → H2 → OMA.R_mo_198941_R1.H1 := by
  intro bridge witness
  obtain ⟨G, gr, hg, hs, hi, hn, x, hx, _, test⟩ := witness
  refine ⟨2, rfl, Nat.prime_two, G, gr, hg, hs, hi, ?_⟩
  intro K _ _ M _ _ hm g m
  have inv (a : MonoidAlgebra K G) :
      ∃ b : MonoidAlgebra K G, b * (1 - a * (of K G x - 1)) = 1 := by
    obtain ⟨H, hH, _, hmem⟩ :=
      finite_extension hn ⊥ bot_ne_top (insert x a.coeff.support)
    exact test H hH (hmem _ (Finset.mem_insert_self ..)) K a
      (fun y hy => hmem y (Finset.mem_insert_of_mem hy))
  let ρ : G →* AddMonoid.End M :=
    (DistribMulAction.toAddMonoidEnd (MonoidAlgebra K G) M).comp (of K G)
  have hker : x ∈ ρ.ker := by
    apply MonoidHom.mem_ker.mpr
    exact DFunLike.ext _ _ (bridge G x K inv M hm)
  have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker (by infer_instance)).resolve_left
    (fun he => hx (Subgroup.mem_bot.mp (he ▸ hker)))
  have hg' : ρ g = 1 := MonoidHom.mem_ker.mp (by rw [htop]; trivial)
  exact DFunLike.congr_fun hg' m

theorem exact_criterion : OMA.R_mo_198941_R1.H1 ↔ H2 := by
  refine ⟨?_, main inverse_test⟩
  rintro ⟨p, he, hp, G, gr, hg, hs, hi, triv⟩
  have h2 := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
  subst p
  obtain ⟨x, hx, hx2⟩ := involution hg
  refine ⟨G, gr, hg, hs, hi, relative (K := ZMod 2) (triv (ZMod 2)), x, hx, hx2, ?_⟩
  intro H _ _ K _ _ a _
  exact inverse_necessary x (fun M _ _ h => triv K M h x) a

end OMA.R_mo_198941_R1_H1_R1
