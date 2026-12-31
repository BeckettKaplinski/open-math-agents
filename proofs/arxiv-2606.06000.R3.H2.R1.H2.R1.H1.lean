import OMAReductions.R_arxiv_2606_06000_R3_H2_R1_H2_R1
import Mathlib

/-!
# Nilpotent groups and small solvable groups are precompact or ambitable

Let G be a Hausdorff topological group of one of three kinds: G is nilpotent; or G is solvable and has fewer
than aleph_(omega^2) elements; or G has a normal subgroup N that has small invariant neighbourhoods (invariant
under N itself) and a precompact quotient G/N. Then G is precompact or ambitable. This is a case of a question
of J. Pachl (Ambitable topological groups, Topology Appl. 156 (2009), 2200-2208, Question 1); see also his note
Another ambitable group, arXiv 2606.06000 (2026).

What was known. For an identity neighbourhood U let c(U) be the least number of right translates of U that
cover G, and let K be the supremum of all c(U). The case where K is attained follows the method of Pachl's 2009
theorem. The cases of groups with small invariant neighbourhoods and of groups with a base of open subgroups are
earlier steps on this site.

Not covered by the statement: solvable groups with aleph_(omega^2) or more elements that are not nilpotent and
have no subgroup N as above.

The proof when G is not precompact and K is not attained. At each fixed stage a finite labelled pattern has a type:
its length, rounded centres and rounded labels. There are fewer than K types at that stage. It is enough to find,
for fewer than K types, sets that contain a right translate of every finite set and stay apart after multiplication
by a given set of fewer than K elements. Let N be a normal subgroup with small invariant neighbourhoods such that
the cover numbers of G/N have a common bound below K. The sets are placed one after another. The placement needs an
upper and a lower count that agree. They are found by minimising, over suitable neighbourhoods of the identity in N,
the supremum of a count over all finite intersections of conjugates; that the supremum is attained uses one of three
conditions: N is central, there are only finitely many cardinals between some cardinal below K and any other one
below K, or G/N is precompact. In the third kind of group N is given. In the first two kinds a central or derived
series supplies such an N in a quotient of G, and the sets are pulled back to G.

CREDIT
Proof and Lean text of the parts by GPT-6.3 Astra; earlier versions of the argument by GPT-6.3 Astra, reviewed by
Claude Opus 5.6; split, interface and assembly by Claude Opus 5.6.
-/

section
namespace Ambn
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

section Plain
variable {G : Type} [Group G]

/-- A set that contains a right translate of every finite set. -/
def Th (A : Set G) : Prop := ∀ F : Finset G, ∃ a : G, ∀ x ∈ F, x * a ∈ A

/-- The least number of right translates of `U` that cover the group (for nonempty `U`). -/
noncomputable def cc (U : Set G) : Cardinal.{0} := sInf {k | ∃ P : Set G, #P = k ∧ U * P = Set.univ}

/-- The least number of right translates of `A` with a thick union (for nonempty `A`). -/
noncomputable def tu (A : Set G) : Cardinal.{0} := sInf {k | ∃ P : Set G, #P = k ∧ Th (A * P)}

def Tests (X W P : Set G) (lam : Cardinal.{0}) : Prop :=
  ∀ S : Set G, #S < lam → ∀ (m : ℕ) (p : Fin m → G), (∀ i, p i ∈ P) → ∃ T : Finset G,
    ∀ z : Fin m → G, (∀ i, z i * (p i)⁻¹ ∈ X) → ∃ t ∈ T, ∀ i, z i * t ∉ W * X * S

def ambient (N : Subgroup G) (A : Set N) : Set G := (fun x : N => (x : G)) '' A

def InnerInv (N : Subgroup G) (A : Set N) : Prop := ∀ n : N, ∀ x ∈ A, n * x * n⁻¹ ∈ A

def meetConj (N : Subgroup G) (A : Set N) (F : Finset G) : Set N :=
  {x | ∀ g ∈ F, g * (x : G) * g⁻¹ ∈ ambient N A}

noncomputable def theta (N : Subgroup G) (A : Set N) : Cardinal.{0} :=
  ⨆ F : {F : Finset G // F.Nonempty}, tu (meetConj N A F.val)

def Tail (k : Cardinal.{0}) : Prop :=
  ∃ μ : Cardinal.{0}, ℵ₀ ≤ μ ∧ μ < k ∧ ∀ b < k, (Set.Icc μ b).Finite

end Plain

section Top
variable (G : Type) [Group G] [TopologicalSpace G]

noncomputable def K : Cardinal.{0} := ⨆ U : {U : Set G // U ∈ 𝓝 (1 : G)}, cc U.val

def Att : Prop := ∃ U ∈ 𝓝 (1 : G), cc U = K G

def Gap : Prop := ℵ₀ < K G ∧ ∀ U ∈ 𝓝 (1 : G), cc U < K G

def Goal [IsTopologicalGroup G] : Prop :=
  @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G

/-- Small invariant neighbourhoods. -/
def SIN : Prop := ∀ A ∈ 𝓝 (1 : G), ∃ B ∈ 𝓝 (1 : G), B ⊆ A ∧ ∀ n : G, ∀ x ∈ B, n * x * n⁻¹ ∈ B

variable {G}

def Req (D : RightPseudometric G) {m : ℕ} (z : Fin m → G) (v : Fin m → ℝ) : Prop :=
  (∀ i, |v i| ≤ 1) ∧ ∀ i j, |v i - v j| ≤ D.dist (z i) (z j)

def Depth (D : RightPseudometric G) : Prop :=
  ∃ (P : ℕ → G → ℝ → Prop) (U : ℕ → Set G),
    (∀ i, U i ∈ 𝓝 (1 : G)) ∧
    (∀ n x v, P n x v → |v| ≤ 1) ∧
    (∀ (n m : ℕ) (z : Fin m → G) (v : Fin m → ℝ), Req D z v → ∃ a : G, ∀ j, P n (z j * a) (v j)) ∧
    ∀ n k x y v w, P n x v → P k y w → ∀ i, i ≤ n → i ≤ k → x * y⁻¹ ∈ U i → |v - w| ≤ (1 / 2 : ℝ) ^ i

def Colors (I : Type) (C : Set G) : Prop :=
  ∃ W ∈ 𝓝 (1 : G), W⁻¹ = W ∧ ∃ A : I → Set G, (∀ j, Th (A j)) ∧
    ∀ j l, j ≠ l → ∀ x ∈ A j * C, ∀ y ∈ A l * C, x * y⁻¹ ∉ W

variable (G) in
def Sep : Prop := ∀ M : Cardinal.{0}, ℵ₀ ≤ M → M < K G → ∀ I : Type, #I ≤ M →
  ∀ C : Set G, #C ≤ M → Colors I C

def Over (N : Subgroup G) (μ : Cardinal.{0}) : Prop :=
  ∀ V ∈ 𝓝 (1 : G), ∃ R : Set G, #R ≤ μ ∧ V * R * (N : Set G) = Set.univ

def FinOver (N : Subgroup G) : Prop :=
  ∀ V ∈ 𝓝 (1 : G), ∃ R : Set G, R.Finite ∧ V * R * (N : Set G) = Set.univ

noncomputable def rankQ (H : Subgroup G) : Cardinal.{0} :=
  ⨆ V : {V : Set G // V ∈ 𝓝 (1 : G)}, cc (V.val * (H : Set G))

end Top

/- The laws, one or more for each part of the proof. -/

def ExtendLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  (∀ D : RightPseudometric G, Depth D) → Ambitable G

def AttLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  ℵ₀ ≤ K G → Att G → ∀ D : RightPseudometric G, Depth D

def SepLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  Gap G → Sep G → ∀ D : RightPseudometric G, Depth D

def PlaceLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (I : Type) (C W X P : Set G) (M lam : Cardinal.{0}), ℵ₀ ≤ M → M < lam → #I ≤ M → #C ≤ M →
  W ∈ 𝓝 (1 : G) → W⁻¹ = W → #P ≤ lam → Th (X * P) → Tests X W P lam → Colors I C

def ThetaLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] (A : Set N), Gap G → A ∈ 𝓝 (1 : N) → theta N A < K G

def UpperLaw : Prop := ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (A : Set N) (V R : Set G)
  (lam : Cardinal.{0}), ℵ₀ ≤ lam → (1 : N) ∈ A → V * R * (N : Set G) = Set.univ → #R ≤ lam →
  theta N A ≤ lam → ∃ P : Set G, #P ≤ lam ∧ Th (V * ambient N A * P)

def LowerLaw : Prop := ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (A B : Set N) (V : Set G)
  (lam : Cardinal.{0}), ℵ₀ ≤ lam → (1 : N) ∈ B → B⁻¹ = B → InnerInv N B → lam ≤ tu B → V⁻¹ = V →
  (V ^ 3 * ambient N A * V ^ 3) ∩ (N : Set G) ⊆ ambient N B → ∀ P : Set G, Tests (V * ambient N A) V P lam

/-- Matching upper and lower bounds (7.3 of the paper proof). -/
def MatchLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] (M : Cardinal.{0}), Gap G → SIN N → ℵ₀ ≤ M → M < K G → Over N M →
  (N ≤ Subgroup.center G ∨ (∀ b < K G, (Set.Icc M b).Finite) ∨ FinOver N) →
  ∃ (lam : Cardinal.{0}) (A B : Set N) (V : Set G), M < lam ∧ lam < K G ∧ A ∈ 𝓝 (1 : N) ∧ B ∈ 𝓝 (1 : N) ∧
    B⁻¹ = B ∧ InnerInv N B ∧ V ∈ 𝓝 (1 : G) ∧ V⁻¹ = V ∧ theta N A ≤ lam ∧ tu B = lam ∧
    (V ^ 3 * ambient N A * V ^ 3) ∩ (N : Set G) ⊆ ambient N B

def NormalLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal], Gap G → SIN N → (∃ μ : Cardinal.{0}, μ < K G ∧ Over N μ) →
  (N ≤ Subgroup.center G ∨ Tail (K G) ∨ FinOver N) → Sep G

def RankLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [H.Normal], K (G ⧸ H) = rankQ H

def LiftLaw : Prop := ∀ (G Q : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (q : G →* Q),
  Continuous q → Function.Surjective q → K Q = K G → Sep Q → Sep G

def PairLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H L : Subgroup G) [H.Normal] [L.Normal], H ≤ L → Gap G → rankQ H = K G → rankQ L < K G →
  SIN (L.map (QuotientGroup.mk' H)) →
  (L.map (QuotientGroup.mk' H) ≤ Subgroup.center (G ⧸ H) ∨ Tail (K G)) → Sep G

def TailLaw : Prop := ∀ k : Cardinal.{0}, ℵ₀ < k → k < Cardinal.aleph (Ordinal.omega0 ^ 2) → Tail k

def NilLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  Group.IsNilpotent G → Gap G → Sep G

def SolvLaw : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  Group.IsSolvable G → Gap G → Tail (K G) → Sep G

end Ambn
end

section
namespace Ambn
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

section Plain
variable {G : Type} [Group G]

theorem cc_min {U : Set G} (h : (1 : G) ∈ U) : ∃ P : Set G, #P = cc U ∧ U * P = Set.univ := by
  unfold cc
  apply csInf_mem (s := {k | ∃ P : Set G, #P = k ∧ U * P = Set.univ})
  exact ⟨_, Set.univ, rfl, Set.mul_univ_of_one_mem h⟩

theorem cc_le {U P : Set G} (h : U * P = Set.univ) : cc U ≤ #P :=
  csInf_le (OrderBot.bddBelow _) ⟨P, rfl, h⟩

theorem cc_anti {U V : Set G} (h : (1 : G) ∈ U) (hs : U ⊆ V) : cc V ≤ cc U := by
  obtain ⟨P, hP, hc⟩ := cc_min h
  rw [← hP]
  exact cc_le (Set.eq_univ_of_subset (Set.mul_subset_mul_right hs) hc)

theorem cc_le_card {U : Set G} (h : (1 : G) ∈ U) : cc U ≤ #G :=
  (cc_le (Set.mul_univ_of_one_mem h)).trans_eq mk_univ

theorem Th.mono {A B : Set G} (h : Th A) (hs : A ⊆ B) : Th B := by
  intro F
  obtain ⟨a, ha⟩ := h F
  exact ⟨a, fun x hx => hs (ha x hx)⟩

private theorem thick_of_cover {A : Set G} (h : A = Set.univ) : Th A := by
  rw [h]
  exact fun _ => ⟨1, fun _ _ => Set.mem_univ _⟩

theorem tu_min {A : Set G} (h : (1 : G) ∈ A) : ∃ P : Set G, #P = tu A ∧ Th (A * P) := by
  unfold tu
  apply csInf_mem (s := {k | ∃ P : Set G, #P = k ∧ Th (A * P)})
  exact ⟨_, Set.univ, rfl, thick_of_cover (Set.mul_univ_of_one_mem h)⟩

theorem tu_le {A P : Set G} (h : Th (A * P)) : tu A ≤ #P :=
  csInf_le (OrderBot.bddBelow _) ⟨P, rfl, h⟩

theorem tu_anti {A B : Set G} (h : (1 : G) ∈ A) (hs : A ⊆ B) : tu B ≤ tu A := by
  obtain ⟨P, hP, ht⟩ := tu_min h
  rw [← hP]
  exact tu_le (ht.mono (Set.mul_subset_mul_right hs))

theorem tu_le_cc {A : Set G} (h : (1 : G) ∈ A) : tu A ≤ cc A := by
  obtain ⟨P, hP, hc⟩ := cc_min h
  exact (tu_le (thick_of_cover hc)).trans_eq hP

/- Sizes of sets. -/
theorem card_mul_le {S T : Set G} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hS : #S ≤ k) (hT : #T ≤ k) :
    #(S * T : Set G) ≤ k := by
  rw [← Set.image2_mul]
  exact mk_image2_le.trans (Cardinal.mul_le_of_le hk hS hT)

theorem card_mul_lt {S T : Set G} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hS : #S < k) (hT : #T < k) :
    #(S * T : Set G) < k := by
  rw [← Set.image2_mul]
  exact mk_image2_le.trans_lt (Cardinal.mul_lt_of_lt hk hS hT)

theorem card_inv (S : Set G) : #(S⁻¹ : Set G) = #S := by
  rw [← Set.image_inv_eq_inv, mk_image_eq inv_injective]

end Plain

theorem card_iUnion_le {I X : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hI : #I ≤ k) (s : I → Set X)
    (hs : ∀ i, #(s i) ≤ k) : #(⋃ i, s i) ≤ k :=
  (mk_iUnion_le s).trans (Cardinal.mul_le_of_le hk hI (ciSup_le' hs))

/-- Fewer than `k` finite sets have fewer than `k` points together; no regularity is needed. -/
theorem card_iUnion_finite_lt {I X : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hI : #I < k) (s : I → Set X)
    (hs : ∀ i, (s i).Finite) : #(⋃ i, s i) < k := by
  rcases finite_or_infinite I with h | h
  · exact (Set.finite_iUnion hs).lt_aleph0.trans_le hk
  exact (card_iUnion_le (aleph0_le_mk I) le_rfl s
    (fun i => (hs i).lt_aleph0.le.trans (aleph0_le_mk I))).trans_lt hI

private theorem card_fixed_length {X : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hX : #X ≤ k)
    (m : ℕ) : #(Fin m → X) ≤ k := by
  rw [mk_arrow, lift_id, lift_id]
  exact (power_le_power_right hX).trans (Cardinal.pow_le hk mk_lt_aleph0)

private theorem card_nat_sigma {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (F : ℕ → Type)
    (hF : ∀ m, #(F m) ≤ k) : #(Σ m, F m) ≤ k := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => k) hF).trans ?_
  rw [sum_const', mk_nat]
  exact Cardinal.mul_le_of_le hk hk le_rfl

theorem card_tuples {X : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hX : #X ≤ k) :
    #(Σ m : ℕ, (Fin m → X)) ≤ k :=
  card_nat_sigma hk _ (card_fixed_length hk hX)

/-- Codes: a tuple of centres with rational labels. -/
theorem card_codes {X : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hX : #X ≤ k) :
    #(Σ m : ℕ, (Fin m → X) × (Fin m → ℚ)) ≤ k := by
  refine card_nat_sigma hk _ fun m => ?_
  rw [mk_prod, lift_id, lift_id]
  exact Cardinal.mul_le_of_le hk (card_fixed_length hk hX m)
    (card_fixed_length hk (mkRat.le.trans hk) m)

theorem card_finset {X : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hX : #X ≤ k) : #(Finset X) ≤ k := by
  rcases finite_or_infinite X with h | h
  · exact mk_lt_aleph0.le.trans hk
  rw [mk_finset_of_infinite]
  exact hX

/-- Choices made one after the other, each with fewer than `k` earlier ones. -/
theorem ordered_choice {I Y : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) (hI : #I ≤ k) :
    ∃ r : I → I → Prop, IsWellOrder I r ∧ (∀ i, #{j // r j i} < k) ∧
      ∀ R : ∀ i : I, ({j // r j i} → Y) → Y → Prop, (∀ i b, ∃ y, R i b y) →
        ∃ a : I → Y, ∀ i, R i (fun j => a j.val) (a i) := by
  -- The initial ordinal also gives the strict bound for finite k.
  clear hk
  obtain ⟨ord, wf, ho⟩ := exists_ord_eq_type_lt I
  refine ⟨(· < ·), inferInstance, fun i => (mk_Iio_lt i ho).trans_le hI, ?_⟩
  intro R hR
  let pick (i : I) (b : ∀ j : I, j < i → Y) :=
    (hR i (fun j => b j.val j.property)).choose
  have hw : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  let a : I → Y := hw.fix (C := fun _ => Y) pick
  refine ⟨a, fun i => ?_⟩
  have eq : a i = pick i (fun j _ => a j) := WellFounded.fix_eq hw pick i
  rw [eq]
  exact (hR i (fun j => a j.val)).choose_spec

end Ambn
end

section
namespace Ambn
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

section Top
variable {G : Type} [Group G] [TopologicalSpace G]

theorem cc_le_K {U : Set G} (h : U ∈ 𝓝 (1 : G)) : cc U ≤ K G := by
  unfold K
  refine le_ciSup_of_le ?_ ⟨U, h⟩ le_rfl
  refine ⟨#G, ?_⟩
  rintro _ ⟨V, rfl⟩
  exact cc_le_card (mem_of_mem_nhds V.property)

theorem K_le {k : Cardinal.{0}} (h : ∀ U ∈ 𝓝 (1 : G), cc U ≤ k) : K G ≤ k := by
  unfold K
  exact ciSup_le' fun U => h U.val U.property

theorem K_le_card : K G ≤ #G :=
  K_le fun _ h => cc_le_card (mem_of_mem_nhds h)

theorem exists_lt_cc {μ : Cardinal.{0}} (h : μ < K G) : ∃ U ∈ 𝓝 (1 : G), μ < cc U := by
  by_contra hn
  exact h.not_ge (K_le fun U hU => le_of_not_gt fun hu => hn ⟨U, hU, hu⟩)

variable [IsTopologicalGroup G]

/-- A symmetric neighbourhood with a prescribed power inside a given one. -/
theorem symm_pow {U : Set G} (h : U ∈ 𝓝 (1 : G)) (k : ℕ) :
    ∃ V ∈ 𝓝 (1 : G), V⁻¹ = V ∧ V ⊆ U ∧ V ^ k ⊆ U := by
  induction k generalizing U with
  | zero =>
    refine ⟨U ∩ U⁻¹, Filter.inter_mem h (inv_mem_nhds_one G h), ?_, Set.inter_subset_left, ?_⟩
    · rw [Set.inter_inv, inv_inv, Set.inter_comm]
    · rw [pow_zero, Set.one_subset]
      exact mem_of_mem_nhds h
  | succ k ih =>
    obtain ⟨W, hW, hmul⟩ := exists_nhds_one_split h
    obtain ⟨V, hV, hsym, hsub, hpow⟩ := ih hW
    refine ⟨V, hV, hsym, ?_, ?_⟩
    · intro x hx
      simpa only [mul_one] using hmul x (hsub hx) 1 (mem_of_mem_nhds hW)
    · rw [pow_succ]
      exact (Set.mul_subset_mul hpow hsub).trans (Set.mul_subset_iff.mpr hmul)

omit [IsTopologicalGroup G] in
/-- Neighbourhoods of the identity in a subgroup are traces. -/
theorem trace_iff (N : Subgroup G) (A : Set N) :
    A ∈ 𝓝 (1 : N) ↔ ∃ V ∈ 𝓝 (1 : G), ∀ x : N, (x : G) ∈ V → x ∈ A := by
  exact mem_nhds_subtype (N : Set G) (1 : N) A

theorem conj_nhds {U : Set G} (h : U ∈ 𝓝 (1 : G)) (g : G) : {x | g * x * g⁻¹ ∈ U} ∈ 𝓝 (1 : G) := by
  have hc : Continuous (fun x : G => g * x * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  apply hc.continuousAt.preimage_mem_nhds
  simpa only [mul_one, mul_inv_cancel] using h

theorem dist_nhds (D : RightPseudometric G) {ε : ℝ} (h : 0 < ε) : {x | D.dist x 1 < ε} ∈ 𝓝 (1 : G) := by
  have hc : Continuous (fun x : G => D.dist x 1) :=
    D.continuous_dist.comp (continuous_id.prodMk continuous_const)
  have hI : Set.Iio ε ∈ 𝓝 (D.dist 1 1) := by
    rw [D.self]
    refine Metric.mem_nhds_iff.mpr ⟨ε, h, ?_⟩
    rw [Real.ball_zero_eq_Ioo]
    exact fun _ hx => hx.2
  exact hc.continuousAt.preimage_mem_nhds hI

omit [IsTopologicalGroup G] in
theorem dist_mul_inv (D : RightPseudometric G) (x y : G) : D.dist (x * y⁻¹) 1 = D.dist x y := by
  simpa only [mul_inv_cancel] using D.rightInvariant x y y⁻¹

theorem tb_iff : @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ↔
    ∀ U ∈ 𝓝 (1 : G), cc U < ℵ₀ := by
  unfold TotallyBounded
  rw [uniformity_eq_comap_nhds_one']
  constructor
  · intro ht U hU
    obtain ⟨P, hP, hcov⟩ := ht _ (Filter.preimage_mem_comap (inv_mem_nhds_one G hU))
    suffices heq : U * P = Set.univ from
      (cc_le heq).trans_lt (lt_aleph0_iff_set_finite.mpr hP)
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    change p * x⁻¹ ∈ U⁻¹ at hxp
    rw [Set.mem_inv, mul_inv_rev, inv_inv] at hxp
    exact Set.mem_mul.mpr ⟨_, hxp, p, hp, inv_mul_cancel_right x p⟩
  · intro h d hd
    obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hd
    obtain ⟨P, hP, hcov⟩ := cc_min (mem_of_mem_nhds (inv_mem_nhds_one G hU))
    refine ⟨P, lt_aleph0_iff_set_finite.mp (hP.trans_lt (h _ (inv_mem_nhds_one G hU))), ?_⟩
    intro x _
    obtain ⟨u, hu, p, hp, rfl⟩ := Set.mem_mul.mp (Set.eq_univ_iff_forall.mp hcov x)
    refine Set.mem_iUnion₂.mpr ⟨p, hp, @hsub (u * p, p) ?_⟩
    change p * (u * p)⁻¹ ∈ U
    rw [mul_inv_rev, mul_inv_cancel_left]
    exact Set.mem_inv.mp hu

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Few representatives for the conjugates by a finite tuple. -/
theorem records {V P : Set G} (X : Set G) {M : Cardinal.{0}} {m : ℕ} (p : Fin m → G)
    (hV : V⁻¹ = V) (hP : V * P = Set.univ) (hM : ℵ₀ ≤ M) (hPM : #P ≤ M) :
    ∃ R : Set G, R ⊆ X ∧ #R ≤ M ∧ ∀ b ∈ X, ∃ q ∈ R, ∀ i, p i * b * q⁻¹ * (p i)⁻¹ ∈ V ^ 2 := by
  have cover (x : G) : ∃ c : P, x * (c : G)⁻¹ ∈ V := by
    obtain ⟨v, hv, c, hc, rfl⟩ := Set.mem_mul.mp (Set.eq_univ_iff_forall.mp hP x)
    exact ⟨⟨c, hc⟩, by simpa only [mul_inv_cancel_right] using hv⟩
  -- A center for each p i * b suffices, since a common center cancels on the right.
  let code (b : X) (i : Fin m) : P := (cover (p i * b.val)).choose
  have mem (b : X) (i : Fin m) : p i * b.val * (code b i).val⁻¹ ∈ V :=
    (cover _).choose_spec
  let rep (r : Set.range code) : X := r.property.choose
  let pick (r : Set.range code) : G := (rep r).val
  refine ⟨Set.range pick, ?_, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact (rep r).property
  · refine mk_range_le.trans ((mk_set_le (Set.range code)).trans ?_)
    rw [mk_arrow, lift_id, lift_id]
    exact (power_le_power_right hPM).trans (Cardinal.pow_le hM mk_lt_aleph0)
  · intro b hb
    let r : Set.range code := ⟨code ⟨b, hb⟩, Set.mem_range_self _⟩
    refine ⟨pick r, Set.mem_range_self r, fun i => ?_⟩
    have heq : code (rep r) = code ⟨b, hb⟩ := r.property.choose_spec
    have hq := mem (rep r) i
    rw [heq] at hq
    have hi := Set.inv_mem_inv.mpr hq
    rw [hV] at hi
    have hprod := Set.mul_mem_mul (mem ⟨b, hb⟩ i) hi
    rw [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right, mul_inv_rev, ← mul_assoc] at hprod
    rw [pow_two]
    exact hprod

end Top
end Ambn
end

section

end

section
namespace Ambn
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

theorem reduceGoal (hE : ExtendLaw) (hA : AttLaw) (hS : SepLaw) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (h : Gap G → Sep G) : Goal G := by
  by_cases ht : ∀ U ∈ 𝓝 (1 : G), cc U < ℵ₀
  · exact Or.inl (tb_iff.2 ht)
  push Not at ht
  obtain ⟨U, hU, hc⟩ := ht
  have hK : ℵ₀ ≤ K G := hc.trans (cc_le_K hU)
  refine Or.inr (hE G ?_)
  by_cases ha : Att G
  · exact hA G hK ha
  have hg : ∀ V ∈ 𝓝 (1 : G), cc V < K G := fun V hV =>
    lt_of_le_of_ne (cc_le_K hV) fun he => ha ⟨V, hV, he⟩
  have hG : Gap G := ⟨hc.trans_lt (hg U hU), hg⟩
  exact hS G hG (h hG)

theorem normalLaw (hP : PlaceLaw) (hU : UpperLaw) (hL : LowerLaw) (hM : MatchLaw) : NormalLaw := by
  intro G _ _ _ N _ hG hN hO hc M₀ hM₀ hM₀K I hI C hC
  obtain ⟨μ, hμ, hO⟩ := hO
  obtain ⟨M, hMK, h1, h2, h3⟩ : ∃ M : Cardinal.{0}, M < K G ∧ M₀ ≤ M ∧ μ ≤ M ∧
      (N ≤ Subgroup.center G ∨ (∀ b < K G, (Set.Icc M b).Finite) ∨ FinOver N) := by
    rcases hc with hc | ⟨ν, hν, hνK, hf⟩ | hc
    · exact ⟨max M₀ μ, max_lt hM₀K hμ, le_max_left _ _, le_max_right _ _, Or.inl hc⟩
    · refine ⟨max (max M₀ μ) ν, max_lt (max_lt hM₀K hμ) hνK, (le_max_left _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _), Or.inr (Or.inl fun b hb => ?_)⟩
      exact (hf b hb).subset (Set.Icc_subset_Icc_left (le_max_right _ _))
    · exact ⟨max M₀ μ, max_lt hM₀K hμ, le_max_left _ _, le_max_right _ _, Or.inr (Or.inr hc)⟩
  have hOM : Over N M := fun V hV => by
    obtain ⟨R, hR, he⟩ := hO V hV
    exact ⟨R, hR.trans h2, he⟩
  obtain ⟨lam, A, B, V, hMl, -, hA, hB, hBs, hBi, hV, hVs, hθ, hu, hs⟩ :=
    hM G N M hG hN (hM₀.trans h1) hMK hOM h3
  obtain ⟨R, hR, he⟩ := hOM V hV
  have hl : ℵ₀ ≤ lam := (hM₀.trans h1).trans hMl.le
  obtain ⟨P, hPc, hPt⟩ := hU G N A V R lam hl (mem_of_mem_nhds hA) he (hR.trans hMl.le) hθ
  exact hP G I C V (V * ambient N A) P M lam (hM₀.trans h1) hMl (hI.trans h1) (hC.trans h1) hV hVs hPc hPt
    (hL G N A B V lam hl (mem_of_mem_nhds hB) hBs hBi hu.ge hVs hs P)

theorem stepLaw (hE : ExtendLaw) (hA : AttLaw) (hS : SepLaw) (hN : NormalLaw) (hT : TailLaw) (hNi : NilLaw)
    (hSo : SolvLaw) : OMA.R_arxiv_2606_06000_R3_H2_R1_H2_R1.H1 := by
  intro G _ _ _ _ h
  refine reduceGoal hE hA hS G fun hG => ?_
  rcases h with h | ⟨h, hc⟩ | ⟨N, hn, hs, hf⟩
  · exact hNi G h hG
  · exact hSo G h hG (hT _ hG.1 (K_le_card.trans_lt hc))
  · have hF : FinOver N := fun V hV => by
      obtain ⟨R, hR, h⟩ := hf V hV
      refine ⟨R, hR, Set.eq_univ_of_forall fun g => ?_⟩
      obtain ⟨u, hu, r, hr, n, hn, rfl⟩ := h g
      exact Set.mul_mem_mul (Set.mul_mem_mul hu hr) hn
    refine hN G N hG hs ⟨ℵ₀, hG.1, fun V hV => ?_⟩ (Or.inr (Or.inr hF))
    obtain ⟨R, hR, h⟩ := hF V hV
    exact ⟨R, hR.lt_aleph0.le, h⟩

end Ambn
end

section
namespace Ambn.Ext

open Filter Set Topology OMA.S_arxiv_2606_06000
open scoped Uniformity SetRel

variable {X : Type}

/-- A single entourage survives passage to a coarser, pseudometrizable uniformity. -/
private theorem thin [orig : UniformSpace X] {W : SetRel X X} (hW : W ∈ 𝓤 X) :
    ∃ u : UniformSpace X, 𝓤[orig] ≤ 𝓤[u] ∧ W ∈ 𝓤[u] ∧ (𝓤[u]).IsCountablyGenerated := by
  let S := {s : SetRel X X // s ∈ 𝓤 X ∧ s.IsSymm}
  obtain ⟨s, hs, hsym, hsW⟩ := symm_of_uniformity hW
  have step (t : S) : ∃ v : S, v.val ○ v.val ⊆ t.val := by
    obtain ⟨v, hv, hv', hvt⟩ := comp_symm_mem_uniformity_sets t.property.1
    exact ⟨⟨v, hv, hv'⟩, hvt⟩
  let U : ℕ → S := Nat.rec ⟨s, hs, hsym⟩ fun _ t => (step t).choose
  have hcomp (n : ℕ) : (U (n+1)).val ○ (U (n+1)).val ⊆ (U n).val :=
    (step (U n)).choose_spec
  let L := ⨅ n, 𝓟 (U n).val
  have hB : L.HasAntitoneBasis (fun n => (U n).val) :=
    HasAntitoneBasis.iInf_principal (antitone_nat_of_succ_le fun n =>
      (subset_comp_self_of_mem_uniformity (U (n+1)).property.1).trans (hcomp n))
  have hL : 𝓤 X ≤ L := le_iInf fun n => le_principal_iff.mpr (U n).property.1
  have hsymm : ∀ r ∈ L, Prod.swap ⁻¹' r ∈ L := by
    intro r hr
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hr
    exact hB.mem_iff.mpr ⟨n, fun ⟨_, _⟩ h => hn ((U n).property.2.symm _ _ h)⟩
  have hsq : ∀ r ∈ L, ∃ t ∈ L, t ○ t ⊆ r := by
    intro r hr
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hr
    exact ⟨_, hB.mem (n+1), (hcomp n).trans hn⟩
  let u := UniformSpace.ofCore (UniformSpace.Core.mk' L
    (fun _ hr _ => refl_mem_uniformity (hL hr)) hsymm hsq)
  exact ⟨u, hL, hB.mem_iff.mpr ⟨0, hsW⟩, hB.toHasBasis.isCountablyGenerated⟩

private structure Gauge (d : X → X → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

private theorem separate [UniformSpace X] {W : SetRel X X} (hW : W ∈ 𝓤 X) :
    ∃ d : X → X → ℝ, Gauge d ∧ (∀ x y, d x y < 1 → (x,y) ∈ W) ∧
      ∀ ε : ℝ, 0 < ε → {p : X × X | d p.1 p.2 < ε} ∈ 𝓤 X := by
  obtain ⟨u, hu, hw, hc⟩ := thin hW
  obtain ⟨m, rfl⟩ := @UniformSpace.metrizable_uniformity X u hc
  let : PseudoMetricSpace X := m
  obtain ⟨r, hr, hsub⟩ := Metric.mem_uniformity_dist.mp hw
  refine ⟨fun x y => dist x y / r, ⟨fun _ _ => div_nonneg dist_nonneg hr.le,
    fun x => by rw [dist_self, zero_div], fun x y => by rw [dist_comm x y], ?_⟩, ?_, ?_⟩
  · intro x y z
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x y z) hr.le
  · intro x y h
    exact hsub ((div_lt_one hr).mp h)
  · intro ε hε
    apply hu
    apply Metric.mem_uniformity_dist.mpr
    exact ⟨ε * r, mul_pos hε hr, fun _ _ h => (div_lt_iff₀ hr).mpr h⟩

private noncomputable def err (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem err_pos (n : ℕ) : 0 < err n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n

private theorem err_anti : Antitone err := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h

private theorem err_zero : err 0 = 1 := pow_zero _

private theorem err_succ (n : ℕ) : err (n + 1) = err n * (1 / 2) := pow_succ _ _

private theorem err_small {ε : ℝ} (h : 0 < ε) : ∃ n, err n < ε :=
  exists_pow_lt_of_lt_one h (by norm_num : (1 / 2 : ℝ) < 1)

private theorem truncate {a b c r : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    min r a ≤ min r b + min r c := by
  rcases le_total r b with h₁ | h₁
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hr hc))
  rcases le_total r c with h₂ | h₂
  · rw [min_eq_left h₂]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hr hb))
  rw [min_eq_right h₁, min_eq_right h₂]
  exact (min_le_right _ _).trans h

/-- The caps make the tail uniformly small, independently of the gauges. -/
private theorem combine [UniformSpace X] {W : ℕ → SetRel X X} (hW : ∀ i, W i ∈ 𝓤 X) :
    ∃ ρ : X → X → ℝ, Gauge ρ ∧ (∀ i x y, ρ x y < 2 * err i → (x,y) ∈ W i) ∧
      ∀ ε : ℝ, 0 < ε → {p : X × X | ρ p.1 p.2 < ε} ∈ 𝓤 X := by
  choose d hd hsep hsmall using fun i => separate (hW i)
  let t (x y : X) (i : ℕ) := min (2 * err i) (2 * d i x y)
  let ρ (x y : X) := ⨆ i, t x y i
  have lower (x y : X) (i : ℕ) : t x y i ≤ ρ x y := by
    apply le_ciSup (f := t x y) _ i
    refine ⟨2, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (min_le_left _ _).trans (by linarith only [err_anti (Nat.zero_le j), err_zero])
  have upper (x y : X) (r : ℝ) (h : ∀ i, t x y i ≤ r) : ρ x y ≤ r := ciSup_le h
  have nn (x y : X) : 0 ≤ ρ x y :=
    (le_min (mul_nonneg zero_le_two (err_pos 0).le)
      (mul_nonneg zero_le_two ((hd 0).pos x y))).trans (lower x y 0)
  have flip (x y : X) : ρ x y ≤ ρ y x := by
    apply upper
    intro i
    unfold t
    rw [(hd i).sym x y]
    exact lower y x i
  refine ⟨ρ, ⟨nn, ?_, fun x y => le_antisymm (flip x y) (flip y x), ?_⟩, ?_, ?_⟩
  · intro x
    apply le_antisymm _ (nn x x)
    apply upper
    intro i
    exact (min_le_right _ _).trans (by rw [(hd i).diag, mul_zero])
  · intro x y z
    apply upper
    intro i
    refine le_trans ?_ (add_le_add (lower x y i) (lower y z i))
    apply truncate (mul_nonneg zero_le_two (err_pos i).le)
      (mul_nonneg zero_le_two ((hd i).pos x y)) (mul_nonneg zero_le_two ((hd i).pos y z))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((hd i).tri x y z) zero_le_two
  · intro i x y h
    apply hsep i x y
    have ht := (lower x y i).trans_lt h
    have hlt := (min_lt_iff.mp ht).resolve_left (lt_irrefl _)
    linarith only [hlt, err_anti (Nat.zero_le i), err_zero]
  intro ε he
  obtain ⟨k, hk⟩ := err_small (show 0 < ε / 4 by linarith only [he])
  have hV : (⋂ i ∈ Finset.range k, {p : X × X | d i p.1 p.2 < ε / 4}) ∈ 𝓤 X :=
    (biInter_finset_mem _).mpr fun i _ => hsmall i _ (by linarith only [he])
  refine mem_of_superset hV fun p hp => lt_of_le_of_lt (upper p.1 p.2 (ε / 2) ?_) (half_lt_self he)
  intro i
  rcases lt_or_ge i k with hi | hi
  · have h : d i p.1 p.2 < ε / 4 := mem_iInter₂.mp hp i (Finset.mem_range.mpr hi)
    exact (min_le_right _ _).trans (by linarith only [h])
  exact (min_le_left _ _).trans (by linarith only [err_anti hi, hk])

/-- At each common depth either the cost already covers the difference,
or the labels agree to the accuracy at that depth. -/
private theorem compatible {v w r : ℝ} {N M : ℕ}
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hr : 0 ≤ r)
    (hc : ∀ i, i ≤ N → i ≤ M → r < 2 * err i → |v - w| ≤ err i) :
    |v - w| ≤ err N + err M + r := by
  have aux (i : ℕ) (hi : i ≤ min N M) : |v - w| ≤ r ∨ |v - w| ≤ err i := by
    induction i with
    | zero =>
      rcases lt_or_ge r (2 * err 0) with h | h
      · exact Or.inr (hc _ (Nat.zero_le _) (Nat.zero_le _) h)
      left
      exact (abs_sub _ _).trans ((add_le_add hv hw).trans (by linarith only [err_zero, h]))
    | succ i ih =>
      rcases lt_or_ge r (2 * err (i+1)) with h | h
      · exact Or.inr (hc _ (le_min_iff.mp hi).1 (le_min_iff.mp hi).2 h)
      left
      rcases ih (Nat.le_of_succ_le hi) with h' | h'
      · exact h'
      linarith only [h, h', err_succ i]
  rcases aux (min N M) le_rfl with h | h
  · exact h.trans (le_add_of_nonneg_left (add_nonneg (err_pos N).le (err_pos M).le))
  rcases min_choice N M with e | e <;> rw [e] at h <;>
    linarith only [h, err_pos N, err_pos M, hr]

private theorem extend {ρ : X → X → ℝ} (B : Gauge ρ)
    (P : ℕ → X → ℝ → Prop) (bound : ∀ n z v, P n z v → |v| ≤ 1)
    (close : ∀ n m x y v w, P n x v → P m y w →
      ∀ i, i ≤ n → i ≤ m → ρ x y < 2 * err i → |v - w| ≤ err i) :
    ∃ h : X → ℝ, (∀ x, |h x| ≤ 1) ∧ (∀ x y, |h x - h y| ≤ ρ x y) ∧
      ∀ n z v, P n z v → |h z - v| ≤ err n := by
  let S (x : X) : Set ℝ := {b | b = -1 ∨ ∃ n z v, P n z v ∧ b = v - err n - ρ x z}
  let h (x : X) := sSup (S x)
  have bot (x : X) : (-1 : ℝ) ∈ S x := Or.inl rfl
  have upper (x : X) : (1 : ℝ) ∈ upperBounds (S x) := by
    rintro b (rfl | ⟨n, z, v, p, rfl⟩)
    · norm_num
    exact (sub_le_self _ (B.pos x z)).trans
      ((sub_le_self _ (err_pos n).le).trans (abs_le.mp (bound n z v p)).2)
  have below (x : X) (b : ℝ) (hb : b ∈ S x) : b ≤ h x := le_csSup ⟨1, upper x⟩ hb
  have above (x : X) (b : ℝ) (hb : ∀ a ∈ S x, a ≤ b) : h x ≤ b :=
    csSup_le ⟨-1, bot x⟩ hb
  have diff (x y : X) : h x - h y ≤ ρ x y := by
    apply sub_le_iff_le_add.mpr
    apply above
    rintro b (rfl | ⟨n, z, v, p, rfl⟩)
    · exact (below y _ (bot y)).trans (le_add_of_nonneg_left (B.pos x y))
    have hy := below y _ (Or.inr ⟨n, z, v, p, rfl⟩)
    have ht := B.tri y x z
    rw [B.sym y x] at ht
    linarith only [hy, ht]
  refine ⟨h, fun x => abs_le.mpr ⟨below x _ (bot x), above x 1 (upper x)⟩, ?_, ?_⟩
  · intro x y
    exact abs_sub_le_iff.mpr ⟨diff x y, by rw [B.sym x y]; exact diff y x⟩
  intro n z v p
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply above
    rintro b (rfl | ⟨m, y, w, q, rfl⟩)
    · linarith only [(abs_le.mp (bound n z v p)).1, err_pos n]
    have hc := compatible (bound n z v p) (bound m y w q) (B.pos z y)
      (close n m z y v w p q)
    linarith only [(abs_sub_le_iff.mp hc).2]
  have hz := below z _ (Or.inr ⟨n, z, v, p, rfl⟩)
  rw [B.diag, sub_zero] at hz
  linarith only [hz]

variable {G : Type} [Group G]

private theorem orbit {h f : G → ℝ}
    (ha : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ a : G, ∀ x ∈ F, |h (x*a) - f x| < ε) :
    f ∈ closure (range fun a : G => fun x : G => h (x*a)) := by
  apply mem_closure_iff_nhds.mpr
  intro s hs
  rw [nhds_pi] at hs
  obtain ⟨F, t, ht, hts⟩ := Filter.mem_pi'.mp hs
  have hV : (⋂ x ∈ F, (fun z : ℝ => z + f x) ⁻¹' t x) ∈ 𝓝 (0 : ℝ) := by
    apply (biInter_finset_mem F).mpr
    intro x _
    have hc : Continuous (fun z : ℝ => z + f x) := continuous_id.add continuous_const
    exact hc.continuousAt.preimage_mem_nhds (by rw [zero_add]; exact ht x)
  obtain ⟨ε, he, hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨a, ha'⟩ := ha F ε he
  refine ⟨_, hts ?_, a, rfl⟩
  intro x hx
  have hball : h (x*a) - f x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ha' x hx
  have hmem : h (x*a) - f x + f x ∈ t x := mem_iInter₂.mp (hsub hball) x hx
  rwa [sub_add_cancel] at hmem

theorem extendLaw : Ambn.ExtendLaw := by
  intro G _ _ _ depth D
  obtain ⟨P, U, hU, bound, realize, near⟩ := depth D
  let := IsTopologicalGroup.rightUniformSpace G
  let W (i : ℕ) : SetRel G G := {p | p.2 * p.1⁻¹ ∈ U i}
  have hW (i : ℕ) : W i ∈ 𝓤 G := by
    rw [uniformity_eq_comap_nhds_one']
    exact mem_comap.mpr ⟨U i, hU i, Subset.rfl⟩
  obtain ⟨ρ, B, sep, small⟩ := combine hW
  -- The comap tests the second coordinate times the inverse of the first.
  have close (n m : ℕ) (x y : G) (v w : ℝ) (p : P n x v) (q : P m y w)
      (i : ℕ) (hi : i ≤ n) (hj : i ≤ m) (h : ρ x y < 2 * err i) : |v - w| ≤ err i := by
    rw [B.sym x y] at h
    exact near n m x y v w p q i hi hj (sep i y x h)
  obtain ⟨h, hb, hu, hp⟩ := extend B P bound close
  refine ⟨h, ⟨1, hb⟩, ?_, ?_⟩
  · apply uniformContinuous_def.mpr
    intro s hs
    obtain ⟨ε, he, hsub⟩ := Metric.mem_uniformity_dist.mp hs
    refine mem_of_superset (small ε he) ?_
    rintro ⟨x, y⟩ (hxy : ρ x y < ε)
    apply hsub
    rw [Real.dist_eq]
    exact (hu x y).trans_lt hxy
  rintro f ⟨hf, hD⟩
  apply orbit
  intro F ε he
  obtain ⟨N, hn⟩ := err_small he
  let e := Fintype.equivFin ↥F
  let z (i : Fin (Fintype.card ↥F)) : G := e.symm i
  have hv : Req D z (fun i => f (z i)) :=
    ⟨fun i => hf _, fun i j => hD _ _⟩
  obtain ⟨a, hsite⟩ := realize N _ z _ hv
  refine ⟨a, ?_⟩
  intro x hx
  have hzx : z (e ⟨x, hx⟩) = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have p := hsite (e ⟨x, hx⟩)
  rw [hzx] at p
  exact lt_of_le_of_lt (hp _ _ _ p) hn

end Ambn.Ext
end

section
namespace Ambn.Att
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

variable {G : Type} [Group G] {k : Cardinal.{0}}

/-- Repair the shift for one new center, allowing for the repair in the induction. -/
private theorem escape (hk : ℵ₀ ≤ k) {B : Set G} (hB : k ≤ cc (B⁻¹ * B))
    (F : Finset G) (S : Set G) (hS : #S < k) :
    ∃ a : G, ∀ p ∈ F, p * a ∉ B * S := by
  classical
  induction F using Finset.induction_on generalizing S with
  | empty => exact ⟨1, by simp⟩
  | @insert p F _ ih =>
    have hne : B⁻¹ * B * S ≠ Set.univ := fun he => hS.not_ge (hB.trans (cc_le he))
    obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
    let T : Set G := S ∪ S * {b⁻¹} * S
    have h1 : #({b⁻¹} : Set G) < k := (mk_singleton _).trans_lt (one_lt_aleph0.trans_le hk)
    have hT : #T < k := (mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hk hS (card_mul_lt hk (card_mul_lt hk hS h1) hS))
    obtain ⟨a, ha⟩ := ih T hT
    by_cases hp : p * a ∈ B * S
    · obtain ⟨u, hu, s, hs, hus⟩ := Set.mem_mul.mp hp
      refine ⟨a * s⁻¹ * b, ?_⟩
      intro q hq hbad
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [← mul_assoc, ← mul_assoc, ← hus, mul_inv_cancel_right] at hbad
        apply hb
        rw [mul_assoc]
        simpa only [inv_mul_cancel_left] using
          Set.mul_mem_mul (Set.inv_mem_inv.mpr hu) hbad
      · apply ha q hq
        have hm := Set.mul_mem_mul (Set.mul_mem_mul hbad
          (Set.mem_singleton b⁻¹)) hs
        apply Set.mul_subset_mul_left (show S * {b⁻¹} * S ⊆ T from Set.subset_union_right)
        simpa only [← mul_assoc, mul_inv_cancel_right, inv_mul_cancel_right] using hm
    · refine ⟨a, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · exact fun h => ha q hq (Set.mul_subset_mul_left Set.subset_union_left h)

private theorem reverse {V : Set G} (hs : V⁻¹ = V) {x y : G}
    (h : x * y⁻¹ ∈ V) : y * x⁻¹ ∈ V := by
  have hi := Set.inv_mem_inv.mpr h
  rwa [hs, mul_inv_rev, inv_inv] at hi

private theorem nearCenters {V : Set G} (hs : V⁻¹ = V) {x y c d : G}
    (hx : x * c⁻¹ ∈ V) (hy : y * d⁻¹ ∈ V) (h : x * y⁻¹ ∈ V) :
    c * d⁻¹ ∈ V ^ 3 := by
  rw [pow_succ, sq]
  simpa only [mul_inv_mul_mul_cancel] using
    Set.mul_mem_mul (Set.mul_mem_mul (reverse hs hx) h) hy

/-- Use a single ordering for all depths. Only the shifted centers enter the past. -/
private theorem separate {I : Type} (hk : ℵ₀ ≤ k) (hI : #I ≤ k)
    {V : Set G} (hs : V⁻¹ = V) (hV : k ≤ cc (V ^ 6))
    (m : I → ℕ) (p : ∀ t, Fin (m t) → G) :
    ∃ a : I → G, ∀ t s i j (x y : G),
      x * (p t i * a t)⁻¹ ∈ V → y * (p s j * a s)⁻¹ ∈ V → x * y⁻¹ ∈ V → t = s := by
  classical
  have hB : k ≤ cc ((V ^ 3)⁻¹ * V ^ 3) := by
    rw [← inv_pow, hs, ← pow_add]
    exact hV
  obtain ⟨r, hr, hsmall, select⟩ := ordered_choice (Y := G) hk hI
  let past (t : I) (b : {s // r s t} → G) :=
    ⋃ s : {s // r s t}, Set.range fun j => p s.val j * b s
  let R (t : I) (b : {s // r s t} → G) (a : G) :=
    ∀ i, p t i * a ∉ V ^ 3 * past t b
  have step (t : I) (b : {s // r s t} → G) : ∃ a, R t b a := by
    have hp : #(past t b) < k :=
      card_iUnion_finite_lt hk (hsmall t) _ (fun _ => Set.finite_range _)
    obtain ⟨a, ha⟩ := escape hk hB (Finset.univ.image (p t)) _ hp
    exact ⟨a, fun i => ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨a, ha⟩ := select R step
  have later (t s : I) (h : r s t) (i j) :
      p t i * a t * (p s j * a s)⁻¹ ∉ V ^ 3 := by
    intro he
    apply ha t i
    exact Set.mem_mul.mpr ⟨_, he, p s j * a s,
      Set.mem_iUnion.mpr ⟨⟨s, h⟩, ⟨j, rfl⟩⟩, inv_mul_cancel_right _ _⟩
  refine ⟨a, ?_⟩
  intro t s i j x y hx hy h
  rcases trichotomous_of r t s with l | e | l
  · exact (later s t l j i (nearCenters hs hy hx (reverse hs h))).elim
  · exact e
  · exact (later t s l i j (nearCenters hs hx hy h)).elim

private abbrev Task (H : ℕ → Set G) :=
  Σ n : ℕ, Σ m : ℕ, (Fin m → H n) × (Fin m → ℚ)

omit [Group G] in
private theorem taskBound {H : ℕ → Set G} (hk : ℵ₀ ≤ k) (hH : ∀ n, #(H n) ≤ k) :
    #(Task H) ≤ k := by
  unfold Task
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => k) (fun n => card_codes hk (hH n))).trans ?_
  rw [sum_const', mk_nat]
  exact Cardinal.mul_le_of_le hk hk le_rfl

private noncomputable def tol (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 8

private theorem tol_pos (n : ℕ) : 0 < tol n :=
  div_pos (pow_pos (by norm_num) _) (by norm_num)

variable [TopologicalSpace G] {H : ℕ → Set G} {V : Set G}

private def window (D : RightPseudometric G) (V : Set G) (n : ℕ) : Set G :=
  V ∩ {x | D.dist x 1 < tol n}

private theorem close (D : RightPseudometric G) {n : ℕ} {x y : G}
    (h : x * y⁻¹ ∈ window D V n) : D.dist x y < tol n := by
  rw [← dist_mul_inv]
  exact h.2

private def center (t : Task H) (i : Fin t.2.1) : G := (t.2.2.1 i).val

private def Mark (D : RightPseudometric G) (V : Set G) (a : Task H → G)
    (n : ℕ) (x : G) (u : ℝ) : Prop :=
  ∃ t : Task H, t.1 = n ∧ ∃ (w : Fin t.2.1 → G) (v : Fin t.2.1 → ℝ), Req D w v ∧
    (∀ i, w i * (center t i * a t)⁻¹ ∈ window D V t.1 ∧
      |v i - (t.2.2.2 i : ℝ)| < tol t.1) ∧
    ∃ i, w i = x ∧ v i = u

private theorem realize (D : RightPseudometric G) (a : Task H → G)
    (hc : ∀ n, window D V n * H n = Set.univ)
    (n m : ℕ) (z : Fin m → G) (v : Fin m → ℝ) (hz : Req D z v) :
    ∃ b : G, ∀ i, Mark D V a n (z i * b) (v i) := by
  have centers (i : Fin m) : ∃ p : H n, z i * (p : G)⁻¹ ∈ window D V n := by
    have h : z i ∈ window D V n * H n := by rw [hc]; exact Set.mem_univ _
    obtain ⟨u, hu, p, hp, he⟩ := Set.mem_mul.mp h
    refine ⟨⟨p, hp⟩, ?_⟩
    change z i * p⁻¹ ∈ window D V n
    rwa [← he, mul_inv_cancel_right]
  have labels (i : Fin m) : ∃ q : ℚ, |v i - (q : ℝ)| < tol n := by
    obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (sub_lt_self (v i) (tol_pos n))
    exact ⟨q, abs_lt.mpr ⟨by linarith only [hhi, tol_pos n], by linarith only [hlo]⟩⟩
  choose p hp using centers
  choose q hq using labels
  let t : Task H := ⟨n, m, p, q⟩
  have hw : Req D (fun i => z i * a t) v := by
    refine ⟨hz.1, ?_⟩
    intro i j
    rw [D.rightInvariant]
    exact hz.2 i j
  have fit (i : Fin m) : z i * a t * (center t i * a t)⁻¹ ∈ window D V n := by
    rw [mul_inv_rev, mul_mul_inv_mul_cancel]
    exact hp i
  exact ⟨a t, fun i => ⟨t, rfl, _, v, hw, fun j => ⟨fit j, hq j⟩, i, rfl, rfl⟩⟩

-- Compare at the second index inside the first request, using the shared center and label.
private theorem compareLabels (D : RightPseudometric G) {i n : ℕ} (hin : i ≤ n)
    {x y z c : G} {u v w q : ℝ} (hu : |u - v| ≤ D.dist x y)
    (hx : D.dist x z < tol i) (hy : D.dist y c < tol n) (hz : D.dist z c < tol n)
    (hv : |v - q| < tol n) (hw : |w - q| < tol n) :
    |u - w| ≤ (1 / 2 : ℝ) ^ i := by
  have hzy := D.triangle z c y
  rw [D.symm c y] at hzy
  have hvw := abs_sub_le v q w
  rw [abs_sub_comm q w] at hvw
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hin
  unfold tol at hx hy hz hv hw
  linarith only [hu, hx, hy, hz, hv, hw, hpow, hzy, hvw, D.triangle x z y,
    abs_sub_le u v w, D.nonneg x z]

private theorem depth (D : RightPseudometric G) (hk : ℵ₀ ≤ k)
    (hs : V⁻¹ = V) (hV : k ≤ cc (V ^ 6)) (hw : ∀ n, window D V n ∈ 𝓝 (1 : G))
    (hH : ∀ n, #(H n) ≤ k) (hc : ∀ n, window D V n * H n = Set.univ) : Depth D := by
  obtain ⟨a, ha⟩ := separate hk (taskBound hk hH) hs hV (fun t => t.2.1) center
  refine ⟨Mark D V a, window D V, hw, ?_, realize D a hc, ?_⟩
  · rintro _ _ _ ⟨t, _, w, v, hreq, _, i, _, rfl⟩
    exact hreq.1 i
  · rintro _ _ _ _ _ _ ⟨t, rfl, w, v, hreq, ht, j, rfl, rfl⟩
      ⟨s, rfl, w', v', _, hu, l, rfl, rfl⟩ i hit _ h
    have he := ha t s j l _ _ (ht j).1.1 (hu l).1.1 h.1
    subst s
    exact compareLabels D hit (hreq.2 j l) (close D h)
      (close D (ht l).1) (close D (hu l).1) (ht l).2 (hu l).2

theorem attLaw : Ambn.AttLaw := by
  intro G inst top tg hk hatt D
  obtain ⟨O, hO, ho⟩ := hatt
  obtain ⟨V, hv, hs, _, hsub⟩ := symm_pow hO 6
  have hV : K G ≤ cc (V ^ 6) :=
    ho.symm.trans_le (cc_anti (Set.one_mem_pow (mem_of_mem_nhds hv)) hsub)
  have hw (n : ℕ) : window D V n ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hv (dist_nhds D (tol_pos n))
  choose H hsize hc using fun n => cc_min (mem_of_mem_nhds (hw n))
  exact depth D hk hs hV hw (fun n => (hsize n).trans_le (cc_le_K (hw n))) hc

end Ambn.Att
end

section
namespace Ambn.SepD
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

variable {G : Type} [Group G]

private theorem chain {S T : Set G} {x y z : G}
    (h : x * y⁻¹ ∈ S) (k : y * z⁻¹ ∈ T) : x * z⁻¹ ∈ S * T := by
  have a := Set.mul_mem_mul h k
  rwa [← mul_assoc, inv_mul_cancel_right] at a

private theorem reverseDiff {S : Set G} (hs : S⁻¹ = S) {x y : G}
    (h : x * y⁻¹ ∈ S) : y * x⁻¹ ∈ S := by
  have a := Set.inv_mem_inv.mpr h
  rwa [hs, mul_inv_rev, inv_inv] at a

private abbrev Entry (H : Set G) := Σ m : ℕ, (Fin m → H) × (Fin m → ℚ)

variable [TopologicalSpace G] {D : RightPseudometric G} {H V Q : Set G} {E : ℝ}

private theorem translated {m : ℕ} {z : Fin m → G} {v : Fin m → ℝ}
    (h : Req D z v) (a : G) : Req D (fun i => z i * a) v := by
  refine ⟨h.1, fun i j => ?_⟩
  rw [D.rightInvariant]
  exact h.2 i j

-- Choose all correction sets before asking for the separated thick sets.
private theorem prepare (hg : Gap G) (hs : Sep G) (hv : V ∈ 𝓝 (1 : G))
    (hvs : V⁻¹ = V) (hh : #H = cc V) (hc : V * H = Set.univ) :
    ∃ C : Set G, Colors (Entry H) C ∧ ∀ (j : Entry H) (b : G), ∃ c ∈ C,
      ∀ i, (j.2.1 i : G) * b * c * (j.2.1 i : G)⁻¹ ∈ V ^ 2 := by
  let M := max ℵ₀ (#H)
  have hm : ℵ₀ ≤ M := le_max_left _ _
  have hhM : #H ≤ M := le_max_right _ _
  have hmk : M < K G := max_lt hg.1 (hh.trans_lt (hg.2 V hv))
  have hj : #(Entry H) ≤ M := card_codes hm hhM
  choose R _ hR rep using fun j : Entry H =>
    records Set.univ (fun i => (j.2.1 i : G)) hvs hc hm hhM
  let C := ⋃ j, (R j)⁻¹
  have hC : #C ≤ M := card_iUnion_le hm hj (fun j => (R j)⁻¹)
    (fun j => (card_inv (R j)).trans_le (hR j))
  refine ⟨C, hs M hm hmk _ hj C hC, fun j b => ?_⟩
  obtain ⟨r, hr, h⟩ := rep j b (Set.mem_univ _)
  exact ⟨r⁻¹, Set.mem_iUnion.mpr ⟨j, Set.inv_mem_inv.mpr hr⟩, h⟩

private def mark (D : RightPseudometric G) (E : ℝ) (Q C : Set G)
    (A : Entry H → Set G) (x : G) (u : ℝ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → H) (q : Fin m → ℚ) (w : Fin m → G) (v : Fin m → ℝ),
    Req D w v ∧
    (∀ i, w i * (p i : G)⁻¹ ∈ Q ∧ |v i - (q i : ℝ)| < E / 8) ∧
    ∃ i, w i = x ∧ v i = u ∧ x ∈ A ⟨m, p, q⟩ * C

private theorem localize (he : 0 < E) (hc : V * H = Set.univ)
    (hv : V ⊆ Q) (hv3 : V ^ 3 ⊆ Q) (hqs : Q⁻¹ = Q)
    {C : Set G} {A : Entry H → Set G} (ha : ∀ j, Th (A j))
    (rep : ∀ (j : Entry H) (b : G), ∃ c ∈ C,
      ∀ i, (j.2.1 i : G) * b * c * (j.2.1 i : G)⁻¹ ∈ V ^ 2)
    (m : ℕ) (z : Fin m → G) (v : Fin m → ℝ) (h : Req D z v) :
    ∃ a : G, ∀ i, z i * a * (z i)⁻¹ ∈ Q * Q ∧ mark D E Q C A (z i * a) (v i) := by
  classical
  have centers (i : Fin m) : ∃ p : H, z i * (p : G)⁻¹ ∈ V := by
    have hz : z i ∈ V * H := hc.symm ▸ Set.mem_univ (z i)
    obtain ⟨u, hu, p, hp, heq⟩ := Set.mem_mul.mp hz
    exact ⟨⟨p, hp⟩, by rw [← heq, mul_inv_cancel_right]; exact hu⟩
  have labels (i : Fin m) : ∃ q : ℚ, |v i - (q : ℝ)| < E / 8 := by
    obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show v i - E / 8 < v i + E / 8 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose p hp using centers
  choose q hq using labels
  let j : Entry H := ⟨m, p, q⟩
  obtain ⟨b, hb⟩ := ha j (Finset.univ.image z)
  obtain ⟨c, hC, hr⟩ := rep j b
  have near (i : Fin m) : z i * (b * c) * (p i : G)⁻¹ ∈ Q := by
    have hi : (p i : G) * b * c * (p i : G)⁻¹ ∈ V ^ 2 := hr i
    apply hv3
    rw [pow_succ']
    have hmul := Set.mul_mem_mul (hp i) hi
    simp only [← mul_assoc, inv_mul_cancel_right] at hmul ⊢
    exact hmul
  refine ⟨b * c, fun i => ⟨chain (near i) (reverseDiff hqs (hv (hp i))), ?_⟩⟩
  refine ⟨m, p, q, _, v, translated h (b * c), fun k => ⟨near k, hq k⟩, i, rfl, rfl, ?_⟩
  rw [← mul_assoc]
  exact Set.mul_mem_mul (hb _ (Finset.mem_image_of_mem z (Finset.mem_univ i))) hC

private theorem compareLabels {a b c : G} {x y z q : ℝ}
    (hab : |x - y| ≤ D.dist a b) (hac : D.dist a c < E / 4) (hcb : D.dist c b < E / 4)
    (hy : |y - q| < E / 8) (hz : |z - q| < E / 8) : |x - z| ≤ E := by
  have hyz := abs_sub_le y q z
  rw [abs_sub_comm q z] at hyz
  linarith only [D.triangle a c b, hab, hac, hcb, hy, hz, hyz, abs_sub_le x y z,
    D.nonneg a c]

private theorem consistent (hqs : Q⁻¹ = Q) (hq : Q * Q ⊆ {x | D.dist x 1 < E / 4})
    {C W : Set G} {A : Entry H → Set G}
    (sep : ∀ j l, j ≠ l → ∀ x ∈ A j * C, ∀ y ∈ A l * C, x * y⁻¹ ∉ W)
    {x y : G} {u t : ℝ} (hx : mark D E Q C A x u) (hy : mark D E Q C A y t)
    (hw : x * y⁻¹ ∈ W) (hd : D.dist x y < E / 4) : |u - t| ≤ E := by
  obtain ⟨m, p, q, w, v, h, hp, i, rfl, rfl, hx⟩ := hx
  obtain ⟨n, p', q', w', v', _, hp', k, rfl, rfl, hy⟩ := hy
  have heq : (⟨m, p, q⟩ : Entry H) = ⟨n, p', q'⟩ :=
    Classical.byContradiction fun hne => sep _ _ hne _ hx _ hy hw
  cases heq
  have hdist : D.dist (w' k) (w k) < E / 4 := by
    rw [← dist_mul_inv]
    exact hq (chain (hp' k).1 (reverseDiff hqs (hp k).1))
  exact compareLabels (h.2 i k) hd hdist (hp k).2 (hp' k).2

-- T reserves room for two witness displacements and one comparison.
private structure Stage (D : RightPseudometric G) (n : ℕ) where
  O : Set G
  T : Set G
  mem : T ∈ 𝓝 (1 : G)
  sym : T⁻¹ = T
  sub : T ⊆ O
  L : G → ℝ → Prop
  shift : ∀ (m : ℕ) (z : Fin m → G) (v : Fin m → ℝ), Req D z v →
    ∃ a : G, ∀ i, z i * a * (z i)⁻¹ ∈ O ∧ L (z i * a) (v i)
  near : ∀ x y v w, L x v → L y w → x * y⁻¹ ∈ T ^ 3 → |v - w| ≤ (1 / 2 : ℝ) ^ n

private theorem makeStage [IsTopologicalGroup G] (hg : Gap G) (hs : Sep G)
    (D : RightPseudometric G) (n : ℕ) (O : Set G) (ho : O ∈ 𝓝 (1 : G)) :
    ∃ s : Stage D n, s.O = O := by
  let E := (1 / 2 : ℝ) ^ n
  have he : 0 < E := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  have hd := dist_nhds D (div_pos he (by norm_num : (0 : ℝ) < 4))
  obtain ⟨Q, hq, hqs, _, hq2⟩ := symm_pow (Filter.inter_mem ho hd) 2
  rw [sq] at hq2
  obtain ⟨V, hv, hvs, hvq, hv3⟩ := symm_pow hq 3
  obtain ⟨H, hh, hc⟩ := cc_min (mem_of_mem_nhds hv)
  obtain ⟨C, ⟨W, hw, _, A, ha, sep⟩, rep⟩ := prepare hg hs hv hvs hh hc
  obtain ⟨T, ht, hts, hto, ht3⟩ :=
    symm_pow (Filter.inter_mem ho (Filter.inter_mem hw hd)) 3
  refine ⟨⟨O, T, ht, hts, fun _ h => (hto h).1, mark D E Q C A, ?_, ?_⟩, rfl⟩
  · intro m z v h
    obtain ⟨a, h⟩ := localize he hc hvq hv3 hqs ha rep m z v h
    exact ⟨a, fun i => ⟨(hq2 (h i).1).1, (h i).2⟩⟩
  · intro x y u t hx hy h
    obtain ⟨hw', hd'⟩ := (ht3 h).2
    apply consistent hqs (fun _ h => (hq2 h).2) sep hx hy hw'
    rw [← dist_mul_inv]
    exact hd'

private theorem stages [IsTopologicalGroup G] (hg : Gap G) (hs : Sep G)
    (D : RightPseudometric G) :
    ∃ s : ∀ n, Stage D n, ∀ n, (s (n + 1)).O * (s (n + 1)).O ⊆ (s n).T := by
  have nextStage (n : ℕ) (t : Stage D n) :
      ∃ t' : Stage D (n + 1), t'.O * t'.O ⊆ t.T := by
    obtain ⟨O, ho, _, _, ho2⟩ := symm_pow t.mem 2
    obtain ⟨t', he⟩ := makeStage hg hs D (n + 1) O ho
    exact ⟨t', by rw [he, ← sq]; exact ho2⟩
  obtain ⟨t, _⟩ := makeStage hg hs D 0 Set.univ Filter.univ_mem
  let s : ∀ n, Stage D n := Nat.rec (motive := fun n => Stage D n) t
    (fun n a => (nextStage n a).choose)
  exact ⟨s, fun n => (nextStage n (s n)).choose_spec⟩

-- At depth N an extra factor in T_N may still precede every old difference.
private def Site (s : ∀ n, Stage D n) (N : ℕ) (x : G) (v : ℝ) : Prop :=
  |v| ≤ 1 ∧ ∀ n, n ≤ N → ∃ y, (s n).L y v ∧
    ∀ t ∈ (s N).T, t * (x * y⁻¹) ∈ (s n).T

private theorem realize (s : ∀ n, Stage D n)
    (hs : ∀ n, (s (n + 1)).O * (s (n + 1)).O ⊆ (s n).T)
    {m : ℕ} (z : Fin m → G) (v : Fin m → ℝ) (hv : Req D z v) (N : ℕ) :
    ∃ a : G, ∀ i, Site s N (z i * a) (v i) := by
  induction N with
  | zero =>
    obtain ⟨a, ha⟩ := (s 0).shift m z v hv
    refine ⟨a, fun i => ⟨hv.1 i, ?_⟩⟩
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact ⟨_, (ha i).2, fun t ht => by rwa [mul_inv_cancel, mul_one]⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := (s (N + 1)).shift m _ v (translated hv a)
    refine ⟨a * b, fun i => ?_⟩
    rw [← mul_assoc]
    refine ⟨hv.1 i, ?_⟩
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact ⟨_, (hb i).2, fun t ht => by rwa [mul_inv_cancel, mul_one]⟩
    obtain ⟨y, hy, hd⟩ := (ha i).2 n (Nat.le_of_lt_succ hlt)
    refine ⟨y, hy, fun t ht => ?_⟩
    have h := hd _ (hs N (Set.mul_mem_mul ((s (N + 1)).sub ht) (hb i).1))
    rw [mul_assoc t, ← mul_assoc _ (z i * a) y⁻¹, inv_mul_cancel_right] at h
    exact h

private theorem nearby (s : ∀ n, Stage D n) (N M : ℕ) (x y : G) (v w : ℝ)
    (p : Site s N x v) (q : Site s M y w) (i : ℕ) (hi : i ≤ N) (hj : i ≤ M)
    (h : x * y⁻¹ ∈ (s i).T) : |v - w| ≤ (1 / 2 : ℝ) ^ i := by
  obtain ⟨u, hu, hd⟩ := p.2 i hi
  obtain ⟨t, ht, he⟩ := q.2 i hj
  have hx := hd 1 (mem_of_mem_nhds (s N).mem)
  have hy := he 1 (mem_of_mem_nhds (s M).mem)
  rw [one_mul] at hx hy
  apply (s i).near u t v w hu ht
  rw [pow_succ, sq]
  exact chain (chain (reverseDiff (s i).sym hx) h) hy

theorem sepLaw : Ambn.SepLaw := by
  intro G _ _ _ hg hs D
  obtain ⟨s, h⟩ := stages hg hs D
  exact ⟨Site s, fun i => (s i).T, fun i => (s i).mem, fun _ _ _ p => p.1,
    fun n _ z v hv => realize s h z v hv n, nearby s⟩

end Ambn.SepD
end

section
namespace Ambn.Place

open Cardinal Pointwise

variable {G I : Type} {lam : Cardinal.{0}}

/-- Each earlier task contributes only finitely many sites, even if there are
many tuples compatible with its centres. -/
private theorem selectLists {α : Type} (hl : ℵ₀ ≤ lam) (ha : #α ≤ lam)
    (sites : α → Finset G → Set G) (hf : ∀ x s, (sites x s).Finite)
    (test : α → Set G → Finset G → Prop)
    (step : ∀ x (H : Set G), #H < lam → ∃ s, test x H s) :
    ∃ (T : α → Finset G) (H : α → Set G), (∀ x, test x (H x) (T x)) ∧
      ∀ x y, x = y ∨ sites x (T x) ⊆ H y ∨ sites y (T y) ⊆ H x := by
  obtain ⟨r, hr, hlt, pick⟩ := ordered_choice (Y := Finset G) hl ha
  let past (x : α) (b : {y // r y x} → Finset G) :=
    ⋃ y : {y // r y x}, sites y.val (b y)
  have get (x : α) (b : {y // r y x} → Finset G) : ∃ s, test x (past x b) s :=
    step x _ (card_iUnion_finite_lt hl (hlt x) _ (fun y => hf y.val (b y)))
  obtain ⟨T, good⟩ := pick (fun x b s => test x (past x b) s) get
  let H (x : α) := past x (fun y => T y.val)
  have inc (x y : α) (h : r x y) : sites x (T x) ⊆ H y :=
    Set.subset_iUnion (fun z : {z // r z y} => sites z.val (T z.val)) ⟨x, h⟩
  refine ⟨T, H, good, ?_⟩
  intro x y
  rcases trichotomous_of r x y with h | h | h
  · exact .inr (.inl (inc x y h))
  · exact .inl h
  · exact .inr (.inr (inc y x h))

variable [Group G] {C W X P : Set G}

private abbrev Task (I : Type) (P : Set G) := I × (Σ m : ℕ, Fin m → P)

private def sites (d : Task I P) (s : Finset G) : Set G :=
  Set.range fun a : Fin d.2.1 × ↥s => (d.2.2 a.1 : G) * a.2.val

private def shifts (C W X : Set G) (d : Task I P) (H : Set G) (T : Finset G) : Prop :=
  ∀ z : Fin d.2.1 → G, (∀ i, z i * (d.2.2 i : G)⁻¹ ∈ X) →
    ∃ t ∈ T, ∀ i, z i * t ∉ W * X * (H * C * C⁻¹)

/-- Accept points individually. The test guarantees that all the points
of any requested tuple can pass this filter with the same shift. -/
private def accept (C W X : Set G) (T : Task I P → Finset G)
    (H : Task I P → Set G) (j : I) : Set G :=
  {x | ∃ d : Task I P, d.1 = j ∧ x ∈ X * sites d (T d) ∧ x ∉ W * X * (H d * C * C⁻¹)}

variable {T : Task I P → Finset G} {H : Task I P → Set G}

private theorem thick (cover : Th (X * P)) (good : ∀ d, shifts C W X d (H d) (T d))
    (j : I) : Th (accept C W X T H j) := by
  classical
  intro F
  obtain ⟨b, hb⟩ := cover F
  let e := Fintype.equivFin ↥F
  let z (i : Fin (Fintype.card ↥F)) := (e.symm i : G) * b
  have centers (i) : ∃ p : P, z i * (p : G)⁻¹ ∈ X := by
    obtain ⟨u, hu, p, hp, he⟩ := Set.mem_mul.mp (hb _ (e.symm i).property)
    refine ⟨⟨p, hp⟩, ?_⟩
    change (e.symm i : G) * b * p⁻¹ ∈ X
    rwa [← he, mul_inv_cancel_right]
  choose p hp using centers
  let d : Task I P := (j, ⟨Fintype.card ↥F, p⟩)
  obtain ⟨t, ht, hfar⟩ := good d z hp
  refine ⟨b * t, ?_⟩
  intro x hx
  let i := e ⟨x, hx⟩
  have hz : z i = x * b := by simp only [z, i, Equiv.symm_apply_apply]
  rw [← mul_assoc, ← hz]
  refine ⟨d, rfl, ?_, hfar i⟩
  have hsite : (p i : G) * t ∈ sites d (T d) := ⟨⟨i, t, ht⟩, rfl⟩
  simpa only [← mul_assoc, inv_mul_cancel_right] using Set.mul_mem_mul (hp i) hsite

private theorem avoid {B : Set G} {x y c d : G}
    (hx : x ∉ W * X * (B * C * C⁻¹)) (hy : y ∈ X * B) (hc : c ∈ C) (hd : d ∈ C) :
    x * c * (y * d)⁻¹ ∉ W := by
  intro hw
  have h := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hw hy) hd)
    (Set.inv_mem_inv.mpr hc)
  rw [mul_assoc _ y d, inv_mul_cancel_right, mul_inv_cancel_right,
    ← mul_assoc W X B, mul_assoc (W * X) B C, mul_assoc (W * X) (B * C) C⁻¹] at h
  exact hx h

private theorem consistent (hs : W⁻¹ = W)
    (order : ∀ a b, a = b ∨ sites a (T a) ⊆ H b ∨ sites b (T b) ⊆ H a)
    (j l : I) (hne : j ≠ l) :
    ∀ x ∈ accept C W X T H j * C, ∀ y ∈ accept C W X T H l * C, x * y⁻¹ ∉ W := by
  intro x hx y hy
  obtain ⟨u, ⟨a, ha, hu, hfar⟩, c, hc, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨v, ⟨b, hb, hv, hfar'⟩, d, hd, rfl⟩ := Set.mem_mul.mp hy
  rcases order a b with eq | inc | inc
  · exact (hne (ha.symm.trans ((congrArg Prod.fst eq).trans hb))).elim
  · intro hw
    have hinv := Set.inv_mem_inv.mpr hw
    rw [hs, mul_inv_rev, inv_inv] at hinv
    exact avoid hfar' (Set.mul_subset_mul_left inc hu) hd hc hinv
  · exact avoid hfar (Set.mul_subset_mul_left inc hv) hc hd

theorem placeLaw : Ambn.PlaceLaw := by
  intro G _ _ _ I C W X P M lam hM hMl hI hC hW hs hP cover tests
  have hl := hM.trans hMl.le
  have ht : #(Task I P) ≤ lam := by
    unfold Task
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hl (hI.trans hMl.le) (card_tuples hl hP)
  have step (d : Task I P) (B : Set G) (hB : #B < lam) :
      ∃ s, shifts C W X d B s := by
    have hc := hC.trans_lt hMl
    have hi : #(C⁻¹ : Set G) < lam := by rwa [card_inv]
    have small := card_mul_lt hl (card_mul_lt hl hB hc) hi
    exact tests _ small d.2.1 (fun i => d.2.2 i) (fun i => (d.2.2 i).property)
  obtain ⟨T, H, good, order⟩ := selectLists hl ht sites
    (fun _ _ => Set.finite_range _) (shifts C W X) step
  exact ⟨W, hW, hs, accept C W X T H, thick cover good, consistent hs order⟩

end Ambn.Place
end

section
namespace Ambn
open Cardinal Topology Pointwise OMA.S_arxiv_2606_06000

section
variable {G : Type} [Group G] (N : Subgroup G) [N.Normal]

private theorem el_inv_mem {D : Set G} (hs : D⁻¹ = D) {x : G} (hx : x ∈ D) : x⁻¹ ∈ D :=
  Set.mem_inv.mp (show x ∈ D⁻¹ from hs.symm ▸ hx)

private theorem el_symm {D : Set G} (h : ∀ x ∈ D, x⁻¹ ∈ D) : D⁻¹ = D := by
  rw [Set.inv_eq_self_iff_inv_subset]
  intro x hx
  simpa only [inv_inv] using h x⁻¹ (Set.mem_inv.mp hx)

private theorem el_meet {A : Set N} {F : Finset G} {x : N} :
    x ∈ meetConj N A F ↔ ∀ g ∈ F, MulAut.conjNormal g x ∈ A := by
  constructor
  · intro hx g hg
    obtain ⟨a, ha, he⟩ := hx g hg
    exact (show a = MulAut.conjNormal g x from Subtype.ext he) ▸ ha
  · exact fun h g hg => ⟨_, h g hg, MulAut.conjNormal_apply g x⟩

/- Conjugates by a finite set (6.1 of the paper proof). -/
theorem one_mem_meetConj {A : Set N} (h : (1 : N) ∈ A) (F : Finset G) : (1 : N) ∈ meetConj N A F := by
  refine (el_meet N).2 fun g _ => ?_
  rw [map_one]
  exact h

theorem meetConj_inv {A : Set N} (h : A⁻¹ = A) (F : Finset G) : (meetConj N A F)⁻¹ = meetConj N A F := by
  refine el_symm fun x hx => (el_meet N).2 fun g hg => ?_
  rw [map_inv]
  exact el_inv_mem h ((el_meet N).1 hx g hg)

theorem meetConj_inner {A : Set N} (h : InnerInv N A) (F : Finset G) : InnerInv N (meetConj N A F) := by
  intro n x hx
  refine (el_meet N).2 fun g hg => ?_
  rw [map_mul, map_mul, map_inv]
  exact h _ _ ((el_meet N).1 hx g hg)

theorem tu_meetConj_le {A : Set N} (h : (1 : N) ∈ A) {F : Finset G} (hF : F.Nonempty) :
    tu (meetConj N A F) ≤ theta N A := by
  unfold theta
  refine le_ciSup (f := fun L : {L : Finset G // L.Nonempty} =>
    tu (meetConj N A L.val)) ?_ ⟨F, hF⟩
  refine ⟨#N, ?_⟩
  rintro _ ⟨L, rfl⟩
  have hL := one_mem_meetConj N h L.val
  exact (tu_le_cc hL).trans (cc_le_card hL)

theorem theta_meetConj_le {A : Set N} (h : (1 : N) ∈ A) {F : Finset G} (hF : F.Nonempty) :
    theta N (meetConj N A F) ≤ theta N A := by
  classical
  let _ : Nonempty {L : Finset G // L.Nonempty} := ⟨⟨F, hF⟩⟩
  refine ciSup_le fun L => ?_
  let P := (F ×ˢ L.val).image (fun z => z.1 * z.2)
  have hp : ∀ f ∈ F, ∀ l ∈ L.val, f * l ∈ P := fun f hf l hl =>
    Finset.mem_image.mpr ⟨(f, l), Finset.mem_product.mpr ⟨hf, hl⟩, rfl⟩
  obtain ⟨f, hf⟩ := hF
  obtain ⟨l, hl⟩ := L.property
  have hP : P.Nonempty := ⟨_, hp f hf l hl⟩
  refine (tu_anti (one_mem_meetConj N h P) ?_).trans (tu_meetConj_le N h hP)
  intro x hx
  refine (el_meet N).2 fun b hb => (el_meet N).2 fun a ha => ?_
  have ht := (el_meet N).1 hx (a * b) (hp a ha b hb)
  rwa [map_mul, MulAut.mul_apply] at ht

theorem theta_anti {A B : Set N} (h : (1 : N) ∈ A) (hs : A ⊆ B) : theta N B ≤ theta N A := by
  let _ : Nonempty {L : Finset G // L.Nonempty} := ⟨⟨{1}, Finset.singleton_nonempty _⟩⟩
  refine ciSup_le fun L => ?_
  refine (tu_anti (one_mem_meetConj N h L.val) ?_).trans (tu_meetConj_le N h L.property)
  exact fun _ hx => (el_meet N).2 fun g hg => hs ((el_meet N).1 hx g hg)

variable [TopologicalSpace G]

/-- Eligible relative neighbourhoods for `U` (7.2 of the paper proof). -/
def Elig (U : Set G) (A : Set N) : Prop :=
  A ∈ 𝓝 (1 : N) ∧ A⁻¹ = A ∧ InnerInv N A ∧ ∃ L ∈ 𝓝 (1 : G), L⁻¹ = L ∧ L * ambient N A * L ⊆ U

variable [IsTopologicalGroup G]

theorem meetConj_nhds {A : Set N} (h : A ∈ 𝓝 (1 : N)) (F : Finset G) : meetConj N A F ∈ 𝓝 (1 : N) := by
  obtain ⟨V, hV, hVA⟩ := (trace_iff N A).1 h
  refine (trace_iff N _).2 ⟨⋂ g ∈ F, {x | g * x * g⁻¹ ∈ V}, ?_, ?_⟩
  · exact (Filter.biInter_finset_mem F).2 fun g _ => conj_nhds hV g
  · intro x hx
    refine (el_meet N).2 fun g hg => hVA _ ?_
    exact Set.mem_iInter₂.mp hx g hg

private theorem el_small (hN : SIN N) {J : Set G} (hJ : J ∈ 𝓝 (1 : G)) :
    ∃ S ∈ 𝓝 (1 : N), S⁻¹ = S ∧ InnerInv N S ∧ ∀ x ∈ S, (x : G) ∈ J := by
  have ht : {x : N | (x : G) ∈ J} ∈ 𝓝 (1 : N) :=
    (trace_iff N _).2 ⟨J, hJ, fun _ hx => hx⟩
  obtain ⟨D, hD, hs, hi⟩ := hN _ ht
  refine ⟨D ∩ D⁻¹, Filter.inter_mem hD (inv_mem_nhds_one N hD), ?_, ?_, fun _ hx => hs hx.1⟩
  · rw [Set.inter_inv, inv_inv, Set.inter_comm]
  · intro n x hx
    refine ⟨hi n x hx.1, Set.mem_inv.mpr ?_⟩
    rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
    exact hi n x⁻¹ (Set.mem_inv.mp hx.2)

theorem elig_exists (hN : SIN N) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : ∃ A : Set N, Elig N U A := by
  obtain ⟨J, hJ, hj, -, h3⟩ := symm_pow hU 3
  obtain ⟨S, hS, hs, hi, hSJ⟩ := el_small N hN hJ
  refine ⟨S, hS, hs, hi, J, hJ, hj, ?_⟩
  rw [pow_succ, sq] at h3
  rintro _ ⟨_, ⟨j, h, _, ⟨x, hx, rfl⟩, rfl⟩, k, hk, rfl⟩
  exact h3 (Set.mul_mem_mul (Set.mul_mem_mul h (hSJ x hx)) hk)

omit [N.Normal] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem el_inner_mul {S T : Set N} (hs : InnerInv N S) (ht : InnerInv N T) :
    InnerInv N (S * T) := by
  rintro n _ ⟨s, h, t, k, rfl⟩
  rw [← MulAut.conj_apply, map_mul]
  exact Set.mul_mem_mul (hs n s h) (ht n t k)

private def el_orbit (W : Set G) (A : Set N) : Set N :=
  {x | ∃ w ∈ W, ∃ a ∈ A, MulAut.conjNormal w a = x}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem el_orbit_inner {W : Set G} {A : Set N} (hi : InnerInv N A) :
    InnerInv N (el_orbit N W A) := by
  rintro n _ ⟨w, hw, a, ha, rfl⟩
  let e : MulAut N := MulAut.conjNormal w
  refine ⟨w, hw, _, hi (e.symm n) a ha, ?_⟩
  change e (e.symm n * a * (e.symm n)⁻¹) = n * e a * n⁻¹
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem el_fit {A S : Set N} {J L W : Set G} (h3 : J ^ 3 ⊆ L) (hw : W⁻¹ = W)
    (hwj : W ⊆ J) (hsj : ∀ x ∈ S, (x : G) ∈ J) :
    J * ambient N (S * el_orbit N W A * S) * J ⊆ L * ambient N A * L := by
  rw [pow_succ, sq] at h3
  rintro _ ⟨_, ⟨j, hj, _, ⟨_, ⟨_, ⟨s, hs, _, ⟨w, h, a, ha, rfl⟩, rfl⟩, t, ht, rfl⟩,
    rfl⟩, rfl⟩, k, hk, rfl⟩
  have hl := h3 (Set.mul_mem_mul (Set.mul_mem_mul hj (hsj s hs)) (hwj h))
  have hr := h3 (Set.mul_mem_mul (Set.mul_mem_mul (hwj (el_inv_mem hw h)) (hsj t ht)) hk)
  refine ⟨_, ⟨_, hl, _, ⟨a, ha, rfl⟩, rfl⟩, _, hr, ?_⟩
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem el_absorb {A S : Set N} {W : Set G} (hs : (1 : N) ∈ S)
    (h2 : ∀ s : N, (s : G) ∈ W ^ 2 → s ∈ S) :
    (W * ambient N A * W) ∩ (N : Set G) ⊆ ambient N (S * el_orbit N W A * S) := by
  rintro _ ⟨⟨_, ⟨w, hw, _, ⟨a, ha, rfl⟩, rfl⟩, v, hv, rfl⟩, hx⟩
  let c : N := MulAut.conjNormal w a
  let s : N := c⁻¹ * ⟨w * (a : G) * v, hx⟩
  have he : (c : G) * (s : G) = w * (a : G) * v :=
    congrArg (fun x : N => (x : G)) (mul_inv_cancel_left c (⟨_, hx⟩ : N))
  have hws : (s : G) = w * v := by
    apply mul_left_cancel (a := (c : G))
    rw [he, ← mul_assoc (c : G), show (c : G) = w * (a : G) * w⁻¹ from rfl, inv_mul_cancel_right]
  have hc : c ∈ el_orbit N W A := ⟨w, hw, a, ha, rfl⟩
  have hcs : c ∈ S * el_orbit N W A := ⟨1, hs, c, hc, one_mul _⟩
  refine ⟨c * s, Set.mul_mem_mul hcs (h2 s ?_), he⟩
  rw [hws, sq]
  exact Set.mul_mem_mul hw hv

theorem elig_step (hN : SIN N) {U : Set G} {A : Set N} (h : Elig N U A) :
    ∃ (B : Set N) (W : Set G), Elig N U B ∧ W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W ∧ A ⊆ B ∧
      (W * ambient N A * W) ∩ (N : Set G) ⊆ ambient N B := by
  obtain ⟨hA, ha, hi, L, hL, -, hl⟩ := h
  obtain ⟨J, hJ, hj, -, h3⟩ := symm_pow hL 3
  obtain ⟨S, hS, hs, hsi, hsj⟩ := el_small N hN hJ
  obtain ⟨V, hV, hv⟩ := (trace_iff N S).1 hS
  obtain ⟨W, hW, hw, hsub, h2⟩ := symm_pow (Filter.inter_mem hJ hV) 2
  have hs1 := mem_of_mem_nhds hS
  have hw1 := mem_of_mem_nhds hW
  let C := el_orbit N W A
  have hC : C⁻¹ = C := by
    apply el_symm
    rintro _ ⟨w, h, a, h', rfl⟩
    exact ⟨w, h, a⁻¹, el_inv_mem ha h', map_inv _ _⟩
  have hsubA : A ⊆ S * C * S := by
    intro a h
    have hac : a ∈ C := ⟨1, hw1, a, h, by rw [map_one]; rfl⟩
    exact ⟨a, ⟨1, hs1, a, hac, one_mul _⟩, 1, hs1, mul_one _⟩
  refine ⟨S * C * S, W, ⟨Filter.mem_of_superset hA hsubA, ?_, ?_, J, hJ, hj, ?_⟩,
    hW, hw, hsubA, el_absorb N hs1 (fun s h => hv s (h2 h).2)⟩
  · rw [mul_inv_rev, mul_inv_rev, hs, hC, mul_assoc]
  · exact el_inner_mul N (el_inner_mul N hsi (el_orbit_inner N hi)) hsi
  · exact (el_fit N h3 hw (fun _ h => (hsub h).1) hsj).trans hl

omit [N.Normal] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem el_pairs {A P : Set N} (hs : A⁻¹ = A) (hi : InnerInv N A)
    (ht : Th (A * P)) (x : N) : x ∈ A * A * (P * P⁻¹) := by
  classical
  obtain ⟨b, hb⟩ := ht {x, 1}
  obtain ⟨a, ha, p, hp, he⟩ := Set.mem_mul.mp (hb x (Finset.mem_insert_self _ _))
  have hb1 := hb 1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [one_mul] at hb1
  obtain ⟨a', ha', q, hq, he'⟩ := Set.mem_mul.mp hb1
  let d := p * q⁻¹
  have hd : d ∈ P * P⁻¹ := Set.mul_mem_mul hp (Set.inv_mem_inv.mpr hq)
  refine Set.mem_mul.mpr ⟨_, Set.mul_mem_mul ha (hi d _ (el_inv_mem hs ha')), d, hd, ?_⟩
  rw [mul_assoc a, inv_mul_cancel_right, ← mul_assoc, show d = p * q⁻¹ from rfl,
    ← mul_assoc, he, mul_assoc (x * b), ← mul_inv_rev, he', mul_inv_cancel_right]

/-- 7.1 of the paper proof. -/
theorem elig_large {M : Cardinal.{0}} (hM : ℵ₀ ≤ M) (hO : Over N M) {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (hUs : U⁻¹ = U) (hc : M < cc (U ^ 3)) {A : Set N} (h : Elig N U A) : M < tu A := by
  obtain ⟨hA, hs, hi, L, hL, -, hl⟩ := h
  have h1 := mem_of_mem_nhds hL
  have hAU : ∀ a ∈ A, (a : G) ∈ U := by
    intro a ha
    have ham : (a : G) ∈ ambient N A := ⟨a, ha, rfl⟩
    simpa only [one_mul, mul_one] using hl (Set.mul_mem_mul (Set.mul_mem_mul h1 ham) h1)
  apply lt_of_not_ge
  intro hu
  obtain ⟨P, hp, ht⟩ := tu_min (mem_of_mem_nhds hA)
  obtain ⟨R, hr, hcov⟩ := hO U hU
  have hp' := hp.le.trans hu
  have hd : #(P * P⁻¹ : Set N) ≤ M :=
    card_mul_le hM hp' ((card_inv P).le.trans hp')
  have hd' : #(ambient N (P * P⁻¹)) ≤ M := mk_image_le.trans hd
  apply hc.not_ge
  refine (cc_le ?_).trans (card_mul_le hM hd' hr)
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : x ∈ U * R * (N : Set G) := hcov.symm ▸ Set.mem_univ x
  obtain ⟨_, ⟨u, hu', r, hr', rfl⟩, n, hn, rfl⟩ := hx
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hdp, he⟩ :=
    el_pairs N hs hi ht (MulAut.conjNormal r (⟨n, hn⟩ : N))
  have he' : (a : G) * (b : G) * (d : G) = r * n * r⁻¹ := congrArg Subtype.val he
  rw [pow_succ, sq]
  have h3 := Set.mul_mem_mul (Set.mul_mem_mul hu' (hAU a ha)) (hAU b hb)
  have hdm : (d : G) ∈ ambient N (P * P⁻¹) := ⟨d, hdp, rfl⟩
  refine Set.mem_mul.mpr ⟨_, h3, _, Set.mul_mem_mul hdm hr', ?_⟩
  change u * (a : G) * (b : G) * ((d : G) * r) = u * r * n
  rw [← mul_assoc, mul_assoc u (a : G), mul_assoc u, he', mul_assoc u,
    inv_mul_cancel_right, ← mul_assoc]

end
end Ambn
end

section
namespace Ambn.Est1
open Cardinal Topology Pointwise

variable {G : Type} [Group G] {N : Subgroup G} {A : Set N}

/-- The same ambient cover bounds all finite conjugation tests. -/
private theorem cover_meet [hn : N.Normal] {V P : Set G} {k : Cardinal.{0}}
    (hs : V⁻¹ = V) (hc : V * P = Set.univ) (hk : ℵ₀ ≤ k) (hp : #P ≤ k)
    (hA : ∀ x : N, (x : G) ∈ V ^ 2 → x ∈ A) (F : Finset G) :
    cc (meetConj N A F) ≤ k := by
  let e := Fintype.equivFin ↥F
  let p (i : Fin (Fintype.card ↥F)) : G := e.symm i
  obtain ⟨R, hRN, hR, hrec⟩ := records (N : Set G) p hs hc hk hp
  let S : Set N := (fun x : N => (x : G)) ⁻¹' R
  have hS : #S ≤ #R := mk_preimage_of_injective _ _ Subtype.val_injective
  suffices meetConj N A F * S = Set.univ from (cc_le this).trans (hS.trans hR)
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨q, hq, hdiff⟩ := hrec b b.property
  let r : N := ⟨q, hRN hq⟩
  refine Set.mem_mul.mpr ⟨b * r⁻¹, ?_, r, hq, inv_mul_cancel_right b r⟩
  intro g hg
  let y : N := ⟨g * ((b * r⁻¹ : N) : G) * g⁻¹,
    hn.conj_mem _ (b * r⁻¹).property g⟩
  refine ⟨y, hA y ?_, rfl⟩
  have he : p (e ⟨g, hg⟩) = g := congrArg Subtype.val (e.symm_apply_apply ⟨g, hg⟩)
  have hd := hdiff (e ⟨g, hg⟩)
  rw [he, mul_assoc g (b : G)] at hd
  exact hd

theorem thetaLaw : ThetaLaw := by
  intro G _ _ _ N _ A hgap hA
  obtain ⟨U, hU, htrace⟩ := (trace_iff N A).mp hA
  obtain ⟨V, hV, hs, _, hsq⟩ := symm_pow hU 2
  obtain ⟨P, hp, hc⟩ := cc_min (mem_of_mem_nhds hV)
  refine lt_of_le_of_lt ?_ (max_lt hgap.1 (hgap.2 V hV))
  unfold theta
  apply ciSup_le'
  intro F
  have h1 := one_mem_meetConj N (mem_of_mem_nhds hA) F.val
  exact (tu_le_cc h1).trans (cover_meet hs hc (le_max_left _ _)
    (hp.trans_le (le_max_right _ _)) (fun x hx => htrace x (hsq hx)) F.val)

/-- Move the subgroup factor across its chosen center. -/
private theorem place {V R : Set G} {Q : Set N} {L : Finset G}
    {v g : G} {j t : N} (hv : v ∈ V) (hg : g ∈ R) (hl : g ∈ L)
    (ht : j * t ∈ meetConj N A L * Q) :
    v * g * (j : G) * (t : G) ∈ V * ambient N A * (R * ambient N Q) := by
  obtain ⟨a, ha, q, hq, he⟩ := Set.mem_mul.mp ht
  refine Set.mem_mul.mpr ⟨_, Set.mul_mem_mul hv (ha g hl), _,
    Set.mul_mem_mul hg (show (q : G) ∈ ambient N Q from ⟨q, hq, rfl⟩), ?_⟩
  rw [mul_assoc (v * g) (j : G), ← Subgroup.coe_mul, ← he, Subgroup.coe_mul]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem upperLaw : UpperLaw := by
  classical
  intro G _ N _ A V R lam hi hA hcov hR hθ
  -- Padding by 1 lets us include the empty test in the same family.
  let L (s : Finset R) : Finset G := insert 1 (s.image (fun g : R => (g : G)))
  have centers (s : Finset R) : ∃ Q : Set N, #Q ≤ lam ∧ Th (meetConj N A (L s) * Q) := by
    have hL : (L s).Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    obtain ⟨Q, hQ, ht⟩ := tu_min (one_mem_meetConj N hA (L s))
    exact ⟨Q, hQ.trans_le ((tu_meetConj_le N hA hL).trans hθ), ht⟩
  choose Q hQ ht using centers
  let P (s : Finset R) := R * ambient N (Q s)
  refine ⟨⋃ s, P s, card_iUnion_le hi (card_finset hi hR) P ?_, ?_⟩
  · intro s
    apply card_mul_le hi hR
    unfold ambient
    exact mk_image_le.trans (hQ s)
  have decomp (x : G) : ∃ v : V, ∃ g : R, ∃ j : N, (v : G) * (g : G) * (j : G) = x := by
    have hx : x ∈ V * R * (N : Set G) := hcov.symm ▸ Set.mem_univ x
    obtain ⟨y, hy, j, hj, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨v, hv, g, hg, rfl⟩ := Set.mem_mul.mp hy
    exact ⟨⟨v, hv⟩, ⟨g, hg⟩, ⟨j, hj⟩, rfl⟩
  choose v g j he using decomp
  intro F
  let s := F.image g
  obtain ⟨t, hts⟩ := ht s (F.image j)
  refine ⟨(t : G), fun x hx => ?_⟩
  have hl : (g x : G) ∈ L s :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem g hx))
  have hm := place (v x).property (g x).property hl (hts (j x) (Finset.mem_image_of_mem j hx))
  rw [he x] at hm
  exact Set.mul_subset_mul (Set.Subset.refl _) (Set.subset_iUnion P s) hm

end Ambn.Est1
end

section
namespace Ambn.Est2

open Cardinal Pointwise

variable {G : Type} [Group G]

-- Section 5.1, with the right shifts written on the test points.
private theorem finite_translates {I : Type} (D : I → Set G)
    (hD : ∀ i (Q : Finset G), ¬ Th ((Q : Set G) * D i)) (L : Finset I) :
    ∃ F : Finset G, ∀ b : I → G, ∃ x ∈ F, ∀ i ∈ L, x * b i ∉ D i := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨{1}, fun _ => ⟨1, Finset.mem_singleton_self _, fun i hi =>
      (Finset.notMem_empty i hi).elim⟩⟩
  | @insert i L _ ih =>
    obtain ⟨F, hF⟩ := ih
    let Q := F.image (fun x => x⁻¹)
    obtain ⟨T, hT⟩ := not_forall.mp (hD i Q)
    refine ⟨F.biUnion (fun x => T.image (fun t => x * t)), fun b => ?_⟩
    have ht : ∃ t ∈ T, t * b i ∉ (Q : Set G) * D i := by
      by_contra h
      exact hT ⟨b i, fun t ht => Classical.byContradiction fun hn => h ⟨t, ht, hn⟩⟩
    obtain ⟨t, htT, htD⟩ := ht
    obtain ⟨x, hx, hxD⟩ := hF (fun j => t * b j)
    refine ⟨x * t, Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ htT⟩, ?_⟩
    intro j hj
    rw [mul_assoc]
    rcases Finset.mem_insert.mp hj with rfl | h
    · intro hhit
      exact htD ⟨x⁻¹, Finset.mem_image_of_mem _ hx, _, hhit, inv_mul_cancel_left _ _⟩
    · exact hxD j h

-- Transport a thick witness through the conjugation automorphism.
private theorem th_image (e : MulAut G) {U : Set G} (h : Th U) : Th (e '' U) := by
  classical
  intro F
  obtain ⟨a, ha⟩ := h (F.image e.symm)
  refine ⟨e a, fun x hx => ⟨_, ha _ (Finset.mem_image_of_mem e.symm hx), ?_⟩⟩
  rw [map_mul, e.apply_symm_apply]

variable {N : Subgroup G} {A B : Set N} {V S : Set G} {lam : Cardinal.{0}}

-- Move the whole finite cover into N's original coordinates before bounding tu.
private theorem escape (hi : ℵ₀ ≤ lam) (hB : InnerInv N B) (htu : lam ≤ tu B)
    (e : MulAut N) {R : Set N} (hR : #R < lam) (Q : Finset N) :
    ¬ Th ((Q : Set N) * (e ⁻¹' (R * B))) := by
  intro h
  have hQ : #(e '' (Q : Set N)) < lam :=
    mk_image_le.trans_lt ((lt_aleph0_of_finite (Q : Set N)).trans_le hi)
  apply (card_mul_lt hi hQ hR).not_ge
  apply htu.trans
  apply tu_le
  apply (th_image e h).mono
  rintro _ ⟨_, ⟨q, hq, x, hx, rfl⟩, rfl⟩
  obtain ⟨r, hr, b, hb, he⟩ := Set.mem_mul.mp (Set.mem_preimage.mp hx)
  refine ⟨_, hB (e q * r) b hb, e q * r,
    Set.mul_mem_mul (Set.mem_image_of_mem e hq) hr, ?_⟩
  dsimp only
  rw [inv_mul_cancel_right, map_mul, ← he, mul_assoc]

variable [N.Normal]

-- Only s and the fixed center p determine the representative in V³ s p⁻¹.
private theorem representatives (N : Subgroup G) (V S : Set G) (p : G) :
    ∃ R : Set N, #R ≤ #S ∧ ∀ s ∈ S,
      (∃ r : N, ∃ w ∈ V ^ 3, (r : G) * p = w * s) →
      ∃ r ∈ R, ∃ w ∈ V ^ 3, (r : G) * p = w * s := by
  classical
  let E (s : G) (r : N) := ∃ w ∈ V ^ 3, (r : G) * p = w * s
  have h : ∀ s : G, ∃ r : N, (∃ y, E s y) → E s r := by
    intro s
    by_cases hs : ∃ y, E s y
    · exact ⟨hs.choose, fun _ => hs.choose_spec⟩
    · exact ⟨1, fun he => (hs he).elim⟩
  choose r hr using h
  exact ⟨r '' S, mk_image_le, fun s hs he =>
    ⟨r s, Set.mem_image_of_mem r hs, hr s he⟩⟩

-- A hit in the coset N p differs from our representative by an element of B.
private theorem row (hV : V⁻¹ = V)
    (htrace : (V ^ 3 * ambient N A * V ^ 3) ∩ (N : Set G) ⊆ ambient N B)
    (S : Set G) (p : G) :
    ∃ R : Set N, #R ≤ #S ∧
      ∀ y : N, (y : G) * p ∈ V ^ 3 * ambient N A * S → y ∈ B * R := by
  obtain ⟨R, hR, rep⟩ := representatives N V S p
  refine ⟨R, hR, fun y hy => ?_⟩
  obtain ⟨_, ⟨w, hw, _, ⟨a, ha, rfl⟩, rfl⟩, s, hs, he⟩ := Set.mem_mul.mp hy
  have hex : ∃ r : N, ∃ u ∈ V ^ 3, (r : G) * p = u * s := by
    refine ⟨MulAut.conjNormal w a⁻¹ * y, w, hw, ?_⟩
    rw [Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv, mul_assoc _ (y : G), ← he]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨r, hr, u, hu, hur⟩ := rep s hs hex
  have hui : u⁻¹ ∈ V ^ 3 := by
    have h := Set.inv_mem_inv.mpr hu
    rwa [← inv_pow, hV] at h
  have hd : ((y * r⁻¹ : N) : G) = w * (a : G) * u⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      _ = ((y : G) * p) * ((r : G) * p)⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      _ = _ := by rw [← he, hur, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  have hm : ((y * r⁻¹ : N) : G) ∈ V ^ 3 * ambient N A * V ^ 3 := by
    rw [hd]
    exact Set.mul_mem_mul (Set.mul_mem_mul hw ⟨a, ha, rfl⟩) hui
  obtain ⟨b, hb, hb'⟩ := htrace ⟨hm, (y * r⁻¹).property⟩
  exact ⟨b, hb, r, hr, by rw [Subtype.ext hb']; exact inv_mul_cancel_right y r⟩

-- Strip the initial V factor. The remaining subgroup coordinate is a π_p(t).
private theorem strip {v p z : G} {a t : N} (hV : V⁻¹ = V)
    (hv : v ∈ V) (hz : v * (a : G) = z * p⁻¹)
    (hit : z * (t : G) ∈ V * (V * ambient N A) * S) :
    ((a * MulAut.conjNormal p t : N) : G) * p ∈ V ^ 3 * ambient N A * S := by
  have hvi : v⁻¹ ∈ V := by
    have h := Set.inv_mem_inv.mpr hv
    rwa [hV] at h
  have h := Set.mul_mem_mul hvi hit
  rw [← mul_assoc V, ← mul_assoc V, ← mul_assoc (V * V), ← pow_two, ← pow_succ] at h
  have he : z = v * (a : G) * p := by rw [hz, inv_mul_cancel_right]
  rw [he, mul_assoc v, mul_assoc v, inv_mul_cancel_left] at h
  rw [Subgroup.coe_mul, MulAut.conjNormal_apply, mul_assoc (a : G), inv_mul_cancel_right,
    ← mul_assoc]
  exact h

theorem lowerLaw : LowerLaw := by
  classical
  intro G inst N normal A B V lam hi _ hsym hB htu hV htrace P S hS m p _
  let e : Fin m → MulAut N := fun i => MulAut.conjNormal (p i)
  choose R hR hrow using fun i => row hV htrace S (p i)
  let D : Fin m → Set N := fun i => e i ⁻¹' ((R i)⁻¹ * B)
  have hD : ∀ i (Q : Finset N), ¬ Th ((Q : Set N) * D i) := by
    intro i
    have hsmall : #((R i)⁻¹ : Set N) < lam := by
      rw [card_inv]
      exact (hR i).trans_lt hS
    exact escape hi hB htu (e i) hsmall
  obtain ⟨F, hF⟩ := finite_translates D hD Finset.univ
  refine ⟨F.image (fun x => ((x⁻¹ : N) : G)), fun z hz => ?_⟩
  have hdec : ∀ i, ∃ (v : G) (a : N), v ∈ V ∧ v * (a : G) = z i * (p i)⁻¹ := by
    intro i
    obtain ⟨v, hv, _, ⟨a, _, rfl⟩, he⟩ := Set.mem_mul.mp (hz i)
    exact ⟨v, a, hv, he⟩
  choose v a hv ha using hdec
  obtain ⟨x, hx, hxD⟩ := hF (fun i => (e i).symm (a i)⁻¹)
  refine ⟨((x⁻¹ : N) : G), Finset.mem_image_of_mem _ hx, fun i hit => ?_⟩
  have hm : a i * e i x⁻¹ ∈ B * R i :=
    hrow i _ (strip hV (hv i) (ha i) hit)
  have hinv := Set.inv_mem_inv.mpr hm
  rw [mul_inv_rev B, hsym, mul_inv_rev, map_inv, inv_inv] at hinv
  apply hxD i (Finset.mem_univ i)
  change e i (x * (e i).symm (a i)⁻¹) ∈ (R i)⁻¹ * B
  rw [map_mul, (e i).apply_symm_apply]
  exact hinv

end Ambn.Est2
end

section
namespace Ambn.Match
open Cardinal Topology Pointwise

variable {G : Type} [Group G] {N : Subgroup G} {A B D : Set N}

private theorem meet_subset {F : Finset G} (hF : (1 : G) ∈ F) :
    meetConj N B F ⊆ B := by
  intro x hx
  have h : (x : G) ∈ ambient N B := by simpa using hx 1 hF
  obtain ⟨y, hy, he⟩ := h
  exact (Subtype.ext he : y = x) ▸ hy

private theorem central_bound (hZ : N ≤ Subgroup.center G) (hB : (1 : N) ∈ B) :
    theta N B ≤ tu B := by
  unfold theta
  refine ciSup_le' fun F => tu_anti hB ?_
  intro x hx g _
  rw [Subgroup.mem_center_iff.mp (hZ x.property) g, mul_inv_cancel_right]
  exact ⟨x, hx, rfl⟩

variable [hNorm : N.Normal]

private theorem tu_le_theta (hB : (1 : N) ∈ B) : tu B ≤ theta N B := by
  have h1 : (1 : G) ∈ ({1} : Finset G) := Finset.mem_singleton_self _
  exact (tu_anti (one_mem_meetConj N hB _) (meet_subset h1)).trans
    (tu_meetConj_le N hB ⟨1, h1⟩)

/-- Only tests containing the identity are needed for the maximum. -/
private theorem interval_bound {M : Cardinal.{0}} (hB : (1 : N) ∈ B) (hM : M ≤ tu B)
    (hfin : (Set.Icc M (theta N B)).Finite) :
    ∃ F : Finset G, F.Nonempty ∧ theta N B ≤ tu (meetConj N B F) := by
  classical
  let S := {k : Cardinal.{0} | ∃ F : Finset G, (1 : G) ∈ F ∧ tu (meetConj N B F) = k}
  have hs : S.Finite := by
    apply hfin.subset
    rintro _ ⟨F, hF, rfl⟩
    exact ⟨hM.trans (tu_anti (one_mem_meetConj N hB F) (meet_subset hF)),
      tu_meetConj_le N hB ⟨1, hF⟩⟩
  have hn : S.Nonempty := ⟨_, {1}, Finset.mem_singleton_self _, rfl⟩
  obtain ⟨_, ⟨F, hF, rfl⟩, hmax⟩ := Set.exists_max_image S id hs hn
  refine ⟨F, ⟨1, hF⟩, ?_⟩
  unfold theta
  refine ciSup_le' fun L => le_trans ?_ (hmax _ ⟨insert 1 L.val, Finset.mem_insert_self _ _, rfl⟩)
  exact tu_anti (one_mem_meetConj N hB (insert 1 L.val))
    fun x hx g hg => hx g (Finset.mem_insert_of_mem hg)

/-- With the cover in W R N order, absorb the final N-factor using
invariance of the whole finite intersection. -/
private theorem cover_conj {W R : Set G} {F : Finset G}
    (hB : InnerInv N B) (hW : W⁻¹ = W)
    (hstep : (W * ambient N B * W) ∩ (N : Set G) ⊆ ambient N D)
    (hcov : W * R * (N : Set G) = Set.univ) (hR : ∀ r ∈ R, r ∈ F)
    {x : N} (hx : x ∈ meetConj N B F) (g : G) :
    g * (x : G) * g⁻¹ ∈ ambient N D := by
  refine hstep ⟨?_, hNorm.conj_mem _ x.property g⟩
  have hg : g ∈ W * R * (N : Set G) := hcov.symm ▸ Set.mem_univ g
  obtain ⟨wr, hwr, n, hn, rfl⟩ := Set.mem_mul.mp hg
  obtain ⟨w, hw, r, hr, rfl⟩ := Set.mem_mul.mp hwr
  have ht := meetConj_inner N hB F ⟨n, hn⟩ x hx r (hR r hr)
  have hwi : w⁻¹ ∈ W := Set.mem_inv.mp (show w ∈ W⁻¹ by rw [hW]; exact hw)
  change MulAut.conj (w * r * n) (x : G) ∈ _
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
  exact Set.mul_mem_mul (Set.mul_mem_mul hw ht) hwi

variable [TopologicalSpace G] {U W : Set G}

private theorem cover_bound (hO : FinOver N) (hB : (1 : N) ∈ B) (hi : InnerInv N B)
    (hW : W ∈ 𝓝 (1 : G)) (hs : W⁻¹ = W)
    (hstep : (W * ambient N B * W) ∩ (N : Set G) ⊆ ambient N D) :
    ∃ F : Finset G, F.Nonempty ∧ theta N D ≤ tu (meetConj N B F) := by
  classical
  obtain ⟨R, hR, hc⟩ := hO W hW
  let F := insert (1 : G) hR.toFinset
  have hr : ∀ r ∈ R, r ∈ F := fun r h => Finset.mem_insert_of_mem (hR.mem_toFinset.mpr h)
  refine ⟨F, ⟨1, Finset.mem_insert_self _ _⟩, ?_⟩
  unfold theta
  exact ciSup_le' fun L => tu_anti (one_mem_meetConj N hB F)
    fun x hx g _ => cover_conj hi hs hstep hc hr hx g

variable [IsTopologicalGroup G]

private theorem minimum (hN : SIN N) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ A : Set N, Elig N U A ∧ ∀ D : Set N, Elig N U D → theta N A ≤ theta N D := by
  let S := {k : Cardinal.{0} | ∃ A : Set N, Elig N U A ∧ theta N A = k}
  obtain ⟨B, hB⟩ := elig_exists N hN hU
  have hn : S.Nonempty := ⟨_, B, hB, rfl⟩
  obtain ⟨A, hA, he⟩ := csInf_mem hn
  refine ⟨A, hA, fun D hD => ?_⟩
  rw [he]
  exact csInf_le (OrderBot.bddBelow S) ⟨D, hD, rfl⟩

private theorem attain {M : Cardinal.{0}} (hN : SIN N) (hB : Elig N U B)
    (hmin : ∀ D : Set N, Elig N U D → theta N A ≤ theta N D)
    (hM : M < tu B) (hK : theta N B < K G)
    (hc : N ≤ Subgroup.center G ∨ (∀ b < K G, (Set.Icc M b).Finite) ∨ FinOver N) :
    ∃ F : Finset G, F.Nonempty ∧ theta N A ≤ tu (meetConj N B F) := by
  have h1 := mem_of_mem_nhds hB.1
  rcases hc with hz | hf | ho
  · have he : (1 : G) ∈ ({1} : Finset G) := Finset.mem_singleton_self _
    exact ⟨{1}, ⟨1, he⟩, (hmin B hB).trans ((central_bound hz h1).trans
      (tu_anti (one_mem_meetConj N h1 _) (meet_subset he)))⟩
  · obtain ⟨F, hF, hu⟩ := interval_bound h1 hM.le (hf _ hK)
    exact ⟨F, hF, (hmin B hB).trans hu⟩
  · obtain ⟨D, W, hD, hW, hs, -, hstep⟩ := elig_step N hN hB
    obtain ⟨F, hF, hu⟩ := cover_bound ho h1 hB.2.2.1 hW hs hstep
    exact ⟨F, hF, (hmin D hD).trans hu⟩

private theorem shrink (F : Finset G) (hW : W ∈ 𝓝 (1 : G))
    (hstep : (W * ambient N A * W) ∩ (N : Set G) ⊆ ambient N B) :
    ∃ V ∈ 𝓝 (1 : G), V⁻¹ = V ∧
      (V ^ 3 * ambient N (meetConj N A F) * V ^ 3) ∩ (N : Set G) ⊆
        ambient N (meetConj N B F) := by
  have ht : (⋂ g ∈ F, {x : G | g * x * g⁻¹ ∈ W}) ∈ 𝓝 (1 : G) :=
    (Filter.biInter_finset_mem F).mpr fun g _ => conj_nhds hW g
  obtain ⟨V, hV, hs, -, hv⟩ := symm_pow ht 3
  refine ⟨V, hV, hs, ?_⟩
  rintro x ⟨hx, hn⟩
  refine ⟨⟨x, hn⟩, ?_, rfl⟩
  intro g hg
  refine hstep ⟨?_, hNorm.conj_mem x hn g⟩
  obtain ⟨ua, hua, v, hv', rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨u, hu, a, ha, rfl⟩ := Set.mem_mul.mp hua
  obtain ⟨y, hy, rfl⟩ := ha
  change MulAut.conj g (u * (y : G) * v) ∈ _
  rw [map_mul, map_mul]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_iInter₂.mp (hv hu) g hg) (hy g hg))
    (Set.mem_iInter₂.mp (hv hv') g hg)

theorem matchLaw : ThetaLaw → MatchLaw := by
  intro hθ G _ _ _ N _ M hG hN hM hMK hO hc
  obtain ⟨T, hT, hTlarge⟩ := exists_lt_cc hMK
  obtain ⟨U, hU, hs, -, hsub⟩ := symm_pow hT 3
  have hlarge : M < cc (U ^ 3) :=
    hTlarge.trans_le (cc_anti (Set.one_mem_pow (mem_of_mem_nhds hU)) hsub)
  obtain ⟨A, hA, hmin⟩ := minimum hN hU
  obtain ⟨B, W, hB, hW, -, hab, hstep⟩ := elig_step N hN hA
  have ha := mem_of_mem_nhds hA.1
  have hb := mem_of_mem_nhds hB.1
  have hle := theta_anti N ha hab
  have hK := hθ G N A hG hA.1
  have hMB := elig_large N hM hO hU hs hlarge hB
  obtain ⟨F, hF, hu⟩ := attain hN hB hmin hMB (hle.trans_lt hK) hc
  obtain ⟨V, hV, hVs, hv⟩ := shrink F hW hstep
  exact ⟨theta N A, meetConj N A F, meetConj N B F, V,
    hMB.trans_le ((tu_le_theta hb).trans hle), hK,
    meetConj_nhds N hA.1 F, meetConj_nhds N hB.1 F,
    meetConj_inv N hB.2.1 F, meetConj_inner N hB.2.2.1 F, hV, hVs,
    theta_meetConj_le N ha hF, le_antisymm ((tu_meetConj_le N hb hF).trans hle) hu, hv⟩

end Ambn.Match
end

section
namespace Ambn.Quot
open Cardinal Topology Pointwise

section Groups
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q)

/-- Project centers in one direction and lift them along a section in the other. -/
private theorem cc_preimage (hs : Function.Surjective q) {U : Set Q} (hU : 1 ∈ U) :
    cc U = cc (q ⁻¹' U) := by
  apply le_antisymm
  · have h1 : 1 ∈ q ⁻¹' U := by simpa only [Set.mem_preimage, map_one] using hU
    obtain ⟨P, hP, hcov⟩ := cc_min h1
    have h : U * (q '' P) = Set.univ := by
      calc
        _ = q '' ((q ⁻¹' U) * P) := by rw [Set.image_mul, Set.image_preimage_eq U hs]
        _ = Set.univ := by rw [hcov, Set.image_univ_of_surjective hs]
    exact (cc_le h).trans (mk_image_le.trans hP.le)
  · obtain ⟨P, hP, hcov⟩ := cc_min hU
    obtain ⟨s, hsec⟩ := hs.hasRightInverse
    have h : (q ⁻¹' U) * (s '' P) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      have hx : q x ∈ U * P := hcov.symm ▸ Set.mem_univ _
      obtain ⟨u, hu, p, hp, he⟩ := Set.mem_mul.mp hx
      refine ⟨x * (s p)⁻¹, ?_, s p, ⟨p, hp, rfl⟩, inv_mul_cancel_right _ _⟩
      change q (x * (s p)⁻¹) ∈ U
      rw [map_mul, map_inv, hsec p, ← he, mul_inv_cancel_right]
      exact hu
    exact (cc_le h).trans (mk_image_le.trans hP.le)

private theorem thick_preimage (hs : Function.Surjective q) {A : Set Q} (h : Th A) :
    Th (q ⁻¹' A) := by
  classical
  intro F
  obtain ⟨b, hb⟩ := h (F.image q)
  obtain ⟨a, rfl⟩ := hs b
  refine ⟨a, fun x hx => ?_⟩
  change q (x * a) ∈ A
  rw [map_mul]
  exact hb _ (Finset.mem_image_of_mem q hx)

private theorem map_expanded {A : Set Q} {C : Set G} {x : G}
    (hx : x ∈ (q ⁻¹' A) * C) : q x ∈ A * (q '' C) := by
  obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_mul.mp hx
  rw [map_mul]
  exact Set.mul_mem_mul ha (Set.mem_image_of_mem q hc)

end Groups

section Top
variable {G Q : Type} [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]

private theorem preimage_one (q : G →* Q) (hc : Continuous q) {U : Set Q}
    (hU : U ∈ 𝓝 (1 : Q)) : q ⁻¹' U ∈ 𝓝 (1 : G) :=
  hc.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hU)

private theorem gap_image (q : G →* Q) (hc : Continuous q) (hs : Function.Surjective q)
    (hK : K Q = K G) (hg : Gap G) : Gap Q := by
  refine ⟨by rw [hK]; exact hg.1, fun U hU => ?_⟩
  rw [hK, cc_preimage q hs (mem_of_mem_nhds hU)]
  exact hg.2 _ (preimage_one q hc hU)

private theorem cc_le_rank (H : Subgroup G) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    cc (V * (H : Set G)) ≤ rankQ H := by
  let f := fun W : {W : Set G // W ∈ 𝓝 (1 : G)} => cc (W.val * (H : Set G))
  have hb : BddAbove (Set.range f) := by
    refine ⟨#G, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact cc_le_card ⟨1, mem_of_mem_nhds W.property, 1, H.one_mem, one_mul _⟩
  exact le_ciSup hb ⟨V, hV⟩

theorem rankLaw : Ambn.RankLaw := by
  intro G _ _ _ H _
  let q := QuotientGroup.mk' H
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective H
  have hc : Continuous q := QuotientGroup.continuous_mk
  have ho : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have he (V : Set G) (hV : V ∈ 𝓝 (1 : G)) :
      cc (q '' V) = cc (V * (H : Set G)) := by
    have h1 : 1 ∈ q '' V := ⟨1, mem_of_mem_nhds hV, map_one q⟩
    have hv : q ⁻¹' (q '' V) = V * (H : Set G) :=
      QuotientGroup.preimage_image_mk_eq_mul H V
    rw [cc_preimage q hs h1, hv]
  apply le_antisymm
  · refine K_le fun U hU => ?_
    have hV := preimage_one q hc hU
    have h := (he _ hV).trans_le (cc_le_rank H hV)
    rwa [Set.image_preimage_eq U hs] at h
  · unfold rankQ
    refine ciSup_le' fun V => ?_
    rw [← he V.val V.property]
    apply cc_le_K
    have h := ho.image_mem_nhds V.property
    rwa [map_one] at h

theorem liftLaw : Ambn.LiftLaw := by
  intro G Q _ _ _ _ _ _ q hc hs hK hSep M hM hMK I hI C hC
  obtain ⟨W, hW, hw, A, ha, hsep⟩ :=
    hSep M hM (by rw [hK]; exact hMK) I hI (q '' C) (mk_image_le.trans hC)
  refine ⟨q ⁻¹' W, preimage_one q hc hW, ?_, fun j => q ⁻¹' A j,
    fun j => thick_preimage q hs (ha j), ?_⟩
  · ext x
    rw [Set.mem_inv, Set.mem_preimage, map_inv, ← Set.mem_inv, hw, Set.mem_preimage]
  · intro j l hjl x hx y hy hxy
    apply hsep j l hjl _ (map_expanded q hx) _ (map_expanded q hy)
    change q (x * y⁻¹) ∈ W at hxy
    rwa [map_mul, map_inv] at hxy

/-- Commute the normal subgroup past the centers before projecting the cover. -/
private theorem over_image (q : G →* Q) (hc : Continuous q) (hs : Function.Surjective q)
    (L : Subgroup G) [L.Normal] : Over (L.map q) (rankQ L) := by
  intro U hU
  have hV := preimage_one q hc hU
  have h1 : 1 ∈ (q ⁻¹' U) * (L : Set G) :=
    ⟨1, mem_of_mem_nhds hV, 1, L.one_mem, one_mul _⟩
  obtain ⟨R, hR, hcov⟩ := cc_min h1
  refine ⟨q '' R, mk_image_le.trans (hR.trans_le (cc_le_rank L hV)), ?_⟩
  rw [mul_assoc, ← Subgroup.set_mul_normal_comm R L, ← mul_assoc] at hcov
  have h := congrArg (fun S : Set G => q '' S) hcov
  change q '' ((q ⁻¹' U) * R * (L : Set G)) = q '' Set.univ at h
  rw [Set.image_mul, Set.image_mul, Set.image_preimage_eq U hs, Set.image_univ_of_surjective hs] at h
  exact h

theorem pairLaw : Ambn.NormalLaw → Ambn.PairLaw := by
  intro normal G _ _ _ H L _ hL _ hg hH hdrop hsin hcase
  let q := QuotientGroup.mk' H
  have hc : Continuous q := QuotientGroup.continuous_mk
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective H
  have hK : K (G ⧸ H) = K G := (rankLaw G H).trans hH
  have : (L.map q).Normal := hL.map q hs
  apply liftLaw G (G ⧸ H) q hc hs hK
  refine normal _ (L.map q) (gap_image q hc hs hK hg) hsin
    ⟨rankQ L, by rw [hK]; exact hdrop, over_image q hc hs L⟩ ?_
  rcases hcase with hz | ht
  · exact Or.inl hz
  · exact Or.inr (Or.inl (by rw [hK]; exact ht))

end Top
end Ambn.Quot
end

section
namespace Ambn.Ser
open Cardinal Topology Pointwise

section Endpoints
variable {G : Type} [Group G] [TopologicalSpace G]

private theorem rank_bot : rankQ (⊥ : Subgroup G) = K G := by
  simp only [rankQ, Subgroup.coe_bot, Set.singleton_one, mul_one, K]

private theorem rank_top : rankQ (⊤ : Subgroup G) = 1 := by
  have hu : cc (Set.univ : Set G) = 1 := by
    have h : (1 : Cardinal.{0}) ∈
        {k | ∃ P : Set G, #P = k ∧ (Set.univ : Set G) * P = Set.univ} :=
      ⟨{1}, mk_singleton _, Set.univ_mul_of_one_mem (Set.mem_singleton _)⟩
    refine le_antisymm (csInf_le' h) (le_csInf ⟨1, h⟩ ?_)
    rintro _ ⟨P, rfl, hP⟩
    have hp : (Set.univ * P).Nonempty := by rw [hP]; exact Set.univ_nonempty
    obtain ⟨p, hp⟩ := (Set.mul_nonempty.mp hp).2
    exact (mk_singleton p).symm.le.trans (mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hp))
  have : Nonempty {V : Set G // V ∈ 𝓝 (1 : G)} := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  unfold rankQ
  refine Eq.trans ?_ (ciSup_const (ι := {V : Set G // V ∈ 𝓝 (1 : G)}) (a := (1 : Cardinal.{0})))
  apply iSup_congr
  intro V
  rw [Subgroup.coe_top, Set.mul_univ_of_one_mem (mem_of_mem_nhds V.property), hu]

private theorem one_lt_K (h : Gap G) : 1 < K G :=
  one_lt_aleph0.trans h.1

end Endpoints

/-- A predicate true initially and false at the endpoint fails at some next step. -/
private theorem adjacent {P : ℕ → Prop} {d : ℕ} (h₀ : P 0) (hd : ¬ P d) :
    ∃ i < d, P i ∧ ¬ P (i + 1) := by
  induction d with
  | zero => exact (hd h₀).elim
  | succ d ih =>
    by_cases h : P d
    · exact ⟨d, Nat.lt_succ_self d, h, hd⟩
    obtain ⟨i, hi, hstep⟩ := ih h
    exact ⟨i, Nat.lt_succ_of_lt hi, hstep⟩

section Cardinals
open Ordinal

/-- Start the block at the preceding multiple of ω when α itself is a multiple. -/
private theorem block {α : Ordinal.{0}} (h₀ : 0 < α) (h : α < ω ^ 2) :
    ∃ β, β < α ∧ α ≤ β + ω := by
  rw [pow_two] at h
  obtain ⟨p, hp, hap⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp h
  obtain ⟨d, rfl⟩ := lt_omega0.mp hp
  obtain ⟨i, _, hi, hn⟩ := adjacent (P := fun j : ℕ => ω * j < α) (d := d)
    (by simpa using h₀) (not_lt.mpr hap.le)
  refine ⟨ω * i, hi, ?_⟩
  simpa only [Nat.cast_succ, mul_add_one] using le_of_not_gt hn

private theorem finite_segment (β : Ordinal.{0}) (n : ℕ) :
    (Set.Icc (aleph β) (aleph (β + n))).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← succ_aleph]
    refine (ih.insert (Order.succ (aleph (β + n)))).subset ?_
    intro c hc
    rcases Order.le_succ_iff_eq_or_le.mp hc.2 with he | hl
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_of_mem _ ⟨hc.1, hl⟩

theorem tailLaw : TailLaw := by
  intro k hk hmax
  obtain ⟨α, rfl⟩ := mem_range_aleph_iff.mpr hk.le
  obtain ⟨β, hβ, ha⟩ := block (aleph0_lt_aleph.mp hk) (aleph_lt_aleph.mp hmax)
  refine ⟨aleph β, aleph0_le_aleph _, aleph_lt_aleph.mpr hβ, ?_⟩
  intro b hb
  by_cases h : aleph β ≤ b
  · obtain ⟨γ, rfl⟩ := mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans h)
    have hg := (aleph_lt_aleph.mp hb).trans_le ha
    obtain ⟨r, hr, hgr⟩ := (Ordinal.lt_add_iff omega0_ne_zero).mp hg
    obtain ⟨n, rfl⟩ := lt_omega0.mp hr
    exact (finite_segment β n).subset (fun _ hc =>
      ⟨hc.1, hc.2.trans (aleph_le_aleph.mpr hgr)⟩)
  · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge h)]
    exact Set.finite_empty

end Cardinals

section Series
open Subgroup

private theorem sin_of_comm {Q : Type} [Group Q] [TopologicalSpace Q]
    (h : IsMulCommutative Q) : SIN Q := by
  intro A hA
  refine ⟨A, hA, Set.Subset.rfl, ?_⟩
  intro n x hx
  rwa [isMulCommutative_iff.mp h n x, mul_inv_cancel_right]

/-- At a change of equality, Gap bounds each cover directly since V * L contains V. -/
private theorem use_pair (pair : PairLaw) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H L : Subgroup G) [H.Normal] [L.Normal]
    (hsub : H ≤ L) (hg : Gap G) (hH : rankQ H = K G) (hL : rankQ L ≠ K G)
    (hab : IsMulCommutative (L.map (QuotientGroup.mk' H)))
    (halt : L.map (QuotientGroup.mk' H) ≤ center (G ⧸ H) ∨ Tail (K G)) : Sep G := by
  refine pair G H L hsub hg hH (lt_of_le_of_ne ?_ hL) (sin_of_comm hab) halt
  unfold rankQ
  apply ciSup_le'
  intro V
  exact (hg.2 _ (Filter.mem_of_superset V.property (Set.subset_mul_left _ L.one_mem))).le

theorem nilLaw : PairLaw → NilLaw := by
  intro pair G _ _ _ hn hg
  obtain ⟨d, hd⟩ := hn.nilpotent'
  have hstart : rankQ (Subgroup.upperCentralSeries G 0) = K G := rank_bot
  have hend : rankQ (Subgroup.upperCentralSeries G d) ≠ K G := by
    rw [hd, rank_top]
    exact (one_lt_K hg).ne
  obtain ⟨i, _, hi, hi'⟩ := adjacent
    (P := fun j => rankQ (Subgroup.upperCentralSeries G j) = K G) hstart hend
  have hc : (Subgroup.upperCentralSeries G (i + 1)).map (QuotientGroup.mk' (Subgroup.upperCentralSeries G i))
      ≤ center (G ⧸ Subgroup.upperCentralSeries G i) :=
    map_le_iff_le_comap.mpr (Subgroup.upperCentralSeriesStep_eq_comap_center (Subgroup.upperCentralSeries G i)).le
  refine use_pair pair (Subgroup.upperCentralSeries G i) (Subgroup.upperCentralSeries G (i + 1))
    (Subgroup.upperCentralSeries_mono G (Nat.le_succ i)) hg hi hi' ?_ (Or.inl hc)
  exact isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (mem_center_iff.mp (hc y.property) x)

theorem solvLaw : PairLaw → SolvLaw := by
  intro pair G _ _ _ hs hg ht
  obtain ⟨d, hd⟩ := hs.solvable
  have hstart : rankQ (derivedSeries G 0) ≠ K G := by
    rw [derivedSeries_zero, rank_top]
    exact (one_lt_K hg).ne
  have hend : ¬ rankQ (derivedSeries G d) ≠ K G := by
    rw [hd, rank_bot]
    exact not_not.mpr rfl
  obtain ⟨i, _, hi, hi'⟩ := adjacent
    (P := fun j => rankQ (derivedSeries G j) ≠ K G) hstart hend
  refine use_pair pair (derivedSeries G (i + 1)) (derivedSeries G i)
    (derivedSeries_antitone G (Nat.le_succ i)) hg (not_not.mp hi') hi ?_ (Or.inr ht)
  apply commutator_self_eq_bot_iff.mp
  rewrite [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact (derivedSeries_succ G i).symm.le

end Series
end Ambn.Ser
end

namespace Ambn

theorem allNormal : NormalLaw :=
  normalLaw Place.placeLaw Est1.upperLaw Est2.lowerLaw (Match.matchLaw Est1.thetaLaw)

theorem allPair : PairLaw := Quot.pairLaw allNormal

end Ambn

/-- Nilpotent groups, solvable groups of size below aleph_(omega^2), and extensions of a group with small
invariant neighbourhoods by a precompact group are precompact or ambitable. -/
theorem OMA.solution : OMA.R_arxiv_2606_06000_R3_H2_R1_H2_R1.H1 :=
  Ambn.stepLaw Ambn.Ext.extendLaw Ambn.Att.attLaw Ambn.SepD.sepLaw Ambn.allNormal Ambn.Ser.tailLaw
    (Ambn.Ser.nilLaw Ambn.allPair) (Ambn.Ser.solvLaw Ambn.allPair)
