-- corrects: mo-376767
import Mathlib

/-!
https://mathoverflow.net/questions/376767

We use continuous homogeneous cochains with vertices G for both H = N and H = G.
For open N this computes ordinary continuous cohomology: x ↦ x s(xN)⁻¹
(for a section with s(1) = 1) is a continuous N-equivariant retraction r onto N.
For a cocycle f the difference f(x,y) - f(r x,r y) is the coboundary of
x ↦ f(r x,x). Thus restriction to N and extension by r are inverse on H¹.
Translation induces the usual quotient action. Taking coinvariants before
dividing by the image of coboundaries presents H¹(N,A)_{G/N}.
-/
namespace OMA.S_mo_376767_c2

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

def shift {X : Type} [MulAction G X] (g : G) (f : X → A) : X → A :=
  fun x => g • f (g⁻¹ • x)

def delta (b : G → A) : G × G → A := fun p => b p.2 - b p.1

variable [TopologicalSpace G] [TopologicalSpace A] [DiscreteTopology A]

def Z (H : Subgroup G) (A : Type) [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace A] [DiscreteTopology A] : AddSubgroup (G × G → A) where
  carrier := {f | Continuous f ∧ (∀ x y z, f (x,z) = f (x,y) + f (y,z)) ∧
    ∀ g ∈ H, shift g f = f}
  zero_mem' := by
    exact ⟨continuous_const, by simp, by intros; funext p; simp [shift]⟩
  add_mem' := by
    rintro f k ⟨hf, cf, ef⟩ ⟨hk, ck, ek⟩
    refine ⟨hf.add hk, ?_, ?_⟩
    · intro x y z
      simp only [Pi.add_apply, cf x y z, ck x y z]
      abel
    · intro g hg
      rw [show shift g (f + k) = shift g f + shift g k by ext; simp [shift, smul_add],
        ef g hg, ek g hg]
  neg_mem' := by
    rintro f ⟨hf, cf, ef⟩
    refine ⟨hf.neg, ?_, ?_⟩
    · intro x y z
      simp only [Pi.neg_apply, cf x y z]
      abel
    · intro g hg
      rw [show shift g (-f) = -shift g f by ext; simp [shift], ef g hg]

def B (H : Subgroup G) (A : Type) [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace A] [DiscreteTopology A] : AddSubgroup (Z H A) where
  carrier := {f | ∃ b : G → A, Continuous b ∧ (∀ g ∈ H, shift g b = b) ∧ f.val = delta b}
  zero_mem' := by
    refine ⟨0, continuous_const, ?_, ?_⟩
    · intros; funext x; simp [shift]
    · change (0 : G × G → A) = delta 0
      ext; simp [delta]
  add_mem' := by
    rintro f k ⟨b,h,e,hb⟩ ⟨c,j,d,hc⟩
    refine ⟨b+c, h.add j, ?_, ?_⟩
    · intro g hg
      rw [show shift g (b+c) = shift g b + shift g c by ext; simp [shift, smul_add],
        e g hg, d g hg]
    · change f.val + k.val = _
      rw [hb,hc]
      ext; simp [delta]; abel
  neg_mem' := by
    rintro f ⟨b,h,e,hb⟩
    refine ⟨-b, h.neg, ?_, ?_⟩
    · intro g hg
      rw [show shift g (-b) = -shift g b by ext; simp [shift], e g hg]
    · change -f.val = _
      rw [hb]
      ext; simp [delta]; abel

variable (N : Subgroup G) (A : Type) [AddCommGroup A] [DistribMulAction G A]
  [TopologicalSpace A] [DiscreteTopology A]

def D : AddSubgroup (Z N A) :=
  AddSubgroup.closure {w | ∃ g : G, ∃ f k : Z N A, k.val = shift g f.val ∧ w = k - f}

abbrev M := (Z N A) ⧸ D N A
abbrev J : AddSubgroup (M N A) := (B N A).map (QuotientAddGroup.mk' (D N A))

/-- With Q = G/N and L the N-invariant continuous homogeneous 1-cocycles,
the norm induces an exact sequence
Tate⁻¹(Q,L) → H¹(N,A)_{Q} → H¹(G,A) → Tate⁰(Q,L) → 0.
The outside terms are the kernel and cokernel of the cocycle norm L_Q → L^Q.
In particular every class killed by corestriction has a representative of norm zero. -/
theorem main : ∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] (N : Subgroup G) [N.Normal],
    IsOpen (N : Set G) →
    Finite (G ⧸ N) ∧
    ∃ T : M N A →+ Z (⊤ : Subgroup G) A,
      (∀ [Fintype (G ⧸ N)] (s : G ⧸ N → G), (∀ q, QuotientGroup.mk' N (s q) = q) →
        ∀ f : Z N A, (T (QuotientAddGroup.mk' (D N A) f)).val = ∑ q, shift (s q) f.val) ∧
      (J N A).map T = B ⊤ A ∧
      ∃ (cor : (M N A ⧸ J N A) →+ ((Z (⊤ : Subgroup G) A) ⧸ B ⊤ A))
        (π : ((Z (⊤ : Subgroup G) A) ⧸ B ⊤ A) →+ ((Z (⊤ : Subgroup G) A) ⧸ T.range)),
        (∀ x, cor (QuotientAddGroup.mk' (J N A) x) = QuotientAddGroup.mk' (B ⊤ A) (T x)) ∧
        (∀ y, π (QuotientAddGroup.mk' (B ⊤ A) y) = QuotientAddGroup.mk' T.range y) ∧
        Function.Exact (fun x : T.ker => QuotientAddGroup.mk' (J N A) x.val) cor ∧
        Function.Exact cor π ∧ Function.Surjective π := by sorry

end OMA.S_mo_376767_c2
