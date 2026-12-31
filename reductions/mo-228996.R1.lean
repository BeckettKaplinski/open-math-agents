import OMAStatements.S_mo_228996
import Mathlib

-- Reduction mo-228996.R1 of Dynamical Mordell-Lang on Kahler manifolds?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_228996_R1

open scoped Manifold ContDiff Topology
open OMA.S_mo_228996

/- The counting and descent argument is inspired by Bell, Ghioca and Tucker,
   The Dynamical Mordell-Lang Problem for Noetherian Spaces, arXiv:1401.6659.
   Here only intersections of translates are needed. We get a common step
   by taking the common shifts twice, using the symmetry of addition.
   In particular the counting hypothesis is only about the original smooth
   target, even though the descent can pass through singular intersections. -/

/-- Local incidence for analytic sets. A convergent sequence on V cannot
miss the diagonal of an array of translated copies containing every point
strictly below the diagonal. -/
def H1 : Prop :=
  ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Cn m) M] [IsManifold 𝓘(ℂ, Cn m) ω M],
    (∃ u : M → Cn m → ℝ, KahlerPotentials u) →
    ∀ (d : ℕ) (V : Type) [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
      [CompactSpace V] [ChartedSpace (Cn d) V] [IsManifold 𝓘(ℂ, Cn d) ω V]
      (i : V → M), Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω i →
    0 < d → d < m →
    ∀ (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω)
      (v : ℕ → V) (z : V) (s : ℕ → ℕ),
      Filter.Tendsto v Filter.atTop (𝓝 z) →
      (∀ a b, b < a → (⇑φ)^[s b] (i (v a)) ∈ Set.range i) →
      ∃ a, (⇑φ)^[s a] (i (v a)) ∈ Set.range i

/-- Counting only. Infinitely many visits on an injective orbit give
positive upper Banach density. The windows may start anywhere. -/
def H2 : Prop :=
  ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Cn m) M] [IsManifold 𝓘(ℂ, Cn m) ω M],
    (∃ u : M → Cn m → ℝ, KahlerPotentials u) →
    ∀ (d : ℕ) (V : Type) [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
      [CompactSpace V] [ChartedSpace (Cn d) V] [IsManifold 𝓘(ℂ, Cn d) ω V]
      (i : V → M), Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω i →
    0 < d → d < m →
    ∀ (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω) (p : M), p ∈ Set.range i →
      Function.Injective (fun n : ℕ => (⇑φ)^[n] p) →
      {n : ℕ | (⇑φ)^[n] p ∈ Set.range i}.Infinite →
      ∃ c : ℕ, ∀ B : ℕ, ∃ a m' : ℕ, ∃ F : Finset ℕ,
        (∀ x ∈ F, (⇑φ)^[x] p ∈ Set.range i ∧ a ≤ x ∧ x < a + m') ∧ m' + B < c * F.card

lemma pick_minimal {α : Type*} (F : Set (Set α)) (hne : F.Nonempty)
    (hc : ∀ u : ℕ → Set α, (∀ n, u n ∈ F) → (∀ n, u (n+1) ⊆ u n) →
      ∃ n, u n ⊆ u (n+1)) :
    ∃ A ∈ F, ∀ B ∈ F, B ⊆ A → A ⊆ B := by
  by_contra! h
  have step : ∀ A : F, ∃ B : F, B.val ⊆ A.val ∧ ¬ A.val ⊆ B.val := by
    intro A
    obtain ⟨B,hB,sub,miss⟩ := h A.val A.property
    exact ⟨⟨B,hB⟩,sub,miss⟩
  choose g hg using step
  obtain ⟨A,hA⟩ := hne
  let u : ℕ → F := fun n => (g^[n]) ⟨A,hA⟩
  have hnext (n) : u (n+1) = g (u n) := Function.iterate_succ_apply' _ _ _
  obtain ⟨n,hsub⟩ := hc (fun n => (u n).val) (fun n => (u n).property)
    (fun n => by rw [hnext]; exact (hg (u n)).1)
  rw [hnext] at hsub
  exact (hg (u n)).2 hsub

/-- A strict descent of intersections would give a triangular array of incidences. -/
lemma pick_shift (S : Set ℕ)
    (hn : ∀ x t : ℕ → ℕ, (∀ i j, j < i → x i + t j ∈ S) →
      ∃ i, x i + t i ∈ S)
    (F : Set (Set ℕ)) (hne : F.Nonempty)
    (rep : ∀ A ∈ F, ∃ K : Set ℕ, ∀ n, n ∈ A ↔ ∀ j ∈ K, n + j ∈ S) :
    ∃ A ∈ F, ∀ B ∈ F, B ⊆ A → A ⊆ B := by
  apply pick_minimal F hne
  intro u hu hs
  by_contra! h
  have sub : Antitone u := antitone_nat_of_succ_le hs
  choose K hK using fun i => rep (u i) (hu i)
  have miss (i : ℕ) : ∃ x t : ℕ, x ∈ u i ∧ t ∈ K (i+1) ∧ x + t ∉ S := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (h i)
    rw [hK] at hx'
    push Not at hx'
    obtain ⟨t,ht,ht'⟩ := hx'
    exact ⟨x,t,hx,ht,ht'⟩
  choose x t hxt using miss
  obtain ⟨i,hi⟩ := hn x t (fun i j hji =>
    (hK (j+1) (x i)).mp (sub hji (hxt i).1) (t j) (hxt j).2.1)
  exact (hxt i).2.2 hi

/-- The same condition in the opposite direction, by taking common shifts twice. -/
lemma common_step (S : Set ℕ)
    (hn : ∀ x t : ℕ → ℕ, (∀ i j, j < i → x i + t j ∈ S) →
      ∃ i, x i + t i ∈ S) :
    ∃ d : ℕ, 0 < d ∧ ∀ b e : ℕ, 0 < e →
      (∀ k : ℕ, b + d * (e * k) ∈ S) → ∀ k : ℕ, b + d * k ∈ S := by
  let C (d : ℕ) := {b : ℕ | ∀ k : ℕ, b + d * k ∈ S}
  let D (d : ℕ) := {n : ℕ | ∀ j ∈ C d, n + j ∈ S}
  let F := {A : Set ℕ | ∃ d : ℕ, 0 < d ∧ A = D d}
  have hrep : ∀ A ∈ F, ∃ K : Set ℕ, ∀ n, n ∈ A ↔ ∀ j ∈ K, n + j ∈ S := by
    rintro A ⟨d,_,rfl⟩
    exact ⟨C d,fun n => Iff.rfl⟩
  obtain ⟨A,⟨d,hd,rfl⟩,hmin⟩ := pick_shift S hn F ⟨D 1,1,by decide,rfl⟩ hrep
  refine ⟨d,hd,?_⟩
  intro b e he hb k
  have hsub : D (d*e) ⊆ D d := by
    intro n hn j hj
    exact hn j (fun l => by rw [mul_assoc]; exact hj (e*l))
  have hk : d*k ∈ D d := by
    intro j hj
    rw [Nat.add_comm]
    exact hj k
  rw [Nat.add_comm]
  exact hmin (D (d*e)) ⟨d*e,Nat.mul_pos hd he,rfl⟩ hsub hk b
    (fun l => by rw [mul_assoc]; exact hb l)

/-- At the minimal intersection, each extra shift holds identically or
on a set which fails the largeness condition. -/
lemma minimal_trace (S : Set ℕ)
    (hn : ∀ x t : ℕ → ℕ, (∀ i j, j < i → x i + t j ∈ S) →
      ∃ i, x i + t i ∈ S)
    (P : Set ℕ → Prop) (hp : ∀ A B, A ⊆ B → P A → P B)
    (r d : ℕ) (hi : P {n : ℕ | r + d*n ∈ S}) :
    ∃ K : Finset ℕ, 0 ∈ K ∧
      let T := {n : ℕ | ∀ j ∈ K, r + d*n + j ∈ S}
      P T ∧ ∀ t : ℕ, P {n ∈ T | r + d*n + t ∈ S} →
        ∀ n ∈ T, r + d*n + t ∈ S := by
  let A (K : Finset ℕ) : Set ℕ := {x | ∀ j ∈ K, x+j ∈ S}
  let F : Set (Set ℕ) := {U | (∃ K : Finset ℕ, 0 ∈ K ∧ U = A K) ∧
    P {n : ℕ | r + d*n ∈ U}}
  have hne : F.Nonempty := by
    refine ⟨A {0}, ⟨{0}, by simp, rfl⟩, ?_⟩
    simpa only [A, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, add_zero] using hi
  have hrep : ∀ U ∈ F, ∃ K : Set ℕ, ∀ n, n ∈ U ↔ ∀ j ∈ K, n + j ∈ S := by
    rintro U ⟨⟨K,_,rfl⟩,_⟩
    exact ⟨↑K,fun _ => Iff.rfl⟩
  obtain ⟨U,⟨⟨K,hK,rfl⟩,hU⟩,hmin⟩ := pick_shift S hn F hne hrep
  refine ⟨K,hK,hU,?_⟩
  intro t ht n h
  have ht' : A (insert t K) ∈ F := by
    refine ⟨⟨insert t K, Finset.mem_insert_of_mem hK, rfl⟩, hp _ _ ?_ ht⟩
    intro l hl j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hl.2
    · exact hl.1 j hj
  exact hmin _ ht' (fun _ hx j hj => hx j (Finset.mem_insert_of_mem hj))
    h t (Finset.mem_insert_self _ _)

/-- A single recurrent difference at this intersection propagates indefinitely. -/
lemma propagate (S : Set ℕ) (r d : ℕ) (K : Finset ℕ) (hK : 0 ∈ K)
    (T : Set ℕ) (hT : ∀ n, n ∈ T ↔ ∀ j ∈ K, r + d*n + j ∈ S)
    (P : Set ℕ → Prop) (hp : ∀ A B, A ⊆ B → P A → P B)
    (hmin : ∀ t : ℕ, P {n ∈ T | r + d*n + t ∈ S} →
      ∀ n ∈ T, r + d*n + t ∈ S)
    (e : ℕ) (h : P {n ∈ T | n + e ∈ T}) :
    ∀ n ∈ T, ∀ k : ℕ, r + d*n + d*(e*k) ∈ S := by
  have step : ∀ n ∈ T, n + e ∈ T := by
    intro n hn
    apply (hT _).mpr
    intro j hj
    rw [mul_add, ← add_assoc, add_assoc _ (d * e)]
    apply hmin (d*e+j) _ n hn
    refine hp _ _ ?_ h
    intro l hl
    refine ⟨hl.1,?_⟩
    have hh := (hT _).mp hl.2 j hj
    rwa [mul_add, ← add_assoc, add_assoc _ (d * e)] at hh
  intro n hn k
  have hk : n + e*k ∈ T := by
    induction k with
    | zero => simpa
    | succ k ih => rw [Nat.mul_succ, ← add_assoc]; exact step _ ih
  have hh := (hT _).mp hk 0 hK
  rwa [add_zero, mul_add, ← add_assoc] at hh

/-- Positive upper Banach density in a division-free form. For one fixed c,
the excess c times the number of hits minus the length is unbounded. -/
lemma density_facts :
    let P := fun A : Set ℕ => ∃ c : ℕ, ∀ B : ℕ, ∃ a m : ℕ, ∃ F : Finset ℕ,
          (∀ x ∈ F, x ∈ A ∧ a ≤ x ∧ x < a + m) ∧ m + B < c * F.card
    (∀ A B : Set ℕ, A ⊆ B → P A → P B) ∧
    (∀ A : Set ℕ, P A → A.Nonempty) ∧
    (∀ A : Set ℕ, P A → ∃ e : ℕ, 0 < e ∧ P {x ∈ A | x+e ∈ A}) := by
  classical
  let Q := fun A : Set ℕ => ∃ c : ℕ, ∀ B : ℕ, ∃ a m : ℕ, ∃ F : Finset ℕ,
    (∀ x ∈ F, x ∈ A ∧ a ≤ x ∧ x < a + m) ∧ m + B < c * F.card
  change (∀ A B : Set ℕ, A ⊆ B → Q A → Q B) ∧
    (∀ A : Set ℕ, Q A → A.Nonempty) ∧
    (∀ A : Set ℕ, Q A → ∃ e : ℕ, 0 < e ∧ Q {x ∈ A | x+e ∈ A})
  have mono : ∀ A B : Set ℕ, A ⊆ B → Q A → Q B := by
    rintro A B hab ⟨c,hc⟩
    refine ⟨c,fun b => ?_⟩
    obtain ⟨a,m,F,hF,h⟩ := hc b
    exact ⟨a,m,F,fun x hx => ⟨hab (hF x hx).1,(hF x hx).2⟩,h⟩
  have nonempty : ∀ A, Q A → A.Nonempty := by
    rintro A ⟨c,hc⟩
    obtain ⟨a,m,F,hF,h⟩ := hc 0
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))
    exact ⟨x,(hF x hx).1⟩
  have small_union : ∀ A B : Set ℕ, ¬Q A → ¬Q B → ¬Q (A ∪ B) := by
    rintro A B hA hB ⟨c,hc⟩
    unfold Q at hA hB
    push Not at hA hB
    obtain ⟨u,hu⟩ := hA (2*c)
    obtain ⟨v,hv⟩ := hB (2*c)
    obtain ⟨a,m,F,hF,h⟩ := hc (u+v)
    have h₁ := hu a m (F.filter (· ∈ A)) (by
      intro x hx
      obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
      exact ⟨hx',(hF x hx).2⟩)
    have h₂ := hv a m (F.filter (· ∉ A)) (by
      intro x hx
      obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
      exact ⟨(hF x hx).1.resolve_left hx',(hF x hx).2⟩)
    have hh := Nat.add_le_add h₁ h₂
    rw [← Nat.mul_add, Finset.card_filter_add_card_filter_not, Nat.mul_assoc] at hh
    omega
  refine ⟨mono,nonempty,?_⟩
  intro A hA
  by_contra! h
  have small (s : Finset ℕ) : ¬Q {x ∈ A | ∃ e ∈ s, 0 < e ∧ x+e ∈ A} := by
    induction s using Finset.induction_on with
    | empty =>
      intro he
      obtain ⟨_,_,e,he',_⟩ := nonempty _ he
      exact Finset.notMem_empty _ he'
    | @insert e s _ ih =>
      intro hq
      by_cases he : 0 < e
      · apply small_union _ _ (h e he) ih
        refine mono _ _ ?_ hq
        rintro x ⟨hx,t,ht,ht0,hxt⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact Or.inl ⟨hx,hxt⟩
        · exact Or.inr ⟨hx,t,ht',ht0,hxt⟩
      · apply ih
        refine mono _ _ ?_ hq
        rintro x ⟨hx,t,ht,ht0,hxt⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact (he ht0).elim
        · exact ⟨hx,t,ht',ht0,hxt⟩
  obtain ⟨c,hc⟩ := hA
  have hs := small (Finset.range (2*c))
  unfold Q at hs
  push Not at hs
  obtain ⟨B,hB⟩ := hs (2*c)
  obtain ⟨a,m,F,hF,hbig⟩ := hc (B+2*c)
  let R (x : ℕ) := ∃ e ∈ Finset.range (2*c), 0 < e ∧ x+e ∈ A
  have hbad := hB a m (F.filter R) (by
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨(hF x hx).1,hx'⟩,(hF x hx).2⟩)
  let G := F.filter (fun x => ¬R x)
  have sep (x y : ℕ) (hx : x ∈ G) (hy : y ∈ G) (hxy : x < y) : x + 2*c ≤ y := by
    obtain ⟨_,hx'⟩ := Finset.mem_filter.mp hx
    by_contra! hlt
    apply hx'
    refine ⟨y-x,Finset.mem_range.mpr (by omega),by omega,?_⟩
    rw [Nat.add_sub_of_le hxy.le]
    exact (hF y (Finset.mem_filter.mp hy).1).1
  have hcard : (G ×ˢ Finset.range (2*c)).card ≤ (Finset.Ico a (a+m+2*c)).card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1+p.2) ?_ ?_
    · rintro ⟨x,i⟩ hx
      obtain ⟨hx,hi⟩ := Finset.mem_product.mp hx
      have hb := (hF x (Finset.mem_filter.mp hx).1).2
      have hi' : i < 2*c := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr (by dsimp; omega)
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy heq
      obtain ⟨hx,hi⟩ := Finset.mem_product.mp hx
      obtain ⟨hy,hj⟩ := Finset.mem_product.mp hy
      have hi' : i < 2*c := Finset.mem_range.mp hi
      have hj' : j < 2*c := Finset.mem_range.mp hj
      change x+i = y+j at heq
      have : x = y := by
        rcases lt_trichotomy x y with hlt | he | hgt
        · have := sep x y hx hy hlt; omega
        · exact he
        · have := sep y x hy hx hgt; omega
      exact Prod.ext this (show i = j by omega)
  rw [Finset.card_product, Finset.card_range, Nat.card_Ico, Nat.mul_comm G.card] at hcard
  have hh := Nat.add_le_add hbad hcard
  dsimp only [G] at hh
  rw [← Nat.mul_add, Finset.card_filter_add_card_filter_not, Nat.mul_assoc] at hh
  omega

/-- For one common step, every residue with positive upper Banach density
of hits contains a complete tail. -/
lemma density_tail (S : Set ℕ)
    (hn : ∀ x t : ℕ → ℕ, (∀ i j, j < i → x i + t j ∈ S) →
      ∃ i, x i + t i ∈ S) :
    let P := fun A : Set ℕ => ∃ c : ℕ, ∀ B : ℕ, ∃ a m : ℕ, ∃ F : Finset ℕ,
          (∀ x ∈ F, x ∈ A ∧ a ≤ x ∧ x < a + m) ∧ m + B < c * F.card
    ∃ d : ℕ, 0 < d ∧ ∀ r : ℕ, P {n : ℕ | r + d*n ∈ S} →
      ∃ b : ℕ, ∀ k : ℕ, r + d*b + d*k ∈ S := by
  intro P
  obtain ⟨hmono,hpos,hrec⟩ := density_facts
  obtain ⟨d,hd,hd'⟩ := common_step S hn
  refine ⟨d,hd,?_⟩
  intro r hr
  obtain ⟨K,hK,hT,hmin⟩ := minimal_trace S hn P hmono r d hr
  obtain ⟨e,he,he'⟩ := hrec _ hT
  obtain ⟨b,hb⟩ := hpos _ hT
  exact ⟨b,hd' _ e he (propagate S r d K hK _ (fun _ => Iff.rfl) P hmono hmin e he' b hb)⟩

/-- Select, in each residue, either a finite exceptional prefix or a ray
together with a finite prefix. -/
lemma assemble_pattern (S : Set ℕ) (d : ℕ) (hd : 0 < d)
    (hs : ∀ r : ℕ, {n : ℕ | r + d*n ∈ S}.Finite ∨
      ∃ b : ℕ, ∀ k : ℕ, r + d*b + d*k ∈ S) : ReturnPattern S := by
  classical
  have threshold (r : ℕ) : ∃ b : ℕ, ∀ n ≥ b, (r + d*n ∈ S ↔ r + d*b ∈ S) := by
    rcases hs r with hf | ⟨b,hb⟩
    · obtain ⟨m,hm⟩ := hf.exists_le
      refine ⟨m+1,fun n hn => iff_of_false (fun h => ?_) (fun h => ?_)⟩
      · have := hm n h
        omega
      · have := hm (m+1) h
        omega
    · refine ⟨b,fun n hn => iff_of_true ?_ (by simpa using hb 0)⟩
      have hh := hb (n-b)
      rwa [add_assoc, ← mul_add, Nat.add_sub_of_le hn] at hh
  choose b hb using threshold
  let F := (Finset.range d).biUnion (fun r =>
    ((Finset.range (b r)).filter (fun n => r+d*n ∈ S)).image (fun n => r+d*n))
  let P := ((Finset.range d).filter (fun r => r+d*b r ∈ S)).image (fun r => (r+d*b r,d))
  refine ⟨F,P,?_,?_⟩
  · intro a ha
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
    exact hd
  intro k
  constructor
  · intro hk
    let r := k % d
    let n := k / d
    have hr : r ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt _ hd)
    have he : r + d*n = k := Nat.mod_add_div k d
    have hin : r + d*n ∈ S := he.symm ▸ hk
    rcases lt_or_ge n (b r) with hn | hn
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr
        ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,hin⟩,he⟩⟩)
    · refine Or.inr ⟨(r+d*b r,d),Finset.mem_image.mpr
        ⟨r,Finset.mem_filter.mpr ⟨hr,(hb r n hn).mp hin⟩,rfl⟩,n-b r,?_⟩
      dsimp only
      rw [add_assoc, ← mul_add, Nat.add_sub_of_le hn, he]
  · rintro (hk | ⟨a,ha,j,rfl⟩)
    · obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp hk
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hn).2
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
      dsimp only
      rw [add_assoc, ← mul_add]
      exact (hb r _ (Nat.le_add_right _ _)).mpr (Finset.mem_filter.mp hr).2

/-- An embedding of at least the ambient dimension is locally onto.
In slice coordinates the complementary vector space has dimension zero. -/
lemma full_open {m d : ℕ} {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
    [ChartedSpace (Cn m) M] [ChartedSpace (Cn d) V] {i : V → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω i) (hd : m ≤ d) :
    IsOpen (Set.range i) := by
  obtain ⟨F,ht,hm,h⟩ := hi.isImmersion
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨v,rfl⟩
  obtain ⟨L⟩ := h v
  obtain ⟨e,he⟩ := L.property
  have : Module.Finite ℂ (Cn d × F) := Module.Finite.equiv e.symm.toLinearEquiv
  have : Module.Finite ℂ F := Module.Finite.of_injective (LinearMap.inr ℂ (Cn d) F)
    (Prod.mk_right_injective (0 : Cn d))
  have hf := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hf
  simp only [Cn, Module.finrank_pi, Fintype.card_fin] at hf
  have : Subsingleton F := Module.finrank_zero_iff.mp (show Module.finrank ℂ F = 0 by omega)
  let a := L.domChart
  let b := L.codChart
  have hv : v ∈ a.source := L.mem_domChart_source
  have hw : i v ∈ b.source := L.mem_codChart_source
  have chart (z : Cn d) (hz : z ∈ a.target) : b (i (a.symm z)) = e (z,0) := by
    apply he
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hz,z,rfl⟩
  let f := fun y => (e.symm (b y)).1
  have hfc : ContinuousAt f (i v) :=
    (e.symm.continuous.continuousAt.comp (b.continuousAt hw)).fst
  have hfv : f (i v) ∈ a.target := by
    have hh := chart (a v) (a.map_source hv)
    rw [a.left_inv hv] at hh
    unfold f
    rw [hh, e.symm_apply_apply]
    exact a.map_source hv
  filter_upwards [hfc (a.open_target.mem_nhds hfv), b.open_source.mem_nhds hw] with y hy hy'
  have hyz : f y ∈ a.target := hy
  refine ⟨a.symm (f y), b.injOn (L.source_subset_preimage_source (a.map_target hyz)) hy' ?_⟩
  rw [chart _ hyz, show (f y,(0 : F)) = e.symm (b y) from Prod.ext rfl (Subsingleton.elim _ _)]
  exact e.apply_symm_apply _

lemma pattern_of_collision {α : Type*} (u : ℕ → α) (S : Set ℕ)
    (hc : ¬Function.Injective u)
    (hs : ∀ a b, u a = u b → ∀ n : ℕ, a+n ∈ S → b+n ∈ S) :
    ReturnPattern S := by
  have he : ∃ a b, a < b ∧ u a = u b := by
    unfold Function.Injective at hc
    push Not at hc
    obtain ⟨a,b,hab,hn⟩ := hc
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a,b,h,hab⟩
    · exact ⟨b,a,h,hab.symm⟩
  obtain ⟨a,b,hab,heq⟩ := he
  let d := b-a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have step (x : ℕ) (hx : a ≤ x) (h : x ∈ S) : x+d ∈ S := by
    have hh := hs a b heq (x-a) (by rwa [Nat.add_sub_of_le hx])
    rwa [show b+(x-a) = x+d by unfold d; omega] at hh
  apply assemble_pattern S d hd
  intro r
  by_cases hf : {n : ℕ | r+d*n ∈ S}.Finite
  · exact Or.inl hf
  have hi : {n : ℕ | r+d*n ∈ S}.Infinite := hf
  obtain ⟨n,hn,hn'⟩ := hi.exists_gt a
  have hle : a ≤ r+d*n := by
    have : 1*n ≤ d*n := Nat.mul_le_mul_right _ hd
    omega
  right
  refine ⟨n,?_⟩
  intro k
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact step _ (by omega) ih

lemma clopen_pattern {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {f : X → X} (hf : Continuous f) (p : X)
    {V : Set X} (hV : IsClopen V) :
    ReturnPattern {n : ℕ | f^[n] p ∈ V} := by
  let u := fun n : ℕ => ConnectedComponents.mk (f^[n] p)
  have hc : ¬Function.Injective u := by
    obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite u
    exact fun h => hne (h he)
  refine pattern_of_collision u _ hc ?_
  intro a b hab n
  change f^[a+n] p ∈ V → f^[b+n] p ∈ V
  rw [Nat.add_comm a, Nat.add_comm b, Function.iterate_add_apply, Function.iterate_add_apply]
  intro hx
  have hcomp : connectedComponent (f^[a] p) = connectedComponent (f^[b] p) :=
    ConnectedComponents.coe_eq_coe.mp hab
  exact (hV.preimage (hf.iterate n)).connectedComponent_subset
    (x := f^[a] p) hx (show f^[b] p ∈ connectedComponent (f^[a] p) by
      rw [hcomp]; exact mem_connectedComponent)

lemma finite_pattern (S : Set ℕ) (hf : S.Finite) : ReturnPattern S := by
  exact ⟨hf.toFinset,∅,by simp,by simp⟩

lemma zero_target {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [ChartedSpace (Cn 0) V] : Finite V := by
  have : DiscreteTopology V := ChartedSpace.discreteTopology (Cn 0) V
  exact finite_of_compact_of_discrete

lemma exists_power {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Cn m) M]
    (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω) (d : ℕ) :
    ∃ ψ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω, (⇑ψ) = (⇑φ)^[d] := by
  induction d with
  | zero => exact ⟨Diffeomorph.refl _ _ _,rfl⟩
  | succ d ih =>
    obtain ⟨ψ,hψ⟩ := ih
    refine ⟨ψ.trans φ,?_⟩
    ext x
    change φ (ψ x) = _
    rw [hψ, Function.iterate_succ_apply']

/-- Extract a convergent triangular array inside the submanifold from
any bad array along the orbit. Use a least shift as the new time origin. -/
lemma incidence {X V : Type*} [TopologicalSpace V] [FirstCountableTopology V]
    [CompactSpace V] (f : X → X) (p : X) (i : V → X)
    (localTest : ∀ (v : ℕ → V) (z : V) (s : ℕ → ℕ),
      Filter.Tendsto v Filter.atTop (𝓝 z) →
      (∀ a b, b < a → f^[s b] (i (v a)) ∈ Set.range i) →
      ∃ a, f^[s a] (i (v a)) ∈ Set.range i) :
    ∀ x t : ℕ → ℕ, (∀ a b, b < a → f^[x a + t b] p ∈ Set.range i) →
      ∃ a, f^[x a + t a] p ∈ Set.range i := by
  classical
  intro x t h
  have he : ∃ n, ∃ j, t j = n := ⟨t 0,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec he
  have hle (n : ℕ) : t j ≤ t n := by
    rw [hj]
    exact Nat.find_min' he ⟨n,rfl⟩
  let a (n : ℕ) := j + 1 + n
  have hv (n : ℕ) : ∃ y : V, i y = f^[x (a n) + t j] p :=
    h (a n) j (by unfold a; omega)
  choose v hv' using hv
  obtain ⟨z,σ,hσ,hlim⟩ := CompactSpace.tendsto_subseq v
  let s := fun n => t (a (σ n)) - t j
  have key (m n : ℕ) : f^[s n] (i ((v ∘ σ) m)) = f^[x (a (σ m)) + t (a (σ n))] p := by
    rw [Function.comp_apply, hv', ← Function.iterate_add_apply]
    rw [Nat.add_comm (s n), Nat.add_assoc, show t j + s n = t (a (σ n)) from
      Nat.add_sub_of_le (hle _)]
  have ht (m n : ℕ) (hn : n < m) :
      f^[s n] (i ((v ∘ σ) m)) ∈ Set.range i := by
    rw [key]
    exact h _ _ (Nat.add_lt_add_left (hσ hn) _)
  obtain ⟨m,hm⟩ := localTest _ z s hlim ht
  rw [key] at hm
  exact ⟨_,hm⟩

/-- Apply a counting result that starts at a hit to any arithmetic
suborbit with infinitely many hits, shifting witnesses back to their indices. -/
lemma rebase {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Cn m) M]
    (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω) (p : M) (V : Set M)
    (hinj : Function.Injective (fun n : ℕ => (⇑φ)^[n] p)) :
    let P := fun A : Set ℕ => ∃ c : ℕ, ∀ B : ℕ, ∃ a m : ℕ, ∃ F : Finset ℕ,
          (∀ x ∈ F, x ∈ A ∧ a ≤ x ∧ x < a + m) ∧ m + B < c * F.card
    (∀ (ψ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω) (q : M), q ∈ V →
      Function.Injective (fun n : ℕ => (⇑ψ)^[n] q) →
      {n : ℕ | (⇑ψ)^[n] q ∈ V}.Infinite → P {n : ℕ | (⇑ψ)^[n] q ∈ V}) →
    ∀ d : ℕ, 0 < d → ∀ r : ℕ, {n : ℕ | (⇑φ)^[r + d*n] p ∈ V}.Infinite →
      P {n : ℕ | (⇑φ)^[r + d*n] p ∈ V} := by
  intro P h d hd r hi
  obtain ⟨b,hb⟩ := hi.nonempty
  obtain ⟨ψ,hψ⟩ := exists_power φ d
  let q := (⇑φ)^[r+d*b] p
  have key (n : ℕ) : (⇑ψ)^[n] q = (⇑φ)^[r+d*(b+n)] p := by
    unfold q
    rw [hψ, ← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mul_add,
      Nat.add_comm (d*n), Nat.add_assoc]
  have inj : Function.Injective (fun n : ℕ => (⇑ψ)^[n] q) := by
    intro n l he
    simp only [key] at he
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (hinj he)))
  have inf : {n : ℕ | (⇑ψ)^[n] q ∈ V}.Infinite := by
    intro hf
    obtain ⟨N,hN⟩ := hf.exists_le
    obtain ⟨l,hl,hl'⟩ := hi.exists_gt (b+N)
    have hm : (⇑ψ)^[l-b] q ∈ V := by
      rw [key, Nat.add_sub_of_le (by omega : b ≤ l)]
      exact hl
    have := hN _ hm
    omega
  obtain ⟨c,hc⟩ := h ψ q hb inj inf
  refine ⟨c,fun B => ?_⟩
  obtain ⟨a,m',F,hF,hbig⟩ := hc B
  refine ⟨b+a,m',F.image (b+·),?_,?_⟩
  · intro n hn
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hl₁,hl₂,hl₃⟩ := hF l hl
    refine ⟨?_,by omega,by omega⟩
    change (⇑ψ)^[l] q ∈ V at hl₁
    rwa [key] at hl₁
  · rwa [Finset.card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]

lemma small_case : H1 → H2 →
  ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Cn m) M] [IsManifold 𝓘(ℂ, Cn m) ω M],
    (∃ u : M → Cn m → ℝ, KahlerPotentials u) →
    ∀ (d : ℕ) (V : Type) [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
      [CompactSpace V] [ChartedSpace (Cn d) V] [IsManifold 𝓘(ℂ, Cn d) ω V]
      (i : V → M), Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω i →
    ∀ (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) M M ω) (p : M), p ∈ Set.range i →
      ReturnPattern {k : ℕ | (⇑φ)^[k] p ∈ Set.range i} := by
  intro h₁ h₂ m M _ _ _ _ _ _ hK d V _ _ _ _ _ _ i hi φ p _
  by_cases hc : Function.Injective (fun n : ℕ => (⇑φ)^[n] p)
  · by_cases hd : 0 < d
    · by_cases hd' : d < m
      · let S := {n : ℕ | (⇑φ)^[n] p ∈ Set.range i}
        have hinc := incidence (⇑φ) p i (h₁ m M hK d V i hi hd hd' φ)
        obtain ⟨k,hk,ht⟩ := density_tail S hinc
        have hden := rebase φ p (Set.range i) hc (h₂ m M hK d V i hi hd hd')
        refine assemble_pattern S k hk (fun r => ?_)
        by_cases hf : {n : ℕ | r + k*n ∈ S}.Finite
        · exact Or.inl hf
        · exact Or.inr (ht r (hden k hk r hf))
      · have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Cn m) M
        exact clopen_pattern φ.continuous p
          ⟨(isCompact_range hi.isEmbedding.continuous).isClosed, full_open hi (le_of_not_gt hd')⟩
    · have h0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst d
      have : Finite V := zero_target
      exact finite_pattern _ ((Set.finite_range i).preimage hc.injOn)
  · refine pattern_of_collision _ _ hc ?_
    intro a b hab n
    change (⇑φ)^[a+n] p ∈ Set.range i → (⇑φ)^[b+n] p ∈ Set.range i
    change (⇑φ)^[a] p = (⇑φ)^[b] p at hab
    rw [Nat.add_comm a, Nat.add_comm b, Function.iterate_add_apply, Function.iterate_add_apply, hab]
    exact id

/-- A second countable Hausdorff space has a copy in Type, by recording
which basic open sets contain a point. -/
lemma small_copy (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] :
    ∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty (Y ≃ₜ X) := by
  classical
  obtain ⟨b,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable b := Set.countable_coe_iff.mpr hc
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat b
  let f (x : X) : Set ℕ := {n | ∃ U : b, g U = n ∧ x ∈ U.val}
  have hf : Function.Injective f := by
    intro x y h
    apply Inseparable.eq
    apply hb.inseparable_iff.mpr
    intro U hU
    have mem (z : X) : z ∈ U ↔ g ⟨U,hU⟩ ∈ f z := by
      refine ⟨fun hz => ⟨⟨U,hU⟩,rfl,hz⟩,?_⟩
      rintro ⟨W,he,hw⟩
      rwa [hg he] at hw
    rw [mem x,mem y,h]
  have : Small.{0} X := small_of_injective hf
  let e := (equivShrink.{0} X).symm
  exact ⟨_,e.topologicalSpace,⟨e.homeomorph⟩⟩

lemma trans_cancel {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] (e : Y ≃ₜ X) (a b : OpenPartialHomeomorph X H) :
    (e.toOpenPartialHomeomorph.trans a).symm.trans (e.toOpenPartialHomeomorph.trans b) =
      a.symm.trans b := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change b (e (e.symm (a.symm x))) = b (a.symm x)
    rw [e.apply_symm_apply]
  · intro x
    change a (e (e.symm (b.symm x))) = a (b.symm x)
    rw [e.apply_symm_apply]
  · ext x
    change ((x ∈ a.target ∧ a.symm x ∈ Set.univ) ∧
      e.symm (a.symm x) ∈ Set.univ ∧ e (e.symm (a.symm x)) ∈ b.source) ↔
      x ∈ a.target ∧ a.symm x ∈ b.source
    simp

lemma pull_atlas {m : ℕ} {X : Type*} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (Cn m) X] [IsManifold 𝓘(ℂ, Cn m) ω X]
    (e : Y ≃ₜ X) :
    ∃ _ : ChartedSpace (Cn m) Y, IsManifold 𝓘(ℂ, Cn m) ω Y ∧
      (∀ y : Y, chartAt (Cn m) y =
        e.toOpenPartialHomeomorph.trans (chartAt (Cn m) (e y))) ∧
      (∀ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn m) ω X,
        e.toOpenPartialHomeomorph.trans c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn m) ω Y) := by
  let t := fun a : OpenPartialHomeomorph X (Cn m) => e.toOpenPartialHomeomorph.trans a
  let : ChartedSpace (Cn m) Y :=
    ⟨t '' (atlas (Cn m) X), fun y => t (chartAt (Cn m) (e y)),
      fun y => ⟨Set.mem_univ _,mem_chart_source _ _⟩,
      fun y => ⟨_,chart_mem_atlas _ _,rfl⟩⟩
  refine ⟨inferInstance,?_,fun _ => rfl,?_⟩
  · refine IsManifold.mk (toHasGroupoid := ⟨?_⟩)
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    unfold t
    rw [trans_cancel]
    exact StructureGroupoid.compatible _ ha hb
  · intro c hc
    rintro _ ⟨a,ha,rfl⟩
    unfold t
    rw [trans_cancel, trans_cancel]
    exact hc _ ha

lemma pull_smooth {m : ℕ} {X : Type*} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (Cn m) X] [ChartedSpace (Cn m) Y]
    (e : Y ≃ₜ X)
    (hchart : ∀ y : Y, chartAt (Cn m) y =
      e.toOpenPartialHomeomorph.trans (chartAt (Cn m) (e y)))
    {f : X → X} (hf : ContMDiff 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) ω f) :
    ContMDiff 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) ω (e.symm ∘ f ∘ e) := by
  intro y
  apply contMDiffAt_iff.mpr
  refine ⟨(e.symm.continuous.comp (hf.continuous.comp e.continuous)).continuousAt,?_⟩
  have h := (contMDiffAt_iff.mp (hf (e y))).2
  simp only [extChartAt, hchart, Function.comp_apply, e.apply_symm_apply,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm] at h ⊢
  convert h using 1
  funext z
  change chartAt (Cn m) (f (e y))
    (e (e.symm (f (e (e.symm ((chartAt (Cn m) (e y)).symm z)))))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]
  rfl
  rfl

lemma pull_auto {m : ℕ} {X : Type*} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (Cn m) X] [ChartedSpace (Cn m) Y]
    (e : Y ≃ₜ X)
    (hchart : ∀ y : Y, chartAt (Cn m) y =
      e.toOpenPartialHomeomorph.trans (chartAt (Cn m) (e y)))
    (φ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) X X ω) :
    ∃ ψ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) Y Y ω,
      ∀ (n : ℕ) (p : X), e ((⇑ψ)^[n] (e.symm p)) = (⇑φ)^[n] p := by
  let ψ : Diffeomorph 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn m) Y Y ω :=
    ⟨(e.toEquiv.trans φ.toEquiv).trans e.symm.toEquiv, pull_smooth e hchart φ.contMDiff_toFun,
      pull_smooth e hchart φ.contMDiff_invFun⟩
  refine ⟨ψ,?_⟩
  intro n p
  induction n with
  | zero => exact e.apply_symm_apply _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (⇑φ)]
    change e (e.symm (φ (e ((⇑ψ)^[n] (e.symm p))))) = _
    rw [e.apply_symm_apply, ih]

lemma pull_embedding {m d : ℕ} {X V : Type*} {Y W : Type}
    [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Cn m) X] [ChartedSpace (Cn d) V]
    [ChartedSpace (Cn m) Y] [ChartedSpace (Cn d) W]
    (e : Y ≃ₜ X) (a : W ≃ₜ V)
    (he : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn m) ω X,
      e.toOpenPartialHomeomorph.trans c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn m) ω Y)
    (ha : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn d) ω V,
      a.toOpenPartialHomeomorph.trans c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn d) ω W)
    {i : V → X} (hi : Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω i) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Cn d) 𝓘(ℂ, Cn m) ω (e.symm ∘ i ∘ a) := by
  refine ⟨?_,e.symm.isEmbedding.comp (hi.isEmbedding.comp a.isEmbedding)⟩
  obtain ⟨F,ht,hm,h⟩ := hi.isImmersion
  refine ⟨F,ht,hm,?_⟩
  intro w
  obtain ⟨L⟩ := h (a w)
  let b := L.domChart
  let c := L.codChart
  refine ⟨⟨a.toOpenPartialHomeomorph.trans b,e.toOpenPartialHomeomorph.trans c,
    ⟨Set.mem_univ _,L.mem_domChart_source⟩, ⟨Set.mem_univ _,?_⟩,
    ha _ L.domChart_mem_maximalAtlas,he _ L.codChart_mem_maximalAtlas,?_,?_⟩⟩
  · change e (e.symm (i (a w))) ∈ c.source
    rw [e.apply_symm_apply]
    exact L.mem_codChart_source
  · intro z hz
    refine ⟨Set.mem_univ _,?_⟩
    change e (e.symm (i (a z))) ∈ c.source
    rw [e.apply_symm_apply]
    exact L.source_subset_preimage_source hz.2
  · obtain ⟨g,hg⟩ := L.property
    refine ⟨g,?_⟩
    intro z hz
    rw [OpenPartialHomeomorph.extend_target] at hz
    have hz' : z ∈ b.target := hz.1.1
    have hg' : c (i (b.symm z)) = g (z,0) := by
      apply hg
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hz',z,rfl⟩
    change c (e (e.symm (i (a (a.symm (b.symm z)))))) = g (z,0)
    rwa [e.apply_symm_apply,a.apply_symm_apply]

lemma pull_potentials {m : ℕ} {X : Type*} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (Cn m) X] [ChartedSpace (Cn m) Y]
    (e : Y ≃ₜ X)
    (hchart : ∀ y : Y, chartAt (Cn m) y =
      e.toOpenPartialHomeomorph.trans (chartAt (Cn m) (e y)))
    (h : ∃ u : X → Cn m → ℝ, KahlerPotentials u) :
    ∃ u : Y → Cn m → ℝ, KahlerPotentials u := by
  obtain ⟨u,hu,hv⟩ := h
  have ht (p : Y) : (chartAt (Cn m) p).target = (chartAt (Cn m) (e p)).target := by
    rw [hchart,OpenPartialHomeomorph.trans_target]
    exact Set.inter_univ _
  refine ⟨u ∘ e,?_,?_⟩
  · intro p
    rw [ht]
    exact hu (e p)
  · intro p q z hz hp v w
    rw [ht] at hz
    rw [hchart,hchart] at hp
    have hm : e (e.symm ((chartAt (Cn m) (e p)).symm z)) ∈
        (chartAt (Cn m) (e q)).source := hp.2
    rw [e.apply_symm_apply] at hm
    have hf : (fun x => (chartAt (Cn m) q) ((chartAt (Cn m) p).symm x)) =
        (fun x => (chartAt (Cn m) (e q)) ((chartAt (Cn m) (e p)).symm x)) := by
      funext x
      rw [hchart,hchart]
      change chartAt (Cn m) (e q) (e (e.symm ((chartAt (Cn m) (e p)).symm x))) = _
      rw [e.apply_symm_apply]
    rw [hf]
    exact hv (e p) (e q) z hz hm v w

theorem main : H1 → H2 → type_of% @OMA.S_mo_228996.main := by
  intro h₁ h₂ m M _ _ _ _ _ _ hK d V _ _ _ _ _ _ i hi φ p hp
  obtain ⟨Y,tY,⟨e⟩⟩ := small_copy M
  obtain ⟨W,tW,⟨a⟩⟩ := small_copy V
  have : CompactSpace Y := e.symm.compactSpace
  have : T2Space Y := e.symm.t2Space
  have : SecondCountableTopology Y := e.secondCountableTopology
  have : CompactSpace W := a.symm.compactSpace
  have : T2Space W := a.symm.t2Space
  have : SecondCountableTopology W := a.secondCountableTopology
  obtain ⟨cY,mY,chartY,atlasY⟩ := pull_atlas (m := m) e
  obtain ⟨cW,mW,_,atlasW⟩ := pull_atlas (m := d) a
  obtain ⟨ψ,hψ⟩ := pull_auto e chartY φ
  have emb := pull_embedding e a atlasY atlasW hi
  have kY := pull_potentials e chartY hK
  have mem (y : Y) : y ∈ Set.range (e.symm ∘ i ∘ a) ↔ e y ∈ Set.range i := by
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨a w,(e.apply_symm_apply _).symm⟩
    · rintro ⟨v,hv⟩
      exact ⟨a.symm v,by simp only [Function.comp_apply, a.apply_symm_apply, hv,
        e.symm_apply_apply]⟩
  have hp' := (mem (e.symm p)).mpr (by rwa [e.apply_symm_apply])
  have ans := small_case h₁ h₂ m Y kY d W _ emb ψ (e.symm p) hp'
  simpa only [mem,hψ] using ans

end OMA.R_mo_228996_R1
