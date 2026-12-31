import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1

-- Reduction fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H1.R1 of step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H1
-- Credit: @0thomas
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400483
-- The simultaneous dual certificate is due to @bigdog69-lab.

open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1
open Finset

open private JohnsonGenerating.Word JohnsonGenerating.Tensor JohnsonGenerating.Vertex
  JohnsonGenerating.wordSize JohnsonGenerating.wordDist JohnsonGenerating.joint
  JohnsonGenerating.A JohnsonGenerating.orbit JohnsonGenerating.gram JohnsonGenerating.realInner
  JohnsonGenerating.signedAct JohnsonGenerating.permVertex JohnsonGenerating.baseVertex
  JohnsonGenerating.triple JohnsonGenerating.exchange JohnsonGenerating.ev
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open JohnsonGenerating Matrix

open private JohnsonGenerating.bit JohnsonGenerating.lost
  FermionNetworkScale.scale FermionTensorNetwork.lengths FermionTensorNetwork.network
  FermionTensorNetwork.RowSize FermionTensorNetwork.permShape FermionNineData.sh
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open FermionJoint FermionTensorNetwork FermionNetworkScale FermionNineData
open FermionComplement FermionNetworkWords

/- The network and the simultaneous physical row lemma are
adapted from FermionJoint.parameters, @bigdog69-lab with OpenAI Codex,
December 2026, PR 400483, released under Apache 2.0. They build on the
parent of @mrjohnson27, Aquila §8, https://hexagonmath.org/2612.05730
and the parity observation of @retiredrats. We expose the actual network
function D and dJoint to relate new nonnegative squares across cuts. -/
open private JohnsonGenerating.lastEmbed FermionComplement.cutFlip FermionNetworkWords.concat3
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open BigOperators

/- Eliminate the orbital dimension and the alternating tensor.
Each remaining implication concerns one real array of finite support.
F records contraction values on triples, with a nonnegative Johnson
expansion on every row. The additional inequalities test sums of squares
formed from two cut sizes c and k. The intermediate overlaps 0 < b < c between
these sizes cancel precisely when B vanishes there. The kernel K counts
subsets by their sizes in the four regions made by two fixed subsets.
These tests can be used one at a time, with rational h, u and v. Only the
entries from 0 to c of either weight function occur.

For H1 test the two sizes c = 1 and c = 5. For H2 to H4 also use c = 7.
A sufficient certificate is a positive linear combination of these tests,
row inequalities and the lower bounds on the last row weights. Match the
coefficients of C n k - F k 0 0 up to permutation, using F 0 0 0 = 1.
The local proof of each case uses only integral weights u, v and h. -/

def H1 : Prop :=
  ∀ k : ℕ, 34 ≤ k → k ≤ 35 →
  let n := k+k
  let C (r s : ℕ) : ℝ := r.choose s
  ∀ F : ℕ → ℕ → ℕ → ℝ,
    (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
    F 0 0 0=1 →
    (∀ x y z, F x y z=F y x z) →
    (∀ x y z, F x y z=F x z y) →
    (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
    (∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      let L (p : ℕ) (f : ℕ → ℝ) :=
        ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
      let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
        ∑ a ∈ range (c+1), C (p-b) a *
          ∑ i ∈ range (c-a+1), C b i *
            ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
              (let j := c-(a+i+t)
               C (n-q-b) j * (f (t+j) * g (i+j)))
      let R (p : ℕ) (f : ℕ → ℝ) :=
        (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
      let B := K c k u v
      (∀ b, 0<b → b<c → B b=0) →
      0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
        2*h * (L k v * F 0 0 k / C n k) + R c u + R k v +
        2*((B 0 + B c) * F 0 c k / (C n c * C n k))) →
    F k 0 0 ≤ C n k

def H2 : Prop :=
  let k : ℕ := 36
  let n := k+k
  let C (r s : ℕ) : ℝ := r.choose s
  ∀ F : ℕ → ℕ → ℕ → ℝ,
    (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
    F 0 0 0=1 →
    (∀ x y z, F x y z=F y x z) →
    (∀ x y z, F x y z=F x z y) →
    (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
    (∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      let L (p : ℕ) (f : ℕ → ℝ) :=
        ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
      let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
        ∑ a ∈ range (c+1), C (p-b) a *
          ∑ i ∈ range (c-a+1), C b i *
            ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
              (let j := c-(a+i+t)
               C (n-q-b) j * (f (t+j) * g (i+j)))
      let R (p : ℕ) (f : ℕ → ℝ) :=
        (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
      let B := K c k u v
      (∀ b, 0<b → b<c → B b=0) →
      0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
        2*h * (L k v * F 0 0 k / C n k) + R c u + R k v +
        2*((B 0 + B c) * F 0 c k / (C n c * C n k))) →
    F k 0 0 ≤ C n k

def H3 : Prop :=
  let k : ℕ := 37
  let n := k+k
  let C (r s : ℕ) : ℝ := r.choose s
  ∀ F : ℕ → ℕ → ℕ → ℝ,
    (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
    F 0 0 0=1 →
    (∀ x y z, F x y z=F y x z) →
    (∀ x y z, F x y z=F x z y) →
    (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
    (∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      let L (p : ℕ) (f : ℕ → ℝ) :=
        ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
      let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
        ∑ a ∈ range (c+1), C (p-b) a *
          ∑ i ∈ range (c-a+1), C b i *
            ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
              (let j := c-(a+i+t)
               C (n-q-b) j * (f (t+j) * g (i+j)))
      let R (p : ℕ) (f : ℕ → ℝ) :=
        (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
      let B := K c k u v
      (∀ b, 0<b → b<c → B b=0) →
      0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
        2*h * (L k v * F 0 0 k / C n k) + R c u + R k v +
        2*((B 0 + B c) * F 0 c k / (C n c * C n k))) →
    F k 0 0 ≤ C n k

def H4 : Prop :=
  let k : ℕ := 38
  let n := k+k
  let C (r s : ℕ) : ℝ := r.choose s
  ∀ F : ℕ → ℕ → ℕ → ℝ,
    (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
    F 0 0 0=1 →
    (∀ x y z, F x y z=F y x z) →
    (∀ x y z, F x y z=F x z y) →
    (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
    (∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      let L (p : ℕ) (f : ℕ → ℝ) :=
        ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
      let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
        ∑ a ∈ range (c+1), C (p-b) a *
          ∑ i ∈ range (c-a+1), C b i *
            ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
              (let j := c-(a+i+t)
               C (n-q-b) j * (f (t+j) * g (i+j)))
      let R (p : ℕ) (f : ℕ → ℝ) :=
        (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
      let B := K c k u v
      (∀ b, 0<b → b<c → B b=0) →
      0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
        2*h * (L k v * F 0 0 k / C n k) + R c u + R k v +
        2*((B 0 + B c) * F 0 c k / (C n c * C n k))) →
    F k 0 0 ≤ C n k

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 18000 in
/-- The contraction network is symmetric and has the Johnson matrix entries. -/
theorem network_entries :
  let D {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
    if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
      (FermionNetworkScale.scale n (n-r) c b : ℝ) *
        (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
          (lengths_symmetric n (n-r) c b) (ordered_size h)).re
    else 0

  let jointM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
      (c : Fin (k+1)) (hk : c.val ≤ a) (b : Fin (k+1)) : ℝ :=
    let F := JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let π:=JohnsonGenerating.exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
    (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2))
  (∀ {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (_ha : Antisymmetric Ψ) (r c b : ℕ),
      D Ψ r c b = D Ψ r b c) ∧
  (∀ {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (_ha : Antisymmetric Ψ) (r c b : ℕ),
      D Ψ r c b = D Ψ c r b) ∧
  (∀ {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (_ha : Antisymmetric Ψ)
      (c : Fin (k+1)) (hc : c.val ≤ a) (b : Fin (k+1)),
      D Ψ a c.val b.val = jointM Ψ c hc b) := by
  intro D jointM
  have d23 {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (r c b : ℕ) :
      D Ψ r c b = D Ψ r b c := by
    unfold D
    by_cases h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n
    · have h' : r+b ≤ n ∧ r+c ≤ n ∧ b+c ≤ n := by omega
      rw [dif_pos h,dif_pos h',scale_symm n (n-r) c b]
      have hh := network_perm Ψ ha _ (lengths_symmetric _ _ _ _) (ordered_size h) (Equiv.swap (0:Fin 3) 2)
      rw [hh.symm.trans (network_shape_congr Ψ _ _ _ (lengths_symmetric _ _ _ _) _ (ordered_size h') (lengths_flip n (n-r) c b))]
    · rw [dif_neg h,dif_neg (by omega : ¬ (r+b ≤ n ∧ r+c ≤ n ∧ b+c ≤ n))]

  have d12 {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (r c b : ℕ) :
      D Ψ r c b = D Ψ c r b := by
    unfold D
    by_cases h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n
    · have h' : c+r ≤ n ∧ c+b ≤ n ∧ r+b ≤ n := by omega
      rw [dif_pos h,dif_pos h',number_swap h.1]
      have e : FermionTensorNetwork.permShape (FermionTensorNetwork.lengths n (n-r) c b)
          (Equiv.swap (0:Fin 3) 1) = FermionTensorNetwork.lengths n (n-c) r b := by
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [FermionTensorNetwork.permShape,FermionTensorNetwork.lengths,Equiv.swap_apply_def] <;> omega
      have hh := network_perm Ψ ha _ (lengths_symmetric _ _ _ _) (ordered_size h) (Equiv.swap (0:Fin 3) 1)
      rw [hh.symm.trans (network_shape_congr Ψ _ _ _ (lengths_symmetric _ _ _ _) _ (ordered_size h') e)]
    · rw [dif_neg h,dif_neg (by omega : ¬ (c+r ≤ n ∧ c+b ≤ n ∧ r+b ≤ n))]

  have dJoint {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (c : Fin (k+1)) (hc : c.val ≤ a) (b : Fin (k+1)) :
      D Ψ a c.val b.val = jointM Ψ c hc b := by
    have hc' : c.val ≤ k := by omega
    have hb' : b.val ≤ k := by omega
    have h : a+c.val ≤ k+a ∧ a+b.val ≤ k+a ∧ c.val+b.val ≤ k+a := by omega
    unfold D jointM
    rw [dif_pos h]
    dsimp only
    rw [joint_swap_equals_network hc hc' hb' Ψ ha]
    have hh := network_shape_congr Ψ (FermionNineData.sh k a c.val b.val)
      (FermionTensorNetwork.lengths (k+a) (k+a-a) c.val b.val)
      (sh_symmetric k a c.val b.val) (lengths_symmetric _ _ _ _)
      (joint_sh_size k a c.val b.val hc hc' hb') (ordered_size h) (by
        rw [Nat.add_sub_cancel,sh_eq])
    rw [hh,show FermionNetworkScale.scale (k+a) (k+a-a) c.val b.val =
        FermionNetworkScale.scale (k+a) k c.val b.val by rw [Nat.add_sub_cancel]]
  exact ⟨@d23, @d12, @dJoint⟩

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 18000 in
/-- Johnson weights for every admissible row of the physical array. -/
theorem physical_rows :
  let D {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
    if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
      (FermionNetworkScale.scale n (n-r) c b : ℝ) *
        (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
          (lengths_symmetric n (n-r) c b) (ordered_size h)).re
    else 0
  (∀ {p q e : ℕ} (Φ : (Fin (p+q) → Fin e) → ℂ)
      (_hanti : Antisymmetric Φ) (_hunit : ∑ f, ‖Φ f‖^2=1),
      let F := D Φ
      F 0 0 0=1 ∧
      F q 0 0 = ((p+q).choose p:ℝ)^2 * purity Φ ∧
      (∀ x y z : ℕ, F x y z = F y x z) ∧
      (∀ x y z : ℕ, F x y z = F x z y) ∧
      ∀ m y : ℕ, m+y=p+q → ∀ x : Fin (m+1), x.val ≤ y →
        ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
          (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
          (x.val=m → 2*F y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
          (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) := by
  intro D
  let jointM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
      (c : Fin (k+1)) (hk : c.val ≤ a) (b : Fin (k+1)) : ℝ :=
    let F := JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let π:=JohnsonGenerating.exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
    (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2))

  obtain ⟨d23, d12, dJoint⟩ :
    (∀ {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (_ha : Antisymmetric Ψ) (r c b : ℕ),
        D Ψ r c b = D Ψ r b c) ∧
    (∀ {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (_ha : Antisymmetric Ψ) (r c b : ℕ),
        D Ψ r c b = D Ψ c r b) ∧
    (∀ {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (_ha : Antisymmetric Ψ)
        (c : Fin (k+1)) (hc : c.val ≤ a) (b : Fin (k+1)),
        D Ψ a c.val b.val = jointM Ψ c hc b) := network_entries

  /- All cuts are encoded in one symmetric array, with the same
  normalization, tangent and parity identities on every admissible row. -/
  have swap_parameters {p q e : ℕ} (Φ : (Fin (p+q) → Fin e) → ℂ)
      (hanti : Antisymmetric Φ) (hunit : ∑ f, ‖Φ f‖^2=1) :
      let F := D Φ
      F 0 0 0=1 ∧
      F q 0 0 = ((p+q).choose p:ℝ)^2 * purity Φ ∧
      (∀ x y z : ℕ, F x y z = F y x z) ∧
      (∀ x y z : ℕ, F x y z = F x z y) ∧
      ∀ m y : ℕ, m+y=p+q → ∀ x : Fin (m+1), x.val ≤ y →
        ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
          (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
          (x.val=m → 2*F y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
          (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0) := by

    /- Exact nonnegative coefficient weights for the physical swap expectation
     for every c, at all orbital dimensions and cuts. -/
    have jointWeights {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
        (c : Fin (k+1)) (hk : c.val ≤ a) :
        ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧
          (∀ b : Fin (k+1), (((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)/(Fintype.card (JohnsonGenerating.Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(JohnsonGenerating.gram (JohnsonGenerating.baseVertex k (k+a-c.val)) (JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt))*JohnsonGenerating.A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
          (∀ b : Fin (k+1),jointM Ψ c hk b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) := by
      let m:=k+a-c.val
      have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
      have hm : k ≤ m := by dsimp [m]; omega
      let base := JohnsonGenerating.baseVertex k m
      let F := JohnsonGenerating.triple Ψ c.val hc
      let G:=JohnsonGenerating.gram base F
      let Nc : ℝ := ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)
      let Nv : ℝ := Fintype.card (JohnsonGenerating.Vertex (k+m) k)
      let : Nonempty (JohnsonGenerating.Vertex (k+m) k) := ⟨base⟩
      have hNv : 0 < Nv := by dsimp [Nv]; exact_mod_cast Fintype.card_pos
      have hNc : 0 ≤ Nc := by dsimp [Nc]; positivity
      have hF := triple_stabilizer Ψ ha c.val hc
      have hG := triple_gram Ψ ha c.val hc
      obtain ⟨u,hu,hw⟩ := signedWeights k a c hk G hG.1 (Nc/Nv) (div_nonneg hNc hNv.le)
      refine ⟨u,hu,hw,fun b=>?_⟩
      have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
      have hb' : b.val ≤ m := hb.trans hm
      let π := JohnsonGenerating.exchange k m b.val hb hb'
      have hd : JohnsonGenerating.wordDist base.val (JohnsonGenerating.permVertex π base).val=b.val := exchange_distance k m b.val hb hb'
      have ht := trace_valency hm b.val G hG.2 base (JohnsonGenerating.permVertex π base) hd
      have hg := exchange_gram b.val hb hb' F hF
      rw [← hw b,ht]
      change jointM Ψ c hk b = Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.gram (JohnsonGenerating.baseVertex k m) F (JohnsonGenerating.baseVertex k m) (JohnsonGenerating.permVertex π (JohnsonGenerating.baseVertex k m)))
      rw [hg]
      have hsign : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
      unfold jointM FermionNetworkScale.scale
      push_cast
      change ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) = _
      have he : Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*((-1:ℝ)^b.val*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)))) =
          Nc*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) := by
        calc
          _ = (Nc/Nv*Nv)*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hNv.ne',hsign,mul_one]
      rw [he]

    have firstD {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
        (hn : ∑ f, ‖Ψ f‖^2=1) :
        D Ψ a 0 0 = ((k+a).choose k:ℝ)^2 * purity Ψ := by
      obtain ⟨u,_,ht,hj⟩ := jointWeights Ψ ha 0 (Nat.zero_le a)
      have hp : ((k+a).choose k:ℝ)^2*purity Ψ=∑ i,u i := by
        apply first_row_total Ψ hn u
        intro b
        have h := ht b
        have he : ((k+a).choose k:ℝ)^2*(k.choose (0:Fin (k+1)).val:ℝ)*
            ((k+a).choose (0:Fin (k+1)).val:ℝ)=((k+a).choose k:ℝ)^2 := by simp
        rw [he] at h
        exact h
      rw [show D Ψ a 0 0=jointM Ψ 0 (Nat.zero_le a) 0 from dJoint Ψ ha 0 (Nat.zero_le a) 0,hj,hp]
      simp [V_zero]

    have normD {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ)
        (hn : ∑ f, ‖Ψ f‖^2=1) : D Ψ 0 0 0=1 := by
      have h:=firstD (k:=n) (a:=0) Ψ ha hn
      rw [pure_whole Ψ hn] at h
      simpa using h

    /- Expansion in the common tensor, including a tangent inequality at
    the terminal row. Here u includes the full nine-word scalar factor. -/
    have rowWeights {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
        (hn : ∑ f, ‖Ψ f‖^2=1) (c : Fin (k+1)) (hc : c.val ≤ a) :
        ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
          (∀ b : Fin (k+1), D Ψ a c.val b.val=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
          (c.val=k → 2*D Ψ a 0 0 - ((k+a).choose a : ℝ) ≤ u (Fin.last k)) := by
      obtain ⟨u,hu,ht,hj⟩ := jointWeights Ψ ha c hc
      refine ⟨u,hu,fun b => (dJoint Ψ ha c hc b).trans (hj b),?_⟩
      intro h
      have hlast : c=Fin.last k := Fin.ext h
      subst c
      let C : ℝ := ((k+a).choose k : ℝ)
      have hC : 0 ≤ C := by unfold C; positivity
      let c := Fin.last k
      let base:=JohnsonGenerating.baseVertex k (k+a-c.val)
      let F:=JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
      let ψ := JohnsonGenerating.lastEmbed Ψ
      have huLast := last_weight_from_overlap (k:=k) (a:=a) c hc base F ψ
        (lastEmbed_antisymmetric Ψ ha) (lastEmbed_norm Ψ hn) (C^3) (by positivity) u (by
          intro b
          have hb:=ht b
          have he : ((k+a).choose k:ℝ)^2*(k.choose (Fin.last k).val:ℝ)*
              ((k+a).choose (Fin.last k).val:ℝ)=C^3 := by simp [C,pow_succ,mul_assoc]
          rw [he] at hb
          exact hb)
      change C^3*(JohnsonGenerating.realInner (JohnsonGenerating.lastEmbed Ψ)
        (JohnsonGenerating.triple Ψ k (le_refl k)))^2 ≤ u (Fin.last k) at huLast
      rw [lastEmbed_overlap] at huLast
      rw [firstD Ψ ha hn,← Nat.choose_symm_add]
      change 2*(C^2*purity Ψ)-C ≤ _
      apply le_trans _ huLast
      nlinarith only [mul_nonneg hC (sq_nonneg (C*purity Ψ-1))]

    have parityD {k a d : ℕ} (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ) :
        D Ψ a a k = (-1:ℝ)^a * D Ψ a a 0 := by
      let c : Fin (k+1) := ⟨a,by omega⟩
      rw [show D Ψ a a k=jointM Ψ c (le_refl a) (Fin.last k) from dJoint Ψ ha c (le_refl a) (Fin.last k),
          show D Ψ a a 0=jointM Ψ c (le_refl a) 0 from dJoint Ψ ha c (le_refl a) 0]
      unfold jointM
      dsimp only [c,Fin.val_last,Fin.val_zero]
      have hs : FermionNetworkScale.scale (k+a) k a k = FermionNetworkScale.scale (k+a) k a 0 := by
        simp [FermionNetworkScale.scale]
      rw [hs,no_turn,mul_left_comm]
      congr 1
      unfold JohnsonGenerating.realInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      dsimp only
      rw [full_turn h Ψ ha]
      simp only [Equiv.Perm.coe_one, Function.comp_id, Prod.mk.eta]
      have hr : (-1:ℂ)^a = (((-1:ℝ)^a:ℝ):ℂ) := by push_cast; rfl
      rw [hr,mul_left_comm,Complex.re_ofReal_mul]

    have parity_mass {d : ℕ} {m y : ℕ} (Ψ : (Fin (m+y) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
        (x : Fin (m+1)) (u : Fin (m+1) → ℝ) (hu : ∀ i, 0 ≤ u i)
        (hw : ∀ b : Fin (m+1), D Ψ y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ))
        (i : Fin (m+1)) (h : x.val=y ∧ i.val%2 ≠ x.val%2) : u i=0 := by
      have hy : y ≤ m := by omega
      have hp : D Ψ y x.val (Fin.last m).val=(-1:ℝ)^y * D Ψ y x.val (0 : Fin (m+1)).val := by
        rw [h.1]
        exact parityD hy Ψ ha
      rw [hw,hw] at hp
      simp only [V_zero,Int.cast_one,mul_one,v_end m y x _ h.1.symm,
        Int.cast_pow,Int.cast_neg] at hp
      have zero : ∑ t, u t * (1-(-1:ℝ)^y*(-1:ℝ)^t.val) = 0 := by
        simp_rw [mul_sub,mul_one,show ∀ t, u t*((-1:ℝ)^y*(-1:ℝ)^t.val)=
          (-1:ℝ)^y*(u t*(-1:ℝ)^t.val) from fun _=>by ring]
        rw [sum_sub_distrib,← Finset.mul_sum,hp]
        rw [parity_pow]
        split <;> ring
      have hn (t : Fin (m+1)) (_ : t ∈ univ) :
          0 ≤ u t*(1-(-1:ℝ)^y*(-1:ℝ)^t.val) := by
        apply mul_nonneg (hu _)
        rw [parity_pow,parity_pow]
        split <;> split <;> norm_num
      have eq := (Finset.sum_eq_zero_iff_of_nonneg hn).mp zero i (mem_univ _)
      rw [parity_pow,parity_pow] at eq
      split at eq <;> split at eq <;> first | omega | linarith
    refine ⟨normD Φ hanti hunit, firstD Φ hanti hunit, d12 Φ hanti, d23 Φ hanti, ?_⟩
    intro m y he x hx
    have hh {n : ℕ} (heq : m+y=n) (Ψ : (Fin n → Fin e) → ℂ)
        (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
        ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
          (∀ b : Fin (m+1), D Ψ y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
          (x.val=m → 2*D Ψ y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
          (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0) := by
      subst n
      obtain ⟨u,hu,hw,ht⟩ := rowWeights Ψ ha hn x hx
      exact ⟨u,hu,hw,ht,parity_mass Ψ ha x u hu hw⟩
    exact hh he Φ hanti hunit
  exact @swap_parameters

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 18000 in
/-- Pairings for equal cut sizes, a single cut and nested cuts. -/
theorem swap_inner_products :
  let D {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
    if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
      (FermionNetworkScale.scale n (n-r) c b : ℝ) *
        (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
          (lengths_symmetric n (n-r) c b) (ordered_size h)).re
    else 0

  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ

  let mix {n d : ℕ} (P : JohnsonGenerating.Word n) (f g : Fin n → Fin d) : Fin n → Fin d :=
    fun i => if P i then g i else f i

  let swapT {n d : ℕ} (ψ : Amp n d) (P : JohnsonGenerating.Word n) : Amp n d :=
    fun f => ∑ g, ψ (mix P g f) * ψ (mix P f g) * star (ψ g)

  let ip {n d : ℕ} (f g : Amp n d) : ℝ :=
    ∑ w, (star (f w)*g w).re
  (∀ {r a d : ℕ} (ψ : Amp (r+a) d) (_ha : Antisymmetric ψ)
      (_hr : r ≤ a) (b : ℕ) (P Q : JohnsonGenerating.Vertex (r+a) r) (_hd : JohnsonGenerating.wordDist P.val Q.val=b),
      ((r+a).choose r:ℝ)^3 * (r.choose b:ℝ) * (a.choose b:ℝ) *
        ip (swapT ψ P.val) (swapT ψ Q.val) = (-1:ℝ)^b * D ψ a r b) ∧
  (∀ {n r d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
      (_hn : ∑ f, ‖ψ f‖^2=1) (P : JohnsonGenerating.Vertex n r),
      (n.choose r:ℝ)^2 * ip ψ (swapT ψ P.val) = D ψ 0 0 r) ∧
  (∀ {k c d : ℕ} (ψ : Amp (k+k) d) (_ha : Antisymmetric ψ)
      (_hk : c ≤ k) (P : JohnsonGenerating.Vertex (k+k) c) (Q : JohnsonGenerating.Vertex (k+k) k)
      (_hb : JohnsonGenerating.wordDist P.val Q.val = 0 ∨ JohnsonGenerating.wordDist P.val Q.val = c),
      ((k+k).choose k:ℝ)^2 * (k.choose c:ℝ) * ((k+k).choose c:ℝ) *
        ip (swapT ψ P.val) (swapT ψ Q.val) = D ψ 0 c k) := by
  intro D Amp mix swapT ip
  let jointM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
      (c : Fin (k+1)) (hk : c.val ≤ a) (b : Fin (k+1)) : ℝ :=
    let F := JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let π:=JohnsonGenerating.exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
    (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2))

  obtain ⟨d23, d12, dJoint⟩ :
    (∀ {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (_ha : Antisymmetric Ψ) (r c b : ℕ),
        D Ψ r c b = D Ψ r b c) ∧
    (∀ {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (_ha : Antisymmetric Ψ) (r c b : ℕ),
        D Ψ r c b = D Ψ c r b) ∧
    (∀ {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (_ha : Antisymmetric Ψ)
        (c : Fin (k+1)) (hc : c.val ≤ a) (b : Fin (k+1)),
        D Ψ a c.val b.val = jointM Ψ c hc b) := network_entries

  let negW {n : ℕ} (P : JohnsonGenerating.Word n) : JohnsonGenerating.Word n := fun i => !P i

  have swap_compl {n d : ℕ} (ψ : Amp n d) (P : JohnsonGenerating.Word n) :
      swapT ψ (negW P) = swapT ψ P := by
    have he (f g : Fin n → Fin d) : mix (negW P) f g = mix P g f := by
      funext j
      cases h : P j <;> simp [mix,negW,h]
    funext f
    unfold swapT
    apply sum_congr rfl
    intro g _
    rw [he,he,mul_comm (ψ (mix P f g))]

  have swap_equivariant {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (P : JohnsonGenerating.Word n) (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin d) :
      swapT ψ (P ∘ σ) (f ∘ σ) = (Equiv.Perm.sign σ : ℤ) * swapT ψ P f := by
    let e := Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))
    unfold swapT
    rw [← Equiv.sum_comp e, mul_sum]
    apply sum_congr rfl
    intro g _
    change ψ (mix P g f ∘ σ) * ψ (mix P f g ∘ σ) * star (ψ (g ∘ σ)) = _
    rw [ha,ha,ha]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

  have ip_invariant {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (P Q : JohnsonGenerating.Word n) (σ : Equiv.Perm (Fin n)) :
      ip (swapT ψ (P ∘ σ)) (swapT ψ (Q ∘ σ)) = ip (swapT ψ P) (swapT ψ Q) := by
    let e := Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))
    unfold ip
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro f _
    change (star (swapT ψ (P ∘ σ) (f ∘ σ)) * swapT ψ (Q ∘ σ) (f ∘ σ)).re = _
    rw [swap_equivariant ψ ha, swap_equivariant ψ ha]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

  have ip_congr {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (P Q U W : JohnsonGenerating.Word n) (hp : JohnsonGenerating.wordSize P = JohnsonGenerating.wordSize U) (hq : JohnsonGenerating.wordSize Q = JohnsonGenerating.wordSize W)
      (hb : JohnsonGenerating.wordDist P Q = JohnsonGenerating.wordDist U W) :
      ip (swapT ψ P) (swapT ψ Q) = ip (swapT ψ U) (swapT ψ W) := by
    obtain ⟨σ,rfl,rfl⟩ := pair_align P Q U W hp hq hb
    exact ip_invariant ψ ha U W σ

  have mix_base {m a d : ℕ} (I B : Fin m → Fin d) (J A : Fin a → Fin d) :
      mix (JohnsonGenerating.baseVertex m a).val (Fin.append I J) (Fin.append B A) = Fin.append B J := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      have h : (JohnsonGenerating.baseVertex m a).val (i.castAdd a) = true := by
        change decide (i.val < m) = true
        simp
      simp [mix,h]
    | right j =>
      have h : (JohnsonGenerating.baseVertex m a).val (Fin.natAdd m j) = false := by
        change decide (m+j.val < m) = false
        simp
      simp [mix,h]

  have swap_base {m a d : ℕ} (ψ : Amp (m+a) d) (I : Fin m → Fin d) (J : Fin a → Fin d) :
      swapT ψ (JohnsonGenerating.baseVertex m a).val (Fin.append I J) =
        ∑ A : Fin a → Fin d, ∑ B : Fin m → Fin d,
          ψ (Fin.append I A) * ψ (Fin.append B J) * star (ψ (Fin.append B A)) := by
    unfold swapT
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) m a),Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro B _
    rw [show (Fin.appendEquiv m a) (B,A) = Fin.append B A from rfl,mix_base,mix_base]

  /- The two dimension equalities keep the sums literal when one
  of the block lengths vanishes. -/
  let three {m a d : ℕ} (ψ : Amp (m+a) d) (c j u : ℕ)
      (hj : m+a=c+j) (hu : m=c+u) :
      JohnsonGenerating.Tensor (m+j) d (Fin u → Fin d) := fun w =>
    ∑ A : Fin a → Fin d, ∑ B : Fin c → Fin d,
      ψ (Fin.append (w.1 ∘ Fin.castAdd j) A) *
      ψ (Fin.append B (w.1 ∘ Fin.natAdd m) ∘ finCongr hj) *
      star (ψ (Fin.append (Fin.append B w.2 ∘ finCongr hu) A))

  have three_max {r a d : ℕ} (ψ : Amp (r+a) d)
      (f : Fin (r+a) → Fin d) (Y : Fin 0 → Fin d) :
      three ψ r a 0 rfl rfl (f,Y) = swapT ψ (JohnsonGenerating.baseVertex r a).val f := by
    obtain ⟨⟨I,J⟩,rfl⟩ := (Fin.appendEquiv (α:=Fin d) r a).surjective f
    change three ψ r a 0 rfl rfl (Fin.append I J,Y) = _
    rw [show (Fin.appendEquiv r a) (I,J) = Fin.append I J from rfl, swap_base]
    have hi : Fin.append I J ∘ Fin.castAdd a = I := by funext i; simp
    have hj : Fin.append I J ∘ Fin.natAdd r = J := by funext i; simp
    have hu (B : Fin r → Fin d) : Fin.append B Y = B := by
      funext i
      exact Fin.append_left (α:=Fin d) (m:=r) (n:=0) B Y i
    simp only [three,hi,hj,finCongr_refl,Equiv.coe_refl,Function.comp_id,hu]

  have same_raw {r a d : ℕ} (ψ : Amp (r+a) d) (b : ℕ) (hb : b ≤ r)
      (ha : b ≤ a) (j u : ℕ) (hj : r+a=r+j) (hu : r=r+u) (hj' : b ≤ j) :
      let T := three ψ r j u hj hu
      let π := JohnsonGenerating.exchange r j b hb hj'
      JohnsonGenerating.realInner T (fun w => T (w.1 ∘ π,w.2)) =
        ip (swapT ψ (JohnsonGenerating.baseVertex r a).val)
          (fun f => swapT ψ (JohnsonGenerating.baseVertex r a).val (f ∘ JohnsonGenerating.exchange r a b hb ha)) := by
    obtain rfl : a=j := by omega
    obtain rfl : u=0 := by omega
    dsimp only [JohnsonGenerating.realInner,ip]
    rw [Fintype.sum_prod_type]
    simp only [three_max,Fintype.sum_unique]

  have same_base {r a d : ℕ} (ψ : Amp (r+a) d) (ha : Antisymmetric ψ)
      (hr : r ≤ a) (b : ℕ) (hb : b ≤ r) :
      D ψ a r b =
        ((r+a).choose r:ℝ)^3 * (r.choose b:ℝ) * (a.choose b:ℝ) *
        ip (swapT ψ (JohnsonGenerating.baseVertex r a).val)
          (fun f => swapT ψ (JohnsonGenerating.baseVertex r a).val (f ∘ JohnsonGenerating.exchange r a b hb (hb.trans hr))) := by
    have e := dJoint ψ ha (Fin.last r) hr ⟨b,by omega⟩
    have em : r+a-r=a := by omega
    change D ψ a r b =
      (FermionNetworkScale.scale (r+a) r r b:ℝ) *
      JohnsonGenerating.realInner (three ψ r (r+a-r) (r-r) (by omega) (by omega))
        (fun w => three ψ r (r+a-r) (r-r) (by omega) (by omega)
          (w.1 ∘ JohnsonGenerating.exchange r (r+a-r) b hb (by omega), w.2)) at e
    rw [e]
    have h := same_raw ψ b hb (hb.trans hr) (r+a-r) (r-r)
      (by omega) (by omega) (by omega)
    dsimp only at h
    rw [h]
    simp only [FermionNetworkScale.scale,Nat.choose_self,em,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    ring

  have same_ip {r a d : ℕ} (ψ : Amp (r+a) d) (ha : Antisymmetric ψ)
      (hr : r ≤ a) (b : ℕ) (P Q : JohnsonGenerating.Vertex (r+a) r) (hd : JohnsonGenerating.wordDist P.val Q.val=b) :
      ((r+a).choose r:ℝ)^3 * (r.choose b:ℝ) * (a.choose b:ℝ) *
        ip (swapT ψ P.val) (swapT ψ Q.val) = (-1:ℝ)^b * D ψ a r b := by
    have hb : b ≤ r := by rw [← hd]; exact (wordDist_le_size _ _).trans_eq P.property
    let σ := JohnsonGenerating.exchange r a b hb (hb.trans hr)
    let U := JohnsonGenerating.baseVertex r a
    have hd' : JohnsonGenerating.wordDist U.val (U.val ∘ σ)=b := exchange_distance _ _ _ _ _
    have he (f : Fin (r+a) → Fin d) :
        swapT ψ (U.val ∘ σ) f = ((-1:ℝ)^b : ℝ) * swapT ψ U.val (f ∘ σ) := by
      have hg : (f ∘ σ) ∘ σ = f := by
        have hσ : σ.symm=σ := exchange_symm _ _ _ _ _
        funext i
        change f (σ (σ i)) = f i
        exact congrArg f (by conv => lhs; lhs; rw [← hσ]
                             exact σ.symm_apply_apply i)
      have h := swap_equivariant ψ ha U.val σ (f ∘ σ)
      rw [hg,show Equiv.Perm.sign σ=(-1)^b from exchange_sign _ _ _ _ _] at h
      simpa using h
    rw [ip_congr ψ ha P.val Q.val U.val (U.val ∘ σ) (P.property.trans U.property.symm)
      (Q.property.trans ((wordSize_perm σ U.val).trans U.property).symm) (hd.trans hd'.symm)]
    rw [same_base ψ ha hr b hb]
    have hh : ip (swapT ψ U.val) (swapT ψ (U.val ∘ σ)) =
        (-1:ℝ)^b * ip (swapT ψ U.val) (fun f => swapT ψ U.val (f ∘ σ)) := by
      unfold ip
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      rw [he,mul_left_comm, Complex.re_ofReal_mul]
    rw [hh]
    dsimp [U,σ]
    ring

  have norm_re (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm,← FermionPauli.normSq_complex_core,Complex.ofReal_re]

  have neg_size {n : ℕ} (P : JohnsonGenerating.Word n) : JohnsonGenerating.wordSize (negW P)+JohnsonGenerating.wordSize P = n := by
    unfold JohnsonGenerating.wordSize
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, 1 := by
        apply sum_congr rfl
        intro i _
        cases h : P i <;> simp [JohnsonGenerating.bit,negW,h]
      _ = n := by simp

  have neg_dist {n : ℕ} (P Q : JohnsonGenerating.Word n) :
      JohnsonGenerating.wordDist P (negW Q) + JohnsonGenerating.wordDist P Q = JohnsonGenerating.wordSize P := by
    unfold JohnsonGenerating.wordSize JohnsonGenerating.wordDist
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : P i <;> cases j : Q i <;> simp [JohnsonGenerating.lost,JohnsonGenerating.bit,negW,j]

  have single_base {m a d : ℕ} (ψ : Amp (m+a) d) :
      ip ψ (swapT ψ (JohnsonGenerating.baseVertex m a).val) = purity ψ := by
    unfold ip purity
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) m a),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro I _
    have e (J : Fin a → Fin d) : (Fin.appendEquiv m a) (I,J)=Fin.append I J := rfl
    simp only [e,swap_base, mul_sum, Complex.re_sum,← norm_re,rdm,star_sum, sum_mul]
    rw [sum_comm]
    conv_lhs =>
      enter [2, A]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro J _
    simp only [star_mul,star_star]
    apply congrArg Complex.re
    ring

  have single_congr {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (P Q : JohnsonGenerating.Word n) (hp : JohnsonGenerating.wordSize P=JohnsonGenerating.wordSize Q) :
      ip ψ (swapT ψ P)=ip ψ (swapT ψ Q) := by
    obtain ⟨σ,rfl,_⟩ := pair_align P P Q Q hp hp (by rw [wordDist_self,wordDist_self])
    let e := Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))
    unfold ip
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro f _
    change (star (ψ (f ∘ σ)) * swapT ψ (Q ∘ σ) (f ∘ σ)).re = _
    rw [swap_equivariant ψ ha, ha]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

  have single_ip {n r d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (hn : ∑ f, ‖ψ f‖^2=1) (P : JohnsonGenerating.Vertex n r) :
      (n.choose r:ℝ)^2 * ip ψ (swapT ψ P.val) = D ψ 0 0 r := by
    have H (a : ℕ) {n : ℕ} (he : a+r=n) (ψ : Amp n d) (ha : Antisymmetric ψ)
        (hn : ∑ f, ‖ψ f‖^2=1) (P : JohnsonGenerating.Vertex n r) :
        (n.choose r:ℝ)^2 * ip ψ (swapT ψ P.val) = D ψ 0 0 r := by
      subst n
      have e : JohnsonGenerating.wordSize (negW P.val)=JohnsonGenerating.wordSize (JohnsonGenerating.baseVertex a r).val := by
        rw [(JohnsonGenerating.baseVertex a r).property]
        have h := neg_size P.val
        rw [P.property] at h
        omega
      have hs : (a+r).choose r=(a+r).choose a := by
        have hh := Nat.choose_symm (show a ≤ a+r by omega)
        rwa [Nat.add_sub_cancel_left] at hh
      rw [← swap_compl ψ P.val,single_congr ψ ha _ _ e,single_base,hs,
        d23 ψ ha 0 0 r, d12 ψ ha 0 r 0]
      exact (physical_rows ψ ha hn).2.1.symm
    have h := neg_size P.val
    rw [P.property] at h
    exact H _ h ψ ha hn P

  let front (n c : ℕ) : JohnsonGenerating.Word n := fun i => decide (i.val < c)

  have front_size {n c : ℕ} (h : c ≤ n) : JohnsonGenerating.wordSize (front n c)=c := by
    unfold JohnsonGenerating.wordSize
    simp only [front,JohnsonGenerating.bit,decide_eq_true_eq,sum_boole]
    rw [Fin.card_filter_val_lt,Nat.min_eq_right h]
    rfl

  have front_dist {n c k : ℕ} (h : c ≤ k) :
      JohnsonGenerating.wordDist (front n c) (front n k)=0 := by
    apply sum_eq_zero
    intro i _
    by_cases e : i.val < c
    · have hh := lt_of_lt_of_le e h
      simp [front,JohnsonGenerating.lost,e,hh]
    · simp [front,JohnsonGenerating.lost,e]

  have swap_cast {n c j d : ℕ} (h : n=c+j) (ψ : Amp n d)
      (I : Fin c → Fin d) (J : Fin j → Fin d) :
      swapT ψ (front n c) (Fin.append I J ∘ finCongr h) =
        ∑ A : Fin j → Fin d, ∑ B : Fin c → Fin d,
          ψ (Fin.append I A ∘ finCongr h) * ψ (Fin.append B J ∘ finCongr h) *
          star (ψ (Fin.append B A ∘ finCongr h)) := by
    subst n
    exact swap_base ψ I J

  have swap_left {c u a d : ℕ} (ψ : Amp (c+u+a) d)
      (B : Fin c → Fin d) (L : Fin u → Fin d) (A : Fin a → Fin d) :
      swapT ψ (front (c+u+a) c) (Fin.append (Fin.append B L) A) =
        ∑ J : Fin (u+a) → Fin d, ∑ D : Fin c → Fin d,
          ψ (Fin.append B J ∘ finCongr (Nat.add_assoc c u a)) *
          ψ (Fin.append (Fin.append D L) A) *
          star (ψ (Fin.append D J ∘ finCongr (Nat.add_assoc c u a))) := by
    have he (D : Fin c → Fin d) : Fin.append (Fin.append D L) A =
        Fin.append D (Fin.append L A) ∘ finCongr (Nat.add_assoc c u a) := Fin.append_assoc D L A
    simp only [he,swap_cast]

  have shuffle {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ]
      [Fintype δ] [Fintype ε] (v : α → β → γ → δ → α → γ → ε → ℝ) :
      (∑ b, ∑ l, ∑ a, ∑ j, ∑ d, ∑ t, ∑ i, v b l a j d t i) =
        ∑ i, ∑ j, ∑ l, ∑ t, ∑ b, ∑ a, ∑ d, v b l a j d t i := by
    let e : (ε × δ × β × γ × α × γ × α) ≃ (α × β × γ × δ × α × γ × ε) :=
      ⟨fun (i,j,l,t,b,a,d) => (b,l,a,j,d,t,i),
        fun (b,l,a,j,d,t,i) => (i,j,l,t,b,a,d),fun _ => rfl,fun _ => rfl⟩
    have h := (Equiv.sum_comp e (fun x => v x.1 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)).symm
    simpa only [e,Fintype.sum_prod_type,Equiv.coe_fn_mk] using h

  have contract {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ]
      [Fintype δ] [Fintype ε]
      (E : α → β → γ → ℂ) (F : α → δ → ℂ) (G : ε → γ → ℂ) :
      ∑ b, ∑ l, ∑ a, (star (∑ j, ∑ d, F b j * E d l a * star (F d j)) *
         (∑ t, ∑ i, E b l t * G i a * star (G i t))).re =
        ∑ i, ∑ j, ∑ l, (star (∑ t, ∑ b, G i t * F b j * star (E b l t)) *
          (∑ a, ∑ d, G i a * F d j * star (E d l a))).re := by
    simp only [star_sum,Finset.sum_mul,Complex.re_sum]
    simp only [Finset.mul_sum,Complex.re_sum]
    rw [shuffle]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun t _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun d _ => ?_
    simp only [star_mul,star_star]
    apply congrArg Complex.re
    ring

  have nested_sum {c u a d : ℕ} (ψ : Amp (c+u+a) d) :
      let T := three ψ c (u+a) u (Nat.add_assoc c u a) rfl
      ip (swapT ψ (front (c+u+a) c)) (swapT ψ (JohnsonGenerating.baseVertex (c+u) a).val) =
        JohnsonGenerating.realInner T T := by
    let E (B : Fin c → Fin d) (L : Fin u → Fin d) (A : Fin a → Fin d) :=
      ψ (Fin.append (Fin.append B L) A)
    let F (B : Fin c → Fin d) (J : Fin (u+a) → Fin d) :=
      ψ (Fin.append B J ∘ finCongr (Nat.add_assoc c u a))
    let G (I : Fin (c+u) → Fin d) (A : Fin a → Fin d) := ψ (Fin.append I A)
    let T := three ψ c (u+a) u (Nat.add_assoc c u a) rfl
    change _ = JohnsonGenerating.realInner T T
    have ht (I : Fin (c+u) → Fin d) (J : Fin (u+a) → Fin d) (L : Fin u → Fin d) :
        T (Fin.append I J,L) =
          ∑ A : Fin a → Fin d, ∑ B : Fin c → Fin d, G I A * F B J * star (E B L A) := by
      have hi : Fin.append I J ∘ Fin.castAdd (u+a) = I := by funext i; simp
      have hj : Fin.append I J ∘ Fin.natAdd (c+u) = J := by funext i; simp
      unfold T three
      simp only [hi,hj]
      rfl
    unfold ip JohnsonGenerating.realInner
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) (c+u) a),Fintype.sum_prod_type,
      ← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) c u),Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type,← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) (c+u) (u+a)),
      Fintype.sum_prod_type]
    exact (by
      simp only [Fin.appendEquiv,Equiv.coe_fn_mk,swap_left,swap_base,ht]
      exact contract E F G)

  have nested_formula {k a c d : ℕ} (ψ : Amp (k+a) d) (ha : Antisymmetric ψ)
      (hk : c ≤ k) (hc : c ≤ a) :
      D ψ a c 0 =
        ((k+a).choose k:ℝ)^2 * (k.choose c:ℝ) * ((k+a).choose c:ℝ) *
        ip (swapT ψ (front (k+a) c)) (swapT ψ (JohnsonGenerating.baseVertex k a).val) := by
    have h := dJoint ψ ha ⟨c, by omega⟩ hc 0
    change D ψ a c 0 = (FermionNetworkScale.scale (k+a) k c 0:ℝ) *
      JohnsonGenerating.realInner (JohnsonGenerating.triple ψ c hk) (fun w => JohnsonGenerating.triple ψ c hk
        (w.1 ∘ JohnsonGenerating.exchange k (k+a-c) 0 (Nat.zero_le _) (Nat.zero_le _),w.2)) at h
    simp only [no_turn,Equiv.Perm.coe_one,Function.comp_id] at h
    have hv (j u : ℕ) (hj : k+a=c+j) (hu : k=c+u) :
        JohnsonGenerating.realInner (three ψ c j u hj hu) (three ψ c j u hj hu) =
          ip (swapT ψ (front (k+a) c)) (swapT ψ (JohnsonGenerating.baseVertex k a).val) := by
      subst k
      obtain rfl : j=u+a := by omega
      exact (nested_sum ψ).symm
    have he : JohnsonGenerating.realInner (JohnsonGenerating.triple ψ c hk) (JohnsonGenerating.triple ψ c hk) = _ :=
      hv (k+a-c) (k-c) (by omega) (by omega)
    rw [h,he]
    simp [FermionNetworkScale.scale]

  have nested_ip {k c d : ℕ} (ψ : Amp (k+k) d) (ha : Antisymmetric ψ)
      (hk : c ≤ k) (P : JohnsonGenerating.Vertex (k+k) c) (Q : JohnsonGenerating.Vertex (k+k) k)
      (hb : JohnsonGenerating.wordDist P.val Q.val = 0 ∨ JohnsonGenerating.wordDist P.val Q.val = c) :
      ((k+k).choose k:ℝ)^2 * (k.choose c:ℝ) * ((k+k).choose c:ℝ) *
        ip (swapT ψ P.val) (swapT ψ Q.val) = D ψ 0 c k := by
    have h (s : JohnsonGenerating.Word (k+k)) (hs : JohnsonGenerating.wordSize s=k) (hd : JohnsonGenerating.wordDist P.val s=0) :
        ((k+k).choose k:ℝ)^2 * (k.choose c:ℝ) * ((k+k).choose c:ℝ) *
          ip (swapT ψ P.val) (swapT ψ s) = D ψ 0 c k := by
      rw [d12 ψ ha 0 c k, d23 ψ ha c 0 k, d12 ψ ha c k 0,nested_formula ψ ha hk hk]
      have ht : JohnsonGenerating.wordDist (front (k+k) c) (JohnsonGenerating.baseVertex k k).val = 0 := front_dist hk
      rw [ip_congr ψ ha P.val s (front (k+k) c) (JohnsonGenerating.baseVertex k k).val
        (P.property.trans (front_size (by omega)).symm) (hs.trans (JohnsonGenerating.baseVertex k k).property.symm)
        (hd.trans ht.symm)]
    rcases hb with e|e
    · exact h Q.val Q.property e
    · rw [← swap_compl ψ Q.val]
      apply h
      · have hq := neg_size Q.val
        rw [Q.property] at hq
        omega
      · have hd := neg_dist P.val Q.val
        rw [P.property,e] at hd
        omega
  exact ⟨@same_ip, @single_ip, @nested_ip⟩

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 18000 in
/-- Count overlaps with one or two subsets by their four cells. -/
theorem subset_counts :
  let box4 (n₁ n₂ n₃ n₄ c : ℕ) (u : ℕ → ℕ → ℝ) : ℝ :=
    ∑ a ∈ range (c+1), (n₁.choose a : ℝ) *
      ∑ b ∈ range (c-a+1), (n₂.choose b : ℝ) *
        ∑ t ∈ range (c-(a+b)+1), (n₃.choose t : ℝ) *
          (n₄.choose (c-(a+b+t)) * u (t+(c-(a+b+t))) (b+(c-(a+b+t))))

  let Lval (n c p : ℕ) (u : ℕ → ℝ) : ℝ :=
    ∑ a ∈ range (c+1), (p.choose a:ℝ) * ((n-p).choose (c-a) * u (c-a))
  (∀ (n c : ℕ), Fintype.card (JohnsonGenerating.Vertex n c)=n.choose c) ∧
  (∀ {n p q : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) (Q : JohnsonGenerating.Vertex n q)
      (b : ℕ) (_hd : JohnsonGenerating.wordDist P.val Q.val=b) (_hp : p ≤ q) (u : ℕ → ℕ → ℝ),
      (∑ S : JohnsonGenerating.Vertex n c, u (JohnsonGenerating.wordDist S.val P.val) (JohnsonGenerating.wordDist S.val Q.val)) =
      box4 (p-b) b (q-p+b) (n-q-b) c u) ∧
  (∀ {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) (u : ℕ → ℝ),
      (∑ S : JohnsonGenerating.Vertex n c, u (JohnsonGenerating.wordDist S.val P.val)) = Lval n c p u) ∧
  (∀ {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p),
      (∑ S : JohnsonGenerating.Vertex n c, if JohnsonGenerating.wordDist S.val P.val=0 then (1:ℝ) else 0) =
        (p.choose c:ℝ)) ∧
  (∀ {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p),
      (∑ S : JohnsonGenerating.Vertex n c, if JohnsonGenerating.wordDist S.val P.val=c then (1:ℝ) else 0) =
        ((n-p).choose c:ℝ)) ∧
  (∀ {n r : ℕ} (_hr : r ≤ n-r) (b : ℕ) (P : JohnsonGenerating.Vertex n r),
      (∑ Q : JohnsonGenerating.Vertex n r, if JohnsonGenerating.wordDist P.val Q.val=b then (1:ℝ) else 0)
        = (r.choose b:ℝ)*((n-r).choose b:ℝ)) := by
  intro box4 Lval
  let negW {n : ℕ} (P : JohnsonGenerating.Word n) : JohnsonGenerating.Word n := fun i => !P i

  have neg_size {n : ℕ} (P : JohnsonGenerating.Word n) : JohnsonGenerating.wordSize (negW P)+JohnsonGenerating.wordSize P = n := by
    unfold JohnsonGenerating.wordSize
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, 1 := by
        apply sum_congr rfl
        intro i _
        cases h : P i <;> simp [JohnsonGenerating.bit,negW,h]
      _ = n := by simp

  have neg_dist {n : ℕ} (P Q : JohnsonGenerating.Word n) :
      JohnsonGenerating.wordDist P (negW Q) + JohnsonGenerating.wordDist P Q = JohnsonGenerating.wordSize P := by
    unfold JohnsonGenerating.wordSize JohnsonGenerating.wordDist
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : P i <;> cases j : Q i <;> simp [JohnsonGenerating.lost,JohnsonGenerating.bit,negW,j]

  let wt {α : Type} [Fintype α] (f : α → Bool) : ℕ := ∑ i, JohnsonGenerating.bit (f i)

  have wt_card (α : Type) [Fintype α] [DecidableEq α] (t : ℕ) :
      Fintype.card {u : α → Bool // wt u=t} = (Fintype.card α).choose t := by
    classical
    let e : (α → Bool) ≃ Finset α :=
      ⟨fun f => univ.filter (fun i => f i), fun U i => decide (i∈U),
        by intro f; funext i; cases h : f i <;> simp [h],
        by intro U; ext i; simp⟩
    have he (f : α → Bool) : #(e f)=wt f := by
      unfold wt
      simp only [JohnsonGenerating.bit,sum_boole]
      rfl
    let E := e.subtypeEquiv (p:=fun f => wt f=t) (q:=fun U => U∈powersetCard t univ)
      (by intro f; simp [mem_powersetCard,he])
    rw [Fintype.card_congr E,Fintype.card_coe,card_powersetCard,card_univ]

  have vcard (n c : ℕ) : Fintype.card (JohnsonGenerating.Vertex n c)=n.choose c := by
    have h := wt_card (Fin n) c
    rw [Fintype.card_fin] at h
    exact h

  have mass_eq (α : Type) [Fintype α] [DecidableEq α] (a b : ℕ) (u : ℕ → ℝ) (hab : a ≤ b) :
      (∑ f : α → Bool, if a+wt f=b then u (wt f) else 0) =
      ((Fintype.card α).choose (b-a):ℝ)*u (b-a) := by
    have eq (f : α → Bool) : a+wt f=b ↔ wt f=b-a := by omega
    simp only [eq]
    rw [← sum_filter,sum_subtype _ (by simp : ∀ f : α → Bool,
      f ∈ (univ.filter fun f => wt f=b-a) ↔ wt f=b-a)]
    conv_lhs =>
      enter [2, z]
      rw [z.property]
    rw [sum_const,card_univ,nsmul_eq_mul,wt_card]

  have sum_cells (α : Type) [Fintype α] [DecidableEq α] (c : ℕ) (u : ℕ → ℝ)
      (hz : ∀ j, c < j → u j=0) :
      (∑ f : α → Bool, u (wt f)) =
        ∑ j ∈ range (c+1), ((Fintype.card α).choose j:ℝ)*u j := by
    have h (j : ℕ) : ((Fintype.card α).choose j:ℝ)*u j =
        ∑ f : α → Bool, if wt f=j then u (wt f) else 0 := by
      simpa using (mass_eq α 0 j u (Nat.zero_le _)).symm
    simp_rw [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    by_cases ht : wt f ≤ c
    · simp [Nat.lt_succ_of_le ht]
    · simp [hz _ (Nat.lt_of_not_ge ht)]

  let CellB {n : ℕ} (P Q : JohnsonGenerating.Word n) (a b : Bool) :=
    {i : Fin n // (P i,Q i)=(a,b)}

  let Slice {n : ℕ} (P Q : JohnsonGenerating.Word n) (a b : Bool) := CellB P Q a b → Bool

  let four {n : ℕ} (P Q : JohnsonGenerating.Word n) :
      JohnsonGenerating.Word n ≃ (Slice P Q true true × Slice P Q true false ×
        Slice P Q false true × Slice P Q false false) := {
    toFun S := (fun i => S i.val, fun i => S i.val, fun i => S i.val, fun i => S i.val)
    invFun v i :=
      if e : (P i,Q i)=(true,true) then v.1 ⟨i,e⟩
      else if e : (P i,Q i)=(true,false) then v.2.1 ⟨i,e⟩
      else if e : (P i,Q i)=(false,true) then v.2.2.1 ⟨i,e⟩
      else v.2.2.2 ⟨i, by cases h : P i <;> cases g : Q i <;> simp [h,g] at *⟩
    left_inv S := by
      funext i
      dsimp only
      split_ifs <;> rfl
    right_inv v := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        funext i <;> have h := i.property <;> simp [h]
  }

  have slice_sum {n : ℕ} (P Q : JohnsonGenerating.Word n) (f : Fin n → ℕ) :
      (∑ i, f i) =
        (∑ i : CellB P Q true true, f i.val) + (∑ i : CellB P Q true false, f i.val) +
        (∑ i : CellB P Q false true, f i.val) + (∑ i : CellB P Q false false, f i.val) := by
    rw [← Fintype.sum_fiberwise (fun i => (P i,Q i)) f]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,add_assoc,CellB]

  have four_size {n : ℕ} (P Q S : JohnsonGenerating.Word n) :
      let x := four P Q S
      JohnsonGenerating.wordSize S = wt x.1 + wt x.2.1 + wt x.2.2.1 + wt x.2.2.2 :=
    slice_sum P Q (fun i => JohnsonGenerating.bit (S i))

  have four_pair {n : ℕ} (P Q S : JohnsonGenerating.Word n) :
      let x := four P Q S
      JohnsonGenerating.wordDist S P = wt x.2.2.1 + wt x.2.2.2 ∧
      JohnsonGenerating.wordDist S Q = wt x.2.1 + wt x.2.2.2 := by
    have e (a b : Bool) (i : CellB P Q a b) : P i.val=a ∧ Q i.val=b :=
      Prod.mk.inj i.property
    have p (a b : Bool) (i : CellB P Q a b) : P i.val=a := (e a b i).1
    have q (a b : Bool) (i : CellB P Q a b) : Q i.val=b := (e a b i).2
    constructor
    · unfold JohnsonGenerating.wordDist
      rw [slice_sum P Q]
      simp [p,JohnsonGenerating.lost,wt,four,JohnsonGenerating.bit]
    · unfold JohnsonGenerating.wordDist
      rw [slice_sum P Q]
      simp [q,JohnsonGenerating.lost,wt,four,JohnsonGenerating.bit]

  have box_count (α β γ δ : Type)
      [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
      (c : ℕ) (u : ℕ → ℕ → ℝ) :
      (∑ A : α → Bool, ∑ B : β → Bool, ∑ T : γ → Bool, ∑ L : δ → Bool,
         if wt A+wt B+wt T+wt L=c then u (wt T+wt L) (wt B+wt L) else 0) =
        box4 (Fintype.card α) (Fintype.card β) (Fintype.card γ) (Fintype.card δ) c u := by
    let f (a b t l : ℕ) := if a+b+t+l=c then u (t+l) (b+l) else 0
    let v (a b t : ℕ) := ∑ L : δ → Bool, f a b t (wt L)
    let w (a b : ℕ) := ∑ T : γ → Bool, v a b (wt T)
    let z (a : ℕ) := ∑ B : β → Bool, w a (wt B)
    have hv (a b t : ℕ) (h : c < a+b+t) : v a b t=0 := by
      apply sum_eq_zero
      intro L _
      exact if_neg (by omega)
    have hw (a b : ℕ) (h : c-a < b) : w a b=0 :=
      sum_eq_zero fun T _ => hv _ _ _ (by omega)
    have hz (a : ℕ) (h : c < a) : z a=0 := by
      apply sum_eq_zero
      intro B _
      apply sum_eq_zero
      intro T _
      exact hv _ _ _ (by omega)
    change (∑ A : α → Bool, z (wt A)) = _
    rw [sum_cells α c z hz]
    unfold box4
    apply sum_congr rfl
    intro a ha
    have ha' := mem_range.mp ha
    apply congrArg ((Fintype.card α).choose a * · : ℝ → ℝ)
    rw [show z a = _ from sum_cells β (c-a) (w a) (hw a)]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    apply congrArg ((Fintype.card β).choose b * · : ℝ → ℝ)
    rw [show w a b = _ from sum_cells γ (c-(a+b)) (v a b) (fun t h => hv a b t (by omega))]
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    apply congrArg ((Fintype.card γ).choose t * · : ℝ → ℝ)
    exact mass_eq δ (a+b+t) c (fun l => u (t+l) (b+l)) (by omega)

  have sum_vertex {n : ℕ} (c : ℕ) (u : JohnsonGenerating.Word n → ℝ) :
      (∑ S : JohnsonGenerating.Vertex n c, u S.val) =
        ∑ S, if JohnsonGenerating.wordSize S=c then u S else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp : ∀ S : JohnsonGenerating.Word n, S ∈ (univ.filter fun S => JohnsonGenerating.wordSize S=c)
      ↔ JohnsonGenerating.wordSize S=c) u).symm

  have radial_sum {n p q : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) (Q : JohnsonGenerating.Vertex n q)
      (b : ℕ) (hd : JohnsonGenerating.wordDist P.val Q.val=b) (hp : p ≤ q) (u : ℕ → ℕ → ℝ) :
      (∑ S : JohnsonGenerating.Vertex n c, u (JohnsonGenerating.wordDist S.val P.val) (JohnsonGenerating.wordDist S.val Q.val)) =
      box4 (p-b) b (q-p+b) (n-q-b) c u := by
    let X := P.val
    let Y := Q.val
    have hs : JohnsonGenerating.joint X Y true false=b := (joint_tf _ _).trans hd
    have hl := (joint_left X Y).trans P.property
    have hr := (joint_right X Y).trans Q.property
    have ht := joint_total X Y
    have h1 : Fintype.card (CellB X Y true true)=p-b :=
      (joint_card X Y (true,true)).trans (by dsimp only; omega)
    have h2 : Fintype.card (CellB X Y true false)=b :=
      (joint_card X Y (true,false)).trans hs
    have h3 : Fintype.card (CellB X Y false true)=q-p+b :=
      (joint_card X Y (false,true)).trans (by dsimp only; omega)
    have h4 : Fintype.card (CellB X Y false false)=n-q-b :=
      (joint_card X Y (false,false)).trans (by dsimp only; omega)
    have he := box_count (CellB X Y true true) (CellB X Y true false)
      (CellB X Y false true) (CellB X Y false false) c u
    rw [h1,h2,h3,h4] at he
    rw [sum_vertex c (fun S => u (JohnsonGenerating.wordDist S X) (JohnsonGenerating.wordDist S Y))]
    let f (v : Slice X Y true true × Slice X Y true false × Slice X Y false true ×
        Slice X Y false false) :=
      if wt v.1+wt v.2.1+wt v.2.2.1+wt v.2.2.2=c then
        u (wt v.2.2.1+wt v.2.2.2) (wt v.2.1+wt v.2.2.2) else 0
    have hf : (∑ v, f v) = box4 (p-b) b (q-p+b) (n-q-b) c u := by
      simp only [Fintype.sum_prod_type,f]
      exact he
    rw [← hf]
    apply Fintype.sum_equiv (four X Y)
    intro S
    unfold f
    rw [four_size X Y S,(four_pair X Y S).1,(four_pair X Y S).2]

  have sum_zero_count (c : ℕ) (u : ℕ → ℝ) :
      (∑ b ∈ range (c+1), (Nat.choose 0 b:ℝ)*u b) = u 0 := by
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro b _ h
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]

  have one_row {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) (u : ℕ → ℝ) :
      (∑ S : JohnsonGenerating.Vertex n c, u (JohnsonGenerating.wordDist S.val P.val)) = Lval n c p u := by
    have h := radial_sum c P P 0 (wordDist_self P.val) le_rfl (fun x _ => u x)
    simp only [box4,Nat.sub_zero,Nat.sub_self,add_zero] at h
    rw [h]
    unfold Lval
    apply sum_congr rfl
    intro a _
    congr 1
    rw [sum_zero_count,sum_zero_count]
    simp

  have count_inside {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) :
      (∑ S : JohnsonGenerating.Vertex n c, if JohnsonGenerating.wordDist S.val P.val=0 then (1:ℝ) else 0) =
        (p.choose c:ℝ) := by
    rw [one_row c P (fun z => if z=0 then 1 else 0)]
    unfold Lval
    rw [sum_eq_single_of_mem c (by simp)]
    · simp
    intro a ha e
    have h := mem_range.mp ha
    have : c-a≠0 := by omega
    simp [this]

  have count_outside {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) :
      (∑ S : JohnsonGenerating.Vertex n c, if JohnsonGenerating.wordDist S.val P.val=c then (1:ℝ) else 0) =
        ((n-p).choose c:ℝ) := by
    let Q : JohnsonGenerating.Vertex n (n-p) :=
      ⟨negW P.val,by have h := neg_size P.val; rw [P.property] at h; omega⟩
    rw [← count_inside c Q]
    apply sum_congr rfl
    intro S _
    have h := neg_dist S.val P.val
    rw [S.property] at h
    have e : JohnsonGenerating.wordDist S.val P.val=c ↔ JohnsonGenerating.wordDist S.val Q.val=0 := by
      change _ ↔ JohnsonGenerating.wordDist S.val (negW P.val)=0
      omega
    simp only [e]

  have same_count {n r : ℕ} (hr : r ≤ n-r) (b : ℕ) (P : JohnsonGenerating.Vertex n r) :
      (∑ Q : JohnsonGenerating.Vertex n r, if JohnsonGenerating.wordDist P.val Q.val=b then (1:ℝ) else 0)
        = (r.choose b:ℝ)*((n-r).choose b:ℝ) := by
    have h := neg_size P.val
    rw [P.property] at h
    have he : r+(n-r)=n := by omega
    have aux {a n : ℕ} (e : r+a=n) (h : r ≤ a) (P : JohnsonGenerating.Vertex n r) :
        (∑ Q : JohnsonGenerating.Vertex n r, if JohnsonGenerating.wordDist P.val Q.val=b then (1:ℝ) else 0)
          = (r.choose b:ℝ)*(a.choose b:ℝ) := by
      subst n
      exact row_sum r a b h P
    exact aux he hr P
  exact ⟨@vcard, @radial_sum, @one_row, @count_inside, @count_outside, @same_count⟩

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 18000 in
/-- Summing norm squares over all reference subsets of size c. -/
theorem cross_cut_square :
  let D {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
    if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
      (FermionNetworkScale.scale n (n-r) c b : ℝ) *
        (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
          (lengths_symmetric n (n-r) c b) (ordered_size h)).re
    else 0

  let Amp (n d : ℕ) := (Fin n → Fin d) → ℂ

  let box4 (n₁ n₂ n₃ n₄ c : ℕ) (u : ℕ → ℕ → ℝ) : ℝ :=
    ∑ a ∈ range (c+1), (n₁.choose a : ℝ) *
      ∑ b ∈ range (c-a+1), (n₂.choose b : ℝ) *
        ∑ t ∈ range (c-(a+b)+1), (n₃.choose t : ℝ) *
          (n₄.choose (c-(a+b+t)) * u (t+(c-(a+b+t))) (b+(c-(a+b+t))))

  let Lval (n c p : ℕ) (u : ℕ → ℝ) : ℝ :=
    ∑ a ∈ range (c+1), (p.choose a:ℝ) * ((n-p).choose (c-a) * u (c-a))

  let Kval (n c p q : ℕ) (u v : ℕ → ℝ) (b : ℕ) : ℝ :=
    box4 (p-b) b (q-p+b) (n-q-b) c (fun x y => u x*v y)

  let pieceR (n c p : ℕ) (u : ℕ → ℝ)
      (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
    (∑ b ∈ range (p+1), Kval n c p p u u b * (-1:ℝ)^b * F (n-p) p b)/(n.choose p:ℝ)^2

  let squareR (k c : ℕ) (h : ℝ) (u v : ℕ → ℝ)
      (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
    let n := k+k
    let L := Kval n c c k u v
    (n.choose c:ℝ) * h^2 + 2*h * (Lval n c c u * F 0 0 c / (n.choose c:ℝ)) +
    2*h * (Lval n c k v * F 0 0 k / (n.choose k:ℝ)) +
    pieceR n c c u F + pieceR n c k v F +
    2*((L 0 + L c) * F 0 c k / ((n.choose c:ℝ)*(n.choose k:ℝ)))
  (∀ {k c d : ℕ} (ψ : Amp (k+k) d) (_ha : Antisymmetric ψ)
      (_hu : ∑ f, ‖ψ f‖^2=1) (_hc : 0<c) (_hck : c ≤ k)
      (h : ℝ) (u v : ℕ → ℝ)
      (_hz : ∀ b, 0<b → b<c → Kval (k+k) c c k u v b=0),
      0 ≤ squareR k c h u v (D ψ)) := by
  intro D Amp box4 Lval Kval pieceR squareR
  let mix {n d : ℕ} (P : JohnsonGenerating.Word n) (f g : Fin n → Fin d) : Fin n → Fin d :=
    fun i => if P i then g i else f i

  let swapT {n d : ℕ} (ψ : Amp n d) (P : JohnsonGenerating.Word n) : Amp n d :=
    fun f => ∑ g, ψ (mix P g f) * ψ (mix P f g) * star (ψ g)

  let ip {n d : ℕ} (f g : Amp n d) : ℝ :=
    ∑ w, (star (f w)*g w).re

  obtain ⟨same_ip, single_ip, nested_ip⟩ :
    (∀ {r a d : ℕ} (ψ : Amp (r+a) d) (_ha : Antisymmetric ψ)
        (_hr : r ≤ a) (b : ℕ) (P Q : JohnsonGenerating.Vertex (r+a) r) (_hd : JohnsonGenerating.wordDist P.val Q.val=b),
        ((r+a).choose r:ℝ)^3 * (r.choose b:ℝ) * (a.choose b:ℝ) *
          ip (swapT ψ P.val) (swapT ψ Q.val) = (-1:ℝ)^b * D ψ a r b) ∧
    (∀ {n r d : ℕ} (ψ : Amp n d) (_ha : Antisymmetric ψ)
        (_hn : ∑ f, ‖ψ f‖^2=1) (P : JohnsonGenerating.Vertex n r),
        (n.choose r:ℝ)^2 * ip ψ (swapT ψ P.val) = D ψ 0 0 r) ∧
    (∀ {k c d : ℕ} (ψ : Amp (k+k) d) (_ha : Antisymmetric ψ)
        (_hk : c ≤ k) (P : JohnsonGenerating.Vertex (k+k) c) (Q : JohnsonGenerating.Vertex (k+k) k)
        (_hb : JohnsonGenerating.wordDist P.val Q.val = 0 ∨ JohnsonGenerating.wordDist P.val Q.val = c),
        ((k+k).choose k:ℝ)^2 * (k.choose c:ℝ) * ((k+k).choose c:ℝ) *
          ip (swapT ψ P.val) (swapT ψ Q.val) = D ψ 0 c k) := swap_inner_products

  obtain ⟨vcard, radial_sum, one_row, count_inside, count_outside, same_count⟩ :
    (∀ (n c : ℕ), Fintype.card (JohnsonGenerating.Vertex n c)=n.choose c) ∧
    (∀ {n p q : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) (Q : JohnsonGenerating.Vertex n q)
        (b : ℕ) (_hd : JohnsonGenerating.wordDist P.val Q.val=b) (_hp : p ≤ q) (u : ℕ → ℕ → ℝ),
        (∑ S : JohnsonGenerating.Vertex n c, u (JohnsonGenerating.wordDist S.val P.val) (JohnsonGenerating.wordDist S.val Q.val)) =
        box4 (p-b) b (q-p+b) (n-q-b) c u) ∧
    (∀ {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p) (u : ℕ → ℝ),
        (∑ S : JohnsonGenerating.Vertex n c, u (JohnsonGenerating.wordDist S.val P.val)) = Lval n c p u) ∧
    (∀ {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p),
        (∑ S : JohnsonGenerating.Vertex n c, if JohnsonGenerating.wordDist S.val P.val=0 then (1:ℝ) else 0) =
          (p.choose c:ℝ)) ∧
    (∀ {n p : ℕ} (c : ℕ) (P : JohnsonGenerating.Vertex n p),
        (∑ S : JohnsonGenerating.Vertex n c, if JohnsonGenerating.wordDist S.val P.val=c then (1:ℝ) else 0) =
          ((n-p).choose c:ℝ)) ∧
    (∀ {n r : ℕ} (_hr : r ≤ n-r) (b : ℕ) (P : JohnsonGenerating.Vertex n r),
        (∑ Q : JohnsonGenerating.Vertex n r, if JohnsonGenerating.wordDist P.val Q.val=b then (1:ℝ) else 0)
          = (r.choose b:ℝ)*((n-r).choose b:ℝ)) := subset_counts

  have norm_re (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm,← FermionPauli.normSq_complex_core,Complex.ofReal_re]

  have posC {n p : ℕ} (h : p ≤ n) : (0:ℝ) < n.choose p := by
    exact_mod_cast Nat.choose_pos h

  have one_sum {n d p : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (hu : ∑ f, ‖ψ f‖^2=1) (hp : p ≤ n) (x : ℝ) :
      (∑ P : JohnsonGenerating.Vertex n p, x * ip ψ (swapT ψ P.val)) =
      x * D ψ 0 0 p / (n.choose p:ℝ) := by
    apply (eq_div_iff (posC hp).ne').mpr
    apply mul_right_cancel₀ (posC hp).ne'
    rw [mul_assoc, ← sq, sum_mul]
    have h (P : JohnsonGenerating.Vertex n p) :
        x*ip ψ (swapT ψ P.val)*(n.choose p:ℝ)^2 = x*D ψ 0 0 p := by
      rw [← single_ip ψ ha hu P]
      ring
    simp_rw [h]
    rw [sum_const,card_univ,nsmul_eq_mul,vcard,mul_comm]

  have same_ip_n {n r d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (hr : r ≤ n-r) (b : ℕ) (P Q : JohnsonGenerating.Vertex n r) (hd : JohnsonGenerating.wordDist P.val Q.val=b) :
      (n.choose r:ℝ)^3 * (r.choose b:ℝ) * ((n-r).choose b:ℝ) *
        ip (swapT ψ P.val) (swapT ψ Q.val) = (-1:ℝ)^b * D ψ (n-r) r b := by
    have H (a n : ℕ) (e : r+a=n) (ψ : Amp n d) (ha : Antisymmetric ψ)
        (h : r ≤ a) (P Q : JohnsonGenerating.Vertex n r) (hd : JohnsonGenerating.wordDist P.val Q.val=b) :
        (n.choose r:ℝ)^3 * (r.choose b:ℝ) * (a.choose b:ℝ) *
          ip (swapT ψ P.val) (swapT ψ Q.val) = (-1:ℝ)^b * D ψ a r b := by
      subst n
      exact same_ip ψ ha h b P Q hd
    exact H (n-r) n (by omega) ψ ha hr P Q hd

  have same_sum {n r d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (hr : r ≤ n-r) (f : ℕ → ℝ) :
      (∑ P : JohnsonGenerating.Vertex n r, ∑ Q : JohnsonGenerating.Vertex n r,
        f (JohnsonGenerating.wordDist P.val Q.val) * ip (swapT ψ P.val) (swapT ψ Q.val)) =
        (∑ b ∈ range (r+1), f b * (-1:ℝ)^b * D ψ (n-r) r b)/(n.choose r:ℝ)^2 := by
    let C := (n.choose r:ℝ)
    let A (P Q : JohnsonGenerating.Vertex n r) :=
      f (JohnsonGenerating.wordDist P.val Q.val) * ip (swapT ψ P.val) (swapT ψ Q.val)
    let B (b : ℕ) := f b * (-1:ℝ)^b * D ψ (n-r) r b
    have hC : 0 < C := posC (by omega)
    have he (P : JohnsonGenerating.Vertex n r) : (∑ Q : JohnsonGenerating.Vertex n r, A P Q)*C^3 =
        ∑ b ∈ range (r+1), B b := by
      have hm (Q : JohnsonGenerating.Vertex n r) (_ : Q ∈ univ) : JohnsonGenerating.wordDist P.val Q.val ∈ range (r+1) :=
        mem_range.mpr (Nat.lt_succ_of_le ((wordDist_le_size _ _).trans_eq P.property))
      rw [← sum_fiberwise_of_maps_to hm (A P),sum_mul]
      apply sum_congr rfl
      intro b hb
      have hbr := Nat.le_of_lt_succ (mem_range.mp hb)
      have hbm := hbr.trans hr
      apply mul_left_cancel₀ (mul_pos (posC hbr) (posC hbm)).ne'
      conv_rhs =>
        lhs
        rw [← same_count hr b P,← sum_filter]
      rw [sum_mul, mul_sum, sum_mul]
      apply sum_congr rfl
      intro Q hQ
      have hdist := (mem_filter.mp hQ).2
      have h := same_ip_n ψ ha hr b P Q hdist
      unfold B A C
      rw [hdist]
      linear_combination f b * h
    change (∑ P, ∑ Q, A P Q) = (∑ b ∈ range (r+1), B b)/C^2
    apply (eq_div_iff (pow_ne_zero 2 hC.ne')).mpr
    apply mul_right_cancel₀ hC.ne'
    rw [mul_assoc, ← pow_succ, sum_mul]
    simp_rw [he]
    rw [sum_const,card_univ,nsmul_eq_mul,vcard,mul_comm]

  have mixed_sum {k c d : ℕ} (ψ : Amp (k+k) d) (ha : Antisymmetric ψ)
      (hc : 0<c) (hck : c ≤ k) (f : ℕ → ℝ)
      (hz : ∀ b, 0<b → b<c → f b=0) :
      (∑ P : JohnsonGenerating.Vertex (k+k) c, ∑ Q : JohnsonGenerating.Vertex (k+k) k,
        f (JohnsonGenerating.wordDist P.val Q.val) * ip (swapT ψ P.val) (swapT ψ Q.val)) =
      (f 0 + f c) * D ψ 0 c k / (((k+k).choose c:ℝ) * ((k+k).choose k:ℝ)) := by
    let A (P : JohnsonGenerating.Vertex (k+k) c) (Q : JohnsonGenerating.Vertex (k+k) k) :=
      f (JohnsonGenerating.wordDist P.val Q.val) * ip (swapT ψ P.val) (swapT ψ Q.val)
    let C := ((k+k).choose c:ℝ)
    let M := ((k+k).choose k:ℝ)
    let U := (k.choose c:ℝ)
    let B := D ψ 0 c k
    have he (P : JohnsonGenerating.Vertex (k+k) c) (Q : JohnsonGenerating.Vertex (k+k) k) :
        A P Q * ((C*M)*(M*U)) =
        (if JohnsonGenerating.wordDist P.val Q.val=0 then (1:ℝ) else 0) * (f 0 * B) +
        (if JohnsonGenerating.wordDist P.val Q.val=c then (1:ℝ) else 0) * (f c * B) := by
      have hl := (wordDist_le_size P.val Q.val).trans_eq P.property
      unfold A
      by_cases h : JohnsonGenerating.wordDist P.val Q.val=0
      · rw [if_pos h,if_neg (by omega),h]
        have h' : M^2*U*C*ip (swapT ψ P.val) (swapT ψ Q.val) = B :=
          nested_ip ψ ha hck P Q (Or.inl h)
        rw [← h']
        ring
      rw [if_neg h]
      by_cases t : JohnsonGenerating.wordDist P.val Q.val=c
      · rw [if_pos t,t]
        have h' : M^2*U*C*ip (swapT ψ P.val) (swapT ψ Q.val) = B :=
          nested_ip ψ ha hck P Q (Or.inr t)
        rw [← h']
        ring
      rw [if_neg t,hz _ (by omega) (by omega)]
      ring
    have hC : 0<C := posC (by omega)
    have hM : 0<M := posC (by omega)
    have hU : 0<U := posC hck
    change (∑ P, ∑ Q, A P Q) = (f 0+f c)*B/(C*M)
    apply (eq_div_iff (mul_pos hC hM).ne').mpr
    apply mul_right_cancel₀ (mul_pos hM hU).ne'
    rw [mul_assoc, sum_comm, sum_mul]
    have hi (Q : JohnsonGenerating.Vertex (k+k) k) : (∑ P, A P Q) * (C*M*(M*U)) =
        U*(f 0*B)+U*(f c*B) := by
      rw [sum_mul]
      simp_rw [he]
      rw [sum_add_distrib,← sum_mul,← sum_mul,count_inside,count_outside,Nat.add_sub_cancel]
    simp_rw [hi]
    rw [sum_const,card_univ,nsmul_eq_mul,vcard]
    change M * _ = _
    ring

  have ip_comm {n d : ℕ} (X Y : Amp n d) : ip X Y=ip Y X := by
    apply sum_congr rfl
    intro f _
    simp [Complex.mul_re]
    ring

  have ip_self {n d : ℕ} (X : Amp n d) : ip X X=∑ f, ‖X f‖^2 := by
    unfold ip
    simp only [norm_re]

  have ip_add {n d : ℕ} (X Y Z : Amp n d) :
      ip X (fun f => Y f+Z f) = ip X Y + ip X Z := by
    simp only [ip,mul_add,Complex.add_re,sum_add_distrib]

  have ip_add_left {n d : ℕ} (X Y Z : Amp n d) :
      ip (fun f => X f+Y f) Z = ip X Z + ip Y Z := by
    rw [ip_comm,ip_add,ip_comm Z X,ip_comm Z Y]

  have ip_mul {n d : ℕ} (X Y : Amp n d) (a : ℝ) :
      ip X (fun f => (a:ℂ)*Y f) = a*ip X Y := by
    unfold ip
    rw [mul_sum]
    apply sum_congr rfl
    intro f _
    rw [mul_left_comm, Complex.re_ofReal_mul]

  have ip_mul_left {n d : ℕ} (X Y : Amp n d) (a : ℝ) :
      ip (fun f => (a:ℂ)*X f) Y = a*ip X Y := by
    rw [ip_comm,ip_mul,ip_comm Y X]

  have ip_sum {n d : ℕ} {ι : Type} [Fintype ι] (X : Amp n d)
      (Y : ι → Amp n d) : ip X (fun f => ∑ i, Y i f) = ∑ i, ip X (Y i) := by
    simp only [ip,mul_sum,Complex.re_sum]
    rw [sum_comm]

  have triangle {n d : ℕ} (h : ℝ) (ψ X Y : Amp n d) (hu : ∑ f, ‖ψ f‖^2=1) :
      0 ≤ h^2 + 2*h*ip ψ X + 2*h*ip ψ Y + ip X X + ip Y Y + 2*ip X Y := by
    let Z : Amp n d := fun f => (h:ℂ) * ψ f + X f + Y f
    have he : 0 ≤ ip Z Z := by
      rw [ip_self]
      exact sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [Z] at he
    simp only [ip_add,ip_add_left,ip_mul,ip_mul_left] at he
    rw [ip_comm X ψ,ip_comm Y ψ,ip_comm Y X,ip_self ψ,hu] at he
    convert he using 1
    ring

  let U {n c d : ℕ} (ψ : Amp n d) (S : JohnsonGenerating.Vertex n c)
      (p : ℕ) (u : ℕ → ℝ) : Amp n d :=
    fun f => ∑ P : JohnsonGenerating.Vertex n p, (u (JohnsonGenerating.wordDist S.val P.val):ℂ)*swapT ψ P.val f

  have ip_U {n c d : ℕ} (ψ X : Amp n d) (S : JohnsonGenerating.Vertex n c) (p : ℕ) (u : ℕ → ℝ) :
      ip X (U ψ S p u) =
        ∑ P : JohnsonGenerating.Vertex n p, u (JohnsonGenerating.wordDist S.val P.val) * ip X (swapT ψ P.val) := by
    rw [show ip X (U ψ S p u) = _ from ip_sum X
      (fun P : JohnsonGenerating.Vertex n p => fun f => (u (JohnsonGenerating.wordDist S.val P.val):ℂ)*swapT ψ P.val f)]
    simp only [ip_mul]

  have linear_total {n d : ℕ} (ψ : Amp n d) (ha : Antisymmetric ψ)
      (hu : ∑ f, ‖ψ f‖^2=1) (c p : ℕ) (hp : p ≤ n) (u : ℕ → ℝ) :
      (∑ S : JohnsonGenerating.Vertex n c, ip ψ (U ψ S p u)) =
      Lval n c p u * D ψ 0 0 p / (n.choose p:ℝ) := by
    simp_rw [ip_U]
    rw [sum_comm,← one_sum ψ ha hu hp (Lval n c p u)]
    apply sum_congr rfl
    intro P _
    rw [← sum_mul,one_row]

  have bilin_total {n d : ℕ} (ψ : Amp n d) (c p q : ℕ) (hp : p ≤ q)
      (u v : ℕ → ℝ) :
      (∑ S : JohnsonGenerating.Vertex n c, ip (U ψ S p u) (U ψ S q v)) =
      ∑ P : JohnsonGenerating.Vertex n p, ∑ Q : JohnsonGenerating.Vertex n q, Kval n c p q u v (JohnsonGenerating.wordDist P.val Q.val) *
        ip (swapT ψ P.val) (swapT ψ Q.val) := by
    have h (S : JohnsonGenerating.Vertex n c) : ip (U ψ S p u) (U ψ S q v) =
        ∑ P : JohnsonGenerating.Vertex n p, ∑ Q : JohnsonGenerating.Vertex n q,
          (u (JohnsonGenerating.wordDist S.val P.val) * v (JohnsonGenerating.wordDist S.val Q.val)) *
            ip (swapT ψ P.val) (swapT ψ Q.val) := by
      rw [ip_comm,ip_U]
      apply sum_congr rfl
      intro P _
      rw [ip_comm,ip_U,mul_sum]
      simp only [mul_assoc]
    simp_rw [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro P _
    rw [sum_comm]
    apply sum_congr rfl
    intro Q _
    rw [← sum_mul]
    have he := radial_sum c P Q _ rfl hp (fun x y => u x*v y)
    rw [he]

  have square_nonneg {k c d : ℕ} (ψ : Amp (k+k) d) (ha : Antisymmetric ψ)
      (hu : ∑ f, ‖ψ f‖^2=1) (hc : 0<c) (hck : c ≤ k)
      (h : ℝ) (u v : ℕ → ℝ)
      (hz : ∀ b, 0<b → b<c → Kval (k+k) c c k u v b=0) :
      0 ≤ squareR k c h u v (D ψ) := by
    let X (S : JohnsonGenerating.Vertex (k+k) c) := U ψ S c u
    let Y (S : JohnsonGenerating.Vertex (k+k) c) := U ψ S k v
    have H := sum_nonneg (s:=univ) (fun S _ => triangle h ψ (X S) (Y S) hu)
    dsimp only [X,Y] at H
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,vcard] at H
    rw [linear_total ψ ha hu c c (by omega) u,linear_total ψ ha hu c k (by omega) v,
      bilin_total ψ c c c le_rfl u u,bilin_total ψ c k k le_rfl v v,
      bilin_total ψ c c k hck u v,
      same_sum ψ ha (show c ≤ k+k-c by omega),same_sum ψ ha (show k ≤ k+k-k by omega),
      mixed_sum ψ ha hc hck _ hz] at H
    exact H
  exact @square_nonneg

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 24000 in
/-- Sufficiency of the finite array criterion at any balanced cut. -/
theorem balanced_from_model {k₀ d₀ : ℕ}
    (bound :
      let n := k₀+k₀
      let C (r s : ℕ) : ℝ := r.choose s
      ∀ F : ℕ → ℕ → ℕ → ℝ,
        (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
        F 0 0 0=1 →
        (∀ x y z, F x y z=F y x z) →
        (∀ x y z, F x y z=F x z y) →
        (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
          ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
            (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
            (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
            (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
        (∀ c : ℕ, 0<c → c ≤ k₀ → ∀ (h : ℝ) (u v : ℕ → ℝ),
          let L (p : ℕ) (f : ℕ → ℝ) :=
            ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
          let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
            ∑ a ∈ range (c+1), C (p-b) a *
              ∑ i ∈ range (c-a+1), C b i *
                ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
                  (let j := c-(a+i+t)
                   C (n-q-b) j * (f (t+j) * g (i+j)))
          let R (p : ℕ) (f : ℕ → ℝ) :=
            (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
          let B := K c k₀ u v
          (∀ b, 0<b → b<c → B b=0) →
          0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
            2*h * (L k₀ v * F 0 0 k₀ / C n k₀) + R c u + R k₀ v +
            2*((B 0 + B c) * F 0 c k₀ / (C n c * C n k₀))) →
        F k₀ 0 0 ≤ C n k₀)
    (ψ₀ : (Fin (k₀+k₀) → Fin d₀) → ℂ) (ha₀ : Antisymmetric ψ₀)
    (hu₀ : ∑ f, ‖ψ₀ f‖^2=1) : purity ψ₀ ≤ 1 / ((k₀+k₀).choose k₀:ℝ) := by
  let D {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
    if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
      (FermionNetworkScale.scale n (n-r) c b : ℝ) *
        (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
          (lengths_symmetric n (n-r) c b) (ordered_size h)).re
    else 0

  have posC {n p : ℕ} (h : p ≤ n) : (0:ℝ) < n.choose p := by
    exact_mod_cast Nat.choose_pos h
  obtain ⟨h0,hp,h12,h23,rows⟩ := physical_rows ψ₀ ha₀ hu₀
  have hz (x y z : ℕ) (e : ¬ (x+y ≤ k₀+k₀ ∧ x+z ≤ k₀+k₀ ∧ y+z ≤ k₀+k₀)) :
      D ψ₀ x y z=0 := by unfold D; rw [dif_neg e]
  have hd := bound (D ψ₀) hz h0 h12 h23 rows
    (fun c hc hck h u v => cross_cut_square ψ₀ ha₀ hu₀ hc hck h u v)
  have hC := posC (show k₀ ≤ k₀+k₀ by omega)
  change D ψ₀ k₀ 0 0 = ((k₀+k₀).choose k₀:ℝ)^2 * purity ψ₀ at hp
  rw [hp] at hd
  apply (le_div_iff₀ hC).mpr
  apply le_of_mul_le_mul_left _ hC
  linear_combination hd

theorem first_bounds (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {k d : ℕ} (hl : 34 ≤ k) (hh : k ≤ 38)
    (ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric ψ) (hu : ∑ f, ‖ψ f‖^2=1) :
    purity ψ ≤ 1 / ((k+k).choose k : ℝ) := by
  by_cases le : k ≤ 35
  · exact balanced_from_model (h1 k hl le) ψ ha hu
  rcases (show k=36 ∨ k=37 ∨ k=38 by omega) with rfl|rfl|rfl
  · exact balanced_from_model h2 ψ ha hu
  · exact balanced_from_model h3 ψ ha hu
  · exact balanced_from_model h4 ψ ha hu

theorem main : H1 → H2 → H3 → H4 → OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1.H1 := by
  intro h1 h2 h3 h4 d k hl hu _ z X Y hx hy hno has _ _ B a b P Q Z _ _ _
  exact ExteriorCuts.necessary (first_bounds h1 h2 h3 h4 hl hu) z X Y hx hy hno has

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1

