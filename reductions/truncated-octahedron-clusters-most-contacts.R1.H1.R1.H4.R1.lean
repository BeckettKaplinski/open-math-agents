import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1

-- Reduction truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4.R1 of step truncated-octahedron-clusters-most-contacts.R1.H1.R1.H4
-- Credit: @0thomas
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Conjecture 2)
-- Source: https://github.com/DelicateNorman/pc-90112/blob/main/proof.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b864db58482b3641862b6481b14fd8a5d34c57ec/reductions/truncated-octahedron-clusters-most-contacts.R2.lean (via LTS Wiki)

/-!
A minimizer of r times the contact deficit minus three times the
population has strong finite-scale constraints. The fragment bound
forces cubic growth of balls, even for the intrinsic contact metric.
A maximizing packing has no empty cut, so its diameter is O(r).
Away from a quantitatively bounded exceptional set, whole neighbourhoods
have full degree and a uniform gap to non-neighbours.

H1 and H2 are local estimates, in three and two dimensions respectively.
H3 asks for a geometric comparison for just these regular clusters.
It uses only a fixed population. The two sides of each layer can use
unrelated planar witnesses. There is no common orientation, no lattice,
and no need to realize the proposed layer counts simultaneously.
-/

open Finset OMA.S_truncated_octahedron_clusters_most_contacts
namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1

/-- A robust local kissing bound. The outer cutoff is on squared distance. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fin 3 → ℝ), Packing x → ∀ i,
    (univ.filter fun j => 1 ≤ sqDist (x i) (x j) ∧ sqDist (x i) (x j) ≤ 5001/5000).card ≤ 12

/-- A support inequality for any one ordered pair of planar sets.
Only the internal contacts of the first set enter the score. -/
def H2 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2+(p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1:ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    S P ∧ S Q ∧ (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q)
  let J := fun P Q => E P P 1 / 2 + E P Q (1/3)
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  let b := fun s => 3/2*(A s-A (-s))
  ∀ P Q, V P Q → 0 < P.card → ∀ s : ℝ, |s| ≤ 3/2 →
    2*w s*Real.sqrt ((P.card:ℝ)-1/4) + b s ≤
      3*(P.card:ℝ)+(3/2-s)*P.card+(3/2+s)*Q.card-J P Q

/-- Geometric problem at a fixed population. At each layer i use
independent ordered planar pairs toward i+1 and i-1. Neither the sets
nor their scores need to match across any interface. Only the sum of
the scores is prescribed. All regularity tests are on the given finite
set, with no minimization over other populations. -/
def H3 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2+(p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1:ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    S P ∧ S Q ∧ (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q)
  let J := fun P Q => E P P 1 / 2 + E P Q (1/3)
  let test := fun (m q : ℕ) (u : ℝ) =>
    ∃ P Q : Finset (ℝ × ℝ), P.card = m ∧ Q.card = q ∧ V P Q ∧ u ≤ J P Q
  let box := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) (k : ℕ) =>
    univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let deg := fun {n : ℕ} (x : Fin n → Fin 3 → ℝ) (i : Fin n) =>
    (univ.filter fun j => sqDist (x i) (x j) = 1).card
  ∃ R : ℕ, ∀ r ≥ R, ∀ n ≤ nk (r+1), 43*r^3 < 54*n →
    ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    (∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y ≤ contacts x) →
    (∀ i, 6 ≤ deg x i ∧ deg x i ≤ 12 ∧
      (deg x i = 12 → ∀ j, 1 < sqDist (x i) (x j) → 5001/5000 < sqDist (x i) (x j))) →
    (∀ T : Finset (Fin n), 0 < T.card →
      let m := T.card
      let e := contacts (fun i : Fin T.card => x (T.orderEmbOfFin rfl i))
      let b := ∑ i ∈ T, (Tᶜ.filter fun j => sqDist (x i) (x j) = 1).card
      (6*r-3)*m < r*(e+b) ∧ 43*r^3*m^2 < 2*(3*m+r*b)^3) →
    (∀ i, ∀ k ≤ r, (k+1)^3 ≤ 16^3*(box x i k).card ∧ (box x i k).card ≤ (4*k+1)^3) →
    (∀ k : ℕ, r*((univ.filter fun i => deg x i < 12).biUnion fun i => box x i k).card <
      6*n*(4*k+1)^3) →
    (∀ z : Fin n → ℝ, (∀ i j, sqDist (x i) (x j) = 1 → |z j-z i| ≤ 1) →
      (∀ i j, z j-z i ≤ 65536*(2*r+1)) ∧
      ∀ i, ∀ k ≤ r, (k+1)^3 ≤ 16^3*(univ.filter fun p => |z p-z i| ≤ (k:ℝ)).card) →
    ∃ (h : ℕ) (m : ℕ → ℕ) (u v : ℕ → ℝ), m 0 = 0 ∧ m (h+1) = 0 ∧
      (∀ i < h, 0 < m (i+1)) ∧ (∑ i ∈ range h, m (i+1)) = n ∧
      (∀ i < h, test (m (i+1)) (m (i+2)) (u i) ∧ test (m (i+1)) (m i) (v i)) ∧
      2*(contacts x:ℝ) ≤ ∑ i ∈ range h, (u i+v i)

/-- Every step of enlarging a cube pays for its new contacts at most
twelve times. The cut inequality therefore forces cubic volume growth. -/
lemma grow {r k m q b : ℕ} (hk : k < r) (hm : (k+1)^3 ≤ 16^3*m)
    (hc : 43*r^3*m^2 < 2*(3*m+r*b)^3) (hd : 12*m+b ≤ 12*q) :
    (k+2)^3 ≤ 16^3*q := by
  by_contra! h
  have hb : 12*(16^3*m)+16^3*b ≤ 12*(16^3*q) := by
    linarith only [Nat.mul_le_mul_left (16^3) hd]
  have hq : 1 ≤ q := by
    have : 0 < (k+1)^3 := by positivity
    omega
  have ha : 15 ≤ k := by
    by_contra! hsmall
    have := Nat.pow_le_pow_left (show k+2 ≤ 16 by omega) 3
    omega
  have h1 : 16^3*b ≤ 40*(k+1)^2 := by
    have hpos := Nat.mul_le_mul_right k ha
    linarith only [hb,hm,h,hpos,ha]
  have h2 : 3*(16^3*m) ≤ 4*r*(k+1)^2 := by
    have hu := Nat.pow_le_pow_left (show 16*(k+2) ≤ 17*(k+1) by omega) 3
    have hv := Nat.mul_le_mul_right ((k+1)^2) (show k+1 ≤ r by omega)
    linarith only [hu,hv,h,hb,Nat.zero_le b,Nat.zero_le ((k+1)^3)]
  have h3 : 16^3*(3*m+r*b) ≤ 44*r*(k+1)^2 := by
    linarith only [h2,Nat.mul_le_mul_left r h1]
  have h4 : 2*(44*r*(k+1)^2)^3 ≤ (16^3)^3*(43*r^3*m^2) := by
    have h5 := Nat.mul_le_mul_left (r^3) (Nat.pow_le_pow_left hm 2)
    linarith only [h5,Nat.zero_le (r^3*m^2)]
  linarith only [Nat.pow_le_pow_left h3 3,h4,Nat.mul_lt_mul_of_pos_left hc
    (by norm_num : 0 < (16^3:ℕ)^3)]

lemma sparse {r n C f : ℕ} (ht : (6*r-3)*n < r*C) (hf : 2*C+f ≤ 12*n) :
    r*f < 6*n := by
  have hu := Nat.mul_le_mul_right n (show 6*r ≤ 6*r-3+3 by omega)
  linarith only [hu,ht,Nat.mul_le_mul_left r hf]

lemma balance (u : ℕ → ℝ) (h : ℕ) (hu : u 0 = 0) (hv : u h = 0) :
    (∑ i ∈ range h, u i) = ∑ i ∈ range h, u (i+1) := by
  have hh := sum_range_sub' u h
  rw [hu,hv,sum_sub_distrib] at hh
  linarith

/-- Half-open cubes of edge 1/2 contain at most one centre. -/
lemma cube_upper {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x) (i : Fin n) (k : ℕ) :
    (univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)).card ≤ (4*k+1)^3 := by
  let S := univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  let z (j : Fin n) (d : Fin 3) := 2*(x j d - x i d + k)
  have hz (j : ↥S) (d : Fin 3) : 0 ≤ z j.val d ∧ z j.val d ≤ 4*k := by
    obtain ⟨hl,hu⟩ := abs_le.mp ((mem_filter.mp j.property).2 d)
    unfold z
    constructor <;> linarith
  have hc (j : ↥S) (d : Fin 3) : ⌊z j.val d⌋₊ < 4*k+1 := by
    refine Nat.lt_succ_of_le ?_
    have hl := (Nat.floor_le (hz j d).1).trans (hz j d).2
    exact_mod_cast hl
  let f (j : ↥S) (d : Fin 3) : Fin (4*k+1) := ⟨_,hc j d⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hn
    have hu (d : Fin 3) : (x a.val d-x b.val d)^2 ≤ (1:ℝ)/4 := by
      have hh : ⌊z a.val d⌋₊ = ⌊z b.val d⌋₊ := congrArg Fin.val (congrFun hab d)
      have hl := Nat.floor_le (hz a d).1
      have hr := Nat.lt_floor_add_one (z a.val d)
      rw [hh] at hl hr
      have h1 := Nat.floor_le (hz b d).1
      have h2 := Nat.lt_floor_add_one (z b.val d)
      unfold z at hl hr h1 h2
      have hn' : |x a.val d-x b.val d| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
      nlinarith only [sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; exact hn' :
        |x a.val d-x b.val d| ≤ |(1:ℝ)/2|)]
    have hl := hp _ _ hn
    simp [sqDist,Fin.sum_univ_succ] at hl
    linarith only [hu 0, hu 1, hu 2, hl]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,S] using
    Fintype.card_le_of_injective f hi

lemma edge_step {p q : Fin 3 → ℝ} (h : sqDist p q = 1) (d : Fin 3) : |q d-p d| ≤ 1 := by
  have hh : (p d-q d)^2 ≤ sqDist p q :=
    single_le_sum (f:=fun a => (p a-q a)^2) (fun _ _ => sq_nonneg _) (mem_univ d)
  rw [h] at hh
  rw [abs_sub_comm,abs_le]
  constructor <;> nlinarith

lemma cut_bound {n : ℕ} (x : Fin n → Fin 3 → ℝ)
    (hd : ∀ i, (univ.filter fun j => sqDist (x i) (x j) = 1).card ≤ 12)
    (T U : Finset (Fin n)) (ht : T ⊆ U)
    (hu : ∀ i ∈ T, ∀ j, sqDist (x i) (x j) = 1 → j ∈ U) :
    12*T.card + (∑ i ∈ T, (Tᶜ.filter fun j => sqDist (x i) (x j) = 1).card) ≤
      12*U.card := by
  have he (i) (hi : i ∈ T) : (Tᶜ.filter fun j => sqDist (x i) (x j) = 1) =
      ((U \ T).filter fun j => sqDist (x i) (x j) = 1) := by
    ext j
    simp only [mem_filter,mem_compl,mem_sdiff]
    exact ⟨fun h => ⟨⟨hu _ hi j h.2,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have hs : (∑ i ∈ T, (Tᶜ.filter fun j => sqDist (x i) (x j) = 1).card) =
      ∑ j ∈ U \ T, (T.filter fun i => sqDist (x j) (x i) = 1).card := by
    rw [sum_congr rfl fun i hi => congrArg card (he i hi)]
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.flip]
  have hl (j) : (T.filter fun i => sqDist (x j) (x i) = 1).card ≤ 12 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hd j)
  rw [hs]
  have hb : (∑ j ∈ U \ T, (T.filter fun i => sqDist (x j) (x i) = 1).card) ≤
      ∑ _j ∈ U \ T, 12 := sum_le_sum fun j _ => hl j
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset ht] at hb
  have := card_le_card ht
  omega

theorem cube_lower {r n : ℕ} (x : Fin n → Fin 3 → ℝ)
    (hd : ∀ i, (univ.filter fun j => sqDist (x i) (x j) = 1).card ≤ 12)
    (hc : ∀ T : Finset (Fin n), 0 < T.card → 43*r^3*T.card^2 <
      2*(3*T.card+r*(∑ i ∈ T, (Tᶜ.filter fun j => sqDist (x i) (x j) = 1).card))^3)
    (v : Fin n → Fin 3 → ℝ)
    (hv : ∀ i j, sqDist (x i) (x j) = 1 → ∀ d, |v j d - v i d| ≤ 1)
    (i : Fin n) (k : ℕ) (hk : k ≤ r) :
    (k+1)^3 ≤ 16^3*(univ.filter fun j => ∀ d, |v j d - v i d| ≤ (k:ℝ)).card := by
  let S := fun k : ℕ => univ.filter fun j => ∀ d, |v j d - v i d| ≤ (k:ℝ)
  have hp (t) : 0 < (S t).card := card_pos.mpr ⟨i,by simp [S]⟩
  change _ ≤ 16^3*(S k).card
  induction k with
  | zero => have := hp 0; norm_num; omega
  | succ k ih =>
    have ht : S k ⊆ S (k+1) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,fun d => ?_⟩
      push_cast
      linarith only [(mem_filter.mp hj).2 d]
    have hu : ∀ a ∈ S k, ∀ j, sqDist (x a) (x j) = 1 → j ∈ S (k+1) := by
      intro a ha j hj
      refine mem_filter.mpr ⟨mem_univ _,fun d => ?_⟩
      push_cast
      linarith only [abs_sub_le (v j d) (v a d) (v i d),hv _ _ hj d,(mem_filter.mp ha).2 d]
    exact grow hk (ih (by omega)) (hc (S k) (hp k)) (cut_bound x hd _ _ ht hu)

open OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1 (degree_sum)

lemma few {n : ℕ} (x : Fin n → Fin 3 → ℝ)
    (hd : ∀ i, (univ.filter fun j => sqDist (x i) (x j) = 1).card ≤ 12) :
    2*contacts x + (univ.filter fun i =>
      (univ.filter fun j => sqDist (x i) (x j) = 1).card < 12).card ≤ 12*n := by
  let d (i : Fin n) := (univ.filter fun j => sqDist (x i) (x j) = 1).card
  change 2*contacts x + (univ.filter fun i => d i < 12).card ≤ _
  rw [← degree_sum,card_filter,← sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin n, 12 := by
      apply sum_le_sum
      intro i _
      change d i+(if d i < 12 then 1 else 0) ≤ 12
      have hh : d i ≤ 12 := hd i
      split <;> omega
    _ = _ := by simp [Nat.mul_comm]

/-- At scale k count every site within a k-cube of a deficient centre. -/
theorem collar {r n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x)
    (hd : ∀ i, (univ.filter fun j => sqDist (x i) (x j) = 1).card ≤ 12)
    (ht : (6*r-3)*n < r*contacts x) (k : ℕ) :
    let F := univ.filter fun i => (univ.filter fun j => sqDist (x i) (x j) = 1).card < 12
    r*(F.biUnion fun i => univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)).card <
      6*n*(4*k+1)^3 := by
  intro F
  let S := fun i : Fin n => univ.filter fun j => ∀ d, |x j d - x i d| ≤ (k:ℝ)
  have hf : r*F.card < 6*n := sparse ht (few x hd)
  have he : (F.biUnion S).card ≤ F.card*(4*k+1)^3 := by
    calc
      _ ≤ ∑ i ∈ F, (S i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ F, (4*k+1)^3 := sum_le_sum fun i _ => cube_upper x hp i k
      _ = _ := by simp
  exact (Nat.mul_le_mul_left r he).trans_lt (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hf (by positivity))

lemma common (u v d : Fin 3 → ℝ) : sqDist (u + d) (v + d) = sqDist u v := by
  simp [sqDist]

/-- A maximizing cluster has no empty cut. Move the two parts to
opposite sides of a supporting plane with one new contact. -/
lemma connected {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x)
    (hu : ∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y ≤ contacts x)
    (S : Finset (Fin n)) (hs : S.Nonempty) (hne : (univ \ S).Nonempty) :
    ∃ a ∈ S, ∃ b ∉ S, sqDist (x a) (x b) = 1 := by
  by_contra! hgap
  have adj (i j : Fin n) (h : sqDist (x i) (x j) = 1) : i ∈ S ↔ j ∈ S := by
    constructor
    · exact fun hi => Classical.byContradiction fun hj => hgap i hi j hj h
    · exact fun hj => Classical.byContradiction fun hi => hgap j hj i hi (by rw [OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.flip]; exact h)
  obtain ⟨a,ha,la⟩ := S.exists_min_image (fun i => x i 0) hs
  obtain ⟨b,hb,lb⟩ := (univ \ S).exists_max_image (fun i => x i 0) hne
  have hb' : b ∉ S := (mem_sdiff.mp hb).2
  let d : Fin 3 → ℝ := fun k => x b k - x a k + if k = 0 then 1 else 0
  let y (i : Fin n) := if i ∈ S then x i + d else x i
  have cross (i j : Fin n) (hi : i ∈ S) (hj : j ∉ S) : 1 ≤ sqDist (y i) (y j) := by
    have l : 1 ≤ y i 0 - y j 0 := by
      simp only [y, if_pos hi, if_neg hj, Pi.add_apply, d, if_true]
      linarith only [la i hi, lb j (mem_sdiff.mpr ⟨mem_univ _,hj⟩)]
    unfold sqDist
    rw [Fin.sum_univ_three]
    nlinarith only [l, sq_nonneg (y i 1 - y j 1), sq_nonneg (y i 2 - y j 2)]
  have he : sqDist (y a) (y b) = 1 := by
    simp [sqDist, y, ha, hb', d, Fin.sum_univ_three]
    left
    ring
  have h0 : sqDist (x a) (x b) ≠ 1 := fun e => hb' ((adj a b e).mp ha)
  refine (not_lt_of_ge (hu y ?_)) ?_
  · intro i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa only [y, if_pos hi, if_pos hj, common] using hp i j hij
    · exact cross i j hi hj
    · rw [OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.flip]
      exact cross j i hj hi
    · simpa only [y, if_neg hi, if_neg hj] using hp i j hij
  · unfold contacts
    refine Set.ncard_lt_ncard ?_
    refine ⟨?_, ?_⟩
    · rintro ⟨i,j⟩ ⟨ij,h⟩
      change sqDist (x i) (x j) = 1 at h
      refine ⟨ij, ?_⟩
      change sqDist (y i) (y j) = 1
      by_cases hi : i ∈ S
      · simp only [y, if_pos hi, if_pos ((adj i j h).mp hi), common, h]
      · simp only [y, if_neg hi, if_neg (mt (adj i j h).mpr hi), h]
    · intro h
      rcases lt_or_gt_of_ne (show a ≠ b from fun e => hb' (e ▸ ha)) with ab | ba
      · exact h0 (h (show (a,b) ∈ _ from ⟨ab, he⟩)).2
      · rw [OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.flip] at he h0
        exact h0 (h (show (b,a) ∈ _ from ⟨ba, he⟩)).2

lemma windows {n L r : ℕ} (S : ℕ → Finset (Fin n))
    (hs : ∀ i < L, (r+1)^3 ≤ 16^3*(S i).card)
    (hd : ∀ i < L, ∀ j < L, i < j → Disjoint (S i) (S j)) :
    L*(r+1)^3 ≤ 16^3*n := by
  have hc : (↑(range L) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj h
    have hu := mem_range.mp hi
    have hv := mem_range.mp hj
    rcases lt_or_gt_of_ne h with h | h
    · exact hd i hu j hv h
    · exact (hd j hv i hu h).symm
  have hh : ((range L).biUnion S).card ≤ n := by
    simpa using card_le_univ ((range L).biUnion S)
  calc
    _ = ∑ _ ∈ range L, (r+1)^3 := by simp
    _ ≤ ∑ j ∈ range L, 16^3*(S j).card :=
      sum_le_sum fun i hi => hs i (mem_range.mp hi)
    _ ≤ _ := by
      rw [← mul_sum, ← card_biUnion hc]
      exact Nat.mul_le_mul_left _ hh

lemma window_cap {r n L : ℕ} (hn : n ≤ nk (r+1))
    (hc : L*(r+1)^3 ≤ 16^3*n) : L ≤ 65536 := by
  rw [OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.order_formula] at hn
  have hu : n ≤ 16*(r+1)^3 := by
    linarith only [hn,Nat.zero_le r,Nat.zero_le (r^2)]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (r+1)^3)
  linarith only [hc,hu]

/-- No scalar observable increasing by at most one along every
contact has an interval of length one missing from its values. -/
lemma step {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x)
    (hu : ∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y ≤ contacts x)
    (z : Fin n → ℝ) (hz : ∀ i j, sqDist (x i) (x j) = 1 → |z j-z i| ≤ 1)
    (i j : Fin n) (a : ℝ) (hi : z i ≤ a) (hj : a < z j) :
    ∃ b, a < z b ∧ z b ≤ a+1 := by
  let S := univ.filter fun p => z p ≤ a
  obtain ⟨p,hp',q,hq,he⟩ := connected x hp hu S ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun h => hj.not_ge (mem_filter.mp h).2⟩⟩
  have hh : z p ≤ a := (mem_filter.mp hp').2
  exact ⟨q,lt_of_not_ge (fun h => hq (mem_filter.mpr ⟨mem_univ _,h⟩)),by
    linarith only [hh,(abs_le.mp (hz _ _ he)).2]⟩

/-- At scale k fit pairwise disjoint k-balls centred on consecutive
windows. This also applies to distance in the contact graph. -/
lemma chain {n L k : ℕ} (z : Fin n → ℝ)
    (hm : ∀ i, (k+1)^3 ≤ 16^3*(univ.filter fun p => |z p-z i| ≤ (k:ℝ)).card)
    (a : ℕ → ℝ) (hs : ∀ u v : ℕ, u < v → a u+(2*k+1) ≤ a v)
    (ha : ∀ u < L, ∃ p, a u < z p ∧ z p ≤ a u+1) :
    L*(k+1)^3 ≤ 16^3*n := by
  by_cases hL : L = 0
  · simp [hL]
  have hn : ∀ u : ℕ, ∃ p : Fin n, u < L → a u < z p ∧ z p ≤ a u+1 := by
    intro u
    by_cases h : u < L
    · obtain ⟨p,hp⟩ := ha u h; exact ⟨p,fun _ => hp⟩
    · obtain ⟨p,_⟩ := ha 0 (by omega)
      exact ⟨p,fun hl => (h hl).elim⟩
  choose p hp using hn
  let S := fun u => univ.filter fun j => |z j-z (p u)| ≤ (k:ℝ)
  apply windows S (fun u _ => hm (p u))
  intro u hu v hv huv
  rw [disjoint_left]
  intro j hj hj'
  linarith only [(abs_le.mp (mem_filter.mp hj).2).2,(abs_le.mp (mem_filter.mp hj').2).1,
    (hp u hu).2,(hp v hv).1,hs _ _ huv]

theorem limit {n r : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x)
    (hu : ∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y ≤ contacts x)
    (hn : n ≤ nk (r+1)) (z : Fin n → ℝ)
    (hz : ∀ i j, sqDist (x i) (x j) = 1 → |z j-z i| ≤ 1)
    (hm : ∀ i, (r+1)^3 ≤ 16^3*(univ.filter fun p => |z p-z i| ≤ (r:ℝ)).card)
    (i j : Fin n) :
    z j-z i ≤ 65536*(2*r+1) := by
  by_contra! h
  let a := fun u : ℕ => z i+(u:ℝ)*(2*r+1)
  have hs (u v : ℕ) (h : u < v) : a u+(2*r+1) ≤ a v := by
    have hu : (u:ℝ)+1 ≤ v := by exact_mod_cast h
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*(r:ℝ)+1)]
  have he (u : ℕ) (hh : u < 65537) : ∃ p, a u < z p ∧ z p ≤ a u+1 := by
    apply step x hp hu z hz i j
    · exact le_add_of_nonneg_right (by positivity)
    · have h' : (u:ℝ) ≤ 65536 := by exact_mod_cast (show u ≤ 65536 by omega)
      unfold a
      linarith only [h,mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 2*(r:ℝ)+1)]
  have := window_cap hn (chain z hm a hs he)
  omega

lemma shell {n : ℕ} (a : H1) (x : Fin n → Fin 3 → ℝ) (hp : Packing x) (i : Fin n) :
    let d := (univ.filter fun j => sqDist (x i) (x j) = 1).card
    d ≤ 12 ∧ (d = 12 → ∀ j, 1 < sqDist (x i) (x j) → 5001/5000 < sqDist (x i) (x j)) := by
  let S := univ.filter fun j => sqDist (x i) (x j) = 1
  let T := univ.filter fun j => 1 ≤ sqDist (x i) (x j) ∧ sqDist (x i) (x j) ≤ 5001/5000
  have hc : T.card ≤ 12 := a n x hp i
  have hs : S ⊆ T := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hj).2]; norm_num⟩
  refine ⟨(card_le_card hs).trans hc,?_⟩
  intro hd j h
  by_contra! hh
  have he : S = T := eq_of_subset_of_card_le hs (hc.trans hd.ge)
  have hj : j ∈ S := he.symm ▸ (show j ∈ T from mem_filter.mpr ⟨mem_univ _,h.le,hh⟩)
  exact h.ne (mem_filter.mp hj).2.symm

lemma enough {r n : ℕ} (x : Fin n → Fin 3 → ℝ) (hr : 3 ≤ r)
    (ht : ∀ T : Finset (Fin n), 0 < T.card → (6*r-3)*T.card <
      r*(contacts (fun i : Fin T.card => x (T.orderEmbOfFin rfl i))+
        (∑ i ∈ T, (Tᶜ.filter fun j => sqDist (x i) (x j) = 1).card))) (i : Fin n) :
    6 ≤ (univ.filter fun j => sqDist (x i) (x j) = 1).card := by
  have h := ht {i} (by simp)
  have h0 : contacts (fun j : Fin ({i} : Finset (Fin n)).card =>
      x (({i} : Finset (Fin n)).orderEmbOfFin rfl j)) = 0 := by
    unfold contacts
    have hz : ∀ a b : Fin ({i} : Finset (Fin n)).card, ¬ a < b := by
      intro a b h
      have hh := b.isLt
      have hs : ({i} : Finset (Fin n)).card = 1 := card_singleton _
      omega
    simp [hz]
  rw [h0,zero_add,sum_singleton,card_singleton,mul_one] at h
  by_contra! hu
  have hs : (({i} : Finset (Fin n))ᶜ.filter fun j => sqDist (x i) (x j) = 1).card ≤ 5 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (by omega)
  have := Nat.mul_le_mul_left r hs
  omega

-- Credit: @drdedge for the telescoping of layer charges. Here there is
-- one independent total score for each direction at a layer.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b864db58482b3641862b6481b14fd8a5d34c57ec/reductions/truncated-octahedron-clusters-most-contacts.R2.lean#L1486-L1508 (via LTS Wiki)
lemma combine (m u v w b s : ℕ → ℝ) (h : ℕ) (C : ℝ)
    (m0 : m 0 = 0) (mh : m (h+1) = 0)
    (s0 : s 0 = -3/2) (sh : s h = 3/2) (b0 : b 0 = 0) (bh : b h = 0)
    (up : ∀ i < h, 2*w (i+1)*Real.sqrt (m (i+1)-1/4) + b (i+1) ≤
      3*m (i+1)+(3/2-s (i+1))*m (i+1)+(3/2+s (i+1))*m (i+2)-u i)
    (down : ∀ i < h, 2*w i*Real.sqrt (m (i+1)-1/4) - b i ≤
      3*m (i+1)+(3/2+s i)*m (i+1)+(3/2-s i)*m i-v i)
    (cost : 2*C ≤ ∑ i ∈ range h, (u i+v i)) :
    (∑ i ∈ range h, ((s (i+1)-s i)*m (i+1)+(w i+w (i+1))*Real.sqrt (m (i+1)-1/4))) ≤
      6 * (∑ i ∈ range h, m (i+1)) - C := by
  let f := fun i => ((3/2-s i)*m i-(3/2+s i)*m (i+1)+b i)/2
  have he := balance f h (by dsimp [f]; rw [m0,s0,b0]; ring)
    (by dsimp [f]; rw [mh,sh,bh]; ring)
  calc
    _ ≤ ∑ i ∈ range h, (6*m (i+1)-(u i+v i)/2+(f i-f (i+1))) := by
      apply sum_le_sum
      intro i hi
      dsimp [f]
      linarith only [up i (mem_range.mp hi),down i (mem_range.mp hi)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,he,← mul_sum,← sum_div]
      linarith only [cost]

lemma oriented (a : H2) {h n C : ℕ} (m : ℕ → ℕ) (u v : ℕ → ℝ)
    (m0 : m 0 = 0) (mh : m (h+1) = 0) (hp : ∀ i < h, 0 < m (i+1))
    (hn : (∑ i ∈ range h, m (i+1)) = n) (cost : 2*(C:ℝ) ≤ ∑ i ∈ range h, (u i+v i)) :
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2+(p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1:ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let V := fun P Q : Finset (ℝ × ℝ) =>
    S P ∧ S Q ∧ (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q)
  let J := fun P Q => E P P 1 / 2 + E P Q (1/3)
  let test := fun (m q : ℕ) (u : ℝ) =>
    ∃ P Q : Finset (ℝ × ℝ), P.card = m ∧ Q.card = q ∧ V P Q ∧ u ≤ J P Q
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  (∀ i < h, test (m (i+1)) (m (i+2)) (u i) ∧ test (m (i+1)) (m i) (v i)) →
  ∀ s : ℕ → ℝ, s 0 = -3/2 → s h = 3/2 → (∀ i ≤ h, |s i| ≤ 3/2) →
    (∑ i ∈ range h, ((s (i+1)-s i)*m (i+1)+(w (s i)+w (s (i+1)))*
      Real.sqrt ((m (i+1):ℝ)-1/4))) ≤ 6*(n:ℝ)-C+13/80 := by
  intro D E S V J test A w he s s0 sh hs
  let b := fun s => 3/2*(A s-A (-s))
  have side (m q : ℕ) (u : ℝ) (ht : test m q u) (hm : 0 < m) (t : ℝ) (hs : |t| ≤ 3/2) :
      2*w t*Real.sqrt ((m:ℝ)-1/4)+b t ≤ 3*(m:ℝ)+(3/2-t)*m+(3/2+t)*q-u := by
    obtain ⟨P,Q,rfl,rfl,hV,hJ⟩ := ht
    exact (a P Q hV hm t hs).trans (sub_le_sub_left hJ _)
  let M := fun i => (m i:ℝ)
  have hc : (∑ i ∈ range h, M (i+1)) = (n:ℝ) := by
    simpa [M] using congrArg (Nat.cast : ℕ → ℝ) hn
  have hstep := combine M u v (w ∘ s) (b ∘ s) s h C (by simp [M,m0]) (by simp [M,mh])
    s0 sh (by norm_num [b,A,s0]) (by norm_num [b,A,sh])
    (fun i hi => side _ _ _ (he i hi).1 (hp i hi) _ (hs _ hi))
    (fun i hi => by
      have hh := side _ _ _ (he i hi).2 (hp i hi) (-s i) (by rw [abs_neg]; exact hs _ hi.le)
      have hw : w (-s i) = w (s i) := by
        dsimp [w]; rw [neg_neg]; congr 1; ring
      have hb : b (-s i) = -b (s i) := by dsimp [b]; rw [neg_neg]; ring
      rw [hw,hb,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg] at hh
      exact hh) cost
  rw [hc] at hstep
  exact hstep.trans (le_add_of_nonneg_right (by norm_num))

theorem main : H1 → H2 → H3 → OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.H4 := by
  intro a b c
  unfold OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.H4
  intro A w F P
  obtain ⟨R,hR⟩ := c
  refine ⟨max R 3,?_⟩
  intro r hr n hn hlarge C hx hmin hcuts
  obtain ⟨x,hp,rfl⟩ := hx
  have hr' : 3 ≤ r := by omega
  have hr0 : (0:ℤ) < r := by omega
  have hm (y : Fin n → Fin 3 → ℝ) (hy : Packing y) : contacts y ≤ contacts x := by
    have hh := (hmin _ hn y hy).1
    dsimp [P] at hh
    by_contra! h
    linarith only [hh,mul_lt_mul_of_pos_left (show (contacts x:ℤ) < contacts y by omega) hr0]
  have hcut := hcuts x hp rfl
  have hc := fun T ht => (hcut T ht).2.1
  have hd := fun i => (shell a x hp i).1
  have hl : (6*r-3)*n < r*contacts x := by
    have h0 := (hmin 0 (Nat.zero_le _) (fun _ _ => 0) (by intro i; exact Fin.elim0 i)).2
      (by nlinarith [Nat.zero_le (r^3)])
    dsimp [P] at h0
    have hh := mul_nonneg hr0.le (Int.natCast_nonneg (contacts (fun _ : Fin 0 => fun _ => 0)))
    zify [show 3 ≤ 6*r by omega]
    linarith only [h0,hh]
  have hh (z : Fin n → ℝ) (hz : ∀ i j, sqDist (x i) (x j) = 1 → |z j-z i| ≤ 1) (i)
      (k : ℕ) (hk : k ≤ r) :
      (k+1)^3 ≤ 16^3*(univ.filter fun p => |z p-z i| ≤ (k:ℝ)).card := by
    simpa using cube_lower x hd hc (fun i _ => z i) (fun u v huv _ => hz u v huv) i k hk
  obtain ⟨h,m,u,v,h0,hf,hpos,heq,ht,hw⟩ := hR r (by omega) n hn hlarge x hp hm
    (fun i => ⟨enough x hr' (fun T ht => (hcut T ht).1) i,shell a x hp i⟩)
    (fun T ht => ⟨(hcut T ht).1,hc T ht⟩)
    (fun i k hk => ⟨cube_lower x hd hc x (fun _ _ h => edge_step h) i k hk,cube_upper x hp i k⟩)
    (collar x hp hd hl)
    (fun z hz => ⟨limit x hp hm hn z hz (fun i => hh z hz i r le_rfl),hh z hz⟩)
  exact ⟨h,fun i => m (i+1),hpos,heq,oriented b m u v h0 hf hpos heq hw ht⟩

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1_H4_R1

