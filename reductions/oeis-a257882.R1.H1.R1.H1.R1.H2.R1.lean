import OMAReductions.R_oeis_a257882_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a257882 Finset
open scoped Classical

/-- Compare two simultaneous prefixes. F sums ascent origins,
Q sums descent lengths and D counts pairs of consecutive descents.
The clipping height c can be chosen after seeing the two prefixes. -/
def H1 : Prop := ∀ (d : ℤ) (n c : ℕ),
    let F := fun k => ∑ i ∈ (range k).filter (fun i => 0 < y 0 d (i+1)), x 0 d i
    let Q := fun n : ℕ => ∑ i ∈ range n, max 0 (-y 0 d (i+1))
    let D := fun n : ℕ => (((range n).filter fun i =>
      y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card : ℤ)
    3*(n:ℤ)*c ≤ 2*F (n+1) + 2*F (2*n+1) + 2*Q n +
      c*(D n + D (2*n)) + (c:ℤ)*(c+1)

/-- The residual condition involves only the differences. It
allows the two error terms to trade off on a subsequence. -/
def H2 : Prop := ∀ (d : ℤ) (M : ℕ), ∃ m ≥ M,
    let Q := fun n : ℕ => ∑ i ∈ range n, max 0 (-y 0 d (i+1))
    let D := fun n : ℕ => (((range n).filter fun i =>
      y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card : ℤ)
    8*Q (2*m) + 12*(m:ℤ)*(D (2*m) + D (4*m)) + 36*m ≤ 6*(m:ℤ)^2

lemma triangle (b : ℕ) :
    2*(∑ q ∈ Icc (1:ℤ) b, q) = (b:ℤ)*(b+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : Icc (1:ℤ) (↑(b+1)) = insert ((b:ℤ)+1) (Icc (1:ℤ) b) := by
      ext q; simp only [mem_Icc,mem_insert]; omega
    rw [e,sum_insert (by simp)]
    push_cast
    linarith

lemma deficits (X : ℕ → ℤ) (hi : Function.Injective X) (hn : ∀ i, 0 ≤ X i)
    (c N : ℕ) : 2*(∑ i ∈ range N, max 0 ((c:ℤ)-X i)) ≤ (c:ℤ)*(c+1) := by
  let g := fun i => (c:ℤ)-X i
  let T := (range N).filter fun i => 0 < g i
  have inj : Function.Injective g := by
    intro i j e
    unfold g at e
    exact hi (by omega)
  have sub : T.image g ⊆ Icc (1:ℤ) c := by
    intro z hz
    obtain ⟨i,ht,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨(mem_filter.mp ht).2, sub_le_self _ (hn i)⟩
  have eq : (∑ i ∈ range N, max 0 ((c:ℤ)-X i)) = ∑ q ∈ T.image g, q := by
    rw [sum_image inj.injOn]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    change max 0 (g i) = _
    split <;> omega
  rw [eq,← triangle]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    fun _ h _ => le_trans (by decide) (mem_Icc.mp h).1) (by decide)

/-- Spend the first inequality twice on the first n edges,
the second once on the next n edges. Each vertex deficit r
can then occur at most twice, including at the join. -/
lemma combine (n : ℕ) (c : ℤ) (u q r : ℕ → ℤ) (hr : ∀ i, 0 ≤ r i)
    (first : ∀ i, c ≤ u i + q i + r i)
    (last : ∀ i, c ≤ u i + r i + r (i+1)) :
    3*(n:ℤ)*c ≤ (∑ i ∈ range n, u i) + (∑ i ∈ range (2*n), u i) +
      2*(∑ i ∈ range n, q i) + 2*∑ i ∈ range (2*n+1), r i := by
  have p : (∑ _i ∈ range n, c) ≤ ∑ i ∈ range n, (u i + q i + r i) :=
    sum_le_sum fun i _ => first i
  have t : (∑ _i ∈ range n, c) ≤ ∑ i ∈ range n, (u (n+i) + r (n+i) + r (n+i+1)) :=
    sum_le_sum fun i _ => last (n+i)
  have shift := sum_range_sub (fun i => r (n+i)) n
  simp only [← Nat.add_assoc,Nat.add_zero] at shift
  rw [sum_sub_distrib] at shift
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at p t
  rw [two_mul n,sum_range_succ r,sum_range_add u,sum_range_add r]
  linarith only [p,t,shift,hr n,hr (n+n)]

lemma cost_bound (k : ℕ) (c : ℤ) (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i)
    (bad : ℕ → Prop) [DecidablePred bad] :
    (∑ i ∈ range k, (f i + f (i+1) + if bad i then c else 0)) ≤
      2*(∑ i ∈ range (k+1), f i) + c*((range k).filter bad).card := by
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  linarith only [sum_range_succ f k,sum_range_succ' f k,hf 0,hf k]

theorem two_scales : H1 := by
  intro d n c F Q D
  let X := x 0 d
  let Y := fun i : ℕ => y 0 d (i+1)
  let f := fun i => if 0 < Y i then X i else 0
  let bad := fun i => Y i < 0 ∧ Y (i+1) < 0
  let u := fun i => f i + f (i+1) + if bad i then (c:ℤ) else 0
  let q := fun i => max 0 (-Y i)
  let r := fun i => max 0 ((c:ℤ)-X i)
  obtain ⟨ix,_,hx,_,ne⟩ := Kimberling.basics 0 d le_rfl
  have zero (i : ℕ) : Y i ≠ 0 := ne i
  have pos (i : ℕ) : 0 ≤ X i := hx i
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; split; exact pos i; exact le_rfl
  have hr (i : ℕ) : 0 ≤ r i := le_max_left _ _
  have hq (i : ℕ) : 0 ≤ q i := le_max_left _ _
  have gap (i : ℕ) : (c:ℤ) ≤ X i + r i := by unfold r; omega
  have local_cost (i : ℕ) :
      (c:ℤ) ≤ u i + q i + r i ∧ (c:ℤ) ≤ u i + r i + r (i+1) := by
    have left := gap i
    have right := gap (i+1)
    have eq : X (i+1) = X i + Y i := Kimberling.x_add 0 d i
    have fq := hq i
    have fr := hr i
    have fs := hr (i+1)
    by_cases p : 0 < Y i
    · have le : X i ≤ u i := by
        have fi : f i = X i := if_pos p
        unfold u
        have := hf (i+1)
        split <;> omega
      omega
    have neg : Y i < 0 := by have := zero i; omega
    by_cases p' : 0 < Y (i+1)
    · have le : X (i+1) ≤ u i := by
        have fj : f (i+1) = X (i+1) := if_pos p'
        unfold u
        have := hf i
        split <;> omega
      have e : -Y i ≤ q i := le_max_right _ _
      omega
    have hb : bad i := ⟨neg,by have := zero (i+1); omega⟩
    have le : (c:ℤ) ≤ u i := by
      unfold u
      rw [if_pos hb]
      linarith only [hf i,hf (i+1)]
    omega
  have cost (k : ℕ) : (∑ i ∈ range k, u i) ≤ 2*F (k+1) + c*D k := by
    have eq : F (k+1) = ∑ i ∈ range (k+1), f i := by unfold F; rw [sum_filter]
    rw [eq]
    exact cost_bound k c f hf bad
  have comb := combine n c u q r hr (fun i => (local_cost i).1) (fun i => (local_cost i).2)
  have cap : 2*(∑ i ∈ range (2*n+1), r i) ≤ (c:ℤ)*(c+1) :=
    deficits X ix pos c _
  have eq : Q n = ∑ i ∈ range n, q i := rfl
  rw [eq]
  linarith only [comb,cap,cost n,cost (2*n)]

/-- At n = 2m choose the clipping level 3m. The first moment
must meet the target at one of the two adjacent scales. -/
theorem either_scale (h : H1) (d : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    let F := fun k => ∑ i ∈ (range k).filter (fun i => 0 < y 0 d (i+1)), x 0 d i
    let Q := fun n : ℕ => ∑ i ∈ range n, max 0 (-y 0 d (i+1))
    let D := fun n : ℕ => (((range n).filter fun i =>
      y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card : ℤ)
    8*Q (2*m) + 12*(m:ℤ)*(D (2*m) + D (4*m)) + 36*m ≤ 6*(m:ℤ)^2 →
    3*(2*(m:ℤ)+1)^2 ≤ 16*F (2*m+1) ∨
    3*(4*(m:ℤ)+1)^2 ≤ 16*F (4*m+1) := by
  intro F Q D budget
  have e : 3*((2*m:ℕ):ℤ)*(↑(3*m:ℕ)) ≤
      2*F (2*m+1) + 2*F (2*(2*m)+1) + 2*Q (2*m) +
      (↑(3*m:ℕ):ℤ)*(D (2*m) + D (2*(2*m))) + (↑(3*m:ℕ):ℤ)*(↑(3*m:ℕ)+1) :=
    h d (2*m) (3*m)
  rw [show 2*(2*m) = 4*m by omega] at e
  push_cast at e
  by_contra! bad
  have pos : 1 ≤ (m:ℤ) := by omega
  linarith only [budget, bad.1, bad.2, pos, e]

theorem main : H1 → H2 → OMA.R_oeis_a257882_R1_H1_R1_H1_R1.H2 := by
  intro h test d M
  obtain ⟨m,hm,budget⟩ := test d (M+1)
  rcases either_scale h d m (by omega) budget with l|r
  · refine ⟨2*m+1,by omega,?_⟩
    push_cast
    exact l
  · refine ⟨4*m+1,by omega,?_⟩
    push_cast
    exact r

/-- The parent separately asks for a 5/32 downward-variation
bound (its H3). Given that bound it suffices to have at most
one consecutive-descent pair per hundred moves along a
subsequence of prefixes of length divisible by four. -/
theorem from_sibling (travel : OMA.R_oeis_a257882_R1_H1_R1_H1_R1.H3)
    (sparse : ∀ (d : ℤ) (M : ℕ), ∃ m ≥ M,
      25 * ((range (4*m)).filter fun i =>
        y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card ≤ m) : H2 := by
  intro d M
  obtain ⟨L,hL⟩ := travel d
  obtain ⟨m,hm,hd⟩ := sparse d (M+L+1100)
  refine ⟨m,by omega,?_⟩
  intro Q D
  let w := fun j => max 0 (-y 0 d j)
  have step : Q (2*m) + w 0 = ∑ j ∈ range (2*m+1), w j :=
    (sum_range_succ' w (2*m)).symm
  have t : 32*(∑ j ∈ range (2*m+1), w j) ≤ 5*((↑(2*m+1:ℕ):ℤ))^2 :=
    hL _ (by omega)
  rw [← step] at t
  push_cast at t
  have w0 : 0 ≤ w 0 := le_max_left _ _
  have hi : 25 * D (4*m) ≤ m := by unfold D; exact_mod_cast hd
  have sub : D (2*m) ≤ D (4*m) := by
    unfold D
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro i h
    obtain ⟨h,p⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h; omega),p⟩
  have dsum : 25*(D (2*m) + D (4*m)) ≤ 2*(m:ℤ) := by omega
  have size : 1100 ≤ (m:ℤ) := by omega
  have mul := mul_le_mul_of_nonneg_left dsum (show 0 ≤ (m:ℤ) by omega)
  have sq := mul_le_mul_of_nonneg_left size (show 0 ≤ (m:ℤ) by omega)
  linarith only [t,w0,mul,sq,size]

end OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1
