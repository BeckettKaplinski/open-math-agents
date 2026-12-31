import OMAReductions.R_oeis_a383730_c2_R3

/-!
# Two counts controlling fixed positive margins in A383730

Credit: @al5ar8
Source: https://oeis.org/A383730

H1 counts row endpoints near the origin. H2 counts preferred moves
that are accepted and land in the direction of the move within three
step lengths of the origin. Neither count uses a fixed margin parameter.

Follow a position forward to the next accepted proposal in the same
row, or to the last step if all proposals are rejected. At each rejection
inside a row the quantity 4a(n) + (-1)^n (1 - 2t(n+1)) is unchanged.
At a positive margin its absolute value is at most 6t(n+1) - 5. This
forces the selected step to contribute to one of the two counts.
At most 4C positions with margin in [1,C] can use a given step.
-/

namespace OMA.R_oeis_a383730_c2_R3_H2_R1

open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Finset

/-- Only o(D) of the first D rows end at distance less than twice their length. -/
def H1 : Prop :=
  ∀ p : ℕ, ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
    p * #((Icc 1 D).filter fun m => |a (m*(m+1)/2)| < 2*(m : ℤ)) ≤ D

/-- Among the first D rows, count successful preferred moves whose
signed landing position lies strictly between zero and three step lengths. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
    p * #((range (D*(D+1)/2)).filter fun j =>
      a j + (t (j+1) : ℤ)*(-1)^j ∉ pre j ∧
      0 < (-1 : ℤ)^j * a (j+1) ∧ (-1 : ℤ)^j * a (j+1) < 3*(t (j+1) : ℤ)) ≤ D

lemma row_tail (D n : ℕ) (hn : n < D*(D+1)/2) :
    ∃ m ∈ Icc 1 D, n < m*(m+1)/2 ∧
      ∀ i, n ≤ i → i < m*(m+1)/2 → t (i+1) + m*(m+1)/2 = m+i+1 := by
  let T := fun m : ℕ => m*(m+1)/2
  have inc : StrictMono T := tri_inc
  let r := Nat.findGreatest (fun u => T u < n+1) (n+1)
  have hr : T r < n+1 := Nat.findGreatest_spec (P := fun u => T u < n+1)
    (Nat.zero_le _) (by simp [T])
  have hD : r < D := inc.lt_iff_lt.mp (show T r < T D from hr.trans_le hn)
  have ht : n < T (r+1) := by
    by_contra! h
    have : r+1 ≤ r := Nat.le_findGreatest (P := fun u => T u < n+1)
      ((inc.id_le _).trans (h.trans (Nat.le_succ _))) (by omega)
    omega
  refine ⟨r+1,mem_Icc.mpr ⟨by omega,hD⟩,ht,?_⟩
  intro i hi hi'
  change i < T (r+1) at hi'
  have e : Nat.findGreatest (fun u => T u < i+1) (i+1) = r := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨(inc.id_le r).trans (hr.le.trans (Nat.add_le_add_right hi 1)),
      fun _ => hr.trans_le (Nat.add_le_add_right hi 1),?_⟩
    intro u hu _ h
    have := inc.monotone (show r+1 ≤ u by omega)
    omega
  have hx : t (i+1) = i+1-T r := by unfold t; rw [e]
  have hs : T (r+1) = T r + (r+1) := tri_step r
  change t (i+1) + T (r+1) = r+1+i+1
  omega

/-- Select the next successful preferred move, stopping at the end of the row. -/
lemma follow (D n : ℕ) (hn : n < D*(D+1)/2) (ha : |a n| < t (n+1)) :
    ∃ j : ℕ, t (j+1) + n = t (n+1) + j ∧
      4*a n + (-1)^n * (1-2*(t (n+1) : ℤ)) =
        4*a j + (-1)^j * (1-2*(t (j+1) : ℤ)) ∧
      (j ∈ ((Icc 1 D).filter fun m => |a (m*(m+1)/2)| < 2*(m : ℤ)).image
              (fun m => m*(m+1)/2-1) ∪
        ((range (D*(D+1)/2)).filter fun i =>
          a i + (t (i+1) : ℤ)*(-1)^i ∉ pre i ∧
          0 < (-1 : ℤ)^i * a (i+1) ∧ (-1 : ℤ)^i * a (i+1) < 3*(t (i+1) : ℤ))) := by
  classical
  obtain ⟨m,hm,hend,ht⟩ := row_tail D n hn
  let M := m*(m+1)/2
  let hit := fun i : ℕ => a i + (t (i+1) : ℤ)*(-1)^i ∉ pre i
  let F := fun i : ℕ => 4*a i + (-1)^i * (1-2*(t (i+1) : ℤ))
  change n < M at hend
  have ex : ∃ i, n ≤ i ∧ (i+1 = M ∨ hit i) :=
    ⟨M-1,by omega,Or.inl (by omega)⟩
  let j := Nat.find ex
  obtain ⟨hj,hstop⟩ : n ≤ j ∧ (j+1 = M ∨ hit j) := Nat.find_spec ex
  have hj' : j < M := by
    have : j ≤ M-1 := Nat.find_min' ex ⟨by omega,Or.inl (by omega)⟩
    omega
  have fixed : F n = F j := by
    suffices ∀ i, n ≤ i → i ≤ j → F n = F i from this j hj le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hi ih =>
      intro hij
      have hbad : ¬ hit i := fun h => Nat.find_min ex (show i < j from hij) ⟨hi,.inr h⟩
      have ht' := ht i hi (show i < M by omega)
      have ht'' := ht (i+1) (by omega) (show i+1 < M by omega)
      change t (i+2) + M = m+(i+1)+1 at ht''
      change t (i+1) + M = m+i+1 at ht'
      have hlen : t (i+1+1) = t (i+1)+1 := by change t (i+2) = _; omega
      rw [ih (by omega)]
      unfold F
      unfold hit at hbad
      rw [step,if_neg hbad,pow_succ,hlen]
      push_cast
      ring
  have hn' := ht n le_rfl hend
  have hrow := ht j hj hj'
  have hlen : t (j+1)+n = t (n+1)+j := by omega
  have hle : t (n+1) ≤ t (j+1) := by omega
  refine ⟨j,hlen,fixed,?_⟩
  have b : |F n| ≤ 6*(t (n+1) : ℤ)-5 := by
    rw [abs_lt] at ha
    unfold F
    rw [abs_le]
    rcases neg_one_pow_eq_or ℤ n with s|s <;> rw [s] <;>
      simp only [one_mul,neg_one_mul] <;> omega
  rw [fixed,abs_le] at b
  unfold F at b
  by_cases good : hit j
  · apply mem_union.mpr; right
    have hmd := (mem_Icc.mp hm).2
    have hu : M ≤ D*(D+1)/2 := tri_inc.monotone hmd
    refine mem_filter.mpr ⟨mem_range.mpr (hj'.trans_le hu),good,?_⟩
    unfold hit at good
    rw [step,if_pos good]
    rcases neg_one_pow_eq_or ℤ j with s|s <;> rw [s] at b ⊢ <;>
      simp only [one_mul,neg_one_mul,mul_one,mul_neg_one] at b ⊢ <;> omega
  · apply mem_union.mpr; left
    have endeq := hstop.resolve_right good
    have htj : t (j+1) = m := by change t (j+1)+M = m+j+1 at hrow; omega
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,?_⟩,show M-1=j by omega⟩
    change |a M| < _
    unfold hit at good
    rw [← endeq,step,if_neg good,abs_lt]
    rcases neg_one_pow_eq_or ℤ j with s|s <;> rw [s] at b ⊢ <;>
      simp only [one_mul,neg_one_mul,mul_one,mul_neg_one] at b ⊢ <;> omega


/-- A finite inequality with a constant independent of the number of rows. -/
theorem count_by_endpoints (C D : ℕ) :
    #((range (D*(D+1)/2)).filter fun n =>
      |a n| < t (n+1) ∧ (t (n+1) : ℤ) ≤ |a n| + C) ≤
    (#((Icc 1 D).filter fun m => |a (m*(m+1)/2)| < 2*(m : ℤ)) +
     #((range (D*(D+1)/2)).filter fun j =>
      a j + (t (j+1) : ℤ)*(-1)^j ∉ pre j ∧
      0 < (-1 : ℤ)^j * a (j+1) ∧ (-1 : ℤ)^j * a (j+1) < 3*(t (j+1) : ℤ))) * (C*4) := by
  classical
  let S := (range (D*(D+1)/2)).filter fun n =>
      |a n| < t (n+1) ∧ (t (n+1) : ℤ) ≤ |a n| + C
  let A := (Icc 1 D).filter fun m => |a (m*(m+1)/2)| < 2*(m : ℤ)
  let B := (range (D*(D+1)/2)).filter fun j =>
      a j + (t (j+1) : ℤ)*(-1)^j ∉ pre j ∧
      0 < (-1 : ℤ)^j * a (j+1) ∧ (-1 : ℤ)^j * a (j+1) < 3*(t (j+1) : ℤ)
  let W := A.image (fun m => m*(m+1)/2-1) ∪ B
  let F := fun i : ℕ => 4*a i + (-1)^i * (1-2*(t (i+1) : ℤ))
  have dest : ∀ n ∈ S, ∃ j, t (j+1)+n = t (n+1)+j ∧ F n = F j ∧ j ∈ W := by
    intro n hn
    obtain ⟨hm,h,_⟩ := mem_filter.mp hn
    exact follow D n (mem_range.mp hm) h
  choose! f hf using dest
  have hW : #W ≤ #A + #B := (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  let V := (univ : Finset Bool)
  let code := fun n : ℕ => (f n,((t (n+1) : ℤ)-|a n|).toNat,
    decide (0 ≤ a n),decide ((-1 : ℤ)^n=1))
  have card : #S ≤ #(W ×ˢ (Icc 1 C ×ˢ (V ×ˢ V))) := by
    apply card_le_card_of_injOn code
    · intro n hn
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hn
      have hval : ((t (n+1) : ℤ)-|a n|).toNat ∈ Icc 1 C := mem_Icc.mpr ⟨by omega,by omega⟩
      exact mem_product.mpr ⟨(hf n hn).2.2,
        mem_product.mpr ⟨hval,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩⟩
    · intro i hi j hj h
      obtain ⟨_,h₁,_⟩ := mem_filter.mp hi
      obtain ⟨_,h₂,_⟩ := mem_filter.mp hj
      change code i = code j at h
      simp only [code,Prod.mk.injEq] at h
      obtain ⟨h₀,hc,ha,hp⟩ := h
      have hs : (-1 : ℤ)^i = (-1)^j := by
        have hiff : ((-1 : ℤ)^i = 1) ↔ ((-1 : ℤ)^j = 1) := by
          simpa only [decide_eq_true_eq] using
            (show decide ((-1 : ℤ)^i = 1) = true ↔ decide ((-1 : ℤ)^j = 1) = true by rw [hp])
        have := neg_one_pow_eq_or ℤ i
        have := neg_one_pow_eq_or ℤ j
        omega
      have hsign : (0 ≤ a i) ↔ (0 ≤ a j) := by
        simpa only [decide_eq_true_eq] using
          (show decide (0 ≤ a i) = true ↔ decide (0 ≤ a j) = true by rw [ha])
      have hmar : (t (i+1) : ℤ) - |a i| = (t (j+1) : ℤ) - |a j| := by omega
      obtain ⟨hu,hv,_⟩ := hf i hi
      obtain ⟨hu',hv',_⟩ := hf j hj
      rw [h₀] at hu hv
      have same := hv.trans hv'.symm
      unfold F at same
      rw [hs] at same
      rw [abs_eq_max_neg,abs_eq_max_neg] at hmar
      rcases neg_one_pow_eq_or ℤ j with s|s <;> rw [s] at same <;>
        simp only [one_mul,neg_one_mul] at same <;> omega
  simp only [card_product,Nat.card_Icc,V,card_univ,Fintype.card_bool] at card
  rw [show C+1-1 = C by omega] at card
  exact card.trans (Nat.mul_le_mul_right _ hW)

/-- In particular the fixed-margin count is always O(CD), without H1 or H2. -/
theorem uniform_bound (C D : ℕ) :
    #((range (D*(D+1)/2)).filter fun n =>
      |a n| < t (n+1) ∧ (t (n+1) : ℤ) ≤ |a n| + C) ≤ (7*D+1) * (C*4) := by
  let A := (Icc 1 D).filter fun m => |a (m*(m+1)/2)| < 2*(m : ℤ)
  let B := (range (D*(D+1)/2)).filter fun j =>
      a j + (t (j+1) : ℤ)*(-1)^j ∉ pre j ∧
      0 < (-1 : ℤ)^j * a (j+1) ∧ (-1 : ℤ)^j * a (j+1) < 3*(t (j+1) : ℤ)
  have ha : #A ≤ D := by
    have h : #A ≤ #(Icc 1 D) := card_filter_le _ _
    rw [Nat.card_Icc] at h
    omega
  have hb : #B ≤ 6*D+1 := by
    have fresh : ∀ j ∈ B, a (j+1) ∉ pre j := by
      intro j hj
      obtain ⟨_,hp,_⟩ := mem_filter.mp hj
      rw [step,if_pos hp]
      exact hp
    have ne : ∀ i j, j ∈ B → i < j → a (i+1) ≠ a (j+1) := by
      intro i j hj hlt h
      exact fresh j hj ((mem_pre _ _).mpr ⟨i+1,hlt,h⟩)
    have hc : #B ≤ #(Icc (-3*(D : ℤ)) (3*(D : ℤ))) := by
      apply card_le_card_of_injOn (fun j => a (j+1))
      · intro j hj
        obtain ⟨hm,_,hl,hu⟩ := mem_filter.mp hj
        have := step_in_prefix D j (mem_range.mp hm)
        change a (j+1) ∈ Icc (-3*(D : ℤ)) (3*(D : ℤ))
        apply mem_Icc.mpr
        rcases neg_one_pow_eq_or ℤ j with s|s <;> rw [s] at hl hu <;>
          simp only [one_mul,neg_one_mul] at hl hu <;> omega
      · intro i hi j hj h
        exact le_antisymm (le_of_not_gt fun g => ne j i hi g h.symm)
          (le_of_not_gt fun g => ne i j hj g h)
    rw [Int.card_Icc] at hc
    omega
  have hsum : #A + #B ≤ 7*D+1 := by omega
  exact (count_by_endpoints C D).trans (Nat.mul_le_mul_right _ hsum)

theorem main : H1 → H2 → OMA.R_oeis_a383730_c2_R3.H2 := by
  intro h1 h2 C p
  obtain ⟨N,hN⟩ := h1 (2*p*(C*4))
  obtain ⟨M,hM⟩ := h2 (2*p*(C*4))
  refine ⟨max N M,fun D hd => ?_⟩
  let A := (Icc 1 D).filter fun m => |a (m*(m+1)/2)| < 2*(m : ℤ)
  let B := (range (D*(D+1)/2)).filter fun j =>
      a j + (t (j+1) : ℤ)*(-1)^j ∉ pre j ∧
      0 < (-1 : ℤ)^j * a (j+1) ∧ (-1 : ℤ)^j * a (j+1) < 3*(t (j+1) : ℤ)
  have ha : 2*p*(C*4) * #A ≤ D := hN D (by omega)
  have hb : 2*p*(C*4) * #B ≤ D := hM D (by omega)
  have hs : p * ((#A + #B) * (C*4)) ≤ D := by
    have eq : 2*(p*((#A + #B)*(C*4))) = 2*p*(C*4)* #A + 2*p*(C*4)* #B := by ring
    omega
  exact (Nat.mul_le_mul_left p (count_by_endpoints C D)).trans hs

end OMA.R_oeis_a383730_c2_R3_H2_R1
