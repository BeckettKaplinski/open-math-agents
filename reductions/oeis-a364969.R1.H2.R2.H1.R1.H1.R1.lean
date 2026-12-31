import OMAReductions.R_oeis_a364969_R1_H2_R2_H1_R1

/-!
# A364969: sample a rank bound at fourth-power endpoints

Credit: @qtyan0721 with OpenAI Codex (GPT-6).
Source: https://oeis.org/A364969
Target: the loss estimate in #423355.

Freeze the rows at 1,...,b throughout a block, including rows with
fewer than twenty visits. This increases losses and decreases retained
terms. Bound the former at the right endpoint. At the left endpoint,
subtracting *all* replay prefixes from the count of twos underestimates
the retained count, even when some visits were odd.

The resulting conditions only use one prefix histogram and one odd-rank
sample per block. They do not use the evolving row selection or residual
counts. The constant 30 is experimental. Both estimates are open.
-/

namespace OMA.R_oeis_a364969_R1_H2_R2_H1_R1_H1_R1
open OMA.S_oeis_a364969 Finset
open OMA.R_oeis_a364969_R1_H2_R2_H1_R1 (mono replay)

/-- The complete replay prefixes leave at least ten times the
rounded-up thirtieth of the initial two-count. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    let s := max 96 (4*b^4)
    let d := (pre s).count 2
    (∑ w ∈ Icc 1 b, (pre ((pre (s-2)).count w)).count 2) +
      10 * ((d+29)/30) ≤ d

/-- The odd visits to the first b rows whose rank looks up a two,
through the last admissible source index in the block. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    let s := max 96 (4*b^4)
    (∑ j ∈ range (4*(b+1)^4-3), if (j+1)%2=1 ∧ a (j+1) ∈ Icc 1 b ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ≤
      ((pre s).count 2+29)/30

lemma freeze {n u : ℕ} {W V : Finset ℕ} (ns : n ≤ u) (sub : W ⊆ V) :
    (∑ j ∈ range n, if (j+1)%2=1 ∧ a (j+1) ∈ W ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ≤ (∑ j ∈ range u, if (j+1)%2=1 ∧ a (j+1) ∈ V ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ∧ (∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ V) ∧ a (j+3)=2 then 1 else 0) ≤ (∑ j ∈ range u, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=2 then 1 else 0) := by
  have ext (f : ℕ → ℕ) : ∑ j ∈ range n, f j ≤ ∑ j ∈ range u, f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono ns) (fun _ _ _ => Nat.zero_le _)
  constructor
  · refine le_trans ?_ (ext _)
    apply sum_le_sum
    intro j _
    split
    · rename_i h
      split
      · exact le_rfl
      · rename_i ne
        exact (ne ⟨h.1,sub h.2.1,h.2.2⟩).elim
    · exact Nat.zero_le _
  · refine le_trans ?_ (ext _)
    apply sum_le_sum
    intro j _
    split
    · rename_i h
      split
      · exact le_rfl
      · rename_i ne
        exact (ne ⟨h.1.imp_right (fun z k => z (sub k)),h.2⟩).elim
    · exact Nat.zero_le _

lemma across {m n u g : ℕ} {W V : Finset ℕ}
    (lo : m ≤ n) (hi : n ≤ u) (sub : W ⊆ V)
    (left : (∑ w ∈ V, (pre ((pre m).count w)).count 2) + 10*g ≤ (pre (m+2)).count 2)
    (right : (∑ j ∈ range u, if (j+1)%2=1 ∧ a (j+1) ∈ V ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ≤ g) : 10 * (∑ j ∈ range n, if (j+1)%2=1 ∧ a (j+1) ∈ W ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ≤ (∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=2 then 1 else 0) := by
  have eq := replay V m 2
  rw [if_neg (by decide : (2:ℕ) ≠ 1),zero_add] at eq
  have lower : 10*g ≤ (∑ j ∈ range m, if ((j+1)%2=1 ∨ a (j+1) ∉ V) ∧ a (j+3)=2 then 1 else 0) := by
    omega
  exact (Nat.mul_le_mul_left 10 ((freeze hi sub).1.trans right)).trans
    (lower.trans (freeze lo sub).2)

lemma locate {n : ℕ} (hn : 94 ≤ n) :
    ∃ b : ℕ, 2 ≤ b ∧ max 96 (4*b^4) ≤ n+2 ∧ n+2 < 4*(b+1)^4 := by
  have ex : ∃ b : ℕ, n+2 < 4*(b+1)^4 := by
    have h := Nat.le_self_pow (by decide : 4 ≠ 0) (n+1)
    exact ⟨n, by omega⟩
  let b := Nat.find ex
  have high : n+2 < 4*(b+1)^4 := Nat.find_spec ex
  have ge : 2 ≤ b := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show b+1 ≤ 2 by omega) 4
    norm_num at this
    omega
  have le := Nat.find_min ex (show b-1 < b by omega)
  rw [show b-1+1=b by omega] at le
  exact ⟨b,ge,max_le (by omega) (by omega),high⟩

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R2_H1_R1.H1 := by
  intro left right n hn
  let W := (Icc 1 (n+2)).filter fun w => 4 * w^4 ≤ n+2 ∧ 20 ≤ (pre n).count w
  change 10 * (∑ j ∈ range n, if (j+1)%2=1 ∧ a (j+1) ∈ W ∧
      a ((pre (j+1)).count (a (j+1))) = 2 then 1 else 0) ≤ (∑ j ∈ range n, if ((j+1)%2=1 ∨ a (j+1) ∉ W) ∧ a (j+3)=2 then 1 else 0)
  by_cases ge : 94 ≤ n
  · obtain ⟨b,hb,lo,hi⟩ := locate ge
    have sub : W ⊆ Icc 1 b := by
      intro w hw
      obtain ⟨p,q,_⟩ := mem_filter.mp hw
      refine mem_Icc.mpr ⟨(mem_Icc.mp p).1,?_⟩
      by_contra! big
      have := Nat.pow_le_pow_left (show b+1 ≤ w from big) 4
      omega
    let s := max 96 (4*b^4)
    have ls : 96 ≤ s := le_max_left _ _
    have low : s ≤ n+2 := lo
    refine across (m:=s-2) (u:=4*(b+1)^4-3) (g:=((pre s).count 2+29)/30)
      (by omega) (by omega) sub ?_ (right b hb)
    rw [show s-2+2=s by omega]
    exact left b hb
  have empty : W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨p,q,r⟩ := mem_filter.mp hw
    have l := (mem_Icc.mp p).1
    have u : w ≤ 2 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 3 ≤ w by omega) 4
      norm_num at this
      omega
    have c := mono w (show n ≤ 93 by omega)
    rcases (show w=1 ∨ w=2 by omega) with rfl | rfl
    · have : (pre 93).count 1 < 20 := by decide +kernel
      omega
    · have : (pre 93).count 2 < 20 := by decide +kernel
      omega
  rw [empty]
  simp

end OMA.R_oeis_a364969_R1_H2_R2_H1_R1_H1_R1
