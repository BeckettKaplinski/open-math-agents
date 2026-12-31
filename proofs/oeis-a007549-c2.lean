import OMAStatements.S_oeis_a007549_c2
open Finset OMA.S_oeis_a007549_c2

namespace A7549

private theorem grow {α : Type} [CommSemiring α] (m : ℕ) (w : ℕ → α) :
    ∑ g ∈ graphs (m+1), w (blocks g) =
      ∑ g ∈ graphs m, ((m+1 : ℕ) : α) * w (blocks g + 1) +
        (∑ g ∈ graphs m, (blocks g : α) * w (blocks g)) := by
  rw [graphs, sum_biUnion, ← sum_add_distrib]
  · refine sum_congr rfl fun g _ => ?_
    rw [sum_image, choices, sum_disjSum]
    · simp [blocks]
    · intro i _ j _ h
      exact (List.cons.inj h).1
  · intro g _ h _ ne
    apply disjoint_left.mpr
    intro l hl hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    obtain ⟨j, _, e⟩ := mem_image.mp hr
    exact ne (List.cons.inj e).2.symm

private def seq (i : ℕ) : ℕ :=
  if i = 0 then 1 else
    let recVal := fun j => if _h : j < i then seq j else 0
    (L i + 2) * recVal (f i) +
      ∑ k ∈ range (L i), (1 - R i k) * recVal (f i + 2^k * (1 - R i k))
termination_by i

private theorem existsSeq : Kurkov seq := by
  constructor
  · rw [seq, if_pos rfl]
  intro i hi
  have hpow : 2 ^ L i ≤ i := Nat.pow_log_le_self 2 hi.ne'
  have hf : f i < i := Nat.sub_lt hi (by positivity)
  conv => lhs; rw [seq, if_neg hi.ne']
  simp only [dif_pos hf]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hlt : 2^k < (2:ℕ)^L i :=
    Nat.pow_lt_pow_right (by decide) (mem_range.mp hk)
  have hmul : 2^k * (1 - R i k) ≤ 2^k := by
    simp
  have h : f i + 2^k * (1 - R i k) < i := by unfold f; omega
  rw [dif_pos h]

private def bits (m i : ℕ) := ∑ k ∈ range m, R i k
private def incoming (m : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  ∑ k ∈ range m, (1 - R i k) * b (i + 2^k * (1 - R i k))

private theorem bitShift {k m : ℕ} (hk : k < m) (i : ℕ) :
    R (2^m+i) k = R i k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  unfold R
  rw [hd, pow_add, pow_succ, mul_assoc, Nat.mul_add_div (by positivity),
    Nat.mul_add_mod]

private theorem splitBits (m i : ℕ) (hi : i < 2^m) (b : ℕ → ℕ) :
    bits (m+1) i = bits m i ∧ bits (m+1) (2^m+i) = bits m i + 1 ∧
    incoming (m+1) b i = incoming m b i + b (2^m+i) ∧
    incoming (m+1) b (2^m+i) = incoming m (fun j => b (2^m+j)) i := by
  have low : R i m = 0 := by simp [R, Nat.div_eq_of_lt hi]
  have high : R (2^m+i) m = 1 := by
    unfold R
    rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hi]
  unfold bits incoming
  simp only [sum_range_succ, low, high, Nat.sub_zero, mul_one, one_mul,
    Nat.sub_self, zero_mul, add_zero, add_comm i (2^m)]
  refine ⟨trivial, ?_, trivial, ?_⟩
  · exact congrArg (· + 1) <| sum_congr rfl fun k hk => bitShift (mem_range.mp hk) i
  · refine sum_congr rfl fun k hk => ?_
    rw [bitShift (mem_range.mp hk), add_assoc]


private theorem transfer (m : ℕ) (b w : ℕ → ℕ) :
    ∑ i ∈ range (2^m), incoming m b i * w (bits m i + 1) =
    ∑ i ∈ range (2^m), b i * bits m i * w (bits m i) := by
  induction m generalizing b w with
  | zero => simp [incoming, bits]
  | succ m ih =>
    rw [pow_succ, mul_two, sum_range_add, sum_range_add]
    have h := ih (fun j => b (2^m+j)) (fun k => w (k+1))
    calc
      _ = (∑ i ∈ range (2^m), (incoming m b i + b (2^m+i)) * w (bits m i+1)) +
          ∑ i ∈ range (2^m), incoming m (fun j => b (2^m+j)) i * w (bits m i+1+1) := by
            congr 1
            · refine sum_congr rfl fun i hi => ?_
              obtain ⟨l, _, a, _⟩ := splitBits m i (mem_range.mp hi) b
              rw [l,a]
            · refine sum_congr rfl fun i hi => ?_
              obtain ⟨_, r, _, a⟩ := splitBits m i (mem_range.mp hi) b
              rw [r,a]
      _ = _ := by
        simp only [add_mul, sum_add_distrib]
        rw [ih b w, h, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨l,r,_,_⟩ := splitBits m i (mem_range.mp hi) b
        rw [l,r]
        ring

private theorem upper {b : ℕ → ℕ} (hb : Kurkov b) (m i : ℕ) (hi : i < 2^m) :
    b (2^m+i) = (m+2)*b i + incoming m b i := by
  have hl : L (2^m+i) = m :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  have hf : f (2^m+i) = i := by simp [f, hl]
  rw [hb.2 _ (by positivity), hl, hf]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [bitShift (mem_range.mp hk)]

private theorem distribution {b : ℕ → ℕ} (hb : Kurkov b) (m : ℕ) (w : ℕ → ℕ) :
    ∑ g ∈ graphs (m+1), w (blocks g) =
      ∑ i ∈ range (2^m), b i * w (bits m i + 1) := by
  induction m generalizing w with
  | zero => rw [grow]; simp [graphs, blocks, bits, hb.1]
  | succ m ih =>
    rw [grow]
    simp only [Nat.cast_id]
    rw [ih (fun k => (m+2) * w (k+1)), ih (fun k => k * w k),
        pow_succ, mul_two, sum_range_add]
    calc
      _ = (∑ i ∈ range (2^m), b i * w (bits m i+1)) +
          (∑ i ∈ range (2^m), (m+2)*b i * w (bits m i+1+1)) +
          ∑ i ∈ range (2^m), b i * bits m i * w (bits m i+1) := by
            simp only [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            ring
      _ = _ := by
        rw [← transfer m b (fun k => w (k+1))]
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨l,r,_,_⟩ := splitBits m i (mem_range.mp hi) b
        rw [l,r, upper hb m i (mem_range.mp hi)]
        ring

private noncomputable def weight (n k : ℕ) (x : ℝ) :=
  Real.exp (n*x) * (1+x)^k

private theorem iterateD (m : ℕ) :
    D^[m] Real.exp = fun x => ∑ g ∈ graphs m, weight (m+1) (blocks g) x := by
  induction m with
  | zero => funext x; simp [graphs, blocks, weight]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    let n := m+1
    let dw := fun k : ℕ => Real.exp (n*x) * n * (1+x)^k +
      Real.exp (n*x) * (k * (1+x)^(k-1))
    have hd (k : ℕ) : HasDerivAt (weight n k) (dw k) x := by
      unfold weight dw
      simpa using! (((hasDerivAt_id' x).const_mul (n : ℝ)).exp.mul
        (((hasDerivAt_id' x).const_add 1).pow k))
    have hs := HasDerivAt.fun_sum (u := graphs m)
      (A := fun g => weight n (blocks g)) (A' := fun g => dw (blocks g))
      (fun g _ => hd (blocks g))
    unfold D
    rw [hs.deriv, mul_sum, grow m (fun k => weight (n+1) k x), ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    change Real.exp x * (1+x) * dw (blocks g) =
      (n : ℝ) * weight (n+1) (blocks g+1) x + (blocks g : ℝ) * weight (n+1) (blocks g) x
    unfold dw weight
    cases blocks g with
    | zero => simp [add_mul, Real.exp_add]; ring
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ,
        add_mul, one_mul, Real.exp_add, pow_succ]
      ring

end A7549

open A7549

theorem OMA.solution : type_of% @OMA.S_oeis_a007549_c2.main := by
  refine ⟨by simp [a, graphs], ⟨seq, existsSeq⟩, ?_, ?_⟩
  · intro b hb n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    simpa [a] using distribution hb m (fun _ => 1)
  · intro n _
    rw [iterateD]
    simp [a, weight]
