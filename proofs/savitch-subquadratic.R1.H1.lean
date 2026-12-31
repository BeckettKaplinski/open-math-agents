import OMAReductions.R_savitch_subquadratic_R1
import Mathlib

open OMA.S_savitch_subquadratic

private theorem encodeBits_prefix_free (bs₁ bs₂ u₁ u₂ : List Bool)
    (h : (bs₁.flatMap fun b => [true, b]) ++ [false, false] ++ u₁ =
         (bs₂.flatMap fun b => [true, b]) ++ [false, false] ++ u₂) :
    bs₁ = bs₂ ∧ u₁ = u₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.cons.injEq,
        true_and] at h
      exact ⟨rfl, h⟩
    | cons b₂ r₂ =>
      simp [List.flatMap_cons] at h
  | cons b₁ r₁ ih =>
    cases bs₂ with
    | nil =>
      simp [List.flatMap_cons] at h
    | cons b₂ r₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨hb, hrest⟩ := h
      subst hb
      have hrest' :
          (r₁.flatMap fun b => [true, b]) ++ [false, false] ++ u₁ =
          (r₂.flatMap fun b => [true, b]) ++ [false, false] ++ u₂ := by
        simpa [List.append_assoc] using hrest
      obtain ⟨hr, hu⟩ := ih r₂ hrest'
      exact ⟨congrArg (List.cons b₁) hr, hu⟩

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (bitsVal bs)

private theorem bitsVal_bits (m : ℕ) : bitsVal (Nat.bits m) = m := by
  have hb0 : Nat.bits 0 = [] := rfl
  induction m using Nat.binaryRec with
  | zero => simp [hb0, bitsVal]
  | bit b m ih =>
    by_cases h : m = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [hb0, bitsVal]
    · rw [Nat.bits_append_bit m b (fun hm => by subst hm; cases b <;> simp_all)]
      simp [bitsVal, ih]

private theorem code_prefix_free (m₁ m₂ : ℕ) (u₁ u₂ : List Bool)
    (h : code m₁ ++ u₁ = code m₂ ++ u₂) : m₁ = m₂ ∧ u₁ = u₂ := by
  unfold code at h
  obtain ⟨hb, hu⟩ := encodeBits_prefix_free (Nat.bits m₁) (Nat.bits m₂) u₁ u₂ h
  refine ⟨?_, hu⟩
  have h1 := congrArg bitsVal hb
  simpa [bitsVal_bits] using h1

private theorem adj_bits_length {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => adj i j).length = n * n := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem encode_inj (n₁ : ℕ) (adj₁ : Fin n₁ → Fin n₁ → Bool) (s₁ t₁ : ℕ)
    (n₂ : ℕ) (adj₂ : Fin n₂ → Fin n₂ → Bool) (s₂ t₂ : ℕ)
    (h : encode n₁ adj₁ s₁ t₁ = encode n₂ adj₂ s₂ t₂) :
    n₁ = n₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  unfold encode at h
  have h1 : code n₁ ++ (((List.finRange n₁).flatMap fun i => (List.finRange n₁).map fun j => adj₁ i j) ++
              (code s₁ ++ code t₁)) =
            code n₂ ++ (((List.finRange n₂).flatMap fun i => (List.finRange n₂).map fun j => adj₂ i j) ++
              (code s₂ ++ code t₂)) := by
    simpa [List.append_assoc] using h
  obtain ⟨hn, h2⟩ := code_prefix_free n₁ n₂ _ _ h1
  subst hn
  have hlen :
      ((List.finRange n₁).flatMap fun i => (List.finRange n₁).map fun j => adj₁ i j).length =
      ((List.finRange n₁).flatMap fun i => (List.finRange n₁).map fun j => adj₂ i j).length := by
    rw [adj_bits_length, adj_bits_length]
  obtain ⟨_, h3⟩ := List.append_inj h2 hlen
  obtain ⟨hs, h4⟩ := code_prefix_free s₁ s₂ (code t₁) (code t₂) h3
  obtain ⟨ht, _⟩ := code_prefix_free t₁ t₂ [] [] (by simpa using h4)
  exact ⟨rfl, hs, ht⟩

private theorem run_det (q : ℕ) (M : Machine q) (x : List Bool) (t₁ t₂ : ℕ) (c : Config q)
    (r₁ r₂ : Bool × ℕ) (h₁ : M.run x t₁ c = some r₁) (h₂ : M.run x t₂ c = some r₂) :
    r₁ = r₂ := by
  induction t₁ generalizing t₂ c r₁ r₂ with
  | zero => simp [Machine.run] at h₁
  | succ t₁ ih =>
    cases t₂ with
    | zero => simp [Machine.run] at h₂
    | succ t₂ =>
      simp only [Machine.run] at h₁ h₂
      cases hs : M.step x c with
      | inl b =>
        rw [hs] at h₁ h₂
        simp only [Option.some.injEq] at h₁ h₂
        rw [← h₁, ← h₂]
      | inr c' =>
        rw [hs] at h₁ h₂
        simp only [Option.map_eq_some_iff] at h₁ h₂
        obtain ⟨u₁, hu₁, rfl⟩ := h₁
        obtain ⟨u₂, hu₂, rfl⟩ := h₂
        have hu := ih t₂ c' u₁ u₂ hu₁ hu₂
        subst hu
        rfl

private theorem move_apply_le (mv : Move) (i : ℕ) : mv.apply i ≤ i + 1 := by
  cases mv <;> (simp [Move.apply]; try omega)

private theorem run_space_aux {q : ℕ} (M : Machine q) (x : List Bool) (t : ℕ) (c : Config q)
    (b : Bool) (m : ℕ) (h : M.run x t c = some (b, m)) : m ≤ c.workHead + t := by
  induction t generalizing c b m with
  | zero => simp [Machine.run] at h
  | succ t ih =>
    simp only [Machine.run] at h
    cases hs : M.step x c with
    | inl b' =>
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    | inr c' =>
      rw [hs] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨b', m'⟩, hm', heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      have hrec := ih c' b' m' hm'
      have hstep : c'.workHead ≤ c.workHead + 1 := by
        unfold Machine.step at hs
        cases hδ : M.δ c.state x[c.inHead]? (c.work c.workHead) with
        | inl b'' => simp [hδ] at hs
        | inr qd =>
          rcases qd with ⟨s, bit, mi, mw⟩
          simp only [hδ, Sum.inr.injEq] at hs
          subst hs
          exact move_apply_le mw c.workHead
      omega

theorem OMA.solution : OMA.R_savitch_subquadratic_R1.H1 := by
  refine ⟨code_prefix_free, encode_inj, run_det, ?_, ?_⟩
  · intro q M x t b m h
    have h1 := run_space_aux M x t M.init b m h
    simpa [Machine.init] using h1
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k, ?_⟩
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have hlt : 1 / ε < (k : ℝ) + 1 := by linarith
    have h1 : 1 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hlt
    linarith
