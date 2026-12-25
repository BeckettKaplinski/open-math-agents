import OMAStatements.S_oeis_a372974
open OMA.S_oeis_a372974 ArithmeticFunction

-- adapted from `mem_prefix` in proofs/oeis-a382374.lean
-- adapted from `term_inj` in proofs/oeis-a382374.lean
-- adapted from `list_coherent` in proofs/oeis-a176610.lean
-- adapted from `finite_near_missing` in proofs/oeis-a382374.lean
abbrev w := cardDistinctFactors

noncomputable def t n := (terms n).getLastD 0

lemma e n : t (n + 1) = next (terms n) := by simp [t, terms]

lemma l n : terms n = 1 :: (List.range (n + 1)).map t := by
  induction n with
  | zero => simp [terms, t]
  | succ n h => rw [List.range_succ, List.map_append, ← List.cons_append, ← h]; simp [e, terms]

-- Beyond B and coprime to c there are a prime p and a product y of two primes.
lemma E B {c} (h : 0 < c) : ∃ p > B, ∃ y > B, p.Prime ∧ c.Coprime y ∧ c.Coprime p ∧ w p = 1 ∧ w y = 2 := by
  have ⟨p, a, P⟩ := Nat.exists_infinite_primes (B + c + 1)
  have ⟨r, b, R⟩ := Nat.exists_infinite_primes (p + 1)
  have i := Nat.coprime_of_lt_prime h.ne' (by omega) P
  have j := Nat.coprime_of_lt_prime h.ne' (by omega) R
  refine ⟨p, by omega, p * r, by nlinarith [R.pos], P, (i.mul_left j).symm, i.symm, cardDistinctFactors_apply_prime P, ?_⟩
  simp [w, cardDistinctFactors_mul ((Nat.coprime_primes P R).2 (by omega)), cardDistinctFactors_apply_prime, P, R]

lemma s n (h : 0 < t n) : IsLeast {k | 0 < k ∧ k ∉ terms n ∧ (t n).Coprime k ∧ w k ≠ w (t n)} (t (n + 1)) := by
  rw [e]
  refine ⟨Nat.sInf_mem ?_, fun _ ↦ Nat.sInf_le⟩
  have ⟨p, a, y, b, _, c, d, i, j⟩ := E (terms n).sum h
  have k x (h : (terms n).sum < x) : x ∉ terms n := fun g ↦ h.not_ge (List.le_sum_of_mem g)
  by_cases w (t n) = 1
  · exact ⟨y, by omega, k y b, c, by omega⟩
  · exact ⟨p, by omega, k p a, d, by omega⟩

lemma P n : 0 < t n := by
  induction n with
  | zero => simp [t, terms]
  | succ n h => exact (s n h).1.1

lemma N n : t n ≠ 1 := by
  cases n with
  | zero => simp [t, terms]
  | succ n => have := (s n (P n)).1.2.1; simp_all [l]

lemma I : t.Injective := by
  have i j k (h : j < k) : t j ≠ t k := by
    cases k with
    | zero => omega
    | succ n => have := (s n (P n)).1.2.1; simp_all [l]
  intro j k h
  grind

def O x := 1 < x ∧ ∀ n, t n ≠ x

lemma F {x} (h : O x) : ∃ B, ∀ n, (t n).Coprime x → w x ≠ w (t n) → n + t n ≤ B := by
  have ⟨B, b⟩ := (((Set.finite_Iic x).preimage (I.comp (add_left_injective 1)).injOn).image fun n ↦ n + t n).bddAbove
  refine ⟨B, fun n i j ↦ b ⟨n, (s n (P n)).2 ⟨h.1.pos, ?_, i, j⟩, rfl⟩⟩
  have := h.1
  have := h.2
  simp [l]
  grind

lemma G {x c} (h : O x) (k : 0 < c) : ∃ p y, p.Prime ∧ w p = 1 ∧ w y = 2 ∧ c.Coprime y ∧ (w x ≠ 1 → O p) ∧ (w x ≠ 2 → O y) := by
  have ⟨B, b⟩ := F h
  have ⟨p, a, y, d, q, f, g, i, j⟩ := E (B + 1) (mul_pos h.1.pos k)
  rw [Nat.coprime_mul_iff_left] at f g
  refine ⟨p, y, q, i, j, f.2, fun z ↦ ⟨by omega, ?_⟩, fun z ↦ ⟨by omega, ?_⟩⟩ <;> rintro n rfl
  · grind [b n g.1.symm]
  · grind [b n f.1.symm]

lemma S x (h : O x) : False := by
  have ⟨u, U, a⟩ : ∃ u, O u ∧ w u ≠ 1 := by
    have ⟨_, y, _, _, b, _, _, c⟩ := G h one_pos
    by_cases w x = 1
    · exact ⟨y, c (by omega), by omega⟩
    · exact ⟨x, h, by omega⟩
  have ⟨q, _, p, b, _, _, c, _⟩ := G U one_pos
  have ⟨_, v, _, _, d, f, _, g⟩ := G (c a) U.1.pos
  have ⟨A, i⟩ := F U
  have ⟨B, j⟩ := F (c a)
  have ⟨C, k⟩ := F (g (by omega))
  have m n (h : A + B + C < n) : q ∣ t n := by
    by_contra z
    have z := j n (p.coprime_iff_not_dvd.2 z).symm
    have o : w (t n) = 1 := by omega
    obtain ⟨r, e, R, -, y⟩ := (isPrimePow_nat_iff _).1 (cardDistinctFactors_eq_one_iff.1 o)
    have K x (h : ¬ r ∣ x) : (t n).Coprime x := y ▸ (R.coprime_iff_not_dvd.2 h).pow_left e
    by_cases y : r ∣ u
    · have := k n (K v fun h ↦ R.ne_one (Nat.eq_one_of_dvd_coprimes f y h))
      omega
    · have := i n (K u y)
      omega
  exact p.ne_one (Nat.eq_one_of_dvd_coprimes (s _ (P _)).1.2.2.1 (m (A + B + C + 1) (by omega)) (m _ (by omega)))

theorem OMA.solution : type_of% @OMA.S_oeis_a372974.main := by
  have i : a 1 = 1 := by simp [a, l]
  have j n : a (n + 2) = t n := by simp [a, l]
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _ | n) h <;> simp_all [Nat.one_le_iff_ne_zero, (P _).ne']
  · rintro (_ | _ | n) h (_ | _ | m) k <;> simp_all [N, (N _).symm, I.eq_iff]
  · intro x h
    by_cases g : x = 1
    · exact ⟨1, by simp, by rw [i, g]⟩
    · by_contra z
      exact S x ⟨by simp at h; omega, fun n k ↦ z ⟨n + 2, by simp, by rw [j, k]⟩⟩
