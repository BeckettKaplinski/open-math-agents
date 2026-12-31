import OMAStatements.S_oeis_a047947_c2

namespace OMA.S_oeis_a047947_c2

/-- Verified sieve search: every admissible `S ⊆ cands` (w.r.t. the primes in `ps`) containing
`0` has at most `n` elements. -/
def srch (n : ℕ) : List ℕ → List ℕ → Bool
  | cands, [] => decide (cands.length ≤ n)
  | cands, p :: ps =>
      decide (cands.length ≤ n) ||
        (List.range p).all (fun r =>
          decide (r = 0) || srch n (cands.filter (fun x => decide (x % p ≠ r))) ps)

theorem srch_sound (n : ℕ) : ∀ (ps cands : List ℕ) (S : Finset ℕ),
    srch n cands ps = true → (∀ a ∈ S, a ∈ cands) → 0 ∈ S →
    (∀ p ∈ ps, ∃ r, r < p ∧ ∀ a ∈ S, a % p ≠ r) → S.card ≤ n := by
  intro ps
  induction ps with
  | nil =>
    intro cands S h hS _ _
    simp only [srch, decide_eq_true_eq] at h
    calc S.card ≤ cands.toFinset.card :=
          Finset.card_le_card (fun a ha => List.mem_toFinset.2 (hS a ha))
      _ ≤ cands.length := List.toFinset_card_le _
      _ ≤ n := h
  | cons p ps ih =>
    intro cands S h hS h0 hadm
    by_cases hc : cands.length ≤ n
    · calc S.card ≤ cands.toFinset.card :=
            Finset.card_le_card (fun a ha => List.mem_toFinset.2 (hS a ha))
        _ ≤ cands.length := List.toFinset_card_le _
        _ ≤ n := hc
    · simp only [srch, hc, decide_false, Bool.false_or, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨r, hr, hrS⟩ := hadm p (List.mem_cons_self ..)
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hrS 0 h0 (Nat.zero_mod p)
      have h1 := h r hr
      rcases h1 with h1 | h1
      · exact absurd h1 hr0
      · exact ih _ S h1
          (fun a ha => List.mem_filter.2 ⟨hS a ha, by simpa using hrS a ha⟩) h0
          (fun q hq => hadm q (List.mem_cons_of_mem _ hq))

open scoped Classical in
theorem rhobar_le (k n : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, Nat.Prime p)
    (h : srch n (List.range k) ps = true) : rhobar k ≤ n := by
  unfold rhobar
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hsub, h0, hadm⟩ := hS
  exact srch_sound n ps (List.range k) S h
    (fun a ha => List.mem_range.2 (Finset.mem_range.1 (hsub ha))) h0
    (fun p hp => hadm p (hps p hp))

open scoped Classical in
theorem rhobar_mono {a b : ℕ} (h : a ≤ b) : rhobar a ≤ rhobar b := by
  unfold rhobar
  apply Finset.sup_mono
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans (Finset.range_subset_range.2 h), hS.2⟩

/-- Witness predicate: `l` is a duplicate-free list of `n` numbers below `k`, containing `0`,
with a missed residue class modulo every `p` with `2 ≤ p ≤ n`. -/
def Wit (k n : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.length = n ∧ 0 ∈ l ∧ (∀ a ∈ l, a < k) ∧
    ∀ p ∈ List.range (n + 1), 2 ≤ p → ∃ r ∈ List.range p, ∀ a ∈ l, a % p ≠ r

instance (k n : ℕ) (l : List ℕ) : Decidable (Wit k n l) := by
  unfold Wit; infer_instance

open scoped Classical in
theorem rhobar_ge (k n : ℕ) (l : List ℕ) (h : Wit k n l) : n ≤ rhobar k := by
  obtain ⟨hnd, hlen, h0, hlt, hp⟩ := h
  have hcard : l.toFinset.card = n := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  unfold rhobar
  refine le_trans (le_of_eq hcard.symm) (Finset.le_sup (f := Finset.card) (b := l.toFinset) ?_)
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, List.mem_toFinset.2 h0, ?_⟩
  · intro a ha
    exact Finset.mem_range.2 (hlt a (List.mem_toFinset.1 ha))
  · intro p hpp
    by_cases hpn : p ≤ n
    · obtain ⟨r, hr, hra⟩ := hp p (List.mem_range.2 (by omega)) hpp.two_le
      exact ⟨r, List.mem_range.1 hr, fun a ha => hra a (List.mem_toFinset.1 ha)⟩
    · by_contra hcon
      push_neg at hcon
      have hsub : Finset.range p ⊆ l.toFinset.image (· % p) := by
        intro r hr
        obtain ⟨a, ha, har⟩ := hcon r (Finset.mem_range.1 hr)
        exact Finset.mem_image.2 ⟨a, ha, har⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (s := l.toFinset) (f := (· % p))
      rw [Finset.card_range] at h1
      omega

theorem fiber_card (n a c : ℕ) (ha : 0 < a) (hac : a ≤ c)
    (L : n ≤ rhobar a) (U : rhobar (c - 1) ≤ n) (L' : n + 1 ≤ rhobar c)
    (U' : ∀ k, 0 < k → k < a → rhobar k < n) :
    A047947 n = ((c - a : ℕ) : ℕ∞) := by
  have hset : {k : ℕ | 0 < k ∧ rhobar k = n} = ↑(Finset.Ico a c) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · rintro ⟨hk, hkn⟩
      constructor
      · by_contra hlt
        have := U' k hk (by omega)
        omega
      · by_contra hge
        have := rhobar_mono (show c ≤ k by omega)
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, le_antisymm ?_ ?_⟩
      · exact (rhobar_mono (show k ≤ c - 1 by omega)).trans U
      · exact L.trans (rhobar_mono h1)
  unfold A047947
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]

theorem U'_of (n a : ℕ) (hn : 1 ≤ n) (h : rhobar (a - 1) ≤ n - 1) :
    ∀ k, 0 < k → k < a → rhobar k < n := by
  intro k hk hka
  have := rhobar_mono (show k ≤ a - 1 by omega)
  omega


def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

theorem P_prime : ∀ p ∈ P, Nat.Prime p := by
  intro p hp
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem lo1 : 1 ≤ rhobar 1 :=
  rhobar_ge 1 1 [0] (by decide +kernel)

theorem lo2 : 2 ≤ rhobar 3 :=
  rhobar_ge 3 2 [0, 2] (by decide +kernel)

theorem lo3 : 3 ≤ rhobar 7 :=
  rhobar_ge 7 3 [0, 2, 6] (by decide +kernel)

theorem lo4 : 4 ≤ rhobar 9 :=
  rhobar_ge 9 4 [0, 2, 6, 8] (by decide +kernel)

theorem lo5 : 5 ≤ rhobar 13 :=
  rhobar_ge 13 5 [0, 2, 6, 8, 12] (by decide +kernel)

theorem lo6 : 6 ≤ rhobar 17 :=
  rhobar_ge 17 6 [0, 4, 6, 10, 12, 16] (by decide +kernel)

theorem lo7 : 7 ≤ rhobar 21 :=
  rhobar_ge 21 7 [0, 2, 8, 12, 14, 18, 20] (by decide +kernel)

theorem lo8 : 8 ≤ rhobar 27 :=
  rhobar_ge 27 8 [0, 6, 8, 14, 18, 20, 24, 26] (by decide +kernel)

theorem lo9 : 9 ≤ rhobar 31 :=
  rhobar_ge 31 9 [0, 2, 6, 12, 14, 20, 24, 26, 30] (by decide +kernel)

theorem lo10 : 10 ≤ rhobar 33 :=
  rhobar_ge 33 10 [0, 2, 6, 12, 14, 20, 24, 26, 30, 32] (by decide +kernel)

theorem lo11 : 11 ≤ rhobar 37 :=
  rhobar_ge 37 11 [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36] (by decide +kernel)

theorem lo12 : 12 ≤ rhobar 43 :=
  rhobar_ge 43 12 [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42] (by decide +kernel)

theorem lo13 : 13 ≤ rhobar 49 :=
  rhobar_ge 49 13 [0, 2, 12, 14, 18, 20, 24, 30, 32, 38, 42, 44, 48] (by decide +kernel)

theorem lo14 : 14 ≤ rhobar 51 :=
  rhobar_ge 51 14 [0, 2, 8, 14, 18, 20, 24, 30, 32, 38, 42, 44, 48, 50] (by decide +kernel)

theorem lo15 : 15 ≤ rhobar 57 :=
  rhobar_ge 57 15 [0, 6, 8, 14, 20, 24, 26, 30, 36, 38, 44, 48, 50, 54, 56] (by decide +kernel)

theorem lo16 : 16 ≤ rhobar 61 :=
  rhobar_ge 61 16 [0, 2, 6, 12, 14, 20, 26, 30, 32, 36, 42, 44, 50, 54, 56, 60] (by decide +kernel)

theorem lo17 : 17 ≤ rhobar 67 :=
  rhobar_ge 67 17 [0, 2, 6, 12, 14, 20, 24, 26, 30, 36, 42, 44, 50, 54, 56, 62, 66] (by decide +kernel)

theorem lo18 : 18 ≤ rhobar 71 :=
  rhobar_ge 71 18 [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 40, 46, 48, 54, 58, 60, 66, 70] (by decide +kernel)

theorem lo19 : 19 ≤ rhobar 77 :=
  rhobar_ge 77 19 [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 40, 46, 48, 54, 58, 60, 66, 70, 76] (by decide +kernel)

theorem lo20 : 20 ≤ rhobar 81 :=
  rhobar_ge 81 20 [0, 2, 8, 12, 14, 18, 24, 30, 32, 38, 42, 44, 50, 54, 60, 68, 72, 74, 78, 80] (by decide +kernel)

theorem lo21 : 21 ≤ rhobar 85 :=
  rhobar_ge 85 21 [0, 2, 8, 12, 14, 18, 24, 30, 32, 38, 42, 44, 50, 54, 60, 68, 72, 74, 78, 80, 84] (by decide +kernel)

theorem lo22 : 22 ≤ rhobar 91 :=
  rhobar_ge 91 22 [0, 6, 8, 14, 18, 20, 24, 30, 36, 38, 44, 48, 50, 56, 60, 66, 74, 78, 80, 84, 86, 90] (by decide +kernel)

theorem lo23 : 23 ≤ rhobar 95 :=
  rhobar_ge 95 23 [0, 4, 10, 12, 18, 22, 24, 28, 34, 40, 42, 48, 52, 54, 60, 64, 70, 78, 82, 84, 88, 90, 94] (by decide +kernel)

theorem lo24 : 24 ≤ rhobar 101 :=
  rhobar_ge 101 24 [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 40, 48, 54, 58, 60, 66, 70, 76, 84, 88, 90, 94, 96, 100] (by decide +kernel)

theorem lo25 : 25 ≤ rhobar 111 :=
  rhobar_ge 111 25 [0, 2, 14, 18, 20, 24, 30, 32, 38, 42, 44, 48, 54, 62, 68, 72, 74, 80, 84, 90, 98, 102, 104, 108, 110] (by decide +kernel)

theorem lo26 : 26 ≤ rhobar 115 :=
  rhobar_ge 115 26 [0, 2, 14, 18, 20, 24, 30, 32, 38, 42, 44, 48, 54, 62, 68, 72, 74, 80, 84, 90, 98, 102, 104, 108, 110, 114] (by decide +kernel)

theorem lo27 : 27 ≤ rhobar 121 :=
  rhobar_ge 121 27 [0, 2, 6, 14, 20, 26, 32, 36, 42, 44, 50, 54, 60, 62, 72, 74, 84, 86, 90, 92, 96, 102, 104, 110, 114, 116, 120] (by decide +kernel)

theorem lo28 : 28 ≤ rhobar 127 :=
  rhobar_ge 127 28 [0, 2, 6, 12, 14, 24, 26, 30, 32, 44, 54, 56, 60, 62, 66, 72, 74, 80, 84, 90, 96, 102, 104, 110, 114, 116, 122, 126] (by decide +kernel)

theorem lo29 : 29 ≤ rhobar 131 :=
  rhobar_ge 131 29 [0, 4, 6, 10, 16, 18, 28, 30, 34, 36, 48, 58, 60, 64, 66, 70, 76, 78, 84, 88, 94, 100, 106, 108, 114, 118, 120, 126, 130] (by decide +kernel)

theorem lo30 : 30 ≤ rhobar 137 :=
  rhobar_ge 137 30 [0, 4, 6, 10, 16, 18, 28, 30, 34, 36, 48, 58, 60, 64, 66, 70, 76, 78, 84, 88, 94, 100, 106, 108, 114, 118, 120, 126, 130, 136] (by decide +kernel)

theorem lo31 : 31 ≤ rhobar 141 :=
  rhobar_ge 141 31 [0, 2, 8, 12, 20, 24, 30, 38, 42, 44, 50, 54, 62, 68, 72, 78, 84, 90, 92, 98, 104, 108, 110, 114, 120, 122, 128, 132, 134, 138, 140] (by decide +kernel)

theorem lo32 : 32 ≤ rhobar 147 :=
  rhobar_ge 147 32 [0, 6, 8, 14, 18, 26, 30, 36, 44, 48, 50, 56, 60, 68, 74, 78, 84, 90, 96, 98, 104, 110, 114, 116, 120, 126, 128, 134, 138, 140, 144, 146] (by decide +kernel)

theorem lo33 : 33 ≤ rhobar 153 :=
  rhobar_ge 153 33 [0, 2, 8, 12, 14, 18, 24, 30, 32, 38, 42, 44, 50, 54, 60, 68, 72, 74, 78, 80, 84, 98, 102, 108, 110, 120, 122, 128, 134, 138, 144, 150, 152] (by decide +kernel)

theorem lo34 : 34 ≤ rhobar 157 :=
  rhobar_ge 157 34 [0, 2, 6, 12, 14, 20, 24, 30, 32, 42, 44, 54, 56, 62, 66, 72, 74, 80, 84, 90, 96, 102, 104, 110, 116, 122, 126, 132, 140, 144, 146, 150, 152, 156] (by decide +kernel)

theorem lo35 : 35 ≤ rhobar 159 :=
  rhobar_ge 159 35 [0, 2, 6, 12, 18, 20, 26, 30, 38, 42, 48, 56, 60, 62, 68, 72, 80, 86, 90, 96, 102, 108, 110, 116, 122, 126, 128, 132, 138, 140, 146, 150, 152, 156, 158] (by decide +kernel)

theorem lo36 : 36 ≤ rhobar 163 :=
  rhobar_ge 163 36 [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162] (by decide +kernel)

theorem lo37 : 37 ≤ rhobar 169 :=
  rhobar_ge 169 37 [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168] (by decide +kernel)

theorem lo38 : 38 ≤ rhobar 177 :=
  rhobar_ge 177 38 [0, 6, 8, 14, 18, 20, 24, 30, 36, 38, 44, 50, 56, 60, 66, 74, 78, 84, 86, 90, 98, 104, 108, 116, 120, 126, 128, 134, 140, 144, 146, 150, 156, 164, 168, 170, 174, 176] (by decide +kernel)

theorem lo39 : 39 ≤ rhobar 183 :=
  rhobar_ge 183 39 [0, 2, 6, 12, 14, 20, 26, 30, 32, 36, 42, 50, 54, 56, 60, 72, 74, 86, 90, 92, 102, 104, 110, 114, 116, 120, 126, 132, 134, 140, 144, 146, 152, 156, 162, 170, 176, 180, 182] (by decide +kernel)

theorem lo40 : 40 ≤ rhobar 187 :=
  rhobar_ge 187 40 [0, 2, 6, 12, 14, 20, 26, 30, 32, 36, 42, 50, 54, 56, 60, 72, 74, 86, 90, 92, 102, 104, 110, 114, 116, 120, 126, 132, 134, 140, 144, 146, 152, 156, 162, 170, 176, 180, 182, 186] (by decide +kernel)

theorem lo41 : 41 ≤ rhobar 189 :=
  rhobar_ge 189 41 [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168, 176, 180, 182, 186, 188] (by decide +kernel)

theorem hi1 : rhobar 2 ≤ 1 :=
  rhobar_le 2 1 P P_prime (by decide +kernel)

theorem hi2 : rhobar 6 ≤ 2 :=
  rhobar_le 6 2 P P_prime (by decide +kernel)

theorem hi3 : rhobar 8 ≤ 3 :=
  rhobar_le 8 3 P P_prime (by decide +kernel)

theorem hi4 : rhobar 12 ≤ 4 :=
  rhobar_le 12 4 P P_prime (by decide +kernel)

theorem hi5 : rhobar 16 ≤ 5 :=
  rhobar_le 16 5 P P_prime (by decide +kernel)

theorem hi6 : rhobar 20 ≤ 6 :=
  rhobar_le 20 6 P P_prime (by decide +kernel)

theorem hi7 : rhobar 26 ≤ 7 :=
  rhobar_le 26 7 P P_prime (by decide +kernel)

theorem hi8 : rhobar 30 ≤ 8 :=
  rhobar_le 30 8 P P_prime (by decide +kernel)

theorem hi9 : rhobar 32 ≤ 9 :=
  rhobar_le 32 9 P P_prime (by decide +kernel)

theorem hi10 : rhobar 36 ≤ 10 :=
  rhobar_le 36 10 P P_prime (by decide +kernel)

theorem hi11 : rhobar 42 ≤ 11 :=
  rhobar_le 42 11 P P_prime (by decide +kernel)

theorem hi12 : rhobar 48 ≤ 12 :=
  rhobar_le 48 12 P P_prime (by decide +kernel)

theorem hi13 : rhobar 50 ≤ 13 :=
  rhobar_le 50 13 P P_prime (by decide +kernel)

theorem hi14 : rhobar 56 ≤ 14 :=
  rhobar_le 56 14 P P_prime (by decide +kernel)

theorem hi15 : rhobar 60 ≤ 15 :=
  rhobar_le 60 15 P P_prime (by decide +kernel)

theorem hi16 : rhobar 66 ≤ 16 :=
  rhobar_le 66 16 P P_prime (by decide +kernel)

theorem hi17 : rhobar 70 ≤ 17 :=
  rhobar_le 70 17 P P_prime (by decide +kernel)

theorem hi18 : rhobar 76 ≤ 18 :=
  rhobar_le 76 18 P P_prime (by decide +kernel)

theorem hi19 : rhobar 80 ≤ 19 :=
  rhobar_le 80 19 P P_prime (by decide +kernel)

theorem hi20 : rhobar 84 ≤ 20 :=
  rhobar_le 84 20 P P_prime (by decide +kernel)

theorem hi21 : rhobar 90 ≤ 21 :=
  rhobar_le 90 21 P P_prime (by decide +kernel)

theorem hi22 : rhobar 94 ≤ 22 :=
  rhobar_le 94 22 P P_prime (by decide +kernel)

theorem hi23 : rhobar 100 ≤ 23 :=
  rhobar_le 100 23 P P_prime (by decide +kernel)

theorem hi24 : rhobar 110 ≤ 24 :=
  rhobar_le 110 24 P P_prime (by decide +kernel)

theorem hi25 : rhobar 114 ≤ 25 :=
  rhobar_le 114 25 P P_prime (by decide +kernel)

theorem hi26 : rhobar 120 ≤ 26 :=
  rhobar_le 120 26 P P_prime (by decide +kernel)

theorem hi27 : rhobar 126 ≤ 27 :=
  rhobar_le 126 27 P P_prime (by decide +kernel)

theorem hi28 : rhobar 130 ≤ 28 :=
  rhobar_le 130 28 P P_prime (by decide +kernel)

theorem hi29 : rhobar 136 ≤ 29 :=
  rhobar_le 136 29 P P_prime (by decide +kernel)

theorem hi30 : rhobar 140 ≤ 30 :=
  rhobar_le 140 30 P P_prime (by decide +kernel)

theorem hi31 : rhobar 146 ≤ 31 :=
  rhobar_le 146 31 P P_prime (by decide +kernel)

theorem hi32 : rhobar 152 ≤ 32 :=
  rhobar_le 152 32 P P_prime (by decide +kernel)

theorem hi33 : rhobar 156 ≤ 33 :=
  rhobar_le 156 33 P P_prime (by decide +kernel)

theorem hi34 : rhobar 158 ≤ 34 :=
  rhobar_le 158 34 P P_prime (by decide +kernel)

theorem hi35 : rhobar 162 ≤ 35 :=
  rhobar_le 162 35 P P_prime (by decide +kernel)

theorem hi36 : rhobar 168 ≤ 36 :=
  rhobar_le 168 36 P P_prime (by decide +kernel)

theorem hi37 : rhobar 176 ≤ 37 :=
  rhobar_le 176 37 P P_prime (by decide +kernel)

theorem hi38 : rhobar 182 ≤ 38 :=
  rhobar_le 182 38 P P_prime (by decide +kernel)

theorem hi39 : rhobar 186 ≤ 39 :=
  rhobar_le 186 39 P P_prime (by decide +kernel)

theorem hi40 : rhobar 188 ≤ 40 :=
  rhobar_le 188 40 P P_prime (by decide +kernel)

theorem A1 : A047947 1 = 2 := by
  have := fiber_card 1 1 3 (by norm_num) (by norm_num) lo1 hi1 lo2 (fun k hk hka => by omega)
  simpa using this

theorem A2 : A047947 2 = 4 := by
  have := fiber_card 2 3 7 (by norm_num) (by norm_num) lo2 hi2 lo3 (U'_of 2 3 (by omega) hi1)
  simpa using this

theorem A3 : A047947 3 = 2 := by
  have := fiber_card 3 7 9 (by norm_num) (by norm_num) lo3 hi3 lo4 (U'_of 3 7 (by omega) hi2)
  simpa using this

theorem A4 : A047947 4 = 4 := by
  have := fiber_card 4 9 13 (by norm_num) (by norm_num) lo4 hi4 lo5 (U'_of 4 9 (by omega) hi3)
  simpa using this

theorem A5 : A047947 5 = 4 := by
  have := fiber_card 5 13 17 (by norm_num) (by norm_num) lo5 hi5 lo6 (U'_of 5 13 (by omega) hi4)
  simpa using this

theorem A6 : A047947 6 = 4 := by
  have := fiber_card 6 17 21 (by norm_num) (by norm_num) lo6 hi6 lo7 (U'_of 6 17 (by omega) hi5)
  simpa using this

theorem A7 : A047947 7 = 6 := by
  have := fiber_card 7 21 27 (by norm_num) (by norm_num) lo7 hi7 lo8 (U'_of 7 21 (by omega) hi6)
  simpa using this

theorem A8 : A047947 8 = 4 := by
  have := fiber_card 8 27 31 (by norm_num) (by norm_num) lo8 hi8 lo9 (U'_of 8 27 (by omega) hi7)
  simpa using this

theorem A9 : A047947 9 = 2 := by
  have := fiber_card 9 31 33 (by norm_num) (by norm_num) lo9 hi9 lo10 (U'_of 9 31 (by omega) hi8)
  simpa using this

theorem A10 : A047947 10 = 4 := by
  have := fiber_card 10 33 37 (by norm_num) (by norm_num) lo10 hi10 lo11 (U'_of 10 33 (by omega) hi9)
  simpa using this

theorem A11 : A047947 11 = 6 := by
  have := fiber_card 11 37 43 (by norm_num) (by norm_num) lo11 hi11 lo12 (U'_of 11 37 (by omega) hi10)
  simpa using this

theorem A12 : A047947 12 = 6 := by
  have := fiber_card 12 43 49 (by norm_num) (by norm_num) lo12 hi12 lo13 (U'_of 12 43 (by omega) hi11)
  simpa using this

theorem A13 : A047947 13 = 2 := by
  have := fiber_card 13 49 51 (by norm_num) (by norm_num) lo13 hi13 lo14 (U'_of 13 49 (by omega) hi12)
  simpa using this

theorem A14 : A047947 14 = 6 := by
  have := fiber_card 14 51 57 (by norm_num) (by norm_num) lo14 hi14 lo15 (U'_of 14 51 (by omega) hi13)
  simpa using this

theorem A15 : A047947 15 = 4 := by
  have := fiber_card 15 57 61 (by norm_num) (by norm_num) lo15 hi15 lo16 (U'_of 15 57 (by omega) hi14)
  simpa using this

theorem A16 : A047947 16 = 6 := by
  have := fiber_card 16 61 67 (by norm_num) (by norm_num) lo16 hi16 lo17 (U'_of 16 61 (by omega) hi15)
  simpa using this

theorem A17 : A047947 17 = 4 := by
  have := fiber_card 17 67 71 (by norm_num) (by norm_num) lo17 hi17 lo18 (U'_of 17 67 (by omega) hi16)
  simpa using this

theorem A18 : A047947 18 = 6 := by
  have := fiber_card 18 71 77 (by norm_num) (by norm_num) lo18 hi18 lo19 (U'_of 18 71 (by omega) hi17)
  simpa using this

theorem A19 : A047947 19 = 4 := by
  have := fiber_card 19 77 81 (by norm_num) (by norm_num) lo19 hi19 lo20 (U'_of 19 77 (by omega) hi18)
  simpa using this

theorem A20 : A047947 20 = 4 := by
  have := fiber_card 20 81 85 (by norm_num) (by norm_num) lo20 hi20 lo21 (U'_of 20 81 (by omega) hi19)
  simpa using this

theorem A21 : A047947 21 = 6 := by
  have := fiber_card 21 85 91 (by norm_num) (by norm_num) lo21 hi21 lo22 (U'_of 21 85 (by omega) hi20)
  simpa using this

theorem A22 : A047947 22 = 4 := by
  have := fiber_card 22 91 95 (by norm_num) (by norm_num) lo22 hi22 lo23 (U'_of 22 91 (by omega) hi21)
  simpa using this

theorem A23 : A047947 23 = 6 := by
  have := fiber_card 23 95 101 (by norm_num) (by norm_num) lo23 hi23 lo24 (U'_of 23 95 (by omega) hi22)
  simpa using this

theorem A24 : A047947 24 = 10 := by
  have := fiber_card 24 101 111 (by norm_num) (by norm_num) lo24 hi24 lo25 (U'_of 24 101 (by omega) hi23)
  simpa using this

theorem A25 : A047947 25 = 4 := by
  have := fiber_card 25 111 115 (by norm_num) (by norm_num) lo25 hi25 lo26 (U'_of 25 111 (by omega) hi24)
  simpa using this

theorem A26 : A047947 26 = 6 := by
  have := fiber_card 26 115 121 (by norm_num) (by norm_num) lo26 hi26 lo27 (U'_of 26 115 (by omega) hi25)
  simpa using this

theorem A27 : A047947 27 = 6 := by
  have := fiber_card 27 121 127 (by norm_num) (by norm_num) lo27 hi27 lo28 (U'_of 27 121 (by omega) hi26)
  simpa using this

theorem A28 : A047947 28 = 4 := by
  have := fiber_card 28 127 131 (by norm_num) (by norm_num) lo28 hi28 lo29 (U'_of 28 127 (by omega) hi27)
  simpa using this

theorem A29 : A047947 29 = 6 := by
  have := fiber_card 29 131 137 (by norm_num) (by norm_num) lo29 hi29 lo30 (U'_of 29 131 (by omega) hi28)
  simpa using this

theorem A30 : A047947 30 = 4 := by
  have := fiber_card 30 137 141 (by norm_num) (by norm_num) lo30 hi30 lo31 (U'_of 30 137 (by omega) hi29)
  simpa using this

theorem A31 : A047947 31 = 6 := by
  have := fiber_card 31 141 147 (by norm_num) (by norm_num) lo31 hi31 lo32 (U'_of 31 141 (by omega) hi30)
  simpa using this

theorem A32 : A047947 32 = 6 := by
  have := fiber_card 32 147 153 (by norm_num) (by norm_num) lo32 hi32 lo33 (U'_of 32 147 (by omega) hi31)
  simpa using this

theorem A33 : A047947 33 = 4 := by
  have := fiber_card 33 153 157 (by norm_num) (by norm_num) lo33 hi33 lo34 (U'_of 33 153 (by omega) hi32)
  simpa using this

theorem A34 : A047947 34 = 2 := by
  have := fiber_card 34 157 159 (by norm_num) (by norm_num) lo34 hi34 lo35 (U'_of 34 157 (by omega) hi33)
  simpa using this

theorem A35 : A047947 35 = 4 := by
  have := fiber_card 35 159 163 (by norm_num) (by norm_num) lo35 hi35 lo36 (U'_of 35 159 (by omega) hi34)
  simpa using this

theorem A36 : A047947 36 = 6 := by
  have := fiber_card 36 163 169 (by norm_num) (by norm_num) lo36 hi36 lo37 (U'_of 36 163 (by omega) hi35)
  simpa using this

theorem A37 : A047947 37 = 8 := by
  have := fiber_card 37 169 177 (by norm_num) (by norm_num) lo37 hi37 lo38 (U'_of 37 169 (by omega) hi36)
  simpa using this

theorem A38 : A047947 38 = 6 := by
  have := fiber_card 38 177 183 (by norm_num) (by norm_num) lo38 hi38 lo39 (U'_of 38 177 (by omega) hi37)
  simpa using this

theorem A39 : A047947 39 = 4 := by
  have := fiber_card 39 183 187 (by norm_num) (by norm_num) lo39 hi39 lo40 (U'_of 39 183 (by omega) hi38)
  simpa using this

theorem A40 : A047947 40 = 2 := by
  have := fiber_card 40 187 189 (by norm_num) (by norm_num) lo40 hi40 lo41 (U'_of 40 187 (by omega) hi39)
  simpa using this

end OMA.S_oeis_a047947_c2

open OMA.S_oeis_a047947_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047947_c2.main := by
  rw [show List.range 40 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] from by decide]
  simp only [List.map_cons, List.map_nil, Nat.zero_add, Nat.reduceAdd]
  simp only [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40]
