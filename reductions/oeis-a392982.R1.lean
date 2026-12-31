import OMAStatements.S_oeis_a392982

-- Reduction oeis-a392982.R1 of A392982: Run lengths of consecutive increases of prime(n)/n where prime(n) is the n-th prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a392982_R1

open OMA.S_oeis_a392982

-- T l n counts the first n possible starts at which l successive gaps
-- are large. We count overlapping chains and impose no boundary tests.
-- H1 bounds the number of one-step extensions at some late prefix.
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let T := fun l n => ((Finset.range n).filter (fun t =>
    ∀ j ∈ Finset.range l, p (t+j) < (t+j+1) * (p (t+j+1) - p (t+j)))).card
  ∀ k : ℕ, 15 ≤ k → ∃ n, 4 * k ≤ T k n ∧ 2*T k n < T (k-1) n + k / 2

-- H2 asks for an early prefix with enough one-step extensions of k-chains.
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let T := fun l n => ((Finset.range n).filter (fun t =>
    ∀ j ∈ Finset.range l, p (t+j) < (t+j+1) * (p (t+j+1) - p (t+j)))).card
  ∀ k : ℕ, 15 ≤ k → ∃ m, T k m ≤ 4 * k ∧ k / 2 ≤ T (k+1) m


-- The gap starting at prime number i+1 is large precisely when the ratio rises.
lemma gap_test (i : ℕ) :
    r (i+1) < r (i+2) ↔
      Nat.nth Nat.Prime i < (i+1) * (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i) := by
  unfold r
  rw [show i + 1 - 1 = i by omega, show i + 2 - 1 = i + 1 by omega,
      div_lt_div_iff₀ (by positivity) (by positivity)]
  have hcast : (Nat.nth Nat.Prime i : ℚ) * ↑(i+2) < ↑(Nat.nth Nat.Prime (i+1)) * ↑(i+1) ↔
      Nat.nth Nat.Prime i * (i+2) < Nat.nth Nat.Prime (i+1) * (i+1) := by norm_cast
  rw [hcast, Nat.mul_sub, Nat.lt_sub_iff_add_lt]
  constructor <;> intro hlt <;> nlinarith

-- Use zero-based starts. A start t for d successive true entries either
-- extends on the right or, if an isolated chain is impossible, comes
-- from a (d+1)-chain at t-1. This also handles t = 0.
lemma chain_cover {f : ℕ → Prop} [DecidablePred f] {d N : ℕ}
    (h : ¬ ∃ t : ℕ, t < N ∧ (t = 0 ∨ ¬ f (t-1)) ∧
      (∀ j ∈ Finset.range d, f (t+j)) ∧ ¬ f (t+d)) :
    (Finset.range N).filter (fun t => ∀ j ∈ Finset.range d, f (t+j)) ⊆
      (Finset.range N).filter (fun t => ∀ j ∈ Finset.range (d+1), f (t+j)) ∪
      ((Finset.range N).filter (fun t => ∀ j ∈ Finset.range (d+1), f (t+j))).image Nat.succ := by
  intro t ht
  obtain ⟨htN,hf⟩ := Finset.mem_filter.mp ht
  rw [Finset.mem_range] at htN
  by_cases hr : f (t+d)
  · refine Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htN, ?_⟩))
    intro j hj
    rw [Finset.mem_range] at hj
    rcases (show j < d ∨ j = d by omega) with hj'|rfl
    · exact hf j (Finset.mem_range.mpr hj')
    · exact hr
  · have ht0 : t ≠ 0 := fun he => h ⟨t,htN,.inl he,hf,hr⟩
    have hl : f (t-1) := by
      by_contra hneg
      exact h ⟨t,htN,.inr hneg,hf,hr⟩
    refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨t-1, ?_, by omega⟩))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    cases j with
    | zero => exact hl
    | succ j =>
      rw [show t - 1 + j.succ = t+j by omega]
      exact hf j (Finset.mem_range.mpr (by omega))

-- A left extension that is also a (d+2)-chain gives a right extension
-- at the original start. Removing this overlap gives the sharp count
-- even when the last start is at the boundary of the prefix.
lemma chain_bound {f : ℕ → Prop} [DecidablePred f] {d N : ℕ}
    (h : ¬ ∃ t : ℕ, t < N ∧ (t = 0 ∨ ¬ f (t-1)) ∧
      (∀ j ∈ Finset.range d, f (t+j)) ∧ ¬ f (t+d)) :
    ((Finset.range N).filter (fun t => ∀ j ∈ Finset.range d, f (t+j))).card +
      ((Finset.range N).filter (fun t => ∀ j ∈ Finset.range (d+2), f (t+j))).card ≤
      2 * ((Finset.range N).filter (fun t => ∀ j ∈ Finset.range (d+1), f (t+j))).card := by
  let A := fun l => (Finset.range N).filter (fun t => ∀ j ∈ Finset.range l, f (t+j))
  have hs : A (d+2) ⊆ A (d+1) := by
    intro t ht
    obtain ⟨htN,hf⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htN, fun j hj => hf j
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))⟩
  have cover : A d ⊆ A (d+1) ∪ (A (d+1) \ A (d+2)).image Nat.succ := by
    intro t ht
    rcases Finset.mem_union.mp (chain_cover h ht) with hr|hl
    · exact Finset.mem_union.mpr (.inl hr)
    obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp hl
    by_cases hc : s ∈ A (d+2)
    · refine Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ?_⟩))
      intro j hj
      rw [show s.succ + j = s + (j+1) by omega]
      exact (Finset.mem_filter.mp hc).2 (j+1)
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨s, Finset.mem_sdiff.mpr ⟨hs',hc⟩, rfl⟩))
  change (A d).card + (A (d+2)).card ≤ 2 * (A (d+1)).card
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hu := hc.trans (Nat.add_le_add_left Finset.card_image_le _)
  rw [Finset.card_sdiff_of_subset hs] at hu
  have := Finset.card_le_card hs
  omega

lemma make_run {t d : ℕ}
    (hl : t = 0 ∨ ¬ r ((t-1)+1) < r ((t-1)+2))
    (hc : ∀ j ∈ Finset.range d, r ((t+j)+1) < r ((t+j)+2))
    (hr : ¬ r ((t+d)+1) < r ((t+d)+2)) : IsMaximalRun (t+1) (d+1) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · by_cases ht : t = 0
    · exact .inl (by omega)
    · have h := le_of_not_gt (hl.resolve_left ht)
      rw [show t - 1 + 2 = t+1 by omega, show t - 1 + 1 = t+1-1 by omega] at h
      exact .inr h
  · intro i hi hj
    have h := hc (i-(t+1)) (Finset.mem_range.mpr (by omega))
    rwa [show t + (i-(t+1)) + 1 = i by omega,
      show t + (i-(t+1)) + 2 = i+1 by omega] at h
  · rw [show t + 1 + (d+1) - 1 = t+d+1 by omega,
      show t + 1 + (d+1) = t+d+2 by omega]
    exact le_of_not_gt hr

-- The prefixes may be different. If the second is longer, the middle
-- count can only have stayed constant, and the first count has grown
-- or stayed the same. In either order the longer prefix suffices.
lemma merge_counts (k v w : ℕ) (T : ℕ → ℕ → ℕ) (mono : ∀ l, Monotone (T l))
    (ha : ∃ n, v ≤ T k n ∧ 2*T k n < T (k-1) n + w)
    (hb : ∃ m, T k m ≤ v ∧ w ≤ T (k+1) m) :
    ∃ n, 2*T k n < T (k-1) n + T (k+1) n := by
  obtain ⟨n,hn,hn'⟩ := ha
  obtain ⟨m,hm,hm'⟩ := hb
  rcases le_total m n with h|h
  · exact ⟨n,hn'.trans_le (Nat.add_le_add_left (hm'.trans (mono _ h)) _)⟩
  · have ht := mono (k-1) h
    exact ⟨m, by omega⟩

-- The two bounds give strict second difference and hence an isolated chain.
lemma apply_counts {f : ℕ → Prop} [DecidablePred f] {k : ℕ} (v w : ℕ) (hk : 0 < k)
    (hf : ∀ i, f i ↔ Nat.nth Nat.Prime i < (i+1) *
             (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i))
    (ha : let T := fun l n => ((Finset.range n).filter
            (fun t => ∀ j ∈ Finset.range l, f (t+j))).card
          ∃ n, v ≤ T k n ∧ 2*T k n < T (k-1) n + w)
    (hb : let T := fun l n => ((Finset.range n).filter
            (fun t => ∀ j ∈ Finset.range l, f (t+j))).card
          ∃ m, T k m ≤ v ∧ w ≤ T (k+1) m) :
    ∃ m, IsMaximalRun m k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let T := fun l n => ((Finset.range n).filter
    (fun t => ∀ j ∈ Finset.range l, f (t+j))).card
  have mono (l : ℕ) : Monotone (T l) := fun _ _ h =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
  obtain ⟨N,hN⟩ := merge_counts (d+1) v w T mono ha hb
  have ex : ∃ t : ℕ, t < N ∧ (t = 0 ∨ ¬ f (t-1)) ∧
      (∀ j ∈ Finset.range d, f (t+j)) ∧ ¬ f (t+d) := by
    by_contra hn
    exact (not_lt_of_ge (chain_bound hn)) hN
  have g (i : ℕ) : r (i+1) < r (i+2) ↔ f i := (gap_test i).trans (hf i).symm
  obtain ⟨t,_,hl,hc,hr⟩ := ex
  refine ⟨t+1,make_run ?_ ?_ ?_⟩
  · rwa [g]
  · intro j hj
    exact (g _).mpr (hc j hj)
  · rwa [g]

-- Check the small cases with short tables of consecutive primes.
-- Above z and below (z+1)^2, trial division reduces to one gcd with z!.
lemma sieve_test {i z : ℕ} (hz : 0 < z) (hi : z < i) (hs : i < (z+1)^2) :
    Nat.Prime i ↔ Nat.gcd i z.factorial = 1 := by
  constructor
  · intro h
    rw [← Nat.coprime_iff_gcd_eq_one, h.coprime_iff_not_dvd, h.dvd_factorial]
    omega
  · intro hg
    by_contra hn
    have ha := Nat.minFac_sq_le_self (by omega : 0 < i) hn
    have hb := Nat.minFac_prime (by omega : i ≠ 1)
    have hc : i.minFac ≤ z := by
      by_contra! hgt
      have hle : (z+1)^2 ≤ i.minFac^2 := Nat.pow_le_pow_left hgt 2
      omega
    have hh := Nat.dvd_gcd (Nat.minFac_dvd i) (Nat.dvd_factorial hb.pos hc)
    rw [hg, Nat.dvd_one] at hh
    exact hb.ne_one hh

lemma sieve_sum {z b d : ℕ} (hz : 0 < z) (hb : z < b) (hd : b+d ≤ (z+1)^2) :
    Nat.count Nat.Prime (b+d) =
    Nat.count Nat.Prime b + Nat.rec (motive := fun _ => ℕ) 0
      (fun j c => c + if Nat.gcd (b+j) z.factorial = 1 then 1 else 0) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), Nat.add_assoc]
    simp only [sieve_test hz (by omega : z < b+d) (by omega : b+d < (z+1)^2)]

-- Sum rectangles of l entries per row, keeping the recursion shallow.
lemma sieve_grid {z b l n : ℕ} (hz : 0 < z) (hb : z < b) (hd : b+n*l ≤ (z+1)^2) :
    Nat.count Nat.Prime (b+n*l) =
    Nat.rec (motive := fun _ => ℕ) (Nat.count Nat.Prime b)
      (fun i v => v + Nat.rec (motive := fun _ => ℕ) 0
        (fun j c => c + if Nat.gcd (b+i*l+j) z.factorial = 1 then 1 else 0) l) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hd ⊢
    rw [sieve_sum hz (by omega : z < b+n*l) hd, ih (by omega)]

lemma check_grid {b d q v : ℕ} (z n l : ℕ) (he : n*l = d)
    (hz : 0 < z) (hb : z < b) (hd : b+d ≤ (z+1)^2)
    (h : Nat.count Nat.Prime b = q)
    (ht : Nat.rec (motive := fun _ => ℕ) q
      (fun i u => u + Nat.rec (motive := fun _ => ℕ) 0
        (fun j c => c + if Nat.gcd (b+i*l+j) z.factorial = 1 then 1 else 0) l) n = v) :
    Nat.count Nat.Prime (b+d) = v := by
  subst d
  rw [sieve_grid hz hb hd, h]
  exact ht

-- Read a table beginning one prime before the run and ending one prime
-- after it. The only large gaps must occur at offsets 1 through d.
lemma certify_run (t d : ℕ) (P : ℕ → ℕ)
    (hp : ∀ j ∈ Finset.range (d+3), Nat.nth Nat.Prime (t+j) = P j)
    (hg : ∀ j ∈ Finset.range (d+2),
      (P j < (t+j+1) * (P (j+1) - P j)) ↔ (0 < j ∧ j ≤ d)) :
    ∃ m, IsMaximalRun m (d+1) := by
  have g (j : ℕ) (hj : j < d+2) :
      r ((t+j)+1) < r ((t+j)+2) ↔ 0 < j ∧ j ≤ d := by
    rw [gap_test, hp j (Finset.mem_range.mpr (by omega)),
      show t+j+1 = t+(j+1) by omega, hp (j+1) (Finset.mem_range.mpr (by omega))]
    exact hg j (Finset.mem_range.mpr hj)
  refine ⟨t+1+1, make_run ?_ ?_ ?_⟩
  · right
    rw [show t + 1 - 1 = t+0 by omega, g 0 (by omega)]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [show t+1+j = t+(j+1) by omega, g (j+1) (by omega)]
    omega
  · rw [show t+1+d = t+(d+1) by omega, g (d+1) (by omega)]
    omega

lemma direct_table {t d : ℕ} {P : ℕ → ℕ}
    (h : ∀ j ∈ Finset.range d, Nat.Prime (P j) ∧ Nat.count Nat.Prime (P j) = t+j) :
    ∀ j ∈ Finset.range d, Nat.nth Nat.Prime (t+j) = P j := by
  intro j hj
  obtain ⟨hp,hc⟩ := h j hj
  rw [← hc]
  exact Nat.nth_count hp

lemma sieved_table {t d b q : ℕ} {P : ℕ → ℕ} (z : ℕ)
    (hz : 0 < z) (hb : z < b) (h : Nat.count Nat.Prime b = q)
    (ht : ∀ j ∈ Finset.range d, b ≤ P j ∧ P j < (z+1)^2 ∧ Nat.gcd (P j) z.factorial = 1 ∧
      q + Nat.rec (motive := fun _ => ℕ) 0
        (fun i c => c + if Nat.gcd (b+i) z.factorial = 1 then 1 else 0) (P j - b) = t+j) :
    ∀ j ∈ Finset.range d, Nat.nth Nat.Prime (t+j) = P j := by
  apply direct_table
  intro j hj
  obtain ⟨hlo,hhi,hg,he⟩ := ht j hj
  refine ⟨(sieve_test hz (by omega) hhi).mpr hg, ?_⟩
  have hh := sieve_sum (d := P j-b) hz hb (by omega)
  rw [Nat.add_sub_of_le hlo, h] at hh
  exact hh.trans he

-- Each count is the number of primes strictly below its endpoint.
lemma before36 : Nat.count Nat.Prime 36 = 11 := by decide +kernel

lemma before149 : Nat.count Nat.Prime 149 = 34 :=
  check_grid (d := 113) 35 1 113 rfl (by decide) (by decide) (by decide) before36
    (by decide +kernel)

lemma before673 : Nat.count Nat.Prime 673 = 121 :=
  check_grid (d := 524) 148 4 131 rfl (by decide) (by decide) (by decide) before149
    (by decide +kernel)

lemma before1093 : Nat.count Nat.Prime 1093 = 182 :=
  check_grid (d := 420) 148 20 21 rfl (by decide) (by decide) (by decide) before673
    (by decide +kernel)

lemma before13469 : Nat.count Nat.Prime 13469 = 1596 :=
  check_grid (d := 12376) 148 56 221 rfl (by decide) (by decide) (by decide) before1093
    (by decide +kernel)

lemma before21647 : Nat.count Nat.Prime 21647 = 2429 :=
  check_grid (d := 8178) 148 58 141 rfl (by decide) (by decide) (by decide) before13469
    (by decide +kernel)

lemma before54415 : Nat.count Nat.Prime 54415 = 5536 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before21647
    (by decide +kernel)

lemma before87183 : Nat.count Nat.Prime 87183 = 8466 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before54415
    (by decide +kernel)

lemma before119951 : Nat.count Nat.Prime 119951 = 11295 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before87183
    (by decide +kernel)

lemma before152719 : Nat.count Nat.Prime 152719 = 14083 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before119951
    (by decide +kernel)

lemma before185487 : Nat.count Nat.Prime 185487 = 16785 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before152719
    (by decide +kernel)

lemma before218255 : Nat.count Nat.Prime 218255 = 19464 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before185487
    (by decide +kernel)

lemma before251023 : Nat.count Nat.Prime 251023 = 22116 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before218255
    (by decide +kernel)

lemma before257501 : Nat.count Nat.Prime 257501 = 22638 :=
  check_grid (d := 6478) 940 41 158 rfl (by decide) (by decide) (by decide) before251023
    (by decide +kernel)

lemma before290269 : Nat.count Nat.Prime 290269 = 25248 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before257501
    (by decide +kernel)

lemma before323037 : Nat.count Nat.Prime 323037 = 27851 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before290269
    (by decide +kernel)

lemma before355805 : Nat.count Nat.Prime 355805 = 30441 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before323037
    (by decide +kernel)

lemma before388573 : Nat.count Nat.Prime 388573 = 32952 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before355805
    (by decide +kernel)

lemma before406873 : Nat.count Nat.Prime 406873 = 34365 :=
  check_grid (d := 18300) 940 61 300 rfl (by decide) (by decide) (by decide) before388573
    (by decide +kernel)

lemma before439641 : Nat.count Nat.Prime 439641 = 36910 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before406873
    (by decide +kernel)

lemma before472409 : Nat.count Nat.Prime 472409 = 39421 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before439641
    (by decide +kernel)

lemma before505177 : Nat.count Nat.Prime 505177 = 41927 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before472409
    (by decide +kernel)

lemma before537945 : Nat.count Nat.Prime 537945 = 44422 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before505177
    (by decide +kernel)

lemma before570713 : Nat.count Nat.Prime 570713 = 46882 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before537945
    (by decide +kernel)

lemma before603481 : Nat.count Nat.Prime 603481 = 49359 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before570713
    (by decide +kernel)

lemma before611557 : Nat.count Nat.Prime 611557 = 49972 :=
  check_grid (d := 8076) 940 12 673 rfl (by decide) (by decide) (by decide) before603481
    (by decide +kernel)

lemma before644325 : Nat.count Nat.Prime 644325 = 52387 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before611557
    (by decide +kernel)

lemma before677093 : Nat.count Nat.Prime 677093 = 54842 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before644325
    (by decide +kernel)

lemma before709861 : Nat.count Nat.Prime 709861 = 57293 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before677093
    (by decide +kernel)

lemma before742629 : Nat.count Nat.Prime 742629 = 59719 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before709861
    (by decide +kernel)

lemma before775397 : Nat.count Nat.Prime 775397 = 62131 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before742629
    (by decide +kernel)

lemma before808165 : Nat.count Nat.Prime 808165 = 64544 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before775397
    (by decide +kernel)

lemma before840933 : Nat.count Nat.Prime 840933 = 66954 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before808165
    (by decide +kernel)

lemma before873701 : Nat.count Nat.Prime 873701 = 69357 :=
  check_grid (d := 32768) 940 64 512 rfl (by decide) (by decide) (by decide) before840933
    (by decide +kernel)

lemma before876851 : Nat.count Nat.Prime 876851 = 69595 :=
  check_grid (d := 3150) 940 50 63 rfl (by decide) (by decide) (by decide) before873701
    (by decide +kernel)

lemma single_run : ∃ m, IsMaximalRun m 1 := by
  refine ⟨1, le_rfl, .inl rfl, ?_, ?_⟩
  · intro i hi hi'
    omega
  · norm_num [r, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

lemma run_2 : ∃ m, IsMaximalRun m 2 := by
  apply certify_run 4 1 (fun j => ([11, 13, 17, 19] : List ℕ)[j]!)
  · exact direct_table (by decide +kernel)
  · decide +kernel

lemma run_3 : ∃ m, IsMaximalRun m 3 := by
  apply certify_run 6 2 (fun j => ([17, 19, 23, 29, 31] : List ℕ)[j]!)
  · exact direct_table (by decide +kernel)
  · decide +kernel

lemma run_4 : ∃ m, IsMaximalRun m 4 := by
  apply certify_run 0 3 (fun j => ([2, 3, 5, 7, 11, 13] : List ℕ)[j]!)
  · exact direct_table (by decide +kernel)
  · decide +kernel

lemma run_5 : ∃ m, IsMaximalRun m 5 := by
  apply certify_run 51 4 (fun j => ([239, 241, 251, 257, 263, 269, 271] : List ℕ)[j]!)
  · exact sieved_table 148 (by decide) (by decide) before149 (by decide +kernel)
  · decide +kernel

lemma run_6 : ∃ m, IsMaximalRun m 6 := by
  apply certify_run 19 5 (fun j => ([71, 73, 79, 83, 89, 97, 101,
    103] : List ℕ)[j]!)
  · exact sieved_table 35 (by decide) (by decide) before36 (by decide +kernel)
  · decide +kernel

lemma run_7 : ∃ m, IsMaximalRun m 7 := by
  apply certify_run 182 6 (fun j => ([1093, 1097, 1103, 1109, 1117, 1123, 1129,
    1151, 1153] : List ℕ)[j]!)
  · exact sieved_table 148 (by decide) (by decide) before1093 (by decide +kernel)
  · decide +kernel

lemma run_8 : ∃ m, IsMaximalRun m 8 := by
  apply certify_run 2429 7 (fun j => ([21647, 21649, 21661, 21673, 21683, 21701, 21713,
    21727, 21737, 21739] : List ℕ)[j]!)
  · exact sieved_table 940 (by decide) (by decide) before21647 (by decide +kernel)
  · decide +kernel

lemma run_9 : ∃ m, IsMaximalRun m 9 := by
  apply certify_run 121 8 (fun j => ([673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743] : List ℕ)[j]!)
  · exact sieved_table 148 (by decide) (by decide) before673 (by decide +kernel)
  · decide +kernel

lemma run_10 : ∃ m, IsMaximalRun m 10 := by
  apply certify_run 1596 9 (fun j => ([13469, 13477, 13487, 13499, 13513, 13523, 13537,
    13553, 13567, 13577, 13591, 13597] : List ℕ)[j]!)
  · exact sieved_table 148 (by decide) (by decide) before13469 (by decide +kernel)
  · decide +kernel

lemma run_11 : ∃ m, IsMaximalRun m 11 := by
  apply certify_run 22638 10 (fun j => ([257501, 257503, 257519, 257539, 257561, 257591, 257611,
    257627, 257639, 257657, 257671, 257687, 257689] : List ℕ)[j]!)
  · exact sieved_table 940 (by decide) (by decide) before257501 (by decide +kernel)
  · decide +kernel

lemma run_12 : ∃ m, IsMaximalRun m 12 := by
  apply certify_run 49972 11 (fun j => ([611557, 611561, 611587, 611603, 611621, 611641, 611657,
    611671, 611693, 611707, 611729, 611753, 611791, 611801] : List ℕ)[j]!)
  · exact sieved_table 940 (by decide) (by decide) before611557 (by decide +kernel)
  · decide +kernel

lemma run_13 : ∃ m, IsMaximalRun m 13 := by
  apply certify_run 34365 12 (fun j => ([406873, 406883, 406907, 406951, 406969, 406981, 406993,
    407023, 407047, 407059, 407083, 407119, 407137, 407149,
    407153] : List ℕ)[j]!)
  · exact sieved_table 940 (by decide) (by decide) before406873 (by decide +kernel)
  · decide +kernel

lemma run_14 : ∃ m, IsMaximalRun m 14 := by
  apply certify_run 69595 13 (fun j => ([876851, 876853, 876871, 876893, 876913, 876929, 876947,
    876971, 877003, 877027, 877043, 877057, 877073, 877091,
    877109, 877111] : List ℕ)[j]!)
  · exact sieved_table 940 (by decide) (by decide) before876851 (by decide +kernel)
  · decide +kernel

lemma large_case (k : ℕ) (hk : 15 ≤ k) (h1 : H1) (h2 : H2) :
    ∃ m, IsMaximalRun m k := by
  let f := fun i => Nat.nth Nat.Prime i < (i+1) *
           (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i)
  exact apply_counts (f := f) (4 * k) (k / 2) (show 0 < k by omega) (fun _ => Iff.rfl) (h1 k hk) (h2 k hk)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392982.main := by
  intro h1 h2
  intro k hk
  by_cases h : 15 ≤ k
  · exact large_case k h h1 h2
  have le : k ≤ 14 := by omega
  interval_cases k
  · exact single_run
  · exact run_2
  · exact run_3
  · exact run_4
  · exact run_5
  · exact run_6
  · exact run_7
  · exact run_8
  · exact run_9
  · exact run_10
  · exact run_11
  · exact run_12
  · exact run_13
  · exact run_14

end OMA.R_oeis_a392982_R1
