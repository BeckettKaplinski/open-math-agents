import OMAReductions.R_oeis_a253609_R1
import Mathlib

/- The argument uses the prime-divisor method in Theorem 1 of
Applegate et al., The Yellowstone Permutation, arXiv:1501.01669. -/

namespace Yellow253609

open OMA.S_oeis_a253609

noncomputable def b (n : ℕ) := nextY (yl n)

theorem step (n : ℕ) : yl (n + 1) = yl n ++ [b n] := by rw [yl, b]

theorem len (n : ℕ) : (yl n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [step, ih]

theorem mem {m n : ℕ} : m ∈ yl n ↔ ∃ i < n, b i = m := by
  induction n with
  | zero => simp [yl]
  | succ n ih =>
    rw [step, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, h⟩ | rfl)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = n
      · right
        subst i
        exact h.symm
      · exact .inl ⟨i, by omega, h⟩

theorem at_idx (i n : ℕ) (hi : i < n) : (yl n).getD i 0 = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases he : i = n
    · subst i
      simp [List.getD, len]
    · have hh := ih (by omega)
      simpa [List.getD, List.getElem?_append, len, show i < n by omega] using hh

def ok (n m : ℕ) : Prop :=
  m ∉ yl (n+3) ∧ 1 < Nat.gcd m (b (n+1)) ∧ Nat.Coprime m (b (n+2))

theorem rule (n : ℕ) : b (n+3) = sInf {m | ok n m} := by
  unfold b nextY
  rw [len, if_neg (by omega)]
  change sInf {m : ℕ | m ∉ yl (n+3) ∧ 1 < Nat.gcd m ((yl (n+3)).getD (n+1) 0) ∧
    Nat.gcd m ((yl (n+3)).getD (n+2) 0) = 1} = _
  rw [at_idx _ _ (by omega), at_idx _ _ (by omega)]
  rfl

theorem init (i : ℕ) (hi : i < 3) : b i = i + 1 := by
  unfold b nextY
  rw [len, if_pos hi]

theorem upper (n : ℕ) : ∃ B : ℕ, ∀ i < n, b i ≤ B := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨B, hb⟩ := ih
    refine ⟨B + b n, fun i hi => ?_⟩
    by_cases h : i = n
    · subst i
      omega
    · have := hb i (by omega)
      omega

theorem shared {d m x : ℕ} (hd : 1 < d) (hm : d ∣ m) (hx : d ∣ x)
    (h : 0 < x) : 1 < Nat.gcd m x :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m h) (Nat.dvd_gcd hm hx))

theorem valid (n : ℕ) : 1 < b (n+1) ∧ 1 < b (n+2) ∧
    Nat.Coprime (b (n+1)) (b (n+2)) ∧ ok n (b (n+3)) := by
  induction n with
  | zero =>
    have h : ok 0 4 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mem]
        rintro ⟨i, hi, he⟩
        rw [init i hi] at he
        omega
      · rw [init 1 (by decide)]
        decide
      · rw [init 2 (by decide)]
        decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [init _ (by decide)]
      decide
    · rw [init _ (by decide)]
      decide
    · rw [init _ (by decide), init _ (by decide)]
      decide
    · rw [rule]
      exact Nat.sInf_mem (s := {m | ok 0 m}) ⟨4,h⟩
  | succ n ih =>
    obtain ⟨_, h2, _, _, hg, hc⟩ := ih
    have h3 : 1 < b (n+3) := by
      by_contra! h
      rcases show b (n+3) = 0 ∨ b (n+3) = 1 by omega with he | he
      · rw [he] at hc
        simp [Nat.Coprime] at hc
        omega
      · simp [he] at hg
    refine ⟨h2, h3, hc.symm, ?_⟩
    obtain ⟨B,hB⟩ := upper (n+4)
    have hpow : B < b (n+2) ^ (B+1) :=
      lt_trans (Nat.lt_succ_self B) (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left h2 (B+1)))
    rw [rule]
    refine Nat.sInf_mem (s := {m | ok (n+1) m}) ?_
    refine ⟨b (n+2) ^ (B+1), ?_, ?_, hc.symm.pow_left _⟩
    · rw [mem]
      rintro ⟨i, hi, he⟩
      exact hpow.not_ge (he ▸ hB i hi : b (n+2) ^ (B+1) ≤ B)
    · exact shared h2 (dvd_pow_self _ (Nat.succ_ne_zero B)) (dvd_refl _) (lt_trans (by decide) h2)

theorem large (B : ℕ) : ∃ N : ℕ, ∀ i ≥ N, B < b i := by
  suffices ∀ k : ℕ, ∃ N : ℕ, ∀ i ≥ N, k ≤ b i from this (B+1)
  intro k
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ t, b t = k
    · obtain ⟨t,ht⟩ := h
      refine ⟨N+t+3, fun i hi => ?_⟩
      have hh := hN i (by omega)
      obtain ⟨n, rfl⟩ : ∃ n, i = n+3 := ⟨i-3, by omega⟩
      by_contra! hk
      exact (valid n).2.2.2.1 (mem.mpr ⟨t, by omega, by omega⟩)
    · push Not at h
      exact ⟨N, fun i hi => by have := h i; have := hN i hi; omega⟩

theorem greedy (n m : ℕ) (hm : m ∉ yl (n+3)) (hg : 1 < Nat.gcd m (b (n+1)))
    (hc : Nat.Coprime m (b (n+2))) : b (n+3) ≤ m := by
  rw [rule]
  exact Nat.sInf_le (s := {x | ok n x}) (m := m) ⟨hm,hg,hc⟩

theorem pos (n : ℕ) : 0 < b n := by
  cases n with
  | zero => rw [init 0 (by decide)]; decide
  | succ n => exact lt_trans (by decide) (valid n).1

theorem recurrent {p : ℕ} (hp : p.Prime) (N : ℕ) : ∃ i ≥ N, p ∣ b i := by
  by_contra! hlate
  obtain ⟨B,hB⟩ := upper (N+3)
  let d := p ^ (B+1)
  have pd : p ∣ d := dvd_pow_self p (by omega)
  have hd : B < d :=
    lt_trans (Nat.lt_succ_self B) (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left hp.two_le (B+1)))
  have fresh : ∀ i, ¬ d ∣ b i := by
    intro i hi
    by_cases h : N ≤ i
    · exact hlate i h (pd.trans hi)
    · exact hd.not_ge ((Nat.le_of_dvd (pos i) hi).trans (hB i (by omega)))
  have available (n t : ℕ) (hn : N ≤ n+2) (ht : t ∣ b (n+1))
      (ht1 : 1 < t) : b (n+3) ≤ d*t := by
    apply greedy
    · rw [mem]
      rintro ⟨i, _, he⟩
      apply fresh i
      rw [he]
      exact Nat.dvd_mul_right _ _
    · exact shared ht1 (Nat.dvd_mul_left _ _) ht (pos _)
    · exact Nat.Coprime.mul_left ((hp.coprime_iff_not_dvd.mpr (hlate _ hn)).pow_left _)
        (Nat.Coprime.of_dvd_left ht (valid n).2.2.1)
  have small (q : ℕ) (hq : q.Prime) (hex : ∃ i, q ∣ b i) : q ≤ d := by
    by_contra! hbig
    have hh := Nat.find_spec hex
    have hh' : ∀ j < Nat.find hex, ¬ q ∣ b j := fun j hj => Nat.find_min hex hj
    have hs : N+3 ≤ Nat.find hex := by
      by_contra! he
      have := (Nat.le_of_dvd (pos _) hh).trans (hB _ he)
      omega
    obtain ⟨n, he⟩ : ∃ n, Nat.find hex = n+3 := ⟨Nat.find hex - 3, by omega⟩
    rw [he] at hh hh' hs
    obtain ⟨k,hk⟩ := hh
    let g := Nat.gcd (b (n+3)) (b (n+1))
    have hg : 1 < g := (valid n).2.2.2.2.1
    have hg1 : g ∣ b (n+1) := Nat.gcd_dvd_right _ _
    have hg3 : g ∣ b (n+3) := Nat.gcd_dvd_left _ _
    have hcop : Nat.Coprime g q :=
      (hq.coprime_iff_not_dvd.mpr (fun h => hh' _ (by omega) (h.trans hg1))).symm
    rw [hk] at hg3
    have hk0 : 0 < k := by
      by_contra! h
      have hh0 := pos (n+3)
      rw [hk, show k = 0 by omega, mul_zero] at hh0
      omega
    have hgk := Nat.le_of_dvd hk0 (hcop.dvd_of_dvd_mul_left hg3)
    have hm := available n g (by omega) hg1 hg
    rw [hk] at hm
    exact (Nat.mul_lt_mul_of_pos_right hbig hk0).not_ge
      (hm.trans (Nat.mul_le_mul_left d hgk))
  obtain ⟨M,hM⟩ := large (d*d)
  let n := M + N
  have hg := (valid n).2.2.2.2.1
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hg.ne'
  have ht := hdiv.trans (Nat.gcd_dvd_right _ _)
  have hsmall := small q hq ⟨n+1,ht⟩
  have hm := available n q (by unfold n; omega) ht hq.one_lt
  exact (hM (n+3) (by unfold n; omega)).not_ge (hm.trans (Nat.mul_le_mul_left d hsmall))

theorem occurs {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : 1 ≤ i) : ∃ t, b t = p^i := by
  by_contra! h
  obtain ⟨M,hM⟩ := large (p^i)
  obtain ⟨j, hj, hd⟩ := recurrent hp (M+1)
  obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1,by omega⟩
  apply (hM (n+3) (by omega)).not_ge
  apply greedy
  · rw [mem]
    rintro ⟨t, _, ht⟩
    exact h t ht
  · exact shared hp.one_lt (dvd_pow_self _ (by omega)) hd (pos _)
  · exact (Nat.Coprime.of_dvd_left hd (valid n).2.2.1).pow_left _

end Yellow253609

open OMA.S_oeis_a253609

theorem OMA.solution : OMA.R_oeis_a253609_R1.H1 := by
  intro i k hi _
  obtain ⟨t,ht⟩ := Yellow253609.occurs (p := pr k) (Nat.prime_nth_prime _) i hi
  exact ⟨t+1, by omega, ht⟩
