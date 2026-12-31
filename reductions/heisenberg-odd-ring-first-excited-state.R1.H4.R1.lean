import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_heisenberg_odd_ring_first_excited_state_R1_H4_R1
open OMA.S_heisenberg_odd_ring_first_excited_state Matrix Finset
open scoped Classical

/-- Nonnegative power sums with the leading ground quartet removed from P
and one leading quartet removed from Q. Ties at either edge are allowed.
No order is assumed between the residual atoms in S and the edge b of Q. -/
def H1 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let C : ℝ := (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2
  let A := (C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d
  let W := fun k r : ℕ =>
    ((∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) *
      ∑ σ : Fin N → Fin d, if (∑ i : Fin N, (σ i).val) = N * (d - 1) / 2 - r
        then ((shift N d ^ j.val) * (A ^ k)) σ σ else 0) / (N : ℂ)).re
  let Q := fun k : ℕ => 4 * (W k 1 - W k 2)
  let P := fun k : ℕ => (A ^ k).trace.re - 2 * Q k
  (∃ k, 0 < Q k) → ∃ (a b : ℝ) (S T : Finset ℝ) (u v : ℝ → ℕ), 0 ≤ b ∧ b ≤ a ∧
    (∀ x ∈ S, 0 ≤ x ∧ x ≤ a) ∧ (∀ x ∈ T, 0 ≤ x ∧ x ≤ b) ∧
    (∀ k, P k = 4 * a ^ k + ∑ x ∈ S, (u x : ℝ) * x ^ k) ∧
    (∀ k, Q k = 4 * (b ^ k + ∑ x ∈ T, (v x : ℝ) * x ^ k))

/-- A shifted test within the selected sector alone. -/
def H2 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let C : ℝ := (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2
  let A := (C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d
  let W := fun k r : ℕ =>
    ((∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) *
      ∑ σ : Fin N → Fin d, if (∑ i : Fin N, (σ i).val) = N * (d - 1) / 2 - r
        then ((shift N d ^ j.val) * (A ^ k)) σ σ else 0) / (N : ℂ)).re
  let Q := fun k : ℕ => 4 * (W k 1 - W k 2)
  ∃ i r : ℕ, 0 < Q i ∧ 0 < Q r ∧ Q i * Q r < 8 * Q (i+r)

/-- Independent degree and independent shifts for the two sectors. -/
def H3 : Prop :=
  ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
  let q : ℤ := 3 * ((N + 1) / 4 : ℕ)
  let C : ℝ := (N : ℝ) * ((d : ℝ) - 1) ^ 2 / 2
  let A := (C : ℂ) • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) - hamiltonian N d
  let W := fun k r : ℕ =>
    ((∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * j.val / (N : ℂ)) *
      ∑ σ : Fin N → Fin d, if (∑ i : Fin N, (σ i).val) = N * (d - 1) / 2 - r
        then ((shift N d ^ j.val) * (A ^ k)) σ σ else 0) / (N : ℂ)).re
  let Q := fun k : ℕ => 4 * (W k 1 - W k 2)
  let P := fun k : ℕ => (A ^ k).trace.re - 2 * Q k
  ∃ j s t : ℕ, 0 < P s ∧ 0 < Q t ∧
    P j < 4 * (P (j+s) / P s) + Q (j+t) / Q t

lemma cap {a : ℝ} {S : Finset ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ a)
    (u : ℝ → ℕ) (i r : ℕ) :
    (∑ x ∈ S, (u x : ℝ) * x ^ (i+r)) ≤ a ^ i * ∑ x ∈ S, (u x : ℝ) * x ^ r := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨h0, ha⟩ := hS x hx
  rw [pow_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 ha i) (by positivity)

lemma nonneg {a : ℝ} {S : Finset ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ a)
    (u : ℝ → ℕ) (i : ℕ) : 0 ≤ ∑ x ∈ S, (u x : ℝ) * x ^ i :=
  sum_nonneg fun x hx => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hS x hx).1 i)

/-- Dimension-free bound. If the normalized tail at degree i equals δ < 1,
then it is at most δ^(m+1) at every degree k ≥ i(m+1). -/
lemma contraction {S : Finset ℝ} {a b : ℝ} (hb : 0 < b)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ a) (u : ℝ → ℕ) (i : ℕ)
    (h : (∑ x ∈ S, (u x : ℝ) * x ^ i) < b ^ i)
    (k m : ℕ) (hk : i * (m+1) ≤ k) :
    (∑ x ∈ S, (u x : ℝ) * x ^ k) / b ^ k ≤
      ((∑ x ∈ S, (u x : ℝ) * x ^ i) / b ^ i) ^ (m+1) := by
  let δ := (∑ x ∈ S, (u x : ℝ) * x ^ i) / b ^ i
  have hd : δ < 1 := (div_lt_one (by positivity)).mpr h
  have hd0 : 0 ≤ δ := div_nonneg (nonneg hS u i) (by positivity)
  change _ ≤ δ ^ (m+1)
  rw [pow_succ, show δ ^ m * δ = δ ^ m * ((∑ x ∈ S, (u x : ℝ) * x ^ i) / b ^ i) from rfl,
    Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  by_cases hu : u x = 0
  · simp [hu]
  have h0 := (hS x hx).1
  have hxb : 0 ≤ x / b := by positivity
  have hpow : (x / b) ^ i ≤ δ := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (1 : ℝ) ≤ u x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
    exact (le_mul_of_one_le_left (pow_nonneg h0 i) h1).trans
      (single_le_sum (f := fun y => (u y : ℝ) * y ^ i)
        (fun y hy => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hS y hy).1 i)) hx)
  have hxb1 : x / b ≤ 1 := by
    by_contra! hn
    exact hd.not_ge ((one_le_pow₀ hn.le).trans hpow)
  rw [mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow, mul_left_comm (δ ^ m)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (pow_le_pow_of_le_one hxb hxb1 hk).trans
  rw [pow_mul, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow m) (by positivity)

lemma small_tail {S : Finset ℝ} {a b : ℝ} (hb : 0 < b)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ a) (u : ℝ → ℕ) (i : ℕ)
    (h : (∑ x ∈ S, (u x : ℝ) * x ^ i) < b ^ i) :
    ∃ n : ℕ, ∀ k ≥ n, (∑ x ∈ S, (u x : ℝ) * x ^ k) < b ^ k / 4 := by
  let δ := (∑ x ∈ S, (u x : ℝ) * x ^ i) / b ^ i
  have hd : δ < 1 := (div_lt_one (by positivity)).mpr h
  have hd0 : 0 ≤ δ := div_nonneg (nonneg hS u i) (by positivity)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1/4) hd
  refine ⟨i*(m+1), fun k hk => ?_⟩
  have hl := (contraction hb hS u i h k m hk).trans_lt
    ((pow_le_pow_of_le_one hd0 hd.le (Nat.le_succ m)).trans_lt hm)
  linarith only [(div_lt_iff₀ (by positivity : 0 < b ^ k)).mp hl]

lemma zero_tail {S : Finset ℝ} {a : ℝ} (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ a)
    (u : ℝ → ℕ) (i : ℕ) (h : (∑ x ∈ S, (u x : ℝ) * x ^ i) < (0 : ℝ) ^ i) :
    (∑ x ∈ S, (u x : ℝ) * x ^ (0 : ℕ)) < (0 : ℝ) ^ (0 : ℕ) / 4 := by
  have hi : i = 0 := by
    by_contra hn
    rw [zero_pow hn] at h
    exact h.not_ge (nonneg hS u i)
  subst i
  simp only [pow_zero, mul_one] at h ⊢
  have hu : ∑ x ∈ S, u x < 1 := by exact_mod_cast h
  have he : (∑ x ∈ S, (u x : ℝ)) = 0 := by exact_mod_cast (show ∑ x ∈ S, u x = 0 by omega)
  linarith

lemma sufficient (P Q P' Q' A B : ℝ) (hb : 0 < B) (ha : B ≤ A)
    (hp : 4*A ≤ P) (hq : 4*B ≤ Q) (hp' : 4*A^2 ≤ P') (hq' : 4*B^2 ≤ Q')
    (hu : P < 4*A + B/4) (hv : Q < 5*B) :
    0 < Q ∧ Q^2 < 8*Q' ∧ Q*(P^2 - 4*P') < P*Q' := by
  have hq0 : 0 < Q := by linarith
  have hp0 : 0 < P := by linarith
  refine ⟨hq0, ?_, ?_⟩
  · nlinarith [sq_lt_sq' (show -(5*B) < Q by linarith) hv]
  have hd : P^2 - 4*P' < P * (B/2) := by
    nlinarith [sq_nonneg (P-4*A), mul_lt_mul_of_pos_left hu hp0]
  calc
    Q*(P^2 - 4*P') < Q*(P*(B/2)) := mul_lt_mul_of_pos_left hd hq0
    _ = P*(Q*(B/2)) := by ring
    _ ≤ P*Q' := mul_le_mul_of_nonneg_left (by nlinarith) hp0.le

/-- Apart from the degenerate zero edge, every sufficiently large power
works. Neither the two probe degrees nor their shifts have to agree. -/
theorem synchronize (P Q : ℕ → ℝ) (model : ∃ (a b : ℝ) (S T : Finset ℝ) (u v : ℝ → ℕ), 0 ≤ b ∧ b ≤ a ∧
    (∀ x ∈ S, 0 ≤ x ∧ x ≤ a) ∧ (∀ x ∈ T, 0 ≤ x ∧ x ≤ b) ∧
    (∀ k, P k = 4 * a ^ k + ∑ x ∈ S, (u x : ℝ) * x ^ k) ∧
    (∀ k, Q k = 4 * (b ^ k + ∑ x ∈ T, (v x : ℝ) * x ^ k)))
    (quartet : ∃ i r : ℕ, 0 < Q i ∧ 0 < Q r ∧ Q i * Q r < 8 * Q (i+r))
    (gap : ∃ j s t : ℕ, 0 < P s ∧ 0 < Q t ∧
    P j < 4 * (P (j+s) / P s) + Q (j+t) / Q t) :
    ∃ n : ℕ, (n = 0 ∨ 0 < Q 1) ∧ ∀ k ≥ n, (k = n ∨ 0 < Q 1) → (0 < Q k ∧ Q k ^ 2 < 8 * Q (2*k) ∧
    Q k * (P k ^ 2 - 4 * P (2*k)) < P k * Q (2*k)) := by
  obtain ⟨a,b,S,T,u,v,hb,ha,hS,hT,hp,hq⟩ := model
  obtain ⟨i,r,_,hr,hqr⟩ := quartet
  obtain ⟨j,s,t,hs,ht,hst⟩ := gap
  have qc (l m : ℕ) : Q (l+m) ≤ b^l * Q m := by
    rw [hq, hq, pow_add]
    linarith only [cap hT v l m]
  have pc (l m : ℕ) : P (l+m) ≤ a^l * P m := by
    rw [hp, hp, pow_add]
    linarith only [cap hS u l m]
  have hv : (∑ x ∈ T, (v x : ℝ) * x ^ i) < b^i := by
    have hh : Q i < 8 * b^i := by
      apply lt_of_mul_lt_mul_right _ hr.le
      linarith only [qc i r, hqr]
    rw [hq] at hh
    linarith
  have hu : (∑ x ∈ S, (u x : ℝ) * x ^ j) < b^j := by
    rw [hp j] at hst
    linarith only [hst, (div_le_iff₀ hs).mpr (pc j s), (div_le_iff₀ ht).mpr (qc j t)]
  have good (k : ℕ) (hbk : 0 < b^k)
      (hu' : (∑ x ∈ S, (u x : ℝ) * x ^ k) < b^k/4)
      (hv' : (∑ x ∈ T, (v x : ℝ) * x ^ k) < b^k/4) :
      0 < Q k ∧ Q k ^ 2 < 8 * Q (2*k) ∧
    Q k * (P k ^ 2 - 4 * P (2*k)) < P k * Q (2*k) := by
    apply sufficient _ _ _ _ (a^k) (b^k) hbk (pow_le_pow_left₀ hb ha k)
    · rw [hp]; exact le_add_of_nonneg_right (nonneg hS u k)
    · rw [hq]; linarith only [nonneg hT v k]
    · rw [hp, pow_mul' a 2 k]; exact le_add_of_nonneg_right (nonneg hS u (2*k))
    · rw [hq, pow_mul' b 2 k]; linarith only [nonneg hT v (2*k)]
    · rw [hp]; linarith only [hu']
    · rw [hq]; linarith only [hv']
  rcases hb.eq_or_lt with h|h
  · subst b
    have hq1 : Q 1 ≤ 0 := by simpa using qc 1 0
    refine ⟨0, Or.inl rfl, fun k _ hk => ?_⟩
    rw [hk.resolve_right hq1.not_gt]
    exact good 0 (by norm_num) (zero_tail hS u j hu) (zero_tail hT v i hv)
  · obtain ⟨m, hm⟩ := small_tail h hS u j hu
    obtain ⟨n, hn⟩ := small_tail h hT v i hv
    exact ⟨max m n, Or.inr (by rw [hq]; linarith only [nonneg hT v 1, h]), fun k hk _ => good k (pow_pos h k) (hm k (by omega)) (hn k (by omega))⟩

theorem main : H1 → H2 → H3 → OMA.R_heisenberg_odd_ring_first_excited_state_R1.H4 := by
  intro h1 h2 h3 N d hN ho hd he q C A W Q P
  have hq : ∃ i r : ℕ, 0 < Q i ∧ 0 < Q r ∧ Q i * Q r < 8 * Q (i+r) := h2 N d hN ho hd he
  have hg : ∃ j s t : ℕ, 0 < P s ∧ 0 < Q t ∧
    P j < 4 * (P (j+s) / P s) + Q (j+t) / Q t := h3 N d hN ho hd he
  have hpos : ∃ k, 0 < Q k := by
    obtain ⟨i, r, hi, _⟩ := hq
    exact ⟨i, hi⟩
  obtain ⟨n, _, hn⟩ := synchronize P Q (h1 N d hN ho hd he hpos) hq hg
  exact ⟨n, hn n le_rfl (Or.inl rfl)⟩

lemma unshift {P Q P' Q' : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (h : Q * (P^2 - 4*P') < P * Q') :
    P < 4*(P'/P) + Q'/Q := by
  apply lt_of_mul_lt_mul_right _ (mul_pos hp hq).le
  field_simp
  linarith only [h]

/-- Under the power sum model, allowing separate degrees and shifts
introduces no extra condition. The reverse direction takes every probe
parameter equal to the original k, including k = 0. -/
theorem exact_split (h1 : H1) : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H4 ↔ H2 ∧ H3 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => main h1 h.1 h.2⟩
  · intro N d hN ho hd he q C A W Q
    obtain ⟨k, hk, hq, _⟩ := h N d hN ho hd he
    refine ⟨k,k,hk,hk,?_⟩
    rw [← two_mul, ← sq]
    exact hq
  · intro N d hN ho hd he q C A W Q P
    obtain ⟨k, hk, _, hgap⟩ := h N d hN ho hd he
    obtain ⟨a,b,S,T,u,v,hb,ha,hS,hT,hp,hq⟩ := h1 N d hN ho hd he ⟨k, hk⟩
    change 0 < Q k at hk
    change ∀ l, P l = 4*a^l + ∑ x ∈ S, (u x : ℝ)*x^l at hp
    change ∀ l, Q l = 4*(b^l + ∑ x ∈ T, (v x : ℝ)*x^l) at hq
    have hbk : 0 < b^k := by
      by_contra! hz
      have ht := cap hT v k 0
      rw [add_zero] at ht
      rw [hq] at hk
      linarith only [hk, hz, ht, mul_nonpos_of_nonpos_of_nonneg hz (nonneg hT v 0)]
    have hpk : 0 < P k := by
      rw [hp]
      linarith only [nonneg hS u k, hbk, pow_le_pow_left₀ hb ha k]
    refine ⟨k,k,k,hpk,hk,?_⟩
    rw [← two_mul]
    exact unshift hpk hk hgap

lemma peel (L : Finset ℝ) (D : ℝ → ℕ) (C e : ℝ) (c : ℕ)
    (he : e ∈ L) (hc : c ≤ D e) :
    ∃ u : ℝ → ℕ, ∀ k : ℕ,
      (∑ y ∈ L, (D y : ℝ) * (C-y)^k) =
      (c : ℝ) * (C-e)^k + ∑ x ∈ L.image (C - ·), (u x : ℝ) * x^k := by
  refine ⟨fun x => D (C-x) - if C-x = e then c else 0, fun k => ?_⟩
  rw [sum_image (by intro y _ z _ h; dsimp at h; linarith)]
  have h0 : (c : ℝ) * (C-e)^k = ∑ y ∈ L, if y = e then (c : ℝ) * (C-y)^k else 0 := by
    simp [he]
  rw [h0, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [sub_sub_cancel]
  by_cases h : y = e
  · subst y
    rw [if_pos rfl, if_pos rfl, Nat.cast_sub hc]
    ring
  · simp [h]

lemma model_from_multiplicities (L : Set ℝ) (C : ℝ) (F Q : ℕ → ℝ) (D B : ℝ → ℕ)
    (hr : ∀ e ∈ L, 4 ∣ B e ∧ 2 * B e ≤ D e)
    (hs : ∃ S : Finset ℝ, (∀ e, e ∈ S ↔ e ∈ L) ∧ (∀ e ∈ S, e ≤ C) ∧
      ∀ k : ℕ, Q k = ∑ e ∈ S, (B e : ℝ) * (C - e) ^ k ∧
        F k = ∑ e ∈ S, (D e : ℝ) * (C - e) ^ k)
    (hg : ∃ g : ℝ, IsLeast L g ∧ D g = 4) (hn : ∃ k, 0 < Q k) :
    let P := fun k : ℕ => F k - 2 * Q k
    ∃ (a b : ℝ) (S T : Finset ℝ) (u v : ℝ → ℕ), 0 ≤ b ∧ b ≤ a ∧
    (∀ x ∈ S, 0 ≤ x ∧ x ≤ a) ∧ (∀ x ∈ T, 0 ≤ x ∧ x ≤ b) ∧
    (∀ k, P k = 4 * a ^ k + ∑ x ∈ S, (u x : ℝ) * x ^ k) ∧
    (∀ k, Q k = 4 * (b ^ k + ∑ x ∈ T, (v x : ℝ) * x ^ k)) := by
  obtain ⟨S, hS, hC, hm⟩ := hs
  obtain ⟨g, hg, hd⟩ := hg
  obtain ⟨l, hl⟩ := hn
  have hgS := (hS g).mpr hg.1
  let T := S.filter (fun e => 0 < B e)
  have hT : T.Nonempty := by
    by_contra hn
    rw [(hm l).1] at hl
    apply hl.ne'
    apply sum_eq_zero
    intro e he
    have hz : B e = 0 := Nat.eq_zero_of_not_pos fun h => hn ⟨e, mem_filter.mpr ⟨he,h⟩⟩
    simp [hz]
  let t := T.min' hT
  have ht : t ∈ T := min'_mem T hT
  obtain ⟨htS, hbt⟩ := mem_filter.mp ht
  have hg' := hr g hg.1
  have ht' := hr t ((hS t).mp htS)
  obtain ⟨u, hu⟩ := peel S (fun e => D e - 2 * B e) C g 4 hgS (by omega)
  obtain ⟨v, hv⟩ := peel T (fun e => B e / 4) C t 1 ht (by omega)
  refine ⟨C-g, C-t, S.image (C - ·), T.image (C - ·), u, v, sub_nonneg.mpr (hC _ htS),
    sub_le_sub_left (hg.2 ((hS t).mp htS)) C, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact ⟨sub_nonneg.mpr (hC _ he), sub_le_sub_left (hg.2 ((hS e).mp he)) C⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact ⟨sub_nonneg.mpr (hC _ (mem_filter.mp he).1), sub_le_sub_left (min'_le T e he) C⟩
  · intro k
    change F k - 2 * Q k = _
    have hu' := hu k
    rw [Nat.cast_ofNat] at hu'
    rw [(hm k).2, (hm k).1, mul_sum, ← sum_sub_distrib, ← hu']
    refine sum_congr rfl fun e he => ?_
    rw [Nat.cast_sub (hr e ((hS e).mp he)).2, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · intro k
    have hv' := hv k
    rw [Nat.cast_one, one_mul] at hv'
    rw [(hm k).1, ← hv', mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    split_ifs with h
    · have heq : 4 * (B e / 4) = B e := Nat.mul_div_cancel' (hr e ((hS e).mp he)).1
      have hr' : (4 : ℝ) * ((B e / 4 : ℕ) : ℝ) = (B e : ℝ) := by exact_mod_cast heq
      rw [← mul_assoc, hr']
    · simp [Nat.eq_zero_of_not_pos h]

/-- The structural premise is supplied by the three other parent steps.
They are hypotheses here, not results used unconditionally. -/
theorem model_of_siblings (h1 : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H1)
    (h2 : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H2)
    (h3 : OMA.R_heisenberg_odd_ring_first_excited_state_R1.H3) : H1 := by
  intro N d hN ho hd he q C A W Q P hn
  let G (e : ℝ) := Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (e : ℂ)
  let J := Module.End.eigenspace (Matrix.toLin' (totalSpinSq N d)) ((15/4 : ℝ) : ℂ)
  let B (e : ℝ) := Module.finrank ℂ (↥((G e ⊓ J) ⊓ momentumSpace N d q))
  let D (e : ℝ) := Module.finrank ℂ (G e)
  refine model_from_multiplicities (levels N d) C (fun k => (A^k).trace.re) Q D B ?_
    (h2 N d hN ho hd he) (h3 N d hN ho hd he) hn
  intro e hel
  refine ⟨h1 N d hN ho hd he e hel, ?_⟩
  have hpair := OMA.R_heisenberg_odd_ring_first_excited_state_R1.paired_rank (G e ⊓ J) _ _
    (OMA.R_heisenberg_odd_ring_first_excited_state_R1.opposite_momenta N d hN ho)
    (OMA.R_heisenberg_odd_ring_first_excited_state_R1.momentum_pair N d e q)
  exact hpair.trans (Submodule.finrank_mono inf_le_left)

end OMA.R_heisenberg_odd_ring_first_excited_state_R1_H4_R1
