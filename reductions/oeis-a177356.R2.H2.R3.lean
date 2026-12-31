import OMAReductions.R_oeis_a177356_R2

-- Reduction oeis-a177356.R2.H2.R3 of step oeis-a177356.R2.H2
-- Credit: @JB-EE

namespace OMA.R_oeis_a177356_R2_H2_R3

/-!
Carry complexity and empirical block entropy for running modulus recursions.
Based on the recurrence of B. Dearden and J. Metzger, Running Modulus
Recursions, J. Integer Sequences 13 (2010), 10.1.6. H. He already stated
both binary bounds in Strict half-entropy and sparse reachability for
the binary rumor sequence (OEIS A177356), Hexagon 2612.02935v1 (2026).
Here the integer orbit proof works for every base b >= 2.

Theorem survivor_bounds uses natural logarithms. The finite counting
estimate groups repeated blocks by the least slope denominator and an
endpoint bit. A low-entropy sample would have too many inexpensive
prefixes to fit this estimate. No asymptotic counting hypothesis is
needed for either survivor theorem. The reduction applies the two
estimates to the open higher-base step. The two sufficient low-complexity
or low-entropy conditions below remain hypotheses.
-/

open Finset

private lemma orbit_step_real :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    ∀ {b n : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (i t : ℕ), (b:ℝ) * z (i+t) = z (i+(t+1)) + ((n:ℝ)+i+t+1)*(c (i+t)).val := by
  intro Orbit b n z c o i t
  have h : (b:ℝ) * z (i+t) = z (i+t+1) + ((n:ℝ)+(i+t)+1)*(c (i+t)).val := by
    exact_mod_cast o.2.2 (i+t)
  rw [h, Nat.add_assoc i t 1, add_assoc (n:ℝ) i t]

theorem slope_step :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    ∀ {b n i j k t : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (_ : i < j) (_ : word c k i = word c k j) (_ : t < k), lineSlope z i j (t+1) = b * lineSlope z i j t - (c (i+t)).val := by
  intro Orbit word lineSlope b n i j k t z c o hij w ht
  have hc : c (i+t) = c (j+t) := congrFun w ⟨t,ht⟩
  have hi := orbit_step_real o i t
  have hj := orbit_step_real o j t
  rw [← hc] at hj
  have hpos : 0 < (j:ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
  unfold lineSlope
  field_simp
  linear_combination hi - hj

theorem intercept_step :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    let intercept (n : ℕ) (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      (z (i+t) : ℝ) - ((n:ℝ)+i+t)*lineSlope z i j t
    ∀ {b n i j k t : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (_ : i < j) (_ : word c k i = word c k j) (_ : t < k), intercept n z i j (t+1) = b * (intercept n z i j t - lineSlope z i j t) := by
  intro Orbit word lineSlope intercept b n i j k t z c o hij w ht
  unfold intercept
  have ss : lineSlope z i j (t+1) = b * lineSlope z i j t - (c (i+t)).val :=
    slope_step o hij w ht
  rw [ss, Nat.cast_add, Nat.cast_one]
  linear_combination -orbit_step_real o i t

/-- A one-sided expansion iterated over a finite interval. -/
private lemma expand_interval (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) {t u : ℕ}
    (h : t ≤ u) (hstep : ∀ j, t ≤ j → j < u → B * v j ≤ v (j+1)) :
    B ^ (u-t) * v t ≤ v u := by
  induction u, h using Nat.le_induction with
  | base => simp
  | succ u h ih =>
    rw [Nat.succ_sub h, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun j hj hju => hstep j hj (by omega)) hB).trans
      (hstep u h (by omega))

private lemma expand_fail {B : ℝ} {v : ℕ → ℝ} {t u : ℕ} {M : ℝ}
    (hB : 0 ≤ B) (h : t ≤ u) (hstep : ∀ j, t ≤ j → j < u → B * v j ≤ v (j+1))
    (ht : 1 ≤ v t) (hu : v u < M) (hM : M ≤ B ^ (u-t)) : False := by
  have h1 := expand_interval v hB h hstep
  have h2 := mul_le_mul_of_nonneg_left ht (pow_nonneg hB (u-t))
  linarith only [h1,h2,hu,hM]


/-- Scaled slopes are integral. Either escape direction would exceed the box
    containing both states before the common block ends. -/
private lemma scaled_unit {R : ℕ} {B Q M : ℝ} {a : ℕ → ℝ}
    (hB : 2 ≤ B) (hQ : 0 < Q) (hM : 2*M < B ^ R)
    (hbox : ∀ t ≤ 2*R, |a t| ≤ 2*M)
    (hgrid : ∀ t ≤ 2*R, ∃ z : ℤ, a t = z)
    (hQgrid : ∃ q : ℤ, Q = q)
    (hstep : ∀ t < 2*R, B * a t - (B-1)*Q ≤ a (t+1) ∧ a (t+1) ≤ B * a t) :
    ∀ t ≤ R, 0 ≤ a t ∧ a t ≤ Q := by
  intro t ht
  obtain ⟨z,hz⟩ := hgrid t (by omega)
  obtain ⟨q,hq⟩ := hQgrid
  have h0 : 0 ≤ B := by linarith
  have hp : B^R ≤ B^(t+R-t) := by simp
  obtain ⟨hl,hu⟩ := abs_le.mp (hbox (t+R) (by omega))
  constructor
  · by_contra! neg
    have zn : z < 0 := by exact_mod_cast (show (z:ℝ) < 0 by linarith)
    refine expand_fail (v := fun j => -a j) (M := B^R) (t := t) (u := t+R)
      h0 (by omega) ?_ ?_ ?_ hp
    · intro j _ hj
      linarith only [(hstep j (by omega)).2]
    · rw [hz]
      exact_mod_cast (show (1:ℤ) ≤ -z by omega)
    · linarith only [hl,hM]
  · by_contra! pos
    have zn : q < z := by exact_mod_cast (show (q:ℝ) < z by linarith)
    refine expand_fail (v := fun j => a j - Q) (M := B^R) (t := t) (u := t+R)
      h0 (by omega) ?_ ?_ ?_ hp
    · intro j _ hj
      linarith only [(hstep j (by omega)).1]
    · rw [hz,hq]
      exact_mod_cast (show (1:ℤ) ≤ z-q by omega)
    · linarith only [hu,hM,hQ]

/-- Scaling the intercept by the initial denominator removes all divisions. -/
private lemma scaled_middle {R : ℕ} {B M : ℝ} {a e : ℕ → ℝ}
    (hB : 2 ≤ B) (hM : 0 < M) (hR : 0 < R) (hp : 64*M ≤ B^R)
    (hbox : ∀ t ≤ 2*R, |a t| ≤ 2*M)
    (hmiddle : |a R| ≤ M)
    (hend : |e (2*R)| ≤ 6*M*M)
    (hstep : ∀ t < 2*R, e (t+1) = B*(e t - a t)) :
    |e R| ≤ 4*M := by
  have h0 : 0 ≤ B := by linarith
  have lower (t : ℕ) (ht : t < 2*R) : B*(|e t| - |a t|) ≤ |e (t+1)| := by
    rw [hstep t ht, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub _ _) h0
  by_contra! large
  have hstart : B*M ≤ |e (R+1)| - 4*M := by
    have l := lower R (by omega)
    have h1 : 3*M ≤ |e R| - |a R| := by linarith
    linarith only [l, mul_le_mul_of_nonneg_left h1 h0,
      mul_le_mul_of_nonneg_right hB hM.le]
  have hg := expand_interval (fun j => |e j| - 4*M) h0 (t := R+1) (u := 2*R)
    (by omega) (by
      intro j _ hj
      have h1 := mul_le_mul_of_nonneg_left (hbox j hj.le) h0
      linarith only [h1, lower j hj, mul_le_mul_of_nonneg_right hB hM.le])
  have h2 := mul_le_mul_of_nonneg_left hstart (pow_nonneg h0 (2*R-(R+1)))
  rw [← mul_assoc, ← pow_succ, show 2*R-(R+1)+1 = R by omega] at h2
  nlinarith only [hg,h2,hend,mul_le_mul_of_nonneg_right hp hM.le,hM]

/-- Escape with a unit gap at the first transition. -/
private lemma first_escape {s R : ℕ} {B : ℝ} {v : ℕ → ℝ} (hB : 0 ≤ B)
    (hs : s < R) (hstep : ∀ j < R, B * v j ≤ v (j+1)) (hgap : B ≤ v (s+1)) :
    B^(R-s) ≤ v R := by
  have hg := expand_interval v hB (t := s+1) (u := R)
    (by omega) (fun j _ hj => hstep j hj)
  have hp := mul_le_mul_of_nonneg_left hgap (pow_nonneg hB (R-(s+1)))
  rw [← pow_succ, show R-(s+1)+1 = R-s by omega] at hp
  exact hp.trans hg

/-- The initial segment has strictly interior scaled intercepts. -/
private lemma scaled_interior {R s : ℕ} {B Q M : ℝ} {a e : ℕ → ℝ}
    (hB : 2 ≤ B) (hQ : 0 < Q) (hs : s < R) (hp : 4*M < B^(R-s))
    (hbox : ∀ t ≤ R, 0 ≤ a t ∧ a t ≤ Q)
    (hmiddle : |e R| ≤ 4*M)
    (hstep : ∀ t < 2*R, e (t+1) = B*(e t - a t))
    (hlow : e s ≤ 0 → 1 ≤ a s)
    (hhigh : 2*Q ≤ e s → a s ≤ Q-1) :
    0 < e s ∧ e s < 2*Q := by
  have h0 : 0 ≤ B := by linarith
  constructor
  · by_contra! neg
    have h := first_escape (v := fun t => -e t) h0 hs (by
      intro j hj
      rw [hstep j (by omega)]
      linarith only [mul_nonneg h0 (hbox j hj.le).1]) (by
      rw [hstep s (by omega)]
      have h := mul_le_mul_of_nonneg_left (hlow neg) h0
      linarith only [h,mul_nonpos_of_nonneg_of_nonpos h0 neg])
    linarith only [h, hp, (abs_le.mp hmiddle).1]
  · by_contra! pos
    have h2 := mul_le_mul_of_nonneg_right hB hQ.le
    have h := first_escape (v := fun t => e t - 2*Q) h0 hs (by
      intro j hj
      rw [hstep j (by omega)]
      linarith only [h2, mul_le_mul_of_nonneg_left (hbox j hj.le).2 h0]) (by
      rw [hstep s (by omega)]
      linarith only [h2, mul_le_mul_of_nonneg_left (hhigh pos) h0,
        mul_le_mul_of_nonneg_left pos h0])
    linarith only [h, hp, (abs_le.mp hmiddle).2, hQ]

/-- At a row just preceding a multiple of the denominator, the scaled
    intercept one step later is a multiple of both the base and the
    denominator, in fact of their product. -/
private lemma multiple_contradiction {b n i t q : ℕ} {z : ℕ → ℕ} {a e : ℕ → ℝ}
    (hb : 2 ≤ b) (hq : 0 < q) (hd : q ∣ n+i+t+1)
    (ha : ∃ z : ℤ, a t = z)
    (he : e t = (q:ℝ) * z (i+t) - ((n:ℝ)+i+t)*a t)
    (hstep : e (t+1) = b * (e t - a t))
    (hint : 0 < e (t+1) ∧ e (t+1) < 2*(q:ℝ)) : False := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨d,hd⟩ := hd
  have hd' : (n:ℝ) + i + t + 1 = q * (d:ℝ) := by exact_mod_cast hd
  let w : ℤ := (z (i+t):ℤ) - d*p
  have hw : e (t+1) = b * (q:ℝ) * w := by
    rw [hstep, he, hp]
    unfold w
    push_cast
    linear_combination -(b:ℝ)*p * hd'
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hpos : 0 < (b:ℝ) * q := by positivity
  have hwpos : (0:ℝ) < w := pos_of_mul_pos_right (hw ▸ hint.1) hpos.le
  have hw1 : 1 ≤ w := by
    have h : (0:ℤ) < w := by exact_mod_cast hwpos
    omega
  have hw1' : (1:ℝ) ≤ w := by exact_mod_cast hw1
  linarith only [mul_le_mul_of_nonneg_left hw1' hpos.le,hw,hint.2,
    mul_le_mul_of_nonneg_right hb' hq'.le]

private lemma small_denominator_false :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    ∀ {b n i q A R N : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (_ : 2 ≤ b) (_ : 0 < q) (_ : 0 < N) (_ : q ≤ A)
        (_ : 64*N*b^A ≤ b^R) {a e : ℕ → ℝ}
        (_ : ∀ t ≤ 2*R, ∃ u : ℤ, a t = u)
        (_ : ∀ t ≤ R, 0 ≤ a t ∧ a t ≤ q)
        (_ : |e R| ≤ 4*(N:ℝ))
        (_ : ∀ t, e t = (q:ℝ)*z (i+t) - ((n:ℝ)+i+t)*a t)
        (_ : ∀ t < 2*R, e (t+1) = b*(e t - a t)), False := by
  intro Orbit b n i q A R N z c o hb hq hN hqa hp a e hgrid hbox hmiddle he hstep
  let t := q-1-(n+i)%q
  have ht : t+1 ≤ A := by unfold t; omega
  have hd : q ∣ n+i+t+1 := by
    refine ⟨(n+i)/q+1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.mod_add_div (n+i) q
    have h1 := Nat.mod_lt (n+i) hq
    unfold t
    omega
  have hpow : 64*N*b^(t+1) ≤ b^R :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < b) ht)).trans hp
  have hl : t+1 < R := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by omega : 0 < b) h
    have h2 := Nat.mul_lt_mul_of_pos_right (by omega : 1 < 64*N)
      (pow_pos (by omega : 0 < b) (t+1))
    omega
  have hp' : 4*(N:ℝ) < (b:ℝ)^(R-(t+1)) := by
    have h1 : 64*N ≤ b^(R-(t+1)) := by
      apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < b) (t+1))
      rw [← pow_add, Nat.sub_add_cancel hl.le]
      exact hpow
    exact_mod_cast (show 4*N < b^(R-(t+1)) by omega)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply multiple_contradiction (n := n) (i := i) hb hq hd
    (hgrid t (by omega)) (he t) (hstep t (by omega))
  refine scaled_interior (by exact_mod_cast hb) hq' hl hp' hbox hmiddle hstep ?_ ?_
  · intro hneg
    rw [he] at hneg
    obtain ⟨p,hp⟩ := hgrid (t+1) (by omega)
    have hpos : 0 < (q:ℝ)*z (i+(t+1)) := mul_pos hq' (by exact_mod_cast o.1 _)
    have hpos' : 0 < a (t+1) := by
      apply pos_of_mul_pos_right (a := (n:ℝ)+i+(t+1:ℕ))
      · linarith only [hneg,hpos]
      · positivity
    rw [hp] at hpos' ⊢
    have h' : 0 < p := by exact_mod_cast hpos'
    exact_mod_cast (show (1:ℤ) ≤ p by omega)
  · intro hlarge
    obtain ⟨p,hp⟩ := hgrid (t+1) (by omega)
    have hlt : a (t+1) < (q:ℝ) := by
      by_contra! h
      have h1 : (z (i+(t+1)):ℝ) < (n:ℝ)+i+(t+1:ℕ) := by
        exact_mod_cast (show z (i+(t+1)) < n+i+(t+1) by have := o.2.1 (i+(t+1)); omega)
      have h2 := mul_lt_mul_of_pos_left h1 hq'
      have h3 := mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ (n:ℝ)+i+(t+1:ℕ))
      rw [he] at hlarge
      linarith only [hlarge,hq',h2,h3]
    rw [hp] at hlt ⊢
    have h' : p < (q:ℤ) := by exact_mod_cast hlt
    exact_mod_cast (show p ≤ (q:ℤ)-1 by omega)

private lemma scaled_box :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    ∀ {b n N R i j q t : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (_ : n+N+2*R ≤ 2*N)
        (_ : i < j) (_ : j < N) (_ : q ≤ j-i) (_ : t ≤ 2*R), |(q:ℝ) * lineSlope z i j t| ≤ 2*N := by
  intro Orbit lineSlope b n N R i j q t z c o hM hij hj hq ht
  have h1 : |(z (j+t):ℝ) - z (i+t)| ≤ 2*N := by
    have hi : z (i+t) ≤ 2*N := by have := o.2.1 (i+t); omega
    have hj : z (j+t) ≤ 2*N := by have := o.2.1 (j+t); omega
    apply abs_le.mpr
    constructor <;> linarith [show (z (j+t):ℝ) ≤ 2*N by exact_mod_cast hj,
      show (z (i+t):ℝ) ≤ 2*N by exact_mod_cast hi,
      Nat.cast_nonneg (α := ℝ) (z (i+t)), Nat.cast_nonneg (α := ℝ) (z (j+t))]
  have hpos : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  have hq' : (q:ℝ) ≤ j-(i:ℝ) := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show q+i ≤ j by omega)
  unfold lineSlope
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q), abs_div,
    abs_of_pos hpos, ← mul_div_assoc, div_le_iff₀ hpos, mul_comm (2*(N:ℝ))]
  exact mul_le_mul hq' h1 (abs_nonneg _) hpos.le

/-- A shared long block gives a line whose denominator has escaped the
    prescribed cutoff. Its first half follows the unit slope strip. -/
theorem pairFact :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    let intercept (n : ℕ) (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      (z (i+t) : ℝ) - ((n:ℝ)+i+t)*lineSlope z i j t
    let PairFact : Prop :=
      ∀ {b n : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b} {N R A i j : ℕ},
        2 ≤ b → Orbit b n z c → n+N+2*R ≤ 2*N → 64*N*b^A ≤ b^R →
        1 ≤ A → i < j → j < N → word c (2*R) i = word c (2*R) j →
        ∃ q : ℕ, A < q ∧ q ≤ j-i ∧
          (∃ a : ℤ, (q:ℝ) * lineSlope z i j 0 = a) ∧
          (∀ d : ℕ, 0 < d → (∃ a : ℤ, (d:ℝ) * lineSlope z i j 0 = a) → q ≤ d) ∧
          (∀ t ≤ R, 0 ≤ lineSlope z i j t ∧ lineSlope z i j t ≤ 1) ∧
          |intercept n z i j R| ≤ 4*(N:ℝ)/q ∧
          |lineSlope z i j (2*R)| ≤ 2*(N:ℝ)/q
    PairFact := by
  intro Orbit word lineSlope intercept PairFact
  classical
  intro b n z c N R A i j hb o hM hp _hA hij hj w
  have hN : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp0 : 64*N ≤ b^R := by
    have := Nat.mul_le_mul_left (64*N) (show 1 ≤ b^A from pow_pos (by omega : 0 < b) A)
    omega
  have hp' : 64*(N:ℝ) ≤ (b:ℝ)^R := by exact_mod_cast hp0
  have hR : 0 < R := by
    by_contra! h
    rw [show R = 0 by omega, pow_zero] at hp0
    omega
  have hd : 0 < j-i ∧ (∃ a : ℤ, ((j-i:ℕ):ℝ) * lineSlope z i j 0 = a) := by
    refine ⟨by omega, (z j:ℤ)-z i, ?_⟩
    have hpos : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
    unfold lineSlope
    rw [Nat.cast_sub hij.le, Nat.add_zero, Nat.add_zero]
    push_cast
    field_simp
  have hex : ∃ d : ℕ, 0 < d ∧ (∃ a : ℤ, (d:ℝ) * lineSlope z i j 0 = a) := ⟨_, hd⟩
  let q := Nat.find hex
  have hq : 0 < q ∧ (∃ a : ℤ, (q:ℝ)*lineSlope z i j 0 = a) := Nat.find_spec hex
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.1
  have hqd : q ≤ j-i := Nat.find_min' hex hd
  have hqn : (q:ℝ) ≤ N := by exact_mod_cast (show q ≤ N by omega)
  let a := fun t => (q:ℝ) * lineSlope z i j t
  let e := fun t => (q:ℝ) * intercept n z i j t
  have he (t : ℕ) : e t = (q:ℝ)*z (i+t) - ((n:ℝ)+i+t)*a t := by
    unfold e a intercept
    ring
  have hs (t : ℕ) (ht : t < 2*R) :
      a (t+1) = b*a t - (q:ℝ)*(c (i+t)).val := by
    unfold a
    have ss : lineSlope z i j (t+1) = b * lineSlope z i j t - (c (i+t)).val :=
      slope_step o hij w ht
    rw [ss]
    ring
  have hstep (t : ℕ) (ht : t < 2*R) :
      e (t+1) = b*(e t - a t) := by
    unfold a e
    have ss : intercept n z i j (t+1) = b * (intercept n z i j t - lineSlope z i j t) :=
      intercept_step o hij w ht
    rw [ss]
    ring
  have hgrid (t : ℕ) (ht : t ≤ 2*R) : ∃ u : ℤ, a t = u := by
    induction t with
    | zero => exact hq.2
    | succ t ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      refine ⟨(b:ℤ)*u - (q:ℤ)*(c (i+t)).val, ?_⟩
      rw [hs t (by omega),hu]
      push_cast
      rfl
  have hbox (t : ℕ) (ht : t ≤ 2*R) : |a t| ≤ 2*(N:ℝ) :=
    scaled_box o hM hij hj hqd ht
  have hunit : ∀ t ≤ R, 0 ≤ a t ∧ a t ≤ q := by
    refine scaled_unit hb' hq' (by linarith only [hN',hp']) hbox hgrid
      ⟨(q:ℤ), by simp⟩ ?_
    intro t ht
    rw [hs t ht]
    have hc : ((c (i+t)).val:ℝ) ≤ (b:ℝ)-1 := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show (c (i+t)).val+1 ≤ b from (c (i+t)).isLt)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hc hq'.le]
    · exact sub_le_self _ (by positivity)
  have hend : |e (2*R)| ≤ 6*(N:ℝ)*N := by
    rw [he]
    have hz : (z (i+2*R):ℝ) ≤ 2*N := by
      exact_mod_cast (show z (i+2*R) ≤ 2*N by have := o.2.1 (i+2*R); omega)
    have hm : (n:ℝ)+i+(2*R:ℕ) ≤ 2*N := by
      exact_mod_cast (show n+i+2*R ≤ 2*N by omega)
    have h1 := mul_le_mul hqn hz (by positivity) hN'.le
    have h2 := mul_le_mul hm (hbox _ le_rfl) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*z (i+2*R)), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+i+(2*R:ℕ))]
    linarith only [h1,h2]
  have hm : |e R| ≤ 4*(N:ℝ) := by
    apply scaled_middle hb' hN' hR hp' hbox _ hend hstep
    rw [abs_of_nonneg (hunit R le_rfl).1]
    exact (hunit R le_rfl).2.trans hqn
  refine ⟨q, ?_, hqd, hq.2, fun d hd ha => Nat.find_min' hex ⟨hd,ha⟩, ?_, ?_, ?_⟩
  · by_contra! hqa
    exact small_denominator_false o hb hq.1 hN hqa hp hgrid hunit hm he hstep
  · intro t ht
    obtain ⟨h1,h2⟩ := hunit t ht
    exact ⟨nonneg_of_mul_nonneg_right h1 hq',
      le_of_mul_le_mul_left (by simpa only [mul_one] using h2) hq'⟩
  · rw [le_div_iff₀ hq', mul_comm, ← abs_of_pos hq', ← abs_mul]
    exact hm
  · rw [le_div_iff₀ hq', mul_comm, ← abs_of_pos hq', ← abs_mul]
    exact hbox _ le_rfl


lemma grid_zero {x : ℝ} (hx : |x| < 1) (h : ∃ z : ℤ, x = z) : x = 0 := by
  obtain ⟨a,rfl⟩ := h
  by_cases h' : a = 0
  · simp [h']
  have habs := Int.one_le_abs h'
  have : (1 : ℝ) ≤ |(a:ℝ)| := by exact_mod_cast habs
  linarith

lemma slope_localize {b R t j q N : ℕ} (hb : 2 ≤ b)
    (hN : 0 < N) (hR : R = Nat.log b N + b^j + 10)
    {k : ℕ} (hk : b^k ≤ q) (hq : q ≤ N)
    (ht : t = 2*k+4) :
    t ≤ 2*R ∧ 2*N ≤ q * b^(2*R-t) := by
  have hlog : k ≤ Nat.log b N :=
    (Nat.le_log_iff_pow_le hb hN.ne').mpr (hk.trans hq)
  have hle : t ≤ 2*R := by omega
  refine ⟨hle, ?_⟩
  calc
    2*N ≤ b*b^(Nat.log b N+1) :=
      Nat.mul_le_mul hb (Nat.lt_pow_succ_log_self hb N).le
    _ ≤ b^k * b^(2*R-t) := by
      rw [← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hk

lemma between_pair :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    ∀ {b n R N q i j t : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (_ : i < j) (_ : word c (2*R) i = word c (2*R) j)
        (_ : t ≤ 2*R) (_ : 0 < q) (_ : 2*N ≤ q * b^(2*R-t))
        (_ : |lineSlope z i j (2*R)| ≤ 2*(N:ℝ)/q), -1 ≤ lineSlope z i j t ∧ lineSlope z i j t ≤ 2 := by
  intro Orbit word lineSlope b n R N q i j t z c o hij w ht hp hscale hend
  let v := lineSlope z i j
  have H : ∀ s, t ≤ s → s ≤ 2*R →
      (b:ℝ)^(s-t)*v t - (b:ℝ)^(s-t) + 1 ≤ v s ∧ v s ≤ (b:ℝ)^(s-t)*v t := by
    intro s h
    induction s,h using Nat.le_induction with
    | base => intro; simp [v]
    | succ s h ih =>
      intro hs
      obtain ⟨lo,up⟩ := ih (by omega)
      have hc : ((c (i+s)).val:ℝ)+1 ≤ b := by exact_mod_cast (c (i+s)).isLt
      have he : v (s+1) = (b:ℝ)*v s - (c (i+s)).val := slope_step o hij w (by omega)
      have hb0 : 0 ≤ (b:ℝ) := by positivity
      rw [Nat.succ_sub h, pow_succ']
      constructor
      · linarith only [he, hc, mul_le_mul_of_nonneg_left lo hb0]
      · linarith only [he, Nat.cast_nonneg (α := ℝ) (c (i+s)).val, mul_le_mul_of_nonneg_left up hb0]
  obtain ⟨lo,up⟩ := H _ ht le_rfl
  have hq : 0 < (q:ℝ) := by positivity
  have hd : 2*(N:ℝ)/q ≤ (b:ℝ)^(2*R-t) := by
    rw [div_le_iff₀ hq, mul_comm _ (q:ℝ)]
    exact_mod_cast hscale
  have hb1 := (c 0).isLt
  have hb : 0 < b := by omega
  have hpw : 0 < (b:ℝ)^(2*R-t) := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp (hend.trans hd)
  change -1 ≤ v t ∧ v t ≤ 2
  change -_ ≤ v (2*R) at h1
  change v (2*R) ≤ _ at h2
  constructor
  · apply le_of_mul_le_mul_left _ hpw
    linarith only [h1,up]
  · apply le_of_mul_le_mul_left _ hpw
    linarith only [h2,lo]

lemma scaled_unique {b k : ℕ} {r s : ℕ → ℝ} {q d : ℕ}
    (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (hq' : q < b^(k+1)) (hd' : d < b^(k+1))
    (hg : ∃ a : ℤ, (q:ℝ) * r 0 = a) (hf : ∃ a : ℤ, (d:ℝ) * s 0 = a)
    (hs : ∀ t < 2*k+4, r (t+1) - s (t+1) = b * (r t - s t))
    (hr : -1 ≤ r (2*k+4) ∧ r (2*k+4) ≤ 2)
    (hl : -1 ≤ s (2*k+4) ∧ s (2*k+4) ≤ 2) : r 0 = s 0 := by
  have iter : ∀ t ≤ 2*k+4, r t - s t = (b:ℝ)^t * (r 0 - s 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hs t (by omega), ih (by omega), pow_succ', mul_assoc]
  have hu : (4:ℝ)*q*d ≤ (b:ℝ)^(2*k+4) := by
    have h4 : 4 ≤ b^2 := by nlinarith
    have hva : 4*q*d ≤ b^(2*k+4) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul h4 hq'.le) hd'.le
      rw [← pow_add, ← pow_add, show 2+(k+1)+(k+1) = 2*k+4 by omega] at h
      exact h
    exact_mod_cast hva
  have hpos : 0 < (q:ℝ)*d := by positivity
  have small : |(q:ℝ)*d*(r 0-s 0)| < 1 := by
    rw [abs_mul, abs_of_pos hpos]
    have hup : (b:ℝ)^(2*k+4) * |r 0 - s 0| ≤ 3 := by
      rw [← abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) (2*k+4)), ← abs_mul,
        ← iter _ le_rfl, abs_le]
      constructor <;> linarith
    linarith only [hup, mul_le_mul_of_nonneg_right hu (abs_nonneg (r 0 - s 0))]
  obtain ⟨a,ha⟩ := hg
  obtain ⟨a',ha'⟩ := hf
  have gz := grid_zero small ⟨(d:ℤ)*a - (q:ℤ)*a', by push_cast; rw [← ha, ← ha']; ring⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp gz).resolve_left hpos.ne')


/-- The only ambiguity of a digit path in the closed unit interval is
    a split into tails at zero and one. The last endpoint resolves it. -/
lemma same_path {R b : ℕ} {r s : ℕ → ℝ} {u v : ℕ → Fin b}
    (hr : ∀ t ≤ R, 0 ≤ r t ∧ r t ≤ 1)
    (hs : ∀ t ≤ R, 0 ≤ s t ∧ s t ≤ 1)
    (hr' : ∀ t < R, r (t+1) = b * r t - (u t).val)
    (hs' : ∀ t < R, s (t+1) = b * s t - (v t).val)
    (he : r 0 = s 0) (hf : r R = 1 ↔ s R = 1) : ∀ t ≤ R, r t = s t := by
  have step (t : ℕ) (ht : t < R)
      (h : r t = s t ∨ (r t = 1 ∧ s t = 0) ∨ (r t = 0 ∧ s t = 1)) :
      (r (t+1) = s (t+1) ∧ r t = s t) ∨
      (r (t+1) = 1 ∧ s (t+1) = 0) ∨ (r (t+1) = 0 ∧ s (t+1) = 1) := by
    have hu : ((u t).val:ℝ)+1 ≤ b := by exact_mod_cast (u t).isLt
    have hv : ((v t).val:ℝ)+1 ≤ b := by exact_mod_cast (v t).isLt
    have hu0 : (0:ℝ) ≤ (u t).val := Nat.cast_nonneg _
    have hv0 : (0:ℝ) ≤ (v t).val := Nat.cast_nonneg _
    obtain ⟨hr0,hr1⟩ := hr (t+1) ht
    obtain ⟨hs0,hs1⟩ := hs (t+1) ht
    have ea := hr' t ht
    have eb := hs' t ht
    rcases h with h | ⟨h,g⟩ | ⟨h,g⟩
    · rw [h] at ea
      rcases lt_trichotomy (u t).val (v t).val with a | a | a
      · have : ((u t).val:ℝ)+1 ≤ (v t).val := by exact_mod_cast a
        right; left; constructor <;> linarith only [this,ea,eb,hr1,hs0]
      · rw [a] at ea
        exact Or.inl ⟨ea.trans eb.symm,h⟩
      · have : ((v t).val:ℝ)+1 ≤ (u t).val := by exact_mod_cast a
        right; right; constructor <;> linarith only [this,ea,eb,hr0,hs1]
    · rw [h] at ea
      rw [g] at eb
      right; left; constructor <;> linarith only [ea,eb,hu,hv0,hr1,hs0]
    · rw [h] at ea
      rw [g] at eb
      right; right; constructor <;> linarith only [ea,eb,hv,hu0,hr0,hs1]
  have fold (t : ℕ) (ht : t ≤ R) :
      r t = s t ∨ (r t = 1 ∧ s t = 0) ∨ (r t = 0 ∧ s t = 1) := by
    induction t with
    | zero => exact Or.inl he
    | succ t ih => exact (step t ht (ih (by omega))).imp_left And.left
  have hR : r R = s R := by
    rcases fold R le_rfl with h | ⟨h,g⟩ | ⟨h,g⟩
    · exact h
    · linarith only [hf.mp h,g]
    · linarith only [hf.mpr g,h]
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self => exact hR
  | of_succ t ht ih =>
    rcases step t ht (fold t ht.le) with h | ⟨h,g⟩ | ⟨h,g⟩
    · exact h.2
    · linarith only [h,g,ih]
    · linarith only [h,g,ih]


/-- The scaled intercept difference is integral at zero and is multiplied
    by the base at each step at which the slopes coincide. -/
lemma same_intercept :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    let intercept (n : ℕ) (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      (z (i+t) : ℝ) - ((n:ℝ)+i+t)*lineSlope z i j t
    ∀ {R N b n i j l m q : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : Orbit b n z c) (_ : i < j) (_ : l < m)
        (_ : word c (2*R) i = word c (2*R) j)
        (_ : word c (2*R) l = word c (2*R) m)
        (_ : 0 < N) (_ : 64*N ≤ b^R) (_ : 0 < q)
        (_ : ∃ a : ℤ, (q:ℝ) * lineSlope z i j 0 = a)
        (_ : ∀ t ≤ R, lineSlope z i j t = lineSlope z l m t)
        (_ : |intercept n z i j R| ≤ 4*(N:ℝ)/q)
        (_ : |intercept n z l m R| ≤ 4*(N:ℝ)/q), intercept n z i j 0 = intercept n z l m 0 := by
  intro Orbit word lineSlope intercept R N b n i j l m q z c o hij hlm w w' hN hsz hq hg hs hi hl
  let d (t : ℕ) := intercept n z i j t - intercept n z l m t
  have iter : ∀ t ≤ R, d t = (b:ℝ)^t * d 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have he : d (t+1) = (b:ℝ) * d t := by
        unfold d
        have hi' : intercept n z i j (t+1) =
            b * (intercept n z i j t - lineSlope z i j t) := intercept_step o hij w (by omega)
        have hl' : intercept n z l m (t+1) =
            b * (intercept n z l m t - lineSlope z l m t) := intercept_step o hlm w' (by omega)
        rw [hi', hl',
            hs t (by omega)]
        ring
      rw [he, ih (by omega), pow_succ', mul_assoc]
  have qpos : 0 < (q:ℝ) := by positivity
  have grid : ∃ a : ℤ, (q:ℝ) * d 0 = a := by
    obtain ⟨a,ha⟩ := hg
    refine ⟨(q:ℤ) * ((z i : ℤ)-z l) - ((i:ℤ)-l) * a, ?_⟩
    unfold d intercept
    rw [← hs 0 (Nat.zero_le _)]
    push_cast
    rw [← ha]
    simp only [Nat.add_zero]
    ring
  have small : |(q:ℝ) * d 0| < 1 := by
    have hr : 64*(N:ℝ) ≤ (b:ℝ)^R := by exact_mod_cast hsz
    have hr' : 0 < (b:ℝ)^R := lt_of_lt_of_le (by positivity) hr
    have hu : |d R| ≤ 8*(N:ℝ) / q := by
      exact (abs_sub _ _).trans ((add_le_add hi hl).trans_eq (by ring))
    apply (mul_lt_mul_iff_right₀ hr').mp
    rw [mul_one, abs_mul, abs_of_pos qpos, mul_left_comm, ← abs_of_pos hr', ← abs_mul,
        ← iter R le_rfl]
    have hu' := (le_div_iff₀ qpos).mp hu
    rw [mul_comm]
    exact lt_of_le_of_lt hu' (lt_of_lt_of_le (by linarith only [Nat.cast_pos (α:=ℝ) |>.mpr hN]) (hr.trans (le_abs_self _)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp (grid_zero small grid)).resolve_left qpos.ne')

/-- One short word at one denominator scale, with the endpoint bit fixed,
    can occur only at positions separated by at least the lower scale. -/
lemma bucket_separate :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    let intercept (n : ℕ) (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      (z (i+t) : ℝ) - ((n:ℝ)+i+t)*lineSlope z i j t
    ∀ {N R A b n i j l m q d k : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : 2 ≤ b) (_ : Orbit b n z c) (_ : 0 < N)
        (_ : R = Nat.log b N + b^A + 10) (_ : 64*N ≤ b^R)
        (_ : i < j) (_ : l < m)
        (_ : word c (2*R) i = word c (2*R) j)
        (_ : word c (2*R) l = word c (2*R) m)
        (_ : b^k ≤ q) (_ : q < b^(k+1)) (_ : q ≤ N)
        (_ : b^k ≤ d) (_ : d < b^(k+1)) (_ : d ≤ N)
        (_ : ∃ a : ℤ, (q:ℝ) * lineSlope z i j 0 = a)
        (_ : ∃ a : ℤ, (d:ℝ) * lineSlope z l m 0 = a)
        (_ : ∀ u : ℕ, 0 < u → (∃ a : ℤ, (u:ℝ) * lineSlope z i j 0 = a) → q ≤ u)
        (_ : ∀ t ≤ R, 0 ≤ lineSlope z i j t ∧ lineSlope z i j t ≤ 1)
        (_ : ∀ t ≤ R, 0 ≤ lineSlope z l m t ∧ lineSlope z l m t ≤ 1)
        (_ : |intercept n z i j R| ≤ 4*(N:ℝ)/q)
        (_ : |intercept n z l m R| ≤ 4*(N:ℝ)/d)
        (_ : |lineSlope z i j (2*R)| ≤ 2*(N:ℝ)/q)
        (_ : |lineSlope z l m (2*R)| ≤ 2*(N:ℝ)/d)
        (_ : word c (2*k+4) i = word c (2*k+4) l)
        (_ : lineSlope z i j R = 1 ↔ lineSlope z l m R = 1)
        (_ : i < l), b^k ≤ l-i := by
  intro Orbit word lineSlope intercept N R A b n i j l m q d k z c hb o hN hR hsz hij hlm w w' hq hqu hqn hd hdu hdn hg hg' hmin ri rl ei el si sl hw hbit hil
  have hpos : 0 < b^k := pow_pos (by omega) _
  have hq0 := hpos.trans_le hq
  have hd0 := hpos.trans_le hd
  obtain ⟨ht,hi'⟩ := slope_localize hb hN hR hq hqn rfl
  obtain ⟨_,hl'⟩ := slope_localize hb hN hR hd hdn rfl
  let r := lineSlope z i j
  let s := lineSlope z l m
  have hri : -1 ≤ r (2*k+4) ∧ r (2*k+4) ≤ 2 :=
    between_pair o hij w ht hq0 hi' si
  have hrl : -1 ≤ s (2*k+4) ∧ s (2*k+4) ≤ 2 :=
    between_pair o hlm w' ht hd0 hl' sl
  have hri' (t : ℕ) (hat : t < 2*R) :
      r (t+1) = (b:ℝ) * r t - (c (i+t)).val := slope_step o hij w hat
  have hrl' (t : ℕ) (hat : t < 2*R) :
      s (t+1) = (b:ℝ) * s t - (c (l+t)).val := slope_step o hlm w' hat
  have hdiff (t : ℕ) (hat : t < 2*k+4) :
      r (t+1) - s (t+1) = (b:ℝ) * (r t - s t) := by
    have hct : c (i+t) = c (l+t) := congrFun hw ⟨t,hat⟩
    rw [hri' t (hat.trans_le ht), hrl' t (hat.trans_le ht), hct]
    ring
  have h0 : r 0 = s 0 :=
    scaled_unique (r := r) (s := s) hb hq0 hd0 hqu hdu hg hg' hdiff hri hrl
  have hs : ∀ t ≤ R, r t = s t :=
    same_path (r := r) (s := s) (u := fun t => c (i+t)) (v := fun t => c (l+t))
      ri rl (fun t ht => hri' t (by omega)) (fun t ht => hrl' t (by omega)) h0 hbit
  have hqd : q ≤ d := hmin d hd0 (by
    change ∃ a : ℤ, (d : ℝ) * r 0 = a
    rw [h0]
    exact hg')
  have el' : |intercept n z l m R| ≤ 4*(N:ℝ)/q :=
    el.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hqd))
  have he : intercept n z i j 0 = intercept n z l m 0 :=
    same_intercept o hij hlm w w' hN hsz hq0 hg hs ei el'
  apply hq.trans
  apply hmin (l-i) (by omega)
  refine ⟨(z l:ℤ)-z i, ?_⟩
  rw [Nat.cast_sub hil.le]
  push_cast
  unfold intercept at he
  simp only [Nat.cast_zero,add_zero] at he
  change lineSlope z i j 0 = lineSlope z l m 0 at h0
  rw [← h0] at he
  linear_combination he



open Finset Filter

lemma code_card {N D : ℕ} {B T : Finset ℕ} (hD : 0 < D) (hN : D ≤ N)
    (hB : B ⊆ range N) (hT : T ⊆ B)
    {X : Type} [DecidableEq X] (u : ℕ → X) (f : ℕ → Prop)
    (h : ∀ i ∈ T, ∀ j ∈ T, u i = u j → (f i ↔ f j) → i < j → D ≤ j-i) :
    (T.card : ℝ) ≤ 8*(N:ℝ)/D * (B.image u).card := by
  classical
  let key (i : ℕ) := (u i, decide (f i), i / D)
  let U := (B.image u) ×ˢ ((univ : Finset Bool) ×ˢ (range (N/D+1)))
  have mem : ∀ i ∈ T, key i ∈ U := by
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem _ (hT hi), mem_product.mpr
      ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (hB (hT hi))).le))⟩⟩
  have not_lt : ∀ i ∈ T, ∀ j ∈ T, key i = key j → ¬i < j := by
    intro i hi j hj e hij
    have e1 : u i = u j := congrArg Prod.fst e
    have e2 : decide (f i) = decide (f j) := congrArg (fun x => x.2.1) e
    have ee : f i ↔ f j := by simpa using e2
    have e3 : i / D = j / D := congrArg (fun x => x.2.2) e
    have hd := h i hi j hj e1 ee hij
    have a := Nat.div_mul_le_self i D
    have s := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (j/D))
    rw [Nat.succ_mul, ← e3] at s
    omega
  have hc : T.card ≤ U.card :=
    card_le_card_of_injOn key (fun i hi => mem i hi) (by
      intro i hi j hj e
      exact le_antisymm (le_of_not_gt (not_lt _ hj _ hi e.symm)) (le_of_not_gt (not_lt _ hi _ hj e)))
  have hc' : T.card ≤ (B.image u).card * (2 * (N/D + 1)) := by
    simpa [U] using hc
  have hd : 2 * (N/D + 1) * D ≤ 8*N := by
    rw [mul_assoc, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self N D
    omega
  have hh : (T.card:ℝ)*D ≤ (B.image u).card * (8*(N:ℝ)) := by
    exact_mod_cast (calc
      T.card * D ≤ (B.image u).card * (2 * (N/D + 1)) * D := Nat.mul_le_mul_right _ hc'
      _ ≤ (B.image u).card * (8*N) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd)
  rw [mul_comm _ (↑(B.image u).card : ℝ), ← mul_div_assoc]
  exact (le_div_iff₀ (by positivity : 0 < (D:ℝ))).mpr hh

lemma repeated_card :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    ∀ {b : ℕ} (c : ℕ → Fin b) (R : ℕ) (B : Finset ℕ)
        (T : Finset ℕ) (_ : ∀ i ∈ B, (∃ j ∈ B, i < j ∧ word c (2*R) i = word c (2*R) j) → i ∈ T), B.card ≤ (B.image (word c (2*R))).card + T.card := by
  intro word b c R B T hT
  have hi : ∀ i ∈ B \ T, ∀ j ∈ B \ T, word c (2*R) i = word c (2*R) j → ¬ i < j := by
    intro i ii j jj hh ij
    exact (mem_sdiff.mp ii).2 (hT i (mem_sdiff.mp ii).1 ⟨j, (mem_sdiff.mp jj).1, ij, hh⟩)
  have hc : (B \ T).card ≤ (B.image (word c (2*R))).card :=
    card_le_card_of_injOn (word c (2*R))
      (fun _ h => mem_image_of_mem _ (mem_sdiff.mp h).1) (by
        intro i ii j jj hh
        exact le_antisymm (le_of_not_gt (hi _ jj _ ii hh.symm)) (le_of_not_gt (hi _ ii _ jj hh)))
  have : B.card ≤ (B \ T).card + T.card := card_le_card_sdiff_add_card
  omega

open Finset Filter

lemma size_threshold {b n : ℕ} (hb : 2 ≤ b) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ n + N + 2*(Nat.log b N + b^A + 10) ≤ 2*N ∧
      64*N*b^(b^A) ≤ b^(Nat.log b N + b^A + 10) := by
  have growth : ∀ k : ℕ, 4 ≤ k → 4*k ≤ b^k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => exact Nat.pow_le_pow_left hb 4
    | succ k hk ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul ih hb
      omega
  filter_upwards [eventually_ge_atTop (b^4), eventually_ge_atTop (2*(n+2*b^A+20))]
    with N hp hn
  have hN : 0 < N := by omega
  have hlog := (growth _ (Nat.le_log_of_pow_le hb hp)).trans (Nat.pow_log_le_self b hN.ne')
  refine ⟨hN, by omega, ?_⟩
  have h9 : 64 ≤ b^9 :=
    (show 64 ≤ 2^9 by decide).trans (Nat.pow_le_pow_left hb _)
  calc
    64*N*b^(b^A) ≤ b^9 * b^(Nat.log b N+1) * b^(b^A) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h9 (Nat.lt_pow_succ_log_self hb N).le)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

theorem counting :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let lineSlope (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      ((z (j+t) : ℝ) - z (i+t)) / ((j:ℝ)-i)
    let _intercept (n : ℕ) (z : ℕ → ℕ) (i j t : ℕ) : ℝ :=
      (z (i+t) : ℝ) - ((n:ℝ)+i+t)*lineSlope z i j t
    let Counting {b : ℕ} (c : ℕ → Fin b) : Prop :=
      ∀ A : ℕ, 1 ≤ A → ∀ᶠ N : ℕ in Filter.atTop,
        ∀ B : Finset ℕ, B ⊆ range N →
        (B.card : ℝ) ≤ ((B.image (word c (2*(Nat.log b N + b^A + 10)))).card : ℝ) +
        ∑ j ∈ Ico A (Nat.log b N+1), 8*(N:ℝ) / (b:ℝ)^j * ((B.image (word c (2*j+4))).card : ℝ)
    ∀ {b n : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b} (_ : 2 ≤ b)
        (_ : Orbit b n z c), Counting c := by
  intro Orbit word lineSlope intercept Counting b n z c hb o
  classical
  intro A hA
  filter_upwards [size_threshold (n := n) hb A] with N hsize
  intro B hB
  let R := Nat.log b N + b^A + 10
  obtain ⟨hN,hm,hp⟩ := hsize
  have sz : 64*N ≤ b^R :=
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < b) (b^A))) hp
  let T := B.filter (fun i => ∃ j ∈ B, i < j ∧ word c (2*R) i = word c (2*R) j)
  have ht : T ⊆ B := filter_subset _ _
  have hT := repeated_card c R B T (fun _ hi hj => mem_filter.mpr ⟨hi,hj⟩)
  have sel : ∀ i ∈ T, ∃ j q : ℕ, i < j ∧ word c (2*R) i = word c (2*R) j ∧
      b^A < q ∧ q ≤ N ∧
      (∃ a : ℤ, (q:ℝ) * lineSlope z i j 0 = a) ∧
      (∀ u : ℕ, 0 < u → (∃ a : ℤ, (u:ℝ) * lineSlope z i j 0 = a) → q ≤ u) ∧
      (∀ t ≤ R, 0 ≤ lineSlope z i j t ∧ lineSlope z i j t ≤ 1) ∧
      |intercept n z i j R| ≤ 4*(N:ℝ)/q ∧ |lineSlope z i j (2*R)| ≤ 2*(N:ℝ)/q := by
    intro i hi
    obtain ⟨j,hj,hij,w⟩ := (mem_filter.mp hi).2
    have hj' := mem_range.mp (hB hj)
    obtain ⟨q,hq,hu,gg⟩ := pairFact hb o hm hp (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) hij hj' w
    exact ⟨j,q,hij,w,hq,by omega,gg⟩
  choose! J Q spec using sel
  let I := Ico A (Nat.log b N+1)
  let U (k : ℕ) := T.filter (fun i => Nat.log b (Q i) = k)
  have cover : T ⊆ I.biUnion U := by
    intro i hi
    obtain ⟨_,_,hqi,hiN,_⟩ := spec i hi
    have qi : Q i ≠ 0 := by omega
    refine mem_biUnion.mpr ⟨Nat.log b (Q i),mem_Ico.mpr ⟨Nat.le_log_of_pow_le hb hqi.le,?_⟩,
      mem_filter.mpr ⟨hi,rfl⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hb ((Nat.pow_log_le_self b qi).trans hiN))
  have hpart : T.card ≤ ∑ k ∈ I, (U k).card := (card_le_card cover).trans card_biUnion_le
  have hc : (B.card:ℝ) ≤ ((B.image (word c (2*R))).card:ℝ) + ∑ k ∈ I, ((U k).card:ℝ) := by
    exact_mod_cast hT.trans (Nat.add_le_add_left hpart _)
  refine hc.trans (add_le_add le_rfl (sum_le_sum ?_))
  intro k hk
  have hkN : b^k ≤ N := (Nat.le_log_iff_pow_le hb hN.ne').mp
    (Nat.le_of_lt_succ (mem_Ico.mp hk).2)
  rw [← Nat.cast_pow]
  apply code_card (by positivity) hkN hB ((filter_subset _ _).trans ht) _
    (fun i => lineSlope z i (J i) R = 1)
  intro i hi l hl hw hf hil
  obtain ⟨it,ik⟩ := mem_filter.mp hi
  obtain ⟨lt,lk⟩ := mem_filter.mp hl
  obtain ⟨hij,w,iq,in',ig,imin,ir,ie,is'⟩ := spec i it
  obtain ⟨hlm,w',lq,ln',lg,_,lr,le',ls'⟩ := spec l lt
  exact bucket_separate hb o hN rfl sz hij hlm w w'
    (ik ▸ Nat.pow_log_le_self b (show Q i ≠ 0 by omega) : b^k ≤ Q i)
    (ik ▸ Nat.lt_pow_succ_log_self hb (Q i) : Q i < b^(k+1)) in'
    (lk ▸ Nat.pow_log_le_self b (show Q l ≠ 0 by omega) : b^k ≤ Q l)
    (lk ▸ Nat.lt_pow_succ_log_self hb (Q l) : Q l < b^(k+1)) ln'
    ig lg imin ir lr ie le' is' ls' hw hf hil


open Finset

/-! For a finite sample with low total information cost, record maxima of a suffix
    envelope select a positive proportion of starts with low cost on each prefix. -/

private theorem information_records {N L : ℕ} {a : ℕ → ℝ} {H D : ℝ}
    (hH : 0 < H) (ha : ∀ i, i < N → 0 ≤ a i)
    (hTot : (∑ i ∈ range N, a i) ≤ (N : ℝ) * (H - D)) :
    ∃ B : Finset ℕ, B ⊆ range N ∧ D * N ≤ H * (B.card + (L : ℝ)) ∧
    ∀ i ∈ B, i + L ≤ N ∧
      ∀ t ≤ L, (∑ j ∈ range t, a (i + j)) ≤ H * t := by
  classical
  let F (j : ℕ) := ∑ i ∈ range j, (a i - H)
  have ne (j : ℕ) : (Icc (min j N) N).Nonempty :=
    ⟨N, mem_Icc.mpr ⟨min_le_right _ _, le_rfl⟩⟩
  let G (j : ℕ) := (Icc (min j N) N).sup' (ne j) F
  have major (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : F j ≤ G i :=
    le_sup' F (mem_Icc.mpr ⟨(min_le_left ..).trans hij, hj⟩)
  have last : G N ≤ F N := by
    apply sup'_le
    intro j hj
    have := mem_Icc.mp hj
    have : j = N := by omega
    exact this ▸ le_rfl
  have drop (i : ℕ) (hi : i < N) (hd : G (i+1) < G i) : G i = F i := by
    obtain ⟨j,hj,hg⟩ := exists_mem_eq_sup' (ne i) F
    change G i = F j at hg
    have hj' := mem_Icc.mp hj
    have hji : j = i := by
      by_contra hji
      exact (not_lt_of_ge (major (i+1) j (by omega) hj'.2)) (by rwa [← hg])
    exact hji ▸ hg
  let P (i : ℕ) := G (i+1) < G i
  let S := (range N).filter P
  let B := S.filter (fun i => i + L ≤ N)
  have count : S.card ≤ B.card + L := by
    have cover : S ⊆ B ∪ Ico (N-L) N := by
      intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      by_cases h : i + L ≤ N
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hi'⟩)
    have cc := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Ico] at cc
    omega
  refine ⟨B, fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1, ?_, ?_⟩
  · have lo : D * N ≤ G 0 - G N := by
      have zero := major 0 0 le_rfl (Nat.zero_le _)
      have init : F 0 = 0 := by simp [F]
      have term : F N = (∑ i ∈ range N, a i) - N * H := by
        simp [F, sum_sub_distrib]
      linarith
    have step (i : ℕ) (hi : i ∈ range N) :
        G i - G (i+1) ≤ if P i then H else 0 := by
      have hi' := mem_range.mp hi
      split_ifs with h
      · have hf : F (i+1) = F i + (a i - H) := sum_range_succ _ _
        rw [drop i hi' h]
        linarith [major (i+1) (i+1) le_rfl hi', ha i hi']
      · exact sub_nonpos.mpr (le_of_not_gt h)
    have su := sum_le_sum step
    rw [sum_range_sub', ← sum_filter, sum_const, nsmul_eq_mul] at su
    have castc : (S.card : ℝ) ≤ B.card + (L : ℝ) := by exact_mod_cast count
    exact lo.trans (su.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left castc hH.le))
  · intro i hi
    obtain ⟨his,hil⟩ := mem_filter.mp hi
    obtain ⟨hin,hip⟩ := mem_filter.mp his
    refine ⟨hil, ?_⟩
    intro t ht
    have h := major i (i+t) (by omega) (by omega)
    rw [drop i (mem_range.mp hin) hip] at h
    have fadd : F (i+t) = F i + ((∑ j ∈ range t, a (i+j)) - t * H) := by
      simp [F, sum_range_add, sum_sub_distrib]
      ring
    linarith

/- Offsetting by r < k and using floor(t/k) disjoint words of length k
   uses starts strictly before t. The final word can extend past t. -/
private theorem information_partition (f : ℕ → ℝ) (k n : ℕ) :
    (∑ j : Fin n, ∑ r : Fin k, f (j.val*k + r.val)) = ∑ i ∈ range (n*k), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.succ_mul, sum_range_add, ← ih]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range (fun r => f (n*k+r))]

private theorem information_offset {k t : ℕ} (hk : 0 < k) (f : ℕ → ℝ) {h : ℝ}
    (hn : ∀ j < t, 0 ≤ f j)
    (hf : (∑ j ∈ range t, f j) ≤ k * h * t) :
    ∃ r : Fin k, (∑ j : Fin (t/k), f (j.val*k + r.val)) ≤ t * h := by
  have ne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, mem_univ _⟩
  have hh : (∑ r : Fin k, ∑ j : Fin (t/k), f (j.val*k + r.val)) ≤
      ∑ _r : Fin k, (t:ℝ) * h := by
    rw [sum_comm, information_partition, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (∑ i ∈ range (t/k*k), f i) ≤ ∑ i ∈ range t, f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_mul_le_self t k))
        (fun i hi _ => hn i (mem_range.mp hi))
    exact he.trans (hf.trans_eq (by ring))
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le ne hh
  exact ⟨r,hr⟩

private theorem information_mass {W : Type} [Fintype W] (p : W → ℝ)
    (hp : (∑ w, p w) = 1) (n : ℕ) :
    (∑ y : Fin n → W, ∏ j : Fin n, p (y j)) = 1 := by
  have H := Fintype.prod_sum (fun (_ : Fin n) (w : W) => p w)
  simpa [hp] using H.symm

private theorem information_count :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    ∀ {b k t : ℕ} (_ : 0 < k) (c : ℕ → Fin b)
        (B : Finset ℕ) (p : (Fin k → Fin b) → ℝ)
        (_ : (∑ w, p w) = 1) (_ : ∀ w, 0 ≤ p w)
        {h : ℝ}
        (_ : ∀ i ∈ B, ∀ l < t, 0 < p (word c k (i+l)))
        (_ : ∀ i ∈ B, (∑ l ∈ range t, -Real.log (p (word c k (i+l)))) ≤ k * h * t), ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t := by
  intro word b k t hk c B p hp hn h hpos hg
  classical
  let X := Fin k × (Fin (2*k) → Fin b) × (Fin (t/k) → Fin k → Fin b)
  let information_decode (x : X) : Fin t → Fin b :=
    fun l =>
      if h : l.val < x.1.val then
        x.2.1 ⟨l.val, by omega⟩
      else if he : l.val < x.1.val + t/k*k then
        x.2.2 ⟨(l.val - x.1.val)/k, (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩
          ⟨(l.val - x.1.val)%k, Nat.mod_lt _ hk⟩
      else
        x.2.1 ⟨l.val - t/k*k, by have := Nat.lt_div_mul_add (a:=t) hk; omega⟩
  have information_decode_exact (i : ℕ) (r : Fin k) :
      information_decode
        (r, (fun l => if l.val < r.val then c (i + l.val) else c (i + (t/k*k + l.val))),
         fun j => word c k (i + (j.val*k + r.val))) = word c t i := by
    funext l
    dsimp only [information_decode, word]
    split_ifs with h hl hh
    · rfl
    · congr 1
      have he := Nat.mod_add_div' (l.val - r.val) k
      omega
    · omega
    · congr 1
      omega
  let W (x : X) : ℝ := ∏ j, p (x.2.2 j)
  have wn (x : X) : 0 ≤ W x := prod_nonneg (fun _ _ => hn _)
  have wt : (∑ x, W x) = (k : ℝ) * (b : ℝ)^(2*k) := by
    dsimp [X, W]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, information_mass p hp, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, mul_one]
  let S := univ.filter (fun x : X => 1 ≤ W x * (Real.exp h)^t)
  have sub : B.image (word c t) ⊆ S.image information_decode := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have hnp (w : Fin k → Fin b) : 0 ≤ -Real.log (p w) := by
      have pu : p w ≤ 1 :=
        (single_le_sum (s:=univ) (f:=p) (fun v _ => hn v) (mem_univ w)).trans_eq hp
      exact neg_nonneg.mpr (Real.log_nonpos (hn w) pu)
    obtain ⟨r,hr⟩ := information_offset hk
      (fun l => -Real.log (p (word c k (i+l)))) (fun _ _ => hnp _) (hg i hi)
    let x : X := (r, (fun l => if l.val < r.val then c (i + l.val) else c (i + (t/k*k + l.val))),
                   fun j => word c k (i + (j.val*k + r.val)))
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,?_⟩, information_decode_exact i r⟩
    have pos (j : Fin (t/k)) : 0 < p (x.2.2 j) := by
      apply hpos i hi
      have hx := Nat.mul_le_mul_right k j.isLt
      rw [Nat.succ_mul] at hx
      have := Nat.div_mul_le_self t k
      omega
    have hz : 0 ≤ (∑ j, Real.log (p (x.2.2 j))) + (t:ℝ)*h := by
      change (∑ j, -Real.log (p (x.2.2 j))) ≤ (t:ℝ)*h at hr
      rw [sum_neg_distrib] at hr
      linarith
    apply Real.one_le_exp_iff.mpr at hz
    rw [Real.exp_add, Real.exp_sum, Real.exp_nat_mul] at hz
    simpa only [W, Real.exp_log (pos _)] using hz
  have cc : ((B.image (word c t)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_image_le
  refine cc.trans ?_
  calc
    (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, W x * (Real.exp h)^t := sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x, W x * (Real.exp h)^t :=
      sum_le_univ_sum_of_nonneg (fun x => mul_nonneg (wn x) (by positivity))
    _ = _ := by rw [← sum_mul, wt]

theorem freq_nonnegative :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    ∀ {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b), 0 ≤ freq c k N w := by
  intro word freq b c k N w
  unfold freq
  positivity

theorem freq_sum_one :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    ∀ {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (_ : 0 < N), (∑ w, freq c k N w) = 1 := by
  intro word freq b c k N hN
  unfold freq
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  have e := sum_fiberwise (range N) (word c k) (fun _ => (1 : ℝ))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at e
  rw [e, mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

theorem freq_positive :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    ∀ {b : ℕ} (c : ℕ → Fin b) (k N i : ℕ) (_ : i < N), 0 < freq c k N (word c k i) := by
  intro word freq b c k N i hi
  unfold freq
  refine div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, rfl⟩⟩))
    (Nat.cast_pos.mpr (by omega))

theorem information_total :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    ∀ {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (_ : 0 < N), (∑ i ∈ range N, -Real.log (freq c k N (word c k i))) = N * entropy c k N := by
  intro word freq entropy b c k N hN
  unfold entropy
  rw [← sum_fiberwise (range N) (word c k), mul_sum]
  refine sum_congr rfl ?_
  intro w _
  calc
    _ = ∑ _i ∈ (range N).filter (fun i => word c k i = w), -Real.log (freq c k N w) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by
      unfold freq
      rw [sum_const, nsmul_eq_mul]
      have nn : (N : ℝ) ≠ 0 := by positivity
      field_simp

/-- A positive proportion of low-cost starts, with a simultaneous bound
    on the number of distinct prefixes at every length up to L. -/
theorem goodSets :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    let GoodSets : Prop :=
      ∀ {b : ℕ} (c : ℕ → Fin b) {k N L : ℕ} (_ : 2 ≤ b) (_ : 0 < k) (_ : 0 < N)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : entropy c k N ≤ (k : ℝ) * (h-δ)),
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ δ * N ≤ h * (B.card + (L : ℝ)) ∧
        ∀ t ≤ L, ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t
    GoodSets := by
  intro word freq entropy GoodSets b c k N L _hb hk hN h δ hh _hd hE
  let a (i : ℕ) := -Real.log (freq c k N (word c k i))
  have hn (i : ℕ) (_hi : i < N) : 0 ≤ a i := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (freq_nonnegative c k N _)
    exact (single_le_sum (s:=univ) (f:=freq c k N)
      (fun w _ => freq_nonnegative c k N w) (mem_univ _)).trans_eq (freq_sum_one c k N hN)
  have ht : (∑ i ∈ range N, a i) ≤ (N : ℝ) * (k * h - k * δ) := by
    dsimp only [a]
    rw [information_total c k N hN, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  obtain ⟨B,hB,hcount,hpre⟩ := information_records (L:=L)
    (H:=(k:ℝ)*h) (D:=(k:ℝ)*δ) (by positivity) hn ht
  refine ⟨B,hB,?_,?_⟩
  · rw [mul_assoc, mul_assoc (k:ℝ) h] at hcount
    exact le_of_mul_le_mul_left hcount (Nat.cast_pos.mpr hk)
  · intro t htl
    refine information_count hk c B (freq c k N) (freq_sum_one c k N hN)
      (freq_nonnegative c k N) ?_ (fun i hi => (hpre i hi).2 t htl)
    intro i hi l hl
    have := (hpre i hi).1
    exact freq_positive c k N _ (by omega)



open Filter Finset Real
open scoped Topology

/-- At equality every pair of length-k blocks concatenates. Repeatedly appending a
digit then generates every binary k-block, exceeding the assumed cardinality. -/
theorem binary_strict_of_weak :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    ∀ (c : ℕ → Fin 2)
        (_ : ∀ k : ℕ, 0 < k → 2 ^ k ≤ (Set.range (word c k)).ncard ^ 2)
        {k : ℕ} (_ : 0 < k), 2 ^ k < (Set.range (word c k)).ncard ^ 2 := by
  intro word c hw k hk
  obtain ⟨p, hp⟩ : ∃ p : ℕ, c p ≠ c 0 := by
    by_contra! H
    have he : Set.range (word c 1) ⊆ {word c 1 0} := by
      rintro _ ⟨i, rfl⟩
      ext j
      simp [word, H]
    have hc := Set.ncard_le_ncard he
    rw [Set.ncard_singleton] at hc
    have hw1 := hw 1 Nat.one_pos
    rw [pow_one] at hw1
    exact absurd (hw1.trans (Nat.pow_le_pow_left hc 2)) (by decide)
  have hall (a : Fin 2) : ∃ t : ℕ, c t = a := by
    by_cases h : c 0 = a
    · exact ⟨0, h⟩
    · exact ⟨p, by omega⟩
  by_contra! he
  let S := Set.range (word c k)
  let U := Set.range (word c (k+k))
  let f : (Fin (k+k) → Fin 2) → (Fin k → Fin 2) × (Fin k → Fin 2) :=
    fun w => (fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd k i))
  have hf (t : ℕ) : f (word c (k+k) t) = (word c k t, word c k (t+k)) := by
    ext j <;> simp [f, word, Nat.add_comm, Nat.add_left_comm]
  have hi : Set.InjOn f U := by
    intro x _ y _ hxy
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun (congrArg Prod.fst hxy) j
    · exact congrFun (congrArg Prod.snd hxy) j
  have hu : f '' U ⊆ S ×ˢ S := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [hf]
    exact ⟨⟨i, rfl⟩, ⟨i+k, rfl⟩⟩
  have hEq : f '' U = S ×ˢ S := by
    apply Set.eq_of_subset_of_ncard_le hu
    rw [Set.ncard_prod, hi.ncard_image, ← sq]
    have hd := hw (k+k) (by omega)
    rw [pow_add, ← sq] at hd
    by_contra! hm
    have hl : U.ncard < 2 ^ k := hm.trans_le he
    exact Nat.not_lt_of_ge hd (Nat.pow_lt_pow_left hl (by decide))
  have ha (i t : ℕ) : ∃ a : ℕ, word c k a = word c k i ∧ word c k (a+k) = word c k t := by
    have hm : (word c k i, word c k t) ∈ f '' U := by
      rw [hEq]
      exact ⟨⟨i, rfl⟩, ⟨t, rfl⟩⟩
    obtain ⟨_, ⟨a, rfl⟩, heq⟩ := hm
    rw [hf, Prod.mk.injEq] at heq
    exact ⟨a, heq⟩
  have hfull : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    have aux (j : ℕ) (hj : j ≤ k) :
        ∃ i : ℕ, ∀ l : Fin k, l.val < j → c (i+(k-j)+l.val) = w l := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨i, hi⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := hall (w ⟨j, hj⟩)
        obtain ⟨a, h1, h2⟩ := ha i t
        refine ⟨a+1, ?_⟩
        intro l hl
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h|h
        · have eq := congrFun h1 ⟨k-j+l.val, by omega⟩
          change c (a+(k-j+l.val)) = c (i+(k-j+l.val)) at eq
          rw [show a+1+(k-(j+1))+l.val = a+(k-j+l.val) by omega, eq,
            ← Nat.add_assoc]
          exact hi l h
        · have eq := congrFun h2 ⟨0, hk⟩
          change c (a+k+0) = c (t+0) at eq
          rw [show a+1+(k-(j+1))+l.val = a+k+0 by omega, eq, add_zero, ht]
          congr 1
          exact Fin.ext h.symm
    obtain ⟨i, hi⟩ := aux k le_rfl
    exact ⟨i, funext fun l => by simpa [word] using hi l l.isLt⟩
  change S.ncard ^ 2 ≤ 2 ^ k at he
  rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, sq] at he
  have high := Nat.one_lt_pow hk.ne' (show 1 < (2:ℕ) by decide)
  have hp2 : 0 < 2^k := by positivity
  exact absurd (Nat.mul_lt_mul_of_pos_left high hp2) (not_lt.mpr (by simpa using he))

/-- Entropy cannot exceed the log of the size of the language. -/
theorem entropy_upper :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    ∀ {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (_ : 0 < N), entropy c k N ≤ log ((Set.range (word c k)).ncard : ℝ) := by
  intro word freq entropy b c k N hN
  let S := ((Set.range (word c k)).toFinite).toFinset
  let M : ℝ := S.card
  have hm : 0 < M := by
    have h : S.Nonempty := ⟨word c k 0, by simp [S]⟩
    unfold M
    exact_mod_cast card_pos.mpr h
  have hf (i : ℕ) (_ : i ∈ range N) : word c k i ∈ S := by simp [S]
  have hsum : ∑ w ∈ S, freq c k N w = 1 := by
    unfold freq
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise (f := word c k) (s := range N) (t := S) (by exact fun i hi => hf i hi),
      card_range, mul_inv_cancel₀ (by positivity)]
  have he : entropy c k N = ∑ w ∈ S, -(freq c k N w * log (freq c k N w)) := by
    unfold entropy
    symm
    apply sum_subset (subset_univ _)
    intro w _ hw
    have hzero : freq c k N w = 0 := by
      have hemp : (range N).filter (fun i => word c k i = w) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi2, rfl⟩ := mem_filter.mp hi
        exact hw (hf i hi2)
      simp [freq, hemp]
    simp [hzero]
  have hlog (p : ℝ) (hp : 0 ≤ p) : -(p * log p) ≤ p * log M + (1/M - p) := by
    rcases hp.eq_or_lt with hp|hp
    · rw [← hp]
      simp [hm.le]
    · have H := log_le_sub_one_of_pos (show 0 < 1 / (M*p) by positivity)
      rw [log_div one_ne_zero (by positivity), log_one, log_mul hm.ne' hp.ne'] at H
      have H' := mul_le_mul_of_nonneg_left H hp.le
      rw [mul_sub, mul_sub, show p * (1/(M*p)) = 1/M by field_simp] at H'
      linarith
  rw [he, Set.ncard_eq_toFinset_card]
  change _ ≤ log M
  calc
    _ ≤ ∑ w ∈ S, (freq c k N w * log M + (1/M - freq c k N w)) :=
      sum_le_sum fun w _ => hlog _ (by unfold freq; positivity)
    _ = log M := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum, one_mul]
      change log M + (M * (1/M) - 1) = log M
      field_simp
      ring
open Filter Finset Real
open scoped Topology

private theorem smallGeometric {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (he : 0 < ε)
    (W : ℝ) : ∀ᶠ j : ℕ in atTop, W * r^j < ε := by
  have h : Tendsto (fun j : ℕ => W * r^j) atTop (𝓝 (W * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul W
  rw [mul_zero] at h
  exact h.eventually (gt_mem_nhds he)

/-- Absorb both the singleton cost and the truncated endpoints in one geometric term. -/
private theorem bridgeSingle {b N J D : ℕ} (hN : b^J ≤ N) (hb : 2 ≤ b)
    {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) :
    h * (C * exp h ^ (2*(J+D)) + ↑(2*(J+D) : ℕ)) ≤
      (h*C+1) * exp h ^ (2*D) * (exp h ^ 2 / (b:ℝ)) ^ J * N := by
  have hl := Real.add_one_le_exp ((↑(2*(J+D) : ℕ) : ℝ)*h)
  rw [exp_nat_mul] at hl
  have hN' : (b:ℝ)^J ≤ N := by exact_mod_cast hN
  have hb' : (0:ℝ) < b := by positivity
  calc
    _ ≤ (h*C + 1) * exp h ^ (2*(J+D)) := by linarith
    _ = (h*C+1) * exp h ^ (2*D) * (exp h ^ 2 / (b:ℝ)) ^ J * (b:ℝ)^J := by
      rw [Nat.mul_add, pow_add, pow_mul, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

/-- Each denominator scale contributes at most a geometric amount with ratio exp(2h)/b. -/
private theorem bridgeSum {b N J A : ℕ} (hAJ : A ≤ J) (hb : 2 ≤ b)
    {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hr : exp h ^ 2 / (b:ℝ) < 1) :
    h * (∑ j ∈ Ico A (J+1), 8*(N:ℝ) / (b:ℝ)^j * (C * exp h ^ (2*j+4))) ≤
     (8*h*C * exp h ^ 4 / (1-exp h ^ 2 / (b:ℝ))) * (exp h ^ 2 / (b:ℝ)) ^ A * N := by
  let r := exp h ^ 2 / (b:ℝ)
  have h0 : 0 < 1-r := sub_pos.mpr hr
  have hr0 : 0 < r := by unfold r; positivity
  have hs : (∑ j ∈ Ico A (J+1), r^j) ≤ r^A / (1-r) := by
    rw [le_div_iff₀ h0, geom_sum_Ico_mul_neg r (by omega)]
    exact sub_le_self _ (by positivity)
  calc
    _ = 8*h*C * exp h ^ 4 * N * ∑ j ∈ Ico A (J+1), r^j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl ?_
      intro j _
      unfold r
      rw [div_pow, pow_add, pow_mul]
      ring
    _ ≤ 8*h*C * exp h ^ 4 * N * (r^A / (1-r)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8*h*C * exp h ^ 4 / (1-r) * r^A * N := by ring

/-- Choose the lower scale first, then the sample size. This order makes both error terms small. -/
private theorem bridgeGrowth :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    let GoodSets : Prop :=
      ∀ {b : ℕ} (c : ℕ → Fin b) {k N L : ℕ} (_ : 2 ≤ b) (_ : 0 < k) (_ : 0 < N)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : entropy c k N ≤ (k : ℝ) * (h-δ)),
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ δ * N ≤ h * (B.card + (L : ℝ)) ∧
        ∀ t ≤ L, ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t
    let Counting {b : ℕ} (c : ℕ → Fin b) : Prop :=
      ∀ A : ℕ, 1 ≤ A → ∀ᶠ N : ℕ in Filter.atTop,
        ∀ B : Finset ℕ, B ⊆ range N →
        (B.card : ℝ) ≤ ((B.image (word c (2*(Nat.log b N + b^A + 10)))).card : ℝ) +
        ∑ j ∈ Ico A (Nat.log b N+1), 8*(N:ℝ) / (b:ℝ)^j * ((B.image (word c (2*j+4))).card : ℝ)
    ∀ (_ : GoodSets) {b : ℕ} {c : ℕ → Fin b} (_ : 2 ≤ b)
        (_ : Counting c) {k : ℕ} (_ : 0 < k)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : h < log b / 2), ∀ᶠ N : ℕ in atTop, (k:ℝ) * (h-δ) < entropy c k N := by
  intro word freq entropy GoodSets Counting g b c hb hc k hk h δ hh hd hhb
  let C := (k:ℝ) * (b:ℝ)^(2*k)
  let r := exp h ^ 2 / (b:ℝ)
  have hb' : (0:ℝ) < b := by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by
    unfold r
    rw [div_lt_one hb', sq, ← exp_add]
    exact (exp_lt_exp.mpr (show h + h < log b by linarith)).trans_eq (exp_log hb')
  let W := 8*h*C * exp h ^ 4 / (1-r)
  obtain ⟨A, hA, hWA⟩ :=
    ((eventually_ge_atTop 1).and
      (smallGeometric hr0.le hr1 (half_pos hd) W)).exists
  let D := b^A + 10
  let V := (h*C+1) * exp h ^ (2*D)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (smallGeometric hr0.le hr1 (half_pos hd) V)
  filter_upwards [hc A hA, eventually_ge_atTop (b^(max A T)), eventually_gt_atTop 0]
    with N hcount hN hNpos
  let J := Nat.log b N
  let L := 2*(J+D)
  have hbig : max A T ≤ J := Nat.le_log_of_pow_le hb hN
  have hAJ : A ≤ J := le_trans (le_max_left _ _) hbig
  have hVJ : V * r^J < δ / 2 := hT _ (le_trans (le_max_right _ _) hbig)
  have hNreal : (0:ℝ) < N := by positivity
  by_contra! hlow
  obtain ⟨B, hs, hB, hw⟩ := g c (L := L) hb hk hNpos hh hd hlow
  have hB' : (B.card:ℝ) ≤ C * exp h ^ L +
      ∑ j ∈ Ico A (J+1), 8*(N:ℝ) / (b:ℝ)^j * (C * exp h ^ (2*j+4)) := by
    have H := hcount B hs
    rw [Nat.add_assoc (Nat.log b N)] at H
    refine H.trans (add_le_add (hw L le_rfl) ?_)
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hw _ ?_) (by positivity)
    have hj' : j < J+1 := (mem_Ico.mp hj).2
    unfold L D
    omega
  have h₁ : h * (C * exp h ^ L + (L:ℝ)) ≤ V * r^J * N :=
    bridgeSingle (J := J) (D := D) (Nat.pow_log_le_self b hNpos.ne') hb hh hC
  have h₂ : h * (∑ j ∈ Ico A (J+1), 8*(N:ℝ) / (b:ℝ)^j * (C * exp h ^ (2*j+4))) ≤
      W * r^A * N := bridgeSum hAJ hb hh hC hr1
  have h₃ := mul_le_mul_of_nonneg_left hB' hh.le
  have h₄ := mul_lt_mul_of_pos_right hWA hNreal
  have h₅ := mul_lt_mul_of_pos_right hVJ hNreal
  linarith only [hB, h₁, h₂, h₃, h₄, h₅]

theorem entropy_eventually :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    let GoodSets : Prop :=
      ∀ {b : ℕ} (c : ℕ → Fin b) {k N L : ℕ} (_ : 2 ≤ b) (_ : 0 < k) (_ : 0 < N)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : entropy c k N ≤ (k : ℝ) * (h-δ)),
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ δ * N ≤ h * (B.card + (L : ℝ)) ∧
        ∀ t ≤ L, ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t
    let Counting {b : ℕ} (c : ℕ → Fin b) : Prop :=
      ∀ A : ℕ, 1 ≤ A → ∀ᶠ N : ℕ in Filter.atTop,
        ∀ B : Finset ℕ, B ⊆ range N →
        (B.card : ℝ) ≤ ((B.image (word c (2*(Nat.log b N + b^A + 10)))).card : ℝ) +
        ∑ j ∈ Ico A (Nat.log b N+1), 8*(N:ℝ) / (b:ℝ)^j * ((B.image (word c (2*j+4))).card : ℝ)
    ∀ (_ : GoodSets) {b : ℕ} {c : ℕ → Fin b} (_ : 2 ≤ b)
        (_ : Counting c) {k : ℕ} (_ : 0 < k) {x : ℝ}
        (_ : x < (k : ℝ) * log b / 2), ∀ᶠ N : ℕ in atTop, x < entropy c k N := by
  intro word freq entropy GoodSets Counting g b c hb hc k hk x hx
  have hk' : (0 : ℝ) < k := by positivity
  have hb' : (1 : ℝ) < b := by exact_mod_cast show 1 < b from hb
  have hlt : max 0 (x / k) < log b / 2 := by
    exact max_lt (half_pos (log_pos hb')) ((div_lt_iff₀ hk').mpr (by linarith))
  obtain ⟨h, hlo, hhi⟩ := exists_between hlt
  have hp := (max_lt_iff.mp hlo).1
  have hd : 0 < h - x / k := sub_pos.mpr (max_lt_iff.mp hlo).2
  have H := bridgeGrowth g hb hc hk hp hd hhi
  rwa [sub_sub_cancel, mul_div_cancel₀ _ hk'.ne'] at H
open Filter Real

/-- The empirical block entropies use natural logarithms. -/
theorem entropy_liminf :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    let GoodSets : Prop :=
      ∀ {b : ℕ} (c : ℕ → Fin b) {k N L : ℕ} (_ : 2 ≤ b) (_ : 0 < k) (_ : 0 < N)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : entropy c k N ≤ (k : ℝ) * (h-δ)),
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ δ * N ≤ h * (B.card + (L : ℝ)) ∧
        ∀ t ≤ L, ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t
    let Counting {b : ℕ} (c : ℕ → Fin b) : Prop :=
      ∀ A : ℕ, 1 ≤ A → ∀ᶠ N : ℕ in Filter.atTop,
        ∀ B : Finset ℕ, B ⊆ range N →
        (B.card : ℝ) ≤ ((B.image (word c (2*(Nat.log b N + b^A + 10)))).card : ℝ) +
        ∑ j ∈ Ico A (Nat.log b N+1), 8*(N:ℝ) / (b:ℝ)^j * ((B.image (word c (2*j+4))).card : ℝ)
    ∀ (_ : GoodSets) {b : ℕ} {c : ℕ → Fin b} (_ : 2 ≤ b)
        (_ : Counting c) {k : ℕ} (_ : 0 < k), (k : ℝ) * log b / 2 ≤ liminf (entropy c k) atTop := by
  intro word freq entropy GoodSets Counting g b c hb hc k hk
  have hbnd : IsBoundedUnder (· ≤ ·) atTop (entropy c k) :=
    isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0:ℕ)).mono fun N hN => entropy_upper c k N hN)
  refine le_of_forall_lt_imp_le_of_dense ?_
  intro x hx
  exact le_liminf_of_le hbnd.isCoboundedUnder_ge
    ((entropy_eventually g hb hc hk hx).mono fun _ h => h.le)

theorem complexity_sq :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    let GoodSets : Prop :=
      ∀ {b : ℕ} (c : ℕ → Fin b) {k N L : ℕ} (_ : 2 ≤ b) (_ : 0 < k) (_ : 0 < N)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : entropy c k N ≤ (k : ℝ) * (h-δ)),
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ δ * N ≤ h * (B.card + (L : ℝ)) ∧
        ∀ t ≤ L, ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t
    let Counting {b : ℕ} (c : ℕ → Fin b) : Prop :=
      ∀ A : ℕ, 1 ≤ A → ∀ᶠ N : ℕ in Filter.atTop,
        ∀ B : Finset ℕ, B ⊆ range N →
        (B.card : ℝ) ≤ ((B.image (word c (2*(Nat.log b N + b^A + 10)))).card : ℝ) +
        ∑ j ∈ Ico A (Nat.log b N+1), 8*(N:ℝ) / (b:ℝ)^j * ((B.image (word c (2*j+4))).card : ℝ)
    ∀ (_ : GoodSets) {b : ℕ} {c : ℕ → Fin b} (_ : 2 ≤ b)
        (_ : Counting c) {k : ℕ} (_ : 0 < k), b ^ k ≤ (Set.range (word c k)).ncard ^ 2 := by
  intro word freq entropy GoodSets Counting g b c hb hc k hk
  let m := (Set.range (word c k)).ncard
  have hm : 0 < m := (Set.ncard_pos (Set.range (word c k)).toFinite).mpr (Set.range_nonempty _)
  have hu : (k:ℝ) * log b / 2 ≤ log m := by
    by_contra! h
    obtain ⟨N,h1,h2⟩ := ((entropy_eventually g hb hc hk h).and (eventually_gt_atTop 0)).exists
    exact not_lt_of_ge (entropy_upper c k N h2) h1
  have he : (b:ℝ) ^ k ≤ (m:ℝ) ^ 2 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
    linarith
  exact_mod_cast he

theorem complexity_binary :
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    let GoodSets : Prop :=
      ∀ {b : ℕ} (c : ℕ → Fin b) {k N L : ℕ} (_ : 2 ≤ b) (_ : 0 < k) (_ : 0 < N)
        {h δ : ℝ} (_ : 0 < h) (_ : 0 < δ) (_ : entropy c k N ≤ (k : ℝ) * (h-δ)),
        ∃ B : Finset ℕ, B ⊆ Finset.range N ∧ δ * N ≤ h * (B.card + (L : ℝ)) ∧
        ∀ t ≤ L, ((B.image (word c t)).card : ℝ) ≤ (k : ℝ) * (b : ℝ)^(2*k) * (Real.exp h)^t
    let Counting {b : ℕ} (c : ℕ → Fin b) : Prop :=
      ∀ A : ℕ, 1 ≤ A → ∀ᶠ N : ℕ in Filter.atTop,
        ∀ B : Finset ℕ, B ⊆ range N →
        (B.card : ℝ) ≤ ((B.image (word c (2*(Nat.log b N + b^A + 10)))).card : ℝ) +
        ∑ j ∈ Ico A (Nat.log b N+1), 8*(N:ℝ) / (b:ℝ)^j * ((B.image (word c (2*j+4))).card : ℝ)
    ∀ (_ : GoodSets) {c : ℕ → Fin 2} (_ : Counting c)
        {k : ℕ} (_ : 0 < k), 2 ^ k < (Set.range (word c k)).ncard ^ 2 := by
  intro word freq entropy GoodSets Counting g c hc k hk
  exact binary_strict_of_weak c (fun _ h => complexity_sq g (by decide) hc h) hk


/-- Half entropy in natural units, and the square form of the factor bound. -/
theorem survivor_bounds :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    let freq {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) (w : Fin k → Fin b) : ℝ :=
      (((range N).filter (fun i => word c k i = w)).card : ℝ) / N
    let entropy {b : ℕ} (c : ℕ → Fin b) (k N : ℕ) : ℝ :=
      ∑ w : Fin k → Fin b, -(freq c k N w * Real.log (freq c k N w))
    ∀ {b n : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin b}
        (_ : 2 ≤ b) (_ : Orbit b n z c) {k : ℕ} (_ : 0 < k), (k:ℝ) * Real.log b / 2 ≤ Filter.liminf (entropy c k) Filter.atTop ∧
          b^k ≤ (Set.range (word c k)).ncard^2 := by
  intro Orbit word freq entropy b n z c hb o k hk
  have hc := counting hb o
  exact ⟨entropy_liminf goodSets hb hc hk, complexity_sq goodSets hb hc hk⟩

/-- In base two equality is impossible. -/
theorem survivor_binary :
    let Orbit (b n : ℕ) (z : ℕ → ℕ) (c : ℕ → Fin b) : Prop :=
      (∀ i, 0 < z i) ∧ (∀ i, z i < n + i) ∧ (∀ i, b * z i = z (i+1) + (n+i+1)*(c i).val)
    let word {b : ℕ} (c : ℕ → Fin b) (k i : ℕ) : Fin k → Fin b := fun j => c (i+j.val)
    ∀ {n : ℕ} {z : ℕ → ℕ} {c : ℕ → Fin 2}
        (_ : Orbit 2 n z c) {k : ℕ} (_ : 0 < k), 2^k < (Set.range (word c k)).ncard^2 := by
  intro Orbit word n z c o k hk
  exact complexity_binary goodSets (counting (by decide) o) hk



/-- At a coprime modulus the sole possible missing predecessor is n-1. -/
lemma coprime_seed {b n z : ℕ} (hb : 3 ≤ b) (hn : b ≤ n) (hzn : z < n)
    (hpre : ∀ y < n - 1, (b * y) % n ≠ z) (hcop : Nat.Coprime b n) :
    z = n-b := by
  let g (i : Fin n) : Fin n := ⟨b * i.val % n, Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective g := by
    intro i j e
    have h : b * i.val ≡ b * j.val [MOD n] := congrArg Fin.val e
    exact Fin.ext ((h.cancel_left_of_coprime hcop.symm).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨z,hzn⟩
  have hy : (b*y.val) % n = z := congrArg Fin.val e
  have hi : y.val = n-1 := by
    have h : ¬ y.val < n-1 := fun h => hpre _ h hy
    omega
  have hsum : b*y.val+b = b*n := by rw [← Nat.mul_succ, hi, show (n-1).succ = n by omega]
  have hm : b*y.val + b ≡ (n-b) + b [MOD n] := by
    rw [hsum,Nat.sub_add_cancel hn]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left n b)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n)).symm
  have ht : (b*y.val) % n = (n-b) % n := Nat.ModEq.add_right_cancel' _ hm
  rwa [hy,Nat.mod_eq_of_lt (show n-b<n by omega)] at ht

open OMA.S_oeis_a177356

/-- At reduced coprime starts, find a length whose number of different
carry blocks has square strictly less than the number of possible blocks. -/
def H1 : Prop :=
  ∀ b n : ℕ, 3 ≤ b → b < n → ¬ b ∣ n + 1 → Nat.Coprime b n →
    ∀ c : ℕ → Fin b, (∀ i, (c i).val = b * rumorSeq b n (n-b) i / (n + i + 1)) →
    ∃ k : ℕ, 0 < k ∧
      (Set.range (fun i : ℕ => fun j : Fin k => c (i + j.val))).ncard ^ 2 < b ^ k

/-- At the other reduced starts, find a fixed block length with empirical
entropy below the half-rate threshold along a subsequence by a positive margin.
Each sample counts all N starting positions. Logarithms are natural. -/
def H2 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n → ¬ b ∣ n + 1 → 0 < z → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) → ¬ Nat.Coprime b n →
    ∀ c : ℕ → Fin b, (∀ i, (c i).val = b * rumorSeq b n z i / (n + i + 1)) →
    ∃ k : ℕ, 0 < k ∧
      let p (N : ℕ) (w : Fin k → Fin b) : ℝ :=
        (((Finset.range N).filter
          (fun i => (fun j : Fin k => c (i + j.val)) = w)).card : ℝ) / N
      Filter.liminf (fun N => ∑ w, -(p N w * Real.log (p N w))) Filter.atTop <
        (k : ℝ) * Real.log b / 2

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2.H2 := by
  intro h₁ h₂ b n z hb hn hnext hz hzn hpre
  by_contra! alive
  have hb₂ : 2 ≤ b := by omega
  have bound (i : ℕ) : rumorSeq b n z i < n + i := by
    cases i with
    | zero => exact hzn
    | succ i =>
      change (b * rumorSeq b n z i) % (i + 1 + n) < n + (i + 1)
      rw [Nat.add_comm n (i+1)]
      exact Nat.mod_lt _ (by omega)
  let c : ℕ → Fin b := fun i =>
    ⟨b * rumorSeq b n z i / (n+i+1),
      (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt (bound i)) (by omega))⟩
  have step (i : ℕ) :
      b * rumorSeq b n z i = rumorSeq b n z (i+1) + (n+i+1)*(c i).val := by
    change b * rumorSeq b n z i = (b * rumorSeq b n z i) % (i+1+n) +
      (n+i+1)*(b * rumorSeq b n z i / (n+i+1))
    rw [show i+1+n = n+i+1 by omega]
    exact (Nat.mod_add_div _ _).symm
  have hc := counting (n := n) (z := rumorSeq b n z) (c := c) hb₂
    ⟨fun i => Nat.pos_of_ne_zero (alive i), bound, step⟩
  by_cases hcop : Nat.Coprime b n
  · have eq := coprime_seed hb hn hzn hpre hcop
    have bn : b < n := by omega
    have dc : ∀ i, (c i).val = b * rumorSeq b n (n-b) i / (n+i+1) := by
      intro i
      rw [← eq]
    obtain ⟨k,hk,low⟩ := h₁ b n hb bn hnext hcop c dc
    exact not_lt_of_ge (complexity_sq goodSets hb₂ hc hk) low
  · obtain ⟨k,hk,low⟩ := h₂ b n z hb hn hnext hz hzn hpre hcop c (fun _ => rfl)
    exact not_lt_of_ge (entropy_liminf goodSets hb₂ hc hk) low


end OMA.R_oeis_a177356_R2_H2_R3
