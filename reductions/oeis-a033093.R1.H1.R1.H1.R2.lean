import OMAReductions.R_oeis_a033093_R1_H1_R1

-- Reduction oeis-a033093.R1.H1.R1.H1.R2 of step oeis-a033093.R1.H1.R1.H1
-- Credit: @para1lel

/-!
# A033093. Mersenne exponents away from all ordinary integers

For each target t and each integer z, there is a modulus D such that
every sufficiently large k congruent to z modulo D gives at least t
distinct bases with a zero digit in 2^k - 1. For z nonnegative, Euler's
theorem lets us prescribe the two lowest digits in fixed odd bases.

The new part is z = -1-e. We generalize the ninth-power construction
of @AndrewG179 in the proof of A033093.R1.H2. Take a large odd index L
such that L(L-1) = 2 (2^e c)^2. With k+1+e = Lm and x = 2^m, write

    x^L = 1 + L(x-1) + (x-1)^2 P(x).

For m sufficiently divisible and large, L(L-1) divides P(x). Indeed
P(0) = L-1 handles the power of two and P(1) = L(L-1)/2 handles
the odd part. Hence in base b = c(x-1) the second digit from the right
of 2^k - 1 is zero. Choosing successive L more than twice as large
separates the bases. The Pell recurrence gives as many indices as needed.

If the zero count stays bounded on an infinite set of exponents, factor
out a fixed q until every fixed divisor greater than one occurs on only
finitely many residual factors. This process stops because each new
common divisor of the exponents contributes a distinct base. H1 and H2
concern the two remaining families of residual factors, prime and composite.
Both require avoiding all ordinary integer limits. Neither is proved here.

Source for the ninth-power case and the digit lemma is given below.
-/

namespace OMA.R_oeis_a033093_R1_H1_R1_H1_R2
open Finset Filter

/-- The integral Taylor quotient at 1. Its two boundary values, at x=0 and
x=1, control respectively the even and odd parts of the desired modulus. -/
private theorem expansion (n y : ℕ) :
    ∃ p : ℕ, (y+1)^(n+1) = 1 + (n+1)*y + y^2*p ∧ n ≤ p ∧
      p ≡ n [MOD y+1] ∧ 2*p ≡ (n+1)*n [MOD y] := by
  induction n with
  | zero => exact ⟨0, by ring, le_rfl, .refl _, by simp; exact Nat.ModEq.refl _⟩
  | succ n ih =>
    obtain ⟨p,hp,_,_,hu⟩ := ih
    refine ⟨(y+1)*p + (n+1), ?_, by omega, ?_, ?_⟩
    · rw [pow_succ, hp]
      ring
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (y+1) p)).add_right (n+1) |>.trans
        (by rw [zero_add])
    · have hy : y+1 ≡ 1 [MOD y] := by
        simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl y)).add_right 1
      have h := (hy.mul hu).add_right (2*(n+1))
      convert h using 1 <;> ring

/-- Every odd triangular-square index gives a period for the exponent. -/
private theorem period {n c : ℕ} (hn : 0 < n) (ho : Odd (n+1))
    (hc : (n+1)*n = 2*c^2) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, d ∣ m → d ≤ m →
      ∃ Q : ℕ, 0 < Q ∧ (2^m)^(n+1) = 1 + (n+1)*(2^m-1) + 2*(c*(2^m-1))^2*Q := by
  obtain ⟨s,u,hu,hs⟩ := Nat.exists_eq_two_pow_mul_odd
    (show (n+1)*n ≠ 0 by positivity)
  have cpu := Nat.coprime_two_left.mpr hu
  have up : 0 < u := by obtain ⟨v,hv⟩ := hu; omega
  have tp := Nat.totient_pos.mpr up
  refine ⟨u.totient * (s+1), by positivity, ?_⟩
  intro m hdm hle
  have sm : s ≤ m := by nlinarith
  have xm : 2^m-1+1 = (2:ℕ)^m := Nat.sub_add_cancel (by have := Nat.two_pow_pos m; omega)
  obtain ⟨p,he,hp,hx,hy⟩ := expansion n (2^m-1)
  rw [xm] at he hx
  have du : u ∣ 2^m - 1 := by
    have dt : u.totient ∣ m := dvd_trans (dvd_mul_right _ _) hdm
    obtain ⟨j,rfl⟩ := dt
    apply (Nat.modEq_iff_dvd' (show 1 ≤ 2^(u.totient*j) by exact Nat.two_pow_pos _)).mp
    rw [pow_mul]
    simpa using ((Nat.ModEq.pow_totient cpu).pow j).symm
  have dvd : 2*c^2 ∣ p := by
    rw [← hc, hs]
    apply (cpu.pow_left s).mul_dvd_of_dvd_of_dvd
    · apply (hx.dvd_iff (pow_dvd_pow 2 sm)).mpr
      apply ((Nat.coprime_two_left.mpr ho).pow_left s).dvd_of_dvd_mul_left
      exact hs ▸ dvd_mul_right _ _
    · apply cpu.symm.dvd_of_dvd_mul_left
      apply (hy.dvd_iff du).mpr
      rw [hs]
      exact dvd_mul_left _ _
  obtain ⟨Q,hQ⟩ := dvd
  refine ⟨Q, ?_, ?_⟩
  · by_contra! h
    rw [show Q = 0 by omega, mul_zero] at hQ
    omega
  · rw [he, hQ]
    ring

/-- The Pell recurrence starting from L=9, c=6. Here n = L-1. -/
private theorem pell (B : ℕ) :
    ∃ n c : ℕ, B < n ∧ 8 ≤ n ∧ Odd (n+1) ∧ (n+1)*n = 2*c^2 := by
  induction B with
  | zero => exact ⟨8, 6, by decide, le_rfl, by decide, by decide⟩
  | succ B ih =>
    obtain ⟨n,c,h,h8,⟨l,hl⟩,eq⟩ := ih
    refine ⟨17*n+8+24*c,12*n+6+17*c,by omega,by omega,⟨17*l+4+12*c,by omega⟩,?_⟩
    nlinarith only [eq]

/-- Doubling the Pell parameter makes the square root divisible by
one more power of two, while preserving oddness of the index. -/
private theorem lift_pell (e B : ℕ) :
    ∃ n c : ℕ, B < n ∧ 8 ≤ n ∧ Odd (n+1) ∧ (n+1)*n = 2*(2^e*c)^2 := by
  induction e with
  | zero => simpa using pell B
  | succ e ih =>
    obtain ⟨n,c,h,h8,_,eq⟩ := ih
    refine ⟨4*n*(n+1),(2*n+1)*c,?_,?_,⟨2*n*(n+1),by ring⟩,?_⟩
    · nlinarith
    · nlinarith
    · rw [show (4*n*(n+1)+1)*(4*n*(n+1)) = 4*(2*n+1)^2*((n+1)*n) by ring,
        eq, pow_succ 2 e]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a033093.R1.H2.lean (via LTS Wiki)
-- Credit: @AndrewG179, A033093Adapters.zero_digit_remainder
private lemma zero_digit_remainder {p b Q r : ℕ} (hb : 2 ≤ b) (hQ : 0 < Q) (hr : r < b)
    (he : p = b^2 * Q + r) : 0 ∈ Nat.digits b p := by
  have hp : 0 < p := by rw [he]; positivity
  have hrem : p % b = r := by
    rw [he, Nat.add_mod, Nat.mul_mod, Nat.pow_two]
    simp [Nat.mod_eq_of_lt hr]
  have hdiv : p / b = b * Q := by
    rw [he, show b^2 * Q + r = r + b * (b * Q) by ring, Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [Nat.digits_def' (by omega) hp, hrem, hdiv]
  apply List.mem_cons_of_mem
  rw [Nat.digits_def' (by omega) (Nat.mul_pos (by omega : 0 < b) hQ)]
  simp

/-- Increasing the Pell index beyond twice A produces a base strictly
smaller than every previous base. -/
private theorem fresh (e A : ℕ) :
    ∃ L D K : ℕ, 0 < D ∧ ∀ k : ℕ, K ≤ k → D ∣ k+1+e →
      ∃ b : ℕ, 2 ≤ b ∧ b ≤ 2^k ∧ 0 ∈ Nat.digits b (2^k-1) ∧
        b^A < 2^(k+1+e) ∧ 2^(k+1+e) ≤ b^L := by
  obtain ⟨n,c,hA,hn,ho,hc⟩ := lift_pell e (2*A+2*2^e)
  obtain ⟨d,hd,hper⟩ := period (by omega) ho hc
  have cl : n+1 < 2*(2^e*c) := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  have c2 : 2 ≤ c := by
    by_contra! h
    have := Nat.mul_le_mul_left (2^e) (show c ≤ 1 by omega)
    omega
  refine ⟨n+1,(n+1)*d,(n+1)*(d+c),by positivity,?_⟩
  intro k hk hdiv
  obtain ⟨j,hj⟩ := hdiv
  let m := d*j
  have km : k+1+e = (n+1)*m := by rw [hj,mul_assoc]
  have hm : d+c ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
    omega
  obtain ⟨Q,hq,H⟩ := hper m (dvd_mul_right _ _) (by omega)
  let x : ℕ := 2^m
  let b := c*(x-1)
  have hx : m < x := Nat.lt_two_pow_self
  have hb : x ≤ b := by
    have := Nat.mul_le_mul_right (x-1) c2
    dsimp [b]
    omega
  have hu : b ≤ x^2 := by
    exact (Nat.mul_le_mul (show c ≤ x by omega) (Nat.sub_le x 1)).trans_eq (sq x).symm
  have he : 2^(k+1+e) = x^(n+1) := by rw [km,mul_comm,pow_mul]
  let W := 2*2^e
  let Q' := 2^e*Q
  have Wp : 0 < W := by dsimp [W]; positivity
  have Qp : 0 < Q' := by dsimp [Q']; positivity
  have eq : 2^k*W = 1 + (n+1)*(x-1) + W*(b^2*Q') := by
    calc
      _ = 2^(k+1+e) := by dsimp [W]; rw [pow_add, pow_succ, mul_assoc]
      _ = _ := by
        rw [he]
        change (2^m)^(n+1) = _
        rw [H]
        dsimp [W, b, x, Q']
        ring
  have hmul : b ≤ b^2*Q' := by nlinarith [Nat.mul_le_mul_left (b^2) Qp]
  have lo : b^2*Q' < 2^k := by
    suffices W*(b^2*Q') < W*2^k from Nat.lt_of_mul_lt_mul_left this
    rw [mul_comm W (2^k)]
    omega
  have hi : 2^k ≤ b^2*Q'+b := by
    apply Nat.le_of_mul_le_mul_left _ Wp
    rw [mul_comm W (2^k),mul_add]
    have hu' : (n+1)*(x-1) < W*b := by
      rw [show W*b = (2*(2^e*c))*(x-1) by dsimp [W,b]; ring]
      exact Nat.mul_lt_mul_of_pos_right cl (by omega)
    omega
  refine ⟨b, by omega, by omega, ?_, ?_, ?_⟩
  · exact zero_digit_remainder (r:=2^k-1-b^2*Q') (by omega) Qp (by omega) (by omega)
  · calc
      b^A ≤ (x^2)^A := Nat.pow_le_pow_left hu A
      _ = x^(2*A) := (pow_mul _ _ _).symm
      _ < x^(n+1) := pow_lt_pow_right₀ (by omega) (by omega)
      _ = 2^(k+1+e) := he.symm
  · rw [he]
    exact Nat.pow_le_pow_left hb _

private theorem collect {f : ℕ → ℕ}
    (h : ∀ A : ℕ, ∃ L D K : ℕ, 0 < D ∧ ∀ k : ℕ, K ≤ k → D ∣ f k →
      ∃ b : ℕ, 2 ≤ b ∧ b ≤ 2^k ∧ 0 ∈ Nat.digits b (2^k-1) ∧
        b^A < 2^(f k) ∧ 2^(f k) ≤ b^L) (t : ℕ) :
    ∃ A D K : ℕ, 0 < D ∧ ∀ k : ℕ, K ≤ k → D ∣ f k →
      ∃ S : Finset ℕ, S.card = t ∧
        ∀ b ∈ S, 2 ≤ b ∧ b ≤ 2^k ∧ 0 ∈ Nat.digits b (2^k-1) ∧ 2^(f k) ≤ b^A := by
  induction t with
  | zero => exact ⟨0,1,0,by decide,fun _ _ _ => ⟨∅,rfl,by simp⟩⟩
  | succ t ih =>
    obtain ⟨A,D,K,hD,hK⟩ := ih
    obtain ⟨L,E,J,hE,hJ⟩ := h A
    refine ⟨max A L,D*E,max K J,by positivity,?_⟩
    intro k hk hfk
    obtain ⟨S,hs,good⟩ := hK k (by omega) (dvd_trans (dvd_mul_right _ _) hfk)
    obtain ⟨b,hb,hu,hz,lt,le⟩ := hJ k (by omega) (dvd_trans (dvd_mul_left _ _) hfk)
    have hn : b ∉ S := fun hmem => lt.not_ge (good b hmem).2.2.2
    refine ⟨insert b S,by rw [card_insert_of_notMem hn,hs],?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨hb,hu,hz,le.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩
    · obtain ⟨l,u,z,w⟩ := good a ha
      exact ⟨l,u,z,w.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))⟩

open OMA.S_oeis_a033093

private theorem count {k : ℕ} (S : Finset ℕ)
    (h : ∀ b ∈ S, 2 ≤ b ∧ b ≤ 2^k ∧ 0 ∈ Nat.digits b (2^k-1)) :
    S.card ≤ a (2^k-1) := by
  let f := fun b : ℕ => ((Nat.digits b (2^k-1)).filter (· = 0)).length
  have sub : S ⊆ Icc 2 (2^k-1+1) := by
    intro b hb
    obtain ⟨l,u,_⟩ := h b hb
    exact mem_Icc.mpr ⟨l,by omega⟩
  calc
    S.card = ∑ _b ∈ S, 1 := by simp
    _ ≤ ∑ b ∈ S, f b := by
      apply sum_le_sum
      intro b hb
      have hz : 0 ∈ (Nat.digits b (2^k-1)).filter (· = 0) :=
        List.mem_filter.mpr ⟨(h b hb).2.2,rfl⟩
      exact List.length_pos_of_mem hz
    _ ≤ a (2^k-1) := sum_le_sum_of_subset sub

/-- Mersenne numbers have arbitrarily many zero digits along a sufficiently
small congruence neighbourhood of any strictly negative exponent. -/
theorem negative_class (e t : ℕ) :
    ∃ D K : ℕ, 0 < D ∧ ∀ k : ℕ, K ≤ k → D ∣ k+1+e → t ≤ a (2^k-1) := by
  obtain ⟨_,D,K,hD,h⟩ := collect (f:=fun k => k+1+e) (fresh e) t
  refine ⟨D,K,hD,fun k hk hd => ?_⟩
  obtain ⟨S,hs,hS⟩ := h k hk hd
  rw [← hs]
  exact count S fun b hb => ⟨(hS b hb).1,(hS b hb).2.1,(hS b hb).2.2.1⟩

/-- At a nonnegative exponent one may instead use t distinct fixed odd bases. -/
theorem nonnegative_class (e t : ℕ) :
    ∃ D K : ℕ, 0 < D ∧ ∀ k : ℕ, K ≤ k → k ≡ e [MOD D] → t ≤ a (2^k-1) := by
  let f := fun i : ℕ => 2*(2^e+i)+1
  let S := (range t).image f
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hs : S.card = t := by rw [show S = _ from rfl,card_image_of_injective _ hf,card_range]
  have big (b) (hb : b ∈ S) : 2^e < b ∧ b ≤ f t ∧ Odd b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have := mem_range.mp hi
    exact ⟨by dsimp [f]; omega,by dsimp [f]; omega,⟨_,rfl⟩⟩
  let D := ∏ b ∈ S, (b^2).totient
  have hD : 0 < D := by
    refine prod_pos fun b hb => Nat.totient_pos.mpr ?_
    have : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (big b hb).1
    positivity
  refine ⟨D,max (f t) e,hD,fun k hk hke => ?_⟩
  rw [← hs]
  apply count S
  intro b hb
  obtain ⟨h1,h2,h3⟩ := big b hb
  have he := Nat.two_pow_pos e
  have hx : k < 2^k := Nat.lt_two_pow_self
  have dvd : (b^2).totient ∣ k-e :=
    dvd_trans (dvd_prod_of_mem (fun b : ℕ => (b^2).totient) hb)
      ((Nat.modEq_iff_dvd' (show e ≤ k by omega)).mp hke.symm)
  have pow : 2^e ≡ 2^k [MOD b^2] := by
    obtain ⟨j,hj⟩ := dvd
    have h : k = e + (b^2).totient*j := by omega
    rw [h,pow_add,pow_mul]
    simpa using (((Nat.ModEq.pow_totient ((Nat.coprime_two_left.mpr h3).pow_right 2)).pow j).mul_left (2^e)).symm
  have y : 2^e < 2^k := by omega
  obtain ⟨Q,hQ⟩ := (Nat.modEq_iff_dvd' y.le).mp pow
  have qp : 0 < Q := by by_contra! hz; rw [show Q = 0 by omega,mul_zero] at hQ; omega
  exact ⟨by omega, by omega, zero_digit_remainder (r:=2^e-1) (by omega) qp (by omega) (by omega)⟩

private theorem divisor_count {k : ℕ} (hk : 0 < k)
    (F : Finset ℕ) (hF : ∀ x ∈ F, 2 ≤ x ∧ x ∣ k) :
    F.card ≤ a (2^k-1) := by
  let f := fun x : ℕ => 2^x-1
  have inj : Function.Injective f := by
    intro i j eq
    dsimp [f] at eq
    have := Nat.two_pow_pos i
    have := Nat.two_pow_pos j
    exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (by omega)
  rw [← card_image_of_injective F inj]
  apply count
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨l,h⟩ := hF x hx
  have low := Nat.pow_le_pow_right (by decide : 0<2) l
  have high := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_dvd hk h)
  dsimp [f]
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.digits_def' (by omega) (by omega)]
  exact List.mem_cons.mpr (.inl (Nat.mod_eq_zero_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one 2 h)).symm)

/-- Peel off a common factor until no fixed integer greater than one
divides infinitely many quotients. Every strict enlargement supplies a
new divisor, hence a distinct base contributing a terminal zero. -/
private theorem extract {S : Set ℕ} (hS : S.Infinite) {t : ℕ}
    (bad : ∀ k ∈ S, a (2^k-1) < t) :
    ∃ q : ℕ, 0 < q ∧ {r : ℕ | q*r ∈ S}.Infinite ∧
      ∀ d : ℕ, 2 ≤ d → {r : ℕ | q*r ∈ S ∧ d ∣ r}.Finite := by
  by_contra h
  have grow (q : ℕ) (hq : 0 < q) (hi : {r : ℕ | q*r ∈ S}.Infinite) :
      ∃ d : ℕ, 2 ≤ d ∧ {r : ℕ | (q*d)*r ∈ S}.Infinite := by
    by_contra no
    apply h
    refine ⟨q,hq,hi,?_⟩
    intro d hd
    have hf : {r : ℕ | (q*d)*r ∈ S}.Finite :=
      Set.not_infinite.mp fun hh => no ⟨d,hd,hh⟩
    apply (hf.image (fun i => d*i)).subset
    rintro r ⟨hr,⟨v,rfl⟩⟩
    exact ⟨v,by change q*d*v ∈ S; rwa [mul_assoc],rfl⟩
  have tower (j : ℕ) :
      ∃ q : ℕ, 0 < q ∧ {r : ℕ | q*r ∈ S}.Infinite ∧
        ∃ F : Finset ℕ, F.card = j ∧ ∀ x ∈ F, 2 ≤ x ∧ x ∣ q := by
    induction j with
    | zero => exact ⟨1,one_pos,by simpa using hS,∅,rfl,by simp⟩
    | succ j ih =>
      obtain ⟨q,hq,hi,F,hF,H⟩ := ih
      obtain ⟨d,hd,hnew⟩ := grow q hq hi
      have lt : q < q*d := by nlinarith
      have hn : q*d ∉ F := fun hx => lt.not_ge (Nat.le_of_dvd hq (H _ hx).2)
      refine ⟨q*d,by omega,hnew,insert (q*d) F,by rw [card_insert_of_notMem hn,hF],?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|mem
      · exact ⟨by omega,dvd_refl _⟩
      · exact ⟨(H _ mem).1,dvd_mul_of_dvd_left (H _ mem).2 _⟩
  obtain ⟨q,hq,hi,F,hF,H⟩ := tower t
  obtain ⟨r,hr,hr0⟩ := hi.exists_gt 0
  have l := divisor_count (Nat.mul_pos hq hr0) F
    (fun x hx => ⟨(H x hx).1,dvd_mul_of_dvd_left (H x hx).2 _⟩)
  rw [hF] at l
  exact (bad _ hr).not_ge l

/-- Prime residual factors. The modular condition rules out accumulation
of the exponents at any ordinary integer, including negative ones. -/
def H1 : Prop :=
  ∀ (q : ℕ) (U : Set ℕ), 0 < q → U.Infinite → (∀ r ∈ U, Nat.Prime r) →
    (∀ j : ℕ, ∃ M : ℕ, 0 < M ∧
      {r ∈ U | q*r ≡ j [MOD M] ∨ M ∣ q*r+1+j}.Finite) →
    ∀ t : ℕ, ∃ r ∈ U, t ≤ a (2^(q*r)-1)

/-- Composite residual factors, with every fixed divisor greater than
one eventually excluded. The multiplier q stays fixed throughout. -/
def H2 : Prop :=
  ∀ (q : ℕ) (U : Set ℕ), 0 < q → U.Infinite → (∀ r ∈ U, 2 ≤ r ∧ ¬ Nat.Prime r) →
    (∀ d : ℕ, 2 ≤ d → {r ∈ U | d ∣ r}.Finite) →
    (∀ j : ℕ, ∃ M : ℕ, 0 < M ∧
      {r ∈ U | q*r ≡ j [MOD M] ∨ M ∣ q*r+1+j}.Finite) →
    ∀ t : ℕ, ∃ r ∈ U, t ≤ a (2^(q*r)-1)

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1_H1_R1.H1 := by
  intro hp hc
  apply tendsto_atTop.2
  intro t
  apply eventually_atTop.2
  let S : Set ℕ := {k | a (2^k-1) < t}
  suffices hf : S.Finite by
    obtain ⟨K,hK⟩ := hf.bddAbove
    refine ⟨K+1,fun k hk => le_of_not_gt fun h => ?_⟩
    have := hK (show k ∈ S from h)
    omega
  by_contra hi
  obtain ⟨q,hq,hU,hdiv⟩ := extract (S:=S) (t:=t) hi (fun _ h => h)
  let U : Set ℕ := {r | q*r ∈ S}
  have avoid (V : Set ℕ) (hV : V ⊆ U) (j : ℕ) :
      ∃ M : ℕ, 0 < M ∧ {r ∈ V | q*r ≡ j [MOD M] ∨ M ∣ q*r+1+j}.Finite := by
    obtain ⟨D,K,hD,hK⟩ := nonnegative_class j t
    obtain ⟨E,J,hE,hJ⟩ := negative_class j t
    refine ⟨D*E,by positivity,(Set.finite_Iio (max K J)).subset ?_⟩
    rintro r ⟨hr,he⟩
    have bad : a (2^(q*r)-1) < t := hV hr
    apply Set.mem_Iio.mpr
    by_contra! h
    have hqr : r ≤ q*r := by nlinarith
    rcases he with hpos|hneg
    · exact bad.not_ge (hK _ (by omega) (hpos.of_dvd (dvd_mul_right _ _)))
    · exact bad.not_ge (hJ _ (by omega) (dvd_trans (dvd_mul_left _ _) hneg))
  let P := {r ∈ U | Nat.Prime r}
  let C := {r ∈ U | 2 ≤ r ∧ ¬ Nat.Prime r}
  have union : (P ∪ C).Infinite := by
    apply (hU.sdiff (Set.finite_Iio 2)).mono
    rintro r ⟨hr,h2⟩
    by_cases pr : Nat.Prime r
    · exact Or.inl ⟨hr,pr⟩
    · exact Or.inr ⟨hr,le_of_not_gt h2,pr⟩
  rcases Set.infinite_union.mp union with h|h
  · obtain ⟨r,hr,l⟩ := hp q P hq h (fun _ hr => hr.2) (avoid P fun _ hr => hr.1) t
    exact (show a (2^(q*r)-1) < t from hr.1).not_ge l
  · have rough (d : ℕ) (hd : 2 ≤ d) : {r ∈ C | d ∣ r}.Finite :=
      (hdiv d hd).subset fun _ hr => ⟨hr.1.1,hr.2⟩
    obtain ⟨r,hr,l⟩ := hc q C hq h (fun _ hr => hr.2) rough (avoid C fun _ hr => hr.1) t
    exact (show a (2^(q*r)-1) < t from hr.1).not_ge l

end OMA.R_oeis_a033093_R1_H1_R1_H1_R2
