import OMAReductions.R_oeis_a266118_R1

-- Source: A266117 by Antti Karttunen, https://oeis.org/A266117
-- Parent reduction oeis-a266118.R1 by @eltociear.
-- The pending reduction by @Zihanbubu (PR 330907) uses individual
-- small multiples of factorials. Here factorials index blocks of
-- distinct-digit words for a quantitative omission bound.

/-!
# A266117: any omission forces a full growth exponent of omissions

Let G(X) count positive integers below X that never occur. The open
coverage estimate H1 only asks for G(X) ≤ X^(1 - 1/d) for a fixed
integer d ≥ 2 at arbitrarily large cutoffs. H2 is a greedy graph lemma
with a separate proof: if m is missed, each visited neighbor has a
distinct successor smaller than m.

The arithmetic argument is quantitative. For n ≥ m and L ≥ 1 there are
at least n^L distinct positive x below (n+L)! with Good (x*m). Build
x = (n!/m) q using L positive digits of q in successive bases n+1
through n+L. Each place has at least n unused labels. H2 leaves at least
n^L - m omissions below (n+L)!. With n about 1/(4d) of the factorial
length of X, this forces G(X)^d > X^(d-1) for all sufficiently large X.

The power-saving estimate remains open. It places no requirement on
which particular values occur or how soon the sequence reaches them.
-/

namespace OMA.R_oeis_a266118_R1_H3_R2
open Finset OMA.S_oeis_a266118
open scoped Classical
noncomputable section

/-- Build words with forbidden digit set S and a lower bound n on the number
of available labels at every digit. Disjointness is detected modulo b. -/
lemma words (n L b : ℕ) (S : Finset ℕ) (hb : n + S.card < b) :
    ∃ W : Finset ℕ, n ^ L ≤ W.card ∧
      ∀ x ∈ W, L ≤ x ∧ (b-1).factorial * (x+1) ≤ (b-1+L).factorial ∧ (∀ f ≥ L, ∀ t : ℕ, t ≠ 0 →
        (fdigAux f b x).count t ≤ if t ∈ S then 0 else 1) := by
  induction L generalizing b S with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro x hx
    obtain rfl := mem_singleton.mp hx
    refine ⟨by omega, by simp, ?_⟩
    intro f hf t ht
    cases f <;> simp [fdigAux]
  | succ L ih =>
    let D := Finset.Icc 1 (b-1) \ S
    have hD : n ≤ D.card := by
      have h := card_le_card_sdiff_add_card (s := Finset.Icc 1 (b-1)) (t := S)
      rw [Nat.card_Icc] at h
      dsimp [D]
      omega
    have low {d : ℕ} (hd : d ∈ D) : 0 < d ∧ d < b ∧ d ∉ S := by
      obtain ⟨h,hs⟩ := mem_sdiff.mp hd
      rw [mem_Icc] at h
      exact ⟨h.1, by omega, hs⟩
    have more (d : ℕ) := ih (b+1) (insert d S) (by
      have := card_insert_le d S
      omega)
    choose W size good using more
    let T := fun d => (W d).image (fun q => d + b*q)
    have rest {d z : ℕ} (hd : d ∈ D) (hz : z ∈ T d) : z % b = d := by
      obtain ⟨q, _, rfl⟩ := mem_image.mp hz
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (low hd).2.1]
    have sep : Set.PairwiseDisjoint (D : Set ℕ) T := by
      intro d hd e he hne
      apply Finset.disjoint_left.mpr
      intro z hdz hez
      exact hne ((rest hd hdz).symm.trans (rest he hez))
    refine ⟨D.biUnion T, ?_, ?_⟩
    · rw [card_biUnion sep, pow_succ, mul_comm]
      refine (Nat.mul_le_mul_right _ hD).trans ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum (fun d hd => ?_)
      dsimp [T]
      rw [card_image_of_injective _ (by
        intro x y heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel heq))]
      exact size d
    intro z hz
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hpos,hdlt,hout⟩ := low hd
    obtain ⟨hL,hbound,hfresh⟩ := good d q hq
    have hbq := Nat.le_mul_of_pos_left q (by omega : 0 < b)
    refine ⟨by omega, ?_, ?_⟩
    · rw [show b+1-1=b by omega] at hbound
      have hfac : b.factorial = (b-1).factorial * b := by
        simpa [Nat.sub_add_cancel (show 1 ≤ b by omega), mul_comm] using
          Nat.factorial_succ (b-1)
      rw [show b-1+(L+1)=b+L by omega]
      calc
        _ ≤ (b-1).factorial * (b + b*q) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = b.factorial * (q+1) := by rw [hfac]; ring
        _ ≤ _ := hbound
    intro f hf t ht
    cases f with
    | zero => omega
    | succ f =>
      have hh := hfresh f (by omega) t ht
      rw [fdigAux, if_neg (by omega), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdlt,
          Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hdlt, zero_add]
      by_cases he : t = d
      · subst t
        simp [hout] at hh ⊢
        omega
      · simpa [he,Ne.symm he,List.count_cons] using hh

/-- A factorial multiplier inserts only zeros before the variable digits. -/
lemma zeros (n q f t : ℕ) (hn : 1 ≤ n) (ht : t ≠ 0) :
    (fdigAux (f + (n-1)) 2 (n.factorial * q)).count t =
      (fdigAux f (n+1) q).count t := by
  induction n,hn using Nat.le_induction generalizing q f with
  | base => simp
  | succ n hn ih =>
    by_cases hq : q = 0
    · subst q
      rw [mul_zero]
      have hz (a b : ℕ) : fdigAux a b 0 = [] := by cases a <;> simp [fdigAux]
      rw [hz,hz]
    rw [Nat.factorial_succ, mul_comm (n+1), mul_assoc,
      show f + (n+1-1) = (f+1) + (n-1) by omega, ih]
    rw [fdigAux, if_neg (by positivity), Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by omega)]
    simp [Ne.symm ht]

/-- A large collection of neighbors of m below a factorial cutoff. -/
lemma many (m n L : ℕ) (hm : 0 < m) (hn : m ≤ n) (hL : 0 < L) :
    ∃ U : Finset ℕ, n ^ L ≤ U.card ∧
      ∀ x ∈ U, 0 < x ∧ x < (n+L).factorial ∧ Good (x*m) := by
  obtain ⟨W,hW,hgood⟩ := words n L (n+1) ∅ (by simp)
  have hd := Nat.dvd_factorial hm hn
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := by
    have := Nat.factorial_pos n
    rw [hu] at this
    exact Nat.pos_of_mul_pos_left this
  refine ⟨W.image (fun q => u*q), ?_, ?_⟩
  · rw [card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left hu0 eq)]
    exact hW
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨hmin,hmax,hfresh⟩ := hgood q hq
  have hq0 : 0 < q := by omega
  have mul : u*q*m = n.factorial*q := by rw [hu]; ring
  refine ⟨by positivity, ?_, ?_⟩
  · rw [show n+1-1=n by omega] at hmax
    have hsm := Nat.le_mul_of_pos_right (u*q) hm
    rw [mul] at hsm
    rw [mul_add, mul_one] at hmax
    have := Nat.factorial_pos n
    omega
  intro t ht
  rw [mul, fdig]
  have hbig : L + (n-1) ≤ n.factorial*q := by
    have hnq := Nat.self_le_factorial n
    have h1 := Nat.mul_le_mul_left q hnq
    rw [mul_comm q n.factorial] at h1
    have aux := Nat.mul_le_mul_right (n-1) hq0
    have ident : q * n = q * (n-1) + q := by
      rw [← Nat.mul_succ,show (n-1).succ=n by omega]
    omega
  let f := n.factorial*q - (n-1)
  have he : n.factorial*q = f+(n-1) := by dsimp [f]; omega
  conv_lhs => arg 2; arg 1; rw [he]
  rw [zeros n q f t (by omega) ht]
  simpa using hfresh f (by dsimp [f]; omega) t ht

/-- Exponent comparison at an arbitrary cutoff, keeping an entire
extra block of n places to absorb the exceptional m visited neighbors. -/
lemma scale (d m X : ℕ) (hd : 2 ≤ d)
    (hX : (4*d * (m+4*d+2+(4*d+1)^(4*d+1))).factorial ≤ X) :
    ∃ n L : ℕ, m ≤ n ∧ 0 < L ∧ (n+L).factorial ≤ X ∧
      ∀ y : ℕ, n^L ≤ y+m → X^(d-1) < y^d := by
  let r := 4*d
  let k := Nat.findGreatest (fun t => t.factorial ≤ X) X
  have hk : k.factorial ≤ X := by
    apply Nat.findGreatest_spec (P := fun t => t.factorial ≤ X) (m := 0)
    · omega
    · have := Nat.factorial_pos (4*d * (m+4*d+2+(4*d+1)^(4*d+1)))
      simpa using (show 1 ≤ X by omega)
  have hk' : X < (k+1).factorial := by
    by_contra! h
    have hle : k+1 ≤ k := Nat.le_findGreatest (Nat.self_le_factorial _ |>.trans h) h
    omega
  have hr : 8 ≤ r := by dsimp [r]; omega
  let n := k / r
  have hn : m+r+2+(r+1)^(r+1) ≤ n := by
    rw [show n = k / r by rfl, Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact Nat.le_findGreatest ((Nat.self_le_factorial _).trans hX) hX
  have hnk : r*n ≤ k := Nat.mul_div_le k r
  have hkn : k+1 ≤ (r+1)*n := by
    have := Nat.mod_add_div k r
    have := Nat.mod_lt k (by omega : 0 < r)
    rw [add_mul, one_mul]
    dsimp [n] at *
    omega
  let L := k-n
  have hL : (r-1)*n ≤ L := by
    rw [Nat.sub_mul,one_mul]
    dsimp [L]
    omega
  have hn2 : 2 ≤ n := by omega
  have hLpos : 0 < L := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hL
  refine ⟨n,L,by omega,hLpos,?_,?_⟩
  · rw [show n+L=k by dsimp [L]; have := Nat.le_mul_of_pos_left n (by omega : 0 < r); omega]
    exact hk
  intro y hy
  have hgap : n^((r-2)*n) ≤ y := by
    have ha : n^((r-2)*n) * n ≤ n^L := by
      rw [← pow_succ]
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.sub_mul, one_mul] at hL
      rw [Nat.sub_mul]
      omega
    have hb : 1 ≤ (r-2)*n := Nat.mul_pos (by omega) (by omega)
    have hc : n ≤ n^((r-2)*n) := by
      simpa using Nat.pow_le_pow_right (n := n) (by omega) hb
    have hn0 := Nat.mul_le_mul_left (n^((r-2)*n)) hn2
    rw [mul_two] at hn0
    omega
  have upper : X ≤ n^((r+2)*n) := by
    calc
      X ≤ (k+1).factorial := hk'.le
      _ ≤ ((r+1)*n).factorial := Nat.factorial_le hkn
      _ ≤ ((r+1)*n)^((r+1)*n) := Nat.factorial_le_pow _
      _ = ((r+1)^(r+1))^n * n^((r+1)*n) := by rw [mul_pow,pow_mul (r+1)]
      _ ≤ n^n * n^((r+1)*n) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = n^((r+2)*n) := by rw [← pow_add]; congr 1; ring
  have exp : (r+2)*n*(d-1) < (r-2)*n*d := by
    have hr' : r = 4*d := rfl
    have hd' : 1 ≤ d := by omega
    have hr'' : 2 ≤ r := by omega
    zify [hd',hr'']
    rw [hr']
    push_cast
    nlinarith
  calc
    _ ≤ (n^((r+2)*n))^(d-1) := Nat.pow_le_pow_left upper _
    _ < (n^((r-2)*n))^d := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right hn2 exp
    _ ≤ y^d := Nat.pow_le_pow_left hgap _

/-- A power saving in the number of omitted values at unbounded cutoffs. -/
def H1 : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∀ B : ℕ, ∃ X > B,
    ((range X).filter (fun x => 0 < x ∧ ¬ ∃ i ≥ 1, a i = x)).card ^ d ≤ X ^ (d - 1)

/-- A missed vertex has at most m visited neighbors. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (¬ ∃ i ≥ 1, a i = m) →
    ∀ V : Finset ℕ, (∀ x ∈ V, (∃ i ≥ 1, a i = x) ∧ Good (x*m)) → V.card ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a266118_R1.H3 := by
  rintro ⟨d,hd,hits⟩ step m hm
  by_contra miss
  change 0 < m at hm
  obtain ⟨X,hX,hfew⟩ := hits (4*d * (m+4*d+2+(4*d+1)^(4*d+1))).factorial
  obtain ⟨n,L,hn,hL,hbound,hs⟩ := scale d m X hd hX.le
  let gaps := (range X).filter (fun x => 0 < x ∧ ¬ ∃ i ≥ 1, a i = x)
  obtain ⟨U,hU,good⟩ := many m n L hm hn hL
  have left : (U \ gaps).card ≤ m := by
    apply step m hm miss
    intro x hx
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    obtain ⟨hp,hlt,hgood⟩ := good x hx
    exact ⟨by
      by_contra h
      exact hout (mem_filter.mpr ⟨mem_range.mpr (hlt.trans_le hbound), hp,h⟩), hgood⟩
  have := card_le_card_sdiff_add_card (s := U) (t := gaps)
  exact (hs gaps.card (by omega)).not_ge hfew

end
end OMA.R_oeis_a266118_R1_H3_R2
