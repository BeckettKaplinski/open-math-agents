import OMAStatements.S_oeis_a064114

-- Reduction oeis-a064114.R3 of A064114
-- Credit: @para1lel
-- Source: Amiram Eldar's conjecture, https://oeis.org/A064114.
-- Based on @jatin6's R1 and @yantisj2's R2 in this repository (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/70854
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/118068
-- The final two-factor identity was used in @yantisj2's low-excess search
-- notes of 2026-11-29. Here it is proved in Lean for arbitrary excess.

/-!
Take the two largest whole prime-power factors x < y of a least
counterexample and put n = cxy, A = σ*(c), D = 2c-A, e = σ*(n)-2n.
The proper unitary cofactors are deficient. In particular D > 0 and
  0 < Dx-A < Dy-A,     (Dx-A)(Dy-A) = 2cA-De.
Thus for a fixed c we need only consider positive multiples e of
gcd(A,2c) below 2cA/D, then small divisors f of 2cA-De. The two
prime powers are recovered from e,f by division.

All four residual tests use only the subset sums of unitary divisors of
the smaller c. The four ranges track which multipliers among 1,x,y,xy
can occur in a representation of e.
-/

namespace OMA.R_oeis_a064114_R3

open OMA.S_oeis_a064114 Finset

def H1 : Prop := ∀ c e f : ℕ,
  let A := usigma c
  let D := 2*c - A
  let B := 2*c*A - D*e
  let x := (A+f)/D
  let y := (A+B/f)/D
  (1 < c ∧ 0 < D ∧ 0 < e ∧ D*e < 2*c*A ∧ A.gcd (2*c) ∣ e ∧
  0 < f ∧ f ∣ B ∧ f^2 < B ∧ D ∣ A+f ∧ D ∣ A+B/f ∧
  IsPrimePow x ∧ IsPrimePow y ∧ x < y ∧ x.Coprime c ∧ y.Coprime (x*c) ∧
  (∀ d ∈ unitaryDivisors c, IsPrimePow d → d < x) ∧ ¬10 ∣ y*(x*c) ∧ e < 2*(x*c)) →
  e < x → ∃ s ⊆ unitaryDivisors c, ∑ i ∈ s, i = e

def H2 : Prop := ∀ c e f : ℕ,
  let A := usigma c
  let D := 2*c - A
  let B := 2*c*A - D*e
  let x := (A+f)/D
  let y := (A+B/f)/D
  (1 < c ∧ 0 < D ∧ 0 < e ∧ D*e < 2*c*A ∧ A.gcd (2*c) ∣ e ∧
  0 < f ∧ f ∣ B ∧ f^2 < B ∧ D ∣ A+f ∧ D ∣ A+B/f ∧
  IsPrimePow x ∧ IsPrimePow y ∧ x < y ∧ x.Coprime c ∧ y.Coprime (x*c) ∧
  (∀ d ∈ unitaryDivisors c, IsPrimePow d → d < x) ∧ ¬10 ∣ y*(x*c) ∧ e < 2*(x*c)) →
  x ≤ e → e < y → ∃ s ⊆ unitaryDivisors c, ∃ t ⊆ unitaryDivisors c,
    (∑ i ∈ s, i) + x*(∑ i ∈ t, i) = e

def H3 : Prop := ∀ c e f : ℕ,
  let A := usigma c
  let D := 2*c - A
  let B := 2*c*A - D*e
  let x := (A+f)/D
  let y := (A+B/f)/D
  (1 < c ∧ 0 < D ∧ 0 < e ∧ D*e < 2*c*A ∧ A.gcd (2*c) ∣ e ∧
  0 < f ∧ f ∣ B ∧ f^2 < B ∧ D ∣ A+f ∧ D ∣ A+B/f ∧
  IsPrimePow x ∧ IsPrimePow y ∧ x < y ∧ x.Coprime c ∧ y.Coprime (x*c) ∧
  (∀ d ∈ unitaryDivisors c, IsPrimePow d → d < x) ∧ ¬10 ∣ y*(x*c) ∧ e < 2*(x*c)) →
  y ≤ e → e < x*y → ∃ s ⊆ unitaryDivisors c, ∃ t ⊆ unitaryDivisors c,
    ∃ u ⊆ unitaryDivisors c, (∑ i ∈ s, i) + x*(∑ i ∈ t, i) + y*(∑ i ∈ u, i) = e

def H4 : Prop := ∀ c e f : ℕ,
  let A := usigma c
  let D := 2*c - A
  let B := 2*c*A - D*e
  let x := (A+f)/D
  let y := (A+B/f)/D
  (1 < c ∧ 0 < D ∧ 0 < e ∧ D*e < 2*c*A ∧ A.gcd (2*c) ∣ e ∧
  0 < f ∧ f ∣ B ∧ f^2 < B ∧ D ∣ A+f ∧ D ∣ A+B/f ∧
  IsPrimePow x ∧ IsPrimePow y ∧ x < y ∧ x.Coprime c ∧ y.Coprime (x*c) ∧
  (∀ d ∈ unitaryDivisors c, IsPrimePow d → d < x) ∧ ¬10 ∣ y*(x*c) ∧ e < 2*(x*c)) →
  x*y ≤ e → ∃ s ⊆ unitaryDivisors c, ∃ t ⊆ unitaryDivisors c,
    ∃ u ⊆ unitaryDivisors c, ∃ v ⊆ unitaryDivisors c,
      (∑ i ∈ s, i) + x*(∑ i ∈ t, i) + y*((∑ i ∈ u, i) + x*(∑ i ∈ v, i)) = e

section

-- Abbreviations for the arithmetic shared by the four explicit tests.
private def blocks (c e f : ℕ) : ℕ × ℕ :=
  let A := usigma c
  let D := 2*c - A
  let B := 2*c*A - D*e
  ((A+f)/D, (A+B/f)/D)

private def candidate (c e f : ℕ) : Prop :=
  let A := usigma c
  let D := 2*c - A
  let B := 2*c*A - D*e
  let x := (blocks c e f).1
  let y := (blocks c e f).2
  1 < c ∧ 0 < D ∧ 0 < e ∧ D*e < 2*c*A ∧ A.gcd (2*c) ∣ e ∧
  0 < f ∧ f ∣ B ∧ f^2 < B ∧ D ∣ A+f ∧ D ∣ A+B/f ∧
  IsPrimePow x ∧ IsPrimePow y ∧ x < y ∧ x.Coprime c ∧ y.Coprime (x*c) ∧
  (∀ d ∈ unitaryDivisors c, IsPrimePow d → d < x) ∧ ¬10 ∣ y*(x*c) ∧ e < 2*(x*c)

-- The following subset lifting lemmas are by @jatin6 (A064114.R1).
lemma lift_subset {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (cop : m.Coprime k)
    (h : IsUnitaryPseudoperfect m) : IsUnitaryPseudoperfect (m*k) := by
  obtain ⟨s,sub,total⟩ := h
  refine ⟨s.image (fun d => d*k), ?_, ?_⟩
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ud,less⟩ := Finset.mem_filter.mp (sub hd)
    obtain ⟨dv,cd⟩ := Finset.mem_filter.mp ud
    have div := Nat.dvd_of_mem_divisors dv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_right div _,
      (Nat.mul_pos hm hk).ne'⟩, ?_⟩, Nat.mul_lt_mul_of_pos_right less hk⟩
    rw [Nat.mul_div_mul_right _ _ hk]
    exact cd.mul_left (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd div) cop.symm)
  · rw [Finset.sum_image (fun _ _ _ _ hxy => Nat.mul_right_cancel hk hxy),
      ← Finset.sum_mul, total]

lemma unitary_lift {n d : ℕ} (hn : 0 < n) (hd : d ∈ unitaryDivisors n)
    (hs : IsUnitaryPseudoperfect d) : IsUnitaryPseudoperfect n := by
  obtain ⟨mem,cop⟩ := Finset.mem_filter.mp hd
  have dv := Nat.dvd_of_mem_divisors mem
  have mul := Nat.mul_div_cancel' dv
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dv hn
  have kpos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn dv) dpos
  exact mul ▸ lift_subset dpos kpos cop hs


-- The unitary expansion and excess lemmas are by @yantisj2 (A064114.R2).
lemma mem_unitary {d n : ℕ} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ ∃ b, d * b = n ∧ d.Coprime b := by
  constructor
  · intro hd
    obtain ⟨hv, hc⟩ := Finset.mem_filter.mp hd
    exact ⟨n / d, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv), hc⟩
  · rintro ⟨b, rfl, hc⟩
    have hd : d ≠ 0 := by rintro rfl; simp at hn
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hn.ne'⟩,
      by simpa [hd] using hc⟩

lemma unitary_expand {p a m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : ¬ p ∣ m) :
    unitaryDivisors (p^a*m) =
      unitaryDivisors m ∪ (unitaryDivisors m).image (fun d => p^a*d) := by
  let q := p^a
  have hq : 0 < q := pow_pos hp.pos _
  have cop : m.Coprime q := hp.coprime_pow_of_not_dvd hpm
  have hn : 0 < q*m := Nat.mul_pos hq hm
  have strip : ∀ {x y : ℕ}, x*y = q*m → ¬ p ∣ x → ∃ k, x*k = m ∧ y = q*k := by
    intro x y hxy hpx
    have hx : x ∣ m := (hp.coprime_pow_of_not_dvd hpx).dvd_of_dvd_mul_left
      (hxy ▸ dvd_mul_right x y)
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, hk.symm, ?_⟩
    have hpos : 0 < x*y := hxy ▸ hn
    have hxpos : 0 < x := Nat.pos_of_mul_pos_right hpos
    apply Nat.eq_of_mul_eq_mul_left hxpos
    rw [hxy, hk]; ring
  ext d
  rw [mem_unitary hn, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨b, hdb, hc⟩
    by_cases hpd : p ∣ d
    · have hpb : ¬ p ∣ b := fun h => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      obtain ⟨k, hk, heq⟩ := strip (mul_comm b d ▸ hdb) hpb
      exact Or.inr ⟨k, (mem_unitary hm).mpr ⟨b, mul_comm k b ▸ hk,
        hc.of_dvd_left (heq ▸ dvd_mul_left k q)⟩, heq.symm⟩
    · obtain ⟨k, hk, heq⟩ := strip hdb hpd
      exact Or.inl ((mem_unitary hm).mpr ⟨k, hk, hc.of_dvd_right (heq ▸ dvd_mul_left k q)⟩)
  · rintro (hd | ⟨x, hx, rfl⟩)
    · obtain ⟨k, hk, hc⟩ := (mem_unitary hm).mp hd
      exact ⟨q*k, by rw [← hk]; ring,
        (cop.of_dvd_left (hk ▸ dvd_mul_right d k)).mul_right hc⟩
    · obtain ⟨k, hk, hc⟩ := (mem_unitary hm).mp hx
      exact ⟨k, by rw [← hk]; ring,
        (cop.symm.of_dvd_right (hk ▸ dvd_mul_left k x)).mul_left hc⟩

lemma disjoint_parts {m p a : ℕ} (ha : 0 < a) (hpm : ¬ p ∣ m)
    {s t : Finset ℕ} (hs : s ⊆ unitaryDivisors m) :
    Disjoint s (t.image (fun d => p^a*d)) := by
  apply Finset.disjoint_left.mpr
  intro d hd himg
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp himg
  exact hpm ((dvd_pow_self p ha.ne').trans ((dvd_mul_right _ _).trans
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (hs hd)).1)))

lemma sum_scaled {q : ℕ} (hq : 0 < q) (t : Finset ℕ) :
    (∑ d ∈ t.image (fun x => q*x), d) = q * ∑ d ∈ t, d := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hq h

lemma sum_parts {m p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m)
    (hpm : ¬ p ∣ m) : usigma (p^a*m) = usigma m + p^a * usigma m := by
  unfold usigma
  rw [unitary_expand hp hm hpm, Finset.sum_union (disjoint_parts ha hpm (fun _ h => h)),
    sum_scaled (pow_pos hp.pos _)]

lemma self_mem {m : ℕ} (hm : 0 < m) : m ∈ unitaryDivisors m :=
  (mem_unitary hm).mpr ⟨1, by simp, by simp⟩

lemma pseudo_of_excess {n e : ℕ} (hn : 0 < n) (he : e < n)
    (hab : usigma n = 2*n + e) {s : Finset ℕ}
    (hs : s ⊆ unitaryDivisors n) (hse : ∑ d ∈ s, d = e) :
    IsUnitaryPseudoperfect n := by
  let u := (unitaryDivisors n).erase n
  have hsu : s ⊆ u := by
    intro d hd
    have hle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    change d ≤ ∑ x ∈ s, x at hle
    exact Finset.mem_erase.mpr ⟨by omega, hs hd⟩
  refine ⟨u \ s, ?_, ?_⟩
  · intro d hd
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hd).1
    have hle := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hmem).1)
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  · have h1 := Finset.sum_erase_add (unitaryDivisors n) id (self_mem hn)
    have h2 := Finset.sum_sdiff hsu (f := id)
    change (∑ d ∈ u, d) + n = usigma n at h1
    change (∑ d ∈ u \ s, d) + (∑ d ∈ s, d) = ∑ d ∈ u, d at h2
    omega

/-- The largest prime power taken with its entire exponent. -/
private lemma peel {n : ℕ} (hn : 1 < n) :
    ∃ q m : ℕ, IsPrimePow q ∧ 0 < m ∧ q.Coprime m ∧ n = q*m ∧
      ∀ d ∈ unitaryDivisors m, IsPrimePow d → d < q := by
  classical
  let s := (unitaryDivisors n).filter IsPrimePow
  have hn' : 0 < n := by omega
  have hne : s.Nonempty := by
    unfold s
    induction n using Nat.recOnPrimePow with
    | zero => omega
    | one => omega
    | prime_pow_mul m p a hp hpm ha _ =>
      have hc := (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
      exact ⟨p^a, mem_filter.mpr ⟨(mem_unitary hn').mpr ⟨m,rfl,hc⟩,
        (isPrimePow_nat_iff _).mpr ⟨p,a,hp,ha,rfl⟩⟩⟩
  let q := s.max' hne
  obtain ⟨hqu,hq⟩ := mem_filter.mp (max'_mem s hne)
  obtain ⟨m, he, hc⟩ := (mem_unitary hn').mp hqu
  change q*m = n at he
  change q.Coprime m at hc
  have hm : 0 < m := Nat.pos_of_mul_pos_left (he.symm ▸ hn' : 0 < q*m)
  refine ⟨q,m,hq,hm,hc,he.symm,?_⟩
  intro d hd hpp
  obtain ⟨k,hk,hdk⟩ := (mem_unitary hm).mp hd
  have hdm : d ∣ m := ⟨k,hk.symm⟩
  have hdq : d.Coprime q := hc.symm.of_dvd_left hdm
  have hdn : d ∈ unitaryDivisors n :=
    (mem_unitary hn').mpr ⟨k*q, by rw [← mul_assoc, hk, mul_comm, he], hdk.mul_right hdq⟩
  have hle : d ≤ q := le_max' s d (mem_filter.mpr ⟨hdn,hpp⟩)
  exact lt_of_le_of_ne hle fun h =>
    hpp.one_lt.ne ((hdq.eq_one_of_dvd (by rw [h])).symm)

private lemma ppSum {q m : ℕ} (hq : IsPrimePow q) (hm : 0 < m) (hc : q.Coprime m) :
    usigma (q*m) = usigma m + q*usigma m := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  exact sum_parts hp ha hm (hp.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_pow_self p ha.ne')))

private lemma ppMerge {q m : ℕ} (hq : IsPrimePow q) (hm : 0 < m) (hc : q.Coprime m)
    {s t : Finset ℕ} (hs : s ⊆ unitaryDivisors m) (ht : t ⊆ unitaryDivisors m) :
    ∃ u ⊆ unitaryDivisors (q*m), ∑ d ∈ u, d = (∑ d ∈ s, d) + q * ∑ d ∈ t, d := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  have hpm := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_pow_self p ha.ne'))
  refine ⟨s ∪ t.image (fun d => p^a*d), ?_, ?_⟩
  · rw [unitary_expand hp hm hpm]
    exact Finset.union_subset_union hs (Finset.image_subset_image ht)
  · rw [Finset.sum_union (disjoint_parts ha hpm hs), sum_scaled (pow_pos hp.pos _)]

private lemma pairCertificate {c x y A e : ℕ} (hc : 1 < c) (hx : IsPrimePow x)
    (hy : IsPrimePow y) (hxy : x < y) (hxc : x.Coprime c) (hyc : y.Coprime (x*c))
    (hsmall : ∀ d ∈ unitaryDivisors c, IsPrimePow d → d < x) (hten : ¬10 ∣ y*(x*c))
    (hA : A = usigma c) (hd : A < 2*c) (hdx : A + x*A < 2*(x*c))
    (he : 0 < e) (heq : A + x*A + y*(A+x*A) = 2*(y*(x*c)) + e) :
    ∃ f : ℕ, candidate c e f ∧ blocks c e f = (x,y) := by
  let D := 2*c-A
  have hD : 0 < D := Nat.sub_pos_of_lt hd
  have ha : A+D = 2*c := by unfold D; omega
  have hx' : A < D*x := by linarith only [hdx, congrArg (fun z => z*x) ha]
  have hy' := Nat.mul_lt_mul_of_pos_left hxy hD
  let f := D*x-A
  let g := D*y-A
  have hf : 0 < f := Nat.sub_pos_of_lt hx'
  have hfg : f < g := by unfold f g; omega
  have fx : A+f = D*x := by unfold f; omega
  have gy : A+g = D*y := by unfold g; omega
  have hpair : f*g + D*e = 2*c*A := by
    linarith only [congrArg (fun z => z*g) fx, congrArg (fun z => z*(D*x)) gy,
      congrArg (fun z => z*A) gy, congrArg (fun z => z*D) heq,
      congrArg (fun z => z*A) ha, congrArg (fun z => z*(D*x*y)) ha]
  let B := 2*c*A-D*e
  have hb : B = f*g := Nat.sub_eq_of_eq_add hpair.symm
  have hg : B/f = g := by rw [hb]; exact Nat.mul_div_cancel_left _ hf
  have hblocks : blocks c e f = (x,y) := by
    unfold blocks
    rw [← hA]
    change ((A+f)/D, (A+B/f)/D) = (x,y)
    rw [hg, fx, gy, Nat.mul_div_cancel_left _ hD, Nat.mul_div_cancel_left _ hD]
  have hdiv : A.gcd (2*c) ∣ e := by
    have hu := Nat.gcd_dvd_left A (2*c)
    have hv := Nat.gcd_dvd_right A (2*c)
    have hz : A.gcd (2*c) ∣ 2*(y*(x*c)) := by
      rw [show 2*(y*(x*c)) = (2*c)*(x*y) by ring]
      exact dvd_mul_of_dvd_left hv _
    apply (Nat.dvd_add_right hz).mp
    rw [← heq]
    have hp := dvd_add hu (dvd_mul_of_dvd_right hu x)
    exact dvd_add hp (dvd_mul_of_dvd_right hp y)
  have hl : e < 2*(x*c) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hdx (by have := hy.one_lt; omega : 0 < y)
    linarith only [hmul, hdx, heq]
  refine ⟨f, ?_, hblocks⟩
  unfold candidate
  rw [hblocks, ← hA]
  have hp := Nat.mul_pos hf (hf.trans hfg)
  have hde : D*e < 2*c*A := by omega
  refine ⟨hc,hD,he,hde,hdiv,hf,?_,?_,⟨x,fx⟩,?_,hx,hy,hxy,hxc,hyc,hsmall,hten,hl⟩
  · change f ∣ B
    rw [hb]
    exact dvd_mul_right _ _
  · change f^2 < B
    rw [hb, sq]
    exact Nat.mul_lt_mul_of_pos_left hfg hf
  · change D ∣ A+B/f
    rw [hg]
    exact ⟨y,gy⟩

private lemma useWitness (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {c x y e f : ℕ} (hv : candidate c e f) (hb : blocks c e f = (x,y))
    (hc : 0 < c) (hx : IsPrimePow x) (hy : IsPrimePow y)
    (hxc : x.Coprime c) (hyc : y.Coprime (x*c))
    (he : usigma (y*(x*c)) = 2*(y*(x*c)) + e) :
    IsUnitaryPseudoperfect (y*(x*c)) := by
  have ex : (usigma c+f)/(2*c-usigma c) = x := congrArg Prod.fst hb
  have ey : (usigma c+(2*c*usigma c-(2*c-usigma c)*e)/f)/(2*c-usigma c) = y :=
    congrArg Prod.snd hb
  have wit : ∃ s ⊆ unitaryDivisors c, ∃ t ⊆ unitaryDivisors c,
      ∃ u ⊆ unitaryDivisors c, ∃ v ⊆ unitaryDivisors c,
      (∑ i ∈ s, i) + x*(∑ i ∈ t, i) + y*((∑ i ∈ u, i) + x*(∑ i ∈ v, i)) = e := by
    by_cases lx : e < x
    · have h := h1 c e f hv
      rw [ex] at h
      obtain ⟨s,hs,he'⟩ := h lx
      exact ⟨s,hs,∅,empty_subset _,∅,empty_subset _,∅,empty_subset _,by simpa using he'⟩
    by_cases ly : e < y
    · have h := h2 c e f hv
      rw [ex, ey] at h
      obtain ⟨s,hs,t,ht,he'⟩ := h (not_lt.mp lx) ly
      exact ⟨s,hs,t,ht,∅,empty_subset _,∅,empty_subset _,by simpa using he'⟩
    by_cases lxy : e < x*y
    · have h := h3 c e f hv
      rw [ex, ey] at h
      obtain ⟨s,hs,t,ht,u,hu,he'⟩ := h (not_lt.mp ly) lxy
      exact ⟨s,hs,t,ht,u,hu,∅,empty_subset _,by simpa using he'⟩
    have h := h4 c e f hv
    rw [ex, ey] at h
    exact h (not_lt.mp lxy)
  obtain ⟨s,hs,t,ht,u,hu,v,hv',heq⟩ := wit
  have hpos : 0 < x*c := Nat.mul_pos (by have := hx.one_lt; omega) hc
  obtain ⟨U,hU,hU'⟩ := ppMerge hx hc hxc hs ht
  obtain ⟨V,hV,hV'⟩ := ppMerge hx hc hxc hu hv'
  obtain ⟨W,hW,hW'⟩ := ppMerge hy hpos hyc hU hV
  have hl : e < 2*(x*c) := by
    unfold candidate at hv
    rw [hb] at hv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩ := hv
    exact hl
  apply pseudo_of_excess (Nat.mul_pos (by have := hy.one_lt; omega) hpos)
    (hl.trans_le (Nat.mul_le_mul_right _ hy.one_lt)) he hW
  rw [hW',hU',hV',heq]

private lemma primitiveCase (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n : ℕ} (hn : 0 < n) (hab : 2*n < usigma n) (hten : ¬10 ∣ n)
    (prim : ∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) :
    IsUnitaryPseudoperfect n := by
  have h1u : usigma 1 = 1 := by decide
  have hn1 : 1 < n := by
    by_contra! h
    rw [show n = 1 by omega, h1u] at hab
    omega
  obtain ⟨y,m,hy,hm,hyc,rfl,hymax⟩ := peel hn1
  have hy1 := hy.one_lt
  have hm1 : 1 < m := by
    by_contra! h
    rw [ppSum hy hm hyc, show m = 1 by omega, h1u] at hab
    omega
  obtain ⟨x,c,hx,hc,hxc,rfl,hsmall⟩ := peel hm1
  have hx1 := hx.one_lt
  have hxy : x < y := hymax x ((mem_unitary hm).mpr ⟨c,rfl,hxc⟩) hx
  have hsum : usigma (y*(x*c)) =
      usigma c + x*usigma c + y*(usigma c + x*usigma c) := by
    rw [ppSum hy hm hyc, ppSum hx hc hxc]
  have hc1 : 1 < c := by
    by_contra! h
    rw [hsum, show c = 1 by omega, h1u] at hab
    have hy3 : 3 ≤ y := by omega
    nlinarith only [hab,hx1,hy3]
  have hlt : x*c < y*(x*c) := by
    simpa using Nat.mul_lt_mul_of_pos_right hy1 hm
  have hlt' : c < x*c := by simpa using Nat.mul_lt_mul_of_pos_right hx1 hc
  have hd : usigma c < 2*c := by
    apply prim c _ (hlt'.trans hlt)
    exact (mem_unitary hn).mpr ⟨y*x, by ring,
      (Nat.coprime_mul_iff_right.mp hyc).2.symm.mul_right hxc.symm⟩
  have hdx : usigma c + x*usigma c < 2*(x*c) := by
    rw [← ppSum hx hc hxc]
    apply prim _ _ hlt
    exact (mem_unitary hn).mpr ⟨y,mul_comm _ _,hyc.symm⟩
  let e := usigma (y*(x*c))-2*(y*(x*c))
  have he : 0 < e := Nat.sub_pos_of_lt hab
  have heq : usigma (y*(x*c)) = 2*(y*(x*c)) + e := by unfold e; omega
  obtain ⟨f,hv,hb⟩ := pairCertificate hc1 hx hy hxy hxc hyc hsmall hten rfl hd hdx he
    (hsum.symm.trans heq)
  exact useWitness h1 h2 h3 h4 hv hb hc hx hy hxc hyc heq

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a064114.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨hn,abund,absent⟩
    by_contra hten
    apply absent
    apply primitiveCase h1 h2 h3 h4 hn abund hten
    intro d hd lt
    have dv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have pos := Nat.pos_of_dvd_of_pos dv hn
    have no : ¬IsUnitaryPseudoperfect d := fun hs => absent (unitary_lift hn hd hs)
    by_contra! ge
    rcases Nat.eq_or_lt_of_le ge with eq | gt
    · exact no (pseudo_of_excess (e:=0) pos pos (by omega) (s:=∅) (by simp) (by simp))
    · exact hten (dvd_trans (ih d lt ⟨pos,gt,no⟩) dv)

end OMA.R_oeis_a064114_R3
