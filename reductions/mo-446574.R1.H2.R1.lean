import OMAReductions.R_mo_446574_R1

-- Reduction mo-446574.R1.H2.R1 of step mo-446574.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_446574_R1_H2_R1

theorem embed {m N : ℕ} (hn : 0 < N) (hm : m ∣ N) :
    ∃ f : ZMod m →+ ZMod N, Function.Injective f := by
  obtain ⟨q, hq⟩ := hm
  have hq0 : (q : ℤ) ≠ 0 := by
    have : q ≠ 0 := by rintro rfl; simp [hq] at hn
    exact_mod_cast this
  let g : ℤ →+ ZMod N :=
    { toFun := fun z => ((z * q : ℤ) : ZMod N)
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul] }
  have gz (z : ℤ) : g z = 0 ↔ (z : ZMod m) = 0 := by
    change ((z * q : ℤ) : ZMod N) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      hq, Nat.cast_mul, mul_dvd_mul_iff_right hq0]
  have hg : g m = 0 := (gz m).mpr (by simp)
  exact ⟨ZMod.lift m ⟨g, hg⟩, (ZMod.lift_injective m (f := ⟨g,hg⟩)).mpr fun z hz => (gz z).mp hz⟩

/-- Count (a,y) with a+f(y) in A, first by y and then by a. -/
theorem denseTranslate {m N : ℕ} [NeZero m] [NeZero N]
    (f : ZMod m →+ ZMod N) (A : Finset (ZMod N)) (δ : ℝ)
    (ha : δ * N < (A.card : ℝ)) :
    ∃ a : ZMod N, δ * m <
      ((Finset.univ.filter fun y : ZMod m => a + f y ∈ A).card : ℝ) := by
  classical
  have col (y : ZMod m) :
      (∑ a : ZMod N, if a + f y ∈ A then (1 : ℝ) else 0) = A.card := by
    calc
      _ = ∑ a : ZMod N, if a ∈ A then (1 : ℝ) else 0 :=
        Fintype.sum_equiv (Equiv.addRight (f y)) _ _ (by intro a; rfl)
      _ = _ := by rw [Finset.sum_boole]; simp
  by_contra! h
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  simp_rw [Finset.natCast_card_filter] at hb
  rw [Finset.sum_comm] at hb
  simp_rw [col] at hb
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hb
  have hpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  exact (not_lt.mpr hb) (by
    calc
      _ = (m : ℝ) * (δ * N) := by ring
      _ < _ := mul_lt_mul_of_pos_left ha hpos)

theorem transfer {m N k : ℕ} (hn : 0 < N) (hm : m ∣ N) (δ : ℝ)
    (h : ∀ S : Finset (ZMod m), δ * m < (S.card : ℝ) →
      ∃ x d : ZMod m, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod m) * d ∈ S)
    (A : Finset (ZMod N)) (ha : δ * N < (A.card : ℝ)) :
    ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod N) * d ∈ A := by
  let _ : NeZero N := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm hn).ne'⟩
  obtain ⟨f, hf⟩ := embed hn hm
  obtain ⟨a, hab⟩ := denseTranslate f A δ ha
  obtain ⟨x,d,hd,hx⟩ := h _ hab
  refine ⟨a + f x, f d, fun he => hd (hf (he.trans (map_zero f).symm)), ?_⟩
  intro j hj
  have ht := (Finset.mem_filter.mp (hx j hj)).2
  rw [map_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, ← add_assoc] at ht
  exact ht

theorem band {N : ℕ} {X Y : ℝ} (hx : 1 ≤ X) (h : X < N)
    (hs : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℝ) ≤ Y) :
    ∃ m : ℕ, m ∣ N ∧ X < (m : ℝ) ∧ (m : ℝ) ≤ X * Y := by
  classical
  have ex : ∃ m : ℕ, m ∣ N ∧ X < (m : ℝ) := ⟨N, dvd_refl _, h⟩
  let m := Nat.find ex
  obtain ⟨hm, hl⟩ : m ∣ N ∧ X < (m : ℝ) := Nat.find_spec ex
  have hm1 : 1 < m := by exact_mod_cast hx.trans_lt hl
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1.ne'
  have hpY := hs p hp (hpm.trans hm)
  obtain ⟨d,hd⟩ := hpm
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq p hd.symm) (by omega : 0 < m)
  have hdm : d < m := by
    simpa only [one_mul, ← hd] using Nat.mul_lt_mul_of_pos_right hp.one_lt hd0
  have hdX : (d : ℝ) ≤ X := by
    by_contra! hg
    exact Nat.find_min ex hdm ⟨dvd_trans (dvd_of_mul_left_eq p hd.symm) hm, hg⟩
  refine ⟨m,hm,hl,?_⟩
  rw [hd, Nat.cast_mul, mul_comm]
  exact mul_le_mul hdX hpY (by positivity) (by linarith)

/-- The prime-modulus estimate. -/
def H1 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, 10 < K ∧ ∀ k : ℕ, K ≤ k →
    ∀ p : ℕ, p.Prime → (k : ℝ) ^ B < p → k < 10 * p →
      ∀ A : Finset (ZMod p), (1 - 10 / (k : ℝ)) * p < (A.card : ℝ) →
        ∃ x d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod p) * d ∈ A

/-- A single band of composite moduli is enough for each smoothness exponent B.
The lower endpoint C and the starting length can both depend on B. -/
def H2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, B ≤ C ∧ ∃ K : ℕ, 10 < K ∧ ∀ k : ℕ, K ≤ k →
    ∀ m : ℕ, ¬m.Prime → (k : ℝ) ^ C < m → (m : ℝ) ≤ (k : ℝ) ^ C * (k : ℝ) ^ B →
      (∀ p : ℕ, p.Prime → p ∣ m → k < 10 * p ∧ (p : ℝ) ≤ (k : ℝ) ^ B) →
      ∀ A : Finset (ZMod m), (1 - 10 / (k : ℝ)) * m < (A.card : ℝ) →
        ∃ x d : ZMod m, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod m) * d ∈ A

theorem main : H1 → H2 → OMA.R_mo_446574_R1.H2 := by
  rintro ⟨B,hB,K,hK,hprime⟩ hsmall
  obtain ⟨C,hBC,L,hL,hband⟩ := hsmall B hB
  have hC := hB.trans_le hBC
  refine ⟨C,hC,max K L,by omega,?_⟩
  intro k hk N hn hr A ha
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hx := Real.one_le_rpow hk1 hC.le
  have hn0 : 0 < N := by exact_mod_cast (zero_lt_one.trans_le hx).trans hn
  by_cases hl : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (k : ℝ) ^ B < p
  · obtain ⟨p,hp,hpn,hpl⟩ := hl
    exact transfer hn0 hpn _ (hprime k (by omega) p hp hpl (hr p hp hpn)) A ha
  push Not at hl
  obtain ⟨m,hm,hmx,hmy⟩ := band hx hn hl
  have comp : ¬m.Prime := fun hp =>
    (not_le.mpr hmx) ((hl m hp hm).trans (Real.rpow_le_rpow_of_exponent_le hk1 hBC))
  exact transfer hn0 hm _ (hband k (by omega) m comp hmx hmy
    (fun p hp hd => ⟨hr p hp (hd.trans hm), hl p hp (hd.trans hm)⟩)) A ha

end OMA.R_mo_446574_R1_H2_R1
