import OMAReductions.R_oeis_a047704_R1_H2_R2

/-!
# Dyadic norm-one rotations for A047704
Credit: exact auxiliary statement from @ksepehr's signed binary norm reduction,
building on @bear20252026's root formalization. Source: https://oeis.org/A047704.
This proof addresses H1 alone. The other arithmetic premise and the full
finiteness conjecture remain separate.

Lift a square root of -D and look for short vectors in the associated congruence
lattice. Their norms have bounded cofactors. On a fixed residue class the ratios
are dyadic, and the original congruences rule out finite orbits.
-/

namespace DyadicRotation

private lemma liftRoot (D : ℕ) (h : D % 8 = 7) (n : ℕ) :
    ∃ r t : ℤ, r % 2 = 1 ∧ r^2 + D = 8 * 2^n * t := by
  induction n with
  | zero =>
    refine ⟨1, (D:ℤ) / 8 + 1, rfl, ?_⟩
    have : (D:ℤ) % 8 = 7 := by omega
    norm_num
    omega
  | succ n ih =>
    obtain ⟨r,t,hr,ht⟩ := ih
    by_cases he : t % 2 = 0
    · refine ⟨r, t / 2, hr, ?_⟩
      have he' : t = 2 * (t / 2) := by omega
      rw [ht, pow_succ]
      linear_combination 8 * 2^n * he'
    · let u : ℤ := 2^n
      refine ⟨r + 4*u, (t+r+2*u)/2, by omega, ?_⟩
      have hu : t+r+2*u = 2*((t+r+2*u)/2) := by omega
      rw [pow_succ (2:ℤ) n]
      change (r+4*u)^2 + D = 8 * (u * 2) * ((t+r+2*u)/2)
      change r^2 + D = 8*u*t at ht
      linear_combination ht + 8*u*hu

-- The grid has (N+1)² points but only N² possible residues of x - ry.
private lemma smallPair (N : ℕ) (hN : 0 < N) (r : ℤ) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a^2 ≤ (N:ℤ)^2 ∧ b^2 ≤ (N:ℤ)^2 ∧
      (N:ℤ)^2 ∣ a - r*b := by
  let _ : NeZero (N^2) := ⟨by positivity⟩
  let f : Fin (N+1) × Fin (N+1) → ZMod (N^2) :=
    fun p => ((p.1.val:ℤ) - r*p.2.val : ℤ)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  have bound (u v : Fin (N+1)) : ((u.val:ℤ) - v.val)^2 ≤ (N:ℤ)^2 := by
    have h₁ : 0 ≤ (N:ℤ) - (u.val - (v.val:ℤ)) := by omega
    have h₂ : 0 ≤ (N:ℤ) + (u.val - (v.val:ℤ)) := by omega
    nlinarith [mul_nonneg h₁ h₂]
  refine ⟨(y.1.val:ℤ) - x.1.val, (y.2.val:ℤ) - x.2.val, ?_, bound _ _, bound _ _, ?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    push_cast at hc
    exact ⟨c, by linear_combination hc⟩

private lemma shortVector (D : ℕ) (h : D % 8 = 7) (n : ℕ) :
    ∃ a b r : ℤ, ∃ m : ℕ, 0 < m ∧ m ≤ D+1 ∧
      a^2 + (D:ℤ)*b^2 = (2^n : ℤ)^2*m ∧
      (2^n : ℤ)^2 ∣ a - r*b ∧ (2^n : ℤ)^2 ∣ r^2 + D := by
  obtain ⟨r,t,_,ht⟩ := liftRoot D h (n*2)
  obtain ⟨a,b,hab,ha,hb,hd⟩ := smallPair (2^n) (by positivity) r
  push_cast at ha hb hd
  have hr : (2^n : ℤ)^2 ∣ r^2 + D := by
    rw [ht, pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn : (2^n : ℤ)^2 ∣ a^2 + (D:ℤ)*b^2 := by
    rw [show a^2 + (D:ℤ)*b^2 = (a-r*b)*(a+r*b) + (r^2+D)*b^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hr _)
  obtain ⟨m,hm⟩ := hn
  have hD : (0:ℤ) < D := by omega
  have hp : 0 < (2^n : ℤ)^2 := by positivity
  have hmpos : 0 < m := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← hm]
    rcases hab with ha' | hb' <;> positivity
  have hmle : m ≤ (D:ℤ)+1 := by
    apply le_of_mul_le_mul_left _ hp
    rw [← hm]
    nlinarith [mul_le_mul_of_nonneg_left hb hD.le]
  exact ⟨a,b,r,m.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg hmpos.le, hm],hd,hr⟩


private def good (D : ℕ) (z : Circle) : Prop :=
  ∃ (k : ℕ) (a b : ℤ), (2:ℝ)^k * (z:ℂ).re = a ∧
    (2:ℝ)^k * (z:ℂ).im = Real.sqrt D * b

private def rotations (D : ℕ) : AddSubgroup (AddCircle (1:ℝ)) where
  carrier := {x | good D x.toCircle}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, AddCircle.toCircle_zero]
    exact ⟨0,1,0,by simp,by simp⟩
  neg_mem' := by
    intro x hx
    obtain ⟨i,a,b,ha,hb⟩ := hx
    rw [Set.mem_ofPred_eq, AddCircle.toCircle_neg, good, Circle.coe_inv_eq_conj]
    exact ⟨i,a,-b, by simpa using ha, by simpa using congrArg Neg.neg hb⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨i,a,b,ha,hb⟩ := hx
    obtain ⟨j,c,d,hc,hd⟩ := hy
    rw [Set.mem_ofPred_eq, AddCircle.toCircle_add, good, Circle.coe_mul]
    refine ⟨i+j, a*c - D*b*d, b*c + a*d, ?_, ?_⟩
    · rw [pow_add, Complex.mul_re, show (2:ℝ)^i * 2^j *
          ((x.toCircle:ℂ).re * (y.toCircle:ℂ).re - (x.toCircle:ℂ).im * (y.toCircle:ℂ).im) =
          (2^i * (x.toCircle:ℂ).re) * (2^j * (y.toCircle:ℂ).re) -
          (2^i * (x.toCircle:ℂ).im) * (2^j * (y.toCircle:ℂ).im) by ring, ha,hc,hb,hd]
      push_cast
      linear_combination -(b:ℝ)*d*Real.sq_sqrt (Nat.cast_nonneg D)
    · rw [pow_add, Complex.mul_im, show (2:ℝ)^i * 2^j *
          ((x.toCircle:ℂ).re * (y.toCircle:ℂ).im + (x.toCircle:ℂ).im * (y.toCircle:ℂ).re) =
          (2^i * (x.toCircle:ℂ).re) * (2^j * (y.toCircle:ℂ).im) +
          (2^i * (x.toCircle:ℂ).im) * (2^j * (y.toCircle:ℂ).re) by ring, ha,hc,hb,hd]
      push_cast
      ring

private lemma normalize {D m n : ℕ} {a b : ℤ} (hm : 0 < m)
    (hn : a^2 + (D:ℤ)*b^2 = (2^n : ℤ)^2*m) :
    ∃ z : Circle, (2:ℝ)^n * Real.sqrt m * (z:ℂ).re = a ∧
      (2:ℝ)^n * Real.sqrt m * (z:ℂ).im = Real.sqrt D * b := by
  let t := (2:ℝ)^n * Real.sqrt m
  have ht : t ≠ 0 := by unfold t; positivity
  have h : (a:ℝ)^2 + (D:ℝ)*(b:ℝ)^2 = (2^n : ℝ)^2*m := by exact_mod_cast hn
  refine ⟨⟨⟨(a:ℝ)/t, Real.sqrt D * b / t⟩,?_⟩,mul_div_cancel₀ _ ht,mul_div_cancel₀ _ ht⟩
  change (⟨(a:ℝ)/t, Real.sqrt D * b / t⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_apply]
  change (a:ℝ)/t * (a/t) + (Real.sqrt D*b/t)*(Real.sqrt D*b/t) = (1:ℝ)^2
  field_simp
  unfold t
  nlinarith only [h, congrArg (fun x : ℝ => x * (b:ℝ)^2) (Real.sq_sqrt (Nat.cast_nonneg D)),
    congrArg (fun x : ℝ => (2^n:ℝ)^2 * x) (Real.sq_sqrt (Nat.cast_nonneg m))]

private lemma infiniteColor {s : Set ℕ} (hs : s.Infinite) {β : Type} [Finite β]
    (f : ℕ → β) : ∃ t : Set ℕ, t.Infinite ∧ t ⊆ s ∧ ∀ i ∈ t, ∀ j ∈ t, f i = f j := by
  let _ := hs.to_subtype
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber (fun i : s => f i.val)
  refine ⟨_,(Set.infinite_coe_iff.mp hv).image Subtype.val_injective.injOn,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (show f x = v from hx).trans (show f y = v from hy).symm


-- With equal residues modulo m, the two coefficients of the conjugate
-- product are divisible by m. This cancels both square-root normalizers.
private lemma ratio {D m i j : ℕ} {a b c d : ℤ} {z w : Circle}
    (hm : 0 < m) (hn : a^2 + (D:ℤ)*b^2 = (2^i : ℤ)^2*m)
    (ha : (2:ℝ)^i * Real.sqrt m * (z:ℂ).re = a)
    (hb : (2:ℝ)^i * Real.sqrt m * (z:ℂ).im = Real.sqrt D * b)
    (hc : (2:ℝ)^j * Real.sqrt m * (w:ℂ).re = c)
    (hd : (2:ℝ)^j * Real.sqrt m * (w:ℂ).im = Real.sqrt D * d)
    (hac : (m:ℤ) ∣ c-a) (hbd : (m:ℤ) ∣ d-b) : good D (w * z⁻¹) := by
  obtain ⟨u,hu⟩ := hac
  obtain ⟨v,hv⟩ := hbd
  have he : c*a + (D:ℤ)*d*b = (m:ℤ)*((2^i:ℤ)^2 + u*a + D*v*b) := by
    linear_combination a*hu + (D:ℤ)*b*hv + hn
  have hf : d*a - c*b = (m:ℤ)*(v*a-u*b) := by
    linear_combination a*hv - b*hu
  let p := (2^i:ℤ)^2 + u*a + (D:ℤ)*v*b
  let q := v*a-u*b
  have he' : (c:ℝ)*a + (D:ℝ)*d*b = (m:ℝ)*p := by exact_mod_cast he
  have hf' : (d:ℝ)*a - (c:ℝ)*b = (m:ℝ)*q := by exact_mod_cast hf
  have hs := Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have ht := Real.sq_sqrt (Nat.cast_nonneg D : (0:ℝ) ≤ D)
  have hm' : (m:ℝ) ≠ 0 := by positivity
  unfold good
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  refine ⟨i+j,p,q,?_,?_⟩
  · rw [pow_add]
    apply mul_left_cancel₀ hm'
    calc
      _ = (2^j * Real.sqrt m * (w:ℂ).re) * (2^i * Real.sqrt m * (z:ℂ).re) +
          (2^j * Real.sqrt m * (w:ℂ).im) * (2^i * Real.sqrt m * (z:ℂ).im) := by
        nth_rw 1 [← hs]
        ring
      _ = _ := by
        rw [hc,ha,hd,hb]
        linear_combination he' + (d:ℝ)*b*ht
  · rw [pow_add]
    apply mul_left_cancel₀ hm'
    calc
      _ = (2^j * Real.sqrt m * (w:ℂ).im) * (2^i * Real.sqrt m * (z:ℂ).re) -
          (2^j * Real.sqrt m * (w:ℂ).re) * (2^i * Real.sqrt m * (z:ℂ).im) := by
        nth_rw 1 [← hs]
        ring
      _ = _ := by
        rw [hd,ha,hc,hb]
        linear_combination Real.sqrt D * hf'

-- Equal normalized directions would let us transport the congruence
-- at scale j to the earlier vector, giving too large a divisor of its norm.
private lemma separated {D m i j : ℕ} {a b c d r : ℤ}
    (hm : 0 < m) (hij : 2^i * m < 2^j)
    (hn : a^2 + (D:ℤ)*b^2 = (2^i : ℤ)^2*m)
    (hc : (2^j : ℤ)^2 ∣ c - r*d) (hr : (2^j : ℤ)^2 ∣ r^2 + D)
    (ha : (2:ℤ)^i*c = 2^j*a) (hb : (2:ℤ)^i*d = 2^j*b) : False := by
  have h₀ : (2^i:ℤ) * 2^j ∣ a-r*b := by
    apply (mul_dvd_mul_iff_left (show (2^j:ℤ) ≠ 0 by positivity)).mp
    rw [show (2^j:ℤ)*(2^i*2^j) = 2^i*(2^j)^2 by ring,
        show (2^j:ℤ)*(a-r*b) = 2^i*(c-r*d) by linear_combination -ha+r*hb]
    exact mul_dvd_mul_left _ hc
  have h₁ : (2^i:ℤ)*2^j ∣ r^2 + D := by
    apply dvd_trans _ hr
    rw [sq]
    exact mul_dvd_mul_right (pow_dvd_pow 2 (by
      by_contra! hji
      have := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hji.le
      have := Nat.le_mul_of_pos_right (2^i) hm
      omega)) _
  have h₂ : (2^i:ℤ)*2^j ∣ a^2 + (D:ℤ)*b^2 := by
    rw [show a^2 + (D:ℤ)*b^2 = (a-r*b)*(a+r*b) + (r^2+D)*b^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left h₀ _) (dvd_mul_of_dvd_left h₁ _)
  rw [hn,sq,mul_assoc] at h₂
  have h₃ := (mul_dvd_mul_iff_left (show (2^i:ℤ) ≠ 0 by positivity)).mp h₂
  exact (not_le_of_gt (show (2:ℤ)^i * m < 2^j by exact_mod_cast hij))
    (Int.le_of_dvd (by positivity) h₃)

private lemma infiniteRotations (D : ℕ) (h : D % 8 = 7) :
    (rotations D : Set (AddCircle (1:ℝ))).Infinite := by
  classical
  choose a b r M hM using shortVector D h
  -- First freeze the cofactor, then freeze both coordinates modulo it.
  let f : ℕ → Fin (D+2) := fun n => ⟨M n, Nat.lt_succ_of_le (hM n).2.1⟩
  obtain ⟨s,hs,_,hcol⟩ := infiniteColor Set.infinite_univ f
  obtain ⟨k,hk⟩ := hs.nonempty
  let m := M k
  have hm : 0 < m := (hM k).1
  have hnorm (n : ℕ) (hn : n ∈ s) :
      a n ^ 2 + (D:ℤ) * b n ^ 2 = (2^n:ℤ)^2 * m := by
    have he : M n = m := congrArg Fin.val (hcol n hn k hk)
    rw [← he]
    exact (hM n).2.2.1
  let _ : NeZero m := ⟨hm.ne'⟩
  let g : ℕ → ZMod m × ZMod m := fun n => (a n,b n)
  obtain ⟨t,ht,hts,hres⟩ := infiniteColor hs g
  obtain ⟨l,hl⟩ := ht.nonempty
  choose z hz using fun n (hn : n ∈ s) => normalize hm (hnorm n hn)
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)
  let θ : ℕ → AddCircle (1:ℝ) := fun n => if hn : n ∈ s then e.symm (z n hn) else 0
  have hθ (n : ℕ) (hn : n ∈ s) : (θ n).toCircle = z n hn := by
    rw [← AddCircle.homeomorphCircle_apply (show (1:ℝ) ≠ 0 by norm_num)]
    unfold θ
    rw [dif_pos hn]
    exact e.apply_symm_apply _
  have hmem (n : ℕ) (hn : n ∈ t) : θ n - θ l ∈ rotations D := by
    change good D (θ n - θ l).toCircle
    rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
      hθ n (hts hn), hθ l (hts hl)]
    have hg := hres l hl n hn
    exact ratio hm (hnorm l (hts hl)) (hz l (hts hl)).1 (hz l (hts hl)).2
      (hz n (hts hn)).1 (hz n (hts hn)).2
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst hg))
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd hg))
  -- If rotations were finite, some single direction would recur unboundedly.
  intro hfin
  let _ := Set.finite_coe_iff.mpr hfin
  let F : ℕ → rotations D := fun n => if hn : n ∈ t then ⟨θ n - θ l,hmem n hn⟩ else 0
  obtain ⟨u,hu,hut,hF⟩ := infiniteColor ht F
  obtain ⟨i,hi⟩ := hu.nonempty
  obtain ⟨j,hj,hij⟩ := hu.exists_gt (2^i * m)
  have he := hF i hi j hj
  unfold F at he
  rw [dif_pos (hut hi), dif_pos (hut hj)] at he
  have eq : θ i = θ j := sub_left_inj.mp (congrArg Subtype.val he)
  have heq := congrArg AddCircle.toCircle eq
  have hi' := hts (hut hi)
  have hj' := hts (hut hj)
  rw [hθ i hi',hθ j hj'] at heq
  obtain ⟨hai,hbi⟩ := hz i hi'
  obtain ⟨haj,hbj⟩ := hz j hj'
  rw [heq] at hai hbi
  have hlarge := lt_trans hij Nat.lt_two_pow_self
  apply separated hm hlarge (hnorm i hi') (hM j).2.2.2.1 (hM j).2.2.2.2
  · have ha : (2:ℝ)^i * (a j:ℝ) = 2^j * a i := by
      rw [← haj,← hai]
      ring
    exact_mod_cast ha
  · have hD : 0 < D := by omega
    have hb : (2:ℝ)^i * (b j:ℝ) = 2^j * b i := by
      apply mul_left_cancel₀ (show Real.sqrt D ≠ 0 by positivity)
      linear_combination 2^j*hbi - 2^i*hbj
    exact_mod_cast hb

end DyadicRotation

open DyadicRotation

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R2.H1 := by
  intro D h U hU hne
  have hd : Dense (rotations D : Set (AddCircle (1:ℝ))) := by
    apply AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr
    intro x hx he
    have hfin := (addOrderOf_ne_zero_iff.mp hx).finite_zmultiples
    rw [← he] at hfin
    exact infiniteRotations D h hfin
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hyU⟩ := hd.exists_mem_open (hU.preimage e.continuous)
    ⟨e.symm x,by simpa using hx⟩
  refine ⟨y.toCircle,?_,hy⟩
  rw [← AddCircle.homeomorphCircle_apply (show (1:ℝ) ≠ 0 by norm_num)]
  exact hyU
