import OMAReductions.R_mo_378147_R2
import Mathlib

-- Credit: @kumagi
namespace OMA.R_mo_378147_R2_H2_R1
open Finset Filter
open scoped Classical

/-- Uniform control of the expected count, independent of the hits. -/
def H1 : Prop := ∀ n y : ℕ, y ≤ n →
  let R (p : ℕ) := (range p).filter (fun j => (2*j+1)^3 ≤ p ∧
    ∃ h ∈ Icc 1 (2*j+1), h < p ∧ h^4 ≤ 2*j+1 ∧ h ∣ n-j ∧ 2*j+1 ∣ h*p-1)
  let P := (range y).filter Nat.Prime
  (∑ p ∈ P, ((R p).card : ℝ) / p) ≤ (harmonic y : ℝ)^3

/-- Only the inputs with few small prime factors remain. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
  let y := 2 ^ (Nat.log 2 n).sqrt
  let R (p : ℕ) := (range p).filter (fun j => (2*j+1)^3 ≤ p ∧
    ∃ h ∈ Icc 1 (2*j+1), h < p ∧ h^4 ≤ 2*j+1 ∧ h ∣ n-j ∧ 2*j+1 ∣ h*p-1)
  let P := (range y).filter Nat.Prime
  (1 + ((P.filter (fun p => p ∣ n)).card : ℝ))^2 < (1 + ((Nat.log 2 n).sqrt : ℝ))^3 →
  (∑ p ∈ P, ((R p).card : ℝ) / p) ≤ (1 + ((P.filter (fun p => n % p ∈ R p)).card : ℝ))^2

lemma recover {n j k p q h : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    (ha : h ∣ n-j) (hb : h ∣ n-k) (h₁ : 0 < h*p) (h₂ : 0 < h*q)
    (hd : 2*j+1 ∣ h*p-1) (he : 2*k+1 ∣ h*q-1)
    (hs : j/h+1 = k/h+1) (ht : p/(2*j+1) = q/(2*k+1)) : j = k ∧ p = q := by
  have hmod : j % h = k % h :=
    ((Nat.modEq_iff_dvd' hj).mpr ha).trans ((Nat.modEq_iff_dvd' hk).mpr hb).symm
  have eq : j = k := by
    have h := Nat.mod_add_div j h
    rw [hmod,Nat.add_right_cancel hs,Nat.mod_add_div] at h
    exact h.symm
  subst k
  have hp : 1 ≡ h*p [MOD 2*j+1] := (Nat.modEq_iff_dvd' h₁).mpr hd
  have hq : 1 ≡ h*q [MOD 2*j+1] := (Nat.modEq_iff_dvd' h₂).mpr he
  have hpq : p % (2*j+1) = q % (2*j+1) := by
    have t := hq.mul_right p
    rw [one_mul,mul_assoc,mul_comm q,← mul_assoc] at t
    have s := hp.mul_right q
    rw [one_mul] at s
    exact t.trans s.symm
  have h := Nat.mod_add_div p (2*j+1)
  rw [hpq,ht,Nat.mod_add_div] at h
  exact ⟨rfl,h.symm⟩

/-- Pack a prime and an admissible shift into three harmonic coordinates.
The congruences recover both remainders from the two quotients. -/
theorem mass_bound : H1 := by
  intro n y hy R P
  let D := P.sigma R
  have wit (a : Σ _ : ℕ, ℕ) (ha : a ∈ D) :
      ∃ h : ℕ, 0 < h ∧ h < a.1 ∧ h^4 ≤ 2*a.2+1 ∧ h ∣ n-a.2 ∧
        2*a.2+1 ∣ h*a.1-1 := by
    obtain ⟨_,hr⟩ := mem_sigma.mp ha
    obtain ⟨_,_,h,hi,rest⟩ := mem_filter.mp hr
    exact ⟨h,(mem_Icc.mp hi).1,rest⟩
  choose! f hf using wit
  let F := fun a : Σ _ : ℕ, ℕ => (f a, a.2 / f a + 1, a.1 / (2*a.2+1))
  have props (a : Σ _ : ℕ, ℕ) (ha : a ∈ D) :
      a.1 < y ∧ 0 < a.1 ∧ a.2 < a.1 ∧ 2*a.2+1 ≤ a.1 := by
    obtain ⟨hp,hr⟩ := mem_sigma.mp ha
    obtain ⟨hl,hpr⟩ := mem_filter.mp hp
    obtain ⟨hj,hc,_⟩ := mem_filter.mp hr
    exact ⟨mem_range.mp hl,hpr.pos,mem_range.mp hj,
      (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hc⟩
  have inj : Set.InjOn F ↑D := by
    rintro ⟨p,j⟩ ha ⟨q,k⟩ hb he
    obtain ⟨hpa,hpo,hja,_⟩ := props _ ha
    obtain ⟨hqb,hqo,hkb,_⟩ := props _ hb
    dsimp only at hpa hpo hja hqb hqo hkb
    obtain ⟨h₁,_,_,h₃,h₄⟩ := hf _ ha
    obtain ⟨h₂,_,_,h₅,h₆⟩ := hf _ hb
    simp only [F,Prod.mk.injEq] at he
    obtain ⟨ef,hs,ht⟩ := he
    rw [← ef] at h₅ h₆ h₂ hs
    obtain ⟨rfl,rfl⟩ := recover (by omega : j ≤ n) (by omega : k ≤ n)
      h₃ h₅ (Nat.mul_pos h₁ hpo) (Nat.mul_pos h₂ hqo) h₄ h₆ hs ht
    rfl
  let I := Icc 1 y
  let G := fun z : ℕ × ℕ × ℕ => ((z.1:ℝ) * z.2.1 * z.2.2)⁻¹
  have sub : D.image F ⊆ I ×ˢ I ×ˢ I := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,_⟩ := hf a ha
    obtain ⟨h₃,_,h₄,h₅⟩ := props a ha
    have := Nat.div_le_self a.2 (f a)
    dsimp only [F]
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.succ_pos _,by change a.2 / f a + 1 ≤ y; omega⟩,mem_Icc.mpr ⟨Nat.div_pos h₅ (by omega),
        (Nat.div_le_self _ _).trans h₃.le⟩⟩⟩
  calc
    _ = ∑ a ∈ D, (a.1:ℝ)⁻¹ := by
      rw [sum_sigma]
      simp [div_eq_mul_inv]
    _ ≤ ∑ z ∈ D.image F, G z := by
      rw [sum_image inj]
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨hp,_,hh,_⟩ := hf a ha
      have hm := (props a ha).2.2.2
      have hl : f a ≤ a.2+1 := by
        have hsq := Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)
        nlinarith
      have hprod : f a * (a.2 / f a + 1) ≤ 2*a.2+1 := by
        rw [mul_add,mul_one]
        have := Nat.mul_div_le a.2 (f a)
        omega
      have hu := (Nat.mul_le_mul_right (a.1/(2*a.2+1)) hprod).trans (Nat.mul_div_le _ _)
      have ht := Nat.div_pos hm (by omega)
      dsimp only [G,F]
      apply inv_anti₀ (by positivity)
      exact_mod_cast hu
    _ ≤ ∑ z ∈ I ×ˢ I ×ˢ I, G z := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold G; positivity)
    _ = (harmonic y : ℝ)^3 := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,pow_succ,pow_zero,one_mul,
        sum_product, G, mul_inv, ← Finset.mul_sum,← Finset.sum_mul,I,mul_assoc]

lemma harmonic_power (s : ℕ) : (harmonic (2^s) : ℝ) ≤ 1 + s := by
  refine (harmonic_le_one_add_log _).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α := ℝ) s]

lemma sufficient (h : H1) (n : ℕ) (hn : 0 < n) :
  let y := 2 ^ (Nat.log 2 n).sqrt
  let R (p : ℕ) := (range p).filter (fun j => (2*j+1)^3 ≤ p ∧
    ∃ h ∈ Icc 1 (2*j+1), h < p ∧ h^4 ≤ 2*j+1 ∧ h ∣ n-j ∧ 2*j+1 ∣ h*p-1)
  let P := (range y).filter Nat.Prime
  (1 + ((Nat.log 2 n).sqrt : ℝ))^3 ≤ (1 + ((P.filter (fun p => p ∣ n)).card : ℝ))^2 →
  (∑ p ∈ P, ((R p).card : ℝ) / p) ≤ (1 + ((P.filter (fun p => n % p ∈ R p)).card : ℝ))^2 := by
  intro y R P hmany
  have hy : y ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sqrt_le_self (Nat.log 2 n))).trans (Nat.pow_log_le_self _ hn.ne')
  have hh : 0 ≤ (harmonic y : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    positivity
  have sub : P.filter (fun p => p ∣ n) ⊆ P.filter (fun p => n % p ∈ R p) := by
    intro p hp
    obtain ⟨hP,hd⟩ := mem_filter.mp hp
    have pr := (mem_filter.mp hP).2
    refine mem_filter.mpr ⟨hP,?_⟩
    rw [Nat.mod_eq_zero_of_dvd hd]
    exact mem_filter.mpr ⟨mem_range.mpr pr.pos,by simpa using (show 1 ≤ p from pr.pos),
      1,by simp,pr.one_lt,by simp,one_dvd _,by simp⟩
  refine (h n y hy).trans ((pow_le_pow_left₀ hh (harmonic_power _) 3).trans
    (hmany.trans ?_))
  have := card_le_card sub
  gcongr

theorem main : H1 → H2 → OMA.R_mo_378147_R2.H2 := by
  intro h₁ h₂
  filter_upwards [h₂,eventually_gt_atTop 0] with n hn hp
  exact (lt_or_ge _ _).elim hn (sufficient h₁ n hp)

/-- Allocate L distinct primes to each of k successive inputs. The CRT
shift can be taken strictly below the primorial of the prime cutoff. -/
lemma run_crt (X k L m : ℕ) (h : k*L ≤ m.primeCounting) :
    ∃ r < primorial m, ∀ i < k,
      L ≤ (m.primesLE.filter (fun p => p ∣ X+r+i)).card := by
  let A := Fin k × Fin L
  have hc : Fintype.card A ≤ Fintype.card m.primesLE := by
    simpa [A,Nat.primesLE_card_eq_primeCounting] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let p := fun a : A => (e a).val
  have hin : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have hp (a : A) : (p a).Prime := (Nat.mem_primesLE.mp (e a).property).2
  let b := fun a : A => p a - (X+a.1.val) % p a
  have hne : ∀ i ∈ (univ : Finset A), p i ≠ 0 := fun i _ => (hp i).ne_zero
  have hcop : (↑(univ : Finset A) : Set A).Pairwise (Function.onFun Nat.Coprime p) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hin.ne hij)
  let r := Nat.chineseRemainderOfFinset b p univ hne hcop
  have hprod : ∏ a : A, p a ≤ primorial m := by
    rw [primorial_eq_prod_primesLE]
    have sub : univ.image p ⊆ m.primesLE := by
      intro q hq
      obtain ⟨a,_,rfl⟩ := mem_image.mp hq
      exact (e a).property
    have he := prod_le_prod_of_subset_of_one_le (f := id) sub (fun _ _ => Nat.zero_le _)
      (fun q hq _ => (Nat.mem_primesLE.mp hq).2.pos)
    rw [prod_image hin.injOn] at he
    exact he
  refine ⟨r.val,(Nat.chineseRemainderOfFinset_lt_prod b p hne hcop).trans_le hprod,?_⟩
  intro i hi
  let g : Fin L → ℕ := fun j => p (⟨i,hi⟩,j)
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.snd (hin he)
  have sub : univ.image g ⊆ m.primesLE.filter (fun q => q ∣ X+r.val+i) := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    let a : A := (⟨i,hi⟩,j)
    refine mem_filter.mpr ⟨(e a).property,?_⟩
    rw [add_right_comm]
    apply Nat.modEq_zero_iff_dvd.mp
    have hr := r.property a (mem_univ _)
    have hx : X+i ≡ (X+i) % (p a) [MOD p a] := (Nat.mod_mod _ _).symm
    have he := hx.add hr
    have heq : (X+i) % p a + b a = p a :=
      Nat.add_sub_of_le (Nat.mod_lt _ (hp a).pos).le
    rw [heq] at he
    exact he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  simpa [card_image_of_injective _ hg] using card_le_card sub

/-- Chebyshev supplies enough primes to allocate order t³ to each
of floor(sqrt t) consecutive integers. -/
lemma enough_primes (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, (t.sqrt*C)*t^3 ≤ (t^4).primeCounting := by
  let c : ℝ := 1 / (64*((C:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  have hv : Tendsto (fun t : ℕ => (t.sqrt:ℝ)+1) atTop atTop := by
    have hv' : Tendsto (fun t : ℕ => t.sqrt) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro b
      filter_upwards [eventually_ge_atTop (b*b)] with t ht
      exact Nat.le_sqrt.mpr ht
    exact tendsto_atTop_mono (fun t => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hv')
  have hL := hv.eventually (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [hL,eventually_ge_atTop 2] with t ht ht2
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast ht2
  have h1 : 1 < (t:ℝ) := by linarith
  have h2 : 1 ≤ (t.sqrt:ℝ) := by exact_mod_cast Nat.le_sqrt.mpr (show 1*1 ≤ t by omega)
  have hsmall : 16*((t.sqrt:ℝ)*C+1)*Real.log t ≤ t := by
    have hu : (t:ℝ) < ((t.sqrt:ℝ)+1)^2 := by
      exact_mod_cast Nat.sqrt_lt'.mp (show t.sqrt < t.sqrt+1 by omega)
    have hl := Real.log_le_log (by positivity) hu.le
    rw [Real.log_pow] at hl
    norm_num at hl
    change ‖Real.log ((t.sqrt:ℝ)+1)‖ ≤ c * ‖(t.sqrt:ℝ)+1‖ at ht
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)] at ht
    unfold c at ht
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at ht
    have hb : 16*((C:ℝ)+1)*Real.log t ≤ t.sqrt := by
      linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 64*(C+1:ℝ))]
    have hs : (t.sqrt:ℝ)*t.sqrt ≤ t := by exact_mod_cast Nat.sqrt_le t
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ t.sqrt),
      mul_le_mul_of_nonneg_right h2 (Real.log_nonneg h1.le)]
  have hp : (2:ℝ) ≤ (t:ℝ)^4 := ht'.trans (le_self_pow₀ h1.le (by decide))
  have hl : Real.log ((t:ℝ)^4+1) ≤ Real.log 2 + 4*Real.log t := by
    have := Real.log_le_log (by positivity : 0 < (t:ℝ)^4+1)
      (show (t:ℝ)^4+1 ≤ 2*(t:ℝ)^4 by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at this
    norm_num at this
    exact this
  have hbound : ((t.sqrt*C*t^3:ℕ) : ℝ) ≤ ((t^4).primeCounting:ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge (t^4))
    push_cast
    rw [le_div_iff₀ (Real.log_pos (by linarith : 1 < (t:ℝ)^4)),Real.log_pow]
    norm_num
    have h3 : 1 ≤ (t:ℝ)^3 := one_le_pow₀ h1.le
    have h4 : 16 ≤ (t:ℝ)^4 := by exact_mod_cast (show 16 ≤ t^4 from Nat.pow_le_pow_left ht2 4)
    have hlog := Real.log_nonneg h1.le
    have hk := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (t:ℝ)^3)
    have h4log := mul_le_mul_of_nonneg_right h3 hlog
    have hx := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by positivity : 0 ≤ (t:ℝ)^4)
    linarith [Real.log_two_lt_d9]
  exact_mod_cast hbound

lemma scale {X A : ℕ} (hX : 0 < X) (hA : 0 < A) :
    let t := (Nat.log 2 X).sqrt.sqrt / A
    2^((A*t)^4) ≤ X ∧ X < 2^((A*(t+1))^4) := by
  intro t
  let z := Nat.log 2 X
  have lower : A*t ≤ z.sqrt.sqrt := Nat.mul_div_le _ _
  have upper : z.sqrt.sqrt < A*(t+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div z.sqrt.sqrt A
    have := Nat.mod_lt z.sqrt.sqrt hA
    unfold t z at *
    omega
  have hl := Nat.le_sqrt'.mp (Nat.le_sqrt'.mp lower)
  have hu := Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp upper)
  rw [← pow_mul] at hl hu
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (Nat.pow_log_le_self _ hX.ne'),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans_le (Nat.pow_le_pow_right (by decide) hu)⟩

lemma in_scale {A t n : ℕ} (ha : 2 ≤ A) (ht : 1 ≤ t)
    (hl : 2^((A*t)^4) ≤ n) (hu : n < 2*(2^((A*(t+1))^4))) :
    t^4 < 2^(Nat.log 2 n).sqrt ∧
      (1 + ((Nat.log 2 n).sqrt : ℝ))^3 ≤ (((3*A)^3*t^3 : ℕ) : ℝ)^2 := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hl
  constructor
  · have h := Nat.le_log_of_pow_le (by decide) hl
    have hs : (A*t)^2 ≤ (Nat.log 2 n).sqrt := by
      rw [Nat.le_sqrt',← pow_mul]
      exact h
    have hle : 4*t ≤ (A*t)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (Nat.le_self_pow (by decide) t)
    have hlt := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := t)) (by decide : 4 ≠ 0)
    rw [← pow_mul,mul_comm t] at hlt
    exact hlt.trans_le (Nat.pow_le_pow_right (by decide) (hle.trans hs))
  · rw [mul_comm 2,← pow_succ] at hu
    have h := Nat.log_lt_of_lt_pow hpos.ne' hu
    have hh : (Nat.log 2 n).sqrt ≤ (A*(t+1))^2 := by
      have hsq := Nat.sqrt_le (Nat.log 2 n)
      have hle : Nat.log 2 n ≤ (A*(t+1))^4 := by omega
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul,pow_two]
      exact hsq.trans hle
    have hb : 1 + (Nat.log 2 n).sqrt ≤ (3*A*t)^2 := by
      have hu' := Nat.pow_le_pow_left (Nat.mul_le_mul_left A (show t+1 ≤ 2*t by omega)) 2
      have hz : 1 ≤ (A*t)^2 := by exact Nat.one_le_pow _ _ (by positivity)
      nlinarith
    have hn := Nat.pow_le_pow_left hb 3
    rw [← pow_mul,show 2*3 = 3*2 by decide,pow_mul,mul_pow (3*A) t 3] at hn
    exact_mod_cast hn

lemma gap {d A t k r : ℕ} (ha : 3*d ≤ A) (ht : 1 ≤ t) (hk : k ≤ t)
    (hr : r < primorial (t^4)) : (r+k)^d ≤ 2^((A*t)^4) := by
  have h4 : 1 ≤ t^4 := Nat.one_le_pow _ _ ht
  have hl : k ≤ 4^(t^4) := (hk.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)).trans
    (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hb : r+k ≤ 2^(2*t^4+1) := by
    rw [pow_succ,pow_mul]
    have := hr.trans_le (primorial_le_four_pow _)
    norm_num
    omega
  apply (Nat.pow_le_pow_left hb d).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    (2*t^4+1)*d ≤ (3*t^4)*d := Nat.mul_le_mul_right _ (by omega)
    _ = (3*d)*t^4 := by ring
    _ ≤ (A*t)^4 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (ha.trans (Nat.le_self_pow (by decide) _))

/-- Unconditional short-interval result for the actual moving cutoff.
For each exponent d ≥ 1 every sufficiently large interval
[X, X+X^(1/d)] contains a run of order (log X)^(1/8). -/
theorem short_runs (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ X : ℕ in atTop,
      let k := ((Nat.log 2 X).sqrt.sqrt / (3*d)).sqrt
      ∃ r : ℕ, (r+k)^d ≤ X ∧ ∀ i < k,
      let n := X+r+i
      let y := 2 ^ (Nat.log 2 n).sqrt
      let R (p : ℕ) := (range p).filter (fun j => (2*j+1)^3 ≤ p ∧
        ∃ h ∈ Icc 1 (2*j+1), h < p ∧ h^4 ≤ 2*j+1 ∧ h ∣ n-j ∧ 2*j+1 ∣ h*p-1)
      let P := (range y).filter Nat.Prime
      (∑ p ∈ P, ((R p).card : ℝ) / p) ≤ (1 + ((P.filter (fun p => n % p ∈ R p)).card : ℝ))^2 := by
  let A := 3*d
  have ha : 2 ≤ A := by unfold A; omega
  obtain ⟨T,hT⟩ := eventually_atTop.1 (enough_primes ((3*A)^3))
  let M := T+1
  filter_upwards [eventually_ge_atTop (2^((A*M)^4))] with X hX
  have hpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  let t := (Nat.log 2 X).sqrt.sqrt / A
  obtain ⟨hl,hu⟩ := scale hpos (by omega : 0 < A)
  change 2^((A*t)^4) ≤ X at hl
  change X < 2^((A*(t+1))^4) at hu
  have hM : M ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.mul_le_mul_left A (show t+1 ≤ M by omega)) 4
    exact (hu.trans_le ((Nat.pow_le_pow_right (by decide) this).trans hX)).false
  unfold M at hM
  have ht : 1 ≤ t := by omega
  let k := t.sqrt
  let L := (3*A)^3*t^3
  have hp : k*L ≤ (t^4).primeCounting := by
    unfold L
    rw [← mul_assoc]
    exact hT t (by omega)
  obtain ⟨r,hr,hdiv⟩ := run_crt X k L (t^4) hp
  have hgap := (gap (le_refl A) ht (Nat.sqrt_le_self t) hr).trans hl
  dsimp only
  refine ⟨r,hgap,?_⟩
  intro i hi
  change i < t.sqrt at hi
  have hn := (Nat.le_self_pow (by omega : d ≠ 0) _).trans hgap
  have hlow : 2^((A*t)^4) ≤ X+r+i := by omega
  have hupp : X+r+i < 2*(2^((A*(t+1))^4)) := by omega
  obtain ⟨hcut,hcard⟩ := in_scale ha ht hlow hupp
  apply sufficient mass_bound _ (by omega : 0 < X+r+i)
  apply hcard.trans
  apply pow_le_pow_left₀ (by positivity)
  have sub : ((t^4).primesLE.filter (fun p => p ∣ X+r+i)) ⊆
      (((range (2^(Nat.log 2 (X+r+i)).sqrt)).filter Nat.Prime).filter
        (fun p => p ∣ X+r+i)) := by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨hs,hpr⟩ := Nat.mem_primesLE.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hs.trans_lt hcut),hpr⟩,hp⟩
  have he := (hdiv i hi).trans (card_le_card sub)
  exact le_trans (by exact_mod_cast he : (L:ℝ) ≤ _) (le_add_of_nonneg_left zero_le_one)

end OMA.R_mo_378147_R2_H2_R1
