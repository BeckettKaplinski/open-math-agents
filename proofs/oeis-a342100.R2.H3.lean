import OMAReductions.R_oeis_a342100_R2

/-!
# A uniform bound on abundant numbers between ten million and a trillion

Credit: @ksepehr (Codex)
Source: https://oeis.org/A342100
Target: the middle range of @ilpoli's reduction R2.
The guarded field arithmetic adapts my partition-table proof in PR #280555.

For every cutoff x in the interval, at most 249481 x / 1000000 positive
integers up to x have divisor sum greater than twice the integer. The
comparison at x = 7254 only needs a lower bound. We exhibit 1810 distinct
indices, each with a short list of proper divisors whose sum is large enough.

At a node d, sift the possible remaining multipliers m by their least
prime factor p. Branch according to whether p divides m. A repeated prime
has its own exact update for the divisor sum. The two ways to stop are:

* The number of remaining prime factors, with multiplicity, is bounded.
  Even giving each the maximum possible gain (p+1)/p is insufficient.
* Count every remaining multiplier coprime to a prefix of the primes.
  For short intervals a packed sieve and one convolution check upper
  ratios for all prefix lengths. For long ones a periodic estimate is
  propagated by inclusion and exclusion. All rates are rounded upwards.

The encoded trees choose the splits and the inequalities to try. The
sieve parameters are computed from the current node. The soundness proof applies to arbitrary input bits.
No search result or numerical approximation is assumed by the theorem.
-/

/-! ## Prime factors and the divisor sum -/

namespace Density
open ArithmeticFunction Finset

def Rough (p a : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q

def Head (p d s c : ℕ) : Prop :=
  0 < d ∧ sigma 1 d = s ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧
    ∃ e a : ℕ, d = p^e*a ∧ ¬p ∣ a ∧ sigma 1 a = c

lemma step_sigma {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) (e : ℕ) :
    sigma 1 (p*(p^e*a)) = p*sigma 1 (p^e*a) + sigma 1 a ∧ sigma 1 a ≤ sigma 1 (p^e*a) := by
  have cop : p.Coprime a := hp.coprime_iff_not_dvd.mpr ha
  rw [← mul_assoc,← pow_succ', isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left _),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left _),
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
  constructor
  · rw [sum_range_succ' (fun i => p^i) (e+1)]
    simp only [pow_succ',pow_zero,← mul_sum]
    ring
  · have h : 1 ≤ ∑ i ∈ range (e + 1), p ^ i := by
      rw [sum_range_succ' (fun i => p^i) e, pow_zero]
      omega
    simpa using Nat.mul_le_mul_right (sigma 1 a) h

lemma sigma_bound {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    sigma 1 (p*d) ≤ (p+1) * sigma 1 d := by
  obtain ⟨e,a,ha,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  obtain ⟨e₁,e₂⟩ := step_sigma hp ha e
  rw [e₁,add_mul,one_mul]
  exact Nat.add_le_add_left e₂ _

lemma take_prime {p d s c : ℕ} (h : Head p d s c) (hp : p.Prime) :
    Head p (p*d) (p*s+c) c := by
  rcases h with ⟨hd,rfl,div,e,a,rfl,ha,rfl⟩
  refine ⟨Nat.mul_pos hp.pos hd,(step_sigma hp ha e).1,?_,e+1,a,?_,ha,rfl⟩
  · intro q hq hqd
    rcases hq.dvd_mul.mp hqd with t|t
    · exact Nat.le_of_dvd hp.pos t
    exact div q hq t
  · rw [pow_succ',mul_assoc]

lemma pass_prime {p d s c r : ℕ} (h : Head p d s c) (hr : p < r) (prime : r.Prime) :
    Head r d s s := by
  refine ⟨h.1,h.2.1,fun q hq t => (h.2.2.1 q hq t).trans hr.le,0,d,by simp,?_,h.2.1⟩
  exact fun t => hr.not_ge (h.2.2.1 _ prime t)

lemma rough_sigma {p : ℕ} (hp : 1 < p) (k : ℕ) {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (h : Rough p m) (lim : m < p^(k+1)) :
    sigma 1 (d*m) * p^k ≤ sigma 1 d * m * (p+1)^k := by
  induction k generalizing d m with
  | zero =>
    have he : m = 1 := by
      by_contra ne
      obtain ⟨q,hq,t⟩ := Nat.exists_prime_and_dvd ne
      rw [pow_one] at lim
      exact lim.not_ge ((h q hq t).trans (Nat.le_of_dvd hm t))
    simp [he]
  | succ k ih =>
    by_cases ne : m = 1
    · simp only [ne,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    obtain ⟨q,hq,t⟩ := Nat.exists_prime_and_dvd ne
    have pq := h q hq t
    obtain ⟨u,rfl⟩ := t
    have hu : 0 < u := Nat.pos_of_mul_pos_left hm
    have r : Rough p u := fun v hv t => h v hv (dvd_mul_of_dvd_right t q)
    have hu' : u < p^(k+1) := by
      rw [pow_succ' p (k+1)] at lim
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right u pq) lim)
    have B := ih (Nat.mul_pos hq.pos hd) hu r hu'
    have le : (q+1)*p ≤ q*(p+1) := by nlinarith
    rw [pow_succ p, pow_succ (p+1),show d*(q*u) = q*d*u by ring, ← mul_assoc]
    calc
      _ ≤ sigma 1 (q*d) * u * (p+1)^k * p := Nat.mul_le_mul_right p B
      _ ≤ (q+1)*sigma 1 d * u * (p+1)^k * p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sigma_bound hq hd)))
      _ = sigma 1 d * u * (p+1)^k * ((q+1)*p) := by ring
      _ ≤ sigma 1 d * u * (p+1)^k * (q*(p+1)) := Nat.mul_le_mul_left _ le
      _ = sigma 1 d * (q*u) * ((p+1)^k*(p+1)) := by ring

end Density

/-! ## Counting the two branches -/

namespace Density
open ArithmeticFunction Finset
open scoped Classical

noncomputable def box (y : ℕ) (f : ℕ → Prop) :=
  (Icc 1 y).filter f

lemma in_box {y m : ℕ} {f : ℕ → Prop} :
    m ∈ box y f ↔ 1 ≤ m ∧ m ≤ y ∧ f m := by
  simp only [box,mem_filter,mem_Icc,and_assoc]

lemma div_test {m p y : ℕ} (hp : 0 < p) : m ≤ y/p ↔ p*m ≤ y := by
  rw [Nat.le_div_iff_mul_le hp,mul_comm]

lemma split_box (y p : ℕ) (hp : 0 < p) (f : ℕ → Prop) :
    #(box y f) =
    #(box y (fun m => f m ∧ ¬ p ∣ m)) + #(box (y/p) (fun m => f (p*m))) := by
  let z := (box y f).filter fun m => p ∣ m
  have e : #(box (y/p) (fun m => f (p*m))) = #z := by
    refine card_bij (fun m _ => p*m) ?_ ?_ ?_
    · intro m hm
      obtain ⟨lo,hi,t⟩ := in_box.mp hm
      exact mem_filter.mpr ⟨in_box.mpr ⟨Nat.mul_pos hp lo,
        (div_test hp).mp hi,t⟩,dvd_mul_right _ _⟩
    · intro m _ n _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro n hn
      obtain ⟨h,⟨m,rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨lo,hi,t⟩ := in_box.mp h
      exact ⟨m,in_box.mpr ⟨Nat.pos_of_mul_pos_left lo,(div_test hp).mpr hi,t⟩,rfl⟩
  rw [e,add_comm]
  symm
  have eq : box y (fun m => f m ∧ ¬ p ∣ m) = (box y f).filter fun m => ¬ p ∣ m := by
    ext m
    simp [in_box,and_assoc]
  rw [eq]
  exact card_filter_add_card_filter_not (s := box y f) (fun m => p ∣ m)

def Gap (p r : ℕ) := p < r ∧ ∀ q : ℕ, q.Prime → p < q → r ≤ q

lemma next_rough {p r : ℕ} (h : Gap p r) (hp : p.Prime) (m : ℕ) :
    Rough r m ↔ Rough p m ∧ ¬p ∣ m := by
  refine ⟨fun a => ⟨fun q hq t => h.1.le.trans (a q hq t),fun t => h.1.not_ge (a p hp t)⟩,?_⟩
  rintro ⟨a,b⟩ q hq t
  exact h.2 _ hq (lt_of_le_of_ne (a q hq t) (fun e => b (e.symm ▸ t)))

lemma remove_rough {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Rough p (p*m) ↔ Rough p m := by
  refine ⟨fun a q hq t => a q hq (dvd_mul_of_dvd_right t p),?_⟩
  intro a q hq t
  rcases hq.dvd_mul.mp t with z|z
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp z).symm.le
  · exact a q hq z

noncomputable def plain (p y : ℕ) := #(box y (Rough p))

noncomputable def tally (d p x : ℕ) :=
  #(box (x/d) (fun m => Rough p m ∧ 2*(d*m) < sigma 1 (d*m)))

lemma plain_split {p r : ℕ} (h : Gap p r) (hp : p.Prime) (y : ℕ) :
    plain p y = plain r y + plain p (y/p) := by
  unfold plain
  rw [split_box y p hp.pos]
  rw [show Rough r = (fun m => Rough p m ∧ ¬p ∣ m) by funext m; exact propext (next_rough h hp m)]
  simp only [remove_rough hp]

lemma split_tally {p r : ℕ} (h : Gap p r) (hp : p.Prime) (d x : ℕ) :
    tally d p x = tally d r x + tally (p*d) p x := by
  unfold tally
  rw [split_box (x/d) p hp.pos,Nat.div_div_eq_div_mul,mul_comm d p]
  simp only [remove_rough hp,next_rough h hp,show ∀ m, d*(p*m) = p*d*m by intro m;ring,
    and_assoc,and_left_comm,and_comm]

lemma trivial_tally (d p x : ℕ) : tally d p x ≤ plain p (x/d) := by
  refine card_le_card (fun m hm => ?_)
  obtain ⟨lo,hi,t,_⟩ := in_box.mp hm
  exact in_box.mpr ⟨lo,hi,t⟩

lemma no_unit_tally {d s p c x : ℕ} (h : Head p d s c) (hs : s ≤ 2*d) :
    tally d p x ≤ plain p (x/d) - 1 := by
  by_cases l : x < d
  · unfold tally
    simp [box,Nat.div_eq_of_lt l]
  have one : 1 ∈ box (x/d) (Rough p) :=
    in_box.mpr ⟨le_rfl,(div_test h.1).mpr (by simpa using le_of_not_gt l),
      fun q hq t => (hq.ne_one (Nat.eq_one_of_dvd_one t)).elim⟩
  unfold plain
  rw [← card_erase_of_mem one]
  refine card_le_card (fun m hm => ?_)
  obtain ⟨lo,hi,t,u⟩ := in_box.mp hm
  refine mem_erase.mpr ⟨?_,in_box.mpr ⟨lo,hi,t⟩⟩
  rintro rfl
  rw [mul_one,h.2.1] at u
  exact hs.not_gt u

lemma empty_tally {p d s c x k : ℕ} (h : Head p d s c) (hp : p.Prime)
    (h₁ : x/d < p^(k+1)) (h₂ : s*(p+1)^k ≤ 2*d*p^k) : tally d p x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨lo,hi,t,u⟩ := in_box.mp hm
  have a := rough_sigma hp.one_lt k h.1 lo t (hi.trans_lt h₁)
  rw [h.2.1] at a
  have v := Nat.mul_lt_mul_of_pos_right u (pow_pos hp.pos k)
  have b := Nat.mul_le_mul_right m h₂
  rw [show s*(p+1)^k*m = s*m*(p+1)^k by ring, show 2*d*p^k*m = 2*(d*m)*p^k by ring] at b
  exact v.not_ge (a.trans b)

end Density

/-! ## Verify the sieving primes -/

namespace Density
open Finset

def primeAt (i : ℕ) : ℕ :=
  (0x7cd7c97c37bb7b579f79d78d78b77977376d76175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f67966565b65565364d64964764163d62f62b62361f61761160d6075fb5f35e75db5d55d15cf5cb5c95bf5b35ad5ab5a759f59959559358f58157756555d55755152f52952751b51751551150b5095034ff4fd4eb4e14d54cf4cd4c74c14bd4b14a94a349d49348b48147f46946345d45544f44944544343f42d42742541b41940f4094073fd3fb3f53f13e53df3d73d13cb3c73b93b33ad3a93a139738f38b37737337136d35f35b35935534733d33b33733532b32931d3133053012f92f52ef2e72e32dd2d72cf2c52bd2b32ab2a52a129529328d28728328127726b26926525f25925725124b24123b23923322d22321d20b2091fd1f71f31eb1e71df1d31cf1cd1c91c11bb1b71b11af1a51a319919118d18517f17b17516f16716115d15b15114b13d13913713312511b11911510f10d1071010fb0f10ef0e90e50e30df0d30c70c50c10bf0b50b30ad0a70a309d09709508b08908307f07106d06b06706506105905304f04904704303d03b03502f02b02902501f01d01701301100d00b007005003002 >>> (i*12)) % 4096

def every (f : ℕ → Bool) : ℕ → Bool := Nat.rec true fun j s => s && f j

lemma every_spec {f : ℕ → Bool} {n : ℕ} :
    every f n = true ↔ ∀ j < n, f j = true := by
  induction n with
  | zero => exact ⟨fun _ j hj => by omega,fun _ => rfl⟩
  | succ n ih =>
    change (every f n && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun ⟨b,a⟩ i hl => if he : i = n then he.symm ▸ a else b _ (by omega),
      fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩

def good (p : ℕ) :=
  decide (2 ≤ p) && every (fun j => decide (p < (j+2)^2) || p % (j+2) != 0) 46

lemma good_spec {p : ℕ} (l : p < 2200) : good p = true ↔ p.Prime := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,every_spec,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨lo,h⟩
    by_contra bad
    have b := Nat.minFac_sq_le_self (by omega : 0 < p) bad
    have m := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
    have u : p.minFac < 48 := by nlinarith
    have v := h (p.minFac-2) (by omega)
    rw [Nat.sub_add_cancel m] at v
    exact (v.resolve_left b.not_gt) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  intro hp
  refine ⟨hp.two_le,fun j _ => or_iff_not_imp_left.mpr fun h hv => ?_⟩
  have l' : j+2 < p := by nlinarith
  exact (Nat.prime_def_lt'.mp hp).2 _ (by omega) l' (Nat.dvd_of_mod_eq_zero hv)

def row (i : ℕ) : Bool :=
  let p := primeAt i
  let r := primeAt (i+1)
  (decide (p < r) && decide (r < 2200) && good p) &&
    every (fun t => !good (p+1+t)) (r-p-1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
lemma checked_primes : every row 301 = true := by decide +kernel

lemma both {i : ℕ} (hi : i ≤ 300) :
    (primeAt i).Prime ∧ Gap (primeAt i) (primeAt (i+1)) := by
  have b := every_spec.mp checked_primes i (by omega)
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,every_spec,Bool.not_eq_true'] at b
  obtain ⟨⟨⟨t,u⟩,v⟩,w⟩ := b
  refine ⟨(good_spec (t.trans u)).mp v,t,?_⟩
  intro q hq h
  by_contra! g
  have e := w (q-(primeAt i+1)) (by omega)
  rw [Nat.add_sub_of_le h,(good_spec (g.trans u)).mpr hq] at e
  contradiction

lemma prime_at {i : ℕ} (hi : i ≤ 300) : (primeAt i).Prime := (both hi).1

lemma gap_at {i : ℕ} (hi : i ≤ 300) : Gap (primeAt i) (primeAt (i+1)) := (both hi).2

lemma prime_mono {i j : ℕ} (b : j ≤ i) (h : i ≤ 300) : primeAt j ≤ primeAt i := by
  induction i with
  | zero =>
    have : j = 0 := by omega
    subst j; exact le_rfl
  | succ i ih =>
    rcases eq_or_lt_of_le b with e|lt
    · rw [e]
    exact (ih (by omega) (by omega)).trans (gap_at (i := i) (by omega)).1.le

def wheel : ℕ → ℕ := Nat.rec 1 fun i n => n * primeAt i

def mass : ℕ → ℕ := Nat.rec 1 fun i n => n * (primeAt i - 1)

lemma wheel_pos {i : ℕ} (h : i ≤ 300) : 0 < wheel i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => exact Nat.mul_pos (ih (by omega)) (prime_at (i:=i) (by omega)).pos

lemma rough_wheel {i m : ℕ} (hi : i ≤ 300) :
    Rough (primeAt i) m ↔ (wheel i).gcd m = 1 := by
  induction i with
  | zero =>
    have e : primeAt 0 = 2 := by decide +kernel
    rw [e,show wheel 0 = 1 by rfl,Nat.gcd_one_left]
    exact iff_of_true (fun q hq _ => hq.two_le) rfl
  | succ i ih =>
    have x : i ≤ 300 := by omega
    have hp := prime_at x
    rw [next_rough (gap_at x) hp,ih x]
    change (wheel i).Coprime m ∧ ¬primeAt i ∣ m ↔ (wheel i*primeAt i).Coprime m
    rw [Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]

end Density

/-! ## Periodicity of the count -/

namespace Density
open Finset
open scoped Classical

def cum (w : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun j s => s + if w.gcd (j+1) == 1 then 1 else 0

lemma cum_add (w m : ℕ) :
    cum w (m+1) = cum w m + if w.gcd (m+1) == 1 then 1 else 0 := rfl

lemma cum_plain {i : ℕ} (h : i ≤ 300) (y : ℕ) :
    plain (primeAt i) y = cum (wheel i) y := by
  induction y with
  | zero => simp [plain,box,cum]
  | succ y ih =>
    rw [cum_add,← ih]
    by_cases t : Rough (primeAt i) (y+1)
    · have ht := (rough_wheel h).mp t
      rw [ht,if_pos (by decide)]
      have e : box (y+1) (Rough (primeAt i)) =
          insert (y+1) (box y (Rough (primeAt i))) := by
        ext m
        simp only [in_box,mem_insert]
        by_cases z : m = y+1
        · subst m; simp [t]
        simp only [z,false_or]
        exact ⟨fun a => ⟨a.1,by omega,a.2.2⟩,fun a => ⟨a.1,by omega,a.2.2⟩⟩
      unfold plain
      rw [e,card_insert_of_notMem (by simp [in_box])]
    · have ht := mt (rough_wheel h).mpr t
      rw [if_neg (by simpa using ht),add_zero]
      unfold plain
      congr 1
      ext m
      simp only [in_box]
      by_cases e : m = y+1
      · subst m; simp [t]
      exact ⟨fun a => ⟨a.1,by omega,a.2.2⟩,fun a => ⟨a.1,by omega,a.2.2⟩⟩

lemma cum_cycle (w y : ℕ) : cum w (w+y) = cum w w + cum w y := by
  induction y with
  | zero => simp [cum]
  | succ y ih =>
    rw [← add_assoc,cum_add,ih,cum_add w y,add_assoc,add_assoc w y 1,
      add_comm w (y+1),Nat.gcd_add_self_right]

lemma cum_div (w y : ℕ) : cum w y = y/w * cum w w + cum w (y%w) := by
  have a (n r : ℕ) : cum w (w*n + r) = n * cum w w + cum w r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,add_comm (w*n),add_assoc,cum_cycle,ih,Nat.succ_mul]
      omega
  exact (congrArg (cum w) (Nat.div_add_mod y w).symm).trans (a _ _)

end Density

/-! ## Large cutoffs and the error term -/

namespace Density

/-- Unnormalized error in counting integers avoiding the first i primes. -/
def err : ℕ → ℕ :=
  Nat.rec 0 fun i u =>
    if i == 0 then 1 else if i == 1 then 4 else if i == 2 then 28 else
    if i == 3 then 318 else if i == 4 then 5820 else primeAt i*(2*u+mass i)

def cycleOK (i : ℕ) : Bool :=
  let w := wheel i
  let m := mass i
  let e := err i
  (cum w w == m) && every (fun y =>
    let t := w * cum w y
    let v := m*y
    decide (t ≤ v+e) && decide (v ≤ t+e)) w

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma cycles : every cycleOK 6 = true := by decide +kernel

def Close (i y : ℕ) := let v := wheel i * plain (primeAt i) y
                       let u := mass i * y
                       v ≤ u + err i ∧ u ≤ v + err i

lemma initial {i : ℕ} (h : i ≤ 5) (y : ℕ) : Close i y := by
  have ck := every_spec.mp cycles i (by omega)
  simp only [cycleOK,Bool.and_eq_true,beq_iff_eq,every_spec,decide_eq_true_eq] at ck
  have wh := wheel_pos (i := i) (by omega)
  obtain ⟨a,b⟩ := ck.2 _ (Nat.mod_lt y wh)
  have s : mass i * y = wheel i * (y / wheel i * mass i) + mass i * (y % wheel i) := by
    calc
      _ = mass i * (wheel i * (y / wheel i) + y % wheel i) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  dsimp only [Close]
  rw [cum_plain (by omega),cum_div,ck.1,mul_add,s]
  omega

lemma larger {i : ℕ} (a : 5 ≤ i) :
    err (i+1) = primeAt i*(2*err i+mass i) := by
  change (if i == 0 then 1 else if i == 1 then 4 else if i == 2 then 28 else
    if i == 3 then 318 else if i == 4 then 5820 else primeAt i*(2*err i+mass i)) = _
  simp only [beq_iff_eq]
  split_ifs <;> omega

lemma propagation {w m e p y y' z z' z₂ : ℕ} (hp : 0 < p) (hq : y' = y / p)
    (eq : z = z₂+z')
    (a : w*z ≤ m*y+e) (b : m*y ≤ w*z+e)
    (c : w*z' ≤ m*y'+e) (d : m*y' ≤ w*z'+e) :
    w*p*z₂ ≤ m*(p-1)*y + p*(2*e+m) ∧ m*(p-1)*y ≤ w*p*z₂ + p*(2*e+m) := by
  have t : p*y' ≤ y := hq.symm ▸ Nat.mul_div_le y p
  have r : y < p*y'+p := by
    rw [hq]
    have l := Nat.mod_lt y hp
    have e₀ := Nat.div_add_mod y p
    omega
  have s : m*(p-1)*y + m*y = m*p*y := by
    rw [← add_mul,← mul_add_one, show p-1+1=p by omega]
  rw [eq,mul_add] at a b
  have one := Nat.mul_le_mul_left p a
  have two := Nat.mul_le_mul_left p b
  have three := Nat.mul_le_mul_left p c
  have four := Nat.mul_le_mul_left p d
  have lo := Nat.mul_le_mul_left m t
  have hi := Nat.mul_le_mul_left m r.le
  constructor <;> nlinarith only [one,two,three,four,lo,hi,s,Nat.zero_le (p*m)]

lemma tight {i : ℕ} (hi : i ≤ 300) (y : ℕ) : Close i y := by
  induction i generalizing y with
  | zero => exact initial (by decide) y
  | succ i ih =>
    by_cases h : i+1 ≤ 5
    · exact initial h y
    have t : i ≤ 300 := by omega
    have hp := prime_at t
    have c := ih t y
    have d := ih t (y / primeAt i)
    dsimp only [Close]
    rw [larger (by omega)]
    exact propagation hp.pos rfl (plain_split (gap_at t) hp y) c.1 c.2 d.1 d.2

end Density

/-! ## Arithmetic in 64-bit fields -/

namespace Density

def low (b x i : ℕ) := x / b^i % b
def radix : ℕ := 2^64
def prec (n : ℕ) : ℕ := 1 <<< (64*n)
def half : ℕ := 2 ^ 63
def copies (n : ℕ) := (prec n - 1) / (radix - 1)
def trim (m x : ℕ) := x % prec m
def offset (m x : ℕ) := x >>> (64*m)

def allLess (n a b : ℕ) : Bool :=
  let flag := half*copies n
  let d := trim n b + (half-1)*copies n - trim n a
  d &&& flag == flag

abbrev digit := low radix

lemma radix_ge : 1 < radix := by decide +kernel
lemma radix_pos : 0 < radix := by decide +kernel
lemma radix_half : radix = 2 * half := by decide +kernel
lemma prec_pow (n : ℕ) : prec n = radix^n := by
  rw [prec,radix,Nat.shiftLeft_eq,one_mul,pow_mul]

lemma digit_lt (x i : ℕ) : digit x i < radix := Nat.mod_lt _ radix_pos

lemma trim_digit (n x i : ℕ) (hi : i < n) : digit (trim n x) i = digit x i := by
  unfold digit low trim
  rw [prec_pow, show radix^n = radix^i * radix^(n-i) from
    (pow_add radix i (n-i)).symm ▸ by rw [Nat.add_sub_of_le hi.le]]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : n-i ≠ 0))]

lemma offset_digit (n x i : ℕ) : digit (offset n x) i = digit x (n+i) := by
  unfold digit low offset radix
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,pow_add (2^64) n i,
    ← pow_mul 2 64 n]

lemma digit_zero (x : ℕ) : digit x 0 = x % radix := by simp [digit,low]

lemma digit_succ (x i : ℕ) : digit x (i+1) = digit (x/radix) i := by
  unfold digit low
  rw [Nat.div_div_eq_div_mul,pow_succ']

lemma digit_mul (x q i : ℕ) (tiny : ∀ j ≤ i, q * digit x j < radix) :
    digit (q*x) i = q * digit x i := by
  have h := tiny 0 (Nat.zero_le i)
  rw [digit_zero] at h
  induction i generalizing x with
  | zero =>
    rw [digit_zero,digit_zero,← Nat.mul_mod_mod q x radix,Nat.mod_eq_of_lt h]
  | succ i ih =>
    have cut : q*x / radix = q*(x / radix) := by
      have e : q*x = q*(x%radix)+radix*(q*(x/radix)) := by
        rw [← mul_assoc radix, mul_comm radix q, mul_assoc q radix,
          ← mul_add,Nat.mod_add_div]
      rw [e,Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt h,zero_add]
    rw [digit_succ,cut,digit_succ]
    have small (j : ℕ) (hj : j ≤ i) : q*digit (x/radix) j < radix := by
      rw [←digit_succ]
      exact tiny _ (Nat.succ_le_succ hj)
    exact ih _ small (by simpa only [digit_zero] using small 0 (Nat.zero_le _))

lemma copies_zero : copies 0 = 0 := by simp [copies,prec_pow]

lemma copies_step_aux (n : ℕ) :
    prec n = copies n * (radix-1) + 1 ∧ copies (n+1) = 1 + radix * copies n := by
  suffices e : prec n = copies n * (radix-1) + 1 by
    refine ⟨e,?_⟩
    have h : prec (n+1) = radix * prec n := by rw [prec_pow,pow_succ',prec_pow]
    have k : prec (n+1) - 1 = (1 + radix*copies n) * (radix-1) := by
      rw [h,e,add_mul,one_mul,mul_assoc, mul_add radix,mul_one]
      have := radix_ge
      omega
    change (prec (n+1)-1)/(radix-1) = _
    rw [k,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt radix_ge)]
  have dvd : radix-1 ∣ prec n - 1 := by
    rw [prec_pow]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow radix 1 n
  rw [copies,Nat.div_mul_cancel dvd,Nat.sub_add_cancel]
  rw [prec_pow]
  exact Nat.one_le_pow _ _ radix_pos

lemma repeated (c n : ℕ) :
    c * copies (n+1) = c + radix * (c * copies n) := by
  rw [(copies_step_aux n).2,mul_add,mul_one,mul_left_comm c radix]

lemma head_digit {a : ℕ} (b : ℕ) (ha : a < radix) : digit (a + radix*b) 0 = a := by
  rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

lemma tail_digit {a : ℕ} (b i : ℕ) (ha : a < radix) :
    digit (a + radix*b) (i+1) = digit b i := by
  rw [digit_succ,Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt ha,zero_add]

lemma flags (n i : ℕ) (hi : i < n) : digit (half*copies n) i = half := by
  have h : half < radix := by decide +kernel
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [repeated]
    cases i with
    | zero => exact head_digit _ h
    | succ i => rw [tail_digit _ _ h]; exact ih i (by omega)

lemma trim_succ (n x : ℕ) :
    trim (n+1) x = digit x 0 + radix * trim n (x/radix) := by
  rw [digit_zero,trim,prec_pow,pow_succ',Nat.mod_mul,trim,prec_pow]
lemma lanes {n a b : ℕ} (ha : ∀ i < n, digit a i < half) (hb : ∀ i < n, digit b i < half) :
    trim n a ≤ trim n b + (half-1)*copies n ∧
    ∀ i < n, digit (trim n b + (half-1)*copies n - trim n a) i =
      digit b i + (half-1) - digit a i := by
  induction n generalizing a b with
  | zero => simp [trim,copies_zero,prec_pow,Nat.mod_one]
  | succ n ih =>
    obtain ⟨tail,values⟩ := ih (a:=a/radix) (b:=b/radix)
      (fun j hj => by rw [← digit_succ]; exact ha _ (Nat.succ_lt_succ hj))
      (fun j hj => by rw [← digit_succ]; exact hb _ (Nat.succ_lt_succ hj))
    have l := ha 0 (Nat.succ_pos n)
    have r := hb 0 (Nat.succ_pos n)
    have bound : digit b 0 + (half-1) - digit a 0 < radix := by rw [radix_half]; omega
    have le : digit a 0 ≤ digit b 0 + (half-1) := by omega
    rw [trim_succ,trim_succ,repeated]
    have move :
        digit b 0 + radix * trim n (b/radix) + (half-1 + radix*((half-1)*copies n)) =
        digit b 0 + (half-1) + radix*(trim n (b/radix) + (half-1)*copies n) := by ring
    rw [move]
    refine ⟨Nat.add_le_add le (Nat.mul_le_mul_left _ tail),?_⟩
    have sub (x y X Y : ℕ) (l : y ≤ x) (r : Y ≤ X) :
        x + radix*X - (y + radix*Y) = x-y + radix*(X-Y) := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left radix r
      omega
    rw [sub _ _ _ _ le tail]
    intro i hi
    cases i with
    | zero => exact head_digit _ bound
    | succ i => rw [tail_digit _ _ bound, values i (by omega),digit_succ,digit_succ]

lemma digit_bits (z i t : ℕ) (ht : t < 64) :
    (digit z i).testBit t = z.testBit (64*i+t) := by
  rw [digit,low,radix,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,add_comm]
  simp [ht]

lemma allLess_ok {n a b : ℕ} (ha : ∀ i < n, digit a i < half)
    (hb : ∀ i < n, digit b i < half) (ok : allLess n a b = true) :
    ∀ i < n, digit a i < digit b i := by
  intro i hi
  let v := trim n b + (half-1)*copies n - trim n a
  have e : v &&& (half*copies n) = half*copies n := beq_iff_eq.mp ok
  have flag : (half * copies n).testBit (64*i+63) = true := by
    rw [← digit_bits _ _ _ (by decide),flags n i hi]
    exact (by decide +kernel : half.testBit 63 = true)
  have hh := congrArg (fun x : ℕ => x.testBit (64*i+63)) e
  change (v &&& (half*copies n)).testBit _ = _ at hh
  rw [Nat.testBit_and,flag,Bool.and_true,← digit_bits _ _ _ (by decide),
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hh
  have ge : half ≤ digit v i := by
    by_contra! bad
    change digit v i / half % 2 = 1 at hh
    rw [Nat.div_eq_of_lt bad] at hh
    rw [Nat.zero_mod] at hh
    exact Nat.zero_ne_one hh
  have eq : digit v i = _ := (lanes ha hb).2 i hi
  have hp : 0 < half := by decide +kernel
  omega


end Density

/-! ## A packed sieve for all cutoffs below 65536 -/

namespace Density

/-- A one-bit flag at every multiple of p. -/
def periodic (p : ℕ) :=
  let n := 65536/p + 1
  (prec (p*n) - 1)/(prec p - 1)

/-- One bit in each 64-bit field, set exactly for the positive surviving integers. -/
def alive : ℕ → ℕ :=
  Nat.rec (radix * copies 65535) fun i z =>
    z &&& (copies 65536 ^^^ periodic (primeAt i))

/-- One convolution counts all prefixes. -/
def prefixes (i : ℕ) := trim 65536 (alive i * copies 65536)

def bucket (n : ℕ) :=
  let k := n.log2 - 2
  4*k + (n >>> k)

def first (b : ℕ) := if b < 4 then b else (4+b%4) <<< (b/4-1)
def pick (data b z : ℕ) := (data >>> (64*b + 32*z)) % (2^32)
def segment (a n x : ℕ) := trim n (offset a x)

def pass (a n r z x : ℕ) : Bool :=
  let lhs := 1000000000 * segment a n x
  let rhs := r * segment a n (prefixes 0) + (1 + 1000000000*z) * copies n
  allLess n lhs rhs

def rowScan (i data : ℕ) : Bool :=
  let x := prefixes i
  every (fun b =>
    let a := first b
    let n := first (b+1)-a
    pass a n (pick data b 0) 0 x && pass a n (pick data b 1) 1 x &&
    decide (pick data (b+1) 0 ≤ pick data b 0) &&
    decide (pick data (b+1) 1 ≤ pick data b 1)) 60

end Density

/-! ## Positions of the surviving bits -/

namespace Density
open scoped Classical

lemma extract (x y z i : ℕ) :
    digit (x &&& (y ^^^ z)) i = digit x i &&& (digit y i ^^^ digit z i) := by
  have h (k : ℕ) : (x &&& (y ^^^ z)) / 2^k =
      (x/2^k) &&& ((y/2^k) ^^^ (z/2^k)) := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_div_two_pow,Nat.testBit_and,Nat.testBit_xor]
  unfold digit low radix
  rw [← pow_mul,h,Nat.and_mod_two_pow,Nat.xor_mod_two_pow]

lemma small_digits {i n : ℕ} (h : i < n) (x y : ℕ) :
    digit (x + radix^n*y) i = digit x i := by
  rw [← trim_digit n _ i h, ← trim_digit n x i h]
  simp only [trim,prec_pow,Nat.add_mul_mod_self_left]

lemma higher_digits {x n : ℕ} (h : x < radix^n) (y i : ℕ) :
    digit (x + radix^n*y) (n+i) = digit y i := by
  unfold digit low
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pow_pos radix_pos _),
    Nat.div_eq_of_lt h,zero_add]

def geometric (b n : ℕ) := (b^n-1)/(b-1)

lemma geometric_succ {b : ℕ} (hb : 1 < b) (n : ℕ) :
    geometric b (n+1) = 1 + b*geometric b n := by
  have eq : geometric b n * (b-1) = b^n-1 := by
    unfold geometric
    apply Nat.div_mul_cancel
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow b 1 n
  have t : b^n = geometric b n * (b-1) + 1 := by
    rw [eq,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have w : b^(n+1) - 1 = (1 + b*geometric b n)*(b-1) := by
    rw [pow_succ',t,add_mul,one_mul,mul_assoc,mul_add b,mul_one]
    omega
  unfold geometric at *
  rw [w,Nat.mul_div_cancel _ (by omega)]

lemma period_digit {p : ℕ} (hp : 0 < p) (n i : ℕ) (hi : i < p*n) :
    digit (geometric (radix^p) n) i = if p ∣ i then 1 else 0 := by
  have one : 1 < radix^p :=
    lt_of_eq_of_lt (pow_zero radix).symm (Nat.pow_lt_pow_right radix_ge hp)
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [geometric_succ one]
    rcases lt_or_ge i p with h|h
    · rw [small_digits h]
      by_cases hz : i = 0
      · subst i; rw [if_pos (dvd_zero p),digit_zero,Nat.mod_eq_of_lt radix_ge]
      rw [if_neg (fun w => hz (Nat.eq_zero_of_dvd_of_lt w h))]
      have l : 1 < radix^i := lt_of_eq_of_lt (pow_zero radix).symm
        (Nat.pow_lt_pow_right radix_ge (Nat.pos_of_ne_zero hz))
      unfold digit low
      rw [Nat.div_eq_of_lt l,Nat.zero_mod]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [higher_digits one]
      simp only [Nat.dvd_add_right (dvd_refl p)]
      exact ih j (by rw [Nat.mul_succ] at hi; omega)

lemma periodic_ok {p : ℕ} (hp : 0 < p) {i : ℕ} (hi : i < 65536) :
    digit (periodic p) i = if p ∣ i then 1 else 0 := by
  dsimp only [periodic]
  rw [prec_pow,prec_pow,pow_mul]
  exact period_digit hp _ _ (hi.trans (Nat.lt_mul_div_succ 65536 hp))

lemma constant_digit {c n i : ℕ} (hc : c < radix) (hi : i < n) :
    digit (c*copies n) i = c := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [repeated]
    cases i with
    | zero => exact head_digit _ hc
    | succ i => rw [tail_digit _ _ hc]; exact ih (by omega)

lemma ones_digit {n i : ℕ} (hi : i < n) : digit (copies n) i = 1 := by
  simpa only [one_mul] using constant_digit radix_ge hi

lemma alive_digit {i : ℕ} (h : i ≤ 300) {m : ℕ} (hm : m < 65536) :
    digit (alive i) m = if 0 < m ∧ Rough (primeAt i) m then 1 else 0 := by
  induction i with
  | zero =>
    change digit (radix * copies 65535) m = _
    cases m with
    | zero => rw [digit_zero,Nat.mul_mod_right]; simp
    | succ m =>
      have r : Rough (primeAt 0) (m+1) := by
        rw [show primeAt 0 = 2 by decide +kernel]
        exact fun q hq _ => hq.two_le
      rw [if_pos ⟨Nat.succ_pos _,r⟩,digit_succ,Nat.mul_div_cancel_left _ radix_pos]
      exact ones_digit (by omega)
  | succ i ih =>
    have u : i ≤ 300 := by omega
    have hp := prime_at u
    change digit (alive i &&& (copies 65536 ^^^ periodic (primeAt i))) m = _
    rw [extract,ih u,ones_digit hm,periodic_ok hp.pos hm,next_rough (gap_at u) hp]
    split_ifs <;> first | rfl | exfalso; tauto

end Density

/-! ## Recovering all prefix counts -/

namespace Density
open Finset
open scoped Classical

lemma digit_add (x y i : ℕ) (h : ∀ j ≤ i, digit x j + digit y j < radix) :
    digit (x+y) i = digit x i + digit y i := by
  have b := h 0 (by omega)
  rw [digit_zero,digit_zero] at b
  induction i generalizing x y with
  | zero => rw [digit_zero,digit_zero,digit_zero,Nat.add_mod,Nat.mod_eq_of_lt b]
  | succ i ih =>
    have split : x+y = (x%radix + y%radix) + radix*(x/radix+y/radix) := by
      rw [mul_add]
      have := Nat.mod_add_div x radix
      have := Nat.mod_add_div y radix
      omega
    have z : (x+y)/radix = x/radix+y/radix := by
      conv_lhs => rw [split]
      rw [Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt b,zero_add]
    rw [digit_succ,digit_succ,digit_succ,z]
    have t (j) (hj : j ≤ i) : digit (x/radix) j + digit (y/radix) j < radix := by
      rw [← digit_succ,← digit_succ]
      exact h _ (by omega)
    exact ih _ _ t (by simpa only [digit_zero] using t 0 (by omega))

lemma shifted_digit (x j : ℕ) : digit (radix*x) (j+1) = digit x j := by
  rw [digit_succ,Nat.mul_div_cancel_left _ radix_pos]

lemma convolution (x n j : ℕ) (hj : j < n) :
    digit (x * copies n) j = digit (x + radix*(x*copies n)) j := by
  have r : copies n * radix + 1 = copies n + radix^n := by
    have u := (copies_step_aux n).1
    rw [prec_pow, Nat.mul_sub,mul_one] at u
    have := Nat.mul_le_mul_left (copies n) (show 1 ≤ radix from radix_pos)
    rw [mul_one] at this
    omega
  have w : x + radix*(x*copies n) = x*copies n + radix^n*x := by
    calc
      _ = x * (copies n * radix + 1) := by ring
      _ = _ := by rw [r]; ring
  rw [w,small_digits hj]

lemma count_le (p y : ℕ) : plain p y ≤ y := by
  have u := card_le_card (filter_subset (Rough p) (Icc 1 y))
  rw [Nat.card_Icc] at u
  exact (show plain p y ≤ y+1-1 from u).trans (by omega)

lemma prefix_digit {i : ℕ} (h : i ≤ 300) {n : ℕ} (hn : n < 65536) :
    digit (prefixes i) n = plain (primeAt i) n := by
  rw [prefixes,trim_digit _ _ _ hn]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let x := alive i
    let v := alive i * copies 65536
    have l (j : ℕ) (hj : j ≤ n) : digit x j ≤ 1 := by
      dsimp [x]
      rw [alive_digit h (by omega)]
      split <;> omega
    have lower (j : ℕ) (hj : j ≤ n) : digit (radix*v) j ≤ j := by
      cases j with
      | zero => rw [digit_zero,Nat.mul_mod_right]
      | succ j =>
        rw [shifted_digit]
        change digit (alive i*copies 65536) j ≤ _
        rw [ih j (by omega) (by omega)]
        exact (count_le _ _).trans (by omega)
    have add (j : ℕ) (hj : j ≤ n) : digit x j + digit (radix*v) j < radix := by
      have m : 65537 < radix := by decide +kernel
      have := l j hj
      have := lower j hj
      omega
    rw [convolution _ _ _ hn, digit_add _ _ _ add,alive_digit h hn]
    cases n with
    | zero =>
      rw [digit_zero,Nat.mul_mod_right]
      simp [plain,box]
    | succ n =>
      rw [shifted_digit,ih n (by omega) (by omega),cum_plain h,cum_plain h,cum_add]
      rw [add_comm]
      simp [rough_wheel h]

lemma index_digit {n : ℕ} (hn : n < 65536) : digit (prefixes 0) n = n := by
  rw [prefix_digit (by decide) hn]
  have t : box n (Rough (primeAt 0)) = Icc 1 n := by
    ext m
    simp only [in_box,mem_Icc,rough_wheel (by decide : 0 ≤ 300),
      show wheel 0 = 1 by rfl,Nat.gcd_one_left,and_true]
  rw [plain,t,Nat.card_Icc,Nat.add_sub_cancel]

end Density

/-! ## Verifying the simultaneous inequalities -/

namespace Density

lemma digit_segment {k n : ℕ} (h : k < n) (a x : ℕ) :
    digit (segment a n x) k = digit x (a+k) := by
  rw [segment,trim_digit _ _ _ h,offset_digit]

lemma pass_ok {j a n r z : ℕ} (hj : j ≤ 300) (ha : a+n ≤ 65536)
    (hr : r < 2^32) (hz : z ≤ 1)
    (ok : pass a n r z (prefixes j) = true) (k : ℕ) (hk : k < n) :
    (plain (primeAt j) (a+k)-z)*1000000000 ≤ (a+k)*r := by
  let x := segment a n (prefixes j)
  let y := segment a n (prefixes 0)
  let extra := 1 + 1000000000*z
  let A := 1000000000*x
  let B := r*y + extra*copies n
  have wide : 300000000000000 < half := by decide +kernel
  have headroom := radix_half
  have l1 (u : ℕ) (hu : u < n) : digit x u = plain (primeAt j) (a+u) := by
    dsimp [x]
    rw [digit_segment hu,prefix_digit hj (by omega)]
  have l2 (u : ℕ) (hu : u < n) : digit y u = a+u := by
    dsimp [y]
    rw [digit_segment hu,index_digit (by omega)]
  have smL (u : ℕ) (hu : u < n) : 1000000000 * digit x u < half := by
    rw [l1 u hu]
    have := count_le (primeAt j) (a+u)
    omega
  have smR (u : ℕ) (hu : u < n) : r * (a+u) + extra < half := by
    have m := Nat.mul_le_mul_right (a+u) hr.le
    dsimp [extra]
    omega
  have L (u : ℕ) (hu : u < n) : digit A u = 1000000000 * digit x u :=
    digit_mul _ _ _ (fun v hv => by have := smL v (by omega); omega)
  have R (u : ℕ) (hu : u < n) : digit (r*y) u = r*(a+u) := by
    rw [digit_mul, l2 u hu]
    intro v hv
    rw [l2 v (by omega)]
    have := smR v (by omega)
    omega
  have F (u : ℕ) (hu : u < n) : digit (extra*copies n) u = extra :=
    constant_digit (by dsimp [extra]; omega) hu
  have M (u : ℕ) (hu : u < n) : digit B u = r*(a+u)+extra := by
    dsimp [B]
    rw [digit_add,R u hu,F u hu]
    intro v hv
    rw [R v (by omega),F v (by omega)]
    have := smR v (by omega)
    omega
  have pL (u : ℕ) (hu : u < n) : digit A u < half := by rw [L u hu]; exact smL u hu
  have pR (u : ℕ) (hu : u < n) : digit B u < half := by rw [M u hu]; exact smR u hu
  have fact := allLess_ok pL pR ok k hk
  rw [L k hk,M k hk,l1 k hk,mul_comm r] at fact
  dsimp [extra] at fact
  omega

end Density

/-! ## Certified rates for the short intervals -/

namespace Density

/-- For each of the first 31 sieve depths, each of 60 intervals has two
upper estimates per billion. The second estimate omits the input 1. -/
def bins (i : ℕ) : ℕ :=
  (0x69d2a8d069d67ac069d2a8d069d67ac069d2a8d069d67ac069d2a8d069d67ac069df4c0069e7bc306a6752a06a7141c06b0a33b06b161f006ce9dc106cf8b2c06de507906df5ed206fbfe6d06fd3c4a072557e70726d193074524560746fb230761341507634ea7077e696c0780cdc807a00d5807a3084807c830e707cbdc2207da7db307deadf607f329f207f81a83080f2cf108149e8a082d5dc608347c92083fb51a084838ed085a4b330863ac17086642470871c1f3086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470872733f086642470883d3b70866424709ef21ab086642470bebc200086642470ee6b2800866424713de4356086642471dcd6500086642473b9aca00086642473b9aca0006af126b06af4f8a06af126b06af4f8a06af126b06af4f8a06af126b06af4f8a06af126b06af4f8a06b2412206b2e01406bb112006bbcfd506d42e4406d51baf06e1c5a106e2cbd906fd3c4a06fe7a280726d19307284b3f0746fb230748d1f107634ea7076569390780cdc80783322507a3084807a6033907cbdc2207cf875c07deadf607e2de3907f81a8307fd0b1408149e8a081a102208347c92083b9b5e084838ed0850bcc10863ac17086d0cfb0871c1f3087d419e0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f087ff72b0872733f0883d3b70872733f09ef21ab0872733f0bebc2000872733f0ee6b2800872733f13de43560872733f1dcd65000872733f3b9aca000872733f3b9aca0006c1eec306c22be106c1eec306c22be106c1eec306c22be106c1eec306c22be106c1eec306c22be106c1eec306c22be106c63dbb06c6fc7006dbf7d506dce4ad06e6f25f06e7f78a070062eb0701977e07284b3f0729c4eb0748d1f1074aa8be07656939076783cb078332250785968107a6033907a8fe2907cf875c07d3329707e2de3907e70e7c07fd0b140801fba6081a1022081f81bb083b9b5e0842ba290850bcc108594095086d0cfb08766ddf087d419e0888c14a087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b088d7b16087ff72b09ef21ab087ff72b0bebc200087ff72b0ee6b280087ff72b13de4356087ff72b1dcd6500087ff72b3b9aca00087ff72b3b9aca0006d5827506d5bf9306d5827506d5bf9306d5827506d5bf9306d5827506d5bf9306d5827506d5bf9306d5827506d5bf9306d5827506d5bf9306e5384306e6251b06ef1bb206f020dc07053538070669cb0729c4eb072b3e96074aa8be074c7f8b076783cb07699e5d078596810787fadd07a8fe2907abf91a07d3329707d6ddd107e70e7c07eb3ebf0801fba60806ec37081f81bb0824f3540842ba290849d8f5085940950861c46808766ddf087fcec30888c14a089440f6088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b16089aff02088d7b1609ef21ab088d7b160bebc200088d7b160ee6b280088d7b1613de4356088d7b161dcd6500088d7b163b9aca00088d7b163b9aca0006eac63506eb036c06eac63506eb036c06eac63506eb036c06eac63506eb036c06eac63506eb036c06eac63506eb036c06eac63506eb036c06f0526006f13f3806f84e6806f954a0070b3c18070c70ab072b3e96072cb842074c7f8b074e565907699e5d076bb8ef0787fadd078a5f3a07abf91a07aef40a07d6ddd107da890b07eb3ebf07ef6f030806ec37080bdcc90824f354082a64ec0849d8f50850f7c00861c468086a483c087fcec308892fa7089440f6089fc0a1089aff0208a882ee089aff0208a882ee089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0208ab25c0089aff0209ef21ab089aff020bebc200089aff020ee6b280089aff0213de4356089aff021dcd6500089aff023b9aca00089aff023b9aca00070089080700c63f070089080700c63f070089080700c63f070089080700c63f070089080700c63f070089080700c63f070089080700c63f070089080700c63f0702a42107039b000712778b0713ac1e072e31ee072fab9a074e565907502d26076bb8ef076dd381078a5f3a078cc39607aef40a07b1eefb07da890b07de344607ef6f0307f39f46080bdcc90810cd5a082a64ec082fd6850850f7c00858168c086a483c0872cc1008892fa70892908c089fc0a108ab404d08a882ee08b606d908a882ee08b606d908ab25c008bc59a408ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c008bf2fd908ab25c009ef21ab08ab25c00bebc20008ab25c00ee6b28008ab25c013de435608ab25c01dcd650008ab25c03b9aca0008ab25c03b9aca0007177df20717bb2907177df20717bb2907177df20717bb2907177df20717bb2907177df20717bb2907177df20717bb2907177df20717bb2907177df20717bb2907177df20717bb29071c1c24071d50b70734189d0735924907502d26075203f4076dd381076fee13078cc396078f27f207b1eefb07b4e9eb07de344607e1df8007f39f4607f7cf890810cd5a0815bdeb082fd6850835481d0858168c085f35570872cc10087b4fe40892908c089bf17008ab404d08b6bff808b606d908c38ac508b606d908c38ac508bc59a408cd8d8708bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd908d6457408bf2fd909ef21ab08bf2fd90bebc20008bf2fd90ee6b28008bf2fd913de435608bf2fd91dcd650008bf2fd93b9aca0008bf2fd93b9aca00073099d20730d709073099d20730d709073099d20730d709073099d20730d709073099d20730d709073099d20730d709073099d20730d709073099d20730d709073099d20730d709073099d20730d709073fe5fb07415fa70753dac10755b18f076fee13077208a5078f27f207918c4f07b4e9eb07b7e4dc07e1df8007e58abb07f7cf8907fbffcc0815bdeb081aae7d0835481d083ab9b6085f355708665423087b4fe40883d3b7089bf17008a5525408b6bff808c23fa408c38ac508d10eb008c38ac508d10eb008cd8d8708dec16b08d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457408ed5b1008d6457409ef21ab08d645740bebc20008d645740ee6b28008d6457413de435608d645741dcd650008d645743b9aca0008d645743b9aca00074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074bf47e074c31a9074d2d05074ea6b0075b35f7075d0cc50774233707763dc907918c4f0793f0ab07b7e4dc07badfcc07e58abb07e935f507fbffcc0800300f081aae7d081f9f0e083ab9b608402b4f08665423086d72ee0883d3b7088c578b08a5525408aeb33808c23fa408cdbf4f08d10eb008de929c08d10eb008de929c08dec16b08f1ce2c08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b10090470ab08ed5b1009ef21ab08ed5b100bebc20008ed5b100ee6b28008ed5b1013de435608ed5b101dcd650008ed5b103b9aca0008ed5b103b9aca00076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0768d116076893fb0769ec63077c8d7f077ea811079655080798b96407badfcc07bddabd07e935f507ece12f0800300f08046052081f9f0e08248f9f08402b4f08459ce7086d72ee087491ba088c578b0894db5f08aeb33808b8141c08cdbf4f08d93efb08de929c08ec168808de929c08ec168808f1ce2c09058b89090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab091b8646090470ab09ef21ab090470ab0bebc200090470ab0ee6b280090470ab13de4356090470ab1dcd6500090470ab3b9aca00090470ab3b9aca000787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e60787d9c8078816e607892ceb078b477d079fe67907a24ad607bddabd07c0d5ad07ece12f07f08c6a080460520808909508248f9f0829803108459ce7084b2803087491ba087bb0860894db5f089d5f3208b8141c08c1750008d93efb08e4bea608ec168808fa18ad08ec168808fb094b09058b89091948e6091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609329be2091b864609ef21ab091b86460bebc200091b86460ee6b280091b864613de4356091b86461dcd6500091b86463b9aca00091b86463b9aca0007a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07a851dc07a88efb07ae40a307b0a50007c3d09e07c6cb8e07f08c6a07f43e0f08089095080cc0d808298031082e70c2084b28030850be5a087bb0860882cf51089d5f3208a5e30608c1750008cad5e408e4bea608f03e5208fa18ad09085ecb08fb094b090c10f3091948e6092d064309329be20949b17d09329be20949b17d09329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be2095134f509329be209ef21ab09329be20bebc20009329be20ee6b28009329be213de435609329be21dcd650009329be23b9aca0009329be23b9aca0007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007caf00107cb2d2007cfbc6007d2b75007f43e0f07f7f709080cc0d80810f11b082e70c2083361530850be5a085654b00882cf510889ee1d08a5e30608ae66da08cad5e408d436c908f03e5208fbe8c809085ecb0916a4e9090c10f3091d189a092d06430940c3a00949b17d0960c7180949b17d0960c718095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f50971e185095134f509ef21ab095134f50bebc200095134f50ee6b280095134f513de4356095134f51dcd6500095134f53b9aca00095134f53b9aca0007f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07f0e5ce07f122ed07ff68fd080321f70810f9ff081521f708336153083851e5085654b0085beb060889ee1d08910ce808ae66da08b6eaae08d436c908dd97ad08fbe8c80907957f0916a4e90924eb06091d189a092e20420940c3a0095480fd0960c7180977dcb30960c7180977dcb30971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509928e140971e18509ef21ab0971e1850bebc2000971e1850ee6b2800971e18513de43560971e1851dcd65000971e1853b9aca000971e1853b9aca0008184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f08184a510818876f081d81e40821b227083851e5083d4276085beb060861c46808910ce808982bb408b6eaae08bf6e8108dd97ad08e6f8910907957f091342360924eb0609333124092e2042093f27e9095480fd09683e5a0977dcb3098ef24f0977dcb30992be0f09928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409b33aa409928e1409ef21ab09928e140bebc20009928e140ee6b28009928e1413de435609928e141dcd650009928e143b9aca0009928e143b9aca000844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f0844484b0844075f084723990861c4680867ba4908982bb4089f4a7f08bf6e8108c7f25508e6f89108f0597509134236091eeeed0933312409417742093f27e909502f9009683e5a097bfbb7098ef24f09a607ea0992be0f09afeafd09b33aa409d3e73309b33aa409d3e73309b33aa409d3e73309b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409e6252b09b33aa409ef21ab09b33aa40bebc20009b33aa40ee6b28009b33aa413de435609b33aa41dcd650009b33aa43b9aca0009b33aa43b9aca0008753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608753a1b08757b0608776928087cd7c7089f4a7f08a6694b08c7f25508d0762908f0597508f9ba59091eeeed092a9ba409417742094fbd6009502f9009613738097bfbb7098fb91409a607ea09bd1d8509afeafd09cd17eb09d3e73309f493c309d3e73309f493c309d3e73309f493c309e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0a1c102c09e6252b0bebc20009e6252b0ee6b28009e6252b13de435609e6252b1dcd650009e6252b3b9aca0009e6252b3b9aca0008aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08aa882d08aac9db08b4a6e208bbc5ae08d0762908d8f9fc08f9ba5909031b3d092a9ba40936485b094fbd60095e037d0961373809723edf098fb91409a3767109bd1d8509d4332109cd17eb09ea44d909f493c30a15405309f493c30a15405309f493c30a1540530a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0a51fb2d0a1c102c0bebc2000a1c102c0ee6b2800a1c102c13de43560a1c102c1dcd65000a1c102c3b9aca000a1c102c3b9aca0008e2873008e2c81c08e2873008e2c81c08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08e28e4608e2e51b08ea01a408f2857809031b3d090c7c220936485b0941f512095e037d096c499b09723edf0983468709a3767109b733ce09d4332109eb48bc09ea44d90a0771c70a1540530a35ece20a1540530a35ece20a1540530a3e9ab80a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0a87e62e0a51fb2d0bebc2000a51fb2d0ee6b2800a51fb2d13de43560a51fb2d1dcd65000a51fb2d3b9aca000a51fb2d3b9aca000921ed8309222e6f0921ed8309222e6f092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd8092262fa0922bdd809289ece0931ffb20941f512094da1c8096c499b097a8fb90983468709944e2e09b733ce09caf12b09eb48bc0a025e570a0771c70a249eb50a35ece20a5699720a35ece20a5699720a3e9ab80a6e49c00a87e62e0abdd12f0a87e62e0abdd12f0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0ac8624b0a87e62e0bebc2000a87e62e0ee6b2800a87e62e13de43560a87e62e1dcd65000a87e62e3b9aca000a87e62e3b9aca00096e83bf096ec4ab096e83bf096ec4ab096f71b4096fcccc096f71b4096fcccc096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa19409702742096fa194097027420970a7ed097c54a40988d5d609971bf409944e2e09a555d609caf12b09deae880a025e570a1973f30a249eb50a41cba30a5699720a7746020a5699720a7746020a6e49c00a9df8c80abdd12f0af3bc300abdd12f0af3bc300ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0b150fb10ac8624b0bebc2000ac8624b0ee6b2800ac8624b13de43560ac8624b1dcd65000ac8624b3b9aca000ac8624b3b9aca0009c2f68b09c3377609c3582809c3a58e09c3ead909c445a709c3ead909c445a709c4bf5809c5450609c543d809c5d45a09c5f03109c6920409c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c6ab2609c5f03109c825c509c5f03109d06c9309deae8809f26be50a1973f30a30898e0a41cba30a5ef8900a7746020a97f2910a7746020a97f2910a9df8c80acda7d00af3bc300b29a7300af3bc300b29a7300b150fb10b61bd160b150fb10b61bd160b150fb10b61bd160b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10b9abcda0b150fb10bebc2000b150fb10ee6b2800b150fb113de43560b150fb11dcd65000b150fb13b9aca000b150fb13b9aca000a33323f0a33734e0a33323f0a337ca90a340ac30a3461970a3424e50a348d550a3466520a34ecd40a3508d30a3599560a3674b80a37168b0a3674b80a37168b0a37ace50a38b3140a37ace50a38b3140a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a399dd60a3821bd0a41615a0a4d0b170a6395080a5ef8900a7c257e0a97f2910ab89f210a97f2910ab9cc2b0acda7d00afd56d80b29a7300b5f92310b29a7300b60774a0b61bd160bae6a7c0b61bd160bae6a7c0b61bd160bae6a7c0b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0c21c5700b9abcda0ee6b2800b9abcda13de43560b9abcda1dcd65000b9abcda3b9aca000b9abcda3b9aca000ac36c020ac3aced0ac36c020ac3aced0ac3daf40ac431c80ac427170ac48f870ac427170ac48f870ac427170ac4c5140ac4f1860ac593110ac600b50ac6eda30ac70e610ac814900ac70e610ac814900ac79d990ac9199f0ac79d990ac9199f0ac79d990ac9199f0ac875a30aca9b950ac875a30aca9b950ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30acae5220ac875a30ad446bc0ac8e1240ae187b90af9f8400b1aa4d00af9f8400b1aa4d00afd56d80b2d05e00b5f92310b957d320b60774a0b9fc7cb0bae6a7c0bfb17e20bae6a7c0bfb17e20bae6a7c0c01b6810c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ca8ce050c21c5700ee6b2800c21c57013de43560c21c5701dcd65000c21c5703b9aca000c21c5703b9aca000b6f59ba0b6f9aa50b6f59ba0b6f9aa50b6fb51c0b70143f0b6fb6cc0b70272a0b6ff0230b7071ba0b6ff3520b707fb00b6ff3fd0b70aedd0b704ba90b7138970b71183c0b7216c70b71183c0b7216c70b72542c0b73d0320b72542c0b73d0320b72542c0b7430510b73abb70b75f1f50b73abb70b75f1f50b75c3360b78fc880b75c3360b78fc880b75c3360b79fff90b75c3360b7a30830b78595d0b7fa7470b7881fe0b8066d10b7881fe0b8066d10b7881fe0b8066d10b7881fe0b8066d10b7881fe0b8066d10b7881fe0b8066d10b7881fe0b8066d10b7881fe0b8066d10b7caa7f0b9d570e0b7caa7f0b9d570e0b7caa7f0ba02c280b986ef20bcc82db0b9fc7cb0bdf184d0bfb17e20c47c5470bfb17e20c47c5470c01b6810c6f7d060ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050d2fd69b0ca8ce050ee6b2800ca8ce0513de43560ca8ce051dcd65000ca8ce053b9aca000ca8ce053b9aca000c630ee40c6352660c631cd90c63698b0c6336ad0c63945e0c63530e0c63c36c0c636d390c63eed10c6390de0c6429ea0c63c4440c647f240c63e78c0c64b9a30c6414d50c6504bb0c6451180c6568a70c64a53a0c65f4280c6522eb0c66c4910c6522eb0c66c4910c65f3100c681db10c65f3100c6854930c678e600c6b11cb0c678e600c6b14cb0c67afe40c6c3e490c67afe40c6c3e490c6c39f30c72861b0c6c39f30c7302f00c6d66ef0c75ee6b0c6de1210c780b8f0c72de8c0c818e2c0c72de8c0c818e2c0c72de8c0c818e2c0c72de8c0c818e2c0c72de8c0c84979c0c72de8c0c84979c0c72de8c0c925ae30c72de8c0c925ae30c72de8c0ca314370c72de8c0ca314370c9472ad0ce120130c9472ad0ce120130c9472ad0ce120130d2fd69b0db6df300d2fd69b0db6df300d2fd69b0db6df300d2fd69b0de16aa90d2fd69b0de16aa90d2fd69b0de16aa90d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0df334ba0d2fd69b0ee6b2800d2fd69b13de43560d2fd69b1dcd65000d2fd69b3b9aca000d2fd69b3b9aca000d9fdc110da01ff70d9fe1dd0da031090d9fe9f70da048e50d9ff6190da06c9e0d9fff000da086d30da00a400da0a7f50da01ad00da0d8b90da032510da11def0da043e40da151ae0da05b6e0da196fc0da07c960da1f89b0da0a89e0da27a420da0cae10da2df230da0f8950da365b40da1389a0da422360da198b80da53d380da1ce290da5da930da239230da7158f0da29bfe0da838a50da37ad10daac8bb0da3e64b0dac05310da46cd10dad914a0da51a110daf8f6a0da746ab0db5f64a0da746ab0db5f64a0da930760dbb98760da930760dbc40080dac66960dc50d2b0dac66960dc8cc980db2e8f30dd837af0db2e8f30dd837af0db2e8f30dea5cfc0db2e8f30dea5cfc0dc728430e13d5a90dc728430e13d5a90dc728430e13d5a90dc728430e3de7c60dc728430e3de7c60dc728430e5cd1100de16aa90eb270ef0de16aa90eb270ef0de16aa90ee6b2800df334ba0f3f69420df334ba0f3f69420df334ba0f61c0850df334ba0f61c0850df334ba0f8c8dbe0df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba0faf78870df334ba13de43560df334ba1dcd65000df334ba3b9aca000df334ba3b9aca000fe4feb10fe5423e0fe4feb10fe54cd50fe4feb10fe55ba90fe4feb10fe571e50fe4feb10fe581b50fe4feb10fe596f10fe4feb10fe5b4700fe4feb10fe5e0fd0fe4feb10fe600930fe4feb10fe62b580fe4feb10fe666650fe4feb10fe6becc0fe4feb10fe6fdcf0fe4feb10fe751a90fe4feb10fe7c6bc0fe4feb10fe87c1d0fe4feb10fe8fa810fe4feb10fe9a2c40fe4feb10fea8dd50fe4feb10febed5a0fe4feb10fecd6fa0fe4feb10fee34560fe4feb10fefe3e00fe4feb10ff2b7a70fe4feb10ff481d80fe4feb10ff787ad0fe4feb10ffaf4490fe4feb10fffee9a0fe4feb11003604d0fe4feb11007d4b00fe4feb1100df3d60fe4feb1101bff3f0fe4feb1102333570fe4feb1102c93700fe4feb1103947a60fe4feb1104b77af0fe4feb1105a0a1c0fe4feb11067aaae0fe4feb1108456d20fe4feb1109948750fe4feb1109c730d0fe4feb11107a76e0fe4feb11107a76e0fe4feb11107a76e0fe4feb1114df8950fe4feb111627aeb0fe4feb11223fab30fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb112d290a20fe4feb113de43560fe4feb11dcd65000fe4feb13b9aca000fe4feb13b9aca0013de2f7713de70bf13de2f7713de785113de2f7713de82e913de2f7713de92cc13de2f7713de9e2713de2f7713dead4b13de2f7713dec27613de2f7713dee24013de2f7713def8ed13de2f7713df173f13de2f7713df419313de2f7713df810813de2f7713dfae7d13de2f7713dfeb1f13de2f7713e03f7713de2f7713e0bea713de2f7713e118ef13de2f7713e192c513de2f7713e23b6613de2f7713e337ce13de2f7713e3ee2013de2f7713e4e1a713de2f7713e62ded13de2f7713e82b0a13de2f7713e98da413de2f7713eb7dc513de2f7713ee155c13de2f7713f1f06813de2f7713f4d18a13de2f7713f8af6813de2f7713fd902813de2f7714058a0813de2f77140aaf3e13de2f771412f86d13de2f77141cabd113de2f77142abf8913de2f771436b84313de2f771447226a13de2f771455f09713de2f771476177f13de2f771485069813de2f7714addd9813de2f7714cad55a13de2f7714f1323813de2f77152668b613de2f7715752a0013de2f7715752a0013de2f7715f5a8bd13de2f7715f5a8bd13de2f7716ecc3d913de2f7716ecc3d913de2f7716ecc3d913de2f77198b7b2513de2f77198b7b2513de2f77198b7b2513de2f77198b7b2513de2f77198b7b2513de2f771dcd650013de2f773b9aca0013de2f773b9aca001dcd47331dcd87101dcd47331dcd8cbd1dcd47331dcd94af1dcd47331dcda09b1dcd47331dcda91f1dcd47331dcdb4791dcd47331dcdc45d1dcd47331dcddc341dcd47331dcded3b1dcd47331dce03ef1dcd47331dce23b81dcd47331dce53641dcd47331dce75711dcd47331dcea2d71dcd47331dcee2661dcd47331dcf41b91dcd47331dcf85cf1dcd47331dcfe0941dcd47331dd05fa51dcd47331dd11e361dcd47331dd1a64f1dcd47331dd25bbe1dcd47331dd359b11dcd47331dd4d67d1dcd47331dd5e6661dcd47331dd750d41dcd47331dd94c001dcd47331ddc44431dcd47331dde62f21dcd47331de1360e1dcd47331de529811dcd47331deb14b61dcd47331def4d8f1dcd47331df4ecd21dcd47331dfcc8371dcd47331e0889811dcd47331e10e94b1dcd47331e1c0c501dcd47331e2b95a81dcd47331e42c5141dcd47331e533e5a1dcd47331e6918b21dcd47331e877a321dcd47331eb4969c1dcd47331ed47a241dcd47331efe92001dcd47331f38b2f41dcd47331f8e2eb51dcd47331fca05561dcd4733201845631dcd47332082f9d21dcd4733211d1ae41dcd4733220f4edc1dcd4733220f4edc1dcd473323c346001dcd473323c346001dcd473327bc86ab1dcd473327bc86ab1dcd47333b9aca001dcd47333b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca003b9a8e653b9aca00 >>> (3840*i)) % (2^3840)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 9000 in
lemma rows0 : every (fun j => rowScan (0+j) (bins (0+j))) 6 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 9000 in
lemma rows6 : every (fun j => rowScan (6+j) (bins (6+j))) 6 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 9000 in
lemma rows12 : every (fun j => rowScan (12+j) (bins (12+j))) 6 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 9000 in
lemma rows18 : every (fun j => rowScan (18+j) (bins (18+j))) 6 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 9000 in
lemma rows24 : every (fun j => rowScan (24+j) (bins (24+j))) 6 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 9000 in
lemma rows30 : every (fun j => rowScan (30+j) (bins (30+j))) 1 = true := by decide +kernel

lemma rows {i : ℕ} (h : i ≤ 30) : rowScan i (bins i) = true := by
  by_cases b0 : i < 6
  · have e := every_spec.mp rows0 (i-0) (by omega)
    rwa [show 0 + (i-0) = i by omega] at e
  by_cases b6 : i < 12
  · have e := every_spec.mp rows6 (i-6) (by omega)
    rwa [show 6 + (i-6) = i by omega] at e
  by_cases b12 : i < 18
  · have e := every_spec.mp rows12 (i-12) (by omega)
    rwa [show 12 + (i-12) = i by omega] at e
  by_cases b18 : i < 24
  · have e := every_spec.mp rows18 (i-18) (by omega)
    rwa [show 18 + (i-18) = i by omega] at e
  by_cases b24 : i < 30
  · have e := every_spec.mp rows24 (i-24) (by omega)
    rwa [show 24 + (i-24) = i by omega] at e
  have e := every_spec.mp rows30 (i-30) (by omega)
  rwa [show 30 + (i-30) = i by omega] at e

end Density

/-! ## A short-interval bound -/

namespace Density

lemma within {b : ℕ} (h : b < 60) : first (b+1) ≤ 65536 :=
  (by decide +kernel : ∀ j : Fin 60, first (j.val+1) ≤ 65536) ⟨b,h⟩

lemma rate_lt (data b z : ℕ) : pick data b z < 2^32 :=
  Nat.mod_lt _ (by decide +kernel)

lemma shorter {i y z b : ℕ} (hi : i ≤ 30) (hy : y < 65536) (hz : z ≤ 1)
    (hb : b ≤ 60) (ha : first b ≤ y) :
    (plain (primeAt i) y - z)*1000000000 ≤ y * pick (bins i) b z := by
  suffices ∀ w b : ℕ, b+w = 60 → first b ≤ y →
      (plain (primeAt i) y - z)*1000000000 ≤ y * pick (bins i) b z from
    this (60-b) b (by omega) ha
  intro w
  induction w with
  | zero =>
    intro u t a
    rw [show u = 60 by omega,show first 60 = 65536 by decide] at a
    omega
  | succ w ih =>
    intro u t a
    have hu : u < 60 := by omega
    have ro := rows hi
    dsimp only [rowScan] at ro
    have ok := every_spec.mp ro u hu
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases lt_or_ge y (first (u+1)) with e|e
    · have side : pass (first u) (first (u+1)-first u) (pick (bins i) u z) z (prefixes i) = true := by
        rcases show z = 0 ∨ z = 1 by omega with rfl|rfl
        · exact ok.1.1.1
        · exact ok.1.1.2
      have lim := within hu
      have u₁ := pass_ok (show i ≤ 300 by omega) (by omega) (rate_lt _ _ _) hz side
        (y-first u) (by omega)
      rwa [Nat.add_sub_of_le a] at u₁
    · apply (ih (u+1) (by omega) e).trans
      apply Nat.mul_le_mul_left
      rcases show z = 0 ∨ z = 1 by omega with rfl|rfl
      · exact ok.1.2
      exact ok.2

lemma smaller {i j y : ℕ} (hi : i ≤ 300) (h : j ≤ i) :
    plain (primeAt i) y ≤ plain (primeAt j) y := by
  refine Finset.card_le_card (fun m hm => ?_)
  obtain ⟨l,r,t⟩ := in_box.mp hm
  exact in_box.mpr ⟨l,r,fun q hq u => (prime_mono h hi).trans (t q hq u)⟩

/-- All rates below count per 10^14 possible inputs. -/
def unit : ℕ := 100000000000000

def smallRate (lo d i z b : ℕ) :=
  let u := lo/d
  if 65536 ≤ u then 0 else
  if b ≤ 60 ∧ first b ≤ u then
    (pick (bins (min 30 i)) b z * 100000)/d + 1
  else unit

lemma plain_le {i x d : ℕ} (_hd : 0 < d) (z : ℕ) :
    (plain (primeAt i) (x/d) - z) * unit ≤ x*unit := by
  have := count_le (primeAt i) (x/d)
  exact Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) (this.trans (Nat.div_le_self _ _)))

lemma small_sound {lo d i z x : ℕ} (b : ℕ) (hd : 0 < d) (hi : i ≤ 300) (hz : z ≤ 1)
    (l : lo ≤ x) (s : x/d < 65536) :
    (plain (primeAt i) (x/d)-z)*unit ≤ x*smallRate lo d i z b := by
  have u : lo/d ≤ x/d := Nat.div_le_div_right l
  dsimp only [smallRate]
  rw [if_neg (by omega)]
  split
  next t =>
    let r := pick (bins (min 30 i)) b z
    have a := shorter (min_le_left 30 i) s hz t.1 (t.2.trans u)
    have m : (plain (primeAt i) (x/d)-z)*1000000000 ≤ x/d*r :=
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (smaller hi (min_le_right 30 i)) z)).trans a
    have e := Nat.lt_mul_div_succ (r*100000) hd
    calc
      _ = (plain (primeAt i) (x/d)-z)*1000000000*100000 := by rw [mul_assoc]; rfl
      _ ≤ x/d*r*100000 := Nat.mul_le_mul_right _ m
      _ = x/d*(r*100000) := by rw [mul_assoc]
      _ ≤ x/d*(d*(r*100000/d+1)) := Nat.mul_le_mul_left _ e.le
      _ ≤ x*(r*100000/d+1) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  next => exact plain_le hd _

end Density

/-! ## The bound at a leaf -/

namespace Density

def longRate (lo hi d j z : ℕ) :=
  if hi/d < 65536 then 0 else
  let k := max 65536 (lo/d)
  let w := wheel j
  (mass j*k + (err j-z*w)) * unit / (w*k*d) + 1

lemma rate_div {A x y d k w m e : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hw : 0 < w) (l : k ≤ y) (u : y*d ≤ x)
    (h : w*A ≤ m*y+e) :
    A * unit ≤ x*((m*k+e)*unit/(w*k*d)+1) := by
  have t : w*k*A ≤ (m*k+e)*y := by
    calc
      w*k*A = (w*A)*k := by ring
      _ ≤ (m*y+e)*k := Nat.mul_le_mul_right k h
      _ = m*k*y + e*k := by ring
      _ ≤ m*k*y + e*y := Nat.add_le_add_left (Nat.mul_le_mul_left e l) _
      _ = _ := by rw [add_mul]
  let c := (m*k+e)*unit/(w*k*d)+1
  have b : (m*k+e)*unit < w*k*d*c :=
    Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.mul_pos hw hk) hd)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hw hk)
  calc
    w*k*(A*unit) = w*k*A*unit := by ring
    _ ≤ (m*k+e)*y*unit := Nat.mul_le_mul_right _ t
    _ = y*((m*k+e)*unit) := by ring
    _ ≤ y*(w*k*d*c) := Nat.mul_le_mul_left _ b.le
    _ = w*k*((y*d)*c) := by ring
    _ ≤ w*k*(x*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u)

lemma long_sound {lo hi d i z x j : ℕ} (hd : 0 < d) (top : i ≤ 300) (hj : j ≤ i)
    (l : lo ≤ x) (u : x ≤ hi) (g : 65536 ≤ x/d) :
    (plain (primeAt i) (x/d)-z)*unit ≤ x * longRate lo hi d j z := by
  have p : 65536 ≤ hi/d := g.trans (Nat.div_le_div_right u)
  have c : j ≤ 300 := hj.trans top
  dsimp only [longRate]
  rw [if_neg p.not_gt]
  apply rate_div hd (lt_of_lt_of_le (by decide : 0 < 65536) (le_max_left _ _)) (wheel_pos c)
    (max_le g (Nat.div_le_div_right l)) (Nat.div_mul_le_self _ _)
  have a := Nat.mul_le_mul_left (wheel j) (smaller (y:=x/d) top hj)
  have b := a.trans (tight c (x/d)).1
  rw [Nat.mul_sub,mul_comm (wheel j) z]
  omega

def leafRate (lo hi d s i j b : ℕ) : ℕ :=
  let z := if s ≤ 2*d then 1 else 0
  max (smallRate lo d i z b) (longRate lo hi d j z)

lemma leaf_sound {lo hi d s c i x j : ℕ} (b : ℕ)
    (h : Head (primeAt i) d s c) (top : i ≤ 300) (hj : j ≤ i)
    (l : lo ≤ x) (u : x ≤ hi) :
    tally d (primeAt i) x * unit ≤ x * leafRate lo hi d s i j b := by
  let z := if s ≤ 2*d then 1 else 0
  have hz : z ≤ 1 := by dsimp [z]; split <;> omega
  have plainBound : tally d (primeAt i) x ≤ plain (primeAt i) (x/d)-z := by
    dsimp [z]
    split
    next h' => exact no_unit_tally h h'
    next => exact trivial_tally _ _ _
  refine (Nat.mul_le_mul_right _ plainBound).trans ?_
  dsimp only [leafRate]
  rcases lt_or_ge (x/d) 65536 with small|large
  · exact (small_sound b h.1 top hz l small).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  · exact (long_sound (z:=z) h.1 top hj l u large).trans (Nat.mul_le_mul_left _ (le_max_right _ _))

end Density

/-! ## Initial and fallback bounds -/

namespace Density
open ArithmeticFunction Finset

lemma fallback {i d s c x : ℕ} (h : Head (primeAt i) d s c) :
    tally d (primeAt i) x * unit ≤ x*unit :=
  (Nat.mul_le_mul_right _ (trivial_tally _ _ _)).trans (plain_le h.1 0)

lemma root : Head (primeAt 0) 1 1 1 := by
  rw [show primeAt 0 = 2 by decide +kernel]
  exact ⟨by decide,sigma_one 1,fun q hq t => (hq.ne_one (Nat.eq_one_of_dvd_one t)).elim,
    0,1,rfl,by decide,sigma_one 1⟩

end Density

/-! ## Combining subtrees -/

namespace Density

def Upper (lo hi d s c i rate : ℕ) : Prop :=
  ∀ x : ℕ, lo ≤ x → x ≤ hi → Head (primeAt i) d s c → i ≤ 300 →
    tally d (primeAt i) x * unit ≤ x * rate

lemma join {lo hi d s c i a b : ℕ} (ti : i < 300)
    (l : Upper lo hi d s s (i+1) a)
    (r : Upper lo hi (primeAt i*d) (primeAt i*s+c) c i b) :
    Upper lo hi d s c i (a+b) := by
  intro x low high h top
  have g := gap_at top
  have hp := prime_at top
  have hp' := prime_at (show i+1 ≤ 300 from ti)
  rw [split_tally g hp,add_mul,mul_add]
  exact Nat.add_le_add (l x low high (pass_prime h g.1 hp') ti)
    (r x low high (take_prime h hp) top)

end Density

/-! ## Divisor certificates for the 1810 witnesses -/

namespace Density
/-- For each index, up to thirteen proper divisors suffice. -/
def credit (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 0) fun _ f u z =>
    let d := z % 8192
    if 0 < d ∧ d < u ∧ n % d = 0 then d + f d (z >>> 13) else 0

def audit : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) fun _ f u z =>
    let n := z % 8192
    decide (0 < n ∧ n < u ∧ n < credit n 13 n (z >>> 13)) &&
      f n (z >>> 182)

def lowerPacket : ℕ :=
     ((((((((0x60040030030000000000000000000000000000000020018018012012000000000000000000000000000000008008005005005000000000000000000000000000000000003002001801800000000000000000000000000000000000c00a007807800000000000000000000000000000000004803002402400000000000000000000000000000001401000a00a00a000000000000000000000000000000006003803802a02a00000000000000000000000000000000001801000c00c000000000000000000000000000000006004804803603600000000000000000000000000000001c01000e00e00e000000000000000000000000000000000007805003c03c00000000000000000000000000000001801601601081080000000000000000000000000000a0070050038046046000000000000000000000000000000000024018012012000000000000000000000000000000006006806804e04e00000000000000000000000000000002802001401401400000000000000000000000000000000000a8070054054000000000000000000000000000020020016016016016000000000000000000000000000000000009007805a05a00000000000000000000000000000000003002001801800000000000000000000000000000000a00a0064064064000000000000000000000000000000018022022019819800000000000000000000000008008008006806806806800000000000000000000000000000000003602401b01b00000000000000000000000000000000e008007007007000000000000000000000000000000001802602601c81c80000000000000000000000000000000000f00a007807800000000000000000000000000000004802a02a01f81f80000000000000000000000000000000001080b008408400000000000000000000000000000001802e02e02282280000000000000000000000000000001400e008c08c08c00000000000000000000000000000000004803002402400000000000000000000000000000000000f00c809609600000000000000000000000000000000004e03402702700000000000000000000000000000001401000a00a00a000000000000000000000000000000004803603602882880000000000000000000000000000000001500e00a80a800000000000000000000000000000001803a03a02b82b80000000000000000000000000001601000b00b00b00b000000000000000000000000000000000005a03c02d02d00000000000000000000000000000000600f80f80ba0ba00000000000000000000000000000000006004003003000000000000000000000000001000e00e00e00c40c40c400000000000000000000000000000005804204203183180000000000000000000000000000001901400c80c80c800000000000000000000000000000000006604403303300000000000000000000000000001a01000d00d00d00d000000000000000000000000000000000005404603483480000000000000000000000000000000001b01200d80d800000000000000000000000000000005805803703703700000000000000000000000000000000601281280de0de00000000000000000000000000000007004003803803800000000000000000000000000000000001c81300e40e400000000000000000000000000000006804e04e03a83a80000000000000000000000000000000001e01400f00f000000000000000000000000000000001805205203d83d80000000000000000000000000000000001f81500fc0fc00000000000000000000000000000001805605604084080000000000000000000000000000001a01a010410410400000000000000000000000000000000008405804204200000000000000000000000000000000001b016810e10e00000000000000000000000008008004404404404404400000000000000000000000000000000002281701141140000000000000000000000000000000a0070046046046000000000000000000000000000000006017817811a11a00000000000000000000000000000000009006004804800000000000000000000000000000002a018818812612600000000000000000000000000000000009606404b04b000000000000000000000000020020013013013013013000000000000000000000000000000008806606604c84c80000000000000000000000000002c01c016013413413400000000000000000000000000000000009c06804e04e00000000000000000000000000000000601a81a813e13e0000000000000000000000000000000a008005005005000000000000000000000000000000000002881b014414400000000000000000000000000000000008406e05285280000000000000000000000000000000002a01c015015000000000000000000000000000000008808805505505500000000000000000000000000000002601c81c81561560000000000000000000000000000000000ae074057057000000000000000000000000000032023019011815e15e0000000000000000000000000000b008005805805805800000000000000000000000000000000601d81d81621620000000000000000000000000000000000b407805a05a00000000000000000000000000003401c01a016c16c16c00000000000000000000000000000001807a07a05b85b80000000000000000000000002002001701701701701700000000000000000000000000000000000ba07c05d05d00000000000000000000000000000003601f81f817a17a00000000000000000000000000000009809805f05f05f000000000000000000000000000000000030020018018000000000000000000000000000000000009c08206186180000000000000000000000000000003101c01881881880000000000000000000000000000000000c6084063063000000000000000000000000000000032028019019019000000000000000000000000000000001808608606486480000000000000000000000000000000003302201981980000000000000000000000000000000b808a08a06786780000000000000000000000000003402001a01a01a01a00000000000000000000000000000000000d208c06906900000000000000000000000000000000602382381aa1aa0000000000000000000000000000000000d809006c06c00000000000000000000000000000000602482481b61b60000000000000000000000000000000dc0b006e06e06e00000000000000000000000000000000003782501bc1bc0000000000000000000000000000000e008007007007000000000000000000000000000000000002d02581c21c20000000000000000000000000000000000e409807207200000000000000000000000000000002e02e01cc1cc1cc00000000000000000000000000000010809a09a07387380000000000000000002002002002001d01d01d01d01d0000000000000000000000000000 <<< 20608) +
      0xea09c07507500000000000000000000000000000000602782781da1da0000000000000000000000000000e008808807707707700000000000000000000000000000000003c02801e01e00000000000000000000000000000000d80a20a207987980000000000000000000000000004603102301881ea1ea0000000000000000000000000000000000f60a407b07b00000000000000000000000000000000602982981f21f20000000000000000000000000000000c80c807d07d07d00000000000000000000000000000000003f02a01f81f80000000000000000000000000000000000cc0aa07f87f80000000000000000000000000000000004082b02042040000000000000000000000000000001040d008208208200000000000000000000000000000003a02b82b820a20a0000000000000000000000000000000001080b008408400000000000000000000000000003802602602142142140000000000000000000000000000000180b20b208588580000000000000000000000000000000004382d021c21c00000000000000000000000011010008808808808808800000000000000000000000000000004e02d82d82222220000000000000000002801601600c80c806e06e08988980000000000000000000000000000000004502e02282280000000000000000000000000000000f80ba0ba08b88b800000000000000000000000000000050038023023023000000000000000000000000000000000011a0bc08d08d00000000000000000000000000000000003902f823a23a0000000000000000000000001600d00b006808f08f08f00000000000000000000000000000000004803002402400000000000000000000000000000000e80e809109109100000000000000000000000000000000603083082462460000000000000000000000000000000001260c4093093000000000000000000000000000000042031831825225200000000000000000000000000000000012c0c8096096000000000000000000000000000000006032832825e25e00000000000000000000000013010009809809809809800000000000000000000000000000000004c83302642640000000000000000000000000000001340b009a09a09a000000000000000000000000000000006033833826a26a0000000000000000000000000000000f80f809b09b09b00000000000000000000000000000000004e03402702700000000000000000000000000000000000fc0d209d89d80000000000000000000000000000000004f835027c27c0000000000000000000000000000001401000a00a00a000000000000000000000000000000000603583582822820000000000000000000000000000e00b80b80a10a10a100000000000000000000000000000000005103602882880000000000002002802801a01900d00c80820820a28a2800000000000000000000000000000006036836828e28e00000000000000000000000000000000014a0dc0a50a500000000000000000000000000000004a037837829a29a0000000000000000000000000000000001500e00a80a800000000000000000000000000000000603883882a62a60000000000000000000000000000001541100aa0aa0aa00000000000000000000000000000000005583902ac2ac0000000000000000000000000000000001140e60ac8ac80000000000000000000000000000000005703a02b82b80000000000000000000000000000001901180af0af0af00000000000000000000000000000004e03a83a82be2be0000000000000000000000000001601000b00b00b00b000000000000000000000000000000000005883b02c42c40000000000000000000000000000001980ee0ee0b28b280000000000000000000000000000000005a03c02d02d00000000000000000000000000000001080f20f20b58b580000000000000000000000000000005b03402d82d82d800000000000000000000000000000000016e0f40b70b700000000000000000000000005c04002e02e02e02e02e00000000000000000000000000000001480f60f60b88b880000000000000000000000000000004a04a02e42e42e40000000000000000000000000000000001740f80ba0ba0000000000000000000b008805804402c02202ec2ec2ec00000000000000000000000000000000012c0fa0bb8bb80000000000000000000000000000000005e83f02f42f400000000000000000000000000000017c1300be0be0be00000000000000000000000000000000603f83f82fa2fa0000000000000000000000000000000001801000c00c000000000000000000000000000008c04d03702683023020000000000000000000000000000001581021020c18c1800000000000000000000000000000000061841030c30c0000000000000000000000000000001880e00c40c40c4000000000000000000000000000000006041841831231200000000000000000000000000000000018c1080c60c6000000000000000000000000000000072042842831e31e0000000000000000000000000000001901400c80c80c8000000000000000000000000000000000064843032432400000000000000000000000000000000014410e0ca8ca80000000000000000000000007003a03a03a032c32c32c0000000000000000000000000000000001981100cc0cc00000000000000000000000000000005205203343343340000000000000000000000000000000181121120cd8cd800000000000000000000000000000000067845033c33c0000000000000000000000000001a01000d00d00d00d000000000000000000000000000000000604584583423420000000000000000002c02601601300b00980d10d10d1000000000000000000000000000000000069046034834800000000000000000000000000000017811a11a0d38d380000000000000000000000000000000006a847035435400000000000000000000000000000013811e11e0d68d6800000000000000000000000000000056056035c35c35c0000000000000000000000000000000001b01200d80d800000000000000000000000007003e03e03e036436436400000000000000000000000000000000015c1220d98d980000000000000000000000000000000006d849036c36c0000000000000000000000000000001b81600dc0dc0dc00000000000000000000000000000007e04984983723720000000000000000000000000000000001bc1280de0de00000000000000000000000000000000604a84a837e37e0000000000000000000000000000001c01000e00e00e000000000000000000000000000000000007084b038438400000000000000000000000000000001812e12e0e28e280000000000000000000000000008c05b04102d838e38e0000000000000000000000000000000001c81300e40e400000000000000000000000000000006604c84c83963960000000000000000000000000000001cc1700e60e60e600000000000000000000000000000000007384) <<< 41216) +
      ((0xd039c39c0000000000000000000000001d01000e80e80e80e80e800000000000000000000000000000000005d04d83a23a20000000000000000000000000000000001d41380ea0ea00000000000000000000000000000005e05e03ac3ac3ac00000000000000000000000000000001813a13a0eb8eb8000000000003c02a01b01180b407e06904382f42763b10000000000000000000000000000000001da13c0ed0ed00000000000000000000000000000007704403b83b83b80000000000000000000000000000001a813e13e0ee8ee80000000000000000000000000000000007805003c03c00000000000000000000000000000002281421420f18f180000000000000000000000000005805803c83c83c83c80000000000000000000000000000000001e61440f30f300000000000000000000000000000000605185183d23d20000000000000000000000000000002301880f50f50f500000000000000000000000000000000007b05203d83d800000000000000000000000000000000018c14a0f78f780000000000000000000000007c04003e03e03e03e03e00000000000000000000000000000000001f214c0f90f900000000000000000000000000000007d06403e83e83e800000000000000000000000000000001814e14e0fa8fa80000000000000000000000000000000007e05403f03f00000000000000000000000000000001381521520fd8fd80000000000000000000000000000000007f85503fc3fc0000000000000000000000000000001c815615610090080000000000000000000000000000000008105604084080000000000000000000000001c0128128128103103103000000000000000000000000000000006056856840e40e0000000000000000000000000000002081a010410410400000000000000000000000000000000008285704144140000000000000000000000000000000001a415e10690680000000000000000000000000000000008405804204200000000000000000000000000000001a81a8109109109000000000000000000000000000000076058858842642600000000000000000000000000000021413010a10a10a000000000000000000000000000000000085859042c42c00000000000000000000000000000001816616610c90c80000000000000000000000000000000008705a043843800000000000000000000000000000001816a16a10f90f800000000000000000000000088080044044044044044000000000000000000000000000000000022216c11111100000000000000000000000000000007a05b85b844a44a0000000000000000000000000000001b81b811311311300000000000000000000000000000000008a05c04504500000000000000000000000000000000001bc17211591580000000000000000000000000000000008b85d045c45c0000000000000000000000000000002801c011811811800000000000000000000000000000006605d85d846246200000000000000000000000000000000023417811a11a0000000000000000000000000000000a205e85e846e46e00000000000000000000000000000000023a17c11d11d0000000000000000000000000000b0068047847847847800000000000000000000000000000001817e17e11e91e800000000000000000000000070052052052047c47c47c00000000000000000000000000000000024018012012000000000000000000000000000000000606086084864860000000000000000000000000000002441d0122122122000000000000000000000000000000000091861048c48c0000000000000000000000000000000001d418612492480000000000000000000000000000000009306204984980000000000000000000000000000001d81d8127127127000000000000000000000000000000006062862849e49e00000000000000000000020020012812812812812812800000000000000000000000000000000009486304a44a40000000000000000000000000002a81dc1540ee12992980000000000000000000000000000000606386384aa4aa00000000000000000000000000000000025819012c12c00000000000000000000000007005605605604b44b44b400000000000000000000000000000021819219212d92d80000000000000000000000000000000009786504bc4bc0000000000000000000000002602001301301301301300000000000000000000000000000000ae06586584c24c20000000000000000000000000000001e81e813113113100000000000000000000000000000000009906604c84c80000000000000000000000000000000001ec19a13393380000000000000000000000000000009a05804d04d04d000000000000000000000000000000000026a19c13513500000000000000000000000000000009b07c04d84d84d800000000000000000000000000000022819e19e13693680000000000000000000000000000000009c06804e04e00000000000000000000000000000001c81a21a213993980000000000000000000000000000000009d86904ec4ec0000000000000000000000000000000181a61a613c93c80000000000000000000000000000000009f06a04f84f80000000000000000000000000000002381aa1aa13f93f8000000000000000000000000000000a008005005005000000000000000000000000000000000002821ac1411410000000000000000000000000000000a105c05085085080000000000000000000000000000000002041ae1429428000000000000000000000000000000000a206c05105100000000000000000000000000000002082081451451450000000000000000000000000000000ba06c86c851651600000000000000000000000000000000028e1b414714700000000000000000000008008005205205205205205200000000000000000000000000000002481b61b614894880000000000000000000000007005e05e05e05245245240000000000000000000000000000000002941b814a14a00000000000000000000000000000006606e86e852e52e0000000000000000000000000002f821417c10a14c94c8000000000000000000000000000000000a686f05345340000000000000000000000000000000181be1be14e94e800000000000000000000000000000086086053c53c53c0000000000000000000000000000000002a01c015015000000000000000000000000000000000008707085465460000000000000000000000001a01a01a01521521521520000000000000000000000000000000000a9871054c54c0000000000000000000000000000002a822015415415400000000000000000000000000000000607187185525520000000000000000000000000000000002ac1c8156156000000000000000000000000070062062062055c55c55c0000000000000000000000000000000181ca1ca15795780000000000000000000008008005605605605605605600000000000000000000000000000000002b21cc159159000 <<< 20608) +
      0xc6073873856a56a0000000000000000000000000000000002b81d015c15c000000000000000000000000000000006074874857657600000000000000000000000000000032023015e15e15e0000000000000000000000000000000000af875057c57c0000000000000000000000000002c020016016016016000000000000000000000000000000000008d07585825820000000000000000000000000000000002c41d816216200000000000000000000000000000008e08e058c58c58c0000000000000000000000000000002781da1da1639638000000000000000000000000000000000b2877059459400000000000000000000000041037020811e11e165965800000000000000000000000000000006077877859a59a0000000000000000000000000000000002d01e016816800000000000000000000000000000000607887885a65a60000000000000000000000000000000002d61e416b16b0000000000000000000000000000000b606805b05b05b00000000000000000000000000000002881e61e616c96c80000000000000000000000000000009209205b45b45b40000000000000000000000000000000002dc1e816e16e00000000000000000000000000000000009307a85be5be0000000000000000000000002e02001701701701701700000000000000000000000000000000000b887b05c45c40000000000000000000000000000002e425017217217200000000000000000000000000000007207b87b85ca5ca0000000000000000000000001c01a81a81a81731731730000000000000000000000000000000000ba07c05d05d00000000000000000000000000000002981f21f21759758000000000000000000000000000b008805d85d85d85d80000000000000000000000000000000002ee1f417717700000000000000000000008008005e05e05e05e05e05e00000000000000000000000000000000181f61f61789788000000000000000000000000000000000bd07e05e85e80000000000000000000000000000002281fa1fa17b97b8000000000000000000000000000000be09805f05f05f00000000000000000000000000000000002fa1fc17d17d00000000000000000000000000000000009907f85fa5fa0000000000000000000000000000000003002001801800000000000000000000000000000000dc09a06046046040000000000000000000000000000000182022021819818000000000000000000000000000000000c1881060c60c0000000000000000000000000000003782062061849848000000000000000000000000000000000c308206186180000000000000000000000000000002b820a20a1879878000000000000000000000000000000c4070062062062000000000000000000000000000000000031220c1891890000000000006404602d01f812c0d20af07084ec41a62700000000000000000000000000000001820e20e18a98a80000000000000000000000000000009e09e062c62c62c00000000000000000000000000000000031821018c18c00000000000000000000000000000000009f084863663600000000000000000000000000000000031e21418f18f0000000000000000000000000000000c80a006406406400000000000000000000000000000002c82162161909908000000000000000000000000000000000c908606486480000000000000000000000000003982841cc142192992800000000000000000000000000000006086886864e64e00000000000000000000000000000000032a21c1951950000000000000000000000000000000cb074065865865800000000000000000000000000000001821e21e1969968000000000000000000000000000000000cc08806606600000000000000000000000000000003a82222221999998000000000000000000000000000000cd0a4066866866800000000000000000000000000000000033622419b19b0000000000000000000000000000000000a508986726720000000000000000000000001c01d81d81d819d19d19d0000000000000000000000000000000000cf08a067867800000000000000000000000000000029829819f19f19f00000000000000000000000000000000608a88a867e67e0000000000000000000000000003402001a01a01a01a00000000000000000000000000000000000d088b06846840000000000000000000000000002c02601a21a21a21a20000000000000000000000000000000ba08b88b868a68a0000000000000000000000000000000003482301a41a400000000000000000000000000000000608c88c869669600000000000000000000000000000000034e2341a71a700000000000000000008008008006a06a06a06a06a06a00000000000000000000000000000000182362361a89a88000000000000000000000000000000aa0aa06a46a46a40000000000000000000000000000000003542381aa1aa00000000000000000000000007007a07a07a06ac6ac6ac0000000000000000000000000000000002ac23a1ab9ab8000000000000000000000000000000000d688f06b46b400000000000000000000000000000035c2b01ae1ae1ae0000000000000000000000000000000f608f88f86ba6ba0000000000000000000000000000000003602401b01b000000000000000000000000000000006609089086c66c60000000000000000000000000000003641f01b21b21b20000000000000000000000000000000000d989106cc6cc0000000000000000000000000000003082462461b49b48000000000000000000000000000fa0af07d05786d66d600000000000000000000000000000000036c2481b61b600000000000000000000000000000000609289286de6de0000000000000000000000000000003702c01b81b81b80000000000000000000000000000000000dc89306e46e40000000000000000000000000003402201ba1ba1ba1ba0000000000000000000000000000000000b109386ea6ea0000000000000000000000000000000003782501bc1bc0000000000000000000000000000000b20b206f46f46f40000000000000000000000000000003182522521bd9bd8000000000000000000000000000000000df89506fc6fc0000000000000000000000000000003802001c01c01c000000000000000000000000000000008a09589587027020000000000000000000000000000000003842581c21c2000000000000000000000000000000102096896870e70e00000000000000000000000000000000038a25c1c51c50000000000000000000000000000000ca097897871a71a0000000000000000000000000000004102d81c71c71c70000000000000000000000000000000000e409807207200000000000000000000000000000000002dc2621c99c98000000000000000000000000000000000e5899072c72c0000000000000000000000000000003982e01cc1cc1cc00000000000000000000000000000000609989987327320000000000000)) <<< 82368) +
      ((((0x39c2681ce1ce0000000000000000000000000000000ce09a89a873e73e0000000000000000000000003a02001d01d01d01d01d00000000000000000000000000000000000e889b074474400000000000000000000000000000001826e26e1d29d28000000000000000000001b81540dc0aa05d85d874e74e0000000000000000000000000000000003a82701d41d400000000000000000000000007008608608607547547540000000000000000000000000000000182722721d59d58000000000000000000000000000000eb0bc07587587580000000000000000000000000000000003ae2741d71d700000000000000008008008008007607607607607607600000000000000000000000000000000002f42761d89d88000000000000000000000000000000000ed09e07687680000000000000000000000000000002f82f81db1db1db00000000000000000000000000000000609e89e876e76e0000000000000000000000000000003b82201dc1dc1dc0000000000000000000000000000000000ee89f07747740000000000000000000000000000002b827e27e1de9de8000000000000000000000000000000000f00a007807800000000000000000000000000000003582822821e19e18000000000000000000000000000000000f18a1078c78c0000000000000000000000000003c82c01e41e41e41e40000000000000000000000000000000720a18a187927920000000000000000000000000000003083081e51e51e50000000000000000000000000000000000f30a2079879800000000000000000000000000000000030c28a1e79e780000000000008008008008008007a07a07a07a07a07a00000000000000000000000000000000003d228c1e91e90000000000000000000000000000001180c407a87a87a800000000000000000000000000000036828e28e1ea9ea8000000000000000000000000000000000f60a407b07b00000000000000000000000000000004682922921ed9ed8000000000000000000000000000d009807b87b87b87b80000000000000000000000000000000003de2941ef1ef0000000000000000000000000f808007c07c07c07c07c00000000000000000000000000000000182962961f09f080000000000000000000000007008e08e08e07c47c47c40000000000000000000000000000000003e42981f21f20000000000000000000000000000000de0a68a687ce7ce0000000000000000000000000000003e83201f41f41f40000000006803802c01a026816c11e09a05b04787d27d20000000000000000000000000000000003ea29c1f51f50000000000000000000000000000000000c90a787da7da0000000000000000000000000000000003f02a01f81f80000000000000000000000000000000ca0ca07e47e47e40000000000000000000000000000000182a22a21f99f98000000000000000000000000000b80b807e87e87e87e80000000000000000000000000000000003f62a41fb1fb0000000000000000000000000001220cb09106587ee7ee0000000000000000000000000000003882a62a61fc9fc8000000000000000000000000000000000ff0aa07f87f80000000000000000000000001c02482482481ff1ff1ff0000000000000000000000000000000ba0aa8aa87fe7fe0000000000000000000000000000000004022ac2012010000000000000000000000000000001260ab8ab880a80a0000000000000000000000000000003383382032032030000000000000000000000000000000001020ac081081000000000000000000000000000000000033c2b2205a05800000000000000000000000000000103094081881881800000000000000000000000000000000040e2b42072070000000000000000000000000000001040d008208208200000000000000000000000000000000182b62b6208a088000000000000000000000000000000001050ae08288280000000000000000000006e05f03702f81a21a220aa0a8000000000000000000000000000000060ae8ae882e82e00000000000000000000000000000000041a2bc20d20d0000000000000000000000000000000ea0af8af883a83a0000000000000000000000000000000004202c02102100000000000000000000000000000000060b08b088468460000000000000000000000000000004243502122122120000000000000000000000000000000001098b1084c84c0000000000000000000000000000004282602142142140000000000000000000000000000000000d50b1885285200000000000000000000000000000000042c2c82162160000000000000000000000000000000d60d6085c85c85c0000000000000000000000000000004c82ca2ca217a1780000000000000000000000000000000010c8b308648640000000000000000000000000000000182ce2ce21aa1a8000000000000000000000000001340c409a086c86c86c0000000000000000000000000000000004382d021c21c0000000000000000000000000000000720b48b488768760000000000000000000000000004d836426c1b221ea1e80000000000000000000000000000000010f8b5087c87c0000000000000000000000004404002202202202202200000000000000000000000000000000f20b58b588828820000000000000000000000000000003683682212212210000000000000000000000000000000001110b6088888800000000000000000000000000000000036c2da223a238000000000000000000000000000000001128b7089489400000000000000000000000000000044c3702262262260000000000000000000000000000000060b78b7889a89a000003c02a02301680c407e06904983d42761b916fa274000000000000000000000000000000001140b808a08a00000000000000000000008205504102a81ba1ba228a2880000000000000000000000007009e09e09e08a48a48a40000000000000000000000000000003d82e22e2229a298000000000000000000000000000000001158b908ac8ac0000000000000000000000000000004f82e62e622ca2c8000000000000000000000000000000001170ba08b88b80000000000000000000000000000000182ea2ea22fa2f8000000000000000000000000000001400e008c08c08c00000000000000000000000000000000004622ec2312310000000000000000000000000000000000e10bb88ca8ca0000000000000000000000000000000004682f02342340000000000000000000000000000000e20e208d48d48d40000000000000000000000000000002b82f22f2235a3580000000000000000000000000000000011b8bd08dc8dc0000000000000000000000000000000182f62f6238a3880000000000000000000000000000000011d0be08e88e80000000000000000000000000000003f82fa2fa23ba3b8000000000000000000000000001600d008f08f08f08f000000000000000000000000000000000047a2fc23d23d00000000 <<< 20608) +
      0x11f0a408f88f88f80000000000000000000000000000000182fe2fe23ea3e8000000000000000000000000000000e60e608fc8fc8fc0000000000000000000000000000000004803002402400000000000000000000000000000000000e70c089069060000000000000000000000000000000004863042432430000000000000000000000000000001220e80910910910000000000000000000000000000000408306306244a448000000000000000000000000700a60a60a6091491491400000000000000000000000000000000048c3082462460000000000000000000000000000000060c28c2891e91e00000000000000000000000000000000049230c24924900000000000000000000000000000008a0c38c3892a92a00000000000000000000000000000000049831024c24c0000000000000000000000000000001060c48c4893693600000000000000000000000000000049c3b024e24e24e0000000000000000000000000000000001278c5093c93c0000000000000000000004a04002502502502502502500000000000000000000000000000000000ed0c589429420000000000000000000000000000000004a43182522520000000000000000000000000000001540ee094c94c94c00000000000000000000000000000001831a31a253a5380000000000000000000000000000000012a8c709549540000000000000000000000005c03402e02562562562560000000000000000000000000000001560c78c7895a95a0000000000000000000000000000000004b03202582580000000000000000000000000000000060c88c889669660000000000000000000000000000004b42b025a25a25a00000000000000000000000000000000012d8c9096c96c0000000000000000000000000000002e832632625ca5c8000000000000000000000000000000f20f209749749740000000000000000000000000000000004bc32825e25e0000000000000000000000000000000000f30ca897e97e0000000000000000000000004c04002602602602602600000000000000000000000000000000001308cb09849840000000000000000000000000000004c43d02622622620000000000000000000000000000000de0cb8cb898a98a0000000000000000000000000000000004c833026426400000000000000000000000000015e0f50af07a8992992000000000000000000000000000000018332332265a658000000000000000000000000000000001338cd099c99c0000000000000000000000000000004d02c02682682680000000000000000000000000000001120cd8cd89a29a20000000000000000009808205f04102f81ee1ee269a698000000000000000000000000000000001350ce09a89a800000000000000000000000000000058833a33a26ba6b8000000000000000000000000000001360f809b09b09b00000000000000000000000000000000004da33c26d26d0000000000000000000000000000000000f90cf89ba9ba0000000000000000000000001c02c82c82c826f26f26f0000000000000000000000000000000001380d009c09c00000000000000000000000000000003e83e82712712710000000000000000000000000000001160d08d089c69c60000000000000000000000000000000004e63442732730000000000000000000000000000000060d18d189d29d20000000000000000000000000000000004ec3482762760000000000000000000000000000000060d28d289de9de0000000000000000000006e06e03983981fa1fa278a7880000000000000000000000000000000013c8d309e49e400000000000000000000000000000046834e34e27aa7a8000000000000000000000000000000fe0fe09ec9ec9ec0000000000000000000000000000000004f835027c27c00000000000000000000000000016c0c40b609f49f49f40000000000000000000000000000000003fc35227da7d8000000000000000000000000000e80e809f89f89f89f80000000000000000000000000000000004fe35427f27f0000000000000000000000000000001401000a00a00a000000000000000000000000000000005b8356356280a808000000000000000000000000000000001410d60a08a0800000000000000000000000000000047835a35a283a838000000000000000000000000000001420b80a10a10a1000000000000000000000000000000000050a35c2852850000000000000000000000001301100980a18a18a18a1800000000000000000000000000000001835e35e286a868000000000000000000000000001721030b90818a1ea1e0000000000000000000000000000000005103602882880000000000000000000000000000000060d88d88a26a2600000000000000000000000000000051441028a28a28a0000000000000000000000000000000001458d90a2ca2c00000000000000000000000000000000041436628ca8c8000000000000000000000000000000001470da0a38a3800000000000000000000000000000041841828f28f28f00000000000000000000000000000008a0da8da8a3ea3e0000000000000000000005204002902902902902902900000000000000000000000000000000001488db0a44a440000000000000000000000000000005242f02922922920000000000000000000000000000000060db8db8a4aa4a00000000000000000000000000000000052837029429400000000000000000000000000000017a0dc8dc8a56a5600000000000000000000000000000000052e3742972970000000000000000000000000000000060dd8dd8a62a620000000000000000000000000000005f042829929929900000000000000000000000000000000014d0de0a68a6800000000000000000000000000000000042c37a29ba9b80000000000000000000000000000000014e8df0a74a7400000000000000000000000000000053c43029e29e29e00000000000000000000000000000012a0df8df8a7aa7a0000000000000000000000000000000005403802a02a00000000000000000000000000000000060e08e08a86a860000000000000000000000000000000005463842a32a30000000000000000000000000001520d00a90a90a90a900000000000000000000000000000003d83863862a4aa48000000000000000000000000000000001530e20a98a980000000000000000000000001c03083083082a72a72a700000000000000000000000000000012e0e28e28a9ea9e0000000000000000000000000000005504402a82a82a80000000000000000000000000000000001548e30aa4aa40000000000000000000000000003e03e02aa2aa2aa2aa0000000000000000000000000000000001110e38aaaaaa0000000000000000000000000000000005583902ac2ac0000000000000000000000000000001121120ab4ab4ab40000000000000000000000000000000183923922adaad8000000000000000000000000000001570c40ab8ab8ab8000000000000000000) <<< 41216) +
      ((0x55e3942af2af0000000000000000003201b81b80fa0fa0898898abeabe0000000000000000000005604002b02b02b02b02b02b00000000000000000000000000000001320e58e58ac2ac20000000000000000000000000000000005643982b22b20000000000000000000000000000000060e68e68aceace00000000000000000000000000000000056a39c2b52b50000000000000000000000000000000060e78e78adaada0000000000000000000000000000004584582b72b72b700000000000000000000000000000000015c0e80ae0ae000000000000000000000000000000000045c3a22b9ab980000000000000000000000000000000015d8e90aecaec0000000000000000000000000000006404602bc2bc2bc0000000000000000000000000000000060e98e98af2af200000000000000000000000000000000057c3a82be2be0000000000000000000000000000001920ea8ea8afeafe0000000000000000000000000005804002c02c02c02c00000000000000000000000000000000001608eb0b04b040000000000000000000000000000004e83ae3ae2c2ac28000000000000000000000000700ca0ca0ca0b0cb0cb0c0000000000000000000000000000000005883b02c42c4000000000000b407e051034821c17a13b0ca88dc762b130000000000000000000000000000004083b23b22c5ac580000000000000000000000000000016311c0b18b18b1800000000000000000000000000000000058e3b42c72c700000000000000000000000000000000011d0ed8b22b220000000000000000000000000000000005943b82ca2ca00000000000000000000000000000011e11e0b2cb2cb2c0000000000000000000000000000004f83ba3ba2cbacb8000000000000000000000000000000001668ef0b34b3400000000000000000000000000066847c33423e2cdacd8000000000000000000000000000000060ef8ef8b3ab3a0000000000000000000000000000000005a03c02d02d00000000000000000000000000700ce0ce0ce0b44b44b440000000000000000000000000000003783c23c22d1ad18000000000000000000000000000000001698f10b4cb4c0000000000000000000000000000006783c63c62d4ad48000000000000000000000000000001221220b54b54b540000000000000000000000000000000005ac3c82d62d60000000000000000000000000000000001230f28b5eb5e0000000000000000000000000000005b03402d82d82d800000000000000000000000000000000016c8f30b64b640000000000000000000000000000005b44902da2da2da0000000000000000000000000000000060f38f38b6ab6a0000000000000000000000000000000005b83d02dc2dc0000000000000000000000000000001460f48f48b76b760000000000000000000000000000000005be3d42df2df0000000000000000000000001701000b80b80b80b80b800000000000000000000000000000000183d63d62e0ae08000000000000000000000000000000001710f60b88b880000000000000000000000000000002b83da3da2e3ae38000000000000000000000000000001721280b90b90b900000000000000000000000000000000005ca3dc2e52e50000000000000000000000000000001730d40b98b98b980000000000000000000000000000000004a43de2e6ae68000000000000000000000000000000001740f80ba0ba00000000000000000000000000000004a84a82e92e92e90000000000000000000000000000001aa0f88f88ba6ba60000000000000000000000000000000005d63e42eb2eb0000000000000003402e02081cc1040e60958958baebae0000000000000000000000000005d84402ec2ec2ec2ec0000000000000000000000000000000060f98f98bb2bb20000000000000000000000001c03583583582ed2ed2ed0000000000000000000000000000000001770fa0bb8bb80000000000000000000000000000005383ea3ea2efaef8000000000000000000001781000bc0bc0bc0bc0bc0bc00000000000000000000000000006b84b435c25a2f0af08000000000000000000000000000000001788fb0bc4bc40000000000000000000000006803a03a02f22f22f22f20000000000000000000000000000000060fb8fb8bcabca0000000000000000000000000000004b84b82f32f32f300000000000000000000000000000000017a0fc0bd0bd00000000000000000000000000000000004bc3f22f5af580000000000000000000000000000000017b8fd0bdcbdc0000000000000000000000000000005f04c02f82f82f80000000000000000000000000000001520fd8fd8be2be20000000000000000000000000000000005f43f82fa2fa0000000000000000000000000700da0da0da0becbecbec0000000000000000000000000000000183fa3fa2fbafb80000000000000000000000000000000017e8ff0bf4bf40000000000000000000000000000006d83fe3fe2feafe8000000000000000000000000000000001801000c00c00000000000000000000000000000000558402402301b018000000000000000000000000000001b81340c08c08c080000000000000000000000000000000006064043033030000000000000000000000000000000001351018c12c1200000000000000000000000000000000060c4083063060000000000000000000000000000001361360c1cc1cc1c00000000000000000000000000000046840a40a307b078000000000000000000000000000000001849030c24c2400000000000000000000000000000056840e40e30ab0a8000000000000000000000000000000001861040c30c3000000000000000000000000000000001841241230db0d8000000000000000000000001701100b80c38c38c38c3800000000000000000000000000000000061e41430f30f0000000000000000000000000000001880e00c40c40c40000000000000000000000000000000018416416310b1080000000000000000000000000000013a13a0c44c44c4400000000000000000000000000000000062441831231200000000000000000000000000000000013b1068c4ec4e00000000000000000000000000000000062a41c31531500000000000000000000000000000018b13c0c58c58c580000000000000000000000000000002e841e41e316b168000000000000000000000000700e20e20e20c5cc5cc5c00000000000000000000000000000000063042031831800000000000000000000000000000008a1089088c66c6600000000000000000000000000000000063642431b31b0000000000000000000000000000001621099098c72c72000000000000000000dc07406e048848827e27e31db1d80000000000000000000000000000000018f10a0c78c780000000000000000000000000000003d842a42a31fb1f8000000000000000000000000000001901400c80c80c8000000000000000000000000000000000064242c32132100000000000000000000000000000 <<< 20608) +
      0x14110b8c8ac8a0000000000000000000000000000000006484303243240000000000000000000000000000001cc1420c94c94c94000000000000000000000000000000598432432325b258000000000000000000000001a00f80f80c98c98c98c9800000000000000000000000000000000064e4343273270000000008804c04402602a817c1540be0a18a18c9ec9e000000000000000000000000000000738436436328b2880000000000000000000000000000000019510e0ca8ca800000000000000000000000000000001843a43a32bb2b8000000000000000000000000000001960e80cb0cb0cb0000000000001900d00c808207d04103e828a28a32cb2c80000000000000000000000000000000019690f0cb4cb40000000000000000000000000004a04a032e32e32e32e00000000000000000000000000000016a10f90f8cbacba00000000000000000000000000000051851832f32f32f0000000000000000000000000000000001981100cc0cc000000000000000000000000000000000051c442331b318000000000000000000000000000000001999110cccccc0000000000000000000000000000006685203343343340000000000000000000000000000000061119118cd2cd200000000000000000000000000000000066c4483363360000000000000000000000000001d61490eb0a48cdacda0000000000000000000000000000005b844a44a337b3780000000000000000000000000000000019c9130ce4ce40000000000000000000000000000006743b033a33a33a0000000000000000000000000000000ae1139138ceacea00000000000000000000000000000000067845033c33c0000000000000000000000000000001da1149148cf6cf600000000000000000000000000000067c53033e33e33e00000000000000000000000000000000019f9150cfccfc00000000000000000000000000068040034034034034000000000000000000000000000000000014d1158d02d020000000000000000000000000006203b83b83413413410000000000000000000000000000000001a11160d08d080000000000000000000000000000005385383433433430000000000000000000000000000000061169168d0ed0e0000000000000000000000000006884c03443443443440000000000000000000000000000000001a29170d14d1400000000000000000000000000000040845e45e346b468000000000000000000000000000000001a41180d20d200000000000000000000000000000005d8462462349b498000000000000000000000000000000001a59190d2cd2c00000000000000000000000000000001846646634cb4c8000000000000000000000000000001521520d34d34d3400000000000000000000000000000000069c46834e34e0000000000000000000000000001e41340f20d3cd3cd3c00000000000000000000000000000000054c46a34fb4f8000000000000000000001a81000d40d40d40d40d40d400000000000000000000000000000000006a246c3513510000000000000000000000000000001a91540d48d48d4800000000000000000000000000000079846e46e352b528000000000000000000000000000000001aa11c0d50d50000000000000000000dc07c06e04d84d82aa2aa354b5480000000000000000000000000000000611c91c8d56d560000000000000000000000000000006ac3d03563563560000000000000000000000000000000001ab91d0d5cd5c000000000000000000000000000000018476476358b588000000000000000000000000001ea1570f50ab8d66d660000000000000000000000000000000006b447835a35a00000000000000000000000000000017e11e91e8d6ed6e0000000000000000000000000000006b856035c35c35c0000000000000000000000000000000001ae91f0d74d7400000000000000000000000000000000056447e35eb5e8000000000000000000000000000000001b01200d80d800000000000000000000000000000005685683613613610000000000000000000000000000000061209208d86d86000000000000000001a414a0e709d86043de2b5241b624000000000000000000000000000000001b19210d8cd8c0000000000000000000000000000006c83e03643643640000000000000000000000000000001821219218d92d920000000000000000000000000000000006cc4883663660000000000000000000000000000001f21229228d9ed9e0000000000000000000000000000000006d248c3693690000000000000000000002601701300b80da8da8da8da80000000000000000000000000000004f848e48e36ab6a8000000000000000000000000000001f415e0dacdacdac0000000000000000000000000000000006d849036c36c00000000000000000000000000000000015f1248db6db60000000000000000000000000000000006de49436f36f0000000000000000000000000000001b81600dc0dc0dc0000000000000000000000000000000018496496370b708000000000000000000000000000000001b91260dc8dc80000000000000000000000000000002e849a49a373b738000000000000000000000000001ba1100dd0dd0dd0dd00000000000000000000000000000000006ea49c37537500000000000000000000000000000018a1279278ddadda0000000000000000000000000000000006f04a03783780000000000000000000000000700fe0fe0fe0de4de4de40000000000000000000000000000000184a24a2379b798000000000000000000000000000001bd1640de8de8de80000000000000000000000000000000006f64a437b37b0000000000000000000000000000000001651298df2df20000000000000000000000000000000006fc4a837e37e0000000000000000000000000000001661660dfcdfcdfc0000000000000000000000000000006384aa4aa37fb7f8000000000000000000000000000001c01000e00e00e000000000000000000000000000000000007024ac38138100000000000000000000000000000000612b92b8e0ae0a0000000000000000000000000000000007084b038438400000000000000000000000000000000612c92c8e16e160000000000000000000000000005205203863863863860000000000000000000000000000000001c392d0e1ce1c0000000000000000000000000000006484b64b6388b8880000000000000000000000000000016a16a0e24e24e240000000000000000000000000000000007144b838a38a00000000000000000000000000000000016b12e8e2ee2e00000000000000000000000000000000071a4bc38d38d00000000000000000000000000000020816c0e38e38e380000000000000000000000000000000184be4be38eb8e8000000000000000000000000000000001c81300e40e400000000000000000000000000000008284c24c2391b918000000000000000000000000000000001c99310e4ce4c0000000000000000000000000000004684c64c6))) <<< 164736) +
      ((((((0x394b948000000000000000000000000701061061060e54e54e5400000000000000000000000000000000072c4c83963960000000000000000000000000000000061329328e5ee5e0000000000000000000000000000007305c03983983980000000000000000000000000000000001cc9330e64e640000000000000000000000000000000005c44ce39ab9a8000000000000000000000000000000001ce1340e70e700000000000000000000000000000005c85c839d39d39d0000000000000000000000000000000061349348e76e7600000000000000000000000000000000073e4d439f39f0000000000000000000000000002121731090b98e7ee7e0000000000000000000000007404003a03a03a03a03a00000000000000000000000000000000061359358e82e820000000000000000000000000000000007444d83a23a200000000000000000000000000018810a10a0e8ce8ce8c0000000000000000000000000000006784da4da3a3ba38000000000000000000000000000000001d29370e94e940000000000000000000000000000008584de4de3a6ba68000000000000000000000000000001761760e9ce9ce9c0000000000000000000000000000000007504e03a83a80000000000000000000000000000000001771388ea6ea60000000000000000000000000000007544303aa3aa3aa0000000000000000000000000000000001d59390eaceac0000000000000000000000000000007585e03ac3ac3ac0000000000000000000000000000001a21399398eb2eb200000000000000000000000000000000075c4e83ae3ae0000000006806803a03a02082081221220bc8bc8ebaeba0000000000000000000000000000003784ea4ea3afbaf8000000000000000000001d81000ec0ec0ec0ec0ec0ec00000000000000000000000000000000007624ec3b13b10000000000000000000000000001581580ec8ec8ec8ec80000000000000000000000000000000184ee4ee3b2bb28000000000000000000000000000000001da13c0ed0ed00000000000000000000000000000006984f24f23b5bb58000000000000000000000000000001db17c0ed8ed8ed800000000000000000000000000000000076e4f43b73b70000000000000000000000000000001dc1100ee0ee0ee00000000000000000000000000000000005f44f63b8bb88000000000000000000000000000000001dd13e0ee8ee80000000000000000000000000000005f85f83bb3bb3bb00000000000000000000000000000022213e93e8eeeeee00000000000000000000000000000000077a4fc3bd3bd0000000000000000000000000000001aa13f93f8efaefa0000000000000000000000001c04484484483bf3bf3bf0000000000000000000000000000000001e01400f00f000000000000000000000000000000000185025023c1bc18000000000000000000000001a01281280f08f08f08f08000000000000000000000000000af060444c3023c2bc28000000000000000000000000000000001e19410f0cf0c0000000000000000000000000000000185065063c4bc48000000000000000000000000000001821820f14f14f1400000000000000000000000000000000078c5083c63c60000000000000000000000000000000001831428f1ef1e0000000000000000000000000007905803c83c83c83c80000000000000000000000000000000001e49430f24f240000000000000000000000000000007946103ca3ca3ca0000000000000000000000000000000061439438f2af2a0000000000000000000000000000000007985103cc3cc0000000000000000000000000701161161160f34f34f340000000000000000000000000000005885125123cdbcd8000000000000000000000000000000001e79450f3cf3c0000000000000000000007a04003d03d03d03d03d03d000000000000000000000000000000022e1459458f42f420000000000000000000000000000000007a45183d23d20000000000000000000000000000000061469468f4ef4e0000000000000000000000000000008c06203d43d43d40000000000000000000000000000000001ea9470f54f5400000000000000000000000000000000062451e3d6bd68000000000000000000000000000000001ec1480f60f600000000000000000000000000000006286283d93d93d90000000000000000000000000000001b61489488f66f660000000000000000000008807404403a03da3da3da3da0000000000000000000000000000000001ed9490f6cf6c0000000000000000000000000007b84c03dc3dc3dc3dc0000000000000000000000000000000061499498f72f720000000000000000000000000000000007bc5283de3de00000000000000000000000000000000614a94a8f7ef7e0000000000000000000000007c04003e03e03e03e03e00000000000000000000000000000000001f094b0f84f840000000000000000000000000000007c44703e23e23e20000000000000000000000000000001ba14b94b8f8af8a0000000000000000000000000000006386383e33e33e30000000000000000000000000000000001f214c0f90f9000000000000000000000000000000000063c5323e5be58000000000000000000000000000000001f394d0f9cf9c0000000000000000000000000000007d06403e83e83e80000000000000000000000000000000ae14d94d8fa2fa20000000000000000000000000009a05b04783e93e93e90000000000000000000000000000000001f514e0fa8fa80000000000000000000000000000006f853a53a3ebbeb8000000000000000000000000000000001f694f0fb4fb40000000000000000000000000000005b853e53e3eebee800a00a006806803e03e02082081361360c98c98fbefbe0000000000000000000000000000000007e05403f03f00000000000000000000000000000000061509508fc6fc60000000000000000000000000000007e46503f23f23f20000000000000000000000000000000001f99510fccfcc0000000000000000000000000007e85c03f43f43f43f40000000000000000000000000000000001951518fd2fd20000000000000000000000000000000007ec5483f63f60000000000000000000000000000002441960fdcfdcfdc00000000000000000000000000000001854a54a3f7bf78000000000000000000000000000000001fc9530fe4fe4000000000000001280dc09406e05c85c832e32e3f9bf98000000000000000000000000000002461539538feafea0000000000000000000000000000000007f85503fc3fc0000000000000000000000000000001c61549548ff6ff60000000000000000000000000000007fc4903fe3fe3fe0000000000000000000000000000000001ff9550ffcffc000000000000000001d418611109d871c4923332aabffc0000000000000000000000000000000615595590030020000000000000000000000000000006686684014014010000000000000000000000000000000002 <<< 20608) +
      0x1156100900800000000000000000000000000000000066c55a403c03800000000000000000000000000000000202957101501400000000000000000000000000000080c6704064064060000000000000000000000000000001ca157957901b01a00000000000000000000000000000000081056040840800000000000000000000000000024e19d1270ce90230220000000000000000000000000000004f8562562409c09800000000000000000000000000178178102902902902800000000000000000000000000000000081656440b40b000000000000000000000000000000206128103103103000000000000000000000000000000001856656640cc0c80000000000000000000000000000000020715a103903800000000000000000000000000000094856a56a40fc0f8000000000000000000000000000002081a0104104104000000000000000000000000000000000082256c4114110000000000000000000000000000000001a115b904b04a0000000000000000000000001c04a84a84a841341341300000000000000000000000000000000020a15c10510500000000000000000000000000000006886884154154150000000000000000000000000000000f615c95c905705600000000000000000000000000000000082e5744174170000000000000000000000000000001d215d95d906306200000000000000000000000000000000083457841a41a00000000000000000000000000000000615e95e906f06e00000000000000000000000000000000083a57c41d41d0000000000000000000002201f01100f8107907907907800000000000000000000000000000037857e57e41ec1e8000000000000000000000000000001a61a6107d07d07c00000000000000000000000000000000084058042042000000000000000000000000007012e12e12e108508508400000000000000000000000000000000069c582421c21800000000000000000000000000000000211961108d08c0000000000000000000000000000008486a042442442400000000000000000000000000000025e161961909309200000000000000000000000000000000084c588426426000000000000000000000000000000006162962909f09e0000000000000000000000000000008504c042842842800000000000000000000000000000000021496310a50a400000000000000000000000068052052042a42a42a42a0000000000000000000000000000001da16396390ab0aa0000000000000000000000000009886ac4c435642bc2b80000000000000000000000000000000021616410b10b00000000000000000000000000000002e859259242dc2d8000000000000000000000000000002171ac10b90b90b800000000000000000000000000000000085e59442f42f00000000000000000020020010c10c10c10c10c10c10c00000000000000000000000000000000006b4596430c3080000000000000000000000000000000021916610c90c80000000000000000000000000000006b86b84334334330000000000000000000000000000001de16696690cf0ce00000000000000000000000000000000086a59c43543500000000000000000000000000000021b13410d90d90d800000000000000000000000000000001859e59e436c3680000000000000000000000000000000021c16810e10e00000000000000000000000000000009a85a25a2439c3980000000000000000000000000000000021d96910ed0ec0000000000000000000000000000007885a65a643cc3c80000000000000000000000000000026c1b210f50f50f400000000000000000000000000000000087c5a843e43e0000000000000000000000000000000001b316a90ff0fe00000000000000000000000088080044044044044044000000000000000000000000000000000022096b11051040000000000000000000000000000008846d044244244200000000000000000000000000000000616b96b910b10a0000000000000000000000000000000008885b04444440000000000000000000000000000001e616c96c911711600000000000000000000000000000000088e5b444744700000000000000000000000000000010216d96d91231220000000000000000000000000000000008945b844a44a00000000000000000000000007013a13a13a112d12d12c0000000000000000000000000000000185ba5ba44bc4b8000000000000000000000000000002261b8113113113000000000000000000000000000000000089a5bc44d44d0000000000000000000002601d01300e811391391391380000000000000000000000000000000006e45be44ec4e80000000000000000000000000000000022817011411400000000000000000000000000000006e86e845145145100000000000000000000000000000019217097091471460000000000000000000000000000008a44f0452452452000000000000000000000000000000000229971114d14c0000000000000000000000000000000185c65c6454c5480000000000000000000000000000000022b17211591580000000000000000000000000000007b85ca5ca457c5780000000000000000000000000000000022c97311651640000000000000000000000000000000185ce5ce45ac5a8000000000000000000000000000001be1be116d16d16c0000000000000000000000000000000008b85d045c45c0000000000000000000000000000000001bf174917717600000000000000000000000068056056045e45e45e45e00000000000000000000000000000000022f975117d17c000000000000000000000000000000a007004604604600000000000000000000000000000001f217597591831820000000000000000000000000000000008c45d8462462000000000000000000000000000000282176976918f18e0000000000000000000000000000000008ca5dc465465000000000000000000000000000000006177977919b19a0000000000000000000000000006205085084674674670000000000000005203702901b819a19a0e18e1919f19e0000000000000000000000000000000008d05e04684680000000000000000000000000000001f617897891a71a60000000000000000000000000000008d471046a46a46a00000000000000000000000000000000023597911ad1ac0000000000000000000000000000000007145e646cc6c80000000000000000000000000000000023717a11b91b800000000000000000000000000000071871846f46f46f00000000000000000000000000000000617a97a91bf1be00000000000000000080080047047047047047047047000000000000000000000000000000000023897b11c51c4000000000000000000000000000af071c51438e471c718000000000000000000000000000001fa17b97b91cb1ca0000000000000000000000000000000008e85f047447400000000000000000000000007014614614611d51d51d40000000000000000000000000000000185f25f2475c7) <<< 41216) +
      ((0x580000000000000000000000000000000023b97d11dd1dc000000000000000000000000000b0068047847847847800000000000000000000000000000028e17d97d91e31e200000000000000000000000000000072872847947947900000000000000000000000000000000023d17e11e91e800000000000000000000000000000000072c5fa47bc7b80000000000000000000000000000023e14811f11f11f00000000000000000000000000000000008fa5fc47d47d00000000000000000000000000000023f1cc11f91f91f80000000000000000000000000000005885fe5fe47ec7e8000000000000000000000000000000002401801201200000000000000000000000000000000018602602481c81800000000000000000000000000000000241981120d20c000000000000000000000000880880484484484484484000000000000000000000000000000202181981921321200000000000000000000000000000000090c608486486000000000000000000000000000000006182982921f21e000000000000000000000000000000910740488488488000000000000000000000000000000000244983122522400000000000000000000000000000091453048a48a48a0000000000000000000000000000000001d1183922b22a00000000000000000000000000000000091861048c48c0000000000000000000000000000001d21d21235235234000000000000000000000000000000a6861261248dc8d8000000000000000000000000001a81a8123923923923800000000000000000000000000000000091e61448f48f00000000000000000020020012412412412412412412400000000000000000000000000000003d8616616490c9080000000000000000000000007014e14e14e12452452440000000000000000000000000000000009246184924920000000000000000000000000000001aa186986924f24e000000000000000000000000000a7875453c3aa494c9480000000000000000000000000000000024a987125525400000000000000000000000000000082861e61e496c968000000000000000000000000000001d61d6125d25d25c0000000000000000000000000000000009306204984980000000000000000000000000000000001d718892672660000000000000000000009807c04c03e049a49a49a49a00000000000000000000000000000000024d989126d26c00000000000000000000000000000093876049c49c49c0000000000000000000000000000000061899899273272000000000000004382bc17a0e109d88345463b1313c9d40000000000000000000000000000000024f18a1279278000000000001601580dc0ac06e06b86b83b23b249ec9e8000000000000000000000000002a416c152127d27d27c00000000000000000000000000000083862a62a49fc9f800000000000000000000250200128128128128128128000000000000000000000000000000000094262c4a14a10000000000000000000000000000002a618b98b928b28a0000000000000000000000000000000009486304a44a400000000000000000000000000000016e18c98c9297296000000000000000000000000000000aa07704a64a64a600000000000000000000000000000000025398d129d29c0000000000000000000000000000000007746364a8ca880000000000000000000000000000000025518e12a92a80000000000000000000000000000007787784ab4ab4ab00000000000000000000000000000000618e98e92af2ae0000000000000000000000000009585c04ac4ac4ac4ac00000000000000000000000000000000025698f12b52b400000000000000000000000000000046863e63e4aecae80000000000000000000000000000000025819012c12c00000000000000000000000000000008586426424b1cb180000000000000000000000000000000025999112cd2cc0000000000000000000000000000009685604b44b44b40000000000000000000000000000001b619199192d32d20000000000000000000000000000007887884b54b54b500000000000000000000000000000000025b19212d92d800000000000000000000000000000000078c64a4b7cb780000000000000000000000000000000025c99312e52e40000000000000000000000000000009747904ba4ba4ba00000000000000000000000000000021a19399392eb2ea0000000000000000000000001c05685685684bb4bb4bb00000000000000000000000000000000025e19412f12f00000000000000000000000000000000186526524bdcbd80000000000000000000000000000000025f99512fd2fc0000000000000000000000009808004c04c04c04c04c000000000000000000000000000000000619599593033020000000000000000000000000000000009846584c24c200000000000000000000000000000021e196996930f30e0000000000000000000000000000009887a04c44c44c400000000000000000000000000000000026299713153140000000000000000000000006805e05e04c64c64c64c60000000000000000000000000000000001e9197931b31a0000000000000000000000000000000009906604c84c80000000000000000000000000000002bc1ea13253253240000000000000000000000000000004086626624c9cc9800000000000000000000000000000000265999132d32c000000000000000000000000000000af86666664ccccc80000000000000000000000000000000026719a133933800000000000000000000000000000001866a66a4cfccf80000000000000000000000000000026816013413413400000000000000000000000000000000009a266c4d14d100000000000000000000000000000000619b99b934b34a0000000000000000000000000000007b87b84d34d34d300000000000000000000000000000000026a19c13513500000000000000000000000000000000007bc6724d5cd580000000000000000000000000000000026b99d135d35c0000000000000000000000000000009b07c04d84d84d800000000000000000000000000000000619d99d93633620000000000000000000000000000000009b46784da4da0000000000000000000000000002c61f11630f8936b36a00000000000000000000000000000001867a67a4dbcdb80000000000000000000000000000000026e99f13753740000000000000000000000000000009bc5904de4de4de00000000000000000000000000000022a19f99f937b37a0000000000000000000000000000000009c06804e04e00000000000000000000000000000002ca1a09a093873860000000000000000000000000000009c47d04e24e24e20000000000000000000000000000000002719a1138d38c0000000000000000000000000000000007d46864e4ce480000000000000000000000007016616616613953953940000000000000000000000000000000009cc6884e64e60000000000000000000000000000001f61f6139d39d39c000000000 <<< 20608) +
      0x8b868a68a4e7ce78000000000000000000000000000000002749a313a53a40000000000000000000009408804a04a04ea4ea4ea4ea0000000000000000000000000000000061a39a393ab3aa0000000000000000000000000000000009d86904ec4ec0000000000000000000000000000000ae1a49a493b73b60000000000000000000000000000000009de6944ef4ef00000000000000000020020013c13c13c13c13c13c13c00000000000000000000000000000008c86966964f0cf08000000000000000000000000000001fa1fa13c53c53c40000000000000000000000000000000009e46984f24f200000000000000000000000007016a16a16a13cd3cd3cc0000000000000000000000000000000007ec69a4f3cf380000000000000000000000000000000027a9a713d53d40000000000000000000000000000009ec7f04f64f64f60000000000000000000000000000002d61a79a793db3da0000000000000000000000000000000009f06a04f84f80000000000000000000000000000002361a89a893e73e60000000000000000000000000000009f45b04fa4fa4fa00000000000000000000000000000000027d9a913ed3ec0000000000000000000000000009f87404fc4fc4fc4fc0000000000000000000000000000000de1a99a993f33f2000000000000000000000000000b687fc5b43fe4fdcfd80000000000000000000000000000000027f1aa13f93f80000000000000000000000000000000186aa6aa4ffcff8000000000000000000000000000002802001401401400000000000000000000000000000000000a026ac5015010000000000000000000000000000000002011ab940b40a000000000000000000000000000000000a086b050450400000000000000000000000000000020220214154154140000000000000000000000000000000186b26b2505d058000000000000000000000000000000002839ad141d41c000000000000000000000000000000a105c05085085080000000000000000000000000000000061ad9ad9423422000000000000000000000000000000000a146b850a50a0000000000000000000000000000002e21ae9ae942f42e00000000000000000000000110098050c50c50c50c50c0000000005805805e03702f01b81d61d61029029433432000000000000000000000000000000000a1a6bc50d50d0000000000000000000000000000000061af9af943b43a000000000000000000000000000000b9081850f50f50f0000000000000000000000000000000002881b0144144000000000000000000000000000000000081c6c2511d118000000000000000000000000001d81d81449449449448000000000000000000000000000000000a266c451351300000000000000000000000000000028a20814514514500000000000000000000000000000009086c66c6514d1480000000000000000000000000000000028b1b214594580000000000000000000000000000007686ca6ca517d1780000000000000000000000000000000028c9b314654640000000000000000000000000000006486ce6ce51ad1a80000000000000000000000000000000028e1b41471470000000000000000000000000000bb07705d851d51d51d0000000000000000000000000000002461b49b49477476000000000000000000000000000000a3c83051e51e51e00000000000000000000000000000000028f9b5147d47c000000000000000000000a4080052052052052052052000000000000000000000000000000000020d1b59483482000000000000000000000000000000000a446d852252200000000000000000000000000000020e20e148d48d48c0000000000000000000000000000000186da6da523d238000000000000000000000000000002921781491491490000000000000000000000000000000000a4a6dc52552500000000000000000000000000000024a1b79b7949b49a000000000000000000000000000000000a506e05285280000000000000000000000000000000061b89b894a74a6000000000000000000000000000000000a566e452b52b0000000000000000000000000000000061b99b994b34b200000000000000000000000000000084884852d52d52d0000000000000000000000000000000002971ba14b94b800000000000000000000000000000000084c6ea52fd2f80000000000000000020020014c14c14c14c14c14c14c0000000000000000000000000000000000a626ec5315310000000000000000000000000000002f821414c94c94c80000000000000000000000000000000186ee6ee532d3280000000000000000000000000000000029a1bc14d14d0000000000000000000000000000000be86f26f2535d358000000000000000003a02e01d01700e814d94d94d94d8000000000000000000000000000000000a6e6f45375370000000000000000000000000000002521bd9bd94e34e20000000000000000000000001c05f85f85f853953953900000000000000000000000000000000029d1be14e94e8000000000000003b82641fe13b0b2894c5fa42f37cd3ac0000000000000000000000000000011a1be9be94ef4ee000000000000000000000000000000a7886053c53c53c00000000000000000000000000000000029e9bf14f54f40000000000000000000000000007a07a053e53e53e53e0000000000000000000000000000000002191bf94fb4fa000000000000000000000000000000000a8070054054000000000000000000000000000000021a21a1505505504000000000000000000000000000000958702702541d418000000000000000000000000000000002a19c1150d50c000000000000000000000000000f5086c604436543d438000000000000000000000000000000ba1c19c19513512000000000000000000000000000000000a8c708546546000000000000000000000000070182182182151d51d51c0000000000000000000000000000004f870a70a547d478000000000000000000000000002a41a01521521521520000000000000000000000000000000000a9270c5495490000000000000000000000000000003061c39c3952b52a00000000000000000000000000000087887854b54b54b0000000000000000000000000000000002a61c4153153000000000000000000000000000000000087c71254dd4d8000000000000000000000000000002a71841539539538000000000000000000000000000000000a9e71454f54f0000000000000000000000000000002a82201541541540000000000000000000000000000000018716716550d508000000000000000000000000000000002a91c6154954800000000000000000000000000000097871a71a553d538000000000000000000000000002aa1f01551551551550000000000000000000000000000000000aaa71c5555550000000000000000000000000000000061c79c7955b55a000000000000000000000000000000000ab072055855800000000000000000000)) <<< 82368) +
      ((((0x1f21c89c89567566000000000000000000000000000000ab489055a55a55a0000000000000000000000000000000002ad9c9156d56c000000000000000000000000000000ab862055c55c55c0000000000000000000000000000000002251c99573572000000000000000000000000000000000abc72855e55e000000000000000000000000000000226226157d57d57c000000000000000000000000000000c4872a72a55fd5f8000000000000000000002b02001581581581581581580000000000000000000000000000000000ac272c5615610000000000000000000000001a81a81a8158958958958800000000000000000000000000000001872e72e562d6280000000000000000000000007018a18a18a158d58d58c000000000000000000000000000000000ac87305645640000000000000000000000000000002661cc9cc9597596000000000000000000000000000c588a462c452566d668000000000000000000000000000000002b39cd159d59c0000000000000000000000000000006a8736736568d6880000000000000000000000000000022a22a15a55a55a4000000000000000000000000000000000ad473856a56a00000000000000000000000000000000022b1ce95af5ae000000000000000000000000000000000ada73c56d56d0000000000000000000000000000002b722c15b95b95b80000000000000000000000000000009a873e73e56ed6e8000000000000000000000000000000002b81d015c15c00000000000000000000000001c06386386385715715710000000000000000000000000000000061d09d095c75c6000000000000000000000a408805205205725725725720000000000000000000000000000000002b99d115cd5cc000000000000000000000000000000c78746746574d748000000000000000000000000000000002bb1d215d95d80000000000000000000000000000009b874a74a577d7780000000000000000000000000000032023015e15e15e0000000000000000000000000000000000af274c5795790000000000000000000000000000000002311d395eb5ea000000000000000000000000000000000af875057c57c00000000000000000000000000000023223215f55f55f400000000000000000000000000000001875275257dd7d8000000000000000004a026025013012815f95f95f95f8000000000000000000000000000000000afe75457f57f0000000000000000000000000002c020016016016016000000000000000000000000000000009c8756756580d808000000000000000000000000000000002c11d6160960800000000000000000000000000000001875a75a583d838000000000000000000000000000000002c29d71615614000000000000000000000000000000b0c6505865865860000000000000000000000000000000f61d79d7961b61a0000000000000000000000000000008d88d85875875870000000000000000000000000000000002c41d816216200000000000000000000000000000000008dc762589d898000000000000000000000000000000002c59d9162d62c000000000000000000000000000000b188e058c58c58c0000000000000000000000000000000061d99d99633632000000000000000000000000c4065865865858d58d58d0000000000000000000000000000000002c71da16396380000000000000000000000000000006d876a76a58fd8f8000000000000000002002001641641641641641641640000000000000000000000000000000000b2276c5915910000000000000005c03e02e01f01700f816496496496480000000000000000000000000000009e876e76e592d928000000000000000000000000000000002ca1dc1651650000000000000000000000000000000018772772595d958000000000000000000000000000002cb23c1659659658000000000000000000000000000000000b2e77459759700000000000000000000000000000000023d1dd9663662000000000000000000000000000000000b3477859a59a00000000000000000000000000000033423e166d66d66c0000000000000000000000000000009f877a77a59bd9b8000000000000000000000000000000002ce9df1675674000000000000000000000000000000cd877e77e59ed9e8000000000000000000000000000000002d01e016816800000000000000000000000000000002e87827825a1da18000000000000000000000000000002d119c1689689688000000000000000000000000000000000b467845a35a3000000002681a414a0af073844c30220d19c920cf0b68f0000000000000000000000009809805a45a45a45a45a40000000000000000000000000000002821e19e196936920000000000000000000000000000009089085a55a55a50000000000000000000000000000000002d31e2169969800000000000000000000000000000000090c78a5a7da78000000000000000000000000000000002d49e316a56a4000000000000000000000000000000b549105aa5aa5aa0000000000000000000000000000000061e39e396ab6aa000000000000000000000000000000000b587905ac5ac00000000000000000000000000033e24519f12296b36b2000000000000000000000000000000a187927925addad8000000000000000000000000000000002d79e516bd6bc000000000000000000000000000000b606805b05b05b00000000000000000000000000000000061e59e596c36c2002802801601601a80dc0d406e084884848e48e5b1db18000000000000000000000000000000002d91e616c96c8000000000000000000000000000000d0879a79a5b3db38000000000000000000000000000002da24816d16d16d0000000000000000000000000000000000b6a79c5b55b50000000000000000000002b022015815816d96d96d96d800000000000000000000000000000000092479e5b6db68000000000000000000000000003442141a216dd6dd6dc000000000000000000000000000000000b707a05b85b800000000000000000000000000000024a24a16e56e56e40000000000000000000000000000000187a27a25b9db98000000000000000000000000000000002dd9e916ed6ec0000000000000000000000000000008587a67a65bcdbc8000000000000000000000000000000002df1ea16f96f8000000000000000000000000000000a387aa7aa5bfdbf8000000000000000000000002e02001701701701701700000000000000000000000000000000000b827ac5c15c100000000000000000000000000021821817097097097080000000000000000000000000000000187ae7ae5c2dc280000000000000000000000000000024e24e170d70d70c000000000000000000000000000000000b887b05c45c40000000000000000000000000701a61a61a6171571571400000000000000000000000000000000093c7b25c5dc58000000000000000000000000000000002e39ed171d71c00000000000000 <<< 20608) +
      0xb909405c85c85c800000000000000000000000000000034e1ed9ed9723722000000000000000000000000000000000b947b85ca5ca0000000000000000000000000000001021ee9ee972f72e000000000000000000000000000000b986a05cc5cc5cc0000000000000000000000000000000002e69ef17357340000000000000000000000000000000187be7be5cedce8000000000000000000000000003522531a9129973f73e000000000000000000000000000000000ba07c05d05d00000000000000000000000000000002961f09f09747746000000000000000000000000000000ba49505d25d25d20000000000000000000000000000000002e99f1174d74c0000000000000000000000000000000009547c65d4dd48000000000000000000000000000000002eb1f217597580000000000000000000000000000009589585d75d75d70000000000000000000000000000000061f29f2975f75e000000000000000000000000000bb08805d85d85d85d80000000000000010a0ab08e84ec31e2991ab92b4f97761000000000000000000000000000000000bb27cc5d95d90000000000000000000000000000002ed1ac1769769768000000000000000000000000000000a687ce7ce5dadda8000000000000000000000000000000002ee1f41771770000000000000000000000000000000d687d27d25ddddd8000000000000000000000000000000002ef9f5177d77c000000000000000000000bc08005e05e05e05e05e05e00000000000000000000000000000001621f59f59783782000000000000000000000000000000d709685e15e15e10000000000000000000000000000000002f11f6178978800000000000000000000000000000000096c7da5e3de38000000000000000000000000002f21d01791791791790000000000000000000000000000000000bca7dc5e55e50000000000000000000000000000002f325c17997997980000000000000000000000000000004f87de7de5e6de68000000000000000000000000000000002f41f817a17a0000000000000000001b80f20f208988984ba4ba5e8de88000000000000000000000000000000061f89f897a77a6000000000000000000000000000000000bd67e45eb5eb0000000000000000000000000000002a21f99f997b37b2000000000000000000000000000000000bdc7e85ee5ee0000000000000000000000003101b21b21b217bd7bd7bc0000000000000000000000000000000187ea7ea5efdef8000000000000000000000000000002f826017c17c17c0000000000000000000000000000000000be27ec5f15f10000000000000000000000000000000002611fb97cb7ca000000000000000000000000000000000be87f05f45f400000000000000000000000000000026226217d57d57d4000000000000000000000000000000a987f27f25f5df58000000000000000000000000000002fb1b417d97d97d8000000000000000000000000000000000bee7f45f75f70000000000000000000000000000000061fd9fd97e37e2000000000000000000000000000000000bf47f85fa5fa0000000000000000000000000000000061fe9fe97ef7ee000000000000000000000000000000000bfa7fc5fd5fd0000000000000000000000001d81d81d817f97f97f97f8000000000000000000000000000000aa87fe7fe5fedfe80000000000000000000000000000026626617fd7fd7fc000000000000000000000000000000000c008006006000000000000000000000000000000000002672009807806000000000000000000000000000000000c068046036030000000000000000000000000000003702681811811810000000000000000000000000000000768806806604e048000000000000000000000000000000003032021819818000000000000000000000000000000dc880a80a607e07800000000000000000000000000000000304a03182582400000000000000000000000000000001880e80e60ae0a8000000000000000000000000003741dc1ba182d82d82c000000000000000000000000000000000c1881060c60c000000000000000000000000000000006204a049837836000000000000000000000000000000c1c9b060e60e60e000000000000000000000000000000000307a05183d83c00000000000000080080080061061061061061061061000000000000000000000000000000000026d2059843842000000000000000000000000000000000c2481861261200000000000000000000000000000026e26e184d84d84c0000000000000000000000000000005b881a81a613e1380000000000000000000000000000000030aa071855854000000000000000000000000000de89bc6f44de615e158000000000000000004c0290260148148185985985985800000000000000000000000000000001881e81e616e1680000000000000000000000000000000030c20818618600000000000000000000000001c06f86f86f86196196190000000000000000000000000000002b6208a0898678660000000000000000000000000008e08e061a61a61a61a00000000000000000000000000000000030da09186d86c000000000000000000000001100b8061c61c61c61c61c00000000000000000000000000000037e209a0998738720000000000000000000000000000009c89c861d61d61d00000000000000000000000000000000030f20a18798780000000000000000000000000000000009cc82a61fe1f8000000000000000000000000000003101c01881881880000000000000000000000000000000000c4282c6216210000000000000000000000000000003112741889889888000000000000000000000000000000ae882e82e622e2280000000000000000000000000000000031220c1891890000000000000000000000000f208f079047862562562500000000000000000000000000000000620ca0c9897896000000000000000000000000000000000c4e83462762700000000000000000000000000000000620da0d98a38a2000000000000000000000000000000000c5483862a62a0000000000000000000000000000002be20ea0e98af8ae000000000000000000000000000000c589e062c62c62c000000000000000000000000000000000316a0f18b58b4000000000000000000000000000000c5c71062e62e62e00000000000000000000000000000000027920f98bb8ba000000000000000000000000000000000c6084063063000000000000000000000000000000027a27a18c58c58c4000000000000000000000000000000e28842842631e318000000000000000000000001e81e81e818c98c98c98c8000000000000000000000000000000000c668446336330000000000000000000000000000002c2211a1198d38d20000000000000000000000001c071871871863563563500000000000000000000000000000000031b21218d98d800000000000000000000000000000001884a84a637e378000000000000000000000000) <<< 41216) +
      ((0x3d427d1c713e98e38e2000000000000000000000000000000000c7284c639639000000000000000000000000000000006213a1398eb8ea0000000000000000000000000000009f89f863b63b63b00000000000000000000000000000000031e21418f18f00000000000000000000000000000000009fc85263de3d8000000000000000004402f022017817818f98f98f98f8000000000000000000000000000000000c7e85463f63f0000000000000000000000000000003202801901901900000000000000000000000000000000918856856640e4080000000000000000000000000000000032121619099080000000000000000000000001c0728728728643643643000000000000000000000000000000006216a16990f90e000000000000000000000000000000000c8a85c6456450000000000000000000000000002482481919919919918000000000000000000000000000000e5885e85e646e46800000000000000000000000000000000324218192192000001040c607504782941861ad0f78924596507430e48c000000000000000000000000000000de218a189927926000000000000000000000000000000e60a1064a64a64a000000000000000000000000000000000325a19192d92c000000000000000000000000000c987c064c64c64c64c0000000000000000000000000000000002852199933932000000000000000000000000000000000c9c86864e64e000000000000000000000000000000286286193d93d93c000000000000000000000000000000b3886a86a64fe4f8000000000000002002002001941941941941941941940000000000000000000000000000000000ca286c6516510000000000000000000000000000001f221ba1b994b94a000000000000000000000000000000000ca887065465400000000000000000000000000000011a21ca1c9957956000000000000000000000000000000000cae87465765700000000000000000000000000000032c1d01961961960000000000000000000000000000000b48876876658e5880000000000000000000000000000028a28a1965965964000000000000000000000000000000000cb487865a65a00000000000000000000000000000000028b21e996f96e000000000000000000000000000cb894065c65c65c65c00000000000000000000000000000000032ea1f1975974000000000000000000000000000000cbca3065e65e65e00000000000000000000000000000000621fa1f997b97a0000000000000000000000001c074874874865f65f65f0000000000000000000000000000000003302201981980000000000000000000000000000000b58882882661e618000000000000000004c02b02601581581989989989988000000000000000000000000000000000cc6884663663000000000000000000000000000000006221a219993992000000000000000000000000000000000ccc888666666000000000000000000000000000000006222a22999f99e000000000000000000000000000000cd0a40668668668000000000000000000000000000000000334a2319a59a4000000000000000000000000000000000a4488e66ae6a80000000000000000000000000000000033622419b19b0000000000000000000000000000000eb0a4866d66d66d000000000000000000000000000000006224a2499b79b6000000000000000000000000000000000cde89466f66f00000000000000020020020019c19c19c19c19c19c19c0000000000000000000000000000000eb8896896670e7080000000000000000000000000000000033922619c99c8000000000000000000000000000000b7889a89a673e7380000000000000000000000000000033a1d819d19d19d0000000000000000000000000000000000cea89c6756750000000000021c1260bd07a84ec3722df1d894ad13b9d700000000000000000000000000000001889e89e676e7680000000000000000000000000000029629619dd9dd9dc000000000000000000000000000000000cf08a067867800000000000000000000000000000000029722899e79e6000000000000000000000000000000000cf68a467b67b00000000000000000000000000000033e29819f19f19f0000000000000000000000000000000b888a68a667ce7c80000000000000000000000000000000033f22a19f99f8000000000000000000000000000ed8a6476c53267ee7e80000000000000000000000000000000622aa2a99ff9fe000000000000000000000000000d00800680680680680000000000000000000000000000000000340a2b1a05a04000000000000000000000000000000d0477068268268200000000000000000000000000000025e22ba2b9a0ba0a000000000000000000000000000000000d088b06846840000000000000000000000000000003ba22ca2c9a17a16000000000000000000000000000000d0ca70686686686000000000000000000000000000000000343a2d1a1da1c000000000000000000000000000d1098068868868868800000000000000000000000000000000029d22d9a23a220000000000000000000000001c077877877868968968900000000000000000000000000000000034522e1a29a28000000000000000000000000000000a78a7868b68b68b00000000000000000000000000000000622ea2e9a2fa2e000000000000000000000000000000000d1a8bc68d68d0000000000000000000000000000002ea22fa2f9a3ba3a000000000000000000000000000000000d208c0690690000000000000000000000000000000162230a309a47a46000000000000000000000000000000000d268c4693693000000000000000000000000000000006231a319a53a52000000000000000000000000000000a88a8869569569500000000000000000000000000000000034b2321a59a580000000000000000000000001c07887887886976976970000000000000000000000000000000002a32329a5fa5e000000000000000000000000000000000d328cc69969900000000000000000000000000000034d2a41a69a69a68000000000000000000000000000000f188ce8ce69ae9a80000000000000000000000000000000034e2341a71a700000000000000000000000000000000188d28d269de9d80000000000000000000000000000034f1e41a79a79a78000000000000000000000000000000000d3e8d469f69f0000000000000000000003502001a81a81a81a81a81a80000000000000000000000000000000bc88d68d66a0ea08000000000000000000000000003ca2a71e51539a87a86000000000000000000000000000000000d448d86a26a200000000000000000000000000000026a236a369a8fa8e000000000000000000000000000000d48aa06a46a46a4000000000000000000000000000000000352a371a95a94000000000002501701280b809405c04a06a66a66a66a60000000000000000000000000000000002a92379a9ba9a000000000000000000000000000000000d5 <<< 20608) +
      0x8e06a86a80000000000000000000000000000002aa2aa1aa5aa5aa4000000000000000000000000000000bd88e28e26a9ea9800004b02d81a415e0c3088851438e20d1e795551c7aa9000000000000000000000000000000000d568e46ab6ab0000000000000000000000000000003561e81ab1ab1ab00000000000000000000000000000006488e68e66aceac80000000000000000000000000000000035723a1ab9ab8000000000000000000000000000000f488ea8ea6afeaf8000000000000002002002001ac1ac1ac1ac1ac1ac1ac0000000000000000000000000000000000d628ec6b16b10000000000000000000000000000002fa23ba3b9acbaca000000000000000000000000000000f50ab86b36b36b300000000000000000000000000000000035a23c1ad1ad0000000000000000000000000000000000abc8f26b5eb580000000000000000000000000000000035ba3d1addadc000000000000000000000000000000d70ac06b86b86b80000000000000000000000000000000de23da3d9ae3ae2000000000000000000000000000000000d748f86ba6ba0000000000000000000000000000002fe23ea3e9aefaee000000000000000000000000000000000d7a8fc6bd6bd00000000000000000000000000000000623fa3f9afbafa000000000000000000000000000000000d809006c06c00000000000000000000000000003dc2141ee1b05b05b040000000000000000000000000000000189029026c1ec18000000000000000000000000000003612b41b09b09b08000000000000000000000000000000000d869046c36c30000000000000000000000000000000002b52419b13b12000000000000000000000000000000000d8c9086c66c60000000000000000000000000000002b62b61b1db1db1c00000000000000000000000000000085890a90a6c7ec78000000000000000000000000000003641f01b21b21b20000000000000000000000000000000000d9290c6c96c90000000000000000000000000002782781b29b29b29b280000000000000000000000000000005b890e90e6caeca8000000000000000000000000000000003662441b31b30000000000000000000000000000000c189129126cdecd8000000000000000000000002182182181b39b39b39b38000000000000000000000000000000000d9e9146cf6cf0000000000000002002002001b41b41b41b41b41b41b400000000000000000000000000000000189169166d0ed08000000000000000000000000000002ba2ba1b45b45b44000000000000000000000000000000000da49186d26d20000000000000000000000000000000002bb2469b4fb4e000000000000000000000001300b806d46d46d46d46d400000000000000000000000000000000036aa471b55b54000000000000000000000000000000fa0af06d66d66d600000000000000000000000000000030a247a479b5bb5a000000000000000000000000000000000db09206d86d80000000000000000000000000000003ea248a489b67b66000000000000000000000000000000000db69246db6db000000000000000000000000000000006249a499b73b720000000000000000000000001c07d87d87d86dd6dd6dd00000000000000000000000000000000036f24a1b79b78000000000000000000000000000000c3892a92a6dfedf8000000000000000000000000000003702c01b81b81b80000000000000000000000000000000000dc292c6e16e10000000000000000000000000000000002c124b9b8bb8a000000000000000000000000000000000dc89306e46e40000000000000000000000000000002c22c21b95b95b94000000000000000000000000000000a089329326e5ee5800000000000000000000000000000000373a4d1b9db9c000000000000000000000000000fc8b0c7e45866e7ee78000000000000000000000000003742201ba1ba1ba1ba0000000000000000000000000000000c489369366e8ee880000000000000000000000000000000037524e1ba9ba8000000000000000000000000000fd0a107e86eb6eb6eb00000000000000000000000000000000624ea4e9bafbae000000000000000000000000000000000dda93c6ed6ed0000000000000000000000000000003f624fa4f9bbbbba000000000000000000000000000000b18b186ef6ef6ef0000000000000000000000000000000003782501bc1bc0000000000000000000000000000000000b1c9426f1ef18000000000000000000000000000003791fc1bc9bc9bc8000000000000000000000000000000000de69446f36f300000000000000000000000000000037a2c81bd1bd1bd00000000000000000000000000000000189469466f4ef480000000000000000000000000000000037b2521bd9bd80000000000000000000000000000003d894a94a6f7ef780000000000000000000000000000000037ca531be5be4000000000000001781300bc09805e05e06fa6fa6fa6fa00000000000000000000000000000031a253a539bebbea000000000000000000000001451130a285965966fbefb80000000000000000000000000000000037e2541bf1bf00000000000000000000000000000000189529526fdefd80000000000000000000000000000037f2cc1bf9bf9bf8000000000000000000000000000000000dfe9546ff6ff0000000000000000000000000000003802001c01c01c00000000000000000000000000000000000b34956700f008000000000000000000000000000000003812561c09c08000000000000000000000000000000b38b38703703703000000000000000000000000000000402256a569c0fc0e000000000000000000000000000000000e0a95c705705000000000e807c07403e03a01f01d00f81c19c19c19c18000000000000000000000000000000a3895e95e706f068000000000000000000000000702022022021c1dc1dc1c000000000000000000000000000000000e10960708708000000000000000000000000000000006258a589c27c26000000000000000001100d408806a06a070a70a70a70a0000000000000000000000000004062d12031689c2bc2a000000000000000000000000000000000e1696470b70b0000000000000000000000000003862901c31c31c31c30000000000000000000000000000000c8896696670cf0c8000000000000000000000000000002d22d21c35c35c34000000000000000000000000000000000e1c96870e70e0000000000000000000000000000000002d325a9c3fc3e000000000000800800800800710710710710710710710000000000000000000000000000000000388a5b1c45c44000000000000000000000000000000e24b507127127120000000000000000000000000000001aa25ba5b9c4bc4a0000000000073050833c2761590f18c948165a94b7f1340000000000000000000000000000000038a25c1c51c50000000000000000000000000c4081881881871571571500000000000000000000000000000032625ca5c9c57c56))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
lemma lowerChecked : audit 1810 7255 lowerPacket = true := by decide +kernel
end Density

/-! ## The lower bound at 7254 -/

namespace Density
open Finset ArithmeticFunction
open scoped Classical

def charged (n u : ℕ) := n.properDivisors.filter (fun d => d < u)

lemma credit_sound (n k u z : ℕ) (hu : u ≤ n) :
    credit n k u z ≤ ∑ d ∈ charged n u, d := by
  induction k generalizing u z with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [credit]
    dsimp only
    split
    next h =>
      let d := z%8192
      have hd : d ∉ charged n d := by simp [charged]
      have inc : insert d (charged n d) ⊆ charged n u := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hin
        · exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
            ⟨Nat.dvd_of_mod_eq_zero h.2.2,h.2.1.trans_le hu⟩,h.2.1⟩
        · obtain ⟨hh,l⟩ := mem_filter.mp hin
          exact mem_filter.mpr ⟨hh,l.trans h.2.1⟩
      have extra := sum_le_sum_of_subset_of_nonneg inc (f:=fun x => x) (by intros;omega)
      rw [sum_insert hd] at extra
      exact (Nat.add_le_add_left (ih d _ (h.2.1.le.trans hu)) _).trans extra
    next => exact Nat.zero_le _

noncomputable def population (y : ℕ) :=
  box y fun m => 2*m < sigma 1 m

lemma base_sum (n : ℕ) : sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]

lemma audit_sound (k u z : ℕ) (ok : audit k u z = true) : k ≤ #(population (u-1)) := by
  induction k generalizing u z with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [audit] at ok
    dsimp only at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hp,hl,hh⟩,tail⟩ := ok
    let n := z%8192
    have b : n < ∑ t ∈ n.properDivisors, t :=
      (hh.trans_le (credit_sound n _ _ _ le_rfl)).trans_le
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega))
    have a : 2*n < sigma 1 n := by rw [base_sum]; omega
    have pre := ih _ _ tail
    have inc : insert n (population (n-1)) ⊆ population (u-1) := by
      intro i him
      rcases mem_insert.mp him with rfl|t
      · exact in_box.mpr ⟨hp,by omega,a⟩
      · obtain ⟨l,r,t'⟩ := in_box.mp t
        exact in_box.mpr ⟨l,by omega,t'⟩
    have nd : n ∉ population (n-1) := by
      intro hit
      have := (in_box.mp hit).2.1
      omega
    have e := card_le_card inc
    rw [card_insert_of_notMem nd] at e
    exact (Nat.succ_le_succ pre).trans e

theorem baseline : 1810 ≤ #(population 7254) :=
  audit_sound 1810 7255 _ lowerChecked

end Density

/-! ## Uniform comparison -/

namespace Density
open Finset ArithmeticFunction
open scoped Classical

lemma starting_count (x : ℕ) : tally 1 (primeAt 0) x = #(population x) := by
  have all (m : ℕ) : Rough (primeAt 0) m := by
    rw [show primeAt 0 = 2 by decide +kernel]
    exact fun q hq _ => hq.two_le
  simp only [tally,population,Nat.div_one,one_mul,all,true_and]

lemma finish {lo hi rate x : ℕ} (h : Upper lo hi 1 1 1 0 rate)
    (ok : rate*1000000 ≤ unit*249481) (l : lo ≤ x) (u : x ≤ hi) :
    #(population x) * 1000000 ≤ 249481 * x := by
  have k := h x l u root (by decide)
  rw [starting_count] at k
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < unit)
  calc
    _ = #(population x)*unit*1000000 := by ring
    _ ≤ x*rate*1000000 := Nat.mul_le_mul_right _ k
    _ = x*(rate*1000000) := by ring
    _ ≤ x*(unit*249481) := Nat.mul_le_mul_left _ ok
    _ = _ := by ring

lemma comparison {x : ℕ} (h : #(population x)*1000000 ≤ 249481*x) (hx : 0 < x) :
    #(population x)*7254 < #(population 7254)*x := by
  have b := Nat.mul_le_mul_right x baseline
  omega

end Density

/-! ## Choosing the depth at each leaf -/

namespace Density

/-- Pick a sieve depth for large quotients. The soundness proof permits
any choice up to the current prime index. -/
def sieveDepth (k : ℕ) : ℕ :=
  (if k < 50808764 then (if k < 1062126 then (if k < 205945 then (if k < 95789 then 12 else 13) else
      (if k < 460923 then 14 else 15)) else
      (if k < 5069743 then (if k < 2410207 then 16 else 17) else
      (if k < 11322425 then 18 else
      (if k < 24360367 then 19 else 20)))) else
      (if k < 2389362451 then (if k < 237288501 then (if k < 111497007 then 21 else 22) else
      (if k < 515089671 then 23 else
      (if k < 1135538591 then 24 else 25))) else
      (if k < 10326730807 then (if k < 4922086647 then 26 else 27) else
      (if k < 21237993546 then 28 else
      (if k < 44442467974 then 29 else 30)))))

def automatic (lo hi d s i : ℕ) :=
  let a := lo/d
  leafRate lo hi d s i (min i (sieveDepth (max 65536 a))) (bucket a)

lemma automatic_ok {lo hi d s c i x : ℕ}
    (h : Head (primeAt i) d s c) (top : i ≤ 300) (l : lo ≤ x) (u : x ≤ hi) :
    tally d (primeAt i) x * unit ≤ x * automatic lo hi d s i :=
  leaf_sound _ h top (min_le_left _ _) l u

end Density

/-! ## Checking the binary tree -/

namespace Density

/-- Even codes split off one prime factor and use the sieve immediately
on the divisible branch. Odd codes either certify an empty branch,
apply the sieve, or encode the length of the divisible subtree. -/
def scanTree (lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ _ _ => unit) fun _ f d s c i code =>
    let p := primeAt i
    if code % 4 = 1 then
      let k := (code >>> 2) % 16
      if hi/d < p^(k+1) ∧ s*(p+1)^k ≤ 2*d*p^k then 0 else unit
    else if code % 8 = 3 then automatic lo hi d s i
    else if i < 300 then
      let direct := code % 2 = 0
      let short := code % 16 = 7
      let len := if direct then 0 else if short then (code >>> 4) % 16 + 4
                 else (code >>> 4) % 65536
      let rest := code >>> (if direct then 1 else if short then 8 else 20)
      f d s s (i+1) (rest >>> len) +
        if direct then automatic lo hi (p*d) (p*s+c) i
        else f (p*d) (p*s+c) c i (rest % (1 <<< len))
    else unit

lemma scan_sound {lo hi x : ℕ} (l : lo ≤ x) (u : x ≤ hi)
    (n : ℕ) {d s c i : ℕ} (h : Head (primeAt i) d s c) (top : i ≤ 300) (code : ℕ) :
    tally d (primeAt i) x * unit ≤ x * scanTree lo hi n d s c i code := by
  induction n generalizing d s c i code with
  | zero => exact fallback h
  | succ n ih =>
    rw [scanTree]
    dsimp only
    split
    next =>
      split
      next t =>
        have z := empty_tally (x:=x) h (prime_at top)
          (lt_of_le_of_lt (Nat.div_le_div_right u) t.1) t.2
        rw [z,zero_mul,mul_zero]
      next => exact fallback h
    next =>
      split
      next => exact automatic_ok h top l u
      next =>
        split
        next ti =>
          have g := gap_at top
          have hp := prime_at top
          have hp' := prime_at (show i+1 ≤ 300 from ti)
          rw [split_tally g hp,add_mul,mul_add]
          refine Nat.add_le_add (ih (pass_prime h g.1 hp') ti _) ?_
          split
          next => exact automatic_ok (take_prime h hp) top l u
          next => exact ih (take_prime h hp) top _
        next => exact fallback h

lemma checkTree {lo hi d s c i a : ℕ} (code : ℕ)
    (ok : scanTree lo hi 350 d s c i code = a) : Upper lo hi d s c i a := by
  intro x l u h t
  rw [← ok]
  exact scan_sound l u _ h t _

end Density

/-! ## Cutoffs from ten million to one hundred million -/

namespace Density


def dataF1 : ℕ :=
  0x11349249c0053c00bbcd245149c0053c00bbc914081270015f0030f145024e002be293801ef804df9248a4e0029e48a024e002de293801f7924e011de0333e692281270015f141049c0053c527003cf007ff24501270016f1404b8a081270015f0a4e007de012fe48a049c0057c50093800bf8a0049c0067c50002049c0057c00e3c500000001af0a0824e0029e08093800b780a093800a78042780cd79a48a4e0029e48a093800a78a024e002de29380337922824e0029e281270015f05270067f141049c0053c0141270014f005cf245049c0053c527003cf01e3f04e9f349149c0053c9141270014f14049c005bc50049c0063c504093800af8a4e007be01abe48a049c0057c50093800bf8a002093800a7801a78a000000a78a0824e0029e0a4e007de0239e48a024e002de280093800d78a00024e003de280001270021f0282024e002de014093800af802f7809d7922824e0029e28093800b78a0093800c78a0049c0067c5000093800ffb049f5d824faec127d76093eb805041270014f04049c005bc0000c3e0385e692281270015f149c00f7c5141270014f14049c005bc149c01a3c914093800af80a4e0083e282093800a782049c0057c10093800bf8028093800b7805978a0824e0029e08049c005fc00c127d7007bf24501270016f6093eb8a293800a78038f818178440f9a48a4e0029e48a093800a78a01270017f149c019fc914093800af8a0093800c78a00093800e78a4e0133e48a049c0057c50093800bf8a00093800e78a00009380107b049f5c5149c0053c03ffc9141270014f14049c005bc50024e0033e280049c006fd824faec127d76093ebb049f5c282093800a782024e002de14093800af8041780d7f9228093800b78a01270017f140093800cf8a00024e003dec127d76093ebb049f5d824faec127d705041270014f04049c005bc0a024e002de010be03a5e48a093800a78a024e002de28024e0031e280093800d78a00093800e78a00024e003de06093ebb049f5c0050031c05afc9141270014f14049c005bc50049c0063c500127001af140024e0037e2800093800f78a00001270023f00000000005000000001824fae0083e038be2800000000000000000000055f24504093800af8a4e007be282024e002de149c00ffc504093800af8149c0103c5041270014f04049c005bc05049c0053c0213c504093800af8201270017f0050093800bf8045f8a0824e0029e08093800b78000187c50001824fae005be2800000000000000000049f1228049c005fc50024e0033ec127d705041270014f0281270015f005af00e7f0444f0e2bf349149c0053c914024e002fe293801ff922824e0029e28093800b78a0049c0067c500093800df8a4e0185e48a024e002de28049c005fc50024e0033e2800093800f7829380657922824e0029e28093800b78a0093800c78a00127001bf1400024e003fe3049f5d824fae2938094792281270015f1401270018f1400127001cf1400049c007bc6093ebb049f5d824fae14093800af809a79228093800b78a0024e0035e280049c006fc5000127001ef0c127d76093ebb049f5c0a0ce0245e48a024e002de28049c005fc500024e003be2800049c007fc500001270022f00001400c7011df245049c0053c501270016f1401270018f1400127001cf1400093800ef8a000049c0087c00000280000029e02afe282093800a782024e002de08049c005fc100127001af0400093800ef8200024e003de0800024e0041e0800009380117800000000000006bfc1228a4e0029e282093800a782049c0057c5270065f14101270016f05024e002be00b7e282049c0057c050049c0063c017fc5042b80003be2800d71400000000ef8a00000000000a7c0914093800af8a0093800c78a0024e0035e6093ebb049f5c05041270014f000036f010af0363f0dc8f0692493800a79228a4e0029e282093800a78a4e0079e493804679228a4e0029e282093800a78201270017f149c019fc504049c005bc149c0103c927010bf24504093800af8a4e007be282024e002de149c00ffc5041270014f04093800af8201270017f05270092f14101270016f04024e002fe02824e0029e010fe48a093800a78a4e0079e0477e48a293800a78a08093800b78a4e007de282093800a782024e002de149c019fc5041270014f04049c005bc0a4e00d3e282093800a782024e002de0141270014f0085f141049c0053c101270016f0401270018f00501270016f00b4f245049c0053c501270016f149c019bc0d4fc9141049c0053c527003cf141049c0053c1024e002be08049c005fc5270090f141049c0053c101270016f05270068f141049c0053c101270016f0149c01abc5041270014f04049c005bc10049c0063c028093800b78059f8a081270015f04024e002fe0050024e0033e011de282093800a782024e002de0000317922824e0029e28049c005fc50024e0033e149c0257c11f3c9145270014f141049c0053c527003cf141024e002be08049c005fc5270068f141024e002be08049c005fc149c01abc504093800af8201270017f0401270018f05024e002be0163e282049c0057c101270016f00a0093800c7804578a0824e0029e000037f14001ee2800000031e280000000041e48a093800a78a049c0057c50024e0033e0293804b78225f9228a4e0029e282024e002de293801f78a0824e0029e08093800b785270067f141049c0053c101270016f04024e002fe0a049c0057c02bbc5041270014f04049c005bc10049c0063c0a0093800c78059f8a0824e0029e00006de28003dc5000000063c5000000001ef1400000000000018f89141270014f14024e002fe28024e0031e00a049c0057c02d3c1157c9141270014f14049c005bc5002049c0057c00d3c50031c5001ae28000000b78a0000000077c500000000043e28000000000000035f009141270014f140093800cf8a00127001bf0000a025c02b3c09c3c914093800af8a0093800c78a0049c0067c500049c0073c5000093800ff8a0000024e004de2800000024e0059e28000000093801778a00000000093801a78a000000000093801c78a0000000000024e007de280000000000000000024e00b1ec1024e002be0059e0000a081270015f04024e002fe080093800d78200127001bf0000000050000000bf80807822df92281270015f14024e002fe280093800d78a00093800e78a00024e003de2800024e0041e28000049c008fc50000049c0093c5000001270026f14000001270028f14000000024e005fe2800000000024e0071e0000000000a00000000000000d7c0c07c0692293800a79228093800b78a0024e0035e29380367922824e0029e281270015f1401270018f140049c006bc5000127001ef149c03c7c9141270014f14093800af8a01270017f1401270018f140093800cf8a00024e003de280000938011785270152f245024e002be28093800b78a01270017f1401270018f140024e0037e2800024e0041e05270124f245049c0053c501270016f14024e002fe280093800d78a00093800e78a00024e003de0149c049bc9141270014f140093800cf8a00127001bf1400093800ef8a000093801078a000024e0045e0c127d76093ebb049f5c5049c0053c0673c9141270014f14024e002fe280049c006fc5000127001ef140001270020f14000024e0047e0c127d76093ebb049f5c14049c005bc0683c9141270014f14093800af8a0049c0067c500127001af1400049c007bc5000049c0083c06093ebb049f5d824fae0140093800cf80cdf92281270015f14024e002fe280093800d78a00093800e78a00049c0077c5000024e0043e2800001270025f140000049c009bc00000a0002024e002de0075e03e5e48a093800a78a024e002de280093800d78a00024e003de2800024e0041e28000049c008fc50000024e004be0000000280000005fc068fc914093800af8a0093800c78a00093800e78a00049c0077c5000093800ff8a000093801078a000049c0087c50000024e004be28000001270029f000000000a00000000e7810ff92281270015f14024e002fe28024e0031e280093800d78a00049c0077c5000049c0083c500000938011f8a0000049c0097c5000001270026f0000000000000014000000000002cf023bf0009141049c0053c527003cf141049c0053c1024e002be08024e0031e2938048f8a081270015f04049c005bc10024e0033e080049c006fc52700c3f141024e002be08049c005fc100127001af05270098f141024e002be08049c005fc100127001af040024e0037e028024e0031e01cfe282093800a782024e002de0801270019f0404b80280049c006fc033fc504093800af8201270017f040093800cf800a00093800e7805ff8a0824e0029e08049c005fc0000197c5041270014f000000f3c5000000063c5000000001ef14000000000028f140000000000000cbc50000000000000000000133c5000000000000000000000005af14000000000000000000000000000000000000000000a8f000012281270015f1401270018f140049c006bc500049c0073c5000093800ff8a000093801078a000024e0045e280000049c009fc5000000049c00b3c500000000938017f8a0000000024e0065e280000000024e0069e28000000000024e0079e280000000000024e0081e28000000000000024e0091e2800000000000000024e00a1e280000000000000000024e00b1e2800000000000000000000024e00d1e0000000009141270014f14093800af8a01270017f140093800cf8a0024e0035e280024e0039e2800049c007fc5000024e0043e28000024e0049e280000093801378a00000093801478a000000093801678a000000024e005de280000000093801978a000000001270033f140000000001270038f14000000000049c00ebc500000000000093801ff8a0000000000001270043f00000000000000000000a081270015f04049c005bc10093800bf820024e0035e080024e0039e0800127001df0400024e003fe08000093801178200000938012782000001270027f04000001270028f0400000049c00abc1000000049c00b3c10000000127002ef0400000001270030f00000000000000000000000005000000000000000000000000000000000000000000000b2f0457f092ef0e53f16daf29d5f48f1f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepFmm : Upper 10000000 100000000 4 7 1 0 15613385228628 :=
  checkTree dataF1 (by decide +kernel)

def dataF2 : ℕ :=
  0x551449c0053d134d270014f44d270014f0056f44d349c0053cd249149c0053c00bbcd245270014f249c00f3c0263d1349149c0053c927003cf349270014f007ef016cf44d349270014f002ef349145270014f245270014f0056f349149c0053c927003cf00c0f349145270014f002ef24511c90a4e002be007fe48a15c5005b922824e0029e0a4e007de0101e692293800a79228093800b78a4e007de48a049c0057c149c00ffc9149c0053c03efc08fbd1349270014f349141270014f149c00f3c9270064f349149c0053c9141270014f0a4e007be48a093800a78a049c0057c149c019fc9141270014f145270014f0056f0164f349145270014f002ef245149c0053c927003cf0098f02caf064cf44d249270014f002ef349141270014f14049c005bc5149c0053c0203c9141049c0053c527003cf245270014f007ef012cf349141270014f149c00f3c914024e002fe2801270019f145270014f0086f245049c0053c5024e002be28049c005fd824faec127d70a081270015f05049c0053c0167c048bc9145270014f141049c0053c293801ef8a05024e002be0065e48a049c0057c527003df0116f0350f34914049c005bc527003ef245024e002be28049c005fd824fae2938040f9228093800b78a0049c0067c500049c0073d824faec127d76093eb8a0824e0029e081270015f141270014f007ff016bf245024e002be28024e0031e280093800d78a00049c0077d824faec127d76093ebb049f5c0a0770134f245024e002be28093800b78a00127001bf1400093800ef83049f5c00a00b700f4f245149c0053c5041270014f0a4e007be282049c0057c0a024e002de00b9e282093800a78223800089e28018e48a024e002de0a293800a7802d780e6f834ef9a48a4e0029e48a049c0057c527003df245049c0053c501270016f1401270018f149c024bc914093800af8a0093800c78a00093800e79824fae2938059f922824e0029e28049c005fc500093800df8c127d76093eb8a093800a780727922824e0029e28049c005fc50049c0063c500093800df86093ebb049f5c05021c0407c91401270018f140093800cf8a00093800e78a00024e003de00000a000000a7807df8a081270015f04024e002fe0801270019f040049c006bc100093800df8000000000417c48a293800a78a0824e0029e081270015f0a093800a7804078a081270015f04049c005bc14049c005bc0217c500a71400000000ef848a093800a78a024e002dec127d76093eb8282049c0057c14093800af802d7807d78159784747a2492293800a7922824e0029e293801e7924e0119e692293800a7922824e0029e149c00f7c914093800af80a093800a7802df922824e0029e293801e7809f79228a4e0029e48a093800a78527003df145049c0053c5024e002be0a4e00cfe282049c0057c02824e0029e00b9e282049c0057c00a0093800c78031792281270015f1401270018f149c01a7c0977c9141049c0053c527003cf141024e002be08093800b78a4e00cfe282049c0057c101270016f05049c0053c020fc504093800af80a049c0057c0173c504049c005bc0001bf8a00000017f14000000001824fae0087e48a049c0057c50049c0063d824faec127d70a0a049c0057c00c7c034fc0e33c9145270014f141049c0053c1024e002be2938032f8a081270015f0501270016f005bf1408714016e280000000041e09141270014f14093800af8a01270017f00281dc0273c08a3cd245049c0053c5149c0053c015bc9141270014f140ee282049c0057c527003df0092f245049c0053c501270016f6093eb8282093800a7814093800af802d78070f92281270015f14024e002fe6093ebb041270014f002bf0282049c0057c00035f00fff349141270014f149c00f3c914093800af8527003ef245049c0053c501270016f0281270015f0084f241024e002be00006fe48a371419c9141270014f0a293800a7802bf804978118f82b1f87de79234fa26924e0029e692281270015f149c00f7c9270065f349149c0053c9141270014f14049c005bc5270066f245024e002be28049c005fc50024e0033e149c025bc9270160f349149c0053c9141270014f149c00f3c914093800af8a0093800c78a4e00d3e48a093800a78a01270017f05270069f245024e002be28093800b78a0024e0035e02824e0029e0167e48a093800a78a01270017f140093800cf80281270015f00b5f245049c0053c5024e002be28a4e0029e00ffe0737e692293800a792281270015f14024e002fe29380347922824e0029e28093800b78a0024e0035e149c0257c914049c005bc50049c0063c0a4e00dbe48a049c0057c501270016f140049c006bc0293804d7922824e0029e281270015f1401270018f00050093800bf805c7922824e0029e2801270019f140024e0037e0002801270019f00c3f141049c0053c1024e002be08024e0031e080093800d78000000064f922824e0029e28024e0031e280081270015f0035f0a0824e0029e0527003ff00f7f060df349149c0053c9141270014f149c00f3c9141270014f14024e002fe28024e0031e2938049f922824e0029e281270015f14024e002fe280093800d78293806079228093800b78a01270017f140093800cf80a4e0135e48a049c0057c50093800bf8a0049c0067c0141270014f00b5f245049c0053c50049c0063c500093800df80050093800bf805ef92281270015f14024e002fe280093800d78a00127001bf0000280049c006fc03d7c5041270014f04093800af8a024e002de2801270019f000006093eb806df8a00000000004de245049c0053c501270016f1401270018f1400041270014f0038f028a093800a782024e002de014093800af8043780b6f83faf9228a4e0029e28201270017f149c00ffc5041270014f0527003ef141024e002be08049c005fc0a4e00d7e282093800a782024e002de08024e0031e0293804b78a0824e0029e08093800b7820093800c780293804c78a081270015f04049c005bc10093800bf820093800c78014093800af807078a0824e0029e081270015f04049c005bc10093800bf820049c0067c00501270016f010bf141024e002be08049c005fc10049c0063c000a0024e0035e017fe282093800a7820093800c7820024e0035e000004b78a0824e0029e08049c005fc000000d5e28000000039e28000000000015780914093800af8a01270017f140093800cf8a00049c0077d824faec127d76093ebb049f5d824fae00a0824e0029e08049c005fc0000197c06d3c23c7c914093800af8a01270017f1401270018f140093800cf8a00638a000000a78a0000000c78a000000001078a0000000001278a0000000000001878a000000000000000000002878a000000000000000000000000000367800245049c0053c5024e002be2801270019f140024e0037e2800127001df1400024e003fe28000049c008fc000000014000000037e0337e08dbe349141270014f14093800af8a293800a7803ff922824e0029e28093800b78a0093800c78a014e282049c0057c101270016f0a4e00d1e022de48a049c0057c50049c0063c5001049c0053c00d3c5001ae2800000000f78a0824e0029e08093800b78149c01a7c05afc914049c005bc50049c0063c500093800df8a000024e0045e28000002049c0057c010fc05041270014f04093800af8014049c005bc0223c06e3c914093800af8a0049c0067c500049c0073c5000127001ef140001270020f6093ebb049f5d824faec127d700282093800a782049c0057c10093800bf800c127d700a5f0216f245024e002be2801270019f1400127001cf1400049c007bc5000024e0043e28000049c008fc6093ebb049f5d824faec127d76093eb800141049c0053c000000fbc081bc1a48a4e0029e48a093800a78a049c0057c5270065f245024e002be28049c005fc50024e0033e293804af9228093800b78a0024e0035e0527006ff245049c0053c5024e002be2801270019f00a049c0057c02cbc9141270014f14049c005bc50049c0063c500093800df8002810e01a3e48a049c0057c50093800bf8000000071f141049c0053c101270016f040093800cf820024e0035e0000000066f8245149c0053c5041270014f149c00f3c504093800af82024e002de2938033f8a081270015f0293802078a081270015f014093800af802e78a08093800b7800037f140000014f14000001824fae006fe0914093800af8a004093800af801a780914093800af80282093800a7800069e00fbe021be073fe1135e2407e6725e

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepFmp : Upper 10000000 100000000 2 3 3 1 9097356975245 :=
  checkTree dataF2 (by decide +kernel)

theorem stepFm : Upper 10000000 100000000 2 3 1 0 24710742203873 :=
  join (i := 0) (d := 2) (s := 3) (c := 1) (a := 9097356975245) (b := 15613385228628) (by decide) stepFmp stepFmm

def dataF3 : ℕ :=
  ((0xeb2caa8a24e0029e005de0091e00c5ecaa8a24e0029e005deaa26924e0029e69a4e0029e00ade89a693800a79a4924e0029e693801e7a2692493800a78017780247806d780af7aa8a24e0029e89a693800a79a4924e0029e6924e0029e00ade89a493800a79a6924e0029e005de00e1e0239eaa26924e0029e692493800a79a493800a7802b7804c7a2692493800a79a4924e0029e005de00e1e89a4924e0029e005de692493800a79a4924e0029e005de00e1e0199e02d5e0461e0745e0ae1ecaa893800a7aa89a4e0029e89a693800a78017780387aa89a4e0029e89a493800a79a48a4e0029e493801e79a493800a780537a26924e0029e6922824e0029e293801e7924e00c9e692293800a7922824e0029e28093800b785270067f2405024e002be0067e48a049c0057c5149c0053c015fc056fcd245024e002be28a4e0029e00afe48a293800a7924e0079e0183e05d5e89a4924e0029e005de692293800a792281270015f14049c005bc5041270014f0a4e007be0155e48a293800a78a0824e0029e149c00f7c9149c0053c029fc069fd1349270014f349149c0053c914093800af8527003ef245270014f00a8f349149c0053c9245270014f245270014f0056f0098f0196f03adf07a7f551349c0053cd249270014f249149c0053c927003cf349270014f00a6f349249c0053c9145270014f141024e002be149c00fbc9149c0053c02a3c9145270014f141049c0053c527003cf14149c005bc504093800af814093800af802df92281270015f149c00f7c05a3cd245270014f245024e002be293801ef9228a4e0029e005de0183e0677e69228a4e0029e493801e79228a4e0029e282093800a78a4e0079e282093800a782824e0029e00b1e48a093800a78a4e0079e0275e48a293800a78a081270015f149c00f7c504093800af82824e0029e00b3e282093800a782049c0057c000b9e48a049c0057c293801f780d7792282093800a78a093800a7802b78a0a049c0057c00c7c5012e280000005fc48a049c0057c0511c010fc0537cd245049c0053c527003cf24501270016f0a4e007fe48a01270017f0142b802379228a4e0029e282370005fc914093800af8a4e007be0155e0383e0d39e69228a4e0029e005de48a02093800a7801878a0824e0029e293801e7804d792281270015f14024e002fe280538a001ce282049c0057c0a4e0081e01bde48a049c0057c50049c0063c500127001af1400024e003fe0504093800af80281270015f005ef0131f245049c0053c5024e002be28024e0031e280024e0039e280001270021f6093ebb041270014f002bf014101270016f00001cf80c8f922824e0029e28024e0031e280049c006fc500024e003be2800024e0041e01824fae000280000000d780a478a000000000000000000009de692293800a7922824e0029e281270015f149c0197c9141270014f14049c005bc149c01a3c914093800af8a0093800c78149c01b3c9141270014f14024e002fe0028093800b78045f8a0824e0029e08093800b7820093800c780000247c5041270014f04093800af820093800c780000092f09142b8a00b7048a01270017f0141049c0053c000cbc01efc0303c118fc2c1fd1349270014f349141270014f149c00f3c9270064f349149c0053c914093800af8a0049c0067c527006af245049c0053c501270016f6093ebb049f5c5141270014f002ef00ccf245149c0053c50a049c0057c00c3c9141270014f149c00f3c030bc098bcd245049c0053c5024e002be2938032f922824e0029e28024e0031e6093eb8a093800a7804e792281270015f14024e002fe3049f5c288e010de48a093800a78a01270017f140093800cf800280538053792282093800a78a049c0057c015fc50ae2802dc9141270014f14049c005bc2938033f808a781d5f9a48a093800a78a4e0079e48a024e002de149c00ffc914093800af8a01270017f0527006af24501270016f00a4e0087e282024e002de08049c005fc00501270016f008df141024e002be08049c005fc001401270018f0090f141049c0053c101270016f0003049f5c01fbc500000000000a3c12281270015f1401270018f140093800cfb049f5d824fae0122824e0029e28049c005fc00140870077f014bf04f3f34d249c0053c9145270014f145024e002be293801ef924e011be48a0824e0029e293801e78a0824e0029e0a4e007de282049c0057c0a049c0057c016fc914093800af8a4e007be02d1e48a0824e0029e081270015f149c0197c502824e0029e0063e282093800a780a024e002de00b9e2802dc914093800af8a01270017f0a0824e0029e293801e78055f8105792281270015f140081270015f0034f14029c048a049c0057c50093800bf80014029c01efc0487cd245049c0053c5041270014f149c00f3c01fbc9141270014f14049c005bc28149c005fc0213c914049c005bc50024e0033e6093eb80a014e0123e692281270015f149c00f7c9141270014f14049c005bc2938033f8a081270015f000037f245041270014f149c00f3c503b9214293800af801878056f80ef781e3f84bcf8ab7f95c2faa89a693800a780177a2692293800a79228a4e0029e493801e7803f7a268a0824e0029e293801e7924e00c9e6924e0029e014de02a5e89a493800a79a48a093800a78a4e0079e4924e0029e00fde692293800a7922824e0029e28024e0031e29380347922824e0029e281270015f6093eb85041270014f149c00f3c0307c9145270014f141049c0053c2824e0029e00afe48a093800a78a4e0079e01d3e04f9e6922824e0029e281270015f149c0197c914024e002fe2801270019f6093eb8a0824e0029e005de0173e48a093800a78a01270017f1824fae14281270015f0030f00b9f245024e002be28049c005fc500127001af000a025c029bc9145270014f141024e002be2824e0029e00afe285714029c9141270014f14049c005bc2938033f809df821179a4924e0029e48a293800a78a081270015f149c00f7c9149c0053c029fc9145270014f141024e002be141270014f0058f141049c0053c1024e002be0a024e002de0107e48a093800a78a024e002de2938033780d5f92282093800a78a4e0079e282093800a7828093800b7802d78a077140000005bc9141270014f14024e002fe0a141270014f002ff009ef01b3f349141270014f14049c005bc5149c0053c0203c9141270014f14049c005bc142824e0029e005fe013be48a149c0057c5041270014f05049c0053c0163c9141270014f145270014f0056f0105f0264f06e7f0e81f44d245270014f249c00f3cd245270014f245024e002be293801ef9228093800b782938020792293800a7807df9a48a4e0029e48a093800a78a0093800c78a4e00d1e48a049c0057c501270016f02824e0029e0109e48a024e002de00501049c0053c00c3c01efc9141270014f1402093800a78018f8a149c0057c0273c0a07cd245049c0053c527003cf245024e002be28049c005fc5270068f245049c0053c50093800bf8149c01abc914093800af8a0093800 <<< 20480) +
      0xc780a4e00dbe48a093800a78a024e002de28024e0031e0014024e002fe0171e282024e002de00000081e282024e002de00000021792281270015f140041270014f0034f05041270014f04093800af8141270014f0082f010ff046af34914093800af8a4e007be48a093800a78a01270017f0a4e00d1e48a093800a78a049c0057c0a4e00d1e48a093800a78a01270017f00a4e00d9e282093800a78201270017f000a024e002de0119e282093800a782049c0057c10093800bf8002801270019f00b9f141024e002be08024e0031e0006093eb8040f8a000000000000b7c24501270016f140049c006bd824fae0280538048f825cf92281270015f14049c005bc50049c0063c500093800df8a000127001ff140001270020f14000024e0047e280000024e0051e2800000049c00afc03049f5d824faec127d70000000237f349141270014f145270014f0056f245049c0053c501270016f14016e282049c0057c149c00ffc030bc9141270014f14024e002fe2801024e002be0069e0a081270015f014093800af802e78089f922824e0029e28049c005fc500093800dfb049f5d824faec1049c0053c00afc0504093800af80000e3c0527c9141270014f14049c005bc50024e0033e280049c006fc1824fae00140000014f0102f1a48a093800a78a049c0057c5270065f245049c0053c50049c0063c141270014f0084f245024e002be28049c005fc0502093800a78017f8050f9228049c005fc50049c0063c001404b803e78a0824e0029e08093800b7820093800c7800000257c48a293800a78a081270015f0a093800a7802c78a0824e0029e081270015f0501270016f0083f14087140000014f122824e0029e281270015f048a093800a78a049c0057c0a0824e0029e00187804f7808678147782d47854ef8d20faa89a493800a79a493800a7802b7a26924e0029e692293800a7922824e0029e149c00f7c9149c0053c029fcd245149c0053c00bbc9145270014f249c00f3c0263c0657cd249270014f349149c0053c927003cf349141270014f149c00f3c914093800af8a024e002de149c01a3c9149c0053c03ebc9145270014f245049c0053c527003cf245024e002be0a4e007fe282049c0057c101270016f014093800af804378a0824e0029e08093800b78028049c005fc0227c914093800af85149c0053c0163c09d3c9141024e002be293801ef8a0a4e002de282049c0057c101270016f02824e0029e0109e282049c0057c101270016f00017fc5041270014f04049c005bc000183c50000000000015f9228093800b7b049f5d824fae141049c0053c14093800af802cf806878191f9a48a4e0029e48a049c0057c527003df245024e002be2801270019f0a0a093800a7801878050f922824e0029e281270015f6093eb8141049c0053c000cbc02e7c9245270014f245024e002be293801ef8a05049c0053c00c7c5041270014f04093800af80a024e002de010be48a093800a78a041270014f002ff141049c0053c293801ef806178119f8224785d3f9a4924e0029e48a293800a78a0824e0029e293801e792293800a7805379228a4e0029e285024e002be0061e281dc914093800af8527003ef00d7f245041270014f141270014f0056f1411b8501270016f0040f14029c500000001af245024e002be28049c005fc149c01abc061bc914093800af8a024e002de2802049c0057c00cfc50007b8a00000017f048a049c0057c0050670049f0146f245024e002be28049c005fc500127001af1400024e003fec127d76093eb8014101270016f04024e002fe000001abc05cbc6922824e0029e293801e7922824e0029e28024e0031e2938034792281270015f14024e002fe05049c0053c0217c914049c005bc00a01049c0053c00c7c01f3c9141270014f14049c005bc50024e0033e000a0438051f8a08093800b78201270017f00000006ff09141049c0053c527003cf14141270014f0030f14111c0006bc500a7048a093800a78a0093800c78122824e0029e01419c0117c02dfc06b3c13dfc2d67d1349249c0053cd249c0053c015bcd249270014f245149c0053c504093800af8a4e007be48a4e0029e014fe692293800a7924e0079e0273e692493800a792282093800a78a093800a7802b7922824e0029e293801e78060792282093800a7801778a15c503b922824e0029e0a4e007de017de48a02049c0057c00c7c500a714001ee245024e002be0281049c0053c00bfc01dbc041fcd245270014f245049c0053c501270016f149c019bc9141270014f02824e0029e00b3e48097245141270014f002ef1419c9141270014f0a293800a7802bf8062f8101f828379a48a093800a78a4e0079e48a049c0057c501270016f60824e0029e0057e282049c0057c527003df00e9f245049c0053c50049c0063c500127001af60824e0029e0057e141049c0053c14093800af802cf809af92281270015f1401270018f1400127001cf1824faec127d70282093800a7800069e0215e48a049c0057c50093800bf8a00093800e78000140000014f00c1f12285270015f141049c0053c149c00fbc504093800af82024e002de05024e002be010be282049c0057c0001b78a0824e0029e000037f048a024e002de02450093800bf805041270014f00019f803ef806378146783987a2692493800a7801779a48a293800a7801779228a4e0029e493801e7804c79a48a093800a78a4e0079e48a093800a78a01270017f6093eb8a149c0057c026fc914024e002fec127d70504093800af8281270015f005af00baf245149c0053c504093800af8a4e007be282093800a782824e0029e00b1e281dc9141270014f0a0824e0029e149c00f7c0203c064bc0de7cd245024e002be293801ef9228093800b78a0093800c78527006bf24501270016f014093800af802ef92281270015f1401270018f000a043803c78a081270015f04049c005bc000000d5e2450ae2809714006b8245049c0053c50093800bf805041270014f0000d3c029bc040bc0da3d1349270014f349149c0053c927003cf349141270014f149c00f3c9141270014f0527003ef245049c0053c0511c010bc9141049c0053c00bbc48a093800a785149c0053c015fc02d3c071bcd145049c0053c5024e002be2938032f9205270017f140281270015f0034f141024e002be08093800b7800060f14006b8914049c005bd824fae048a093800a7802833802378053f811df9a4924e0029e492293800a7924e0079e48a0824e0029e293801e78a081270015f0a4e007de282093800a7814093800af802d7922824e0029e141049c0053c527003cf007ff01a9f245149c0053c5041270014f0a049c0057c0163c5021c24501270016f00a0824e0029e00033f007cf0140f349249c0053c91447245049c0053c293801ef8033f92281270015f0282093800a7800069e00f5e692281270015f145270014f0057f245024e002be00067e692149c0057c503b9228a4e0029e288e48a2392145270014f002ff0059f00abf0101f01cdf0318f06bbf0b76f1387f21b6f3b0bf65b7f99d1f)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepFp : Upper 10000000 100000000 1 1 1 1 237319688727 :=
  checkTree dataF3 (by decide +kernel)

theorem stepF : Upper 10000000 100000000 1 1 1 0 24948061892600 :=
  join (i := 0) (d := 1) (s := 1) (c := 1) (a := 237319688727) (b := 24710742203873) (by decide) stepFp stepFm

end Density

/-! ## Cutoffs from one hundred million to five billion -/

namespace Density


def dataG1 : ℕ :=
  0x1a48a093800a78a024e002de293803379228093800b78a01270017f140093800cf8a4e012de48a093800a78a049c0057c501270016f14024e002fe2801270019f140024e0037e293808b7922824e0029e28093800b78a01270017f1401270018f1400093800ef82938078792281270015f14049c005bc50049c0063c50024e0033e029380627922824e0029e28049c005fc50024e0033e280049c006fc500049c0073c0293807c792281270015f140024e0037e280024e0039e2800127001df00293806a79228049c005fc500093800df8a00093800e780052700a7f245024e002be28093800b78a0049c0067c500049c0073c00052700d0f245049c0053c50093800bf8a0093800c78a0049c0067c500024e003be000149c03fbc9141270014f14049c005bc50049c0063c500127001af140024e0037e0000293807ff922824e0029e28049c005fc50049c0063c500093800df80000149c0357c9141270014f14049c005bc50093800bf8a0093800c78a0024e0035e2800093800f7800000050049c0063c0553c914049c005bc50024e0033e280093800d78a00093800e78a00024e003de000000028053808ff92281270015f1401270018f140024e0037e280024e0039e000000005005b807879228093800b78a01270017f140093800cf8a00127001bf000000000280073807a7922824e0029e281270015f140049c006bc500049c0073c500024e003be000000000140000014f0133f245024e002be28049c005fc50024e0033e280093800d78a00049c0077c00000000001400000018f013cf245024e002be28093800b78a0049c0067c500127001af0000000000000014000000003fe023fe48a093800a78a049c0057c50049c0063c500127001af1400127001cf0000000000000000000129f24501270016f1401270018f140049c006bc000000000000000000000000e4f245049c0053c50049c0063c0000000000000000000000000000000000038bc9141270014f14093800af8a01270017f0000000000000000000000000000000000000000000253e282049c0057c10093800bf8000000000000000000000000000000000000000000000000000000004dfc00006922824e0029e293801e7920a4e002de48a093800a78149c00ffc900a4e0033e48a093800a780293802179200293800e7922824e0029e00149c0117c9141270014f0002938023f922824e0029e00029380247922824e0029e0000527004bf2400002938012f922824e0029e00000a4e009de48a093800a7800000a4e00a1e48a093800a78000000a4e00a9e480000000a4e0061e48000000029380197922824e0029e00000000527005bf245049c0053c00000000293802ef920000000005270037f245049c0053c0000000002938030f922824e0029e00000000002938032792000000000005024e002be00b5e48000000000000035f24000000000000006fe48000000000000001d7922824e0029e000000000000000197c5141270014f000000000000000033f8a0000000000000000085e282093800a78000000000000000003778a00000000000000000004bf1400000000000000000004cf14000000000000000000013bc50000000000000000000027f8a0000000000000000000002a78a0000000000000000000000ade280000000000000000000000b1e282093800a78000000000000000000000020fc5041270014f0000000000000000000000010be28000000000000000000000000c1e280000000000000000000000000003778a0000000000000000000000000000000f5e2800000000000000000000000000000000000000000000000000033fc500000000000000000000000000000000000000000000000000000000000000f6f0000000048a093800a78a049c0057c50093800bf8a0049c0067c500127001af1400127001cf1400024e003fe280001270021f1400001270024f140000049c009bc500000049c00a3c5000000049c00b3c50000000127002ef140000000049c00cbc5000000000938019f8a000000000093801c78a000000000024e0075e280000000000049c00ffc50000000000000938021f8a000000000000049c0117c500000000000000127004af1400000000000000024e009fe28000000000000000093802978a0000000000000000049c0157c5000000000000000000049c0173c500000000000000000000049c0193c50000000000000000000000127006af140000000000000000000000024e00dfe28000000000000000000000001270071f140000000000000000000000000000074f1400000000000000000000000000000001fbc50000000000000000000000000000000000000004df8a0000000000000000000000000000000000000000145e2800000000000000000000000000000000000000000537800000000000000048a093800a78a049c0057c50093800bf8a0049c0067c500049c0073c5000127001ef140000938010f8a00001270023f1400001270024f1400000938012f8a00000024e0055e28000000127002df14000000024e005fe2800000001270031f140000000024e0067e28000000001270035f140000000001270038f14000000000049c00ebc0000000000000000000000000000000000000004b9f1111f22c1f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmmmmm : Upper 100000000 5000000000 32 63 1 0 2493939181456 :=
  checkTree dataG1 (by decide +kernel)

def dataG2 : ℕ :=
  0x44d24293800af924e007be692293800a792149c0057c90149c0063c9270091f349149c0053c90a4e002be480a4e0031e480293800d7924e017fe692149c0057c90293800bf920149c0067c900293800df9200293800e7924e01e9e6920a4e002de48149c005fc900527001af2400a4e0037e4800527001df2400149c007bc9270129f249149c0053c90a4e002be48293800b79205270017f2400a4e0037e4800a4e0039e4800293800f7920002938010792000149c0087c92701b4f349149c0053c905270016f2405270018f240293800cf9200149c0077c9000293800ff92000293801078a00005270023f1400005270024f1400002824e0029e007fe48a093800a78a4e0079e04b7e492293800a792149c0057c90293800bf920293800c79200a4e0035e2800a4e0039e28000a4e0041e280005270021f14000149c008bc50000149c0093c5000005049c0053c0103c500000000df8a0000000077c9141270014f0527003ef02e9f3450a4e002be28293800b7920293800c78a00a4e0035e480149c006fc5000a4e003be28000a4e0041e280005270021f140000a4e0047e2800005049c0053c00ffc500000001af1400000001cf1400000000ef8a000000001ff245049c0053c05270040f031cf2450a4e002be28149c005fc50149c0063c500527001af1400a4e0037e2800527001df14000a4e003fe28000293801178a00002824e0029e007de2800000019f1400000006bc500000000df8a00000000e78a000000003de280000000021f1400000000047e48a093800a780149c010fc0dfbc9145270014f14149c005bc50293800bf8a0293800c78a00a4e0035e2800a4e0039e2800293800f78a000527001ff140000a4e0047e2800000031e2800000019f1400000006bc500000000df8a0000000077c5000000001ef140000000008bc5000000000093c5000000000013f922824e0029e00149c0117c0f13c9145270014f14293800af8a0a4e002de280a4e0031e2805270019f1400527001cf1400293800ef8a000a4e003de28000a4e0041e280000a093800a7801f78a0000000c78a000000067c500000000df8a00000000e78a0000000077c500000000083c500000000011f8a00000000004de2800000000000061e2800000000000000dfc9141270014f0005270046f046af2450a4e002be28293800b78a0293800c78a00a4e0035e280149c006fc5000a4e003be2800149c007fc50000a4e0043e28000000b78a0000000c78a000000067c500000001af1400000001cf1400000000ef8a000000001078a00000000023f140000000000016f8a00000000000000d7c50000000000000000000000abe12000141270014f003bf043cf245149c0053c50a4e002be28149c005fc500a4e0033e280293800d78a00527001bf1400149c007bc5000293800ff8a00000057c500000016f1400000018f140000000cf8a000000035e28000000039e28000000007fc500000000043e2800000000009fc5000000000000019f8a0000000000000000043f0240000a024e002de007fe0827e48a149c0057c505270016f140a4e002fe280a4e0031e280149c006fc50031c5001ae28003dc500000053c500000016f140000002fe28000000039e280000000041e280000000008fc5000000000002af140000000000016f8a00000000000000d7c500000000000000000000052f004800000006fc0e9fc914471419c5012e2802dc50031c500000053c5000000063c5000000033e28000000001178a00000000023f14000000000014f8a0000000000005de28000000000000000000099e000122824e0029e0000000004bf02a6f245049c0053c501270016f140049c006bc5000127001ef140001270020f140000005bc5000000063c50000000073c5000000000ff8a00000000045e2800000000009fc50000000000015f8a000000000000065e2800000000000000079e28000000000000000081e0000048a093800a780000000000055f03bcf245024e002be28024e0031e280024e0039e2800127001df1400024e003fe2800024e0041e280001270021f1400000938012f8a00000049c00a7c50000000049c00c3c5000000000938019f8a0000000000055e280000000000059e2800000000000000dfc50000000000000003af00000004800000000000001b781eaf92281270015f14024e002fe28024e0031e280093800d78a00049c0077c5000049c0083c500000938011f8a0000049c0097c5000001270026f1400000024e0057e28000000127002df140000000024e0067e0000000000000245049c0053c000000000000000000001ebc0d37c00

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmmmmp : Upper 100000000 5000000000 16 31 31 1 2204625048432 :=
  checkTree dataG2 (by decide +kernel)

theorem stepGmmmm : Upper 100000000 5000000000 16 31 1 0 4698564229888 :=
  join (i := 0) (d := 16) (s := 31) (c := 1) (a := 2204625048432) (b := 2493939181456) (by decide) stepGmmmmp stepGmmmmm

def dataG3 : ℕ :=
  0x44d249c0053cd245270014f249c00f3cd245049c0053c527003cf245049c0053c50093800bf8a4e00cfe48a149c0057c927003df0122f349149c0053c914093800af8a01270017f149c01a3c9141270014f14093800af8a0093800c7850a4e002be015be48a093800a78a024e002de28024e0031e050293800bf8059792285270015f14149c005bc500a4e0033e493804a7816cf9a48a4e0029e48a093800a78a049c0057c5270065f24501270016f14024e002fe2801270019f145270014f00b0f245049c0053c50093800bf8a0093800c78285270015f00b0f245024e002be28093800b78050149c0063c022bc9141270014f14024e002fe0028053803bf92285270015f140a4e002fe280a4e0031e280293800d78a00b724293800af807a7823079a48a4e0029e48a093800a78a4e0079e48a049c0057c50093800bf8a4e00d1e48a049c0057c50093800bf8a0049c0067c28a4e0029e0161e48a093800a78a024e002de28024e0031e050a4e002be0161e48a093800a78a01270017f00500a4e0033e0119e48a049c0057c50049c0063c002802dc01efc9141270014f14093800af8a024e002de28024e0031e0002800d700d2f245149c0053c505270016f140a4e002fe2805270019f1400a4e0037e2802dc5001ae48293800b7809cf82f279a48a049c0057c527003df245049c0053c5024e002be28049c005fc5270090f245024e002be28093800b782938034f922824e0029e28024e0031e0285270015f0087f245024e002be00a0a4e002de00bfe48a093800a78a049c0057c50049c0063c00500a4e0033e0171e48a093800a78a024e002de28024e0031e0002802dc029fc9141270014f14024e002fe00002800d70082f245024e002be28049c005fc50024e0033e00000a000f700b4f2450a4e002be28293800b78a05270017f140293800cf8a00a4e0035e2802dc5001ae280000029e280000015f2405270018f018cf070bf349149c0053c914024e002fe293801ff922824e0029e0a4e007de48a093800a78a049c0057c50049c0063c0a4e0129e48a049c0057c50093800bf80527006df245049c0053c501270016f14024e002fe28024e0031e00a293800a7806ef92281270015f14024e002fe2801270019f000a05270017f00bbf2450093800bf8a0049c0067c000a077007cf245049c0053c5024e002be28024e0031e0000500a700a8f245049c0053c501270016f140093800cf80000050031c02cbc9141270014f14093800af8a01270017f1401270018f000000014000000af8079f922824e0029e281270015f14024e002fe000000000a0000000c78068792281270015f14024e002fe0000000000000008ff245149c0053c505270016f140a4e002fe280a4e0031e280293800d78a00638a0035c500000053c500000016f140000002fe2800000019f122824e0029e00a4e0085e041fe14ffe692293800a792281270015f14024e002fe293803479228093800b78a0093800c7829380367922824e0029e28093800b78a01270017f1401270018f029380607922824e0029e281270015f14024e002fe00a4e012de48a049c0057c50093800bf8a0093800c780149c026fc91401270018f140093800cf8005149c0053c0243c914093800af8a024e002de0001419c01e3c914093800af8a01270017f0000281dc01f3c914093800af8a01270017f0000014029c0213c914093800af8a024e002de28024e0031e000000000a2f245024e002be28024e0031e00000000000107e480000000000000071e48a093800a78a049c0057c000000000000000000000055789145270014f14293800af8a0a4e002de280a4e0031e280293800d78a00b7140039c50007b8a00000057c500000016f1400000000ef8245049c0053c00511c011bc0823c288fcd245024e002be293801ef922824e0029e281270015f0a4e00cde48a093800a78a049c0057c05270069f245024e002be28093800b780527006cf245049c0053c501270016f14024e002fe00a4e012fe48a024e002de00149c011fc9141270014f14049c005bc00149c01c3c914093800af8a024e002de0002938039f922824e0029e281270015f0000141270014f008ff245049c0053c5024e002be28093800b78a01270017f0000028093800b78074f922824e0029e28049c005fc000000a0024e0035e013de48a024e002de28049c005fc000000000f1e48a024e002de28049c005fc0000000001efc9141270014f00000000000056f245049c0053c5024e002be0000000000000022bc914093800af8a024e002de000000000000000049f922824e0029e0000000000000000000000000237c500000000000000000000000000000000000000000002b3c048a149c0057c505270016f140ee2809714029c5001ae28000000b78a0000000c78a000000003de00240000002fe02d9e17c3e6922824e0029e293801e7922824e0029e0527003ff245049c0053c0149c010bc9141270014f002938021f9200149c0077c9000527001ef245049c0053c0005270048f24000149c008bc90000149c0093c9000002938013f9200000149c00a7c914093800af800000149c0153c914093800af80000005270056f240000000a049c0057c012bc9000000000013f92281270015f0000000000147c9141270014f000000000000abe48a093800a78000000000000b1e48a093800a7800000000000000019fc900000000000000000046f24000000000000000000097e48a093800a780000000000000000000079f140000000000000000000002af8a00000000000000000000002c78a0824e0029e00000000000000000000000217c500000000000000000000000000000007af1400000000000000000000000000000000000000000000000000000000e0f0001228093800b78a0093800c78a0024e0035e280024e0039e2800127001df14000049c008bc000000090000000000053e02f5e17d9e48a293800a78a0a4e002de28149c005fc50149c0063c500a4e0033e282093800a7800a4e0089e282093800a7800293802378a0824e0029e0005270047f140002938010f8a0824e0029e0000a4e0095e282093800a78000001f78a0824e0029e0000002078a000000035e28000000039e282093800a7800000002378a0824e0029e0000000047f141049c0053c0000000024f8a00000000023f141049c0053c0000000004cf1400000000009bc500000000000a3c50000000000015f8a000000000000b7c5000000000000032f1400000000000001af8a00000000000000002078a0000000000000000043f140000000000000000000050f140000000000000000000000017bc500000000000000000000000000035f8a000000000000000000000000000000000217c5000000000000000000000000000000000000000000000b2f1400000000000000000000000000000000000000000000000000c8f000000048a024e002de2801270019f140024e0037e280024e0039e2800127001df00000000000000000000140000000000000000008fe0331e1961e0

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmmmp : Upper 100000000 5000000000 8 15 15 1 3981351660182 :=
  checkTree dataG3 (by decide +kernel)

theorem stepGmmm : Upper 100000000 5000000000 8 15 1 0 8679915890070 :=
  join (i := 0) (d := 8) (s := 15) (c := 1) (a := 3981351660182) (b := 4698564229888) (by decide) stepGmmmp stepGmmmm

def dataG4 : ℕ :=
  0x551349270014f34d270014f0056f44d249c0053cd245270014f245024e002be293801ef922824e0029e0a4e007de4924e0029e01f3e692493800a79a493800a7802b780d2fa26924e0029e692293800a7924e0079e6922824e0029e293801e7922824e0029e149c00f7c92700b5f349149c0053c9141270014f0a4e007be48a049c0057c149c00ffc914093800af80a4e0083e48a293800a792293800a7802b780c8f9a48a093800a78a4e0079e48293800b792281270015f02938020792281270015f00a4e0085e480028338011792285270015f1419c90a4e002be00d5e03bde692493800a792285270015f14149c005bc9149c0053c0207c9145270014f14293800af8a0a4e002de281dc90a4e002be017be692293800a792149c0057c9270065f020df06fff44d249c0053cd245270014f249c00f3cd245049c0053c527003cf245024e002be149c00fbc92700b6f349149c0053c90a4e002be48a049c0057c149c00ffc9141270014f0149c0103c927010cf349141270014f0a4e007be48a093800a78149c00ffc900527001af245049c0053c00a4e0087e48a093800a78a049c0057c00288e00e1e48a15c90a4e002be0081e040fe692293800a7922824e0029e293801e7920a4e002de4805270019f2400a4e0037e48005049c0053c00dfc9141270014f000003af2400000006bc914471419c48149c005fc0153c08cfcd245270014f24293800af922824e0029e0a4e007de48a093800a780a4e0081e480293800d79200293800e792000281270015f003bf245049c0053c000000fbc9141270014f000000103c9141270014f0000000046f245049c0053c0000000000002cf8a00000000000000007de48a238a07702404b8021781dff9a4924e0029e48a293800a7924e0079e48a293800a78a0a4e002de48a4e0029e0101e48a293800a78a149c0057c50ae281dc905270016f00a5f245149c0053c511c5067140ee2405270018f0090f2451b8a0ce02400a093800a7801af803af9a48a4e0029e48293800b7920293800c792005049c0053c00d7c9141270014f145270014f0056f0137f0443f0ef4f44d245270014f249c00f3cd245270014f245049c0053c149c00fbc927008ef349141270014f149c00f3c9141270014f0527003ef245049c0053c05270040f249c042bcd245270014f24149c005bc90149c0063c9141270014f005270042f2400527001cf245149c0053c00bbc0533cd24293800af922824e0029e0a4e007de4805270019f245049c0053c00a4e0087e48a093800a78005049c0053c017fc900028093800b7801df922824e0029e0000003ff245024e002be28571205270017f006cf029af349141270014f149c00f3c9141270014f0527003ef2405270018f245049c0053c0149c010bc9000a093800a7801bf92000281270015f003bf240000005bc9000000033e48000000000137922824e0029e28571419c240293800cf804078174f9a48a093800a78a4e0079e48293800b7922824e0029e0527003ff240293800cf922824e0029e005270043f245049c0053c000a4e008fe48a093800a78000a093800a780317922824e0029e0000007de48000000039e48a093800a780000000025792000000000014792000000000000006de280000000000000000000000b1e245049c0053c5024e002be0090031c01dbc1217cd245270014f24293800af920a4e002de480a4e0031e4805270019f2400a4e0037e4800293800f792000149c0087c900002824e0029e007be480000000d79200000000e7920000000010792000000000097c90000000000015f8a0000000000001878a00000000000000d7c5000000000000000000000153c048a049c0057c50093800bf800090000000bf804978235f9a4924e0029e48a293800a78a149c0057c9270065f245149c0053c511c506724149c005bc01ebc91447142b8a0ce2405270018f0066f245149c0053c511c503b8240293800cf8040f92281270015f14024e002fe009001ae00f5e48a093800a78a01270017f0000900000001af0095f3490a4e002be480a4e0031e4805270019f2400c7240000002fe4848293800b7801978088f825078b76fa2692293800a7924e0079e6922824e0029e293801e7922824e0029e0a4e007de493805b79a48a4e0029e48a093800a78a4e0079e48293800b7920293800c7922824e0029e0149c0107c9270137f349141270014f149c00f3c905270016f245049c0053c0a4e007fe48a093800a7805270041f245049c0053c0149c010bc9141270014f000a4e008be48a4e0029e03ffe6922824e0029e293801e7920a4e002de48149c005fc9141270014f0149c0103c9141270014f005270042f245049c0053c005270044f240002824e0029e0077e480000005fc9141270014f0a4e007be04f1e692293800a792149c0057c9141270014f0527003ef2405270018f245049c0053c02938020f922824e0029e0029380227922824e0029e000a4e008de48000281270015f003df245049c0053c00000020f92000000003de48149c005fc0b7fcd245270014f24293800af9205270017f240149c006bc900293800df92000a4e003de48000a093800a7801d79200014093800af801e792000000067c9000000000ff92000000000027f24000000000002cf245049c0053c5024e002be028293800b78042f8191f9a48a4e0029e48293800b79205270017f240293800cf9200a4e0035e480149c006fc9000527001ef240002938010f9200000057c9000000063c9000000003be480000000041e480000000001378a0000000000005de2800000000000031f1400000000000001af89141270014f14093800af800a0438039f81e079a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900527001af2400293800ef92000527001ff24000149c008bc9000000033e480000000d792000000003de4800000000049e4800000000009fc5000000000000b3c50000000000000c3c500000000000000000046f048a049c0057c000a00b70051f03e7f2450a4e002be28293800b78a0293800c78a00a4e0035e280149c006fc500149c0073c5000293800ff8a000000a78a0000002de2800000031e280000000d78a00000001bf1400000001cf14000000007bc500000000083c500000000011f8a0000000000001878a000000000000001c78a00000000000000000000147c0048a093800a78a024e002de0000014000000af804b7824af922824e0029e28093800b78a0093800c78a0024e0035e280049c006fc5000127001ef14000024e0047e280000024e0051e28000001270029f14000000127002cf140000000938016f80000000048a049c0057c000000000000000001bfc0ba7c914093800af8a01270017f1401270018f140049c006bc500093800df8a00049c0077c5000049c0083c500000938011f800000000000000000000000000000000000413e692293800a792281270015f1419c50a4e002be00d5e48a049c0057c501270016f050149c0063c021fc914024e002fe28024e0031e0500a4e0033e011be48a049c0057c50093800bf8028018e00f1e48a093800a78a024e002de00050007b803f792281270015f000050000002be00cde48a093800a78a01270017f00000000a00000000e7805378a0824e0029e00000000000000000000000000004c78d245270014f240a4e002fe480a4e0031e480293800d79200141270014f0037f240000014f240000002fe280000000008fc2404810e003fe037be0d71e4b25e89a493800a79a485270015f249c00f7cd245270014f24293800af9205270017f249c0243cd245270014f24293800af9205270017f240149c006bc92700bef349149c0053c905270016f240293800cf9200293800e79200149c0077c92700f4f349149c0053c90293800bf920149c0067c900293800df9200149c0077c9000527001ef240005270020f245270014f0174f3490a4e002be480a4e0031e480293800d79200293800e79200149c0077c9000527001ef240002824e0029e0077e480000005fc9141270014f0a4e007be03cfe692293800a7920a4e002de48149c005fc900a4e0033e480293800d79200527001bf2400293800ef92000149c0087c900005049c0053c00f3c9000000063c90000000073c9000000000ff920293800c7813f79a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900527001af2400149c007bc9000293800ff920000a4e0045e4800000019f24000000037e2800000000f78a00000000023f1400000000024f1400000000009bc9141270014f005270042f032ff34905270016f2405270018f240149c006bc900293800df9200293800e792000a4e003de480005270021f2400005049c0053c00fbc500000000df8a00000000e78a000000003de280000000021f1400000000047e2800000000025f1400000000004fe280000000000000000011fc914093800af800a4e008be078fe692293800a792149c0057c90149c0063c900527001af2400527001cf2400293800ef92000527001ff240002938010f8a00002824e0029e007de280000000d78a00000001bf14000000007bc500000000083c500000000022f1400000000024f1400000000012f8a0000000000002ff09141270014f0005024e002be00c3e07e1e48a293800a78a0a4e002de280a4e0031e2805270019f1400527001cf1400149c007bc5000293800ff8a000293801078a0000a4e0045e28000000b78a000000067c500000000df8a000000003de280000000041e280000000021f1400000000047e2800000000000061e280000000000000071e048a093800a7800028338027781ff79228a4e0029e285270015f140a4e002fe2805270019f14029c5005b8a001ce280000029e280000015f1400000018f14000000037e2800000001df1400000000000abc5000000000000001bf80024000000007bc0a67c9146e2857140ee2802dc50031c500000053c500000016f140000000020f1400000000004fe28000000000029f1400000000000030f1400000000000001af8000245049c0053c0000000004cf0262f245049c0053c501270016f14024e002fe280093800d78a00127001bf1400049c007bc5000093800ff8a000049c0087c500000938011f8a0000024e004de280000024e0051e0000000000000000000280000000000000000000000b1e05bfe0d245270014f245049c0053c501270016f149c019bc914093800af8a01270017f0a4e00d3e48a049c0057c50093800bf8149c01afc9141270014f14049c005bc02938035f922824e0029e00285270015f005ff245024e002be28093800b78a01270017f000281dc028bc914024e002fe0000500a70056f245024e002be28049c005fc00002802dc020bc914049c005bc0000000093e48a024e002de000000000000017fc914093800af800000000000000000072f03490a4e002be48293800b7920293800c79200a4e0035e480149c006fc9000527001ef240000005bc9000000063c90000000073c500000000083c5000000000093c50000000000002ef0245024e002be0024006b8028f8158f8435f946f78

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmmp : Upper 100000000 5000000000 4 7 7 1 6938550017924 :=
  checkTree dataG4 (by decide +kernel)

theorem stepGmm : Upper 100000000 5000000000 4 7 1 0 15618465907994 :=
  join (i := 0) (d := 4) (s := 7) (c := 1) (a := 6938550017924) (b := 8679915890070) (by decide) stepGmmp stepGmmm

def dataG5 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmpm : Upper 100000000 5000000000 6 12 3 1 8333333333334 :=
  checkTree dataG5 (by decide +kernel)

def dataG6 : ℕ :=
  0x44d249c0053cd24293800af924e007be692293800a792281270015f0a4e007de48a049c0057c0a4e0081e493807179a48a4e0029e48a093800a78a4e0079e48293800b792281270015f0149c0107c900293800df92293800a780aa79a48a4e0029e48a093800a78527003df245049c0053c5024e002be05270068f245049c0053c0149c010bc914093800af800a093800a7802ff922824e0029e000a049c0057c0187c9141270014f144714149c005bc01a3c0ad7cd245049c0053c527003cf24149c005bc9141270014f0293801ff920149c0067c9141270014f002938021f92000a093800a7801c7920000501270016f003ff245049c0053c0000007fe48a093800a78000000089e48a37142b8480a4e0031e00a9e0613e6922824e0029e293801e7922824e0029e149c00f7c9141270014f0293801ff920149c0067c9141270014f005270042f2400293800ef922824e0029e0000a049c0057c0197c9141270014f0000001ff92000000035e480000000021f24000000000000001cf9228570240293800cf8024781c379a48a4e0029e48149c005fc9141270014f00a4e0083e48a093800a780149c010fc9000a4e003be4800293800f7922824e0029e000293802479200000017f240000000cf92000000001ff2400000000004fe48a093800a7800000000000005df140000000000000003cf1400000000000000007fe1228093800b78009001ae00a5e080de692293800a792149c0057c905270016f240a4e002fe480149c006fc9000a4e003be4800293800f79200029380107920000a4e0045e480000a4e0049e48000000039e48000000007fc900000000011f9200000000000a7c50000000000005be28000000000000bfc5000000000000019f8a00000000000001a78a0000000000000000043f0048a024e002de28024e0031e000024000000037e0139e09b1e48a149c0057c505270016f140a4e002fe280a4e0031e280149c006fc5000a4e003be2800293800f78a000293801078a000149c0087c500002938011f8a00000017f1400000006bc50000000073c5000000001ef14000000003fe28000000001178a00000000023f1400000000009bc50000000000005be2800000000000000dfc500000000000000000000002bf8a0000000000000000000000000000387800122824e0029e28093800b780000000500000000022f00abf05bdf089a493800a79a48a4e0029e485270015f249c0197cd24293800af920a4e002de4805270019f249c0253cd245270014f240a4e002fe480a4e0031e480293800d79200149c0077c9149c0053c0433cd24293800af9205270017f2405270018f2400a4e0037e48018e280000029e48293800b7808ff9a48a4e0029e485270015f240a4e002fe4805270019f240149c006bc900149c0073c500000053c500000016f1400000018f240a4e002fe036de48a293800a78a0a4e002de28149c005fc50149c0063c500527001af1400527001cf1400149c007bc500000053c500000016f140000002fe2800000031e2800000006fc9141270014f00a4e0083e04d9e48a149c0057c505270016f1405270018f140293800cf8a00527001bf1400c7140039c50000002be28000000b78a00000017f140000000cf848a093800a78014093800af802f78119792285270015f1419c5021c5005b8a00638a001ce280000015f1400000018f0048a093800a78000003df014bf245024e002be28049c005fc500049c0073c5000093800ff8000012000000000097c042bc91401270018f1400127001cf1400093800ef80000000005000000000000000e3c0413c1a48a093800a78a293800a7802b7922824e0029e285714149c005bc01a7c91447090293800bf8021f922824e0029e28049c005fc0500293800df8046792281270015f14049c005bc024016e00ede48a093800a78a049c0057c000280000015f008df24501270016f0000000a000000035e00efe48a093800a7800000000000002f78349141270014f149c00f3c9141270014f0a4e007be48149c005fc900527001af2400511c007bc9141270014f0000007be48000000001178a0000000000002ff0692149c0057c905270016f240a4e002fe480293800d79200b714000000af809145270014f144700900a7005af0165f0378f079bf1579f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmppmm : Upper 100000000 5000000000 50 93 3 2 208098994681 :=
  checkTree dataG6 (by decide +kernel)

def dataG7 : ℕ :=
  0x2a89a493800a79a4e0079e89a493800a79a485270015f249c00f7cd27008df44d249c0053cd245270014f24293800af924e00cbe692293800a7920a4e002de480a4e0031e493804979a493800a780bafa26924e0029e692293800a7924e0079e6920a4e002de480a4e0031e493803579a48a4e0029e48293800b7920293800c79200527001bf249c0307cd245270014f24293800af9205270017f240149c006bc900149c0073c9001ae485270015f0122f349141270014f0a4e007be4938032f81c07a26924e0029e692293800a7920a4e002de493803379a48a4e0029e485270015f24149c005bc900a4e0033e493805e79a48a4e0029e485270015f240a4e002fe480293800d79200293800e792293800a7808479a485270015f24149c005bc900a4e0033e4800a4e0039e4800d7240039c905270016f0113f349149c0053c90a4e002be48149c005fc900a4e0033e480293800d79200293800e792000f7140000002fe2800000031e2800000019f2405270018f01d8f349149c0053c905270016f2405270018f249c024bc1937d1349270014f349149c0053c927003cf349149c0053c905270016f240a4e002fe4938048f9a48a4e0029e48293800b79205270017f240293800cf9200527001bf245270014f0107f349149c0053c90a4e002be48149c005fc900a4e0033e480293800d79200293800e78a000f724293800af80a8f9a485270015f24149c005bc50149c0063c900a4e0033e280149c006fc5000a4e003be28003dc500000016f24149c005bc0607cd14293800af920a4e002de280a4e0031e2805270019f1400a4e0037e2800a4e0039e2800738a00000057c50000000bf8a0000000c7920293800c780ebf92285270015f14149c005bc50149c0063c500a4e0033e280149c006fc5001ae28003dc50000002be28000000b78a0000000c78a00000000e789002824e0029e006be041de48a293800a78a149c0057c50293800bf8a0149c0067c500527001af14016e2800738a000f714000000af8a0000002de280000000041e09141270014f000a238023f810779a48a4e0029e485270015f245049c0053c149c00fbc90149c0063c9141270014f0028dc0113c9141270014f0000073e48a37142b920a4e002de00a1e03bde1ab3e692493800a79228a4e0029e285270015f249c0197c9145270014f14293800af8a05270017f249c0243c9145270014f14149c005bc50293800bf8a0149c0067c92700bef245149c0053c50a4e002be28149c005fc50149c0063c500527001af1400a4e0037e48a4e0029e0267e48a149c0057c505270016f140a4e002fe2805270019f140149c006bc5005b8a0035c905270016f0139f245149c0053c50a4e002be28149c005fc50149c0063c500a4e0033e280538a00638a000f7140000005bc90149c0063c05ebc9145270014f14149c005bc50293800bf8a0293800c78a00a4e0035e2802dc5001ae280000029e28000000b78a00000001bf240149c006bc06f3c9145270014f14293800af8a0a4e002de280a4e0031e2810e2802dc5001ae28003dc50000002be09000a4e003be02d3e48a238a0ce2810e28018e2800d7140000014f00480000029e0189e48a093800a78a0438a014e2800d70004800000031e0151e48a093800a78a024e002de28024e0031e280049c006fc5000127001ef1400024e003fe00000024000000000002cf0171f3490a4e002be48149c005fc900a4e0033e480149c006fc9141270014f000a049c0057c0183c9141270014f0000007be48a093800a78000000217920000000000005de48a293800a78a15c120293800c780377814af87a779a4924e0029e48a293800a7924e0079e48a293800a78a149c0057c9270065f2450a4e002be28293800b78a0293800c792293800a78056f9228a4e0029e285270015f140a4e002fe280a4e0031e2809724293800af8076792285270015f14149c005bc50293800bf8a0438a025c500a7240a4e002fe01dde48a293800a78a0a4e002de28338a0771408714016e28018e280000015f240149c006bc045fc914293800af8a15c50671408714029c5000e7140000014f0900149c0073c03c3c9145270014f14293800af8a15c503b8a0438a00638a000f7140000005bc12000a093800a7801c7809df9228dc503b8a014e28018e28003dc500000016f0090007b805e792281270015f14024e002fe280093800d78a00127001bf1400093800ef80004800000006fc0497c9141270014f14093800af8a024e002de2801270019f00000240000000010f807bf922824e0029e28093800b78a01270017f140093800cf8a00093800e78000000000000005000000000000006be02c5e3490a4e002be48293800b7922824e0029e029380207922824e0029e005270043f245049c0053c002824e0029e00bfe4800739200000017f245049c0053c000000008fe480000000001378a000000000000000000004ff12288e2857012014e0085e0617e1dc5e692281270015f149c00f7c9141270014f14093800af8a0093800c78a0024e0035e293805ff9228093800b78a01270017f140093800cf8293804c792281270015f14049c005bc50093800bf8a0049c0067c500093800df814149c005bc0437c9141270014f14093800af8a024e002de2801270019f140049c006bc028149c005fc0433c914093800af8a01270017f140049c006bc500093800df80140293800cf8075f922824e0029e28049c005fc500093800df80014016e0155e48a093800a78a024e002de28024e0031e00014006b80557922824e0029e28049c005fc50049c0063c500049c0073c0000280000015f00eff245024e002be28049c005fc50024e0033e280093800d78a00093800e78000000a0000000c78094f922824e0029e281270015f14049c005bc50049c0063c500127001af000000000500000000df8096792281270015f14024e002fe28024e0031e280093800d78a00127001bf00000000000a000000003de027de48a093800a78a024e002de2801270019f000000000000000000032fc0692293800a792149c0057c905270016f240a4e002fe480a4e0031e480293800d79200293800e792000527001ff24000149c008bc9000000063c900000001af24000000007bc900000000011f92000000000097c5000000000002af140000000000016f8a00000000000000002078024501270016f14024e002fe2801270019f000240000005bc02fbc111fc428fcd245024e002be293801ef922824e0029e28093800b785270067f245024e002be28049c005fc149c01abc914049c005bc02938021f92281270015f14049c005bc0149c01b7c9141270014f14049c005bc00527006ef24000a4e003fe48a049c0057c501270016f00005270075f245049c0053c00002938026f9228049c005fc000014093800af80367922824e0029e281270015f14024e002fe0000028049c005fc0307c9141270014f14024e002fe00000050049c0063c0273c914093800af8a024e002de28024e0031e000000140093800cf8065f922824e0029e28049c005fc00000000007bf245049c0053c5024e002be28049c005fc000000000002abc914024e002fe00000000000002ff922824e0029e281270015f0000000000000000093f245049c0053c0000000000000000001cbc9141270014f0000000000000000000000082f141049c0053c1024e002be000000000000000000000000000000000036bc5041270014f000000000000000000000000000000000002d3c00122824e0029e281270015f140093800cf8a00127001bf1400093800ef8a001ce28000000b78a000000067c5000000000ff8a00000000045e2800000000009fc5000000000000b3c00000048a093800a78a024e002de28049c005fc000000000280000000000059e01d1e069de1ea3e

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmppmp : Upper 100000000 5000000000 10 18 18 3 517460539329 :=
  checkTree dataG7 (by decide +kernel)

theorem stepGmppm : Upper 100000000 5000000000 10 18 3 2 725559534010 :=
  join (i := 2) (d := 10) (s := 18) (c := 3) (a := 517460539329) (b := 208098994681) (by decide) stepGmppmp stepGmppmm

def dataG8 : ℕ :=
  0xcaaaa24e0029e005deaa269a4e0029e89a4e0029e00adeaa2693800a7a2693800a7802b7806d7aa89a693800a780177a2692493800a7801779a4924e0029e693801e7804c7a2692493800a7801779a48a093800a78a238a0a4e002de00d1e68a0a4e002de48a4e0029e00b1e01dde69a493800a79a48293800b792293800a7802c79a48a4e0029e493801e78075781247a269a4e0029e89a493800a79a4e0079e89a493800a79a48a4e0029e48293800b792293800a7804079a48a4e0029e493801e780897a2692293800a7924e0079e692493800a79a493800a7802b780607813c782ee7aa89a693800a780177a2692493800a7801779a6924e0029e6924e0029e00ade0165e89a48a4e0029e48a293800a7924e0079e00fde692293800a792281270015f149c00f7c914093800af828293800b7802df9228a4e0029e285270015f140a4e002fe48a4e0029e0155e0359e89a48a4e0029e493801e79228a4e0029e485270015f1405270018f245270014f00abf349149c0053c927003cf0165f03d1f44d249c0053cd245270014f249c00f3cd245049c0053c527003cf245024e002be145270014f0058f245149c0053c50a4e002be48a4e0029e00ffe02abe692293800a792281270015f0527003ff245049c0053c050a4e002be00b7e4802dc914293800af8a0a4e002de24293800af8041f80cf79a48a093800a78a4e0079e48293800b792028a4e0029e0065e48a093800a78050a4e002be00b9e48a093800a7800001d7922824e0029e000000043f245149c0053c50293800bf8a077090293800bf804cf814479a4924e0029e492293800a7924e0079e48a293800a7920a4e002de280a4e0031e48a4e0029e0159e48a293800a78a0a4e002de280a4e0031e2805270019f120a4e002de01b9e48a149c0057c505270016f140ee2810e120293800c7805779a48a4e0029e485270015f240a293800a78018f9228a4e0029e245270014f0057f0107f040bf0a54f551349c0053d1349149c0053c927003cf349270014f007ef44d245270014f24293800af924e00cbe692149c0057c905270016f2408724293800af804b79a485270015f249c00f7c05ebcd349270014f349149c0053c927003cf349149c0053c90293800bf920293800c792293800a78056f9228a4e0029e285270015f140a4e002fe280a4e0031e28097120a4e002de01dde48a293800a78a0a4e002de28149c005fc5021c5012e12028a4e0029e0065e01e9e692293800a79205270017f240ee48a293800a7890a4e002be00b1e01b1e086be89a493800a79a485270015f249270014f0057f349149c0053c905149c0053c00c3c9014293800af8019f92285270015f12149c0057c0167c049bcd249270014f245149c0053c927003cf245149c0053c50a4e002be24293800af8040f9a48a4e0029e4924e0029e00ade02fbe06c9e141fe32fdeaa2693800a7a26924e0029e693801e7a2692293800a7924e0079e692293800a7922824e0029e0a4e007de493804779a6924e0029e005de0275e89a493800a79a48a4e0029e48a093800a78527003df249c0237cd245270014f245049c0053c527003cf24149c005bc9141270014f0149c0103c927010af349149c0053c9141270014f0a4e007be48a093800a78293801f7920293800c792002824e0029e006de48a093800a78000039f2451b8905270016f0040f01e8f349249c0053c9145270014f245270014f0056f24511c48293800b78020f9a48a4e0029e48293800b792293800a78040780c0f82bf7a2692293800a7924e0079e692293800a7922824e0029e149c00f7c90293800bf924e0171e692293800a7922824e0029e293801e7920a4e002de48a093800a78149c00ffc9141270014f005049c0053c0173c9141270014f145270014f0056f01d5f349149c0053c9141270014f0a4e007be48a093800a78149c00ffc900a4e0033e48a093800a780149c010fc90007b9200000057c9141270014f090293800bf802df8104f9a485270015f24149c005bc900a4e0033e480149c006fc9000a093800a7801bf92001ce48000000b792000000003de4800000000049e28000000000000000081e48a049c0057c501270016f02404b80397814479a48a293800a78017792288e485270015f003ff2451b848149c005fc010bc914093800af80900a7004af349149c0053c90a4e002be48149c005fc9012e485270015f00c0f0223f09fbf44d249c0053cd24293800af924e007be692293800a792149c0057c90293800bf924e0121e692293800a79205270017f2405270018f240149c006bc9149c0053c036fcd245270014f24293800af9205270017f240293800cf9200527001bf24002824e0029e006fe48003dc9141270014f0a4e007be032be692293800a7920a4e002de480a4e0031e480149c006fc9000a093800a7801bf92001ce480000015f2400000000ef922824e0029e050a4e002be00b5e03c1e692293800a7920a4e002de48149c005fc90149c0063c900527001af2400a4e0037e4800141270014f0039f240000005bc900000001af2400000001cf1400000000024f14000000000028f140000000000000038f245049c0053c01404b8024f817f79a48a4e0029e485270015f240a4e002fe480293800d79200527001bf2400527001cf24000a4e003fe48000a4e0041e28000000b78a000000067c500000001af1400000000ef8a000000001078a00000000023f14000000000014f812281270015f000001e7819479228a4e0029e285270015f14149c005bc50293800bf8a0293800c78a00a4e0035e2800a4e0039e2800738a000f7140000014f140000005bc5000000063c500000001af1400000001cf1400000000000abc009141270014f000000083e05c5e6922824e0029e28a4e0029e00ade48a049c0057c501270016f0a05270017f0085f245049c0053c501270016f02805270019f0088f245049c0053c5024e002be0050031c01dbc9141270014f14049c005bc0000066f245049c0053c5024e002be000000036f9a485270015f240a4e002fe4805270019f2400c7240000005bc5000000033e4833808478223789a6fa26924e0029e692293800a792149c0057c9270065f349149c0053c905270016f2405270018f249c024bcd245270014f24149c005bc90293800bf920149c0067c900149c0073c9149c0053c0423cd245270014f240a4e002fe480a4e0031e480293800d79200149c0077c9000e724293800af8093f9a48a4e0029e485270015f24149c005bc90149c0063c900527001af2400527001cf24000a093800a7801cf9200000017f2400000018f245049c0053c149c00fbc0807cd245270014f24293800af9205270017f2405270018f240293800cf9200149c0077c9000293800ff9200000057c9000000033e2800000001df14000000003fe2800000000117920145270014f0033f0276f349149c0053c90a4e002be48293800b7920149c0067c900293800df9200149c0077c9000149c0083c900000053c90000000bf8a00000000e78a000000003de280000000041e280000000008fc48a093800a78014470045f02bcf2450a4e002be28293800b78a05270017f1405270018f140293800cf8a00a4e0035e2800a4e0039e2800d7140000014f14000000af8a0000002de2800000019f1400000006bc5000000001ef00914093800af8000007be0567e48a0771408714016e2800d714001ee28000000b78a000000003de0000900000000022f0119f245049c0053c5024e002be28093800b78a01270017f140049c006bc500093800df8a000127001ff14000049c008bc0000000122824e0029e000000000000000197c082bc692293800a7922824e0029e149c00f7c914093800af828a4e0029e00b3e48a049c0057c0505270016f005df245049c0053c501270016f002810e00e7e48a049c0057c0014029c013fc9141270014f14093800af800000035f92000000000000033f140000000000000000000050f1a48a4e0029e48293800b79205270017f240149c006bc9001ae48003dc500000001af048a093800a7800069e02bde09c9e2c3de89a693800a79a48a293800a7924e0079e6924e0029e00fde692493800a79228a4e0029e28293800b792293800a78040792285270015f14149c005bc503b92149c0057c0257cd245270014f24293800af924e00cbe03c9e69228a4e0029e493801e79228a4e0029e285270015f1419c90a4e002be0125e48a293800a78a0a4e002de28338905270016f0095f245149c0053c511c50670480970068f3490a4e002be48293800b79200a093800a7801a7922824e0029e28a4e0029e00ade0217e0681e692493800a79228a4e0029e285270015f245270014f007ff2450a4e002be28571419c905270016f007cf24511c50ae2833890149c0063c019bc9141270014f1419c048053802df9228093800b7800480000029e00c5e692293800a79205270017f2405270018f24016e480000015f242b806b781cd79a48a4e0029e48a049c0057c5149c0053c015fc914093800af8505270016f005af245049c0053c0a0293800c7802ef92281270015f14024e002fe014029c01d7c914093800af800a00638027f9228093800b7800014000000af8034792281270015f14049c005bc0000000001e7c9141270014f000000000000000000039f9a485270015f24149c005bc90149c0063c900527001af240039c900000053c50000000073c245024e002be00034f016ff0577f349149c0053c914093800af8527003ef24501270016f02938020f922824e0029e28093800b78050a4e002be010de48a024e002de00505270016f0061f245024e002be000a077004cf245024e002be28093800b78000001abc9141270014f000000021f920000000000000003bf0692293800a7920a4e002de48149c005fc900a4e0033e480149c006fc50031c5000e7140000014f140000005bc500000001af14000000037e048a093800a78000071e0421e0b1fe89a493800a79a48a4e0029e485270015f249270014f007ff349141270014f149c00f3c905270016f245049c0053c028dc010bc9144724293800af801ff8094f9a48a4e0029e48a093800a78293801f7920293800c79200511c0077c900000053c9145270014f0905270016f005af0173f349149c0053c905270016f240a4e002fe4805270019f24005049c0053c00dbc9000e72400000001cf1400000000009bc4809021c007fc06cbcd245270014f24293800af9205270017f240149c006bc9000a4e003be4800d7240000014f2400000001cf140000000010f812281270015f00120035c0147c07c3d1349270014f249149c0053c90a4e002be4938032f9a485270015f24149c005bc5012e485270015f0097f245149c0053c50293800bf8a0293800c7848293800b78058f9228a4e0029e285270015f14149c005bc503b812043805679228a4e0029e28571419c024006b803879a48a093800a78a293800a7802b7920a149c0057c00c7c9141270014f00019f9200b73490a4e002be48293800b784857006cf0193f0502f0c65f2161f5c75f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGmppp : Upper 100000000 5000000000 2 3 3 3 32223401304 :=
  checkTree dataG8 (by decide +kernel)

theorem stepGmpp : Upper 100000000 5000000000 2 3 3 2 757782935314 :=
  join (i := 2) (d := 2) (s := 3) (c := 3) (a := 32223401304) (b := 725559534010) (by decide) stepGmppp stepGmppm

theorem stepGmp : Upper 100000000 5000000000 2 3 3 1 9091116268648 :=
  join (i := 1) (d := 2) (s := 3) (c := 3) (a := 757782935314) (b := 8333333333334) (by decide) stepGmpp stepGmpm

theorem stepGm : Upper 100000000 5000000000 2 3 1 0 24709582176642 :=
  join (i := 0) (d := 2) (s := 3) (c := 1) (a := 9091116268648) (b := 15618465907994) (by decide) stepGmp stepGmm

def dataG9 : ℕ :=
  ((0xcaa893800a7aa89a4e0029e893801e7aa89a4e0029e89a493800a79a48a4e0029e493801e79a493800a780537a26924e0029e692493800a79a493800a7802b7804c780ca7aa89a493800a79a4e0079e89a493800a79a48293800b792293800a7802c79a48a4e0029e493801e780757a2692149c0057c927003df349149c0053c90a4e002be4805270019f24293800af8056f9a485270015f240a4e002fe48097120a4e002de0135e692149c0057c905149c0053c00c3c9145270014f12293800a7802bf806f7815c7a2692293800a792493800a7802b79a48a093800a78a4e0079e4857245149c0053c48a4e0029e00afe01a5e692493800a79228a4e0029e493801e792285270015f12293800a7802c79a48a4e0029e493801e7809d781527836c7a269a4e0029e692493800a79228a4e0029e493801e79a493800a7805379a4924e0029e48a149c0057c927003df245149c0053c50293800bf8a0293800c792293800a78056f9a48a4e0029e493801e780c879a4924e0029e48a293800a78a0a4e002de4938033792285270015f140a4e002fe2810e485270015f0097f245149c0053c50a4e002be28149c005fc503b848149c005fc030bcd24293800af9205270017f245149c0053c00bbc0273c0b67cd249270014f2450a4e002be48a4e0029e00afe48a293800a78a0a4e002de281dc90a4e002be0129e48a293800a78a149c0057c5067090149c0063c025fc9146e28571419c0900a70052f245024e002be004800738028f9a48a4e0029e48293800b7920149c0067c9005b92001ce4848293800b780197807e781e3f9a492293800a78017792288e285724149c005bc0147c9146e288e2833890149c0063c0193c9141270014f1419c048053802df9228093800b7800480000029e00c5e48a049c0057c000000ffc9000000000000000000093e692293800a7920a4e002de480a4e0031e4805270019f24006b9200000017f14000000007bc4812077001df0159f0427f44d249c0053cd245270014f24149c005bc9245270014f002ef009af349149c0053c90a4e002be48149c005fc900a7245149c0053c511c90a4e002be00cfe0227e692149c0057c90293800bf920149c0067c90031c900000016f24000000007bc904833800df809579a48a4e0029e485270015f24149c005bc90149c0063c9002824e0029e006be4800d7240000000cf8a000000001ff09009012e0043e034de692493800a792285270015f14149c005bc9149c0053c0207c9145270014f14293800af8a05270017f12149c0057c02b3c9145270014f14149c005bc12028dc0067c0223c91447012014e0063e692293800a792149c0057c90672404b9248a4e0029e485270015f090ae00d5e01f9e06e9e1107e2c4de89a4924e0029e005de6922824e0029e28a4e0029e00ade48a149c0057c927003df00c1f349149c0053c914093800af8a024e002de14293800af8041f922824e0029e28093800b781405270018f0087f3490a4e002be280a4e0031e2805270019f245270014f00b0f0224f349149c0053c914093800af8a4e007be48a093800a78a024e002de145270014f0081f24501270016f0140a4e002fe00bfe48a049c0057c0140870049f245049c0053c5024e002be0000064f2450a4e002be28293800b78a05270017f1408714029c48293800b7806cf81a4f9a48a4e0029e485270015f245049c0053c149c00fbc90145270014f0032f245049c0053c00a0770048f245049c0053c5024e002be000030f922824e0029e000000085e48a093800a780000000000055f245149c0053c505270016f140a4e002fe280a4e0031e280538a00b70903b8078f81c279a48a4e0029e48293800b7922824e0029e0527003ff245049c0053c02938020f92281270015f002938022792000a049c0057c00e7c9141270014f000142b8025f922824e0029e000000207922824e0029e00000000095e48a093800a7800000000002978245149c0053c505270016f140ee2809714016e0120063805af81f479a48a093800a78527003df2405270018f245049c0053c0149c010bc9141270014f00149c0113c9141270014f000a4e008be4800149c007fc9141270014f00005024e002be00cbe48a093800a78000000ffc9000000003be48000000000137920000000000002ff14000000000000006fe280000000000000039f009141270014f14049c005bc500127001af00004800000019f00c2f04abf22692293800a7924e0079e692293800a792149c0057c9270065f3490a4e002be48293800b79205270017f249c024bcd245270014f240a4e002fe480a4e0031e480293800d792006392149c0057c03d3cd24149c005bc90293800bf920149c0067c500149c0073c9001ae280000029e48293800b78091f9228a4e0029e28293800b78a0293800c78a0149c0067c500a71400c714006b8a000f7140000005bc48028dc006fc05b7c9145270014f14293800af8a0a4e002de280a4e0031e2810e280538a00638a0035c04800d70126f245149c0053c511c50671408714029c0048000000b78056f922824e0029e281270015f1401270018f000000000a0000000000002ff00e7f0d245270014f245024e002be14293800af802cf922824e0029e28093800b7828149c005fc0217c9141270014f005012e0093e48a049c0057c00000efc914093800af800000103c50000000000000000008be1a48a4e0029e48149c005fc90149c0063c900a7240000014f240000000cf8245149c0053c50293800bf8a0293800c78a025c048a093800a7809012e0091e01f7e0405e094be19cde4001eaa2893800a7a269a4e0029e893801e7a269a4e0029e69228a4e0029e493801e79a493800a7803f7a26924e0029e6924e0029e00ade0255e89a4924e0029e6924e0029e00ade692493800a79228a4e0029e48a4e0029e00ade692293800a7924e0079e01d1e692493800a792285724293800af802079228a4e0029e120a4e002de00b5e692293800a792149c0057c905270016f246e0121e0329e89a493800a79a48a4e0029e493801e79a48a4e0029e485270015f240a4e002fe48a293800a780177806279a48a293800a7801779248a4e0029e493801e7804c78101782957a2692493800a7801779a48a049c0057c50a4e002be00b1e68a0a4e002de493801f7806279a48a4e0029e48a093800a78505270016f0059f245024e002be00067e692293800a78a0a4e002de281dc90a4e002be0129e0315e6922824e0029e293801e7920a4e002de48a093800a78050ae0089e48018e48a093800a780000079e48 <<< 19136) +
      0xa293800a78a0a4e002de28149c005fc5012e120ce0159e0401e692293800a7922824e0029e149c00f7c90149c0063c9141270014f00a293800a7802df920035c9000000063c900000000022f1228a4e0029e28293800b78a0771408702404b804c781217a2692293800a7924e0079e692293800a792149c0057c90149c0063c9149c0053c02afcd24293800af920a4e002de48097120a4e002de0133e492293800a792149c0057c50293800bf8a0149c0067c5012e09021c036fc9145270014f14293800af8a0a4e002de281dc024016e0163e69228a4e0029e005de48a093800a780061e481dc9141270014f00006be692293800a7920a4e002de481dc48a370005fc025fc064fc1477c3167d1349149c0053c927003cf349149c0053c90293800bf924e00cfe692293800a792149c0057c9141270014f0527003ef240293800cf92005049c0053c00d7c914093800af92149c0057c0163c062fcd24293800af920a4e002de48149c005fc900527001af240014093800af801cf92000f72400000000ef92090293800bf801a780c9f9a48a4e0029e48149c005fc900a4e0033e480293800d79200141270014f0037f240000014f240000000cf8a00000000004de2404810e003fe0385e692293800a792149c0057c90293800bf920293800c7920149c0067c9000a4e003be4800149c007fc90000002be280000000d78a00000001bf14000000007bc500000000083c048a024e002de0000079e0501e48a293800a78a149c0057c50293800bf8a0149c0067c500a714016e28018e2800d714001ee280000000d78a000000003de0009141270014f00000000093e03e1e349245270014f002ef2451b8a15c48149c005fc014bc91447142b84805270019f0056f24501270016f0090031c013bc914049c005bc50093800bf80014000000af8047f922824e0029e000000107c5041270014f0000000000000000000001f3c349149c0053c905270016f2405270018f245049c0053c02938020f92001ce480000000d79200000000012783490a4e002be48293800b78a0149c0067c500527001af1400c7012012025c0087c041bc09dbc163bc40a3d544d249270014f002ef349145270014f249c00f3cd249c0053c01fbc036bd1349270014f349149c0053c9249c0053c015bcd245049c0053c5149c0053c015bc9050a4e002be0063e48a149c0057c48a4e0029e00b1e0243e692493800a79228a4e0029e493801e79228a4e0029e285270015f12293800a7804079a48a4e0029e4924e0029e00ade02f9e06bbe89a493800a79a48293800b79228a4e0029e005de00e5e692293800a7920a4e002de48051b800d79224293800af80187806579a485270015f240a4e002fe4802824e0029e0069e4800d7240000005bc91447090293800bf8021f809e79a48a4e0029e485270015f240a4e002fe4805270019f240141270014f0034f24001ee2800000001df14000000007bc48a093800a78a049c0057c000b9e03cde692493800a792288e485270015f003ff245149c0053c50ae24149c005bc01abc9146e288e09021c00f3c9141270014f00006be692149c0057c905270016f2408724029c9145270014f14293800af84857006af0101f02adf079df44d245270014f249c00f3cd24293800af920293800c7924e00d3e692149c0057c905270016f240a4e002fe480539200b724149c005bc036fcd245270014f24293800af920293800c7920149c0067c900293800df8a000f7140000014f140000002fe48a093800a7814293800af802d780ddf9a48a4e0029e48293800b7920293800c78a00527001bf1400527001cf14006b8a000f714000000af8480970157f245149c0053c50ae281dc5021c5005b80122824e0029e000000f7c035bc914049c005bc500127001af00000900000000000a3c02b3c6922824e0029e293801e79205270017f245049c0053c050a4e002be00b7e48a093800a780000dfc900000016f245049c0053c000000022f8349149c0053c90a4e002be48149c005fc900a4e0033e4805392000000a78a00000017f0245149c0053c511c024029c016bc062bc0d7fc286bd544d249c0053cd249270014f002ef0070f44d249c0053cd245270014f249c00f3cd245270014f24293800af920a4e002de48a293800a7801778061f9a48dcd245270014f249c00f3c0197c073bd1349270014f34905270016f245270014f0058f349149c0053c905270016f2408724293800af804af9a485270015f240a4e002fe48097090670083f245149c0053c50a4e002be28149c005fc500a4e0033e2809702404b806ef9a48a293800a780177922824e0029e00187922824e0029e00033f24029cd24293800af920a4e002de1215c01b3c05a7c1123cd249270014f2450a4e002be493801ef9228a4e0029e28338a07724149c005bc01f7c9145270014f14149c005bc120293800c78043f9228a4e0029e288e2857024029c01a7c9141270014f14093800af80048000000b78045f92281270015f0000000117c692149c0057c90149c0063c900a4e0033e48018e480000005fc9000000001ef048a293800a78a0a4e002de281dc024029c021fc066fc1343d544d249c0053cd249c0053c015bcd249270014f349149c0053c927003cf245149c0053c90a4e002be48293800b792293800a78054f9a48a4e0029e4924e0029e00ade034be692493800a79228a4e0029e48a4e0029e00ade48a293800a7890a4e002be00b1e48a293800a78a15c240a4e002fe00d9e48a23812025c00bfcd245270014f24149c005bc9021c900a7241215c006bc02c3c0a2fcd245049c0053c5024e002be285270015f0080f240a05270017f0034f24087245049c0053c00000ebc9141270014f000000008be3490a4e002be480a4e0031e4805270019f1400c70122824e0029e012014e0095e0207e056be89a4924e0029e005de69228a4e0029e48a4e0029e00ade692293800a7924e0079e0181e6922824e0029e002ff245049c0053c0018f922824e0029e00033f349149c0053c905270016f090ae00d7e02a9e6920a4e002de48145270014f0031f2408724001ee4800000000f789145270014f14293800af8a15c0480538041f80b77a26924e0029e692293800a792493800a7802b79a485270015f2419c9021c9145270014f00063e0135e6920a4e002de48149c005fc9021c12025c021fd1349270014f349149c0053c927003cf3490a4e002be1215c010bc9145270014f14149c005bc09012e00e3e692249c0057c90ae481dcd2447240ee6848570019f0056f00bdf022af041ff0839f0fdef1b9ef31f6f55adf)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGpmmm : Upper 100000000 5000000000 27 40 1 1 81555950991 :=
  checkTree dataG9 (by decide +kernel)

def dataG10 : ℕ :=
  0x19551449c0053c00bbd544d270014f44d249270014f002ef349249c0053cd27003cf0098f44d349c0053cd249270014f349c00f3d1349c0053c029bc0653d544d349c0053c00bbd1349249c0053c00bbcd249270014f349c00f3c0263d1349270014f349149c0053c9249c0053c015bcd24293800af92050a4e002be0065e48a293800a78a2392293800a7803378077f9a4924e0029e48a293800a7924e0079e48a293800a78a15c90a4e002be00d1e692149c0057c927003df014bf02faf44d349c0053cd245149c0053c927003cf349270014f007ef349249c0053c9145270014f249c00f3c914293800af890a4e002be00b3e692293800a792149c0057c9270065f0164f44d24293800af92493800a7802bf9a4924e0029e6924e0029e00ade01b7e064fe0e7beaa2693800a7a2692293800a7924e0079e692493800a780177804c7a26924e0029e692293800a792149c0057c9270065f3490a4e002be48293800b79200a093800a7801a79228dc50a4e002be007de01e7e69228dc50a4e002be007de692149c0057c927003df00a9f026bf44d249c0053cd24293800af924e007be692293800a79205270017f240293800cf92293800a7805779a48a4e0029e485270015f240a4e002fe4805270019f24029c90000002be4828293800b780197809a79a48a4e0029e485270015f240a4e002fe480a4e0031e4800a093800a7801b792001ce4800000006fc500000000083c914093800af80019f80de79a492293800a780177922824e0029e288e140a4e002fe00d5e481dcd245270014f240a4e002fe481dc911c01f3c05a7c175bd1349270014f3490a4e002be493801ef9a48a4e0029e48293800b7920293800c7924e0125e692293800a792149c0057c905270016f2405270018f2400a093800a7801af920063922824e0029e145270014f0057f0179f349149c0053c905270016f2405270018f240149c006bc90031c900000053c90000000bf8a0000000077c9141270014f00032f0194f349149c0053c90a4e002be48149c005fc900527001af2400527001cf24006b92000f71400000006bc500000000df848a093800a7800035f01bcf2450a4e002be28293800b78a05270017f140293800cf8a025c500a714006b8a000000a78a0000000c780240000005bc05ebcd245049c0053c527003cf2414149c005bc00cbc914093800af8000d3c9141270014f000036f245049c0053c0000007fe692149c0057c905270016f2404b9200b7122824e0029e000c7c032fc0983c28b3d134d270014f349145270014f245270014f0056f349149c0053c927003cf00c0f34914293800af92293800a7802bf9228a4e0029e288e240a4e002fe00d5e692293800a79205270017f245270014f0081f0184f349145270014f245270014f0056f24511c48293800b78020f9228093800b78240870047f245024e002be28093800b78000bfe692293800a792149c0057c90293800bf92025c9005b922824e0029e0018780797814cf9a48a293800a780177922824e0029e14293800af802c7922824e0029e02805270019f005ff245049c0053c0000dbc9000e7245049c0053c0000000004cf349149c0053c905270016f2405270018f24029c5000e709141270014f00032f00fcf02fbf44d245270014f249c00f3cd245270014f240a4e002fe48a293800a780177804df9a48a4e0029e48293800b7920141270014f0033f24016e485700c7f3490a4e002be48293800b7920141270014f0033f2400c7240000014f1228dc00067c043bcd245149c0053c927003cf245149c0053c50a4e002be48a4e0029e00ffe48a293800a78a15c48293800b78035792288e0903b801679a48a4e0029e4857240ee48488e0031e00fde0473e0a9fe1b73e42a1eaa2693800a7a2692293800a7924e0079e69380327a26924e0029e692293800a792149c0057c905270016f249c023fcd245270014f24293800af9205270017f240293800cf92293800a7806bf9a48a4e0029e493801e781067a26924e0029e692293800a7924e0079e692293800a7920a4e002de493803379a48a4e0029e48293800b79205270017f240293800cf92293800a7806c79a485270015f24149c005bc90293800bf9200a4e0035e4800d724293800af807a79a285270015f24149c005bc90149c0063c500293800df8a00293800e78a0035c500000053c50000002be480a4e0031e02f5e692293800a792149c0057c90145270014f0032f245149c0053c9149c0053c015bc041fc1657d1349149c0053c927003cf349149c0053c90a4e002be4938032f9a48a4e0029e48293800b79205270017f249c0247cd245270014f24149c005bc90149c0063c900a4e0033e4800a4e0039e485270015f010af3490a4e002be48149c005fc900a4e0033e480149c006fc50031c50007b920a4e002de0227e48a149c0057c505270016f140293800cf8a00a4e0035e2802dc5001ae2800738a000000a7890051b800df80ab792285270015f140a4e002fe280a4e0031e2809714016e2800d7140039c09001ae0205e6922824e0029e293801e7920a4e002de48a093800a78051b80217922824e0029e00001c7922857120a4e002de0085e02f1e0f8be692493800a79228a4e0029e493801e79228293800b78a05270017f245270014f0083f245149c0053c505270016f140a4e002fe2810e485270015f00c0f245149c0053c50a4e002be28293800b78a07714029c5005b9205270017f00ecf2450a4e002be28293800b78a0771404b8a00b71400c7120149c0067c037bc914293800af8a0a4e002de2810e280538a00b70480293800d78065f922824e0029e2857140ee280538012000000a7804c792281270015f14049c005bc50093800bf8a0093800c7800009000000000ff807a7922824e0029e28093800b78a0049c0067c500127001af00000001400000000004fe0215e6922824e0029e293801e7920a4e002de48a093800a78149c00ffc9141270014f005049c0053c0173c9141270014f0014093800af802ff920000002de4800000000025f14000000000002cf24511c506704810e007fe0559e1499e69248a4e0029e005de48a293800a78a15c90a4e002be00d1e48a293800a78a238a0ce240a4e002fe00f9e48a371447140870900a4e0033e00d1e48a093800a78a0ce281dc0900293800df8043792281270015f14024e002fe28024e0031e0048003dc02a7c9141270014f14049c005bc50024e0033e00090000002be0173e48a024e002de28024e0031e0000005000000000ff805379228093800b7800000000000000000003c78692293800a792149c0057c905270016f240293800cf9200527001bf24002824e0029e006fe48003dc900000001af2400000000ef8a000000000001678245149c0053c511c5067009005b8036f8133783db79228a4e0029e285270015f140a4e002fe280a4e0031e280293800d78a00527001bf1400527001cf14000a4e003fe280000015f140000002fe2800000031e2800000019f14000000037e28000000039e2800000001df14000000003fe280000000021f1400000000024f1400000000009bc500000000000a3c5000000000000006be28000000000000001d78a00000000000000000047f140000000000000000000014bc50000000000000000000000000000000000000000000000005ff80000000c0de89a48a4e0029e493801e79a48a4e0029e48a093800a78293801f792493800a7805479a48a4e0029e485270015f245049c0053c149c00fbc9141270014f0145270014f005af2401447001cf245149c0053c50ae485270015f0068f01c3f349149c0053c9141270014f0a4e007be48149c005fc9141270014f00a4e0083e4800511c007fc9141270014f000003af2400000001cf245149c0053c5067090293800bf8036f8118f9a48a4e0029e48a093800a78293801f7920293800c7922824e0029e0149c0107c9141270014f00141270014f005ef240000014f245049c0053c0000007fe48000000000051e2450a4e002be28570240870058f0297f3490a4e002be48293800b7920293800c7920149c0067c900293800df9200149c0077c900005049c0053c00f3c9000000063c90000000073c900000000083c90000000000053e28000000000000bfc0914093800af8a01270017f00090007b803ff8184f9228293800b78a05270017f140293800cf8a00527001bf1400527001cf1400293800ef8a000527001ff140000014f140000005bc5000000063c500000001af1400000001cf14000000003fe280000000041e2800000000013780048000000500000000043e00a9e0675e44d249c0053cd245270014f24149c005bc9270066f3490a4e002be48293800b7920293800c7924e0127e692293800a792149c0057c90293800bf920293800c79200b724006b920a4e002de0211e692293800a79205270017f240293800cf9200a4e0035e48018e28003dc50000002be280000005fc901447001af0169f245149c0053c50a4e002be28149c005fc500527001af1400a4e0037e28018e2800738a000000a78a00000057c24029c05ebc914471419c503b800480000005fc01c3c9141270014f14049c005bc50049c0063c500127001af000000a000000000000b7c0423c69228a4e0029e48a4e0029e00ade48a37142b920a4e002de00a1e48a093800a78240ee0089e48a093800a78a049c0057c0480538039792281270015f000001e7922824e0029e000000002478d24149c005bc90146e0033e4805392000000a78a00000000087c6920a4e002de481dc09146e0001af0075f015af03cdf0af8f1951f41f1f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGpmmp : Upper 100000000 5000000000 9 13 13 2 93268311168 :=
  checkTree dataG10 (by decide +kernel)

theorem stepGpmm : Upper 100000000 5000000000 9 13 1 1 174824262159 :=
  join (i := 1) (d := 9) (s := 13) (c := 1) (a := 93268311168) (b := 81555950991) (by decide) stepGpmmp stepGpmmm

def dataG11 : ℕ :=
  ((0x3acaa893800a7aa8a24e0029e005de00e1ecaa893800a7aa89a4e0029e89a493800a79a4e0079e89a693800a78017780607aa89a693800a780177a289a4e0029e89a4e0029e00ade0165e0391ecaa893800a7aa89a493800a79a4e0079e89a4e0029e00fde8a2693800a7a26924e0029e6924e0029e00ade89a48a4e0029e493801e79a48a4e0029e485270015f2405270018f245270014f00abf349149c0053c927003cf0165f44d249c0053cd24293800af924e007be692493800a79a493800a7802b78074f81877aa89a4e0029e89a493800a79248a4e0029e485270015f249c0197cd249c0053c033fd1249149c0053c927003cf349149c0053c905270016f245270014f0080f249149c0053c50293800bf920293800c78a014e485270015f00c4f349149c0053c90a4e002be4938032f811df9a48a293800a7924e0079e48a293800a78a05270017f249c019fc9145270014f14149c005bc50149c0063c5021c90a4e002be0183e48a293800a78a149c0057c50293800bf8a043848149c005fc030fc914293800af8a0a4e002de28338120438041f9a48293800b79205270017f2404b9228dc485270015f003ff00c3f03ebf44d245270014f249c00f3cd245270014f24293800af92493800a7803ff9a48293800b792028dc0067c9012e48a238905270016f0041f00c7f349249c0053c914293800af924e007be48a293800a78a238905270016f0069f34905270016f249270014f0058f0168f0340f0ab3f551349c0053d1349270014f34d270014f0056f44d249270014f002ef349149c0053c90a293800a78017f9228a4e0029e493801e78060f9a4924e0029e48a149c0057c9149c0053c015fcd249c0053c0307c07cbd1349270014f349149c0053c9249c0053c015bcd245049c0053c527003cf245049c0053c145270014f0058f2450a4e002be48a4e0029e00afe025be692293800a792149c0057c90293800bf92014e48018e48a293800a7848293800b7802d7808f79a4924e0029e48a293800a7924e0079e48a293800a78a15c90a4e002be00d1e48a23848149c005fc010fcd24293800af9205270017f2447006af01cff04eef44d349c0053d1349270014f349c00f3d1249149c0053c927003cf249149c0053c90a4e002be4938032f9a4924e0029e005de0223e692493800a79248a4e0029e493801e79a485270015f140a4e002fe48a4e0029e0105e48a293800a78a149c0057c50293800bf848570095f3490a4e002be48145270014f0031f245149c0053c9149c0053c015bc037bc0abfd1349249c0053c00bbcd245270014f242b9228a4e0029e245270014f0057f00aaf44d249c0053cd245270014f12293800a7802bf9a48a4e0029e489149c0053c00bfc01c7c047bc08e3c1acbc399bc748fd5451270014f44d249270014f349270014f0056f44d249c0053cd27003cf00c0f44d249270014f349270014f0056f349249c0053c9145270014f249c00f3c914293800af8a0a4e002de48a4e0029e0103e692293800a7924e0079e02c7e89a493800a79a48a4e0029e493801e79a493800a7805378150fa269a4e0029e692493800a79228a4e0029e493801e79a493800a7805379a4924e0029e48a2392149c0057c00ffc9145270014f1419c48293800b78035f9a48a4e0029e485270015f240a4e002fe48a4e0029e0155e037de69248a4e0029e005de48a293800a78a2392149c0057c019fc9142b8480a4e0031e008be48a093800a78a024e002de024029c01cfcd245270014f24293800af920293800c79200b72428a4e0029e005fe01bbe0529e89a48a4e0029e493801e79a48a4e0029e485270015f240a4e002fe48a4e0029e0155e692293800a7920a4e002de4810e4802dc9141270014f000c3c031fcd245149c0053c00bbc90a149c0057c00c3c9245270014f24293800af92293800a7803ff808ff81917844c7a269a4e0029e692493800a79a493800a7802b79a492293800a78017792288e485270015f003ff349149c0053c90a4e002be4938032f808a79a48a3714293800af801f79228dc48293800b78020792281270015f02404b802479a485270015f24149c005bc9012e485270015f0097f01b3f349149c0053c9141270014f120a4e002de00b3e48a093800a78a024e002de0a0293800c780437922824e0029e00a014e0095e48a093800a78a024e002de000a001ce00f9e692293800a79205270017f240293800cf9200b71215c02bfc0b9bcd245270014f245024e002be293801ef92281270015f0a4e007de48a049c0057c0a149c0057c016fc914093800af80281dc0123c914049c005bc005021c0133c914093800af800000103c90000000000053e2800000000000000000049f3490a4e002be48149c005fc500a4e0033e480293800d78a0035c5000e704810e01ffe07fbe89a48a4e0029e493801e79a48a4e0029e48293800b792293800a7804079a48a4e0029e48149c005fc90149c0063c900a72428a4e0029e005fe01bde692293800a7920a4e002de480a4e0031e4805270019f24006b8a00000017f242b808379a48a4e0029e48293800b7920293800c7920149c0067c900149c0073c5000e7140000014f140000005bc2404b80b279a48a3714293800af801f79215c9021cd24293800af920a4e002de2447006af00fbf057df1023f44d249c0053cd245270014f249c00f3cd245270014f245049c0053c527003cf24149c005bc92700b6f349141270014f149c00f3c905270016f240a4e002fe48a093800a7805270041f249149c0053c00bbc050bcd245270014f24293800af9205270017f245049c0053c05270040f245049c0053c0149c010bc9000e7245149c0053c485270015f0058f01b2f349149c0053c90a4e002be48149c005fc900527001af2400527001cf240014093800af801cf922824e0029e000003bf24000000037e48a093800a780000000091e48a37144704805270019f0055f0270f349141270014f149c00f3c905270016f245049c0053c0a4e007fe48a093800a7805270041f245049c0053c0149c010bc914127001 <<< 17728) +
      0x4f000a4e008be48a093800a78000281270015f0065f2400000018f245049c0053c000000087e48000000001178a000000000000000e7c50000000000000001df89141270014f140ee01200b7005ef0418f349149c0053c9141270014f0a4e007be48149c005fc900527001af245049c0053c00a4e0087e4800293800f7920002824e0029e0075e48a093800a780005024e002be00c9e4800000019f240000000020f2400000000004fe48000000000002df1400000000000001af8122824e0029e28049c005fc0024001ee00fde07c7e48a293800a78a149c0057c50293800bf8a0149c0067c500293800df8a00b7140039c500000053c50000002be28000000b78a00000017f1400000006bc500000000043e280000000000059e28000000000000035f000048a093800a78a049c0057c501270016f0000000000a00000000023f00ddf03a1f24501270016f14024e002fe28024e0031e280093800d78a00093800e78a00049c0077c5000049c0083c0000000000000000000000000000000071bcd249270014f245149c0053c50a4e002be4938032f9228a4e0029e28293800b78a0293800c792293800a7805679228a4e0029e28149c005fc503b8a043920a4e002de0155e48a293800a78a0a4e002de281dc5012e2802dc480a4e0031e0189e48a293800a78a149c0057c505270016f140ee280538240149c006bc036fc9141270014f1419c5021c012001ce00ebe48a01270017f000048000000039e00e1e48a024e002de28049c005fc000000a0000000001278055786922824e0029e293801e7920a4e002de480a293800a780197922824e0029e014293800af802e7922824e0029e0000075e48a093800a7800000010fc900000000004be1a485270015f24149c005bc900a4e0033e480293800d78a000f702404810e003fe020de0661e11fbe3b57eaa2693800a7a2692149c0057c927003df349249c0053c00bbc0267d1349270014f349149c0053c90a4e002be4938032f9a485270015f240a4e002fe4802824e0029e0069e48a093800a78a149c0057c015fc0437cd245049c0053c50a4e002be00afe68a149c0057c927003df00c2f029ef44d249c0053cd24293800af924e007be692149c0057c90149c0063c900a4e0033e48a4e0029e0161e692149c0057c905270016f240a4e002fe480293800d79200b724000000af922824e0029e0a149c0057c0167c057fcd245270014f24149c005bc90293800bf9200a4e0035e48018e4800738a00000000e78a000000003de481dc0563cd245149c0053c00bbc9141270014f00063e481dcd24293800af9205270017f12238035f808ff82aafa26924e0029e692293800a7920a4e002de493803379a485270015f24149c005bc90149c0063c9270093f349149c0053c90a4e002be48149c005fc90149c0063c9005b92001ce48a093800a78527003df0130f3490a4e002be48149c005fc900a4e0033e480149c006fc90031c90000002be2800000031e28000000039e480a15c006fc060bcd245270014f24149c005bc90149c0063c900293800df9200638a001ce280000029e2800000031e280000000d784805380bff92285270015f14149c005bc503b8a0438a025c5005b8009141270014f0000001ff808479a48a093800a78a4e0079e48a093800a7828293800b7802d7922824e0029e0001a792281270015f000037f245049c0053c00000040f249149c0053c90a4e002be48149c005fc9012e120ce0157e04d5e12ade692493800a792285724293800af8020792288e28571205270017f0053f2451b8a238a0ce120149c0067c019bc9142b8a07702400a4e0037e00bbe48a093800a78a024e002de28024e0031e2810e009000e700b9f245024e002be28093800b78a0024e0035e001200000057c02ebc9141270014f14093800af8a01270017f140093800cf8000005000000001ef00f6f245049c0053c501270016f0000000000000000012fe0d245270014f24149c005bc90293800bf920149c0067c900293800df9200149c0077c90000002be480000005fc900000001af240000000020f1400000000000abc5000000000000b3c048a238a0ce00122824e0029e0000075e0101e05bbe1031e89a693800a79a48a293800a78a149c0057c9270065f349270014f00a7f349249c0053c9145270014f14293800af92293800a7803ff9228a4e0029e28293800b7890a4e002be0105e692293800a792149c0057c9270065f01d0f349249c0053c9145270014f249c00f3c914293800af8a15c90a4e002be00d3e48a293800a78a15c240a4e002fe00d9e48a37024087002df34905270016f240ee4809724470068f0238f349249c0053c9146e485270015f003ef245149c0053c240a4e002fe00b7e48a093800a78a049c0057c09012e00e1e48a093800a7802400c7004df245024e002be00000040f349149c0053c90a4e002be480a4e0031e4805392001ce2419c031bc0c0bcd245270014f245049c0053c293801ef922824e0029e0527003ff240149c006bc9141270014f002938021f922824e0029e000a23802479200000017f24000000037e48000000000000069e048a37142b8a077000480000015f006df02daf44d249270014f002ef349149c0053c90a293800a78017f9228a4e0029e493801e78060f9a48a093800a78a4e0079e4814293800af80197922824e0029e00033f245149c0053c511c485270015f0068f015ff3490a4e002be48a093800a78293801f7922824e0029e014470043f24016e4800000019f2450a4e002be090670044f0174f3490a4e002be48293800b7920293800c79200527001bf2400293800ef92001ce2800000019f14000000037e0245049c0053c00048000000b78032f80ecfa26924e0029e692293800a792149c0057c9270065f3490a4e002be48149c005fc9021c90a293800a78017f8058f9a485270015f240a4e002fe48097090670083f2450a4e002be285700480000015f0070f349249c0053c9145270014f12149c0057c0163c9146e00063c9005b9a485270015f2419c4824470019f006ff0160f03fbf0a14f1545f2fe5f6a52f)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGpmp : Upper 100000000 5000000000 3 4 4 2 52586228986 :=
  checkTree dataG11 (by decide +kernel)

theorem stepGpm : Upper 100000000 5000000000 3 4 1 1 227410491145 :=
  join (i := 1) (d := 3) (s := 4) (c := 1) (a := 52586228986) (b := 174824262159) (by decide) stepGpmp stepGpmm

def dataG12 : ℕ :=
  0x42eb2c93800a780177bacaaa93800a7b2a93800a7802b7bacaa4e0029ecb2aa2893800a78017780247803178052780947bacaaa93800a780177b2aa2893800a780177aa8a24e0029eaa24e0029e00ade0165ecaa8a24e0029e005deaa26924e0029e69a493800a78017780387a2692493800a79a493800a7802b7a26924e0029e693801e78060780af7aa89a693800a7a2693800a7802b7a269a4e0029e692493800a79228a4e0029e493801e79a493800a780537a26924e0029e69a4e0029e00ade02a5eaa2693800a7a26924e0029e69a4e0029e00ade89a693800a79a4924e0029e693801e7a2692493800a78017780247806d780c3781b87829f7b2aaa4e0029eaa2893800a7aa893800a7802b7b289a693800a7a2693800a7802b7aa692493800a79a4e0079e692493800a792285270015f249c00f7cd249c0053c029fd1349270014f349249c0053c00bbc01c3c0657d544d270014f44d245270014f249c00f3cd249270014f349270014f0056f00c0f44d349c0053cd249270014f349270014f0056f44d249c0053cd349270014f002ef0070f011cf0232f045ff655451270014f002ef55134d270014f002ef44d249270014f002ef349249c0053cd249c0053c015bc02cbd134d270014f349145270014f249c00f3cd249c0053c01fbd1349270014f349249c0053cd249c0053c015bc0263c05b3c0a3bd9551270014f451349c0053d1349270014f349270014f0056f44d249270014f002ef349249c0053cd249270014f002ef0070f00ccf0178f551349249c0053c00bbd1349270014f349249c0053c00bbc01c3c0333d544d249c0053cd249270014f002ef0070f44d249270014f002ef34d249c0053cd249270014f349270014f0056f0098f00f4f0192f028cf045af0758f0c77f12ebf

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepGpp : Upper 100000000 5000000000 1 1 1 2 104723 :=
  checkTree dataG12 (by decide +kernel)

theorem stepGp : Upper 100000000 5000000000 1 1 1 1 227410595868 :=
  join (i := 1) (d := 1) (s := 1) (c := 1) (a := 104723) (b := 227410491145) (by decide) stepGpp stepGpm

theorem stepG : Upper 100000000 5000000000 1 1 1 0 24936992772510 :=
  join (i := 0) (d := 1) (s := 1) (c := 1) (a := 227410595868) (b := 24709582176642) (by decide) stepGp stepGm

end Density

/-! ## Cutoffs from five billion to a trillion -/

namespace Density


def dataH1 : ℕ :=
  0x349149c0053c90a4e002be48149c005fc900a4e0033e480149c006fc900149c0073c9000a4e003be4800149c007fc9000149c0083c900005270022f2400005270024f2400002938012f92000005270027f24000005270028f2400000149c00abc90000002938015f920000002938016792000000149c00b7c90000000527002ef2400000002938018f9200000000293801a792000000000293801c7920000000000a4e0075e48000000000149c00efc900000000000a4e007be4800000000000a4e0081e480000000000029380217920000000000002938022792000000000000149c0117c900000000000005270046f240000000000000a4e008fe480000000000000a4e0091e480000000000000293802579200000000000000527004bf2400000000000000149c013bc90000000000000002938027f92000000000000000293802879200000000000000005270053f240000000000000000293802af9200000000000000000293802c792000000000000000000a4e00b5e4800000000000000000149c016fc90000000000000000000a4e00bbe48000000000000000000149c017fc90000000000000000000149c0183c9000000000000000000005270062f2400000000000000000000149c019bc90000000000000000000002938033f92000000000000000000000149c01a7c900000000000000000000002938035f920000000000000000000000149c01b7c5000000000000000000000002938037f8a00000000000000000000000293803878a000000000000000000000000a4e00e5e28000000000000000000000000a4e00e9e28000000000000000000000000293803b78a0000000000000000000000000149c01e7c500000000000000000000000000149c01f3c5000000000000000000000000000a4e00fbe2800000000000000000000000000149c01ffc5000000000000000000000000000149c0203c50000000000000000000000000000a4e0103e280000000000000000000000000000a4e0109e280000000000000000000000000000293804378a000000000000000000000000000005270087f14000000000000000000000000000005270088f14000000000000000000000000000002938044f8a000000000000000000000000000000293804678a000000000000000000000000000000149c0237c50000000000000000000000000000000527008ef0000000000000000000000000000000000000000000

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmmmm : Upper 5000000000 1000000000000 256 511 1 0 368504678374 :=
  checkTree dataH1 (by decide +kernel)

def dataH2 : ℕ :=
  0x1a48a4e0029e48293800b7920293800c7920149c0067c900527001af2400a4e0037e4800527001df2400149c007bc9000149c0083c90000a4e0043e48000149c008fc900000a4e004be48000029380137920000029380147920000002938016792000000149c00b7c90000000527002ef2400000005270030f2400000002938018f9200000000a4e0065e48000000005270035f240000000005270038f24000000000293801cf920000000000a4e0075e480000000000527003df24000000000005270040f24000000000002938020f92000000000000a4e0085e4800000000000149c010fc900000000000005270046f2400000000000005270048f2400000000000002938024f9200000000000000527004bf2400000000000000149c013bc90000000000000000a4e00a3e48000000000000000149c014fc9000000000000000000a4e00b3e4800000000000000000293802d79200000000000000000005049c0053c01e7c90000000000000000000000abe4800000000000000000000015fc900000000000000000000000173c90000000000000000000000005ef2400000000000000000000000018bc9000000000000000000000000001a3c90000000000000000000000000006af24000000000000000000000000000d7e480000000000000000000000000003779200000000000000000000000000000e5e48000000000000000000000000000003b7920000000000000000000000000000001e7c9000000000000000000000000000000007ef240000000000000000000000000000000080f24000000000000000000000000000000000088f240000000000000000000000000000000000117e4800000000000000000000000000000000000121e4800000000000000000000000000000000000004b7920000000000000000000000000000000000000009bf240000000000000000000000000000000000000000052f9200000000000000000000000000000000000000000005679200000000000000000000000000000000000000000000165e480000000000000000000000000000000000000000000000179e480000000000000000000000000000000000000000000000000c5f24000000000000000000000000000000000000000000000000000068f920000000000000000000000000000000000000000000000000000001b5e480000000000000000000000000000000000000000000000000000000038fc9000000000000000000000000000000000000000000000000000000000073f80000000000000000

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmmmp : Upper 5000000000 1000000000000 128 255 255 1 326249320082 :=
  checkTree dataH2 (by decide +kernel)

theorem stepHmmmmmmm : Upper 5000000000 1000000000000 128 255 1 0 694753998456 :=
  join (i := 0) (d := 128) (s := 255) (c := 1) (a := 326249320082) (b := 368504678374) (by decide) stepHmmmmmmmp stepHmmmmmmmm

def dataH3 : ℕ :=
  0xd245049c0053c527003cf245024e002be28093800b78a4e00cfe48a093800a78a024e002de0a4e00d1e48a049c0057c50093800bf8149c01afc9141270014f14049c005bc028a4e0029e010be48a049c0057c50093800bf80285270015f0089f245049c0053c5024e002be28049c005fc00a05270017f00b4f245049c0053c5024e002be000a0149c0067c023bc9141270014f14024e002fe00000cbe48a093800a78a024e002de0000019fc914049c005bc00000083e48a093800a78a01270017f0000001afc9141270014f14049c005bc0000001b3c9141270014f14049c005bc50049c0063c00000004df92281270015f14024e002fe28024e0031e0000000050792281270015f14049c005bc50093800bf800000000507922824e0029e28093800b78a01270017f1401270018f000000000667922824e0029e28049c005fc50049c0063c000000000297c914093800af8a0093800c780000000000fbe48a093800a78a024e002de000000000007df245049c0053c501270016f14024e002fe000000000002abc914049c005bc50093800bf8a0093800c78000000000002c3c914024e002fe28024e0031e00000000000008af245024e002be28024e0031e000000000000022bc914093800af8a0093800c78000000000000011be48a093800a78a024e002de28049c005fc00000000000000171e48a093800a78a024e002de28049c005fc0000000000000005d7922824e0029e28093800b78000000000000000093f245049c0053c50093800bf80000000000000000004ef92281270015f14024e002fe0000000000000000000002a7c914049c005bc000000000000000000000082f245024e002be28093800b7800000000000000000000000b0f245049c0053c5024e002be0000000000000000000000002cbc914049c005bc000000000000000000000000000133e48a049c0057c000000000000000000000000000009df245024e002be28049c005fc00000000000000000000000000000001a7e48a049c0057c501270016f0000000000000000000000000000000000001c9e48a093800a78a024e002de0000000000000000000000000000000000000001e1e48a093800a78a049c0057c501270016f00000000000000000000000000000000000000000000004cfc9141270014f14093800af800000000000000000000000000000000000000000000000000000004c3c90000000000000000000000000000000000000000000000000000000000001e3e00000000

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmmp : Upper 5000000000 1000000000000 64 127 127 1 619748233429 :=
  checkTree dataH3 (by decide +kernel)

theorem stepHmmmmmm : Upper 5000000000 1000000000000 64 127 1 0 1314502231885 :=
  join (i := 0) (d := 64) (s := 127) (c := 1) (a := 619748233429) (b := 694753998456) (by decide) stepHmmmmmmp stepHmmmmmmm

def dataH4 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpm : Upper 5000000000 1000000000000 96 252 63 1 520833343334 :=
  checkTree dataH4 (by decide +kernel)

def dataH5 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppm : Upper 5000000000 1000000000000 160 378 63 2 208333346667 :=
  checkTree dataH5 (by decide +kernel)

def dataH6 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppm : Upper 5000000000 1000000000000 224 504 63 3 119047637715 :=
  checkTree dataH6 (by decide +kernel)

def dataH7 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppm : Upper 5000000000 1000000000000 352 756 63 4 64935095221 :=
  checkTree dataH7 (by decide +kernel)

def dataH8 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppm : Upper 5000000000 1000000000000 416 882 63 5 49950100340 :=
  checkTree dataH8 (by decide +kernel)

def dataH9 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppm : Upper 5000000000 1000000000000 544 1134 63 6 35258963724 :=
  checkTree dataH9 (by decide +kernel)

def dataH10 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppm : Upper 5000000000 1000000000000 608 1260 63 7 29691884265 :=
  checkTree dataH10 (by decide +kernel)

def dataH11 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppm : Upper 5000000000 1000000000000 736 1512 63 8 23237390591 :=
  checkTree dataH11 (by decide +kernel)

def dataH12 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppm : Upper 5000000000 1000000000000 928 1890 63 9 17628903760 :=
  checkTree dataH12 (by decide +kernel)

def dataH13 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppm : Upper 5000000000 1000000000000 992 2016 63 10 15923833309 :=
  checkTree dataH13 (by decide +kernel)

def dataH14 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppm : Upper 5000000000 1000000000000 1184 2394 63 11 12913281654 :=
  checkTree dataH14 (by decide +kernel)

def dataH15 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppm : Upper 5000000000 1000000000000 1312 2646 63 12 11342389197 :=
  checkTree dataH15 (by decide +kernel)

def dataH16 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppm : Upper 5000000000 1000000000000 1376 2772 63 13 10558493509 :=
  checkTree dataH16 (by decide +kernel)

def dataH17 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppppm : Upper 5000000000 1000000000000 1504 3024 63 14 9450626013 :=
  checkTree dataH17 (by decide +kernel)

def dataH18 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppm : Upper 5000000000 1000000000000 1696 3402 63 15 8233897452 :=
  checkTree dataH18 (by decide +kernel)

def dataH19 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppppppm : Upper 5000000000 1000000000000 1888 3780 63 16 7319182673 :=
  checkTree dataH19 (by decide +kernel)

def dataH20 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppppm : Upper 5000000000 1000000000000 1952 3906 63 17 7075876609 :=
  checkTree dataH20 (by decide +kernel)

def dataH21 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppppppppm : Upper 5000000000 1000000000000 2144 4284 63 18 6458506015 :=
  checkTree dataH21 (by decide +kernel)

def dataH22 : ℕ :=
  0x122824e0029e281270015f14024e002fe2801270019f140024e0037e2800127001df1400049c007bc5000049c0083c5000024e0043e0000000000000000000000000000000000000000

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppppppm : Upper 5000000000 1000000000000 2272 4536 63 19 3261842839 :=
  checkTree dataH22 (by decide +kernel)

def dataH23 : ℕ :=
  0x48a093800a78a0093800c78a0024e0035e280049c006fc5000049c0083c5000024e0043e28000049c008fc50000049c0093c00000000000000000000000000000000

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppppppppppm : Upper 5000000000 1000000000000 2336 4662 63 20 2876246476 :=
  checkTree dataH23 (by decide +kernel)

def dataH24 : ℕ :=
  0x48a293800a78a149c0057c50293800bf8a0149c0067c500293800df8a00293800e78a000527001ff140005270020f140002938010f8a0000293801278a0000149c0097c5000005270026f1400000a4e004fe2800000a4e0051e28000005270029f14000000a4e0057e280000000041e280000000021f0000000000000000000000090000000000000000000000000006af

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppppppppm : Upper 5000000000 1000000000000 2528 5040 63 21 2210153971 :=
  checkTree dataH24 (by decide +kernel)

def dataH25 : ℕ :=
  0x9145270014f14149c005bc50293800bf8a0149c0067c500293800df8a00149c0077c5000527001ef140005270020f140002938010f8a00005270023f1400002938012f8a00000a4e004de280000149c009fc5000000a4e0053e2800000149c00afc5000000149c00b3c50000000a4e005be00000000000000000000004800000000000000000000055f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppppppppppppm : Upper 5000000000 1000000000000 2656 5292 63 22 2019797298 :=
  checkTree dataH25 (by decide +kernel)

def dataH26 : ℕ :=
  0x692293800a7920a4e002de480a4e0031e4805270019f240149c006bc900149c0073c9000a4e003be4800149c007fc9000149c0083c900005270022f240000a4e0047e4800005270025f240000149c009bc900000149c00a3c9000000a4e0053e480000029380157920000002938016792000000149c00b7c0000000000000000000480000000000000000045f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppppppppppm : Upper 5000000000 1000000000000 2848 5670 63 23 1726746786 :=
  checkTree dataH26 (by decide +kernel)

def dataH27 : ℕ :=
  0x1a485270015f240a4e002fe480a4e0031e480293800d79200293800e792000a4e003de48000a4e0041e480005270021f24000149c008bc900000a4e004be480000149c009fc9000000a4e0053e4800000293801579200000029380167920000000527002ff2400000002938018f9200000000a4e0065e00000000000000120000000000000037f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmppppppppppppppppppppppppm : Upper 5000000000 1000000000000 3104 6174 63 24 1346420226 :=
  checkTree dataH27 (by decide +kernel)

def dataH28 : ℕ :=
  0x692149c0057c905270016f240a4e002fe480a4e0031e480149c006fc900149c0073c9000a4e003be4800293800f792000527001ff240002938010f9200005270023f2400005270024f2400002938012f92000005270027f24000002938014f92000000a4e0055e4800000029380177920000000527002ff2400000002938018f9200000000293801a780000000000004800000000000031f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppppppppppppm : Upper 5000000000 1000000000000 3232 6426 63 25 1164361955 :=
  checkTree dataH28 (by decide +kernel)

def dataH29 : ℕ :=
  0x11349270014f349149c0053c90a4e002be4938032f9a48a4e0029e485270015f240a4e002fe493804879a485270015f24149c005bc900a4e0033e480293800d7924e0185e692149c0057c90293800bf920149c0067c900527001af2400527001cf249c03cfcd245270014f24293800af9205270017f240293800cf9200527001bf2400293800ef92000527001ff249c0543cd245270014f24149c005bc90149c0063c900527001af2400527001cf2400149c007bc9000293800ff9200029380107924e0313e692293800a792149c0057c905270016f2405270018f2400a4e0037e4800a4e0039e4800527001df24000a4e003fe48000a4e0041e480005270021f24000149c008bc927021df349149c0053c90293800bf920293800c7920149c0067c900527001af2400527001cf2400293800ef92000a4e003de48000a4e0041e48000149c008fc90000149c0093c9000005270026f24000005270028f249c0a6bcd24293800af9205270017f2405270018f240293800cf9200527001bf2400527001cf2400293800ef92000a4e003de480005270021f240000a4e0047e4800005270025f240000149c009bc900000149c00a3c9000000149c00b3c92702def349149c0053c90a4e002be48293800b79205270017f2405270018f240149c006bc900293800df9200293800e792000a4e003de48000a4e0041e48000149c008fc90000149c0093c900000a4e004be480000293801379200000149c00a7c90000000a4e005be48000000149c00bfc927037cf349149c0053c90a4e002be48293800b79205270017f2405270018f240149c006bc900293800df9200293800e792000527001ff240002938010f9200005270023f2400005270024f2400002938012f9200000a4e004de48000005270029f24000000149c00bbc900000002938017f920000000149c00c7c92703c4f3490a4e002be48293800b79205270017f2405270018f240293800cf9200527001bf2400149c007bc9000149c0083c90000a4e0043e4800029380117920000293801279200000a4e004de480000149c009fc900000149c00a3c90000000a4e005be4800000005270031f2400000000a4e0067e48000000000051e24149c005bc0febcd245270014f24293800af920a4e002de48149c005fc900a4e0033e480293800d79200293800e792000527001ff240005270020f240002938010f9200005270023f2400002938012f9200000a4e004de480000149c009fc9000000527002af240000002938016f9200000000a4e0065e4800000000a4e0069e48000000000029f090293800bf8217f9a48a4e0029e48293800b79205270017f240293800cf9200527001bf2400293800ef92000a4e003de4800149c007fc90000a4e0043e48000149c008fc90000149c0093c9000002938013f9200000149c00a7c9000000527002af24000000527002cf2400000005270030f24000000000028f24000000000014f81200a4e0035e07fde69205270017f240293800cf9200a4e0035e480149c006fc900149c0073c9000a4e003be4800149c007fc90000a4e0043e48000293801179200000a4e004de480000149c009fc9000000a4e0053e4800000149c00afc9000000149c00b3c90000000527002ef240000000149c00cbc9000000000002af00900293800df81f379a485270015f2405270018f240293800cf9200a4e0035e4800a4e0039e4800527001df24000a4e003fe48000a4e0041e4800029380117920000149c0097c9000002938013f92000002938014792000000527002bf24000000527002cf24000000149c00bbc90000000149c00c3c900000000149c00d3c00900149c0073c0fa7cd245270014f24293800af920a4e002de48149c005fc900a4e0033e480149c006fc900149c0073c9000a4e003be48000a4e0041e480005270021f240000a4e0047e4800005270025f2400000a4e004fe48000002938015792000000527002bf24000000149c00bbc900000002938017f920000000149c00c7c9000000002938019f920000000000055e002400149c007bc1213cd24293800af920a4e002de48149c005fc900a4e0033e480149c006fc9000527001ef24000a4e003fe480005270021f24000149c008bc90000149c0093c9000005270026f24000005270028f2400000149c00abc90000000a4e005be48000000149c00bfc900000000a4e0063e480000000293801979200000000293801a792000000000a4e006de0009000293800ff823df9a48293800b79205270017f2405270018f240293800cf9200149c0077c9000293800ff920002938010792000149c0087c900002938011f920000149c0097c9000002938013f9200000149c00a7c90000002938015f920000000a4e005de480000000a4e0061e4800000005270031f24000000005270034f2400000000293801af92000000000293801c78001200029380107824879a48a4e0029e485270015f240a4e002fe4805270019f2400a4e0037e4800a4e0039e4800527001df24000a4e003fe4800029380117920000293801279200000a4e004de4800000a4e0051e48000005270029f24000000a4e0057e48000000a4e0059e48000000149c00bfc9000000005270032f2400000000149c00dbc9000000000293801bf80000900000a4e004be08f5e692293800a792149c0057c905270016f2405270018f240293800cf9200293800e79200149c0077c9000293800ff92000293801079200005270023f240000149c009bc9000002938013f9200000149c00a7c9000000527002af24000000527002cf24000000149c00bbc900000000a4e0063e4800000000a4e0069e4800000000149c00dfc00001200000a4e004de08e1e692293800a792149c0057c90293800bf920293800c79200a4e0035e4800a4e0039e4800293800f79200029380107920000a4e0045e48000149c008fc90000149c0093c900000149c00a3c9000000527002af24000000527002cf24000000149c00bbc90000000149c00c3c9000000005270032f24000000005270034f240000000005270038f0000009000000a4e0053e0909e692149c0057c90293800bf920149c0067c900527001af2400a4e0037e4800527001df24000a4e003fe48000a4e0041e48000149c008fc900000a4e004be4800002938013792000005270027f24000000527002cf24000000149c00bbc90000000149c00c3c9000000002938019f9200000000149c00d7c90000000005270036f240000000005270038f00000024000000a4e0057e0949e692293800a7920a4e002de48149c005fc900527001af2400527001cf2400293800ef92000527001ff240002938010f9200005270023f2400002938012f9200000a4e004de4800000a4e0051e48000005270029f24000000a4e0057e48000000527002df240000000a4e005fe480000000293801979200000000149c00d7c90000000005270036f24000000000a4e006fe000000002400000000009bc137fcd245270014f24149c005bc90293800bf9200a4e0035e480149c006fc9000a4e003be4800293800f792000527001ff240002938010f9200005270023f2400002938012f9200000a4e004de4800000a4e0051e4800000293801579200000029380167920000000a4e005de480000000a4e0061e4800000005270031f240000000149c00cbc9000000000a4e006be4800000000293801b78000000000900000000000a3c1453cd245270014f24293800af9205270017f2405270018f240293800cf9200527001bf2400527001cf2400293800ef92000527001ff240002938010f9200005270023f2400002938012f9200000a4e004de4800000a4e0051e48000005270029f24000000527002cf240000002938016f920000000a4e005de480000000a4e0061e480000000293801979200000000293801a79200000000149c00d7c00000000009000000000000b3c14f3cd245270014f24293800af9205270017f240293800cf9200a4e0035e4800a4e0039e4800527001df2400149c007bc9000149c0083c900005270022f240000a4e0047e480000a4e0049e4800005270025f240000149c009bc9000000a4e0053e4800000293801579200000029380167920000000a4e005de4800000005270031f2400000000a4e0067e4800000000a4e0069e00000000000120000000000002ff04fef

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmmpppppppppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 26 6201715850 :=
  checkTree dataH29 (by decide +kernel)

theorem stepHmmmmmppppppppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 25 7366077805 :=
  join (i := 25) (d := 32) (s := 63) (c := 63) (a := 6201715850) (b := 1164361955) (by decide) stepHmmmmmpppppppppppppppppppppppppp stepHmmmmmpppppppppppppppppppppppppm

theorem stepHmmmmmpppppppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 24 8712498031 :=
  join (i := 24) (d := 32) (s := 63) (c := 63) (a := 7366077805) (b := 1346420226) (by decide) stepHmmmmmppppppppppppppppppppppppp stepHmmmmmppppppppppppppppppppppppm

theorem stepHmmmmmppppppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 23 10439244817 :=
  join (i := 23) (d := 32) (s := 63) (c := 63) (a := 8712498031) (b := 1726746786) (by decide) stepHmmmmmpppppppppppppppppppppppp stepHmmmmmpppppppppppppppppppppppm

theorem stepHmmmmmpppppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 22 12459042115 :=
  join (i := 22) (d := 32) (s := 63) (c := 63) (a := 10439244817) (b := 2019797298) (by decide) stepHmmmmmppppppppppppppppppppppp stepHmmmmmppppppppppppppppppppppm

theorem stepHmmmmmppppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 21 14669196086 :=
  join (i := 21) (d := 32) (s := 63) (c := 63) (a := 12459042115) (b := 2210153971) (by decide) stepHmmmmmpppppppppppppppppppppp stepHmmmmmpppppppppppppppppppppm

theorem stepHmmmmmpppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 20 17545442562 :=
  join (i := 20) (d := 32) (s := 63) (c := 63) (a := 14669196086) (b := 2876246476) (by decide) stepHmmmmmppppppppppppppppppppp stepHmmmmmppppppppppppppppppppm

theorem stepHmmmmmppppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 19 20807285401 :=
  join (i := 19) (d := 32) (s := 63) (c := 63) (a := 17545442562) (b := 3261842839) (by decide) stepHmmmmmpppppppppppppppppppp stepHmmmmmpppppppppppppppppppm

theorem stepHmmmmmpppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 18 27265791416 :=
  join (i := 18) (d := 32) (s := 63) (c := 63) (a := 20807285401) (b := 6458506015) (by decide) stepHmmmmmppppppppppppppppppp stepHmmmmmppppppppppppppppppm

theorem stepHmmmmmppppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 17 34341668025 :=
  join (i := 17) (d := 32) (s := 63) (c := 63) (a := 27265791416) (b := 7075876609) (by decide) stepHmmmmmpppppppppppppppppp stepHmmmmmpppppppppppppppppm

theorem stepHmmmmmpppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 16 41660850698 :=
  join (i := 16) (d := 32) (s := 63) (c := 63) (a := 34341668025) (b := 7319182673) (by decide) stepHmmmmmppppppppppppppppp stepHmmmmmppppppppppppppppm

theorem stepHmmmmmppppppppppppppp : Upper 5000000000 1000000000000 32 63 63 15 49894748150 :=
  join (i := 15) (d := 32) (s := 63) (c := 63) (a := 41660850698) (b := 8233897452) (by decide) stepHmmmmmpppppppppppppppp stepHmmmmmpppppppppppppppm

theorem stepHmmmmmpppppppppppppp : Upper 5000000000 1000000000000 32 63 63 14 59345374163 :=
  join (i := 14) (d := 32) (s := 63) (c := 63) (a := 49894748150) (b := 9450626013) (by decide) stepHmmmmmppppppppppppppp stepHmmmmmppppppppppppppm

theorem stepHmmmmmppppppppppppp : Upper 5000000000 1000000000000 32 63 63 13 69903867672 :=
  join (i := 13) (d := 32) (s := 63) (c := 63) (a := 59345374163) (b := 10558493509) (by decide) stepHmmmmmpppppppppppppp stepHmmmmmpppppppppppppm

theorem stepHmmmmmpppppppppppp : Upper 5000000000 1000000000000 32 63 63 12 81246256869 :=
  join (i := 12) (d := 32) (s := 63) (c := 63) (a := 69903867672) (b := 11342389197) (by decide) stepHmmmmmppppppppppppp stepHmmmmmppppppppppppm

theorem stepHmmmmmppppppppppp : Upper 5000000000 1000000000000 32 63 63 11 94159538523 :=
  join (i := 11) (d := 32) (s := 63) (c := 63) (a := 81246256869) (b := 12913281654) (by decide) stepHmmmmmpppppppppppp stepHmmmmmpppppppppppm

theorem stepHmmmmmpppppppppp : Upper 5000000000 1000000000000 32 63 63 10 110083371832 :=
  join (i := 10) (d := 32) (s := 63) (c := 63) (a := 94159538523) (b := 15923833309) (by decide) stepHmmmmmppppppppppp stepHmmmmmppppppppppm

theorem stepHmmmmmppppppppp : Upper 5000000000 1000000000000 32 63 63 9 127712275592 :=
  join (i := 9) (d := 32) (s := 63) (c := 63) (a := 110083371832) (b := 17628903760) (by decide) stepHmmmmmpppppppppp stepHmmmmmpppppppppm

theorem stepHmmmmmpppppppp : Upper 5000000000 1000000000000 32 63 63 8 150949666183 :=
  join (i := 8) (d := 32) (s := 63) (c := 63) (a := 127712275592) (b := 23237390591) (by decide) stepHmmmmmppppppppp stepHmmmmmppppppppm

theorem stepHmmmmmppppppp : Upper 5000000000 1000000000000 32 63 63 7 180641550448 :=
  join (i := 7) (d := 32) (s := 63) (c := 63) (a := 150949666183) (b := 29691884265) (by decide) stepHmmmmmpppppppp stepHmmmmmpppppppm

theorem stepHmmmmmpppppp : Upper 5000000000 1000000000000 32 63 63 6 215900514172 :=
  join (i := 6) (d := 32) (s := 63) (c := 63) (a := 180641550448) (b := 35258963724) (by decide) stepHmmmmmppppppp stepHmmmmmppppppm

theorem stepHmmmmmppppp : Upper 5000000000 1000000000000 32 63 63 5 265850614512 :=
  join (i := 5) (d := 32) (s := 63) (c := 63) (a := 215900514172) (b := 49950100340) (by decide) stepHmmmmmpppppp stepHmmmmmpppppm

theorem stepHmmmmmpppp : Upper 5000000000 1000000000000 32 63 63 4 330785709733 :=
  join (i := 4) (d := 32) (s := 63) (c := 63) (a := 265850614512) (b := 64935095221) (by decide) stepHmmmmmppppp stepHmmmmmppppm

theorem stepHmmmmmppp : Upper 5000000000 1000000000000 32 63 63 3 449833347448 :=
  join (i := 3) (d := 32) (s := 63) (c := 63) (a := 330785709733) (b := 119047637715) (by decide) stepHmmmmmpppp stepHmmmmmpppm

theorem stepHmmmmmpp : Upper 5000000000 1000000000000 32 63 63 2 658166694115 :=
  join (i := 2) (d := 32) (s := 63) (c := 63) (a := 449833347448) (b := 208333346667) (by decide) stepHmmmmmppp stepHmmmmmppm

theorem stepHmmmmmp : Upper 5000000000 1000000000000 32 63 63 1 1179000037449 :=
  join (i := 1) (d := 32) (s := 63) (c := 63) (a := 658166694115) (b := 520833343334) (by decide) stepHmmmmmpp stepHmmmmmpm

theorem stepHmmmmm : Upper 5000000000 1000000000000 32 63 1 0 2493502269334 :=
  join (i := 0) (d := 32) (s := 63) (c := 1) (a := 1179000037449) (b := 1314502231885) (by decide) stepHmmmmmp stepHmmmmmm

def dataH30 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpm : Upper 5000000000 1000000000000 48 124 31 1 1041666676667 :=
  checkTree dataH30 (by decide +kernel)

def dataH31 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppm : Upper 5000000000 1000000000000 80 186 31 2 416666680001 :=
  checkTree dataH31 (by decide +kernel)

def dataH32 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpppm : Upper 5000000000 1000000000000 112 248 31 3 238095256762 :=
  checkTree dataH32 (by decide +kernel)

def dataH33 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppm : Upper 5000000000 1000000000000 176 372 31 4 129870160156 :=
  checkTree dataH33 (by decide +kernel)

def dataH34 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpppppm : Upper 5000000000 1000000000000 208 434 31 5 99900150290 :=
  checkTree dataH34 (by decide +kernel)

def dataH35 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppppm : Upper 5000000000 1000000000000 272 558 31 6 70517822512 :=
  checkTree dataH35 (by decide +kernel)

def dataH36 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpppppppm : Upper 5000000000 1000000000000 304 620 31 7 59383554824 :=
  checkTree dataH36 (by decide +kernel)

def dataH37 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppppppm : Upper 5000000000 1000000000000 368 744 31 8 46474350159 :=
  checkTree dataH37 (by decide +kernel)

def dataH38 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpppppppppm : Upper 5000000000 1000000000000 464 930 31 9 35256942052 :=
  checkTree dataH38 (by decide +kernel)

def dataH39 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppppppppm : Upper 5000000000 1000000000000 496 992 31 10 31845912412 :=
  checkTree dataH39 (by decide +kernel)

def dataH40 : ℕ :=
  0x1a48a4e0029e48293800b7920293800c79200a4e0035e480149c006fc9000a4e003be4800149c007fc90000a4e0043e48000149c008fc900000a4e004be480000293801379200000149c00a7c90000002938015f92000000149c00b7c900000002938017f920000000149c00c7c900000000149c00d3c90000000005270036f24000000000a4e006fe48000000000a4e0071e48000000000293801d7920000000000293801e79200000000000a4e007de4800000000000a4e0081e48000000000005270041f240000000000005270044f24000000000000149c011bc900000000000000527004af24000000000000002938026f92000000000000000527004ff240000000000000000044f240000000000000000011bc9000000000000000000093e480000000000000000000277920000000000000000000028792000000000000000000000157c9000000000000000000000005af2400000000000000000000000b7e48000000000000000000000005df240000000000000000000000000c7e48000000000000000000000000019fc90000000000000000000000000000039f9200000000000000000000000000000077f240000000000000000000000000000001ebc9000000000000000000000000000000003ff9200000000000000000000000000000000000237c90000000000000000000000000000000000000009af24000000000000000000000000000000000000000050f9200000000000000000000000000000000000000000297c90000000000000000000000000000000000000000000057f9200000000000000000000000000000000000000000000016de48000000000000000000000000000000000000000000000000189e480000000000000000000000000000000000000000000000000000035fc0000000000245049c0053c50093800bf800000000000000000000a4f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpppppppppppm : Upper 5000000000 1000000000000 592 1178 31 11 10806279400 :=
  checkTree dataH40 (by decide +kernel)

def dataH41 : ℕ :=
  0x692293800a792149c0057c90293800bf920149c0067c900527001af2400527001cf2400293800ef92000a4e003de4800149c007fc900005270022f2400005270024f24000005270028f24000002938014f92000000527002bf24000000527002cf2400000002938018f92000000005270033f2400000000293801af920000000005270037f24000000000149c00ebc90000000000293801df920000000000149c00f7c9000000000000019f9200000000000000d7c90000000000000003af240000000000000003cf24000000000000000040f240000000000000000087e480000000000000000023792000000000000000000127c9000000000000000000000153c90000000000000000000000002ff920000000000000000000000000c5e48000000000000000000000000033792000000000000000000000000000d5e480000000000000000000000000000001efc900000000000000000000000000000000203c9000000000000000000000000000000000000243c90000000000000000000000000000000000000000051f920000000000000000000000000000000000000000000002d7c900000000000000000000000000000000000000000000000000000353c900000000000000000000000000000000000000000000000000000000000000000106f0000009145270014f14149c005bc50293800bf8a0293800c7800000000000000e2f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppppppppppm : Upper 5000000000 1000000000000 656 1302 31 12 7079520654 :=
  checkTree dataH41 (by decide +kernel)

def dataH42 : ℕ :=
  0xd245270014f24149c005bc900a4e0033e480293800d79200293800e79200149c0077c9000149c0083c900005270022f2400005270024f2400002938012f92000005270027f24000005270028f24000000a4e0057e48000000527002df24000000149c00bbc9000000005270032f24000000005270034f24000000000a4e006fe480000000005270039f24000000000000bbc9000000000000063e4800000000000001b7920000000000000001e7920000000000000000f7c90000000000000000103c90000000000000000021f920000000000000000000137c900000000000000000000143c90000000000000000000000163c90000000000000000000000002ff9200000000000000000000000000cde4800000000000000000000000000001cfc900000000000000000000000000000000203c9000000000000000000000000000000000086f240000000000000000000000000000000000000000000058f92000000000000000000000000000000000000000000000000bff240000000000000000000000000000000000000000000000000000000000000f4f00001228a4e0029e285270015f14149c005bc00000000000000b3f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmpppppppppppppm : Upper 5000000000 1000000000000 688 1364 31 13 5634307972 :=
  checkTree dataH42 (by decide +kernel)

def dataH43 : ℕ :=
  0x1a485270015f240a4e002fe480a4e0031e4805270019f2400a4e0037e4800a4e0039e4800527001df2400149c007bc90000a4e0043e48000149c008fc90000149c0093c9000005270026f24000005270028f24000000527002cf24000000149c00bbc90000000149c00c3c900000000a4e0063e48000000000029f240000000000057e480000000000017792000000000000065e48000000000000035f24000000000000000ebc90000000000000000103c90000000000000000042f2400000000000000000004cf240000000000000000000050f24000000000000000000000005cf24000000000000000000000000032f9200000000000000000000000000000000000000135e480000000000000000000000000000000000000000000000b9f2400000000000000000000000000000000000000000000000000033bc900000000000000000000000000000000000000000000000000000000000000000000089f8003490a4e002be48293800b79205270017f0000000000000b0f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppppppppppppm : Upper 5000000000 1000000000000 752 1488 31 14 3900506168 :=
  checkTree dataH43 (by decide +kernel)

def dataH44 : ℕ :=
  0x44d349c0053cd249270014f349c00f3cd24493800af9209270017f349c01a3cd24249c005bc90493800bf920493800c79a4e012be692493800a79228a4e0029e493801e79228a4e0029e124e007de48a293800a78249c00ffc90124e0033e48a293800a7800035f34493800af80e179a4924e0029e489270015f245149c0053c249c00fbc90249c0063c9145270014f012293800a7802df9228a4e0029e0000d7c90031cd245270014f0927003ef01f7f349249c0053c9145270014f124e007be48249c005fc90249c0063c9145270014f012293800a7802df92014e48018e48a293800a78000039f349149c0053c124e007fe0427e69228a4e0029e493801e79228a4e0029e249c00f7c9145270014f0493801ff9228a4e0029e04938020792025c9145270014f000036f245149c0053c000038f240039c90007b9a0249c0067c096fcd249270014f245149c0053c927003cf245149c0053c493801ef9228a4e0029e0927003ff245149c0053c09270040f245149c0053c0001af9228a4e0029e00006de48a293800a78000071e4800739228a4e0029e000003bf245149c0053c000001ef9a48a4e0029e0124e0085e06cbe692493800a792249c0057c909270016f2409149c0053c00cbc9145270014f0000d3c9145270014f00006be4802dc9001ae48003dc9145270014f000000f3c9145270014f0000007be48a293800a78000001f79a48a4e0029e0049380227817779a48a293800a7924e0079e48493800b79228a4e0029e0927003ff240872404b9228a4e0029e00006de48a293800a780000dfc9145270014f000003af245149c0053c0000077e48a293800a780000079e48000000b79200000017f2451b800000028f3490a4e002be0024293800af8030f81c279a4924e0029e48a293800a78927003df245149c0053c245270014f0058f240ee48a293800a7800069e48a293800a7800035f245149c0053c00006fe4800d724001ee480000029e48a3700000049e48a093800a7800000081e48a093800a780000002179200000000e79200000000087cd245270014f24293800af800240a4e002fe011be083de692493800a79228a4e0029e493801e792124e002de48a293800a78001979228a4e0029e00033f2404b9228a4e0029e00006de48a293800a78000071e48a293800a78000039f240000014f240000002fe48a093800a7800000081e480000000d7922824e0029e000000043f245049c0053c000000022f92000000000127922824e0029e00000000000a5e692293800a792149c0057c0000065f04c9f349249c0053c9145270014f12293800a7802bf9228a4e0029e000c7c903b9228a4e0029e0001a79228dc000077c9146e00001ef24006b922824e0029e000003bf245049c0053c0000007fe4800000019f24000000037e48a093800a7800000002379200000000087c9141270014f00000000025f922824e0029e0000000000053f245049c0053c0000000000002cf92000000000000001c79a485270015f24149c005bc000001a7c14fbcd245149c0053c9149c0053c015bc9145270014f000c3c90672451b80006bc9012e4802dc90031c90007b922824e0029e000000f7c9000000063c90000000073c9141270014f000000008be480000000021f245049c0053c0000000012bc9141270014f00000000009be48000000000002df24000000000000034f245049c0053c00000000000000064f245049c0053c00000000000000000003af9a48a4e0029e48293800b78000000d5e0aabe69228a4e0029e005de48a093800a780031f245049c0053c000cbc9021c9141270014f000036f245049c0053c00006fe48a093800a7800001d792000000a7922824e0029e000000f7c90000000bf922824e0029e0000000117c900000000083c900000000022f2400000000009bc9141270014f0000000000143c9141270014f0000000000029f92000000000000033f245049c0053c00000000000000019bc9141270014f0000000000000000001c3c90000000000000000000000002ff920000000000000000000000000000dde6920a4e002de000000045f06c9f349149c0053c9141270014f149c00f3c9141270014f0293801ff922824e0029e02938020792025c900a7245049c0053c00006fe4800d7245049c0053c00000ebc900000053c9141270014f000000103c9141270014f000000042f245049c0053c000000044f24000000003fe48a093800a78000000000277922824e0029e00000000000a5e48a093800a7800000000000a9e4800000000000061e48a093800a7800000000000016fc900000000000000073e48a093800a78000000000000000000e1e4800000000000000000000015fc90000000000000000000000000000dbe480000000000000000000000000000000000000000149e4800000000000000000000000000000000000000000000000000199e3490a4e002be0000000024f847af9a48a4e0029e48a093800a78a4e0079e48a093800a78527003df240a4e002fe48a093800a780a4e0081e48a093800a7800069e480539200b724006b92000000a7922824e0029e0000007de48a093800a7800000081e4800000006fc9000000003be48a093800a780000000091e48a093800a780000000012fc90000000000015f920000000000005de48a093800a7800000000000059f2400000000000000dbc9141270014f000000000000000c3e48000000000000000081e480000000000000000000029792000000000000000000000000000d5e480000000000000000000000000000000020fc900000000000000000000000000000000000000000000000000000000383c1a48a4e0029e485270015f24149c005bc000000004e7847479a48a4e0029e485270015f24149c005bc900a4e0033e480149c006fc900149c0073c9000527001ef24000a4e003fe48a093800a780005149c0053c018fc900000016f245049c0053c00000040f245049c0053c000000087e48a093800a78000000045f245049c0053c000000008fe4800000000117922824e0029e000000000267922824e0029e0000000000287920000000000055e48000000000000bfc900000000000000d3c900000000000000000113c9000000000000000000025f92000000000000000000009de4800000000000000000000015fc90000000000000000000000002ff920000000000000000000000000001b7c90000000000000000000000000000000000000000143e4800000000000000000000000000000000000000000000000000000000000000000042fc0349149c0053c905270016f240a4e002fe0000000000a4f0a3ff

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmmppppppppppppppp : Upper 5000000000 1000000000000 16 31 31 15 6525839360 :=
  checkTree dataH44 (by decide +kernel)

theorem stepHmmmmpppppppppppppp : Upper 5000000000 1000000000000 16 31 31 14 10426345528 :=
  join (i := 14) (d := 16) (s := 31) (c := 31) (a := 6525839360) (b := 3900506168) (by decide) stepHmmmmppppppppppppppp stepHmmmmppppppppppppppm

theorem stepHmmmmppppppppppppp : Upper 5000000000 1000000000000 16 31 31 13 16060653500 :=
  join (i := 13) (d := 16) (s := 31) (c := 31) (a := 10426345528) (b := 5634307972) (by decide) stepHmmmmpppppppppppppp stepHmmmmpppppppppppppm

theorem stepHmmmmpppppppppppp : Upper 5000000000 1000000000000 16 31 31 12 23140174154 :=
  join (i := 12) (d := 16) (s := 31) (c := 31) (a := 16060653500) (b := 7079520654) (by decide) stepHmmmmppppppppppppp stepHmmmmppppppppppppm

theorem stepHmmmmppppppppppp : Upper 5000000000 1000000000000 16 31 31 11 33946453554 :=
  join (i := 11) (d := 16) (s := 31) (c := 31) (a := 23140174154) (b := 10806279400) (by decide) stepHmmmmpppppppppppp stepHmmmmpppppppppppm

theorem stepHmmmmpppppppppp : Upper 5000000000 1000000000000 16 31 31 10 65792365966 :=
  join (i := 10) (d := 16) (s := 31) (c := 31) (a := 33946453554) (b := 31845912412) (by decide) stepHmmmmppppppppppp stepHmmmmppppppppppm

theorem stepHmmmmppppppppp : Upper 5000000000 1000000000000 16 31 31 9 101049308018 :=
  join (i := 9) (d := 16) (s := 31) (c := 31) (a := 65792365966) (b := 35256942052) (by decide) stepHmmmmpppppppppp stepHmmmmpppppppppm

theorem stepHmmmmpppppppp : Upper 5000000000 1000000000000 16 31 31 8 147523658177 :=
  join (i := 8) (d := 16) (s := 31) (c := 31) (a := 101049308018) (b := 46474350159) (by decide) stepHmmmmppppppppp stepHmmmmppppppppm

theorem stepHmmmmppppppp : Upper 5000000000 1000000000000 16 31 31 7 206907213001 :=
  join (i := 7) (d := 16) (s := 31) (c := 31) (a := 147523658177) (b := 59383554824) (by decide) stepHmmmmpppppppp stepHmmmmpppppppm

theorem stepHmmmmpppppp : Upper 5000000000 1000000000000 16 31 31 6 277425035513 :=
  join (i := 6) (d := 16) (s := 31) (c := 31) (a := 206907213001) (b := 70517822512) (by decide) stepHmmmmppppppp stepHmmmmppppppm

theorem stepHmmmmppppp : Upper 5000000000 1000000000000 16 31 31 5 377325185803 :=
  join (i := 5) (d := 16) (s := 31) (c := 31) (a := 277425035513) (b := 99900150290) (by decide) stepHmmmmpppppp stepHmmmmpppppm

theorem stepHmmmmpppp : Upper 5000000000 1000000000000 16 31 31 4 507195345959 :=
  join (i := 4) (d := 16) (s := 31) (c := 31) (a := 377325185803) (b := 129870160156) (by decide) stepHmmmmppppp stepHmmmmppppm

theorem stepHmmmmppp : Upper 5000000000 1000000000000 16 31 31 3 745290602721 :=
  join (i := 3) (d := 16) (s := 31) (c := 31) (a := 507195345959) (b := 238095256762) (by decide) stepHmmmmpppp stepHmmmmpppm

theorem stepHmmmmpp : Upper 5000000000 1000000000000 16 31 31 2 1161957282722 :=
  join (i := 2) (d := 16) (s := 31) (c := 31) (a := 745290602721) (b := 416666680001) (by decide) stepHmmmmppp stepHmmmmppm

theorem stepHmmmmp : Upper 5000000000 1000000000000 16 31 31 1 2203623959389 :=
  join (i := 1) (d := 16) (s := 31) (c := 31) (a := 1161957282722) (b := 1041666676667) (by decide) stepHmmmmpp stepHmmmmpm

theorem stepHmmmm : Upper 5000000000 1000000000000 16 31 1 0 4697126228723 :=
  join (i := 0) (d := 16) (s := 31) (c := 1) (a := 2203623959389) (b := 2493502269334) (by decide) stepHmmmmp stepHmmmmm

def dataH45 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmpm : Upper 5000000000 1000000000000 24 60 15 1 2083333343334 :=
  checkTree dataH45 (by decide +kernel)

def dataH46 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmppm : Upper 5000000000 1000000000000 40 90 15 2 833333346667 :=
  checkTree dataH46 (by decide +kernel)

def dataH47 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmpppm : Upper 5000000000 1000000000000 56 120 15 3 476190494858 :=
  checkTree dataH47 (by decide +kernel)

def dataH48 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmppppm : Upper 5000000000 1000000000000 88 180 15 4 259740290026 :=
  checkTree dataH48 (by decide +kernel)

def dataH49 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmpppppm : Upper 5000000000 1000000000000 104 210 15 5 199800250190 :=
  checkTree dataH49 (by decide +kernel)

def dataH50 : ℕ :=
  0xd245270014f245049c0053c293801ef9205270017f2405270018f240149c006bc9141270014f002938021f9200149c0077c9141270014f0002938023f92000149c0087c900002938011f922824e0029e000029380267922824e0029e00000a4e009de48a093800a7800000a4e00a1e48a093800a78000000a4e00a9e4800000029380177922824e0029e00000005270057f245024e002be0000000293802cf92281270015f00000000149c0177c900000000014293800af8029f92281270015f0000000000a0a4e002de00fde48a093800a78a049c0057c000000000003f79200000000000018792281270015f0000000000000b5e48a093800a780000000000000b9e48a093800a78a049c0057c0000000000000111e48a093800a780000000000000018fc90000000000000000042f245049c0053c5024e002be0000000000000000094f2400000000000000000024f922824e0029e00000000000000000001d7c90000000000000000000027f9200000000000000000000053f245049c0053c0000000000000000000000084f245049c0053c0000000000000000000000000024bc9000000000000000000000000000037f92000000000000000000000000000001d7c90000000000000000000000000000000f3e4800000000000000000000000000000000000121e48a093800a7800000000000000000000000000000000000005f7920000000000000000000000000000000000000000002a7c90000000000000000000000000000000000000000000000005ff920000000000000000000000000000000000000000000000000000001b5e4800000000000000000000000000000000000000000000000000000000000000000109f00000001a48a4e0029e485270015f240a4e002fe4805270019f2400a4e0037e4800527001df2400149c007bc9000149c0083c900005270022f240000a4e0047e4800005270025f2400000a4e004fe4800000a4e0051e48000005270029f24000000a4e0057e48000000527002df24000000149c00bbc900000002938017f9200000002938018780000000000000000000000000245024e002be00000000000000000000000088f051bf

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmppppppm : Upper 5000000000 1000000000000 136 270 15 6 63740111327 :=
  checkTree dataH50 (by decide +kernel)

def dataH51 : ℕ :=
  0x692493800a79228a4e0029e493801e79228a4e0029e285270015f249c0197c9145270014f14149c005bc4938033f92285270015f14149c005bc249c01a7c914293800af8a0a4e002de0927006af245149c0053c50a4e002be28293800b78a05270017f0493805ef9228a4e0029e285270015f14149c005bc0493804a79228a4e0029e28293800b780249c01b7c9145270014f140a4e002fe004938037f92285270015f0009270047f2450293800bf800249c012bc9145270014f140a4e002fe0004938039f9228a4e0029e00012149c0057c0197c9145270014f14293800af8a05270017f0000480a4e0031e017be48a293800a78a149c0057c505270016f140a4e002fe000000bdf245149c0053c50a4e002be28293800b78a05270017f0000002fbc9145270014f14293800af8a05270017f000000096f245149c0053c505270016f140a4e002fe000000098f245149c0053c505270016f140a4e002fe280a4e0031e000000062f9228a4e0029e28293800b78a05270017f1405270018f000000018de48a149c0057c505270016f1405270018f000000004f79228a4e0029e285270015f1405270018f0000000013de48a293800a78a05270017f0000000003b79228a4e0029e28293800b78a0293800c7800000000145e48a149c0057c505270016f1405270018f0000000000a5f245149c0053c50a4e002be28293800b78a0293800c7800000000033bc9145270014f14293800af8a05270017f1405270018f00000000001a3e48a293800a78a0a4e002de28149c005fc50149c0063c000000000034fc9145270014f14149c005bc50671408700000000000293c914471419c5021c00000000000193c9141270014f14049c005bc50049c0063c0000000000000005df9228093800b78000000000000000006ff245024e002be28093800b780000000000000000009cf245049c0053c501270016f0000000000000000000028bc9141270014f00000000000000000000003ff92281270015f14024e002fe00000000000000000000000002e7c914049c005bc000000000000000000000000000000000000baf245024e002be000000000000000000000000000000000000000000000000000000000110f0000d245270014f24149c005bc90293800bf920293800c7920149c0067c900293800df9200293800e792000a4e003de4800149c007fc900005270022f2400005270024f2400002938012f9200000a4e004de48000005270029f240000002938016f920000000527002ff2400000005270030f240000000149c00cbc9000000000002af240000000000057e48000000000000bfc9000000000000032f24000000000000006fe480000000000000003df24000000000000000020f920000000000000000022792000000000000000000004ff240000000000000000000014bc0000009145270014f14293800af8000000000000086f0796f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmpppppppm : Upper 5000000000 1000000000000 152 300 15 7 38178444416 :=
  checkTree dataH51 (by decide +kernel)

def dataH52 : ℕ :=
  0x44d249c0053cd245270014f249c00f3cd245270014f24293800af924e00cbe692293800a7920a4e002de480a4e0031e493804979a485270015f240a4e002fe4805270019f2400a4e0037e493806279a48a4e0029e48149c005fc90149c0063c900527001af2400a4e0037e4800a4e0039e493809079a48a4e0029e485270015f2405270018f240293800cf9200a4e0035e4800a4e0039e124e023de692149c0057c905270016f2405270018f240293800cf9200a4e0035e4800a4e0039e09270121f349149c0053c90a4e002be48293800b79205270017f240293800cf9200a4e0035e480149c006fc049380a4f9a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900527001af2400527001cf00927014bf3490a4e002be48293800b79205270017f2405270018f240149c006bc900293800df80120a4e002de027fe692293800a792149c0057c905270016f240a4e002fe4805270019f2400527001cf00090293800bf809f79a48a4e0029e48293800b7920293800c79200527001bf2400527001cf2400293800ef8000900527001af014ff349149c0053c90a4e002be48293800b79205270017f240149c006bc900149c0073c9000a4e003be0000900293800df80bcf9a48a4e0029e48293800b7920293800c7920149c0067c900293800df9200149c0077c9000527001ef00002400293800ef80c279a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900527001af2400293800ef8000024000a4e003fe02fde692293800a7920a4e002de48149c005fc90149c0063c900527001af2400a4e0037e00000240005270020f0155f3490a4e002be48149c005fc90149c0063c900a4e0033e4800a4e0039e4800527001df000000480002938011780b0f9a48a4e0029e485270015f240a4e002fe4805270019f240149c006bc900293800df9200149c0077c00000009000000033e030de692293800a7920a4e002de48149c005fc900a4e0033e480149c006fc9000a4e003be0000000024000000007bc058fcd245270014f24293800af920a4e002de48149c005fc900a4e0033e480149c006fc900149c0073c9000a4e003be000000000480000000041e0383e692149c0057c905270016f240a4e002fe4805270019f240149c006bc9000a4e003be000000000004800000000009fc05dfcd245270014f24293800af920293800c7920149c0067c900293800df9200293800e78000000000001200000000000a7c05f3cd24149c005bc90293800bf920293800c79200527001bf2400527001cf00000000000000008ff9228a4e0029e28293800b78a05270017f1405270018f140149c006bc500149c0073c00000000000000000a679228a4e0029e285270015f140a4e002fe2805270019f140149c006bc0000000000000000011ff245049c0053c501270016f1401270018f140049c006bc00000000000000000000000043bc034905270016f240a4e002fe4805270019f240149c006bc9001ae48003dc90000002be48000000b792000000067c90000000073c9000000001ef2400000000012f920000000000147920000000000001879200000000000000d7c900000000000000003ef2400000000000000000000015bc9000000000000000000000000062f006920a4e002de0000000049f0464f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmppppppppm : Upper 5000000000 1000000000000 184 360 15 8 18667844638 :=
  checkTree dataH52 (by decide +kernel)

def dataH53 : ℕ :=
  0x89a48a4e0029e493801e79a48293800b79205270017f249c01a7cd245270014f24293800af920a4e002de48149c005fc900293800df924e01d3e692293800a792149c0057c905270016f240a4e002fe480149c006fc9000a4e003be493808d79a48a4e0029e485270015f240a4e002fe4805270019f2400527001cf2400149c007bc9000293800ff924e02a5e692293800a792149c0057c90149c0063c900a4e0033e4800a4e0039e4800293800f79200029380107920000a4e0045e49380c579a485270015f240a4e002fe480a4e0031e480293800d79200149c0077c9000293800ff92000149c0087c900002938011f9200002938012792293800a780f279a48a4e0029e485270015f240a4e002fe4805270019f2400a4e0037e4800a4e0039e48000a4e0041e48000149c008fc90000149c0093c120a4e002de03bde692293800a7920a4e002de48149c005fc900527001af2400a4e0037e4800527001df24000a4e003fe480000a4e0049e4800005270025f01204380e779a48a4e0029e48293800b7920293800c7920149c0067c900149c0073c9000a4e003be4800293800f792000149c0087c900000a4e004be00900a701cff349149c0053c905270016f2405270018f240293800cf9200527001bf2400527001cf240005270020f240002938010f9200005270023f2400005270024f001200638104f9a48a4e0029e48293800b79205270017f2405270018f2400a4e0037e4800527001df24000a4e003fe48000a4e0041e48000293801179200005270023f2400002938012f8004800d7023ff34905270016f240a4e002fe4805270019f2400a4e0037e4800a4e0039e4800527001df24000a4e003fe48000a4e0041e480000a4e0049e48000029380137800090007b810cf9a485270015f24149c005bc90293800bf920293800c79200a4e0035e480149c006fc9000527001ef240005270020f240000a4e0047e480000a4e0049e480000293801378000090000000bf812c79a48a4e0029e48293800b7920293800c79200a4e0035e480149c006fc9000527001ef240005270020f240002938010f9200005270023f2400002938012f80000120000000c7811679a485270015f24149c005bc90149c0063c900527001af2400a4e0037e4800a4e0039e4800149c007fc900002938011f92000029380127800000012000000003de0405e692149c0057c905270016f2405270018f240293800cf9200527001bf2400527001cf2400149c007bc9000293800ff9200029380107800000000012000000000027f020df349149c0053c90a4e002be48149c005fc900a4e0033e480293800d79200293800e79200149c0077c9000527001ef24000a4e003fe00000000000001200000000000001a78110f9a48a4e0029e48149c005fc90149c0063c900527001af2400a4e0037e4800a4e0039e00000000000000000240000000000000001ef80d47922824e0029e281270015f14024e002fe2810e280538a0063800000000000000000000113f1a4924e0029e489270015f24124e002fe481dc9021c9012e480539200b72400c7240039c900000053c9000000063c900000000df9200000000087c90000000000015f92000000000000001c7920000000000000000043f0d245270014f0000003ef030bf

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmpppppppppm : Upper 5000000000 1000000000000 232 450 15 9 6475162329 :=
  checkTree dataH53 (by decide +kernel)

def dataH54 : ℕ :=
  ((0x2a89a4e0029e89a48a4e0029e493801e79a4e00c9e89a493800a79a485270015f249c00f7cd245270014f24293800af9205270017f249270014f00aaf349124e002be693801ef80c77a2692293800a7924e0079e692293800a7920a4e002de493803379a485270015f24149c005bc906724493800af804a79a48a4e0029e485270015f24149c005bc903b92025c909270016f00d3f349249c0053c9124e002be48249c005fcd249c0053c02abc0c77d1349270014f349149c0053c927003cf3490a4e002be48293800b792493800a78040f9a485270015f24149c005bc903b92249c0057c0257cd245270014f24293800af9205270017f2404b92014e48493800b7806bf9a485270015f240a4e002fe4805270019f24016e4800d7240039c903b807279a4924e0029e48493800b79209270017f2408734493800af806078239fa26924e0029e692293800a792149c0057c9270065f349149c0053c905270016f2405270018f249270014f00acf349149c0053c905270016f240293800cf9200b724493800af8062f9a485270015f2405270018f240149c006bc90031c9001ae48249c005fc0397cd24293800af920293800c79200527001bf2400527001cf2400c7240039c900000053c9021c04a3cd24293800af920a4e002de4805270019f2400a4e0037e4802dc9001ae48003dc900000016f240000000cf92025c05b3cd249270014f24249c005bc90493800bf920493800c792025c900a734249c005bc0413c1c37d1349270014f3490a4e002be493801ef9a485270015f2405270018f249c01a7cd24293800af9205270017f240149c006bc900149c0073c9124e002be01c3e692293800a7920a4e002de480a4e0031e480149c006fc900149c0073c90031c909270016f0125f349149c0053c90a4e002be48149c005fc900527001af2400a4e0037e4802dc9000e724001ee481dc04fbcd245270014f24293800af9205270017f2405270018f240293800cf9200a4e0035e4800a4e0039e4800d7240000014f240000005bc9000000033e4809701e6f3490a4e002be48293800b79205270017f2405270018f240293800cf9200527001bf2400293800ef92000f7240000005bc9000000063c900000000df8900a701f4f349149c0053c905270016f240a4e002fe4805270019f240149c006bc900149c0073c9000527001ef240000014f240000002fe480000000d7920000000077c1200638106f9a4924e0029e48493800b79209270017f2409270018f2408724029c9005b920035cd0249c0063c04d7c2fa3d1349149c0053c927003cf34905270016f2405270018f249c01abcd245270014f24293800af920a4e002de4805270019f2400a4e0037e4938075f9a485270015f240a4e002fe480a4e0031e480293800d79200527001bf2400c724493800af809279a485270015f24149c005bc90293800bf920149c0067c900527001af2400527001cf24006b92000000a7920ce02c5e692149c0057c905270016f240a4e002fe480a4e0031e4805270019f2400a4e0037e4800527001df24001ee48000000b79200000017f240ee0381e692293800a792149c0057c905270016f2405270018f240293800cf9200527001bf2400149c007bc90007b9200000057c9000000033e4800000006fc9000000001ef2404b811179a48a4e0029e48293800b79205270017f240293800cf9200a4e0035e4800a4e0039e4800293800f792000000a79200000017f24000000037e4800000001df0900a7020bf3490a4e002be480a4e0031e4805270019f240149c006bc9000a4e003be4800293800f792000293801079200005270023f2400000006bc9000000003be024006b8100f9a485270015f24149c005bc90149c0063c900527001af2400293800ef92000527001ff240005270020f240000a4e0047e480000a4e0049e480000000d792000000003de00480000015f024bf349249c0053c9124e002be48493800b7920493800c79204392025c90031c9001ae48003dc90000002be680970160f1092f44d249c0053cd245270014f24149c005bc9270066f349149c0053c90a4e002be480a4e0031e480293800d7924e017fe692293800a7920a4e002de48149c005fc900a4e0033e480293800d79200527001bf249c046fcd245270014f24149c005bc90293800bf920293800c7920149c0067c900293800df9200149c0077c90007b9215c05a3cd24293800af920a4e002de48149c005fc90149c0063c900a4e0033e480149c006fc9000527001ef24001ee48000000b7920ce032be692293800a792149c0057c905270016f240a4e002fe480a4e0031e480293800d79200149c0077c9000293800ff9200000057c9000000063c900000001af240ee0401e692149c0057c90293800bf920293800c79200a4e0035e4800a4e0039e4800527001df240005270020f240000005bc9000000063c90000000073c9000000000ff89012e0431e6920a4e002de480a4e0031e480293800d79200527001bf2400527001cf2400149c007bc90000a4e0043e480000005fc900000001af24000000003fe0900a701f5f349149c0053c905270016f240a4e002fe480293800d79200293800e79200149c0077c9000293800ff92000149c0087c900002938011f92000000067c9000000001ef240000000020f0120035c098bcd245270014f24293800af920293800c7920149c0067c900293800df9200293800e792000293801079200005270023f2400002938012f92000000035e4800000006fc9000000003be0024000000af8139f9a485270015f24149c005bc90149c0063c900527001af2400a4e0037e4800293800f792000527001ff24000149c008bc900002938011f9200000001bf24000000007bc000240000002fe049d <<< 16704) +
      0xe692493800a792249c0057c90493800bf920772404b9200b72400c7240039c900000053c900000016f240000002fe692293800a780001b780dd78aa2fa26924e0029e692149c0057c927003df349149c0053c905270016f240a4e002fe4938048f9a485270015f24149c005bc90293800bf920293800c7920149c0067c92700ebf349149c0053c90a4e002be48293800b79205270017f2405270018f240149c006bc900149c0073c9270144f349149c0053c90a4e002be48293800b7920293800c7920149c0067c900293800df92000a4e003de48000a4e0041e48dc05fbcd24293800af9205270017f2405270018f240293800cf9200527001bf2400293800ef9200029380107920000a4e0045e4800000031e485701baf34905270016f240a4e002fe480a4e0031e480149c006fc900149c0073c9000a4e003be48000a4e0041e480000005fc9000000033e2419c06dbcd245270014f2405270018f240293800cf9200a4e0035e480149c006fc9000a4e003be4800149c007fc900002938011f92000000067c900000000df84810e03e3e692293800a7920a4e002de48149c005fc900527001af2400527001cf2400293800ef92000527001ff240002938010f9200005270023f2400000006bc9000000001ef02404b811579a48a4e0029e485270015f24149c005bc90149c0063c900293800df92000a4e003de4800149c007fc90000a4e0043e4800029380117920000149c0097c9000000003be48000000007fc04802dc0997cd24293800af920a4e002de480a4e0031e480293800d79200527001bf2400293800ef92000149c0087c90000149c0093c9000005270026f2400000006bc90000000073c9000000001ef00240039c09b3cd24293800af9205270017f2405270018f240293800cf9200293800e79200149c0077c9000149c0083c90000a4e0043e48000149c008fc90000149c0093c9000000001ef0000900000016f0256f349149c0053c90a4e002be48293800b79205270017f240293800cf9200a4e0035e480149c006fc9000a4e003be4800149c007fc900005270022f2400002938012f9200000a4e004de48000005270029f00000480000000d78160f9a48a4e0029e48149c005fc900a4e0033e480293800d79200293800e792000527001ff240005270020f240002938010f9200005270023f2400002938012f92000005270027f0000004800000000f7813a79a4924e0029e489270015f2409270018f2408724029c9005b920035c90007b92000000a79200000057c900000016f24000000037e4800000000f79a48a4e0029e00001c7811078dee7a26924e0029e6920a4e002de493801f79a48a4e0029e48293800b7920293800c7924e0125e692293800a7920293800c7920149c0067c900527001af249c030fcd24293800af920293800c7920149c0067c900527001af2400527001cf249c03d3cd245270014f24293800af920293800c7920149c0067c900293800df9200149c0077c9000293800ff924e02a3e692293800a7920a4e002de48149c005fc900527001af2400527001cf2400293800ef92000527001ff240002938010f9200005270023f245270014f01d9f349149c0053c90a4e002be48149c005fc900a4e0033e4800a4e0039e4800293800f7920002938010792000149c0087c90000149c0093c900000a4e004be244701fcf34905270016f240a4e002fe4805270019f240149c006bc9000527001ef240005270020f24000149c008bc900002938011f920000149c0097c120ce03afe692149c0057c905270016f2405270018f240149c006bc900293800df9200149c0077c90000a4e0043e480000a4e0049e4800002938013792000000035e02404b810179a48a4e0029e48293800b79205270017f240293800cf9200a4e0035e4800a4e0039e4800149c007fc90000149c0093c900000a4e004be480000293801379200000001bf00900a70237f3490a4e002be48293800b7920293800c7920149c0067c900149c0073c9000a4e003be4800149c007fc90000a4e0043e4800005270025f2400000006bc004800d70204f3490a4e002be48293800b79205270017f240293800cf9200527001bf2400149c007bc9000293800ff92000149c0087c900005270022f2400005270024f2400000a4e004fe00048003dc092bcd245270014f24149c005bc90149c0063c900293800df9200293800e79200149c0077c9000293800ff9200029380107920000a4e0045e4800005270025f2400000a4e004fe00012000000a7812df9a48a4e0029e485270015f24149c005bc90149c0063c900a4e0033e4800a4e0039e4800293800f79200029380107920000a4e0045e48000149c008fc9000005270026f00000240000000cf812c79a485270015f24149c005bc90149c0063c900a4e0033e480149c006fc9000a4e003be4800293800f7920000a4e0045e480000a4e0049e4800005270025f00000001200000000107811e79a48293800b7920149c0067c900527001af2400a4e0037e4800a4e0039e4800527001df24000a4e003fe480005270021f24000149c008bc000000000120000000000147810e79a485270015f240a4e002fe480293800d79200527001bf2400527001cf2400149c007bc9000149c0083c000000000000900000000000017f80e0792285270015f14149c005bc50293800bf8a0149c0067c500293800df8a00293800e78a00149c0077c000000000000000000900000000000000000113c0787cd24493800af92124e002de48124e0031e4809724029c9005b920063920035c9000e7240000014f240000005bc900000000df9200000000045e48000000000029f2400000000000018f920000000000000000002479a48a4e0029e000003bf02f6f2357f)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmmpppppppppp : Upper 5000000000 1000000000000 8 15 15 10 5469027830 :=
  checkTree dataH54 (by decide +kernel)

theorem stepHmmmppppppppp : Upper 5000000000 1000000000000 8 15 15 9 11944190159 :=
  join (i := 9) (d := 8) (s := 15) (c := 15) (a := 5469027830) (b := 6475162329) (by decide) stepHmmmpppppppppp stepHmmmpppppppppm

theorem stepHmmmpppppppp : Upper 5000000000 1000000000000 8 15 15 8 30612034797 :=
  join (i := 8) (d := 8) (s := 15) (c := 15) (a := 11944190159) (b := 18667844638) (by decide) stepHmmmppppppppp stepHmmmppppppppm

theorem stepHmmmppppppp : Upper 5000000000 1000000000000 8 15 15 7 68790479213 :=
  join (i := 7) (d := 8) (s := 15) (c := 15) (a := 30612034797) (b := 38178444416) (by decide) stepHmmmpppppppp stepHmmmpppppppm

theorem stepHmmmpppppp : Upper 5000000000 1000000000000 8 15 15 6 132530590540 :=
  join (i := 6) (d := 8) (s := 15) (c := 15) (a := 68790479213) (b := 63740111327) (by decide) stepHmmmppppppp stepHmmmppppppm

theorem stepHmmmppppp : Upper 5000000000 1000000000000 8 15 15 5 332330840730 :=
  join (i := 5) (d := 8) (s := 15) (c := 15) (a := 132530590540) (b := 199800250190) (by decide) stepHmmmpppppp stepHmmmpppppm

theorem stepHmmmpppp : Upper 5000000000 1000000000000 8 15 15 4 592071130756 :=
  join (i := 4) (d := 8) (s := 15) (c := 15) (a := 332330840730) (b := 259740290026) (by decide) stepHmmmppppp stepHmmmppppm

theorem stepHmmmppp : Upper 5000000000 1000000000000 8 15 15 3 1068261625614 :=
  join (i := 3) (d := 8) (s := 15) (c := 15) (a := 592071130756) (b := 476190494858) (by decide) stepHmmmpppp stepHmmmpppm

theorem stepHmmmpp : Upper 5000000000 1000000000000 8 15 15 2 1901594972281 :=
  join (i := 2) (d := 8) (s := 15) (c := 15) (a := 1068261625614) (b := 833333346667) (by decide) stepHmmmppp stepHmmmppm

theorem stepHmmmp : Upper 5000000000 1000000000000 8 15 15 1 3984928315615 :=
  join (i := 1) (d := 8) (s := 15) (c := 15) (a := 1901594972281) (b := 2083333343334) (by decide) stepHmmmpp stepHmmmpm

theorem stepHmmm : Upper 5000000000 1000000000000 8 15 1 0 8682054544338 :=
  join (i := 0) (d := 8) (s := 15) (c := 1) (a := 3984928315615) (b := 4697126228723) (by decide) stepHmmmp stepHmmmm

def dataH55 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmpm : Upper 5000000000 1000000000000 12 28 7 1 4166666676667 :=
  checkTree dataH55 (by decide +kernel)

def dataH56 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmppm : Upper 5000000000 1000000000000 20 42 7 2 1666666680001 :=
  checkTree dataH56 (by decide +kernel)

def dataH57 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmpppm : Upper 5000000000 1000000000000 28 56 7 3 952380952381 :=
  checkTree dataH57 (by decide +kernel)

def dataH58 : ℕ :=
  0x11349270014f349149c0053c90a4e002be4938032f9a48a4e0029e48293800b79205270017f240293800cf924e017de692293800a792149c0057c90293800bf920293800c7920149c0067c900527001af249c045fcd245270014f24293800af920a4e002de48149c005fc90149c0063c900a4e0033e480149c006fc9000527001ef249c05d3cd245270014f24293800af920a4e002de48149c005fc900a4e0033e480149c006fc9000527001ef24000a4e003fe245270014f0196f349149c0053c90a4e002be48149c005fc90149c0063c900527001af2400a4e0037e4800293800f78242b80a8f9a485270015f240a4e002fe480a4e0031e480293800d79200293800e79200149c0077c9000149c0083c0903b80b079a48a4e0029e485270015f2405270018f240293800cf9200a4e0035e4800527001df2400149c007bc9000149c0083c024087018ff349149c0053c90293800bf920149c0067c900293800df9200293800e792000a4e003de4800149c007fc00900a70168f34905270016f240a4e002fe4805270019f240149c006bc9000527001ef24000a4e003fe00048018e027fe692149c0057c905270016f2405270018f240293800cf9200293800e79200149c0077c9000149c0083c0000900000016f0181f349149c0053c905270016f2405270018f2400a4e0037e4800a4e0039e4800527001df24000a4e003fe48000a4e0041e000004800000031e0377e692293800a792149c0057c905270016f240a4e002fe4805270019f240149c006bc900293800df9200149c0077c9000293800ff8000001200000000e780f179a48a4e0029e485270015f24149c005bc90149c0063c900a4e0033e480293800d79200149c0077c00000000240000000008bc0647c9145270014f14149c005bc50293800bf8a0293800c78a00a4e0035e0000000000000000023be48a293800a78a05270017f1405270018f140870000000000000000001b9e089a493800a79a249c0057cd09270016f340493800cf9a00927001bf3400927001cf3400c734006b9a000f734000000af920000000c79200000001bf245149c0053c000000044f245149c0053c000000011bc900000000083c900000000022f24000000000000000ebc9000000000000000000000153c0d24293800af920a4e002de480a4e0031e4809724029c9001ae001a00000017f00fef04c5f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmppppmm : Upper 5000000000 1000000000000 484 931 7 4 12593852295 :=
  checkTree dataH58 (by decide +kernel)

def dataH59 : ℕ :=
  0x2a89a493800a79a4e0079e89a249c0057cd09270016f349c019fd1349270014f34493800af9a124e002de68124e0031e693805dfa2689270015f34249c005bcd0493800bf9a0493800c79a0249c0067cd2700ebf44d249c0053cd124e002be68493800b79a09270017f3409270018f340493800cf9a00927001bf349270014f015cf44d249c0053cd124e002be68493800b79a09270017f3409270018f340493800cf9a48a4e0029e009270043f3400c734493800af80cefa26924e0029e689270015f34249c005bcd0249c0063cd0124e0033e680249c006fcd245270014f00245270014f005ef349149c0053c00001cf9a000f7349149c0053c90a4e002be249c019bc0977d1349270014f34249c005bcd0493800bf9a0493800c79a0124e0035e692293800a780493802179a48a4e0029e00245270014f005ff349149c0053c00001cf9a48a4e0029e000003bf349149c0053c000000fbcd245270014f0493801ff8173fa2689270015f34124e002fe68124e0031e6809270019f340249c006bcd245270014f00249c0113cd001ae692293800a7800000efcd0000002be492293800a78000000ffc9145270014f000000083e692149c0057c09270041f02c7f44d249c0053cd124e002be48124e0031e692293800a78124e0081e692293800a7809270041f349149c0053c0249c010bcd00249c0073cd245270014f0012293800a7802ff9a000f7245149c0053c000001ef9228a4e0029e0000003ff240000000cf9228a4e0029e000000085e48000000039e692293800a78048a4e0029e00b9e080fe89a493800a79a249c0057cd0249c0063cd245270014f0249c0103cd00927001af349149c0053c0124e0087e6800927001df349149c0053c00001cf92000000a7920000002de48a293800a78000000ffc9145270014f000000083e48a293800a780000002179228a4e0029e00000002279228a4e0029e000000008de692293800a780120a4e002de00c1e08a1e692493800a792249c0057c909270016f2409270018f240249c006bc9145270014f004938021f9228a4e0029e0048a4e0029e00bde48a293800a78000071e4800739228a4e0029e000003bf245149c0053c000001ef9200000017f245149c0053c00000040f24000000037e48a293800a78000000089e48a293800a78000000045f245149c0053c000000008fe48a293800a780000000049f3490a4e002be48293800b7800481dc01dbc152fcd24249c005bc90493800bf920493800c7920249c0067c90048a4e0029e006be48a293800a780000dfc9145270014f00000e3c9145270014f000003af245149c0053c0000077e48a293800a780000079e48a293800a78000001f79228a4e0029e0000002079228a4e0029e000000085e48000000039e4800000001df245149c0053c000000008fe48a093800a780000000012fc9141270014f000000000027f922824e0029e00000000000002e79a48a4e0029e485270015f24149c005bc000900a700a3f0622f349249c0053c9124e002be48493800b79209270017f245149c0053c09270040f245149c0053c048a4e0029e00b7e48a293800a780000dfc9145270014f00000e3c9145270014f0000073e48003dc9145270014f000000f3c9145270014f0000007be48a293800a7800000081e48a293800a7800000041f24000000037e48a093800a78000000011fc900000000043e4800000000025f240000000000005fe48a093800a7800000000000016fc900000000000000000023f9200000000000000000000000000000000083f3490a4e002be000048018e00afe0d7fe692493800a79228a4e0029e493801e79228a4e0029e124e007de48a293800a78249c00ffc9012293800a78019f9228a4e0029e0000d7c9145270014f00001bf920035c9145270014f000003af245149c0053c0000077e48a293800a780000079e48000000b79228a4e0029e00000020792000000035e48a093800a7800000002379200000000045e4800000000013792000000000002bf24000000000000006fe48a093800a78000000000000000c9e4800000000000000000000002d792000000000000000000000000000000000000000000000000000000007078d24149c005bc90293800bf8000000dbe0ec1e692493800a79228a4e0029e493801e79228a4e0029e001879228a4e0029e00065e48a293800a78000cfc9145270014f00006be48a293800a780001b792001ce480000029e480000015f2400000018f245049c0053c00000010bc90000000073c9141270014f00000000123c9141270014f00000000009be4800000000000afc9141270014f00000000000002df922824e0029e00000000000000bde48000000000000000041f24000000000000000000000016bc90000000000000000000000000000dbe0692149c0057c905270016f2405270018f000000026fc1b4fcd245270014f24293800af920a4e002de48149c005fc900a4e0033e480293800d79200527001bf2400293800ef9200028a4e0029e0075e480000015f2400000018f240000000cf9200000000e792000000003de480000000011792000000000097c9000000000000b3c9000000000000063e480000000000000cfc900000000000000073e4800000000000000079e48000000000000000010fc9000000000000000000000153c9000000000000000000000000000037f9200000000000000000000000000000000000237c00349149c0053c90293800bf800000000007cf06eef3490a4e002be48149c005fc90149c0063c900a4e0033e480149c006fc9000a4e003be4800149c007fc9000149c0083c900005270022f2400002938012f9200000293801479200000149c00a7c900000028a4e0029e008be480000000041e4800000000049e4800000000013792000000000027f240000000000016f920000000000001879200000000000000d7c9000000000000000e3c90000000000000000000133c900000000000000000000029f920000000000000000000000167c90000000000000000000000000066f2400000000000000000000000000036f9200000000000000000000000000000000407920000000000000000000000000000000000000000000000000006678000d24293800af920a4e002de00000000000010be11ffe692149c0057c90293800bf920293800c79200a4e0035e480149c006fc9000a4e003be4800293800f7920002938010792000149c0087c900002938011f92000029380127920000149c0097c900000149c00a3c9000000a4e0053e4800000149c00afc90000000527002ef2400000005270030f2400000002938018f92000000005270033f24000000005270034f2400000000149c00dbc9000000000149c00e3c90000000000293801df920000000000293801e7920000000000149c00f7c900000000000293801ff92000000000000a4e0085e48000000000000a4e0089e480000000000005270045f24000000000000149c011bc900000000000000a4e0093e480000000000000149c012fc9000000000000000a4e009be48000000000000000a4e00a1e4800000000000000005270055f2400000000000000000a4e00afe4800000000000000000149c016fc900000000000000000000143c900000000000000000000029f80000000000000000000009141270014f00000000000000000000000000000000000000061f862f78

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmppppmp : Upper 5000000000 1000000000000 44 84 84 5 102701632555 :=
  checkTree dataH59 (by decide +kernel)

theorem stepHmmppppm : Upper 5000000000 1000000000000 44 84 7 4 115295484850 :=
  join (i := 4) (d := 44) (s := 84) (c := 7) (a := 102701632555) (b := 12593852295) (by decide) stepHmmppppmp stepHmmppppmm

def dataH60 : ℕ :=
  0x226924e0029e692293800a7924e0079e692293800a7920a4e002de4924e0029e0101e692293800a792149c0057c90293800bf9207724124e002fe0181e692293800a7920a4e002de48149c005fc9021c9012e48124e0031e01b1e692293800a792149c0057c90293800bf920772404b92006392001ce4809700f1f349149c0053c90a4e002be48149c005fc9012e48053920035c90007b92000000a792000000067c9005b80a6f9a485270015f2405270018f240149c006bc90031c9001ae4800739200000057c9000000063c90000000073c4800d70173f3490a4e002be48149c005fc900527001af2400527001cf2400c724006b92000000a79200000017f2400000006bc12001ce030fe692293800a792149c0057c90293800bf920293800c7920149c0067c900527001af2400527001cf24006b92000000a7920000002de4800000019f0090000002be0401e692293800a7920a4e002de480a4e0031e480149c006fc900149c0073c9000527001ef24000a4e003fe4800029380117920000000c780012000000035e03c9e692293800a7920a4e002de48149c005fc900a4e0033e480149c006fc9000527001ef240002938010f920000a4e0045e480000a4e0049e48000029380137800024000000037e0459e692293800a792149c0057c90293800bf920149c0067c900527001af2400293800ef92000527001ff000000000024000000000002cf01a9f245024e002be28049c005fc0000000000000000000000000000000035bc89a493800a79a249c0057cd09270016f349149c0053c124e007fe692293800a78124e0081e692293800a78048a4e0029e00b9e692293800a780000dfcd245270014f0000073e692293800a7800000efcd245270014f0000001ff9a48a4e0029e00000002279a48a4e0029e00000000247922824e0029e00000000004ff0d246e4833920772404b806800d7006ef046df

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmpppppmm : Upper 5000000000 1000000000000 676 1281 7 5 4046694893 :=
  checkTree dataH60 (by decide +kernel)

def dataH61 : ℕ :=
  0x551349c0053d1349270014f349c00f3d1349270014f349149c0053c493801ef9a4e011be89a48a4e0029e493801e79a48a4e0029e249c00f7cd245270014f0927003ef349c041fd1349270014f349149c0053c927003cf349149c0053c493801ef9a09270017f349149c0053c09270040f349270014f0176f44d249c0053cd124e002be692293800a78493801f79a0493800c79a48a4e0029e0249c0107cd245270014f0048a4e0029e00bbe692293800a7924e0079e03d7e89a493800a79a48a4e0029e249c00f7cd245270014f0927003ef340493800cf9a48a4e0029e0124e0085e692293800a78012149c0057c017fcd245270014f24293800af8000062f3490a4e002be249c00fbc0a3fd1349270014f34493800af9a48a4e0029e0927003ff340493800cf9a48a4e0029e009149c0053c0177cd0012149c0057c00e3cd245270014f24293800af800905270016f008af3490a4e002be0000077e680000029e692293800a792149c0057c905270016f09270091f034ef44d249c0053cd245270014f249c00f3cd09270016f349149c0053c09270040f349149c0053c0249c010bcd245270014f004938021f9a48a4e0029e00485270015f005ff3490a4e002be0024149c005bc018bcd000e73490a4e002be000001ef9a485270015f0000003ff349149c0053c90a4e002be0000001abcd24293800af9205270017f2405270018f0488e0133e08f7e89a493800a79a48a4e0029e493801e79a48a4e0029e249c00f7cd0493800bf9a48a4e0029e0493802079a48a4e0029e0249c0107cd00493800df9a00485270015f0037f340024149c005bc00ebcd245270014f24293800af8000062f349149c0053c000003cf340000002fe692293800a792149c0057c00000069f349149c0053c90a4e002be000000036f9a48a4e0029e485270015f00000000073f349149c0053c90a4e002be48149c005fc90149c0063c900a4e0033e0481dc03cbc179fd1349149c0053c927003cf349149c0053c493801ef9a48a4e0029e124e007de692293800a78249c00ffcd245270014f0249c0103cd00927001af349149c0053c012293800a7802ef9a48a4e0029e0024293800af803079a48a4e0029e0000075e692293800a780000079e692149c0057c000001f79a485270015f000000107cd24293800af800000021f9a48a4e0029e0000000047f3490a4e002be00000000013bc900000000000a3cd245270014f24149c005bc90293800bf920293800c79200a4e0035e02408700f6f0652f44d249c0053cd124e002be692293800a78493801f79a48a4e0029e0927003ff340493800cf9a48a4e0029e0124e0085e68009149c0053c00dfcd245270014f00090a4e002be00c3e68003dcd00000016f349149c0053c0000007fe680000000d79a48a4e0029e000000008de680000000041e48a293800a780000000004df2400000000004fe48a293800a78a149c0057c00000000003d79228a4e0029e288e0000000000063f349149c0053c905270016f2405270018f001200b700a4f05ecf44d249c0053cd124e002be68493800b79a0493800c79a48a4e0029e0124e0085e680124e0039e68009149c0053c00dfcd000e7349149c0053c0000077e680000015f349149c0053c00000040f3400000006bc9245270014f000000008be48a293800a78000000011fc9145270014f00000000123c900000000022f245149c0053c00000000097e48a149c0057c0000000004df245149c0053c00000000009fe4800000000000001b79200000000000000000004bf245049c0053c0000000000000000000000010fe3490a4e002be48293800b79205270017f2405270018f240293800cf9200527001bf00024001ee0267e0f0fe89a48a4e0029e493801e79a48a4e0029e249c00f7cd0493800bf9a48a4e0029e0493802079a0124e0035e692293800a780249c010fc9245270014f0009149c0053c0183c9145270014f00024293800af8031f9228a4e0029e000001e79228a4e0029e000000f7c9145270014f0000003ef2400000018f245149c0053c00000010bc9145270014f000000008be48a293800a78000000023792000000001079200000000087c9145270014f0000000004af24511c00000000067e4800000000009fc900000000000000d3c9000000000000000000004ef2400000000000000000000000000000000107e48000000000000000000000000000000000000000000000000000001b1e1a485270015f24149c005bc90149c0063c900a4e0033e480149c006fc0001200000057c0467c258fcd245049c0053c527003cf245049c0053c0018f922824e0029e00065e4810e48a093800a780001b792006392000f7240000014f245049c0053c000001ef9200000017f24000000007bc9141270014f00000000123c9141270014f0000000004af245049c0053c00000000013bc9141270014f00000000000a3e480000000000059e48a093800a780000000000000b9e480000000000000000ffc9000000000000000000025f920000000000000000000000000c5e480000000000000000000000000000e1e480000000000000000000000000000000000000131e003490a4e002be48293800b79205270017f2405270018f240293800cf9200527001bf2400527001cf000000012000000003de0317e10f3e692293800a7920a4e002de48149c005fc900a4e0033e480293800d79200293800e792000a4e003de480005270021f24000149c008bc900002938011f920000149c0097c900000149c00a3c90000002938015f9200000029380167920000000a4e005de4800000005270031f240000000149c00cbc900000000149c00d3c9000000000149c00e3c90000000000527003af2400000000000018f92000000000000033f2400000000000001af92000000000000001c792000000000000000e7c90000000000000001df920000000000000000043f24000000000000000000026f920000000000000000000028792000000000000000000000157c90000000000000000000000163c90000000000000000000000000193c90000000000000000000000000033f9200000000000000000000000000001c7c900000000000000000000000000000000fbe48000000000000000000000000000000000111e480000000000000000000000000000000000000009df2400000000000000000000000000000000000000000000005cf92000000000000000000000000000000000000000000000000307c000000245149c0053c505270016f140ee2810e000000000000000002fbc385fc9145270014f14293800af8a0a4e002de2805270019f140149c006bc500293800df8a00293800e78a000527001ff140005270020f14000149c008bc500002938011f8a0000293801278a0000149c0097c5000002938013f8a00000149c00a7c50000002938015f8a000000149c00b7c500000002938017f8a0000000149c00c7c5000000005270032f1400000000a4e0067e2800000000149c00dfc5000000000149c00e3c5000000000000b3c50000000000005be28000000000001778a0000000000002ff1400000000000030f140000000000000cbc500000000000000d3c50000000000000036f14000000000000006fe280000000000000039f14000000000000000ebc50000000000000000f3c500000000000000007be280000000000000000ffc50000000000000000083e28000000000000000010fc000000000000000000000000000000000a4ef

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmpppppmp : Upper 5000000000 1000000000000 52 98 98 6 29472021891 :=
  checkTree dataH61 (by decide +kernel)

theorem stepHmmpppppm : Upper 5000000000 1000000000000 52 98 7 5 33518716784 :=
  join (i := 5) (d := 52) (s := 98) (c := 7) (a := 29472021891) (b := 4046694893) (by decide) stepHmmpppppmp stepHmmpppppmm

def dataH62 : ℕ :=
  ((0xcaa893800a7aa89a4e0029e89a693800a7a24e0079e00fdeaa26924e0029e69a4e0029e00ade89a493800a79a48a4e0029e4924e0029e00ade692493800a79a4e0079e01d1e89a693800a79a4924e0029e693801e7a2693800a78053781137aa89a4e0029e89a493800a79a693800a7802b7a26924e0029e692293800a792149c0057c9124e002be0101e692249c0057cd27003df0113f44d245270014f249c00f3cd24293800af920ce489270015f006af34905270016f2419c48493800b78036f9a4924e0029e489270015f24249c005bcd249c0053c02a7c084bd134d270014f349249c0053cd27003cf349249c0053c9124e002be6938032f9a489270015f24249c005bc90493800bf9a493800a780567a26924e0029e693801e78103f83007aa89a4e0029e89a48a4e0029e493801e79a693800a7803f7a2692293800a7924e0079e692293800a7920ce489270015f0069f349249c0053c9124e002be6938032f80a67a26924e0029e692149c0057c9249c0053c015fcd245270014f24149c005bc489270015f0082f3490a4e002be48293800b7848493800b78042f9a4924e0029e489270015f2419cd124e002be0125e04dde89a485270015f249c00f7cd245270014f24293800af9205270017f249270014f00aaf3490a4e002be48293800b784857006cf349149c0053c905270016f02419c01bbcd245270014f24149c005bc90149c0063c0481dc0273cd249270014f24493800af920ce481dc9012e68249c005fc02f3c0e5fd134d270014f349249c0053cd27003cf349124e002be48493800b79a4e00cfe692493800a792249c0057c909270016f2419cd124e002be0179e692493800a792249c0057c9067240872404b9a09270017f00bdf44d124e002be68249c005fcd249c0053c020bc0cc3c2e47d544d270014f44d249c0053cd349c0053c015bd13490a4e002be493801ef9a48a4e0029e485270015f240a4e002fe4924e0029e0155e692493800a79a493800a7802b780bffa26924e0029e692293800a792149c0057c9270065f3490a4e002be48293800b789249c0053c020bcd245270014f24149c005bc12238035f9a4924e0029e485734493800af80347811c7a26924e0029e692293800a7924e0079e692149c0057c905270016f249c019fcd245270014f240a4e002fe12493800a78041f9a48a4e0029e48293800b781215c01b7cd245270014f24293800af920a4e002de02419c0263cd249270014f2447242b920ce68493800b78045f81ae7a26924e0029e692293800a7924e0079e692149c0057c90293800bf924e00d1e692293800a792149c0057c905270016f09270091f3490a4e002be48293800b7812238036f9a485270015f24149c005bc0242b803879a48a4e0029e485270015f240a4e002fe480a4e0031e01207700c7f349149c0053c90a4e002be48149c005fc004809700a0f349124e002be4833920772408724029cd03b8048f826c7a26924e0029e692293800a792149c0057c905270016f249c023fcd245270014f24293800af920a4e002de249c0243cd24293800af920a4e002de0927006af3490a4e002be48293800b780911c01bbcd24293800af920a4e002de480a4e0031e0120ce013be692293800a792149c0057c90293800bf8012043804f79a48a4e0029e48149c005fc0012025c01e7cd245270014f24293800af920a4e002de480a4e0031e00009000e700d6f349249c0053c90ae4833920772404b92014e4800739a025c02fbc1887d134d270014f349249c0053cd27003cf349124e002be48249c005fcd249c0053c020bcd24493800af9209270017f240ee689270015f0096f349249c0053c909270016f2419c903b92025cd0493800bf805ef9a4924e0029e489270015f24249c005bc903b9204392014e48018e681dc03a7cd249270014f24493800af920ce481dc9012e4802dc90031c90007b9a025c03c3d1349270014f34493800af9a09270017f3409149c0053c00cbcd012e692293800a780061e0243e0b8be31c3eaa2693800a7a26924e0029e692293800a7924e0079e69380467a26924e0029e692293800a792149c0057c9270065f3490a4e002be124e007fe692493800a780177809e7a26924e0029e692293800a7924e0079e692149c0057c493801f79a48a4e0029e485270015f24149c005bc249c0247cd24293800af920a4e002de048dc01b3cd244734493800af801ff81247a26924e0029e692293800a7920a4e002de493803379a48a4e0029e48293800b789270067f349149c0053c90a4e002be09270068f349149c0053c905270016f240a4e002fe0488e012fe692293800a792149c0057c90293800bf8048570099f34911c90ae68493800b78028f81ae7a26924e0029e692293800a792149c0057c9270065f349149c0053c90a4e002be249c019bcd24293800af920a4e002de124e00d3e692293800a7920a4e002de48149c005fc12293800a7805779a48a4e0029e48293800b79205270017f01223804c79a48a4e0029e485270015f240a4e002fe00903b804e79a485270015f240a4e002fe00240870077f3491b922392077240873409270018f0078f04d3f44d245270014f249c00f3cd24293800af920a4e002de4938033f9a48a4e0029e485270015f09270067f3490a4e002be48293800b79205270017f09270094f3490a4e002be48293800b7812293800a78042f9a48a4e0029e48293800b7804857006ff349149c0053c905270016f00120770074f3490a4e002be48293800b79205270017f000480538052f9a48a4e0029e485270015f24149c005bc90293800bf80009005b806879a48293800b79205270017f0000003679a488e4857240ee480539200b7240039cd012e012de0cbfe89a48a4e0029e493801e79a48a4e0029e48293800b7924e00cde692293800a7920a4e002de249c019fcd24293800af920a4e002de124e00d3e692293800a7920a4e002de048a4e0029e0109e692149c0057c024293800af802f79a485270015f002419c0127cd245270014f24293800af9205270017f0004809700a2f349149c0053c90a4e002be48293800b780009005b8052f9a485270015f240a4e002fe000000d5e692293800a7920a4e002de48149c005fc0000004b79a485270015f24149c005bc000000000ede6923724472419c9012e4802dc9001ae48003dc6802dc02bfc1c4fd1349149c0053c927003cf349149c0053c90a4e002be249c019bcd245270014f0249c0103cd245270014f24293800af80927006af349149c0053c90a4e002be48293800b78048a4e0029e015fe692293800a792149c0057c905270016f00485270015f00b1f349149c0053c90a4e002be00240a4e002fe0117e692293800a7920a4e002de000900a4e0033e0121e692149c0057c000003d <<< 19712) +
      0xf349149c0053c90a4e002be48293800b780000048f9a48a4e0029e48293800b780000001b7cd245270014f24149c005bc0000000072f349149c0053c0000000004cf349149c0053c90a4e002be000000000007cf245149c0053c50a4e002be000000000000107e48000000000000000041f3490a4e002be48149c005fc903b92025c900a7240039c900000016f240000000cf81a000f70128f0982f44d249270014f349c00f3cd249270014f24493800af92124e002de6924e0029e0153e692493800a792249c0057c90493800bf9207734493800af805f79a4924e0029e489270015f2419c9021c900a734124e002fe017de692249c0057c909270016f2419c9012e480539200b7340ee0181e692493800a79215c9067240872404b9200b724006b92000f734029c036fcd249270014f2419c903b9204392014e48018e480073920000002de34016e01e3e692293800a79215c9067240872404b9200b724001ee48000000b79200000001bf034000000af80997a26924e0029e689270015f34124e002fe6812293800a7801979a014e6802dcd00000053cd246e00033e0295e1047e5871eaa2693800a7a2692293800a7924e0079e69380327a26924e0029e692293800a78927003df3490a4e002be48293800b789270068f349c0427d1349270014f349149c0053c90a4e002be4938032f9a48a4e0029e48293800b789270067f3490a4e002be48293800b784938034f9a48a4e0029e48293800b7812293800a7804279a48a4e0029e4924e0029e00ade0543e89a493800a79a48a4e0029e493801e79a485270015f24149c005bc9270067f349149c0053c905270016f09270068f349149c0053c905270016f04938034f9a48a4e0029e48293800b7809149c0053c0217cd245270014f24149c005bc0120ce00e3e692372419c909270016f0051f0375f44d249c0053cd24293800af924e007be692293800a7920a4e002de249c019fcd24293800af920a4e002de124e00d3e692293800a792149c0057c09270069f3490a4e002be48293800b78090a4e002be010fe692149c0057c0090670049f349149c0053c905270016f0009021c01dbcd24472419c9021cd0493800bf8033f81f8fa26924e0029e692149c0057c927003df349149c0053c90a4e002be249c019bcd245270014f24149c005bc249c01a3cd245270014f24293800af920a4e002de09270092f349149c0053c90a4e002be0245270014f0084f3490a4e002be00905270016f0060f349149c0053c90a4e002be00120770074f3490a4e002be48293800b78000900a7007cf349149c0053c90a4e002be48293800b79205270017f000002ebcd24293800af9215c9021c900a71a043803ff82d07a26924e0029e692293800a7924e0079e692293800a7920a4e002de493803379a485270015f0927003ff349149c0053c905270016f04938034f9a485270015f012293800a7802e79a48a4e0029e48293800b78024293800af804479a48a4e0029e48293800b780090293800bf804679a48a4e0029e485270015f24149c005bc0012043805079a48293800b78000003ff349149c0053c905270016f0000001abcd24293800af920a4e002de0000000dbe692149c0057c905270016f000000003979a48a4e0029e4857240ee4809724016e4800d70d005b8058783627a26924e0029e692293800a78927003df3490a4e002be124e007fe692293800a792149c0057c905270016f0493804979a48a4e0029e485270015f0124e00d5e692293800a7920a4e002de0090a4e002be0111e692293800a792149c0057c905270016f001205270017f00b5f349149c0053c90a4e002be48293800b7800480a4e0031e016fe6920a4e002de000001f79a48a4e0029e485270015f24149c005bc00000125e692293800a792149c0057c0000000d9e692149c0057c000000011fcd24149c005bc0000000004ef245149c0053c0000000000002cf9a48a4e0029e48293800b7920772408724029c9001ae06800d700cbf07a7f44d249c0053cd245270014f249c00f3cd245270014f124e007be692149c0057c249c00ffcd0249c0063cd0124e0033e692293800a792149c0057c0249c01afcd0012149c0057c00e3cd245270014f24293800af80048293800b78045f9a0002405270018f003ff3490a4e002be000000fbcd245270014f24293800af8000001a3cd245270014f000000021f9a48a4e0029e0000000117cd245270014f00000000025f9248a4e0029e485270015f00000000000f5e48a293800a78a149c0057c000000000007df2450a4e002be000000000000afe48a049c0057c00000000000002f79200000000000000000000000000000000000000009ff1a48a4e0029e48293800b7920293800c79200527001bf2400c7240039c90007b920000002de00d00000016f015bf0934f44d249c0053cd124e002be68493800b79a0493800c79a48a4e0029e0249c0107cd00493800df9a48a4e0029e00493802279248a4e0029e0009149c0053c0187cd00012149c0057c00f3cd0000002be492293800a78000000ffcd000000033e48a293800a7800000010fc9145270014f0000000113c9000000001ef245149c0053c000000008fe48a149c0057c0000000049f240000000008bc914293800af800000000133c9145270014f14293800af80000000003bf922824e0029e281270015f00000000000f5e4800000000000000dfc9000000000000000000000056f2400000000000000000000000000000000000000137e0349149c0053c90a4e002be480a4e0031e480293800d79200293800e79200149c0077c9000293800ff92000149c0087c90000000bf800024000000007bc079bc268bd134d270014f349249c0053cd27003cf349249c0053c9124e002be6924e0029e00ffe692249c0057c909270016f2419cd124e002be0129e692249c0057c90ae481dc9012e68249c005fc024fcd249270014f2447242b9204392025c900a7340493800cf805df9a4924e0029e4857240ee4810e4805392006392001ce6809700c3f34911c90ae481dc9021c900a724006b9200000057c9000000063c900000000df9a0035c046bcd246e488e48339204392025c9005b9200000057c90000000bf92000000035e1a001ce022be692293800a7920a4e002de4805270019f2400a4e0037e48018e4800d7240039c90000000bf920000000c780340000000cf80c579a48a4e0029e48293800b79205270017f240149c006bc900149c0073c9000a4e003be4800149c007fc9000149c0083c900005270022f240000000cf800024000000003fe043de89a493800a79a249c0057cd0493800bf9a0493800c79a48a4e0029e0001a79a00639a48a4e0029e00000e7cd0000000bf92000000001079a4924e0029e48570340870057f0225f0c66f3fc5f)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmmpppppp : Upper 5000000000 1000000000000 4 7 7 6 7360654837 :=
  checkTree dataH62 (by decide +kernel)

theorem stepHmmppppp : Upper 5000000000 1000000000000 4 7 7 5 40879371621 :=
  join (i := 5) (d := 4) (s := 7) (c := 7) (a := 7360654837) (b := 33518716784) (by decide) stepHmmpppppp stepHmmpppppm

theorem stepHmmpppp : Upper 5000000000 1000000000000 4 7 7 4 156174856471 :=
  join (i := 4) (d := 4) (s := 7) (c := 7) (a := 40879371621) (b := 115295484850) (by decide) stepHmmppppp stepHmmppppm

theorem stepHmmppp : Upper 5000000000 1000000000000 4 7 7 3 1108555808852 :=
  join (i := 3) (d := 4) (s := 7) (c := 7) (a := 156174856471) (b := 952380952381) (by decide) stepHmmpppp stepHmmpppm

theorem stepHmmpp : Upper 5000000000 1000000000000 4 7 7 2 2775222488853 :=
  join (i := 2) (d := 4) (s := 7) (c := 7) (a := 1108555808852) (b := 1666666680001) (by decide) stepHmmppp stepHmmppm

theorem stepHmmp : Upper 5000000000 1000000000000 4 7 7 1 6941889165520 :=
  join (i := 1) (d := 4) (s := 7) (c := 7) (a := 2775222488853) (b := 4166666676667) (by decide) stepHmmpp stepHmmpm

theorem stepHmm : Upper 5000000000 1000000000000 4 7 1 0 15623943709858 :=
  join (i := 0) (d := 4) (s := 7) (c := 1) (a := 6941889165520) (b := 8682054544338) (by decide) stepHmmp stepHmmm

def dataH63 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmpm : Upper 5000000000 1000000000000 6 12 3 1 8333333333334 :=
  checkTree dataH63 (by decide +kernel)

def dataH64 : ℕ :=
  0x551349c0053d1349270014f349c00f3d134493800af9a124e002de6938033fa26924e0029e689270015f34124e002fe68124e0031e693805e7a26924e0029e68493800b79a09270017f3409270018f340249c006bcd249c0053c0417d1349270014f34493800af9a124e002de68124e0031e6809270019f3404b9a00b7349149c0053c493801ef80abfa2689270015f34249c005bcd0493800bf9a0493800c79a0124e0035e68018e6800d724000000af9a09270017f0163f44d249c0053cd124e002be68249c005fcd0124e0033e680493800d79a00b7340039c900000053c90000002be48000000b79a0245270014f0033f01d0f44d249c0053cd09270016f3409270018f340249c006bcd00a734006b92000f7240000014f24000000af9200000017f240000000cf9a48a4e0029e0000d7c07bbd134493800af9209270017f340493800cf9200927001bf2400c724006b92001ce48003dc900000053c90000002be4800000031e4800000019f24000000037e68018e041be692249c0057c909270016f2409270018f240249c006bc900a724016e48018e4800d7240039c900000053c90000002be480000005fc900000000df9200000000087c9000000000026f240000000000000cbcd245270014f24293800af8000031f818179a4924e0029e48493800b79209270017f2409270018f2404b92014e4802dc90031c9001ae48003dc90000002be48000000b792000000067c900000000083c900000000000a3c900000000000017f920000000000000000085e3490a4e002be000001ef818c79a4857240ee4809724029c9005b920035c900000053c90000000bf9200000001bf240000000020f240000000010f92000000000097c900000000000017f9200000000000001a7920000000000000000008de01a48a4e0029e000000008de05dde692293800a792149c0057c905270016f240a4e002fe4805270019f240149c006bc900293800df9200149c0077c9000293800ff920000a4e0045e4800005270025f240000149c009bc9000000a4e0053e4800000149c00afc900000000043e4800000000025f240000000000057e4800000000000061e480000000000000cfc9000000000000000e3c90000000000000001df920000000000000000085e00004800000000000177829d79a48a4e0029e48293800b79205270017f2405270018f240149c006bc9000a4e003be4800149c007fc90000a4e0043e480002938011792000029380127920000149c0097c900000149c00a3c9000000527002af24000000527002cf240000000a4e005fe480000000a4e0061e480000000149c00cfc9000000000a4e006be4800000000149c00dfc90000000000527003af0000000000245049c0053c0000000000000000036f82987844d249c0053cd245270014f24493800af802bf9a48dc90ae48493800b7802879a48a4e0029e4857240ee480973409270018f0093f349149c0053c905270016f2419c9021c900a72400c73404b8060f9a48a4e0029e485270015f24149c005bc903b920439200b724006b89005b807879a485270015f24149c005bc903b92025c900a724006b920000002de1a0035c03d7cd245270014f24293800af920a4e002de4805270019f24029c90031c90007b92000000a780900000053c0533cd24293800af920293800c79200a4e0035e4800527001df24006b92001ce480000015f0048000000b780a3f9a48a4e0029e48293800b7920293800c79200527001bf2400527001cf2400149c007bc9000293800ff92000149c0087c0001200000000e780de79a485270015f240293800cf9200a4e0035e480149c006fc000000001200000000000a7c0467c9145270014f14293800af8a05270017f1405270018f000000000000000003b3c226924e0029e692293800a7924e0079e692293800a78927003df349149c0053c124e007fe692293800a780911c010fcd245270014f24293800af804857006ef3490a4e002be00481dc012bcd245270014f24293800af8000031f9a48a4e0029e000000f7cd24293800af8000000046f245149c0053c0000000000054f240000000000000038f089a493800a79a249c0057cd09270016f3409270018f3404b9a00b73400c7340000014f340000005bc900000000df9200000000045e0692493800a79223920ce481dc9012e00d000e70099f0259f069ff11f4f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmmm : Upper 5000000000 1000000000000 250 468 3 2 43601602551 :=
  checkTree dataH64 (by decide +kernel)

def dataH65 : ℕ :=
  0x1544d270014f44d245270014f249c00f3cd270064f44d249c0053cd24293800af924e007be692293800a792149c0057c493803379a4e020fe89a493800a79a48a4e0029e493801e79a48a4e0029e48293800b7924e00cde692293800a792149c0057c249c019fcd245270014f24149c005bc124e00d3e6924e0029e0431e89a493800a79a48a4e0029e48293800b7924e00cde692293800a7920a4e002de249c019fcd245270014f24293800af9205270017f09270092f349149c0053c905270016f240a4e002fe09270094f349149c0053c90a4e002be48149c005fc048570098f3490ae489270015f0040f0371f44d249c0053cd24293800af924e007be692293800a792149c0057c493803379a48a4e0029e48293800b79205270017f124e0125e692293800a792149c0057c905270016f0493804979a48a4e0029e485270015f240a4e002fe0485270015f00aff3490a4e002be0090ae008fe692293800a792149c0057c90293800bf800903b804f79a485270015f242b9207734124e002fe00fde094fe89a48a4e0029e493801e79a48a4e0029e48293800b7924e00cde692293800a7920a4e002de48149c005fc9270091f3490a4e002be48293800b784938034f9a48a4e0029e48293800b7812293800a7804279a485270015f240a4e002fe024293800af804479a485270015f240a4e002fe0090670073f3490a4e002be48293800b78002404b803cf9a48a4e0029e485270015f24149c005bc90293800bf8001200b700cff349149c0053c90a4e002be483392025c9005b920438054f82ed7a26924e0029e692293800a792149c0057c9270065f349149c0053c905270016f240a4e002fe4938048f9a48a4e0029e48293800b78493803479a485270015f0249c0107cd24293800af80485270015f005ef3490a4e002be48293800b78024149c005bc022bcd245270014f24293800af9205270017f0009021c0283cd245270014f24293800af9205270017f00024029c0293cd24293800af8000120063802bf9a48a4e0029e48293800b79205270017f000000257cd2447242b9204392014e4800d7240039cd012e0133e0cb5e89a493800a79a485270015f249c00f7cd245270014f24293800af84938033f9a485270015f24149c005bc124e00d5e692293800a792149c0057c0245270014f0085f349149c0053c905270016f00485270015f0088f349149c0053c90a4e002be48293800b79205270017f0048293800b7806ef9a48a4e0029e48293800b79205270017f00120293800c7805c79a48293800b79205270017f000480293800d7804a79a485270015f240a4e002fe000001a7cd245270014f24293800af9205270017f00000012be692293800a792149c0057c90293800bf8000000099f34905270016f240a4e002fe000000003af9a48a4e0029e485270015f24149c005bc000000000145e692293800a792149c0057c9067240872404b9200b724001ee0d001ae01c1e1231e89a48a4e0029e493801e79a48a4e0029e48293800b7924e00cde692149c0057c905270016f09270069f3490a4e002be48293800b78124e00d7e692293800a792149c0057c905270016f0124e0129e692293800a792149c0057c905270016f0090a4e002be0161e692293800a7920a4e002de0048293800b7804579a48293800b79205270017f00120293800c7804879a48a4e0029e485270015f000240149c006bc0247cd24149c005bc90293800bf800000d3e692293800a7920a4e002de48149c005fc00000129e692293800a7920a4e002de48149c005fc000000099f34905270016f0000000004cf349149c0053c90a4e002be0000000000efe692149c0057c905270016f00000000000081f245024e002be28570000000000000038f9a48a4e0029e48293800b79205270017f240ee4809724029c9000e7240000005bc0d0007b8092785177a26924e0029e692293800a7924e0079e692293800a792149c0057c249c019fcd245270014f24293800af8249c01a3cd245270014f24293800af8124e00d3e680249c006fcd00249c0073cd245270014f24293800af80090a4e002be0113e692293800a792149c0057c001205270017f008df3490a4e002be000000fbcd24293800af800000103cd245270014f24293800af920a4e002de000000253cd245270014f24293800af80000001b3cd24293800af80000000123cd245270014f00000000025f9a485270015f00000000009de48a293800a78a0a4e002de000000000007df245149c0053c50a4e002be000000000000ffe48a093800a78a049c0057c501270016f0000000000000577922824e0029e281270015f000000000000000237c90000000000000000000000000033f8692149c0057c905270016f2405270018f240149c006bc900293800df9200149c0077c9000e724000000af920000002de4800000006fc00d000000033e03c9e16ede692493800a79228a4e0029e249c00f7c9145270014f0927003ef245149c0053c124e007fe4809270019f245149c0053c0249c010bc9145270014f004938021f920012293800a7801c79228a4e0029e00090a4e002be00c5e48a293800a780000079e48a293800a78000003df240000002fe48a293800a7800000081e48a293800a78a149c0057c00000069f245149c0053c00000010bc9145270014f000000021f92285270015f0000000117c9145270014f0000000023f9228a4e0029e285270015f000000000e5e48a149c0057c00000000099e48a049c0057c000000000051f245049c0053c0000000000054f245049c0053c00000000000016bc9141270014f000000000000000006af2400000000000000000004cf245049c0053c000000000000000000000000000000014fe00d245270014f24149c005bc90293800bf9200a4e0035e480149c006fc9000a4e003be4800149c007fc90000149c0093c900000a4e004be480000000d780000240000000010f8115f85df79a48a4e0029e485270015f245049c0053c0a293800a7802cf922824e0029e00033f2404b922824e0029e00006de48a093800a780000dfc9001ae48003dc90000002be48a093800a7800000041f245049c0053c00000010bc9000000003be48a093800a78000000011fc9000000000013f922824e0029e0000000000053f240000000000016f922824e0029e0000000000002c7922824e0029e00000000000002e79200000000000000075e48a093800a7800000000000000000071f245049c0053c000000000000000000000040f9200000000000000000000000000006ff24000000000000000000000000000000000000000000157e480000000000000000000000000000000000000000000000000000d1f000349149c0053c90a4e002be48149c005fc90149c0063c900527001af2400a4e0037e4800527001df240002938010f80000000004800000000013780e8f854478

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmmp : Upper 5000000000 1000000000000 50 93 93 3 165420179604 :=
  checkTree dataH65 (by decide +kernel)

theorem stepHmppmm : Upper 5000000000 1000000000000 50 93 3 2 209021782155 :=
  join (i := 2) (d := 50) (s := 93) (c := 3) (a := 165420179604) (b := 43601602551) (by decide) stepHmppmmp stepHmppmmm

def dataH66 : ℕ :=
  0x3

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmpm : Upper 5000000000 1000000000000 70 144 18 3 380952399620 :=
  checkTree dataH66 (by decide +kernel)

def dataH67 : ℕ :=
  0x89a493800a79a48a4e0029e48149c005fc9270067f349149c0053c90149c0063c900293800df924e012fe692293800a7920a4e002de480a4e0031e480149c006fc900149c0073c92700f1f349149c0053c905270016f2405270018f2400a4e0037e4800a4e0039e4800527001df249c048bcd245270014f24293800af920a4e002de48149c005fc900527001af2400527001cf2400293800ef849380a5f9a48a4e0029e485270015f24149c005bc90149c0063c900527001af2400293800ef92000a4e003de0927014ff3490a4e002be48149c005fc90149c0063c900a4e0033e480149c006fc9000527001ef0124e024fe692293800a792149c0057c905270016f240a4e002fe480a4e0031e480293800d79200293800e780249c052fcd245270014f24293800af9205270017f2405270018f240293800cf9200527001bf2400293800ef8012293800a780b5f9a485270015f24149c005bc90149c0063c900a4e0033e480293800d79200293800e7800485270015f0143f349149c0053c905270016f2405270018f240293800cf9200527001bf2400293800ef92000a4e003de00090293800bf80bcf9a485270015f240a4e002fe480a4e0031e480293800d79200293800e79200149c0077c000480a4e0031e029de692149c0057c90293800bf920149c0067c900149c0073c9000a4e003be4800293800f792000527001ff0000480149c006fc062fcd24293800af920a4e002de480a4e0031e480293800d79200293800e79200149c0077c9000293800ff80000900149c0073c0623cd245270014f24149c005bc90149c0063c900a4e0033e480293800d79200293800e79200149c0077c9000527001ef000004800293800f780dbf9a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900527001af2400a4e0037e4800a4e0039e0000012000527001ff01aff349149c0053c90a4e002be48149c005fc90149c0063c900527001af2400a4e0037e4800a4e0039e4800293800f792000527001ff000000090000149c0093c07cbcd245270014f24149c005bc90293800bf920293800c79200a4e0035e4800527001df2400149c007bc0000000240000149c009bc0663cd245270014f24149c005bc90293800bf920293800c7920149c0067c9000a4e003be4800149c007fc00000000900000001af018ef3490a4e002be48149c005fc900527001af2400a4e0037e4800a4e0039e4800293800f780000000024000000007bc05bbcd24293800af920a4e002de480a4e0031e4805270019f2400527001cf2400293800ef92000a4e003de000000000240000000020f019ef349149c0053c905270016f2405270018f240293800cf9200527001bf2400293800ef92000a4e003de00000000002400000000047e0347e6920a4e002de48149c005fc90149c0063c900293800df9200293800e792000a4e003de000000000000120000000000016780c579248a4e0029e485270015f24149c005bc90293800bf920149c0067c900527001af2400527001cf2400149c007bc0000000000000009000000000000032f01ebf2450a4e002be28149c005fc50149c0063c500527001af1400a4e0037e2800527001df000000000000000000aaf9228a4e0029e28293800b78a05270017f140293800cf8a00a4e0035e280149c006fc500149c0073c5000527001ef000000000000000000365e48a293800a78a149c0057c50293800bf8a0293800c78a0149c0067c500149c0073c5000a4e003be2800293800f78a001ce000000000000000000399e48a093800a78a01270017f140093800cf8a00127001bf0000000000000000000000837922824e0029e28093800b78a0093800c78000000000000000000000000000000000000225e48a024e002de28024e0031e0000000000000000000000000000000000000000000000000239e000d245270014f24293800af9205270017f240293800cf9200a4e0035e480149c006fc9000a4e003be4800293800f792000527001ff240002938010f9200005270023f2400002938012f92000005270027f2400000149c00abc9000000149c00b3c900000002938017f9200000002938018792000000002824e0029e009de48000000000029f24000000000002cf2400000000000030f24000000000000067e480000000000000071e480000000000000001f792000000000000000020792000000000000000000095e4800000000000000000004df2400000000000000000000002cf920000000000000000000000000c5e4800000000000000000000000000000000000091f2400000000000000000000000000000000000000000002bbc90000000000000000000000000000000000000000000000000313c00000349149c0053c90a4e002be48293800b79205270017f240293800cf9200527001bf2400293800ef92000527001ff000000000000120000000000002ff01e0f0bcef

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmppm : Upper 5000000000 1000000000000 110 216 18 4 82716223261 :=
  checkTree dataH67 (by decide +kernel)

def dataH68 : ℕ :=
  0x226924e0029e692293800a792149c0057c9270065f3490a4e002be48149c005fc900a4e0033e493804af9a485270015f240a4e002fe480293800d79200527001bf249c0317cd24293800af920a4e002de48149c005fc900527001af2400527001cf2400293800ef924e0243e692293800a792149c0057c905270016f240a4e002fe480149c006fc900149c0073c9000527001ef240005270020f249c05ffcd245270014f24293800af920a4e002de4805270019f2400527001cf2400149c007bc9000293800ff92000149c0087c900005270022f249c06f3cd24149c005bc90293800bf920149c0067c900527001af2400149c007bc90000a4e0043e4800029380117920000293801279200000a4e004de48000000039e488e040be692149c0057c905270016f2405270018f240293800cf9200527001bf2400293800ef92000293801079200005270023f240000149c009bc900000001af2400000001cf2400000000ef92000000000127920770291f349149c0053c905270016f240a4e002fe480293800d79200527001bf2400293800ef92000527001ff2400005270024f2400002938012f92000000035e4800000006fc9000000003be480000000021f2400000000004fe480000000000017792025c0c2bcd245270014f24293800af9205270017f240293800cf9200527001bf2400527001cf2400149c007bc90000a4e0043e48000149c008fc9000000033e4800000001df24000000003fe480000000021f2400000000047e4800000000009fc90000000000002ef090031c0d03cd245270014f24293800af920a4e002de4805270019f240149c006bc900293800df92000527001ff240002938010f920000a4e0045e480000a4e0049e48000000039e48000000007fc900000000083c900000000011f9200000000004de4800000000000afc09001ae068be692293800a792149c0057c905270016f240a4e002fe480293800d79200293800e792000a4e003de4800149c007fc90000a4e0043e48000293801179200002938012792000005270027f240000000020f2400000000024f2400000000009bc9000000000002af240000000000057e012001ce0721e692293800a792149c0057c905270016f240a4e002fe480a4e0031e480293800d79200527001bf2400527001cf2400149c007bc90000a4e0043e48000149c008fc900000a4e004be4800000a4e0051e48000002938015792000000001079200000000023f240000000000057e4800000000000177800480000015f03d5f3490a4e002be48293800b79205270017f2405270018f240149c006bc900293800df92000a4e003de48000a4e0041e4800029380117920000293801279200000a4e004de4800000a4e0051e48000000a4e0059e480000000021f2400000000024f2400000000009bc0004800000031e06efe6920a4e002de48149c005fc90149c0063c900a4e0033e480149c006fc9000527001ef24000a4e003fe480005270021f240000a4e0047e480000149c009fc900000149c00a3c9000000527002af24000000a4e0057e48000000527002df2400000000024f2400000000009bc900000000000a3c00002400000000ef81ed79a48a4e0029e485270015f24149c005bc90293800bf920293800c79200a4e0035e4800a4e0039e4800293800f7920002938010792000149c0087c900002938011f920000149c0097c9000005270026f2400000a4e004fe48000005270029f240000002938016f9200000000a4e0065e480000000149c00cfc000000048000000000137820c79a48a4e0029e48293800b79205270017f2405270018f240149c006bc900149c0073c9000293800ff920002938010792000149c0087c900002938011f9200000a4e004de48000005270029f2400000149c00abc90000002938015f920000000a4e005de0000000000090000000000000c3c0e17cd24149c005bc90293800bf920293800c79200527001bf2400293800ef92000a4e003de48000a4e0041e48000293801179200005270023f240000149c009bc900000149c00a3c000000000000009000000000000000e3c0ad3c914293800af8a05270017f140293800cf8a00a4e0035e2800a4e0039e2800527001df14000a4e003fe28000293801178a00005270023f0000000000000000000000900000000000000000000000173c09f3c069a493800a79a249c0057c9245270014f0927003ef2409270018f245149c0053c04938020f9a00927001bf245149c0053c0048a4e0029e00bfe48a293800a7800485270015f0061f245149c0053c00000ebc9145270014f000000f3c9145270014f0000007be48a293800a78000000ffc9000000033e4800000006fc9145270014f0000000113c9145270014f0000000023f9228a4e0029e000000002479228a4e0029e00000000127c9145270014f00000000025f92000000000097c9141270014f00000000000005af245049c0053c00000000000000000038f920000000000000000000000000000003c7920000000000000000000000000000000000000000000000017de01a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900293800df92000a4e003de48000a4e0041e480000015f240000000cf9200000001bf24000000007bc000d245270014f0000000046f028bf0ad9f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmpppm : Upper 5000000000 1000000000000 130 252 18 5 39574512779 :=
  checkTree dataH68 (by decide +kernel)

def dataH69 : ℕ :=
  0x44d349c0053cd249270014f349c00f3cd249270014f244734493800af8033f9a4924e0029e48572419cd09270016f007bf349124e002be4857240ee4809734124e002fe0127e69223920ce4810e4809724016e6809270019f0095f349249c0053c90ae481dc9021c9005b92006392001ce68048a4e0029e0069e01efe692493800a7920ce481dc9012e4802dc9001ae4800739200000057cd00a700f1f34911c90ae481dc900a724016e48018e48007392000000a7920000000c792000000035e6800d70134f349149c0053c90a4e002be483392077240872404b920063920035c900000053c90000000bf92000000067c9000000000ff9200000000087c9000000000002af34000000af8112f9a48a4e0029e485270015f242b920772408724029c9001ae48003dc900000016f240000000cf9200000001bf24000000003fe4800000000049e48000000000029f2400000000000001af8d245270014f0000003ef02a3f3490a4e002be4833920772404b9200b72400c724001ee48000000b792000000067c90000000073c900000000083c900000000011f92000000000002bf2400000000000030f24000000000000000040f0d245270014f000000103c0b4bcd24293800af920a4e002de48149c005fc900527001af24016e4800d724001ee480000029e48000000b792000000035e4800000000f7920000000010792000000000014792000000000002bf240000000000000cbc900000000000000001ff9200000000000000000024781a48a4e0029e000000022781d7f9a48a4e0029e485270015f24149c005bc90293800bf920149c0067c900149c0073c9000527001ef24000a4e003fe480005270021f24000149c008bc90000149c0093c9000002938013f9200000000107920000000001279200000000004de48000000000015792000000000002bf2400000000000030f24000000000000001cf920000000000000000008de0009145270014f00000000009be098de692149c0057c905270016f240a4e002fe480a4e0031e480149c006fc900149c0073c9000293800ff92000149c0087c900002938011f920000149c0097c9000002938013f92000002938014792000000001079200000000023f2400000000012f92000000000027f2400000000000018f92000000000000006de480000000000000039f240000000000000000fbc900000000000000000113c0001228a4e0029e00000000004ff0535f349149c0053c90a4e002be48149c005fc90149c0063c900527001af2400a4e0037e4800a4e0039e4800293800f792000149c0087c900002938011f920000293801279200000a4e004de480000149c009fc9000000a4e0053e4800000149c00afc0000000000000000001200000000000000000000000030781e0f91349149c0053c927003cf349149c0053c493801ef9a485270015f0927003ff3490a4e002be09270040f349149c0053c04938020f9a48a4e0029e485270015f00485270015f0087f3490a4e002be00240a4e002fe00c7e692293800a792149c0057c00000c9e68000000b79a485270015f000000107cd245270014f24293800af800000035f9a48a4e0029e000000002479228a4e0029e0000000000053f2450a4e002be0000000000015bc9000000000000000000000000000000000000243c692493800a79223920ce4810e4802dc9001ae48007380d000e700cdf06def

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmppppm : Upper 5000000000 1000000000000 170 324 18 6 11274572026 :=
  checkTree dataH69 (by decide +kernel)

def dataH70 : ℕ :=
  0xcaa893800a7aa89a493800a79a4e0079e89a4e0029e00fdeaa2693800a7a26924e0029e689270015f349c0197d1349270014f34493800af9a09270017f349270014f00aaf44d249c0053cd27003cf01b5f551349c0053d1349270014f349c00f3d1349270014f34493800af9a4e00cbe89a249c0057cd09270016f3409270018f349270014f00adf44d249c0053cd124e002be68249c005fcd0124e0033e680539a249c0057c03bbd1349270014f34493800af9a4e00cbe0667eaa2693800a7a26924e0029e693801e7a2689270015f34249c005bcd270067f44d249c0053cd09270016f34124e002fe6809270019f349270014f00d8f44d249c0053cd124e002be68249c005fcd0249c0063cd009149c0053c00d3cd005b9a48a4e0029e249c00f7c057bd134493800af9a124e002de68249c005fcd0249c0063cd0048a4e0029e006be6802dcd001ae692293800a78493801f780bdfa26924e0029e692293800a78927003df349149c0053c249c00fbcd249270014f002ef0113f060df551349c0053d1349270014f349c00f3d1349270014f34124e002fe6938033fa26924e0029e68493800b79a09270017f3409270018f349270014f00d7f44d249c0053cd124e002be68493800b79a0493800c79a0124e0035e680539a249c0057c046bd134493800af9a124e002de68124e0031e6809270019f3404b9a00b734006b9a48a4e0029e124e007de0293e89a493800a79a124e002de68249c005fcd0249c0063cd00927001af34029cd005b9a000f7340000005bcd0249c0063c05efd1349270014f34493800af9a09270017f3409270018f340493800cf9a009149c0053c00d7cd005b9a001ce48000000b79200000017f240000000cf9a48a4e0029e024470043f022ef44d249c0053cd124e002be692293800a78493801f79a48a4e0029e048a4e0029e00b5e692293800a78090ae0089e692239215cd124e002be00a1e03a7e144feaa2693800a7a26924e0029e68493800b79a4e00cde89a249c0057cd09270016f34124e002fe69380497a26924e0029e689270015f34249c005bcd0249c0063cd0124e0033e6924e0029e0205e89a249c0057cd09270016f3409270018f340493800cf9a025cd005b9a48a4e0029e249c00f7c04bfd134493800af9a124e002de68249c005fcd0249c0063cd012e680539a00639a000000a79a48a4e0029e0927003ff016ef44d249c0053cd124e002be68493800b79a0493800c79a0249c0067cd009149c0053c00d3cd005b9a001ce48000000b79200000017f349149c0053c09149c0053c016bc085bd134493800af9a124e002de68249c005fcd0249c0063cd00927001af3400c734006b9200000057c900000016f2400000018f2400000006bcd245270014f0090ae008be042be89a249c0057cd0493800bf9a0249c0067c900493800df920063920035c9000e724001ee480000029e48000000b7920000000c792000000035e48000000039e48000000007fcd24293800af8000073e04f1e89a493800a79a124e002de692293800a792149c0057c249c019fcd245270014f024470042f349149c0053c0242b8022f9a485270015f0012077004bf349249c0053c911c9067240ee68249c005fc023bc0a0fc3a7fd544d270014f44d249c0053cd27003cf44d249c0053cd09270016f349c019bd134493800af9a124e002de68249c005fcd270092f44d249c0053cd124e002be68249c005fcd0249c0063cd0124e0033e6924e0029e0207e89a493800a79a124e002de68249c005fcd0249c0063cd0124e0033e680539a249c0057c046fcd349270014f34493800af9a124e002de68124e0031e6809270019f34029cd001ae48003dcd245270014f0927003ef0176f44d124e002be68493800b79a0493800c79a0124e0035e6802dc9001ae48003dc900000053c90000002be692293800a7812293800a7802d780def9a489270015f24124e002fe48124e0031e480493800d79200b72400c7240039c90007b92000000a79200000057c90000000bf9a48a4e0029e012149c0057c0177c0817cd249270014f24249c005bc90493800bf920249c0067c900493800df920063920035c9000e724001ee480000029e480000015f2400000018f240000000cf9a0048293800b7801c7811df9a4924e0029e489270015f24249c005bc90124e0033e480493800d79200b72400c724006b92001ce48003dc900000053c900000016f2400000018f2400000000ef92000000001079a48a4e0029e00000e7c0a27cd24493800af92124e002de48249c005fc90124e0033e4809724029c9005b920063920035c90007b9200000057c9000000063c90000000073c9000000000026f24000000000000bbc9000000000000001bf92000000000000000000000a5e692293800a780000079e0683e692493800a792249c0057c9067240ee4810e4809724029c9005b920035c90007b920000002de480000000d79200000000e79200000000023f24000000000000bbc900000000000000007be480000000000000000002578692293800a7800000081e0619e89a493800a79a48a4e0029e249c00f7cd24293800af8493801ff9a48a4e0029e485270015f0245270014f0083f3490a4e002be012238022f9a48a4e0029e004833802479a485270015f0000075e692293800a78000003df349149c0053c90a4e002be00000034f9a4924e0029e488e48572419c9021c9005b8d012e0145e07e1e317be89a4924e0029e693801e79a4924e0029e489270015f349c0197cd249270014f24493800af92124e002de6924e0029e0153e692493800a792249c0057c90493800bf9207734493800af805f79a4924e0029e48493800b79209270017f2408724029cd09270016f00d7f349124e002be48249c005fc903b92025c900a72400c73409270018f00dcf349249c0053c9124e002be48249c005fc9021c9012e4802dc9001ae48003dcd0124e0033e0247e692493800a79209270017f240ee4809724016e48018e48007392000f7240000014f34012293800a7801af80ab79a489270015f24249c005bc903b92025c900a72400c724006b92001ce48003dc900000053c9000000033e692293800a780000dfc0677cd249270014f24493800af9209270017f2408724029c9005b920063920035c9000e724000000af920000000c79200000000e79200000000004de692293800a78000039f021af349124e002be48493800b7920772408724029c9005b920063920035c900000053c90000000bf92000000035e48000000007fc900000000000a3c90000000000000036f349149c0053c0000077e04cfe692372447242b92077240872404b9200b724006b92000000a79200000057c9000000033e4800000000f792000000001079200000000000a7c900000000000000073e4800000000000000000000a1e3400000018f02a1f349149c0053c905270016f240ee480539200b724006b92001ce480000029e480000005fc900000000df92000000001ff2400000000024f2400000000004fe480000000000059e4800000000000000dfc900000000000000003ef01a48a4e0029e0000000117c0cbbcd24149c005bc90293800bf920149c0067c900527001af24006b92000f724000000af920000002de4800000019f2400000001cf24000000007bc900000000004be48000000000029f2400000000000030f2400000000000001af9200000000000000007de480000000000000000000002b780349149c0053c0000000024f81f7f9a48a4e0029e48293800b7920293800c79200a4e0035e480149c006fc9000a4e003be4800293800f792000149c0087c900002938011f920000149c0097c9000005270026f24000002938014f92000000527002bf240000002938016f920000000a4e005de4800000000049e48000000000051e480000000000157920000000000005de480000000000001979200000000000001a7920000000000000000f7c90000000000000000083e0000009145270014f00000000000153c1727d1349270014f349149c0053c493801ef9a48a4e0029e124e007de692293800a792149c0057c124e00d1e692293800a7809270041f349149c0053c90a4e002be0120a4e002de010fe692293800a780090670049f349149c0053c0000077e692293800a792149c0057c000003379a48a4e0029e48293800b78000001a7cd245270014f24293800af8000000037f9a48a4e0029e0000000004bf245149c0053c50a4e002be000000000000ffe692493800a792249c0057c90ae481dc9021c9005b920035c1a00b700d9f0642f2361f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmppmppppp : Upper 5000000000 1000000000000 10 18 18 7 4216549770 :=
  checkTree dataH70 (by decide +kernel)

theorem stepHmppmpppp : Upper 5000000000 1000000000000 10 18 18 6 15491121796 :=
  join (i := 6) (d := 10) (s := 18) (c := 18) (a := 4216549770) (b := 11274572026) (by decide) stepHmppmppppp stepHmppmppppm

theorem stepHmppmppp : Upper 5000000000 1000000000000 10 18 18 5 55065634575 :=
  join (i := 5) (d := 10) (s := 18) (c := 18) (a := 15491121796) (b := 39574512779) (by decide) stepHmppmpppp stepHmppmpppm

theorem stepHmppmpp : Upper 5000000000 1000000000000 10 18 18 4 137781857836 :=
  join (i := 4) (d := 10) (s := 18) (c := 18) (a := 55065634575) (b := 82716223261) (by decide) stepHmppmppp stepHmppmppm

theorem stepHmppmp : Upper 5000000000 1000000000000 10 18 18 3 518734257456 :=
  join (i := 3) (d := 10) (s := 18) (c := 18) (a := 137781857836) (b := 380952399620) (by decide) stepHmppmpp stepHmppmpm

theorem stepHmppm : Upper 5000000000 1000000000000 10 18 3 2 727756039611 :=
  join (i := 2) (d := 10) (s := 18) (c := 3) (a := 518734257456) (b := 209021782155) (by decide) stepHmppmp stepHmppmm

def dataH71 : ℕ :=
  0xaaa893800a7aa89a4e0029e893801e7aa89a4e0029e89a249c0057cd27003df449c0237d134d270014f34d249c0053cd27003cf44d249c0053cd124e002be6938032fa26924e0029e68493800b79a09270017f349270014f00abf44d249c0053cd27003cf0206f44d349c0053d1349270014f349c00f3d1349270014f24249c005bcd270066f449124e002be68493800b79a09270017f349270014f00acf34d249c0053cd09270016f2409270018f2408724029cd09270016f00d8f44d249c0053cd09270016f349270014f0080f0338f54d249270014f349c00f3cd249270014f24249c005bcd270066f349249c0053c90493800bf920493800c79a493800a78056f9a489270015f24124e002fe481dc9021cd09270016f00abf349249c0053c9124e002be48493800b792077240872404b9200b7340ee01cfe692493800a792249c0057c909270016f240ee4810e4805392006392001ce6810e0209e89a249c0057cd09270016f3409149c0053c00cbcd021cd245270014f000c3c03dfc15bbd134d270014f349124e002be693801ef9a4924e0029e48493800b7920ce689270015f0093f349249c0053c909270016f2419c9021cd09270016f00a8f349249c0053c9124e002be48493800b792077240872404b9a09270017f00e8f349249c0053c9124e002be48339204392014e4802dc90031cd021c035bcd24493800af92124e002de483392025c900a724016e4800d7240000005bcd00a70106f34911c9067240ee4805392006392000f7240000005bc9000000033e1a000f700f8f44d249c0053cd124e002be68493800b79a0493800c79a0439a00b734001ee6922380019f0120f0722f44d349c0053cd249270014f24249c005bcd249c0053c0203cd249270014f24493800af9215c906734249c005bc0293cd249270014f24493800af9215c903b920439a09270017f00baf349249c0053c9124e002be4833920772404b9200b7340ee0177e692239215c903b92025c9005b920035c90007b9a014e0161e692493800a792239215c9021c900a72400c7240039c900000016f1a0063807779a48a4e0029e48293800b7920ce4810e480539200b7240000014f240000002fe034000000af809679a485270015f240a4e002fe480a4e0031e480293800d79200527001bf2400293800ef92000f724000000af8002400000000ef80ca7a2689270015f34249c005bcd0493800bf9a0245270014f0033f34016e68018e68000000b7920000000077cd246e0001af0183f095cf44d249c0053cd24293800af92493800a7802bf9a48a4e0029e4857240ee48493800b7803e79a48a4e0029e48293800b7920772408724029c903b805479a48a4e0029e485270015f240a4e002fe4810e4809724016e24029c0367cd24293800af920a4e002de480a4e0031e4809724029c9001ae1200b700e2f349149c0053c90a4e002be48149c005fc90149c0063c9021c9005b920035c09000e70110f349149c0053c905270016f2405270018f2400a4e0037e4800527001df2400149c007bc9000e700480000029e02bfe692293800a7920a4e002de480a4e0031e480293800d79200527001bf2400527001cf24000a4e003fe480000029e00240000005bc067fcd245270014f24293800af9205270017f2405270018f240149c006bc900293800df80000090000000073c0543cd24293800af920a4e002de480a4e0031e480293800d78000000000009000000000000032f0126f245049c0053c501270016f1401270018f00000000000000000018fe89a493800a79a09270017f3409270018f340493800cf9a00b73400c7340039cd00000053c900000001af2400000001cf240000000020f240000000000000000011bc692149c0057c90670068018e00c1e0509e1c47e89a493800a79a48a4e0029e485270015f249c0197cd245270014f24293800af9205270017f249c0243cd245270014f24149c005bc90293800bf920293800c7924e017be692293800a792149c0057c905270016f240293800cf9200527001bf12493800a7808379a48a4e0029e485270015f240a4e002fe480293800d79200527001bf0911c03c7cd245270014f24149c005bc90149c0063c900293800df80906700caf349149c0053c905270016f2405270018f240149c006bc900293800df9200293800e78048097012cf3490a4e002be48293800b79205270017f2405270018f240293800cf9200527001bf001200b7012cf349149c0053c90a4e002be48293800b7920293800c7920149c0067c900293800df8002400c7012cf349149c0053c90a4e002be480a4e0031e4805270019f240149c006bc9000a4e003be00012000f70138f349149c0053c90a4e002be48149c005fc900a4e0033e480149c006fc900149c0073c000002400000006bc054bcd24293800af9205270017f240293800cf9200a4e0035e480149c006fc00000009000000001ef0132f245149c0053c50293800bf8000000000000000127e0d24493800af92124e002de48124e0031e480493800d792014e48018e48007392000f724000000af920000002de480000005fc9000000033e4800000006fc900000000000a3c9000000000000032f0349149c0053c905270016f2405270018f000340000005bc02ebc0d13c434fd544d249c0053cd349c0053c015bd1349270014f349149c0053c24493800af802cf9a489270015f349270014f0057f0106f44d249c0053cd245270014f249c00f3cd09270016f349149c0053c12238020f9a485270015f0001a79a489270015f0d09270016f005bf01b4f44d249c0053cd245270014f249c00f3cd245270014f124e007be692293800a792149c0057c249270014f0081f34087349149c0053c90a4e002be00017bcd245270014f24293800af8000062f349249c0053c9124e002be4833920770d03b8048f8182fa2692293800a7924e0079e692293800a78927003df349149c0053c249c00fbcd245270014f0246e0083e692149c0057c0001b79a48a4e0029e000037f34000000af9a48a4e0029e00000002279a4924e0029e489270015f24249c005bc90672408706810e017de066de89a48a4e0029e493801e79a48a4e0029e249c00f7cd0249c0063cd245270014f012293800a7802df9a48a4e0029e00006de692293800a78000071e692293800a7800001d79a00000017f349149c0053c00000010bc9145270014f000000000133c9141270014f0000000000000b3e3491b9215c903b92043806800d7006cf03f5f44d249c0053cd124e002be68249c005fcd0249c0063cd0124e0033e680245270014f0035f34016e6800739a48a4e0029e000000f7cd0000000bf9a000000067cd000000003be480000000021f2400000000047e4800000000000000000000055f0692293800a792149c0057c90293800bf920149c0067c900527001af000680000005fc044fc10bbd544d249c0053cd27003cf44d249c0053cd0493800bf9a493800a78040fa26924e0029e689270015f34249c005bcd03b9a0439a15c02e7d1349270014f34493800af9a124e002de68124e0031e6810e6802dc90007b9a0770106f44d124e002be68493800b79a09270017f3408734029cd0031c900000053c900000016f34087012cf349249c0053c9124e002be48249c005fc903b92025c9005b92006392001ce48003dc1a48a4e0029e00001c780aef9a488e4857240ee480972400c724006b92000000a780692293800a78000001f780807a269a4e0029e692493800a79a493800a7802b79a48dc911c004de6922380019f349149c0053c00067e692293800a780000dfcd245270014f24293800af8000031fa26924e0029e68493800b79a0ce6810e68018e3408700abf02c7f0972f1b86f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmpppmm : Upper 5000000000 1000000000000 98 171 3 3 8306238447 :=
  checkTree dataH71 (by decide +kernel)

def dataH72 : ℕ :=
  0x1544d270014f44d249c0053cd27003cf44d249c0053cd124e002be6938032fa2689270015f34249c005bcd0493800bf9a4e0125e89a249c0057cd09270016f3409270018f340493800cf9a493800a7806d7a2689270015f34249c005bcd0493800bf9a0493800c79a012293800a7801a79a014e692293800a78927003df015ff44d249c0053cd09270016f34124e002fe68124e0031e6809270019f34029cd0031cd00000053cd24293800af8493801ff80c2fa26924e0029e689270015f34249c005bcd0249c0063cd0124e0033e680245270014f0035f34006b9a000f7349149c0053c000003cf349149c0053c000000fbcd245270014f0246e0083e049de89a493800a79a249c0057cd0493800bf9a0249c0067cd00927001af34009149c0053c00dbcd000e7340000014f34000000af9a0000000c79a48a4e0029e000000043f3490a4e002be024470044f026df44d249c0053cd09270016f3409270018f340249c006bcd00245270014f0036f3400c7340039cd0007b9a000000a79a0000000c79248a4e0029e000000043f245149c0053c000000022f92000000001ff349149c0053c90a4e002be0090670070f0304f449124e002be48493800b79209270017f3409270018f340493800cf9a0124e0035e68012293800a7801b79a0035cd0007b9200000057c900000016f2400000018f2400000006bc9145270014f000000021f9228a4e0029e0000000117c9145270014f0000000023f9200000000045e480000000000059e692293800a7920a4e002de0012025c01dfc110bcd249270014f34493800af9a124e002de68249c005fc90124e0033e680493800d7920048a4e0029e006de48007392000f7240000014f24000000af9200000017f240000000cf92000000035e48000000039e48a293800a780000000237922824e0029e0000000002679200000000000a7c900000000000000073e349149c0053c905270016f00024016e00f7e08c3e692493800a79215c903b9204392014e4802dc90031c9001ae480000015f240000002fe48000000039e4800000001df240000000008bc90000000000053e480000000000059e48000000000000000efc90000000000000000000000002ff80d245270014f24293800af80000090000002be012be0739e692149c0057c90293800bf920149c0067c900293800df9200293800e79200149c0077c9000293800ff920002938010792000029380127920000149c0097c90000000073c9000000003be480000000001379200000000001479200000000000a7c90000000000002ef2400000000000030f2400000000000001af920000000000000000107c9000000000000000000000a3e48000000000000000000000000c1e0003490a4e002be000000000000afe0af1e692293800a7920a4e002de48149c005fc900527001af2400527001cf2400293800ef92000a4e003de4800149c007fc90000a4e0043e48000149c008fc90000149c0093c9000002938013f9200000149c00a7c9000000527002af24000000527002cf2400000005270030f24000000000028f24000000000014f92000000000002bf240000000000016f92000000000000033f2400000000000001af9200000000000000075e480000000000000001f7920000000000000000085e480000000000000000011fc9000000000000000000004ef24000000000000000000000a7e00000009141270014f0000000000000000cbe0f19e44d245270014f249c00f3cd24293800af9205270017f249c01a3cd24293800af920a4e002de480a4e0031e4805270019f24493800af806df9a485270015f24149c005bc90149c0063c900527001af24029c4833806e79a48a4e0029e48293800b79205270017f240293800cf9200527001bf24016e12043808679a48a4e0029e485270015f240a4e002fe480a4e0031e4805270019f012025c03d7cd245270014f24293800af9205270017f240149c006bc900293800df802400c700fef349149c0053c905270016f240a4e002fe4805270019f240149c006bc900293800df80024001ee0267e692293800a792149c0057c905270016f240a4e002fe480a4e0031e480293800d78000480000029e0279e692293800a7920a4e002de480a4e0031e4805270019f00000004800000001df00fdf245149c0053c50a4e002be28149c005fc0000000000000005cf922824e0029e000000000000000000000000000000000002d7c89a493800a79a249c0057cd09270016f340493800cf9a012293800a7801a79a00639a0035cd0007b9a000000067c900000000df92000000003de4800000000000001b78692293800a79215c9067006800d70071f02a1f0de0f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmpppmpm : Upper 5000000000 1000000000000 154 288 24 4 19533310516 :=
  checkTree dataH72 (by decide +kernel)

def dataH73 : ℕ :=
  0xcaa893800a7aa89a493800a79a4e0079e89a693800a7a2693800a7802b780607aa89a4e0029e89a493800a79a4e0079e89a493800a79a485270015f249c00f7cd245270014f24293800af89249c0053c0203cd24493800af9a493800a7802bf80bf7a269a4e0029e692249c0057cd249c0053c015fd1349270014f349c00f3c03a7c0c37d544d270014f44d249c0053cd27003cf44d245270014f249c00f3cd245270014f24293800af924e00cbe69a4e0029e01efe89a493800a79a485270015f249c00f7cd245270014f24293800af89270066f349149c0053c12238020f9a4924e0029e485734493800af8034780e57a26924e0029e692293800a792149c0057c9270065f349149c0053c249c00fbcd02447001af349149c0053c0001af9a4924e0029e489270015f242b9207734249c005bc0297c08a7d134d270014f349249c0053c9124e002be6938032f9a4924e0029e48493800b7920ce689270015f0093f349124e002be48493800b7920ce4810e68493800b78054fa2689270015f34249c005bcd249c0053c0207c0a83c2163d544d270014f44d249c0053cd27003cf44d249c0053cd245270014f24293800af924e00cbe693805afa2692293800a7924e0079e692293800a78927003df3490a4e002be124e007fe69a493800a780177809e7a26924e0029e692293800a78927003df349149c0053c90a4e002be124e00cfe692293800a792149c0057c12370069f349149c0053c90a4e002be0242b8036f9a4924e0029e488e48339a124e002de00f5e050de89a48a4e0029e493801e79a48a4e0029e485270015f124e00cde692293800a78245270014f0059f3490a4e002be0488e0087e692149c0057c02419c011fcd245270014f0000073e692239215c90671a077004df029df44d245270014f249c00f3cd245270014f124e007be692293800a78249c00ffcd245270014f24293800af812293800a78041f9a48a4e0029e0090ae008de692149c0057c0090670049f3490a4e002be00000ebcd245270014f24293800af80000066f349149c0053c90a4e002be0000001abcd2447242b920ce480970d012e00cbe080fe89a693800a79a489270015f349c00f7cd249270014f24493800af92124e002de6924e0029e0153e692493800a79223920ce481dcd0493800bf804779a4924e0029e48572419c903b92025cd03b804679a4924e0029e488e4857240ee480970d00a7008ff44d249c0053cd0493800bf9a0773404b9a48a4e0029e001878062f81fd78805faa89a4e0029e89a493800a79a48a4e0029e493801e79a4e0119e89a493800a79a249c0057cd245270014f0927003ef349c02dfd1349270014f34249c005bcd245270014f24293800af84938033f9a48a4e0029e0485270015f005bf34911cd124e002be007fe032be89a48a4e0029e493801e79a48a4e0029e249c00f7cd245270014f0493801ff9a485270015f024293800af802e79a485270015f0090ae008de692149c0057c0090670049f34911c90ae48339a09270017f0064f0299f44d249c0053cd245270014f249c00f3cd245270014f24293800af89270066f3490a4e002be09149c0053c016bcd245270014f24293800af8090a4e002be010be692293800a780242b802379a485270015f00000e7cd24293800af800000f3cd246e488e4857240ee34087005ef0368f44d245270014f249c00f3cd245270014f124e007be68249c005fcd245270014f0249c0103cd245270014f009149c0053c0173cd245270014f24293800af8024149c005bc0223cd24293800af8000073e692293800a7800001d79a48a4e0029e0000007de692293800a7800000010fcd000000000ff9a48dc9067240ee48097068053803478212fa26924e0029e692293800a78927003df349149c0053c249c00fbcd245270014f0493801ff9a0249c0067cd245270014f00485270015f005ef349149c0053c000038f349149c0053c0000077e692293800a78000003df349149c0053c00000040f34000000037e692293800a78000000011fc9000000000013f9200000000000a7c900000000000000000000000000000e3e692293800a79205270017f2405270018f2404b80340039c02efc1567d134d270014f349249c0053cd27003cf349249c0053c9124e002be6924e0029e00ffe692493800a79215c906734249c005bc01efcd249270014f2447242b920ce4810e681dc0223cd249270014f2447242b920772404b9200b73408700a2f3490ae4833920439200b706802dc01bbcd24293800af9205270017f240ee4805392006380680000029e0193e89a493800a79a124e002de681dcd021cd00a7340039cd245270014f00032f00f5f055af187ff551349c0053d1349270014f349c00f3d1349270014f34493800af9a4e00cbe89a493800a79a249c0057cd09270016f349149c0053c09270040f349270014f00fdf44d249c0053cd245270014f0927003ef349149c0053c124e007fe6809270019f34012149c0057c00dbcd24293800af924e007be0337e89a249c0057cd245270014f0927003ef349149c0053c124e007fe692293800a7809149c0053c016fcd245270014f00485270015f005ef349149c0053c000038f349149c0053c90a4e002be24493800af8040f814b7a26924e0029e692293800a7924e0079e68493800b79a48a4e0029e0927003ff349149c0053c09270040f349149c0053c0245270014f005cf349149c0053c00006fe692293800a78000039f349149c0053c0000077e692293800a782419c010fc0bf7d1349149c0053c927003cf349149c0053c493801ef9a09270017f349149c0053c09270040f349149c0053c048a4e0029e00b7e68024293800af801b79a00639a48a4e0029e000001e79a48a4e0029e0000007de6800000031e692293800a7800000010fcd245270014f24293800af9205270017f024087009af03caf44d249c0053cd124e002be692293800a78493801f79a48a4e0029e0927003ff340493800cf9a0090a4e002be006de692293800a780000dfcd0007b9a48a4e0029e000000f7cd245270014f0000001ff9a000000035e692293800a7800000002379228a4e0029e000000000137cd24293800af920a4e002de012014e00ebe07dfe89a249c0057cd09270016f3409270018f340249c006bcd245270014f009270042f349149c0053c012293800a7802ef9a00639a48a4e0029e00000e7cd245270014f000001df9a48a4e0029e0000007de692293800a78000000ffcd245270014f000000021f92000000001ff240000000010f9228a4e0029e00000000095e48a370000000000cfc90000000000000000083e4800000000000000000000000018fcd245270014f24293800af9205270017f2405270018f240293800cf80090007b807ff830b79a489270015f24249c005bc90249c0063c900927001af24012293800a7801af9200b72400c724006b92000000a79200000057c9145270014f0000003ef245149c0053c0000007fe4800000019f245149c0053c000000087e48a3700000000afc9000000000093c900000000000017f920000000000000000f7c90000000000000000000133c0d245270014f24293800af920a4e002de48149c005fc90149c0063c900a4e0033e0000480000005fc0503c1607cd249270014f2447240ee4810e4809724016e4800d724001ee48000000b792000000035e4800000001df240000000010f9200000000023f24000000000014f92000000000000033f240000000000000038f240000000000000000000014bc00d245270014f24293800af9205270017f2405270018f0000001200000001bf00f6f0402f44d249270014f002ef3491b92249c0057c00fbcd24472419cd09270016f0052f3490ae481dc9012e68124e0031e00d7e692293800a792149c0057c90672404b9200b71a025c02afcd245270014f240a4e002fe481dc9012e48018e0d0031c02d3cd245270014f24293800af920a4e002de481dc9012e4802dc0680073806ff9a48a4e0029e48293800b7920293800c79200527001bf2400293800ef80048000000b7808c79a48a4e0029e48149c005fc900a4e0033e480293800d79200527001bf2400527001cf000012000000035e02a5e692149c0057c905270016f2405270018f240149c006bc0000000900000000022f0105f44d249c0053cd124e002be68493800b79a0493800c79a025cd005b9a001ce68000000b7920000000077c9000000001ef34911c0680970030f01c4f097cf2ab8f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmpppmpp : Upper 5000000000 1000000000000 14 24 24 5 4739195674 :=
  checkTree dataH73 (by decide +kernel)

theorem stepHmpppmp : Upper 5000000000 1000000000000 14 24 24 4 24272506190 :=
  join (i := 4) (d := 14) (s := 24) (c := 24) (a := 4739195674) (b := 19533310516) (by decide) stepHmpppmpp stepHmpppmpm

theorem stepHmpppm : Upper 5000000000 1000000000000 14 24 3 3 32578744637 :=
  join (i := 3) (d := 14) (s := 24) (c := 3) (a := 24272506190) (b := 8306238447) (by decide) stepHmpppmp stepHmpppmm

def dataH74 : ℕ :=
  0x3aeb2a93800a780177b2caa4e0029ecaa893800a7aa893800a7802b7b2aa24e0029eaa2893800a78017780387808e7bacaa4e0029eaa2893800a7a269a4e0029e893801e7aa893800a780537aa8a24e0029e89a693800a7a24e0079e89a4924e0029e693801e79a4924e0029e48493800b79a493800a780407a26924e0029e693801e7809d7aa89a493800a79a4e0079e89a693800a780177804c7813c7b2aa24e0029eaa26924e0029e693801e7a269a4e0029e005de0131eaa289a4e0029e005de8a2693800a7a2693800a7802b78059780d0782947b2aaa4e0029eaa2893800a7aa4e0079eaa2893800a7a269a4e0029e893801e7aa89a4e0029e89a4e0029e00ade01d1eaa2893800a7a269a4e0029e692493800a79a4e0079e89a4e0029e014de89a693800a79a4924e0029e489270015f349270014f007ff349249c0053c909270016f2419cd124e002be0127e89a493800a79a249c0057cd249c0053c01ffc07efd544d249c0053cd27003cf44d249c0053cd124e002be6924e0029e00ffe89a493800a79a349c0057c015fc0553c117fd544d349c0053d1349c0053c015bd134d270014f349249c0053cd249c0053c015bd1349270014f349c00f3c03a3d134d270014f349249c0053c909270016f349270014f0080f349124e002be48571a124e002de00d7e89a493800a79a124e002de6924e0029e0101e03abe89a693800a79a4924e0029e6924e0029e00ade692493800a792249c0057c90ae689270015f0091f349249c0053c911c9067240ee68249c005fc023bcd246e488e4857240ee1a025c0183d1349270014f34249c005bcd03b9a025cd11c0243c0bdfd544d270014f44d249c0053cd27003cf44d124e002be68493800b79a493800a78040fa26924e0029e68493800b79a0773404b9a15c0247d1346e6857349249c0053c0030f006af0236f08aaf65544d270014f44d270014f0056f551349c0053d1349270014f349c00f3d1349270014f34493800af9a370066f44d1b9a4924e0029e693801e78032f80b8faa89a4e0029e89a493800a79a4e0079e89a249c0057cd09270016f346e00d1e89a493800a79a09270017f340ee68097342b80497a2692493800a7801779a15cd349270014f000c3c0277c0947d544d349c0053c00bbd1349249c0053c00bbcd349270014f349270014f0056f00b2f44d349270014f002ef349149c0053c0030f44d249c0053c689270015f0058f00f8f451349c0053d1349270014f349270014f0056f44d249c0053c689270015f0058f44d124e002be688e007fe02afe070be0fe7e2d65ecaaa93800a7aa8a24e0029eaa24e0029e00adeaa289a4e0029e005de89a4924e0029e6924e0029e00ade89a493800a79a4e0079e0181eaa2693800a7a26924e0029e693801e7a2693800a78053780eb7aa89a693800a7a2693800a7802b7a269a4e0029e692249c0057cd249c0053c015fd1349270014f349c00f3c03a7d134d249c0053c00bbcd24493800af9215cd124e002be00d3e692493800a792249c0057c90ae34124e002fe0129e89a493800a79a249c0057cd0493800bf9a493800a7805578115faa89a4e0029e89a493800a79a4e0079e89a493800a79a249c0057cd0493800bf9a493800a780557a268dcd1a493800a78017f802c780d4782b47aa8a24e0029e89a693800a7a2693800a7802b7a269a4e0029e692493800a79215cd124e002be00d1e89a249c0057cd27003df00fbf44d349c0053cd249270014f349270014f0056f3491b92239215cd0493800bf8030f9a48dc911c90671a077004bf44d249c0053cd0493800bf9a07734493800af804af810afa26923724493800af801f79a48dc90ae48493800b7802879a48a4e0029e488e483392077240ee00ede692149c0057c90ae483386810e00d1e692293800a7920a4e002de481dc00071f44d249c0053cd124e002be68249c005fcd03b9a025cd0031cd06700d4f032ff551349c0053d1349270014f34493800af9a4e00cbe89a249c0057cd0493800bf9a0773447007df44d249c0053cd124e002be68249c005fcd03b9a025cd0031cd06700d4f44d11cd067349249c0053c0030f006cf02a0f09c7f55134d270014f002ef44d249c0053cd245270014f244724249c005bc01a3d1349270014f24249c005bcd249c0053c0203c04fbd1349149c0053c9249c0053c015bcd245270014f242b92124e002de00d3e692293800a79223920ce240ee00c9e692493800a792249c0057cd09270016f240ee689270015f00bdf0236f44d249c0053cd245270014f249270014f0056f349149c0053c90ae489270015f0068f3490a4e002be48571209270017f006cf3490a4e002be48338240870058f349149c0053c905270016f00017bcd249270014f34493800af9a124e002de48124e0031e6810e342b8069f81acfa2692293800a7924e0079e692149c0057c90293800bf92493800a7804179a48293800b79205270017f12124e002de010de692293800a792149c0057c905270016f04833804b79a48a4e0029e48293800b7804810e00e5e692293800a7920a4e002de0048053803b79a48a4e0029e485270015f240a4e002fe0004800d700a7f349249c0053cd124e002be48249c005fc9021c9012e4802dc90031c90007b9a0770108f0517f44d249c0053cd245270014f24293800af920a4e002de4938047f9a48a4e0029e48293800b78488e00d5e692149c0057c905270016f04857006df3490a4e002be0120770048f349149c0053c90a4e002be48149c005fc009012e013fe692293800a792149c0057c90293800bf800008df349149c0053c905270016f0000000d7e692293800a7920a4e002de00000000075f34909270016f24124e002fe481dc9021c900a724006b92001ce480000015f1a014e0217e0b4feaa26924e0029e693801e7a26924e0029e689270015f34124e002fe6924e0029e0155e89a493800a79a124e002de68249c005fcd021cd124e002be0181e89a493800a79a124e002de68249c005fcd03b9a014e6802dcd048dc0063c03bfd1349270014f34124e002fe68124e0031e6810e68053920035c9000e724000000af9a025c0483cd249270014f24493800af92124e002de48124e0031e4809724029c90031c9000e724001ee48000000b78d005b80b3fa26924e0029e692293800a792493800a7802b79a48a4e0029e000c7cd021cd00a734d249c0053cd124e002be0d067006cf0187f0735f1980f655449c0053d544d270014f44d249c0053cd27003cf44d349c0053c00bbc0303d544d270014f44d124e002be693801efa26924e0029e68249c005fcd03b9a249270014f002ff00aff44d12493800a78017f9a349270014f002ff008cf01e2f551349270014f349c00f3d1349270014f34249c005bcd249c0053c0203d1349270014f34249c005bcd03b9a0439a12493800a7801878061fa2689270015f34249c005bcd0493800bf9a0439a025cd001ae6833806c7a26924e0029e692293800a780061e68339a4924e0029e1a249c0057c0167c03c7c0ecbd544d270014f44d124e002be693801efa26924e0029e689270015f34124e002fe6924e0029e0155e89a249c0057cd09270016f34124e002fe6810e689270015f00c1f44d124e002be68493800b79a09270017f3408734029cd0031cd06700d8f44d124e002be68249c005fcd03b9a025cd005b92001ce480000029e48000000b79a025c046bcd349270014f34493800af9209270017f2404b92014e4802dc9001ae48003dc900000053c9000000033e349149c0053c0000dbc0663d1349270014f349149c0053c4924e0029e00afe692293800a78001979a48a4e0029e0000d7cd005ba26924e0029e48493800b783419c01b7c0703c1eb3d5451349c0053c00bbd13491b8005bd134493800af9a493800a7802bf804dfa2692493800a7801779a48dc0017f3419d1349270014f0d124e002be00b3e01e5e89a4924e0029e005de688e692293800a780031f349149c0053c00034f349149c0053c0000dbd1349270014f34249c005bc1a0ce00dbe0361eaa2693800a7a2689270015f349270014f0057f44d249c0053cd09270016f3419cd11c01ebd1349270014f34493800af9a0ce1a0ce00fbe89a3734473419d10670049f0215f05eaf147cf3ffdf

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHmpppp : Upper 5000000000 1000000000000 2 3 3 4 639793469 :=
  checkTree dataH74 (by decide +kernel)

theorem stepHmppp : Upper 5000000000 1000000000000 2 3 3 3 33218538106 :=
  join (i := 3) (d := 2) (s := 3) (c := 3) (a := 639793469) (b := 32578744637) (by decide) stepHmpppp stepHmpppm

theorem stepHmpp : Upper 5000000000 1000000000000 2 3 3 2 760974577717 :=
  join (i := 2) (d := 2) (s := 3) (c := 3) (a := 33218538106) (b := 727756039611) (by decide) stepHmppp stepHmppm

theorem stepHmp : Upper 5000000000 1000000000000 2 3 3 1 9094307911051 :=
  join (i := 1) (d := 2) (s := 3) (c := 3) (a := 760974577717) (b := 8333333333334) (by decide) stepHmpp stepHmpm

theorem stepHm : Upper 5000000000 1000000000000 2 3 1 0 24718251620909 :=
  join (i := 0) (d := 2) (s := 3) (c := 1) (a := 9094307911051) (b := 15623943709858) (by decide) stepHmp stepHmm

def dataH75 : ℕ :=
  0xcaaa93800a7aa8a24e0029eaa24e0029e00adeaa2893800a7a269a4e0029e89a4e0029e00adeaa2693800a7a2693800a7802b780817aa8a24e0029e89a4924e0029e6924e0029e00ade89a493800a79a4e0079e0181e89a4924e0029e6924e0029e00ade692493800a78689270015f0059f44d249c0053cd11cd249c0053c019bc055fd544d270014f44d249c0053cd27003cf44d249c0053cd0ae688e009fe89a23a22380137808df81ce7aa89a693800a780177a2692493800a79a493800a7802b7a26924e0029e6924e0029e00ade01b5e89a693800a79a4924e0029e34493800af802c79a48dc911c0027f44d124e002be34493800af802cf80a17a2692493800a7801779a48dc002de692370005fcd245270014f00032f349149c0053c00034f44d249c0053cd124e002be683386833803ef80de7aa89a4e0029e89a249c0057cd249c0053c015fd134249c005bcd06734470052f44d249c0053cd124e002be683386833803efa268dcd11cd0674419c0127c07b7c1977d544d270014f44d249c0053cd27003cf44d249c0053cd245270014f000c3cd249270014f1a493800a7802bf806efa26924e0029e689249c0053c00bfcd245270014f00063e692293800a7800069e692249c0057c342b8021780aa7a2692293800a7924e0079e692293800a784924e0029e00b1e681223800d79a48a4e0029e0000d7cd245270014f00000e3cd249270014f24470681dc0153c07b7d1349270014f34493800af9a124e002de692293800a78249c00ffcd245270014f012238021f9a48a4e0029e00006de692293800a7800001d79a48a4e0029e0000003ff34000000007bcd249270014f24493800af9215c0680970082f02def44d124e002be68249c005fcd0245270014f0032f3404b9a00b7340039cd00000053cd0000000073c900000000043e48000000000051e349149c0053c911c9067240ee01a0035c020bc091bd534d249c0053cd27003cf44d249c0053cd09270016f349c019bd1349270014f24249c005bcd0671a124e002de012be692493800a792124e002de48249c005fc903b86833805579a4924e0029e489270015f24249c005bc90672408706810e017de692493800a79215c9067240ee03400c70081f34905270016f2419c9012e00680000015f0088f44d249c0053cd09249c0053c00c3cd067340873400c7340000014f44d249c0053cd09270016f0340ee00dfe02b7e0b53e1fc3eaa26924e0029e693801e7a26924e0029e689270015f349c0197d1349270014f34493800af9a09270017f349270014f00aaf44d124e002be68493800b79a09270017f3404b9a249c0057c030bd1349270014f34493800af9a09270017f340873404b9a00639a48a4e0029e000c7c0423d1349270014f34493800af9a124e002de68124e0031e6809734016e6800d7340000014f340000005bcd245270014f0000d3c0633d1349270014f34249c005bcd0493800bf9a0493800c79a025cd005b9a0035cd000e7240000005bc9000000033e4800000006fc900000000022f349149c0053c0000dbc0853d1349270014f34493800af9209270017f3409270018f240249c006bc900a734016e4800d7240000014f24000000af920000000c792000000035e48000000039e1a48a4e0029e00000e7c0933cd246e488e483392025c900a724006b92000f7240000014f240000000cf92000000001ff2400000000004fe48000000000002df00d245270014f000000008be03f3e692293800a792149c0057c90293800bf920293800c79200a4e0035e4800a4e0039e48000a4e0041e480005270021f240000a4e0047e480000293801379200000001bf2400000001cf240000000008bc000024000000000002cf02cdf226924e0029e692293800a7924e0079e6920a4e002de249270014f0059f349149c0053c905270016f09124e002be0107e692293800a792149c0057c09067006df3490a4e002be009021c012bcd245270014f24293800af920a4e002de0048097009ef3490a4e002be000120035c015bcd245270014f24293800af800000006ef3490a4e002be000000000050f089a249c0057cd0493800bf9a0773404b9a00b734001ee680000029e4800000006fc9000000003be4800000000000afc1a4924e0029e48572419c903b92025c01a48a4e0029e00000e7c0337c097fc1b67c560fd9551449c0053c00bbd544d349c0053c00bbd134d270014f44d270014f0056f00b2f551349270014f34693800af802bfa26924e0029e688e6857004ff44d349c0053cd249270014f349c00f3cd249270014f000c3d134493800af9a37003ef0114f01fcf551349c0053d1346e68d249c0053c00bfc0163d134473419cd249270014f000c3c01b3d134493800af9a15cd03b9a025cd249270014f00032f00aef44d349c0053cd1a493800a78017f9a1a249c0057c00c7cd03ba26924e0029e689270015f1a15c01a7c051bc0cdbd544d270014f44d249c0053cd27003cf44d249c0053cd09270016f346e00cfe89a493800a79a124e002de68249c005fcd012e692293800a780061e01b9e89a249c0057cd0493800bf9a07734029cd001ae692293800a780019780717a26924e0029e689270015f34249c005bcd03b9a014e6802dcd0007b9200000017f2400000018f349149c0053c00034f017bf44d124e002be68249c005fcd03b9a025cd005b92000f7240000014f240000005bc9000000003be1a48a4e0029e00001c780c2fa2692493800a79a4e0079e692372447001379a48dc000c79a48a4e0029e00033f349149c0053c90a4e002be0000bfe692293800a7800001d7a26924e0029e68493800b79a0ce6810e68018e3408700abf0283f089ef54d249270014f349c00f3cd249270014f34493800af9a4e00cbe69a493800a79a249c0057c90493800bf9a493800a7805579a4924e0029e489270015f34249c005bc90249c0063c9012e689270015f00ebf349249c0053c9124e002be48249c005fc9021c9012e4802dcd0493800bf8076f9a489270015f2419c903b9204392014e48018e4800739a025c0317cd249270014f24493800af9215c903b9204392025c90031c90007b9200000057c6802dc0463cd246e488e48339204392014e48018e48003dc0d000e700b2f349149c0053c905270016f240293800cf9200293800e79200149c0077c9000e700024000000003fe027fe692293800a7920a4e002de48149c005fc900a4e0033e480293800d780000002400000000000abc04dfc89a493800a79a249c0057cd245270014f0927003ef3409270018f349149c0053c00034f349149c0053c00006fe692293800a78000039f349149c0053c000000fbcd00000000083c900000000022f0692249c0057c90493800bf92077240872404b9200b724006b92000000a780d245270014f000d000e70052f0159f03e1f0cecf655449c0053d544d270014f44d349c0053c00bbc01c3d544d249c0053cd27003cf44d249c0053cd124e002be688e00cfe89a693800a79a23a2349270014f002ff0081f0166f551349c0053d1349270014f349270014f0056f44d124e002be68339a238028fa26924e0029e689270015f342b9a0773404b9a0ce0145e89a3734473419d1349270014f00063e00f9e0487e8a2693800a7a26924e0029e693801e7a2689270015f34249c005bcd249c0053c0207d1349270014f34249c005bcd0493800bf8d0ae012be89a249c0057cd0493800bf9a0770d03b804179a4924e0029e489270015f24249c005bc90672408703404b806079a4924e0029e488e4857240ee4810e034006b804a7a268573419cd021cd0031cd0007ba26924e0029e0340ee008de0195e0959e89a4924e0029e005de692493800a79215cd124e002be00d1e69237242b8d0493800bf802979a48a4e0029e488e485700053f349149c0053c905270016f00d005b803af9a48a4e0029e485270015f24149c005bc000115e692149c0057c0000480000005fc01afcd24293800af800000000027f91349270014f34493800af9a09270017f340873404b9a00639a001ce48000000b7920000000c792000000001ff06923724472419c00d000e70059f01d6f0585f655449c0053d544d270014f44d270014f0056f54d349270014f349c00f3cd349270014f1a249c0057c0163d134493800af9a37003ef0114f44d349c0053d1349270014f349270014f0056f4434493800af8018f9a4924e0029e00033f44d249c0053cd124e002be68339a15c01ebc06cbd134d270014f349249c0053c6924e0029e00afe692493800a792249c0057c0059f349249c0053c911c0020f9a488e0001bf349149c0053c90a4e002be0000bfe89a124e002de68339a0438692493800a78000cfc027fc0ac3d1349270014f344924e0029e005fe692293800a780031f349149c0053c00034f349149c0053c0000dbcd245270014f0000073e6800000019f2400000000024f1a4924e0029e489270015f242b920772408700692293800a78000039f00e3f02f2f551449c0053d134d270014f44d270014f0056f44d349c0053cd11d11a493800a78017f8040fa268dcd11cd06744d249c0053c34470040f008bf44d1b9a239a0ce6810e68018e880d03b800f7804afa26924e0029e689270015f34124e002fe6809734016e68007392000000067c9000000001ef1a00340039c00a7c0597d544d249c0053cd11c00fbd1349270014f34473419cd0670062f44d249c0053cd11cd067340871a043803cfa26924e0029e689270015f34124e002fe01a006380507aa89a493800a79a37003df44d249c0053c34470040f44d249c0053cd11c1a0770054f349249c0053c9124e002be00017bd544473419cd03b9a025d1346e688e683391349270014f00032f007ef00e2f027bf049ef08a0f1204f20f4f3d22f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmmmmm : Upper 5000000000 1000000000000 243 364 1 1 10758633168 :=
  checkTree dataH75 (by decide +kernel)

def dataH76 : ℕ :=
  0x19555270014f655449c0053d5449c0053c015bd9551270014f551349c0053d1349c0053c015bd544d270014f44d349c0053d127003cf007ef012af655449c0053d544d270014f44d249c0053cd124e002be6924e0029e00ffe89a493800a79a693800a7802b78095faa89a493800a79a4e0079e89a493800a79a249c0057cd249c0053c01ffd134493800af9a124e002de3447006af44d249c0053cd11cd11c013bc0727d544d270014f44d249c0053cd349c0053c015bd1349270014f34473447004ef44d1a4e002be685744d249c0053cd1b801ef8048f80cff827efb2aa2693800a7a2693800a7802b7a289a4e0029e89a493800a79a4e0079e89a249c0057cd09270016f349270014f0081f44d249c0053cd1b801ef80b27a289a4e0029e89a493800a79a4e0079e89a493800a79a249c0057cd0493800bf9a493800a780557a26924e0029e689270015f34124e002fe1a0ce012de89a493800a79a0ce688e00a1e0495e89a693800a79a489270015f349c00f7d134493800af9209270017f349270014f0082f349249c0053c9124e002be48493800b7920771a124e002de017fe692249c0057c909270016f2419c903b8681dc024fcd249270014f24493800af92124e002de48339204383404b805ffa26924e0029e689270015f342b9a07734029cd246e00063c02f7c10cfd544d270014f44d249c0053cd11c00fbd134493800af9a0ce68570052f44d249c0053cd124e002be68573408734029cd06700a4f44d349c0053cd249270014f349270014f0056f349249c0053c0030f349249c0053c000cbd1349270014f34493800af8d11c01a3c067bc0d43c2fc7d544d349c0053c00bbd1349249c0053cd249c0053c015bd1349270014f349c00f3c0303d134d270014f349249c0053cd249c0053c015bcd24493800af8d124e002be00b3e89a493800a79a124e002de6924e0029e0101e0333e89a4924e0029e005de692493800a79215cd124e002be00d1e692493800a79215c68249c005fc01afcd2447242b920ce000f3d1349270014f34493800af9a09270017f3404b9a238053f81277a269a493800a7801779a488e485734124e002fe00a5e6923724472419c681dc012fcd245270014f242b920ce0d012e00d3e692293800a7920a4e002de0000c1e89a249c0057cd0493800bf9a07734029cd001ae68338057781607a26924e0029e692293800a7924e0079e692293800a7920a4e002de489270015f0081f3490a4e002be485712124e002de00d7e692293800a79205270017f0481dc01bfcd245270014f24149c005bc0005ef349149c0053c905270016f240a4e002fe00008cf349149c0053c90a4e002be0000019bcd245270014f24293800af80000001b3d1349270014f34249c005bcd0493800bf9a07734029cd005b92000f724000000af920000000c79a48a4e0029e0001a780bdf82d87a26924e0029e692293800a78927003df349149c0053c90a4e002be12493800a78040f9a48a4e0029e485270015f0488e00d5e692149c0057c04833802379a48a4e0029e485270015f00240870073f349149c0053c905270016f0009012e00efe692293800a792149c0057c000000d1e692293800a780000000049f245149c0053c0000000000015bc692493800a792249c0057c909270016f2409270018f240872404b920063920035c90007b920000002de0d245270014f00000e3c066fc17c7d544d270014f44d124e002be693801efa2689270015f34124e002fe681dcd12493800a78017f80587a26924e0029e689270015f34124e002fe681dcd012e68018e692293800a780031f0107f44d249c0053cd124e002be68493800b79a09270017f3408734029cd000e7240000002fe681dc04bbd1349270014f34249c005bcd0493800bf9a0439a025cd0031c90007b92000000a7920000002de48000000007fc692293800a780000dfc06c3cd249270014f24249c005bc90493800bf9204392025c9005b92006392001ce480000029e480000005fc0d245270014f000001df80cdfa269a4e0029e692493800a79a4e0079e692371a124e002de0081e692493800a792239215c6833803179a4924e0029e488e00085e692149c0057c905270016f0000c1e680073a268493800b79a0ce681dcd005b9a001ce880d03b800f7805c7817c7850ff8efdfaa89a4e0029e89a48a4e0029e493801e79a4e00c9e89a493800a79a48a4e0029e493801e79a48a4e0029e249c00f7cd2700ddf44d249c0053cd245270014f124e007be692293800a78493801f79a048dc0067cd244734493800af801ff80a8fa2692293800a7924e0079e692293800a78927003df34124e002fe68091b800d79a48a4e0029e00006de692493800a79223920ce68493800b7803d780ec7a26924e0029e692293800a78927003df34124e002fe692293800a7812293800a7802d79a48a4e0029e024293800af802e79a48a4e0029e000037f349149c0053c00000ebcd245270014f000000f3cd2447242b920ce1a0438027f816a7a26924e0029e692293800a78927003df349149c0053c249c00fbcd245270014f0249c0103cd245270014f0090a4e002be00bbe692293800a780120a4e002de00c1e6800d734001ee6800000019f34000000037e480000000001379a48a4e0029e488e48339204381a00b7007ff0367f44d249c0053cd124e002be692293800a78493801f79a0493800c79a48a4e0029e0249c0107cd00485270015f0036f3400c7349149c0053c00000ebcd0000002be692293800a7800000081e692293800a78000000045f340000000008bc9141270014f0000000000029f8d24293800af9215c903b8034006b8039f81eafa2489270015f24249c005bc90493800bf920493800c7920249c0067cd00927001af34009149c0053c00dbc9001ae48003dc900000053c900000016f240000002fe4800000031e4800000006fc9145270014f0000000113c9145270014f0000000046f240000000008bc90000000000005be4800000000000000000000000061f03490a4e002be48149c005fc900527001af000034000000037e018fe09bde692293800a792149c0057c903b92025c9005b92006392001ce480000029e480000005fc900000001af24000000003fe48000000001179200000000004de4800000000000afc9000000000000001bf920000000000000001e79200000000000000000000000b5e001a48a4e0029e485270015f24149c005bc90293800bf80000000009000000000093c0427c116fc89a693800a79a48dcd124e002be007de69223920ce68493800b7802979a48572419c9021cd0493800bf803479a48dc90ae481dc900a724016e6810e00f5e692239215c9021c9005b920035c9000e71a00b7009df349149c0053c9067240ee480972400c7240039c1a0035c02dbcd24293800af920a4e002de48149c005fc900a4e0033e4802dc9000e700340000005bc0453cd245270014f24293800af920a4e002de48149c005fc900a4e0033e480149c006fc9000527001ef24000a4e003fe0001200000000e780d5f9a48a4e0029e485270015f240a4e002fe480a4e0031e480149c006fc900149c0073c0000012000000003de02ade48000000000000000000000000000000000089f11349270014f34249c005bcd245270014f0493801ff9a48a4e0029e0485270015f005bf349149c0053c0242b8022f9a0035cd0007b9a48a4e0029e000000107cd245270014f00000000025f9228a4e0029e0000000000287844d124e002be68249c005fcd03b9a0439a014e68007392000000a7920000002de48000000039e06923724472419c00d000e70059f01a4f047af0ce9f2593f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmmmmp : Upper 5000000000 1000000000000 81 121 121 2 19124806262 :=
  checkTree dataH76 (by decide +kernel)

theorem stepHpmmmm : Upper 5000000000 1000000000000 81 121 1 1 29883439430 :=
  join (i := 1) (d := 81) (s := 121) (c := 1) (a := 19124806262) (b := 10758633168) (by decide) stepHpmmmmp stepHpmmmmm

def dataH77 : ℕ :=
  ((0x759551270014f551449c0053c00bbc01c3d9551270014f551349c0053d144d270014f002ef0070f55134d270014f44d270014f0056f551349c0053d127003cf00c0f0186f655449c0053d544d249c0053cd349c0053c015bd134d270014f44d270014f0056f00daf551349c0053d1349270014f34493800af9a370066f44d249c0053cd124e002be68339a48dc002de0127e89a4924e0029e005de69237000b79a6924e0029e349270014f0057f00ddf0240f551449c0053d1349249c0053c00bbcd349270014f349c00f3c0263d1349249c0053c00bbcd11d1349270014f34493800af9a493800a7803ff8075faa89a493800a79a4e0079e89a493800a79a249c0057cd249c0053c01ffd1349270014f3447003ef013bf0328f06acf65544d270014f002ef551349c0053d1349270014f34493800af9a370066f44d1b9a4924e0029e693801e78032f8090faa89a4e0029e89a493800a79a4e0079e89a493800a79a124e002de68dc019fd1349270014f34493800af9a09270017f3404b9a238053fa2692493800a7801779a48a4e0029e001879a6924e0029e34493800af802c7807c781607aa89a4e0029e89a493800a79a249c0057cd270065f44d124e002be68249c005fcd021cd09249c0053c00c3c02cbd1349270014f34493800af9a09270017f340873404b9a00639a0ce01abe89a493800a79a249c0057cd09270016f3409270018f3404b9a00b734001ee480000005fcd245270014f00019f80b37a26924e0029e692293800a780061e68339a48a4e0029e00033f44d249c0053cd09270016f0d0ae00d7e0295e0a5deaa269a4e0029e005de89a6924e0029e005de89a493800a79a493800a7802b780597a2692493800a79a493800a7802b79a4924e0029e000c7d1349270014f1a249c0057c0163c0487d1349249c0053c00bbcd246e000bf9a0ce6810e69a493800a79a249c0057cd0ae1a0ce00f9e0253eaa2693800a7a26924e0029e6924e0029e00ade89a493800a79a15cd11c013fd1349270014f34249c005bc3419c01b3d1346e688e68573419c0123c075fc15afc3c4bd9551270014f551349c0053d1349270014f349c00f3d1349c0053c029bd544d270014f44d124e002be68493800b79a493800a78040fa26924e0029e689270015f34249c005bcd03b9a249c0057c02f7d1349270014f34493800af9a4924e0029e005de0133e0483eaa26924e0029e693801e7a26924e0029e689270015f349c0197d1349270014f34493800af9a124e002de68249c005fcd249c0053c0353d1349270014f34493800af9a124e002de68124e0031e6809734493800af8075f9a6924e0029e689270015f34124e002fe4810e680973400c7240039cd0246e0033e0215e89a493800a79a124e002de681dcd249270014f1a249c0057c0163c035fc12ffd544d270014f44d124e002be693801efa26924e0029e689270015f34249c005bcd27008ff44d249c0053cd09270016f34124e002fe681dcd124e002be017fe89a249c0057cd09270016f34124e002fe6810e4802dcd09270016f00d9f34d249c0053c909270016f24124e002fe4810e4809724016e4800d7240039cd021c042bcd249270014f24493800af9209270017f240ee4809724016e48018e48007392000f71a00b70126f44d249c0053cd124e002be68249c005fcd021cd005b9a4924e0029e00065e01e7e0c83e89a4924e0029e693801e79a4924e0029e489270015f349270014f007ff349249c0053c909270016f240ee689270015f0094f349124e002be48249c005fc903b920439a124e002de0157e692493800a792124e002de48339204392025c900a7340ee0179e692493800a792249c0057c909270016f2419c9021c9012e4802dc9001ae6810e0201e692493800a79223920ce4810e480539200b7240039c3400c700c5f3490a4e002be4857240ee4810e48053920035c900000016f01a000000a78076f9a48a4e0029e485270015f240a4e002fe480a4e0031e480972400c7240039c90000002be006800000031e02a5e89a493800a79a124e002de68249c005fcd01237001af3404b9a0035cd00000016f340000000cf9a4924e0029e48570340870057f01a1f0929f44d349c0053cd249270014f349270014f0056f349124e002be48339a124e002de00d7e69223920ce481dcd0493800bf803379a4924e0029e48572419c9021c9012e681dc0237cd246e488e483392025c9005b920035c90007b9a014e015be692239215c9021c900a72400c7240039c34016e0139e692293800a7920a4e002de48149c005fc9021c9012e4802dc90007b80680000015f010df349149c0053c905270016f2405270018f240149c006bc900293800df9200293800e792000527001ff0002400000001cf0180f349149c0053c90a4e002be480a4e0031e480293800d79200293800e79200149c0077c000012000000003de02afe48a024e002de000000000000000000397a26924e0029e689270015f34124e002fe6809149c0053c00cfcd012e6800d7340039cd000000063c9000000000ff9200000000087c692493800a79223920ce481dc06802dc01ffc08e7c2a5bd544d270014f44d249c0053cd349c0053c015bd1349270014f344924e0029e005fe68489270015f0031f349249c0053c9124e002be6924e0029e00ffe0293e89a48a4e0029e493801e79a48a4e0029e12493800a7802c79a0488e0035e692293800a7800035f349249c0053c911c3419c014bc067fd1349270014f349149c0053c927003cf34249c005bcd245270014f048dc0103cd021cd005b9a48a4e0029e000003bf349124e002be0681dc011bc0743d1349270014f349149c0053c927003cf34249c005bcd0493800bf9a48a4e0029e024293800af802e79a48a4e0029e00006de6800d7349149c0053c000001ef9a000000003de480000000008fcd2447242b920ce481dc0d005b8033f816dfa26924e0029e689270015f34124e002fe68048a4e0029e0069e680539a00b7340039cd0000002be6800000031e480000000041e48000000000029f240000000000000000000014bc692293800a79215c903b9204380340039c021fc0b67d544d270014f44d249c0053cd27003cf44d249c0053cd09270016f34124e002fe6924e0029e0157e89a493800a79a124e002de68339a0439a014e683380537a26924e0029e689270015f34124e002fe681dcd012e48018e340ee01ade692493800a792249c0057c909270016f2419c9021c900a724016e48007386802dc041fcd249270014f242b92077240872404b92006380d000e700b2f44d1b9a48a4e0029e000c7cd245270014f00032f349149c0053c0001af9a48a4e0029e00001c7a26924e0029e68339a0770d021c01a7c06cbc1a23c4813cd193d5451270014f44d349c0053d1349c0053c015bd134d249c0053c00bbcd249270014f244734493800af8033fa26924e0029e689270015f349c0197c04f3d134d270014f3491b92249c0057c00fbcd246e488e48493800b780 <<< 20352) +
      0x27f9a48dc90ae48339a09270017f0063f44d124e002be68493800b79a09270017f349270014f00acf021af44d249270014f002ef3491b92249c0057c00fbcd246e485734249c005bc0143cd2447242b9207734124e002fe00cbe69223920ce4810e480971a04380337a26924e0029e689270015f34249c005bcd0249c0063cd021cd124e002be01d5e05dfe89a48a4e0029e4924e0029e00ade692149c0057c906724249c005bc01afcd24149c005bc90672408724124e002fe0103e692293800a792149c0057c90ae4810e12025c024fcd245270014f24149c005bc90149c0063c9012e04802dc02d3cd245270014f24149c005bc90149c0063c900a4e0033e48053809001ae01cbe89a493800a79a249c0057cd09270016f3409270018f3404b9a006392001ce68338083782837a26924e0029e692293800a792149c0057c9270065f3490a4e002be48293800b79204392249c0057c025bcd245270014f24149c005bc90149c0063c2419c0263cd24293800af9205270017f2405270018f04810e013be692293800a792149c0057c90293800bf920149c0067c900527001af02404b807b79a48a4e0029e48293800b79205270017f2405270018f240149c006bc0120035c03f7cd245270014f24293800af9205270017f240149c006bc00240039c0353cd24149c005bc90293800bf920293800c78000048000000b78061fa26924e0029e689270015f34249c005bcd0249c0063cd012e6802dc9001ae48003dc90000002be48000000b79a025c05d7c2047d1349149c0053c927003cf349149c0053c905270016f249c019bcd245270014f24149c005bc90293800bf89249c0053c02b3cd245270014f24293800af9205270017f240293800cf8488e0183e692293800a792149c0057c90293800bf920293800c781207700c5f3490a4e002be48293800b79205270017f240293800cf809021c032bcd24293800af920a4e002de480a4e0031e4805270019f00480538067f9a48a4e0029e485270015f24149c005bc900a4e0033e0004800d700d3f3490a4e002be48293800b79205270017f2405270018f240293800cf800048003dc041bcd245270014f24149c005bc90149c0063c0000002400000001cf00cef245149c0053c50a4e002be28293800b7800000000000000b4f44d249c0053cd09270016f2409270018f240493800cf92014e48018e4800d7240039c900000053c90000002be4800000000f78d005b80d6f8535fa26924e0029e692293800a7924e0079e692149c0057c493801f79a48a4e0029e0927003ff3490a4e002be04938020f9a48a4e0029e485270015f009149c0053c0217cd24293800af920a4e002de0048149c005fc0233cd245270014f24149c005bc90293800bf80090149c0063c02e3cd245270014f24293800af9205270017f0004809700a2f349149c0053c90a4e002be000000cfe692293800a792149c0057c0000003579a48a4e0029e485270015f240a4e002fe000000097f349149c0053c905270016f000000000e7e692293800a792149c0057c00000000000081f245149c0053c505270016f000000000000021bc9000000000000000000000000000000000000000000000000000000000000000000000453c349249c0053c90ae4833920772404b92014e4800d7240000005bc9000000033e48000000039e480000000008fc0692149c0057c000001f780def85447a26924e0029e68493800b79a48a4e0029e0927003ff349149c0053c04938020f9a48a4e0029e0124e0085e692293800a780249c010fcd24293800af8012293800a7802ff9a48a4e0029e485270015f000905270016f008bf349149c0053c000003cf349149c0053c000000fbcd245270014f24293800af8000000d3e692149c0057c00000010fcd245270014f000000008be692293800a78000000002579a48a4e0029e485270015f0000000003a79228a4e0029e285270015f00000000001e7c9145270014f14293800af800000000001f3c914093800af8000000000002bf922824e0029e000000000000005ff240000000000000000000000afe01a48a4e0029e48149c005fc900a4e0033e480293800d79200527001bf2400293800ef92000527001ff24000149c008bc9000000063c900000000df92000000001079200000000045e0001a48a4e0029e00000000127c0ab7c2a87caa26924e0029e693801e7a26924e0029e689270015f34249c005bcd27008ff44d249c0053cd124e002be68249c005fcd021cd124e002be017fe89a493800a79a124e002de68249c005fcd012e680539a124e002de01b1e89a493800a79a249c0057cd0493800bf9a0249c0067cd00a73400c734006b9a09270017f0121f44d249c0053cd124e002be68493800b79a0493800c79a0249c0067cd00a73400c7340039cd00000053c90000000bf9a02447001bf01a4f44d124e002be68493800b79a09270017f340493800cf9a0124e0035e6802dcd001ae480000029e48000000b7920000000c792000000035e692293800a7800035f0204f349249c0053c9124e002be48493800b79209270017f2409270018f2404b9200b72400c7240039c90000002be480000005fc9000000063c9000000033e48000000000137920000000000001879a48a4e0029e0000075e055fe692493800a79215c90672408724029c9005b92000f7240000014f240000002fe4800000001df2400000000047e48000000000051e480000000000000071e0d0000000bf810f79a48a4e0029e48293800b79205270017f240293800cf92025c900a72400c7240000014f24000000af920000000c79200000000e792000000001ff2400000000009bc90000000000000036f00692293800a78000000045f02b7f3490a4e002be48293800b7920293800c79200a4e0035e480149c006fc9000a4e003be4800293800f792000527001ff240005270020f24000149c008bc90000149c0093c9000002938013f92000000a4e0055e0000000000900000000000000000004af0318f11349249c0053c00bbcd245270014f244724249c005bc01a3cd245270014f242b9207724124e002fe00fbe69223920ce4810e340ee00a1e692293800a792149c0057c90672404b834029c025fcd24293800af9205270017f2408701200638045f9a485270015f24149c005bc90149c0063c900a4e0033e480149c006fc00900000053c0447cd245270014f24293800af9205270017f2405270018f240293800cf9200a4e0035e000090000000bf80a1f9a48a4e0029e485270015f24149c005bc90293800bf8000002400000000ef807a792281270015f00000000000000000000007ff11349270014f349149c0053c493801ef9a48a4e0029e124e007de6812293800a7801979a014e692293800a780000dfcd245270014f000000f3cd245270014f0000000113cd00000000022f089a249c0057cd09270016f34124e002fe6810e680539a006392000000a7920000002de4800000019f069237003400c70035f0191f03fef0b2ef1dedf522af)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmmmp : Upper 5000000000 1000000000000 27 40 40 2 52191971496 :=
  checkTree dataH77 (by decide +kernel)

theorem stepHpmmm : Upper 5000000000 1000000000000 27 40 1 1 82075410926 :=
  join (i := 1) (d := 27) (s := 40) (c := 1) (a := 52191971496) (b := 29883439430) (by decide) stepHpmmmp stepHpmmmm

def dataH78 : ℕ :=
  0x1544d270014f44d249c0053cd27003cf44d249c0053cd245270014f249c00f3cd245270014f24149c005bc9249c0053c0203cd249270014f349c00f3c058bd1349270014f349149c0053c90a4e002be4938032f9a48a4e0029e48293800b789124e002be0105e692149c0057c120ce0089e692249c0057c909270016f2419cd124e002be0129e047be89a48a4e0029e493801e79a48a4e0029e249270014f0057f349149c0053c24493800af802cf9a48a4e0029e48293800b782419c01b7cd24293800af804810e0093e692493800a792249c0057c909270016f2419c9021cd09270016f00d1f02f1f44d24293800af924e007be692293800a792149c0057c493803379a485270015f0488e0085e692293800a7920a4e002de04857006df3490a4e002be48293800b78048338038f9a485270015f24149c005bc004810e00ede692149c0057c905270016f0000065f349249c0053c9124e002be48572419c9012e480539200b73408700d0f0414f44d249c0053cd24293800af924e007be692149c0057c493801f79a48a4e0029e485270015f0493803479a485270015f24149c005bc091b803679a485270015f24149c005bc0242b803879a48a4e0029e48293800b780120ce00e5e692293800a7920a4e002de000018fcd245270014f24293800af8000001a3cd245270014f24293800af920a4e002de00000049f9a48a4e0029e485270015f000000000077f349249c0053c90ae4833920772408724029c9000e7240000014f1a014e01cfe0befe89a493800a79a48a4e0029e493801e79a485270015f124e007de692293800a78249c00ffcd24293800af8124e0083e692293800a78048a4e0029e00b9e692293800a780120ce0091e692293800a7800481dc012fcd24293800af800000f3cd24293800af800000103cd245270014f24293800af80000000dbe692149c0057c0000000049f245149c0053c000000000002af92000000000000000000000000000000000000000000000b3f349249c0053c911c90ae481dc900a724016e48007381a0035c031bc18bfd1349270014f349149c0053c927003cf34249c005bcd245270014f0493801ff9a48a4e0029e0493802079a48a4e0029e0249c0107cd00493800df9a00485270015f0037f349149c0053c00001cf9a48a4e0029e0000075e692293800a78000003df349149c0053c0000007fe692293800a7800000041f349149c0053c000000022f9228a4e0029e0000000004bf245149c0053c00000000013bc9145270014f000000000027f9200000000000a7c900000000000000000000052f24000000000000000000000000000000000000127e0d245270014f24149c005bc90149c0063c900293800df9200149c0077c9001ae4800738001a000000035e02a3e0fc3e692493800a792249c0057c909270016f2412293800a78018f92025c900a724016e48a293800a78000071e48a293800a78000039f245149c0053c00000ebc9146e0000011f920000000c79200000001bf240000000020f245049c0053c0000000024f922824e0029e00000000009de480000000000001979200000000000000d7c9000000000000000000025f92000000000000000000000000000000000000125e0034905270016f240a4e002fe480293800d79200527001bf2400527001cf000000002400000000012f80a0f833379544d270014f44d249c0053cd27003cf44d249c0053cd124e002be6938032fa26924e0029e68493800b79a09270017f349270014f00abf44d249c0053cd124e002be68249c005fcd021cd012e692293800a789249c0053c015fc045bd1349270014f34249c005bcd0249c0063cd021cd00a734006b9a48a4e0029e00065e021be89a493800a79a249c0057cd0493800bf9a025cd00a73400c7340039cd0000002be6800000019f349149c0053c00034f017df44d249c0053cd124e002be68493800b79a0493800c79a0124e0035e680539a00639a001ce480000015f240000002fe480000000d79200000001bf240000000000057e692293800a780000dfc097bcd249270014f24493800af9209270017f2409270018f240493800cf92025c900a72400c724001ee480000029e48000000b7920000000c79200000000e79200000000087c349149c0053c00000ebc09b3cd24293800af920772404b9200b72400c724006b92000000a79200000017f2400000006bc900000000083c90000000000053e0068000000007fc0733cd24293800af9205270017f2405270018f240293800cf9200293800e79200149c0077c9000149c0083c90000a4e0043e48000149c008fc90000149c0093c9000000001ef240000000010f800000245049c0053c00000000000058f02d6f2269a4e0029e692493800a79a4e0079e692249c0057c909270016f349270014f0081f349249c0053c9124e002be4857240ee68493800b78052f9a4924e0029e488e48339207724087340ee0115e692239215c90672408724016e3404b803d79a488e48339204380d001ae00b5e692149c0057c905270016f2408724029c01a000f700a5f349149c0053c90a4e002be480a4e0031e00001200000001bf00c4f349149c0053c0000000000054f226924e0029e692293800a789249c0053c015fcd245270014f0488e0083e692293800a7800069e6802dcd000e73400000001cf2400000000024f226924e0029e68493800b79a0773404b9a00b7340039c90000000bf8692493800a7922380680970059f014bf032ff08a3f1806f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmmpmm : Upper 5000000000 1000000000000 225 403 13 2 29155686966 :=
  checkTree dataH78 (by decide +kernel)

def dataH79 : ℕ :=
  0x32aa24e0029eaa2693800a7a24e0079eaa2693800a7a26924e0029e693801e7a2689270015f34249c005bcd270067f44d270014f0121f551349c0053d134493800af9a4e007be89a493800a79a249c0057cd09270016f349c023fd1349270014f34249c005bcd0493800bf9a077349149c0053c927003cf00e6f44d245270014f249c00f3cd349c0053c01fbc0abbd544d270014f44d249c0053cd27003cf44d124e002be68493800b79a4e00cfe89a493800a79a249c0057cd09270016f3409270018f349270014f00d5f44d124e002be68249c005fcd03b9a0439a014e692293800a784924e0029e00b1e0207e89a493800a79a124e002de68249c005fcd021cd012e68018e68003dcd245270014f00032f0125f44d245270014f249c00f3cd245270014f09249c0053c0163cd02447001af349124e002be485734493800af8034f80b6f82d9faa89a4e0029e89a493800a79a4e0079e89a249c0057cd0493800bf9a493800a780417a2689270015f34124e002fe681dcd124e002be012de89a249c0057cd09270016f3409270018f3408734029cd09270016f00d9f44d124e002be68493800b79a0493800c79a025cd005b9a00639a000f7349149c0053c12370040f0138f44d249c0053cd09270016f34124e002fe6809270019f34029cd0031cd001ae68003dc9000000033e680911c006fc05bbd1349270014f24249c005bcd0493800bf9a0493800c7920124e0035e4805392006392001ce480000029e48000000b7920000000c792000000035e48000000039e692293800a780000dfc0933d1349270014f34493800af9a48a4e0029e124e007de681223800d79a48a4e0029e485270015f0002e79a48a4e0029e485270015f00005ff349249c0053c909270016f068338036f811df85147aa89a4e0029e89a493800a79a249c0057cd09270016f349c023fd1349270014f34493800af9a09270017f3408734493800af805ffa26924e0029e689270015f34124e002fe6809734029cd09270016f00d7f44d124e002be68493800b79a0249c0067cd012e6802dcd001ae68249c005fc03dbd1349270014f34493800af9a124e002de68249c005fcd0124e0033e680539200639a0035c90007b920000002de692293800a7812238021780ddfa26924e0029e689270015f34124e002fe6809270019f340249c006bc9005b9a006392000f724000000af920000002de480000000d79a025c06f7cd249270014f24249c005bc90493800bf920493800c79204392014e4802dc9001ae48003dc900000016f240000002fe4800000019f2400000000047e4800000000000afcd245270014f0000073e04d3e692493800a792239215c903b9204392025c9001ae48003dc90000002be480000000d7920000000010792000000000127920000000000001878349149c0053c000000fbc086fd1349270014f349149c0053c927003cf349149c0053c493801ef9a48a4e0029e485270015f09249c0053c0207cd021cd245270014f24293800af80005ef349149c0053c90a4e002be000018bcd0000000bf9a489270015f24249c005bc90493800bf920770681dc02b7c0d33c3d17d1349249c0053cd27003cf349124e002be48493800b79a4e00cfe692493800a792249c0057c909270016f24124e002fe693805d79a4924e0029e489270015f24249c005bc90249c0063c9021cd124e002be01d5e692249c0057c909270016f24124e002fe4810e4809724029cd0493800bf807779a4924e0029e489270015f24249c005bc90249c0063c9021c9012e4802dc90031cd0245270014f0032f014bf349249c0053c9124e002be48249c005fc90249c0063c9021c900a724016e48018e4800739a025c04dbcd24493800af92124e002de48249c005fc903b92025c900a724016e4800d724001ee480000005fcd005b80a7f9a4924e0029e488e483392077240872404b9200b724001ee48000000b79200000001bf24000000007bc900000000004be68007380ce79a488e48572419c903b92025c90031c9000e724000000af92000000035e48000000007fc9000000000093c90000000000002ef1a000000a780e079a485270015f24149c005bc90293800bf920293800c7920149c0067c900a724006b92000f7240000005bc9000000063c900000000df9200000000087c9000000000093c90000000000002ef00d245270014f000000021f815c79a48a4e0029e485270015f240a4e002fe4805270019f2400a4e0037e4800a4e0039e4800293800f792000149c0087c900002938011f9200000a4e004de48000000039e4800000000f79200000000087c900000000011f9200000000004de000048a293800a780000000004df035ff349149c0053c905270016f240a4e002fe4805270019f240149c006bc900293800df92000a4e003de48000a4e0041e48000149c008fc900000a4e004be4800002938013792000005270027f000000000480000000000001978160fa26924e0029e692293800a7924e0079e68493800b79a048a4e0029e0065e692293800a780485270015f005df349149c0053c01215c011bcd245270014f00000e3cd245270014f000001df9a0000002de692293800a78000000011fc90000000000053e48a093800a780000000000000000d1e692493800a79215c903b9204392025c9005b92006383400c700c5f046bf18c2f44d249270014f349270014f0056f349249c0053c911cd124e002be00cfe6923724472419cd0493800bf803179a48dc911c9067240873409270018f0077f349149c0053c90ae4833920772404b92014e6809700a4f349149c0053c911c9067240ee480972400c724001ee480000015f34016e01d7e692293800a792149c0057c90ae4810e4805392006392000f7240000014f2400000018f24000000007bcd001ae02c9e692293800a79215c903b92014e48018e48007392000f7240000005bc900000001af240000000008bc900000000000a3cd000e70199f349149c0053c905270016f240293800cf92014e4802dc90031c9000e7240000014f240000000cf9200000001bf240000000010f8340000005bc072bcd24293800af9205270017f2405270018f240293800cf9200527001bf2400293800ef92000f724000000af920000000c79200000000e792000000003de48000000001178024000000037e04a3e692293800a7920a4e002de4805270019f2400a4e0037e4800a4e0039e4800293800f792000527001ff24000149c008bc9000000033e48000000039e48000000007fc9000000000093c002400000000ef814179a485270015f240293800cf9200a4e0035e480149c006fc9000a4e003be4800149c007fc9000149c0083c900002938011f920000149c0097c9000002938013f800000012000000000097c0947c9145270014f14149c005bc50293800bf8a0293800c78a0149c0067c500293800df8a00149c0077c00000000000000000000313e226924e0029e692293800a78927003df349149c0053c249c00fbcd0249c0063cd245270014f012293800a7802df9a48a4e0029e012149c0057c0177cd0031cd00000053cd245270014f0000003ef3400000018f34000000037e6800000000049e48a293800a78000000000277920000000000000000107c1a48dc911c90672404b9200b724006b92000f700d245270014f000001df80767825e78b3af9a48a093800a78a4e0079e48293800b7920293800c7920149c0067c9141270014f005270042f2400527001cf245049c0053c002938022f922824e0029e000a4e008de48000a4e0041e48000149c008fc900000a4e004be48a093800a780000149c013fc9000000a4e0053e4800000000f7922824e0029e000000002479200000000045e48a093800a780000000012fc9141270014f000000000027f92000000000000b7c9141270014f0000000000002bf92000000000000065e48000000000000069e48a093800a7800000000000000317922824e0029e000000000000000327922824e0029e00000000000000001a7c90000000000000000008be48a093800a78000000000000000000397922824e0029e0000000000000000000007bf245049c0053c0000000000000000000000084f245049c0053c00000000000000000000000088f245049c0053c000000000000000000000000000004ef9200000000000000000000000000000003e792000000000000000000000000000000000000247c900000000000000000000000000000000000000000053f80000000cdff

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmmpmp : Upper 5000000000 1000000000000 45 78 78 3 62275381289 :=
  checkTree dataH79 (by decide +kernel)

theorem stepHpmmpm : Upper 5000000000 1000000000000 45 78 13 2 91431068255 :=
  join (i := 2) (d := 45) (s := 78) (c := 13) (a := 62275381289) (b := 29155686966) (by decide) stepHpmmpmp stepHpmmpmm

def dataH80 : ℕ :=
  0x759649c0053d9555270014f655270014f0056f655549c0053d5451270014f551270014f0056f655449c0053d5449c0053c015bc040bd9551449c0053c00bbd5451349c0053c00bbd544d270014f44d270014f0056f00b2f55134d270014f44d270014f0056f44d349c0053cd249270014f1a249c0057c0163d134493800af9a493800a7802bf8082faa89a4e0029e89a249c0057cd249c0053c015fd1349270014f34d270014f0056f0103f02a0f655449c0053d544d270014f44d270014f0056f551349c0053d134249c005bcd249c0053c0163d1349270014f34693800af802bf8082faa89a693800a780177a268dcd1a4e002be007de89a693800a79a349c0057d1349c0053c01ffc04b7c0bcbc1b23d9551449c0053c00bbd544d349c0053d1349c0053c015bd544d270014f44d270014f0056f00daf55134d270014f44d270014f0056f44d349c0053cd246e0016f3491b92238009bd134493800af9a15cd124e002be00d3e021feaa26924e0029e693801e79a6924e0029e689270015f342b9a249c0057c0247d134493800af9a693800a7802bf80b378186faa8a2693800a780177a2692493800a7801779a48dc9124e002be007de692493800a792249c0057cd249c0053c01ffc04b7d1349249c0053c00bbcd245270014f12249c0057c0163cd245270014f00032f44d124e002be68493800b78d124e002be0107e0323e89a48a4e0029e4924e0029e00ade692149c0057c0031f3490a4e002be00034f349149c0053c90a4e002be00017bcd349270014f34249c005bcd0493800bf868570096f0219f551349270014f349c00f3d1349270014f34493800af9a493800a7803ffa2689270015f34249c005bc688e00d5e89a493800a79a124e002de681dc3419c01ffd1349270014f34473419cd0670062f0270f07dff655449c0053d544d270014f44d349c0053c00bbc01c3d544d249c0053cd27003cf44d249c0053cd124e002be68339a23803cfa2688e688e004de023beaa2693800a7a26924e0029e693801e7a26924e0029e689270015f349270014f007ff44d249c0053cd124e002be68249c005fc688e0127e89a493800a79a09270017f340ee680971a0ce0129e89a493800a79a15cd03b9a4924e0029e000c7c025fc0c2fd544d349c0053c00bbd1344734349270014f0030f005af44d249c0053cd11cd067349249c0053c0018f804afaa89a4e0029e88d249c0053c00bfcd349270014f00063e89a239a2380137807878131f83bcf89ebfb2aa2693800a7a24e0079eaa2693800a7a26924e0029e69a4e0029e00ade89a693800a79a4924e0029e693801e7a2693800a78053780a97aa89a4e0029e89a48a4e0029e4924e0029e00ade692493800a79a4e0079e0181e89a48a4e0029e493801e79a48a4e0029e12493800a7802c79a0488e0035e692238d124e002be0081e0289e89a693800a79a4924e0029e693801e79a4924e0029e488e485734249c005bc01e7d134493800af9a493800a7802bf80bb781f27aa89a493800a79a693800a7802b7a26924e0029e684924e0029e0061e692493800a79a493800a7802b7806e7a2692293800a7924e0079e692293800a78927003df349149c0053c12370040f340488e0037e692238d09270016f0041f017ff44d249c0053cd245270014f249c00f3cd245270014f124e007be68249c005fcd01223800df9a48a4e0029e0000d7cd000e7349124e002be0d0670044f01e4f44d349c0053cd249270014f24493800af9a493800a7803ff9a4924e0029e48571a124e002de00d5e692493800a79223920ce1a0770065f44d249c0053cd09270016f340ee688e00f7e048fe0e8deaa2693800a7a26924e0029e689270015f349c0197d134493800af9a124e002de692293800a78493801f79a4924e0029e005de01dbe89a493800a79a249c0057cd245270014f124e007be68249c005fcd01223800df9a488e489270015f003ff0155f44d245270014f249c00f3cd09270016f34124e002fe692293800a7800069e692293800a780001b79a48a4e0029e00001c79a488e1a0ce0055e038fe89a493800a79a124e002de68249c005fcd245270014f0245270014f005af3404b9a48a4e0029e000037f349149c0053c00000ebcd245270014f000000f3cd0000000073cd24293800af9215c0d012e00b3e0519e89a249c0057cd09270016f3409270018f340245270014f0034f34016e68018e6800739a00000017f3400000006bc900000000083c90000000000002ef3490a4e002be485700d005b802ef812b7a269a4e0029e692493800a79215cd124e002be00d1e692493800a79215c68493800b7803579a4924e0029e488e4833920771a043803c79a48dc911c9067240ee0d00a70063f349149c0053c911c903b8068018e00dfe89a493800a79a124e002de681dcd00a73400c73491b80018f00c5f0387f0d91f551349c0053d1349270014f349c00f3d1349270014f34493800af9a4e00cbe89a493800a79a124e002de68249c005fcd249c0053c02afd1349270014f34493800af9a09270017f3409270018f3404b9a48a4e0029e249270014f0057f012ef44d249c0053cd09270016f3409270018f34048a4e0029e0067e680539a0035cd24293800af80032f0140f44d249c0053cd124e002be68249c005fcd012293800a78019f9a014e6802dcd000e734000000af9a0000000c79a48a4e0029e485270015f0002e780eafa26924e0029e689270015f34249c005bcd0249c0063cd0124e0033e680245270014f0035f3400c7340039cd00000053cd000000063c90000000073c9000000001ef2400000000004fe6920a4e002de000071e0525e89a493800a79a249c0057cd09270016f34124e002fe6809270019f340245270014f0034f34029cd001ae680000015f240000002fe6800000031e4800000006fc9000000001ef24000000003fe480000000000000000002578d24293800af800003af0311f349124e002be4857240ee4809724029c90031c9001ae480073920000002de4800000031e4800000001df2400000000009bc900000000000017f92000000000000001c780692293800a792149c0057c905270016f00000120000000c780617817afa269a4e0029e692493800a792239a249c0057c019fcd246e48572419cd0493800bf8031f9a488e4857240ee34087004ff349149c0053c911c903b81a014e00d7e692293800a7920a4e002de480a4e0031e00d000e700a5f349149c0053c90a4e002be48293800b780024000000af805af9a48a4e0029e0000000047f44d124e002be68249c005fcd021cd00a734006b9a00000057c900000001af349249c0053c00034f013cf052ff144cf555449c0053d544d270014f449c00f3d134d270014f44d249c0053cd27003cf44d124e002be68249c005fcd249c0053c020bd1349270014f349c00f3c0593d5349249c0053cd27003cf349249c0053c9124e002be68493800b79a493800a78054f9a4924e0029e489270015f24124e002fe481dcd124e002be017de692493800a792249c0057c909270016f2419c9021c6833805d7a26924e0029e689270015f3419cd11c01e7c0d03d134d270014f349249c0053c9124e002be6938032f9a4924e0029e48493800b79209270017f349270014f00abf349124e002be48493800b79209270017f240ee689270015f00c0f349249c0053c9124e002be48493800b792077240872404b9a0ce019fe692249c0057c90ae4833920772404b86805380497a26924e0029e68493800b79a07734029cd246e000bf805678241fa269a4e0029e692493800a79a4e0079e692249c0057c909270016f349270014f0081f349249c0053c911c90ae481dcd0493800bf8046f9a4924e0029e488e4857240ee4810e681dc0227cd2447242b920772404b8680538033f9a485270015f242b9204392014e034006b804479a48a4e0029e48149c005fc90149c0063c9012e00680000015f00cbf44d249c0053cd09270016f340ee6810e680539a001ce68000000b79a48dc00035e020fe0ac5e89a6924e0029e005de69237244724249c005bc013fcd246e488e48339a09270017f0062f349149c0053c911c903b920438d021c01ebcd245270014f2419c903b83404b8035f9a485270015f240a4e002fe4810e01a0035c0237cd245270014f24293800af9205270017f2405270018f240293800cf800480000015f010ef349149c0053c90293800bf8000120000000c7804af9a485270015f24149c005bc00000000000083f44d249c0053cd124e002be68249c005fcd03b9a014e6802dcd00000053c9000000063c900000000df8d245270014f00006be031fe0da9eaa2689270015f34d249c0053c00bbc01c7d1349270014f34493800af9a48a4e0029e000c7cd0d124e002be0063e01c3e89a493800a79a249c0057cd245270014f00032f3404b9a4924e0029e489270015f0d0ae00d5e0261e89a249c0057cd0493800bf9a07734029cd001ae680000015f349249c0053c911c90ae0d021c019bc04ffd134493800af9a124e002de68249c005fcd021cd012e6800d7340000002fe68000000039e4800000000000afcd244700d00a70032f01a6f55134493800af9a493800a7802bfa26924e0029e689270015f3419cd124e002be0125e89a493800a79a249c0057c342b80357a2689270015f34124e002fe681dc1a043804279a4924e0029e489270015f24124e002fe481dc06805380587a268dcd11cd0ae681dcd012e89a249c0057c1a0770045f00b7f03bcf09a1f1ff4f4f1bf

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmmpp : Upper 5000000000 1000000000000 9 13 13 3 2343761606 :=
  checkTree dataH80 (by decide +kernel)

theorem stepHpmmp : Upper 5000000000 1000000000000 9 13 13 2 93774829861 :=
  join (i := 2) (d := 9) (s := 13) (c := 13) (a := 2343761606) (b := 91431068255) (by decide) stepHpmmpp stepHpmmpm

theorem stepHpmm : Upper 5000000000 1000000000000 9 13 1 1 175850240787 :=
  join (i := 1) (d := 9) (s := 13) (c := 1) (a := 93774829861) (b := 82075410926) (by decide) stepHpmmp stepHpmmm

def dataH81 : ℕ :=
  0x32aa24e0029eaa2693800a7a24e0079eaa2693800a7a26924e0029e693801e7a269a4e0029e89a4e0029e00ade01d1eaa2693800a7a26924e0029e689270015f34d270014f007ff44d124e002be68249270014f0031f349149c0053c00067e69237244700137807afa269a4e0029e692493800a79a493800a7802b79a488e34249c005bc0107d134249c005bcd249c0053c0163c0567c0cdfd544d270014f44d249c0053cd27003cf44d249c0053cd0493800bf9a4924e0029e6924e0029e00ade0187e89a493800a79a249c0057cd09270016f349149c0053c12370040f340488e0037e692371a124e002de0081e02b1e89a493800a79a249c0057cd09270016f3409270018f349149c0053c0488e0087e692293800a780001b79a48a4e0029e0000075e69237242b80029f01d9f44d349c0053cd244734493800af801ff9a4924e0029e488e34249c005bc01a7cd246e48570d03b801dfa26924e0029e68493800b79a0773447007bf01dcf069ef551349c0053d1349270014f34493800af9a4e00cbe89a249c0057cd09270016f34124e002fe692493800a78017780637a26924e0029e689270015f34249c005bcd0249c0063cd021cd12249c0057c00c3c0417d1349270014f34493800af9a124e002de68124e0031e680973400c7340039cd245270014f00032f013af44d249c0053cd124e002be68493800b79a0493800c79a0439a014e68018e680000029e680000015f24000000007bcd245270014f24293800af9215c000dbe03e7e89a493800a79a249c0057cd09270016f340493800cf9a012293800a7801a79a00b734006b9a000f7340000000cf9a00000001bf24000000003fe48000000000000035f349149c0053c90a4e002be0000bfe0519e89a693800a79a48dcd124e002be007de692238d09270016f0041f3491b9223920ce000ebcd245270014f242b920ce0680538035f9a48a4e0029e48293800b78000307a2689270015f34249c005bcd021cd00a73400c73419c02b7c0b5fc2debd544d270014f44d249c0053cd27003cf44d249c0053cd124e002be6938032fa2689270015f34249c005bcd0493800bf9a493800a780567a26924e0029e689270015f3409270018f34048a4e0029e0067e68097349149c0053c4924e0029e00afe0295e89a493800a79a09270017f3409149c0053c00cbcd021cd00a7340039cd245270014f0489270015f005af0151f44d249c0053cd09270016f34124e002fe68048a4e0029e0069e680539a00639a001ce68000000b79a000000035e692293800a7800069e0367e89a493800a79a249c0057cd0493800bf9a0249c0067cd00927001af34016e68018e68003dcd0000002be4800000019f24000000037e48000000039e480000000000059e692293800a780000dfc099fd1349270014f34493800af9a09270017f3409270018f340493800cf9a014e68018e68003dc900000016f240000002fe4800000031e4800000019f2400000000ef9200000000045e1a48a4e0029e0000075e0513e692293800a79215c9021c900a724016e4800d7240039c90000002be4800000019f24000000037e480000000021f240000000000016f920000000000000003bf0068000000007fc08dfd1349270014f34911c909270016f0040f34911c90ae0014f9a48a4e0029e488e4857000a5e692293800a79205270017f00017fcd24293800af9205270017f000031f9a485270015f24149c005bc00000cde692293800a780000000049f44d249c0053cd09270016f3419cd021cd00a7340039cd0000002be4800000019f349149c0053c00034f014cf0446f11fef44d349c0053cd249270014f244734493800af8033f9a48dc911c90ae68249c005fc0187cd246e488e4857240873409270018f0076f34911c90ae481dc9012e480539a0249c0067c024bcd245270014f24472419c903b920439200b724006b9200000057cd005b8073f9a485270015f242b920772408724016e48003dc900000053c90000000bf9200000000e79a0035c04d7cd245270014f24293800af920ce4809724029c9001ae48003dc900000053c9000000033e48000000007fc68007380b5f9a48a4e0029e48149c005fc9012e4802dc90031c9001ae48003dc90000000bf92000000067c9000000000ff92000000000027f0d0000002be0385e692293800a792149c0057c905270016f2405270018f240293800cf9200527001bf2400149c007bc900000053c900000016f2400000006bc90000000073c900000000083c900000000004be012000000035e0519e692149c0057c90149c0063c900a4e0033e480293800d79200293800e792000a4e003de48000a4e0041e48000000b792000000035e48000000039e480000000021f2400000000047e002400000000ef813d79a485270015f24149c005bc90293800bf920293800c79200527001bf2400293800ef92000527001ff240002938010f9200005270023f2400002938012f92000005270027f24000002938014f8000000900000000011f815879228a4e0029e285270015f140a4e002fe280a4e0031e2805270019f140149c006bc500149c0073c5000a4e003be000000000000000000006d7c226924e0029e692293800a78927003df34124e002fe692293800a7809270041f340124e0037e692293800a78012293800a7802f79a48a4e0029e00001c79a001ce680000029e692293800a78000003df340000000cf9a48a4e0029e0000000117c9145270014f0000000004af2400000000024f245149c0053c00000000013bc9000000000000006be4800000000000000000091e0349149c0053c90ae48339204392014e4802dc900000053c90000000bf9200000001bf24000000003fe00692149c0057c905270016f0000340000000cf804b780fcf835a78c36fb2aa24e0029eaa2693800a7a24e0079eaa2693800a7a2689270015f349c00f7d1349c0053c029fd544d270014f44d249c0053cd27003cf44d124e002be68249c005fcd249c0053c020bd1349270014f34493800af9a124e002de681dcd021cd09270016f00d2f44d249c0053cd0ae68d249c0053c00bfc020bc0a43d544d270014f44d249c0053cd09270016f349270014f0080f44d124e002be68493800b79a07734493800af804af9a4924e0029e689270015f34249c005bcd0493800bf9a0439a014e685700e7f449124e002be48493800b79209270017f2408724029c9005b92001ce681dc03cbd1349270014f34493800af9a15cd021cd246e000bf8053f8213fa269a4e0029e892249c0057cd27003df349249c0053c9124e002be48493800b79a4e011fe692493800a792124e002de48249c005fc903b9a249c0057c02ffcd24493800af92124e002de48249c005fc903b92014e68493800b7806bf9a4924e0029e489270015f2419c903b92025c900a72400c73408700d3f349249c0053c9067240ee4810e4809724006b86802dc02bbcd242b920ce481dc9012e48018e06800d70086f44d249c0053cd124e002be68249c005fcd012e6802dcd000e7349249c0053c9124e002be0d067006cf0148f067ff44d349c0053cd249270014f349c00f3cd249270014f24493800af9a493800a7803ff9a4924e0029e48493800b7920ce689270015f0093f349124e002be48572419c9021cd0493800bf8048f9a4924e0029e488e48572419c9021c900a734087009ff3491b9215c903b920439200b70d00a7007cf3490a4e002be48572408724029c90031c06800738050f9a48a4e0029e485270015f240a4e002fe4810e4809724016e0068000000b7807a79a48a4e0029e485270015f2405270018f240293800cf9200a4e0035e0000024000000003fe024de89a493800a79a249c0057cd0493800bf9a048a4e0029e0065e680973400c7340000014f3400000018f240000000020f349249c0053c911c0680970058f01e9f0894f44d245270014f249c00f3cd24293800af920a4e002de4938033f9a48a4e0029e485270015f09270067f3490a4e002be48293800b78249c01abcd24293800af920a4e002de048a4e0029e010be692293800a7920a4e002de0120a4e002de0111e692293800a7920a4e002de00240ee00e9e692149c0057c905270016f000003379a48a4e0029e485270015f24149c005bc000004879a48293800b79205270017f0000003679a48a4e0029e48293800b7800000001c7cd245270014f24293800af920a4e002de0000000004ff92288e000000000000043f0349149c0053c911c90672404b92014e4800d724001ee480000029e4800000019f24000000003fe4800000000009fc00692293800a7800001a00000000e7803978100f8466faa89a693800a7a2693800a7802b7a2692493800a79a493800a7802b79a48dc911c004de89a249c0057c6924e0029e00b1e022de89a4924e0029e005de69237000b79a488e000c79a485270015f00033f34d249c0053cd124e002be1a15c01abc058fd1349149c0053c9249c0053c015bcd09124e002be0063e692293800a78000cfcd24293800af800036f3490a4e002be000038f44d249c0053cd09270016f34124e002fe0d0670098f023ef44d249c0053cd245270014f124e007be68246e0031e692293800a78000cfcd245270014f00006be692293800a78000039f34000000af9a00000000045e692493800a79a249c0057c90493800bf9207701a025c02bfc0aabd1349270014f34249c005bcd0493800bf9a0493800c79a0124e0035e680539a00639a000f7240000002fe4800000031e480000000d79200000000e792000000003de4800000000000000079e0692149c0057c90293800bf800006800000000f7804f78189faa89a4e0029e89a493800a79a124e002de688e00d1e89a493800a79a249c0057cd0ae681dcd0ae0119e89a249c0057cd09270016f3408734029cd0031cd06700adf44d249c0053cd09270016f3419cd021cd00a7340039cd0000002be4800000019f349149c0053c00034f014cf3491b92239215c9021c900a72400c724001ee00d00000000df8064faa89a4e0029e89a493800a78d249c0053c015fcd249270014f24493800af868493800b78041f9a489270015f03419c0117cd249270014f2447242b81a025c01a3cd24293800af800000f3d1346e68573419cd021cd00000053d1349270014f0340870046f00cef0337f0793f12eff3337f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmpmm : Upper 5000000000 1000000000000 75 124 4 2 19925699283 :=
  checkTree dataH81 (by decide +kernel)

def dataH82 : ℕ :=
  0x551349c0053d1349149c0053c927003cf349c0193d1349270014f349149c0053c90a4e002be4938032f9a485270015f24149c005bc493803479a4924e0029e6924e0029e00ade031be89a48a4e0029e493801e79a48a4e0029e485270015f249c0197cd24293800af84924e0029e00b3e692149c0057c0911c010fcd249270014f244734493800af8033f81077a26924e0029e692293800a7924e0079e692293800a792149c0057c493803379a48a4e0029e48293800b78246e00d5e692293800a792149c0057c0488e00d9e692293800a7920a4e002de48149c005fc04833804d79a48dc90ae48339a09270017f0063f031bf44d249c0053cd245270014f24149c005bc9270066f3490a4e002be48293800b789270068f349149c0053c90a4e002be09270068f349149c0053c905270016f012238036f9a48a4e0029e48293800b79205270017f0090ae0135e692149c0057c905270016f00240ee00e9e692149c0057c0012025c013fcd249270014f242b92077240872404b9a077008ef045cf44d249c0053cd24293800af924e007be692293800a792149c0057c493803379a48a4e0029e48293800b78493803479a48a4e0029e48293800b7812293800a7804279a48a4e0029e48293800b79205270017f01223804c79a48a4e0029e485270015f240a4e002fe00903b804e79a485270015f240a4e002fe00240870077f3490a4e002be48293800b780012014e00f7e6920a4e002de48149c005fc0000006df34911c9067240ee4810e4802dc68097007cf0594f44d249c0053cd245270014f249c00f3cd245270014f24293800af920a4e002de4938047f9a48a4e0029e485270015f09270067f349149c0053c905270016f04938034f9a48293800b7809149c0053c0177cd245270014f00485270015f005ef349149c0053c905270016f001205270017f008cf349149c0053c90a4e002be48293800b780012025c028bcd24293800af8000001ff9a485270015f000000107cd24293800af800000008be692293800a7920a4e002de0000000000f1e692293800a780000000000055f34911c90ae4810e48053920035c9000e7068018e013fe0df7e89a493800a79a48a4e0029e493801e79a485270015f124e007de692293800a792149c0057c124e00d1e692293800a792149c0057c0493803579a48a4e0029e485270015f00927006bf349149c0053c0090a4e002be00bfe692149c0057c0048293800b7803179a48a4e0029e0000075e692149c0057c000003df3490a4e002be0000007fe692293800a792149c0057c0000003579a48a4e0029e485270015f000000006ff349149c0053c0000000004cf3490a4e002be000000000050f24000000000000bbc90000000000000003af245049c0053c000000000000000000000f7e349149c0053c90a4e002be48149c005fc903b920439200b724006b9200000057c9000000063c0340000005bc057bc21efd1349270014f349149c0053c493801ef9a48a4e0029e124e007de692293800a78124e0081e692293800a7809270041f349149c0053c0249c010bcd245270014f0012293800a7802ff9a000905270016f003bf340000014f349149c0053c90a4e002be0000019bcd24293800af800000103cd245270014f000000042f349149c0053c90a4e002be00000001bbcd245270014f00000000123c9245270014f00000000009be48a149c0057c000000000051f245149c0053c50a4e002be00000000000f7e48a3700000000000079e480000000000000000ffc0d245270014f24149c005bc900a4e0033e480149c006fc900149c0073c9001ae48003dc90000002be4800000019f000d00000001af01a6f0872f3490a4e002be480a4e0031e4805270019f240149c006bc900293800df9200145270014f0037f24006b92000f7240000014f240000000cf9200000001bf2400000000ef92000000001ff2400000000004fe4800000000000afc90000000000005be4800000000000061e48000000000000069e480000000000000039f2400000000000000000048f240000000000000000000000afe480000000000000000000000000006df240000000000000000000000000000000000000000147e4800000000000000000000000000000000000000000000000000c9f0001a48a4e0029e48293800b79205270017f2405270018f2400a4e0037e4800a4e0039e000000000000120000000000002ff0183f0860f245149c0053c50a4e002be28293800b78a05270017f1405270018f140149c006bc500149c0073c5000527001ef140005270020f140002938010f8a00005270023f1400005270024f140000149c009bc5000002938013f8a00000293801478a00000149c00a7c5000000149c00b3c500000002938017f8a0000000293801878a0000000149c00c7c5000000005270032f1400000000293801af8a000000000a4e006de28000000000a4e0071e280000000005270039f140000000000527003cf140000000000149c00fbc5000000000000019f8a00000000000000d7c50000000000000036f14000000000000006fe000000000000000000000000000000001fcbd134d270014f349249c0053cd27003cf349249c0053c909270016f349c019bcd249270014f24493800af9209270017f2409270018f349270014f00d6f349249c0053c9124e002be48493800b79209270017f2409270018f2404b9a124e002de022fe692493800a792249c0057c909270016f240ee4810e480539200b73409270018f0101f349249c0053c9124e002be48249c005fc903b9204392014e48018e4800d7340870104f349124e002be48493800b79209270017f240872404b92014e48018e4800d7240039cd012e0247e692493800a79215c9067240ee4809724029c9005b92000f7240000002fe4800000031e4800000001df34006b80b179a489270015f242b920ce481dc9012e4805392001ce48000000b792000000067c90000000073c900000000011f8d0007b80c279a48a4e0029e48293800b7920149c0067c900a724016e48018e4800739200000057c9000000033e4800000006fc900000000043e01a000000035e03a5e692293800a7920a4e002de480a4e0031e4805270019f2400293800ef92000527001ff240005270020f240000a4e0047e480000a4e0049e4800002938013792000000003de48000000001178000480000000008fc0a7fcd245270014f24293800af920a4e002de48149c005fc900a4e0033e480293800d79200527001bf2400149c007bc9000149c0083c900005270022f2400002938012f9200000a4e004de480000029380157800000048a093800a7800000000013fc0c03c44d249c0053cd245270014f24293800af920a4e002de4938047f9a48a4e0029e48293800b78488e00d5e692149c0057c905270016f04857006df3490a4e002be0120ce008fe692293800a792149c0057c004810e00e9e692293800a792149c0057c000018fcd245270014f24149c005bc00000035f9a48a4e0029e0000000002679228a4e0029e00000000000057f1134493800af9a09270017f340ee6810e680539a001ce680000029e4800000019f2400000000ef92000000000027f0d246e488e4833803400c70056f01def0668f17aaf

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmpmpm : Upper 5000000000 1000000000000 105 192 24 3 31807489491 :=
  checkTree dataH82 (by decide +kernel)

def dataH83 : ℕ :=
  0x3aaaa893800a7aa4e0079ecaa893800a7aa89a4e0029e893801e7aa893800a780537b2aa24e0029eaa26924e0029e693801e7a24e00c9eaa2693800a7a2689270015f349c00f7d1349270014f34249c005bcd06734493800af8049fa2689270015f346e007de02f1eaa2693800a7a26924e0029e689270015f346e00cde89a4924e0029e005de692493800a79a4e0079e0131e02a9e0735ecaa893800a7aa89a4e0029e89a493800a79a4e0079e89a4e0029e014deaa2693800a7a26924e0029e689270015f34249c005bcd249c0053c02a7d1349270014f34493800af9a09270017f340ee689270015f00bef44d249c0053cd124e002be68dc019bc08dfd134d270014f44d249c0053cd27003cf44d249c0053cd124e002be6938032f9a4924e0029e689270015f34249c005bcd0493800bf9a493800a7806a79a6924e0029e689270015f34249c005bc90249c0063cd012e68493800b7807679a4924e0029e489270015f24124e002fe481dc9012e480539200639a07700ebf44d249c0053cd09270016f340ee688e00f7e08dbeaa2693800a7a26924e0029e689270015f349249c0053c00bbc0267d134493800af9a124e002de6810e688e00fbe89a6924e0029e005de692493800a78d124e002be00b1e89a493800a79a249c0057cd249c0053c01ffc051fc0b1fc2a3fd9551270014f551349c0053cd349270014f34493800af9a4e00cbe89a4e0029e019fea9a4924e0029e693801e79a6924e0029e689270015f349c0197cd249270014f24493800af92124e002de68249c005fcd249c0053c0353d1349270014f349c00f3c081fd1349249c0053cd27003cf349249c0053c9124e002be6938032f9a4924e0029e489270015f24249c005bcd249c0053c02a7cd24493800af92124e002de48249c005fc903b9a249c0057c0303cd24493800af92124e002de48339204392014e68249c005fc0303d1349270014f34493800af9a09270017f349249c0053c00bbc0313c1033d134d270014f349249c0053cd27003cf349249c0053c909270016f349c019bcd24493800af92124e002de48339a249c0057c0253cd249270014f24493800af9215c903b92025cd0493800bf805df9a4924e0029e489270015f2419c9021c9012e480539a043805e79a488e4833920772408724029c34029c01f7d1349270014f34249c005bcd0673408734029cd245270014f00063e01b3e097be89a693800a79a489270015f349270014f0057f349124e002be485734493800af8034f9a4924e0029e489270015f242b920ce68493800b7805279a4924e0029e48572419c9021c9012e681dc0237cd249270014f242b92077240872404b920035cd021c02a3cd2447242b9207724029c9005b92001ce1a0063804df9a48a4e0029e485270015f24149c005bc903b92025c9005b92001ce01a000000a780847a26924e0029e689270015f34124e002fe681dcd012e68018e680000015f3491b8000cf808c783117aa89a4e0029e89a249c0057cd27003df44d249c0053cd09270016f3409149c0053c00cbcd246e0016f00c8f44d124e002be68493800b79a048a4e0029e0065e6810e6802dcd246e00063c03dbd1349270014f34249c005bcd0493800bf9a0245270014f0033f3404b9a0035cd00000016f34911c0006bc0543d134d270014f349249c0053cd27003cf349249c0053c911cd124e002be00cfe6922380019f34911c0006bd134493800af9a0ce681dcd0ae00cbe039be0b55e3023eaa269a4e0029e893801e7a269a4e0029e692493800a79a4e0079e89380467a269a4e0029e692249c0057cd27003df349249c0053c9124e002be48493800b79a493800a78054fa26924e0029e693801e780c67a269a4e0029e692493800a792249c0057cd270065f349249c0053c9124e002be48493800b79a493800a78054f9a4924e0029e48493800b7920ce481dcd09270016f00a7f44d249c0053cd09270016f349270014f0080f02b3f44d349c0053cd249270014f349c00f3cd249270014f242b9a249c0057c01a3cd24493800af9215c906734249c005bc01f3cd249270014f2447242b920772404b9a077008af349249c0053c911c9067240ee480972400c73408700a4f44d249c0053cd124e002be68493800b79a0773408734249270014f0030f00ecf03e0f44d349c0053cd244734493800af801ff9a488e485734249c005bc0147cd249270014f2447242b9207734124e002fe011be692372419c903b92025c6810e00c9e69215c90672404b9200b70d00a7006df3490a4e002be48339207724029c90031c068003dc028bd1349270014f34493800af9a124e002de68124e0031e6810e6802dcd0007b9a0ce020be089fe89a6924e0029e005de69237244724249c005bc013fcd246e488e481dcd0493800bf8031f9a488e48339204392025cd03b803279a48a4e0029e485270015f2419c9012e4802dc34029c02b7cd24293800af9215c9021c900a703400c70086f3490a4e002be48293800b79205270017f240293800cf92014e48018e0090000002be021fe692293800a7920a4e002de48149c005fc900a4e0033e480293800d79200527001bf00009000000063c051fd134493800af9a124e002de68249c005fcd021cd005b9a0035c900000016f2400000006bcd245270014f00019f80b3f83777a26924e0029e692149c0057c927003df349149c0053c90293800bf920293800c792493800a78056f9a485270015f24149c005bc90149c0063c900a4e0033e242b806279a48a4e0029e48293800b79205270017f240293800cf8240ee018de692149c0057c90293800bf920293800c79200a4e0035e04810e0199e692293800a792149c0057c90293800bf920293800c7920149c0067c024029c03dfcd245270014f240a4e002fe4805270019f0004800d700aaf3490a4e002be48293800b7920293800c79200a4e0035e480149c006fc00090007b8084f9a48a4e0029e485270015f240a4e002fe4805270019f0000004800000006fc03d7cd245270014f000000000000000c3e48a093800a7800000000000000000001dfd134493800af9a09270017f3409270018f340493800cf9a00b73400c7240039c900000053c90000000bf92000000067c900000000083c3490a4e002be000038f01fef0ad3f551349c0053d134493800af9a4e007be89a493800a79a124e002de6812293800a7801979a48a4e0029e493801e780777a2689270015f34249c005bcd0493800bf9a0439a025cd0ae017de89a493800a79a124e002de68249c005fcd0245270014f0032f34029cd0031cd0000002be692149c0057c000cfc059fd1349270014f34249c005bcd0249c0063cd021cd012e6800d734001ee6800000019f2400000000ef9a48a4e0029e485270015f000177c06c3d134493800af9a124e002de68249c005fcd0124e0033e680539200639a0035cd0007b920000002de4800000019f24000000037e4800000000025f0d24293800af800003af0222f44d349270014f002ef34911cd124e002be007fe692493800a79215c68570051f34911c1a077002cf3491b9215c00057e692293800a7920a4e002de000061f44d124e002be6857340ee6809734006b9a0770094f029cf0a78f2a29f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmpmpp : Upper 5000000000 1000000000000 15 24 24 4 1741140898 :=
  checkTree dataH83 (by decide +kernel)

theorem stepHpmpmp : Upper 5000000000 1000000000000 15 24 24 3 33548630389 :=
  join (i := 3) (d := 15) (s := 24) (c := 24) (a := 1741140898) (b := 31807489491) (by decide) stepHpmpmpp stepHpmpmpm

theorem stepHpmpm : Upper 5000000000 1000000000000 15 24 4 2 53474329672 :=
  join (i := 2) (d := 15) (s := 24) (c := 4) (a := 33548630389) (b := 19925699283) (by decide) stepHpmpmp stepHpmpmm

def dataH84 : ℕ :=
  0x21759649c0053c00bbdd655549c0053c00bbd9555270014f649c00f3c0263dd655549c0053c00bbd9551449c0053c00bbd5451270014f551270014f0056f00b2f655549c0053d5451270014f551270014f0056f655449c0053d5451270014f002ef0070f011cf023ef759555270014f002ef65544d270014f451270014f0056f55144d270014f002ef551270014f0070f00f4f655449c0053d544d270014f44d349c0053d1349c0053c015bc0263d544d270014f44d0ae68d249c0053c00bfc016bd134d270014f349249c0053cd249c0053c015bd1349270014f349c00f3c03a3c0663d5451270014f44d349c0053d1349c0053c015bd134d270014f349249c0053cd249c0053c015bd11a4e002be0183eaa2693800a7a26924e0029e693801e7a269a4e0029e005de0181e0483e09b7ecaaa93800a7aa8a24e0029e89a693800a7a2693800a7802b7aa89a4e0029e893801e780747aa8a24e0029e89a693800a7a2693800a7802b7a269a4e0029e688e89a249c0057cd27003df008ff551349c0053d134493800af9a493800a7802bfa289a4e0029e005de01b7e0455ecaa89a4e0029e893801e7aa89a4e0029e89a249c0057cd27003df44d1ba2693800a7801ef80687aa89a693800a7a2693800a7802b7aa89a4e0029e89a693800a78017780387807a78121782df78608fbacaa4e0029ecaa893800a7aaaa24e0029e005de00e1ecaa893800a7aa89a4e0029e89a493800a79a249c0057cd249c0053c01ffd1346e68d270015f003ef0113f55134d270014f002ef44d1b9a4924e0029e693801e78032fa269a4e0029e692493800a79a4e0079e89a4e0029e014de02f7e05c9ecaa893800a7aa89a4e0029e89a493800a79a4e0079e89a693800a78017780607aa89a4e0029e89a493800a79a4e0079e89a493800a79a124e002de68249c005fcd1b80497a2689249c0053c00bfcd249270014f349270014f0056f00b3f01ebf551349c0053d134493800af9a4e007be89a249c0057cd0493800bf9a0773447007df44d249c0053cd124e002be68249c005fcd03b9a025cd0031cd245270014f00063e020fe89a12493800a7801879a48a4e0029e000c7d10d124e002be0063e01a9e0627eaa269a4e0029e005de89a48a4e0029e002ff446924e0029e005fe0119e89a493800a79a48a4e0029e001879a0ce89a493800a78689270015f0059f00f1f551349c0053d134493800af9a493800a7802bfa26924e0029e1a249c0057c0167d1349270014f34473447004ef0168f0369f09a5f655449c0053d544d270014f449c00f3d544d270014f44d124e002be693801efa269a4e0029e005de0183eaa26924e0029e693801e7a26924e0029e68249c005fcd249c0053c0207d1349270014f34493800af9a124e002de681dcd021cd09249c0053c00c3c03b3d1349270014f34249270014f0030f346924e0029e005fe016be0569eaa2693800a7a26924e0029e689270015f349270014f007ff44d249c0053cd09270016f340ee689270015f0094f44d124e002be68493800b79a09270017f340873404b9a12370017f00d8f44d124e002be68493800b79a09270017f3408734029cd0031c90000002be681dc040bd1349270014f34493800af9a15cd03b9a0ce011be0819eaa2693800a7a26924e0029e693801e7a26924e0029e689270015f34249c005bcd27008ff44d249c0053cd09270016f34124e002fe681dcd124e002be017fe89a249c0057cd09270016f34124e002fe6810e680539a124e002de01b1e89a249c0057cd0493800bf9a0772404b9a00b724006b92000f73408700e1f349249c0053c9124e002be48249c005fc9021c900a724016e48018e48007392000000a79200000000e79a014e02c7e692249c0057c909270016f240ee4809724029c9005b920035c900000053c900000016f0d001ae0269e89a493800a79a249c0057cd245270014f00063e692293800a7800069e692293800a780001b79a48a4e0029e00000e7cd249270014f24493800af92124e002de0d0670096f0225f08cdf551349270014f349249c0053cd27003cf007ef44d249c0053cd245270014f249270014f0056f342b9a4924e0029e1a249c0057c0167c045bd1349270014f349149c0053c9249c0053c015bcd245270014f00063e692293800a7800069e692493800a792249c0057c34249c005bc020fc06f3d1349270014f349149c0053c4924e0029e00afe68339a48a4e0029e0001a79a00b7349149c0053c00001cf9a4924e0029e48493800b781a077006ff01daf551349270014f349c00f3d1349270014f34493800af9a15cd124e002be0123e89a493800a79a249c0057cd0671a15c01efcd349270014f34249c005bc0d03b8037fa2688e68573419d1067004bf026cf0800f1930f655451270014f002ef55134d270014f002ef451349c0053d1349c0053c015bc02cbd5451349c0053c00bbd134d270014f34689270015f0030f44d124e002be6924e0029e00afe01bbeaa2693800a7a2689270015f349270014f0057f44d249c0053cd27003cf00e9f0236f55134d270014f44d270014f0056f44d246e0016f3491b8002fe692493800a792249c0057cd0ae689270015f0091f0100f44d249270014f002ef3491b8005bcd244700063cd245270014f00019f9a6924e0029e689270015f0d0ae00d5e02c7eaa26924e0029e693801e7a26924e0029e689270015f342b9a249c0057c0247d1349270014f34493800af9a0ce342b803dfa2688e685734349270014f0030f006bf0209f0518f55134d270014f002ef44d249c0053cd246e0016f349249c0053c9124e002be6924e0029e00ffe01d7e89a4924e0029e005de689124e002be0061e68339a6924e0029e1a249c0057c0167c042fd1349149c0053c9249c0053c015bcd245270014f12249c0057c0163cd245270014f00019f9a48a4e0029e0000d7d134493800af9a124e002de1a15c01b3c07b3d1349270014f349149c0053c493801ef9a48a4e0029e091b802079a48a4e0029e00033f34029cd245270014f000003af340000005bcd249270014f24493800af92124e002de481dc0d021c02b3c09a3d544d249c0053cd27003cf44d249c0053cd124e002be6924e0029e00ffe89a249c0057cd09270016f1a2380357a26924e0029e68493800b783419c01b7cd249270014f24249c005bc90493800bf9207703408700aef44d249c0053cd11cd0ae6810e692493800a78001978054f81b3f852efb2aa24e0029eaa2693800a7a269a4e0029e005de00e1eaa2693800a7a2689270015f346e007de89a3734693800af801f780697aa89a493800a79a4e0079e89a493800a79a249c0057cd0ae688e00f1e89a493800a79a249c0057cd06734087342b80477a2688e685744346e002fe00a5e03d5eaa2693800a7a26924e0029e689270015f349270014f007ff44d249c0053cd09270016f340ee688e00f7e89a249c0057cd09270016f3408734029cd0ae0129e89a493800a79a249c0057cd09270016f340ee6810e48018e4800738d021c03bfd1346e688e68339a043a26924e0029e0d0ae0085e0143e0761eaa269a4e0029e89a4e0029e00ade89a693800a79a4924e0029e6924e0029e00ade89a493800a79a4e0079e01d1e89a693800a79a239a15d134493800af8d11c0103c028fd1349249c0053c00bbcd11cd249270014f00063e692370000d7a26924e0029e689270015f0d0ae00d5e0293eaa2693800a7a26924e0029e693801e7a2689270015f342b9a2380287a26924e0029e689270015f342b8d067007bf44d349c0053cd1a4e002be686924e0029e0061e6833a268dc68570027f00e8f026df0601f0d6ff2078f4733f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpmpp : Upper 5000000000 1000000000000 3 4 4 3 437476179 :=
  checkTree dataH84 (by decide +kernel)

theorem stepHpmp : Upper 5000000000 1000000000000 3 4 4 2 53911805851 :=
  join (i := 2) (d := 3) (s := 4) (c := 4) (a := 437476179) (b := 53474329672) (by decide) stepHpmpp stepHpmpm

theorem stepHpm : Upper 5000000000 1000000000000 3 4 1 1 229762046638 :=
  join (i := 1) (d := 3) (s := 4) (c := 1) (a := 53911805851) (b := 175850240787) (by decide) stepHpmp stepHpmm

def dataH85 : ℕ :=
  0x25861270014f861749c0053e175d649c0053c00bbc0123c022be585d659270014f002ef0048f85d655270014f655549c0053c00bbc01c3dd655549c0053c00bbd9555270014f655270014f0056f00b2f0150f85d659270014f002ef759555270014f002ef655451270014f002ef655270014f0070f00ccf759649c0053d9555270014f655549c0053c00bbc01c3dd655549c0053c00bbd9655270014f655551449c0053c00bbc0123c018bc0293c0403c071bc0c0bc1373e175d270014f75d649c0053dd655549c0053c00bbc0123c022be1759270014f655549c0053d5451270014f549c00f3d9551449c0053c00bbc0123c036bdd655449c0053d5451270014f002ef0070f655451270014f002ef551449c0053d5449c0053c015bc02cbc0543c0a03dd659270014f655549c0053d9549c0053c015bd9551449c0053c00bbd544d349c0053d1349c0053c015bd544d270014f449c00f3c0303d9551270014f551349c0053d127003cf551449c0053c00bbc0303c07c3d9555449c0053c00bbd5451270014f44d349c0053d1349c0053c015bd544d270014f449c00f3c03a3d5451270014f44d249270014f002ef349249c0053cd27003cf0098f44d249270014f002ef344734d249c0053c6924e0029e00afe0187e89a693800a7a26924e0029e693801e7a26924e0029e688e689270015f0067f44d124e002be688e007fe0299e0623ecaa893800a7aa89a4e0029e89a4e0029e00ade8a2693800a7a26924e0029e693801e7a26924e0029e34493800af802c7a26924e0029e689270015f34470067f0165f551349c0053d1344734470026f44d349c0053d111d11a693800a78017f8040f807ef8191783cffbacaa893800a7aa4e0079ecaa893800a7aa89a4e0029e89a4e0029e00adeaa269a4e0029e005de89a693800a7a2693800a7802b78059780af7b2aa24e0029eaa26924e0029e693801e7a2693800a7803f7aa89a4e0029e89a493800a79a493800a7802b7a2689270015f1a2380207a26924e0029e688e6857004ff014ff55134d270014f002ef44d1b9a239a15c00dbd544d270014f34349270014f0030f44d249c0053cd349c0053c015bc0373c060bc0ee7d9555270014f55134d270014f44d270014f0056f551349c0053d1349c0053c015bc036bd5451270014f44d349c0053d1349c0053c015bd1346e688e886924e0029e0061e00d3eaa2693800a7a26924e0029e349270014f0057f44d1b9a349c0057c00fbc03afc0853d9551349c0053d134d270014f002ef0070f551349c0053d1349270014f1a37003ef44d1b9a349c0057c00fbc034bd544d349c0053c00bbd1346e88d270015f003ef551349c0053d11a4e002be89a693800a7a237003df00a8f0156f02daf0632f0bdbf163ef85d655549c0053c00bbc0123dd655270014f655449c0053d5551270014f002ef0070f655451270014f551270014f0056f655449c0053d5451270014f002ef0070f00f4f01baf759549c0053d9551270014f551270014f0056f655449c0053d544d249c0053cd27003cf44d349c0053c00bbc0263d544d349c0053c00bbd544d270014f44d270014f0056f00b2f01a0f65544d270014f44d270014f0056f551349c0053d1349270014f349270014f0056f44d249c0053cd349c0053c015bc040bd544d270014f44d249c0053cd09270016f349270014f0080f44d249c0053cd124e002be6857340ee6857008cf44d11cd0ae686924e0029e0061e00d7e03c3eaa269a4e0029e005de89a3734693800af801f7a2688e6857342b801c7a269a4e0029e68d270015f442ba268dc002de0125e0319e0a37ecaa8a24e0029eaa24e0029e00adeaa269a4e0029e005de89a3734693800af801f7a269a4e0029e88d270015f44d349c0053c00bbc0267c051fd544d349c0053c00bbd1346e68d270015f003ef44d249c0053cd11cd0ae692493800a780031f0094f551349c0053d11a4e002be692493800a780031f44d11cd11c009bc035bc08b3d9551270014f551349c0053d1349270014f349c00f3d134d270014f002ef00c0f551349c0053d1349270014f349c00f3d1349270014f34493800af8d11c01a3d1344744470026f0134f55144d270014f002ef44d349c0053cd11d111c013bd544d270014f4468dc005bd12223800bf8041f80a0f81cff83df787a6fc2caaa93800a7b2a93800a7802b7b2aaa4e0029eca269a4e0029e893801e7aa893800a7803f7b2aa2893800a780177aa8a24e0029eaa24e0029e00ade0165e030decaaa93800a7aa8a24e0029eaa24e0029e00adeaa2893800a7a268dd11a4e002be007deaa26924e0029e693801e7a269a4e0029e005de0131e0259eaa289a4e0029e005de89a23a26924e0029e693801e780337a269a4e0029e688e692370005fd10d11c0063c0257d544d270014f44d249c0053cd27003cf44d249c0053cd124e002be34470068f44d11cd11c009bc04d3c0acfd9551270014f551349c0053d1349270014f349c00f3d134d270014f002ef00c0f551349c0053d134493800af9a4e007be89a493800a79a249c0057cd0ae68570079f44d249c0053cd0ae68570050f0170f55134d270014f44d270014f0056f44d1b9a15d10d1b800bf8028faa89a4e0029e88d1b800b7a269a4e0029e688e888e009de0175e0347e087be11e1eeb2aaa4e0029e005decaa8a24e0029e005deaa269a4e0029e005deaa24e0029e00e1e0199ecaa893800a7aa89a4e0029e8a2693800a78017780387aa89a4e0029e89a493800a79a4e0079e89a249c0057cd0ae688e00a1e89a693800a79a15d111c013fc0517d5451270014f44d349c0053cd1a4e002be89a4e0029e00ffe89a693800a79a349c0057cd0ae8868dc005fc024fd544d270014f44688e002fe89a693800a79a23a22380277805df811bf822b7b2caa4e0029ecaa893800a7aa8a24e0029e005de00e1eaaa893800a7aa89a4e0029e89a4e0029e00ade89a693800a79a349c0057d10ae888e00f1eaa269a4e0029e005de89a239a2380137a269a4e0029e888e888e009de01c9e0439ecaaa93800a7aa8a24e0029eaa24e0029e00adeaa269a4e0029e005de89a3734470025f451349c0053d111d1346e0016f0068f00fdf655449c0053d544d270014f444744d1ba2238012f803bfaa8a24e0029e89111c005fd5444744470026f0093f0160f031df0613f0bb9f16dbf2880f4246f

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 9000 in
theorem stepHpp : Upper 5000000000 1000000000000 1 1 1 2 58427028 :=
  checkTree dataH85 (by decide +kernel)

theorem stepHp : Upper 5000000000 1000000000000 1 1 1 1 229820473666 :=
  join (i := 1) (d := 1) (s := 1) (c := 1) (a := 58427028) (b := 229762046638) (by decide) stepHpp stepHpm

theorem stepH : Upper 5000000000 1000000000000 1 1 1 0 24948072094575 :=
  join (i := 0) (d := 1) (s := 1) (c := 1) (a := 229820473666) (b := 24718251620909) (by decide) stepHp stepHm

end Density

/-! ## All cutoffs in the target range -/

namespace Density

/-- A uniform bound for every cutoff, with both endpoints included. -/
theorem result (x : ℕ) (l : 10000000 ≤ x) (h : x ≤ 1000000000000) :
    (population x).card * 1000000 ≤ 249481 * x := by
  rcases le_or_gt x 100000000 with a|a
  · exact finish stepF (by decide) l a
  rcases le_or_gt x 5000000000 with b|b
  · exact finish stepG (by decide) a.le b
  exact finish stepH (by decide) b.le h

theorem strict (x : ℕ) (l : 10000000 ≤ x) (h : x ≤ 1000000000000) :
    (population x).card * 7254 < (population 7254).card * x :=
  comparison (result x l h) (by omega)

end Density

/-! ## Return to the original rational density -/

namespace Density
open OMA.S_oeis_a342100 Finset

lemma identify (x : ℕ) : rho x = ((population x).card : ℚ) / x := by
  have e : (Icc 1 x).filter IsAbundant = population x := by
    ext m
    simp only [mem_filter, mem_Icc, population, in_box, IsAbundant, base_sum]
    omega
  rw [rho,e]

lemma conclude {x : ℕ} (p : 0 < x)
    (h : (population x).card*7254 < (population 7254).card*x) :
    rho x ≤ rho 7254 := by
  have px : (0:ℚ) < x := by exact_mod_cast p
  rw [identify,identify,div_le_div_iff₀ px (by norm_num)]
  exact_mod_cast h.le

end Density

theorem OMA.solution : OMA.R_oeis_a342100_R2.H3 := by
  intro x l h
  exact Density.conclude (by omega) (Density.strict x l.le h)
