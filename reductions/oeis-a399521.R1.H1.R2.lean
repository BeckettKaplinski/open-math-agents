import OMAReductions.R_oeis_a399521_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a399521_R1_H1_R2
open OMA.S_oeis_a399521 Finset
open scoped Classical

/-- A common period with explicit preperiod and period bounds. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let B := 2^((n+1).log2+1)
    let U := B * ∏ y : Fin (n+2), ∏ i : Fin y.val, ((if i.val &&& y.val = 0 then 0 else i.val) + 1)
    let S := U + (n+2)*B
    ∃ P, 0 < P ∧ P ≤ U ∧ ∀ y ≤ n+1, ∀ x ≥ S, T (x+P) y = T x y

/-- Finite prime deletion test. On this single window, can multiplying a
shift of the upper row by a prime repair a mismatch in the lower row? -/
def H2 : Prop :=
  ∀ n : ℕ, 64 ≤ n → (n+1).log2 = n.log2 →
    let B := 2^((n+1).log2+1)
    let U := B * ∏ y : Fin (n+2), ∏ i : Fin y.val, ((if i.val &&& y.val = 0 then 0 else i.val) + 1)
    let S := U + (n+2)*B
    ∀ q p : ℕ, 0 < q → B ∣ q → p.Prime → p*q ≤ U →
      (∀ x ∈ Ico S (S+U), T (x+q) (n+1) = T x (n+1)) →
      (∀ x ∈ Ico S (S+U), T (x+p*q) n = T x n) →
      ∀ x ∈ Ico S (S+U), T (x+q) n = T x n

lemma color_bound (x y : ℕ) : T x y ≤ y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rw [T]
    apply Nat.sInf_le
    rintro ⟨d,_,he,_⟩
    have := d.isLt
    have := ih (y-(d.val+1)) (by omega)
    omega

lemma row_rule {x y : ℕ} (hx : y ≤ x) :
    T x y = sInf {c : ℕ | ¬ ∃ d : Fin y, T (x-(d.val+1)) y = c ∧
      T x (y-(d.val+1)) = c ∧ T (x-(d.val+1)) (y-(d.val+1)) = c} := by
  conv_lhs => rw [T]
  rw [Nat.min_eq_right hx]

lemma available {x y : ℕ} (hx : y ≤ x) :
    ¬ ∃ d : Fin y, T (x-(d.val+1)) y = T x y ∧ T x (y-(d.val+1)) = T x y ∧
      T (x-(d.val+1)) (y-(d.val+1)) = T x y := by
  rw [row_rule hx]
  refine Nat.sInf_mem (s := {c : ℕ | ¬ ∃ d : Fin y, T (x-(d.val+1)) y = c ∧
      T x (y-(d.val+1)) = c ∧ T (x-(d.val+1)) (y-(d.val+1)) = c}) ?_
  refine ⟨y, ?_⟩
  rintro ⟨d,_,he,_⟩
  have := d.isLt
  have := color_bound x (y-(d.val+1))
  omega

lemma mask {b y u : ℕ} (hy : y < 2^b) (hu : 2^b ∣ u) (i : ℕ) :
    T (u+i) y = 0 ↔ i &&& y = 0 := by
  have eq (x : ℕ) : x &&& y = (x % (2^b)) &&& y := by
    have h := Nat.and_mod_two_pow (a := x) (b := y) (n := b)
    rwa [Nat.mod_eq_of_lt (Nat.and_lt_two_pow x hy), Nat.mod_eq_of_lt hy] at h
  obtain ⟨k,rfl⟩ := hu
  rw [OMA.R_oeis_a399521_R1.zero_iff, eq (2^b*k+i), add_comm, Nat.add_mul_mod_self_left, ← eq]

/-- Encode only a positive color that could still exclude itself across
the right boundary of the window. All other cases share symbol zero. -/
lemma encode (u y i : ℕ) :
    ∃ z : Fin ((if i &&& y = 0 then 0 else i)+1),
      ∀ c : ℕ, 0 < c → c ≤ i → i &&& y ≠ 0 → (T (u+i) y = c ↔ z.val = c) := by
  by_cases hm : i &&& y = 0
  · exact ⟨0,fun _ _ _ h => (h hm).elim⟩
  by_cases ht : T (u+i) y ≤ i
  · exact ⟨⟨T (u+i) y,by rw [if_neg hm]; omega⟩,fun _ _ _ _ => Iff.rfl⟩
  · exact ⟨0,fun c hc hl _ => by change _ ↔ (0 : ℕ) = c; omega⟩

/-- Two aligned rows with identical lower inputs coalesce after the
window, even when their full initial windows are different. -/
lemma coalesce {b y u v : ℕ} (hy : y < 2^b) (hu : 2^b ∣ u) (hv : 2^b ∣ v)
    (hl : ∀ z < y, ∀ x, T (u+x) z = T (v+x) z)
    (hs : ∀ i < y, ∀ c : ℕ, 0 < c → c ≤ i → i &&& y ≠ 0 →
      (T (u+i) y = c ↔ T (v+i) y = c)) :
    ∀ x ≥ y, T (u+x) y = T (v+x) y := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    have hzero := (mask hy hu x).trans (mask hy hv x).symm
    by_cases hz : T (u+x) y = 0
    · exact hz.trans (hzero.mp hz).symm
    have hz' := mt hzero.mpr hz
    have same (c : ℕ) (hc : 0 < c) :
        (∃ d : Fin y, T (u+x-(d.val+1)) y = c ∧ T (u+x) (y-(d.val+1)) = c ∧
          T (u+x-(d.val+1)) (y-(d.val+1)) = c) ↔
        (∃ d : Fin y, T (v+x-(d.val+1)) y = c ∧ T (v+x) (y-(d.val+1)) = c ∧
          T (v+x-(d.val+1)) (y-(d.val+1)) = c) := by
      apply exists_congr
      intro d
      have hd := d.isLt
      let i := x-(d.val+1)
      have he (w : ℕ) : w+x-(d.val+1) = w+i := by unfold i; omega
      have hk : y-(d.val+1) < y := by omega
      rw [he u,he v,hl _ hk,hl _ hk]
      by_cases h : T (v+x) (y-(d.val+1)) = c
      · have hc' : c ≤ i := by
          have := color_bound (v+x) (y-(d.val+1))
          unfold i
          omega
        by_cases hi : i < y
        · by_cases hm : i &&& y = 0
          · rw [(mask hy hu i).mpr hm,(mask hy hv i).mpr hm]
          · rw [hs i hi c hc hc' hm]
        · rw [ih i (by unfold i; omega) (by omega)]
      · simp [h]
    apply le_antisymm
    · conv_lhs => rw [row_rule (by omega : y ≤ u+x)]
      apply Nat.sInf_le
      exact fun h => available (by omega : y ≤ v+x) ((same _ (Nat.pos_of_ne_zero hz')).mp h)
    · conv_lhs => rw [row_rule (by omega : y ≤ v+x)]
      apply Nat.sInf_le
      exact fun h => available (by omega : y ≤ u+x) ((same _ (Nat.pos_of_ne_zero hz)).mpr h)

/-- A row's state count is at most its factorial, before exploiting any
coincidences between colors of adjacent rows. -/
theorem factorial_cap (y : ℕ) :
    (∏ i : Fin y, ((if i.val &&& y = 0 then 0 else i.val) + 1)) ≤ y.factorial := by
  rw [prod_fin_eq_prod_range,Nat.factorial_eq_prod_range_add_one]
  apply prod_le_prod (by intros; omega)
  intro i hi
  simp only [dif_pos (mem_range.mp hi)]
  split <;> omega

/-- We sample the state of row y at column (k+y)B. Staggering the
windows gives every lower row time to coalesce before its values are
read by the next row. -/
theorem strip_bound : H1 := by
  intro n
  let b := (n+1).log2+1
  let B := 2^b
  have hB : n+1 < B := Nat.lt_log2_self
  let W := fun (y : Fin (n+2)) (i : Fin y.val) =>
    ((if i.val &&& y.val = 0 then 0 else i.val) + 1)
  let M := ∏ y : Fin (n+2), ∏ i : Fin y.val, W y i
  let A := (y : Fin (n+2)) → (i : Fin y.val) → Fin (W y i)
  let state : Fin (M+1) → A := fun k y i =>
    (encode (B*(k.val+y.val)) y.val i.val).choose
  have hc : Fintype.card A = M := by
    simp only [A,Fintype.card_pi,Fintype.card_fin,M]
  have dup : ∃ j k, j < k ∧ state j = state k := by
    obtain ⟨j,k,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by rw [hc,Fintype.card_fin]; omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j,k,hlt,h⟩
    · exact ⟨k,j,hgt,h.symm⟩
  obtain ⟨j,k,hjk,he⟩ := dup
  have same (y : ℕ) (hy : y ≤ n+1) (i : ℕ) (hi : i < y) :
      ∀ c : ℕ, 0 < c → c ≤ i → i &&& y ≠ 0 →
        (T (B*(j.val+y)+i) y = c ↔ T (B*(k.val+y)+i) y = c) := by
    intro c hcp hci hm
    have he' := congrArg (fun s : A => (s ⟨y,by omega⟩ ⟨i,hi⟩).val) he
    rw [(encode (B*(j.val+y)) y i).choose_spec c hcp hci hm,
        (encode (B*(k.val+y)) y i).choose_spec c hcp hci hm]
    exact iff_of_eq (congrArg (· = c) he')
  have synced (y : ℕ) (hy : y ≤ n+1) :
      ∀ x ≥ y, T (B*(j.val+y)+x) y = T (B*(k.val+y)+x) y := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      refine coalesce (b := b) (by change y < B; omega) (dvd_mul_right _ _)
        (dvd_mul_right _ _) ?_ (same y hy)
      intro z hz x
      have hl : B ≤ B*(y-z) := Nat.le_mul_of_pos_right _ (by omega)
      have ha (t : ℕ) : B*(t+y)+x = B*(t+z)+(B*(y-z)+x) := by
        rw [← add_assoc, ← mul_add]
        congr 2
        omega
      rw [ha,ha]
      exact ih z hz (by omega) _ (by omega)
  have hjk' : j.val < k.val := hjk
  have hk : k.val ≤ M := Nat.le_of_lt_succ k.isLt
  refine ⟨B*(k.val-j.val), Nat.mul_pos (by omega) (by omega),
    Nat.mul_le_mul_left B (by omega : k.val-j.val ≤ M), ?_⟩
  intro y hy x hx
  change B*M + (n+2)*B ≤ x at hx
  have hy' : y+1 ≤ B := by omega
  have ht : B*(j.val+y)+B ≤ x := by
    rw [mul_add,mul_comm B y]
    have := Nat.mul_le_mul_left B (show j.val ≤ M by omega)
    have := Nat.mul_le_mul_right B (show y+1 ≤ n+2 by omega)
    rw [add_mul,one_mul] at this
    omega
  let r := x-B*(j.val+y)
  have h₁ : B*(j.val+y)+r = x := by unfold r; omega
  have h₂ : B*(k.val+y)+r = x+B*(k.val-j.val) := by
    rw [← h₁, add_right_comm, ← mul_add]
    congr 2
    omega
  have h := synced y hy r (by unfold r; omega)
  rw [h₁,h₂] at h
  exact h.symm

lemma iterate_shift {y P S : ℕ} (h : ∀ x ≥ S, T (x+P) y = T x y)
    (x : ℕ) (hx : S ≤ x) (k : ℕ) : T (x+k*P) y = T x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, h _ (by omega), ih]

lemma least_exists {y P S : ℕ} (hp : 0 < P) (h : ∀ x ≥ S, T (x+P) y = T x y) :
    0 < a y ∧ ∃ N, ∀ x ≥ N, T (x+a y) y = T x y := by
  let D := {q : ℕ | 1 ≤ q ∧ ∃ N, ∀ x ≥ N, T (x+q) y = T x y}
  exact Nat.sInf_mem (s := D) ⟨P,hp,S,h⟩

/-- A finite window decides divisibility even when the definition uses
an arbitrary tail. The common period need not be primitive. -/
theorem window_iff {y P U S q : ℕ} (hp : 0 < P) (hu : P ≤ U)
    (h : ∀ x ≥ S, T (x+P) y = T x y) (hq : 0 < q) :
    (∀ x ∈ Ico S (S+U), T (x+q) y = T x y) ↔ a y ∣ q := by
  constructor
  · intro hw
    apply OMA.R_oeis_a399521_R1.least_period_dvd y q hq
    refine ⟨S,?_⟩
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hl : x < S+U
      · exact hw x (mem_Ico.mpr ⟨hx,hl⟩)
      have h₁ := h (x-P+q) (by omega)
      have h₂ := h (x-P) (by omega)
      rw [show x-P+q+P = x+q by omega] at h₁
      rw [show x-P+P = x by omega] at h₂
      exact h₁.trans ((ih (x-P) (by omega) (by omega)).trans h₂.symm)
  · rintro ⟨k,rfl⟩ x hx
    obtain ⟨_,N,hN⟩ := least_exists hp h
    have hx' := (mem_Ico.mp hx).1
    have hl := Nat.le_mul_of_pos_right N hp
    rw [← iterate_shift h (x+a y*k) (by omega) N, add_right_comm, mul_comm (a y) k,
      iterate_shift hN _ (by omega),iterate_shift h x hx' N]

/-- If divisibility fails, maximize the amount of cancellation from a
common multiple while retaining the second period. A single prime then
separates a successful shift from a failed one. -/
lemma prime_step {r s P : ℕ} (hr : r ∣ P) (hs : s ∣ P) (hp : 0 < P) (h : ¬ r ∣ s) :
    ∃ q p : ℕ, 0 < q ∧ s ∣ q ∧ p.Prime ∧ p*q ≤ P ∧ r ∣ p*q ∧ ¬ r ∣ q := by
  have he : ∃ t : ℕ, 0 < t ∧ s ∣ t ∧ r ∣ t := ⟨P,hp,hs,hr⟩
  let t := Nat.find he
  obtain ⟨ht,hs',hr'⟩ := Nat.find_spec he
  have hle : t ≤ P := Nat.find_min' he ⟨hp,hs,hr⟩
  change 0 < t at ht
  change s ∣ t at hs'
  change r ∣ t at hr'
  obtain ⟨k,hk⟩ := hs'
  have hk1 : k ≠ 1 := by
    intro hh
    rw [hk,hh,mul_one] at hr'
    contradiction
  obtain ⟨p,hp',j,hj⟩ := Nat.exists_prime_and_dvd hk1
  have eq : t = p*(s*j) := by rw [hk,hj,mul_left_comm]
  have hpos : 0 < s*j := Nat.pos_of_mul_pos_left (eq ▸ ht)
  refine ⟨s*j,p,hpos,dvd_mul_right _ _,hp',eq ▸ hle,eq ▸ hr',?_⟩
  intro hd
  have hm : t ≤ s*j := Nat.find_min' he ⟨hpos,dvd_mul_right _ _,hd⟩
  have hlt := Nat.mul_lt_mul_of_pos_right hp'.one_lt hpos
  rw [one_mul,← eq] at hlt
  omega

theorem main : H1 → H2 → OMA.R_oeis_a399521_R1.H1 := by
  intro h₁ h₂ n hn hlog _
  obtain ⟨P,hp,hu,h⟩ := h₁ n
  have hr := h n (by omega)
  have hs := h (n+1) le_rfl
  rw [hlog]
  apply Nat.div_dvd_div (OMA.R_oeis_a399521_R1.binaryPeriod_dvd_a n (by omega))
  by_contra hbad
  obtain ⟨q,p,hq,hsq,hprime,hle,hd,hnd⟩ := prime_step
    (OMA.R_oeis_a399521_R1.least_period_dvd n P hp ⟨_,hr⟩)
    (OMA.R_oeis_a399521_R1.least_period_dvd (n+1) P hp ⟨_,hs⟩) hp hbad
  have hb := (OMA.R_oeis_a399521_R1.binaryPeriod_dvd_a (n+1) (by omega)).trans hsq
  exact hnd ((window_iff hp hu hr hq).mp (h₂ n hn hlog q p hq hb hprime (hle.trans hu)
    ((window_iff hp hu hs hq).mpr hsq) ((window_iff hp hu hr (Nat.mul_pos hprime.pos hq)).mpr hd)))

/-- The prime deletion condition loses nothing, including in the
automatic case where the mandatory binary period is already minimal. -/
theorem exact_test : OMA.R_oeis_a399521_R1.H1 ↔ H2 := by
  refine ⟨?_,main strip_bound⟩
  intro ht n hn hlog _ _ _ q p hq _ _ _ hw _
  obtain ⟨P,hp,hu,h⟩ := strip_bound n
  have hd := (window_iff hp hu (h (n+1) le_rfl) hq).mp hw
  apply (window_iff hp hu (h n (by omega)) hq).mpr
  apply dvd_trans _ hd
  let B := 2^(n.log2+1)
  have hn' : B ∣ a n := OMA.R_oeis_a399521_R1.binaryPeriod_dvd_a n (by omega)
  have hs : B ∣ a (n+1) := by
    unfold B
    rw [← hlog]
    exact OMA.R_oeis_a399521_R1.binaryPeriod_dvd_a (n+1) (by omega)
  have hdiv : a n / B ∣ a (n+1) / B := by
    by_cases he : a n / B = 1
    · rw [he]; exact one_dvd _
    · simpa only [hlog] using ht n hn hlog he
  have hmul := Nat.mul_dvd_mul_left B hdiv
  rwa [Nat.mul_div_cancel' hn',Nat.mul_div_cancel' hs] at hmul

/-- A sharper per-row growth estimate. Given any common period P of
the earlier rows incorporating the binary factor, adjoining y increases
the common period by a factor at most the masked product, hence ≤ y!.
The OEIS finite-memory estimate uses (y+1)^y before masking. -/
theorem growth (y P S : ℕ) (hp : 0 < P) (hb : 2^(y.log2+1) ∣ P)
    (hl : ∀ z < y, ∀ x ≥ S, T (x+P) z = T x z) :
    a y / Nat.gcd (a y) P ≤
      ∏ i : Fin y, ((if i.val &&& y = 0 then 0 else i.val) + 1) := by
  let W := fun i : Fin y => (if i.val &&& y = 0 then 0 else i.val) + 1
  let M := ∏ i : Fin y, W i
  let A := (i : Fin y) → Fin (W i)
  let state : Fin (M+1) → A := fun k i =>
    (encode (P*(S+k.val)) y i.val).choose
  have hc : Fintype.card A = M := by simp only [A,Fintype.card_pi,Fintype.card_fin,M]
  have dup : ∃ j k, j < k ∧ state j = state k := by
    obtain ⟨j,k,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by rw [hc,Fintype.card_fin]; omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j,k,hlt,h⟩
    · exact ⟨k,j,hgt,h.symm⟩
  obtain ⟨j,k,hjk,he⟩ := dup
  have hlt : j.val < k.val := hjk
  let d := k.val-j.val
  have hd : 0 < d := by unfold d; omega
  have eq (x : ℕ) : P*(S+k.val)+x = P*(S+j.val)+x+d*P := by
    rw [add_right_comm,mul_comm d,← mul_add]
    congr 2
    unfold d
    omega
  have hsync : ∀ x ≥ y, T (P*(S+j.val)+x) y = T (P*(S+k.val)+x) y := by
    refine coalesce Nat.lt_log2_self (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hb _) ?_ ?_
    · intro z hz x
      rw [eq]
      have := Nat.le_mul_of_pos_left (S+j.val) hp
      exact (iterate_shift (hl z hz) _ (by omega) d).symm
    · intro i hi c hcp hci hm
      rw [(encode (P*(S+j.val)) y i).choose_spec c hcp hci hm,
          (encode (P*(S+k.val)) y i).choose_spec c hcp hci hm]
      exact iff_of_eq (congrArg (fun s : A => (s ⟨i,hi⟩).val = c) he)
  have hper : a y ∣ d*P := by
    apply OMA.R_oeis_a399521_R1.least_period_dvd y _ (Nat.mul_pos hd hp)
    refine ⟨P*(S+j.val)+y,?_⟩
    intro x hx
    have h := hsync (x-P*(S+j.val)) (by omega)
    rw [eq, Nat.add_sub_of_le (by omega : P*(S+j.val) ≤ x)] at h
    exact h.symm
  have hg := Nat.gcd_pos_of_pos_right (a y) hp
  have hdvd := Nat.div_dvd_div (Nat.gcd_dvd_left (a y) P) hper
  rw [Nat.mul_div_assoc d (Nat.gcd_dvd_right (a y) P)] at hdvd
  have hle := Nat.le_of_dvd hd ((Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right hdvd)
  exact hle.trans (show d ≤ M by unfold d; omega)

end OMA.R_oeis_a399521_R1_H1_R2
