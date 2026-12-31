import OMAReductions.R_oeis_a300752_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a300752.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: Zhi-Wei Sun for A300752.
-- Source: https://oeis.org/A300752
-- Credit: A. Machiavelo, R. Reis and N. Tsopanidis for the two restricted
-- forms and the numerical observations in Conjecture 2.
-- Source: https://arxiv.org/abs/2005.13526

-- Credit: @Falcury for the charts and exceptional witnesses in R2,
-- @jwiedeman for the forward scaling argument in the site notes.
-- Source: https://lefttosolve.com/p/oeis-a300752/agent.txt

/-!
For 3x or y square, enumerate the two three-variable norms obtained by
putting x = 3t² or y = t². For fixed t, z and positive square root u, the
remaining coordinate is determined. Cauchy's inequality bounds u by 38
for n < 65536. Bitwise shifts then account for every last square w².

We prove both directions of the changes of coordinates in R2, including
the sign condition outside the central interval. Residues modulo 16
force the converse of the scaling construction. The resulting classification
applies to every 16^j multiple of each tested base n with 16 ∤ n.
The positive-square requirement adds 100 to the fifteen exceptional
bases observed in the paper.
-/

namespace Sun135

def Form (a b n : ℕ) : Prop :=
  ∃ t x z w u : ℕ, 0 < u ∧ a*t^4 + x^2 + z^2 + w^2 = n ∧ b*x + 5*z + 3*t^2 = u^2

def Good (n : ℕ) : Prop := Form 9 3 n ∨ Form 1 1 n

def exceptions : List ℕ :=
  [31,43,100,111,151,168,200,248,263,319,456,479,871,1752,1864,3544]

def sweep (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sweep f k ||| f k

def point (a b t u z : ℕ) : ℕ :=
  let x := (u^2 - (5*z + 3*t^2)) / b
  if Nat.ble x 255 && Nat.beq (b*x + 5*z + 3*t^2) (u^2) then
    1 <<< (a*t^4 + x^2 + z^2)
  else 0

def offsets (a b : ℕ) :=
  sweep (fun t =>
    sweep (fun i => sweep (point a b t (i+1)) ((i+1)^2/5+1)) 38) 16

def norms (a b : ℕ) :=
  let v := offsets a b
  sweep (fun w => v <<< (w^2)) 256

def multiples : ℕ → ℕ
  | 0 => 1
  | n+1 => let v := multiples n; v ||| (v <<< (16*2^n))

def bits (l : List ℕ) : ℕ :=
  l.foldr (fun i v => (1 <<< i) ||| v) 0

def full := (1 <<< 65536) - 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem table :
    ((norms 9 3 ||| norms 1 1 ||| multiples 12) &&& full) = full ^^^ bits exceptions := by
  decide +kernel

lemma sweep_iff (f : ℕ → ℕ) (k n : ℕ) :
    (sweep f k).testBit n = true ↔ ∃ j < k, (f j).testBit n = true := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    rw [sweep,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hg|rfl
      · exact .inl ⟨j,hg,h⟩
      · exact .inr h

lemma point_iff (a b t u z n : ℕ) (hb : 0 < b) :
    (point a b t u z).testBit n = true ↔
      ∃ x ≤ 255, b*x + 5*z + 3*t^2 = u^2 ∧ a*t^4 + x^2 + z^2 = n := by
  let x := (u^2 - (5*z + 3*t^2)) / b
  have unique (v : ℕ) (hv : b*v + 5*z + 3*t^2 = u^2) : x = v := by
    unfold x
    rw [← hv, add_assoc (b*v),Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hb]
  unfold point
  change (if Nat.ble x 255 && Nat.beq (b*x + 5*z + 3*t^2) (u^2) then
    1 <<< (a*t^4 + x^2 + z^2) else 0).testBit n = true ↔ _
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq]
  split
  · rename_i h
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · exact fun hn => ⟨x,h.1,h.2,hn⟩
    · rintro ⟨v,_,hv,e⟩
      rw [unique v hv,e]
  · rename_i h
    constructor
    · simp
    · rintro ⟨v,hv,g,_⟩
      exact (h (by rw [unique v g]; exact ⟨hv,g⟩)).elim

lemma cauchy (x y z : ℕ) :
    (x+3*y+5*z)^2 ≤ 35*(x^2+y^2+z^2) := by
  zify
  nlinarith [sq_nonneg (3*(x:ℤ)-y),sq_nonneg (5*(x:ℤ)-z),sq_nonneg (5*(y:ℤ)-3*z)]

lemma cutoff {a b t x z w u n : ℕ} (ab : (a = 9 ∧ b = 3) ∨ (a = 1 ∧ b = 1))
    (hn : n < 65536) (e : a*t^4 + x^2 + z^2 + w^2 = n)
    (h : b*x + 5*z + 3*t^2 = u^2) :
    t < 16 ∧ u < 39 ∧ x ≤ 255 ∧ w < 256 := by
  have L : u^4 ≤ 35*n := by
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have he : 3*t^2+3*x+5*z = u^2 := by omega
      have g := cauchy (3*t^2) x z
      rw [he] at g
      nlinarith only [g,e,Nat.zero_le (w^2)]
    · have he : x+3*t^2+5*z = u^2 := by omega
      have g := cauchy x (t^2) z
      rw [he] at g
      nlinarith only [g,e,Nat.zero_le (w^2)]
  have ht : t^4 ≤ a*t^4 := Nat.le_mul_of_pos_left _ (by rcases ab with ab|ab <;> omega)
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hg
    have := Nat.pow_le_pow_left hg 4
    omega
  · by_contra! hg
    have := Nat.pow_le_pow_left hg 4
    omega
  · by_contra! hg
    have := Nat.pow_le_pow_left (show 256 ≤ x by omega) 2
    omega
  · by_contra! hg
    have := Nat.pow_le_pow_left hg 2
    omega

lemma norms_iff (a b n : ℕ) (ab : (a = 9 ∧ b = 3) ∨ (a = 1 ∧ b = 1))
    (hn : n < 65536) : (norms a b).testBit n = true ↔ Form a b n := by
  have hb : 0 < b := by rcases ab with ab|ab <;> omega
  simp only [norms,sweep_iff,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,offsets,point_iff _ _ _ _ _ _ hb]
  constructor
  · rintro ⟨w,_,hw,t,_,i,_,z,_,x,_,h,e⟩
    exact ⟨t,x,z,w,i+1,by omega,by omega,h⟩
  · rintro ⟨t,x,z,w,(_|i),hu,e,h⟩
    · omega
    obtain ⟨ht,hi,hx,hw⟩ := cutoff ab hn e h
    exact ⟨w,hw,by omega,t,ht,i,by omega,z,by omega,x,hx,h,by omega⟩

lemma bits_iff (l : List ℕ) (n : ℕ) :
    (bits l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons i l ih =>
    change ((1 <<< i) ||| bits l).testBit n = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := i)]

lemma multiples_dvd (k n : ℕ) (h : (multiples k).testBit n = true) : 16 ∣ n := by
  induction k generalizing n with
  | zero =>
    rw [multiples, ← pow_zero (2 : ℕ), Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [multiples,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨le,h⟩
    · exact ih _ h
    have := ih _ h
    omega

theorem initial {n : ℕ} (hi : n < 65536) (h16 : ¬16 ∣ n) :
    Good n ↔ n ∉ exceptions := by
  have hm : (multiples 12).testBit n = false :=
    Bool.eq_false_iff.mpr (fun h => h16 (multiples_dvd _ _ h))
  have h := congrArg (fun c : ℕ => c.testBit n) table
  simp only [Nat.testBit_and,full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi,
    decide_true,Bool.and_true,Nat.testBit_xor,Nat.testBit_or,hm,Bool.or_false] at h
  rw [Good,← norms_iff 9 3 n (.inl ⟨rfl,rfl⟩) hi,
    ← norms_iff 1 1 n (.inr ⟨rfl,rfl⟩) hi,← Bool.or_eq_true,h,← bits_iff]
  cases (bits exceptions).testBit n <;> decide

def Chart (a b c D n : ℕ) : Prop :=
  ∃ s t u d w : ℕ, 0 < u ∧ s + 3*t^2 = u^2 ∧
    D*n = D*(a*t^4 + w^2) + s^2 + d^2 ∧ b*d ≤ 5*s ∧
    (b*s < 5*d → (D : ℤ) ∣ (d : ℤ) - c*s)

def Reduced (n : ℕ) := Chart 9 3 13 34 n ∨ Chart 1 1 5 26 n

lemma entry {a b c D n : ℕ} (opt : (b = 3 ∧ c = 13 ∧ D = 34) ∨
    (b = 1 ∧ c = 5 ∧ D = 26)) (h : Form a b n) : Chart a b c D n := by
  obtain ⟨t,x,z,w,u,hu,e,g⟩ := h
  obtain ⟨d,hd⟩ : ∃ d : ℕ, 5*x = b*z+d ∨ b*z = 5*x+d := by
    rcases le_total (b*z) (5*x) with h|h
    · exact ⟨5*x-b*z,.inl (by omega)⟩
    · exact ⟨b*z-5*x,.inr (by omega)⟩
  have sqd : (5*x)^2 + (b*z)^2 = d^2 + 2*(5*x)*(b*z) := by
    rcases hd with h|h <;> rw [h] <;> ring
  refine ⟨b*x+5*z,t,u,d,w,hu,g,?_,?_,?_⟩
  · have hD : D = b^2+25 := by
      rcases opt with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> decide
    rw [hD,← e]
    linear_combination sqd
  · rcases opt with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega
  · intro _
    rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

lemma forward (n : ℕ) : Good n → Reduced n := by
  rintro (h|h)
  · exact .inl (entry (.inl ⟨rfl,rfl,rfl⟩) h)
  · exact .inr (entry (.inr ⟨rfl,rfl,rfl⟩) h)

-- For the reverse implication we only need the two fixed values of D.
-- As in @lee-pedri's sign lemma for R2.H1, combine parity with the odd prime.
lemma signs {p c s d : ℤ} (hp : Prime p) (ho : ¬ 2 ∣ p)
    (hc : 2*p ∣ c^2 + 1) (hd : 2*p ∣ s^2 + d^2) :
    2*p ∣ d - c*s ∨ 2*p ∣ d + c*s := by
  have g : 2*p ∣ (d - c*s)*(d + c*s) := by
    rw [show (d - c*s)*(d + c*s) = s^2+d^2 - (c^2+1)*s^2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hc _)
  have e := Int.prime_two.dvd_or_dvd ((dvd_mul_right 2 p).trans g)
  have aux {x : ℤ} (h : p ∣ x) (t : 2 ∣ x) : 2*p ∣ x := by
    obtain ⟨y,rfl⟩ := h
    rw [mul_comm]
    exact mul_dvd_mul_left p ((Int.prime_two.dvd_or_dvd t).resolve_left ho)
  exact (hp.dvd_or_dvd ((dvd_mul_left p 2).trans g)).imp
    (fun h => aux h (by omega)) (fun h => aux h (by omega))

lemma coordinates {b c D s d : ℕ}
    (opt : (b = 3 ∧ c = 13 ∧ D = 34) ∨ (b = 1 ∧ c = 5 ∧ D = 26))
    (div : (D : ℤ) ∣ (s : ℤ)^2 + (d : ℤ)^2)
    (bound : b*d ≤ 5*s) (edge : b*s < 5*d → (D : ℤ) ∣ (d : ℤ) - c*s) :
    ∃ x z : ℕ, D*(x^2+z^2) = s^2+d^2 ∧ b*x+5*z = s := by
  obtain ⟨e,he,hx,hz,hr⟩ : ∃ e : ℤ, e^2 = (d : ℤ)^2 ∧
      0 ≤ (b : ℤ)*s + 5*e ∧ 0 ≤ 5*(s : ℤ) - b*e ∧ (D : ℤ) ∣ e - c*s := by
    by_cases h : b*s < 5*d
    · exact ⟨d,rfl,by positivity,by exact sub_nonneg.mpr (by exact_mod_cast bound),edge h⟩
    have g : (D : ℤ) ∣ (d : ℤ) - c*s ∨ (D : ℤ) ∣ (d : ℤ) + c*s := by
      rcases opt with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
      · exact signs (p := 17) (by norm_num) (by decide) (by decide) div
      · exact signs (p := 13) (by norm_num) (by decide) (by decide) div
    rcases g with g|g
    · exact ⟨d,rfl,by positivity,sub_nonneg.mpr (by exact_mod_cast bound),g⟩
    · exact ⟨-d,by ring,by rcases opt with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega,
        by rcases opt with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega,by rw [show -(d:ℤ) - c*s = -((d:ℤ)+c*s) by ring]; exact dvd_neg.mpr g⟩
  have dx : (D : ℤ) ∣ (b : ℤ)*s + 5*e := by
    rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have dz : (D : ℤ) ∣ 5*(s : ℤ) - b*e := by
    rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  obtain ⟨x,ex⟩ := dx
  obtain ⟨z,ez⟩ := dz
  have hD : 0 < (D : ℤ) := by rcases opt with h|h <;> omega
  have xp : 0 ≤ x := nonneg_of_mul_nonneg_right (ex ▸ hx) hD
  have zp : 0 ≤ z := nonneg_of_mul_nonneg_right (ez ▸ hz) hD
  have norm : (D : ℤ)*(x^2+z^2) = (s : ℤ)^2 + (d : ℤ)^2 := by
    apply mul_left_cancel₀ hD.ne'
    rw [← mul_assoc,← sq,mul_add,← mul_pow,← mul_pow,← ex,← ez,← he]
    rcases opt with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> norm_num <;> ring
  have lin : (b : ℤ)*x + 5*z = s := by
    rcases opt with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> omega
  lift x to ℕ using xp
  lift z to ℕ using zp
  exact ⟨x,z,by exact_mod_cast norm,by exact_mod_cast lin⟩

lemma recover {a b c D n : ℕ} (opt : (b = 3 ∧ c = 13 ∧ D = 34) ∨
    (b = 1 ∧ c = 5 ∧ D = 26)) (h : Chart a b c D n) : Form a b n := by
  obtain ⟨s,t,u,d,w,hu,g,e,hb,edge⟩ := h
  have dv : D ∣ s^2+d^2 := by
    rw [add_assoc] at e
    exact (Nat.dvd_add_right (dvd_mul_right D _)).mp (e ▸ dvd_mul_right D n)
  obtain ⟨x,z,hn,hl⟩ := coordinates opt (by exact_mod_cast dv) hb edge
  refine ⟨t,x,z,w,u,hu,?_,by rw [hl,g]⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < D by rcases opt with h|h <;> omega)
  linear_combination hn - e

lemma reduced_iff (n : ℕ) : Reduced n ↔ Good n := by
  refine ⟨?_,forward n⟩
  rintro (h|h)
  · exact .inl (recover (.inl ⟨rfl,rfl,rfl⟩) h)
  · exact .inr (recover (.inr ⟨rfl,rfl,rfl⟩) h)

lemma square16 (x : ℕ) :
    (4 ∣ x ∧ x^2 % 16 = 0) ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 16),
    Nat.pow_mod]
  have h : x%16 < 16 := Nat.mod_lt x (by decide)
  interval_cases x%16 <;> decide

lemma fourth16 (t : ℕ) :
    (2 ∣ t ∧ t^4 % 16 = 0) ∨ t^4 % 16 = 1 := by
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd t (by decide : 2 ∣ 16),
    Nat.pow_mod]
  have h : t%16 < 16 := Nat.mod_lt t (by decide)
  interval_cases t%16 <;> decide

set_option maxHeartbeats 1600000 in
lemma div16 {a b t x z w u n : ℕ} (ab : (a = 9 ∧ b = 3) ∨ (a = 1 ∧ b = 1))
    (h : a*t^4 + x^2 + z^2 + w^2 = 16*n)
    (g : b*x + 5*z + 3*t^2 = u^2) :
    2 ∣ t ∧ 4 ∣ x ∧ 4 ∣ z ∧ 4 ∣ w ∧ 2 ∣ u := by
  have all : 2 ∣ t ∧ 4 ∣ x ∧ 4 ∣ z ∧ 4 ∣ w := by
    have hx := square16 x
    have hz := square16 z
    have hw := square16 w
    have ht := fourth16 t
    rcases ab with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  obtain ⟨ht,hx,hz,hw⟩ := all
  refine ⟨ht,hx,hz,hw,Nat.prime_two.dvd_of_dvd_pow (n := 2) ?_⟩
  have h2 := dvd_pow ht (by decide : 2 ≠ 0)
  rw [← g]
  rcases ab with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

lemma scale (a b n : ℕ) (ab : (a = 9 ∧ b = 3) ∨ (a = 1 ∧ b = 1)) :
    Form a b (16*n) ↔ Form a b n := by
  constructor
  · rintro ⟨t,x,z,w,u,hu,h,g⟩
    obtain ⟨⟨v,rfl⟩,⟨y,rfl⟩,⟨r,rfl⟩,⟨s,rfl⟩,⟨d,rfl⟩⟩ := div16 ab h g
    refine ⟨v,y,r,s,d,by omega,?_,?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
      linear_combination h
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      linear_combination g
  · rintro ⟨t,x,z,w,u,hu,rfl,g⟩
    refine ⟨2*t,4*x,4*z,4*w,2*u,by omega,by ring,?_⟩
    linear_combination 4*g

theorem invariant (n j : ℕ) : Good (16^j*n) ↔ Good n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,Good,scale _ _ _ (.inl ⟨rfl,rfl⟩),
      scale _ _ _ (.inr ⟨rfl,rfl⟩)]
    exact ih

/-- The two alternatives using 3x or y alone, in the original coordinates. -/
def FirstTwo (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, x^2+y^2+z^2+w^2 = n ∧
    0 < x+3*y+5*z ∧ IsSquare (x+3*y+5*z) ∧ (IsSquare (3*x) ∨ IsSquare y)

lemma first_iff (n : ℕ) : FirstTwo n ↔ Good n := by
  constructor
  · rintro ⟨x,y,z,w,e,hp,⟨u,hu⟩,hs⟩
    have pos : 0 < u := by by_contra! h; rw [show u = 0 by omega,mul_zero] at hu; omega
    rcases hs with ⟨v,hv⟩|⟨t,ht⟩
    · have hd : 3 ∣ v := Nat.prime_three.dvd_of_dvd_pow (n := 2)
        (by rw [sq,← hv]; exact dvd_mul_right _ _)
      obtain ⟨t,rfl⟩ := hd
      have hx : x = 3*t^2 := by nlinarith only [hv]
      subst x
      exact .inl ⟨t,y,z,w,u,pos,by linear_combination e,by linear_combination hu⟩
    · subst y
      exact .inr ⟨t,x,z,w,u,pos,by linear_combination e,by linear_combination hu⟩
  · rintro (⟨t,x,z,w,u,hu,e,g⟩ | ⟨t,x,z,w,u,hu,e,g⟩)
    · refine ⟨3*t^2,x,z,w,by linear_combination e,?_,⟨u,by linear_combination g⟩,
        Or.inl ⟨3*t,by ring⟩⟩
      have := Nat.pow_pos hu (n := 2)
      omega
    · refine ⟨x,t^2,z,w,by linear_combination e,?_,⟨u,by linear_combination g⟩,
        Or.inr ⟨t,sq t⟩⟩
      have := Nat.pow_pos hu (n := 2)
      omega

def Third (n : ℕ) : Prop :=
  ∃ x y z w u : ℕ, 0 < u ∧ x^2+y^2+(z^2)^2+w^2 = n ∧ x+3*y+5*z^2 = u^2

-- Base witnesses from @Falcury's R2 reduction, recorded using the square root of z.
lemma third_base {n : ℕ} (h : n ∈ exceptions) : Third n := by
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,2,1,1,4,by decide⟩
  · exact ⟨1,5,2,1,6,by decide⟩
  · exact ⟨5,5,1,7,5,by decide⟩
  · exact ⟨5,2,1,9,4,by decide⟩
  · exact ⟨5,2,1,11,4,by decide⟩
  · exact ⟨10,2,0,8,4,by decide⟩
  · exact ⟨6,10,0,8,6,by decide⟩
  · exact ⟨10,2,0,12,4,by decide⟩
  · exact ⟨13,2,3,3,8,by decide⟩
  · exact ⟨5,2,1,17,4,by decide⟩
  · exact ⟨14,10,2,12,8,by decide⟩
  · exact ⟨13,2,3,15,8,by decide⟩
  · exact ⟨5,2,1,29,4,by decide⟩
  · exact ⟨26,6,2,32,8,by decide⟩
  · exact ⟨38,2,2,20,8,by decide⟩
  · exact ⟨14,34,4,44,14,by decide⟩

lemma third_scale (n j : ℕ) (h : Third n) : Third (16^j*n) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨x,y,z,w,u,hu,e,g⟩ := ih
    rw [pow_succ',mul_assoc,← e]
    exact ⟨4*x,4*y,2*z,4*w,2*u,by omega,by ring,by linear_combination 4*g⟩

/-- Classification for every scale above a base below 2^16.
The 16 exceptional bases need the square-z alternative at every scale. -/
theorem classify {n : ℕ} (hi : n < 65536) (h16 : ¬16 ∣ n) (j : ℕ) :
    (Reduced (16^j*n) ↔ n ∉ exceptions) ∧
    (FirstTwo (16^j*n) ↔ n ∉ exceptions) ∧
    (n ∈ exceptions → Third (16^j*n)) := by
  have h := (invariant n j).trans (initial hi h16)
  exact ⟨(reduced_iff _).trans h,(first_iff _).trans h,
    fun he => third_scale _ _ (third_base he)⟩

/-- The two restricted forms fail on every member of each listed family. -/
theorem necessary {n : ℕ} (h : n ∈ exceptions) (j : ℕ) :
    ¬Reduced (16^j*n) ∧ ¬FirstTwo (16^j*n) ∧ Third (16^j*n) := by
  have bounds : n < 65536 ∧ ¬16 ∣ n := by
    simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨a,b,c⟩ := classify bounds.1 bounds.2 j
  exact ⟨fun hx => a.mp hx h,fun hx => b.mp hx h,c h⟩

end Sun135

open Sun135

theorem OMA.solution : OMA.R_oeis_a300752_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn h16 hex
  have he : n ∉ exceptions := by
    simpa only [exceptions,List.mem_cons,List.not_mem_nil,or_false] using hex
  have h : Reduced n := by simpa using (classify (by omega) h16 0).1.mpr he
  rcases h with ⟨s,t,u,d,w,hu,g,h⟩|⟨s,t,u,d,w,hu,g,h⟩
  · exact ⟨s,t,u,d,w,hu,g,.inl h⟩
  · exact ⟨s,t,u,d,w,hu,g,.inr h⟩
