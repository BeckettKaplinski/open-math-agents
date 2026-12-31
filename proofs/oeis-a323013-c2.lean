import OMAStatements.S_oeis_a323013_c2

open OMA.S_oeis_a323013_c2 Nat

namespace A323013

/- The proposed first column is used only to construct a witness.
The shift t lets us study an entire column using two consecutive terms. -/
def idx (n : ℕ) := (3 * n + 1) / 2

def B : ℕ → ℕ → ℕ → ℕ
  | n, 0, t => fib (idx n + t)
  | n, k + 1, t => B n k t + B (n - 1) k t

def C (n k : ℕ) := B n k 0

lemma add2 (n k t : ℕ) : B n k (t+2) = B n k t + B n k (t+1) := by
  induction k generalizing n with
  | zero => simp only [B, ← Nat.add_assoc, fib_add_two]
  | succ k ih =>
    simp only [B, ih]
    omega

lemma add3 (n k t : ℕ) : B n k (t+3) = B n k t + 2 * B n k (t+1) := by
  rw [add2 n k (t+1), add2 n k t]
  omega

lemma shift (n k t : ℕ) (h : k < n) : B (n+2) k t = B n k (t+3) := by
  induction k generalizing n with
  | zero =>
    simp only [B, idx]
    congr 1
    omega
  | succ k ih =>
    simp only [B]
    rw [ih n (by omega), show n+2-1 = n-1+2 by omega,
      ih (n-1) (by omega)]

lemma divisibility (n k t : ℕ) (h : k < n) : 2^(k/2) ∣ B n k t := by
  induction k using Nat.strong_induction_on generalizing n t with
  | h k ih =>
    match k with
    | 0 | 1 => simp
    | k+2 =>
      have hs : B n k t = B (n-2) k t + 2 * B (n-2) k (t+1) := by
        rw [← add3, ← shift _ _ _ (by omega), Nat.sub_add_cancel (by omega)]
      simp only [B]
      rw [hs, show n-1-1 = n-2 by omega,
        show (k+2)/2 = k/2+1 by omega, pow_succ]
      have hd := dvd_add (dvd_add (ih k (by omega) (n-2) t (by omega))
        (ih k (by omega) (n-2) (t+1) (by omega))) (ih k (by omega) (n-1) t (by omega))
      convert Nat.mul_dvd_mul_right hd 2 using 1
      omega

lemma bounds (n k t : ℕ) (h : k < n) :
    fib (idx n + t) ≤ B n k t ∧ B n k t < fib (idx n + t + 2*k + 2) := by
  induction k generalizing n with
  | zero =>
    simp only [B, Nat.mul_zero, Nat.add_zero, fib_add_two]
    have := fib_pos.mpr (show 0 < idx n + t + 1 by omega)
    omega
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih n (by omega)
    have h3 := (ih (n-1) (by omega)).2
    have h4 := fib_mono (show idx (n-1) + t + 2*k + 2 ≤ idx n + t + 2*k + 2 + 1 by
      unfold idx
      omega)
    rw [B, show idx n + t + 2*(k+1) + 2 = idx n + t + 2*k + 2 + 2 by omega,
      fib_add_two (n := idx n + t + 2*k + 2)]
    omega

/- If 2^(s+3) divides a positive Fibonacci number, its index
is at least 6 * 2^s. First force divisibility of the index by 12
when s > 0, then use the doubling identity. -/
lemma twelve {i : ℕ} (h : 16 ∣ fib i) : 12 ∣ i := by
  have hd : 16 ∣ fib (Nat.gcd i 12) := by
    rw [fib_gcd]
    exact Nat.dvd_gcd h (by decide)
  have hle : Nat.gcd i 12 ≤ 12 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right i 12)
  have hp : 0 < Nat.gcd i 12 := Nat.gcd_pos_of_pos_right _ (by decide)
  have he : Nat.gcd i 12 = 12 := by
    generalize Nat.gcd i 12 = q at *
    interval_cases q <;> revert hd <;> decide
  rw [← he]
  exact Nat.gcd_dvd_left i 12

lemma index_lower (s i : ℕ) (hi : 0 < i) (hd : 2^(s+3) ∣ fib i) :
    6 * 2^s ≤ i := by
  induction s generalizing i with
  | zero =>
    have := Nat.le_of_dvd (fib_pos.mpr hi) hd
    by_contra! hl
    norm_num at hl
    interval_cases i <;> revert this <;> decide
  | succ s ih =>
    have h16 : 16 ∣ fib i :=
      dvd_trans (show 2^4 ∣ 2^(s+1+3) from pow_dvd_pow 2 (by omega)) hd
    obtain ⟨q,hq⟩ := twelve h16
    let j := 6*q
    have hij : i = 2*j := by unfold j; omega
    have he : 8 ∣ fib j := by
      have hg : Nat.gcd 6 j = 6 := Nat.gcd_eq_left (show 6 ∣ j from ⟨q,rfl⟩)
      have hh := Nat.gcd_dvd_right (fib 6) (fib j)
      rw [← fib_gcd, hg] at hh
      exact hh
    have ho : ¬ 2 ∣ fib (j+1) := by
      intro h
      have := Nat.dvd_gcd (show 2 ∣ fib j by omega) h
      rw [(fib_coprime_fib_succ j).gcd_eq_one] at this
      omega
    let w := fib (j+1) - fib j / 2
    have hm := fib_le_fib_succ (n := j)
    have hw : 2 * fib (j+1) - fib j = 2*w := by unfold w; omega
    have hc : Nat.Coprime 2 w := by
      rw [Nat.coprime_two_left]
      unfold w
      exact ⟨(fib (j+1) - fib j / 2) / 2, by omega⟩
    rw [hij, fib_two_mul, hw, show s+1+3 = s+3+1 by omega, pow_succ,
      Nat.mul_comm (2^_), ← Nat.mul_left_comm, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    have hsub := ih j (by omega) ((hc.pow_left _).dvd_of_dvd_mul_right hd)
    rw [pow_succ]
    omega

lemma gap (k : ℕ) (hk : 16 ≤ k) :
    8*k+14 ≤ 6 * 2^(k/2-3) := by
  suffices aux : ∀ s : ℕ, 5 ≤ s → 16*s+70 ≤ 6*2^s by
    have := aux (k/2-3) (by omega)
    omega
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; omega

lemma eval_add (n k r : ℕ) : B n k (r+1) = B n k 0 * fib r + B n k 1 * fib (r+1) := by
  induction k generalizing n with
  | zero =>
    simp only [B, Nat.add_zero, ← Nat.add_assoc]
    exact fib_add _ _
  | succ k ih =>
    simp only [B, ih, Nat.add_mul]
    omega

lemma cancel_coeff {x y p q a b : ℕ} (hc : Nat.Coprime a b) (hx : x < b) (hp : p < b)
    (he : x*a+y*b = p*a+q*b) : x = p := by
  have aux : ∀ x y p q : ℕ, x ≤ p → p < b → x*a+y*b = p*a+q*b → x = p := by
    intro u v w z hu hw h
    have hd : b ∣ (w-u)*a := by
      rw [Nat.sub_mul, show w*a-u*a = v*b-z*b by omega]
      exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have hd' := hc.symm.dvd_of_dvd_mul_right hd
    by_contra hne
    have := Nat.le_of_dvd (show 0 < w-u by omega) hd'
    omega
  rcases le_total x p with h|h
  · exact aux x y p q h hp he
  · exact (aux p q x y h hx he.symm).symm

/- For a boundary row n = k+1 or k+2, equality with fib i would
force the shift t to be large. Expanding both sides in fib (t-1)
and fib t then determines both coefficients, since the first
coefficient lies below fib t. Both boundary coefficients are even,
whereas consecutive Fibonacci numbers are coprime. -/
lemma large (n k t i : ℕ) (hn : k < n) (hn' : n ≤ k+2) (hk : 16 ≤ k) :
    B n k t ≠ fib i := by
  intro e
  have hd := divisibility n k t hn
  rw [e, show k/2 = k/2-3+3 by omega] at hd
  obtain ⟨hlo,hhi⟩ := bounds n k t hn
  rw [e] at hlo hhi
  have hn2 : 2 ≤ idx n := by unfold idx; omega
  have hl : idx n + t ≤ i := by
    by_contra! h
    have hp : 2 ≤ i := by
      have hh := fib_mono (show 3 ≤ idx n+t by unfold idx; omega)
      by_contra! hx
      have h1 := fib_mono (show i ≤ 1 by omega)
      norm_num [fib_add_two] at hh h1
      omega
    exact (not_lt_of_ge hlo) ((fib_lt_fib hp).mpr h)
  have hu : i < idx n + t + 2*k + 2 := lt_of_not_ge (fun h => hhi.not_ge (fib_mono h))
  have hh := index_lower (k/2-3) i (by omega) hd
  have hg := gap k hk
  have hidx : idx n ≤ 2*k+4 := by unfold idx; omega
  have ht : idx n + 2*k + 2 < t := by omega
  obtain ⟨u,hu'⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  subst t
  let r := i - (u+1)
  have hr : r + u + 1 = i := by unfold r; omega
  have hr2 : 2 ≤ r := by unfold r; omega
  have hr3 : r < u+1 := by unfold r; omega
  rw [eval_add, ← hr, fib_add r u] at e
  have h0 := (bounds n k 0 hn).2
  rw [Nat.add_zero] at h0
  have he := cancel_coeff (fib_coprime_fib_succ u)
    (lt_of_lt_of_le h0 (fib_mono ht.le)) ((fib_lt_fib hr2).mpr hr3) e
  rw [he, Nat.add_left_cancel_iff] at e
  have he' := Nat.eq_of_mul_eq_mul_right (fib_pos.mpr (by omega : 0 < u+1)) e
  have hdiv : ∀ v, 2 ∣ B n k v := fun v =>
    dvd_trans (dvd_pow_self 2 (by omega : k/2 ≠ 0)) (divisibility n k v hn)
  have h2 := Nat.dvd_gcd (hdiv 0) (hdiv 1)
  rw [he, he', (fib_coprime_fib_succ r).gcd_eq_one] at h2
  omega


/- Four boundary values suffice. Moving two rows down advances
the Fibonacci parameter by three. -/
def step (v : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a,b),(c,d)) := v
  ((a+c,b+d),(a+2*b+c,2*a+3*b+d))

def edge : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1,2),(2,3))
  | k+1 => step (edge k)

lemma edge_eq (k : ℕ) :
    edge k = ((B (k+1) k 0, B (k+1) k 1), (B (k+2) k 0, B (k+2) k 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h3 := shift (k+1) k 0 (by omega)
    have h4 := shift (k+1) k 1 (by omega)
    rw [add3] at h3
    rw [add3, add2 k.succ k 0] at h4
    change B (k+3) k 0 = B (k+1) k 0 + 2 * B (k+1) k 1 at h3
    change B (k+3) k 1 = B (k+1) k 1 + 2 * (B (k+1) k 0 + B (k+1) k 1) at h4
    rw [edge, ih]
    simp only [step, B, Prod.mk.injEq, Nat.reduceAdd, Nat.add_assoc,
      show k+2-1 = k+1 by omega, show k+3-1 = k+2 by omega]
    omega

def bracket (v : ℕ × ℕ) (a : ℕ) : Prop :=
  fib a < v.1 ∧ v.1 < fib (a+1) ∧ fib (a+1) < v.2 ∧ v.2 < fib (a+2)

/- The two indices on each line give strict Fibonacci bounds for
the two boundary rows. Only the column index is bounded here. -/
set_option maxHeartbeats 800000 in
lemma boundary (k : ℕ) (hk : 2 ≤ k) (hk' : k < 16) :
    ∃ a b, bracket (edge k).1 a ∧ bracket (edge k).2 b := by
  unfold bracket
  interval_cases k
  · exact ⟨6, 7, by decide +kernel⟩
  · exact ⟨8, 10, by decide +kernel⟩
  · exact ⟨11, 12, by decide +kernel⟩
  · exact ⟨13, 14, by decide +kernel⟩
  · exact ⟨15, 17, by decide +kernel⟩
  · exact ⟨18, 19, by decide +kernel⟩
  · exact ⟨20, 21, by decide +kernel⟩
  · exact ⟨22, 24, by decide +kernel⟩
  · exact ⟨24, 26, by decide +kernel⟩
  · exact ⟨27, 28, by decide +kernel⟩
  · exact ⟨29, 31, by decide +kernel⟩
  · exact ⟨31, 33, by decide +kernel⟩
  · exact ⟨34, 35, by decide +kernel⟩
  · exact ⟨36, 38, by decide +kernel⟩

lemma extend (n k a : ℕ) (h : bracket (B n k 0, B n k 1) a) (t : ℕ) :
    fib (a+t) < B n k t ∧ B n k t < fib (a+t+1) := by
  change fib a < B n k 0 ∧ B n k 0 < fib (a+1) ∧
    fib (a+1) < B n k 1 ∧ B n k 1 < fib (a+2) at h
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => exact ⟨h.1, h.2.1⟩
    | 1 => exact h.2.2
    | t+2 =>
      have h1 := ih t (by omega)
      have h2 := ih (t+1) (by omega)
      simp only [← Nat.add_assoc] at h2 ⊢
      rw [add2, fib_add_two (n := a+t+1), fib_add_two (n := a+t)]
      change fib (a+t+1) < B n k (t+1) ∧ B n k (t+1) < fib (a+t+2) at h2
      rw [fib_add_two (n := a+t)] at h2
      omega

lemma no_fib (n k t i : ℕ) (hn : k < n) (hk : 2 ≤ k) : B n k t ≠ fib i := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases hn' : n ≤ k+2
    · by_cases h : 16 ≤ k
      · exact large n k t i hn hn' h
      obtain ⟨a,b,hb⟩ := boundary k hk (by omega)
      rw [edge_eq] at hb
      obtain ⟨a,ha⟩ : ∃ a, bracket (B n k 0, B n k 1) a := by
        rcases (show n = k+1 ∨ n = k+2 by omega) with rfl|rfl
        · exact ⟨_,hb.1⟩
        · exact ⟨_,hb.2⟩
      obtain ⟨h1,h2⟩ := extend n k a ha t
      intro e
      rw [e] at h1 h2
      rcases le_or_gt i (a+t) with hle | hgt
      · exact h1.not_ge (fib_mono hle)
      · exact h2.not_ge (fib_mono hgt)
    · have hs := shift (n-2) k t (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hs
      rw [hs]
      exact ih (n-2) (by omega) (t+3) (by omega)


/- Separation of the first two entries from all earlier entries. -/
lemma first (n : ℕ) : C n 0 = fib (idx n) := rfl

lemma recC (n k : ℕ) : C n (k+1) = C n k + C (n-1) k := by
  simp only [C, B]

lemma first_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) : C m 0 < C n 0 := by
  rw [first, first, fib_lt_fib (by unfold idx; omega)]
  unfold idx
  omega

lemma first_second (n : ℕ) (hn : 2 ≤ n) : C n 0 < C n 1 := by
  rw [recC, first (n-1)]
  have h := fib_pos.mpr (show 0 < idx (n-1) by unfold idx; omega)
  omega

lemma second_lt (m n : ℕ) (hm : 2 ≤ m) (hmn : m < n) : C m 1 < C n 0 := by
  rw [recC, first, first, first]
  have h : idx m + 2 = idx (m+1) ∨ idx (m-1) + 2 = idx m := by
    unfold idx
    omega
  rcases h with h|h
  · have h1 := fib_mono (show idx m + 2 ≤ idx n by unfold idx at *; omega)
    rw [fib_add_two] at h1
    have h2 := (fib_lt_fib (show 2 ≤ idx (m-1) by unfold idx; omega)).mpr
      (show idx (m-1) < idx m + 1 by unfold idx; omega)
    omega
  · have h1 := fib_mono (show idx m + 1 ≤ idx n by unfold idx; omega)
    have h2 := fib_lt_fib_succ (show 2 ≤ idx (m-1) by unfold idx; omega)
    rw [← h, fib_add_two (n := idx (m-1)+1)] at h1
    rw [← h]
    rw [show idx (m-1)+1+1 = idx (m-1)+2 by omega] at h1
    omega

lemma second_odd (n : ℕ) (hn : 2 ≤ n) : ¬ 2 ∣ C n 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> decide
    have he := shift (n-2) 1 0 (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n), add3] at he
    have h' := ih (n-2) (by omega) (by omega)
    unfold C at *
    omega

lemma fresh (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ 1) : ¬ Used C n (C n k) := by
  rintro ⟨m,l,hm,hl,he⟩
  have hb : C n 0 ≤ C n k := by
    interval_cases k
    · exact le_rfl
    · exact (first_second n hn).le
  match l with
  | 0 => exact (first_lt (by omega : 0 < m) hm).not_ge (he ▸ hb : C n 0 ≤ C m 0)
  | 1 =>
    have := second_lt m n (by omega) hm
    omega
  | l+2 =>
    interval_cases k
    · exact no_fib m (l+2) 0 (idx n) hl (by omega) he
    · have hd : 2 ∣ C m (l+2) :=
        dvd_trans (dvd_pow_self 2 (by omega : (l+2)/2 ≠ 0)) (divisibility m (l+2) 0 hl)
      rw [he] at hd
      exact second_odd n hn hd

lemma cover (n i : ℕ) (hn : 1 ≤ n) (hi : 0 < i) (h : fib i < C n 0) :
    Used C n (fib i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have := fib_mono hi
    change fib i < 1 at h
    rw [fib_one] at this
    omega
  | succ m hm ih =>
    rcases lt_trichotomy (fib i) (C m 0) with hlt|he|hgt
    · obtain ⟨r,k,hr,hk,hv⟩ := ih hlt
      exact ⟨r,k,by omega,hk,hv⟩
    · exact ⟨m,0,by omega,hm,he.symm⟩
    · rw [first] at h hgt
      have hl : idx m < i := lt_of_not_ge (fun hle => hgt.not_ge (fib_mono hle))
      have hu : i < idx (m+1) := lt_of_not_ge (fun hle => h.not_ge (fib_mono hle))
      have hs : 1 < m ∧ i = idx (m-1) + 2 ∧ idx m = idx (m-1) + 1 := by
        unfold idx at *
        omega
      refine ⟨m,1,by omega,hs.1,?_⟩
      rw [recC, first, first, hs.2.1, hs.2.2, fib_add_two, Nat.add_comm]

lemma candidate : Greedy C := by
  refine ⟨rfl, ?_, fun n k _ => recC n k⟩
  intro n hn
  constructor
  · refine ⟨⟨idx n, by unfold idx; omega, (first n).symm⟩, fresh n 0 hn (by decide), ?_⟩
    rw [← recC]
    exact fresh n 1 hn (by decide)
  · rintro x ⟨⟨i,hi,rfl⟩,hne,_⟩
    exact le_of_not_gt (fun h => hne (cover n i (by omega) hi h))


/- Greedy minimality determines the triangle on its valid cells. -/
lemma unique {T : ℕ → ℕ → ℕ} (hT : Greedy T) (n k : ℕ) (hk : k < n) :
    T n k = C n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    induction k with
    | zero =>
      by_cases hn : 2 ≤ n
      · have prev : T (n-1) 0 = C (n-1) 0 := ih (n-1) (by omega) 0 (by omega)
        have used : ∀ x, Used T n x ↔ Used C n x := by
          intro x
          constructor
          · rintro ⟨m,k,hm,hk,hx⟩
            exact ⟨m,k,hm,hk,(ih m hm k hk).symm.trans hx⟩
          · rintro ⟨m,k,hm,hk,hx⟩
            exact ⟨m,k,hm,hk,(ih m hm k hk).trans hx⟩
        have he : {x | Eligible T n x} = {x | Eligible C n x} := by
          ext x
          simp only [Set.mem_ofPred_eq, Eligible, prev, used]
        have ht := hT.2.1 n hn
        rw [he] at ht
        exact ht.unique (candidate.2.1 n hn)
      · have : n = 1 := by omega
        subst n
        exact hT.1.trans candidate.1.symm
    | succ k ihk =>
      rw [hT.2.2 n k hk, recC, ihk (by omega), ih (n-1) (by omega) k (by omega)]

def Diff (x : ℕ) : Prop :=
  ∃ i j : ℕ, x < fib i ∧ (∀ i' : ℕ, x < fib i' → fib i ≤ fib i') ∧ x + fib j = fib i

lemma next_fib {x p j : ℕ} (hp : fib p ≤ x) (hj : 0 < j) (he : x + fib j = fib (p+1)) :
    Diff x := by
  have := fib_pos.mpr hj
  refine ⟨p+1,j,by omega,?_,he⟩
  intro i hi
  exact fib_mono (show p < i from lt_of_not_ge (fun h => hi.not_ge ((fib_mono h).trans hp)))

lemma diff_base (n k t : ℕ) (hk : k ≤ 2) (hn : k < n) (hn' : n ≤ k+2) :
    Diff (B n k t) := by
  have h2 := fib_add_two (n := t+1)
  have h3 := fib_add_two (n := t+2)
  have h4 := fib_add_two (n := t+3)
  have h5 := fib_add_two (n := t+4)
  have h6 := fib_add_two (n := t+5)
  have h7 := fib_add_two (n := t+6)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5 h6 h7
  interval_cases k <;> interval_cases n <;>
    simp only [B, idx, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
      Nat.add_comm _ t]
  · apply next_fib (p := t+2) (j := t+1) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · apply next_fib (p := t+3) (j := t+2) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · apply next_fib (p := t+4) (j := t+3) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · apply next_fib (p := t+5) (j := t+2) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · apply next_fib (p := t+6) (j := t+4) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · apply next_fib (p := t+7) (j := t+2) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

lemma differences (n k t : ℕ) (hn : k < n) (hk : k ≤ 2) : Diff (B n k t) := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases h : n ≤ k+2
    · exact diff_base n k t hk hn h
    have hs := shift (n-2) k t (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hs
    rw [hs]
    exact ih (n-2) (by omega) (t+3) (by omega)

end A323013

open A323013

theorem OMA.solution : type_of% @OMA.S_oeis_a323013_c2.main := by
  refine ⟨⟨C,candidate⟩, ?_⟩
  intro T hT n k hk hk' hn
  rw [A323013.unique hT n (k-1) (by omega)]
  exact differences n (k-1) 0 (by omega) (by omega)

