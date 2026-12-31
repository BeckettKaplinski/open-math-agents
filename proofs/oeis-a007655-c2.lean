import OMAStatements.S_oeis_a007655_c2

open OMA.S_oeis_a007655_c2

private def P : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (P n).1 + 3 * (P n).2, (P n).1 + 2 * (P n).2)

private def X (n : ℕ) := (P n).1
private def Y (n : ℕ) := (P n).2
private theorem xs (n : ℕ) : X (n+1) = 2*X n+3*Y n := rfl
private theorem ys (n : ℕ) : Y (n+1) = X n+2*Y n := rfl

private theorem pell (n : ℕ) : X n ^ 2 - 3 * Y n ^ 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [xs, ys]; linear_combination ih

private theorem pos (n : ℕ) : 1 ≤ X n ∧ 0 ≤ Y n := by
  induction n with
  | zero => decide
  | succ n ih => rw [xs, ys]; omega

private theorem inc : StrictMono X := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := pos n
  rw [xs]
  omega

private theorem classify (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 - 3*y^2 = 1) : ∃ n, x = X n ∧ y = Y n := by
  induction e : x.toNat using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases z : y = 0
    · have : x = 1 := by
        rw [z] at h
        have hh : (x-1)*(x+1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hh with hh|hh <;> omega
      exact ⟨0, this, z⟩
    have ya : 1 ≤ y := by omega
    have ha : x ≤ 2*y := by
      by_contra! hn
      nlinarith [mul_pos (show 0 < x-2*y by omega) (show 0 < x+2*y by omega),
        mul_nonneg (show 0 ≤ y-1 by omega) (show 0 ≤ y+1 by omega)]
    have hb : 3*y ≤ 2*x := by
      by_contra! hn
      nlinarith [mul_pos (show 0 < 3*y-2*x by omega) (show 0 < 3*y+2*x by omega)]
    have hc : (2*x-3*y).toNat < k := by omega
    obtain ⟨n, hn, hm⟩ := ih _ hc (2*x-3*y) (2*y-x) (by omega) (by omega)
      (by linear_combination h) rfl
    refine ⟨n+1, ?_, ?_⟩
    · rw [xs]; omega
    · rw [ys]; omega

private theorem addP (a b : ℕ) :
    X (a+b) = X a*X b + 3*Y a*Y b ∧ Y (a+b) = X a*Y b + Y a*X b := by
  induction b with
  | zero => simp [X, Y, P]
  | succ b ih =>
    rw [Nat.add_succ, xs (a+b), ys (a+b), xs b, ys b, ih.1, ih.2]
    constructor <;> ring

private theorem rems (n : ℕ) :
    X n % 3 = (if n % 2 = 0 then 1 else 2) ∧ X n % 2 = (if n % 2 = 0 then 1 else 0) ∧
    Y n % 2 = n % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [xs, ys]
    split at ih <;> split <;> omega

private theorem yfour (n : ℕ) : Y (2*n) % 4 = 0 := by
  have h := (addP n n).2
  rw [← two_mul] at h
  have r := rems n
  by_cases e : n % 2 = 0
  · have d : Y n % 2 = 0 := by omega
    rw [show Y n = 2*(Y n / 2) by omega] at h
    rw [h, show X n * (2*(Y n / 2)) + 2*(Y n / 2)*X n = 4*(X n*(Y n/2)) by ring]
    omega
  · have d : X n % 2 = 0 := by simp [e] at r; omega
    rw [show X n = 2*(X n / 2) by omega] at h
    rw [h, show 2*(X n / 2)*Y n + Y n*(2*(X n / 2)) = 4*(X n/2*Y n) by ring]
    omega

private theorem nth_of_seq (p : ℕ → Prop) (f : ℕ → ℕ) (hf : StrictMono f)
    (hp : ∀ k, p k ↔ ∃ i, k = f i) (i : ℕ) : Nat.nth p i = f i := by
  have hr : Set.ofPred p = Set.range f := by
    ext k
    exact (hp k).trans (exists_congr fun _ => eq_comm)
  have hi : (Set.ofPred p).Infinite := hr ▸ Set.infinite_range_of_injective hf.injective
  have all (n : ℕ) (h : (Set.ofPred p).Finite) : n < h.toFinset.card := (hi h).elim
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (fun k hk => by obtain ⟨j, hj⟩ := (hp k).mp hk; exact ⟨j, all j, hj.symm⟩)
    (fun j _ => (hp _).mpr ⟨j, rfl⟩) (hf.strictMonoOn _) (all i)).symm

private def ka (i : ℕ) := ((X (2*i)-1)/2).toNat
private def kb (i : ℕ) := ((X (2*i+1)+1)/3).toNat
private def kc (i : ℕ) := if i = 0 then 0 else (X (i-1)^2).toNat

private theorem ka_eq (i : ℕ) : 2*(ka i : ℤ)+1 = X (2*i) := by
  have h := pos (2*i)
  have r := (rems (2*i)).2.1
  simp [ka] at *
  omega

private theorem kb_eq (i : ℕ) : 3*(kb i : ℤ)-1 = X (2*i+1) := by
  have h := pos (2*i+1)
  have r := (rems (2*i+1)).1
  simp [kb] at *
  omega

private theorem pa (k : ℕ) : IsA007654 k ↔ ∃ i, k = ka i := by
  constructor
  · rintro ⟨hd, a, ha⟩
    have h : k*(k+1) = 12*(a*a) := by omega
    have hz : (k:ℤ)*((k:ℤ)+1) = 12*((a:ℤ)*a) := by exact_mod_cast h
    obtain ⟨j, hj, hy⟩ := classify (2*k+1) (4*a) (by positivity) (by positivity)
      (by nlinarith)
    have r := (rems j).2.2
    refine ⟨j/2, ?_⟩
    have he := ka_eq (j/2)
    rw [show 2*(j/2) = j by omega] at he
    omega
  · rintro ⟨i, rfl⟩
    have h := pell (2*i)
    have hy := yfour i
    have hn := (pos (2*i)).2
    have hx := ka_eq i
    let a := (Y (2*i)/4).toNat
    have ha : Y (2*i) = 4*(a:ℤ) := by dsimp [a]; omega
    have hz : (ka i : ℤ)*((ka i : ℤ)+1) = 12*((a:ℤ)*a) := by
      rw [← hx, ha] at h
      nlinarith
    have ht : ka i*(ka i+1) = 12*(a*a) := by exact_mod_cast hz
    exact ⟨⟨a*a, ht⟩, a, by omega⟩

private theorem pb (k : ℕ) : IsA046184 k ↔ ∃ i, k = kb i := by
  constructor
  · rintro ⟨hk, a, ha⟩
    have hs : ((3*k-2 : ℕ):ℤ) = 3*(k:ℤ)-2 := by omega
    have hz : (k:ℤ)*((3*k-2 : ℕ):ℤ) = (a:ℤ)*a := by exact_mod_cast ha
    rw [hs] at hz
    obtain ⟨j, hj, hy⟩ := classify (3*k-1) a (by omega) (by positivity) (by nlinarith)
    have r := (rems j).1
    have hj' : 2*(j/2)+1 = j := by split at r <;> omega
    have he := kb_eq (j/2)
    rw [hj'] at he
    exact ⟨j/2, by omega⟩
  · rintro ⟨i, rfl⟩
    have hx := kb_eq i
    have hk : 1 ≤ kb i := by have := pos (2*i+1); omega
    have h := pell (2*i+1)
    let a := (Y (2*i+1)).toNat
    have hy : (a:ℤ) = Y (2*i+1) := Int.toNat_of_nonneg (pos _).2
    have hs : ((3*kb i-2 : ℕ):ℤ) = 3*(kb i:ℤ)-2 := by omega
    refine ⟨hk, a, ?_⟩
    have hz : (kb i:ℤ)*((3*kb i-2 : ℕ):ℤ) = (a:ℤ)*a := by
      rw [hs, hy]
      rw [← hx] at h
      nlinarith
    exact_mod_cast hz

private theorem zero_norm (a b : ℕ) (h : a*a = 3*(b*b)) : a = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_contra ha
    have p : Nat.Prime 3 := by decide
    have da : 3 ∣ a := by
      have d : 3 ∣ a*a := ⟨b*b, h⟩
      exact (p.dvd_mul.mp d).elim id id
    have e : a = 3*(a/3) := by omega
    have h' : b*b = 3*((a/3)*(a/3)) := by
      conv at h => lhs; rw [e]
      nlinarith only [h]
    have db : 3 ∣ b := by
      have d : 3 ∣ b*b := ⟨_, h'⟩
      exact (p.dvd_mul.mp d).elim id id
    have e' : b = 3*(b/3) := by omega
    have h'' : (a/3)*(a/3) = 3*((b/3)*(b/3)) := by
      conv at h' => lhs; rw [e']
      nlinarith only [h']
    have := ih (a/3) (by omega) (b/3) h''
    omega

private theorem pc (k : ℕ) : IsA055793 k ↔ ∃ i, k = kc i := by
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha, kc]⟩
    have hm : (a*a)%3 = 0 ∨ (a*a)%3 = 1 := by
      rw [Nat.mul_mod]
      have h : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
      rcases h with h|h|h <;> simp [h]
    have ht : a*a = 3*(b*b) ∨ a*a = 3*(b*b)+1 := by omega
    have hp : (a:ℤ)^2 - 3*(b:ℤ)^2 = 1 := by
      rcases ht with h|h
      · exfalso
        exact ha (zero_norm a b h)
      · have hz : (a:ℤ)*(a:ℤ) = 3*((b:ℤ)*(b:ℤ))+1 := by exact_mod_cast h
        nlinarith
    obtain ⟨i, hi, _⟩ := classify a b (by positivity) (by positivity) hp
    refine ⟨i+1, ?_⟩
    have hx : X i^2 = ((a*a : ℕ):ℤ) := by
      push_cast
      rw [← hi, pow_two]
    simpa only [kc, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hx,
      Int.toNat_natCast]
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | succ i =>
      have hx : ((X i).toNat : ℤ) = X i := Int.toNat_of_nonneg (by have := pos i; omega)
      have hy : ((Y i).toNat : ℤ) = Y i := Int.toNat_of_nonneg (pos i).2
      have hz : ((X i).toNat:ℤ) * ((X i).toNat:ℤ) =
          3*(((Y i).toNat:ℤ)*((Y i).toNat:ℤ))+1 := by
        rw [hx, hy]
        nlinarith [pell i]
      have ht : (X i).toNat * (X i).toNat = 3*((Y i).toNat*(Y i).toNat)+1 := by
        exact_mod_cast hz
      rw [show kc (i+1) = (X i).toNat * (X i).toNat by
        have hh : X i^2 = (((X i).toNat * (X i).toNat : ℕ):ℤ) := by
          push_cast
          rw [hx, pow_two]
        simp only [kc, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hh,
          Int.toNat_natCast]]
      exact ⟨⟨_, rfl⟩, (Y i).toNat, by omega⟩

private theorem ta (n : ℕ) : 4*(A007655 (n+1):ℤ) = Y (2*n) := by
  unfold A007655 A007654
  rw [Nat.add_sub_cancel, nth_of_seq _ ka (by
    intro i j hij
    have h := inc (show 2*i < 2*j by omega)
    have := ka_eq i
    have := ka_eq j
    omega) pa]
  have h := pell (2*n)
  have hy := yfour n
  have hn := (pos (2*n)).2
  have hx := ka_eq n
  let a := (Y (2*n)/4).toNat
  have ha : Y (2*n) = 4*(a:ℤ) := by dsimp [a]; omega
  have hz : (ka n : ℤ)*((ka n : ℤ)+1) = 12*((a:ℤ)*a) := by
    rw [← hx, ha] at h
    nlinarith
  have ht : ka n*(ka n+1) = 12*(a*a) := by exact_mod_cast hz
  rw [ht, show 12*(a*a)/12 = a*a by omega, Nat.sqrt_eq]
  exact ha.symm

private theorem tb (n : ℕ) : 3*(A046184 (n+1):ℤ)-1 = X (2*n+1) := by
  unfold A046184
  rw [Nat.add_sub_cancel, nth_of_seq _ kb (by
    intro i j hij
    have h := inc (show 2*i+1 < 2*j+1 by omega)
    have := kb_eq i
    have := kb_eq j
    omega) pb]
  exact kb_eq n

private theorem tc (n : ℕ) : (A055793 (n+2):ℤ) = X n ^ 2 := by
  unfold A055793
  rw [show n+2-1 = n+1 by omega, nth_of_seq _ kc (by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => decide
    | succ i =>
      have h : X i < X (i+1) := inc (Nat.lt_succ_self i)
      have hp := pos i
      have hq := pos (i+1)
      have he : X i^2 < X (i+1)^2 := by
        nlinarith [mul_pos (show 0 < X (i+1)-X i by omega)
          (show 0 < X (i+1)+X i by omega)]
      have hn := sq_nonneg (X i)
      change kc (i+1) < kc (i+1+1)
      simp [kc]
      omega) pc]
  simp [kc, Int.toNat_of_nonneg (sq_nonneg (X n))]

private theorem cheb (n : ℕ) : ((Polynomial.Chebyshev.T ℤ (n:ℤ)).eval 7) = X (2*n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [X, P]
  | one => norm_num [X, P]
  | more n h0 h1 =>
    push_cast at h1 ⊢
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have h := xs (2*n)
    have h' := ys (2*n)
    have h₂ := xs (2*n+1)
    have h₃ := ys (2*n+1)
    have h₄ := xs (2*n+2)
    have h₅ := ys (2*n+2)
    have h₆ := xs (2*n+3)
    rw [h0, h1, show 2*(n+1) = 2*n+2 by omega, show 2*(n+2) = 2*n+4 by omega]
    linarith

private theorem td (n : ℕ) : 6*A098301 n = X (2*n)-1 := by
  unfold A098301
  rw [cheb]
  have h := (addP n n).1
  rw [← two_mul] at h
  have hp := pell n
  have h' : X (2*n) - 1 = 6*Y n^2 := by nlinarith
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a007655_c2.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
  have h := ta (i+1)
  have hb := tb i
  have hb' := tb (i+1)
  have hc := tc (i+1)
  have hd := td (i+1)
  have hd' := td (2*(i+1))
  have ha := (addP (i+1) (i+1)).1
  have hp := pell (i+1)
  rw [← two_mul] at ha
  have he : 2*X (2*(i+1))-3*Y (2*(i+1)) = X (2*i+1) := by
    have hx := xs (2*i+1)
    have hy := ys (2*i+1)
    rw [show 2*(i+1) = (2*i+1)+1 by omega]
    linarith
  have hf := xs (2*(i+1))
  have hg := pell (2*(i+1))
  have hh := (addP (2*(i+1)) (2*(i+1))).1
  rw [← two_mul] at hh
  simp only [← h] at hg hh
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
