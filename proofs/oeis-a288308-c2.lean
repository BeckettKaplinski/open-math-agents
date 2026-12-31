import OMAStatements.S_oeis_a288308_c2

open OMA.S_oeis_a288308_c2 Filter

private def credit : ℕ → List Bool → Prop
  | _, [] => True
  | d, false :: xs => 0 < d ∧ credit (d - 1) xs
  | d, true :: xs => credit (d + 2) xs

private theorem preserve (xs : List Bool) (d e : ℕ) (h : credit d xs) (he : d ≤ e) :
    credit e (step xs) := by
  match xs with
  | [] => trivial
  | [false] => simp [credit, step] at *; omega
  | false :: true :: ys =>
    simp only [credit, step] at h ⊢
    refine ⟨by omega, by omega, preserve ys _ _ h.2 (by omega)⟩
  | false :: false :: ys =>
    simp only [credit, step] at h ⊢
    refine ⟨by omega, by omega, by omega, preserve ys _ _ h.2.2 (by omega)⟩
  | true :: ys =>
    simp only [credit, step] at h ⊢
    exact ⟨by omega, preserve ys _ _ h (by omega)⟩

private theorem shape (t : ℕ) :
    ∃ xs, word (t+1) = false :: false :: true :: xs ∧ credit 1 xs := by
  induction t with
  | zero => exact ⟨[false], rfl, by simp [credit]⟩
  | succ t ih =>
    obtain ⟨xs, hx, hc⟩ := ih
    rw [word, hx]
    refine ⟨false :: true :: true :: false :: step xs, rfl, ?_⟩
    exact ⟨by decide, by decide, preserve xs 1 3 hc (by decide)⟩

private theorem bounds (xs : List Bool) (d k p : ℕ) (h : credit d xs)
    (hp : locate xs k = some p) : k + 1 ≤ p ∧ p ≤ d + 3*k + 1 := by
  induction xs generalizing d k p with
  | nil => simp [locate] at hp
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [credit] at h
      simp [locate] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have := ih _ _ _ h.2 hq
      omega
    | true =>
      simp only [credit] at h
      cases k with
      | zero => simp [locate] at hp; omega
      | succ k =>
        simp [locate] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        have := ih _ _ _ h hq
        omega

private theorem extendOnes (xs : List Bool) :
    ∃ q : List Bool, xs.count true + 1 ≤ q.count true ∧
      ∀ ys, ∃ z, step (xs ++ true :: ys) = q ++ true :: z := by
  match xs with
  | [] => exact ⟨[true], by decide, fun ys => ⟨false :: step ys, rfl⟩⟩
  | [false] => exact ⟨[false,true], by decide, fun ys => ⟨false :: step ys, rfl⟩⟩
  | false :: false :: us =>
    obtain ⟨q, h, f⟩ := extendOnes us
    refine ⟨false :: false :: true :: false :: q, by simp_all; omega, ?_⟩
    intro ys
    obtain ⟨z,hz⟩ := f ys
    exact ⟨z, by simp [step, hz]⟩
  | false :: true :: us =>
    obtain ⟨q, h, f⟩ := extendOnes us
    refine ⟨false :: true :: true :: false :: q, by simp_all; omega, ?_⟩
    intro ys
    obtain ⟨z,hz⟩ := f ys
    exact ⟨z, by simp [step, hz]⟩
  | true :: us =>
    obtain ⟨q, h, f⟩ := extendOnes us
    refine ⟨true :: true :: false :: q, by simp_all; omega, ?_⟩
    intro ys
    obtain ⟨z,hz⟩ := f ys
    exact ⟨z, by simp [step, hz]⟩

private theorem stable (k : ℕ) :
    ∃ xs : List Bool, k ≤ xs.count true ∧
      ∀ t ≥ k + 1, ∃ ys, word t = xs ++ true :: ys := by
  induction k with
  | zero =>
    refine ⟨[false,false], Nat.zero_le _, ?_⟩
    rintro (_ | t) ht
    · omega
    obtain ⟨xs,hx,_⟩ := shape t
    exact ⟨xs,hx⟩
  | succ k ih =>
    obtain ⟨xs,hx,f⟩ := ih
    obtain ⟨q,hq,g⟩ := extendOnes xs
    refine ⟨q, by omega, ?_⟩
    rintro (_ | t) ht
    · omega
    obtain ⟨ys,hy⟩ := f t (by omega)
    rw [word, hy]
    exact g ys

private theorem inside (xs : List Bool) (k : ℕ) (h : k ≤ xs.count true) :
    ∃ p, ∀ ys, locate (xs ++ true :: ys) k = some p := by
  induction xs generalizing k with
  | nil =>
    simp at h
    subst k
    exact ⟨1, fun _ => rfl⟩
  | cons b xs ih =>
    cases b with
    | false =>
      simp at h
      obtain ⟨p,hp⟩ := ih k h
      exact ⟨p+1, fun ys => by simp [locate, hp]⟩
    | true =>
      cases k with
      | zero => exact ⟨1, fun _ => rfl⟩
      | succ k =>
        simp at h
        obtain ⟨p,hp⟩ := ih k h
        exact ⟨p+1, fun ys => by simp [locate, hp]⟩

private theorem existsPos (n : ℕ) : ∃ p, isPosition n p := by
  obtain ⟨xs,hx,f⟩ := stable (n-1)
  obtain ⟨p,hp⟩ := inside xs _ hx
  refine ⟨p, eventually_atTop.2 ⟨n-1+1, ?_⟩⟩
  intro t ht
  obtain ⟨ys,hy⟩ := f t ht
  rw [hy, hp]

theorem OMA.solution : type_of% @OMA.S_oeis_a288308_c2.main := by
  choose a ha using existsPos
  refine ⟨a, fun n _ => ha n, ?_, ?_⟩
  · obtain ⟨t,ht⟩ := eventually_atTop.1 (ha 1)
    obtain ⟨xs,hx,_⟩ := shape t
    have h := ht (t+1) (by omega)
    rw [hx] at h
    exact (Option.some.inj (show some 3 = some (a 1) from h)).symm
  · intro n hn
    obtain ⟨t,ht⟩ := eventually_atTop.1 (ha n)
    obtain ⟨xs,hx,hc⟩ := shape t
    have h := ht (t+1) (by omega)
    rw [hx, show n - 1 = (n - 2) + 1 by omega] at h
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    cases he : locate xs (n-2) with
    | none => simp [locate, he] at h
    | some p =>
      simp [locate, he] at h
      have hb := bounds xs 1 (n-2) p hc he
      have lo : (1 : ℝ) < (a n : ℝ) / n := by
        rw [lt_div_iff₀ hn', one_mul]
        exact_mod_cast (show n < a n by omega)
      have hi : (a n : ℝ) / n < 3 := by
        rw [div_lt_iff₀ hn']
        exact_mod_cast (show a n < 3 * n by omega)
      constructor <;> linarith
