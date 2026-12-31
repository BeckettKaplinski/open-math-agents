import OMAStatements.S_tcs500_6547_collision_resistant_hashing_from_one_way

-- Reduction tcs500-6547-collision-resistant-hashing-from-one-way.R1 of Collision-resistant hashing from one-way functions
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tcs500_6547_collision_resistant_hashing_from_one_way_R1

open OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way
open Finset
open scoped Classical BigOperators

-- Only one bit of compression and one good width per polynomial interval.
-- That width may depend on the deterministic test and its advice bound.
-- The required fraction of keys missed is only 1/t.
def H1 : Prop :=
  (∃ f, oneWayMap f) →
  ∃ (K : Draw ℕ Bits) (F : Bits → Bits), fast K ones id ∧ feasible F ∧
    (∀ (m : ℕ) (k x : Bits), x.length = m+1 → (F (pack [ones m, k, x])).length = m) ∧
    ∀ P : Bits → Bits, feasible P → ∀ d : ℕ, ∃ N : ℕ, ∀ t ≥ N,
      ∃ m, t ≤ m ∧ m ≤ t*t ∧
      ∀ a : Bits, a.length ≤ (t+1)^d →
      (𝔼 r : Block (coins K ones m),
        let k := K.apply m (List.ofFn r)
        if ∃ x y : Bits, P (pack [ones m,k,a]) = pack [x,y] ∧
          x ≠ y ∧ x.length = m+1 ∧ y.length = m+1 ∧
            F (pack [ones m,k,x]) = F (pack [ones m,k,y])
        then (1:ℚ) else 0) ≤ 1 - 1 / (t:ℚ)

-- Sample the whole array using independent tapes, with unused bits allowed.
-- The equivalence isolates any row. Replacing just one tape in that row
-- changes only the corresponding framed key between fixed outer words.
def H2 : Prop :=
  ∀ K : Draw ℕ Bits, fast K ones id →
    ∃ G : Draw ℕ Bits, fast G ones id ∧ ∃ c : ℕ, ∀ n : ℕ,
      let t := n.sqrt.sqrt.sqrt
      let q := t*t
      let W := Block (coins G ones n)
      let key := fun r : W => G.apply n (List.ofFn r)
      ∃ R : W → Fin q → Fin q → Bits,
        (∀ r, key r = (List.ofFn fun i => pack (List.ofFn (R r i))).flatten) ∧
        ∀ i : Fin q,
          let m := i.val+1
          let X := Block (coins K ones m)
          let K₀ := fun x : X => K.apply m (List.ofFn x)
          ∃ b : ℕ, ∃ e : W ≃ Block b × (Fin q → X),
          ∀ a v j, R (e.symm (a,v)) i j = K₀ (v j) ∧
          ∃ u w : Bits, ∀ x : X,
            u.length + (K₀ x).length + w.length ≤ budget c c n ∧
            key (e.symm (a,Function.update v j x)) = u ++ pack [K₀ x] ++ w

-- Evaluation on the array is a bounded loop of fixed-width state updates.
-- The computation is required only for well-formed inputs.
def H3 : Prop :=
  ∀ F : Bits → Bits, feasible F →
    (∀ (m : ℕ) (k x : Bits), x.length = m+1 → (F (pack [ones m,k,x])).length = m) →
    ∃ D : Bits → Bits, feasible D ∧ ∀ n : ℕ,
      let t := n.sqrt.sqrt.sqrt
      let q := t*t
      ∀ (R : Fin q → Fin q → Bits) (x : Bits), x.length = 2*n →
        let k := (List.ofFn fun i => pack (List.ofFn (R i))).flatten
        let out := (List.ofFn fun i : Fin q =>
          let m := i.val+1
          (List.ofFn fun j : Fin q =>
            x.foldl (fun z b => F (pack [ones m, R i j, z ++ [b]])) (ones m)).flatten).flatten
        D (pack [ones n,k,x]) = out ++ ones (n - out.length)

-- The last machine closure property concerns lists of intermediate words.
-- Advice describes fixed contexts and a padded tape. A second advice word
-- bundles a finite collection of such descriptions for a polynomial scan.
-- No distributional bound is assumed here.
def H4 : Prop :=
  ∀ F : Bits → Bits, feasible F →
    (∀ (m : ℕ) (k x : Bits), x.length = m+1 → (F (pack [ones m,k,x])).length = m) →
    ∀ s : Draw Bits (Bits × Bits), fast s id (fun z => pack [z.1,z.2]) →
    ∀ h, bounded h → ∀ c : ℕ,
    ∃ (T : ℕ → Bits → Bits → List Bits) (P : Bits → Bits), feasible P ∧
    (∀ d : ℕ, ∃ e : ℕ, ∀ t m : ℕ, 1 ≤ t → t ≤ m → m ≤ t*t →
      ∀ A : Finset Bits, A.card ≤ (t+1)^d → (∀ a ∈ A, a.length ≤ (t+1)^d) →
      ∃ p : Bits, p.length ≤ (t+1)^e ∧ ∀ k : Bits,
        let U := fun x : Bits => x.length = m+1 ∧ ∃ a ∈ A, x ∈ T m k a
        let f := fun x => F (pack [ones m,k,x])
        (∃ x y, U x ∧ U y ∧ x ≠ y ∧ f x = f y) →
          ∃ x y : Bits, P (pack [ones m,k,p]) = pack [x,y] ∧
            x ≠ y ∧ x.length = m+1 ∧ y.length = m+1 ∧ f x = f y) ∧
    ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n →
      let t := n.sqrt.sqrt.sqrt
      ∀ m : ℕ, t ≤ m → m ≤ t*t →
      ∃ L : ℕ, ∀ (r : Block L) (u w : Bits),
      ∃ a : Bits, a.length ≤ (t+1)^d ∧
        ∀ k : Bits, u.length + k.length + w.length ≤ budget c c n →
          let z := pack [ones n,u ++ pack [k] ++ w,h n]
          let b := coins s id z
          let y := s.apply z ((List.ofFn r).take b)
          let tr := fun x : Bits => List.zipWith (fun v e => v ++ [e])
            (x.scanl (fun v e => F (pack [ones m,k,v ++ [e]])) (ones m)) x
          b ≤ L ∧ T m k a = tr y.1 ++ tr y.2

variable {X J : Type} [Fintype X] [Nonempty X] {m : ℕ}

-- Finite uniform means. Refreshing one coordinate preserves the mean
-- by the involution which exchanges that coordinate with a fresh sample.
lemma mu_mono {f g : X → ℚ} (h : ∀ x, f x ≤ g x) : Finset.expect univ f ≤ Finset.expect univ g := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma mu_const (c : ℚ) : Finset.expect univ (fun _ : X => c) = c := by
  simp only [Fintype.expect_eq_sum_div_card, sum_const, card_univ, nsmul_eq_mul]
  have h : (Fintype.card X : ℚ) ≠ 0 := by positivity
  field_simp

omit [Nonempty X] in
lemma mu_add (f g : X → ℚ) :
    Finset.expect univ (fun x => f x + g x) = Finset.expect univ f + Finset.expect univ g := by
  simp only [Fintype.expect_eq_sum_div_card, sum_add_distrib, add_div]

omit [Nonempty X] in
lemma mu_sum (f : Fin m → X → ℚ) :
    Finset.expect univ (fun x => ∑ i, f i x) = ∑ i, Finset.expect univ (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_comm]

omit [Nonempty X] in
lemma mu_pow (f : X → ℚ) :
    Finset.expect univ (fun v : Fin m → X => ∏ i, f (v i)) = (Finset.expect univ f)^m := by
  have h := Finset.prod_univ_sum (κ := fun _ : Fin m => X)
    (fun _ => univ) (fun _ x => f x)
  rw [Fintype.piFinset_univ] at h
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  simp only [Fintype.expect_eq_sum_div_card, ← h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]

lemma mu_refresh (i : Fin m) (f : (Fin m → X) → ℚ) :
    Finset.expect univ f = Finset.expect univ (fun v => Finset.expect univ (fun x => f (Function.update v i x))) := by
  let sw : ((Fin m → X) × X) → ((Fin m → X) × X) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Involutive sw := by
    rintro ⟨v, x⟩
    simp [sw]
  have he := (Equiv.ofBijective sw hi.bijective).sum_comp
    (fun p => f p.1)
  change (∑ p : (Fin m → X) × X, f (Function.update p.1 i p.2)) =
    ∑ p : (Fin m → X) × X, f p.1 at he
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, he, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have h : (Fintype.card X : ℚ) ≠ 0 := by positivity
  field_simp

lemma small_cover (S : J → X → Prop) [∀ j x, Decidable (S j x)] {L : ℕ} (hL : 0 < L) :
    ∃ T : Finset J, T.card ≤ L ∧
      ∀ j, Finset.expect univ (fun x => if S j x ∧ ¬(∃ w ∈ T, S w x) then (1:ℚ) else 0) ≤ 1 / (L : ℚ) := by
  by_contra! bad
  have grow (k : ℕ) (hk : k ≤ L) :
      ∃ T : Finset J, T.card ≤ k ∧ (k : ℚ) * (1 / (L : ℚ)) ≤
        Finset.expect univ (fun x => (if ∃ w ∈ T, S w x then (1:ℚ) else 0)) := by
    induction k with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      simp [Finset.expect_eq_sum_div_card]
    | succ k ih =>
      obtain ⟨T,hT,hp⟩ := ih (by omega)
      obtain ⟨j,hj⟩ := bad T (by omega)
      refine ⟨insert j T, (card_insert_le j T).trans (by omega), ?_⟩
      have eq : (fun x => (if ∃ w ∈ insert j T, S w x then (1:ℚ) else 0)) =
          (fun x => (if ∃ w ∈ T, S w x then (1:ℚ) else 0) + if S j x ∧ ¬(∃ w ∈ T, S w x) then (1:ℚ) else 0) := by
        funext x
        by_cases a : S j x <;> by_cases b : (∃ w ∈ T, S w x) <;> simp [a, b]
      rw [eq, mu_add, Nat.cast_succ]
      simp only [not_exists, not_and]
      linarith
  obtain ⟨T, ht, h⟩ := grow L le_rfl
  obtain ⟨j,hj⟩ := bad T ht
  have bound : Finset.expect univ (fun x => (if ∃ w ∈ T, S w x then (1:ℚ) else 0)) +
      Finset.expect univ (fun x => if S j x ∧ ¬(∃ w ∈ T, S w x) then (1:ℚ) else 0) ≤ 1 := by
    rw [← mu_add, ← mu_const (X := X) 1]
    apply mu_mono
    intro x
    by_cases b : (∃ w ∈ T, S w x)
    · simp [b]
    · simp [b]
      split <;> norm_num
  have hl : (L : ℚ) > 0 := by positivity
  rw [mul_one_div, div_self hl.ne'] at h
  simp only [not_exists, not_and] at bound
  linarith [one_div_pos.mpr hl]

-- Cover every section up to mass 1/L. The main rectangle has mass at
-- most p^m. No independence is assumed between the success events.
lemma product_bound (S : J → X → Prop) [∀ j x, Decidable (S j x)] (E : (Fin m → X) → Prop) [∀ v, Decidable (E v)]
    {L : ℕ} {p : ℚ} (hL : 0 < L)
    (weak : ∀ T : Finset J, T.card ≤ L →
      (𝔼 x, if ∃ w ∈ T, S w x then (1:ℚ) else 0) ≤ p)
    (sections : ∀ (v : Fin m → X) (i : Fin m), ∃ j, ∀ x, E (Function.update v i x) → S j x) :
    (𝔼 v, if E v then (1:ℚ) else 0) ≤ p^m + (m:ℚ) / L := by
  obtain ⟨T, ht, cover⟩ := small_cover S hL
  let U (x : X) := ∃ w ∈ T, S w x
  let u (x : X) : ℚ := if U x then 1 else 0
  let leak (i : Fin m) (v : Fin m → X) : ℚ := if E v ∧ ¬ U (v i) then 1 else 0
  have hn (x) : 0 ≤ u x := by unfold u; split <;> norm_num
  have hm : 0 ≤ 𝔼 x, u x := (mu_const (X := X) 0).symm.le.trans (mu_mono hn)
  have hleak (i : Fin m) : (𝔼 v, leak i v) ≤ 1 / (L:ℚ) := by
    rw [mu_refresh i, ← mu_const (X := Fin m → X) (1 / (L:ℚ))]
    apply mu_mono
    intro v
    obtain ⟨j,hj⟩ := sections v i
    refine le_trans (mu_mono ?_) (cover j)
    intro x
    change leak i (Function.update v i x) ≤ if S j x ∧ ¬ U x then (1:ℚ) else 0
    unfold leak
    rw [Function.update_self]
    split
    · rename_i h
      rw [if_pos ⟨hj x h.1, h.2⟩]
    · split <;> norm_num
  have point (v : Fin m → X) :
      (if E v then (1:ℚ) else 0) ≤ (∏ i, u (v i)) + ∑ i, leak i v := by
    have hl (i : Fin m) (_ : i ∈ univ) : 0 ≤ leak i v := by unfold leak; split <;> norm_num
    have hp := prod_nonneg (s := univ) (fun i _ => hn (v i))
    split
    · rename_i hv
      by_cases h : ∀ i, U (v i)
      · simpa [u, h] using (add_le_add_right (sum_nonneg hl) (1:ℚ))
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have h1 : leak i v = 1 := if_pos ⟨hv,hi⟩
        exact h1.symm.le.trans ((single_le_sum hl (mem_univ i)).trans (le_add_of_nonneg_left hp))
    · exact add_nonneg hp (sum_nonneg hl)
  refine (mu_mono point).trans ?_
  rw [mu_add, mu_pow, mu_sum leak]
  refine add_le_add (pow_le_pow_left₀ hm (weak T ht) m) ?_
  simpa [div_eq_mul_inv] using (sum_le_sum (s := univ) (fun i _ => hleak i))

-- Identify the recursive average with a finite cube mean. Taking a
-- prefix of a longer tape permits a common tape length for different keys.
omit [Nonempty X] in
lemma mu_prod {Y : Type} [Fintype Y] (f : X × Y → ℚ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma cube (b : ℕ) (f : Bits → ℚ) :
    average b f = 𝔼 x : Block b, f (List.ofFn x) := by
  induction b generalizing f with
  | zero =>
    simp [average, Block]
  | succ b ih =>
    have he := Fintype.expect_equiv (Fin.consEquiv (n := b) (fun _ => Bool))
      (fun p => f (p.1 :: List.ofFn p.2)) (fun x => f (List.ofFn x))
      (by intro p; simp [List.ofFn_succ])
    rw [average, ih, ih, ← he, mu_prod]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool,
      Nat.cast_ofNat]
    ring

lemma avg_take {a b : ℕ} (hab : a ≤ b) (f : Bits → ℚ) :
    average a f = average b (fun r => f (r.take a)) := by
  induction a generalizing b f with
  | zero =>
    rw [average, cube]
    simp only [List.take_zero, mu_const]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [average, average, ih (Nat.le_of_succ_le_succ hab), ih (Nat.le_of_succ_le_succ hab)]
      simp

lemma fixed_column_width {q : ℕ} (v w : Fin q → Bits) (l : Fin q → ℕ)
    (hv : ∀ i, (v i).length = l i) (hw : ∀ i, (w i).length = l i)
    (he : (List.ofFn v).flatten = (List.ofFn w).flatten) : v = w := by
  induction q with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ q ih =>
    simp only [List.ofFn_succ, List.flatten_cons] at he
    obtain ⟨a,b⟩ := List.append_inj he ((hv 0).trans (hw 0).symm)
    have tail := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => l i.succ)
      (fun i => hv i.succ) (fun i => hw i.succ) b
    funext i
    refine Fin.cases a (fun j => ?_) i
    exact congrFun tail j

lemma width_sum {q : ℕ} (v : Fin q → Bits) (l : Fin q → ℕ)
    (hv : ∀ i, (v i).length = l i) :
    (List.ofFn v).flatten.length = ∑ i, l i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hv, Fin.sum_univ_succ]
    exact congrArg (l 0 + ·) (ih (fun i => v i.succ) (fun i => l i.succ) (fun i => hv i.succ))

lemma mean_le {p : ℚ} {g : X → ℚ} (h : ∀ x, g x ≤ p) :
    (𝔼 x, g x) ≤ p := (mu_mono (g := fun _ => p) h).trans (mu_const p).le

omit [Nonempty X] in
lemma mean_swap {Y : Type} [Fintype Y] (f : X → Y → ℚ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 y, 𝔼 x, f x y := by
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_comm]
  ring

lemma random_product_bound {W Y : Type} [Fintype W] [Fintype Y] [Nonempty Y]
    (e : W ≃ Y × (Fin m → X)) (hm : 0 < m)
    (S : J → X → Prop) [∀ j x, Decidable (S j x)] (c : W → ℕ) (A : W → Bits → Prop) [∀ w b, Decidable (A w b)]
    {L B : ℕ} {p : ℚ} (hL : 0 < L)
    (weak : ∀ T : Finset J, T.card ≤ L →
      (𝔼 x, if ∃ w ∈ T, S w x then (1:ℚ) else 0) ≤ p)
    (sections : ∀ (y : Y) (r : Block B) (v : Fin m → X) (i : Fin m),
      ∃ j, ∀ x, let w := e.symm (y, Function.update v i x)
                c w ≤ B ∧ (A w ((List.ofFn r).take (c w)) → S j x)) :
    (𝔼 w, average (c w) (fun b => if A w b then (1:ℚ) else 0)) ≤
      p^m + (m:ℚ) / L := by
  let f (w : W) := average (c w) (fun b => if A w b then (1:ℚ) else 0)
  have he := Fintype.expect_equiv e f (fun z => f (e.symm z)) (by simp)
  rw [he, mu_prod]
  apply mean_le
  intro y
  let E (r : Block B) (v : Fin m → X) :=
    A (e.symm (y,v)) ((List.ofFn r).take (c (e.symm (y,v))))
  have aux (v : Fin m → X) :
      f (e.symm (y,v)) = 𝔼 r : Block B, if E r v then (1:ℚ) else 0 := by
    let i : Fin m := ⟨0,hm⟩
    obtain ⟨_,h⟩ := sections y (fun _ => false) v i
    have hle : c (e.symm (y,v)) ≤ B := by simpa using (h (v i)).1
    unfold f
    rw [avg_take hle, cube]
  simp_rw [aux]
  rw [mean_swap]
  apply mean_le
  intro r
  refine product_bound S (E r) hL weak ?_
  intro v i
  obtain ⟨j,hj⟩ := sections y r v i
  exact ⟨j, fun x => (hj x).2⟩

-- Equal terminal states for distinct streams of the same length force
-- distinct recorded inputs with equal output at some update.
lemma trace_pair {m : ℕ} (D : Bits → Bits)
    (hd : ∀ x, x.length = m+1 → (D x).length = m)
    (x y a b : Bits) (ha : a.length = m) (hb : b.length = m)
    (hl : x.length = y.length)
    (he : x.foldl (fun s c => D (s ++ [c])) a = y.foldl (fun s c => D (s ++ [c])) b)
    (hn : a ≠ b ∨ x ≠ y) :
    let tr := fun (z w : Bits) => List.zipWith (fun s c => s ++ [c])
      (w.scanl (fun s c => D (s ++ [c])) z) w
    ∃ u ∈ tr a x ++ tr b y, ∃ v ∈ tr a x ++ tr b y,
      u ≠ v ∧ u.length = m+1 ∧ v.length = m+1 ∧ D u = D v := by
  induction x generalizing y a b with
  | nil =>
    cases y
    · simp at he
      simp [he] at hn
    · simp at hl
  | cons c x ih =>
    cases y with
    | nil => simp at hl
    | cons d y =>
      have l : (a ++ [c]).length = m + 1 := by simp [ha]
      have r : (b ++ [d]).length = m + 1 := by simp [hb]
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.foldl_cons] at he
      dsimp only
      simp only [List.scanl_cons, List.zipWith_cons_cons]
      by_cases h : D (a ++ [c]) ≠ D (b ++ [d]) ∨ x ≠ y
      · obtain ⟨u,hu,v,hv,g⟩ := ih y _ _ (hd _ l) (hd _ r) hl he h
        refine ⟨u, ?_, v, ?_, g⟩
        · simp only [List.mem_append, List.mem_cons] at *
          tauto
        · simp only [List.mem_append, List.mem_cons] at *
          tauto
      · push Not at h
        refine ⟨a ++ [c], by simp, b ++ [d], by simp, ?_, l, r, h.1⟩
        intro eq
        obtain ⟨e1,e2⟩ := List.append_inj eq (ha.trans hb.symm)
        simp only [List.cons.injEq, and_true] at e2
        simp [e1, e2, h.2] at hn

lemma iter_length {m : ℕ} (D : Bits → Bits)
    (hd : ∀ x, x.length = m + 1 → (D x).length = m)
    (x a : Bits) (ha : a.length = m) :
    (x.foldl (fun s c => D (s ++ [c])) a).length = m := by
  induction x generalizing a with
  | nil => exact ha
  | cons c x ih =>
    rw [List.foldl_cons]
    exact ih _ (hd _ (by simp [ha]))

lemma root_iff (a n : ℕ) : a ≤ n.sqrt.sqrt.sqrt ↔ a^8 ≤ n := by
  simp only [Nat.le_sqrt]
  rw [show a*a*(a*a)*(a*a*(a*a)) = a^8 by ring]

lemma root_size (n : ℕ) : n < (n.sqrt.sqrt.sqrt + 1)^8 := by
  rw [← not_le, ← root_iff]
  omega

lemma power_bound {t : ℕ} (ht : 1 ≤ t) :
    (1 - 1 / (t : ℚ)) ^ (t*t) ≤ 1 / 2 ^ t := by
  have h : 1 ≤ (t : ℚ) := by exact_mod_cast ht
  have hp : 0 < (t : ℚ) := by linarith
  have hm : 0 ≤ 1 - 1 / (t : ℚ) :=
    sub_nonneg.mpr ((div_le_one hp).mpr h)
  have hb : (2:ℚ) ≤ (1 + 1 / (t:ℚ))^t := by
    have a := one_add_mul_le_pow (show (-2:ℚ) ≤ 1 / t by linarith [one_div_pos.mpr hp]) t
    rw [mul_one_div, div_self hp.ne'] at a
    linarith
  have hc : (1 - 1 / (t:ℚ))^t ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2)]
    refine le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hm t)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1 / (t:ℚ))])
  rw [pow_mul, show (1:ℚ) / 2^t = (1 / 2 : ℚ)^t by rw [div_pow, one_pow]]
  exact pow_le_pow_left₀ (pow_nonneg hm t) hc t

-- Equality survives removing the padding and separating both levels
-- of fixed-width concatenation.
lemma grid {q n : ℕ} (hq : q*q*q ≤ n)
    (D : Fin q → Fin q → Bits → Bits)
    (hd : ∀ i j (x : Bits), x.length = i.val+1+1 → (D i j x).length = i.val+1)
    (f : Bits → Bits)
    (hf : ∀ x : Bits, x.length = 2*n →
      let out := (List.ofFn fun i : Fin q =>
        (List.ofFn fun j : Fin q =>
          x.foldl (fun z b => D i j (z ++ [b])) (ones (i.val+1))).flatten).flatten
      f x = out ++ ones (n - out.length)) :
    (∀ x : Bits, x.length = 2*n → (f x).length = n) ∧
    (∀ x y : Bits, x.length = 2*n → y.length = 2*n → f x = f y →
      ∀ i j, x.foldl (fun z b => D i j (z ++ [b])) (ones (i.val+1)) =
        y.foldl (fun z b => D i j (z ++ [b])) (ones (i.val+1))) := by
  let C (x : Bits) (i j : Fin q) := x.foldl (fun z b => D i j (z ++ [b])) (ones (i.val+1))
  let row (x : Bits) (i : Fin q) := (List.ofFn (C x i)).flatten
  let out (x : Bits) := (List.ofFn (row x)).flatten
  let l (i : Fin q) := q*(i.val+1)
  have hc (x : Bits) (i j : Fin q) : (C x i j).length = i.val+1 :=
    iter_length (D i j) (hd i j) x _ (by simp [ones])
  have hr (x : Bits) (i : Fin q) : (row x i).length = l i := by
    unfold row
    rw [width_sum (C x i) (fun _ => i.val+1) (hc x i)]
    simp [l]
  have ho (x) : (out x).length = ∑ i, l i := width_sum (row x) l (hr x)
  have hle : (∑ i, l i) ≤ n := by
    calc
      _ ≤ ∑ _i : Fin q, q*q := sum_le_sum fun i _ => Nat.mul_le_mul_left q i.isLt
      _ = q*q*q := by simp [mul_assoc]
      _ ≤ n := hq
  constructor
  · intro x hx
    rw [hf x hx]
    change (out x ++ ones (n - (out x).length)).length = n
    rw [List.length_append, ones, List.length_replicate, ho]
    omega
  · intro x y hx hy e i j
    rw [hf x hx, hf y hy] at e
    have ho' : out x = out y := List.append_inj_left e ((ho x).trans (ho y).symm)
    have hr' := congrFun (fixed_column_width (row x) (row y) l (hr x) (hr y) ho') i
    exact congrFun (fixed_column_width (C x i) (C y i) (fun _ => i.val+1)
      (hc x i) (hc y i) hr') j

lemma grid_bound (n : ℕ) :
    let t := n.sqrt.sqrt.sqrt
    let q := t*t
    q*q*q ≤ n := by
  let t := n.sqrt.sqrt.sqrt
  have ht : t^8 ≤ n := (root_iff t n).mp le_rfl
  change t*t*(t*t)*(t*t) ≤ n
  by_cases h : t = 0
  · simp [h]
  · rw [show t*t*(t*t)*(t*t) = t^6 by ring]
    exact (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 6 ≤ 8)).trans ht

-- The number of columns is t^2. The choice of cover size absorbs
-- the polynomial loss while t grows as the eighth root of n.
lemma decay (d : ℕ) :
    ∃ B : ℕ, ∀ n ≥ B,
      let t := n.sqrt.sqrt.sqrt
      (1 - 1 / (t:ℚ))^(t*t) + ((t*t : ℕ):ℚ) / ((t+1 : ℕ)^(8*d+4) : ℕ) ≤
        1 / (n:ℚ)^d := by
  have cv := tendsto_pow_const_div_const_pow_of_one_lt (8*d) (by norm_num : (1:ℝ) < 2)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1
    (cv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  refine ⟨(M+1)^8, ?_⟩
  intro n hn
  let t := n.sqrt.sqrt.sqrt
  have ht : M+1 ≤ t := (root_iff _ _).mpr hn
  have ht1 : 1 ≤ t := by omega
  have hn1 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hu : n^d ≤ (t+1)^(8*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (root_size n).le d
  have hv : 2*n^d ≤ 2^t := by
    have e : ((t+1:ℕ):ℝ)^(8*d) / 2^(t+1) < 1/4 := hM (t+1) (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), pow_succ] at e
    have h : (2:ℝ) * ((t+1:ℕ):ℝ)^(8*d) ≤ 2^t := by linarith
    exact (Nat.mul_le_mul_left _ hu).trans (by exact_mod_cast h)
  have hw : t*t*(2*n^d) ≤ (t+1)^(8*d+4) := by
    rw [pow_add, show t*t*(2*n^d) = n^d*(t*t*2) by ring]
    refine Nat.mul_le_mul hu ?_
    calc
      t*t*2 ≤ (t+1)^2 * (t+1)^2 := by
        apply Nat.mul_le_mul <;> nlinarith
      _ = (t+1)^4 := by ring
  have a : (1 - 1 / (t:ℚ))^(t*t) ≤ 1 / (2 * (n:ℚ)^d) :=
    (power_bound ht1).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hv))
  have b : ((t*t : ℕ):ℚ) / ((t+1 : ℕ)^(8*d+4) : ℕ) ≤ 1 / (2 * (n:ℚ)^d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hw
  exact (add_le_add a b).trans (by ring_nf; exact le_rfl)

-- Independent concatenation follows the amplification principle of
-- Canetti, Rivest, Sudan, Trevisan, Vadhan and Wee, CRYPTO 2007.
-- Include all widths up to t^2 so the sampler need never determine
-- which width works for the test and the desired error exponent.
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way.main := by
  intro h1 h2 h3 h4 ow
  obtain ⟨K,F,hK,hF,hstep,secure⟩ := h1 ow
  obtain ⟨G,hG,c,hrows⟩ := h2 K hK
  obtain ⟨D,hD,evalD⟩ := h3 F hF hstep
  let digest (n : ℕ) (k x : Bits) := D (pack [ones n,k,x])
  have hg := fun (n : ℕ) (k : Bits) (R : Fin (n.sqrt.sqrt.sqrt*n.sqrt.sqrt.sqrt) →
      Fin (n.sqrt.sqrt.sqrt*n.sqrt.sqrt.sqrt) → Bits)
      (hr : k = (List.ofFn fun i => pack (List.ofFn (R i))).flatten) =>
    grid (grid_bound n) (fun i j x => F (pack [ones (i.val+1),R i j,x]))
      (fun i j => hstep _ (R i j)) (digest n k) (by rw [hr]; exact evalD n R)
  refine ⟨G,digest,hG,⟨D,hD,fun _ _ _ => rfl⟩,?_,?_⟩
  · intro n _ r x
    obtain ⟨R,hr,_⟩ := hrows n
    exact (hg n _ (R r) (hr r)).1 _ (List.length_ofFn)
  intro s hs h hh
  obtain ⟨T,hPgm,hP,selectPair,dP,compile⟩ := h4 F hF hstep s hs h hh c
  intro d _
  let dL := 8*d+4
  let dA := max dP dL
  obtain ⟨dOut,hOut⟩ := selectPair dA
  obtain ⟨N,hw⟩ := secure hPgm hP dOut
  obtain ⟨B,hB⟩ := decay d
  refine ⟨max B ((N+1)^8),?_⟩
  intro n hn
  obtain ⟨hnB,hnN⟩ := max_le_iff.mp hn
  let t := n.sqrt.sqrt.sqrt
  let q := t*t
  have ht : N+1 ≤ t := (root_iff _ _).mpr hnN
  have hq : 0 < q := Nat.mul_pos (by omega) (by omega)
  obtain ⟨m,hm,hm',weak⟩ := hw t (by omega)
  let i : Fin q := ⟨m-1, by unfold q; omega⟩
  have hi : i.val+1 = m := by dsimp [i]; omega
  rw [← hi] at hm hm' weak
  obtain ⟨L,hL⟩ := compile n (lt_of_lt_of_le (by positivity) hnN) (i.val+1) hm hm'
  obtain ⟨R,hr,proj⟩ := hrows n
  obtain ⟨b,e,he⟩ := proj i
  let W := Block (coins G ones n)
  let X₀ := Block (coins K ones (i.val+1))
  let K₀ (x : X₀) := K.apply (i.val+1) (List.ofFn x)
  let key (w : W) := G.apply n (List.ofFn w)
  let J₀ := {a : Bits // a.length ≤ (t+1)^dA}
  let S (a : J₀) (x : X₀) :=
    let l := T (i.val+1) (K₀ x) a.val
    ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧ u.length = i.val+1+1 ∧ v.length = i.val+1+1 ∧
        F (pack [ones (i.val+1),K₀ x,u]) = F (pack [ones (i.val+1),K₀ x,v])

  have weak' (T : Finset J₀) (hc : T.card ≤ (t+1)^dL) :
      (𝔼 x, if ∃ a ∈ T, S a x then (1:ℚ) else 0) ≤ 1 - 1 / (t:ℚ) := by
    have hl : (t+1)^dL ≤ (t+1)^dA := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    obtain ⟨p,hp,hpair⟩ := hOut t (i.val+1) (by omega) hm hm' (T.image Subtype.val) (card_image_le.trans (hc.trans hl))
      (by
        intro a ha
        obtain ⟨w,_,rfl⟩ := mem_image.mp ha
        exact w.property)
    refine le_trans (mu_mono ?_) (weak p hp)
    intro x
    dsimp only
    split
    · rename_i hit
      obtain ⟨a,ha,hs'⟩ := hit
      obtain ⟨u,hu,v,hv,hne,lu,lv,eq⟩ := hs'
      have hin := mem_image_of_mem (f := Subtype.val) ha
      have ok := hpair (K₀ x) ⟨u,v,⟨lu,a.val,hin,hu⟩,⟨lv,a.val,hin,hv⟩,hne,eq⟩
      rw [if_pos ok]
    · split <;> norm_num
  let z (w : W) := pack [ones n,key w,h n]
  let A (w : W) (r : Bits) :=
    let y := s.apply (z w) r
    y.1 ≠ y.2 ∧ y.1.length = 2*n ∧ y.2.length = 2*n ∧
      digest n (key w) y.1 = digest n (key w) y.2
  refine le_trans ?_ (hB n hnB)
  unfold OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way.expect
  dsimp only
  rw [cube]
  change (𝔼 w : W, average (coins s id (z w)) (fun r => if A w r then (1:ℚ) else 0)) ≤ _
  refine random_product_bound e hq S (fun w => coins s id (z w)) A (B := L)
    (L := (t+1)^dL) (by positivity) weak' ?_
  intro y r v j
  obtain ⟨u,w,ctx⟩ := (he y v j).2
  obtain ⟨a,ha,ha'⟩ := hL r u w
  have haA : a.length ≤ (t+1)^dA :=
    ha.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  refine ⟨⟨a,haA⟩,?_⟩
  intro x
  let arg := e.symm (y,Function.update v j x)
  have hkey : key arg = u ++ pack [K₀ x] ++ w := (ctx x).2
  have hcell : R arg i j = K₀ x := by
    have hp := (he y (Function.update v j x) j).1
    rw [Function.update_self] at hp
    exact hp
  have ref := ha' (K₀ x) (ctx x).1
  dsimp only at ref
  rw [← hkey] at ref
  refine ⟨ref.1, ?_⟩
  intro hA
  let Y := s.apply (z arg) ((List.ofFn r).take (coins s id (z arg)))
  obtain ⟨hne,hx,hy,eq⟩ := hA
  have heq := (hg n _ (R arg) (hr arg)).2 Y.1 Y.2 hx hy eq i j
  rw [hcell] at heq
  have loc := trace_pair (fun b => F (pack [ones (i.val+1),K₀ x,b]))
    (hstep _ _) Y.1 Y.2 (ones (i.val+1)) (ones (i.val+1))
    (by simp [ones]) (by simp [ones]) (hx.trans hy.symm) heq (Or.inr hne)
  dsimp only [S]
  rw [ref.2]
  exact loc

end OMA.R_tcs500_6547_collision_resistant_hashing_from_one_way_R1
