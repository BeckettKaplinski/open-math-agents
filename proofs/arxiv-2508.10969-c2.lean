import OMAStatements.S_arxiv_2508_10969_c2

namespace PD

structure Rw (t q : ℕ) (N M : ℕ → ℕ) (d In Out : ℕ → Prop) : Prop where
  cnt0 : ∀ w, t ≤ w → w < t + q → ¬ d w → M w = N w
  cnt1 : ∀ w, t ≤ w → w < t + q → d w → M w + 1 = N w
  t1 : ∀ w, t ≤ w → w + 1 < t + q → In (w + 1) → d (w + 1)
  t2 : ∀ w, t ≤ w → w + 1 < t + q → d w → N (w + 1) = N w + 1 → d (w + 1)
  t3 : ∀ w, t ≤ w → w + 1 < t + q → d w → ¬ Out (w + 1) → d (w + 1)
  t4 : ∀ w, t ≤ w → w + 1 < t + q → d (w + 1) → In (w + 1) ∨ d w
  inm : ∀ w, t ≤ w → w + 1 < t + q → In (w + 1) → N (w + 1) = N w + 1
  outd : ∀ w, t ≤ w → w + 1 < t + q → Out (w + 1) → d w
  mon : ∀ w, N (w + 1) = N w ∨ N (w + 1) = N w + 1
  fin : d (t + q - 1) → ∀ w, ¬ Out w

variable {t q : ℕ} {N M N' M' H K : ℕ → ℕ} {d d' e In Out G : ℕ → Prop}

/-- after the dots of the two tableaux disagree in a row, they agree again at an `In` -/
lemma resync (h : Rw t q N M d In Out) (h' : Rw t q N' M' d' In Out) (u : ℕ) (hu : t ≤ u)
    (hq : u < t + q) (h1 : d u) (h2 : ¬ d' u) (h3 : ¬ d (t + q - 1)) :
    ∃ x, u ≤ x ∧ x + 1 < t + q ∧ (∀ w, u ≤ w → w ≤ x → d w ∧ ¬ d' w) ∧ In (x + 1) ∧
      d (x + 1) ∧ d' (x + 1) ∧ ∀ w, u ≤ w → w < x → ¬ In (w + 1) := by
  classical
  by_contra hc
  push Not at hc
  have key : ∀ n, u + n < t + q → ∀ w, u ≤ w → w ≤ u + n → d w ∧ ¬ d' w := by
    intro n
    induction n with
    | zero => intro _ w a b; obtain rfl : w = u := by omega
              exact ⟨h1, h2⟩
    | succ n ih =>
      intro hn w a b
      have ih := ih (by omega)
      rcases Nat.lt_or_ge w (u + n + 1) with hw | hw
      · exact ih w a (by omega)
      · obtain rfl : w = u + n + 1 := by omega
        obtain ⟨p1, p2⟩ := ih (u + n) (by omega) le_rfl
        have o : ¬ Out (u + n + 1) := fun o => p2 (h'.outd _ (by omega) (by omega) o)
        have p3 := h.t3 _ (by omega) (by omega) p1 o
        refine ⟨p3, fun p4 => ?_⟩
        have p5 := (h'.t4 _ (by omega) (by omega) p4).resolve_right p2
        obtain ⟨w, w1, w2, w3⟩ := hc (u + n) (by omega) (by omega) ih p5 p3 p4
        exact (ih (w + 1) (by omega) (by omega)).2 (h'.t1 _ (by omega) (by omega) w3)
  exact h3 (by
    have := key (t + q - 1 - u) (by omega) (t + q - 1) (by omega) (by omega)
    exact this.1)

/-- one round. Labels are written `b + 1`, `v + 1`. `H` counts the row above. -/
lemma round (h : Rw t q N M d In Out) (h' : Rw t q N' M' d' In Out)
    (g : Rw t q H K e G In)
    (hE : ∀ w, t ≤ w → w + 1 < t + q → e w → N (w + 1) = N w + 1 → H w = N w + 1 → In (w + 1))
    (hI : ∀ w, t ≤ w → w + 1 < t + q → In (w + 1) → e w ∧ H w = N w + 1)
    (val : ∀ w, N (w + 1) ≤ H w) (val' : ∀ w, M (w + 1) ≤ K w)
    (anti : ∀ w, t ≤ w → w < t + q → d w → e w → N w < H w)
    (b v : ℕ) (hb : t ≤ b) (hbv : b ≤ v) (hv : v + 1 < t + q)
    (b1 : N (b + 1) = N b + 1) (v1 : N (v + 1) = N v + 1) (v2 : N' (v + 1) = N' v)
    (J : ∀ w, b < w → w ≤ v → H v + N w ≤ H w + N v) :
    ∃ v', b ≤ v' ∧ v' + 1 < t + q ∧ M (b + 1) = M b + 1 ∧ M (v' + 1) = M v' + 1 ∧
      M' (v' + 1) = M' v' ∧ ∀ w, b < w → w ≤ v' → K v' + M w ≤ K w + M v' := by
  have nIv : ¬ In (v + 1) := fun i => by have := h'.inm v (by omega) hv i; omega
  have k1 := val v
  have base : ∀ u, b ≤ u → u < v → In (u + 1) → e (u + 1) ∧ H v = N v + 1 := by
    intro u hu1 hu2 i
    obtain ⟨a1, a2⟩ := hI u (by omega) (by omega) i
    have a3 := h.inm u (by omega) (by omega) i
    have a4 := J (u + 1) (by omega) (by omega)
    have a5 := g.mon u
    exact ⟨g.t2 u (by omega) (by omega) a1 (by omega), by omega⟩
  have noIn : ∀ u, b ≤ u → u ≤ v → ¬ In (u + 1) := by
    intro u hu1 hu2 i
    rcases Nat.lt_or_ge u v with hu | hu
    · have hk := (base u hu1 hu i).2
      have : ∀ n, u + 1 + n ≤ v → e (u + 1 + n) := by
        intro n
        induction n with
        | zero => intro _; exact (base u hu1 hu i).1
        | succ n ih =>
          intro hn
          by_cases i' : In (u + 1 + n + 1)
          · exact (base (u + 1 + n) (by omega) (by omega) i').1
          · exact g.t3 (u + 1 + n) (by omega) (by omega) (ih (by omega)) i'
      have := this (v - (u + 1)) (by omega)
      rw [show u + 1 + (v - (u + 1)) = v by omega] at this
      exact nIv (hE v (by omega) hv this v1 hk)
    · obtain rfl : u = v := by omega
      exact nIv i
  have stay : ∀ u, b ≤ u → u ≤ v → N (u + 1) = N u + 1 → M (u + 1) = M u + 1 := by
    intro u hu1 hu2 hm
    by_cases du : d u
    · have := h.t2 u (by omega) (by omega) du hm
      have := h.cnt1 _ (by omega) (by omega) this
      have := h.cnt1 _ (by omega) (by omega) du
      omega
    · have : ¬ d (u + 1) := fun x => (h.t4 u (by omega) (by omega) x).elim (noIn u hu1 hu2) du
      have := h.cnt0 _ (by omega) (by omega) this
      have := h.cnt0 _ (by omega) (by omega) du
      omega
  -- monotonicity of the comparison on the old window
  have mono : ∀ w, b < w → w ≤ v → K v + M w ≤ K w + M v := by
    intro w hw1 hw2
    have e1 : ∀ n, w + n ≤ v → e w → e (w + n) := by
      intro n
      induction n with
      | zero => intro _ x; exact x
      | succ n ih => intro hn x
                     exact g.t3 (w + n) (by omega) (by omega) (ih (by omega) x) (noIn _ (by omega) (by omega))
    have d1 : ∀ n, w + n ≤ v → d (w + n) → d w := by
      intro n
      induction n with
      | zero => intro _ x; exact x
      | succ n ih => intro hn x
                     exact ih (by omega) ((h.t4 (w + n) (by omega) (by omega) x).resolve_left (noIn _ (by omega) (by omega)))
    have e2 := e1 (v - w) (by omega)
    have d2 := d1 (v - w) (by omega)
    rw [show w + (v - w) = v by omega] at e2 d2
    have j := J w hw1 hw2
    have a1 := h.cnt0 w (by omega) (by omega)
    have a2 := h.cnt1 w (by omega) (by omega)
    have a3 := h.cnt0 v (by omega) (by omega)
    have a4 := h.cnt1 v (by omega) (by omega)
    have a5 := g.cnt0 w (by omega) (by omega)
    have a6 := g.cnt1 w (by omega) (by omega)
    have a7 := g.cnt0 v (by omega) (by omega)
    have a8 := g.cnt1 v (by omega) (by omega)
    by_cases x1 : d w <;> by_cases x2 : d v <;> by_cases x3 : e w <;> by_cases x4 : e v <;>
      simp only [x1, x2, x3, x4, not_true_eq_false, not_false_eq_true, forall_const, false_implies,
        imp_false] at a1 a2 a3 a4 a5 a6 a7 a8 e2 d2 <;> omega
  have mb := stay b le_rfl hbv b1
  have mv := stay v hbv le_rfl v1
  by_cases gain : M' (v + 1) = M' v
  · exact ⟨v, hbv, hv, mb, mv, gain, mono⟩
  -- the second tableau gains the label
  have c1 := h'.cnt0 v (by omega) (by omega)
  have c2 := h'.cnt1 v (by omega) (by omega)
  have c3 := h'.cnt0 (v + 1) (by omega) (by omega)
  have c4 := h'.cnt1 (v + 1) (by omega) (by omega)
  have dv' : d' v := by
    by_contra x
    by_cases y : d' (v + 1)
    · exact ((h'.t4 v (by omega) hv y).elim nIv x)
    · have := c1 x; have := c3 y; omega
  have dv1' : ¬ d' (v + 1) := by
    intro y; have := c2 dv'; have := c4 y; omega
  have o : Out (v + 1) := by
    by_contra o; exact dv1' (h'.t3 v (by omega) hv dv' o)
  have dv := h.outd v (by omega) hv o
  have dv1 := h.t2 v (by omega) hv dv v1
  have h3 : ¬ d (t + q - 1) := fun x => h.fin x _ o
  obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := resync h h' (v + 1) (by omega) hv dv1 dv1' h3
  have y1 := x3 x x1 le_rfl
  have z1 := h.cnt1 x (by omega) (by omega) y1.1
  have z2 := h.cnt1 (x + 1) (by omega) (by omega) x5
  have z3 := h'.cnt0 x (by omega) (by omega) y1.2
  have z4 := h'.cnt1 (x + 1) (by omega) (by omega) x6
  have z5 := h.inm x (by omega) (by omega) x4
  have z6 := h'.inm x (by omega) (by omega) x4
  obtain ⟨z7, z8⟩ := hI x (by omega) (by omega) x4
  have z9 := g.cnt1 x (by omega) (by omega) z7
  refine ⟨x, by omega, x2, mb, by omega, by omega, fun w w1 w2 => ?_⟩
  suffices M w + 1 ≤ K w by omega
  rcases Nat.lt_or_ge v w with hw | hw
  · have dw := (x3 w (by omega) w2).1
    have u1 := h.cnt1 w (by omega) (by omega) dw
    by_cases ew : e w
    · have := anti w (by omega) (by omega) dw ew
      have := g.cnt1 w (by omega) (by omega) ew
      omega
    · have := g.cnt0 w (by omega) (by omega) ew
      have := val w
      have := h.mon w
      omega
  · have := mono w w1 hw
    have := val' v
    omega

/-- one round for the first row, where nothing comes in -/
lemma round0 (h : Rw t q N M d In Out) (h' : Rw t q N' M' d' In Out) (hI : ∀ w, ¬ In w)
    (b : ℕ) (hb : t ≤ b) (hv : b + 1 < t + q)
    (b1 : N (b + 1) = N b + 1) (b2 : N' (b + 1) = N' b) :
    M (b + 1) = M b + 1 ∧ M' (b + 1) = M' b := by
  have c1 := h'.cnt0 b (by omega) (by omega)
  have c2 := h'.cnt1 b (by omega) (by omega)
  have c3 := h'.cnt0 (b + 1) (by omega) (by omega)
  have c4 := h'.cnt1 (b + 1) (by omega) (by omega)
  have a1 := h.cnt0 b (by omega) (by omega)
  have a2 := h.cnt1 b (by omega) (by omega)
  have a3 := h.cnt0 (b + 1) (by omega) (by omega)
  have a4 := h.cnt1 (b + 1) (by omega) (by omega)
  constructor
  · by_cases x : d b
    · have := h.t2 b hb hv x b1
      have := a2 x; have := a4 ‹_›; omega
    · have y : ¬ d (b + 1) := fun y => (h.t4 b hb hv y).elim (hI _) x
      have := a1 x; have := a3 y; omega
  · by_cases x : d' b
    · by_cases y : d' (b + 1)
      · have := c2 x; have := c4 y; omega
      · exfalso
        have o : Out (b + 1) := by
          by_contra o; exact y (h'.t3 b hb hv x o)
        have z := h.t2 b hb hv (h.outd b hb hv o) b1
        obtain ⟨x, -, -, -, x4, -⟩ := resync h h' (b + 1) (by omega) hv z y (fun x => h.fin x _ o)
        exact hI _ x4
    · have y : ¬ d' (b + 1) := fun y => (h'.t4 b hb hv y).elim (hI _) x
      have := c1 x; have := c3 y; omega
end PD

namespace PD
open Finset OMA.S_arxiv_2508_10969_c2

lemma sm {n : ℕ} (f : Fin n → ℕ) (h : ∀ i j : Fin n, i.val + 1 = j.val → f i < f j) : StrictMono f := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n => exact Fin.strictMono_iff_lt_succ.2 fun i => h _ _ (by simp)

lemma cp {c : ℕ} {h : Fin c → ℕ} (hh : StrictMono h) (j : Fin c) :
    (univ.filter fun x => h x ≤ h j).card = j + 1 := by
  have : (univ.filter fun x => h x ≤ h j) = Iic j := by ext x; simp [hh.le_iff_le]
  rw [this, Fin.card_Iic]

lemma cl1 {c : ℕ} {h : Fin c → ℕ} (hh : StrictMono h) (j : Fin c) (y : ℕ) (e : h j = y + 1) :
    (univ.filter fun x => h x ≤ y).card = j := by
  have : (univ.filter fun x => h x ≤ y) = Iio j := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_Iio, ← hh.lt_iff_lt, e]; omega
  rw [this, Fin.card_Iio]

lemma cl0 {c : ℕ} {h : Fin c → ℕ} (y : ℕ) (e : ¬ ∃ j, h j = y + 1) :
    (univ.filter fun x => h x ≤ y + 1).card = (univ.filter fun x => h x ≤ y).card := by
  congr 1; ext x
  have : h x ≠ y + 1 := fun i => e ⟨x, i⟩
  simp only [mem_filter, mem_univ, true_and]; omega

variable {r c : ℕ}
abbrev Gr (r c : ℕ) := Fin r → Fin c → ℕ
def Inc (f : Gr r c) : Prop := (∀ i, StrictMono (f i)) ∧ ∀ j, StrictMono fun i => f i j

open Classical in
noncomputable def nx (w : ℕ) (f : Gr r c) : Gr r c := fun i j =>
  if f i j = 2 * w + 1 then (if ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 2 then 2 * w + 2 else 2 * w + 3)
  else if f i j = 2 * w + 2 then (if ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 1 then 2 * w + 3 else 2 * w + 2)
  else f i j

lemma nx_cases (w : ℕ) (f : Gr r c) (i : Fin r) (j : Fin c) :
    (f i j = 2 * w + 1 ∧ (∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 2) ∧ nx w f i j = 2 * w + 2) ∨
    (f i j = 2 * w + 1 ∧ (¬ ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 2) ∧ nx w f i j = 2 * w + 3) ∨
    (f i j = 2 * w + 2 ∧ (∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 1) ∧ nx w f i j = 2 * w + 3) ∨
    (f i j = 2 * w + 2 ∧ (¬ ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 1) ∧ nx w f i j = 2 * w + 2) ∨
    (f i j ≠ 2 * w + 1 ∧ f i j ≠ 2 * w + 2 ∧ nx w f i j = f i j) := by
  unfold nx
  by_cases h1 : f i j = 2 * w + 1
  · by_cases h2 : ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 2
    · left; rw [if_pos h1, if_pos h2]; exact ⟨h1, h2, rfl⟩
    · right; left; rw [if_pos h1, if_neg h2]; exact ⟨h1, h2, rfl⟩
  · by_cases h3 : f i j = 2 * w + 2
    · by_cases h2 : ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 1
      · right; right; left; rw [if_neg h1, if_pos h3, if_pos h2]; exact ⟨h3, h2, rfl⟩
      · right; right; right; left; rw [if_neg h1, if_pos h3, if_neg h2]; exact ⟨h3, h2, rfl⟩
    · right; right; right; right; rw [if_neg h1, if_neg h3]; exact ⟨h1, h3, rfl⟩

lemma adj_symm {i : Fin r} {j : Fin c} {i' : Fin r} {j' : Fin c} (h : Adjacent i j i' j') :
    Adjacent i' j' i j := by
  unfold Adjacent at *
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨h.symm, h'.symm⟩

lemma nx_num (w : ℕ) (f : Gr r c) (i : Fin r) (j : Fin c) :
    ((f i j = 2 * w + 1 ∨ f i j = 2 * w + 2) ∧ (nx w f i j = 2 * w + 2 ∨ nx w f i j = 2 * w + 3)) ∨
    (f i j ≠ 2 * w + 1 ∧ f i j ≠ 2 * w + 2 ∧ nx w f i j = f i j) := by
  rcases nx_cases w f i j with ⟨x, -, z⟩ | ⟨x, -, z⟩ | ⟨x, -, z⟩ | ⟨x, -, z⟩ | ⟨x, y, z⟩
  · exact Or.inl ⟨Or.inl x, Or.inl z⟩
  · exact Or.inl ⟨Or.inl x, Or.inr z⟩
  · exact Or.inl ⟨Or.inr x, Or.inr z⟩
  · exact Or.inl ⟨Or.inr x, Or.inl z⟩
  · exact Or.inr ⟨x, y, z⟩

lemma nx_up (w : ℕ) (f : Gr r c) (i : Fin r) (j : Fin c) (h : f i j = 2 * w + 1)
    (e : ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 2) : nx w f i j = 2 * w + 2 := by
  unfold nx; rw [if_pos h, if_pos e]

lemma nx_st (w : ℕ) (f : Gr r c) (i : Fin r) (j : Fin c) (h : f i j = 2 * w + 1)
    (e : ¬ ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 2) : nx w f i j = 2 * w + 3 := by
  unfold nx; rw [if_pos h, if_neg e]

lemma nx_dn (w : ℕ) (f : Gr r c) (i : Fin r) (j : Fin c) (h : f i j = 2 * w + 2)
    (e : ∃ i' j', Adjacent i j i' j' ∧ f i' j' = 2 * w + 1) : nx w f i j = 2 * w + 3 := by
  unfold nx; rw [if_neg (by omega), if_pos h, if_pos e]

lemma nx_lt (w : ℕ) (f : Gr r c) {i : Fin r} {j : Fin c} {i' : Fin r} {j' : Fin c}
    (a : Adjacent i j i' j') (h : f i j < f i' j') (o : f i' j' ≠ 2 * w + 3) :
    nx w f i j < nx w f i' j' := by
  by_cases x : f i j = 2 * w + 1 ∧ f i' j' = 2 * w + 2
  · rw [nx_up w f i j x.1 ⟨i', j', a, x.2⟩, nx_dn w f i' j' x.2 ⟨i, j, adj_symm a, x.1⟩]; omega
  · have := nx_num w f i j
    have := nx_num w f i' j'
    omega

lemma nx_inc (w : ℕ) (f : Gr r c) (h : Inc f) (o : ∀ i j, f i j ≠ 2 * w + 3) : Inc (nx w f) := by
  refine ⟨fun i => sm _ fun j j' e => ?_, fun j => sm _ fun i i' e => ?_⟩
  · exact nx_lt w f (Or.inl ⟨rfl, Or.inl e⟩) (h.1 i (Fin.lt_def.2 (by omega))) (o _ _)
  · exact nx_lt w f (Or.inr ⟨rfl, Or.inl e⟩) (h.2 j (Fin.lt_def.2 (by omega))) (o _ _)

/-- codes: `2 m` is the label `m`, `2 w + 1` is a dot when all labels up to `w` have been slid -/
noncomputable def St (t : ℕ) (U : Gr r c) : ℕ → Gr r c
  | 0 => fun i j => if U i j = t then 2 * t + 1 else 2 * U i j
  | k + 1 => nx (t + k) (St t U k)

structure Ok (t q : ℕ) (U : Gr r c) : Prop where
  inc : Inc U
  lo : ∀ i j, t ≤ U i j
  hi : ∀ i j, U i j < t + q

variable {t q : ℕ} {U : Gr r c}

lemma reg (h : Ok t q U) (k : ℕ) (i : Fin r) (j : Fin c) :
    (t + k < U i j → St t U k i j = 2 * U i j) ∧ (U i j ≤ t + k → St t U k i j = 2 * (t + k) + 1 ∨
      ∃ m, t < m ∧ m ≤ t + k ∧ St t U k i j = 2 * m) := by
  induction k with
  | zero =>
    have := h.lo i j
    simp only [St]
    constructor
    · intro x; rw [if_neg (by omega)]
    · intro x; left; rw [if_pos (by omega)]; rfl
  | succ k ih =>
    have e : St t U (k + 1) i j = nx (t + k) (St t U k) i j := rfl
    rw [e]
    have n := nx_num (t + k) (St t U k) i j
    constructor
    · intro x
      have := ih.1 (by omega)
      omega
    · intro x
      rcases Nat.lt_or_ge (t + k) (U i j) with y | y
      · have := ih.1 y
        have g : nx (t + k) (St t U k) i j = 2 * (t + k) + 3 ∨ nx (t + k) (St t U k) i j = 2 * (t + k) + 2 := by omega
        rcases g with g | g
        · left; omega
        · right; exact ⟨t + k + 1, by omega, by omega, by omega⟩
      · rcases ih.2 y with z | ⟨m, m1, m2, z⟩
        · have g : nx (t + k) (St t U k) i j = 2 * (t + k) + 3 ∨ nx (t + k) (St t U k) i j = 2 * (t + k) + 2 := by omega
          rcases g with g | g
          · left; omega
          · right; exact ⟨t + k + 1, by omega, by omega, by omega⟩
        · right; exact ⟨m, m1, by omega, by omega⟩

lemma st_inc (h : Ok t q U) (k : ℕ) : Inc (St t U k) := by
  induction k with
  | zero =>
    constructor
    · intro i a b e
      have := h.inc.1 i e; have := h.lo i a
      simp only [St]; split_ifs <;> omega
    · intro j a b e
      have := h.inc.2 j e; have := h.lo a j
      simp only [St] at *; split_ifs <;> omega
  | succ k ih =>
    refine nx_inc _ _ ih fun i j e => ?_
    rcases Nat.lt_or_ge (t + k) (U i j) with y | y
    · have := (reg h k i j).1 y; omega
    · rcases (reg h k i j).2 y with z | ⟨m, m1, m2, z⟩ <;> omega

lemma reg' (h : Ok t q U) (k : ℕ) (i : Fin r) (j : Fin c) :
    St t U k i j ≤ 2 * (t + k) + 1 ↔ U i j ≤ t + k := by
  have := reg h k i j
  constructor
  · intro x; by_contra y; have := this.1 (by omega); omega
  · intro x; rcases this.2 x with z | ⟨m, m1, m2, z⟩ <;> omega

lemma reg2 (h : Ok t q U) (k : ℕ) (i : Fin r) (j : Fin c) :
    St t U k i j = 2 * (t + k) + 2 ↔ U i j = t + k + 1 := by
  have := reg h k i j
  constructor
  · intro x
    rcases Nat.lt_or_ge (t + k) (U i j) with y | y
    · have := this.1 y; omega
    · rcases this.2 y with z | ⟨m, m1, m2, z⟩ <;> omega
  · intro x; have := this.1 (by omega); omega

lemma low (k : ℕ) (i : Fin r) (j : Fin c) (n : ℕ) :
    St t U (k + n) i j ≤ 2 * (t + k) ↔ St t U k i j ≤ 2 * (t + k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have e : St t U (k + (n + 1)) i j = nx (t + (k + n)) (St t U (k + n)) i j := rfl
    rw [e]
    have n := nx_num (t + (k + n)) (St t U (k + n)) i j
    omega

/-- the tableau after one gromotion; the last dots get the label `t + q` -/
noncomputable def nextU (t q : ℕ) (U : Gr r c) : Gr r c := fun i j =>
  if St t U (q - 1) i j = 2 * (t + (q - 1)) + 1 then t + q else St t U (q - 1) i j / 2

lemma code (h : Ok t q U) (i : Fin r) (j : Fin c) :
    (St t U (q - 1) i j = 2 * (t + (q - 1)) + 1 ∧ nextU t q U i j = t + q) ∨
    (t < nextU t q U i j ∧ nextU t q U i j ≤ t + (q - 1) ∧ St t U (q - 1) i j = 2 * nextU t q U i j) := by
  have := h.hi i j
  unfold nextU
  rcases (reg h (q - 1) i j).2 (by omega) with z | ⟨m, m1, m2, z⟩
  · left; rw [if_pos z]; exact ⟨z, rfl⟩
  · right; rw [if_neg (by omega), z]; omega

lemma next_ok (hq : 0 < q) (h : Ok t q U) : Ok (t + 1) q (nextU t q U) := by
  have s := st_inc h (q - 1)
  refine ⟨⟨fun i a b e => ?_, fun j a b e => ?_⟩, fun i j => ?_, fun i j => ?_⟩
  · have := s.1 i e
    rcases code h i a with x | x <;> rcases code h i b with y | y <;> omega
  · have := s.2 j e
    simp only at this ⊢
    rcases code h a j with x | x <;> rcases code h b j with y | y <;> omega
  · rcases code h i j with x | x <;> omega
  · rcases code h i j with x | x <;> omega

lemma next_le (h : Ok t q U) (k : ℕ) (hk : k < q) (i : Fin r) (j : Fin c) :
    nextU t q U i j ≤ t + k ↔ St t U k i j ≤ 2 * (t + k) := by
  rw [← low k i j (q - 1 - k), show k + (q - 1 - k) = q - 1 by omega]
  rcases code h i j with x | x <;> omega

def cnt (U : Gr r c) (i : Fin r) (w : ℕ) : ℕ := (univ.filter fun j => U i j ≤ w).card
def dot (t : ℕ) (U : Gr r c) (i : Fin r) (w : ℕ) : Prop := ∃ j, St t U (w - t) i j = 2 * w + 1
def Ev (t q : ℕ) (U : Gr r c) (i m : ℕ) : Prop := t < m ∧ m < t + q ∧ ∃ (x y : Fin r) (j : Fin c),
  x.val = i ∧ y.val = i + 1 ∧ St t U (m - 1 - t) x j = 2 * (m - 1) + 1 ∧ St t U (m - 1 - t) y j = 2 * m

lemma cnt_mem (hU : Inc U) (i : Fin r) (w : ℕ) :
    ((∃ j, U i j = w + 1) ∧ cnt U i (w + 1) = cnt U i w + 1) ∨
    ((¬ ∃ j, U i j = w + 1) ∧ cnt U i (w + 1) = cnt U i w) := by
  by_cases e : ∃ j, U i j = w + 1
  · left; refine ⟨e, ?_⟩
    obtain ⟨j, e⟩ := e
    have a := cp (hU.1 i) j
    rw [e] at a
    unfold cnt; rw [a, cl1 (hU.1 i) j w e]
  · right; exact ⟨e, cl0 w e⟩

lemma cnt_dot (h : Ok t q U) (k : ℕ) (i : Fin r) (j : Fin c) (e : St t U k i j = 2 * (t + k) + 1) :
    cnt U i (t + k) = j + 1 := by
  have a := cp ((st_inc h k).1 i) j
  rw [e] at a
  rw [← a]; unfold cnt; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]; exact (reg' h k i x).symm

lemma step0 (h : Ok t q U) (k : ℕ) (hk : k < q) (i : Fin r) (e : ¬ ∃ j, St t U k i j = 2 * (t + k) + 1) :
    cnt (nextU t q U) i (t + k) = cnt U i (t + k) := by
  unfold cnt; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [next_le h k hk, ← reg' h k]
  have : St t U k i x ≠ 2 * (t + k) + 1 := fun y => e ⟨x, y⟩
  omega

lemma step1 (h : Ok t q U) (k : ℕ) (hk : k < q) (i : Fin r) (e : ∃ j, St t U k i j = 2 * (t + k) + 1) :
    cnt (nextU t q U) i (t + k) + 1 = cnt U i (t + k) := by
  obtain ⟨j, e⟩ := e
  rw [cnt_dot h k i j e, ← cl1 ((st_inc h k).1 i) j _ e]
  unfold cnt; congr 2; ext x
  simp only [mem_filter, mem_univ, true_and]; exact next_le h k hk i x
end PD

namespace PD
open Finset OMA.S_arxiv_2508_10969_c2
variable {r c : ℕ} {t q : ℕ} {U : Gr r c}

lemma inc_row {f : Gr r c} (hf : Inc f) (i : Fin r) {a b : Fin c} : f i a < f i b ↔ a.val < b.val :=
  (hf.1 i).lt_iff_lt
lemma inc_col {f : Gr r c} (hf : Inc f) (j : Fin c) {a b : Fin r} : f a j < f b j ↔ a.val < b.val :=
  (hf.2 j).lt_iff_lt

/-- where the partner of an exchange can be -/
lemma adj_gt {f : Gr r c} (hf : Inc f) {i : Fin r} {j : Fin c} {i' : Fin r} {j' : Fin c}
    (a : Adjacent i j i' j') (h : f i j < f i' j') :
    (i = i' ∧ j.val + 1 = j'.val) ∨ (j = j' ∧ i.val + 1 = i'.val) := by
  rcases a with ⟨rfl, e | e⟩ | ⟨rfl, e | e⟩
  · exact Or.inl ⟨rfl, e⟩
  · have := (inc_row hf i).1 h; omega
  · exact Or.inr ⟨rfl, e⟩
  · have := (inc_col hf j).1 h; omega

lemma next_right {f : Gr r c} (hf : Inc f) (i : Fin r) (a b : Fin c) (w : ℕ) (h1 : f i a = w)
    (h2 : f i b = w + 1) : a.val + 1 = b.val := by
  have h3 : a.val < b.val := (inc_row hf i).1 (by omega)
  by_contra h4
  have h5 : a.val + 1 < c := by have := b.2; omega
  have h6 := (inc_row hf i (a := a) (b := ⟨a.val + 1, h5⟩)).2 (by simp)
  have h7 := (inc_row hf i (a := ⟨a.val + 1, h5⟩) (b := b)).2 (by simp only; omega)
  omega

/-- labels coming into row `x` from the point of view of the dots: they leave it upwards -/
def Inn (t q : ℕ) (U : Gr r c) (x : Fin r) (m : ℕ) : Prop := ∃ i, i + 1 = x.val ∧ Ev t q U i m

lemma ev_iff (k : ℕ) (i : ℕ) : Ev t q U i (t + k + 1) ↔ k + 1 < q ∧ ∃ (x y : Fin r) (j : Fin c),
    x.val = i ∧ y.val = i + 1 ∧ St t U k x j = 2 * (t + k) + 1 ∧ St t U k y j = 2 * (t + k) + 2 := by
  unfold Ev
  have e : t + k + 1 - 1 - t = k := by omega
  have e' : t + k + 1 - 1 = t + k := by omega
  rw [e, e']
  constructor
  · rintro ⟨-, h, x⟩; exact ⟨by omega, x⟩
  · rintro ⟨h, x⟩; exact ⟨by omega, by omega, x⟩

lemma dot_iff (k : ℕ) (x : Fin r) : dot t U x (t + k) ↔ ∃ j, St t U k x j = 2 * (t + k) + 1 := by
  unfold dot; rw [Nat.add_sub_cancel_left]

lemma st_succ (k : ℕ) (x : Fin r) (j : Fin c) : St t U (k + 1) x j = nx (t + k) (St t U k) x j := rfl

lemma rw_of (hq : 0 < q) (h : Ok t q U) (x : Fin r) :
    Rw t q (cnt U x) (cnt (nextU t q U) x) (dot t U x) (Inn t q U x) (Ev t q U x) := by
  constructor
  · intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact step0 h k (by omega) x (by rwa [dot_iff] at h3)
  · intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact step1 h k (by omega) x ((dot_iff k x).1 h3)
  · intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨i, hi, e⟩ := h3
    obtain ⟨-, a, b, j, h4, h5, h6, h7⟩ := (ev_iff k i).1 e
    obtain rfl : b = x := Fin.ext (by omega)
    refine (dot_iff (k + 1) b).2 ⟨j, ?_⟩
    rw [st_succ, nx_dn _ _ _ _ h7 ⟨a, j, Or.inr ⟨rfl, Or.inr (by omega)⟩, h6⟩]; omega
  · intro w h1 h2 h3 h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, h5⟩ := (dot_iff k x).1 h3
    rcases cnt_mem h.inc x (t + k) with ⟨⟨j', h6⟩, -⟩ | ⟨-, h6⟩
    · have h7 := (reg2 h k x j').2 h6
      have h8 := next_right (st_inc h k) x j j' _ h5 h7
      refine (dot_iff (k + 1) x).2 ⟨j', ?_⟩
      rw [st_succ, nx_dn _ _ _ _ h7 ⟨x, j, Or.inl ⟨rfl, Or.inr h8⟩, h5⟩]; omega
    · omega
  · intro w h1 h2 h3 h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, h5⟩ := (dot_iff k x).1 h3
    refine (dot_iff (k + 1) x).2 ?_
    by_cases e : ∃ i' j', Adjacent x j i' j' ∧ St t U k i' j' = 2 * (t + k) + 2
    · obtain ⟨i', j', a, h6⟩ := e
      rcases adj_gt (st_inc h k) a (by omega) with ⟨rfl, h7⟩ | ⟨rfl, h7⟩
      · refine ⟨j', ?_⟩
        rw [st_succ, nx_dn _ _ _ _ h6 ⟨x, j, adj_symm a, h5⟩]; omega
      · exact absurd ((ev_iff k x).2 ⟨by omega, x, i', j, rfl, h7.symm, h5, h6⟩) h4
    · refine ⟨j, ?_⟩
      rw [st_succ, nx_st _ _ _ _ h5 e]; omega
  · intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, h5⟩ := (dot_iff (k + 1) x).1 h3
    rw [st_succ] at h5
    rcases nx_cases (t + k) (St t U k) x j with ⟨-, -, z⟩ | ⟨y, -, -⟩ | ⟨y, ⟨i', j', a, y'⟩, -⟩ | ⟨-, -, z⟩ | ⟨y, y', z⟩
    · omega
    · exact Or.inr ((dot_iff k x).2 ⟨j, y⟩)
    · rcases adj_gt (st_inc h k) (adj_symm a) (by omega) with ⟨rfl, h7⟩ | ⟨rfl, h7⟩
      · exact Or.inr ((dot_iff k i').2 ⟨j', y'⟩)
      · exact Or.inl ⟨i', h7, (ev_iff k i').2 ⟨by omega, i', x, j', rfl, h7.symm, y', y⟩⟩
    · omega
    · exfalso
      rcases Nat.lt_or_ge (t + k) (U x j) with u | u
      · have := (reg h k x j).1 u; omega
      · have := (reg' h k x j).2 u; omega
  · intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨i, hi, e⟩ := h3
    obtain ⟨-, a, b, j, h4, h5, h6, h7⟩ := (ev_iff k i).1 e
    obtain rfl : b = x := Fin.ext (by omega)
    rcases cnt_mem h.inc b (t + k) with ⟨-, h8⟩ | ⟨h8, -⟩
    · exact h8
    · exact absurd ⟨j, (reg2 h k b j).1 h7⟩ h8
  · intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨-, a, b, j, h4, h5, h6, h7⟩ := (ev_iff k x).1 h3
    obtain rfl : a = x := Fin.ext h4
    exact (dot_iff k a).2 ⟨j, h6⟩
  · intro w
    rcases cnt_mem h.inc x w with ⟨-, h8⟩ | ⟨-, h8⟩
    · exact Or.inr h8
    · exact Or.inl h8
  · intro h1 w ⟨_, _, a, b, j, h4, h5, _⟩
    rw [show t + q - 1 = t + (q - 1) by omega] at h1
    obtain ⟨j, h6⟩ := (dot_iff (q - 1) x).1 h1
    have h7 := (inc_col (st_inc h (q - 1)) j (a := x) (b := b)).2 (by omega)
    have := (reg' h (q - 1) b j).2 (by have := h.hi b j; omega)
    omega

lemma cnt_up (h : Inc U) (y x : Fin r) (hyx : y.val + 1 = x.val) (w : ℕ) :
    cnt U x (w + 1) ≤ cnt U y w := by
  refine card_le_card fun j => ?_
  simp only [mem_filter, mem_univ, true_and]
  have := (inc_col h j (a := y) (b := x)).2 (by omega)
  omega

variable {c' : ℕ} {U' : Gr r c'}

/-- the witness that keeps the label `b + 1` in row `x` -/
def Wit (t q : ℕ) (U : Gr r c) (U' : Gr r c') (y x : Fin r) (b : ℕ) : Prop :=
  cnt U x (b + 1) = cnt U x b + 1 ∧ ∃ v, b ≤ v ∧ v + 1 < t + q ∧ cnt U x (v + 1) = cnt U x v + 1 ∧
    cnt U' x (v + 1) = cnt U' x v ∧ ∀ w, b < w → w ≤ v → cnt U y v + cnt U x w ≤ cnt U y w + cnt U x v

lemma wit_step (hq : 0 < q) (h : Ok t q U) (h' : Ok t q U') (y x : Fin r) (hyx : y.val + 1 = x.val)
    (hE : ∀ i m, Ev t q U i m ↔ Ev t q U' i m) (b : ℕ) (hb : t ≤ b) (w : Wit t q U U' y x b) :
    Wit (t + 1) q (nextU t q U) (nextU t q U') y x b := by
  obtain ⟨w1, v, w2, w3, w4, w5, w6⟩ := w
  have E1 : Ev t q U' x = Ev t q U x := funext fun m => propext (hE x m).symm
  have E2 : Inn t q U' x = Inn t q U x := funext fun m => propext
    ⟨fun ⟨i, a, b⟩ => ⟨i, a, (hE i m).2 b⟩, fun ⟨i, a, b⟩ => ⟨i, a, (hE i m).1 b⟩⟩
  have E3 : Ev t q U y = Inn t q U x := funext fun m => propext
    ⟨fun a => ⟨y, hyx, a⟩, fun ⟨i, a, b⟩ => (show i = y.val by omega) ▸ b⟩
  have R := rw_of hq h x
  have R' := rw_of hq h' x
  have S := rw_of hq h y
  rw [E1, E2] at R'
  rw [E3] at S
  have F1 : ∀ w, t ≤ w → w + 1 < t + q → dot t U y w → cnt U x (w + 1) = cnt U x w + 1 →
      cnt U y w = cnt U x w + 1 → Inn t q U x (w + 1) := by
    intro w h1 h2 h3 h4 h5
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, h6⟩ := (dot_iff k y).1 h3
    rcases cnt_mem h.inc x (t + k) with ⟨⟨j', h7⟩, -⟩ | ⟨-, h7⟩
    · have h8 := cnt_dot h k y j h6
      have h9 : cnt U x (t + k) = j' := cl1 (h.inc.1 x) j' _ h7
      obtain rfl : j = j' := Fin.ext (by omega)
      exact ⟨y, hyx, (ev_iff k y).2 ⟨by omega, y, x, j, rfl, hyx.symm, h6, (reg2 h k x j).2 h7⟩⟩
    · omega
  have F2 : ∀ w, t ≤ w → w + 1 < t + q → Inn t q U x (w + 1) → dot t U y w ∧ cnt U y w = cnt U x w + 1 := by
    intro w h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨i, hi, e⟩ := h3
    obtain ⟨-, a, b, j, h4, h5, h6, h7⟩ := (ev_iff k i).1 e
    obtain rfl : b = x := Fin.ext (by omega)
    obtain rfl : a = y := Fin.ext (by omega)
    have h8 := cnt_dot h k a j h6
    have h9 : cnt U b (t + k) = j := cl1 (h.inc.1 b) j _ ((reg2 h k b j).1 h7)
    exact ⟨(dot_iff k a).2 ⟨j, h6⟩, by omega⟩
  have F3 : ∀ w, t ≤ w → w < t + q → dot t U x w → dot t U y w → cnt U x w < cnt U y w := by
    intro w h1 h2 h3 h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, h5⟩ := (dot_iff k x).1 h3
    obtain ⟨j', h6⟩ := (dot_iff k y).1 h4
    rw [cnt_dot h k x j h5, cnt_dot h k y j' h6]
    have s := st_inc h k
    have := (inc_col s j (a := y) (b := x)).2 (by omega)
    have := (inc_row s y (a := j) (b := j')).1 (by omega)
    omega
  obtain ⟨v', a1, a2, a3, a4, a5, a6⟩ := round R R' S F1 F2 (cnt_up h.inc y x hyx)
    (cnt_up (next_ok hq h).inc y x hyx) F3 b v hb w2 w3 w1 w4 w5 w6
  exact ⟨a3, v', a1, by omega, a4, a5, a6⟩

noncomputable def seq (q : ℕ) (U : Gr r c) : ℕ → Gr r c
  | 0 => U
  | t + 1 => nextU t q (seq q U t)

lemma seq_ok (hq : 0 < q) (h : Ok 0 q U) (t : ℕ) : Ok t q (seq q U t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact next_ok hq ih

lemma rows_sub (hq : 0 < q) (hr : 2 ≤ r) (h : Ok 0 q U) (h' : Ok 0 q U')
    (hE : ∀ t < q, ∀ i m, Ev t q (seq q U t) i m ↔ Ev t q (seq q U' t) i m) (x : Fin r) (j : Fin c) :
    ∃ j', U' x j' = U x j := by
  by_contra hc
  have hbq := h.hi x j
  by_cases x0 : x.val = 0
  · -- first row
    have key : ∀ t, t ≤ U x j → (∃ a, seq q U t x a = U x j) ∧ ¬ ∃ a, seq q U' t x a = U x j := by
      intro t
      induction t with
      | zero => intro _; exact ⟨⟨j, rfl⟩, hc⟩
      | succ t ih =>
        intro ht
        obtain ⟨i1, i2⟩ := ih (by omega)
        have o := seq_ok hq h t
        have o' := seq_ok hq h' t
        have E1 : Ev t q (seq q U' t) x = Ev t q (seq q U t) x :=
          funext fun m => propext (hE t (by omega) x m).symm
        have E2 : Inn t q (seq q U' t) x = Inn t q (seq q U t) x := funext fun m => propext
          ⟨fun ⟨i, a, _⟩ => by omega, fun ⟨i, a, _⟩ => by omega⟩
        have R := rw_of hq o x
        have R' := rw_of hq o' x
        rw [E1, E2] at R'
        obtain ⟨b, hb⟩ : ∃ b, U x j = b + 1 := ⟨U x j - 1, by omega⟩
        rw [hb] at i1 i2 ⊢
        have m1 := (cnt_mem o.inc x b).resolve_right fun a => a.1 i1
        have m2 := (cnt_mem o'.inc x b).resolve_left fun a => i2 a.1
        obtain ⟨a1, a2⟩ := round0 R R' (fun _ ⟨i, a, _⟩ => by omega) b (by omega) (by omega) m1.2 m2.2
        constructor
        · by_contra e
          rcases cnt_mem (seq_ok hq h (t + 1)).inc x b with e' | e'
          · exact e e'.1
          · have := e'.2; change cnt (nextU t q (seq q U t)) x (b + 1) = _ at this; 
            change _ = cnt (nextU t q (seq q U t)) x b at this; omega
        · intro e
          rcases cnt_mem (seq_ok hq h' (t + 1)).inc x b with e' | e'
          · have := e'.2; change cnt (nextU t q (seq q U' t)) x (b + 1) = cnt (nextU t q (seq q U' t)) x b + 1 at this
            omega
          · exact e'.1 e
    obtain ⟨⟨a, i1⟩, i2⟩ := key (U x j) le_rfl
    set t := U x j with ht
    have o := seq_ok hq h t
    have o' := seq_ok hq h' t
    have E1 : Ev t q (seq q U' t) x = Ev t q (seq q U t) x :=
      funext fun m => propext (hE t (by omega) x m).symm
    have E2 : Inn t q (seq q U' t) x = Inn t q (seq q U t) x := funext fun m => propext
      ⟨fun ⟨i, a, _⟩ => by omega, fun ⟨i, a, _⟩ => by omega⟩
    have R := rw_of hq o x
    have R' := rw_of hq o' x
    rw [E1, E2] at R'
    have d1 : dot t (seq q U t) x t := (dot_iff 0 x).2 ⟨a, by simp only [St]; rw [if_pos i1]; rfl⟩
    have d2 : ¬ dot t (seq q U' t) x t := fun d => by
      obtain ⟨a, e⟩ := (dot_iff 0 x).1 d
      simp only [St] at e
      split_ifs at e with e'
      · exact i2 ⟨a, e'⟩
      · omega
    have d3 : ¬ dot t (seq q U t) x (t + q - 1) := fun d => by
      rw [show t + q - 1 = t + (q - 1) by omega] at d
      obtain ⟨a, e⟩ := (dot_iff (q - 1) x).1 d
      have h7 := (inc_col (st_inc o (q - 1)) a (a := x) (b := ⟨1, by omega⟩)).2 (by simp [x0])
      have := (reg' o (q - 1) ⟨1, by omega⟩ a).2 (by have := o.hi ⟨1, by omega⟩ a; omega)
      omega
    obtain ⟨_, _, _, _, ⟨i, e, _⟩, _⟩ := resync R R' t le_rfl (by omega) d1 d2 d3
    omega
  · -- the other rows
    obtain ⟨y, hyx⟩ : ∃ y : Fin r, y.val + 1 = x.val := ⟨⟨x.val - 1, by omega⟩, by simp only; omega⟩
    have pos : 0 < U x j := by
      have := (inc_col h.inc j (a := y) (b := x)).2 (by omega); omega
    obtain ⟨b, hb⟩ : ∃ b, U x j = b + 1 := ⟨U x j - 1, by omega⟩
    have key : ∀ t, t ≤ b + 1 → Wit t q (seq q U t) (seq q U' t) y x b := by
      intro t
      induction t with
      | zero =>
        intro _
        have m1 := (cnt_mem h.inc x b).resolve_right fun a => a.1 ⟨j, hb⟩
        have m2 := (cnt_mem h'.inc x b).resolve_left fun a => hc (hb ▸ a.1)
        exact ⟨m1.2, b, le_rfl, by omega, m1.2, m2.2, fun w w1 w2 => by omega⟩
      | succ t ih =>
        intro ht
        exact wit_step hq (seq_ok hq h t) (seq_ok hq h' t) y x hyx (hE t (by omega)) b (by omega)
          (ih (by omega))
    have o := seq_ok hq h (b + 1)
    rcases cnt_mem o.inc x b with e | e
    · obtain ⟨a, e⟩ := e.1
      have := (inc_col o.inc a (a := y) (b := x)).2 (by omega)
      have := o.lo y a
      omega
    · have := (key (b + 1) le_rfl).1; have := e.2; omega
end PD

namespace PD
open OMA.S_arxiv_2508_10969_c2
variable {r c : ℕ} {t q : ℕ} {U : Gr r c}

lemma mi {a b t q : ℕ} (h1 : t ≤ a) (h2 : a < t + q) (h3 : t ≤ b) (h4 : b < t + q)
    (h : a % q = b % q) : a = b := by
  rcases le_total a b with x | x
  · have := (Nat.modEq_iff_dvd' x).1 h
    by_contra y
    have := Nat.le_of_dvd (by omega) this
    omega
  · have := (Nat.modEq_iff_dvd' x).1 h.symm
    by_contra y
    have := Nat.le_of_dvd (by omega) this
    omega

/-- the board, read through the codes -/
def Rep (t q : ℕ) (U : Gr r c) (k : ℕ) (B : Board r c q) : Prop := ∀ i j,
  (St t U k i j = 2 * (t + k) + 1 → B i j = none) ∧
  (St t U k i j ≠ 2 * (t + k) + 1 → ∃ x : Fin q, B i j = some x ∧ x.val = St t U k i j / 2 % q)

lemma rep_none {k : ℕ} {B : Board r c q} (R : Rep t q U k B) (i : Fin r) (j : Fin c) :
    B i j = none ↔ St t U k i j = 2 * (t + k) + 1 := by
  constructor
  · intro h; by_contra x
    obtain ⟨y, e, -⟩ := (R i j).2 x
    rw [h] at e; cases e
  · exact (R i j).1

lemma rep_some (h : Ok t q U) {k : ℕ} (hk : k + 1 < q) (ht : t < q) {B : Board r c q} (R : Rep t q U k B)
    (i : Fin r) (j : Fin c) :
    B i j = some (after ⟨t, ht⟩ (k + 1)) ↔ St t U k i j = 2 * (t + k) + 2 := by
  constructor
  · intro e
    have x : St t U k i j ≠ 2 * (t + k) + 1 := fun x => by rw [(R i j).1 x] at e; cases e
    obtain ⟨y, e', e''⟩ := (R i j).2 x
    rw [e] at e'
    have e3 : (after ⟨t, ht⟩ (k + 1) : Fin q).val = y.val := congrArg Fin.val (Option.some.inj e')
    rw [e''] at e3
    simp only [after] at e3
    rcases Nat.lt_or_ge (t + k) (U i j) with u | u
    · have a := (reg h k i j).1 u
      rw [a, Nat.mul_div_cancel_left _ (by norm_num)] at e3
      have := mi (t := t) (by omega) (by omega) (h.lo i j) (h.hi i j) e3
      omega
    · rcases (reg h k i j).2 u with z | ⟨m, m1, m2, z⟩
      · exact absurd z x
      · rw [z, Nat.mul_div_cancel_left _ (by norm_num)] at e3
        have := mi (t := t) (by omega) (by omega) (by omega) (by omega) e3
        omega
  · intro e
    obtain ⟨y, e', e''⟩ := (R i j).2 (by omega)
    rw [e']; congr 1; apply Fin.ext
    rw [e'', e]; simp only [after]; congr 1; omega

lemma rep (h : Ok t q U) (ht : t < q) (T : Filling r c q) (hT : ∀ i j, (T i j).val = U i j % q)
    (k : ℕ) : k < q → Rep t q U k (board ⟨t, ht⟩ T k) := by
  induction k with
  | zero =>
    intro _ i j
    have key : T i j = ⟨t, ht⟩ ↔ U i j = t := by
      rw [Fin.ext_iff, hT]
      constructor
      · intro e
        exact mi (h.lo i j) (h.hi i j) le_rfl (by omega) (by rw [e, Nat.mod_eq_of_lt ht])
      · intro e; rw [e, Nat.mod_eq_of_lt ht]
    constructor
    · intro e
      have : U i j = t := by simp only [St] at e; split_ifs at e with z <;> omega
      simp only [board]; rw [if_pos (key.2 this)]
    · intro e
      have : U i j ≠ t := fun z => e (by simp only [St]; rw [if_pos z]; rfl)
      refine ⟨T i j, ?_, ?_⟩
      · simp only [board]; rw [if_neg fun z => this (key.1 z)]
      · simp only [St]; rw [if_neg this, Nat.mul_div_cancel_left _ (by norm_num), hT]
  | succ k ih =>
    intro hk i j
    have R := ih (by omega)
    have n := rep_none R
    have s := rep_some h hk ht R
    have e : board ⟨t, ht⟩ T (k + 1) i j = slide (after ⟨t, ht⟩ (k + 1)) (board ⟨t, ht⟩ T k) i j := rfl
    have va : ∀ m, m = 2 * (t + k) + 2 → (after ⟨t, ht⟩ (k + 1) : Fin q).val = m / 2 % q := by
      intro m hm; simp only [after]; congr 1; omega
    rw [e, st_succ]
    unfold slide
    classical
    rw [if_congr (and_congr (n i j) (exists_congr fun i' => exists_congr fun j' =>
        and_congr Iff.rfl (s i' j'))) rfl (if_congr (and_congr (s i j) (exists_congr fun i' =>
        exists_congr fun j' => and_congr Iff.rfl (n i' j'))) rfl rfl)]
    rcases nx_cases (t + k) (St t U k) i j with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
    · rw [z, if_pos ⟨x, y⟩]; exact ⟨fun _ => by omega, fun _ => ⟨_, rfl, va _ rfl⟩⟩
    · rw [z, if_neg fun a => y a.2, if_neg fun a => by omega]
      exact ⟨fun _ => (n i j).2 x, fun a => absurd (by omega) a⟩
    · rw [z, if_neg fun a => by omega, if_pos ⟨x, y⟩]
      exact ⟨fun _ => rfl, fun a => absurd (by omega) a⟩
    · rw [z, if_neg fun a => by omega, if_neg fun a => y a.2]
      exact ⟨fun _ => by omega, fun _ => ⟨_, (s i j).2 x, va _ rfl⟩⟩
    · rw [z, if_neg fun a => x a.1, if_neg fun a => y a.1]
      refine ⟨fun a => ?_, fun _ => (R i j).2 x⟩
      exfalso
      rcases Nat.lt_or_ge (t + k) (U i j) with u | u
      · have := (reg h k i j).1 u; omega
      · have := (reg' h k i j).2 u; omega

lemma orbit_seq (hq : 0 < q) (h : Ok 0 q U) (T : Filling r c q) (hT : ∀ i j, (T i j).val = U i j)
    (t : ℕ) : t ≤ q → ∀ i j, (orbit T t i j).val = seq q U t i j % q := by
  induction t with
  | zero =>
    intro _ i j
    change (T i j).val = U i j % q
    rw [hT, Nat.mod_eq_of_lt (by have := h.hi i j; omega)]
  | succ t ih =>
    intro ht i j
    have o := seq_ok hq h t
    have R := rep o (by omega : t < q) (orbit T t) (ih (by omega)) (q - 1) (by omega)
    have e : orbit T (t + 1) = gromotion ⟨t, by omega⟩ (orbit T t) := by
      rw [orbit, dif_pos (by omega)]
    rw [e]
    change ((board _ _ _ i j).getD _).val = nextU t q (seq q U t) i j % q
    rcases code o i j with ⟨x, y⟩ | ⟨x, x', y⟩
    · rw [(R i j).1 x, y]; simp [Nat.mod_eq_of_lt (by omega : t < q)]
    · obtain ⟨z, z1, z2⟩ := (R i j).2 (by omega)
      rw [z1, Option.getD_some, z2, y, Nat.mul_div_cancel_left _ (by norm_num)]

lemma ev_prom (hq : 0 < q) (h : Ok 0 q U) (T : Filling r c q) (hT : ∀ i j, (T i j).val = U i j)
    (t : ℕ) (ht : t < q) (i k : ℕ) (hk : k + 1 < q) :
    Ev t q (seq q U t) i (t + k + 1) ↔ prom T i ⟨t, ht⟩ (after ⟨t, ht⟩ (k + 1)) := by
  have o := seq_ok hq h t
  have os := orbit_seq hq h T hT t (by omega)
  rw [ev_iff]
  constructor
  · rintro ⟨-, x, y, j, h1, h2, h3, h4⟩
    have R := rep o ht (orbit T t) os k (by omega)
    exact ⟨k, hk, rfl, x, y, j, h1, h2, (rep_none R x j).2 h3, (rep_some o hk ht R y j).2 h4⟩
  · rintro ⟨k', hk', e, x, y, j, h1, h2, h3, h4⟩
    have e1 : (t + (k + 1)) % q = (t + (k' + 1)) % q := congrArg Fin.val e
    have := mi (t := t) (by omega) (by omega) (by omega) (by omega) e1
    obtain rfl : k = k' := by omega
    have R := rep o ht (orbit T t) os k (by omega)
    exact ⟨hk, x, y, j, h1, h2, (rep_none R x j).1 h3, (rep_some o hk ht R y j).1 h4⟩

lemma row_le {c c' : ℕ} {f : Fin c → ℕ} {g : Fin c' → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ j, ∃ j', g j' = f j) (h' : ∀ j, ∃ j', f j' = g j) :
    c = c' ∧ ∀ (j : Fin c) (j' : Fin c'), j.val = j'.val → f j = g j' := by
  have e : Set.range f = Set.range g := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; exact h j
    · rintro ⟨j, rfl⟩; exact h' j
  have e1 : c = c' := by
    have a := Set.ncard_range_of_injective hf.injective
    have b := Set.ncard_range_of_injective hg.injective
    rw [e, b] at a; simpa using a.symm
  subst e1
  have : f = g := (StrictMono.range_inj hf hg).1 e
  exact ⟨rfl, fun j j' hj => by rw [this, Fin.ext hj]⟩
end PD

open OMA.S_arxiv_2508_10969_c2 PD in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_10969_c2.main := by
  intro r c c' q hr T T' hT hT' hE
  have hr0 : 0 < r := by omega
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have e : c = 0 := by
      by_contra x; exact (T ⟨0, hr0⟩ ⟨0, by omega⟩).elim0
    have e' : c' = 0 := by
      by_contra x; exact (T' ⟨0, hr0⟩ ⟨0, by omega⟩).elim0
    exact ⟨by omega, fun i j => (T i j).elim0⟩
  have mk : ∀ {c : ℕ} (T : Filling r c q), Increasing T → Ok 0 q (fun i j => (T i j).val) :=
    fun T h => ⟨⟨fun i a b e => h.1 i e, fun j a b e => h.2 j e⟩, fun _ _ => Nat.zero_le _,
      fun i j => by have := (T i j).2; omega⟩
  have o := mk T hT
  have o' := mk T' hT'
  have ev : ∀ t < q, ∀ i m, Ev t q (seq q (fun i j => (T i j).val) t) i m ↔
      Ev t q (seq q (fun i j => (T' i j).val) t) i m := by
    intro t ht i m
    by_cases hm : t < m ∧ m < t + q
    · obtain ⟨k, rfl⟩ : ∃ k, m = t + k + 1 := ⟨m - t - 1, by omega⟩
      rw [ev_prom hq o T (fun _ _ => rfl) t ht i k (by omega),
        ev_prom hq o' T' (fun _ _ => rfl) t ht i k (by omega)]
      exact hE _ _ _
    · exact ⟨fun a => absurd ⟨a.1, a.2.1⟩ hm, fun a => absurd ⟨a.1, a.2.1⟩ hm⟩
  have key := fun x => row_le (o.inc.1 x) (o'.inc.1 x) (rows_sub hq hr o o' ev x)
    (rows_sub hq hr o' o (fun t ht i m => (ev t ht i m).symm) x)
  exact ⟨(key ⟨0, hr0⟩).1, fun i j j' hj => Fin.ext ((key i).2 j j' hj)⟩
