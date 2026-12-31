import OMAStatements.S_oeis_a357314_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a357314_c2

abbrev B (n : ℕ) : List ℕ := a305393Block n

def Q : ℕ → List ℕ
  | 0 => []
  | n + 1 => a305393Block n ++ Q n

lemma B_rec (n : ℕ) : B (n+3) = B (n+2) ++ (B (n+1) ++ B n) := by
  simp [B, a305393Block, triWord]

lemma Q_succ (n : ℕ) : Q (n+1) = B n ++ Q n := rfl

lemma Q3 (n : ℕ) : Q (n+3) = B (n+3) ++ Q n := by
  rw [B_rec, Q_succ, Q_succ, Q_succ]; simp

lemma Q_pre : ∀ n, Q n <+: Q (n+1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    rw [Q_succ (n+3)]
    conv_lhs => rw [Q3]
    exact (List.prefix_append_right_inj _).2
      ((Q_pre n).trans ((Q_pre (n+1)).trans (Q_pre (n+2))))

lemma Q_mono {m n : ℕ} (h : m ≤ n) : Q m <+: Q n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (Q_pre _)

def q (n : ℕ) : ℕ := (Q n).length
def s (n : ℕ) : ℕ := (B n).length
def W (i : ℕ) : ℕ := (Q (i+1)).getD i 0

lemma s_rec (n : ℕ) : s (n+3) = s (n+2) + s (n+1) + s n := by
  unfold s; rw [B_rec]; simp; omega

lemma s_ge : ∀ n, n + 1 ≤ s n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have := s_ge n
    have := s_ge (n+1)
    have := s_ge (n+2)
    rw [s_rec]; omega

lemma q_succ (n : ℕ) : q (n+1) = s n + q n := by
  unfold q s; rw [Q_succ]; simp

lemma q3 (n : ℕ) : q (n+3) = s (n+3) + q n := by
  unfold q s; rw [Q3]; simp

lemma q_ge (n : ℕ) : n ≤ q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [q_succ]; have := s_ge n; omega

lemma q_mono {m n : ℕ} (h : m ≤ n) : q m ≤ q n := (Q_mono h).length_le

lemma pre_get {X Y : List ℕ} (h : X <+: Y) {i : ℕ} (hi : i < X.length) : X[i]? = Y[i]? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hi]

lemma Qget {n i : ℕ} (hi : i < q n) : (Q n)[i]? = some (W i) := by
  have h2 : i < q (i+1) := by have := q_ge (i+1); omega
  have e : (Q (i+1))[i]? = some (W i) := by
    unfold W q at *
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  rw [← e]
  rcases le_total n (i+1) with h | h
  · exact pre_get (Q_mono h) hi
  · exact (pre_get (Q_mono h) h2).symm

lemma per {n i : ℕ} (hi : i < q n) : W (i + s n) = W i := by
  have h1 : i + s n < q (n+1) := by rw [q_succ]; omega
  have e1 := Qget h1
  have e2 := Qget hi
  rw [Q_succ, List.getElem?_append_right (by unfold s; omega)] at e1
  have : i + s n - (B n).length = i := by unfold s; omega
  rw [this, e2] at e1
  exact (Option.some.inj e1).symm

def PP (L : ℕ) : Prop := ∀ i < L, W i = W (L - 1 - i)

lemma PPq : ∀ n, PP (q n) := by
  intro n
  induction n with
  | zero => unfold PP; decide
  | succ n ih =>
    match n, ih with
    | 0, _ => unfold PP; decide
    | 1, _ => unfold PP; decide
    | 2, _ => unfold PP; decide
    | k+3, ih =>
      have h3 := q3 k
      have hs := q_succ (k+3)
      have key : ∀ i < q (k+3), W i = W (q (k+3+1) - 1 - i) := by
        intro i hi
        rw [ih i hi]
        have : q (k+3+1) - 1 - i = (q (k+3) - 1 - i) + s (k+3) := by omega
        rw [this, per (by omega)]
      intro i hi
      by_cases h : i < q (k+3)
      · exact key i h
      · have := key (q (k+3+1) - 1 - i) (by omega)
        rw [this]; congr 1; omega

lemma two : ∀ n, (n % 3 = 0 → W (q n) = 1 ∧ W (q n + 1) = 2) ∧
    (n % 3 = 1 → W (q n) = 2 ∧ W (q n + 1) = 1) ∧
    (n % 3 = 2 → W (q n) = 1 ∧ W (q n + 1) = 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have h := two n
    have h3 := q3 n
    have hs := s_ge (n+3)
    have e1 : W (q (n+3)) = W (q n) := by
      rw [← per (n := n+3) (i := q n) (by omega)]; congr 1; omega
    have e2 : W (q (n+3) + 1) = W (q n + 1) := by
      rw [← per (n := n+3) (i := q n + 1) (by omega)]; congr 1; omega
    rw [e1, e2, Nat.add_mod_right]; exact h

lemma cls_base : ∀ L ≤ 7, PP L → L = q 0 ∨ L = q 1 ∨ L = q 2 ∨ L = q 3 := by
  unfold PP; decide

lemma cls : ∀ n L, L ≤ q (n+3) → PP L → ∃ j ≤ n+3, L = q j := by
  intro n
  induction n with
  | zero =>
    intro L hL hP
    rcases cls_base L hL hP with h | h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  | succ k ih =>
    intro L hL hP
    by_cases h1 : L ≤ q (k+3)
    · obtain ⟨j, hj, e⟩ := ih L h1 hP
      exact ⟨j, by omega, e⟩
    by_cases h2 : L = q (k+1+3)
    · exact ⟨_, le_rfl, h2⟩
    exfalso
    have hq : q (k+1+3) = s (k+3) + q (k+3) := q_succ (k+3)
    have h3 := q3 k
    have hpq := PPq (k+3)
    have hP' : PP (2 * q (k+3) - L) := by
      intro i hi
      rw [hpq i (by omega), hP _ (by omega), hpq _ (by omega)]
      congr 1; omega
    obtain ⟨j, hj, e⟩ := ih _ (by omega) hP'
    have hjn : j ≠ k+3 := by rintro rfl; omega
    by_cases h4 : L = q (k+3) + 1
    · have := q_mono (show j ≤ k+2 by omega)
      have h5 : q (k+3) = s (k+2) + q (k+2) := q_succ (k+2)
      have := s_ge (k+2)
      omega
    have e1 : W (q (k+3)) = W (q j) := by
      rw [hP _ (by omega), hpq _ (by omega)]; congr 1; omega
    have e2 : W (q (k+3) + 1) = W (q j + 1) := by
      rw [hP _ (by omega), hpq _ (by omega)]; congr 1; omega
    have t1 := two (k+3)
    have t2 := two j
    rw [e1, e2] at t1
    have hm : j % 3 = (k+3) % 3 := by omega
    have := q_mono (show j ≤ k by omega)
    omega

lemma Qpal (n : ℕ) : (Q n).reverse = Q n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < q n
  · rw [List.getElem?_reverse hi, Qget hi]
    have := Qget (n := n) (i := q n - 1 - i) (by omega)
    unfold q at this
    rw [this, PPq n i hi]; rfl
  · rw [List.getElem?_eq_none (by simp; unfold q at hi; omega),
      List.getElem?_eq_none (by unfold q at hi; omega)]

lemma PP_of {n L : ℕ} (hL : L ≤ q n) (h : ((Q n).take L).reverse = (Q n).take L) : PP L := by
  intro i hi
  have hl : ((Q n).take L).length = L := by simp; exact hL
  have g : ∀ j < L, ((Q n).take L)[j]? = some (W j) := by
    intro j hj
    rw [List.getElem?_take_of_lt hj, Qget (by omega)]
  have h1 := g i hi
  rw [← h, List.getElem?_reverse (by omega), hl, g _ (by omega)] at h1
  exact (Option.some.inj h1).symm

lemma Bdig (n : ℕ) : ∀ x ∈ B n, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [B, a305393Block, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  split_ifs <;> simp

lemma dK {X : List ℕ} (h : ∀ x ∈ X, x = 1 ∨ x = 2) : Nat.digits 10 (Nat.ofDigits 10 X) = X := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl; rcases h l hl with h | h <;> omega
  · intro hne; rcases h _ (List.getLast_mem hne) with h | h <;> omega

lemma lt_of_len {x y : ℕ} (h : (Nat.digits 10 x).length < (Nat.digits 10 y).length) : x < y := by
  by_contra hc
  have := Nat.le_length_digits_le 10 y x (by omega)
  omega

lemma nth_one {p : ℕ → Prop} {y0 z : ℕ} (hz : p z) (hy : p y0) (hlt : y0 < z)
    (hu : ∀ y < z, p y → y = y0) : Nat.nth p 1 = z := by
  classical
  have hc : Nat.count p z = 1 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
    refine ⟨y0, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hu y h1 h2
    · rintro rfl; exact ⟨hlt, hy⟩
  rw [← hc]; exact Nat.nth_count hz

def Ad (m k : ℕ) : Prop := Nat.ofDigits 10 (B m) < k ∧
  (Q (m+1) ++ (Nat.digits 10 k).reverse).reverse = Q (m+1) ++ (Nat.digits 10 k).reverse

lemma Ad_of {m j : ℕ} {X : List ℕ} (hX : ∀ x ∈ X, x = 1 ∨ x = 2)
    (e : Q (m+1) = X ++ Q j) (hl : s m < X.length) : Ad m (Nat.ofDigits 10 X) := by
  constructor
  · apply lt_of_len
    rw [dK hX, dK (Bdig m)]; exact hl
  · rw [dK hX, e]; simp [Qpal]

lemma Ad_char {m k : ℕ} (h : Ad m k) (hl : (Nat.digits 10 k).length ≤ q (m+1)) :
    Nat.digits 10 k = (Q (m+1)).take (Nat.digits 10 k).length ∧
    PP (q (m+1) - (Nat.digits 10 k).length) := by
  obtain ⟨_, h⟩ := h
  generalize Nat.digits 10 k = D at *
  rw [List.reverse_append, List.reverse_reverse, Qpal] at h
  have h1 : D = (Q (m+1)).take D.length := by
    have := congrArg (List.take D.length) h
    rw [List.take_left, List.take_append_of_le_length hl] at this
    exact this
  refine ⟨h1, ?_⟩
  have h2 : Q (m+1) = D ++ (Q (m+1)).drop D.length := by
    conv_lhs => rw [← List.take_append_drop D.length (Q (m+1)), ← h1]
  generalize hR : (Q (m+1)).drop D.length = R at h2
  have h3 : Q (m+1) = R ++ D.reverse := by
    have h' := h
    conv_rhs at h' => rw [h2, List.append_assoc]
    exact List.append_cancel_left h'
  have h4 : Q (m+1) = R.reverse ++ D.reverse := by
    rw [← Qpal, h2]; simp
  have h5 : R.reverse = R := List.append_cancel_right (h4.symm.trans h3)
  have hRl : R.length = q (m+1) - D.length := by rw [← hR]; simp [q]
  apply PP_of (n := m+1) (by omega)
  rw [← hRl]
  have : (Q (m+1)).take R.length = R := by rw [h3]; simp
  rw [this, h5]

lemma nthAd : ∀ m, Nat.nth (Ad m) 1 = Nat.ofDigits 10 (B (m+1))
  | 0 => by
    apply nth_one (y0 := 11)
    · unfold Ad; decide +kernel
    · unfold Ad; decide +kernel
    · decide +kernel
    · unfold Ad; decide +kernel
  | 1 => by
    apply nth_one (y0 := 121)
    · unfold Ad; decide +kernel
    · unfold Ad; decide +kernel
    · decide +kernel
    · unfold Ad; decide +kernel
  | m + 2 => by
    have e0 : Q (m+2+1) = B (m+2) ++ Q (m+2) := rfl
    have e1 : Q (m+2+1) = (B (m+2) ++ B (m+1)) ++ Q (m+1) := by
      rw [Q_succ, Q_succ]; simp
    have e2 : Q (m+2+1) = B (m+3) ++ Q m := Q3 m
    have d1 : ∀ x ∈ B (m+2) ++ B (m+1), x = 1 ∨ x = 2 := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact Bdig _ x h
      · exact Bdig _ x h
    have l1 : (B (m+2) ++ B (m+1)).length = s (m+2) + s (m+1) := by simp [s]
    have s0 := s_ge m
    have s1 := s_ge (m+1)
    have sr := s_rec m
    have q0 : q (m+2+1) = s (m+2) + q (m+2) := q_succ _
    have q1 : q (m+2) = s (m+1) + q (m+1) := q_succ _
    have q2 : q (m+1) = s m + q m := q_succ _
    apply nth_one (y0 := Nat.ofDigits 10 (B (m+2) ++ B (m+1)))
    · exact Ad_of (Bdig _) e2 (by change _ < s (m+3); omega)
    · exact Ad_of d1 e1 (by omega)
    · apply lt_of_len
      rw [dK d1, dK (Bdig _), l1]; change _ < s (m+3); omega
    · intro y hy hA
      have u1 := Nat.le_length_digits_le 10 _ _ hy.le
      have u2 := Nat.le_length_digits_le 10 _ _ hA.1.le
      rw [dK (Bdig _)] at u1 u2
      change _ ≤ s (m+3) at u1
      change s (m+2) ≤ _ at u2
      obtain ⟨c1, c2⟩ := Ad_char hA (by omega)
      have cc : ∃ j ≤ m+3, q (m+2+1) - (Nat.digits 10 y).length = q j :=
        cls m _ (Nat.sub_le _ _) c2
      obtain ⟨j, hj, e⟩ := cc
      have fin : ∀ X : List ℕ, ∀ i, Q (m+2+1) = X ++ Q i →
          (Nat.digits 10 y).length = X.length → y = Nat.ofDigits 10 X := by
        intro X i hX hlen
        rw [hlen, hX, List.take_left] at c1
        rw [← c1, Nat.ofDigits_digits]
      have j1 : j < m + 3 := by
        by_contra hc
        have hj' : j = m + 2 + 1 := by omega
        rw [hj'] at e
        have := s_ge (m+2)
        omega
      have j2 : m ≤ j := by
        by_contra hc
        have a1 := q_mono (show j + 1 ≤ m by omega)
        have a2 := q_succ j
        have a3 := s_ge j
        omega
      have hjj : j = m ∨ j = m+1 ∨ j = m+2 := by omega
      rcases hjj with h | h | h
      · rw [h] at e
        exact absurd (fin _ _ e2 (by change _ = s (m+3); omega)) hy.ne
      · rw [h] at e
        exact fin _ _ e1 (by omega)
      · rw [h] at e
        exact absurd (fin _ _ e0 (by change _ = s (m+2); omega)) hA.1.ne'

lemma inv (m : ℕ) : concat (terms m) = Q (m+1) ∧
    (terms m).getLastD 0 = Nat.ofDigits 10 (B m) := by
  induction m with
  | zero =>
    constructor
    · change concat [1] = _
      decide +kernel
    · change [1].getLastD 0 = _
      decide +kernel
  | succ m ih =>
    have hp : Admissible (terms m) = Ad m := by
      funext k
      unfold Admissible Ad
      rw [ih.2, ← ih.1]
      simp [concat, dstr]
    have ht : terms (m+1) = terms m ++ [Nat.ofDigits 10 (B (m+1))] := by
      rw [← nthAd m, ← hp]; rfl
    rw [ht]
    constructor
    · have : concat (terms m ++ [Nat.ofDigits 10 (B (m+1))]) =
          concat (terms m) ++ (B (m+1)).reverse := by
        simp only [concat, dstr, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [dK (Bdig _)]
      rw [this, ih.1, ← Qpal (m+1+1), Q_succ (m+1), List.reverse_append, Qpal]
    · simp

lemma s_trib : ∀ n, s n = trib (n+3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    rw [s_rec, s_trib n, s_trib (n+1), s_trib (n+2)]; rfl

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a357314_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold OMA.S_oeis_a357314_c2.a
    rw [Nat.add_sub_cancel, (inv m).2, dK (Bdig m)]
    exact s_trib m
  · intro i
    refine ⟨W i, ?_, ?_⟩
    · intro n hn
      have h1 := s_ge n
      have h2 : i < q (n+1) := by rw [q_succ]; omega
      rw [← Qget h2]
      exact pre_get (List.prefix_append _ _) (by change i < s n; omega)
    · intro m hm
      rw [(inv m).1]
      exact Qget (by have := q_ge (m+1); omega)
