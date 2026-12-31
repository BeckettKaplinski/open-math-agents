import OMAReductions.R_mo_486328_R1_H1_R1

/-! Soundness, positivity, and strict ordering of unary polynomial-factorial normal forms. -/

-- Credit: @Qwert-ly
-- Credit: @para1lel
-- Credit: @deetilya

namespace OMA.MO486328H1

open OMA.S_mo_486328

private abbrev PolynomialCode := List (ℕ × List ℕ)

private def encodeList : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun a _ r => Nat.pair a r + 1

private def encodePolynomial : PolynomialCode → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun t _ r => Nat.pair (Nat.pair t.1 (encodeList t.2)) r + 1

private noncomputable def normalForm : Term → PolynomialCode :=
  let insM (a : ℕ) : List ℕ → List ℕ :=
    List.rec (motive := fun _ => List ℕ) [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih
  let mrgM (m₁ m₂ : List ℕ) : List ℕ := m₁.foldl (fun acc a => insM a acc) m₂
  let insT (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
    @ite PolynomialCode (t.1 = 0) (Nat.decEq t.1 0) p
      (@List.rec (ℕ × List ℕ) (fun _ => PolynomialCode) [t]
        (fun (b : ℕ × List ℕ) (l ih : PolynomialCode) =>
          @ite PolynomialCode (encodeList t.2 = encodeList b.2)
            (Nat.decEq (encodeList t.2) (encodeList b.2)) ((t.1 + b.1, b.2) :: l)
            (@ite PolynomialCode (encodeList t.2 ≤ encodeList b.2)
              (Nat.decLe (encodeList t.2) (encodeList b.2)) (t :: b :: l) (b :: ih))) p)
  let addP (p₁ p₂ : PolynomialCode) : PolynomialCode := p₁.foldl (fun acc t => insT t acc) p₂
  let mulMP (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
    p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []
  let mulP (p₁ p₂ : PolynomialCode) : PolynomialCode := p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []
  let factP (p : PolynomialCode) : PolynomialCode :=
    let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
    let r := p.filter fun t => !t.2.isEmpty
    List.casesOn (motive := fun _ => PolynomialCode) r [(c.factorial, [])] fun _ _ =>
      Nat.rec [(1, [2 * encodePolynomial r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c
  Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP

private def oneVariable : Term → Prop :=
  Term.rec True True (fun i => i = 0) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) fun _ a => a

private def evaluateMonomial (atom : ℕ → ℕ → ℕ) (m : List ℕ) (n : ℕ) : ℕ :=
  (m.map (atom n)).prod

private def evaluatePolynomial (atom : ℕ → ℕ → ℕ) (p : PolynomialCode) (n : ℕ) : ℕ :=
  (p.map fun t => t.1 * evaluateMonomial atom t.2 n).sum

private def AtomEvaluation (atom : ℕ → ℕ → ℕ) : Prop :=
  (∀ n i, atom n (2 * i) = n) ∧
  ∀ n p, atom n (2 * encodePolynomial p + 1) = (evaluatePolynomial atom p n).factorial

private lemma encL_cons (a : ℕ) (l : List ℕ) :
    encodeList (a :: l) = Nat.pair a (encodeList l) + 1 := rfl

private lemma encP_cons (t : ℕ × List ℕ) (p : PolynomialCode) :
    encodePolynomial (t :: p) = Nat.pair (Nat.pair t.1 (encodeList t.2)) (encodePolynomial p) + 1 :=
  rfl

private lemma encodeList_inj : Function.Injective encodeList := by
  intro l r h
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons _ _ => simp [encodeList] at h
  | cons a l ih =>
    cases r with
    | nil => simp [encodeList] at h
    | cons b r =>
      simp only [encL_cons, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [h.1, ih h.2]

private lemma encodePolynomial_inj : Function.Injective encodePolynomial := by
  intro p q h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp [encodePolynomial] at h
  | cons t p ih =>
    cases q with
    | nil => simp [encodePolynomial] at h
    | cons b q =>
      simp only [encP_cons, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      have ht : t = b := Prod.ext h.1.1 (encodeList_inj h.1.2)
      rw [ht, ih h.2]

private lemma mem_lt_encodeList {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a < encodeList l := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [encL_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact Nat.lt_succ_of_le (Nat.left_le_pair b (encodeList l))
    · exact Nat.lt_succ_of_le (le_trans (ih h).le (Nat.right_le_pair _ _))

private lemma atom_lt_encodePolynomial {t : ℕ × List ℕ} {p : PolynomialCode} {a : ℕ}
    (ht : t ∈ p) (ha : a ∈ t.2) : a < encodePolynomial p := by
  induction p with
  | nil => cases ht
  | cons b p ih =>
    rw [encP_cons]
    rcases List.mem_cons.mp ht with h | h
    · subst b
      exact Nat.lt_succ_of_le ((mem_lt_encodeList ha).le.trans
        ((Nat.right_le_pair _ _).trans (Nat.left_le_pair _ _)))
    · exact Nat.lt_succ_of_le ((ih h).le.trans (Nat.right_le_pair _ _))

private noncomputable def decodeList (n : ℕ) : List ℕ :=
  Nat.strongRecOn (motive := fun _ => List ℕ) n fun m rec =>
    match m with
    | 0 => []
    | k + 1 => k.unpair.1 :: rec k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k))

private noncomputable def decodePolynomial (n : ℕ) : PolynomialCode :=
  Nat.strongRecOn (motive := fun _ => PolynomialCode) n fun m rec =>
    match m with
    | 0 => []
    | k + 1 =>
      ((k.unpair.1).unpair.1, decodeList (k.unpair.1).unpair.2) ::
        rec k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k))

private lemma encode_decodeList (n : ℕ) : encodeList (decodeList n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hz : decodeList 0 = [] := by unfold decodeList; rw [Nat.strongRecOn_eq]
      exact congrArg encodeList hz
    | succ k =>
      have hs : decodeList k.succ = k.unpair.1 :: decodeList k.unpair.2 := by
        unfold decodeList
        rw [Nat.strongRecOn_eq]
      rw [hs, encL_cons, ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le k)), Nat.pair_unpair]

private lemma encode_decodePolynomial (n : ℕ) : encodePolynomial (decodePolynomial n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hz : decodePolynomial 0 = [] := by unfold decodePolynomial; rw [Nat.strongRecOn_eq]
      exact congrArg encodePolynomial hz
    | succ k =>
      have hs : decodePolynomial k.succ =
          ((k.unpair.1).unpair.1, decodeList (k.unpair.1).unpair.2) ::
            decodePolynomial k.unpair.2 := by
        unfold decodePolynomial
        rw [Nat.strongRecOn_eq]
      rw [hs, encP_cons]
      dsimp only
      rw [encode_decodeList, Nat.pair_unpair, ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le k)),
        Nat.pair_unpair]

private lemma decode_encodePolynomial (p : PolynomialCode) :
    decodePolynomial (encodePolynomial p) = p :=
  encodePolynomial_inj (encode_decodePolynomial _)

private lemma decodePolynomial_atom_lt {k a : ℕ} {t : ℕ × List ℕ}
    (ht : t ∈ decodePolynomial k) (ha : a ∈ t.2) : a < k := by
  simpa only [encode_decodePolynomial] using atom_lt_encodePolynomial ht ha

private def belowCode (k : ℕ) (f : ∀ a : ℕ, a < k → ℕ) (a : ℕ) : ℕ :=
  if h : a < k then f a h else 0

private noncomputable def atom (n k : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) k fun j rec =>
    if j % 2 = 0 then n else
      (evaluatePolynomial (fun _ => belowCode j rec)
        (decodePolynomial (j / 2)) n).factorial

private lemma atom_eq (n k : ℕ) :
    atom n k = if k % 2 = 0 then n else
      (evaluatePolynomial (fun _ => belowCode k (fun a _ => atom n a))
        (decodePolynomial (k / 2)) n).factorial := by
  unfold atom
  rw [Nat.strongRecOn_eq]

private lemma atom_spec : AtomEvaluation atom := by
  constructor
  · intro n i
    rw [atom_eq, if_pos (show (2 * i) % 2 = 0 by omega)]
  · intro n p
    let k := 2 * encodePolynomial p + 1
    have hk : k % 2 ≠ 0 := by unfold k; omega
    have hd : k / 2 = encodePolynomial p := by unfold k; omega
    have he : evaluatePolynomial (fun _ => belowCode k (fun a _ => atom n a))
        (decodePolynomial (k / 2)) n = evaluatePolynomial atom (decodePolynomial (k / 2)) n := by
      unfold evaluatePolynomial
      apply congrArg (fun l : List ℕ => l.sum)
      apply List.map_congr_left
      intro t ht
      apply congrArg (t.1 * ·)
      unfold evaluateMonomial
      apply congrArg (fun l : List ℕ => l.prod)
      apply List.map_congr_left
      intro a ha
      have h := decodePolynomial_atom_lt ht ha
      unfold belowCode
      dsimp only
      rw [dif_pos (show a < k by omega)]
    change atom n k = _
    rw [atom_eq, if_neg hk, he, hd, decode_encodePolynomial]

private noncomputable def insM (a : ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih

private noncomputable def mrgM (m₁ m₂ : List ℕ) : List ℕ := m₁.foldl (fun acc a => insM a acc) m₂

private noncomputable def rawT (t : ℕ × List ℕ) : PolynomialCode → PolynomialCode :=
  @List.rec (ℕ × List ℕ) (fun _ => PolynomialCode) [t] fun b l ih =>
    if encodeList t.2 = encodeList b.2 then (t.1 + b.1, b.2) :: l
    else if encodeList t.2 ≤ encodeList b.2 then t :: b :: l else b :: ih

private noncomputable def insT (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
  if t.1 = 0 then p else rawT t p

private noncomputable def addP (p₁ p₂ : PolynomialCode) : PolynomialCode :=
  p₁.foldl (fun acc t => insT t acc) p₂

private noncomputable def mulMP (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
  p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []

private noncomputable def mulP (p₁ p₂ : PolynomialCode) : PolynomialCode :=
  p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []

private noncomputable def factP (p : PolynomialCode) : PolynomialCode :=
  let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
  let r := p.filter fun t => !t.2.isEmpty
  List.casesOn (motive := fun _ => PolynomialCode) r [(c.factorial, [])] fun _ _ =>
    Nat.rec [(1, [2 * encodePolynomial r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c

private lemma rawT_cons (t b : ℕ × List ℕ) (p : PolynomialCode) :
    rawT t (b :: p) =
      if encodeList t.2 = encodeList b.2 then (t.1 + b.1, b.2) :: p
      else if encodeList t.2 ≤ encodeList b.2 then t :: b :: p else b :: rawT t p := rfl

private abbrev Above (i : ℕ) (p : PolynomialCode) : Prop :=
  ∀ b ∈ p, i < encodeList b.2

private def Valid (p : PolynomialCode) : Prop :=
  p.Pairwise (fun a b => encodeList a.2 < encodeList b.2) ∧ ∀ a ∈ p, 0 < a.1

private lemma valid_nil : Valid [] := by simp [Valid]

private lemma valid_cons {b : ℕ × List ℕ} {p : PolynomialCode} :
    Valid (b :: p) ↔ 0 < b.1 ∧ Above (encodeList b.2) p ∧ Valid p := by
  simp only [Valid, Above, List.pairwise_cons, List.forall_mem_cons]
  tauto

private lemma valid_single {c : ℕ} (hc : 0 < c) (m : List ℕ) : Valid [(c, m)] :=
  valid_cons.mpr ⟨hc, by simp [Above], valid_nil⟩

private lemma above_rawT {i : ℕ} {t : ℕ × List ℕ} {p : PolynomialCode}
    (ht : i < encodeList t.2) (hp : Above i p) : Above i (rawT t p) := by
  induction p with
  | nil =>
    change Above i [t]
    simp [Above, ht]
  | cons b p ih =>
    obtain ⟨hb, hl⟩ := List.forall_mem_cons.mp hp
    rw [rawT_cons]
    split_ifs
    · exact List.forall_mem_cons.mpr ⟨hb, hl⟩
    · exact List.forall_mem_cons.mpr ⟨ht, hp⟩
    · exact List.forall_mem_cons.mpr ⟨hb, ih hl⟩

private lemma valid_insT (t : ℕ × List ℕ) {p : PolynomialCode} (hp : Valid p) :
    Valid (insT t p) := by
  unfold insT
  split
  · exact hp
  next h =>
    have ht := Nat.pos_of_ne_zero h
    induction p with
    | nil => exact valid_single ht t.2
    | cons b p ih =>
      obtain ⟨hb, hl, hv⟩ := valid_cons.mp hp
      rw [rawT_cons]
      split_ifs with he hle
      · exact valid_cons.mpr ⟨Nat.add_pos_left ht _, hl, hv⟩
      · have hlt := lt_of_le_of_ne hle he
        exact valid_cons.mpr ⟨ht, List.forall_mem_cons.mpr
          ⟨hlt, fun x hx => lt_trans hlt (hl x hx)⟩, hp⟩
      · exact valid_cons.mpr ⟨hb, above_rawT (lt_of_not_ge hle) hl, ih hv⟩

private lemma valid_fold (f : PolynomialCode → ℕ × List ℕ → PolynomialCode)
    (hf : ∀ p t, Valid p → Valid (f p t)) (q p : PolynomialCode) (hp : Valid p) :
    Valid (q.foldl f p) := by
  induction q generalizing p with
  | nil => exact hp
  | cons t q ih => exact ih _ (hf p t hp)

private lemma valid_addP (p q : PolynomialCode) (hq : Valid q) : Valid (addP p q) :=
  valid_fold (fun acc t => insT t acc) (fun _ t h => valid_insT t h) p q hq

private lemma valid_mulMP (t : ℕ × List ℕ) (p : PolynomialCode) : Valid (mulMP t p) :=
  valid_fold (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc)
    (fun _ _ h => valid_insT _ h) p [] valid_nil

private lemma valid_mulP (p q : PolynomialCode) : Valid (mulP p q) :=
  valid_fold (fun acc t => addP acc (mulMP t q))
    (fun acc t _ => valid_addP acc _ (valid_mulMP t q)) p [] valid_nil

section Evaluation

variable (v : ℕ → ℕ → ℕ) (n : ℕ)

private lemma evalM_cons (a : ℕ) (m : List ℕ) :
    evaluateMonomial v (a :: m) n = v n a * evaluateMonomial v m n := by
  simp [evaluateMonomial]

private lemma eval_insM (a : ℕ) (m : List ℕ) :
    evaluateMonomial v (insM a m) n = v n a * evaluateMonomial v m n := by
  induction m with
  | nil => exact evalM_cons v n a []
  | cons b l ih =>
    change evaluateMonomial v (if a ≤ b then a :: b :: l else b :: insM a l) n = _
    split
    · exact evalM_cons v n a (b :: l)
    · rw [evalM_cons, ih, evalM_cons, mul_left_comm]

private lemma eval_mrgM (l m : List ℕ) :
    evaluateMonomial v (mrgM l m) n = evaluateMonomial v l n * evaluateMonomial v m n := by
  unfold mrgM
  induction l generalizing m with
  | nil => simp [evaluateMonomial]
  | cons a l ih =>
    rw [List.foldl_cons, ih, eval_insM, evalM_cons, mul_left_comm, mul_assoc]

private lemma eval_cons (t : ℕ × List ℕ) (p : PolynomialCode) :
    evaluatePolynomial v (t :: p) n =
      t.1 * evaluateMonomial v t.2 n + evaluatePolynomial v p n := by
  simp [evaluatePolynomial]

private lemma eval_insT (t : ℕ × List ℕ) (p : PolynomialCode) :
    evaluatePolynomial v (insT t p) n =
      t.1 * evaluateMonomial v t.2 n + evaluatePolynomial v p n := by
  unfold insT
  split
  next h => rw [h, zero_mul, zero_add]
  next =>
    induction p with
    | nil => exact eval_cons v n t []
    | cons b p ih =>
      rw [rawT_cons]
      split_ifs with he
      · rw [eval_cons, eval_cons, encodeList_inj he]
        simp only [add_mul, add_assoc]
      · exact eval_cons v n t (b :: p)
      · rw [eval_cons, ih, eval_cons, add_left_comm]

private lemma eval_addP (p q : PolynomialCode) :
    evaluatePolynomial v (addP p q) n = evaluatePolynomial v p n + evaluatePolynomial v q n := by
  unfold addP
  induction p generalizing q with
  | nil => simp [evaluatePolynomial]
  | cons t p ih =>
    rw [List.foldl_cons, ih, eval_insT, eval_cons, add_left_comm, add_assoc]

private lemma eval_mulMP (t : ℕ × List ℕ) (p : PolynomialCode) :
    evaluatePolynomial v (mulMP t p) n =
      t.1 * evaluateMonomial v t.2 n * evaluatePolynomial v p n := by
  have aux (q acc : PolynomialCode) :
      evaluatePolynomial v (q.foldl (fun s b => insT (t.1 * b.1, mrgM t.2 b.2) s) acc) n =
        evaluatePolynomial v acc n + t.1 * evaluateMonomial v t.2 n * evaluatePolynomial v q n := by
    induction q generalizing acc with
    | nil => simp [evaluatePolynomial]
    | cons b q ih =>
      rw [List.foldl_cons, ih, eval_insT, eval_cons]
      simp only [eval_mrgM]
      ring
  simpa [mulMP, evaluatePolynomial] using aux p []

private lemma eval_mulP (p q : PolynomialCode) :
    evaluatePolynomial v (mulP p q) n = evaluatePolynomial v p n * evaluatePolynomial v q n := by
  have aux (l acc : PolynomialCode) :
      evaluatePolynomial v (l.foldl (fun s t => addP s (mulMP t q)) acc) n =
        evaluatePolynomial v acc n + evaluatePolynomial v l n * evaluatePolynomial v q n := by
    induction l generalizing acc with
    | nil => simp [evaluatePolynomial]
    | cons t l ih =>
      rw [List.foldl_cons, ih, eval_addP, eval_mulMP, eval_cons, add_mul, add_assoc]
  simpa [mulP, evaluatePolynomial] using aux p []

private lemma eval_split (p : PolynomialCode) :
    evaluatePolynomial v p n =
      (p.filter fun t => t.2.isEmpty).foldl (fun s t => s + t.1) 0 +
      evaluatePolynomial v (p.filter fun t => !t.2.isEmpty) n := by
  have fold (l : PolynomialCode) (s : ℕ) :
      l.foldl (fun a t => a + t.1) s = s + (l.map fun t => t.1).sum := by
    induction l generalizing s with
    | nil => simp
    | cons b l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  rw [fold, zero_add]
  induction p with
  | nil => simp [evaluatePolynomial]
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    cases m with
    | nil =>
      rw [eval_cons, ih]
      simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, evaluateMonomial, List.map_nil,
        List.prod_nil, mul_one, add_assoc]
    | cons a m =>
      rw [eval_cons, ih]
      simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, eval_cons]
      exact add_left_comm _ _ _

end Evaluation

private noncomputable def steps (r : PolynomialCode) (c : ℕ) : PolynomialCode :=
  Nat.rec [(1, [2 * encodePolynomial r + 1])]
    (fun k acc => mulP (insT (k + 1, []) r) acc) c

private lemma steps_spec (r : PolynomialCode) (c : ℕ) :
    Valid (steps r c) ∧
    ∀ n, evaluatePolynomial atom (steps r c) n = (c + evaluatePolynomial atom r n).factorial := by
  induction c with
  | zero =>
    have h0 : steps r 0 = [(1, [2 * encodePolynomial r + 1])] := rfl
    rw [h0]
    refine ⟨valid_single Nat.one_pos _, fun n => ?_⟩
    simp only [evaluatePolynomial, evaluateMonomial, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, one_mul, mul_one,
      add_zero, zero_add]
    exact atom_spec.2 n r
  | succ k ih =>
    have hs : steps r k.succ = mulP (insT (k + 1, []) r) (steps r k) := rfl
    rw [hs]
    refine ⟨valid_mulP _ _, fun n => ?_⟩
    rw [eval_mulP, eval_insT, ih.2 n]
    simp only [evaluateMonomial, List.map_nil, List.prod_nil, mul_one]
    rw [show k + 1 + evaluatePolynomial atom r n = k + evaluatePolynomial atom r n + 1
      from add_right_comm _ _ _, Nat.factorial_succ]

private lemma fact_spec (p : PolynomialCode) :
    Valid (factP p) ∧
    ∀ n, evaluatePolynomial atom (factP p) n = (evaluatePolynomial atom p n).factorial := by
  suffices aux : Valid (factP p) ∧ ∀ n, evaluatePolynomial atom (factP p) n =
      ((p.filter fun t => t.2.isEmpty).foldl (fun s t => s + t.1) 0 +
        evaluatePolynomial atom (p.filter fun t => !t.2.isEmpty) n).factorial by
    exact ⟨aux.1, fun n => (aux.2 n).trans (congrArg Nat.factorial (eval_split atom n p).symm)⟩
  dsimp only [factP]
  generalize (p.filter fun t => t.2.isEmpty).foldl (fun s t => s + t.1) 0 = c
  generalize (p.filter fun t => !t.2.isEmpty) = r
  cases r with
  | nil =>
    refine ⟨valid_single (Nat.factorial_pos c) [], fun n => ?_⟩
    change evaluatePolynomial atom [(c.factorial, [])] n =
      (c + evaluatePolynomial atom [] n).factorial
    simp [evaluatePolynomial, evaluateMonomial]
  | cons b l => exact steps_spec (b :: l) c

private lemma normal_spec (t : Term) :
    Valid (normalForm t) ∧
    ∀ n, evaluatePolynomial atom (normalForm t) n = t.eval (fun _ => n) := by
  induction t with
  | zero =>
    exact ⟨valid_nil, fun _ => rfl⟩
  | one =>
    exact ⟨valid_single Nat.one_pos [], fun _ => rfl⟩
  | var i =>
    refine ⟨valid_single Nat.one_pos [2 * i], fun n => ?_⟩
    change evaluatePolynomial atom [(1, [2 * i])] n = n
    simp [evaluatePolynomial, evaluateMonomial, atom_spec.1]
  | add l r ihl ihr =>
    have h : normalForm (.add l r) = addP (normalForm l) (normalForm r) := rfl
    rw [h]
    refine ⟨valid_addP _ _ ihr.1, fun n => ?_⟩
    simp only [eval_addP, ihl.2 n, ihr.2 n, Term.eval]
  | mul l r ihl ihr =>
    have h : normalForm (.mul l r) = mulP (normalForm l) (normalForm r) := rfl
    rw [h]
    refine ⟨valid_mulP _ _, fun n => ?_⟩
    simp only [eval_mulP, ihl.2 n, ihr.2 n, Term.eval]
  | factorial t ih =>
    have h : normalForm (.factorial t) = factP (normalForm t) := rfl
    rw [h]
    obtain ⟨hv, he⟩ := fact_spec (normalForm t)
    refine ⟨hv, fun n => ?_⟩
    simp only [he, ih.2 n, Term.eval]

end OMA.MO486328H1

open OMA.S_mo_486328 OMA.MO486328H1 in
theorem OMA.solution : OMA.R_mo_486328_R1_H1_R1.H1 := by
  change ∃ v : ℕ → ℕ → ℕ, AtomEvaluation v ∧
    ∀ t : Term, oneVariable t →
      (normalForm t).Pairwise (fun a b => encodeList a.2 < encodeList b.2) ∧
      (∀ a ∈ normalForm t, 0 < a.1) ∧
      ∀ n, evaluatePolynomial v (normalForm t) n = t.eval (fun _ => n)
  refine ⟨atom, atom_spec, fun t _ => ?_⟩
  obtain ⟨⟨hs, hp⟩, he⟩ := normal_spec t
  exact ⟨hs, hp, he⟩
