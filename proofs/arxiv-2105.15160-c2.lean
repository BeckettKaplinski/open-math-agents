import OMAStatements.S_arxiv_2105_15160_c2

open OMA.S_arxiv_2105_15160_c2

namespace Angell

/- 七值构造取自 A. J. Ghergich, How many truth values does Angell's logic of
   analytic containment need? §3. 两组布尔坐标分别记录真假和有定义性。 -/

private abbrev B := Bool × Bool

private def truth : Matrix B where
  neg := Prod.swap
  conj x y := (x.1 && y.1, x.2 || y.2)
  disj x y := (x.1 || y.1, x.2 && y.2)
  designated x := x.1 = true

private def defined : Matrix B where
  neg := Prod.swap
  conj x y := (x.1 && y.1, x.2 && y.2)
  disj x y := (x.1 && y.1, x.2 && y.2)
  designated x := x.1 = true

private def bit (a d : Bool) : K := if d then (if a then .t else .f) else .u

private def merge (x y : B) : K × K := (bit x.1 y.1, bit x.2 y.2)

private lemma merge_eval (v w : ℕ → B) (A : Formula) :
    NC.eval (fun n => merge (v n) (w n)) A =
      merge (truth.eval v A) (defined.eval w A) := by
  have hc : ∀ a b c d : B, NC.conj (merge a b) (merge c d) =
      merge (truth.conj a c) (defined.conj b d) := by decide
  have hd : ∀ a b c d : B, NC.disj (merge a b) (merge c d) =
      merge (truth.disj a c) (defined.disj b d) := by decide
  induction A with
  | var => rfl
  | neg A ih => rw [Matrix.eval, ih]; rfl
  | conj A C ih jh => rw [Matrix.eval, ih, jh]; exact hc _ _ _ _
  | disj A C ih jh => rw [Matrix.eval, ih, jh]; exact hd _ _ _ _

private lemma merge_pass (v w : ℕ → B) (A : Formula) :
    NC.designated (NC.eval (fun n => merge (v n) (w n)) A) ↔
      truth.designated (truth.eval v A) ∧ defined.designated (defined.eval w A) := by
  rw [merge_eval]
  exact (show ∀ x y : B, (merge x y).1 = .t ↔
    x.1 = true ∧ y.1 = true by decide) _ _

private lemma const_eval (b : Bool) (A : Formula) :
    truth.eval (fun _ => (b,b)) A = (b,b) ∧
    defined.eval (fun _ => (b,b)) A = (b,b) := by
  induction A <;> simp_all [Matrix.eval, truth, defined]

private lemma single {V : Type} (M : Matrix V) (A C : Formula) :
    M.Entails {A} C ↔
      ∀ v, M.designated (M.eval v A) → M.designated (M.eval v C) := by
  simp [Matrix.Entails]

-- NC 要求两个分量都通过。固定其中一个分量恒真即可单独测试另一个。
private lemma nc_split (A C : Formula) :
    NC.Entails {A} C ↔ truth.Entails {A} C ∧ defined.Entails {A} C := by
  rw [single, single, single]
  constructor
  · intro h
    constructor
    · intro v hv
      let w : ℕ → B := fun _ => (true,true)
      have hw : defined.designated (defined.eval w A) := by
        rw [(const_eval true A).2]; rfl
      exact ((merge_pass v w C).mp (h _ ((merge_pass v w A).mpr ⟨hv, hw⟩))).1
    · intro w hw
      let v : ℕ → B := fun _ => (true,true)
      have hv : truth.designated (truth.eval v A) := by
        rw [(const_eval true A).1]; rfl
      exact ((merge_pass v w C).mp (h _ ((merge_pass v w A).mpr ⟨hv, hw⟩))).2
  · rintro ⟨ht, hd⟩ u
    let v : ℕ → B := fun n => (decide ((u n).1 = .t), decide ((u n).2 = .t))
    let w : ℕ → B := fun n => (decide ((u n).1 ≠ .u), decide ((u n).2 ≠ .u))
    have he : u = fun n => merge (v n) (w n) := by
      funext n
      dsimp [v, w]
      obtain ⟨a,b⟩ := u n
      cases a <;> cases b <;> rfl
    rw [he, merge_pass, merge_pass]
    exact fun h => ⟨ht v h.1, hd w h.2⟩

private abbrev zeroPair : B := (false,false)
private def apart (x : B × B) : Prop := x.1 = zeroPair ∨ x.2 = zeroPair
private instance (x : B × B) : Decidable (apart x) := by unfold apart; infer_instance
private abbrev Seven := {x : B × B // apart x}

private def sevenM : Matrix Seven where
  neg x := ⟨(truth.neg x.val.1, defined.neg x.val.2), by
    rcases x.property with h|h
    · left; change truth.neg x.val.1 = _; rw [h]; rfl
    · right; change defined.neg x.val.2 = _; rw [h]; rfl⟩
  conj x y := ⟨(truth.conj x.val.1 y.val.1, defined.conj x.val.2 y.val.2), by
    rcases x.property with hx|hx <;> rcases y.property with hy|hy <;>
      simp [apart, truth, defined, hx, hy, zeroPair]⟩
  disj x y := ⟨(truth.disj x.val.1 y.val.1, defined.disj x.val.2 y.val.2), by
    rcases x.property with hx|hx <;> rcases y.property with hy|hy <;>
      simp [apart, truth, defined, hx, hy, zeroPair]⟩
  designated x := truth.designated x.val.1 ∨ defined.designated x.val.2

private lemma seven_pass (u : ℕ → Seven) (A : Formula) :
    sevenM.designated (sevenM.eval u A) ↔
      truth.designated (truth.eval (fun n => (u n).val.1) A) ∨
      defined.designated (defined.eval (fun n => (u n).val.2) A) := by
  have he : (sevenM.eval u A).val =
      (truth.eval (fun n => (u n).val.1) A, defined.eval (fun n => (u n).val.2) A) := by
    induction A <;> simp_all [Matrix.eval, sevenM]
  change truth.designated (sevenM.eval u A).val.1 ∨
    defined.designated (sevenM.eval u A).val.2 ↔ _
  rw [he]

-- 七值矩阵只要求一个分量通过。把另一个分量固定为恒假即可单独测试。
private lemma seven_split (A C : Formula) :
    sevenM.Entails {A} C ↔ truth.Entails {A} C ∧ defined.Entails {A} C := by
  rw [single, single, single]
  constructor
  · intro h
    constructor
    · intro v hv
      let u : ℕ → Seven := fun n => ⟨(v n, zeroPair), Or.inr rfl⟩
      have hh := (seven_pass u C).mp (h u ((seven_pass u A).mpr (.inl hv)))
      exact hh.resolve_right (by
        change ¬ defined.designated (defined.eval (fun _ => (false,false)) C)
        rw [(const_eval false C).2]; exact Bool.false_ne_true)
    · intro w hw
      let u : ℕ → Seven := fun n => ⟨(zeroPair, w n), Or.inl rfl⟩
      have hh := (seven_pass u C).mp (h u ((seven_pass u A).mpr (.inr hw)))
      exact hh.resolve_left (by
        change ¬ truth.designated (truth.eval (fun _ => (false,false)) C)
        rw [(const_eval false C).1]; exact Bool.false_ne_true)
  · rintro ⟨ht, hd⟩ u
    rw [seven_pass, seven_pass]
    exact Or.imp (ht _) (hd _)

private lemma seven_card : Fintype.card Seven = 7 := by decide

/- 下界。把两个反例拼成一个赋值，再用保持其全部指定公式的 NC 赋值作测试。 -/
private abbrev X := Formula.var 0
private abbrev P := Formula.var 1
private abbrev Q := Formula.var 2
private abbrev em (a : Formula) := a.disj a.neg
private def premises : Set Formula := {P, P.neg, P.disj Q, P.disj Q.neg}

variable {V : Type} (M : Matrix V)
private abbrev Agrees := ∀ Δ a, M.Entails Δ a ↔ NC.Entails Δ a

private lemma witnesses (h : Agrees M) :
    ∃ v : ℕ → V, M.designated (M.eval v X) ∧
      (∀ a ∈ premises, M.designated (M.eval v a)) ∧
      ¬M.designated (M.eval v (em X)) ∧ ¬M.designated (M.eval v (em Q)) := by
  have hx : ¬M.Entails {X} (em X) := by
    rw [h, single]
    intro hx
    exact (show K.u ≠ K.t by decide) (hx (fun _ => (.t,.u)) rfl)
  have hq : ¬M.Entails premises (em Q) := by
    rw [h]
    intro hq
    let w : ℕ → K × K := fun n => if n = 1 then (.t,.t) else (.f,.f)
    apply (show K.f ≠ K.t by decide)
    refine hq w ?_
    intro a ha
    simp only [premises, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rfl
  rw [single] at hx
  obtain ⟨s, hs⟩ := not_forall.mp hx
  obtain ⟨t, ht⟩ := not_forall.mp hq
  obtain ⟨hs, ns⟩ := Classical.not_imp.mp hs
  obtain ⟨ht, nt⟩ := Classical.not_imp.mp ht
  refine ⟨fun n => if n = 0 then s n else t n, hs, ?_, ns, nt⟩
  intro a ha
  have ht' := ht a ha
  simp only [premises, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> exact ht'

-- 所有保留 v 的指定公式的赋值合起来，恰好判定 v 上的指定性。
private abbrev View (v : ℕ → V) := {w : ℕ → K × K //
  ∀ a : Formula, M.designated (M.eval v a) → (NC.eval w a).1 = .t}

private lemma transfer (h : Agrees M) (v : ℕ → V) (a : Formula) :
    M.designated (M.eval v a) ↔ ∀ w : View M v, (NC.eval w.val a).1 = .t := by
  refine ⟨fun ha w => w.property a ha, fun hw => ?_⟩
  let Δ := {b | M.designated (M.eval v b)}
  have hc : NC.Entails Δ a := fun w he => hw ⟨w, he⟩
  exact (h Δ a).mpr hc v (fun _ hb => hb)

private def Ready (w : ℕ → K × K) : Prop :=
  (w 0).1 = .t ∧ w 1 = (.t,.t) ∧ (w 2).1 ≠ .u ∧ (w 2).2 ≠ .u

private lemma ready (v : ℕ → V) (hx : M.designated (M.eval v X))
    (hp : ∀ a ∈ premises, M.designated (M.eval v a)) (w : View M v) : Ready w.val := by
  have ht : w.val 1 = (.t,.t) := Prod.ext
    (w.property P (hp P (by simp [premises])))
    (w.property P.neg (hp P.neg (by simp [premises])))
  have hl : (w.val 1).1.or (w.val 2).1 = .t :=
    w.property _ (hp (P.disj Q) (by simp [premises]))
  have hr : (w.val 1).1.or (w.val 2).2 = .t :=
    w.property _ (hp (P.disj Q.neg) (by simp [premises]))
  refine ⟨w.property X hx, ht, fun hu => ?_, fun hu => ?_⟩
  · rw [ht, hu] at hl; contradiction
  · rw [ht, hu] at hr; contradiction

/- 每一坐标用两个问题识别，先看公式本身，再看它与 P 的析取。 -/
private noncomputable def tag (p z : V) : K := by
  classical
  exact if M.designated z then .t else if M.designated (M.disj p z) then .f else .u

-- f 要求始终有定义且在 Q 取 ff 时为假，u 要求在 X 取 tu 时无定义。
private def Fits (w : ℕ → K × K) (z : K) : K → Prop
  | .t => z = .t
  | .f => z ≠ .u ∧ (w 2 = (.f,.f) → z = .f)
  | .u => (w 0).2 = .u → z = .u

private lemma t_or (a : K) (h : a ≠ .u) : K.t.or a = .t := by
  cases a <;> first | rfl | contradiction

private lemma t_and (a : K) : K.t.and a = a := by cases a <;> rfl

private lemma patterns (i j : K) :
    ∃ a : Formula, ∀ w, Ready w →
      Fits w (NC.eval w a).1 i ∧ Fits w (NC.eval w a).2 j := by
  cases i <;> cases j
  · refine ⟨Q, ?_⟩
    rintro w ⟨_, _, hl, hr⟩
    exact ⟨⟨hl, fun h => congrArg Prod.fst h⟩, ⟨hr, fun h => congrArg Prod.snd h⟩⟩
  · refine ⟨X.conj Q, ?_⟩
    rintro w ⟨hx, _, hl, _⟩
    change Fits w ((w 0).1.and (w 2).1) .f ∧ Fits w ((w 0).2.or (w 2).2) .u
    rw [hx, t_and]
    exact ⟨⟨hl, fun h => congrArg Prod.fst h⟩, fun h => by rw [h]; rfl⟩
  · refine ⟨P.conj Q, ?_⟩
    rintro w ⟨_, hp, hl, hr⟩
    simp only [Matrix.eval, NC, hp, t_and, t_or _ hr, Fits]
    exact ⟨⟨hl, fun h => congrArg Prod.fst h⟩, trivial⟩
  · refine ⟨(X.conj Q).neg, ?_⟩
    rintro w ⟨hx, _, hl, _⟩
    simp only [Matrix.eval, NC, hx, t_and, Fits]
    exact ⟨fun h => by rw [h]; rfl, hl, fun h => congrArg Prod.fst h⟩
  · refine ⟨X.conj X.neg, ?_⟩
    rintro w ⟨hx, _, _, _⟩
    simp only [Matrix.eval, NC, hx, t_and, Fits]
    exact ⟨id, fun h => by rw [h]; rfl⟩
  · refine ⟨X.neg, ?_⟩
    rintro w ⟨hx, _, _, _⟩
    exact ⟨id, hx⟩
  · refine ⟨P.disj Q, ?_⟩
    rintro w ⟨_, hp, hl, hr⟩
    simp only [Matrix.eval, NC, hp, t_and, t_or _ hl, Fits]
    exact ⟨trivial, hr, fun h => congrArg Prod.snd h⟩
  · refine ⟨X, ?_⟩
    rintro w ⟨hx, _, _, _⟩
    exact ⟨hx, id⟩
  · refine ⟨P, ?_⟩
    rintro w ⟨_, hp, _, _⟩
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma fail_x (b : K) (h : K.t.or b ≠ .t) : b = .u := by
  cases b <;> first | rfl | exact (h rfl).elim

private lemma fail_q (a b : K) (ha : a ≠ .u) (hb : b ≠ .u) (h : a.or b ≠ .t) :
    (a,b) = (K.f,K.f) := by
  cases a <;> cases b <;> first | rfl | contradiction

private lemma read_tag (h : Agrees M) (v : ℕ → V) (hr : ∀ w : View M v, Ready w.val)
    (wx wq : View M v) (ux : (wx.val 0).2 = .u) (fq : wq.val 2 = (.f,.f))
    (a : Formula) (k : K) (ha : ∀ w, Ready w → Fits w (NC.eval w a).1 k) :
    tag M (v 1) (M.eval v a) = k := by
  have hw (w : View M v) := ha w.val (hr w)
  have test : M.designated (M.disj (v 1) (M.eval v a)) ↔
      ∀ w : View M v, (w.val 1).1.or (NC.eval w.val a).1 = .t :=
    transfer M h v (P.disj a)
  cases k with
  | t =>
    have ht := (transfer M h v a).mpr (fun w => hw w)
    rw [tag, if_pos ht]
  | f =>
    have hu : (NC.eval wq.val a).1 = .f := (hw wq).2 fq
    have hn : ¬M.designated (M.eval v a) := by
      intro hz
      exact (show K.f ≠ K.t by decide) (hu.symm.trans (wq.property a hz))
    have hd := test.mpr (fun w => by
      rw [(hr w).2.1]
      exact t_or _ (hw w).1)
    rw [tag, if_neg hn, if_pos hd]
  | u =>
    have hu : (NC.eval wx.val a).1 = .u := hw wx ux
    have hn : ¬M.designated (M.eval v a) := by
      intro hz
      exact (show K.u ≠ K.t by decide) (hu.symm.trans (wx.property a hz))
    have hd : ¬M.designated (M.disj (v 1) (M.eval v a)) := by
      intro hz
      have ht := test.mp hz wx
      rw [(hr wx).2.1, hu] at ht
      contradiction
    rw [tag, if_neg hn, if_neg hd]

local instance : Fintype K := ⟨{.f,.u,.t}, by intro k; cases k <;> simp⟩

private lemma lower [Fintype V] (h : Agrees M) : 9 ≤ Fintype.card V := by
  obtain ⟨v, hx, hp, nx, nq⟩ := witnesses M h
  have hr := ready M v hx hp
  obtain ⟨wx, ex⟩ := not_forall.mp (mt (transfer M h v (em X)).mpr nx)
  obtain ⟨wq, eq⟩ := not_forall.mp (mt (transfer M h v (em Q)).mpr nq)
  change (wx.val 0).1.or (wx.val 0).2 ≠ .t at ex
  rw [(hr wx).1] at ex
  have ux := fail_x _ ex
  have fq : wq.val 2 = (.f,.f) :=
    fail_q _ _ (hr wq).2.2.1 (hr wq).2.2.2 eq
  let code := fun z => (tag M (v 1) z, tag M (v 1) (M.neg z))
  have onto : Function.Surjective code := by
    rintro ⟨i,j⟩
    obtain ⟨a, ha⟩ := patterns i j
    refine ⟨M.eval v a, Prod.ext ?_ ?_⟩
    · exact read_tag M h v hr wx wq ux fq a i (fun w hw => (ha w hw).1)
    · exact read_tag M h v hr wx wq ux fq a.neg j (fun w hw => (ha w hw).2)
  calc
    9 = Fintype.card (K × K) := by rw [Fintype.card_prod]; decide
    _ ≤ Fintype.card V := Fintype.card_le_of_surjective code onto

end Angell

open Angell in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_15160_c2.main := by
  constructor
  · refine ⟨Seven, inferInstance, sevenM, seven_card, ?_⟩
    intro A C
    exact (seven_split A C).trans (nc_split A C).symm
  · intro V _ M h
    exact lower M h
