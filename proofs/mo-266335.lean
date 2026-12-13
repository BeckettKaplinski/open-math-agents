import OMAStatements.S_mo_266335

/-!
The universal quotient is taken on the small set of trees at each
context. Semantic equality is a Prop even though the test monads
range over a larger universe. The resulting monad is presented by
the original (small) data.
-/

noncomputable section
open OMA.S_mo_266335

namespace OMA.SmallMon

variable {M N P : KMonad} {S : Sig} {D : Data} {X Y Z : Type}

lemma arrExt {f g : Arr M N} (h : ∀ (X : Type) (x : M.obj X), f.run x = g.run x) :
    f = g := by
  cases f with
  | mk u u₁ u₂ =>
    cases g with
    | mk v v₁ v₂ =>
      have e : @u = @v := by funext X x; exact h X x
      cases e
      rfl

lemma mapsTree (f : Arr M N) (a : Act S M) (b : Act S N)
    (h : ∀ i, f.run (a i) = b i) (t : Tree S X) :
    f.run (interp a t) = interp b t := by
  induction t with
  | var x => exact f.unit x
  | node s k ih =>
    rw [interp,interp,f.comp,h]
    exact congrArg (N.bind (b s)) (funext ih)

lemma genExt {a : Act D.sig M} (ha : Presents D M a) (f g : Arr M N)
    (h : ∀ s, f.run (a s) = g.run (a s)) : f = g := by
  apply arrExt
  intro X x
  obtain ⟨t,rfl⟩ := ha.2.1 X x
  let b : Act D.sig N := fun i => g.run (a i)
  exact (mapsTree f a b h t).trans (mapsTree g a b (fun _ => rfl) t).symm

def substTree (k : X → Tree S Y) : Tree S X → Tree S Y
  | .var x => k x
  | .node s f => .node s (fun i => substTree k (f i))

lemma substEval (a : Act S M) (k : X → Tree S Y) (t : Tree S X) :
    interp a (substTree k t) = M.bind (interp a t) (fun x => interp a (k x)) := by
  induction t with
  | var x => exact (M.left x (fun i => interp a (k i))).symm
  | node s f ih =>
    rw [substTree,interp,interp,M.assoc]
    exact congrArg (M.bind (a s)) (funext ih)

def semantics (D : Data) (X : Type) : Setoid (Tree D.sig X) where
  r t u := ∀ (M : KMonad) (a : Act D.sig M), Meets D a → interp a t = interp a u
  iseqv := ⟨fun _ _ _ _ => rfl,fun h M a ha => (h M a ha).symm,
    fun h e M a ha => (h M a ha).trans (e M a ha)⟩

abbrev Q (D : Data) (X : Type) := Quotient (semantics D X)

def proj (D : Data) (t : Tree D.sig X) : Q D X := Quotient.mk _ t

def observe (D : Data) (a : Act D.sig M) (x : Q D X) : M.obj X := interp a x.out

lemma readProj (a : Act D.sig M) (ha : Meets D a) (t : Tree D.sig X) :
    observe D a (proj D t) = interp a t :=
  (Quotient.exact (Quotient.out_eq (proj D t))) M a ha

lemma detected {x y : Q D X}
    (h : ∀ (M : KMonad) (a : Act D.sig M), Meets D a →
      observe D a x = observe D a y) : x = y := by
  exact (Quotient.out_eq x).symm.trans ((Quotient.sound h).trans (Quotient.out_eq y))

def qRet (D : Data) (x : X) : Q D X := proj D (.var x)
def qBind (D : Data) (x : Q D X) (f : X → Q D Y) : Q D Y :=
  proj D (substTree (fun y => (f y).out) x.out)

lemma readRet (a : Act D.sig M) (ha : Meets D a) (x : X) :
    observe D a (qRet D x) = M.ret x :=
  readProj a ha (.var x)

lemma readBind (a : Act D.sig M) (ha : Meets D a) (x : Q D X) (k : X → Q D Y) :
    observe D a (qBind D x k) = M.bind (observe D a x) (fun i => observe D a (k i)) := by
  rw [qBind,readProj a ha,substEval]
  rfl

def syntactic (D : Data) : KMonad where
  obj := Q D
  ret := qRet D
  bind := qBind D
  left := by
    intro X Y x f
    apply detected
    intro M a ha
    rw [readBind a ha, readRet a ha, M.left]
  right := by
    intro X t
    apply detected
    intro M a ha
    simp only [readBind a ha, readRet a ha,M.right]
  assoc := by
    intro X Y Z t f g
    apply detected
    intro M a ha
    simp only [readBind a ha,M.assoc]

def generic (D : Data) : Act D.sig (syntactic D) :=
  fun i => proj D (.node i .var)

def reading (a : Act D.sig M) (ha : Meets D a) : Arr (syntactic D) M where
  run := observe D a
  unit := readRet a ha
  comp := readBind a ha

lemma readGeneric (a : Act D.sig M) (ha : Meets D a) (i : D.sig.op) :
    (reading a ha).run (generic D i) = a i := by
  change observe D a (proj D (.node i .var)) = _
  rw [readProj a ha,interp]
  simpa only [interp] using M.right (a i)

lemma computed (t : Tree D.sig X) : interp (generic D) t = proj D t := by
  apply detected
  intro M a ha
  exact (mapsTree (reading a ha) _ a (readGeneric a ha) t).trans (readProj a ha t).symm

lemma freeQuot (D : Data) : Presents D (syntactic D) (generic D) := by
  have sound : Meets D (generic D) := by
    intro r
    rw [computed,computed]
    exact Quotient.sound (fun M a ha => ha r)
  have generated (X : Type) (x : Q D X) : ∃ t : Tree D.sig X, interp (generic D) t = x :=
    ⟨x.out,(computed _).trans (Quotient.out_eq x)⟩
  refine ⟨sound,generated,?_⟩
  intro M a ha
  refine ⟨reading a ha,readGeneric a ha,fun f hf => ?_⟩
  apply arrExt
  intro X x
  obtain ⟨t,rfl⟩ := generated X x
  exact (mapsTree f _ a hf t).trans (mapsTree (reading a ha) _ a (readGeneric a ha) t).symm

/- For a polynomial carrier each value is uniquely a shape and a
labeling. Its multiplication is determined by one output labeling for
each two-level shape. Use these tables themselves as the equations. -/

abbrev Rows (S : Sig) := Option (Σ s : S.op, S.ar s → S.op)

def context (S : Sig) : Rows S → Type
  | none => Unit
  | some p => Σ i : S.ar p.1, S.ar (p.2 i)

def sample (S : Sig) : (r : Rows S) → Tree S (context S r)
  | none => .var ()
  | some p => .node p.1 (fun i => .node (p.2 i) (fun j => .var ⟨i,j⟩))

abbrev Label (S : Sig) (X : Type) := Σ s : S.op, S.ar s → X

def leafRow (w : Label S X) : Tree S X := .node w.1 (fun i => .var (w.2 i))

lemma interpRow (a : Act S M) (w : Label S X) : interp a (leafRow w) = flat a w := rfl

def rename (M : KMonad) (t : M.obj X) (f : X → Y) : M.obj Y :=
  M.bind t (fun i => M.ret (f i))

lemma renameFlat (a : Act S M) (w : Label S X) (f : X → Y) :
    rename M (flat a w) f = flat a ⟨w.1,fun i => f (w.2 i)⟩ := by
  simp only [flat,rename,M.assoc,M.left]

lemma renameSample (a : Act S M) (s : S.op) (p : S.ar s → S.op)
    (f : (Σ i : S.ar s, S.ar (p i)) → X) :
    rename M (interp a (sample S (some ⟨s,p⟩))) f =
      M.bind (a s) (fun i => flat a ⟨p i,fun j => f ⟨i,j⟩⟩) := by
  simp only [rename,sample,interp,M.assoc,flat]
  apply congrArg (M.bind (a s))
  funext i
  apply congrArg (M.bind (a (p i)))
  funext j
  exact M.left ⟨i,j⟩ (fun z => M.ret (f z))

lemma bindFlat (a : Act S M) (s : S.op) (f : S.ar s → X) (k : X → M.obj Y) :
    M.bind (flat a ⟨s,f⟩) k = M.bind (a s) (fun i => k (f i)) := by
  simp only [flat,M.assoc,M.left]

section Polynomial
variable (a : Act S M) (h : ∀ X : Type, Function.Bijective (flat a (X := X)))

def select (x : M.obj X) : Label S X := ((h X).surjective x).choose

lemma selected (x : M.obj X) : flat a (select a h x) = x := ((h X).surjective x).choose_spec

def table : Data where
  sig := S
  eqn := Rows S
  vars := context S
  lhs := sample S
  rhs := fun r => leafRow (select a h (interp a (sample S r)))

def transcribe (b : Act S N) (x : M.obj X) : N.obj X := flat b (select a h x)

lemma onFlat (b : Act S N) (w : Label S X) : transcribe a h b (flat a w) = flat b w :=
  congrArg (flat b) ((h X).injective (selected a h (flat a w)))

lemma natural (b : Act S N) (x : M.obj X) (f : X → Y) :
    transcribe a h b (rename M x f) = rename N (transcribe a h b x) f := by
  obtain ⟨w,rfl⟩ := (h X).surjective x
  rw [renameFlat,onFlat,onFlat,renameFlat]

lemma onSymbol (b : Act S N) (s : S.op) : transcribe a h b (a s) = b s := by
  have e := onFlat a h b (X := S.ar s) ⟨s,id⟩
  simpa only [flat,id,M.right,N.right] using e

lemma onSample (b : Act S N) (hb : Meets (table a h) b) (r : Rows S) :
    transcribe a h b (interp a (sample S r)) = interp b (sample S r) := (hb r).symm

lemma onUnit (b : Act S N) (hb : Meets (table a h) b) (x : X) :
    transcribe a h b (M.ret x) = N.ret x := by
  have eq : transcribe a h b (M.ret ()) = N.ret () := onSample a h b hb none
  have e := natural a h b (M.ret ()) (fun _ => x)
  rw [eq] at e
  simpa only [rename,M.left,N.left] using e

lemma onNode (b : Act S N) (hb : Meets (table a h) b)
    (s : S.op) (k : S.ar s → M.obj X) :
    transcribe a h b (M.bind (a s) k) =
      N.bind (b s) (fun i => transcribe a h b (k i)) := by
  let w (i : S.ar s) := select a h (k i)
  let p (i : S.ar s) := (w i).1
  let f (z : Σ i : S.ar s, S.ar (p i)) := (w z.1).2 z.2
  have eq := natural a h b (interp a (sample S (some ⟨s,p⟩))) f
  rw [onSample a h b hb,renameSample,renameSample] at eq
  have repl : (fun i => flat a ⟨p i,fun j => f ⟨i,j⟩⟩) = k := by
    funext i
    exact selected a h (k i)
  rw [repl] at eq
  exact eq

def tableMap (b : Act S N) (hb : Meets (table a h) b) : Arr M N where
  run := transcribe a h b
  unit := onUnit a h b hb
  comp := by
    intro X Y t k
    obtain ⟨⟨s,f⟩,rfl⟩ := (h X).surjective t
    rw [bindFlat,onFlat,bindFlat,onNode a h b hb]

lemma tablePresents : Presents (table a h) M a := by
  refine ⟨?_,?_,?_⟩
  · intro r
    exact (selected a h (interp a (sample S r))).symm
  · intro X x
    exact ⟨leafRow (select a h x),selected a h x⟩
  · intro N b hb
    refine ⟨tableMap a h b hb,onSymbol a h b,fun f hf => ?_⟩
    apply arrExt
    intro X x
    obtain ⟨w,rfl⟩ := (h X).surjective x
    exact (mapsTree f a b hf (leafRow w)).trans (onFlat a h b w).symm

end Polynomial

/- Coproduct all the operation symbols. Copy each equation, and
equate each source symbol with a target term for its image along
each edge. Only a small set of such choices is needed. -/

section Assembly

variable {G : Graph} {d : G.V → Data} {g : ∀ i, Act (d i).sig (G.obj i)}

abbrev bigSig {G : Graph} (d : G.V → Data) : Sig where
  op := Σ i, (d i).sig.op
  ar := fun x => (d x.1).sig.ar x.2

def incl (d : G.V → Data) (i : G.V) : Tree (d i).sig X → Tree (bigSig (G := G) d) X
  | .var x => .var x
  | .node s k => .node ⟨i,s⟩ (fun j => incl d i (k j))

def part (b : Act (bigSig (G := G) d) N) (i : G.V) : Act (d i).sig N :=
  fun s => b ⟨i,s⟩

lemma evalIncl (b : Act (bigSig (G := G) d) N) (i : G.V) (u : Tree (d i).sig X) :
    interp b (incl (G := G) d i u) = interp (part (G := G) b i) u := by
  induction u with
  | var x => rfl
  | node s k ih =>
    exact congrArg (N.bind (b ⟨i,s⟩)) (funext ih)

abbrev RowsAt (G : Graph) (d : G.V → Data) :=
  (Σ i, (d i).eqn) ⊕ (Σ i j, G.E i j × (d i).sig.op)

def inputs (G : Graph) (d : G.V → Data) : RowsAt G d → Type
  | .inl ⟨i,r⟩ => (d i).vars r
  | .inr ⟨i,_,_,s⟩ => (d i).sig.ar s

def symbol (S : Sig) (s : S.op) : Tree S (S.ar s) := .node s .var

lemma evalSymbol (a : Act S M) (s : S.op) : interp a (symbol S s) = a s := M.right (a s)

variable (hp : ∀ i, Presents (d i) (G.obj i) (g i))

def imageTerm (i j : G.V) (e : G.E i j) (s : (d i).sig.op) :
    Tree (d j).sig ((d i).sig.ar s) :=
  ((hp j).2.1 _ ((G.map i j e).run (g i s))).choose

lemma imageCorrect (i j : G.V) (e : G.E i j) (s : (d i).sig.op) :
    interp (g j) (imageTerm hp i j e s) = (G.map i j e).run (g i s) :=
  ((hp j).2.1 _ ((G.map i j e).run (g i s))).choose_spec

def joint (G : Graph) (d : G.V → Data) (g : ∀ i, Act (d i).sig (G.obj i))
    (hp : ∀ i, Presents (d i) (G.obj i) (g i)) : Data where
  sig := bigSig (G := G) d
  eqn := RowsAt G d
  vars := inputs G d
  lhs
    | .inl ⟨i,r⟩ => incl (G := G) d i ((d i).lhs r)
    | .inr ⟨i,_,_,s⟩ => symbol (bigSig (G := G) d) ⟨i,s⟩
  rhs
    | .inl ⟨i,r⟩ => incl (G := G) d i ((d i).rhs r)
    | .inr ⟨i,j,e,s⟩ => incl (G := G) d j (imageTerm hp i j e s)

def joinAct (g : ∀ i, Act (d i).sig (G.obj i)) (f : ∀ i, Arr (G.obj i) N) :
    Act (bigSig (G := G) d) N :=
  fun z => (f z.1).run (g z.1 z.2)

lemma fromCone (f : ∀ i, Arr (G.obj i) N) (hf : Cone G f) :
    Meets (joint G d g hp) (joinAct g f) := by
  let a := joinAct g f
  have eval (i : G.V) (X : Type) (t : Tree (d i).sig X) :
      interp a (incl (G := G) d i t) = (f i).run (interp (g i) t) :=
    (evalIncl a i t).trans (mapsTree (f i) _ _ (fun _ => rfl) t).symm
  rintro (⟨i,r⟩ | ⟨i,j,e,s⟩)
  · change interp a (incl (G := G) d i ((d i).lhs r)) =
      interp a (incl (G := G) d i ((d i).rhs r))
    rw [eval,eval,(hp i).1 r]
  · change interp a (symbol (bigSig (G := G) d) ⟨i,s⟩) =
      interp a (incl (G := G) d j (imageTerm hp i j e s))
    rw [evalSymbol,eval,imageCorrect]
    exact congrArg (fun u : Arr (G.obj i) N => u.run (g i s)) (hf i j e).symm

lemma toCone (b : Act (bigSig (G := G) d) N) (hb : Meets (joint G d g hp) b) :
    ∃ f : ∀ i, Arr (G.obj i) N, Cone G f ∧
      ∀ i s, (f i).run (g i s) = b ⟨i,s⟩ := by
  have valid (i : G.V) : Meets (d i) (part (G := G) b i) := by
    intro r
    rw [← evalIncl,← evalIncl]
    exact hb (.inl ⟨i,r⟩)
  choose f hf using fun i => ((hp i).2.2 N _ (valid i)).exists
  refine ⟨f,?_,hf⟩
  intro i j e
  apply genExt (hp i)
  intro s
  change (f j).run ((G.map i j e).run (g i s)) = (f i).run (g i s)
  rw [← imageCorrect hp, mapsTree (f j) _ _ (hf j),hf i,← evalIncl]
  have eq : interp b (symbol (bigSig (G := G) d) ⟨i,s⟩) =
      interp b (incl (G := G) d j (imageTerm hp i j e s)) := hb (.inr ⟨i,j,e,s⟩)
  rw [evalSymbol] at eq
  exact eq.symm

end Assembly

section Colimits

variable {G : Graph} {d : G.V → Data} {g : ∀ i, Act (d i).sig (G.obj i)}
variable (hp : ∀ i, Presents (d i) (G.obj i) (g i))

lemma induced {a : Act (bigSig (G := G) d) M} (p : Presents (joint G d g hp) M a)
    (f : ∀ i, Arr (G.obj i) M) (cf : Cone G f)
    (h : ∀ i s, (f i).run (g i s) = a ⟨i,s⟩) : Colim G M f := by
  refine ⟨cf,?_⟩
  intro N b cb
  obtain ⟨u,hu,unique⟩ := p.2.2 N (joinAct g b) (fromCone hp b cb)
  refine ⟨u,?_,?_⟩
  · intro i
    apply genExt (hp i)
    intro s
    change u.run ((f i).run (g i s)) = _
    rw [h]
    exact hu ⟨i,s⟩
  · intro v hv
    apply unique
    rintro ⟨i,s⟩
    change v.run (a ⟨i,s⟩) = (b i).run (g i s)
    rw [← h]
    exact congrArg (fun m : Arr (G.obj i) N => m.run (g i s)) (hv i)

def ident (M : KMonad) : Arr M M where
  run := fun x => x
  unit := fun _ => rfl
  comp := fun _ _ => rfl

lemma compIso {f : ∀ i, Arr (G.obj i) M} (cf : Colim G M f)
    {b : ∀ i, Arr (G.obj i) N} (_cb : Colim G N b)
    (u : Arr M N) (hu : ∀ i, (f i).thenMap u = b i)
    (v : Arr N M) (hv : ∀ i, (b i).thenMap v = f i) :
    u.thenMap v = ident M := by
  apply (cf.2 M f cf.1).unique
  · intro i
    change ((f i).thenMap u).thenMap v = f i
    rw [hu,hv]
  · exact fun _ => rfl

lemma movePres {a : Act D.sig M} (p : Presents D M a) (u : Arr M N) (v : Arr N M)
    (uv : u.thenMap v = ident M) (vu : v.thenMap u = ident N) : Presented N := by
  let b : Act D.sig N := fun i => u.run (a i)
  have ev (X : Type) (t : Tree D.sig X) :
      u.run (interp a t) = interp b t := mapsTree u a b (fun _ => rfl) t
  have back (X : Type) (y : N.obj X) : u.run (v.run y) = y :=
    congrArg (fun m : Arr N N => m.run y) vu
  refine ⟨D,b,?_,?_,?_⟩
  · intro r
    rw [← ev,← ev,p.1 r]
  · intro X y
    obtain ⟨t,ht⟩ := p.2.1 X (v.run y)
    exact ⟨t,(ev X t).symm.trans ((congrArg u.run ht).trans (back X y))⟩
  · intro P c hc
    obtain ⟨a',ha',uniq⟩ := p.2.2 P c hc
    refine ⟨v.thenMap a',?_,?_⟩
    · intro i
      have eq : v.run (u.run (a i)) = a i :=
        congrArg (fun m : Arr M M => m.run (a i)) uv
      exact (congrArg a'.run eq).trans (ha' i)
    · intro w hw
      have he : u.thenMap w = a' := uniq _ hw
      apply arrExt
      intro X y
      have e := congrArg (fun m : Arr M P => m.run (v.run y)) he
      exact (congrArg w.run (back X y)).symm.trans e

lemma closure (G : Graph) (p : ∀ i, Presented (G.obj i)) :
    (∃ M f, Colim G M f) ∧ (∀ M f, Colim G M f → Presented M) := by
  choose d g hp using p
  let C := joint G d g hp
  obtain ⟨f,cf,hf⟩ := toCone hp (generic C) (freeQuot C).1
  have col := induced hp (freeQuot C) f cf hf
  refine ⟨⟨_,f,col⟩,?_⟩
  intro N b cb
  obtain ⟨u,hu,_⟩ := col.2 _ b cb.1
  obtain ⟨v,hv,_⟩ := cb.2 _ f cf
  exact movePres (freeQuot C) u v (compIso col cb u hu v hv) (compIso cb col v hv u hu)

end Colimits

end OMA.SmallMon

open OMA.SmallMon

theorem OMA.solution : type_of% @OMA.S_mo_266335.main := by
  refine ⟨fun D => ⟨_,_,freeQuot D⟩,?_,closure⟩
  rintro M ⟨S,a,h⟩
  exact ⟨table a h,a,tablePresents a h⟩

end
