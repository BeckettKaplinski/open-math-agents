import OMAStatements.S_mo_437433_c2
namespace OMA.S_mo_437433_c2
variable (A : M) {X Y Z : Type}

@[simp] theorem mp (f : X → Y) (x : X) : A.map f (A.pure x) = A.pure (f x) :=
  A.laws.left _ _

@[simp] theorem mi (x : A.F X) : A.map (fun y => y) x = x := A.laws.right x

theorem bm (f : X → Y) (g : Y → A.F Z) (x : A.F X) :
    A.bind (A.map f x) g = A.bind x (fun y => g (f y)) := by
  simp only [M.map, A.laws.assoc, A.laws.left]

theorem mb (f : Y → Z) (g : X → A.F Y) (x : A.F X) :
    A.map f (A.bind x g) = A.bind x (fun y => A.map f (g y)) :=
  A.laws.assoc _ _ _

theorem mm (f : Y → Z) (g : X → Y) (x : A.F X) :
    A.map f (A.map g x) = A.map (fun y => f (g y)) x := by
  simp only [M.map, A.laws.assoc, A.laws.left]

theorem jm (f : X → A.F Y) (x : A.F X) : A.join (A.map f x) = A.bind x f :=
  bm A f id x

@[simp] theorem jp (x : A.F X) : A.join (A.pure x) = x := A.laws.left _ id

theorem mj (f : X → Y) (x : A.F (A.F X)) :
    A.map f (A.join x) = A.join (A.map (A.map f) x) := by
  rw [jm]; exact mb A f id x

theorem jj (x : A.F (A.F (A.F X))) :
    A.join (A.join x) = A.join (A.map A.join x) := by
  rw [jm]; exact A.laws.assoc x id id

variable {S T U V W R : M} (l : Law S T)

theorem stepJoin (g : Y → T.F (S.F Z)) (u : S.F (S.F Y)) :
    l.step g (S.join u) = T.map S.join (l.d (S.map (l.step g) u)) := by
  unfold Law.step
  rw [mj, l.mulS, mm, ← mm S (T.map S.join) (fun y => l.d (S.map g y)),
      l.natural, mm, ← mm S l.d (S.map g)]
  simp only [jj, mm]

theorem stepBind (f : X → T.F (S.F Y)) (g : Y → T.F (S.F Z)) (s : S.F X) :
    T.bind (l.step f s) (l.step g) = l.step (fun x => T.bind (f x) (l.step g)) s := by
  change T.bind (T.map S.join (l.d (S.map f s))) _ = T.map S.join (l.d (S.map (fun x => T.bind (f x) (l.step g)) s))
  rw [bm]
  simp only [stepJoin, ← jm T (l.step g)]
  rw [← mm S T.join (fun x => T.map (l.step g) (f x)), l.mulT,
      ← mm S (T.map (l.step g)) f, l.natural, jm, mb, bm]

theorem productLaws : Laws l.product := by
  constructor
  · intro X Y x f
    change T.bind (T.pure (S.pure x)) (l.step f) = f x
    rw [T.laws.left, Law.step, mp, l.unitS, mm]
    simp only [jp, mi]
  · intro X x
    change T.bind x (l.step (fun y => T.pure (S.pure y))) = x
    have e (s : S.F X) : l.step (fun y => T.pure (S.pure y)) s = T.pure s := by
      rw [Law.step, ← mm S T.pure S.pure, l.unitT, mp, jm, S.laws.right]
    rw [funext e, T.laws.right]
  · intro X Y Z x f g
    change T.bind (T.bind x (l.step f)) (l.step g) =
      T.bind x (l.step (fun a => T.bind (f a) (l.step g)))
    simp only [T.laws.assoc, stepBind]


variable (k : Law U V) (a : Hom S U) (b : Hom T V)

theorem hm (f : X → Y) (x : S.F X) : a.app (S.map f x) = U.map f (a.app x) := by
  simp only [M.map, a.ok.2, a.ok.1]

theorem hj (x : S.F (S.F X)) :
    a.app (S.join x) = U.join (U.map a.app (a.app x)) := by
  rw [jm]; exact a.ok.2 x id

theorem stepMap (h : Compatible l k a b) (f : X → T.F (S.F Y)) (s : S.F X) :
    tensor a b (l.step f s) = k.step (fun x => tensor a b (f x)) (a.app s) := by
  unfold tensor Law.step
  rw [mm]
  simp only [hj, ← hm a a.app]
  rw [← mm T U.join (fun y => a.app (S.map a.app y)), hm b,
      ← mm T a.app (S.map a.app), ← l.natural, h, hm a]
  simp only [mm, hm a]

theorem sufficient (h : Compatible l k a b) :
    Preserves l.product k.product (@tensor _ _ _ _ a b) := by
  constructor
  · intro X x
    change b.app (T.map a.app (T.pure (S.pure x))) = V.pure (U.pure x)
    rw [mp, a.ok.1, b.ok.1]
  · intro X Y x f
    change b.app (T.map a.app (T.bind x (l.step f))) =
      V.bind (b.app (T.map a.app x)) (k.step (fun y => tensor a b (f y)))
    rw [mb, b.ok.2, hm b a.app, bm]
    exact congrArg (V.bind (b.app x)) (funext (stepMap l k a b h f))


theorem recover (p : Y → T.F X) (s : S.F Y) :
    T.bind (T.pure s) (l.step (fun y => T.map S.pure (p y))) = l.d (S.map p s) := by
  rw [T.laws.left, Law.step, ← mm S (T.map S.pure) p, l.natural, mm]
  have e (z : S.F X) : S.join (S.map S.pure z) = z := by rw [jm, S.laws.right]
  simp only [e, mi]

theorem necessary (h : Preserves l.product k.product (@tensor _ _ _ _ a b)) :
    Compatible l k a b := by
  intro X x
  have e := h.2 (T.pure x) (fun y => T.map S.pure y)
  change tensor a b (T.bind (T.pure x) (l.step (fun y => T.map S.pure y))) =
    V.bind (tensor a b (T.pure x)) (k.step (fun y => tensor a b (T.map S.pure y))) at e
  rw [recover l (fun y => y), mi] at e
  unfold tensor at e
  simp only [mp, b.ok.1, mm, a.ok.1, hm b] at e
  rw [recover k b.app, ← hm a] at e
  rw [hm b]
  exact e


def chain (c : Hom U W) : Hom S W where
  app x := c.app (a.app x)
  ok := by
    constructor
    · intro X x
      simp only [a.ok.1, c.ok.1]
    · intro X Y x f
      simp only [a.ok.2, c.ok.2]

theorem tensorChain (c : Hom U W) (d : Hom V R) (x : T.F (S.F X)) :
    tensor (chain a c) (chain b d) x = tensor c d (tensor a b x) := by
  unfold tensor
  rw [← hm b, mm]
  rfl

end OMA.S_mo_437433_c2

open OMA.S_mo_437433_c2

theorem OMA.solution : type_of% @OMA.S_mo_437433_c2.main := by
  refine ⟨fun l => productLaws l, fun l k a b => ⟨necessary l k a b, sufficient l k a b⟩, ?_, ?_⟩
  · intro A B l
    constructor
    · intro X x
      simp only [ident, mi]
    · intro X x
      simp only [tensor, ident, mi]
  · intro A B C D E G l k m a b c d h i
    refine ⟨chain a c, chain b d, fun _ => rfl, fun _ => rfl, ?_, tensorChain a b c d⟩
    intro X x
    change tensor (chain a c) (chain b d) (l.d x) =
      m.d (tensor (chain b d) (chain a c) x)
    rw [tensorChain, tensorChain b a]
    unfold tensor
    rw [h, i]

