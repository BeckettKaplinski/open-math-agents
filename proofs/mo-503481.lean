import OMAStatements.S_mo_503481
import Mathlib
-- Problem: mo-503481
-- Credit: @apullin
open OMA.S_mo_503481
namespace Council

abbrev Bit := Set ℕ
abbrev Code := Set Bit

def Holds (A : Quant → Prop) (q q' : Quant) :=
  ∀ p : Law A, taut p q → taut p q'

theorem unique {A : Quant → Prop} {q q' : Quant} (h : Step A q)
    (ha : q'.arity = q.arity) (t : Holds A q q') : q' = q := by
  obtain ⟨S,H⟩ := h
  exact (H q' ha).mp fun p hp => t p ((H q rfl).mpr rfl p hp)

theorem blank {A B : Quant → Prop} (e : Expr) (q : Quant) :
    taut (A := A) (e, fun _ => none) q ↔ taut (A := B) (e, fun _ => none) q := by
  have h (X : Type) (M : Val X) (σ : ℕ → X) :
      denote (A := A) M q (fun _ => none) e σ =
      denote (A := B) M q (fun _ => none) e σ := by
    induction e generalizing σ <;> simp_all only [denote]
  unfold taut
  simp only [h]

theorem liftOne {A : Quant → Prop} {q q' : Quant} (t : Holds A q q') :
    Holds (fun _ => False) q q' := by
  rintro ⟨e,o⟩
  have he : o = fun _ => none := by
    funext i
    cases o i with
    | none => rfl
    | some x => exact x.property.elim
  rw [he, blank (B := A), blank (A := fun _ => False) (B := A)]
  exact t _

theorem pack {I : Type} [Countable I] : Nonempty (Set I ↪ Bit) := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat I
  exact ⟨⟨Set.image f, Set.image_injective.mpr h⟩⟩

theorem firstBound : Nonempty ({q // One q} ↪ Bit) := by
  obtain ⟨c⟩ := pack (I := ℕ ⊕ Expr)
  let F (q : Quant) : Set (ℕ ⊕ Expr) :=
    Sum.elim (fun n => n = q.arity) (fun e => taut (A := One) (e,fun _ => none) q)
  refine ⟨⟨fun q => c (F q), ?_⟩⟩
  intro q r h
  have H := c.injective h
  have ha : r.val.arity = q.val.arity := by
    change Sum.inl r.val.arity ∈ F q.val
    rw [H]
    rfl
  apply Subtype.ext
  symm
  apply unique q.property ha
  rintro ⟨e,o⟩
  have he : o = fun _ => none := by
    funext i
    cases o i with
    | none => rfl
    | some x => exact x.property.elim
  rw [he, blank (B := One), blank (A := fun _ => False) (B := One)]
  change Sum.inr e ∈ F q.val → Sum.inr e ∈ F r.val
  rw [H]
  exact id

theorem lawBound : Nonempty (Law One ↪ Bit) := by
  obtain ⟨c⟩ := firstBound
  obtain ⟨d⟩ := pack (I := Expr ⊕ ℕ × Option ℕ)
  let G : Option {q // One q} → Set (Option ℕ)
    | none => ∅
    | some q => fun j => Option.elim j True (fun i => i ∈ c q)
  have inj : Function.Injective G := by
    rintro (_|a) (_|b) h
    · rfl
    · exact False.elim (show none ∈ G none from h.symm ▸ (show none ∈ G (some b) from trivial))
    · exact False.elim (show none ∈ G none from h ▸ (show none ∈ G (some a) from trivial))
    · congr 1
      apply c.injective
      ext i
      change some i ∈ G (some a) ↔ some i ∈ G (some b)
      rw [h]
  let F (p : Law One) : Set (Expr ⊕ ℕ × Option ℕ) :=
    Sum.elim (fun e => e = p.1) (fun z => z.2 ∈ G (p.2 z.1))
  refine ⟨⟨fun p => d (F p), ?_⟩⟩
  intro p q h
  have H := d.injective h
  apply Prod.ext
  · change Sum.inl p.1 ∈ F q
    rw [← H]
    rfl
  · funext i
    apply inj
    ext j
    change Sum.inr (i,j) ∈ F p ↔ Sum.inr (i,j) ∈ F q
    rw [H]

theorem diagonal (f : Set Code → Quant) (hf : Function.Injective f)
    (ha : ∀ s, (f s).arity = 4) (ht : ∀ s, Three (f s)) :
    ∃ q : Quant, Three q ∧ ¬ (One q ∨ Two q) := by
  classical
  obtain ⟨c⟩ := lawBound
  let F (s : Set Code) : Set (Law One) := {p | taut p (f s)}
  by_contra h
  apply Function.cantor_injective (fun s => c '' F s)
  intro s t e
  have H : F s = F t := Set.image_injective.mpr c.injective e
  have hst : Holds One (f t) (f s) := by
    intro p
    change p ∈ F t → p ∈ F s
    rw [H]
    exact id
  have ht' : One (f t) ∨ Two (f t) := by
    by_contra hn
    exact h ⟨_, ht t, hn⟩
  apply hf
  have ar := (ha s).trans (ha t).symm
  exact ht'.elim (fun u => unique u ar (liftOne hst)) (fun v => unique v ar hst)


abbrev Rel4 (X : Type) := X → X → X → X → Prop
abbrev Raw := (X : Type) → Rel4 X → Prop
variable {X : Type}
def pull (e : X ≃ X) (R : Rel4 X) : Rel4 X :=
  fun a b c d => R (e a) (e b) (e c) (e d)

def Inv (Q : Raw) := ∀ (X : Type) (e : X ≃ X) R, Q X (pull e R) ↔ Q X R

def build (Q : Raw) (h : Inv Q) : Quant where
  arity := 4
  run X P := Nonempty X ∧ Q X (fun a b c d => P ![a,b,c,d])
  empty X he P u := he.false u.1.some
  perm X e P := by
    have t := h X e (fun a b c d => P ![a,b,c,d])
    have eq (a b c d : X) : e ∘ ![a,b,c,d] = ![e a,e b,e c,e d] := by
      funext i
      fin_cases i <;> rfl
    simp only [eq]
    exact and_congr_right fun _ => t

abbrev Names (A : Quant → Prop) := ℕ → Option {q // A q}
variable {A : Quant → Prop}

theorem determine {Q : Raw} (h : Inv Q)
    (u : ∀ (T : Raw) (g : Inv T), Holds A (build Q h) (build T g) →
      ∀ (X : Type) [Nonempty X] (R : Rel4 X), T X R ↔ Q X R) :
    Step A (build Q h) := by
  refine ⟨{p | taut p (build Q h)}, ?_⟩
  rintro ⟨k,t,he,hp⟩ ar
  change k = 4 at ar
  subst k
  let T : Raw := fun X R => t X (fun v => R (v 0) (v 1) (v 2) (v 3))
  have g : Inv T := fun X e R => hp X e (fun v => R (v 0) (v 1) (v 2) (v 3))
  have eq : t = (build T g).run := by
    funext X P
    have eta : (fun v : Fin 4 → X => P ![v 0,v 1,v 2,v 3]) = P := by
      funext v
      congr 1
      funext i
      fin_cases i <;> rfl
    simp only [build,T,eta]
    exact propext ⟨fun ht => ⟨Classical.byContradiction fun hn => he X (not_nonempty_iff.mp hn) P ht,ht⟩,And.right⟩
  have ext (a b : (X : Type) → ((Fin 4 → X) → Prop) → Prop) (e : a = b)
      (i j k l) : (⟨4,a,i,j⟩ : Quant) = ⟨4,b,k,l⟩ := by subst b; rfl
  have eq' : (⟨4,t,he,hp⟩ : Quant) = build T g := by
    exact ext _ _ eq _ _ _ _
  rw [eq']
  refine ⟨fun H => ?_, by intro E p hp; rw [E]; exact hp⟩
  have same : (build T g).run = (build Q h).run := by
    funext X P
    apply propext
    exact and_congr_right fun hx => @u T g H X hx (fun a b c d => P ![a,b,c,d])
  have ext (a b : (X : Type) → ((Fin 4 → X) → Prop) → Prop) (e : a = b)
      (i j k l) : (⟨4,a,i,j⟩ : Quant) = ⟨4,b,k,l⟩ := by subst b; rfl
  exact ext _ _ same _ _ _ _

open Expr
def sat (Q : Raw) (h : Inv Q) (o : Names A) (M : Val X) (σ : ℕ → X) (p : Expr) :=
  denote M (build Q h) o p σ

def mat (M : Val X) : Rel4 X := fun a b c d => M.rel 4 0 ![a,b,c,d]
def fn (M : Val X) (x : X) := M.fn 1 0 ![x]

noncomputable def model [Nonempty X] (R : Rel4 X) (f : X → X) : Val X where
  rel k _ := if h : k = 4 then h.symm ▸ (fun v : Fin 4 → X => R (v 0) (v 1) (v 2) (v 3)) else fun _ => False
  fn k _ := if h : k = 1 then h.symm ▸ (fun v : Fin 1 → X => f (v 0)) else fun _ => f (Classical.choice (inferInstance : Nonempty X))

def atom (a b c d : ℕ) := rel 4 0 ![a,b,c,d]
def imp (p q : Expr) := neg (conj p (neg q))
def both (p q : Expr) := conj (imp p q) (imp q p)
def dis (p q : Expr) := imp (neg p) q
noncomputable def test (b : Prop) : Expr := by
  classical
  exact if b then eq 0 0 else neg (eq 0 0)
def put (σ : ℕ → X) (a b c d : X) := bindEnv ![a,b,c,d] σ

section Eval
variable {Q : Raw} {h : Inv Q} {o : Names A} {M : Val X} {σ : ℕ → X}
@[simp] theorem sAtom (i j k l : ℕ) :
    sat Q h o M σ (atom i j k l) ↔ mat M (σ i) (σ j) (σ k) (σ l) := by
  simp only [sat,atom,denote,mat]
  have e : σ ∘ ![i,j,k,l] = ![σ i,σ j,σ k,σ l] := by
    funext a
    fin_cases a <;> rfl
  rw [e]
@[simp] theorem sEq (i j : ℕ) : sat Q h o M σ (.eq i j) ↔ σ i = σ j := by
  simp [sat,denote]
@[simp] theorem sNeg (p) : sat Q h o M σ (.neg p) ↔ ¬sat Q h o M σ p := by
  simp [sat,denote]
@[simp] theorem sCon (p q) :
    sat Q h o M σ (.conj p q) ↔ sat Q h o M σ p ∧ sat Q h o M σ q := by
  simp [sat,denote]
@[simp] theorem sImp (p q) :
    sat Q h o M σ (imp p q) ↔ (sat Q h o M σ p → sat Q h o M σ q) := by simp [imp]
@[simp] theorem sBoth (p q) :
    sat Q h o M σ (both p q) ↔ (sat Q h o M σ p ↔ sat Q h o M σ q) := by
  simp only [both,sCon,sImp,iff_iff_implies_and_implies]
@[simp] theorem sDis (p q) :
    sat Q h o M σ (dis p q) ↔ (sat Q h o M σ p ∨ sat Q h o M σ q) := by
  simp only [dis,sImp,sNeg]; tauto
@[simp] theorem sTest (b) : sat Q h o M σ (test b) ↔ b := by
  classical
  by_cases hb : b <;> simp [test,hb]
theorem sNew [Nonempty X] (p) :
    sat Q h o M σ (.new p) ↔ Q X (fun a b c d => sat Q h o M (put σ a b c d) p) := by
  simp only [sat,denote,build,put, true_and, show Nonempty X from inferInstance]
theorem sOld [Nonempty X] {T : Raw} {g : Inv T} {i : ℕ} {m : A (build T g)}
    (hi : o i = some ⟨build T g,m⟩) (p) :
    sat Q h o M σ (.old i p) ↔ T X (fun a b c d => sat Q h o M (put σ a b c d) p) := by
  simp only [sat,denote,hi,build,put,true_and,show Nonempty X from inferInstance]
end Eval

def diag (R : Rel4 X) : Set X := {x | R x x x x}
def flag (R : Rel4 X) := ∃ a b, a ≠ b ∧ R a b a a
def bit (r : Bit) (U : Set X) := U.Finite ∧ U.ncard ∈ r
def first (r : Bit) : Raw := fun _ R =>
  (flag R ∧ bit r (diag R)) ∨ (¬flag R ∧ (diag R).Nonempty)

theorem bitPull (e : X ≃ X) (r : Bit) (U : Set X) :
    bit r (e ⁻¹' U) ↔ bit r U := by
  have t := Set.ncard_image_of_injective (e ⁻¹' U) e.injective
  rw [Set.image_preimage_eq _ e.surjective] at t
  unfold bit
  rw [← t]
  exact and_congr ⟨fun h => by simpa [Set.image_preimage_eq _ e.surjective] using h.image e,
    fun h => h.preimage e.injective.injOn⟩ Iff.rfl

theorem firstInv (r : Bit) : Inv (first r) := by
  intro X e R
  have f : flag (pull e R) ↔ flag R := by
    unfold flag pull
    refine (exists_congr fun a => exists_congr fun b => and_congr
      (not_congr (e.injective.eq_iff).symm) Iff.rfl).trans ?_
    exact (exists_congr fun a => e.exists_congr_right (q := fun b =>
      e a ≠ b ∧ R (e a) b (e a) (e a))).trans (e.exists_congr_right
        (q := fun a => ∃ b, a ≠ b ∧ R a b a a))
  have d : diag (pull e R) = e ⁻¹' diag R := rfl
  have t : (e ⁻¹' diag R).Nonempty ↔ (diag R).Nonempty :=
    ⟨fun ⟨x,h⟩ => ⟨e x,h⟩, fun ⟨x,h⟩ => ⟨e.symm x, by simpa⟩⟩
  unfold first
  rw [d,f,bitPull,t]

def tag (U : Set X) : Rel4 X := fun a b c d => (a = b ∧ a = c ∧ a = d) ∧ a ∈ U
def ExistMode (T : Raw) := ∀ (X : Type) [Nonempty X] (U : Set X),
  T X (tag U) ↔ ∃ a, a ∈ U

theorem firstMode (r : Bit) : ExistMode (first r) := by
  intro X _ U
  simp [first,tag,flag,diag,Set.Nonempty]

def noneO : Names (fun _ => False) := fun _ => none
def ex (p : Expr) := new (conj (conj (.eq 0 1) (conj (.eq 0 2) (.eq 0 3))) p)
def allE (p : Expr) := neg (ex (neg p))
def push (σ : ℕ → X) (a : X) := put σ a a a a
def atD (i : ℕ) := atom i i i i
def ask := new (atom 0 1 2 3)

variable {T : Raw} {g : Inv T} {o : Names A} {M : Val X} {σ : ℕ → X}

theorem sEx [Nonempty X] (m : ExistMode T) (p) :
    sat T g o M σ (ex p) ↔ ∃ a, sat T g o M (push σ a) p := by
  rw [ex,sNew]
  simp only [sCon,sEq]
  refine Iff.trans ?_ (m X {a | sat T g o M (push σ a) p})
  apply iff_of_eq
  congr 1
  funext a b c d
  apply propext
  change ((a = b ∧ a = c ∧ a = d) ∧ _) ↔ _
  exact and_congr_right fun ⟨e,f,i⟩ => by subst b c d; rfl


theorem sAll [Nonempty X] (m : ExistMode T) (p) :
    sat T g o M σ (allE p) ↔ ∀ a, sat T g o M (push σ a) p := by
  simp only [allE,sNeg,sEx m,not_exists,not_not]

@[simp] theorem sAsk [Nonempty X] :
    sat T g o M σ ask ↔ T X (mat M) := by
  simp only [ask,sNew,sAtom]; rfl

def ag := conj (.eq 0 1) (conj (.eq 0 2) (.eq 0 3))
theorem sTag [Nonempty X] :
    sat T g o M σ (ex (atD 0)) ↔ T X (tag (diag (mat M))) := by
  simp only [ex,sNew,sCon,sEq,atD,sAtom]; rfl
theorem sFalse [Nonempty X] :
    sat T g o M σ (new (.neg (.eq 0 0))) ↔ T X (tag ∅) := by
  have u : tag (∅ : Set X) = fun _ _ _ _ => False := by funext a b c d; simp [tag]
  rw [u]
  simp only [sNew,sNeg,sEq,not_true_eq_false]

theorem candidateMode {r : Bit}
    (H : Holds (fun _ => False) (build (first r) (firstInv r)) (build T g)) :
    ExistMode T := by
  intro X hx U
  let M := model (tag U) id
  let x := hx.some
  constructor
  · intro ht
    by_contra hn
    have hu : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hn ⟨y,hy⟩
    subst U
    have l : taut ((neg (new (.neg (.eq 0 0))),noneO)) (build (first r) (firstInv r)) := by
      intro Y hy N τ
      change sat _ _ noneO N τ (.neg _)
      rw [sNeg,sFalse,firstMode]
      simp
    have e := H _ l X inferInstance M (fun _ => x)
    exact (sNeg _).mp e ((sFalse).mpr ht)
  · rintro ⟨y,hy⟩
    have l : taut (imp (atD 0) (ex (atD 0)),noneO) (build (first r) (firstInv r)) := by
      intro Y hy N τ
      change sat _ _ noneO N τ (imp _ _)
      rw [sImp,sTag,firstMode]
      exact fun h => ⟨τ 0,(sAtom ..).mp h⟩
    have e := (sImp ..).mp (H _ l X inferInstance M (fun _ => y))
    have d : diag (mat M) = U := by
      change diag (tag U) = U
      ext a
      simp [diag,tag]
    rw [sTag,d] at e
    apply e
    rw [atD,sAtom]
    exact ⟨⟨rfl,rfl,rfl⟩,hy⟩

-- Size formulas remove one point, retaining the previously deleted points as parameters.

-- p i should test a fresh point at position zero with i intervening variables.
def sizeF : ℕ → (ℕ → Expr) → Expr
  | 0, p => neg (ex (p 4))
  | n+1, p => ex (conj (p 4) (sizeF n (fun i => conj (p (i+4)) (neg (.eq 0 i)))))

def hasSize (U : Set X) (n : ℕ) := U.Finite ∧ U.ncard = n
theorem succSize (U : Set X) (n : ℕ) :
    (∃ a ∈ U, hasSize (U \ {a}) n) ↔ hasSize U (n+1) := by
  constructor
  · rintro ⟨a,ha,hf,hn⟩
    have f := hf.of_diff (Set.finite_singleton a)
    exact ⟨f,(Set.ncard_eq_succ f).mpr ⟨a,_,by simp,Set.insert_diff_self_of_mem ha,hn⟩⟩
  · rintro ⟨f,h⟩
    obtain ⟨a,ha⟩ := (Set.ncard_pos f).mp (by omega)
    exact ⟨a,ha,f.diff,(Set.ncard_diff_singleton_of_mem ha).trans (by omega)⟩

theorem sSize [Nonempty X] (m : ExistMode T) (n : ℕ) (p : ℕ → Expr) (U : Set X)
    (hp : ∀ (τ : ℕ → X) i, (∀ j, τ (j+i) = σ j) →
      (sat T g o M τ (p i) ↔ τ 0 ∈ U)) :
    sat T g o M σ (sizeF n p) ↔ hasSize U n := by
  have sh (a : X) : ∀ j, push σ a (j+4) = σ j := by
    intro j
    simp [push,put,bindEnv]
  induction n generalizing p U σ with
  | zero =>
    rw [sizeF,sNeg,sEx m]
    simp_rw [fun a => hp (push σ a) 4 (sh a)]
    change (¬ ∃ a, a ∈ U) ↔ _
    constructor
    · intro h
      rw [Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp h)]
      simp [hasSize]
    · rintro ⟨f,h⟩
      rw [(Set.ncard_eq_zero f).mp h]
      simp
  | succ n ih =>
    rw [sizeF,sEx m,← succSize]
    apply exists_congr
    intro a
    rw [sCon,hp _ _ (sh a)]
    apply and_congr_right
    intro _
    apply ih
    intro τ i hτ
    rw [sCon,sNeg,sEq,hp τ (i+4) (fun j => by
      rw [← Nat.add_assoc, Nat.add_right_comm, hτ, sh])]
    have ha := hτ 0
    rw [Nat.zero_add] at ha
    rw [ha]
    rfl
    all_goals intros; simp [push,put,bindEnv]

theorem dedekind {U : Set X}
    (h : ∀ f : X → X, Set.MapsTo f U U → Set.InjOn f U → Set.SurjOn f U U) :
    U.Finite := by
  classical
  by_contra hu
  let e := Set.Infinite.natEmbedding U hu
  let a (n : ℕ) := (e n).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  let f := Function.extend a (fun n => a (n+1)) id
  have hf (n) : f (a n) = a (n+1) := ha.extend_apply _ _ n
  have out (x) (hx : x ∉ Set.range a) : f x = x := by
    simp [f,Function.extend,show ¬ ∃ n, a n = x from hx]
  have hm : Set.MapsTo f U U := by
    intro x hx
    by_cases h' : x ∈ Set.range a
    · obtain ⟨n,rfl⟩ := h'
      rw [hf]
      exact (e _).property
    · rwa [out x h']
  have hi : Set.InjOn f U := by
    intro x _ y _ hxy
    by_cases hx : x ∈ Set.range a <;> by_cases hy : y ∈ Set.range a
    · obtain ⟨n,rfl⟩ := hx
      obtain ⟨m,rfl⟩ := hy
      rw [hf,hf] at hxy
      rw [Nat.succ.inj (ha hxy)]
    · obtain ⟨n,rfl⟩ := hx
      rw [hf,out _ hy] at hxy
      exact (hy ⟨_,hxy⟩).elim
    · obtain ⟨m,rfl⟩ := hy
      rw [hf,out _ hx] at hxy
      exact (hx ⟨_,hxy.symm⟩).elim
    · rwa [out _ hx,out _ hy] at hxy
  obtain ⟨x,_,hx⟩ := h f hm hi (show a 0 ∈ U from (e 0).property)
  by_cases h' : x ∈ Set.range a
  · obtain ⟨n,rfl⟩ := h'
    rw [hf] at hx
    exact Nat.succ_ne_zero n (ha hx)
  · rw [out _ h'] at hx
    exact h' ⟨0,hx.symm⟩

def letF (i : ℕ) := letFun 1 0 ![i]
def finF := imp
  (conj (allE (imp (atD 0) (letF 0 (atD 0))))
    (allE (allE (imp (atD 4) (imp (atD 0)
      (letF 4 (letF 1 (imp (.eq 1 0) (.eq 6 2)))))))))
  (allE (imp (atD 0) (ex (conj (atD 0) (letF 0 (.eq 0 5))))))

theorem sLet (i p) :
    sat T g o M σ (letF i p) ↔
      sat T g o M (bindEnv ![fn M (σ i)] σ) p := by
  have e : σ ∘ ![i] = ![σ i] := by funext a; fin_cases a; rfl
  have u : (fun _ : Fin 1 => fn M (σ i)) = ![fn M (σ i)] := by funext a; fin_cases a; rfl
  simp only [sat,letF,denote,e]
  rw [← u]
  rfl

theorem sFin [Nonempty X] (m : ExistMode T) :
    sat T g o M σ finF ↔ (Set.MapsTo (fn M) (diag (mat M)) (diag (mat M)) →
      Set.InjOn (fn M) (diag (mat M)) → Set.SurjOn (fn M) (diag (mat M)) (diag (mat M))) := by
  simp only [finF,sImp,sCon,sAll m,sEx m,sLet,atD,sAtom,sEq,and_imp]
  constructor
  · intro H hm hi y hy
    exact H (fun a ha => hm ha) (fun a b ha hb => hi ha hb) y hy
  · intro H hm hi y hy
    exact H (fun {a} => hm a) (fun {a} ha {b} hb => hi a b ha hb) hy

def flagF := ex (ex (conj (neg (.eq 4 0)) (atom 4 0 4 4)))
theorem sFlag [Nonempty X] (m : ExistMode T) :
    sat T g o M σ flagF ↔ flag (mat M) := by
  simp only [flagF,sEx m,sCon,sNeg,sEq,sAtom]; rfl

noncomputable def firstF (n : ℕ) (r : Bit) :=
  conj (imp (neg flagF) (both ask (ex (atD 0))))
    (imp flagF (conj (imp ask finF)
      (imp (sizeF n (fun _ => atD 0)) (both ask (test (n ∈ r))))))

def firstSpec (r : Bit) (n : ℕ) (T : Raw) (R : Rel4 X) (f : X → X) :=
  (¬flag R → (T X R ↔ (diag R).Nonempty)) ∧
  (flag R → (T X R → Set.MapsTo f (diag R) (diag R) → Set.InjOn f (diag R) →
    Set.SurjOn f (diag R) (diag R)) ∧
    (hasSize (diag R) n → (T X R ↔ n ∈ r)))

theorem sFirst [Nonempty X] (m : ExistMode T) (n : ℕ) (r : Bit) :
    sat T g o M σ (firstF n r) ↔ firstSpec r n T (mat M) (fn M) := by
  have c := sSize (σ := σ) (g := g) (o := o) (M := M) m n (fun _ => atD 0)
    (diag (mat M)) (fun τ _ _ => sAtom ..)
  unfold atD at c
  simp only [firstF,sCon,sImp,sNeg,sFlag m,sBoth,sAsk,sEx m,sFin m,c,sTest,atD,sAtom]
  rfl

theorem firstOne (r : Bit) : One (build (first r) (firstInv r)) := by
  apply determine
  intro T g H X hx R
  have laws (n : ℕ) (f : X → X) : firstSpec r n T R f := by
    have l : taut (firstF n r,noneO) (build (first r) (firstInv r)) := by
      intro Y hy N τ
      apply (sFirst (o := noneO) (σ := τ) (M := N) (g := firstInv r) (firstMode r) n r).mpr
      constructor
      · intro hn
        simp [first,hn]
      · intro hf
        simp only [first,hf,true_and,not_true_eq_false,false_and,or_false]
        constructor
        · intro b hm hi
          exact ((b.1.injOn_iff_bijOn_of_mapsTo hm).mp hi).2.2
        · rintro ⟨fin,eqn⟩
          simp [bit,fin,eqn]
    exact (sFirst (g := g) (o := noneO) (M := model R f) (σ := fun _ => hx.some)
      (candidateMode H) n r).mp (H _ l X hx _ _)
  by_cases hf : flag R
  · simp only [first,hf,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · intro ht
      have fin := dedekind (U := diag R) (fun f => ((laws 0 f).2 hf).1 ht)
      exact ⟨fin,(((laws _ id).2 hf).2 ⟨fin,rfl⟩).mp ht⟩
    · rintro ⟨fin,b⟩
      exact (((laws _ id).2 hf).2 ⟨fin,rfl⟩).mpr b
  · simpa [first,hf] using (laws 0 id).1 hf

-- Two binary predicates stored off the a=c plane.
def row (R : Rel4 X) (x : X) : Set X := {y | ∃ z, x ≠ z ∧ R x y z x}
def col (R : Rel4 X) (x y : X) := ∃ z, x ≠ z ∧ R x y z z
def good (R : Rel4 X) :=
  (∃ x, ∀ y, y ∉ row R x) ∧
  (∀ x, bit Set.univ (row R x)) ∧
  (∀ x y, row R x ⊆ row R y ∨ row R y ⊆ row R x) ∧
  (∀ x, ∃ y z, z ∉ row R x ∧ ∀ t, t ∈ row R y ↔ t = z ∨ t ∈ row R x)
def codes (R : Rel4 X) : Code :=
  {r | ∃ x, ∀ y, col R x y ↔ bit r (row R y)}

theorem sizes {R : Rel4 X} (h : good R) (n : ℕ) : ∃ x, (row R x).ncard = n := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h.1
    exact ⟨x, by rw [Set.eq_empty_iff_forall_notMem.mpr hx, Set.ncard_empty]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,z,hz,hy⟩ := h.2.2.2 x
    have e : row R y = insert z (row R x) := Set.ext hy
    exact ⟨y, by rw [e, Set.ncard_insert_of_notMem hz (h.2.1 x).1, hx]⟩

theorem distinguish {R : Rel4 X} (h : good R) {r s : Bit}
    (e : ∀ x, bit r (row R x) ↔ bit s (row R x)) : r = s := by
  ext n
  obtain ⟨x,rfl⟩ := sizes h n
  simpa only [bit,(h.2.1 x).1,true_and] using e x

def patch (R : Rel4 X) (U : Set X) : Rel4 X :=
  fun a b c d => (a ≠ c ∧ R a b c d) ∨ (a = c ∧ a = b ∧ a ∈ U)


def force (R : Rel4 X) : Rel4 X := fun a b c d => a = c ∨ R a b c d

theorem off {R S : Rel4 X} (h : ∀ a b c d, a ≠ c → (S a b c d ↔ R a b c d)) :
    (good S ↔ good R) ∧ codes S = codes R := by
  have hr : row S = row R := by
    funext x
    ext y
    exact exists_congr fun z => and_congr_right fun hn => h _ _ _ _ hn
  have hc : col S = col R := by
    funext x y
    exact propext (exists_congr fun z => and_congr_right fun hn => h _ _ _ _ hn)
  simp [good,codes,hr,hc]

theorem rowPull (e : X ≃ X) (R : Rel4 X) (x : X) :
    row (pull e R) x = e ⁻¹' row R (e x) := by
  ext y
  simp only [row,pull,Set.mem_setOf_eq,Set.mem_preimage]
  rw [← e.exists_congr_right (q := fun z => e x ≠ z ∧ R (e x) (e y) z (e x))]
  simp

theorem codesPull (e : X ≃ X) (R : Rel4 X) : codes (pull e R) = codes R := by
  have hc (x y : X) : col (pull e R) x y ↔ col R (e x) (e y) := by
    unfold col pull
    rw [← e.exists_congr_right (q := fun z => e x ≠ z ∧ R (e x) (e y) z z)]
    simp
  ext r
  simp only [codes,Set.mem_setOf_eq,hc,rowPull,bitPull]
  exact (exists_congr fun x => e.forall_congr_right
    (q := fun y => col R (e x) y ↔ bit r (row R y))).trans
    (e.exists_congr_right (q := fun x => ∀ y, col R x y ↔ bit r (row R y)))


theorem goodBack (e : X ≃ X) (R : Rel4 X) (h : good R) : good (pull e R) := by
  obtain ⟨x,hx⟩ := h.1
  refine ⟨⟨e.symm x,fun y => by simpa [rowPull] using hx (e y)⟩,
    fun y => by rw [rowPull,bitPull]; exact h.2.1 _, ?_, ?_⟩
  · intro a b
    rw [rowPull,rowPull]
    exact (h.2.2.1 (e a) (e b)).imp (Set.preimage_mono) (Set.preimage_mono)
  · intro a
    obtain ⟨b,c,hc,hb⟩ := h.2.2.2 (e a)
    refine ⟨e.symm b,e.symm c,by simpa [rowPull] using hc,fun t => ?_⟩
    simpa [rowPull,Equiv.eq_symm_apply] using hb (e t)

theorem goodPull (e : X ≃ X) (R : Rel4 X) : good (pull e R) ↔ good R := by
  have he : pull e.symm (pull e R) = R := by funext a b c d; simp [pull]
  exact ⟨fun h => he ▸ goodBack e.symm _ h,goodBack e R⟩

def diff (C D : Code) : Code := {r | ¬ (r ∈ C ↔ r ∈ D)}
noncomputable def pick (D : Code) : Bit := by
  classical
  exact if h : D.Nonempty then (IsWellFounded.wf (r := @WellOrderingRel Bit)).min D h else ∅

def best (D : Code) (r s : Bit) :=
  (s ∈ D → r ∈ D ∧ ¬ WellOrderingRel s r) ∧ (r ∉ D → r = ∅)

theorem pickBest (D : Code) (s : Bit) : best D (pick D) s := by
  classical
  unfold pick best
  split
  next h =>
    have wf : WellFounded (@WellOrderingRel Bit) := IsWellFounded.wf
    exact ⟨fun hs => ⟨wf.min_mem D h,wf.not_lt_min D hs⟩, fun hn => (hn (wf.min_mem D h)).elim⟩
  next h => exact ⟨fun hs => (h ⟨s,hs⟩).elim, fun _ => rfl⟩

theorem bestUnique {D : Code} {r : Bit} (h : ∀ s, best D r s) : r = pick D := by
  by_cases hd : D.Nonempty
  · obtain ⟨s,hs⟩ := hd
    have hr := ((h s).1 hs).1
    have hp := ((pickBest D s).1 hs).1
    exact (trichotomous (r := WellOrderingRel) r (pick D)).resolve_left
      ((pickBest D r).1 hr).2 |>.resolve_right ((h _).1 hp).2
  · exact ((h r).2 (fun hr => hd ⟨_,hr⟩)).trans
      ((pickBest D r).2 (fun hp => hd ⟨_,hp⟩)).symm


def answer (C : Code) (R : Rel4 X) (r : Bit) :=
  (flag R ∧ r ∉ diff C (codes R)) ∨ (¬ flag R ∧ bit r (diag R))

noncomputable def second (C : Code) : Raw := fun _ R =>
  good R ∧ answer C R (pick (diff C (codes R)))

theorem secondInv (C : Code) : Inv (second C) := by
  intro X e R
  have f : flag (pull e R) ↔ flag R := by
    unfold flag pull
    refine (exists_congr fun a => exists_congr fun b => and_congr
      (not_congr (e.injective.eq_iff).symm) Iff.rfl).trans ?_
    exact (exists_congr fun a => e.exists_congr_right (q := fun b =>
      e a ≠ b ∧ R (e a) b (e a) (e a))).trans (e.exists_congr_right
        (q := fun a => ∃ b, a ≠ b ∧ R a b a a))
  have d : diag (pull e R) = e ⁻¹' diag R := rfl
  simp only [second,answer,goodPull,codesPull,f,d,bitPull]

theorem patched (C : Code) {R : Rel4 X} (h : good R) (U : Set X) :
    second C X (patch R U) ↔ bit (pick (diff C (codes R))) U := by
  have t := off (R := R) (S := patch R U) (fun a b c d hn => by simp [patch,hn])
  have f : ¬flag (patch R U) := by simp [flag,patch]
  have d : diag (patch R U) = U := by ext; simp [diag,patch]
  simp [second,answer,t.1,t.2,f,d,h]

theorem forced (C : Code) {R : Rel4 X} (h : good R) :
    second C X (force R) ↔ C = codes R := by
  have t := off (R := R) (S := force R) (fun a b c d hn => by simp [force,hn])
  have f : flag (force R) := by
    obtain ⟨x,hx⟩ := sizes h 0
    obtain ⟨y,hy⟩ := sizes h 1
    exact ⟨x,y,fun e => by subst y; omega,Or.inl rfl⟩
  simp only [second,answer,t.1,t.2,f,h,true_and,not_true_eq_false,false_and,or_false]
  constructor
  · intro hn
    ext r
    by_contra hr
    exact hn (((pickBest _ r).1 hr).1)
  · rintro rfl
    simp [diff]


def named (o : Names A) (i : ℕ) (r : Bit) :=
  ∃ m : A (build (first r) (firstInv r)), o i = some ⟨_,m⟩

def someF (p : Expr) := old 0 (conj ag p)
def everyF (p : Expr) := neg (someF (neg p))
def readF (i : ℕ) (p : Expr) := old i (dis (neg (.eq 0 1)) p)

theorem sSome [Nonempty X] (h : named o 0 Set.univ) (p) :
    sat T g o M σ (someF p) ↔ ∃ a, sat T g o M (push σ a) p := by
  obtain ⟨m,hm⟩ := h
  rw [someF,sOld hm]
  simp only [ag,sCon,sEq]
  refine Iff.trans ?_ (firstMode Set.univ X {a | sat T g o M (push σ a) p})
  apply iff_of_eq
  congr 1
  funext a b c d
  apply propext
  change ((a = b ∧ a = c ∧ a = d) ∧ _) ↔ _
  exact and_congr_right fun ⟨e,f,i⟩ => by subst b c d; rfl

theorem sEvery [Nonempty X] (h : named o 0 Set.univ) (p) :
    sat T g o M σ (everyF p) ↔ ∀ a, sat T g o M (push σ a) p := by
  simp only [everyF,sNeg,sSome h,not_exists,not_not]

theorem sRead [Nonempty X] (nt : ∃ x y : X, x ≠ y) {i : ℕ} {r : Bit}
    (h : named o i r) (p) :
    sat T g o M σ (readF i p) ↔ bit r {a | sat T g o M (push σ a) p} := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨x,y,hxy⟩ := nt
  rw [readF,sOld hm]
  simp only [sDis,sNeg,sEq]
  let R : Rel4 X := fun a b c d => a ≠ b ∨ sat T g o M (put σ a b c d) p
  have f : flag R := ⟨x,y,hxy,Or.inl hxy⟩
  have d : diag R = {a | sat T g o M (push σ a) p} := by
    ext a
    simp [diag,R,push]
  change first r X R ↔ _
  simp [first,f,d]

def rowF (x y : ℕ) :=
  someF (conj (neg (.eq (x+4) 0)) (atom (x+4) (y+4) 0 (x+4)))
def colF (x y : ℕ) :=
  someF (conj (neg (.eq (x+4) 0)) (atom (x+4) (y+4) 0 0))

theorem sRow [Nonempty X] (h : named o 0 Set.univ) (x y) :
    sat T g o M σ (rowF x y) ↔ σ y ∈ row (mat M) (σ x) := by
  have e (a : X) (j) : push σ a (j+4) = σ j := by simp [push,put,bindEnv]
  simp only [rowF,sSome h,sCon,sNeg,sEq,sAtom,e]
  rfl

theorem sCol [Nonempty X] (h : named o 0 Set.univ) (x y) :
    sat T g o M σ (colF x y) ↔ col (mat M) (σ x) (σ y) := by
  have e (a : X) (j) : push σ a (j+4) = σ j := by simp [push,put,bindEnv]
  simp only [colF,sSome h,sCon,sNeg,sEq,sAtom,e]
  rfl

def largeF := someF (someF (neg (.eq 4 0)))
def subF (x y : ℕ) := everyF (imp (rowF (x+4) 0) (rowF (y+4) 0))
def goodF :=
  conj largeF (conj (someF (everyF (neg (rowF 4 0))))
    (conj (everyF (readF 0 (rowF 4 0)))
      (conj (everyF (everyF (dis (subF 4 0) (subF 0 4))))
        (everyF (someF (someF (conj (neg (rowF 8 0))
          (everyF (both (rowF 8 0) (dis (.eq 0 4) (rowF 12 0)))))))))))

theorem large {R : Rel4 X} (h : good R) : ∃ x y : X, x ≠ y := by
  obtain ⟨x,hx⟩ := sizes h 0
  obtain ⟨y,hy⟩ := sizes h 1
  exact ⟨x,y,fun e => by subst y; omega⟩

theorem sGood [Nonempty X] (h : named o 0 Set.univ) :
    sat T g o M σ goodF ↔ good (mat M) := by
  have l : sat T g o M σ largeF ↔ ∃ x y : X, x ≠ y := by
    simp only [largeF,sSome h,sNeg,sEq]; rfl
  rw [goodF,sCon,l]
  by_cases nt : ∃ x y : X, x ≠ y
  · rw [and_iff_right nt]
    simp only [sCon,sSome h,sEvery h,sNeg,sRow h,sRead nt h,sDis,subF,sImp,sBoth,sEq]
    rfl
  · exact iff_of_false (fun p => nt p.1) (mt large nt)


def memberF (i : ℕ) :=
  someF (everyF (both (colF 4 0) (readF i (rowF 4 0))))
def patchF :=
  new (dis (conj (neg (.eq 0 2)) (atom 0 1 2 3))
    (conj (.eq 0 2) (conj (.eq 0 1) (rowF 4 0))))
def matchF (i : ℕ) := everyF (both patchF (readF i (rowF 4 0)))
def fits (T : Raw) (R : Rel4 X) (r : Bit) :=
  ∀ x, T X (patch R (row R x)) ↔ bit r (row R x)

theorem sMember [Nonempty X] (h : named o 0 Set.univ) (v : good (mat M))
    {i : ℕ} {r : Bit} (m : named o i r) :
    sat T g o M σ (memberF i) ↔ r ∈ codes (mat M) := by
  simp only [memberF,sSome h,sEvery h,sBoth,sCol h,sRead (large v) m,sRow h]
  rfl

theorem sMatch [Nonempty X] (h : named o 0 Set.univ) (v : good (mat M))
    {i : ℕ} {r : Bit} (m : named o i r) :
    sat T g o M σ (matchF i) ↔ fits T (mat M) r := by
  simp only [matchF,sEvery h,sBoth,patchF,sNew,sDis,sCon,sNeg,sEq,sAtom,sRow h,
    sRead (large v) m]
  rfl

noncomputable def diffF (C : Code) (r : Bit) (i : ℕ) :=
  neg (both (test (r ∈ C)) (memberF i))

theorem sDiff [Nonempty X] (h : named o 0 Set.univ) (v : good (mat M))
    {i : ℕ} {r : Bit} (m : named o i r) (C : Code) :
    sat T g o M σ (diffF C r i) ↔ r ∈ diff C (codes (mat M)) := by
  simp only [diffF,sNeg,sBoth,sTest,sMember h v m]
  rfl

def markedF := someF (someF (conj (neg (.eq 4 0)) (atom 4 0 4 4)))
theorem sMarked [Nonempty X] (h : named o 0 Set.univ) :
    sat T g o M σ markedF ↔ flag (mat M) := by
  simp only [markedF,sSome h,sCon,sNeg,sEq,sAtom]; rfl

noncomputable def ruleF (C : Code) (r s : Bit) :=
  conj (imp (diffF C s 2) (conj (diffF C r 1) (test (¬WellOrderingRel s r))))
    (conj (imp (neg (diffF C r 1)) (test (r = ∅)))
      (both ask (dis (conj markedF (neg (diffF C r 1)))
        (conj (neg markedF) (readF 1 (atD 0))))))

def rule (C : Code) (r s : Bit) (T : Raw) (R : Rel4 X) :=
  best (diff C (codes R)) r s ∧ (T X R ↔ answer C R r)

theorem sRule [Nonempty X] (h : named o 0 Set.univ) (v : good (mat M))
    {r s : Bit} (m : named o 1 r) (n : named o 2 s) (C : Code) :
    sat T g o M σ (ruleF C r s) ↔ rule C r s T (mat M) := by
  simp only [ruleF,sCon,sImp,sDiff h v n,sDiff h v m,sTest,sNeg,sBoth,sAsk,
    sDis,sMarked h,sRead (large v) m,atD,sAtom,rule,best,answer,and_assoc]
  rfl

def names (r s : Bit) : Names One
  | 0 => some ⟨_,firstOne Set.univ⟩
  | 1 => some ⟨_,firstOne r⟩
  | _ => some ⟨_,firstOne s⟩

noncomputable def secondF (C : Code) (r s : Bit) :=
  conj (imp (neg goodF) (neg ask))
    (imp goodF (imp (matchF 1) (ruleF C r s)))

def spec (C : Code) (r s : Bit) (T : Raw) (R : Rel4 X) :=
  (¬good R → ¬T X R) ∧ (good R → fits T R r → rule C r s T R)

theorem sSecond [Nonempty X] (C : Code) (r s : Bit) :
    sat T g (names r s) M σ (secondF C r s) ↔ spec C r s T (mat M) := by
  have h : named (names r s) 0 Set.univ := ⟨_,rfl⟩
  have m : named (names r s) 1 r := ⟨_,rfl⟩
  have n : named (names r s) 2 s := ⟨_,rfl⟩
  simp only [secondF,sCon,sImp,sNeg,sGood h,sAsk,spec]
  by_cases v : good (mat M)
  · rw [sMatch h v m,sRule h v m n]
  · simp [v]


theorem existsFits (T : Raw) {R : Rel4 X} (h : good R) : ∃ r, fits T R r := by
  refine ⟨{n | ∃ y, (row R y).ncard = n ∧ T X (patch R (row R y))},fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨(h.2.1 x).1,x,rfl,hx⟩
  · rintro ⟨_,y,he,hy⟩
    have eq : row R y = row R x := by
      rcases h.2.2.1 y x with hl|hl
      · exact Set.eq_of_subset_of_ncard_le hl he.ge (h.2.1 x).1
      · exact (Set.eq_of_subset_of_ncard_le hl he.le (h.2.1 y).1).symm
    rwa [eq] at hy

theorem secondSpec (C : Code) (r s : Bit) (R : Rel4 X) : spec C r s (second C) R := by
  refine ⟨fun hn ht => hn ht.1,fun v hr => ?_⟩
  have e : r = pick (diff C (codes R)) :=
    distinguish v fun x => (hr x).symm.trans (patched C v _)
  subst r
  exact ⟨pickBest _ _,and_iff_right v⟩

theorem secondTwo (C : Code) : Two (build (second C) (secondInv C)) := by
  apply determine
  intro T g H X hx R
  have law (r s : Bit) : spec C r s T R := by
    have a : taut (secondF C r s,names r s) (build (second C) (secondInv C)) := by
      intro Y hy N τ
      exact (sSecond (M := N) (σ := τ) (g := secondInv C) C r s).mpr (secondSpec ..)
    exact (sSecond (M := model R id) (σ := fun _ => hx.some) (g := g) C r s).mp
      (H _ a X hx _ _)
  by_cases v : good R
  · obtain ⟨r,hr⟩ := existsFits T v
    have eq : r = pick (diff C (codes R)) := bestUnique fun s => ((law r s).2 v hr).1
    exact (((law r r).2 v hr).2.trans (by rw [eq,second,and_iff_right v]))
  · exact iff_of_false ((law ∅ ∅).1 v) fun ht => v ht.1


def third (S : Set Code) : Raw := fun _ R => good R ∧ codes R ∈ S
theorem thirdInv (S : Set Code) : Inv (third S) := by
  intro X e R
  simp only [third,goodPull,codesPull]

abbrev Prior (q : Quant) := One q ∨ Two q
noncomputable def pair (C : Code) : Names Prior
  | 0 => some ⟨_,Or.inl (firstOne Set.univ)⟩
  | _ => some ⟨_,Or.inr (secondTwo C)⟩

def probe := old 1 (dis (.eq 0 2) (atom 0 1 2 3))

theorem sProbe [Nonempty X] (C : Code) :
    sat T g (pair C) M σ probe ↔ second C X (force (mat M)) := by
  have m : Prior (build (second C) (secondInv C)) := Or.inr (secondTwo C)
  have hm : pair C 1 = some ⟨_,m⟩ := rfl
  simp only [probe,sOld hm,sDis,sEq,sAtom]
  rfl

noncomputable def thirdF (S : Set Code) (C : Code) :=
  conj (imp (neg goodF) (neg ask))
    (imp goodF (imp probe (both ask (test (C ∈ S)))))

theorem sThird [Nonempty X] (S : Set Code) (C : Code) :
    sat T g (pair C) M σ (thirdF S C) ↔
    (¬good (mat M) → ¬T X (mat M)) ∧
    (good (mat M) → C = codes (mat M) → (T X (mat M) ↔ C ∈ S)) := by
  have h : named (pair C) 0 Set.univ := ⟨_,rfl⟩
  simp only [thirdF,sCon,sImp,sNeg,sAsk,sGood h,sProbe,sBoth,sTest]
  by_cases v : good (mat M)
  · rw [forced C v]
  · simp [v]

theorem thirdThree (S : Set Code) : Three (build (third S) (thirdInv S)) := by
  apply determine
  intro T g H X hx R
  let C := codes R
  have l : taut (thirdF S C,pair C) (build (third S) (thirdInv S)) := by
    intro Y hy N τ
    apply (sThird (M := N) (σ := τ) (g := thirdInv S) S C).mpr
    exact ⟨fun hn ht => hn ht.1, fun v e => by rw [e,third,and_iff_right v]⟩
  have a := (sThird (M := model R id) (σ := fun _ => hx.some) (g := g) S C).mp
    (H _ l X hx _ _)
  change (¬good R → ¬T X R) ∧ (good R → C = codes R → (T X R ↔ C ∈ S)) at a
  by_cases v : good R
  · exact (a.2 v rfl).trans (and_iff_right v).symm
  · exact iff_of_false (a.1 v) fun ht => v ht.1


-- A second copy of size zero lets a dummy column contradict itself,
-- even when the intended set of represented reals is empty.
abbrev Space := ℕ × Bit
def point (n : ℕ) : Space := (n,∅)
def initial (n : ℕ) := point '' Set.Iio n
def table (C : Code) (x y : Space) :=
  (x.2 ∈ C ∧ y.1 ∈ x.2) ∨ (x.2 ∉ C ∧ y = point 0)
def dataR (C : Code) : Rel4 Space := fun a b c d =>
  (a = d ∧ b ∈ initial a.1) ∨ (c = d ∧ table C a b)

theorem dataRow (C : Code) (x : Space) : row (dataR C) x = initial x.1 := by
  ext y
  constructor
  · rintro ⟨z,hz,h|h⟩
    · exact h.2
    · exact (hz h.1.symm).elim
  · intro h
    obtain ⟨z,hz⟩ := exists_ne x
    exact ⟨z,hz.symm,Or.inl ⟨rfl,h⟩⟩

theorem dataCol (C : Code) (x y : Space) : col (dataR C) x y ↔ table C x y := by
  constructor
  · rintro ⟨z,hz,h|h⟩
    · exact (hz h.1).elim
    · exact h.2
  · intro h
    obtain ⟨z,hz⟩ := exists_ne x
    exact ⟨z,hz.symm,Or.inr ⟨rfl,h⟩⟩

theorem initFin (n : ℕ) : (initial n).Finite := (Set.finite_Iio n).image _
theorem initCard (n : ℕ) : (initial n).ncard = n :=
  (Set.ncard_image_of_injective _ (show Function.Injective point from
    fun _ _ h => congrArg Prod.fst h)).trans (Set.ncard_Iio_nat n)

theorem dataGood (C : Code) : good (dataR C) := by
  simp only [good,dataRow]
  refine ⟨⟨point 0, by simp [point,initial]⟩,fun x => ⟨initFin _,Set.mem_univ _⟩,?_,?_⟩
  · intro x y
    exact (le_total x.1 y.1).imp (fun h => Set.image_mono (Set.Iio_subset_Iio h))
      (fun h => Set.image_mono (Set.Iio_subset_Iio h))
  · intro x
    refine ⟨point (x.1+1),point x.1,?_,?_⟩
    · rintro ⟨n,hn,he⟩
      exact (ne_of_lt hn) (congrArg Prod.fst he)
    · intro t
      change t ∈ initial (x.1+1) ↔ _
      have e : Set.Iio (x.1+1) = insert x.1 (Set.Iio x.1) := by
        ext n
        simp only [Set.mem_Iio,Set.mem_insert_iff]
        omega
      rw [initial,e,Set.image_insert_eq]
      rfl


theorem dataCodes (C : Code) : codes (dataR C) = C := by
  ext r
  simp only [codes,Set.mem_setOf_eq,dataRow,dataCol,bit,initFin,initCard,true_and]
  constructor
  · rintro ⟨x,hx⟩
    by_cases h : x.2 ∈ C
    · have e : x.2 = r := by
        ext n
        simpa [table,h,point] using hx (point n)
      rwa [← e]
    · have h0 : 0 ∈ r := (hx (point 0)).mp (Or.inr ⟨h,rfl⟩)
      have hn := (hx (0,Set.univ)).mpr h0
      simp [table,h,point] at hn
  · intro h
    exact ⟨(0,r),fun y => by simp [table,h]⟩

theorem thirdInjective : Function.Injective (fun S => build (third S) (thirdInv S)) := by
  intro S U he
  ext C
  let P : (Fin 4 → Space) → Prop := fun v => dataR C (v 0) (v 1) (v 2) (v 3)
  have same : (Nonempty Space ∧ third S Space (dataR C)) =
      (Nonempty Space ∧ third U Space (dataR C)) := by
    have aux (a b : (X : Type) → ((Fin 4 → X) → Prop) → Prop) (i j k l)
        (h : (⟨4,a,i,j⟩ : Quant) = ⟨4,b,k,l⟩) : a = b := by
      cases h
      rfl
    exact congrArg (fun a => a Space P) (aux _ _ _ _ _ _ he)
  simpa only [third,dataGood,dataCodes,show Nonempty Space from inferInstance,true_and]
    using iff_of_eq same

end Council


open Council in
theorem OMA.solution : type_of% @OMA.S_mo_503481.main := by
  exact diagonal (fun S => build (third S) (thirdInv S)) thirdInjective
    (fun _ => rfl) thirdThree
