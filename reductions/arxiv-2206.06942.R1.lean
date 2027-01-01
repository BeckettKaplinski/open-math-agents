import OMAStatements.S_arxiv_2206_06942
/-!
# Problem C on planar digraphs, reduction arxiv-2206.06942.R1

Credit: @PythonProgrammer77
Source: https://arxiv.org/abs/2206.06942, Section 2, Problem C.

Use the alternating layers of directed reachability, as in Thorup's planar
reachability decomposition. Each weak component chooses its own root.
A path stays in one layer or joins two consecutive layers. For a consecutive
pair we reverse the digraph if needed and orient the earlier levels in both
directions. The resulting graph uses the very same drawing. It retains exactly
the paths of interest, even when the original graph has cycles.

H1 asks for labels on the part reachable from a root. H2 only queries from
outside this part to inside it, under the assumption that every vertex with
an incident edge can reach the rooted part. These are also necessary cases
by restricting the requested decoder. The resulting constant in the general
case is at most 11 + 2a + 3b for constants a and b in H1 and H2 respectively.
-/
namespace OMA.R_arxiv_2206_06942_R1

open OMA.S_arxiv_2206_06942 Relation

/-- Rooted case. All nonisolated vertices are reachable from a common root. -/
def H1 : Prop :=
  ∃ (C : ℕ) (decode : List Bool → List Bool → Bool),
    ∀ (n : ℕ), 0 < n → ∀ (E : Fin n → Fin n → Prop), IsPlanar E →
      ∀ r : Fin n, (∀ u v, E u v → ReflTransGen E r u) →
      ∃ label : Fin n → List Bool,
        (∀ v, (label v).length ≤ C * (Nat.log2 n + 1)) ∧
        ∀ u v, ReflTransGen E r u → ReflTransGen E r v →
          (decode (label u) (label v) = true ↔ ReflTransGen E u v)

/-- Across a cut. The root and every nonisolated vertex have a common
successor. Queries go from outside the root's forward set to inside. -/
def H2 : Prop :=
  ∃ (C : ℕ) (decode : List Bool → List Bool → Bool),
    ∀ (n : ℕ), 0 < n → ∀ (E : Fin n → Fin n → Prop), IsPlanar E →
      ∀ r : Fin n, (∀ u v, E u v → ∃ w, ReflTransGen E r w ∧ ReflTransGen E v w) →
      ∃ label : Fin n → List Bool,
        (∀ v, (label v).length ≤ C * (Nat.log2 n + 1)) ∧
        ∀ u v, ¬ReflTransGen E r u → ReflTransGen E r v →
          (decode (label u) (label v) = true ↔ ReflTransGen E u v)

lemma rtc_flip {V : Type} {E : V → V → Prop} {u v : V} :
    ReflTransGen (fun x y => E y x) u v ↔ ReflTransGen E v u :=
  ⟨fun h => @ReflTransGen.swap _ (fun x y => E y x) v u h,
    fun h => @ReflTransGen.swap _ E u v h⟩

private lemma planar_sub {n : ℕ} {E F : Fin n → Fin n → Prop} (hg : IsPlanar E)
    (h : ∀ u v, F u v → E u v ∨ E v u) : IsPlanar F := by
  obtain ⟨p,hi,hv,he⟩ := hg
  have le : SimpleGraph.fromRel F ≤ SimpleGraph.fromRel E := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨huv.1, huv.2.elim (h u v) (fun hvu => (h v u hvu).symm)⟩
  exact ⟨p,hi,fun _ _ _ ha => hv _ _ _ (le ha),fun _ _ _ _ ha hb => he _ _ _ _ (le ha) (le hb)⟩

private lemma subpath {V : Type} {E : V → V → Prop} {a b : V}
    (h : ReflTransGen E a b) (P : V → Prop)
    (hp : ∀ v, ReflTransGen E a v → ReflTransGen E v b → P v) :
    ReflTransGen (fun x y => P x ∧ P y ∧ E x y) a b := by
  induction h with
  | refl => exact .refl
  | @tail z b hz hzb ih =>
    have hr := ReflTransGen.single hzb
    exact (ih (fun v hv h' => hp v hv (h'.trans hr))).tail
      ⟨hp z hz hr, hp b (hz.tail hzb) .refl,hzb⟩

private lemma bands {V : Type} (E : V → V → Prop) :
    let D := fun i : ℕ => if Even i then E else fun x y => E y x
    ∃ P : V → ℕ → V → Prop,
      (∀ r v, ¬ P r 0 v) ∧
      (∀ r i v, P r (i+1) v ↔ ∃ z, (z = r ∨ P r i z) ∧ ReflTransGen (D i) z v) ∧
      (∀ r i v, P r i v → P r (i+1) v) ∧
      (∀ r i a b, P r (i+1) a → ReflTransGen (D i) a b → P r (i+1) b) ∧
      (∀ r i a b, P r i b → ReflTransGen (D i) a b → P r i a) ∧
      (∀ r v, ReflTransGen (fun u v => E u v ∨ E v u) r v → ∃ i, P r (i+1) v) := by
  intro D
  let P := fun r : V => Nat.rec (motive := fun _ => V → Prop) (fun _ => False)
    (fun i prev v => ∃ z, (z = r ∨ prev z) ∧ ReflTransGen (D i) z v)
  have step (r : V) (i : ℕ) (v : V) :
      P r (i+1) v ↔ ∃ z, (z = r ∨ P r i z) ∧ ReflTransGen (D i) z v := Iff.rfl
  have inc (r : V) (i : ℕ) (v : V) (h : P r i v) : P r (i+1) v :=
    (step r i v).mpr ⟨v,Or.inr h,.refl⟩
  have closed (r : V) (i : ℕ) (a b : V) (h : P r (i+1) a)
      (e : ReflTransGen (D i) a b) : P r (i+1) b := by
    obtain ⟨z,hz,ha⟩ := (step r i a).mp h
    exact (step r i b).mpr ⟨z,hz,ha.trans e⟩
  have flip (i : ℕ) : D (i+1) = fun x y => D i y x := by
    by_cases hi : Even i <;> simp [D,Nat.even_add_one,hi]
  refine ⟨P, fun _ _ h => h, step, inc, closed, ?_, ?_⟩
  · intro r i a b hb he
    cases i with
    | zero => exact False.elim hb
    | succ i =>
      rw [flip] at he
      exact closed r i b a hb (rtc_flip.mp he)
  · intro r v path
    induction path with
    | refl => exact ⟨0,(step r 0 r).mpr ⟨r,Or.inl rfl,.refl⟩⟩
    | @tail u v prev e ih =>
      obtain ⟨i,hi⟩ := ih
      have hE : D i u v ∨ D i v u := by
        by_cases h : Even i
        · simpa [D,h] using e
        · simpa [D,h] using e.symm
      rcases hE with h | h
      · exact ⟨i,closed r i u v hi (.single h)⟩
      · refine ⟨i+1,closed r (i+1) u v (inc r (i+1) u hi) (.single ?_)⟩
        rwa [flip]

private lemma extendPath {V : Type} {E F : V → V → Prop} {a b : V}
    (h : ReflTransGen E a b) (he : ∀ u v, E u v → F u v) : ReflTransGen F a b :=
  ReflTransGen.mono he a b h

private lemma inner {V : Type} (E : V → V → Prop) (P : V → ℕ → V → Prop)
    (empty : ∀ r v, ¬ P r 0 v)
    (step : ∀ r i v, P r (i+1) v ↔ ∃ z, (z = r ∨ P r i z) ∧
      ReflTransGen (if Even i then E else fun x y => E y x) z v)
    (inc : ∀ r i v, P r i v → P r (i+1) v)
    (r : V) (i : ℕ) (v : V) (h : P r i v) :
    ReflTransGen (fun x y => P r i x ∧ P r i y ∧ (E x y ∨ E y x)) r v := by
  induction i generalizing v with
  | zero => exact False.elim (empty r v h)
  | succ i ih =>
    obtain ⟨z,hz,he⟩ := (step r i v).mp h
    have hz' : ReflTransGen (fun x y => P r (i+1) x ∧ P r (i+1) y ∧ (E x y ∨ E y x)) r z := by
      rcases hz with rfl | hz
      · exact .refl
      · exact extendPath (ih z hz) (fun x y hxy =>
          ⟨inc r i x hxy.1,inc r i y hxy.2.1,hxy.2.2⟩)
    have path := subpath he (P r (i+1)) (fun w hw _ => (step r i w).mpr ⟨z,hz,hw⟩)
    apply hz'.trans
    refine extendPath path ?_
    intro x y hxy
    refine ⟨hxy.1,hxy.2.1,?_⟩
    have e := hxy.2.2
    split_ifs at e
    · exact Or.inl e
    · exact Or.inr e

/-- Symmetrizing the older levels changes no paths that start outside them.
The edit works on the same embedding, even for graphs with directed cycles. -/
private lemma edit {n : ℕ} (E : Fin n → Fin n → Prop) (hg : IsPlanar E)
    (r : Fin n) (A B C : Fin n → Prop)
    (hab : ∀ x, A x → B x) (hbc : ∀ x, B x → C x)
    (conn : ∀ x, A x → ReflTransGen (fun u v => A u ∧ A v ∧ (E u v ∨ E v u)) r x)
    (ha : ∀ x y, A y → ReflTransGen E x y → A x)
    (hb : ∀ v, B v ↔ ∃ z, (z = r ∨ A z) ∧ ReflTransGen E z v)
    (hc : ∀ v, C v ↔ ∃ z, B z ∧ ReflTransGen E v z) :
    ∃ F : Fin n → Fin n → Prop, IsPlanar F ∧
      (∀ x, ReflTransGen F r x ↔ B x) ∧
      (∀ u v, F u v → ∃ w, ReflTransGen F r w ∧ ReflTransGen F v w) ∧
      (∀ u v, ¬ A u → C u → B v → (ReflTransGen F u v ↔ ReflTransGen E u v)) := by
  let F := fun u v => C u ∧ C v ∧ (E u v ∨ (A u ∧ A v ∧ E v u))
  have hbr : B r := (hb r).mpr ⟨r, Or.inl rfl,.refl⟩
  have fw (u v : Fin n) (h : B u) (e : ReflTransGen E u v) : B v := by
    obtain ⟨z,hz,hzu⟩ := (hb u).mp h
    exact (hb v).mpr ⟨z,hz,hzu.trans e⟩
  have into (u v : Fin n) (hv : B v) (h : ReflTransGen E u v) : ReflTransGen F u v := by
    have path := subpath h C (fun w _ hw => (hc w).mpr ⟨v,hv,hw⟩)
    exact extendPath path (fun x y hxy => ⟨hxy.1,hxy.2.1,Or.inl hxy.2.2⟩)
  have hreach (v : Fin n) : ReflTransGen F r v ↔ B v := by
    constructor
    · intro h
      induction h with
      | refl => exact hbr
      | @tail a b _ e ih =>
        rcases e.2.2 with h | h
        · exact fw a b ih (.single h)
        · exact hab b h.2.1
    · intro h
      obtain ⟨z,hz,he⟩ := (hb v).mp h
      suffices ReflTransGen F r z from this.trans (into z v h he)
      rcases hz with rfl | hz
      · exact .refl
      refine extendPath (conn z hz) ?_
      intro x y hxy
      refine ⟨hbc x (hab x hxy.1),hbc y (hab y hxy.2.1),?_⟩
      exact hxy.2.2.imp_right fun e => ⟨hxy.1,hxy.2.1,e⟩
  refine ⟨F,planar_sub hg ?_,hreach,?_,?_⟩
  · exact fun _ _ h => h.2.2.imp_right fun e => e.2.2
  · intro u v h
    obtain ⟨w,hw,hvw⟩ := (hc v).mp h.2.1
    exact ⟨w,(hreach w).mpr hw,into v w hw hvw⟩
  · intro u v hu _ hv
    refine ⟨?_,into u v hv⟩
    intro he
    clear hv
    induction he with
    | refl => exact .refl
    | @tail a b _ e ih =>
      rcases e.2.2 with h | h
      · exact ih.tail h
      · exact False.elim (hu (ha u a h.1 ih))

private lemma cutRoot {n : ℕ} (F : Fin n → Fin n → Prop) (hg : IsPlanar F) (r : Fin n) :
    ∃ T : Fin n → Fin n → Prop, IsPlanar T ∧
    (∀ u v, T u v → ReflTransGen T r u) ∧
    (∀ u v, ReflTransGen F r u → (ReflTransGen T u v ↔ ReflTransGen F u v)) := by
  let T := fun u v => ReflTransGen F r u ∧ ReflTransGen F r v ∧ F u v
  have same (u v : Fin n) (hu : ReflTransGen F r u) :
      ReflTransGen T u v ↔ ReflTransGen F u v :=
    ⟨fun h => extendPath h (fun _ _ e => e.2.2),
      fun h => subpath h _ (fun _ hw _ => hu.trans hw)⟩
  exact ⟨T,planar_sub hg (fun _ _ e => Or.inl e.2.2),
    fun u _ e => (same r u .refl).mpr e.1,same⟩

private lemma ranks {V : Type} (E : V → V → Prop) (P : V → ℕ → V → Prop)
    (empty : ∀ r v, ¬ P r 0 v)
    (inc : ∀ r i v, P r i v → P r (i+1) v)
    (closed : ∀ r i a b, P r (i+1) a →
      ReflTransGen (if Even i then E else fun x y => E y x) a b → P r (i+1) b)
    (cover : ∀ r v, ReflTransGen (fun u v => E u v ∨ E v u) r v → ∃ i, P r (i+1) v) :
    ∃ (R : V → V) (L : V → ℕ),
      (∀ v, P (R v) (L v + 1) v ∧ ¬ P (R v) (L v) v) ∧
      (∀ u v, ReflTransGen E u v → R u = R v ∧
        (L u = L v ∨ (L u = L v + 1 ∧ Even (L v)) ∨ (L v = L u + 1 ∧ ¬ Even (L u)))) := by
  classical
  let W := ReflTransGen (fun u v => E u v ∨ E v u)
  have sym : ∀ {a b}, W a b → W b a := by
    intro a b h
    change ReflTransGen _ _ _ at h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.head e.symm
  let comp := fun u => {v | W v u}
  have hne (u : V) : (comp u).Nonempty := ⟨u,.refl⟩
  let R := fun u => (hne u).choose
  have hroot (u v : V) (h : ReflTransGen E u v) : R u = R v := by
    have hw : W u v := extendPath h (fun _ _ e => Or.inl e)
    have heq : comp u = comp v := Set.ext fun a =>
      ⟨fun h => ReflTransGen.trans h hw,fun h => ReflTransGen.trans h (sym hw)⟩
    have hco : ∀ A B : Set V, A = B → ∀ hA : A.Nonempty, ∀ hB : B.Nonempty, hA.choose = hB.choose := by
      rintro A B rfl hA hB
      rfl
    exact hco _ _ heq (hne u) (hne v)
  have hex (u : V) : ∃ i, P (R u) (i+1) u := cover _ _ (hne u).choose_spec
  let L := fun u => Nat.find (hex u)
  have hle (v : V) (i : ℕ) (hi : P (R v) (i+1) v) : L v ≤ i := Nat.find_min' (hex v) hi
  have hmem (v : V) : P (R v) (L v + 1) v := Nat.find_spec (hex v)
  refine ⟨R,L,fun v => ⟨hmem v,?_⟩,?_⟩
  · intro h
    cases he : L v with
    | zero => rw [he] at h; exact empty _ _ h
    | succ i =>
      rw [he] at h
      have := hle v i h
      omega
  intro u v h
  have e := hroot u v h
  have plus (i : ℕ) (hi : Even i) (hu : P (R u) (i+1) u) : L v ≤ i := by
    apply hle
    rw [← e]
    apply closed _ _ _ _ hu
    simpa only [if_pos hi] using h
  have minus (i : ℕ) (hi : ¬ Even i) (hv : P (R v) (i+1) v) : L u ≤ i := by
    apply hle
    rw [e]
    apply closed _ _ _ _ hv
    rw [if_neg hi]
    exact rtc_flip.mpr h
  have hv : L v ≤ L u + 1 := by
    by_cases hi : Even (L u)
    · exact (plus _ hi (hmem u)).trans (Nat.le_succ _)
    · exact plus _ (Nat.even_add_one.mpr hi) (inc _ _ _ (hmem u))
  have hu : L u ≤ L v + 1 := by
    by_cases hi : Even (L v)
    · exact minus _ (by simpa only [Nat.even_add_one,not_not] using hi) (inc _ _ _ (hmem v))
    · exact (minus _ hi (hmem v)).trans (Nat.le_succ _)
  refine ⟨e,?_⟩
  rcases lt_trichotomy (L u) (L v) with hlt | heq | hgt
  · exact Or.inr (Or.inr ⟨by omega,fun hi => hlt.not_ge (plus _ hi (hmem u))⟩)
  · exact Or.inl heq
  · exact Or.inr (Or.inl ⟨by omega,Classical.byContradiction fun hi => hgt.not_ge (minus _ hi (hmem v))⟩)

private lemma localLabels {n : ℕ} (E : Fin n → Fin n → Prop) (hg : IsPlanar E)
    (P : Fin n → ℕ → Fin n → Prop)
    (empty : ∀ r v, ¬ P r 0 v)
    (step : ∀ r i v, P r (i+1) v ↔ ∃ z, (z = r ∨ P r i z) ∧
      ReflTransGen (if Even i then E else fun x y => E y x) z v)
    (inc : ∀ r i v, P r i v → P r (i+1) v)
    (back : ∀ r i a b, P r i b →
      ReflTransGen (if Even i then E else fun x y => E y x) a b → P r i a)
    (R : Fin n → Fin n) (L : Fin n → ℕ)
    (hmem : ∀ v, P (R v) (L v + 1) v ∧ ¬ P (R v) (L v) v)
    (a b : ℕ) (f g : List Bool → List Bool → Bool)
    (one : ∀ T : Fin n → Fin n → Prop, IsPlanar T →
      ∀ r : Fin n, (∀ u v, T u v → ReflTransGen T r u) →
      ∃ l : Fin n → List Bool, (∀ v, (l v).length ≤ a) ∧
        ∀ u v, ReflTransGen T r u → ReflTransGen T r v →
          (f (l u) (l v) = true ↔ ReflTransGen T u v))
    (two : ∀ F : Fin n → Fin n → Prop, IsPlanar F →
      ∀ r : Fin n, (∀ u v, F u v → ∃ w, ReflTransGen F r w ∧ ReflTransGen F v w) →
      ∃ l : Fin n → List Bool, (∀ v, (l v).length ≤ b) ∧
        ∀ u v, ¬ReflTransGen F r u → ReflTransGen F r v →
          (g (l u) (l v) = true ↔ ReflTransGen F u v)) :
    ∀ (r : Fin n) (i : ℕ), ∃ s t : Fin n → List Bool,
      (∀ v, (s v).length ≤ a) ∧ (∀ v, (t v).length ≤ b) ∧
      (∀ u v, R u = r → L u = i → R v = r → L v = i →
        (f (s u) (s v) = true ↔ if Even i then ReflTransGen E u v else ReflTransGen E v u)) ∧
      (∀ u v, R u = r → L u = i+1 → R v = r → L v = i →
        (g (t u) (t v) = true ↔ if Even i then ReflTransGen E u v else ReflTransGen E v u)) := by
  intro r i
  let D := if Even i then E else fun x y => E y x
  have hd : IsPlanar D := by
    unfold D
    split_ifs
    · exact hg
    · exact planar_sub hg (fun x y h => Or.inr h)
  have dd (u v : Fin n) : ReflTransGen D u v ↔
      if Even i then ReflTransGen E u v else ReflTransGen E v u := by
    unfold D
    split_ifs
    · exact Iff.rfl
    · exact rtc_flip
  have conn (x : Fin n) (hx : P r i x) :
      ReflTransGen (fun u v => P r i u ∧ P r i v ∧ (D u v ∨ D v u)) r x := by
    refine extendPath (inner E P empty step inc r i x hx) ?_
    intro u v h
    refine ⟨h.1,h.2.1,?_⟩
    unfold D
    split_ifs
    · exact h.2.2
    · exact h.2.2.symm
  have hc (v : Fin n) : P r (i+2) v ↔ ∃ z, P r (i+1) z ∧ ReflTransGen D v z := by
    have flip : (if Even (i+1) then E else fun x y => E y x) = fun x y => D y x := by
      by_cases h : Even i <;> simp [D,Nat.even_add_one,h]
    rw [step,flip]
    constructor
    · rintro ⟨z,hz,h⟩
      refine ⟨z,?_,rtc_flip.mp h⟩
      rcases hz with rfl | hz
      · exact (step _ _ _).mpr ⟨_,Or.inl rfl,.refl⟩
      · exact hz
    · rintro ⟨z,hz,h⟩
      exact ⟨z,Or.inr hz,rtc_flip.mpr h⟩
  obtain ⟨F,hF,hroot,hcoincide,hpath⟩ := edit D hd r (P r i) (P r (i+1)) (P r (i+2))
    (inc r i) (inc r (i+1)) conn (back r i) (step r i) hc
  obtain ⟨T,hT,htr,heq⟩ := cutRoot F hF r
  obtain ⟨s,hs,hf⟩ := one T hT r htr
  obtain ⟨t,ht,hg'⟩ := two F hF r hcoincide
  refine ⟨s,t,hs,ht,?_,?_⟩
  · intro u v hru hlu hrv hlv
    have hu := hmem u
    have hv := hmem v
    rw [hru,hlu] at hu
    rw [hrv,hlv] at hv
    have hru' := (hroot u).mpr hu.1
    have hrv' := (hroot v).mpr hv.1
    exact (hf u v ((heq r u .refl).mpr hru') ((heq r v .refl).mpr hrv')).trans
      ((heq u v hru').trans ((hpath u v hu.2 (inc _ _ _ hu.1) hv.1).trans (dd u v)))
  · intro u v hru hlu hrv hlv
    have hu := hmem u
    have hv := hmem v
    rw [hru,hlu] at hu
    rw [hrv,hlv] at hv
    exact (hg' u v (fun h => hu.2 ((hroot u).mp h)) ((hroot v).mpr hv.1)).trans
      ((hpath u v (fun h => hu.2 (inc _ _ _ h)) hu.1 hv.1).trans (dd u v))

private lemma pairCode :
    ∃ (put : List Bool → List Bool → List Bool) (left right : List Bool → List Bool),
      (∀ x y, left (put x y) = x) ∧ (∀ x y, right (put x y) = y) ∧
      (∀ x y, (put x y).length = 2 * x.length + 1 + y.length) := by
  classical
  let pack := fun (x y : List Bool) => x.flatMap (fun b => [true,b]) ++ false :: y
  have inject : Function.Injective (fun p : List Bool × List Bool => pack p.1 p.2) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    change pack x y = pack u v at h
    induction x generalizing u with
    | nil =>
      cases u with
      | nil =>
        have := (show y = v by simpa [pack] using h)
        rw [this]
      | cons a u => simp [pack] at h
    | cons b x ih =>
      cases u with
      | nil => simp [pack] at h
      | cons a u =>
        have he : b = a ∧ pack x y = pack u v := by simpa [pack] using h
        obtain ⟨hx,hy⟩ := Prod.mk.inj (ih u he.2)
        rw [he.1,hx,hy]
  let inv := Function.invFun (fun p : List Bool × List Bool => pack p.1 p.2)
  have h (x y : List Bool) : inv (pack x y) = (x,y) := Function.leftInverse_invFun inject (x,y)
  refine ⟨pack,fun w => (inv w).1,fun w => (inv w).2,
    fun x y => congrArg Prod.fst (h x y),fun x y => congrArg Prod.snd (h x y),?_⟩
  intro x y
  have hx : (x.flatMap fun b => [true,b]).length = 2 * x.length := by
    induction x with
    | nil => simp
    | cons a x ih =>
      rw [List.flatMap_cons, List.length_append, ih,List.length_cons]
      simp
      omega
  simp only [pack,List.length_append,hx,List.length_cons]
  omega

private lemma identifiers {n : ℕ} {I : Type} (key : Fin n → I) :
    ∃ name : I → List Bool, (∀ i, (name i).length ≤ n.log2 + 1) ∧
      ∀ i v, name i = name (key v) ↔ i = key v := by
  classical
  have hc : Fintype.card (Set.range key) ≤ Fintype.card (Fin (n.log2+1) → Bool) := by
    refine (Fintype.card_range_le key).trans ?_
    simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using
      (Nat.lt_log2_self (n := n)).le
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hc
  let name := fun i : I => if h : i ∈ Set.range key then List.ofFn (code ⟨i,h⟩) else []
  refine ⟨name,?_,?_⟩
  · intro i
    unfold name
    split <;> simp
  intro i v
  refine ⟨?_,congrArg name⟩
  have hkv := Set.mem_range_self v (f := key)
  by_cases h : i ∈ Set.range key
  · simp only [name, dif_pos h,dif_pos hkv]
    intro e
    exact congrArg Subtype.val (code.injective (List.ofFn_injective e))
  · intro e
    have := congrArg List.length e
    simp only [name,dif_neg h,dif_pos hkv,List.length_nil,List.length_ofFn] at this
    omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_06942.main := by
  classical
  rintro ⟨a,f,one⟩ ⟨b,g,two⟩
  obtain ⟨put,left,right,hl,hr,hlen⟩ := pairCode
  let key := left
  let prev := fun x => left (right x)
  let asc := fun x => left (right (right x)) = [true]
  let same := fun x => left (right (right (right x)))
  let inside := fun x => left (right (right (right (right x))))
  let outside := fun x => right (right (right (right (right x))))
  let decoder := fun x y => decide (
    (key x = key y ∧ (if asc x then f (same x) (same y) = true else f (same y) (same x) = true)) ∨
    (prev x = key y ∧ asc y ∧ g (outside x) (inside y) = true) ∨
    (prev y = key x ∧ ¬ asc x ∧ g (outside y) (inside x) = true))
  refine ⟨11 + 2*a + 3*b, decoder, ?_⟩
  intro n hn E hg
  obtain ⟨P,empty,step,inc,closed,back,cover⟩ := bands E
  obtain ⟨R,L,hmem,hpath⟩ := ranks E P empty inc closed cover
  let W := n.log2 + 1
  choose s t hs ht hsame hcross using localLabels E hg P empty step inc back R L hmem
    (a*W) (b*W) f g (one n hn) (two n hn)
  let index := fun u => (R u,L u + 1)
  obtain ⟨id,len,unique⟩ := identifiers index
  let tag := fun u => if Even (L u) then [true] else []
  let label := fun u => put (id (index u)) (put (id (R u,L u)) (put (tag u)
    (put (s (R u) (L u) u) (put (t (R u) (L u) u) (t (R u) (L u - 1) u)))))
  refine ⟨label,?_,?_⟩
  · intro u
    have h₁ : (id (index u)).length ≤ W := len _
    have h₂ : (id (R u,L u)).length ≤ W := len _
    have h₃ : (tag u).length ≤ 1 := by unfold tag; split <;> simp
    have h₄ := hs (R u) (L u) u
    have h₅ := ht (R u) (L u) u
    have h₆ := ht (R u) (L u - 1) u
    change (label u).length ≤ (11 + 2*a + 3*b)*W
    simp only [label,hlen,add_mul,mul_assoc]
    omega
  have hk (u v : Fin n) : key (label u) = key (label v) ↔ R u = R v ∧ L u = L v := by
    simp only [key,label,hl]
    rw [unique]
    simp [index]
  have hp (u v : Fin n) : prev (label u) = key (label v) ↔ R u = R v ∧ L u = L v + 1 := by
    simp only [prev,key,label,hr,hl]
    rw [unique]
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  have ha (u : Fin n) : asc (label u) ↔ Even (L u) := by
    simp only [asc,label,hr,hl]
    by_cases h : Even (L u) <;> simp [tag,h]
  have localTest (u v : Fin n) (h : R u = R v ∧ L u = L v) :
      (if asc (label u) then f (same (label u)) (same (label v)) = true
        else f (same (label v)) (same (label u)) = true) ↔ ReflTransGen E u v := by
    by_cases hdir : Even (L u)
    · rw [if_pos ((ha u).mpr hdir)]
      simp only [same,label,hr,hl,h.1,h.2]
      have hh := hsame (R v) (L v) u v h.1 h.2 rfl rfl
      rwa [if_pos (h.2 ▸ hdir)] at hh
    · rw [if_neg (mt (ha u).mp hdir)]
      simp only [same,label,hr,hl,h.1,h.2]
      have hh := hsame (R v) (L v) v u rfl rfl h.1 h.2
      rwa [if_neg (h.2 ▸ hdir)] at hh
  have crossTest (u v : Fin n) (h : R u = R v ∧ L u = L v + 1) :
      g (outside (label u)) (inside (label v)) = true ↔
      if Even (L v) then ReflTransGen E u v else ReflTransGen E v u := by
    simp only [outside,inside,label,hr,hl,h.1,h.2,Nat.add_sub_cancel]
    exact hcross (R v) (L v) u v h.1 h.2 rfl rfl
  intro u v
  unfold decoder
  rw [decide_eq_true_eq, hk,hp,hp]
  constructor
  · rintro (⟨h,htest⟩ | ⟨h,ha',htest⟩ | ⟨h,ha',htest⟩)
    · exact (localTest _ _ h).mp htest
    · have hh := (crossTest _ _ h).mp htest
      rwa [if_pos ((ha v).mp ha')] at hh
    · have hh := (crossTest _ _ h).mp htest
      rwa [if_neg (mt (ha u).mpr ha')] at hh
  · intro h
    obtain ⟨he,heq | ⟨heq,hd⟩ | ⟨heq,hd⟩⟩ := hpath _ _ h
    · exact Or.inl ⟨⟨he,heq⟩,(localTest u v ⟨he,heq⟩).mpr h⟩
    · refine Or.inr (Or.inl ⟨⟨he,heq⟩,(ha v).mpr hd,(crossTest u v ⟨he,heq⟩).mpr ?_⟩)
      rwa [if_pos hd]
    · refine Or.inr (Or.inr ⟨⟨he.symm,heq⟩,mt (ha u).mp hd,(crossTest v u ⟨he.symm,heq⟩).mpr ?_⟩)
      rwa [if_neg hd]

end OMA.R_arxiv_2206_06942_R1
