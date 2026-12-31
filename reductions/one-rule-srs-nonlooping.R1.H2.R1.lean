import OMAReductions.R_one_rule_srs_nonlooping_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_one_rule_srs_nonlooping_R1_H2_R1
open OMA.S_one_rule_srs_nonlooping
open scoped Classical

/-- It suffices to test loops on tiled seeds, even if a putative loop
is originally witnessed on an arbitrary binary string. -/
def H1 : Prop := ∀ m : ℕ,
  let wt := fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1
  let good := fun u : List (Fin 2) => u.length = m ∧ u ≠ [] ∧ (u.map wt).sum = 0 ∧
    ∀ a b, u = a ++ b → a ≠ [] → b ≠ [] → 0 < (a.map wt).sum ∧ (a.map wt).sum ≤ 3
  let tiled := fun w => ∃ L : List {u // good u}, w = L.flatMap Subtype.val
  ∀ l r, tiled l → tiled r → l ≠ [] → r ≠ [] → Looping l r →
    ∃ w p q, tiled w ∧ tiled p ∧ tiled q ∧
      Relation.TransGen (srsStep l r) w (p ++ w ++ q)

/-- Binary search space. All tokens are primitive Dyck words of common
length m and height at most three. Only tiled loop witnesses are tested. -/
def H2 : Prop := ∃ m : ℕ,
  let wt := fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1
  let good := fun u : List (Fin 2) => u.length = m ∧ u ≠ [] ∧ (u.map wt).sum = 0 ∧
    ∀ a b, u = a ++ b → a ≠ [] → b ≠ [] → 0 < (a.map wt).sum ∧ (a.map wt).sum ≤ 3
  let tiled := fun w => ∃ L : List {u // good u}, w = L.flatMap Subtype.val
  ∃ l r, tiled l ∧ tiled r ∧ l ≠ [] ∧ l.length < r.length ∧
    (∃ f : ℕ → List (Fin 2), (∀ i, tiled (f i)) ∧ ∀ i, srsStep l r (f i) (f (i+1))) ∧
    ∀ w p q, tiled w → tiled p → tiled q →
      ¬ Relation.TransGen (srsStep l r) w (p ++ w ++ q)

variable {α : Type} {m : ℕ} {C : α → List (Fin 2)}

/-- No nonempty proper suffix of a token can start another token.
Such a suffix has negative weight, whereas every prefix has nonnegative weight. -/
lemma no_cross {wt : Fin 2 → ℤ}
    (hz : ∀ i, ((C i).map wt).sum = 0)
    (hpos : ∀ i a b, C i = a ++ b → a ≠ [] → b ≠ [] → 0 < (a.map wt).sum)
    (i j : α) (a b e : List (Fin 2)) (h : C i = a ++ b) (ha : a ≠ [])
    (hb : b ≠ []) (he : C j = b ++ e) : False := by
  have hp := hpos i a b h ha hb
  have hu := hz i
  rw [h,List.map_append,List.sum_append] at hu
  by_cases hne : e = []
  · rw [hne,List.append_nil] at he
    have hv := hz j
    rw [he] at hv
    omega
  · have := hpos j b e he hb hne
    omega

lemma cmp_prefix {β : Type} {a b x y : List β}
    (h : a ++ x = b ++ y) (hl : a.length ≤ b.length) :
    ∃ u, b = a ++ u ∧ x = u ++ y := by
  rcases List.append_eq_append_iff.mp h with h|⟨u,hu,he⟩
  · exact h
  rw [hu,List.length_append] at hl
  have : u = [] := List.length_eq_zero_iff.mp (by omega)
  subst u
  exact ⟨[],by simpa using hu.symm,by simpa using he.symm⟩

/-- Scan all positions, including those of malformed words. A tile
separates its two contexts. An arbitrary cut may split off extra matches. -/
lemma scanner (hlen : ∀ i, (C i).length = m) (hm : 0 < m)
    (hin : Function.Injective C)
    (hn : ∀ i j a b e, C i = a ++ b → a ≠ [] → b ≠ [] → C j = b ++ e → False) :
    ∃ D : List (Fin 2) → List α,
      (∀ x y, ∃ z, D (x ++ y) = D x ++ z ++ D y) ∧
      (∀ x y (L : List α), L ≠ [] → D (x ++ L.flatMap C ++ y) = D x ++ L ++ D y) := by
  let start := fun w : List (Fin 2) => ∃ i z, w = C i ++ z
  let read := fun w => if h : start w then [h.choose] else []
  let D := fun w : List (Fin 2) => w.tails.flatMap read
  have short (w : List (Fin 2)) (hw : w.length < m) : read w = [] := by
    have hn' : ¬ start w := by
      rintro ⟨i,z,rfl⟩
      rw [List.length_append,hlen] at hw
      omega
    exact dif_neg hn'
  have dnil : D [] = [] := by
    change read [] ++ [] = []
    rw [short [] hm]; rfl
  have dcons (a : Fin 2) (w : List (Fin 2)) : D (a::w) = read (a::w) ++ D w := by
    simp only [D,List.tails_cons,List.flatMap_cons]
  have dshort (w : List (Fin 2)) (hw : w.length < m) : D w = [] := by
    induction w with
    | nil => exact dnil
    | cons a w ih =>
      rw [dcons,short _ hw,ih (by simp only [List.length_cons] at hw; omega)]
      rfl
  have stable (x y : List (Fin 2)) (hx : m ≤ x.length) : read (x ++ y) = read x := by
    have eq : start (x ++ y) ↔ start x := by
      constructor
      · rintro ⟨i,z,h⟩
        obtain ⟨u,hu,_⟩ := cmp_prefix h.symm ((hlen i).trans_le hx)
        exact ⟨i,u,hu⟩
      · rintro ⟨i,z,rfl⟩
        exact ⟨i,z ++ y,List.append_assoc _ _ _⟩
    by_cases h : start x
    · simp only [read,dif_pos h,dif_pos (eq.mpr h)]
      congr 1
      apply hin
      obtain ⟨u,hu⟩ := h.choose_spec
      obtain ⟨v,hv⟩ := (eq.mpr h).choose_spec
      have he := (congrArg (· ++ y) hu).symm.trans hv
      rw [List.append_assoc] at he
      obtain ⟨z,hz,_⟩ := cmp_prefix he (by rw [hlen,hlen])
      have hs := congrArg List.length hz
      rw [List.length_append,hlen,hlen] at hs
      rw [List.length_eq_zero_iff.mp (by omega : z.length = 0),List.append_nil] at hz
      exact hz
    · simp only [read,dif_neg h,dif_neg (mt eq.mp h)]
  have cut (x y : List (Fin 2)) : ∃ z, D (x ++ y) = D x ++ z ++ D y := by
    induction x with
    | nil => exact ⟨[],by simp [dnil]⟩
    | cons a x ih =>
      obtain ⟨z,hz⟩ := ih
      rw [List.cons_append,dcons,hz,dcons]
      by_cases hx : m ≤ (a::x).length
      · exact ⟨z,by rw [← List.cons_append,stable _ _ hx]; simp⟩
      · have hl : x.length < m := by simp only [List.length_cons] at hx; omega
        exact ⟨read (a::(x ++ y)) ++ z,by rw [short (a::x) (by omega),dshort _ hl]; simp⟩

  have skip (i : α) (a b y : List (Fin 2)) (ha : a ≠ []) (he : C i = a ++ b) :
      D (b ++ y) = D y := by
    induction b generalizing a with
    | nil => rfl
    | cons c b ih =>
      have hns : ¬ start ((c::b) ++ y) := by
        rintro ⟨j,z,hj⟩
        have hs := congrArg List.length he
        rw [hlen,List.length_append] at hs
        obtain ⟨e,hj',_⟩ := cmp_prefix hj (by rw [hlen]; omega)
        exact hn i j a (c::b) e he ha (by simp) hj'
      rw [List.cons_append,dcons]
      have hr : read (c::(b ++ y)) = [] := dif_neg hns
      rw [hr,List.nil_append]
      exact ih (a ++ [c]) (by simp) (by simpa using he)
  have head (i : α) (y : List (Fin 2)) : D (C i ++ y) = i :: D y := by
    have hs : start (C i ++ y) := ⟨i,y,rfl⟩
    have hr : read (C i ++ y) = [i] := by
      simp only [read,dif_pos hs]
      congr 1
      apply hin
      obtain ⟨z,hz⟩ := hs.choose_spec
      obtain ⟨e,he,_⟩ := cmp_prefix hz (by rw [hlen,hlen])
      have h := congrArg List.length he
      rw [List.length_append,hlen,hlen] at h
      rw [List.length_eq_zero_iff.mp (by omega : e.length = 0),List.append_nil] at he
      exact he
    cases he : C i with
    | nil => have h := hlen i; simp [he] at h; omega
    | cons c b =>
      rw [he,List.cons_append] at hr
      rw [List.cons_append,dcons,hr,skip i [c] b y (by simp) he]
      rfl
  have left (x : List (Fin 2)) (i : α) (y : List (Fin 2)) :
      D (x ++ (C i ++ y)) = D x ++ D (C i ++ y) := by
    induction x with
    | nil => simp [dnil]
    | cons c x ih =>
      have hr : read ((c::x) ++ (C i ++ y)) = read (c::x) := by
        by_cases hl : m ≤ (c::x).length
        · exact stable _ _ hl
        have hns : ¬ start ((c::x) ++ (C i ++ y)) := by
          rintro ⟨j,z,hj⟩
          obtain ⟨b,hb,hb'⟩ := cmp_prefix hj (by rw [hlen]; omega)
          have h := congrArg List.length hb
          rw [hlen,List.length_append] at h
          obtain ⟨e,he,_⟩ := cmp_prefix hb'.symm (by rw [hlen]; omega)
          exact hn j i (c::x) b e hb (by simp) (by intro he; rw [he,List.length_nil] at h; omega) he
        exact (show read ((c::x) ++ (C i ++ y)) = [] from dif_neg hns).trans
          (short (c::x) (by omega)).symm
      rw [List.cons_append] at hr
      rw [List.cons_append,dcons,hr,dcons,ih,List.append_assoc]
  have many (L : List α) (y : List (Fin 2)) : D (L.flatMap C ++ y) = L ++ D y := by
    induction L with
    | nil => simp
    | cons i L ih => rw [List.flatMap_cons,List.append_assoc,head,ih]; rfl
  refine ⟨D,cut,?_⟩
  rintro x y (_|⟨i,L⟩) h
  · contradiction
  · rw [List.flatMap_cons,List.append_assoc,List.append_assoc,left,head,many]
    simp

/-- Project a loop through the scanner. F is any output morphism, so
one can either decode to the source alphabet or retile in binary. -/
lemma project {k : ℕ} {wt : Fin 2 → ℤ} (hlen : ∀ i, (C i).length = m) (hm : 0 < m)
    (hin : Function.Injective C) (hz : ∀ i, ((C i).map wt).sum = 0)
    (hpos : ∀ i a b, C i = a ++ b → a ≠ [] → b ≠ [] → 0 < (a.map wt).sum)
    (F : List α → List (Fin k)) (hF : ∀ x y, F (x ++ y) = F x ++ F y)
    {l r : List α} (hl : l ≠ []) (hr : r ≠ [])
    (loop : Looping (l.flatMap C) (r.flatMap C)) :
    ∃ w p q, Relation.TransGen (srsStep (F l) (F r)) (F w) (F p ++ F w ++ F q) := by
  obtain ⟨D,cut,parse⟩ := scanner hlen hm hin (no_cross hz hpos)
  have step : srsStep (l.flatMap C) (r.flatMap C) ≤
      Function.onFun (srsStep (F l) (F r)) (fun w => F (D w)) := by
    rintro _ _ ⟨x,y,rfl,rfl⟩
    refine ⟨F (D x),F (D y),?_,?_⟩
    · dsimp only
      rw [parse x y l hl,hF,hF]
    · dsimp only
      rw [parse x y r hr,hF,hF]
  obtain ⟨w,p,q,h⟩ := loop
  obtain ⟨u,hu⟩ := cut p w
  obtain ⟨v,hv⟩ := cut (p ++ w) q
  refine ⟨D w,D p ++ u,v ++ D q,?_⟩
  have hp : Relation.TransGen (srsStep (F l) (F r)) (F (D w)) (F (D (p ++ w ++ q))) :=
    Relation.TransGen.lift _ step _ _ h
  rw [hv,hu,List.append_assoc (D p ++ u ++ D w),hF,hF] at hp
  exact hp

theorem retraction : H1 := by
  intro m wt good tiled l r h₁ h₂ hl hr h
  obtain ⟨L,rfl⟩ := h₁
  obtain ⟨R,rfl⟩ := h₂
  let C : {u // good u} → List (Fin 2) := Subtype.val
  have hL : L ≠ [] := by intro he; subst L; exact hl rfl
  have hR : R ≠ [] := by intro he; subst R; exact hr rfl
  have hm : 0 < m := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil L hL
    rw [← i.property.1]
    exact List.length_pos_iff.mpr i.property.2.1
  obtain ⟨w,p,q,hp⟩ := project (C := C) (m := m) (wt := wt)
    (fun i => i.property.1) hm Subtype.val_injective (fun i => i.property.2.2.1)
    (fun i a b he ha hb => (i.property.2.2.2 a b he ha hb).1)
    (fun w => w.flatMap C) (fun _ _ => List.flatMap_append) hL hR h
  exact ⟨_,_,_,⟨w,rfl⟩,⟨p,rfl⟩,⟨q,rfl⟩,hp⟩

theorem main : H1 → H2 → OMA.R_one_rule_srs_nonlooping_R1.H2 := by
  intro h₁ h₂
  obtain ⟨m,l,r,tl,tr,hl,hg,⟨f,_,hf⟩,hloop⟩ := h₂
  have hr : r ≠ [] := List.length_pos_iff.mp (by omega)
  have no : ¬ Looping l r := by
    intro h
    obtain ⟨w,p,q,hw,hp,hq,hs⟩ := h₁ m l r tl tr hl hr h
    exact hloop w p q hw hp hq hs
  refine ⟨2,l,r,f 0,hl,fun N => ⟨⟨f,rfl,fun i _ => hf i⟩,?_⟩⟩
  intro d _ v _ g hstart hsteps p q he
  have path (i : ℕ) (hi : i ≤ d) : Relation.TransGen (srsStep l r) (l ++ v) (g i) := by
    induction i with
    | zero => exact .single ⟨[],v,rfl,hstart⟩
    | succ i ih => exact (ih (by omega)).tail (hsteps i hi)
  apply no
  exact ⟨l ++ v,p,q,he ▸ path d le_rfl⟩

/-- Uniform binary tokens. Two initial up-steps and two final down-steps
surround pairs 01 and 10. The maximum height is three, regardless of k. -/
theorem codes (k : ℕ) :
  let m := 2*(k.log2+1)+4
  let wt := fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1
  let good := fun u : List (Fin 2) => u.length = m ∧ u ≠ [] ∧ (u.map wt).sum = 0 ∧
    ∀ a b, u = a ++ b → a ≠ [] → b ≠ [] → 0 < (a.map wt).sum ∧ (a.map wt).sum ≤ 3
  ∃ C : Fin k → List (Fin 2), Function.Injective C ∧ ∀ i, good (C i) := by
  intro m wt good
  let t := k.log2+1
  have hc : Fintype.card (Fin k) ≤ Fintype.card (Fin t → Bool) := by
    simp only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    exact Nat.lt_log2_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let pair : Bool → List (Fin 2) := fun b => if b then [0,1] else [1,0]
  let payload (u : List Bool) := u.flatMap pair
  have len (u : List Bool) : (payload u).length = 2*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change (pair b ++ payload u).length = _
      have hb : (pair b).length = 2 := by cases b <;> rfl
      rw [List.length_append,hb,ih,List.length_cons]
      omega
  have inj : Function.Injective payload := by
    intro u
    induction u with
    | nil =>
      intro v he
      have hv := congrArg List.length he
      rw [len,len,List.length_nil] at hv
      exact (List.length_eq_zero_iff.mp (by omega : v.length = 0)).symm
    | cons b u ih =>
      rintro (_|⟨c,v⟩) he
      · have hv := congrArg List.length he
        rw [len,len,List.length_nil,List.length_cons] at hv
        omega
      change pair b ++ payload u = pair c ++ payload v at he
      cases b <;> cases c <;> simp [pair] at he ⊢ <;> exact ih he
  have zero (u : List Bool) : ((payload u).map wt).sum = 0 := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change ((pair b ++ payload u).map wt).sum = 0
      rw [List.map_append,List.sum_append,ih]
      cases b <;> norm_num [wt,pair]
  have pre (u : List Bool) (a b : List (Fin 2)) (h : payload u ++ [1,1] = a ++ b)
      (hb : b ≠ []) : -1 ≤ (a.map wt).sum ∧ (a.map wt).sum ≤ 1 := by
    induction u generalizing a with
    | nil =>
      change [1,1] = a ++ b at h
      rcases a with _|⟨x,_|⟨y,z⟩⟩
      · simp
      · simp at h; rw [← h.1]; norm_num [wt]
      · have hl := congrArg List.length h
        have := List.length_pos_iff.mpr hb
        simp only [List.length_append,List.length_cons,List.length_nil] at hl
        omega
    | cons c u ih =>
      change pair c ++ payload u ++ [1,1] = _ at h
      rcases a with _|⟨x,_|⟨y,z⟩⟩
      · simp
      · fin_cases x <;> norm_num [wt]
      · cases c <;> simp [pair] at h <;>
          obtain ⟨rfl,rfl,h⟩ := h <;>
          have := ih z h <;> norm_num [wt] at * <;> omega
  let C := fun i => [0,0] ++ payload (List.ofFn (e i)) ++ [1,1]
  refine ⟨C,?_,?_⟩
  · intro i j h
    exact e.injective (List.ofFn_injective (inj (List.append_cancel_left (List.append_cancel_right h))))
  intro i
  refine ⟨?_,by simp [C],?_,?_⟩
  · simp only [C,List.length_append,len,List.length_ofFn,List.length_cons,List.length_nil,m,t]
    omega
  · simp only [C,List.map_append,List.sum_append,zero]
    norm_num [wt]
  · intro a b h ha hb
    rcases a with _|⟨x,_|⟨y,z⟩⟩
    · contradiction
    · simp [C] at h; rw [← h.1]; norm_num [wt]
    · simp [C] at h
      obtain ⟨rfl,rfl,h⟩ := h
      have := pre _ z b h hb
      norm_num [wt] at this ⊢
      omega

lemma grows {k : ℕ} {l r : List (Fin k)} {f : ℕ → List (Fin k)}
    (step : ∀ i, srsStep l r (f i) (f (i+1))) (hno : ¬ Looping l r) :
    l.length < r.length := by
  have size (i : ℕ) : (f (i+1)).length + l.length = (f i).length + r.length := by
    obtain ⟨x,y,h,h'⟩ := step i
    rw [h,h']
    simp only [List.length_append]
    omega
  have le : l.length ≤ r.length := by
    by_contra! h
    have bd (i : ℕ) : (f i).length + i ≤ (f 0).length := by
      induction i with
      | zero => simp
      | succ i ih => have := size i; omega
    have := bd ((f 0).length+1)
    omega
  by_contra! hn
  have eq (i : ℕ) : (f i).length = (f 0).length := by
    induction i with
    | zero => rfl
    | succ i ih => have := size i; omega
  let v := fun i => (⟨f i,eq i⟩ : List.Vector (Fin k) (f 0).length)
  have dup : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,hij,hv⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => List.Vector.get (v i))
    have hv' : v i = v j := List.Vector.ext (congrFun hv)
    have he : f i = f j := congrArg List.Vector.toList hv'
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := dup
  have path : Relation.TransGen (srsStep l r) (f i) (f j) := by
    clear he
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst j; exact .single (step i)
      · exact (ih (by omega)).tail (step j)
  apply hno
  exact ⟨f i,[],[],by simpa only [List.nil_append,List.append_nil,he] using path⟩

/-- The tiled search is equivalent to the original existence question.
The proof uses the scanner on arbitrary binary strings in both directions. -/
theorem binary_iff :
    (∃ (k : ℕ) (l r : List (Fin k)), l ≠ [] ∧ ¬ Terminating l r ∧ ¬ Looping l r) ↔ H2 := by
  constructor
  · rintro ⟨k,l,r,hl,ht,hno⟩
    obtain ⟨f,hf⟩ := not_not.mp ht
    have gr := grows hf hno
    have hr : r ≠ [] := List.length_pos_iff.mp (by omega)
    let m := 2*(k.log2+1)+4
    let wt := fun a : Fin 2 => if a = 0 then (1 : ℤ) else -1
    let good := fun u : List (Fin 2) => u.length = m ∧ u ≠ [] ∧ (u.map wt).sum = 0 ∧
      ∀ a b, u = a ++ b → a ≠ [] → b ≠ [] → 0 < (a.map wt).sum ∧ (a.map wt).sum ≤ 3
    obtain ⟨C,hin,hC⟩ := codes k
    have tiled (w : List (Fin k)) :
        ∃ L : List {u // good u}, w.flatMap C = L.flatMap Subtype.val := by
      exact ⟨w.map (fun i => (⟨C i,hC i⟩ : {u // good u})),by rw [List.flatMap_map]⟩
    have len (w : List (Fin k)) : (w.flatMap C).length = m*w.length := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,add_comm]
        exact congrArg (m*w.length + ·) (hC i).1
    have hm : 0 < m := by unfold m; omega
    refine ⟨m,l.flatMap C,r.flatMap C,tiled l,tiled r,?_,?_,?_,?_⟩
    · rw [← List.length_pos_iff,len]
      exact Nat.mul_pos hm (List.length_pos_iff.mpr hl)
    · rw [len,len]
      exact Nat.mul_lt_mul_of_pos_left gr hm
    · refine ⟨fun i => (f i).flatMap C,fun i => tiled _,?_⟩
      intro i
      obtain ⟨x,y,h₁,h₂⟩ := hf i
      exact ⟨x.flatMap C,y.flatMap C,by simp [h₁],by simp [h₂]⟩
    · intro w p q _ _ _ h
      obtain ⟨z,x,y,hz⟩ := project (C := C) (wt := wt) (fun i => (hC i).1) hm hin
        (fun i => (hC i).2.2.1) (fun i a b e ha hb => ((hC i).2.2.2 a b e ha hb).1)
        id (fun _ _ => rfl) hl hr ⟨w,p,q,h⟩
      exact hno ⟨z,x,y,hz⟩
  · rintro ⟨m,l,r,tl,tr,hl,hg,⟨f,_,hf⟩,hno⟩
    have hr : r ≠ [] := List.length_pos_iff.mp (by omega)
    refine ⟨2,l,r,hl,fun h => h ⟨f,hf⟩,?_⟩
    intro h
    obtain ⟨w,p,q,hw,hp,hq,hs⟩ := retraction m l r tl tr hl hr h
    exact hno w p q hw hp hq hs

theorem exact_test (short : OMA.R_one_rule_srs_nonlooping_R1.H1) :
    OMA.R_one_rule_srs_nonlooping_R1.H2 ↔ H2 :=
  ⟨fun h => binary_iff.mp (OMA.R_one_rule_srs_nonlooping_R1.main short h), main retraction⟩

end OMA.R_one_rule_srs_nonlooping_R1_H2_R1
