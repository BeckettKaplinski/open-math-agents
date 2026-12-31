import OMAReductions.R_rna_design_stacking_np_hard_R1

-- Reduction rna-design-stacking-np-hard.R1.H2.R1 of step rna-design-stacking-np-hard.R1.H2
-- Credit: @0thomas

namespace OMA.R_rna_design_stacking_np_hard_R1_H2_R1

/-!
A fixed matching with twelve two-arc blocks has a Boolean interface.
The first step asks for its exact local behavior. The second isolates
the TM2 implementation of a specified linear-size list transformation.
The third is the geometric problem of eliminating pairwise links between
copies. The links use only disjoint pairs of free sites.

The reduction proves the logical part of this construction. Consecutive
links propagate a bit along each path. The resulting unsigned triples
encode 3-SAT using a common reference and a complementary wire pair for
each variable and clause. The output of the third step must be an
ordinary admissible instance without additional label requirements.
-/

open Finset OMA.S_rna_design_stacking_np_hard

/-- The first further occurrence of a wire has no occurrence in between. -/
lemma next_port (i : ℕ) {L : List (ℕ × Bool × Bool)}
    (h : ∃ t ∈ L, t.1 = i) : ∃ P t Q, L = P ++ t :: Q ∧
      t.1 = i ∧ ∀ z ∈ P, z.1 ≠ i := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : x.1 = i
    · exact ⟨[],x,L,rfl,hx,by simp⟩
    obtain ⟨t,ht,he⟩ := h
    rcases List.mem_cons.mp ht with hh|hh
    · exact (hx (hh ▸ he)).elim
    obtain ⟨P,u,Q,heq,hu,hp⟩ := ih ⟨_,hh,he⟩
    refine ⟨x::P,u,Q,by rw [heq,List.cons_append],hu,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact hp _ hz

/-- Only consecutive uses of the same wire interact. Each occurrence
    supplies an incoming bit and the opposite outgoing bit. -/
lemma wire_path (L : List (ℕ × Bool × Bool))
    (hflip : ∀ t ∈ L, t.2.2 = !t.2.1)
    (hjoin : ∀ P x M y Q, L = P ++ x :: (M ++ y :: Q) →
      x.1 = y.1 → (∀ z ∈ M, z.1 ≠ x.1) → x.2.2 ≠ y.2.1) :
    ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 = y.2.1 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have tail := ih (fun z hz => hflip _ (List.mem_cons_of_mem _ hz))
      (fun P x M y Q he => hjoin (t::P) x M y Q (by rw [List.cons_append,← he]))
    have head (y) (hy : y ∈ L) (he : t.1 = y.1) : t.2.1 = y.2.1 := by
      obtain ⟨M,u,Q,heq,hu,hm⟩ := next_port t.1 ⟨y,hy,he.symm⟩
      have hook := hjoin [] t M u Q (by rw [heq]; rfl) hu.symm hm
      have hum : u ∈ L := by rw [heq]; simp
      have eq := tail u hum y hy (hu.trans he)
      rw [hflip t (by simp),eq] at hook
      exact (show ∀ a b : Bool, (!a) ≠ b → a = b by decide) _ _ hook
    intro x hx y hy he
    rcases List.mem_cons.mp hx with h1|h1 <;> rcases List.mem_cons.mp hy with h2|h2
    · rw [h1,h2]
    · subst x
      exact head _ h2 he
    · subst y
      exact (head _ h1 he.symm).symm
    · exact tail _ h1 _ h2 he

lemma common_bit (L : List (ℕ × Bool × Bool))
    (h : ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2.1 = y.2.1) :
    ∃ b : ℕ → Bool, ∀ x ∈ L, x.2.1 = b x.1 := by
  classical
  refine ⟨fun i => decide (∃ x ∈ L, x.1 = i ∧ x.2.1 = true),?_⟩
  intro x hx
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact ⟨fun a => ⟨x,hx,rfl,a⟩,fun ⟨y,hy,he,hb⟩ => (h x hx y hy he.symm).trans hb⟩

/-- Equivalence with two-coloring of triples. The two pins of a slot
    are distinct and only one link is used between successive occurrences. -/
theorem network_iff (T : Finset (ℕ × ℕ)) (b : Base → Bool)
    (hflip : ∀ w, IsDesign 73 w T → b (w 37) = !b (w 1) ∧ b (w 61) = !b (w 25) ∧
      b (w 13) = !b (w 49))
    (hreal : ∀ a d c : Bool, (a ≠ d ∨ d ≠ c) ↔
      ∃ w, IsDesign 73 w T ∧ b (w 1) = a ∧ b (w 25) = d ∧ b (w 49) = c) :
  let network := fun E : List (ℕ × ℕ × ℕ) =>
    ∃ M : List ((ℕ × ℕ × ℕ) × (ℕ → Base)), M.map Prod.fst = E ∧
      (∀ r ∈ M, IsDesign 73 r.2 T) ∧
      let pins := M.flatMap fun r =>
        [(r.1.1,b (r.2 1),b (r.2 37)), (r.1.2.1,b (r.2 25),b (r.2 61)),
         (r.1.2.2,b (r.2 49),b (r.2 13))]
      ∀ (P : List (ℕ × Bool × Bool)) x (D : List (ℕ × Bool × Bool)) y Q,
        pins = P ++ x :: (D ++ y :: Q) →
        x.1 = y.1 → (∀ z ∈ D, z.1 ≠ x.1) → x.2.2 ≠ y.2.1
  let split := fun E : List (ℕ × ℕ × ℕ) => ∃ B : ℕ → Bool,
    ∀ e ∈ E, B e.1 ≠ B e.2.1 ∨ B e.2.1 ≠ B e.2.2
  ∀ E, split E ↔ network E := by
  classical
  intro network split E
  let pins := fun M : List ((ℕ × ℕ × ℕ) × (ℕ → Base)) => M.flatMap fun r =>
        [(r.1.1,b (r.2 1),b (r.2 37)), (r.1.2.1,b (r.2 25),b (r.2 61)),
         (r.1.2.2,b (r.2 49),b (r.2 13))]
  constructor
  · rintro ⟨B,hB⟩
    have hex (e) (he : e ∈ E) := (hreal _ _ _).mp (hB e he)
    let w := fun e => if he : e ∈ E then Classical.choose (hex e he) else fun _ => Base.A
    have hw (e) (he : e ∈ E) : IsDesign 73 (w e) T ∧ b (w e 1) = B e.1 ∧
        b (w e 25) = B e.2.1 ∧ b (w e 49) = B e.2.2 := by
      rw [show w e = Classical.choose (hex e he) by simp [w,he]]
      exact Classical.choose_spec (hex e he)
    let M := E.map fun e => (e,w e)
    refine ⟨M,by simp [M,Function.comp_def],?_,?_⟩
    · intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      exact (hw e he).1
    have hp (x : ℕ × Bool × Bool) (hx : x ∈ pins M) :
        x.2.1 = B x.1 ∧ x.2.2 = !(B x.1) := by
      obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hd,h1,h2,h3⟩ := hw e he
      obtain ⟨f1,f2,f3⟩ := hflip _ hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp only [f1,f2,f3,h1,h2,h3,and_self]
    intro _ P x D y Q he hij _ hu
    change pins M = _ at he
    have hx := hp x (by rw [he]; simp)
    have hy := hp y (by rw [he]; simp)
    rw [hx.2,hy.1,hij] at hu
    exact (by cases hh : B y.1 <;> simp [hh] at hu)
  · rintro ⟨M,rfl,hw,hjoin⟩
    have hp (x : ℕ × Bool × Bool) (hx : x ∈ pins M) : x.2.2 = !x.2.1 := by
      obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨f1,f2,f3⟩ := hflip _ (hw _ hr)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact f1
      · exact f2
      · exact f3
    obtain ⟨B,hB⟩ := common_bit (pins M) (wire_path _ hp hjoin)
    refine ⟨B,?_⟩
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    apply (hreal _ _ _).mpr
    refine ⟨r.2,hw _ hr,?_,?_,?_⟩
    · exact hB (r.1.1,b (r.2 1),b (r.2 37)) (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)
    · exact hB (r.1.2.1,b (r.2 25),b (r.2 61)) (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)
    · exact hB (r.1.2.2,b (r.2 49),b (r.2 13)) (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)

/-- Four wire names per index. Name zero gives a common reference bit. -/
lemma wiring (v z : ℕ → Bool) : ∃ B : ℕ → Bool, B 0 = false ∧
    ∀ i, B (4*i+1) = v i ∧ B (4*i+2) = !v i ∧
      B (4*i+3) = z i ∧ B (4*i+4) = !z i := by
  let row := fun n : ℕ => (n-1)/4
  let B := fun n : ℕ => if n = 0 then false else
    if n%4 = 1 then v (row n) else if n%4 = 2 then !v (row n)
    else if n%4 = 3 then z (row n) else !z (row n)
  refine ⟨B,rfl,?_⟩
  intro i
  have ha (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 4) :
      4*i+j ≠ 0 ∧ row (4*i+j) = i ∧ (4*i+j)%4 = j%4 := by
    unfold row
    omega
  have h := ha 1 le_rfl (by decide)
  have k := ha 2 (by decide) (by decide)
  have l := ha 3 (by decide) (by decide)
  have r := ha 4 (by decide) le_rfl
  simp [B,h.2.1,k.2.1,l.2.1,r.2.1,h.2.2,k.2.2,l.2.2,r.2.2]

lemma fix_reference (E : List (ℕ × ℕ × ℕ)) (B : ℕ → Bool)
    (h : ∀ e ∈ E, B e.1 ≠ B e.2.1 ∨ B e.2.1 ≠ B e.2.2) :
    ∃ C : ℕ → Bool, C 0 = false ∧
      ∀ e ∈ E, C e.1 ≠ C e.2.1 ∨ C e.2.1 ≠ C e.2.2 := by
  cases h0 : B 0 with
  | false => exact ⟨B,h0,h⟩
  | true =>
    refine ⟨fun i => !B i,by simp [h0],?_⟩
    intro e he
    simpa using h e he

lemma wire_lit {n : ℕ} (a : Fin n → Bool) (B : ℕ → Bool)
    (ha : ∀ i, B (4*i.val+1) = a i ∧ B (4*i.val+2) = !(a i))
    (p : Fin n × Bool) : B (4*p.1.val+cond p.2 1 2) = (a p.1 == p.2) := by
  rcases p with ⟨i,s⟩
  cases s <;> simp [(ha i).1,(ha i).2]

lemma clause_plan : ∀ a b c : Bool, (a = true ∨ b = true ∨ c = true) →
    let z := !(a || b)
    (a ≠ b ∨ b ≠ z) ∧ ((!z) ≠ c ∨ c ≠ false) := by decide

lemma clause_read : ∀ a b c z w : Bool,
    z ≠ w → (a ≠ b ∨ b ≠ z) → (w ≠ c ∨ c ≠ false) →
    a = true ∨ b = true ∨ c = true := by decide

lemma generated {m : ℕ}
    (L : List ((Fin m × Bool) × (Fin m × Bool) × (Fin m × Bool))) (B : ℕ → Bool) :
  let tag := fun i : ℕ => fun s : Bool => 4*i + cond s 1 2
  let E :=
    ((List.range m).map fun i => (4*i+1,4*i+1,4*i+2)) ++
    L.zipIdx.flatMap fun p =>
      [(4*p.2+3,4*p.2+3,4*p.2+4),
       (tag p.1.1.1.val p.1.1.2,tag p.1.2.1.1.val p.1.2.1.2,4*p.2+3),
       (4*p.2+4,tag p.1.2.2.1.val p.1.2.2.2,0)]
  (∀ e ∈ E, B e.1 ≠ B e.2.1 ∨ B e.2.1 ≠ B e.2.2) ↔
    (∀ i < m, B (4*i+1) ≠ B (4*i+2)) ∧
    ∀ c i, L[i]? = some c →
      B (4*i+3) ≠ B (4*i+4) ∧
      (B (tag c.1.1.val c.1.2) ≠ B (tag c.2.1.1.val c.2.1.2) ∨
       B (tag c.2.1.1.val c.2.1.2) ≠ B (4*i+3)) ∧
      (B (4*i+4) ≠ B (tag c.2.2.1.val c.2.2.2) ∨ B (tag c.2.2.1.val c.2.2.2) ≠ B 0) := by
  intro tag E
  simp only [E,List.forall_mem_append,List.forall_mem_map,List.mem_range,List.forall_mem_flatMap,
    List.mem_zipIdx_iff_getElem?,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true,ne_eq,not_true_eq_false,false_or]
  exact and_congr_right (fun _ =>
    ⟨fun h c i hc => h (c,i) hc,fun h ⟨c,i⟩ hc => h c i hc⟩)

/-- Each variable uses a positive and a negative wire. Each clause
    uses one more complementary pair. Index zero is a common reference. -/
theorem wire_iff :
  let Lit := fun m => Fin m × Bool
  let Formula := Σ m : ℕ, List (Lit m × Lit m × Lit m)
  let sat := fun φ : Formula => ∃ τ : Fin φ.1 → Bool, ∀ c ∈ φ.2,
    τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2
  let tag := fun i : ℕ => fun s : Bool => 4*i + cond s 1 2
  let build := fun φ : Formula =>
    ((List.range φ.1).map fun i => (4*i+1,4*i+1,4*i+2)) ++
    φ.2.zipIdx.flatMap fun p =>
      [(4*p.2+3,4*p.2+3,4*p.2+4),
       (tag p.1.1.1.val p.1.1.2,tag p.1.2.1.1.val p.1.2.1.2,4*p.2+3),
       (4*p.2+4,tag p.1.2.2.1.val p.1.2.2.2,0)]
  let split := fun E : List (ℕ × ℕ × ℕ) => ∃ B : ℕ → Bool,
    ∀ e ∈ E, B e.1 ≠ B e.2.1 ∨ B e.2.1 ≠ B e.2.2
  ∀ φ, sat φ ↔ split (build φ) := by
  intro Lit Formula sat tag build split φ
  constructor
  · rintro ⟨a,ha⟩
    let v := fun i : ℕ => if hi : i < φ.1 then a ⟨i,hi⟩ else false
    let eval := fun p : Fin φ.1 × Bool => a p.1 == p.2
    let z := fun i : ℕ =>
      (φ.2[i]?.map (fun c => !(eval c.1 || eval c.2.1))).getD false
    obtain ⟨B,h0,hb⟩ := wiring v z
    have hv (i : Fin φ.1) : B (4*i.val+1) = a i ∧ B (4*i.val+2) = !(a i) := by
      simpa only [v,dif_pos i.isLt] using And.intro (hb i.val).1 (hb i.val).2.1
    refine ⟨B,(generated φ.2 B).mpr ⟨?_,?_⟩⟩
    · intro i _
      rw [(hb i).1,(hb i).2.1]
      simp
    intro c i hi
    have ok := ha c (List.mem_iff_getElem?.mpr ⟨i,hi⟩)
    have hgood : eval c.1 = true ∨ eval c.2.1 = true ∨ eval c.2.2 = true := by
      simpa only [eval,beq_iff_eq] using ok
    have hz : z i = !(eval c.1 || eval c.2.1) := by simp [z,hi]
    rw [(hb i).2.2.1,(hb i).2.2.2,h0,hz]
    simp only [wire_lit a B hv]
    exact ⟨(show ∀ x : Bool, x ≠ !x by decide) _,clause_plan _ _ _ hgood⟩
  · rintro ⟨A,hA⟩
    obtain ⟨B,h0,hB⟩ := fix_reference _ A hA
    obtain ⟨hb,hc⟩ := (generated φ.2 B).mp hB
    let a := fun i : Fin φ.1 => B (4*i.val+1)
    have hv (i : Fin φ.1) : B (4*i.val+1) = a i ∧ B (4*i.val+2) = !(a i) :=
      ⟨rfl,(show ∀ x y : Bool, x ≠ y → y = !x by decide) _ _ (hb _ i.isLt)⟩
    refine ⟨a,?_⟩
    intro c hmem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨h1,h2,h3⟩ := hc c i hi
    simp only [wire_lit a B hv,h0] at h2 h3
    simpa only [beq_iff_eq] using clause_read _ _ _ _ _ h1 h2 h3

/-- Exact behavior of a single fixed matching. Its three inputs range
    over every nonmonochromatic triple, with three opposite outputs. -/
def H1 : Prop :=
  let outer := (range 12).image fun i => (6*i+2,6*i+6)
  let T := outer ∪ outer.image (fun p => (p.1+1,p.2-1))
  let b := fun a : Base => match a with
    | .A | .G => true
    | .C | .U => false
  (∀ w, IsDesign 73 w T → b (w 37) = !b (w 1) ∧ b (w 61) = !b (w 25) ∧
    b (w 13) = !b (w 49)) ∧
  ∀ a d c : Bool, (a ≠ d ∨ d ≠ c) ↔
    ∃ w, IsDesign 73 w T ∧ b (w 1) = a ∧ b (w 25) = d ∧ b (w 49) = c

/-- Polynomial cost of the concrete list transformation below, followed
    by an arbitrary polynomial postprocessor on unary triples. -/
def H2 : Prop :=
  let Lit := fun m => Fin m × Bool
  let Formula := Σ m : ℕ, List (Lit m × Lit m × Lit m)
  let unary := fun k : ℕ => List.replicate k true ++ [false]
  let code := fun φ : Formula => unary φ.1 ++ φ.2.flatMap fun c =>
    unary c.1.1.val ++ unary (cond c.1.2 1 0) ++
    unary c.2.1.1.val ++ unary (cond c.2.1.2 1 0) ++
    unary c.2.2.1.val ++ unary (cond c.2.2.2 1 0)
  let triple := ℕ × ℕ × ℕ
  let tape := fun E : List triple => E.flatMap fun p =>
    unary p.1 ++ unary p.2.1 ++ unary p.2.2
  let tag := fun i : ℕ => fun s : Bool => 4*i + cond s 1 2
  let build := fun φ : Formula =>
    ((List.range φ.1).map fun i => (4*i+1,4*i+1,4*i+2)) ++
    φ.2.zipIdx.flatMap fun p =>
      [(4*p.2+3,4*p.2+3,4*p.2+4),
       (tag p.1.1.1.val p.1.1.2,tag p.1.2.1.1.val p.1.2.1.2,4*p.2+3),
       (4*p.2+4,tag p.1.2.2.1.val p.1.2.2.2,0)]
  ∀ k : List triple → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime tape id k) →
    Nonempty (Turing.TM2ComputableInPolyTime code id (fun φ => k (build φ)))

/-- Realize a network of copies by a single ordinary matching. The input
    tape is just a list of triples of wire numbers. Between consecutive
    occurrences of one number, require the outgoing and incoming sites
    to have opposite sides. No pin has two such links. The compiled
    instance must have no externally imposed label constraints. -/
def H3 : Prop :=
  let unary := fun k : ℕ => List.replicate k true ++ [false]
  let triple := ℕ × ℕ × ℕ
  let tape := fun E : List triple => E.flatMap fun p =>
    unary p.1 ++ unary p.2.1 ++ unary p.2.2
  let outer := (range 12).image fun i => (6*i+2,6*i+6)
  let T := outer ∪ outer.image (fun p => (p.1+1,p.2-1))
  let b := fun a : Base => match a with
    | .A | .G => true
    | .C | .U => false
  let network := fun E : List (ℕ × ℕ × ℕ) =>
    ∃ M : List ((ℕ × ℕ × ℕ) × (ℕ → Base)), M.map Prod.fst = E ∧
      (∀ r ∈ M, IsDesign 73 r.2 T) ∧
      let pins := M.flatMap fun r =>
        [(r.1.1,b (r.2 1),b (r.2 37)), (r.1.2.1,b (r.2 25),b (r.2 61)),
         (r.1.2.2,b (r.2 49),b (r.2 13))]
      ∀ (P : List (ℕ × Bool × Bool)) x (D : List (ℕ × Bool × Bool)) y Q,
        pins = P ++ x :: (D ++ y :: Q) →
        x.1 = y.1 → (∀ z ∈ D, z.1 ≠ x.1) → x.2.2 ≠ y.2.1
  ∃ k : List triple → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime tape id k) ∧
    ∀ E, ∃ (n : ℕ) (L : List (ℕ × ℕ)),
      k E = encInstance n L ∧ L.Nodup ∧ IsAdmissible n L.toFinset ∧
        (network E ↔ ∃ w, IsDesign n w L.toFinset)

theorem main : H1 → H2 → H3 → OMA.R_rna_design_stacking_np_hard_R1.H2 := by
  intro local_rule fast assemble
  obtain ⟨neg,realize⟩ := local_rule
  obtain ⟨k,hk,hnet⟩ := assemble
  have good := fast k hk
  unfold OMA.R_rna_design_stacking_np_hard_R1.H2
  intro Lit Formula unary code sat
  let tag := fun i : ℕ => fun s : Bool => 4*i + cond s 1 2
  let build := fun φ : Formula =>
    ((List.range φ.1).map fun i => (4*i+1,4*i+1,4*i+2)) ++
    φ.2.zipIdx.flatMap fun p =>
      [(4*p.2+3,4*p.2+3,4*p.2+4),
       (tag p.1.1.1.val p.1.1.2,tag p.1.2.1.1.val p.1.2.1.2,4*p.2+3),
       (4*p.2+4,tag p.1.2.2.1.val p.1.2.2.2,0)]
  refine ⟨fun φ => k (build φ),good,?_⟩
  intro φ
  obtain ⟨n,L,henc,hn,ht,he⟩ := hnet (build φ)
  refine ⟨n,L,henc,hn,ht,?_⟩
  let outer := (range 12).image fun i => (6*i+2,6*i+6)
  let T := outer ∪ outer.image (fun p => (p.1+1,p.2-1))
  let b := fun a : Base => match a with
    | .A | .G => true
    | .C | .U => false
  have nh := network_iff T b neg realize (build φ)
  exact (wire_iff φ).trans (nh.trans
    (he.trans (OMA.R_rna_design_stacking_np_hard_R1.design_iff_two_cuts ht)))

end OMA.R_rna_design_stacking_np_hard_R1_H2_R1
