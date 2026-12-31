import OMAStatements.S_mo_109706_c2
open OMA.S_mo_109706_c2
open scoped NNReal
namespace FourierBB

lemma unitPhase (n k : ℕ) : ‖phase n k‖₊ = 1 := by
  apply NNReal.eq
  exact Complex.norm_exp_ofReal_mul_I _

lemma powerPhase (n k : ℕ) (hn : n ≠ 0) : phase n k ^ n = 1 := by
  unfold phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ))]
  congr 1
  push_cast
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma cat (w : ℂ) (x y : List ℂ) :
    evalAt w (x ++ y) = evalAt w x + w ^ x.length * evalAt w y := by
  induction x with
  | nil => simp [evalAt]
  | cons a t ih => simp only [List.cons_append, evalAt, ih, List.length_cons, pow_succ]; ring

lemma rotatePeak (x y : List ℂ) : peak (x ++ y) = peak (y ++ x) := by
  unfold peak padded
  rw [List.length_append, List.length_append, Nat.add_comm y.length]
  congr 1
  funext k
  let w := phase (x.length + y.length) k
  have hw : ‖w‖₊ = 1 := unitPhase _ _
  by_cases hn : x.length + y.length = 0
  · obtain ⟨hx,hy⟩ := Nat.add_eq_zero_iff.mp hn
    simp_all
  have hp : w ^ x.length * w ^ y.length = 1 := by
    rw [← pow_add]; exact powerPhase _ _ hn
  have e : evalAt w (x ++ y) = w ^ x.length * evalAt w (y ++ x) := by
    rw [cat, cat, mul_add, ← mul_assoc, hp, one_mul, add_comm]
  change ‖evalAt w (x ++ y)‖₊ = ‖evalAt w (y ++ x)‖₊
  rw [e, nnnorm_mul, nnnorm_pow, hw, one_pow, one_mul]

lemma tri (w : ℂ) (hw : ‖w‖₊ = 1) (x y : List ℂ) :
    ‖evalAt w (x ++ y)‖₊ ≤ ‖evalAt w x‖₊ + ‖evalAt w y‖₊ := by
  rw [cat]
  simpa only [nnnorm_mul, nnnorm_pow, hw, one_pow, one_mul] using
    nnnorm_add_le (evalAt w x) (w ^ x.length * evalAt w y)

lemma oneBlock (w : ℂ) (hw : ‖w‖₊ = 1) (b : List ℂ) (hb : uniform b) :
    ‖evalAt w b‖₊ ≤ mass b := by
  obtain ⟨hne,r,hr⟩ := hb
  let c := ‖b.headD 0‖₊
  have hc : ∀ z ∈ b, ‖z‖₊ = c := by
    intro z hz
    apply NNReal.eq
    exact (hr z hz).trans (hr _ (by cases b <;> simp_all)).symm
  change _ ≤ (b.length : ℝ≥0) * c
  clear hr hne
  generalize c = d at hc ⊢
  induction b with
  | nil => simp [evalAt]
  | cons a t ih =>
    rw [evalAt]
    refine (nnnorm_add_le _ _).trans ?_
    rw [nnnorm_mul, hw, one_mul, hc a (by simp), List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add_left (ih (fun z hz => hc z (by simp [hz]))) _

variable {α : Type} (f : α → List ℂ)

lemma tailBound (w : ℂ) (hw : ‖w‖₊ = 1) (t : List α)
    (ht : ∀ a ∈ t, uniform (f a)) :
    ‖evalAt w (t.flatMap f)‖₊ ≤ (t.map (mass ∘ f)).sum := by
  induction t with
  | nil => simp [evalAt]
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (tri w hw _ _).trans (add_le_add (oneBlock w hw _ (ht a (by simp)))
      (ih fun z hz => ht z (by simp [hz])))

lemma lower (p r t : List α) (hr : ∀ a ∈ r, uniform (f a)) (ht : t.Perm r) :
    padded ((p ++ r).flatMap f).length (p.flatMap f) ≤
      peak ((p ++ t).flatMap f) + (r.map (mass ∘ f)).sum := by
  have he := ((ht.append_left p).map f).flatten.length_eq
  simp only [← List.flatMap_def] at he
  rw [← he, ← (ht.map (mass ∘ f)).sum_eq, List.flatMap_append]
  unfold peak padded
  apply Finset.sup_le
  intro k hk
  let x := p.flatMap f
  let y := t.flatMap f
  let w := phase (x ++ y).length k
  have hw : ‖w‖₊ = 1 := unitPhase _ _
  have H := nnnorm_sub_le (evalAt w (x ++ y)) (w ^ x.length * evalAt w y)
  rw [show evalAt w (x ++ y) - w ^ x.length * evalAt w y = evalAt w x by
        rw [cat, add_sub_cancel_right], nnnorm_mul, nnnorm_pow, hw, one_pow, one_mul] at H
  exact H.trans (add_le_add (Finset.le_sup (f := fun j =>
    ‖evalAt (phase (x ++ y).length j) (x ++ y)‖₊) hk)
    (tailBound f w hw t fun a ha => hr a (ht.subset ha)))

lemma validPick {r : List α} {q : α × List α} (h : q ∈ picks r) :
    (q.1 :: q.2).Perm r := by
  induction r generalizing q with
  | nil => simp [picks] at h
  | cons a t ih =>
    simp only [picks, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · exact .refl _
    · exact (List.Perm.swap _ _ _).trans ((ih hu).cons a)

lemma getPick {r : List α} {a : α} (ha : a ∈ r) :
    ∃ t, (a,t) ∈ picks r := by
  induction r with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨l, by simp [picks]⟩
    · obtain ⟨t,ht⟩ := ih h
      exact ⟨b :: t, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,t),ht,rfl⟩)⟩

lemma foldBest {β γ : Type} (step : β → γ → β) (ok : β → Prop)
    (cost : β → ℝ≥0) (covers : γ → β → Prop) (qs : List γ)
    (hs : ∀ q ∈ qs, ∀ b, ok b → ok (step b q) ∧ cost (step b q) ≤ cost b ∧
      ∀ y, covers q y → cost (step b q) ≤ cost y)
    (b : β) (hb : ok b) :
    ok (qs.foldl step b) ∧ cost (qs.foldl step b) ≤ cost b ∧
      ∀ q ∈ qs, ∀ y, covers q y → cost (qs.foldl step b) ≤ cost y := by
  induction qs generalizing b with
  | nil => simp [hb]
  | cons q qs ih =>
    obtain ⟨h1,h2,h3⟩ := hs q (by simp) b hb
    obtain ⟨h4,h5,h6⟩ := ih (fun u hu => hs u (by simp [hu])) _ h1
    refine ⟨h4, h5.trans h2, ?_⟩
    intro u hu y hy
    rcases List.mem_cons.mp hu with rfl | hm
    · exact h5.trans (h3 y hy)
    · exact h6 u hm y hy

noncomputable def score (l : List α) := peak (l.flatMap f)

def legal (base : List α) (a : α) (x : List α) : Prop :=
  x.Perm base ∧ x.head? = some a

lemma optimal (base : List α) (a : α) (hu : ∀ z ∈ base, uniform (f z))
    (d : ℕ) (p r b : List α) (hd : r.length = d)
    (hp : legal base a (p ++ r)) (hb : legal base a b)
    (hh : p.head? = some a) :
    let s := search (prune f) d p r b
    legal base a s ∧ score f s ≤ score f b ∧
      ∀ t : List α, t.Perm r → score f s ≤ score f (p ++ t) := by
  induction d generalizing p r b with
  | zero =>
    have er := List.length_eq_zero_iff.mp hd
    subst r
    rw [List.append_nil] at hp
    have hl := ((hb.1.trans hp.1.symm).map f).flatten.length_eq
    simp only [← List.flatMap_def] at hl
    simp only [search, prune, decide_eq_true_eq, List.map_nil, List.sum_nil, add_zero, hl]
    split
    · rename_i h
      refine ⟨hb, le_rfl, ?_⟩
      intro t ht
      have et := List.length_eq_zero_iff.mp ht.length_eq
      subst t
      rw [List.append_nil]
      exact h
    · rename_i h
      refine ⟨hp, le_of_not_ge h, ?_⟩
      intro t ht
      have et := List.length_eq_zero_iff.mp ht.length_eq
      subst t
      rw [List.append_nil]
  | succ d ih =>
    simp only [search]
    split
    · rename_i h
      refine ⟨hb, le_rfl, ?_⟩
      intro t ht
      have hr : ∀ z ∈ r, uniform (f z) := fun z hz =>
        hu z (hp.1.subset (List.mem_append_right _ hz))
      have hl := ((hb.1.trans hp.1.symm).map f).flatten.length_eq
      simp only [← List.flatMap_def] at hl
      simp only [prune, decide_eq_true_eq, hl] at h
      exact le_of_add_le_add_right (h.trans (lower f p r t hr ht))
    · let step := fun (c : List α) (q : α × List α) =>
        search (prune f) d (p ++ [q.1]) q.2 c
      let covers := fun (q : α × List α) (y : List α) =>
        ∃ t : List α, t.Perm q.2 ∧ y = (p ++ [q.1]) ++ t
      have hs : ∀ q ∈ picks r, ∀ c, legal base a c →
          legal base a (step c q) ∧ score f (step c q) ≤ score f c ∧
            ∀ y, covers q y → score f (step c q) ≤ score f y := by
        intro q hq c hc
        have hq' := validPick hq
        have hlen : q.2.length = d := Nat.succ.inj (hq'.length_eq.trans hd)
        have head : ∀ l : List α, (p ++ l).head? = some a := by
          intro l
          cases p <;> simp_all only [List.head?_nil, reduceCtorEq, List.cons_append,
            List.head?_cons]
        have hleg : legal base a ((p ++ [q.1]) ++ q.2) := by
          rw [List.append_assoc]
          exact ⟨(hq'.append_left p).trans hp.1, head _⟩
        obtain ⟨h1,h2,h3⟩ := ih _ _ c hlen hleg hc (head _)
        refine ⟨h1,h2,?_⟩
        rintro y ⟨t,ht,rfl⟩
        exact h3 t ht
      obtain ⟨h1,h2,h3⟩ := foldBest step (legal base a) (score f) covers (picks r) hs b hb
      refine ⟨h1,h2,?_⟩
      intro t ht
      cases t with
      | nil => have := ht.length_eq; simp [hd] at this
      | cons z zs =>
        obtain ⟨u,hu'⟩ := getPick (ht.subset (by simp : z ∈ z :: zs))
        exact h3 (z,u) hu' _ ⟨zs, (ht.trans (validPick hu').symm).cons_inv,
          by simp⟩

lemma answer (x : List α) (hne : x ≠ []) (hu : ∀ z ∈ x, uniform (f z)) :
    let s := solve (prune f) x
    s.Perm x ∧ s.head? = x.head? ∧ ∀ y : List α, y.Perm x → score f s ≤ score f y := by
  cases x with
  | nil => contradiction
  | cons a t =>
    have hl : legal (a :: t) a (a :: t) := ⟨.refl _, rfl⟩
    obtain ⟨h1,_,h3⟩ := optimal f (a :: t) a hu t.length [a] t (a :: t) rfl hl hl rfl
    refine ⟨h1.1,h1.2,?_⟩
    intro y hy
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (hy.symm.subset (by simp : a ∈ a :: t))
    have hrot : ((a :: r) ++ l).Perm (a :: t) := List.perm_append_comm.trans hy
    refine (h3 (r ++ l) hrot.cons_inv).trans ?_
    change score f ((a :: r) ++ l) ≤ score f (l ++ a :: r)
    unfold score
    rw [List.flatMap_append, List.flatMap_append, rotatePeak]

end FourierBB

theorem OMA.solution : type_of% @OMA.S_mo_109706_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have H := FourierBB.answer (fun a : ℂ => [a]) x hx
      (fun z _ => ⟨by simp, ‖z‖, by simp⟩)
    have e : ∀ l : List ℂ, l.flatMap (fun a => [a]) = l := by
      intro l
      induction l <;> simp_all
    simpa only [FourierBB.score, e] using H
  · intro B hB hu
    simpa only [FourierBB.score, List.flatMap_id] using FourierBB.answer id B hB hu
  · intro P R T hu ht
    simpa only [List.flatMap_id, Function.comp_id] using FourierBB.lower id P R T hu ht
