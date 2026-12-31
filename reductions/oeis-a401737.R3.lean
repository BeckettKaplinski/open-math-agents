import OMAStatements.S_oeis_a401737

/-!
# Simultaneous returns in the no-square array

Credit: @PythonProgrammer77
Source: https://oeis.org/A401737 and https://oeis.org/A401735
See also @NIGHTPURI, PR #334240, for an earlier different application
of Hales-Jewett to a triangular region.

Every sufficiently long interval of rows contains L consecutive rows
on which every color through K occurs at least m times in a bounded
initial interval of columns. Both bounds are uniform in the starting
row. The column interval can be required to start beyond any given r.

The key is to use both ordinary squares and sheared squares. If a
desired color is missed beyond r, every larger cell has a witness with
an earlier column t below r. At the same t throughout the sheared
configuration these witnesses themselves give a forbidden square.
-/

namespace OMA.R_oeis_a401737_R3
open Finset OMA.S_oeis_a401737

section

/-- Evaluating a combinatorial line by a sum of letter weights. -/
theorem line_eval {ι α : Type} [Fintype ι] [DecidableEq α] (l : Combinatorics.Line α ι)
    (f : α → ℕ) (z : α) :
    (∑ i, f (l z i)) = (∑ i, ((l.idxFun i).map f).getD 0) +
      f z * (∑ i, if l.idxFun i = none then 1 else 0) := by
  classical
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : l.idxFun i <;> simp [e]

/-- A common finite board for the two shapes. -/
theorem board (κ : Type) [Finite κ] :
    ∃ N : ℕ, ∀ C : ℕ → ℕ → κ, ∃ x y d : ℕ, 0 < d ∧ x+2*d < N ∧ y+d < N ∧
    ∃ z : κ, C x y = z ∧ C (x+d) y = z ∧ C x (y+d) = z ∧
      C (x+d) (y+d) = z ∧ C (x+2*d) (y+d) = z := by
  classical
  obtain ⟨ι,fi,h⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 3 × Fin 2) κ
  let a := fun p : Fin 3 × Fin 2 => p.1.val
  let b := fun p : Fin 3 × Fin 2 => p.2.val
  refine ⟨2 * Fintype.card ι + 1, ?_⟩
  intro C
  obtain ⟨l,z,hl⟩ := h fun w => C (∑ i, a (w i)) (∑ i, b (w i))
  let d := ∑ i, if l.idxFun i = none then 1 else 0
  let x := ∑ i, ((l.idxFun i).map a).getD 0
  let y := ∑ i, ((l.idxFun i).map b).getD 0
  obtain ⟨p,hp⟩ := l.proper
  have pos : 0 < d := sum_pos' (fun _ _ => Nat.zero_le _) ⟨p,mem_univ _,by simp [hp]⟩
  have box (w : ι → Fin 3 × Fin 2) (f : Fin 3 × Fin 2 → ℕ) (hf : ∀ t, f t ≤ 2) :
      (∑ i, f (w i)) < 2 * Fintype.card ι + 1 := by
    have s := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hf (w i))
    simpa [mul_comm] using Nat.lt_succ_of_le s
  have lim := box (l (2,1)) a (by intro t;unfold a;omega)
  have lim' := box (l (2,1)) b (by intro t;unfold b;omega)
  rw [line_eval] at lim lim'
  have all (i : Fin 3) (j : Fin 2) : C (x + i.val*d) (y + j.val*d) = z := by
    have e := hl (i,j)
    dsimp only at e
    rw [line_eval,line_eval] at e
    exact e
  refine ⟨x,y,d,pos,lim,?_,z,?_,?_,?_,?_,?_⟩
  · change y + 1*d < _ at lim'
    simpa only [one_mul] using lim'
  · simpa using all 0 0
  · simpa using all 1 0
  · simpa using all 0 1
  · simpa using all 1 1
  · simpa using all 2 1

end

section
variable {T : ℕ → ℕ → ℕ}

theorem forbid (h : Good T) (x y d c : ℕ) (hd : 0 < d)
    (a : T x y = c) (b : T (x+d) y = c)
    (e : T x (y+d) = c) (f : T (x+d) (y+d) = c) : False := by
  apply (h (x+d) (y+d)).1
  refine ⟨d,hd,by omega,by omega,?_⟩
  simpa only [Nat.add_sub_cancel, f] using And.intro e (And.intro b a)

/-- A large entry has a witness at an earlier column t. -/
theorem earlier (h : Good T) (x y c : ℕ) (lt : c < T x y) :
    ∃ t < y, y ≤ x+t ∧ T x t = c ∧ T (x+t-y) y = c := by
  have ex : ∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧ T (x-d) y = c ∧
      T x (y-d) = c ∧ T (x-d) (y-d) = c := by
    by_contra no
    exact lt.not_ge ((h x y).2 no)
  obtain ⟨d,_,_,_,e,f,_⟩ := ex
  exact ⟨y-d,by omega,by omega,f,by rw [show x+(y-d)-y=x-d by omega];exact e⟩

/-- Every sufficiently long interval contains a run of L rows on each of which
each color at most K appears in [r,B). In particular B is independent of
where the interval starts and of the actual values of T. -/
theorem runs (K L r : ℕ) :
    ∃ B : ℕ, r < B ∧ ∀ T : ℕ → ℕ → ℕ, Good T → ∀ A : ℕ, ∃ a : ℕ,
      A ≤ a ∧ a+L ≤ A+B ∧ ∀ u < L, ∀ c ≤ K, ∃ t : ℕ, r ≤ t ∧ t < B ∧ T (a+u) t = c := by
  classical
  let κ := Fin (L+1) × Fin (K+1) × (Fin (K+1) ⊕ Fin r)
  obtain ⟨N,grid⟩ := board κ
  let B := r + N + L + 1
  refine ⟨B,by unfold B;omega,?_⟩
  intro T h A
  by_contra! none
  let P (x y : ℕ) (s : κ) := x < N → y < N →
    match s.2.2 with
    | Sum.inl v => T (A+x+s.1.val) (r+y) = v.val
    | Sum.inr t => r+y ≤ A+x+s.1.val+t.val ∧
        T (A+x+s.1.val+t.val-(r+y)) (r+y) = s.2.1.val
  have label (x y : ℕ) : ∃ s, P x y s := by
    by_cases hx : x < N
    · obtain ⟨u,hu,c,hc,miss⟩ := none (A+x) (by omega) (by unfold B;omega)
      let i : Fin (L+1) := ⟨u,by omega⟩
      let j : Fin (K+1) := ⟨c,by omega⟩
      by_cases hy : y < N
      · by_cases lo : T (A+x+u) (r+y) ≤ c
        · exact ⟨(i,j,.inl ⟨_,Nat.lt_succ_of_le (lo.trans hc)⟩),fun _ _ => rfl⟩
        obtain ⟨t,ht,valid,e,f⟩ := earlier h _ _ _ (lt_of_not_ge lo)
        have lt : t < r := lt_of_not_ge fun ge => miss t ge (by unfold B;omega) e
        exact ⟨(i,j,.inr ⟨t,lt⟩),fun _ _ => ⟨valid,f⟩⟩
      exact ⟨(0,0,.inl 0),fun _ h' => (hy h').elim⟩
    exact ⟨(0,0,.inl 0),fun h' => (hx h').elim⟩
  choose C spec using label
  obtain ⟨x,y,d,hd,hx,hy,s,p,q,v,w,z⟩ := grid C
  have tagged (i j : ℕ) (e : C i j = s) : P i j s :=
    e ▸ spec i j
  have e₀ := tagged x y p (by omega) (by omega)
  have e₁ := tagged (x+d) y q (by omega) (by omega)
  have e₂ := tagged x (y+d) v (by omega) hy
  have e₃ := tagged (x+d) (y+d) w (by omega) hy
  have e₄ := tagged (x+2*d) (y+d) z hx hy
  rcases s with ⟨u,c,b | t⟩
  · dsimp at e₀ e₁ e₂ e₃
    apply forbid h (A+x+u.val) (r+y) d b.val hd e₀
    · rwa [show A+x+u.val+d=A+(x+d)+u.val by omega]
    · rwa [Nat.add_assoc r y d]
    · rwa [show A+x+u.val+d=A+(x+d)+u.val by omega,Nat.add_assoc r y d]
  · dsimp at e₀ e₁ e₃ e₄
    let a := A+x+u.val+t.val-(r+y)
    have valid := e₀.1
    apply forbid h a (r+y) d c.val hd e₀.2
    · rw [show a+d = A+(x+d)+u.val+t.val-(r+y) by unfold a;omega]
      exact e₁.2
    · rw [show a = A+(x+d)+u.val+t.val-(r+(y+d)) by unfold a;omega,Nat.add_assoc r y d]
      exact e₃.2
    · rw [show a+d = A+(x+2*d)+u.val+t.val-(r+(y+d)) by unfold a;omega,Nat.add_assoc r y d]
      exact e₄.2

end

/-- The first m hits can all be forced after any specified column.
Run lengths are preserved by requesting a whole interval of old
successes before finding a shorter run of new successes inside it. -/
theorem many (K m : ℕ) : ∀ L r : ℕ, ∃ B : ℕ, r < B ∧
    ∀ T : ℕ → ℕ → ℕ, Good T → ∀ A : ℕ, ∃ a : ℕ,
    A ≤ a ∧ a+L ≤ A+B ∧ ∀ u < L, ∀ c ≤ K,
      m ≤ ((Ico r B).filter (fun t => T (a+u) t = c)).card := by
  induction m with
  | zero =>
    intro L r
    exact ⟨r+L+1, by omega, fun _ _ A => ⟨A,le_rfl,by omega,fun _ _ _ _ => Nat.zero_le _⟩⟩
  | succ m ih =>
    intro L r
    obtain ⟨b,hb,one⟩ := runs K L r
    obtain ⟨B,hB,all⟩ := ih b b
    refine ⟨B,hb.trans hB,?_⟩
    intro T h A
    obtain ⟨x,hx,hx',hx''⟩ := all T h A
    obtain ⟨a,ha,ha',ha''⟩ := one T h x
    refine ⟨a,by omega,by omega,?_⟩
    intro u hu c hc
    obtain ⟨t,ht,ht',e⟩ := ha'' u hu c hc
    have count := hx'' (a+u-x) (by omega) c hc
    rw [show x+(a+u-x)=a+u by omega] at count
    let S := (Ico b B).filter fun j => T (a+u) j = c
    have out : t ∉ S := fun h' => ht'.not_ge (mem_Ico.mp (mem_filter.mp h').1).1
    have sub : insert t S ⊆ ((Ico r B).filter (fun j => T (a+u) j = c)) := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,by omega⟩,e⟩
      obtain ⟨p,g⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hb.le.trans (mem_Ico.mp p).1,(mem_Ico.mp p).2⟩,g⟩
    have card := card_le_card sub
    rw [card_insert_of_notMem out] at card
    exact (Nat.succ_le_succ count).trans card

section
variable {T : ℕ → ℕ → ℕ}

theorem reflect (h : Good T) (x y : ℕ) : T x y = T y x := by
  suffices ∀ n : ℕ, ∀ i j : ℕ, i+j = n → T i j = T j i from this _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have le (i j : ℕ) (e : i+j = n) : T i j ≤ T j i := by
      apply (h i j).2
      rintro ⟨d,hd,di,dj,p,q,v⟩
      apply (h j i).1
      refine ⟨d,hd,dj,di,?_,?_,?_⟩
      · exact (ih _ (by omega : (j-d)+i < n) _ _ rfl).trans q
      · exact (ih _ (by omega : j+(i-d) < n) _ _ rfl).trans p
      · exact (ih _ (by omega : (j-d)+(i-d) < n) _ _ rfl).trans v
    exact fun i j e => le_antisymm (le i j e) (le j i (by omega))

theorem unequal (h : Good T) {t x : ℕ} (lt : t < x) (hit : T x t = T x x) :
    T t t ≠ T x x := by
  intro e
  apply forbid h t t (x-t) (T x x) (by omega) e
  · rwa [Nat.add_sub_of_le lt.le]
  · rw [Nat.add_sub_of_le lt.le,reflect h t x,hit]
  · rw [Nat.add_sub_of_le lt.le]

/-- For a bounded diagonal and any multiplicity m, there is a fixed B such
that one row in each B consecutive rows realizes at least m early matches. -/
theorem often (h : Good T) {K : ℕ} (cap : ∀ i, T i i ≤ K) (m : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ A : ℕ, ∃ x ∈ Ico A (A+B),
      m ≤ ((range B).filter fun t => T x t = T x x).card := by
  obtain ⟨B,hb,g⟩ := many K m 1 0
  refine ⟨B,hb,?_⟩
  intro A
  obtain ⟨a,ha,ha',ha''⟩ := g T h A
  refine ⟨a,mem_Ico.mpr ⟨ha,ha'⟩,?_⟩
  have e : Ico 0 B = range B := by ext; simp
  simpa only [e,Nat.add_zero] using ha'' 0 (by decide) _ (cap a)

end

theorem density {P : ℕ → Prop} [DecidablePred P] {B : ℕ}
    (hb : 0 < B) (hits : ∀ A : ℕ, ∃ x ∈ Ico A (A+B), P x)
    (N : ℕ) (hn : B ≤ N) :
    N ≤ 2*B * ((Ico N (2*N)).filter P).card := by
  choose f hf hp using hits
  let g (i : ℕ) := f (N+i*B)
  have place (i : ℕ) : N+i*B ≤ g i ∧ g i < N+(i+1)*B := by
    simpa only [Nat.add_mul,one_mul,Nat.add_assoc,g] using mem_Ico.mp (hf (N+i*B))
  have inc : StrictMono g := strictMono_nat_of_lt_succ fun i =>
    (place i).2.trans_le (place (i+1)).1
  have sub : (range (N/B)).image g ⊆ (Ico N (2*N)).filter P := by
    intro _ e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    have bound : (i+1)*B ≤ N := (Nat.mul_le_mul_right B (mem_range.mp hi)).trans (Nat.div_mul_le_self N B)
    have loc := place i
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp _⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ inc.injective,card_range] at c
  have eq := Nat.mod_add_div N B
  have ge : 1 ≤ N/B := (Nat.le_div_iff_mul_le hb).mpr (by simpa)
  have ge' := Nat.mul_le_mul_left B ge
  have lt := Nat.mod_lt N hb
  rw [mul_assoc]
  have fin := Nat.mul_le_mul_left B c
  omega

/-- For some multiplicity, repeated visits with a strictly lower earlier
diagonal value have arbitrarily small proportions on arbitrarily late
intervals [N,2N). The column cutoff B is fixed before varying N. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, Good T → ∃ m : ℕ, 0 < m ∧
    ∀ B q M : ℕ, ∃ N : ℕ, M ≤ N ∧
      q * ((Ico N (2*N)).filter fun x =>
        m ≤ ((range B).filter fun t => T x t = T x x ∧ T t t < T x x).card).card < N

/-- For some multiplicity, repeated visits with a strictly higher earlier
diagonal value have proportion tending to zero on [N,2N). -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, Good T → ∃ m : ℕ, 0 < m ∧
    ∀ B q : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      q * ((Ico N (2*N)).filter fun x =>
        m ≤ ((range B).filter fun t => T x t = T x x ∧ T x x < T t t).card).card < N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401737.main := by
  intro low high T h n
  by_contra! skip
  have cap (i : ℕ) : T i i ≤ n := by
    by_contra! gt
    have no : ¬∃ d : ℕ, 1 ≤ d ∧ d ≤ i ∧ d ≤ i ∧ T (i-d) i = n ∧
        T i (i-d) = n ∧ T (i-d) (i-d) = n := by
      rintro ⟨d,_,_,_,_,_,e⟩
      exact skip _ e
    exact gt.not_ge ((h i i).2 no)
  obtain ⟨m,_,lo⟩ := low T h
  obtain ⟨p,_,hi⟩ := high T h
  obtain ⟨B,hb,hits⟩ := often h cap (m+p)
  obtain ⟨M,hm⟩ := hi B (2*(2*B))
  obtain ⟨N,hn,small⟩ := lo B (2*(2*B)) (max M B)
  have other := hm N ((le_max_left _ _).trans hn)
  have bn := (le_max_right _ _).trans hn
  let visits x := (range B).filter fun t => T x t = T x x
  let below x := (range B).filter fun t => T x t = T x x ∧ T t t < T x x
  let above x := (range B).filter fun t => T x t = T x x ∧ T x x < T t t
  let all := (Ico N (2*N)).filter fun x => m+p ≤ (visits x).card
  let U := (Ico N (2*N)).filter fun x => m ≤ (below x).card
  let V := (Ico N (2*N)).filter fun x => p ≤ (above x).card
  have sub : all ⊆ U ∪ V := by
    intro x hx
    obtain ⟨ix,hx⟩ := mem_filter.mp hx
    have incl : visits x ⊆ below x ∪ above x := by
      intro t ht
      obtain ⟨it,e⟩ := mem_filter.mp ht
      have tx := (mem_range.mp it).trans_le (bn.trans (mem_Ico.mp ix).1)
      rcases (unequal h tx e).lt_or_gt with l|l
      · exact mem_union_left _ (mem_filter.mpr ⟨it,e,l⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨it,e,l⟩)
    have num := hx.trans ((card_le_card incl).trans (card_union_le _ _))
    by_cases enough : m ≤ (below x).card
    · exact mem_union_left _ (mem_filter.mpr ⟨ix,enough⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ix,by omega⟩)
  have total : N ≤ 2*B*all.card := density (P := fun x => m+p ≤ (visits x).card) hb hits N bn
  have bound := total.trans
    (Nat.mul_le_mul_left (2*B) ((card_le_card sub).trans (card_union_le _ _)))
  rw [mul_add] at bound
  change 2*(2*B)*U.card < N at small
  change 2*(2*B)*V.card < N at other
  rw [mul_assoc 2] at small other
  omega

end OMA.R_oeis_a401737_R3
