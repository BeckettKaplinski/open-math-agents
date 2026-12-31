import OMAReductions.R_oeis_a157182_R1
import Mathlib

-- Credit: @kumagi

namespace OMA.R_oeis_a157182_R1_H1_R2

open OMA.S_oeis_a157182

/-!
The empty infimum in ℕ returns zero. Two such failures, not one, destroy
injectivity. We characterize precisely which failures can be tolerated
using common prime shifts of actual neighbours. No assumption is made
about prime pairs at gaps not tested by this process.
-/

/-- Two even predecessors always have an unused positive common prime shift. -/
def H1 : Prop :=
  ∀ n r c : ℕ, pos n = (r+1,c+1) →
    grid n (r,c+1) % 2 = 0 → grid n (r+1,c) % 2 = 0 →
    ∃ m : ℕ, 0 < m ∧ (∀ i < n, a i ≠ m) ∧
      (grid n (r,c+1) + m).Prime ∧ (grid n (r+1,c) + m).Prime

/-- At most one time with two odd predecessors has already exhausted
all their common prime shifts. -/
def H2 : Prop :=
  Set.Subsingleton {n : ℕ | ∃ r c : ℕ, pos n = (r+1,c+1) ∧
    grid n (r,c+1) % 2 = 1 ∧ grid n (r+1,c) % 2 = 1 ∧
    ∀ m : ℕ, 0 < m → (grid n (r,c+1) + m).Prime →
      (grid n (r+1,c) + m).Prime → ∃ i < n, a i = m}

lemma step (i : ℕ) : pos (i+1) = nextPos (pos i) :=
  Function.iterate_succ_apply' _ _ _

lemma tri (s : ℕ) : (s+1).choose 2 = s + s.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

lemma rank_pos (n : ℕ) : ((pos n).1 + (pos n).2 + 1).choose 2 + (pos n).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step]
    generalize pos n = q at ih ⊢
    rcases q with ⟨r,c⟩
    cases c with
    | zero =>
      change (r+0+1).choose 2 + r = n at ih
      change (0+(r+1)+1).choose 2 + 0 = n+1
      simp only [Nat.zero_add, Nat.add_zero] at *
      rw [tri (r+1)]
      omega
    | succ c =>
      change (r+(c+1)+1).choose 2 + r = n at ih
      change (r+1+c+1).choose 2 + (r+1) = n+1
      rw [show r+1+c = r+(c+1) by omega]
      omega

lemma cell (r c : ℕ) : pos ((r+c+1).choose 2 + r) = (r,c) := by
  match r, c with
  | 0, 0 => rfl
  | 0, c+1 =>
    rw [show (0+(c+1)+1).choose 2 + 0 = (c+0+1).choose 2 + c + 1 by
          simp only [Nat.zero_add, Nat.add_zero]; rw [tri (c+1)]; omega,
        step, cell c 0]
    rfl
  | r+1, c =>
    rw [show (r+1+c+1).choose 2 + (r+1) = (r+(c+1)+1).choose 2 + r + 1 by
          rw [show r+1+c = r+(c+1) by omega]; omega,
        step, cell r (c+1)]
    rfl
termination_by (r+c,r)
decreasing_by all_goals omega

lemma index_of {n r c : ℕ} (e : pos n = (r,c)) : (r+c+1).choose 2 + r = n := by
  simpa only [e] using rank_pos n

lemma old {i n : ℕ} (hi : i < n) : grid n (pos i) = a i := by
  change i+1 ≤ n at hi
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have ne : pos i ≠ pos n := by
      intro eq
      have h := rank_pos i
      rw [eq, rank_pos] at h
      omega
    rw [grid, Function.update_of_ne ne, ih]

lemma fresh_iff {n m : ℕ} (hm : 0 < m) :
    (∀ q, grid n q ≠ m) ↔ ∀ i < n, a i ≠ m := by
  constructor
  · intro h i hi
    rw [← old hi]
    exact h _
  · induction n with
    | zero => intro _ q; rw [grid]; exact hm.ne
    | succ n ih =>
      intro h q
      by_cases eq : q = pos n
      · subst q; exact h n (Nat.lt_succ_self n)
      rw [grid, Function.update_of_ne eq]
      exact ih (fun i hi => h i (by omega)) _

lemma rule {n r c : ℕ} (e : pos n = (r,c)) :
    a n = sInf {m : ℕ | 0 < m ∧ (∀ i < n, a i ≠ m) ∧
      (0 < r → (grid n (r-1,c) + m).Prime) ∧
      (0 < c → (grid n (r,c-1) + m).Prime)} := by
  conv => lhs; unfold a
  rw [grid, Function.update_self, e]
  congr 1
  ext m
  by_cases h : 0 < m
  · simp only [Set.mem_ofPred_eq, fresh_iff h]
  · simp [h]

lemma success {n r c : ℕ} (e : pos n = (r,c)) (h : a n ≠ 0) :
    (∀ i < n, a i ≠ a n) ∧
    (0 < r → (grid n (r-1,c) + a n).Prime) ∧
    (0 < c → (grid n (r,c-1) + a n).Prime) := by
  rw [rule e] at h ⊢
  exact (Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr
    (fun he => h (Nat.sInf_eq_zero.mpr (.inr he))))).2

lemma fail {n r c : ℕ} (e : pos n = (r,c)) (z : a n = 0)
    {m : ℕ} (hm : 0 < m)
    (hu : 0 < r → (grid n (r-1,c) + m).Prime)
    (hl : 0 < c → (grid n (r,c-1) + m).Prime) : ∃ i < n, a i = m := by
  by_contra! h
  rw [rule e] at z
  rcases Nat.sInf_eq_zero.mp z with bad | empty
  · exact (Nat.lt_irrefl 0) bad.1
  · exact Set.notMem_empty m (empty ▸
      (show m ∈ {t : ℕ | 0 < t ∧ (∀ i < n, a i ≠ t) ∧
          (0 < r → (grid n (r-1,c) + t).Prime) ∧
          (0 < c → (grid n (r,c-1) + t).Prime)} from ⟨hm,h,hu,hl⟩))

lemma axis {n r c : ℕ} (e : pos n = (r,c)) (b : r = 0 ∨ c = 0) : a n ≠ 0 := by
  intro z
  let x := if r = 0 then grid n (r,c-1) else grid n (r-1,c)
  let u := (Finset.range n).sup a
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (u+x+1)
  have prime : (x + (p-x)).Prime := by rwa [show x + (p-x) = p by omega]
  obtain ⟨i, hi, he⟩ := fail e z (m := p-x) (by omega)
    (fun hr => by simpa only [x, if_neg hr.ne'] using prime)
    (fun hc => by simpa only [x, if_pos (b.resolve_right hc.ne')] using prime)
  have lui : a i ≤ u := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  omega

lemma origin : a 0 = 1 := by
  have e : pos 0 = (0,0) := rfl
  have hn := axis e (.inl rfl)
  have h : a 0 ≤ 1 := by
    rw [rule e]
    apply Nat.sInf_le
    simp
  omega

lemma second : a 1 = 2 := by
  have e : pos 1 = (0,1) := rfl
  have hn := axis e (.inl rfl)
  have hf := (success e hn).1 0 (by decide)
  have h : a 1 ≤ 2 := by
    rw [rule e]
    apply Nat.sInf_le
    refine ⟨by decide, ?_, by simp, fun _ => ?_⟩
    · intro i hi
      rw [show i = 0 by omega, origin]
      decide
    · change (a 0 + 2).Prime
      rw [origin]
      decide
  have := origin
  omega

lemma before {i n u v r c : ℕ} (ei : pos i = (u,v)) (en : pos n = (r,c))
    (hs : u+v+1 = r+c) : i < n := by
  have hi := index_of ei
  have hn := index_of en
  rw [hs] at hi
  rw [tri (r+c)] at hn
  omega

lemma earlier {n r c : ℕ} (en : pos n = (r,c)) (u v : ℕ) (hs : u+v+1 = r+c) :
    ∃ i < n, pos i = (u,v) ∧ grid n (u,v) = a i := by
  have ei := cell u v
  have hi := before ei en hs
  exact ⟨_, hi, ei, by rw [← ei, old hi]⟩

lemma large {n r c : ℕ} (e : pos n = (r,c)) (hs : 2 ≤ r+c)
    (h : a n ≠ 0) : 2 < a n := by
  have hn : 1 < n := by
    by_contra! he
    interval_cases n
    · change (0,0) = (r,c) at e
      simp at e
      omega
    · change (0,1) = (r,c) at e
      simp at e
      omega
  have h₀ := (success e h).1 0 (by omega)
  have h₁ := (success e h).1 1 hn
  rw [origin] at h₀
  rw [second] at h₁
  omega

/-- A successful entry on or beyond the third diagonal has parity opposite
to every predecessor, including a possible zero. -/
lemma flip {x y : ℕ} (hy : 2 < y) (hp : (x+y).Prime) : (x+y)%2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

lemma parity_to (n : ℕ) (h : H1 ∨ ∀ i ≤ n, a i ≠ 0) : a n % 2 = ((pos n).1 + (pos n).2 + 1) % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r,c,e⟩ : ∃ r c : ℕ, pos n = (r,c) := ⟨_,_,rfl⟩
    rw [e]
    change a n % 2 = (r+c+1)%2
    have prev : ∀ u v : ℕ, u+v+1 = r+c → grid n (u,v) % 2 = (r+c)%2 := by
      intro u v eq
      obtain ⟨i, hi, ei, g⟩ := earlier e u v eq
      have cut : H1 ∨ ∀ j ≤ i, a j ≠ 0 :=
        h.imp_right (fun f j hj => f j (by omega))
      rw [g, ih i hi cut, ei, ← eq]
    by_cases z : a n = 0
    · have shifts := h.resolve_right (fun f => f n le_rfl z)
      have nz : ¬ (r = 0 ∨ c = 0) := fun b => axis e b z
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
      by_contra bad
      obtain ⟨m, hm, hf, hu, hl⟩ := shifts n u v e
        ((prev u (v+1) (by omega)).trans (by omega))
        ((prev (u+1) v (by omega)).trans (by omega))
      obtain ⟨i, hi, he⟩ := fail e z hm (fun _ => hu) (fun _ => hl)
      exact hf i hi he
    by_cases hs : 2 ≤ r+c
    · have hy := large e hs z
      by_cases hr : 0 < r
      · have := flip hy ((success e z).2.1 hr)
        have := prev (r-1) c (by omega)
        omega
      · have := flip hy ((success e z).2.2 (by omega))
        have := prev r (c-1) (by omega)
        omega
    by_cases hn : n = 0
    · subst n
      change (0,0) = (r,c) at e
      simp at e
      rw [origin]
      omega
    have hr : r+c ≠ 0 := by
      intro eq
      have hi := index_of e
      rw [eq] at hi
      change 0+r = n at hi
      omega
    have d : grid n (0,0) = 1 := by
      change grid n (pos 0) = 1
      rw [old (by omega), origin]
    have hp : (1 + a n).Prime := by
      rw [← d]
      by_cases hr : 0 < r
      · simpa only [show r-1 = 0 by omega, show c = 0 by omega] using (success e z).2.1 hr
      · simpa only [show r = 0 by omega, show c-1 = 0 by omega] using (success e z).2.2 (by omega)
    have hne := (success e z).1 0 (by omega)
    rw [origin] at hne
    rcases hp.eq_two_or_odd with he | he <;> omega

lemma parity (h : H1) (n : ℕ) : a n % 2 = ((pos n).1 + (pos n).2 + 1) % 2 :=
  parity_to n (.inl h)

/-- Failure after two even entries forces a repetition locally. The
entry immediately above-right has an even predecessor in common with
the failed cell. If nonzero, it must be odd. But then their common
child cannot be nonzero: it would have to oppose both parities. -/
lemma even_shifts (inj : Function.Injective a) : H1 := by
  intro n r c e hu _
  by_cases z : a n = 0
  · let i := (r+(c+2)+1).choose 2 + r
    let j := (r+(c+1)+1).choose 2 + r
    let t := (r+1+(c+2)+1).choose 2 + (r+1)
    have ei : pos i = (r,c+2) := cell _ _
    have ej : pos j = (r,c+1) := cell _ _
    have et : pos t = (r+1,c+2) := cell _ _
    have hji := before ej ei (by omega)
    have hjn := before ej e (by omega)
    have hit := before ei et (by omega)
    have hnt := before e et (by omega)
    have ni : a i ≠ 0 := by
      intro hi
      have eq := congrArg pos (inj (hi.trans z.symm))
      rw [ei, e] at eq
      simp at eq
    have nt : a t ≠ 0 := fun ht => hnt.ne (inj (z.trans ht.symm))
    have pi := flip (large ei (by omega) ni) ((success ei ni).2.2 (by omega))
    have pt := flip (large et (by omega) nt) ((success et nt).2.1 (by omega))
    have qt := flip (large et (by omega) nt) ((success et nt).2.2 (by omega))
    change (grid i (r,c+1) + a i) % 2 = 1 at pi
    change (grid t (r,c+2) + a t) % 2 = 1 at pt
    change (grid t (r+1,c+1) + a t) % 2 = 1 at qt
    rw [← ej, old hjn] at hu
    rw [← ej, old hji] at pi
    rw [← ei, old hit] at pt
    rw [← e, old hnt, z] at qt
    omega
  obtain ⟨hf, hp, hq⟩ := success e z
  exact ⟨_, Nat.pos_of_ne_zero z, hf, hp (by omega), hq (by omega)⟩

lemma odd_shifts (inj : Function.Injective a) : H2 := by
  have zero : ∀ n r c : ℕ, pos n = (r+1,c+1) →
      (∀ m : ℕ, 0 < m → (grid n (r,c+1) + m).Prime →
        (grid n (r+1,c) + m).Prime → ∃ i < n, a i = m) → a n = 0 := by
    intro n r c e h
    by_contra nz
    obtain ⟨hf, hp, hq⟩ := success e nz
    obtain ⟨i, hi, he⟩ := h _ (Nat.pos_of_ne_zero nz) (hp (by omega)) (hq (by omega))
    exact hf i hi he
  rintro i ⟨r,c,e,_,_,hi⟩ j ⟨u,v,f,_,_,hj⟩
  exact inj ((zero i r c e hi).trans (zero j u v f hj).symm)

lemma shortage (h : H1) {n : ℕ} (z : a n = 0) :
    ∃ r c : ℕ, pos n = (r+1,c+1) ∧
      grid n (r,c+1) % 2 = 1 ∧ grid n (r+1,c) % 2 = 1 ∧
      ∀ m : ℕ, 0 < m → (grid n (r,c+1) + m).Prime →
        (grid n (r+1,c) + m).Prime → ∃ i < n, a i = m := by
  obtain ⟨r,c,e⟩ : ∃ r c : ℕ, pos n = (r,c) := ⟨_,_,rfl⟩
  have nz : ¬ (r = 0 ∨ c = 0) := fun b => axis e b z
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  have hn := parity h n
  rw [z, e] at hn
  change 0 % 2 = (u+1+(v+1)+1)%2 at hn
  have odd : ∀ x y : ℕ, x+y+1 = u+1+(v+1) → grid n (x,y) % 2 = 1 := by
    intro x y eq
    obtain ⟨i,hi,ei,g⟩ := earlier e x y eq
    rw [g, parity h i, ei]
    change (x+y+1)%2 = 1
    omega
  refine ⟨u,v,e,odd _ _ (by omega),odd _ _ (by omega),?_⟩
  exact fun _ hm hp hq => fail e z hm (fun _ => hp) (fun _ => hq)

lemma positive_unique {i j : ℕ} (z : a i ≠ 0) (eq : a i = a j) : i = j := by
  rcases lt_trichotomy i j with lt | he | gt
  · exact False.elim ((success (show pos j = (_,_) from rfl)
      (eq ▸ z : a j ≠ 0)).1 i lt eq)
  · exact he
  · exact False.elim ((success (show pos i = (_,_) from rfl) z).1 j gt eq.symm)

theorem main : H1 → H2 → OMA.R_oeis_a157182_R1.H1 := by
  intro h k i j eq
  by_cases z : a i = 0
  · exact k (shortage h z) (shortage h (eq.symm.trans z))
  exact positive_unique z eq

theorem exact_split : Function.Injective a ↔ H1 ∧ H2 :=
  ⟨fun inj => ⟨even_shifts inj, odd_shifts inj⟩, fun h => main h.1 h.2⟩

/-- At the first failure there is a strictly positive even gap d. The
lower members of ALL prime pairs of gap d lie in a finite set: below
or at the smaller predecessor x, or among translates of earlier entries. -/
theorem first_failure {n : ℕ} (z : a n = 0) (first : ∀ i < n, a i ≠ 0) :
    ∃ x d : ℕ, 0 < x ∧ 0 < d ∧ d%2 = 0 ∧
      ∀ p : ℕ, p.Prime → (p+d).Prime →
        p ∈ Finset.range (x+1) ∪ (Finset.range n).image (fun i => x + a i) := by
  obtain ⟨r,c,e⟩ : ∃ r c : ℕ, pos n = (r,c) := ⟨_,_,rfl⟩
  have nz : ¬ (r = 0 ∨ c = 0) := fun b => axis e b z
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  obtain ⟨i, hi, ei, gi⟩ := earlier e u (v+1) (by omega)
  obtain ⟨j, hj, ej, gj⟩ := earlier e (u+1) v (by omega)
  have lt : i < j := by
    have si := index_of ei
    have sj := index_of ej
    rw [show u+(v+1) = u+1+v by omega] at si
    omega
  have ni := first i hi
  have nj := first j hj
  have ne := (success ej nj).1 i lt
  have pi := parity_to i (.inr (fun k hk => first k (by omega)))
  have pj := parity_to j (.inr (fun k hk => first k (by omega)))
  rw [ei] at pi
  rw [ej] at pj
  change a i % 2 = (u+(v+1)+1)%2 at pi
  change a j % 2 = (u+1+v+1)%2 at pj
  let x := min (a i) (a j)
  let d := max (a i) (a j) - x
  refine ⟨x,d,by unfold x; omega,by unfold d x; omega,by unfold d x; omega,?_⟩
  intro p hp hq
  by_cases h : p ≤ x
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have both : ∀ y, y = a i ∨ y = a j → (y + (p-x)).Prime := by
    intro y hy
    have eq : y + (p-x) = p ∨ y + (p-x) = p+d := by
      unfold d x
      unfold x at h
      omega
    rcases eq with eq | eq
    · rwa [eq]
    · rwa [eq]
  obtain ⟨k, hk, ek⟩ := fail e z (m := p-x) (by omega)
    (fun _ => both _ (.inl gi))
    (fun _ => both _ (.inr gj))
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by omega⟩)

theorem obstruction (bad : ¬ Function.Injective a) :
    ∃ d : ℕ, 0 < d ∧ d%2 = 0 ∧ {p : ℕ | p.Prime ∧ (p+d).Prime}.Finite := by
  classical
  have hz : ∃ n, a n = 0 := by
    by_contra! h
    exact bad (fun {i _} he => positive_unique (h i) he)
  obtain ⟨x,d,_,hd,even,hp⟩ := first_failure (Nat.find_spec hz)
    (fun _ h => Nat.find_min hz h)
  refine ⟨d, hd, even, (Finset.finite_toSet (Finset.range (x+1) ∪
    (Finset.range (Nat.find hz)).image (fun i => x + a i))).subset ?_⟩
  exact fun p h => hp p h.1 h.2





end OMA.R_oeis_a157182_R1_H1_R2
