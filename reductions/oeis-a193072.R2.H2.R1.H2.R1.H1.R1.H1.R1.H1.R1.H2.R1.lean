import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset

/- The starting edge has B m + Z m q = 5 A m + B q by its strict
logarithm condition. With exactly two more charges, deleting either
maximum leaves a single rank. The question becomes how small a parent
of q can be for the specified two later edges. Write 2m+1 = 3q+6a.
Only the two quadratic root classes modulo q can contribute.

The large range is discharged below by summing the missing levels
in the integer logarithms of the siblings. In particular at length
two we only need 2L < 5 * 3^18 + 14. -/
def H1 : Prop :=
  ∀ q a r s v z : ℕ,
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let A := fun p => (K p).card - 1
    let G := fun p => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let B := fun p => Nat.log 3 p - 5
    let Z := fun p q => 5*A p + B q - B p
    let F := Relation.ReflTransGen (fun p q => G p ∧ q ∈ K p ∧ Z p q = 0)
    let m := (3*q+6*a-1)/2
    let L := Nat.log 9 m
    0 < a → q ∣ 12*a^2+1 → G m → q ∈ K m → m < (∏ t ∈ K m, t) →
    3*(L-Nat.log 9 q) < 4*A m → L < 968551230 →
    F q r → G r → r < (∏ t ∈ K r, t) → s ∈ K r → G s → 0 < Z r s →
    F s v → G v → v < (∏ t ∈ K v, t) → (z = 0 ∨ z ∈ K v ∧ G z) → 0 < Z v z →
    let b := (B q + Z r s + Z v z)/5
    9^((4*(A m+b)+2)/3 + 1) ≤ m

/- For a longer tail, use local inequalities with three mark counts.
V p j k is zero for an unavailable state or an upper bound plus one
for a walk starting at p with j paid edges of which k are marked.
A free edge carries the bound unchanged. A paid edge earns 2J times
its charge, plus ((d+1)D-J) times its charge if marked. For fixed
parameters a candidate table can be built in increasing order of p
by taking the maximum of the required lower bounds, starting with
one at j=k=0 and zero elsewhere.

The choice d is the number of ranks paid at the second maximum.
J/D is the sum of the remaining reciprocal ranks. The two_marks
lemma lets us use any d with J ≤ (d+1)D and pay for the entire
rank estimate by marking only two edges. The table has no threshold
or list parameter. -/
def H2 : Prop :=
  ∀ m q n : ℕ,
    let h := fun p : ℕ => (p^2+p+1)/3
    let K := fun p => (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let A := fun p => (K p).card - 1
    let G := fun p => 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let B := fun p => Nat.log 3 p - 5
    let Z := fun p q => 5*A p + B q - B p
    let L := Nat.log 9 m
    G m → q ∈ K m → m < (∏ t ∈ K m, t) → 3*(L-Nat.log 9 q) < 4*A m →
    3 ≤ n → 728*3^(n-1) ≤ (q-1)*2^(n-1) → 2*L < 5*3^(6*(n+1))+14 →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ n-1 ∧
    let D := Nat.factorial (n-1)
    let J := ∑ i ∈ range (n-1-d), D/(d+i+1)
    J ≤ (d+1)*D ∧
    ∃ V : ℕ → ℕ → ℕ → ℕ, (∀ p ≤ q, 0 < V p 0 0) ∧
      (∀ p ≤ q, G p → ∀ r ∈ K p, Z p r = 0 →
        ∀ j ≤ n, ∀ k ≤ 2, V r j k ≤ V p j k) ∧
      (∀ p ≤ q, G p → p < (∏ t ∈ K p, t) → ∀ r, (r = 0 ∨ r ∈ K p ∧ G r) → 0 < Z p r →
        ∀ j < n, ∀ k ≤ 2, 0 < V r j k →
          V r j k + 2*J*Z p r ≤ V p (j+1) k ∧
          (k < 2 → V r j k + (2*J + ((d+1)*D-J))*Z p r ≤ V p (j+1) (k+1))) ∧
      (0 < V q n 2 → 2*D*(5*A m+B q) + V q n 2 ≤ 2*D*(5*(3*(L-1)/4)+5))

-- The cubic factor and logarithm conventions are those of the
-- parent reduction by @MonMothma1ABY. The estimate below uses the
-- congruence of each factor even below the chosen level.
-- The loss in replacing every log by d is summed over its missing levels.
lemma count_below (S : Finset ℕ) (hs : ∀ r ∈ S, 7 ≤ r ∧ r % 6 = 1) (d : ℕ) :
    6 * (S.filter fun r => Nat.log 3 r < d).card ≤ 3^d := by
  let T := S.filter fun r => Nat.log 3 r < d
  have ht {r : ℕ} (hr : r ∈ T) : 7 ≤ r ∧ r % 6 = 1 ∧ r < 3^d := by
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    have hx := hs r hr
    exact ⟨hx.1,hx.2,lt_of_not_ge fun e => hl.not_ge (Nat.le_log_of_pow_le (by decide) e)⟩
  have hb : T.card ≤ (range (3^d / 6)).card := by
    apply card_le_card_of_injOn (fun r => r/6-1)
    · intro r hr
      have := ht hr
      apply mem_range.mpr
      change r/6-1 < 3^d/6
      omega
    · intro i hi j hj he
      change i/6-1 = j/6-1 at he
      have := ht hi
      have := ht hj
      omega
  rw [card_range] at hb
  change 6*T.card ≤ 3^d
  omega

lemma levels (S : Finset ℕ) (hs : ∀ r ∈ S, 7 ≤ r ∧ r % 6 = 1) (d : ℕ) :
    4 * (d*S.card) ≤ 4 * (∑ r ∈ S, min d (Nat.log 3 r)) + 3^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hc := count_below S hs (d+1)
    have he : (∑ r ∈ S, min (d+1) (Nat.log 3 r)) +
        (S.filter fun r => Nat.log 3 r < d+1).card =
        (∑ r ∈ S, min d (Nat.log 3 r)) + S.card := by
      rw [card_filter, ← sum_add_distrib]
      have hone : S.card = ∑ _i ∈ S, (1:ℕ) := by simp
      rw [hone, ← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      split <;> omega
    rw [pow_succ] at hc ⊢
    rw [Nat.succ_mul d S.card]
    omega

lemma sum_floor_log (S : Finset ℕ) (hs : ∀ r ∈ S, 0 < r) :
    3 ^ (∑ r ∈ S, Nat.log 3 r) ≤ ∏ r ∈ S, r := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun r hr => Nat.pow_log_le_self 3 (hs r hr).ne'

lemma level_price (S : Finset ℕ) {d p q : ℕ} (hd : 5 ≤ d) (hp : 729 ≤ p)
    (hs : ∀ r ∈ S, 243 ≤ r ∧ r % 6 = 1 ∧ r ≤ p) (hne : S.Nonempty)
    (hprod : ∏ r ∈ S, r ≤ (p^2+p+1)/3) (hq : q = 0 ∨ q ∈ S) :
    4*d*(5*(S.card-1) + (Nat.log 3 q - 5) - (Nat.log 3 p - 5)) ≤
      20*Nat.log 3 p + 5*3^d := by
  have hp' := (show 6 ≤ Nat.log 3 729 by decide).trans (Nat.log_mono_right hp)
  have hl : ∑ r ∈ S, Nat.log 3 r ≤ 2 * Nat.log 3 p := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    have h2 : (p^2+p+1)/3 < 3^(2 * Nat.log 3 p + 1) := by
      have h3 := Nat.pow_le_pow_left (show p+1 ≤ 3^(Nat.log 3 p+1) from h1) 2
      rw [pow_succ 3 (Nat.log 3 p)] at h3
      rw [pow_succ 3 (2 * Nat.log 3 p), mul_comm 2, pow_mul]
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      nlinarith
    have ht := (sum_floor_log S fun r hr => lt_of_lt_of_le (by decide) (hs r hr).1).trans_lt
      (hprod.trans_lt h2)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp ht)
  obtain ⟨a,ha,hqa⟩ : ∃ a ∈ S, q ≤ a := by
    rcases hq with e|e
    · obtain ⟨a,ha⟩ := hne
      exact ⟨a,ha,by omega⟩
    · exact ⟨q,e,le_rfl⟩
  have hb := (show 5 ≤ Nat.log 3 243 by decide).trans (Nat.log_mono_right (hs a ha).1)
  have hba := Nat.log_mono_right (b:=3) hqa
  have hbp := Nat.log_mono_right (b:=3) (hs a ha).2.2
  have hc := levels (S.erase a) (fun r hr => by
    obtain ⟨h1,h2,_⟩ := hs r (mem_erase.mp hr).2
    exact ⟨by omega,h2⟩) d
  have hlt : (∑ r ∈ S.erase a, min d (Nat.log 3 r)) + Nat.log 3 a ≤ 2 * Nat.log 3 p := by
    refine le_trans (Nat.add_le_add_right (sum_le_sum (fun r (_ : r ∈ S.erase a) =>
      min_le_right d (Nat.log 3 r))) _) ?_
    rwa [sum_erase_add _ _ ha]
  rw [card_erase_of_mem ha] at hc
  let u := Nat.log 3 q - 5
  let v := Nat.log 3 p - 5
  have hg : u ≤ v := by unfold u v; omega
  have he : 4 * (d * (S.card-1)) + 4*u + 20 ≤ 8 * Nat.log 3 p + 3^d := by
    unfold u
    omega
  have hv : Nat.log 3 p = v + 5 := by unfold v; omega
  change 4*d*(5*(S.card-1)+u-v) ≤ _
  by_cases h : v ≤ 5*(S.card-1)+u
  · have heq := Nat.sub_add_cancel h
    have hm := congrArg (fun t : ℕ => 4*d*t) heq
    have hx : 5*v + d*u ≤ d*v + 5*u := by
      nlinarith only [hg,hd]
    nlinarith only [hm, he, hv, hx]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero]
    exact Nat.zero_le _

lemma uniform_budget {n b L e x u c : ℕ} (hn : 2 ≤ n)
    (hb : b+4 ≤ 2*L) (hL : 5*3^(6*(n+1)) + 14 ≤ 2*L)
    (he : 4*(6*(n+1))*e ≤ 20*(2*L+1) + 5*3^(6*(n+1)))
    (hx : 4*(6*(n+1))*x ≤ 20*(2*L+1) + 5*3^(6*(n+1))) (hc : c ≤ x) :
    b + e + x + (∑ i ∈ range (n-1), min c (u/(i+1))) ≤ 5 * (3 * (L-1)/4) + 4 := by
  have hr : (∑ i ∈ range (n-1), min c (u/(i+1))) ≤ (n-1)*x := by
    calc
      _ ≤ ∑ _i ∈ range (n-1), x := sum_le_sum fun _ _ => (min_le_left _ _).trans hc
      _ = _ := by simp
  let z := max x e
  have hz : 4*(6*(n+1))*z ≤ 20*(2*L+1)+5*3^(6*(n+1)) := by
    rcases le_total x e with h|h
    · simpa only [z,max_eq_right h] using he
    · simpa only [z,max_eq_left h] using hx
  have hsum : e+x+(n-1)*x ≤ (n+1)*z := by
    have hxx : x ≤ z := le_max_left _ _
    have hee : e ≤ z := le_max_right _ _
    rw [Nat.sub_mul,one_mul,add_mul,one_mul]
    have hxn := Nat.mul_le_mul_left n hxx
    have h1 := Nat.mul_le_mul_right x (show 1 ≤ n by omega)
    rw [one_mul] at h1
    omega
  rw [mul_assoc 4, mul_assoc 6] at hz
  omega

-- Parameterize possible parents of q on the odd lift of a quadratic root.
lemma lift_index {m q : ℕ} (hm : m%3 = 1) (hq : q.Prime) (hl : 243 ≤ q)
    (hd : q ∣ m^2+m+1) (hu : 3*q ≤ 2*m+1) :
    ∃ a : ℕ, 0 < a ∧ q ∣ 12*a^2+1 ∧ (3*q+6*a-1)/2 = m := by
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  let a := (2*m+1-3*q)/6
  have he : 2*m+1 = 3*q+6*a := by unfold a; omega
  have heq : 4*(m^2+m+1) = q*(9*q+36*a) + 3*(12*a^2+1) := by
    calc
      _ = (2*m+1)^2+3 := by ring
      _ = _ := by rw [he]; ring
  have hh : q ∣ 3*(12*a^2+1) := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right q (9*q+36*a))).mpr
    rw [← heq]
    exact dvd_mul_of_dvd_right hd _
  have ha := (hq.dvd_mul.mp hh).resolve_left fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  refine ⟨a,?_,ha,by omega⟩
  by_contra! h
  rw [show a = 0 by omega] at ha
  norm_num at ha
  omega

lemma compare_logs {p : ℕ} (h : 243 ≤ p) :
    5 ≤ Nat.log 3 p ∧ 2 * Nat.log 9 p ≤ Nat.log 3 p ∧ Nat.log 3 p ≤ 2 * Nat.log 9 p + 1 := by
  have hb := (show 5 ≤ Nat.log 3 243 by decide).trans (Nat.log_mono_right h)
  have ha : 3^(2 * Nat.log 9 p) ≤ p := by
    rw [pow_mul]
    exact Nat.pow_log_le_self 9 (by omega)
  have hc : 3^(Nat.log 3 p) < 3^(2*(Nat.log 9 p+1)) := by
    rw [pow_mul]
    exact (Nat.pow_log_le_self 3 (by omega : p ≠ 0)).trans_lt
      (Nat.lt_pow_succ_log_self (by decide : 1 < 9) p)
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hc
  exact ⟨hb,Nat.le_log_of_pow_le (by decide) ha,by omega⟩

lemma threshold_cost (t : ℕ) (D : List ℕ) :
    t * (D.filter fun y => t ≤ y).length ≤ D.sum := by
  induction D with
  | nil => simp
  | cons a D ih =>
    by_cases h : t ≤ a
    · simp only [List.filter_cons,decide_eq_true h, if_true,List.length_cons,
        List.sum_cons, Nat.mul_succ]
      omega
    · simp only [List.filter_cons,decide_eq_false h, Bool.false_eq_true, if_false,List.sum_cons]
      omega


-- Bound d terms by the second maximum y. Clear the denominators
-- for the remaining terms using l factorial. Symmetrizing x and y
-- then makes the two marked entries interchangeable.
lemma two_marks {l d x y u s : ℕ} (hd : 1 ≤ d) (hdl : d ≤ l)
    (hy : y ≤ x) (hs : x + u ≤ s) :
    let D := Nat.factorial l
    let J := ∑ i ∈ range (l-d), D/(d+i+1)
    J ≤ (d+1)*D →
    2*D*(x + ∑ i ∈ range l, min y (u/(i+1))) ≤
      2*J*s + ((d+1)*D-J)*(x+y) := by
  intro D J hj
  have hh : (∑ i ∈ range d, min y (u/(i+1))) ≤ d*y := by
    calc
      _ ≤ ∑ _i ∈ range d, y := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp
  have ht : D * (∑ i ∈ range (l-d), min y (u/(d+i+1))) ≤ J*u := by
    unfold J
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have he : D/(d+i+1) * (d+i+1) = D :=
      Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (by omega))
    calc
      _ ≤ D * (u/(d+i+1)) := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ = D/(d+i+1) * (u/(d+i+1)*(d+i+1)) := by
          conv_lhs => lhs; rw [← he]
          ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hl : D * (∑ i ∈ range l, min y (u/(i+1))) ≤ D*(d*y) + J*u := by
    conv_lhs => rhs; arg 1; rw [← Nat.add_sub_of_le hdl]
    rw [sum_range_add,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) ht
  have he := congrArg (fun t : ℕ => t*(x+y)) (Nat.sub_add_cancel hj)
  have hdx : D ≤ d*D + J := by simpa using
    (Nat.mul_le_mul_right D hd).trans (Nat.le_add_right _ J)
  have hcross : D*x + (d*D+J)*y ≤ D*y + (d*D+J)*x := by nlinarith only [hdx,hy]
  nlinarith only [hl,he,hcross,Nat.mul_le_mul_left J hs]

-- V p j k bounds the score plus one for j paid edges from p, with
-- exactly k of them marked. Zero can be used for an unreachable state.
-- M and R specify the marked and remaining costs by a permutation,
-- so repeated equal costs need no special choice of indices.
lemma trace_score {F : ℕ → ℕ → Prop} (w : ℕ × ℕ → ℕ) (V : ℕ → ℕ → ℕ → ℕ)
    {b n a c : ℕ} (init : ∀ p ≤ b, 0 < V p 0 0)
    (skip : ∀ p r, F p r → p ≤ b → r ≤ p ∧ ∀ j ≤ n, ∀ k ≤ 2, V r j k ≤ V p j k)
    (E : List (ℕ × ℕ)) (m q : ℕ) (hq : q ≤ b) (hn : E.length ≤ n)
    (hc : ((m,q)::E).IsChain (fun e f => F e.2 f.1))
    (hv : ∀ e ∈ E, e.2 ≤ e.1 ∧ (e.1 ≤ b → ∀ j < n, ∀ k ≤ 2, 0 < V e.2 j k →
        V e.2 j k + a*w e ≤ V e.1 (j+1) k ∧
        (k < 2 → V e.2 j k + (a+c)*w e ≤ V e.1 (j+1) (k+1))))
    (M R : List ℕ) (hm : M.length ≤ 2) (hp : (E.map w).Perm (M++R)) :
    1 + a*(E.map w).sum + c*M.sum ≤ V q E.length M.length := by
  induction E generalizing m q M R with
  | nil =>
    have hl := hp.length_eq
    simp only [List.map_nil,List.length_nil,List.length_append] at hl
    have he : M = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [he] using (show 1 ≤ V q 0 0 from init q hq)
  | cons e E ih =>
    obtain ⟨hf,hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨he,hskip⟩ := skip q e.1 hf hq
    obtain ⟨hed,hstep⟩ := hv e (by simp)
    have he' : e.1 ≤ b := he.trans hq
    rw [List.length_cons] at hn
    specialize ih e.1 e.2 (hed.trans he') (by omega) hc'
      (fun f h => hv f (List.mem_cons_of_mem _ h))
    rw [List.map_cons] at hp
    rw [List.map_cons,List.sum_cons,List.length_cons]
    refine le_trans ?_ (hskip _ hn _ hm)
    have hmem := List.mem_append.mp (hp.mem_iff.mp List.mem_cons_self)
    rcases hmem with h|h
    · have ht : (E.map w).Perm (M.erase (w e) ++ R) :=
        (hp.trans ((List.perm_cons_erase h).append_right R)).cons_inv
      have hl := List.length_erase_of_mem h
      have hpos : 0 < M.length := List.length_pos_of_mem h
      have hlen : M.length = (M.erase (w e)).length + 1 := by omega
      have hs := (List.perm_cons_erase h).sum_eq
      rw [List.sum_cons] at hs
      have hi := ih _ _ (by omega) ht
      have hk := (hstep he' E.length hn (M.erase (w e)).length (by omega) (by omega)).2 (by omega)
      rw [hs,hlen]
      nlinarith only [hi,hk]
    · have ht : (E.map w).Perm (M ++ R.erase (w e)) :=
        ((hp.trans ((List.perm_cons_erase h).append_left M)).trans List.perm_middle).cons_inv
      have hi := ih _ _ hm ht
      have hk := (hstep he' E.length hn _ hm (by omega)).1
      nlinarith only [hi,hk]

-- Only descents before the last paid source are counted. Free steps
-- can only decrease the starting value for the next paid edge.
lemma descents {F : ℕ → ℕ → Prop} (hle : ∀ p r, F p r → r ≤ p)
    (E : List (ℕ × ℕ)) (m q : ℕ) (hn : 1 ≤ E.length)
    (hc : ((m,q)::E).IsChain (fun e f => F e.2 f.1))
    (hs : ∀ e ∈ E, 729 ≤ e.1 ∧ 3*e.2 ≤ 2*e.1+1) :
    728*3^(E.length-1) ≤ (q-1)*2^(E.length-1) := by
  induction E generalizing m q with
  | nil => simp at hn
  | cons e E ih =>
    obtain ⟨hf,hc'⟩ := List.isChain_cons_cons.mp hc
    have he := hle _ _ hf
    have hp := hs e (by simp)
    by_cases h : E.length = 0
    · rw [List.length_cons,h]
      simp
      omega
    · have h1 := ih e.1 e.2 (by omega) hc' fun f h' => hs _ (List.mem_cons_of_mem _ h')
      have h2 : (e.2-1)*3 ≤ (q-1)*2 := by omega
      rw [List.length_cons, Nat.add_sub_cancel]
      calc
        _ = 728*3^(E.length-1)*3 := by
          rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ E.length)]
        _ ≤ (e.2-1)*2^(E.length-1)*3 := Nat.mul_le_mul_right _ h1
        _ = (e.2-1)*3*2^(E.length-1) := by ring
        _ ≤ (q-1)*2*2^(E.length-1) := Nat.mul_le_mul_right _ h2
        _ = _ := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ E.length)]

set_option maxHeartbeats 4200000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m q E h K A G B Z F w hm hq hbig hgate hn _ hc he D x hx hmax y t ht k
  have child {p r : ℕ} (hp : G p) (hr : r ∈ K p) :
      243 ≤ r ∧ r % 6 = 1 ∧ r < p ∧ r.Prime ∧ r ∣ p^2+p+1 := by
    obtain ⟨hpf,hsize⟩ := mem_filter.mp hr
    have hlow := hp.2.2.2.2 p (mem_insert_self ..) r hpf
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd : r ∣ p^2+p+1 := by
      rw [(OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq hp.2.2.1).1]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpf) 3
    have hmod := OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.split_prime hpr (by omega) hd
    have hodd := hpr.eq_two_or_odd.resolve_left (by omega)
    have hp' := hp.1
    exact ⟨hlow,by omega,by omega,hpr,hd⟩
  have free_le {p r : ℕ} (hp : F p r) : r ≤ p := by
    induction hp with
    | refl => exact le_rfl
    | tail _ hs ih => exact (child hs.1 hs.2.1).2.2.1.le.trans ih
  have end_le {e : ℕ × ℕ} (mem : e ∈ E) : e.2 ≤ e.1 := by
    obtain ⟨hp,_,hs,_⟩ := he e mem
    exact hs.elim (fun hz => by rw [hz]; exact Nat.zero_le _)
      (fun h => (child hp h.1).2.2.1.le)
  obtain ⟨hq0,_,hqm,hqp,hqd⟩ := child hm hq
  have hm0 : 243 ≤ m := hq0.trans hqm.le
  have hml := compare_logs hm0
  have hql := compare_logs hq0
  have headpay : B m + Z m q = 5*A m+B q := by
    unfold Z B
    omega
  have hy : y ∈ D.erase x := by
    have hne : (D.erase x).toFinset.Nonempty := ⟨t,List.mem_toFinset.mpr ht⟩
    obtain ⟨r,hr,hr'⟩ := exists_mem_eq_sup _ hne id
    exact (show y = r from hr').symm ▸ List.mem_toFinset.mp hr
  have hyx := hmax y (List.mem_of_mem_erase hy)
  have hxk : x+t*k ≤ D.sum := by
    rw [(List.perm_cons_erase hx).sum_eq,List.sum_cons]
    exact Nat.add_le_add_left (threshold_cost t (D.erase x)) x
  -- In the large range the single-edge estimate pays every rank.
  by_cases hlarge : 5 * 3^(6*(E.length+1)) + 14 ≤ 2 * Nat.log 9 m
  · have price {p r : ℕ} (hp : G p) (hr : r = 0 ∨ r ∈ K p) (hpm : p ≤ m) :
        4*(6*(E.length+1))*Z p r ≤ 20*(2*Nat.log 9 m+1)+5*3^(6*(E.length+1)) := by
      have hd : (∏ i ∈ K p, i) ∣ h p :=
        (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i)
          (show K p ⊆ (h p).primeFactors from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
      have hg : p < h p :=
        (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_growth hp.2.2.1 hp.2.1.one_lt).1
      have hp' : ∏ r ∈ K p, r ≤ h p := Nat.le_of_dvd (by omega) hd
      refine (level_price (K p) (d:=6*(E.length+1)) (by omega) hp.1
        (fun i hi => ?_) hp.2.2.2.1 hp' hr).trans ?_
      · obtain ⟨hi₁,hi₂,hi₃,_⟩ := child hp hi
        exact ⟨hi₁,hi₂,hi₃.le⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _
          ((Nat.log_mono_right hpm).trans hml.2.2)) _
    have walk (T : List (ℕ × ℕ)) (a b : ℕ) (hb : b ≤ m)
        (htl : ((a,b)::T).IsChain (fun e f => F e.2 f.1))
        (hall : ∀ e ∈ T, e.2 ≤ e.1) : ∀ e ∈ T, e.1 ≤ m := by
      induction T generalizing a b with
      | nil => simp
      | cons f T ih =>
        obtain ⟨hh,hc'⟩ := List.isChain_cons_cons.mp htl
        have hf := (free_le hh).trans hb
        intro e he'
        rcases List.mem_cons.mp he' with rfl|he'
        · exact hf
        · exact ih _ _ ((hall _ (by simp)).trans hf) hc'
            (fun _ h' => hall _ (List.mem_cons_of_mem _ h')) e he'
    obtain ⟨e,hem,hxe⟩ := List.mem_map.mp hx
    obtain ⟨hp,_,hr,_⟩ := he e hem
    apply uniform_budget hn (by unfold B; omega) hlarge (price hm (Or.inr hq) le_rfl) _ hyx
    rw [← hxe]
    exact price hp (hr.imp_right fun h => h.1)
      (walk E m q hqm.le hc (fun _ h => end_le h) e hem)
  have hsmall := lt_of_not_ge hlarge
  rw [headpay]
  by_cases hlen : E.length = 2
  · have hcut : Nat.log 9 m < 968551230 := by rw [hlen] at hsmall; norm_num at hsmall; omega
    obtain ⟨a,ha,had,ham⟩ := lift_index hm.2.2.1 hqp hq0 hqd (mem_filter.mp hq).2
    have pair : 5*A m+B q+D.sum ≤ 5*(3*(Nat.log 9 m - 1)/4)+4 := by
      unfold D
      have two (l : List (ℕ × ℕ)) (h : l.length = 2) :
          ∃ r s v z, l = [(r,s),(v,z)] := by
        rcases l with _|⟨⟨r,s⟩,l⟩
        · simp at h
        rcases l with _|⟨⟨v,z⟩,l⟩
        · simp at h
        have hl : l = [] := by simpa using h
        exact ⟨r,s,v,z,by rw [hl]⟩
      obtain ⟨r,s,v,z,hee⟩ := two E hlen
      rw [hee] at hc he ⊢
      have hpair : 5*A m+B q+(Z r s + (Z v z+0)) ≤ 5*(3*(Nat.log 9 m - 1)/4)+4 := by
        obtain ⟨hqr,hrest⟩ := List.isChain_cons_cons.mp hc
        have hsv : F s v := (List.isChain_cons_cons.mp hrest).1
        obtain ⟨gr,hr,hs,hrs⟩ := he (r,s) (by simp)
        obtain ⟨gv,hv,hz,hvz⟩ := he (v,z) (by simp)
        have hs' : s ∈ K r ∧ G s := by
          apply hs.resolve_left
          have := free_le hsv
          have hlow : 729 ≤ v := gv.1
          change s ≠ 0
          omega
        have hu := h1 q a r s v z ha had
        rw [ham] at hu
        have hp := hu hm hq hbig hgate hcut hqr gr hr hs'.1 hs'.2 hrs hsv gv hv hz hvz
        have hp' : 9 ^ ((4 * (A m + ((B q + Z r s + Z v z)/5))+2)/3 + 1) ≤ m := hp
        have hl := Nat.le_log_of_pow_le (by decide : 1 < 9) hp'
        omega
      exact hpair
    rw [hlen]
    simp only [show (2:ℕ)-1=1 by decide,sum_range_one,zero_add,Nat.div_one]
    omega
  have hn' : 3 ≤ E.length := by omega
  have lower := descents (F:=F) (fun _ _ h => free_le h) E m q (by omega) hc (by
    intro e h
    obtain ⟨gp,_,hr,_⟩ := he e h
    refine ⟨gp.1,?_⟩
    rcases hr with h0|h0
    · rw [h0]; simp
    · exact (mem_filter.mp h0.1).2)
  obtain ⟨d,hd,hdl,hj,V,init,hfree,hmove,hend⟩ :=
    h2 m q E.length hm hq hbig hgate hn' lower hsmall
  let P := Nat.factorial (E.length-1)
  let J := ∑ i ∈ range (E.length-1-d), P/(d+i+1)
  let T := (d+1)*P-J
  have skip : ∀ p r, F p r → p ≤ q → r ≤ p ∧
      ∀ j ≤ E.length, ∀ k ≤ 2, V r j k ≤ V p j k := by
    intro p r hpr hp
    refine ⟨free_le hpr,?_⟩
    induction hpr with
    | refl => exact fun _ _ _ _ => le_rfl
    | @tail s r hps hsr ih =>
      have hs := (free_le hps).trans hp
      intro j hj' k hk
      exact (hfree s hs hsr.1 r hsr.2.1 hsr.2.2 j hj' k hk).trans (ih j hj' k hk)
  have hperm : D.Perm ([x,y] ++ (D.erase x).erase y) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy).cons x)
  have htrace : 1+2*J*D.sum+T*(x+y) ≤ V q E.length 2 := by
    have htr := trace_score w V (a:=2*J) (c:=T) init skip E m q le_rfl le_rfl hc
      (fun e h => ⟨end_le h, fun h' => hmove _ h' (he e h).1 (he e h).2.1 _
        (he e h).2.2.1 (he e h).2.2.2⟩) _ _ (show [x,y].length ≤ 2 from le_rfl) hperm
    simpa only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero] using htr
  have hrank : 2*P*(x + ∑ i ∈ range (E.length-1), min y (t*k/(i+1))) ≤
      2*J*D.sum + T*(x+y) := two_marks hd hdl hyx hxk hj
  have hv := hend (by omega)
  change 2*P*(5*A m+B q) + V q E.length 2 ≤ 2*P*(5*(3*(Nat.log 9 m-1)/4)+5) at hv
  have hpos : 0 < 2*P := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_left hpos).mp
  rw [add_assoc (5*A m+B q),mul_add (2*P) (5*A m+B q)]
  change _ < 2*P*(5*(3*(Nat.log 9 m-1)/4)+5)
  omega

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
