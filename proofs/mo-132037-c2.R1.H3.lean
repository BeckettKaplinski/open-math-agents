import OMAReductions.R_mo_132037_c2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @max-otc (statement), @MonMothma1ABY (reduction)
-- Group actions with finite stabilizers and compact quotients
-- Source: https://mathoverflow.net/questions/132037
-- Credit: @max-otc
-- Reduction mo-132037-c2.R1 of Group actions with finite stabilizers and compact quotients
-- Credit: @MonMothma1ABY

open OMA.S_mo_132037_c2 HNNExtension HNNExtension.NormalWord

noncomputable section
open Classical
namespace HThree

section Words
variable {B : Type} [Group B] {H K : Subgroup B} (φ : H ≃* K)
abbrev Extn := HNNExtension B H K φ

def link (H K : Subgroup B) (x y : ℤˣ × B) :=
  x.2 ∈ toSubgroup H K x.1 → x.1 = y.1

def value (l : List (ℤˣ × B)) : (Extn φ) :=
  (l.map fun x => (t : (Extn φ)) ^ (x.1 : ℤ) * of x.2).prod

lemma vcons (u : ℤˣ) (a : B) (l : List (ℤˣ × B)) :
    value φ ((u,a) :: l) = t ^ (u : ℤ) * of a * value φ l := by
  simp [value]

lemma vappend (l m : List (ℤˣ × B)) :
    value φ (l ++ m) = value φ l * value φ m := by simp [value]

lemma normal (g : (Extn φ)) : ∃ (b : B) (l : List (ℤˣ × B)), l.IsChain (link H K) ∧ g = of b * value φ l := by
  obtain ⟨d⟩ := TransversalPair.nonempty B H K
  let w := equiv φ d g
  exact ⟨w.head, w.toList, w.chain, ((equiv φ d).symm_apply_apply g).symm⟩

-- Right multiplication changes only the final base factor.
lemma finish {l : List (ℤˣ × B)} (hl : l.IsChain (link H K)) (hn : l ≠ []) (b : B) :
    ∃ m : List (ℤˣ × B), m.IsChain (link H K) ∧ m.map Prod.fst = l.map Prod.fst ∧
      value φ m = value φ l * of b := by
  obtain ⟨s, ⟨u,a⟩, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hn
  refine ⟨s ++ [(u,a*b)], ?_, by simp, by simp [value, mul_assoc]⟩
  simpa [List.isChain_append, link] using hl

lemma britton {l : List (ℤˣ × B)} (hl : l.IsChain (link H K)) {b : B}
    (h : of b * value φ l = 1) : l = [] :=
  ReducedWord.toList_eq_nil_of_mem_of_range φ ⟨b,l,hl⟩ (by
    change of b * value φ l ∈ _
    rw [h]
    exact Subgroup.one_mem _)

lemma cyclic {l : List (ℤˣ × B)} (hl : l.IsChain (link H K)) (hn : l ≠ [])
    (hc : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, link H K x y)
    (ht : IsOfFinOrder (value φ l)) : False := by
  have powers (n : ℕ) : ∃ m : List (ℤˣ × B), m.IsChain (link H K) ∧ m.head? = l.head? ∧
      value φ m = value φ l ^ (n+1) := by
    induction n with
    | zero => exact ⟨l,hl,rfl, by simp⟩
    | succ n ih =>
      obtain ⟨m,hm,e,p⟩ := ih
      refine ⟨l ++ m, hl.append hm (by rw [e]; exact hc), ?_, ?_⟩
      · exact List.head?_append_of_ne_nil l hn
      · rw [vappend, p, pow_succ' _ (n+1)]
  obtain ⟨n,hn',hp⟩ := ht.exists_pow_eq_one
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn').elim
  | succ n =>
    obtain ⟨m,hm,e,p⟩ := powers n
    have he := britton φ hm (b := 1) (by rw [map_one, one_mul, p, hp])
    rw [he] at e
    cases l with
    | nil => exact hn rfl
    | cons => simp at e

lemma slide (u : ℤˣ) (a : toSubgroup H K u) :
    (t : (Extn φ)) ^ (u : ℤ) * of (a : B) =
      of (toSubgroupEquiv φ u a : B) * t ^ (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · change (t : Extn φ) ^ (1 : ℤ) * of (a : B) = of (φ a : B) * t ^ (1 : ℤ)
    rw [zpow_one]
    exact t_mul_of a
  · change (t : Extn φ) ^ (-1 : ℤ) * of (a : B) = of (φ.symm a : B) * t ^ (-1 : ℤ)
    rw [zpow_neg, zpow_one]
    exact inv_t_mul_of a

lemma rotate {G : Type} [Group G] (x y : G) : IsConj (x*y) (y*x) :=
  isConj_iff.mpr ⟨y, by group⟩

-- A pinch across the join gives a conjugate shorter by two letters.
lemma torsion (tf : ∀ b : B, IsOfFinOrder b → b = 1) (g : (Extn φ)) (hg : IsOfFinOrder g) :
    g = 1 := by
  obtain ⟨b,l,hl,rfl⟩ := normal φ g
  suffices ∀ n : ℕ, ∀ (l : List (ℤˣ × B)) (b : B), l.length = n →
      l.IsChain (link H K) → IsOfFinOrder (of b * value φ l) → of b * value φ l = 1 from
    this _ l b rfl hl hg
  clear hg hl l b
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l b len hl ht
    by_cases h0 : l = []
    · subst l
      simp only [value, List.map_nil, List.prod_nil, mul_one] at ht ⊢
      obtain ⟨m,hm,p⟩ := ht.exists_pow_eq_one
      have hb := tf b (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,
        of_injective (φ := φ) (by rw [map_pow, p, map_one])⟩)
      rw [hb, map_one]
    obtain ⟨s,hs,es,ps⟩ := finish φ hl h0 b
    have ls : s.length = n := by simpa [len] using congrArg List.length es
    have ns : s ≠ [] := by
      intro he
      apply h0
      exact List.length_eq_zero_iff.mp (len.trans (ls.symm.trans (by simp [he])))
    have ts : IsOfFinOrder (value φ s) := by
      rw [ps]
      exact (rotate _ _).isOfFinOrder ht
    suffices value φ s = 1 by
      rw [ps] at this
      exact mul_eq_one_comm.mp this
    by_cases hc : ∀ x ∈ s.getLast?, ∀ y ∈ s.head?, link H K x y
    · exact (cyclic φ hs ns hc ts).elim
    obtain ⟨m,⟨v,d⟩,rfl⟩ := (List.eq_nil_or_concat' s).resolve_left ns
    cases m with
    | nil => simp [link] at hc
    | cons x m =>
      obtain ⟨u,a⟩ := x
      rw [List.getLast?_append_cons] at hc
      simp [link] at hc
      have hd : d ∈ toSubgroup H K v := hc.1
      have hv : v = -u := Int.units_ne_iff_eq_neg.mp hc.2
      let c := (toSubgroupEquiv φ v ⟨d,hd⟩ : B)
      have eq : value φ [(v,d)] * value φ ((u,a)::m) = of (c*a) * value φ m := by
        have hp : (t : (Extn φ)) ^ (v : ℤ) * of d = of c * t ^ (v : ℤ) := slide φ v ⟨d,hd⟩
        rw [vcons, vcons, show value φ [] = 1 by rfl, mul_one, hp, map_mul]
        rw [show (v : ℤ) = -(u : ℤ) by simp [hv], zpow_neg]
        group
      rw [vappend] at ts ⊢
      have tt := (rotate _ _).isOfFinOrder ts
      rw [eq] at tt
      apply mul_eq_one_comm.mpr
      rw [eq]
      exact ih m.length (by clear * - ls; simp at ls; omega) m (c*a) rfl
        (List.isChain_cons.mp (List.isChain_append.mp hs).1).2 tt
end Words

abbrev C := Multiplicative (ZMod 2)
abbrev Z := Fin 3 → Multiplicative ℤ
abbrev z : C := Multiplicative.ofAdd 1

lemma dichotomy (u : C) : u = 1 ∨ u = z := by
  change u.toAdd = 0 ∨ u.toAdd = (1 : ZMod 2)
  have h := ZMod.val_lt u.toAdd
  rcases (show u.toAdd.val = 0 ∨ u.toAdd.val = 1 by omega) with h0 | h1
  · left
    exact ZMod.val_injective 2 (by simpa using h0)
  · right
    exact ZMod.val_injective 2 (h1.trans (ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1)).symm)

section Embed
variable {A D : Type} [Group A] [Group D] {H K : Subgroup A} {P Q : Subgroup D}
  {φ : H ≃* K} {ψ : P ≃* Q}

lemma faithful (i : A →* D) (hi : Function.Injective i)
    (p : ∀ x, i x ∈ P → x ∈ H) (q : ∀ x, i x ∈ Q → x ∈ K)
    (j : Extn φ →* Extn ψ) (jof : ∀ a, j (of a) = of (i a)) (jt : j t = t) :
    Function.Injective j := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨b,l,hl,rfl⟩ := normal φ g
  let F : ℤˣ × A → ℤˣ × D := fun x => (x.1, i x.2)
  have hm : (l.map F).IsChain (link P Q) := by
    refine List.isChain_map_of_isChain F ?_ hl
    rintro ⟨u,a⟩ ⟨v,b'⟩ h h'
    apply h
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact p a h'
    · exact q a h'
  have hj : j (value φ l) = value ψ (l.map F) := by
    simp [value, List.map_map, Function.comp_def, jt, jof, F, map_list_prod]
  rw [map_mul, jof, hj] at hg
  have hnil : l = [] := List.map_eq_nil_iff.mp (britton ψ hm hg)
  subst l
  simp [value] at hg ⊢
  have hb := (map_eq_one_iff (of : D →* Extn ψ) (of_injective (φ := ψ))).mp hg
  rw [(map_eq_one_iff i hi).mp hb, map_one]

variable (e : C →* D) (i : A →* D)
  (comm : ∀ a u, i a * e u = e u * i a)

def pair : C × A →* D where
  toFun x := e x.1 * i x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc (e x.1) (i x.2), ← mul_assoc (i x.2), comm, mul_assoc, mul_assoc]

include comm in
lemma pair_inj (he : Function.Injective e) (hi : Function.Injective i)
    (tf : ∀ a : A, IsOfFinOrder a → a = 1) :
    Function.Injective (pair e i comm) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨u,a⟩ h
  change e u * i a = 1 at h
  have ha : i a = (e u)⁻¹ := eq_inv_of_mul_eq_one_right h
  have hu : u ^ 2 = 1 := by rcases dichotomy u with rfl | rfl <;> decide
  have a1 := tf a (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hi (by
    rw [map_pow, ha, inv_pow, ← map_pow, hu, map_one, inv_one, map_one])⟩)
  rw [a1, map_one, mul_one] at h
  exact Prod.ext ((map_eq_one_iff e he).mp h) a1

def edgeMap (a : Z →* A) : C × Z →* D :=
  (pair e i comm).comp ((MonoidHom.id C).prodMap a)

variable {e i comm}

lemma intersect (hin : Function.Injective (pair e i comm)) (a : Z →* A)
    (x : A) (hx : i x ∈ (edgeMap e i comm a).range) : x ∈ a.range := by
  obtain ⟨⟨u,y⟩,hy⟩ := hx
  have h : (u,a y) = ((1 : C),x) := hin (by
    change e u * i (a y) = e 1 * i x
    rw [map_one, one_mul]
    exact hy)
  exact ⟨y,congrArg Prod.snd h⟩

lemma involution (hin : Function.Injective (pair e i comm))
    (tf : ∀ a : A, IsOfFinOrder a → a = 1) (a : Z →* A) (d : D)
    (hd : d⁻¹ * (e z * d) ∈ (edgeMap e i comm a).range) :
    d * e z = e z * d := by
  obtain ⟨⟨u,x⟩,hx⟩ := hd
  let J := pair e i comm
  change J (u,a x) = d⁻¹ * (e z * d) at hx
  have h2 : (u,a x) ^ 2 = (1 : C × A) := hin (by
    change J _ = J _
    rw [map_pow, hx, map_one, pow_two]
    have hh : e z * e z = 1 := by rw [← map_mul, show z*z = 1 by decide, map_one]
    calc
      _ = d⁻¹ * ((e z * e z) * d) := by group
      _ = 1 := by rw [hh, one_mul, inv_mul_cancel])
  have ha := tf (a x) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, congrArg Prod.snd h2⟩)
  change e u * i (a x) = _ at hx
  rw [ha, map_one, mul_one] at hx
  have heq : d * e u = e z * d := by rw [hx, mul_inv_cancel_left]
  rcases dichotomy u with h | h
  · rw [h, map_one, mul_one] at heq
    have he : e z = 1 := mul_right_cancel (heq.symm.trans (one_mul d).symm)
    rw [he, one_mul, mul_one]
  · rwa [h] at heq

-- Compare the initial cosets of the two products with the involution.
lemma central (ψ : P ≃* Q) (e : C →* D) (i : A →* D)
    (comm : ∀ a u, i a * e u = e u * i a)
    (cover : ∀ d : D, (∀ u, d * e u = e u * d) → ∃ u a, d = e u * i a)
    (rigid : ∀ (v : ℤˣ) (d : D), d⁻¹ * (e z * d) ∈ toSubgroup P Q v →
      d * e z = e z * d)
    (j : Extn φ →* Extn ψ) (jo : ∀ a, j (of a) = of (i a)) (jt : j t = t)
    (ct : ∀ u, (t : Extn ψ) * of (e u) = of (e u) * t) :
    (∀ w u, j w * of (e u) = of (e u) * j w) ∧
    (∀ g : Extn ψ, (∀ u, g * of (e u) = of (e u) * g) →
      ∃ u w, g = of (e u) * j w) := by
  have cj (w : Extn φ) (u : C) : Commute (j w) (of (e u)) := by
    induction w using HNNExtension.induction_on with
    | of a => rw [jo]; exact (show Commute (i a) (e u) from comm a u).map of
    | t => rw [jt]; exact ct u
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
    | inv x hx => rw [map_inv]; exact hx.inv_left
  refine ⟨fun w u => (cj w u).eq, ?_⟩
  intro g hg
  obtain ⟨d,l,hl,rfl⟩ := normal ψ g
  revert hg
  revert hl
  induction l generalizing d with
  | nil =>
    intro hl hg
    simp only [value, List.map_nil, List.prod_nil, mul_one] at hg ⊢
    obtain ⟨u,a,rfl⟩ := cover d (fun u => of_injective (φ := ψ) (by
      rw [map_mul,map_mul]; exact hg u))
    exact ⟨u, of a, by rw [map_mul, jo]⟩
  | cons x l ih =>
    intro hl hg
    obtain ⟨v,b⟩ := x
    obtain ⟨m,hm,em,pm⟩ := finish ψ hl (by simp) (e z)
    have eq : of d * value ψ m = of (e z * d) * value ψ ((v,b)::l) := by
      rw [pm, ← mul_assoc, hg, map_mul, mul_assoc]
    have hr := (ReducedWord.map_fst_eq_and_of_prod_eq ψ
      (w₁ := ⟨d,m,hm⟩) (w₂ := ⟨e z*d,(v,b)::l,hl⟩) eq).2
    have hz := rigid (-v) d (hr v (by
      change v ∈ m.head?.map Prod.fst
      rw [← List.head?_map, em]
      simp))
    obtain ⟨u,a,ha⟩ := cover d (fun c => by
      rcases dichotomy c with rfl | rfl
      · simp
      · exact hz)
    let x : Extn φ := of a * t ^ (v : ℤ)
    have fac : of d * value ψ ((v,b)::l) = of (e u) * j x * (of b * value ψ l) := by
      simp [x, ha, vcons, jo, jt, mul_assoc]
    have hc (c : C) : Commute (of (e u) * j x) (of (e c)) :=
      ((Commute.all u c).map e |>.map of).mul_left (cj x c)
    have hh (c : C) : (of b * value ψ l) * of (e c) = of (e c) * (of b * value ψ l) := by
      have h := hg c
      rw [fac, mul_assoc, ← mul_assoc (of (e c)), ← (hc c).eq,
        mul_assoc (of (e u) * j x) (of (e c))] at h
      exact mul_left_cancel h
    obtain ⟨u',w,hw⟩ := ih b (List.isChain_cons.mp hl).2 hh
    refine ⟨u*u', x*w, ?_⟩
    rw [fac, hw]
    have hmap : (of (e (u*u')) : Extn ψ) = (of (e u) : Extn ψ) * of (e u') := by
      rw [map_mul, map_mul]
    have hj : j (x*w) = j x * j w := map_mul j x w
    rw [hj, hmap]
    calc
      of (e u) * j x * (of (e u') * j w)
          = of (e u) * (j x * of (e u')) * j w := by group
      _ = of (e u) * (of (e u') * j x) * j w := by rw [(cj x u').eq]
      _ = of (e u) * of (e u') * (j x * j w) := by group
end Embed

section Paths
abbrev I := unitInterval
variable {V : Type}

abbrev L (V : Type) := lp (fun _ : V => ℝ) 1
def point (v : V) : L V := lp.single 1 v 1

lemma mass (v : V) : lp.tsumCLM ℝ V ℝ (point v) = 1 := by
  change ∑' w, point v w = 1
  rw [tsum_eq_single v]
  · exact lp.single_apply_self _ _ _
  · intro w hw
    exact lp.single_apply_ne _ _ _ hw

lemma positive (v w : V) : 0 ≤ point v w := by
  by_cases h : w = v
  · subst w
    rw [point, lp.single_apply_self]
    exact zero_le_one
  · rw [point, lp.single_apply_ne _ _ _ h]

-- The transition from cut n to cut n+1 takes place between times
-- 1/(n+1) and 1/(n+2), as time decreases to zero.
def rate (n : ℕ) (s : I) : ℝ :=
  min 1 (max 0 (((n : ℝ) + 2) * (1 - ((n : ℝ) + 1) * s.val)))

lemma rate_full {n : ℕ} {s : I} (h : ((n : ℝ)+2)*s.val ≤ 1) : rate n s = 1 := by
  apply min_eq_left
  apply le_max_of_le_right
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)
    (sub_nonneg.mpr h)]

lemma rate_empty {n : ℕ} {s : I} (h : 1 ≤ ((n : ℝ)+1)*s.val) : rate n s = 0 := by
  unfold rate
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)),
    min_eq_right zero_le_one]

lemma window (s : I) (hs : s ≠ 0) :
    ∃ n : ℕ, ((n : ℝ)+1)*s.val ≤ 1 ∧ 1 ≤ ((n : ℝ)+2)*s.val := by
  have h : 0 < s.val := lt_of_le_of_ne s.property.1 (fun e => hs (Subtype.ext e.symm))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/s.val)
  have ex : ∃ m : ℕ, 1 ≤ ((m : ℝ)+2)*s.val :=
    ⟨n, by linarith [(div_lt_iff₀ h).mp hn]⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize hk : Nat.find ex = k
  cases k with
  | zero => simpa using s.property.2
  | succ k =>
    have hh := Nat.find_min ex (show k < Nat.find ex by rw [hk]; exact Nat.lt_succ_self k)
    push_cast
    linarith

def travel (p : ℕ → V) (s : I) (N : ℕ) : L V :=
  point (p 0) + ∑ k ∈ Finset.range N, rate k s • (point (p (k+1)) - point (p k))

lemma travel_step (p : ℕ → V) (s : I) (n : ℕ) :
    travel p s (n+1) = travel p s n + rate n s • (point (p (n+1)) - point (p n)) := by
  rw [travel, travel, Finset.sum_range_succ, add_assoc]

lemma travel_stop (p : ℕ → V) (s : I) (m N : ℕ) (hm : m ≤ N)
    (h : ∀ k ≥ m, rate k s = 0 ∨ p (k+1) = p k) :
    travel p s N = travel p s m := by
  induction N, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [travel_step, ih]
    rcases h k hk with e | e <;> simp [e]

lemma travel_full (p : ℕ → V) (s : I) (n : ℕ) (h : ((n : ℝ)+1)*s.val ≤ 1) :
    travel p s n = point (p n) := by
  induction n with
  | zero => simp [travel]
  | succ k ih =>
    push_cast at h
    rw [travel_step, ih (by linarith [s.property.1]), rate_full (n := k) (s := s) (by linarith), one_smul]
    abel

structure Cuts (V : Type) (S : Set (Set V)) where
  root : V
  cut : V → ℕ → V
  start : ∀ v, cut v 0 = root
  bound : V → ℕ
  stop : ∀ v n, bound v ≤ n → cut v n = v
  fits : ∀ σ ∈ S, ∀ n : ℕ, ∃ τ ∈ S, ∀ v ∈ σ, cut v n ∈ τ ∧ cut v (n+1) ∈ τ

variable {S : Set (Set V)} (c : Cuts V S)

def path (s : I) (v : V) := travel (c.cut v) s (c.bound v)

lemma path_zero (v : V) : path c 0 v = point v := by
  rw [path, travel_full (c.cut v) 0 (c.bound v) (by simp), c.stop v _ le_rfl]

lemma path_one (v : V) : path c 1 v = point c.root := by
  rw [path, travel_stop (c.cut v) 1 0 (c.bound v) (Nat.zero_le _) (fun k _ =>
    Or.inl (rate_empty (by simp))), travel]
  simp [c.start]

lemma path_formula (s : I) (n : ℕ) (lo : ((n : ℝ)+1)*s.val ≤ 1)
    (hi : 1 ≤ ((n : ℝ)+2)*s.val) (v : V) :
    path c s v = (1-rate n s) • point (c.cut v n) + rate n s • point (c.cut v (n+1)) := by
  let N := max (c.bound v) (n+1)
  have h : path c s v = travel (c.cut v) s N := by
    symm
    apply travel_stop (c.cut v) s (c.bound v) N (le_max_left _ _)
    intro k hk
    exact .inr (by rw [c.stop v _ (Nat.le.step hk), c.stop v k hk])
  rw [h, travel_stop (c.cut v) s (n+1) N (le_max_right _ _) (by
    intro k hk
    left
    apply rate_empty
    have e : (n : ℝ)+1 ≤ k := by exact_mod_cast hk
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) s.property.1)),
    travel_step, travel_full _ _ _ lo, sub_smul, one_smul, smul_sub]
  abel

lemma path_data (s : I) (σ : Set V) (hσ : σ ∈ S) :
    ∃ τ ∈ S, ∀ v ∈ σ, lp.tsumCLM ℝ V ℝ (path c s v) = 1 ∧
      (∀ w, 0 ≤ path c s v w) ∧ ∀ w ∉ τ, path c s v w = 0 := by
  by_cases hs : s = 0
  · subst s
    refine ⟨σ,hσ,fun v hv => ?_⟩
    rw [path_zero]
    exact ⟨mass v, positive v, fun w hw => lp.single_apply_ne _ _ _ (by
      rintro rfl; contradiction)⟩
  obtain ⟨n,lo,hi⟩ := window s hs
  obtain ⟨τ,hτ,h⟩ := c.fits σ hσ n
  refine ⟨τ,hτ,fun v hv => ?_⟩
  rw [path_formula c s n lo hi]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, mass, mass, smul_eq_mul, smul_eq_mul]
    ring
  · intro w
    have hp : 0 ≤ rate n s := le_min zero_le_one (le_max_left _ _)
    have hq : 0 ≤ 1-rate n s := sub_nonneg.mpr (min_le_left _ _)
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hq (positive _ _)) (mul_nonneg hp (positive _ _))
  · intro w hw
    have h1 : point (c.cut v n) w = 0 :=
      lp.single_apply_ne _ _ _ (fun e => hw (e.symm ▸ (h v hv).1))
    have h2 : point (c.cut v (n+1)) w = 0 :=
      lp.single_apply_ne _ _ _ (fun e => hw (e.symm ▸ (h v hv).2))
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, h1, h2,
      smul_zero, add_zero]

lemma path_norm (s : I) (v : V) : ‖path c s v‖ ≤ 1 := by
  have hp (x : V) : ‖point x‖ = 1 := by rw [point, lp.norm_single (p := 1) (by simp), norm_one]
  by_cases hs : s = 0
  · rw [hs, path_zero, hp]
  obtain ⟨n,lo,hi⟩ := window s hs
  rw [path_formula c s n lo hi]
  apply (norm_add_le _ _).trans
  have h : 0 ≤ rate n s := le_min zero_le_one (le_max_left _ _)
  have k : 0 ≤ 1-rate n s := sub_nonneg.mpr (min_le_left _ _)
  rw [norm_smul, norm_smul, hp, hp, Real.norm_of_nonneg h, Real.norm_of_nonneg k]
  linarith

def flow (s : I) (f : Realization V S) : L V := ∑' v, f.val v • path c s v

lemma flow_sum (s : I) (f : Realization V S) (T : Finset V)
    (h : ∀ v, f.val v ≠ 0 → v ∈ T) :
    flow c s f = ∑ v ∈ T, f.val v • path c s v :=
  tsum_eq_sum (fun v hv => by rw [show f.val v = 0 from Classical.byContradiction (fun hn => hv (h v hn)),
    zero_smul])

variable (fin : ∀ σ ∈ S, σ.Finite)

-- Uniform control in the input vector allows infinitely many incident edges.
include fin in
lemma flow_dist (s : I) (f g : Realization V S) : dist (flow c s f) (flow c s g) ≤ dist f g := by
  let F := fin _ f.property.2.2
  let G := fin _ g.property.2.2
  let T := F.toFinset ∪ G.toFinset
  rw [flow_sum c s f T (fun _ hv => Finset.mem_union_left _ (F.mem_toFinset.mpr hv)),
      flow_sum c s g T (fun _ hv => Finset.mem_union_right _ (G.mem_toFinset.mpr hv)),
      dist_eq_norm, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ T, ‖(f.val - g.val) v‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [← sub_smul, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (path_norm c s v)
    _ ≤ dist f g := by
      change _ ≤ dist f.val g.val
      rw [dist_eq_norm]
      simpa using lp.sum_rpow_le_norm_rpow (p := 1) (by simp) (f.val - g.val) T

include fin in
lemma flow_cont : Continuous (fun x : I × Realization V S => flow c x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,f⟩
  have hc : Continuous (fun x : I × Realization V S => flow c x.1 f) := by
    let F := fin _ f.property.2.2
    have e (u : I) := flow_sum c u f F.toFinset (fun _ hv => F.mem_toFinset.mpr hv)
    simp_rw [e]
    unfold path travel rate
    fun_prop
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h := Metric.continuousAt_iff.mp (hc.continuousAt (x := (s,f))) (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hh⟩ := h
  refine ⟨min δ (ε/2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨u,g⟩ hu
  apply lt_of_le_of_lt (dist_triangle _ (flow c u f) _)
  have h1 : dist g f < ε/2 :=
    lt_of_le_of_lt (le_max_right _ _) ((lt_min_iff.mp hu).2)
  exact (add_lt_add ((flow_dist c fin u g f).trans_lt h1)
    (hh ((lt_min_iff.mp hu).1))).trans_eq (add_halves ε)

lemma contract (c : Cuts V S) (fin : ∀ σ ∈ S, σ.Finite)
    (down : ∀ σ ∈ S, ∀ τ : Set V, τ ⊆ σ → τ.Nonempty → τ ∈ S)
    (sing : ∀ v : V, ({v} : Set V) ∈ S) : ContractibleSpace (Realization V S) := by
  have sums (f : Realization V S) :
      ∑ v ∈ (fin _ f.property.2.2).toFinset, f.val v = 1 := by
    refine Eq.trans (tsum_eq_sum ?_).symm f.property.2.1
    intro v hv
    exact Classical.byContradiction (fun hn => hv ((fin _ f.property.2.2).mem_toFinset.mpr hn))
  have valid (s : I) (f : Realization V S) :
      (∀ w, 0 ≤ flow c s f w) ∧ ∑' w, flow c s f w = 1 ∧ {w | flow c s f w ≠ 0} ∈ S := by
    obtain ⟨τ,hτ,h⟩ := path_data c s _ f.property.2.2
    let F := fin _ f.property.2.2
    have eq := flow_sum c s f F.toFinset (fun _ hv => F.mem_toFinset.mpr hv)
    have ht : ∑' w, flow c s f w = 1 := by
      change lp.tsumCLM ℝ V ℝ (flow c s f) = 1
      rw [eq, map_sum]
      refine Eq.trans (Finset.sum_congr rfl ?_) (sums f)
      intro v hv
      rw [map_smul, (h v (F.mem_toFinset.mp hv)).1, smul_eq_mul, mul_one]
    refine ⟨?_,ht,down τ hτ _ ?_ ?_⟩
    · intro w
      rw [eq, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_nonneg (fun v hv =>
        mul_nonneg (f.property.1 v) ((h v (F.mem_toFinset.mp hv)).2.1 w))
    · intro w hw
      by_contra he
      apply hw
      rw [eq, lp.coeFn_sum, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro v hv
      change f.val v * path c s v w = 0
      rw [(h v (F.mem_toFinset.mp hv)).2.2 w he, mul_zero]
    · by_contra he
      have hh (w : V) : flow c s f w = 0 := by
        by_contra hn
        exact he ⟨w,hn⟩
      simp [hh] at ht
  let base : Realization V S := ⟨point c.root, positive c.root, mass c.root, by
    apply down _ (sing c.root)
    · intro w hw
      exact Classical.byContradiction (fun hn => hw (lp.single_apply_ne _ _ _ hn))
    · refine ⟨c.root,?_⟩
      change point c.root c.root ≠ 0
      rw [point, lp.single_apply_self]
      exact one_ne_zero⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨base, ⟨{ toFun := fun x => ⟨flow c x.1 x.2, valid _ _⟩
                   continuous_toFun := (flow_cont c fin).subtype_mk _
                   map_zero_left := ?_
                   map_one_left := ?_ }⟩⟩
  · intro f
    apply Subtype.ext
    change flow c 0 f = f.val
    unfold flow
    simp_rw [path_zero, point, ← lp.single_smul, smul_eq_mul, mul_one]
    exact (lp.hasSum_single (by simp) f.val).tsum_eq
  · intro f
    apply Subtype.ext
    change flow c 1 f = point c.root
    let F := fin _ f.property.2.2
    rw [flow_sum c 1 f F.toFinset (fun _ hv => F.mem_toFinset.mpr hv)]
    simp_rw [path_one]
    rw [← Finset.sum_smul, sums f, one_smul]
end Paths

lemma transport {A B : Type} [Group A] [Group B] (e : A ≃* B) (h : IsK 1 A) :
    IsK 1 B := by
  rw [IsK] at h ⊢
  obtain ⟨V,act,S,hs,hc,hf⟩ := h
  let _ := MulAction.compHom V e.symm.toMonoidHom
  refine ⟨V, inferInstance, S, ?_, hc, ?_⟩
  · obtain ⟨a,b,c,d,f,g,T,hT⟩ := hs
    refine ⟨a,b,c,fun x => d (e.symm x),fun x => f (e.symm x),g,T,?_⟩
    intro σ hσ
    obtain ⟨τ,hτ,x,hx⟩ := hT σ hσ
    refine ⟨τ,hτ,e x,?_⟩
    change (fun v => e.symm (e x) • v) '' τ = σ
    rwa [e.symm_apply_apply]
  · intro σ hσ
    have : Finite (pstab A V σ) := by simpa only [IsK] using hf σ hσ
    rw [IsK]
    exact Finite.of_injective (fun x : pstab B V σ => (⟨e.symm x.val,x.property⟩ : pstab A V σ))
      (fun _ _ hx => Subtype.ext (e.symm.injective (congrArg Subtype.val hx)))

section Cubes
abbrev Grid := Fin 3 → ℤ

-- Take the full simplex on the vertices of each unit cube.
def cubes : Set (Set Grid) := {σ | σ.Nonempty ∧
  ∀ x ∈ σ, ∀ y ∈ σ, ∀ k, x k ≤ y k + 1}

def clip (x : Grid) (n : ℕ) : Grid := fun k => max (-(n : ℤ)) (min n (x k))

lemma clip_close (x y : ℤ) (h : x ≤ y+1) (n m : ℕ) (a : n ≤ m+1) (b : m ≤ n+1) :
    max (-(n : ℤ)) (min n x) ≤ max (-(m : ℤ)) (min m y) + 1 := by
  omega

def cubeCuts : Cuts Grid cubes where
  root := 0
  cut := clip
  start x := by funext k; simp [clip]
  bound x := Finset.univ.sup fun k => (x k).natAbs
  stop x n hn := by
    funext k
    have h : (x k).natAbs ≤ n := (Finset.le_sup
      (f := fun j => (x j).natAbs) (Finset.mem_univ k)).trans hn
    change max (-(n : ℤ)) (min n (x k)) = x k
    omega
  fits σ hσ n := by
    let τ := (fun v => clip v n) '' σ ∪ (fun v => clip v (n+1)) '' σ
    refine ⟨τ,⟨(hσ.1.image _).inl,?_⟩, fun v hv =>
      ⟨.inl ⟨v,hv,rfl⟩,.inr ⟨v,hv,rfl⟩⟩⟩
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) k <;>
      apply clip_close _ _ (hσ.2 x hx y hy k) <;> omega

instance gridAction : MulAction (C × Z) Grid where
  smul g x k := (g.2 k).toAdd + x k
  one_smul x := by funext k; change (0 : ℤ) + x k = x k; simp
  mul_smul g h x := by funext k; exact add_assoc (g.2 k).toAdd (h.2 k).toAdd (x k)

lemma lattice : IsK 1 (C × Z) := by
  let _ := gridAction
  let box : Set Grid := {x | ∀ k, x k ∈ Set.Icc (-1 : ℤ) 1}
  have fb : box.Finite := Set.Finite.pi' (κ := fun _ : Fin 3 => ℤ)
    (t := fun _ : Fin 3 => Set.Icc (-1 : ℤ) 1)
    (fun _ => Set.finite_Icc _ _)
  have reps (σ : Set Grid) (hσ : σ ∈ cubes) :
      ∃ τ : Set Grid, τ ⊆ box ∧ ∃ g : C × Z, (fun v => g • v) '' τ = σ := by
    obtain ⟨x,hx⟩ := hσ.1
    refine ⟨(fun y => y-x) '' σ, ?_, (1,fun k => Multiplicative.ofAdd (x k)), ?_⟩
    · rintro _ ⟨y,hy,rfl⟩ k
      change -1 ≤ y k - x k ∧ y k - x k ≤ 1
      constructor <;> linarith [hσ.2 x hx y hy k, hσ.2 y hy x hx k]
    · rw [Set.image_image]
      change (fun y => x + (y-x)) '' σ = σ
      simp
  have fin (σ : Set Grid) (hs : σ ∈ cubes) : σ.Finite := by
    obtain ⟨τ,hτ,g,rfl⟩ := reps σ hs
    exact (fb.subset hτ).image _
  have down : ∀ σ ∈ cubes, ∀ τ : Set Grid, τ ⊆ σ → τ.Nonempty → τ ∈ cubes :=
    fun _ h _ sub ne => ⟨ne,fun x hx y hy => h.2 x (sub hx) y (sub hy)⟩
  have sing (x : Grid) : ({x} : Set Grid) ∈ cubes := by
    refine ⟨Set.singleton_nonempty _,?_⟩
    simp
  rw [IsK]
  refine ⟨Grid,gridAction,cubes,⟨fun σ h => ⟨fin σ h,h.1⟩,down,sing,?_,?_,?_,?_⟩,
    contract cubeCuts fin down sing,?_⟩
  · intro g σ hs
    refine ⟨hs.1.image _,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ k
    change (g.2 k).toAdd + x k ≤ (g.2 k).toAdd + y k + 1
    linarith [hs.2 x hx y hy k]
  · intro g σ hs eq x hx
    funext k
    obtain ⟨l,hl,hmin⟩ := Set.exists_min_image σ (fun v => v k) (fin _ hs) hs.1
    obtain ⟨r,hr,hmax⟩ := Set.exists_max_image σ (fun v => v k) (fin _ hs) hs.1
    have step (v) (hv : v ∈ σ) : g • v ∈ σ := by
      rw [← eq]
      exact Set.mem_image_of_mem _ hv
    have h1 : l k ≤ (g.2 k).toAdd + l k := hmin _ (step l hl)
    have h2 : (g.2 k).toAdd + r k ≤ r k := hmax _ (step r hr)
    change (g.2 k).toAdd + x k = x k
    linarith
  · refine ⟨box.ncard,?_⟩
    intro σ hs
    obtain ⟨τ,hτ,g,rfl⟩ := reps σ hs
    exact (Set.ncard_image_le (fb.subset hτ)).trans (Set.ncard_le_ncard hτ fb)
  · refine ⟨fb.powerset.toFinset,?_⟩
    intro σ hs
    obtain ⟨τ,hτ,g,e⟩ := reps σ hs
    exact ⟨τ,fb.powerset.mem_toFinset.mpr hτ,g,e⟩
  · intro σ hs
    rw [IsK]
    obtain ⟨x,hx⟩ := hs.1
    apply Finite.of_injective (fun g : pstab (C × Z) Grid σ => g.val.1)
    intro g h e
    apply Subtype.ext
    refine Prod.ext e ?_
    funext k
    apply Multiplicative.toAdd.injective
    exact add_right_cancel
      (congrFun ((g.property x hx).trans (h.property x hx).symm) k :
        (g.val.2 k).toAdd + x k = (h.val.2 k).toAdd + x k)
end Cubes

section Pruning
variable {V α : Type} {S : Set (Set V)}

lemma prune (r : V) (a : V → List α) (inj : Function.Injective a) (hr : a r = [])
    (single : ∀ v, ({v} : Set V) ∈ S)
    (parent : ∀ v x l, a v = x :: l → ∃ w, a w = l ∧ ({w,v} : Set V) ∈ S)
    (edges : ∀ σ ∈ S, (∃ v, σ = {v}) ∨ ∃ v w x, σ = {v,w} ∧ a w = x :: a v) :
    Nonempty (Cuts V S) := by
  have drop (v : V) (k : ℕ) : ∃ w, a w = (a v).drop k := by
    induction k generalizing v with
    | zero => exact ⟨v,by simp⟩
    | succ k ih =>
      cases e : a v with
      | nil => exact ⟨r,by simp [hr]⟩
      | cons x l =>
        obtain ⟨w,hw,_⟩ := parent v x l e
        simpa [hw] using ih w
  choose f hf using fun v n => drop v ((a v).length - n)
  have stop (v : V) (n) (h : (a v).length ≤ n) : f v n = v :=
    inj (by rw [hf, Nat.sub_eq_zero_of_le h, List.drop_zero])
  have step (v : V) (n : ℕ) : ({f v n, f v (n+1)} : Set V) ∈ S := by
    by_cases h : (a v).length ≤ n
    · rw [stop v _ h, stop v _ (Nat.le.step h), Set.pair_eq_singleton]
      exact single _
    let k := (a v).length - (n+1)
    have hk : (a v).length - n = k + 1 := by unfold k; omega
    have ne : (a v).drop k ≠ [] := by
      intro he
      have hle := congrArg List.length he
      simp only [List.length_drop,List.length_nil] at hle
      unfold k at *
      omega
    obtain ⟨x,l,e⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨w,hw,hs⟩ := parent (f v (n+1)) x l ((hf _ _).trans e)
    have hw' : f v n = w := inj (by rw [hf, hk, ← List.tail_drop, e, List.tail_cons, hw])
    rwa [hw']
  refine ⟨⟨r,f,fun v => inj (by simp [hf,hr]),fun v => (a v).length,stop,?_⟩⟩
  intro σ hσ n
  rcases edges σ hσ with ⟨v,rfl⟩ | ⟨v,w,x,rfl,hx⟩
  · exact ⟨_,step v n,by simp⟩
  by_cases h : (a v).length ≤ n
  · have hw : (a w).length ≤ n+1 := by simp [hx,h]
    refine ⟨_,hσ,?_⟩
    rcases h.eq_or_lt with he | ht
    · have e : f w n = v := inj (by simp [hf,hx,he])
      simp [stop v n h,stop v (n+1) (Nat.le.step h),e,stop w (n+1) hw]
    · have hw' : (a w).length ≤ n := by simpa [hx] using ht
      simp [stop v n h,stop v (n+1) (Nat.le.step h),stop w n hw',stop w (n+1) hw]
  · have same (k : ℕ) (hk : k ≤ (a v).length) : f w k = f v k := by
      apply inj
      rw [hf, hf, hx, List.length_cons, show (a v).length + 1 - k =
        (a v).length - k + 1 by omega]
      simp
    exact ⟨_,step v n,by simp [same n (by omega),same (n+1) (by omega)]⟩
end Pruning

section Tree
variable {B : Type} [Group B] {H K : Subgroup B} (φ : H ≃* K)

abbrev Vertex := Extn φ ⧸ (of : B →* Extn φ).range
def node (g : Extn φ) : Vertex φ := QuotientGroup.mk g
def branch (g : Extn φ) : Set (Vertex φ) := {node φ g, node φ (g*t⁻¹)}
def tree : Set (Set (Vertex φ)) := {σ | ∃ g, σ = {node φ g} ∨ σ = branch φ g}

lemma leaf (x : Vertex φ) : ({x} : Set (Vertex φ)) ∈ tree φ := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g,.inl rfl⟩

lemma move (g h : Extn φ) : g • node φ h = node φ (g*h) := rfl

lemma move_branch (g h : Extn φ) : (fun x => g • x) '' branch φ h = branch φ (g*h) := by
  rw [branch, Set.image_pair]
  simp only [move]
  rw [branch, mul_assoc]

variable (d : TransversalPair B H K)

-- Inverting a coset representative turns right multiplication by a base
-- element into a change of head. The remaining list records the vertex.
def addr (v : Vertex φ) := (equiv φ d v.out⁻¹).toList

lemma read_node (g : Extn φ) : addr φ d (node φ g) = (equiv φ d g⁻¹).toList := by
  obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul (of : B →* Extn φ).range g
  obtain ⟨c,hc⟩ := b.property
  change ((QuotientGroup.mk g : Vertex φ).out⁻¹ • (empty : NormalWord d)).toList =
    (g⁻¹ • (empty : NormalWord d)).toList
  rw [hb, ← hc, mul_inv_rev, ← map_inv, mul_smul, of_smul_eq_smul, group_smul_toList]

lemma uniq : Function.Injective (addr φ d) := by
  intro v w h
  let x := equiv φ d v.out⁻¹
  let y := equiv φ d w.out⁻¹
  have ex : of x.head * value φ x.toList = v.out⁻¹ := (equiv φ d).symm_apply_apply _
  have ey : of y.head * value φ y.toList = w.out⁻¹ := (equiv φ d).symm_apply_apply _
  change x.toList = y.toList at h
  rw [h] at ex
  have e : node φ v.out = node φ w.out := by
    apply QuotientGroup.eq.mpr
    refine ⟨x.head * y.head⁻¹,?_⟩
    have ew := congrArg Inv.inv ey
    rw [inv_inv] at ew
    rw [← ex, ← ew, map_mul, map_inv]
    group
  exact (QuotientGroup.out_eq' v).symm.trans (e.trans (QuotientGroup.out_eq' w))

lemma next_letter (w : NormalWord d) (u : ℤˣ) (h : ¬ Cancels u w) :
    ∃ b, (unitsSMul φ u w).toList = (u,b) :: w.toList := by
  rw [unitsSMul, dif_neg h]
  refine ⟨(unitsSMulGroup φ d u w.head).2.val, ?_⟩
  simp only [cons_toList, group_smul_toList, group_smul_head, inv_mul_cancel_right]

lemma direction (g : Extn φ) :
    (∃ b, addr φ d (node φ (g*t⁻¹)) = (1,b) :: addr φ d (node φ g)) ∨
    (∃ b, addr φ d (node φ g) = (-1,b) :: addr φ d (node φ (g*t⁻¹))) := by
  rw [read_node, read_node, mul_inv_rev, inv_inv]
  let w := equiv φ d g⁻¹
  have e : equiv φ d (t*g⁻¹) = unitsSMul φ 1 w := by
    change ((t : Extn φ) * g⁻¹) • (empty : NormalWord d) = _
    rw [mul_smul,t_smul_eq_unitsSMul]; rfl
  rw [e]
  by_cases h : Cancels 1 w
  · right
    have hc : ¬ Cancels (-1) (unitsSMul φ 1 w) := fun hh =>
      (unitsSMul_cancels_iff φ 1 w).mp hh h
    simpa only [unitsSMul_neg] using next_letter φ d _ _ hc
  · exact .inl (next_letter φ d _ _ h)

lemma distinct (g : Extn φ) : node φ g ≠ node φ (g*t⁻¹) := by
  obtain ⟨d⟩ := TransversalPair.nonempty B H K
  intro h
  rcases direction φ d g with ⟨b,e⟩ | ⟨b,e⟩ <;>
    rw [h] at e <;> simpa using congrArg List.length e

lemma no_swap (g h : Extn φ) (e : node φ h = node φ (g*t⁻¹))
    (f : node φ (h*t⁻¹) = node φ g) : False := by
  obtain ⟨d⟩ := TransversalPair.nonempty B H K
  have hh := direction φ d h
  rw [e, f] at hh
  rcases direction φ d g with ⟨b,hb⟩ | ⟨b,hb⟩ <;>
    rcases hh with ⟨a,ha⟩ | ⟨a,ha⟩ <;> rw [hb] at ha <;>
    first
    | exact (by decide : (1 : ℤˣ) ≠ -1) (congrArg Prod.fst (List.cons.inj ha).1)
    | exact (by decide : (-1 : ℤˣ) ≠ 1) (congrArg Prod.fst (List.cons.inj ha).1)
    | have hl := congrArg List.length ha
      simp at hl
      omega

lemma pred_node (v : Vertex φ) (x : ℤˣ × B) (l) (e : addr φ d v = x :: l) :
    ∃ w, addr φ d w = l ∧ ({w,v} : Set (Vertex φ)) ∈ tree φ := by
  suffices ∀ y : NormalWord d, y.toList = x :: l →
      ∃ w, addr φ d w = l ∧ ({w,node φ (y.prod φ)⁻¹} : Set (Vertex φ)) ∈ tree φ by
    have h := this (equiv φ d v.out⁻¹) e
    have he : (equiv φ d v.out⁻¹).prod φ = v.out⁻¹ := (equiv φ d).symm_apply_apply _
    rw [he, inv_inv, show node φ v.out = v from QuotientGroup.out_eq' v] at h
    exact h
  intro y
  induction y using consRecOn with
  | ofGroup => simp
  | cons b u w h1 h2 _ =>
    intro hy
    have el : w.toList = l := (List.cons.inj hy).2
    let g := (w.prod φ)⁻¹
    refine ⟨node φ g,?_,?_⟩
    · rw [read_node, show g⁻¹ = w.prod φ from inv_inv _]
      exact (congrArg (fun z : NormalWord d => z.toList)
        ((equiv φ d).apply_symm_apply w)).trans el
    · rw [prod_cons, mul_inv_rev, mul_inv_rev]
      have er (a : Extn φ) : node φ (a * (of b)⁻¹) = node φ a := by
        symm
        exact QuotientGroup.eq.mpr ⟨b⁻¹,by rw [map_inv, inv_mul_cancel_left]⟩
      rw [er]
      rcases Int.units_eq_one_or u with rfl | rfl
      · refine ⟨g,.inr ?_⟩
        simp [branch,g]
      · refine ⟨g*t,.inr ?_⟩
        simp [branch,g,Set.pair_comm]

lemma tree_cuts : Nonempty (Cuts (Vertex φ) (tree φ)) := by
  obtain ⟨d⟩ := TransversalPair.nonempty B H K
  refine prune (node φ 1) (addr φ d) (uniq φ d) ?_ (leaf φ) (pred_node φ d) ?_
  · rw [read_node,inv_one]
    change ((1 : Extn φ) • (empty : NormalWord d)).toList = []
    rw [one_smul]; rfl
  · rintro σ ⟨g,rfl | rfl⟩
    · exact .inl ⟨_,rfl⟩
    · right
      rcases direction φ d g with ⟨a,e⟩ | ⟨a,e⟩
      · exact ⟨_,_,_,rfl,e⟩
      · exact ⟨_,_,_,Set.pair_comm _ _,e⟩

lemma tree_complex : IsGComplex (Extn φ) (Vertex φ) (tree φ) := by
  refine ⟨?_,?_,leaf φ,?_,?_,⟨2,?_⟩,?_⟩
  · rintro σ ⟨g,rfl | rfl⟩ <;> simp [branch]
  · rintro σ ⟨g,rfl | rfl⟩ τ h ne
    · exact ⟨g,.inl (Set.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨ne,fun _ hx => h hx⟩)⟩
    · rcases ne.subset_pair_iff_eq.mp h with rfl | rfl | rfl
      · exact leaf φ _
      · exact leaf φ _
      · exact ⟨g,.inr rfl⟩
  · rintro h σ ⟨g,rfl | rfl⟩
    · exact ⟨h*g,.inl (by simp [move])⟩
    · exact ⟨h*g,.inr (move_branch φ h g)⟩
  · rintro h σ ⟨g,rfl | rfl⟩ he
    · simpa using he
    · have fix (x) (hx : x ∈ branch φ g) : h • x ∈ branch φ g := by
        rw [← he]
        exact Set.mem_image_of_mem _ hx
      have ha : h • node φ g = node φ g ∨ h • node φ g = node φ (g*t⁻¹) :=
        fix _ (Set.mem_insert _ _)
      have hb : h • node φ (g*t⁻¹) = node φ g ∨ h • node φ (g*t⁻¹) = node φ (g*t⁻¹) :=
        fix _ (by simp [branch])
      have hn : h • node φ g ≠ h • node φ (g*t⁻¹) :=
        fun hw => distinct φ g (MulAction.injective h hw)
      rcases ha with a | a <;> rcases hb with b | b
      · exact (hn (a.trans b.symm)).elim
      · simp [branch,a,b]
      · rw [move, ← mul_assoc] at b
        exact (no_swap φ g (h*g) a b).elim
      · exact (hn (a.trans b.symm)).elim
  · rintro σ ⟨g,rfl | rfl⟩
    · simp
    · exact (Set.ncard_pair (distinct φ g)).le
  · refine ⟨{{node φ 1},branch φ 1},?_⟩
    rintro σ ⟨g,rfl | rfl⟩
    · exact ⟨_,Finset.mem_insert_self _ _,g,by simp [move]⟩
    · exact ⟨branch φ 1,by simp,g,by rw [move_branch,mul_one]⟩

lemma fixes (g h : Extn φ) :
    h • node φ g = node φ g ↔ ∃ b : B, g * of b * g⁻¹ = h := by
  rw [move, eq_comm]
  change (QuotientGroup.mk g : Vertex φ) = QuotientGroup.mk (h*g) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,by rw [hb]; group⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,by group⟩

lemma fixes_both (g h : Extn φ) :
    h ∈ pstab (Extn φ) (Vertex φ) (branch φ g) ↔
      ∃ b : H, g * of (b : B) * g⁻¹ = h := by
  change (∀ x ∈ ({node φ g,node φ (g*t⁻¹)} : Set (Vertex φ)), h • x = x) ↔ _
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, fixes]
  constructor
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
    have e : of b * (t : Extn φ)⁻¹ = t⁻¹ * of c := by
      calc
        _ = g⁻¹ * (g * of b * g⁻¹) * (g*t⁻¹) := by group
        _ = _ := by rw [hb,← hc]; group
    let w : ReducedWord B H K := ⟨1,[(-1,c)],by simp⟩
    let y : ReducedWord B H K := ⟨b,[(-1,1)],by simp⟩
    have p : w.prod φ = y.prod φ := by simpa [w,y,ReducedWord.prod] using e.symm
    have hh := (ReducedWord.map_fst_eq_and_of_prod_eq φ p).2 (-1) (by simp [w])
    exact ⟨⟨b,by simpa [w,y] using hh⟩,hb⟩
  · rintro ⟨b,rfl⟩
    refine ⟨⟨b,rfl⟩,⟨φ b,?_⟩⟩
    rw [equiv_eq_conj (φ := φ) b]
    group

lemma stabilizers (hB : IsK 1 B) (hH : IsK 1 H) (σ : Set (Vertex φ)) (hs : σ ∈ tree φ) :
    IsK 1 (pstab (Extn φ) (Vertex φ) σ) := by
  rcases hs with ⟨g,rfl | rfl⟩
  · let f := (MulAut.conj g).toMonoidHom.comp (of : B →* Extn φ)
    have hf : Function.Injective f :=
      (MulAut.conj g).injective.comp (of_injective (φ := φ))
    have he : pstab (Extn φ) (Vertex φ) {node φ g} = f.range := by
      ext h
      change (∀ x ∈ ({node φ g} : Set (Vertex φ)), h • x = x) ↔ ∃ b, f b = h
      simp only [Set.mem_singleton_iff, forall_eq, fixes]
      rfl
    rw [he]
    exact transport (MonoidHom.ofInjective hf) hB
  · let f := (MulAut.conj g).toMonoidHom.comp ((of : B →* Extn φ).comp H.subtype)
    have hf : Function.Injective f :=
      (MulAut.conj g).injective.comp ((of_injective (φ := φ)).comp Subtype.val_injective)
    have he : pstab (Extn φ) (Vertex φ) (branch φ g) = f.range := by
      ext h
      exact fixes_both φ g h
    rw [he]
    exact transport (MonoidHom.ofInjective hf) hH

lemma hnnK (hB : IsK 1 B) (hH : IsK 1 H) : IsK 2 (Extn φ) := by
  rw [IsK]
  obtain ⟨c⟩ := tree_cuts φ
  have h := tree_complex φ
  exact ⟨Vertex φ,inferInstance,tree φ,h,
    contract c (fun σ hs => (h.1 σ hs).1) h.2.1 h.2.2.1,stabilizers φ hB hH⟩
end Tree

section Glue
variable {A D : Type} [Group A] [Group D]

abbrev glue {X : Type} [Group X] {a b : X →* A}
    (ha : Function.Injective a) (hb : Function.Injective b) :=
  (MonoidHom.ofInjective ha).symm.trans (MonoidHom.ofInjective hb)

lemma relation {X : Type} [Group X] {a b : X →* A}
    (ha : Function.Injective a) (hb : Function.Injective b) (x : X) :
    (t : Extn (glue ha hb)) * of (a x) = of (b x) * t := by
  have h := t_mul_of (φ := glue ha hb) (MonoidHom.ofInjective ha x)
  simpa only [glue,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,
    MonoidHom.ofInjective_apply] using h

lemma solve (e : C →* D) (i : A →* D) (a b : Z →* A)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hD : IsK 1 D) (he : Function.Injective e) (hi : Function.Injective i)
    (tf : ∀ w : A, IsOfFinOrder w → w = 1)
    (comm : ∀ w u, i w * e u = e u * i w)
    (cover : ∀ d : D, (∀ u, d * e u = e u * d) → ∃ u w, d = e u * i w) :
    let W := Extn (glue ha hb)
    (∀ w : W, IsOfFinOrder w → w = 1) ∧
    ∃ (G : Type) (_ : Group G) (f : C →* G) (j : W →* G),
      IsK 2 G ∧ Function.Injective j ∧ (∀ w u, j w * f u = f u * j w) ∧
      (∀ g : G, (∀ u, g * f u = f u * g) → ∃ u w, g = f u * j w) := by
  let p := edgeMap e i comm a
  let q := edgeMap e i comm b
  have hin := pair_inj e i comm he hi tf
  have emb (m : Z →* A) (hm : Function.Injective m) :
      Function.Injective (edgeMap e i comm m) := by
    intro x y h
    have h' : (x.1,m x.2) = (y.1,m y.2) := hin h
    have h1 : x.1 = y.1 := congrArg (Prod.fst : C × A → C) h'
    have h2 : m x.2 = m y.2 := congrArg (Prod.snd : C × A → A) h'
    exact Prod.ext h1 (hm h2)
  have hp : Function.Injective p := emb a ha
  have hq : Function.Injective q := emb b hb
  let ψ := glue hp hq
  let φ := glue ha hb
  have rel (u : C) (x : Z) : (t : Extn ψ) * of (e u * i (a x)) =
      of (e u * i (b x)) * t := relation hp hq (u,x)
  have ct (u : C) : (t : Extn ψ) * of (e u) = of (e u) * t := by
    simpa using rel u 1
  have hr (x : a.range) :
      (t : Extn ψ) * (of.comp i) x.val = (of.comp i) (φ x).val * t := by
    obtain ⟨y,rfl⟩ := (MonoidHom.ofInjective ha).surjective x
    simpa only [MonoidHom.comp_apply,φ,glue,MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply,MonoidHom.ofInjective_apply,map_one,one_mul] using rel 1 y
  let j : Extn φ →* Extn ψ := lift (of.comp i) t hr
  have jo (x : A) : j (of x) = of (i x) := lift_of _ _ hr x
  have jt : j t = t := lift_t _ _ hr
  have rigid (v : ℤˣ) (d : D) (h : d⁻¹ * (e z * d) ∈ toSubgroup p.range q.range v) :
      d * e z = e z * d := by
    rcases Int.units_eq_one_or v with rfl | rfl
    · exact involution hin tf a d h
    · exact involution hin tf b d h
  exact ⟨torsion φ tf, Extn ψ, inferInstance, of.comp e, j,
    hnnK ψ hD (transport (MonoidHom.ofInjective hp) lattice),
    faithful i hi (intersect hin a) (intersect hin b) j jo jt,
    central ψ e i comm cover rigid j jo jt ct⟩
end Glue
end HThree
end

theorem OMA.solution : OMA.R_mo_132037_c2_R1.H3 := by
  intro D A _ _ e i a b ha hb hD he hi tf comm cover
  exact HThree.solve e i a b ha hb hD he hi tf comm cover
