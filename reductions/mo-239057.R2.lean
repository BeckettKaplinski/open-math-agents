import OMAStatements.S_mo_239057

/-!
# Element orders from the block complexity of simple paths

Source: https://mathoverflow.net/questions/239057
Credit: @winsid96

Fix a finite alphabet S containing the identity. On a simple path
of M*n+n edges, look at the consecutive n-letter blocks of edge
labels. If there are at most n different blocks, some element of S^n
has no return to the identity among its first M positive powers.

Indeed the finite Morse–Hedlund argument below uses precisely the
same starting positions at each block length, including length zero.
A plateau in the counts gives a deterministic next letter. Two of
the first n+1 blocks agree, forcing a repeated segment. If it starts
at i and ends at j ≤ n, repeating it m times reaches position
i+m*(j-i) ≤ m*j ≤ M*n for 1 ≤ m ≤ M. A return would violate simplicity.

There is a converse bound for torsion groups. Write P(n) for the
largest order in S^n. If P(n) > K * P(floor(n/2)), pathFromJump
gives a simple path of K edges with periodic labels of period at most
n. Choose a shortest word witnessing the jump. A collision in fewer
than one period shortens a cyclic shift. For a later collision, round
the separation to the nearest multiple of the period. The error is at
most half a period, so a power of a conjugate or its inverse is in
the half ball. This contradicts the choice of the word.

H1 asks for an exponential bound on orders along a subsequence of
radii. H2 asks for one low-complexity path whenever the corresponding
ball is still growing. The path need not be geodesic, start at the
identity or describe any of the other vertices. H2 needs no torsion
assumption. With an infinite-order letter, constantLetters supplies
the path at every positive scale. Both general estimates remain open.
-/

namespace OMA.R_mo_239057_R2

open scoped Classical Pointwise

section

/-- A finite sample of at most n different n-blocks has a deterministic
extension rule at some shorter length. All lengths use the same starts. -/
lemma blockRule {α : Type} (a : ℕ → α) (n T : ℕ)
    (h : ((Finset.range (T+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n) :
    ∃ r < n, ∀ i ≤ T, ∀ j ≤ T,
      (∀ u < r, a (i+u) = a (j+u)) → a (i+r) = a (j+r) := by
  let B := fun k => (Finset.range (T+1)).image (fun i (j : Fin k) => a (i+j.val))
  have plateau : ∃ r < n, (B (r+1)).card ≤ (B r).card := by
    by_contra! grows
    have lower : ∀ k ≤ n, k+1 ≤ (B k).card := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
          (show 0 < T+1 by omega))⟩
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (grows k hk))
    exact (Nat.not_succ_le_self n) ((lower n le_rfl).trans h)
  obtain ⟨r, hr, flat⟩ := plateau
  let cut : (Fin (r+1) → α) → (Fin r → α) := fun w j => w j.castSucc
  have projection : (B (r+1)).image cut = B r := by
    unfold B
    rw [Finset.image_image]
    rfl
  have inj : Set.InjOn cut (B (r+1)) := by
    apply Finset.card_image_iff.mp
    exact le_antisymm Finset.card_image_le (by rw [projection]; exact flat)
  refine ⟨r, hr, ?_⟩
  intro i hi j hj short
  have mem : ∀ x ≤ T, (fun u : Fin (r+1) => a (x+u.val)) ∈ B (r+1) :=
    fun x hx => Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : x < T+1))
  have eq := inj (mem i hi) (mem j hj) (funext fun u => short u.val u.isLt)
  exact congrFun eq ⟨r, by omega⟩

end

section

/-- A finite Morse–Hedlund bound. The periodic part begins by time n
and lasts at least through the final sampled starting position T. -/
lemma finiteRepeat {α : Type} (a : ℕ → α) (n T : ℕ) (hn : n ≤ T)
    (h : ((Finset.range (T+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ ∀ t : ℕ, j+t ≤ T → a (i+t) = a (j+t) := by
  let b := fun i (j : Fin n) => a (i+j.val)
  have hc : ((Finset.range (n+1)).image b).card < (Finset.range (n+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((Finset.card_le_card
      (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hn)))).trans h)
  obtain ⟨x, hx, y, hy, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt hc
  rw [Finset.mem_range] at hx hy
  obtain ⟨i,j,ij,jn,same⟩ : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ b i = b j := by
    rcases lt_or_gt_of_ne ne with hl | hl
    · exact ⟨x,y,hl,by omega,eq⟩
    · exact ⟨y,x,hl,by omega,eq.symm⟩
  obtain ⟨r, hr, rule⟩ := blockRule a n T h
  refine ⟨i, j, ij, jn, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases small : t < r
    · exact congrFun same ⟨t, by omega⟩
    have tail : ∀ u < r, a (i+(t-r)+u) = a (j+(t-r)+u) := by
      intro u hu
      rw [Nat.add_assoc, Nat.add_assoc j]
      exact ih (t-r+u) (by omega) (by omega)
    have ext := rule (i+(t-r)) (by omega) (j+(t-r)) (by omega) tail
    rwa [show i+(t-r)+r = i+t by omega, show j+(t-r)+r = j+t by omega] at ext

end

section

variable {G : Type} [Group G]

lemma walkMem (S : Finset G) (unit : 1 ∈ S) (p a : ℕ → G) (i k n : ℕ)
    (step : ∀ t < k, p (t+1) = p t * a t ∧ a t ∈ S)
    (hi : i ≤ k) (hn : k ≤ i+n) : (p i)⁻¹ * p k ∈ S ^ n := by
  induction n generalizing k with
  | zero =>
    have eq : k = i := by omega
    rw [eq, inv_mul_cancel, pow_zero]
    exact Finset.one_mem_one
  | succ n ih =>
    rw [pow_succ]
    by_cases short : k ≤ i+n
    · simpa only [mul_one] using Finset.mul_mem_mul (ih k step hi short) unit
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨next, mem⟩ := step b (by omega)
    rw [next, ← mul_assoc]
    exact Finset.mul_mem_mul (ih b (fun t ht => step t (by omega)) (by omega) (by omega)) mem

/-- Translating equal strings of edge labels takes the starting
vertex to the starting vertex and the terminal vertex to the terminal vertex. -/
lemma copyPath (p a : ℕ → G) (i j k t : ℕ) (ij : i ≤ j) (bound : j+t ≤ k)
    (step : ∀ u < k, p (u+1) = p u * a u)
    (labels : ∀ u < t, a (i+u) = a (j+u)) :
    p (j+t) = p j * ((p i)⁻¹ * p (i+t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, step _ (by omega), step (i+t) (by omega),
      ih (by omega) (fun u hu => labels u (by omega)), labels t (by omega)]
    simp only [mul_assoc]

lemma periodicWalk (p a : ℕ → G) (i d k T : ℕ) (tk : T ≤ k)
    (step : ∀ u < k, p (u+1) = p u * a u)
    (labels : ∀ u, i+d+u ≤ T → a (i+u) = a (i+d+u)) (m : ℕ)
    (bound : i+m*d ≤ T) : p (i+m*d) = p i * ((p i)⁻¹ * p (i+d)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at bound ⊢
    rw [show i+(m*d+d) = i+d+m*d by omega,
      copyPath p a i (i+d) k (m*d) (by omega) (by omega) step
        (fun u hu => labels u (by omega)), ih (by omega), inv_mul_cancel_left,
      pow_succ', ← mul_assoc, mul_inv_cancel_left]

end

section

variable {G : Type} [Group G]

/-- A simple path of n(M+1) edges with at most n different blocks of
length n forces a product of at most n letters of order exceeding M,
or of infinite order. -/
lemma largeOrder (S : Finset G) (unit : 1 ∈ S) (p a : ℕ → G) (k n M : ℕ)
    (step : ∀ t < k, p (t+1) = p t * a t ∧ a t ∈ S)
    (simple : ∀ i j : ℕ, i < j → j ≤ k → p i ≠ p j)
    (pos : 1 ≤ M) (long : M*n+n ≤ k)
    (few : ((Finset.range (M*n+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n) :
    ∃ w ∈ S ^ n, ∀ m : ℕ, 0 < m → m ≤ M → w ^ m ≠ 1 := by
  obtain ⟨i,j,ij,jn,pattern⟩ := finiteRepeat a n (M*n) (Nat.le_mul_of_pos_left _ pos) few
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij.le
  have hstep := fun t ht => (step t ht).1
  have initial : ∀ t < i+d, p (t+1) = p t * a t ∧ a t ∈ S :=
    fun t ht => step t (by omega)
  refine ⟨(p i)⁻¹ * p (i+d), walkMem S unit p a i (i+d) n initial ij.le (by omega), ?_⟩
  intro m hm ub ord
  have bound : i+m*d ≤ M*n := by
    have h := Nat.mul_le_mul ub jn
    rw [Nat.mul_add] at h
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left i hm) _).trans h
  have eq := periodicWalk p a i d k (M*n) (by omega) hstep pattern m bound
  rw [ord, mul_one] at eq
  have travel : 0 < m*d := Nat.mul_pos hm (by omega)
  exact simple i (i+m*d) (by omega) (by omega) eq.symm

end

section

variable {G : Type} [Group G]

/-- A single equality of consecutive balls suffices. -/
lemma finiteOfPlateau (S : Finset G) (unit : 1 ∈ S)
    (gen : ∀ x : G, ∃ m : ℕ, x ∈ S ^ m)
    (k : ℕ) (stop : S ^ k = S ^ (k+1)) : Finite G := by
  have stable : ∀ m : ℕ, S ^ (k+m) = S ^ k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, ← stop]
  have cover : ∀ x : G, x ∈ S ^ k := by
    intro x
    obtain ⟨m, hm⟩ := gen x
    exact (stable m) ▸ (Finset.pow_subset_pow_right unit (by omega : m ≤ k+m) hm)
  exact Finite.of_injective (fun x : G => (⟨x, cover x⟩ : ↥(S ^ k)))
    (fun _ _ h => congrArg Subtype.val h)

/-- A power sequence without returns up to the tested length gives the
one-block case, including every scale for an element of infinite order. -/
lemma constantLetters (S : Finset G) (g : G) (mem : g ∈ S) (M n : ℕ) (hn : 1 ≤ n)
    (noRet : ∀ d : ℕ, 0 < d → d ≤ M*n+n → g ^ d ≠ 1) :
    ∃ p a : ℕ → G,
      (∀ t < M*n+n, p (t+1) = p t * a t ∧ a t ∈ S) ∧
      (∀ i j : ℕ, i < j → j ≤ M*n+n → p i ≠ p j) ∧
      ((Finset.range (M*n+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n := by
  refine ⟨fun i => g ^ i, fun _ => g, fun i _ => ⟨pow_succ _ _, mem⟩, ?_, ?_⟩
  · intro i j ij hj eq
    apply noRet (j-i) (by omega) (by omega)
    apply mul_left_cancel (a := g ^ i)
    rw [← pow_add, Nat.add_sub_of_le ij.le, mul_one]
    exact eq.symm
  · have sub : ((Finset.range (M*n+1)).image (fun _ _ => g)) ⊆
        ({fun _ : Fin n => g} : Finset (Fin n → G)) := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_singleton_self _
    exact (Finset.card_le_card sub).trans (by rw [Finset.card_singleton]; exact hn)

end

section

variable {G : Type} [Group G]

lemma pathOfMem (S : Finset G) (d : ℕ) (w : G) (hw : w ∈ S ^ d) :
    ∃ q : ℕ → G, q 0 = 1 ∧ q d = w ∧ ∀ i < d, (q i)⁻¹ * q (i+1) ∈ S := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hw
    exact ⟨fun _ => 1, rfl, hw.symm, fun i hi => by omega⟩
  | succ d ih =>
    rw [pow_succ] at hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hw
    obtain ⟨q, start, last, steps⟩ := ih y hy
    refine ⟨fun i => if i ≤ d then q i else y*z, by simp [start], by simp, ?_⟩
    intro i hi
    by_cases small : i < d
    · simp only [if_pos small.le, if_pos (show i+1 ≤ d by omega)]
      exact steps i small
    have eq : i = d := by omega
    subst i
    simp only [if_pos le_rfl, if_neg (show ¬d+1 ≤ d by omega), last, inv_mul_cancel_left]
    exact hz

lemma repeatProduct (S : Finset G) (d : ℕ) (hd : 0 < d) (w : G) (hw : w ∈ S ^ d) :
    ∃ p a : ℕ → G, p 0 = 1 ∧ p d = w ∧ (∀ t, p (t+1) = p t * a t ∧ a t ∈ S) ∧
      (∀ t, a (t+d) = a t) ∧ ∀ t, a t = a (t % d) := by
  obtain ⟨q, start, last, steps⟩ := pathOfMem S d w hw
  let a := fun t => (q (t%d))⁻¹ * q (t%d+1)
  let p := fun t : ℕ => Nat.rec (motive := fun _ => G) 1 (fun i x => x * a i) t
  have first : ∀ t ≤ d, p t = q t := by
    intro t
    induction t with
    | zero => exact fun _ => start.symm
    | succ t ih =>
      intro ht
      change p t * ((q (t%d))⁻¹ * q (t%d+1)) = q (t+1)
      rw [Nat.mod_eq_of_lt ht, ih (by omega), mul_inv_cancel_left]
  exact ⟨p, a, rfl, (first d le_rfl).trans last, fun t => ⟨rfl, steps _ (Nat.mod_lt t hd)⟩,
    fun t => by simp [a], fun t => by simp [a]⟩

lemma nearestPeriod (d l : ℕ) (hd : 0 < d) (hl : d ≤ l) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ l ∧ m*d ≤ l+d/2 ∧ l ≤ m*d+d/2 := by
  have q : 1 ≤ l/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have eq := Nat.mod_add_div l d
  rw [Nat.mul_comm] at eq
  have r := Nat.mod_lt l hd
  have hle := Nat.le_mul_of_pos_right (l/d) hd
  by_cases closer : l%d ≤ d/2
  · exact ⟨l/d, q, by omega, by omega, by omega⟩
  · refine ⟨l/d+1, by omega, by omega, ?_, ?_⟩ <;> rw [Nat.succ_mul] <;> omega

end

section

variable {G : Type} [Group G]

/-- Repeat a shortest word avoiding returns through K*B powers.
A collision within K edges would give a nontrivial short return
in a ball of half the radius, or shorten a cyclic shift. -/
lemma simpleFromJump (S : Finset G) (unit : 1 ∈ S) (p a : ℕ → G)
    (d K B : ℕ) (hd : 0 < d) (start : p 0 = 1)
    (step : ∀ t, p (t+1) = p t * a t ∧ a t ∈ S)
    (cyc : ∀ t, a (t+d) = a t)
    (big : ∀ m : ℕ, 0 < m → m ≤ K*B → (p d)^m ≠ 1)
    (short : ∀ c < d, ∀ y ∈ S ^ c, ∃ m : ℕ, 0 < m ∧ m ≤ K*B ∧ y^m = 1)
    (half : ∀ y ∈ S ^ (d/2), ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ y^m = 1) :
    ∀ i j : ℕ, i < j → j ≤ K → p i ≠ p j := by
  intro i j ij jk collision
  let u := (p i)⁻¹ * p (i+d)
  have base : p d * p i = p i * u := by
    have eq := copyPath p a 0 d (d+i) i (by omega) le_rfl (fun t _ => (step t).1)
      (fun t _ => by rw [zero_add, Nat.add_comm d, cyc])
    rw [zero_add, start, inv_one, one_mul] at eq
    unfold u
    rw [mul_inv_cancel_left, Nat.add_comm i, eq]
  have bigU : ∀ m : ℕ, 0 < m → m ≤ K*B → u^m ≠ 1 := by
    intro m hm ub h
    have commute : ∀ r : ℕ, (p d)^r * p i = p i * u^r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, mul_assoc, base, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    apply big m hm ub
    apply mul_right_cancel (b := p i)
    rw [commute, h, mul_one, one_mul]
  by_cases inside : j-i < d
  · have mem : u ∈ S ^ (i+d-j) := by
      unfold u
      rw [collision]
      exact walkMem S unit p a j (i+d) _ (fun t _ => step t) (by omega) (by omega)
    obtain ⟨m, hm, ub, eq⟩ := short _ (by omega : i+d-j < d) _ mem
    exact bigU m hm ub eq
  obtain ⟨m, hm, ml, hi, lo⟩ := nearestPeriod d (j-i) hd (by omega)
  have pos : p (i+m*d) = p i * u^m :=
    periodicWalk p a i d (i+m*d) (i+m*d) le_rfl (fun t _ => (step t).1)
      (fun t _ => by rw [show i+d+t = i+t+d by omega, cyc]) m le_rfl
  have alt : u^m ∈ S ^ (d/2) ∨ (u^m)⁻¹ ∈ S ^ (d/2) := by
    rcases le_total j (i+m*d) with le | le
    · have mem := walkMem S unit p a j (i+m*d) (d/2) (fun t _ => step t) le (by omega)
      rw [pos, ← collision, inv_mul_cancel_left] at mem
      exact Or.inl mem
    · have mem := walkMem S unit p a (i+m*d) j (d/2) (fun t _ => step t) le (by omega)
      rw [pos, ← collision, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] at mem
      exact Or.inr mem
  have avoid : ∀ b : ℕ, 0 < b → b ≤ B → (u^m)^b ≠ 1 := by
    intro b hb le
    rw [← pow_mul]
    exact bigU _ (Nat.mul_pos hm hb) (Nat.mul_le_mul (by omega) le)
  rcases alt with mem | mem
  · obtain ⟨b, hb, le, eq⟩ := half _ mem
    exact avoid b hb le eq
  · obtain ⟨b, hb, le, eq⟩ := half _ mem
    rw [inv_pow, inv_eq_one] at eq
    exact avoid b hb le eq

end

section

/-- A large jump in orders suffices for the path test. If orders are
at most B in the half ball and an element in the full ball has no
return through K*B, a periodic sequence of at most n letters gives a
simple path of K steps. This works without assuming the whole group torsion. -/
lemma pathFromJump {G : Type} [Group G] (S : Finset G) (unit : 1 ∈ S)
    (n K B : ℕ) (pos : 0 < K*B)
    (half : ∀ y ∈ S ^ (n/2), ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ y^m = 1)
    (full : ∃ y ∈ S ^ n, ∀ m : ℕ, 0 < m → m ≤ K*B → y^m ≠ 1) :
    ∃ p a : ℕ → G,
      (∀ t < K, p (t+1) = p t * a t ∧ a t ∈ S) ∧
      (∀ i j : ℕ, i < j → j ≤ K → p i ≠ p j) ∧
      ∀ L : ℕ, ((Finset.range L).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n := by
  let P : ℕ → Prop := fun d => ∃ y ∈ S ^ d, ∀ m : ℕ, 0 < m → m ≤ K*B → y^m ≠ 1
  have ex : ∃ d, P d := ⟨n, full⟩
  let d := Nat.find ex
  have dn : d ≤ n := Nat.find_min' ex full
  obtain ⟨w, hw, big⟩ := (show P d from Nat.find_spec ex)
  have hd : 0 < d := by
    by_contra! bad
    rw [show d = 0 by omega, pow_zero, Finset.mem_one] at hw
    exact big 1 (by omega) pos (by rw [hw, one_pow])
  have minimal : ∀ c < d, ∀ y ∈ S ^ c, ∃ m : ℕ, 0 < m ∧ m ≤ K*B ∧ y^m = 1 := by
    intro c hc y hy
    by_contra! h
    exact Nat.find_min ex hc ⟨y, hy, h⟩
  obtain ⟨p, a, start, last, step, cyc, mods⟩ := repeatProduct S d hd w hw
  rw [← last] at big
  have simple := simpleFromJump S unit p a d K B hd start step cyc big minimal
    (fun y mem => half y (Finset.pow_subset_pow_right unit (by omega : d/2 ≤ n/2) mem))
  refine ⟨p, a, fun t _ => step t, simple, ?_⟩
  intro L
  let f := fun i (j : Fin n) => a (i+j.val)
  have sub : (Finset.range L).image f ⊆ (Finset.range d).image f := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨i%d, Finset.mem_range.mpr (Nat.mod_lt i hd), ?_⟩
    funext j
    unfold f
    exact (mods _).trans (by rw [Nat.mod_add_mod]; exact (mods _).symm)
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by rwa [Finset.card_range]))

end

open OMA.S_mo_239057

/-- An occasional exponential bound, with a base depending on the alphabet. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], IsMulTorsion G →
    Group.IsFinitelyPresented G → TypeFPInfinity G →
    ∀ S : Finset G, 1 ∈ S → ∃ b : ℕ, 2 ≤ b ∧ ∀ N : ℕ, ∃ n ≥ N,
      ∀ w ∈ S ^ n, ∃ m : ℕ, 0 < m ∧ m ≤ b^n ∧ w ^ m = 1

/-- A path test on a finite ball. Only one path is needed at each scale. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → TypeFPInfinity G →
    ∃ S : Finset G, 1 ∈ S ∧ (∀ x : G, ∃ j : ℕ, x ∈ S ^ j) ∧
      ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, ∀ n ≥ N,
        let k := b^n*n+n
        S ^ k ≠ S ^ (k+1) →
          ∃ p a : ℕ → G,
            (∀ t < k, p (t+1) = p t * a t ∧ a t ∈ S) ∧
            (∀ i j : ℕ, i < j → j ≤ k → p i ≠ p j) ∧
            ((Finset.range (b^n*n+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_mo_239057.main := by
  intro orders paths G inst tors fp res
  obtain ⟨S, unit, gen, test⟩ := paths G fp res
  obtain ⟨b, hb, subseq⟩ := orders G tors fp res S unit
  obtain ⟨N, tail⟩ := test b hb
  obtain ⟨n, hn, bound⟩ := subseq N
  apply finiteOfPlateau S unit gen (b^n*n+n)
  by_contra growth
  obtain ⟨p, a, step, simple, few⟩ := tail n hn growth
  have pos : 1 ≤ b^n := Nat.one_le_pow _ _ (by omega)
  obtain ⟨w, mem, avoid⟩ :=
    largeOrder S unit p a _ n (b^n) step simple pos le_rfl few
  obtain ⟨m, hm, ub, eq⟩ := bound w mem
  exact avoid m hm ub eq

end OMA.R_mo_239057_R2
