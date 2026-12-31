import OMAStatements.S_oeis_a083439
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a083439_R2
open OMA.S_oeis_a083439 Finset
open scoped Classical

/-- Israel's congruence observation, with the offset shifted by one. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA083439 a → ∀ n : ℕ, a (n+1) % 6 = 1

/-- A static covering problem on primes, independent of the greedy walk.
E X consists of eligible primes strictly below X. Delete any fixed set F
of at most rank(p) intermediates. Charge one unit for each eligible prime
below the chosen cutoff B and one for each uncovered endpoint below X. -/
def H2 : Prop :=
  let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
  let edge := fun x y : ℕ => (concat x y).Prime ∧ (concat y x).Prime
  ∀ p : ℕ, p.Prime → p % 6 = 1 →
    ∀ F : Finset ℕ, F.card ≤ (E p).card →
    ∃ L : ℕ, ∀ X ≥ L, ∃ B : ℕ,
      (E B).card + ((E X).filter fun y =>
        ¬ ∃ z ∈ E B, z ∉ F ∧ edge z p ∧ edge y z).card ≤ 2 * (E X).card.sqrt

/-- A sparse lower bound along arbitrarily large cutoffs. There is no
requirement that any specified prime or any particular edge be visited. -/
def H3 : Prop :=
  let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
  ∀ a : ℕ → ℕ, IsA083439 a → ∀ L : ℕ, ∃ X ≥ L,
    2 * (E X).card.sqrt < ((E X).filter fun y => y ∈ Set.range a).card

lemma first {a : ℕ → ℕ} (ha : IsA083439 a) : a 1 = 7 := by
  have h := ha.2 0
  have h7 : a 1 ≤ 7 := h.2 ⟨by decide, by
    intro i hi
    rw [show i = 0 by omega, ha.1]
    decide, by rw [ha.1]; decide, by rw [ha.1]; decide⟩
  have he : (concat 3 (a 1)).Prime := ha.1 ▸ h.1.2.2.1
  have hp : (a 1).Prime := h.1.1
  have hn : 3 ≠ a 1 := ha.1 ▸ h.1.2.1 0 le_rfl
  generalize a 1 = x at *
  interval_cases x <;> first | rfl | exact False.elim (by revert he hp hn; decide)

lemma mod_three (x y : ℕ) : concat x y ≡ x + y [MOD 3] := by
  have h := (show 10 ≡ 1 [MOD 3] by decide).pow (Nat.digits 10 y).length
  simpa only [concat, one_pow, mul_one] using (h.mul_left x).add_right y

theorem israel : H1 := by
  intro a ha n
  induction n with
  | zero => rw [first ha]
  | succ n ih =>
    have h := (ha.2 (n+1)).1
    have hx : (a (n+1)).Prime := (ha.2 n).1.1
    have hy : (a (n+1+1)).Prime := h.1
    have hxy : (concat (a (n+1)) (a (n+1+1))).Prime := h.2.2.1
    have h3 : a (n+1+1) ≠ 3 := by
      rw [← ha.1]
      exact Ne.symm (h.2.1 0 (Nat.zero_le _))
    have hm : ¬3 ∣ a (n+1+1) := fun hd => h3 ((hy.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
    have hl : 3 < concat (a (n+1)) (a (n+1+1)) := by
      unfold concat
      have := Nat.le_mul_of_pos_right (a (n+1))
        (by positivity : 0 < 10 ^ (Nat.digits 10 (a (n+1+1))).length)
      have := hx.two_le
      have := hy.two_le
      omega
    have hs : ¬3 ∣ (a (n+1) + a (n+1+1)) := by
      intro hd
      exact hl.ne' ((hxy.dvd_iff_eq (by decide : 3 ≠ 1)).mp
        (((mod_three _ _).dvd_iff (dvd_refl 3)).mpr hd))
    rw [Nat.dvd_iff_mod_eq_zero] at hm hs
    have h1 : a (n+1) % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6), ih]
    rw [Nat.add_mod, h1] at hs
    have h2 : a (n+1+1) % 3 = 1 := by omega
    have hodd := hy.eq_two_or_odd.resolve_left (by omega)
    rw [← Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)] at h2
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)] at hodd
    have hr := Nat.mod_lt (a (n+1+1)) (by decide : 0 < 6)
    generalize a (n+1+1) % 6 = r at *
    interval_cases r <;> omega

lemma injective {a : ℕ → ℕ} (ha : IsA083439 a) : Function.Injective a := by
  have h (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact (ha.2 j).1.2.1 i (by omega)
  intro i j he
  exact le_antisymm (le_of_not_gt fun hji => h j i hji he.symm)
    (le_of_not_gt fun hij => h i j hij he)

/-- Charge a visited neighbor to the next value whenever z is still
absent after that step. This works simultaneously at all times. -/
lemma charge (h1 : H1) {a : ℕ → ℕ} (ha : IsA083439 a) (B : ℕ) :
    let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
    let edge := fun x y : ℕ => (concat x y).Prime ∧ (concat y x).Prime
    ∃ F : Finset ℕ, F.card ≤ (E B).card ∧
      ∀ z ≤ B, z.Prime → ∀ n : ℕ, (∀ i ≤ n+1, a i ≠ z) → edge (a n) z → a n ∈ F := by
  intro E edge
  let pred := fun q => a (Function.invFun a q - 1)
  refine ⟨(E B).image pred, card_image_le, ?_⟩
  intro z hz hp n hm he
  have hle : a (n+1) ≤ z :=
    (ha.2 n).2 ⟨hp, fun i hi => hm i (by omega), he⟩
  have hlt : a (n+1) < z := lt_of_le_of_ne hle (hm (n+1) le_rfl)
  refine mem_image.mpr ⟨a (n+1), mem_filter.mpr ⟨mem_range.mpr (hlt.trans_le hz),
    (ha.2 n).1.1, h1 a ha n⟩, ?_⟩
  unfold pred
  rw [Function.leftInverse_invFun (injective ha) (n+1), Nat.add_sub_cancel]

/-- All visited neighbors of *all* missing primes ≤ B fit in one set
of size at most the number of eligible primes strictly below B.
The same successor budget serves the entire union. -/
theorem neighborhood_budget (h1 : H1) {a : ℕ → ℕ} (ha : IsA083439 a) (B : ℕ) :
    let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
    let edge := fun x y : ℕ => (concat x y).Prime ∧ (concat y x).Prime
    ∃ F : Finset ℕ, F.card ≤ (E B).card ∧
      ∀ z ≤ B, z.Prime → z ∉ Set.range a → ∀ y ∈ Set.range a, edge y z → y ∈ F := by
  intro E edge
  obtain ⟨F, hf, hF⟩ := charge h1 ha B
  refine ⟨F, hf, ?_⟩
  rintro z hz hp hm _ ⟨n, rfl⟩ he
  exact hF z hz hp n (fun i _ hi => hm ⟨i,hi⟩) he

/-- Finite two-hop obstruction. One fixed deletion F works for every X,
every intermediate cutoff B, and even an arbitrary finite test set Y. -/
theorem obstruction (h1 : H1) {a : ℕ → ℕ} (ha : IsA083439 a)
    {p : ℕ} (hp : p.Prime) (hm : p ∉ Set.range a) :
    let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
    let edge := fun x y : ℕ => (concat x y).Prime ∧ (concat y x).Prime
    ∃ F : Finset ℕ, F.card ≤ (E p).card ∧
      ∀ (Y : Finset ℕ) (B : ℕ),
        (Y.filter fun y => y ∈ Set.range a).card ≤
          (E B).card + (Y.filter fun y =>
            ¬ ∃ z ∈ E B, z ∉ F ∧ edge z p ∧ edge y z).card := by
  intro E edge
  obtain ⟨F, hf, hF⟩ := neighborhood_budget h1 ha p
  refine ⟨F, hf, fun Y B => ?_⟩
  obtain ⟨D, hd, hD⟩ := neighborhood_budget h1 ha B
  let U := Y.filter fun y => ¬ ∃ z ∈ E B, z ∉ F ∧ edge z p ∧ edge y z
  have hs : (Y.filter fun y => y ∈ Set.range a) ⊆ D ∪ U := by
    intro y hy
    obtain ⟨hyY, hyA⟩ := mem_filter.mp hy
    apply mem_union.mpr
    by_cases h : ∃ z ∈ E B, z ∉ F ∧ edge z p ∧ edge y z
    · obtain ⟨z, hz, hn, hzp, hyz⟩ := h
      have hmiss : z ∉ Set.range a := fun hmz => hn (hF p le_rfl hp hm z hmz hzp)
      obtain ⟨hl, hprime, _⟩ := mem_filter.mp hz
      exact Or.inl (hD z (mem_range.mp hl).le hprime hmiss y hyA hyz)
    · exact Or.inr (mem_filter.mpr ⟨hyY,h⟩)
  exact (card_le_card hs).trans ((card_union_le D U).trans (Nat.add_le_add_right hd _))

/-- If the static estimate holds, a single omitted prime forces eventual
square-root sparsity at *every* sufficiently large cutoff. -/
theorem sparse (h1 : H1) (h2 : H2) {a : ℕ → ℕ} (ha : IsA083439 a)
    {p : ℕ} (hp : p.Prime) (h6 : p % 6 = 1) (hm : p ∉ Set.range a) :
    let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
    ∃ L : ℕ, ∀ X ≥ L,
      ((E X).filter fun y => y ∈ Set.range a).card ≤ 2 * (E X).card.sqrt := by
  intro E
  obtain ⟨F, hf, hF⟩ := obstruction h1 ha hp hm
  obtain ⟨L,hL⟩ := h2 p hp h6 F hf
  refine ⟨L, fun X hx => ?_⟩
  obtain ⟨B,hB⟩ := hL X hx
  exact (hF (E X) B).trans hB

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a083439.main := by
  intro h1 h2 h3 a ha p hp h6
  by_contra hm
  obtain ⟨L,hL⟩ := sparse h1 h2 ha hp h6 hm
  obtain ⟨X,hx,hh⟩ := h3 a ha L
  exact hh.not_ge (hL X hx)

lemma sqrt_bound {n : ℕ} (hn : 5 ≤ n) : 2 * n.sqrt < n := by
  by_contra! h
  have hs : 3 ≤ n.sqrt := by omega
  nlinarith [Nat.sqrt_le n]

/-- Under the static estimate, exceeding the square-root threshold even
sporadically is equivalent to the full conjecture. -/
theorem exact_under_cover (h2 : H2) : (type_of% @OMA.S_oeis_a083439.main) ↔ H3 := by
  refine ⟨?_, main israel h2⟩
  unfold H3
  intro h E a ha L
  let X := max L 38
  refine ⟨X, le_max_left .., ?_⟩
  have hfull : (E X).filter (fun y => y ∈ Set.range a) = E X := by
    exact filter_true_of_mem fun y hy =>
      h a ha y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2
  rw [hfull]
  apply sqrt_bound
  have hsub : E 38 ⊆ E X := by
    intro y hy
    obtain ⟨hl,hp⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le (le_max_right ..)), hp⟩
  exact le_trans (by decide : 5 ≤ ((range 38).filter fun y => y.Prime ∧ y % 6 = 1).card)
    (card_le_card hsub)

/-- A finite certificate with an explicit deadline, independent of H2 and
H3. Take more than rank(B) already visited endpoints. If each has more
than rank(p) common eligible neighbors with p below B, the walk must hit
p by the second following step. -/
theorem deadline {a : ℕ → ℕ} (ha : IsA083439 a) {p : ℕ} (hp : p.Prime)
    (B n : ℕ) (Y : Finset ℕ) :
    let E := fun X : ℕ => (range X).filter fun y => y.Prime ∧ y % 6 = 1
    let edge := fun x y : ℕ => (concat x y).Prime ∧ (concat y x).Prime
    (∀ y ∈ Y, ∃ i ≤ n, a i = y) → (E B).card < Y.card →
    (∀ y ∈ Y, (E p).card < ((E B).filter fun z => edge z p ∧ edge y z).card) →
    ∃ j ≤ n+2, a j = p := by
  intro E edge hY hcard hmany
  by_contra! hmiss
  obtain ⟨F, hf, hF⟩ := charge israel ha p
  obtain ⟨D, hd, hD⟩ := charge israel ha B
  apply hcard.not_ge
  apply le_trans _ hd
  apply card_le_card
  intro y hy
  obtain ⟨i,hi,rfl⟩ := hY y hy
  let Z := (E B).filter fun z => edge z p ∧ edge (a i) z
  have hnot : ¬Z ⊆ F := fun h => (hmany (a i) hy).not_ge ((card_le_card h).trans hf)
  obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp hnot
  obtain ⟨hzb,hzp,hyz⟩ := mem_filter.mp hz
  obtain ⟨hl,hprime,_⟩ := mem_filter.mp hzb
  refine hD z (mem_range.mp hl).le hprime i ?_ hyz
  intro j hj he
  apply hn
  rw [← he] at hzp ⊢
  exact hF p le_rfl hp j (fun k hk => hmiss k (by omega)) hzp

/-- A sufficient condition purely in terms of prefix sums. No individual
term is required to obey a growth bound. -/
theorem prefix_sums (h : ∀ a : ℕ → ℕ, IsA083439 a → ∀ L : ℕ, ∃ k ≥ L,
    (∑ i ∈ range (3*k), a (i+1)) < k^3) : H3 := by
  unfold H3
  intro E a ha L
  obtain ⟨k,hk,hs⟩ := h a ha L
  have hkl : L ≤ k*k := by nlinarith
  refine ⟨k*k, hkl, ?_⟩
  let I := range (3*k)
  let small := fun i => a (i+1) < k*k
  let J := I.filter fun i => ¬ small i
  have hJ : J.card < k := by
    by_contra! hbad
    apply hs.not_ge
    calc
      k^3 = k * (k*k) := by ring
      _ ≤ J.card * (k*k) := Nat.mul_le_mul_right _ hbad
      _ = ∑ _i ∈ J, k*k := by simp
      _ ≤ ∑ i ∈ J, a (i+1) := sum_le_sum fun i hi =>
        le_of_not_gt (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ I, a (i+1) := sum_le_sum_of_subset (filter_subset _ _)
  have hsmall : 2*k < (I.filter small).card := by
    have hc := card_filter_add_card_filter_not (s := I) small
    have hi : I.card = 3*k := card_range _
    unfold J at hJ
    omega
  have hsub : (I.filter small).image (fun i => a (i+1)) ⊆
      (E (k*k)).filter fun y => y ∈ Set.range a := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,
      (ha.2 i).1.1, israel a ha i⟩, i+1, rfl⟩
  have hinj : Function.Injective (fun i => a (i+1)) :=
    fun _ _ he => Nat.add_right_cancel (injective ha he)
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hc
  have hle : (E (k*k)).card ≤ k*k := (card_filter_le _ _).trans_eq (card_range _)
  have hroot : (E (k*k)).card.sqrt ≤ k := by nlinarith [Nat.sqrt_le (E (k*k)).card]
  omega

end OMA.R_oeis_a083439_R2
