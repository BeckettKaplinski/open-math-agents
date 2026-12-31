import OMAStatements.S_mo_249345_c2

-- Reduction mo-249345-c2.R1 of $L_2$ minimizing makespan vs. $L_\infty$ minimizing makespan
-- Credit: @nikcron
-- Source: https://mathoverflow.net/questions/249345
-- Source: A. Mamageishvili and P. Penna, Theorem 3.1, doi:10.1016/j.orl.2016.07.014
-- Source: https://www.alphaxiv.org/pdf/2612.makespan-quadratic-load-minimizers (sections 1–3)
-- uses note #3418664

/-!
# An integral matrix reduction for the squared-load scheduling ratio

The theorem at the end is conditional. The lower bound, including the treatment
of ties, is unconditional. The four remaining assertions ask for strictly
improving reassignments in finite integer matrices of unbounded order.

A row is a machine of the squared-load optimum and a column is a machine in
a feasible packing. Each cell collects the jobs common to its row and column.
One can shrink a job on a violating row so that *every* new optimum violates
the bound at that job. This permits simultaneous integer rounding even if
the initial optimum was tied. Descent on total work then gives peak exactly
7k and column loads strictly below 6k.

Minimize the number of machines and then the number of occupied cells.
Removing any other row cannot leave a feasible packing on fewer machines.
Merging two occupied cells in one row cannot preserve the capacity bound.
The exchange and counting arguments below force two to six occupied cells
on the peak and at least three on some other row.

The lower-bound construction is due to Mamageishvili and Penna. We use the
two-column observation in vavo's note 3418664 in the proof of mixed_rows.
-/

open Finset Filter Topology
open OMA.S_mo_249345_c2

namespace OMA.R_mo_249345_c2_R1

/-- Every assignment conserves total work. -/
lemma total_load {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    ∑ i, load p σ i = ∑ j, p j := by
  unfold load
  rw [sum_comm]
  simp

lemma centered {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (t : ℝ) :
    ∑ i, (load p σ i - t)^2 = sumsq p σ - 2*t*(∑ j, p j) + m*t^2 := by
  have E (i : Fin m) : (load p σ i - t)^2 = (load p σ i)^2 - 2*t*load p σ i + t^2 := by ring
  simp_rw [E]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total_load]
  simp [sumsq]

lemma one_exception {k : ℕ} (z : Fin (k+1)) (a b : ℝ) :
    ∑ i : Fin (k+1), (if i = z then a else b) = a + k*b := by
  rw [← add_sum_erase _ _ (mem_univ z), if_pos rfl]
  congr 1
  calc
    _ = ∑ _i ∈ (univ : Finset (Fin (k+1))).erase z, b :=
      sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    _ = _ := by simp

lemma special_load {n m : ℕ} {p : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i, a ≤ p i) (j : Fin n) (σ : Fin n → Fin m) :
    load p σ (σ j) = p j ∨ p j + a ≤ load p σ (σ j) := by
  by_cases h : ∀ i, σ i = σ j → i = j
  · left
    unfold load
    rw [sum_eq_single j, if_pos rfl]
    · exact fun i _ hne => if_neg (fun hi => hne (h i hi))
    · simp
  push Not at h
  obtain ⟨i,hi,hij⟩ := h
  right
  calc
    _ ≤ p j + p i := by gcongr; exact hp i
    _ = ∑ t ∈ ({j,i} : Finset (Fin n)), (if σ t = σ j then p t else 0) := by
      simp [hi,hij.symm]
    _ ≤ load p σ (σ j) := by
      unfold load
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun t _ _ => ite_nonneg (ha.trans (hp t)) le_rfl

/-- The left and right lists are paired in order for the quadratic schedule.
Moving the right jobs along one position makes a singleton and a triple. -/
lemma family (k : ℕ) (hk : 0 < k) :
    ∃ (p : Fin ((k+1)+(k+1)) → ℝ) (j : Fin ((k+1)+(k+1)))
      (σ τ : Fin ((k+1)+(k+1)) → Fin (k+1)),
      (∀ i, (k : ℝ) ≤ p i) ∧ p j = (5*(k:ℝ)-1)/2 ∧
      (∀ i, load p σ i = if i = 0 then (7*(k:ℝ)-1)/2 else 3*(k:ℝ)-1) ∧
      (∀ i, load p τ i = if i = 0 then (5*(k:ℝ)-1)/2 else 3*(k:ℝ)) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let a : Fin (k+1) → ℝ := fun i =>
    if i = 0 then (5*(k:ℝ)-1)/2 else k + (i.val:ℝ) - 1
  let b : Fin (k+1) → ℝ := fun i =>
    if i = 0 then k else 2*(k:ℝ)-i.val
  let r : Fin (k+1) → Fin (k+1) :=
    Fin.lastCases (motive := fun _ => Fin (k+1)) (0 : Fin k).succ Fin.succ
  refine ⟨Fin.append a b, Fin.castAdd (k+1) 0, Fin.append id id, Fin.append id r,
    ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      dsimp [a]
      split
      · have : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      · rename_i hne
        have hi : 0 < i.val := Nat.pos_of_ne_zero (fun e => hne (Fin.ext e))
        have : (1:ℝ) ≤ i.val := by exact_mod_cast hi
        linarith
    · rw [Fin.append_right]
      dsimp [b]
      split
      · exact le_rfl
      · have : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
        linarith
  · simp [a]
  · intro i
    unfold load
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, id_eq, sum_ite_eq', mem_univ, if_true]
    dsimp [a,b]
    split <;> ring
  · intro i
    unfold load
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, id_eq, sum_ite_eq', mem_univ, if_true]
    rw [Fin.sum_univ_castSucc]
    simp only [r, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hlast : Fin.last k ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [hk.ne'] at this
    refine Fin.cases ?_ (fun u => ?_) i
    · simp [a]
    · simp only [Fin.succ_inj, sum_ite_eq', mem_univ, if_true, Fin.succ_ne_zero, if_false]
      have ez : u.castSucc = 0 ↔ (0 : Fin k) = u := by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
        exact eq_comm
      dsimp [a,b]
      simp only [if_false, ez, hlast, Nat.cast_add, Nat.cast_one]
      by_cases h : (0 : Fin k) = u
      · subst u
        simp
        ring
      · simp only [h, if_false]
        ring


lemma center_iff {n m : ℕ} (p : Fin n → ℝ) (σ τ : Fin n → Fin m) (t : ℝ) :
    sumsq p σ ≤ sumsq p τ ↔
      ∑ i, (load p σ i - t)^2 ≤ ∑ i, (load p τ i - t)^2 := by
  rw [centered, centered]
  simp

lemma peak_sq {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) (t : ℝ) :
    (load p σ i - t)^2 ≤ ∑ u, (load p σ u - t)^2 :=
  single_le_sum (f := fun u => (load p σ u - t)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- If one summand exhausts the whole squared deviation then all the other
loads equal the center. -/
lemma exhausts {n m : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m} {i : Fin m} {t : ℝ}
    (h : ∑ u, (load p σ u - t)^2 ≤ (load p σ i - t)^2)
    (j : Fin m) (hne : j ≠ i) : load p σ j = t := by
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have one : (load p σ j - t)^2 ≤ ∑ u ∈ univ.erase i, (load p σ u - t)^2 :=
    single_le_sum (f := fun u => (load p σ u - t)^2)
      (fun u _ => sq_nonneg _) (mem_erase.mpr ⟨hne,mem_univ _⟩)
  nlinarith [sq_nonneg (load p σ j - t)]


/-- With k+1 machines the ratio (7k-1)/(6k) is attained. -/
lemma attained (k : ℕ) (hk : 0 < k) :
    ((7*(k:ℝ)-1)/2) / (3*(k:ℝ)) ∈ ratios := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let B : ℝ := (5*(k:ℝ)-1)/2
  let H : ℝ := (7*(k:ℝ)-1)/2
  let C : ℝ := 3*(k:ℝ)
  let L : ℝ := C-1
  have K : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB : B ≤ C := by dsimp [B,C]; linarith
  have hC : C ≤ H := by dsimp [C,H]; linarith
  have hL : L ≤ H := by dsimp [L]; linarith
  have hH : B + k = H := by dsimp [B,H]; ring
  obtain ⟨p,j,σ,τ,hp,hj,hs,ht⟩ := family k hk
  change p j = B at hj
  change ∀ i, load p σ i = if i = 0 then H else L at hs
  change ∀ i, load p τ i = if i = 0 then B else C at ht
  have cost (t : ℝ) :
      ∑ i, (load p σ i - t)^2 = (H-t)^2 + k*(L-t)^2 := by
    rw [← one_exception (0 : Fin (k+1)) ((H-t)^2) ((L-t)^2)]
    refine sum_congr rfl fun i _ => ?_
    rw [hs]
    split <;> rfl
  have c1 : ∑ i, (load p σ i - C)^2 = (B-C)^2 := by
    rw [cost]
    dsimp [L,B,C,H]
    ring
  have c2 : ∑ i, (load p σ i - L)^2 = (H-L)^2 := by rw [cost]; ring
  have dich (ρ : Fin ((k+1)+(k+1)) → Fin (k+1)) :
      load p ρ (ρ j) = B ∨ H ≤ load p ρ (ρ j) := by
    rw [← hH, ← hj]
    exact special_load (by positivity) hp j ρ
  refine ⟨_, k+1, p, H, C, by omega, by omega,
    fun i => lt_of_lt_of_le (by positivity) (hp i), ?_, ?_, rfl⟩
  · constructor
    · refine ⟨σ, ?_, ⟨⟨0, by simp [hs]⟩, ?_⟩⟩
      · intro ρ
        rcases dich ρ with ha | ha
        · rw [center_iff p σ ρ C, c1, ← ha]
          exact peak_sq _ _ _ _
        · rw [center_iff p σ ρ L, c2]
          exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hL)
            (by linarith : H - L ≤ load p ρ (ρ j) - L) 2) (peak_sq p ρ (ρ j) L)
      · rintro _ ⟨i,rfl⟩
        rw [hs]
        split <;> first | assumption | exact le_rfl
    · rintro _ ⟨ρ,hρ,⟨⟨i,rfl⟩,_⟩⟩
      rcases dich ρ with ha | ha
      · have hb := (center_iff p ρ σ C).mp (hρ σ)
        rw [c1, ← ha] at hb
        by_cases hi : i = ρ j
        · rw [hi,ha]; exact hB.trans hC
        · rw [exhausts hb i hi]; exact hC
      · have hb := (center_iff p ρ σ L).mp (hρ σ)
        rw [c2] at hb
        have hsq := (peak_sq p ρ i L).trans hb
        by_contra! h
        nlinarith only [hsq, mul_pos (sub_pos.mpr h)
          (show 0 < load p ρ i + H - 2*L by linarith)]
  · constructor
    · refine ⟨τ, ⟨⟨(0 : Fin k).succ, by simp [ht]⟩, ?_⟩⟩
      rintro _ ⟨i,rfl⟩
      rw [ht]
      split <;> first | assumption | exact le_rfl
    · rintro D ⟨ρ,_,hu⟩
      have hub (i) : load p ρ i ≤ D := hu (Set.mem_range_self i)
      rcases dich ρ with ha | ha
      · by_contra! h
        obtain ⟨i,hi⟩ : ∃ i : Fin (k+1), i ≠ ρ j := by
          by_cases h0 : 0 = ρ j
          · exact ⟨(0:Fin k).succ, by rw [← h0]; simp⟩
          · exact ⟨0,h0⟩
        have hlt : ∑ i, load p ρ i <
            ∑ i : Fin (k+1), (if i = ρ j then B else C) := by
          refine sum_lt_sum (fun a _ => ?_) ⟨i,mem_univ _,?_⟩
          · split
            · next e => rw [e,ha]
            · exact (hub a).trans h.le
          · rw [if_neg hi]
            exact (hub i).trans_lt h
        rw [total_load, ← total_load p τ, one_exception] at hlt
        simp_rw [ht] at hlt
        rw [one_exception] at hlt
        exact (lt_irrefl _ hlt)
      · exact hC.trans (ha.trans (hub _))

theorem lower_bound (x : ℝ) (hx : x ∈ upperBounds ratios) : 7 / 6 ≤ x := by
  by_contra! h
  have hp : 0 < 7-6*x := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(7-6*x))
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hn : 0 < k := by exact_mod_cast hk'
  have hb := (div_le_iff₀ (by positivity : 0 < 3*(k:ℝ))).mp (hx (attained k hn))
  linarith only [hb, (div_lt_iff₀ hp).mp hk]

lemma load_scale {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (t : ℝ) (i : Fin m) :
    load (fun a => t*p a) σ i = t * load p σ i := by
  simp [load, mul_sum, mul_ite]

lemma sq_scale {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (t : ℝ) :
    sumsq (fun a => t*p a) σ = t^2 * sumsq p σ := by
  simp [sumsq, load_scale, mul_pow, mul_sum]

lemma load_cut {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (j : Fin n) (d : ℝ)
    (i : Fin m) :
    load (fun a => p a - if a = j then d else 0) σ i =
      load p σ i - if σ j = i then d else 0 := by
  unfold load
  have E (a : Fin n) :
      (if σ a = i then p a - if a = j then d else 0 else 0) =
      (if σ a = i then p a else 0) - if a = j then (if σ j = i then d else 0) else 0 := by
    by_cases h : a = j
    · subst a
      split <;> simp_all
    · simp [h]
  simp_rw [E]
  rw [sum_sub_distrib]
  simp

/-- Decreasing the selected job gives a linear perturbation of all cost differences. -/
lemma sq_cut {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (j : Fin n) (d : ℝ) :
    sumsq (fun a => p a - if a = j then d else 0) σ =
      sumsq p σ + (d^2 - 2*d*load p σ (σ j)) := by
  unfold sumsq
  have E (i : Fin m) :
      (load (fun a => p a - if a = j then d else 0) σ i)^2 =
        (load p σ i)^2 + if σ j = i then d^2 - 2*d*load p σ (σ j) else 0 := by
    rw [load_cut]
    split
    · next hi => rw [hi]; ring
    · ring
  simp_rw [E]
  rw [sum_add_distrib]
  simp

/-- Make the violation strict for all new minimizers. After shrinking a job on a high machine, every
schedule that ties or improves on the chosen schedule is still bad at that job. -/
lemma strictify {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ a, 0 < p a)
    (σ τ : Fin n → Fin m) (j : Fin n)
    (hσ : ∀ ρ : Fin n → Fin m, sumsq p σ ≤ sumsq p ρ)
    (ht : ∀ i, load p τ i < 6) (hh : 7 < load p σ (σ j)) :
    ∃ q : Fin n → ℝ, (∀ a, 0 < q a) ∧ (∀ i, load q τ i < 6) ∧
      ∀ ρ : Fin n → Fin m, 7 < load q ρ (ρ j) ∨ sumsq q σ < sumsq q ρ := by
  obtain ⟨d,hd,h⟩ := exists_between (lt_min (hp j) (sub_pos.mpr hh))
  obtain ⟨hdj,hds⟩ := lt_min_iff.mp h
  refine ⟨fun a => p a - if a = j then d else 0, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a = j
    · subst a
      simpa using sub_pos.mpr hdj
    · simpa [h] using hp a
  · intro i
    rw [load_cut]
    split <;> linarith [ht i]
  · intro ρ
    rw [load_cut, if_pos rfl, sq_cut, sq_cut]
    by_cases hρ : 7 < load p ρ (ρ j) - d
    · exact Or.inl hρ
    · right
      have g : 0 < d * (load p σ (σ j) - load p ρ (ρ j)) :=
        mul_pos hd (by linarith)
      linarith [hσ ρ]


/-- Only finitely many assignments occur, so a single rounding denominator
preserves the strict alternative for every reassignment. -/
lemma discretize {n m : ℕ} (q : Fin n → ℝ) (hq : ∀ a, 0 < q a)
    (σ τ : Fin n → Fin m) (j : Fin n)
    (ht : ∀ i, load q τ i < 6)
    (hd : ∀ ρ : Fin n → Fin m, 7 < load q ρ (ρ j) ∨ sumsq q σ < sumsq q ρ) :
    ∃ (k : ℕ) (w : Fin n → ℕ), 0 < k ∧ (∀ a, 0 < w a) ∧
      (∀ i, load (fun a => (w a : ℝ)) τ i < 6*k) ∧
      ∀ ρ : Fin n → Fin m, 7*k < load (fun a => (w a : ℝ)) ρ (ρ j) ∨
        sumsq (fun a => (w a : ℝ)) σ < sumsq (fun a => (w a : ℝ)) ρ := by
  let w (k : ℕ) (a : Fin n) := ⌊q a * k⌋₊
  let x (k : ℕ) (a : Fin n) := (k:ℝ)⁻¹ * (w k a:ℝ)
  have lim (a : Fin n) : Tendsto (fun k => x k a) atTop (𝓝 (q a)) := by
    simpa only [x,w, Function.comp_def, div_eq_inv_mul] using
      (tendsto_nat_floor_mul_div_atTop (hq a).le).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have loads (ρ : Fin n → Fin m) (i : Fin m) :
      Tendsto (fun k => load (x k) ρ i) atTop (𝓝 (load q ρ i)) := by
    unfold load
    apply tendsto_finsetSum
    intro a _
    by_cases h : ρ a = i
    · simpa only [h, if_true] using lim a
    · simp only [h, if_false]
      exact tendsto_const_nhds
  have squares (ρ : Fin n → Fin m) :
      Tendsto (fun k => sumsq (x k) ρ) atTop (𝓝 (sumsq q ρ)) :=
    tendsto_finsetSum _ fun i _ => (loads ρ i).pow 2
  have pos : ∀ᶠ k in atTop, ∀ a, 0 < x k a :=
    eventually_all.mpr fun a => (lim a).eventually_const_lt (hq a)
  have packed : ∀ᶠ k in atTop, ∀ i, load (x k) τ i < 6 :=
    eventually_all.mpr fun i => (loads τ i).eventually_lt_const (ht i)
  have forced : ∀ᶠ k in atTop, ∀ ρ : Fin n → Fin m,
      7 < load (x k) ρ (ρ j) ∨ sumsq (x k) σ < sumsq (x k) ρ := by
    apply eventually_all.mpr
    intro ρ
    rcases hd ρ with h | h
    · exact ((loads ρ (ρ j)).eventually_const_lt h).mono fun _ h' => Or.inl h'
    · exact ((squares σ).eventually_lt (squares ρ) h).mono fun _ h' => Or.inr h'
  obtain ⟨k,hk,hp,hc,hf⟩ :=
    ((eventually_gt_atTop 0).and (pos.and (packed.and forced))).exists
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨k, w k, hk, ?_, ?_, ?_⟩
  · intro a
    by_contra! h
    have := hp a
    simp [x,Nat.eq_zero_of_le_zero h] at this
  · intro i
    have h := hc i
    dsimp only [x] at h
    rw [load_scale, ← div_eq_inv_mul] at h
    exact (div_lt_iff₀ kpos).mp h
  · intro ρ
    rcases hf ρ with h | h
    · left
      dsimp only [x] at h
      rw [load_scale, ← div_eq_inv_mul] at h
      exact (lt_div_iff₀ kpos).mp h
    · right
      dsimp only [x] at h
      rw [sq_scale, sq_scale] at h
      exact (mul_lt_mul_iff_right₀ (by positivity : 0 < ((k:ℝ)⁻¹)^2)).mp h


/-- Any violating ratio admits a strictly separated integral witness. -/
lemma integer_witness {r : ℝ} (hr : r ∈ ratios) (hgt : 7/6 < r) :
    ∃ (n m k : ℕ) (w : Fin n → ℕ) (τ : Fin n → Fin m) (j : Fin n),
      0 < k ∧ (∀ a, 0 < w a) ∧
      (∀ i, load (fun a => (w a : ℝ)) τ i < 6*k) ∧
      ∀ ρ : Fin n → Fin m, (∀ ξ : Fin n → Fin m,
        sumsq (fun a => (w a : ℝ)) ρ ≤ sumsq (fun a => (w a : ℝ)) ξ) →
        7*k < load (fun a => (w a : ℝ)) ρ (ρ j) := by
  obtain ⟨n,m,p,X,C,hn,_,hp,⟨⟨σ,hs,⟨⟨b,hb⟩,_⟩⟩,_⟩,⟨⟨τ,_,ht⟩,_⟩,rfl⟩ := hr
  have hc : 0 < C := by
    let a : Fin n := ⟨0,hn⟩
    have low : p a ≤ load p τ (τ a) := by
      simpa [load] using
        (single_le_sum (f := fun u => if τ u = τ a then p u else 0)
          (fun u _ => ite_nonneg (hp u).le le_rfl) (mem_univ a))
    exact (hp a).trans_le (low.trans (ht (Set.mem_range_self _)))
  have gap := (lt_div_iff₀ hc).mp hgt
  have hX : 0 < X := by linarith
  obtain ⟨j,hj⟩ : ∃ j, σ j = b := by
    by_contra! h
    have hz : load p σ b = 0 := by simp [load,h]
    linarith
  let t : ℝ := 84 / (7*C+6*X)
  have tpos : 0 < t := by unfold t; positivity
  have small : t*C < 6 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have large : 7 < t*X := by
    dsimp [t]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨q,hq,hc',hρ⟩ := strictify (fun a => t*p a) (fun a => mul_pos tpos (hp a)) σ τ j
    (by intro ρ; rw [sq_scale, sq_scale]; exact mul_le_mul_of_nonneg_left (hs ρ) (sq_nonneg t))
    (by intro i; rw [load_scale]; exact (mul_le_mul_of_nonneg_left
          (ht (Set.mem_range_self i)) tpos.le).trans_lt small)
    (by rw [load_scale,hj,hb]; exact large)
  obtain ⟨k,w,hk,hw,ht',hρ'⟩ := discretize q hq σ τ j hc' hρ
  exact ⟨n,m,k,w,τ,j,hk,hw,ht',fun ρ h => (hρ' ρ).resolve_right (not_lt.mpr (h σ))⟩


lemma nat_load {m n : ℕ} (w : Fin n → ℕ) (σ : Fin n → Fin m) (i : Fin m) :
    load (fun a => (w a : ℝ)) σ i =
      ((∑ a, if σ a = i then w a else 0 : ℕ) : ℝ) := by
  simp [load, Nat.cast_ite]

lemma positive_job {m n : ℕ} {w : Fin n → ℕ} {σ : Fin n → Fin m} {i : Fin m}
    (hi : 0 < load (fun a => (w a : ℝ)) σ i) :
    ∃ a, σ a = i ∧ 0 < w a := by
  by_contra! h
  have he (a) : (if σ a = i then (w a:ℝ) else 0) = 0 := by
    split
    · next ha => simp [Nat.eq_zero_of_le_zero (h a ha)]
    · rfl
  simp [load, he] at hi

/-- At fixed capacity, minimize the total integral work of any example
violating the strict target. No peak can exceed the target by a whole unit:
on decreasing one of its jobs by one, the machine receiving that job in a
new optimum has lost at most one unit relative to the old peak. -/
lemma boundary {m n k : ℕ} (τ : Fin n → Fin m)
    (w : Fin n → ℕ) (j : Fin n)
    (ht : ∀ i, load (fun a => (w a:ℝ)) τ i < 6*k)
    (hf : ∀ ρ : Fin n → Fin m, (∀ ξ : Fin n → Fin m,
        sumsq (fun a => (w a : ℝ)) ρ ≤ sumsq (fun a => (w a : ℝ)) ξ) →
        7*k < load (fun a => (w a : ℝ)) ρ (ρ j)) :
    ∃ (v : Fin n → ℕ) (σ : Fin n → Fin m) (b : Fin m),
      (∀ i, load (fun a => (v a:ℝ)) τ i < 6*k) ∧
      (∀ ρ : Fin n → Fin m, sumsq (fun a => (v a:ℝ)) σ ≤ sumsq (fun a => (v a:ℝ)) ρ) ∧
      (∀ i, load (fun a => (v a:ℝ)) σ i ≤ 7*k) ∧
      load (fun a => (v a:ℝ)) σ b = 7*k := by
  classical
  let P (r : ℕ) : Prop :=
    ∃ (v : Fin n → ℕ) (σ : Fin n → Fin m) (b : Fin m),
      ∑ a, v a = r ∧
      (∀ i, load (fun a => (v a:ℝ)) τ i < 6*k) ∧
      (∀ ρ : Fin n → Fin m, sumsq (fun a => (v a:ℝ)) σ ≤ sumsq (fun a => (v a:ℝ)) ρ) ∧
      7*k ≤ load (fun a => (v a:ℝ)) σ b
  have ne : (univ : Finset (Fin n → Fin m)).Nonempty := ⟨τ, mem_univ _⟩
  have existsP : ∃ r, P r := by
    obtain ⟨ρ,_,hρ⟩ := exists_min_image _ (sumsq (fun a => (w a:ℝ))) ne
    have hh := fun ξ => hρ ξ (mem_univ _)
    exact ⟨_,w,ρ,ρ j,rfl,ht,hh,(hf ρ hh).le⟩
  obtain ⟨v,σ,b,hsum,hc,ho,hb⟩ := Nat.find_spec existsP
  let x := fun a => (v a:ℝ)
  have bound (i : Fin m) : load x σ i ≤ 7*k := by
    by_contra! high
    have step : 7*(k:ℝ)+1 ≤ load x σ i := by
      unfold x at high ⊢
      rw [nat_load] at high ⊢
      exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast high :
        7*k < ∑ a, if σ a = i then v a else 0))
    obtain ⟨a,ha,hva⟩ := positive_job (w:=v) (σ:=σ) (i:=i)
      (by change 0 < load x σ i; linarith)
    let u : Fin n → ℕ := fun t => if t = a then v t - 1 else v t
    have hu : (fun t => (u t:ℝ)) = fun t => x t - if t = a then (1:ℝ) else 0 := by
      funext t
      by_cases e : t = a
      · subst t
        simp [u,x,Nat.cast_sub hva]
      · simp [u,x,e]
    have lesser : ∑ t, u t < Nat.find existsP := by
      rw [← hsum]
      refine sum_lt_sum (fun t _ => ?_) ⟨a,mem_univ _,?_⟩
      · dsimp [u]; split <;> omega
      · simp [u,Nat.sub_lt hva]
    obtain ⟨ρ,_,hρ⟩ := exists_min_image _ (sumsq (fun t => (u t:ℝ))) ne
    apply Nat.find_min existsP lesser
    refine ⟨u,ρ,ρ a,rfl,?_,fun ξ => hρ ξ (mem_univ _),?_⟩
    · intro l
      rw [hu,load_cut]
      have h := hc l
      change load x τ l < 6*k at h
      split <;> linarith
    · have h := hρ σ (mem_univ _)
      rw [hu,sq_cut,sq_cut,ha] at h
      rw [hu,load_cut,if_pos rfl]
      have h' : sumsq x σ ≤ sumsq x ρ := ho ρ
      linarith
  exact ⟨v,σ,b,hc,ho,bound,le_antisymm (bound b) hb⟩

/-- Common cells of two schedules may be treated as indivisible items.
This identity also applies to the two coordinate projections. -/
lemma lump {α : Type} [Fintype α] {m : ℕ} (p : α → ℕ)
    (σ τ : α → Fin m) (f : Fin m → Fin m → Fin m) (z : Fin m) :
    (∑ i, ∑ j, if f i j = z then
      (∑ a, if σ a = i ∧ τ a = j then p a else 0) else 0) =
    ∑ a, if f (σ a) (τ a) = z then p a else 0 := by
  have E (i j : Fin m) :
      (if f i j = z then (∑ a, if σ a = i ∧ τ a = j then p a else 0) else 0) =
      ∑ a, if σ a = i then (if τ a = j then (if f (σ a) (τ a) = z then p a else 0)
        else 0) else 0 := by
    have sub : (if f i j = z then (∑ a, if σ a = i ∧ τ a = j then p a else 0) else 0) =
        ∑ a, if f i j = z then (if σ a = i ∧ τ a = j then p a else 0) else 0 := by
      by_cases h : f i j = z <;> simp [h]
    rw [sub]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : σ a = i <;> by_cases q : τ a = j <;> simp [h,q]
  simp_rw [E]
  simp_rw [show ∀ i, (∑ j, ∑ a, if σ a = i then
      (if τ a = j then (if f (σ a) (τ a) = z then p a else 0) else 0) else 0) =
      (∑ a, if σ a = i then (if f (σ a) (τ a) = z then p a else 0) else 0) from
    fun i => by rw [sum_comm]; simp [sum_ite_irrel]]
  rw [sum_comm]
  simp

lemma compress {α : Type} [Fintype α] {m k : ℕ}
    (p : α → ℕ) (σ τ : α → Fin m) (b : Fin m)
    (ht : ∀ i, (∑ a, if τ a = i then p a else 0) < 6*k)
    (ho : ∀ ρ : α → Fin m, (∑ i, (∑ a, if σ a = i then p a else 0)^2) ≤
      ∑ i, (∑ a, if ρ a = i then p a else 0)^2)
    (hs : ∀ i, (∑ a, if σ a = i then p a else 0) ≤ 7*k)
    (hb : (∑ a, if σ a = b then p a else 0) = 7*k) :
    ∃ A : Fin m → Fin m → ℕ,
      (∀ j, (∑ i, A i j) < 6*k) ∧ (∀ i, (∑ j, A i j) ≤ 7*k) ∧
      (∑ j, A b j) = 7*k ∧
      ∀ f : Fin m → Fin m → Fin m,
        (∑ i, (∑ j, A i j)^2) ≤
          ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2 := by
  let A (i j : Fin m) := ∑ a, if σ a = i ∧ τ a = j then p a else 0
  have row (i : Fin m) : (∑ j, A i j) = ∑ a, if σ a = i then p a else 0 := by
    simpa [A,sum_ite_irrel] using lump p σ τ (fun r _ => r) i
  have col (j : Fin m) : (∑ i, A i j) = ∑ a, if τ a = j then p a else 0 := by
    simpa [A] using lump p σ τ (fun _ c => c) j
  refine ⟨A, fun j => (col j).trans_lt (ht j), fun i => (row i).trans_le (hs i),
    (row b).trans hb, fun f => ?_⟩
  have cells (y) : (∑ i, ∑ j, if f i j = y then A i j else 0) =
      ∑ a, if f (σ a) (τ a) = y then p a else 0 := lump p σ τ f y
  simp_rw [row,cells]
  exact ho (fun a => f (σ a) (τ a))

lemma discrete_matrix {r : ℝ} (hr : r ∈ ratios) (hgt : 7/6 < r) :
    ∃ (m k : ℕ) (b : Fin m) (A : Fin m → Fin m → ℕ), 0 < k ∧
      (∀ j, (∑ i, A i j) < 6*k) ∧ (∀ i, (∑ j, A i j) ≤ 7*k) ∧
      (∑ j, A b j) = 7*k ∧
      ∀ f : Fin m → Fin m → Fin m,
        (∑ i, (∑ j, A i j)^2) ≤
          ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2 := by
  obtain ⟨n,m,k,w,τ,j,hk,_,ht,hf⟩ := integer_witness hr hgt
  obtain ⟨v,σ,b,hc,ho,hs,hb⟩ := boundary τ w j ht hf
  simp only [sumsq, nat_load] at hc ho hs hb
  obtain ⟨A,cp,rs,bp,op⟩ := compress (k:=k) v σ τ b
    (by intro i; exact_mod_cast hc i) (by intro ρ; exact_mod_cast ho ρ)
    (by intro i; exact_mod_cast hs i) (by exact_mod_cast hb)
  exact ⟨m,k,b,A,hk,cp,rs,bp,op⟩

/-- Keeping a row unchanged extends a reassignment on the remaining machines. -/
lemma erase_opt {m : ℕ} (A : Fin (m+1) → Fin (m+1) → ℕ) (u : Fin (m+1))
    (hopt : ∀ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
        (∑ i, (∑ j, A i j)^2) ≤
          ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (g : Fin m → Fin (m+1) → Fin m) :
    (∑ i, (∑ j, A (u.succAbove i) j)^2) ≤
      ∑ y, (∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0)^2 := by
  let f (i j : Fin (m+1)) :=
    u.insertNth (α := fun _ => Fin (m+1)) u (fun t => u.succAbove (g t j)) i
  have own : (∑ i, ∑ j, if f i j = u then A i j else 0) = ∑ j, A u j := by
    rw [Fin.sum_univ_succAbove _ u]
    simp [f,Fin.succAbove_ne]
  have rest (y : Fin m) : (∑ i, ∑ j, if f i j = u.succAbove y then A i j else 0) =
      ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0 := by
    rw [Fin.sum_univ_succAbove _ u]
    simp [f,Fin.ne_succAbove, Fin.succAbove_inj]
  have h := hopt f
  rw [Fin.sum_univ_succAbove _ u, Fin.sum_univ_succAbove
    (fun y => (∑ i, ∑ j, if f i j = y then A i j else 0)^2) u, own] at h
  simp_rw [rest] at h
  exact Nat.le_of_add_le_add_left h

/-- If the survivors can be packed, compressing their two assignments
produces a strictly smaller integer matrix of the same kind. -/
lemma erase_matrix {m k : ℕ} (A : Fin (m+1) → Fin (m+1) → ℕ) (u b : Fin (m+1))
    (hne : b ≠ u) (hs : ∀ i, (∑ j, A i j) ≤ 7*k) (hb : (∑ j, A b j) = 7*k)
    (ho : ∀ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
        (∑ i, (∑ j, A i j)^2) ≤
          ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (g : Fin m → Fin (m+1) → Fin m)
    (hg : ∀ y, (∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) < 6*k) :
    ∃ (z : Fin m) (B : Fin m → Fin m → ℕ),
      (∀ j, (∑ i, B i j) < 6*k) ∧ (∀ i, (∑ j, B i j) ≤ 7*k) ∧
      (∑ j, B z j) = 7*k ∧
      ∀ f : Fin m → Fin m → Fin m,
        (∑ i, (∑ j, B i j)^2) ≤
          ∑ y, (∑ i, ∑ j, if f i j = y then B i j else 0)^2 := by
  obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hne
  let w (a : Fin m × Fin (m+1)) := A (u.succAbove a.1) a.2
  have row (i : Fin m) :
      (∑ a : Fin m × Fin (m+1), if a.1 = i then w a else 0) = ∑ j, A (u.succAbove i) j := by
    rw [Fintype.sum_prod_type]
    simp [w,sum_ite_irrel]
  refine ⟨z, compress w Prod.fst (fun a => g a.1 a.2) z ?_ ?_ ?_ ?_⟩
  · intro y
    rw [Fintype.sum_prod_type]
    exact hg y
  · intro ρ
    simp_rw [row, Fintype.sum_prod_type]
    exact erase_opt A u ho (fun i j => ρ (i,j))
  · intro i
    rw [row]
    exact hs _
  · rw [row,hb]

/-- After removing an ordinary row, the remainders of any two columns
must be too large to share one bin. This pays for both column deficits. -/
lemma two_columns {m k : ℕ} (A : Fin (m+1) → Fin (m+1) → ℕ)
    (hc : ∀ j, (∑ i, A i j) < 6*k) (u : Fin (m+1))
    (hmin : ∀ g : Fin m → Fin (m+1) → Fin m,
        ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0)
    (j l : Fin (m+1)) (hjl : j ≠ l) :
    A u j + A u l + (6*k - ∑ i, A i j) + (6*k - ∑ i, A i l) ≤ 6*k := by
  let R (t : Fin (m+1)) := ∑ i, A (u.succAbove i) t
  have E (t) : (∑ i, A i t) = A u t + R t := Fin.sum_univ_succAbove _ u
  obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hjl.symm
  let g (_ : Fin m) (t : Fin (m+1)) :=
    j.insertNth (α := fun _ => Fin m) z id t
  obtain ⟨y,hy⟩ := hmin g
  have h : (∑ i, ∑ t, if g i t = y then A (u.succAbove i) t else 0) =
      (if z = y then R j else 0) + R (j.succAbove y) := by
    have hrow (i) : (∑ t, if g i t = y then A (u.succAbove i) t else 0) =
        (if z = y then A (u.succAbove i) j else 0) + A (u.succAbove i) (j.succAbove y) := by
      rw [Fin.sum_univ_succAbove _ j]
      simp [g]
    simp_rw [hrow]
    rw [sum_add_distrib,sum_ite_irrel]
    simp [R]
  rw [h] at hy
  by_cases e : z = y
  · subst y
    rw [if_pos rfl] at hy
    have := hc j
    have := hc (j.succAbove z)
    have := E j
    have := E (j.succAbove z)
    omega
  · rw [if_neg e] at hy
    have := hc (j.succAbove y)
    have := E (j.succAbove y)
    omega

lemma two_slots {ι : Type} [DecidableEq ι] [Nontrivial ι] {s : Finset ι}
    (hs : s.card ≤ 2) : ∃ a b, a ≠ b ∧ s ⊆ {a,b} := by
  rcases Nat.lt_or_eq_of_le hs with h | h
  · by_cases he : s.card = 0
    · obtain ⟨a,b,hab⟩ := exists_pair_ne ι
      exact ⟨a,b,hab,by simp [card_eq_zero.mp he]⟩
    · obtain ⟨a,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
      obtain ⟨b,hb⟩ := exists_ne a
      exact ⟨a,b,hb.symm, by simp⟩
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
    exact ⟨a,b,hab,Subset.rfl⟩

lemma pair_charge {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (x d : ι → ℕ) {T : ℕ}
    (hp : ∀ j l : ι, j ≠ l → x j + x l + d j + d l ≤ T)
    (hs : (univ.filter fun j => 0 < x j).card ≤ 2) :
    (∑ j, x j) ≤ T ∧
    (∑ j, if 0 < x j then d j ^ 2 else 0) ≤ (T - ∑ j, x j)^2 := by
  obtain ⟨a,b,hab,hsub⟩ := two_slots hs
  have val (j : ι) (h : j ∉ ({a,b} : Finset ι)) : x j = 0 :=
    Nat.eq_zero_of_not_pos fun hpos => h (hsub (mem_filter.mpr ⟨mem_univ _,hpos⟩))
  have totals : (∑ j, x j) = x a + x b := by
    rw [← sum_subset (subset_univ ({a,b} : Finset ι)) (fun j _ => val j),sum_pair hab]
  have h := hp a b hab
  rw [totals]
  refine ⟨by omega,?_⟩
  rw [← sum_subset (subset_univ ({a,b} : Finset ι))
    (fun j _ hj => by simp [val j hj]), sum_pair hab]
  have e : d a + d b ≤ T - (x a + x b) := by omega
  refine le_trans (b:=(d a + d b)^2) ?_ (Nat.pow_le_pow_left e 2)
  split_ifs <;> nlinarith


/-- Any two unequal rows may exchange entries. A larger entry can
only have a smaller or equal complementary load. -/
lemma exchange {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    {b u : ι} (hbu : b ≠ u) (j l : ι) (hgt : A u l < A b j) :
    (∑ t, A b t) + A u l ≤ (∑ t, A u t) + A b j := by
  let f (i t : ι) := if i = b ∧ t = j then u else if i = u ∧ t = l then b else i
  let R (i) := ∑ t, A i t
  let V (y) := ∑ i, ∑ t, if f i t = y then A i t else 0
  let B := ∑ t ∈ univ.erase j, A b t
  let U := ∑ t ∈ univ.erase l, A u t
  have E (y : ι) : V y =
      (if u = y then A b j else 0) + (if b = y then B else 0) +
      ((if b = y then A u l else 0) + (if u = y then U else 0)) +
      (if y ≠ b ∧ y ≠ u then R y else 0) := by
    have rb : (∑ t, if f b t = y then A b t else 0) =
        (if u = y then A b j else 0) + (if b = y then B else 0) := by
      rw [← add_sum_erase _ _ (mem_univ j)]
      congr 1
      · simp [f]
      · by_cases h : b = y
        · rw [if_pos h]
          exact sum_congr rfl fun t ht => by simp [f,(mem_erase.mp ht).1,h]
        · rw [if_neg h]
          exact sum_eq_zero fun t ht => by simp [f,(mem_erase.mp ht).1,hbu,h]
    have ru : (∑ t, if f u t = y then A u t else 0) =
        (if b = y then A u l else 0) + (if u = y then U else 0) := by
      rw [← add_sum_erase _ _ (mem_univ l)]
      congr 1
      · simp [f,hbu.symm]
      · by_cases h : u = y
        · rw [if_pos h]
          exact sum_congr rfl fun t ht => by simp [f,(mem_erase.mp ht).1,h]
        · rw [if_neg h]
          exact sum_eq_zero fun t ht => by simp [f,(mem_erase.mp ht).1,hbu.symm,h]
    unfold V
    rw [← add_sum_erase _ _ (mem_univ b), rb,
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hbu.symm,mem_univ _⟩), ru, ← add_assoc]
    congr 1
    calc
      _ = ∑ i ∈ (univ.erase b).erase u, if i = y then R i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨iu,ib⟩ := mem_erase.mp hi
        simp [f,iu,(mem_erase.mp ib).1,R,sum_ite_irrel]
      _ = _ := by simp [sum_ite_eq', and_comm]
  have opt : (∑ i, (R i)^2) ≤ ∑ y, (V y)^2 := ho f
  have hb : R b = A b j + B := (add_sum_erase _ _ (mem_univ j)).symm
  have hu : R u = A u l + U := (add_sum_erase _ _ (mem_univ l)).symm
  have vb : V b = B + A u l := by simp [E,hbu.symm]
  have vu : V u = A b j + U := by simp [E,hbu]
  have other : (∑ i ∈ (univ.erase b).erase u, (V i)^2) =
      ∑ i ∈ (univ.erase b).erase u, (R i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨iu,ib⟩ := mem_erase.mp hi
    have neq := (mem_erase.mp ib).1
    simp [E,iu,neq,iu.symm,neq.symm]
  have um : u ∈ univ.erase b := mem_erase.mpr ⟨hbu.symm,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ _ um,
    ← add_sum_erase _ (fun i => (V i)^2) (mem_univ b),
    ← add_sum_erase _ (fun i => (V i)^2) um, other, hb,hu,vb,vu] at opt
  change R b + A u l ≤ R u + A b j
  rw [hb,hu]
  by_contra! h
  have bad : U < B := by omega
  zify at hgt bad opt
  nlinarith only [opt,mul_pos (sub_pos.mpr hgt) (sub_pos.mpr bad)]


lemma move_cell {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℕ)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (b u j : ι) (hj : 0 < A b j) :
    (∑ t, A b t) ≤ (∑ t, A u t) + A b j := by
  by_cases hbu : b = u
  · subst b; omega
  change b ≠ u at hbu
  let f (i t : ι) := if i = b ∧ t = j then u else i
  let R (i) := ∑ t, A i t
  let V (y) := ∑ i, ∑ t, if f i t = y then A i t else 0
  let B := ∑ t ∈ univ.erase j, A b t
  have E (y : ι) : V y =
      (if u = y then A b j else 0) + (if b = y then B else 0) +
      (if y ≠ b then R y else 0) := by
    unfold V
    rw [← add_sum_erase _ _ (mem_univ b)]
    congr 1
    · rw [← add_sum_erase _ _ (mem_univ j)]
      congr 1
      · simp [f]
      · by_cases h : b = y
        · rw [if_pos h]
          exact sum_congr rfl fun t ht => by simp [f,(mem_erase.mp ht).1,h]
        · rw [if_neg h]
          exact sum_eq_zero fun t ht => by simp [f,(mem_erase.mp ht).1,h]
    · calc
        _ = ∑ i ∈ univ.erase b, if i = y then R i else 0 := by
          refine sum_congr rfl fun i hi => ?_
          simp [f,(mem_erase.mp hi).1,R,sum_ite_irrel]
        _ = _ := by simp
  have opt : (∑ i, (R i)^2) ≤ ∑ y, (V y)^2 := ho f
  have hb : R b = A b j + B := (add_sum_erase _ _ (mem_univ j)).symm
  have vb : V b = B := by simp [E,hbu.symm]
  have vu : V u = A b j + R u := by simp [E,hbu,hbu.symm]
  have other : (∑ i ∈ (univ.erase b).erase u, (V i)^2) =
      ∑ i ∈ (univ.erase b).erase u, (R i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨iu,ib⟩ := mem_erase.mp hi
    have neq := (mem_erase.mp ib).1
    simp [E,neq,iu.symm,neq.symm]
  have um : u ∈ univ.erase b := mem_erase.mpr ⟨hbu.symm,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ _ um,
    ← add_sum_erase _ (fun i => (V i)^2) (mem_univ b),
    ← add_sum_erase _ (fun i => (V i)^2) um, other,hb,vb,vu] at opt
  change R b ≤ R u + A b j
  rw [hb]
  by_contra! h
  have bad : R u < B := by omega
  nlinarith only [opt,Nat.mul_lt_mul_of_pos_left bad hj]

lemma change_columns {ι : Type} [Fintype ι] [DecidableEq ι]
    (x g : ι → ℕ) (j l : ι) :
    (∑ t, g t * ((if t = j then 0 else x t) + (if t = l then x j else 0))) =
      ∑ t, (if t = j then g l else g t) * x t := by
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [← add_sum_erase univ (fun t => (if t = j then g l else g t) * x t) (mem_univ j)]
  rw [if_pos rfl, add_comm]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ j), if_pos rfl,zero_add]
  exact sum_congr rfl fun t ht => by simp [(mem_erase.mp ht).1]

/-- Merging two occupied cells in the same row preserves the optimum.
The move is available whenever the receiving column has enough slack. -/
lemma merge_smaller {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : ι → ι → ℕ) (hc : ∀ j, (∑ i, A i j) < T)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (u j l : ι) (hne : j ≠ l) (hj : 0 < A u j) (hl : 0 < A u l)
    (fits : (∑ i, A i l) + A u j < T) :
    ∃ B : ι → ι → ℕ, (∀ t, (∑ i, B i t) < T) ∧
      (∀ i, (∑ t, B i t) = ∑ t, A i t) ∧
      (∀ f : ι → ι → ι, (∑ i, (∑ t, B i t)^2) ≤
        ∑ y, (∑ i, ∑ t, if f i t = y then B i t else 0)^2) ∧
      (∑ i, ∑ t, if 0 < B i t then 1 else 0 : ℕ) <
        ∑ i, ∑ t, if 0 < A i t then 1 else 0 := by
  let B (i t : ι) := if i = u then
    (if t = j then 0 else A i t) + (if t = l then A i j else 0) else A i t
  have E (i) (g : ι → ℕ) : (∑ t, g t * B i t) =
      ∑ t, (if i = u ∧ t = j then g l else g t) * A i t := by
    by_cases h : i = u
    · subst i
      simpa only [B,if_pos rfl,true_and] using change_columns (A u) g j l
    · simp [B,h]
  have equal (i) : (∑ t, B i t) = ∑ t, A i t := by
    simpa using E i (fun _ => 1)
  have le (i t) : (if 0 < B i t then 1 else 0 : ℕ) ≤ if 0 < A i t then 1 else 0 := by
    by_cases e : i = u
    · subst i
      by_cases d : t = l
      · subst t
        rw [if_pos hl]
        split <;> decide
      · simp only [B,if_pos rfl,d,if_false,add_zero]
        split_ifs <;> omega
    · simp [B,e]
  refine ⟨B,?_,equal,?_,?_⟩
  · intro t
    by_cases h : t = l
    · subst t
      have e : (∑ i, B i l) = (∑ i, A i l) + A u j := by
        rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ (fun i => A i l) (mem_univ u)]
        have rest : (∑ i ∈ univ.erase u, B i l) = ∑ i ∈ univ.erase u, A i l :=
          sum_congr rfl fun i hi => by simp [B,(mem_erase.mp hi).1]
        rw [rest]
        simp [B,hne.symm,add_assoc,add_comm]
      rw [e]
      exact fits
    · refine lt_of_le_of_lt (sum_le_sum (fun i _ => ?_)) (hc t)
      simp only [B,h,if_false,add_zero]
      split_ifs <;> omega
  · intro f
    let F (i t : ι) := if i = u ∧ t = j then f i l else f i t
    have e (i y) : (∑ t, if f i t = y then B i t else 0) =
        ∑ t, if F i t = y then A i t else 0 := by
      have h := E i (fun t => if f i t = y then 1 else 0)
      simp only [ite_mul,one_mul,zero_mul] at h
      rw [h]
      exact sum_congr rfl fun t _ => by by_cases h : i = u ∧ t = j <;> simp [F,h]
    simp_rw [equal,e]
    exact ho F
  · apply sum_lt_sum (fun i _ => sum_le_sum (fun t _ => le i t))
    refine ⟨u,mem_univ _,sum_lt_sum (fun t _ => le u t) ⟨j,mem_univ _,?_⟩⟩
    simp [B,hne,hj]


/-- In a smallest example, deleting any unmarked row leaves a set of
items which cannot fit on one fewer machine. -/
lemma sparse_matrix {r : ℝ} (hr : r ∈ ratios) (hgt : 7/6 < r) :
    ∃ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ), 0 < k ∧
      (∀ j, (∑ i, A i j) < 6*k) ∧ (∀ i, (∑ j, A i j) ≤ 7*k) ∧
      (∑ j, A b j) = 7*k ∧
      (∀ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
        (∑ i, (∑ j, A i j)^2) ≤
          ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) ∧
      (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ (∑ t, A t l) + A i j) ∧
      ∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
        ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0 := by
  classical
  let V (t : ℕ) := ∃ (k : ℕ) (b : Fin t) (A : Fin t → Fin t → ℕ), 0 < k ∧
      (∀ j, (∑ i, A i j) < 6*k) ∧ (∀ i, (∑ j, A i j) ≤ 7*k) ∧
      (∑ j, A b j) = 7*k ∧
      ∀ f : Fin t → Fin t → Fin t, (∑ i, (∑ j, A i j)^2) ≤
        ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2
  have nonempty : ∃ t, V t := discrete_matrix hr hgt
  have h := Nat.find_spec nonempty
  generalize he : Nat.find nonempty = t at h
  cases t with
  | zero =>
    obtain ⟨_,b,_⟩ := h
    exact Fin.elim0 b
  | succ m =>
    let S (d : ℕ) := ∃ (k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
      (∑ i, ∑ t, if 0 < A i t then 1 else 0 : ℕ) = d ∧
      0 < k ∧ (∀ j, (∑ i, A i j) < 6*k) ∧ (∀ i, (∑ j, A i j) ≤ 7*k) ∧
      (∑ j, A b j) = 7*k ∧
      ∀ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
        (∑ i, (∑ j, A i j)^2) ≤ ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2
    have sex : ∃ d, S d := by
      obtain ⟨k,b,A,hk,hc,hs,hb,ho⟩ := h
      exact ⟨_,k,b,A,rfl,hk,hc,hs,hb,ho⟩
    obtain ⟨k,b,A,hd,hk,hc,hs,hb,ho⟩ := Nat.find_spec sex
    refine ⟨m,k,b,A,hk,hc,hs,hb,ho,?_,?_⟩
    · intro i j l hne hj hl
      by_contra! hfit
      obtain ⟨B,hc',rows,ho',lt⟩ := merge_smaller A hc ho i j l hne hj hl hfit
      rw [hd] at lt
      exact Nat.find_min sex lt ⟨k,b,B,rfl,hk,hc',fun z => (rows z).trans_le (hs z),
        (rows b).trans hb,ho'⟩
    intro u hne g
    by_contra! hsmall
    obtain ⟨z,B,bc,bs,bz,bo⟩ := erase_matrix A u b hne hs hb ho g hsmall
    exact Nat.find_min nonempty (m:=m) (by omega) ⟨k,z,B,hk,bc,bs,bz,bo⟩

lemma shift_squares {ι : Type} [Fintype ι] (R s : ι → ℕ) {T : ℕ}
    (h : ∀ i, s i + R i = T ∨ s i + T = R i) :
    (∑ i, s i ^ 2) + 2*T*(∑ i, R i) = (∑ i, R i ^ 2) + ∑ _i : ι, T^2 := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases h i with he | he
  · rw [← he]; ring
  · rw [← he]; ring

/-- A column without an ordinary entry is called isolated. If all the ordinary
rows meet at most two bins, comparison with the column schedule forces an
isolated column with at least k units of slack.

The charging argument uses the two-column idea in LTS team note 3418664
by vavo. The estimate below allows singleton rows and repeated job sizes. -/
lemma isolated {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {k : ℕ} (hk : 0 < k)
    (A : ι → ι → ℕ) (b : ι)
    (hc : ∀ j, (∑ i, A i j) < 6*k) (hb : (∑ j, A b j) = 7*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (hp : ∀ i, b ≠ i → ∀ j l : ι, j ≠ l →
      A i j + A i l + (6*k - ∑ t, A t j) + (6*k - ∑ t, A t l) ≤ 6*k)
    (hs : ∀ i, b ≠ i → (univ.filter fun j => 0 < A i j).card ≤ 2) :
    ∃ c, (∀ i, b ≠ i → A i c = 0) ∧ A b c ≤ 5*k := by
  let R (i) := ∑ t, A i t
  let C (j) := ∑ t, A t j
  let d (j) := 6*k - C j
  let s (i) := if b = i then k else 6*k - R i
  have pair (i) (hi : b ≠ i) : R i ≤ 6*k ∧
      (∑ j, if 0 < A i j then d j ^ 2 else 0) ≤ (6*k - R i)^2 :=
    pair_charge (A i) d (hp i hi) (hs i hi)
  have st : (∑ i, s i ^ 2) ≤ ∑ j, d j ^ 2 := by
    have load_eq : ∑ i, R i = ∑ j, C j := sum_comm
    have comp : (∑ i, R i ^ 2) ≤ ∑ j, C j ^ 2 := by
      simpa [R,C] using ho (fun _ j => j)
    have one : ∀ i, s i + R i = 6*k ∨ s i + 6*k = R i := by
      intro i
      by_cases h : b = i
      · subst i; right; simp [s,R,hb]; omega
      · left; simp [s,h,Nat.sub_add_cancel (pair i h).1]
    have two : ∀ j, d j + C j = 6*k ∨ d j + 6*k = C j :=
      fun j => Or.inl (Nat.sub_add_cancel (hc j).le)
    have h := shift_squares R s one
    have e := shift_squares C d two
    rw [load_eq] at h
    omega
  let pay (i j) := if b = i then 0 else if 0 < A i j then d j ^ 2 else 0
  have row : (∑ i, ∑ j, pay i j) + k^2 ≤ ∑ i, s i ^ 2 := by
    have local_bound (i : ι) :
        (∑ j, pay i j) + (if b = i then k^2 else 0) ≤ s i ^ 2 := by
      by_cases h : b = i
      · simp [pay,s,h]
      · simpa [pay,s,h] using (pair i h).2
    simpa [sum_add_distrib] using sum_le_sum (s:=univ) (fun i _ => local_bound i)
  by_contra! h
  obtain ⟨c,_,best⟩ := exists_max_image univ (A b) ⟨b,mem_univ _⟩
  have col (j : ι) :
      d j ^ 2 ≤ (∑ i, pay i j) + if j = c then (k-1)^2 else 0 := by
    by_cases empty : ∀ i, b ≠ i → A i j = 0
    · have large := h j empty
      have eq : j = c := by
        by_contra ne
        have hle : A b j + A b c ≤ ∑ t, A b t := by
          rw [← sum_pair (f:=A b) ne]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        have := best j (mem_univ _)
        omega
      have small : d j ≤ k-1 := by
        have hit : A b j ≤ C j :=
          single_le_sum (f:=fun i => A i j) (fun _ _ => Nat.zero_le _) (mem_univ b)
        unfold d
        omega
      rw [if_pos eq]
      exact le_trans (Nat.pow_le_pow_left small 2) (Nat.le_add_left _ _)
    · push Not at empty
      obtain ⟨i,hi,hit⟩ := empty
      have one : pay i j ≤ ∑ t, pay t j :=
        single_le_sum (f:=fun t => pay t j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [show pay i j = d j ^ 2 by simp [pay,hi,Nat.pos_of_ne_zero hit]] at one
      exact one.trans (Nat.le_add_right _ _)
  have total := sum_le_sum (s:=univ) (fun j _ => col j)
  rw [sum_add_distrib, sum_comm (f:=fun j i => pay i j)] at total
  simp only [sum_ite_eq', mem_univ, if_true] at total
  have lt : (k-1)^2 < k^2 := by
    have := Nat.sub_lt hk (by decide : 0 < 1)
    nlinarith
  omega

lemma peak_packets {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (A : ι → ι → ℕ) (b : ι)
    (hc : ∀ j, (∑ i, A i j) < 6*k) (hb : (∑ j, A b j) = 7*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) :
    (∀ j, 0 < A b j → k < A b j) ∧
    2 ≤ (univ.filter fun j => 0 < A b j).card ∧
    (univ.filter fun j => 0 < A b j).card ≤ 6 := by
  obtain ⟨u,hu⟩ : ∃ u, (∑ j, A u j) < 6*k := by
    by_contra! h
    have low := sum_le_sum (s:=univ) (fun i _ => h i)
    have high := sum_lt_sum (s:=univ) (fun j _ => (hc j).le) ⟨b,mem_univ _,hc b⟩
    rw [sum_comm] at high
    exact (not_lt.mpr low) high
  have large (j) (hj : 0 < A b j) : k < A b j := by
    have := move_cell A ho b u j hj
    omega
  let s := univ.filter fun j => 0 < A b j
  have total : ∑ j ∈ s, A b j = 7*k := by
    rw [← hb]
    exact sum_subset (subset_univ _) fun j _ hj =>
      Nat.eq_zero_of_not_pos fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨large,?_,?_⟩
  · have le : (∑ j ∈ s, A b j) ≤ ∑ _j ∈ s, 6*k := by
      exact sum_le_sum fun j _ => le_trans
        (single_le_sum (f:=fun i => A i j) (fun _ _ => Nat.zero_le _) (mem_univ b)) (hc j).le
    rw [total, sum_const, smul_eq_mul] at le
    change 2 ≤ s.card
    by_contra! h
    have := Nat.mul_le_mul_right (6*k) (show s.card ≤ 1 by omega)
    omega
  · have le : (∑ _j ∈ s, (k+1)) ≤ ∑ j ∈ s, A b j :=
      sum_le_sum fun j hj => large j (mem_filter.mp hj).2
    rw [total,sum_const,smul_eq_mul] at le
    change s.card ≤ 6
    by_contra! h
    have := Nat.mul_le_mul_right (k+1) (show 7 ≤ s.card by omega)
    omega

lemma sum_two {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℕ)
    {a b : ι} (h : a ≠ b) (hs : (univ.filter fun j => 0 < x j) ⊆ {a,b}) :
    ∑ j, x j = x a + x b := by
  rw [← sum_pair (f:=x) h]
  exact (sum_subset (subset_univ _) fun j _ hj =>
    Nat.eq_zero_of_not_pos fun hp => hj (hs (mem_filter.mpr ⟨mem_univ _,hp⟩))).symm

/-- An isolated column with at least k slack forces every ordinary pair
to consist of two items of size at least 2k. Maximal compression forces
the peak to be a pair too. There are then too few slots in the columns. -/
lemma mixed_rows {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {k : ℕ} (hk : 0 < k)
    (A : ι → ι → ℕ) (b : ι)
    (hc : ∀ j, (∑ i, A i j) < 6*k) (hb : (∑ j, A b j) = 7*k)
    (ho : ∀ f : ι → ι → ι, (∑ i, (∑ j, A i j)^2) ≤
      ∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2)
    (hp : ∀ i, b ≠ i → ∀ j l : ι, j ≠ l →
      A i j + A i l + (6*k - ∑ t, A t j) + (6*k - ∑ t, A t l) ≤ 6*k)
    (hmerge : ∀ i j l, j ≠ l → 0 < A i j → 0 < A i l →
      6*k ≤ (∑ t, A t l) + A i j) :
    ∃ i, b ≠ i ∧ 3 ≤ (univ.filter fun j => 0 < A i j).card := by
  by_contra! h
  have small (i) (hi : b ≠ i) : (univ.filter fun j => 0 < A i j).card ≤ 2 :=
    Nat.le_of_lt_succ (h i hi)
  obtain ⟨c,empty,hcsmall⟩ := isolated hk A b hc hb ho hp small
  have ec : (∑ i, A i c) = A b c := by
    exact sum_eq_single b (fun i _ hi => empty i hi.symm) (by simp)
  have short (i) (hi : b ≠ i) (j) : A i j < A b c := by
    obtain ⟨l,hl⟩ : ∃ l, l ≠ c ∧ A i j ≤ A i l := by
      by_cases hj : j = c
      · obtain ⟨l,hl⟩ := exists_ne c
        exact ⟨l,hl,by rw [hj,empty i hi]; exact Nat.zero_le _⟩
      · exact ⟨j,hj,le_rfl⟩
    have := hp i hi l c hl.1
    have := hc l
    omega
  have ordinary (i) (hi : b ≠ i) :
      ∃ x y, x ≠ y ∧ 2*k ≤ A i x ∧ 2*k ≤ A i y := by
    obtain ⟨x,y,hxy,cover⟩ := two_slots (small i hi)
    have eq := sum_two (A i) hxy cover
    have := exchange A ho hi c x (short i hi x)
    have := exchange A ho hi c y (short i hi y)
    exact ⟨x,y,hxy,by omega,by omega⟩
  obtain ⟨u,hu⟩ := exists_ne b
  obtain ⟨x,_,_,hx,_⟩ := ordinary u hu.symm
  have big : 2*k ≤ A b c := hx.trans (short _ hu.symm x).le
  obtain ⟨heavy,two,_⟩ := peak_packets hk A b hc hb ho
  obtain ⟨j,hj,jc⟩ := exists_mem_ne (s:=univ.filter fun t => 0 < A b t) two c
  have hjp := (mem_filter.mp hj).2
  have packed := hmerge b j c jc hjp (by omega)
  have cover : (univ.filter fun t => 0 < A b t) ⊆ {j,c} := by
    intro l hl
    by_contra hne
    simp only [mem_insert,mem_singleton,not_or] at hne
    have huge := heavy l (mem_filter.mp hl).2
    have three : A b l + (A b j + A b c) ≤ ∑ t, A b t := by
      have out : l ∉ ({j,c} : Finset ι) := by simp [hne.1,hne.2]
      rw [← sum_pair (f:=A b) jc, ← sum_insert out]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    omega
  have peak := sum_two (A b) jc cover
  have allpairs (i) : ∃ x y, x ≠ y ∧ 2*k ≤ A i x ∧ 2*k ≤ A i y := by
    by_cases hi : b = i
    · subst i; exact ⟨j,c,jc,by omega,big⟩
    · exact ordinary _ hi
  let score (i t) := if 2*k ≤ A i t then 1 else 0
  have rows (i) : 2 ≤ ∑ t, score i t := by
    obtain ⟨a,d,had,ha,hd⟩ := allpairs i
    have le : (∑ t ∈ ({a,d} : Finset ι), score i t) ≤ ∑ t, score i t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    simpa [sum_pair had,score,ha,hd] using le
  have cols (t) : (∑ i, score i t) ≤ 2 := by
    have mul : 2*k*(∑ i, score i t) ≤ ∑ i, A i t := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      dsimp [score]
      split
      · next hpos => simpa using hpos
      · simp
    have := hc t
    by_contra! hi
    have := Nat.mul_le_mul_left (2*k) (show 3 ≤ ∑ i, score i t from hi)
    omega
  have fewer : (∑ i, score i c) < 2 := by
    rw [sum_eq_single b]
    · simp [score,big]
    · intro i _ hi
      simp [score,empty i hi.symm,show ¬ 2*k ≤ 0 by omega]
    · simp
  have lower := sum_le_sum (s:=univ) fun i _ => rows i
  have upper := sum_lt_sum (s:=univ) (fun t _ => cols t) ⟨c,mem_univ _,fewer⟩
  rw [sum_comm] at upper
  exact not_lt_of_ge lower upper

/-- A pair with a job at most one third of the reference capacity. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 2 → (∃ j, 0 < A b j ∧ A b j ≤ 2*k) →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- A pair with both jobs above one third of the reference capacity. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 2 → (∀ j, 0 < A b j → 2*k < A b j) →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- A peak consisting of three jobs. -/
def H3 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    (S b).card = 3 →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

/-- A peak consisting of four, five or six jobs. -/
def H4 : Prop :=
  ∀ (m k : ℕ) (b : Fin (m+1)) (A : Fin (m+1) → Fin (m+1) → ℕ),
    let R i := ∑ j, A i j
    let C j := ∑ i, A i j
    let S i := univ.filter fun j => 0 < A i j
    0 < k → (∀ j, C j < 6*k) → (∀ i, R i ≤ 7*k) → R b = 7*k →
    (∀ i j l, j ≠ l → 0 < A i j → 0 < A i l → 6*k ≤ C l + A i j) →
    (∀ u, b ≠ u → ∀ g : Fin m → Fin (m+1) → Fin m,
      ∃ y, 6*k ≤ ∑ i, ∑ j, if g i j = y then A (u.succAbove i) j else 0) →
    (∀ i, b ≠ i → ∀ j l, j ≠ l →
      A i j + A i l + (6*k - C j) + (6*k - C l) ≤ 6*k) →
    (∀ i u j, 0 < A i j → R i ≤ R u + A i j) →
    (∀ i u, i ≠ u → ∀ j l, A u l < A i j → R i + A u l ≤ R u + A i j) →
    (∀ j, 0 < A b j → k < A b j) → (∃ i, b ≠ i ∧ 3 ≤ (S i).card) →
    4 ≤ (S b).card → (S b).card ≤ 6 →
    ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (R i)^2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_249345_c2.main := by
  intro h1 h2 h3 h4
  refine ⟨?_,fun x hx => lower_bound x hx⟩
  intro r hr
  by_contra! hgt
  obtain ⟨m,k,b,A,hk,hc,hs,hb,ho,hmerge,hdel⟩ := sparse_matrix hr hgt
  obtain ⟨heavy,two,six⟩ := peak_packets hk A b hc hb ho
  have hn := two.trans (card_le_univ _)
  rw [Fintype.card_fin] at hn
  let _ : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr hn
  have hp := fun u h => two_columns A hc u (hdel u h)
  have hm := mixed_rows hk A b hc hb ho hp hmerge
  have mv := move_cell A ho
  have ex := fun i u (hi : i ≠ u) => exchange A ho hi
  suffices ∃ f : Fin (m+1) → Fin (m+1) → Fin (m+1),
      (∑ y, (∑ i, ∑ j, if f i j = y then A i j else 0)^2) < ∑ i, (∑ j, A i j)^2 by
    obtain ⟨f,h⟩ := this
    exact (not_lt.mpr (ho f)) h
  let d := (univ.filter fun j => 0 < A b j).card
  by_cases h : d = 2
  · by_cases small : ∃ j, 0 < A b j ∧ A b j ≤ 2*k
    · exact h1 m k b A hk hc hs hb hmerge hdel hp mv ex heavy hm h small
    · push Not at small
      exact h2 m k b A hk hc hs hb hmerge hdel hp mv ex heavy hm h small
  by_cases ht : d = 3
  · exact h3 m k b A hk hc hs hb hmerge hdel hp mv ex heavy hm ht
  · have hd : 4 ≤ d := by change 2 ≤ d at two; omega
    exact h4 m k b A hk hc hs hb hmerge hdel hp mv ex heavy hm hd six

end OMA.R_mo_249345_c2_R1
