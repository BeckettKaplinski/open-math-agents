import OMAReductions.R_oeis_a397826_R1_H1_R1
import Mathlib

-- Credit: @kumagi

namespace OMA.R_oeis_a397826_R1_H1_R1_H1_R1

open OMA.S_oeis_a397826
open OMA.R_oeis_a397826_R1_H1_R1

/-!
# Prime powers on the greedy hexagon spiral

We prove H1 below outright. H2 concerns just divisibility in the range,
with no reference to the neighbourhoods or the order of the spiral.
-/

/-- Every prime power appears, with a linear bound on the first index. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 0 < k → ∃ i ≤ p^k - 2 + 6 * (p^k / p - 1), b i = p^k

/-- Coprime labels have a common multiple among the labels. -/
def H2 : Prop :=
  ∀ i j : ℕ, (b i).Coprime (b j) → ∃ t, b i * b j ∣ b t

lemma extend (k : ℕ) : moves (k+1) = moves k ++ ringMoves (k+1) := by
  simp [moves, List.range_succ]

lemma ring_length (k : ℕ) : (ringMoves (k+1)).length = 6*k+6 := by
  simp [ringMoves]
  omega

lemma center (k : ℕ) : (moves k).sum = ((k:ℤ)+1, -(k:ℤ)) := by
  induction k with
  | zero => simp [moves]
  | succ k ih =>
    rw [extend, List.sum_append, ih]
    ext <;> simp [ringMoves, List.sum_replicate] <;> ring

lemma length_lower (k : ℕ) : k+1 ≤ (moves k).length := by
  induction k with
  | zero => decide
  | succ k ih => rw [extend, List.length_append, ring_length]; omega

lemma truncate (k n : ℕ) (hk : k ≤ n) (hn : n ≤ (moves k).length) :
    (moves n).take n = (moves k).take n := by
  suffices ∀ m ≥ k, (moves m).take n = (moves k).take n from this n hk
  intro m hm
  have mono : ∀ a ≥ k, (moves k).length ≤ (moves a).length := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => rw [extend, List.length_append]; omega
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [extend, List.take_append_of_le_length (hn.trans (mono m hm)), ih]

lemma locate (n : ℕ) (h : 0 < n) :
    ∃ k t : ℕ, n = (moves k).length + t ∧ t < 6*k+6 ∧
      pos n = ((k:ℤ)+1,-(k:ℤ)) + ((ringMoves (k+1)).take t).sum := by
  have ex : ∃ l, n < (moves l).length := ⟨n,length_lower n⟩
  have h₁ := Nat.find_spec ex
  have h₂ := @Nat.find_min _ _ ex
  cases eq : Nat.find ex with
  | zero =>
    rw [eq] at h₁
    change n < 1 at h₁
    omega
  | succ k =>
    have lo := le_of_not_gt (h₂ (m := k) (by omega))
    rw [eq] at h₁
    have hk := length_lower k
    refine ⟨k,n-(moves k).length,by omega,?_,?_⟩
    · rw [extend, List.length_append, ring_length] at h₁
      omega
    · unfold pos
      rw [truncate (k+1) n (by omega) h₁.le, extend, List.take_append,
          List.take_of_length_le lo, List.sum_append, center]

set_option maxHeartbeats 700000 in
lemma offset (k t : ℕ) (ht : t < 6*k+6) (x y : ℤ)
    (e : (x,y) = ((k:ℤ)+1,-(k:ℤ)) + ((ringMoves (k+1)).take t).sum) :
    (x = k+1 ∧ y = (t:ℤ)-k ∧ t ≤ k) ∨
    (x = 2*(k:ℤ)+1-t ∧ y = (t:ℤ)-k ∧ k ≤ t ∧ t ≤ 2*k+1) ∨
    (x = 2*(k:ℤ)+1-t ∧ y = (k:ℤ)+1 ∧ 2*k+1 ≤ t ∧ t ≤ 3*k+2) ∨
    (x = -(k:ℤ)-1 ∧ y = 4*(k:ℤ)+3-t ∧ 3*k+2 ≤ t ∧ t ≤ 4*k+3) ∨
    (x = (t:ℤ)-5*k-4 ∧ y = 4*(k:ℤ)+3-t ∧ 4*k+3 ≤ t ∧ t ≤ 5*k+4) ∨
    (x = (t:ℤ)-5*k-4 ∧ y = -(k:ℤ)-1 ∧ 5*k+4 ≤ t) := by
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  simp only [ringMoves, Nat.add_sub_cancel, List.take_append, List.length_append,
    List.length_replicate, List.take_replicate, List.sum_append, List.sum_replicate] at hx hy
  have last : t - (k+(k+1)+(k+1)+(k+1)+(k+1)+(k+1)) = 0 := by omega
  simp [last] at hx hy
  by_cases h₁ : t ≤ k
  · left; simp (disch := omega) only [min_eq_left] at hx hy; omega
  right
  by_cases h₂ : t ≤ 2*k+1
  · left; simp (disch := omega) only [min_eq_left, min_eq_right] at hx hy; omega
  right
  by_cases h₃ : t ≤ 3*k+2
  · left; simp (disch := omega) only [min_eq_left, min_eq_right] at hx hy; omega
  right
  by_cases h₄ : t ≤ 4*k+3
  · left; simp (disch := omega) only [min_eq_left, min_eq_right] at hx hy; omega
  right
  by_cases h₅ : t ≤ 5*k+4
  · left; simp (disch := omega) only [min_eq_left, min_eq_right] at hx hy; omega
  right; simp (disch := omega) only [min_eq_left, min_eq_right] at hx hy; omega

lemma noncenter (n : ℕ) (h : 0 < n) : pos n ≠ (0,0) := by
  intro e
  obtain ⟨k,t,_,ht,hp⟩ := locate n h
  rw [e] at hp
  have := offset k t ht 0 0 hp
  omega

lemma spiral_inj : Function.Injective pos := by
  intro i j eq
  by_cases hi : i = 0
  · subst i
    by_contra hj
    exact noncenter j (by omega) eq.symm
  by_cases hj : j = 0
  · subst j
    exact False.elim (noncenter i (by omega) eq)
  obtain ⟨k,t,hi',ht,hp⟩ := locate i (by omega)
  obtain ⟨l,u,hj',hu,hq⟩ := locate j (by omega)
  rw [← eq] at hq
  have hs := offset k t ht (pos i).1 (pos i).2 hp
  have hr := offset l u hu (pos i).1 (pos i).2 hq
  have same : k = l ∧ t = u := by omega
  rw [hi',hj',same.1,same.2]

lemma used (m n : ℕ) : m ∈ tab n ↔ ∃ j < n, b j = m := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
    have l := hj.trans_eq (prefix_length n)
    exact ⟨j,l,by rw [← prefix_value j n l, List.getD_eq_getElem _ _ hj, eq]⟩
  · rintro ⟨j,hj,rfl⟩
    have l : j < (tab n).length := by rw [prefix_length]; exact hj
    rw [← prefix_value j n hj, List.getD_eq_getElem _ _ l]
    exact List.getElem_mem l

lemma greedy {n : ℕ} (hn : n ≠ 0) :
    b n = sInf {m : ℕ | 2 < m ∧ (∀ j < n, b j ≠ m) ∧
      ∀ j < n, Adj (pos j) (pos n) → m.Coprime (b j)} := by
  conv => lhs; unfold b
  rw [tab, if_neg hn, List.getD_append_right _ _ _ _ (by rw [prefix_length])]
  simp only [prefix_length, Nat.sub_self, List.getD_cons_zero]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, used, not_exists, not_and]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [prefix_value j n hj]

lemma legal (n : ℕ) : 2 ≤ b n ∧ (∀ j < n, b j ≠ b n) ∧
    ∀ j < n, Adj (pos j) (pos n) → (b n).Coprime (b j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; exact ⟨le_rfl,fun _ h => by omega,fun _ h => by omega⟩
    let s := {m : ℕ | 2 < m ∧ (∀ j < n, b j ≠ m) ∧
      ∀ j < n, Adj (pos j) (pos n) → m.Coprime (b j)}
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup b + 3)
    have lt (j : ℕ) (hj : j < n) : b j < p := by
      have hb := Finset.le_sup (f := b) (Finset.mem_range.mpr hj)
      omega
    have hs : s.Nonempty := by
      refine ⟨p, by omega, fun j hj => (lt j hj).ne, ?_⟩
      intro j hj _
      have hpos := (ih j hj).1
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (lt j hj))
    have mem : b n ∈ s := by rw [greedy hz]; exact Nat.sInf_mem hs
    exact ⟨mem.1.le,mem.2⟩

lemma distinct : Function.Injective b := by
  intro i j e
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((legal j).2.1 i lt e).elim
  · exact eq
  · exact ((legal i).2.1 j gt e.symm).elim

lemma divisor_closed (i m : ℕ) (hm : 2 ≤ m) (hd : m ∣ b i) : ∃ j ≤ i, b j = m := by
  by_cases he : m = 2
  · exact ⟨0,Nat.zero_le _,he.symm⟩
  have le := Nat.le_of_dvd (show 0 < b i by have := (legal i).1; omega) hd
  by_cases eq : b i = m
  · exact ⟨i,le_rfl,eq⟩
  have ni : i ≠ 0 := by
    intro h
    subst i
    change m ≤ 2 at le
    omega
  by_contra! missing
  have hle : b i ≤ m := by
    rw [greedy ni]
    apply Nat.sInf_le
    exact ⟨by omega, fun j hj => missing j hj.le,
      fun j hj adj => ((legal i).2.2 j hj adj).of_dvd_left hd⟩
  omega

/-- When a power is still missing, every term not below it must be
blocked by an earlier multiple of the underlying prime. That blocker
is itself below the missing power, since its neighbours were clear. -/
lemma charge {n p k : ℕ} (hp : p.Prime) (hm : 2 < p^k)
    (miss : ∀ i < n, b i ≠ p^k) (i : ℕ) (hi : i < n) :
    b i < p^k ∨ ∃ j < i, Adj (pos j) (pos i) ∧ p ∣ b j ∧ b j < p^k := by
  have small (r : ℕ) (hr : r < n)
      (clear : ∀ j < r, Adj (pos j) (pos r) → ¬ p ∣ b j) : b r < p^k := by
    by_cases hz : r = 0
    · subst r; exact hm
    refine lt_of_le_of_ne ?_ (miss r hr)
    rw [greedy hz]
    apply Nat.sInf_le
    exact ⟨hm,fun j hj => miss j (hj.trans hr),
      fun j hj adj => (hp.coprime_iff_not_dvd.mpr (clear j hj adj)).pow_left k⟩
  by_cases h : ∀ j < i, Adj (pos j) (pos i) → ¬ p ∣ b j
  · exact .inl (small i hi h)
  push Not at h
  obtain ⟨j,hj,adj,d⟩ := h
  refine .inr ⟨j,hj,adj,d,small j (hj.trans hi) ?_⟩
  intro u hu a
  exact hp.coprime_iff_not_dvd.mp (((legal j).2.2 u hu a).of_dvd_left d)

/-- The first index of a prime power is O(p^k), uniformly in p and k. -/
theorem power_hit : H1 := by
  intro p k hp hk
  let m := p^k
  let n := m - 2 + 6 * (m / p - 1) + 1
  have low : 2 ≤ m := hp.two_le.trans (Nat.le_self_pow hk.ne' p)
  by_cases he : m = 2
  · exact ⟨0,Nat.zero_le _,he.symm⟩
  have hm : 2 < m := by omega
  have div : p ∣ m := dvd_pow_self p hk.ne'
  by_contra! hmiss
  have miss : ∀ i < n, b i ≠ m := fun i hi => hmiss i (Nat.le_of_lt_succ hi)
  let cellOf := fun x => pos (Function.invFun b x)
  have atLabel (i : ℕ) : cellOf (b i) = pos i :=
    congrArg pos (Function.leftInverse_invFun distinct i)
  let D : Finset (ℤ × ℤ) := {(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}
  let A := (Finset.Ico 2 m).image cellOf
  let B := ((Finset.Ico 1 (m / p)) ×ˢ D).image
    (fun w => cellOf (w.1 * p) + w.2)
  have cover : Set.MapsTo pos (↑(Finset.range n)) (↑(A ∪ B)) := by
    intro i hi
    have lt := Finset.mem_range.mp hi
    apply Finset.mem_union.mpr
    rcases charge hp hm miss i lt with h | ⟨j,_,adj,d,hj⟩
    · exact .inl (Finset.mem_image.mpr ⟨_,Finset.mem_Ico.mpr ⟨(legal i).1,h⟩,atLabel i⟩)
    have hq : b j / p < m / p := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.div_mul_cancel div]
      exact hj
    have hpos : 1 ≤ b j / p := by
      have lo := (legal j).1
      exact Nat.div_pos (Nat.le_of_dvd (by omega) d) hp.pos
    have step : pos i - pos j ∈ D := by
      change ((pos i).1-(pos j).1,(pos i).2-(pos j).2) ∈ D
      simpa [D, Adj] using adj
    right
    refine Finset.mem_image.mpr ⟨(b j / p, pos i - pos j),
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hpos,hq⟩,step⟩,?_⟩
    change cellOf (b j / p * p) + (pos i - pos j) = pos i
    rw [Nat.div_mul_cancel d, atLabel]
    abel
  have hcard := Finset.card_le_card_of_injOn pos cover spiral_inj.injOn
  have a : A.card ≤ m - 2 := by
    unfold A
    exact Finset.card_image_le.trans (Nat.card_Ico _ _).le
  have bnd : B.card ≤ (m / p - 1) * 6 := by
    unfold B
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Nat.card_Ico, show D.card = 6 by decide]
  have hle := hcard.trans (Finset.card_union_le A B)
  rw [Finset.card_range] at hle
  unfold n at hle
  omega

lemma coverage (powers : H1) (combine : H2) (m : ℕ) :
    2 ≤ m → ∃ i, b i = m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    intro hm
    by_cases hk : k = 0
    · simp [hk] at hm
    obtain ⟨i,_,hi⟩ := powers p k hp (by omega)
    exact ⟨i,hi⟩
  | coprime x y hx hy hc ix iy =>
    intro hm
    obtain ⟨i,hi⟩ := ix hx
    obtain ⟨j,hj⟩ := iy hy
    obtain ⟨t,ht⟩ := combine i j (by rwa [hi,hj])
    rw [hi,hj] at ht
    obtain ⟨s,_,hs⟩ := divisor_closed t _ hm ht
    exact ⟨s,hs⟩

theorem main : H1 → H2 → OMA.R_oeis_a397826_R1_H1_R1.H1 := by
  intro powers combine bound cutoff
  let M := (Finset.range cutoff).sup b
  let d := M + bound + 2
  have big : d ≤ d.factorial := Nat.self_le_factorial _
  obtain ⟨i,hi⟩ := coverage powers combine d.factorial (by unfold d at *; omega)
  refine ⟨i,?_,?_⟩
  · by_contra! lt
    have le : b i ≤ M := Finset.le_sup (f := b) (Finset.mem_range.mpr lt)
    unfold d at *
    omega
  intro j hj adj p hp le
  have div : p ∣ b i := by
    rw [hi]
    exact Nat.dvd_factorial hp.pos (by unfold d; omega)
  exact hp.coprime_iff_not_dvd.mp (((legal i).2.2 j hj adj).of_dvd_left div)

/-- The remaining arithmetic condition is necessary too. -/
theorem exact_split : OMA.R_oeis_a397826_R1_H1_R1.H1 ↔ H2 := by
  refine ⟨?_,main power_hit⟩
  intro clear i j _
  let m := b i * b j
  have hm : 2 < m := by
    have hi := (legal i).1
    have hj := (legal j).1
    unfold m
    nlinarith
  obtain ⟨cut,hcut⟩ := Filter.tendsto_atTop_atTop.mp
    (Function.Injective.nat_tendsto_atTop distinct) (m+1)
  obtain ⟨t,ht,htc⟩ := clear m (cut+1)
  by_contra! bad
  have le : b t ≤ m := by
    rw [greedy (show t ≠ 0 by omega)]
    apply Nat.sInf_le
    refine ⟨hm,fun r _ eq => bad r (eq ▸ (dvd_refl m)),?_⟩
    intro r hr adj
    by_contra h
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact htc r hr adj p hp (Nat.le_of_dvd (by omega) hd) he
  exact (Nat.not_lt_of_ge le) (hcut t (by omega))

/-- In every prefix, at least one seventh of the neighbourhoods avoid
a given prime. A blocked cell is adjacent to a clear one carrying p. -/
theorem single_density (p n : ℕ) (hp : p.Prime) :
    ∃ S : Finset ℕ, n ≤ 7 * S.card ∧
      ∀ i ∈ S, i < n ∧ ∀ j < i, Adj (pos j) (pos i) → ¬ p ∣ b j := by
  classical
  let S := (Finset.range n).filter
    (fun i => ∀ j < i, Adj (pos j) (pos i) → ¬ p ∣ b j)
  let D : Finset (ℤ × ℤ) := {(0,0),(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}
  let T := (S ×ˢ D).image (fun w => pos w.1 + w.2)
  refine ⟨S,?_,fun i hi =>
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩⟩
  have cover : Set.MapsTo pos (↑(Finset.range n)) (↑T) := by
    intro i hi
    by_cases hc : ∀ j < i, Adj (pos j) (pos i) → ¬ p ∣ b j
    · exact Finset.mem_image.mpr ⟨(i,(0,0)),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hi,hc⟩,by change (0,0) ∈ D; decide⟩,add_zero _⟩
    push Not at hc
    obtain ⟨j,hj,adj,d⟩ := hc
    have mem : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hj.trans (Finset.mem_range.mp hi)),fun r hr ar =>
        hp.coprime_iff_not_dvd.mp (((legal j).2.2 r hr ar).of_dvd_left d)⟩
    have step : pos i - pos j ∈ D := by
      change ((pos i).1-(pos j).1,(pos i).2-(pos j).2) ∈ D
      simp only [D,Finset.mem_insert,Finset.mem_singleton]
      right
      simpa [Adj] using adj
    refine Finset.mem_image.mpr ⟨(j,pos i - pos j), Finset.mem_product.mpr ⟨mem,step⟩,?_⟩
    change pos j + (pos i - pos j) = pos i
    abel
  have hle := (Finset.card_le_card_of_injOn pos cover spiral_inj.injOn).trans
    (show T.card ≤ (S ×ˢ D).card from Finset.card_image_le)
  rwa [Finset.card_range,Finset.card_product,show D.card = 7 by decide,mul_comm] at hle



end OMA.R_oeis_a397826_R1_H1_R1_H1_R1
