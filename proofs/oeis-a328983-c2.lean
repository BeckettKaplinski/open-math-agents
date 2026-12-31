import OMAStatements.S_oeis_a328983_c2
open OMA.S_oeis_a328983_c2
namespace A328983

def e (t : ℕ) : ℤ := if Odd (padicValNat 2 t) then 1 else 0

lemma eb (t : ℕ) : 0 ≤ e t ∧ e t ≤ 1 := by
  unfold e
  split <;> omega

lemma ez : e 0 = 0 := by simp [e, Nat.odd_iff]

/- 采用 Sloane 在 A328190 中猜测的分块公式。下文直接证明其字典序最小性。 -/
def s (n : ℕ) : ℤ :=
  let t : ℕ := n / 4
  match n % 4 with
  | 0 => 10 * (t : ℤ) + 1 + e t
  | 1 => 5 * (t : ℤ) + 3
  | 2 => 10 * (t : ℤ) + 7
  | _ => 5 * (t : ℤ) + 5

lemma twice (t : ℕ) (ht : t ≠ 0) : e (2*t) = 1 - e t := by
  unfold e
  rw [padicValNat.mul (by decide : 2 ≠ 0) ht, padicValNat.self (by decide : 1 < 2)]
  simp only [Nat.odd_iff]
  split_ifs <;> omega

lemma oddE (t : ℕ) : e (2*t+1) = 0 := by
  have h : ¬ 2 ∣ 2*t+1 := by omega
  simp [e, padicValNat.eq_zero_of_not_dvd h, Nat.odd_iff]

lemma s0 (t : ℕ) : s (4*t) = 10 * (t : ℤ) + 1 + e t := by
  unfold s
  rw [show (4*t) / 4 = t by omega, show (4*t) % 4 = 0 by omega]
  rfl

lemma s1 (t : ℕ) : s (4*t+1) = 5 * (t : ℤ) + 3 := by
  unfold s
  rw [show (4*t+1) / 4 = t by omega, show (4*t+1) % 4 = 1 by omega]
  rfl

lemma s2 (t : ℕ) : s (4*t+2) = 10 * (t : ℤ) + 7 := by
  unfold s
  rw [show (4*t+2) / 4 = t by omega, show (4*t+2) % 4 = 2 by omega]
  rfl

lemma s3 (t : ℕ) : s (4*t+3) = 5 * (t : ℤ) + 5 := by
  unfold s
  rw [show (4*t+3) / 4 = t by omega, show (4*t+3) % 4 = 3 by omega]
  rfl

lemma d0 (t : ℕ) : diff s (4*t) = 2 - 5 * (t : ℤ) - e t := by
  unfold diff
  rw [s1, s0]
  omega

lemma d1 (t : ℕ) : diff s (4*t+1) = 5 * (t : ℤ) + 4 := by
  unfold diff
  rw [s2, s1]
  omega

lemma d2 (t : ℕ) : diff s (4*t+2) = -(5 * (t : ℤ) + 2) := by
  unfold diff
  rw [s3, s2]
  omega

lemma d3 (t : ℕ) : diff s (4*t+3) = 5 * (t : ℤ) + 6 + e (t+1) := by
  unfold diff
  rw [show 4*t+3+1 = 4*(t+1) by omega, s0, s3]
  omega

lemma four (n : ℕ) : ∃ t : ℕ, n = 4*t ∨ n = 4*t+1 ∨ n = 4*t+2 ∨ n = 4*t+3 :=
  ⟨n/4, by omega⟩

lemma separate (t u : ℕ) :
    10 * (t : ℤ) + 1 + e t ≠ 5 * (u : ℤ) + 6 + e (u+1) := by
  have := eb t
  have hb := eb (u+1)
  intro h
  have he : u+1 = 2*t := by omega
  rw [he, twice t (by omega)] at h
  omega

set_option maxHeartbeats 2000000 in
lemma valid : Valid s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, rfl|rfl|rfl|rfl⟩ := four i <;> have := eb t <;>
      simp only [s0,s1,s2,s3] <;> omega
  · intro i j h
    obtain ⟨t, rfl|rfl|rfl|rfl⟩ := four i <;>
      obtain ⟨u, rfl|rfl|rfl|rfl⟩ := four j <;>
      have ht := eb t <;> have hu := eb u <;>
      have ht' := eb (t+1) <;> have hu' := eb (u+1) <;>
      simp only [s0,s1,s2,s3] at h <;>
      omega
  · intro i j h
    obtain ⟨t, rfl|rfl|rfl|rfl⟩ := four i <;>
      obtain ⟨u, rfl|rfl|rfl|rfl⟩ := four j <;>
      have ht := eb t <;> have hu := eb u <;>
      have ht' := eb (t+1) <;> have hu' := eb (u+1) <;>
      simp only [d0,d1,d2,d3] at h <;>
      omega
  · intro i j h
    obtain ⟨t, rfl|rfl|rfl|rfl⟩ := four i <;>
      obtain ⟨u, rfl|rfl|rfl|rfl⟩ := four j <;>
      have ht := eb t <;> have hu := eb u <;>
      have ht' := eb (t+1) <;> have hu' := eb (u+1) <;>
      simp only [s0,s1,s2,s3,d0,d1,d2,d3] at h <;>
      try exact separate t u h
    all_goals try omega
    · have ht0 : t = 0 := by omega
      have hu0 : u = 0 := by omega
      rw [ht0, hu0, ez] at h
      omega
    all_goals
      have ho : u+1 = 2*t+1 := by omega
      rw [ho, oddE] at h
      omega

/- 在长度为 n 的前缀中，x 尚未作为项或差分出现。 -/
def Fresh (n : ℕ) (x : ℤ) : Prop :=
  (∀ i, i < n → x ≠ s i) ∧ (∀ i, i+1 < n → x ≠ diff s i)

variable {n : ℕ} {x : ℤ}

/- 每对 5t+1、5t+2 中，一个是之前的序列项，另一个是进入第 t 块的差分。 -/
lemma high (hx : Fresh n x) (t : ℕ) (ht : 0 < t) (hn : 4*t ≤ n) :
    x ≠ 5 * (t : ℤ) + 2 - e t := by
  rcases Nat.even_or_odd t with ⟨j,h⟩ | ⟨j,h⟩
  · have hj : t = 2*j := by omega
    have ha := hx.1 (4*j) (by omega)
    rw [s0] at ha
    rw [hj, twice j (by omega)]
    omega
  · have ha := hx.1 (4*j+2) (by omega)
    rw [s2] at ha
    rw [h, oddE]
    omega

lemma pairBound (hx : Fresh n x) (t : ℕ) (hn : 4*t < n)
    (hz : t = 0 → 2 ≤ n) (lt : 5 * (t : ℤ) < x) :
    5 * (t : ℤ) + 2 < x := by
  cases t with
  | zero =>
    have a := hx.1 (4*0) (by have := hz rfl; omega)
    have b := hx.2 (4*0) (by have := hz rfl; omega)
    rw [s0, ez] at a
    rw [d0, ez] at b
    omega
  | succ j =>
    have a := high hx (j+1) (by omega) hn.le
    have b := hx.2 (4*j+3) (by omega)
    rw [d3] at b
    have := eb (j+1)
    omega

/- 前 4t 项及其内部差分覆盖 1 到 5t。 -/
lemma bound (hx : Fresh n x) (pos : 0 < x) (t : ℕ) (hn : 4*t ≤ n) :
    5 * (t : ℤ) < x := by
  induction t with
  | zero => omega
  | succ j ih =>
    have a := pairBound hx j (by omega) (by omega) (ih (by omega))
    have b := hx.1 (4*j+1) (by omega)
    have c := hx.2 (4*j+1) (by omega)
    have d := hx.1 (4*j+3) (by omega)
    rw [s1] at b
    rw [d1] at c
    rw [s3] at d
    omega

/- 比较首次可能不同的位置。新项与新差分都必须避开前缀已使用的数。 -/
lemma earliest : IsLexEarliest s := by
  refine ⟨valid, ?_⟩
  intro f hf n hp
  have hd (i : ℕ) (hi : i+1 < n) : diff f i = diff s i := by
    unfold diff
    rw [hp i (by omega), hp (i+1) hi]
  have pos := hf.1 n
  have fv : Fresh n (f n) := by
    constructor
    · intro i hi
      rw [← hp i hi]
      exact fun h => (by omega : n ≠ i) (hf.2.1 h)
    · intro i hi
      rw [← hd i hi]
      exact hf.2.2.2 n i
  have fd (j : ℕ) (hj : j+1 = n) : Fresh n (f n - s j) := by
    have he : f n - s j = diff f j := by
      unfold diff
      rw [hp j (by omega), hj]
    rw [he]
    constructor
    · intro i hi
      rw [← hp i hi]
      exact (hf.2.2.2 i j).symm
    · intro i hi
      rw [← hd i hi]
      exact fun h => (by omega : j ≠ i) (hf.2.2.1 h)
  obtain ⟨t, rfl|rfl|rfl|rfl⟩ := four n
  · rw [s0]
    cases t with
    | zero => rw [ez]; omega
    | succ j =>
      have a := bound fv pos (j+1) (by omega)
      have b := fd (4*j+3) (by omega)
      rw [s3] at b
      have c := bound b (by omega) (j+1) (by omega)
      have d := high b (j+1) (by omega) (by omega)
      have := eb (j+1)
      omega
  · rw [s1]
    have a := bound fv pos t (by omega)
    by_cases ht : t = 0
    · subst t
      have b := fv.1 (4*0) (by omega)
      have c := (fd (4*0) rfl).1 (4*0) (by omega)
      rw [s0, ez] at b c
      omega
    · have b := pairBound fv t (by omega) (by omega) a
      omega
  · rw [s2]
    have a := pairBound fv t (by omega) (by omega) (bound fv pos t (by omega))
    have b := fv.1 (4*t+1) (by omega)
    have c := fd (4*t+1) rfl
    rw [s1] at b c
    have d := pairBound c t (by omega) (by omega) (bound c (by omega) t (by omega))
    have g := c.1 (4*t+1) (by omega)
    rw [s1] at g
    omega
  · rw [s3]
    have a := pairBound fv t (by omega) (by omega) (bound fv pos t (by omega))
    have b := fv.1 (4*t+1) (by omega)
    have c := fv.2 (4*t+1) (by omega)
    rw [s1] at b
    rw [d1] at c
    omega

lemma unique (a : ℕ → ℤ) (ha : IsLexEarliest a) : a = s := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (ha.2 s valid n (fun i hi => (ih i hi).symm))
      (earliest.2 a ha.1 n ih)

lemma negative (k : ℕ) (hk : 0 < k) :
    InA328982 k ↔ ∃ i, diff s i = -(k : ℤ) := by
  constructor
  · rintro (⟨t,h⟩ | ⟨t,_,h⟩)
    · exact ⟨4*t+2, by rw [d2]; omega⟩
    · change (k : ℤ) = 5 * (t : ℤ) - 2 + e t at h
      exact ⟨4*t, by rw [d0]; omega⟩
  · rintro ⟨i,h⟩
    obtain ⟨t, rfl|rfl|rfl|rfl⟩ := four i
    · rw [d0] at h
      have := eb t
      refine Or.inr ⟨t, by omega, ?_⟩
      change (k : ℤ) = 5 * (t : ℤ) - 2 + e t
      omega
    · rw [d1] at h
      omega
    · rw [d2] at h
      exact Or.inl ⟨t, by omega⟩
    · rw [d3] at h
      have := eb (t+1)
      omega

end A328983

theorem OMA.solution : type_of% @OMA.S_oeis_a328983_c2.main := by
  refine ⟨⟨A328983.s, A328983.earliest⟩, ?_⟩
  intro a ha k hk
  rw [A328983.unique a ha, A328983.negative k hk, not_exists]
