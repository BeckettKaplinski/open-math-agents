import OMAStatements.S_oeis_a281910

-- OEIS A281910 (Jeffrey Shallit); finite certificates from review-4 and fw-6.

namespace A281910Cert

structure State where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  deriving DecidableEq

def zero : State := ⟨0,0,0,0,0,0,0⟩

def step (s : State) (z : ℤ) : State :=
  let a := s.a + z
  let b := s.b + a
  let c := s.c + b
  let d := s.d + c
  let e := s.e + d
  let f := s.f + e
  let g := s.g + f
  ⟨a,b,c,d,e,f,g⟩

def evolve (sig : ℕ → ℤ) : ℕ → State
  | 0 => zero
  | n+1 => step (evolve sig n) (sig n)

-- Replay the signs from the original certificate, one bit per step.
-- Their seven successive partial sums all return to zero.
private def sig (n : ℕ) : ℤ := if ((0x6a53b81e974536a9a636b0ea371a593d158ec8da966a8bb4359c8da96a374356b234f8536c8d9c687e427e15965b1372595a7153ca8e5a9a4ec8da69a87e427e1639b136ca1f2c4d6ac2ec5695b139ac2dd156695b1371a8bc9a58ec570d6c65956ca2e9781dca5695ac47e168bac95659c94f15c8e5a6c2ea7137256995744bca63725695c8bca94dcb07ac9372639781bd81ea69a4ec8da6a58eac3571a565b13725965781bd81e9c64ec935e0d3b2953d13a96a4ec653d22ea996a4ec8e574365a713a8f2939a6a935d1687e235a9 : ℕ) >>> (n%1664)) % 2 = 1 then 1 else -1

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 20000 in
private lemma cycleOK : evolve sig 1664 = zero ∧
    ∀ t : Fin 1664, |(evolve sig t.val).g| ≤ 2124 := by decide +kernel

private lemma bounded (n : ℕ) : |(evolve sig n).g| ≤ 2124 := by
  have per (i : ℕ) : evolve sig (i+1664) = evolve sig i := by
    induction i with
    | zero => exact cycleOK.1
    | succ i ih =>
      rw [Nat.succ_add,evolve,ih,show sig (i+1664)=sig i by simp [sig]]
      rfl
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 1664
    · exact cycleOK.2 ⟨n,h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    rw [per]
    exact ih i (by omega)

-- Eight steps of lookahead exclude prefixes whose seventh partial sum
-- cannot stay in range, whatever the next eight signs. The transposed
-- update collects the corresponding linear form on the current state.
def form (s : State) : ℤ :=
  1716*s.a + 792*s.b + 330*s.c + 120*s.d + 36*s.e + 8*s.f + s.g

def dot (w s : State) : ℤ := w.a*s.a + w.b*s.b + w.c*s.c + w.d*s.d + w.e*s.e + w.f*s.f + w.g*s.g

def pushW (w : State) : State :=
  let f := w.f + w.g
  let e := w.e + f
  let d := w.d + e
  let c := w.c + d
  let b := w.b + c
  ⟨w.a+b,b,c,d,e,f,w.g⟩

theorem dot_step (w s : State) (z : ℤ) : dot w (step s z) = dot (pushW w) s + (pushW w).a*z := by
  simp only [dot,step,pushW]
  ring

def ok (s : State) : Bool := decide (-2123 ≤ s.g ∧ s.g ≤ 2123 ∧ -5555 ≤ form s ∧ form s ≤ 5555)

def alive : ℕ → State → Bool
  | 0, s => ok s
  | n+1, s => ok s && (alive n (step s (-1)) || alive n (step s 1))

theorem sound_alive (sig : ℕ → ℤ) (hs : ∀ i, sig i = -1 ∨ sig i = 1)
    (bound : ∀ i, -2123 ≤ (evolve sig i).g ∧ (evolve sig i).g ≤ 2123) :
    ∀ n i, alive n (evolve sig i) = true := by
  have hb (i : ℕ) : -1 ≤ sig i ∧ sig i ≤ 1 := by rcases hs i with h|h <;> rw [h] <;> decide
  have good (i : ℕ) : ok (evolve sig i) = true := by
    have hg (t : State) : t.g = dot ⟨0,0,0,0,0,0,1⟩ t := by simp [dot]
    have v := bound (i+8)
    rw [hg] at v
    simp only [evolve,dot_step] at v
    norm_num [pushW,dot] at v
    have z := bound i
    have h0 := hb i
    have h1 := hb (i+1)
    have h2 := hb (i+2)
    have h3 := hb (i+3)
    have h4 := hb (i+4)
    have h5 := hb (i+5)
    have h6 := hb (i+6)
    have h7 := hb (i+7)
    apply decide_eq_true
    unfold form
    omega
  intro n
  induction n with
  | zero => intro i; exact good i
  | succ n ih =>
    intro i
    have h := ih (i+1)
    change alive n (step (evolve sig i) (sig i)) = true at h
    rcases hs i with hi|hi <;> rw [hi] at h <;> simp [alive,good i,h]

-- The last bounded enumeration must be replayed by the kernel.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem empty108 : alive 108 zero = false := by decide +kernel

theorem impossible2123 (sig : ℕ → ℤ) (hs : ∀ i, sig i = -1 ∨ sig i = 1) :
    ¬ ∀ i, -2123 ≤ (evolve sig i).g ∧ (evolve sig i).g ≤ 2123 := by
  intro h
  have bad : alive 108 zero = true := sound_alive sig hs h 108 0
  rw [empty108] at bad
  cases bad

end A281910Cert

namespace A281910Cert
open PowerSeries

private theorem firstDiff (q p : ℕ → ℤ) (hq : q 0 = 0) (hs : ∀ n, q (n+1) = q n + p n) :
    PowerSeries.mk (fun n => q (n+1)) * (1 - X) = PowerSeries.mk p := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp [hs, hq]
  | succ n =>
    simp only [map_sub, coeff_mk, coeff_succ_mul_X]
    rw [hs (n+1)]
    abel

theorem series_identity (sig : ℕ → ℤ) :
    PowerSeries.mk (fun n => (evolve sig (n+1)).g) * (1-X)^7 = PowerSeries.mk sig := by
  let S := evolve sig
  rw [show (1-X : PowerSeries ℤ)^7 = (1-X)*(1-X)*(1-X)*(1-X)*(1-X)*(1-X)*(1-X) by ring]
  simp only [← mul_assoc]
  rw [firstDiff (fun n => (S n).g) (fun n => (S (n+1)).f) rfl (fun _ => rfl),
      firstDiff (fun n => (S n).f) (fun n => (S (n+1)).e) rfl (fun _ => rfl),
      firstDiff (fun n => (S n).e) (fun n => (S (n+1)).d) rfl (fun _ => rfl),
      firstDiff (fun n => (S n).d) (fun n => (S (n+1)).c) rfl (fun _ => rfl),
      firstDiff (fun n => (S n).c) (fun n => (S (n+1)).b) rfl (fun _ => rfl),
      firstDiff (fun n => (S n).b) (fun n => (S (n+1)).a) rfl (fun _ => rfl),
      firstDiff (fun n => (S n).a) sig rfl (fun _ => rfl)]

end A281910Cert

open PowerSeries A281910Cert OMA.S_oeis_a281910

private theorem upper_achieved : Achievable 7 2124 := by
  refine ⟨sig,fun i => ?_,_,series_identity sig,?_⟩
  · unfold sig
    split <;> simp
  intro n
  rw [PowerSeries.coeff_mk]
  exact_mod_cast bounded (n+1)

private theorem lower_achieved (m : ℕ) (hm : Achievable 7 m) : 2124 ≤ m := by
  by_contra! hlt
  obtain ⟨s,hs,q,hq,hb⟩ := hm
  have den : (1 - PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.constantCoeff (R := ℤ)) h
    simp at hh
  have hq' : q = PowerSeries.mk (fun n => (evolve s (n+1)).g) :=
    mul_right_cancel₀ (pow_ne_zero 7 den) (hq.trans (series_identity s).symm)
  subst q
  apply impossible2123 s (fun i => (hs i).symm)
  intro n
  cases n with
  | zero => norm_num [evolve, zero]
  | succ n =>
    have hv := hb n
    rw [PowerSeries.coeff_mk, abs_le] at hv
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a281910.main := by
  unfold a
  exact le_antisymm (Nat.sInf_le upper_achieved) (le_csInf ⟨2124, upper_achieved⟩ (fun m hm => lower_achieved m hm))
