import OMAReductions.R_oeis_a396570_R1
import Mathlib

-- Previous solution by @joce: https://lefttosolve.com/r/25647#proofs/oeis-a396570.R1.H1.lean
-- Credit: @jmillertasirio
-- OEIS A396570: classify n < 6144, with a sharp bound on the smaller summand at 5228.

namespace TwinSums

open OMA.S_oeis_a396570

-- For numbers above b, one gcd excludes every candidate divisor ≤ b.
private def test (b n : ℕ) : Bool :=
  if n ≤ b then decide n.Prime
  else decide (2 ≤ n ∧ n < (b+1)*(b+1) ∧ n.gcd b.factorial = 1)

private theorem sound {b n : ℕ} (h : test b n = true) : n.Prime := by
  unfold test at h
  split at h
  · exact of_decide_eq_true h
  rw [decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdv
  have hl := Nat.sqrt_lt.mpr h.2.1
  have hfac : d ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdv hfac
  rw [h.2.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private theorem complete {n b : ℕ} (hp : n.Prime) (hl : n < (b+1)*(b+1)) :
    test b n = true := by
  unfold test
  split
  · exact decide_eq_true hp
  · exact decide_eq_true ⟨hp.two_le, hl, hp.coprime_factorial_of_lt (by omega)⟩

-- One bit per candidate 6j+1. Check the compression on *every* input,
-- including 5 and all the numbers outside the residue class.
private def twin (n : ℕ) := n == 5 || (n%6 == 1 && (0x40800000001480002000d00001220880000101000004002810400001400800a0004208020008014a802104084800a004201000100022500600250840c001010000108000000a00910801020000002042042000291804202403000400884050000184400012a02001004294000008868000004890808021400410a143428614ae : ℕ).testBit (n/6))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem table (b : ℕ) (hb : b < 12) :
    (List.range' (b*512) 512).all (fun a => twin a == (test 78 a && test 78 (a-2))) = true := by
  interval_cases b <;> decide +kernel

private theorem exact_twin {a : ℕ} (ha : a < 6144) : twin a = true ↔ IsUpperTwinPrime a := by
  have hh := List.all_eq_true.mp (table (a/512) (by omega)) a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [beq_iff_eq.mp hh, Bool.and_eq_true]
  exact ⟨fun h => ⟨sound h.1, sound h.2⟩, fun h => ⟨complete h.1 (by omega), complete h.2 (by omega)⟩⟩

private def pair (n a : ℕ) :=
  twin a && (twin (n-a) && decide (a ≤ n ∧ a ≠ n-a))

def listed (n : ℕ) := ([2, 8, 14, 98, 398, 404, 518, 698, 788, 908, 1118, 1148, 1268, 1358, 3248, 4208] : List ℕ).contains n

-- Only the negative direction needs all a. In the positive direction
-- this small pool suffices; the check explicitly enforces a ≤ 1669.
private def pool : List ℕ :=
  [7, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 181, 193, 199, 229, 241, 271, 283, 313, 349, 421, 433, 463, 523, 571, 601, 619, 643, 661, 811, 823, 829, 859, 883, 1021, 1033, 1051, 1063, 1093, 1153, 1231, 1279, 1291, 1303, 1321, 1429, 1453, 1483, 1489, 1609, 1621, 1669]

private def valid (i : ℕ) :=
  let n := 6*i+2
  if listed n then !(List.range (n+1)).any (pair n)
  else pool.any (fun a => decide (a ≤ 1669) && pair n a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem checked (b : ℕ) (hb : b < 16) :
    (List.range' (b*64) 64).all valid = true := by
  interval_cases b <;> decide +kernel

private theorem witness {a b n : ℕ} (hn : n < 6144) (ha : IsUpperTwinPrime a)
    (hb : IsUpperTwinPrime b) (hne : a ≠ b) (hs : n = a+b) : pair n a = true := by
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq]
  rw [show n-a=b by omega]
  exact ⟨(exact_twin (by omega)).mpr ha, (exact_twin (by omega)).mpr hb, by omega, hne⟩

theorem bounded {n : ℕ} (hn : n < 6144) (hm : n%6 = 2) :
    (listed n = true → ¬∃ a b, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a+b) ∧
    (listed n = false → ∃ a b, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a+b ∧ a ≤ 1669) := by
  have h := List.all_eq_true.mp (checked (n/6/64) (by omega)) (n/6)
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [valid, show 6*(n/6)+2=n by omega] at h
  constructor
  · rintro hl ⟨a,b,ha,hb,ne,hs⟩
    have he := List.any_eq_true.mpr ⟨a,List.mem_range.mpr (show a < n+1 by omega),witness hn ha hb ne hs⟩
    rw [if_pos hl, he] at h
    contradiction
  · intro hl
    rw [if_neg (by simp [hl])] at h
    obtain ⟨a,_,h⟩ := List.any_eq_true.mp h
    simp only [pair, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl',ha,hb,le,ne⟩ := h
    exact ⟨a,n-a,(exact_twin (by omega)).mp ha,(exact_twin (by omega)).mp hb,ne,by omega,hl'⟩

set_option maxRecDepth 24000 in
theorem sharp {a b : ℕ} (ha : IsUpperTwinPrime a) (hb : IsUpperTwinPrime b)
    (hne : a ≠ b) (hs : 5228 = a+b) : 1669 ≤ a := by
  by_contra! h
  have hh : (List.range 1669).any (pair 5228) = false := by decide +kernel
  have he : (List.range 1669).any (pair 5228) = true :=
    List.any_eq_true.mpr ⟨a,List.mem_range.mpr h,witness (by decide) ha hb hne hs⟩
  rw [he] at hh
  contradiction

private theorem result : OMA.R_oeis_a396570_R1.H1 := by
  intro n hn hm
  have eq : n ∈ ({2, 8, 14, 98, 398, 404, 518, 698, 788, 908, 1118, 1148, 1268, 1358, 3248, 4208} : Set ℕ) ↔ listed n = true := by simp [listed]
  rw [eq]
  obtain ⟨h,k⟩ := bounded (by omega) hm
  refine ⟨fun neg => ?_, h⟩
  by_contra! he
  obtain ⟨a,b,ha,hb,ne,e,_⟩ := k (by simpa using he)
  exact neg ⟨a,b,ha,hb,ne,e⟩

end TwinSums

theorem OMA.solution : OMA.R_oeis_a396570_R1.H1 := TwinSums.result
