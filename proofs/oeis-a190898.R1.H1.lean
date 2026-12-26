import OMAReductions.R_oeis_a190898_R1
import Mathlib
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every 0 < n ≤ 500 an offset e
-- (16 bits each, packed into one natural number) gives p = n² + e; the kernel checks n² < p < (n+1)², p odd,
-- p prime by trial division, and Euler's criterion n^((p-1)/2) ≡ 1 (mod p), which forces (n/p) = 1.
-- Previous solution by @raysaeed: https://github.com/lefttosolve2/open-math-agents/pull/156527
-- Credit: @jmillertasirio
-- Following the Euler criterion approach of @prathameshnium, check seven-bit half-offsets.
-- Extend the range to 800; p−n² ≤ 151 is optimal at n = 406.

namespace ResidueWindow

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

private def red (p n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | c+1, m => ((red p n c (m/2))^2 * (if m%2 = 1 then n else 1)) % p

private theorem castRed (p n c m : ℕ) (h : m < 2^c) :
    (red p n c m : ZMod p) = (n : ZMod p)^m := by
  induction c generalizing m with
  | zero =>
    rw [pow_zero] at h
    rw [show m = 0 by omega, red, Nat.cast_one, pow_zero]
  | succ c ih =>
    rw [pow_succ] at h
    rw [red, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h), ← pow_mul]
    split
    · rw [← pow_succ, show m/2 * 2 + 1 = m by omega]
    · rw [Nat.cast_one, mul_one, show m/2 * 2 = m by omega]

private theorem criterion {p n : ℕ} [Fact p.Prime] (hp : 2 < p) (hs : p < 2^20) :
    legendreSym p n = 1 ↔ red p n 20 (p/2) % p = 1 := by
  have : Fact (2 < p) := ⟨hp⟩
  have eq := legendreSym.eq_pow p n
  rw [Int.cast_natCast] at eq
  have hc := castRed p n 20 (p/2) (by omega)
  have ht : (n : ZMod p)^(p/2) = 1 ↔ red p n 20 (p/2) % p = 1 := by
    rw [← hc, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : 1 < p)]
  rw [← ht]
  constructor
  · intro h; rw [← eq, h, Int.cast_one]
  · intro h
    have hn : ((n : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      intro he; rw [he, zero_pow (by omega)] at h; exact zero_ne_one h
    refine (legendreSym.eq_one_or_neg_one p hn).resolve_right ?_
    intro he; rw [he, h, Int.cast_neg, Int.cast_one] at eq
    exact ZMod.neg_one_ne_one eq

private def valid (n w : ℕ) :=
  let p := n^2 + (2*w+(n+1)%2)
  test 800 p && decide (2 < p ∧ p < 2^20 ∧ p%2 = 1 ∧ n^2 < p ∧ p < (n+1)^2 ∧
    p-n^2 ≤ 151 ∧ red p n 20 (p/2) % p = 1)

-- The next 7 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 127) && scan k (i+1) (a >>> 7)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x63c1140c083860620f9c2408302001018e000c981140d2051820088160878d000849d0010e1a04081810e2132908580820608b0800201890210195180c4880ea54880c44b140a183820024a02122009206087880008888000418900487a20e20288070c08218609810068182020450c10201a626082820e086921618384147419e0204c83102cda000381890820086002091008c8488086808b0408188061430902083820c0c78108089022404085165c1942c20b8254416860c24904006c5a10228a820020302082078e0280806062cd810c3818c00040861218c8b0e08a120014086300c816008058202146831018788202cd050621c85040d081060c9230208509040831d1e2041d0008c951218c880e0828302088033038d821808189021008810243040008112124c08e040818206204850808698006c9010020d8500080891648e080608902020880800183011844785082068f060a5872008188001008f002241a18205881a043820018988061458b1a081821018a81061458802046881e549821420d91061009512081810614123002891a0418505082441a12100950a24381084840202210821620917080900e02088080018381062040230146884008507002488800101821e088010e3c2831808302003038a002c10900089021c381810e2d7820204089005438500087820620086062c80100145830804082160891608147851a08192000838b080c10c0e1c1820c1890d087429100086920014382000ca9b02045053408f081808105002808500087840c0c28e0604083063891308681821808094180c7842014902000408600181820008b8b02101880c24901140858b06044820408e0e301428808083820024901140c105021c08218484930c0818202400860615701002028502200852208302242458800400820008181060c28802081830018388002430200080820c0c18106081820004081

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 800 1 data = true := by decide +kernel

theorem bounded (n : ℕ) (lo : 0 < n) (hi : n ≤ 800) :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n^2 < p ∧ p < (n+1)^2 ∧
      @legendreSym p ⟨hp⟩ n = 1 ∧ p-n^2 ≤ 151 := by
  obtain ⟨w,h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t,gt,lt,odd,a,b,c,d⟩ := h
  have := Fact.mk (sound t)
  exact ⟨_,sound t,Nat.odd_iff.mpr odd,a,b,(criterion gt lt).mpr d,c⟩

private theorem complete {n b : ℕ} (hp : n.Prime) (hl : n < (b+1)*(b+1)) :
    test b n = true := by
  unfold test
  split
  · exact decide_eq_true hp
  · exact decide_eq_true ⟨hp.two_le, hl, hp.coprime_factorial_of_lt (by omega)⟩

-- Every offset from 0 through 150 at n = 406 fails primality or Euler's criterion.
set_option maxRecDepth 8000 in
private theorem gap : (List.range 151).all (fun i => let q := 164836+i
      !(test 406 q && decide (red q 406 20 (q/2) % q = 1))) = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem sharp (p : ℕ) [hp : Fact p.Prime] (lo : 406^2 < p)
    (h : legendreSym p 406 = 1) : 151 ≤ p-406^2 := by
  by_contra! hlt
  norm_num at lo hlt
  have mm := List.mem_range.mpr hlt
  have h1 := complete hp.out (b := 406) (by omega)
  have h2 := (criterion (p := p) (n := 406) (by omega) (by omega)).mp (by simpa using h)
  have h3 : 164836+(p-164836) = p := by omega
  have hh := List.all_eq_true.mp gap (p-164836) mm
  dsimp only at hh
  rw [h3, h1, decide_eq_true h2] at hh
  exact Bool.noConfusion hh

end ResidueWindow

theorem OMA.solution : OMA.R_oeis_a190898_R1.H1 := by
  intro n lo hi
  obtain ⟨p,hp,a,b,c,d,_⟩ := ResidueWindow.bounded n lo (by omega)
  exact ⟨p,hp,a,b,c,d⟩
