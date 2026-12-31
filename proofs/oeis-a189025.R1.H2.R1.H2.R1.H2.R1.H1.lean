import OMAReductions.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution: https://github.com/lefttosolve2/open-math-agents/blob/bc4433cdb7fbab482a799158533620fbc45fcb79/proofs/oeis-a189025.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @jmillertasirio
-- 2..100000 without parity or compositeness restrictions. Sharp backward gap 71 at 31468.

namespace BackwardGap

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

-- A prime p covers the whole interval [p,p+d), not just one input.
-- Five bits give the shortfall in pairs from the largest even step.
private def stride (p w : ℕ) :=
  if p = 2 then 1 else 2 * (min 72 ((4*p-1).sqrt+1) / 2 - (w &&& 31))

private def chain : ℕ → ℕ → ℕ → Bool
  | 0, p, _ => decide (100000 < p)
  | k+1, p, w =>
    let d := stride p w
    test 317 p && (decide (d ≤ 72 ∧ (d-1)^2 < 4*p) && chain k (p+d) (w >>> 5))

private theorem cover {k p w n : ℕ} (h : chain k p w = true) (lo : p ≤ n) (hi : n ≤ 100000) :
    ∃ q : ℕ, q.Prime ∧ q ≤ n ∧ n-q ≤ 71 ∧ (n-q)^2 < 4*n := by
  induction k generalizing p w with
  | zero => simp only [chain, decide_eq_true_eq] at h; omega
  | succ k ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, ⟨hd, hl⟩, h⟩
    by_cases step : p+stride p w ≤ n
    · exact ih h step
    · refine ⟨p, sound hp, lo, by omega, ?_⟩
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) (hl.trans_le (by omega))

private def bits : ℕ :=
  0x220006619ca638803004a1180493046002c011040330801104a1110c249cc20b822198c30c4e000c40610412a84330c693a02088c8509802004c8190a018c2e48c8200c00080602b0011804101846080401900219072188c0018661b020118e2004a1d80023050400ca02000300946044c462cc6024630804410c2010001418c4a98a4000c010478400221a420580e20040619401404004104000c830212030462184c20a02b20c020040018a6301463088c118c4300443200c000ca6304a3300030046013c0111822498030882000167180a618d2a008e03004c00528000641804100c023124500126004a0490021a428000042802818c8202467194291040800585080403ac64180433a08848c000a0661806101422088c4008c118d04194c630c2010cef10126305e2005c301cc05b025018850804030061104c029ca111d6100047014c12a40129801181033a00131805484c3118611b0680887029041321200b0400ac6918c2219a0849825208262a40000523194220c483300050b8c60940018023018034882628c85184c01284758c600a0c318001180a118040010023284000c2028501584a01a80201cc60004110020480c0580c118829308030800631860001c11a400424030942508ca100ca3000691986308002604001c4c0325a50a06320c4410406100e519060020c360c2918002088820044110400284c8099c400801000600086a280601916618ce80a40218c6018cc470441118c6004053240100065304020990622cc00882010d2018023284c013c612840011860030830082600c0b30446018004840200022809e410c2e019211a4051a425490020044110020134620044320c06119423008849005088c11000728c29111013180b1846b305001840248402010a91b1260a06c304a61800110c20100e01100611c44008c12a425080a90002628500094e01800332443208221a40c0a406104a118800184023246030023008014984330026015263104908cc5190a360c6102c6100800318c119422198660804031ca1194220044348000220220804140026100201006308c4319c02000232840658d212900200023000c341c683806031802184c01182648c05199421b02010403100220804130046190c000c0e20002004403880111002004410082010c67291c11002b094220100219c020a0010006000860004c5088c30182040c6128c2e18402004a02000049401104c5190c50886000c200200448008508640086710402000e010c20008261000300061008c42900040405030630886601128200c0100c31844048003000000000000000000020102000c0000422200001002208001

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : chain 1551 2 bits = true := by decide +kernel

theorem bounded {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 100000) :
    ∃ q : ℕ, q.Prime ∧ q ≤ n ∧ n-q ≤ 71 ∧ (n-q)^2 < 4*n :=
  cover checked lo hi

private theorem complete {n b : ℕ} (hp : n.Prime) (hl : n < (b+1)*(b+1)) :
    test b n = true := by
  unfold test
  split
  · exact decide_eq_true hp
  · exact decide_eq_true ⟨hp.two_le, hl, hp.coprime_factorial_of_lt (by omega)⟩

-- The previous prime before 31468 is 31397.
set_option maxRecDepth 16000 in
theorem sharp (q : ℕ) (hq : q.Prime) (le : q ≤ 31468) : 71 ≤ 31468-q := by
  by_contra! h
  have gap : (List.range 71).all (fun i => !(test 178 (31398+i))) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp gap (q-31398) (List.mem_range.mpr (by omega))
  rw [show 31398+(q-31398) = q by omega, complete hq (by omega)] at hh
  contradiction

end BackwardGap

theorem OMA.solution : OMA.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨p,hp,le,_,h⟩ := BackwardGap.bounded (n := n) (by omega) (by omega)
  exact ⟨p,hp,le,h⟩
