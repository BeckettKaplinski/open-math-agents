import OMAReductions.R_oeis_a284919_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution: https://github.com/lefttosolve2/open-math-agents/blob/bc4433cdb7fbab482a799158533620fbc45fcb79/proofs/oeis-a284919.R1.H2.R1.H2.R1.H1.lean
-- Credit: @jmillertasirio
-- Two offsets up to 379; sharp at k = 467.

namespace DoubleRadius

-- Two distinct prime distances for the same centre. Pack their halves in bytes.
private def data : ℕ :=
  0x360515080b092906694514092406050330061e09360515021e1260211e0f0e09240b1a0f12031402693633030b0680121405270229121a03211a09057202211a0e0b0b0623054a360b02170315030902450e38030b08120b2705bd8c03021e0608031d0509021a120e030b060e091d050802090508020f050e09060305030802050205020806060315033614090212060903150623095a2324211e1a1a061d0923141703120e150836051d0f4e1a0e03060227231d050b0230243312140f410e38300f061712271e0f0224031506300632050f023312120315060e091e0e210808050802050214052902090606032c09090212020f03120b1e090e05240b0e0b12031d050902351706030b032c0e0905080615120b031d0f0905170621081a030e02231415081a171a0b362c140f120617093f211d021e050302380f12062c090f0e0b0306052102635a230e0603140821170e02271d08030b06170214052c020b0608033f030902090206030f03150b1e090f05150b151221151e1d1e091a170f06291241140f0e3508080508023205140229020e060b03321d0f09381a1514120b1d0e1d0508020b0508032c270e024e381e08210b412c1d0f12060903210609023632080306051202271e360e210b08062117140f1e02151215064e0b0e090f022115120303020e0509020806050308060e09140e0806050315021d021d05150612092415270f0f0917081a0538021e020e050802080533080f0e0e09060305031a020902321e0803120e0b02320f2c0f21061a091a031e14231e211a0f0b0b082c1e140e30171e140603090509020302050303020e09363212080e0b0b020f051e140b060e031a030f0209051a150e060b03322309051702170824210e021e0e29080b0512082c1d0f0e06030603290605020f020b0808050b060e090f0e03020905170259231e0903020e0508020f050905150609030603140f090229170b0308060e09270224080b0506021d051d0e170b120908061d0f0e02351a0503331509020f0e080308060b021d0f2c1e03021a0608030e0509021a150e030b06140e

def good (n p : ℕ) : Prop :=
  p.Prime ∧ p < 6*n ∧ (6*n-p).Prime ∧ (6*n+p).Prime

-- A gcd with floor(sqrt n)! tests all relevant divisors at once.
private theorem criterion (n : ℕ) :
    (2 ≤ n ∧ n.gcd n.sqrt.factorial = 1) ↔ n.Prime := by
  constructor
  · rintro ⟨a,b⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨a,?_⟩
    intro d hd le dvd
    have h := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) le)
    rw [b] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  · intro h
    exact ⟨h.two_le,h.coprime_factorial_of_lt (Nat.sqrt_lt_self h.one_lt)⟩

private instance (n p : ℕ) : Decidable (good n p) := by
  exact decidable_of_iff _ (and_congr (criterion p) (and_congr Iff.rfl
    (and_congr (criterion (6*n-p)) (criterion (6*n+p)))))

private def valid (n : ℕ) : Bool :=
  let w := data >>> (16*(n-128))
  let p := 2*(w &&& 255)+1
  let q := 2*((w >>> 8) &&& 255)+1
  decide (p < q ∧ q ≤ 379 ∧ good n p ∧ good n q)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range' 128 385).all valid = true := by decide +kernel

theorem bounded (n : ℕ) (lo : 128 ≤ n) (hi : n ≤ 512) :
    ∃ p q : ℕ, p < q ∧ q ≤ 379 ∧ good n p ∧ good n q := by
  have h := List.all_eq_true.mp checked n (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  simp only [valid, decide_eq_true_eq] at h
  exact ⟨_,_,h⟩

-- Below 379 the only admissible radius at 2802 is 281.
set_option maxRecDepth 16000 in
theorem sharp (p q : ℕ) (lt : p < q) (hp : good 467 p) (hq : good 467 q) : 379 ≤ q := by
  have one : ∀ i : Fin 379, good 467 i.val → i.val = 281 := by decide +kernel
  by_contra! h
  have a : p = 281 := one ⟨p,by omega⟩ hp
  have b : q = 281 := one ⟨q,h⟩ hq
  omega

end DoubleRadius

theorem OMA.solution : OMA.R_oeis_a284919_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨p,_,_,_,hp,_⟩ := DoubleRadius.bounded n (by omega) (by omega)
  exact ⟨p,hp⟩
