import OMAReductions.R_oeis_a133154_R1
import Mathlib
-- Credit: @mkahugu
-- Previous solution by @YevhenDiachenko0: https://lefttosolve.com/r/23771#proofs/oeis-a133154.R1.H1.lean
-- Credit: @jmillertasirio
-- Granville (OEIS A133154; see also the computation of Max Alekseyev).
-- All primes 7…2565; m ≤ 62, sharp at p = 647.

namespace GranvilleWindow

-- Increment the power residue as in @mkahugu's earlier solution. Using
-- @gblacher2's from_period we need just one pass of length p−2. Excluding
-- both 0 and 1 by a single comparison handles both possible translates.
private def pass (p m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, j, x =>
    let y := x*m % p
    Nat.blt 1 ((y+(j+1)) % p) && pass p m k (j+1) y

private theorem residue {p m k j : ℕ} (h : pass p m k j (m^j % p) = true) :
    ∀ i, j < i → i ≤ j+k → 1 < (m^i+i) % p := by
  induction k generalizing j with
  | zero => intros; omega
  | succ k ih =>
    have e : m^j % p*m % p = m^(j+1) % p := by
      rw [pow_succ, Nat.mod_mul_mod]
    simp only [pass,e,Bool.and_eq_true,Nat.blt_eq,Nat.mod_add_mod] at h
    intro i lo hi
    rcases eq_or_ne i (j+1) with rfl|ne
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

-- Six bits per odd integer: either a proper divisor, or a candidate base.
private def data : ℕ :=
  0xcb3430850cd3031420c4ac34500c71430cb0c51c33570d8a432c50ef4c314d0e51433070c21435d00c52c37c40c71434050cb1c31680e92c34c20dd1431c20c51c32c70c22430850c65c31510c70833570c51431870c538344d0d72c31c50c70831470cb08351d0c21430eb0c51432050df1c39450c33431420c32831d70d11430870c5643bcb0c27c33450c72c31650c21c3a4d0cb1430d10c54c31d30c40c31850cd14314b0cd7430870c71432d80c51c30840c62c37c50d31831430dd2c33c70d71433420c54c31470c7ac30c50d11c31440c334308b0d01431c80c59c32c70cd9434c50d72c315d0c73431050e91434530c52435d20cb1031c50df0831470c41431d10ca1430cb0c5443ac20d31c32c50cc7c31470d15c31ca0cd1431070c52c35cb0c83430850c77431690c51c30d10c31430a50c52431cb0cb1034450dd38314d0c30830930c7143a570c51c334a0c42c31850cd44315f0cb1035c70c21432440c52034060c70830850e51c314a0c44c32c80c21431c90c51832c70c45c37450c72c31470c79434460cb1434ec0c514308a0c22031c50c63431470cb7c31850c51432c50c51030c60c21c33450d13031570c22c31cd0d31430870c508394e0dd1835c50c74c31510cd1c37cb0c61431510c53431c60cc2830850c218314a0c20834df0c714334c0c51c311d0cb4430850d23431430d71831470d114318b0c51837460c70c32c50c51c31430d33432860df1431d10c52c31c70c44c33050cb0c31450c70831420cb1435cd0c574310b0c33831c50c90c31470c54432060cd1433830c53c30d30d11c30c50c75c31450cb0831cf0ce1437c70c51033430d70831850c718314d0c91c32c40d714345d0c54c31c30c41833850cd2c314e0df0c30d70c71437460c51c31030c91c34c50c724314b0d11033470c21432d30c52c338d0c71c38850cb1c314d0d12c34110c31431c50c55c32470d32434450cb34315e0c710314b0d71431c20c51032fe0ce2c31c50c54431470c624340d0cf1431050c54034c40cb1c32050c30831420cd4431d30cb1430c70c53435d10c21032c50c70c314a0c61c34480c31433500c52c31d20c91c30c50cb4831430c24c31050c714324b0c51c314b0cd4031850d11031460cf3434c70c41434c60c52431030c72c33850c21c31510cb1832420cc1431cd0c54034470c76830c50c35831530c70832c30cd1431030c54031ec0c73431c50c22c31470c21030830cb1430850c51433420c31c30850d620314b0d50c31c20c31432c70c50833420c50831050c72831430ca1c30c90c91433860c54031c90c20836850c52031430c50832c70c2

private def valid (i : ℕ) :=
  let p := 7+2*i
  let m := (data >>> (6*i)) &&& 63
  decide (2 ≤ m ∧ m < p ∧ m ≤ 62) &&
    (decide (m ∣ p) || pass p m (p-2) 0 (1%p))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem checked (b : ℕ) (h : b < 40) :
    (List.range' (b*32) 32).all valid = true := by
  interval_cases b <;> decide +kernel

theorem bounded (p : ℕ) (lo : 7 ≤ p) (hi : p ≤ 2565) (hp : p.Prime) :
    ∃ m : ℕ, 2 ≤ m ∧ m < p ∧ m ≤ 62 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2*p → j ≠ p-1 → ¬p ∣ m^j+j := by
  obtain ⟨i,he⟩ : ∃ i, 7+2*i=p := by
    have := hp.eq_two_or_odd
    refine ⟨(p-7)/2, ?_⟩; omega
  have h := List.all_eq_true.mp (checked (i/32) (by omega)) i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  let m := (data >>> (6*i)) &&& 63
  change (decide (2 ≤ m ∧ m < 7+2*i ∧ m ≤ 62) &&
    (decide (m ∣ 7+2*i) || pass (7+2*i) m (7+2*i-2) 0 (1%(7+2*i)))) = true at h
  rw [he,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,c⟩,d⟩ := h
  rcases d with d|d
  · have := (Nat.dvd_prime hp).mp d; omega
  refine ⟨m,a,b,c,OMA.R_oeis_a133154_R1.from_period hp lo a (by omega) ?_⟩
  intro j lj hj
  have h := residue (m := m) (j := 0) (k := p-2) (p := p) (by simpa only [pow_zero] using d)
    j (by omega) (by omega)
  constructor
  · intro e; rw [Nat.mod_eq_zero_of_dvd e] at h; omega
  · intro e
    have eq : m^j+j=m^j+(j-1)+1 := by omega
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd e,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)] at h
    omega

-- Counterexamples for all 61 smaller positive bases at p = 647.
private def bad (m : ℕ) := (0xad1330588c6484b82e0e44142c26f0dac8a2df254591b6b7f55ef71821623391cc4092e0a660a060b43483c08b2ce9de34e738056d821234ab76e25a96980b3c49b8631de4b6979289184664d85c8c34d703686800 >>> (11*m)) &&& 2047

set_option maxRecDepth 8000 in
theorem sharp (m : ℕ) (lo : 1 ≤ m)
    (ok : ∀ j : ℕ, 1 ≤ j → j ≤ 2*647 → j ≠ 647-1 → ¬647 ∣ m^j+j) : 62 ≤ m := by
  by_contra! lt
  have bads : (List.range' 1 61).all (fun a => decide (1 ≤ bad a ∧ bad a ≤ 1294 ∧
      bad a ≠ 646 ∧ 647 ∣ a^bad a + bad a)) = true := by decide +kernel
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true (List.all_eq_true.mp bads m
    (List.mem_range'_1.mpr ⟨lo, by omega⟩))
  exact ok _ a b c d

end GranvilleWindow

theorem OMA.solution : OMA.R_oeis_a133154_R1.H1 := by
  intro p hi hp lo
  obtain ⟨m,a,b,_,h⟩ := GranvilleWindow.bounded p lo (by omega) hp
  exact ⟨m,by omega,by omega,h⟩
