import OMAReductions.R_oeis_a111677_R2_H1_R1

-- Reduction oeis-a111677.R2.H1.R1.H2.R1 of step oeis-a111677.R2.H1.R1.H2
-- Credit: @dotneet
-- Source: https://oeis.org/A111677
--
-- Composite decimal suffixes in a short interval. Check 4 through 6 digits
-- directly. For general lengths count the possible proper prime powers
-- by prime base or by prime exponent, with a freely chosen cutoff.

namespace OMA.R_oeis_a111677_R2_H1_R1_H2_R1
open Nat Finset

-- Use a common multiple, shortening the factorial test in @alex036's small_prefix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426317d073d3ab51fa1b958e4b4d2e97dc2fd972/reductions/oeis-a111677.R2.lean (via LTS Wiki)
private lemma interval {q r a n B M K : ℕ} (hq : 1000 < q) (hr : r < q)
    (hc : r.Coprime 10) (lo : a ≤ r) (hi : r < a+n) (hK : 10*(K+1) ≤ q) (hs : (K+1)*q ≤ B^2)
    (hm : Nat.allLTTR B (fun i _ => M % (i+1) == 0) = true)
    (certificate : (Nat.allLTTR n fun i _ =>
      !(Nat.gcd (a+i) 10 == 1) ||
      Nat.anyLTTR K fun k _ => Nat.gcd ((k+1)*q+(a+i)) M == 1) = true) :
    ∃ p : ℕ, r < p ∧ p.Prime ∧ p % q = r ∧ 10 * p < q * q := by
  have row := Nat.allLTTR_eq_true.mp certificate (r-a) (by omega)
  rw [Nat.add_sub_of_le lo, hc.gcd_eq_one] at row
  change (Nat.anyLTTR K fun k _ => Nat.gcd ((k+1)*q+r) M == 1) = true at row
  obtain ⟨k,hk,g⟩ := Nat.anyLTTR_eq_true.mp row
  let p := (k+1)*q + r
  have large : q ≤ p := by dsimp [p]; rw [Nat.succ_mul]; omega
  have small : p < (K+1)*q := by
    have b := Nat.mul_le_mul_right q (show k+1 ≤ K by omega)
    dsimp [p]
    rw [Nat.succ_mul K]
    omega
  have cop : p.Coprime M := Nat.coprime_iff_gcd_eq_one.mpr (eq_of_beq g)
  refine ⟨p, lt_of_lt_of_le hr large, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, ?_, ?_⟩
  · intro j low high dvd
    have ltB := Nat.sqrt_lt'.mpr (lt_of_lt_of_le small hs)
    have fj : j ∣ M := by
      have dv := Nat.allLTTR_eq_true.mp hm (j-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at dv
      exact Nat.dvd_of_mod_eq_zero (eq_of_beq dv)
    have := (cop.coprime_dvd_left dvd).eq_one_of_dvd fj
    omega
  · dsimp [p]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · calc 10*p < 10*((K+1)*q) := Nat.mul_lt_mul_of_pos_left small (by decide)
      _ = (10*(K+1))*q := (Nat.mul_assoc _ _ _).symm
      _ ≤ q*q := Nat.mul_le_mul_right q hK

-- The hexadecimal numeral is a common multiple of 1 through 8600.
-- Its divisibility is checked before use. Blocks have 3000 rows each.
-- These witnesses work for prime suffixes as well.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem short_prefixes (q r : ℕ)
    (h : q = 10000 ∨ q = 100000 ∨ q = 1000000) (lo : q ≤ 10*r)
    (hi : r < q) (hc : r.Coprime 10) :
    ∃ p : ℕ, r < p ∧ p.Prime ∧ p % q = r ∧ 10*p < q*q := by
  let M : ℕ := 0x2941086bc49c7766db168c9512fc92e67d4fe58566394eb9ddef12be9959a49b8a7c5800c24bf5325a0ac5d38a8ad2141af66b28f3ad0a6540c8b3d6b14a334795d684ac1b29467c4902ccad164dfacf55dec6c3586056d35c770f8b39cd2eca887820c25da54e51ce6d999b318eecd4cf29e311d84fc70a44b3c0068052708675bed58ac4d7f09c7803d07e6691e6a3a74fb2aedc90e1828e8e4ce7232dd882eb185175ce2c2b33ef81164e5f1d47cfb6295eb2097ca58d7b02d4ae928ac770b8363d94210f39f37cf1505515bb42630a4e25135a2627ab83e8e18760457f8e48e2d1ec376f18a0dcbb77c8e5daf4316f9a3a4d89d26e5384128496d49048b60e8a792e1e9bbb93ed34d90ffbaab3cde3de372f5cbb08b4d6d2783a5e4fc267bd12d3317ce557f570a064dac88aa71a0331d7547b194f37c28839d81d1a058f57ff8455bb9e8835e93b3fdaa797b300ef9b3070981c99db638c661bf360f674a61323a08614eae646307e6c4adf2bbf44dfb87f152a1d2d3648475097f13930286c2f00d2d05651e6490aac4a42081dc244d4be9a6f25187c6bb7763f233686f4c75388dd4d6076a42430f78e96f9e86a7e7ce80c17ce79e318f31b2b5dc75054ac0d09a0194241e01a9bcae15d90521f3d1e68f11ec20e6054e2f03711ffc7f47616fc67a994f959b8c4179717545285e02bb197be75d938534d0546b4acdebf3ba605e9bb1eb62660ca218bd65b2befec6edd9619e0a617b585f351e652212a1b1dd66d6bfd6b31bc9d71a3a9a7f7ef6328da04b2e9aeeeb0cc634e92e85319941e5257ecfe6852bccc0c9ed60bdf946b7ff3d6528e78b5561425c9c8cdbfd289c0a4d9d096b22cc90da6fe514506bb07fc81ad93532b8fb9095d0c01235c6296870a383f7db41978fadaea44693c3aa001ded9629f41f1fb74b371aedd5cd3d4b9505cadb6458f45320841524c70f570d3849581e235e5f599160e3113ce0e487ef8424e1f8f115e0b91f78a26e47bd3263777d4b0cc9aad7f891dc306fade3cd341a1654114f4f92c2553a254892bfafcd540d3c7f8b8b52e456d1d7fe473b87aa9438a0751a7110614fd8d4f196a9cdb125a149b3f4a34fd835b10252abcf0f59eaaab66a324b2b1343c0747e645c2ae5ad1159d0f9b52fe6704910916dd79122e3d069803cb2ebbac674913ab16400ee6587f1d7ecb4dcd4322a728a0dac2ac55d5f80148d642918bd719985d3e1959949a04448986f57f8a43607d639f726fdeabe420bff591e7746de8d250a2f4c143b0b8a966726667db1fcc703e8b877eb3a4c6472c06d7efe9d1537983a2209437d557b7bc4288fe5f83f83108dbc2538c9ee72889c819a7cc8e47a306115287840b76f687f60c7e41ba8e2d30bc44b79e45ef680f4023361f8c181161a2510cd2c47c0cc442fc92b3bb3c146690ad93e2a81acc8680a780d6ef0fd7c5e297ed7565c7db1ad0ccd1959eec33b6257383ddd7ff91fbe893521efd56a8f559fb1c6ff87706ecc2d6602cf8eec69dc863059f858919294354bd2dae5b9bd929ebc2e418ede00e9a4902ec3a301bfc3f0f5593601c60f06697459e0fb7859fcc4f2f3b89fa063d2cb266655c4138af99150057dc12bc5a4317a61ee51fd33155436cbe3056df45822c67464ee9b4ee4c64cdaa04dd4e1910e2dc285391317b1b5e58caad1d015d34c4517b808772add1b228a8129ac6ca155051c8d6706f9a8b8a941d71afe9247be7ef1e828a2706d9088fbb0e1ff8a861592d416b55c07d06477bae9b1af61e5ec961f59878c1d1125acad14e31bded846ec2d0a5510840fb0b78cc335064e9c1a58ec3b62f9d31636c533332e7f7b9b1379a08d2546f990c658d1fbe4e49d3b24d5ed37d1731e94acacb470f97ab0d977581216eb7116396bed491d9033fcc91efde5960fb5f4bebb00f355b7a107c8c931db4044b8aee18f2395b59d06e9071e4b51a2a76b43dd3bfab8795b808f96de47c52e90beb160e356cb59ef597f815c30dafee0c3c6d7027e34d071eef85e54cb02599798b617a59192ba788960c73c208cacaa594e679e738428c8dba5d29e1bc23624afced82173924b9689754a01f4007b0b0bda49a00b4becc46ab75d185673bb64f4aac1d4d2b7960bb3b377078f0c1e757fab301a90a5b358a3d6000
  have hm : Nat.allLTTR 8600 (fun i _ => M % (i+1) == 0) = true := by decide +kernel
  rcases h with rfl | rfl | rfl
  · have batch : ∀ i : Fin 3, (Nat.allLTTR 3000 fun j _ =>
        !(Nat.gcd ((1000+3000*i.val)+j) 10 == 1) ||
        Nat.anyLTTR 47 fun k _ =>
          Nat.gcd ((k+1)*10000+((1000+3000*i.val)+j)) M == 1) = true := by
      intro i
      fin_cases i <;> decide +kernel
    let i : Fin 3 := ⟨(r-1000)/3000, by omega⟩
    exact interval (a:=1000+3000*i.val) (n:=3000) (K:=47)
        (by decide) (by omega) hc (by dsimp [i]; omega) (by dsimp [i]; omega)
        (by decide) (by decide) hm (batch i)
  · have batch : ∀ i : Fin 30, (Nat.allLTTR 3000 fun j _ =>
        !(Nat.gcd ((10000+3000*i.val)+j) 10 == 1) ||
        Nat.anyLTTR 45 fun k _ =>
          Nat.gcd ((k+1)*100000+((10000+3000*i.val)+j)) M == 1) = true := by
      intro i
      fin_cases i <;> decide +kernel
    let i : Fin 30 := ⟨(r-10000)/3000, by omega⟩
    exact interval (a:=10000+3000*i.val) (n:=3000) (K:=45)
        (by decide) (by omega) hc (by dsimp [i]; omega) (by dsimp [i]; omega)
        (by decide) (by decide) hm (batch i)
  · have batch : ∀ i : Fin 300, (Nat.allLTTR 3000 fun j _ =>
        !(Nat.gcd ((100000+3000*i.val)+j) 10 == 1) ||
        Nat.anyLTTR 72 fun k _ =>
          Nat.gcd ((k+1)*1000000+((100000+3000*i.val)+j)) M == 1) = true := by
      intro i
      fin_cases i <;> decide +kernel
    let i : Fin 300 := ⟨(r-100000)/3000, by omega⟩
    exact interval (a:=100000+3000*i.val) (n:=3000) (K:=72)
        (by decide) (by omega) hc (by dsimp [i]; omega) (by dsimp [i]; omega)
        (by decide) (by decide) hm (batch i)

-- Unit group lemmas from @yofabrick's proof for prime suffixes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426317d073d3ab51fa1b958e4b4d2e97dc2fd972/proofs/oeis-a111677.R2.H2.R1.H2.lean (via LTS Wiki)
private lemma coprime_ten_of_pow_mod {q x p r : ℕ} (hq10 : 10 ∣ q) (hp : 1 ≤ p)
    (hcop : r.Coprime 10) (hmod : x ^ p % q = r) : x.Coprime 10 := by
  apply Nat.coprime_of_dvd
  intro t ht htx ht10
  have htq : t ∣ q := dvd_trans ht10 hq10
  have htxp : t ∣ x ^ p := dvd_trans htx (dvd_pow_self x (by omega))
  have htr : t ∣ r := by
    rw [← hmod]
    have hdiv := Nat.div_add_mod (x ^ p) q
    have hq_mul : t ∣ q * (x ^ p / q) := dvd_mul_of_dvd_left htq _
    exact (Nat.dvd_add_right hq_mul).mp (hdiv.symm ▸ htxp)
  have ht1 : t ∣ 1 := by
    have := Nat.dvd_gcd htr ht10
    rwa [hcop.gcd_eq_one] at this
  exact ht.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp ht1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426317d073d3ab51fa1b958e4b4d2e97dc2fd972/proofs/oeis-a111677.R2.H2.R1.H2.lean (via LTS Wiki)
private lemma coprime_of_pow_mod_eq {N p r x : ℕ} (hp1 : 1 ≤ p)
    (hr : r.Coprime N) (hmod : x ^ p % N = r % N) : x.Coprime N := by
  have hpx : (x ^ p).Coprime N := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hr
  rw [← Nat.succ_pred_eq_of_pos hp1, pow_succ'] at hpx
  exact Nat.Coprime.coprime_dvd_left (dvd_mul_right x (x ^ p.pred)) hpx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426317d073d3ab51fa1b958e4b4d2e97dc2fd972/proofs/oeis-a111677.R2.H2.R1.H2.lean (via LTS Wiki)
private lemma pow_inj_of_coprime_totient {N p r : ℕ} (hN1 : 1 < N) (hp1 : 1 ≤ p)
    (hp_cop : p.Coprime N.totient) (hr : r.Coprime N) :
    ∀ x ∈ (Finset.range N).filter (fun x => x ^ p % N = r % N),
    ∀ y ∈ (Finset.range N).filter (fun x => x ^ p % N = r % N), x = y := by
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hx hy
  rcases hx with ⟨hxN, hxm⟩
  rcases hy with ⟨hyN, hym⟩
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have hx_cop : x.Coprime N := coprime_of_pow_mod_eq hp1 hr hxm
  have hy_cop : y.Coprime N := coprime_of_pow_mod_eq hp1 hr hym
  let ux : (ZMod N)ˣ := ZMod.unitOfCoprime x hx_cop
  let uy : (ZMod N)ˣ := ZMod.unitOfCoprime y hy_cop
  have hpow_eq : ux ^ p = uy ^ p := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact hxm.trans hym.symm
  have huxy : ux = uy := by
    rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := (ZMod N)ˣ)) with hcard1 | hcard1
    · have : Subsingleton (ZMod N)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard1.ge
      exact Subsingleton.elim ux uy
    · let M := Fintype.card (ZMod N)ˣ
      have hM_ne : M ≠ 0 := (Fintype.card_pos (α := (ZMod N)ˣ)).ne'
      have : NeZero M := ⟨hM_ne⟩
      have hφ_eq : M = N.totient := ZMod.card_units_eq_totient N
      have hp_cop' : p.Coprime M := hφ_eq ▸ hp_cop
      let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hp_cop'
      let k : ℕ := ((up⁻¹ : (ZMod M)ˣ) : ZMod M).val
      have hpk_zmod : ((p * k : ℕ) : ZMod M) = (1 : ZMod M) := by
        rw [Nat.cast_mul]
        dsimp [k]
        rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hp_cop', ← Units.val_mul,
          mul_inv_cancel, Units.val_one]
      rw [← Nat.cast_one (R := ZMod M), ZMod.natCast_eq_natCast_iff] at hpk_zmod
      change (p * k) % M = 1 % M at hpk_zmod
      rw [Nat.mod_eq_of_lt hcard1] at hpk_zmod
      have hdiv : p * k = M * (p * k / M) + 1 := by
        have h := Nat.div_add_mod (p * k) M
        omega
      have hfix : ∀ u : (ZMod N)ˣ, u ^ (p * k) = u := by
        intro u
        rw [hdiv, pow_add, pow_mul, show u ^ M = 1 from pow_card_eq_one, one_pow, one_mul, pow_one]
      calc ux = ux ^ (p * k) := (hfix ux).symm
        _ = (ux ^ p) ^ k := by rw [pow_mul]
        _ = (uy ^ p) ^ k := by rw [hpow_eq]
        _ = uy ^ (p * k) := by rw [← pow_mul]
        _ = uy := hfix uy
  have hcast : (x : ZMod N) = (y : ZMod N) := by
    have := congrArg Units.val huxy
    simpa [ux, uy] using this
  rw [ZMod.natCast_eq_natCast_iff] at hcast
  change x % N = y % N at hcast
  rwa [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hcast

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/426317d073d3ab51fa1b958e4b4d2e97dc2fd972/proofs/oeis-a111677.R2.H2.R1.H2.lean (via LTS Wiki)
private lemma totient_ten_pow_coprime {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) : p.Coprime (10 ^ d).totient := by
  have h10 : 10 ^ d = 2 ^ d * 5 ^ d := by rw [← Nat.mul_pow]
  have hcop25 : (2 ^ d).Coprime (5 ^ d) := (by decide : Nat.Coprime 2 5).pow d d
  rw [h10, Nat.totient_mul hcop25,
    Nat.totient_prime_pow Nat.prime_two hd,
    Nat.totient_prime_pow (by decide : Nat.Prime 5) hd]
  have hp2c : p.Coprime 2 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  have hp5c : p.Coprime 5 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hp5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd |>.resolve_left hp.ne_one)
  have hp4c : p.Coprime (5 - 1) := by
    change p.Coprime (2 * 2)
    exact hp2c.mul_right hp2c
  exact ((hp2c.pow_right _).mul_right (by norm_num)).mul_right ((hp5c.pow_right _).mul_right hp4c)

-- After removing the factor c from a difference of powers, cancellation
-- is valid at every decimal length. The factor c stays on the small roots.
private lemma cancel_short {d x y c z : ℕ} (hc : 0 < c)
    (hx : c*x < 10^d) (hy : c*y < 10^d) (hg : z.gcd (c*10) = c)
    (h : z*x ≡ z*y [MOD 10^d]) : x = y := by
  obtain ⟨u,hu⟩ : c ∣ z := by
    have := Nat.gcd_dvd_left z (c*10)
    rwa [hg] at this
  rw [hu, Nat.gcd_mul_left] at hg
  have cop : u.Coprime 10 := Nat.mul_left_cancel hc (hg.trans (Nat.mul_one c).symm)
  have eq : u*(c*x) ≡ u*(c*y) [MOD 10^d] := by
    rw [hu] at h
    simpa only [mul_left_comm, mul_assoc, mul_comm] using h
  have hh := Nat.ModEq.cancel_left_of_coprime (cop.pow_right d).symm.gcd_eq_one eq
  exact Nat.mul_left_cancel hc (hh.eq_of_lt_of_lt hx hy)

private lemma square_unique {d x y : ℕ} (hx : 2*x < 10^d) (hy : 2*y < 10^d)
    (hc : x.Coprime 10) (he : x%20 = y%20)
    (h : x^2 ≡ y^2 [MOD 10^d]) : x = y := by
  have hg : (x+y).gcd (2*10) = 2 := by
    have e : x+y ≡ 2*x [MOD 2*10] := by
      rw [two_mul x]
      exact (Nat.ModEq.refl x).add (show y ≡ x [MOD 20] from he.symm)
    rw [e.gcd_eq,Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one]
  apply cancel_short (by decide) hx hy hg
  apply Nat.ModEq.add_right_cancel h.symm
  unfold Nat.ModEq
  congr 1
  ring

private lemma fifth_unique {d x y : ℕ} (hd : 1 ≤ d)
    (hx : 5*x < 10^d) (hy : 5*y < 10^d) (hc : x.Coprime 10)
    (h : x^5 ≡ y^5 [MOD 10^d]) : x = y := by
  let F := fun a b : ℕ => a^4+a^3*b+a^2*b^2+a*b^3+b^4
  have tab : ∀ i j : Fin 50, i.val.gcd 10 = 1 → i.val^5 % 10 = j.val^5 % 10 →
      (F i.val j.val).gcd 50 = 5 := by decide +kernel
  have ex := Nat.mod_modEq x 50
  have ey := Nat.mod_modEq y 50
  have tx := Nat.ModEq.of_dvd (by decide : 10 ∣ 50) ex
  have ty := Nat.ModEq.of_dvd (by decide : 10 ∣ 50) ey
  have h10 := Nat.ModEq.of_dvd (dvd_pow_self 10 (by omega : d ≠ 0)) h
  have hF : F (x%50) (y%50) ≡ F x y [MOD 50] :=
    ((((ex.pow 4).add ((ex.pow 3).mul ey)).add ((ex.pow 2).mul (ey.pow 2))).add
      (ex.mul (ey.pow 3))).add (ey.pow 4)
  have hg : (F x y).gcd (5*10) = 5 := by
    change (F x y).gcd 50 = 5
    rw [← hF.gcd_eq]
    exact tab ⟨x%50, by omega⟩ ⟨y%50, by omega⟩ (tx.gcd_eq.trans hc.gcd_eq_one)
      ((tx.pow 5).trans (h10.trans (ty.pow 5).symm))
  apply cancel_short (by decide) hx hy hg
  apply Nat.ModEq.add_right_cancel h.symm
  unfold Nat.ModEq
  congr 1
  dsimp [F]
  ring

-- In [0,q/sqrt(10)), two square roots in the same class mod 20
-- must coincide. Only four of those classes can give any fixed unit square.
private lemma count_sq {d r : ℕ} (hd : 3 ≤ d) (hc : r.Coprime 10)
    (S : Finset ℕ) (hs : ∀ x ∈ S, 10*x^2 < 10^d*10^d ∧ x^2%10^d = r) :
    S.card ≤ if r%40 = 1 ∨ r%40 = 9 then 4 else 0 := by
  have small (x) (hx : x ∈ S) : 2*x < 10^d := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow, sq (10^d)]
    have := (hs x hx).1
    norm_num only [Nat.reducePow]
    omega
  have unit (x) (hx : x ∈ S) : x.Coprime 10 := by
    exact coprime_ten_of_pow_mod (dvd_pow_self 10 (by omega : d ≠ 0)) (by decide) hc (hs x hx).2
  have inj : Set.InjOn (fun x : ℕ => x%20) S := by
    intro x hx y hy hh
    exact square_unique (small x hx) (small y hy) (unit x hx) hh
      ((hs x hx).2.trans (hs y hy).2.symm)
  let T := fun t => (range 20).filter (fun j => j.Coprime 10 ∧ j^2%40 = t)
  have table : ∀ i : Fin 40, (T i.val).card ≤ if i.val = 1 ∨ i.val = 9 then 4 else 0 := by
    decide +kernel
  rw [← Finset.card_image_of_injOn inj]
  refine (Finset.card_le_card ?_).trans (table ⟨r%40,by omega⟩)
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  have a := (Nat.mod_modEq x 20).of_dvd (by decide : 10 ∣ 20)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),a.gcd_eq.trans (unit x hx).gcd_eq_one,?_⟩
  change (x%20)^2%40 = r%40
  have dvd40 : 40 ∣ 10^d := dvd_trans (by decide : 40 ∣ 10^3) (pow_dvd_pow _ hd)
  rw [← (hs x hx).2, Nat.mod_mod_of_dvd _ dvd40]
  have hx' : x^2 = (x%20)^2 + 40*((x%20)*(x/20)+10*(x/20)^2) := by
    calc x^2 = (x%20+20*(x/20))^2 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [hx', Nat.add_mul_mod_self_left]

private lemma count_fifth {d r : ℕ} (hd : 3 ≤ d) (hc : r.Coprime 10)
    (S : Finset ℕ) (hs : ∀ x ∈ S, 10*x^5 < 10^d*10^d ∧ x^5%10^d = r) :
    S.card ≤ 1 := by
  have small (x) (hx : x ∈ S) : 5*x < 10^d := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    have le : 1000 ≤ 10^d := Nat.pow_le_pow_right (by decide : 0 < 10) hd
    have b := (hs x hx).1
    calc (5*x)^5 = 3125*x^5 := by rw [Nat.mul_pow]
      _ < 1000*(10^d*10^d) := by omega
      _ ≤ (10^d)^3*(10^d*10^d) := Nat.mul_le_mul_right _
        (le.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < 10^d) (show 1 ≤ 3 by decide)))
      _ = (10^d)^5 := by ring
  rw [Finset.card_le_one]
  intro x hx y hy
  have unit : x.Coprime 10 :=
    coprime_ten_of_pow_mod (dvd_pow_self 10 (by omega : d ≠ 0)) (by decide) hc (hs x hx).2
  exact fifth_unique (by omega) (small x hx) (small y hy) unit
    ((hs x hx).2.trans (hs y hy).2.symm)

-- In the interval q ≤ m < q² there is at most one power of a
-- given base with a given invertible residue. For i < j such a
-- collision would give 1 < b^(j-i) < q and b^(j-i) ≡ 1 (mod q).
private lemma one_base {b q i j : ℕ} (hb : 1 < b)
    (low : q ≤ b^i) (top : b^j < q*q) (cop : (b^i).Coprime q)
    (eq : b^i ≡ b^j [MOD q]) : j ≤ i := by
  by_contra! hij
  have mul : b^i*b^(j-i) = b^j := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  have small : b^(j-i) < q := by
    by_contra! large
    exact top.not_ge (mul ▸ Nat.mul_le_mul low large)
  have one : 1 < b^(j-i) := one_lt_pow₀ hb (by omega)
  have e : b^i*1 ≡ b^i*b^(j-i) [MOD q] := by rwa [Nat.mul_one,mul]
  have := (Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one e).eq_of_lt_of_lt
    (by omega : 1 < q) small
  omega

private lemma one_per_base (q r b : ℕ) (hb : b.Prime) (hc : r.Coprime q)
    (S : Finset ℕ) (hs : ∀ m ∈ S, q ≤ m ∧ m < q*q ∧ m%q = r ∧ ∃ k, b^k = m) :
    S.card ≤ 1 := by
  have unique {i j : ℕ} (lo : q ≤ b^i) (hi : b^j < q*q)
      (h : b^i % q = r) (h' : b^j % q = r) : j ≤ i := by
    have cg : (b^i).Coprime q := by
      have p := (Nat.mod_modEq (b^i) q).gcd_eq
      rw [h] at p
      exact p.symm.trans hc.gcd_eq_one
    exact one_base hb.one_lt lo hi cg (h.trans h'.symm)
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨lx,hx',rx,i,rfl⟩ := hs x hx
  obtain ⟨ly,hy',ry,j,rfl⟩ := hs y hy
  rw [le_antisymm (unique ly hx' ry rx) (unique lx hy' rx ry)]

private lemma few_roots {d p r : ℕ} (hd : 3 ≤ d) (hr : r < 10^d) (hc : r.Coprime 10)
    (hp : p.Prime) (a : p ≠ 2) (b : p ≠ 5)
    (S : Finset ℕ) (hs : ∀ x ∈ S, x < 10^d ∧ x^p % 10^d = r) :
    S.card ≤ 1 := by
  have large : 1 < (10:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  have u : ∀ x ∈ S, x ∈ (range (10^d)).filter (fun j => j^p % 10^d = r % 10^d) :=
    fun x h => mem_filter.mpr ⟨mem_range.mpr (hs x h).1,
      (hs x h).2.trans (Nat.mod_eq_of_lt hr).symm⟩
  rw [Finset.card_le_one]
  intro x hx y hy
  exact pow_inj_of_coprime_totient large hp.pos
    (totient_ten_pow_coprime (by omega) hp a b) (hc.pow_right d) x (u x hx) y (u y hy)

-- Count a union of empty sets and singletons without selecting roots.
private lemma singleton_union (I : Finset ℕ) (S : ℕ → Finset ℕ)
    (hs : ∀ i ∈ I, (S i).card ≤ 1) : (I.biUnion S).card ≤ I.card := by
  calc (I.biUnion S).card ≤ ∑ i ∈ I, (S i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum hs
    _ = _ := by simp

-- Choose h freely. A base b ≥ 10^h forces any prime exponent
-- dividing the exponent of the proper power to be < 2d/h.
private lemma represent {d h m b e : ℕ} (hh : 1 ≤ h)
    (hi : m < 10^d * 10^d) (hb : 10^h ≤ b) (he : 2 ≤ e) (hx : b^e = m) :
    ∃ p x : ℕ, p.Prime ∧ p ≤ 2*d/h ∧ x < 10^d ∧ x^p = m := by
  have le : h*e < 2*d := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    rw [pow_mul, two_mul d, pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hb _) (hx.symm ▸ hi)
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ e := Nat.minFac_dvd e
  have small : p ≤ 2*d/h := by
    apply le_trans (Nat.le_of_dvd (by omega : 0 < e) dv)
    exact (Nat.le_div_iff_mul_le hh).mpr ((Nat.mul_comm e h).trans_le le.le)
  let x := b^(e/p)
  have xp : x^p = m := by
    dsimp [x]
    rw [← pow_mul, Nat.div_mul_cancel dv, hx]
  refine ⟨p,x,hp,small,?_,xp⟩
  by_contra! high
  have xpos : 0 < x := lt_of_lt_of_le (by positivity : 0 < 10^d) high
  apply hi.not_ge
  calc 10^d*10^d ≤ x*x := Nat.mul_le_mul high high
    _ = x^2 := (sq x).symm
    _ ≤ x^p := Nat.pow_le_pow_right xpos hp.two_le
    _ = _ := xp

-- A uniform bound for *all* reduced classes, not just composite suffixes.
theorem proper_bound {d r h : ℕ} (hd : 3 ≤ d) (hr : r < 10^d) (hc : r.Coprime 10)
    (hh : 1 ≤ h) (M : Finset ℕ)
    (hm : ∀ m ∈ M, r < m ∧ 10*m < 10^d*10^d ∧ m%10^d = r ∧ IsPrimePow m ∧ ¬ m.Prime) :
    M.card ≤ ((primesBelow (10^h)) \ {2,5}).card + ((primesLE (2*d/h)) \ {2,5}).card
      + (if r%40 = 1 ∨ r%40 = 9 then 4 else 0) + 1 := by
  classical
  let q := 10^d
  let B := primesBelow (10^h) \ {2,5}
  let E := primesLE (2*d/h) \ {2,5}
  let A := fun b : ℕ => M.filter (fun m => ∃ k : ℕ, b^k = m)
  let R := fun p : ℕ => (range q).filter (fun x => 10*x^p < q*q ∧ x^p%q = r)
  let V := fun p : ℕ => (R p).image (· ^ p)
  have pre (p x : ℕ) (hx : x ∈ R p) :
      x < q ∧ 10*x^p < q*q ∧ x^p%q = r :=
    ⟨mem_range.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have covered : M ⊆ B.biUnion A ∪ E.biUnion V ∪ V 2 ∪ V 5 := by
    intro m hM
    obtain ⟨_, hi,eq,pp,np⟩ := hm m hM
    obtain ⟨b,e,hb,he,hx⟩ := (isPrimePow_nat_iff m).mp pp
    have exp : 2 ≤ e := by
      by_contra! h
      rw [show e = 1 by omega, pow_one] at hx
      exact np (hx ▸ hb)
    by_cases low : b < 10^h
    · have unit := coprime_ten_of_pow_mod (dvd_pow_self 10 (by omega : d ≠ 0)) he hc
        (show b^e%10^d = r by rw [hx,eq])
      have keep : b ∉ ({2,5} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton]
        rintro (rfl|rfl) <;> revert unit <;> decide
      have good : b ∈ B := mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨low,hb⟩,keep⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨b,good,mem_filter.mpr ⟨hM,e,hx⟩⟩)))
    obtain ⟨p,x,hp,le,small,xp⟩ := represent hh (show m < 10^d*10^d by omega)
      (le_of_not_gt low) exp hx
    have image : m ∈ V p := mem_image.mpr
      ⟨x, mem_filter.mpr ⟨mem_range.mpr small,by rw [xp]; exact ⟨hi,eq⟩⟩,xp⟩
    by_cases p2 : p = 2
    · exact mem_union_left _ (mem_union_right _ (p2 ▸ image))
    by_cases p5 : p = 5
    · exact mem_union_right _ (p5 ▸ image)
    have good : p ∈ E := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le,hp⟩, by simp [p2,p5]⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,good,image⟩)))
  have smallB : (B.biUnion A).card ≤ B.card := by
    apply singleton_union
    intro b hb
    refine one_per_base q r b (Nat.mem_primesBelow.mp (mem_sdiff.mp hb).1).2
      (hc.pow_right d) (A b) ?_
    intro m hh'
    obtain ⟨hM,pow⟩ := mem_filter.mp hh'
    obtain ⟨lo,hi,eq,_⟩ := hm m hM
    have large : q ≤ m := by
      by_contra! h
      rw [Nat.mod_eq_of_lt h] at eq
      omega
    exact ⟨large, by dsimp [q]; omega, eq, pow⟩
  have smallE : (E.biUnion V).card ≤ E.card := by
    apply singleton_union
    intro p hp
    obtain ⟨le,hne⟩ := mem_sdiff.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hne
    exact Finset.card_image_le.trans (few_roots hd hr hc (Nat.mem_primesLE.mp le).2 hne.1 hne.2
      (R p) (fun x hx => ⟨(pre p x hx).1,(pre p x hx).2.2⟩))
  have sqB := count_sq hd hc (R 2) (fun x h => (pre 2 x h).2)
  have fifthB := count_fifth hd hc (R 5) (fun x h => (pre 5 x h).2)
  refine (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ?_ (Finset.card_image_le.trans fifthB)))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans sqB))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add smallB smallE)

-- Separate the two residue classes that can contain squares.
-- In each case one may choose the split point to minimize the bound.
def H1 : Prop :=
  ∀ d r : ℕ, 7 ≤ d → let q := 10^d
    r < q → q ≤ 10*r → r.Coprime 10 → ¬ r.Prime →
    (r%40 = 1 ∨ r%40 = 9) →
    ∃ h : ℕ, 1 ≤ h ∧
      ((primesBelow (10^h)) \ {2,5}).card + ((primesLE (2*d/h)) \ {2,5}).card + 5 <
      Set.ncard {m : ℕ | r < m ∧ 10*m < q*q ∧ m%q = r ∧ IsPrimePow m}

def H2 : Prop :=
  ∀ d r : ℕ, 7 ≤ d → let q := 10^d
    r < q → q ≤ 10*r → r.Coprime 10 → ¬ r.Prime →
    (r%40 ≠ 1 ∧ r%40 ≠ 9) →
    ∃ h : ℕ, 1 ≤ h ∧
      ((primesBelow (10^h)) \ {2,5}).card + ((primesLE (2*d/h)) \ {2,5}).card + 1 <
      Set.ncard {m : ℕ | r < m ∧ 10*m < q*q ∧ m%q = r ∧ IsPrimePow m}

theorem main : H1 → H2 → OMA.R_oeis_a111677_R2_H1_R1.H2 := by
  classical
  intro sqcase other d r _ q hq hr lo hc np
  have hd : 4 ≤ d := by
    by_contra! hd
    have : 10^d ≤ 10^3 := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [q] at hq
    omega
  by_cases small : d ≤ 6
  · obtain ⟨p,_,result⟩ := short_prefixes q r (by dsimp [q]; interval_cases d <;> decide) lo hr hc
    exact ⟨p,result⟩
  let P := fun m : ℕ => r < m ∧ 10*m < q*q ∧ m%q = r ∧ IsPrimePow m
  let M := (range (q*q)).filter P
  have sizes : Set.ncard {m : ℕ | P m} = M.card := by
    have eq : {m : ℕ | P m} = (M : Set ℕ) := by
      ext m
      simp only [M, Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, mem_range]
      exact ⟨fun h => ⟨by have := h.2.1; omega,h⟩, And.right⟩
    rw [eq,Set.ncard_coe_finset]
  by_contra! no_prime
  have upper (h : ℕ) (hh : 1 ≤ h) :=
    proper_bound (by omega : 3 ≤ d) hr hc hh M (by
      intro m hm
      obtain ⟨_,lower,cap,res,pp⟩ := mem_filter.mp hm
      exact ⟨lower,cap,res,pp,fun pm => (no_prime m pm res).not_gt cap⟩)
  by_cases yes : r%40 = 1 ∨ r%40 = 9
  · obtain ⟨h,hh,many⟩ := sqcase d r (by omega) hr lo hc np yes
    have few := upper h hh
    rw [if_pos yes] at few
    exact many.not_ge (sizes.trans_le (by rw [Nat.add_assoc _ 4 1] at few; exact few))
  · obtain ⟨h,hh,many⟩ := other d r (by omega) hr lo hc np (not_or.mp yes)
    have few := upper h hh
    rw [if_neg yes, Nat.add_zero] at few
    exact many.not_ge (sizes.trans_le few)

end OMA.R_oeis_a111677_R2_H1_R1_H2_R1
