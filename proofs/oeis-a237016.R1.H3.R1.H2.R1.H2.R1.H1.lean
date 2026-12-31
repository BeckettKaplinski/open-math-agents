import OMAReductions.R_oeis_a237016_R1_H3_R1_H2_R1_H2_R1

/-!
# Coprime rescaling of pairs with square divisor-sum product

For 1219 ≤ n ≤ 2436 the certificate gives a choice among three decompositions
of n. Each pair has square σ-product. The product of the summands in the
first pair divides 83!, and for the other two pairs it divides 449!.
Only 2, 3, 5 and 7 can divide all three products.

Thus we can take a pair coprime to a multiplier m if either
* all prime factors of m exceed 83, or
* all exceed 7 and at most one distinct prime factor is at most 449.

Multiplicativity then gives the conjectured decomposition of m*n for m > 0.
The three cutoffs are sharp for this coprime choice. The obstructions below
concern the choice at n, leaving other decompositions of m*n possible.
-/

namespace DivisorPairs

open ArithmeticFunction Finset

/- Sum paired divisors, counting the square root only once. -/
private def pairs (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    (if n % (k+1) = 0 then
      (k+1) + (if k+1 < n / (k+1) then n / (k+1) else 0)
     else 0) + pairs n k

def divSum (n : ℕ) : ℕ := pairs n n.sqrt

private lemma pairs_eq (n m : ℕ) :
    pairs n m = ∑ d ∈ Icc 1 m,
      if d ∣ n then d + (if d < n / d then n / d else 0) else 0 := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    have h : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [pairs, h, sum_insert (by simp), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

theorem divSum_eq {n : ℕ} (hn : 0 < n) : divSum n = sigma 1 n := by
  have cut : (Icc 1 n.sqrt).filter (· ∣ n) =
      n.divisors.filter (· ≤ n.sqrt) := by
    ext i
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hn.ne'⟩, h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩⟩
  let g (d : ℕ) := if n.sqrt < d then d else 0
  have split : (∑ d ∈ n.divisors, d) =
      ∑ d ∈ n.divisors, ((if d ≤ n.sqrt then d else 0) + g (n / d)) := by
    rw [sum_add_distrib, Nat.sum_div_divisors n g, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rcases le_or_gt d n.sqrt with h | h
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  rw [divSum, pairs_eq, ← sum_filter, cut, sum_filter, sigma_one_apply, split]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have he : n.sqrt < n / d ↔ d < n / d := by
    rw [Nat.sqrt_lt]
    conv_lhs => lhs; rw [← Nat.mul_div_cancel' hdvd]
    exact Nat.mul_lt_mul_right (Nat.div_pos (Nat.le_of_dvd hn hdvd) hp)
  by_cases h : d ≤ n.sqrt
  · simp [g, he, h]
  · have hlt : n / d < d := (Nat.div_lt_iff_lt_mul hp).mpr (Nat.sqrt_lt.mp (not_le.mp h))
    simp [g, he, h, not_lt.mpr hlt.le]

/- Row i stores three summands for n = i+1219, each in eleven bits,
least significant first. The other summands are determined by subtraction. -/
private def triples : ℕ := 0xa89c1387f11e23c1343807008e516a2e202a05402201b8373543706e0452e65cd0e03406919419833424e59cb00a28a514ba23146217c7e8fd17a01c03ba20520a45525d4ba47cd11a211444488a1439c7386204608c94c3486944e4d09a18f8f91f0860420843480700e74102e05a6f4ce99d29bb176207ccb1960340780f0386b4d69220a01400d9bdb7b00a3a0741345beb7d1401402898dcc39806002c05b9602a0554f8aa1544242a8556123fc7f8450220443e18630cc363046044c17c2fa7f004008f1c1582ab984788f6680280523c2764ee45288510ee00380778d082101e54628c5132534a6c31a434803a6e0dc3481dc3b9a2ab556a474320644622f45eb0f2f45e9fb84c0988dcd01a08d118a311140ee1dc502ec5d845c2d05a0203746eb5d0e61cc9f0a014071139a7388920e41b1b4a4948640c819050985b0b1800480926d4788f0852084107b241c8323e6e0dc03e3c678c2a0540a823c1c0380a513a2712206c0d85d2604c0005e63cc8d08c518a6104608c2f2084100c4108214fc668cd0732224441f90420803d4ca994704788f2674c0982280440880dc7f8ff58c1f03e0a2911220678340681442885136424448aae2ec5d8254748e81edf4be905c510a2022690d204d2704e0ebc9a1345101382746501602c2304608c81514228072410823814028057a00600cebc8e91d350bc9791e01fe3fd2100200407d29a5303c4388703e23a474450d01a014413827064690d21ec7d0fa04703c078209a0b411da6e8dd0a202a0563705c0b8b952ea5d1ed196328b10220440e01c0389b587b0f0a8b596b19d2e05c0ff30c619148fd1fa3ac0280518f738e707323c47801d1e23c8401382702924448a2d93426875930a6109cc09811fe01a0361c4388704b4968bc1d0110221200f21e470231462a2caf15e48ef69ed0b60b0160aa01602c6808710e3340680d1b80c01807e0fc1f889c3e87d44e28050179762ec41e0140281754428835ad91b22b963cc7931208410e146a8d51a02a0542e439672c6632064075965acb310f51ea00300600c0291422800400801196ff20f02911e23db22534a6bae224446689d53aad53de7bc34b48690005442884e6288510990c0181182304606a82684d2c00700e1986d4da93685b0b626e1c4380e40680d25d3666cc798fc1f82309592b8141002040580b015ba8140280060f41e64cb296503732a6542a81402847524a494f07e8fd0333f47e8510a2144285502a032a750ea10e516a2d2a26d4da0d4ff1fe5fa21c4389b28650cc59602c0de09492970a2604c0eb27e4fd422104207b14a2945daa6d4d85a4a694db30d11a23e94ba97138ac9592b903e07c0f22644c16c8e91d55cab9571182a45487a022044cf83e87d7f102a053870e41c8cb0a8150df40a81532af51ea2d540a815298ae15c354af95f3c83e07c3390d21a42740580b0e48190364a640c810824c498053706e00ee0f41e2ec1682d00704008110420840f9caf95f0a608c1191f532a6410c38870138a19436900b4169560c618d732604c0a80c098178c0f01e0551e03c1ea19e33c1a4348692f03e07c15544e89e01012024594fd1fa04c23c478940180312624c498bc1b83702ab06a0d3db0780f09e29b5363181f83f022528a5428008010ed284508214148291225b0b60062f25e40c03606c5282a8551d4524a4934004009fe410820c58b29650767d0fa3b45f0be17b8540a85f1d3ba70527f8ff2fd0ea1d4ba01a034004660cc10e410822374da9b50a0580b0a20618c32aa0500a05f2ae55d5f9e63cc5d9d8bb127c7f8ff3db32a654ca99532a1d84788f288c798f05704c098acb30660528118232f42d85b3ef042084c32684d10084e09c2168891140580b014498ee1dca802e05c3722a05424c320641361422845700c0187587b0f62e03c87902584b0967e83d87b674180300390ea1d58415c2b842965acb4d4d21a402304608d1bb0f61e88010821804949291c8618c30f68120243a0040080700180324d4929241b2a8550060e19c36a40080119826c4d80e208410361813022300d81b29e03e07cd03fc7f8578e39c7170220440300600c046190320061a23441b05a0b422c01602c8705c0b80549c1387b68e91d07601a0340300600c758088117d0420843e43fc7f80100200407409813072ca99529769ed3c8700a014474618c36821382700764ac94bd0e41c81f0738e70320640c8ba35a6b5002004004259632c78c4788f3e0294528a48e71cecf1e63cc4242d85b010020041362614c2cd1ba3743b02f85f08d63cc78740d81b0c094ba9745c708e11b204c099e30a2144314508a1444dc1b8117738e71078b616c291d3ba72449592b2a0048090c81fa3f4215652ca7442604c0d77d2fa59a0130263640c0181f0210421792b2564b437b6f6655d3ba72e60300629441a834691903202702a0540f01e03c310620c4113b606c0f305d8bb0660100201f0a0141d19742e8ebc0400847c0680d0571b0360fa1f43e82e9592b232a72ce58a80821049301402878d572ae2e20e01c06c2f45e81b0d21a40450da1b7c461cc3932666ccc6c96c2d85c85e8bd3cc798f313103c078d20e01c0ba0a514a26cc398716510a215d40dc1b8c3c2584b2b09592b0a43a27440aa2244417c348693346ccd99d80dc1b84f8bb176ad45d0ba0709592b1652b2564e40780f05080e81d320a1943345014028910cc1987e9c738e01201c038de4e69ccf51ea3d49a1d13a216e9f93f2521c83903db0f61e9b489913234d49a90fc1f83f1268300604c1572ae636be17c1ec5eebdc2e83a074704738e728439c7396c32c6595c1cb396c3d813025cc228450ae1542a98604d09a524658cb150594b2b0e57caf8ff1e43c8025c2b8526caa15409b4748e8228d81b03606c0d80500a0143530320658613426833592b2564cef5deb7b07c0f8ab882104594ca9951b219833077536a6cd98100205d1b536a2e04788f01b03606c2b9602c03482584b14a668cd1786e8dd19a04c09857c9312606eb29652c92ae55d878d01a094d92b255240e81d023618c30161dc3b84101082171c2ec5d8ba0ee1dc263526a45d824048550e05c082209a1348a18c318b05813023344688d1620780f0ec9d92704d8cb1960c0805008d908a114180280501e0330662f405c0ba9b5cab958f8e71ce144688d155c348690243de7bceb0a41488e0520a41ec03c078cb01c0389b00600c0f80d81b0b0c3987231592b24c40020041d0cc1986b4e59cb00f1b03602100500aa24ba17461a0d41a8196d6dac3a14428872c2885109a0a81531b5eebdc9db0d61aab83406811c0740e88e2f45e8700b01600a81c83908a750ea2985d8bb03404608c47d45a8b564690d208a668cd0ee0420845241f03e55c8991337d3c0780aa0540a84f87b8f75042a8550d908c1182d05a0b46cce71ce3d0e59cb30f0841080b8cc19807c0780f1a4038070ae23c4786a1cc39864db536a12c2584b24e1b2364078440880a9a7b4f1b01b8370050dc1b8bb8d11a2509a2b456cc688d104e5dcbb8399c738e460110221961d43a8130cc1988484c098ac91ba376e8740e803f07e0fcc489f13eab9572ae32c3c87910e0fc1f90a01702e0a11fa3f516030060501682d0f601602c4ac8410832ab196331e0680d0cf00f01e03813827196010022601762ecf00ba1742614da9b1546b4d691809a134e01c038047c3b8776cc01402b6539672c7201c0386a1602c066814428aee00600d5504508a36400801264580b024d23c478500a01402e80f01e6860f81f06f07c0f9030d21a41190e21c04c00c0196501a03400904208108700e02ee550aa1572444896535a6b47446e0dc0d41782f1b3230460620c41884084788f31e618c331b1ba374fa1f43e83c8618c33900a81502a0540a83e12c2581988710e138080102380a2144511442886e0660cc668088110222104218711d23ac58e59cb3cc798f309b19a3353f0080101dcbb9771cc118230f61bc37846a6c4d82e40b81702e108210f30520a49b0aa154bdd182300183606c01d0760ed9f01502aa2c0780f01e03c0780e01c0385e82d05a2bc0b0160a2010022a009612c63ab2564a5cd99b35dcbb97712200a0140280500a828700e02886f0de19561cc380a0540a80f8310625ca148290c4528a501305c0b83e0658cb3fc738e72b10e41c973003006b7185b0b2f08f11e0511762ec4606c0d8c9900a012884a094093222445420440880a0660cc09c0c01806b3e27c4a21442880a918a3108c0580b1700a21445e0de1bc760d21a405e108212e846e8dcd30d11a20882684d16c2f85f0e60ee1dd501182304ed5aab51967b8f70f60e61cc1e03c07830c22845046580b03453666cd63214428af00c819144288510a12684d01f2ec5d863d8630c014208411cc46e8dc0790821026c0700e444040082763fc7f84c1a03400d4578af08a144289d1604c08d101c03838129a5342a014028764788f0f198c31884983b0742a6f0de11104c098151ce39c44423046068690d221b1ba3740199632c1082885102c0680d05e22244446022044364438870d8528a50e72284500a0140284780c018596744e891c05e0bca80600c00a88991325a7b8f702602e05cf804208478c2d85b0a03f47e97d10a214de06e0dc00c2c0581b07b0f600f1f43e8cb00e01c5800400836a5d8bb26c4a694c5a0b41681f00c0182f06e0dc0690d21a4e40780f08e82204406821c43833002004758b616c750a815004a4608c2051d03a00782c058038d91b25e0680d02e5594b28eb2684d00c4040084ec9d93b00b1ba374c81903202213827000a8f11e2280aa1545503907250c2684d3644208407217a2f4011142287e9432863a27f8ff09e3e27c47301602c14d18a3121409c139e0302604b89ce39c9f94ca99540578af2b2390720c583e07c15139a735d8744e890a55cab86a1fe3fc8e00e01c44e1f43ea6d0b0160880200405b01a8355f023046003208410c41883101b800801252889112345f0be07f96c2d8c31292522ae210420464c29841500d01a0bc7c0f8026208411682ca595100640c8758c819023a0e81d096604c08ec00c018280c39874b0188312df122244560630c608c1182340a098131590420842500400855cab9575d029452a8802e05cd21a4348654ca99544e680d02e619632c91028050a2d4ca9932c6b4d680f1382700c00e01c5cc4d09a334a815011c4c2984160d81b08551d23a3e29cd398b7140280870600c00700580b0ec4608c2281d43a8be2a85502f4b616c00c0180326c06c0d80418730e7b04508a004008012384c698c871652ca6a8588b11042584b1544508a13088f11e23d4da9b57042084056508a114d81302658c770ee4c2208411d81fa3f4fe1382700a85d8bb23055cab9a04e69cc231762ec9b8208410c6b296520f0fa1f4b98580b008936a6d32a9a134201512a24870a8150aa80400808c540a804120a414bcaca5941e164ac9222420841234d89b0c8190320984540a8406985308bd3026043005a0b4244578af49a0b01613c564ac8b80f01e016c510a223a2845088732a654300600c00485a0b45acab9572c13026045114a2942842d85b00a6e8dd1d10720e5590200407444788f16e4809009b0b8170b62ae55c0615c2b82bc8811003216c2d8151382704287f8ff5082bc578ea07e0fc068720e48144408815c3807014c3fc7f8b496c2d82f42704e3b013827263554aa90080c0180203d87b0b20580b1592ca5946ca7e4fc148ab9572823b87722e2084115e0040082f4ca995334af95f190320640ca8330663dc510a21f0284509590780f0de03c07855cab9573dc440881b33486904d90420800c9592b2e01602c0d9130260ce99d2dc3fc2f85f284604c09ed14a294100700e0230770ee1a4348691632ae55c0f9602c015c0f01e20617c2f89341a83410020040210730e62842684d03a570814af15e2bcab8488910ae0540a8281ce39d0a1542a82d05a0b4294044089492d85b0cb00c0186200d01a034398730aa09a135271422840e40500a024594b28143706e00600c0180a0e61cc4fc6d4da81c2284513b2764ec8a4e39c71cca5d4ba3746e8dc020040082987e8fd2b20d81b1da208410ab9572ae12c2584b1180b01607c0941287e1432863b01c03801a640c80361a4348aaa604c0244770ee1089813028b38670c3b1542a898cfc1f8128288510291422842b94a294398528a50543a0741984208410e1522a42c0a11421b03606c01d02604cdf098130a6ce41c81502704e1090720e4180300603988f91f01008410a9d2a85514901d03a4d88f11e2ee50ca188d04608c20a4448805cc81901d0284509ae30c6184a294528918d69ad0b05e8bd030512a242c08a11403d1ba3701c8dd1b8af1542a87f2704e0804f51ea41e288510190320645d00b01611c3b8774f0805008053486910a8e71ce018618c311093126256510a200801002056401002424288510d92ae55c0317c2f80c4098135141602c0603526a4010740e826c1b8374aa2d85b0d80d21a4118340680e419833148084108100720e4cb132264104738e70bc0b81703613e27ca18680d07b0de1bc1a43486904647c8f89f942284288510a20f8284509c71f43e8c79903202882e85d2e861cc38510a2144a014028091c0f81f2ae0780f0981c03804d2084106cd39a734101dc3ba011b8370d99ce39c2e80300608c118230c602a0543321c438760010022301082106902204493a6c4d88dcf19e30e02a8551e402604c4608c11881409813344028050e7198330b18740e86880380711a39c738693c678ca10841083e0618c31742a8550a42c0580bd08f11e9690aa151b2658cb1d106e0dc3406e0dc888cb1964384a4948200660cc9b08a114348690d20de2d85b0132a8550330510a20345f0be1dc0e01c07518c3181b134268290118230d21a43489f042084521e03c0238ab957390680d003208c118858e61cc27d0aa151f43e87d1a0084108c801e03c854570ae

private def support (n k : ℕ) := k * (n-k)

private def test (n k B : ℕ) : Bool :=
  let v := divSum k * divSum (n-k)
  decide (0 < k ∧ 2*k < n ∧ v = v.sqrt * v.sqrt ∧ B % support n k = 0)

private def entry (i : ℕ) : ℕ := (triples >>> (33*i)) % 8589934592

private def row (i : ℕ) : Bool :=
  let n := i + 1219
  let w := entry i
  let a := w % 2048
  let b := w / 2048 % 2048
  let c := w / 4194304
  test n a (Nat.factorial 83) && test n b (Nat.factorial 449) &&
    test n c (Nat.factorial 449) &&
    decide (210^22 % Nat.gcd (support n a) (Nat.gcd (support n b) (support n c)) = 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 1218, row i.val = true := by
  decide +kernel


def Good (n k : ℕ) : Prop :=
  0 < k ∧ 2*k < n ∧ IsSquare (sigma 1 k * sigma 1 (n-k))

private theorem test_sound {n k B : ℕ} (h : test n k B = true) :
    Good n k ∧ support n k ∣ B := by
  unfold test at h
  dsimp only at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := of_decide_eq_true h
  rw [divSum_eq h₁, divSum_eq (by omega : 0 < n-k)] at h₃
  exact ⟨⟨h₁, h₂, ⟨_, h₃⟩⟩, Nat.dvd_iff_mod_eq_zero.mpr h₄⟩

private theorem select_first {m x : ℕ} (hm : ∀ p : ℕ, p.Prime → p ∣ m → 83 < p)
    (h : x ∣ Nat.factorial 83) : m.Coprime x := by
  apply Nat.coprime_of_dvd
  exact fun p hp hpm hpx => (hm p hp hpm).not_ge (hp.dvd_factorial.mp (hpx.trans h))

/-- Two sufficient conditions on the multiplier. In the second one only one
distinct prime at most U may divide it, with arbitrary multiplicity. -/
def Allowed (L B U m : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ m → B < p) ∨
  ((∀ p : ℕ, p.Prime → p ∣ m → L < p) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ m → q ∣ m → p ≤ U → q ≤ U → p = q)

def Avoids (n m : ℕ) : Prop := ∃ k, Good n k ∧ m.Coprime (k * (n-k))



theorem select_three {m x y z : ℕ} (hm : ∀ p : ℕ, p.Prime → p ∣ m → 7 < p)
    (hu : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ m → q ∣ m → p ≤ 449 → q ≤ 449 → p = q)
    (hx : x ∣ Nat.factorial 83) (hy : y ∣ Nat.factorial 449)
    (hz : z ∣ Nat.factorial 449) (hg : Nat.gcd x (Nat.gcd y z) ∣ 210 ^ 22) :
    m.Coprime x ∨ m.Coprime y ∨ m.Coprime z := by
  by_cases cx : m.Coprime x
  · exact Or.inl cx
  by_cases cy : m.Coprime y
  · exact Or.inr (Or.inl cy)
  refine Or.inr (Or.inr ?_)
  obtain ⟨p, hp, hpm, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp cx
  obtain ⟨q, hq, hqm, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp cy
  have bp : p ≤ 449 := ((Nat.Prime.dvd_factorial hp).mp (hpx.trans hx)).trans
    (by decide : 83 ≤ 449)
  have eq : q = p := hu q p hq hp hqm hpm
    ((Nat.Prime.dvd_factorial hq).mp (hqy.trans hy)) bp
  subst q
  apply Nat.coprime_of_dvd
  intro r hr hrm hrz
  have eq : r = p := hu r p hr hp hrm hpm
    ((Nat.Prime.dvd_factorial hr).mp (hrz.trans hz)) bp
  subst r
  have hd : p ∣ 210 := hp.dvd_of_dvd_pow
    ((Nat.dvd_gcd hpx (Nat.dvd_gcd hqy hrz)).trans hg)
  rw [show 210 = 2 * 3 * 5 * 7 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hd
  apply (hm p hp hpm).not_ge
  rcases hd with ((h | h) | h) | h
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 3) h).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide)
  · exact Nat.le_of_dvd (by decide : 0 < 7) h

theorem scaled {n k m : ℕ} (hk : 0 < k) (hk' : 2*k < n)
    (hs : IsSquare (sigma 1 k * sigma 1 (n-k))) (hm : 0 < m)
    (hc : m.Coprime (k * (n-k))) :
    ∃ j : ℕ, 0 < j ∧ 2*j < m*n ∧ IsSquare (sigma 1 j * sigma 1 (m*n-j)) := by
  obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hc
  refine ⟨m*k, Nat.mul_pos hm hk, ?_, ?_⟩
  · rw [← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hk' hm
  · rw [← Nat.mul_sub, isMultiplicative_sigma.map_mul_of_coprime h₁,
      isMultiplicative_sigma.map_mul_of_coprime h₂]
    obtain ⟨r, hr⟩ := hs
    exact ⟨sigma 1 m * r, by rw [mul_mul_mul_comm, hr, mul_mul_mul_comm]⟩


theorem uniform {n m : ℕ} (lo : 1218 < n) (hi : n ≤ 2436)
    (hm : Allowed 7 83 449 m) : Avoids n m := by
  have e := checked ⟨n-1219, by omega⟩
  change row (n-1219) = true at e
  unfold row at e
  dsimp only at e
  rw [Nat.sub_add_cancel (by omega : 1219 ≤ n), Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨ea, eb⟩, ec⟩, eg⟩ := e
  obtain ⟨ha, da⟩ := test_sound ea
  obtain ⟨hb, db⟩ := test_sound eb
  obtain ⟨hc, dc⟩ := test_sound ec
  rcases hm with h | ⟨h, hu⟩
  · exact ⟨_, ha, select_first h da⟩
  rcases select_three h hu da db dc (Nat.dvd_iff_mod_eq_zero.mpr eg) with h' | h' | h'
  · exact ⟨_, ha, h'⟩
  · exact ⟨_, hb, h'⟩
  · exact ⟨_, hc, h'⟩

theorem multiples {n m : ℕ} (lo : 1218 < n) (hi : n ≤ 2436)
    (pos : 0 < m) (hm : Allowed 7 83 449 m) :
    ∃ j : ℕ, 0 < j ∧ 2*j < m*n ∧ IsSquare (sigma 1 j * sigma 1 (m*n-j)) := by
  obtain ⟨k, ⟨h₁,h₂,h₃⟩, hc⟩ := uniform lo hi hm
  exact scaled h₁ h₂ h₃ pos hc

theorem band {n : ℕ} (lo : 1218 < n) (hi : n ≤ 2436) :
    ∃ j : ℕ, 0 < j ∧ 2*j < n ∧ IsSquare (sigma 1 j * sigma 1 (n-j)) := by
  have h : Allowed 7 83 449 1 := Or.inl (fun _ hp h => (hp.not_dvd_one h).elim)
  simpa only [one_mul] using multiples lo hi (by decide : 0 < 1) h

private def blocked (n m k : ℕ) : Bool :=
  let v := divSum k * divSum (n-k)
  decide (0 < k → 2*k < n → v = v.sqrt * v.sqrt → Nat.gcd m (support n k) ≠ 1)

private theorem obstruction {n m : ℕ}
    (h : ∀ k : Fin ((n+1)/2), blocked n m k.val = true) : ¬ Avoids n m := by
  rintro ⟨k, ⟨hk, hk', sq⟩, hc⟩
  have e := h ⟨k, by omega⟩
  change blocked n m k = true at e
  unfold blocked at e
  dsimp only at e
  rw [decide_eq_true_eq, divSum_eq hk, divSum_eq (by omega : 0 < n-k)] at e
  apply e hk hk' _ hc
  obtain ⟨a, ha⟩ := sq
  rw [ha, Nat.sqrt_eq]

def obstacle : ℕ := 83 * 103 * 149 * 167 * 449

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem failures :
    (¬ Avoids 2389 7) ∧ (¬ Avoids 1860 obstacle) ∧ (¬ Avoids 1947 (11*449)) := by
  refine ⟨obstruction ?_, obstruction ?_, obstruction ?_⟩ <;> decide +kernel

private theorem prime_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) :
    p = q := (Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one

/-- Each threshold is necessary for this uniform coprime choice of the base
summands, even with the other two thresholds unchanged. -/
theorem sharp :
    (Allowed 6 83 449 7 ∧ ¬ Avoids 2389 7) ∧
    (Allowed 7 82 449 obstacle ∧ ¬ Avoids 1860 obstacle) ∧
    (Allowed 7 83 448 (11*449) ∧ ¬ Avoids 1947 (11*449)) := by
  refine ⟨⟨Or.inr ⟨?_, ?_⟩, failures.1⟩, ⟨Or.inl ?_, failures.2.1⟩,
    ⟨Or.inr ⟨?_, ?_⟩, failures.2.2⟩⟩
  · intro p hp hd
    rw [prime_factor hp (by decide +kernel : Nat.Prime 7) hd]
    decide
  · intro p q hp hq hd he _ _
    rw [prime_factor hp (by decide +kernel : Nat.Prime 7) hd,
        prime_factor hq (by decide +kernel : Nat.Prime 7) he]
  · intro p hp hd
    rw [obstacle, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h) | h <;>
      rw [prime_factor hp (by decide +kernel) h] <;> decide
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h | h <;> rw [prime_factor hp (by decide +kernel) h] <;> decide
  · have uniq : ∀ p : ℕ, p.Prime → p ∣ 11*449 → p ≤ 448 → p = 11 := by
      intro p hp hd h
      rcases hp.dvd_mul.mp hd with a | a
      · exact prime_factor hp (by decide +kernel) a
      · have := prime_factor hp (by decide +kernel) a
        omega
    exact fun p q hp hq hd he h₁ h₂ => (uniq p hp hd h₁).trans (uniq q hq he h₂).symm

end DivisorPairs

theorem OMA.solution : OMA.R_oeis_a237016_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact DivisorPairs.band lo hi
