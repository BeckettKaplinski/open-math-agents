import OMAReductions.R_oeis_a236765_R1

-- Credit: @king-p3nguin
-- Source: https://oeis.org/A236765 (Zhi-Wei Sun, part (i))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b403aa4fc1f8afbc9d2c217d89e587b55e23eb8/reductions/oeis-a236765.R1.lean (finite range by @ToshikiShimizu)

namespace A236765Cert
open OMA.S_oeis_a236765

/- A236765, finite verification.
   The data below only propose witnesses. The kernel checks the primality
   decision, consecutive prime indices, divisor sums and each decomposition.
   No counts from the published table enter the proof. -/

/- Every composite in the range has a proper prime factor at most 140.
Truncating at n−1 also handles primes at most 140. -/
def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n.gcd (min 140 (n-1)).factorial = 1)

/-- Check the successive entries of T as the argument of the prime count
runs from x (inclusive) to x + len (exclusive). -/
def scan (T : ℕ → ℕ) (stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => decide (r = stop)
  | len + 1, x, r =>
    if primeFlag x then
      decide (T (r+1) = x) && scan T stop len (x+1) (r+1)
    else scan T stop len (x+1) r

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f i && every f i

def divSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => divSum n i + if i ∣ n then i else 0

def witness (T K : ℕ → ℕ) (n : ℕ) : Bool :=
  if 6 < n ∧ n ≠ 18 then
    let k := K n
    let m := n - k^2
    let q := divSum (k^2) (k^2 + 1) + T m - 1
    decide (1 < k ∧ 1 < m ∧ k^2 + m = n ∧ q ≤ 19600) && primeFlag q
  else true

theorem primeFlag_iff {n : ℕ} (hn : n ≤ 19600) : primeFlag n = true ↔ n.Prime := by
  rw [primeFlag, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨h, hc⟩
    by_contra hnp
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hb := hp.two_le
    have hl : n.minFac ≤ min 140 (n-1) := by
      refine le_min ?_ ?_
      · nlinarith
      · have : n.minFac < n := by nlinarith
        omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hl)
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  · intro hp
    refine ⟨hp.two_le, hp.coprime_iff_not_dvd.mpr ?_⟩
    rw [hp.dvd_factorial]
    have h := hp.two_le
    omega

theorem every_spec {f : ℕ → Bool} {n : ℕ} (h : every f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 i hlt

def Correct (T : ℕ → ℕ) (x r : ℕ) : Prop :=
  Nat.count Nat.Prime x = r ∧ ∀ m : ℕ, 0 < m → m ≤ r → pr m = T m

theorem scan_spec {T : ℕ → ℕ} {stop len x r : ℕ} (h : Correct T x r)
    (hx : x + len ≤ 19600) (hc : scan T stop len x r = true) :
    Correct T (x + len) stop := by
  induction len generalizing x r with
  | zero =>
    rw [scan, decide_eq_true_eq] at hc
    subst stop
    exact h
  | succ len ih =>
    rw [scan] at hc
    rw [show x + (len+1) = (x+1) + len by omega]
    have hf := primeFlag_iff (show x ≤ 19600 by omega)
    by_cases hp : x.Prime
    · rw [if_pos (hf.mpr hp), Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ih ?_ (by omega) hc.2
      constructor
      · rw [Nat.count_succ, if_pos hp, h.1]
      · intro m hm hu
        rcases Nat.eq_or_lt_of_le hu with rfl | hlt
        · rw [pr, Nat.add_sub_cancel, ← h.1, Nat.nth_count hp, h.1, hc.1]
        · exact h.2 m hm (Nat.le_of_lt_succ hlt)
    · rw [if_neg (mt hf.mp hp)] at hc
      refine ih ?_ (by omega) hc
      exact ⟨by rw [Nat.count_succ, if_neg hp, Nat.add_zero, h.1], h.2⟩

theorem table_spec {T B : ℕ → ℕ} (h0 : B 0 = 0)
    (h : every (fun i => scan T (B (i+1)) 185 (185*i) (B i)) 94 = true) :
    ∀ i ≤ 94, Correct T (185*i) (B i) := by
  intro i hi
  induction i with
  | zero =>
    rw [h0, Nat.mul_zero]
    exact ⟨Nat.count_zero _, by intros; omega⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact scan_spec (ih (by omega)) (by omega) (every_spec h i hi)

theorem divSum_spec (n : ℕ) (hn : n ≠ 0) :
    divSum n (n+1) = ∑ d ∈ n.divisors, d := by
  have he : n.divisors = (Finset.range (n+1)).filter (fun d => d ∣ n) := by
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1), h.1⟩,
      fun h => ⟨h.2, hn⟩⟩
  have aux (t : ℕ) : divSum n t = ∑ i ∈ Finset.range t, if i ∣ n then i else 0 := by
    induction t with
    | zero => simp [divSum]
    | succ t ih => rw [divSum, Finset.sum_range_succ, ih]
  rw [he, Finset.sum_filter]
  exact aux _

theorem finite_pairs (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
  rintro ⟨k, m⟩ ⟨_, _, he, _⟩
  change k^2 + m = n at he
  change k ≤ n ∧ m ≤ n
  have := Nat.le_self_pow (by decide : 2 ≠ 0) k
  omega

theorem witness_spec {T K : ℕ → ℕ} {n : ℕ}
    (hT : ∀ m : ℕ, 0 < m → m ≤ 2000 → pr m = T m)
    (hn : 6 < n) (he : n ≠ 18) (hu : n ≤ 2000)
    (h : witness T K n = true) : 0 < a n := by
  let k := K n
  let m := n - k^2
  let q := divSum (k^2) (k^2 + 1) + T m - 1
  rw [witness, if_pos ⟨hn, he⟩] at h
  change (decide (1 < k ∧ 1 < m ∧ k^2 + m = n ∧ q ≤ 19600) && primeFlag q) = true at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hm, hs, hq⟩, hf⟩ := h
  refine (Set.ncard_pos (finite_pairs n)).mpr ⟨(k,m), hk, hm, hs, ?_⟩
  change ((∑ d ∈ (k^2).divisors, d) + pr m - 1).Prime
  rw [hT m (by omega) (by omega), ← divSum_spec _ (pow_ne_zero 2 (by omega : k ≠ 0))]
  exact (primeFlag_iff hq).mp hf

theorem assemble (T B K : ℕ → ℕ) (h0 : B 0 = 0) (ht : B 94 = 2000)
    (hc : every (fun i => scan T (B (i+1)) 185 (185*i) (B i)) 94 = true)
    (hw : every (fun j => every (fun i => witness T K (100*j+i+1)) 100) 20 = true) :
    OMA.R_oeis_a236765_R1.H1 := by
  have hT := table_spec h0 hc 94 le_rfl
  rw [ht] at hT
  intro n hn he hu
  apply witness_spec (K := K) hT.2 hn he hu
  have h := every_spec (every_spec hw ((n-1)/100) (by omega)) ((n-1)%100) (by omega)
  rwa [show 100*((n-1)/100) + (n-1)%100 + 1 = n by omega] at h

/- Each table is a little-endian array with the least significant field
   at index zero. The first stores the m-th prime (15 bits, index 1 to
   2000). The second stores the count of primes below 185*i (11 bits).
   The last proposes a k for each n (5 bits). Values outside the tested
   domain carry no mathematical assertion. -/
def primes (i : ℕ) : ℕ :=
  ((0x43ed87d70f9e1f0c3cf878f0ef61dac3af87530e961c9c38d87170da61abc34f86730cde199c327864b0c7e187c30785e30b8e16ec2d385970b1615ac29d852f0a46144c285850709f6139c26184b70956129c243845f08a6111c21f8433081e102c1f983e707be0f3c1cb837f06f60dbc1ab832705ee0bbc16b82cb056609fc13b826b04ce090c1158223042e084c0f981ef03ae06fc0db817b02de058c0a981470246043c06d80cf018602ec045808700fe018c02b804b008600dbffd7fe2ffadff4bfdd7fa6ff35fdfbfad7f22fe2dfbebf797ecefd95fafbf597e82fcf5f9dbf377e1afc2df7fbeef7dcefb85f6dbed77d92fb15f61bebf7d7afae5f50be877d02f9ddf32be637caef905f19be2f7c52f88df0ebe117c1ef825f02bdf37b9ef725ee0bdbb7b6af6bded5bd9d7b2ef645ec2bd7b7af2f5d5eb9bd6f7a86f4fde9bbd337a5af485e8fbd1b7a32f435e81bcf779e2f37de6ebcd1798ef2fde5abca7792ef225e42bc7178d6f195e2dbc53789ef10de1abc29783ef05de08bc0d7802effddfabbe377c2ef5dde8bbcb7786eee5ddbbbad774eee95dcfbb9b7712ee05dbdbb7176beed65da9bb457672ecb5d91bb217636ec45d81bafd75e6ebadd72bae175aaeb35d5bbaa9754aea1dd3cba6d74cee98dd2dba517496e8c5d15ba27743ee855d09ba0373f6e7bdcf5b9e573bae735cdfb9bb7366e6bdcd3b9a17336e655cc8b98b7306e5f5cbcb96b72b6e535ca0b93d725ee4a5c92b923723ae405c7fb8e371c2e375c6bb8d5719ee325c62b8b7714ee265c47b87d70e2e1bdc32b85f70aee14dc25b8477082e0d5c19b8217016e015bfbb7f36fe2df7dbeab7c96f56dea5bd1b78d6efeddd5bb0b75d6e9edd25ba2b73f6e36dc1db81b7016deedba5b71b6d16d9adaedb5cb6af6d5ada3db45b66d6cd6d985b2cb6536c9ed935b1db6376c6ad8c5b11b6116c0ed815af7b5e76bbad755ae1b5bf6b7ad6ddad0b59b6b32d63dac6b5816afad5edabbb5716aded595aa8b5416a76d4cda96b51d6a2ed425a7fb4f169c2d34da64b4bb695ed295a4eb4976922d22da40b46d68d2d18da2bb455688ad0dda0db4196826d03da00b3fd67e2cfad9e9b3cb6782cee59d6b3a36742ce0d9bfb37966e6cdad9b3b35f66b6cd1d9a0b335665eccad992b30765f2cbcd976b2e965a2cb3d965b2c9656ecacd956b2a7653eca65946b27b64eec9d5937b26b64c6c97592cb2356452c87590bb2156412c7fd8fbb1ed63b6c7558e3b1c36362c6a58cfb1996322c5fd8b9b16d62cec5858aeb14b628ac50d89cb12d624ec48588cb1096206c3f587db0ef61cac37d86bb0d16196c31d85fb0b96152c28d84ab091610ac1f583cb07160cec16d82cb0556076c0dd814b023601ac0057fcaff55fdabf9d7eeafdb5fa2bf3d7e1afb35f56be957c1af815efabdd57b7af575ea2bd357a5af455e82bca5793af115e16bc25782aeeb5dcebb4d766aec35d82badd758aea55d46ba7574bae935d0ab9fd73cae6f5cb6b95d71fae395c6eb8cd716ae255c3eb865706ae075c06b8056efadd35b8eb7156daadb35b52b6856cead895ae2b5956b0ad4d5a92b50d69dad1f5a3ab41d67facef59d2b38d670acdb599eb32d65bacb3595ab27d649ac875902b1dd634ac5958aeb10561cac35585eb08d60bac0f5812aff55fcabf357d6af9d5e6abbd5752ae955d1ab99572eae355bdab6f56daada55aaab4f5696acfd59eab335662ac9d589aafb55e2abad571aadd559aab1555daab9553aaa5d545aa895506a9cd536aa6b54caa97d52aaa4f545ea89550eaa135402a7cd4f6a9e953c6a75d4eaa9c3537ea6ad4d3a9a15336a63d4c3a98352eaa5bd4b4a96552baa51d49fa9235242a445482a90351eea3b546fa8db51b2a355460a8bd5176a27d44ba88150eaa19d430a85d50b6a145424a83f507aa0c5410a81f5036a04d406a80750069fbd3f1a7d14f8a9f053dca7b34f5e9e9d3cea79b4f2a9dfd3bba7734eda9dad3afa7554ea69d3539ba7354e329c5d37aa6ef4dba9b55365a6c94d869acd356a69f4d369a3d341a6814cf699bd334a6654cb2994d325a63f4c7698d5314a6274c2a983d305a6054bf297dd2f0a5d94b9e97352dea5b14b56967d2cea5974b2696352c0a5734a9e952d2a1a53d4a62949d28ca5134a0e940527da4f749ea937d26ea4d949ae9335265a4c5497692d5257a4a14936921523fa47d48f291ad233a45f489a910d220a43d4852906520ba40b480a8fe51f9a3ef47c68f751eaa3c9478a8efd1d8a3ad474e8e551c7a38346d68d8d1aca35346a28d1519aa333465e8ca5193a30b46128c0d17ba2ed45ca8b8516da2bd456e8a8d14fa29d45228a1d142a27f44ea89cd133a263449e892d11ca23144568895110a21b441e8825101a1fb43ea87c50f4a1e543ba875d0e3a1c1436a86cd0d7a1a1432e86550c2a17d42e6857d0ada159429e85250a0a1354226843507fa0fb41de83b5073a0e3418a830d05ca0b141568285044a07d40ee81a5032a06340be8145026a047406680b5014a027403a806d0089fff3fe67facff39fe13fa67eecfda9faf3f4a7e74fcc9f973f227e14fbd9f753ece7d44fa59f493e727c6cf879f0d3e027bf4f7b9eef3dc67b74f659ec73d8a7b04f5d9ead3d427a54f479e893ce279b4f279e4d3c9278f4f179e2b3c4a785cf099e0b3c0e7804efc9df53bc2776ceeb9dc53b6e76cced39da53b3e7664eca9d893b0e75f4ebd9d753ae275a4eb19d5d3aa6752cea09d3f3a7274d4e919d213a367424e7c9cf339c27324e5b9cb5394a728ce4c9c8d39167204e399c55389e712ce229c3d386670b4e159c273832704ce049bf737de6f64deb9bd1378a6efcdd39b9d37226e0cdbf9b7336d66d94dac9b55369e6d1cda09b3b366e6cc4d979b2536466c14d7f9afb35e66b8cd6b9ad5359e6b24d5c9ab1355a6aacd539a9335126a1cd3e9a7b34d669a4d289a4d347e68d4d179a2d34466884d0b9a11340a680ccfe99ed33b6673cce399b5336266accd499a33332665ccc9998132f2656cca89949328a64ccc98991b322a63f4c7a98eb31ca637cc6c98d731a2631cc6098b9316662b4c53989d3136623cc42987f30fa61dcc38986730aa6134c249843307660dcc1a981d3026601cbff97f52fe65fa4bf097d52f965f24bdf97b92f665e94bcf979b2f2a5e34bbd97772ec65d74ba097332e4e5c8cb8797092df25bdcb7696eb2dca5b84b6d96d92da65b3cb6196bd2d6a5abcb54969f2d2e5a4cb3a966f2cda59a4b2a964f2c8a58f4b1c96332c4a586cb0c96152c26583cb0496072bee575cae695c52b8256ecada959b2b2e5644ac795832afe55f4ab595672aca557caa495432a8254f4a9b952b2a525494a8f95172a22542ca8294e729c65354a6594bd296e52c4a50949f29325234a3a947128de51aca2c944d288a50eca19942f2842506c9ff93f927e64fb49f593df27b24f549e193bb275e4e7c9ce939327224e2c9c3938126f64db49b4936726ba4d5c9a79349268a4d0c99b932d264e4c64986930725fa4b7c96892cd25824afc95c92b525664abc94b928f24fa49e4939927124be494c9239241246e48c491592292446487c90e920d23f647d48f791e723ae47448e291c32356469c8d291a1233646348c1918122de45a48b1915f22b2451c8a29139225a449c88a910b220a43f487990f121ce432486090bb216242bc85290a3213a424c8489087210a41ec83c907320d2414481f903d207240ac8129021203e403c8018ffd1ff63fbc7f48fd91fa63f447dd8fb51f663eb47d38fa31f423e547bf8f6b1ece3d6c7ac8f531e9e3d347a38f431e623ca47928f171e1a3c2c7838ef91dde3bb476d8ed51da23b0c75c8eb71d623a6c74a8e8f1d0e39f473a8e711cd6397472c8e571c9638ec71a8e2f1c4e388470e8e171c1237fc6fe8df31bce37946ed8dd51ba637346e48dc71b7a36dc6d58da31b1a362c6c38d851b0235e46b48d551a9e34fc69e8d2d1a56348468f8d131a1e340c6808cfb19ee33c46758ce519c6331c65d8cb9196a32cc64e8c95192232246418c7718e631b46308c5f18b631046188c2f184a30446058c0717f62fd45f48be117ba2f3c5e58bc317722edc5cd8b9917262e345c48b7b16de2d945ae8b5716a22d1c59f8b2d16522c8c58d8b1516222c0c5798af115da2b9c5728ad9159e2b0455e8ab515562aa454f8a99152e2a4c5458a85150229fc53d8a7514de299c5318a6114ae292451e8a391462288450f8a1313fa27dc4fa89ef13d6278c4ec89c7135a26a44d1899b131e26244c2897712e225ac4af895912aa253c4a68949128624d4497892b124a248c48e8907120a23e447a88ef11d2238446e88db1196230c45f88bd115a229444f889b110621c4434885f10ba21644298851108220fc4198829104e208c4108815101e20143fb87ed0fd61f843ed87d30f9e1f343e487c30f761ed43cf879d0f1a1e2c3bc87730eda1d843ab87550ea21d3c3a587450e6e1c9c38f87130e121bf437d86f70de21b7c36c86d30d9a1b1435d86b90d5a1a8c350869d0d0a1a0c33f86790cca196c32a86530c9a192432386410c7a18bc31586230c3e185c308860d0c0e17ec2f985e70bb617542e885cf0b9617242df85b30b5a16ac2d3859f0b3216542c9858f0b0215dc2b2855d0aae154429785290a4e146c28b85150a22142c284850309fe13f427584e109aa133c26684c7098212f425884a909461274249848b090211fc234846308ba11542278449088a110c21f842d084e109420d8419081e102420383fd07f60fd41f883e507be0f5c1e883cb078e0ee41d983ad07520e841cb838f07160ddc1b9837106da0d7c1ad835906aa0d1c19e833b066e0cd41958329063a0c4c182830105f20bd417782e705c60b7416b82cf058a0af415982ab054a0a8414a8293051a0a1c141828104ee09ac134826504be096412b82510496090411d8239046608b4111821d041608240fe81f703e607ac0f381df03a6073c0e681c9038206ec0db81b1035e06940d18199032206340c2817f02f605d40b7816702c205740ad8151029604f409c81370266049408d8119022a043c0868107020203ec07880ef01d2039407180df01a6031c06280c1017e02d405980ad014e028c04e8097012a022c044808300fe01c4036806b00ce0194030805900a6013c0248047008600f401d8035005e00ac0148025003e007400b8013002200340058007000a000c0010000 : ℕ) >>> (15 * i)) % 32768

def counts (i : ℕ) : ℕ :=
  ((0x1f43defa9f2fe17ba763ea3cfb93f14e03baf6d6c6d5da6f44e7accd9472062dc35816f9ddeb8f6ced058daef59aaa541a5f472844f79c33365cca39211ea334528770920a3fe7daf65e1bab734e21b8b5a690cc98e3095e2b71622b2538a1d3825a48e8c10d2043d4754df1aa3265e0b294a26846c828e91a42e84e8830ca12415000 : ℕ) >>> (11 * i)) % 2048

def choices (i : ℕ) : ℕ :=
  ((0x3244a2116822186431046208ab31c461886410928108871088a2884610ca31106429c441a90b1106410cc51894528ca62084511124108c320882114494888620885408642904220c4220c872884319442109231148418c6510844208c318882108c31086d20842198c51106211068138c4318851916310864210a320c441906420c42494651144520c431884821087111a2414464186528c88118a310c45191a42908218ca3190a21096258884218633088210c65188441090320d4518c621948f120a43086a115244c0482908630902291222984321091190a81912240a24108852152b190a4108622906318842210a611845118a3490a3190c2108a42088a1a483110c9488a32188328c62114642904610c47288445144228c424086328843188c32904a29885788a530cc2198a2108651110410864108c3208e2110c22086919ca8298c21906231063188c4220a51888a10c431244228d24118431904620c44288474084418d0218849108623090330d261a08522085408a7195231088248c65110861186618c86120a512c8249463198452188518862190a5214a67086220c84408c61184910882394a419444114831906210c832884820c83210a4314a6108831248319043110a41946410c4220c851a4623106410d23118a63088a310622992410c49190a312446288c4288e3308e2190671952310ca2488832148220ca22084510d0210c82208431144410cc539462190c311447488a548864124441958218ca41088b188843904310cc218ca229486191631088228843110c3388c2198453196322062209033086530c4a2246412487114c2118621888248ca42186220c4219102110a220c432156341448208831084429442194841106311466288842088b190641090319062214421a0a911886118a250c69190a45148b110442888228883291222886420ca62086610c423088328c44194c3108a418846290842110318c43220821904520e08188a221043411042908410ca91084410c431084628ca2408441908219c431bc6418ca3310a211044114a33088448c621986410c4810ca218845190c2388e220cc218c621084330ca620847208a41888510862408451884410849198e41096411c6c10865310a318862108a31106320c83288c2110e2188e2208a51108231063210441086418c4428c821884510c4840846208834a04210d0858843110a5308631108418c6220c6310cc421482398c310c44129022904510ce2188451108318c62208481a0a41904a2906249464110423188311062294423086220c8620c6228882288c3190421108610c64190a380c6228842218a31086540c44488831208348c43288641988c19083108c34988211485208c218c671086518c8418c82188624084210c8241465290a318882210a3318451888410862208a2114441104320c8210d02294822104350c64288432a06620843110a32a44520842508c31906210c6610842194832a0621104210ca5694622104218c4311842191e81904311066188621086510c4611442190861088218c821088220883308e2128e510883210621104220843110632086420864114421984221c84220a21146210c6310883194c330c462084520c84110631088219082108a2110441088218c6221483220421886218ca440ca220844114441106210c8310862108c31104218c821146210c422108218c621084310c43108821004210c43108421000000000 : ℕ) >>> (5 * i)) % 32

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem rankTest : every (fun i => scan primes (counts (i+1)) 185 (185*i) (counts i)) 94 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem rowTest : every (fun j => every (fun i => witness primes choices (100*j+i+1)) 100) 20 = true := by
  decide +kernel

end A236765Cert

open A236765Cert

theorem OMA.solution : OMA.R_oeis_a236765_R1.H1 := by
  exact assemble primes counts choices (by decide +kernel) (by decide +kernel) rankTest rowTest
