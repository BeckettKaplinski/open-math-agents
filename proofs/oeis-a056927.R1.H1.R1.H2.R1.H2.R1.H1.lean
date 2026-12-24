import OMAReductions.R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a056927.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a056927.R1.H1.R1.H2.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ m : ℕ, 363 < m → m ≤ 663 → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

namespace OMA.P_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private def powMod (a e m : ℕ) : ℕ := powModAux 24 a e m

private lemma powModAux_eq : ∀ (fuel a e m : ℕ), 0 < m → e < 2 ^ fuel →
    powModAux fuel a e m = a ^ e % m
  | 0, a, e, m, _, hlt => by
    have he : e = 0 := by omega
    subst he
    simp [powModAux]
  | fuel + 1, a, e, m, hm, hlt => by
    unfold powModAux
    by_cases he : e = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hlt2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_eq fuel a (e / 2) m hm hlt2]
      by_cases hmod : e % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        simp [Nat.mul_mod]
      · simp only [hmod, ↓reduceIte]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        simp [Nat.mul_mod]

private lemma prime_of_lucas (p a : ℕ) (hp : 2 ≤ p) (hplt : p < 2 ^ 24)
    (h1 : powMod a (p - 1) p = 1)
    (h2 : ∀ q : ℕ, q.Prime → q ∣ p - 1 → powMod a ((p - 1) / q) p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hp0 : 0 < p := by omega
  have h1' : a ^ (p - 1) % p = 1 % p := by
    rw [← powModAux_eq 24 a (p - 1) p hp0 (by omega), ← powMod, h1, Nat.mod_eq_of_lt (by omega)]
  have hx1 : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 p).mpr h1'
  have hx2 : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
    intro q hq hqd hcontra
    rw [← Nat.cast_pow] at hcontra
    have hcontra' : a ^ ((p - 1) / q) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff (a ^ ((p - 1) / q)) 1 p).mp (by simpa using hcontra)
    have hmod : a ^ ((p - 1) / q) % p = 1 := by
      change a ^ ((p - 1) / q) % p = 1 % p at hcontra'
      rwa [Nat.mod_eq_of_lt (show 1 < p by omega)] at hcontra'
    have hdivlt : (p - 1) / q < 2 ^ 24 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    exact h2 q hq hqd (by rw [powMod, powModAux_eq 24 a ((p - 1) / q) p hp0 hdivlt, hmod])
  have hord : orderOf (a : ZMod p) = p - 1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) hx1 hx2
  let u : (ZMod p)ˣ := ⟨(a : ZMod p), (a : ZMod p) ^ (p - 2),
    by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hx1],
    by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, hx1]⟩
  have hordu : orderOf u = p - 1 := by
    rw [← orderOf_units]
    exact hord
  have hdvd : p - 1 ∣ Nat.totient p := by
    rw [← hordu, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hle : p - 1 ≤ Nat.totient p := Nat.le_of_dvd (Nat.totient_pos.mpr hp0) hdvd
  by_contra hnp
  rcases Nat.exists_prime_and_dvd (by omega : p ≠ 1) with ⟨d, hd, hdp⟩
  have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd hp0 hdp) (fun h => hnp (h ▸ hd))
  have hsub : (Finset.range p).filter p.Coprime ⊆ Finset.erase (Finset.erase (Finset.range p) 0) d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · intro hxd
      subst hxd
      have hcop := hx.2
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hdp] at hcop
      exact hd.ne_one hcop
    · intro hx0
      subst hx0
      have hcop := hx.2
      rw [Nat.coprime_zero_right] at hcop
      omega
  have hcard : Nat.totient p ≤ (Finset.erase (Finset.erase (Finset.range p) 0) d).card := by
    change ((Finset.range p).filter p.Coprime).card ≤ _
    exact Finset.card_le_card hsub
  have hd0 : d ∈ Finset.erase (Finset.range p) 0 := by
    simp [Finset.mem_erase, Finset.mem_range, hd.ne_zero, hd_lt]
  have h0r : (0 : ℕ) ∈ Finset.range p := by simp [hp0]
  rw [Finset.card_erase_of_mem hd0, Finset.card_erase_of_mem h0r, Finset.card_range] at hcard
  omega

private def prodFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodFac rest

private lemma prime_dvd_prodFac :
    ∀ (l : List (ℕ × ℕ)) {r : ℕ}, r.Prime → (∀ x ∈ l, x.1.Prime) → r ∣ prodFac l →
      ∃ x ∈ l, x.1 = r
  | [], r, hr, _, hd => by
    dsimp [prodFac] at hd
    have := Nat.le_of_dvd (by decide) hd
    have := hr.two_le
    omega
  | (q, e) :: rest, r, hr, hp, hd => by
    rw [prodFac] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · have hqr : r ∣ q := hr.dvd_of_dvd_pow h1
      have hq : q.Prime := hp (q, e) (List.mem_cons_self ..)
      exact ⟨(q, e), List.mem_cons_self .., (hq.dvd_iff_eq hr.ne_one).mp hqr⟩
    · rcases prime_dvd_prodFac rest hr (fun x hx => hp x (List.mem_cons_of_mem _ hx)) h2 with ⟨x, hx, hxq⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hxq⟩

private def smallPrime (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun d => decide (d < 2) || decide (q % d ≠ 0))

private lemma prime_of_smallPrime {q : ℕ} (h : smallPrime q = true) : q.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun d hd hdp => ?_⟩
  rcases h.2 d hd with hlt | hnd
  · by_cases hd0 : d = 0
    · subst hd0
      have := zero_dvd_iff.mp hdp
      omega
    · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hdp) hnd

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

set_option maxRecDepth 4000 in
private lemma smallPrimes_ok : smallPrimes.all smallPrime = true := by decide

private lemma prime_of_smallPrimes {q : ℕ} (h : q ∈ smallPrimes) : q.Prime := by
  have hall := smallPrimes_ok
  rw [List.all_eq_true] at hall
  exact prime_of_smallPrime (hall q h)

private def certs0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (211, 2, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (223, 3, [(2, 1), (3, 1), (37, 1)]),
  (227, 2, [(2, 1), (113, 1)]),
  (229, 6, [(2, 2), (3, 1), (19, 1)]),
  (233, 3, [(2, 3), (29, 1)]),
  (241, 7, [(2, 4), (3, 1), (5, 1)]),
  (257, 3, [(2, 8)]),
  (263, 5, [(2, 1), (131, 1)]),
  (269, 2, [(2, 2), (67, 1)]),
  (281, 3, [(2, 3), (5, 1), (7, 1)]),
  (283, 3, [(2, 1), (3, 1), (47, 1)]),
  (311, 17, [(2, 1), (5, 1), (31, 1)]),
  (317, 2, [(2, 2), (79, 1)]),
  (379, 2, [(2, 1), (3, 3), (7, 1)]),
  (409, 21, [(2, 3), (3, 1), (17, 1)]),
  (433, 5, [(2, 4), (3, 3)]),
  (463, 3, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (509, 2, [(2, 2), (127, 1)]),
  (619, 2, [(2, 1), (3, 1), (103, 1)]),
  (631, 3, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (673, 5, [(2, 5), (3, 1), (7, 1)]),
  (701, 2, [(2, 2), (5, 2), (7, 1)]),
  (809, 3, [(2, 3), (101, 1)]),
  (829, 2, [(2, 2), (3, 2), (23, 1)]),
  (857, 3, [(2, 3), (107, 1)]),
  (953, 3, [(2, 3), (7, 1), (17, 1)]),
  (977, 3, [(2, 4), (61, 1)]),
  (1019, 2, [(2, 1), (509, 1)]),
  (1097, 3, [(2, 3), (137, 1)]),
  (1163, 5, [(2, 1), (7, 1), (83, 1)]),
  (1171, 2, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (1193, 3, [(2, 3), (149, 1)]),
  (1217, 3, [(2, 6), (19, 1)]),
  (1231, 3, [(2, 1), (3, 1), (5, 1), (41, 1)]),
  (1249, 7, [(2, 5), (3, 1), (13, 1)]),
  (1327, 3, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (1553, 3, [(2, 4), (97, 1)]),
  (1579, 3, [(2, 1), (3, 1), (263, 1)]),
  (1613, 3, [(2, 2), (13, 1), (31, 1)]),
  (1619, 2, [(2, 1), (809, 1)]),
  (1699, 3, [(2, 1), (3, 1), (283, 1)]),
  (1907, 2, [(2, 1), (953, 1)]),
  (2069, 2, [(2, 2), (11, 1), (47, 1)]),
  (2531, 2, [(2, 1), (5, 1), (11, 1), (23, 1)]),
  (2551, 6, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (2617, 5, [(2, 3), (3, 1), (109, 1)]),
  (2689, 19, [(2, 7), (3, 1), (7, 1)]),
  (2693, 2, [(2, 2), (673, 1)]),
  (3011, 2, [(2, 1), (5, 1), (7, 1), (43, 1)]),
  (3163, 3, [(2, 1), (3, 1), (17, 1), (31, 1)]),
  (3251, 6, [(2, 1), (5, 3), (13, 1)]),
  (3301, 6, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (3793, 5, [(2, 4), (3, 1), (79, 1)]),
  (3797, 2, [(2, 2), (13, 1), (73, 1)]),
  (4451, 2, [(2, 1), (5, 2), (89, 1)]),
  (4463, 5, [(2, 1), (23, 1), (97, 1)]),
  (4481, 3, [(2, 7), (5, 1), (7, 1)]),
  (5387, 2, [(2, 1), (2693, 1)]),
  (5689, 11, [(2, 3), (3, 2), (79, 1)]),
  (6101, 2, [(2, 2), (5, 2), (61, 1)]),
  (6317, 2, [(2, 2), (1579, 1)]),
  (7027, 2, [(2, 1), (3, 1), (1171, 1)]),
  (7129, 7, [(2, 3), (3, 4), (11, 1)]),
  (7253, 2, [(2, 2), (7, 2), (37, 1)]),
  (7681, 17, [(2, 9), (3, 1), (5, 1)]),
  (8161, 7, [(2, 5), (3, 1), (5, 1), (17, 1)]),
  (8363, 2, [(2, 1), (37, 1), (113, 1)]),
  (8807, 5, [(2, 1), (7, 1), (17, 1), (37, 1)]),
  (9619, 2, [(2, 1), (3, 1), (7, 1), (229, 1)]),
  (11251, 13, [(2, 1), (3, 2), (5, 4)]),
  (11447, 5, [(2, 1), (59, 1), (97, 1)]),
  (11783, 5, [(2, 1), (43, 1), (137, 1)]),
  (12377, 6, [(2, 3), (7, 1), (13, 1), (17, 1)]),
  (12401, 3, [(2, 4), (5, 2), (31, 1)]),
  (12433, 13, [(2, 4), (3, 1), (7, 1), (37, 1)]),
  (13313, 3, [(2, 10), (13, 1)]),
  (13417, 5, [(2, 3), (3, 1), (13, 1), (43, 1)]),
  (13633, 5, [(2, 6), (3, 1), (71, 1)]),
  (14009, 3, [(2, 3), (17, 1), (103, 1)]),
  (14593, 5, [(2, 8), (3, 1), (19, 1)]),
  (14723, 2, [(2, 1), (17, 1), (433, 1)]),
  (16433, 3, [(2, 4), (13, 1), (79, 1)]),
  (19211, 6, [(2, 1), (5, 1), (17, 1), (113, 1)]),
  (19469, 2, [(2, 2), (31, 1), (157, 1)]),
  (20431, 3, [(2, 1), (3, 2), (5, 1), (227, 1)]),
  (20593, 5, [(2, 4), (3, 2), (11, 1), (13, 1)]),
  (21001, 11, [(2, 3), (3, 1), (5, 3), (7, 1)]),
  (22051, 3, [(2, 1), (3, 2), (5, 2), (7, 2)]),
  (22571, 6, [(2, 1), (5, 1), (37, 1), (61, 1)]),
  (24121, 13, [(2, 3), (3, 2), (5, 1), (67, 1)]),
  (26681, 6, [(2, 3), (5, 1), (23, 1), (29, 1)]),
  (28843, 2, [(2, 1), (3, 1), (11, 1), (19, 1), (23, 1)]),
  (31393, 5, [(2, 5), (3, 2), (109, 1)]),
  (34961, 3, [(2, 4), (5, 1), (19, 1), (23, 1)]),
  (37813, 2, [(2, 2), (3, 1), (23, 1), (137, 1)]),
  (39043, 2, [(2, 1), (3, 4), (241, 1)]),
  (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
  (45763, 5, [(2, 1), (3, 1), (29, 1), (263, 1)]),
  (48847, 3, [(2, 1), (3, 1), (7, 1), (1163, 1)]),
  (52267, 2, [(2, 1), (3, 1), (31, 1), (281, 1)])
]

private def certs1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (52817, 3, [(2, 4), (3301, 1)]),
  (53017, 5, [(2, 3), (3, 1), (47, 2)]),
  (58417, 5, [(2, 4), (3, 1), (1217, 1)]),
  (62501, 2, [(2, 2), (5, 6)]),
  (64067, 5, [(2, 1), (103, 1), (311, 1)]),
  (69941, 2, [(2, 2), (5, 1), (13, 1), (269, 1)]),
  (75079, 3, [(2, 1), (3, 2), (43, 1), (97, 1)]),
  (81611, 2, [(2, 1), (5, 1), (8161, 1)]),
  (87037, 2, [(2, 2), (3, 1), (7253, 1)]),
  (90749, 2, [(2, 2), (7, 2), (463, 1)]),
  (122021, 2, [(2, 2), (5, 1), (6101, 1)]),
  (125003, 2, [(2, 1), (62501, 1)]),
  (132499, 2, [(2, 1), (3, 2), (17, 1), (433, 1)]),
  (133963, 2, [(2, 1), (3, 1), (83, 1), (269, 1)]),
  (134171, 6, [(2, 1), (5, 1), (13417, 1)]),
  (135427, 2, [(2, 1), (3, 1), (22571, 1)]),
  (136943, 5, [(2, 1), (13, 1), (23, 1), (229, 1)]),
  (138389, 2, [(2, 2), (29, 1), (1193, 1)]),
  (139883, 2, [(2, 1), (69941, 1)]),
  (141397, 2, [(2, 2), (3, 1), (11783, 1)]),
  (142897, 5, [(2, 4), (3, 1), (13, 1), (229, 1)]),
  (144407, 5, [(2, 1), (103, 1), (701, 1)]),
  (145931, 2, [(2, 1), (5, 1), (14593, 1)]),
  (147457, 10, [(2, 14), (3, 2)]),
  (148997, 3, [(2, 2), (193, 2)]),
  (150551, 7, [(2, 1), (5, 2), (3011, 1)]),
  (151253, 2, [(2, 2), (37813, 1)]),
  (152111, 7, [(2, 1), (5, 1), (7, 1), (41, 1), (53, 1)]),
  (153689, 3, [(2, 3), (19211, 1)]),
  (155251, 2, [(2, 1), (3, 3), (5, 3), (23, 1)]),
  (156817, 7, [(2, 4), (3, 4), (11, 2)]),
  (158407, 3, [(2, 1), (3, 1), (17, 1), (1553, 1)]),
  (160001, 3, [(2, 8), (5, 4)]),
  (161611, 2, [(2, 1), (3, 1), (5, 1), (5387, 1)]),
  (163223, 5, [(2, 1), (81611, 1)]),
  (164837, 2, [(2, 2), (7, 2), (29, 2)]),
  (166471, 3, [(2, 1), (3, 1), (5, 1), (31, 1), (179, 1)]),
  (168109, 2, [(2, 2), (3, 1), (14009, 1)]),
  (169751, 17, [(2, 1), (5, 3), (7, 1), (97, 1)]),
  (171401, 3, [(2, 3), (5, 2), (857, 1)]),
  (173059, 2, [(2, 1), (3, 1), (28843, 1)]),
  (174737, 3, [(2, 4), (67, 1), (163, 1)]),
  (176401, 23, [(2, 4), (3, 2), (5, 2), (7, 2)]),
  (178091, 6, [(2, 1), (5, 1), (11, 1), (1619, 1)]),
  (179779, 2, [(2, 1), (3, 1), (19, 2), (83, 1)]),
  (181499, 2, [(2, 1), (90749, 1)]),
  (183191, 7, [(2, 1), (5, 1), (7, 1), (2617, 1)]),
  (184901, 2, [(2, 2), (5, 2), (43, 2)]),
  (186629, 2, [(2, 2), (13, 1), (37, 1), (97, 1)]),
  (188359, 3, [(2, 1), (3, 1), (31393, 1)]),
  (190097, 3, [(2, 4), (109, 2)]),
  (191861, 3, [(2, 2), (5, 1), (53, 1), (181, 1)]),
  (193601, 6, [(2, 6), (5, 2), (11, 2)]),
  (195389, 2, [(2, 2), (48847, 1)]),
  (197137, 7, [(2, 4), (3, 2), (37, 2)]),
  (198929, 3, [(2, 4), (12433, 1)]),
  (200713, 5, [(2, 3), (3, 1), (8363, 1)]),
  (202519, 3, [(2, 1), (3, 2), (11251, 1)]),
  (204311, 14, [(2, 1), (5, 1), (20431, 1)]),
  (206123, 2, [(2, 1), (7, 1), (14723, 1)]),
  (207941, 2, [(2, 2), (5, 1), (37, 1), (281, 1)]),
  (209767, 6, [(2, 1), (3, 1), (34961, 1)]),
  (211619, 2, [(2, 1), (11, 1), (9619, 1)]),
  (213449, 3, [(2, 3), (26681, 1)]),
  (215297, 3, [(2, 8), (29, 2)]),
  (217157, 2, [(2, 2), (233, 2)]),
  (219031, 6, [(2, 1), (3, 1), (5, 1), (7, 2), (149, 1)]),
  (220901, 2, [(2, 2), (5, 2), (47, 2)]),
  (222787, 2, [(2, 1), (3, 2), (12377, 1)]),
  (224677, 2, [(2, 2), (3, 2), (79, 2)]),
  (226601, 3, [(2, 3), (5, 2), (11, 1), (103, 1)]),
  (228509, 2, [(2, 2), (7, 1), (8161, 1)]),
  (230431, 3, [(2, 1), (3, 1), (5, 1), (7681, 1)]),
  (232333, 5, [(2, 2), (3, 1), (19, 1), (1019, 1)]),
  (234259, 2, [(2, 1), (3, 1), (39043, 1)]),
  (236207, 5, [(2, 1), (89, 1), (1327, 1)]),
  (238151, 7, [(2, 1), (5, 2), (11, 1), (433, 1)]),
  (240101, 3, [(2, 2), (5, 2), (7, 4)]),
  (242069, 2, [(2, 2), (73, 1), (829, 1)]),
  (244043, 2, [(2, 1), (122021, 1)]),
  (246017, 3, [(2, 8), (31, 2)]),
  (248021, 2, [(2, 2), (5, 1), (12401, 1)]),
  (250007, 5, [(2, 1), (125003, 1)]),
  (252013, 6, [(2, 2), (3, 1), (21001, 1)]),
  (254021, 2, [(2, 2), (5, 1), (13, 1), (977, 1)]),
  (256049, 3, [(2, 4), (13, 1), (1231, 1)]),
  (258067, 2, [(2, 1), (3, 7), (59, 1)]),
  (260111, 13, [(2, 1), (5, 1), (19, 1), (37, 2)]),
  (262147, 2, [(2, 1), (3, 1), (43691, 1)]),
  (264211, 2, [(2, 1), (3, 1), (5, 1), (8807, 1)]),
  (266261, 3, [(2, 2), (5, 1), (13313, 1)]),
  (268343, 5, [(2, 1), (134171, 1)]),
  (270407, 5, [(2, 1), (53, 1), (2551, 1)]),
  (272507, 2, [(2, 1), (13, 1), (47, 1), (223, 1)]),
  (274579, 2, [(2, 1), (3, 1), (45763, 1)]),
  (276707, 2, [(2, 1), (31, 1), (4463, 1)]),
  (278801, 3, [(2, 4), (5, 2), (17, 1), (41, 1)]),
  (280909, 7, [(2, 2), (3, 5), (17, 2)]),
  (283027, 2, [(2, 1), (3, 1), (43, 1), (1097, 1)]),
  (285161, 3, [(2, 3), (5, 1), (7129, 1)])
]

private def certs2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (287297, 3, [(2, 6), (67, 2)]),
  (289453, 2, [(2, 2), (3, 1), (24121, 1)]),
  (291619, 2, [(2, 1), (3, 2), (17, 1), (953, 1)]),
  (293767, 3, [(2, 1), (3, 1), (11, 1), (4451, 1)]),
  (295937, 3, [(2, 10), (17, 2)]),
  (298153, 10, [(2, 3), (3, 2), (41, 1), (101, 1)]),
  (300317, 2, [(2, 2), (75079, 1)]),
  (302507, 2, [(2, 1), (151253, 1)]),
  (304709, 2, [(2, 2), (17, 1), (4481, 1)]),
  (306919, 3, [(2, 1), (3, 2), (17, 2), (59, 1)]),
  (309137, 3, [(2, 4), (139, 2)]),
  (311371, 2, [(2, 1), (3, 1), (5, 1), (97, 1), (107, 1)]),
  (313603, 2, [(2, 1), (3, 1), (52267, 1)]),
  (315851, 2, [(2, 1), (5, 2), (6317, 1)]),
  (318103, 3, [(2, 1), (3, 1), (53017, 1)]),
  (320377, 5, [(2, 3), (3, 1), (7, 1), (1907, 1)]),
  (322627, 2, [(2, 1), (3, 1), (17, 1), (3163, 1)]),
  (324901, 7, [(2, 2), (3, 2), (5, 2), (19, 2)]),
  (327193, 5, [(2, 3), (3, 1), (13633, 1)]),
  (329489, 3, [(2, 4), (20593, 1)]),
  (331777, 5, [(2, 12), (3, 4)]),
  (334093, 2, [(2, 2), (3, 1), (11, 1), (2531, 1)]),
  (336403, 2, [(2, 1), (3, 2), (11, 1), (1699, 1)]),
  (338731, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (1613, 1)]),
  (341057, 3, [(2, 6), (73, 2)]),
  (343411, 2, [(2, 1), (3, 1), (5, 1), (11447, 1)]),
  (345749, 2, [(2, 2), (13, 1), (61, 1), (109, 1)]),
  (348149, 2, [(2, 2), (87037, 1)]),
  (350503, 3, [(2, 1), (3, 1), (58417, 1)]),
  (352837, 14, [(2, 2), (3, 6), (11, 2)]),
  (355261, 6, [(2, 2), (3, 1), (5, 1), (31, 1), (191, 1)]),
  (357611, 2, [(2, 1), (5, 1), (11, 1), (3251, 1)]),
  (360007, 31, [(2, 1), (3, 1), (29, 1), (2069, 1)]),
  (362407, 5, [(2, 1), (3, 1), (11, 1), (17, 2), (19, 1)]),
  (364829, 2, [(2, 2), (223, 1), (409, 1)]),
  (367243, 5, [(2, 1), (3, 1), (97, 1), (631, 1)]),
  (369673, 5, [(2, 3), (3, 1), (73, 1), (211, 1)]),
  (372107, 5, [(2, 1), (7, 2), (3797, 1)]),
  (374557, 2, [(2, 2), (3, 1), (7, 4), (13, 1)]),
  (377011, 3, [(2, 1), (3, 2), (5, 1), (59, 1), (71, 1)]),
  (379459, 2, [(2, 1), (3, 3), (7027, 1)]),
  (381937, 5, [(2, 4), (3, 1), (73, 1), (109, 1)]),
  (384403, 2, [(2, 1), (3, 1), (64067, 1)]),
  (386887, 6, [(2, 1), (3, 1), (17, 1), (3793, 1)]),
  (389381, 2, [(2, 2), (5, 1), (19469, 1)]),
  (391879, 3, [(2, 1), (3, 4), (41, 1), (59, 1)]),
  (394393, 5, [(2, 3), (3, 1), (16433, 1)]),
  (396919, 6, [(2, 1), (3, 2), (22051, 1)]),
  (399433, 7, [(2, 3), (3, 1), (11, 1), (17, 1), (89, 1)]),
  (401957, 2, [(2, 2), (317, 2)]),
  (404497, 5, [(2, 4), (3, 2), (53, 2)]),
  (407047, 6, [(2, 1), (3, 1), (179, 1), (379, 1)]),
  (409609, 11, [(2, 3), (3, 2), (5689, 1)]),
  (412171, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (1249, 1)]),
  (414737, 3, [(2, 4), (7, 2), (23, 2)]),
  (417317, 2, [(2, 2), (17, 2), (19, 2)]),
  (419921, 3, [(2, 4), (5, 1), (29, 1), (181, 1)]),
  (422537, 3, [(2, 3), (52817, 1)]),
  (425107, 2, [(2, 1), (3, 2), (11, 1), (19, 1), (113, 1)]),
  (427717, 2, [(2, 2), (3, 2), (109, 2)]),
  (430343, 5, [(2, 1), (11, 1), (31, 1), (631, 1)]),
  (432979, 2, [(2, 1), (3, 1), (7, 1), (13, 2), (61, 1)]),
  (435619, 2, [(2, 1), (3, 4), (2689, 1)]),
  (438253, 11, [(2, 2), (3, 1), (59, 1), (619, 1)])
]

private def allCerts : List (ℕ × ℕ × List (ℕ × ℕ)) := certs0 ++ certs1 ++ certs2

private def knownPrimes : List ℕ := allCerts.map Prod.fst

private def isKnownStatic (q : ℕ) : Bool :=
  (decide (q ≤ 200) && smallPrimes.contains q) || knownPrimes.contains q

private def checkCertStatic (c : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let p := c.1
  let a := c.2.1
  let f := c.2.2
  decide (2 ≤ p) &&
  decide (p < 2 ^ 24) &&
  decide (prodFac f = p - 1) &&
  f.all (fun x => decide (x.1 < p) && isKnownStatic x.1) &&
  decide (powMod a (p - 1) p = 1) &&
  f.all (fun x => decide (powMod a ((p - 1) / x.1) p ≠ 1))

set_option maxRecDepth 20000 in
private lemma certs0_ok : certs0.all checkCertStatic = true := by decide

set_option maxRecDepth 20000 in
private lemma certs1_ok : certs1.all checkCertStatic = true := by decide

set_option maxRecDepth 20000 in
private lemma certs2_ok : certs2.all checkCertStatic = true := by decide

private lemma allCerts_ok : allCerts.all checkCertStatic = true := by
  unfold allCerts
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨certs0_ok, certs1_ok⟩, certs2_ok⟩

private lemma knownPrimes_prime : ∀ p ∈ knownPrimes, p.Prime := by
  have hall := allCerts_ok
  rw [List.all_eq_true] at hall
  intro p hp
  induction p using Nat.strong_induction_on with
  | h p ih =>
    unfold knownPrimes at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨⟨p', a, f⟩, hmem, rfl⟩
    have hc := hall (p', a, f) hmem
    simp only [checkCertStatic, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨hp2, hplt⟩, hprod⟩, hfall⟩, h1⟩, h2⟩
    have hfprime : ∀ x ∈ f, x.1.Prime := by
      intro x hx
      rcases hfall x hx with ⟨hxlt, hxk⟩
      simp only [isKnownStatic, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.contains_eq_mem] at hxk
      rcases hxk with ⟨_, hsp⟩ | hkp
      · exact prime_of_smallPrimes hsp
      · exact ih x.1 hxlt hkp
    refine prime_of_lucas p' a hp2 hplt h1 fun q hq hqd => ?_
    rw [← hprod] at hqd
    rcases prime_dvd_prodFac f hq hfprime hqd with ⟨x, hx, rfl⟩
    exact h2 x hx

private lemma prime_of_isKnownStatic {q : ℕ} (h : isKnownStatic q = true) : q.Prime := by
  simp only [isKnownStatic, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at h
  rcases h with ⟨_, hsp⟩ | hkp
  · exact prime_of_smallPrimes hsp
  · exact knownPrimes_prime q hkp

private def checkAllWitnesses : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, p :: rest =>
    let m := 364 + 2 * idx
    isKnownStatic p && decide (m ^ 2 < p) && decide (p < (m + 1) ^ 2) &&
      checkAllWitnesses (idx + 1) rest

private lemma checkAllWitnesses_mem :
    ∀ (ws : List ℕ) (idx k : ℕ),
      checkAllWitnesses idx ws = true → k < ws.length →
      ∃ p : ℕ, (364 + 2 * (idx + k)) ^ 2 < p ∧ p < (364 + 2 * (idx + k) + 1) ^ 2 ∧ p.Prime
  | [], _, _, _, hklt => by simp at hklt
  | p :: rest, idx, 0, hall, _ => by
    simp only [checkAllWitnesses, Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨p, by simpa using hall.1.1.2, by simpa using hall.1.2, prime_of_isKnownStatic hall.1.1.1⟩
  | _ :: rest, idx, k + 1, hall, hklt => by
    simp only [checkAllWitnesses, Bool.and_eq_true] at hall
    simp only [List.length_cons] at hklt
    have ih := checkAllWitnesses_mem rest (idx + 1) k hall.2 (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

private def witnesses : List ℕ := [132499, 133963, 135427, 136943, 138389, 139883, 141397, 142897, 144407, 145931, 147457, 148997, 150551, 152111, 153689, 155251, 156817, 158407, 160001, 161611, 163223, 164837, 166471, 168109, 169751, 171401, 173059, 174737, 176401, 178091, 179779, 181499, 183191, 184901, 186629, 188359, 190097, 191861, 193601, 195389, 197137, 198929, 200713, 202519, 204311, 206123, 207941, 209767, 211619, 213449, 215297, 217157, 219031, 220901, 222787, 224677, 226601, 228509, 230431, 232333, 234259, 236207, 238151, 240101, 242069, 244043, 246017, 248021, 250007, 252013, 254021, 256049, 258067, 260111, 262147, 264211, 266261, 268343, 270407, 272507, 274579, 276707, 278801, 280909, 283027, 285161, 287297, 289453, 291619, 293767, 295937, 298153, 300317, 302507, 304709, 306919, 309137, 311371, 313603, 315851, 318103, 320377, 322627, 324901, 327193, 329489, 331777, 334093, 336403, 338731, 341057, 343411, 345749, 348149, 350503, 352837, 355261, 357611, 360007, 362407, 364829, 367243, 369673, 372107, 374557, 377011, 379459, 381937, 384403, 386887, 389381, 391879, 394393, 396919, 399433, 401957, 404497, 407047, 409609, 412171, 414737, 417317, 419921, 422537, 425107, 427717, 430343, 432979, 435619, 438253]

set_option maxRecDepth 20000 in
private lemma witnesses_ok : decide (witnesses.length = 150) && checkAllWitnesses 0 witnesses = true := by decide

end OMA.P_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hm1 hm2 heven
  have hv := OMA.P_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H1.witnesses_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases heven with ⟨k, rfl⟩
  have hlt : k - 182 < OMA.P_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H1.witnesses.length := by omega
  have hres := OMA.P_oeis_a056927_R1_H1_R1_H2_R1_H2_R1_H1.checkAllWitnesses_mem _ 0 (k - 182) hv.2 hlt
  have hm : 364 + 2 * (0 + (k - 182)) = k + k := by omega
  rwa [hm] at hres
