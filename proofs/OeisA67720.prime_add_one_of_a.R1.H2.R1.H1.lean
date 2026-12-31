import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H2_R1
import Mathlib

private lemma totPM {p a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : Nat.Coprime (p ^ a) m) :
    Nat.totient (p ^ a * m) = p ^ (a - 1) * (p - 1) * Nat.totient m := by
  rw [Nat.totient_mul hm, Nat.totient_prime_pow hp ha]

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1.H1 := by
  intro k h1 h2 hev htot hpd hnp hsemi hsq hpow
  obtain ⟨j, rfl⟩ := hev
  have hj1 : 1 ≤ j := by omega
  have hj2 : j ≤ 150 := by omega
  interval_cases j
  · norm_num
  · norm_num
  · norm_num
  · exact absurd (hpow 2).1 (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hpd 7 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact (hnp (by norm_num)).elim
  · norm_num
  · exact absurd (hpow 2).2 (by norm_num)
  · exact absurd (hpow 3).1 (by norm_num)
  · norm_num
  · norm_num
  · rw [show (16 + 16) ^ 2 + 1 = 5^2 * (41^1) by norm_num, show (16 + 16) + 1 = 3^1 * (11^1) by norm_num, (show Nat.totient (5^2 * (41^1)) = 800 by rw [totPM (p := 5) (a := 2) (m := (41^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 41) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (3^1 * (11^1)) = 20 by rw [totPM (p := 3) (a := 1) (m := (11^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hpd 17 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hpd 19 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hsemi 13 149 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hsemi 5 461 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 41 61 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact (hnp (by norm_num)).elim
  · exact (hnp (by norm_num)).elim
  · norm_num
  · norm_num
  · exact absurd (hpd 31 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 17 241 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hpd 17 4 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hpd 37 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 19 4 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hpow 4).1 (by norm_num)
  · norm_num
  · exact (hnp (by norm_num)).elim
  · exact absurd (hpd 43 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact (hnp (by norm_num)).elim
  · exact absurd (hpd 23 4 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 47 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · rw [show (49 + 49) ^ 2 + 1 = 5^1 * (17^1 * (113^1)) by norm_num, show (49 + 49) + 1 = 3^2 * (11^1) by norm_num, (show Nat.totient (5^1 * (17^1 * (113^1))) = 7168 by rw [totPM (p := 5) (a := 1) (m := (17^1 * (113^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 17) (a := 1) (m := (113^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 113) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (3^2 * (11^1)) = 60 by rw [totPM (p := 3) (a := 2) (m := (11^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · norm_num
  · norm_num
  · exact absurd (hsemi 29 373 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact (hnp (by norm_num)).elim
  · norm_num
  · exact absurd (hsemi 41 317 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 29 4 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 59 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact (hnp (by norm_num)).elim
  · exact absurd (hpd 61 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpow 3).2 (by norm_num)
  · norm_num
  · rw [show (64 + 64) ^ 2 + 1 = 5^1 * (29^1 * (113^1)) by norm_num, show (64 + 64) + 1 = 3^1 * (43^1) by norm_num, (show Nat.totient (5^1 * (29^1 * (113^1))) = 12544 by rw [totPM (p := 5) (a := 1) (m := (29^1 * (113^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 29) (a := 1) (m := (113^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 113) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (3^1 * (43^1)) = 84 by rw [totPM (p := 3) (a := 1) (m := (43^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 43) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · norm_num
  · rw [show (66 + 66) ^ 2 + 1 = 5^2 * (17^1 * (41^1)) by norm_num, show (66 + 66) + 1 = 7^1 * (19^1) by norm_num, (show Nat.totient (5^2 * (17^1 * (41^1))) = 12800 by rw [totPM (p := 5) (a := 2) (m := (17^1 * (41^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 17) (a := 1) (m := (41^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 41) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (7^1 * (19^1)) = 108 by rw [totPM (p := 7) (a := 1) (m := (19^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 19) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hpd 67 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hsemi 17 1153 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 71 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 89 233 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 73 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hsemi 5 4621 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 37 641 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hpd 79 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact (hnp (by norm_num)).elim
  · norm_num
  · exact absurd (hpd 41 4 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · rw [show (84 + 84) ^ 2 + 1 = 5^2 * (1129^1) by norm_num, show (84 + 84) + 1 = 13^2 by norm_num, (show Nat.totient (5^2 * (1129^1)) = 22560 by rw [totPM (p := 5) (a := 2) (m := (1129^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 1129) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (13^2) = 156 by rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 2)] <;> norm_num)] at htot; norm_num at htot
  · exact (hnp (by norm_num)).elim
  · norm_num
  · rw [show (87 + 87) ^ 2 + 1 = 13^1 * (17^1 * (137^1)) by norm_num, show (87 + 87) + 1 = 5^2 * (7^1) by norm_num, (show Nat.totient (13^1 * (17^1 * (137^1))) = 26112 by rw [totPM (p := 13) (a := 1) (m := (17^1 * (137^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 17) (a := 1) (m := (137^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 137) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (5^2 * (7^1)) = 120 by rw [totPM (p := 5) (a := 2) (m := (7^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact (hnp (by norm_num)).elim
  · norm_num
  · norm_num
  · rw [show (91 + 91) ^ 2 + 1 = 5^4 * (53^1) by norm_num, show (91 + 91) + 1 = 3^1 * (61^1) by norm_num, (show Nat.totient (5^4 * (53^1)) = 26000 by rw [totPM (p := 5) (a := 4) (m := (53^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 53) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (3^1 * (61^1)) = 120 by rw [totPM (p := 3) (a := 1) (m := (61^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 61) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact (hnp (by norm_num)).elim
  · exact absurd (hsemi 29 1193 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 47 4 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hpd 97 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · rw [show (100 + 100) ^ 2 + 1 = 13^1 * (17^1 * (181^1)) by norm_num, show (100 + 100) + 1 = 3^1 * (67^1) by norm_num, (show Nat.totient (13^1 * (17^1 * (181^1))) = 34560 by rw [totPM (p := 13) (a := 1) (m := (17^1 * (181^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 17) (a := 1) (m := (181^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 181) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (3^1 * (67^1)) = 132 by rw [totPM (p := 3) (a := 1) (m := (67^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 67) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hpd 101 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact (hnp (by norm_num)).elim
  · exact absurd (hpd 103 2 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (104 + 104) ^ 2 + 1 = 5^1 * (17^1 * (509^1)) by norm_num, show (104 + 104) + 1 = 11^1 * (19^1) by norm_num, (show Nat.totient (5^1 * (17^1 * (509^1))) = 32512 by rw [totPM (p := 5) (a := 1) (m := (17^1 * (509^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 17) (a := 1) (m := (509^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 509) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (11^1 * (19^1)) = 180 by rw [totPM (p := 11) (a := 1) (m := (19^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 19) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · norm_num
  · exact absurd (hpd 53 4 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 107 2 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (108 + 108) ^ 2 + 1 = 13^1 * (37^1 * (97^1)) by norm_num, show (108 + 108) + 1 = 7^1 * (31^1) by norm_num, (show Nat.totient (13^1 * (37^1 * (97^1))) = 41472 by rw [totPM (p := 13) (a := 1) (m := (37^1 * (97^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 37) (a := 1) (m := (97^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 97) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (7^1 * (31^1)) = 180 by rw [totPM (p := 7) (a := 1) (m := (31^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 31) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hpd 109 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 29 1669 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact (hnp (by norm_num)).elim
  · norm_num
  · norm_num
  · exact (hnp (by norm_num)).elim
  · norm_num
  · exact absurd (hsemi 17 3221 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 59 4 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hpow 5).1 (by norm_num)
  · exact absurd (hpd 61 4 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 41 6 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 5 12301 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · rw [show (126 + 126) ^ 2 + 1 = 5^1 * (13^1 * (977^1)) by norm_num, show (126 + 126) + 1 = 11^1 * (23^1) by norm_num, (show Nat.totient (5^1 * (13^1 * (977^1))) = 46848 by rw [totPM (p := 5) (a := 1) (m := (13^1 * (977^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 13) (a := 1) (m := (977^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 977) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (11^1 * (23^1)) = 220 by rw [totPM (p := 11) (a := 1) (m := (23^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 23) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hpd 127 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hpd 43 6 (by norm_num) (by norm_num)) (by norm_num)
  · exact (hnp (by norm_num)).elim
  · norm_num
  · exact (hnp (by norm_num)).elim
  · exact absurd (hsemi 173 409 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hsemi 5 14797 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 137 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · exact absurd (hpd 139 2 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · norm_num
  · exact absurd (hpd 71 4 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hsemi 157 521 (by norm_num) (by norm_num)) (by norm_num)
  · rw [show (144 + 144) ^ 2 + 1 = 5^1 * (53^1 * (313^1)) by norm_num, show (144 + 144) + 1 = 17^2 by norm_num, (show Nat.totient (5^1 * (53^1 * (313^1))) = 64896 by rw [totPM (p := 5) (a := 1) (m := (53^1 * (313^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 53) (a := 1) (m := (313^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 313) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (17^2) = 272 by rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 17) (by norm_num : 0 < 2)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hsemi 37 2273 (by norm_num) (by norm_num)) (by norm_num)
  · norm_num
  · rw [show (147 + 147) ^ 2 + 1 = 13^1 * (61^1 * (109^1)) by norm_num, show (147 + 147) + 1 = 5^1 * (59^1) by norm_num, (show Nat.totient (13^1 * (61^1 * (109^1))) = 77760 by rw [totPM (p := 13) (a := 1) (m := (61^1 * (109^1))) (by norm_num) (by norm_num) (by norm_num), totPM (p := 61) (a := 1) (m := (109^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 109) (by norm_num : 0 < 1)] <;> norm_num), (show Nat.totient (5^1 * (59^1)) = 232 by rw [totPM (p := 5) (a := 1) (m := (59^1)) (by norm_num) (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num : Nat.Prime 59) (by norm_num : 0 < 1)] <;> norm_num)] at htot; norm_num at htot
  · exact absurd (hsemi 41 2137 (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hpd 149 2 (by norm_num) (by norm_num)) (by norm_num)
  · exact (hnp (by norm_num)).elim
