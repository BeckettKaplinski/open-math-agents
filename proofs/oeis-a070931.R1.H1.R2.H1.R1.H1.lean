import OMAReductions.R_oeis_a070931_R1_H1_R2_H1_R1

-- Step oeis-a070931.R1.H1.R2.H1.R1.H1: for every even u with 6 <= u <= 300, u^5 + u^3 + 1 lies strictly between a^2 and
-- (a + 1)^2 for a = isqrt(u^5 + u^3 + 1), so it is not a square (the prime hypothesis is unused).

private theorem nsq (a N z : ℕ) (h1 : a ^ 2 < N := by norm_num) (h2 : N < (a + 1) ^ 2 := by norm_num) : z ^ 2 ≠ N := by
  intro h
  subst h
  rcases Nat.lt_or_ge a z with hz | hz
  · have : (a + 1) ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hz 2
    omega
  · have : z ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hz 2
    omega

theorem OMA.solution : OMA.R_oeis_a070931_R1_H1_R2_H1_R1.H1 := by
  intro u z hu h5 hev _
  obtain ⟨k, rfl⟩ := hev
  have hk : k ≤ 150 := by omega
  have hk3 : 3 ≤ k := by omega
  interval_cases k
  exacts [nsq 89 _ z, nsq 182 _ z, nsq 317 _ z, nsq 500 _ z, nsq 735 _ z, nsq 1025 _ z, nsq 1376 _ z, nsq 1791 _ z, nsq 2272 _ z, nsq 2824 _ z, nsq 3449 _ z, nsq 4151 _ z, nsq 4932 _ z, nsq 5795 _ z, nsq 6743 _ z, nsq 7778 _ z, nsq 8904 _ z, nsq 10122 _ z, nsq 11435 _ z, nsq 12845 _ z, nsq 14354 _ z, nsq 15966 _ z, nsq 17681 _ z, nsq 19502 _ z, nsq 21431 _ z, nsq 23471 _ z, nsq 25623 _ z, nsq 27889 _ z, nsq 30271 _ z, nsq 32771 _ z, nsq 35392 _ z, nsq 38134 _ z, nsq 41000 _ z, nsq 43991 _ z, nsq 47110 _ z, nsq 50358 _ z, nsq 53736 _ z, nsq 57247 _ z, nsq 60892 _ z, nsq 64673 _ z, nsq 68592 _ z, nsq 72649 _ z, nsq 76848 _ z, nsq 81188 _ z, nsq 85673 _ z, nsq 90302 _ z, nsq 95079 _ z, nsq 100004 _ z, nsq 105080 _ z, nsq 110307 _ z, nsq 115686 _ z, nsq 121221 _ z, nsq 126911 _ z, nsq 132758 _ z, nsq 138764 _ z, nsq 144930 _ z, nsq 151258 _ z, nsq 157749 _ z, nsq 164404 _ z, nsq 171225 _ z, nsq 178213 _ z, nsq 185369 _ z, nsq 192695 _ z, nsq 200192 _ z, nsq 207861 _ z, nsq 215704 _ z, nsq 223722 _ z, nsq 231916 _ z, nsq 240287 _ z, nsq 248837 _ z, nsq 257568 _ z, nsq 266479 _ z, nsq 275573 _ z, nsq 284851 _ z, nsq 294314 _ z, nsq 303962 _ z, nsq 313798 _ z, nsq 323823 _ z, nsq 334037 _ z, nsq 344443 _ z, nsq 355040 _ z, nsq 365831 _ z, nsq 376816 _ z, nsq 387997 _ z, nsq 399374 _ z, nsq 410949 _ z, nsq 422723 _ z, nsq 434698 _ z, nsq 446873 _ z, nsq 459251 _ z, nsq 471833 _ z, nsq 484619 _ z, nsq 497611 _ z, nsq 510809 _ z, nsq 524215 _ z, nsq 537830 _ z, nsq 551656 _ z, nsq 565692 _ z, nsq 579940 _ z, nsq 594402 _ z, nsq 609078 _ z, nsq 623969 _ z, nsq 639076 _ z, nsq 654401 _ z, nsq 669945 _ z, nsq 685707 _ z, nsq 701690 _ z, nsq 717895 _ z, nsq 734322 _ z, nsq 750973 _ z, nsq 767848 _ z, nsq 784948 _ z, nsq 802275 _ z, nsq 819830 _ z, nsq 837613 _ z, nsq 855625 _ z, nsq 873868 _ z, nsq 892343 _ z, nsq 911049 _ z, nsq 929989 _ z, nsq 949164 _ z, nsq 968573 _ z, nsq 988219 _ z, nsq 1008102 _ z, nsq 1028223 _ z, nsq 1048583 _ z, nsq 1069184 _ z, nsq 1090025 _ z, nsq 1111108 _ z, nsq 1132434 _ z, nsq 1154003 _ z, nsq 1175817 _ z, nsq 1197877 _ z, nsq 1220183 _ z, nsq 1242737 _ z, nsq 1265539 _ z, nsq 1288590 _ z, nsq 1311891 _ z, nsq 1335443 _ z, nsq 1359247 _ z, nsq 1383304 _ z, nsq 1407614 _ z, nsq 1432179 _ z, nsq 1457000 _ z, nsq 1482077 _ z, nsq 1507411 _ z, nsq 1533003 _ z, nsq 1558854 _ z]
