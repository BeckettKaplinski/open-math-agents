import OMAReductions.R_oeis_a351228_R1
open Nat

namespace OMA.Sol_oeis_a351228_R1_H1

open OMA.S_oeis_a351228

theorem ad_eq (n : ℕ) :
    ad n = ∑ p ∈ n.primeFactorsList.toFinset, n.primeFactorsList.count p * (n / p) := by
  unfold ad primeFactors
  simp_rw [primeFactorsList_count_eq]

theorem ckm1 (ν0 ν1 : _) (h : ad ν0 = ν1 := by
    rw [ad_eq]; simp [primeFactorsList_ofNat]) :
    ad ν0 = ν1 := h

def D0 := ckm1 0 0
theorem ckm2 (ν0 ν1 : _) (h : A276086 ν0 = ν1 := by
    simp [A276086, pe, nth_prime_zero_eq_two, nth_prime_one_eq_three,
      nth_prime_two_eq_five, nth_prime_three_eq_seven]) :
    A276086 ν0 = ν1 := h

def E0 := ckm2 0 1
def D1 := ckm1 1 0
def E1 := ckm2 1 2
def D2 := ckm1 2 1
def E2 := ckm2 2 3
def D3 := ckm1 3 1
def E3 := ckm2 3 6
def D4 := ckm1 4 4
def E4 := ckm2 4 9
def D5 := ckm1 5 1
def E5 := ckm2 5 18
def D6 := ckm1 6 5
def E6 := ckm2 6 5
def D7 := ckm1 7 1
def E7 := ckm2 7 10
def D8 := ckm1 8 12
def E8 := ckm2 8 15
def D9 := ckm1 9 6
def E9 := ckm2 9 30
def D10 := ckm1 10 7
def E10 := ckm2 10 45
def D11 := ckm1 11 1
def E11 := ckm2 11 90
def D12 := ckm1 12 16
def E12 := ckm2 12 25
def D13 := ckm1 13 1
def E13 := ckm2 13 50
def D14 := ckm1 14 9
def E14 := ckm2 14 75
def D15 := ckm1 15 8
def E15 := ckm2 15 150
def D16 := ckm1 16 32
def E16 := ckm2 16 225
def D17 := ckm1 17 1
def E17 := ckm2 17 450
def D18 := ckm1 18 21
def E18 := ckm2 18 125
def D19 := ckm1 19 1
def E19 := ckm2 19 250
def D20 := ckm1 20 24
def E20 := ckm2 20 375
def D21 := ckm1 21 10
def E21 := ckm2 21 750
def D22 := ckm1 22 13
def E22 := ckm2 22 1125
def D23 := ckm1 23 1
def E23 := ckm2 23 2250
def D24 := ckm1 24 44
def E24 := ckm2 24 625
def D25 := ckm1 25 10
def E25 := ckm2 25 1250
def D26 := ckm1 26 15
def E26 := ckm2 26 1875
def D27 := ckm1 27 27
def E27 := ckm2 27 3750
def D28 := ckm1 28 32
def E28 := ckm2 28 5625
def D29 := ckm1 29 1
def E29 := ckm2 29 11250
def D30 := ckm1 30 31
def E30 := ckm2 30 7
def D31 := ckm1 31 1
def E31 := ckm2 31 14
def D32 := ckm1 32 80
def E32 := ckm2 32 21
def D33 := ckm1 33 14
def E33 := ckm2 33 42
def D34 := ckm1 34 19
def E34 := ckm2 34 63
def D35 := ckm1 35 12
def E35 := ckm2 35 126
def D36 := ckm1 36 60
def E36 := ckm2 36 35
def D37 := ckm1 37 1
def E37 := ckm2 37 70
def D38 := ckm1 38 21
def E38 := ckm2 38 105
def D39 := ckm1 39 16
def E39 := ckm2 39 210
def D40 := ckm1 40 68
def E40 := ckm2 40 315
def D41 := ckm1 41 1
def E41 := ckm2 41 630
def D42 := ckm1 42 41
def E42 := ckm2 42 175
def D43 := ckm1 43 1
def E43 := ckm2 43 350
def D44 := ckm1 44 48
def E44 := ckm2 44 525
def D45 := ckm1 45 39
def E45 := ckm2 45 1050
def D46 := ckm1 46 25
def E46 := ckm2 46 1575
def D47 := ckm1 47 1
def E47 := ckm2 47 3150
def D48 := ckm1 48 112
def E48 := ckm2 48 875
def D49 := ckm1 49 14
def E49 := ckm2 49 1750
def D50 := ckm1 50 45
def E50 := ckm2 50 2625
def D51 := ckm1 51 20
def E51 := ckm2 51 5250
def D52 := ckm1 52 56
def E52 := ckm2 52 7875
def D53 := ckm1 53 1
def E53 := ckm2 53 15750
def D54 := ckm1 54 81
def E54 := ckm2 54 4375
def D55 := ckm1 55 16
def E55 := ckm2 55 8750
def D56 := ckm1 56 92
def E56 := ckm2 56 13125
def D57 := ckm1 57 22
def E57 := ckm2 57 26250
def D58 := ckm1 58 31
def E58 := ckm2 58 39375
def D59 := ckm1 59 1
def E59 := ckm2 59 78750
def D60 := ckm1 60 92
def E60 := ckm2 60 49
def D61 := ckm1 61 1
def E61 := ckm2 61 98
def D62 := ckm1 62 33
def E62 := ckm2 62 147
def D63 := ckm1 63 51
def E63 := ckm2 63 294
def D64 := ckm1 64 192
def E64 := ckm2 64 441
def D65 := ckm1 65 18
def E65 := ckm2 65 882
def D66 := ckm1 66 61
def E66 := ckm2 66 245
def D67 := ckm1 67 1
def E67 := ckm2 67 490
def D68 := ckm1 68 72
def E68 := ckm2 68 735
def D69 := ckm1 69 26
def E69 := ckm2 69 1470
def D70 := ckm1 70 59
def E70 := ckm2 70 2205
def D71 := ckm1 71 1
def E71 := ckm2 71 4410
def D72 := ckm1 72 156
def E72 := ckm2 72 1225
def D73 := ckm1 73 1
def E73 := ckm2 73 2450
def D74 := ckm1 74 39
def E74 := ckm2 74 3675
def D75 := ckm1 75 55
def E75 := ckm2 75 7350
def D76 := ckm1 76 80
def E76 := ckm2 76 11025
def D77 := ckm1 77 18
def E77 := ckm2 77 22050
def D78 := ckm1 78 71
def E78 := ckm2 78 6125
def D79 := ckm1 79 1
def E79 := ckm2 79 12250
def D80 := ckm1 80 176
def E80 := ckm2 80 18375
def D81 := ckm1 81 108
def E81 := ckm2 81 36750
def D82 := ckm1 82 43
def E82 := ckm2 82 55125
def D83 := ckm1 83 1
def E83 := ckm2 83 110250
def D84 := ckm1 84 124
def E84 := ckm2 84 30625
def D85 := ckm1 85 22
def E85 := ckm2 85 61250
def D86 := ckm1 86 45
def E86 := ckm2 86 91875
def D87 := ckm1 87 32
def E87 := ckm2 87 183750
def D88 := ckm1 88 140
def E88 := ckm2 88 275625
def D89 := ckm1 89 1
def E89 := ckm2 89 551250
def D90 := ckm1 90 123
def E90 := ckm2 90 343
def D91 := ckm1 91 20
def E91 := ckm2 91 686
def D92 := ckm1 92 96
def E92 := ckm2 92 1029
def D93 := ckm1 93 34
def E93 := ckm2 93 2058
def D94 := ckm1 94 49
def E94 := ckm2 94 3087
def D95 := ckm1 95 24
def E95 := ckm2 95 6174
def D96 := ckm1 96 272
def E96 := ckm2 96 1715
def D97 := ckm1 97 1
def E97 := ckm2 97 3430
def D98 := ckm1 98 77
def E98 := ckm2 98 5145
def D99 := ckm1 99 75
def E99 := ckm2 99 10290
def D100 := ckm1 100 140
def E100 := ckm2 100 15435

end OMA.Sol_oeis_a351228_R1_H1

open OMA.Sol_oeis_a351228_R1_H1 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a351228_R1.H1 := by
  intro k hk
  interval_cases k
  · exact ⟨fun h => absurd (h.symm.trans D0).symm (by rw [E0]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D1).symm (by rw [E1]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D2).symm (by rw [E2]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D3).symm (by rw [E3]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D4).symm (by rw [E4]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D5).symm (by rw [E5]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun _ => rfl, fun _ => by rw [D6, E6]⟩
  · exact ⟨fun h => absurd (h.symm.trans D7).symm (by rw [E7]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D8).symm (by rw [E8]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D9).symm (by rw [E9]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D10).symm (by rw [E10]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D11).symm (by rw [E11]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D12).symm (by rw [E12]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D13).symm (by rw [E13]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D14).symm (by rw [E14]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D15).symm (by rw [E15]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D16).symm (by rw [E16]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D17).symm (by rw [E17]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D18).symm (by rw [E18]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D19).symm (by rw [E19]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D20).symm (by rw [E20]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D21).symm (by rw [E21]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D22).symm (by rw [E22]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D23).symm (by rw [E23]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D24).symm (by rw [E24]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D25).symm (by rw [E25]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D26).symm (by rw [E26]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D27).symm (by rw [E27]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D28).symm (by rw [E28]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D29).symm (by rw [E29]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D30).symm (by rw [E30]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D31).symm (by rw [E31]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D32).symm (by rw [E32]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D33).symm (by rw [E33]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D34).symm (by rw [E34]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D35).symm (by rw [E35]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D36).symm (by rw [E36]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D37).symm (by rw [E37]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D38).symm (by rw [E38]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D39).symm (by rw [E39]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D40).symm (by rw [E40]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D41).symm (by rw [E41]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D42).symm (by rw [E42]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D43).symm (by rw [E43]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D44).symm (by rw [E44]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D45).symm (by rw [E45]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D46).symm (by rw [E46]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D47).symm (by rw [E47]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D48).symm (by rw [E48]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D49).symm (by rw [E49]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D50).symm (by rw [E50]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D51).symm (by rw [E51]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D52).symm (by rw [E52]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D53).symm (by rw [E53]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D54).symm (by rw [E54]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D55).symm (by rw [E55]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D56).symm (by rw [E56]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D57).symm (by rw [E57]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D58).symm (by rw [E58]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D59).symm (by rw [E59]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D60).symm (by rw [E60]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D61).symm (by rw [E61]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D62).symm (by rw [E62]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D63).symm (by rw [E63]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D64).symm (by rw [E64]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D65).symm (by rw [E65]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D66).symm (by rw [E66]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D67).symm (by rw [E67]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D68).symm (by rw [E68]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D69).symm (by rw [E69]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D70).symm (by rw [E70]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D71).symm (by rw [E71]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D72).symm (by rw [E72]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D73).symm (by rw [E73]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D74).symm (by rw [E74]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D75).symm (by rw [E75]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D76).symm (by rw [E76]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D77).symm (by rw [E77]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D78).symm (by rw [E78]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D79).symm (by rw [E79]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D80).symm (by rw [E80]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D81).symm (by rw [E81]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D82).symm (by rw [E82]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D83).symm (by rw [E83]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D84).symm (by rw [E84]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D85).symm (by rw [E85]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D86).symm (by rw [E86]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D87).symm (by rw [E87]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D88).symm (by rw [E88]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D89).symm (by rw [E89]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D90).symm (by rw [E90]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D91).symm (by rw [E91]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D92).symm (by rw [E92]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D93).symm (by rw [E93]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D94).symm (by rw [E94]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D95).symm (by rw [E95]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D96).symm (by rw [E96]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D97).symm (by rw [E97]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D98).symm (by rw [E98]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D99).symm (by rw [E99]; norm_num), fun h => absurd h (by norm_num)⟩
  · exact ⟨fun h => absurd (h.symm.trans D100).symm (by rw [E100]; norm_num), fun h => absurd h (by norm_num)⟩
