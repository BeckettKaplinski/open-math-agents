import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Leaf certificates for the exact-window continuation. -/
namespace Post127No37Hard127257Leaf

open private Post127No37Hard127257.Covers Post127No37Hard127257.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : Post127No37Hard127257.Covers (12461536207310048722944,7779848879974642588511,[16447, 733, 127, 61, 47, 19],16447,5) := by
  refine Post127No37Hard127257.of_check (st := (12461536207310048722944,7779848879974642588511,[16447, 733, 127, 61, 47, 19],16447,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : Post127No37Hard127257.Covers (9115831933752097898496,5691142918250886091973,[11743, 751, 257, 127, 61, 19],11743,5) := by
  refine Post127No37Hard127257.of_check (st := (9115831933752097898496,5691142918250886091973,[11743, 751, 257, 127, 61, 19],11743,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : Post127No37Hard127257.Covers (464230938946585758747206701059202351104,289817269352801208801247080063688142509,[1048447, 524287, 131071, 761, 367, 257, 61, 47, 19],1048447,6) := by
  refine Post127No37Hard127257.of_check (st := (464230938946585758747206701059202351104,289817269352801208801247080063688142509,[1048447, 524287, 131071, 761, 367, 257, 61, 47, 19],1048447,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : Post127No37Hard127257.Covers (844534251301956325837111296,527240410642228259630503981,[131071, 8191, 761, 367, 257, 61, 47, 19],131071,6) := by
  refine Post127No37Hard127257.of_check (st := (844534251301956325837111296,527240410642228259630503981,[131071, 8191, 761, 367, 257, 61, 47, 19],131071,6)) (frontier := [(464230938946585758747206701059202351104,289817269352801208801247080063688142509,[1048447, 524287, 131071, 761, 367, 257, 61, 47, 19],1048447,6)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : Post127No37Hard127257.Covers (3070628007019718639616,1917510129153282031153,[1951, 1523, 367, 257, 47, 19],1951,6) := by
  refine Post127No37Hard127257.of_check (st := (3070628007019718639616,1917510129153282031153,[1951, 1523, 367, 257, 47, 19],1951,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : Post127No37Hard127257.Covers (6269079109665501845619010043427368920179981728844431228928,3913772299541596092162110532773318088055300576739546627963,[499423, 262111, 131071, 11743, 8221, 3571, 127],499423,5) := by
  refine Post127No37Hard127257.of_check (st := (6269079109665501845619010043427368920179981728844431228928,3913772299541596092162110532773318088055300576739546627963,[499423, 262111, 131071, 11743, 8221, 3571, 127],499423,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : Post127No37Hard127257.Covers (12598593511494278320561285029609732409733725324050432,7865290077280874622656515853029031307133150863023141,[263071, 131071, 15607, 11743, 8191, 3571, 127],263071,5) := by
  refine Post127No37Hard127257.of_check (st := (12598593511494278320561285029609732409733725324050432,7865290077280874622656515853029031307133150863023141,[263071, 131071, 15607, 11743, 8191, 3571, 127],263071,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : Post127No37Hard127257.Covers (365373891702789278351765685574203969896448,228105184250382277962317788499392722540101,[15607, 11743, 8221, 8191, 3571, 127],15607,5) := by
  refine Post127No37Hard127257.of_check (st := (365373891702789278351765685574203969896448,228105184250382277962317788499392722540101,[15607, 11743, 8221, 8191, 3571, 127],15607,5)) (frontier := [(12598593511494278320561285029609732409733725324050432,7865290077280874622656515853029031307133150863023141,[263071, 131071, 15607, 11743, 8191, 3571, 127],263071,5),
    (6269079109665501845619010043427368920179981728844431228928,3913772299541596092162110532773318088055300576739546627963,[499423, 262111, 131071, 11743, 8221, 3571, 127],499423,5)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact block6
  · exact block5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : Post127No37Hard127257.Covers (181826844975563899527751532544,113541755770981239747880487713,[6143, 4111, 3571, 1951, 367, 127],6143,6) := by
  refine Post127No37Hard127257.of_check (st := (181826844975563899527751532544,113541755770981239747880487713,[6143, 4111, 3571, 1951, 367, 127],6143,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : Post127No37Hard127257.Covers (776211847220035584,484641311270619611,[751, 367, 257, 127, 61, 19],751,5) := by
  refine Post127No37Hard127257.of_check (st := (776211847220035584,484641311270619611,[751, 367, 257, 127, 61, 19],751,5)) (frontier := [(9115831933752097898496,5691142918250886091973,[11743, 751, 257, 127, 61, 19],11743,5)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 : Post127No37Hard127257.Covers (757632308323811328,473025407671590113,[733, 257, 127, 61, 47, 19],733,5) := by
  refine Post127No37Hard127257.of_check (st := (757632308323811328,473025407671590113,[733, 257, 127, 61, 47, 19],733,5)) (frontier := [(12461536207310048722944,7779848879974642588511,[16447, 733, 127, 61, 47, 19],16447,5)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 : Post127No37Hard127257.Covers (1882726608150724608,1176432903390598603,[1823, 367, 257, 127, 61, 47],1823,6) := by
  refine Post127No37Hard127257.of_check (st := (1882726608150724608,1176432903390598603,[1823, 367, 257, 127, 61, 47],1823,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 : Post127No37Hard127257.Covers (2014847773634985984,1259034884539252811,[1951, 367, 257, 127, 47, 19],1951,5) := by
  refine Post127No37Hard127257.of_check (st := (2014847773634985984,1259034884539252811,[1951, 367, 257, 127, 47, 19],1951,5)) (frontier := [(181826844975563899527751532544,113541755770981239747880487713,[6143, 4111, 3571, 1951, 367, 127],6143,6),
    (365373891702789278351765685574203969896448,228105184250382277962317788499392722540101,[15607, 11743, 8221, 8191, 3571, 127],15607,5)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact block8
  · exact block7

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 : Post127No37Hard127257.Covers (1573067626546987008,982834510073440303,[1523, 367, 257, 61, 47, 19],1523,6) := by
  refine Post127No37Hard127257.of_check (st := (1573067626546987008,982834510073440303,[1523, 367, 257, 61, 47, 19],1523,6)) (frontier := [(3070628007019718639616,1917510129153282031153,[1951, 1523, 367, 257, 47, 19],1951,6)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 : Post127No37Hard127257.Covers (1032196605345792,645327977723861,[367, 257, 127, 61, 47, 19],367,5) := by
  refine Post127No37Hard127257.of_check (st := (1032196605345792,645327977723861,[367, 257, 127, 61, 47, 19],367,5)) (frontier := [(776211847220035584,484641311270619611,[751, 367, 257, 127, 61, 19],751,5),
    (757632308323811328,473025407671590113,[733, 257, 127, 61, 47, 19],733,5),
    (1882726608150724608,1176432903390598603,[1823, 367, 257, 127, 61, 47],1823,6),
    (2014847773634985984,1259034884539252811,[1951, 367, 257, 127, 47, 19],1951,5),
    (1573067626546987008,982834510073440303,[1523, 367, 257, 61, 47, 19],1523,6),
    (844534251301956325837111296,527240410642228259630503981,[131071, 8191, 761, 367, 257, 61, 47, 19],131071,6)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 : Post127No37Hard127257.Covers (43227124708671207906517187055235104768,26988999072356137246107633170100838633,[18013, 8221, 8191, 607, 127, 61, 23],18013,6) := by
  refine Post127No37Hard127257.of_check (st := (43227124708671207906517187055235104768,26988999072356137246107633170100838633,[18013, 8221, 8191, 607, 127, 61, 23],18013,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 : Post127No37Hard127257.Covers (3955035599974365659136,2470352866206107782033,[4111, 607, 563, 127, 61, 23],4111,6) := by
  refine Post127No37Hard127257.of_check (st := (3955035599974365659136,2470352866206107782033,[4111, 607, 563, 127, 61, 23],4111,6)) (frontier := [(43227124708671207906517187055235104768,26988999072356137246107633170100838633,[18013, 8221, 8191, 607, 127, 61, 23],18013,6)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 : Post127No37Hard127257.Covers (2166036033838101037056,1352654901928958554453,[2251, 607, 257, 127, 61, 23],2251,6) := by
  refine Post127No37Hard127257.of_check (st := (2166036033838101037056,1352654901928958554453,[2251, 607, 257, 127, 61, 23],2251,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 : Post127No37Hard127257.Covers (1581953492975616,989971802339329,[563, 257, 127, 61, 23, 19],563,6) := by
  refine Post127No37Hard127257.of_check (st := (1581953492975616,989971802339329,[563, 257, 127, 61, 23, 19],563,6)) (frontier := [(3955035599974365659136,2470352866206107782033,[4111, 607, 563, 127, 61, 23],4111,6),
    (2166036033838101037056,1352654901928958554453,[2251, 607, 257, 127, 61, 23],2251,6)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact block16
  · exact block17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block19 : Post127No37Hard127257.Covers (2109271323967488,1320548532072533,[751, 257, 127, 61, 23, 19],751,5) := by
  refine Post127No37Hard127257.of_check (st := (2109271323967488,1320548532072533,[751, 257, 127, 61, 23, 19],751,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block20 : Post127No37Hard127257.Covers (790976746487808,494106707739523,[281, 257, 127, 61, 23, 19],281,6) := by
  refine Post127No37Hard127257.of_check (st := (790976746487808,494106707739523,[281, 257, 127, 61, 23, 19],281,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block21 : Post127No37Hard127257.Covers (2137320144764928,1338132400675363,[761, 257, 61, 47, 23, 19],761,6) := by
  refine Post127No37Hard127257.of_check (st := (2137320144764928,1338132400675363,[761, 257, 61, 47, 23, 19],761,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block22 : Post127No37Hard127257.Covers (2558052456726528,1601890429717813,[911, 257, 127, 61, 47, 23],911,6) := by
  refine Post127No37Hard127257.of_check (st := (2558052456726528,1601890429717813,[911, 257, 127, 61, 47, 23],911,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block23 : Post127No37Hard127257.Covers (3096589816037376,1939500706892149,[1103, 257, 127, 61, 47, 19],1103,6) := by
  refine Post127No37Hard127257.of_check (st := (3096589816037376,1939500706892149,[1103, 257, 127, 61, 47, 19],1103,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block24 : Post127No37Hard127257.Covers (4128786421383168,2586587071476293,[1471, 257, 127, 61, 47, 19],1471,5) := by
  refine Post127No37Hard127257.of_check (st := (4128786421383168,2586587071476293,[1471, 257, 127, 61, 47, 19],1471,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block25 : Post127No37Hard127257.Covers (4274640289529856,2678023188211009,[1523, 257, 61, 47, 23, 19],1523,6) := by
  refine Post127No37Hard127257.of_check (st := (4274640289529856,2678023188211009,[1523, 257, 61, 47, 23, 19],1523,6)) (frontier := []) ?_ (by decide +kernel)
  simp

theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro p prime high mod3 far T allowed balance st member inv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block14 p prime high mod3 far T allowed balance inv
  · exact block18 p prime high mod3 far T allowed balance inv
  · exact block19 p prime high mod3 far T allowed balance inv
  · exact block20 p prime high mod3 far T allowed balance inv
  · exact block21 p prime high mod3 far T allowed balance inv
  · exact block22 p prime high mod3 far T allowed balance inv
  · exact block23 p prime high mod3 far T allowed balance inv
  · exact block24 p prime high mod3 far T allowed balance inv
  · exact block25 p prime high mod3 far T allowed balance inv

end Post127No37Hard127257Leaf

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := Post127No37Hard127257Leaf.solved
