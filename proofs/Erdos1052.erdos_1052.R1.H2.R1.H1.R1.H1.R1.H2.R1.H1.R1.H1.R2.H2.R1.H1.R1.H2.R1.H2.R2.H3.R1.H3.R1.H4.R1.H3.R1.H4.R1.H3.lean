import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Exact window for 281. -/
namespace ShortWindow

open Finset
open scoped BigOperators
open private SharpCheck.Refuted SharpCheck.Inv SharpCheck.tablesOf SharpCheck.cfgOf
  BalanceProfile.sharpCfg FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Covers (s : State) := SharpCheck.Refuted (SharpCheck.cfgOf 12 8 88 (SharpCheck.tablesOf 8 88)) s
private def Closed (xs : List State) : Prop := ∀ s ∈ xs, Covers s

private theorem empty : Closed [] := by
  intro s h
  exact False.elim (List.not_mem_nil h)

private theorem add {s : State} {xs : List State} (h : Covers s) (hs : Closed xs) :
    Closed (s :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem node {s : State} {xs : List State} (h : Closed xs)
    (ok : FastSharp.runOf 12 8 88 (SharpCheck.tablesOf 8 88) xs
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0) : Covers s := by
  rw [FastSharp.runOf_eq] at ok
  exact SharpCheck.refuted_of_run (C := SharpCheck.cfgOf 12 8 88 (SharpCheck.tablesOf 8 88)) (by decide) h ok

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b0 : Covers (201146701051833390638012491112594669624975425536, 125574912741736503291398433679073154070152624073, [1568767, 524287, 131071, 19423, 16381, 281, 127, 61, 43, 23], 1568767, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : Covers (383517959381465622750414155704888400766679646208, 239428479963274520820753961023387633956282688457, [2991103, 524287, 131071, 19423, 16381, 383, 281, 61, 43], 2991103, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : Covers (128219533450346635473194564851268428234752, 80046885701787775553283842456574592702519, [524287, 131071, 19423, 16381, 383, 281, 127, 61, 43, 23], 524287, 6) :=
  node (add b0 (add b1 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : Covers (244559351826375266024006967260872704, 152677609213632562991803806801569737, [131071, 19423, 16381, 383, 281, 127, 61, 43, 23], 131071, 6) :=
  node (add b2 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : Covers (113895725881466985356722176, 71109615032850379780312387, [19423, 8191, 383, 281, 127, 61, 43, 23], 19423, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : Covers (96058473094635098543751168, 59972537911399993367723689, [16381, 607, 383, 281, 127, 61, 43, 23], 16381, 6) :=
  node (add b3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : Covers (3939646356394698866688, 2459657313756895845277, [5503, 607, 383, 281, 127, 61, 23], 5503, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : Covers (10960662529044133970874457814338108335146999479848627339264, 6842687970937631586085382821483953554732080757003380544791, [12050431, 1048447, 524287, 143743, 131071, 5503, 383, 127, 61, 19], 12050431, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : Covers (10961979755533821166501069893987844518200644984379573010432, 6843510309772439775321316310001262467960785920140270083269, [12050431, 1048573, 143743, 131071, 8191, 5503, 383, 127, 61, 19], 12050431, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : Covers (9177624546801827731375571403720193380599318808315260043264, 5729546420525737005290622565462659447047419047393628874887, [9199543, 524287, 131071, 8191, 5503, 1471, 383, 127, 61, 19], 9199543, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : Covers (7976341640466414316711610118581225807898385920590560100352, 4979591256299763251334071273355324082836279022203558781519, [7995391, 1149943, 524287, 131071, 8191, 5503, 1471, 383, 127, 19], 7995391, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : Covers (1360962053538236392995873948855001212721688720965632, 849642288211443714961000005774114674296654353327721, [1568767, 524287, 143743, 131071, 8191, 5503, 1471, 127, 61, 19], 1568767, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : Covers (997617332641903526019938749542389642421332927840256, 622807722136386231934632249173970864318740512153009, [1149943, 524287, 131071, 8191, 5503, 1471, 383, 127, 61, 19], 1149943, 6) :=
  node (add b9 (add b10 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (909675251105837630260979016684866112534442332389376, 567905854136871932242200823356547368966370241872699, [1048573, 143743, 131071, 8191, 5503, 1471, 383, 127, 61, 19], 1048573, 6) :=
  node (add b8 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : Covers (909565941623016832166220913435975435166722610429952, 567837612691000976320712746414128553139060400163561, [1048447, 524287, 143743, 131071, 5503, 1471, 383, 127, 61, 19], 1048447, 6) :=
  node (add b7 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : Covers (3129678207949545572364028907943156293891011858572842631168, 1953843731564815831351037857555627203187945629878274324943, [1568767, 1149943, 1048447, 131071, 5503, 1471, 127, 61, 19], 1568767, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (1994991106364705024811845287476004287371371584946176, 1245464579229940348917996016971052554769411665262129, [1149943, 1048447, 131071, 5503, 1471, 383, 127, 61, 19], 1149943, 6) :=
  node (add b15 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (867535577942842021889708324529185458093031424, 541598776753618424508547162054093867538426263, [524287, 143743, 131071, 8191, 5503, 1471, 383, 127, 61, 19], 524287, 6) :=
  node (add b11 (add b12 (add b13 (add b14 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (1734859355207475342113916231986952658017583104, 1083066360010835623085662521508503077778126103, [1048447, 143743, 131071, 5503, 1471, 383, 127, 61, 19], 1048447, 6) :=
  node (add b16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (1902804055484587719001653193554667744486490112, 1187913723087519301326625014875384787947709007, [1149943, 131071, 8191, 5503, 1471, 383, 127, 61, 19], 1149943, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (790504326824634397323447561454596638221479312359424, 493509056696384863777627603520724316623715741188361, [524287, 499711, 262111, 131071, 5503, 1471, 1123, 383, 127, 19], 524287, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (869558491933060854140606786868821165997338432497155833856, 542861825583907611799950326284867951671003086124129177583, [1048573, 524221, 131071, 5503, 1471, 1123, 383, 127, 61, 19], 1048573, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (1507767347001332087180037615689461971705397248, 941295619949350000624901253551440940980256503, [499711, 262111, 131071, 5503, 1471, 1123, 383, 127, 19], 499711, 6) :=
  node (add b20 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (1654692798505481761722008370455141941248, 1033019656702566389226792123501238572649, [143743, 131071, 8191, 5503, 1471, 383, 127, 61, 19], 143743, 6) :=
  node (add b17 (add b18 (add b19 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : Covers (3308981619276953396060783828710465732608, 2065794990790994032597780670652037014409, [262111, 143743, 5503, 1471, 383, 127, 61, 19], 262111, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (11511386899665250457215663752609792, 7186573653691424203104096362961943, [131071, 8191, 5503, 1471, 1123, 383, 127, 61, 19], 131071, 6) :=
  node (add b23 (add b22 (add b21 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (813608399840217498044143239168, 507938684374397727281452290511, [131071, 3061, 1123, 127, 61, 43, 23, 19], 131071, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (215672265469019588458186859623435542438879170358058942464, 134643232814334418191274524676932025094225353505455307161, [1048573, 1048447, 131071, 31231, 5503, 1531, 1123, 127, 23, 19], 1048573, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : Covers (196177104296320203621987451952992371534200832, 122472724311204695845988947143048710601374131, [524287, 131071, 31231, 8191, 5503, 1531, 1123, 127, 23, 19], 524287, 6) :=
  node (add b27 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : Covers (28990885239968832336329627889818105196417317339136, 18098932756832784968446635993245901744825409763437, [524287, 131071, 94207, 48991, 8191, 5503, 1123, 127, 61, 19], 524287, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : Covers (6989438011956729170375886575574925951120086768310057791159395155968, 4363474807409483806574213711738497097187970896712898154183172866529, [1149943, 524287, 524221, 131071, 48991, 5503, 127, 61, 23, 19], 1149943, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : Covers (11592994994741818219866171428035110813243795959231545344, 7237474885697306791817248977172929622303425657241945369, [524221, 143743, 131071, 48991, 5503, 127, 61, 23, 19], 524221, 6) :=
  node (add b30 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : Covers (11050964505137944356180710188901422097332206138581581824, 6899086096525486148486591158370347304840643809778756979, [499711, 262111, 143743, 131071, 48991, 5503, 127, 23, 19], 499711, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : Covers (586953606131948861421645252313831440384, 366438167999933880461299547049120835693, [131071, 48991, 8191, 5503, 1123, 127, 61, 23, 19], 131071, 6) :=
  node (add b31 (add b32 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : Covers (500974073983714164924333936056922537984, 312760292454628431469097219277583882093, [111871, 48991, 8191, 5503, 1123, 127, 61], 111871, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (4478100632720557109234964388380672, 2795722684651325468343871238100883, [48991, 8191, 5503, 1123, 127, 61, 23, 19], 48991, 6) :=
  node (add b33 (add b34 (add b29 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : Covers (2854752591466534120583491340992512, 1782229698604754867258219726830003, [31231, 8191, 5503, 1531, 1123, 127, 23, 19], 31231, 6) :=
  node (add b28 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (91404732052591384496141500416, 57066046511631227538606504013, [8191, 5503, 1531, 1123, 127, 61, 23, 19], 8191, 6) :=
  node (add b35 (add b36 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (1902210593174960030745640279474176, 1187566630052345027789315423837641, [16381, 6991, 1531, 1123, 127, 61, 43], 16381, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : Covers (14174303598442054579912704, 8850761731718413672283971, [6991, 1531, 1123, 127, 61, 43], 6991, 6) :=
  node (add b38 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : Covers (6207339476320018753388544, 3875294186924626555694641, [3061, 1123, 127, 61, 43, 23, 19], 3061, 6) :=
  node (add b26 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (2582981877102261829632, 1613330803744277080201, [1951, 1123, 383, 127, 43, 23, 19], 1951, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (6153968110355625120104448, 3842481324621778185662659, [1951, 1747, 1531, 281, 127, 43], 1951, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (20408899771373565567696957675611549849663436843122688, 12741298202442394262353065114557970323315527930578973, [249727, 131071, 94207, 12241, 8191, 281, 127, 43, 19], 249727, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (81724515358203988209960267473457320963862429696, 51020907640913454541771875346109833231150528099, [131071, 94207, 12241, 8191, 1951, 281, 127, 43, 19], 131071, 6) :=
  node (add b43 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (623508570542938142471010341441782539091968, 389261603565345915891172535084876389370269, [94207, 12241, 8191, 1951, 281, 127, 43, 19], 94207, 6) :=
  node (add b44 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (648129111074737245413352376833293143769088, 404632575629662652514938941302203553683509, [97927, 8191, 1951, 281, 127, 43, 23, 19], 97927, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (65995196262374389844923121664, 41210185508585184306848492557, [6121, 1951, 281, 127, 43, 23, 19], 6121, 6) :=
  node (add b45 (add b46 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (1323248912449929216, 826925065988865751, [1123, 383, 127, 61, 43, 23, 19], 1123, 6) :=
  node (add b41 (add b39 (add b40 (add b37 (add b25 (add b24 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (1177267715702784, 736353576125437, [383, 281, 127, 61, 43, 23, 19], 383, 6) :=
  node (add b48 (add b42 (add b47 (add b6 (add b4 (add b5 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (1619267691136484452595457648129183055872, 1010901106123694461535136416224752808121, [2096893, 131071, 607, 367, 281, 127, 61, 43], 2096893, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (772222006041547380361361922981888, 482094749767248238958848360991597, [1048447, 131071, 607, 367, 281, 127, 61, 43], 1048447, 5) :=
  node (add b50 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (635803346202441158974120963080192, 396929108420675021784301571283181, [863231, 131071, 8191, 607, 367, 127, 61, 43], 863231, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : Covers (772124794866775609641635646799872, 482035440103189536252533296724711, [524221, 607, 367, 281, 127, 61, 43], 524221, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (1472896587451071511004184576, 919527146190613379190328691, [262111, 607, 367, 281, 127, 61, 43], 262111, 5) :=
  node (add b53 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : Covers (736538203174165414366150656, 459817949564687808691186451, [131071, 8191, 607, 367, 281, 127, 61, 43], 131071, 5) :=
  node (add b51 (add b52 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (1086375867792168054417260544, 678221915873781385591328387, [193327, 8191, 607, 367, 127, 61], 193327, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (2095294745589884997448237056, 1308090871910145706636032251, [372871, 8191, 607, 281, 61, 43], 372871, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (1104672440588303633253138432, 689644482603131306665391323, [196583, 607, 367, 281, 127, 61, 43], 196583, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (1173363259341363005393731584, 732528222068602263425018267, [208807, 8191, 367, 281, 127, 61], 208807, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (1096175997692800870599622656, 684340145718986011621170451, [195071, 8191, 607, 367, 281, 61, 43], 195071, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (5619340539353679003648, 3508159314910909420781, [8191, 607, 367, 281, 127, 61, 43], 8191, 5) :=
  node (add b54 (add b55 (add b56 (add b57 (add b58 (add b59 (add b60 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (3642026602892598706176, 2274123944071933327813, [4397, 281, 127, 61, 43, 19], 4397, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (870007481534617754459991953603385360384, 543144172774306185738723021038943700097, [499423, 8191, 5503, 1123, 367, 127, 19], 499423, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (502042298709264879289728578254530612360060591931392, 313422651590125465703462742575346499104654290880203, [3995647, 524287, 131071, 16381, 5503, 1123, 367, 127, 19], 3995647, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (395251409528643697995680190708490474379753803481088, 246753583833291847377449139535314697346885798610829, [3145721, 131071, 16381, 5503, 1951, 1123, 367, 127, 19], 3145721, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (125647278916777673931669801307455164308783104, 78441026344450714916373429027976320006410549, [524287, 131071, 16381, 5503, 1951, 1123, 367, 127, 19], 524287, 5) :=
  node (add b64 (add b65 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (262822758822778850468369548894971887616, 164079479593696977242966746885397474891, [143743, 16381, 5503, 1951, 367, 127, 19], 143743, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (1828408551471914309246782814552064, 1141478051756934092393833069334837, [16381, 5503, 1951, 1123, 367, 127, 19], 16381, 5) :=
  node (add b67 (add b66 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (1382186258947938015244849886245916207427226521148815241735876950072754176, 862892841989709325128510154683424199889006614350404802658716835933380201, [1048573, 524221, 499423, 143743, 131071, 6143, 367, 127, 43, 19], 1048573, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (3580739186378982878381522433444885125472839119354724352, 2235448968809524233098804138846714250660619340146433287, [372871, 262111, 143743, 131071, 15607, 6143, 43, 19], 372871, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (254880310012290441332780159788250038272, 159123455307175078526503027761901118689, [131071, 15607, 8191, 6143, 1123, 367, 127, 43, 19], 131071, 6) :=
  node (add b70 (add b69 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (238146355468918151620457398272, 148698539543627423839049223737, [11743, 8191, 1951, 1123, 127, 43, 19], 11743, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (13624368407755397064032256, 8507270246926229074284647, [5503, 1951, 1123, 367, 127, 19], 5503, 5) :=
  node (add b68 (add b63 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (15208597292378117652873216, 9496667477170238997516007, [6143, 1951, 1123, 367, 127, 43, 19], 6143, 6) :=
  node (add b71 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (16678959725918580199391232, 10414951781490460707515113, [6737, 1951, 367, 127, 43, 19], 6737, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (2475357632223000920064, 1545933172256265505049, [1951, 1123, 367, 127, 43, 19], 1951, 5) :=
  node (add b73 (add b74 (add b75 (add b72 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (1268113541097848832, 792379893519356999, [1123, 367, 127, 61, 43, 19], 1123, 5) :=
  node (add b76 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (828109732353933312, 517198986598119929, [733, 281, 127, 61, 43, 19], 733, 5) :=
  node (add b62 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : Covers (685954655682822144, 428294385900489491, [607, 367, 281, 127, 61, 43], 607, 5) :=
  node (add b61 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (1128214894215168, 705592069028813, [367, 281, 127, 61, 43, 19], 367, 5) :=
  node (add b77 (add b78 (add b79 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : Covers (1596499812870839599104, 997334242707673080319, [1123, 761, 607, 61, 43, 23], 1123, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : Covers (1581654748308406237274912058048924283305984, 987423855616887371319104587165956420144373, [143743, 131071, 8191, 2063, 1951, 1213, 127, 23], 143743, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : Covers (15660668103483075912715050715704873923470535700774912, 9776918270049505506510964103692395238897550364841237, [262111, 143743, 131071, 35311, 1951, 1213, 127, 43], 262111, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : Covers (59748001249401309030929719798043866452014923776, 37300678987335539166654448320339074815240681867, [143743, 131071, 35311, 8191, 1951, 1213, 127, 43], 143743, 6) :=
  node (add b83 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (10962547035812301930661675008, 6845047672216784013205774939, [2207, 1951, 1213, 1123, 127, 43], 2207, 6) :=
  node (add b84 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b86 : Covers (4964921664770064280190976, 3101516842871220667515077, [1951, 1213, 1123, 127, 43, 23], 1951, 5) :=
  node (add b85 (add b82 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : Covers (2543504951214172274688, 1589706223921691782427, [1213, 1123, 127, 61, 43, 23], 1213, 5) :=
  node (add b86 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (1864007216529408, 1167014675478173, [607, 281, 127, 61, 43, 23], 607, 5) :=
  node (add b81 (add b87 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (419147703895849676765379218739208126464, 261674064544520934122637821507564020741, [131071, 35311, 8191, 5503, 607, 487, 281, 127], 131071, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : Covers (909635521666351104, 568336146957870251, [607, 487, 281, 127, 43, 23], 607, 5) :=
  node (add b89 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : Covers (1496111055372288, 936303372253493, [487, 281, 127, 43, 23, 19], 487, 5) :=
  node (add b90 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (3445960709505024, 2159073279344297, [1123, 127, 61, 43, 23, 19], 1123, 5) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (2336140623347712, 1463094181283179, [761, 281, 61, 43, 23, 19], 761, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (2796010824794112, 1751483310314029, [911, 281, 127, 61, 43, 23], 911, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (3163906985951232, 1982194613538709, [1031, 281, 127, 61, 23, 19], 1031, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b96 : Covers (3384644682645504, 2120621395473517, [1103, 281, 127, 61, 43, 19], 1103, 6) :=
  node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (3065801342976, 1922594193539, [281, 127, 61, 43, 23, 19], 281, 5) :=
  node (add b49 (add b80 (add b88 (add b91 (add b92 (add b93 (add b94 (add b95 (add b96 empty))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro p hp high residue far T allowed balance W listed fixed
  have above : (2:ℕ)^88 < p := lt_of_le_of_lt (by decide : (2:ℕ)^88 ≤ 2^128) far
  have normalized : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract (s:=12) (v:=8) (B:=2^88) hp high residue (by omega) above allowed normalized
  have cuts := BalanceProfile.sharp_cuts (s:=12) (v:=8) (bits:=88) profile (by decide)
  obtain rfl := Finset.mem_singleton.mp listed
  apply b97 T profile cuts
  unfold SharpCheck.Inv
  rw [fixed]
  decide +kernel

end ShortWindow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := ShortWindow.solved
