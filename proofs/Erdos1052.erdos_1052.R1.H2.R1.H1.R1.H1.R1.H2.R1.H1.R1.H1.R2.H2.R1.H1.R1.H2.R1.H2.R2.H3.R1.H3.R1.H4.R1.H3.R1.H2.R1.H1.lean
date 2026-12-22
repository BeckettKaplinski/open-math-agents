import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (2198171979179526014081257439232,1372337311941451511008597393207,[70607, 16381, 1811, 127, 61, 47, 43],70607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (31132052730278807133487104,19436278441818113090891801,[16381, 1811, 1471, 127, 61, 47, 43],16381,5) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (1900381682961714511872,1186513548734394303821,[8191, 1811, 1471, 127, 61, 47, 43],8191,5) :=
  WindowCover.node (WindowCover.add c1 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (808027339738139340084154419696893952,504450987242039139231427497501957503,[154591, 131071, 33023, 1951, 1471, 127, 47],154591,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (13986064238895482059380199727735120159790883747873216401229479936,8731431056199832438339030963512611031839371759729909143376389829,[283185151, 63926143, 1048573, 131071, 5503, 151, 127],283185151,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (51846937092085013237244681288593740797950655092798521344,32367787741894105653236000010012457014670313858902569403,[67108351, 1048573, 499423, 5503, 1471, 151, 127, 47],67108351,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (1338635126335569583006548424089212600564418871296,835703672809575380097252832859975495874823539991,[1816831, 524287, 499423, 131071, 5503, 1471, 127],1816831,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (772585461375731790243406383881901030708527235072,482321309636919936435869211121168168990925046853,[1048573, 499423, 131071, 5503, 1471, 151, 127, 47],1048573,4) :=
  WindowCover.node (WindowCover.add c5 (WindowCover.add c4 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (736796317070356303173077325855782263062528,459978761265948995859963217745610624144361,[524287, 499423, 131071, 5503, 1471, 151, 127, 47],524287,4) :=
  WindowCover.node (WindowCover.add c6 (WindowCover.add c7 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (1136045785479660029445564988107486664851456,709228980596729078186181044796403498217929,[770047, 524287, 131071, 15607, 5503, 1471, 151, 127],770047,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (1475292170721383640299779998269571072,921020380050476241302389392850570807,[524287, 131071, 15607, 5503, 1471, 151, 127, 47],524287,4) :=
  WindowCover.node (WindowCover.add c9 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (2813896504824416428184089657344,1756710313340739406665413013961,[131071, 15607, 5503, 1471, 151, 127, 47],131071,4) :=
  WindowCover.node (WindowCover.add c10 (WindowCover.add c8 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (317962850931350824697261217068717856545261882626277376,198502658289436967507494649330794451543658982923481147,[12050431, 770047, 499423, 131071, 16381, 151, 127, 43],12050431,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (324728017972443395435500817431882066258990858852368384,202726124588785105057076418150925867280739068653596731,[12050431, 786431, 499423, 131071, 16381, 151, 127, 47, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (161095540166016840704330483647847743808171246383792128,100571154892930680595675456723002722226555987756622043,[5978143, 786431, 499423, 131071, 16381, 151, 47, 43],5978143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (26386012628539028700154585086137812863909101568,16472660462471173645780358339946052680079159237,[770047, 499423, 131071, 16381, 1471, 151, 127, 43],770047,4) :=
  WindowCover.node (WindowCover.add c12 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (26947417152550497395902554981587553563141210112,16823143055114385954915340219028337432971407301,[786431, 499423, 131071, 16381, 1471, 151, 127, 47, 43],786431,5) :=
  WindowCover.node (WindowCover.add c13 (WindowCover.add c14 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (62254498545459270839427224187606402225785536512,38865212358066410084107559958187651970335445701,[1816831, 499423, 131071, 16381, 1471, 127, 43],1816831,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (39579018942808543050231877629206719295863652352,24709001389586662910452432498379744373046988741,[1155071, 499423, 131071, 16381, 1471, 151, 127, 43],1155071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (31789531172149414896728795329841567094018146304,19846055416662092121204558926113043426667046853,[927743, 499423, 131071, 16381, 1471, 127, 47, 43],927743,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (23951797700208051152184871867586202800832380928,14952989845932245274140397848612708634335427397,[699007, 499423, 131071, 16381, 1471, 151, 47],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (421849648346202937615886635150946500310784989277978624,263358676045538603399128259855262819705193141316274619,[16777183, 699007, 131071, 16381, 15607, 1471, 151, 47],16777183,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (9195983894769928623414042121715825120431529505588824437161984,5741007510444243678177948362593669123195446626428884727528933,[79152991, 4194271, 770047, 524287, 15607, 1471, 127, 43],79152991,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (5600102277558121780437639964079338559677841013288537484689408,3496116684172525104866807075048982952520660163710155435100869,[16777183, 12050431, 770047, 131071, 16381, 15607, 151, 127, 43],16777183,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (333792743618841027221114101393853614508718567626637312,208385202937377812763132349158317159234697515292654043,[12050431, 770047, 524287, 131071, 16381, 15607, 151, 127, 43],12050431,4) :=
  WindowCover.node (WindowCover.add c23 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (116179864619267059714104580174503386055596350742986752,72530518909187445338331540277406183212905329457845563,[4194271, 770047, 524287, 16381, 15607, 1471, 151, 127, 43],4194271,4) :=
  WindowCover.node (WindowCover.add c22 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (165592493904659415847974573738357066572684601908527104,103378588055785275209262665475977549455184823527405179,[5978143, 770047, 524287, 131071, 16381, 15607, 151, 43],5978143,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (118651776632442954601638720178216224056779251822624768,74073723443206962464459197363149031254336879633143099,[4194271, 786431, 524287, 16381, 15607, 1471, 151, 127, 47, 43],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (340894716887327006523690997168190925455712579703799808,212818936417186185608310838794157397995320287786482139,[12050431, 786431, 524287, 131071, 16381, 15607, 151, 127, 47, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (995318496607490178091335256562930921047624206214404702732288,621372564883227145363272656838076622983875345747636438091229,[6291437, 4194271, 16381, 15607, 1471, 151, 127, 47, 43],6291437,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (945754738198657884447982689491678390230552754813034188242944,590430143248467746949294873423662971933867177093851935403631,[5978143, 4194271, 1048573, 16381, 15607, 151, 47, 43],5978143,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (79096809064913050802978744090802468808272185489620992,49379754704613934853907873550118878497177880865723921,[2097023, 1048573, 131071, 16381, 15607, 1471, 151, 47],2097023,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (158202067096185351916578571792796960098410602824728576,98764807608059517303165025230019250448486624875626417,[4194271, 1048573, 16381, 15607, 1471, 151, 127, 47, 43],4194271,4) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c30 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (116159256120559444631189640036008088324731454697242624,72517671881379507212050484375961518509634098298810629,[3079627, 1048573, 131071, 15607, 1471, 151, 127, 43],3079627,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (78058793197919441212388471858639706750420844472696832,48731726118627526747187277409733545796371864297748881,[2069503, 1048573, 131071, 16381, 15607, 1471, 151, 127],2069503,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (27699649574292525547724272573286469274190217216,17292759316025942371947721136141699764489545253,[770047, 524287, 131071, 16381, 15607, 1471, 151, 127, 43],770047,4) :=
  WindowCover.node (WindowCover.add c24 (WindowCover.add c25 (WindowCover.add c26 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (28067995978205989983199329389420597854964023296,17522716520451264008015058148602096344942911013,[780287, 524287, 131071, 16381, 15607, 1471, 151, 47, 43],780287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (28289003820554068644484363479101075003428306944,17660690843106456989655460356078334293214930469,[786431, 524287, 131071, 16381, 15607, 1471, 151, 127, 47, 43],786431,5) :=
  WindowCover.node (WindowCover.add c27 (WindowCover.add c28 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (37718599818081743844123264250100365474249310208,23547550362878201552347243473304240581613974127,[1048573, 131071, 16381, 15607, 1471, 151, 127, 47, 43],1048573,4) :=
  WindowCover.node (WindowCover.add c31 (WindowCover.add c32 (WindowCover.add c33 (WindowCover.add c34 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (41549474361438788321586408859929703911285325824,25939150202418035888079592804652611189536097829,[1155071, 524287, 131071, 16381, 15607, 1471, 151, 127, 43],1155071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (25144246397142866026616065911355952245071937536,15697431210325273521730570612197698487594320293,[699007, 524287, 131071, 16381, 15607, 1471, 151, 47],699007,4) :=
  WindowCover.node (WindowCover.add c21 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (29843396868006082822780081754373337135498395648,18631092280374718565606804787957109394245286057,[829643, 524287, 131071, 16381, 15607, 151, 127, 43],829643,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (33372184194559877854040147541752049418106830848,20834100264175895567384711128031807103471377957,[927743, 524287, 131071, 16381, 15607, 1471, 127, 47, 43],927743,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (34265412842496868636961053189071087599616,21391759804883563789976921330705856499771,[499423, 131071, 16381, 1471, 151, 127, 47, 43],499423,4) :=
  WindowCover.node (WindowCover.add c15 (WindowCover.add c16 (WindowCover.add c17 (WindowCover.add c18 (WindowCover.add c19 (WindowCover.add c20 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (35971328507174261276861017200598494216192,22456758244660316022200880123085603559899,[524287, 131071, 16381, 15607, 1471, 151, 127, 47, 43],524287,4) :=
  WindowCover.node (WindowCover.add c35 (WindowCover.add c36 (WindowCover.add c37 (WindowCover.add c38 (WindowCover.add c39 (WindowCover.add c40 (WindowCover.add c41 (WindowCover.add c42 WindowCover.empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (36252354511136560193086493897478169952256,22632202003079137496750000747827698313691,[528383, 131071, 16381, 15607, 1471, 151, 127, 47],528383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (68609864248608133844110521699139584,42832948832720086559843902524925477,[131071, 16381, 15607, 1471, 151, 127, 47, 43],131071,4) :=
  WindowCover.node (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c45 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (75578053586357397437652996559208448,47183203388351536631062112734749221,[144383, 16381, 15607, 1471, 151, 127, 43],144383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (102110774526248824197680112372547584,63747634196332827286854528533693477,[195071, 16381, 15607, 1471, 151, 47, 43],195071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (5439688567545728233682218628306410730807746022781229203456,3395972219639555086075262815781782883710841820073834010597,[1048573, 499423, 262111, 131071, 18047, 1471, 151, 127, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (19812333279342073593896107130017139392512,12368807479292831841509060066303934771689,[262111, 131071, 18047, 15607, 1471, 151, 127, 43],262111,5) :=
  WindowCover.node (WindowCover.add c49 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (21825978433175827258518071381725022257152,13625927673593570994989079448040438857049,[288751, 131071, 15607, 8191, 1471, 151, 127, 43],288751,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (803568054989504894744613015494811176488723757924352,501666415349146146762824210176008691546662245719471,[454183, 262111, 131071, 15607, 1471, 127, 43],454183,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (1769256633852149998116650994959776602629603328,1104546879449794789243155754786085546017050937,[262111, 131071, 56773, 15607, 1471, 127, 43],262111,4) :=
  WindowCover.node (WindowCover.add c52 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (1326942475389112498587488246219832451972202496,828409106076734700389481127244232614780264561,[196583, 131071, 56773, 15607, 1471, 127, 43],196583,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (6750002418249259851195866633194117791744,4214042445566171542755381326178930094567,[131071, 56773, 15607, 8191, 1471, 127, 43],131071,4) :=
  WindowCover.node (WindowCover.add c53 (WindowCover.add c54 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (51498431535715178308073933663895552,32150837680083096510710846229745177,[56773, 15607, 8191, 1471, 127, 43],56773,4) :=
  WindowCover.node (WindowCover.add c55 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (523451723088135786774524854272,326791958806449073859541031387,[16381, 15607, 1471, 151, 127, 47, 43],16381,4) :=
  WindowCover.node (WindowCover.add c46 (WindowCover.add c47 (WindowCover.add c48 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (576685184855003948217960235008,360027744373358551733296928969,[18047, 15607, 8191, 1471, 151, 127, 43],18047,5) :=
  WindowCover.node (WindowCover.add c50 (WindowCover.add c51 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (952059681895566293884880289792,594389910593879019648285465367,[28387, 16381, 1951, 1471, 127, 43],28387,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (31952858203402257769168896,19949451120593924293971127,[15607, 8191, 1471, 151, 127, 47, 43],15607,4) :=
  WindowCover.node (WindowCover.add c57 (WindowCover.add c58 (WindowCover.add c56 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (1535407717359795830784,958639037431008511553,[6143, 1951, 1471, 151, 127, 47, 43],6143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (1031602060101112823808,644034398091774723617,[4127, 1951, 1471, 151, 127, 47],4127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (1375469413468150431744,858764548751886674113,[5503, 1951, 1471, 151, 127, 47],5503,4) :=
  WindowCover.node (WindowCover.add c11 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (1207534194381922762752,753896335638808744801,[4831, 1951, 1471, 127, 47, 43],4831,4) :=
  WindowCover.node (WindowCover.add c3 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (2164673175294138384384,1351616483180041661393,[8191, 2063, 1471, 151, 127, 61, 47],8191,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (149565463203495628252075236647415358376910523881870065664,93373062700182862541065637769383853876881310218081170853,[1236727, 524287, 131071, 46831, 16381, 1471, 127, 47, 43],1236727,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (120936425150474177225772551965683123837182083596288,75500140855809618890074881335479741185307113225539,[524287, 154591, 131071, 46831, 16381, 1471, 127, 47, 43],524287,5) :=
  WindowCover.node (WindowCover.add c66 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (14838180180565066908696576,9264329891866515155665007,[8191, 4831, 2927, 1471, 127, 47, 43],8191,5) :=
  WindowCover.node (WindowCover.add c67 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (1811301291572884144128,1131037711130083647377,[4831, 2927, 1471, 127, 47, 43],4831,5) :=
  WindowCover.node (WindowCover.add c68 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (257594633372252006852876399328815480832,160815439676290877577937264757981281973,[131071, 11467, 8191, 6143, 5503, 4831, 1471, 127],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (623639661634437062858309812623315110286985229632882870700451299328,389335745645256911436467332929130774366318525521117792017262414211,[1048573, 282427, 154591, 131071, 16381, 6143, 5503, 127, 61, 47],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (735544302504004562267071067894118345214551065612361137044812988416,459197431847493349828851148419275639549877796884103866462452202889,[1236727, 524287, 282427, 131071, 16381, 6143, 5503, 127, 61, 47],1236727,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (1134396099832814509048360291702477011319424220181561344,708200972711875173147537867937638451995461235395909761,[282427, 154591, 131071, 16381, 6143, 5503, 127, 61, 47],282427,6) :=
  WindowCover.node (WindowCover.add c71 (WindowCover.add c72 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (103475584339599687162047307882380132352,64599879816792318721256217703918341013,[36857, 16381, 5503, 4831, 1471, 127, 61, 47],36857,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (87681085519951636807343358830715076608,54739095600787934611703419570531342979,[31231, 16381, 6143, 5503, 4831, 1471, 127, 47],31231,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (116235588123000686908399683197572895692919434650038650794937937338250186194944,72565317701230016169735247236700737421024521784098752597888768637890398942481,[786271, 770047, 524287, 524221, 154591, 131071, 31231, 5503, 1471, 127],786271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (150945899636127471155563917051369389561325313032484534464004759882825728,94234920337628763140087874164435076587564813295940056383426944898026223,[786271, 524287, 524221, 154591, 131071, 31231, 5503, 1471, 127, 47],786271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (147831269742532720112632375561603231061158777942033610245484943299837952,92290466901653521711642992348313415375900321624603670487514824580698511,[770047, 524287, 524221, 154591, 131071, 31231, 24571, 5503, 1471, 127],770047,5) :=
  WindowCover.node (WindowCover.add c76 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (366166486024709735740987681985860569256830390676582614171648,228596996829932727907002487047420576598743763355014658969999,[524221, 154591, 131071, 31231, 24571, 5503, 1471, 127, 47],524221,5) :=
  WindowCover.node (WindowCover.add c77 (WindowCover.add c78 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (366212586699762730164264280806610302762045644530454932488192,228625777443053483389979823255136653898309246402014742842053,[524287, 262111, 154591, 131071, 31231, 24571, 5503, 1471, 127, 47],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (2664872560434171517507599154336378134864731308032,1663684071897106452432667475951219114865113646629,[154591, 131071, 31231, 24571, 8191, 5503, 1471, 127, 47],154591,5) :=
  WindowCover.node (WindowCover.add c79 (WindowCover.add c80 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (4210946337020294109878619130036224,2629021568013219623332418936093819,[24571, 8191, 5503, 4831, 1471, 127, 61, 47],24571,5) :=
  WindowCover.node (WindowCover.add c81 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (2807411805838615420317090126495744,1752716710985493087371631378134909,[16381, 6143, 5503, 4831, 1471, 127, 61, 47],16381,5) :=
  WindowCover.node (WindowCover.add c74 (WindowCover.add c75 (WindowCover.add c73 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (1965291087129608206580172724371456,1226933796768857165795158843359563,[11467, 8191, 6143, 5503, 4831, 1471, 127],11467,5) :=
  WindowCover.node (WindowCover.add c70 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (171371737629020597016059707392,106996930040015450056262217089,[8191, 6143, 5503, 4831, 1471, 127, 61, 47],8191,5) :=
  WindowCover.node (WindowCover.add c82 (WindowCover.add c83 (WindowCover.add c84 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (3800763365923429023744,2373749456601333736193,[6143, 4831, 1471, 127, 61, 47, 43],6143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (528484661937045504,330104765808187967,[4127, 1471, 151, 127, 61, 47],4127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (264242330968522752,165012389595903023,[2063, 1471, 151, 127, 61, 47],2063,5) :=
  WindowCover.node (WindowCover.add c65 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (618613829089099776,386415343741060351,[4831, 1471, 127, 61, 47, 43],4831,4) :=
  WindowCover.node (WindowCover.add c86 (WindowCover.add c85 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (231980185908412416,144855762267658931,[1811, 1471, 127, 61, 47, 43],1811,5) :=
  WindowCover.node (WindowCover.add c2 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (249903599830695936,156053888561127871,[1951, 1471, 151, 127, 47, 43],1951,4) :=
  WindowCover.node (WindowCover.add c61 (WindowCover.add c62 (WindowCover.add c63 (WindowCover.add c64 (WindowCover.add c60 (WindowCover.add c59 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (463960371816824832,289791511151699783,[3623, 1471, 127, 61, 47, 43],3623,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (128024385159168,79986616381921,[1471, 151, 127, 61, 47, 43],1471,4) :=
  WindowCover.node (WindowCover.add c87 (WindowCover.add c88 (WindowCover.add c89 (WindowCover.add c90 (WindowCover.add c91 (WindowCover.add c92 (WindowCover.add c69 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (33081627650805054918623232,20654666251981336981453451,[15607, 8191, 1523, 151, 47, 43, 23],15607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (2119530218529283375104,1323423223680485486093,[8191, 1951, 1523, 151, 47, 43, 23],8191,5) :=
  WindowCover.node (WindowCover.add c94 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (1250191652335631990784,780546647979541616813,[4831, 1951, 1523, 47, 43, 23],4831,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (1576193614658251259904,984125363867395567793,[6091, 1951, 151, 47, 43, 23],6091,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (348801136367881747525732876853182464,217757073889144749634958590547371039,[194911, 131071, 8191, 2063, 151, 61, 47, 23],194911,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (1286225664732879484249920503808,802994338945819207935156493633,[94207, 8191, 6091, 2063, 151, 61, 47],94207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (61401432500370814482467805160434630131712,38332745763826505978995322530646832234563,[524287, 131071, 69151, 8191, 5503, 1523, 151, 61],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (1745763624431936077824,1090053773099662645823,[6091, 2161, 151, 61, 43],6091,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (1577262473551112306688,984824480933745450659,[5503, 2161, 1523, 151, 61],5503,5) :=
  WindowCover.node (WindowCover.add c100 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (2503000494472700311099380921315291806394482688,1562615027818506740625172715185602285149948317,[524287, 131071, 70621, 8191, 6091, 151, 61, 47, 43],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (36423451012127047740787106468855808,22739258277522054256422098110712221,[70621, 8191, 6091, 151, 61, 47, 43],70621,6) :=
  WindowCover.node (WindowCover.add c103 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (1414151213297682087936,882965890359225191341,[4831, 2207, 1523, 61, 47, 43],4831,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (1782907531334743228416,1113257138931492577201,[6091, 2207, 151, 61, 47, 43],6091,6) :=
  WindowCover.node (WindowCover.add c104 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (22767245983830458145039782529247047018059522899968,14213491226454802660745118355029478189765003247603,[524287, 194911, 131071, 9661, 8191, 5503, 61, 47, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (128325755725545921762981832131100843763871922759267552101138432,80113145705282574825539140855395718234710427072001950768081433,[7995391, 524287, 524221, 131071, 9661, 6091, 5503, 47, 23],7995391,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (30616731547127775844035603135291834202089238560768,19113915576120869423534657957504356130734000473203,[524287, 262111, 131071, 9661, 6091, 5503, 61, 47, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (29181572255856161351346434238325029473866305503232,18217949074569721889926562097863306369307684742259,[499711, 262111, 131071, 9661, 6091, 5503, 47, 23],499711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (43425075500164905824737134035581678424948736,27110134766749514408606580661030081214611469,[194911, 131071, 9661, 8191, 5503, 61, 47, 23],194911,5) :=
  WindowCover.node (WindowCover.add c107 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (58396781057601501167365270872672718433550336,36456970277960104720381504705446360735120269,[262111, 131071, 9661, 6091, 5503, 61, 47, 23],262111,5) :=
  WindowCover.node (WindowCover.add c109 (WindowCover.add c110 (WindowCover.add c108 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (111332454278538034700229040403816038463963136,69504710121168977608442843291061063325490669,[499711, 131071, 9661, 8191, 6091, 5503, 47, 23],499711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (222793237461854097360537750551950000128,139089814154919498687126845899051778579,[131071, 9661, 8191, 6091, 5503, 61, 47, 23],131071,5) :=
  WindowCover.node (WindowCover.add c111 (WindowCover.add c112 (WindowCover.add c113 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (160132639425707632477886508209214062592,99970505467208621379391007710416269843,[94207, 9661, 8191, 6091, 5503, 61, 47],94207,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (90010207425879784853267025137969922048,56194386283559324066178651947755257299,[31231, 16381, 6091, 5503, 4831, 47, 23],31231,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (1699777507490952280887891773620224,1061179163620629267245438318919149,[9661, 8191, 6091, 5503, 61, 47, 23],9661,5) :=
  WindowCover.node (WindowCover.add c114 (WindowCover.add c115 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (2881986661945433685107166532337664,1799314344195169032889713808323629,[16381, 6091, 5503, 4831, 61, 47, 23],16381,5) :=
  WindowCover.node (WindowCover.add c116 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (625550737468299224606432250120978555192537896547988326695584137216,390528404576616679893876694316066903603968492225011815870083235767,[1048573, 786271, 154591, 131071, 16381, 5503, 1523, 61, 47, 23],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (584263078228140699309647227049534095826795381023419144339456,364753049775956808953002862860575445755736614337606651698403,[770047, 524287, 154591, 131071, 24571, 16381, 5503, 1523, 61, 23],770047,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (758735920654479589986140119901011489967892106756227072,473676346737220986450181434198919605888649153022616349,[524287, 154591, 131071, 24571, 16381, 5503, 1523, 61, 47, 23],524287,6) :=
  WindowCover.node (WindowCover.add c120 (WindowCover.add c119 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (1714286442223311033121340620013568,1070238647532675355227175766396377,[9661, 8191, 6143, 5503, 1523, 61, 47, 23],9661,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (21475095375687397624774656,13410028656861693540752399,[6091, 5503, 4831, 61, 47, 23],6091,5) :=
  WindowCover.node (WindowCover.add c117 (WindowCover.add c118 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (21658402164842969633390592,13524512565933571403848627,[6143, 5503, 4831, 1523, 61, 47, 23],6143,6) :=
  WindowCover.node (WindowCover.add c122 (WindowCover.add c121 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : WindowCover.Covers (6707320015040168583245277502030175643129272598528,4187359636228001106330433283433245474523833124073,[194911, 154591, 131071, 8647, 8191, 6143, 61, 43],194911,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : WindowCover.Covers (76358011073700216283765536632881545216,47671552360188290120442060775832728357,[24571, 15823, 8191, 6091, 4831, 61, 47],24571,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : WindowCover.Covers (79050615357011940290738563013136089088,49352695393556492476961473650313842079,[24571, 16381, 6091, 4831, 61, 47, 43, 23],24571,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : WindowCover.Covers (1698296473043580595297057826144256,1060261748196532481382193211541463,[8647, 8191, 6143, 6091, 4831, 61, 43],8647,6) :=
  WindowCover.node (WindowCover.add c125 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : WindowCover.Covers (3217101390078623648491720780283904,2008574962091754201170545506911149,[16381, 6143, 6091, 4831, 61, 47, 43, 23],16381,6) :=
  WindowCover.node (WindowCover.add c127 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : WindowCover.Covers (31962932652185894139199488,19960302512875546391477903,[8191, 6091, 4831, 61, 47, 43, 23],8191,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : WindowCover.Covers (3901725177268785905664,2436857833338486923633,[6091, 4831, 61, 47, 43, 23],6091,5) :=
  WindowCover.node (WindowCover.add c130 (WindowCover.add c128 (WindowCover.add c129 (WindowCover.add c126 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : WindowCover.Covers (273576978529910784,170845594394670499,[2063, 1523, 151, 61, 47, 23],2063,6) :=
  WindowCover.node (WindowCover.add c99 (WindowCover.add c98 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : WindowCover.Covers (258731716129062912,161570409434804723,[1951, 1523, 151, 47, 43, 23],1951,5) :=
  WindowCover.node (WindowCover.add c95 (WindowCover.add c96 (WindowCover.add c97 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : WindowCover.Covers (292663744473858048,182770832200212211,[2207, 1523, 151, 61, 47, 43],2207,6) :=
  WindowCover.node (WindowCover.add c105 (WindowCover.add c106 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : WindowCover.Covers (640467035008008192,400075165545638963,[4831, 1523, 61, 47, 43, 23],4831,5) :=
  WindowCover.node (WindowCover.add c131 (WindowCover.add c123 (WindowCover.add c124 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : WindowCover.Covers (480350276256006144,300035670621372379,[3623, 1523, 61, 47, 43, 23],3623,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : WindowCover.Covers (286566583130652672,178961381234553053,[2161, 1523, 151, 61, 43],2161,5) :=
  WindowCover.node (WindowCover.add c101 (WindowCover.add c102 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : WindowCover.Covers (729538609413095424,455726275304833619,[5503, 1523, 151, 61, 47, 23],5503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : WindowCover.Covers (547153957059821568,341774002940768371,[4127, 1523, 151, 61, 47, 23],4127,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : WindowCover.Covers (132546985721856,82814151427373,[1523, 151, 61, 47, 43, 23],1523,5) :=
  WindowCover.node (WindowCover.add c132 (WindowCover.add c133 (WindowCover.add c134 (WindowCover.add c135 (WindowCover.add c136 (WindowCover.add c137 (WindowCover.add c138 (WindowCover.add c139 WindowCover.empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : WindowCover.Covers (12371668482914254939783382396043264,7723599384408655005665990312843809,[131071, 8191, 6143, 4831, 2161, 2063, 127, 61],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : WindowCover.Covers (15362685525062500113973248,9592517740689769079697953,[8191, 4831, 2161, 2063, 127, 61],8191,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : WindowCover.Covers (179512453103616,112177015360913,[2063, 151, 127, 61, 47, 23],2063,5) :=
  WindowCover.node (WindowCover.add c142 (WindowCover.add c141 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(128024385159168,79986616381921,[1471, 151, 127, 61, 47, 43],1471,4),
    (132546985721856,82814151427373,[1523, 151, 61, 47, 43, 23],1523,5),
    (179512453103616,112177015360913,[2063, 151, 127, 61, 47, 23],2063,5)] := (WindowCover.add c93 (WindowCover.add c140 (WindowCover.add c143 WindowCover.empty)))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := WindowCover.close1
