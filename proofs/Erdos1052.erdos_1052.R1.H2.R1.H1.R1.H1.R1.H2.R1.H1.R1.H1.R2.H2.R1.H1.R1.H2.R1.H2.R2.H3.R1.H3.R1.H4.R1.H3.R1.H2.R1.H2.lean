import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (30749933263529314039652251384609135058983865323012629725184,19197032165094492352143148165139803708470312672442293080621,[16777183, 2112511, 131071, 94207, 9661, 8191, 1951, 127, 47],16777183,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (867612749612297417388116280103004439155048448,541646662951374644499288289567892311520562317,[524287, 131071, 94207, 9661, 8191, 2063, 1951, 127, 47],524287,5) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (602750542692383438152533647186536453457917671112704,376295452923934373937835549876010849358475006711481,[524221, 249727, 131071, 9661, 2063, 127, 47, 23],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (4386675032567957850446428585262302887936,2738604443795926411522383543005344222451,[249727, 131071, 9661, 8191, 2063, 127, 47, 23],249727,5) :=
  WindowCover.node (WindowCover.add c2 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (4604210045074851711046475722947657990144,2874412255654350821699469712288514175443,[262111, 131071, 9661, 2063, 1951, 127, 47, 23],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (2482259987675564052738522377308858220544,1549671972022433125527634340081882205043,[141311, 131071, 9661, 8191, 2063, 1951, 127, 47],141311,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (15536801802680300832771001100009472,9699665950079066547250807960010593,[115931, 8191, 2063, 1951, 127, 47, 23],115931,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (17565811733437811740959878689062912,10966393076423159736521815995088013,[131071, 9661, 8191, 2063, 1951, 127, 47, 23],131071,5) :=
  WindowCover.node (WindowCover.add c3 (WindowCover.add c4 (WindowCover.add c5 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (134016507976057523658446340096,83667577697760448432695378803,[9661, 8191, 2063, 1951, 127, 47, 23],9661,5) :=
  WindowCover.node (WindowCover.add c6 (WindowCover.add c7 (WindowCover.add c1 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (122504015570745192398198931456,76479492666279113974654061713,[8831, 8191, 4831, 2063, 1951, 127, 47],8831,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (216490339110981766638483800064,135161979622083357694760043161,[15607, 8191, 4831, 2063, 127, 47, 23],15607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (10402854583113552343597056,6494993233594591415460079,[6143, 4831, 2063, 1951, 127, 47, 23],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (2152908647167539806208,1344440743861434778609,[6143, 2063, 1951, 151, 127, 47, 23],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (1693172946470304743424,1057299891517921441553,[4831, 2063, 1951, 127, 47, 23],4831,5) :=
  WindowCover.node (WindowCover.add c11 (WindowCover.add c8 (WindowCover.add c9 (WindowCover.add c10 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (19574717409984328482828559013541587404254218498708286210048,12220400349078270730763372255627157459955586717211300412721,[14839711, 524287, 131071, 16381, 2161, 1951, 127, 43],14839711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (2515939021567578263565624077967821775052996608,1570691528687999231859342002828477657517203153,[463741, 131071, 16381, 2161, 1951, 127, 43],463741,5) :=
  WindowCover.node (WindowCover.add c14 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (170077076002159367540843741184,106179671996478159929681187311,[15607, 8191, 3623, 2161, 127, 43],15607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (1125414140153026128300378362191231844352,702604264588548610798895144210110774721,[115931, 69151, 8191, 1951, 127, 43],115931,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (4635899043907781858392975796600832,2894204797854921302302111394566643,[33023, 9661, 8191, 2161, 1951, 127],33023,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (9271798087815563716785951593201664,5788497237801653007090438520938227,[66047, 9661, 8191, 2161, 1951, 127],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (13777482039988472209091144797293028736369911467550706484903936,8601228114424106932670222321819790484527191493778872358439029,[699007, 524287, 499423, 154591, 131071, 16381, 2161],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (37593935309139217178159115006290816144096240861184,23469825017060681836235856064577607248644241601781,[499423, 154591, 131071, 16381, 2161, 127, 43],499423,4) :=
  WindowCover.node (WindowCover.add c20 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (3714936878756499678738802890768384,2319265635907503591595629995652427,[16381, 15607, 4831, 2161, 127, 43],16381,4) :=
  WindowCover.node (WindowCover.add c21 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (140379694885773433211996602368,87642091810402486215731804941,[9661, 8191, 2161, 1951, 127, 43],9661,4) :=
  WindowCover.node (WindowCover.add c18 (WindowCover.add c19 (WindowCover.add c17 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (10896788570102471011074048,6803529024623321400295313,[6143, 4831, 2161, 1951, 127, 43],6143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (14529051426803294681432064,9071741207991148557678481,[8191, 4831, 2161, 1951, 127, 43],8191,4) :=
  WindowCover.node (WindowCover.add c23 (WindowCover.add c22 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (26651820024302352351155951631335424,16638680809754719868911312579613969,[262111, 6143, 5503, 2161, 1951, 151, 127],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (101681037206622941151705956352,63479521308738358439406635279,[8191, 6143, 5503, 2161, 1951, 151, 127],8191,5) :=
  WindowCover.node (WindowCover.add c26 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (271511891825429695216121892212652891426521088,169504786680047567461397539790342107219703297,[249727, 131071, 69151, 8191, 7247, 5503, 127],249727,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (14642559641075195421130752,9142699868024091103799201,[7247, 5503, 2161, 1951, 127],7247,5) :=
  WindowCover.node (WindowCover.add c28 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (18474025655273063435993088,11535439089358233407124593,[8191, 6143, 2161, 1951, 151, 127, 43],8191,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (1330174385998836793344,830586796650784584503,[3623, 2161, 1951, 127, 43],3623,5) :=
  WindowCover.node (WindowCover.add c16 (WindowCover.add c15 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (1515165525773509459968,946130750697705763247,[4127, 2161, 1951, 151, 127],4127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (2020220701031345946624,1261584085555966759183,[5503, 2161, 1951, 151, 127],5503,4) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c27 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (173695737193694673233202118656,108442928835938298402295489417,[15607, 6143, 4831, 2207, 127, 47, 43],15607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (24569133822689881493677196636825885821390131560448,15338393767730273379507660432582670473016370127929,[524287, 131071, 70621, 9661, 8191, 1951, 127, 47, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (46861903806094897258142846368457576411037696,29255720183278001132028183862240853717556167,[131071, 70621, 9661, 8191, 1951, 127, 47, 43],131071,5) :=
  WindowCover.node (WindowCover.add c35 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (89284740552432758350231145766465558181576704,55740348621811578371249187626292785408855879,[249727, 70621, 9661, 8191, 127, 47, 43],249727,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (165709403779112266750892027100650981874991104,103452843123284368512170632975542992542220429,[249727, 131071, 35311, 9661, 8191, 127, 47, 43],249727,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (663559567926352939001201415542714400768,414263748506506579233205191971805181427,[131071, 35311, 9661, 8191, 1951, 127, 47, 43],131071,5) :=
  WindowCover.node (WindowCover.add c38 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (586912443762496558565424213460525252608,366412178346909798789089204404356009247,[115931, 35311, 8191, 1951, 127, 47, 43],115931,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (5062557738695930015573130916921344,3160605690858439923653631939725837,[35311, 9661, 8191, 1951, 127, 47, 43],35311,5) :=
  WindowCover.node (WindowCover.add c39 (WindowCover.add c40 (WindowCover.add c36 (WindowCover.add c37 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (7648170700112763851804355688660992,4775008771257173823357737478434167,[33023, 15607, 8191, 4831, 2207, 127, 47],33023,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (3793978088942808182541756143763456,2368634548101740132647642480520549,[16381, 15607, 4831, 2207, 127, 47, 43],16381,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (243079067718016926098267308032,151767447177660032847289195907,[16381, 4831, 2207, 1951, 127, 47, 43],16381,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (231594316258259564310936158208,144596456144419762691388955529,[15607, 8191, 4831, 2207, 127, 47, 43],15607,5) :=
  WindowCover.node (WindowCover.add c42 (WindowCover.add c43 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (14838180180565066908696576,9264846296176059632946047,[8191, 4831, 2207, 1951, 127, 47, 43],8191,5) :=
  WindowCover.node (WindowCover.add c44 (WindowCover.add c45 (WindowCover.add c41 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (11128635135423800181522432,6948351946942929352360831,[6143, 4831, 2207, 1951, 127, 47, 43],6143,6) :=
  WindowCover.node (WindowCover.add c34 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (890937864465692103305293674024423504746643456,556209714266571614260009362082722069895943551,[262111, 249727, 131071, 6143, 5503, 2207, 151, 127, 47],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (3567633042613131500293494017588830666752,2227271037038732753206538988906774477313,[262111, 131071, 6143, 5503, 2207, 1951, 151, 127, 47],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (517000696773791645051290942019012710382940176564601744465869144064,322761388074376903071491624500289888264362110223182084680931019457,[1397761, 524287, 499423, 131071, 70621, 16381, 151, 47],1397761,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (387843916645953889444706858704589360547132568134668641443646537728,242129288896537828988205556727611135957454079061479543412742151101,[1048573, 499423, 131071, 70621, 16381, 5503, 151, 127, 47],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (1412597953272516985445308174766285305909667168256,881883114985322879178074102653807636727413637537,[131071, 70621, 16381, 15607, 5503, 151, 127, 47],131071,5) :=
  WindowCover.node (WindowCover.add c50 (WindowCover.add c51 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (7488833810527081271558431611813888,4675624463246896263873542106841499,[28387, 15607, 8191, 5503, 2207, 127],28387,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (263802797327289040142258405376,164710059648673557046307891177,[15607, 8191, 5503, 2207, 151, 127, 47],15607,5) :=
  WindowCover.node (WindowCover.add c53 (WindowCover.add c52 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (12676326114522474378952704,7914879065209468065833503,[6143, 5503, 2207, 1951, 151, 127, 47],6143,6) :=
  WindowCover.node (WindowCover.add c49 (WindowCover.add c48 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (14954103463225731493920768,9337315413572035662232687,[7247, 5503, 2207, 1951, 127, 47],7247,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (294477541202555207600660545536,183865872509867646908135448937,[15607, 8191, 6143, 2207, 151, 127, 47, 43],15607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (2063204120202225647616,1288438721342905431521,[5503, 2207, 1951, 151, 127, 47],5503,5) :=
  WindowCover.node (WindowCover.add c55 (WindowCover.add c56 (WindowCover.add c54 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (1547403090151669235712,966270507538101165889,[4127, 2207, 1951, 151, 127, 47],4127,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (1358475968679663108096,848267033877039138361,[3623, 2207, 1951, 127, 47, 43],3623,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (25490808045614583243448130321459970048,15914134005713135973223994122739087587,[17293, 8191, 6143, 5503, 3623, 1951, 127],17293,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (30674263287918924888303335881989685248,19151412168988613459877026201247936161,[15607, 8647, 8191, 6143, 5503, 4831, 127],15607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (32880407069981863802753759561518153728,20528925035326204844244315732361388899,[16381, 8831, 6143, 5503, 4831, 1951, 127, 47],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (2007105791111089232252091292975104,1253215617808815386377163526790879,[8831, 8191, 6143, 5503, 4831, 1951, 127, 47],8831,6) :=
  WindowCover.node (WindowCover.add c63 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (1965291087129608206580172724371456,1227104002626296755294228628259623,[8647, 8191, 6143, 5503, 4831, 1951, 127],8647,5) :=
  WindowCover.node (WindowCover.add c62 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (820335729879023616,512506006552555231,[4831, 1951, 127, 47, 43, 23],4831,4) :=
  WindowCover.node (WindowCover.add c64 (WindowCover.add c65 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (615251797409267712,384352983179446823,[3623, 1951, 127, 47, 43, 23],3623,5) :=
  WindowCover.node (WindowCover.add c61 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (374855399746043904,234133876311631007,[2207, 1951, 151, 127, 47, 43],2207,5) :=
  WindowCover.node (WindowCover.add c58 (WindowCover.add c59 (WindowCover.add c60 (WindowCover.add c46 (WindowCover.add c47 (WindowCover.add c57 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (367045912251334656,229253877077224561,[2161, 1951, 151, 127, 43],2161,4) :=
  WindowCover.node (WindowCover.add c31 (WindowCover.add c32 (WindowCover.add c33 (WindowCover.add c24 (WindowCover.add c25 (WindowCover.add c30 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (169771467276288,106086939878401,[1951, 151, 127, 47, 43, 23],1951,4) :=
  WindowCover.node (WindowCover.add c66 (WindowCover.add c67 (WindowCover.add c68 (WindowCover.add c69 (WindowCover.add c12 (WindowCover.add c13 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (26815599173122582252936495104,16740888303665378565429683609,[524287, 94207, 8191, 761, 151, 61, 47, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (31584277036209943639687710126326488185062817792,19717911174629195091740022039066834527873638439,[4194271, 770047, 524287, 262111, 761, 151, 61, 43, 23],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (18629895009394611648891061445892768028138930176,11630553603395905891452179616932278815674267861,[1816831, 1048573, 262111, 131071, 761, 61, 43, 23],1816831,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (10254054865499183000349543296184109498368,6401560521257016140440238864777339673131,[1048573, 262111, 131071, 761, 151, 61, 47, 43, 23],1048573,5) :=
  WindowCover.node (WindowCover.add c73 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (7530335904826855206264093059850788929536,4701153352901897634115683521419296590009,[770047, 524287, 262111, 131071, 761, 151, 61, 43, 23],770047,5) :=
  WindowCover.node (WindowCover.add c72 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (7690555817695511700014392912188039757824,4801178022219412916737849907126836201657,[786431, 524287, 262111, 131071, 761, 151, 61, 47, 43, 23],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (9777816380820335408995124650180608,6104252788514698156654984168388501,[524221, 131071, 761, 151, 61, 47, 43, 23],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (9779047416299834823626699971756032,6105021320649126136606835065157447,[524287, 262111, 131071, 761, 151, 61, 47, 43, 23],524287,5) :=
  WindowCover.node (WindowCover.add c74 (WindowCover.add c75 (WindowCover.add c76 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (9320654568660780066269198410579968,5818847900411216510899446595557191,[499711, 262111, 131071, 761, 151, 47, 43, 23],499711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (10996802069532142419780922163331072,6865263721410587796357273225046727,[524287, 294751, 131071, 8191, 761, 47, 43, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (14356455315562955793068010892763999502336,8962683913044321560871471735913250944409,[770047, 524287, 499711, 131071, 8191, 761, 151, 43, 23],770047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (14661911811638763363133287720269616513024,9153379563090770887280532732087773672857,[786431, 524287, 499711, 131071, 8191, 761, 151, 47, 43, 23],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (19546829369976092237536581985144601051136,12203020154067972224462937881847523869209,[1048447, 524287, 499711, 131071, 761, 151, 47, 43, 23],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (16575787669863745169323537842609498095616,10348206995413054948062305536243767643289,[889087, 524287, 499711, 131071, 8191, 761, 47, 43],889087,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (37308659719127070960607297536,23291740219407526340393325977,[524287, 131071, 8191, 761, 151, 61, 47, 43, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (35559816294792989509328830464,22199937814174973621478864281,[499711, 131071, 8191, 761, 151, 47, 43, 23],499711,5) :=
  WindowCover.node (WindowCover.add c81 (WindowCover.add c82 (WindowCover.add c83 (WindowCover.add c84 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (13989039539766075358810472448,8733308603020463506769271793,[196583, 131071, 761, 151, 61, 47, 43, 23],196583,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (18652052719688100478413963264,11644426279211817452286314681,[262111, 131071, 761, 151, 61, 47, 43, 23],262111,5) :=
  WindowCover.node (WindowCover.add c77 (WindowCover.add c78 (WindowCover.add c79 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (13213388769696027840136347648,8249070068798668884529377893,[185683, 131071, 8191, 151, 47, 43, 23],185683,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (20794841342472437256608022528,12982168549164723843560414233,[292223, 131071, 8191, 151, 61, 47, 43, 23],292223,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (26669862221094742131996622848,16649942254242830633663683993,[374783, 131071, 8191, 761, 151, 47, 43, 23],374783,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (13057120045744300835456679936,8151511553096736683571689177,[183487, 131071, 8191, 761, 151, 43, 23],183487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (13971534026973668781783515136,8722379916835274380432481527,[196337, 131071, 8191, 151, 61, 47, 23],196337,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (23891751573064039826580307968,14915568641764035949971440153,[335743, 131071, 8191, 761, 151, 47, 23],335743,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (25558617961882461209830096896,15956192809251312760186786457,[359167, 131071, 8191, 761, 151, 47, 43],359167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (71160621107343809052672,44425553598329781856871,[131071, 8191, 761, 151, 61, 47, 43, 23],131071,5) :=
  WindowCover.node (WindowCover.add c85 (WindowCover.add c86 (WindowCover.add c87 (WindowCover.add c88 (WindowCover.add c89 (WindowCover.add c90 (WindowCover.add c91 (WindowCover.add c92 (WindowCover.add c93 (WindowCover.add c94 (WindowCover.add c95 (WindowCover.add c80 WindowCover.empty)))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (51146696420903362756608,31930771321175956232807,[94207, 8191, 761, 151, 61, 47, 43],94207,5) :=
  WindowCover.node (WindowCover.add c71 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (142303869016175082995712,88840599974150021379911,[262111, 761, 151, 61, 47, 43, 23],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (542912453516722176,338942661598139801,[8191, 761, 151, 61, 47, 43, 23],8191,5) :=
  WindowCover.node (WindowCover.add c96 (WindowCover.add c97 (WindowCover.add c98 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (66273492860928,41379887876711,[761, 151, 61, 47, 43, 23],761,5) :=
  WindowCover.node (WindowCover.add c99 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (1947487494361159007628191048297160184047035851210752,1215810053416204823227093757524321027352146739156501,[524287, 499423, 262111, 131071, 5503, 1811, 127, 47, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (3898976290444417810446424441022410302330765312,2434122979646177294026891656138101844637076321,[524221, 131071, 15607, 5503, 1811, 127, 47, 23],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (7437643384757636670048995351248918020096,4643314517438594207456190530593207530101,[262111, 131071, 15607, 5503, 1811, 127, 47, 23],262111,5) :=
  WindowCover.node (WindowCover.add c102 (WindowCover.add c101 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (28375821727954602116839348641988608,17715069254776007902973131728898091,[131071, 15607, 8191, 5503, 1811, 127, 47, 23],131071,5) :=
  WindowCover.node (WindowCover.add c103 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (25092096264319230680466826362617856,15665018744316466983377672305654763,[115903, 15607, 8191, 5503, 127, 47, 23],115903,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (1393651707912936116654206596542726876609701082038272,870051247807741474118035846116273105502012284108551,[770047, 524287, 131071, 115903, 16381, 5503, 1951, 127, 23],770047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (1809824462777562069707611209356724355637182464,1129867719512888790058315721139453962552951033,[524287, 131071, 115903, 16381, 5503, 1951, 127, 47, 23],524287,5) :=
  WindowCover.node (WindowCover.add c106 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (21406515019519442579917812214530048,13364120890628865016656862346985401,[94207, 16381, 5503, 1951, 1811, 127, 47],94207,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (26336412160563662032765732282957824,16441896075520474508535250210734329,[115903, 16381, 5503, 1951, 127, 47, 23],115903,5) :=
  WindowCover.node (WindowCover.add c107 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (216490339110981766638483800064,135156283653714459361514993621,[15607, 8191, 5503, 1811, 127, 47, 23],15607,5) :=
  WindowCover.node (WindowCover.add c104 (WindowCover.add c105 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (13870472777484736458129408,8659978449010986055072403,[8191, 5503, 1951, 1811, 127, 47, 23],8191,5) :=
  WindowCover.node (WindowCover.add c110 (WindowCover.add c108 (WindowCover.add c109 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (284930235559584287341783547904,177891506906024682746765963801,[15607, 8191, 7243, 127, 47, 43, 23],15607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (157872672803644600008440807424,98560124317062563702908008521,[8647, 8191, 7243, 1951, 127, 43],8647,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (1890053521641270411264,1180214341799834408173,[6143, 1951, 1811, 127, 47, 43, 23],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (2228442010216367652864,1391550134731597040273,[7243, 1951, 127, 47, 43, 23],7243,5) :=
  WindowCover.node (WindowCover.add c112 (WindowCover.add c113 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (2520071362188360548352,1573683163549152472301,[8191, 1951, 1811, 127, 47, 43, 23],8191,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (340720898052980736,212803060680089021,[2161, 1811, 127, 61, 43],2161,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (307625898704633856,192123448119784211,[1951, 1811, 127, 47, 43, 23],1951,5) :=
  WindowCover.node (WindowCover.add c114 (WindowCover.add c115 (WindowCover.add c116 (WindowCover.add c111 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (157595234992128,98474345525261,[1811, 127, 61, 47, 43, 23],1811,5) :=
  WindowCover.node (WindowCover.add c117 (WindowCover.add c118 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (20528276859356980446472632121558245169988370432,12815764750742157292102715608173133049718249071,[499711, 154591, 131071, 65983, 8647, 8191, 127],499711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (2265098683988775522817347158016,1414136790133724338059359269163,[65983, 9661, 8191, 127, 61, 47, 23],65983,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (1072132063808460189267570720768,669337648980288025732868304491,[31231, 9661, 8191, 1031, 127, 47, 23],31231,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (1212739547586618902614137372672,757122446464302618714259504747,[35327, 9661, 8191, 1031, 127, 61, 47],35327,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (30725371050125000227946496,19182391060977745815319247,[8647, 8191, 4831, 1031, 127, 61],8647,5) :=
  WindowCover.node (WindowCover.add c120 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : WindowCover.Covers (34327998969277029625626624,21431835323245750239597461,[9661, 8191, 1031, 127, 61, 47, 23],9661,5) :=
  WindowCover.node (WindowCover.add c121 (WindowCover.add c122 (WindowCover.add c123 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : WindowCover.Covers (31379102349063830020030464,19590574240718685474162631,[8831, 8191, 4831, 1031, 127, 61, 47],8831,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : WindowCover.Covers (55048438835642547818201088,34369467411556402904676893,[15493, 8191, 4831, 1031, 47, 23],15493,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : WindowCover.Covers (433702086698336256,270832236163856711,[4831, 1031, 127, 61, 47, 23],4831,5) :=
  WindowCover.node (WindowCover.add c124 (WindowCover.add c125 (WindowCover.add c126 (WindowCover.add c127 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : WindowCover.Covers (325276565023752192,203110161792931663,[3623, 1031, 127, 61, 47, 23],3623,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : WindowCover.Covers (89756226551808,56061319843481,[1031, 151, 127, 61, 47, 23],1031,5) :=
  WindowCover.node (WindowCover.add c128 (WindowCover.add c129 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : WindowCover.Covers (2168965393170424016091199045632,1354106487422211437583669561359,[103681, 8191, 5503, 4831, 127, 61],103681,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : WindowCover.Covers (75209460158874090148529755624833024,46953080285481754072283820846147019,[131071, 24571, 8191, 4831, 1103, 127, 61, 47, 43],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : WindowCover.Covers (2850572524442571767808,1779908668002223732849,[6143, 4831, 1103, 127, 61, 47, 43],6143,6) :=
  WindowCover.node (WindowCover.add c132 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : WindowCover.Covers (2553637886479803875328,1594471333227451929329,[5503, 4831, 1103, 127, 61, 47],5503,5) :=
  WindowCover.node (WindowCover.add c131 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : WindowCover.Covers (528484661937045504,330049955128845359,[5503, 1103, 151, 127, 61, 47],5503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : WindowCover.Covers (96018288869376,59976368367953,[1103, 151, 127, 61, 47, 43],1103,5) :=
  WindowCover.node (WindowCover.add c135 (WindowCover.add c133 (WindowCover.add c134 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : WindowCover.Covers (2228946314968342462464,1391739613292560173893,[4831, 4603, 127, 61, 47, 43, 23],4831,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : WindowCover.Covers (46871571019218622669641852546711552,29261762146901751036903388780231613,[131071, 16381, 5503, 4831, 1151, 127, 61, 47, 23],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : WindowCover.Covers (34298088614093023510265856,21415065093293293339895687,[8647, 8191, 4831, 1151, 127, 61, 43],8647,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : WindowCover.Covers (484132561895817216,302354901866730431,[4831, 1151, 127, 61, 47, 43, 23],4831,6) :=
  WindowCover.node (WindowCover.add c138 (WindowCover.add c139 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : WindowCover.Covers (100192997081088,62586400717601,[1151, 151, 127, 61, 47, 43, 23],1151,6) :=
  WindowCover.node (WindowCover.add c140 (WindowCover.add c137 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : WindowCover.Covers (589418702995193856,367974377677318211,[9011, 151, 127, 61, 43, 23],9011,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : WindowCover.Covers (65403761983488,40836131137201,[751, 151, 127, 61, 43, 23],751,4) :=
  WindowCover.node (WindowCover.add c142 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : WindowCover.Covers (188035815702528,117505831408111,[2161, 151, 127, 61, 43],2161,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : WindowCover.Covers (95496450342912,59650114324247,[1097, 151, 127, 47, 43, 23],1097,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(169771467276288,106086939878401,[1951, 151, 127, 47, 43, 23],1951,4),
    (66273492860928,41379887876711,[761, 151, 61, 47, 43, 23],761,5),
    (157595234992128,98474345525261,[1811, 127, 61, 47, 43, 23],1811,5),
    (89756226551808,56061319843481,[1031, 151, 127, 61, 47, 23],1031,5),
    (96018288869376,59976368367953,[1103, 151, 127, 61, 47, 43],1103,5),
    (100192997081088,62586400717601,[1151, 151, 127, 61, 47, 43, 23],1151,6),
    (65403761983488,40836131137201,[751, 151, 127, 61, 43, 23],751,4),
    (188035815702528,117505831408111,[2161, 151, 127, 61, 43],2161,4),
    (95496450342912,59650114324247,[1097, 151, 127, 47, 43, 23],1097,6)] := (WindowCover.add c70 (WindowCover.add c100 (WindowCover.add c119 (WindowCover.add c130 (WindowCover.add c136 (WindowCover.add c141 (WindowCover.add c143 (WindowCover.add c144 (WindowCover.add c145 WindowCover.empty)))))))))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := WindowCover.close2
