import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (4052123920144616893114033444755603456,2529732089752089532497247446348947501,[253951, 67231, 8191, 6143, 6007, 127, 73, 23],253951,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (780281469867751866363831122569596507287803920384,487125906543258207042622153023717799657004176589,[1048447, 253951, 131071, 94207, 6143, 6007, 191, 127, 73, 11],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (373802489979524372156327117392835504327966412882357108811693195897356681216,233363054940472482593822098148106434987800135602977730260652982808115323189,[67108351, 2096893, 1572607, 1048573, 94207, 6007, 191, 127, 73, 31, 11],67108351,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (2656373500326558540903309680081213266533343439348618527506432,1658361719307887854242653972345465410471418492659932505458023,[1572607, 1048573, 1048447, 131071, 94207, 6007, 191, 127, 73, 31, 11],1572607,6) :=
  WindowCover.node (WindowCover.add c2 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (1371067635602073309126652442860623151435459067904,855952416353421077748124683939609831733434768269,[892351, 524287, 131071, 94207, 8191, 6143, 6007, 127, 31, 11],892351,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (1536465022325352897877353827705460570980352,959210463543405092556768226784762757853619,[524287, 131071, 94207, 8191, 6143, 6007, 191, 127, 73, 31, 11],524287,6) :=
  WindowCover.node (WindowCover.add c4 (WindowCover.add c3 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (1137391114701723792840911004597514559029248,710069355555820559879035477258946070975107,[388111, 131071, 94207, 8191, 6143, 6007, 73, 31, 11],388111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (744225245188842809909343260294832464068608,464616624915954938153881076510036081611187,[253951, 131071, 94207, 8191, 6143, 6007, 191, 127, 73, 11],253951,6) :=
  WindowCover.node (WindowCover.add c1 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (1488268794761184437492048497332757010055168,929123361943876714104965422138551375874067,[262111, 253951, 94207, 6143, 6007, 191, 127, 73, 11],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (2930574459696489139322955756579323904,1829552255812951861397990464735465037,[131071, 94207, 8191, 6143, 6007, 191, 127, 73, 31, 11],131071,6) :=
  WindowCover.node (WindowCover.add c5 (WindowCover.add c6 (WindowCover.add c7 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (5677988015661947707438226778372440064,3544770581714909767636480049057656397,[253951, 94207, 8191, 6143, 6007, 191, 127, 73, 11],253951,6) :=
  WindowCover.node (WindowCover.add c8 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (649211552673994434943210897522893669429180312003280896,405300416273051379061133416377795112625425528363901747,[1048447, 524287, 253951, 149503, 131071, 6143, 6007, 191, 127, 23, 11],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (599859234895194908287304217893248214479832875008,374490277529857435830242292003951246048860283623,[507901, 149503, 131071, 8191, 6143, 6007, 191, 127, 23, 11],507901,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (458380883268118428841001245545369679619684302848,286165603340789837542180791516349686366573827453,[388111, 253951, 149503, 131071, 8191, 6143, 6007, 23, 11],388111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (49441541683031183251835231294115096822246215322933854029736563054378745856,30866111672261994471020802283459079160847512755888079105405788552597800541,[33554167, 1048573, 524221, 149503, 6143, 6007, 191, 127, 31, 23, 11],33554167,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (351308727159783266403806264191124490176823456037958987022336,219320371964882338852023780938354460726655745548764776206613,[1048573, 524221, 149503, 131071, 6143, 6007, 191, 127, 31, 23, 11],1048573,6) :=
  WindowCover.node (WindowCover.add c14 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (1219002771585598473345520788839172642177024,761021277083025355383760082924056487747603,[262111, 149503, 131071, 6143, 6007, 191, 127, 31, 23, 11],262111,6) :=
  WindowCover.node (WindowCover.add c15 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (1181053106495337502682218652207016736456704,737329277811733853310472497600814422591923,[253951, 149503, 131071, 8191, 6143, 6007, 191, 127, 23, 11],253951,6) :=
  WindowCover.node (WindowCover.add c12 (WindowCover.add c13 (WindowCover.add c11 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (461933786275733027883445029805871437717130182656,288383947485932138157460656976124350071714616637,[262111, 253951, 223087, 131071, 6143, 6007, 127, 23, 11],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (1393258183888997298731583311455901469564460727641009373140698517141979136,869804229077300225075778979552653913599999141819334343504779194864504197,[8126431, 776221, 524287, 524221, 131071, 6143, 6007, 73, 23, 11],8126431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (198628605974620434376901784668486246523187499786270206603899889789018945840307232571392,124002868415480745220614922580394163206222175305190745061468267082754139697431188504837,[25161727, 8126431, 4194271, 1048573, 524221, 388111, 6007, 73, 23, 11],25161727,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (971407440651396553565246783360507036099767432544884002146631019137073152,606445018632074774564516928294316986229517133991676552645316280489190501,[4194271, 1048573, 524221, 388111, 253951, 6143, 6007, 73, 23, 11],4194271,6) :=
  WindowCover.node (WindowCover.add c20 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (171447713324740464047639026753180420332620851025518871398997557248,107033977040757526283774387495895050803975218865370830504163413787,[776221, 524287, 524221, 253951, 131071, 6143, 6007, 73, 23, 11],776221,6) :=
  WindowCover.node (WindowCover.add c19 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (421284840688325199405145831406732591459103783065223168,263006926070353925223511180435722019438848495613112681,[524221, 388111, 253951, 131071, 6143, 6007, 73, 23, 11],524221,6) :=
  WindowCover.node (WindowCover.add c22 (WindowCover.add c21 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (803638230918056089605445462812954419042130591744,501710015566629198798810388053363027118044671261,[388111, 262111, 253951, 131071, 6143, 6007, 73, 23, 11],388111,6) :=
  WindowCover.node (WindowCover.add c23 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (556851687565267211695111816752283376974074740736,347641188619459099446724471164246204806806298477,[268927, 262111, 253951, 131071, 6143, 6007, 127, 73, 23],268927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (890008551567904472571244874180946016125151346688,555631002524780957291344685989989091793222337773,[429823, 262111, 253951, 131071, 6143, 6007, 191, 127, 11],429823,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (585115853197949183968873850823368084017209409536,365286505841811695903933264001677778042713834627,[282577, 262111, 253951, 131071, 6007, 191, 127, 73, 11],282577,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (2070634844885126173901980518028183666163712,1292697232406783623238739402009639064901651,[262111, 253951, 131071, 6143, 6007, 191, 127, 73, 23, 11],262111,6) :=
  WindowCover.node (WindowCover.add c24 (WindowCover.add c25 (WindowCover.add c26 (WindowCover.add c27 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (7899809413094883766870576387300786176,4931869446176557348752014993684504141,[253951, 131071, 8191, 6143, 6007, 191, 127, 73, 23, 11],253951,6) :=
  WindowCover.node (WindowCover.add c28 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (4650694251257471895012516744136753152,2903431283246507607020537417063978573,[149503, 131071, 8191, 6143, 6007, 191, 127, 31, 23, 11],149503,6) :=
  WindowCover.node (WindowCover.add c16 (WindowCover.add c17 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (22358508756229317774375577976832,13958482469905256398425208205747,[94207, 8191, 6143, 6007, 191, 127, 73, 31, 11],94207,6) :=
  WindowCover.node (WindowCover.add c9 (WindowCover.add c10 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (31107490443449485599131238924288,19420555328297810793231824224691,[131071, 8191, 6143, 6007, 191, 127, 73, 31, 23, 11],131071,6) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c30 (WindowCover.add c18 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (15956259136154142881780940668928,9961496862591954875142241796051,[67231, 8191, 6143, 6007, 127, 73, 31, 23],67231,6) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (17602389154127208312350202396672,10989191560557741476769267856907,[74167, 8191, 6143, 6007, 191, 31, 23, 11],74167,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (15067690683545844587079193853952,9406755087911461069419694856627,[63487, 8191, 6143, 6007, 191, 127, 73, 23, 11],63487,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (237331317470165142815637504,148168209049277191699398221,[8191, 6143, 6007, 191, 127, 73, 31, 23, 11],8191,6) :=
  WindowCover.node (WindowCover.add c31 (WindowCover.add c32 (WindowCover.add c33 (WindowCover.add c34 (WindowCover.add c35 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (19157087900095198533538132525056,11960190873997244586862376535973,[62983, 8191, 6007, 191, 73, 23, 11],62983,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (8170900694591601254365686398976,5101163924363526369605830476253,[26863, 8191, 7873, 6007, 191, 11],26863,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (10745294064120461923549395812352,6708439785429412055952990106637,[35327, 8191, 7873, 6007, 191, 73, 11],35327,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (15274787828574219409332939374638503869519414055436182689415168,9535975641727589952737950387788308381371152668674582286704871,[16777183, 4194271, 565183, 16381, 6007, 191, 127, 73, 31, 11],16777183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (217069860773756197450195080752649532379618082816,135515697175422404440200805587336341843769867047,[565183, 524287, 131071, 16381, 6007, 191, 127, 73, 31, 11],565183,6) :=
  WindowCover.node (WindowCover.add c40 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (732554180889097367559641436832923648,457331824800727152744800644145922407,[131071, 16381, 8831, 6007, 191, 127, 73, 31, 11],131071,6) :=
  WindowCover.node (WindowCover.add c41 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (6325858602264465487250853986304,3949276625871848953309039243337,[18541, 8831, 8191, 6007, 191, 31, 11],18541,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (12051268971329413163178145087488,7523882112921165016867223622911,[35323, 8191, 6007, 191, 127, 73, 31, 11],35323,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (77769985579313655368493376891617607326034537350168576,48551442389373904519071097123355213863493126608565707,[1048573, 253951, 94207, 16381, 9343, 6007, 191, 127, 11],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (141463049502039666584530651439181330382848,88314980351298894105621301934559766396057,[253951, 94207, 16381, 9343, 6007, 191, 127, 11],253951,5) :=
  WindowCover.node (WindowCover.add c45 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (141689360711054475953714042967743373958069005241922126610432,88455973208241820502640076305136977023070559878325136302397,[2306671, 1048573, 131071, 16381, 9343, 191, 127, 31, 23, 11],2306671,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (58580397191317520235092347028455280492459065344,36571505486836663726148752892889661517543073359,[524287, 144167, 131071, 16381, 9343, 191, 127, 31, 23, 11],524287,6) :=
  WindowCover.node (WindowCover.add c47 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (27750518232585903072421999017244457997044023346331648,17324524036994028402368095484442673926638178360251929,[524287, 268927, 253951, 131071, 16381, 9343, 6007, 127, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (130387117800494128085106033792007178714316737647083219791986556928,81400061370199680495055011690533538901377192945848592513411976027,[4194271, 776221, 524287, 253951, 16381, 9343, 6007, 23, 11],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (546882166642141319450847897109680541652743835446210560440650047776882688,341415956087031916743626797036303776033127089667797404951646381814542637,[4194271, 3104887, 1048573, 253951, 16381, 9343, 6007, 23, 11],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (130387863887258937772955091398383448105593494042878134856454242304,81400547577167025388590006949075006367763811558146196311980408947,[3104887, 1048573, 253951, 131071, 16381, 9343, 6007, 23, 11],3104887,5) :=
  WindowCover.node (WindowCover.add c51 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (31086948533736993710733599011224636531516491454794352820224,19407439664771227346791614488079940209246658822438653228037,[776221, 524287, 253951, 131071, 16381, 9343, 6007, 23, 11],776221,5) :=
  WindowCover.node (WindowCover.add c50 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (41994385590481504573741497728221903046291361892241567121408,26216911461565920237544879072595880741477487444195616881381,[1048573, 388111, 253951, 131071, 16381, 9343, 6007, 23, 11],1048573,5) :=
  WindowCover.node (WindowCover.add c52 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (28865908687167344567563392634744073119548212298702429093888,18020852869349713723482828258024405349813068124718799177811,[720763, 524287, 388111, 253951, 131071, 9343, 6007, 23],720763,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (40049043358391019206790839490795979154824897329364992,25002466649022929483731584803915302741418563556562697,[524287, 388111, 253951, 131071, 16381, 9343, 6007, 23, 11],524287,5) :=
  WindowCover.node (WindowCover.add c53 (WindowCover.add c54 (WindowCover.add c55 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (99964334981822540156683529637931236263108542464,62407514084764153075842617631198726550555540021,[507901, 131071, 16381, 9343, 6007, 191, 127, 23, 11],507901,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (83003727221420778447806528793242523964796829696,51819023180551587778358143822816937458256896967,[421727, 253951, 131071, 16381, 9343, 6007, 127, 11],421727,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (109519780259643612839636633372269417070592,68372877528063019747417761759266469782681,[141311, 131071, 16381, 9343, 6007, 191, 127, 31, 11],141311,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (196818155828924753508912210697991416184832,122873382971807799307035460909111670484121,[253951, 131071, 16381, 9343, 6007, 191, 127, 23, 11],253951,5) :=
  WindowCover.node (WindowCover.add c57 (WindowCover.add c58 (WindowCover.add c56 (WindowCover.add c49 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (775021089926146490316722099837730816,483846816794609193533537812054733671,[131071, 16381, 9343, 6007, 191, 127, 31, 23, 11],131071,5) :=
  WindowCover.node (WindowCover.add c59 (WindowCover.add c60 (WindowCover.add c48 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (375400840432977206247162267108900864,234361398462202576236266718602275687,[63487, 16381, 9343, 6007, 191, 127, 23, 11],63487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (397538894027059027381697541933367296,248182323625503511001314407017965831,[67231, 16381, 9343, 6007, 127, 31, 23],67231,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (557046408384417789915144009258369024,347763861340569220462299033807938407,[94207, 16381, 9343, 6007, 191, 127, 31, 11],94207,5) :=
  WindowCover.node (WindowCover.add c46 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (5912941665085956499608780668928,3691486421821830866732822760601,[16381, 9343, 6007, 191, 127, 31, 23, 11],16381,5) :=
  WindowCover.node (WindowCover.add c61 (WindowCover.add c62 (WindowCover.add c63 (WindowCover.add c64 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (326330561521477071371501568,203740332384705264249522509,[8447, 8191, 6007, 191, 127, 73, 31, 23],8447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (341163768863362392797478912,213002352940609943007876557,[8831, 8191, 6007, 191, 127, 73, 31, 11],8831,6) :=
  WindowCover.node (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c42 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (37128662939073251377152,23183438071205418505741,[7873, 6007, 191, 73, 23, 11],7873,5) :=
  WindowCover.node (WindowCover.add c37 (WindowCover.add c38 (WindowCover.add c39 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (38628144119493024546816,24119845197668434266547,[8191, 6007, 191, 127, 73, 31, 23, 11],8191,5) :=
  WindowCover.node (WindowCover.add c66 (WindowCover.add c67 (WindowCover.add c65 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (4715349623961550848,2944676498311370317,[6007, 191, 127, 73, 31, 23, 11],6007,5) :=
  WindowCover.node (WindowCover.add c68 (WindowCover.add c69 (WindowCover.add c36 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (720027074624270631570457235671744512,449514449858963725444481719852289543,[94207, 24571, 8191, 7873, 751, 191, 73, 11],94207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (1001776799477246096098027458325905408,625413275632004356977015120986332679,[131071, 24571, 8191, 7873, 751, 191, 73, 23, 11],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (311043074860199789369229312,194194824345756505784811419,[8191, 7873, 6143, 751, 191, 73, 23, 11],8191,6) :=
  WindowCover.node (WindowCover.add c71 (WindowCover.add c72 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (120003898228551731776601106860166915557054135057006817024521107583275841519125507621257216,74917843012931768503336052035755836461965411769475596678005707260926700842191151245262677,[100646911, 33554167, 33548287, 6152191, 1048573, 94207, 9343, 191, 127, 31, 11],100646911,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (234733291019316926808975707937120107613552912172169360271887697819120016784662889880354816,146542838953462284606807976795045676992163007300019045093099924816293125555199259208985077,[196870111, 33554167, 33548287, 1048573, 94207, 9343, 6143, 191, 127, 31, 11],196870111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (1748913063641727957678578917059723456811333484503097798996891368451752527321366528,1091837838802354219028717404940387650030184487412058214494119644787786274852285867,[49217527, 33548287, 4194271, 1048573, 94207, 9343, 6143, 191, 127, 31, 11],49217527,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (172184525310830888997641038310797308028250890488992674346815552978148699306796206241349632,107493952666944452866563480417118258045680548919503070234493155329455741674338072715765191,[98435053, 33554167, 1048573, 94207, 16381, 9343, 6143, 191, 127, 31, 11],98435053,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (35540582111204807976688452371369343838527734075585935122397931656640987136,22187811365480760417467714600716290382419869888057869944293856043463493461,[33554167, 6152191, 1048573, 94207, 16381, 9343, 6143, 191, 127, 31, 11],33554167,6) :=
  WindowCover.node (WindowCover.add c77 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (26651307820947940971198128927212572137193530331797371348186116970833248256,16638280792538349033570962023796844757170528641012983089099700002772488941,[25161727, 6152191, 4194271, 1048573, 94207, 16381, 9343, 191, 127, 31, 11],25161727,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (35534354013914066502457801559227506444682339277647138210535307024191717376,22183923194726021464441263067532581432427201948038921469868237077165341421,[33548287, 6152191, 4194271, 1048573, 94207, 9343, 6143, 191, 127, 31, 11],33548287,6) :=
  WindowCover.node (WindowCover.add c76 (WindowCover.add c74 (WindowCover.add c75 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (1059200219513856161675308187387311878468503050815801337181059940352,661253529717509018104002242127372447732642860365386807078055492883,[6152191, 4194271, 1048573, 94207, 16381, 9343, 6143, 191, 127, 31, 11],6152191,6) :=
  WindowCover.node (WindowCover.add c78 (WindowCover.add c79 (WindowCover.add c80 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (172166313976198428409794133113419067296421023728746004217856,107482607369879936774395047573681058948371866277459007218413,[4194271, 1048573, 94207, 16381, 9343, 6143, 751, 191, 127, 31, 11],4194271,6) :=
  WindowCover.node (WindowCover.add c81 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (41047961118448786442508767460340928603681645760872448,25626052148246962767640681199112088596176037809063603,[1048573, 131071, 94207, 16381, 9343, 6143, 751, 191, 127, 31, 11],1048573,6) :=
  WindowCover.node (WindowCover.add c82 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (39146460925455701211844626569360797238613245952,24438977685146349150360233573735055734008064111,[524287, 131071, 94207, 16381, 9343, 6143, 751, 191, 127, 31, 11],524287,6) :=
  WindowCover.node (WindowCover.add c83 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (569655980877806741218149932237586432,355637323158834147045097879920453743,[94207, 16381, 9343, 6143, 751, 191, 127, 31, 11],94207,6) :=
  WindowCover.node (WindowCover.add c84 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (792564842960426770390469470939250688,494801231158529095368157612693895279,[131071, 16381, 9343, 6143, 751, 191, 127, 31, 23, 11],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (1863694498354326387218801942870771175135209066594304,1163500086819705017375968532476851272725095437084711,[262111, 131071, 94207, 63487, 24571, 9343, 751, 191, 127, 11],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (38713830063930372408653295210285125074944,24169126614326743812390665647722855176423,[67231, 63487, 24571, 9343, 8191, 751, 127, 23],67231,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (788254699830458519565075079192855852892438316301865100389646336,492104359810561360728523164105161590605655811835831826243764551,[786271, 524287, 253951, 131071, 94207, 67231, 9343, 8191, 751, 127],786271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (1912158291316049195237066478804292632869771333861376,1193756819410090563681137700780926178149678355525863,[253951, 131071, 94207, 67231, 24571, 9343, 8191, 751, 127],253951,6) :=
  WindowCover.node (WindowCover.add c89 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (57446328481961197767679083215261798498304,35864049505503166858315677834438972035303,[94207, 67231, 24571, 9343, 8191, 751, 127, 31],94207,6) :=
  WindowCover.node (WindowCover.add c90 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (575824459542039094607527594155835392,359493784330543109761726965949083833,[63487, 24571, 9343, 8191, 751, 191, 127, 23, 11],63487,6) :=
  WindowCover.node (WindowCover.add c88 (WindowCover.add c87 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (6046789878543295062183147208704,3775062608498669388103833896849,[16381, 9343, 6143, 751, 191, 127, 31, 23, 11],16381,6) :=
  WindowCover.node (WindowCover.add c85 (WindowCover.add c86 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (34602160804224450372373757499357384546222735788569912426577145636598120122919062858402034741074198528,21601960506908886860209341992390514283482872440505342768742599392743128621139604892363519472512402063,[8126431, 6152191, 4194271, 1075693, 1048573, 786271, 18541, 16381, 23],8126431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (19822807420700574031071054232475809087488,12375517445358535745955685887955518743663,[67231, 24571, 18541, 16381, 751, 31, 23],67231,6) :=
  WindowCover.node (WindowCover.add c94 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (647130766111225927031586816,404052510810089841389685743,[16381, 6143, 751, 191, 127, 73, 31, 23, 11],16381,6) :=
  WindowCover.node (WindowCover.add c95 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (4822088563518603264,3011344719348551333,[6143, 751, 191, 127, 73, 31, 23, 11],6143,6) :=
  WindowCover.node (WindowCover.add c96 (WindowCover.add c93 (WindowCover.add c92 (WindowCover.add c91 (WindowCover.add c73 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (826182655534178968088346624,515792172289483380655542211,[63487, 8191, 1471, 1033, 191, 127, 73],63487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (918836708385164260628496384,573637719672429836942143571,[70607, 8191, 1033, 191, 127, 73, 31],70607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (867785785183731226786136064,541766239369764533697625987,[66103, 1471, 191, 127, 73, 31],66103,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (13013209670082204008448,8124374632436300040253,[8191, 1471, 1033, 191, 127, 73, 31],8191,5) :=
  WindowCover.node (WindowCover.add c98 (WindowCover.add c99 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (93315810438358236515484612345987072,58259638005516779301222640852302833,[35311, 16381, 8263, 191, 127, 73, 31],35311,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (19519814505123306012672,12189323462805516103901,[8191, 2207, 1033, 191, 127, 73, 31],8191,6) :=
  WindowCover.node (WindowCover.add c102 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (143765060481441909058830336,89768822183147285489839693,[8191, 5701, 1033, 191, 127, 73],8191,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (18909820301838202699776,11809134673892396278889,[6143, 2851, 1033, 191, 127, 73],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (23861752838362656976777205958375029122646855909376,14896825332105302986177132721397859536255116545019,[524287, 131071, 24571, 8263, 8191, 7933, 191, 127, 73, 23],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (347234204504095497785270067955935215616,216779406770955319991985559304332413947,[24571, 8263, 8191, 7933, 191, 127, 73, 23],24571,6) :=
  WindowCover.node (WindowCover.add c106 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (14131295967120930237069431383523328,8822571599485381954010238057235457,[8263, 8191, 7933, 6143, 191, 127, 73, 23],8263,6) :=
  WindowCover.node (WindowCover.add c107 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (27032790108496329943612675900460677856231424,16876721661687486861382901650019502077276111,[66103, 24571, 9343, 8191, 3967, 191, 127, 23],66103,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (215525910139351035153481728,134592228665609728267326083,[8191, 6143, 3967, 1033, 191, 127, 73, 23],8191,6) :=
  WindowCover.node (WindowCover.add c109 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (19629215639408134324224,12258925351886126841653,[4583, 3967, 1033, 127, 73, 23],4583,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (33974301239760937549824,21219737031750522416503,[7933, 1033, 191, 127, 73, 23],7933,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (1588526571054956544,991866027644524483,[1471, 1033, 191, 127, 73, 31],1471,5) :=
  WindowCover.node (WindowCover.add c101 (WindowCover.add c100 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (4282115104582926336,2674869158168476291,[3967, 1033, 191, 127, 73, 23],3967,5) :=
  WindowCover.node (WindowCover.add c111 (WindowCover.add c112 (WindowCover.add c110 (WindowCover.add c108 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (3077770231418978304,1922372566155363223,[2851, 1033, 191, 127, 73],2851,5) :=
  WindowCover.node (WindowCover.add c105 (WindowCover.add c104 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (1079162072727552,674280100370173,[1033, 191, 127, 73, 31, 23],1033,5) :=
  WindowCover.node (WindowCover.add c113 (WindowCover.add c114 (WindowCover.add c115 (WindowCover.add c103 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (2307745301768699904,1440892188192100193,[2971, 191, 127, 73, 47, 23, 11],2971,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (6361052998684114944,3972516968522885453,[8191, 743, 191, 127, 73, 47, 23, 11],8191,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (776495727378432,484985590101683,[743, 191, 127, 73, 47, 23, 11],743,6) :=
  WindowCover.node (WindowCover.add c117 (WindowCover.add c118 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (659523911398705775746750611456,411796779406445647147907912543,[7933, 6091, 2161, 191, 73, 11],7933,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (1590563828662272,994122548754863,[1523, 191, 73, 47, 31, 23, 11],1523,6) :=
  WindowCover.node (WindowCover.add c120 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (39575031531064786944,24706884623385031793,[67231, 563, 127, 73, 31, 23],67231,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (588633857851392,367492445797103,[563, 191, 127, 73, 31, 23, 11],563,6) :=
  WindowCover.node (WindowCover.add c122 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (1732938077514498048,1081887969331312517,[2207, 751, 191, 127, 73, 31, 11],2207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(4715349623961550848,2944676498311370317,[6007, 191, 127, 73, 31, 23, 11],6007,5),
    (4822088563518603264,3011344719348551333,[6143, 751, 191, 127, 73, 31, 23, 11],6143,6),
    (1079162072727552,674280100370173,[1033, 191, 127, 73, 31, 23],1033,5),
    (776495727378432,484985590101683,[743, 191, 127, 73, 47, 23, 11],743,6),
    (1590563828662272,994122548754863,[1523, 191, 73, 47, 31, 23, 11],1523,6),
    (588633857851392,367492445797103,[563, 191, 127, 73, 31, 23, 11],563,6),
    (1732938077514498048,1081887969331312517,[2207, 751, 191, 127, 73, 31, 11],2207,6)] := (WindowCover.add c70 (WindowCover.add c97 (WindowCover.add c116 (WindowCover.add c119 (WindowCover.add c121 (WindowCover.add c123 (WindowCover.add c124 WindowCover.empty)))))))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := WindowCover.close1
