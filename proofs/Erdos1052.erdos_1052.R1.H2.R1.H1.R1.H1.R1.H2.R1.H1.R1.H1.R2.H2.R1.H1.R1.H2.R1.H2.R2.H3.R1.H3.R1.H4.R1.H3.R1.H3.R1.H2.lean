import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (84158061871232709358603802247168,52539470669182783899542038059463,[524287, 16381, 761, 751, 191, 61, 43, 23, 19],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (279629135281010004694401024,174575988028962653234259973,[28537, 8191, 761, 191, 61, 43, 23],28537,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (205611387439088721652088832,128364157297954352343080107,[20983, 8191, 761, 751, 191, 23, 19],20983,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (9798483961069801832448,6117531206117063925229,[8191, 761, 751, 191, 61, 43, 23, 19],8191,6) :=
  WindowCover.node (WindowCover.add c1 (WindowCover.add c2 (WindowCover.add c0 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (5216595684121468993536,3257107997531142814567,[3643, 751, 191, 127, 61, 43, 23],3643,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (426017169554872511042086870540307499319296,265960532515869439861777948107075851550923,[3995647, 524287, 8191, 5503, 1471, 751, 191, 127, 19],3995647,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (106620295269971857141091224887754752,66562569845601836163649578680768309,[524287, 8191, 5503, 1951, 1471, 751, 191, 127, 19],524287,5) :=
  WindowCover.node (WindowCover.add c5 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (213214560194418818809247613050683392,133109015991073035036668675399381429,[1048447, 5503, 1951, 1471, 751, 191, 127, 19],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (203362074413245882303411912704,126958268745175516775448520907,[8191, 5503, 1951, 1471, 751, 191, 127, 19],8191,5) :=
  WindowCover.node (WindowCover.add c6 (WindowCover.add c7 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (9671050841013813884248181597946912551108360508813506248704,6037590353177394391113728510693838654299279569087145078389,[4194271, 1048447, 524287, 144167, 1951, 1471, 191, 127, 43, 19],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (9672213085022069649483477264380861884772442707858294833152,6038315937193086506874735342505410840275720637854288272351,[4194271, 1048573, 144167, 8191, 1951, 1471, 191, 127, 43, 19],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (2305775791606699299484673764111367253031839734956032,1439485038801115710242311121692861203841926181948459,[1048447, 524287, 144167, 131071, 1951, 1471, 191, 127, 43, 19],1048447,6) :=
  WindowCover.node (WindowCover.add c9 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (2199227612248484712150410668064956252510224384,1372968818453499042147396217160105569324845397,[524287, 144167, 131071, 8191, 1951, 1471, 191, 127, 43, 19],524287,6) :=
  WindowCover.node (WindowCover.add c11 (WindowCover.add c10 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (50461479800251074122140644901343159605594640904288717909648211968,31502857840485413766892650484505824813115186378964780106402411241,[12050431, 4194271, 524221, 249727, 6007, 191, 127, 43, 19],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (684719624206174022365821809984571415596149292907812394423855424381070574856232624979968,427467094681675619557170937027919726767773120925421063196889267131048966933888542694767,[33554167, 24100861, 16777183, 262111, 249727, 6007, 191, 127, 43, 19],33554167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (28410586484673204732918756598190198159557500180193239329939959175778466963390464,17736590185789446259084724692114515193783870249507727678147650705551513986736347,[33554167, 16777183, 12050431, 262111, 249727, 6007, 191, 127, 43, 19],33554167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (846708119380972424436772105277359228801545613653518076500658850363342848,528595753421309676949653516718639303243137290504268148815843072651796541,[16777183, 12050431, 4194271, 262111, 249727, 6007, 191, 127, 43, 19],16777183,5) :=
  WindowCover.node (WindowCover.add c15 (WindowCover.add c14 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (50467832943894066157751628954975950004574403764870080491497193472,31506824084908037120990664327774174200945253473379181047011472227,[12050431, 4194271, 524287, 262111, 249727, 6007, 191, 127, 43, 19],12050431,5) :=
  WindowCover.node (WindowCover.add c16 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (25036776499509946882947097176882600197581833117728516493828685824,15630337193368800481791107141017021306554218719239787981187088131,[5978143, 4194271, 524287, 262111, 249727, 6007, 191, 43, 19],5978143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (41713908522845211510892606526195297131477283031689382038159228928,26041790942291647059687929143678753236064032042908703141864507989,[9960217, 4194271, 524287, 249727, 6007, 1471, 191, 127, 43],9960217,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (33908075259178825699739375704124466409323427529522085330224676864,21168646574138301635000254996862539758085975028823297190195594211,[8096383, 4194271, 524287, 262111, 249727, 6007, 191, 127, 19],8096383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (46839706952176324827920062155527475012743171135274559749161484288,29241802383024330870976644375308733072161089914000908348072303459,[11184127, 4194271, 524287, 262111, 249727, 6007, 1471, 191, 19],11184127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (35406392656763206169136424936461713395459404952648486109602381824,22104038958412083988544756439998016701784517751704838589949580131,[8454143, 4194271, 524287, 262111, 249727, 6007, 1471, 191, 127, 19],8454143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (4188051759795338968574041906130498060532137251583186436096,2614580680550599154585480330767768737976695893564236917917,[4194271, 524287, 262111, 249727, 6007, 1471, 191, 127, 43, 19],4194271,5) :=
  WindowCover.node (WindowCover.add c17 (WindowCover.add c18 (WindowCover.add c19 (WindowCover.add c20 (WindowCover.add c21 (WindowCover.add c22 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (3141056793151925600175828428160272538350702066848493469696,1960946575221846972492190364328655979119324855975873977067,[3145721, 262111, 249727, 131071, 6007, 1471, 191, 127, 43, 19],3145721,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (998391269535847505684235930752741821416024406228992,623291042330911796021367629550317175271657003178441,[524221, 249727, 131071, 6007, 1471, 191, 127, 43, 19],524221,5) :=
  WindowCover.node (WindowCover.add c13 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (973172523376921102938519164971177197371678063235151776700822976679120004448256,607546834454024377397658921368426947964065269259172630592983812318942026677561,[16777183, 12050431, 4194271, 776221, 249727, 8191, 6007, 43, 19],16777183,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (4813579562804858376339744250022011294815128201543046591846285312,3005094546469218125251010959737659369525966902971509495841413657,[4194271, 776221, 524287, 249727, 8191, 6007, 1471, 43, 19],4194271,5) :=
  WindowCover.node (WindowCover.add c26 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (457458871509667551557957255837976210001755415287296379047638442286470488129536,285589321906902845057448790924487759010586367563033780185157134334565020312769,[33554167, 2096893, 524287, 388111, 249727, 6007, 1471, 43, 19],33554167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (4813028688138135204351698868787792206157666009883387737493471232,3004751391804001799298749131888747498342491191592361862690414603,[3104887, 1048447, 524287, 249727, 131071, 6007, 1471, 43, 19],3104887,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (1550145669711157118824156899955100540231295302723765796864,967749032993471839490052015383731355873012831575629600269,[1048447, 524287, 388111, 249727, 131071, 6007, 1471, 43, 19],1048447,5) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c28 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (1550331962550080561662496849832819170690859480640212959232,967865334893479352937823573272626407459635712481177071271,[1048573, 388111, 249727, 131071, 8191, 6007, 1471, 43, 19],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (1478514594630498716983729188243098885429983463866368,923030952440582918821888007103584020816515123392627,[524287, 388111, 249727, 131071, 8191, 6007, 1471, 43, 19],524287,5) :=
  WindowCover.node (WindowCover.add c30 (WindowCover.add c31 (WindowCover.add c27 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (2662874453156500307028287124375005322449813149581312,1662424144053207830586949275288396761851351254814499,[699007, 524287, 249727, 131071, 8191, 6007, 1471, 191, 19],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (2196834852606358360783591021258101580107493259870208,1371476671299868832318426890617454544880924768228547,[576671, 524287, 249727, 131071, 8191, 1471, 191, 127, 43, 19],576671,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (1904519973476594850434044986194287575523393536,1188985260664704000834319169873616614503533821,[262111, 249727, 131071, 6007, 1471, 191, 127, 43, 19],262111,5) :=
  WindowCover.node (WindowCover.add c25 (WindowCover.add c23 (WindowCover.add c24 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (3809504974415886952693369924771970166936305664,2378265373670375018543375495936945927367467357,[524287, 249727, 131071, 8191, 6007, 1471, 191, 127, 43, 19],524287,5) :=
  WindowCover.node (WindowCover.add c33 (WindowCover.add c34 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (2820042790661809381453951241003225108013121536,1760545183154613634940191168393616513124519821,[388111, 249727, 131071, 8191, 6007, 1471, 43, 19],388111,5) :=
  WindowCover.node (WindowCover.add c32 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (14982723637214407440949628371396515357758083765990151506693718016,9353641146047111689564843495778087463192115103313306771239679713,[12050431, 1048573, 296551, 262111, 131071, 6007, 191, 127, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (1243334980622637216736265419480107879763819568127528665088,776208016630036858396587100974072003166701265980719425823,[1048573, 296551, 262111, 131071, 6007, 1471, 191, 127, 43],1048573,5) :=
  WindowCover.node (WindowCover.add c38 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (4813028688138135204351698868787792206157666009883387737493471232,3004751170937247231460861077041432174449100364935238698854786457,[3995647, 776221, 524287, 262111, 131071, 6007, 1471, 43, 19],3995647,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (21190777723125394144651447184182550815808650053331678532319708822110208,13229303180101243743699408355725131396706613291454747340394198733776031,[4194271, 3104887, 1048573, 262111, 6007, 1951, 1471, 43, 19],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (1204567741737544249231088141094458822738556051454829789184,752006163441677213092363033331380918897265039913495536231,[776221, 524287, 262111, 131071, 6007, 1951, 1471, 43, 19],776221,5) :=
  WindowCover.node (WindowCover.add c40 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (1627212853055831609505063005763790598043161200144026697728,1015861924398502231147957067574036368857402588563326365703,[1048573, 388111, 262111, 131071, 6007, 1951, 1471, 43, 19],1048573,5) :=
  WindowCover.node (WindowCover.add c41 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (1551834065174066503179616322513995767626472905244672,968804198084923253934592124319466902979003453801811,[524287, 388111, 262111, 131071, 6007, 1951, 1471, 43, 19],524287,5) :=
  WindowCover.node (WindowCover.add c42 (WindowCover.add c43 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (414112942442140964308103493994368692883953598881092083928271091172646471073792,258528683401644799776374955454600255899138921878888344672666194231185107791803,[22368223, 12050431, 1048573, 524221, 131071, 6007, 1951, 191, 19],22368223,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (1648407682445561046856855750383577698095834406108920807424,1029094125744857357641631588637836065154482905611161696951,[786431, 524287, 524221, 131071, 6007, 1951, 1471, 191, 127, 43, 19],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (1465161841444532694805548380996861622607641876914195398656,914694356599034762099922271475778389198085569366595803447,[699007, 524287, 524221, 131071, 6007, 1951, 1471, 191, 19],699007,5) :=
  WindowCover.node (WindowCover.add c45 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (1570333685767231251180530062987480512199693811678957273088,980352789256666471400581206069521594139385358250739039543,[749183, 524287, 524221, 131071, 6007, 1471, 191, 127, 43, 19],749183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (1913835795293774606942886529119149509854857058435358261248,1194800013904559578068948278000776306068997312219437093023,[913063, 524287, 524221, 131071, 1951, 1471, 191, 127, 43],913063,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (1635529497426455101178286564833705997329460699811194863616,1021054317664331025890530494605949142100446196768205382327,[780287, 524287, 524221, 131071, 6007, 1951, 1471, 191, 43, 19],780287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (3997914809456078235857556744749254474532388864,2495889680855140998055346957078398312043379383,[524221, 131071, 6007, 1951, 1471, 191, 127, 43, 19],524221,5) :=
  WindowCover.node (WindowCover.add c46 (WindowCover.add c47 (WindowCover.add c48 (WindowCover.add c49 (WindowCover.add c50 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (3190144168796264465001772944583768219790082048,1991599232329013993925359339261046865964319869,[418303, 262111, 131071, 6007, 1951, 1471, 191, 127],418303,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (2959888582561619764670593876865378890278764544,1847850887176152095960022133525086265688455853,[388111, 262111, 131071, 6007, 1951, 1471, 43, 19],388111,5) :=
  WindowCover.node (WindowCover.add c44 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (2261617468503456384890428421105716495934029824,1411920889753124957058780925351247084406721973,[296551, 262111, 131071, 6007, 1471, 191, 127, 43],296551,5) :=
  WindowCover.node (WindowCover.add c39 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (11292457356250838438036388554760479834112,7049879200705625082350691628833151854323,[388111, 131071, 8191, 6007, 1951, 1471, 43, 19],388111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (5719783044382072245905680338791467843584,3570850614675476591912483831870025562219,[196583, 131071, 6007, 1951, 1471, 191, 127, 43, 19],196583,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (7626377392509429661207573785055290458112,4761140207765696143526007079224980136323,[262111, 131071, 6007, 1951, 1471, 191, 127, 43, 19],262111,5) :=
  WindowCover.node (WindowCover.add c51 (WindowCover.add c52 (WindowCover.add c53 (WindowCover.add c54 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (7266054104644559769999255990547123273728,4536189861031028842110095226349205544611,[249727, 131071, 8191, 6007, 1471, 191, 127, 43, 19],249727,5) :=
  WindowCover.node (WindowCover.add c35 (WindowCover.add c36 (WindowCover.add c37 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (8628439249265414726874116488774708887552,5386728865835943386804754189451213739243,[296551, 131071, 8191, 6007, 1471, 191, 127, 43],296551,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (5675790084817175340583734561555005571072,3543385746760197444646587617274727501603,[195071, 131071, 8191, 6007, 1951, 1471, 191, 43, 19],195071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (4194693779465646194744893394594109063168,2618735193612466153361415059233026127531,[144167, 131071, 8191, 1951, 1471, 191, 127, 43, 19],144167,6) :=
  WindowCover.node (WindowCover.add c12 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (32002973781323594625434062153580544,19979516396551992075756002923858261,[144167, 8191, 1951, 1471, 191, 127, 43, 19],144167,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (29095872728106418863720752140517376,18164595182062928085910194838160093,[131071, 8191, 6007, 1951, 1471, 191, 127, 43, 19],131071,5) :=
  WindowCover.node (WindowCover.add c55 (WindowCover.add c56 (WindowCover.add c57 (WindowCover.add c58 (WindowCover.add c59 (WindowCover.add c60 (WindowCover.add c61 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (55435593449741819534296081470849024,34608646161477587277964578177851741,[249727, 8191, 6007, 1471, 191, 127, 43, 19],249727,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (31751825482647645090068320472627143034721964782397455577358663283364602052608,19822509523085457662360007862849031112985031397964870719398465485212426013489,[16777183, 6152191, 776221, 262111, 249727, 131071, 6143, 1471, 43, 19],16777183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (1290257350424789088883724658393926655154534825924193861145920633044992,805501347121909642807718143486146307947520663740298550745522647766223,[4194271, 776221, 524287, 262111, 249727, 6143, 1471, 751, 43, 19],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (1742968262899431855947348438914064853227570463808853206630606426865664,1088126917534648199272909953311877535603205253323674665141609051205999,[4194271, 1048573, 388111, 262111, 249727, 6143, 1471, 751, 43, 19],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (307623671145979347282132550867928130353619132455928909986267136,192047997642953839369873368574931450053542239817193154840381713,[776221, 524287, 262111, 249727, 131071, 6143, 1471, 751, 43, 19],776221,6) :=
  WindowCover.node (WindowCover.add c66 (WindowCover.add c65 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (396308879606580781377147969096377235318786548765596581888,247414071048005451243748067335116481071166896820870802053,[524287, 388111, 262111, 249727, 131071, 6143, 1471, 751, 43, 19],524287,6) :=
  WindowCover.node (WindowCover.add c68 (WindowCover.add c67 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (561294853528948492604121865976512388806146638022886074007683072,350414064334089837089851990461120019047698472946645769254469059,[1048573, 524221, 249727, 131071, 6143, 1471, 751, 191, 127, 43, 19],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (1020991338220413960539937676189221995802272628473856,637402509245678568829575719714932313583117857587009,[524221, 249727, 131071, 6143, 1471, 751, 191, 127, 43, 19],524221,6) :=
  WindowCover.node (WindowCover.add c70 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (1947631610692443202574362915309204870841499648,1215904187824750570521928193862764585133212629,[262111, 249727, 131071, 6143, 1471, 751, 191, 127, 43, 19],262111,6) :=
  WindowCover.node (WindowCover.add c71 (WindowCover.add c69 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (3026890055136250305282311714291093192721825792,1889686698838538759028203090768204583007188997,[388111, 262111, 131071, 6143, 1951, 1471, 751, 43, 19],388111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (5675790084817175340583734561555005571072,3543398392729408596164026484668570216021,[190753, 131071, 8191, 6143, 1951, 1471, 191, 43, 19],190753,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (7799011767572892116920661340775583318016,4868933626819489164255079322070759610027,[262111, 131071, 6143, 1951, 1471, 751, 191, 127, 43, 19],262111,6) :=
  WindowCover.node (WindowCover.add c73 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (374851701596623486707674666683037636597121024,234018709936692357752550023256644049775107283,[524287, 131071, 16381, 9011, 1951, 1471, 191, 127, 43, 19],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (5454810184843132253556900347510784,3405452905730682025119186776890579,[16381, 9011, 1951, 1471, 191, 127, 43, 19],16381,6) :=
  WindowCover.node (WindowCover.add c76 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (576685184855003948217960235008,360065000964193038399859179683,[15607, 8191, 1471, 751, 191, 127, 43, 19],15607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (362238695048594227852952469504,226162440216055895138964537607,[9803, 8191, 1951, 1471, 751, 191, 127],9803,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (24824471974273178992115712,15499727596773961271572277,[5503, 1951, 1471, 751, 191, 127, 19],5503,5) :=
  WindowCover.node (WindowCover.add c8 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (27711038482909595153989632,17302349014534334743098037,[6143, 1951, 1471, 751, 191, 127, 43, 19],6143,6) :=
  WindowCover.node (WindowCover.add c74 (WindowCover.add c75 (WindowCover.add c72 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (27097643099824356719591424,16919291963260255380398813,[6007, 1951, 1471, 191, 127, 43, 19],6007,5) :=
  WindowCover.node (WindowCover.add c62 (WindowCover.add c63 (WindowCover.add c64 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (251853487010231405131718916677665912088690688,157231232883993301517788047149821146395269069,[262111, 131071, 31231, 6007, 2063, 1471, 191, 127, 19],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (4769045589319898628096,2978286763870811820667,[2063, 1471, 751, 191, 127, 61, 19],2063,6) :=
  WindowCover.node (WindowCover.add c83 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (4510260169744400252928,2816595965250583549259,[1951, 1471, 751, 191, 127, 43, 19],1951,5) :=
  WindowCover.node (WindowCover.add c80 (WindowCover.add c81 (WindowCover.add c82 (WindowCover.add c78 (WindowCover.add c79 (WindowCover.add c77 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (4669590012697327435776,2916162919834560669967,[1951, 1523, 751, 191, 43, 23, 19],1951,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (29479060469449400053137408,18407902183252284392547089,[5503, 1951, 1747, 751, 191, 127],5503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (32906858198455144245362688,20548744886737921683339409,[6143, 1951, 1747, 751, 191, 127, 43],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (84611084094985090960189115849073590112347579826044928,52822574019823699616728830291224548712001637264077553,[141241, 131071, 8191, 6007, 5503, 1951, 191, 127, 19],141241,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (6765390254616600379392,4225851322439182796203,[2207, 1951, 751, 191, 127, 43, 19],2207,6) :=
  WindowCover.node (WindowCover.add c89 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (2743818622731288576,1714539581853566513,[1747, 751, 191, 127, 61, 43],1747,5) :=
  WindowCover.node (WindowCover.add c87 (WindowCover.add c88 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (2863115084589170688,1789127451470550517,[1823, 751, 191, 127, 61, 43, 23],1823,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (2310584103352664064,1443667844823466709,[1471, 751, 191, 127, 61, 43, 19],1471,5) :=
  WindowCover.node (WindowCover.add c84 (WindowCover.add c85 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (1196103999154028544,746860115506905619,[761, 751, 191, 61, 43, 23, 19],761,6) :=
  WindowCover.node (WindowCover.add c3 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (1431557542294585344,894073016066742469,[911, 751, 191, 127, 61, 43, 23],911,6) :=
  WindowCover.node (WindowCover.add c4 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (1569690287603712,981419337065579,[751, 191, 127, 61, 43, 23, 19],751,5) :=
  WindowCover.node (WindowCover.add c91 (WindowCover.add c92 (WindowCover.add c93 (WindowCover.add c94 (WindowCover.add c95 (WindowCover.add c90 (WindowCover.add c86 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (7809497577353616350091907624178024448,4875468970063961561458339647645613433,[262111, 131071, 15583, 1747, 191, 127, 47, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (227314041739683053155909632,141913769697932637685461593,[15583, 8191, 1747, 191, 127, 47, 43],15583,5) :=
  WindowCover.node (WindowCover.add c97 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (237197260945756229380079616,148087465460407097023810237,[15583, 8191, 1823, 191, 127, 47, 43, 23],15583,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (6823698897278198857029838392816304128,4260009255539953070267431519181330963,[524287, 131071, 8191, 5503, 2161, 487, 191, 127, 19],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (263338506714453435385399205584625555472384,164401648545986567941607564521705786387309,[262111, 131071, 69151, 6143, 487, 191, 127, 43, 19],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (13530780509233200758784,8448486552006235403629,[6143, 2161, 487, 191, 127, 43, 19],6143,6) :=
  WindowCover.node (WindowCover.add c101 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (12121324206188075679744,7568292608772637705709,[5503, 2161, 487, 191, 127, 19],5503,5) :=
  WindowCover.node (WindowCover.add c100 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (20026535645006385905664,12506419669563669248999,[5503, 3571, 487, 191, 127, 23],5503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (1780563148793708544,1111825268126081081,[1747, 487, 191, 127, 47, 43],1747,5) :=
  WindowCover.node (WindowCover.add c98 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (2202275473508007936,1375303036302496403,[2161, 487, 191, 127, 43, 19],2161,5) :=
  WindowCover.node (WindowCover.add c102 (WindowCover.add c103 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (2102449850749550592,1312933902772813549,[2063, 487, 191, 127, 47, 23, 19],2063,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (1499421598984175616,936173422675137533,[1471, 487, 191, 127, 47, 43, 19],1471,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (1857978937871695872,1160193167598080029,[1823, 487, 191, 127, 47, 43, 23],1823,6) :=
  WindowCover.node (WindowCover.add c99 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (5606532935332134912,3502217773610660669,[5503, 487, 191, 127, 47, 23, 19],5503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (1018628803657728,636419729894723,[487, 191, 127, 47, 43, 23, 19],487,5) :=
  WindowCover.node (WindowCover.add c105 (WindowCover.add c106 (WindowCover.add c107 (WindowCover.add c108 (WindowCover.add c109 (WindowCover.add c110 (WindowCover.add c104 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (49489560718856819476042740948657338467782174820876796609691648,30896090517146392393969554274207149643294684342019677486034371,[16777183, 7995391, 4194271, 16381, 5503, 1471, 563, 191, 127, 19],16777183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (74589286698195062960306221245363673039044650780235417841041408,46565728548688477954668499624607268923208034019885772213980611,[16777183, 12050431, 4194271, 16381, 5503, 563, 191, 127, 61, 19],16777183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (2949813313059975945667803425691542661020000425630236672,1841554122473742605893346593060774841836957035160174237,[7995391, 4194271, 524287, 16381, 5503, 1471, 563, 191, 127, 19],7995391,6) :=
  WindowCover.node (WindowCover.add c112 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (3403165768960587002891338788246595324086598851700457472,2124579893908277191396637713351587401929296835027975837,[9224191, 4194271, 524287, 16381, 5503, 1471, 191, 127, 61, 19],9224191,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (2205571504010011871805448068397064410315435368832303104,1376927518164846102363607818789615128929118268392821501,[5978143, 4194271, 524287, 16381, 5503, 563, 191, 61, 19],5978143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (368939173096200404641548960412640513563312521216,230326962430448067629631445549163867262646321507,[4194271, 524287, 16381, 5503, 1471, 563, 191, 127, 61, 19],4194271,6) :=
  WindowCover.node (WindowCover.add c114 (WindowCover.add c115 (WindowCover.add c116 (WindowCover.add c113 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (703295664434728111497729147201598432581387288576,439064171693660854506861047619663784680807948547,[7995391, 524287, 131071, 16381, 5503, 1471, 563, 191, 127, 19],7995391,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (87962624526068029121990409876288546275328,54914659169721762763930000123779285425917,[524287, 131071, 16381, 5503, 1471, 563, 191, 127, 61, 19],524287,6) :=
  WindowCover.node (WindowCover.add c117 (WindowCover.add c118 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (1280024655368004883668478722048,799121086033375242706034401021,[16381, 5503, 1471, 563, 191, 127, 61, 19],16381,6) :=
  WindowCover.node (WindowCover.add c119 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (275441182511934364675115039106023817216,171958401280542625683595405910833543591,[18013, 16381, 5503, 1951, 191, 127, 23, 19],18013,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (103615187370879355793178624,64701861649714105140191521,[8191, 5503, 1951, 563, 191, 127, 23, 19],8191,6) :=
  WindowCover.node (WindowCover.add c121 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (1732938077514498048,1082270301778444417,[1471, 563, 191, 127, 61, 43, 19],1471,6) :=
  WindowCover.node (WindowCover.add c120 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (2057863967048466432,1285333934199145069,[1747, 563, 191, 127, 61, 43],1747,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : WindowCover.Covers (1177267715702784,735737798625727,[563, 191, 127, 61, 43, 23, 19],563,6) :=
  WindowCover.node (WindowCover.add c123 (WindowCover.add c124 (WindowCover.add c122 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(1569690287603712,981419337065579,[751, 191, 127, 61, 43, 23, 19],751,5),
    (1018628803657728,636419729894723,[487, 191, 127, 47, 43, 23, 19],487,5),
    (1177267715702784,735737798625727,[563, 191, 127, 61, 43, 23, 19],563,6)] := (WindowCover.add c96 (WindowCover.add c111 (WindowCover.add c125 WindowCover.empty)))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := WindowCover.close2
