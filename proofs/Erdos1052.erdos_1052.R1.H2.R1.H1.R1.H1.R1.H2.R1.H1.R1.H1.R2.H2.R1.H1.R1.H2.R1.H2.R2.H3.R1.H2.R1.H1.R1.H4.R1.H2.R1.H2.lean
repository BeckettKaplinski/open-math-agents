import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (4384784606516157596119316082601742108196864,2737403149171808345286702074670403228940227,[524287, 131071, 126943, 26863, 6007, 191, 127, 11],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (686151723994554595025092608,428373447826609026969302669,[36671, 6007, 3967, 127, 73, 23, 11],36671,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (524492940854476287296667648,327445014208166606718565709,[28031, 6007, 3967, 191, 127, 23, 11],28031,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (661004802172764636045115392,412673469263740206041410253,[35327, 6007, 3967, 191, 127, 73, 11],35327,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (502639068318873108659306496,313800985219006798055040157,[26863, 6007, 3967, 191, 127, 11],26863,5) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (19840018197900607026820198933043585848300150743109730304,12386027322699050583051101500052935919255113397305039751,[6152191, 786271, 524287, 131071, 126943, 191, 127, 73, 23, 11],6152191,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (110974943360706625751978209985383432409336459891573918055530496,69281125474762807447716413491967478594107151464692477193529323,[6152191, 4194271, 1048573, 126943, 24571, 191, 127, 73, 23, 11],6152191,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (4300693179881606673793091812619139729008470523904,2684903224734352296507982703561191966031219029643,[1048573, 131071, 126943, 24571, 751, 191, 127, 73, 23, 11],1048573,6) :=
  WindowCover.node (WindowCover.add c6 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (3224869802161669698673285705817306392307026624512,2013270934322268372853037478851507685514821207161,[786271, 524287, 131071, 126943, 751, 191, 127, 73, 23, 11],786271,6) :=
  WindowCover.node (WindowCover.add c5 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (9213191352672625513720441506493366272,5751776821775285397427559555114151353,[149503, 131071, 24571, 3967, 751, 191, 127, 23, 11],149503,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (59684221215529483332909935886336,37260979188726369399053839794983,[126943, 24571, 751, 191, 127, 73, 23, 11],126943,6) :=
  WindowCover.node (WindowCover.add c7 (WindowCover.add c8 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (44293004098441844953891316170752,27652135733615442221915860548167,[94207, 24571, 3967, 751, 191, 127, 73, 11],94207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (458146540791016221126426624,286030777709167970502817981,[18541, 7933, 751, 191, 23, 11],18541,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (970523921970125716662446261445966245658624,605893427514362099899206461583966466637969,[524287, 131071, 33791, 16381, 3967, 751, 191, 127, 73, 23],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (4462385398770393501765519757427887453002136845495042048,2785846055594129217907125369805702836865850485562099219,[4194271, 1048573, 35327, 16381, 3967, 751, 191, 127, 73, 11],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (1935269633667069477015084701300293632,1208183405050859830705885136333366639,[131071, 35327, 16381, 3967, 751, 191, 127, 73, 11],131071,6) :=
  WindowCover.node (WindowCover.add c14 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (2008894021904403641901528141023674368,1254148205243017546120970188085059247,[131071, 36671, 16381, 3967, 751, 127, 73, 23, 11],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (161425263339990169278515859841407107981490503811877973900505080582406930432,100776999765007707574352435444665715741566829781637317791805379895671911029,[33554167, 6152191, 1048573, 126943, 48767, 16381, 191, 73, 23, 11],33554167,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (781979104476213279906429475989560539064192543301569265795072,488185811535634788917074188378779326370382435103144879807757,[4194271, 1048573, 126943, 48767, 16381, 751, 191, 73, 23, 11],4194271,6) :=
  WindowCover.node (WindowCover.add c17 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (186439769398888121682720976605608920705236222949195776,116393483286042983135108386744389984903307972971499667,[1048573, 131071, 126943, 48767, 16381, 751, 191, 73, 23, 11],1048573,6) :=
  WindowCover.node (WindowCover.add c18 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (2587376493684646224698254947237494784,1615304089350825645403396587397042127,[126943, 48767, 16381, 751, 191, 73, 23, 11],126943,6) :=
  WindowCover.node (WindowCover.add c19 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (143213825882645148680242500363693386260725891072,89407814831681489630920739385456292795163075143,[524287, 131071, 74167, 67231, 16381, 3967, 751, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (5658665399357934696758193747829780741204529252569795281055674461893788262465536,3532677073251971576635930380365211262590315984465930757377582795010326828174121,[8605543, 6152191, 1048573, 126943, 94207, 16381, 127, 73],8605543,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (24505770008672853803756971005261255731856581796670578757244749721921302220503510941696,15298832251069269901248918804088644864351445588566188142047895436108185007773683827927,[8605543, 6152191, 4194271, 1048573, 94207, 16381, 3967, 127, 73],8605543,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (45909855255354313180496650271739866259280045955114731110488662146733126832319828590592,28661299441963673706637248553832369495591891652335311931720766348939500792735734659343,[16121887, 6152191, 4194271, 1075693, 1048573, 94207, 16381, 73],16121887,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (2847672385228970278201700090692843558972748474317321340434114301422583188291584,1777788136212818865845992380037917986622278871718633924907224963736534116182289,[6152191, 4194271, 1075693, 1048573, 94207, 16381, 3967, 127, 73],6152191,5) :=
  WindowCover.node (WindowCover.add c23 (WindowCover.add c24 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (224148436249152562585244662858800063465289530737915481431739143672561664,139934774929826516484383994693119639971656801987409663239533915251340047,[2031103, 1075693, 1048573, 131071, 94207, 16381, 751, 127, 73],2031103,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (102592309311715755629504787467473340650235637565539131326464,64047969138363235517426935972012494740710446390182663558293,[1048573, 537847, 131071, 94207, 16381, 3967, 751, 127, 73],1048573,5) :=
  WindowCover.node (WindowCover.add c26 (WindowCover.add c25 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (76944378743542415824941977407049949964662592169882211581952,48036053205119851141699798376847161095538085631689679483271,[786431, 537847, 524287, 131071, 94207, 16381, 3967, 751, 127, 73],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (346965461361878440209808465700856910577664,216610174846947639938466242894762004419569,[131071, 94207, 67231, 16381, 3967, 751, 127, 73],131071,5) :=
  WindowCover.node (WindowCover.add c27 (WindowCover.add c28 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (1940183430507317680882520568886149164895382046554242088139829018624,1211247053478780867336148273066740120489831958012856577189562655377,[8605567, 6152191, 524287, 149503, 131071, 126943, 16381, 127, 23],8605567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (153705695779167827415911758681882803950316062306633816997888,95957720128898618993882332555241068657077771043449612661711,[4194271, 524287, 149503, 126943, 67231, 16381, 751, 127, 23],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (225456754337112632296034447567685150462512415979310382317568,140751568546126114332286097251551248219882775651256515368431,[6152191, 524287, 149503, 131071, 126943, 67231, 16381, 127, 23],6152191,5) :=
  WindowCover.node (WindowCover.add c30 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (69897791249563644785251230184888245976414814208,43636945583267590408363750111917229630609896943,[149503, 131071, 126943, 67231, 16381, 751, 127, 23],149503,5) :=
  WindowCover.node (WindowCover.add c31 (WindowCover.add c32 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (2084035453774342730761309217831780352,1301067350110373672436985856854450759,[74167, 67231, 16381, 3967, 751, 23],74167,5) :=
  WindowCover.node (WindowCover.add c21 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (2647136393446948548963992810828070912,1652617091858211503219371507768781839,[94207, 67231, 16381, 3967, 751, 127, 73],94207,5) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c22 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (3566980323642678292710651997471113216,2226885172988811265120178726747401711,[126943, 67231, 16381, 751, 127, 73, 23],126943,5) :=
  WindowCover.node (WindowCover.add c33 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (38013011454133602940317108292898176744188773897601024,23731429471087976646827007145191771789781012211275681,[388111, 149503, 131071, 126943, 94207, 16381, 751, 11],388111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (39373161492249948669740492783616,24581176716964071681506619085969,[94207, 16381, 3967, 751, 191, 127, 73, 11],94207,5) :=
  WindowCover.node (WindowCover.add c37 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (11227503081774399425355687395328,7009289650958058929594534466721,[26863, 16381, 3967, 751, 191, 127, 11],26863,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (20382030609439171797786858356736,12724640896708173317184851369489,[48767, 16381, 3967, 751, 191, 73, 23, 11],48767,6) :=
  WindowCover.node (WindowCover.add c20 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (11715655389677634182979847716864,7314052719577312655156326383377,[28031, 16381, 3967, 751, 191, 127, 23, 11],28031,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (28098849285060170568996187275264,17542402282826239060997287969777,[67231, 16381, 3967, 751, 127, 73, 23],67231,5) :=
  WindowCover.node (WindowCover.add c34 (WindowCover.add c35 (WindowCover.add c36 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (14764935559593730751152684793856,9217778189308541406610807397009,[35327, 16381, 3967, 751, 191, 127, 73, 11],35327,6) :=
  WindowCover.node (WindowCover.add c15 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (30997671551855407109134180417536,19352193930037834814847107091289,[74167, 16381, 3967, 751, 191, 23, 11],74167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (14649584500534404729659304443904,9145762258710156108447233279717,[35051, 16381, 3967, 751, 191, 73, 11],35051,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (14122981839611394631537350672384,8816993879891440616830916657297,[33791, 16381, 3967, 751, 191, 127, 73, 23],33791,6) :=
  WindowCover.node (WindowCover.add c13 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (170143240558504346649079933703932486765590802505662464,106219647702171508064348157885883631796080546738382917,[1048447, 524287, 141307, 131071, 18541, 3967, 751, 191, 11],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (2190438868725113065731516330821025792,1367494567672791167884611214990351679,[131071, 35327, 18541, 8191, 3967, 751, 191, 11],131071,6) :=
  WindowCover.node (WindowCover.add c47 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (192240693324136225144433396703348710878480842037748482179072,120015027680408768277708351336420646666094809633175783474417,[1048573, 1048447, 146683, 131071, 18541, 3967, 751, 23, 11],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (2202160325445307185384432226183151616,1374813377452711668042734638268207711,[126943, 36671, 18541, 8191, 751, 23, 11],126943,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (15121897882228158404830167472914045370428159704787399707329560576,9440533473251329369078176011952951859909051768555452769275349099,[1075693, 524287, 131071, 126943, 94207, 18541, 8191, 751],1075693,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (14057806292707924748887850515959041670240941852225074888704,8776233993575610670589262932781892101100455026253264425143,[537847, 524287, 131071, 126943, 94207, 18541, 8191, 751],537847,5) :=
  WindowCover.node (WindowCover.add c51 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (380345386555844415421277083801147636973568,237450856945770433883203026312041337016897,[126943, 94207, 67231, 18541, 8191, 751],126943,5) :=
  WindowCover.node (WindowCover.add c52 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (17347494371103062652700657188864,10830162966470870138902772411777,[36671, 18541, 8191, 3967, 751, 23, 11],36671,6) :=
  WindowCover.node (WindowCover.add c50 (WindowCover.add c49 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (31803739680355614863284538179584,19855544882844838436600373374497,[67231, 18541, 8191, 3967, 751, 23],67231,5) :=
  WindowCover.node (WindowCover.add c53 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (15985125703215387575263432802304,9979603414142433335978391169217,[33791, 18541, 8191, 3967, 751, 191, 23],33791,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (309818495825317113033129984,193421648192672996817690101,[12143, 8191, 3967, 751, 191, 127, 73],12143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (473044676349887179665702912,295333177891818334348743487,[18541, 8191, 3967, 751, 191, 23, 11],18541,5) :=
  WindowCover.node (WindowCover.add c54 (WindowCover.add c55 (WindowCover.add c56 (WindowCover.add c48 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (417938619780166744541233152,260927284776758326679616367,[16381, 3967, 751, 191, 127, 73, 23, 11],16381,5) :=
  WindowCover.node (WindowCover.add c38 (WindowCover.add c39 (WindowCover.add c40 (WindowCover.add c41 (WindowCover.add c42 (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c45 (WindowCover.add c46 (WindowCover.add c16 WindowCover.empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (18710507307879433764864,11681531668801206047539,[6007, 3967, 191, 127, 73, 23, 11],6007,5) :=
  WindowCover.node (WindowCover.add c1 (WindowCover.add c2 (WindowCover.add c3 (WindowCover.add c4 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (19134047420041817751552,11946004501655703138011,[6143, 3967, 751, 191, 127, 73, 23, 11],6143,6) :=
  WindowCover.node (WindowCover.add c10 (WindowCover.add c11 (WindowCover.add c9 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (25512063226722423668736,15928654219935188735707,[8191, 3967, 751, 191, 127, 73, 23, 11],8191,5) :=
  WindowCover.node (WindowCover.add c57 (WindowCover.add c58 (WindowCover.add c59 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (3114265530605764608,1944653182753655077,[3967, 751, 191, 127, 73, 23, 11],3967,5) :=
  WindowCover.node (WindowCover.add c60 (WindowCover.add c61 (WindowCover.add c62 (WindowCover.add c12 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (49460385641573228772182041459950214454855073792,30877879455726989540197130830298461303564468651,[12050431, 4194271, 524287, 9343, 991, 191, 127, 47, 11],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (978584405528614761034909847912448,610925706117834894745545016907851,[524287, 131071, 9343, 1471, 991, 191, 127, 47, 11],524287,5) :=
  WindowCover.node (WindowCover.add c64 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (1866501627976636430806941696,1165250532852874274482382773,[131071, 9343, 1471, 991, 191, 127, 47, 11],131071,5) :=
  WindowCover.node (WindowCover.add c65 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (232790252394570545417355927671499915264,145330504041398179942983288898184303603,[524221, 131071, 1523, 991, 191, 73, 47, 23, 11],524221,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (253288490833153684751562942971904,158127361869181062539555310410639,[149503, 131071, 8191, 1523, 991, 191, 47, 23, 11],149503,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (444068071150334296190079637389312,277231366239426081639200430540143,[262111, 131071, 1523, 991, 191, 73, 47, 23, 11],262111,6) :=
  WindowCover.node (WindowCover.add c67 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (1694192067323641405926014976,1057686881662448663502105713,[131071, 8191, 1523, 991, 191, 73, 47, 23, 11],131071,6) :=
  WindowCover.node (WindowCover.add c68 (WindowCover.add c69 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (17912725244294467682304,11185073311799252880971,[8191, 2111, 991, 191, 127, 73, 47, 23],8191,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (7574442585937352779433961848832,4728849091856363659799418002693,[67231, 8191, 6143, 2161, 991, 127, 73],67231,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (25043039333009461204444715437162943387152014467137536,15634249954618426946898690832395559556862522959431399,[2212831, 524287, 131071, 16381, 7927, 191, 127, 73, 11],2212831,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (21585826141923678674849644047678880874496,13475960049894832046513753160383380431367,[131071, 69151, 16381, 7927, 191, 127, 73, 11],131071,5) :=
  WindowCover.node (WindowCover.add c73 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (160114267938594116944782524141273088,99959530615417989759446265501686137,[67231, 16381, 7927, 2161, 127, 73],67231,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (6403910213176781599824993598912988946798477312,3997953198080267830064341125757436261516986057,[262111, 131071, 69151, 18541, 7927, 191, 11],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (2381518740162335152082081808384,1486807136818104591028636573927,[16381, 7927, 2161, 191, 127, 73, 11],16381,5) :=
  WindowCover.node (WindowCover.add c75 (WindowCover.add c74 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (171339016630667797359230976,106977320907899311653338203,[9343, 8191, 2161, 991, 191, 127, 11],9343,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (17745863559774298177536,11080957797218898575437,[7927, 2161, 191, 127, 73, 11],7927,5) :=
  WindowCover.node (WindowCover.add c77 (WindowCover.add c76 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (13752596583155056508928,8587148195826377437733,[6143, 2161, 991, 191, 127, 73, 11],6143,6) :=
  WindowCover.node (WindowCover.add c72 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (2432189351655150793615743123456,1518455969901692194539657991049,[16381, 7927, 2207, 191, 127, 73, 47, 11],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (515119307487836576290064136601728750009617767395804315648,321586601920085130929772608328582878245673758081841661191,[1048573, 131071, 70621, 16381, 9343, 991, 191, 127, 47, 11],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (491256990434472508654672094293515526810332668362752,306689760197988247770801468594540273539060950531667,[524287, 131071, 70621, 16381, 9343, 991, 191, 127, 47, 11],524287,6) :=
  WindowCover.node (WindowCover.add c82 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (18123435124875878989824,11316831956715460044419,[7927, 2207, 191, 127, 73, 47, 11],7927,6) :=
  WindowCover.node (WindowCover.add c81 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (1577839318032973824,985175445816069233,[1523, 991, 191, 73, 47, 23, 11],1523,6) :=
  WindowCover.node (WindowCover.add c70 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (2186611968297664512,1365532085435142581,[2111, 991, 191, 127, 73, 47, 23],2111,6) :=
  WindowCover.node (WindowCover.add c71 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (2286003421402103808,1427631128638256597,[2207, 991, 191, 127, 73, 47, 11],2207,6) :=
  WindowCover.node (WindowCover.add c84 (WindowCover.add c83 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (1524002280934735872,951538464081049141,[1471, 991, 191, 127, 73, 47, 11],1471,5) :=
  WindowCover.node (WindowCover.add c66 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (1035327636504576,646865033365771,[991, 191, 127, 73, 47, 23, 11],991,5) :=
  WindowCover.node (WindowCover.add c85 (WindowCover.add c86 (WindowCover.add c87 (WindowCover.add c88 (WindowCover.add c79 (WindowCover.add c80 (WindowCover.add c78 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (2886885369799898207347376948454954936985902443309240942592,1802268590741059098109545152131364957823848119149665758703,[12050431, 524287, 194911, 131071, 16381, 9343, 191, 47, 31, 11],12050431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (11155667582349053333537155095627531165612256484435325441459844804509696,6964429107822940643829214119199249104370893824350223474221775785283309,[8126431, 4194271, 1048573, 16381, 9343, 6091, 1471, 191, 47, 11],8126431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (1007946143155684333198416056417526322454487725364318417318838272,629255906448175395288496970331834101536672763213949486250903343,[3079627, 1048573, 253951, 131071, 9343, 6091, 1471, 191, 11],3079627,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (327294771691803144145466938350192400658289808173038567424,204328610720770858057971621346297490422272815251311112109,[1048573, 253951, 131071, 16381, 9343, 6091, 1471, 191, 47, 11],1048573,6) :=
  WindowCover.node (WindowCover.add c92 (WindowCover.add c91 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (595346857077364167525368003099122903812145152,371673350016940287634258159292774166523132559,[253951, 131071, 16381, 9343, 6091, 1471, 191, 47, 11],253951,6) :=
  WindowCover.node (WindowCover.add c93 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (2344328286752473567939484639219706494976,1463563246519762818946403673514867697009,[131071, 16381, 9343, 6091, 1471, 191, 47, 31, 11],131071,6) :=
  WindowCover.node (WindowCover.add c94 (WindowCover.add c90 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (9290317904578149875712,5801159385989406577391,[3967, 1523, 1471, 191, 73, 47, 11],3967,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (2341309955790864384,1462354269218403473,[1523, 1471, 191, 73, 47, 31, 11],1523,6) :=
  WindowCover.node (WindowCover.add c96 (WindowCover.add c95 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (1536292621910016,960180084844651,[1471, 191, 127, 73, 47, 31, 11],1471,5) :=
  WindowCover.node (WindowCover.add c97 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (2641473271038614482378491793090990823171542350689206272,1649059588929446561763452709844080935732549398301450921,[2096893, 524287, 131071, 63487, 9343, 4583, 751, 127, 23, 11],2096893,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (1201497434570489816310539347917657505529856,750090384013036229931431418568233209073251,[524287, 131071, 63487, 9343, 8191, 4583, 751, 127, 23, 11],524287,6) :=
  WindowCover.node (WindowCover.add c99 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (693774012979938454741608622795085907492864,433120627619641234797986115032448419246963,[262111, 131071, 73327, 9343, 751, 127, 31, 23, 11],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (438612120322002535303949305793115746706042912768,273824228301359124068572571881983859261189106903,[507901, 131071, 94207, 9343, 8191, 4583, 751, 127, 11],507901,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (863576281097539555473200156315816332099584,539129137964601613441541898681010392303203,[253951, 131071, 94207, 9343, 8191, 4583, 751, 127, 11],253951,6) :=
  WindowCover.node (WindowCover.add c102 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (25944131789955507467386708033536,16197062734583178560961547871843,[94207, 9343, 8191, 4583, 751, 127, 31, 11],94207,6) :=
  WindowCover.node (WindowCover.add c103 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (20193946330395056168993424408576,12607152537908868070733888360723,[73327, 9343, 8191, 751, 127, 31, 23, 11],73327,6) :=
  WindowCover.node (WindowCover.add c101 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (482820220028297468996222976,301444352440605851064452183,[16381, 4583, 751, 127, 73, 31, 23, 11],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (3597730139187707904,2246621007451474973,[4583, 751, 127, 73, 31, 23, 11],4583,6) :=
  WindowCover.node (WindowCover.add c106 (WindowCover.add c104 (WindowCover.add c105 (WindowCover.add c100 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (33611225840950998889709301826716696576,20983355145597223911443188805161574611,[524287, 253951, 9343, 8191, 4201, 751, 127, 23],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (65751727557664339586938161856512,41048625380601178966457520493783,[260461, 9343, 8191, 751, 127, 23],260461,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (11889608858270167939854989524992,7422744094699976194410546835063,[26863, 16381, 4201, 751, 127, 31],26863,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (442585201692606013246537728,276318508532180925228401401,[16381, 4201, 751, 127, 73, 31, 23],16381,5) :=
  WindowCover.node (WindowCover.add c110 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (252442688598199889377099776,157599891655953017789448403,[9343, 8191, 4201, 751, 127, 31, 23],9343,5) :=
  WindowCover.node (WindowCover.add c109 (WindowCover.add c108 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (19813899119886436663296,12370585969406066701717,[6007, 4201, 127, 73, 31, 23],6007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (20262416143905170915328,12650659165983264149933,[6143, 4201, 751, 127, 73, 31, 23],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (3297919294255398912,2059361739538216531,[4201, 751, 127, 73, 31, 23],4201,5) :=
  WindowCover.node (WindowCover.add c113 (WindowCover.add c114 (WindowCover.add c111 (WindowCover.add c112 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (72995968271941891870583783505576350055622628081664,45571027878196320786283263927938344364132262841139,[4194271, 1048447, 524287, 9343, 3967, 761, 191, 47, 23, 11],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (17405819354276383413677939842339390416224256,10866370938293853766460033325766143276788231,[1048573, 131071, 9343, 8191, 3967, 761, 191, 47, 23, 11],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (30663923435520039898970037682176,19143392812244573884279220215373,[126943, 9343, 8191, 761, 191, 47, 23, 11],126943,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (241554728348878559829295104,150803059737398469267933011,[9343, 8191, 3967, 761, 191, 47, 23, 11],9343,6) :=
  WindowCover.node (WindowCover.add c118 (WindowCover.add c117 (WindowCover.add c116 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (3155678636065947648,1970547366279003347,[3967, 761, 191, 73, 47, 23, 11],3967,6) :=
  WindowCover.node (WindowCover.add c119 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (3341774604019433472,2086783333939524341,[4201, 761, 73, 47, 31, 23],4201,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (795281914331136,496734904532141,[761, 191, 73, 47, 31, 23, 11],761,6) :=
  WindowCover.node (WindowCover.add c120 (WindowCover.add c121 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (2238378350122893312,1397581604242669681,[2851, 751, 191, 127, 73, 11],2851,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (6179870662295814144,3859403707542103963,[7873, 751, 191, 73, 23, 11],7873,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(3114265530605764608,1944653182753655077,[3967, 751, 191, 127, 73, 23, 11],3967,5),
    (1035327636504576,646865033365771,[991, 191, 127, 73, 47, 23, 11],991,5),
    (1536292621910016,960180084844651,[1471, 191, 127, 73, 47, 31, 11],1471,5),
    (3597730139187707904,2246621007451474973,[4583, 751, 127, 73, 31, 23, 11],4583,6),
    (3297919294255398912,2059361739538216531,[4201, 751, 127, 73, 31, 23],4201,5),
    (795281914331136,496734904532141,[761, 191, 73, 47, 31, 23, 11],761,6),
    (2238378350122893312,1397581604242669681,[2851, 751, 191, 127, 73, 11],2851,5),
    (6179870662295814144,3859403707542103963,[7873, 751, 191, 73, 23, 11],7873,5)] := (WindowCover.add c63 (WindowCover.add c89 (WindowCover.add c98 (WindowCover.add c107 (WindowCover.add c115 (WindowCover.add c122 (WindowCover.add c123 (WindowCover.add c124 WindowCover.empty))))))))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := WindowCover.close2
