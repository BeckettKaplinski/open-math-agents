import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (1802422439909907497832616640196378624,1125262734293914409077475922989769757,[131071, 65983, 19423, 8191, 191, 127, 61, 47, 23],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (13751391906050930006657536622592,8585138850652809615227441028067,[65983, 19423, 8191, 191, 127, 61, 47, 23],65983,6) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (175766567790183371803459584,109733534077760312330686903,[16381, 1031, 607, 191, 127, 61, 47, 23],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (583014842006530909249123597106945917452288,363974668871518342306120620934859954274697,[293311, 262111, 131071, 1213, 127, 61, 47, 43, 23],293311,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (612412853384437684791189854202501946933248,382327834462340903623996609164508957291027,[308101, 262111, 131071, 4583, 61, 47, 43, 23],308101,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (2224296644207555965576255940616781824,1388627981547963810393766842806520727,[293311, 131071, 8191, 1213, 127, 61, 47, 43, 23],293311,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (1987695157397347906833418329652199424,1240917213713492989714400826886342327,[262111, 131071, 4583, 1213, 127, 61, 47, 43, 23],262111,6) :=
  WindowCover.node (WindowCover.add c3 (WindowCover.add c4 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (5450555084770418019917132464128,3402781968771963434708472316969,[94207, 8191, 4583, 1213, 127, 61, 47, 43],94207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (1078626015971757671393313458714280531755047845888,673381585407889624171717764933798290841915872797,[776221, 524287, 131071, 6143, 5503, 1213, 61, 47, 23],776221,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (2650421988657530684706946037902737408,1654652342620801687696783158746573311,[388111, 131071, 6143, 5503, 1213, 61, 47, 23],388111,6) :=
  WindowCover.node (WindowCover.add c8 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (1927059006901587538015391244075976587022168926292279296,1203053452162091009342863240151757012750422373918974423,[17149507, 1048573, 131071, 8191, 5503, 1213, 127, 47],17149507,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (112354677774901918632304275469249151193499828224,70142476356899987709358764638519904179188483871,[1048447, 524287, 131071, 22447, 5503, 1213, 191, 127, 47],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (107162851924846934356595916506349529202688,66901308656422296701081470630866323408993,[524287, 131071, 22447, 8191, 5503, 1213, 191, 127, 47],524287,5) :=
  WindowCover.node (WindowCover.add c11 (WindowCover.add c10 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (62906576341311266555464023296832807370752,39272490306602985079348298419402360003099,[262111, 131071, 26357, 5503, 1213, 127, 61, 47],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (10397797196564048346751788586778082119478411264,6491308260200364084276830618758761963647032319,[388111, 131071, 94207, 31231, 8191, 5503, 1213, 47],388111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (26790712981211733589148979126587382300672,16725391087086849082548112830501485306129,[131071, 94207, 31231, 8191, 5503, 1213, 191, 127, 47],131071,5) :=
  WindowCover.node (WindowCover.add c14 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (284378322236028082425579347046825984,177538729469008131906844638195691247,[131071, 31231, 8191, 5503, 1213, 191, 127, 47, 23],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (239998841492611046252991176660484096,149832674432758499048966118047270959,[94207, 36671, 8191, 5503, 1213, 127, 61, 47],94207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (1559424736840402101466256375808,973551456731095510405489395809,[22447, 8191, 5503, 1213, 191, 127, 47],22447,5) :=
  WindowCover.node (WindowCover.add c12 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (2169634416473602923779139305472,1354523345888931433397506986257,[31231, 8191, 5503, 1213, 191, 127, 47, 23],31231,5) :=
  WindowCover.node (WindowCover.add c16 (WindowCover.add c15 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (1831045848790062303565911687168,1143132523057044788513275003579,[26357, 8191, 5503, 1213, 127, 61, 47],26357,6) :=
  WindowCover.node (WindowCover.add c13 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (1802285966348333576284771713024,1125176880740179570831274174521,[25943, 8191, 5503, 1213, 191, 127, 61],25943,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (2547542050490521465830833651712,1590462220777208689895295657937,[36671, 8191, 5503, 1213, 127, 61, 47, 23],36671,6) :=
  WindowCover.node (WindowCover.add c17 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (69468315076639437877149696,43371116707403907444446447,[8191, 5503, 1213, 191, 127, 61, 47, 23],8191,5) :=
  WindowCover.node (WindowCover.add c18 (WindowCover.add c19 (WindowCover.add c20 (WindowCover.add c21 (WindowCover.add c22 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (52101236307479578407862272,32527013787520718279970031,[6143, 5503, 1213, 191, 127, 61, 47, 23],6143,6) :=
  WindowCover.node (WindowCover.add c9 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (88420863182356288009993342862737535397387042816,55200728320256778128650882221864555156642760381,[1048573, 131071, 15823, 8191, 6143, 1213, 191, 127, 61, 47],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (88410238249103149087714839713507528807999864832,55194095218156731346934959714647647097833562559,[1048447, 524287, 131071, 15823, 6143, 1213, 191, 127, 61, 47],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (3607942927825889226003391662319745651841413807639571487260672,2252421042449473513611793731310738637651220671189362322287327,[16777183, 7995391, 308101, 131071, 16381, 6143, 191, 47, 43, 23],16777183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (265181923464404780795348291799124882650652563858259968,165551785646769135801456484366373542085739456430482529,[9859231, 524287, 131071, 16381, 6143, 191, 61, 47, 43, 23],9859231,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (26896813409442518524297662515612258911307956224,16791551556786643481774236181947003989027080959,[524287, 308101, 131071, 16381, 6143, 191, 61, 47, 43, 23],524287,6) :=
  WindowCover.node (WindowCover.add c28 (WindowCover.add c27 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (53282410505916219704854815529036933111563982473265152,33263954327234518545651600229805248224790060518778243,[1572607, 524287, 388111, 131071, 16381, 1213, 61, 47, 43, 23],1572607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (33881558853774252518653609500293101085307961344,21152108776849218238028700260017441245517831549,[524287, 388111, 131071, 16381, 6143, 1213, 61, 47, 43, 23],524287,6) :=
  WindowCover.node (WindowCover.add c30 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (49763539566480933386772488953555492219046068224,31067178677492308519073115581972565748888051069,[770047, 388111, 131071, 16381, 6143, 1213, 61, 43, 23],770047,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (563589581471085538779661391111140851834209332409647767748608,351846231525741727545548713546255824578756998437023949498349,[16777183, 770047, 499711, 131071, 16381, 6143, 1213, 191, 127, 43, 23],16777183,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (45743056071755067442196898043298993360982800131424256,28557178729843623760795373920166666878792546925290777,[1048573, 499711, 131071, 16381, 6143, 1213, 191, 127, 47, 43, 23],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (48317223229161023338634854262033184348558065664,30164254032561596211959936104908423681879667789,[553471, 524287, 131071, 16381, 6143, 1213, 191, 127, 61, 43],553471,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (69479332667435070641272806973874978684928,43375733578183933082448556402734147081547,[417271, 131071, 16381, 6143, 191, 127, 61, 47, 23],417271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (83206292983735582594307111233269937471488,51945453199690060858682847762165794824627,[499711, 131071, 16381, 6143, 1213, 191, 127, 47, 43, 23],499711,6) :=
  WindowCover.node (WindowCover.add c34 (WindowCover.add c33 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (87298405753427496492387788834906163904512,54500152731690723112791702013128824603059,[524287, 131071, 16381, 6143, 1213, 191, 127, 61, 47, 43, 23],524287,6) :=
  WindowCover.node (WindowCover.add c35 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (51301600283513104485125851660942571470848,32027403992062827195361006818683286041857,[308101, 131071, 16381, 6143, 191, 61, 47, 43, 23],308101,6) :=
  WindowCover.node (WindowCover.add c29 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (64623944957302575146968096733652307673088,40344522707694866052426820157695005303427,[388111, 131071, 16381, 6143, 1213, 61, 47, 43, 23],388111,6) :=
  WindowCover.node (WindowCover.add c31 (WindowCover.add c32 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (166508494860510819420600488347828224,103950990071641530522007415810670157,[131071, 16381, 6143, 1213, 191, 127, 61, 47, 43, 23],131071,6) :=
  WindowCover.node (WindowCover.add c36 (WindowCover.add c37 (WindowCover.add c38 (WindowCover.add c39 (WindowCover.add c40 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (179509665565458377831745379060678656,112069546061771109963688624849095979,[94207, 24571, 8191, 1213, 191, 127, 61, 47, 43],94207,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (1227088317513759030661972230144,766073492033267527692608372161,[15823, 8191, 6143, 1213, 191, 127, 61, 47],15823,6) :=
  WindowCover.node (WindowCover.add c25 (WindowCover.add c26 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (1627225812355202192834354479104,1015895853083110189823295296281,[20983, 8191, 6143, 1213, 191, 127, 47, 23],20983,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (1270359000095449977268985659392,793089165960750513248601260467,[16381, 6143, 1213, 191, 127, 61, 47, 43, 23],16381,6) :=
  WindowCover.node (WindowCover.add c41 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (1905460954117042903275150508032,1189609541348000785118819459797,[24571, 8191, 1213, 191, 127, 61, 47, 43, 23],24571,6) :=
  WindowCover.node (WindowCover.add c42 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (1788096457165600814359080075264,1116366924639851813130498958043,[16381, 8647, 1213, 191, 127, 61, 43],16381,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (12621423524098735079424,7881358660258751125649,[8191, 1213, 191, 127, 61, 47, 43, 23],8191,5) :=
  WindowCover.node (WindowCover.add c47 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (9466067643074051309568,5910778445851484332177,[6143, 1213, 191, 127, 61, 47, 43, 23],6143,6) :=
  WindowCover.node (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c45 (WindowCover.add c46 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (10282197582647157325824,6421190438200488869339,[5503, 1471, 607, 191, 127, 61, 47],5503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (5469889993094272647168,3415377868910200058251,[2927, 1471, 607, 191, 127, 47, 43],2927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (11477801952722408177664,7167976169701181741659,[6143, 1471, 607, 191, 127, 61, 47, 43],6143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (10645427388555888427008,6648180174968962983007,[5503, 1523, 607, 191, 61, 47, 23],5503,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (45140084301499655289896683156457932371261994290905088,28180747909056253169451171896242035650837117820428011,[1048447, 770047, 524287, 131071, 19423, 2063, 1951, 191, 127, 23],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (55911053178181009229528304264182363062272,34905093073368950221886953690687567292779,[524287, 131071, 19423, 8191, 2063, 1951, 191, 127, 47, 23],524287,6) :=
  WindowCover.node (WindowCover.add c54 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (106641870838510530909592255142559744,66576308535914394638598618105517717,[131071, 19423, 8191, 2063, 1951, 191, 127, 47, 23],131071,6) :=
  WindowCover.node (WindowCover.add c55 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (41886990639291654469582848,26151511071177271862645749,[8191, 2063, 1951, 607, 191, 127, 47, 23],8191,6) :=
  WindowCover.node (WindowCover.add c56 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (267194989226670805807865271158833152,166809196954786099447914550334206379,[131071, 69151, 5503, 1951, 607, 191, 127],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (18379522694059318517260447323774913609728,11474299302598164131521945069245371198381,[388111, 69151, 15607, 8191, 607, 43],388111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (47356234009923214219762458578386944,29564478467753204963327360134717571,[69151, 15607, 8191, 607, 191, 127, 43],69151,5) :=
  WindowCover.node (WindowCover.add c59 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (75322790549548340844057442459525969208933899786180519662383096928889995264,47023648206349494918341928869866357664024758116871647171676771181768400617,[70810591, 33554167, 524287, 16381, 1951, 607, 191, 127, 43],70810591,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (1063722084819575309355660272682453625143169256178235590268516564992,664076482659910223293319623188378101010691439037299479278131871287,[33554167, 2212831, 524287, 16381, 1951, 607, 191, 127, 43],33554167,5) :=
  WindowCover.node (WindowCover.add c61 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (1063535679188574740281230792493781600036904012610690478577152950272,663960110534861186250827561937554986753855831535508738326697868607,[33548287, 4194271, 2212831, 524287, 1951, 607, 191, 127, 43],33548287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (31701637925266849392768739570072296983884960466855729823744,19791177729428068451030824969917390618300595542643018951361,[4194271, 2212831, 524287, 16381, 1951, 607, 191, 127, 43],4194271,5) :=
  WindowCover.node (WindowCover.add c62 (WindowCover.add c63 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (30200374742700672784816442215879235609675761257131431428096,18853946233101312104572156329091637634249412991715354287777,[3995647, 2212831, 524287, 131071, 16381, 607, 191, 127, 43],3995647,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (7558317134717741098519299551882256797814962994020352,4718621598229601389855549383889927622297318304573791,[2212831, 524287, 131071, 16381, 1951, 607, 191, 127, 43],2212831,5) :=
  WindowCover.node (WindowCover.add c64 (WindowCover.add c65 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (3415675991090937359238884629236316538180468736,2132391311505307630747919467817437310981868161,[524287, 131071, 69151, 16381, 1951, 607, 191, 127, 43],524287,5) :=
  WindowCover.node (WindowCover.add c66 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (6514884931737780302503365763161309315072,4067221410230098458950764500774265451903,[131071, 69151, 16381, 1951, 607, 191, 127, 43],131071,5) :=
  WindowCover.node (WindowCover.add c67 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (629295624382277613675850535430903725638307039674368,392867683711604069005281278449555722156733889030429,[524287, 155383, 131071, 69151, 8191, 1951, 191, 127, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (465845457783230837247775465025251210718030208172032,290825959051043353784680379754477072446908175113037,[388111, 155383, 131071, 69151, 8191, 1951, 43],388111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (314609403034377193214043685041170191449180478636032,196409488401070890811794458332347549891993653071037,[262111, 155383, 131071, 69151, 1951, 191, 127, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (265095623618158933065083374427538228153941187879839465472,165498305492354297621895866846192383935732274658488149611,[524287, 262111, 249727, 131071, 69151, 19423, 191, 127, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (217150671474130124958107440053797411421135538554140856655282176,135566356111365161799344118540328310549195473668526537510934477,[553207, 524287, 388111, 249727, 131071, 19423, 8191, 43],553207,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (505629775272672525530020474295689064319498420486144,315663568794103797389399063578140186454617937615253,[262111, 249727, 131071, 69151, 19423, 191, 127, 43],262111,5) :=
  WindowCover.node (WindowCover.add c72 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (785818904330421415413999656906107741747698179506176,490585733013444356872092564938415012814346155545029,[388111, 262111, 131071, 69151, 19423, 1951, 43],388111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (1929060002108535761544761301640859877912870912,1204312557634375502704575784984759077088019723,[249727, 131071, 69151, 19423, 8191, 191, 127, 43],249727,5) :=
  WindowCover.node (WindowCover.add c74 (WindowCover.add c73 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (6868092434694818952366591861546880598016,4287764615047010479836964341170265449203,[116537, 69151, 8191, 1951, 191, 127, 43],116537,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (7724644421564805554622474458774586261504,4822516418466467393211690305752918495349,[131071, 69151, 19423, 8191, 1951, 191, 127, 43],131071,5) :=
  WindowCover.node (WindowCover.add c76 (WindowCover.add c69 (WindowCover.add c70 (WindowCover.add c71 (WindowCover.add c75 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (684813657015317188508827779072,427535082178901316876507355421,[15607, 8191, 2161, 607, 191, 127, 43],15607,5) :=
  WindowCover.node (WindowCover.add c60 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (852243751529056962429233135616,532069834123201145491920443669,[19423, 8191, 2161, 1951, 191, 127, 43],19423,5) :=
  WindowCover.node (WindowCover.add c77 (WindowCover.add c78 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (43875810931273525660483584,27393802920414001209489803,[8191, 2161, 1951, 607, 191, 127, 43],8191,5) :=
  WindowCover.node (WindowCover.add c79 (WindowCover.add c80 (WindowCover.add c68 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (1055908659536850477017405818328003823997550592,659201338487595389422871027133461533604577973,[262111, 131071, 35311, 19423, 1951, 191, 127, 47, 43],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (1563495077181380907154878093955706797625966592,976087576186268924937526075638927360045195973,[388111, 131071, 35311, 19423, 8191, 1951, 47, 43],388111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (1137992634504508826576779906329512362018603008,710446370069723738308955243548916864394689341,[282487, 131071, 19423, 8191, 1951, 191, 127, 47, 43],282487,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (4028463632099447858233906949426214076416,2514970140465662980275040067503697035243,[131071, 35311, 19423, 8191, 1951, 191, 127, 47, 43],131071,6) :=
  WindowCover.node (WindowCover.add c82 (WindowCover.add c83 (WindowCover.add c84 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (870376597306270940353259372544,543395707501112877418171411003,[19423, 8191, 2207, 1951, 191, 127, 47, 43],19423,6) :=
  WindowCover.node (WindowCover.add c85 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (734066588605402107952383393792,458289918373872730524999530641,[16381, 2207, 1951, 607, 191, 127, 47, 43],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (130920205676118180920852216326454771712,81734756070692106390871372618731435409,[16381, 15607, 5503, 4583, 607, 127, 47, 23],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (175474202372179341967215536018703777792,109556318250548027396710198995607071289,[16381, 15607, 6143, 5503, 607, 191, 127, 47, 23],16381,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (11355967268271805169664,7092682044070184792899,[4583, 1951, 607, 127, 47, 43, 23],4583,6) :=
  WindowCover.node (WindowCover.add c88 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (13635088098727752105984,8516480316063326841659,[5503, 1951, 607, 191, 127, 47, 23],5503,5) :=
  WindowCover.node (WindowCover.add c89 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (5469889993094272647168,3415568245966157066971,[2207, 1951, 607, 191, 127, 47, 43],2207,6) :=
  WindowCover.node (WindowCover.add c86 (WindowCover.add c87 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (1540701113781583872,962197370316048239,[1213, 191, 127, 61, 47, 43, 23],1213,5) :=
  WindowCover.node (WindowCover.add c48 (WindowCover.add c49 (WindowCover.add c7 (WindowCover.add c5 (WindowCover.add c6 (WindowCover.add c23 (WindowCover.add c24 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (1309722857843982336,817828102881983293,[1031, 607, 191, 127, 61, 47, 23],1031,6) :=
  WindowCover.node (WindowCover.add c2 (WindowCover.add c1 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (1868131828242579456,1166852705469832613,[1471, 607, 191, 127, 61, 47, 43],1471,5) :=
  WindowCover.node (WindowCover.add c50 (WindowCover.add c51 (WindowCover.add c52 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (1934125615653322752,1208101067593851169,[1523, 607, 191, 61, 47, 43, 23],1523,6) :=
  WindowCover.node (WindowCover.add c53 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (2477305250495594496,1547606817383850053,[1951, 607, 191, 127, 47, 43, 23],1951,5) :=
  WindowCover.node (WindowCover.add c90 (WindowCover.add c91 (WindowCover.add c92 (WindowCover.add c81 (WindowCover.add c58 (WindowCover.add c57 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (1269111296360448,793237733154203,[607, 191, 127, 61, 47, 43, 23],607,5) :=
  WindowCover.node (WindowCover.add c93 (WindowCover.add c94 (WindowCover.add c95 (WindowCover.add c96 (WindowCover.add c97 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (10996649458270374111134025250372382097408,6865156637671735679720982075331557627631,[1048573, 131071, 34591, 5503, 383, 191, 127, 61, 19],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (152609458858236756099072,95274368270365743544411,[34591, 5503, 383, 191, 127, 61, 19],34591,6) :=
  WindowCover.node (WindowCover.add c99 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (137786153418722547597312,86019883653314230193851,[31231, 5503, 383, 191, 127, 47, 23, 19],31231,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (9869949010956321891368828928,6161788665473251085280894409,[131071, 11467, 8191, 383, 191, 127, 43, 23, 19],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (10187610023579504654979956736,6360240113127482959126626997,[98047, 15823, 8191, 191, 127, 61, 47, 19],98047,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (3721001905139549080431624192,2323025094236331175323126127,[34591, 16381, 383, 191, 127, 61, 43, 19],34591,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (3989492329377185369306431488,2490648771933243164384053039,[37087, 16381, 383, 191, 127, 47, 43, 23],37087,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (3359572487896577153100152832,2097377835798180420818032207,[31231, 16381, 383, 191, 127, 47, 43, 23, 19],31231,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (4418689762353214533012553728,2758604891328547185358852069,[41077, 16381, 383, 191, 127, 61, 43],41077,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (183644831243558530842624,114655859952801048384379,[27967, 8191, 383, 191, 127, 61, 47, 43],27967,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (107568278941360692658176,67156922154211534078897,[16381, 383, 191, 127, 61, 47, 43, 23, 19],16381,6) :=
  WindowCover.node (WindowCover.add c104 (WindowCover.add c105 (WindowCover.add c106 (WindowCover.add c107 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (137786153418722547597312,86023667514914878186771,[20983, 8191, 383, 191, 127, 47, 23, 19],20983,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (103904312414118642450432,64869298531596917387851,[15823, 8191, 383, 191, 127, 61, 47, 19],15823,6) :=
  WindowCover.node (WindowCover.add c103 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (6566248256706183168,4099683911495728837,[8191, 383, 191, 127, 61, 47, 43, 23, 19],8191,6) :=
  WindowCover.node (WindowCover.add c108 (WindowCover.add c109 (WindowCover.add c110 (WindowCover.add c111 (WindowCover.add c102 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (801543976648704,500510793736507,[383, 191, 127, 61, 47, 43, 23, 19],383,6) :=
  WindowCover.node (WindowCover.add c112 (WindowCover.add c100 (WindowCover.add c101 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (1182414966076947031916544,738187032318360583675979,[131071, 11743, 191, 127, 61, 47, 43, 19],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (9021110275855613952,5631963075877658549,[11743, 191, 127, 61, 47, 43, 19],11743,5) :=
  WindowCover.node (WindowCover.add c114 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (768146310955008,479601726635243,[367, 191, 127, 61, 47, 43, 19],367,5) :=
  WindowCover.node (WindowCover.add c115 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (1590563828662272,994487504003869,[761, 191, 61, 47, 43, 23, 19],761,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (1903666944540672,1190510008078219,[911, 191, 127, 61, 47, 43, 23],911,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(1269111296360448,793237733154203,[607, 191, 127, 61, 47, 43, 23],607,5),
    (801543976648704,500510793736507,[383, 191, 127, 61, 47, 43, 23, 19],383,6),
    (768146310955008,479601726635243,[367, 191, 127, 61, 47, 43, 19],367,5),
    (1590563828662272,994487504003869,[761, 191, 61, 47, 43, 23, 19],761,6),
    (1903666944540672,1190510008078219,[911, 191, 127, 61, 47, 43, 23],911,6)] := (WindowCover.add c98 (WindowCover.add c113 (WindowCover.add c116 (WindowCover.add c117 (WindowCover.add c118 WindowCover.empty)))))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := WindowCover.close1
