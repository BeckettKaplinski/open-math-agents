import OMAReductions.R_oeis_a116943_R1_H2_R1_H2_R1
open Bool (and_eq_true)
open List (count_pos_iff mem_cons)

/-!
For each exponent in the interval, a qualifying digit already occurs among
the low 32 base-five digits. The checker updates the residue modulo 5^32
by doubling, with a fresh starting residue every 500 steps.
-/

namespace A116943Certificate

open OMA.S_oeis_a116943

private def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n => ((n % 5 == 3) || (n % 5 == 4)) || scan k (n / 5)

private theorem scan_sound {k n : ℕ} (h : scan k n = true) :
    3 ∈ Nat.digits 5 n ∨ 4 ∈ Nat.digits 5 n := by
  induction k generalizing n with
  | zero => simp [scan] at h
  | succ k ih =>
    simp only [scan, Bool.or_eq_true, beq_iff_eq] at h
    by_cases hz : n = 0
    · subst n
      simp at h
      simpa using ih h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hz]
    rcases h with (h | h) | h
    exacts [Or.inl (mem_cons.2 (Or.inl h.symm)), Or.inr (mem_cons.2 (Or.inl h.symm)), (ih h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)]

private theorem scan_shift (k r t : ℕ) : scan k (r + 5 ^ k * t) = scan k r := by
  induction k generalizing r t with
  | zero => rfl
  | succ k ih =>
    simp only [scan, pow_succ', mul_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 5), ih]

private def qualifies (n : ℕ) : Bool := (n % 5 == 4) || scan 31 (n / 5)

private theorem qualifies_shift (r t : ℕ) : qualifies (r + 5 ^ 32 * t) = qualifies r := by
  change qualifies (r + 5 ^ (31 + 1) * t) = qualifies r
  rw [show (5 : ℕ) ^ (31 + 1) * t = 5 * (5 ^ 31 * t) by rw [pow_succ', mul_assoc]]
  simp only [qualifies, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide : 0 < 5), scan_shift]

private theorem residue_sound {n : ℕ} (h : qualifies (2 ^ n % 5 ^ 32) = true) : 0 < a n := by
  have hit : qualifies (2 ^ n) = true := by
    rw [← Nat.mod_add_div (2 ^ n) (5 ^ 32), qualifies_shift]
    exact h
  simp only [qualifies, Bool.or_eq_true, beq_iff_eq] at hit
  have hn : (2 : ℕ) ^ n ≠ 0 := by positivity
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn
  rw [a, hd, List.tail_cons]
  rcases hit with hu | hs
  · have h4 : 4 ∈ (2 ^ n % 5) :: Nat.digits 5 (2 ^ n / 5) := by simp [hu]
    have := count_pos_iff.2 h4
    omega
  · rcases scan_sound hs with h3 | h4
    · have := count_pos_iff.2 h3
      omega
    · have := count_pos_iff.2 (List.mem_cons_of_mem (2 ^ n % 5) h4)
      omega

private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, r => qualifies r && check k ((2 * r) % 5 ^ 32)

private theorem check_sound {k n m : ℕ} (h : check k (2 ^ n % 5 ^ 32) = true)
    (hl : n ≤ m) (hh : m < n + k) : 0 < a m := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [check, and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hl
    · exact residue_sound h.1
    · have next : check k (2 ^ (n + 1) % 5 ^ 32) = true := by
        simpa only [Nat.mul_mod_mod, ← pow_succ'] using h.2
      exact ih next (by omega) (by omega)

private def nextBlock (r : ℕ) : ℕ := ((2 ^ 500 % 5 ^ 32) * r) % 5 ^ 32

private theorem nextBlock_eq (n : ℕ) :
    nextBlock (2 ^ n % 5 ^ 32) = 2 ^ (n + 500) % 5 ^ 32 := by
  rw [nextBlock, Nat.mul_mod_mod, Nat.mod_mul_mod, pow_add, mul_comm]

private def checkBlocks (r : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => check 500 r && checkBlocks (nextBlock r) k

private theorem prependBlock {r k : ℕ} (h : check 500 r = true)
    (ht : checkBlocks (nextBlock r) k = true) : checkBlocks r (k + 1) = true := by
  simp only [checkBlocks, and_eq_true]
  exact ⟨h, ht⟩

private theorem checkBlocks_sound {k n m : ℕ} (h : checkBlocks (2 ^ n % 5 ^ 32) k = true)
    (hl : n ≤ m) (hh : m < n + 500 * k) : 0 < a m := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [checkBlocks, and_eq_true, nextBlock_eq] at h
    rcases lt_or_ge m (n + 500) with hsmall | hlarge
    · exact check_sound h.1 hl hsmall
    · exact ih h.2 hlarge (by omega)

theorem ckd1 (ν1 : _) (h : check 500 ν1 = true := by decide) :
    check 500 ν1 = true := h

set_option maxRecDepth 12000 in
section
set_option maxHeartbeats 0 in
section
private def block0 := ckd1 9655493970687498207627

private def block1 := ckd1 4355887286264896980127

private def block2 := ckd1 21557675127034443408877

private def block3 := ckd1 21932218606805707806377

private def block4 := ckd1 5301222898683914782002

private def block5 := ckd1 6499711020470333867002

private def block6 := ckd1 10084174316840013889502

private def block7 := ckd1 19100729083182115005752

private def block8 := ckd1 900692737474908700127

private def block9 := ckd1 15067602081241588332002

private def block10 := ckd1 13612443402089331635752

private def block11 := ckd1 14313211170456126892627

private def block12 := ckd1 20940243256132989727627

private def block13 := ckd1 18714419570994676000127

private def block14 := ckd1 816281198180590007002

private def block15 := ckd1 5047191433354550107627

private def block16 := ckd1 45273971350296536377

private def block17 := ckd1 19252408240796735543252

private def block18 := ckd1 9505987273838398378252

private def block19 := ckd1 1999297402027775275752

private def block20 := ckd1 2635032069344114282627

private def block21 := ckd1 23251284130319641961377

private def block22 := ckd1 23273558770419202062002

private def block23 := ckd1 20290700858945528959502

private def block24 := ckd1 22692957044681337497627

private def block25 := ckd1 19587002039153483145127

private def block26 := ckd1 7089050513147854573877

private def block27 := ckd1 6814111666716697877627

private def block28 := ckd1 9096379167533108759502

private def block29 := ckd1 6306392806317057922627

private def block30 := ckd1 2233835833413760210752

private def block31 := ckd1 23203218132926975389502

private def block32 := ckd1 16891309198488051115127

private def block33 := ckd1 13759536547867739340752

private def block34 := ckd1 17975054963546264675752

private def block35 := ckd1 2733702196448675948252

private def block36 := ckd1 12369026923861105970752

private def block37 := ckd1 1102544906352158258877

private def block38 := ckd1 16179082634776080859502

private def block39 := ckd1 5996398931377502678877

private def block40 := ckd1 671329988396169810752

private def block41 := ckd1 15500841404352345927002

private def block42 := ckd1 5665074124445982199502

private def block43 := ckd1 14254956268407059097002

private def block44 := ckd1 3781150598299541463252

private def block45 := ckd1 2191261282742569923252

private def block46 := ckd1 6985940979277404242627

private def block47 := ckd1 22347113872087149890127

private def block48 := ckd1 22114921167602226787627

private def block49 := ckd1 3979025396715945482002

private def block50 := ckd1 20853137487691001285752

private def block51 := ckd1 5552437477676808261377

private def block52 := ckd1 19800812519301296096377

private def block53 := ckd1 21912587723261242134502

private def block54 := ckd1 17006317147244390516377

private def block55 := ckd1 10058211587524911163877

private def block56 := ckd1 20293096983504415405127

private def block57 := ckd1 19598703033892375896377

private def block58 := ckd1 6895047104024241856377

private def block59 := ckd1 11295519926850208597627

private def block60 := ckd1 3160794523223303463877

private def block61 := ckd1 18109580882532930752002

private def block62 := ckd1 7426060521573279915127

private def block63 := ckd1 22607860212723257203252

private def block64 := ckd1 14663755345457716132002

private def block65 := ckd1 18886412769975387170127

private def block66 := ckd1 5709363586963282036377

private def block67 := ckd1 5392065174574232762002

private def block68 := ckd1 19972886570506969815752

private def block69 := ckd1 4270975384847918978877

private def block70 := ckd1 11453449496238193532627

private def block71 := ckd1 16607747649255186055127

private def block72 := ckd1 2779933878698457093252

private def block73 := ckd1 9183304801765028131377

private def block74 := ckd1 4263099376807926513252

private def block75 := ckd1 5096655496658939348252

private def block76 := ckd1 3134976265178906480127

private def block77 := ckd1 1349728498081695096377

private def block78 := ckd1 2188408681338740743877

private def block79 := ckd1 18571055274340668422627

private def block80 := ckd1 17180435687283767195127

private def block81 := ckd1 5977473012279609327002

private def block82 := ckd1 12212390279946847162002

private def block83 := ckd1 23164951128661701403252

private def block84 := ckd1 8413304504417580253877

private def block85 := ckd1 2732554816922491526377

private def block86 := ckd1 19176599689080243814502

private def block87 := ckd1 4275000379353727743252

private def block88 := ckd1 710521225734642531377

private def block89 := ckd1 7634107863822109272627

private def block90 := ckd1 6662777317765053748252

private def block91 := ckd1 16246219562762206427002

private def block92 := ckd1 13804845792426604418252

private def block93 := ckd1 7420241566673775065752

private def block94 := ckd1 3348502611892634385127

private def block95 := ckd1 11439025256736502688877

private def block96 := ckd1 20993744198388973727002

private def block97 := ckd1 19300196486481151015127

private def block98 := ckd1 8656468784901950568877

private def block99 := ckd1 989149337130132153877

private def block100 := ckd1 15731534791490646942002

private def block101 := ckd1 13497084581190037902002

private def block102 := ckd1 762952304016146830752

private def block103 := ckd1 5267943142687235447002

private def block104 := ckd1 17641340578413997110127

private def block105 := ckd1 18062110015624898617002

private def block106 := ckd1 20483472012709588405127

private def block107 := ckd1 20391709082861181708877

private def block108 := ckd1 11464842413741787903252

private def block109 := ckd1 3666171200826016363252

private def block110 := ckd1 21873796020051122948252

private def block111 := ckd1 17581118934628533439502

private def block112 := ckd1 22015407242449849399502

private def block113 := ckd1 7548126251202814968877

private def block114 := ckd1 18574771641499978975752

private def block115 := ckd1 15454842439748567982627

private def block116 := ckd1 15972749526451267536377

private def block117 := ckd1 1193365067053390137002

private def block118 := ckd1 7191557233317386956377

private def block119 := ckd1 9227801794661959166377

private def block120 := ckd1 19849214947446725907627

private def block121 := ckd1 7488098961639704758252

private def block122 := ckd1 10471216282074635952627

private def block123 := ckd1 6445754932961480428252

private def block124 := ckd1 5267458324404974513252

private def block125 := ckd1 18489139771142422895127

private def block126 := ckd1 966024976064206433252

private def block127 := ckd1 23075816288789221612002

private def block128 := ckd1 728797934088952806377

private def block129 := ckd1 10007000078202169547627

private def block130 := ckd1 1380324889320766367002

private def block131 := ckd1 10187845556449626077002

private def block132 := ckd1 4295082538338504537002

private def block133 := ckd1 23237245064336522840752

private def block134 := ckd1 5872950178123856769502

private def block135 := ckd1 7424536076945135229502

private def block136 := ckd1 16664967114203434392627

private def block137 := ckd1 4278254121878490587002

private def block138 := ckd1 18513060920689053812627

private def block139 := ckd1 4550781693597526413252

private def block140 := ckd1 1898077244507472842002

private def block141 := ckd1 413060606173775911377

private def block142 := ckd1 16142862557628173902627

private def block143 := ckd1 16827732995944397284502

private def block144 := ckd1 2135700703389047619502

private def block145 := ckd1 8181333647104214751377

private def block146 := ckd1 15429721236950494383252

private def block147 := ckd1 18483572351782622843252

private def block148 := ckd1 4023906905916762240752

private def block149 := ckd1 2269977304513801247627

private def block150 := ckd1 4795026290411630488877

private def block151 := ckd1 7195774992678609339502

private def block152 := ckd1 16018376410195108893252

private def block153 := ckd1 22325020121278756103252

private def block154 := ckd1 14134567106529892766377

private def block155 := ckd1 6838336110525911460752

private def block156 := ckd1 842969871832241873877

private def block157 := ckd1 8522953204667389865127

private def block158 := ckd1 13168582530915876918877

private def block159 := ckd1 2011958845826482332002

private def block160 := ckd1 5865996812250524463877

private def block161 := ckd1 8062249582114028705127

private def block162 := ckd1 4468507520782961852627

private def block163 := ckd1 7422777336854491875127

private def block164 := ckd1 19250891773776860960127

private def block165 := ckd1 1035000019700459732627

private def block166 := ckd1 1998575184284467880127

private def block167 := ckd1 9513901691122391262002

private def block168 := ckd1 11060580049928341206377

private def block169 := ckd1 14405526780243089197627

private def block170 := ckd1 5105590912288559063877

private def block171 := ckd1 6698423413695121898877

private def block172 := ckd1 13135141679247689812002

private def block173 := ckd1 5386554163148899522002

private def block174 := ckd1 8041002214041085013252

private def block175 := ckd1 2013489980706961129502

private def block176 := ckd1 21713189294882123573877

private def block177 := ckd1 19958346745229658283877

private def block178 := ckd1 15250194772005668775127

private def block179 := ckd1 11562636534918162860127

private def block180 := ckd1 18994791460612404210752

private def block181 := ckd1 14689136703089613530127

private def block182 := ckd1 9380880865783384568252

private def block183 := ckd1 12415176487826773965752

private def block184 := ckd1 14031678912460504378877

private def block185 := ckd1 10583701693984868776377

private def block186 := ckd1 5226961238110072236377

private def block187 := ckd1 9745160832107599133877

private def block188 := ckd1 3330471125004304937627

private def block189 := ckd1 13684543406543597850752

private def block190 := ckd1 20144404725898817717002

private def block191 := ckd1 7180321756571917661377

private def block192 := ckd1 7668368640784333230752

private def block193 := ckd1 21906562777440849581377

private def block194 := ckd1 1023269267777794838252

private def block195 := ckd1 13577381636645999079502

private def block196 := ckd1 15657855485770071680127

private def block197 := ckd1 18490969293156360296377

private def block198 := ckd1 4013695918830255553252

private def block199 := ckd1 9892529184883798466377

private theorem checked : checkBlocks (2 ^ 101 % 5 ^ 32) 200 = true := by
  refine prependBlock block0 ?_
  refine prependBlock block1 ?_
  refine prependBlock block2 ?_
  refine prependBlock block3 ?_
  refine prependBlock block4 ?_
  refine prependBlock block5 ?_
  refine prependBlock block6 ?_
  refine prependBlock block7 ?_
  refine prependBlock block8 ?_
  refine prependBlock block9 ?_
  refine prependBlock block10 ?_
  refine prependBlock block11 ?_
  refine prependBlock block12 ?_
  refine prependBlock block13 ?_
  refine prependBlock block14 ?_
  refine prependBlock block15 ?_
  refine prependBlock block16 ?_
  refine prependBlock block17 ?_
  refine prependBlock block18 ?_
  refine prependBlock block19 ?_
  refine prependBlock block20 ?_
  refine prependBlock block21 ?_
  refine prependBlock block22 ?_
  refine prependBlock block23 ?_
  refine prependBlock block24 ?_
  refine prependBlock block25 ?_
  refine prependBlock block26 ?_
  refine prependBlock block27 ?_
  refine prependBlock block28 ?_
  refine prependBlock block29 ?_
  refine prependBlock block30 ?_
  refine prependBlock block31 ?_
  refine prependBlock block32 ?_
  refine prependBlock block33 ?_
  refine prependBlock block34 ?_
  refine prependBlock block35 ?_
  refine prependBlock block36 ?_
  refine prependBlock block37 ?_
  refine prependBlock block38 ?_
  refine prependBlock block39 ?_
  refine prependBlock block40 ?_
  refine prependBlock block41 ?_
  refine prependBlock block42 ?_
  refine prependBlock block43 ?_
  refine prependBlock block44 ?_
  refine prependBlock block45 ?_
  refine prependBlock block46 ?_
  refine prependBlock block47 ?_
  refine prependBlock block48 ?_
  refine prependBlock block49 ?_
  refine prependBlock block50 ?_
  refine prependBlock block51 ?_
  refine prependBlock block52 ?_
  refine prependBlock block53 ?_
  refine prependBlock block54 ?_
  refine prependBlock block55 ?_
  refine prependBlock block56 ?_
  refine prependBlock block57 ?_
  refine prependBlock block58 ?_
  refine prependBlock block59 ?_
  refine prependBlock block60 ?_
  refine prependBlock block61 ?_
  refine prependBlock block62 ?_
  refine prependBlock block63 ?_
  refine prependBlock block64 ?_
  refine prependBlock block65 ?_
  refine prependBlock block66 ?_
  refine prependBlock block67 ?_
  refine prependBlock block68 ?_
  refine prependBlock block69 ?_
  refine prependBlock block70 ?_
  refine prependBlock block71 ?_
  refine prependBlock block72 ?_
  refine prependBlock block73 ?_
  refine prependBlock block74 ?_
  refine prependBlock block75 ?_
  refine prependBlock block76 ?_
  refine prependBlock block77 ?_
  refine prependBlock block78 ?_
  refine prependBlock block79 ?_
  refine prependBlock block80 ?_
  refine prependBlock block81 ?_
  refine prependBlock block82 ?_
  refine prependBlock block83 ?_
  refine prependBlock block84 ?_
  refine prependBlock block85 ?_
  refine prependBlock block86 ?_
  refine prependBlock block87 ?_
  refine prependBlock block88 ?_
  refine prependBlock block89 ?_
  refine prependBlock block90 ?_
  refine prependBlock block91 ?_
  refine prependBlock block92 ?_
  refine prependBlock block93 ?_
  refine prependBlock block94 ?_
  refine prependBlock block95 ?_
  refine prependBlock block96 ?_
  refine prependBlock block97 ?_
  refine prependBlock block98 ?_
  refine prependBlock block99 ?_
  refine prependBlock block100 ?_
  refine prependBlock block101 ?_
  refine prependBlock block102 ?_
  refine prependBlock block103 ?_
  refine prependBlock block104 ?_
  refine prependBlock block105 ?_
  refine prependBlock block106 ?_
  refine prependBlock block107 ?_
  refine prependBlock block108 ?_
  refine prependBlock block109 ?_
  refine prependBlock block110 ?_
  refine prependBlock block111 ?_
  refine prependBlock block112 ?_
  refine prependBlock block113 ?_
  refine prependBlock block114 ?_
  refine prependBlock block115 ?_
  refine prependBlock block116 ?_
  refine prependBlock block117 ?_
  refine prependBlock block118 ?_
  refine prependBlock block119 ?_
  refine prependBlock block120 ?_
  refine prependBlock block121 ?_
  refine prependBlock block122 ?_
  refine prependBlock block123 ?_
  refine prependBlock block124 ?_
  refine prependBlock block125 ?_
  refine prependBlock block126 ?_
  refine prependBlock block127 ?_
  refine prependBlock block128 ?_
  refine prependBlock block129 ?_
  refine prependBlock block130 ?_
  refine prependBlock block131 ?_
  refine prependBlock block132 ?_
  refine prependBlock block133 ?_
  refine prependBlock block134 ?_
  refine prependBlock block135 ?_
  refine prependBlock block136 ?_
  refine prependBlock block137 ?_
  refine prependBlock block138 ?_
  refine prependBlock block139 ?_
  refine prependBlock block140 ?_
  refine prependBlock block141 ?_
  refine prependBlock block142 ?_
  refine prependBlock block143 ?_
  refine prependBlock block144 ?_
  refine prependBlock block145 ?_
  refine prependBlock block146 ?_
  refine prependBlock block147 ?_
  refine prependBlock block148 ?_
  refine prependBlock block149 ?_
  refine prependBlock block150 ?_
  refine prependBlock block151 ?_
  refine prependBlock block152 ?_
  refine prependBlock block153 ?_
  refine prependBlock block154 ?_
  refine prependBlock block155 ?_
  refine prependBlock block156 ?_
  refine prependBlock block157 ?_
  refine prependBlock block158 ?_
  refine prependBlock block159 ?_
  refine prependBlock block160 ?_
  refine prependBlock block161 ?_
  refine prependBlock block162 ?_
  refine prependBlock block163 ?_
  refine prependBlock block164 ?_
  refine prependBlock block165 ?_
  refine prependBlock block166 ?_
  refine prependBlock block167 ?_
  refine prependBlock block168 ?_
  refine prependBlock block169 ?_
  refine prependBlock block170 ?_
  refine prependBlock block171 ?_
  refine prependBlock block172 ?_
  refine prependBlock block173 ?_
  refine prependBlock block174 ?_
  refine prependBlock block175 ?_
  refine prependBlock block176 ?_
  refine prependBlock block177 ?_
  refine prependBlock block178 ?_
  refine prependBlock block179 ?_
  refine prependBlock block180 ?_
  refine prependBlock block181 ?_
  refine prependBlock block182 ?_
  refine prependBlock block183 ?_
  refine prependBlock block184 ?_
  refine prependBlock block185 ?_
  refine prependBlock block186 ?_
  refine prependBlock block187 ?_
  refine prependBlock block188 ?_
  refine prependBlock block189 ?_
  refine prependBlock block190 ?_
  refine prependBlock block191 ?_
  refine prependBlock block192 ?_
  refine prependBlock block193 ?_
  refine prependBlock block194 ?_
  refine prependBlock block195 ?_
  refine prependBlock block196 ?_
  refine prependBlock block197 ?_
  refine prependBlock block198 ?_
  refine prependBlock block199 ?_
  rfl
end
end

theorem finite : OMA.R_oeis_a116943_R1_H2_R1_H2_R1.H1 := by
  intro n hn hmax
  exact checkBlocks_sound checked hn (by omega)

end A116943Certificate

theorem OMA.solution : OMA.R_oeis_a116943_R1_H2_R1_H2_R1.H1 :=
  A116943Certificate.finite
