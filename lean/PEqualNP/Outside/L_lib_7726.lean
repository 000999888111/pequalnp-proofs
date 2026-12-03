import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7726

open PEqualNP.UniformTemplate

private def rules : List Rule := [.prev 120, .prev 79, .prev 83, .prev 86, .prev 93, .prev 96, .prev 99, .eq 1 2, .lt 2 1, .E 1 2, .not 1, .not 2, .ex 1 5, .or 5 6, .or 14 7, .not 15, .ex 1 16, .not 17, .and 8 5, .ex 1 19, .and 10 20, .ex 2 21, .or 5 22, .not 23, .ex 1 24, .and 11 18, .and 11 17, .or 12 13, .and 27 28, .and 29 25, .not 25, .and 29 31, .not 4, .and 8 33, .ex 1 34, .and 9 35, .ex 2 36, .not 37, .and 33 38, .ex 1 39, .and 27 2, .not 13, .and 42 40, .and 41 43, .and 8 39, .ex 1 45, .and 10 46, .ex 2 47, .not 48, .and 3 49, .or 50 39, .and 8 24, .ex 1 52, .and 9 53, .ex 2 54, .not 55, .and 24 56, .and 8 6, .ex 1 58, .and 10 59, .ex 2 60, .and 16 61, .and 8 7, .ex 1 63, .and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69, .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76, .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39, .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51, .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]

private theorem advance {n r m k : Nat} {rs : List Rule} {s t : List Nat}
    (h : round n r m rs s = t) : iter n r m rs (k + 1) s = iter n r m rs k t := by
  rw [iter, h]

private theorem fixed {n r m : Nat} {rs : List Rule} {s : List Nat}
    (h : round n r m rs s = s) (k : Nat) : iter n r m rs k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, h, ih]

private theorem answer_from_trace {n r m d k : Nat} {rs : List Rule} {init final : List Nat} {b : Bool}
    (hd : rs.length = d) (hk : d * n ^ r = k)
    (hi : (rs.map fun _ => 0) = init) (hs : iter n r m rs k init = final)
    (ho : (getRel final d == 2 ^ (n ^ r) - 1) = b) : answer n r m rs = b := by
  unfold answer
  simp only [hd, hk, hi, hs]
  exact ho

private def r_m0 : Nat := 0
private def r_m1 : Nat := 1
private def r_m2 : Nat := 12
private def r_m3 : Nat := 511
private def r_m4 : Nat := 1024
private def r_m5 : Nat := 1025
private def r_m6 : Nat := 1539
private def r_m7 : Nat := 114688
private def r_m8 : Nat := 114700
private def r_m9 : Nat := 261632
private def r_m10 : Nat := 262143
private def r_m11 : Nat := 1048576
private def r_m12 : Nat := 1049600
private def r_m13 : Nat := 1575936
private def r_m14 : Nat := 63176704
private def r_m15 : Nat := 63291392
private def r_m16 : Nat := 133955584
private def r_m17 : Nat := 134217216
private def r_m18 : Nat := 1073741824
private def r_m19 : Nat := 1074790400
private def r_m20 : Nat := 1074791424
private def r_m21 : Nat := 1613758464
private def r_m22 : Nat := 1882725376
private def r_m23 : Nat := 1882725377
private def r_m24 : Nat := 60263759872
private def r_m25 : Nat := 60326936576
private def r_m26 : Nat := 60327051264
private def r_m27 : Nat := 66571993088
private def r_m28 : Nat := 66704113664
private def r_m29 : Nat := 68585259008
private def r_m30 : Nat := 68719214592
private def r_m31 : Nat := 68719476224
private def r_m32 : Nat := 1099511627776
private def r_m33 : Nat := 1099511627777
private def r_m34 : Nat := 1099511628801
private def r_m35 : Nat := 1100585370624
private def r_m36 : Nat := 1168231104529
private def r_m37 : Nat := 1170113829905
private def r_m38 : Nat := 1305670067731
private def r_m39 : Nat := 1305671116307
private def r_m40 : Nat := 1790196069376
private def r_m41 : Nat := 1790196069377
private def r_m42 : Nat := 1790197117953
private def r_m43 : Nat := 26663156973580
private def r_m44 : Nat := 26663157088268
private def r_m45 : Nat := 26723420848128
private def r_m46 : Nat := 32985348833280
private def r_m47 : Nat := 33052052946944
private def r_m48 : Nat := 35115652612096
private def r_m49 : Nat := 35115652612607
private def r_m50 : Nat := 35115652874239
private def r_m51 : Nat := 35184238132736
private def r_m52 : Nat := 1125899906842624
private def r_m53 : Nat := 1126999418470401
private def r_m54 : Nat := 1727401486712881
private def r_m55 : Nat := 1727401486713905
private def r_m56 : Nat := 2462906046218240
private def r_m57 : Nat := 2489569203191820
private def r_m58 : Nat := 15762598695796736
private def r_m59 : Nat := 17979214137393152
private def r_m60 : Nat := 18014329790005759
private def r_m61 : Nat := 578712552117108736
private def r_m62 : Nat := 1152921504606846976
private def r_m63 : Nat := 1152922604118474752
private def r_m64 : Nat := 1152922604118474753
private def r_m65 : Nat := 1154047404513689600
private def r_m66 : Nat := 1441157378316697600
private def r_m67 : Nat := 1459171845545656401
private def r_m68 : Nat := 1459171845545657425
private def r_m69 : Nat := 1459171847428381777
private def r_m70 : Nat := 5440348349863559168
private def r_m71 : Nat := 5440375013020532736
private def r_m72 : Nat := 5440375013020532748
private def r_m73 : Nat := 6917562079694028800
private def r_m74 : Nat := 6917562079694288896
private def r_m75 : Nat := 6933291626336878592
private def r_m76 : Nat := 6933324678390085632
private def r_m77 : Nat := 9205357638345293824
private def r_m78 : Nat := 9205392753997905920
private def r_m79 : Nat := 9205392753997906431
private def r_m80 : Nat := 9223336852482686976
private def r_m81 : Nat := (134744072 * 2^40 + 0)
private def r_m82 : Nat := (1073741824 * 2^40 + 0)
private def r_m83 : Nat := (1073741824 * 2^40 + 1)
private def r_m84 : Nat := (1073742848 * 2^40 + 0)
private def r_m85 : Nat := (1073742848 * 2^40 + 1)
private def r_m86 : Nat := (1074790400 * 2^40 + 0)
private def r_m87 : Nat := (1074791424 * 2^40 + 0)
private def r_m88 : Nat := (1074791424 * 2^40 + 1)
private def r_m89 : Nat := (1074791425 * 2^40 + 0)
private def r_m90 : Nat := (1074791425 * 2^40 + 1073741824)
private def r_m91 : Nat := (1074791425 * 2^40 + 1074790400)
private def r_m92 : Nat := (1082130432 * 2^40 + 129)
private def r_m93 : Nat := (1342182400 * 2^40 + 0)
private def r_m94 : Nat := (1343509509 * 2^40 + 68719477841)
private def r_m95 : Nat := (1350571040 * 2^40 + 161)
private def r_m96 : Nat := (1350571040 * 2^40 + 1185)
private def r_m97 : Nat := (1351619616 * 2^40 + 1185)
private def r_m98 : Nat := (1613758464 * 2^40 + 0)
private def r_m99 : Nat := (1613760035 * 2^40 + 68719477809)
private def r_m100 : Nat := (1882725376 * 2^40 + 0)
private def r_m101 : Nat := (1882725377 * 2^40 + 206159488531)
private def r_m102 : Nat := (1891130400 * 2^40 + 225)
private def r_m103 : Nat := (1891130401 * 2^40 + 690684441825)
private def r_m104 : Nat := (1891130401 * 2^40 + 690685490401)
private def r_m105 : Nat := (2017205775 * 2^40 + 0)
private def r_m106 : Nat := (2147483648 * 2^40 + 0)
private def r_m107 : Nat := (2147497984 * 2^40 + 66704113664)
private def r_m108 : Nat := (2147497984 * 2^40 + 66704373760)
private def r_m109 : Nat := (2153775104 * 2^40 + 0)
private def r_m110 : Nat := (2153775104 * 2^40 + 66704113664)
private def r_m111 : Nat := (2153775104 * 2^40 + 66704373760)
private def r_m112 : Nat := (2153789440 * 2^40 + 0)
private def r_m113 : Nat := (2153789440 * 2^40 + 132120576)
private def r_m114 : Nat := (2153789440 * 2^40 + 132121086)
private def r_m115 : Nat := (2153789440 * 2^40 + 66571993088)
private def r_m116 : Nat := (2153789440 * 2^40 + 66704113664)
private def r_m117 : Nat := (2153789470 * 2^40 + 0)
private def r_m118 : Nat := (2153789470 * 2^40 + 510)
private def r_m119 : Nat := (2153789470 * 2^40 + 260096)
private def r_m120 : Nat := (2153789470 * 2^40 + 66571993088)
private def r_m121 : Nat := (2153789470 * 2^40 + 66571993598)
private def r_m122 : Nat := (2153789470 * 2^40 + 66704113664)
private def r_m123 : Nat := (2153789470 * 2^40 + 66704373760)
private def r_m124 : Nat := (2153789470 * 2^40 + 66704374270)
private def r_m125 : Nat := (2399141888 * 2^40 + 0)
private def r_m126 : Nat := (2399141888 * 2^40 + 12)
private def r_m127 : Nat := (2399144128 * 2^40 + 0)
private def r_m128 : Nat := (2399144128 * 2^40 + 12)
private def r_m129 : Nat := (2404089856 * 2^40 + 0)
private def r_m130 : Nat := (2404092096 * 2^40 + 0)
private def r_m131 : Nat := (2404092096 * 2^40 + 12)
private def r_m132 : Nat := (2404092120 * 2^40 + 274877906944)
private def r_m133 : Nat := (4286578688 * 2^40 + 0)
private def r_m134 : Nat := (4286578688 * 2^40 + 511)
private def r_m135 : Nat := (4286595040 * 2^40 + 0)
private def r_m136 : Nat := (4286595040 * 2^40 + 511)
private def r_m137 : Nat := (4294950912 * 2^40 + 0)
private def r_m138 : Nat := (4294967264 * 2^40 + 0)
private def r_m139 : Nat := (4294967264 * 2^40 + 511)
private def r_m140 : Nat := (4294967295 * 2^40 + 1030792151040)
private def r_m141 : Nat := (4294967295 * 2^40 + 1099377410048)
private def r_m142 : Nat := (4294967295 * 2^40 + 1099511365632)
private def r_m143 : Nat := (4303372320 * 2^40 + 68853957121)
private def r_m144 : Nat := (8606744640 * 2^40 + 137707914242)
private def r_m145 : Nat := (12910116960 * 2^40 + 206561871363)
private def r_m146 : Nat := (17213489280 * 2^40 + 275415828484)
private def r_m147 : Nat := (25820233920 * 2^40 + 413123742726)
private def r_m148 : Nat := (30123606240 * 2^40 + 481977699847)
private def r_m149 : Nat := (34359738368 * 2^40 + 34359738368)
private def r_m150 : Nat := (34360264704 * 2^40 + 34359738368)
private def r_m151 : Nat := (34426978560 * 2^40 + 550831656968)
private def r_m152 : Nat := (51640467840 * 2^40 + 826247485452)
private def r_m153 : Nat := (55943840160 * 2^40 + 895101442573)
private def r_m154 : Nat := (60247212480 * 2^40 + 963955399694)
private def r_m155 : Nat := (64550584800 * 2^40 + 1032809356815)
private def r_m156 : Nat := (68853957121 * 2^40 + 2151686160)
private def r_m157 : Nat := (73157329441 * 2^40 + 71005643281)
private def r_m158 : Nat := (77460701761 * 2^40 + 139859600402)
private def r_m159 : Nat := (81764074081 * 2^40 + 208713557523)
private def r_m160 : Nat := (98977563361 * 2^40 + 484129386007)
private def r_m161 : Nat := (111887680321 * 2^40 + 690691257370)
private def r_m162 : Nat := (116191052641 * 2^40 + 759545214491)
private def r_m163 : Nat := (133404541921 * 2^40 + 1034961042975)
private def r_m164 : Nat := (137707914242 * 2^40 + 4303372320)
private def r_m165 : Nat := (210865243683 * 2^40 + 75309015601)
private def r_m166 : Nat := (219471988323 * 2^40 + 213016929843)
private def r_m167 : Nat := (266809083843 * 2^40 + 970410458174)
private def r_m168 : Nat := (271112456163 * 2^40 + 1039264415295)
private def r_m169 : Nat := (275415828484 * 2^40 + 8606744640)
private def r_m170 : Nat := (301236062404 * 2^40 + 421730487366)
private def r_m171 : Nat := (344269785605 * 2^40 + 10758430800)
private def r_m172 : Nat := (348573157925 * 2^40 + 79612387921)
private def r_m173 : Nat := (357179902565 * 2^40 + 217320302163)
private def r_m174 : Nat := (408820370405 * 2^40 + 1043567787615)
private def r_m175 : Nat := (413123742726 * 2^40 + 12910116960)
private def r_m176 : Nat := (546528284647 * 2^40 + 1047871159935)
private def r_m177 : Nat := (550831656968 * 2^40 + 17213489280)
private def r_m178 : Nat := (551903297536 * 2^40 + 0)
private def r_m179 : Nat := (555135029288 * 2^40 + 86067446401)
private def r_m180 : Nat := (688539571210 * 2^40 + 21516861600)
private def r_m181 : Nat := (692842943530 * 2^40 + 90370818721)
private def r_m182 : Nat := (701449688170 * 2^40 + 228078732963)
private def r_m183 : Nat := (826247485452 * 2^40 + 25820233920)
private def r_m184 : Nat := (899404814893 * 2^40 + 96825877201)
private def r_m185 : Nat := (927712935936 * 2^40 + 0)
private def r_m186 : Nat := (927712935936 * 2^40 + 114700)
private def r_m187 : Nat := (927712935936 * 2^40 + 63176704)
private def r_m188 : Nat := (927712935936 * 2^40 + 60326936576)
private def r_m189 : Nat := (927712935936 * 2^40 + 60327051264)
private def r_m190 : Nat := (929528421133 * 2^40 + 578803577048)
private def r_m191 : Nat := (930112077824 * 2^40 + 0)
private def r_m192 : Nat := (930112080064 * 2^40 + 0)
private def r_m193 : Nat := (930117028056 * 2^40 + 335204958220)
private def r_m194 : Nat := (963955399694 * 2^40 + 30123606240)
private def r_m195 : Nat := (968258772014 * 2^40 + 98977563361)
private def r_m196 : Nat := (976865516654 * 2^40 + 236685477603)
private def r_m197 : Nat := (1015595867534 * 2^40 + 856371091692)
private def r_m198 : Nat := (1028505984494 * 2^40 + 1062932963055)
private def r_m199 : Nat := (1032809356815 * 2^40 + 32275292400)
private def r_m200 : Nat := (1037112729135 * 2^40 + 101129249521)
private def r_m201 : Nat := (1045719473775 * 2^40 + 238837163763)
private def r_m202 : Nat := (1062932963055 * 2^40 + 514252992247)
private def r_m203 : Nat := (1067236335375 * 2^40 + 583106949368)
private def r_m204 : Nat := (1071539707695 * 2^40 + 651960906489)
private def r_m205 : Nat := (1080146452335 * 2^40 + 789668820731)
private def r_m206 : Nat := (1084449824655 * 2^40 + 858522777852)
private def r_m207 : Nat := (1097359941615 * 2^40 + 1065084649215)
private def r_m208 : Nat := (1099511627776 * 2^40 + 0)
private def r_m209 : Nat := (1099511627776 * 2^40 + 1025)
private def r_m210 : Nat := (1099511627776 * 2^40 + 1048576)
private def r_m211 : Nat := (1099511627776 * 2^40 + 1073741824)
private def r_m212 : Nat := (1099511627776 * 2^40 + 1074790400)
private def r_m213 : Nat := (1099511627776 * 2^40 + 1074791424)
private def r_m214 : Nat := (1099511627777 * 2^40 + 0)
private def r_m215 : Nat := (1099511627777 * 2^40 + 1074790400)
private def r_m216 : Nat := (1099512676353 * 2^40 + 1074790400)
private def r_m217 : Nat := (1099512676353 * 2^40 + 1074791424)
private def r_m218 : Nat := (1099512677377 * 2^40 + 1074791424)
private def r_m219 : Nat := (1100585369600 * 2^40 + 0)
private def r_m220 : Nat := (1100585370624 * 2^40 + 0)
private def r_m221 : Nat := (1100585370624 * 2^40 + 1074790400)
private def r_m222 : Nat := (1100585370624 * 2^40 + 1074791424)
private def r_m223 : Nat := (1100586418176 * 2^40 + 0)
private def r_m224 : Nat := (1100586418176 * 2^40 + 1074790400)
private def r_m225 : Nat := (1100586418176 * 2^40 + 1074791424)
private def r_m226 : Nat := (1100586419200 * 2^40 + 0)
private def r_m227 : Nat := (1100586419200 * 2^40 + 1048576)
private def r_m228 : Nat := (1100586419200 * 2^40 + 1048577)
private def r_m229 : Nat := (1100586419200 * 2^40 + 1073741824)
private def r_m230 : Nat := (1100586419200 * 2^40 + 1074790400)
private def r_m231 : Nat := (1100586419201 * 2^40 + 0)
private def r_m232 : Nat := (1100586419201 * 2^40 + 1)
private def r_m233 : Nat := (1100586419201 * 2^40 + 1024)
private def r_m234 : Nat := (1100586419201 * 2^40 + 1073741825)
private def r_m235 : Nat := (1100586419201 * 2^40 + 1074790400)
private def r_m236 : Nat := (1100586419201 * 2^40 + 1074791424)
private def r_m237 : Nat := (1100586419201 * 2^40 + 1074791425)
private def r_m238 : Nat := (1101663313936 * 2^40 + 34426978560)
private def r_m239 : Nat := (1112396529664 * 2^40 + 132867)
private def r_m240 : Nat := (1112396529664 * 2^40 + 1181443)
private def r_m241 : Nat := (1112396529664 * 2^40 + 1613891331)
private def r_m242 : Nat := (1114413735439 * 2^40 + 1181443)
private def r_m243 : Nat := (1114413735439 * 2^40 + 1613891331)
private def r_m244 : Nat := (1114573430896 * 2^40 + 240988849923)
private def r_m245 : Nat := (1116691496960 * 2^40 + 68157440)
private def r_m246 : Nat := (1118582627361 * 2^40 + 690752599265)
private def r_m247 : Nat := (1118876803216 * 2^40 + 309842807044)
private def r_m248 : Nat := (1131786920176 * 2^40 + 516404678407)
private def r_m249 : Nat := (1136090292496 * 2^40 + 585258635528)
private def r_m250 : Nat := (1151051235328 * 2^40 + 36040605696)
private def r_m251 : Nat := (1151051235329 * 2^40 + 242199045651)
private def r_m252 : Nat := (1152933960705 * 2^40 + 242199045651)
private def r_m253 : Nat := (1153303781776 * 2^40 + 860674464012)
private def r_m254 : Nat := (1159641169920 * 2^40 + 36309703680)
private def r_m255 : Nat := (1159641171491 * 2^40 + 105029180465)
private def r_m256 : Nat := (1159642497029 * 2^40 + 105029180497)
private def r_m257 : Nat := (1160984679429 * 2^40 + 105029180497)
private def r_m258 : Nat := (1160991740960 * 2^40 + 36309703841)
private def r_m259 : Nat := (1160992789536 * 2^40 + 36309703841)
private def r_m260 : Nat := (1160993051685 * 2^40 + 36309703841)
private def r_m261 : Nat := (1161254929955 * 2^40 + 105029180465)
private def r_m262 : Nat := (1161910526416 * 2^40 + 998382378254)
private def r_m263 : Nat := (1166213898736 * 2^40 + 1067236335375)
private def r_m264 : Nat := (1170517271057 * 2^40 + 36578664720)
private def r_m265 : Nat := (1222157738897 * 2^40 + 862826150172)
private def r_m266 : Nat := (1230764483537 * 2^40 + 1000534064414)
private def r_m267 : Nat := (1235067855857 * 2^40 + 1069388021535)
private def r_m268 : Nat := (1269494834418 * 2^40 + 520708050727)
private def r_m269 : Nat := (1299618440658 * 2^40 + 1002685750574)
private def r_m270 : Nat := (1368472397779 * 2^40 + 1004837436734)
private def r_m271 : Nat := (1372775770099 * 2^40 + 1073691393855)
private def r_m272 : Nat := (1497573567381 * 2^40 + 871432894812)
private def r_m273 : Nat := (1506180312021 * 2^40 + 1009140809054)
private def r_m274 : Nat := (1510483684341 * 2^40 + 1077994766175)
private def r_m275 : Nat := (1643888226263 * 2^40 + 1013444181374)
private def r_m276 : Nat := (1652488667136 * 2^40 + 0)
private def r_m277 : Nat := (1652488667137 * 2^40 + 70602202129)
private def r_m278 : Nat := (1652489994245 * 2^40 + 70602202193)
private def r_m279 : Nat := (1652494970904 * 2^40 + 51640467840)
private def r_m280 : Nat := (1704135438744 * 2^40 + 877887953292)
private def r_m281 : Nat := (1785899512825 * 2^40 + 1086601510815)
private def r_m282 : Nat := (1790196069376 * 2^40 + 0)
private def r_m283 : Nat := (1790197396485 * 2^40 + 70602202193)
private def r_m284 : Nat := (1790202885146 * 2^40 + 55943840160)
private def r_m285 : Nat := (1841843352986 * 2^40 + 882191325612)
private def r_m286 : Nat := (1850450097626 * 2^40 + 1019899239854)
private def r_m287 : Nat := (1854753469946 * 2^40 + 1088753196975)
private def r_m288 : Nat := (1897787193147 * 2^40 + 677781140409)
private def r_m289 : Nat := (1927910799388 * 2^40 + 60247212480)
private def r_m290 : Nat := (1932214171708 * 2^40 + 129101169601)
private def r_m291 : Nat := (1979551267228 * 2^40 + 886494697932)
private def r_m292 : Nat := (1988158011868 * 2^40 + 1024202612174)
private def r_m293 : Nat := (2057011968989 * 2^40 + 1026354298334)
private def r_m294 : Nat := (2061315341309 * 2^40 + 1095208255455)
private def r_m295 : Nat := (2065618713630 * 2^40 + 64550584800)
private def r_m296 : Nat := (2082832202910 * 2^40 + 339966413284)
private def r_m297 : Nat := (2087135575230 * 2^40 + 408820370405)
private def r_m298 : Nat := (2100045692190 * 2^40 + 615382241768)
private def r_m299 : Nat := (2117259181470 * 2^40 + 890798070252)
private def r_m300 : Nat := (2130169298430 * 2^40 + 1097359941615)
private def r_m301 : Nat := (2134472670751 * 2^40 + 66702270960)
private def r_m302 : Nat := (2138776043071 * 2^40 + 135556228081)
private def r_m303 : Nat := (2143079415391 * 2^40 + 204410185202)
private def r_m304 : Nat := (2147382787711 * 2^40 + 273264142323)
private def r_m305 : Nat := (2164596276991 * 2^40 + 548679970807)
private def r_m306 : Nat := (2168899649311 * 2^40 + 617533927928)
private def r_m307 : Nat := (2173203021631 * 2^40 + 686387885049)
private def r_m308 : Nat := (2186113138591 * 2^40 + 892949756412)
private def r_m309 : Nat := (2194719883231 * 2^40 + 1030657670654)
private def r_m310 : Nat := (2194728288256 * 2^40 + 0)
private def r_m311 : Nat := (2194728288256 * 2^40 + 262143)
private def r_m312 : Nat := (2194728288256 * 2^40 + 133955584)
private def r_m313 : Nat := (2194728288256 * 2^40 + 68585259008)
private def r_m314 : Nat := (2194728288256 * 2^40 + 68719214592)
private def r_m315 : Nat := (2194728288256 * 2^40 + 68719476224)
private def r_m316 : Nat := (2194728288287 * 2^40 + 1030792151040)
private def r_m317 : Nat := (2194728288287 * 2^40 + 1099511365632)
private def r_m318 : Nat := (2194736660511 * 2^40 + 1099511365632)
private def r_m319 : Nat := (2194736660511 * 2^40 + 1099511627264)
private def r_m320 : Nat := (2194736676832 * 2^40 + 68585259008)
private def r_m321 : Nat := (2194736676863 * 2^40 + 1099511627264)
private def r_m322 : Nat := (2199014866944 * 2^40 + 0)
private def r_m323 : Nat := (2199014883296 * 2^40 + 0)
private def r_m324 : Nat := (2199014883296 * 2^40 + 68719214592)
private def r_m325 : Nat := (2199014883296 * 2^40 + 68719476224)
private def r_m326 : Nat := (2199023239168 * 2^40 + 0)
private def r_m327 : Nat := (2199023239168 * 2^40 + 68719214592)
private def r_m328 : Nat := (2199023239168 * 2^40 + 68719476224)
private def r_m329 : Nat := (2199023255520 * 2^40 + 0)
private def r_m330 : Nat := (2199023255520 * 2^40 + 133955584)
private def r_m331 : Nat := (2199023255520 * 2^40 + 133956095)
private def r_m332 : Nat := (2199023255520 * 2^40 + 68585259008)
private def r_m333 : Nat := (2199023255520 * 2^40 + 68719214592)
private def r_m334 : Nat := (2199023255551 * 2^40 + 1030792151040)
private def r_m335 : Nat := (2199023255551 * 2^40 + 1030792151551)
private def r_m336 : Nat := (2199023255551 * 2^40 + 1030792412672)
private def r_m337 : Nat := (2199023255551 * 2^40 + 1099377410559)
private def r_m338 : Nat := (2199023255551 * 2^40 + 1099511365632)
private def r_m339 : Nat := (2199023255551 * 2^40 + 1099511627264)
private def r_m340 : Nat := (2199023255551 * 2^40 + 1099511627775)

private def r_s0 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0]

private def r_s1 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m340, r_m340, r_m340, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m340, r_m340, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m143, r_m0, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m143, r_m143, r_m309, r_m340, r_m0, r_m1, r_m3, r_m1, r_m0, r_m0, r_m0, r_m1, r_m0, r_m0, r_m0, r_m1, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s2 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m143, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m340, r_m340, r_m143, r_m143, r_m309, r_m340, r_m0, r_m1, r_m3, r_m2, r_m152, r_m153, r_m303, r_m340, r_m0, r_m340, r_m340, r_m340, r_m340, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m233, r_m336, r_m119, r_m308, r_m145, r_m144, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m236, r_m339, r_m123, r_m308, r_m145, r_m144, r_m144, r_m144, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m143, r_m144, r_m0, r_m144, r_m145, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m145, r_m145, r_m308, r_m340, r_m0, r_m5, r_m10, r_m6, r_m0, r_m0, r_m0, r_m6, r_m0, r_m0, r_m0, r_m6, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s3 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m145, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m340, r_m340, r_m145, r_m145, r_m308, r_m340, r_m0, r_m5, r_m10, r_m8, r_m197, r_m198, r_m264, r_m340, r_m0, r_m340, r_m340, r_m340, r_m340, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m214, r_m316, r_m46, r_m295, r_m163, r_m156, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m235, r_m338, r_m122, r_m306, r_m148, r_m146, r_m146, r_m146, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m145, r_m156, r_m0, r_m156, r_m159, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m159, r_m159, r_m299, r_m340, r_m0, r_m34, r_m50, r_m38, r_m0, r_m0, r_m0, r_m38, r_m0, r_m0, r_m0, r_m38, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s4 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m340, r_m340, r_m159, r_m159, r_m299, r_m340, r_m0, r_m34, r_m50, r_m44, r_m299, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m146, r_m146, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m159, r_m0, r_m0, r_m0, r_m159, r_m0, r_m146, r_m146, r_m0, r_m0, r_m0, r_m160, r_m160, r_m298, r_m340, r_m0, r_m34, r_m50, r_m38, r_m11, r_m16, r_m11, r_m39, r_m0, r_m0, r_m0, r_m39, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s5 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m159, r_m146, r_m0, r_m237, r_m124, r_m193, r_m340, r_m340, r_m340, r_m160, r_m160, r_m298, r_m340, r_m0, r_m34, r_m50, r_m44, r_m299, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m11, r_m16, r_m14, r_m200, r_m194, r_m0, r_m0, r_m0, r_m0, r_m0, r_m194, r_m340, r_m0, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m159, r_m0, r_m0, r_m0, r_m159, r_m146, r_m0, r_m146, r_m0, r_m194, r_m194, r_m160, r_m202, r_m249, r_m340, r_m0, r_m34, r_m50, r_m38, r_m11, r_m16, r_m11, r_m39, r_m87, r_m138, r_m100, r_m101, r_m61, r_m80, r_m340, r_m0, r_m0]

private def r_s6 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m159, r_m146, r_m194, r_m237, r_m124, r_m193, r_m340, r_m340, r_m340, r_m160, r_m202, r_m249, r_m340, r_m0, r_m34, r_m50, r_m44, r_m299, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m11, r_m16, r_m14, r_m200, r_m0, r_m87, r_m138, r_m130, r_m275, r_m249, r_m249, r_m340, r_m0, r_m211, r_m313, r_m27, r_m301, r_m155, r_m151, r_m0, r_m249, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m159, r_m0, r_m0, r_m0, r_m159, r_m146, r_m249, r_m253, r_m194, r_m0, r_m194, r_m267, r_m340, r_m0, r_m0, r_m340, r_m34, r_m50, r_m38, r_m212, r_m314, r_m250, r_m251, r_m87, r_m138, r_m100, r_m252, r_m150, r_m320, r_m340, r_m0, r_m0]

private def r_s7 : List Nat := [r_m0, r_m0, r_m0, r_m0, r_m159, r_m253, r_m194, r_m237, r_m124, r_m193, r_m340, r_m340, r_m340, r_m267, r_m340, r_m0, r_m0, r_m340, r_m34, r_m50, r_m44, r_m299, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m0, r_m1, r_m3, r_m2, r_m152, r_m304, r_m0, r_m143, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m212, r_m314, r_m188, r_m307, r_m0, r_m87, r_m138, r_m130, r_m275, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m159, r_m159, r_m0, r_m159, r_m159, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s8 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m340, r_m340, r_m340, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m0, r_m0, r_m0, r_m0, r_m147, r_m147, r_m147, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m147, r_m147, r_m307, r_m340, r_m0, r_m12, r_m17, r_m13, r_m0, r_m0, r_m0, r_m13, r_m0, r_m0, r_m0, r_m13, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s9 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m147, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m147, r_m147, r_m307, r_m340, r_m0, r_m12, r_m17, r_m15, r_m200, r_m202, r_m249, r_m340, r_m0, r_m340, r_m340, r_m340, r_m340, r_m0, r_m0, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m211, r_m313, r_m27, r_m301, r_m155, r_m151, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m234, r_m337, r_m121, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m0, r_m340, r_m147, r_m151, r_m0, r_m151, r_m154, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m154, r_m154, r_m302, r_m340, r_m0, r_m20, r_m31, r_m22, r_m0, r_m0, r_m0, r_m22, r_m0, r_m0, r_m0, r_m22, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s10 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m154, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m154, r_m154, r_m302, r_m340, r_m0, r_m20, r_m31, r_m26, r_m302, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m232, r_m335, r_m118, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m340, r_m340, r_m154, r_m0, r_m0, r_m0, r_m154, r_m0, r_m143, r_m143, r_m0, r_m0, r_m0, r_m155, r_m155, r_m301, r_m340, r_m0, r_m20, r_m31, r_m22, r_m1, r_m3, r_m1, r_m23, r_m0, r_m0, r_m0, r_m23, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s11 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m154, r_m143, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m155, r_m155, r_m301, r_m340, r_m0, r_m20, r_m31, r_m26, r_m302, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m1, r_m3, r_m2, r_m152, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m231, r_m334, r_m117, r_m295, r_m163, r_m156, r_m156, r_m156, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m340, r_m340, r_m154, r_m0, r_m0, r_m0, r_m154, r_m143, r_m156, r_m157, r_m0, r_m0, r_m0, r_m163, r_m163, r_m295, r_m340, r_m0, r_m20, r_m31, r_m22, r_m33, r_m49, r_m36, r_m37, r_m0, r_m0, r_m0, r_m37, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s12 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m154, r_m157, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m163, r_m163, r_m295, r_m340, r_m0, r_m20, r_m31, r_m26, r_m302, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m33, r_m49, r_m43, r_m280, r_m279, r_m0, r_m0, r_m0, r_m0, r_m0, r_m279, r_m340, r_m0, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m340, r_m340, r_m154, r_m0, r_m0, r_m0, r_m154, r_m157, r_m0, r_m157, r_m0, r_m279, r_m279, r_m163, r_m281, r_m175, r_m340, r_m0, r_m20, r_m31, r_m22, r_m33, r_m49, r_m36, r_m37, r_m219, r_m322, r_m276, r_m277, r_m178, r_m322, r_m340, r_m0, r_m0]

private def r_s13 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m154, r_m157, r_m279, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m163, r_m281, r_m175, r_m340, r_m0, r_m20, r_m31, r_m26, r_m302, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m33, r_m49, r_m43, r_m280, r_m0, r_m219, r_m322, r_m191, r_m293, r_m169, r_m169, r_m340, r_m0, r_m65, r_m80, r_m75, r_m289, r_m168, r_m164, r_m0, r_m169, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m340, r_m340, r_m154, r_m0, r_m0, r_m0, r_m154, r_m157, r_m169, r_m172, r_m279, r_m0, r_m279, r_m174, r_m294, r_m164, r_m340, r_m0, r_m20, r_m31, r_m22, r_m64, r_m79, r_m67, r_m69, r_m219, r_m322, r_m276, r_m278, r_m178, r_m322, r_m340, r_m0, r_m0]

private def r_s14 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m154, r_m172, r_m279, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m174, r_m294, r_m164, r_m340, r_m0, r_m20, r_m31, r_m26, r_m302, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m340, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m64, r_m79, r_m72, r_m286, r_m164, r_m219, r_m322, r_m191, r_m293, r_m0, r_m164, r_m340, r_m0, r_m52, r_m59, r_m58, r_m289, r_m168, r_m164, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m159, r_m340, r_m340, r_m154, r_m0, r_m0, r_m0, r_m154, r_m172, r_m0, r_m172, r_m279, r_m164, r_m284, r_m174, r_m340, r_m0, r_m0, r_m340, r_m20, r_m31, r_m22, r_m64, r_m79, r_m67, r_m69, r_m220, r_m323, r_m282, r_m283, r_m178, r_m322, r_m340, r_m0, r_m0]

private def r_s15 : List Nat := [r_m0, r_m340, r_m159, r_m159, r_m154, r_m172, r_m284, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m174, r_m340, r_m0, r_m0, r_m340, r_m20, r_m31, r_m26, r_m302, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m299, r_m230, r_m333, r_m116, r_m306, r_m148, r_m146, r_m340, r_m0, r_m0, r_m0, r_m0, r_m11, r_m16, r_m14, r_m200, r_m262, r_m144, r_m147, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m64, r_m79, r_m72, r_m286, r_m0, r_m220, r_m323, r_m192, r_m293, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m159, r_m146, r_m146, r_m160, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s16 : List Nat := [r_m0, r_m340, r_m159, r_m160, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m298, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m340, r_m340, r_m340, r_m340, r_m340, r_m18, r_m29, r_m24, r_m290, r_m167, r_m158, r_m161, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m160, r_m0, r_m0, r_m0, r_m0, r_m161, r_m161, r_m161, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m161, r_m161, r_m297, r_m340, r_m0, r_m35, r_m51, r_m40, r_m0, r_m0, r_m0, r_m40, r_m0, r_m0, r_m0, r_m40, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s17 : List Nat := [r_m0, r_m340, r_m159, r_m160, r_m161, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m161, r_m161, r_m297, r_m340, r_m0, r_m35, r_m51, r_m45, r_m297, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m298, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m340, r_m340, r_m0, r_m0, r_m0, r_m18, r_m29, r_m24, r_m290, r_m167, r_m158, r_m161, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m228, r_m331, r_m114, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m160, r_m340, r_m340, r_m161, r_m0, r_m0, r_m0, r_m161, r_m0, r_m143, r_m143, r_m0, r_m0, r_m0, r_m162, r_m162, r_m296, r_m340, r_m0, r_m35, r_m51, r_m40, r_m1, r_m3, r_m1, r_m41, r_m0, r_m0, r_m0, r_m41, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s18 : List Nat := [r_m0, r_m340, r_m159, r_m160, r_m161, r_m143, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m162, r_m162, r_m296, r_m340, r_m0, r_m35, r_m51, r_m45, r_m297, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m298, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m340, r_m340, r_m0, r_m0, r_m0, r_m18, r_m29, r_m24, r_m290, r_m167, r_m158, r_m161, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m1, r_m3, r_m2, r_m152, r_m146, r_m0, r_m0, r_m0, r_m0, r_m0, r_m146, r_m340, r_m0, r_m227, r_m330, r_m113, r_m306, r_m148, r_m146, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m160, r_m340, r_m340, r_m161, r_m0, r_m0, r_m0, r_m161, r_m143, r_m0, r_m143, r_m0, r_m146, r_m146, r_m162, r_m163, r_m295, r_m340, r_m0, r_m35, r_m51, r_m40, r_m1, r_m3, r_m1, r_m41, r_m11, r_m16, r_m11, r_m42, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s19 : List Nat := [r_m0, r_m340, r_m159, r_m160, r_m161, r_m143, r_m146, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m162, r_m163, r_m295, r_m340, r_m0, r_m35, r_m51, r_m45, r_m297, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m298, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m340, r_m340, r_m0, r_m0, r_m0, r_m18, r_m29, r_m24, r_m290, r_m167, r_m158, r_m161, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m1, r_m3, r_m2, r_m152, r_m0, r_m11, r_m16, r_m14, r_m200, r_m194, r_m194, r_m340, r_m0, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m0, r_m194, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m160, r_m340, r_m340, r_m161, r_m0, r_m0, r_m0, r_m161, r_m143, r_m194, r_m195, r_m146, r_m0, r_m146, r_m205, r_m207, r_m238, r_m340, r_m0, r_m35, r_m51, r_m40, r_m88, r_m139, r_m102, r_m103, r_m11, r_m16, r_m11, r_m104, r_m61, r_m80, r_m340, r_m0, r_m0]

private def r_s20 : List Nat := [r_m0, r_m340, r_m159, r_m160, r_m161, r_m195, r_m146, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m205, r_m207, r_m238, r_m340, r_m0, r_m35, r_m51, r_m45, r_m297, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m298, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m340, r_m340, r_m0, r_m0, r_m0, r_m18, r_m29, r_m24, r_m290, r_m167, r_m158, r_m161, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m88, r_m139, r_m131, r_m275, r_m238, r_m11, r_m16, r_m14, r_m200, r_m0, r_m238, r_m340, r_m0, r_m208, r_m310, r_m0, r_m0, r_m340, r_m238, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m160, r_m340, r_m340, r_m161, r_m0, r_m0, r_m0, r_m161, r_m195, r_m0, r_m195, r_m146, r_m238, r_m247, r_m205, r_m340, r_m0, r_m0, r_m340, r_m35, r_m51, r_m40, r_m88, r_m139, r_m102, r_m103, r_m210, r_m312, r_m245, r_m246, r_m61, r_m80, r_m340, r_m0, r_m0]

private def r_s21 : List Nat := [r_m0, r_m340, r_m159, r_m160, r_m161, r_m195, r_m247, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m205, r_m340, r_m0, r_m0, r_m340, r_m35, r_m51, r_m45, r_m297, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m298, r_m229, r_m332, r_m115, r_m301, r_m155, r_m151, r_m340, r_m0, r_m0, r_m0, r_m0, r_m18, r_m29, r_m24, r_m290, r_m167, r_m158, r_m161, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m88, r_m139, r_m131, r_m275, r_m0, r_m210, r_m312, r_m187, r_m204, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m159, r_m151, r_m151, r_m163, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s22 : List Nat := [r_m0, r_m340, r_m159, r_m163, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m295, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m340, r_m340, r_m340, r_m340, r_m340, r_m52, r_m59, r_m56, r_m170, r_m288, r_m157, r_m165, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m163, r_m0, r_m0, r_m0, r_m0, r_m165, r_m165, r_m165, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m165, r_m165, r_m292, r_m340, r_m0, r_m53, r_m60, r_m54, r_m0, r_m0, r_m0, r_m54, r_m0, r_m0, r_m0, r_m54, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s23 : List Nat := [r_m0, r_m340, r_m159, r_m163, r_m165, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m165, r_m165, r_m292, r_m340, r_m0, r_m53, r_m60, r_m57, r_m292, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m295, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m340, r_m340, r_m0, r_m0, r_m0, r_m52, r_m59, r_m56, r_m170, r_m288, r_m157, r_m165, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m225, r_m328, r_m111, r_m308, r_m145, r_m144, r_m144, r_m144, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m163, r_m340, r_m340, r_m165, r_m0, r_m0, r_m0, r_m165, r_m0, r_m144, r_m144, r_m0, r_m0, r_m0, r_m166, r_m166, r_m291, r_m340, r_m0, r_m53, r_m60, r_m54, r_m4, r_m9, r_m4, r_m55, r_m0, r_m0, r_m0, r_m55, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s24 : List Nat := [r_m0, r_m340, r_m159, r_m163, r_m165, r_m144, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m166, r_m166, r_m291, r_m340, r_m0, r_m53, r_m60, r_m57, r_m292, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m295, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m340, r_m340, r_m0, r_m0, r_m0, r_m52, r_m59, r_m56, r_m170, r_m288, r_m157, r_m165, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m4, r_m9, r_m7, r_m194, r_m183, r_m0, r_m0, r_m0, r_m0, r_m0, r_m183, r_m340, r_m0, r_m224, r_m327, r_m110, r_m306, r_m148, r_m146, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m163, r_m340, r_m340, r_m165, r_m0, r_m0, r_m0, r_m165, r_m144, r_m0, r_m144, r_m0, r_m183, r_m183, r_m166, r_m201, r_m253, r_m340, r_m0, r_m53, r_m60, r_m54, r_m4, r_m9, r_m4, r_m55, r_m86, r_m137, r_m98, r_m99, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s25 : List Nat := [r_m0, r_m340, r_m159, r_m163, r_m165, r_m144, r_m183, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m166, r_m201, r_m253, r_m340, r_m0, r_m53, r_m60, r_m57, r_m292, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m295, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m340, r_m340, r_m0, r_m0, r_m0, r_m52, r_m59, r_m56, r_m170, r_m288, r_m157, r_m165, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m4, r_m9, r_m7, r_m194, r_m0, r_m86, r_m137, r_m129, r_m270, r_m253, r_m253, r_m340, r_m0, r_m212, r_m314, r_m28, r_m306, r_m148, r_m146, r_m0, r_m253, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m163, r_m340, r_m340, r_m165, r_m0, r_m0, r_m0, r_m165, r_m144, r_m253, r_m262, r_m183, r_m0, r_m183, r_m271, r_m340, r_m0, r_m0, r_m340, r_m53, r_m60, r_m54, r_m213, r_m315, r_m254, r_m255, r_m86, r_m137, r_m98, r_m261, r_m149, r_m313, r_m340, r_m0, r_m0]

private def r_s26 : List Nat := [r_m0, r_m340, r_m159, r_m163, r_m165, r_m262, r_m183, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m271, r_m340, r_m0, r_m0, r_m340, r_m53, r_m60, r_m57, r_m292, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m295, r_m226, r_m329, r_m112, r_m289, r_m168, r_m164, r_m340, r_m0, r_m0, r_m0, r_m0, r_m52, r_m59, r_m56, r_m170, r_m288, r_m157, r_m165, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m213, r_m315, r_m189, r_m307, r_m0, r_m86, r_m137, r_m129, r_m270, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m159, r_m164, r_m164, r_m168, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s27 : List Nat := [r_m0, r_m340, r_m159, r_m168, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m289, r_m223, r_m326, r_m109, r_m279, r_m176, r_m169, r_m340, r_m340, r_m340, r_m340, r_m340, r_m62, r_m77, r_m70, r_m269, r_m184, r_m157, r_m172, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m168, r_m0, r_m0, r_m0, r_m0, r_m172, r_m172, r_m172, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m172, r_m172, r_m286, r_m340, r_m0, r_m64, r_m79, r_m67, r_m0, r_m0, r_m0, r_m67, r_m0, r_m0, r_m0, r_m67, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s28 : List Nat := [r_m0, r_m340, r_m159, r_m168, r_m172, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m172, r_m172, r_m286, r_m340, r_m0, r_m64, r_m79, r_m72, r_m286, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m289, r_m223, r_m326, r_m109, r_m279, r_m176, r_m169, r_m340, r_m340, r_m0, r_m0, r_m0, r_m62, r_m77, r_m70, r_m269, r_m184, r_m157, r_m172, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m222, r_m325, r_m108, r_m308, r_m145, r_m144, r_m144, r_m144, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m168, r_m340, r_m340, r_m172, r_m0, r_m0, r_m0, r_m172, r_m0, r_m144, r_m144, r_m0, r_m0, r_m0, r_m173, r_m173, r_m285, r_m340, r_m0, r_m64, r_m79, r_m67, r_m4, r_m9, r_m4, r_m68, r_m0, r_m0, r_m0, r_m68, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s29 : List Nat := [r_m0, r_m340, r_m159, r_m168, r_m172, r_m144, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m173, r_m173, r_m285, r_m340, r_m0, r_m64, r_m79, r_m72, r_m286, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m289, r_m223, r_m326, r_m109, r_m279, r_m176, r_m169, r_m340, r_m340, r_m0, r_m0, r_m0, r_m62, r_m77, r_m70, r_m269, r_m184, r_m157, r_m172, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m4, r_m9, r_m7, r_m194, r_m180, r_m0, r_m0, r_m0, r_m0, r_m0, r_m180, r_m340, r_m0, r_m221, r_m324, r_m107, r_m306, r_m148, r_m146, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m168, r_m340, r_m340, r_m172, r_m0, r_m0, r_m0, r_m172, r_m144, r_m0, r_m144, r_m0, r_m180, r_m180, r_m173, r_m201, r_m253, r_m340, r_m0, r_m64, r_m79, r_m67, r_m4, r_m9, r_m4, r_m68, r_m84, r_m135, r_m93, r_m94, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s30 : List Nat := [r_m0, r_m340, r_m159, r_m168, r_m172, r_m144, r_m180, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m173, r_m201, r_m253, r_m340, r_m0, r_m64, r_m79, r_m72, r_m286, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m289, r_m223, r_m326, r_m109, r_m279, r_m176, r_m169, r_m340, r_m340, r_m0, r_m0, r_m0, r_m62, r_m77, r_m70, r_m269, r_m184, r_m157, r_m172, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m4, r_m9, r_m7, r_m194, r_m0, r_m84, r_m135, r_m127, r_m273, r_m253, r_m253, r_m340, r_m0, r_m212, r_m314, r_m28, r_m306, r_m148, r_m146, r_m0, r_m253, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m168, r_m340, r_m340, r_m172, r_m0, r_m0, r_m0, r_m172, r_m144, r_m253, r_m262, r_m180, r_m0, r_m180, r_m274, r_m340, r_m0, r_m0, r_m340, r_m64, r_m79, r_m67, r_m213, r_m315, r_m254, r_m256, r_m84, r_m135, r_m93, r_m257, r_m149, r_m313, r_m340, r_m0, r_m0]

private def r_s31 : List Nat := [r_m0, r_m340, r_m159, r_m168, r_m172, r_m262, r_m180, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m274, r_m340, r_m0, r_m0, r_m340, r_m64, r_m79, r_m72, r_m286, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m289, r_m223, r_m326, r_m109, r_m279, r_m176, r_m169, r_m340, r_m0, r_m0, r_m0, r_m0, r_m62, r_m77, r_m70, r_m269, r_m184, r_m157, r_m172, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m213, r_m315, r_m189, r_m307, r_m0, r_m84, r_m135, r_m127, r_m273, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m159, r_m169, r_m169, r_m176, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s32 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m340, r_m340, r_m340, r_m340, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m176, r_m0, r_m0, r_m0, r_m0, r_m179, r_m179, r_m179, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m179, r_m179, r_m275, r_m340, r_m0, r_m83, r_m134, r_m92, r_m0, r_m0, r_m0, r_m92, r_m0, r_m0, r_m0, r_m92, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s33 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m179, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m179, r_m179, r_m275, r_m340, r_m0, r_m83, r_m134, r_m126, r_m266, r_m281, r_m175, r_m340, r_m0, r_m340, r_m340, r_m340, r_m340, r_m0, r_m0, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m340, r_m0, r_m0, r_m0, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m65, r_m80, r_m75, r_m289, r_m168, r_m164, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m218, r_m321, r_m76, r_m308, r_m145, r_m144, r_m144, r_m144, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m176, r_m0, r_m340, r_m179, r_m164, r_m0, r_m164, r_m181, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m181, r_m181, r_m273, r_m340, r_m0, r_m85, r_m136, r_m95, r_m0, r_m0, r_m0, r_m95, r_m0, r_m0, r_m0, r_m95, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s34 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m181, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m181, r_m181, r_m273, r_m340, r_m0, r_m85, r_m136, r_m128, r_m273, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m340, r_m0, r_m0, r_m0, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m217, r_m319, r_m74, r_m308, r_m145, r_m144, r_m144, r_m144, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m176, r_m340, r_m340, r_m181, r_m0, r_m0, r_m0, r_m181, r_m0, r_m144, r_m144, r_m0, r_m0, r_m0, r_m182, r_m182, r_m272, r_m340, r_m0, r_m85, r_m136, r_m95, r_m4, r_m9, r_m4, r_m96, r_m0, r_m0, r_m0, r_m96, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s35 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m181, r_m144, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m182, r_m182, r_m272, r_m340, r_m0, r_m85, r_m136, r_m128, r_m273, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m340, r_m0, r_m0, r_m0, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m4, r_m9, r_m7, r_m194, r_m169, r_m0, r_m0, r_m0, r_m0, r_m0, r_m169, r_m340, r_m0, r_m216, r_m318, r_m73, r_m306, r_m148, r_m146, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m176, r_m340, r_m340, r_m181, r_m0, r_m0, r_m0, r_m181, r_m144, r_m0, r_m144, r_m0, r_m169, r_m169, r_m182, r_m196, r_m265, r_m340, r_m0, r_m85, r_m136, r_m95, r_m4, r_m9, r_m4, r_m96, r_m62, r_m77, r_m62, r_m97, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s36 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m181, r_m144, r_m169, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m182, r_m196, r_m265, r_m340, r_m0, r_m85, r_m136, r_m128, r_m273, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m340, r_m0, r_m0, r_m0, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m4, r_m9, r_m7, r_m194, r_m0, r_m62, r_m77, r_m70, r_m269, r_m253, r_m253, r_m340, r_m0, r_m215, r_m317, r_m47, r_m306, r_m148, r_m146, r_m0, r_m253, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m176, r_m340, r_m340, r_m181, r_m0, r_m0, r_m0, r_m181, r_m144, r_m253, r_m262, r_m169, r_m0, r_m169, r_m287, r_m300, r_m156, r_m340, r_m0, r_m85, r_m136, r_m95, r_m213, r_m315, r_m254, r_m258, r_m62, r_m77, r_m62, r_m259, r_m149, r_m313, r_m340, r_m0, r_m0]

private def r_s37 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m181, r_m262, r_m169, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m287, r_m300, r_m156, r_m340, r_m0, r_m85, r_m136, r_m128, r_m273, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m340, r_m0, r_m0, r_m0, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m213, r_m315, r_m189, r_m307, r_m156, r_m62, r_m77, r_m70, r_m269, r_m0, r_m156, r_m340, r_m0, r_m32, r_m48, r_m46, r_m295, r_m163, r_m156, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m176, r_m340, r_m340, r_m181, r_m0, r_m0, r_m0, r_m181, r_m262, r_m0, r_m262, r_m169, r_m156, r_m171, r_m287, r_m340, r_m0, r_m0, r_m340, r_m85, r_m136, r_m95, r_m213, r_m315, r_m254, r_m258, r_m63, r_m78, r_m66, r_m260, r_m149, r_m313, r_m340, r_m0, r_m0]

private def r_s38 : List Nat := [r_m0, r_m340, r_m159, r_m176, r_m181, r_m262, r_m171, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m287, r_m340, r_m0, r_m0, r_m340, r_m85, r_m136, r_m128, r_m273, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m279, r_m219, r_m322, r_m106, r_m238, r_m207, r_m177, r_m340, r_m0, r_m0, r_m0, r_m0, r_m82, r_m133, r_m125, r_m266, r_m195, r_m143, r_m179, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m213, r_m315, r_m189, r_m307, r_m0, r_m63, r_m78, r_m71, r_m286, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m159, r_m177, r_m177, r_m207, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s39 : List Nat := [r_m0, r_m340, r_m159, r_m207, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m238, r_m208, r_m310, r_m0, r_m0, r_m340, r_m238, r_m340, r_m340, r_m340, r_m340, r_m340, r_m208, r_m310, r_m185, r_m190, r_m268, r_m145, r_m244, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m207, r_m0, r_m0, r_m0, r_m0, r_m244, r_m244, r_m244, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m244, r_m244, r_m206, r_m340, r_m0, r_m209, r_m311, r_m239, r_m0, r_m0, r_m0, r_m239, r_m0, r_m0, r_m0, r_m239, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s40 : List Nat := [r_m0, r_m340, r_m159, r_m207, r_m244, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m244, r_m244, r_m206, r_m340, r_m0, r_m209, r_m311, r_m186, r_m206, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m238, r_m208, r_m310, r_m0, r_m0, r_m340, r_m238, r_m340, r_m340, r_m0, r_m0, r_m0, r_m208, r_m310, r_m185, r_m190, r_m268, r_m145, r_m244, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m91, r_m142, r_m122, r_m306, r_m148, r_m146, r_m146, r_m146, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m207, r_m340, r_m340, r_m244, r_m0, r_m0, r_m0, r_m244, r_m0, r_m146, r_m146, r_m0, r_m0, r_m0, r_m248, r_m248, r_m203, r_m340, r_m0, r_m209, r_m311, r_m239, r_m11, r_m16, r_m11, r_m240, r_m0, r_m0, r_m0, r_m240, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s41 : List Nat := [r_m0, r_m340, r_m159, r_m207, r_m244, r_m146, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m248, r_m248, r_m203, r_m340, r_m0, r_m209, r_m311, r_m186, r_m206, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m238, r_m208, r_m310, r_m0, r_m0, r_m340, r_m238, r_m340, r_m340, r_m0, r_m0, r_m0, r_m208, r_m310, r_m185, r_m190, r_m268, r_m145, r_m244, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m11, r_m16, r_m14, r_m200, r_m199, r_m0, r_m0, r_m0, r_m0, r_m0, r_m199, r_m340, r_m0, r_m90, r_m141, r_m120, r_m301, r_m155, r_m151, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m207, r_m340, r_m340, r_m244, r_m0, r_m0, r_m0, r_m244, r_m146, r_m0, r_m146, r_m0, r_m199, r_m199, r_m248, r_m305, r_m151, r_m340, r_m0, r_m209, r_m311, r_m239, r_m11, r_m16, r_m11, r_m240, r_m89, r_m140, r_m105, r_m242, r_m81, r_m140, r_m340, r_m0, r_m0]

private def r_s42 : List Nat := [r_m0, r_m340, r_m159, r_m207, r_m244, r_m146, r_m199, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m248, r_m305, r_m151, r_m340, r_m0, r_m209, r_m311, r_m186, r_m206, r_m340, r_m0, r_m0, r_m0, r_m340, r_m340, r_m340, r_m0, r_m340, r_m340, r_m238, r_m208, r_m310, r_m0, r_m0, r_m340, r_m238, r_m340, r_m340, r_m0, r_m0, r_m0, r_m208, r_m310, r_m185, r_m190, r_m268, r_m145, r_m244, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m11, r_m16, r_m14, r_m200, r_m0, r_m89, r_m140, r_m132, r_m309, r_m151, r_m151, r_m340, r_m0, r_m18, r_m29, r_m27, r_m301, r_m155, r_m151, r_m0, r_m151, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m207, r_m340, r_m340, r_m244, r_m0, r_m0, r_m0, r_m244, r_m146, r_m151, r_m152, r_m199, r_m0, r_m199, r_m263, r_m340, r_m0, r_m0, r_m340, r_m209, r_m311, r_m239, r_m19, r_m30, r_m21, r_m241, r_m89, r_m140, r_m105, r_m243, r_m81, r_m140, r_m340, r_m0, r_m0]

private def r_s43 : List Nat := [r_m0, r_m340, r_m159, r_m207, r_m244, r_m152, r_m199, r_m237, r_m124, r_m193, r_m340, r_m0, r_m340, r_m263, r_m340, r_m0, r_m0, r_m340, r_m209, r_m311, r_m186, r_m206, r_m340, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m0, r_m340, r_m0, r_m238, r_m208, r_m310, r_m0, r_m0, r_m340, r_m238, r_m340, r_m0, r_m0, r_m0, r_m0, r_m208, r_m310, r_m185, r_m190, r_m268, r_m145, r_m244, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m19, r_m30, r_m25, r_m302, r_m0, r_m89, r_m140, r_m132, r_m309, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m340, r_m0, r_m340, r_m0, r_m159, r_m238, r_m238, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

private def r_s44 : List Nat := [r_m0, r_m340, r_m159, r_m340, r_m0, r_m0, r_m0, r_m237, r_m124, r_m193, r_m340, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m159, r_m159, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m237, r_m340, r_m124, r_m309, r_m143, r_m143, r_m143, r_m143, r_m340, r_m0, r_m0, r_m0, r_m159, r_m0, r_m0, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m340, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m0, r_m340, r_m0]

set_option maxHeartbeats 8000000 in
private theorem r_step0 : round 9 2 58046486794 rules r_s0 = r_s1 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step1 : round 9 2 58046486794 rules r_s1 = r_s2 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step2 : round 9 2 58046486794 rules r_s2 = r_s3 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step3 : round 9 2 58046486794 rules r_s3 = r_s4 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step4 : round 9 2 58046486794 rules r_s4 = r_s5 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step5 : round 9 2 58046486794 rules r_s5 = r_s6 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step6 : round 9 2 58046486794 rules r_s6 = r_s7 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step7 : round 9 2 58046486794 rules r_s7 = r_s8 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step8 : round 9 2 58046486794 rules r_s8 = r_s9 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step9 : round 9 2 58046486794 rules r_s9 = r_s10 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step10 : round 9 2 58046486794 rules r_s10 = r_s11 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step11 : round 9 2 58046486794 rules r_s11 = r_s12 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step12 : round 9 2 58046486794 rules r_s12 = r_s13 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step13 : round 9 2 58046486794 rules r_s13 = r_s14 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step14 : round 9 2 58046486794 rules r_s14 = r_s15 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step15 : round 9 2 58046486794 rules r_s15 = r_s16 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step16 : round 9 2 58046486794 rules r_s16 = r_s17 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step17 : round 9 2 58046486794 rules r_s17 = r_s18 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step18 : round 9 2 58046486794 rules r_s18 = r_s19 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step19 : round 9 2 58046486794 rules r_s19 = r_s20 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step20 : round 9 2 58046486794 rules r_s20 = r_s21 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step21 : round 9 2 58046486794 rules r_s21 = r_s22 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step22 : round 9 2 58046486794 rules r_s22 = r_s23 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step23 : round 9 2 58046486794 rules r_s23 = r_s24 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step24 : round 9 2 58046486794 rules r_s24 = r_s25 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step25 : round 9 2 58046486794 rules r_s25 = r_s26 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step26 : round 9 2 58046486794 rules r_s26 = r_s27 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step27 : round 9 2 58046486794 rules r_s27 = r_s28 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step28 : round 9 2 58046486794 rules r_s28 = r_s29 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step29 : round 9 2 58046486794 rules r_s29 = r_s30 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step30 : round 9 2 58046486794 rules r_s30 = r_s31 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step31 : round 9 2 58046486794 rules r_s31 = r_s32 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step32 : round 9 2 58046486794 rules r_s32 = r_s33 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step33 : round 9 2 58046486794 rules r_s33 = r_s34 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step34 : round 9 2 58046486794 rules r_s34 = r_s35 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step35 : round 9 2 58046486794 rules r_s35 = r_s36 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step36 : round 9 2 58046486794 rules r_s36 = r_s37 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step37 : round 9 2 58046486794 rules r_s37 = r_s38 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step38 : round 9 2 58046486794 rules r_s38 = r_s39 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step39 : round 9 2 58046486794 rules r_s39 = r_s40 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step40 : round 9 2 58046486794 rules r_s40 = r_s41 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step41 : round 9 2 58046486794 rules r_s41 = r_s42 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step42 : round 9 2 58046486794 rules r_s42 = r_s43 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step43 : round 9 2 58046486794 rules r_s43 = r_s44 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem r_step44 : round 9 2 58046486794 rules r_s44 = r_s44 := by decide +kernel

private theorem r_stopped : iter 9 2 58046486794 rules 9720 r_s0 = r_s44 := by
  calc
    iter 9 2 58046486794 rules 9720 r_s0 = iter 9 2 58046486794 rules 9719 r_s1 := advance r_step0
    _ = iter 9 2 58046486794 rules 9718 r_s2 := advance r_step1
    _ = iter 9 2 58046486794 rules 9717 r_s3 := advance r_step2
    _ = iter 9 2 58046486794 rules 9716 r_s4 := advance r_step3
    _ = iter 9 2 58046486794 rules 9715 r_s5 := advance r_step4
    _ = iter 9 2 58046486794 rules 9714 r_s6 := advance r_step5
    _ = iter 9 2 58046486794 rules 9713 r_s7 := advance r_step6
    _ = iter 9 2 58046486794 rules 9712 r_s8 := advance r_step7
    _ = iter 9 2 58046486794 rules 9711 r_s9 := advance r_step8
    _ = iter 9 2 58046486794 rules 9710 r_s10 := advance r_step9
    _ = iter 9 2 58046486794 rules 9709 r_s11 := advance r_step10
    _ = iter 9 2 58046486794 rules 9708 r_s12 := advance r_step11
    _ = iter 9 2 58046486794 rules 9707 r_s13 := advance r_step12
    _ = iter 9 2 58046486794 rules 9706 r_s14 := advance r_step13
    _ = iter 9 2 58046486794 rules 9705 r_s15 := advance r_step14
    _ = iter 9 2 58046486794 rules 9704 r_s16 := advance r_step15
    _ = iter 9 2 58046486794 rules 9703 r_s17 := advance r_step16
    _ = iter 9 2 58046486794 rules 9702 r_s18 := advance r_step17
    _ = iter 9 2 58046486794 rules 9701 r_s19 := advance r_step18
    _ = iter 9 2 58046486794 rules 9700 r_s20 := advance r_step19
    _ = iter 9 2 58046486794 rules 9699 r_s21 := advance r_step20
    _ = iter 9 2 58046486794 rules 9698 r_s22 := advance r_step21
    _ = iter 9 2 58046486794 rules 9697 r_s23 := advance r_step22
    _ = iter 9 2 58046486794 rules 9696 r_s24 := advance r_step23
    _ = iter 9 2 58046486794 rules 9695 r_s25 := advance r_step24
    _ = iter 9 2 58046486794 rules 9694 r_s26 := advance r_step25
    _ = iter 9 2 58046486794 rules 9693 r_s27 := advance r_step26
    _ = iter 9 2 58046486794 rules 9692 r_s28 := advance r_step27
    _ = iter 9 2 58046486794 rules 9691 r_s29 := advance r_step28
    _ = iter 9 2 58046486794 rules 9690 r_s30 := advance r_step29
    _ = iter 9 2 58046486794 rules 9689 r_s31 := advance r_step30
    _ = iter 9 2 58046486794 rules 9688 r_s32 := advance r_step31
    _ = iter 9 2 58046486794 rules 9687 r_s33 := advance r_step32
    _ = iter 9 2 58046486794 rules 9686 r_s34 := advance r_step33
    _ = iter 9 2 58046486794 rules 9685 r_s35 := advance r_step34
    _ = iter 9 2 58046486794 rules 9684 r_s36 := advance r_step35
    _ = iter 9 2 58046486794 rules 9683 r_s37 := advance r_step36
    _ = iter 9 2 58046486794 rules 9682 r_s38 := advance r_step37
    _ = iter 9 2 58046486794 rules 9681 r_s39 := advance r_step38
    _ = iter 9 2 58046486794 rules 9680 r_s40 := advance r_step39
    _ = iter 9 2 58046486794 rules 9679 r_s41 := advance r_step40
    _ = iter 9 2 58046486794 rules 9678 r_s42 := advance r_step41
    _ = iter 9 2 58046486794 rules 9677 r_s43 := advance r_step42
    _ = iter 9 2 58046486794 rules 9676 r_s44 := advance r_step43
    _ = r_s44 := fixed r_step44 _

private theorem r_output_at_stop : (getRel r_s44 120 == 2 ^ (9 ^ 2) - 1) = false := by decide +kernel

private theorem r_clock_ok : 120 * 9 ^ 2 = 9720 := rfl

private theorem r_length_ok : rules.length = 120 := rfl

private theorem r_init_ok : (rules.map fun _ => (0 : Nat)) = r_s0 := rfl

private theorem rejects : answer 9 2 58046486794 rules = false :=
  answer_from_trace r_length_ok r_clock_ok r_init_ok r_stopped r_output_at_stop

private def a_m0 : Nat := 0
private def a_m1 : Nat := 1
private def a_m2 : Nat := 12
private def a_m3 : Nat := 511
private def a_m4 : Nat := 1024
private def a_m5 : Nat := 1025
private def a_m6 : Nat := 1539
private def a_m7 : Nat := 114688
private def a_m8 : Nat := 114700
private def a_m9 : Nat := 261632
private def a_m10 : Nat := 262143
private def a_m11 : Nat := 1048576
private def a_m12 : Nat := 1049600
private def a_m13 : Nat := 1575936
private def a_m14 : Nat := 63176704
private def a_m15 : Nat := 63291392
private def a_m16 : Nat := 133955584
private def a_m17 : Nat := 134217216
private def a_m18 : Nat := 1073741824
private def a_m19 : Nat := 1074791424
private def a_m20 : Nat := 1882725376
private def a_m21 : Nat := 1882725377
private def a_m22 : Nat := 55968792576
private def a_m23 : Nat := 56032083968
private def a_m24 : Nat := 66571993088
private def a_m25 : Nat := 66704113664
private def a_m26 : Nat := 68585259008
private def a_m27 : Nat := 68719476224
private def a_m28 : Nat := 1099511627777
private def a_m29 : Nat := 1099511628801
private def a_m30 : Nat := 1100585370624
private def a_m31 : Nat := 1168231104529
private def a_m32 : Nat := 1170113829905
private def a_m33 : Nat := 1305670067731
private def a_m34 : Nat := 1305671116307
private def a_m35 : Nat := 1790196069376
private def a_m36 : Nat := 1790196069377
private def a_m37 : Nat := 1790197117953
private def a_m38 : Nat := 26663156973580
private def a_m39 : Nat := 26663157088268
private def a_m40 : Nat := 26719125880832
private def a_m41 : Nat := 32985348833280
private def a_m42 : Nat := 33051920826368
private def a_m43 : Nat := 33052052946944
private def a_m44 : Nat := 35115652612607
private def a_m45 : Nat := 35115652874239
private def a_m46 : Nat := 35184238132736
private def a_m47 : Nat := 1125899906842624
private def a_m48 : Nat := 1126999418470401
private def a_m49 : Nat := 1727401486712881
private def a_m50 : Nat := 1727401486713905
private def a_m51 : Nat := 1727403369438257
private def a_m52 : Nat := 11751580277669888
private def a_m53 : Nat := 11778243434643468
private def a_m54 : Nat := 17979214137393152
private def a_m55 : Nat := 18014329790005759
private def a_m56 : Nat := 578712552117108736
private def a_m57 : Nat := 684547143360315392
private def a_m58 : Nat := 684573806517288960
private def a_m59 : Nat := 684573806517288972
private def a_m60 : Nat := 684573862486081536
private def a_m61 : Nat := 1152921504606846976
private def a_m62 : Nat := 1152922604118474752
private def a_m63 : Nat := 1152922604118474753
private def a_m64 : Nat := 1152922605192216576
private def a_m65 : Nat := 1154047404513689600
private def a_m66 : Nat := 1441157378316697600
private def a_m67 : Nat := 1459171845545656401
private def a_m68 : Nat := 1459171845545657425
private def a_m69 : Nat := 1585273127959527424
private def a_m70 : Nat := 6917529027641081856
private def a_m71 : Nat := 6917562079694028800
private def a_m72 : Nat := 6917562079694288896
private def a_m73 : Nat := 6933291626336878592
private def a_m74 : Nat := 6933324678390085632
private def a_m75 : Nat := 9205357638345293824
private def a_m76 : Nat := 9205392753997905920
private def a_m77 : Nat := 9205392753997906431
private def a_m78 : Nat := 9205392822583164928
private def a_m79 : Nat := 9223336852482686976
private def a_m80 : Nat := (1073741824 * 2^40 + 0)
private def a_m81 : Nat := (1073741824 * 2^40 + 1)
private def a_m82 : Nat := (1073742848 * 2^40 + 0)
private def a_m83 : Nat := (1073742848 * 2^40 + 1)
private def a_m84 : Nat := (1074790400 * 2^40 + 0)
private def a_m85 : Nat := (1074791424 * 2^40 + 0)
private def a_m86 : Nat := (1074791424 * 2^40 + 1)
private def a_m87 : Nat := (1082130432 * 2^40 + 129)
private def a_m88 : Nat := (1342182400 * 2^40 + 0)
private def a_m89 : Nat := (1343509509 * 2^40 + 68719477841)
private def a_m90 : Nat := (1350571040 * 2^40 + 161)
private def a_m91 : Nat := (1350571040 * 2^40 + 1185)
private def a_m92 : Nat := (1350571040 * 2^40 + 1576097)
private def a_m93 : Nat := (1351619616 * 2^40 + 1185)
private def a_m94 : Nat := (1351619616 * 2^40 + 1576097)
private def a_m95 : Nat := (1351881765 * 2^40 + 1576097)
private def a_m96 : Nat := (1613758464 * 2^40 + 0)
private def a_m97 : Nat := (1613760035 * 2^40 + 68719477809)
private def a_m98 : Nat := (1882725376 * 2^40 + 0)
private def a_m99 : Nat := (1882725377 * 2^40 + 206159488531)
private def a_m100 : Nat := (1891130400 * 2^40 + 225)
private def a_m101 : Nat := (1891130401 * 2^40 + 690684441825)
private def a_m102 : Nat := (1891130401 * 2^40 + 690685490401)
private def a_m103 : Nat := (2147483648 * 2^40 + 0)
private def a_m104 : Nat := (2147497984 * 2^40 + 66704113664)
private def a_m105 : Nat := (2147497984 * 2^40 + 66704373760)
private def a_m106 : Nat := (2153775104 * 2^40 + 0)
private def a_m107 : Nat := (2153775104 * 2^40 + 66704113664)
private def a_m108 : Nat := (2153775104 * 2^40 + 66704373760)
private def a_m109 : Nat := (2153789440 * 2^40 + 0)
private def a_m110 : Nat := (2153789440 * 2^40 + 132120576)
private def a_m111 : Nat := (2153789440 * 2^40 + 132121086)
private def a_m112 : Nat := (2153789440 * 2^40 + 66571993088)
private def a_m113 : Nat := (2153789440 * 2^40 + 66704113664)
private def a_m114 : Nat := (2153789470 * 2^40 + 0)
private def a_m115 : Nat := (2153789470 * 2^40 + 510)
private def a_m116 : Nat := (2153789470 * 2^40 + 260096)
private def a_m117 : Nat := (2153789470 * 2^40 + 66571993598)
private def a_m118 : Nat := (2153789470 * 2^40 + 66704113664)
private def a_m119 : Nat := (2153789470 * 2^40 + 66704373760)
private def a_m120 : Nat := (2153789470 * 2^40 + 66704374270)
private def a_m121 : Nat := (2399141888 * 2^40 + 0)
private def a_m122 : Nat := (2399141888 * 2^40 + 12)
private def a_m123 : Nat := (2399152576 * 2^40 + 0)
private def a_m124 : Nat := (2399152576 * 2^40 + 12)
private def a_m125 : Nat := (2399764480 * 2^40 + 0)
private def a_m126 : Nat := (2399775168 * 2^40 + 0)
private def a_m127 : Nat := (2399775168 * 2^40 + 12)
private def a_m128 : Nat := (4286578688 * 2^40 + 0)
private def a_m129 : Nat := (4286578688 * 2^40 + 511)
private def a_m130 : Nat := (4286595040 * 2^40 + 0)
private def a_m131 : Nat := (4286595040 * 2^40 + 511)
private def a_m132 : Nat := (4294950912 * 2^40 + 0)
private def a_m133 : Nat := (4294967264 * 2^40 + 0)
private def a_m134 : Nat := (4294967264 * 2^40 + 511)
private def a_m135 : Nat := (4303372320 * 2^40 + 68853957121)
private def a_m136 : Nat := (8606744640 * 2^40 + 137707914242)
private def a_m137 : Nat := (12910116960 * 2^40 + 206561871363)
private def a_m138 : Nat := (17213489280 * 2^40 + 275415828484)
private def a_m139 : Nat := (25820233920 * 2^40 + 413123742726)
private def a_m140 : Nat := (30123606240 * 2^40 + 481977699847)
private def a_m141 : Nat := (34359738368 * 2^40 + 34359738368)
private def a_m142 : Nat := (34360264704 * 2^40 + 34359738368)
private def a_m143 : Nat := (34426978560 * 2^40 + 550831656968)
private def a_m144 : Nat := (51640467840 * 2^40 + 826247485452)
private def a_m145 : Nat := (55943840160 * 2^40 + 895101442573)
private def a_m146 : Nat := (60247212480 * 2^40 + 963955399694)
private def a_m147 : Nat := (64550584800 * 2^40 + 1032809356815)
private def a_m148 : Nat := (68853957121 * 2^40 + 2151686160)
private def a_m149 : Nat := (73157329441 * 2^40 + 71005643281)
private def a_m150 : Nat := (77460701761 * 2^40 + 139859600402)
private def a_m151 : Nat := (81764074081 * 2^40 + 208713557523)
private def a_m152 : Nat := (98977563361 * 2^40 + 484129386007)
private def a_m153 : Nat := (111887680321 * 2^40 + 690691257370)
private def a_m154 : Nat := (116191052641 * 2^40 + 759545214491)
private def a_m155 : Nat := (133404541921 * 2^40 + 1034961042975)
private def a_m156 : Nat := (137707914242 * 2^40 + 4303372320)
private def a_m157 : Nat := (163528148162 * 2^40 + 417427115046)
private def a_m158 : Nat := (210865243683 * 2^40 + 75309015601)
private def a_m159 : Nat := (219471988323 * 2^40 + 213016929843)
private def a_m160 : Nat := (271112456163 * 2^40 + 1039264415295)
private def a_m161 : Nat := (275415828484 * 2^40 + 8606744640)
private def a_m162 : Nat := (344269785605 * 2^40 + 10758430800)
private def a_m163 : Nat := (348573157925 * 2^40 + 79612387921)
private def a_m164 : Nat := (357179902565 * 2^40 + 217320302163)
private def a_m165 : Nat := (378696764165 * 2^40 + 561590087768)
private def a_m166 : Nat := (404516998085 * 2^40 + 974713830494)
private def a_m167 : Nat := (413123742726 * 2^40 + 12910116960)
private def a_m168 : Nat := (546528284647 * 2^40 + 1047871159935)
private def a_m169 : Nat := (550831656968 * 2^40 + 17213489280)
private def a_m170 : Nat := (551903297536 * 2^40 + 0)
private def a_m171 : Nat := (555135029288 * 2^40 + 86067446401)
private def a_m172 : Nat := (688539571210 * 2^40 + 21516861600)
private def a_m173 : Nat := (692842943530 * 2^40 + 90370818721)
private def a_m174 : Nat := (701449688170 * 2^40 + 228078732963)
private def a_m175 : Nat := (718663177450 * 2^40 + 503494561447)
private def a_m176 : Nat := (761696900651 * 2^40 + 92522504881)
private def a_m177 : Nat := (790273982464 * 2^40 + 63176704)
private def a_m178 : Nat := (790273982464 * 2^40 + 63291392)
private def a_m179 : Nat := (790273982464 * 2^40 + 56031969280)
private def a_m180 : Nat := (790273982464 * 2^40 + 56032083968)
private def a_m181 : Nat := (792673124352 * 2^40 + 0)
private def a_m182 : Nat := (792673746944 * 2^40 + 0)
private def a_m183 : Nat := (792673757656 * 2^40 + 330909990924)
private def a_m184 : Nat := (826247485452 * 2^40 + 25820233920)
private def a_m185 : Nat := (963955399694 * 2^40 + 30123606240)
private def a_m186 : Nat := (968258772014 * 2^40 + 98977563361)
private def a_m187 : Nat := (976865516654 * 2^40 + 236685477603)
private def a_m188 : Nat := (994079005934 * 2^40 + 512101306087)
private def a_m189 : Nat := (1015595867534 * 2^40 + 856371091692)
private def a_m190 : Nat := (1028505984494 * 2^40 + 1062932963055)
private def a_m191 : Nat := (1037112729135 * 2^40 + 101129249521)
private def a_m192 : Nat := (1045719473775 * 2^40 + 238837163763)
private def a_m193 : Nat := (1062932963055 * 2^40 + 514252992247)
private def a_m194 : Nat := (1071539707695 * 2^40 + 651960906489)
private def a_m195 : Nat := (1080146452335 * 2^40 + 789668820731)
private def a_m196 : Nat := (1097359941615 * 2^40 + 1065084649215)
private def a_m197 : Nat := (1099511627776 * 2^40 + 0)
private def a_m198 : Nat := (1099511627776 * 2^40 + 1048576)
private def a_m199 : Nat := (1099511627776 * 2^40 + 1049600)
private def a_m200 : Nat := (1099511627776 * 2^40 + 1073741824)
private def a_m201 : Nat := (1099511627776 * 2^40 + 1074790400)
private def a_m202 : Nat := (1099511627776 * 2^40 + 1074791424)
private def a_m203 : Nat := (1099511627777 * 2^40 + 0)
private def a_m204 : Nat := (1099511627777 * 2^40 + 1073741824)
private def a_m205 : Nat := (1099511627777 * 2^40 + 1074790400)
private def a_m206 : Nat := (1099512676353 * 2^40 + 1074790400)
private def a_m207 : Nat := (1099512676353 * 2^40 + 1074791424)
private def a_m208 : Nat := (1099512677377 * 2^40 + 1074791424)
private def a_m209 : Nat := (1100585369600 * 2^40 + 0)
private def a_m210 : Nat := (1100585370624 * 2^40 + 1074790400)
private def a_m211 : Nat := (1100585370624 * 2^40 + 1074791424)
private def a_m212 : Nat := (1100586418176 * 2^40 + 0)
private def a_m213 : Nat := (1100586418176 * 2^40 + 1074790400)
private def a_m214 : Nat := (1100586418176 * 2^40 + 1074791424)
private def a_m215 : Nat := (1100586419200 * 2^40 + 0)
private def a_m216 : Nat := (1100586419200 * 2^40 + 1048576)
private def a_m217 : Nat := (1100586419200 * 2^40 + 1048577)
private def a_m218 : Nat := (1100586419200 * 2^40 + 1073741824)
private def a_m219 : Nat := (1100586419200 * 2^40 + 1074790400)
private def a_m220 : Nat := (1100586419201 * 2^40 + 0)
private def a_m221 : Nat := (1100586419201 * 2^40 + 1)
private def a_m222 : Nat := (1100586419201 * 2^40 + 1024)
private def a_m223 : Nat := (1100586419201 * 2^40 + 1073741825)
private def a_m224 : Nat := (1100586419201 * 2^40 + 1074790400)
private def a_m225 : Nat := (1100586419201 * 2^40 + 1074791424)
private def a_m226 : Nat := (1100586419201 * 2^40 + 1074791425)
private def a_m227 : Nat := (1101663313936 * 2^40 + 34426978560)
private def a_m228 : Nat := (1116691496960 * 2^40 + 68157440)
private def a_m229 : Nat := (1118582627361 * 2^40 + 690752599265)
private def a_m230 : Nat := (1118876803216 * 2^40 + 309842807044)
private def a_m231 : Nat := (1125281431552 * 2^40 + 68815872)
private def a_m232 : Nat := (1126632002592 * 2^40 + 68816033)
private def a_m233 : Nat := (1126633313317 * 2^40 + 68816033)
private def a_m234 : Nat := (1126633444389 * 2^40 + 561635789985)
private def a_m235 : Nat := (1127483547856 * 2^40 + 447550721286)
private def a_m236 : Nat := (1136090292496 * 2^40 + 585258635528)
private def a_m237 : Nat := (1151051235328 * 2^40 + 36040605696)
private def a_m238 : Nat := (1151051235329 * 2^40 + 242199045651)
private def a_m239 : Nat := (1152933960705 * 2^40 + 242199045651)
private def a_m240 : Nat := (1153303781776 * 2^40 + 860674464012)
private def a_m241 : Nat := (1159641169920 * 2^40 + 36309703680)
private def a_m242 : Nat := (1159641171491 * 2^40 + 105029180465)
private def a_m243 : Nat := (1159642497029 * 2^40 + 105029180497)
private def a_m244 : Nat := (1160984679429 * 2^40 + 105029180497)
private def a_m245 : Nat := (1161254929955 * 2^40 + 105029180465)
private def a_m246 : Nat := (1161910526416 * 2^40 + 998382378254)
private def a_m247 : Nat := (1170517271057 * 2^40 + 36578664720)
private def a_m248 : Nat := (1204944249617 * 2^40 + 587410321688)
private def a_m249 : Nat := (1222157738897 * 2^40 + 862826150172)
private def a_m250 : Nat := (1230764483537 * 2^40 + 1000534064414)
private def a_m251 : Nat := (1235067855857 * 2^40 + 1069388021535)
private def a_m252 : Nat := (1368472397779 * 2^40 + 1004837436734)
private def a_m253 : Nat := (1372775770099 * 2^40 + 1073691393855)
private def a_m254 : Nat := (1437326354900 * 2^40 + 1006989122894)
private def a_m255 : Nat := (1497573567381 * 2^40 + 871432894812)
private def a_m256 : Nat := (1506180312021 * 2^40 + 1009140809054)
private def a_m257 : Nat := (1510483684341 * 2^40 + 1077994766175)
private def a_m258 : Nat := (1643888226263 * 2^40 + 1013444181374)
private def a_m259 : Nat := (1652488667136 * 2^40 + 0)
private def a_m260 : Nat := (1652488667137 * 2^40 + 70602202129)
private def a_m261 : Nat := (1652488668707 * 2^40 + 70602202161)
private def a_m262 : Nat := (1652494970904 * 2^40 + 51640467840)
private def a_m263 : Nat := (1704135438744 * 2^40 + 877887953292)
private def a_m264 : Nat := (1785899512825 * 2^40 + 1086601510815)
private def a_m265 : Nat := (1794506257466 * 2^40 + 124797797281)
private def a_m266 : Nat := (1816023119066 * 2^40 + 469067582886)
private def a_m267 : Nat := (1820326491386 * 2^40 + 537921540007)
private def a_m268 : Nat := (1841843352986 * 2^40 + 882191325612)
private def a_m269 : Nat := (1850450097626 * 2^40 + 1019899239854)
private def a_m270 : Nat := (1919304054747 * 2^40 + 1022050926014)
private def a_m271 : Nat := (1923607427067 * 2^40 + 1090904883135)
private def a_m272 : Nat := (1927910785024 * 2^40 + 0)
private def a_m273 : Nat := (1927910786595 * 2^40 + 70602202161)
private def a_m274 : Nat := (1927910799388 * 2^40 + 60247212480)
private def a_m275 : Nat := (1979551267228 * 2^40 + 886494697932)
private def a_m276 : Nat := (1988158011868 * 2^40 + 1024202612174)
private def a_m277 : Nat := (2035495107389 * 2^40 + 682084512729)
private def a_m278 : Nat := (2065618713630 * 2^40 + 64550584800)
private def a_m279 : Nat := (2082832202910 * 2^40 + 339966413284)
private def a_m280 : Nat := (2087135575230 * 2^40 + 408820370405)
private def a_m281 : Nat := (2100045692190 * 2^40 + 615382241768)
private def a_m282 : Nat := (2117259181470 * 2^40 + 890798070252)
private def a_m283 : Nat := (2134472670751 * 2^40 + 66702270960)
private def a_m284 : Nat := (2138776043071 * 2^40 + 135556228081)
private def a_m285 : Nat := (2143079415391 * 2^40 + 204410185202)
private def a_m286 : Nat := (2147382787711 * 2^40 + 273264142323)
private def a_m287 : Nat := (2164596276991 * 2^40 + 548679970807)
private def a_m288 : Nat := (2168899649311 * 2^40 + 617533927928)
private def a_m289 : Nat := (2173203021631 * 2^40 + 686387885049)
private def a_m290 : Nat := (2186113138591 * 2^40 + 892949756412)
private def a_m291 : Nat := (2194719883231 * 2^40 + 1030657670654)
private def a_m292 : Nat := (2194728288256 * 2^40 + 0)
private def a_m293 : Nat := (2194728288256 * 2^40 + 133955584)
private def a_m294 : Nat := (2194728288256 * 2^40 + 134217216)
private def a_m295 : Nat := (2194728288256 * 2^40 + 68585259008)
private def a_m296 : Nat := (2194728288256 * 2^40 + 68719214592)
private def a_m297 : Nat := (2194728288256 * 2^40 + 68719476224)
private def a_m298 : Nat := (2194728288287 * 2^40 + 1030792151040)
private def a_m299 : Nat := (2194728288287 * 2^40 + 1099377410048)
private def a_m300 : Nat := (2194728288287 * 2^40 + 1099511365632)
private def a_m301 : Nat := (2194736660511 * 2^40 + 1099511365632)
private def a_m302 : Nat := (2194736660511 * 2^40 + 1099511627264)
private def a_m303 : Nat := (2194736676832 * 2^40 + 68585259008)
private def a_m304 : Nat := (2194736676863 * 2^40 + 1099511627264)
private def a_m305 : Nat := (2199014866944 * 2^40 + 0)
private def a_m306 : Nat := (2199014883296 * 2^40 + 68719214592)
private def a_m307 : Nat := (2199014883296 * 2^40 + 68719476224)
private def a_m308 : Nat := (2199023239168 * 2^40 + 0)
private def a_m309 : Nat := (2199023239168 * 2^40 + 68719214592)
private def a_m310 : Nat := (2199023239168 * 2^40 + 68719476224)
private def a_m311 : Nat := (2199023255520 * 2^40 + 0)
private def a_m312 : Nat := (2199023255520 * 2^40 + 133955584)
private def a_m313 : Nat := (2199023255520 * 2^40 + 133956095)
private def a_m314 : Nat := (2199023255520 * 2^40 + 68585259008)
private def a_m315 : Nat := (2199023255520 * 2^40 + 68719214592)
private def a_m316 : Nat := (2199023255551 * 2^40 + 1030792151040)
private def a_m317 : Nat := (2199023255551 * 2^40 + 1030792151551)
private def a_m318 : Nat := (2199023255551 * 2^40 + 1030792412672)
private def a_m319 : Nat := (2199023255551 * 2^40 + 1099377410559)
private def a_m320 : Nat := (2199023255551 * 2^40 + 1099511365632)
private def a_m321 : Nat := (2199023255551 * 2^40 + 1099511627264)
private def a_m322 : Nat := (2199023255551 * 2^40 + 1099511627775)

private def a_s0 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0]

private def a_s1 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m322, a_m322, a_m322, a_m322, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m322, a_m322, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m135, a_m0, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m135, a_m135, a_m291, a_m322, a_m0, a_m1, a_m3, a_m1, a_m0, a_m0, a_m0, a_m1, a_m0, a_m0, a_m0, a_m1, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s2 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m135, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m322, a_m322, a_m135, a_m135, a_m291, a_m322, a_m0, a_m1, a_m3, a_m2, a_m144, a_m145, a_m285, a_m322, a_m0, a_m322, a_m322, a_m322, a_m322, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m222, a_m318, a_m116, a_m290, a_m137, a_m136, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m225, a_m321, a_m119, a_m290, a_m137, a_m136, a_m136, a_m136, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m135, a_m136, a_m0, a_m136, a_m137, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m137, a_m137, a_m290, a_m322, a_m0, a_m5, a_m10, a_m6, a_m0, a_m0, a_m0, a_m6, a_m0, a_m0, a_m0, a_m6, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s3 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m137, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m322, a_m322, a_m137, a_m137, a_m290, a_m322, a_m0, a_m5, a_m10, a_m8, a_m189, a_m190, a_m247, a_m322, a_m0, a_m322, a_m322, a_m322, a_m322, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m203, a_m298, a_m41, a_m278, a_m155, a_m148, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m224, a_m320, a_m118, a_m288, a_m140, a_m138, a_m138, a_m138, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m137, a_m148, a_m0, a_m148, a_m151, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m151, a_m151, a_m282, a_m322, a_m0, a_m29, a_m45, a_m33, a_m0, a_m0, a_m0, a_m33, a_m0, a_m0, a_m0, a_m33, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s4 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m322, a_m322, a_m151, a_m151, a_m282, a_m322, a_m0, a_m29, a_m45, a_m39, a_m282, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m138, a_m138, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m151, a_m0, a_m0, a_m0, a_m151, a_m0, a_m138, a_m138, a_m0, a_m0, a_m0, a_m152, a_m152, a_m281, a_m322, a_m0, a_m29, a_m45, a_m33, a_m11, a_m16, a_m11, a_m34, a_m0, a_m0, a_m0, a_m34, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s5 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m151, a_m138, a_m0, a_m226, a_m120, a_m183, a_m322, a_m322, a_m322, a_m152, a_m152, a_m281, a_m322, a_m0, a_m29, a_m45, a_m39, a_m282, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m11, a_m16, a_m14, a_m191, a_m185, a_m0, a_m0, a_m0, a_m0, a_m0, a_m185, a_m322, a_m0, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m151, a_m0, a_m0, a_m0, a_m151, a_m138, a_m0, a_m138, a_m0, a_m185, a_m185, a_m152, a_m193, a_m236, a_m322, a_m0, a_m29, a_m45, a_m33, a_m11, a_m16, a_m11, a_m34, a_m85, a_m133, a_m98, a_m99, a_m56, a_m79, a_m322, a_m0, a_m0]

private def a_s6 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m151, a_m138, a_m185, a_m226, a_m120, a_m183, a_m322, a_m322, a_m322, a_m152, a_m193, a_m236, a_m322, a_m0, a_m29, a_m45, a_m39, a_m282, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m11, a_m16, a_m14, a_m191, a_m0, a_m85, a_m133, a_m126, a_m258, a_m236, a_m236, a_m322, a_m0, a_m200, a_m295, a_m24, a_m283, a_m147, a_m143, a_m0, a_m236, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m151, a_m0, a_m0, a_m0, a_m151, a_m138, a_m236, a_m240, a_m185, a_m0, a_m185, a_m251, a_m322, a_m0, a_m0, a_m322, a_m29, a_m45, a_m33, a_m201, a_m296, a_m237, a_m238, a_m85, a_m133, a_m98, a_m239, a_m142, a_m303, a_m322, a_m0, a_m0]

private def a_s7 : List Nat := [a_m0, a_m0, a_m0, a_m0, a_m151, a_m240, a_m185, a_m226, a_m120, a_m183, a_m322, a_m322, a_m322, a_m251, a_m322, a_m0, a_m0, a_m322, a_m29, a_m45, a_m39, a_m282, a_m322, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m0, a_m322, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m0, a_m1, a_m3, a_m2, a_m144, a_m286, a_m0, a_m135, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m201, a_m296, a_m179, a_m289, a_m0, a_m85, a_m133, a_m126, a_m258, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m151, a_m151, a_m0, a_m151, a_m151, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s8 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m0, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m322, a_m322, a_m322, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m0, a_m0, a_m0, a_m0, a_m139, a_m139, a_m139, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m139, a_m139, a_m289, a_m322, a_m0, a_m12, a_m17, a_m13, a_m0, a_m0, a_m0, a_m13, a_m0, a_m0, a_m0, a_m13, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s9 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m139, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m139, a_m139, a_m289, a_m322, a_m0, a_m12, a_m17, a_m15, a_m191, a_m193, a_m236, a_m322, a_m0, a_m322, a_m322, a_m322, a_m322, a_m0, a_m0, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m200, a_m295, a_m24, a_m283, a_m147, a_m143, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m223, a_m319, a_m117, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m0, a_m322, a_m139, a_m143, a_m0, a_m143, a_m146, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m146, a_m146, a_m284, a_m322, a_m0, a_m19, a_m27, a_m20, a_m0, a_m0, a_m0, a_m20, a_m0, a_m0, a_m0, a_m20, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s10 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m146, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m146, a_m146, a_m284, a_m322, a_m0, a_m19, a_m27, a_m23, a_m284, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m221, a_m317, a_m115, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m322, a_m322, a_m146, a_m0, a_m0, a_m0, a_m146, a_m0, a_m135, a_m135, a_m0, a_m0, a_m0, a_m147, a_m147, a_m283, a_m322, a_m0, a_m19, a_m27, a_m20, a_m1, a_m3, a_m1, a_m21, a_m0, a_m0, a_m0, a_m21, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s11 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m146, a_m135, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m147, a_m147, a_m283, a_m322, a_m0, a_m19, a_m27, a_m23, a_m284, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m1, a_m3, a_m2, a_m144, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m220, a_m316, a_m114, a_m278, a_m155, a_m148, a_m148, a_m148, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m322, a_m322, a_m146, a_m0, a_m0, a_m0, a_m146, a_m135, a_m148, a_m149, a_m0, a_m0, a_m0, a_m155, a_m155, a_m278, a_m322, a_m0, a_m19, a_m27, a_m20, a_m28, a_m44, a_m31, a_m32, a_m0, a_m0, a_m0, a_m32, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s12 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m146, a_m149, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m155, a_m155, a_m278, a_m322, a_m0, a_m19, a_m27, a_m23, a_m284, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m28, a_m44, a_m38, a_m263, a_m262, a_m0, a_m0, a_m0, a_m0, a_m0, a_m262, a_m322, a_m0, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m322, a_m322, a_m146, a_m0, a_m0, a_m0, a_m146, a_m149, a_m0, a_m149, a_m0, a_m262, a_m262, a_m155, a_m264, a_m167, a_m322, a_m0, a_m19, a_m27, a_m20, a_m28, a_m44, a_m31, a_m32, a_m209, a_m305, a_m259, a_m260, a_m170, a_m305, a_m322, a_m0, a_m0]

private def a_s13 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m146, a_m149, a_m262, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m155, a_m264, a_m167, a_m322, a_m0, a_m19, a_m27, a_m23, a_m284, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m28, a_m44, a_m38, a_m263, a_m0, a_m209, a_m305, a_m181, a_m270, a_m156, a_m156, a_m322, a_m0, a_m65, a_m79, a_m73, a_m274, a_m160, a_m156, a_m0, a_m156, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m322, a_m322, a_m146, a_m0, a_m0, a_m0, a_m146, a_m149, a_m156, a_m158, a_m262, a_m0, a_m262, a_m160, a_m271, a_m161, a_m322, a_m0, a_m19, a_m27, a_m20, a_m48, a_m55, a_m49, a_m51, a_m209, a_m305, a_m259, a_m261, a_m170, a_m305, a_m322, a_m0, a_m0]

private def a_s14 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m146, a_m158, a_m262, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m160, a_m271, a_m161, a_m322, a_m0, a_m19, a_m27, a_m23, a_m284, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m322, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m48, a_m55, a_m53, a_m276, a_m161, a_m209, a_m305, a_m181, a_m270, a_m0, a_m161, a_m322, a_m0, a_m61, a_m75, a_m70, a_m262, a_m168, a_m161, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m151, a_m322, a_m322, a_m146, a_m0, a_m0, a_m0, a_m146, a_m158, a_m0, a_m158, a_m262, a_m161, a_m274, a_m160, a_m322, a_m0, a_m0, a_m322, a_m19, a_m27, a_m20, a_m48, a_m55, a_m49, a_m51, a_m212, a_m308, a_m272, a_m273, a_m170, a_m305, a_m322, a_m0, a_m0]

private def a_s15 : List Nat := [a_m0, a_m322, a_m151, a_m151, a_m146, a_m158, a_m274, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m160, a_m322, a_m0, a_m0, a_m322, a_m19, a_m27, a_m23, a_m284, a_m322, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m0, a_m322, a_m0, a_m282, a_m219, a_m315, a_m113, a_m288, a_m140, a_m138, a_m322, a_m0, a_m0, a_m0, a_m0, a_m11, a_m16, a_m14, a_m191, a_m246, a_m136, a_m139, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m48, a_m55, a_m53, a_m276, a_m0, a_m212, a_m308, a_m182, a_m270, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m151, a_m138, a_m138, a_m152, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s16 : List Nat := [a_m0, a_m322, a_m151, a_m152, a_m0, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m281, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m322, a_m322, a_m322, a_m322, a_m322, a_m18, a_m26, a_m22, a_m265, a_m166, a_m150, a_m153, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m152, a_m0, a_m0, a_m0, a_m0, a_m153, a_m153, a_m153, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m153, a_m153, a_m280, a_m322, a_m0, a_m30, a_m46, a_m35, a_m0, a_m0, a_m0, a_m35, a_m0, a_m0, a_m0, a_m35, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s17 : List Nat := [a_m0, a_m322, a_m151, a_m152, a_m153, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m153, a_m153, a_m280, a_m322, a_m0, a_m30, a_m46, a_m40, a_m280, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m281, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m322, a_m322, a_m0, a_m0, a_m0, a_m18, a_m26, a_m22, a_m265, a_m166, a_m150, a_m153, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m217, a_m313, a_m111, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m152, a_m322, a_m322, a_m153, a_m0, a_m0, a_m0, a_m153, a_m0, a_m135, a_m135, a_m0, a_m0, a_m0, a_m154, a_m154, a_m279, a_m322, a_m0, a_m30, a_m46, a_m35, a_m1, a_m3, a_m1, a_m36, a_m0, a_m0, a_m0, a_m36, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s18 : List Nat := [a_m0, a_m322, a_m151, a_m152, a_m153, a_m135, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m154, a_m154, a_m279, a_m322, a_m0, a_m30, a_m46, a_m40, a_m280, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m281, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m322, a_m322, a_m0, a_m0, a_m0, a_m18, a_m26, a_m22, a_m265, a_m166, a_m150, a_m153, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m1, a_m3, a_m2, a_m144, a_m138, a_m0, a_m0, a_m0, a_m0, a_m0, a_m138, a_m322, a_m0, a_m216, a_m312, a_m110, a_m288, a_m140, a_m138, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m152, a_m322, a_m322, a_m153, a_m0, a_m0, a_m0, a_m153, a_m135, a_m0, a_m135, a_m0, a_m138, a_m138, a_m154, a_m155, a_m278, a_m322, a_m0, a_m30, a_m46, a_m35, a_m1, a_m3, a_m1, a_m36, a_m11, a_m16, a_m11, a_m37, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s19 : List Nat := [a_m0, a_m322, a_m151, a_m152, a_m153, a_m135, a_m138, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m154, a_m155, a_m278, a_m322, a_m0, a_m30, a_m46, a_m40, a_m280, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m281, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m322, a_m322, a_m0, a_m0, a_m0, a_m18, a_m26, a_m22, a_m265, a_m166, a_m150, a_m153, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m1, a_m3, a_m2, a_m144, a_m0, a_m11, a_m16, a_m14, a_m191, a_m185, a_m185, a_m322, a_m0, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m0, a_m185, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m152, a_m322, a_m322, a_m153, a_m0, a_m0, a_m0, a_m153, a_m135, a_m185, a_m186, a_m138, a_m0, a_m138, a_m195, a_m196, a_m227, a_m322, a_m0, a_m30, a_m46, a_m35, a_m86, a_m134, a_m100, a_m101, a_m11, a_m16, a_m11, a_m102, a_m56, a_m79, a_m322, a_m0, a_m0]

private def a_s20 : List Nat := [a_m0, a_m322, a_m151, a_m152, a_m153, a_m186, a_m138, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m195, a_m196, a_m227, a_m322, a_m0, a_m30, a_m46, a_m40, a_m280, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m281, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m322, a_m322, a_m0, a_m0, a_m0, a_m18, a_m26, a_m22, a_m265, a_m166, a_m150, a_m153, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m86, a_m134, a_m127, a_m258, a_m227, a_m11, a_m16, a_m14, a_m191, a_m0, a_m227, a_m322, a_m0, a_m197, a_m292, a_m0, a_m0, a_m322, a_m227, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m152, a_m322, a_m322, a_m153, a_m0, a_m0, a_m0, a_m153, a_m186, a_m0, a_m186, a_m138, a_m227, a_m230, a_m195, a_m322, a_m0, a_m0, a_m322, a_m30, a_m46, a_m35, a_m86, a_m134, a_m100, a_m101, a_m198, a_m293, a_m228, a_m229, a_m56, a_m79, a_m322, a_m0, a_m0]

private def a_s21 : List Nat := [a_m0, a_m322, a_m151, a_m152, a_m153, a_m186, a_m230, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m195, a_m322, a_m0, a_m0, a_m322, a_m30, a_m46, a_m40, a_m280, a_m322, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m0, a_m322, a_m0, a_m281, a_m218, a_m314, a_m112, a_m283, a_m147, a_m143, a_m322, a_m0, a_m0, a_m0, a_m0, a_m18, a_m26, a_m22, a_m265, a_m166, a_m150, a_m153, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m86, a_m134, a_m127, a_m258, a_m0, a_m198, a_m293, a_m177, a_m194, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m151, a_m143, a_m143, a_m155, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s22 : List Nat := [a_m0, a_m322, a_m151, a_m155, a_m0, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m278, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m322, a_m322, a_m322, a_m322, a_m322, a_m47, a_m54, a_m52, a_m254, a_m176, a_m149, a_m158, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m155, a_m0, a_m0, a_m0, a_m0, a_m158, a_m158, a_m158, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m158, a_m158, a_m276, a_m322, a_m0, a_m48, a_m55, a_m49, a_m0, a_m0, a_m0, a_m49, a_m0, a_m0, a_m0, a_m49, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s23 : List Nat := [a_m0, a_m322, a_m151, a_m155, a_m158, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m158, a_m158, a_m276, a_m322, a_m0, a_m48, a_m55, a_m53, a_m276, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m278, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m322, a_m322, a_m0, a_m0, a_m0, a_m47, a_m54, a_m52, a_m254, a_m176, a_m149, a_m158, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m214, a_m310, a_m108, a_m290, a_m137, a_m136, a_m136, a_m136, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m155, a_m322, a_m322, a_m158, a_m0, a_m0, a_m0, a_m158, a_m0, a_m136, a_m136, a_m0, a_m0, a_m0, a_m159, a_m159, a_m275, a_m322, a_m0, a_m48, a_m55, a_m49, a_m4, a_m9, a_m4, a_m50, a_m0, a_m0, a_m0, a_m50, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s24 : List Nat := [a_m0, a_m322, a_m151, a_m155, a_m158, a_m136, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m159, a_m159, a_m275, a_m322, a_m0, a_m48, a_m55, a_m53, a_m276, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m278, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m322, a_m322, a_m0, a_m0, a_m0, a_m47, a_m54, a_m52, a_m254, a_m176, a_m149, a_m158, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m4, a_m9, a_m7, a_m185, a_m184, a_m0, a_m0, a_m0, a_m0, a_m0, a_m184, a_m322, a_m0, a_m213, a_m309, a_m107, a_m288, a_m140, a_m138, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m155, a_m322, a_m322, a_m158, a_m0, a_m0, a_m0, a_m158, a_m136, a_m0, a_m136, a_m0, a_m184, a_m184, a_m159, a_m192, a_m240, a_m322, a_m0, a_m48, a_m55, a_m49, a_m4, a_m9, a_m4, a_m50, a_m84, a_m132, a_m96, a_m97, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s25 : List Nat := [a_m0, a_m322, a_m151, a_m155, a_m158, a_m136, a_m184, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m159, a_m192, a_m240, a_m322, a_m0, a_m48, a_m55, a_m53, a_m276, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m278, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m322, a_m322, a_m0, a_m0, a_m0, a_m47, a_m54, a_m52, a_m254, a_m176, a_m149, a_m158, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m4, a_m9, a_m7, a_m185, a_m0, a_m84, a_m132, a_m125, a_m252, a_m240, a_m240, a_m322, a_m0, a_m201, a_m296, a_m25, a_m288, a_m140, a_m138, a_m0, a_m240, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m155, a_m322, a_m322, a_m158, a_m0, a_m0, a_m0, a_m158, a_m136, a_m240, a_m246, a_m184, a_m0, a_m184, a_m253, a_m322, a_m0, a_m0, a_m322, a_m48, a_m55, a_m49, a_m202, a_m297, a_m241, a_m242, a_m84, a_m132, a_m96, a_m245, a_m141, a_m295, a_m322, a_m0, a_m0]

private def a_s26 : List Nat := [a_m0, a_m322, a_m151, a_m155, a_m158, a_m246, a_m184, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m253, a_m322, a_m0, a_m0, a_m322, a_m48, a_m55, a_m53, a_m276, a_m322, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m0, a_m322, a_m0, a_m278, a_m215, a_m311, a_m109, a_m274, a_m160, a_m156, a_m322, a_m0, a_m0, a_m0, a_m0, a_m47, a_m54, a_m52, a_m254, a_m176, a_m149, a_m158, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m202, a_m297, a_m180, a_m289, a_m0, a_m84, a_m132, a_m125, a_m252, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m151, a_m156, a_m156, a_m160, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s27 : List Nat := [a_m0, a_m322, a_m151, a_m160, a_m0, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m274, a_m212, a_m308, a_m106, a_m262, a_m168, a_m161, a_m322, a_m322, a_m322, a_m322, a_m322, a_m61, a_m75, a_m57, a_m157, a_m277, a_m149, a_m163, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m160, a_m0, a_m0, a_m0, a_m0, a_m163, a_m163, a_m163, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m163, a_m163, a_m269, a_m322, a_m0, a_m63, a_m77, a_m67, a_m0, a_m0, a_m0, a_m67, a_m0, a_m0, a_m0, a_m67, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s28 : List Nat := [a_m0, a_m322, a_m151, a_m160, a_m163, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m163, a_m163, a_m269, a_m322, a_m0, a_m63, a_m77, a_m59, a_m269, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m274, a_m212, a_m308, a_m106, a_m262, a_m168, a_m161, a_m322, a_m322, a_m0, a_m0, a_m0, a_m61, a_m75, a_m57, a_m157, a_m277, a_m149, a_m163, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m211, a_m307, a_m105, a_m290, a_m137, a_m136, a_m136, a_m136, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m160, a_m322, a_m322, a_m163, a_m0, a_m0, a_m0, a_m163, a_m0, a_m136, a_m136, a_m0, a_m0, a_m0, a_m164, a_m164, a_m268, a_m322, a_m0, a_m63, a_m77, a_m67, a_m4, a_m9, a_m4, a_m68, a_m0, a_m0, a_m0, a_m68, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s29 : List Nat := [a_m0, a_m322, a_m151, a_m160, a_m163, a_m136, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m164, a_m164, a_m268, a_m322, a_m0, a_m63, a_m77, a_m59, a_m269, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m274, a_m212, a_m308, a_m106, a_m262, a_m168, a_m161, a_m322, a_m322, a_m0, a_m0, a_m0, a_m61, a_m75, a_m57, a_m157, a_m277, a_m149, a_m163, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m4, a_m9, a_m7, a_m185, a_m172, a_m0, a_m0, a_m0, a_m0, a_m0, a_m172, a_m322, a_m0, a_m210, a_m306, a_m104, a_m288, a_m140, a_m138, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m160, a_m322, a_m322, a_m163, a_m0, a_m0, a_m0, a_m163, a_m136, a_m0, a_m136, a_m0, a_m172, a_m172, a_m164, a_m192, a_m240, a_m322, a_m0, a_m63, a_m77, a_m67, a_m4, a_m9, a_m4, a_m68, a_m82, a_m130, a_m88, a_m89, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s30 : List Nat := [a_m0, a_m322, a_m151, a_m160, a_m163, a_m136, a_m172, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m164, a_m192, a_m240, a_m322, a_m0, a_m63, a_m77, a_m59, a_m269, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m274, a_m212, a_m308, a_m106, a_m262, a_m168, a_m161, a_m322, a_m322, a_m0, a_m0, a_m0, a_m61, a_m75, a_m57, a_m157, a_m277, a_m149, a_m163, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m4, a_m9, a_m7, a_m185, a_m0, a_m82, a_m130, a_m123, a_m256, a_m240, a_m240, a_m322, a_m0, a_m201, a_m296, a_m25, a_m288, a_m140, a_m138, a_m0, a_m240, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m160, a_m322, a_m322, a_m163, a_m0, a_m0, a_m0, a_m163, a_m136, a_m240, a_m246, a_m172, a_m0, a_m172, a_m257, a_m322, a_m0, a_m0, a_m322, a_m63, a_m77, a_m67, a_m202, a_m297, a_m241, a_m243, a_m82, a_m130, a_m88, a_m244, a_m141, a_m295, a_m322, a_m0, a_m0]

private def a_s31 : List Nat := [a_m0, a_m322, a_m151, a_m160, a_m163, a_m246, a_m172, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m257, a_m322, a_m0, a_m0, a_m322, a_m63, a_m77, a_m59, a_m269, a_m322, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m0, a_m322, a_m0, a_m274, a_m212, a_m308, a_m106, a_m262, a_m168, a_m161, a_m322, a_m0, a_m0, a_m0, a_m0, a_m61, a_m75, a_m57, a_m157, a_m277, a_m149, a_m163, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m202, a_m297, a_m180, a_m289, a_m0, a_m82, a_m130, a_m123, a_m256, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m322, a_m0, a_m322, a_m0, a_m151, a_m161, a_m161, a_m168, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s32 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m0, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m322, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m322, a_m322, a_m322, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m226, a_m322, a_m120, a_m291, a_m135, a_m135, a_m135, a_m135, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m0, a_m0, a_m0, a_m0, a_m171, a_m171, a_m171, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m171, a_m171, a_m258, a_m322, a_m0, a_m81, a_m129, a_m87, a_m0, a_m0, a_m0, a_m87, a_m0, a_m0, a_m0, a_m87, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s33 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m171, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m171, a_m171, a_m258, a_m322, a_m0, a_m81, a_m129, a_m122, a_m250, a_m264, a_m167, a_m322, a_m0, a_m322, a_m322, a_m322, a_m322, a_m0, a_m0, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m65, a_m79, a_m73, a_m274, a_m160, a_m156, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m208, a_m304, a_m74, a_m290, a_m137, a_m136, a_m136, a_m136, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m0, a_m322, a_m171, a_m156, a_m0, a_m156, a_m173, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m173, a_m173, a_m256, a_m322, a_m0, a_m83, a_m131, a_m90, a_m0, a_m0, a_m0, a_m90, a_m0, a_m0, a_m0, a_m90, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s34 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m173, a_m0, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m173, a_m173, a_m256, a_m322, a_m0, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m0, a_m322, a_m207, a_m302, a_m72, a_m290, a_m137, a_m136, a_m136, a_m136, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m0, a_m136, a_m136, a_m0, a_m0, a_m0, a_m174, a_m174, a_m255, a_m322, a_m0, a_m83, a_m131, a_m90, a_m4, a_m9, a_m4, a_m91, a_m0, a_m0, a_m0, a_m91, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s35 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m173, a_m136, a_m0, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m174, a_m174, a_m255, a_m322, a_m0, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m4, a_m9, a_m7, a_m185, a_m161, a_m0, a_m0, a_m0, a_m0, a_m0, a_m161, a_m322, a_m0, a_m206, a_m301, a_m71, a_m288, a_m140, a_m138, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m136, a_m0, a_m136, a_m0, a_m161, a_m161, a_m174, a_m187, a_m249, a_m322, a_m0, a_m83, a_m131, a_m90, a_m4, a_m9, a_m4, a_m91, a_m61, a_m75, a_m61, a_m93, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s36 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m173, a_m136, a_m161, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m174, a_m187, a_m249, a_m322, a_m0, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m4, a_m9, a_m7, a_m185, a_m0, a_m61, a_m75, a_m57, a_m157, a_m138, a_m138, a_m322, a_m0, a_m205, a_m300, a_m43, a_m288, a_m140, a_m138, a_m0, a_m138, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m136, a_m138, a_m139, a_m161, a_m0, a_m161, a_m175, a_m188, a_m248, a_m322, a_m0, a_m83, a_m131, a_m90, a_m12, a_m17, a_m13, a_m92, a_m61, a_m75, a_m61, a_m94, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s37 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m173, a_m139, a_m161, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m175, a_m188, a_m248, a_m322, a_m0, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m12, a_m17, a_m15, a_m191, a_m148, a_m61, a_m75, a_m57, a_m157, a_m0, a_m148, a_m322, a_m0, a_m204, a_m299, a_m42, a_m283, a_m147, a_m143, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m139, a_m0, a_m139, a_m161, a_m148, a_m162, a_m175, a_m193, a_m236, a_m322, a_m0, a_m83, a_m131, a_m90, a_m12, a_m17, a_m13, a_m92, a_m62, a_m76, a_m66, a_m95, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s38 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m173, a_m139, a_m162, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m175, a_m193, a_m236, a_m322, a_m0, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m12, a_m17, a_m15, a_m191, a_m0, a_m62, a_m76, a_m58, a_m266, a_m227, a_m227, a_m322, a_m0, a_m200, a_m295, a_m24, a_m283, a_m147, a_m143, a_m0, a_m227, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m139, a_m227, a_m235, a_m162, a_m0, a_m162, a_m267, a_m287, a_m143, a_m322, a_m0, a_m83, a_m131, a_m90, a_m199, a_m294, a_m231, a_m232, a_m62, a_m76, a_m66, a_m233, a_m0, a_m0, a_m0, a_m322, a_m0]

private def a_s39 : List Nat := [a_m0, a_m322, a_m151, a_m168, a_m173, a_m235, a_m162, a_m226, a_m120, a_m183, a_m322, a_m0, a_m322, a_m267, a_m287, a_m143, a_m322, a_m0, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m322, a_m322, a_m322, a_m0, a_m322, a_m322, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m322, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m199, a_m294, a_m178, a_m194, a_m143, a_m62, a_m76, a_m58, a_m266, a_m0, a_m143, a_m322, a_m0, a_m18, a_m26, a_m24, a_m283, a_m147, a_m143, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m235, a_m0, a_m235, a_m162, a_m143, a_m165, a_m267, a_m322, a_m0, a_m0, a_m322, a_m83, a_m131, a_m90, a_m199, a_m294, a_m231, a_m232, a_m64, a_m78, a_m69, a_m234, a_m0, a_m0, a_m0, a_m322, a_m322]

private def a_s40 : List Nat := [a_m322, a_m322, a_m151, a_m168, a_m173, a_m235, a_m165, a_m226, a_m120, a_m183, a_m0, a_m0, a_m322, a_m267, a_m322, a_m0, a_m0, a_m322, a_m83, a_m131, a_m124, a_m256, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m322, a_m0, a_m262, a_m209, a_m305, a_m103, a_m227, a_m196, a_m169, a_m322, a_m0, a_m0, a_m0, a_m0, a_m80, a_m128, a_m121, a_m250, a_m186, a_m135, a_m171, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m199, a_m294, a_m178, a_m194, a_m0, a_m64, a_m78, a_m60, a_m267, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m322, a_m0, a_m0, a_m0, a_m151, a_m0, a_m0, a_m168, a_m322, a_m322, a_m173, a_m0, a_m0, a_m0, a_m173, a_m235, a_m0, a_m235, a_m165, a_m0, a_m165, a_m267, a_m322, a_m0, a_m0, a_m322, a_m83, a_m131, a_m90, a_m199, a_m294, a_m231, a_m232, a_m64, a_m78, a_m69, a_m234, a_m0, a_m0, a_m0, a_m322, a_m322]

set_option maxHeartbeats 8000000 in
private theorem a_step0 : round 9 2 49456298250 rules a_s0 = a_s1 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step1 : round 9 2 49456298250 rules a_s1 = a_s2 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step2 : round 9 2 49456298250 rules a_s2 = a_s3 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step3 : round 9 2 49456298250 rules a_s3 = a_s4 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step4 : round 9 2 49456298250 rules a_s4 = a_s5 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step5 : round 9 2 49456298250 rules a_s5 = a_s6 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step6 : round 9 2 49456298250 rules a_s6 = a_s7 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step7 : round 9 2 49456298250 rules a_s7 = a_s8 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step8 : round 9 2 49456298250 rules a_s8 = a_s9 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step9 : round 9 2 49456298250 rules a_s9 = a_s10 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step10 : round 9 2 49456298250 rules a_s10 = a_s11 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step11 : round 9 2 49456298250 rules a_s11 = a_s12 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step12 : round 9 2 49456298250 rules a_s12 = a_s13 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step13 : round 9 2 49456298250 rules a_s13 = a_s14 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step14 : round 9 2 49456298250 rules a_s14 = a_s15 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step15 : round 9 2 49456298250 rules a_s15 = a_s16 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step16 : round 9 2 49456298250 rules a_s16 = a_s17 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step17 : round 9 2 49456298250 rules a_s17 = a_s18 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step18 : round 9 2 49456298250 rules a_s18 = a_s19 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step19 : round 9 2 49456298250 rules a_s19 = a_s20 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step20 : round 9 2 49456298250 rules a_s20 = a_s21 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step21 : round 9 2 49456298250 rules a_s21 = a_s22 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step22 : round 9 2 49456298250 rules a_s22 = a_s23 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step23 : round 9 2 49456298250 rules a_s23 = a_s24 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step24 : round 9 2 49456298250 rules a_s24 = a_s25 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step25 : round 9 2 49456298250 rules a_s25 = a_s26 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step26 : round 9 2 49456298250 rules a_s26 = a_s27 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step27 : round 9 2 49456298250 rules a_s27 = a_s28 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step28 : round 9 2 49456298250 rules a_s28 = a_s29 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step29 : round 9 2 49456298250 rules a_s29 = a_s30 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step30 : round 9 2 49456298250 rules a_s30 = a_s31 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step31 : round 9 2 49456298250 rules a_s31 = a_s32 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step32 : round 9 2 49456298250 rules a_s32 = a_s33 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step33 : round 9 2 49456298250 rules a_s33 = a_s34 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step34 : round 9 2 49456298250 rules a_s34 = a_s35 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step35 : round 9 2 49456298250 rules a_s35 = a_s36 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step36 : round 9 2 49456298250 rules a_s36 = a_s37 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step37 : round 9 2 49456298250 rules a_s37 = a_s38 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step38 : round 9 2 49456298250 rules a_s38 = a_s39 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step39 : round 9 2 49456298250 rules a_s39 = a_s40 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem a_step40 : round 9 2 49456298250 rules a_s40 = a_s40 := by decide +kernel

private theorem a_stopped : iter 9 2 49456298250 rules 9720 a_s0 = a_s40 := by
  calc
    iter 9 2 49456298250 rules 9720 a_s0 = iter 9 2 49456298250 rules 9719 a_s1 := advance a_step0
    _ = iter 9 2 49456298250 rules 9718 a_s2 := advance a_step1
    _ = iter 9 2 49456298250 rules 9717 a_s3 := advance a_step2
    _ = iter 9 2 49456298250 rules 9716 a_s4 := advance a_step3
    _ = iter 9 2 49456298250 rules 9715 a_s5 := advance a_step4
    _ = iter 9 2 49456298250 rules 9714 a_s6 := advance a_step5
    _ = iter 9 2 49456298250 rules 9713 a_s7 := advance a_step6
    _ = iter 9 2 49456298250 rules 9712 a_s8 := advance a_step7
    _ = iter 9 2 49456298250 rules 9711 a_s9 := advance a_step8
    _ = iter 9 2 49456298250 rules 9710 a_s10 := advance a_step9
    _ = iter 9 2 49456298250 rules 9709 a_s11 := advance a_step10
    _ = iter 9 2 49456298250 rules 9708 a_s12 := advance a_step11
    _ = iter 9 2 49456298250 rules 9707 a_s13 := advance a_step12
    _ = iter 9 2 49456298250 rules 9706 a_s14 := advance a_step13
    _ = iter 9 2 49456298250 rules 9705 a_s15 := advance a_step14
    _ = iter 9 2 49456298250 rules 9704 a_s16 := advance a_step15
    _ = iter 9 2 49456298250 rules 9703 a_s17 := advance a_step16
    _ = iter 9 2 49456298250 rules 9702 a_s18 := advance a_step17
    _ = iter 9 2 49456298250 rules 9701 a_s19 := advance a_step18
    _ = iter 9 2 49456298250 rules 9700 a_s20 := advance a_step19
    _ = iter 9 2 49456298250 rules 9699 a_s21 := advance a_step20
    _ = iter 9 2 49456298250 rules 9698 a_s22 := advance a_step21
    _ = iter 9 2 49456298250 rules 9697 a_s23 := advance a_step22
    _ = iter 9 2 49456298250 rules 9696 a_s24 := advance a_step23
    _ = iter 9 2 49456298250 rules 9695 a_s25 := advance a_step24
    _ = iter 9 2 49456298250 rules 9694 a_s26 := advance a_step25
    _ = iter 9 2 49456298250 rules 9693 a_s27 := advance a_step26
    _ = iter 9 2 49456298250 rules 9692 a_s28 := advance a_step27
    _ = iter 9 2 49456298250 rules 9691 a_s29 := advance a_step28
    _ = iter 9 2 49456298250 rules 9690 a_s30 := advance a_step29
    _ = iter 9 2 49456298250 rules 9689 a_s31 := advance a_step30
    _ = iter 9 2 49456298250 rules 9688 a_s32 := advance a_step31
    _ = iter 9 2 49456298250 rules 9687 a_s33 := advance a_step32
    _ = iter 9 2 49456298250 rules 9686 a_s34 := advance a_step33
    _ = iter 9 2 49456298250 rules 9685 a_s35 := advance a_step34
    _ = iter 9 2 49456298250 rules 9684 a_s36 := advance a_step35
    _ = iter 9 2 49456298250 rules 9683 a_s37 := advance a_step36
    _ = iter 9 2 49456298250 rules 9682 a_s38 := advance a_step37
    _ = iter 9 2 49456298250 rules 9681 a_s39 := advance a_step38
    _ = iter 9 2 49456298250 rules 9680 a_s40 := advance a_step39
    _ = a_s40 := fixed a_step40 _

private theorem a_output_at_stop : (getRel a_s40 120 == 2 ^ (9 ^ 2) - 1) = true := by decide +kernel

private theorem a_clock_ok : 120 * 9 ^ 2 = 9720 := rfl

private theorem a_length_ok : rules.length = 120 := rfl

private theorem a_init_ok : (rules.map fun _ => (0 : Nat)) = a_s0 := rfl

private theorem accepts : answer 9 2 49456298250 rules = true :=
  answer_from_trace a_length_ok a_clock_ok a_init_ok a_stopped a_output_at_stop

end PEqualNP.Outside.L_lib_7726

theorem PEqualNP.Outside.L_lib_7726 :
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]; let c : List Nat := [0,1,1,2,2,2,0,0,1]; let s := fun v : Nat => if v = 5 then 6 else if v = 6 then 5 else v; PEqualNP.UniformTemplate.answer 9 2 58046486794 T = false ∧ PEqualNP.UniformTemplate.answer 9 2 49456298250 T = true ∧ ((List.range 9).all (fun u => (List.range 9).all (fun v => !(PEqualNP.UniformTemplate.adj 58046486794 u v) || c.getD u 3 != c.getD v 3)) = true ∧ (List.range 9).all (fun u => (List.range 9).all (fun v => PEqualNP.UniformTemplate.adj 58046486794 u v == PEqualNP.UniformTemplate.adj 49456298250 (s u) (s v))) = true) :=
  ⟨PEqualNP.Outside.L_lib_7726.rejects, PEqualNP.Outside.L_lib_7726.accepts, by decide +kernel, by decide +kernel⟩
