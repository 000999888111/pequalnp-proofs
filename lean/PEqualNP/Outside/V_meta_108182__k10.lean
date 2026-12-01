import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108182__k10
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def b0_fn (x : Fin 3 → Bool) : Bool := (232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def b0_rows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
def b0_F : List (List ℕ) := enc2 3 3 (rowFun 3 b0_fn) b0_rows
def b0_Kw : List Nat := [1154049611056294918, 1283589726762180643, 1152921504606883840, 1285906424521556049, 1288029493552742400, 1152921552925229177,
1219349599110561792, 1222727298959078460, 1152921504606846976, 1246371196874784831, 1152921636677178452, 1152921504606973952,
1205838800228538414, 1152921504606846976, 1176565536868270080, 1153060068880571414, 1195705701066892288, 1152950091909169152,
1152921504606886912, 1297036829057440768, 1252000725400027136, 1153019361141719040, 1254252634735378447, 1152921504619429888,
1152991873351024640, 1301684328333445120, 1152921504606846976, 1303792092123758725, 1152921649561993216, 1152921504606847112,
1307169791844286464, 1152921654930844810, 1152921656004444160, 1152921657078185984, 1152921658152020992, 1152921504606994432,
1257630352805986449, 1320680749794328576, 1152921504607001750, 1184446701998440448, 1152921504607002624, 1153089729885945856,
1152921557220196352, 1152939096793049088, 1152921671036829696, 1153093028420876288, 1329687789998964736, 1152941295816146944,
1152921504606846976, 1152921558293938241, 1152994115489628160, 1152921548630261760, 1152921504606846976, 1152921504607009887,
1152921677479444480, 1152921504650887168, 1153100725002340352, 1152921504607016100, 1152921559541743616, 1152921504606846976,
1152921504606846976, 1153106401875197952, 1152995354422191104, 1153109594109640704, 1152921504606846976, 1152921504607023173,
1152921691438101600, 1152921504708558848, 1152921504607027375, 1152921694659250228, 1153118374283182080, 1152921504606846976,
1153119416699846656, 1213720099766140928, 1152926099148213430, 1153031486981537792, 1232860397992673280, 1152921504606950430,
1360087087465909261, 1361212987479687168, 1152921504606952479, 1270015094918513696, 1152958909672062976, 1152921504716947456,
1152921504606921800, 1367050496664141824, 1370431292860202090, 1152921714189926400, 1375849686161888452, 1152921718281469952,
1152921504816562176, 1152921722788249801, 1152921723695278135, 1152921728162412749, 1153154661422942417, 1237598273165857792,
1153042568037007360, 1278131689754722304, 1240826441459942512, 1152921504606847020, 1153160330558528512, 1400860511234424832,
1152921504621754589, 1153166695699841024, 1407622514187698176, 1409626927226945536, 1153174638168113152, 1152921504606846976,
1152921504606846976, 1152921504606927872, 1152921504606846976, 1414384270180352000]
noncomputable def b0_K : List Nat := unpack 10 b0_Kw
def b0_P : List Nat := [1372207214593248488, 1386830713609978631, 1381974162324802630, 1344057421129112614, 1197688323475450274, 2031309452086537602,
1233060725941051392, 1383936818532294656, 1528053107193520128, 1660910396786319360, 1663069724688425984, 1665415075332269056,
1666542076898223104, 1669920878277862400, 1671047879843816448, 1673300780242871296, 1675553680641926144, 1516773207548535808,
1663070645384119203, 1233060729422559426, 1379232748207017149, 1962615821808381001, 1230717663730406614, 1233988705228753953,
2201491821295111188, 1370720669439074304, 1363960869942385100, 1158412525070623949, 1328216806844867785, 1189026275511198413,
1281909615004485699, 2201301443851343043, 1369595869456953344, 1363960869942385099, 1391835565042752717, 1343560442216190283,
1325542716310969667, 1267836982460050121, 1281909615004485701, 1153140331249895619, 1383628894136998967, 1384754794043976777,
1385880693950950514, 1415154091528890519, 1398590024367403971, 1402105160885562691, 1153247698865962313, 1482974317158640754,
1197996142708956310, 1489691104764756387, 1911962246698667160, 1341012936976665658, 1485214024480361608, 1306091488772530177,
1414493283967110347, 1372977969500454851, 1324246385359379920, 1267097125351602083, 1411404794002859593, 1298634420962589737,
1347741781683491249, 1246003053263503913, 1242051307130408099, 1343285496628905256, 2201301444065674537, 1292731048143667324,
1153240678965354537, 1338941455094426697, 1640762853442100449, 1631865932185255313, 1196892074519464329, 1918690308652182601,
1480660256416247953, 1194764833871141978, 1191213140709385295, 1781231424284172383, 1336493944171830356, 1486372638106401793,
1666541869059148867, 1524634542054783170, 1637077927228544105, 2165110339820658700, 1769981731338855433, 1305171022595013678,
1193465035962223668, 1738479070694870072, 1163099687018205251, 1807145221085663279, 1304363971353382952, 1302793876310851720,
1153558130566710278, 1374747089696928955, 1378101704087768084, 1160862462169189380, 1444611497375696932, 1875921872425585713,
1283563559727666306, 1153558193956233381, 1671048163771236547, 1383937078640189631, 1665415223922695223, 1372494188223077398,
1587558665815272584, 1810460694269332533, 1630320322305990664, 1959101447495299103, 1601042395686154256, 1819532776510797857,
1639381406277058623, 1307180652747334781, 1780097821364460598, 1193464934004038887, 1809398878517499972, 1163100242221341734,
1732822770533928017, 1158654361507207248, 1804891398378486789, 1370728369792158720, 1323428473699761612, 1324246385533578570,
1176784229400431523, 1153144851700666565, 1184098214125539528, 1173618720690418083, 1169330649870384840, 1174784211744227724,
1172851288222740046, 1234426170817191342, 1242194286871642832, 1278078914443464867, 1161127281525113123, 1365717208767045711,
1212782294887194051, 1227275015728164547, 1220656981957732898, 1153282766238909607, 1660910246717240507, 1673301060948009151,
2201301798138364099, 1374747085399960690, 1381628793555459094, 1235362201448161280, 1810461003533584386, 1959101653671682066,
1819533085765089299, 1594283514109050952, 1634824682138411023, 1603351198303664139, 1342159869407838272, 1485146954207104075,
1153143787488334855, 1666542868661316722, 1524634996393324737, 1482894052733170875, 1198005097715768397, 1814985499214422028,
1630319771547940883, 1775649915680265304, 1223862416939622400, 1282333172793149609, 1365794848723067179, 1369594768997328323,
1156524805346975179, 1238809936154080329, 1201660663868503333, 1263334464485905448, 1187339548838884035, 1181283433254514251,
1153521909031266501, 1768836057750693064, 1336507144783003816, 1212595478559102011, 1358331370334128169, 1323438373599378503,
1201521085891290442, 1183780468895518243, 1173260272917383874, 1171402112903447240, 1245857915576877484, 1154231114396683427,
1599910783460971547, 1259333468846899200, 1739562640443870213, 1600342479348306310, 1163099828822999433, 1733924479037477915,
1156354185319955500, 1153346880456943621, 1444647781321155626, 1447944673327060076, 1379553980974165101, 1524634988872466499,
1953514032331298854, 1487354523344607403, 1367968458965260809, 1271649177985811912, 1164043069362953669, 1188262019776662665,
1162570831952362060, 1310974148657343880, 1231070576206976676, 1342146393861570245, 1371852069593611264, 1190264296750341582,
1171723188252460750, 1260348205539805612, 1248110680687562280, 1154226674474202279, 1379234126872349714, 1368476569491906627,
1157923296090676680, 1221047378351499139, 1199514418547798313, 1222039016981941257, 1160138771011811876, 1203028486831258754,
1194583153991292431, 1340982016375526789, 1282297902521164072, 1280470471551335723, 1153557094303014183, 1666542903105096893,
1383937090456596673, 2201301627331189815, 1524634988872772722, 1343267902175259840, 1810460462325769219, 1377070777596719135,
1378101695448552536, 1594284029480668183, 1160846112269414414, 1304982048290776073, 1192375290053533820, 1336463299595767818,
1772234799186091040, 1628126346807119061, 1920943233643616263, 1593190607222283334, 1814027202899683421, 1746319558243911686,
1157430605066275914, 1446927215003049118, 1803732345612934278, 1358335769928901632, 1323437273008763975, 1190156469282088266,
1258416456350042179, 1264850741088063915, 1228542683917631173, 1222211815286575653, 1154231155198851235, 1366843107948235794,
1323991469820847559, 1369590369476598090, 1190156469317856715, 1182840347793819715, 1180581948904453319, 1153138135852414147,
1194587540023172296, 1203028486628893061, 1209222040466294287, 1153557197367546883, 2237418688109550782, 1669921152535960758,
1673300608757740731, 1199142029397274817, 1235115532858987532, 1813857808288910369, 1807100354791414810, 1374751900067630104,
2165110334467284992, 1160845832020433978, 1782350311595580454, 1817317570891922484, 1301547030059300875, 1163126389934132281,
1924263628801192987, 1187842454642700391, 1271641476627499404, 1365794848756703685, 1215071600638099907, 1235475199261082663,
1166477440544951467, 1190156469138368549, 1182840347793819715, 1180581948904453319, 1153138135852414147, 1269536822570056904,
1262745179245265612, 1154374057350706860, 1153557030932349094, 2237418688109550782, 1669921152535960758, 1673300608757740731,
1666542868661185609, 1598812307070430322, 1194593039378713619, 1228393160635353098, 1377004803688828930, 1372498998593793037,
1378101697529322525, 1304982729003502615, 1160845832020567082, 1343268275820567590, 1733924479037477915, 1158595262783306770,
1961431989082471435, 1446930276089999524, 1480659813924518066, 1340982670419862674, 1811581922297914527, 1483944538496341102,
1154237251826655247, 1524634984576451138, 1663069687554968808, 1383937087233268926, 1228393300232315907, 1809353660006731778,
1374751483450960926, 1588670272070949914, 1307180111669103620, 1161944522258783290, 1300545794950575269, 1153135911528174710,
1153138111640307713, 1153140311738353665, 1153144713007138817, 1153282153153890305, 1153141417792047105, 1381487091659248643,
1152921724920208388, 1155290204848784259, 1803692965032362370, 1378112481167150116, 1157664050454138088, 1233989811193249801,
2165105520865713380, 2165105521002029110, 2165105521136247817, 1233989597047827498, 1153065543957684415, 1154137085579371524,
1378113109242151305, 1163059001956509822, 1444647512775199744, 1152959170510853228, 1307178732902941192, 1304928987285300348,
1156305948508294147, 1595401825853374469, 1301550188454740128, 1158554302678041657, 1152927009688527876, 1155739552910935040,
1099138]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem b0_unsat : ¬ FormulaSat b0_F :=
  checkW_sound b0_F b0_K 10 b0_P (by decide +kernel)
theorem b0_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 b0_fn t → 4 ≤ t :=
  size_of_unsat2 3 3 b0_fn b0_rows (by decide) b0_unsat

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


theorem wires_eq_of_unused_set (B : ℕ → Prop) (gs : List Gate)
    (hunused : ∀ g ∈ gs, ∀ u ∈ usedInputs g, ¬ B u)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hB : ∀ k, B k → k < w1.length)
    (heq : ∀ k, ¬ B k → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, ¬ B k → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : ∀ u ∈ usedInputs g, ¬ B u := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ∀ u ∈ usedInputs g0, ¬ B u := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          have ha : ¬ B a := hgi a (by simp)
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a ha]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
    apply ih hrest
    · simp [hlen]
    · intro k hk
      have := hB k hk
      simp
      omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem foldl_map_length (n : ℕ) (l : List Gate) (a : List Gate × List WVal) :
    (l.foldl (stepGate n) a).2.length = a.2.length + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, hv]
    simp
    omega

theorem foldl_getD_pres (n : ℕ) (u : ℕ) (v : WVal) (l : List Gate) (a : List Gate × List WVal)
    (hlt : u < a.2.length) (hm : a.2.getD u (.const false) = v) :
    (l.foldl (stepGate n) a).2.getD u (.const false) = v := by
  induction l generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v', hv⟩ := stepGate_map_append n a g
    simp only [List.foldl_cons]
    apply ih
    · rw [hv]
      simp
      omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem exists_first_reader (i : ℕ) (l : List Gate) (h : ∃ g ∈ l, i ∈ usedInputs g) :
    ∃ pre g0 post, l = pre ++ g0 :: post ∧ i ∈ usedInputs g0 ∧ ∀ g ∈ pre, i ∉ usedInputs g := by
  induction l with
  | nil =>
    rcases h with ⟨g, hg, _⟩
    simp at hg
  | cons a r ih =>
    by_cases ha : i ∈ usedInputs a
    · exact ⟨[], a, r, rfl, ha, by simp⟩
    · have h' : ∃ g ∈ r, i ∈ usedInputs g := by
        rcases h with ⟨g, hg, hu⟩
        rcases List.mem_cons.1 hg with rfl | hr
        · exact absurd hu ha
        · exact ⟨g, hr, hu⟩
      obtain ⟨pre, g0, post, hsp, h0, hpre⟩ := ih h'
      refine ⟨a :: pre, g0, post, by rw [hsp]; rfl, h0, ?_⟩
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hr
      · exact ha
      · exact hpre g hr

theorem hasConst_of_mem (b : Bool) (vs : List WVal) (h : WVal.const b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v with
      | const c => simp [hasConst, ih hr]
      | wire idx => simp [hasConst, ih hr]

def pickC (g : Gate) : Bool :=
  match g.op with
  | .or => true
  | _ => false

theorem stepGate_const_of (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate) (hg : ValidGateOp g)
    (i : ℕ) (hi : i ∈ usedInputs g) (hm : m.getD i (.const false) = .const (pickC g)) :
    ∃ b, (stepGate n (gs', m) g).2 = m ++ [.const b] := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hi
    simp only [pickC, hop] at hm
    have hmem : WVal.const false ∈ g.inputs.map (fun u => m.getD u (.const false)) :=
      List.mem_map.2 ⟨i, hi, hm⟩
    refine ⟨false, ?_⟩
    unfold stepGate
    dsimp only
    simp only [hop]
    rw [if_pos (hasConst_of_mem false _ hmem)]
  · simp only [usedInputs, hop] at hi
    simp only [pickC, hop] at hm
    have hmem : WVal.const true ∈ g.inputs.map (fun u => m.getD u (.const false)) :=
      List.mem_map.2 ⟨i, hi, hm⟩
    refine ⟨true, ?_⟩
    unfold stepGate
    dsimp only
    simp only [hop]
    rw [if_pos (hasConst_of_mem true _ hmem)]
  · simp only [usedInputs, hop] at hi
    simp only [pickC, hop] at hm
    cases hgin : g.inputs with
    | nil =>
      rw [hgin] at hi
      simp at hi
    | cons a tl =>
      rw [hgin] at hi
      have hia : i = a := by simpa using hi
      subst hia
      refine ⟨true, ?_⟩
      unfold stepGate
      dsimp only
      simp only [hop, hgin, List.map_cons, List.headD_cons, hm]
      first | rfl | simp

theorem reader_exists {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (C : Circuit) (hfan : FanInTwo C) (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val false) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i false x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i false x)) [] (initMap n i.val false) (initMap_simInv n i false x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i false x1) = b := by
      rw [← hev (insertBit i false x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i false x2) = b := by
      rw [← hev (insertBit i false x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    by_contra hno
    push Not at hno
    have hmi : (initMap n i.val false).getD i.val (.const false) = .const false := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      have hfin : res.2.getD i.val (.const false) = .const false :=
        foldl_getD_pres n i.val _ C.gates ([], initMap n i.val false) (by simp [initMap]; omega) hmi
      rw [← heq_out] at hfin
      rw [hfin] at hout
      cases hout
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∀ c : Bool, ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ c : Bool, ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  obtain ⟨pre, g0, post, hsplit, hi0, hpre⟩ :=
    exists_first_reader i.val C.gates (reader_exists f i hdep (hnc false) C hfan hev)
  have hgpre : ∀ g ∈ pre, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  have hg0 : ValidGateOp g0 := hgs g0 (by rw [hsplit]; simp)
  have hgpost : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  have hmi : (initMap n i.val (pickC g0)).getD i.val (.const false) = .const (pickC g0) := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
    simp [initMap]
  have hAlen : (pre.foldl (stepGate n) ([], initMap n i.val (pickC g0))).2.length = n + 1 + pre.length := by
    rw [foldl_map_length]
    simp [initMap]
  have hAi : (pre.foldl (stepGate n) ([], initMap n i.val (pickC g0))).2.getD i.val (.const false) = .const (pickC g0) :=
    foldl_getD_pres n i.val _ pre _ (by simp [initMap]; omega) hmi
  have hA1 : (pre.foldl (stepGate n) ([], initMap n i.val (pickC g0))).1.length ≤ pre.length := by
    have := foldl_stepGate_len_le n pre ([], initMap n i.val (pickC g0))
    simpa using this
  generalize hAdef : pre.foldl (stepGate n) ([], initMap n i.val (pickC g0)) = A at hAlen hAi hA1
  obtain ⟨A1, A2⟩ := A
  simp only at hAlen hAi hA1
  have hB1 : (stepGate n (A1, A2) g0).1.length = A1.length :=
    stepGate_drops_of_const_in n A1 A2 g0 hg0 i.val hi0 (pickC g0) hAi
  obtain ⟨b0, hb0⟩ := stepGate_const_of n A1 A2 g0 hg0 i.val hi0 hAi
  generalize hBdef : stepGate n (A1, A2) g0 = B0 at hB1 hb0
  obtain ⟨B1, B2⟩ := B0
  simp only at hB1 hb0
  have hBi : B2.getD i.val (.const false) = .const (pickC g0) := by
    rw [hb0, getD_of_lt_append _ _ _ i.val (by omega), hAi]
  have hBw : B2.getD (n + 1 + pre.length) (.const false) = .const b0 := by
    rw [hb0, list_getD_append_right]
    simp [hAlen]
  have hBlen : B2.length = n + 1 + pre.length + 1 := by
    rw [hb0]
    simp [hAlen]
  have hres : C.gates.foldl (stepGate n) ([], initMap n i.val (pickC g0)) = post.foldl (stepGate n) (B1, B2) := by
    rw [hsplit, List.foldl_append, List.foldl_cons, hAdef, hBdef]
  have hClen : C.gates.length = pre.length + 1 + post.length := by
    rw [hsplit]
    simp
    omega
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i (pickC g0) x)))
        (post.foldl (stepGate n) (B1, B2)).1 (post.foldl (stepGate n) (B1, B2)).2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i (pickC g0) x)) [] (initMap n i.val (pickC g0)) (initMap_simInv n i (pickC g0) x)
    rw [← hres]
    simpa [Circuit.wires] using h
  have hres1 : (post.foldl (stepGate n) (B1, B2)).1.length ≤ B1.length + post.length :=
    foldl_stepGate_len_le n post (B1, B2)
  have hresi : (post.foldl (stepGate n) (B1, B2)).2.getD i.val (.const false) = .const (pickC g0) :=
    foldl_getD_pres n i.val _ post (B1, B2) (by simp only; omega) hBi
  have hresw : (post.foldl (stepGate n) (B1, B2)).2.getD (n + 1 + pre.length) (.const false) = .const b0 :=
    foldl_getD_pres n _ _ post (B1, B2) (by simp only; omega) hBw
  cases hout : (post.foldl (stepGate n) (B1, B2)).2.getD C.output (.const false) with
  | const b =>
    rcases hnc (pickC g0) with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i (pickC g0) x1) = b := by
      rw [← hev (insertBit i (pickC g0) x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i (pickC g0) x2) = b := by
      rw [← hev (insertBit i (pickC g0) x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hdrop2 : (post.foldl (stepGate n) (B1, B2)).1.length + 2 ≤ C.gates.length := by
      by_cases h1 : ∃ g ∈ post, i.val ∈ usedInputs g
      · have h := foldl_stepGate_drops n post hgpost i.val (pickC g0) B1 B2 (by omega) hBi h1
        omega
      · by_cases h2 : ∃ g ∈ post, (n + 1 + pre.length) ∈ usedInputs g
        · have h := foldl_stepGate_drops n post hgpost (n + 1 + pre.length) b0 B1 B2 (by omega) hBw h2
          omega
        · exfalso
          push Not at h1 h2
          have houtB : C.output ≠ i.val := by
            intro e
            rw [e, hresi] at hout
            cases hout
          have houtW : C.output ≠ n + 1 + pre.length := by
            intro e
            rw [e, hresw] at hout
            cases hout
          rcases hdep with ⟨x0, hne⟩
          have hP := wires_eq_of_unused i.val pre hpre
            (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
            (by simp) (by simp; omega) (by
              intro k hk
              by_cases hkn : k < n + 1
              · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
                simp only [List.getElem_ofFn, insertBit, hk, dite_false]
              · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
          have hL0 := wires_length pre (List.ofFn (insertBit i false x0))
          have hL1 := wires_length pre (List.ofFn (insertBit i true x0))
          simp only [Circuit.wires, List.length_ofFn] at hL0 hL1
          have hQ := wires_eq_of_unused_set (fun k => k = i.val ∨ k = n + 1 + pre.length) post
            (by
              intro g hg u hu hb
              rcases hb with rfl | rfl
              · exact h1 g hg hu
              · exact h2 g hg hu)
            (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i false x0)) ++
              [g0.op.eval (g0.inputs.map fun u => (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i false x0))).getD u false)])
            (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i true x0)) ++
              [g0.op.eval (g0.inputs.map fun u => (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i true x0))).getD u false)])
            (by rw [List.length_append, List.length_append, hL0, hL1]; simp only [List.length_singleton])
            (by
              intro k hk
              simp only [List.length_append, List.length_singleton, hL0]
              rcases hk with rfl | rfl
              · omega
              · omega)
            (by
              intro k hk
              push Not at hk
              rw [list_getD_append_right, list_getD_append_right, hL0, hL1]
              split_ifs with ha hb
              · exact hP k hk.1
              · exact absurd hb hk.2
              · rfl)
          have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) := by
            unfold Circuit.eval Circuit.wires
            rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons]
            exact hQ C.output (by
              intro hb
              rcases hb with hb | hb
              · exact houtB hb
              · exact houtW hb)
          rw [hev, hev] at hsame_ev
          exact hne hsame_ev
    have hC' : HasCircuitSize n (fun x => f (insertBit i (pickC g0) x)) (post.foldl (stepGate n) (B1, B2)).1.length := by
      refine ⟨⟨(post.foldl (stepGate n) (B1, B2)).1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i (pickC g0) x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub (pickC g0) _ hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

def f0 (x : Fin 4 → Bool) : Bool := (60544 : ℕ).testBit (tableIndex x)
theorem e1 : (fun x : Fin 3 → Bool => f0 (insertBit ⟨0, by omega⟩ true x)) = b0_fn := by
  funext x
  revert x
  decide +kernel
theorem l0 : ∀ t : ℕ, HasCircuitSize 4 f0 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ true
    ⟨(fun q : Fin 3 => (3 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 3 => (3 : ℕ).testBit q.val), (fun q : Fin 3 => (0 : ℕ).testBit q.val), by decide +kernel⟩
    4 (by rw [e1]; exact fun t' h' => Nat.le_trans (show 4 ≤ 4 by decide) (b0_lower t' h'))
  exact h
def f1 (x : Fin 5 → Bool) : Bool := (4244162560 : ℕ).testBit (tableIndex x)
theorem e2 : (fun x : Fin 4 → Bool => f1 (insertBit ⟨0, by omega⟩ false x)) = f0 := by
  funext x
  revert x
  decide +kernel
theorem l1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨0, by omega⟩ false
    ⟨(fun q : Fin 4 => (5 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 4 => (7 : ℕ).testBit q.val), (fun q : Fin 4 => (0 : ℕ).testBit q.val), by decide +kernel⟩
    5 (by rw [e2]; exact fun t' h' => Nat.le_trans (show 5 ≤ 5 by decide) (l0 t' h'))
  exact h
def f2 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)
theorem e3 : (fun x : Fin 3 → Bool => f2 (insertBit ⟨0, by omega⟩ false x)) = b0_fn := by
  funext x
  revert x
  decide +kernel
theorem l2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨0, by omega⟩ false
    ⟨(fun q : Fin 3 => (2 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 3 => (3 : ℕ).testBit q.val), (fun q : Fin 3 => (0 : ℕ).testBit q.val), by decide +kernel⟩
    4 (by rw [e3]; exact fun t' h' => Nat.le_trans (show 4 ≤ 4 by decide) (b0_lower t' h'))
  exact h
def f3 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (tableIndex x)
theorem e4 : (fun x : Fin 4 → Bool => f3 (insertBit ⟨0, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel
theorem l3 : ∀ t : ℕ, HasCircuitSize 5 f3 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f3 ⟨0, by omega⟩ true
    ⟨(fun q : Fin 4 => (5 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 4 => (5 : ℕ).testBit q.val), (fun q : Fin 4 => (0 : ℕ).testBit q.val), by decide +kernel⟩
    5 (by rw [e4]; exact fun t' h' => Nat.le_trans (show 5 ≤ 5 by decide) (l2 t' h'))
  exact h
def f4 (x : Fin 6 → Bool) : Bool := (18445336428154978304 : ℕ).testBit (tableIndex x)
theorem e5 : (fun x : Fin 5 → Bool => f4 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem e6 : (fun x : Fin 5 → Bool => f4 (insertBit ⟨0, by omega⟩ true x)) = f3 := by
  funext x
  revert x
  decide +kernel
theorem l4 : ∀ t : ℕ, HasCircuitSize 6 f4 t → 8 ≤ t := by
  have h := size_ge_add_two_of_restrict f4 ⟨0, by omega⟩
    ⟨(fun q : Fin 5 => (12 : ℕ).testBit q.val), by decide +kernel⟩
    (fun c => by
      cases c
      · exact ⟨(fun q : Fin 5 => (11 : ℕ).testBit q.val), (fun q : Fin 5 => (0 : ℕ).testBit q.val), by decide +kernel⟩
      · exact ⟨(fun q : Fin 5 => (11 : ℕ).testBit q.val), (fun q : Fin 5 => (0 : ℕ).testBit q.val), by decide +kernel⟩)
    6
    (fun c => by
      cases c
      · rw [e5]; exact fun t' h' => Nat.le_trans (show 6 ≤ 6 by decide) (l1 t' h')
      · rw [e6]; exact fun t' h' => Nat.le_trans (show 6 ≤ 6 by decide) (l3 t' h'))
  exact h
def f5 (x : Fin 4 → Bool) : Bool := (60608 : ℕ).testBit (tableIndex x)
theorem e7 : (fun x : Fin 3 → Bool => f5 (insertBit ⟨0, by omega⟩ true x)) = b0_fn := by
  funext x
  revert x
  decide +kernel
theorem l5 : ∀ t : ℕ, HasCircuitSize 4 f5 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f5 ⟨0, by omega⟩ true
    ⟨(fun q : Fin 3 => (6 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 3 => (3 : ℕ).testBit q.val), (fun q : Fin 3 => (0 : ℕ).testBit q.val), by decide +kernel⟩
    4 (by rw [e7]; exact fun t' h' => Nat.le_trans (show 4 ≤ 4 by decide) (b0_lower t' h'))
  exact h
def f6 (x : Fin 5 → Bool) : Bool := (4244174848 : ℕ).testBit (tableIndex x)
theorem e8 : (fun x : Fin 4 → Bool => f6 (insertBit ⟨0, by omega⟩ false x)) = f5 := by
  funext x
  revert x
  decide +kernel
theorem l6 : ∀ t : ℕ, HasCircuitSize 5 f6 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f6 ⟨0, by omega⟩ false
    ⟨(fun q : Fin 4 => (5 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 4 => (6 : ℕ).testBit q.val), (fun q : Fin 4 => (0 : ℕ).testBit q.val), by decide +kernel⟩
    5 (by rw [e8]; exact fun t' h' => Nat.le_trans (show 5 ≤ 5 by decide) (l5 t' h'))
  exact h
def f7 (x : Fin 6 → Bool) : Bool := (18445336428238864384 : ℕ).testBit (tableIndex x)
theorem e9 : (fun x : Fin 5 → Bool => f7 (insertBit ⟨0, by omega⟩ false x)) = f6 := by
  funext x
  revert x
  decide +kernel
theorem e10 : (fun x : Fin 5 → Bool => f7 (insertBit ⟨0, by omega⟩ true x)) = f3 := by
  funext x
  revert x
  decide +kernel
theorem l7 : ∀ t : ℕ, HasCircuitSize 6 f7 t → 8 ≤ t := by
  have h := size_ge_add_two_of_restrict f7 ⟨0, by omega⟩
    ⟨(fun q : Fin 5 => (24 : ℕ).testBit q.val), by decide +kernel⟩
    (fun c => by
      cases c
      · exact ⟨(fun q : Fin 5 => (11 : ℕ).testBit q.val), (fun q : Fin 5 => (0 : ℕ).testBit q.val), by decide +kernel⟩
      · exact ⟨(fun q : Fin 5 => (11 : ℕ).testBit q.val), (fun q : Fin 5 => (0 : ℕ).testBit q.val), by decide +kernel⟩)
    6
    (fun c => by
      cases c
      · rw [e9]; exact fun t' h' => Nat.le_trans (show 6 ≤ 6 by decide) (l6 t' h')
      · rw [e10]; exact fun t' h' => Nat.le_trans (show 6 ≤ 6 by decide) (l3 t' h'))
  exact h
def f8 (x : Fin 7 → Bool) : Bool := Nat.testBit (18446743854666215424 * 2 ^ 64 + 18441941406919426048) (tableIndex x)
theorem e11 : (fun x : Fin 6 → Bool => f8 (insertBit ⟨0, by omega⟩ false x)) = f4 := by
  funext x
  revert x
  decide +kernel
theorem e12 : (fun x : Fin 6 → Bool => f8 (insertBit ⟨0, by omega⟩ true x)) = f7 := by
  funext x
  revert x
  decide +kernel
theorem l8 : ∀ t : ℕ, HasCircuitSize 7 f8 t → 10 ≤ t := by
  have h := size_ge_add_two_of_restrict f8 ⟨0, by omega⟩
    ⟨(fun q : Fin 6 => (24 : ℕ).testBit q.val), by decide +kernel⟩
    (fun c => by
      cases c
      · exact ⟨(fun q : Fin 6 => (22 : ℕ).testBit q.val), (fun q : Fin 6 => (0 : ℕ).testBit q.val), by decide +kernel⟩
      · exact ⟨(fun q : Fin 6 => (22 : ℕ).testBit q.val), (fun q : Fin 6 => (0 : ℕ).testBit q.val), by decide +kernel⟩)
    8
    (fun c => by
      cases c
      · rw [e11]; exact fun t' h' => Nat.le_trans (show 8 ≤ 8 by decide) (l4 t' h')
      · rw [e12]; exact fun t' h' => Nat.le_trans (show 8 ≤ 8 by decide) (l7 t' h'))
  exact h
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [13, 15]] 16
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f8 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_108182__k10

theorem PEqualNP.Outside.V_meta_108182__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302099696471605653622751232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302099696471605653622751232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108182__k10.upper, PEqualNP.Outside.V_meta_108182__k10.l8⟩
