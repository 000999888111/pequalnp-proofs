import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104993__k10

namespace Cert0
section

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def fn (x : Fin 3 → Bool) : Bool := (232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def rows : List ℕ := [0,1,2,3,4,5,6,7]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def F : List (List ℕ) := enc2 3 3 (rowFun 3 fn) rows

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw_0 : List Nat := [
(635253623301732186292148445492405366759075059436499532161699482162071275684682661319649453172436446832575117898009986673636822732549180596553389252101934472815210858927762460755808459148090768479836889872154075639858737777860771719001230817073543208141805762072794083291498984380991865344 * 2^64 + 8077211433545238529),
(609082165987387218951299941778800251913906852541409453572197848149645442755843630511152322748404160439754208790367704380832298920401447918009274976202645164944009434084212247565041153318949288886568829082340924368084639688696233738615916026477416612433039154851658168739237026987889396608 * 2^64 + 49478023249920),
(609140849956502316802116230260556363233649638680426246883527960988764037110052475358522262828984118694603971736360446718070911847450074932177877947853219563244333001858716512247700647368417591858772017902980300247471646517327974179900414360577534951422269405700562880752296007118585074304 * 2^64 + 78383226880),
(609082125782298520273380487235088401945540896475802902435076084470061763842108851303663210831209492631244574017906114925192535471889170109734300853545048870615220797834563524806106369887065755774361216927183732798658323313053822921269706911068047382097863979544838044154844553608498774016 * 2^64 + 109521666048),
(609082125712588206802581359454925793651062938983409535053696659904635050491059945438409649660605963167048318397839207654435466097193793593925392581337463835460389540790492966004226025396558177148025194875937416036685278482381845869574889007538869368719717182658299151252599057778277884040 * 2^64 + 1152921504606978175),
(738280782379190021548298243512503841989822090655538013017680760213054533439828517354579935388355565047815347450755297664053466521556524636842060340784649536338384864204860413869282721104830769550614016095788085335474300362324599827521148508262129535137949368901675869855090077649839598154 * 2^64 + 9411580017567072256),
(609082125712499942522086399242199269429764178599687970429244153575809293172901631404100941617625641201581557264463041761466198167589006464829838568925197967494336908542730968738303745555122182226051362376540550306717896691071102633152088517771972979731274652704720635277342942396233547776 * 2^64 + 230911194),
(567251933470833993071770667324028228809837418235547813055332893110634100784456014078204465673887768016738404766156377048665842149942362101665813667717893457711399398974403333260607303556174368618102720559063506014277553065062667880308951927318061097340410272771508755807405604864 * 2^64 + 0)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 10 c_Kw

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_P_0 : List Nat := [
(885214296060870472798930213855489116481859866314420921728785362830879472173574612378245637747250897963237661663051662531623461466310649984591671465521783777250355765221100490656277946458924474846399236349036660598554005122384303901543424378418681185113029895476245792598452516168044718768 * 2^64 + 8264966420661472488),
(749123820144500792490792112093430172684560661015262060726150288031449370299517851142580182599427833800739753487463887131925614825400548873828448676602621791090573425165526619541265076930090312658576157997993587802546354206364259682511262469032974922521554160752368253469194820418481422394 * 2^64 + 3822699756023686144),
(1010048412742472496859096176898184739798440254951200974887879808437350484015188740512333675638649838955200552895263687922790746688950517013164061340058080267958430750508313844325519410293170199572031153650920888383922258798041826612373344318122266218018097664206861682120973266253817393300 * 2^64 + 12904162244578967757),
(707354286504147965741645501489873541940044100296863391234913567638178133580727392113188042059932411251752214263043438503053250816202090029725865052178543666862501025809318298442367721203955709914197506755184539155949420435551896271044778455712695072319270978924212496777495829763521136836 * 2^64 + 1340972255007640597),
(630495823804992118748284999302535509561722304798965509854368333552576198917872908162933096721491312782131197794749750799430798029095998883923555973035363002185684131185926733118250020896257061248647616111289485078224447257171100762972587992484348640451532156775989676933187918036737158105 * 2^64 + 1640762995179166943),
(725090467518277465807746331811751558234219805387159305826861364523323478311381776684827271135014169660230281833631007133662923977232937489427658641054521004184962324420877270215987720963721522362326872969402834599255706894901588574414683562065859240103088106739317599928444692481808886023 * 2^64 + 7503012926425926665),
(758640728572035282480955336560403390944955916398638425491612503822438161695511225315066967842503559534946171247380889582676886973126890106481203948152512370105150785071506018104182251732878158026529384934554162892663021601084447630721138013608986915546484538403744753739473540171313688776 * 2^64 + 9658012496603327742),
(609272978339015029319374141535552309791547617711619188377585462101809105917321373353007520988197609151540155968785142966098070306487749755935172885760855164243486718489938672311674669768793438169572580433667015114151478601839652371095334443089939225713719123524140181212532442293496135354 * 2^64 + 3737050074875931978),
(805514417197769496717637990220062016879298422872765331738417103906295472325653786278969057124632183405247854933213918876138771972090606349263624903617606713178334719925172917037318127639200223241474639824686038544743646905883509538972416479217050291306254750215689349808363047631434445327 * 2^64 + 508041518723052779),
(934596539407983087288321057696548603646051594591073917186902015672907128481456367404965567251264047366250984601740229385590610123329651337548305293073159509519991252247887521512013079358871613163416140995794737048023246556827033871313807484899474292771269357289155952338120633047493069261 * 2^64 + 1483039188406449387),
(610931605884913610074148646376905642548957490689361400658236389479651105759209321917202554246434051451576473478268171882586812441962810943258671635355959277175416354243834041025689714976457401921050190209043824661788666481243115108673559402989948798809570774526022494118494438275075746113 * 2^64 + 7101073986071560360),
(703755870602918683912909667807764427564135322908895120955350911016579283748318490057029875412506746171678195331621004710187309026308307390198679435286823171064944869915199366041248200193817293564520088924985379710512070827217113363416864239385167737658283404916837799631247954011535131211 * 2^64 + 8070875908098243584),
(609417904408196756953213733500045650951264835377543293992805517675109132612625453223561693543516410867655764902655818074627897418655713137697701455945909247668708794427114261525938255552089439084112895948216407180103990471172638484991514909713441836444929158357822093783770078782329201946 * 2^64 + 13940554163824983758),
(841677950887511206901993074771546895213480893813935634486878274542043249242167637174335289616069199723452118514425049732767142663614211192517690040442948531121559920810430094539293086127908881814208887745484893506596006525912760620097072600311413329887180782597630798531393228154485306127 * 2^64 + 2819518283781704941),
(773886081917328353074668236961635921651991301912889135917058690274602442122761076961753383048008992717724088794674678035139764872644201846836938309947816701523741835507934939101958845876940567385971790781750666967234267370693678256366773167029757130816092614295999613720735415246446076032 * 2^64 + 4119833928483416155),
(613303356602653502799745445824779153769394601636268725002060204817585315825792398391174698121625422991188820120160903309567505875742005783441373492975430460714099547158852653744026891270005361638207057376932867123696584085758222868949359082268474090532571467302488217902409825244137862860 * 2^64 + 8127391104195627075),
(686135232520155321790509188543985287476302260231276677721042903084122511129796799847649793650994854207486233545861847704365395827391175383746217877369696668090912708513604645753347843081939047986184054869644898581404892282375801572289848574404124149670765735781805194146800886229302733768 * 2^64 + 5241101631489449005),
(612114974021573040578792724574344887997582573423845962213496689056765720322575815809278933404455213138406706001463407748288596442112297112058146995267816895620493627710877379602343328605611332476912588971817725206802577023122437573513507234834159471345776967813958427784646158794991748362 * 2^64 + 6922359262925587116),
(687012563469994203343362642386214330092833343350287612765256732124960247973254659579442916665088147472080596936804529128275172166194726855910314208593035731355047896175706998000316332988091800483895703972713903697520814160106611673468338205405031183005258049146840564108429762943646671622 * 2^64 + 16949473121617394744),
(652077825867008933436152112438351953442483704636333387176578530087125609416310003115435450784641934865317810793334307099577723556203382324476427679190255565208290998073887962363633680519342357992181289096967429072035769270980773656978390997170018284121119782909947867440632640676569583761 * 2^64 + 12682351260388693009),
(456381809194248752965229034305104079114065785264567960069171521771887509199280316861329506833284619384985029159765076597667481850467442938718237559532767909399116395907007582460938610607811743824417676140920547646744024363949967574048637522 * 2^64 + 5764751879190290672)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 10 c_P (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (fun x : Fin 3 → Bool => (232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 3 3 fn rows (by decide) unsat
end
end Cert0

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
   rw [hst] at this
   exact this
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def tableFn (n a : ℕ) (x : Fin n → Bool) : Bool := a.testBit (tableIndex x)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def assignment (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def fn : (Fin 7 → Bool) → Bool := tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node0 (s : ℕ) (h : HasCircuitSize 3 (tableFn 3 232) s) : 4 ≤ s := by
  have bound := Cert0.lower s h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node1 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 59392) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 59392 (Function.update x 3 (!x 3)) ≠ tableFn 4 59392 x :=
    ⟨(assignment 4 3), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 59392 (Function.update x 3 true) ≠ tableFn 4 59392 (Function.update y 3 true) := ⟨(assignment 4 8), (assignment 4 11), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 59392) 3 true s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 59392 (Function.update (x ∘ ![0, 1, 2, 0]) 3 true) =
        tableFn 3 232 x := by decide +kernel
  have lifted := yn (![0, 1, 2, 0] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 59392 (Function.update (x ∘ ![0, 1, 2, 0]) 3 true)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node2 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 59560) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 59560 (Function.update x 3 (!x 3)) ≠ tableFn 4 59560 x :=
    ⟨(assignment 4 6), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 59560 (Function.update x 3 true) ≠ tableFn 4 59560 (Function.update y 3 true) := ⟨(assignment 4 8), (assignment 4 11), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 59560) 3 true s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 59560 (Function.update (x ∘ ![0, 1, 2, 0]) 3 true) =
        tableFn 3 232 x := by decide +kernel
  have lifted := yn (![0, 1, 2, 0] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 59560 (Function.update (x ∘ ![0, 1, 2, 0]) 3 true)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node3 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 4240476288) s) : 7 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 4240476288 (Function.update x 0 (!x 0)) ≠ tableFn 5 4240476288 x :=
    ⟨(assignment 5 6), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 5 → Bool,
      tableFn 5 4240476288 (Function.update x 0 b) ≠ tableFn 5 4240476288 (Function.update y 0 b) := by
    intro b
    cases b
    · exact ⟨(assignment 5 0), (assignment 5 22), by decide⟩
    · exact ⟨(assignment 5 1), (assignment 5 7), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 4 (tableFn 5 4240476288) 0 s dep nc h
  cases b
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 4240476288 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 false) =
          tableFn 4 59392 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 59392) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 4240476288 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 false)) =
          (tableFn 4 59392) from funext link] using lifted
    have bound := node1 u small
    omega
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 4240476288 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 true) =
          tableFn 4 59560 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 59560) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 4240476288 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 true)) =
          (tableFn 4 59560) from funext link] using lifted
    have bound := node2 u small
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node4 (s : ℕ) (h : HasCircuitSize 6 (tableFn 6 18442504359028752384) s) : 8 ≤ s := by
  have dep : ∃ x : Fin 6 → Bool,
      tableFn 6 18442504359028752384 (Function.update x 0 (!x 0)) ≠ tableFn 6 18442504359028752384 x :=
    ⟨(assignment 6 14), by decide⟩
  have nc : ∃ x y : Fin 6 → Bool,
      tableFn 6 18442504359028752384 (Function.update x 0 true) ≠ tableFn 6 18442504359028752384 (Function.update y 0 true) := ⟨(assignment 6 1), (assignment 6 15), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 5 (tableFn 6 18442504359028752384) 0 true s dep nc h
  have link : ∀ x : Fin 5 → Bool,
      tableFn 6 18442504359028752384 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 0 true) =
        tableFn 5 4240476288 x := by decide +kernel
  have lifted := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ u reduced
  have small : HasCircuitSize 5 (tableFn 5 4240476288) u := by
    simpa only [show (fun x : Fin 5 → Bool =>
      tableFn 6 18442504359028752384 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 0 true)) =
        (tableFn 5 4240476288) from funext link] using lifted
  have bound := node3 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node5 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 59584) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 59584 (Function.update x 0 (!x 0)) ≠ tableFn 4 59584 x :=
    ⟨(assignment 4 10), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 59584 (Function.update x 0 true) ≠ tableFn 4 59584 (Function.update y 0 true) := ⟨(assignment 4 1), (assignment 4 7), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 59584) 0 true s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 59584 (Function.update (x ∘ ![0, 0, 1, 2]) 0 true) =
        tableFn 3 232 x := by decide +kernel
  have lifted := yn (![0, 0, 1, 2] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 59584 (Function.update (x ∘ ![0, 0, 1, 2]) 0 true)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node6 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 4240482304) s) : 7 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 4240482304 (Function.update x 0 (!x 0)) ≠ tableFn 5 4240482304 x :=
    ⟨(assignment 5 12), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 5 → Bool,
      tableFn 5 4240482304 (Function.update x 0 b) ≠ tableFn 5 4240482304 (Function.update y 0 b) := by
    intro b
    cases b
    · exact ⟨(assignment 5 0), (assignment 5 22), by decide⟩
    · exact ⟨(assignment 5 1), (assignment 5 13), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 4 (tableFn 5 4240482304) 0 s dep nc h
  cases b
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 4240482304 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 false) =
          tableFn 4 59392 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 59392) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 4240482304 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 false)) =
          (tableFn 4 59392) from funext link] using lifted
    have bound := node1 u small
    omega
  · have link : ∀ x : Fin 4 → Bool,
        tableFn 5 4240482304 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 true) =
          tableFn 4 59584 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) _ u reduced
    have small : HasCircuitSize 4 (tableFn 4 59584) u := by
      simpa only [show (fun x : Fin 4 → Bool =>
        tableFn 5 4240482304 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 true)) =
          (tableFn 4 59584) from funext link] using lifted
    have bound := node5 u small
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node7 (s : ℕ) (h : HasCircuitSize 6 (tableFn 6 18442504360303820800) s) : 8 ≤ s := by
  have dep : ∃ x : Fin 6 → Bool,
      tableFn 6 18442504360303820800 (Function.update x 0 (!x 0)) ≠ tableFn 6 18442504360303820800 x :=
    ⟨(assignment 6 14), by decide⟩
  have nc : ∃ x y : Fin 6 → Bool,
      tableFn 6 18442504360303820800 (Function.update x 0 false) ≠ tableFn 6 18442504360303820800 (Function.update y 0 false) := ⟨(assignment 6 0), (assignment 6 26), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 5 (tableFn 6 18442504360303820800) 0 false s dep nc h
  have link : ∀ x : Fin 5 → Bool,
      tableFn 6 18442504360303820800 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 0 false) =
        tableFn 5 4240482304 x := by decide +kernel
  have lifted := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ u reduced
  have small : HasCircuitSize 5 (tableFn 5 4240482304) u := by
    simpa only [show (fun x : Fin 5 → Bool =>
      tableFn 6 18442504360303820800 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 0 false)) =
        (tableFn 5 4240482304) from funext link] using lifted
  have bound := node6 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : ℕ) (h : HasCircuitSize 7 (tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088)) s) : 10 ≤ s := by
  have dep : ∃ x : Fin 7 → Bool,
      tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update x 0 (!x 0)) ≠ tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) x :=
    ⟨(assignment 7 52), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 7 → Bool,
      tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update x 0 b) ≠ tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update y 0 b) := by
    intro b
    cases b
    · exact ⟨(assignment 7 0), (assignment 7 30), by decide⟩
    · exact ⟨(assignment 7 1), (assignment 7 31), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 6 (tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088)) 0 s dep nc h
  cases b
  · have link : ∀ x : Fin 6 → Bool,
        tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 false) =
          tableFn 6 18442504359028752384 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ u reduced
    have small : HasCircuitSize 6 (tableFn 6 18442504359028752384) u := by
      simpa only [show (fun x : Fin 6 → Bool =>
        tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 false)) =
          (tableFn 6 18442504359028752384) from funext link] using lifted
    have bound := node4 u small
    omega
  · have link : ∀ x : Fin 6 → Bool,
        tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 true) =
          tableFn 6 18442504360303820800 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ u reduced
    have small : HasCircuitSize 6 (tableFn 6 18442504360303820800) u := by
      simpa only [show (fun x : Fin 6 → Bool =>
        tableFn 7 (18446742978476113920 * 2^64 + 16186148170223321088) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 true)) =
          (tableFn 6 18442504360303820800) from funext link] using lifted
    have bound := node7 u small
    omega

end PEqualNP.Outside.V_meta_104993__k10

namespace PEqualNP.Outside.V_meta_104993__k10
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [10, 15]⟩], 16⟩
set_option maxRecDepth 100000 in
theorem upper : HasCircuitSize 7 fn 10 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_104993__k10

theorem PEqualNP.Outside.V_meta_104993__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446742978476113920 * 2^64 + 16186148170223321088) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446742978476113920 * 2^64 + 16186148170223321088) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_104993__k10.upper, PEqualNP.Outside.V_meta_104993__k10.lower⟩
