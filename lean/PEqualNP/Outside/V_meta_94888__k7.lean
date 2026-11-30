import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_94888__k7_aux

namespace Donor
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := (2047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [6]] 7

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 4 fn 4 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
91289769154130143655424045403526469443423587621072968286159529828351643760511493122991193895608864332225970145326763012943498641670482730541139310410461653490869631606490593016205870900684005166402918020303036934196884245948180099909477063174054003855535557864279159113443100540138960707624406625248560025601,
89884656743115950138397267817165789710523893735202434751467870112704185926925340007555600096213997388911796645996693008897916977740602108331031371761214968877671434110944880734749028118099021371944385634756052835943726063960924004256475602863936775857838609794282010857680833149912716345125563450670146650112,
93836574278795752094939300776946130694514266896758703636459875783219089248258883035103183325576597955327717139098529115516180800332915957096984959415949365859523559122390983019830739599792913031752913542286430109265741814872881475884492787282923607531312236599580547715776241483747408526370573670150528040960,
89884656743115795386465259539451236680898848947115328636715040578866337902750839546572031858770656371152693521608695222455185918317183962905219375586534666595503288685243880638533589966636265629962071492764563503660737527002790138960510031032690012414552046253427841047895428674830209304797251443304245155840,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935845029994540808054448818834051624531138183538399201435991781084191905109685398906439994073342094486627443430595544417258185546027901487174590997632897185074564410151312011501120515723371070095360,
89887999849970603422163885718715181063332362236726575568665572219338195886584180267040246347908943495982623709464965702145854511011832972993274786740294733173665485372098862458733755640731740278881606654865686434927824355512149335182502831406994916698854934891119551803040375457175001377197564827888636657664,
97784675402179153876456354319979077423278538369625124803300588560881352554605878257296654784357541468446344846408239277862475092490734917719058375333724604518018011936769424661888766913764591735067365678034476860840664119653276327187113153324651741558978041981474722307529947027107897885605666891494620197021,
89884656743115795386465259539451236680898848947115328636715063084108522373278783044047637020222331569387947303333755866564143816384140856951270463374496596713612075492691073639889979556832826232504273561988023818396482995440945110736725735958925044893261003446151613292819224915223312070238382444239491805365,
89884659139361198631315287313107678897470372967303610127973635509561332316422784754232884413386810083451559829122240532130374966352056367140790908065325923058556731696990096511937691394500823471141973404266718240589719926006933343366556454695724631833414577059787294709719193523985422830931792132722550374400,
89884659327712366192998459180748245177825952831459716950485239443972820303859990102155780672344520201339939893734457578568991890587236996298303207650137886661800590067636713409777522725072293732504048866709370997311739352046920706285913432425727446632266091856312944489830027570438443762384832222692739383526,
89884656743115795386465259539469863483890017690296030090572630675736397570729430949135278182083343612481336913407441535050513845053451674441677512006836722024948223728971918164290784550263817330122319273350963697925771934721580391720329844219527856099451530684628182541358304682152333481701244424899476324600,
102618660916085363475822082391438498936165518395870874144582749493476971434561229286853973292565186074600798487645635395170704893276271580574103676397615114468785681235572018702631790719832375856746330535349205519099348758865151061775514663110346636348333133445236089563642271771056050028564798149912770379776,
89891214375791775342469552482813414697415844028845074697309877341962916068882623011860507201706706773888764284138310063040445144190157650888161580533950492542616670703162965680192817864031841199944462103572480445171215163299486896984860002311052666377481238233422567593461207706095919505026803452021360369955,
89884656744935610496540391893058883933073774457170516560694589992230658969641801036958689207772335934098169884580957762453591934176411188694653313562237058383295752628746133971842412008192487627897351171270666078608115808829914932446325416483806369334458852473860788181361799170957800263788632024152073568256,
106351047736932428001708906201467170212679433774271018626755385724082272911987052328494976699731273755935844992782550747611542986182073682324840758780538458717938990820080380747001926102003462826585942013148565115052394156856627286131748124134731489376745240034002888689682278327631428426710330813209619988480,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
78804012392788958424558080200287227610159478540930893335896586808491443542994421222828532509769831281613255980613632]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
100726441263663773210371844234885015523922834280889789243151640535684110770944622690297305378220417860261785320679598597222393423409359199709834461989197287509513986210626113784860629226623459555158135220314205906006590631375167720956494044384916354955230498906160210225149852085609597469643123195066314641783,
103541084149236524000929291650415131849412435307412172780903708918193019494069812189032333962662735419416960611597065759856187969130419824330513714624148312320371027886488103053058159038024596781956419363684938939673998641341379611093605194252203362218014965643957034177522117004043955133438250757123885066914,
142777098822162194166739363198621686149423835470162429975721828403920500336284650297332782529839103273849375083151319780454177918006572279526584082721604315774806739626463983927112828025563803813544668175906375883663816766675974598855403194105758713891476020541247132398628563029469313114139440006279264323910,
103873569930553070631307403434972241205502562655079488983066634398323850231413423368411063045503252416225259774589954260570832165517661742156855603582936552576138389025051870750828927255838549636484917892633550840639242230657842865010283133095094517911444246780709695925199843558568763895508406760296709200160,
94676388393232016405012114374049962518212660006616810761277905816865721611085948750937569560849389103969371793894468774690750860363289460089225193510613916179356306404640202788000271897331863313369789784570653006808276447438768288478396030129864193613572902909937022435823701538795094152540179314449274902915,
89893453914566819184658448656956895991359026474371401932592988511924517613474434266551995201739326778690534369311798976249881650676251133048494392713878539968401558225096828564932067226497961583712170608790274576823520129548510911846634465562049446432440057301351654102785256467130824799711206728438879832324,
98801796379410517159758057412264825827605098373872796556463335740525340875784553896112684559005343206078971895861030418015306962022237859818067084864491943664425661352288593676404117104637412096515817676115055446078818025417170199333822780877727662141512167855153621210458842338709601641275703537224746047612,
129478109632608309092602902023581037928641668521612945022342073792797084491445156435038031818379014068009445201514088473136452861336084434599640611660657426645084356506285922189431244938550547028688053705491387875011517764264794019789668468175579468500049780074213742665665781182952942141964303498973616175123,
98186259607079291105639791255507618496721714186771975782849538322568542726069183607921005151687007500908952505286214958068665813516740350895917654977734193075762940175971546258091427521017325845839895796672468961972603606378466579148334250119013050560607516900825530128000000911546068876195523362434441250915,
129478057082772586106200566829292072120471666507545521520341955496913398375829002446444784979761075254907844995272214976842291386833990737395706186857397593231477725573595054883645219183127674440524118404454110544194861625118660857097953804913490604923113455858254900699688028666538487991485792179522139621881,
94414116550698048184032295902888742061619107902096106010398721917745858335823560334951576058249086929311169064981494566438917873623122348700442866280995636357095620556113550718505101848385608484362600238489428436109219678886433899670098982129326508603733845617439030802259214783787673198488016402083938582790,
108230277636108400412043156615457948624782336696223201242886709649167822458007690853061508422396337812139902543757692221519930490108819073355792269275335751764779360272657692932523243797039301756988859061613705461049579368106311038928985394763383175470870160403764813713038666714203839389801084399556850040834,
94414116550698048184032295902888742061617488720044797899538469884520755198021960721701936487979661935998207062675851796001328523131233175726797978180086310856078678187366585283097511799036025905416762538848750860701039121321765460149937005526180007309029999185798520088378302160471676115155504420230376464443,
103448715973100315235803880023667983377927282503965811682183332948459837811129913535563738276433598834134645709598464738133429124922924440261786629944238465010990157829758630931690632958386125294015438418488784465766762517060440942032346149012357507333020137446330899276766401622426797896553197483063121231874,
98146611559791784900898939179253226829096707158227098838845445044603052373295147442519476019311832533648664571248551436911751069443339561062646451753433857327721843382227195310887864653140808105724343198151042185582181751843962213592833587973084880892584219499966300091031939664104476928844613522101660921861,
89994554914790594160303111442769126865254083427803524182543600619585163558316997369876950026942981918480606133449359417552828857936816860174452177862505603438066518084049974381183882892633894739359409021092837609095933014011574095859711438587209856009121253901487768154685823462715241634913456649983226624503,
93195728243759807002918773945745156325879413008861577151946835140698176963806083147895851661158808632344105244166456713827251439463416148693118795010564305947581158859809262520624671995244863772012060773696909147183266725219167570686302456706204847126183031698517437916503254419036390897847585909063503370342,
103453024698347063505720396115941117060521302076847719861868199143099023758797217260775409608429025114861595410112947005236720075318722109637723821094018068573391903480744423092260168950017564853275353545644943587339035529295408550945780596285865931561750612201122858505978067228332188233351876315022140924207,
102056395555312876196737267835927934501770949657417911333383958335552241750415269405096369566350443727204808215916593929323325483036865830505832233415948341392456518967701488288375086427288715593188238013155391112494699462227157968799955136830533103105527166674320790323021259818063063730285599452956960862215,
119423970187465538298692945776802948229592268299098666539097659515702251802935277526755157611538038687611070222015641806104189843526091025335040093294539059026140228106886090952793800413441196292582211203019282614795426921065848368350558732716094904157534368188823325732242211193498186452471302431556986151836,
101435641885505824690123662448666431514059224765927341922815335032692150255267678863608494442818752789071762880838674593216510281198068327837773693436565788575100237254599588347923200891507370978541395826080217965718966366137936230465516457543347791933597507423499221471202004587029339270913435440304209252784,
103629503031086124185578388416101832788455313051556535810499737150520569371657782203498075335679452062726243104757826774876150638162430639965299779820561403605461155593836456770661749474553279153805741747689458862449948891142003725549821074231334773667354098335320158762431625009589334508843693455379450671535,
136109302368416991212315300704919352287806173534930765335986930602017346676805604868070765873290888571335643978308277304535728632624965170790395282698739168355805422596755890673488895736660535951272741546733366636747826171357666752479772617380161974885933149574493870093024454843285468363647284200546862367077,
118549018941994332532305004944393332079406964908558266445199011409486797884318121238113163522695327766904070289460587944141450040526658319540806636404089154403848534366119081343812265021836316938484123050560848316842035210692276327068255128999359847350051954752189877366558304665650069903920629269045552472064,
138297420206203711128002072079433944565637073869991590556526156157005221138810703743238654113334189388567409430540188744595593960977280483274398516195398499895452108669608166896861994552466264317030687893434791696285562420356093859369132867979797977639225652598457545021077206453106876543887395328760473657520,
139439284194152310466699625836134115400804036508027780454799356733380943856204392207352731864815811441413439871311047395690119786528033412767275370675068068621864718855109973182775636476668016614880393842756779996112782253404004713837721825604206899288165866715507236158329275012420786397135021969722812053667,
103367193464386442315865327548002539371635945318023979423357646660600081498997989090678430625174629203419970878657503842491232179180299988197348546372099897238208136052445975810169351487542682968805256605606118173902043402126555590451589201387961820281990458585718438383639510921130076642051178532468865317123,
109460372916685485945117950911078094888061242623759080064509279117717726474648586272431166612218146861105343407275845340573585312634258612922521125905005640170258033255455027192819831486761730828718213226594452966637113163825257540870585133246698750777973439951923320198856874673841317531466797464969533815184,
151470256942740133408165412267526577222196391689387872160537685619106605723646171466603413664498263331558710508173458112873097974351264707326167557158077081220274518474655604134837963665742966388190957915307297453431359953709646472870795927487354527351733590161981605006103227029838202735036883255202216157696,
109941992816190028038800144346877671861978911388055862297805925080293778870749005176262277130569510041002561789548655034607922350292861280554380856851786774595298278445953262765344525786839467353136143727868685273980447773941919104569404821465114350948058028302462279721296841461306521373591879888415730811093,
103448229557196962574273371280629215302003151444830644351241966371721232413933027558057859939013103214501224191360743952243508621265354940200136312905661113268937229545040708064072654777176350480862266289280490407220350828882911341992469301128539234150719401105805349262426678867698166191955388220031204071477,
109553679952652320792459603176805654058653966957056807245072845722282645624992826031356332965939684533093121402894561955889714574388128346223413455506835004802269590753698763322852693390448248612526216925953392074703480459925662539692579398281538596500102961590753374842611515200068087420047087936275774814664,
117676268336871991698685053656214820530097968833591886212127704930843430352242340209946160423414810907177165567764553732959120523979322372260785958426453509270589902809200018697230912740402528245234788399231984586920867760453935348442734887100578467316562029963072326199481235556627800354728102386238658972530,
4791314554032471557713773706119714644728426491588938359767188537233200879141508467719940833389457793972733173607468709158855487289050778664033917740555336836176477216152277709032094936898870253207992]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 fn t → 4 ≤ t :=
  size_of_unsat2 4 3 fn rows (by decide) unsat

end Donor

theorem Donor :
  PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (2047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (2047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 4 ≤ t :=
  ⟨Donor.upper, Donor.lower⟩
end PEqualNP.Outside.V_meta_94888__k7_aux
namespace PEqualNP.Outside.V_meta_94888__k7_aux

namespace ValueRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Sum.inr i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_core {n n' : ℕ} (C : Circuit) (hfan : FanInTwo C) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) (f' : (Fin n' → Bool) → Bool)
    (he : ∀ y : Fin n' → Bool,
      C.eval (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) = f' y)
    (hnc : ∃ y y', f' y ≠ f' y') :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates ≤ nonNotCount C.gates ∧
      ∀ y : Fin n' → Bool, C'.eval (List.ofFn y) = f' y := by
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n' → Bool,
      Stat.val (wiresFrom (elim n' C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false)) = f' y := by
    intro y
    rw [hsem y C.output, ← he y]
    rfl
  cases hst : (elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr j =>
    refine ⟨⟨(elim n' C.gates (List.ofFn s0, [])).2, j⟩, clean_fan n' _ j hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n' C.gates (List.ofFn s0, [])
    · simpa [nonNotCount] using elim_nonNotCount n' C.gates (List.ofFn s0, [])
    · intro y
      have h := hval y
      rw [hst] at h
      exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_count_marked (n : ℕ) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate)
    (hg : isNotGate g.op = false)
    (hnone : (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1 = none) :
    nonNotCount (elim n (A ++ g :: B) acc).2 + 1 ≤ nonNotCount acc.2 + nonNotCount (A ++ g :: B) := by
  have h1 : elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
    simp [elim, List.foldl_append]
  have h2 := elim_nonNotCount n B (elimStep n (elim n A acc) g)
  have h3 := elim_nonNotCount n A acc
  have h4 : nonNotCount (elimStep n (elim n A acc) g).2 = nonNotCount (elim n A acc).2 := by
    show nonNotCount ((elim n A acc).2 ++ (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1.toList) = _
    rw [hnone]
    simp
  have h5 : nonNotCount (A ++ g :: B) = nonNotCount A + nonNotCount B + 1 := by
    simp [nonNotCount, List.countP_append, List.countP_cons, hg]
    omega
  rw [h1, h5]
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_drop {n : ℕ} (C : Circuit) (hfan : FanInTwo C) (p : Fin n) (b : Bool)
    (f : (Fin n → Bool) → Bool) (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b)) :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates + 1 ≤ nonNotCount C.gates ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Function.update x p b) := by
  classical
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  let s0 : Fin n → Stat := fun i => if i = p then Sum.inl b else Sum.inr i.val
  have s0p : ∀ i : Fin n, i = p → s0 i = Sum.inl b := fun i h => if_pos h
  have s0n : ∀ i : Fin n, i ≠ p → s0 i = Sum.inr i.val := fun i h => if_neg h
  have hv : ∀ i, Stat.Valid n (s0 i) := by
    intro i
    by_cases h : i = p
    · rw [s0p i h]; trivial
    · rw [s0n i h]; exact i.isLt
  have hold : ∀ y : Fin n → Bool,
      (fun i => Stat.val (List.ofFn y) (s0 i)) = Function.update y p b := by
    intro y
    funext i
    by_cases h : i = p
    · rw [s0p i h, h, Function.update_self]; rfl
    · rw [s0n i h, Function.update_of_ne h]
      exact getD_ofFn n y false i
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n → Bool,
      Stat.val (wiresFrom (elim n C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false))
        = f (Function.update y p b) := by
    intro y
    rw [hsem y C.output, hold y, ← he]
    rfl
  cases hst : (elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr jo =>
    refine ⟨⟨(elim n C.gates (List.ofFn s0, [])).2, jo⟩, clean_fan n _ jo hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n C.gates (List.ofFn s0, [])
    swap
    · intro y
      have h := hval y
      rw [hst] at h
      exact h
    · by_cases hstrict : ∃ A g B, C.gates = A ++ g :: B ∧ isNotGate g.op = false ∧
          (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
            (g.inputs.map fun i => (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).1
              = none
      · obtain ⟨A, g, B, hsplit, hg, hnone⟩ := hstrict
        have hc := elim_count_marked n A B g (List.ofFn s0, []) hg hnone
        rw [← hsplit] at hc
        have hz : nonNotCount (([] : List Gate)) = 0 := rfl
        show nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1 ≤ nonNotCount C.gates
        have hc' : nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1
            ≤ nonNotCount ([] : List Gate) + nonNotCount C.gates := hc
        omega
      · exfalso
        push_neg at hstrict
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have key : ∀ A B, C.gates = A ++ B → ∀ i k,
            (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false) = Sum.inr k →
            (wiresFrom A (List.ofFn (Function.update x p true))).getD i false
              = (wiresFrom A (List.ofFn (Function.update x p false))).getD i false := by
          intro A
          induction A using List.reverseRecOn with
          | nil =>
            intro B _ i k hik
            have hik0 : (List.ofFn s0).getD i (Sum.inl false) = Sum.inr k := hik
            show (List.ofFn (Function.update x p true)).getD i false
              = (List.ofFn (Function.update x p false)).getD i false
            by_cases hlt : i < n
            · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
                getD_ofFn n s0 _ ⟨i, hlt⟩
              have hne : (⟨i, hlt⟩ : Fin n) ≠ p := by
                intro h
                rw [h1, s0p _ h] at hik0
                cases hik0
              have e1 : (List.ofFn (Function.update x p true)).getD i false
                  = Function.update x p true ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              have e2 : (List.ofFn (Function.update x p false)).getD i false
                  = Function.update x p false ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            · exfalso
              rw [List.getD_eq_default _ _ (by simp; omega)] at hik0
              cases hik0
          | append_singleton A g ih =>
            intro B hsplit i k hik
            have hsplit' : C.gates = A ++ g :: B := by rw [hsplit]; simp
            have ihA := ih (g :: B) hsplit'
            have hgok : Ok g := hok g (by rw [hsplit']; simp)
            have hlen : (elim n A (List.ofFn s0, [])).1.length = n + A.length := by
              rw [elim_stats_length]; simp
            have hw : ∀ X : List Bool, wiresFrom (A ++ [g]) X = wiresFrom A X ++
                [g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false)] := by
              intro X; rw [wiresFrom_append]; rfl
            have hwl : ∀ X : List Bool, X.length = n →
                (wiresFrom A X).length = n + A.length := by
              intro X hX; rw [length_wiresFrom, hX]
            rw [elim_snoc] at hik
            have hik1 : ((elim n A (List.ofFn s0, [])).1 ++
                [(simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2]).getD i
                  (Sum.inl false) = Sum.inr k := hik
            rw [hw, hw]
            by_cases hi : i = n + A.length
            · have hik2 : (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2 = Sum.inr k := by
                rw [hi, ← hlen, getD_snoc_eq] at hik1
                exact hik1
              have e1 : ∀ X : List Bool, X.length = n →
                  (wiresFrom A X ++ [g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A X).getD i false)]).getD i false
                  = g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false) := by
                intro X hX
                rw [hi, ← hwl X hX, getD_snoc_eq]
              rw [e1 _ (by simp), e1 _ (by simp)]
              have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hgok.1
              have binary : (g.op = GateOp.and ∨ g.op = GateOp.or) →
                  g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p true))).getD i false)
                  = g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p false))).getD i false) := by
                intro hb
                have hnn : isNotGate g.op = false := by
                  rcases hb with h | h <;> rw [h] <;> rfl
                have hemit := hstrict A g B hsplit' hnn
                obtain ⟨a, b, hins⟩ := simplify_binary_some g.op hb _ _ hemit
                rcases hgi : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨c, l⟩⟩⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hins
                  have hu := ihA u a hins.1
                  have hv' := ihA v b hins.2
                  simp only [List.map_cons, List.map_nil, hu, hv']
                · rw [hgi] at hins; simp at hins
              rcases hop with hop | hop | hop
              · exact binary (Or.inl hop)
              · exact binary (Or.inr hop)
              · rw [hop] at hik2
                obtain ⟨a, rest, hins⟩ := simplify_not_inr _ _ _ hik2
                rcases hgi : g.inputs with _ | ⟨u, l⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.cons.injEq] at hins
                  have hu := ihA u a hins.1
                  rw [hop]
                  simp only [GateOp.eval, List.map_cons, List.headD_cons, hu]
            · rw [getD_snoc_ne _ _ _ _ (by rw [hlen]; exact hi)] at hik1
              rw [getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi),
                getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi)]
              exact ihA i k hik1
        have hfin := key C.gates [] (by simp) C.output jo hst
        rw [← he, ← he]
        exact hfin

end Restrict

open CircuitProof Restrict

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partition_count (gs : List Gate) :
    opCount isNotGate gs + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNotGate g.op <;>
      simp [opCount, nonNotCount, List.countP_cons, h] at ih ⊢ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasCircuitSize_restrict {n m t : ℕ} {f : (Fin n → Bool) → Bool}
    (has : HasCircuitSize n f t) (p : Fin n) (b : Bool)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (pin : Fin n → Stat) (valid : ∀ i, Stat.Valid m (pin i))
    (sub : (Fin m → Bool) → Bool)
    (map : ∀ y, f (Function.update (fun i => Stat.val (List.ofFn y) (pin i)) p b) = sub y)
    (nonconst : ∃ y y', sub y ≠ sub y') :
    ∃ u, u + 1 ≤ t ∧ HasCircuitSize m sub u := by
  obtain ⟨C, fan, size, correct⟩ := has
  obtain ⟨y, y', different⟩ := nonconst
  have nc : ∃ x x' : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update x' p b) := by
    refine ⟨(fun i => Stat.val (List.ofFn y) (pin i)), (fun i => Stat.val (List.ofFn y') (pin i)), ?_⟩
    rw [map y, map y']
    exact different
  obtain ⟨D, fd, nd, bd, correctD⟩ := restrict_drop C fan p b f correct hdep nc
  have evalD : ∀ z : Fin m → Bool, D.eval (List.ofFn fun i =>
      Stat.val (List.ofFn z) (pin i)) = sub z := by
    intro z
    rw [correctD, map]
  obtain ⟨E, fe, ne, be, evalE⟩ :=
    restrict_core D fd pin valid sub evalD ⟨y, y', different⟩
  refine ⟨E.size, ?_, ⟨E, fe, le_rfl, evalE⟩⟩
  have he := partition_count E.gates
  have hc := partition_count C.gates
  change E.gates.length + 1 ≤ t
  change C.gates.length ≤ t at size
  omega

end ValueRestriction
end PEqualNP.Outside.V_meta_94888__k7_aux

namespace PEqualNP.Outside.V_meta_94888__k7_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ValueRestriction.CircuitProof
def f4 (x : Fin 4 → Bool) : Bool := (2047 : ℕ).testBit (tableIndex x)
theorem lower4 (u : ℕ) (h : HasCircuitSize 4 f4 u) : 4 ≤ u := Donor.2 u h

def f5 (x : Fin 5 → Bool) := (369098751 : ℕ).testBit (tableIndex x)
def pin5 : Fin 5 → Stat := ![Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl true, Sum.inr 3]
theorem lower5 (t : ℕ) (h : HasCircuitSize 5 f5 t) : 5 ≤ t := by
  have dep : ∃ x : Fin 5 → Bool, f5 (Function.update x 3 true) ≠ f5 (Function.update x 3 false) :=
    ⟨fun j => (17 : ℕ).testBit j.val, by decide⟩
  have valid : ∀ j, Stat.Valid 4 (pin5 j) := by
    intro j
    fin_cases j <;> norm_num [pin5,Stat.Valid]
  have cofactor : ∀ y : Fin 4 → Bool,
      f5 (Function.update (fun j => Stat.val (List.ofFn y) (pin5 j)) 3 true) = f4 y := by
    decide +kernel
  have nc : ∃ x y : Fin 4 → Bool, f4 x ≠ f4 y :=
    ⟨fun j => (0 : ℕ).testBit j.val, fun j => (11 : ℕ).testBit j.val, by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 3 true dep pin5 valid _ cofactor nc
  have floor := lower4 u hs
  omega

def f6 (x : Fin 6 → Bool) := (230624176006190967 : ℕ).testBit (tableIndex x)
def pin6 : Fin 6 → Stat := ![Sum.inl false, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4]
theorem lower6 (t : ℕ) (h : HasCircuitSize 6 f6 t) : 6 ≤ t := by
  have dep : ∃ x : Fin 6 → Bool, f6 (Function.update x 0 true) ≠ f6 (Function.update x 0 false) :=
    ⟨fun j => (2 : ℕ).testBit j.val, by decide⟩
  have valid : ∀ j, Stat.Valid 5 (pin6 j) := by
    intro j
    fin_cases j <;> norm_num [pin6,Stat.Valid]
  have cofactor : ∀ y : Fin 5 → Bool,
      f6 (Function.update (fun j => Stat.val (List.ofFn y) (pin6 j)) 0 false) = f5 y := by
    decide +kernel
  have nc : ∃ x y : Fin 5 → Bool, f5 x ≠ f5 y :=
    ⟨fun j => (0 : ℕ).testBit j.val, fun j => (25 : ℕ).testBit j.val, by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 0 false dep pin6 valid _ cofactor nc
  have floor := lower5 u hs
  omega

def f7 (x : Fin 7 → Bool) := (6151740479642763135 * 2^64 + 8610741197998096255 : ℕ).testBit (tableIndex x)
def pin7 : Fin 7 → Stat := ![Sum.inl true, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5]
theorem lower7 (t : ℕ) (h : HasCircuitSize 7 f7 t) : 7 ≤ t := by
  have dep : ∃ x : Fin 7 → Bool, f7 (Function.update x 0 true) ≠ f7 (Function.update x 0 false) :=
    ⟨fun j => (6 : ℕ).testBit j.val, by decide⟩
  have valid : ∀ j, Stat.Valid 6 (pin7 j) := by
    intro j
    fin_cases j <;> norm_num [pin7,Stat.Valid]
  have cofactor : ∀ y : Fin 6 → Bool,
      f7 (Function.update (fun j => Stat.val (List.ofFn y) (pin7 j)) 0 true) = f6 y := by
    decide +kernel
  have nc : ∃ x y : Fin 6 → Bool, f6 x ≠ f6 y :=
    ⟨fun j => (0 : ℕ).testBit j.val, fun j => (3 : ℕ).testBit j.val, by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 0 true dep pin7 valid _ cofactor nc
  have floor := lower6 u hs
  omega

def witness : Circuit := ⟨[
  ⟨.and,[3,4]⟩,
  ⟨.or,[2,7]⟩,
  ⟨.and,[0,8]⟩,
  ⟨.and,[5,6]⟩,
  ⟨.or,[1,10]⟩,
  ⟨.and,[9,11]⟩,
  ⟨.not,[12]⟩],13⟩
theorem upper : HasCircuitSize 7 f7 7 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [witness,FanInTwo]
end PEqualNP.Outside.V_meta_94888__k7_aux
theorem PEqualNP.Outside.V_meta_94888__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6151740479642763135 * 2^64 + 8610741197998096255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6151740479642763135 * 2^64 + 8610741197998096255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_94888__k7_aux.upper, PEqualNP.Outside.V_meta_94888__k7_aux.lower7⟩
