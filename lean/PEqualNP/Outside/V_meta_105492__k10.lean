import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105492__k10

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
((34437167923151314928627354311550918584997573608838893032083586262453874247181523995662853438665533123971087468688533218040462841033902917438162493785391592627165533137081511632185082304836020788618195663009805800983095725519964596208329880566622163096167762970323976244 * 2^64 + 845181516055040) * 2^64 + 8077211433545238529),
((33018410379285091982688940503618525491007199595126518326898527104986576379899917722596080503993289819133908875694786228505525178225895542995556730333944521143565110242338507429856492363830856302991382919582916630374816776893466028240226333967769054599191702584749654204 * 2^64 + 2944) * 2^64 + 49478023249920),
((33021591643625325049441844922006015964919321840845487332616063591744219873363209742228968473716766064013316614377785348961376324429554329817624254897490672629500549191553118388403340790799872758708557936767569144255270441439159544719739081075709995260942240330706894848 * 2^64 + 5404319552844599936) * 2^64 + 78383226880),
((33018408199762866378738808807198125001843973620166487576391366950428734664105791257806199708166484682464446549186112298359304396786860085493542536899119021349134714981305768321721186389241389898174784728626821820384727382857954710945882945435363998808450408246853763488 * 2^64 + 7421932185906577408) * 2^64 + 109521666048),
((33018408195983862713254511847144110923267032528582214050187662281905529942659145879302158482586943605581221352373569379037001317897016220235682292955668283674740918261404131590269871328398384728370815420274854859368522234539024071520536970726615706322479227363117252608 * 2^64 + 8791269512) * 2^64 + 1152921504606978175),
((40022281407990787117548992148373639587587737598595107926112638818436699084798021468449944934724970074358239860150455745327458723090560321381863015474528683814184558062424457043305759247838543268231487065241972050112735451031932111202383905440556947872185671353675464704 * 2^64 + 12044737565436490) * 2^64 + 9411580017567072256),
((33018408195979077897021236557282287907427957877257595132997544314167118909795303717151078492978574243417149687078570542430146725234382194858495053605752158628127611986122808643756551623053785764490457775346431488145093390694458016797895674351120540891347971026001592320 * 2^64 + 15187004358656) * 2^64 + 230911194),
((30750788930784052141961861920805916103932967295178766486232675904563738880488373075752592173385037335955677262580553574888172300969173988400174943873597051535522721474932336956770829721145939608862637129391729156728137068727028191720507858482133392040241659904 * 2^64 + 0) * 2^64 + 0)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 10 c_Kw

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def c_P_0 : List Nat := [
((47987563145221113830180286572893504932441970139849012420883265000433644783789735999181586301873242708228255391390775729867276077522330830803387833635643531791706326126918988212251084406955916187697372646109645547883604012458415121125721046177442138660315288217818112772 * 2^64 + 5057313900601879216) * 2^64 + 8264966420661472488),
((40610083663065402468749741203071246421056132465272451091846736029628688085142568326226017981203860959584501539593262691000891585920164112399782486192686850204996324460072187300983352725133397384851318095695150328007470787431010114454510692978129436524201436315414083384 * 2^64 + 17541888812205473850) * 2^64 + 3822699756023686144),
((54754834170546207034677771999361036434595634918342088706063881832614153147069810634671497013618523172755916391495397978878020204453371770384918973539915499442085335390544022982025620888936413733747525427865556205821122629365955775179499956976451913367070961646932612057 * 2^64 + 4845121764671959188) * 2^64 + 12904162244578967757),
((38345752707236557698920780548540711607553816791868797925360317130164441089264453991244119131173870038855570715544316291075618310946046737566992595459442419429408397292086818676372357724737471749325762465122052842196978866501003086042063475772197421818187516326696743584 * 2^64 + 308993779556305092) * 2^64 + 1340972255007640597),
((34179247095620513883513895116516142145067194040310973630456357937598005039866192571344180721031400523801657578639462604367890080652673335253144283880496849915673183115741672072939784989359437238111840562864226376699392605217406487174725990907969514997541381032350594697 * 2^64 + 9901824409919777753) * 2^64 + 1640762995179166943),
((39307233006592325758203747396719231537615417620878819326776482184343968445031578878500013283658191812698281231328327778527392766056788337815053207638649505514770580713161005581307600384645922718782608922493263285032652557790662927861382559329147571523142666818229898000 * 2^64 + 6125536096393718023) * 2^64 + 7503012926425926665),
((41125996302689327463342647043230079021962825708727281425977786209152707157564326011053584030357770504512708329357151270271480827095080180489414286050125372308828370557031861343414729248906748570889935349989582885614005205016598437049785771469635824710473704204078237216 * 2^64 + 3427812396269547720) * 2^64 + 9658012496603327742),
((33028754337593688981661383402183718301415206198917879557019106219961532555494896005457228627957096272319044903035641990042833681311376277158233920119891631269145038014863376678552075710109522497374868914552123147355319938817621334617313097030689637851389108356511445136 * 2^64 + 14197963346751995578) * 2^64 + 3737050074875931978),
((43667024054710833155152813191095490705711516304192981412268689979854867210974438166584994372347506652969748493676544901091988698737785410561460447128549425590450100416568905803097243813063270013133530975324156892877836981888099153978496950622456600216368083594992662336 * 2^64 + 17614580034783310351) * 2^64 + 508041518723052779),
((50664579921178481063393008338268427612099812381732145808046152684088379450781504875429100230244813599439739190696093837882653676461203886245672039377139069444600874962588025070352197465972546848716949474189841112673493668008906102570848013598289342420380050964628457760 * 2^64 + 10595295524297329101) * 2^64 + 1483039188406449387),
((33118668717024066080358612322723061791125215264160435870172625955133548667940082878822678457213693668552698106184520954414145733921376744222977801462976187397514312351700881447655328686613212061580523236427007206588046506789356748696408086734120461360612678286434109704 * 2^64 + 2973220465081264449) * 2^64 + 7101073986071560360),
((38150682190355599113712517371139740162860937226952822795997814722103636352638482445516112534918191607118369980596658120458169681288540877369724773405928367086720766317240565218530193053557403356868074592079033972777221360006783671901075065889506913663737763121269720084 * 2^64 + 14429758022065275467) * 2^64 + 8070875908098243584),
((33036610795546519662286998698715785927454123049783592138686724079799026516480578106384728218130622245271304111155487156420640708237910768753803990475780116824271094969496729899595348505657995844296770379635024569121587622838849816503366334464577183294323244400692609538 * 2^64 + 2890917891384288538) * 2^64 + 13940554163824983758),
((45627453144269367767983803356823189470820863764831205492055858085191039662967501143623450314029264976708117312150970325526933721729014488005141496624887216533494791468685594049066645251465979959786721072920184300860400185171443803892252081346826130257451902439175196828 * 2^64 + 17884725094059832079) * 2^64 + 2819518283781704941),
((41952448563553122451412796820471727817684779214507983890691957108503653960690996894714726480214510681615715540690419464369752357759768744197109578325989007051665065985880260444427041512199792629870424950106110634783768932831340701796361931703999004098648042607091319820 * 2^64 + 14304489348592246912) * 2^64 + 4119833928483416155),
((33247241581062448386056718648743407282404561423639825876720467133072676179435266888500063516520545544565436565853357561053900007629297170979707848433516371127800106356615486273392637895144597402752960594843945232894907604106930183477295241910465613490483734101398680132 * 2^64 + 14054226260210169548) * 2^64 + 8127391104195627075),
((37195465485859956568994951178057963420202437832390647864220010190455156227917320874222256810853729631194301838266786411279736893769437262074454614061916024738281946299557181138589964820001859765963729058870645764517571536495333868351759479178393757443247100927220479544 * 2^64 + 4076753868562590664) * 2^64 + 5241101631489449005),
((33182819232254879973100085149403031241918073482823046819973781285495349688414470641709073017876957205656035456129099810395515349925615330911281795904023552541938685739941954978444360981971590178306871786062012667632322805663258904633987867395113694409586897478604482332 * 2^64 + 17221804695477699850) * 2^64 + 6922359262925587116),
((37243025691950160893789610908349154246370780289327753578347336841690789608426776141378285084657115079115536235071402702924771178558090875278236765407121414495151488006035526436548139746700780634006377934389265903481490154093797748789475223136538659921200417813878041272 * 2^64 + 9602030676184376070) * 2^64 + 16949473121617394744),
((35349209771731777227562604065840172725336570547722787794788083570074943725903573311509644061905004970120632002021117916530999517618897606887979423754233218612981297524296487491442865021671908081032339462232830515528987976242145761762323272657462579526112591454700460297 * 2^64 + 1945568595889393809) * 2^64 + 12682351260388693009),
((24740507450563472991867190953961708325116723351657069180090115735912653410900740282568182977045418486813890409583176633596093854350179266623601041326719821662614962353040464884513258798742272097566812608458326611730796545 * 2^64 + 9892948543576670802) * 2^64 + 5764751879190290672)]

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
def fn : (Fin 7 → Bool) → Bool := tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808)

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
theorem node1 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 65512) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 65512 (Function.update x 3 (!x 3)) ≠ tableFn 4 65512 x :=
    ⟨(assignment 4 0), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 65512 (Function.update x 3 false) ≠ tableFn 4 65512 (Function.update y 3 false) := ⟨(assignment 4 0), (assignment 4 3), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 65512) 3 false s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 65512 (Function.update (x ∘ ![0, 1, 2, 0]) 3 false) =
        tableFn 3 232 x := by decide +kernel
  have lifted := yn (![0, 1, 2, 0] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 65512 (Function.update (x ∘ ![0, 1, 2, 0]) 3 false)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node2 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 4278249472) s) : 6 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 4278249472 (Function.update x 3 (!x 3)) ≠ tableFn 5 4278249472 x :=
    ⟨(assignment 5 3), by decide⟩
  have nc : ∃ x y : Fin 5 → Bool,
      tableFn 5 4278249472 (Function.update x 3 true) ≠ tableFn 5 4278249472 (Function.update y 3 true) := ⟨(assignment 5 8), (assignment 5 11), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 4 (tableFn 5 4278249472) 3 true s dep nc h
  have link : ∀ x : Fin 4 → Bool,
      tableFn 5 4278249472 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 true) =
        tableFn 4 65512 x := by decide +kernel
  have lifted := yn (![0, 1, 2, 0, 3] : Fin 5 → Fin 4) _ u reduced
  have small : HasCircuitSize 4 (tableFn 4 65512) u := by
    simpa only [show (fun x : Fin 4 → Bool =>
      tableFn 5 4278249472 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 true)) =
        (tableFn 4 65512) from funext link] using lifted
  have bound := node1 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node3 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 4294961152) s) : 6 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 4294961152 (Function.update x 3 (!x 3)) ≠ tableFn 5 4294961152 x :=
    ⟨(assignment 5 3), by decide⟩
  have nc : ∃ x y : Fin 5 → Bool,
      tableFn 5 4294961152 (Function.update x 3 true) ≠ tableFn 5 4294961152 (Function.update y 3 true) := ⟨(assignment 5 8), (assignment 5 11), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 4 (tableFn 5 4294961152) 3 true s dep nc h
  have link : ∀ x : Fin 4 → Bool,
      tableFn 5 4294961152 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 true) =
        tableFn 4 65512 x := by decide +kernel
  have lifted := yn (![0, 1, 2, 0, 3] : Fin 5 → Fin 4) _ u reduced
  have small : HasCircuitSize 4 (tableFn 4 65512) u := by
    simpa only [show (fun x : Fin 4 → Bool =>
      tableFn 5 4294961152 (Function.update (x ∘ ![0, 1, 2, 0, 3]) 3 true)) =
        (tableFn 4 65512) from funext link] using lifted
  have bound := node1 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node4 (s : ℕ) (h : HasCircuitSize 6 (tableFn 6 18446687779483025408) s) : 8 ≤ s := by
  have dep : ∃ x : Fin 6 → Bool,
      tableFn 6 18446687779483025408 (Function.update x 1 (!x 1)) ≠ tableFn 6 18446687779483025408 x :=
    ⟨(assignment 6 32), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 6 → Bool,
      tableFn 6 18446687779483025408 (Function.update x 1 b) ≠ tableFn 6 18446687779483025408 (Function.update y 1 b) := by
    intro b
    cases b
    · exact ⟨(assignment 6 0), (assignment 6 21), by decide⟩
    · exact ⟨(assignment 6 2), (assignment 6 23), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 5 (tableFn 6 18446687779483025408) 1 s dep nc h
  cases b
  · have link : ∀ x : Fin 5 → Bool,
        tableFn 6 18446687779483025408 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 false) =
          tableFn 5 4278249472 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ u reduced
    have small : HasCircuitSize 5 (tableFn 5 4278249472) u := by
      simpa only [show (fun x : Fin 5 → Bool =>
        tableFn 6 18446687779483025408 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 false)) =
          (tableFn 5 4278249472) from funext link] using lifted
    have bound := node2 u small
    omega
  · have link : ∀ x : Fin 5 → Bool,
        tableFn 6 18446687779483025408 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 true) =
          tableFn 5 4294961152 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ u reduced
    have small : HasCircuitSize 5 (tableFn 5 4294961152) u := by
      simpa only [show (fun x : Fin 5 → Bool =>
        tableFn 6 18446687779483025408 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 true)) =
          (tableFn 5 4294961152) from funext link] using lifted
    have bound := node3 u small
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node5 (s : ℕ) (h : HasCircuitSize 4 (tableFn 4 65248) s) : 5 ≤ s := by
  have dep : ∃ x : Fin 4 → Bool,
      tableFn 4 65248 (Function.update x 0 (!x 0)) ≠ tableFn 4 65248 x :=
    ⟨(assignment 4 4), by decide⟩
  have nc : ∃ x y : Fin 4 → Bool,
      tableFn 4 65248 (Function.update x 0 false) ≠ tableFn 4 65248 (Function.update y 0 false) := ⟨(assignment 4 0), (assignment 4 6), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 3 (tableFn 4 65248) 0 false s dep nc h
  have link : ∀ x : Fin 3 → Bool,
      tableFn 4 65248 (Function.update (x ∘ ![0, 0, 1, 2]) 0 false) =
        tableFn 3 232 x := by decide +kernel
  have lifted := yn (![0, 0, 1, 2] : Fin 4 → Fin 3) _ u reduced
  have small : HasCircuitSize 3 (tableFn 3 232) u := by
    simpa only [show (fun x : Fin 3 → Bool =>
      tableFn 4 65248 (Function.update (x ∘ ![0, 0, 1, 2]) 0 false)) =
        (tableFn 3 232) from funext link] using lifted
  have bound := node0 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node6 (s : ℕ) (h : HasCircuitSize 5 (tableFn 5 4294764544) s) : 6 ≤ s := by
  have dep : ∃ x : Fin 5 → Bool,
      tableFn 5 4294764544 (Function.update x 0 (!x 0)) ≠ tableFn 5 4294764544 x :=
    ⟨(assignment 5 10), by decide⟩
  have nc : ∃ x y : Fin 5 → Bool,
      tableFn 5 4294764544 (Function.update x 0 true) ≠ tableFn 5 4294764544 (Function.update y 0 true) := ⟨(assignment 5 1), (assignment 5 11), by decide⟩
  obtain ⟨u, hu, reduced⟩ := q70 4 (tableFn 5 4294764544) 0 true s dep nc h
  have link : ∀ x : Fin 4 → Bool,
      tableFn 5 4294764544 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 true) =
        tableFn 4 65248 x := by decide +kernel
  have lifted := yn (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) _ u reduced
  have small : HasCircuitSize 4 (tableFn 4 65248) u := by
    simpa only [show (fun x : Fin 4 → Bool =>
      tableFn 5 4294764544 (Function.update (x ∘ ![0, 0, 1, 2, 3]) 0 true)) =
        (tableFn 4 65248) from funext link] using lifted
  have bound := node5 u small
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem node7 (s : ℕ) (h : HasCircuitSize 6 (tableFn 6 18446744060734472192) s) : 8 ≤ s := by
  have dep : ∃ x : Fin 6 → Bool,
      tableFn 6 18446744060734472192 (Function.update x 1 (!x 1)) ≠ tableFn 6 18446744060734472192 x :=
    ⟨(assignment 6 32), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 6 → Bool,
      tableFn 6 18446744060734472192 (Function.update x 1 b) ≠ tableFn 6 18446744060734472192 (Function.update y 1 b) := by
    intro b
    cases b
    · exact ⟨(assignment 6 0), (assignment 6 21), by decide⟩
    · exact ⟨(assignment 6 2), (assignment 6 23), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 5 (tableFn 6 18446744060734472192) 1 s dep nc h
  cases b
  · have link : ∀ x : Fin 5 → Bool,
        tableFn 6 18446744060734472192 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 false) =
          tableFn 5 4294764544 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ u reduced
    have small : HasCircuitSize 5 (tableFn 5 4294764544) u := by
      simpa only [show (fun x : Fin 5 → Bool =>
        tableFn 6 18446744060734472192 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 false)) =
          (tableFn 5 4294764544) from funext link] using lifted
    have bound := node6 u small
    omega
  · have link : ∀ x : Fin 5 → Bool,
        tableFn 6 18446744060734472192 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 true) =
          tableFn 5 4294961152 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4] : Fin 6 → Fin 5) _ u reduced
    have small : HasCircuitSize 5 (tableFn 5 4294961152) u := by
      simpa only [show (fun x : Fin 5 → Bool =>
        tableFn 6 18446744060734472192 (Function.update (x ∘ ![0, 0, 1, 2, 3, 4]) 1 true)) =
          (tableFn 5 4294961152) from funext link] using lifted
    have bound := node3 u small
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : ℕ) (h : HasCircuitSize 7 (tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808)) s) : 10 ≤ s := by
  have dep : ∃ x : Fin 7 → Bool,
      tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update x 0 (!x 0)) ≠ tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) x :=
    ⟨(assignment 7 72), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 7 → Bool,
      tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update x 0 b) ≠ tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update y 0 b) := by
    intro b
    cases b
    · exact ⟨(assignment 7 0), (assignment 7 42), by decide⟩
    · exact ⟨(assignment 7 1), (assignment 7 43), by decide⟩
  obtain ⟨b, u, hu, reduced⟩ := q141 6 (tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808)) 0 s dep nc h
  cases b
  · have link : ∀ x : Fin 6 → Bool,
        tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 false) =
          tableFn 6 18446687779483025408 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ u reduced
    have small : HasCircuitSize 6 (tableFn 6 18446687779483025408) u := by
      simpa only [show (fun x : Fin 6 → Bool =>
        tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 false)) =
          (tableFn 6 18446687779483025408) from funext link] using lifted
    have bound := node4 u small
    omega
  · have link : ∀ x : Fin 6 → Bool,
        tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 true) =
          tableFn 6 18446744060734472192 x := by decide +kernel
    have lifted := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ u reduced
    have small : HasCircuitSize 6 (tableFn 6 18446744060734472192) u := by
      simpa only [show (fun x : Fin 6 → Bool =>
        tableFn 7 (18446744073625336560 * 2^64 + 18432331675292663808) (Function.update (x ∘ ![0, 0, 1, 2, 3, 4, 5]) 0 true)) =
          (tableFn 6 18446744060734472192) from funext link] using lifted
    have bound := node7 u small
    omega

end PEqualNP.Outside.V_meta_105492__k10

namespace PEqualNP.Outside.V_meta_105492__k10
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [10, 15]⟩], 16⟩
set_option maxRecDepth 100000 in
theorem upper : HasCircuitSize 7 fn 10 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_105492__k10

theorem PEqualNP.Outside.V_meta_105492__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446744073625336560 * 2^64 + 18432331675292663808) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446744073625336560 * 2^64 + 18432331675292663808) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_105492__k10.upper, PEqualNP.Outside.V_meta_105492__k10.lower⟩
