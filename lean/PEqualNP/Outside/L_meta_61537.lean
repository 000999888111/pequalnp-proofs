import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61537_aux

namespace Research61536
abbrev Cell := Fin 5 × Fin 5
abbrev Table := Set Cell
abbrev Gate := Table × Table × Bool
def value (g : Gate) := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set Table) (g : Gate) : Set Table :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = value g}
def preserve (s : Finset Table) (x y : Cell) := ∀ u ∈ s, x∈u → y∈u

theorem sources (gs : List Gate) (A : Set Table) (s : Finset Table)
    (available : ∀ u∈s,u∈gs.foldl step A) :
    ∃ l : Finset Table, l.card ≤ s.card+gs.length ∧ (∀ u∈l,u∈A) ∧
      ∀ x y,preserve l x y → preserve s x y := by
  classical
  induction gs generalizing A s with
  | nil => exact ⟨s,by simp,available,fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨l,size,avail,order⟩ := ih (step A g) s available
    by_cases old : ∀ u∈l,u∈A
    · exact ⟨l,by simp only [List.length_cons]; omega,old,order⟩
    push Not at old
    obtain ⟨t,ht,absent⟩ := old
    obtain here|⟨a,b,eq⟩ := avail t ht
    · exact (absent here).elim
    let rest := l.erase t
    let roots := insert g.1 (insert g.2.1 rest)
    have root (u : Table) (hu : u ∈ rest) : u∈A := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
      obtain h|⟨_,_,e⟩ := avail u mem
      · exact h
      · exact (ne (e.trans eq.symm)).elim
    refine ⟨roots,?_,?_,?_⟩
    · have h := Finset.card_erase_add_one ht
      have h₁ := Finset.card_insert_le g.1 (insert g.2.1 rest)
      have h₂ := Finset.card_insert_le g.2.1 rest
      change roots.card ≤ s.card+(gs.length+1)
      dsimp only [roots,rest] at *
      omega
    · simpa [roots,Finset.forall_mem_insert] using And.intro a (And.intro b root)
    · intro x y pr
      apply order
      intro u hu hx
      by_cases same : u=t
      · have ma := pr g.1 (by simp [roots])
        have mb := pr g.2.1 (by simp [roots])
        rw [same,eq] at hx ⊢
        unfold value at hx ⊢
        split at hx <;> rename_i h
        · rw [ite_eq_left h]; exact ⟨ma hx.1,mb hx.2⟩
        · rw [ite_eq_right h]; exact hx.elim (fun k => Or.inl (ma k)) (fun k => Or.inr (mb k))
      · exact pr u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hu⟩))) hx

abbrev Side := Set (Fin 5)
def sides : Set Table := {t | (∃ a : Side, t = {p | p.1 ∈ a}) ∨ (∃ a : Side,t={p|p.2∈a})}
def respects (l : List Side) (x y : Fin 5) := ∀ a∈l,x∈a → y∈a

theorem splitSides (l : List Table) (src : ∀ t∈l,t∈sides) :
    ∃ r c : List Side, r.length+c.length=l.length ∧
      ∀ x y : Cell, respects r x.1 y.1 → respects c x.2 y.2 → ∀ t∈l,x∈t → y∈t := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨r,c,size,ord⟩ := ih (fun t ht => src t (List.mem_cons_of_mem _ ht))
    obtain ⟨a,rfl⟩|⟨a,rfl⟩ := src u List.mem_cons_self
    · refine ⟨a::r,c,by simp; omega,?_⟩
      intro x y hr hc t ht h
      rcases List.mem_cons.mp ht with e|e
      · subst t; exact hr a List.mem_cons_self h
      · exact ord x y (fun b hb => hr b (List.mem_cons_of_mem _ hb)) hc t e h
    · refine ⟨r,a::c,by simp; omega,?_⟩
      intro x y hr hc t ht h
      rcases List.mem_cons.mp ht with e|e
      · subst t; exact hc a List.mem_cons_self h
      · exact ord x y hr (fun b hb => hc b (List.mem_cons_of_mem _ hb)) t e h

abbrev Pat := Bool × Bool × Bool
def inc (p q : Pat) := (!p.1 || q.1) && (!p.2.1 || q.2.1) && (!p.2.2 || q.2.2)

set_option maxRecDepth 10000 in
theorem cube : ∀ a b c d : Pat, ∃ i j : Fin 4, i≠j ∧ inc (![a,b,c,d] i) (![a,b,c,d] j) = true := by decide +kernel

theorem comparable (ts : List Side) (small : ts.length≤3) (pick : Fin 4 → Fin 5) :
    ∃ i j : Fin 4, i≠j ∧ respects ts (pick i) (pick j) := by
  classical
  let b (i : Fin 4) (k : Nat) := decide (pick i ∈ ts.getD k ∅)
  let p (i : Fin 4) : Pat := (b i 0,b i 1,b i 2)
  obtain ⟨i,j,ne,hi⟩ := cube (p 0) (p 1) (p 2) (p 3)
  have eq : ![p 0,p 1,p 2,p 3] = p := by funext i; fin_cases i <;> rfl
  rw [eq] at hi
  simp [inc,p,b] at hi
  refine ⟨i,j,ne,?_⟩
  intro a ha hx
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
  have bound : k<3 := by omega
  interval_cases k
  · rcases hi.1.1 with no|yes
    · exact (no (by simpa [hk] using hx)).elim
    · simpa [hk] using yes
  · rcases hi.1.2 with no|yes
    · exact (no (by simpa [hk] using hx)).elim
    · simpa [hk] using yes
  · rcases hi.2 with no|yes
    · exact (no (by simpa [hk] using hx)).elim
    · simpa [hk] using yes

def target : Table := {p | Nat.testBit 26949795 (5*p.1.val+p.2.val) = true}
def rp : Fin 4 → Fin 5 := ![0,1,2,3]
def cp : Fin 4 → Fin 5 := ![0,1,3,4]

theorem rowSep : ∀ i j : Fin 4, i≠j → ∃ c : Fin 5,
    Nat.testBit 26949795 (5*(rp i).val+c.val)=true ∧
    Nat.testBit 26949795 (5*(rp j).val+c.val)=false := by decide +kernel
theorem colSep : ∀ i j : Fin 4, i≠j → ∃ r : Fin 5,
    Nat.testBit 26949795 (5*r.val+(cp i).val)=true ∧
    Nat.testBit 26949795 (5*r.val+(cp j).val)=false := by decide +kernel

inductive Sequence : Finset Table → Finset Table → Prop where
  | nil (S) : Sequence S S
  | merge (D : Finset Table) (a b : Table) (op : Bool) (F : Finset Table)
      (ha : a ∉ D) (hb : b ∉ D) (diff : a≠b)
      (freshOut : (if op then a∩b else a∪b) ∉ D)
      (rest : Sequence (insert (if op then a∩b else a∪b) D) F) :
      Sequence (insert a (insert b D)) F

theorem exact_sources (gs : List Gate) (A : Set Table) (F : Finset Table)
    (available : ∀ u ∈ F,u ∈ gs.foldl step A) :
    ∃ B : Finset Table,B.card ≤ F.card+gs.length ∧ (∀ u∈B,u∈A) ∧
      (∀ x y,preserve B x y → preserve F x y) ∧
      (B.card=F.card+gs.length → Sequence B F) := by
  classical
  induction gs generalizing A F with
  | nil => exact ⟨F,by simp,available,fun _ _ h=>h,fun _=>.nil _⟩
  | cons g gs ih =>
    obtain ⟨B,hb,avail,order,exactCase⟩ := ih (step A g) F available
    by_cases old : ∀ u∈B,u∈A
    · refine ⟨B,by simp only [List.length_cons];omega,old,order,?_⟩
      simp only [List.length_cons];omega
    push Not at old
    obtain ⟨t,ht,missing⟩ := old
    obtain ⟨h₁,h₂,eq⟩ := (avail t ht).resolve_left missing
    let D := B.erase t
    let I := insert g.1 (insert g.2.1 D)
    have roots (u : Table) (hu : u∈D) : u∈A := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
      exact (avail u mem).elim id (fun h => (ne (h.2.2.trans eq.symm)).elim)
    have size : D.card+1=B.card := Finset.card_erase_add_one ht
    have h0 := Finset.card_insert_le g.2.1 D
    have h1 := Finset.card_insert_le g.1 (insert g.2.1 D)
    have ans : I.card ≤ F.card+(g::gs).length := by dsimp only [I];simp only [List.length_cons];omega
    refine ⟨I,ans,?_,?_,?_⟩
    · simpa [I,Finset.forall_mem_insert] using And.intro h₁ (And.intro h₂ roots)
    · intro x y pr
      apply order
      intro u hu hx
      by_cases same : u=t
      · have ma := pr g.1 (by simp [I])
        have mb := pr g.2.1 (by simp [I])
        rw [same,eq] at hx ⊢
        unfold value at hx ⊢
        split at hx <;> rename_i h
        · rw [ite_eq_left h];exact ⟨ma hx.1,mb hx.2⟩
        · rw [ite_eq_right h];exact hx.elim (fun z=>Or.inl (ma z)) (fun z=>Or.inr (mb z))
      · exact pr u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hu⟩))) hx
    · intro tight
      dsimp only [I] at tight
      simp only [List.length_cons] at tight
      have exactB : B.card=F.card+gs.length := by omega
      have freshA : g.1∉insert g.2.1 D := by
        intro inside
        rw [Finset.insert_eq_of_mem inside] at tight;omega
      have freshB : g.2.1 ∉ D := by
        intro inside
        rw [Finset.insert_eq_of_mem inside] at h1 tight;omega
      have v : insert (if g.2.2 then g.1∩g.2.1 else g.1∪g.2.1) D = B := by
        change insert (value g) (B.erase t)=B
        rw [←eq,Finset.insert_erase ht]
      refine Sequence.merge D g.1 g.2.1 g.2.2 F (fun ia=>freshA (Finset.mem_insert_of_mem ia)) freshB (fun e=>freshA (by simp [e])) ?_ ?_
      · change value g ∉ B.erase t;rw [←eq];exact Finset.notMem_erase _ _
      · rw [v];exact exactCase exactB

theorem minimum_sources (B : Finset Table) (src : ∀ u ∈ B,u∈sides)
    (ord : ∀ x y,preserve B x y → preserve {target} x y) : 8≤B.card := by
  classical
  obtain ⟨r,c,sz,separate⟩ := splitSides B.toList (by simpa using src)
  simp only [Finset.length_toList] at sz
  have growth (x y : Cell) (hr : respects r x.1 y.1) (hc : respects c x.2 y.2) :
      x∈target → y∈target := by
    apply ord x y _ target (by simp)
    intro u hu
    exact separate x y hr hc u (by simpa using hu)
  have rbig : 4≤r.length := by
    by_contra! h
    obtain ⟨i,j,ne,le⟩ := comparable r (by omega) rp
    obtain ⟨k,on,off⟩ := rowSep i j ne
    have z := growth (rp i,k) (rp j,k) le (fun _ _ h => h) on
    exact Bool.noConfusion (z.symm.trans off)
  have cbig : 4≤c.length := by
    by_contra! h
    obtain ⟨i,j,ne,le⟩ := comparable c (by omega) cp
    obtain ⟨k,on,off⟩ := colSep i j ne
    have z := growth (k,cp i) (k,cp j) (fun _ _ h => h) le on
    exact Bool.noConfusion (z.symm.trans off)
  omega

theorem linear_of_seven (gs : List Gate) (budget : gs.length≤7) (hit : target∈gs.foldl step sides) :
    ∃ B : Finset Table,B.card=8 ∧ (∀ u∈B,u∈sides) ∧
      (∀ x y,preserve B x y → preserve {target} x y) ∧ Sequence B {target} := by
  obtain ⟨B,b,free,ordered,exactCase⟩ := exact_sources gs sides {target} (by simpa using hit)
  have n:=minimum_sources B free ordered
  simp only [Finset.card_singleton] at b exactCase
  exact ⟨B,by omega,free,ordered,exactCase (by omega)⟩

end Research61536

namespace Research61536Front
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
abbrev Stamp := BitVec 156 × BitVec 156
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def join (a b : Stamp) (op : Bool) : Stamp :=
  if op then (a.1 &&& b.1,a.2 &&& b.2) else (a.1 ||| b.1,a.2 ||| b.2)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def distinction (a : Stamp) := a.1 &&& ~~~a.2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def viable (w : List Stamp) : Bool := w.foldl (fun n v=>n ||| distinction v) 0 == -1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def pick {α} : List α → List (α × List α)
  | [] => []
  | h::t => (h,t)::((pick t).map fun p=>(p.1,h::p.2))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def look : ℕ → List Stamp → Bool
  | 0,l => viable l
  | d+1,l => viable l && (pick l).any fun (a,rem)=>
      (pick rem).any fun (b,s)=>look d (join a b true::s) || look d (join a b false::s)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def tab0 : Array Stamp := #[(0,0),(16777215,156143337321677662201248379563705450817941511),(281474959933440,1249146698573421297609987036509643606543532088),(281474976710655,1405290035895098959811235416073349057361473599),(19342813113552591818588160,4282788680823158734662812696604492365292110016),(19342813113552591835365375,4438932018144836396864061076168197816110051527),(19342813113834066778521600,5531935379396580032272799733114135971835642104),(19342813113834066795298815,5688078716718257694474048112677841422653583615),(1329227995765573059789972993485045760,17131154723292634938651250786417969461168440064),(1329227995765573059789972993501822975,17287298060614312600852499165981674911986381575),(1329227995765573059790254468444979200,18380301421866056236261237822927613067711972152),(1329227995765573059790254468461756415,18536444759187733898462486202491318518529913663),(1329227995784915872903525585303633920,21413943404115793673314063483022461826460550080),(1329227995784915872903525585320411135,21570086741437471335515311862586167277278491591),(1329227995784915872903807060263567360,22663090102689214970924050519532105433004082168),(1329227995784915872903807060280344575,22819233440010892633125298899095810883822023679),(91343852331852204391945386171863881668215439360,68524618893170539754605003145671877844673760256),(91343852331852204391945386171863881668232216575,68680762230492217416806251525235583295491701767),(91343852331852204391945386171864163143175372800,69773765591743961052214990182181521451217292344),(91343852331852204391945386171864163143192150015,69929908929065638714416238561745226902035233855),(91343852331852204391964728984977434260034027520,72807407573993698489267815842276370209965870272),(91343852331852204391964728984977434260050804735,72963550911315376151469064221840075660783811783),(91343852331852204391964728984977715734993960960,74056554272567119786877802878786013816509402360),(91343852331852204391964728984977715735010738175,74212697609888797449079051258349719267327343871),(91343852333181432387710959231653854661700485120,85655773616463174693256253932089847305842200320),(91343852333181432387710959231653854661717262335,85811916953784852355457502311653552756660141831),(91343852333181432387710959231654136136660418560,86904920315036595990866240968599490912385732408),(91343852333181432387710959231654136136677195775,87061063652358273653067489348163196363203673919),(91343852333181432387730302044767407253519073280,89938562297286333427919066628694339671134310336),(91343852333181432387730302044767407253535850495,90094705634608011090120315008258045121952251847),(91343852333181432387730302044767688728479006720,91187708995859754725529053665203983277677842424),(91343852333181432387730302044767688728495783935,91343852333181432387730302044767688728495783935)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def tab1 : Array Stamp := #[(0,0),(5443188642739230499541089911916713742335,7137981134705264557771354494340820608820183360),(79208819702303143556395560960,23019989159424478198812618244249146463445091336),(5443188642818439319243393055473109303295,30157970294129742756583972738589967072265274696),(324439325500633676288333772226560,45705385453159647121479704246576066960851736577),(5443188967178556000174766200250485968895,52843366587864911679251058740916887569671919937),(324518534320335979431890167787520,68725374612584125320292322490825213424296827913),(5443188967257764819877069343806881529855,75863355747289389878063676985166034033117011273),(22295300680659888145458395026280650364682240,11822281254355594423808805881251984133358428690),(22300743869302627375957936116192567078424575,18960262389060858981580160375592804742178612050),(22295300680659967354278097329424206760243200,34842270413780072622621424125501130596803520026),(22300743869302706584777638419336123473985535,41980251548485337180392778619841951205623703386),(22295300680984327470959028702568984136908800,57527666707515241545288510127828051094210165267),(22300743869627066701458569792480900850651135,64665647842220506103059864622168871703030348627),(22295300680984406679778731005712540532469760,80547655866939719744101128372077197557655256603),(22300743869627145910278272095624457246212095,87685637001644984301872482866418018166475439963),(91321551589311805241820023772672064271249571840,3658215331536448085857819178349670562020343972),(91321557032500447981050523313761976187963314175,10796196466241712643629173672690491170840527332),(91321551589311805321028843474975207827645132800,26678204490960926284670437422598817025465435308),(91321557032500448060259343016065119744358875135,33816185625666190842441791916939637634285618668),(91321551589312129681145524406348352605021798400,49363600784696095207337523424925737522872080549),(91321557032500772420376023947438264521735540735,56501581919401359765108877919266558131692263909),(91321551589312129760354344108651496161417359360,72383589944120573406150141669174883986317171885),(91321557032500772499584843649741408078131101695,79521571078825837963921496163515704595137355245),(91343846889992465129965482167698344921614254080,15480496585892042509666625059601654695378772662),(91343852333181107869195981708788256838327996415,22618477720597307067437979553942475304198956022),(91343846889992465209174301870001488478009815040,38500485745316520708479243303850801158823863998),(91343852333181107948404801411091400394723557375,45638466880021785266250597798191621767644047358),(91343846889992789569290982801374633255386480640,61185882039051689631146329306177721656230509239),(91343852333181432308521482342464545172100222975,68323863173756954188917683800518542265050692599),(91343846889992789648499802503677776811782041600,84205871198476167829958947550426868119675600575),(91343852333181432387730302044767688728495783935,91343852333181432387730302044767688728495783935)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def codes : Array (List Nat) := #[[3, 12, 21, 26],[3, 12, 22, 25],[3, 13, 20, 26],[3, 13, 22, 24],[3, 14, 20, 25],[3, 14, 21, 24],[5, 10, 19, 28],[5, 10, 22, 25],[5, 11, 18, 28],[5, 11, 22, 24],[5, 14, 18, 25],[5, 14, 19, 24],[6, 9, 19, 28],[6, 9, 21, 26],[6, 11, 17, 28],[6, 11, 21, 24],[6, 13, 17, 26],[6, 13, 19, 24],[7, 9, 18, 28],[7, 9, 20, 26],[7, 10, 17, 28],[7, 10, 20, 25],[7, 12, 17, 26],[7, 12, 18, 25],[9, 14, 18, 21],[9, 14, 19, 20],[10, 13, 17, 22],[10, 13, 19, 20],[11, 12, 17, 22],[11, 12, 18, 21]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def start (r c : Nat) : List Stamp :=
  ((codes[r]!).map (fun b=>tab0[b]!)) ++ ((codes[c]!).map (fun b=>tab1[b]!))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
def test (r : Nat) : Bool := (List.range 30).all (fun c=> !(look 4 (start r c)))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed0 : test 0=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed1 : test 1=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed2 : test 2=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed3 : test 3=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed4 : test 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed5 : test 5=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed6 : test 6=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed7 : test 7=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed8 : test 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed9 : test 9=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed10 : test 10=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed11 : test 11=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed12 : test 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed13 : test 13=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed14 : test 14=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed15 : test 15=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed16 : test 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed17 : test 17=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed18 : test 18=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed19 : test 19=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed20 : test 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed21 : test 21=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed22 : test 22=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed23 : test 23=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed24 : test 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed25 : test 25=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed26 : test 26=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed27 : test 27=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed28 : test 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed29 : test 29=true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem passed (r : Fin 30) : test r.val=true := by
  fin_cases r
  · exact passed0
  · exact passed1
  · exact passed2
  · exact passed3
  · exact passed4
  · exact passed5
  · exact passed6
  · exact passed7
  · exact passed8
  · exact passed9
  · exact passed10
  · exact passed11
  · exact passed12
  · exact passed13
  · exact passed14
  · exact passed15
  · exact passed16
  · exact passed17
  · exact passed18
  · exact passed19
  · exact passed20
  · exact passed21
  · exact passed22
  · exact passed23
  · exact passed24
  · exact passed25
  · exact passed26
  · exact passed27
  · exact passed28
  · exact passed29

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem no_four (r c : Fin 30) : look 4 (start r.val c.val)=false := by
  have h:=passed r
  simp only [test,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
  exact h c.val c.isLt
end Research61536Front

namespace Research61536Codes
abbrev Word := BitVec 5
def bit (x : Word) (i : Fin 5) := x.getLsbD i.val
def separated (a b c d : Word) := ((bit a 0 && !(bit a 1)) || (bit b 0 && !(bit b 1)) || (bit c 0 && !(bit c 1)) || (bit d 0 && !(bit d 1))) &&
 ((bit a 0 && !(bit a 2)) || (bit b 0 && !(bit b 2)) || (bit c 0 && !(bit c 2)) || (bit d 0 && !(bit d 2))) &&
 ((bit a 0 && !(bit a 3)) || (bit b 0 && !(bit b 3)) || (bit c 0 && !(bit c 3)) || (bit d 0 && !(bit d 3))) &&
 ((bit a 0 && !(bit a 4)) || (bit b 0 && !(bit b 4)) || (bit c 0 && !(bit c 4)) || (bit d 0 && !(bit d 4))) &&
 ((bit a 1 && !(bit a 0)) || (bit b 1 && !(bit b 0)) || (bit c 1 && !(bit c 0)) || (bit d 1 && !(bit d 0))) &&
 ((bit a 1 && !(bit a 2)) || (bit b 1 && !(bit b 2)) || (bit c 1 && !(bit c 2)) || (bit d 1 && !(bit d 2))) &&
 ((bit a 1 && !(bit a 3)) || (bit b 1 && !(bit b 3)) || (bit c 1 && !(bit c 3)) || (bit d 1 && !(bit d 3))) &&
 ((bit a 1 && !(bit a 4)) || (bit b 1 && !(bit b 4)) || (bit c 1 && !(bit c 4)) || (bit d 1 && !(bit d 4))) &&
 ((bit a 2 && !(bit a 0)) || (bit b 2 && !(bit b 0)) || (bit c 2 && !(bit c 0)) || (bit d 2 && !(bit d 0))) &&
 ((bit a 2 && !(bit a 1)) || (bit b 2 && !(bit b 1)) || (bit c 2 && !(bit c 1)) || (bit d 2 && !(bit d 1))) &&
 ((bit a 2 && !(bit a 3)) || (bit b 2 && !(bit b 3)) || (bit c 2 && !(bit c 3)) || (bit d 2 && !(bit d 3))) &&
 ((bit a 2 && !(bit a 4)) || (bit b 2 && !(bit b 4)) || (bit c 2 && !(bit c 4)) || (bit d 2 && !(bit d 4))) &&
 ((bit a 3 && !(bit a 0)) || (bit b 3 && !(bit b 0)) || (bit c 3 && !(bit c 0)) || (bit d 3 && !(bit d 0))) &&
 ((bit a 3 && !(bit a 1)) || (bit b 3 && !(bit b 1)) || (bit c 3 && !(bit c 1)) || (bit d 3 && !(bit d 1))) &&
 ((bit a 3 && !(bit a 2)) || (bit b 3 && !(bit b 2)) || (bit c 3 && !(bit c 2)) || (bit d 3 && !(bit d 2))) &&
 ((bit a 3 && !(bit a 4)) || (bit b 3 && !(bit b 4)) || (bit c 3 && !(bit c 4)) || (bit d 3 && !(bit d 4))) &&
 ((bit a 4 && !(bit a 0)) || (bit b 4 && !(bit b 0)) || (bit c 4 && !(bit c 0)) || (bit d 4 && !(bit d 0))) &&
 ((bit a 4 && !(bit a 1)) || (bit b 4 && !(bit b 1)) || (bit c 4 && !(bit c 1)) || (bit d 4 && !(bit d 1))) &&
 ((bit a 4 && !(bit a 2)) || (bit b 4 && !(bit b 2)) || (bit c 4 && !(bit c 2)) || (bit d 4 && !(bit d 2))) &&
 ((bit a 4 && !(bit a 3)) || (bit b 4 && !(bit b 3)) || (bit c 4 && !(bit c 3)) || (bit d 4 && !(bit d 3)))
def known (a b c d : Word) := ((a==3) && (b==12) && (c==21) && (d==26)) ||
 ((a==3) && (b==12) && (c==22) && (d==25)) ||
 ((a==3) && (b==13) && (c==20) && (d==26)) ||
 ((a==3) && (b==13) && (c==22) && (d==24)) ||
 ((a==3) && (b==14) && (c==20) && (d==25)) ||
 ((a==3) && (b==14) && (c==21) && (d==24)) ||
 ((a==5) && (b==10) && (c==19) && (d==28)) ||
 ((a==5) && (b==10) && (c==22) && (d==25)) ||
 ((a==5) && (b==11) && (c==18) && (d==28)) ||
 ((a==5) && (b==11) && (c==22) && (d==24)) ||
 ((a==5) && (b==14) && (c==18) && (d==25)) ||
 ((a==5) && (b==14) && (c==19) && (d==24)) ||
 ((a==6) && (b==9) && (c==19) && (d==28)) ||
 ((a==6) && (b==9) && (c==21) && (d==26)) ||
 ((a==6) && (b==11) && (c==17) && (d==28)) ||
 ((a==6) && (b==11) && (c==21) && (d==24)) ||
 ((a==6) && (b==13) && (c==17) && (d==26)) ||
 ((a==6) && (b==13) && (c==19) && (d==24)) ||
 ((a==7) && (b==9) && (c==18) && (d==28)) ||
 ((a==7) && (b==9) && (c==20) && (d==26)) ||
 ((a==7) && (b==10) && (c==17) && (d==28)) ||
 ((a==7) && (b==10) && (c==20) && (d==25)) ||
 ((a==7) && (b==12) && (c==17) && (d==26)) ||
 ((a==7) && (b==12) && (c==18) && (d==25)) ||
 ((a==9) && (b==14) && (c==18) && (d==21)) ||
 ((a==9) && (b==14) && (c==19) && (d==20)) ||
 ((a==10) && (b==13) && (c==17) && (d==22)) ||
 ((a==10) && (b==13) && (c==19) && (d==20)) ||
 ((a==11) && (b==12) && (c==17) && (d==22)) ||
 ((a==11) && (b==12) && (c==18) && (d==21))

def checked (a : Nat) : Bool := (List.range 32).all fun b=>(List.range 32).all fun c=>(List.range 32).all fun d=>
  !(decide (a≤b ∧ b≤c ∧ c≤d) && separated (BitVec.ofNat 5 a) (BitVec.ofNat 5 b) (BitVec.ofNat 5 c) (BitVec.ofNat 5 d)) || known (BitVec.ofNat 5 a) (BitVec.ofNat 5 b) (BitVec.ofNat 5 c) (BitVec.ofNat 5 d)
private theorem ok0 : checked 0=true := by decide +kernel
private theorem ok1 : checked 1=true := by decide +kernel
private theorem ok2 : checked 2=true := by decide +kernel
private theorem ok3 : checked 3=true := by decide +kernel
private theorem ok4 : checked 4=true := by decide +kernel
private theorem ok5 : checked 5=true := by decide +kernel
private theorem ok6 : checked 6=true := by decide +kernel
private theorem ok7 : checked 7=true := by decide +kernel
private theorem ok8 : checked 8=true := by decide +kernel
private theorem ok9 : checked 9=true := by decide +kernel
private theorem ok10 : checked 10=true := by decide +kernel
private theorem ok11 : checked 11=true := by decide +kernel
private theorem ok12 : checked 12=true := by decide +kernel
private theorem ok13 : checked 13=true := by decide +kernel
private theorem ok14 : checked 14=true := by decide +kernel
private theorem ok15 : checked 15=true := by decide +kernel
private theorem ok16 : checked 16=true := by decide +kernel
private theorem ok17 : checked 17=true := by decide +kernel
private theorem ok18 : checked 18=true := by decide +kernel
private theorem ok19 : checked 19=true := by decide +kernel
private theorem ok20 : checked 20=true := by decide +kernel
private theorem ok21 : checked 21=true := by decide +kernel
private theorem ok22 : checked 22=true := by decide +kernel
private theorem ok23 : checked 23=true := by decide +kernel
private theorem ok24 : checked 24=true := by decide +kernel
private theorem ok25 : checked 25=true := by decide +kernel
private theorem ok26 : checked 26=true := by decide +kernel
private theorem ok27 : checked 27=true := by decide +kernel
private theorem ok28 : checked 28=true := by decide +kernel
private theorem ok29 : checked 29=true := by decide +kernel
private theorem ok30 : checked 30=true := by decide +kernel
private theorem ok31 : checked 31=true := by decide +kernel
private theorem allok (k:Fin 32):checked k.val=true := by
  fin_cases k
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31

theorem all_four (a b c d : Word) (ab : a≤b) (bc : b≤c) (cd : c≤d)
    (sep : separated a b c d = true) : known a b c d = true := by
  have h := allok ⟨a.toNat,a.isLt⟩
  simp only [checked,List.all_eq_true,List.mem_range] at h
  have H := h b.toNat b.isLt c.toNat c.isLt d.toNat d.isLt
  simp only [BitVec.ofNat_toNat] at H
  have bounds : a.toNat≤b.toNat ∧ b.toNat≤c.toNat ∧ c.toNat≤d.toNat := ⟨ab,bc,cd⟩
  simpa [bounds,sep] using H
end Research61536Codes

namespace Research61536
open Research61536Front
open Classical

lemma sequence_preserves {S F : Finset Table} (run : Sequence S F) (p q : Cell) :
    preserve S p q → preserve F p q := by
  induction run with
  | nil => exact id
  | merge D a b op F _ _ _ _ _ ih =>
    intro h
    apply ih
    intro u hu hx
    rcases Finset.mem_insert.mp hu with rfl|hu
    · have h₁ := h a (by simp)
      have h₂ := h b (by simp)
      cases op <;> simp at hx ⊢
      · exact hx.elim (fun k=>Or.inl (h₁ k)) (fun k=>Or.inr (h₂ k))
      · exact ⟨h₁ hx.1,h₂ hx.2⟩
    · exact h u (by simp [hu]) hx

lemma selected_erase {α : Type*} [DecidableEq α] (l : List α) (a : α) (h : a ∈ l) :
    (a,l.erase a) ∈ pick l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases e : a=b
    · subst b;simp [pick]
    · have r := ih (List.mem_of_ne_of_mem e h)
      simp only [pick,List.mem_cons,List.mem_map]
      right
      refine ⟨(a,l.erase a),r,?_⟩
      simp [List.erase_cons,e,Ne.symm e]

lemma selected_map {α β : Type*} (f : α→β) (l : List α) (a : α) (r : List α) (h : (a,r)∈pick l) :
    (f a,r.map f) ∈ pick (l.map f) := by
  induction l generalizing a r with
  | nil => simp [pick] at h
  | cons u s ih =>
    simp only [pick,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨⟨a',s'⟩,mem,rfl,rfl⟩
    · simp [pick]
    · simp only [List.map_cons,pick,List.mem_cons,List.mem_map]
      exact Or.inr ⟨(f a',s'.map f),ih a' s' mem,rfl⟩

lemma sequence_look (z : Table → Stamp)
    (combine : ∀ a b (op : Bool), z (if op then a∩b else a∪b) = join (z a) (z b) op)
    (good : ∀ l : List Table, (∀ p q,preserve l.toFinset p q → preserve {target} p q) → viable (l.map z)=true)
    {S F : Finset Table} (q : Sequence S F) (last : F={target}) :
    ∀ (d : ℕ) (l : List Table), l.Nodup → l.toFinset=S → d<S.card → look d (l.map z)=true := by
  classical
  induction q with
  | nil S =>
    intro d l _ eq n
    have sc : S.card=1 := by rw [last,Finset.card_singleton]
    have e : d=0 := by omega
    simp only [e,look]
    apply good l
    intro p q h;rw [←last,←eq];exact h
  | merge D a b op F ha hb diff fresh rest ih =>
    intro d l nd eq n
    have ordered : ∀ p q,preserve l.toFinset p q → preserve {target} p q := by
      rw [eq,←last]
      exact fun p q=>sequence_preserves (Sequence.merge D a b op F ha hb diff fresh rest) p q
    have v := good l ordered
    cases d with
    | zero => exact v
    | succ d =>
      have ma : a∈l := by rw [←List.mem_toFinset,eq];simp
      have mb : b∈l.erase a := by
        apply (List.mem_erase_of_ne (Ne.symm diff)).mpr
        rw [←List.mem_toFinset,eq];simp
      let r := (l.erase a).erase b
      have nr : r.Nodup := (nd.erase a).erase b
      have er : r.toFinset = D := by
        ext u
        simp only [r,List.mem_toFinset,(nd.erase a).mem_erase_iff,nd.mem_erase_iff]
        have allu : u∈l ↔ u=a ∨ u=b ∨ u∈D := by rw [←List.mem_toFinset,eq];simp
        rw [allu]
        by_cases ea : u=a
        · subst u;simp [ha]
        by_cases eb : u=b
        · subst u;simp [hb]
        simp [ea,eb]
      let y := if op then a∩b else a∪b
      have notY : y∉r := by rw [←List.mem_toFinset,er];exact fresh
      have nall := Finset.card_insert_of_notMem (show a∉insert b D by simpa [diff] using ha)
      have nb := Finset.card_insert_of_notMem hb
      have ny := Finset.card_insert_of_notMem fresh
      have future := ih last d (y::r) (List.nodup_cons.mpr ⟨notY,nr⟩)
        (by simp [y,er]) (by omega)
      simp only [List.map_cons, y, combine] at future
      have p1 := selected_map z l a (l.erase a) (selected_erase l a ma)
      have p2 := selected_map z (l.erase a) b r (selected_erase _ b mb)
      simp only [look,v,Bool.true_and,List.any_eq_true]
      refine ⟨_,p1,_,p2,?_⟩
      cases op <;> simp [future] at *
end Research61536

namespace Research61536
open Research61536Front
noncomputable section
open Classical
set_option maxRecDepth 7000 in
def vector {n : Nat} (f : Fin n → Bool) : BitVec n := (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)
@[simp] lemma vector_bit {n : Nat} (f : Fin n → Bool) (i : Fin n) : (vector f).getLsbD i.val=f i := by
  simp only [vector,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]
set_option maxRecDepth 7000 in
def pairs : Array (Cell × Cell) := #[((0,0),(0,2)),((0,0),(0,3)),((0,0),(0,4)),((0,0),(1,1)),((0,0),(1,3)),((0,0),(1,4)),((0,0),(2,0)),((0,0),(2,4)),((0,0),(3,0)),((0,0),(3,3)),((0,0),(4,1)),((0,0),(4,2)),((0,1),(0,2)),((0,1),(0,3)),((0,1),(0,4)),((0,1),(1,1)),((0,1),(1,3)),((0,1),(1,4)),((0,1),(2,0)),((0,1),(2,4)),((0,1),(3,0)),((0,1),(3,3)),((0,1),(4,1)),((0,1),(4,2)),((1,0),(0,2)),((1,0),(0,3)),((1,0),(0,4)),((1,0),(1,1)),((1,0),(1,3)),((1,0),(1,4)),((1,0),(2,0)),((1,0),(2,4)),((1,0),(3,0)),((1,0),(3,3)),((1,0),(4,1)),((1,0),(4,2)),((1,2),(0,2)),((1,2),(0,3)),((1,2),(0,4)),((1,2),(1,1)),((1,2),(1,3)),((1,2),(1,4)),((1,2),(2,0)),((1,2),(2,4)),((1,2),(3,0)),((1,2),(3,3)),((1,2),(4,1)),((1,2),(4,2)),((2,1),(0,2)),((2,1),(0,3)),((2,1),(0,4)),((2,1),(1,1)),((2,1),(1,3)),((2,1),(1,4)),((2,1),(2,0)),((2,1),(2,4)),((2,1),(3,0)),((2,1),(3,3)),((2,1),(4,1)),((2,1),(4,2)),((2,2),(0,2)),((2,2),(0,3)),((2,2),(0,4)),((2,2),(1,1)),((2,2),(1,3)),((2,2),(1,4)),((2,2),(2,0)),((2,2),(2,4)),((2,2),(3,0)),((2,2),(3,3)),((2,2),(4,1)),((2,2),(4,2)),((2,3),(0,2)),((2,3),(0,3)),((2,3),(0,4)),((2,3),(1,1)),((2,3),(1,3)),((2,3),(1,4)),((2,3),(2,0)),((2,3),(2,4)),((2,3),(3,0)),((2,3),(3,3)),((2,3),(4,1)),((2,3),(4,2)),((3,1),(0,2)),((3,1),(0,3)),((3,1),(0,4)),((3,1),(1,1)),((3,1),(1,3)),((3,1),(1,4)),((3,1),(2,0)),((3,1),(2,4)),((3,1),(3,0)),((3,1),(3,3)),((3,1),(4,1)),((3,1),(4,2)),((3,2),(0,2)),((3,2),(0,3)),((3,2),(0,4)),((3,2),(1,1)),((3,2),(1,3)),((3,2),(1,4)),((3,2),(2,0)),((3,2),(2,4)),((3,2),(3,0)),((3,2),(3,3)),((3,2),(4,1)),((3,2),(4,2)),((3,4),(0,2)),((3,4),(0,3)),((3,4),(0,4)),((3,4),(1,1)),((3,4),(1,3)),((3,4),(1,4)),((3,4),(2,0)),((3,4),(2,4)),((3,4),(3,0)),((3,4),(3,3)),((3,4),(4,1)),((3,4),(4,2)),((4,0),(0,2)),((4,0),(0,3)),((4,0),(0,4)),((4,0),(1,1)),((4,0),(1,3)),((4,0),(1,4)),((4,0),(2,0)),((4,0),(2,4)),((4,0),(3,0)),((4,0),(3,3)),((4,0),(4,1)),((4,0),(4,2)),((4,3),(0,2)),((4,3),(0,3)),((4,3),(0,4)),((4,3),(1,1)),((4,3),(1,3)),((4,3),(1,4)),((4,3),(2,0)),((4,3),(2,4)),((4,3),(3,0)),((4,3),(3,3)),((4,3),(4,1)),((4,3),(4,2)),((4,4),(0,2)),((4,4),(0,3)),((4,4),(0,4)),((4,4),(1,1)),((4,4),(1,3)),((4,4),(1,4)),((4,4),(2,0)),((4,4),(2,4)),((4,4),(3,0)),((4,4),(3,3)),((4,4),(4,1)),((4,4),(4,2))]

set_option maxRecDepth 7000 in
def px (i : Fin 156) := (pairs[i.val]!).1
set_option maxRecDepth 7000 in
def qx (i : Fin 156) := (pairs[i.val]!).2
set_option maxRecDepth 7000 in
theorem signs : ∀ i : Fin 156, Nat.testBit 26949795 (5*(px i).1.val+(px i).2.val)=true ∧ Nat.testBit 26949795 (5*(qx i).1.val+(qx i).2.val)=false := by decide +kernel
set_option maxRecDepth 7000 in
def stamp (s : Table) : Stamp := (vector (fun i=>decide (px i∈s)),vector (fun i=>decide (qx i∈s)))
set_option maxRecDepth 7000 in
theorem posBit (s : Table) (i : Fin 156) : (stamp s).1.getLsbD i.val=decide (px i∈s) := vector_bit _ _
set_option maxRecDepth 7000 in
theorem negBit (s : Table) (i : Fin 156) : (stamp s).2.getLsbD i.val=decide (qx i∈s) := vector_bit _ _
set_option maxRecDepth 7000 in
theorem stamp_combine (a b : Table) (op : Bool) : stamp (if op then a∩b else a∪b)=join (stamp a) (stamp b) op := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> cases op
  · simp only [join,Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_or,BitVec.getLsbD_and]
    rw [posBit _ ⟨i,hi⟩,posBit _ ⟨i,hi⟩,posBit _ ⟨i,hi⟩]
    by_cases x : px ⟨i,hi⟩ ∈ a <;> by_cases y : px ⟨i,hi⟩∈b <;> simp [x,y]
  · simp only [join,Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_or,BitVec.getLsbD_and]
    rw [posBit _ ⟨i,hi⟩,posBit _ ⟨i,hi⟩,posBit _ ⟨i,hi⟩]
    by_cases x : px ⟨i,hi⟩ ∈ a <;> by_cases y : px ⟨i,hi⟩∈b <;> simp [x,y]
  · simp only [join,Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_or,BitVec.getLsbD_and]
    rw [negBit _ ⟨i,hi⟩,negBit _ ⟨i,hi⟩,negBit _ ⟨i,hi⟩]
    by_cases x : qx ⟨i,hi⟩ ∈ a <;> by_cases y : qx ⟨i,hi⟩∈b <;> simp [x,y]
  · simp only [join,Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_or,BitVec.getLsbD_and]
    rw [negBit _ ⟨i,hi⟩,negBit _ ⟨i,hi⟩,negBit _ ⟨i,hi⟩]
    by_cases x : qx ⟨i,hi⟩ ∈ a <;> by_cases y : qx ⟨i,hi⟩∈b <;> simp [x,y]
set_option maxRecDepth 7000 in
lemma markFold (w : List Stamp) (j : Fin 156) (acc : BitVec 156) :
    ((w.foldl (fun n v=>n ||| distinction v) acc).getLsbD j.val=true) ↔
      acc.getLsbD j.val=true ∨ ∃ s∈w, s.1.getLsbD j.val=true ∧ s.2.getLsbD j.val=false := by
  induction w generalizing acc with
  | nil=>simp
  | cons t l ih=>
    rw [List.foldl_cons,ih]
    simp [distinction,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,j.isLt]
    tauto

set_option maxRecDepth 7000 in
theorem stamp_good (l : List Table) (o : ∀ p q,preserve l.toFinset p q → preserve {target} p q) :
    viable (l.map stamp)=true := by
  unfold viable
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 156:=⟨i,hi⟩
  have y : px j∈target := (signs j).1
  have n : qx j∉target := fun h=>Bool.noConfusion (h.symm.trans (signs j).2)
  have wit : ∃ s∈l,px j∈s ∧ qx j∉s := by
    by_contra! none
    apply n
    apply o _ _ _ target (by simp) y
    intro t ht on
    exact none t (by simpa using ht) on
  obtain ⟨s,hs,yes,no⟩ := wit
  have g : ((l.map stamp).foldl (fun n v=>n ||| distinction v) 0).getLsbD j.val=true := by
    apply (markFold _ _ _).mpr
    right;refine ⟨stamp s,List.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩
    rw [posBit,negBit];simp [yes,no]
  rw [show (-1 : BitVec 156)=BitVec.allOnes 156 from by decide +kernel,BitVec.getLsbD_allOnes];simpa only [hi,decide_true] using g

set_option maxRecDepth 7000 in
def rowSet (w : BitVec 5) : Table := {p|w.getLsbD p.1.val=true}
set_option maxRecDepth 7000 in
def colSet (w : BitVec 5) : Table := {p|w.getLsbD p.2.val=true}
set_option maxRecDepth 7000 in
theorem row_lifts : ∀ (w : Fin 32) (i : Fin 156), ((tab0[w.val]!).1.getLsbD i.val = w.val.testBit (px i).1.val) ∧
    ((tab0[w.val]!).2.getLsbD i.val = w.val.testBit (qx i).1.val) := by decide +kernel
set_option maxRecDepth 7000 in
theorem col_lifts : ∀ (w : Fin 32) (i : Fin 156), ((tab1[w.val]!).1.getLsbD i.val = w.val.testBit (px i).2.val) ∧
    ((tab1[w.val]!).2.getLsbD i.val = w.val.testBit (qx i).2.val) := by decide +kernel

set_option maxRecDepth 7000 in
theorem row_stamp (w : BitVec 5) : stamp (rowSet w)=tab0[w.toNat]! := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [posBit _ ⟨i,hi⟩]
    simp only [rowSet,Set.mem_setOf_eq,Bool.decide_eq_true]
    exact ((row_lifts ⟨w.toNat,w.isLt⟩ ⟨i,hi⟩).1).symm
  · rw [negBit _ ⟨i,hi⟩]
    simp only [rowSet,Set.mem_setOf_eq,Bool.decide_eq_true]
    exact ((row_lifts ⟨w.toNat,w.isLt⟩ ⟨i,hi⟩).2).symm
set_option maxRecDepth 7000 in
theorem col_stamp (w : BitVec 5) : stamp (colSet w)=tab1[w.toNat]! := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [posBit _ ⟨i,hi⟩]
    simp only [colSet,Set.mem_setOf_eq,Bool.decide_eq_true]
    exact ((col_lifts ⟨w.toNat,w.isLt⟩ ⟨i,hi⟩).1).symm
  · rw [negBit _ ⟨i,hi⟩]
    simp only [colSet,Set.mem_setOf_eq,Bool.decide_eq_true]
    exact ((col_lifts ⟨w.toNat,w.isLt⟩ ⟨i,hi⟩).2).symm

end
end Research61536

namespace Research61536
open Research61536Codes Research61536Front
noncomputable section
open Classical
set_option maxRecDepth 7000 in
def sideR (w : BitVec 5) : Table := {p|w.getLsbD p.1.val=true}
set_option maxRecDepth 7000 in
def sideC (w : BitVec 5) : Table := {p|w.getLsbD p.2.val=true}
set_option maxRecDepth 7000 in
def word (s : Side) : BitVec 5 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 5=>decide (i∈s)))).cast (by simp)
set_option maxRecDepth 7000 in
lemma word_bit (s : Side) (i : Fin 5) : (word s).getLsbD i.val=decide (i∈s) := by
  simp only [word,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]

set_option maxRecDepth 7000 in
lemma basisLists (L : List Table) (free : ∀ u∈L,u∈sides) :
    ∃ r c : List Word,L.toFinset = ((r.map sideR)++(c.map sideC)).toFinset ∧ r.length+c.length=L.length := by
  induction L with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons x l ih =>
    obtain ⟨r,c,e,h⟩ := ih (fun t ht=>free t (by simp [ht]))
    rcases free x (by simp) with ⟨s,rfl⟩|⟨s,rfl⟩
    · refine ⟨word s::r,c,?_,by simp;omega⟩
      have ex : sideR (word s)={p : Cell|p.1∈s} := by ext p;change (word s).getLsbD p.1.val=true ↔ p.1∈s;rw [word_bit,decide_eq_true_eq]
      simp only [List.toFinset_cons,List.map_cons,List.cons_append,ex,e]
    · refine ⟨r,word s::c,?_,by simp;omega⟩
      have ex : sideC (word s)={p : Cell|p.2∈s} := by ext p;change (word s).getLsbD p.2.val=true ↔ p.2∈s;rw [word_bit,decide_eq_true_eq]
      simp only [List.toFinset_cons,List.map_cons,List.toFinset_append,ex] at e ⊢
      rw [e];ext v;simp [or_assoc,or_left_comm,or_comm]

set_option maxRecDepth 7000 in
theorem rowOffNat : ∀ i j : Fin 5, i≠j → ∃ k : Fin 5,Nat.testBit 26949795 (5*i.val+k.val)=true ∧ Nat.testBit 26949795 (5*j.val+k.val)=false := by decide +kernel
set_option maxRecDepth 7000 in
theorem colOffNat : ∀ i j : Fin 5, i≠j → ∃ k : Fin 5,Nat.testBit 26949795 (5*k.val+i.val)=true ∧ Nat.testBit 26949795 (5*k.val+j.val)=false := by decide +kernel
set_option maxRecDepth 7000 in
theorem rowOff (i j : Fin 5) (ne:i≠j) : ∃ k : Fin 5,(i,k)∈target ∧ (j,k)∉target := by
  obtain ⟨k,h,n⟩ := rowOffNat i j ne
  exact ⟨k,h,fun yes=>Bool.noConfusion (yes.symm.trans n)⟩
set_option maxRecDepth 7000 in
theorem colOff (i j : Fin 5) (ne:i≠j) : ∃ k : Fin 5,(k,i)∈target ∧ (k,j)∉target := by
  obtain ⟨k,h,n⟩ := colOffNat i j ne
  exact ⟨k,h,fun yes=>Bool.noConfusion (yes.symm.trans n)⟩

set_option maxRecDepth 7000 in
def Disting (l : List Word) := ∀ i j : Fin 5,i≠j →
  ∃ w∈l,w.getLsbD i.val=true ∧ w.getLsbD j.val=false

set_option maxRecDepth 7000 in
lemma basis_separates (r c : List Word)
    (ord : ∀ x y,preserve ((r.map sideR)++(c.map sideC)).toFinset x y → preserve {target} x y) :
    Disting r ∧ Disting c := by
  constructor
  · intro i j ne
    obtain ⟨k,y,n⟩ := rowOff i j ne
    by_contra! none
    apply n
    apply ord _ _ _ target (by simp) y
    intro t ht
    simp only [List.mem_toFinset,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨w,h,rfl⟩|⟨w,_,rfl⟩
    · exact fun z=>by simpa [sideR,sideC] using none w h z
    · exact id
  · intro i j ne
    obtain ⟨k,y,n⟩ := colOff i j ne
    by_contra! none
    apply n
    apply ord _ _ _ target (by simp) y
    intro t ht
    simp only [List.mem_toFinset,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨w,_,rfl⟩|⟨w,h,rfl⟩
    · exact id
    · exact fun z=>by simpa [sideR,sideC] using none w h z

set_option maxRecDepth 7000 in
lemma four_required (r : List Word) (dist : Disting r) : 4≤r.length := by
  by_contra! h
  let lift := fun w : Word=>({x : Fin 5|w.getLsbD x.val=true} : Side)
  obtain ⟨i,j,neq,ord⟩:=comparable (r.map lift) (by simp only [List.length_map];omega) (fun i=>(⟨i.val,by omega⟩ : Fin 5))
  have ne : (⟨i.val,by omega⟩ : Fin 5)≠⟨j.val,by omega⟩ := by intro e;exact neq (Fin.ext (congrArg (fun z : Fin 5=>z.val) e))
  obtain ⟨w,mem,yes,no⟩:=dist _ _ ne
  have res := ord (lift w) (List.mem_map.mpr ⟨w,mem,rfl⟩) yes
  exact Bool.noConfusion (res.symm.trans no)

set_option maxRecDepth 7000 in
lemma classification (r : List Word) (len : r.length=4) (dist : Disting r) :
    ∃ k : Fin 30, r.Perm ((codes[k.val]!).map (BitVec.ofNat 5)) := by
  let t := r.mergeSort (fun a b=>decide (a≤b))
  have perm : t.Perm r := List.mergeSort_perm _ _
  have order : t.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (r:=(· ≤ ·)) r
  obtain ⟨a,b,c,d,e⟩ := List.length_eq_four.mp (perm.length_eq.trans len)
  have tr : Disting [a,b,c,d] := by
    intro i j ne
    obtain ⟨w,mem,yes,no⟩ := dist i j ne
    exact ⟨w,e ▸ perm.mem_iff.mpr mem,yes,no⟩
  have pair (i j : Fin 5) (ne : i≠j) :
      ((bit a i && !(bit a j)) || (bit b i && !(bit b j)) || (bit c i && !(bit c j)) || (bit d i && !(bit d j))) = true := by
    obtain ⟨w,m,yes,no⟩ := tr i j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp only [bit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] <;> tauto
  have sep : separated a b c d=true := by
    simp only [separated,Bool.and_eq_true]
    repeat' constructor
    all_goals exact pair _ _ (by decide)
  rw [e] at order
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,
    forall_eq_or_imp,not_false_eq_true,forall_false,implies_true,and_true] at order
  have known' := all_four a b c d (by tauto) (by tauto) (by tauto) sep
  simp only [known,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc,and_assoc] at known'
  rw [←e] at tr
  have init : r.Perm [a,b,c,d] := e ▸ perm.symm
  rcases known' with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h0
    exact ⟨0,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h1
    exact ⟨1,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h2
    exact ⟨2,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h3
    exact ⟨3,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h4
    exact ⟨4,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h5
    exact ⟨5,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h6
    exact ⟨6,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h7
    exact ⟨7,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h8
    exact ⟨8,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h9
    exact ⟨9,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h10
    exact ⟨10,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h11
    exact ⟨11,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h12
    exact ⟨12,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h13
    exact ⟨13,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h14
    exact ⟨14,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h15
    exact ⟨15,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h16
    exact ⟨16,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h17
    exact ⟨17,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h18
    exact ⟨18,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h19
    exact ⟨19,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h20
    exact ⟨20,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h21
    exact ⟨21,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h22
    exact ⟨22,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h23
    exact ⟨23,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h24
    exact ⟨24,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h25
    exact ⟨25,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h26
    exact ⟨26,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h27
    exact ⟨27,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h28
    exact ⟨28,init⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h29
    exact ⟨29,init⟩

set_option maxRecDepth 7000 in
def logicalSeeds (r c : Fin 30) :=
  ((codes[r.val]!).map (fun n=>sideR (BitVec.ofNat 5 n))) ++ ((codes[c.val]!).map (fun n=>sideC (BitVec.ofNat 5 n)))

set_option maxRecDepth 7000 in
theorem canonical_basis (B : Finset Table) (card : B.card=8) (free : ∀ u∈B,u∈sides)
    (ord : ∀ p q,preserve B p q → preserve {target} p q) :
    ∃ r c : Fin 30,(logicalSeeds r c).toFinset=B ∧ (logicalSeeds r c).Nodup := by
  obtain ⟨rs,cs,e,len⟩ := basisLists B.toList (by simpa using free)
  simp only [Finset.toList_toFinset,Finset.length_toList] at e len
  rw [e] at ord
  obtain ⟨dr,dc⟩ := basis_separates rs cs ord
  have h₁:=four_required rs dr
  have h₂:=four_required cs dc
  obtain ⟨i,pi⟩:=classification rs (by omega) dr
  obtain ⟨j,pj⟩:=classification cs (by omega) dc
  have perm : ((rs.map sideR)++cs.map sideC).Perm (logicalSeeds i j) := by
    simpa [logicalSeeds,List.map_map,Function.comp_def] using (pi.map sideR).append (pj.map sideC)
  have src : (logicalSeeds i j).toFinset=B := by
    rw [e];ext t;simpa only [List.mem_toFinset] using (show t∈logicalSeeds i j ↔ t∈_ from perm.mem_iff.symm)
  have sz : (logicalSeeds i j).length=8 := by rw [←perm.length_eq,List.length_append,List.length_map,List.length_map];omega
  refine ⟨i,j,src,?_⟩
  apply List.nodup_iff_length_dedup_eq.mpr
  rw [←List.card_toFinset,src,sz,card]
end
end Research61536

namespace Research61536
open Research61536Front
theorem codeBounds : ∀ k : Fin 30,(codes[k.val]!).all (fun b=>decide (b<32))=true := by decide +kernel

theorem stamp_seeds (i j : Fin 30) : (logicalSeeds i j).map stamp=start i.val j.val := by
  simp only [logicalSeeds,start,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro n hn
    have small := (List.all_eq_true.mp (codeBounds i)) n hn
    have h : n<32 := of_decide_eq_true small
    rw [show sideR (BitVec.ofNat 5 n)=rowSet (BitVec.ofNat 5 n) from rfl,row_stamp]
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · apply List.map_congr_left
    intro n hn
    have small := (List.all_eq_true.mp (codeBounds j)) n hn
    have h : n<32 := of_decide_eq_true small
    rw [show sideC (BitVec.ofNat 5 n)=colSet (BitVec.ofNat 5 n) from rfl,col_stamp]
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem impossible : ¬∃ gs : List Gate,gs.length≤7 ∧ target∈gs.foldl step sides := by
  rintro ⟨gs,hlen,out⟩
  obtain ⟨B,card,free,valid,run⟩ := linear_of_seven gs hlen out
  obtain ⟨i,j,eq,nd⟩ := canonical_basis B card free valid
  have yes := sequence_look stamp stamp_combine stamp_good run rfl 4 (logicalSeeds i j) nd eq (by omega)
  rw [stamp_seeds,no_four] at yes
  contradiction
end Research61536

end PEqualNP.Outside.L_meta_61537_aux

open PEqualNP.Outside.L_meta_61537_aux

theorem PEqualNP.Outside.L_meta_61537 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26949795 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact Research61536.impossible
