import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128707__k13
namespace jn
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def b5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 if conj then (a&&&b)&&&d else (a|||b)&&&d
def b6 (d a:Nat):Nat:=d^^^(d&&&a)
def g4 (d a:Nat):Prop:=a&&&d=a
def c6 (d a:Nat):Prop:=a≠0/\a≠d
def b3 (s:Finset Nat) (keep:Bool) (a:Nat):Finset Nat :=
 if keep then insert a s else s
inductive Run (d out:Nat):Nat->Finset Nat->Prop
 | done:Run d out 0 {out}
 | unary {s:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:Run d out s (insert (b6 d a) (b3 tail keep a))) :
  Run d out (s+1) (insert a tail)
 | binary {s:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:Run d out s (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  Run d out (s+1) (insert a (insert b tail))
inductive Read (d:Nat) (bank:List Nat):Nat->Prop
 | zero:Read d bank 0
 | full:Read d bank d
 | mem {a:Nat}:a∈bank->Read d bank a
theorem Read.old {d v:Nat} {bank:List Nat} (r:Read d bank v) (nc:c6 d v):v∈bank:=by
 cases r with
 | zero=>exact (nc.1 rfl).elim
 | full=>exact (nc.2 rfl).elim
 | mem h=>exact h
theorem Read.valid {d v:Nat} {bank:List Nat} (r:Read d bank v) (all:∀ x∈bank,g4 d x):g4 d v:=by
 cases r with
 | zero=>simp [g4]
 | full=>simp [g4]
 | mem hv=>exact all _ hv
theorem gh (d a b:Nat) (conj:Bool):g4 d (b5 d conj a b):=by
 cases conj <;> simp [g4,b5,Nat.and_assoc,Nat.and_self]
theorem gv (d a:Nat):g4 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g4,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cc {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2;simp [e,b6]
 · intro e
   apply nc.1;simp [e,b6]
theorem gm (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem cr {d a b:Nat} (cmp:Bool) (ha:g4 d a) (hb:g4 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g4 at ha hb;intro nc h
 rcases h with h | h | h | h | h
 · subst a
   cases cmp
   · exact Or.inr (by simpa [b5] using hb)
   · exact (nc.1 (by simp [b5])).elim
 · subst a
   cases cmp
   · exact (nc.2 (by simp [b5,gm])).elim
   · exact Or.inr (by rw [b5,if_pos rfl,Nat.and_comm d b,hb,hb])
 · subst b
   cases cmp
   · exact Or.inl (by simpa [b5] using ha)
   · exact (nc.1 (by simp [b5])).elim
 · subst b
   cases cmp
   · exact (nc.2 (by simp [b5,Nat.or_comm a d,gm])).elim
   · exact Or.inl (by simpa [b5] using ha)
 · subst b
   cases cmp <;> exact Or.inl (by simpa [b5] using ha)
inductive Step (d:Nat) (old:List Nat):Nat->Prop
 | existing {a:Nat}:Read d old a->Step d old a
 | unary {a:Nat}:Read d old a->Step d old (b6 d a)
 | binary {a b:Nat} (conj:Bool):Read d old a->Read d old b->Step d old (b5 d conj a b)
theorem Step.valid {d z:Nat} {bank:List Nat} (h:Step d bank z) (all:∀ x∈bank,g4 d x):g4 d z:=by
 cases h with
 | existing a=>exact a.valid all
 | unary a=>exact gv _ _
 | binary conj a b=>exact gh _ _ _ _
theorem gl {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
 ext x
 by_cases i:a∈S
 · by_cases e:x=a
   · subst x
     simp [b3,i,ha]
   · simp [b3,i,e]
 · have no:a∉S.erase z:=fun hm=>i (Finset.mem_of_mem_erase hm)
   simp [b3,i,Finset.erase_eq_of_notMem no]
theorem pull {d b4 z s:Nat} {bank:List Nat} {S:Finset Nat} (all:∀ a∈bank,g4 d a) (h:Step d bank z) (contains:∀ x∈S,x∈z :: bank) (nz:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=s+1/\(∀ x∈R,x∈bank)/\(∀ x∈R,c6 d x)/\Run d b4 q R:=by
 by_cases old:z∈bank
 · exact ⟨s,S,by omega,fun x hx=>by
    rcases List.mem_cons.mp (contains x hx) with rfl | hm
    · exact old
    · exact hm,nz,run⟩
 by_cases active:z∈S
 · have useful:=nz z active
   have prev (w:Nat) (hw:w∈S.erase z):w∈bank:=by
    rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
    · exact ((Finset.mem_erase.mp hw).1 eq).elim
    · exact hm
   cases h with
   | existing r=>exact (old (r.old useful)).elim
   | unary r =>
    rename_i a;have nna:=cc useful;have ma:=r.old nna
    have az:a≠b6 d a:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    let R:=(S.erase (b6 d a)).erase a;refine ⟨s+1,insert a R,le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact ma
      · exact prev x (Finset.mem_of_mem_erase hi)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact nna
      · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    · refine Run.unary a (decide (a∈S)) (by simp [R]) (by simp [R,Ne.symm az]) useful ?_
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gl active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b;have va:=ra.valid all;have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases cr cmp va vb useful hs with eq | eq
     · have na:c6 d a:=eq▸useful
       exact old (eq.symm▸ra.old na)
     · have nb:c6 d b:=eq▸useful
       exact old (eq.symm▸rb.old nb)
    push Not at clean
    have ma:=ra.old ⟨clean.1,clean.2.1⟩;have mb:=rb.old ⟨clean.2.2.1,clean.2.2.2.1⟩;let r:=b5 d cmp a b
    have an:a≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    have bn:b≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp mb)
    let R:=((S.erase r).erase a).erase b;refine ⟨s+1,insert a (insert b R),le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ma
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact mb
      exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨clean.1,clean.2.1⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨clean.2.2.1,clean.2.2.2.1⟩
      exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
    · refine Run.binary a b cmp (decide (a∈S)) (decide (b∈S))
       clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R,r,Ne.symm an,Ne.symm bn]) useful ?_
      change Run d b4 s (insert r (b3 (b3 R (decide (b∈S)) b) (decide (a∈S)) a))
      have restoreB:b3 R (decide (b∈S)) b=(S.erase r).erase a:=by
       by_cases hb:b∈S
       · have hb':b∈(S.erase r).erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2,Finset.mem_erase.mpr ⟨bn,hb⟩⟩
         rw [b3,if_pos (by simpa only [decide_eq_true_eq] using hb)]
         exact Finset.insert_erase hb'
       · have absent:b∉(S.erase r).erase a:=fun hm=>hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
         simp [b3,hb,R,Finset.erase_eq_of_notMem absent]
      rw [restoreB,gl active an,Finset.insert_erase active];exact run
 · refine ⟨s,S,by omega,fun x hx => ?_,nz,run⟩
   rcases List.mem_cons.mp (contains x hx) with eq | h
   · exact (active (eq▸hx)).elim
   · exact h
end b0
namespace b0
theorem Run.agree {d out s:Nat} {ws:Finset Nat} (run:Run d out s ws) (p n:Nat) (pd:d.testBit p=d.testBit n) (agree:∀ w∈ws,w.testBit p=w.testBit n):out.testBit p=out.testBit n:=by
 induction run with
 | done=>exact agree _ (Finset.mem_singleton_self _)
 | unary a keep an fresh good c9 ih =>
  apply ih;intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have h:=agree a (Finset.mem_insert_self _ _)
    simp only [b6,Nat.testBit_xor,Nat.testBit_and,pd,h]
  · apply agree
    cases keep
    · exact Finset.mem_insert_of_mem hz
    · exact hz
 | binary a b conj ka kb ab an bn fresh good c9 ih =>
  apply ih;intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have ha:=agree a (Finset.mem_insert_self _ _)
    have hb:=agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases conj <;> simp [b5,Nat.testBit_and,Nat.testBit_or,pd,ha,hb]
  · apply agree
    cases ka <;> cases kb <;> simp only [b3,Bool.false_eq_true,ite_false,ite_true] at hz
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    · exact Finset.mem_insert_of_mem hz
    · rcases Finset.mem_insert.mp hz with rfl | ht
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    · exact hz
inductive f2 (d:Nat) (h4:List Nat):Nat->List Nat->Prop
 | raw:f2 d h4 0 h4
 | step {p:Nat} {bank:List Nat} {z:Nat} :
  f2 d h4 p bank->Step d bank z->f2 d h4 (p+1) (z :: bank)
theorem f2.valid {d p:Nat} {h4 bank:List Nat} (h:f2 d h4 p bank) (raw:∀ z∈h4,g4 d z):∀ x∈bank,g4 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f2.reduce {d p s b4:Nat} {h4 bank:List Nat} {S:Finset Nat} (h:f2 d h4 p bank) (raw:∀ z∈h4,g4 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h4)/\Run d b4 q R:=by
 induction h generalizing s S with
 | raw=>exact ⟨s,S,by simp,active,run⟩
 | step prev new ih =>
  obtain ⟨q,R,cost,support,nt,short⟩ :=
   pull (prev.valid raw) new active nontrivial run
  obtain ⟨r,T,smaller,atRoot,final⟩:=ih support nt short
  exact ⟨r,T,by omega,atRoot,final⟩
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def d3 (d:Nat) (w:List Nat) (g:Gate):Nat :=
 match g.op,g.inputs with
 | .and,[]=>d
 | .or,[]=>0
 | .not,l=>b6 d (w.getD (l.headD w.length) 0)
 | .and,[i]=>w.getD i 0
 | .or,[i]=>w.getD i 0
 | .and,i :: j :: _=>b5 d true (w.getD i 0) (w.getD j 0)
 | .or,i :: j :: _=>b5 d false (w.getD i 0) (w.getD j 0)
 | _,_=>0
theorem h5 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
 by_cases hi:i < w.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact .mem (inBank _ (List.getElem_mem _))
 · rw [List.getD_eq_default _ _ (by omega)]
   exact .zero
theorem cp (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d3 d w g):=by
 cases op:g.op
 all_goals try exact .existing .zero
 case and =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d3,op,h] using (Step.existing Read.full:Step d bank d)
  · simpa [d3,op,h] using Step.existing (h5 d inBank i)
  · simpa [d3,op,h] using Step.binary true (h5 d inBank i) (h5 d inBank j)
 case or =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d3,op,h] using (Step.existing Read.zero:Step d bank 0)
  · simpa [d3,op,h] using Step.existing (h5 d inBank i)
  · simpa [d3,op,h] using Step.binary false (h5 d inBank i) (h5 d inBank j)
 case not =>
  simpa [d3,op] using Step.unary (h5 d inBank (g.inputs.headD w.length))
 all_goals simpa [d3,op] using (Step.existing Read.zero:Step d bank 0)
def l6 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d3 d l g]) w
theorem w9 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f2 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f2 d raw (p+gs.length) finished/\(∀ x∈l6 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d3 d w g;have step:f2 d raw (p+1) (out :: bank) := .step prev (cp d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept;refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
theorem p5 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
 cases w <;> simp
theorem dv (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d3 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d3,op,h,GateOp.eval,hi]
   · simp [d3,op,h,GateOp.eval,p5]
   · simp [d3,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p5]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d3,op,h,GateOp.eval]
   · simp [d3,op,h,GateOp.eval,p5]
   · simp [d3,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p5]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d3,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d3,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p5]
theorem bz (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l6 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l6 d gs (w++[d3 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dv _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem y9 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q5:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g4 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q5 i) (b4:∀ i,C.eval (q5 i)=out.testBit i.val) (masked:g4 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w9 d raw C.gates f2.raw (fun _ h=>h)
 let root:=(l6 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=bz d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l6 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p5]
    rw [bits] at output;exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g4 d root:=by
     by_cases rvalid:C.output < (l6 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g4,zero]
    have both (a:Nat) (m:g4 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l6 d C.gates raw).length
  · apply supplies
    dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
  · have zero:root=0:=List.getD_eq_default _ _ (by omega)
    exact (nontrivial.1 (target_eq.symm.trans zero)).elim
 have active:∀ x∈({out}:Finset Nat),x∈bank:=by
  intro x hx;rw [Finset.mem_singleton.mp hx,← target_eq];exact root_member
 have nc:∀ x∈({out}:Finset Nat),c6 d x:=by
  intro x hx;exact (Finset.mem_singleton.mp hx).symm▸nontrivial
 obtain ⟨p,S,cost,atRoot,run⟩:=arrived.reduce rawValid active nc Run.done
 exact ⟨p,S,by simpa [Circuit.size] using cost,atRoot,run⟩
end b0
namespace g6.f3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f5 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j5 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f5 d out src i x/\f5 d out src j x /\
  f5 d out src i y/\f5 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def l9 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:l9 R S k) (a:Nat):l9 R (insert a S) (k+1):=by
 obtain ⟨c,lt,diff⟩:=h
 refine ⟨fun i=>if i=a then k else c i,?_,?_⟩
 · intro t ht
   by_cases e:t=a
   · simp [e]
   · have mem:=(Finset.mem_insert.mp ht).resolve_left e
     simpa [e] using Nat.lt_succ_of_lt (lt t mem)
 · intro i hi j hj hrel
   by_cases x:i=a <;> by_cases y:j=a
   · subst i; subst j; exact (ir a hrel).elim
   · have mem:=(Finset.mem_insert.mp hj).resolve_left y
     simpa [x,y] using Nat.ne_of_gt (lt j mem)
   · have mem:=(Finset.mem_insert.mp hi).resolve_left x
     simpa [x,y] using Nat.ne_of_lt (lt i mem)
   · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
      j ((Finset.mem_insert.mp hj).resolve_left y) hrel
theorem m0 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:l9 Q B k):l9 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
theorem jy {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem d8 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v4 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r8 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t4 (a:Nat) (tail:Finset Nat):=insert a tail
def x4 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q3,Finset.mem_insert,j4,or_assoc]
theorem j7 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j4]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f5 d out S i p->f5 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f5 d out S i p->f5 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l4 (d a i:Nat):=if i=a then b6 d a else i
theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f5 d out (t4 a tail) i row):f5 d out (x4 d a keep tail) (l4 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l4,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d8 dr,d8 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l4,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:l9 (j5 d out (x4 d a keep tail)) (x4 d a keep tail) k):l9 (j5 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t4 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l4 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l4,hit,x4]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l4,hit,it])
 · intro i hi j hj edge
   apply r4 (K:=K) (l4 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l4,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l4,d8 sp.1,d8 sq.1] using diff
     · simpa [l4,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j4,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f5 d out (g9 a b tail) i row):f5 d out (q3 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q3 d a b c ka kb tail,z≠h6 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h7.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h6,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [g9]) ai
      have eb:=same b (by simp [g9]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h6,inside])
  · subst z
    apply same b (by simp [g9])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [g9])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jy c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [g9]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h6,d1 c dr,d1 c dq,←eb] using change
   have fact:=v4 c _ _ _ g
   exact ⟨by simpa [h6,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [g9]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h6,d1 c dr,d1 c dq,←ea] using change
     have fact:=r8 c _ _ _ g
     exact ⟨by simpa [h6,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h6,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:l9 (j5 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):l9 (j5 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
 let K:=r7 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈g9 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [g9,eb]
  · simp [g9,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f5 d out (g9 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (h6 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h6,inside,q3]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h7.mpr (by simp [h6,inside,ti])
 · intro i hi j hj edge
   apply r4 (K:=K) (h6 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h6,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
inductive l3 (d out:Nat):Nat->Finset Nat->Prop
 | done:l3 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l3 d out b (insert (b6 d a) (b3 tail keep a))) :
  l3 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l3 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l3 d out (n+1) (insert a (insert b tail))
theorem l3.oldRun {d out n S} (h:l3 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem l3.color {d out b S} (h:l3 d out b S):∃ k,l9 (j5 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e;have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x5 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t4,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [t4,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v8 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [g9,r7,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore b
      simpa [g9,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) (h8 (n4 _ _ _) hcore b) a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g6.f3
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g6.f3
inductive j0 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j0 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j0 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j0 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j0 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j0 d out (s+1) u (insert a (insert b tail))
theorem j0.binRun {d out b u:Nat} {S:Finset Nat} (r:j0 d out b u S):l3 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jk {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j0 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,n8,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,n8,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gp {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x;simp only [List.mem_toFinset]
 refine ⟨sub x,fun xraw => ?_⟩
 by_contra missing
 obtain ⟨i,j,dom,diff,other⟩:=essential x xraw
 exact diff (r.agree i j dom (fun w hw=>other w (sub w hw) (fun eq=>missing (eq▸hw))))
def b2:List Nat->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>Nat.blt a b&&b2 (b :: rest)
theorem y3 {a b:Nat} (h:Nat.blt a b=true):a < b:=Nat.le_of_ble_eq_true h
theorem kg {a b:Nat} (h:Nat.ble a b=true):a<=b:=Nat.le_of_ble_eq_true h
theorem v1 {l:List Nat} (h:(!l.isEmpty)=true):l≠[]:=by
 cases l <;> simp at h ⊢
theorem d4 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h;have hab:a < b:=y3 h.1;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact hab
  | inr mem=>exact Nat.lt_trans hab (ih h.2 x mem)
theorem d0 {l:List Nat} (h:b2 l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a rest ih =>
  cases rest with
  | nil=>exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
  | cons b tail =>
   have hlt:=d4 h;simp only [b2,Bool.and_eq_true] at h
   exact List.nodup_cons.mpr ⟨fun mem=>Nat.lt_irrefl a (hlt a mem),ih h.2⟩
theorem f0 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
 cases l with
 | nil=>rfl
 | cons b rest=>simp only [b2,Bool.and_eq_true] at h; exact h.2
theorem d7 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
 cases l with
 | nil=>rfl
 | cons b rest =>
  have hab:a < b:=hlt b (List.mem_cons_self ..);have hblt:Nat.blt a b=true:=Nat.ble_eq_true_of_le hab;simp [b2,hblt,hl]
def c8:List Nat->Nat->List Nat
 | [],_=>[]
 | w :: ws,m=>match Nat.beq m 0 with | true=>[] | false=>match Nat.beq (Nat.land m 1) 1 with | true=>w :: c8 ws (Nat.shiftRight m 1) | false=>c8 ws (Nat.shiftRight m 1)
theorem g8 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
 induction ws generalizing m with
 | nil=>intro x hx; cases hx
 | cons w ws ih =>
  intro x hx;simp only [c8] at hx
  split at hx
  · cases hx
  · split at hx
    · cases List.mem_cons.mp hx with
      | inl h=>subst h; exact List.mem_cons_self ..
      | inr h=>exact List.mem_cons_of_mem w (ih x h)
    · exact List.mem_cons_of_mem w (ih x hx)
theorem g2 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
 induction ws generalizing m with
 | nil=>rfl
 | cons w ws ih =>
  simp only [c8]
  split
  · rfl
  · split
    · apply d7
      · intro x hx; exact d4 h x (g8 x hx)
      · exact ih (f0 h)
    · exact ih (f0 h)
def full:Nat:=18446744073709551615
def b4:Nat:=18085311443111553536
def h4:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q5 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jt {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q5 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j0 full b4 b u h4.toFinset:=by
 have rawValid:∀ x∈h4,g4 full x:=by unfold g4; decide
 have rawBits:∀ i:Fin 64,h4.map (·.testBit i.val)=q5 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y9 fan dom rawValid rawBits rep (by unfold g4; decide) (by unfold c6; decide)
 have ess:∀ x∈h4,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h4,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h4.toFinset:=gp run sub (fun x hx=>by
  obtain ⟨i,j,ne,other⟩:=ess x hx
  exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
 obtain ⟨b,u,c,r⟩:=jk run
 exact ⟨b,u,by omega,equal▸r⟩
end c3
namespace c3
open b0
def f1 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f1 w t
theorem cn {w x:Nat} (l:List Nat):x∈f1 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f1]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f1,le]
  · simp [f1,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f1 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w8 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cn,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
theorem jb {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x;rw [List.mem_toFinset,w8,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
theorem hy {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x;rw [List.mem_toFinset,w8,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
theorem hh (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
theorem fm (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d5 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fx {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d5 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d5,h,nc.1,nc.2]
def g0:=[false,true]
def m1 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m1 w t
theorem cd (w:Nat) (l:List Nat):m1 w l=f1 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m1,f1]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb;simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m3 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m3 a b ka kb vs
  | false=>m3 a b ka kb vs
theorem ck (a b:Nat) (ka kb:Bool) (l:List Nat):m3 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m3,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gj (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m1 w (m3 a b ka kb l)
theorem dd (l:List Nat) (w a b:Nat) (ka kb:Bool):gj l w a b ka kb=c9 l w a b ka kb:=by
 simp [gj,c9,cd,ck]
def n9 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>n9 z vs
theorem cj (z:Nat) (l:List Nat):n9 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [n9,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l1 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !n9 z l
theorem m4 (d:Nat) (l:List Nat) (z:Nat):l1 d l z=d5 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l1,d5,h0,hd,cj]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bv {z x:Nat} {l:List Nat} (h:x∈f1 z l):x=z\/x∈l:=by
 induction l with
 | nil=>simp [f1] at h; exact Or.inl h
 | cons a t ih =>
  simp only [f1] at h
  split at h
  · cases List.mem_cons.mp h with
    | inl e=>exact Or.inl e
    | inr m=>exact Or.inr m
  · cases List.mem_cons.mp h with
    | inl e=>exact Or.inr (e▸List.mem_cons_self ..)
    | inr m =>
     cases ih m with
     | inl e=>exact Or.inl e
     | inr mt=>exact Or.inr (List.mem_cons_of_mem _ mt)
theorem r5 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f1 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f1]
  split
  · rename_i hle
    have hne:z≠a:=fun e=>hni (e▸List.mem_cons_self ..)
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne;apply d7 _ hl;intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d4 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply d7 _ (ih (f0 hl) ht_ni);intro x hx
    cases bv hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem y0 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply d7 _ (ih (f0 hl))
    intro x hx;exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f0 hl)
theorem z9 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r5 (y0 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m6 {d z:Nat} {l:List Nat} (h:d5 d l z=true):z∉l:=by
 simp only [d5,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bf (b:Bool):b∈g0:=by cases b <;> decide
def p3 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d5 d l z then g0.map (fun k=>c9 l z a a k k) else []
def l0 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d5 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem jz {d l a} (ha:a∈l) (k:Bool) (pass:d5 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p3 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bf k,rfl⟩
theorem fw {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d5 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bf op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bf ka,List.mem_map.mpr ⟨kb,bf kb,rfl⟩⟩
theorem kh {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d5 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fw (d:=d) hb ha lt op kb ka (by simpa only [fm d a b] using pass)
   rwa [fm d a b,hh] at h
 · exact fw ha hb lt op ka kb pass
theorem jd {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j0 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p3 d l,j0 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l0 d l,j0 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fx nc (repr▸fresh);exact Or.inr (Or.inl ⟨_,rfl,_,jz ha k pass,(jb repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fx nc (repr▸fresh);exact Or.inr (Or.inr ⟨_,rfl,_,kh ha hb ne op ka kb pass,(hy repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def c2 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\j0 d out b u s.words.toFinset
def y1 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n5 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p3 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l0 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem dz {d out:Nat} {s:State} (fits:c2 d out s):y1 out s=true\/∃ t∈n5 d s,c2 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jd run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
 · left
   have has:out∈s.words:=by rw [← List.mem_toFinset,term.2.2]; simp
   have all (x:Nat) (hx:x∈s.words):(x==out)=true:=by
    rw [← List.mem_toFinset,term.2.2] at hx;exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
   exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
 · right
   have nz:s.inv≠0:=by omega
   let z:State:=⟨t,s.bin,s.inv-1⟩;refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change u'<=s.inv-1
     omega
 · right
   have nz:s.bin≠0:=by omega
   let z:State:=⟨t,s.bin-1,s.inv⟩;refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change b'<=s.bin-1
     omega
end c3
namespace b7
open b0
def fy (s:Finset Nat) (r q:Nat):Prop :=
 ∀ w∈s,w.testBit r=true->w.testBit q=true
def w2 (d out:Nat) (s:Finset Nat) (nots:Nat):Prop :=
 ∃ h:Nat->Nat,(∀ r,h r < 2^nots) /\
  ∀ r q,d.testBit r=true->d.testBit q=true->fy s r q →
   h r<=h q/\(h r=h q->out.testBit r=true->out.testBit q=true)
theorem gr (d out:Nat):w2 d out {out} 0:=by
 refine ⟨fun _=>0,by simp,?_⟩
 intro r q dr dq sub
 exact ⟨le_rfl,fun _=>sub out (Finset.mem_singleton_self _)⟩
theorem gg {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fk {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w2 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w2 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev;refine ⟨h,rng,?_⟩;intro r q dr dq sub;apply prior r q dr dq;intro w hw
 rcases Finset.mem_insert.mp hw with rfl | mem
 · have A:=sub a (Finset.mem_insert_self _ _)
   have B:=sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
   cases op <;> simp [b5,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
 · rcases gg.mp mem with mem | ⟨_,rfl⟩
   · rcases gg.mp mem with base | ⟨_,rfl⟩
     · exact sub w (by simp [base])
     · exact sub _ (by simp)
   · exact sub _ (by simp)
theorem gf {d out a k:Nat} {ss:Finset Nat} {keep:Bool} (prev:w2 d out (insert (b6 d a) (b3 ss keep a)) k):w2 d out (insert a ss) (k+1):=by
 obtain ⟨h,rng,prior⟩:=prev
 let f (r:Nat):=(if a.testBit r then 2^k else 0)+h r
 refine ⟨f,?_,?_⟩
 · intro r
   have hr:=rng r;simp only [f,pow_succ]; split <;> omega
 · intro r q dr dq sub
   have mono:=sub a (Finset.mem_insert_self _ _)
   by_cases same:a.testBit r=a.testBit q
   · have c9:fy (insert (b6 d a) (b3 ss keep a)) r q:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | mem
      · simp [b6,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
      · rcases gg.mp mem with h | ⟨_,rfl⟩
        · exact sub w (by simp [h])
        · exact mono
     obtain ⟨le,stable⟩:=prior r q dr dq c9;simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r;simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
     exact ⟨by omega,fun eq=>False.elim (by omega)⟩
def d2 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>(if out.testBit r && !out.testBit q then 1 else 0)+d2 out q rest
def k7 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fy s r q/\k7 d s q rest
theorem w6 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k7 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k7]
theorem z6 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w2 d out s k) (chain:k7 d s r xs):d2 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d2 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d2] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain;have sum:=ih tail;obtain ⟨le,eq⟩:=stable r q dr (w6 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d2,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true];omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d2,zero,Bool.false_eq_true,if_false,zero_add];omega
end b7
namespace b7
def z2 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x3 (w r:Nat):z2 w r=w.testBit r:=by
 simp [z2,Nat.testBit]; rfl
def j1 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match z2 out r && !z2 out q with | true=>1 | false=>0) (j1 out q rest)
theorem s6 (out r:Nat) (xs:List Nat):j1 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j1,d2,x3,ih]
  cases out.testBit r && !out.testBit q <;> rfl
def bd:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!z2 w r||z2 w q)&&bd ws r q
def x2 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>z2 d r
 | q :: xs=>z2 d r&&bd ws r q&&x2 d ws q xs
def v0:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!w.testBit r||w.testBit q)&&v0 ws r q
theorem gb {ws:List Nat} {r q:Nat} (ok:v0 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [v0,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok;intro w hw hr
  cases List.mem_cons.mp hw with
  | inl eq =>
   subst eq
   cases ok.1 with
   | inl h=>rw [h] at hr; cases hr
   | inr h=>exact h
  | inr mem=>exact ih ok.2 w mem hr
def v5 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>d.testBit r
 | q :: xs=>d.testBit r&&v0 ws r q&&v5 d ws q xs
theorem dl {ws:List Nat} {r q:Nat} (ok:v0 ws r q=true):fy ws.toFinset r q:=by
 intro w hw hr;exact gb ok w (List.mem_toFinset.mp hw) hr
theorem gc (ws:List Nat) (r q:Nat):bd ws r q=v0 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bd,v0,x3,ih]
theorem gk (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x2 d ws r xs=v5 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x2,v5,x3]
 | cons q xs ih=>simp only [x2,v5,x3,gc,ih]
theorem ff {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v5 d ws r xs=true):k7 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v5,Bool.and_eq_true_iff] at ok;exact ⟨ok.1.1,dl ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t6 {d out b u:Nat} {s:Finset Nat} (run:j0 d out b u s):w2 d out s u:=by
 induction run with
 | done=>exact gr _ _
 | unary _ _ _ _ _ _ ih=>exact gf ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fk ih
theorem n0 {d out b u r:Nat} {ws xs:List Nat} (run:j0 d out b u ws.toFinset) (h:v5 d ws r xs=true):d2 out r xs < 2^u :=
 z6 (t6 run) (ff h)
end b7
namespace b7
def p1 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
theorem cl {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no;apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r1 {scope w:Nat} (ok:p1 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok;obtain ⟨r,hr⟩:=cl (bne_iff_ne.mp yes);rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no;apply (bne_iff_ne.mp ne);apply Nat.eq_of_testBit_eq;intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k1 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p1 shared a.1||p1 shared b.1
end b7
namespace b7
def m2 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
end b7
namespace b7.c4
open c3
def tile (s:Nat) (f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>2^s*tile s (fun x=>f (x+1)) n+f 0
theorem n7 (s:Nat) (f:Nat→Nat) (bounded:∀ k,f k < 2^s) (n a p:Nat) (hp:p<s):(tile s f n).testBit (s*a+p)=(decide (a<n)&&(f a).testBit p):=by
 induction n generalizing f a with
 | zero=>simp [tile]
 | succ n ih =>
  rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
  cases a with
  | zero=>simp [hp]
  | succ a =>
   have eq:s*(a+1)+p=s+(s*a+p):=by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
   have ge:¬ s+(s*a+p)<s:=by omega
   simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
   simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem dh (s:Nat) (f:Nat→Nat) (n w:Nat):tile s f n*w=tile s (fun x=>f x*w) n:=by
 induction n generalizing f with
 | zero=>simp [tile]
 | succ n ih =>
  simp only [tile,Nat.add_mul,Nat.mul_assoc];rw [ih]
def jv (s:Nat):=tile s (fun _=>1) 64
def clip (w:Nat):=w&&&full
def w4:Nat :=
 let a:=1|||(1<<<66)
 let b:=a|||(a<<<132)
 let c:=b|||(b<<<264)
 let d:=c|||(c<<<528)
 let e:=d|||(d<<<1056)
 e|||(e<<<2112)
def q7:Nat :=
 let a:=1|||(1<<<65)
 let b:=a|||(a<<<130)
 let c:=b|||(b<<<260)
 let d:=c|||(c<<<520)
 let e:=d|||(d<<<1040)
 e|||(e<<<2080)
theorem bk:w4=jv 66:=by decide +kernel
theorem z8:q7=jv 65:=by decide +kernel
def rows (w:Nat):=w4*clip w
def ch (w:Nat):=(q7*clip w)&&&w4
def cols (w:Nat):=ch w*full
theorem s2 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
theorem fb (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fp (w:Nat):ch w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq;intro j;let q:=j/66;let p:=j % 66
 have hp:p<66:=Nat.mod_lt _ (by decide)
 have pos:66*q+p=j:=by dsimp [q,p];omega
 simp only [ch,z8,bk,jv,dh,Nat.one_mul,Nat.testBit_and]
 rw [←pos,n7 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n7 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n7 65 (fun _=>clip w) (by intro; exact lt_trans (s2 w) (by decide)) 64 q q (by omega)]
     cases h:(clip w).testBit q <;> simp [hq,h]
   · have one:(1:Nat).testBit p=false:=Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
     cases h:(clip w).testBit q <;> simp [hq,h,one]
 · simp [hq]
theorem dk (w:Nat):rows w=tile 66 (fun _=>clip w) 64:=by simp [rows,bk,jv,dh]
theorem gn (w:Nat):cols w=tile 66 (fun q=> if (clip w).testBit q then full else 0) 64:=by
 rw [cols,fp,dh];congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def b9:Nat:=rows b4&&&cols (full^^^b4)
theorem z5:b9=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m2 mono (rows w) (cols w)|||bad mono ws
def kd (mono:Bool) (ws:List Nat):Bool:=(b9&&&bad mono ws) != b9
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dk,n7 66 (fun _=>clip w) (by intro;exact lt_trans (s2 _) (by decide)) 64 q p hp]
 simp [hq]
theorem kn (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gn,n7 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),fb _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kd mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(b9&&&bad mono ws).testBit j≠b9.testBit j:=by
  by_contra! no;exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:b9.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:b9.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66;let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1;rw [←eq,z5,Nat.testBit_and,Bool.and_eq_true_iff] at hit;have raw:=hit.1
 rw [dk,n7 66 _ (by intro; exact lt_trans (s2 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s2 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2;rw [kn _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [fb _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw;have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m2 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dm:=clear h.2 hw;rw [←eq] at dm
 cases mono <;> simp only [m2,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,kn _ _ _ hq hp,fb _ _ hp] at dm ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem gy {s:State} (ok:kd (s.inv==0) s.words=true):¬ c2 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u;obtain ⟨rank,bound,stable⟩:=t6 run
   have le:fy s.words.toFinset p q:=by
    intro w hw wp;have f:=agree w (List.mem_toFinset.mp hw);simpa [h,wp] using f
   have eq:rank p=rank q:=by have bp:=bound p; have bq:=bound q; simp at bp bq; omega
   have cq:=(stable p q dp dq le).2 eq op
   simp_all
 · obtain ⟨_,path⟩:=run.binRun.oldRun
   have eo:=path.agree p q (dp.trans dq.symm) (by
    intro w hw;have f:=agree w (List.mem_toFinset.mp hw)
    cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all)
   simp_all
end b7.c4
namespace b7.c4
open c3 g6.f3
def p9 (stride:Nat):Nat->Nat->Nat
 | 0,x=>x
 | n+1,x =>
  let a:=p9 stride n x
  a|||(a>>>(stride*2^n))
theorem y2 {stride n x j:Nat} (hit:(p9 stride n x).testBit j=true):∃ q < 2^n,x.testBit (stride*q+j)=true:=by
 induction n generalizing j with
 | zero=>exact ⟨0,by decide,by simpa [p9] using hit⟩
 | succ n ih =>
  simp only [p9,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with h|h
  · obtain ⟨q,hq,yes⟩:=ih h
    exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
  · obtain ⟨q,hq,yes⟩:=ih h
    refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def c5:Nat:=rows full&&&(rows b4^^^cols b4)
theorem bt:c5=(rows full&&&(rows b4^^^cols b4)):=rfl
def c7:List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,rows w^^^cols w) :: c7 ws
theorem y8 (ws:List Nat):c7 ws=ws.map (fun w=>(w,rows w^^^cols w)):=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [c7,ih]
def d6 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d6 i ps else p.2|||d6 i ps
def d9 (ds:List (Nat×Nat)) (i:Nat) :=
 p9 66 6 (c5^^^(c5&&&d6 i ds))&&&full
theorem jg {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d6 i ds).testBit p=true:=by
 induction ds with
 | nil=>cases mem
 | cons cur tail ih =>
  cases List.mem_cons.mp mem with
  | inl eq =>
   subst eq;have hne:(w==i)=false:=beq_false_of_ne ne;simp [d6,hne,Nat.testBit_or,h]
  | inr later =>
   simp only [d6]
   split
   · exact ih later
   · simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem q4 {w r:Nat} {ws:List Nat} (hit:(d9 (c7 ws) w).testBit r=true):f5 full b4 ws.toFinset w r:=by
 simp only [d9,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y2 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dk,n7 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gn,n7 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d6 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d6 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1;simp only [bt,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair;refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y8]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jg inside ne d;rw [good.2] at falseBit
   contradiction
theorem p6 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k1 (i,d9 (c7 ws) i) (j,d9 (c7 ws) j)=true):j5 full b4 ws.toFinset i j:=by
 let shared:=d9 (c7 ws) i&&&d9 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f5 full b4 ws.toFinset i r/\f5 full b4 ws.toFinset j r:=by
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
  exact ⟨q4 x,q4 y⟩
 change p1 shared i||p1 shared j=true at pass
 rcases Bool.or_eq_true_iff.mp pass with l | h
 · obtain ⟨r,q,hr,hq,diff⟩:=r1 l
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
 · obtain ⟨r,q,hr,hq,diff⟩:=r1 h
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def h3 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,d9 ds w) :: h3 ds ws
def q8x (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k1 a b&&q8x a bs
def q2:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q8x a rest&&q2 rest
theorem t9 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:q8x a bs=true):∀ b∈bs,k1 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [q8x,Bool.and_eq_true] at h;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
theorem w7 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,d9 ds w)∈h3 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cz {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q2 (h3 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k1 (i,d9 ds i) (j,d9 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h3,q2,Bool.and_eq_true] at hp;have hlt:=d4 hord;intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact t9 hp.1 _ (w7 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f0 hord) hp.2 i mi j mj hij
def g7 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q2 (h3 (c7 ws) vs)
theorem m9 {s:State} {mask:Nat} (pass:g7 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [g7,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g2 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;have covered:=cz nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p6 (Nat.ne_of_lt lt) (covered i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have n8:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8;rw [List.toFinset_card_of_nodup nd] at fit;omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def s1 (b u:Nat):State:=⟨h4,b,u⟩
end b7
namespace g6.f3
def y5 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f5 d out S w r/\f5 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z4
open b0
def q9 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q9 R P S k) (a:Nat):q9 R P (insert a S) (k+1):=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 refine ⟨fun i=>if i=a then k else c i,?_,?_,?_,by omega⟩
 · intro t ht
   by_cases e:t=a
   · simp [e]
   · have mem:=(Finset.mem_insert.mp ht).resolve_left e
     simpa [e] using Nat.lt_succ_of_lt (lt t mem)
 · intro i hi j hj hrel
   by_cases x:i=a <;> by_cases y:j=a
   · subst i; subst j; exact (ir a hrel).elim
   · have mem:=(Finset.mem_insert.mp hj).resolve_left y
     simpa [x,y] using Nat.ne_of_gt (lt j mem)
   · have mem:=(Finset.mem_insert.mp hi).resolve_left x
     simpa [x,y] using Nat.ne_of_lt (lt i mem)
   · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
      j ((Finset.mem_insert.mp hj).resolve_left y) hrel
 · intro i hi mark
   by_cases eq:i=a
   · simpa [eq] using nonzero
   · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
theorem m0 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q9 Q V B k):q9 R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
theorem jy {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem d8 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v4 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r8 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t4 (a:Nat) (tail:Finset Nat):=insert a tail
def x4 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q3,Finset.mem_insert,j4,or_assoc]
theorem j7 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j4]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f5 d out S i p->f5 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f5 d out S i p->f5 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l4 (d a i:Nat):=if i=a then b6 d a else i
theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f5 d out (t4 a tail) i row):f5 d out (x4 d a keep tail) (l4 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l4,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d8 dr,d8 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l4,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:q9 (j5 d out (x4 d a keep tail)) (y5 d out (x4 d a keep tail)) (x4 d a keep tail) k):q9 (j5 d out (t4 a tail)) (y5 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t4 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l4 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l4,hit,x4]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l4,hit,it])
 · intro i hi j hj edge
   apply r4 (K:=K) (l4 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l4,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l4,d8 sp.1,d8 sq.1] using diff
     · simpa [l4,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n3 an (gone i hi) sp,n3 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l4,d8 sp.1,d8 sq.1] using diff
   · simpa [l4,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j4,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f5 d out (g9 a b tail) i row):f5 d out (q3 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q3 d a b c ka kb tail,z≠h6 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h7.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h6,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [g9]) ai
      have eb:=same b (by simp [g9]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h6,inside])
  · subst z
    apply same b (by simp [g9])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [g9])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jy c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [g9]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h6,d1 c dr,d1 c dq,←eb] using change
   have fact:=v4 c _ _ _ g
   exact ⟨by simpa [h6,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [g9]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h6,d1 c dr,d1 c dq,←ea] using change
     have fact:=r8 c _ _ _ g
     exact ⟨by simpa [h6,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h6,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:q9 (j5 d out (q3 d a b c ka kb tail)) (y5 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):q9 (j5 d out (g9 a b tail)) (y5 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
 let K:=r7 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈g9 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [g9,eb]
  · simp [g9,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f5 d out (g9 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (h6 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h6,inside,q3]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h7.mpr (by simp [h6,inside,ti])
 · intro i hi j hj edge
   apply r4 (K:=K) (h6 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h6,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp;have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem dm {d out b S} (h:l3 d out b S):∃ k,q9 (j5 d out S) (y5 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi;obtain ⟨r,q,_,_,same,different⟩:=mark;exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x5 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t4,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [t4,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v8 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [g9,r7,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore b
      simpa [g9,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) (h8 (n4 _ _ _) hcore b) a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z4
theorem l3.markedColor {d out b S} (run:l3 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j5 d out S i j->c i≠c j)/\(∀ i∈S,y5 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z4.dm run;exact ⟨m,c,fit,apart,pos,cost⟩
end g6.f3
namespace b7.c4
open c3 g6.f3
def j2 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y6 {m i:Nat} {pos:Bool} (high:(j2 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j2,Nat.testBit_and,Nat.testBit_xor]
def q0 (w m:Nat) :=
 p1 (j2 m true) w||p1 (j2 m false) w
theorem bc {ws:List Nat} {w:Nat} (hit:q0 w (d9 (c7 ws) w)=true):∃ r q,f5 full b4 ws.toFinset w r/\f5 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p1 (j2 (d9 (c7 ws) w) p) w=true) :
  ∃ r q,f5 full b4 ws.toFinset w r/\f5 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r1 pass;have a:=y6 hr;have b:=y6 hq;exact ⟨r,q,q4 a.1,q4 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g3:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q0 a.1 a.2&&q8x a rest&&g3 rest
theorem t3 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g3 (h3 ds vs)=true):(∀ i∈vs,q0 i (d9 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,d9 ds i) (j,d9 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h3,g3,Bool.and_eq_true] at hp;have hlt:=d4 hord;have hsub:=ih (f0 hord) hp.2;refine ⟨?_,?_⟩
  · intro i hi
    cases List.mem_cons.mp hi with
    | inl ei=>subst ei; exact hp.1.1
    | inr mi=>exact hsub.1 i mi
  · intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
     subst ei
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; omega
     | inr mj=>exact t9 hp.1.2 _ (w7 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def j9 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g3 (h3 (c7 ws) vs)
theorem t1 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j5 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f5 full b4 s.words.toFinset i r/\f5 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:j9 s.words mask s.bin=true):False:=by
 simp only [j9,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v1 neB;have nd:=d0 ndb;have nvb:b2 vs=true:=g2 ndb;have nv:=d0 nvb;have high:s.bin+1 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;obtain ⟨hboth,hcov⟩:=t3 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (bc (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p6 (Nat.ne_of_lt lt) (hcov i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property;have p:=used _ h;have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c v.val - 1=c w.val - 1 at eq;have hv:=List.mem_toFinset.mp v.property;have hw:=List.mem_toFinset.mp w.property;have pv:=used _ hv;have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have n8:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8;rw [List.toFinset_card_of_nodup nd] at fit;obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty;have positive:=small w (List.mem_toFinset.mpr (included _ hw));omega
theorem t0 {s:State} {mask:Nat} (pass:j9 s.words mask s.bin=true):¬c2 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor;exact t1 fit small apart pos total pass
def jw (w:Nat):Nat:=Nat.mul w4 (Nat.land w full)
def jx (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q7 (Nat.land w full)) w4) full
theorem kj (w:Nat):jw w=rows w:=rfl
theorem km (w:Nat):jx w=cols w:=rfl
def s0 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
theorem bg (scope w:Nat):s0 scope w=p1 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl;have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl;simp only [s0,p1]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r2 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 s0 shared a.1||s0 shared b.1
theorem bj (a b:Nat×Nat):r2 a b=k1 a b:=by
 simp only [r2,k1,bg]; rfl
def p4 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
theorem x6 (m:Nat) (pos:Bool):p4 m pos=j2 m pos:=by
 cases pos <;> rfl
def v6 (w m:Nat):Bool :=
 s0 (p4 m true) w||s0 (p4 m false) w
theorem cx (w m:Nat):v6 w m=q0 w m:=by
 simp only [v6,q0,bg,x6]
def r9 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r2 a b&&r9 a bs
theorem z3 (a:Nat×Nat) (bs:List (Nat×Nat)):r9 a bs=q8x a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [r9,q8x,bj,ih]
def s4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r9 a rest&&s4 rest
theorem fg (xs:List (Nat×Nat)):s4 xs=q2 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s4,q2,z3,ih]
def k0:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v6 a.1 a.2&&r9 a rest&&k0 rest
theorem w1 (xs:List (Nat×Nat)):k0 xs=g3 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k0,g3,cx,z3,ih]
def v3 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66);let b:=Nat.lor a (Nat.shiftRight a 132);let c:=Nat.lor b (Nat.shiftRight b 264);let d:=Nat.lor c (Nat.shiftRight c 528);let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
theorem cw (x:Nat):v3 x=p9 66 6 x:=rfl
theorem cb (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
theorem p7 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
theorem t7 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p7,cb a b,p7]
def m7:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m7 ps
theorem m5 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d6 i ds=m7 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d6,m7,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g5 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem cg (ws:List Nat):g5 (c7 ws):=by
 induction ws with
 | nil=>intro p hp; cases hp
 | cons w ws ih =>
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e=>subst e; rfl
  | inr m=>exact ih p m
def bh (w:Nat):List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: ps=>match Nat.blt p.1 w with | true=>bh w ps | false=>p :: ps
theorem dj (w:Nat) {ps:List (Nat×Nat)} (h:g5 ps):g5 (bh w ps):=by
 induction ps with
 | nil=>exact h
 | cons p ps ih =>
  simp only [bh]
  split
  · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
  · exact h
def b8:List (Nat×Nat)->List Nat->Nat->Nat×List (Nat×Nat)
 | _,[],_=>(0,[])
 | pds,w :: ws,m =>
  match bh w pds with
  | (pw,pd) :: ps =>
   match Nat.beq pw w with
   | true =>
    let r:=b8 ps ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,pd) :: r.2) | false=>(Nat.lor r.1 pd,r.2)
   | false =>
    let d:=Nat.xor (rows w) (cols w);let r:=b8 ((pw,pd) :: ps) ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
  | [] =>
   let d:=Nat.xor (rows w) (cols w);let r:=b8 [] ws (Nat.shiftRight m 1)
   match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
theorem s7 {pds:List (Nat×Nat)} (hp:g5 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g5 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
 let d:=rows w^^^cols w
 match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2):=by
 have hsv:=dj w hp
 cases hsk:bh w pds with
 | nil=>exact ⟨[],(fun _ h=>nomatch h),by simp [b8,hsk]⟩
 | cons p ps =>
  rcases p with ⟨pw,pd⟩
  cases heq:Nat.beq pw w with
  | true =>
   have hpw:pw=w:=Nat.eq_of_beq_eq_true heq
   have hpd:pd=rows w^^^cols w:=by
    rw [← hpw]; exact hsv (pw,pd) (hsk▸List.mem_cons_self ..)
   exact ⟨ps,(fun q hq=>hsv q (hsk▸List.mem_cons_of_mem _ hq)),by simp [b8,hsk,heq,hpd]⟩
  | false =>
   exact ⟨(pw,pd) :: ps,(hsk▸hsv),by simp [b8,hsk,heq]⟩
theorem bw (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
theorem m8 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g5 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m7 r.2=m7 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d6 i r.2=d6 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m7,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s7 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m7 r.2=m7 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d6 i r.2=d6 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m7,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t7,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i;simp only [d6,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y8] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m5 hni_r,m5 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d6,hbf,Bool.false_eq_true,ite_false];rw [t7,ih_ex i mi]
  | false =>
   simp only [c7,m7]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bw ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m7 r'.2=d|||m7 (c7 ws)
     rw [cb r'.1 d,p7,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d6,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d6 i r'.2=d|||d6 i (c7 ws)
     rw [cb r'.1 d,p7,ih_ex i mi]
def k6 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k6 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v3 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t5 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d6 p.1 ins=d6 p.1 ds),(k6 c5 out ins).1=m7 ins/\(k6 c5 out ins).2=h3 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d6 q.1 rest=d6 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d6,hbf,Bool.false_eq_true,ite_false] at h1;rw [p7,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m7 rest=d6 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d6,beq_self_eq_true,ite_true] at h0;rw [← m5 hni_r,h0]
  simp only [k6,m7,h3,List.map_cons]
  change (d|||(k6 c5 (out|||d) rest).1=d|||m7 rest) /\
   ((w,v3 (c5^^^(c5&&&(out|||(k6 c5 (out|||d) rest).1)))&&&full) :: (k6 c5 (out|||d) rest).2=(w,d9 ds w) :: h3 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cw];exact ⟨rfl,rfl⟩
def l7 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s4 (k6 pt out ins).2
def l8 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&k0 (k6 pt out ins).2
theorem x8 {pds:List (Nat×Nat)} (hp:g5 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=g7 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g2 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,g7,hnd,Bool.true_and,fg,hlen,hsens,hmap];rfl
theorem y4 {pds:List (Nat×Nat)} (hp:g5 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=j9 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g2 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,j9,hnd,Bool.and_true,w1]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem s8 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g5 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 m9 (x8 hp hnd mask s.bin▸pass)
theorem t2 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g5 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 t0 (y4 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gd {b u:Nat} (run:j0 full b4 b u h4.toFinset):9<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g7 (s1 8 u).words 47 (s1 8 u).bin=true:=by
    change c4.g7 h4 47 8=true;decide +kernel
   exact c4.m9 cert ⟨b,u,by change b<=8; omega,by rfl,run⟩
 · have bound:=n0 (r:=32) (xs:=[40,42,58]) run (by decide +kernel)
   have two:d2 b4 32 [40,42,58]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kf {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\9<=b/\2<=u/\j0 full b4 b u h4.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q5 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jt fan rep;obtain ⟨binMin,notMin⟩:=gd run;exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.df
open c3
open b0
def mask (mode:Bool) (w:Nat):=m2 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k9 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w5 (pred:Bool) (x:Nat):=if pred then x else 0
def n8 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dn {s:State} (pos:c2 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos;obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw;omega
theorem gq (mode:Bool) (ws:List Nat) (a b:Nat):(rest (bank mode ws) a b).map Prod.fst=ws.filter (fun w=>w != a&&w != b):=by
 induction ws with
 | nil=>simp [rest,bank]
 | cons w ws ih =>
  by_cases hit:w != a&&w != b
  · simpa [bank,rest,hit] using congrArg (List.cons w) ih
  · simpa [bank,rest,hit] using ih
theorem hn {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=n8 (rest (bank mode ws) a b).length a b ka kb:=by
 let tail:=ws.filter (fun v=>v != a&&v != b)
 let S:=tail.toFinset
 have lengthEq:(rest (bank mode ws) a b).length=tail.length:=by
  simpa [tail] using congrArg List.length (gq mode ws a b)
 rw [lengthEq];have seteq:(c9 ws z a b ka kb).toFinset =
  insert z (b0.b3 (b0.b3 S (kb&&a != b) b) (ka&&(a != b||kb)) a):=by
  ext i
  by_cases ea:i=a <;> by_cases eb:i=b <;> cases ka <;> cases kb <;>
   by_cases eq:a=b <;> simp_all [List.mem_toFinset,w8,b0.b3,S,tail]
 rw [seteq]
 have na:a∉S:=by simp [S,tail]
 have nb:b∉S:=by simp [S,tail]
 have nz:z∉S:=by simp [S,tail,fresh]
 have nza:z≠a:=by rintro rfl;exact fresh ha
 have nzb:z≠b:=by rintro rfl;exact fresh hb
 have card:S.card=tail.length:=List.toFinset_card_of_nodup (nd.filter _)
 by_cases eq:a=b
 · subst b
   cases ka <;> cases kb <;> simp_all [b0.b3,n8,Finset.card_insert_of_notMem]
 · have neB:(a != b)=true:=bne_iff_ne.mpr eq
   simp only [n8,neB]
   cases ka <;> cases kb <;> simp_all [b0.b3,Finset.card_insert_of_notMem] <;> omega
theorem gw {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(k9 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [k9,Nat.testBit_or,high]
  · simp only [k9,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k3 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w5 ka amask|||w5 kb bmask
theorem gx {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k3 (k9 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k3,Nat.testBit_or,Bool.or_eq_true]
 rcases (w8.mp mem) with hz | ⟨hw,sa,sb⟩
 · exact Or.inl (Or.inl (Or.inr (hz▸high)))
 · by_cases ea:v=a
   · have k:=sa.resolve_left (not_not.mpr ea)
     exact Or.inl (Or.inr (by simpa [w5,k,←ea] using high))
   by_cases eb:v=b
   · have k:=sb.resolve_left (not_not.mpr eb)
     exact Or.inr (by simpa [w5,k,←eb] using high)
   have hm:(v,mask mode v)∈rest (bank mode ws) a b:=by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
   exact Or.inl (Or.inl (Or.inl (gw hm high)))
theorem jr {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.b9&&&maskAll) != c4.b9):c4.kd mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr;intro bad;apply bne_iff_ne.mp cut;apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 by_cases yes:c4.b9.testBit j=true
 · have eq:=congrArg (fun n:Nat=>n.testBit j) bad
   simp only [Nat.testBit_and,yes,Bool.true_and] at eq;have locate {xs:List Nat} (ok:(c4.bad mode xs).testBit j=true) :
    ∃ v∈xs,(mask mode v).testBit j=true:=by
    induction xs with
    | nil=>simp [c4.bad] at ok
    | cons v vs ih =>
     rw [c4.bad,Nat.testBit_or,Bool.or_eq_true] at ok
     rcases ok with first|t
     · exact ⟨v,by simp,first⟩
     · obtain ⟨u,hu,ok⟩:=ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
   obtain ⟨v,hv,on⟩:=locate eq;simp [yes,cover v j hv on]
 · cases bx:c4.b9.testBit j <;> simp_all
def s3:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r3:List (Bool×Bool):=g0.map (fun k=>(k,k))
def r0 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1;let base:=k9 tail;let zm:=mask (inv==0) z;let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (n8 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.b9&&&k3 base zm a.2 b.2 k.1 k.2) != c4.b9 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem kl {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:c2 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈r0 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr;refine ⟨(ka,kb),mem,?_⟩;simp only [r0]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dn pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [hn (d0 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y3 large;omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.gy (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jr (fun _ _ m h=>gx m h) cut) pos
  next=>rfl
def n5 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d5 full s.words z then r0 s.words s.bin u ds a a z r3 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d5 full s.words z then r0 s.words (s.bin-1) s.inv ds a b z s3 else []) else [])
theorem t8 {ws:List Nat} {z:Nat} (h:d5 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cm {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem kc {s t:State} (member:t∈c3.n5 full s) (pos:c2 full b4 t):t∈n5 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cm _ ha,?_⟩
   by_cases al:d5 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h;exact kl (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (t8 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨(a,mask (s.inv==0) a),cm _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cm _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨op,hop,?_⟩
     by_cases al:d5 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact kl (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t8 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jm {s:State} (pos:c2 full b4 s):y1 b4 s=true\/∃ t∈n5 s,c2 full b4 t:=by
 rcases dz pos with done|⟨t,h,p⟩
 · exact Or.inl done
 · exact Or.inr ⟨t,kc h p,p⟩
def r6 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 match conj with | true=>Nat.land (Nat.land a b) d | false=>Nat.land (Nat.lor a b) d
theorem fn (d:Nat) (conj:Bool) (a b:Nat):r6 d conj a b=b5 d conj a b:=by
 cases conj <;> rfl
def p8 (d a:Nat):Nat:=Nat.xor d (Nat.land d a)
theorem dw (d a:Nat):p8 d a=b6 d a:=rfl
def x0 (mono:Bool) (pos neg:Nat):Nat :=
 match mono with | true=>Nat.xor pos (Nat.land pos neg) | false=>Nat.xor pos neg
theorem z7 (mono:Bool) (pos neg:Nat):x0 mono pos neg=m2 mono pos neg:=by
 cases mono <;> rfl
def jf (mode:Bool) (w:Nat):Nat:=x0 mode (c4.jw w) (c4.jx w)
theorem fl (mode:Bool) (w:Nat):jf mode w=mask mode w:=z7 mode _ _
def fv (mode:Bool):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,jf mode w) :: fv mode ws
theorem ft (mode:Bool) (ws:List Nat):fv mode ws=bank mode ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [fv,bank,fl,ih]
def k2 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k2 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k2 a b ps
   | false =>
    let (cnt,msk):=k2 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem bl (a b:Nat) (ds:List (Nat×Nat)):k2 a b ds=((rest ds a b).length,k9 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl;have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl;simp only [rest] at ih;simp only [k2,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,k9,List.foldr_cons];rw [ih];rfl
def br (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fj (pred:Bool) (x:Nat):br pred x=w5 pred x:=by cases pred <;> rfl
def jl (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem hf (n a b:Nat) (ka kb:Bool):jl n a b ka kb=n8 n a b ka kb:=rfl
def v2 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (br ka amask)) (br kb bmask)
theorem ct (base zmask amask bmask:Nat) (ka kb:Bool):v2 base zmask amask bmask ka kb=k3 base zmask amask bmask ka kb:=by
 simp only [v2,k3,fj]; rfl
def v7:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x7:List (Bool×Bool):=[(false,false),(true,true)]
theorem cy:v7=s3:=rfl
theorem dt:x7=r3:=rfl
def k4 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jl tlen a.1 b.1 k.1 k.2) with
  | true=>k4 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v2 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k4 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gj ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k4 st ws bin inv tlen base zm a b z nd ks
theorem dx (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k4 c4.b9 ws bin inv (rest ds a.1 b.1).length (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=r0 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k4,r0,List.filterMap_cons,hf,ct,dd] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (n8 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.b9&&&k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.b9) =
    !Nat.beq (Nat.land c4.b9 (k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9:=rfl
   cases h2:Nat.beq (Nat.land c4.b9 (k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true];exact ih
   | true =>
    simp only [h2,hne,Bool.not_true];exact congrArg _ ih
def x9 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k2 a.1 b.1 ds;let zm:=jf (Nat.beq inv 0) z
 k4 st ws bin inv tlen base zm a b z nd pairs
theorem dc (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):x9 c4.b9 ws bin inv ds a b z (b2 ws) pairs=r0 ws bin inv ds a b z pairs:=by
 simp only [x9,bl,fl];exact dx ws bin inv ds a b z pairs
theorem j6 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k4 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht;simp only [k4] at ht
  split at ht
  · exact ih t ht
  · split at ht
    · exact ih t ht
    · cases List.mem_cons.mp ht with
      | inl e=>subst e; simpa [dd] using z9 hord hz
      | inr m=>exact ih t m
def n1 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=p8 full a.1
  let cur:=match l1 full ws z with | true=>x9 st ws bin u ds a a z nd x7 | false=>[]
  cur++n1 st ws bin u nd ds rest
theorem dg (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n1 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l1 full ws (p8 full a.1) with
   | true=>x9 c4.b9 ws bin u ds a a (p8 full a.1) (b2 ws) x7
   | false=>[])++n1 c4.b9 ws bin u (b2 ws) ds rest =
   (if d5 full ws (b6 full a.1) then r0 ws bin u ds a a (b6 full a.1) r3 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else [])
  rw [dw,m4,dt,dc,ih]
  cases d5 full ws (b6 full a.1) <;> rfl
theorem s5 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n1 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n1,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l1 full ws (p8 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1;rw [m4] at hal;exact j6 hord (m6 hal) t h1
  | inr h2=>exact ih t h2
def n6 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n6 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r6 full false a.1 b.1
   let c0:=match l1 full ws z0 with | true=>x9 st ws b1 inv ds a b z0 nd v7 | false=>[]
   let z1:=r6 full true a.1 b.1
   let c1:=match l1 full ws z1 with | true=>x9 st ws b1 inv ds a b z1 nd v7 | false=>[]
   c0++c1++n6 st ws b1 inv nd ds a rest
theorem fs (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n6 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then r0 ws b1 inv ds a b z s3 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n6,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y3 hlt;dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fn,m4,cy,dc]
   cases d5 full ws (b5 full false a.1 b.1) <;> cases d5 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem w0 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n6 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n6] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l1 full ws (r6 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m4] at hal;exact j6 hord (m6 hal) t h0
   · cases hal:l1 full ws (r6 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m4] at hal;exact j6 hord (m6 hal) t h1
   · exact ih t h2
def q1 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n6 st ws b1 inv nd ds a ds++q1 st ws b1 inv nd ds rest
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q1 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then r0 ws b1 inv ds a b z s3 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q1,List.flatMap_cons,fs,ih]
theorem v9 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q1 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [q1,List.mem_append] at ht
  cases ht with
  | inl h1=>exact w0 hord t h1
  | inr h2=>exact ih t h2
def k5 (s:State):List State :=
 let st:=c4.b9;let nd:=b2 s.words
 (match s.inv with
  | 0=>[]
  | u+1 =>
   let ds:=fv (Nat.beq u 0) s.words
   n1 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=fv (Nat.beq s.inv 0) s.words
   q1 st s.words b1 s.inv nd ds ds)
theorem fd (s:State):k5 s=n5 s:=by
 simp only [k5,n5];congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ft];exact dg s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ft];exact fr s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hg {s:State} (pos:c2 full b4 s):y1 b4 s=true\/∃ t∈k5 s,c2 full b4 t:=by
 rw [fd];exact jm pos
theorem s9 {s:State} (hord:b2 s.words=true):∀ t∈k5 s,b2 t.words=true:=by
 intro t ht;simp only [k5,List.mem_append] at ht
 cases ht with
 | inl h1 =>
  cases hs:s.inv with
  | zero=>simp [hs] at h1
  | succ u=>simp only [hs] at h1; exact s5 hord t h1
 | inr h2 =>
  cases hs:s.bin with
  | zero=>simp [hs] at h2
  | succ b1=>simp only [hs] at h2; exact v9 hord t h2
end b7.df
namespace g1
open c3 b7 g6.f3
def kk (acc:Nat):List Nat->Nat
 | []=>acc
 | w :: ws=>kk (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws:List Nat):Nat:=kk 0 ws
inductive T8 where
 | z
 | l (v:Nat)
 | n (a0 a1 a2 a3 a4 a5 a6 a7:T8)
def T8.get:T8->Nat->Nat
 | T8.z,_=>0
 | T8.l v,_=>v
 | T8.n a0 a1 a2 a3 a4 a5 a6 a7,i =>
  let j:=Nat.shiftRight i 3
  match Nat.beq (Nat.land i 4) 0 with
  | true =>
   match Nat.beq (Nat.land i 2) 0 with
   | true=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a0 j | false=>T8.get a1 j
   | false=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a2 j | false=>T8.get a3 j
  | false =>
   match Nat.beq (Nat.land i 2) 0 with
   | true=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a4 j | false=>T8.get a5 j
   | false=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a6 j | false=>T8.get a7 j
abbrev Z:=T8.z
abbrev L:=T8.l
abbrev N:=T8.n
structure fz where
 lengths:List Nat
 symbols:T8
def y7:Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>Nat.land v 63 :: y7 k (Nat.shiftRight v 6)
def l5 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y7 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x2 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j1 b4 (rs.headD 0) rs.tail)
theorem j3 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g5 pds) (hnd:b2 s.words=true) (pass:l5 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l5 at pass;dsimp only at pass
 split at pass
 · exact c4.s8 hv hnd pass
 · split at pass
   · exact c4.t2 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gk,hp2] at chain;rw [s6,hp2] at high;have lo:=kg high;have hi:=n0 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n2:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n2 as bs
 | _,_=>false
theorem dy {xs ys:List Nat} (h:n2 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n2] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n2] at h
  | cons b bs =>
   simp only [n2,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q6 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n2 s.words t.words
theorem cv {o:Option State} {t:State} (h:q6 o t=true):o=some t:=by
 cases o with
 | none=>simp [q6] at h
 | some s =>
  simp only [q6,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dy h.2
  cases s; cases t; simp_all
def j8 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l5 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l5 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l5 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q6 (next code) t with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l5 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cf {pds syms next split ebits emask ts s rest} (hv:c4.g5 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j8 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [j8] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j3 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j3 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j3 hv ht_ord hcut
          | inr tail=>exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact later _ _ (cv hfound)
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact j3 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fh {pds syms next split ebits emask s code rest} (hv:c4.g5 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y1 b4 s=false) (ok:j8 c4.c5 pds syms next split ebits emask (df.k5 s) code=some rest):¬c2 full b4 s:=by
 intro run
 rcases df.hg run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cf hv (df.s9 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jj (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jj dictionary k (Nat.shiftRight v 9)
def db:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m1 w (db ws acc)
def fq (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jj dict 4 (Nat.shiftRight code 9)
 ⟨db xs [],Nat.sub total u,u⟩
def l2 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:l2 bank start a) (y:l2 bank (start+a) b):l2 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem jc (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬c2 full b4 _t:=by contradiction
end g1
namespace g1
open c3 b7
def jh (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def f4 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fq dict total (jh pages width i)) | false=>none
def x1 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y1 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match j8 pt (c4.c7 s.words) syms next split ebits emask (df.k5 s) code with
     | none=>false
     | some rest=>x1 pt syms bank next split ebits emask (start+1) len rest
def p0 (book:fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fc {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x1 c4.c5 syms bank next split ebits emask start len code=true):l2 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x1] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass;dsimp only at pass
   cases hnd:y1 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass;dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass;dsimp only at pass
     cases he:j8 c4.c5 (c4.c7 t.words) syms next split ebits emask (df.k5 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fh (c4.cg t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem f7 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:p0 book bank next split ebits start len code=true):l2 bank start len :=
 fc later pass
theorem f6 {dict total n width pages} (safe:l2 (f4 dict total n width pages) 0 n):∀ i t,f4 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y3 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [f4,h] at get
end g1
end jn
open jn jn.c3 jn.g1
namespace w3
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:fz:=⟨[],(N (N (f8 0x83 0x328a480 0x259 0x1e9 0 0 0 0) (f8 0x13 0x301 0x111 0 0 0 0 0) (f8 0x4d 0x181 0x584124 0 0 0 0 0) (f8 0x289 0x34d250 0x79 0 0 0 0 0) (f8 0x191 0x1b9 0x19d 0 0 0 0 0) (f8 0xb3 0x179 0x2d1 0 0 0 0 0) (f8 0x115 0x269 0x49 0 0 0 0 0) (f8 0x135 0x57 0x121 0 0 0 0 0)) (N (f8 0x43 0x1b 0x2cb8e2c 0x1f1 0 0 0 0) (f8 0x93 0x6d 0x133 0 0 0 0 0) (f8 0x123 0x245 0x1154594 0 0 0 0 0) (f8 0x1d 0xb 0x97 0 0 0 0 0) (f8 0x309 0x215 0x1ad 0 0 0 0 0) (f8 0x205 0x1a9 0x331 0 0 0 0 0) (f8 0x38c1050 0x32ca24 0x5d 0 0 0 0 0) (f8 0x47 0x87 0x13d 0 0 0 0 0)) (N (f8 0x103 0x159 0x3aa8a24 0x223 0 0 0 0) (f8 0x10d 0x1a1 0x1b1 0 0 0 0 0) (f8 0x38c3288 0x31 0x24828a8 0 0 0 0 0) (f8 0x145 0x105 0xa7 0 0 0 0 0) (f8 0x2b 0x239 0x1d9 0 0 0 0 0) (f8 0x219 0x225 0x65924c 0 0 0 0 0) (f8 0x165 0x2484124 0x65 0 0 0 0 0) (f8 0x169 0x8b 0x175 0 0 0 0 0)) (N (f8 0x63 0x534c70 0x59 0x261 0 0 0 0) (f8 0xd 0x291 0x221 0 0 0 0 0) (f8 0x73 0x12d 0x2882498 0 0 0 0 0) (f8 0xe3 0x411 0xab 0 0 0 0 0) (f8 0x4b 0x329 0x231 0 0 0 0 0) (f8 0x3aa8a2c 0x32caa8 0x2498658 0 0 0 0 0) (f8 0x183 0xb1 0x7d 0 0 0 0 0) (f8 0x249 0x91 0x1a5 0 0 0 0 0)) (N (f8 0x23 0x114c32c 0x67 0x2c1 0 0 0 0) (f8 0x189 0x305 0x299 0 0 0 0 0) (f8 0x311 0x125 0xf 0 0 0 0 0) (f8 0x5b 0x89 0xcb 0 0 0 0 0) (f8 0x285 0xa9 0x251 0 0 0 0 0) (f8 0x139 0x2d 0x15 0 0 0 0 0) (f8 0x99 0xc5 0xd1 0 0 0 0 0) (f8 0x211 0xb9 0x1b5 0 0 0 0 0)) (N (f8 0x3aaa880 0x1154534 0x85 0x349 0 0 0 0) (f8 0xa3 0x19 0x2a9 0 0 0 0 0) (f8 0x53 0x229 0x35 0 0 0 0 0) (f8 0x199 0x11d 0x113 0 0 0 0 0) (f8 0x14d 0xc9 0x271 0 0 0 0 0) (f8 0x596480 0x37 0x25 0 0 0 0 0) (f8 0x409 0xdd 0xd5 0 0 0 0 0) (f8 0x109 0xbd 0x1c3 0 0 0 0 0)) (N (f8 0x33 0x9d 0xa5 0 0 0 0 0) (f8 0x2cf38c0 0x95 0x351 0 0 0 0 0) (f8 0x7 0xcd 0x39 0 0 0 0 0) (f8 0x203 0x2c9 0x15d 0 0 0 0 0) (f8 0x8d 0xd3 0x2a1 0 0 0 0 0) (f8 0x185 0x129 0x29 0 0 0 0 0) (f8 0xad 0x319 0xd9 0 0 0 0 0) (f8 0x3d 0x131 0x1c9 0 0 0 0 0)) (N (f8 0xc3 0x18d 0xf9 0 0 0 0 0) (f8 0x209 0x163 0x34d150 0 0 0 0 0) (f8 0x143 0x155 0x75 0 0 0 0 0) (f8 0x27 0xb5 0x161 0 0 0 0 0) (f8 0x119 0x171 0x2b1 0 0 0 0 0) (f8 0x149 0x151 0x3b 0 0 0 0 0) (f8 0x20d 0x11cf288 0xf5 0 0 0 0 0) (f8 0x17 0x195 0x1d1 0 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xff00ff00ff00ff 0xbb00bb00bb00bb00 0x1111111133333333 0x444400004444 0xfcfc0000cccc 0xeeefeeefeeefeeef 0 0) (f8 0xcccc0000cccc0000 0xfff0fff000000000 0xf0fcf0fcf0fcf0fc 0xff00ff55ff55ff 0xc000c00cc00cc 0xfcfcfcfc00fc00fc 0 0) (f8 0xfffff0f0fffff0f0 0xf0f0a0a0f0f0a0a0 0xfffafffafffafffa 0x1111111100000000 0x330033ffffffff 0xffff000fffffffff 0 0) (f8 0xfcfcfcfccccccccc 0xaaaaaaaa00000000 0x30303030f0f0f0f 0x3333333333003300 0x101010103030303 0 0 0) (f8 0xffffffff 0x3000300330033 0xbabababababababa 0xbbbbbbbb00000000 0x303030307070707 0 0 0) (f8 0xff00ff00000000 0xeeeeeeee00000000 0xfcfcccccfcfc0000 0xeaeaeaeaeaeaeaea 0x33303330ff00ff00 0 0 0) (f8 0xcccccccccccc0000 0x3300ff003300ff 0xfefefefefafafafa 0xffeeffeeff00ff00 0xaa88ffccaa88ffcc 0 0 0) (f8 0xcccccccc88888888 0xfffcff00fffcff00 0xffffcccccccccccc 0xffffbbbbffffbbbb 0xababababffffffff 0 0 0)) (N (f8 0xfcfcfcfcfcfcfcfc 0xfcfcfcfcf0f0f0f0 0x1111111155555555 0xfcfc0000fcfc 0xfff000000000 0xf0f0fcfc00000000 0 0) (f8 0xffffffffff00ff00 0xfffcfffcff00ff00 0xf8f8f8f8f8f8f8f8 0x101111101011111 0xf000f00000000 0xfcfcfcfcf0fcf0fc 0 0) (f8 0x33333333ffffffff 0xf0f0fcfcf0f0fcfc 0xfffffffffcfc0000 0x11111111ffffffff 0xaf00af00af00af 0xffff0101ffff0101 0 0) (f8 0xffffaaaaffffaaaa 0xfafafafaaaaaaaaa 0x3030303ffffffff 0x3333333333330000 0x101010105050505 0 0 0) (f8 0x5555555555555555 0x55005500550055 0xbb33bb33bb33bb33 0xbbbbbbbbaaaaaaaa 0x303030357575757 0 0 0) (f8 0xf0f00000f0f 0xf3f3f3f3f3f3f3f3 0xfcfcfcfca8a8a8a8 0xf0fff0ff00ff00ff 0x3333333322222222 0 0 0) (f8 0xffff0303ffff0303 0xaa00aa00aa00aa 0xfefefefefcfcfcfc 0xfffafffaff00ff00 0xaaaafefeaaaafefe 0 0 0) (f8 0xeeeeeeeeaaaaaaaa 0xfffcfffccccccccc 0xfffff0f000000000 0xfffff0f0f0f0f0f0 0xbbb0bbb0bb00bb00 0 0 0)) (N (f8 0x3333333333333333 0xfffcfffcffccffcc 0x3333333377777777 0xfff00000ff00 0xfff00000fff0 0xf0f0fcfc0000cccc 0 0) (f8 0x303030303030303 0xffffffffffff0000 0xfcfca8a8fcfca8a8 0x101555501015555 0xf555f000f555f 0xfcff00fffcff00ff 0 0) (f8 0xf0f0fffff0f0ffff 0xfefeaaaafefeaaaa 0xffffffffffff 0x113355ff113355ff 0xee00ee00ee00ee 0xffff0303ffff3333 0 0) (f8 0x1111111111111111 0xfcfcccccf0f00000 0x303333303033333 0xaaaabbbbaaaabbbb 0x101010133333333 0 0 0) (f8 0xf000f00ff00ff 0xff00ffffffffff 0xcccc8888cccc8888 0xbbbbbbbbffffffff 0x30333330303ffff 0 0 0) (f8 0x3000300030003 0xfcfcfcfcfcfccccc 0xfcfcfcfcf8f8f8f8 0xf3f3f3f333333333 0x3333333330303030 0 0 0) (f8 0x303ffff00000000 0xcc00cc00cc00cc 0xff50ff50ff50ff50 0xfffcfff0ffccff00 0xaaaafffaaaaafffa 0 0 0) (f8 0xeeeeeeeecccccccc 0xffffffff00ff00ff 0xffffffff33333333 0xf0f0f0f0f0f 0xbbb0bbb0bbb0bbb0 0 0 0)) (N (f8 0xcccccccc00000000 0xfffff0f0ffff0000 0xaaaaeeeeaaaaaaaa 0x300ff000300ff 0x30003000300ff 0xf0f3f0f3f0f3f0f3 0 0) (f8 0xf0f00000f0f00000 0xffff00000000 0xfcfcf0f0cccc0000 0x300ff000300ff00 0xfffff00ffffff 0xfcfffcff00ff00ff 0 0) (f8 0xfafaaaaafafaaaaa 0xffccffccff00ff00 0x3000300ff00ff 0x2222222222222222 0xf000f000000000 0xffff0303ffffffff 0 0) (f8 0xfcfcf0f0fcfcf0f0 0xfefeeeeefefeeeee 0x1313131313131313 0xaaaaeeeeaaaaeeee 0x101010155555555 0 0 0) (f8 0x33003300330033 0x3330333033303330 0xcccfcccfccffccff 0xc0c0c0c0c0c0c0c0 0x303575703035757 0 0 0) (f8 0x3030f0f03030f0f 0xfff00000fff00000 0xfcfcfcfcfcccfccc 0xfafaf0f0fafaf0f0 0x3333777733337777 0 0 0) (f8 0xffcc0000ffcc0000 0xf0f0f0f00000000 0xfff00000ff000000 0xfffcfffcfffcff00 0xaaeeaaeeaaeeaaee 0 0 0) (f8 0xffccff00ffccff00 0xf0f0000ffff 0xfffffffff0f00000 0xf0fffffffff 0xbbbabbbabbbabbba 0 0 0)) (N (f8 0xfafafafafafafafa 0x33003300ff00ff00 0xcccccccc00cc00cc 0xf000f000f00ff 0x3000f003300ff 0xf0faf0faf0faf0fa 0 0) (f8 0xffccffccffccffcc 0x505050505050505 0xfefefefefefefefe 0x303030300000000 0x11001100110011 0xff10ff10ff10ff10 0 0) (f8 0x3333333300000000 0xfffffffff0f0f0f0 0x3000333333333 0x3030303000000000 0xfa00fa00fa00fa 0xffffaaafffffaaaf 0 0) (f8 0x303ffff0303ffff 0xffffaaaaffff0000 0xaaaa0000aaaa0000 0xaabbaabbaabbaabb 0x3000300ff00ff00 0 0 0) (f8 0xf000f000f000f 0xa8a8a8a8a8a8a8a8 0xf0f0f0f0c0c0c0c0 0xccc0ccc0cc00cc00 0x1010101010101010 0 0 0) (f8 0xffffaa00ffffaa00 0xffff1111ffff1111 0xfcfcfcfcfcfc0000 0xfafafefefafafefe 0x333f333f33ff33ff 0 0 0) (f8 0xffff000000000000 0x333333333333ffff 0xfff0aaa0fff0aaa0 0xffff030300000000 0xab03ab03ab03ab03 0 0 0) (f8 0xaaffaaffaaffaaff 0xcccc00000000 0x111100001111 0x333333333333 0xcccfcccf00ff00ff 0 0 0)) (N (f8 0xeeeeeeeeeeeeeeee 0x5050505050505050 0xcccfcccf00000000 0xf00ff000f00ff 0x3ffff0003ffff 0xf0fcf0fc00cc00cc 0 0) (f8 0xfff0fff0fff0fff0 0x4444444444444444 0xffccffcc00000000 0x303030303033333 0x11001100ff00ff 0xfff0fffcff00ff00 0 0) (f8 0xaa00aa00aa00aa00 0x333300003333 0xf000fffffffff 0x30303030f0f0f0f0 0xfc00fc00cc00cc 0xffffffff03030303 0 0) (f8 0xf0f0f0f0f0f0f0f 0xffffffffaaaaaaaa 0xaaaaafafaaaaafaf 0xaafaaafaaafaaafa 0x303030303030f0f 0 0 0) (f8 0xffffccccffffcccc 0xcccfcccfcccfcccf 0xf0f0f0f0f000f000 0xcccfcccf000f000f 0x1110111011101110 0 0 0) (f8 0xf0f0f0f0f0f00000 0xffff3333ffff0000 0xfcfcfcfcfcfcf0f0 0xfbfbbbbbfbfbbbbb 0x88cc88cc88cc88cc 0 0 0) (f8 0xffff3333ffff3333 0xdcdcdcdcdcdcdcdc 0xfff0ff00fff0ff00 0xffff333300000000 0xabababab00000000 0 0 0) (f8 0xabababababababab 0xf000f000f000f0 0x333300000000 0x545400005454 0xcccfcccfffffffff 0 0 0)) (N (f8 0xffff0000ffff 0x8888888888888888 0xccfcccfcccfcccfc 0xfffff000fffff 0x5000500050005 0xf3f3f3f3f0f0f0f0 0 0) (f8 0xfff0fff0ff00ff00 0xafafafafafafafaf 0xffeeffeeffeeffee 0x3030f0f3333ffff 0x33003300000000 0xffff000f00000000 0 0) (f8 0xffffffffaa00aa00 0x3030303030303030 0x33003300ff00ff 0x3330333033003300 0xff00ff00aa00aa 0 0 0) (f8 0xfffcfffcfffcfffc 0xffffffffcccccccc 0xaaaaffffaaaaffff 0xab00ab00ab00ab00 0x30303030303ffff 0 0 0) (f8 0xff00ff0000000000 0xccffccff00ff00ff 0xfafa0000fafa0000 0xcceecceecceeccee 0x2323232323232323 0 0 0) (f8 0xfcfcfcfc00000000 0xffffcccc00000000 0xfefefefeaaaaaaaa 0xff30ff30ff00ff00 0xa3a3a3a3a3a3a3a3 0 0 0) (f8 0x303030333333333 0xff00ff00aa00aa00 0xfffc0000fffc0000 0xffff3333ffffffff 0xabababab03030303 0 0 0) (f8 0xffffccccffff0000 0xfc00fc00fc00fc 0x33330000ffff 0x555000005550 0xccfcccfccccccccc 0 0 0)) (N (f8 0xfcfc0000fcfc0000 0xecececececececec 0xf0f0f0f0ffffffff 0x55005500ff00ff 0x5000500ff00ff 0xfafafffffafaffff 0 0) (f8 0xf0f0f0f000000000 0xccccccccffffffff 0xfff0fff0fff0ff00 0x30333330f0fffff 0x330033003300ff 0xffff000fffff000f 0 0) (f8 0xbbbbbbbbbbbbbbbb 0xa0a0a0a0a0a0a0a0 0x33ffff0033ffff 0x33303330fff0fff0 0x101010101010101 0 0 0) (f8 0x3333ffff3333ffff 0xeeee0000eeee 0xaaafaaafaaafaaaf 0xb0b0b0b0b0b0b0b0 0x303030303330333 0 0 0) (f8 0xffaaffaaffaaffaa 0xeeccaa00eeccaa00 0xfafafafa00000000 0xe0e0e0e0e0e0e0e0 0x3330333000000000 0 0 0) (f8 0xcccc0000cccc 0xffffeeeeffffeeee 0xfefefefecccccccc 0xffccffccffccff00 0xa8fca8fca8fca8fc 0 0 0) (f8 0xfcfcccccfcfccccc 0xffaaffaaff00ff00 0xffff000fffff00ff 0xffffababffffabab 0xababababafafafaf 0 0 0) (f8 0x555500005555 0xf0f0f0fffffffff 0x3333ffffffff 0xfcfc00000000 0xeeefeeef00000000 0 0 0)))
def p9u3d0:=f4 E 12 1 9 (L 0x1fb)
def p9u3d1:=f4 E 11 15 15 (q [0x87ec4fd8,0x5fb17f637ee1fd42,0xfa1ef40ee9efd3dd,0xa0ff41faa2fd45f2])
def p9u3d2:=f4 E 10 72 26 (N (q [0x30afa81,0x407ea1801fa80007,0xf902117e81445f20,0x237e81845f20027,0x7e88803b92201fe4,0x4045f204117c8084,0x5f222237c8889df2]) (q [0x1e00ee41,0x3dda1e3a768183d,0xda4f0f7684007fa0,0x401fa8002bfa0201,0xfa81407fa0601fa8,0x31fa0310fe40c0,0x3b9030f7e44007ea]) (q [0x503de81,0x80f7a1000ee81003,0xba0200ee81403ba0,0x600ee80443b9100f,0x768103dfa003a7e8,0x83dda050f768183,0xdfa0027fe8780f79]) (q [0x26fe80,0x80deb000dfe84042,0xfa0410be80843fa0,0x447e800a1fa0210,0xbe81442fa8810be8,0x1842fa5010be8400,0xf7a0403de8080f7a]) (q [0x7,0xeec0033fb00407e8,0x25fa02027ac001,0x17b0005fe8080bdb]) Z Z Z)
def p9u3d3:=f4 E 9 119 32 (q8 [0x13803b9108807e9,0x288807f1011807f9,0x13807e9000037f9,0x3c45b2006445f2,0x8825f1101045e2,0x20457202cc45b2,0x10888dd201d845f2,0x10889de2006045f1] [0x4007f9001007e9,0x2bf9000807e9,0x1407f9001807e9,0x8817f9101445d2,0x167ba00088dda,0xedfa101845e2,0x89dea000031f9,0x108803b9011803b9] [0x800c03b9005403b9,0x100c03a9280c03b9,0x6003b9200c3de9,0x543df9000ce9f9,0x100c3dc9280c3dd9,0x300c3de900603df9,0x13c07f9000017f9,0x3c07aa014007e9] [0x10780399307803b9,0x13c03b9003c07ba,0x6407ea000d01f9,0x82bea0020076a,0x101407ca000c9bf9,0x831ea800c42f9,0x5442f9100c43e9,0x22007f9000025f9] [0x22003b9014003b9,0x3c3d9a00643dda,0x483df910103dca,0x203d5a10183dca,0x6c3df900089fda,0x20780f7901d00f79,0x30780f79013c0f79,0x207803b901d003b9] [0x10100f6a002c0f79,0x10140f5a01340f79,0x10180f6a006403ba,0x20003b9004803b9,0x101003aa0020033a,0x2c03b91014039a,0x13403b9101803aa,0x6c03b9100443b9] [0x1817ea000837ea,0x3c42ba006442fa,0x101042ea002c43f9,0x8a1ea0020427a,0x2c42f9101442da,0x101842ea006c42f9,0x114042ea003c0f3a,0x640f7a02000f79] [0x47ba,0x6ffa000825ea,0x3b7a001017ea,0x1417da00089bda])
def p9u3d4:=f4 E 8 59 38 (N (q [0x40501f,0x240288817d100000,0x896e40011817d900,0x93fe40013817e,0x9000020c7a401118,0x3990007600ee401,0x13803a9000b301ee,0x40111807c9000760,0x1fa40000837e9004,0x22097840106045e1]) (q [0x41510b,0xa40000825e903203,0xea40105403a980,0xa0300e240106003a,0x9004150f72401060,0x3dc90044f01f2400,0x1017e90000505f6,0x40001817e90000f0,0x1ee40006407e9000,0x20afa4000200769]) (q [0x11e,0xe40104803a90044d,0xe640106c03a900,0x45000ea4010483dc,0x90041b0f72602078,0x3890101e00c6603,0x7803890044f00e6,0x40000c47b9000001,0xbfe40100c9bc901e,0x310ae40c80c42e9]) (q [0xdc42f,0x90080b10ba400140,0x17e90041b10ba400,0xdc0f790080b03da,0x4000003b7900a0b0,0x3d64011340f5900c,0xb03da4000dc03b9]) Z Z Z Z)
def p10u2d0:=f4 E 12 1 9 (L 0x1fa)
def p10u2d1:=f4 E 11 30 17 (N (q [0x9dfd,0xd7e83bf41bfa16f,0xd147eb93f405fa58,0xfd02fe91ff40dfa0,0x7fc80fe4077207f9]) (q [0xd7f497fa27f,0xd057e843f4abfa04,0xfd2ffe967f4bdfa0,0xcfd08fe827f44dfa]) Z Z Z Z Z Z)
def p10u2d2:=f4 E 10 247 26 (N (N (q [0xe01fe43,0x407e91601fe4a007,0xf90201fe40807e95,0x801fe41407f9032b,0xfe400d5f94701fe4,0x1807f90601fa40da,0x9f91801fe40031f9]) (q [0x2045e80,0x117a02067689805,0xea1a017e8003ffa0,0x20b7e8a005fa0232,0xfe80817f90005fe4,0x8b1fa00247e8009,0x1ea00547e81409fa]) Z Z Z Z Z Z) (N (q [0x1001fe55,0x407f90401fe41007,0xe95f01fe56407f95,0xe01fe40c2bf9000a,0xfe6ec07f90c01fe4,0x4407f90901fa6740,0x7f91a01fe4006df9]) (q [0x2804fe80,0xc5f90074fe92c05,0xfa27017e82805fa0,0x217fe8005ffa0208,0x7e95405fa02027e8,0x809ea5f017e808b,0x3fa5e017e80011fa]) Z Z Z Z Z Z) (N (q [0x9d00ee46,0x803b9e400ee40803,0xb95800ee41403b90,0x13f6e51c03b90600,0xee404e7b901396e4,0xf403b93501fe52c0,0x7f92701fe42807f9]) (q [0x3506fe80,0x11dfa0a06ee83421,0xfa0d027a80069fa1,0x106fe8681bfa0012,0x7e4002efa110b7e8,0x242dfa0016de8382,0xdba0d0b6e84451fa]) Z Z Z Z Z Z) (N (q [0x600fe40,0x7bf93500ee52c03,0xb91000ee55403b90,0x400ee57c03b95900,0xee57803b90114ee5,0xec03b90c00ee4440,0x3b90900ee49803b9]) (q [0x107e40,0xdffa26087e800ad,0xf900767e800a3fa0,0x51fe80081f93507,0x7e80093fa0a076e8,0x3809fa00367e8381,0x3fa1a077e8004bf9]) Z Z Z Z Z Z) (N (q [0x4ffe4d,0x403f92700ee42803,0xb91000fe41003f90,0x14fe44403f90900,0xfe46803f90e00ee4,0x3403b91600ee4a00,0x3b90200fe41403f9]) (q [0x1c7e80,0x71ea000a7e80029,0xf2005d7e8444ffa0,0xa08fe84409fa0015,0x7e49c13fa0a04fe8,0x4013fa0404fa8301,0x37a001e6e80039fa]) Z Z Z Z Z Z) (N (q [0xa03fe44,0xff90403fe40099,0xf90c03de4980f791,0xa03de4380ff90d03,0xfe4580ff92803fe4,0x80ff90503fe4002,0x7f90603fe40061f9]) (q [0x217e80,0x75fa04097e40025,0xf90052fe800bb7a0,0x3c6e80077fa001d,0xfa800efba001cfe8,0x73ea1006768017,0x8fa0c027e8016dba]) Z Z Z Z Z Z) (N (q [0x11037e80,0xe1fa0604fa8380d,0xfa0047fe8340dea0,0x747ea340dfa0203,0x7e8080dea05037e8,0x188ff2060dfe4003,0x7f93503de49c0ff9]) (q [0x31fe40,0x14dfa00227e8001f,0xfa0f086e8001fba1,0x9087e80033fa002d,0x7e95420fa0a023e8,0x4009fa001ffe9500,0x9ba002a6e90809fa]) Z Z Z Z Z Z) (N (q [0x53fe81,0x419da0504fe8980b,0xfa1a02fc80123fa0,0xe02f68340bfa0202,0xfe8080bda0223fe8,0x115fa0045768400,0xdfa0034fe8300dfa]) (q [0x1f5fa005cfe8,0x127f900177e8005,0xdda0018fe80063ea]) Z Z Z Z Z Z))
def p10u2d3:=f4 E 9 762 35 (N (N (q [0x60c00fc2001,0xc7e40000e1fc80,0x3031f90008863f2,0x90c7a40000f9f,0xc8003831f9000686,0x3d2001820ee40000,0x41dc8000831f9000,0x1063d20018707e40,0xa18fc8001831f1]) (q [0x401855d2004,0xb0abe4002015fc80,0x102af900001bbf2,0x156afe4000147f,0xc80001c5f9000200,0xfd200bb0abe44018,0x3ec802f006f90c0,0x200fd2000c0afe40,0x16c03dc800e007e9]) (q [0x1c80772003,0x900ea4000117dc82,0x452b9004280772,0x8500ea4401801c,0xc802f002b90c0200,0x772003800ee40070,0x1d48005003b9000,0xa0076200ba00ee44,0x40801dc8880453b9]) (q [0x1781ff2040,0x403fa400044cfc80,0x200f79020601eb2,0x4c0203da4680407b,0xc8007c0ff9020b01,0xff2500203fe40000,0xc2fc8029c0f79050,0x601eb24c0503de46,0x80a07b8802440ff9]) (q [0x337f2015,0x605fe400180bec80,0x6817f900000cbf2,0x3205de4000032b,0xc8005817f9001402,0xff2003e05fe40000,0x3efc8016017f9000,0x273f200484e7a40,0xf2dd0000161fa]) (q [0xa07027741c0,0x404fa8001c20fc80,0x16bfa0007103f2,0x3512fe4001425d,0xc800104bf9000042,0xbf2000912fe40034,0x25fc80002a1f9000,0x19bf20000507e40,0x1a93fc8000223f9]) Z Z) (N (q [0x62380fc2200,0x601fa400d203f486,0x1807e9110300fd2,0x1c0601fa4011e03f,0x4c681807e9050300,0xfd20c032bfa400d4,0x6f48100da9e9000,0x300fd2004101ee40,0x83003f480060aff9]) (q [0x4aff2140,0x401ba4400803f4aa,0x1007a9002a00f52,0x840401fa4008403f,0x4800e807e9005280,0xff200000afe400ba,0x3bc801e007b9001,0xd80fd2007701ee40,0x7203f48000255f9]) (q [0x2200772321,0xee4003201dc80,0x16803b9007504372,0x200400ee4007e01d,0xca101003b9002100,0x772003a00ee400ce,0x4dc80000cfb9005,0x280772005d00ce40,0x7601dc800ec03a9]) (q [0x3601ef2340,0xe03de4000103fc9a,0x8340f79004701ff2,0x140d03ee4342007f,0xc868100fe9000693,0x3f2003403de4681a,0x7bc8005c0ef90e0,0xb01f721a1603ee49,0xc0407fc850080ff9]) (q [0x1782ff2040,0x405fa400100bbc80,0xc80579003282ff2,0x21f7e400960bf,0xc8009c17f9000502,0xff2001005fe400aa,0xbfc8001017f9000,0x202fd2005f05fe40,0xb20bfc8017817f9]) (q [0x2209af4002,0x607ee8004c19f500,0x40adf900002fbf2,0x6dfe400012cf,0xc8000183f9000724,0xff200003d7e80000,0x96fc800001fba0a0,0x701174000e097e40,0xc7fc8012413fa]) Z Z) (N (q [0xd0280fd2040,0x501fa4080a03ec81,0x1407c9040195fd2,0x152bfe40006d5f,0xc8280cafd9000100,0xfd200a101fe400d4,0x10fc801a809e9000,0x29abf2044701fa40,0x18fc8101807e9]) (q [0x9700772002,0xe01fe4005c03ec80,0xc407e9000036bf2,0xa601fe40000d9f,0xc8011007f9000780,0xff21e1001ee4001e,0x3dc8c84007e9000,0xc80ff2001901fa40,0xb403fc803ac21f9]) (q [0x202807b2220,0x600fe4181201f487,0x1803b9004780772,0x1a0600ea4080c01f,0x4800447bf900048f,0x7f200021efe401f4,0x1dc802e403b9001,0x700772002e00e640,0x6201dc800c403a9]) (q [0x1f81ef2000,0xa263e4401807ac86,0x100f79001c01ef2,0x3803da4002807b,0xc800500f71003781,0xef24c1003de400a2,0x7bc9a8380f79002,0x481ff2140e03ee43,0x80807fc8003899f9]) (q [0x1053a4006,0xf017a8000456f480,0x117fa0001147b4,0x1a045e8000440f,0xc800283fba000f81,0x3d400005bde80034,0x1ffd0000057f9000,0xb809f4002d015e80,0x3e16dd00008c5f9]) (q [0x1006026b4180,0x404da8007810dd00,0xf009aa00001c772,0x270e7e800141cf,0xd0007009ea000002,0x2f40000167e4004e,0x20fc8002841f9000,0x8083f20004107a40,0x1820bc8000181f9]) Z Z) (N (q [0x1a0100fd2003,0x6017a4003e03f481,0x5807e9280100fd2,0x46501fa408b003f,0x48012007e9005400,0xff20a0401fa4000a,0x15fc8283007d9050,0x480fd2340501fc40,0x6c05fc8701407d9]) (q [0x6009fb72000,0x189ee4400273dc82,0x4e7a905009cf72,0x8900ee4180273d,0x4804d003b911009c,0xb721201396e40802,0x72dc8051403b9007,0x380772223d00ee42,0x47a01dc810f403b9]) (q [0x111400772500,0x900ee49c0401dc85,0x803b90202007d2,0x214fe4001001f,0xc8002003791a0100,0x7f2001f00ee4082c,0x1dc9400803b91a0,0x2807e2009100ee43,0x80a01cc8681403b9]) (q [0x606ff2001,0x10dfe400121bf480,0xdbf9000706ff2,0xd0dfa400041bf,0xc8000837e9000286,0xff2001b92fe40030,0x1bf8802e40f79000,0x781ff2000f03ee40,0x3207fc850100ef9]) (q [0x4013d4000,0x3cee800001dfc80,0xbc117a0204012d4,0x20ede40124083,0xd00020217a000401,0x2d40079044e80070,0x8b50014c117a000,0x4076f200000ede40,0x81804e50000829da]) (q [0x2e053e4000,0x7e7e4002263fc85,0x4408fa00088fef4,0x11097e4004e2af,0xc8002855f900020a,0xbf200004f7e40012,0x63fc8003c13fa000,0x7827740000467e82,0x80809750002425e9]) Z Z) (N (q [0x4b0100fd24e0,0x201fa4280403f481,0xbc07e9001780fd2,0x41001fa5540403f,0x48116407e95e0100,0xfd204030afa40004,0x15f4dd80807e9000,0x400fd2040801da40,0x1003b48103007c9]) (q [0x438077200d,0xe00ee4088e01dc80,0x22803b9004500732,0x200600ee400d201d,0xc8601803b9110300,0x772007000ee41812,0x1d4803a003b98d0,0x300772040600ee40,0x80c01d48281803b9]) (q [0x24807721c0,0x400ee400d801dc87,0x2403b91a0700772,0x6a0d00ee4011c01d,0xc8684003b90d0200,0x752003400ee4441a,0x1dc8d03403b9000,0xb80572221600ee42,0x42c01dc800b40339]) (q [0x11a7d4000,0x8037a8081006b500,0x200d6a020601b94,0x70017a8003e06f,0x50000891ea020319,0x7c4040605fa4000c,0xbf4810140dca004,0x686ff204060dfa40,0x201bfc80001a3f9]) (q [0x26bf2000,0xf016e8000412fc85,0x808ea001f80bd4,0xa802026a800043af,0x50101025e9000104,0xbd200000cfe800ba,0x2bd001e005ba000,0x10efd40077016e80,0xaafd0000873ea]) (q [0x32372000,0x40fe401643bf500,0xed03e9000032772,0x41fe4015639f,0x5000e507e9000783,0x3340019067680000,0x5bfd0003025f9000,0x31b7200004dfe40,0x709bf48005009f2]) Z Z) (N (q [0x110680fd2340,0xd01fa4002e037c88,0x85807f9090b00fd2,0x2d01de4382c03d,0xc8685807a9000028,0xbf2222801fe4a012,0x3f4800bc07f9020,0x200fd2be0201fa40,0x415fc800200779]) (q [0x22c00772004,0x800ee4009001d480,0x2a003b9050200772,0xa700ee4141801c,0xc8282403b9260280,0x772340500ec40003,0x15dc8101403b9020,0x28073208013f6e40,0x314dc82804fd99]) (q [0x22007f2000,0xf00ee4003201fc85,0x1002b900020a5f2,0x222700ee4282201d,0xc8881003f900088a,0x7f24e0900ee42812,0x1dc8802403f9040,0x4807d2000914fe40,0x3801fc9a83803b9]) (q [0x34bf2001,0x4037c8000c2afc80,0x17bf90c03026d4,0x3c036a8003806f,0x50001841e90e0302,0x7d4000612fe40001,0xdfc800d00dea110,0x681bd40006127a40,0xd18fc8001817f9]) (q [0x1683674001,0x6126e400502afc80,0xa039fa0014083f2,0x11317e4001262f,0xc800015bfa00010b,0xbb4000218fa80004,0x63fc8012805ba000,0x1013d400024d7e40,0x4add000015ffa]) (q [0x225f72000,0x4bee4000899fc80,0x133f9000020bf2,0x54096e4000845d,0xc8010825f9000504,0x9f20010097e40024,0x157c80001eff9000,0x911772000022ee40,0x24d6fc80001c7f9]) Z Z) (N (q [0x3dbf2003,0x6087e4006c0cbc80,0x12407f90a0700f72,0x1c0401fa4001c15f,0xc8702407e91a0700,0xff20000327e4d41a,0x3f48023807e90a0,0x680f521a1001fa40,0x1a15f4800d007e9]) (q [0x20800772aa0,0x200ee4080801dc81,0x1003a95f0100772,0x45900ee5780401d,0xc8100453b97b0100,0x772000800ee40810,0x19c800200339260,0x100752340200ee40,0x8ca01dc80004ffb9]) (q [0xd0301fd2040,0x603fa4002606fc80,0xc1f900080c3f2,0x3efe4001830b,0xc8000861e900028c,0x3f20000297e40000,0x52ec80001b9f9000,0x727ff2000d4ffe40,0x148fc8029803b9]) (q [0x4016f4000,0x505fe4080a04e500,0x200bda0204016b4,0x802d68980405e,0x50d0080bd2000f81,0x7b4040505f64000a,0xbec8011c17f9000,0x781b740019037a80,0xb406f900001e3ba]) (q [0x8893f2001,0xa127e4000144fc80,0x1bbf9000b845f4,0x16157e4002e097,0xd000702dfa00001a,0x3f40016107e4002e,0xe5d070242dba001,0x683a74001612ee40,0x2e0d5d088342dba]) (q [0x2b3f4000,0x3e7e4000023fc80,0x4047b90007ad374,0xf72ee800860fd,0xd0003c47b9000008,0xf72000f0cee80020,0x37fc800646ff9000,0xdff2000f026e80,0x3204f5000017ff9]) Z Z) (N (q [0xa00ff2001,0x401fc4017403fc88,0x89c07f90a0880ff2,0x220401fa4002215f,0xc9382407e90a0480,0xfd2200901fa40012,0x15f4860240769001,0xe00f52001c01fa40,0xa203fc8028c07e9]) (q [0x7b0880772200,0x900ee4101201d484,0x80453b97b0480772,0x180900ce4003801d,0xc801bc03b9260800,0x77200ec00ee400a2,0x1dc8028c03b9007,0x480772960200ee40,0x85e01dc800bc03b9]) (q [0xe0281fb2040,0x503f64004e13fc80,0x2827f90009843b2,0x13027e4001c13e,0xc8003427f9000985,0xbf2002809fe40004,0x13ec8001427d90c0,0x301ef2007003de43,0x80c07fc8023c0ff9]) (q [0x2c7f4004,0x202f68000a3af900,0x1425f9005b01734,0xa0c04d68007805d,0xd000700bda000288,0x3f200052b7e4000a,0x40f8800020ff9003,0x6017b4340e02f480,0xa25ec8001449f9]) (q [0x22037f4000,0x21fe8001e0ddd05,0x3408aa000684bd2,0x34027a8000098f,0xc850441bba110681,0x3d4000d157e4001a,0x40fc800d449f9000,0x5093720010127e40,0x824f4800021ff9]) (q [0xfbf,0xc80001fbf9000024,0x374000035fe80120,0x2ecd001ac5dda000,0x1d7f200f018ea80,0x15c31f5000c4ebe9]) Z Z))
def p10u2d4:=f4 E 8 736 42 (N (N (q [0x220d0c,0x7a400003083b9000,0x1120ee400000883,0xb900000270fa4000,0x2031e90004080c5,0xa400002031690004,0xc0c7240003e405e,0x900001f0c7a40010,0x6083a9000041706e,0x400000831e900040,0x50c72400101831e1]) (q [0xb81401,0xf840003b829f1282,0x20401ba400782407,0xe9001e0901ea4000,0x23007e940180901d,0x240060242b690078,0x1001ea40000f02ba,0x9004e1c01fa40050,0x7007e900001c0afa,0x40000d81fb900003,0x60cfa401b0401959]) (q [0x5a0200,0xce40360140399681,0xc0500e4400f81403,0x9900380600fa4e03,0x2403a900680600e,0xa510681803a9003e,0x600ea40000707bf,0x900006b00ee40358,0xb80399015c3100ea,0x40000062db900001,0x9756e400c81003a9]) (q [0x1eb403,0xce402183c0fb9000,0xf61ee400000203,0xf9001e0c03c6400c,0x8300f5900005b03d,0xe400a0100f7100b8,0x1403dc401303c0f3,0x9004c1903da40001,0xe80ff9281c0403ae,0x400503898b90000b,0x503de400000205f9]) (q [0x2d0f,0xce800005857b9000,0x4a05ee400401017,0x69006402025a4000,0x207d790000026fe,0xe40000b817d90000,0x3105fa400003c17b,0x900140405ba402a0,0x1017a900003a05fa,0x4000174177900007,0x805ee40000ec17e9]) (q [0x281c0404,0xaa800702425e9000,0x49107e400503841,0xb9001c04107a4000,0x217f90000007ff,0xe40050104ab90000,0x737e40050244bb,0x900080912fa40000,0x804bf8000000a7fe,0x4000028cdb900000,0x437e400002541f9]) Z Z) (N (q [0x1e0601,0xea402d01807e1000,0xf101ea400a01807,0xe1000ca101f84001,0x10407a90000412be,0xe400003c31b90000,0x190c7a400005031f,0x10018090c5a40000,0xf031a900001c0c7a,0x400702431e900000,0x9dfe40000d031e9]) (q [0x6b,0xfe402183c07a9000,0xf6bee400786407,0xa900000f75ee4007,0x81007a90000310ab,0xa400003c2bb90000,0xef0aee40000642be,0x9001e0c01e6400c8,0x3007c900005b01fa,0x40001b8197900280,0x401f840000502bf1]) (q [0xb500,0xee402203403b9000,0x4300ee401a01003,0xa9441a0400ea400b,0x84402b9002e0900a,0xe400e05803b90000,0x6800ee401407003b,0x928040400aa40010,0x1052e9003e0400ea,0x40002dc033900341,0xf00ee400b80802b9]) (q [0x93,0x7e40000d037e9002,0x20d0dfa4000009a3,0xe90000080dfa4001,0x2037690000080dd,0xa400103037c90000,0x6d017a400007c37e,0x90004050df240005,0x3437b90000760dfa,0x400028437f100041,0x80df8400000187f9]) (q [0x260,0x7a40000097de9000,0x26dfa400000249,0xf900001a0ede4000,0x2081790000007f7,0xe400000983e90014,0x1f022a800007c25e,0x9000000835e40000,0x7c81f900000a15ee,0x400001057e900001,0xa15fe400005c3eba]) (q [0xf10,0x7e400003c41b9001,0x404103a400803041,0x59001804105a4000,0x98f97900002611e,0xe400003cadb90000,0x192b7a40000012bf,0x9000000a8fe40000,0x27df900000011ee,0x400503824b900000,0x6c7e40000252df9]) Z Z) (N (q [0x6c0506,0x564000014c9d9001,0x501da40010142b,0xc900100501f24204,0x14074900100501d,0x25a0101407c1006c,0x202f2400f81407c,0x90000ef01ee40000,0x6407e90000020afa,0x4000020076900040,0x501f2400003cd5b9]) (q [0x80a0600,0xe2400321c03a9000,0xcde00ec400051803,0xb901120400ea4002,0xa24039901120600e,0xa400e004e5b90004,0xe700ea400e0f403b,0x900013000ee40002,0x4007b900006b01fa,0x40480b8079900d62,0xe01f240002b007e9]) (q [0x98,0xfe40002b003b9282,0x20400ae400881052,0xf9001e0900ee4000,0x23003f928080900a,0xa400202452e9004e,0x1c00ee400507003b,0x900380400fa40000,0x7053f900002c00fe,0x1e803b900920,0x900ee4e0202403a9]) (q [0xc6505,0xf840010187de1000,0x6905fa400601817,0xc900640605da4003,0xf817e1000a0605f,0x2400003c37b90000,0x190dfa400016837f,0x10000140dfc40060,0x24376900003c0dea,0x400007037e900006,0xd065e400702437e9]) (q [0x10040e,0xda40000206779000,0x8199e40001e43b,0x39000008664e4000,0xe03b690000530ed,0xe40000403b790000,0x40eda4000074677,0x900001d199e40000,0x75993900001d185a,0x400103025c900041,0x40270802e00829c2]) (q [0x67,0xfe400502424e9001,0xe0c04c6800016c13,0x6a001809095a4000,0x1e7ba00003c096,0xa4000040e3b90000,0x438ea4000070c7f,0x900141c023a80000,0x7025e90000000ede,0x400009c59f900000,0xa167e400001059e9]) Z Z) (N (q [0x141f01,0xea400007c2be9000,0xb701da400d07c07,0xe9002e0201ba4016,0x8080769003e1601e,0xa400000945e90000,0xf201ee40002c007e,0x90000b101fa40210,0x1407c9000a3a01f8,0x4506024074900780,0x501ea400e01407c9]) (q [0xa013f,0xe640004fc03b9010,0xe0400ea4002a1c03,0x9900320600ea402d,0x1803b100280600e,0xc4c0302403290038,0x600ea40011a403a,0x900100600ea42040,0x18032900100600ca,0x403800803a900044,0x800ea4003004ffa9]) (q [0xf18,0x6e400006461e9000,0xa1fe400000109,0xf100200c18564000,0xe061690000023ef,0xa40000206169000a,0xc1856400101461c,0x9000052087640000,0x14a5d9000052a176,0x40003b4a5d900000,0x26e7a4000001dbf9]) (q [0x220612,0x7a40005480d79000,0x32035e40000187d,0xf1000002697a4000,0x183be90004060ed,0xa40040183b690000,0x60eda40010500dc,0x20000025efa40000,0x1857e90000024e7a,0x4004018176900640,0x2035a400012017e9]) (q [0x241,0xfa400002025e9000,0x626e40000103b,0xe900004a044e8000,0x213579000408095,0xa40000bc3b790004,0x40eda400003c113,0xa0000a9045a80000,0x202569000008624e,0x4000021376900000,0x865de40002483a79]) (q [0xb240,0xfa40000e643e9000,0xab41fa400003047,0x9900000c1bf64000,0x1a1f900000c22e,0xe400005025f10000,0x14657c400504424f,0x900001122ee40050,0x1054f900003f155e,0x400002447f9001e0,0x911ee400002447b9]) Z Z) (N (q [0x7901,0xea40178200769000,0x4080ada404902006,0x6900101001da4000,0x202b6900f20801c,0xa402982007690004,0xc0af2400105007c,0x900041401f040002,0x2c07e900045101f2,0x400d02007690000f,0x6017a40000d81169]) (q [0x8b00,0xee400d0200339000,0x8013fea40002c003,0xb90000b100ee4021,0x140399000a3a00e,0xc450602403190038,0x500e64004014033,0x9080a0400e240040,0x14039908100500c6,0x4004014031998040,0x500e25a010140391]) (q [0x41302,0x72400007c27d9000,0x4130b76401400827,0xd900009109f6400a,0x180f7100680603d,0xa40040180f690818,0x603d240380080f6,0x9003e0603fa40070,0x4c0dd9001a13037a,0x400104c0dc900000,0xc305e4000008c1e9]) (q [0x4051f,0x74400281017c9003,0x40505f4401901417,0x59000a3e05f44000,0x1847b90000061bf,0xa40000021db90000,0x638ea400001859e,0x9001806105a40070,0x1841e9000c0912fa,0x400000283f900000,0x64c7a400681855e9]) (q [0x222,0xee40000097fe9000,0x4044bea400000905,0xe900a802096a4001,0x108ba9001402093,0xa40010482ae90000,0xf7017a40010488ba,0x900000271fa40000,0x6ff9000002646e,0x400000903e900000,0x264ee400000245f9]) (q [0xe511,0xee400010c47b9000,0xf526e40002e047,0xb900002384ee4000,0x29047b900001911e,0xe400003c6fb90000,0xa9fe400001047b,0x90000041bfa40000,0x271f900000f096e,0x400006425e900004,0x56b6e40000ee33e9]) Z Z) (N (q [0xad01,0xfa40010b807c9000,0x26d7a4000009b3,0xe900940201ea4000,0x12807a90000af01f,0xa400780807a900ba,0x201da403c00807a,0x900ee0201ea40002,0xa807e9005e030aba,0x40001b805e900000,0x2717a40000202be9]) (q [0x43b00,0xea40002a803b9000,0x43900ea420200452,0xa900014900ee4001,0x21403a900100400e,0xa401782003390810,0x400ca4049020023,0x900101000ce40040,0x10032900700800ca,0x4029820033900014,0xb044e403780803a9]) (q [0xf09,0xe6400006427d9001,0x413023e40000fc27,0x7900004909f64005,0x382799001c13027,0x6400503427b9001a,0x130876400684c09e,0x900001709be40070,0x4c2d99001a130b6e,0x401380827d900140,0x209f640000bc27d9]) (q [0x1c0520,0x74400d0144bd1000,0x5337640000143b,0x790004051d708001,0x1425c90000050ef,0x640010143b5900a6,0x802d480040143b5,0x90000050ed640010,0x14adc90004052074,0x400001457d900100,0x505d640190080b59]) (q [0x1712,0x2e400885849b9000,0x2d124e40000a059,0xf900001c317e4000,0x1e9ba0000008ff,0xe4000008ebe90000,0x24a6e400000825e,0x90000028eee40000,0x129b90000008e7e,0x4000002a9f900000,0x9cfe400000847b9]) (q [0x62,0xee40000019df9000,0x2e62e640000b99d,0xd9000031886a4000,0xc63de90000f03ae,0xa40002b8ebe90000,0x907e400000171f,0x9000000527e40000,0x3e19b900000f96ee,0x400003cc3b90000b,0x411ee40002e01fb9]) Z Z) (N (q [0x2e1101,0xbe400b82406e9003,0x81601fa40001a007,0xe9002e0e01ae4e04,0x85807a9005a0e01c,0xe4000058c9b9002e,0xd01aa510685807a,0x9005a0d01ca40000,0x3545a900501c01fa,0x400012807b900002,0xf0abe40010102ae9]) (q [0xf61c00,0xee40000200339008,0x82600ce401306403,0xa90000ad00ee4001,0xb8039900043100e,0xa400101003a90001,0x4c016e40002bc03b,0x900000233ee401f8,0x803a900043a00ea,0x400119c09a900001,0x900ee402e8080339]) (q [0x45103,0xd6400507c0fb9003,0xe0403fa400d07c0f,0x7900002b03fe000b,0x8080ef9003e1603e,0xe400000201f90000,0x1a615e400000265f,0x900d80503d65a070,0x140f5100100503d6,0x66010140f4968040,0x503d4400003c27d9]) (q [0x2d05,0xde40000026bf9000,0xdf05ee40000026d,0xf90000007c7e4000,0x25ff9000000846,0xe400000237f90000,0x8d7e400001533d,0x9000005417c40000,0x158d9900000538ee,0x400001459d9000a0,0xc105640000158fd9]) (q [0x2415,0x7e0000069bbf1000,0x17153e400005c38,0xfa000016167e4000,0x1a7f9000017103,0xe400b83812ba0000,0xe346e800705841b,0x900001712ae40048,0x584bb900002d12ce,0x40001982db9002e1,0x106ae800685855b9]) Z Z Z) (N (q [0x361c,0x5a40001e807e9000,0xf01ee4a0701006,0xa900920901fa4a07,0x2407a9001c090af,0xa4000028c9b90000,0x947e400000279f,0x900880d01fa40001,0xc07e9001e0d01ea,0x40000d02be928220,0xd01ea40088342be9]) (q [0x1643b00,0xea40558e403a9029,0x48500ea400016c03,0xb900000c33ee400a,0x1003b100b81400e,0xc40088fc03390000,0x1133ee510200452b,0x900008c00ee44048,0x452a940180900c6,0x4c02024032900380,0x400ea400e00453b9]) (q [0x99,0xfe400010c0ff9001,0xe0d03ee400503498,0xb900680403da400b,0x8380eb9002e0d03a,0xe4a010100ee9007e,0x203da40040100f6,0x9000008265e42060,0x100f4900041403d6,0x40010500f5100de0,0x203da400022c0f79]) (q [0x9b,0xfe40001dc17b9000,0x3905fa400012d9a,0xf900000405fa4006,0x1017c900001405f,0x6400005017d10000,0x5105f64000001ebf,0x900001a195e40190,0x1017690000327ade,0x40000c809790000f,0x8195e400005c16f9]) (q [0xaa,0xfe4000034f9f9000,0x30fe400003447,0xb900140d092a4000,0xd025e90000044c7,0xa400883425e90014,0xd156e400681055e,0x900000d4f7e40001,0x1049f900000f126e,0x400501048a900141,0x1126e400881049e9]) Z Z Z))
def p10u2d5:=f4 E 7 135 43 (N (N (q [0x2e0e0480d520,0x1c6801ea400002e,0x645c80000b4c9392,0xe110680d520000f4,0x1ea401281003948,0x78200729006e01,0x32920004140af04,0x9dc14e0800b87,0xc06a9002d0f80e53,0x4c100501d0400000,0x13adc800105031c1]) (q [0xf432e4,0x10c235c800000,0x27bb90000004a772,0x180911c6400001,0x2d0b480000020bb9]) Z Z Z Z Z Z) (q [0xa16007700,0x2c14fe0005c38,0x15c800b0b003b80,0x1e8b3f000b609,0xca4e0100229548,0x54820032904051d,0x7034c100500c44,0xdc14b88f0602,0x4070900007980f52,0x6c0f0646400d83,0x20ca4800b87006e9]) (q [0x3f0104e920,0x141f09e64000026,0x2bec000b80826d90,0x1f0985b32082806,0x3d0400002860b88,0x1030c149000f06,0xc23200320c18524,0x484f0800003,0xca5990000a714b32,0xcf00fe050700,0x80154800e01052e9]) (q [0x20a06f820,0xda0206524003cc2,0x7dc00002540ff80,0x3081ff0082804,0x3d06e0082807a08,0x50ac0fb800170f,0x81d72002c2b03ee0,0x10c1e13cc80001e,0x827d9140e0981132,0x4309f64005c1,0xc134c800b83426b9]) (q [0x168ae720,0x280405f04017028,0xbe0800101505c10,0x802b2ea2001005,0x19964014c0a1da88,0x28746659000802,0x8faa2000a3a05f04,0x1407c800401,0x8666900060e8ccd2,0x10061f58400500,0xc0be080001b42971]) (q [0x4252720,0x4a0ece4000010,0x239c800002247690,0x54876d2001004,0x199a40020667d348,0x3c3b3900040e,0x8ccd2003a333e9a4,0x82812e0800105,0x195c1000a0f84952,0x140415aa400005,0x640fc000005c56b9]) (q [0x121f3f00,0x1424156e000013c,0x24fc000005c58f90,0x734f72002e0e,0x102e4005c12255c8,0x1a04bb9001610,0x9770000017332e4,0x5a669c800b83,0x454b900170889172,0x2c24156e000005,0x862fc000000209b9]) (q [0xa0e049d20,0x2c31fe0002808,0x2c74800008047f80,0xf1008f70001e0c,0x104640000b620b48,0x29b0b9140e04,0x849520000204b7e0,0x5038082054800002,0x9ccb914040489552,0x142012ee000001,0x4865c800028041f8]))
def p10u2d6:=f4 E 6 15 35 (q [0x2e2,0x12ae05c482a5c04,0x2106661840e8ccc2,0xda020a5045c56075,0xc0784cc3980009a5,0x7b0001330f602826,0x2bcc0b87c2699130,0xb0af300414305045,0xc58015c370082941])
def p10u2d7:=f4 E 5 1 32 (L 0xb84c5698)
namespace Cp9u3d4
def R:=p0 B p9u3d4 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p9u3d4 i n:=f7 jc ok
theorem a0:Q 0 [0x20812810400480,0x249000000000,0x8a08208200b45d,0x4110800000000024,0x1040,0x1000000002080000,0x4102402000,0x804d1ed000000,0x8049000000200a,0xc100000004104802,0x8207300,0x8000000010090200,0x20812010000,0x201024020000,0x82048040000000]:=by decide +kernel
theorem a1:Q 16 [0x16094000,0x4020480400,0x200a00800000,0x22056008080002,0xac826081800000,0x1005600800000009,0x2d8280080000410,0x2d82800000004102,0x5020000000040100,0x92040000,0x20800000000,0x208240100000000,0x82401000000000,0x4812010020000410,0x8908204a00920140,0xa400010ac0240009]:=by decide +kernel
theorem a2:Q 32 [0x1141041040168ba,0x8221000000000212,0x2b004000001009a,0x3da7500000000802,0xb004000000011080,0xac1018000008040b,0x60a00000001040b6,0xa00000000050268,0xf60a00000009a3d8,0x3da08208268e6026,0x134116c03d800000,0xb00040268f690180,0x104502d20000,0x8201341100000,0x10401000000,0x1040b6082800000,0x1091000000,0x10800000000]:=by decide +kernel
theorem a3:R 48 11 (p [0x124000000000800a,0x80400,0x160a00000,0x49000000000,0x4d040000000005b,0x410816d043a6832,0x140a3da0002d800,0x16c1cc0012000000,0xb683a000000,0x48000000000,0x16c0410440000000])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d4
namespace Cp9u3d3
def R:=p0 B p9u3d3 p9u3d4 59 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p9u3d3 i n:=f7 Cp9u3d4.safe ok
theorem a0:Q 0 [0x10,0x800c003460204c0c,0xc040663002037101,0xb19881a0d068069a,0x341bbd00000058,0x80424920180640,0x6980a800068e0027,0x38005c0000,0x20000a48244060,0x190001405400d1c0,0x50000000000004,0x1410400be2000270,0xc00030007c0000,0x140c840000302401,0x400821812321141a,0x2b98fa4280306980,0xa8d86c06c8400004,0x8030140086010c89,0x10455444c14002e0,0x142a360361b0282,0x820821882924000,0x28a0ba555d,0x8a2aef9145082410,0x1453176176,0x50bb02a104a0004,0xe006340086000c89,0x104554449bea1400,0x1e00142a061b0c30,0x481201000000a298,0xbb0bb02801e05041,0x890812820092010,0xa04000560000b60,0x1230b9770c8f145c,0xbbc2828208208218,0x8292400000000028,0xa0ba555d8a2aef91,0x454102da00000014,0x5317617617605028,0x402480000000a298,0xbb0285d85d815040,0x9080000028a62ec2,0xec0a05001d080000,0x9180a00010c06448,0x208aa24df50aa00,0x1c0a15006c06c36]:=by decide +kernel
theorem a1:Q 16 [0x40042013e244,0x6004b8000a02,0xa00084128000340a,0x43224219083457,0x44d44851832000a8,0xc301491821a0001a,0x9000086010c8910,0x455444c14011e001,0x42a30029230c8401,0x2609000023c001b7,0x8870c88504138c2,0xb211248860c8d080,0x1fc618009e000000,0x8008292091018064,0x14054001fc00050,0x84000c0900014,0x86048432113315,0x5121460c8002a361,0x8600000001001056,0x491200001dc00ce0,0x2ec00ae000300,0x6302103208129200,0x1200000028a62cf0,0x1dc0a1a381414104,0x10410c4148020000,0x28a0ba550de,0x28a0bf91454102da,0x514c08e0,0x33804e0502840248,0xa2980fc0a,0x2f803e054102420,0x1200000028a62ec,0x2ec0a17605410242,0x28a603701,0x5c0a05013d080000,0x9180a00010c06448,0x4208aa24df50aa00,0x13c0a15006c30d04,0x82040d104742620d,0x24326ce22620248b,0x3e408f248bb901bc,0x9240441a0414a321,0x250426102b022b41,0x408e8d8aa36288d8,0xfe48aaa92954bbd]:=by decide +kernel
theorem a2:Q 32 [0x410401309888c,0x92406c83bc492589,0x9814324924881b00,0x318c001026256020,0x6a2401073892550c,0x40d036068181a003,0x460989031a0820e7,0x1004dc6e379e0f70,0xc61381381366086c,0x861aacd9c8641bf0,0xd86c920d79248041,0x209c09809c46036,0x4864962662920df4,0x2496492492442003,0x3460008e8c40351,0x210020d78ca64488,0x6c30341a01a6c4c6,0x201000104001041,0xa4808404d8000c4,0xc03200005b80,0x400040200492240,0x19e001808400060,0x420610000000,0x2084894000000030,0x108000108190803a,0xc620019e00002b73,0x1bd71884126c2b70,0x1986392288322119,0x51a10063802fc0d8,0x10082120912,0x210210300c80000,0x3900000578000000,0x4000049124042042,0x6600180c4000,0x14e000000100801,0x2492a480031c0c03,0x2000001800630300,0x1411435,0x440017e000060060,0x310000be06010800,0x2dc002102802140,0x3210153309ef1049,0x212850cb20015e15,0x64014e0564606305,0x410410431040201,0xe793dd3,0xe0e1e79e44f8a86,0x80018d000170010c,0x9086422662aa242,0x8c21000546186c30]:=by decide +kernel
theorem a3:Q 48 [0x1313,0x163428e2082009b8,0xdc64fc609871c098,0x4dc62086c31c3559,0xb390c84de1b0d924,0x25f249040208e84c,0x4c262466431c909,0xbc92086c8ac91086,0xc8240088340a5190,0x424a0ba1600b40a0,0xa12f5b2d1546c86c,0x554914b286f59208,0x2090040000000001,0xf14c24e1d617610,0x48020000000020e2,0x983bc721d6176050,0x400040091286,0xa000000030188000,0x47c0c0240900801,0x1fe29839c720,0x6785d81410422420,0x8128024805029000,0x42b0090002732f3,0xcf31c9731bd7cbbc,0x2a08128104004800,0x32c5306f8e411,0x70d1c0a000000020,0x828244a0008b8006,0x60210000210,0x320812010000000c,0xb14c1ae39031c0a0,0x3c0208014e10f96,0x822490480d908389,0x20b1332492492210,0x340005180c0a616,0xa10c850841fe2415,0x3220340d81a68181,0xa0034d00a7044d81,0xa08041fe02c02084,0x900000c042000000,0x1ee04800002000,0x4a09101808400050,0x1500000042094000,0x9c00c68010c02191,0x2208aa88937d4280,0x3dc0028546036186]:=by decide +kernel
theorem a4:Q 64 [0x442b1515,0xc158d041022ca2cc,0x55174446086c8668,0xac96132492492488,0x1b00361108c0011d,0xc8c3101000d9088,0x57c4886068341a30,0x680014104104124,0x144a000080000c2,0xe75cb8b75f385145,0x82490000400143a,0xe62c3ac3ac0a0580,0x2001008012492a,0x480055c00300c800,0xc000004d818240b,0x60a0000000283ff0,0xa387582ae0502820,0x845b05b4104012d8,0x5029002b00200b6,0x731453d93f31b,0xacc6f5c514515040,0xb690009000000141,0xff84dc3ac14f0281,0x4000001008012489,0xa780060210000,0x30000021032081cd,0x20000000283ff097,0x875817e050284e01,0x208e84d04e18c092,0x1ff50d90c7248843,0x6450436455412404,0x19a8d02083620282,0x6815816505141b29,0x2a90d8aa8b295252,0xad040208e8213098,0x1233238e487fe490,0x4364554884364124,0x418340a51904202,0x5b4ead8c4c528141,0x43feb65a2aa4b0d8,0xaa8a29564a012029,0xc742613042624851,0xd436471c92210d91,0x410d9158a2a24008,0x966a340821250426,0x102b02ca0a283651,0x486c564594a92956]:=by decide +kernel
theorem a5:Q 80 [0x753a00000025213b,0xdc35f0ffca652050,0x984e086bc411c634,0x1027026130984f06,0x608cb32433f19664,0x31c863e2accd9c9a,0x1df92530c66334e8,0x4c0c00000004a42,0x77b867e19794ca40,0xa08306810528c840,0x4b68268158165050,0xcbada4259525521b,0x15514b2a95295641,0xd0300000009484ef,0x70c7c3ff29948142,0xa08000002297b6,0xf70c3cc5c1df1770,0x504418d81052e284,0x94109840ac016828,0xa2c6a8a4362b22ca,0x5494b297f590800c,0x6800d4987d881303,0x301019a24010bb89,0x254cc40d031a0d03,0x340069b13194056,0x800011976dee60,0xe14785de2ee0a0ac,0x10c8208329120108,0x9080c0018000d65b,0x8ef66327e6bcf357,0x7850988260c410c6,0x3410c6130984dc09,0xc3426c98e77c10d3,0x6498b8cb3249838a,0xb324d3672431cc80,0x2b24130300001197,0x6dee62e16f837e2c,0xf828220d020a5190,0x92821308115ac0b2,0x8285bd6d212ca362,0x90d8ac8a595252ac,0x802b04060000232e,0xdbdcc1c26f0b3c5d,0xc150800c00346020,0x4c0cc040d4480216,0x7124aa1881a68069,0xa0d00d340068cec8,0xeb2f133b23acb853,0x853881a208e89141,0xa48409249215f924]:=by decide +kernel
theorem a6:Q 96 [0x82000000000,0xbdc18f9830eb1c8,0x5d81504090080000,0xdf8a61671c82,0x9e17605002a80082,0x1049240000000009,0x69d54b8a290fe451,0x4514000400000012,0x929a97875e0b083c,0x140a160a08000009,0x494d970e7c1632e0,0xa0500a72010e7880,0x4718180082a12520,0x38e0000,0x6020602010242001,0x200000a29857c1c7,0x2811e050b041041,0x8912208b7c20300,0x603006b2d96cb14,0x5359628b858238c4,0x1cc10518b8f27042,0x9c2994ca653c05b4,0xa7196648f1e32cc9,0x22f782b322f79a1d,0xf9268cbc2c028060,0x4a4a6cb8f1e0,0xb197050285808060,0x4a4a6cb8bde0,0xb0dfc140a8400d00,0x1460014c2d42190,0xa1086fc482a64406,0x9a00a6834034d006,0x68580500c000009,0x494d9717bc160ff8,0x2815144208208221,0xd051080000058000,0x12d25bbdcaeba699,0x69058a100e800000,0x12909dee1b78eb9,0x4ca40a0830636041,0x4b8a10141340ac33,0x6be2941451635495,0x486c554594a92956]:=by decide +kernel
theorem a7:R 112 7 (p [0x450,0x41041005a2ea0884,0x12a9739d,0xee5c5927c1cabb54,0x5010401000000001,0xd706de1870eb1c85,0xd814201024020000,0x1962985dc720ab,0x801e050410816d04,0x3a68320140a3da00,0x2d80016c1cc007b,0x659eef6637598e4b,0xcae47c2284010000,0x73c1af9830,0xeb1c85d814248100,0xf1c19f98,0xb0eb1c80ee054102,0xda05000000000506,0x5e16f0eb045c0a05])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp9u3d3
namespace Cp9u3d2
def R:=p0 B p9u3d2 p9u3d3 119 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p9u3d2 i n:=f7 Cp9u3d3.safe ok
theorem a0:Q 0 [0x86800,0x1380082190c891,0x1448950c54001510,0x8546030c6f26d21b,0xc1f3c9bc9a3bcd20,0xe840126090090000,0xcd32066822d851,0x59088d3922108542,0xb84200e7911d26bc,0x1f3cf3cf3c8df150,0x800181200048010c,0x8908642294dd5a25,0x44890c85400151b1,0xbc9b486f07cf2685,0xf379344bedaca3ff,0x1a3df726e3477e17,0x5c239d9b33dc9b8d,0x1748c366b379d496,0x1bd4064bc29bc88c,0x739a37c062caf5cd,0xe4d1ae68a6897000,0x5800100249201,0x806403180a800018,0xe00b700014e009f1,0x59494c47c19f058,0x1dd0801ec1201200,0x19a6442800067,0x15908908920c1910,0xaa00c7108c00a2ab,0x480e578a28a286fe,0x45150800240002a0,0x9002a8008128e622,0xa2480990aa2fc016,0xe30840180af10c22,0x8b2d3a8871450cfc,0x8a28a2a100030240,0x2400021812300044,0xcc544554183200a7,0x6c30c28a6d21b5,0xd8a29abb357628a8,0x4000048030240086,0x10c091045541a2b,0xa0b8027c0184230c,0x361453690d87f145,0x342f8a29a25f6d72,0xf1a3bde9a3bde9b,0xb52da0f1a3bd2335,0xe7bd3706c479a3bd,0x65786c43e5186f1a,0x3b41aed061fe59be,0x2394d1d9a3b34766,0x8ec04a0068c0d181,0xa30346420068c0d1,0x81a3014605306ad4,0x6d6a036b518606c,0xee0d81be06752c1,0x54a0d379069abb06,0x9a17c1a6f231a283,0x4d00e0d342b8c68a,0x84009c0000085065,0x1cc00040cc86109e,0x2480003008e150a8,0x28aad2035d8a28a,0x2aef914542094004,0xe000086032240104,0x5468ae89a8003718,0x320018618514da43,0x6bb1453576683f14,0x5420093048001b80,0x336982f0c819a,0x66005634c41240,0x630a8d801f000781,0x4511d26b5d88d762,0x8a235d8a2a100048,0x5412005500002,0x51cc454490132154,0x138007c42a803002,0xe28b2d3aaec51577,0xc8a28a2a10000120,0xc09002180030244,0x1155068ae82e000f,0x6108d8514da436,0xbb145357628a6807]:=by decide +kernel
theorem a1:Q 16 [0x5,0xb975c5cb5341f286,0xe50da0797d0dcbac,0x8cb72384fbb0d96e,0x572396e61b94064b,0x19ff0da2f5c586e,0x67a92c367de37bd7,0xd496f1f50d8ec367,0xbc361b0dd6f0d8ed,0x812609c40000188,0xca15840089312c6,0x7189c910c01ec0c0,0x660f6150051446eb,0x4de2d06eb41bac51,0x45150d0000027000,0x430191222892862,0xa0000f6150061851,0x4d7586f16ebe4514,0x5145150804ac1201,0x200000640cc0cc04,0x45618c469c91084,0x2a0678420014511b,0xacd78b41bad06eb1,0x4514542000604800,0x1200030242180899,0x362689512240cc2a,0xa8d8514d7586f,0x16ebe45145145140,0x1001080f3891,0x1803be000a80,0xa800434f292997f8,0xeb875e2ed0825000,0x682400864484321,0x68ae89a89123064,0x15186049230359,0x66d21bc1957759bc,0x9abb345434000341,0x200010c021912208,0xaa8898a8073c00a8,0x54600924618d33e6,0xd21b2ee53dd66f26,0xaecd1508024c1200,0xe780036e138e19,0x10a0827185642249,0x10c191a100df8c30,0x6bccbb2f77480cb,0x780f90193f0eebb1,0x18a0000008008292,0x910180640540540,0x6fc001500011972,0x92996786de13781b,0xd080018120004801,0xc09086422662aa2,0x448c19000546c30c,0x6b2cda4378325eeb,0x379357668a840000,0x48c0900008603224,0x210455126fa89500,0x35e150a803618635,0x966d21b2be49dd66,0xf268a68070683532,0xd06e1a706834c6cb,0x18de420c1a0d7d99,0xf18d150801a30005,0x181a30298356a10c,0x300dad41b0cb8905,0x5283618f068341a6,0xf20d34838c0d0683,0x41b85069a61e5669,0x7f34c78336a6fb35,0xf65dcdf5f6680e13,0xa0deb9ac341cad06,0xf5e56c37d9a03258,0xcb7a0cb3c6f9180,0xff6f1c068345a0f0,0x6239980c96831da0,0xcafbecc6fbe2e831,0xd805391d62570ab8,0xe60853c0b0a38d04,0x1875cdd8e608285,0x9cdd811c0194c073,0x92980ca65329ea05,0x2980c1ae7203e600,0xc064fe20e13782e4,0xf1608c068b9cc25f,0xdc9f15e08f9e60b,0x93c3611f8030191,0x7868a2a100270000,0x3141945b0821033,0x127890f922000180,0xcc4215039e44749a,0xf07cf3cf3cf23fc5]:=by decide +kernel
theorem a2:Q 32 [0x8a3151a0d,0x410224a2cc45c72,0xd051821b1992c264,0x5df09d22b2491594,0xd25bbdeab9f5b2f4,0xd34d2a8a9400d180,0xc0001d0ca15845b0,0x8006c6445be24830,0x341b80340a6941de,0xd0fbae9a69a69a4d,0x151031b041045518,0xaa22b74446092492,0x1b16bcd1592c8492,0x1c9249ac7739def5,0xc5eab3cbfe0f55d8,0xc542018d0018c47,0x46203289080115f8,0x363224430068181a,0xd18dd580636588e,0xf683f1663c198d63,0xa0d761b15d120634,0x115f8820759655b8,0x6632eba198ec1348,0x618e130d36454f24,0x8a5e49143b2d677b,0x1aaf019ff0196f1,0x1ebb358a888a8d06,0x820811251662a8da,0x222cc10d90c96132,0x2a784e92c9249356,0x59cef7aa9fd71659,0xf07acaf018a8400d,0x180c00102619180c,0xc040036422297122,0x68341b81a007db2,0xc477b3ef8b41a8f4,0x1e0d06bb0d8b9978,0x77ac77c3b31b2f0e,0xcdbff8766f07c3bd,0x4e703c6e371a3bd5,0x30da8737505e3477,0xaa7f35f6aca68ecc,0x69dcd34d1d9a3b34,0x7668ed0800004a09,0x2a8900200b0158,0xaaa9bc4922182671,0x82a0924000014595,0xd7ae2c515d7c8a28,0xa2c0000020100241,0x4290012b81804d8,0xc000300c81058,0x8bca683e157897e0,0xa82b005412000005,0x5001025322092426,0x24c0001248030c46,0xa8a2ca89f540e28,0xa51f914514542010,0x30484ae000000db8,0x527805809b0836c0,0x564224910c211a10,0x1238c3008dc51776,0xf7c067fc06eb0193,0xf1451454200a8240,0x24000b448011c,0xc02c4562a2491423,0x846c00108c15145,0x96cbeb8b14526fc8,0xa28a280000020000,0x2491201502100247,0xc042001801058,0x87ca67de23f84be0,0xa840012005412000,0x154002462108a890,0x997d50c802371b0c,0x21184200a2ca85f5,0x3de28a47f9145145,0x2d96f575cb5345f2,0x86e50da279690dcb,0xab0cb72301c27959,0x6e56f39693d96c06,0x4b01bdf0da2f5b2e,0x1b75eb5bc3687e37,0xd3a92f9b80c37486,0xd0b86c061ba43723]:=by decide +kernel
theorem a3:Q 48 [0x2100048,0x541200550011c,0xc129911512484c84,0x70e360155401842,0x155451655cfaa9f1,0x4536fc8a28a2a081,0x210009000019785b,0xf14b86fe12386ee0,0x53a100001200c090,0x218043224411551,0x131501bb80150a8d,0x80d86c6b273690da,0x8f47eeb379357668,0xb045445402e08208,0x8c5514daadbe5a0a,0x20a324934661b1b3,0xcd158cab24926b4f,0x2f8ee28a28a69f91,0x45145420068068c0,0x2d0b519326c4c2,0xb511af8360ac410,0x603034606834d00c,0x74b2d9628a636598,0xd9628a28a05b044d,0x81a011af8802c000,0x8490003009300000,0xd3c09494d43c6a,0xf05865e0a8630085,0x90c824000018a646,0x2800a3312620920c,0x1263064000014556,0x94da7f14514531fc,0x8a2a1a0006341a09,0x86048c021113,0x1511550609301a78,0x30c301453690da7,0x714534779a41c516,0x89365a38563220c,0x608212eb31d8e94e,0xdb6d9a3334661a6c,0x8cde49197c8c7e46,0x5d2cb65b8d9f8a2b,0x2d9628a28b042463,0x1510418c08928b31,0x171c741441461b19,0x9a2b233784e9a492,0x49ad2cb658a28a2b,0x2f9145145822a318,0xa882083145945988,0xc741441461b199a2,0xb24915d24926b4b2,0xd9628a28acbe4514,0x5150801a30340000,0xb432b50b508206c6,0x4465e20830341b86,0x32e941b2c51506,0xc9d06cb145145420,0x68c0d000185a32d,0x42d42081b19118f8,0x820c0d180370063a,0x596cb1453199f31b,0x2c51451514463608,0x2088c55115aac5e3,0xa0a3049248ac3630,0xf9a2b2584c92494d,0x25bbdeaebd583d34,0xd34aa2a58c031a00,0x1d08b63264d8984,0x8bfc1b21124180,0x68c0d181a0534f4,0xef68bdd74d34d34d,0x268aebb05634117f,0x882084bacc763a13,0x7609a331931e4e33,0xd3645df24322df8,0x6392534c27bd80d7,0xb80defd34d3488c5]:=by decide +kernel
theorem a4:R 64 8 (p [0xa0,0x8208208620a40100,0x55b782d8b,0xaaedd54de79c87aa,0x13c209040000001b,0x3861f16b875e1338,0x3be023a10004e000,0xaca005500102462,0x20924265f5420003,0x6006108c15145958,0x3eab3c514ebf228a,0x28a8412800138018,0xd002180432244115,0x51126fa8901d3801,0x50a8c06c30c6b2cd,0xa436b1d2fbacde4d,0x7e68a1204804000,0xd7c2ff8afc3970,0x95c3a700dc104224,0x204a080248040281,0x15800004804e6,0x8f95bc2e7e149f8e,0x3e05e8400072e001,0x824010a01908429,0x985e788249094d30,0xcb20071e156406fe,0x196460636aecff76,0xbdc06abc06eb01f2,0x33d7623150409481,0x1200003370bbe2,0xa70e3c38706fc0c7])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp9u3d2
namespace Cp9u3d1
def R:=p0 B p9u3d1 p9u3d2 72 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p9u3d1 i n:=f7 Cp9u3d2.safe ok
theorem a0:R 0 15 (p [0x21002700,0x2141947300210,0x3321851f8920000c,0x11b8c210153cea99,0x70196f549faa8bc6,0xb8875413a104a002,0x7000043019121082,0x2a345744d4010f8c,0x19006030c69df34c,0x786cb39371ee68cf,0x35139a07d08024c1,0x20043e00000cda68,0x5c32066801984158,0xd31049060c8d8040,0xe01f73ae6fc4661c,0xd657c4683c4649c4,0x62fc2f81742007b0,0x4804800000669910,0xa0022dc564224224,0x83064040e15c02a6,0xdd52fe032aea9ff5,0x48f8b70eea857420,0x60480480004302,0x460108998a88aa83,0x6403ee00d8d34e6,0x9770d94f22e39cd3,0xde68af3423ef77a4,0xb0c951aa79f7a69d,0xfdee1def49ca82cd,0xdb6f754d54ded713,0x9464e4cd3af95dea,0xa73f1bbd34e3ef77,0xa3ba7b651c5144ff,0x228ac351e4e97a57,0x898efd1dfa8b51e8,0xbfdbce473361a2cd,0xf8ecdb8ecd78ecd3,0x8eccf8ec76cba596,0xcb14565f228a28b2,0x3a9997f4c7fa3bf4,0x77e92d47a2ff6f39,0x1b0d868b30e3b2fe,0xc3258ecbbadf458e,0xc774d35def641dd7,0x4d34d2b9c5a9fa5b,0xfd2cfe8efd1dfa4b,0x51e8b618ee463bf5,0x1657c7655d864b1d,0x94fb992c763b28ec,0xb5cf7b1ff8b12f83,0x6ebb54e282d501a,0xaa93f56a64dd5955,0x9497aa4301aaa92c,0x16c31188e505cb73,0x5516a92c064bd4d7,0xa80f52580f372a2c,0x4649e579aa47e522,0xe0399aa8b97d9487,0x8a2cdf20f3bc7f88,0xfe4516a753c9b671,0xef5378ec3c77d4c9,0x68b45a2de7235bec,0x345e6e3bc6f2592d,0xe639c964b998df14,0x575bad53e2dd7c8a,0x28a2edaca35f1a33,0xf54cdc68c7c43d70,0x8e766ccf30cdc6cc,0xf48c366b3627a92c,0x37a80c97a466a2c4,0x62fcd16e0325ca97,0xcd799a2bcdf4d14e,0x27d9739e982e25c4,0x7bac17aeea753c9b,0x6710f5378ec3c3fd,0x4c968b45fede7235,0xbec345e6e3bc6f25,0x92de61dc964b9986,0xfe795cf4aa7c1f3c,0xf3c867176249571b,0xb7b887bdc43272a0,0xb376f730f7b886a8,0xf6b946492f28c92,0x59a17f7aa8579427,0x9243de9a11cd07e6,0xccc514774f6c1b8a,0x282fe6a6432590c1,0x390c0f90fd2192c8,0x68bfdbce47e90d17,0x9b51b9f5192de605,0xc0790c03ccc51573,0xd2bb5d8a2aef9145])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (s a0)
end Cp9u3d1
namespace Cp9u3d0
def R:=p0 B p9u3d0 p9u3d1 15 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p9u3d0 i n:=f7 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x2a643,0x2590c3b90c3790fd,0x2192c868bfdbce47,0xeb0d179b519d7519,0x2de619fd0bfe8570,0x9e11c8f83f1be0dc,0x1782703e05c07807])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬c2 full b4 (b7.s1 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R:=p0 B p10u2d7 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d7 i n:=f7 jc ok
theorem a0:R 0 1 0x1d=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R:=p0 B p10u2d6 p10u2d7 1 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d6 i n:=f7 Cp10u2d7.safe ok
theorem a0:R 0 15 (p [0x1f34e820a4,0x8a4410407e5baeba,0x380fcb041051041])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (s a0)
end Cp10u2d6
namespace Cp10u2d5
def R:=p0 B p10u2d5 p10u2d6 15 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d5 i n:=f7 Cp10u2d6.safe ok
theorem a0:Q 0 [0x12291,0x48a45245249248a4,0x9248148a49249028,0x149248140a490292,0x480382122803a492,0x4524920522924920,0x5229248156b48a39,0xa05029229248a492]:=by decide +kernel
theorem a1:Q 16 [0x900f01ff,0x381820140a408201,0x451441053a8a4410,0x8824820a49240a24,0xa282682681492480,0x3a49245240a48145,0x248149248149240a]:=by decide +kernel
theorem a2:Q 32 [0x2281408208208,0x2f05f4b03e87e969,0x304e8827040fa492,0x49202e92405d2492,0x4901749249249249,0x244142b041052492]:=by decide +kernel
theorem a3:Q 48 [0x922,0x82ba49240a4920ae,0x11f960fc1ba6c149,0x2492480ba46dc17f,0x2dd04138213c2781,0xff98211c1fba0837,0x75140a04ee8209c1]:=by decide +kernel
theorem a4:Q 64 [0x48149249248a4,0x9249029029020ab5,0x828a49240aada451,0x2924900024020082,0xa49240000249205,0x24810414924920e8,0x900000024924,0x9240a49249249057]:=by decide +kernel
theorem a5:Q 80 [0x2481492482,0x9a4924902924914,0x9040a40829229218,0xa052492001031480,0x22120310000ce8,0x209a492001000000,0x200002fa41229249,0x2450574924802914,0x9249d492492a5a1f,0x490292492489f84f]:=by decide +kernel
theorem a6:Q 96 [0xd,0xb9b7403dd81ba83b,0xa45d41dd02910eed,0x7d27524922920de1,0xbc379b74e8292492]:=by decide +kernel
theorem a7:Q 112 [0x2be7f34824134924,0x9140205241245249,0x148fcdd093a9248a,0x77e7f309d49a38af]:=by decide +kernel
theorem a8:R 128 7 (p [0x1d40008800048a4,0x9229228ba8a09a45,0x10410824924e8292])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp10u2d5
namespace Cp10u2d4
def R:=p0 B p10u2d4 p10u2d5 135 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d4 i n:=f7 Cp10u2d5.safe ok
theorem a0:Q 0 [0x8202182088,0x90012008184,0x5228a25044228021,0xac82000000000,0x4102402020000924,0x4a08200a15841120,0xa008482000210000,0x4000082112102504,0x12402b2408010ac,0xc7e000480010000,0x120007041050205,0x50ac10414802816,0x8020004801000ac0,0x1000000010042200,0x820480400,0x1040940820004,0x8000090240000000]:=by decide +kernel
theorem a1:Q 16 [0x2412000000000082,0x2400000504104,0x4849004020100008,0x92080000048,0x4100000090,0x8005640100000,0x10042200000,0x4104010000f00,0x82008000010,0x4802001030000280,0x38028000011001,0x900200a0820,0x4a09240804560100,0x640000248120021d,0x1209108a0824110,0x800600000000204,0x9042001409040201]:=by decide +kernel
theorem a2:Q 32 [0x4800000,0x7b092451a5800000,0x10402040200010,0x4812810400,0x4801001248941040,0x147300ab5844a080,0x2820002002400000,0x1000104224208128,0x24a050290000170,0xad60004a44105022,0x5fa2814730423e30,0x4104104140814105,0x5ac1573d10410520,0xa05a5e304024000,0x10412008000000,0x4120080000000,0x240900801000020,0x844841025004900a,0x520000856012000,0x4a08128104004800,0x2001080000000]:=by decide +kernel
theorem a3:Q 48 [0x12188490490,0x29149248448140b4,0x100908000140b08,0x20802d0448040201,0x3980000002c00016,0xa0010503e301044,0x1250440009c00000,0x104094010001f,0x2009c200,0x803e080000004102,0x5004000000001008,0x2401000000000082,0x4010000000024094,0x1209020024000,0x92080001200000,0x4400002400100,0x1208140820000001,0x240940104204a012]:=by decide +kernel
theorem a4:Q 64 [0x28208204a44a4080,0x49008ac000200900,0x2410022d80404f0,0x8200010b68,0x40002080001041,0x28204a00cc700a05,0x2000242158048001,0x2000002023801000,0x1042242080248,0x502810000856012,0x48208531c2081,0x2802814800090ae7,0x8048001212048041,0x41200485602000b,0x818fd000100fc000,0x370090100802080,0x4800038208,0x410401ba00a81a40,0x8052604c7000000b,0xc800bd2492048201,0x208020a4800802,0x4bf00909244a,0x5040142b08900a4,0x7341028020a15820,0x8208ac1451408ad0,0x28144142b05022b4,0xedcf48828a49256b]:=by decide +kernel
theorem a5:Q 80 [0x1,0x24012b409480200,0xae0120001000040,0x204a008000000002,0x812802000020000,0x1008120100200008,0x2013d00400000000,0xa08208248620804,0x200010000002090,0x1041008e8020,0x8204a008,0x100812802,0x8204a00,0x8000000002090040,0x100000140002,0x4000100a040a0828,0x560807e810500812,0x100000049244841,0x40142b089401052]:=by decide +kernel
theorem a6:Q 96 [0x282217d104140e,0x20a2910fe0020b05,0x10e014510443a40,0x49029038828a041,0x25221dc004905041,0x4410404100fe83a,0x4e000de000000,0xfe0a008770820,0x90040007c00ce000,0x201bc0051019,0xc000000228628208,0x1291402f844222b0,0x138188d80000242,0xf804105041040948,0xa00804022b000f80,0x3600000905041041,0x2401008ac0200d80,0x10020824010,0x200000000090000,0x5000002c14100000]:=by decide +kernel
theorem a7:Q 112 [0x208410410,0x4856281582010000,0x3d848028020,0x410480200,0x20e80000,0x48045008849229,0x109108841209248a,0x4924822010000280,0x1041100803000,0x290090052008,0x12000020824822,0x120000000008124,0x200a048211041041]:=by decide +kernel
theorem a8:Q 128 [0x1241268000,0x490280498,0x14000000bc3a1,0x101101258a405380,0x40427d1082041492,0x25240a0010109f08,0x200a002205380000,0x8000220000004,0x808000200820013e,0x144841049204,0x201158000400001,0x2080920504812002,0x29205040814105,0x41025c14082082,0x8102820820478208,0x10004b800011e00]:=by decide +kernel
theorem a9:Q 144 [0x1040541,0x1008000028000002,0x4014802001880000,0x1040541100800000,0x10480200000000,0x800084000000000,0x2081000c4000048,0x10410420994505,0x292000820,0x800001200041004,0x90002401000,0x400010480a740102,0x5c00000000000004,0x811e00000000409,0x120400002400004,0x8000001000000fc0,0x18802bc04810001d,0x3000006202482401,0x2bc000000037012]:=by decide +kernel
theorem a10:Q 160 [0x1040,0xac904c0c06000002,0x90000c000104130,0xc0001008200000,0x1880a0201000002,0xa4130300000100,0x420000000cb2ea00,0xac10180000000010,0x4100000000104120,0x800000000001040,0x9401000240000000,0x820900400000000,0x40204a00800000,0x2090040000000]:=by decide +kernel
theorem a11:Q 176 [0x41354b0000020,0x1240000001409100,0x401482600002,0x8400c000020826,0x6000012052040c0,0xb1800228a213,0x4422882885826114,0x1304278048041340,0x80ac01000000052,0x7020140a0084134,0x8808149243241048,0x1092056086410402,0x691201089080c000,0x24320082920802b,0x2080000002080000]:=by decide +kernel
theorem a12:Q 192 [0x20502083,0x8140065223004009,0x820829038100a050,0x48808260d6c18804,0xc000000200a08000,0x2056400c00401,0x4130300000128084,0x1303000002fc008a,0x2884d14414505826,0x9100a098213c8209,0xb2304020980820c8,0x4c04d04c04004000,0x140564084c0c0000,0xbf00a40e0402814,0x1106b612288c1108,0x14924324104c8213,0x920560864104130,0x9a448045b8448400,0x18001219040820a2,0x924884d109822c68,0xa213ad82110cd2c1]:=by decide +kernel
theorem a13:Q 208 [0x100564101800,0x420282000c0,0x1080ac82000,0x20684229248108,0xa08003000018800,0x84056410000000,0x29028028140109d4,0x4124040820a49005,0x486410089408492,0x4900824e8492190c,0x8209965029300e08,0x9080c00180000000,0x75000200000b00ac,0x1040d41d408c7008,0x448406000c060012,0x4145149a05028140,0xa04940a65228115a,0x44a4902903810134,0x8a242450082608b7,0x410410890812820,0x48201408000ac200,0x240250040408292]:=by decide +kernel
theorem a14:Q 224 [0x653a9,0x2b04320820ca448,0x422420300060000,0x1158040001219049,0x24804300202b2741,0x60060000310000,0x8005641000000008,0x80ac9d040000002,0x80ac010000204102,0x5040000000210140,0x30002801590400,0x102817490420,0x5d04104260a0202b,0x400c00000bf5015,0x8020000200a08000,0x200ac82000000]:=by decide +kernel
theorem a15:Q 240 [0x4015,0x9040000001010159,0x40000001080ac82,0x10c104082,0x1435c0006000188,0x868802080001,0x880090056c208105,0x10001630040c0005,0x6c248a49a4400000,0x2c6022e828839148,0xa21104268a74148a,0x25045044028ba9dc,0xba0a2e848328009,0x8431098280cf0300,0x451751443a8,0x821101308828a2e8,0x288451051435c2c1,0x30ea208286782ee0,0x14000984d119e00]:=by decide +kernel
theorem a16:Q 256 [0x40159040,0x31000010c91000,0x18001222a2010730,0x51040459f1828828,0x20564bc680c00000,0x40048a081c080400,0x9a44000a28205609,0x180000080037c20,0xac8203000000008,0x56410000000080,0x80ac9d0400000000,0x8208000000200a08,0x2808040000]:=by decide +kernel
theorem a17:Q 272 [0x802000001800,0x8005040208141200,0xc00002050051203,0xa88c000410410514,0x8a41109075d4524b,0x245203bc14820864,0x3bc3a004c04c2639,0xd25920502b240260,0xa43041049201080a,0xc0100000005640c9,0x5248a205600a03,0xac10c82083,0x291201089000c001,0x80001410041f1840,0x2b2080006200000]:=by decide +kernel
theorem a18:Q 288 [0x1240821001281a4,0x208028200000048,0xba91742280000001,0x17490441443c10b2,0x4024882945280510,0x7489492480753243,0xd21fe43c83a0083a,0x7b8ffa18f71cf6,0xdbd7c6fd0c208141,0x400450012280]:=by decide +kernel
theorem a19:Q 304 [0x12409fa4920104,0x893849204dd24824,0x90090c8009128040,0x828a22b40a050281,0x40a24140a7523882,0x8a44bd2482209f80,0x26e00c00008210,0x41041100a0402000,0x120120028128149,0x209225e082112104,0x941198e01408040,0xa480480480480,0x8800004801204a13,0x1c1492412002053a,0x893a492052103040,0x51a5808549041d0,0x920814ea23e92481,0x5081828028d2e96,0x9249028129028148,0x249028240814b412]:=by decide +kernel
theorem a20:Q 320 [0x2000517f49249d2,0xeea3782080418de8,0x98deca2be92b4b79,0x67457c149328bb19,0xd360804225944240,0x145103000000ab80,0x53c04b200e401090,0x2180408c100000,0x900000000000,0xab80014748641049,0x2490480483299090,0x48000a4924804400,0xa38030048053c00,0x1204a051d2492412]:=by decide +kernel
theorem a21:Q 336 [0x82eba8140a0502,0x85c5028140a35e8d,0x2d249248100132e9,0x24e99f40105d4920,0x14ea49245fd3a81,0xbae9cd1a7a5a20,0xbae9cc148baebae9,0x9f75140a2ef19c13,0x3ee84cb29228bb82,0x65d24104ea29d093,0xa03ae98f30ee8202,0x259e968ba898f042,0x513982be8a48a26,0x1d15f4237a290209,0x774414080ea9fe92]:=by decide +kernel
theorem a22:Q 352 [0x7401880074c0092,0x7547f7412ee09c74,0x9048049275d4978c,0xe3d0eefd0e866ded,0xa196fa1df7a1a6ed,0xa1828ba09bf44167,0x4df84d22be81b74,0x8a492010a1225009,0x248a431410082412,0x4920100400904b00,0x7008160108048105,0x2134991584578c1,0x480486010230400c,0x900048641,0x2092492052410e98,0x2078c249049d4e82,0x8100a32f4b40a48a]:=by decide +kernel
theorem a23:Q 368 [0x4004080,0x9275240197477,0xd040141040828140,0xc7f04140a2414810,0xe40ac4240008045,0x145148a28a22b469,0x44144dfa2020ea26,0x3d10110410502810,0x5da5020928137e08,0x2018740a24004140,0xa008281486412092,0x4917f40a01023008,0x180000001200050,0xc000010000000480,0x10000001d7000010,0x408000000055c000,0x821040eba0804fa6,0x81008400e9800e78,0x29b804008249208,0x200a000180000000]:=by decide +kernel
theorem a24:Q 384 [0x10a4,0x588410493a92,0xd7a3de10010000,0x188002490c524004,0x8940245108161041,0x44161d051080c01,0xec6348009f80000e,0x8000c4000004dc10,0x8608004644000600,0x1402211093,0x75c002b00049,0x14404c000a780003,0x9e1209005a090492,0x490c824124924ea4,0xd3a3ceed28a33e1,0x14522918fe8848a2,0x8a4082100b108201,0x2400400028009000]:=by decide +kernel
theorem a25:Q 400 [0x20,0x80a1100800014000,0x10248210050241,0x8820820a4090080,0x49225041040,0x156b089412490400,0x400000000000410,0x8908204a00920140,0xa040000b58048009,0x2400083ee00001ff,0x90010502050415,0x6b041f7408290050,0x2d00400000024102,0x5020800120000008,0x2080200000000080,0x4080000000820400,0x48120000001,0x10000028009000]:=by decide +kernel
theorem a26:Q 416 [0x9042e00000000010,0x400000000000800,0x83c0002080000,0x4000000000924,0x800000000208200,0x8000000002080200,0x20102000000,0x1048021038000000,0xff800000220000,0x4800000a082081,0x2924080403030002,0xc000000925240900,0x101249000200000f,0xb800f60207091088]:=by decide +kernel
theorem a27:Q 432 [0x24,0x1240000001209200,0x410000000a00,0x4000102402000000,0x9208208028201049,0x201081d09805b000,0x40b60244e8,0x20b69640002b600,0x2400082102da0,0x821f41d40a051ed0,0x16c00730024814,0x92405455c58c20f0,0x283fe10008000000,0x4120800000000004,0x1025004000000000,0x2090080000000010,0xba080a1003100000,0x2080231000000000]:=by decide +kernel
theorem a28:Q 448 [0x82,0x8fd020000001204,0x100000008dc00102,0x28229ba208281088,0x208a082082124080,0x1204000000,0x907504c0000002,0x800000014104160,0x83a9004020000000,0xa08641041309a,0x4480402000000064,0x8041049240011d01,0x3000000013a80450,0x7421117a093a0000,0x10410040412410]:=by decide +kernel
theorem a29:Q 464 [0x3a082082cd299,0x4ca8de014824e8ac,0xb20f60a09a39b201,0x64564109a4914884,0xc00000821016404c,0x260000000001020a,0xb5820a4924055481,0x7e11b81426708040,0x9408200048000012,0x4104100500512020,0x92010a1080261300,0xb60000000000ab5a,0x451cd2480a88b709,0x7c24f02802e102d8,0x92ba0082da59000,0xad8012780002400,0x280410816d04123a,0x41300a051ed00000,0x5b07300e60208104,0x2052401680,0x2946f4920920904d,0x78c0000000000010,0x480080000000011f,0xa080a902003d8000]:=by decide +kernel
theorem a30:Q 480 [0x410046200,0x1800000000020802,0x31000c0000000000,0x8201100b000000,0x2310000,0x148104a04029,0x2040202080200000,0x8a0820816100,0x5a2ea08840000000,0x2080200000000,0x4002310000000120,0x4000000009208100,0x4ce000504104,0x1228a40115840000,0x4802c84d04c0,0x24820420824,0x200409809800000,0x2000200000005]:=by decide +kernel
theorem a31:Q 496 [0x20802310,0x8200,0x8c40000000000082,0x8c400000000020,0x8020000000,0x2000004ee000,0x49004000000041,0xe00008210413ba08,0x2814b900d370000,0x501378005e40081,0x1800053700000204,0x1071080290041052,0x411410811814902,0x8021004000000000,0x1080290042012040,0x3100000148118a0,0x4605240a00801041,0xd188000c00000000]:=by decide +kernel
theorem a32:Q 512 [0x81,0x40a480aa909fc0a0,0xf81420a1c04e84f,0xe00000000b6e01b7,0x104011880800000,0x40201201000000,0x12028040000002,0x86480080000011f,0x800042e1000ac820,0x1040118,0x8000000000000481,0x8c400000000000,0x82008c4000000000,0x20e8000000000010,0x400000000004100,0x11b8000002080,0x2310000000000020,0x8023100000000001,0x401188000000000]:=by decide +kernel
theorem a33:Q 528 [0x20010000,0x8004000000200104,0x2492402402412,0x4804920814100500,0x8244a410c0204600,0x800000b000048012,0x49048042a0912824,0x9025249209205229,0x202aa429702853e0,0x54829f10140b4010,0x900000104205b41,0xe9a0c805028f680,0xb60005b0730024,0x9011bee3a51e9049,0x20a5d24814924925,0x3fce3a0a5d20e800,0x200a07c,0x74b51e9028149202,0x9bfa428702804e05]:=by decide +kernel
theorem a34:Q 544 [0x8,0x40b612d740105b09,0x6400016f80000012,0x418816e0096b8,0x4020424000012008,0xa4d3a8140a06451,0x26a014b722895e44,0x913a59e920410816,0xd043a68320140ac7,0xb0002d80016c73f0,0x1cc158219041065,0x2240208b82030180,0xc0008a2056820874,0xd044320a209cd000,0x56c127302b600010,0x48105200015b0004,0x9e00000103a16384,0xc000000000825b08,0x20afd074025b40a3,0xda0002d80016c1cc,0x94002bf0020102,0x3980072c208,0x4ff0148224792401,0xf897e02b7000013,0x40f68213fd041309,0x8099ed10984d9ec0,0x3d80580000010420,0x84bf40e6826d0281,0x680201cc000e6000,0x5b00000800001578,0x9229202a3ae2c61,0x3b8142af48149202,0xa39e2c615384de05]:=by decide +kernel
theorem a35:Q 560 [0x20812802000000,0x1245240208200a15,0x8448282052050432,0x8265948900e00e0,0xc0018001204208,0x200a080482492092,0x492480a97f85ee05,0x13c0a8000008640,0x400000000042010,0x420000800e80207,0x42f70980016c0010,0xe8503a026000,0x12492490152ef,0xb1c0a023815d492,0x492480a88c70b9c2,0xdf02814104908908,0x204e00920140ac80,0x215804800120a4,0x9843208265948900,0xe049c10180030000,0x208531c208128024,0x805029000215f201,0x20004a05b01020b6,0x810000025f000009,0x2082da05b4102,0xdf4c3a0140a3da00,0x2d80016c1cc0073]:=by decide +kernel
theorem a36:Q 576 [0x20,0x159040000001021,0x4902924820a02b0,0x7400000100812002,0x4ce00080409,0x80000004015802,0x42220921101,0x4f80000005829200,0x828820a040a0,0x820a15820828400a,0xc010000004020480,0x4000000208020000,0x4002b2080000,0x20812802000000,0x8405641000000,0x10401000000000]:=by decide +kernel
theorem a37:Q 592 [0x2821904320c7d,0x2240201000001606,0x1b0198f8758b8282,0x1904107522402010,0x16061b00030f,0x4030f48105249202,0xaa43070280ae0500,0x2408008030000,0x100812902,0x83a97fa,0x800000004020480,0x4000000200159040,0x1d410410405,0x6eba83a1d0000000,0x200100000000,0x829d04104128100a,0x4010400002060000,0x10752ef410000000]:=by decide +kernel
theorem a38:Q 608 [0x6ef,0xf3a1b17b6877ddb7,0xa29145040815200b,0x28a28248a2c9d101,0xd441011050b48ef6,0xce288715b3a0940c,0x21ce082964ea0424,0xd7c1042010281010,0x2082a069d4084d5c,0x1042c02208208053,0xa85a5a78a1fdab8a,0x9142d2d1c56be1dc,0x56aff309a019fa28,0x208200b40168b4f4,0x11080001631c4001,0x9b800b0d3c175168,0xe19fa2820820802d,0x1750442000058c71,0x65e00419b8451,0xcbc000002b27a58,0xf8a17c564ea3fb17]:=by decide +kernel
theorem a39:Q 624 [0x2,0x4824104124900dfd,0x90401000000000,0xc4ef8413a8240000,0x50410409c8a,0x805022b014f803,0x600000940a20a080,0x502410010410420,0x8028560241240020,0x8293774820847f6d,0xe800437f40241004,0x282082,0xea0456010080000,0xb030d8075bbba1d]:=by decide +kernel
theorem a40:Q 640 [0x75216973,0xe2bbf75e2bbf4884,0x426dd4800edd40dd,0x7c0dd4e5dd7a7500,0x8001000000120008,0x80005000240002,0x1cfa200000003a7,0x83a709049d00000,0x14009cfa45d4,0xe5dcfa28074397f9,0xf0fc9f43a1b3fbef,0x6db6b87a1a041082,0x824904838f093a9,0x241071f040817400,0x221d00387]:=by decide +kernel
theorem a41:Q 656 [0x136ea0007ce90,0x81a41eba40201305,0x8092413df49d4410,0x9d7820a08820a004,0x743d701300000000,0x3a047400980000f3,0xc000248249249248,0x2d041240a410001,0xc000000080,0x201040100000,0xf3a4920904104,0x9081274000000045,0x41041005a2ea088,0x400000000002103b,0xf74053e0078e0000,0x20f1c2411008000c,0x443a03b7]:=by decide +kernel
theorem a42:Q 672 [0x1241,0x2090402780490088,0xba04148a45df8049,0x53ff01105249249,0x202a305c0a05387a,0xe05450492480a08d,0x7103c0a1e7815100,0x888008000048010,0x40829202aa440702,0x813e0505040b0820,0x4e490201408ac000,0x6400001200743a80,0xb00a08206a7,0x5d408ac020100000,0xc060100fdc142d2,0x43df78affc57fe90,0x4090002026024082,0x102da0874d064028,0x147b40005b0002d8,0x3980007ee927de87,0xfbef400282412480]:=by decide +kernel
theorem a43:Q 688 [0x208128,0x200000000002080,0x2310000000000100,0x8128020000000228,0x840b08209d82e814,0x4140600f60620000,0x2046000000002,0x20840f00803000,0x430411000,0x12008180090100,0x12040020600002af,0x50020900420700,0x153800020a2,0x8a45144a08845005,0x1411490492492482,0x203a03e7088203a0,0x3df75d4e82dd460b,0xa043a134404c0231]:=by decide +kernel
theorem a44:Q 704 [0x401080000000,0x413a8240000b0000,0x2121ba412740000,0x49005a0824024,0x208200000090bd2,0x8a45000000041d4,0x1000000001040100,0x290408052,0x82320840eba880,0x109c2008000,0x80040c000000,0x80012040107c0000,0x4020080000000,0x1004220000000000,0x2080231000000000]:=by decide +kernel
theorem a45:Q 720 [0x8a082082,0xb45d4110800016,0x620000008200800,0x8a081610,0x41005a2ea0884000,0xb18e20000001040,0x1188000000000050,0x432c10353aea0456,0x10080000061b000,0x90201188000000,0x5040b08204e4,0x92040281158000d8,0x24040204a408,0x4100400,0x48048208201,0x24844824e8000000,0x5a0000000062,0x8208000000008,0x482008000000000,0xc4f7840160000018,0x92010150410092]:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45)))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=p0 B p10u2d3 p10u2d4 736 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d3 i n:=f7 Cp10u2d4.safe ok
theorem a0:Q 0 [0x84000000048,0x10010c84511a922,0x40000546dc8d8000,0x80420063c91540,0x2fc014054000,0x434000341206002,0x180c8908411544c1,0x54000be050a80301,0x49180c3000600002,0x2bc2820d2403ba0,0x7e00a000150050,0x150002dc00100502,0x218202828908048,0x103fa2e81bc14924,0x9240821044ee4641,0x4015e864484012e,0x157029d62902002,0x7c0006448c302482,0x2820a28a05028144,0x9548608a89145049,0x44e40a05120a053a,0x91c4145201ba4940,0x408080978e89005,0xf2023e2160d00922,0xb249249222202602,0x608a881104388098,0x7f88e3119005f0d,0x266924365f64d249,0x10800c0d1803408e,0x8c4035121042009e,0x7d4a208360a518,0x1a01395c6edbdd80,0xee06fc7627126819,0xf2b95d2fb8dd8000,0xb000042092019d,0x28006006000000,0xe8400120002f800,0x57027811c001f,0xa0806e10802f1200,0x9d4832a301860001,0xe0000008292007d0,0x8000c80000017000,0x2002524922a,0x80c0014054000780,0x2800001080000024,0x20060108a08aa,0x35000001c01b0a36]:=by decide +kernel
theorem a1:Q 16 [0x42,0x2002084,0x5044800300361b00,0x1000400ff9100,0xc0320007b80150,0x420940c0606814,0x864484321068ae,0x77a890a30498002,0xa30c301491800060,0x23200820d2200,0x32000300a8001ce0,0x540010408202181,0xc8480a8040a75d0,0x52492500802023a2,0x41a4644910a048cc,0x92492491111504c1,0x8c10408b209823b1,0x188c96330d86492c,0x9249240000160001,0x24880140c0000000,0x10010924910180,0x6401401800000000,0xa442010800,0x601900000df42,0x5002a00000a82,0x390a21449241b0c,0x60000000b008210,0x4030000c03200004,0x2021000302400050,0x2181210c844cc55,0x44851832000a8d86,0x190801a3006800d1,0xa220163041035120,0xd80d710480cf528c,0xa5181a00c0d181a0,0x58008212406b,0xa880e40000180030,0x8292033d0,0x80001900000005c0]:=by decide +kernel
theorem a2:Q 32 [0x2,0x10088046d9a3502,0xb2322409b88248ac,0x9009249000000105,0xbc04124248201c80,0xc80a8000c0003000,0x2c00414122030,0xa06000c000840,0x1200002ce00015f,0xab853c06da0828e,0x104fc409bc92441b,0x7cf206c068461800,0x7c80001008410a1,0x9300080,0x180082920800004,0x2000023e00000a06,0x4109108025,0xe000000127000000,0x4101228042000,0xc800043c00840126,0x9000011f0006dc2,0x1170c88504138c2b,0x211248860c8d0801,0xf1860002e000000,0x24108a440000003,0xc8001be00a0600,0x5000002010884010,0x7000000c000840a8,0x540a000001504172,0x14428822b20c0518,0xc30002a00000410,0xa48a00280a81800,0xa000000000b001,0x21040000006d8000,0x17420000246028,0x430191210822a,0x8937d42a80005c0a,0x15006c30c0000058,0x2124880c03206,0x1800060000007]:=by decide +kernel
theorem a3:Q 48 [0x20102a04044e08,0x65010fa00a01b840,0x42e0a00141e74924,0x828e920441e0820a,0x28a0502814414e31,0x538f0a0a0406e814,0xe319881c14e31982,0x814abb83a4414524,0x827f6889304c01ff,0x82081f716df5db61,0xef0cc0db90db03cf,0x2db83c87731990f3,0x240e7c92409bc920,0xbe40040efc05610,0x281d706481cf9248,0xa58161215201214a,0x8038f0082208824,0x888c0ac8c8914924,0x9249200000b00121,0x20802a001800db00,0x5c000058009,0x820000000000cd0,0x800181200c050021,0x81210c891068aa88,0x9428c21030142a30,0xc361860000004000,0x8401bf1220060300,0x1b70001405400000,0x2002008048490403,0x34060035e00a0001,0xa700000067c00001,0x4020a492403000,0x5015002ce0003000,0x600002065c208,0x5fe41848800c802,0x8002a00028000090,0x390242840cba881,0xb6d10063c0c03200,0x30e00000cd2001,0x40a050d9a0814084,0x120503a35a3b4149,0x249051d215208106,0x405051280a90090,0x1982805fd0051b6d,0x492413f480820405,0xa3472d8349026e04,0x8177804824924924]:=by decide +kernel
theorem a4:Q 64 [0x80017fa0,0x4802f700002ef010,0x8120095a04a4010,0x482008824,0x888c920564844122,0x92492440049a0481,0x2e70041126800,0x8824a088003fe000,0x802a04c1788,0x277000420805be00,0x60000840930,0x15000a7c00191884,0x9a0820ac49a4c5ae,0x24910c4323016788,0x41200000000084be,0x484100b1c00000,0x18042001940900,0x840015400409401,0x5800,0x80afd082015b8006,0x210000210000066,0x8082af000a9d0240,0x2100200204a0080,0x414f8002c,0x41091480000420,0x120018018001095c,0x305e09000000a1c,0x4de2570047e82085,0x2e207dc4924180c0,0x9002ce30c00a3d08,0x49800008040940,0x10000000136d128a,0x21944b6f90820287,0x4094488536c64217,0x1938db62070aa2ab,0x6c4fe2d051050643,0x6c603310a7192005,0x7c0000ae08304ee0,0x9821410426f0a106,0xfae8185028141697,0xd74298d431440669,0x55d0aa14809e493,0x9226712f9389c25,0x72612449fafaf89c,0x4c30e123e6d881f0,0x5bc29e63876023a5,0x4980210008fc04,0x2118209c70890890,0xc9100c8d0806311b,0x88bc019ebaf8003f]:=by decide +kernel
theorem a5:Q 80 [0x5d1,0xc3a08e3c70e0a29b,0x43304b622082088,0xab53aad19ba407f,0x4404414510518182,0x9462a25b0147104,0x1041220283ce8a25,0x14082968d1044944,0xa518a0a502c106f,0xe86ee3940a14115a,0x835f52c56519fa92,0xa24df60aa581df52,0xb1552a950aa51bf,0xa08280a19b829249,0x20a500a1bba04258,0x2357514a0a086de,0x2c905921b3820a0,0x8642000604803016,0x860484322441a7,0x8d15c32f51126fa8,0x518075c002854618,0x61a4020d7e083570,0xa0d3e23240e7c906,0x8f24024924924808,0x928810401728cfd6,0x8833740a049946,0x5e812540e7a92ac6,0xa8a4b22592970c9d,0x800181230140002,0x1812322421068ae1,0x93a24df50aa0c038,0xe050a80361861864,0x11114ea20828104,0x2a829229116c1a0,0x2aa5202a82a0c7e0,0x28a20c000c441878,0x108062e24400,0x1800938000a00a00,0x1001060e02c00,0x4108208620000000,0x3000008400049d02,0x4049800008f80314,0x204a00800000000,0x418781060e02c000,0x1082480002802800,0x1800004a0c00c09,0x6028582191210c,0x511428910603310,0xa840c05033186186]:=by decide +kernel
theorem a6:Q 96 [0x20928a28158140,0x822824a2aa22a141,0x2560455812502814,0x482814ea47105148,0x41e9248450202a40,0x505128048101d028,0x275105d249103d24,0xa004070032001106,0x560c8a108c88c883,0x3900198cc00bf803,0x3547fe06cc012410,0x2107be23b241f789,0x6907ee2483bf885,0x9249249248041f78,0x14080820f9d0080,0xa07ae83a000ff800,0x78e00000004020f9,0xca6101197641a464,0x4910a04919924924,0x24805a101079f1d,0x1207dc49077f10a0,0x4924164920120f7d,0xf5d916b23cf48a6,0xd2b514d82ec1a5b0,0x8b51a1a6d0125b08,0xd5e5b6c55bae825d,0x929623a1079d107,0x46888078f041041d,0xf816066428da9b11,0x182a2cc9243068f2,0x1305921902ef058c,0xc90586683b711105,0x1441041041459046,0x31100b96c463a8b2,0xad48a04149144418,0xab0413508b209823,0xb1188c562aac4e33,0x199a2b2104c92592,0x492488a2462ac4d0,0x42540944a2816315,0x504102c128168a03,0x8f0884456007fc0c,0x46c0000130012202,0x41d7a1206641d388,0x249073f009248885,0x632098098204472e,0x20260e1e231139c8,0x1f79a4341324d21b,0x1592491504105904,0x94df28a28140a1cb,0x8291249508281528,0x2ca5514dab8474c8,0x37d758171a841649,0x56828820a4924087]:=by decide +kernel
theorem a7:Q 112 [0x20020a,0x4024910006015005,0x150008dc0005007,0x20039c014005ba50,0x2478e4121c0a,0x10410caf8e40a9c7,0x208631cc31c4da14,0x1c823f81411dc72,0xc6631178176628d,0x9848140a40048604,0x621202828908140a,0xba3a20a492490008,0x88ab5105040a048d,0xe28282238f450237,0x8040430219090150,0x815ca4ea6414924,0x8290401010c0240,0x5051202408e1d115,0x24810520410402a8,0x212291901550b60d,0x1540294217c0514,0x4148204640e29023,0x204104140e20820a,0x2911eb80082c1408,0x4e01451050006204,0x2278510233822f88,0x87e0018022b8000,0x904b02084113b90,0x8204474104481e78,0x55c43740a04020f,0x8000c11248191461,0x13c410c10c1088e2,0x229b88c32d841441,0x12430c8197863924,0x30845e46dcd19903,0x2cc80af249541643,0xf2713886e4a6c96d,0xdf5f1389c9c30caa,0xca4e0c798d5d814e,0x910bc84e31448410,0x20fa0836e108ba64,0x430a08271856d845,0xa36f18fd0d0c1910,0xa2400c3818004f80,0x40050412200,0x87c000500601500,0x6cc0140540012041,0x864484320821912,0x10448a58c0aa8148,0x60db000186449206]:=by decide +kernel
theorem a8:Q 128 [0x210018006800,0x14c23420305a8824,0x52c400d86dc83401,0xc063499e000021,0x905864208aa8a0a0,0x4ac0015180149000,0x100080420263c900,0x150012dc0005015,0x8400d0060001,0x685a8468410a20c1,0xc41220681b003614,0x49045049051450,0x28140a2a822a2451,0x4125138115604940,0xa24b828904940929,0xd489cc145214ba49,0x8000829208097e0,0x8400012dc001056,0xa8142a0000002a,0x2420028aa1441241,0x80a30540c0601080,0x9180a30002180,0xc89084115449bea1,0x540051e050a80360,0x28c32104a0000d02,0x8010c89086420d15,0xd135121460c8002a,0x30c0524608680018,0xd000080082104514,0x140000000a480000,0x2113c04080f01,0x2bc091018004a700,0xa00000002100c06,0x480301400860484,0x322441a2aa2250a3,0x840c050a8c30c34,0xd000101041840,0xca003200030049f0,0x123c00a80000001,0xa000422384092f04,0x1a48008fc0028002,0xa0024380280a8000,0x4200060480301400,0x860484322441a2aa,0x2850a30840c0500b,0x1861864a00a82400,0x2a050036c908b82,0x42080a9c6a8ffc2b,0x1512484a14322118,0x2a34202a30198c15]:=by decide +kernel
theorem a9:Q 144 [0x10d,0x1200c0500218,0x432244115511285,0x21030142a300292,0x30c0881046816084,0x6f40f2814282a0f9,0xd4b2552546c15452,0x4552940b8a154020,0x1040404d7106280,0x1080300930000a80,0x420940001a0500,0x2191210c84510146,0xc8002a30c052460,0x492ae389389c4b24,0xb2ce2712cb32ab29,0x38670abb40040000,0x80820650000140c0,0xc000108024c1221,0x6432194104,0x158c89244300d788,0x4120069c0c02104a,0xc09180028010c0,0x9190c8452c554485,0x1806bc00cf80a8d8,0x1230c00000010010,0x8244004980280300,0x127000140540010d,0xd04800043008,0x6448822aa2260a00,0x47c0028546005246,0x190800181200c050,0x2181210c891068a,0xa889428c057e0014,0x2a30c30c84000c09,0x30c05002181210c,0x891068aa889428c0,0x56e00142a30c30c8,0x4000c09006028010,0xc090864488345544,0x4a1461080050a8c3,0xd86190825006048,0x301400860484322,0x441a2aa2250a3015,0x780050a8c30c3210,0x4a00c09006028010,0xc090864488345544,0x4a1460db000a1518,0x6029230c84000c09,0x6028010c090864,0x4883455444a14610,0x80050a8c30149186]:=by decide +kernel
theorem a10:Q 160 [0x10801a00068c04,0x98182068c008203,0x63310068068c0d00,0x1a30000180002080,0x8410149c4880c00,0xbdc0005015030051,0xf000140540010800,0xc30240180a004302,0x4219122145c68aa8,0x89428c0a1e00142a,0x30c30c8412803027,0x7200c6933c0a0043,0x2242191220d15d84,0x75112851836c0028,0x546180a48c321000,0x30240180a0043024,0x2191220d15511285,0x180bbc0028546180,0xa48c300000004004,0x80807de244000060,0xa0e000280a80021,0xa0001a0900602e14,0x86010c89114554,0x44c14017380050a8,0xc00a48c320920502,0x2192181188480a0,0xa24040ae52028287,0x5e88292492504104,0x80108ce23a241a4,0x1d3a9213fe214483,0x99073f248ac02c92,0x4920000002002122,0x31009ce00028,0x4df00042000135c,0x6200263814004af4,0x8be39080a882e20,0xe613de484ef428c4,0xb1c00280838e403,0xfc0a018e00000012,0x10404e7000000006,0x108244,0xa0000008401,0x260900004b70004d,0x8c4129d041103c2b,0x74e24910c442306,0x4684018000bf0000,0x8008290488003,0xc80280a8000000,0x3dc0140000080422,0x10137c0000006000]:=by decide +kernel
theorem a11:Q 176 [0x4020968b404e4,0x9049023648628242,0xbb890ade8400000d,0xd1a7cc0080068c,0x20914a0d8c8001a0,0xd068068c0d024105,0xa2090412050c06c8,0x5679248840007d80,0x31b2d08b61000d02,0x910855f00d031a0,0x1a6fa00c2012056c,0x16c024501b243109,0x242abc9248637441,0x58d042af88207590,0xcc65d74331d821b1,0x99a430c70986c90a,0xaf2192153e491080,0x1a00000d2d030400,0x34082442153c0340,0x18210000d1800204,0xc0068c0d40080d90,0x8863881a0d068001,0xa303402010510002,0x8023220b20028a20,0xa2882e8208006010,0x20040a8e83a00006,0x60000d0301030209,0x2040d10474491130,0x691902492332490a,0x7f22222a341a0820,0x4494598aa2e888c1,0xd8ccd1592c26466,0x6925924922100346,0x300047432301980,0x8006c64429f8910c,0xd06834600d00020,0x14510014ca230230,0x28000a20a2134410,0x4003048100205370,0x9a00006806800034,0x824010344104852,0xf889834880924924]:=by decide +kernel
theorem a12:Q 192 [0x1d104818d0bd,0xe208232ebac865d0,0xcc7608cc661b242f,0x3c9348618e1b215d,0xe18e4808820528ca,0x508494109858115a,0x456828a58aad144,0x6c8542b7c8a5594a,0xa0902068823a2440,0x49233248888a8d15,0x1a2a20811651662a,0x8b2e888c10d8ccd1,0x592c261b199a2b25,0x86c8ac921395c6fb,0xb6d99659d89d8d67,0x2b2938df4d376020,0x1004dd01392406c9,0x890bbe242ebc0a5,0x92488406818d00d0,0xfb10261944895808,0x6c81885b712206,0x834df46068346375,0x63006802010d8000,0xe82c809a25c79243,0x258e480d8a5114a2,0x22e780a592481301,0x3451740ad10c84c0,0xcc009c003a884d1b,0x427f344260dab2c0,0x82104104154c8cb0,0x4564010802cb8000,0x3001209a12b4161,0x9fa104132e384c2c,0x1040260265bf013b,0x5003006805808400,0xd180000888351200,0x400869a21b10341a,0x6fa30341a0d00002,0x80206896809c501,0xb24924104081a23a,0x262036486036450,0x1b20364924813106,0x8216dc41004cb5e5,0xa72cf89630984c16,0x5e04e0858f37d92f,0xdfa42c3c869b242b,0xfc92490080041396,0x80984e0364860364,0x501b242bfc124924]:=by decide +kernel
theorem a13:Q 208 [0x412,0x40d104744880924,0x90b1f22100346068,0xc0011d0c8c066304,0x36320d858f10d8,0x86068341a30341a3,0x4e571bb6d95158,0xcf627634b1f95f65,0x271a69bb2220cac1,0x2b0425115c55109,0x888c1158aabec361,0x99e68ac961ec921c,0x92492492400429a7,0x604ed442701b2036,0x432fc5218be48657,0x424924327c921049,0x41241c8a28140a0,0x514494c828164940,0xa2aa2aa341656059,0x2626b024a7590510,0x4b60a49248a31510,0x657d820811459b4c,0x8e0145904490c964,0x86cbecd1986c8649,0x2409a413b45aaab5,0x976d44c8e01098b6,0x36db5374356cb6d,0x31fa1684e04c26cc,0x642004845506445,0x4410028800da0000,0x183c001d65d64f6e,0xbaeba2b09ba8baeb,0x2cc4dd75965d09da,0x8daeb2cbaeb2e84e,0xd455b51b51b51099,0x81d14ddb6da08820,0x414a14a34941a184,0xa0b02ca8a284a96,0x2aa48aa3632942b2,0x96082096831b875d,0x96809c8ac90c8ac9,0x4364821b2492d10,0x68218bc4105a6273,0xf985c5acdb68307,0xc09981e08cabec86,0xe90bff21a6c9242b,0xfc920853825b6821,0xd8a41141217bd48a,0x2a11b240c4044102,0x84941b420505811,0x5a8a28a488d85f74,0x96528220810410c0,0x96c1b42053682341,0x5148549142f3a4b2]:=by decide +kernel
theorem a14:Q 224 [0x8028e8,0x357891d12482410d,0x92451a71d0232861,0x1910400495040159,0x40000010085340d,0x11d0eba245049249,0x24921cbdd1068208,0x6e70e9b3cd7e6a71,0x2c6ebae9c9e3b04d,0x219be4364862f924,0x38fc871791d021c3,0xd0c22a208008aa10,0x1590400000104110,0x34411d8707120d24,0x31012490c921bfe4,0x8d374086f7434021,0xbbc0908080901590,0x4000001214f0ae21,0x4cdcf0440d104024,0x526ce22409249248,0xe810dbe8680436b8,0x8020202b20800062,0x590702c839,0x9f5d051b3c140a05,0xd65d65320b391a09,0x9dd1a0e7557594c8,0x2cb3eac0b8d1a08c,0xc921baeab4c4f682,0x916bd2491b1d6753,0x21035fa08206a6d8,0x31ac1975d4c80984,0xd31b0061f0002d38,0x338d6e6afc69a9,0xf1b8dccb2ce34f9a,0x697371a3d964d31b,0x985cc709a6967cd3,0x4d351a1d02084104,0x10659f5064d41165,0xc275965064100840,0x4d800c1e000e80e,0x82e82e99fd10cbb2,0xc6eba082cbc00ba6,0x7745d04488276829,0x4c2660709c12040,0xd104764262024364,0x8cc97ef92163e496,0x88219bc4104d98d0,0xc76da1372d821a19,0x9242ffc90c963321,0x61e4561b199269b3]:=by decide +kernel
theorem a15:Q 240 [0x1145948e45145,0x145d15a20a28a441,0x4822120eba8a0eba,0x1d55d44f3e1d00c7,0x43b0675d3d7809da,0x10cc270270190a4e,0xa0b62103d3a74f2e,0xe844e21041d0e9e3,0xc04ed401b8fa00cc,0xc30068c0010f4e0,0xc10040081e1ed40,0x68068068012,0x75218a4194b04925,0x90452077f0520821,0x92279f45145944f2,0xe8baeb20a20a20a2,0xc82eb2c828991c14,0xda20a2cb20bacb27,0x770518414590512e,0x382884c276a2c820,0xbaeba2b773aeba78,0xf7426133c39dfdd6,0x593bbbacbacb2eba,0xeb21376d75d65d64,0x27ad4dda63b49759,0x7427698fedb42613,0x2dfdb6951ca6e083,0x820b04320490490a,0xa641ab0cb0cb0456,0x4010803438000030,0x4045408aa00b8,0x20011876f008001d,0x9c00032111151a0d,0x410224a2ca2aa2e,0x888b304363334564,0xb099199a49649248,0x8a3151151a082088,0x82e2a892e8051044,0x963919564b2686cb,0xecd1926270d84c92,0x4893a862832b0413,0xae85832890820e8c,0xeb20276a006600c0,0x660d06808400d180,0x3011106a2400990,0x1b1510d341b2206,0x8341a0d068000344,0x3afa1843ab810e9e,0x208040860040564e,0x8200000004264853,0x751b1c3a20924924,0x3a3c920873f92474,0x412c0ac130ae1d64,0x2e40dd7447608ac,0x661b0e1f3439bcd9,0xc499243924924924]:=by decide +kernel
theorem a16:Q 256 [0x8400d181a30,0xc623a311832090,0x8006c37783632244,0x30341a0d181a0d06,0x804e571bb6c3bca8,0xaf12713b1a7f7cac,0xa4e34d376272b8dd,0xb6ca8af1d89d8d87,0x2b2938d34dd8a67b,0x787a71068208214c,0xdcf0a70a65305310,0xd91f72486591f724,0x32c90cb7978fb922,0x100346068c003188,0xe8c460c8c1000d86,0xd706c64488606834,0x6346068346375601,0x395c6edb0ef2a2bc,0x7627634fdf95949c,0x69a6eaf6451832b0,0x41044416aba79f00,0xa20891557d92c722,0xb2590c86c8cc90c9,0x2484e57dc6edb655,0x9659c4ec6b395f65,0x271a69bb4021a214,0xc07513cbba8c9639,0x233208a583447e71,0x11f5c052c92490fb,0xe083251a0528c820,0xb38eee347532c86,0x502845632b4951b0,0x986c654964594aa5,0x592249571bb6d993,0x4fb26b389c49ace5,0x65271be9a6ec0830,0x91a041120f680248,0x24c4504482ca1158,0xaa364ab4254b1c26,0x332589545cf49128,0x9b5a4ed67b64f67d,0x73d927b65965919d,0xc1c94db2caa7cf26,0x15767635708f0b6c,0xe68a38a288add441,0x44145125115a2aa2,0xcbaca20b0722e306,0x547238a2ea20a20a,0x20ba0a20a2084ed4,0x4105d08ba7b77462,0x1d0ca2190ec003ae,0xa2e9f1dd05d06d04,0x2768289efc1009ed,0xc14410002802a544,0x600144146d441041]:=by decide +kernel
theorem a17:Q 272 [0x111,0x5a39165145115ba8,0x828828a22b57d459,0x75944160e44560ca,0x8e4416aa2ea276f0,0x511582882e828828,0x8213b510418028e8,0x91d1249201349144,0x7c744818d044038,0x82075900b96375d0,0x7678ec1158ccd218,0x81784cd249242efc,0x922222a341a08a88,0x21288ae2a884c445,0x9822b1586c864b09,0x922b2490baf24884,0xdc00000850651c,0xc00841240820aa40,0x782542000214e075,0xd751924644880780,0xd9206240a5924924,0x20e0702482882811,0x5a05605155165126,0xfa0e581cb039144f,0x8e89c414092814e9,0xc9d22082922da4a0,0x8214d08ebae890e8,0xe244241a49249126,0xe89031a322082075,0x90cc65d74476086c,0x666865f86384cd24,0x32bc924922100346,0x303407d88130c8c,0x6601a8006c32f88,0x71f10c9f1034df41,0xa0d0683700680108,0x34c0d8080803019,0x1212421c5c689310,0x6000c060693a1c6e,0x51f6db1f7cf7f8ed,0xb12ac38e5fa1dab3,0x4d371a8883454682,0x822a8c55115ba22,0x3048ac924361c3e6,0x8ac961324921395c,0x6edb6545633d89d8,0xd383e565271a69bb,0x2100346068c00102,0x619180cc608006c8,0x41b0dfe24430341a,0xd181a0d180272b8,0xddb6cab8c67b13b1,0xa7ffcaca4e34d376]:=by decide +kernel
theorem a18:Q 288 [0x8048200564,0x34604910cf249248,0x4a420b1292092208,0x2011a1a11c575248,0x2250292202085708,0x4528485f00a482c9,0x282001096842b880,0xd9211220fc412490,0x905924808928d02,0x820282c8d286820,0x5046c850a6a8a489,0x24854088340a5082,0x28284f1108e8128,0x14095107ea137d8a,0x5d16354524596594,0x241002b20049107,0xf2492444c420b128,0x2492221144181050,0x504128a251090228,0x20da9d4ea4822524,0x4209452a00148370,0x8482c9429082400,0xac20024924105915,0x889890904888ad1c,0x8a2ca2ca2ea20a20,0xa28928b2eb28b20e,0x4590654722ca2ea2,0xa20a20ba0a35b05,0x104276a2082b2c08,0x38219041024ac154,0xc8cb03560eac8021,0xc8000186002222,0xa32b15195f608208,0xaa22b8aa22b74446,0x86c3abcd1592c26,0x1b105f34564b2124,0x8724921395de9bb6,0xd9515e24e2763504,0xf9594921e34d3764,0x20068c6834637d00,0x18c3ae8c560ca242,0x1b0e9e0d8c8910,0xc0d0683460683463,0x75601395c6ef76c3,0xbc2b15e24e276350,0x3f95949c69a6eaf6]:=by decide +kernel
theorem a19:Q 304 [0x1108a22a3094,0x4328246045109144,0x1a18a08a8a490448,0x292210b4243452a0,0x916e9249429410a6,0x2005610484c90c92,0x4802922524740863,0x4340232201009034,0x222bc000ac820001,0x8800002088af10a6,0x8a71002b20409222,0x7e4924420b141209,0x24b44b53625a8a78,0xac20024802820b2,0x2a94120820281041,0x92082282b02b00,0x5028020648980930,0x1855a8140cb52309,0x4085918a82110402,0x82b2c0ac10c8219,0xa19581a9b60d581,0xab0b522402322420,0x301402c0c30c30d0,0x220800201447a47,0x47689031a0889f10,0x402dacb6d12e1990,0xdb686dc447c03390,0xef6430531c92219e,0x49107f2416412088,0x87881a208ec43fc1,0xa41a486444812490,0xc924864924104100,0x2b08242648649245,0x244a4905aea372f1,0x6db5190830506db4,0x1ed180a8282edaed,0xb6a1bd1d18a13d1a,0x44509a09a222a341,0x4100a892198aa36,0x888c10d90c165924,0x924920b111068208,0x201621dc220b46d1,0x11437c07b8aabec9,0x10cf0dd20b2c9058,0x6c92416410082d00,0xdb068c48ac90c910,0xcf208a482c914804]:=by decide +kernel
theorem a20:Q 320 [0x8881,0x58209a8161201715,0x4521e22304562b0d,0x89179a2b2502e924,0x924920b2010a6108,0x907b5102444fc06c,0x9088249201249248,0x6020c24667d81041,0x889299081468662,0xb155a32cfab4251a,0x19ca288779124924,0x87a483da2d54548b,0x2eda8a6c02810cdb,0x696c22d16cb6d01,0xaf2871571915101,0x10450623fd10ca31,0x5469605828051444,0x80a447a45036a286,0xf485101041141041,0x4105904656a4402,0xd029100b56a05205,0x204110204a083605,0x591a72d040a08d8,0x9b46c85692a340b9,0x452449242a80281d,0x1123dc0914364477,0xc8228a4915804044,0x1a581041b02828e7,0x111be812502812a2,0x27d68b1aa292252a,0x52ef5640820b20e6,0x7d74148e70502817,0x5975024e40a34125,0x1aeb29905967d581,0x71a341272755b682,0x9213d24ae8e3968a,0x37c57416510ca0ad,0x81d44204146d0686,0xad423a4282002082,0x2820de1c11a5a810,0x4828500820848148,0x8f05120a5a305204,0x9cae376dbdcaa35d,0x19fb13b1a887caca,0x490f1a69babdbd04,0x28828d704004604,0x1191059400051045,0x60a20a6d106d0536,0x8820820800608233,0xc020043108c71681,0x9a000198000c022f,0xc0068001395c6edb,0x654578ec4ec6a1ff,0x2b29243c69a6eaf6]:=by decide +kernel
theorem a21:Q 336 [0x44228a20a22,0xa3094402d184a282,0x45414104a2885114,0xa28828f70514ea7,0x454511151a08208a,0x8161201715452be2,0x230518c562b0d88e,0xf9a2b05964920b21,0x920b2182c5608241,0x220024264477c9,0x24922820b22a8482,0x48840063400698e2,0x5bc253c044840088,0xaf1048a5180341a0,0x1a01a6eac0352b52,0xce128e82242085a1,0x6a320d831a429a2d,0x4538b414ca686000,0x6f10036006c17130,0x11008a8c2510ca09,0x181144245106d051,0x151151445691c8a2,0x8a2ea20a28828a45,0x2de8a28a41109075,0xd452de9674120022,0x8df06d49d44228a2,0x9674604122a0a082,0x4240822a29d4ea45,0x208900a48842d090,0xd14a102924fd2492,0x8524ea4194832960,0x9048253d259248a4,0x126e0a4104328884,0xafc892ae01112494,0xf0904a3829220a08,0x241c2114a124bc02,0x912824164924904a,0x3a0894884128a500,0xa492700a0920b252,0x8493f49ba6c24bd2,0x4e2bae836e460014,0x74996c2edaeda8c7,0x45ba8ad10555c555,0xa15685f0ab1506f7,0x3f48f888822828a2,0x83094402e236888,0xc7432ad48a051485]:=by decide +kernel
theorem a22:Q 352 [0x829020840,0xa93c105039da5204,0x1681517823020188,0x50041a450f820172,0x20200402291c08a,0x3f11051bc0a2f080,0xc000050000142e02,0x81c0000090010402,0x513baea87c0c00a0,0x14000320285c009,0x2084104321420a0,0xf432c1642e088041,0x6811811405038030,0x6764c0186c28c320,0x89df080002213f,0xe040004d78013ee0,0x1804f7809020921,0x582082190485c11,0x82d023022e1404,0xe780306764c0186c,0x9e745189df103304,0x10445988b31d6414,0x623232cc89bf9198,0x627232ca75e419c6,0x6192448104208209,0xcf4106dc29c741b6,0xca090ac8b5b60140,0x80400136e306d809,0x8f0900242844df80,0x800514408001804c,0x3809b700009a7012,0x75d0934284d7a242,0x8202b2850cb3134,0xc841065d1432eb21,0x568da30146098718,0xcc609a700924562,0xb4cf9389c4b24b31,0x3671389659ce3253,0x7867932fb2408210,0x4321422420864321,0x4224220105a24115,0x1208098f18261c01,0x8618228a45109246,0x946020ba15704310,0xa88c8810156032d0,0x7b46d80828104109,0x20728922156084bf,0xc4280408a18a2208,0x29b80a48a2314284,0x1041016108209945,0x5428b4f611051180,0xa00cc00111068a8d,0x41045518aa22b74,0x446092492c861b12,0xef34564b21264924]:=by decide +kernel
theorem a23:Q 368 [0x1145244,0x24565e8a291a422a,0xa34a20da8ac9d11a,0xd024428020560b68,0x3da32222a2020040,0x22c7c0908882c5e2,0xb0fb42030000140,0xcc009b7000a1d,0x7510e85127647518,0x218850ebac8558b4,0x191154bda9223148,0x5746282453aeba8b,0xa2b4eabbdd093a03,0xaeab5d58f72f0404,0x551f72f49d742142,0x8202c211cc20820,0xeac1f157f855fa36,0x80000af700f602bb,0xc0080010082b9c25,0x67aadc3a19000a06,0x500053f8019000,0x75d755beebaeab5d,0xd7559eea2ebacbac,0xbaeb2e8acaadd45d,0x7596486ea2ab53ba,0x36a97dd35975155a,0x2aa7b5155a369ed1,0x513ba958e8855faa,0xdd251255a043310a,0x156ab53b8760962a,0xc054f80467222ab5,0x5a87d104221d4555,0xf004424715114554,0xea9fb5151021608b,0x2a6f44045901165d,0x572f445a944ad821,0x88516daa5f0ec96d,0xa883222a67b5254b,0xaa3c2a1d0414fe82,0x834d32056984e30,0x82ad4ee1055a9bd4,0xce066ce4c00c819e,0xcc050ba56dcbc,0x1ed04284104214c8,0x16108226db54be10,0xa1568da056450032,0xa36004021b0074,0x286a2ebb2466451f,0xc8203622d888b622,0x52b892283e4922cb,0x20841041024ac15,0x4c8d8220105a0420,0x146e00000180003b,0x4a348b545e122144,0xe8c80820a0410814,0xda07020bb4a05022,0xd046885524741901]:=by decide +kernel
theorem a24:Q 384 [0x1,0xcb000804850a4415,0x8820143187f08000,0x168e00a0054380,0xbc7404022edc0,0x8ba71105dfc0b6f0,0x10000a00014fe004,0xe78000a584300045,0xd7a08014b1000168,0xe00a00000cc009cf,0x20c846869812e,0xdc20975e058482cc,0x34ab50281580b159,0xa3642cc4d686382,0xb3228b1f82c69a4a,0x475098d38eb2c9a6,0xebb05620662e9c41,0x47598eb31d0984e,0x9198c98f2721b19,0x9366b9f5cbc69c32,0x28fe32639225c7a0,0x410820820832cc4d,0x64d4128dc334875,0x900a042003219016,0x2e036c000201d022,0xe1d06445bf88828d,0xc40b674000b3f000,0xb0f0000ebbcb4b7,0x75b7d2c2b5b69d65,0xd4eb36bacd34a759,0xa56cf68d6da13710,0xab4f82196c55daa7,0x7517da1b722aee7e,0xb5f5aba0426a05a7,0xa001814de1000028,0x84c116848c533829,0x36a9451082082d1d,0xa194c84db393548,0x8532294b3f42b211,0x168288c88a000050,0xca6f2600c05182cd,0xc106123408208910,0x904948aa8140a115,0x8aa3632b484989c8,0x4952192485250a44,0xa251462a20cad304,0x10228b8e234ab4cb,0x4146091992c90d2d,0xdf3e68cc8559226f,0xe436001280455064,0x454402028a200000,0x58b8000095b72f08,0x2242085b503db313,0x43328202ab6da2d5,0x938d1842800507b0,0x161e0601145148a2,0x1224a45945145171,0xa34a20a22d4426e2,0x141925a8a97d1911]:=by decide +kernel
theorem a25:Q 400 [0x89,0x599a410420820812,0xb2cd2154c8c9967,0x4e32250ac844028,0x1463428002cbc064,0xc801145148848b,0x3d22ca288ad1451,0x15a2ea3010b67088,0x400225a8ac9d188a,0x5000000180e05899,0x10a84420242b2209,0x20d0500002866121,0x80301460bff05020,0xa08115a059041059,0x4ea4416502010e80,0x4201004020820820,0x8408ad038105da50,0x281041070b402010,0x4688552474190104,0x1581072081190208,0x34820a581052f9d0,0x20bb4a0412502b77,0x410158e81448008,0x1d5480bf7097de1,0x57f1100828140e04,0x2057be08281ced29,0x20b40adbc0310a0,0x11069156e0820160,0xc04104140e0415f3,0x820829240114b008,0x2344280a40458ab0,0x4100b90142b59b74,0x8208417be8208120,0xc2cd2155483526d9,0xc98cb21e85645a01,0x40a350a000050029,0x3c4a050010414082,0x1037c740e0412d82,0xeba9020b882d9c11,0x810804268c110104,0x9049049051050281,0x44822824824a22b4,0x6954824ac092915e,0xba0579e81251208a,0x96ae910454555e92,0x250a854482082882,0xbd70402082096c1a,0x4140a4082d69e0c8,0x3110554e083203,0xa0a4802979e824,0x13a425820965a7a5,0x1454f8090c924328,0x145d045a123152e,0x801001de5af1e96,0xa2e82b77442a3c1]:=by decide +kernel
theorem a26:Q 416 [0x5960412420b04320,0x4ac15548c6d2b0cb,0xd8220105a042017,0x7e000ae7006180c0,0xe051072072041051,0x4502810452522c17,0x40af9d024a24154b,0x48828a48949128a3,0x6560820888ad562,0xfc4558e828c122aa,0xd32315e4564b2190,0xd91990ab244efc91,0xd80434474286bb1d,0x90c8ba7924320111,0x6e0d1313c44c4712,0x492480830b63408b,0x632084241653ab02,0xca0508ac65685b4c,0xe8cc3632a16e4591,0x6d32634eba652249,0x15e376db32ce6713,0x89359d5b31a75d9c,0x6df3cd376041848d,0x208907b40124125,0x22aa05120b284562,0xa8d85b5a12a2e7e1,0x319912a94ae92251,0x2cdaed67b64f6c47,0x3d927b659659c993,0x7072536cb2ab0fc9,0x855d9ae5d586fbe3,0x30412420b0432048,0x24855520d5865865,0x8220105a0420171e,0x18001080454,0x8aa14c0204430dc,0x617800064045,0x18a88a8d04104445,0x7154698e828c122d,0xfe465592c9a1a5bb,0xe7cd192627345649,0x2445220848929165,0x145165145d741442,0x21d0884002114514,0x5144144244948d28,0xa28a22b469441441,0x45105844309c2303,0x1e2141923a8ab7d,0x191145154a2882d0,0x5100b48a28d28a2,0xc1f4510582e91451,0x44568d28828addd1,0x1075156ba2022c1,0xf003b4ba8adbc5a1,0x5a159f1115145148,0xe45160ba28a49108,0x8a58460603c42800,0xc888a8c651651911]:=by decide +kernel
theorem a27:Q 432 [0x18000,0x8d2708343e08349,0x66380050005400,0xd2f0050150000100,0x50202180480a0a24,0x481677a22a49249,0x2481042089dc8432,0x8349d041121a0e0,0x157347d028101a2e,0x301b0d8124114,0x105145028140a2a8,0x22a2451412513811,0x5604940a68782890,0x4940929d489cc145,0x265fa4940040808d,0x78e89196e248cff,0x885024920b249249,0x22220260260822a1,0x167b88098cef88c4,0x4e7232de2ba43613,0x24d21b159248aaa0,0x580002104900,0xc00140140c001800,0x84001200019ce,0xcdf66bb33c066,0x3a08265f88cb7124,0x9061df0182a032bc,0x618005d91e000000,0x80414924900c0014,0x5406578000c0000,0x180082920819,0x4e001980000c9f00,0x64ba10000120000,0x430082104551a94,0x191e000361b2cb0,0x208432081a812990,0xaa646586583a0165,0x2100c8000180c02,0x28a20a28a21224a4,0x69088ad234a288ad,0x1a510510885fba46,0x643c428442fbc14,0x60560163a8ac1d19,0x1140b54a28841040,0x16850c7f54805aac,0x5f548a530dc4a816,0x110c770510c6f428,0x14620b57f8013,0xfe05028058010020,0x121429118ae220c2,0xf802fdc2000018ce,0xa000af70027dc0,0x9021049da50a500,0x5121307c15924a2f,0x1e2bbd2485491292]:=by decide +kernel
theorem a28:Q 448 [0x40,0x409008000000145,0x30b6e1ade050ddf0,0x2a49128208028208,0x94904050a4704b5e,0x1bae050cdf028400,0x4004800000042a2,0xd3a6cbc6e7a15335,0xd0a0821121025040,0x1240281408005ac0,0x270b8b3edc76d,0xf8a2e667e1400100,0x36dc0a147eac,0x61ace050cc702a40,0x94014920286d7a51,0xb82cb8e40a054802,0x8168200900010551,0x7d31b4f107f058cb,0x7828410250400000,0x514c2c786c3814,0x367c0a00000a2997,0xef0d7f028c3b8140,0x4d9700041b1e2,0x440361c00d7f0000,0x3003001aee840006,0xb780001400d67407,0x21015357c4924885,0x12ca006a78546630,0xc460d5741204a408,0x120120000514c2,0xbf86a781432bc0a0,0x2c000a4920028,0x60000000005800,0x1492403000002818,0x60000e0000040,0x210351e48000034f,0xc00d370050150000,0x1080000900008601,0xc8910455444c140,0x67380050a8c06c36]:=by decide +kernel
theorem a29:Q 464 [0x84128,0x1802701863400860,0x10c89104554449be,0xa1406ef80050a8c0,0x6c30c30490480000,0x2400000db702852b,0xc2e78140a1a5e01c,0xe1200008008d0dc0,0xe100000300280001,0x404a000000602801,0xc0244e1045541a0,0xa036bc00286401b0,0xd8001d0000000488,0x2a25c782c16349e3,0x8be0a0a08204a092,0x40a4480400002c00,0x617532b8fc51734,0x7f0a920480820901,0x45285f2df871b814,0x345c0a9020843208,0x1a850838bd058218,0xd0e2740a050cd0a0,0x2c6c3009d400,0xb4b87d0ae2b41dc4,0xe28804025a1c3e00,0x122b245249241348,0xe17904d040441a04,0x1052816094341028,0x504951446c82caa2,0x9058aa4a1954b2a0,0x4904200a04829108,0x54a4f4e0f0509e85,0x4cf7428208ae07a5,0xbfe847159de28220,0xd02942080b068dff,0x4016814282a264d8,0x8d9059545245564c,0xaca50000000106fb,0xc914015000005000,0x1406f38000000002,0xdef904480540128,0x1801400000de7]:=by decide +kernel
theorem a30:Q 480 [0x20804080400000,0x1418de3b9c0,0xa05016f028000002,0x820843209101280,0x300a812800000002,0x1090250208001200,0x1dbe0514c317873,0xb8143b5c0a9244a0,0x8200a00a39844a40,0x9090142c7c131387,0x67814057c0a10001,0x12000000021518,0x7d3a3e3b1d0a82ae,0x8504108908128200,0x928100a04002d603,0xafc0009c2e30bbad,0xdd5e28b829f85481,0x28205028a480a1d4,0xe962e0c1e3902815,0x2208281178745028,0xe60847c6082854e9,0xf4b0fd1981d39bd0,0xa828e900502d25e3,0x9000105b698e97,0x886782c09bc14000,0x4e8f002083a1c48,0x806d800660000600,0x60039fd08000e770,0x2801b680e4273,0x7815399e41248851,0x2b2060c80d4f02f2,0x3072f8000002082a,0x224000036c000000,0x318482480000000,0xa298e570286a3807,0xf815041000120002,0x8a6177c393c0a1a7,0xe050104800480001,0x4530bae0502869b8,0x7b8282082089480,0x290040000000030b,0xa995c8e28b81df85]:=by decide +kernel
theorem a31:Q 496 [0x90,0x25000024014530cb,0xe1e7e0501af02a09,0x20024000014530c,0xae1e6e0501a70280,0x92090001200003b7,0xc014530c9e050287,0x9780cfc000020402,0xa49245501800280,0xa80ed70001400001,0x4028208208240a40,0x1158000000185d4a,0xaf27145dce140029,0x600000048020a899,0x1e0b0581978f0f82,0x8482052040000000,0x14531e3e050280c7,0x8152409410210242,0x901453698fc3c5c,0xa030e0509013a60,0x48508f0f01080db6,0xc09aa80005001600,0x50000050000020,0x2242480200014054,0x7538000840012a6,0xdb97841121041320,0x66ca19048566db45,0xaeff0ab168005033,0x1d3e0518044400b,0x820822a05822a8da,0x2230545992492c82,0xab249155649a34e2,0xaaa0480910090060,0x10a965e9e0f10ee8,0x55ca15228a201046,0x28a28b60807c608a,0x2daeffb564f6bbde,0xd4378a2e8f944400,0xb82082016005a2e3,0x46d11177bc144555,0x9249641559268ac9,0x23bbe68a88048003,0x6c1a30a48641228a,0x82c8ac884164904]:=by decide +kernel
theorem a32:Q 512 [0x83f9e000000,0x10a00202a661b8b,0x8824909828000561,0xb08c0c6840000,0xfdf0000001084011,0x8800000000250010,0x87eb800420210864,0x209986e2e2422491,0xa191081b37e7bf1,0xc0ce101ace056403,0x1a01206041f7e802,0x39405053d7c20404,0xa7d7820a4939bd2,0x49240bedc1141641,0xc5d75028140baa82,0x2a64504958115605,0xebe990594cb37170,0x594330594a82faf4,0xea55a36a49248400,0x7d3800423180428,0x642104922a9a619,0x8400e670338406af,0x86590a831be7f187,0x18717cbe2ae2cb2c,0xdc5d919b2abe3d96,0x5569ab08cc66ac2a,0xb7be4023e1e08028,0xf7f48c564914d128,0x48648048645218d,0xd03dde012042096,0xc844124262164924,0x9249240000004103,0x1c8f6f5220000c80,0xe5f0001880d57000,0x850800003d9c0a00,0xc68002a7af8420,0x909d9fa85863800c,0x15021180a0379c00,0x1041511200000,0x1b0e00003d5d08,0x181200c0500218,0x1210c891068aa889,0x428c1b3e06028546,0x186c30c84000c090,0x6028010c0908644,0x883455444a1460d9,0xf030142a30c30c0a,0x82082c421882900,0x4000000000514174,0xaaf4f1450dff228a,0x10482000000028a6,0x199c3d1c0a036e05]:=by decide +kernel
theorem a33:Q 528 [0x200044d800,0x824c4106f88001,0xfbe0000500000002,0x5067010420be,0x20880000c00c0250,0x420083380036c0a1,0x4210410c0510c8a1,0x100ce1b8b8d900e8,0xf0338406cb816118,0x415d08024c620082,0xf802003314503340,0xcc20cc698824815,0xc855501d0e0363c,0x10415822400,0x330036c001afe00,0x6c380060018c0000,0x5057000424904f50,0xc0064000601cfe0,0xc035de00208e008,0x1f80008501420000,0x1fce902002310000,0x12400411d90,0xc904104909885924,0x9249100008440042,0x80a041205e020284,0x1d188000c0000000,0x2010844103,0x78800000c8000540,0x21000db00010a0,0x2800040508023100,0x800000082,0xf9710410a400000,0x28084102f,0x5003f5d05c8,0x4054fa7104813c91,0xa190039dc2b8810,0x1f02e23042001500,0x10a028002028401,0x1880000000000000,0x21017082a20807a,0x40000420000401c0,0xc03ffd011fee0,0x1fde0085014000,0x2080231000000000]:=by decide +kernel
theorem a34:Q 544 [0x41082,0x8443d00540d2052,0x498178f000000883,0x8a2df7d72e63b198,0xdf8e28a63117a408,0x8149202887fa5c7,0x83438e40a054a000,0x43dc001b70810,0xa0938e1121114080,0x182a03a9c610810e,0xf49248120a000490,0x242490142e1c133f,0x8873814089c0a004,0x1000017870050b7f,0x9630fbf02810f815,0x248940a080282250,0x48e680a21ae099dc,0x437c0a042e050100,0x90d74108008538,0x80010cf00500074f,0x8006600863801218,0xa0904217e8140a49,0x140ab77a4427c0a,0x3fe054842fc140b,0x40100900082adbe9,0x9097889f82c85bc1,0x4140b08200b41044,0x8052398040000000,0x5800b1456dc2be1,0x44b8a2c21ef14505,0x8140f8c5853ad9,0xe11e88f143ce2da2,0x84fc1212e209081,0x6066436da19908f8,0x2dacc37179249077,0x90566491d2f15864,0x6d3c6599a18e1b8b,0xad7c041104941002,0x10e00000020ab57a,0x6221e3e1e0b03bf0,0x508204a080107f00,0x28a621fc3df,0xc0a03ae05010843a,0x81107f000020ab4,0xfa641de0b039f058,0x2882400ac2002492,0x4504164552824124]:=by decide +kernel
theorem a35:Q 560 [0x1245208200a082,0x252489090142edc1,0x36788f381447dc0a,0xa08204a09129029,0xac0248000000048,0x4e17530c7bc5170,0x9ff0a9b68b608210,0x8f3a08645fa75342,0x86532194db10a659,0x6350df0298c5a01,0x40a25c7ea14001d9,0xe0500b01bae326c0,0xa3019820000111df,0x1200000010a,0x8d8ea3af238e8542,0x7742821000800000,0x42a35fa833c8dfa,0x15473d0aebb238e0,0xb7048df88238c465,0xd663b1d09bb6a6c4,0x95c663263a632cc8,0xec792191b9f0c724,0x4104a04a0803807,0x80502001807009,0x240270b8d6f0c,0x61c517099f0a0000,0x2236e0000000002,0x8357c8a38140a04b,0xe050412422420802,0x4804024a0400235e,0x1201385c6a78,0xbfc4fc517469f0a0,0x821601c204a08020,0x1408000ac0240009,0x9c2e8cfc316714,0x5c24fc2a28815a0b,0xe10411088ac220,0xa20016b00002d628,0xa49a7c98cbc31571,0x4514509024020820,0x900016b0000ebf02,0xa09a5e463e453e0,0xb048f050419082dc,0x31878145fc20a2ee,0xe38b7816320b30c5,0x9d5a8140ace38af8,0x16332150c8598aba,0x31c8a7c8a3ade0b1,0xa69371d42634e3ac,0xb26996cb71472de3,0x13f2dcacb7137897,0x96d965966565b3dc,0x49d965995bb9dd5e,0x6386572b6df98e23,0xec9ee10002000044,0x3c0142e9d58c3f5c,0xa222e0501048020,0x6db8142e7,0xd58c3f3c0a046e05]:=by decide +kernel
theorem a36:Q 576 [0x21,0x40c0c02a0085360,0x81a00202a94b882,0x4909bfffa8500018,0x2a00c05184a3c208,0x46dd0400000000a2,0x9928710370281638,0x160000102c000108,0x24927f4000280000,0x122092110217e,0x41578f4c457c,0x817c16493e0a8144,0x1448210281041041,0x42a93ba5df827275,0xca150a1204804000,0x145324de204e051,0x25f0284020484000,0x4800076f814530e3,0xe203e05126702c02,0xc1c2c020a0824bf,0x2495d00050000000,0x84124f009000011f,0x9238023ef1cf8d38,0x1117410523f1216e,0x249246e86037203b,0x5c60048bc2090400,0x514c3878913,0x814049c0a1040941,0x14530e0e2,0x2e0502bf0284020,0x4a080000000a2992,0x1f100f02815b8142,0x812820002400000,0x514c37f88038144,0x85c0a02081282000,0x28a6483c3fdc,0xa055e0501048200,0x9000000a2986f,0x7120702815381404,0x10250400000028a6,0x1bbc3fbc0a23fe05]:=by decide +kernel
theorem a37:Q 592 [0x28208128,0x245005215804083f,0x8000001385d4cb2e,0xf145c32fc2a10034,0x6365fe0d125ee,0x60822d9b2ef0841,0x4362940341a0d06,0x9a01a0d35148a212,0x88221114383442a2,0xc96a20c888200b4,0xcb7d16f2e71463e2,0x8281041590f0904c,0x310b40311310a0a,0x8899110410602884,0x510604122a0a0824,0x240a208a8ab55a8a,0x292089491082514a,0x80294b7c0282482c,0x9429001024008129,0x20012d700900120,0x28a61d7c4b3,0xc0a05fe050804094,0x10000000028a61d5,0xc411c0a05ee05010,0x81290200000000a,0x29874f103f028963,0x8144824b41584004,0x9245041645528241,0x408211df4100000,0x28a64afc41bc0,0xa05be05090240200,0x14530e8e1fbe0,0x512b702c00600081,0x475c0010924abd00,0x600000018005041,0x412431052008000,0xa2e1fe931c,0xa9c51462e2d71450,0x10480000048028a6,0x1cdc4a7c0a059e05]:=by decide +kernel
theorem a38:Q 608 [0xba3,0x89c7ce1f960c082b,0x5414104974275028,0x197b82ea55b7fdd7,0x550ee7f37f040041,0x41064a25a9100b4,0x8504124119109029,0x2041d1a441041408,0x337744400b8a8160,0x8a882019c151262a,0xc103388c160b21b2,0x4964d159a2b24b24,0x8a8220d020a502a9,0x4412868214125033,0x77514429b0546c55,0x482c554b164ca52b,0xa9d08141d41d987b,0xa28a8cdbd1a5146b,0x8a28dff914504220,0xcdbc11004082c020,0xcc1d105400105a20,0x80082d4408303430,0x20160820a0717503,0x3470400416089b38,0x20142aa5233c5150,0xddd4d3d0b3674800,0x92169463cd7c51b7,0x8a2829038828a041,0x250333f001241042,0x408242050aa948bf,0x1455357436742a40,0x1534f433ee026104,0xb2133740a4340168,0xa016492485433a8,0x62820820862ecd1d,0x7408438188001cc,0x1455ebd2accbc51,0x46bfc8a289a3a284,0xcfc5a664e28d5e66,0xe28a0a0820820862,0xa401020fe00001c,0xc014505d2acc7c51,0x469fc8a282208104,0x172ccbd4a24a0cc,0x9c205022b9663e82,0x8a4a8d92c2655149,0x6498ba52a965450c,0x50409412284c3c14,0x2b08810870310000,0x91455e7d32cbfc5,0x16519f8a2cc3c022,0xcc1e997b8a337145]:=by decide +kernel
theorem a39:Q 624 [0x1480167ef4,0xce9d1ee28ebc5090,0x5208000900082af,0xde993ef88ef82c1d,0x3c15041241004800,0x82afbe993e79,0x39f82c1cfc141410,0x4122802811580408,0x5f8000001385d4cb,0x397145d3dfc2a220,0x255809567bf04115,0xd519eb880993c788,0x828e3242de690d96,0x49a4365f649248aa,0x5108028e68120a2,0x3040a152f7d4f3c1,0x473a154f5d0a9020,0x84279e82103e9d4d,0xa01d83282659080,0xa631680502b1ed0a,0x503301c1e31c,0xc0a30198208a2cef,0xe99c78a38f141041,0x1676f4ce1d1be2cf,0x1c5e5a9dfceded09,0x2890745a28608d10,0xa04c1e455dae0706,0x49d7dcfe6fe08281,0x410920728802214,0xe08c082344280a40,0x4555c55820805c04,0x1101041041450301,0x195a9100b40a4282,0xb29204148820828,0x1056086350350cb0,0x2b0431b397416196,0x138f489008040000,0x58186c060148045,0x3a70129273e24504,0x5141059159208088,0x34b39781041b02c1,0xa4e1d022b40a1415,0x11b2546c82caa292,0x2a94aa5956408960,0xd020d84209cb4102,0x8504951446c82caa,0x2905893494b2aca5]:=by decide +kernel
theorem a40:Q 640 [0x2,0x547f4ea145a686e2,0x8f5e8ce2d1fd3a80,0x2d342f4838b477a,0x2f8b46f5467a2fa6,0xf38e2b09d652b5d6,0x4232d746b45b286a,0xc4281337943565b1,0x56e2746d8abb9fd0,0x9c20080000001800,0x10a981ea8af11fe8,0x55ca151452288492,0x34a3010888538460,0xa27c42800c888b6a,0x2eff8ca2ca311444,0x45105145031100b8,0x8da222a0a0865204,0x14514514ea45140b,0xb3504254016816,0x8a0584288e820580,0x5a05805a34374110,0x80001631c400282e,0x2c4a238900942f,0xb510009248629249,0x24134904d250fc44,0x42b002e0820822a8,0xda2230545992492c,0x82ab249155649a34,0xe68ad0de85f68b55,0xb53b6a29b00848b2,0x496c33274ecb6d0,0x5d70f855a2cca189,0x957191407b9fd09d,0x1011441462a118aa,0x34b0a0a089ffa201,0x688881481051b517,0x7ba28a7522a83e85,0x4108208202a1432,0x2a2464c8ca7fe016,0x4320b29948100000,0x744141782503,0xc0b0410331975d14,0x32ab6447649a0b20,0xce4c5e4d1591a723,0xbbe68e179111002e,0x822a058208aa340,0x710513ff8aa32490,0x5960b2590c934564,0x8668e178ac901408,0x20a492885a010426,0xe214051432220820,0xa6e4041106960409,0x414a1b8272d040a1,0x41254511b10a6c15,0x4520b154964caca5]:=by decide +kernel
theorem a41:Q 656 [0x144808000215535d,0x530ede855ca15209,0xc50492480a298e9,0x86e299e051c81520,0x4a0924901452fd30,0xbc1d9c7205028000,0x85222020a638080,0x210052fc0005015,0x4a00000000860,0x12270822aa0d0502,0x1ee00143200d8619,0x2800006028000430,0x1912112208aa250a,0xa010ef0285401860,0x32408210c82190a1,0x416086428a58050,0x2894280001402c0c,0x3618648104208219,0xa10432090b82201,0x5a046045c2810c7,0x60cec980369114,0x8a20a491808b4230,0x4310a00301562319,0xb644424014100000,0x41584f4ca5bc48b,0xc160fde0a888016a,0xc0ac104575822a8d,0x21c4460a295f2492,0x5905960b24934564,0x9a529e68a8282082,0x821882900400000,0x514174ab49f1,0x451f7f228a02147f,0x74085f8000020ac1,0xfa6511e0b07cf292,0xf05804a4b892d404,0xa3b8ae89216e2494,0x8f88502491592492,0x491280000004b8ea,0x60500b2c84488404,0x53188228b18d0a0,0xf0702854018c71,0x3028c090ea400169,0xa43a43c51efd1bc5]:=by decide +kernel
theorem a42:Q 672 [0x7455bc0,0x10544f3f05,0x82c227ca73c15d00,0x3a0000002ace0120,0x82a279782c16557,0xe537e0a00401400a,0xab8000028a6551c0,0xa05043f028282058,0x412481408ac02000,0x48000001385d4cb5,0x3f145d54fc2b3aa8,0xf8da9fe371b99659,0xd1334b66b26b26bc,0x7cc709a6b8fcd34d,0x341005a527f537a8,0xb8a42f152552f050,0xa2d2937a878a4271,0x6a5e902400504024,0x514a4bcf1e2a0e0,0x5152702820844840,0x9410049008050200,0x2b000009009c2e3,0xbbc351f145c117c2,0xa5517a87842a0e82,0x1034284216505820,0x2a159168b66bf2e7,0xa192850c801e2e01,0x6c80e37180a30bef,0xa47c10410526c04e,0x8062511305a0100c,0x44c42c44104180a4,0x1023248150348504,0x104154ef0415034e,0xa042a33820858044,0x104100a0044d8129,0xce10020a7f8a7bc0,0x9aa8000000500160,0x12041a77841035,0xa10a6fa089c10c6,0x8a2f8072050cd0a0,0x2c0c321460eb,0xb29ce2066537c411,0xc623acc7598e84c2,0x76a6c48cc8f0f863,0x83391966419c31c1,0x9c8e2f8c98e44b40,0x48006006c0043008,0x6448822aa2250a04,0x3fc0028540186186]:=by decide +kernel
theorem a43:Q 688 [0x24824d20,0x220e050c3f,0x87cf15bf0281411f,0xd2351442c1040172,0x840d410432142229,0x60a2092850001862,0xc051802d108a28,0x8302091505041212,0x411414ea75220ba,0x8b5a7a52de291be,0xb6e282e820824828,0x1040208285559f54,0xa27c742ae50a856d,0xc148008601202828,0x901202833c744275,0xaf05249249145101,0x4411064088b42306,0x8857510644520820,0x52201690a8a28d69,0xd14504914677e880,0xea20808d69d00000,0x10acf813b71684d8,0x400000005000c00a,0x248a21040168508,0x206a086428473088,0x9d7824a14181a200,0xc06601ec60280924,0x112822104a29420a,0xa6e014124164a108,0x3a80005a6b2e95f1,0x48cf4ff1524b142a,0xde9201555c241014,0x5358fac3814117c5,0x3dc0a9225240a090,0xaaae12012028a52,0xae7af157f02822b8,0x1502ea20d1fc1009,0x20d4bc0388210aa9,0x494f145557754ef4,0x2a40835770822704,0x31a10aafa086448a,0x3b8055d54f40a19a,0x2a4e00030191206]:=by decide +kernel
theorem a44:Q 704 [0x9cae376deeca,0x8ae57b13b1b21fca,0xca4e34d376420006,0x480301400860484,0x322441a2aa2250a3,0x90b80050a8c30d8,0x6182081282000000,0x28a61ffc581c0a2,0xbfe0542000604803,0x140086048432244,0x1a2aa2250a30aff8,0x50a8c30c31395c,0x6edb0ef2ae319ec4,0xec6c83f2b2938d34,0xdd90825006048030,0x1400860484322441,0xa2aa2250a308ff80,0x50a8c30d8618040,0x204a080000000a29,0x87f715f7028af781,0x5082500604803014,0x860484322441a2,0xaa2250a30af78005,0xa8c30c302084162,0x10401556f4810310,0x900b600a282d,0x8bead79c51495fc8,0xa280020800000050,0xc5796315df028253,0x8140409082042156,0x7001200001200000,0xa189f0fce2bae050,0x49f02c000c008009,0x55f0a083492b9e80,0x88b800500054015c,0x70050150000ce571,0xb8dc6e559671a2b3,0x59659355793caa9a,0x69a69a6a50002518,0x80250280106dc219,0x80a898440cc5544,0x4a14322102502854,0x4a2502b230952802,0xa310000a81400db2,0x632e1908202a71aa,0x3ff0ac5449212850,0xc8844a15015180cc,0x60a84120400074c0,0x443c018814311e,0x1f5c0a05048f15c7]:=by decide +kernel
theorem a45:Q 720 [0x84031a0031,0x88e8c406516c2084,0x937836322440d00d,0xd068c6eac0670a,0xf1b8dc6e659671a5,0xb35935934c66384d,0x34d34d3600000020,0xa081369000320000,0xc00005010804200,0x42050026d00101,0x53220924250a1900,0x3cdc2ac803014616,0x27420940009180c0,0x5002180c86448822,0xaa2260a0499c0797,0x8142a36030d86c84,0x12800138018d0021,0x80432244115514a6,0xfa0497c002854603,0x618642018d000363,0xa310314484109257,0x6c818820c029460,0x6ad28a0400002000,0x42492068012b700,0x140000c00001102,0x18e414a1b8256dd5,0x5dc205022b5292ea,0x2b2cf7d495126fb1,0x4927a9229521654a,0x5800020080420b0f,0xc91540014002c2e0,0x280a8000420068,0xc00b42d420930,0x16a2491c48a20680,0x69a3600004924105,0x1445681409281449,0x548608a891450494,0x4e44e14125028144,0x82814ea4710514a4,0x7e9248400634006a,0x4c03604c0cc04066,0x8908491b892c1ea5,0x101a063429460680,0x4e571bb6dbdae7d6,0xbf1d89c49b27fcae,0x571ba5f768001000,0x20a4960f4200006,0x4000095b8002104a,0x48c6800043019,0x1210822a8937d42a,0x8048bc0a15006c30]:=by decide +kernel
theorem a46:Q 736 [0x2090400000,0x514c4bb8b5f814,0x141c0a9948a21608,0x200b42841555054d,0x7081685058444fdc,0x1446428000c19058,0x3014600b4445402,0xe08208a8162a0171,0x546b2e2230516b78,0xac564b27cf258ac1,0x559249a2b24d2d5f,0x58aa201a6c10411,0x5462a88add111824,0x92492cb27c962b21,0x5487249204310000,0xc001431fe5a3c5,0xa9c0a39028410400,0x28a659fc0a39,0x169f028480290400,0x18800082b1de9969,0x7967782c27bc1511,0x1500b820822a0596,0x8f00b8aa358f1118,0x28b43c562b2cff2c,0xef258ac924164324,0x1659be0b151582d5,0x5d8dc17282e505a,0xb5e715d61e99f28a,0xe5b33cb287955955,0x95caf65fb2bcb284,0x1208000000014532,0xc9e2c8e0504e7028,0x100841647880,0x32000150000000,0x212200000003,0x84000b17800420,0x500577d01c840556,0x3f10492128512800,0x60a80e4f02e23031,0x8080481000c40000,0x28a658dc0a09ae2,0xc3e0509004000002,0x8a6201c58bc0a2c2,0xe055902092105821,0x90a10548c6a0b227,0x44020b408c85024,0xee00143200c36186]:=by decide +kernel
theorem a47:R 752 10 (p [0x12351444282080,0x2d0a10350410c850,0x88b4144128500005,0x8c41600c051802d2,0xd00030006028010c,0x21912208aa80942,0x81080050a8186c30,0xc0a08208208620a4,0x118800000039802,0x8a0ba55b7f8a2949,0xf914508204a08000,0x90000001453105e2,0xdee05051f0282820,0xb108208620a40100,0x398028a0ba55,0xb778a2945f914508,0x409410000000028,0xa6209c5b9c0a0a1e,0x542094018138018,0xd028010c89086448,0x834554449bea1461,0x2c7000a151861b0c,0x3028205840944849,0x205022b008000000,0x4e17532db7c5175,0xb3f0a02010252040,0x1453103e2d,0xae0516c702a104a0,0xc09dc8031a4cf02,0x8010c89086448834,0x575b3d4449bea146,0x16c7000a15186186])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23)))))) (A (A (A (A (s a24) (A (s a25) (s a26))) (A (s a27) (A (s a28) (s a29)))) (A (A (s a30) (A (s a31) (s a32))) (A (s a33) (A (s a34) (s a35))))) (A (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))) (A (A (s a42) (A (s a43) (s a44))) (A (s a45) (A (s a46) (s a47)))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=p0 B p10u2d2 p10u2d3 762 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d2 i n:=f7 Cp10u2d3.safe ok
theorem a0:Q 0 [0x5b2d,0x1b3cd6c1afdb2d1a,0xbce4a70a634f82da,0x6b823b608ed35c2e,0x163479c94c67e531,0x6171bb79379b4d66,0xb0f794cdb4d65335,0x80c66f68b85b610d,0xdacda6b298b3ed29,0x80ed16d66d3594ca,0x6187298b6f0ca7cd,0xa0d7298a530238cb,0xd54d8c9d5e406a8c,0x7c62eaeaaea30f55,0x6630757901aac335,0x8bff517beab3fdeb,0xc9ac3dfaf203067e,0xa4be7535ea2c701e,0xa4b0192f50bf80c0,0x7aea03f4906d14d0,0xda94206a94362ef,0x1b42a453173816f,0xa94206ac1b16b815,0x120a62cf1cad4362,0xc75a86c67d8ed0a3,0x929879c14c1a5335,0x86f0fe53156a3901,0xb06f3c8343787f18,0x6c634501b3457e0,0xc07598192db16b15,0x516b050759818531,0x5ba157c550285056,0x683769ad6a6f2080,0xf5067a2436a3045c,0x2ab56a080d6a1b44,0x822ad6d0efa2994c,0x50406b55aa156a05,0xb20a9c6820a7c0a5,0xe0828f02c10466b1,0x43811c1188230238,0x20a3d735b4d72d82,0x3b4d653b4a66b02c,0x361ae0a031608cd9,0x9c816f82c419af38,0x117810782c013cec,0x4fe277137899c4bf,0xf2257127891c47e,0x237117889c462311,0x887c42e20f11f223,0x103cef761ff01cec,0x3ee23e4d61ef119a,0xc3ce1df019ac3afc,0x9af36031790e785d,0xc2ce031447330538,0x23c03e0250034600,0x1a30346420068c00,0x346028c0a60d5a84,0xd5a8c3036073e4a,0x6c154a0d06834de4,0x1a6871c6068c68a0,0xd35e6014e40df8d0,0x681b71cc1035e058,0x208c4ee069c40cf8,0xe600cbc14063ca7a,0x94cd70a61879c94c,0x2fe532994c06059c,0x9bcce19af3705018,0xb0d7292e7302ee16,0xf0b3c94d82851c58,0x11f9cc05fc16003c,0x29c82057c73040a,0xb816053c68200c4d,0xd8e6082859c0189d,0xc29ce4a6032994ca,0x60302c0194cd7390,0x1f30072051e08c06,0x8b9cc05bc1180c27,0xf05808786c09b82d,0x501aaae4d51425ea,0xca12756554060b54,0x505c8d07eb9417cc,0xa0b0192c062ebc39,0x407a80e5e4594554,0x972f28379ca11f96,0x5057809400d18006,0x8c0d190801a3000d,0x180a30298356a103,0x56a30c0d8117101b,0x466cce0aa5069a0,0xff18d141a0d3421e,0x2500346068c0034,0x6420068c0d180028,0xc2d01b5a8356a100,0xd8c0d86b06c08389,0x552814d141a683f,0xc0a0d3400fb6b283,0xdf1a0efdc9b8dc2e,0xb81ce0df3517b937,0x1a2e0d835c37cea0,0xcf0dea1bc29bc831,0xf36682fc16f282bc,0xd179345340fe0250,0x346001a30346420,0x68c00146068c0a6,0xd5a8430c0d5a836,0x29c482a941b0d60,0xd37906834d04f834,0xdc37809400d181a3,0xd190801a30346,0x1a30298356a036,0xa825c60806c606c0,0x47c11a9448087528,0x34de41a0d340fe0d,0x370dfb6b281df1bb,0x9340df85376b80ce,0x5f340af8d17013c,0xdc1b0239ba80fc36,0xa301b80bf0a1bd4d,0x13807c02e2ca4b3,0x401e68bc9bc9a007]:=by decide +kernel
theorem a1:Q 16 [0x5b0636,0x13bc630423781608,0x42f10460a8f076e3,0x9820a06ef2d81bb4,0xa7e537297c66d18b,0x94ed2980c0b19825,0x7920b025f1937985,0x2728f945e1b0a1f0,0x50a78b0a0f2dfbe7,0x301ef0580775869a,0x8c31b3304ee41a30,0xc693fc0b85434031,0xa30240180a004302,0x42191220d1551128,0x518093c0c050a8c3,0xc300906e018dd58,0xd31919c6420068,0xc0d180028c2d06ad,0x41ab53666100d8c0,0xd829f06c11890552,0x8341a0d068d85028,0x376d6527b93bf1b8,0xd23fe175c41f1eb9,0xa8bdc9b8d1706c6a,0xe6f3a92c9ce4df0d,0xea1bc29bc935c99e,0x686dc2bf2849cde4,0xd263e1793453561a,0x6a3025f8c0d18634,0x96e8680018dd5803,0x170a00430242191,0x220d15511285180a,0x5c00285461861804,0xa0068c31a0d19080,0x1a3000d18d257814,0x605306ad4206ad4d,0x2538c3036091c406,0xc359b87f82a941a0,0xd069bc834d24f8c0,0xd18d141a6bcd61a6,0xd492e30118c31a48,0xf04ee463490e05c2,0xa104a00c0918d180,0xa00430242191220d,0x155112851808fc00,0x2854618618035280,0x1a6323f8c00c690d,0xd0801a3000d181a3,0x298356a100d8c00,0x6b506c11b8902aea,0x5814f528341a36e4,0x1a0d06837623beb2,0x91bf1a467dc9bb5c,0x4171e79a3afc6e34,0x5c45f0d8d3cdd461,0xe1bd4364bd453451,0xe22f3435e4571652,0x279bc9b85e4d14d2,0x23ac34d460231863,0x487e0d1908250060,0x4ee4018d21b8010c,0x908644883455444,0xa1460227000a1518,0x618602d9085e208c,0x611909e107c63042,0xb8160069b0466b1,0xd38e608288d88c6d,0xf2d35c0ddba88c81,0xf39b4d6532994cd6,0x58cc1188c40f206,0x9e0a031620e326f3,0x47a901e1b36ae3f,0xf1fbc14062c41cb7,0xef9cc073c16019d0,0xfbd6487ce3df080f,0x5d72101e7a146a84,0x62766ccd7223e41a,0xa7605018aa37a461,0x34d13b5c840551b,0x10b1cc2c5fe2e715,0xbe03d66851889d80,0x51eb1c806f81401,0x7f61e38efc76f8d4,0x5ee667c9b8d1d7e1,0x1e118e9e766e370d,0xfa46231a39bcdf7c,0x97331cf8b7c55fa5,0x7c6f2231cb9a19fd,0xdca6f26bcf48f934,0xd02b809400d18006,0x8c0d190801a30c68,0x14605306ad4206ad,0x46181b376203608e,0xaa5068341a6f20d,0x366630346345069a,0xf35964b020843224,0x2190a0eab01c7a9d,0x8c68e1d13b918d15,0x13809e16086448c6,0x8c89033f18117ba0,0x512851807fc00cb8,0x1402c61861891bf9,0x229248ac56377271,0x3891592c91637231,0x452647a462e14902,0x78ac98d8dbe37a46,0x4c8f12738dec1ffe,0xc959ef587df063f6]:=by decide +kernel
theorem a2:Q 32 [0x6dae41e37,0x1a3bde9b8b65b41e,0xcf31d9b83783f375,0x3477a9edc378d419,0xa3b41a2c4729a69a,0x3b34764e27c9f492,0x7d15932b27138915,0x9ebc5781f959e9c9,0x31be1d93e8ac572b,0x273cc77876496ce2,0xfab66b73993a567b,0x5ed89ba9b09b0a2,0xcdf436686cdd4b62,0x3c611de2c30d96c0,0x669ad168b0dea03d,0x4368301c2031dea7,0x9f01b0e11d86c371,0xb3cb9e3cf0f0fa77,0xf3bb9dbcece75f3a,0xb9d3ce8e73f8d9cd,0xce5e72711dccd763,0x8dc6c4671fc1f9c5,0xc06233878ecd64b0,0x19c1cd64b35a2d16,0x6ff3539a7c066b33,0x7985cc1e033596bc,0xb0fb6b9078dc68ef,0x7a6ed4b68334dc68,0xef48cdc1b37feaa3,0x1d86f1a833476833,0x7b8ecdde2394d34d,0x1d9a3badab5b373a,0xbe80d5f4dbeaeaae,0xaad6cdaf5bc0f80c,0xd9f5b3639aff5ad9,0xadf55754580c97a9,0xabc064bd4d4e69fd,0x5463bd4d0e03d4c0,0xe5df01eba9ce5d65,0x34bca1b9437282cd,0x1f2fbab0ce6b3598,0x6ce61b9416c339e0,0x7c06030dea687d49,0x64b0d97ff49fa82d,0x860333f86c360b1d,0x86ccefb6b9063bc6,0xe3477bd376a5b419,0xa6e3477a466e0d99,0xbcdd4d1dea6671d9,0x97c379078bf1d88e,0x534d347668ee5669,0x95cd7d993cdf5066,0xfafb35f66991cc7e,0x83459a6374198bcd,0x41cadf66a0cc4e61,0xf25a0cc2e60f4198,0x1cbfe1b7d97ddf64,0xb41e2fc76232e7be,0xdf6fb3d9a5ef3446,0x5e735f66becd5586,0x6fa035988cd6188c,0xf6fb355b99ac3018,0xc465dfd2780d561,0x80cbae2311973c06,0x4b25becc6a8ec465,0xc7db5cfbc6e34778,0xd1def752df96df1b,0x8dc68ef48c365af3,0x750de519a3bd4b4e,0x6bedf72e19cd1dbe,0xcb3e68ec77b6ba1c,0x68ef7a6e377ba965,0xcb1f8d1def4dc6e0,0xd961c3723c4b3750,0xde3195fe1259afb3,0x1c268ec76b604108,0x6448432142086448,0x432246a0ca046a76,0x31a8b44ee41ab0c6,0x8a89d23168c08cbd,0x289428c27600140,0x2c61861a6a30c577,0x2b78c31a56704ee4,0x1a30c6957c0b855b,0x412818604ee4018d,0x23b8140086448586,0x44883455444a1460,0x27f000a151861860,0x64975b62d62aa2d6,0xa0c0759ad1f3a1e,0x3c5502850456ad4c,0x820341b051208a83,0x769ad326f2080f52,0x5a341d5120325822,0xe1533689dd14ca62,0x82035aad50ab5070,0xd0aae3294d998c77,0x28363294d2a78170,0xa08964bac0a50d93,0xdc6284aa502ca2c1,0x7be877e3940a141,0x15a835f52c56518f,0xa92a24df60aa5826,0xf520b1552a950aa5]:=by decide +kernel
theorem a3:Q 48 [0x920da36d4,0x36890890806d0a8,0x368db52ee1668909,0x6f4101560fbb52ce,0x6fb25ad43695f0,0x835a86d2ae1f6836,0x7680c5a94f0532,0x98ab50286c501b01,0xc4c00f01436280d8,0x1406c924927d0192,0x1b2728c917124920,0x34a3a4fc9c29243c,0x480c07b5c28ef0ec,0x925ea937d4524978,0x61b140713c1b27d,0x518ac9c49c4e2456,0x2bc49c4e24164b15,0xa4bf14596d24f876,0x4c8f0ec9f718dead,0x9cc9d2b3d82f657d,0x48fa45f7a6fa90f4,0x83ef70ef7b877bd2,0x7d51abbd377bb61d,0xe158af12713eec69,0xe5f2b2938d34dd85,0x6aabee6dd1aeaeaa,0xeaa80d09e2b0192c,0x568ff3fb9eff515e,0xaaea77fd407a80f5,0x45a3dd1dfa8ec068,0xe7d4d1e0346f92f1,0xbfa995cbde03d752,0x6a7bd3517bdc3bde,0xe1def49deabee6dc,0xddb6ca8af12de276,0x34eef95f65271a69,0xbb626a35cd37dd5b,0xecd31a19cd41fa03,0xd067ef36145e28cf,0x41cacc66c276f3b3,0xc28b463a2fd066df,0x34b86d063b4188cb,0xcf098c768345b88d,0x870a2bf0ce8a77dc,0x24d4f7aaa27f7b87,0x7bdc3bde93bd571b,0xeeaf6d9515e3b13b,0x1a75fcaca4e37d34,0xddb6d73ef6f7d376,0xa5bc7fe371a3bd23,0x1da25cdc1b3ab9ba,0x9a3bd4963bcb786f,0x1afb3476fb4478ed,0x10efb94d34d1d9be,0x8ef5de4b0f7aa92f,0x7a6fa87f43bef77a,0x3b437ef49cae376f,0x7dc3bcad6e57b13b,0x1a74fcaca4e34d37,0x6d877ae31a19f1b8,0x77bd1dea8073f3e3,0x71b8d1def4367473,0x750de0d9a3f28cd7,0xdbee57db0e5c339a,0x3b34d1d9a3b2587b,0xd5497bd37d42fa15,0xf7b877bd272b8ddb,0x6f476a9ffcfbfb13,0xb1a73fcaca490f1a,0x69babdbd158ac068,0x4f54064b57d25a11,0xd07eaeaaeaa8ad16,0x4b8d9f5c465b15ac,0xc47a9aec7a80cd9f,0xab0c07a8ecd68b41,0xba0bf51d80d16827,0x40feac301a2c978d,0xfd4c8e0335eba8ad,0x2ecfa2b158ac568,0xf1596eb68073ffc,0x6d16b3b996c762bc,0xfacf30eb3f4568b,0x25c6d665b15acd66,0x5b8d96eb6735996c,0xc7eb35996fcb2f8e,0x27f7c5067efc4468,0xbc7d45e47f1ff2b3,0xf39f7e367d78de28,0xb45a0e56b3c4471b,0x118ee367cf419b1d,0x673b41a0cc5e2311,0xa0c7683bf788ee62,0x37992f23e5b72c7e,0x3e3ef4924f7e5b37,0x6db08c96b3b9e1de,0x31be1def446b3c51,0x68bc4ed888ce3e69,0xafd6649a69ac3376]:=by decide +kernel
theorem a4:Q 64 [0x1b52492a,0xe376f70bb13a9541,0x66ec2d3a9cc35563,0xf962f89648b89350,0x728a4ac3f2a6cccd,0x171a0924824824a2,0xa05028904504904,0x945140a050a09209,0x2492c1249f500d18,0x1a6d832ac09285c2,0x822b24868168aa1d,0x6054aeb024ab5220,0x8a08ad2591cd0a89,0x24901921b27139e6,0x48a492c9f406ad75,0x5b9389c480c96032,0x5e1deb87fc3b2546,0x48beea9efc03d49c,0x1b0d80f0b89a9ef5,0x5583ef4d45ef70ef,0x7bbd1d93bd571aae,0x7db7bbddeaaacf55,0x7ec4ec6a79f2b292,0x43c69a6eaf6f5188,0x80e2b0901db0180a,0x6e0a880e2a880d14,0x4068abfd54f01441,0x1608d101a2034406,0x325a20301abdc1d,0x6d52383aa20306d0,0x51045459075b55de,0xe440608ba8a8b24,0x92c1b4a62a2c8228,0x2034906d1a1b573d,0xa9121b0806f76adf,0x42a0da36d563854f,0xa0db44840558436a,0x9dc42b50da8fc684,0x76b50d92c18d06c5,0xa9df1ada9b053298,0xab51801436280d8c,0x3605018a0360389,0x81406c925464b0c9,0xf536486d5be4e254,0x64929b55faa5c9c4,0xe1492182d37b5c3b,0x24917dd53afb43fa,0x8a4e4f06c36282e2,0x785ca346068928a2,0x8ab5d1567a28ab1d,0x10510557e88a8acc,0x925a2b356e70b9da,0x2a839159822ea2a3,0x1b24868acd159a2a,0x80e168828822a31b,0x44568acc18dc2d45,0xe0a85d14ff830b05,0x104546360a5df01e,0x2a31b0450528e925,0x5ba557aa9d054fa0,0xdb44cec961054ba1,0x546d630b59c2d138,0x202ac0470b533811,0xa9d8c231dad67787,0xf0a0f49f710b1a16,0xa8f10bc078ab10e0,0x25bc0a3d630c5781,0x40628f580e260509,0x3f04904904124124,0x1251050281448228,0x2492a304927d4406,0x8acd36c1250b8504,0x924860920924fa8a,0x28144e42e1412502,0xd152fac0a89d6049,0x49bf48a67c114159,0xa4b239a1512a8754,0x6a7f57d01aaa775,0x7557554535a9bd5b,0x980c96b353388f55,0x2feaaa2cd68b35a6,0xdf51d80d32fa8ac3,0xd4d7a80d31fa8a03,0x25ea9670180f5175,0x52bcbaa93e5f548f,0x286d47f286e50dca,0x2df7d46f2fa6b517,0xcee56186d44e0396,0x461b259ad36e1b1d,0xea95f018b730d9ac,0x3698701ea1b0da55,0xc06286c761b1437b,0x6b8c78dc68ef7a3b,0x50f9a3bdaa85d41f,0x8dc68ef48c76a073,0x706d35e6ea68ef52,0x58ef2de1bca335f6,0x68ecc7b271de5bdf,0x72e19cd1d9a3b347,0x63b24925464fa032,0x4364e2712292a327,0xd01a7fd3ee4e2712,0x3c3380d32f877aa,0x57f0a3bd534f807a,0x938361b01e1728ed,0x96a7be279ed4dc26,0xd96a77e14e14d3af,0x5b4d70470b4e7ce,0xd38f15b4d70b85c1,0x194d37e531620ed2,0x4d64bb4d66b4dbda,0x6bb4d769aed3594d,0x35f6a69ca7ad0194,0xc5018b6f0c925dba,0xea5329a5fca62dbc,0x329da94f298b6f0c,0xa62da9374622038a,0xa29b84a30929c060,0x3a1f82a2038aa24a,0x2b344068c2e028a6,0x7c11608d124064b4,0x406034cba2034406,0x34c783a94d30e0e,0xa880c1d4a603045d,0x4544d6492c129a5f,0xc127022ea2a26b04,0xa653151358228203]:=by decide +kernel
theorem a5:Q 80 [0x24ef4127528,0xaa0e468396072277,0xa08b850490492690,0x4925105361c14092,0x89cd770450490494,0x4568d2a904958125,0x22d1740b35d024a2,0x4115321d2208a8af,0x9d244a150a890a85,0x51446360822a0582,0xb14c5406d6f0ac54,0x64b00b56994869b,0xca42b118aa2d9f55,0xb2f199e0a3006059,0x2482c11aabdf86c6,0xc7cd1582ca2c1192,0x8b922d7e0b058a83,0x41a9361e018d001a,0x32c41b1ace2906c3,0x48341b0d231ad7f1,0x4834343c26638c96,0x66ccc206814463b8,0x3608c482c5eb8c01,0xa05345181a0dcb57,0x29a28141bbdd492,0x4b5dd5de9bbdd89c,0xa82cddb616955a0f,0x997f89ca3245358d,0xf9594555178dcb57,0x345c2ef4562b01b5,0xbd50192d5a4974b5,0x9d5d55d55018af03,0xe03258ae925d26b8,0xd96eb60311ea6b62,0xfea0360feac301a2,0xf5a4d68b6afb55f5,0xa4068b6a7b51c068,0xba755cf80d69e6bd,0x75cd3fd4924b4df1,0xbb6d8961ea4464b5,0x9d3a9cb97cc3a715,0x9e2ddcf13893446c,0x573582eb3119a6e6,0x19ac3db7ba924957,0x1bb6d852647a955a,0x5e0ba4da72e5f0b4,0xaacf7ccafc4e2453,0x589f95607caae371,0xb85dea2d2746945a,0x3e8e45168ba28b43,0xd105105a0e88a8ac,0xd66cff45674d288a,0xd159d34a2b315e07,0xd1a6174a2b306945,0x9ee09b0b62383916,0x3826bddb3bd1156,0x62a2aaa0c2c164fa,0x2080f764b4450616,0xa2bff0454636b35,0xe782b8f05670b141,0x14158f82ce706905,0x9be0e04166bb33c1,0x4cc70502997e08a0,0xceefbecb70753482,0x5b07534c2e370ba5,0x52082cb7735482ca,0xf4ac2d88eb02b875,0x7dfcc30459d8aa16,0xa535325c15a9b330,0x4550b50bc078b0b5,0xe3a4b7f57df96e68,0x542a58bacb2c8141,0x43227329c642acb,0x25b06914ac0d586,0x3695b7a0164f84c9,0x744e190a187e0118,0x1577a850577e00c0,0xdde8c051861b0a36,0xf41241241241c082,0x4a20a05028904504,0x926460e269049049,0x46b68d2a90495812,0x52a8b01d60570e89,0xca304524548a0513,0x91208a986e910454,0x576e92250a854481,0x18a591ec878c7f1a,0x8c771046378161a,0xc530466b633859d3,0x4c119ad8be299489,0xd88d8af290c4f84c,0x2d88f217216c3f61,0xbc1181668b3823dd,0xb0be0a23161a6c8b,0xf782c4188d75f22d,0xde08f76b4782c162,0xc2a154518a8d068,0x208a81656c530901,0xb09c02d5a62a0360,0xf85652182f2907b5,0x581e8928b01e22bf,0xf90b05180302c362,0xce0b28b0464ac3e4,0x5fbc2741608d55d3,0xc9167f0582aa2c57,0x1c57debe711e4f11,0x446bdfc57af8aa7b,0x41c6c462a2c468bc,0x7f6838dab8a0e271,0xb14471b5e7a0d78e,0xbbf5dba0de683155,0x1446b0f5506baf54,0x46ba7556de0d06a5,0x34603000d194ac,0x1b173e2906d348c6,0xae5c1b4d20d14834,0x2e3c02d2e1c25bf8,0x40d028362cc45bb8,0x9058b6f06e5b3814,0xd141b81a05345028,0x3762495afe376d96,0xaf852708d69eb335,0x87987b615860b59e,0xbefdcf1389648a68,0x8d68e6acff0a2359,0xbb0d65e69b85cb27]:=by decide +kernel
theorem a6:Q 96 [0x2081,0x404302194300804,0xa75d74fa4920287,0x778a52ee63f0286f,0xb806f81512890410,0x820820aa24429908,0x2b2008001cc001c,0xae00185cee7cb972,0x4c6e28bb9c2a4082,0x10c822710c2083b7,0xd05820ebf408055c,0xed7408003b3c0180,0xa29b4a5bcc5e28a6,0xb7bcd7638a2c0200,0x808e875fc1a46448,0xe4f1009199249248,0x28ab8fa6d75bda96,0x7145b5bbf6835c51,0x5111504c18c10408,0xb209823a0888c863,0x324925924920a2ae,0x1e9d5d5faa57c517,0x50678a2a22026026,0x8a881175388098e,0x9f041ce232393e2b,0x88722ba490dd2692,0x4828ab7fa7574bea,0x957145d5bae28a84,0xc090000021912,0x420d1511403603,0xc36218c30028a6d,0x2033138a28a29bc8,0xa280000b00009248,0x600416536987e3a,0x3e0b1c3f018f0500,0x2c00000920806,0x19030030030020b,0x29b4c2f1d0f058dc,0xf810782a10004801,0xcfe000039ddcdee6,0x701cbe8072b84239,0x3c49240e47c4301c,0x7f80d800e271455b,0xbd294f307b8ddc5e,0x28ae176e38a28000,0x20005249240300,0xc81801800e270008,0x2ca4a660782c1636,0xfe02fe0a84000000,0x4000108a08200,0x18514da4078bf1,0x453728e683fc5140,0x4a0068c06001a321,0x346068000a30b4,0x6d6a16a100da141,0xb1c3e2385c482a94,0x1a6814d141a6801f,0x6d65707e37726e35,0xc0f85d737fdbee6b,0x7bf1b8d17379c36d,0xdf3756eb86f50d92,0xf514d6e7b71cd6df,0xb6dc597366e51f93,0x4d1793421edaf249,0x571bb6c3bc2924b2,0x6954960ba4da7369,0xf53bdc2d2ab49f33,0x9f1389344795955c,0x6e37604904904925,0x1050281448228248,0x24824924b07134a2,0x2b46954824ac0929,0x140ac0a241152a8a,0xcd606fbeb024a272,0x8c114915323d2208,0xa8afbd244a150a89]:=by decide +kernel
theorem a7:Q 112 [0x219a4510ca24,0x208208219869a099,0x3d8551545a7b0882,0x886442305460cc38,0x2f006600028a4b09,0xc936b8a28a288f91,0x454a007b0013090c,0x20b07eb808992,0x111585fbe2480320,0x6548630198028aab,0x7c066cf1451450d,0x3f228a1200084469,0xa11fae020556ab10,0x3f3c00300c8003f1,0xc000019c16530b36,0x3c160b033f1f7f05,0x240010a0c81080,0x1020004000001e9e,0x143edc305e1afc,0xa051c814104104b,0x61309a05022b4084,0xc14c8cf05e0a2466,0xa0502334c8cc144,0x82810984d04df2eb,0x46924f471453dbeb,0xcf6c0f4cf9adc514,0x51432fcaac449826,0x3dc104169cc3304,0x86d55896cd199248,0xac9249051580f480,0xdf4e034cb8a29af9,0x14555880980e7041,0x47cf880f769eed5,0x5896be5e33090e48,0xf3f86e90d8649159,0x24828abffa406f8f,0x1a63c51430fc8a2,0xc02011008aae0d1c,0xac8c891e7e248ac,0x8049249051617494,0xdf0e534c38a28a29,0x4c2fe28a0000009e,0xfe02082124100840,0x6405401801801059,0x494cd4f1eef0582c,0xbbc1508002400f6,0xf00001ecef5f7ab8,0x33403d3c27a388f,0x3f904900ce12181b,0x1b001c4e28abf7a,0x52fe69f79bbcbc51,0x42de167145000016,0x4208000000330,0x20b292999be3c9e0,0xb022f0582a100c41,0x2210483d80000334,0xc8851cc0082b2110,0xc844906033184230,0x198c210211455690,0x1999c51451447c8a,0x2924aa0b3d938864,0xe255246673c4e261,0x872a4ab867a1d886,0x28bed2a332f8a2cc,0xf914500000200081,0xe3f240001806400f,0x17003c3c082ca6d3,0x2bc160b1c1f01ef0,0x5420940c01380c00,0x432246010834573c,0x1c45541824c073f8,0x30d88630c301453,0x690d993c514d77f9,0xa0ef145000c00004,0x6408edf820d24003,0x20397c01805400a8,0x1dee04162e7ed32,0x3c160b1bff01cf05]:=by decide +kernel
theorem a8:Q 128 [0x8323ce0,0x981a6828ef84102c,0x1beba05a68140a05,0x697d74d39234d444,0x9293d7d27378a2ce,0xce5e6b8779ae3ae2,0x8a6b10b8a2924b4c,0x98e7c71c9d1bf271,0x20b2636fafaf89c4,0x8cda6d32635fa34e,0x3369e7bfbd5f6733,0x8a2a71ce4f19f8cb,0x8a28a1c41e28a940,0x126001988c780020,0xd31832066108d310,0x6624803230198063,0x8c3c5fc072f8a288,0xd8be6bb188e0de28,0xa231038a2a8bba04,0x108208208623321a,0x33c8272b849c633,0x4066080401980000,0x3d3c5144716f9db,0x15c4671f11f228a2,0x8a8040a8108b3821,0x9422be8021cae108,0xab82810144bd2492,0x7a3a0288a78627a6,0xfce2e20ce0501ff0,0x2aac44982608a3c1,0x227e2055df5c6713,0x70cc0338d355aac0,0xce44be34f10e3324,0x9221f2491e7f2393,0xc51588f49ae24e6b,0x4db8a29ac3de28b2,0x80488f82b080291,0x1792443e49222605,0x8469a5008d380469,0x8a2b0fe929a6bca7,0x4714529879c5145,0x1601044110491040,0xac8c882492492482,0x8ac37a6d883da9a7,0xb607e28b6877c514,0x580010904015,0xc001980e3f003,0x91e0b29299c3e437,0xe0b03af0582816c9,0xff10c121ee2086b,0x2c10466b877811c,0x118804704147ac47,0xe7823b4d72d9694,0xed299ac0b21bf0d7,0x35d6479bc4188de7,0x238de0a23160b21a,0xf3b867c31e17f0b7,0x857c29e13f097847,0xc21c0707f83b8a23,0x1188e0df3b1188f9,0xddc19c062cee0bf0,0x5782788cd62335c1,0x1e07e03259ac511f,0x28b11c09deeef2f1,0x1dfbd16f27743b8b,0xc462f2031606f02f,0x160004208000,0x391e0b29299b,0xfe409e0b039f0582,0xa100030246048000,0x430246048420d151,0xa2aa0c0663072381,0x8618618514da4366,0xf71453603e6871c5,0x149255c612713895,0x7184e789c4c30e54,0x957391f4243d8517,0xda5466ef14580bf2,0x28a840012a800620,0x651cc1ed0010564,0x27b807882482107b,0x6486308038c21000,0x5155a5366e7145,0x1450dff228b00000,0x4004a49041081801,0x807ff80f6f003fdc,0x7f7c16525336,0xfc160b036f1fcf05]:=by decide +kernel
theorem a9:Q 144 [0x502,0x8201552b4021560,0x1834055901541525,0xce0c050aa952cf49,0xf714542af52df429,0x24924fa0324364e2,0x728c914924072d79,0x679389c292430180,0xf6b9463b2491547a,0xc41f00f514925e0d,0x86c501e83f28d468,0x4000c09000240086,0x448011222662a228,0x60c21036180c30c0,0x514da40679f14514,0x5379145800963a04,0x812bf004adc00100,0x8120040948100000,0x5028a61e5c433,0xc0a04fe051208022,0x92209240ac8d310,0x4124924145647d36,0xa7bed957db0c7145,0xb44ee28a8010a048,0xcc40041126849,0x3384412504008a38,0x82c1590f4c,0x4f3c85fc1609be0b,0x54002479c00008,0x209538000129f000,0x4165369e3e43fe,0x4a5e0b04cf054204,0x980a818800064621,0x2680082b2149ca3c,0x4124108646123718,0x4a1c000014563fd2,0x9b3c3a6e4fe28a2a,0x712f8a280000a38e,0x4041049dc00001,0x80020b29b4eff216,0xf0582c12bc150800,0x6502401980000aa0,0x204a080000000a0,0x514c3bb885781409,0x3c0b00002c000108,0x2080660000000082,0xca6d3b7c853c160a,0x7e49be0a84126700,0x90000047fe3bf1bf,0x231e8292f84244f,0xc4124af20c06003d,0xbc09278a2b1de94e,0xf9d9e1ef09f14592,0x3c8fc515080091ba,0x480930000314020,0x4a080000000a0514,0xc3af884b8140a5c0,0xa00002c000848bc4,0x10489c00300d3000,0x1a600121f82ca4a,0x6757908f82c123c1,0x60a80921700483d0,0x2400240e00400409,0x410000000140a298,0x74f108702811f815,0xcd128a219448cc8,0x6108ffa081289033,0x4330d34e32465157,0xaa2a8ce3ee15611,0x510c8198c066a90,0xc609b0007b380e77,0x14511b19d39e7371,0x1c7bc5144621f145]:=by decide +kernel
theorem a10:Q 160 [0x2220a288208,0x20828b208c622017,0x1560ba3188a55a45,0x2051045059ce0d03,0xc19d382a57145046,0x5e08a88831560815,0x8116413047411118,0xac55589c66333456,0x68ac924964924828,0xacdfa75a03eaa4f1,0x45d464e28a8a2462,0xac4d0409c84a9140,0xb18aa8204cb3e741,0x2d14278e0a15844,0x8a38188000048a2,0x8a2b35e99673e28b,0x28c7c51600244049,0x3ff0240cc93f7124,0x93ef024924145667,0xd36ce5ed5238a28a,0x2da31714544404ab,0x12acf9e08119eb8,0x80993bf05139c464,0x89fcd2486c566924,0x922a28acc7a759c7,0xeaa3f145d67be28a,0x820b2092e321a28,0xa054f5c140a44925,0xcc140b20b40a551,0x19ab82f4c837d758,0x165589ac0a6d2ad2,0x20a292493a9c5167,0x6cb79dcf3efbea37,0x1459d8c1c5172be1,0xd0678f3bf0517182,0x1980111560820880,0xa55a752983ba7c51,0x6173b785d30b9bfc,0x2d45e28b0b17f8a2,0xa20220a28828f4c1,0x4a31511560820e6,0x82082411144bd14,0x4a2903a34411419d,0x782caf066ee0a89c,0x514117b822ce9e5d,0x659cfce5e50dce3e,0x50dca1b9c3ca2eb2,0xcccd737f9dcb730d,0xcddc062df7e461b3,0x586e268bd4372f7d,0x7517f61b3586df0e,0x31759b786c36e97,0xdc4e261b1437367,0x15e2a90f18719712,0x71571866bf34f059,0x29b86199792acc3c,0x95486ac47c984994,0x51594f4a8d43e28a,0x2efe4515108a7519,0xafc082289452c0a2,0xc848144e68cc1ed4,0x524594916411419a,0xb83482a17045173f,0x208a08a9208900a9,0xa7a2104b4c9d28a5,0x529a380b2016482,0xc94cfc0a290a0f14,0x502df13370281492,0x55c6127138954984,0xe789c4c30cc7f2b2,0xff255d117d0ec28b,0xed2a35038a28b5f9,0x1454445441041062,0xaccbe08aa3327111,0x889cd598fc910f91,0x5924562b15924545,0x1593f4eb31714516,0x7f228a28a0892881,0x608200b9661e0893,0x740940a049965fe,0xa443d4954514952c,0xb29451592f486e5e,0xe28a1b1638a28a2f,0x2c3a0f2c18a82198,0x112d041115a9db5,0x1145465de8d28cb5,0xd14ff8a28adf9145]:=by decide +kernel
theorem a11:Q 176 [0x6d52f,0xa93d47f1b517c6e3,0x73efadfd67e14478,0x4750f9d9bbdf4dc6,0x8b7311d1bcdbefcc,0xde5bfa5725dfbf23,0xf8534466beff762c,0xb7ef34d7639ac361,0x9a29af3041c102c2,0x89081241242ab10,0xcac46448c890802b,0x2008006200117700,0xc2ea83e69f927c7,0x145dce1404000210,0x328620000aa7f80,0xa7b8000a778005,0x14e70d3787bf0281,0x47205d89269cf8dd,0xb6a6fe149c23599a,0x3ba76da47482cd7b,0x525e2712c914d11c,0x5bcd7db80c511e6c,0xd34d158785d4d742,0x108240240000033,0x4c88500160ac8448,0x449060c8c2100663,0x5155a4067b714,0x514511f228a94021,0x210480004160ca2,0x4008484331512402,0x2be00ce118654863,0x19c382f00515569,0x780cf5e28a28a38f,0xe451520410864322,0x420820b0c8908601,0xc02302aa040180cc,0x30c30a29b4b6cf,0x4e28a68e1cda678a,0x2ed4924ab8ddb6f7,0xa4ea55059bb7b4e,0xc2d2ad17f4ebf139,0x4648a6c53f2afaf9,0x4555178dd4c7345d,0xefa23a0ba0820ba0,0xc64118c74631d558,0x96a55a55a48aac51,0x51693a34bf468ae8,0xaa1c516de4515d10,0x630c0ac104646304,0x85da4388ec56430d,0x29e43199a52de690,0xc924564924828ad1,0xfa4074af01a9fc51,0x46cfc8a2bab118c3,0x4a74318504154eac,0x4630a08527d05884,0x31768fe83a0451c0,0x3d8001cc01451456,0x8bd2ad13c5146bfc,0x8a2c02527c4404a3,0xbaadd1244fe0d232,0x201248cc924920a2,0xb43e9b688f6a9dc5,0x16d1abdb49714504,0x18c825921c082082,0x4596502ca642052b,0x195626998cad066a,0xead687351491249f,0x3e90a2acd9fe6ba4,0x79ad4de28a6be451,0x690ea8ff47755855,0xb29d65255bac8451,0x1957068ab6985581,0x22ada73278ab55ba,0xfe5a28b0ba617437,0x85a99c5161634785,0xd1bc515d01d05d06,0x519c10cbb210ec85,0xdc038041041edd11,0x44bd5a92213b5f2e,0x28a8d17d167ba342,0xf454be28a33fe451,0x68aea80d5a2780d5,0xa23abaabad0fd514,0x6adcc064b59d0dc,0x47ad0bf514474270,0x192c9603d4d7acc5,0xc06031497a9af501,0xbe3c064b25eaeb70,0x18a6ba0fea2eb417]:=by decide +kernel
theorem a12:Q 192 [0x940150480150480,0x199353f0484066,0xc8c420ac54404c49,0xc819033182a30198,0xa8c1514511b57f5,0x41beb617145d480e,0x28a492ae29327138,0x915e2338d7e389c4,0x8cd2795255c33d90,0x7d88628b336aba8d,0x5f60fe451451528,0x420900007b05b08,0xcd12100214cc562,0xa24224863221108c,0x150230e210331087,0x7b8a292d4f2504e2,0x8a28a3ffe4514b65,0xb66572b2d8ccb760,0x72db2cb2c8ccb7a2,0xf71b2c8ccc77e74d,0x98c663386bff098e,0x2fe28b336a3e1fd0,0x3e28a28a3f7e4107,0x3aea04940a041241,0x39a55dc5420e2b03,0x8ac09cd02b028140,0xa75657d1e5a49242,0x8a0bafb82e981a05,0xc5147dfc8a2ba1d7,0x605150432088ea04,0x4453a956ad14546b,0x9e8d28ab5d1af78a,0x28f9f9145741c502,0x4820a0502882ea75,0xd76bcee840a0ea0e,0xcf1f9628a28a8d71,0xd1a515678a28f7f9,0x14542bce0a010c10,0xc0864201205577e7,0x7e9d4ca49240515b,0xf14ab1d01e0503d7,0x15d70282c175cfae,0x3aa0badf82e505cb,0x73058a2359aa4b25,0x82c46b394160b16e,0x6aacc473b79abcbb,0xf764b598b288e555,0x545dce5777eed862,0x3165165adb820820,0x805509d00c80aa82,0xac030680aa019557,0x6028554a55baad7,0x8a2a1e3aa97a1520,0x8119023207148104,0x105563c140e20ba8,0x1a3f820020b04553,0xc100a150aa94aaf1,0x4543bf552742a000,0x188957f08015a715,0x9f1055bc0000c056,0x5c00041652aa73fb,0xc160b076f2a3f054,0x8106b1e1044e0821,0x577411382147700e,0xabaace81000aa3,0x8006c43030c0514d,0xa553e7ef14536b0e,0x6d45c515d7655fc4,0xccabb881a704759,0x8eb31d8ab69a36c8,0xcc8336647ebc8cb3,0x20cda753f906723b,0x7e4145599f5c5145,0x14d63a735d43c514,0x925505d5bc9d5672,0x7123324677d7c4c4,0xf132b4f2b2ab8679,0xf9fb3b5c516674e1,0xfeabe28b331cf8a2,0xa5557aa78c51210a,0xa3a08203369d4fd3,0x206633416082aab6,0x9855855cd1e5ce30,0x198c191800fc701d,0x9e28a23a551e7cf1,0x1d4dc51446397145]:=by decide +kernel
theorem a13:Q 208 [0x8401260,0x901b000000643219,0x4004158c88248301,0x98c1ffe3001fee00,0xa288e94da2fc476e,0x714511933c515082,0x5006048048c00086,0x48c06422862a22a,0xa0c1ffe0493c07f7,0x8d88630d80a29b48,0x6d16e28a6db7cd26,0x38a280906e018d00,0x1a63233a10034034,0x6000a30b42d41ab5,0x36dae100d98ed9e3,0x924706cb6389055,0x2834014d141a0d02,0x8376d65b5fdadf1b,0xb9cfb9b8d25bdabf,0x5d627aeb9b587c6e,0x345d6a70dd25cdd6,0x7be1bd436a3b4fda,0x5f0a6c9be47e6bf9,0xed1e2cb9337934d1,0x7934536d0e840012,0x2104800002141947,0x3002103321124012,0x600c246e30840145,0x56901a27c5145149,0x7fc8a2924ab8e24e,0x2712a9389cf13898,0x61ca92ae917e8761,0x45f6951a25c51495,0xfc8a2924ab8e24e2,0x71243549c4e789c4,0xc30e54957489f43b,0xa2fb4a8ecfe28a4,0xa7e4515080018123,0x240002181230242,0x1068a8d155060d31,0x8487c01861861453,0x690da23c514db3b9,0xa49f145249571849,0xc4e25526139e2713,0xc395255d66fd0ec,0x28bed2a34438a2d9,0x9f914524957121c2,0x4e2712a9309cf138,0x9861ca92ae90be87,0x6145f6951d97c514,0x92fc8a2a104a00c0,0x9181200010c09181,0x2108345468aa8309,0x38c06600c30c30a,0x29b486d0fe28a692,0x3cdb2b8a2924ab89,0xf1271389549c4e7,0x89c4ca93ca92aeb2,0x7e3dec28bed2a343,0xb8a2d91f91454a00,0x98400020b18455f,0xc042430d8fc48449,0x86121816370210,0x300330051556b780,0xd09e28a28a42fe45,0x149255c61219389c,0x4aacb2ce2712cb39,0x5255c33d090f6145,0xf6925a11c51484fc,0x8a2c000c000255dc,0x2820d040c8118f00,0x32000a8180b17802,0xc0e0082c6b3da83f,0x82c16107e589e0a4,0x92ae309389c4b2cb,0x2ce2712cb395555c,0x33d0bf7f6145b9d2,0x4bb0f8a2903f9145]:=by decide +kernel
theorem a14:Q 224 [0x249249f5,0x460324364e2728de,0x649203af7d6bc9c4,0xe1492180c07b5c3b,0x270a3bd655f807a8,0xa492f06c36280e27,0x85ca342000910824,0x10a0ca398010,0x90c21990c34a7124,0x185dfc6108028,0xaad2035838a28a29,0x55f9145071049059,0x5d75024a0502950,0x7147384860b2b038,0xac0e28158c20a069,0xfe8139a754ffd1b5,0x249214505dddc174,0xabfd1fe28a547e45,0x15d12118c8463041,0x464632118c85dad,0x388ec8633349fbc2,0x6432190c564fbe2b,0x2192490515b3f480,0xeede0357b8a294ff,0x914542006e000004,0x28428e6004209200,0x545cdc2a210051,0x55a4077671451452,0x9bf228a73c61c61c,0x6e2f8ab8dd7f186c,0x7e73acfd3dd539c3,0xdd5ee9eac2ac9dd,0x585578f8a2b65e9b,0xa3dcfc514a5fc8a2,0x8000000404105cdc,0x18010594da8f,0x7972f82c16149e0a,0x84012609005c3c00,0x198c458dd014ef,0x82b27ee20920840,0xcc60c8c0001e2e28,0xad8fa55de8efb93d,0xc7c514a3e5171454,0x2007b04804802100,0x85622140045b8ac,0x8441240c88460c80,0x15003c3c5155a406,0x8e7145145287f228,0xa840000004112004,0x2098450000000014,0x536901e6dc514514,0xde4514110218e420,0x95e7558f08115a05,0x4a4fa8acb3e744c9,0x54954933a8a22525,0x28a2b61e90dab9c5,0x14364f70ddafc516,0x80420b8bc10,0x620001b005c3c0c0,0x24c000416536a35e,0xb0584ef96b78282,0x4824824828a22b40,0xa04940a54125320b,0x289c430495812502,0x81aefa270281253a,0x9139828a525f492c,0x2eb83e6bf928cf14,0x5dce150825001380,0x2180c890841155,0x92b8c19006030c,0x28a6d21bb7f8a29a,0x4e736dae28a492ae,0x389389c4b24b2ce2,0x712cb395955c33d0,0xec28b33a4976f714,0x599937c516000000,0x84820640129f00,0x3000416536a31e,0x5bbe0b09af2d8f05]:=by decide +kernel
theorem a15:R 240 7 (p [0x38824820e75d588,0x2814082482ca541c,0x560715816502b028,0x140a752ad1bffa49,0x1cd214505df3c174,0xc0d25e28b3be4515,0x1289041c10409410,0x24a242ab10cac464,0x4840159004003100,0x198001385d7c7cd,0xa79524e28bb9c2ed,0x4fa492ae376dbd1d,0x9395059bb6c2d2ad,0x2ff503f1389648a6,0x88f2b28a4e4f1a6c,0xccd170bbd4201082,0x6110826121800002,0x1588651cc0084321,0xcc861bdf8920c25,0x7e3084617b718420,0xa2ab480d23e28a2,0x8a577e45149255c6,0x1248789c4aa4c273,0xc4e26186f5f95255,0xd7a7d0ec28bed2a3,0x48b8a295bf914542,0x94018138604e218,0x432246448420d,0x151a2bb05ea0c256,0xe30198030c30c28a,0x6d21b4878a29a567,0x36f3e28a492ae243,0xc49c490f12a9389c,0xf1389952795bcb92,0xaebc7e3dec28bed2,0xa34838a2de1f9145])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=p0 B p10u2d1 p10u2d2 247 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d1 i n:=f7 Cp10u2d2.safe ok
theorem a0:Q 0 [0xd89,0x255c6edb7b8864e5,0x4166edefaa80f6b8,0x9de924b344795dea,0xabbf8dde9af31451,0xdd3db17f145097e4,0x5145149a97248649,0x24359daf12713895,0x992c921e2bae73fd,0xe5cf24ddd66490f1,0x39e277bee2b1f951,0xc959e45fc7b3dfd8,0x517d5c7f4b3c8dc5,0xdc51423f91455bf4,0x9b2b6e9321b2935a,0xf6526b4e9301a4e3,0x6b3e2345b22345b3,0x9b8dacba0c06b1fc,0x379f0d15c07e9acf,0x5d945a2c07c301a8,0xb9ac07c3019acf3c,0x66ce28a58f4c67a,0xc3c679178a283ff2,0x28aafeab8d5dd521,0x80d556f56757555f,0x5755609d55d52180,0xd591f0d53e1bd545,0xeaa8faa2f868afaf,0xa0335fd787ac27bc,0xf550f01ebc3d4f1f,0x5d4d5c514afe9837,0x53f8372271458370,0x771452492546480c,0x90d9389de924351a,0x9b92480d4bd49c9c,0x4ef4961a8d47c060,0x3517daa87924b51e,0xa89f807bd01e6d47,0x18f837bd0dd7ba8e,0x31c514ade9ed90f8,0xa2837f228a28b6b5,0x4064b54860354866,0xb57554954064b548,0x60354d6a0e9fea92,0xb3d67dcd67ae4a8c,0x66bfa9ac901924b,0x51ea88e49ac9d451,0x4abe99674f796721,0x7145067e45176d55,0x571b8d79e219bb5c,0xa82cdc6fb9866e54,0x66ea6fbae6f5d50,0x6f3799aa9a69be9a,0x9de28b30f4c1b8b7,0x8a2c07f228a28beb,0x4e74df4d74cf4c76,0x990d2fd2dd2bd29d,0x27d25d23d068341a,0x43a3fa3ba0d16834,0x6ff5a0d068ce2345,0xf4192f868ae83e1a,0xf8689e88e87fef0,0xf368379bcd09cefc,0xedcebccfccdc514a,0x9e920f16743742f1,0x4505f057145d8925,0x5c6edb7b886492a8,0x2cddb6f730d501ed,0x713bd24966a13aa4,0x3f71bbd3507fd417,0x1451dd3db15f1450,0x4fe4514514f67b35,0xc77c77a079ec8623,0x3d90d01cf6a9ecd6,0x23119ff9eff6233f,0x73d9f79f3aa7b3df,0x3592cd67ae23359e,0x780cf1c066b55e66,0xbcdaa77e76ea90fd,0x54cbc514a7e92071,0x57145145047e4517,0x6249571beedb7b88,0x64e54166edb7b986,0xa80f6b89de924b34,0xebf2bbd54e9fd39f,0x34c9fd1451dd3db1,0x4714502fe4514517,0x6d65397c69c7e219,0xb8866ed71c39bf9a,0x8bc6ee69b7e3706c,0xd9c3713d4d7cdd4d,0x5c37a9a69e68f9b3,0x4cfccdcd32f34c9f,0xd14528fa47fc4fc5,0x14c7cc5c09c07c51,0x7d30ff693072ff2f,0x7f4bbfd1dfa3b2e7,0xf4582fae782fa65f,0xcb7e47e980fa60bc,0xb5c774fa59f23e58,0xf13e57e56e55f48f,0x3f05e2cc39538ec,0xa7e95c597f2971d9,0x47d23943c078a3b1,0x4764fe4eea361937,0xa8c99c97d464aea3,0xeda8fb649ea31587,0x3ea385f8cf24723,0xf82fed91bf6c551d,0x7dce8be33c8be67,0x63f06e44fdb21f96,0x721783720fed903d,0x338ac3a1fed8ffcc,0x78b73a27ed8b331f,0x71ef1e71df1d71cf,0x1c71bf1b71af1a71,0x9f19718f18717f17,0x7b2785f16f16715f,0x15714f81f14713f1,0x37a2f12f12711f11,0x710f1070ff0f70ef,0xe70dfe435c33c31,0xc2fc2dc583789f0a,0xf0a780f09f89fe42,0x5c23e97c589f087b,0x4707f80fe60dc1dc,0x1bc19e63e07e27c5,0x80fe417c15c13c11,0xc0fc598703702fe4,0x9c07c05c500f007]:=by decide +kernel
theorem a1:R 16 14 (p [0x921a8c562bc,0x49c4e24564e273c4,0xe271258ac878a2ce,0x6f6f9e64bd7ef496,0x1e2b7f95fc9b5ef5,0xe3dec28be987faf4,0xe4ee3de28a23fc8a,0x2aa4b2487890de7d,0xe5c921e21bc7bc39,0x243de92432486a35,0x7121e2490f1243c4,0xaa4e273c4e24872a,0x4f2a4ab939f1ef61,0x45145f69518f38a2,0x88bf228a2b555219,0x2d95755495595592,0x5aa436595d8dd525,0x66cb2480c95180d9,0x45b39b2546039172,0x7d0192f54df24d64,0xea28a60f4b0c9bd8,0x6efe28a21fc8a28a,0xea7890d26eef890e,0x579e2432547890c5,0x7890d52192d278ca,0xe5f893890d5c526c,0x9ec5e0b26d72a4d6,0xbc9555bc95486aa6,0xb931de4ca28a28a5,0xff4a8c99c51441f9,0x145c716527890dcd,0xdc9f154f6ca4d969,0xfc5945e2edec4ebd,0xeae2cb2ca2d97677,0x5f75701ab380cd6a,0xa5faa2355e6e9ee8,0xeafa2373f54e5c51,0x4bde925f1df14514,0x50ffe45149a99243,0x5496490f3cc921ef,0x492192490d5c7121,0xb9be2712ae389cf1,0x389952795255c96f,0x8f643d8514517da5,0x463ae28a1efc8a2e,0xdacae5ee4fb10e75,0xcddae68f6473587f,0x1af3ce3e6e0dad39,0xbaaaf9aa3d736e2e,0xe1e1bd4d4af4a735,0xe6e0edfe6a039be9,0xa6fa6b7b8a2977d2,0x4ae39e28a1de1ced,0xdedce28a4d4c921a,0xa4b24878b6f9243d,0xe924324921ab8e24,0xe21cebe25527139e,0x27132a4f2a4ab927,0xf1ef6218a28a2fb4,0xa8c71c51437f9145,0xd89255c6ec43f49c,0xa82cddb6f730fd6d,0x75407b5c4ef4925f,0xad9e6a4be577aae6,0xfd8c7c6ef4d6c7f5,0xafc514774f6c6fc5,0x1435f91451452586,0x490d52192dadc921,0x9ed16490f10dabda,0x9c921924ab890cf6,0x4e2710fd5493d9cf,0x1389952795255c91,0xf8f7b0a28a2fb4a8,0xc6dc51433f9145c7,0x16526cb4fe2ca2f1,0x21a2da5da3f154f6,0x838de28b45a0d85d,0x6ae2cb39b6516ce,0x6d16d0e83e180cd6,0xaa0d1bd5119fbabe,0xa0de6cfeceeafa23,0x79b37b33aa70e28b,0x2fe5bf19e33e28a2,0x8a15fc8a29cd97d9,0x219cce6caec9f89c,0xd91ce60b39c6c971,0xb45fade71b4582fd,0x39fee371bc5168bf,0x5c6c1673c637eb54,0xf52f50705fac167b,0x59bf8a2c8fb1fc8,0xfd248e32e28a14fc,0x8a2ecc6ec5ec4f8d,0x61fc6bcf10de720e,0x6e41e41b0bfaf7be,0x9b906b2e6c379bec,0x37c8bbcd83d49d3f,0xcd419bea0d81cd3e,0xf34d36f37d366628,0xb01f491f8c78a2c0,0x784fc07aff8a292b,0xee490c925505af79,0x389c4aa4b2486834,0x5c6d17bd24ddd525,0x71bdefb89950795,0x4592ae41a33e3e7d,0x85160bd79e0bcb5e,0xbc61c51627f9145])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (A (s a0) (s a1))
end Cp10u2d1
namespace Cp10u2d0
def R:=p0 B p10u2d0 p10u2d1 30 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):l2 p10u2d0 i n:=f7 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x778e71be3,0x5c678c717e2dc578,0xa76aed1c4f89711e,0x21c3f8776be1be1b,0x8670be15c2784707,0xe0dc1782714503f4,0x81701e28a01f9145])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬c2 full b4 t:=by
 apply f6
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬c2 full b4 (b7.s1 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.or,[2,3]⟩,⟨.not,[6]⟩,⟨.and,[1,4]⟩,⟨.or,[5,8]⟩,⟨.not,[8]⟩,⟨.or,[1,7]⟩,⟨.or,[3,9]⟩,⟨.and,[0,12]⟩,⟨.and,[2,4]⟩,⟨.and,[10,11]⟩,⟨.and,[9,15]⟩,⟨.or,[13,16]⟩,⟨.or,[14,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(18085311443111553536 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_128707__k13
open PEqualNP.Outside.V_meta_128707__k13 in
theorem PEqualNP.Outside.V_meta_128707__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := jn.b7.kf ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply w3.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  ·
    apply w3.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
