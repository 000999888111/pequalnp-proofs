import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133866__k13
namespace jn
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def b5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 if conj then (a&&&b)&&&d else (a|||b)&&&d
def b6 (d a:Nat):Nat:=d^^^(d&&&a)
def g5 (d a:Nat):Prop:=a&&&d=a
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
theorem Read.valid {d v:Nat} {bank:List Nat} (r:Read d bank v) (all:∀ x∈bank,g5 d x):g5 d v:=by
 cases r with
 | zero=>simp [g5]
 | full=>simp [g5]
 | mem hv=>exact all _ hv
theorem gh (d a b:Nat) (conj:Bool):g5 d (b5 d conj a b):=by
 cases conj <;> simp [g5,b5,Nat.and_assoc,Nat.and_self]
theorem gv (d a:Nat):g5 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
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
theorem cr {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb;intro nc h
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
theorem Step.valid {d z:Nat} {bank:List Nat} (h:Step d bank z) (all:∀ x∈bank,g5 d x):g5 d z:=by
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
theorem pull {d b4 z s:Nat} {bank:List Nat} {S:Finset Nat} (all:∀ a∈bank,g5 d a) (h:Step d bank z) (contains:∀ x∈S,x∈z :: bank) (nz:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=s+1/\(∀ x∈R,x∈bank)/\(∀ x∈R,c6 d x)/\Run d b4 q R:=by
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
inductive f5 (d:Nat) (h4:List Nat):Nat->List Nat->Prop
 | raw:f5 d h4 0 h4
 | step {p:Nat} {bank:List Nat} {z:Nat} :
  f5 d h4 p bank->Step d bank z->f5 d h4 (p+1) (z :: bank)
theorem f5.valid {d p:Nat} {h4 bank:List Nat} (h:f5 d h4 p bank) (raw:∀ z∈h4,g5 d z):∀ x∈bank,g5 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f5.reduce {d p s b4:Nat} {h4 bank:List Nat} {S:Finset Nat} (h:f5 d h4 p bank) (raw:∀ z∈h4,g5 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h4)/\Run d b4 q R:=by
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
theorem w9 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l6 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d3 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cp d supply g)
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
theorem y9 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q5:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q5 i) (b4:∀ i,C.eval (q5 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w9 d raw C.gates f5.raw (fun _ h=>h)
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
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l6 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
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
namespace g7.f6
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j6 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def m0 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:m0 R S k) (a:Nat):m0 R (insert a S) (k+1):=by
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
theorem m1 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:m0 Q B k):m0 R A k:=by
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
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v4 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r8 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j5 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t4 (a:Nat) (tail:Finset Nat):=insert a tail
def x4 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q3,Finset.mem_insert,j5,or_assoc]
theorem j8 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j5]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j6 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j6 d out S i j):j6 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l4 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l4 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j8.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l4,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l4,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:m0 (j6 d out (x4 d a keep tail)) (x4 d a keep tail) k):m0 (j6 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j5.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t4 a tail:=by
  rcases j5.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m1 (l4 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l4,hit,x4]
   · have it:i∈tail:=(j5.mp hi).resolve_right (fun h=>hit h.2)
     exact j8.mpr (by simp [l4,hit,it])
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
     exact n4 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l4,f1 sp.1,f1 sq.1] using diff
     · simpa [l4,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j5,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q3 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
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
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:m0 (j6 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):m0 (j6 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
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
  (wi:w=a\/w=b) {r} (sv:f7 d out (g9 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m1 (h6 d a b c) _ _ pal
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
inductive l2 (d out:Nat):Nat->Finset Nat->Prop
 | done:l2 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l2 d out b (insert (b6 d a) (b3 tail keep a))) :
  l2 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l2 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l2 d out (n+1) (insert a (insert b tail))
theorem l2.oldRun {d out n S} (h:l2 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem l2.color {d out b S} (h:l2 d out b S):∃ k,m0 (j6 d out S) S k/\k+S.card<=b+2:=by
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
    · have ext:=h8 (n5 _ _ _) hcore a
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
    · have ext:=h8 (n5 _ _ _) hcore b
      simpa [g9,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) (h8 (n5 _ _ _) hcore b) a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g7.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g7.f6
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
theorem j0.binRun {d out b u:Nat} {S:Finset Nat} (r:j0 d out b u S):l2 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jk {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j0 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,n9,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,n9,run⟩:=ih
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
theorem f3 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
 cases l with
 | nil=>rfl
 | cons b rest=>simp only [b2,Bool.and_eq_true] at h; exact h.2
theorem f0 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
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
theorem g3 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
 induction ws generalizing m with
 | nil=>rfl
 | cons w ws ih =>
  simp only [c8]
  split
  · rfl
  · split
    · apply f0
      · intro x hx; exact d4 h x (g8 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=17870556060300671212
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
 have rawValid:∀ x∈h4,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h4.map (·.testBit i.val)=q5 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y9 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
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
def f4 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f4 w t
theorem cn {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f4]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f4,le]
  · simp [f4,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f4 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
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
def d8 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fx {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d8 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d8,h,nc.1,nc.2]
def g0:=[false,true]
def m2 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m2 w t
theorem cd (w:Nat) (l:List Nat):m2 w l=f4 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m2,f4]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb;simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m4 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m4 a b ka kb vs
  | false=>m4 a b ka kb vs
theorem ck (a b:Nat) (ka kb:Bool) (l:List Nat):m4 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m4,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gj (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m2 w (m4 a b ka kb l)
theorem dd (l:List Nat) (w a b:Nat) (ka kb:Bool):gj l w a b ka kb=c9 l w a b ka kb:=by
 simp [gj,c9,cd,ck]
def p0 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>p0 z vs
theorem cj (z:Nat) (l:List Nat):p0 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [p0,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l1 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !p0 z l
theorem m5 (d:Nat) (l:List Nat) (z:Nat):l1 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l1,d8,h0,hd,cj]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bv {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
 induction l with
 | nil=>simp [f4] at h; exact Or.inl h
 | cons a t ih =>
  simp only [f4] at h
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
theorem r5 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f4 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f4]
  split
  · rename_i hle
    have hne:z≠a:=fun e=>hni (e▸List.mem_cons_self ..)
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne;apply f0 _ hl;intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d4 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply f0 _ (ih (f3 hl) ht_ni);intro x hx
    cases bv hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem y0 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply f0 _ (ih (f3 hl))
    intro x hx;exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem z9 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r5 (y0 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m7 {d z:Nat} {l:List Nat} (h:d8 d l z=true):z∉l:=by
 simp only [d8,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bf (b:Bool):b∈g0:=by cases b <;> decide
def p3 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d8 d l z then g0.map (fun k=>c9 l z a a k k) else []
def l0 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem jz {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p3 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bf k,rfl⟩
theorem fw {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bf op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bf ka,List.mem_map.mpr ⟨kb,bf kb,rfl⟩⟩
theorem kh {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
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
def n6 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p3 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l0 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem dz {d out:Nat} {s:State} (fits:c2 d out s):y1 out s=true\/∃ t∈n6 d s,c2 d out t:=by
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
def j2 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match z2 out r && !z2 out q with | true=>1 | false=>0) (j2 out q rest)
theorem s6 (out r:Nat) (xs:List Nat):j2 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j2,d2,x3,ih]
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
def m3 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
end b7
namespace b7.c4
open c3
def tile (s:Nat) (f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>2^s*tile s (fun x=>f (x+1)) n+f 0
theorem n8 (s:Nat) (f:Nat→Nat) (bounded:∀ k,f k < 2^s) (n a p:Nat) (hp:p<s):(tile s f n).testBit (s*a+p)=(decide (a<n)&&(f a).testBit p):=by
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
 rw [←pos,n8 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n8 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n8 65 (fun _=>clip w) (by intro; exact lt_trans (s2 w) (by decide)) 64 q q (by omega)]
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
 | w::ws=>m3 mono (rows w) (cols w)|||bad mono ws
def kd (mono:Bool) (ws:List Nat):Bool:=(b9&&&bad mono ws) != b9
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dk,n8 66 (fun _=>clip w) (by intro;exact lt_trans (s2 _) (by decide)) 64 q p hp]
 simp [hq]
theorem kn (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gn,n8 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),fb _ _ hq]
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
 rw [dk,n8 66 _ (by intro; exact lt_trans (s2 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
  (m3 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dm:=clear h.2 hw;rw [←eq] at dm
 cases mono <;> simp only [m3,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,kn _ _ _ hq hp,fb _ _ hp] at dm ⊢ <;>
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
open c3 g7.f6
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
def d9 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d9 i ps else p.2|||d9 i ps
def f2 (ds:List (Nat×Nat)) (i:Nat) :=
 p9 66 6 (c5^^^(c5&&&d9 i ds))&&&full
theorem jg {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d9 i ds).testBit p=true:=by
 induction ds with
 | nil=>cases mem
 | cons cur tail ih =>
  cases List.mem_cons.mp mem with
  | inl eq =>
   subst eq;have hne:(w==i)=false:=beq_false_of_ne ne;simp [d9,hne,Nat.testBit_or,h]
  | inr later =>
   simp only [d9]
   split
   · exact ih later
   · simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem q4 {w r:Nat} {ws:List Nat} (hit:(f2 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f2,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y2 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dk,n8 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gn,n8 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d9 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d9 w (c7 ws)).testBit (66*q+r) <;> simp_all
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
theorem p6 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k1 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j6 full b4 ws.toFinset i j:=by
 let shared:=f2 (c7 ws) i&&&f2 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f7 full b4 ws.toFinset i r/\f7 full b4 ws.toFinset j r:=by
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
 | w :: ws=>(w,f2 ds w) :: h3 ds ws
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
theorem w7 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h3 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cz {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q2 (h3 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k1 (i,f2 ds i) (j,f2 ds j)=true:=by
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
   | inr mj=>exact ih (f3 hord) hp.2 i mi j mj hij
def l7 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q2 (h3 (c7 ws) vs)
theorem s8 {s:State} {mask:Nat} (pass:l7 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l7,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;have covered:=cz nvb hp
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
 have n9:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n9;rw [List.toFinset_card_of_nodup nd] at fit;omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def s1 (b u:Nat):State:=⟨h4,b,u⟩
end b7
namespace g7.f6
def y5 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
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
theorem m1 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q9 Q V B k):q9 R P A k:=by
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
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v4 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r8 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j5 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t4 (a:Nat) (tail:Finset Nat):=insert a tail
def x4 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q3,Finset.mem_insert,j5,or_assoc]
theorem j8 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j5]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j6 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j6 d out S i j):j6 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l4 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l4 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j8.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l4,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l4,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:q9 (j6 d out (x4 d a keep tail)) (y5 d out (x4 d a keep tail)) (x4 d a keep tail) k):q9 (j6 d out (t4 a tail)) (y5 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j5.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t4 a tail:=by
  rcases j5.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m1 (l4 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l4,hit,x4]
   · have it:i∈tail:=(j5.mp hi).resolve_right (fun h=>hit h.2)
     exact j8.mpr (by simp [l4,hit,it])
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
     exact n4 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l4,f1 sp.1,f1 sq.1] using diff
     · simpa [l4,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n4 an (gone i hi) sp,n4 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l4,f1 sp.1,f1 sq.1] using diff
   · simpa [l4,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j5,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q3 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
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
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:q9 (j6 d out (q3 d a b c ka kb tail)) (y5 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):q9 (j6 d out (g9 a b tail)) (y5 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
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
  (wi:w=a\/w=b) {r} (sv:f7 d out (g9 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m1 (h6 d a b c) _ _ _ pal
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
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem dm {d out b S} (h:l2 d out b S):∃ k,q9 (j6 d out S) (y5 d out S) S k/\k+S.card<=b+2:=by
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
    · have ext:=h8 (n5 _ _ _) hcore a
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
    · have ext:=h8 (n5 _ _ _) hcore b
      simpa [g9,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) (h8 (n5 _ _ _) hcore b) a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z4
theorem l2.markedColor {d out b S} (run:l2 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j6 d out S i j->c i≠c j)/\(∀ i∈S,y5 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z4.dm run;exact ⟨m,c,fit,apart,pos,cost⟩
end g7.f6
namespace b7.c4
open c3 g7.f6
def j3 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y6 {m i:Nat} {pos:Bool} (high:(j3 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j3,Nat.testBit_and,Nat.testBit_xor]
def q0 (w m:Nat) :=
 p1 (j3 m true) w||p1 (j3 m false) w
theorem bc {ws:List Nat} {w:Nat} (hit:q0 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p1 (j3 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r1 pass;have a:=y6 hr;have b:=y6 hq;exact ⟨r,q,q4 a.1,q4 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q0 a.1 a.2&&q8x a rest&&g4 rest
theorem t3 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h3 ds vs)=true):(∀ i∈vs,q0 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,f2 ds i) (j,f2 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h3,g4,Bool.and_eq_true] at hp;have hlt:=d4 hord;have hsub:=ih (f3 hord) hp.2;refine ⟨?_,?_⟩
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
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h3 (c7 ws) vs)
theorem t1 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j6 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v1 neB;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+1 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;obtain ⟨hboth,hcov⟩:=t3 nvb hp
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
 have n9:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n9;rw [List.toFinset_card_of_nodup nd] at fit;obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty;have positive:=small w (List.mem_toFinset.mpr (included _ hw));omega
theorem n1 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬c2 full b4 s:=by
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
theorem x6 (m:Nat) (pos:Bool):p4 m pos=j3 m pos:=by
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
theorem w1 (xs:List (Nat×Nat)):k0 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k0,g4,cx,z3,ih]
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
def m8:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m8 ps
theorem m6 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d9 i ds=m8 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d9,m8,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g6 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem cg (ws:List Nat):g6 (c7 ws):=by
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
theorem dj (w:Nat) {ps:List (Nat×Nat)} (h:g6 ps):g6 (bh w ps):=by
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
theorem s7 {pds:List (Nat×Nat)} (hp:g6 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g6 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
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
theorem m9 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m8 r.2=m8 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d9 i r.2=d9 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m8,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s7 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m8 r.2=m8 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d9 i r.2=d9 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m8,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t7,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i;simp only [d9,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y8] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m6 hni_r,m6 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false];rw [t7,ih_ex i mi]
  | false =>
   simp only [c7,m8]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bw ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m8 r'.2=d|||m8 (c7 ws)
     rw [cb r'.1 d,p7,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d9 i r'.2=d|||d9 i (c7 ws)
     rw [cb r'.1 d,p7,ih_ex i mi]
def k6 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k6 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v3 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t5 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k6 c5 out ins).1=m8 ins/\(k6 c5 out ins).2=h3 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d9 q.1 rest=d9 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d9,hbf,Bool.false_eq_true,ite_false] at h1;rw [p7,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m8 rest=d9 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d9,beq_self_eq_true,ite_true] at h0;rw [← m6 hni_r,h0]
  simp only [k6,m8,h3,List.map_cons]
  change (d|||(k6 c5 (out|||d) rest).1=d|||m8 rest) /\
   ((w,v3 (c5^^^(c5&&&(out|||(k6 c5 (out|||d) rest).1)))&&&full) :: (k6 c5 (out|||d) rest).2=(w,f2 ds w) :: h3 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cw];exact ⟨rfl,rfl⟩
def l8 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s4 (k6 pt out ins).2
def l9 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&k0 (k6 pt out ins).2
theorem x8 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=l7 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m9 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,l7,hnd,Bool.true_and,fg,hlen,hsens,hmap];rfl
theorem y4 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l9 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m9 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l9,g2,hnd,Bool.and_true,w1]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem s9 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s8 (x8 hp hnd mask s.bin▸pass)
theorem t2 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l9 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n1 (y4 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gd {b u:Nat} (run:j0 full b4 b u h4.toFinset):9<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s1 8 u).words 45 (s1 8 u).bin=true:=by
    change c4.g2 h4 45 8=true;decide +kernel
   exact c4.n1 cert ⟨b,u,by change b<=8; omega,by rfl,run⟩
 · have bound:=n0 (r:=32) (xs:=[33,35,39]) run (by decide +kernel)
   have two:d2 b4 32 [33,35,39]=2:=by decide +kernel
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
def mask (mode:Bool) (w:Nat):=m3 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k9 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w5 (pred:Bool) (x:Nat):=if pred then x else 0
def n9 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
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
theorem hn {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=n9 (rest (bank mode ws) a b).length a b ka kb:=by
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
   cases ka <;> cases kb <;> simp_all [b0.b3,n9,Finset.card_insert_of_notMem]
 · have neB:(a != b)=true:=bne_iff_ne.mpr eq
   simp only [n9,neB]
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
  if nd&&Nat.blt (bin+1) (n9 tail.length a.1 b.1 k.1 k.2) then none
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
def n6 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d8 full s.words z then r0 s.words s.bin u ds a a z r3 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d8 full s.words z then r0 s.words (s.bin-1) s.inv ds a b z s3 else []) else [])
theorem t8 {ws:List Nat} {z:Nat} (h:d8 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cm {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem kc {s t:State} (member:t∈c3.n6 full s) (pos:c2 full b4 t):t∈n6 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cm _ ha,?_⟩
   by_cases al:d8 full s.words (b6 full a)=true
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
     by_cases al:d8 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact kl (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t8 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jm {s:State} (pos:c2 full b4 s):y1 b4 s=true\/∃ t∈n6 s,c2 full b4 t:=by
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
theorem z7 (mono:Bool) (pos neg:Nat):x0 mono pos neg=m3 mono pos neg:=by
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
theorem hf (n a b:Nat) (ka kb:Bool):jl n a b ka kb=n9 n a b ka kb:=rfl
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
  cases h1:(b2 ws&&Nat.blt (bin+1) (n9 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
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
theorem j7 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k4 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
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
def n2 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=p8 full a.1
  let cur:=match l1 full ws z with | true=>x9 st ws bin u ds a a z nd x7 | false=>[]
  cur++n2 st ws bin u nd ds rest
theorem dg (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n2 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r0 ws bin u ds a a z r3 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l1 full ws (p8 full a.1) with
   | true=>x9 c4.b9 ws bin u ds a a (p8 full a.1) (b2 ws) x7
   | false=>[])++n2 c4.b9 ws bin u (b2 ws) ds rest =
   (if d8 full ws (b6 full a.1) then r0 ws bin u ds a a (b6 full a.1) r3 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r0 ws bin u ds a a z r3 else [])
  rw [dw,m5,dt,dc,ih]
  cases d8 full ws (b6 full a.1) <;> rfl
theorem s5 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n2 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n2,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l1 full ws (p8 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1;rw [m5] at hal;exact j7 hord (m7 hal) t h1
  | inr h2=>exact ih t h2
def n7 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n7 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r6 full false a.1 b.1
   let c0:=match l1 full ws z0 with | true=>x9 st ws b1 inv ds a b z0 nd v7 | false=>[]
   let z1:=r6 full true a.1 b.1
   let c1:=match l1 full ws z1 with | true=>x9 st ws b1 inv ds a b z1 nd v7 | false=>[]
   c0++c1++n7 st ws b1 inv nd ds a rest
theorem fs (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n7 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then r0 ws b1 inv ds a b z s3 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n7,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y3 hlt;dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fn,m5,cy,dc]
   cases d8 full ws (b5 full false a.1 b.1) <;> cases d8 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem w0 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n7 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n7] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l1 full ws (r6 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m5] at hal;exact j7 hord (m7 hal) t h0
   · cases hal:l1 full ws (r6 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m5] at hal;exact j7 hord (m7 hal) t h1
   · exact ih t h2
def q1 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n7 st ws b1 inv nd ds a ds++q1 st ws b1 inv nd ds rest
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q1 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then r0 ws b1 inv ds a b z s3 else []) else [])):=by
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
   n2 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=fv (Nat.beq s.inv 0) s.words
   q1 st s.words b1 s.inv nd ds ds)
theorem fd (s:State):k5 s=n6 s:=by
 simp only [k5,n6];congr 1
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
theorem t0 {s:State} (hord:b2 s.words=true):∀ t∈k5 s,b2 t.words=true:=by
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
open c3 b7 g7.f6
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
 | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l9 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y7 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x2 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j2 b4 (rs.headD 0) rs.tail)
theorem j4 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l5 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l5 at pass;dsimp only at pass
 split at pass
 · exact c4.s9 hv hnd pass
 · split at pass
   · exact c4.t2 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gk,hp2] at chain;rw [s6,hp2] at high;have lo:=kg high;have hi:=n0 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n3:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n3 as bs
 | _,_=>false
theorem dy {xs ys:List Nat} (h:n3 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n3] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n3] at h
  | cons b bs =>
   simp only [n3,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q6 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n3 s.words t.words
theorem cv {o:Option State} {t:State} (h:q6 o t=true):o=some t:=by
 cases o with
 | none=>simp [q6] at h
 | some s =>
  simp only [q6,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dy h.2
  cases s; cases t; simp_all
def j9 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l5 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l5 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l5 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q6 (next code) t with
      | true=>j9 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l5 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j9 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cf {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j9 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [j9] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j4 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j4 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j4 hv ht_ord hcut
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
            | inl h=>subst h; exact j4 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fh {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y1 b4 s=false) (ok:j9 c4.c5 pds syms next split ebits emask (df.k5 s) code=some rest):¬c2 full b4 s:=by
 intro run
 rcases df.hg run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cf hv (df.t0 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jj (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jj dictionary k (Nat.shiftRight v 9)
def db:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m2 w (db ws acc)
def fq (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jj dict 4 (Nat.shiftRight code 9)
 ⟨db xs [],Nat.sub total u,u⟩
def j1 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:j1 bank start a) (y:j1 bank (start+a) b):j1 bank start (a+b):=by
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
def d5 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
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
     match j9 pt (c4.c7 s.words) syms next split ebits emask (df.k5 s) code with
     | none=>false
     | some rest=>x1 pt syms bank next split ebits emask (start+1) len rest
def l3 (book:fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fc {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x1 c4.c5 syms bank next split ebits emask start len code=true):j1 bank start len:=by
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
     cases he:j9 c4.c5 (c4.c7 t.words) syms next split ebits emask (df.k5 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fh (c4.cg t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d7 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:l3 book bank next split ebits start len code=true):j1 bank start len :=
 fc later pass
theorem d6 {dict total n width pages} (safe:j1 (d5 dict total n width pages) 0 n):∀ i t,d5 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y3 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d5,h] at get
end g1
end jn
open jn jn.c3 jn.g1
namespace w3
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:fz:=⟨[],(N (N (f8 0x43 0x133 0xe9 0 0 0 0 0) (f8 0xd 0xb3 0x253 0 0 0 0 0) (f8 0x283 0x2f 0 0 0 0 0 0) (f8 0x13 0xcb 0 0 0 0 0 0) (f8 0x93 0x45 0 0 0 0 0 0) (f8 0x59 0x293 0 0 0 0 0 0) (f8 0xad 0xe3 0 0 0 0 0 0) (f8 0xa08080 0x69 0 0 0 0 0 0)) (N (f8 0x203 0xbd 0xeb 0 0 0 0 0) (f8 0x4b 0x25 0x303 0 0 0 0 0) (f8 0x278e180 0x65 0 0 0 0 0 0) (f8 0x107 0x15 0 0 0 0 0 0) (f8 0x3080008 0x57 0 0 0 0 0 0) (f8 0x117 0x334da48 0 0 0 0 0 0) (f8 0x207 0x157 0 0 0 0 0 0) (f8 0x79 0x6d 0 0 0 0 0 0)) (N (f8 0x338e180 0x2b 0xf1 0 0 0 0 0) (f8 0x113 0x24b 0x268b208 0 0 0 0 0) (f8 0x2d 0xb1 0 0 0 0 0 0) (f8 0x3d 0x3b 0 0 0 0 0 0) (f8 0x243 0x67 0 0 0 0 0 0) (f8 0x9d 0x71 0 0 0 0 0 0) (f8 0xa3 0x193 0 0 0 0 0 0) (f8 0x139 0x6f 0 0 0 0 0 0)) (N (f8 0x23 0x12b 0x11b 0 0 0 0 0) (f8 0x3aef38c 0x263 0 0 0 0 0 0) (f8 0x143 0x1c3 0 0 0 0 0 0) (f8 0x163 0x49 0 0 0 0 0 0) (f8 0x10b 0x75 0 0 0 0 0 0) (f8 0x213 0x91 0 0 0 0 0 0) (f8 0x1d 0x2180008 0 0 0 0 0 0) (f8 0x37 0x73 0 0 0 0 0 0)) (N (f8 0x103 0x183 0x13b 0 0 0 0 0) (f8 0x19 0x2514408 0 0 0 0 0 0) (f8 0x2618414 0x16b 0 0 0 0 0 0) (f8 0x53 0x99 0 0 0 0 0 0) (f8 0x7 0x10f 0 0 0 0 0 0) (f8 0x153 0xa7 0 0 0 0 0 0) (f8 0x2c3 0x268b248 0 0 0 0 0 0) (f8 0x4d 0x8f 0 0 0 0 0 0)) (N (f8 0x63 0xd3 0x15b 0 0 0 0 0) (f8 0xc3 0xc7 0 0 0 0 0 0) (f8 0x8b 0x2a3 0 0 0 0 0 0) (f8 0x123 0x137 0 0 0 0 0 0) (f8 0x127 0x167 0 0 0 0 0 0) (f8 0x20b 0xa9 0 0 0 0 0 0) (f8 0x2618430 0x29b6514 0 0 0 0 0 0) (f8 0x147 0x97 0 0 0 0 0 0)) (N (f8 0x83 0x29 0x1a3 0 0 0 0 0) (f8 0x47 0x39ef30c 0 0 0 0 0 0) (f8 0x223 0xf 0 0 0 0 0 0) (f8 0x33 0x1b 0 0 0 0 0 0) (f8 0x6b 0x18b 0 0 0 0 0 0) (f8 0x87 0xb7 0 0 0 0 0 0) (f8 0x39b6514 0x5d 0 0 0 0 0 0) (f8 0x39 0xa1 0 0 0 0 0 0)) (N (f8 0x27 0x4f 0x22b 0 0 0 0 0) (f8 0x29aea88 0x17 0 0 0 0 0 0) (f8 0x2a8b248 0x5b 0 0 0 0 0 0) (f8 0x403 0x31 0 0 0 0 0 0) (f8 0xb 0x28b 0 0 0 0 0 0) (f8 0x14b 0xd7 0 0 0 0 0 0) (f8 0x51 0x61 0 0 0 0 0 0) (f8 0xab 0xdb 0 0 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xfffff0f0fffff0f0 0xfffffff000000000 0xf0affaaffaa 0x5555555555505550 0 0 0 0) (f8 0xfffffff0ff00ff00 0xff00ff00ffffffff 0x33333333ffffffff 0xe0e0e0e0e0e0e0e0 0 0 0 0) (f8 0x3333333333333333 0xff00f000ff00f0 0xeeaaeeaaeeaaeeaa 0xf5f0f5f0f5f0f5f0 0 0 0 0) (f8 0xfff0fff0ff00ff00 0x50555555555 0xff03ff03ff03ff03 0xfdf0fdf0fcf0fcf0 0 0 0 0) (f8 0xff00ff0fffffffff 0xf0f5f0f5f0f0f0f0 0xfffff0f500550055 0xffe0ffe0ffe0ffe0 0 0 0 0) (f8 0x1111111111111111 0xfffffffffffff0f0 0xffffffff55005500 0xffff222222222222 0 0 0 0) (f8 0xffffffffffff0000 0xf2f2f2f2f2f2f2f2 0xf5555555f 0xfffffff0aaaaaaa0 0 0 0 0) (f8 0xf8f8f8f8f8f8f8f8 0xffff0000aaaa0000 0x55055500550555 0 0 0 0 0)) (N (f8 0x5555555555555555 0xf0000000f 0xf0f000f0f0f 0x5555555555555050 0 0 0 0) (f8 0xf00ff00ff 0xffffaaaaaaaaaaaa 0x5555555555ff55ff 0xf0f0f0f0a0a0a0a0 0 0 0 0) (f8 0xf0f0f0f0f0f0f0f 0x55555555ffffffff 0xeeeeeeeeaaaaaaaa 0xf5f5f5f5f0f0f0f0 0 0 0 0) (f8 0x5555555500000000 0x555555555555 0xffaaaaaaffaaaaaa 0xff00ff00f000f000 0 0 0 0) (f8 0xf0f0f0f0f0f 0xff000000ff000000 0xfffff2f2fffff2f2 0xfff0fff0ccc0ccc0 0 0 0 0) (f8 0xff00f000ff00f000 0xa0aaaaaaaaa 0xffffffffff00f000 0xffffa0a0a0a0a0a0 0 0 0 0) (f8 0x2222222222222222 0xff05ff05ff05ff05 0xa0faaffaaff 0xfffffff0ffaaffa0 0 0 0 0) (f8 0xffffaaaaffffaaaa 0xffff0000f0f00000 0x30303030f0f0f0f 0 0 0 0 0)) (N (f8 0xffaaffaaffaaffaa 0xf0f00ff0fff 0x55005500ff00ff 0x55555f5f55555f5f 0 0 0 0) (f8 0xffffffff 0xfffffafaaaaaaaaa 0xaaa0aaa0aaa0aaa0 0xf0f0f0f0c0c0c0c0 0 0 0 0) (f8 0xf0f0f0f000000000 0xaaaaaaaa00000000 0xf5f5f5f500000000 0xfaf0faf0faf0faf0 0 0 0 0) (f8 0xf0f5f0f5f0f5f0f5 0xffff00000000 0xffaaffaaff00ff00 0xff00ff00ff0fff0f 0 0 0 0) (f8 0xeeeeeeeeeeeeeeee 0xff00ff0aff00ff0a 0xfffff5f5fffff5f5 0xfff0fff0ffa0ffa0 0 0 0 0) (f8 0xffff0000ffff 0xffffffffffff 0xf0f0f0f 0xfffff0f0ccccc0c0 0 0 0 0) (f8 0x5500550055005500 0xff11ff11ff11ff11 0xf00ff00ff00 0xfffffff0ffffff00 0 0 0 0) (f8 0xf00000000 0xffff2222ffff2222 0x50505050f0f0f0f 0 0 0 0 0)) (N (f8 0xffffffffff00ff00 0xf0f0f0f00000000 0x55555500555555 0xaaaaaaaaaaa0aaa0 0 0 0 0) (f8 0xffff000000000000 0xffffff00ff00ff00 0xaaaaa0a0aaaaa0a0 0xf0f0f0f0f0a0f0a0 0 0 0 0) (f8 0xf0f00000f0f 0xf0f0f0f0f000f000 0xfafafafaaaaaaaaa 0xfafafafaf0f0f0f0 0 0 0 0) (f8 0xffffffffffaaffaa 0xf000f000f000f 0xfff0f0f0fff0f0f0 0xff00ff05ff00ff05 0 0 0 0) (f8 0xff00ff0fff00ff00 0xff33ff33ff33ff33 0xffffff0000000000 0xfff0fff0ffc0ffc0 0 0 0 0) (f8 0xf5f5f5f5f5f5f5f5 0xf000f00ff00ff 0x55555555 0xfffff2f222222222 0 0 0 0) (f8 0xfcfcfcfccccccccc 0xff22ff22ff22ff22 0xf0f05050f0f 0xfffffff5ff00ff00 0 0 0 0) (f8 0x55005500000000 0xfffff5f555555555 0x707070707070707 0 0 0 0 0)) (N (f8 0xfffff0f000000000 0x5555555544444444 0xff00f500550055 0xaaaaafaaffaaffaa 0 0 0 0) (f8 0xff00ff00ff00ff 0xff00ff 0xaaaaaaaaaa00aa00 0xf0f0fffff0f0f0f0 0 0 0 0) (f8 0xffffff00ffffff00 0xffff5555ffff5555 0xfcf0fcf0fcf0fcf0 0xfafafafafaaafaaa 0 0 0 0) (f8 0xf0f00000000 0x303030303030303 0xffff555555555555 0xff00ffffff00ffff 0 0 0 0) (f8 0xfffffff0fffffff0 0xffff0000ff000000 0xfffffff0f0f0f0f0 0xfff2fff2fff2fff2 0 0 0 0) (f8 0xfcfcfcfcfcfcfcfc 0xff000000ff0000 0xf000000ff 0xfffff5f055005500 0 0 0 0) (f8 0xfffff0f0ff00f000 0xff33ff33ff00ff00 0xf0f55555f5f 0xffffffffa0a0a0a0 0 0 0 0) (f8 0xcc00cc00cc00cc00 0xf0f0f0f0 0xf0f0f0fffffffff 0 0 0 0 0)) (N (f8 0x55005500550055 0xa0a0a0a0a0a0a0a0 0xff00ff00f000f0 0xd0d0d0d0c0c0c0c0 0 0 0 0) (f8 0xffffffffaaaaaaaa 0x500550055 0xaaaaaaafaaaaaaaa 0xf0fff0f5f0f5f0f5 0 0 0 0) (f8 0xfffffffff0f0f0f0 0xfffffafafffffafa 0xff00ff00fff0fff0 0xfcf0fcf0cc00cc00 0 0 0 0) (f8 0xdddddddddddddddd 0x5555555550505050 0xfffff0f0aaaaa0a0 0xff05ff05ff0fff0f 0 0 0 0) (f8 0xf0a0f0a0f0a0f0a0 0xfffff0f0fff0f0f0 0xfffffff0fff0fff0 0xfff5fff5fff5fff5 0 0 0 0) (f8 0xff00ff0affaaffaa 0x7777777777777777 0xf000f000f 0xfffff5f500000000 0 0 0 0) (f8 0xfffff0f0ffff0000 0xff55ff55ff00ff00 0x5f5f5f5f5f5f 0xffffffffeeeeeeee 0 0 0 0) (f8 0xccddccddcccccccc 0xa00aa00aa 0x3333333322222222 0 0 0 0 0)) (N (f8 0xfff0fff0fff0fff0 0xecececececececec 0x1111111155555555 0xdd00dd00cc00cc00 0 0 0 0) (f8 0xffffffffcccccccc 0xfffffffff 0xaaffaaffaaaaaaaa 0xf1f1f1f1f1f1f1f1 0 0 0 0) (f8 0xddddddddcccccccc 0xfffffffaffaaffaa 0xff00ff0fff0fff0f 0xfcfcfcfcecececec 0 0 0 0) (f8 0xff00ff0fff00ff0f 0xaa00aa00aa00aa00 0xfffff0f0fafaf0f0 0xffaafaaaffaafaaa 0 0 0 0) (f8 0xff00ff00000000 0xffffffffcc00cc00 0xfffffff5ff55ff55 0xfffafffafffafffa 0 0 0 0) (f8 0xff55ff55ff55ff55 0xf000f000f000f000 0xf0055005f 0xfffff5f5ff00f500 0 0 0 0) (f8 0x3333333300000000 0xffa0ffa0ffa0ffa0 0x5000500050005 0xfffffffffcfcfcfc 0 0 0 0) (f8 0xf0f0f0f0ffffffff 0x50500000505 0x3333333330303030 0 0 0 0 0)) (N (f8 0xf0fffffffff 0xff00ff0000000000 0x1155115511551155 0xdddddddd00000000 0 0 0 0) (f8 0xfffff0f0f0f0f0f0 0x555500005555 0xddddddddddccddcc 0xf3f3f3f3f0f0f0f0 0 0 0 0) (f8 0xfafafafafafafafa 0xfffffffffff0fff0 0xff00ff55ff00ff55 0xfcfcfcfcf0f0f0f0 0 0 0 0) (f8 0x5555555555005500 0xcccccccc00000000 0xfffff0f0fffff000 0xffaaffa0ffaaffa0 0 0 0 0) (f8 0x505050505050505 0xffffffffff000000 0xffffffff0f0f0f0f 0xffff222200000000 0 0 0 0) (f8 0xffff0000ffffffff 0xf0fff0f0f0fff0f0 0xf0f0f0f0f 0xffffff00ffaaff00 0 0 0 0) (f8 0x8888888888888888 0xfff0fff000000000 0x55005f0055005f 0xffffffffff00ff0a 0 0 0 0) (f8 0xfffff0f0ffffffff 0xa0a00000a0a 0x5555505500550055 0 0 0 0 0)))
def p9u3d0:=d5 E 12 1 9 (L 0x1fb)
def p9u3d1:=d5 E 11 18 15 (N (q [0x4ff6b7ecefd8,0x37b1ff61fecbfd16,0xfaaef46fe8ddd25f,0xa4bb48fa82fd05f2]) (L 0xcbd88fb) Z Z Z Z Z Z)
def p9u3d2:=d5 E 10 93 26 (N (q [0xc015e81,0x4fa0e017c80405,0x7a07017e80c05f20,0x205fe4081bf90209,0x7e430057204013c8,0x4c05f216017c8040,0x57207017c80005f9]) (q [0x7097680,0xc25fa0c095681024,0xda0e097684889daa,0x8097680c25da0c08,0xda81022ea1308fa8,0x5823ea0e08fa8042,0x36a0708fa80c23ea]) (q [0x706ee80,0xc1bba0c06ce84c1b,0xba1606ee8381bba0,0xd13ae8041b3a0d36,0xce830257a04093e8,0x4c25da1609768008,0x9fa00547e804255a]) (q [0x3f05be81,0x567a1315de85857,0x7a0e15de800b77a0,0x715de80c577a006e,0xde8101aba1306fe8,0x581bfa0e06fe8004,0xefa0106de800db7a]) (q [0xc059e84,0xc16fa1605be83816,0xfa0105de800617a0,0x705fe80c17fa003e,0xfe8007ffa01059e8,0xc0167a0705be80c1,0x6fa0024be82cfafa]) (q [0x21,0x7b0035de8009afa0,0xcfec017bfa0055,0xfe80159fa0002dec,0x10027b000a5e800b,0x9fa0101dec000dfa]) Z Z)
def p9u3d3:=d5 E 9 96 33 (N (q [0x4,0x277c820206de4001,0x1b6f218081bb1000,0x6fc9802095e440,0x1049f2000889f900,0x2002b90019017c80,0x280ae4200404720,0x1802bc8004013e4,0x80af2001c05f9]) (q [0xa,0x11b50801089a8101,0x846d40040057a000,0x46bbc800226be400,0x280af42004047a00,0x45cfc8203015c81,0x102ef200c005791,0xc040bfc803f017e4,0x4010357270081bf1]) (q [0x1a,0x86dd000506ce8106,0x89c740034a33a00e,0xd9d00100956800,0x91aef2006425da00,0xa12ad0801091680,0x1913f4080c255a0,0x2406fc861222768,0x8046d4006423ea]) (q [0x32,0x2bbd000066de8003,0x96ef401705779000,0x65bbd001906ee800,0x21bf400141b7a10,0x20d1d0001139e80,0x146f4003429790,0x70bd000313ae8,0x1018367400401b3a]) (q [0x60,0x7bd020305de8018,0xef4001817f9000,0x96fd0000205e800,0x18fff5801c167a04,0x60b3d6003059e80,0x302df20004927a0,0x6495d009605be8,0x2002cf418fc16fa]) (q [0x22bd0000367e8000,0x36ff40000137b000,0x8bd0001269e800,0x2050f400003b7a00,0x1fbd000501dec0,0x1852f400040d7a0,0x200b3d001905be8,0x282cf400501779]) Z Z)
def p9u3d4:=d5 E 8 65 39 (N (q [0x300380af200,0x40015e4014040db,0xcc008081a3900101,0x9cf20000228de40,0xe002bc8018084e,0xb120301036620000,0x1035e4000046cf88,0x2405720000102,0x2e200010015e4000,0xa02bc8020040479]) (q [0x19467400,0x60d0a4e40001a089,0xc80007c1b3900000,0x8af200009095680,0x2408ac80280c25,0x5a0002201bf20000,0x908da80140611b50,0x845790000480,0xaf400002045e4004,0x44d3c80280c0572]) (q [0x10302cf206,0x6059e400406491,0xd0001240cb90000e,0x82cf208003059e80,0xfc0c0b7c8001b057,0x790002e16ef20000,0x906ce80001a08bc8,0x203428390001385,0xf20000d0ede4014,0x60d9d00080c4e3a]) (q [0xa134f200,0x125e80000608b,0xd00000c3b7a00001,0x87e7400005035e80,0xc14bc80002416,0x7a0000f82ef20000,0x45e4014060b3d0,0x185017790010302,0xef200030035e4000,0x8003bd0000fc0df9]) (L 0x157a) Z Z Z)
def p9u3d5:=d5 E 7 31 39 (N (q [0x120367200,0x60d044e400c1a1d9,0xc800034153900009,0x2ab200612045640,0x40abc80180811,0x7100901036720040,0xd045e280c040d989,0x18084e310030114,0x66200005035e4000,0x40ab88000240579]) (q [0x3124e80000c08b,0xc8000183b790000f,0x81a720000a059e40,0xc3e0b9c80000c11,0x790050302cf200c1,0x405de00008006bc8,0x9240c390001202,0xcf20061d059e4100,0xc0b3c8000001579]) Z Z Z Z Z Z)
def p9u3d6:=d5 E 6 6 32 (q [0x900d39f8181738,0x1890163930741678,0x18117800081578])
def p9u3d7:=d5 E 5 1 33 (L 0x120181638)
def p10u2d0:=d5 E 12 1 9 (L 0x1fa)
def p10u2d1:=d5 E 11 29 16 (N (q [0x2b7a03fa037a75fa,0xdffa0ffa7bfabffa,0x7fa5bfa8dfa31fa,0x71fa47fa23f905f9]) (q [0x19fa,0x197a63fa91fa09fa,0x8fa27fa2dfac1fa,0x1ffaa7fa1dfac5fa]) Z Z Z Z Z Z)
def p10u2d2:=d5 E 10 193 26 (N (N (q [0x20d7e40,0x35f962017e45405,0x7901017e40405790,0x2afe5bc05f90701,0x7e4f405f903017e4,0x867f90017fe4b40,0x5f900167e4003df9]) (q [0xe0ade80,0xbfa01065e8c403,0x7a0400be804c57a0,0xa7e4040b7a0002,0xde9a4037a01245e8,0x10037a04009e8042,0x77a1600de804c17a]) Z Z Z Z Z Z) (N (q [0x108de41,0xc23f90308fe400c9,0xf900197e43005f90,0xc015e4c405f94801,0x7e41005f904013e4,0x4c05f916017e5800,0x5f90f017e43805f9]) (q [0x4dfe80,0x1a9fa00297e438f3,0x7a003cde80195fa0,0xe065e8101cfa0034,0x3e80139fa004d7e8,0x1497a040ade8102,0xa7a1509de8582b7a]) Z Z Z Z Z Z) (N (q [0x1cfe80,0xddf90c11de81046,0xfa007b7e804477a0,0x711fe80193fa2d11,0xfa80053f90c08de4,0x1022f91308fe4582,0x3f90e08fe4006ff9]) (q [0x1b5e86,0x427fa000cfe8d027,0xea001a7aa5027f21,0x63d5e800f57a166d,0x7e858197a040b3e8,0x1b1fa00497e8011,0x3f90065fe810a6fa]) Z Z Z Z Z Z) (N (q [0x7afe80,0x48d7a07237e800ef,0xfa0023fa830317a0,0x40c3e83831f2150c,0x5e804317a070c7e8,0xc31f218237c8005,0x1f90f1c7a804717a]) (q [0x257e80,0x997a10065e80021,0x7a4a065e800cb7a0,0x2a7e810187a0432,0x9e810a8fa58023e8,0x111afa1c023e8302,0x77a0409be8d8277a]) Z Z Z Z Z Z) (N (q [0x1501de80,0x407fa0101de80c4d,0xfa00137e81c07fa0,0x3037e4000df90c16,0xde8105afa007bfe8,0x3c5bea0316fe800b,0xbf90c235e8108cfa]) (L 0x21fa) Z Z Z Z Z Z) (q [0x11ede80,0x12bfa0048fe804bf,0x7a0069fe830077a3,0x101fe87007fa000e,0x7e80c91ba0401fe8,0x1006fa0309fe8580,0x7fa0f01fe83807fa]) (q [0x403fe81,0xefa0709fe8580f,0xfa0f03fe81ca7fa0,0xe03fe8940f7a0012,0xde8540f7a0103de8,0xe80ffa0745feb9c0,0xffa131efe800cefa]) (q [0xf00de80,0x4a77a0e00de80455,0x7a01465e958037a0,0x10a5e41074fa011d,0x5e800a1f90c03de8,0xc40ffa073c7e800f,0x1fa5803fe800b1fa]))
def p10u2d3:=d5 E 9 321 34 (N (N (q [0xd1017e,0x400305f79000417b,0xe400045f79000717,0xfe40030597900041,0x63e4000127f90001,0x165e4001c59f9000,0xc0f5e400103cf900,0x647e4003c3de90,0x10f5e4001c3df9]) (q [0x2030c5c,0x801dc31f2001823f,0x8800305179000414,0x3e40054517900011,0x45e4001c51f90000,0x397e40014717a1e0,0x11c5a8003c73ea00,0x11cd68000179f90,0x1375e40040477a]) (q [0x14d5e,0x80030297900040a3,0xe400003bf900000f,0xfe40024037a004b0,0xde8000411790009,0x2de80000137a004,0xb02de80014117900,0x45e400006b7a0,0x4029e800106a7a]) Z Z Z Z Z) (N (q [0x70d7e,0x5281c05790025015,0xe4a81c0579020701,0x5e401540ff90e8b0,0x17c403980ff90067,0x13e408f40579009,0x5017e4000c35f902,0x3015e4006867f90,0xa9013e408086779]) (q [0xdfe,0x400b40df9000c2ed,0xe40010baf900032e,0xfe4000133f900007,0x55e80004ef7a000c,0x23da800108eea000,0x123da8001c8fea00,0x100c5e8705431720,0x50c5e82004307a]) (q [0x71fe,0x80001afea000e265,0xe8000109f9000052,0xde82054a87ab0040,0xa9e8e0102a7a0815,0x99e80054337a081,0x60a9e820382a7a00,0x4fe8000011f90,0x1255e801a0027a]) Z Z Z Z Z) (N (q [0x22a015e,0x40a30057100a300d,0xe40010aaf900012a,0xde401bc35f918070,0x15e5881c05f90078,0x17e6c01c05f9080,0x7017e4201c04f92c,0x7017e4781c05f91,0xc07017e4380835f9]) (q [0x26037e,0x4000c37f9000c035,0xe400c40df9000403,0x7e400100cf900130,0x37e400580df9000f,0x37e400380df9000,0x61e7e400540d7900,0x1037e400040d790,0x7037e4006c0df9]) (q [0x41b1e,0x800d8337a000c0cd,0xe803cc337a00361a,0x5a8006469ea00194,0xa7c80058997a0000,0x5d7e400010ff9000,0x727e8000107f900,0x5dfe40010a4f90,0xe785e800013f7a]) Z Z Z Z Z) (N (q [0x20c015e,0x5880405790801013,0xe409880579020501,0x5e400140579d2010,0x15e4092005790801,0x15e4200404792c0,0x1015e4098005791e,0x1015e4700405790,0x2020d5e400043579]) (q [0xd20101de,0x8e004077a0203244,0xe82004077a080101,0x9e8b004077a1e010,0x1de87004077a0203,0x154e8080c2979020,0x31356800044d5a00,0x2501de800700df90,0x31e7e4080c0d79]) (q [0x2d7e,0x4003045790010115,0xe400004579001025,0x5e80030b57900003,0x35e80010207a0004,0x331e80011407a000,0x46abc8001188f200,0x4453e4001198da0,0x4c09de800000b7a]) Z Z Z Z Z) (N (q [0x2f7e,0x400008bf90079015,0xe4005c05e900040d,0x3e40000edf900006,0x97e400002ff90000,0xbfa401a004f9009,0xc017e40290057908,0x15015e4205404792,0xc15015e4001405f9]) (q [0x6b7e,0x800147b7a0067009,0xe80005237a000044,0x7e40014bf7a00100,0x1de8600c277a0036,0x1de8000c69ea001,0xc0ade8001407fa62,0x101de8000c29f90,0x20501de80014077a]) (L 0x45f9) Z Z Z Z Z) (N (q [0x4c015e,0x4803005790010015,0xe402741979006501,0x5e4000041f9080c0,0x11e4219404790854,0x13e4001040f9181,0x3015e4204c04f900,0x36015e4006405f90,0x34017a401e80579]) (q [0xcfe,0x8001032fa08072a3,0x68001c69ea000071,0x7e8001ca5f900410,0x3de8001c85790000,0x20de800104b7a000,0x4129e800384b7a00,0x215e400140f7a0,0x7287e4001d6ff9]) Z Z Z Z Z Z) (N (q [0x508de,0x42004227900011bd,0xe4001c6ff900031b,0xfe4080c237900640,0x9fe40004c979000c,0x195e4001064f9000,0x1195e40000f77900,0x7197e40000e9f90,0x38fe4004005f9]) (q [0x1705e,0x8000587790856009,0xe80004ff7900050a,0x5e42004287900010,0xede4015829790001,0xfde400050179080,0x11d1e800e8297900,0x4283e40004a1790,0x4c7e400014d7a]) Z Z Z Z Z Z) (N (q [0x511de,0x82004467a000070f,0xe800305379000414,0xbe40004537900071,0x4fe40000e7f9002d,0x14fa400019ff9001,0x8de4006423f900,0x5ffe400017df90,0x3afe40001a1f9]) (q [0x801469e,0x80004337a00011a5,0xa80000217a000149,0x5e80005137900007,0x5de8003c0a7a0801,0x299e80005377a000,0x1295e400013d7a00,0xe029e80014557a0,0xaa009e80005bf7a]) Z Z Z Z Z Z))
def p10u2d4:=d5 E 8 258 35 (N (N (q [0xb8cfd20a0,0x219de4043433bcd4,0x804047900080bef2,0x517de410022f3,0xc800405979000624,0xcf20005165e41002,0x2c3c800403d79000,0x287af208010f1e43,0xc021eb48781c3de9]) (q [0x1a01bd2006,0x1037e4007c06f480,0x23c0df1000281bf2,0x6201035e4040a06b,0xc800140d79690081,0xaf20801035e41002,0x63c8b0040d790f0,0x81af21c01035e40,0x40c3cbc808a80d39]) (L 0x97bc801284579) Z Z Z Z Z) (N (q [0x3883f2080,0x7103e4000e5efc80,0x1c8bf9070b80bd2,0x70bfe4000e17f,0x4a081c0579002080,0xaf20825015e4104a,0x23c8281c0579670,0x808f200030bfa41,0x40602bc8080c3579]) (q [0x101876f2020,0x30fce4140626ad00,0x104077a000190af2,0x330fe400063ef,0x48280c0d791c0081,0xaf202031e5e4044c,0x6ac8007037f9010,0x186eb20010035e43,0x2606bc800d80d79]) Z Z Z Z Z Z) (N (q [0xf02808f2009,0xe015e4380a023c82,0x8083479010b80ad2,0x50d1e410021a3,0xc80004ed79000085,0xed20a2a015e6a802,0x23c803b80279045,0x1804f208012a9e40,0x14c02bc8001d83f9]) (q [0x1823f2000,0x30efe400061fdc80,0x80c1179002b816f4,0x901de8140608b,0xc8000c11791c0280,0xcf4003501de8100a,0x33d020d4067a0f0,0x280cf41c05019e81,0x4062a9d0280c2979]) Z Z Z Z Z Z) (N (q [0xa97af2000,0x9017e5a002023c84,0x8040579090280af2,0x9015e400f805b,0xc800058579001a80,0xaf20001105e4100a,0x23c820d40479040,0x880f20010015e40,0x25ebc800048b79]) (q [0x38eef2000,0x27de4000009bd00,0x10127a00003c6f4,0xe209e8000842b,0xc800108479000710,0xaf200001dde4000e,0x8bc800f41179000,0xa22f2005f045e40,0x622bc80014077a]) Z Z Z Z Z Z) (N (q [0x3300af2081,0x11e410cc023c82,0x28004790002241d2,0x9813015e4000a02b,0xc820d804790c0c80,0xaf2009f015e40008,0x17748005d8fe9000,0xbb1bd200a5015e40,0x2a20bc820544079]) (q [0x4852f2004,0xb0a5e4000a1d3c80,0x44979042b050f2,0x50fde400ac1fb,0xc820050079000098,0xef2000131ce41074,0x143c800e83f79040,0x940f200014c5e40,0xaebc8001c9f79]) Z Z Z Z Z Z) (N (q [0x501846f2020,0x31bde4000a64bc80,0x40657900003a6f2,0x5195e41002323,0xc80001d17900021e,0xcf2007b03de40002,0x74bc80030e379000,0x21c5f20000515e40,0xe5fc800413b79]) (q [0x400a28f2000,0x115e4000287bc80,0x3c127a0007820f2,0x141de41002523,0xc80001e57a00002d,0x6f2000e049e8001c,0x83c800a81179000,0xae6f200015c5e41,0x27f3c80005b979]) Z Z Z Z Z Z) (N (q [0x1c022f21e0,0x51c1a8000a39ad07,0x804734a00029baf2,0x23115e4001223b,0xd0008c117900080a,0x6f2000514de41002,0x293c80004e779003,0x98b7d2000908de40,0xa373c80004eb79]) (q [0x282af2005,0x704de800120abc80,0x1579000492ef4,0x52cde4001208b,0xc8012c117900029a,0xaf200080e9e40010,0xb3bc800004379000,0x41aaf2000021de40,0x8083c800108679]) Z Z Z Z Z Z) (N (q [0x1281af2021,0xb0356400081b7c80,0x43759000386fb2,0x34cee40000b6b,0xc800604579000486,0x2f40018045e41406,0x18b9000405179000,0x28a2f20801141e40,0x272bc8001ce5b9]) (q [0x816af2000,0x415e40008223c80,0x1104790000022f2,0x1956de40000def,0xc80001697900002c,0x2f20000057e40002,0x5abc800050979002,0x5052f20000127e40,0x20abc80004b379]) Z Z Z Z Z Z))
def p10u2d5:=d5 E 7 131 35 (N (N (q [0x40085cd200f,0x4009e401de013c80,0x2405790012882f2,0x809011e4104a203,0xc8280c3479010185,0xed200ed015e41434,0x333c8085c6769000,0x48bef20009165e40,0x121ebc878143c69]) (q [0x9275e40,0x123b3c8015c1579]) Z Z Z Z Z Z) (q [0x50102af000a,0x704de424040abc00,0x8157800049f2f2,0x5101e4006a203,0xc820052069000291,0x4f21e09011e43812,0x23c848083479050,0xb808d200090d1e40,0xa763c800142e69]) (q [0x48a2f21e3,0x8041a4007208ac87,0x814724a001182af2,0x914de40012373,0xc80014ea7905018d,0xcf20009195e40000,0xecbc80014e979000,0x2288f200d90bfa40,0x40afc008081578]) (q [0x3022f0003,0x5035e4100a063c82,0xd40c790f02818f2,0x1c05031e4140c3c3,0xc809840d59011f01,0xad2028f035c41454,0x69c801040d79050,0xd81ab208010d9640,0x300abc818601171]) (q [0x193ef2000,0x31dde40c0c08bc0e,0x140c7905018f0f2,0x20330d6404063eb,0x4828980d59050186,0xeb238010dd64000a,0x6bc8001811f8010,0x3022f00009035e40,0x14205bc828181178]) (q [0x2a06f2060,0x80e9e4001081bc80,0xc4379000188672,0x3803041e4000643b,0xc8200c1079040190,0xcf21e03041e43806,0x83c818a81139050,0x1874f20203124e41,0x4061f9c818981159]) (q [0x4874f2000,0x5121e400121f9c82,0x4c639f80098c72,0x55e400080a3,0xc800016379000713,0xcf200041d9e40006,0x979c8000c1179000,0x1893720005275e40,0x60abc8015c1179]) (q [0x49faf2000,0xa1d9e400147ebc80,0x12c15790004966f2,0x9355e4000a2eb,0xc800145d39001202,0xf200c5045e4005c,0x8bc800b81139000,0x2084f2000f051e40,0xafbc800381479]))
def p10u2d6:=d5 E 6 57 33 (N (q [0x3c04,0xa3c1c02051e020d,0x28f0485c0469003,0x40a3c00090b9a400,0x102af02008147800,0x12203c8a030b9a40,0x12caf0285c66690,0x5e0abc002c055e0,0xf02af078243c69]) (q [0x100c,0x433c1e06041e0e03,0x20f030f01078147,0xc0634d406044e000,0x313ef0d818115800,0x500abc1e39041240,0x1482af0029c15780,0x8143b3c000a275e0,0x3e02af000248a79]) (q [0x1006,0x211c862113464310,0x81a70e0181078140,0x63e34cc060456030,0xd822b0e014365900,0xc08bc0006055e00,0x50822f030203a780,0x4206bc0008275e0,0x310ef020181078]) (q [0x238147900,0x5c0a9c8059055e00,0x48ba72015c5d390,0x18008bc0085045e2,0xe4282270e00c4239]) Z Z Z Z)
def p10u2d7:=d5 E 5 14 35 (q [0xb99c088c00,0xb89d381c1081870,0x4226034600c421b8,0xc0e06c1058041081,0x8707c06041a23804,0xa38001141478170,0x1028d00017051a00,0x400a3c078781468])
def p10u2d8:=d5 E 4 1 32 (L 0xe0843618)
namespace Cp9u3d7
def R:=l3 B p9u3d7 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d7 i n:=d7 jc ok
theorem a0:R 0 1 0x21=true:=by decide +kernel
theorem safe:∀ i t,p9u3d7 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R:=l3 B p9u3d6 p9u3d7 1 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d6 i n:=d7 Cp9u3d7.safe ok
theorem a0:R 0 6 0x881c0e078dc31b=true:=by decide +kernel
theorem safe:∀ i t,p9u3d6 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R:=l3 B p9u3d5 p9u3d6 6 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d5 i n:=d7 Cp9u3d6.safe ok
theorem a0:Q 0 [0x8a2046a,0xe10a283449449440,0x8c4623dcc3b130c3,0xe1b224884431b00,0x431b269e0f03a202,0x24a0c00c90000492,0x924001107930e86,0x3604791240e8c207]:=by decide +kernel
theorem a1:R 16 15 (p [0x1f17c0dda1b25,0x708be10ba0c0249,0x249249138861855c,0x8c39311924813800,0x1e2101713c6c1e8a,0xc00000022210fa2,0x48a487c90ba0e10b,0x930e861023c89207])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (s a0) (s a1))
end Cp9u3d5
namespace Cp9u3d4
def R:=l3 B p9u3d4 p9u3d5 31 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d4 i n:=d7 Cp9u3d5.safe ok
theorem a0:Q 0 [0x8cc00184030,0xc1d98000001070c6,0xc90fc90185f10600,0x60b80dd060a28380,0xa0c106020820c041,0x6020820c2491002,0x4a0c909e20e00092,0x4c24924984924930,0x10618dc241041041,0xf80c040208301041,0x602083010490082,0x40c0830020c07020,0x5060388608301c00,0x9c0002a10786115,0x18d186a492440001,0x2f05108309c1041,0x41f041698208201,0x820005c1044041,0x18038104020f2081,0x184107011e04100,0x8b8604020619108a,0x28c24baec207c203,0x75d75d01e1215240,0xa48549f982553193,0x920460460d24924,0x9249a49249249240,0x30808c3000cc000,0x181a0951c01,0xc0c3076600000003,0x808c30066000000]:=by decide +kernel
theorem a1:Q 16 [0x12492009,0x185c80da083e086,0xc144945a71bc1041,0x6082082082083810,0x4104105145545151,0xa28a8f14d1ca329a,0x28e4708f426e4723,0x911188c470e19f23,0xca20a20a20a223ed,0x92082682082082a8,0x2c104104105a6082,0x82082d3042a4aa0,0x100825500aa08201,0x4105a60820820d2,0xa820820820e44228,0xa30932422fc823b6,0x26ec848219208648,0x21e798c1b799230a,0xf861ce2713892492,0x49c43d9182bc4e5a,0xec10819108a28c24,0xc36c2fbc26b86d35,0xba9b9b5b69acd76b,0xb010410482410410,0x4020820838104104,0x10410414619189e1,0xfc4cd64824904aa4,0x83f30482488e2300,0x9249271249249249,0x2486e832440492ec,0x924984924c2492,0x613b3a23ba17baec]:=by decide +kernel
theorem a2:Q 32 [0x834,0x1c047938224a6ca7,0x41c8506a34613118,0x4823c0180c0dc210,0x1800048c14f,0x2082d0eec6805380,0x4a0c602e100c3,0x5209028004141118,0x24e25f08c9fc4aa0,0x838107505e070381,0xc0820e0718cc6012,0xe47c96bb08f418d0,0x8208270118201046,0x400010550232412,0x48461d0c20002325,0x508c3a18408d5244,0x3208c6790466b0fc,0x7242888d4604623,0x2718c08f222311a3,0x877d0c3c930e2492,0x536231190e486e0a,0x20a20a38c653ca7a,0x208381c082698f03,0x81c0820820e31e45,0x1451c8b4e2354c7a,0x17d820e07026304d,0xe70381c0820820e3,0x1e85111a9e4e3184,0x44623470dfa1847f,0x261c232492536232,0x550da202307785c3,0x585f0941920004b4,0xe9b85c849ac909e4]:=by decide +kernel
theorem a3:Q 48 [0xa209391c,0x237d88d531820e04,0x1379c0e070381041,0xc0ec63c8847227bc,0x24fc3211fe10d86e,0xd0d80c01233bc771,0x5ed11e03dc9739c6,0xf0dda1b809249001,0x9f2304df06021b06,0xd0436112fcef85c4,0xcd6ec041241ce0e0,0x8209be082082a3c,0x820820820825ba2,0x8844915147562335,0xe490476c8dd9042a,0xc28c30c28c283844,0x28836133c1441441,0x441d59215240a485,0x490a92a98c984904,0x98e2306924924924,0xd249249249230919,0x7f25aec249049724,0x1067926396e5fa0c,0x9057a0e100b7db61,0x315e301b4211c04d,0xa06caf92d74af011]:=by decide +kernel
theorem a4:R 64 1 (p [0x130e8610,0x23c8922335c46338,0x8c5f11bee2781f0c])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp9u3d4
namespace Cp9u3d3
def R:=l3 B p9u3d3 p9u3d4 65 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d3 i n:=d7 Cp9u3d4.safe ok
theorem a0:Q 0 [0x941245f0402a,0x8141805041609419,0x201541b288e4c05c,0x281690403283418,0xd04105506506032,0x82082a8328328306,0xf483433a86370941,0x8be1242b49248570,0x924900d20fd2890a,0xd2492492492f5201,0xa41ba500950414a0,0x5065114a12412a09,0x6a0140b2a0a50035,0x12d213d2aa5514a,0x92654aa29512f237,0x1ab0c3016911f235,0x1a107e1043d4856b,0x90aa344640aa8413,0x290800005889791b,0x896b0c3017448961,0x6e10422642080ac,0xa4c9a104c88a860d,0x201443512102412,0x120a2682014a1249,0x124954a94a254a,0x490010a10a10a144,0x820482424144d040,0x2942492002492a95,0x2944a94920021421,0x4214284920824120,0x924910006504bb00,0x493090092612002,0x45048a0914498dc3,0x1a05c30c083c8c30,0x141181c00002aeaa,0x30180d575574178,0x8ec09a0107604d04,0x1008db075d403417,0xa01a753aa0c68c68,0xc6851e0884e31a30,0xc111a1c00002aeaa,0xf80c06abaaba07c,0xc6e18618105a630c,0x1181c00002aeaa0,0x30180d5755740788,0xa48000a0d028891,0x2c005c00286440c8,0x40015322064202a6,0x444c8140a20140a1,0xa0d0288912c0,0x1c00286440c8400,0x15322064202a6444,0xc8140a201401e100,0x1d0417a0d2546221,0xea0a90ea8394905e,0xa75404b493abd517,0xabd4ea8bd40248c3,0x5ea49240202a4c,0xa110640492492492]:=by decide +kernel
theorem a1:Q 16 [0x1aa63,0x723720878225b8dc,0x8c304415e3000016,0xdb6da6b35db69add,0x566b9e1861810416,0x30c01008c00005b6,0xb36b26b66d35baac,0x2bf600ec08208e41,0x180045b6ab51ad1a,0xd5a9d500030c08c3,0x838000000991a,0x29d42d44d1ac0941,0x82940a0ca050656,0x9a4825412d320540,0x5414a006a504b409,0x69552a654a92952a,0xa54c81482491e080,0x55028300a0894141,0x8201541a4c028165,0x402e834180d0410,0x5505d0603282082a,0x8328301940030341,0x2a3c4f8186043c38,0x991924b8df,0xb262649ac0c3023,0xc01070000001247,0xa0da19d44d1ad250,0xccf0909249052849,0x2482492492480085,0x896112c2843ec01,0xd810410682300400,0x43aea0da7507e9d4,0xea84932324124124,0x124905a60954907e,0x60984922024123b9,0x2ec08124c2512493,0x944a255249f5932,0x227d028b80a48000,0xa0d028980a00ee00,0x143a20e40fe00173,0xa20298c05c431310,0xc0a05100a832420d,0xd99e123f8c000a37,0x8892502082412090,0x91dc92440012ec0,0x312052700e084a64,0x9261249309148410,0x548349a4426905a4,0x33a09506a80d40b0,0x82a41aa03504aaa5,0x454a4954aaf54c80,0x7b23763561b0005d,0x8ddb6372005db636,0x1005c21186c11030]:=by decide +kernel
theorem a2:Q 32 [0x2,0x76195c23c32bb028,0x8000126d64c6b240,0x62088a26a28f2834,0x7985468a2882d144,0x468385470a2888d0,0x70c22344468a6d37,0x228cef93b66b8580,0xe4861d0eb9c38a70,0xc30e41e11e854790,0x7847a11188f911a6,0xca70b90d35c2c072,0x480c20c20c3ae64e,0x51c208381c082f02,0xbc0e07020820bc0,0xc9212cd70b01c8c9,0xce8f288289a0a20a,0x30d4c904104104c6,0x8209a0ca082a820,0x820820832330b919,0x35c2c0726e70c0b1,0x8602e041058c3015,0x518020ab80000919,0x89c8cdb1376444b2,0x98c9551289c6324,0x5c1b3532994924ca,0x55255329940b40b4,0x4b40b656692654a9,0x2954a9265937d328,0xec09a01876079041,0x18020e1220da8a2b,0x53aa0dc8dc8dc821,0xe089ae30c15c3031,0xc4780000908667c8,0x43b626ec9ae78618,0x6041058c30155180,0x20e0000246437233,0x6c4dd9301a06cbf9,0x2d7618fb00760410,0x4118106a78000c88,0x36a26a2b53aa2492,0x6cbfc484928985ea,0x4124820924900d28,0x928d009040309204,0xb4a031b1a06e272d,0x764dce181605c30c,0x83c8c30141008c0,0x5b6b36b26b66d,0x35baac4760416010,0x7607904100804610,0xdaad46b46b56a754]:=by decide +kernel
theorem a3:Q 48 [0x8a083,0xa104100604106804,0x1d754a3ad506d5a8,0x6a122926904ca30,0xc30349470d0e2713,0x89c4edaebaebac05,0x86c17686c0604200,0xc4a20d011475d446,0x9feba86c361bb436,0x386211b28468468,0x478c608b93f0532c,0xa4924ab291ed2496,0xaca47b4932a5494a,0xb54932cc5e990362,0x7000010c30e1a8ef,0xc6a1b0d8b406f484,0x1c09b808d5c083c8,0x208208c300448b55,0x1446b403536c6800,0x5da1005d08db0000,0x20d44901ac00e44,0x51879d0c2046ae46,0x185370408d545185,0x6888d0f08801072,0x8d2f90466b1bc06,0x8c3e882882882888,0xc16a304104104c60,0x8208208208208208,0x20c8ca4f2326b19c,0x722215241209318,0x451451250683c268,0x2c92492492552492,0x4924931a3f248633,0x58be0390184160c2,0xc20c22356104105,0x8208209fe09bc820,0x820820d208208208,0x324923368ae033d8,0x6d322397d949d08d,0x8d08f18ee68f82a,0xe45c46994ca65328,0x968f74ca3db273a4,0x92651ed6aca49940,0xb4906d1ed24cb317,0xa641149348041a08,0x40209a082630402,0x820820820d208a0,0x820c9202c37202ed,0x13c0780083800054,0x20f0c31a30d49248,0x140000aaeaac2e49,0x4d7288f221e0a210,0x6838208209fe082d,0x304104020802447b,0xa85a88d683f511e5,0x1455441441461a99,0x2082082098c10410,0x4104154104104106,0x466172326b8580e4]:=by decide +kernel
theorem a4:Q 64 [0x83b23b2,0x26a288c110248759,0x24913768feeb5e01,0x2c781834ecfc96ba,0x83b0876858f088c,0x2224dae65e4935b,0x9d029002a1060904,0x804ca040cf803065,0xc600606e10861c00,0x100151181c0,0x9a08c09a08201180,0x230322d5451456a7,0x71a68c68c30c8e34,0x618223063c000091,0x50dc922b68eeeb1e,0x309ab0f24b5d0215,0x61840180011d7592,0x490476c8dd90041a,0xd574192ac248240,0x2412b7a24a0e4683,0x5fe491076a0dd900,0xcab93800008710e1,0xc350bb8920b43b20,0x1492835fc9048260,0x1490bb92832412a9,0xa00aa921e6aace48,0x241a4c41c9e4a9e4,0xaa493099492498a9,0x2493099463490680,0x370c31209002de,0x2b23924915b6,0x46ee0010c05bc000,0x10c0c30000140000,0xa0502ea2acf2482d,0xa2bb861743894401,0x8120d030270d4412,0x4168764842a48241,0x30920955c9069249,0x2492492492492498,0xd5f92431db237645,0x5c0249d54f925aec]:=by decide +kernel
theorem a5:Q 80 [0x42a4aa010082,0x5500aa0820104105,0xa60820820d2a8208,0x2082098e46cc2d98,0x9b3694e035642083,0x808f0208045c3020,0x10069128ea288d68,0x2f51118644dc3226,0xa288c30c88864dac,0x9249adcee44228a2,0x8930b8f0c0f0a6f0,0x9ae9b2dc9f09c90a,0x9205242a4854954c,0x64c24825ef118349,0x2492492692492492,0x4931c8d2f3bcc667,0x98ed25c1f56228be,0xc9048242a4a24825,0x709aa9249249249,0x2492492498dff924,0x31da47bb20201008,0x2550082080410416,0x9820820834aa0820,0x82082637fd949d90,0xdb3686c06ac242a4,0x824120984904bce4,0xc2fb924924934aa4,0x924924926357d178,0x586c361bb4360356,0x226a20a2d3051051,0x510413410410410,0x7904104177c10410,0x4105bf919ee1ece7,0xd86c37686c07b35,0xef7bae8798e5790e,0x20bce082a82080,0x4004105df0410416,0x9e469cf47ba0dab5,0x6d475c104604118,0x38104020f208008,0x2cfafe9cf50b5134,0x6b4ea88a2a324120,0x90a92aa248250648,0x3492492492552492,0x4924931c8e490c76,0xc8dd900855861849,0x440181200245daeb,0x249208ed41bb2130,0xb8e4854904806aa4,0xc24825af241a4924,0x924934924924d249,0x3eb31c8e490c76c8,0xdd9016493182c926,0x305924c608ac931e,0x3192d5f24c6088c1,0x2734f846dfe64954,0x107020ea0bc1b041,0x781c0e64105820e0,0xd836be0de3198db7]:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u3d3
namespace Cp9u3d2
def R:=l3 B p9u3d2 p9u3d3 96 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d2 i n:=d7 Cp9u3d3.safe ok
theorem a0:Q 0 [0x80a480,0xa0d02835225803,0x9c0028640a190800,0x2a6412c321015320,0x54c8140a0502cb23,0x946f9ce1615e2729,0xac0a10000a0d0283,0x52258031c0028640,0xa1908002a6412c32,0x101532054c8140a0,0x502ca35e50d9cc47,0x84f89ca6bc69a33c,0x68671a29c68171a0,0xd171b86346181b8d,0x18a631a30c111b60,0x29802ba2ba286c,0x43c2d57457458067,0x84063a082f41a4a8,0xc1a87a82a472951c,0xa482f50b747b04b4,0x952bd4aaf57abd5e,0xaf457c8f10d87785,0xe313c4d680491841,0x17a92490080a932,0x812d064049249249,0x213f232d86cb62fc,0xb70b2dc4cb66b4cc,0x29984d4cc2ca8543,0x8146a65265216e92,0x4a94ca15329925a4,0x9265329247b4ca75,0xd0986dd742619dd7,0x5d742704b2c8c4a2,0x912822b1282d3128,0x328ae460595d065c,0x1c77125804a0922b,0xc100aa0506014194,0xb28a7044f820154,0x3a4c02832814100b,0xa1e60c0f3065044b,0x82a82e8301941941,0x94195d7419656fe0,0xcb2032ca3b073029,0x149cc4796c120901,0x810e4bb710995a61,0xfc0a29149ce96496,0xc3b92095404c9802,0x64cb886f0293896e,0x164e229255c40602,0x6730ce4cc6009d28,0xb241273003260099,0x6f101325524e64c2,0x4e64ca4ca4ca731d,0x9273540649cce617,0xc9964242b9209213,0xc1c49a41241c4954,0x1f9a8084742824e2,0xe249cf189824838,0x92e830939832caff,0xd92730712dc4c124,0x1c4b6e96e12732d9,0xcc93983883882ee2,0xe838e203066301c7,0x1a583882e8301c41,0x94194197101832ba,0xe832e23b06591935,0x6749a29a29acb2b3,0x14d07e29a2b268ac,0x53496c8b48ac8a2b,0xae80c060301baeba,0xe81f86accda4d14d,0x14d659598a682714,0xd159345629a4b645,0xa4564515d7406030,0x180dd75d740bc148,0x429068a4824214a1,0x4a141b4b8d041242,0xa06e8209248554d2,0x3342a159ada4ebb8,0x80c060375d75d75d,0xc6634d19e351671a,0x5c68171b8dc31a0,0xd146186346346182,0x236c00000ae8ae8a,0x30180d574574586,0x82f3693413d26d26,0xa8cd159ae3a4d579,0xa4562b34f64ba695,0x7df7d75d0180c060,0x375d75d01f10ad14,0x6a26a44569148c20,0xa351a2b71a42b485,0x69248546a25a651a,0x6a4924924eba0301,0x80c060301baebae8,0x78281f14262817c,0x4594594062bb2cac,0x5813147729cc07ca,0x2ca0315d960a33c4,0x3ca2ca0309ba738,0x2cce5c6577101cb3,0x161ca0395d964a3b]:=by decide +kernel
theorem a1:Q 16 [0x23dc2b984d,0x509ed42a111828d5,0xc9eeb691ed249329,0x528d54ae52aca492,0x552a924948bb0dc9,0x22eed89bb2201248,0x325e08092449d225,0xa4954b941251a06a,0x4124924856924995,0x216c365b23f216ed,0x2dbaa9ab354da4d2,0x19aa8ad66a9ac9aa,0xcacf749ac8ad93db,0x34aaaaaac92b81f2,0x2aed89bb21ab3355,0x36934866aa2b59aa,0x6b26aac7cf749ac8,0xad93db34aaaaaac9,0x330dc8abb626ec98,0xd34678d14e342b8d,0x43c6e370c68c0da,0x4618d1860ae1820c,0x4780001a249150dc,0x94db4bb202182410,0xc904806aa4821923,0xcf319579cac7248,0xc45f0ca8b9e27139,0x525524925525591e,0x61b91e76c4dd924c,0x69a33c6822bc6857,0x1a29c6e370c68c30,0x35519e630c15c300,0x41c00004922a1b92,0x9b6976442b41a350,0x66aa5062b4834832,0x2e0a351a90ad2491,0xed2551a9dba35246,0xb292a5248f6a4658,0x6d971391d76badd9,0x1529acd5e45e4505,0xaacacc5e4878ac8a,0xcaa7b15915915915,0x5145b6db6d359aed,0xb4d6ea4e32b329aa,0x5314a6282d565662,0x9ec7b8ac8acaa7b1,0x59159159155145b6,0xdb6d359aedb4d6ea,0x4e05420a8e454090,0x82a82a851caae341,0x490a883a4824921,0x50ac8cd0aa955c69,0x5b6db69acd76db6d,0xb8bb8cdcb233dca2,0xcee40bb902ee7738,0x6298e451861b91b9,0x186088118c00000b,0x68b68b69acd76da2,0xba2cdcb233dc8671,0x4c2bb902e05ee70c,0x53187228c314c6e4,0x61822046301c8000,0xb68b68b69acd76da,0x2ba2ce47ff2adcc7,0xbabcfbc90c167be5,0xc7ef2cf2a9ed91de,0xc9efdf5957df6db6,0xdb4d66bb6d35badb,0x88f68ae51e5227b4,0x8a4610532b93db8d,0x23da47b49242a650,0xa994aaa92492495b,0x6db69acd66b35db6,0x9add65c4c88d3223,0x29a6446ca11a11e0,0x532994994877a492,0x5532854ca4991524,0x8f6924cdb6db684c,0xd61335db684dd09c]:=by decide +kernel
theorem a2:Q 32 [0x47b857309aa1,0x50a8447db051ab93,0xdacd23da49265255,0x1aa95ca5594924aa,0x552492935d649176,0x6b8580e444bc8dc6,0xac30c05a4cbe46a3,0x4231e1043d4856b9,0xaa340aa84132901,0x4000502c9aea7385,0xc873359cc33c8fb3,0x55369355959aa9ec,0xc3aa6b26ab2b25aa,0x6d26b24b66955555,0x5935d64619ae1603,0x9117da289aaa28a4,0x61a98290ad2ab915,0xacd24954d2492495,0x5c9a3354aa4d19a3,0xda25a492526bac92,0x3acd6eb01c98d346,0x78d0ae34538d05ff,0x1b8dc89aa8c30a9e,0x8bec6182b861a18,0x4000092457592935,0xd203931a68cf1a88,0xaf1a15c68571b8dc,0x8e181b4857045f63,0xc15c30c6c380000,0x92457592935d30b9,0x16a32de0b54d541,0x75b54175b54c7db0,0x5d373a4a75334160,0xb3182c160b31e6c1,0x60bd7592b66b8580,0xe49392efc8adf7cf,0x22b7da8cb782c57c,0x8af964b3f3c8ac56,0x2b64f6c8ad9159ec,0xf7242e1722acd70b,0x1c9535595416a94,0xeb6a92e56ab2a82d,0x525b24b64af82c16,0x4b6496c98d92582e,0x492b66b8580e4d75,0x41525506a0812a83,0x523da541ed52ae82,0x8565260d4aa3da0,0x92258352a9554aa5,0x242a150a8590c653,0xe431da15dd0a84a8,0x350409541a91ed2a,0xf6a93741042b293,0x6a551ed04912c1a,0x954aaa55292150a8,0x542c8630dc863b42,0x7ba15082a4840931,0x8350552a3956b682,0x8c612a8a3a09209,0x54aaa3354a169198,0x34d4924a4c437249,0x8db8bb2634d19e36,0x115e342b8d14e341,0xa43c6e18d18606e3,0x46a98c30570c1062,0x3c00004922a1b929,0xb697640a8242a482,0xc1a48241215242a4,0x82412298d260d261,0x24124bc9141a4924,0x920d349249149149,0x1491643186e490c7,0x6847764c69a33c68,0x2ce341b48171a05c,0x6e370c68371a30c3,0x1a31a30c01180200,0x4920bac920b68a,0xef24ff956e64dd5e,0x7da990de67be6b6a,0xf3ef2ca4e567be59,0x24ec92d9f5957d56,0x46186e461db13764]:=by decide +kernel
theorem a3:Q 48 [0x124160a,0xa4aa0b41e0920b04,0x90490490582a92a8,0x308248281c126905,0x504160ca0bcc1041,0x419650410410416,0x75924919b646ec80,0xb155165165498aa9,0xed515925b22acd50,0x5ca4b6416b366565,0x5955d75d750d86c3,0x7686c07ac4482c91,0x5504944820b2524a,0xa3fe924952924934,0xd2a8160b95a954a4,0xb95a6534c16b3492,0x499d75d590db21b6,0x6d0d80f19896050a,0x8144a0502ca9302e,0x2922aa0000504c2,0xc01a30c4ea4000,0x975975d750d86e5,0xb65018b312c0a482,0xc0a1502816549817,0x149000165028108,0x30068c30a4ea400,0x975975d750d86e,0x5b650d8b0162a4c1,0x62aa2ca2aa7bd516,0x53bf28b3b54172bc,0xcc60b3ef2cb2ab2c,0xbaebaea1b0d86ed0,0xd80f5895845509ed,0x42a15088cf782954,0x2a9512d3285628cd,0x2aaa49242b492485,0x692496baaecf3eba,0x86c361bb43603d62,0x170a897896b0c303,0xbf902d12c2a8512a,0x142080ac84c84132,0x93209600035d4e70,0x1f5d4361b0dda1b0,0xdeb0d199ac9ab3a4,0xd14d14da4d198a68,0xa69a2b1591591691,0x59145d75d66ba86c,0x361bb4360336b66b,0x1735536934875b95,0xaa7b37ea9ac9aae2,0xc96a9b49ac92d9a5,0x5555564d7591866b,0x11e0392148a62f81,0x223058490ad048f6,0x902c2412a91d7492,0x482553013292a932,0x92526bac9208cd65,0xb01e44bd912f6346,0x1b039fb1bb6c6e00,0x2bb6cfb840172308,0xc30440184106b203,0x5801e44bd91bb1ab,0xc00bb1bb6c6e000,0xbb6c6c200b84230d,0x82200c20835901ac,0x8734519aaa9b754,0x594556562aafb54d,0x94d32f5359d6d505,0xca698c172caaaaac,0xbaeb2498b3587f01,0xc909c785730b173d,0x9bf50a85422357b6,0x6dc1351ed727b59a,0x4923db26bd1a8568,0xf68f6b94ca31e924,0x9542b491ed52bd42,0xb917669e45d9ac3b,0x80c162a4c162aa2c,0xa2b2931553daa2b2,0x4b258cc66a82e525,0xb20b33eccacaaccb,0x249230ed0de03d75]:=by decide +kernel
theorem a4:Q 64 [0x1a68cd5554f,0xaa2ca28a3349aafb,0x54594d54519aa0b9,0x4d94172caaaaacba,0xeb2498bb646ec809,0x20b0490582a92a82,0xf360920920920b06,0x1055854b82482830,0x49a4104104194194,0x15410582e560ca0c,0xa68cc19416082082,0x82ceb24923368ad,0xd900a28cc0b8d028,0x540a25028165c150,0x1500000526100600,0xd186029228000124,0xbac924b6caec8051,0x46605c6814905814,0x2a0502ab80a02a00,0xa2100600a630c,0x28240000a05925d6,0x4925b657640aaaa3,0xc2a482c2a482c2a4,0x82c2a4b4c2b08549,0x4825506aa95c984,0x904a772550692492,0x492a93492492a934,0x92a93eb31a879243,0x1da2bdd346633a4d,0x9dd268a68a6d268c,0xc5352b8a68bc9a9f,0xc53454de2d2290c5,0x164d7592449da29d,0xd8517dc22154422a,0x30c30a30a0e10215,0x6185230a7f006405,0x441a024522914cbf,0x5d6492411da27ddd,0x8dc30a30bb1b9078,0x6180c9dd43937938,0x4058472028710e1,0x493f2cb0d4267124,0x168740a10150a050,0x68a82a02a0000,0x5068a33480080a92,0xf8410005028140b2,0x4bac924b6caec829,0x48a49a652650692,0x9048a49141b4a57,0x2452482412683494,0x4904a4f245269245,0x248649249249326b,0xac92480bb44bbafb,0x57360b54c7498d54,0x1e0b7df2ab4d1f98,0xd544fc82cc6d3058,0x2da6d33182c16f3e,0x472392489f6c8dd9,0x162a4e55507aa2c,0xa2aa91d516546f28,0xa3354172bce505cb,0x2caacb2ebac9262e,0xd91bb2222a2abef3,0x68a2fb4517da2888,0xe186148e8aa88a83,0x96134472c2aa2aaa,0x8a22341c30d28a22,0x34188e111a0e1844,0x793d7592493b76c8,0xdd930b85d8d08347,0xe30c32374182f1a1,0x5c28570a10630165,0x1886f343e30cfb08,0x1c1a00029d6945f2,0x494db4bb25268ce9,0x346629a89c5345e6,0x9345345e4da4da45,0x21a1f36914c628ba,0xeb249224ed91ba00,0x2c1241608c30972a,0x59466088c11860a,0xe5421704600cb2e0,0x70395065c0e54197,0x5d64909769edd924]:=by decide +kernel
theorem a5:R 80 13 (p [0x18dc,0x31a05c30c083c8c3,0x141180200002aa7,0xd55fe7b30ea95754,0x878e707e0b15260b,0x15516516549e2d53,0xdaa2b24b64519aa0,0xb9496c82d66ccaca,0xb2abaebaea53e07b,0xed1be03d61a68cd,0x5556baa2ca2aa2a4,0xd57daa2ca6d4c663,0x3541729b282e5955,0x555975d64931768d,0x776447604d0083b0,0x268208046008854b,0xa3fe97ba3ae8a3a2,0xe81b85420aa068a,0x4840954c682a82a8,0x208531a4c1a92092,0x258352490aaa485f,0x5c68542d33b42c98,0x86e4931b71764028,0xc05245540000345c,0x1501500002834519,0x9308030172ef1862,0x69140028140a0592,0x5d64925b65764028,0xc05240005940345c,0x501500002834519,0x8840180a0a630c28,0x149a40028140a2c9,0x2eb2492db2bb20c6,0x8c68c68c6845738c,0x68c304460adc0000,0x5547aab7ce397754,0x9faa3fc6782fc6e1,0x8618105a630c0118,0x200002ab5d559e7,0xb37ea937547b8c70,0x4e0b556782d505ab,0x8354c6b1d5059ecf,0x6ab2abd93dabf058,0x2cc78305acd66ce0,0xd905e0c16a1e4669,0xe161b0d86ed0d80d,0xb711ee1509ed42a1,0x5088d504d48f691e,0xd2490aca4d1a9555,0x249234569249915a,0x48542a1512e45d9e,0x79245d9ac5f80e45,0x6fb0076041041a08,0xc00213ba3f4abd2a,0x7463d12743bd0b74,0x4bc8dc4b586180b8,0xd489612a708202a6,0x42080aca4c9a104c,0x81550c1a00a05069,0xa99d179ce039ce16,0x47e2673359cdd09c])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u3d2
namespace Cp9u3d1
def R:=l3 B p9u3d1 p9u3d2 93 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d1 i n:=d7 Cp9u3d2.safe ok
theorem a0:Q 0 [0xa4214834524208,0x528528506d2e3410,0x490a967a09249215,0x5348cd0a85646690,0x2d3be27bcd7967c4,0x93e2b1f115f8827c,0x69a33c6a2ce340b8,0xd02e371b86341a28,0xc30c68c68c304461,0x800002abf15378a,0x79cd395f548f8a29,0xc503f8d34678d0ce,0x34538d02e371b863,0x46181a28c5318d18,0x6088c21000e40155,0xb8a99c53be67caba,0xa37c513e286f3557,0x9b49aa9e936937d3,0x4566b8e9355e6915,0x8acdf547d34abefb,0xea5f45edb53e63ca,0x3b6c83b6c4b86702,0xe8568a35135222b4,0x8a45228d468adc69,0xad215a492151a85,0x4ca34d4924924927,0xa1f659cf65a97659,0x7f658ff6588f0be0,0x3d330a66135330b2,0xa150a851a9949949,0x47a492a532854ca4,0x926454923da65247,0x42e1338e1350e132,0xee3dc6384c4384c2,0xb8a9319a7f15260b,0x198a9305a771537a,0xb9b15272f2c54ce0,0xb1526aaa97d51651,0x65498a3349a57552,0x7aa2ca91e5498a33,0x54172bce547e0b46,0xf2cb2a4d56bf28ee,0x56cfaeb2498bb427,0xba3319c1f59e6d17,0xb8d278b95cad2689,0xd6687f3693e5a179,0x5a4d07b8e17f2dd7,0xa073ffcbe5e2d87b,0xf89faeb248f1ed9,0x1bb24cd267dcf79e,0x76da4ff677f1675d,0x26db39edb1db0ce3,0xb0d266fdb6dfff71,0xfdefccde3b0ff6c3,0x6dfedb7aebaea1b0,0xd86ed0d80f581399,0xd4c2633a9f8e666d,0xcd79a756a67333e4,0x349b5732e4b5984c,0x661319cced6ab2cc,0x7aa132184c869361,0x987098cd56db2cbf,0xaadb09a2c86c3099,0x7755967309aedb61,0x35590ce643bdaa3b,0x398ed545c9aeb248,0xf35847018ccb78cc,0xb395f6df8e9655e5,0x653eb6db6de51db6,0x8b558cd864fc66db,0x6df4b45cce66c3a5,0xb0db6db6dc9aeb23,0xd735c2c0722a4dd5,0x5aa4bf124ea91f0,0x5ab8aa6322ea90f0,0x5aadbc5b6accdb64,0x1f157139e23b7bf1,0x5d545e2db658ff65,0xab88f75dccd545e2,0xdbc5b78d2f1a5e38,0xe23bc69788ef11dc,0x8e3c37238fb41fba,0x331de33cdf8c73e6,0xfc74b1be35c67e6c,0x676b6da2d563361c,0x4799b6f45aac63cc,0xe66aba5b0db6dba5,0xc91dc37244ed89bb,0x20cc5f8cd83b1f16,0xe2bc538ec4fc2763,0xec1c676b1ddec4b8,0xec663b99b6c478ec,0x438ee338ed86c361,0x8ec776db6da6b35d,0xb69add5df050fe28,0x4c50ef88b28b28ec,0x50df2cac5d184c51,0xdca730cf28b28ec5,0x19ca3b1467885f94,0x59476130ae73998b,0x3397194778b0e51d,0xe2c3947728ee51dc,0xa3b09f238186c23c,0x2c1fc4e066b19837,0x19aae760bc1381f4,0x5cee57a3558ced63,0xb458171da2c76334,0x580f45a2e67331dd,0x2c76c31d8edd7406,0x30180dd75d7403c]:=by decide +kernel
theorem a1:R 16 2 (p [0x64,0xd59d268a68a6b2ca,0xcc535738a68ac9a2,0xb14d159169159145,0x49a7f49adf9996f2,0x6e3bd262fc3f8373,0x5666d268a68a6b2c,0xacc535538a68ac9a,0x2b14d15916915914,0x549ad7499f7999b7,0x25e39d262dc3b82f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=l3 B p9u3d0 p9u3d1 18 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p9u3d0 i n:=d7 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x66478cd573b2,0x1c7f1dd173b1d8de,0xab19dac768b19c76,0x8b1d8cd162fa2d16,0x3b15c774b1db0c76,0x3b13c4725c3f0dc2,0xf09c1f25c1703c07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬c2 full b4 (b7.s1 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=l3 B p10u2d8 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d8 i n:=d7 jc ok
theorem a0:R 0 1 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=l3 B p10u2d7 p10u2d8 1 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d7 i n:=d7 Cp10u2d8.safe ok
theorem a0:R 0 14 0x70381d1861861=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R:=l3 B p10u2d6 p10u2d7 14 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d6 i n:=d7 Cp10u2d7.safe ok
theorem a0:Q 0 [0x1380,0xf1b07c1f84af8d82,0xf1b84178d81e881f,0xa368e86184074407]:=by decide +kernel
theorem a1:Q 16 [0x1fc31bc9c,0x6e361b99e886f0c3,0x1b8dc3b6191d1b84,0xd70be371b8614427]:=by decide +kernel
theorem a2:Q 32 [0x3f1,0x5c5f15c4f17c47c2,0xbc22389f84786370,0xb8f1b0fd18610fe1]:=by decide +kernel
theorem a3:R 48 9 0x17c6c67846f19c5f=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d6
namespace Cp10u2d5
def R:=l3 B p10u2d5 p10u2d6 57 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d5 i n:=d7 Cp10u2d6.safe ok
theorem a0:Q 0 [0x1b7288,0xc4edb0c11844f132,0x21f88e1fa2200dc3,0x7c8c217c3084e004,0xfb6441f45d05d101,0xe01fb0e7601c6db4]:=by decide +kernel
theorem a1:Q 16 [0x46,0xc8f44a711e365388,0xe3f8ef1b1bc5f27c,0x1f05c0f25d184787,0xfb23800073307fb2,0x380007336dca2087,0xd9dc00000e664487,0x180e3fc23b8ce88,0xde338c307427c000,0x3008a28eae115e23,0x1b17f23b401115c6,0x18608eaf00dc0006]:=by decide +kernel
theorem a2:Q 32 [0x461,0x44bf0061802dc018,0x16e0138600046147,0x8e4c5bc9a278070,0x95f095e8a28c4664,0x7480496c276c4e00,0x4266c4eda370c6e1]:=by decide +kernel
theorem a3:Q 48 [0x20e,0x7b9de73a4e8fc263,0xa8d1708a1e1141c2,0x27fe4f5603c7b8c9,0x9de8384df84e724d,0xf46145135c2267c2,0x63a24933684bf000]:=by decide +kernel
theorem a4:Q 64 [0x33c06,0xd6755d6f53c28eb3,0x8815f915fc1155d4,0x78a79394708a7f09,0xaf0c28a6f92f4be1]:=by decide +kernel
theorem a5:Q 80 [0x2624131b49c04,0xbd15fd147d870480,0x32ee00016f0c3ace,0x43c05fd07017f3,0xfc0001ee003bc1ae,0x264f27b02705dd57]:=by decide +kernel
theorem a6:Q 96 [0x20461e5146,0x488a28f3a4472688,0x45145184924ed89d,0x89c4c3a18408f224,0x89fa186111a28922,0x3803000004e08a28,0xc209249c000027fb,0x451786109b80117]:=by decide +kernel
theorem a7:Q 112 [0x235e21,0x8447ce11a6dc727e,0x16fca78496de10db,0xc6be66be6db669f6,0xdb600128c31b8510,0xcf8006ccb8000240,0xc000c7a28e451472,0x28a2bf930e86111e,0x4536231fc9246271,0x24930e8408f23877]:=by decide +kernel
theorem a8:R 128 3 (p [0x421125e4,0x28c3ca28c90c2097])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp10u2d5
namespace Cp10u2d4
def R:=l3 B p10u2d4 p10u2d5 131 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d4 i n:=d7 Cp10u2d5.safe ok
theorem a0:Q 0 [0x1b6746,0xc53c09c0db90ee11,0x5ddc3730bae82f00,0xdc07087417810827,0x610118600cc,0x1b4da607098,0x6001030db99b6d30,0x1fc30c00186d34c0,0x8c30006000d43830,0x230980200000d8a6,0x72050c001d00863,0x3124825501d186,0x268700c1d02e3,0xd30740000004181,0x184c01000000004c,0x806613600000000,0x134398007003c006,0x6d36000000026008,0x669b0000006d873,0xb6c01f6186db4476]:=by decide +kernel
theorem a1:Q 16 [0x205f132213c,0x4c880301322023b0,0x930c11d91d91e514,0x623eaf223944008c,0x208466000c1d04a8,0xe067030c1d980000,0x338442fc00a30c,0xae0a213e020c041,0x602083010418084,0x61042330030808c3,0x6600000087610e,0xd083fc11db044461,0xd08e20011c01003f]:=by decide +kernel
theorem a2:Q 32 [0x6068245f,0xc16e30c1d9800000,0x300000e00c20206,0x1803300000000012,0xa315e30c1d980000,0x53920900974178,0x492493892492492,0x44f8068027c0c302,0x46183a09f0000c01,0x3089724120906923,0x9261241211c9023c,0x9249249248649249,0x3eb5188710d01464,0xc230c00003fcdb08,0xfd34184c88c30837,0x3c887c307f186191,0xdc8f5e1823abc01f,0x8000c11843b06180,0x184030c019800000,0x373860ee30c30385,0x186140230040000d,0x837cda4c3600edb4,0x9a60469b0c300010,0x5186020c04020c04,0x10602083018d8466]:=by decide +kernel
theorem a3:Q 48 [0x36100180840000,0x98230800198068c4,0x4878030806180330,0x4610003320,0xd18890708c21d980,0x6ec1be3fc057042b,0xe16e034457bb08a7,0x12f0101bb07b80dd,0x807dd01c02e03760,0xf1de39f6e66db6d,0x26186c06fedb6c00,0xc20c301800009800,0xc0d04a8e067030,0xc1d9800000001ae0,0x1384102f819d9800,0x1ccc00c0d048d7,0x815c0c3076600000,0x60682467c0ae0,0x6183b30000000033,0xc9c13c0cecc00000,0x18f3000610118600,0x1980000000146100,0xc06000026005f8c2,0x33b30000000e66]:=by decide +kernel
theorem a4:Q 64 [0x30808c3000cc000,0xc20230c0033,0x30808c30,0xcc000000061010,0x30c019800000314f,0xc30c117d8c31c0b,0x8608ec2100019184,0x3383818080060682,0x54703381860ecc00,0x6101030c019,0x800000023086700c,0xc00c20230c019800,0x314f0c30c117d,0x8c1fc0b8608ec210,0x1b61b73b5606dc,0x8d8117108030048c,0x39111c0007200184,0x46180066000000d,0xb0444d02fccec470,0x11e837311c1109f1,0x17623a08f4d9f711]:=by decide +kernel
theorem a5:Q 80 [0x1693,0xf0308013f024d8d9,0xb6d320f6136181b3,0xd801840461c8c00,0x200000dce18a630c,0x3004c637230c0118,0x4a08000a05006168,0x10426e30c097e009,0x3800000602023023,0xf800400000314c61,0x860098c6e4618023,0x40000c53c30c30,0x4c6311f186008c0,0x1000001d81d81e41,0x46047208049f400,0xcc0f208208808808,0x360c002009811872,0x3007000000098118,0x11f001c00000dce1,0x88f8c30c0ee46180,0x2300400000740660,0x7904110106c1b4db,0x4d30234d86180c30]:=by decide +kernel
theorem a6:Q 96 [0x48049,0x7724904aa4e04930,0x824924b7ec4e2492,0x764d8db167101779,0x40031d3d91c59f2,0xe110ed8405be411,0x306b00345185144b,0x3a2888e49306e4d1,0x3c03030e9804ab13,0x6361b09808000000,0x4124120823020820,0x8381041c0a30afc8,0x55ed749048255249,0x2412460492493892,0x7120010118018000,0x4a8e1570,0x3018000000000404,0x60300000001b4d30,0x230c04006c36981c,0x800d826c14de45,0x14dda9b844653e02,0x8c31068c31068a6e,0x20c47693784c253c,0x9048349048349849,0x493f24147249249,0x249a49244b49266c,0x51f4d06132230820]:=by decide +kernel
theorem a7:Q 112 [0x34e082,0x20330070208041e4,0x1820267c10612410,0x4104100820820820,0x820828c041008209,0x97181004051e5105,0x132e8920eac1c983,0xc83c830104104104,0x1041041041041041,0x410410790603010,0x40070c0820f20e00,0xc05240000140208,0x30068c01141d480,0x920104820820,0x8208208208041041,0x888d1863e17f968,0xc92412292482452,0x4186130e09249249,0x482493b6861c071,0xd968030808180301,0x181a095,0x1c2fe30cec440000,0x184040c0c0400,0x47406604618,0x4041041060301040]:=by decide +kernel
theorem a8:Q 128 [0x8208808230236,0x4100100c04e3a20,0x1c36c3637e060368,0x423b0db6c06c6dc6,0x36451c06181c011,0x9144e0822220d78c,0x805143e833df8ef,0x9d7073d4710685c1,0x83c08f20c061133,0xfc80c080340e7fc1,0x1113ee043df0c44f,0x3830c04100807020,0x804132e081010411,0x3220820e4e1dfd58,0xf0208875e64ce78,0x41c271cdf9b735e0,0x8381c082083c8301]:=by decide +kernel
theorem a9:Q 144 [0x29f,0x360452e4a8f0d8,0x703cc0410410410,0x79041000d143a479,0x2d77689fcd3c96ba,0x210414ee082a8208,0x410082086c10410,0x414ae2221187610e,0xd0a4fc11db044469,0x9d2fa4708fc26f04,0x1099e2374be04095,0xd27c48e08220208c,0x1041041041e4102,0x208051ba28fc146,0xe082082083203010,0x7020828bc1041101,0x40208070208041e,0x4102024828bd1041,0xa2f04110104118,0x38104020f208101]:=by decide +kernel
theorem a10:Q 160 [0x34089c0023,0x1f043601c0f20820,0x82082082083c8208,0x153806043fb4,0x62ec1e4b5d4518c3,0xd0bc96ba14f860e4,0x85ff0207016baa4a,0xc7cadd5786d7ba87,0x2558490bbc025739,0x2b7cc3824a6f3ffa,0x2d74cf25aeed1679,0xf792d7768b1cf7c9,0x6bbb457e79e4b5dd,0xb68adcefc96bbb45,0x5e75e4b5d8a9cd7c,0x96ba14f80410228f]:=by decide +kernel
theorem a11:Q 176 [0x8614d82614613,0x40461e5187526154,0x90292152433f2553,0x1930a6c129fc460d,0x249249249a492492,0x4927221145144992,0x16af2489bb433ba8,0xa2893242d3e49137,0x685777604e02068f,0x2082d0eed91c2067,0xf2082d0e83082018,0x6125584104184184,0x186111b378514514,0x418418418446cde1,0x4104104104360b0,0x4104107505820820,0x8208308201009544,0x20101100026166e4,0x82412098536094ef,0x86d524924926954,0x9249249240445851,0x8618446482611182,0xd01104904920954,0x924118124e249249,0x249a40101180c000,0x482492412a938,0x1209276249249249,0x5400410436082a82,0x804020104165e08,0x2083b464e8be4b5d]:=by decide +kernel
theorem a12:Q 192 [0x215418618618,0x446dfe0208201060,0x3044616de8a30c86,0x41040200200,0x2000002616fe4824,0x120454984904a9f2,0x616ee4924924d2a9,0x24924c24988a2ddd,0x1d1181188c451c89,0xa83461446104454b,0x8001041001040006,0x44d88a28a2018882,0x8a2dbc1041041046,0x1044547a28e04104,0x1c0f208380041020,0x8081000436700501,0x1d018302d9e4041c,0xf20804410023007,0x73866be30c303b91,0x86e4023004000000,0x208040200201000,0xa38100820e0790,0x41041c0020810100,0xc26000a001b4c36,0x401861003082e18,0x418418446ac20aa0,0x82082082d3058208,0x2083a82c10410410,0x44288b0a30c3088d,0x3609844608340441]:=by decide +kernel
theorem a13:Q 208 [0xc0120818198000,0x10a92a8040209,0x5402a82080410416,0x9820820834aa0820,0x8208200100c06000,0x45108a28a0d37,0x242e5e4913768b77,0x610a9205242a4aa6,0x32612412adc460d2,0x495492492492ee49,0x24924c20820841c0,0x41181c0804010004,0x8234c00006049248,0x90171f2480da0ba0,0x85410082412a8041,0x4020820d0410411,0x41069041041041c8,0x84514447242e1e49,0x13768af7490a9205,0x242a4aa632612412,0xabc460d249249149,0x2492492492612442,0xae86184470aa711a,0x248241209441a080,0x2003018000500010,0x8208808208060381,0xc010650040202080,0x708080280023a033,0x381e41046184041]:=by decide +kernel
theorem a14:Q 224 [0x8c3a1840,0x8d588c30c30a6d36,0x237cf21c88440107,0xfa28c82f01e4b5d8,0x6185a7830e861844,0x703e430a6d362380,0xe8c34c45371ffc1d,0xf0f30b4f861e5370,0xb978dc2e1c46abf7,0x86185369b11b0f84,0xde5369b1198f11c3,0xa88caf88e17de9b1,0xce8e11f3bdf92d74,0x25471ef80413,0x8098000000085526,0x1d0c3088dbf93092,0x960f0471126988a,0x6e3d780054000024,0x960e482402460000,0x823d7004003,0xcf0f1c0000044609,0x397be255c2377e08,0x381c0820b31e0703,0x810582082082c462,0x30231186f12046ac,0x30e26124925dbe34,0xd08b9f18d18d18d0,0x6e341b81b914420c,0x2e75be0000120924,0x92412412a920975e,0x4ba7271249249249,0x308549029215242a,0x4aa6304c24825678,0x8e13492492492692,0x49249249240a4854,0x90a92a98c984904a,0xc711c2e7c9249249,0x269249249249240a,0x485490a92a98c984,0x904abf11c2e7c924,0x9249269249249249]:=by decide +kernel
theorem a15:Q 240 [0x40400300260001,0x4000021524020104,0xaa0154104020820b,0x4c1041041a550410,0x410412550080412a,0x80550410082082d3,0x410410695410410,0x4104954020104aa0,0x154104020820b4c1,0x41041a550410410,0x41242a481490a921,0x525531930920964e,0x2306924924924d24,0x9249249221041608,0x3a1041040208209a,0x1069041d0198104,0x6184041042a08040,0x2095402082010410,0x5a60820820d2a820,0x820820830aa4aa01,0x825500aa082010,0x4105a60820820d2a,0x820820820c30c20c,0x3a18408e430c30a6,0xe111c204721c8804,0x108780040001809,0x80000000100180c0,0x28000000008208,0x4004004000008a3,0xa230221188a39135,0x145068c288c2088b,0x1f86184186186102,0x388c30a6e111c204,0x721c880401083800,0x4008046026000000]:=by decide +kernel
theorem a16:R 256 2 (p [0x1135105169a2882,0x8828832826820820,0x83283c820820b2f0,0x4104104100000104,0x201001000200000])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d4 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=l3 B p10u2d3 p10u2d4 258 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d3 i n:=d7 Cp10u2d4.safe ok
theorem a0:Q 0 [0x9209,0xd8cf8905ea492482,0x490480a932844994,0x932844925b9d0664,0x61865132132102f8,0x4108991132198904,0x194c80000c32133b,0x14f41860ce513213,0x2102784108991132,0x198904194c80000c,0x32302bedce830278,0xc30ca2e522584108,0xb91112c7b12087ab,0xd000018f42591892,0x44b4924a24c84832,0x9289209209041924,0x865303f1090820ea,0x4ca8194011d041d5,0x3292093aa2650b1,0x242a152643209218,0x88861041d4995032,0x8017a08281949049,0xd513285892150a93,0x20864303f0482192,0x87851850e920864,0xc1ce143c3026029e,0x470c23261243d095,0x48633d03b31389d8,0x1b8400bc9a18882,0x83a87aa0e504285,0x72bd4824ea8bd42,0xc490abd49d402463,0xa02f524928832824,0xca4a249249249014,0x90051002980912c0,0x271258190190021,0x32032054a264209,0x902c028140a10028,0x8014c0a12258002e,0x24b0320001081901,0x902a5132104c8160,0x140a05180a498c00,0x53140a30140a1892,0xc1c8000444053006,0x266218c308051466,0x2080629e8714c605,0x31467800f14f14f0,0xc531814c5c30c531,0x803c0b86000fb001,0xc205cc03400e001f,0x800ba04d0c44003,0xd043d53070728209,0x28096812d32945ea,0x497a998995ea0123,0x1c05ea49449441,0x9010150092492492]:=by decide +kernel
theorem a1:Q 16 [0x8,0x4085068810a8e185,0x2204205c844414c0,0x48a4506bc219f110,0xc711b49186249209,0x7a93a94439012492,0x4924805f8416e15e,0x820bd0e92a31105e,0x87541ca482f53aa0,0x25a49d5ea8bd5ea7,0x545ea192461882f5,0x2492010152650883,0x2024924924905380,0x9230c017a9249209,0x7a93a94439012492,0x4924918964944994,0x924924972924120c,0xa0100923080bd492,0x4ea0120c80924924,0x9248c592492e5249,0x2090652405080a80,0x50681444896004,0xf80050c881908002,0xa6440c84054c8899,0x28144029290413e,0x812120bd41009241,0x24924924bd49d4a2,0x5ea482048482f520,0x82402480480a9328,0x44990901508924b0,0xc28d83a060875093,0x8042413050e21c28,0x4796c12f1d08f012,0x4e843c0124924bd4,0x82512f525ea49249,0x9c00140378c00,0x149c30340c233c00,0x1fc002cdb010014,0xa10a05400028340,0xa2244b0019c00286,0x440c840015322064,0x202a6444c8140a20,0x141dd24e837c4103,0x3a492482f5201a48,0x56924924924bd49d]:=by decide +kernel
theorem a2:Q 32 [0x1374821,0x2f48c30249249275,0x2890412a50752881,0x2d2492485210a504,0x1520d2421ea08163,0x949054a750493aa9,0x48554a7521cbbb9e,0x449f4dce1847c618,0x65cc8b9117239897,0x210e572104100001,0x8a7a2670c30ca264,0x44c88990cc099084,0x5c20ca6420820000,0x373b73a0c22e30c3,0x28cc5ca5c84054ca,0x8b91cc5c88b902c0,0x8208000000002820,0x1200140006048d88,0x6362181362180286,0x9230c09087a49,0x240202a4ca110640,0x49249249201230c0,0x11980030800f4008,0x2490000150640883,0x212400000092220f,0x46c2332402443fe,0x201230a0b708cc90,0x4910f78120af4924,0x804054994220ca49,0x24924924804910ef,0x8004664824439e00,0xecc030074042900e,0xcc038491800037d1]:=by decide +kernel
theorem a3:Q 48 [0x1844000054190220,0xca482015283a1440,0x9612400000007a10,0x82017b81a0951c1,0x30806183b3000,0xc2240002a,0xc81106520900a94,0x1d0a2022e1240000,0x4a410f7a048482,0x92082095203a940,0x969249240000606,0x8254704dc120134e,0xe82661ca1e74100,0xa9c1d0a604b0ecc0,0x481af240a48,0x17f24060d16f7495,0x18b38ab8848ef8eb,0x92065c904d21d260,0x1cf2429c90480c23,0xdd0778015c924974,0x901930903724064b,0xa4c2407d0402f703,0x41238f04000c2018,0x60ecc00000048481,0x2120bd410493a940,0x82095203a9400969,0x2492400df84100bd,0xc0d048dbc1001af0,0x12080403c0d048a7,0xc102dc6183b30000,0x1a708208060d2,0x467c4482bd054875,0x4023e9208069d500,0x27a49d40351017a0,0x1a754402e00cb841,0xbdc0d048c7c100,0x1404308061807660,0x25044824241,0x410490492492492,0xa52752897a07a104,0x2f70341230f0400,0x5fc0430806183b30,0x600001e00b,0xb84104012a3005bc,0x5488201860ecc00,0x4922ce492080,0xc025524904840974,0x1bc2049249289249,0x24944922be01a146,0xa315704814f24120,0x96983610a3241209,0x839261241210e4c0,0x28e4924924c26864,0x924c27d6a313f10d]:=by decide +kernel
theorem a4:Q 64 [0x5180a480,0x340a2603fe00c7,0x800083901de00170,0x80a630c031310c0a,0x402886814602920,0xd028980a00c38,0x83901ce00ce88,0xa6310c0b84c4302,0x8144028a3310d028,0x405400028340a224,0x4b008dc00286440c,0x840015322064202a,0x6444c8140a20140a,0x30149000143a0505,0x3c050057c4a00a1d,0x28e406f8005ce80,0x7f0532701700c0b8,0x86050e8140a05048,0x4a36a98029e000,0x2029884018405318,0x61310c0100a29178,0x86e29edce85388b3,0x8a630c05da6e422f,0xb1851c6184c53131,0x4c4d322308486000,0x2182410c921884,0xfa30c1d2450c9839,0xc2878604c053251c,0x308f42487a0989c4,0x8bb0146029200a20,0x1414c0c0503d624b,0x72051c80035c405,0x3028298c4cc4302e,0x218c2080502f233e,0x4865322fa1f2294c,0x52990f9198bc89f8,0xb11fc8bcd0c33c89,0xca6284b90f90c521,0x8a53028405400028,0x340a2242803de001,0x43220642000a9910,0x3210153222640a05,0x100a00030800f400,0x10490000a8320441,0x90124000000b0a48,0xa1d0288912c02,0x17000a1910321000,0x54c8819080a99113,0x205028805c896160,0x30151cee041f04c8,0x5c92c36003473b85,0x4e2816f9188e7643,0xa1823da644bcb0c0,0x79d040fa0415e10,0x353222642081a991,0x13210753222641a1,0xd1012c0258580005,0xc0d007fe08300308,0x6183b3000000000,0x303412a3800a07,0xa87dd00001706409,0x8324824120134e0e,0x82661c8766000000]:=by decide +kernel
theorem a5:Q 80 [0x1,0xb8968978964af86,0x3ce8a9e8108784,0xd4c889908206a64,0x44c841d4c8899068,0x74404b0001844800,0x54190220ca41201,0x5283a1440a1c0490,0x24f0813b93,0x284100c1a4a8c448,0x43d05487541ca952,0x8069d5002fa49d4,0x351023a01a75440,0x4fb9d06646183394,0x4c88991132198132,0x114384194c841065,0x721900502a029,0x200028340a2244b0,0x9fc00286440c840,0x15322064202a644,0x4c8140a20140a30a,0x524002506814416,0x6c41e00db8000839,0x1fe00ce880a6301,0x70988600a2014519,0x8869200028340a22,0x44b009dc00286440,0xc840015322064202,0xa6444c8140a20149,0x141a051122580,0x4de0014322064200,0xa99103210153222,0x640a05100a480812,0x1201133a08209241,0x202a4910c2443405,0x4994224ca4901412,0x1283762070067c,0x405301ee00ce8,0x80a630170988600a,0x2014525f10d24024,0x904ba4830ae095c1,0x328049279220047e,0x4bb0124c24128864,0x81494cc1094c924c,0x24908121201123a0,0x8049209241221a02,0xa4ca112652481278,0x4091d0417a0d2546,0x221ea1ea0a90ea83,0x94905ea75404b493,0xabd517abd4ea8bd2,0x3f010a9248c3005e,0xa492490080a93284,0x4190924924924086,0x102192105e83710c,0x443d410f5521d507,0x2824bd4ea809692f,0x52aa2553abd512a0,0x5080a48000a0d028,0x8912c0197000a191,0x32100054c881908,0xa99113205028805]:=by decide +kernel
theorem a6:Q 96 [0x90a920525516,0xab69215255319878,0x84a6cc5c90a92a8a,0x9920980d253649ac,0x5a497f93017792a9,0x2a9249309a493593,0x6925ae4c0a8412a2,0xd40954448f69507b,0x41406a48d62d4940,0x2b4aa55251529956,0xa2cf502aa9878242,0xa4824162d2442152,0x4120980d26124125,0xee4c060e4924924c,0x26924912d27d2642,0x428a2042ac30a44,0x19088829809148c,0x454c06c2d0317ba1,0x1938040582008462,0x3423d2d5342ff012,0x5697bc0124924954,0x92a85a97a8448249,0x24925ea494000c00,0x40202b0a00a20c84,0x152020000209c00c,0x8c5dfb1ba2c2b186,0x19446a42b08202b9,0x10ac0ae015fae351,0x202b468400ac006b,0x80a4802d000a224,0x4b00b9c064010322,0x96f8403205422642,0x99111538140a20a,0x508016814014448,0x960167800081914a,0xfc201902a1132104,0xc888a7c0a0510505,0xae102cf410b505e8,0x887a820a0e7d2974,0x90b57a94455e925e,0xa8bd5eab54b592c7,0xe592995ffbc8a531,0x4a6cb3a317929715,0x9159f4adc5645645,0xf456451500ad5005,0xea4922b701015211,0x228f012492492499,0x11a6447132236508,0xd08d08d44cb3a349,0x948abd2494451ea2,0x89915c6a2f524ca6,0x4549247b4ca054e1,0x29f5e888216a087,0xaa0e7d29743d4105,0x1147a485a928a215,0x44bd42a4ad000006,0x100140f520001506,0x408832804100a941,0xd0a21c8092000000]:=by decide +kernel
theorem a7:Q 112 [0x181a01a7,0x8186000004849a3c,0x921266e4da4ba060,0x8c3000002441b51,0x4465ead4e83b0076,0x4d041008c010083,0x22d5451456a75014,0x9000005112258067,0xe00020642000a840,0xc84430991110c0a2,0x8028a20a05080005,0x5112258065e000,0x20642000a840c844,0x30991110c0a28028,0xa20a0cdc2065e820,0x812a3110f504141c,0xa482f5280c9d2f52,0xf545eaf7d4bdf54f,0x500a1802f5248040,0x548440a602492492,0x4924cedce8b3230c,0x3289909908c9c208,0x44531132198a2413,0x2194c8063e01ec32,0xc80430810c908218,0x443d410f50410497,0xa9031f5e8a944ca5,0xea88553d0430810c,0x92188820821ea819,0x43d4105014d24125,0x132a2890a90a9054,0x20a92a84a8b50255,0x1123da54728280d4,0xaa46b16a4a015a55,0x2a928a94cab5173a,0x89b010a924518600,0x9549249240542d09,0x883212492492480,0xa30149005a00144c,0x5015000101a4a6c,0x184053195184d48,0x25a05100a301490,0x5a00144c0501500,0x101a13605a3080a,0x630c289a900512d0,0x2898a7b1ba14e22c,0xe298c05c3698d08f,0x6c63071861314c4d,0xba64408cd02300,0x520914934884d,0x23037024524c06e1,0x4e1813014c9470c2,0x3d04c2933122e276]:=by decide +kernel
theorem a8:Q 128 [0x3afc01c01041,0x4c1053c0006441b4,0x3513aa2b41c0104,0x1040c048b55144ea,0x8addce18a630c30c,0x53186298c0820118,0x2417593d76416d,0x405240001a051122,0x58074e000c881908,0x99113292155499,0x1401440288281420,0x68144489601cb,0x8000819080099113,0x2921554991401440,0x2882825858968000,0x3a05100f400040c8,0x4004c8899493b4a4,0xcd203a20144741cf,0x840e5d0410349518,0x887a82a428394904,0x9d511c7a5ea77d4b,0xdf527545ea8ea012,0x30c017a9248242a4,0x220c8092470e9249,0x2492651479062459,0x48a8542a26526523,0x8f4925132a265451,0x2387492652492030,0x3770303536361b00,0x8800dbc090937f92,0x424d6480c935fdb6,0xc6efb6db1b388200,0xdc820018e9edb6db,0x6c8e36741ed84106,0xb20e9880078dbf0c,0xd3186367181cd306,0xe18604118c601798,0xb79c9e86e4f,0x627e9afd0183d840,0xf6bd0874d0245110,0xf5025fb13410501a,0x91ed025a4ea8856a,0x94a9499a5267d514,0x42a80d7c207b410e,0x9a04aa221ea08280,0xd49025a4ea80d492,0x5198bd499f54657a,0xe800604603000002,0x446aea288cfd5a9d]:=by decide +kernel
theorem a9:Q 144 [0x2a1a2913ef448,0x60c5434543ba84f4,0xa86a2652e6867ce9,0x24a26523df492513,0x2a28924ca492d847,0x824920912d240240,0x96908932824924a2,0x490149005a001444,0x8f602a014c0101a9,0x16842215a145412,0x6450051050288050,0x85005a0014448f60,0x2a0002035202d084,0x42b428a824c8a00a,0x20a05110095ba009,0x249042d405422012,0x47ae92492492510a,0xd144d46265115a45,0x8d08d446a468ae3,0x5d215a4928995144,0x2a890ad23523d749,0x24b1b86346186009,0x8c63461802300400,0x502414f3e4905b4,0x5751d803b0268208,0x20d04600e0019106,0xd451456a74634618,0x60098c6346180230,0x400390241759241,0x6d15dc6e06e181b8,0x26318d186008c01,0x298120bac920b,0x68aee370c68c30c0,0xe346181a08c01000,0x29bcc09150dc922b,0x6fae83b03b026820,0x8c01c010645aa8a2,0x8ad4e8030c08c010,0x4020000488f1d447,0x4ea2b500f2387386,0xc8e184106b207441,0x68181a060533bf18,0x64513af00002424e,0xde424e7e426d2406,0x6c08c0104100002,0x441b511cba8ad403]:=by decide +kernel
theorem a10:Q 160 [0x492189,0x924af0912d04124,0x924ca11049909329,0x50d2492494e908e2,0x4924924fa5124ca4,0x9209249449948dc4,0xb48fc30c05d12258,0x492e10422642080b,0x4a4c9a104c88a860,0xd020144372372c30,0xc00b34cb61322b8c,0x6d0847013644bcb,0xd80bb01669912f6,0x4b0c361538a64370,0x881b4211c04c8979,0x61800f0a9e8912c2,0x42f082113210405a,0x5264d08264447de0,0xd0201443523d2c09,0x904921d00920924,0xa861247f09328449,0x94925912f644bc30,0xc00b34db60264271,0x80da108e026c897b,0x225e5b001ec24de6,0x9b6c04c83e301b08,0xe110efb00c0c539b,0x225ec8dcb0c00b34,0xdb60229905c60368,0x4427e026001380a1,0x3c0186030370842,0x3b800008de0008ce,0x89791b896b0c3017,0x408ffc206a113210,0x40565264d0826445,0x43068100a21a8bf9,0x22ba42244b410404,0x4994924920a25c84,0x920972804913d11d,0xfd42d0dd0bd213a,0x41f482e81ea30624,0x747fe924a2e5249,0x7aca44b15a4900d4,0x5433f73e74034a2f,0x5401a59286248ffd,0x2482405484499012,0x49248f7d24924b65,0x829248fdd209249,0x41265265025a492]:=by decide +kernel
theorem a11:Q 176 [0xd81d206d0fe4,0xb5d04153fda40da5,0xfc96ba3000802441,0xb50b51456a754dc1,0xd94bf6d206d0de4b,0x5d52707038104104,0x1a08c0022441b485,0xea28ad4e83b030e9,0x3684f25ae820e04,0x151fdb481b41f92d,0x741d828bed206d05,0xe4b5d50f00804100,0x48836901d4515a9d,0x5070d80927fc0950,0xbd48369249255209,0x7a8409249ee92d52,0x49277ec083b0208d,0x8104106441b495ea,0x28ad4ee37038d186,0x181c68c300460410,0xd00a6048a86e491,0x5b7d7539f2201070,0x2083410700089126,0xfa3ff51456a77225,0xec89786c05db0d14,0xc97e2103684253e0,0x26c30bb60064b750,0x93809a010e21c293,0x5f2d933e6898e92f,0xd24b7892492495e9,0x2092f524927d2494]:=by decide +kernel
theorem a12:Q 192 [0x181,0xa01181a00380001a,0x48b5514511ad3a0,0x181a10630c0dc00,0x242569e490935c8,0x4bb8dc0e34618604,0x1e46180230040000,0x9150dc922b684fba,0xc08c0100000488,0x36a28967d5a9d028,0x405400000a2244b0,0x167c00040c841015,0x8190826444c8140,0x805105000181b08c,0x303400001212b2f2,0x484da480e4587d80,0x20e0410410682302,0x2244b1e925d451,0x5a9d00ac3800820c,0xd523e496bab0fb00,0x7600820834118004,0x48836921d4515a9d,0x7600ec082300400,0x1916a91fd456a89,0xd44131e441a8ec88,0x28e451924dac926b,0x73b81070236d15ff,0x545f92d741d86903,0x68af25aea0d8092b,0xbc0950bd49249249,0x24aa412150812495,0xbd24924b6ca1f811,0xa283ab3a27c96bbb,0x29f9a14be151f517,0xcabe155c14ef06a2,0x30075e2454f5474c,0x74479242ffb423dd]:=by decide +kernel
theorem a13:Q 208 [0x23b0268041d81341,0x402300448b55145,0x15a9d441c082d304,0x1008c01122d54514,0x56a751c01041c000,0x41916aa28a2b53a0,0xec0ec09a08230040,0x916aa28ad513a0ed,0xb604d041041008c0,0x100c8b5514515a9d,0x402054283017a924,0x202a4220c809249,0x259144d451451c88,0x3ca20a0f04709216,0x792491376863ba9,0x58546a13da8542a1,0x11affc28f6955834,0xa35a9ef54aaa9248,0x367b0da492d4f7aa,0x4924113463463465,0xd708af78c68c3045,0x782738000122abe,0xf248ada17eea28af,0x7e08838228a26a20,0x820a20a20a32490a,0xe7c9226ed0b77515,0xe744144144144104,0x1041041041041041,0x410643dae3c921e,0xed0af7765dfc1118,0x6d975d1c308205bf,0x9041687416b9eb8e,0xb5416ae0d6fcc6b,0x6ea82cf67b5594df,0x3d86e0dc160b31e0,0xc17aacd9c1b20bc1,0xe0f644d451451c88,0x3ca208c11c24856b,0xe49244dda14eea01,0x43005ea492480405,0x484419012492492c,0xa189251a492490a9,0x264048e1d23df492]:=by decide +kernel
theorem a14:Q 224 [0x11d803b02,0x6820820834118020,0x19106d34ba8a2b53,0xa15082a820812a88,0x87a821cfaa18d241,0x2501a9242a8a9492,0xaa2f69db0208c08c,0x40d1e197d4105a1,0xd0a308347a08204a,0x8c443d5830a90d81,0xcfa9209289a1d249,0x7bec7ba4a2f54a49,0xa9215242a485495,0x4c6cde2120b859fc,0x90585490585490d8,0x6771152612412a0e,0x4c8595c9249249a5,0x52492552612a3260,0x542a820812a88836,0x8f68161541b0cbe9,0x20928856924a9575,0x492aa2647502aab3,0x785490a920904884,0x3615241615243614,0x622a4c248253fc99,0xb33924924934aba,0x92492a9309f49814,0x6154197d04102546,0x106c7a8163d5e86d,0x24124993d249334a,0x4bd4bd52a2cae886,0xd135189115a45229,0x150368368d15b8d0,0xad06d06d327a88d5,0x4a8bd51215a4927b,0xa492414610647410,0x417a27b10f50548f,0x44f524125131ffac,0x6e924b5f75492aa6,0xdb637020000e1861,0x317861f50416874,0x28c2a8317a08204a,0x8c20d8f5520b1ea0,0x58f50a1b0aa48249,0x313a492669490a90,0xaa5028400000a224,0x4b0187c4a00b280c,0x8a10010819082113,0x2008051050a30830,0xfa08204a8c443d52,0x854ca141c8a92092,0x8185d24945ecb1ee,0x928bd5294cedce83,0x3230c30899642659,0x1984c2e054054226,0x444c88a24104c800,0x89a8828b4d1441,0x4414410410413410,0x4104104104104190,0xf6c1f2487bb443dd]:=by decide +kernel
theorem a15:Q 240 [0x180206040,0x2000048836a28ad4,0x34dfe8ec09a0107,0x604d041008c01122,0xda8a28ad4ee370c,0x68c30c0e34618600,0x80400009150dc8ad,0xb27aee370c68170c,0x3020f230c0504600,0x8000122adef248ad,0xa32ee8030030c000,0x9106d451377ab5,0x3a15082a4842d549,0x4aa63415410501a,0x9209280d49251529,0x28caf54c6e18d186,0x1863463461802300,0x401400245437248a,0xdbeba8e346346342,0x2dce30c304460a3e,0x1a00377122adbf2,0x48ada2fee8008c01,0x9106d4515a806,0x9b3d1d8134020ec0,0x820118022441b4da,0xea28ad4e851841b3,0xd024206aa4a8da68,0x7a820a0e52412507,0x2924a2f52517aa2b,0x8dc31a30c3005b1c,0x6346180230040005,0x2455afe4915b45d,0xdd18d18d18d08b5b,0x8c30c111828b8001,0x4c09156af92456d1,0x6f75119135145145,0x11913414543c6186,0x9216a79249137689,0xbbb8dc0e34618604,0x1346180230040000,0x9150dc922b6897bb,0xb6db6008381b8618,0x80361a7d4105a1d]:=by decide +kernel
theorem a16:Q 256 [0x6db6d80070c30c0,0x401b0f4ea082d0ea,0xa921040954440b4,0x7b40b0aa05855321,0xe7c4552412510ad2,0x4932aa485510aa05,0x42a820812a888168,0xf6950585502c2a99,0xc5e22a920928856,0x9249955242a88550,0x2a15242a48241209,0x585490585490585,0x490d85188a930920,0x95772642f2e49249,0x24d2a92492293091,0x498856886d135189,0x115a4522915036a0,0x6d06d1a2b71a0da1,0x5a15a0da0da62751,0x1a85510aa242b492,0x56f4924b644d4514,0x41451451471a8e34,0x23005145141a30a,0x3242f1f0b3fc9226,0xed1e7776db6c6e00,0x8c36186d840f0e19,0xdd4105a1d0a85552,0x42a485490a921525,0x531c2d4e15241615,0x24c61464c3193092,0x956711c06924924,0x9309a4924954984f,0xa4cd913494514510,0x88c157c945145068,0x385d7e485dfe174f,0x9244dda3beea26a2,0xbce8ca8af3a28bed,0x68b73c28b5ba28f,0x28341c2eee8a2834,0x1c2aae8341c277e9,0xb34f91dbdd9e490c,0x5ed1d7776c6edb60,0xabe30cebf861b610,0x3ab8747904168749,0xa9205242a485495,0x4c6cde482e174f24,0x161524161524c61d,0x1c984904aa788e03,0x4924924984d24924,0xaa4c25cfc980b55c,0x3c16aa4c16ab6ffc,0xd56af3186dcdc16b,0x5eb4eaacbaa3b97a,0xae4e0b0598cedcc6,0xbd4dfcd1cc60b71,0xf05e371a8e346346,0x346351457bc63461,0x8223053700002455,0xc5e4915b46fdd18d,0x18d18d4515e718d1,0x86088c14bc000091,0x570f92456d1af746,0x3463463514579c63,0x4618223052700002,0x455c1e4915b469dd]:=by decide +kernel
theorem a17:Q 272 [0xec01d81341,0x410682300400645,0xaa8a28ad4ee370c6,0x8c30c31a30c68c30,0x40200001b22bac8,0xadb27aee04d44032,0xa20a391c88451272,0x28c926d64935b9d0,0x28405400000a2242,0x80f4e00140819080,0x2a1032104c88990,0x28100a20b8dc1134,0xb86181079186068,0x20e008000122af7f,0x248ada42eea24e07,0x20b4c1c083b020b,0xef6041722d545145,0x6a75104c68e451c6,0x34512723249b5924,0xd6e75104c68a2098,0xd1c8a24e451924da,0xc926b73a8e07020b,0x4f038105f7b020b9,0x16aa28a2b53a8e44,0x1318041070268201,0xd802245aa8a28ad4,0xea38d451042209a8,0xa20a391c8a3249b5,0x924d6e751c6a2882,0x1104d441051051c8,0xa28c926d64935b9d,0xd913514510514514,0x51c6a38d008c0145,0x145141a30a3242f6,0xf0eb2489bb47ddd0,0xa8555242a481490a,0x921525531920b0a9,0x20b0a920b0a92630,0xa32618c454984904,0xabf88e0349249249,0x84b249248a4c2452,0x66db6d8dd8000118,0x618081e7c3d7a820,0xb43b8dc31a30c302,0x9a30c0118020000,0x48a86e4915b47bdd]:=by decide +kernel
theorem a18:Q 288 [0x18dc30c3020b4c63,0x4618023004000091,0x50dc922b6923ba8e,0xc09a0107604d0082,0x118022441b51451,0x5a9dd9134228a28e,0x4515ef451008c011,0x243ac92489bb48fd,0xd47220b4c0208201,0x7004489f5d45145,0x6a771b8634618618,0xd186346180201000,0x24543722b6c9eba,0x8ec09a0107604d04,0x11802010245aa8a2,0xb544ec3b020b0083,0xb025304100804602,0x45aa8a275456e04d,0x45104c68e4723910,0x89391924dac926b7,0x3a05080a48a00b40,0x28882a02a000203,0x52002110ad0a824c,0x8a00820144028405,0x400028028880a037,0x7800081908002a10,0x32104c8888605020,0x144141d803b02682,0x80460080645aa8a,0x28ad4ea25e46e25a,0xc30c4b02d3a244b0,0x9b5c20844c8410a5,0x264d082113200805,0x1040284054280003,0x40a221e81e800081,0x94800844f9e92552,0x6450040288201420,0x2816548960367,0x80008190800840c8,0x41089900402882e0,0x4d44032a20a391c1,0x127228c926d64935,0xb9dc6e18d1861810,0x79186008c0100002,0x455f1e4915b48ddd]:=by decide +kernel
theorem a19:Q 304 [0x2840540002802888,0xa03d78940165020,0x64508002a1032104,0xc8899028100a20a8,0x2a4aa1040954440b,0x47b4a82c2a816154,0xc88071154aa41251,0xad24932aa485510,0xaa0542a82a4aa104,0x954447b47b40b0a,0xa31851a552092885,0x6924a9575492aa25,0x1a80b55fbc16b354,0x16afcd53186d505a,0xccf67b55958f64f7,0x1e0b0598cf1c17a,0xacd93576417f305e,0xdb6db1b81000070c,0x361808201c3ffa82,0xb43a80a48000a00,0xa2244b01ffc4a00b,0x280c8a1000542064,0x2099113205020144,0x171b86346186041e,0x46180a08c0100002,0x455fde4915b49fdd,0xc6e02e186041698c,0x301411802000048a,0xbf7c922b693bbb8d,0xc05c30c082d31860,0x282300400009157e,0x792456d26f771b86,0x186041698c68c300,0x46008000122a1b92,0x456d2677702f0c30,0xc01058c314c6c080,0x4600b000120bac8c,0xbb20b6e370370c30,0x4c631a30c011802,0x482eb2482da2,0xba05080001a28165,0x4896037f80008190,0x8009910321015089,0x9005100a20b8dc30,0xc0dc01318c68c300,0x4600806800b02417,0x592416d15d088289,0x391451c8a2bdf91c,0x8305f7b020b921d6,0x49244dda4aee8c68,0xc68c68c68457bc63,0x4618223058700002,0x455f7e4915b493dd]:=by decide +kernel
theorem a20:R 320 1 (p [0x2a1541525,0x508204aa22058552,0xa0b0aa0585532146,0xa3222a954824a215,0xa492655490aa2154])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d3 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=l3 B p10u2d2 p10u2d3 321 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d2 i n:=d7 Cp10u2d3.safe ok
theorem a0:Q 0 [0x128025040,0x2019456030281654,0x98128248c7820194,0xa0ca05065028220,0xe080650e9212e050,0x650282017400c194,0x3cc1943cc1941741,0x9419419419652670,0x28ae8b2b15e6292f,0xd278b28b2f2c575e,0x62cae5518c3ca2ca,0x2cb05198ab87fca2,0xca14f2c1495e579c,0xaf3963cc93e59659,0x2923cac8fc58ee09,0xed827b1c284c8dc1,0xc3001e743cd4c2e2,0x91e7181b9d1310c,0x16c606e744c43129,0x245e25c2836501e7,0x45744966218b3318,0x3b80626318343a20,0x98a44e284c87c85,0xf120f94594062bb2,0xcac5989cc3be5165,0x18aecb0519e21ce,0x731650184dd39c16,0x678e32bb880f198b,0xe501caecb251d82,0x70281ff03ee481e,0xf241209018349518,0x85b098399328149a,0x651d874574992c1c,0x8b632479c1cc9f71,0x271073269c4061d3,0x9ba4cc60e4e62be4,0x96c90480cb6e96e0,0x992492e92032612,0x7324064ba4c24e63,0xbe3ae39e38e37e36,0xf88d78d38cfe2031,0x977463c61fd82fe7,0x30efc4e788bb9cdd,0xc61cc5bf10df0b73,0x9e20309f7421e1cc,0x19f1c7177101e331,0x3fc4078bb8cc403,0xf919b33919f24329,0x8b39cf914a6294d7,0x739198b39b18b39b,0x18a03843e4662f22,0xbe2f2280f91984c3,0x5c5098abb1486290,0xc5141cc007304906,0x502e23b040388741,0x157100c412710650,0x2e23b04034874180,0x265bc71241348749,0x80260820ba310603,0x88328c716182ecae,0x8c71618325831c58,0x60d20ba0c0712d8a,0x78a396c4fc4dc52d,0x89789396c47cb622,0xe5b01887ba20e1fe,0xa16c52d9cc3dc3bc,0xb65b0e72d96c37cb,0x65b2d80cb6e96e16,0xc35cb7296c52d867,0xca3b2dba1374b70e,0x70b618e2d8cb78e2,0x5b2d96c065b74b70,0xb60be5b2d96dd2d8,0xcb70b606e5b0196,0xdd2dc2d803894012,0x820100ca05942fc1,0x940a0ca200730490,0xb70403281651d832,0x814180524b605141,0x943a4c0282019410,0xaf05d00306009832,0x82e8301941965018,0x2ecae832580cb28e,0xf04f6170b8278265,0xbc3009e74053a985,0xc2ec1305b09f1804,0xf3a265d96f1c1312,0xe14439c05b1804e5,0x1d899778b0c60ee5,0xd899760261d1004c,0x1cc0a41ccb609048,0xc3a484b884ca053,0x9847807324b610e4,0x82550e93004c9940,0xa731d925b2412ae2,0x30e809d28b2412e,0x80193004c994b60f,0xe4aa4ba4c24e64ca,0x4ca731d809bae94c,0x1dca65319b308653,0x6f3994c5298a530,0x9c098cc8613998a1,0x30671426284c2702,0x7631604ec6280e04,0xc17c5098a035db0c,0x5218a73018a03173,0xcf6cf3cf3c283862,0x18c73a1e6a6d8ec7,0xa09c4618e744c43,0xc13c2825b188631c,0xe898863194779dc5,0xd1259b1c5860e328,0x741c419b11887717,0x44c60c4860ae4331,0x90c13cc608eccc48,0x6f321e24374c6436,0x1e308763c4e607f8,0x90f121aee10ec788,0x1b84c878aeddc662,0xc3c5d98e38bb88ef,0x1c5d140bc5098a04,0xf88b280f8b251405,0xe5142628ee539807,0xcb3f705b1ca2ca2e,0x200e7382d8e516c7,0x280c278cc5872e32,0xe20394072501ca3b]:=by decide +kernel
theorem a1:Q 16 [0x1537f5416a,0x9bbe2a82cd6adb8a,0xa6336f5632d56de3,0x6ab7bc4e78c55178,0xb2d966b56dc4d5f1,0x8cb347c6dc5b78e3,0x8cc69789af1b7132,0xfc616d969b2daa9b,0x14b69b6596d365b3,0x5a6ed2da6c466cea,0x16c52daacb6d96cb,0x6cb2d96d965bb4b6,0xcb1196c470b6eb2d,0x9ad53596ed16d2dc,0xa5b0988e4b0b6eb1,0x5565b5552d9acb76,0x88cb62385b7596ed,0x2db2c465b11c2dba,0xc466b2dda5b31f2d,0xcc13d85c2e09e099,0x6f009eb4606bea61,0x70bb04c16cd5c5b9,0x763099765bc704c0,0x4d535eb45b404e51,0xde82c05b013d6816,0x5132ec5bb8632ec4,0xcbb1884cd62d0131,0x318535594ca73b66,0x2eca6ab34f298a53,0x14a6538534590d76,0xab15d668e294c529,0xbae14d5629ae0aab,0x1dd6f94e1aeb14d6,0xbb458abb15d7c315,0x7629ac514cfc5098,0xa66f88b28b6ca2ca,0x3b1604c51dca7332,0xf945945960b631d9,0x93e263f28b6ca3b0,0x9cb02662f2e32e2c,0x3966261f28ee5b65,0x968145c052400050,0x68144c13028940ff,0x8940a0594061d15d,0x1258391467b1c131,0x28307128140b280c,0x3a2ba24b014c5998,0x2d8005ce880a6301,0x700c4c4302814402,0x84c52cf2af165165,0x18aecb2b1604c26,0x5ff297b977ca2ca0,0x315d960a5ce7314f,0x94594061374e7050,0x7795e72ba1301cb0,0x260af280e5765928,0x17e098149c40a250,0x28165018345740b2,0xcac4160145c05240,0x5068144c05007d,0xc00287441c814700,0xb9d1014c602e018,0x988605028805c13d,0x85098386003ce879,0xa9b04f6385098ec1,0x238e30373a262182,0xd8c0dce84dd12998,0x862524e625c28365,0x1e745744966218b,0x33183b8062631834,0x3a200981452df029,0x388144a0502ca030,0x68ae81652d710580,0x514b3c0b85099254,0xe05128140b280c1a,0x2ba059497c4166c4,0x3e00df80050e880a,0x604bc002e7440531,0x80b80626218140a2,0x1452c714afc5945,0x94062bb295b8b026,0x13217947bc6de516,0x5018aecb05167398,0x93ca2ca0309ba738,0x2837caf395d0980e,0x581304f94072bb2c,0x9409c92af24124a9,0xc916504907125d06,0x93d4049c41271065,0x24e7894f82483892,0xe830939825b0652d,0x94b82483896dd2dc,0x24e60820ba0e20c0,0x71065071c4a3c176,0x5741c7161832580e,0x38b0c1c4174180e2,0x514a1c0b8260512,0x8140b28ec1a2ba05,0x949fc41601460292,0x2ca00141a0513020,0xf006bc00287441c9,0x223e00173a20298c,0x5c031310c0a0510,0xa25004a0802ca0c,0xa050651009412469,0xc100ca0506502830,0xa096c100ca05065,0xe9300a080650f30,0x5d0030607983282e,0x83019419650182ec,0xae832580cb28ec0a,0x28ec0b8260527102,0x8165018345740b29,0x3b882c028c052401,0x65028340a2602803,0x3e00143a20298117,0xb9d1014c62181,0x700c4c43028a0302,0x88051405c0a29378,0x1704c0a4e2051281,0x40b2cac0a3014900,0x1651d8144166028,0x32e00143a202981,0xf000b9d1014c602,0xe218988605028805]:=by decide +kernel
theorem a2:Q 32 [0x561015aa41a,0xbd08213a087a9906,0xa02bf507d04132b9,0x485680ad2f50aa94,0x2a650a90a92f7d93,0x1d64c505e4c4d788,0xc5bd8a1316f788a,0xa8bd394595262c09,0x8a3b54e681ea8b28,0xb2c1516ab2d516c7,0x284dd21c1516ae32,0xe38cc5572cae8ee5,0x83b9476ea029200a,0xd00048960203814,0x3200010143200150,0x1532110c2640a2c9,0x2eb24929f3cb6cae,0x8142005068005091,0x2c03f70286400020,0x2864002a02a64221,0x84c8145925d64925,0x3df96d95dc69a33c,0x6a2ce34538dc6e18,0xd186186346346182,0x2308403402982989,0x2417592416d15d07,0xfe103f7409a18350,0x410f55239410490a,0xc12d04ca54af52f5,0x2f533ec9886e4931,0x3d7c6dc5d4024510,0x17a92480a8320202,0xa0124924949aeb24,0x9216cf3cb7696dd0,0x28405400a0d00042,0x9029028345718002,0x40547de004152284,0x28a05028ba302814,0x5198124bac92492d,0xb2ba08610219210c,0xd410f5043d41041,0x24096bd4a9174697,0xa2a548a92f64c759,0x31b64c4eff17453e,0x7142629efe22ca2c,0xa2cb2b1604c51dca,0x733d7945945960a3,0x3c4f3e51651d84e5,0x829e3cb89dfcb8b0,0xe5989dbca3b1dcb2,0x8ec772c1d82c5498,0x2c554d62db28b2a4,0xc580b09ded554ebd,0x5b45a3f945960aab,0x5596a9ac5b6509cb,0x555ab682f87284e,0x580b55ca6b96d94c,0xfd582a4c5058aa9a,0xc5b65165498b0161,0x3bdaaa9bbab68b47,0xf28b2c1556ab2d53,0x58b6ca13960aab56,0xd05f0e509cb016ab,0x94d72db299bab090,0x5920920b24554105,0x92a824820b26024e,0x2093882a92ae2db0,0x6d25504906134825,0xb0552d9d3826b255,0x4b60c24d3c1b41c,0x4104180e20daada0,0xe38d13832832e23b,0x64b01c715583883,0x68388300a2a4c0b8,0x260502aa6b168b68,0x940a0594e7c41601,0x4602922aa0516800,0x5130540540a39004,0x6929b028b461014,0xc0b95184d48140a0,0x5100a2a4c0b82605,0x271028155358b45b,0x40b29cb882c028c0,0x5240145a05940a26,0x280a81414c0101a,0x13605168c2029817,0x2a30a26a40a05028,0x82a4c5058a93058a,0xae6c5b6514162a4d,0x554dbd516516582c,0xed536754594d7e58,0x29c7aa0b95e72c05,0x9c3cb28b2d94772c]:=by decide +kernel
theorem a3:Q 48 [0x63,0x4d19e34338d14e34,0xb8d02e371b86345,0x38602e18d18d1860,0x88c21000e4092417,0x592416d15d0a8415,0x410412a0d4154104,0xaa4124aa4c7490be,0xa49554aa95f2621b,0x924c6dc5d9100922,0x2552490ac009249,0x249253c9aeb24920,0x8ed2dbb2265146a2,0x6a65165229148a35,0x1acb8d26524c7492,0x54a15a151a854ca1,0x5248549248ee949a,0xeb249204ed09ba6a,0x5f9ac9a96f49a29a,0x29ac9ba314d4af14,0xd159a529c5345645,0xa45f51bc5164d759,0x241dda3b75064921,0x83490821ca4ca643,0x2824fa0872994ca4,0x8247b42a652428a9,0x3326bac813467902,0x7684c061908860d4,0x1040a6932990ca09,0xe820994ca48247b,0x42a652428a93326b,0xac81345f9027684c,0x7b9c314c72a8cf0,0xe45c314f7386298e,0x45c30c324b8c314c,0x6451023180024905,0xd6421bb20b686428,0x5944306a082092e9,0x90ca1ea082653292,0x91ed1a99490a2a4,0xcc98eb2628af2636,0xe203091e104875e8,0x35041029a1eaa472,0x8214215ae5241247,0xf5eaf52f50bea5ec,0x9886e4c513e4c6dc,0x406804911180bd49,0x24bd499412f5242b,0x4124924a4d759242,0xda23c85bb4b60347,0xb4522535ea27b48a,0x45229247b49247f4,0x91ed519a4c8a9225,0xa57d4924994949ae,0xabb01c8bb7645dda,0x5080a800001ca02,0x8000a0002a410012,0x3ba410028a8df24b,0xac98bb24b6c82a33,0x8a131517f1165165,0x15d96562c0984d15,0xe539a27ca2ca2cb0,0x519e288e7309e213,0x74e702687f8e38ba,0xdbc71618ee595d96,0x4a3b963b8a7a1c53,0x18629e29e18a630c,0xa786298c85e30c1,0x360477310800213c,0x920bac920a0317a6,0x10dc207b41042f41,0x2a0d43d4104a8352,0x409697abd42b4924,0xaaf7d41f4cfb2621,0xb924c4d7880f140f]:=by decide +kernel
theorem a4:Q 64 [0x1330,0xa66162f4cc2ca854,0x2a14ca65259f4932,0x9529946a65249322,0xa491ed32a4d7509a,0x93c9204ed09bac4f,0xa61f58248d49949,0x9492491a97292492,0x481a8201090b6c2f,0xaea5b51f9242dda5,0xb7583d81d7fd72be,0xe6a5ef5e75df4bae,0x973d2e3a357296fd,0x2cfa4925afa569d7,0x2a944b4925efa924,0x8febd522db86d61d,0x45e490d5ed09f750,0x925080925af4932,0x93282482499491ed,0x247b526ba96d5fe4,0x9242dda5b745210a,0x55210a0d41042940,0xda569d0a0da5c682,0x912d1a994124921,0x5942aa59ada150ac,0x8cd2931d64924c6d,0xc5d4a148a49259f4,0x9249949949265244,0xb492412126bac85b,0x50f9242dda5b7704,0xf609e597c13c132d,0xe1860b1ea609e09e,0xc1305b587186132e,0xcb6aff8260e78260,0xb630148797613618,0xc32ec42dabb80981,0x4c409c09ab7ab3,0x84e16abeaaea9ea8,0xe7353f39a9ba97ca,0xc970261352739a8f,0xa8b9cc2673099ce0,0x4c667350f3984ce6,0x36184c2733459cd,0x3dce613019ce283a,0x7f9cc067339c398e,0xce70068524d20d24,0x206a090ad320d429,0x40d41320d4903524,0x2a65522a4910e4d7,0x590169df202f86f3,0x745209a41aa9081a,0x8242b4c8350a5041,0x320d49035242a653,0x22a4910e4d759016,0x9cf202f86f3771a6,0x8cf1a89ac8cf1a0d,0x15c78dc6e18d1861,0x8634634618223084,0x92417592416d,0x15dc6e41e341aa8c,0xf0369c31b8dc31a0,0xd570c30c68c31a32,0xf04184d82980249,0x15d6456d9086ea01,0x211c29b012492650,0x6524812d26520926,0x52492936b93de4c9,0xbf26e1e7454ef141,0x62a73e22ca2db28b,0x2a4c580b15b72aad,0xb945945960a8bc59,0x6cb16d9537e58cb4,0xd7c6d1de32e38aad,0xb72cb6cb2d94772c,0x405240000141a912,0xc0540000a0d1533d,0x200202a642428a00,0x140a2a5fc92eb249,0x2db2bb2014214000,0x500506a44b015000,0x283459da4004054,0xc84851400281454b,0x7925d64925b65764]:=by decide +kernel
theorem a5:Q 80 [0x19dc,0x202b4105483456cd,0xe8242b41520d15b8,0xd0490ad949254a15,0xa492f5333c8cb0dc,0x9232cd7205bba056,0x1015aa41a8208242,0xb4c83456e3405682,0x9942b42a4856921,0x552854ca15242a52,0x6bac9248cb35857b,0xa05080a80141a000,0x912c066702864000,0x202a64202a02a642,0x99028140a249759,0x249597e5b657432b,0x840f682082541beb,0x8d0f50412a0df5c6,0x920bdf52492abd49,0x95eaa64c4372498d,0xb880e402b080ad52,0xd410410f5320df5,0xc687a8209942b42a,0x412f50aa942a652f,0x50a92f64c7592493,0x1b7101a66135330b,0x2c8f0a85428d4ca4,0xca4c9e924a94ca15,0x329249915248f699,0x526ba84d5be49027,0x684ddc99d09a1330,0xa8542a1056c21da1,0x61f088c02224936b,0x959e4935b9d85330,0xc29985430c28d861,0x5a1857dc42360888,0xe4936b965e4935b9,0xdc69a33c68369d1e,0x340b8dc6e44dc68c,0x30170458bc634618,0x223084000a604920,0xbac920b68ae86428,0x4d410410419417bd,0x412490410a924bd,0x4ca935d4270b9240,0x9da137614cc28a67,0x426a85430a661853,0x30a299d09b0a50a8,0x543918579c223008,0x8924dae55f924d6e,0x75330a6613542a14,0xcc28d4ca4ca4bbe9,0x24a94ca153292499,0x15248f699526ba84,0xd55e49027684dd64,0x7012050092498fd2,0xa5242a4ca0904924,0xc6e923da935d4b6a,0x9f249216ed2dbb0a,0x661c99d09b0a6615,0xa861d8420ada15d,0x7088c02224936b95,0x1e4935b9d85330c2,0x99d09b0a66150c29,0x9861d8430ada15cf,0x10c20dc026d1023b,0x9c926d729fc926b7,0x3b0a661c99d09a13,0x30a85430e4ce10c2,0xb68571c42360888e,0x4936b94de4935b9d]:=by decide +kernel
theorem a6:Q 96 [0x450ad1,0x4537fe44d451a8a4,0x5228a15a28a37226,0xa29229148e4516b7,0x4511822049243ac9,0x2489bb44bdd42b45,0x37ba26a6ef452291,0x46a158adabd215a4,0x2b49242a350a9954,0xd2924924949aeb24,0x9232ed127751010a,0x91402a52490ad049,0x24924dce92664875,0x9249242dda5b7514,0x2b47237226a28568,0xa45228e46e4515b2,0x26a288c114449243,0xac92489bb447dd45,0xad14536fe44d48a,0x45228ec8a2b644d4,0x511842020d372490,0xeb249226ed117750,0x81402f524804054,0x80a97202492526ba,0xc92485bb4b6032db,0x6ba28568e44bc89a,0x9148a451d91056c8,0xb53a288c21004724,0x90eb249226ed10f7,0x516cf451a8f29115,0xa45229149242b46a,0xf5728d3524924929,0x196d8f249232ed0f,0x774d6bf3696b76af,0xa4da4df5a9e937de,0x69158acdf567e9a5,0x5f7df646db4fc923,0x6ed0ef750ad146a3,0xca44569148a45328,0xd15b8d528569248d,0x46a15328d3524924,0x92935d6492465da1,0xceea2d2e8a351352,0x22b48a45228d468a,0xdc68568569248568,0xd5eae51a6a492492,0x5232c37249232ed0,0xdf75229649329329,0x24924b94924120ca,0x2485a3e1d649242,0xdda5b7500924405e,0xa49242b012e40492,0x492526bac92485bb,0x4b619f2248a45249,0x2e524924b90a4875,0x85a1e49242dda5b7,0x494020a948042b41,0x5210490488680a93,0x3f80994a40759249,0x135c80ba68ccd64,0xd59d268a68a6b2ca,0xcc5359bc534564d1,0x58a68ac8b48ac8a2,0xc9aeb24893b42fdd]:=by decide +kernel
theorem a7:Q 112 [0xc69af9f8d44,0x578d14e347b8dc69,0xaf8f8634606d2323,0x8d186088c173c034,0x85e249150dc922,0xb68cfba146107bf4,0x900d550f50412a3,0x9490492a9edd2492,0xabd492abd9310dc9,0x2636e203c5ebf1a6,0xbd3e340af1a29c68,0xa71b8d35e7f0c68c,0x30355473538c3044,0x60b8e00053024915,0xdc922b68cbba8bc,0xba29115aa513456f,0x1e9148a451b4a492,0x42b4925bf54a3552,0x8d4aa7874924a465,0x86e492465da2fee8,0x5420aa08209506a1,0xea039f524124aa77,0xf492152aa9492aa9,0x9310dc92636e22ef,0x8bbbee71bb9c33b7,0x8c30c856b914ae52,0xe47a873e84104000,0x487376739ba3c92,0x1ced39baabafaa1b,0x5aaeaf8aa0b5715,0x4c6e9eac6586d56d,0xe353ea86f10d9cdd,0x1f165b2d5c56df18,0xcb73fc71c71c756d,0xeb8e38b6f198b9be,0x31338d4ce1861832,0x9902a640a9909909,0xcbc0a83228410400,0x482b8f8bac920b,0x68aeee72e71a3397,0x8c30c8d65c6b94b9,0x2a028a80ad7239a,0x572295c841040000,0x487372739b8bc921,0xced39ba2cac5098a,0xe3f88b28b28b2cac,0x5813147729cdc5e5,0xfd8b280c3628a330,0xde2d1f28b284e582,0xb87cb8cb8cb3161c,0xb2cb251dcb00689a,0x89a9115a28a45228,0xd5c8adc1d215a42b,0x49242a350a99469a,0x924924949aeb2492,0x32ed14f77237226a,0x4522914882b64764,0x4d4511822049243a,0xc92489bb451dd451,0x46a49235242b4920,0x92492492921d6492,0x490b7696ddc6e089,0xa31a30c8d469ae30,0x8d08d0820ca6ff14,0xa340a8d02a652482,0x24575924915b,0x44fdd450ad148a28,0x568a28a351591479,0x4511823849243ac9,0x2489bb44dddc69a3,0x3c68171a0d15c78d,0xc6e471a05c30c11e,0x4634618223084000,0x92417592416d15d]:=by decide +kernel
theorem a8:Q 128 [0xc536,0x4678d0ca2c5e29c6,0x8171b8a782314e30,0xc0a628cd4e30c11d,0x84200092e04920ba,0xc920b68aee371a68,0xc68c68c68c6e34d1,0x9e34d71865189f14,0xe340b8d02e64538d,0x14e34538d0aee422,0x306270000245625d,0x5d64915b481ddc6e,0x3463461864ca340a,0x8d02a64528562946,0x8a51a15511e10410,0x122b0eeaeb248,0xada3feee34d71e34,0x538d02d38d14e347,0xb8dc69b863461864,0x71a30c111830f800,0x1248a86e4915b47,0xdddc6e351b8d1861,0x9328560546815322,0x942b06d229468553,0x9784104000048ac3,0x7abac922b68f7ba2,0x90852a906d310e82,0x8254a0824824a90,0x6aa41a9510fe9249,0x480b0dc92480bb47,0x9dd561dd50d82d58,0x6fc5505ab8aa6386,0x75602c36ab6f16d8,0x6d56de353ea86f10,0xd9cdc9d581bc596c,0xb571617c632e17f1,0xc71c71d5b78e388e,0xf1988ef198d34634,0x6346346351797c68,0xa71a15dc8a518571,0x4e34538d0ae84f08,0x8c183c000091575f,0x5611e4915b477dda,0x4d80fa4d19d26be3,0xa8cd79fa60fe0de9,0x35f9e935582fa5a5,0xd9dcd657607a6955,0x23d0dcffe482781f,0x92437fb475dd4457,0x8d14e347b8dc69a3,0x1a30c3238d186088,0xc17fc00009245437,0x248ada39ee8a4226,0xd28208214aa41b4b,0x8d04124925ef5483,0x5520d4a825a49252,0x2c37249202ed1c7,0x771a6c0be34538d1,0x4e347b8dc69b01f8,0xd44da4538d14e343,0xdfe35145adc61822,0x305e70000249150d,0xc922b68dfba6c039,0xb49b49affe68ac56,0xd5f49aabb7d22b15,0x9a7b5dfa695521cf,0x67ef23ab86e490dd,0xed1b7745210a41b4,0x921042941049529f,0xdd04924952a9a5fb,0xd2a85f746949886e,0x4924c6dc5dc69afc,0xf8d44578d14e347b,0x8dc69a33c31a0da4,0x6191c68c30351182,0xeb80001248a86e49,0x15b46bdd14842924,0x36924214a0a906a,0x920a906a492a552,0x924954fbf202c372,0x480b3582df5c69dd]:=by decide +kernel
theorem a9:Q 144 [0x99453289acac,0xd328b291d0a85946,0xa6526527b749246a,0xe50a9942a652490a,0x92492935d42724f2,0x4813b426e8218408,0x6bd06af42087287a,0x990ca1ea08265729,0x2092157a854ca485,0x49498eb26323f263,0x6e2031656284c591,0x7c4594594574772c,0xaf9613147729cdeb,0xe5165165828cf16d,0x7945942673828ce5,0xc65c6598b0e59659,0x28ee58e8671a29c6,0x8171b8dc31a30c0d,0x142321e31a30c111,0x842001c812482eb2,0x482da2ba68ccd64d,0x59d268a68a6b2cac,0xc53641c534564d15,0x8a68ac8b48ac8a2c,0x9aeb24893b49bdd1,0x4842940d54835041,0xa50a50a0da5c682,0xa948551fe824924,0x2b28554d31ee8542,0xb2334a4c75924931,0xb7174338d14e340b,0x8d18d14e181a2846,0x3bc6346182230840,0x39024905d64905b,0x45771a68cf1b8dc3,0xc0d17634d59e351,0x359c68a71a05c684,0x629c634618223084,0xa604920bac920,0xb68ae9a333593567,0x49a29a29acb23314,0xd88714d159345629,0xa2b22d22b228b26b,0xac9224ed237751b9,0x1b8d18d186191a8d,0x35c611a054684126,0x50ac0a8d02a650a8,0x2080000915d64924,0x56d22f75339338d1,0x99186191a990990a,0x1fc202a0ca640a99,0x2a6420832800390,0xc8905d458e792416,0xd15d65f6b3a4d14d,0x14a6cb2b314d8df1,0x4d159345669a2b26,0xd22b228b26bac922,0x4ed2277517db2b34,0x4d469479c6a26e15,0x162f45f6cacd17da,0x2cb28c5fa315f8d4,0x5f78968c53e45adf,0x2391c8e11e8708f4,0x3b4926bac925ced2,0x1f75959bee35e33c,0xd7d92e31cd15b579,0xac92d934566b24b6,0x4d1592d92592e4d7,0x5924bdda42ee8a42,0x462fc1a292104294,0x2836971a08248551,0x6e8249248554d233,0x42a15919a5263ac9,0x2498db8bb8d35678,0xd45947906e340b8d,0xc6e08c5783451861,0x8d18608ec2100002,0x4915d64915b483dd]:=by decide +kernel
theorem a10:Q 160 [0x6cc39b4,0x9b2ff49b49be9b49,0xae3a4d71d26abcd2,0x2b159beb1fd34abe,0xfbec8db0dc9236ed,0x29f7510152902805,0x4a49297749049242,0xa4a55d2529f243ac,0x9249216ed2dba8cb,0x7a28d44d6f759aa5,0x16f748bed068a451,0xa8d96771a516e93f,0xba492a50ad0a8d42,0xa651a92492492935,0xd649243a7b4a5dd1,0x48429240369410a5,0x42954836995f410,0x4952a55d2492492a,0xbd5467263ac98db2,0x498ba68ccd54df1a,0xa6d26fa6aa68cd53,0x6935fbd5e793696e,0x7f58de957d555f64,0xd759289ed90a3dd0,0x28405407228080a0,0x2814322e8c0082,0x2a94f00208202af,0x5519c92eb262ec92,0x4b6a2ce340b8d02e,0x371b86341a28c304,0x7918d186088c2100,0x24905d64905b45,0x74d199ac9ab3a4d1,0x4d14d659598a6bf3,0x8a68ac9a2b14d159,0x169159145935d649,0x1276943ba8a651c8,0x9a9148a39134644d,0x5223226a2888461,0x86924dac9249adce,0xa2ce340b8d02e346,0x341a28c304651c63,0x4618223084000092,0x417592416d15dc69,0xa33c6e37034dc30d,0x8d35678d44d671a0,0x5c68171a118af18d,0x186088c210000249,0x5d64905b4574521,0xa49a41a4d210350,0x4294c8350a504132,0xd490490aa942a65,0xa924a4d75901727,0xf202cd6f3740a101,0x5002834002840501,0xf7c0a19000080a19,0xa80a99082640a,0x5028925d6492593,0x796d95d1526282c5,0x4982c5545b52728b,0x2a4f160b1526aaaf,0xaea8b28b2c1516ab,0x2d516509cb0555aa,0xb95e72c05aae596,0x596ca3b560a4214a,0x6aa41a48410a50a,0x50a0da5c68209215,0x497a09254aa92155,0x348cd0a8565c6949,0x8eb2492636e2e814,0x200002a44b01efc0,0xa19080080a990,0x8202a21800502c92,0xeb2492db280e5917]:=by decide +kernel
theorem a11:Q 176 [0x1338d4,0xce1991860ce4c9a3,0x34c86532054c8153,0x2132144781506454,0x104194001c864482,0xcff8bac920b68aeb,0x2337dacd959bed67,0x31f28e6bec971de6,0x8adc1cd6496c9a2b,0x35925b268ac96c92,0xc9726bac925eed2f,0xf771b8d18d06e186,0x4cae40a8d02a6452,0x8560da4528d0aa9d,0xf06a082000024567,0xdd5d64915b4bddd3,0x661cda4d9c7a5c66,0xd26a8cd15f2e0f49,0xaaf34f2c562b34f6,0xc9f4d2aa4f9ed01e,0x49ef9e79243afb4b,0xbdd4ce3466461833,0x8329902a640a9909,0x90a77c0a83228410,0x650007219120b3ae,0x2eb2482da2ba68cc,0xd19b26ace9345345,0x359656629b39e29a,0x2b268ac5345645a4,0x5645164d7592449d,0xa5bee8a4214a069a,0xa906d23324208528,0x528506d2e341048d,0x46a6ff4124a942a4,0x2aa6919a150acb8d,0x2931d64924c6dc5d,0xa4d14d14d659598a,0x6ce38a68ac9a2b14,0xd159169159145935,0xd6491276967bb49a,0x29a29acb2b314d9b,0xf14d159345629a2b,0x22d22b228b26bac9,0x224ed2c7745201a6,0x92104a35d0a50a0d,0xa66dd04126ef46a6,0xf74124a942a42aa6,0x9f1a150accd7a526,0xbac92480bb4afddc,0x69ab3c68171a0d16,0x69f1b8dc0d346182,0x319e31a30c111842,0x4920bac920b6,0x8ae8142000345489,0x603ff80001432100,0x132054c840540544,0x3005028164975924,0x96d94072ccfe34d5,0x9e341b4ccbe340b8,0xdc6e186068a118c7,0x18d186088c210002,0x9812482eb2482da2,0xba48a41a29229245,0x24a331e483697192,0x2836998724120944,0x915196f2412c8e49,0x249248a4d348cc91,0x4915919924c9aeb2,0x49202ed2af745210,0x149082517e852850,0x6d32fe820921537b,0xa09249215534f8d0,0xa856566949aeb249,0x202ed2a7745210a4,0x1a29210429429410,0x4952a5dd04924952,0xa9a657d2a85f7469,0x49886e4924c6dc5d]:=by decide +kernel
theorem a12:R 192 1 (p [0xc6e351b8d18d0,0x6e186469a33469ae,0x34cae40a8d02a645,0x28d06d28d14a342a,0xb906a08200002456,0x81d5d64915b4c1dd])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=l3 B p10u2d1 p10u2d2 193 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d1 i n:=d7 Cp10u2d2.safe ok
theorem a0:Q 0 [0xce538c,0xd5727e4bc8f90e8b,0x9d8ee3fa2d16cfc7,0x68b1d8cd16cdd168,0xb1da7f45d2c766fc,0x763b935d649307da,0x19dd363b9a333637,0x9b19e9362fd26d26,0x9ccd75aacd45d23b,0x3516a8ef919d315c,0xd45d28ba5d34b351,0x6ab6f977f4badd66,0x9cd3bd34aa73399c,0xe4d9c4fd75924d9d,0xa17dd88f0fe1bc2f,0x84f07e0bc0f80eff,0xdfbbef7ce8b67f4b,0x45bdf7af4b65ebfd,0x16b9d37d2e967dcd,0xb9872af23cf0dc92,0xffb42bbbc8cf919,0xf233e4865378e73e,0x45298a5321aaf919,0x8a3be46628ef9199,0xf9198bcbbf1477c,0x8a331d84d938a131,0x576290c5218a2c92,0xb76faeb249bbb776,0xe9a8b34d35178d34,0x8ecd19a2ed749b8d,0x269a8ba69a5d23b3,0x4668bb5d26aa1375,0xa2d1749aa84e9c71,0xc691d9aab55dad51,0xde23b61dad5c64d7,0x59249367684775d6,0xebdd3b9f72ee3dc3,0xbadbfb776ded9dd6,0xd7dabb4f758cdd68,0xb68ecfdd6eb66eeb,0x75b2f75bad96c9dd,0x68b75a2d8f8ed8b8,0xcdd68b45badd6cb4,0xaeeb759ef35ecb29,0xf26bac92483ded07,0xee8a8b14d1516c3c,0x5945947628cd16c1,0xe514d35172bad7fc,0xa2ca8b14668bb5aa,0x2d2eb35568b54272,0xbae51dbad7bca135,0x6554772aef935d64,0x93666b901bba2ccc,0x5098b33c45545945,0x947628cc776b098a,0x3b54e6b9d5165165,0x1d8a331ddad565aa,0x284d863b57197194,0x778adf9651dca3b5,0x47726bac9240ed81,0x80e45dad759ebb19,0xac757ebb56eabd53,0xa9f52e1351e1350e,0xbb19aec66bb5da7f,0x9a774de135d84d7,0x699d2faec661345a,0xeec6134ae135d84d,0x863b09a1f09aecd3,0x84d8613935d527a4,0x79241df682f76947,0xf4b4e946e63cef4a,0x2fc6969d289f1a4c,0x74d2f155d28bc69a,0x5e34e24375aae945,0xe2eb75d28bc50fe2,0x3bc5878aac778e38,0xe24fe4d759353a17,0x9353f0c0bba2a0f1,0x4262a07c45945945,0x947629ff058a3b95,0x53ef28b28b28ec54,0x58ef6fe27be51650,0x9ca3b099e7971c4c,0xf8ee59651dca3b1d,0x9df935d6492076c0,0xdd908675c86bb219,0xcfc78f90c67890de,0x643c48671cc67337,0xf8aac8633c4e66df,0x121e2435daad4633,0xc4d784ce78aecd3e,0x23bc5878e3899f1d,0xe38b0e4d75930b99,0x7930bdb85c062dec,0x5098b7bc4554531f,0x28b28ec51984c51d,0xaa7330ea8b28b28e,0xc545aacb545b1ca1,0x361ca3b09aad5c65,0xc651de25fe51d8ee,0x4d75924819ae0603,0x8197714b78a1314b,0x3e22cbcdc52bf28b,0x28a13147729ccabc,0xa3b146728b28b894,0xf95162d8e51651d8,0x4e528f8b0e5c49fc,0xb8b0e51d8ee4d759,0x248193781db03752,0x64bd275b4992723e,0x45f666b49db0321f,0x8b20e9395b49e0f8,0x1ecc7fc0ed49f8f8,0x1eee0712795f663d,0xf666b49db031df03,0x9e9c73c0edd4fc38,0x1e17d5f2b7bde066,0xb81db031bf03835c,0x678c717e2dc578a7,0x13e25c47c0c0621d,0xd0fe1dc77037eec3,0x3c0c2f85781eee06,0x3ddbb039bb09e11,0xc1f837ddc0c060bd,0xd04f37607e0605e0,0x6ee1701c0e61701f,0x301c0dd81c81807]:=by decide +kernel
theorem a1:R 16 13 (p [0x1a3319d26aae934,0x5345369559a33151,0x66c6f15166aac549,0xf233a556bb558a3b,0x37038a8b351628ec,0xa77fcd758a68abb1,0x69148628b26baeba,0xc9224ed1aeeaae77,0x71ecbd3745cee573,0x3d56abbee8bbdf79,0xd16ab49ddf45baf4,0x5aae66b5d168fd07,0x9d7bd96f935d6490,0x97da33dda55668ce,0x9a59a33147668cc5,0x1d9a33346633a4d9,0xdd268a68a6d268cc,0x536338a68bc9ae9c,0x534559e2d2290c51,0x64935d64912768c7,0x76955d2fb55aada7,0x49b484c8663a5566,0x355d23355dacda61,0x79b482c866bacd5d,0x84d76adcd1dd28b3,0x4774a2c163b21ccc,0xd6984d761309c9ae,0xb249256ed17ee9b3,0xb19dd734674dcf35,0xc38a8b367628ecd5,0x7e6ced5771cd9dbe,0xd56aba6c79b4bc54,0x59b3b16839b31e97,0xdc9f14d84e29a294,0xcd6fe29a2aaf1691,0x48628b249aeb2489,0x3b45bbaabb7f3bb6,0xf6bd173bb4f67d56,0xab92e8b8bf07d16a,0xb49bc745b7745aae,0x66a9d168dd039cfb,0xd967935d649093da,0x2bdda6cbd2d3a6c7,0xd2e3cfed3a71a5a7,0x4c8fc6982f88ee94,0x5d87aff8d389cf16,0xdf88eebbd6f61f4e,0x2a7f1c71c711de35,0x9f3bd5fc4778d576,0x1daf1c64d7592490,0x8fda29dd36a78cea,0x39a33a7eab35c38a,0x8b35178a3b34666d,0x373693697d2e3cfe,0x29a29b49b21c5360,0x78a68bcd2d9c5345,0x52e2d2290c516493,0x5d64908bda27dd15,0x1629a2a2da628b3b,0x45ca29a2a2e5a603,0xca2ca8b1516a8b4b,0xae51651d8aab5427,0x2b4e51db4e93caf3,0x56554772d1f935d6,0x493666bd9d1712ee,0x9b3b19dacd19bed5,0x66cee9a1e6a2f147,0x6695f36766d26cee,0x93459da2c5369367,0x629affc5345299ad,0x7c534551e2d289c5,0x218a63c5924d7592,0x449da23dd1656284,0xc5a0f88b28a2ccc7,0x613147729cdfbca2,0xca2ca3b14678b579,0x45942728ec273fe5,0xc65c651de33de596,0x51dca3b935d64920,0x76c0c07039de6ce7,0x19cdf346643559aa,0xfe99ae68cc5459a5,0x7cd99e690cd98f49,0xa29a2ccc77494e3f,0x8a6bef14d14a74b4,0xf14d15438b48a433,0x8e28b249aeb24843,0xed10eed2aba4c74a,0xacc6aba466ab97ed,0x3a4da4274aec66ab,0x3698ae6d20b219ae,0xb3486135d9a3ba65,0xb9a8ba5160b1d90e,0x579a630598c26139,0x35d64924adda1bdd])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (s a0) (s a1))
end Cp10u2d1
namespace Cp10u2d0
def R:=l3 B p10u2d0 p10u2d1 29 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j1 p10u2d0 i n:=d7 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0xe737,0xcd733cc72fcb72bc,0xa727c9723c874dc7,0xf5dc771bd774dcef,0x19c5f15c4f4dc470,0xfd770dc2f09c1f05,0xe4d7592403ed01dd])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬c2 full b4 (b7.s1 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[0,1]⟩,⟨.or,[0,3]⟩,⟨.not,[7]⟩,⟨.or,[5,7]⟩,⟨.or,[2,4]⟩,⟨.or,[2,6]⟩,⟨.and,[5,10]⟩,⟨.not,[12]⟩,⟨.or,[3,13]⟩,⟨.or,[1,9]⟩,⟨.and,[14,15]⟩,⟨.or,[8,11]⟩,⟨.and,[16,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(17870556060300671212 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_133866__k13
open PEqualNP.Outside.V_meta_133866__k13 in
theorem PEqualNP.Outside.V_meta_133866__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556060300671212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556060300671212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
