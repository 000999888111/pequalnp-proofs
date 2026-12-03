import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127676__k13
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
def l5 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d3 d l g]) w
theorem w9 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l5 d gs w,x∈finished):=by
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
theorem bz (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l5 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l5 d gs (w++[d3 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dv _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem y9 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q5:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q5 i) (b4:∀ i,C.eval (q5 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w9 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l5 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=bz d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l5 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p5]
    rw [bits] at output;exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l5 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l5 d C.gates raw).length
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
def j5 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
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
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d8 dr,d8 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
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
 apply m0 (l3 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x4]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r4 (K:=K) (l3 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l3,ua,va] using ne
   · intro u hu p sp
     exact n4 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,d8 sp.1,d8 sq.1] using diff
     · simpa [l3,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j4,or_assoc]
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
  (wi:w=a\/w=b) {r} (sv:f7 d out (g9 a b tail) v r):w.testBit r=c:=by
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
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem l2.color {d out b S} (h:l2 d out b S):∃ k,l9 (j5 d out S) S k/\k+S.card<=b+2:=by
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
theorem f2 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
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
theorem g3 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
 induction ws generalizing m with
 | nil=>rfl
 | cons w ws ih =>
  simp only [c8]
  split
  · rfl
  · split
    · apply d7
      · intro x hx; exact d4 h x (g8 x hx)
      · exact ih (f2 h)
    · exact ih (f2 h)
def full:Nat:=18446744073709551615
def b4:Nat:=12397468594547427379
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
def f3 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f3 w t
theorem cn {w x:Nat} (l:List Nat):x∈f3 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f3]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f3,le]
  · simp [f3,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f3 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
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
theorem cd (w:Nat) (l:List Nat):m1 w l=f3 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m1,f3]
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
theorem m4 (d:Nat) (l:List Nat) (z:Nat):l1 d l z=d5 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l1,d5,h0,hd,cj]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bv {z x:Nat} {l:List Nat} (h:x∈f3 z l):x=z\/x∈l:=by
 induction l with
 | nil=>simp [f3] at h; exact Or.inl h
 | cons a t ih =>
  simp only [f3] at h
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
theorem r5 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f3 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f3]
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
    apply d7 _ (ih (f2 hl) ht_ni);intro x hx
    cases bv hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem y0 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply d7 _ (ih (f2 hl))
    intro x hx;exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f2 hl)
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
 | w::ws=>m2 mono (rows w) (cols w)|||bad mono ws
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
theorem q4 {w r:Nat} {ws:List Nat} (hit:(d9 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [d9,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y2 hit.1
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
   | inr mj=>exact ih (f2 hord) hp.2 i mi j mj hij
def l6 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q2 (h3 (c7 ws) vs)
theorem s8 {s:State} {mask:Nat} (pass:l6 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l6,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;have covered:=cz nvb hp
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
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d8 dr,d8 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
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
 apply m0 (l3 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x4]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r4 (K:=K) (l3 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l3,ua,va] using ne
   · intro u hu p sp
     exact n4 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,d8 sp.1,d8 sq.1] using diff
     · simpa [l3,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n4 an (gone i hi) sp,n4 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l3,d8 sp.1,d8 sq.1] using diff
   · simpa [l3,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j4,or_assoc]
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
  (wi:w=a\/w=b) {r} (sv:f7 d out (g9 a b tail) v r):w.testBit r=c:=by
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
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem dm {d out b S} (h:l2 d out b S):∃ k,q9 (j5 d out S) (y5 d out S) S k/\k+S.card<=b+2:=by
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
theorem l2.markedColor {d out b S} (run:l2 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j5 d out S i j->c i≠c j)/\(∀ i∈S,y5 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z4.dm run;exact ⟨m,c,fit,apart,pos,cost⟩
end g7.f6
namespace b7.c4
open c3 g7.f6
def j2 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y6 {m i:Nat} {pos:Bool} (high:(j2 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j2,Nat.testBit_and,Nat.testBit_xor]
def q0 (w m:Nat) :=
 p1 (j2 m true) w||p1 (j2 m false) w
theorem bc {ws:List Nat} {w:Nat} (hit:q0 w (d9 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p1 (j2 (d9 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r1 pass;have a:=y6 hr;have b:=y6 hq;exact ⟨r,q,q4 a.1,q4 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q0 a.1 a.2&&q8x a rest&&g4 rest
theorem t3 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h3 ds vs)=true):(∀ i∈vs,q0 i (d9 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,d9 ds i) (j,d9 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h3,g4,Bool.and_eq_true] at hp;have hlt:=d4 hord;have hsub:=ih (f2 hord) hp.2;refine ⟨?_,?_⟩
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
theorem t1 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j5 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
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
def m7:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m7 ps
theorem m5 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d6 i ds=m7 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d6,m7,hne,Bool.false_eq_true,ite_false]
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
theorem m8 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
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
theorem x8 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=l6 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,l6,hnd,Bool.true_and,fg,hlen,hsens,hmap];rfl
theorem y4 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,g2,hnd,Bool.and_true,w1]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem s9 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s8 (x8 hp hnd mask s.bin▸pass)
theorem t2 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n1 (y4 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gd {b u:Nat} (run:j0 full b4 b u h4.toFinset):9<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s1 8 u).words 46 (s1 8 u).bin=true:=by
    change c4.g2 h4 46 8=true;decide +kernel
   exact c4.n1 cert ⟨b,u,by change b<=8; omega,by rfl,run⟩
 · have bound:=n0 (r:=0) (xs:=[2,18,22]) run (by decide +kernel)
   have two:d2 b4 0 [2,18,22]=2:=by decide +kernel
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
theorem kc {s t:State} (member:t∈c3.n6 full s) (pos:c2 full b4 t):t∈n6 s:=by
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
def n2 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=p8 full a.1
  let cur:=match l1 full ws z with | true=>x9 st ws bin u ds a a z nd x7 | false=>[]
  cur++n2 st ws bin u nd ds rest
theorem dg (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n2 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l1 full ws (p8 full a.1) with
   | true=>x9 c4.b9 ws bin u ds a a (p8 full a.1) (b2 ws) x7
   | false=>[])++n2 c4.b9 ws bin u (b2 ws) ds rest =
   (if d5 full ws (b6 full a.1) then r0 ws bin u ds a a (b6 full a.1) r3 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else [])
  rw [dw,m4,dt,dc,ih]
  cases d5 full ws (b6 full a.1) <;> rfl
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
    simp only [hal] at h1;rw [m4] at hal;exact j6 hord (m6 hal) t h1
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
theorem fs (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n7 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then r0 ws b1 inv ds a b z s3 else []) else []):=by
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
    fn,m4,cy,dc]
   cases d5 full ws (b5 full false a.1 b.1) <;> cases d5 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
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
      simp only [hal] at h0;rw [m4] at hal;exact j6 hord (m6 hal) t h0
   · cases hal:l1 full ws (r6 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m4] at hal;exact j6 hord (m6 hal) t h1
   · exact ih t h2
def q1 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n7 st ws b1 inv nd ds a ds++q1 st ws b1 inv nd ds rest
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
def l4 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y7 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x2 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j1 b4 (rs.headD 0) rs.tail)
theorem j3 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l4 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l4 at pass;dsimp only at pass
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
def j8 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l4 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l4 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l4 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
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
      match l4 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cf {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j8 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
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
theorem fh {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y1 b4 s=false) (ok:j8 c4.c5 pds syms next split ebits emask (df.k5 s) code=some rest):¬c2 full b4 s:=by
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
 | w :: ws,acc=>m1 w (db ws acc)
def fq (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jj dict 5 (Nat.shiftRight code 9)
 ⟨db xs [],Nat.sub total u,u⟩
def j9 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:j9 bank start a) (y:j9 bank (start+a) b):j9 bank start (a+b):=by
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
def f0 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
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
def m9 (book:fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fc {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x1 c4.c5 syms bank next split ebits emask start len code=true):j9 bank start len:=by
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
theorem f4 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:m9 book bank next split ebits start len code=true):j9 bank start len :=
 fc later pass
theorem f1 {dict total n width pages} (safe:j9 (f0 dict total n width pages) 0 n):∀ i t,f0 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y3 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [f0,h] at get
end g1
end jn
open jn jn.c3 jn.g1
namespace w3
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:fz:=⟨[],(N (N (f8 0x13 0x403 0x13b 0x2000248 0 0 0 0) (f8 0xa3 0x2c3 0x167 0 0 0 0 0) (f8 0x143 0x32ca68 0x3868a2c 0 0 0 0 0) (f8 0x1841410 0x1d7de68 0x34cb040 0 0 0 0 0) (f8 0x163 0x34f144 0x92c248 0 0 0 0 0) (f8 0x29b4c10 0x253 0x1e69848 0 0 0 0 0) (f8 0xc11440 0x1c3 0x1f 0 0 0 0 0) (f8 0x1e68800 0xd3 0x22c940 0 0 0 0 0)) (N (f8 0x23 0x2411440 0x1a3 0x292c200 0 0 0 0) (f8 0x53 0x2a3 0x16b 0 0 0 0 0) (f8 0x4b 0x1945514 0x4f 0 0 0 0 0) (f8 0x1d7d648 0x207 0x364a000 0 0 0 0 0) (f8 0x107 0x1dff6c8 0xd3d62c 0 0 0 0 0) (f8 0xf 0x293 0x1eca000 0 0 0 0 0) (f8 0x223 0xdb69ac 0x77 0 0 0 0 0) (f8 0x5b 0x117 0x7165b4 0 0 0 0 0)) (N (f8 0x43 0x14b 0x20b 0x29b5410 0 0 0 0) (f8 0x63 0xe3c714 0xa2c800 0 0 0 0 0) (f8 0x123 0x127 0x8f 0 0 0 0 0) (f8 0x164a000 0x1441868 0x39 0 0 0 0 0) (f8 0x611440 0x1e4a000 0xe3cd14 0 0 0 0 0) (f8 0x153 0x715544 0x1ecb040 0 0 0 0 0) (f8 0x174c32c 0x1d7d74c 0x10f 0 0 0 0 0) (f8 0x249840 0x11b 0x74e104 0 0 0 0 0)) (N (f8 0x83 0x1841400 0x303 0x29b6000 0 0 0 0) (f8 0x93 0x164b040 0xd15544 0 0 0 0 0) (f8 0x203 0x1e48200 0xdb4800 0 0 0 0 0) (f8 0x2b 0x1649840 0xe7 0 0 0 0 0) (f8 0x73 0x2f 0x1441848 0 0 0 0 0) (f8 0xa2c304 0xc10248 0x292c610 0 0 0 0 0) (f8 0x1e68a2c 0x292c248 0x137 0 0 0 0 0) (f8 0x213 0x941410 0x80022c 0 0 0 0 0)) (N (f8 0x7 0xa7 0x73cdb4 0x3e48200 0 0 0 0) (f8 0x1648200 0x6b 0x164822c 0 0 0 0 0) (f8 0x17 0x800248 0x1514db4 0 0 0 0 0) (f8 0x113 0x97 0x193 0 0 0 0 0) (f8 0x37 0x714db4 0x162c800 0 0 0 0 0) (f8 0x67 0x36ca000 0x3048200 0 0 0 0 0) (f8 0x10b 0x1843048 0x157 0 0 0 0 0) (f8 0x174c304 0x174e100 0x92e9b4 0 0 0 0 0)) (N (f8 0xb 0xe3 0xe3cdb4 0x3e4a000 0 0 0 0) (f8 0x47 0x174e104 0x174e000 0 0 0 0 0) (f8 0x87 0x29b6410 0x1d7de48 0 0 0 0 0) (f8 0x24b040 0x12b 0x32e9b4 0 0 0 0 0) (f8 0xb3 0xa2e104 0x1648c10 0 0 0 0 0) (f8 0x1648800 0xd 0x3145514 0 0 0 0 0) (f8 0x133 0x1c7d648 0x15b 0 0 0 0 0) (f8 0xc7 0x1d6d648 0x1648204 0 0 0 0 0)) (N (f8 0x103 0x9b 0x34ca000 0 0 0 0 0) (f8 0x27 0x1648210 0x2515544 0 0 0 0 0) (f8 0xc3 0x1443048 0x2cb4d14 0 0 0 0 0) (f8 0x3b 0x263 0x63cdb4 0 0 0 0 0) (f8 0x243 0xd3d648 0x164a004 0 0 0 0 0) (f8 0x3041410 0x174c300 0x3648800 0 0 0 0 0) (f8 0x147 0xb7 0x1e3 0 0 0 0 0) (f8 0x1e69840 0x23ae9b4 0x1668800 0 0 0 0 0)) (N (f8 0x33 0xab 0x3648200 0 0 0 0 0) (f8 0x1b 0xbb 0x36cb040 0 0 0 0 0) (f8 0x8b 0x1868a2c 0x314c32c 0 0 0 0 0) (f8 0x283 0x14430c8 0x64a000 0 0 0 0 0) (f8 0xa2c904 0x22cb040 0x1c68800 0 0 0 0 0) (f8 0xa69840 0x173 0x36cb048 0 0 0 0 0) (f8 0x183 0xcb 0x233 0 0 0 0 0) (f8 0x57 0x3041400 0x1e48800 0 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xffffffffcccccccc 0x3333ffff3333ffff 0xeccceccceccceccc 0xff00ff00ff30ff30 0 0 0 0) (f8 0xaaaaaaaa88888888 0xff00ff0000000000 0x33330000 0 0 0 0 0) (f8 0xf000f000f000f000 0xcc00cc00cc00cc00 0x3030f0f03030f0f 0 0 0 0 0) (f8 0xff00ff00cc00cc00 0xfffffffffcfcfcfc 0xab00ab00ab00ab00 0 0 0 0 0) (f8 0xf0f0f0f3f3f3f3f 0xff000000ff000000 0xfcfcfcfcf0f0f0f0 0 0 0 0 0) (f8 0xab03ab03ab03ab03 0xab03ab03bb33bb33 0x103010301030103 0 0 0 0 0) (f8 0xaf0faa00af0faa00 0xfcfcf0f0fcfcf0f0 0xa000a000b000b000 0 0 0 0 0) (f8 0xaf0faf0faf0faf0f 0xf0f00003f3f0000 0xabababab8b8b8b8b 0 0 0 0 0)) (N (f8 0xaa00aa00aa00aa00 0xaaaaaaaabbbbbbbb 0xeeeeeeeecccccccc 0xff00ff00ff33ff00 0 0 0 0) (f8 0xffccffccffccffcc 0xfffff000fffff000 0xffff0303ffff 0 0 0 0 0) (f8 0x33003300330033 0xccfcccfcccfcccfc 0x1133113311331133 0 0 0 0 0) (f8 0xf0f00000f0f0000 0x50f050f050f050f 0xbb33bb33bb33bb33 0 0 0 0 0) (f8 0xfff0fff0fff0fff0 0x33003300 0xff00ff00ff33ff33 0 0 0 0 0) (f8 0x333033303330333 0xaf0faa008f0f8800 0x303030300000000 0 0 0 0 0) (f8 0xfc00fc00fc00fc00 0xfffc0000fffc0000 0xaa00aa00aa22aa22 0 0 0 0 0) (f8 0xf000f000f000f0 0xf0f0f0f00000000 0xabbbabbbabbbabbb 0 0 0 0 0)) (N (f8 0x3333333333333333 0xececececcccccccc 0xf000f000c000c000 0xff03ff03ff00ff00 0 0 0 0) (f8 0xffffffffffccffcc 0xfffff0f0ffffc0c0 0xffff3333ffff 0 0 0 0 0) (f8 0xfcfc0000fcfc0000 0xfcccfccccccccccc 0x3000300030003000 0 0 0 0 0) (f8 0xc0c0c0c0c0c0c0c 0xf0f0f0fffffffff 0xcccc0000ffff0000 0 0 0 0 0) (f8 0xa8a8a8a888888888 0x3000300330033 0xfffcffccfffcffcc 0 0 0 0 0) (f8 0x3333333300000000 0xc0c0c0c0c0c0c0c0 0x30303030f0f0f0f 0 0 0 0 0) (f8 0xfffff0f0ffff0000 0xfffcff00fffcff00 0xaa00aa00ab03ab03 0 0 0 0 0) (f8 0xaa00aa00bb00bb00 0x1333133313331333 0xc0c0c0c0f0f0f0f0 0 0 0 0 0)) (N (f8 0xfcfcfcfcfcfcfcfc 0xf0f0f0f0c0c0c0c 0xf3f3f3f333333333 0xffffab03ffffab03 0 0 0 0) (f8 0xf0f0f0f000000000 0xf0f0f0f 0x3000300030003 0 0 0 0 0) (f8 0xff00ff00ff00ff 0xfffcfffcffccffcc 0x3f3f00003f3f0000 0 0 0 0 0) (f8 0xa8a8a8a8a8a8a8a8 0x1313131313131313 0xf000f000f300f300 0 0 0 0 0) (f8 0xffffccccffffcccc 0x303333303033333 0xffffcccccccccccc 0 0 0 0 0) (f8 0x5555555555555555 0xcccccccc00000000 0xc0c0c0c3c3c3c3c 0 0 0 0 0) (f8 0xf0f0f0f0f3f3f3f3 0xfffcfffcfffcfffc 0xaa00aa00ba30ba30 0 0 0 0 0) (f8 0xaaaaaaaa00000000 0x3030303000000000 0xf1f3f1f3f1f3f1f3 0 0 0 0 0)) (N (f8 0xf0f0f0f0f0f0f0f 0x3030303030303030 0xff03ff03ff03ff03 0 0 0 0 0) (f8 0xffffffffff00ff00 0xf00ff000f00ff 0x3003300030033 0 0 0 0 0) (f8 0x303030333333333 0xffff000000000000 0x3f3f3f3f3f3f3f3f 0 0 0 0 0) (f8 0xfcccfcccfcccfccc 0xa0a0a0a000000000 0xf0f0f0f0ffffffff 0 0 0 0 0) (f8 0xcccc0000cccc0000 0xf3f0f3f0f3f0f3f 0xffffffff0f0f0f0f 0 0 0 0 0) (f8 0xfff0ff00fff0ff00 0xeecceecceecceecc 0xe0c0e0c0e0c0e0c 0 0 0 0 0) (f8 0xaa00aa00bb33bb33 0xfffffcfcffffcccc 0xaa00aa00bb33aa00 0 0 0 0 0) (f8 0xf0c0f0c0f0c0f0c0 0xaaaaaaaa8a8a8a8a 0xf3f3f3f3c3c3c3c3 0 0 0 0 0)) (N (f8 0x33333333 0xa888a888a888a888 0xffccffcccccccccc 0 0 0 0 0) (f8 0x303030303030303 0xfff0fff0fff0fff 0x300ff000300ff 0 0 0 0 0) (f8 0x330033 0xffff0000cccc0000 0x8800880088008800 0 0 0 0 0) (f8 0xffffaa00ffffaa00 0xf000f00000000000 0xf0f3f0f300000000 0 0 0 0 0) (f8 0xa0a0a0a0a0a0a0a0 0x1313131333333333 0x22222222 0 0 0 0 0) (f8 0xff0fff0fff0fff0f 0xf000f000f333f333 0x1111111133333333 0 0 0 0 0) (f8 0xccccccccffffffff 0xffffffffcfcfcfcf 0xaa03aa03aa03aa03 0 0 0 0 0) (f8 0xfaf0faf0faf0faf0 0xab00ab00bb00bb00 0xf8f0f8f0f8f0f8f0 0 0 0 0 0)) (N (f8 0xf0f00000f0f00000 0xccffccffccffccff 0x3030303 0 0 0 0 0) (f8 0xf0fffff0f0fffff 0x8888888888888888 0x3ffff0003ffff 0 0 0 0 0) (f8 0xffffffff 0xffff0000fcfc0000 0xaa02aa02aa02aa02 0 0 0 0 0) (f8 0xffff0000ffff 0xf0f3f0f3f0f3f0f3 0xf303f303f303f303 0 0 0 0 0) (f8 0xf3f3f3f3f3f3f3f3 0x5555555577777777 0x333333333333 0 0 0 0 0) (f8 0xfffffffff0f0f0f0 0xf0f3f0f300330033 0x3303330333033303 0 0 0 0 0) (f8 0x55ff55ff55ff55ff 0x333033333333333 0xaabbaabbaabbaabb 0 0 0 0 0) (f8 0xf000f000f000f 0xabababababababab 0xfcfcfcfcffffffff 0 0 0 0 0)) (N (f8 0xfcfcfcfccccccccc 0xecececececececec 0x30303030 0 0 0 0 0) (f8 0xf0f0f0f0c0c0c0c0 0xa0a0a0a080808080 0x30003000300030 0 0 0 0 0) (f8 0xaa00aa0088008800 0xffff0303ffff0303 0xaa0faa0faa0faa0f 0 0 0 0 0) (f8 0x303ffff0303ffff 0xfcfcfcfc00000000 0xf333f333f333f333 0 0 0 0 0) (f8 0xa000a000a000a000 0xaa0aaa0aaa0aaa0a 0x33003333333333 0 0 0 0 0) (f8 0xa800a800a800a800 0xfcfcccccfcfccccc 0x54fc54fc54fc54fc 0 0 0 0 0) (f8 0xaa88aa88aa88aa88 0xf0c0f0c0f0c0f0c 0xabababab88888888 0 0 0 0 0) (f8 0x3300330033003300 0xababababbbbbbbbb 0xfefcfefcfefcfefc 0 0 0 0 0)))
def p9u3d0:=f0 E 12 1 9 (L 0x1fb)
def p9u3d1:=f0 E 11 17 15 (N (q [0x7f60bed1fd9,0x5fb0be627ed7fd2e,0xfa7ef4a7e94dd0bf,0xa17b41fe83f559f2]) (L 0x19fb) Z Z Z Z Z Z)
def p9u3d2:=f0 E 10 99 26 (N (q [0x30a7e40,0xc0bf90c01fa80c57,0xea0315ba84407ea0,0x201f880c81ea0302,0xfa40007f90c167c8,0x459f201163c8445,0x9f20a167c81059f2]) (q [0xa02f680,0x80bd22e02f68000b,0xf90c01fe80407ea0,0x101ba80057fa0015,0xbe84407fa0a01fa8,0x807f200207e8100,0x7ea030bfe40c2ef9]) (q [0xc02f680,0x40bfa0102be800f5,0xfa1102f68280bfa0,0x202fc8005dfa0402,0xf68142ff9050bbe4,0x1429f9050a6e4040,0xbda0102b6814f5da]) (q [0xa0fde80,0x83f72040fde80428,0xfa110a6e82829ba0,0x20a6c81029fa001d,0x7e8008ffa0c0a6e8,0x429ba010a2e8102,0x9ba141d6e91c29ba]) (q [0x77e83,0x2efa010bbe8013b,0xfa001b7e8442efa0,0xa0bbe8082ef2040b,0xbea742efa360bbe8,0x6cfa0c0fde8043,0xf7a010f9e8443f7a]) (q [0x1063ec0,0xdfa01083ec0412,0xf301033e8000cfa0,0x108bec003bfb0027,0x7e80025fa01013cc,0x2805b3001bfc8040,0x8eb0009dec1005f3]) (q [0x1,0x1fb00047ac00b7fa]) Z)
def p9u3d3:=f0 E 9 164 32 (N (N (q [0x11c07e918ac0ae9,0x100c0be1003007f9,0x407e9000406e9,0x4407f9000807f1,0x2059f2002059e2,0x83058f2084058f2,0x84458f2007459f2,0x81058e2004c5972]) (q [0x8100cea00100cea,0x417a081004e3,0x106ff200041cea,0x81df200202efa,0x202eea00046cea,0x742efa00482ef9,0x50082eb2004c2e7a,0x20082ef200382ef9]) Z Z Z Z Z Z) (N (q [0xcf9080c28e9,0x100c29b1000c75f9,0x25f9080c0be9,0x80c0ae900ac0af9,0x500c0be9100c0bf1,0xb807f9200c0bc9,0x1df9000c9de9,0x100c56e2100c81a2]) (q [0x300cfa000442fa,0x4cef200400cfa,0x240cf200d80cea,0x40cf900440cfa,0x55fa00049cfa,0x80cf2000825b2,0x46ef200286fb2,0x410eb081012e3]) Z Z Z Z Z Z) (N (q [0x456ea084406ea,0x7407ea000c9df9,0x80806e2000856f2,0x500807a2000881b2,0x4c076a200807e2,0x600c2ef9080c2ee9,0xdf9880c2ef9,0x100c2ef1005c0cf9]) (q [0x2bfa00202bea,0x2bea0004b6fa]) Z Z Z Z Z Z) (q [0x8240ad208080ad2,0x50080b9208b80ada,0x1475d900040bf9,0x40af900280bf9,0x80bf100100bd9,0x2007ea000cb7f9,0x83006ea084006ea,0x82406e2080c0ce9]) (q [0x8100aca004c0b5a,0x20080bd208142ef9,0x50142ef910142ef1,0x20142ed900d80af9,0x81428f9501429b9,0x101429b100b829b9,0x201429d9081429b9,0x81428b920142999]) (q [0x14829ba00200bda,0x200bca08300ada,0x140df908400ada,0x8240af208140cf9,0x140cf908440ada,0x740bda001425f9,0x8080af250080bb2,0xdc0bf100045cfa]) (q [0x7429ba080828b2,0x81028ea200829b2,0x3829f9000474fa,0xa5fa011c05b2,0x2029ba002029aa,0x83028ba084028ba,0x82428b2081028aa,0x4c293a085074ba]) (q [0xd9367a00d804f2,0x203f7a00203f6a,0x8303e7a08403e7a,0x8243e7208443e7a,0x743f7a08083e72,0x50083f3208103e6a,0x20083f7200383f79,0x500cf9084428ba]))
def p9u3d4:=f0 E 8 96 40 (N (q [0x10480c0ae110100c,0xae1a0100c0ba100,0x8b806e90000015f,0xf940100c0bc10000,0x41ce90000081df1,0x2380807a1000020,0x7e900083006e900,0x84006e900082406,0xe100084406e90008,0x806e100082058e2]) (q [0x50080bb1000810,0xac90020080bd100,0x2bf900080cb6,0xe900080c42e90008,0xc9ce900000055f9,0x400c2ee9000030,0xcf90000440cf900,0x80cf110100c28,0xa100080c74e90001,0x4807e900000825b1]) (q [0x20140cc9102008,0xac20020dc0bd1a0,0x10142eb10098142e,0x594010142ed11010,0x1428b10008b828b9,0x10201428c9401014,0x299110481428b110,0x2014288900081474,0xd90001480bd90008,0x240af10008080af1]) (q [0xe80cf9000884,0x28b900082028aa10,0x202428a200099c0a,0xf10048140cf10000,0x442f90000840cf9,0x10140cf1001014,0x25b10008dc0af100,0x50dc0bb10000b80c,0xf90008200aca1020,0x240ac21020140cc9]) (q [0x53f2000054,0x2ef90040542ee900,0xa82ef90010482e,0xb10000802e790010,0x382ef10008203e6a,0x1020243e62102008,0x3e620010383f7100,0x41790010500c,0xb110200828a20008,0x3828e900103829b1]) (q [0x202be900016c,0xcf90000400cf900,0x240cf10001380c,0xf90000042aea0008,0x10cee20000200cea,0x20240ce2000810,0xce90020080ce200,0x8106ee200000161,0xf20008241ce20008,0x380ce90008081ce2]) Z Z)
def p9u3d5:=f0 E 7 18 46 (N (q [0x290,0xfdc4010103828a10,0x290a6c401021,0x9c0ac10101205033,0x404010140cc1004,0x83702b060401014,0x288181012050a204,0x1020240ac100408,0x202b0400000042a,0xe90000008033a400,0x8241ce10000202,0x7384000000053f1]) (q [0x809,0x338400000a42ef1]) Z Z Z Z Z Z)
def p10u2d0:=f0 E 12 1 9 (L 0x1fa)
def p10u2d1:=f0 E 11 25 16 (N (q [0xc3fa0ffa4bfa49fa,0x23fa45faa3fa15fa,0x5fa05f2d7fa09fa,0x4dfa9ffa0bf907f9]) (q [0xabfa,0x93fa1bfa19fa5ffa,0xd9fa03fa02fa79fa]) Z Z Z Z Z Z)
def p10u2d2:=f0 E 10 179 26 (N (N (q [0x6101fe41,0xc07f92501fa44407,0xf92201fe54407e90,0xa01fe40807f90201,0xfc40c81f96b01fa4,0x1007f92601fe40c8,0xbf90013fe53c07e9]) (q [0xd03fe83,0xfda0103fe8040e,0xfa0016fe800e1fa0,0x7fe4344bfa0712,0xde800e3fa0020fe4,0x3449fa24067e800b,0xdfa0108fe80422fa]) Z Z Z Z Z Z) (N (q [0x402fe41,0xbd9050dfe40037,0xf95501fe52407f90,0xd01fe43007f92f01,0xfe40407f90101fa4,0x406f90101ba4f00,0x7f90315fe40c56f9]) (q [0x2f00be80,0x4d9ea01037e4000d,0xf9012b3e80432fa0,0xb00be80420fa5900,0xbe80412fa0104bc8,0x40cf900033e4047,0x8fa00417e804c2fa]) Z Z Z Z Z Z) (N (q [0x2f02fe5b,0xbf90102fe4040a,0xf93c02fe414f5f9a,0x502fe4940bf92402,0xfe40035f91102fe5,0x440bf90a02fe4080,0xbf90202fc4b80bf9]) (q [0x33065e82,0x19fa08067a80011,0xfa00047a80099f90,0x50fe80421fa0008,0x7e80413f20004fc8,0x4aafa0124be8340,0x2fa01067e80418fa]) Z Z Z Z Z Z) (N (q [0xe7c81,0x1df900077e4044d,0xfa01133e800bbfa0,0xa137e8084df20014,0x7e80091fa3c27fc8,0x89ff25502fe5240,0xbf90d02fe4300bf9]) (q [0x14,0x9fa00437e83418fa]) Z Z Z Z Z Z) (q [0x307e80,0x409fa01027a80408,0xfa01023a80027fa0,0x409de800277a0403,0xf681065fa00197e8,0x1023fa0a027e8100,0x5fa04017c81039f2]) (q [0x7017c89,0x405f224017c87805,0x7211017c88805f25,0x1017c82805f20a01,0x6c80851f23e017c8,0x92df26d017c9ac0,0x5f2004afe43409fa]) (q [0xa1c7c80,0x71f20a08fe88815,0xfa0a28fa82825f90,0x97e40404fa0a01,0x6e800dbfa0d016c8,0x3005f22f017c9b00,0x5f201017c80404f2]) (q [0x708f692,0x8237a2408fe87423,0xfa000efe80445fa0,0x1113e8007ff90005,0xfe82819fa2f057e8,0x414fa0a03fe8287,0xbfa001efe9d015fa]))
def p10u2d3:=f0 E 9 502 34 (N (N (q [0x22601ba,0x4017407f9042601f,0xc400a007f9020322,0xfa4080c8ae900033,0xe7e4100c8bf10003,0x49fe400344ff9000,0x113fa400044ee900,0x2708fe4009c05f17,0x84f01f84113c07e1]) (q [0x1a0202ec,0x408080bf1020202b,0xc528080bf1480202,0xfc4f0080b7100020,0xd7c450080bf11402,0x2ec768080bf1003,0x9017c408b80af900,0x6802fc408100ae90,0x1302de420440bd9]) (q [0x1047a,0x8000011ea020404f,0x88680408ea020403,0x7a4000410fa02040,0x8368081012f20204,0x33e400100cf9021,0x9023a8580408ea02,0x4043a8000410ea0,0x204083a8081012ea]) (q [0x720de,0x4689018fa0024047,0xa80000a7fa000029,0xfa80004bcfa00110,0x37e4000506fa0211,0x4bc808440cf9001,0x1033e4081c22da00,0x1107f640928227a0,0x21d08ba801283b7a]) Z Z Z Z) (N (q [0x140201ec,0x410a007f17c0201f,0xc4125807e1009a01,0x7c4080c80e904032,0x6c7580807e10060,0x1fe4081007e9020,0x401ba4004c077900,0x3201fe4200807f10,0x1c01fc4089807e9]) (q [0x10d7e,0x4000434f900240d5,0xe408440af9001d02,0xfe4002c0bf9020a0,0x2be4002835f91438,0x2fc400e00bf1000,0xa3c7e40000f1f902,0x202be450080bb90,0x6d02fe4000073f9]) (q [0x202143c,0x8007851721402146,0xc8020405f2023e01,0x3c850f805b200022,0xd7c402f805d2000a,0x16c8000925f1000,0x4a5e400092bf100,0x47e8001013f20,0x1303e800100df9]) (q [0x20704bc,0x8081c0cf90007033,0xe400045afa000026,0xfe40004e0ea00003,0x27e400341ff9000c,0x7f6400041ff9000,0x107be400b44b7a00,0x2507de40000277a0,0x48fe4003483f9]) Z Z Z Z) (N (q [0x3d01fe,0x400e007f1020201b,0xa4680807b1180201,0xfc5780807f102020,0x1f84080806f10202,0x1b84100c56f10e0,0x201fc5280807e13c,0x201dc4880807f14,0x40201fc6880807e1]) (q [0x24902be,0x468040af9020c02b,0xe408640af9160102,0xbe408400af902090,0x2be408240af10001,0x223e7b0040af9023,0xc02be402080bf902,0xa502be401c40bd91,0xa2402fe4003435f9]) (q [0x1d017c,0x8088804f200021ff,0xc4504405b2440a01,0x6c8000825f1000b0,0x16c8503005b25e0a,0x16c8082804b2140,0x7016c8f028053214,0x3d016cba02805b21,0x402096c4000825b1]) (q [0x34033e,0x400d80cf90006533,0xe401080cf1003c03,0x3e400015df900610,0x33e468300eda0008,0x3f6800200fca1a0,0x103be808300eda00,0x7037e408640efa1,0x60103be808400eda]) Z Z Z Z) (N (q [0x20701ba,0x400b407f91a2501f,0xa438940769005e01,0xfe4084407e902110,0x1be4084406e92203,0x15be4384407d9941,0x101de4007407f900,0xa008fe4088807e90,0x22201ba4082806e9]) (q [0x26097e,0x408084cf21402136,0xc8000450fa000040,0xfe8000490ea00480,0x17c80000b9f90086,0x2fe400200bf9000,0x802fa402840bd902,0x902fc400240bf10,0x1227e4000089f9]) (q [0x2033c,0x4681c05b21807017,0x48081c05f2020701,0x3c800b405b200700,0x17c800081ff11a25,0x16c838940572007,0x1017c8000883f11a,0x24016c9203005f20,0x21e011c8084404f2]) (q [0x19033e,0x4002c0cf90210033,0xe400400cf9005903,0x3e408240cf100090,0x33e400240cf10234,0x33e4000468f9023,0x6033a409080cf100,0x644be40018c4f90,0xa2033e4001910f9]) Z Z Z Z) (N (q [0x160101ba,0x4084006e9b20101b,0xa4082406e9020901,0xb8408f006e900820,0x1fa4600c56f90001,0x1fa418acf8f9020,0x315ba4000406e902,0x6101ba4681c07f91,0x80701f64081c07e9]) (q [0x1073a,0x401601d790011077,0xe400281df9000207,0x7e400081df100850,0x77e401fc1df10026,0x37e408244cf2000,0x1283e808980cf900,0x26033e40004bafa0,0x21fe8000087ea]) (q [0x2096e,0x4000125f91a0c012,0xc8002005f2000801,0x788000899f11a010,0x12c8083004f25e01,0x13c800080df1025,0x6013c8580404b202,0x10013cac80404f20,0x10c3c808080cf1]) (q [0x1a7e,0x401080df1000145b,0xe4002c32ba00010b,0x3e4002c20fa024b0,0x81e8082020ea0210,0x10be4000442f9000,0x12b9e800050ef900,0xb04bc8084012f20,0x209283c801580cf9]) Z Z Z Z) (N (q [0x901fc,0x4083006f9021001f,0xa4004007e9020901,0xf84002407e102550,0x1ba4092406e91a01,0x1ba4083007e9020,0xc01ba5780406e902,0x1001be4082406f10,0x25601ba4086406e9]) (q [0x2040e38,0x8004c39720004187,0xc8000439f200010e,0x3c8002839f200001,0x87c808101ce90013,0x75e400c81df9080,0x2077c400701df100,0xd077e400041df90,0x1077a400041cf9]) (q [0x3d097e,0x401d025f90038097,0xc40028bff9000c09,0x7e400bc25f900010,0x93e4001c25f90011,0x97e4008825f9001,0x2487e4017c25f900,0x2ffe4011c25e90,0xb7097c400080cf9]) (q [0x20c04bc,0x808cc187a0208063,0xa8000498f9001003,0x7e400240df1020c0,0x33e4000469f90055,0x33e401240cf9000,0xd033e400300df900,0xc033e400bc0cf90,0x1033e400d00df9]) Z Z Z Z) (N (q [0x2e0dfe,0x400100bd9000d0df,0xe4000437e900010d,0xba4004437f900020,0xdfc4029007e90086,0x1fa4683006f9660,0xc01de4403007e900,0x801fe4002007e90,0x84067e4004007f9]) (q [0xefe,0x8002865ba0004097,0xe4081004ea1a0401,0x6c8081005e202040,0x13c8081004e20013,0x17c8204c0572001,0x3015c8201c05d23c,0x4015c8501005b20,0xc0017c820f805d2]) (q [0xb7e,0x4002c18fa000a047,0xa8002899f9000a03,0x3e4002c0ffa140c0,0x3f68000147fa000a,0x7fe40028cbf9000,0x11ebe80000cbf900,0x72055e8002919f90,0x11c3c800287ff9]) (q [0xd043e,0x8002047f2000011f,0xc800202bf900000a,0xfe4003410ea00750,0x47a8015011ea0008,0x11f8800202be9000,0x55fe4000418fa00,0x110fe4000420fa0,0x10fe4000412f2]) Z Z Z Z) (N (q [0x80202fc,0x468100bd9020402f,0x6408100bc9020402,0xb6408100ac908130,0x2d64001035d90832,0x2f6450100bd9080,0x202f6420080bd15c,0x402f6420700bd10,0x2050dba4101437f1]) (q [0x20404b8,0x808100ce90000107,0xe40810266a000410,0x5e40004267a00730,0x9de8004c41790000,0x105e408100eca000,0x407f64081064ea00,0x1193e8081022ea0,0x20a023a80028277a]) (q [0x11157e,0x400043bea00010eb,0xe800043aea001d03,0xf6800748df200002,0x37c8007455f90000,0x157e400880df9022,0x208368088812f202,0x22033e400880cf90,0x11ffe400047ef9]) (q [0x53fe4000151f900,0x33045e800302bf90,0x33045a840302be9]) Z Z Z Z))
def p10u2d4:=f0 E 8 574 43 (N (N (q [0x11400dd20,0x4200322b24082406,0x4570800080cf8e90,0x400fd2040403,0x22b8400040693748,0x68044ee900010c,0x89dd200160113ba4,0x44e1074800089,0xc12e1000113845d2,0x1a27016c400044,0xe02f0800089c04e1]) (q [0x20404015920,0x4080902b24081012,0x560800081088c9e,0xc010201592040813,0x29240004081a648,0x1020c80ac9020a02,0x159204080202b24,0x68100405c8810200,0x80bc1020401015a2,0x4080202b04204c0,0x405a89e020080b51]) (q [0x109808e40,0xe613014c8004c04,0x20b8800000841710,0x2040380984000802,0x7f4408780802310,0x10501004a2000a09,0x80a64000802096c4,0x4a9f881020f,0x804c200040116ba2,0x2080e38800040,0x8237101020700ce1]) (q [0x103861e40,0x40e02033c4001c04,0x67880008b404b20,0x113762000270,0x138800000464f88,0x68081fb1000c01,0x3fa200020207fc4,0x4040f78801689,0x4053200250103ee2,0x248fc400340,0x441d880038088371]) (q [0x11d819620,0xc2033e4000164,0x67880003040cf90,0x4e019f200009b,0x31e4000176067c8,0xec0cf100001d,0x81962001a0803b68,0xe15ec800682,0xeca00540401f94,0x10070af2400340,0xe067c800601c0cd9]) Z Z Z) (N (q [0x13000dd20,0x20801ba4081020,0x364810202406e10,0x10980cd2000232,0x1ba408100403708,0x9808077100010e,0xfc200021c01b84,0x6003f8810489,0x806e100012800dd2,0x25d01ba400008,0x603f4810109806e1]) (q [0x12b7e20,0x239013c400003c,0x39b880050e405b10,0x134015e2000208,0x2ba408102005648,0x1020240ae1020408,0x8159204080202b84,0x101205e8810202,0x40bc11a010201592,0x4080902b4408640,0x805648b008100ac9]) (q [0x10203d920,0x32033e4000014,0x20bc800000055f90,0x102049d2000013,0x95e400006412dc8,0xd0081004a2000401,0x19e22c020401288,0x4100271000081,0x30e2020401019c2,0x2107c408102,0x6023100020084171]) (q [0xc019e20,0x234013c4000002,0x3578800101912f10,0x20318962000406,0x443c400d00406788,0xd40cf11a0c03,0x8092400100701748,0x200e02e10d0081,0xc04b2020c03809a4,0xe02037c458040,0xe0259010801c04d2]) (q [0x11086dd20,0x1451e4000012,0x1678800082442f10,0x121825c4009610,0x31e400202006748,0x15c0c79001004,0x819e2001250033c4,0x20067c801a02,0x40cf100011a025e2,0x6c090338400408,0x4067880000240cf1]) Z Z Z) (N (q [0x18070100fa20,0x40e0201f84081c04,0x370801680807b11,0xa250100f421c4a02,0x1d8408780403308,0x10880806e1022201,0xdc204140201a84,0x808500370800f0a,0x771023e0100dc2,0x9a147c408080,0x64050800202407e1]) (q [0x10c015e20,0x202223c401c404,0x5e88d120080bb10,0x21e01014e2001a02,0xd6c40004041af88,0x80834f1002401,0x6ae200000018fc4,0x2c0405d8810500,0x80ab13c0a0101662,0x14020d6c400280,0x478d880050080bb1]) (q [0x15f819d20,0x2041a324081084,0x6708000820266a0,0x20409824c4040813,0x31a400040820348,0x4c0c79000009,0xa3af2000073105e4,0x2203c810c81,0xeca16010201d94,0x20803b2808100,0xe0961010201c0cc9]) (q [0x101131e20,0x1a02032c4003004,0x67880178080cf10,0xd7e2000202,0x45bc400040416588,0x584004b2000101,0x85e2000257011c8,0x4048778800002,0xc30b2005601019e2,0x1602032c400400,0x40678802c8080cf1]) (q [0x106055d20,0x1809033c400cc18,0x63c80040300ce90,0x6019f2001842,0x33c400007606d88,0x642cb9000008,0x59f200024b041a8,0x4201574800092,0xc42790001081e4f2,0x20810ba400001,0x6217c8000884f279]) Z Z Z) (N (q [0x2220800d920,0x4440901b8400047a,0x37480008e006e11,0xa0c0100d62001002,0x1f8468040403508,0x10600806e15e0101,0xdc204ac0201b84,0x5804040350810800,0x806e1b2010100dc2,0x21801b8400040,0x403708d0380807b1]) (q [0x1173e20,0x20902bc4002c32,0x55c80058240af10,0x104911e200027d,0x2bc40034021a7c8,0x86434f9000b00,0x869f20002090d3c4,0x34481abc800002,0xc35f900011c015e2,0x11cbe468040,0x405588b008080ab1]) (q [0x102055d20,0xb043a8000410,0x237100008202ae90,0x855d2000204,0x10ba4002c0809710,0x82012e2001902,0x19d2000208033a4,0x10100674800002,0xce9000408019d2,0x408090338400101,0x2067480020240ce1]) (q [0x1e819f20,0x132be4000014,0x8fbc80000e00cf10,0x3904af2000008,0x97a40000006ffc8,0x601c25d9000029,0x4bd200009e093e4,0x34100259000000,0x82bf1000d0400944,0xea080178801501,0x2d100040082be1]) (q [0x66,0x15bc80198202b690,0x11857e200000d,0xabe400010015f88,0x69d410ea000004,0x18fd2001a080aba4,0x202aaa74800408,0xc2be1000011857c2,0x10800af8400000,0x2217c80008cc106a]) Z Z Z) (N (q [0x2190380dd22,0xc020701ba408400e,0x364810382406e10,0x11680dd2005a25,0x1da40000a603f48,0x97806e9000141,0x80dd204220901b84,0x4220374810384,0x406c9024a0880cd2,0x21d01ba400008,0xc03f88000a8022e9]) (q [0x4c83be20,0x853ffc400244c,0x67880001400cf90,0x2e819f2000000,0x337e400008666f48,0x10980cf1000213,0x4b62000028033e4,0x7bfc800000,0x486ea000124025c4,0x248033a400049,0x2710000004b8e9]) (q [0x57f20,0x20404b880000c0,0x67c80008100ce90,0x857d2000001,0x43a800001015f48,0x200de9000404,0x81bc20000010abe4,0x408216c800002,0xcf9000408019b2,0x809033c4002c3,0x2045500008102ce9]) (q [0x8abd20,0x1153e4000002,0x2a74800001c55d90,0x5d0abe2000222,0x10b64008820066c8,0x110240cf1000104,0x8fde200000c0b3e4,0xe16fc800583,0xeda000a0401f94,0x46fe400001,0x60ffc80050301fd9]) Z Z Z Z) (N (q [0xb0c80d520,0x161001ba4092c20,0x334800095c06690,0xb0480dc2042009,0x1b840824a003708,0x83006e9000801,0x8add200120315b84,0x4200374800082,0x406e11a0c0380db2,0x100701f2468040,0xe0374810601c06c9]) (q [0x105039d20,0x202073a4000000,0x29fc80068081db10,0x10103bc2000202,0x73c40004040e708,0xf0081d71005801,0x3ae2001402076c4,0x5202f880000a,0x41df10000000a7e2,0x285073a400012,0xe0ef880009fc1ce1]) (q [0x209243620,0xbe02096c4011c04,0x12d080010a00cf10,0x10f0a0e4003c0a,0x144c800085012d88,0xa0404e2000001,0x1efe2007c02033c4,0xf80412d8800080,0x8b4f1000a0116b62,0x2096c400017,0x802f880000092971]) (q [0x1104819e20,0x1373e40000dc,0x67c80089080cf10,0x708819b2000211,0x7b64012822063c8,0x84454e9000025,0xaaf200001d033e4,0x25375000087,0x412e200010e819d2,0x1d07f6400000,0x24679000011855f1]) Z Z Z Z) (N (q [0xb0086dd20,0x2100dba4000412,0x1b70800084436e90,0xd0106f62000202,0xdf840004041b708,0x198200769000011,0x80fe2001a0801ba4,0x204603f0800008,0xc07e1000004213d2,0x4180901b8408cc1,0x803348000a1018e9]) (q [0x20a7e20,0x21c07384000060,0xef880000241df10,0x10483bc2001a01,0x73a40004120e788,0x8641ce9000b00,0x839d2000210073a4,0x4120e74800082,0x41ce1007600839d2,0x258071a400042,0x20e7480000013ff9]) (q [0xa01019620,0x1607016c850300e,0x2c9000028c05b20,0xa0103f62001402,0x32ec401c81402990,0x500919b1003d01,0x4b6200e802096c4,0x28be02d8800600,0x825b1002f0104b62,0x202092c4001c0,0x412d8800f0082531]) (q [0x403f920,0x1a0107be4000418,0xf6c80008641ef90,0xb0083df2000210,0x7b640004120f788,0x949b79000000,0x82f200002d20de4,0x34480875000000,0xeff90000299dfd2,0x5e033e400000,0x6efc800020c0cf9]) Z Z Z Z) (N (q [0x40106ba22,0x8080202e44001072,0x2e881170100ac90,0x434017a204081c,0x2b04004c3805a88,0x20c00bd1020902,0x86dc200ec010dba4,0x8080a1b7080008b,0x836e900010201592,0x80202f4400340,0x21b74800086436e9]) (q [0x109870c40,0x1c105c4000408,0x307100000700df10,0x88de400021c,0x33c400003806788,0x7025f1000000,0x8c1e400000a186c8,0x4100e74810202,0x41ce1000109838d2,0x232073a408100,0x40e7080098081d71]) (q [0x1a2406009640,0x480801788007804,0x63880088080cf10,0x10e809c4000002,0x157c400880406788,0x8087ef1000000,0x263e20014021fec4,0x440412d8801100,0x825b100000105b62,0x160c012c800281,0x2d1000500899b1]) (q [0xb0c81d740,0x2070b3e4002c20,0x76d000081c42d90,0xb03825e4003207,0x33e4002c0e067c8,0x801c0cd9000704,0x819e2000e06313e4,0x2880e067c80000b,0x40cf9000000935f2,0x1323a400341,0x80f6c80000201fd9]) Z Z Z Z))
def p10u2d5:=f0 E 7 276 49 (N (N (q [0xd008,0x1c04035088300e02,0x1b06c02070100d4,0x22100380806c1000,0x81c30037080045a0,0x201a8405a250100e,0x420010f0a0066100,0x84c040330800002,0x2301b84000011800,0xdc2000058644ea90,0x2c4e097080340,0x2270128401601138,0x9420000089c30e1]) (q [0x200e066480100e09,0x3304002190203d9,0x200b008101ec9000,0x4100f648004080,0x907b040020401059,0x420000582004a200,0x4041570800016,0x40c288000080101,0x9c2000020600ce10,0x81068026080000,0x2041ab8400204010,0x80c2000098080c71]) (q [0xcc1006348000183b,0x32c40000125854d,0x200000820f269000,0x41266708000960,0x8031a40004304819,0xc2000080ec0cb100,0xed62065880001a,0x70ab64000080398,0xf9200d0401c2ac90,0x640e165c80002,0x70b3640000b038,0x85b2000038242cf1]) Z Z Z Z Z) (N (q [0x2c321b5480001609,0xdb8401a010106d4,0x200b0080836a1000,0x4301b708034100,0x701b24016190380d,0x5200b0801c06c900,0x581c120370800002,0x4601b8401a080100,0xd4200b0800806a10,0x95c04033080001,0x61801a8741807010,0xd220080380807c1]) (q [0x2012067080000008,0x33a40000821019c,0x2000020240ce1000,0x8107606508000021,0x30a9a40000809818,0xd2004098240c6100,0x4102034800408,0x910184016190201,0xd140010201c2cc90,0x2c10076500000,0x2070ab2401604038,0x25840190201c0cc9]) (q [0xfc15d880018,0x6080aaa4000083f0,0x5742000008cc2a69]) Z Z Z Z Z) (N (q [0xd008,0x10040540d8040802,0x2a04002040c0158,0x20010200888c1102,0x4c0405208878080,0x2029040020401069,0x820000001063d110,0x5010040540800408,0x3901304002043401,0x5820010208c0ac10,0x84c38052080040,0x83002b0400204048,0x1582001020080ac1]) (q [0xde02d880300e02,0x9644000520104b4,0x20004f00824b1000,0x7850063880003c2,0x8094c400001011ed,0xc2000000042ae900,0x64081654800000,0x80b3a4000011185,0x5c200000a002ae10,0x2ac7480000,0x8090b38400001048,0x55c20000408c0ce1]) Z Z Z Z Z Z) (N (q [0x1a31d880000001,0x18fc400000008c5e,0x2000000906371000,0x2c041ad88000000,0xa18ec4000010f0e4,0xe20000f028733100,0x5864080544802c08,0x902b04002043e81,0x5820010404c0a491,0x204c12052080043,0x2040d32401601020,0x69920010202434c1]) (q [0x94044d9880005a02,0x20cc401a24040094,0x40000080854e1000,0x298788000180,0x20b2c4000070105b,0x6200b0601c049200,0x50200e02c1000000,0x246ec40000b0103,0xf6200a060081f910,0x28048f9880000,0xa5b6c400072010,0x4a620000400825a1]) Z Z Z Z Z Z) (N (q [0x52e0e70800002b8,0x7384000014c839c,0x20000000053f1000,0x266748000004,0x3033a40004804819,0xc200000824b8e100,0x4045c70800016,0x190d2e40000b0486,0x9e2000058600ab10,0x6804041a58802c0,0x2020d2c4000010c0,0x69e200d120083531]) (q [0x80,0x1c04066880000e18,0x33c400001038d5e,0x200701018c4b1000,0x1c6a067880005a0,0x2032c40000101135,0x6200000808c8e100,0x6830040f48800010,0x207f44000080103,0xf8200d008081eb10,0x830040f68802c0,0x20207ac400210010,0x3da2000008601ef1]) Z Z Z Z Z Z) (N (q [0x4fa0e708004b009,0x71840000000a7dd,0x200d008081ca1005,0x804040e508000021,0x8073840021e01038,0xc20012c0081c6100,0x828040e50800000,0x1e14dc4000011483,0x9c20000016053710,0x1a29d880000,0x114bc400000620,0xa6e20000002853b1]) (q [0x16a0678800000b4,0x33c40009c010196,0x200d0401c0492000,0x1c0415e88034100,0x7012080a8080380b,0x4008038082bc100,0x681c04065880300e,0x20334400000038d,0x7e2001038082cb10,0x58400e024900040,0xe0210b440000b038,0x616400b038080cb1]) Z Z Z Z Z Z) (N (q [0x8,0x4c3806308000021c,0x101840000011819e,0x2000000c00cf1000,0x6012d88004260,0x9071840021301038,0xc20000081052e100,0x2629b8800002,0x2307384000011803,0x9c2000008241ce10,0x2c320e5480000,0x15eba40000b048,0x39c200000ae41ce1]) (q [0x28100fe480001007,0x9724000003781fb,0x2000068082ab1006,0x9d41002510000100,0x231e8401a0801055,0x4200000020d3e100,0x183578800020,0x20b2c40000b0108,0x5620000080914710,0x2b37880000,0x180b2c400057010,0x18e2000000406af1]) Z Z Z Z Z Z) (N (q [0x4c048e988000e602,0x104c40000101080e,0x36010201c0482000,0x8200e02610004080,0x70c3084080701019,0x82001020081ec100,0x28042098800408,0x209284000130104,0xa6200102008b4c10,0x438157080001,0x1c0338400004118,0x19c20000084c4662]) (q [0x34100f6c80001a08,0x7b24000540403f9,0x2000058641eb9000,0x41e167c0000161,0x7b640000b0483d,0xe2000001b812f100,0x27774800000,0x53033a40001d0481,0x9c2000001180cf10,0x4122a7080001,0x8070b36400000078,0x5bf0000058301ed9]) Z Z Z Z Z Z))
def p10u2d6:=f0 E 6 67 49 (N (q [0x3402315880001601,0x18ac40000d120c66,0x20000002c63b1005,0x864081a44802c080,0x90d304016040c015,0x360102008348100,0x810301a60800002,0x418b04002131181,0x4820000586036a1d,0x401c040340d8400,0xe0201a04016070c0,0xd420000589c30a1]) (q [0x10357088100e02,0xb20401608038090,0x4001038082ac1005,0x8100e184100200e0,0x203304008070c019,0x820010201c6ac1b0,0x810040f40800410,0x207b04002040c03,0xd820000988c0c610,0x446203080001,0x618072840000b0c0,0x696200000004d4f1]) (q [0x81e16d8002c1802,0x7a44014080103f0,0x2008038082581000,0x1bc0e02c88000027,0xe0aa84000081d819,0x420190201c2c8900,0x200e166480100e,0x90b304016190203,0xd120010203c2cc80,0x2c100f64802c0,0x80907b0400008010,0x5942000020602ca1]) (q [0x301e166c00001a08,0x34a8401a07010552,0x200803808c781d04,0x1c0415408000100,0x734f040200701059,0x2200b03808429100,0x1c301658803410,0x207a4401a080103,0xd02054040081f810,0x8081e1658002c2,0x207a440000b0c0,0x3d6200c038082c91]) (q [0x3,0x20f0b2e000010078,0x59b00000483c2cf0]) Z Z Z)
def p10u2d7:=f0 E 5 16 46 (q [0x3410073,0x4a04100103c2c900,0x300f0b2c00c010,0x3c2c90064080f0b2,0x20000403c2cc8010,0x120f0b3000803808,0x2c810100e180b206,0x40103c2c8002c10,0x207a040b020601e,0x81000000b352c40b,0x206034810000204,0x353040b008106281])
def p10u2d8:=f0 E 4 3 40 (q [0x80103c2c8040c0,0x3c2c80005810d481])
namespace Cp9u3d5
def R:=m9 B p9u3d5 (fun _=>none) 0 7
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p9u3d5 i n:=f4 jc ok
theorem a0:Q 0 [0x838104,0x10419100a202a900,0x9a0164052154154d,0x8180152029282829,0x326920a0c140a05]:=by decide +kernel
theorem a1:Q 8 [0x410,0x41145916920160a0,0xa140a0c4800a202a,0x9b4401141041041c,0x820820e054800b9,0x8059224a6884141]:=by decide +kernel
theorem a2:R 16 2 0x29b4050208208285=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d5
namespace Cp9u3d4
def R:=m9 B p9u3d4 p9u3d5 18 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p9u3d4 i n:=f4 Cp9u3d5.safe ok
theorem a0:Q 0 [0x41,0x4104101820c9502,0x820304106588104,0x10454082ab92b22c,0xd70221a166502224,0x8c9020c069050a9,0x2581905884360c20,0x900ef0120b108688,0x349048076000ac08,0xdd408104204a8420,0x8076941203108681,0xa41201d8001b8254,0x2569009082a86099,0x1b601b4a0a924a3e,0xe0f7dcb8fb9eb833]:=by decide +kernel
theorem a1:Q 8 [0x340608,0x20304074101901a6,0x2900ba981d85c090,0x712303b0db60417b,0x6c03d4c08b8120e2,0x46060c36c0ed9000,0x40102540488002,0x9102802ab420282,0x514100514116022,0x8ec1145141c28ba8,0x228145041052d252,0xa017511514454512,0x31601ea6920ee991,0x11300f02800516e0,0x2820814114100007]:=by decide +kernel
theorem a2:Q 16 [0x107482824c9050,0x70ba8300a819249b,0x1f9810753812490,0x4507603f81008a0e,0x41041a410410410,0x4194106614104104,0x1041041069141041,0x41a604d0208ac10,0x6020830360b9114b,0x28ca8ceb11a4a899,0x8a2db2766920ee98,0xcc490a8208140189,0x2352468208201003,0x4020a008201040a,0x965133144692a289,0x98a6da6926b2ca69]:=by decide +kernel
theorem a3:Q 24 [0x2607604838918,0x1c01db2db25a411a,0x80dd43545026a288,0xacb02f5144643477,0x2000cc0bc1068200,0x704a82050060415,0x13814405000ec00,0x20814104504096e0,0x64105881a46c0216,0x29013ac0832082c4,0xb201d848858a404,0xea4160881a4020e8,0xc42c52229444080,0x380040a08a0812d]:=by decide +kernel
theorem a4:Q 32 [0x34d968082898b03b,0x470410721a69919,0x10b304702a645494,0x6454024b21410410,0x4124104104104107,0xe082282083482083,0x850410416982083f,0x41a41d010582082,0x82c114104160834,0x80f0208381058a08,0xa28a08a08a282083,0x5045445045a60a0,0x820828820ca08208,0x2082082281a03040,0x6080e801901bc054,0x3645303b0241c48c,0xec01d817ecb3bb6]:=by decide +kernel
theorem a5:Q 40 [0x20,0x820b041041941141,0x41042b820824920,0xca083480f032820e,0x651752a40268059,0x82b924bc11f08f04,0xfc330019827820d0,0x45001c0005238028,0x10410410410412,0x4104104020828104,0x5241041041641041,0x28208208208a282,0x8208a282c104022,0xc041641041041060,0x20d2082080410410,0xe176509171285d8,0x23ec34c8edb0a0cc,0x820820820820834,0x82082c8208a08041]:=by decide +kernel
theorem a6:Q 48 [0x8208208,0x208208248208215c,0x1040208348201041,0x245270bb2848b894,0x2ed869803b0a0cd3,0x3b0241149181d06,0xec13f659ddb4c0,0xec09045246060c01,0xdb2db020820820d2,0x820d20c04104104,0x11410624a21608e1,0x2f34e08e7ae0ce20,0x14405817e12f03f8,0x23819e0cc1049d30,0x8c1982f828196291,0x6da212446488c88d]:=by decide +kernel
theorem a7:Q 56 [0x41041041,0x410410419402082,0xd208b0104104124,0x1041941041a45145,0x41a410410602083,0x81041045798a4b05,0xe60b4c1e5e19820e,0x41060af314960bc,0xc107e0bcf0cf4060,0x82030407400c819c,0x18a1b14c2e585272,0x245d82fe146999c0,0x1d05066c08320b10,0x2c8076121a8550d9,0x1604594114924127,0x6a600083a9c01c0e]:=by decide +kernel
theorem a8:Q 64 [0x20820820c14a78,0x24b04c7824b04970,0x660820820820e145,0x29e092c131e092c1,0x25923304104c7820,0x820820820820a041,0x41043f814540304,0x1041041641045008,0x2082080c11402082,0xa008300a0820820,0x820ca0822820822d,0xc104107020820832,0xe74160aad57b04f0,0x4f4512d24041c2dc,0x925e0ef823e7de19,0xe82eda02093a2041,0xd83b820e02c9b4c8,0xcd30774024823451,0x50140b9241bc5052]:=by decide +kernel
theorem a9:Q 72 [0x28140a0438,0xfe037811a15848f,0x8580822924a060a2,0xa04114502ec2ca81,0xc03d2942cd20a493,0x9828b85d45d8596,0x4d2667603f010410,0x4104104104104115,0x208203881041041,0x650411410410410,0x41c08208203558b9,0x90556abdb04f0208,0x20823b041040a082,0x820820104104114,0x5018208060208208,0x2080c10418082082,0x820820104110e2a,0x4104104182b8c12,0x582e3049608f7833]:=by decide +kernel
theorem a10:Q 80 [0x29b4,0x5020e29e4bcf197,0xc17f3ee0cc1049d3,0x1f056a41984782a,0x45b692446446c911,0x4107020820e04a7,0x822dc132e085705f,0x7866a0830285933e,0xc925e7de7de09f86,0x628040a12383987d,0x848e9f6003c05250,0x505432f0c7e79c11,0xc7dc198209385cab,0x6632e0c0659245b,0x602c82d32488c901,0x3a064d2414198cb9,0x263f077c23cfbc33]:=by decide +kernel
theorem a11:Q 88 [0x302a0270b328151,0x2076581060348292,0x50dc08b282492092,0xc0083a9c01c0ec0,0x83a9581249da9801,0xd80fe040228392ca,0x28a2ca288a89d984,0x7e53493596534820,0x8328208208208208,0x2083482010410668,0xa42a82a829e38f3,0xce08e3ee0ce20850,0xa28fb84bcf38fb81,0x9e0ce6c0c00a99c6,0x4bcf0a7c23cfb833]:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp9u3d4
namespace Cp9u3d3
def R:=m9 B p9u3d3 p9u3d4 96 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p9u3d3 i n:=f4 Cp9u3d4.safe ok
theorem a0:Q 0 [0x6144342,0x50038a224285a0a2,0xc168a825937a5f93,0x43cfbdebcfbd0800,0x2a900742d400491a,0x10590468411a1265,0x76cbb74686fb63ec,0xecd9870b2210d824,0x52007533ef367279,0x7bd79379f7867809,0x1086882486a9003a,0x99f79b393cbdebc9,0xbd39f0ce09108681,0x22911533ef367279,0x7bd7937a73e198a1,0x44451050a0a2c168,0xa964de9ae4d0f3ef,0x7af3f7d0a5a400ea,0x1aa22a2813511516,0x5144744648fb7ef8,0xb67e5f2f1d9e3b3c,0x46628a28a28a02a0,0x5145145400ec5145,0xa050284aaed5a,0x1babb57668bf7561]:=by decide +kernel
theorem a1:Q 8 [0x2082082083282030,0x4192a04104106901,0xa0c101820c408208,0x2c16082c160fc115,0x1b48328328208a81,0x941a602d11411451,0x4362aac5140a050d,0x80d8b48ae8ba8a43,0x140a800d8ba8a1b1,0x5561d15569114360,0x54280d8b280d8b28,0xd80d8a28a2ea286,0xc5558a2821e01b14,0x628a2c0c5558a28,0x6c7a206280c50d8a,0xab0e92036280c50d,0x8a1b0e8a6b0480d8,0xa0b02b14164a40cc,0xbc12ecd16641826,0x4092488082050653,0xb037c86572541040,0x3068018564a006,0x8da5060068dd41a0,0xd0a85602f06a641a,0x8d66106810208409,0x5084100ed234d755,0x4e6b207cd66161b,0xa6e26b26b26817e5,0x101e6a26e2ae2ae6,0xd967206602e01766,0x8b320c1120492412,0x82050653b0af219,0x5c95041012499254,0x5a55101f1476585,0x2a97aa7288712339,0x44325405a75115c7,0x4270a7602c915924,0x92ea21c05c463b11]:=by decide +kernel
theorem a2:Q 16 [0x17120,0x8a48167a0fa09175,0x4555922ea2e048d,0x40a032412490dfb1,0x20904904944ac482,0x2e243ba179c4af41,0x17d257bea2411492,0x437a25124942826b,0x1490ae4928944026,0xb14983924505a249,0x249411e27520420c,0xe015424080165190,0x500d4452817c556a,0x4084002081410401,0x45145175155628a0,0x3711028a28b286d4,0x62aac51441a8a286,0xc5558a15c5260145,0xd75cd8aabdaaa35d,0x70a051a594000053,0x9c427a0951680150,0xa209516aa5303128,0x2384a8b74b28406b,0x2e1b5952a8d54a62,0x8a28a28a28a1d835,0x140628a2ea28a288,0x76036fe280c5155,0x6ab143628246a031,0x450281dda051a8b4,0xe158b4820820820d,0x228228348208ba82,0x50d8208a0804504,0xbab07d59b90c472,0xb1f961818ac51451,0x45166a80a0314514,0x5d6202ea28a10144,0x540b4bad7c86c1dd,0x1186f1f84e10d83f]:=by decide +kernel
theorem a3:Q 24 [0x53482,0xe99699690dd22be5,0x9699453d38f3282c,0x560ba4260b965099,0xec56139586924532,0x4a88a88eb114aa35,0xaa7d5145394692f3,0x46b8884c4faa604d,0x524a2510e0972719,0x223194517118cc84,0xcc1b8c84c4fe9910,0xdc319d19f66c673a,0x4f6339d306c964e,0x4924a339c4e0de09,0xe09e0986c1fe4704,0xf6b2e0984c43e445,0x504ba151510a928a,0x22a892045150145,0x8077208f4a48cc46,0xc8ca4912a246286a,0x552f54514351a4a8,0xb954442621d2369,0x8492a1a4eb240d82,0xe1b0d44a62c17417,0x504555c175160835,0x280e4da6118329d,0x26c64d8886c06080,0xe82032034c5272a4,0x27611ca707f9b10d,0xec61ba6c653a69b1,0x86e11ce490ef099b,0x1819f63a5d8ec65c,0x1edb1ccec7109f99,0x14514362aac51451,0x40a1b01b16915117,0x514517916201b155,0x1556286c50d8aab8,0x13143628bb1c46a2,0x82e0a0362ca03711]:=by decide +kernel
theorem a4:Q 32 [0x82082082082282c,0x208208348280208,0x208a010450503abe,0xfd5e61b60faa8e57,0xee8c208208301069,0x4104107020ca082,0x2820822b6f15df8a,0xc9c5158a15c17d93,0x920824ca2e58904,0x5f7d5b0a2a190a0a,0xac9245f920a25124,0x1a50228a492282d2,0x24916e94aa943b48,0xe0da9633af0d2ae3,0x2ec6754b28a28ca3,0x7288a8a228dcb256,0x33b19233198cc659,0x52aa52291c2dd4b2,0x59533026a946d296,0x51450d46e5144543,0x53b34b94376b24d6,0x586c35929820820c,0xa082082082082082,0x820820820aac105,0xb7820820d20834e2,0x410454282c104124,0x57820820820ca0d2,0x8328328348a0820,0x82ab06995f783482,0xe1069d1b80aac16d,0xe0820d20d3810556,0xca2eb99818ac1a4,0x1976d2e229c19642,0x669a605ca706e524,0xcd36336319ccce71,0x20b26609920bcc92,0xbdb4b8260b15e74,0x17827a5ccea42683]:=by decide +kernel
theorem a5:Q 40 [0x811a008,0x1040d812a1082445,0x26456c9cd187111b,0x2bb66182406210d0,0x3482403bcc5f5ac9,0x79e11e19fa73e198,0x201408808c810603,0x482854b36fd6b25e,0x78578479fbe84598,0x67a1519961629019,0x50208a49289c08a2,0xa105145999c2ca96,0x9b0c788d0003704a,0x84ad201210550c13,0x236c036922c5f971,0xa227c3b88d17da23,0x3041041041041a45,0x69041041a507410,0x41050208295552d4,0xe7ac3c88e515cb09,0xe10003704152002,0x420aa182575db049,0x17dfcd6746bf86f1,0x1a331d16580044ca,0x85a04482a82ab20,0x828aa55548d461e4,0xe6888c262b461761]:=by decide +kernel
theorem a6:Q 48 [0x5,0x43a006b107413a2d,0x10c00d7a83a886,0x2d0e801a247fa745,0xa8d6077a443a895c,0x80da753a00015003,0x539c47ba08002575,0x46006a209501d003,0xc4a1de104ab28b00,0x34aeb82572a96044,0x342cca0444811920,0x4180d20a1524b0bf,0xce325e78578479f7,0xa1241045986fa251,0x985c2c52032a1492,0x54250a2a10514599,0x9c2ca969b0e788dc,0xc82c421b0610480,0x7798be7192f3c23c,0x37f3ef0cf0120b10,0x868834904807798b,0xe719347f08f0d7d3,0x9f0cc0015811ba81,0x2084095084100ed,0x2658bb2e345e61fc,0x46cbed919a9552b9,0x48e62ea58c84d8ba,0xa6321315a5945146,0x51b944545114ee59,0x2b19d8c9198cb28b]:=by decide +kernel
theorem a7:Q 56 [0x41041960208,0x2082083010410650,0x60208228ee407511,0xea4b0db4e511ca23,0x21e33041041a4194,0x1c0820820820ca48,0x20832e0410450ded,0x836238192c36d305,0x88c162320e330410,0x41a41065041c0820,0x820820ca48381041,0x176c1b11c0e661b6,0x982c460b118ff658,0x20820820820d2082,0xca08208285118a4,0xb148f8ad304460fa,0xe37714514514523e,0x28b0503b140628a2,0x8a28b0503b140628,0xa28ec583b9451407,0x48a2c40762917900,0xec5a476838c8ec41,0xa0541003895112a0,0x5b26d308c194cda4,0xd8886c06080e8019,0x3980a86c8a427611,0xca710f9b186e9b19,0x4e9a6c61b84739c4,0x9241e6c6377d2ec7,0x11efb1d2ed99c517,0xb1d8e64624124902,0x7a0fa090a820064a,0x54129502d2418892,0x47f920124905124a]:=by decide +kernel
theorem a8:Q 64 [0x271229,0x24a27020fa2fab42,0x41698a09ac124924,0xa7824826b4094714,0x9249f922e047f138,0xc27927124c27138e,0x98e24660e2452494,0x83e8bea241a4505,0x564834824834a040,0x78514924504c2762,0x6124c25248a1dcc5,0x3e288a3625572877,0x3d8919ca36290344,0xde04d231548c2662,0x9d253b1188c1dd31,0x9888208203040608,0x208251c10450080c,0x1018208208208a01,0x180c1941018203a,0x4f6080d00c760820,0x8228b40608302040,0x60a42e249fa00822,0xa645482488a0aac1,0x25426e0820a888a8,0x203b0954b1292552,0x41041a410556083,0x482083482080c940,0x82082d3041558208,0x208209ac10691702,0x820820826b04114,0x1041a41041045041,0x416982ab0497820,0x9ac1a49c09ac1558,0x20820826b0691410,0x55609acd649c1358,0x2ab16a7826b04106,0x535e0c1358a4826b,0x65241358b030466,0x820d20aac104d66,0xb24e0820822a0557,0x4c5705560820820d,0x208a0834cb830556,0xd2038a834820834,0x8348a4820c069141]:=by decide +kernel
theorem a9:Q 72 [0x25a432ea18f50d51,0x409a8a22b2c5dd45,0x1190d1dc861cbfe2,0x4b27e49f111e3b3c,0x4660820820832820,0xa041041041341408,0x20820a0082820436,0x57d98ae1b5182d46,0xbd9ab0800cc5dc1,0x682000704a82050,0x22ae9b689ba1192,0x15d16f10820a2724,0x45065d1107020b48,0xdc2e172d30a4e44c,0x176c70b86bb63333,0xb6d8e9b68cec3304,0x1041041041a41065,0x41a410410582080,0xfd408208208259c1,0x410410402082810,0x45f41041a4155820,0x820d20d2080c5041,0xa41a4104b3834820,0x398a055609570650,0x698a83c820832820,0x31510c1a41a64159,0x9c820820b3595f05,0x56082082082c1141,0x6906504104ab820,0x831020b95860aac1,0x94071504160820ca,0xca282d3a0830116,0x1d14a342482746,0xa1d0aa1122184e8d,0x5221d52875222941,0x3a036827406d3a9d]:=by decide +kernel
theorem a10:Q 80 [0x20820b05560820,0x82082c1a45041118,0x32820826fc104160,0x99ff7d0556082c16,0x5fc10582ab25d041,0x60820ca0b61820b2,0x5d05820b06524105,0x8a1b24e3c06020ca,0x6604032230100cc2,0x3c4b25a7847847bd,0x7866015110418015,0xa23411414b08f36c,0x969e11e11ef5e849,0x149252de8bea5091,0x4104924db92a0229,0x248a80ec12ac2402,0x4c4895543512acc0,0xec090712303b0076,0x2efb2ceed8937fe9,0x2c929e487724d7cc,0xec090712303803b,0x65b624b3fb3324db,0x921bc934e000a874,0xd635e82745a002,0x1801af50ec2218b4,0x3a0068934e95353a,0x2d46b05bd221d242,0xe406d3a9d0000040,0x8d012a000919f44b,0x433451e08d06749b]:=by decide +kernel
theorem a11:Q 88 [0x2082082c10406082,0x820820a02822b87,0x17c60c5705e60bcc,0x1a1c87006529432f,0x10528015b446822,0x829258479b64b4f0,0x8f08f7af42000aa4,0x65d04c8012411a16,0x4a8411a1049911b2,0xdb45a62311b3b366,0x1d1020ca64070321,0x97808045c23c4b25,0xa7847847bd786608,0x249389118a0ca083,0x8907020b59980e17,0x2530a4e489141d2e,0x1501d8cac065c01d,0x12caa86acae90020,0xca6407006432f010,0xc98478964b4f08f,0x8f7af0cf406080c,0x101d003218f80a86,0xc8b1d7c4b2497e0f,0xf8ef820fa4e24462,0x832e24eb838105ac,0xce172d30a4e44922,0xec61f0b86bb63333,0xb6c74db63a33b1cf]:=by decide +kernel
theorem a12:Q 96 [0x1,0x41a4104104f78a0,0x82082082082080c1,0x801041045808b08b,0xe305e60b4c179834,0x32610410413de083,0x48208baa04106904,0x1045041041a41c81,0x4506034eb0ebe37,0x9b3795a72d0d1841,0x49041041a410410,0x4f78208b8115e629,0x2c169823305e60f2,0xc919820824820820,0xd208348a08209ef0,0x4117022bcc52582d,0x304fb8347c1e5923,0x3041041813408208,0x208228208279c104,0x50410459233abcf5,0x2592f69caf395e68,0x8cc10413de083482,0x9e707404160820b,0x410450410583810,0x41141c082de6f381,0x92cd6f33592735f2,0xc6633041041041a4,0x1045008208208228,0x410411410411620,0x4063b70f4f8e98af,0x2bce9a1ab08a28a0,0x8a08a08a282282c5,0x141169141c12c5a9,0xe2d1f15f70662947]:=by decide +kernel
theorem a13:Q 104 [0x104104,0x16082082082080c1,0x141041808b21c5b5,0x82f305a60bcc1a19,0x30a5946544692a28,0x998a642fb4d248cc,0xa6909a1fc49653da,0x61313e137da233d3,0x2da020a262c0820e,0xc85c1da49a644964,0xfe92c941e493f279,0x604c85c50150004a,0x840218105428e690,0x3a26e4b274fb1082,0xb1283d040105208d,0x40104125440e0a06,0x908d14502a005c4a,0x48d492a91a93a920,0x82050062491491b0,0xffc25c19e23f04bc,0x4da6ee28a12228b4,0x5005080a00b21873,0x90e22f02fc11f136,0x28a28a28b6c4c814,0x5145b45880ba8146,0x28155622aec2433,0x9bad37610983f761]:=by decide +kernel
theorem a14:Q 112 [0x8208213041041,0x410410183003811,0x4e60dac1b582db06,0xd60cd7d0820d2082,0xd20c408208348a8,0x1051b820c2410641,0x60ef571ca4b2592e,0x571ca4be46608348,0x20820d20822a0418,0x81041061208320b0,0x77acce5b5cce672d,0x679667cb2c104148,0xe0820b04147e0e80,0x820820a370458084,0xc1c13041076098a0,0xb8ddf92c971b7ff1,0xb25c6db3e2330410,0x41051b8208208203,0x41403041041028a,0x7304e60a2f05b60b,0xbf04e62104104104,0x1c636ffc1041a410,0x18a8104104145e08,0x3482031502ab9410,0x4105d0dc48820820,0x3559281a41a51418,0xa08a3b88a289c155,0x82ab041041041065,0x6914105e60aac15,0x583283282d0f82ab,0xd1b98820b2704104,0xff820bc082083283,0x2e219ac194196561,0xe065d8ec41041041,0x41a4114020820b0,0x4100822bcc52582d,0x304660bcc1e59233]:=by decide +kernel
theorem a15:Q 120 [0xa28140a00b45028,0x15002815402814d7,0xe688cd85d15f273,0x357628a28a2d1400,0x286c5143a2a06814,0xa050280c9cc8709,0xc46438591590e47,0x820820d208208291,0xc104104104104101,0x830020e041d05718,0x3e305c60b6c17183,0x2ff420834820a470,0x41018208a8104104,0x1a41150208348390,0x20c8c8a0ea7397c6,0xe360f2b6e576ecc2,0x820820820e04105,0x238208b11a2b8c12,0x5824b04960b8c16c,0xf866082082082082,0x820bc0820a47041,0x16254571824b0496,0x92c17182d9f0cc1,0x69041881041041a,0x4115020a3f041981,0x64166ae394964b2,0x5cae39496c8cc104,0x1041041c082084c1,0x4550d15c6092c12,0x5824b06d60b67c33]:=by decide +kernel
theorem a16:Q 128 [0x949,0x195145098a22a236,0x28cac95924664099,0xcf18537b5f0988c2,0x6bb661000811baa3,0x401021d8420412a2,0x446049915b273461,0xc446cc2caec10410,0x4104104104101830,0x208a01398321c14,0xce088c16de0a6f42,0x820820820820ca0,0xd22820820aad5608,0x3282d2f820d2abd0,0x1041041a4105e041,0x4101aac5cc83483,0x4ca83c0ec7320820,0x8208208348a0820c,0x9a041041808208b,0xd92599ca97cb388,0xe57df2d574596082,0x820820aa0a00820,0x8208228041041408,0x208a3540a2e1cd69,0x5cd657cd6fbcd6bb,0x5610415410410410,0x502080c140820820,0x8a09cc184149e095,0x705b78323c420820,0x82c1041041041608,0xc16831410410410,0x527820d209b102ab,0x55820820d2ab8082,0x8203558a0b4e834,0x83482d0701143711]:=by decide +kernel
theorem a17:Q 136 [0x41274cb1c15a9066,0x57e0a916da491191,0x1b244738c979e51f,0x8c3e7d820820b041,0x9410411410410410,0x557824920ca0e065,0x41c0cb819416efd,0x93bcc1701c165fc1,0x6fdd5b8cc1041041,0x590411402082082,0x304500820828020,0xc02823b4ae3bf1d2,0xa309b07a576ec2a0,0x834932af251be42f,0x943e2ef9538a28b3,0x2a71451d8a28228b,0x851450a7c5140123,0xc1cc3ec3ec16f25f,0x6214b494a8a5d445,0x451151448c5943a9,0xa483ba644547c07c,0x5ffa0f79e223c767,0x88cc4ca1c0a00145,0xb80a082050450400,0x9fd24f48bd207423,0x24569f621041d200,0x6124c00e4a822a06,0x2926d1925c7ec24a,0x77244648bf2537a1]:=by decide +kernel
theorem a18:Q 144 [0x5110,0x2000e00102822820,0x4b7267d6b25e7847,0x8579f7a190440d20,0x1074062154364596,0xfe259233c23c33f2,0x6f0cc10410410410,0x69141041041a604d,0x20aaf04180820c0,0xd82e446571ca87cd,0xf88e562f2bed119a,0x5944cc511a4a8a26,0x629b69a49acb29a4,0x2697f1b59b76984e,0xbf84e63a2cb00037,0x4a8009082a46082,0xa8d1daca9f64917d,0xf24b45f66bc468be,0xd1198001b820aa00,0x1210548c11a3b5b6,0x491aafcccd198e69,0xc468cc74597054a2,0x5163c48f8f7c5af0,0xcbc00f100a28afe2,0x3fc79e297863e2cf]:=by decide +kernel
theorem a19:Q 152 [0x18107538124,0x904507658f81008a,0xe25c7ebcc91192b,0xdc962e4bef0cf020,0xc82c40b201d8486a,0x15436458e3e25927,0xdf08f0d7c9bc3300,0x560468ec0810420,0x412a1459ea24cbed,0x925a2f33be2365f6,0xc8cf020ea5604927,0x6a6007658f81008a,0xe25c7ebcc911927,0x1c962e4bef0cd2ca,0x28a2ca288a89d995,0xfe5349359653484d,0xc78bcceb88c26c5c,0x26fb646608208208,0xc10411502082082,0xb06204194104504,0x104506505b0735b3,0x705e47058ac16c7d,0x9854aa95ca472ef5,0x2c6426b9d5296514,0x51946e514454453b,0x32b7ca33b19232cc,0x3198cb28b041041a,0x4104104104194106,0x61410417182f3044,0x60adf058b82fbc33]:=by decide +kernel
theorem a20:R 160 4 (p [0x18105,0x45ae051014003b00,0x8205041141025b9,0x3be7192f3c23c2bc,0xfbd0e0545ae16650,0x2a240ecb020c0690,0x524a1b937e7192f3,0xc23cfb0410419410,0x4060822ea81041a4,0x104115020832822e,0x41141141a756bfa,0xb070db3794472b1f,0x5ff0e0641620691b,0x88550d9165ef896,0x48cf08f0dfc9bc33])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20))))))
end Cp9u3d3
namespace Cp9u3d2
def R:=m9 B p9u3d2 p9u3d3 164 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p9u3d2 i n:=f4 Cp9u3d3.safe ok
theorem a0:Q 0 [0x3,0x5d4361b0d88f559f,0xdeae83be2e8af54,0x186f50ddcf559f0d,0xeaea4ddb9ea830d8,0x8f556f81837ea434,0x9bb73d5cbc37730d,0xb87bab30dc4dd0db,0xb730db0dd1586e26,0xcb28a20cec84cc6c,0x82f98c15c26c84e1,0xa5c2ca2f964b6c84,0xcc6cc2c26c84cc6c,0xc2c13d261331f22b,0xc411d9c616616138,0x996c565b44b6b345,0x66138984d8613598,0x4cf628a28a1b16d1,0xd8805e0514517514,0x51d8b6ea53100a28,0xa2ea2da091a8a050,0x28373207e06e0d17,0x502babb7575c8743,0x7766eaedf6a7eec2,0x2d068b42b3516a34,0xd298b41a0d0a8560,0x178351aca641a040,0x8210208d0a72a24c,0xbed94db2dbe8d0d3,0x7eb65f6cc269aeaa,0x4e6b28b35d37135,0x93593407f965d651,0x6eb38807b38b2cbe,0xdf663587e5f2dcdf,0xd6637d98c6628a28,0xa28a2ea2da200f81,0x45145d4514762dba,0x94c4028b6da091a8,0xa050283700b8345d,0x40aeaedd5d721d0d,0xdf5babb7da9fbb08,0x2d0a804841d405a,0xd03d08204ea2d4e,0x9a53169211a6a743,0xa8944a5caedd6def,0xcbef9a1aedfbf953,0xfe6114514517516d,0x145139c403c0a28a,0x2ea1b00716d17514,0x4028a1b16d145c48,0xd451a9a53175daaa,0x519d4dbabaf43a1,0xbbb377665b617761]:=by decide +kernel
theorem a1:Q 8 [0x1249604fd9a0,0x711c43df4dc86e18,0x8e09c462a7c96c73,0x24e3af4c938ebc93,0x8cfaf38a9fa060b8,0x9ce7179ec6361df2,0x5dcc6e19ccbf3d03,0xf551fd9ef31d7839,0xfd2de81ed704f131,0xec6060ffb9ccec70,0x4f131ec710dfc13e,0x4c7b1249223d2921,0xbc1ae5b0cf27128c,0xc31f62496f324e2,0x4b7a524379264e25,0x1c9324b799244792,0x64c0fd0bff42df7b,0xce49925bc15e486c,0x171324365b0a724b,0x6482c944b66325d0,0x5c4c90d921b2426e,0x98c92d86e264a24a,0x2496c909925b4427,0xc909a2b304104105,0x8203a410450dc041,0x65041a4101ca830,0x4116020832820304,0x1608b01045041941,0x18bae655298a086,0xd5fc36a4f035570d,0x88c362b05a9f833c,0x22ca2d2286c50d8a,0x1b16514362d28da4,0x514514514203b140,0x7aa0c51450d8b10d,0x45018a28146a2ca0,0x51a8b4bab1eea939,0xd55dd1186d4fc27,0x86c574d20ba65a7,0x5a4374b0c372ca11,0xf4eb4bb0305d21ba,0x5d05eb2bb2b1fa93,0xaa3aab83b88e96a7,0xf4b84562b0410410,0x410650406082286e,0x20832820d2080e5,0x418208b010180c10,0x5822920822820ca0,0x80c5d72a2821b57f,0xda93c0d55c36230,0xd84b82d4fc13e101,0x80c06034182c0748,0xc3611ea80c066b0,0x1d203adf2430580c,0x3610ee82c161b218,0x6d1cdabfab7a93e6,0xd55c1bc478353f04,0x7845145145145166,0xa86a280c51451451,0x6203b14061b418a2,0x8a1b0d8438a8da45,0x1421a8b28146a2d2,0x4357f9dc4390de64,0x369c0df78c30307f]:=by decide +kernel
theorem a2:Q 16 [0x53482e,0x99699690dd2c3765,0x9699455e94487282,0xc174a20b96565162,0xfe8cac7e738610c7,0x11d2c574b5dc30e4,0xcc2ee017668b320,0xc112049241208205,0x653b0b7e432b92a,0x8201222e4dafd79,0x92232459c97d8000,0x615009082a400183,0x40f4208132801a76,0x941801a7436484ea,0x229e13a15241212e,0x583dd76be457cbcc,0x2fda7ca9ff30a493,0x24a80b4aa22bf147,0x651574aa5ea9ca21,0xc48ce510c950169d,0x4453e3a131474ec0,0x59226e4924ba8870,0x17118ec47110f49b,0x8f10ef0b711e2fb0,0x224504a8b4002,0x2411a2d74a602953,0xa9d4451c22504a8d,0x504eba9546f30bac,0xe7cc3cb4f115f2bb,0x21c20820820ca080,0xc104104505c44104,0x1941627e080c1941,0x4116020b0406082,0x89b824c06597060,0x80f4ba820e941970,0x21b58f0daefaa3bc,0xc362b0d85382d85c,0xb70c05c966331244,0xbe02f06c174b8c84,0xc49f46e4b918dc31,0x99587213306e33a6,0x46338271926681ce,0x76337319d8c6706c,0x90d9309463b82649,0x6f06f6b8261331e0,0x986c5791cce09e09,0xe0984c47f04d131c,0xb29ae505d2e56182,0xe505d2e561c0e511,0x70582e972b0782c4,0x3e505c32b0cb6130,0x5b8b9ad63cd729af,0x72e0e366b05b8b8,0x2dc3c36c7f1bc5ac,0x78ac178305b0e360,0xb8dd2c41c3fc174b]:=by decide +kernel
theorem a3:Q 24 [0x410406,0xca0820820b04124,0x104060d208208208,0x3e82082e94182032,0x5904060d34820b05,0x8f78248208229248,0x30311b4bb6e06d38,0x1b4cd6d335bf78e3,0xc2030180c068305c,0xa3ef480d10180c06,0x6b35d203adf20305,0x82c7bd10182c1703,0x75147362356f6de6,0xda62311e0c4637f0,0x8208203040608208,0x23ce082810406080,0xc104104105020ca0,0x80c101d35b040608,0x2080c1403a410504,0x876231db6c763be3,0xb6988c474ecd5fda,0xaabaeba23550688e,0xb8e7a2aa30aa5375,0x57566aa0d149a2aa,0x2b354a6e88d585f2,0x38fc8dfaa8acd5fd,0xa313746dd131bb5b,0x45d44c6edcd159a2,0x7b25206619f04bb3,0x4599060990249220,0x20814194ec35f90c,0xae4a82080489792e,0x3f5e6488c91a725f,0x60060d0030ac9400,0xd1b4a0c00d1ba834,0x1a150ac19f06a641,0xa8d645fc1a040821,0x254210403b49915,0xb224ecb8d17986b8,0x8d97db309a6baa8c,0xb9ac8c79ac8bfb0d,0xd371359359345df9,0x4457cd44dc55c55c,0xdb2c8c3a9b98dc61,0xeef30cf1198df663,0x19894521d0e8744a,0xa546b22fe9114800,0x2482345aa94c0893,0xa12a2d4104a8d504,0x69a9546a30a273e6,0x144461315a2bb761]:=by decide +kernel
theorem a4:Q 32 [0x2a00,0x6a73893fa0800257,0x49dc00d4412a03a0,0x78944de104ab28b,0x34aeb82572a922,0x49e8b6c87c81d111,0x96c29d1d9bb0a05a,0xa572b948f22343b0,0x5f0e1af133cc5531,0x135c28d44f692450,0xee68a228d88a5522,0x8773d9ca88a36729,0x581b48c09a1dc455,0xe1a75111c5114e92,0x5b4ec46331188c45,0x93dc451869a69c1d,0x2b3e6b05cb4cb83a,0x50703a6911d2c394,0x97e5257a65c1d3fb,0x49a32b8b9ac93e5a,0x5d2b3f8b239ac472,0xd26ba5d2acf03e49,0x1e5c1cac3c6581e2,0xf185254a45728770,0x923f8a728d88a755,0x2a94eb43b9638a3a,0xd1b114aae6969a1d,0xd3f38a9fe91bce71,0x22f54ce65f9a3692,0x278d2e887e628771,0x15477d3bcace2893,0x443f4b6887398cce,0x623cace22cace23c,0xc34d34b4e959f948,0x5c83e5a6586941ea,0x8d3f3a567e554f96,0x997e74a0f5a65817,0xa481e589d2b3fab3,0xbd3f396996274b27,0xb4bf32fce561e32f,0xcf556f96104060d2,0x80c1941a6941820,0x38c8203069069065,0x65069941941a662,0xd20820820830104,0x1065060208228ee4,0x7511ea23d5b61b6,0x9ca2397d63af0d34,0x82e5947fe9c6905d,0x32d32d38d3282c16,0x3ef4e23cf2cbae6f,0x1c651188ee64b69b,0x4e262389fac73c66,0x92526312018ed292,0x28ca83b40384c454,0x5194038a29aec648,0xcca4262309b6f169,0x96c4613d9a30a223]:=by decide +kernel
theorem a5:Q 40 [0x1,0xd50b9d0488b40003,0x35506a20950150,0x344a7420a9cc97b,0x977a6400c5a03410,0x49111a2dbe5a6888,0xc46234766ec220d0,0x2a0801c4a889502d,0x93698b9c194cda4d,0x8886c06080e80193,0x980a86c8b16fe267,0xcdb2485f06be4dc8,0x4ec5af29c59f3630,0xdd36329d34d8c371,0x5bce712494fcd8c2,0x87d2ec7127fd8e97,0x6cce28bd8ec73258,0xe57e5b2591f90796,0xc33cb6e6e0001d00,0x35314000a8510468,0xb4044a742545a820,0x2d01a095d8a551a8,0xc289cf98511196c5,0x68aedd840002a006,0xa15ba0800006006a,0xa0d4412a1129d0a9,0x16aa7157a6400c5a,0x341049111a2dbe5,0xa6888c462347d6ec,0x23120924813d07d0,0x48541003252a094a,0x816920c449252e48,0x492414492bd25fb,0x1b6fd2a7f48dfd0b,0xff576000a87400d6,0x29f413a2d0010c00,0xd7a83a8862d0e801,0xa24a5d3a2d46b04d,0xe910ea25720369d4,0xef24aeeb6df245e1,0x6e0dfc9478a28b68,0xb68a28a28050e051,0x6d16d145145000a2,0xdbaa645b45a6cac5,0xb45b45b40168a050,0x2814dfd9adb36134,0x89d511857b979abb]:=by decide +kernel
theorem a6:Q 48 [0x246,0xae82345a0009208d,0x1683400d24681680,0xd041046c34f46a34,0xd29b30b2db661447,0x7c39dcbd95d9bfb1,0x4514514517516d89,0x1028a28a28a3bb4a,0x62db10145143ae87,0x53a036e9a38a1517,0x5048142a28ec0a43,0x86767321c2436990,0xe1c41fc86bb04104,0x60304132f041147,0x6010182080c10180,0xd060820822820820,0x822820d20ca67e66,0xe0d2080c51d87410,0x45081018ee11df8e,0x969d30bcd55e9a19,0xe104060d2080c10,0x1834d28304070268,0xd06906904cbc1a41,0xa650650691754c82,0x8208208a08209ac,0x1045041045901a75,0x79eb0ebe321769ca,0xf396868c34d264f4,0xca63f484d935d32d,0x32d303a653598b9a,0xe930735cb2ea1309,0xcb8379b93dcc9641,0xed389bce27cb198c,0xc104101820304104,0x1359acc5c1045008,0xc0661e080c10182,0x82082282080e956,0x70406990406080e9,0x411410411494080,0xc76b4e3bf1d2f3a4,0x81d53de74d0e1845,0x14514514c1c51420,0x3b140628a28a28a1,0x1d8a03145145403,0x1d8a2e4076297fc1,0x4760762d23b41aad,0x4eaf8f567779aa3e,0xafb6611d91380000,0x1837409a08000066,0xd6c00f441054801a,0x2504152006865416,0x9d4ef2b4eebf1f2d,0x3e618dbcf9a190e1]:=by decide +kernel
theorem a7:Q 56 [0x80,0xc1a4104104106904,0x115020304060d34a,0xc101c09a341041a,0x6506994ebc115020,0x820cf41064141d4e,0x72dae5b5b6db72da,0xe56f775c20301a0c,0x603a693b7a4063b,0x340603a693af1d9b,0x49cfd20364874cb8,0xe23b64a7c339b0ce,0x6db6db8d49d86738,0x5c2082080c101820,0x820e31b3a7041140,0x203040608208209c,0xf822805da591c101,0xa759418203069a41,0x507410490283c9c,0xce7e3e4e5f96db4f,0xaeff2baeec292453,0x24a88a88a551ad53,0xea8a29ca34938746,0xb92a46221337754c,0x24dbc950d5c9c648,0xcc462319451789c7,0xa4c9647ed3c43df1,0xe582082082030406,0x8270e0822804060,0x8203040603418208,0x208a010410451d8b,0x41a4137f06904062,0xd0182092102031dc,0x23bf1d2d3a6179aa,0xbd34321c29201a64,0x95123144806a9f54,0x5144480d00e234a0,0xd00e33ac24950992,0x331188c4716a749d,0xaf17991bb4f179e3,0x43e6134d74d45937,0x764d64d2990cdc79,0x64d3db26a26ce8ba,0xcba884c26e9a3b28,0x341e2e1319cc8bda,0x61deaaf8b7da2e10,0x4018936f0282080a,0x800501d0080c1041,0x242367042740468a,0x35080b89006aa147,0x346be887fd547543]:=by decide +kernel
theorem a8:Q 64 [0x4104166,0xb4170406082c1041,0x4114104060ca082,0x820a07828020ba6,0xb6080d32082c1965,0x41408208a0b01b4,0x9ace70ad39ad01c,0xd649e6b58f35a6dd,0x8410410582030416,0x8208208a0101832,0x8208208243050065,0x4160d2080c10410,0x502c76082280da04,0xd67375ad39ae1358,0x8cd6afe6b5dbb080,0x2059a7b0035104e,0x8d405c8374443088,0x63548805a0827406,0xd220068674169d4e,0xf27375c27f223e61,0x8dac7f2bb7610dea,0x1bd5d3ffd5d35dd4,0x37a90f564d219fbe,0xae86dd0dba1b7436,0xe86f16738569c91c,0x470c38b15e2d7608,0x2030406030413df0,0x4114020820304060,0x82080c114020820a,0xe8348329f79f383,0x4820314763534a60,0x82481411d9ce9f1d,0x2dba4e6e3527a575,0xdd84101834820304,0x60d34a0c101c09a,0x341a41a413df0590,0x69941941a45d5320,0x820820d208a81071,0x41981064141d5c7,0xab8e5f1b6db72b8e,0x56df661a693d7665,0x3cfa426c9e3e32d3,0x29dbd3af2138d9d3,0xc6e909c6e5942613,0xd6571b8c964b2592,0xd81dc6c0eb0e6319,0x8208208203040608,0x278e082280406030,0x41040608a0104105,0x741a413bf069040,0x628ec0ed52982092,0x5047673a7c74b6e,0x939dad49e95d7761]:=by decide +kernel
theorem a9:Q 72 [0x14,0xe71457412a2d002a,0x14412a2d54a60625,0x22784a8b74b28406,0xb2e1b5952a8d54a6,0x8a03a272e6bef344,0x465b15a3b3761003,0xa000c00dd41ac820,0x7400d7a88610d5,0x4132036a9242688,0xe87e9100301b05a0,0x480da5c9cdd70f22,0x3e6112f57fe576ec,0x2a554a35239d52c6,0x593da01c6754b28a,0x28ca3728a22a228d,0x9b1ca33b19233196,0x50de33190988384d,0xc78c24ce23098938,0x4d36cc228a28a2ea,0x1b14362da2620514,0x514762da2ea28805,0x14362da28a0901b1,0x7322ea1516d02814,0xaec2e9cc870bb0b,0xa232d8add5d8ba8b,0xa8a1b1436286c5d4,0x2ae8751aca1b8745,0xd45145141b694c5b,0x42028a28745b6201,0xb142a2ea05028545,0x1d815d85d3990e17,0x446ec21315babb04,0x1040608203040603,0x418208208a082030,0x1820820305004104,0x1408348285e0d208,0xd321d0411406d03,0x49ce986911d3088b,0xabfd2bb761069069,0x410410410411410,0x4060ca0d34a0c101,0xcc51a0820d32834c,0xa83e0c4082083010,0x41161b0194e72a13,0xcad4e4be239583e5,0x5df3080c060301cb,0x4d20341b2030180e,0x9a507d9c59b4a07d,0x20364874cba90cfd,0xd965867361c24ae2,0x310f57f61b57a2e1]:=by decide +kernel
theorem a10:Q 80 [0x2896,0xe82545a005428823,0x69418b400180d129,0xd095a50411a3b433,0x2354aa35185139f3,0xa2231670974576e,0xc29244a8918a1a95,0x4bd51450d4692a02,0xe551109a53a46d30,0x9254349d6481b05c,0x361a894f142749da,0xf179953b4f115e2f,0xbe610003704a8009,0x820ae082ab233ec,0x92295fc9dba26ee5,0x3e3ee88afa293e00,0x6e082a800484105,0x705b649141fe4ebd,0x14a72971ef4453d1,0x497b6db6d2986ed7,0x5549f36db6d81dbc,0x90cd41da1bb5d752,0x5cd2994dd45f7436,0x886d16d5f0b39a2d,0xf651e237da9fa2e1,0x4b4891ea1aa243a8,0xa04d44545945919d,0x446488fe8ef89d39,0xb798be28af893fe2,0x1e28a28a28a02a0,0x5145145400ec5145,0xa0502a1554175,0x4c3dd46f549dd113,0xf5401c51459919c5,0x147628a28a2e146a,0x28a05081e0e7c1b3,0x844f04de489b845f]:=by decide +kernel
theorem a11:Q 88 [0x6164,0x421b068a448f8327,0xfe3df24cbf173e50,0x7c33f80bd4aa948a,0x4727fa964b2a6604,0xd528da52ca28a1a8,0xdca288a86a766972,0x86ed649acb0d86b2,0x530988384dc78bcc,0xb7c46131584df6cc,0x38091086883486a9,0x123e0c9cf8f5c932,0x7c5af93df0cbe027,0x5600204108104,0xa85121e04994df64,0xf3d131f2cf1ff646,0x3d94ef52aa57291c,0x9cea58c84d37d529,0x651451946e514454,0x453b323fe519d8c9,0x19650de331965161,0x371e2f32c71184c6,0x1c26fba6905d32d3,0x2d21ba531e596995,0x2be9c7994168ee0b,0xa4260b965099ed35,0xc272b0e96e338f72,0x72bf11d2d4de96fb,0x4cf19c12210d0345,0x223064c7c78e49c3,0xe2b7c96f85df00f8,0xa144451050b0a2c0,0x3b152c85f8efc937,0xfc97f8abf0b7e017]:=by decide +kernel
theorem a12:R 96 3 (p [0x30a21a1,0x2891e28890a16c28,0xb00ec5412c88f8fb,0xc933fca3f8bdf0d7,0xe03f00055248f42d,0x400491a105904a84,0x11a12650fd93e744,0xcdd45d43d92ef640,0xdc001d00072a8a0e,0x8254360054288236,0x9418b4044a742745,0xa8208d1da1999506,0x354aa35185139f30,0xa2231a715a2bb761])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d2
namespace Cp9u3d1
def R:=m9 B p9u3d1 p9u3d2 99 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p9u3d1 i n:=f4 Cp9u3d2.safe ok
theorem a0:Q 0 [0x10,0x68343e7b7fe85d07,0xb0d07c33da0759bf,0xf3fec33ee83e1c2e,0x439ef90e83c5d5f9,0xf5b7fefff86c339,0x9cce7e36db6dc6c7,0xf17bcf7ef09a69a8,0x334f64337944f3b2,0x6b27b36566c47350,0x73b3526eb64d6616,0x694c8677cd88fcc4,0xf93aeca2f1673cd4,0x1f271f935937e43b,0x9f2ae263219b7651,0x6c9ed17db31c2dbc,0xe649da61fd9f98e8,0x683419af41c4cd39,0x9f61a0f867b88e83,0x89fcd86836ce83f9,0x997f9a0cc7c47f9d,0x6ee661f16c385f0b,0x9f98fe323ed379b4,0xf97f4386155575d7,0x4bfaa8344bb96f45,0x544b3aa537557566,0xaa0d149a2aa2b354,0xa6e95f5617c957e4,0xa7aa8acd528e8c4d,0xd27e898ddada2ea2,0x6376e68acd13d937,0x25fab6d92723e1dc,0x1fead768341d6eb7,0x1322e43d868320e8,0x36be8389fcd86833,0x1a0e263ff063dd06,0x631df13addcd6663,0x6188c4731db6d369,0x88c472ff6639e165,0x94511bec84cc6c8d,0x7318cf09b21318f4,0xb17eca2f964b6c84,0xcc6cc2c26c84cc6c,0xc2c5ba4c2663e457,0xe229d9c44fb30b09,0xc4cb625cb6896d66,0x8acc271309b0c26b,0x3099ec47887d1b8c,0x3fbcc3b88f46fb41,0xa0eb75b0de8361a0,0xc3385f45b5f41c4d,0x6c34198e1615fe7,0x8309e8308f0b89d6,0xee6b3b9b0c56dde6,0x3b1f67ed3c1f88e5,0xfb3706f094ca72b9,0x582f2998c1381f3d,0x94f2653b994cc70b,0x3d94c0bb673180f3,0xdf6f26b300e7bb99,0xeee6bb5dbf779f43,0xa1aef66fb66efde1]:=by decide +kernel
theorem a1:Q 8 [0xb41a2d0ac,0xd45a8d34a62d0683,0x42a158bfc1a8d653,0x20d0204108104a85,0x39812657bb29bd94,0x2e89a72ee45d91ae,0xc82734d7555de6b2,0xb9cd74dc4d64d64d,0x59fcb2ea2abcd671,0x52f8aacb2b7d6b98,0xd079e733e5bc8798,0xc6798c0f8a28a28a,0x28ba8b688b3c0a28,0xa2ea28a3b16dd4a6,0x20145b6d0480d8a0,0x5028372c70a8b681,0x5d4aeea07219df74,0xafbaafc5b857740b,0x802d0a804841d405,0xa0d03d08204ea2d4,0xe9a53169211a6a75,0x154e112484b949ee,0xb3ffcab7e4eb9571,0xffc8afe407db6db6,0x94c376baaaaf36db,0x6d81dbc90cdb6561,0xbb5d7553baa1dd0d,0xba8a2d23c2cfba2c,0xe794f1ee29c27a2d,0x4f8a28a28ba8b68a,0x289ce2a5c0a28a2e,0xa1b51e2da2ea2880,0x514362da28b890a1,0xc51aab9b16ddaaa0,0x5c2ba8fdd3de71cc,0xbba9fdd27e5b12ee,0x80734f66a0cd459a,0x8b753b9a7b4696ca,0x6f67166a0cd35d35,0x16593593d9a5374d,0xe7965166b28b34a6,0x8ba89ac9edd4ce8a,0xa1331ba97d93db27,0xbc59ccc709371188,0xf15e2d768341b5f4,0x1d2d86c341e2d069,0x5eb74b49ec348e83,0x319ef068ff0683c5,0xa37c1d6e1ba2f44f,0x8b61d5739c2e7c97,0x88c43b77aaebb861]:=by decide +kernel
theorem a2:R 16 1 (p [0x28a28a1b16d1d88,0xbfc0a28a2ea28a3b,0x16dd4a620145145d,0x45b41203628140a0,0xdccb1761e1516d02,0xba9ddd43e4335ee9,0x7f75838df0dee82f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R:=m9 B p9u3d0 p9u3d1 17 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p9u3d0 i n:=f4 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x2994e572b10e5,0x33187f0ee7b29e4c,0xa7732998e167b298,0x6f1ae630ce8b0be5,0x35985759cad67c30,0x9e11cb383f06e0bc,0x1381f02e03cb3807])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬c2 full b4 (b7.s1 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=m9 B p10u2d8 (fun _=>none) 0 7
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d8 i n:=f4 jc ok
theorem a0:R 0 3 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=m9 B p10u2d7 p10u2d8 3 7
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d7 i n:=f4 Cp10u2d8.safe ok
theorem a0:Q 0 [0xa0782e0782,0xe081e0380e03dec5]:=by decide +kernel
theorem a1:Q 8 [0x41,0x703c1703c1703c17]:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R:=m9 B p10u2d6 p10u2d7 16 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d6 i n:=f4 Cp10u2d7.safe ok
theorem a0:Q 0 [0x5c07a00f7b16492,0x402082040145145]:=by decide +kernel
theorem a1:Q 8 [0xa2ab,0xd800f7bbd81702e8,0x405d0155ec0b807]:=by decide +kernel
theorem a2:Q 16 [0x20b,0xc1383705e09c1420,0x4082082282815d34,0x90a0a02e07c0f80f]:=by decide +kernel
theorem a3:Q 24 [0x5,0x3e408e0fc506e11e,0x662b05ecb1583f99,0xf4c13b2ca78a53c1]:=by decide +kernel
theorem a4:Q 32 [0x11c2b83f14278,0x209c2f85f0ae13c1,0xb82f0ae082709e11,0xe4924881fc922041]:=by decide +kernel
theorem a5:Q 40 [0x3382f0ce,0xbc1428a28a28228,0xa08208a0c07e285f]:=by decide +kernel
theorem a6:Q 48 [0xfc20de0bd005e90,0x8005e1dc3783705,0xe1dd02701bc23867]:=by decide +kernel
theorem a7:Q 56 [0x3385748401,0x87f028ac115c20c8,0xc10fe1fc108e1dc1]:=by decide +kernel
theorem a8:R 64 3 0x3785f0ee15c3784f=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp10u2d6
namespace Cp10u2d5
def R:=m9 B p10u2d5 p10u2d6 67 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d5 i n:=f4 Cp10u2d6.safe ok
theorem a0:Q 0 [0x809,0x902a110a9449480e,0x9a49051451400714,0x514007145147628a,0x28a28a2d87145828,0xe28a2807145145]:=by decide +kernel
theorem a1:Q 8 [0x30208a2b03,0x1701e28170000f0,0x5000008002c0820,0x820c04101480ed24]:=by decide +kernel
theorem a2:Q 16 [0x3c54814a25,0x22cca03f148c180d,0x28589282602f2452,0x48000080a0102359,0x1e1035092000e90,0xae1064607c01f481]:=by decide +kernel
theorem a3:Q 24 [0x409e00813c00004,0x420409c20002702,0x4081f0400f14017]:=by decide +kernel
theorem a4:Q 32 [0x14804d0,0x402c5041b4664890,0xa202a88200bd448,0x8902f0990b25420,0x846524a4182b3492,0x201440552013402c]:=by decide +kernel
theorem a5:Q 40 [0x12,0x40d4005101520a08,0xd409e10411d01528,0x13e0101fc02c0080,0x2c12a12c1,0x483057402c8cc08f,0x7b07e36d86c0dc51,0x45d81b8a2e145c28]:=by decide +kernel
theorem a6:Q 48 [0x120017e4813e01,0x60015e4813e01624,0x2880a2008068408,0x1785008100817850,0x2fa07e92017dbb85,0x708e82ba0a207e82]:=by decide +kernel
theorem a7:Q 56 [0x28a19c514516f,0x61fc0a1bc51440ce,0x28b03fdef40ef7b1,0xb6db0d81bed037de,0xf6176db6bd80cf03,0x3def6db61b6506da,0x4123324526da0924]:=by decide +kernel
theorem a8:Q 64 [0xa4d041608f017,0xc08f015c40605183,0x47806409f22809e,0x480081fef623c047,0xee23c1f887bd86f]:=by decide +kernel
theorem a9:Q 72 [0x2064d2482830,0x58082814a0a0a481,0x905d20a2c1418281,0x40b12154154d8182,0x8326d2020831282a]:=by decide +kernel
theorem a10:Q 80 [0x8193,0x480a828305028a28,0x145524d241648281,0x4502814500500004,0x828a05028a00005]:=by decide +kernel
theorem a11:Q 88 [0x20,0x2925050540528282,0x8514514514548105,0x20624850502818a0,0x974a53a485052825,0xc19d3920a0c40c9a,0x4905062064d20a0c]:=by decide +kernel
theorem a12:Q 96 [0x2814,0xa2c0524a2492064,0xd249249014941414,0xc9d392097828305,0x14502a42014033a7,0x2412f05064492512]:=by decide +kernel
theorem a13:Q 104 [0x120629482a0a70,0x5212449329254104,0x1941044f83102083,0x2822a04191914193,0x6905041041041070,0x2082283a2d20a082,0xa892512492492cb,0x2d12492920d01924]:=by decide +kernel
theorem a14:Q 112 [0x208301162896,0x9018810504124810,0x54804d0490140a15,0x2892066c0c040294,0x36214f3605020840,0x2429d4304fa05ea1]:=by decide +kernel
theorem a15:Q 120 [0x42840504204108,0x2028a80208208228,0x208a28ef1be3dc57,0x3394e2fd963bc6b9,0x2c6639c5b8cc6f8c,0xf258cfa62bc6608a,0xc6b8233f0cf018f8,0x5f8b715e36db602e]:=by decide +kernel
theorem a16:Q 128 [0xa0ac,0x1920a39e482c400d,0xf49420e95e6704bc,0x9f19635f6d81c01,0xcb61fe867edb0396,0xc05028002806530f,0xf1a6031e49600410,0x41045041941c0e14,0x1041808208208a0a]:=by decide +kernel
theorem a17:Q 136 [0x1a0d79183003,0x260467cb780c5682,0x92f0457a4812f23,0xe45c5f927447d48a,0xb742a22e8401c50,0x57a02cc43d69883a,0x887bc9229077a4a1,0xf4af3382b8238cb]:=by decide +kernel
theorem a18:Q 144 [0x10410702082,0x82089f160208381,0x41044f8320df28f,0x3365f4c97a6ca393,0xf26e87ba08938ef2,0x7e4b198ac8faa742,0xb490a8738a86f937,0x258cfa645c6633c5]:=by decide +kernel
theorem a19:Q 152 [0x9b4801524d,0x8180152614a7e060,0x529b4050208208a,0x294f04515560e828,0xa28a08a08b28a282,0x280e4510290a9409,0x25100502a0a700ec,0x95aa20a0a75b2041]:=by decide +kernel
theorem a20:Q 160 [0x8,0xa3ed883a076589fe,0xd887edb65a02854a,0x24a02a2ad0aa0a55,0xc504105004106029,0x226fb620fb6cb680,0xa1541549b400a90d]:=by decide +kernel
theorem a21:Q 168 [0x301215f805,0x622ce57c0401041,0x922d29ca40410410,0x70208a0e8b614191,0x49a482c80a42a82a]:=by decide +kernel
theorem a22:Q 176 [0x1decb9996,0x71596f65a0a24850,0x41051772fe5dcb78,0x2083050000820920,0x41826459e400c041]:=by decide +kernel
theorem a23:Q 184 [0x880,0x500041081090a810,0x21a9b6c56238549a,0x22c16000230fb6d,0x887edb6d8c3a2fe3,0xbcc3ccd965dc56cb]:=by decide +kernel
theorem a24:Q 192 [0x177410091b735e,0x8506dc5ba2de0035,0xe2dc240234e80404,0x5dc5ba32e63c5f8,0x33e65c5b98f48578]:=by decide +kernel
theorem a25:Q 200 [0x2046b82b9d0c,0xf0973804638a2b50,0x104140b270082082,0x83010450524828b,0x2408208040040285]:=by decide +kernel
theorem a26:Q 208 [0x4,0x8046bae75ce0139,0xe6fc7b858cf81de7,0x3e6671ccb817659c,0x7041b2e081be29bf,0x99a8cc780f65a158]:=by decide +kernel
theorem a27:Q 216 [0x10410,0x41045045050208a0,0x8228281041041041,0x69060a0823bd0b0,0xb6cf79b703f09ef1,0xce081581de100142,0x9b677c568d7a8477,0xb2e6679c5669d967,0x7c73a06462b409d7]:=by decide +kernel
theorem a28:Q 224 [0x1,0x73edb6d87fe39fb6,0x5a6c43f6db6c0cc7,0x1e03018859202082,0x8a08a0000086fd4,0x513314c41f69a48c,0xb329a41041808228,0x2973e1b6d82d87fe]:=by decide +kernel
theorem a29:Q 232 [0x23e002d,0xe8b3814af82a0ae6,0x3de08ae020c00c14,0x110086a6db1588e1,0x826479e400c92282,0xb9a1408acefc5230,0x4180d3224a43eea1,0xf782e3ae0c100605]:=by decide +kernel
theorem a30:Q 240 [0x890aa0aa6c0c00c9,0xb480104104104104,0x506442a82a30e4fc,0xff9ff2fe5dc8f9ff]:=by decide +kernel
theorem a31:Q 248 [0x11f40db823e12,0x9046bc11f00d3a3,0x1e4bc21742e83d03,0x99f24e65c8fa0f46,0x3c8b840f00d05141]:=by decide +kernel
theorem a32:Q 256 [0x20820,0x82ab041041041558,0xa0802b04f7a479c0,0xae105d78277e4608,0x37e51c242e73c9fa,0xf04e39bf26e1207]:=by decide +kernel
theorem a33:Q 264 [0x26c0c00a828,0x208aab1411410451,0x4a78041041074090,0xaa0a810410410410,0x65060310aa0aa6c0,0xc00c936905064141,0x45558a28aab1402,0x8a294f00820820e]:=by decide +kernel
theorem a34:R 272 4 (p [0x208a295,0x7828a08a08a28a08,0x208a2820c0410815,0x12d36c08301a4149,0x2868228a55c58281,0xd8208a28a2820820,0xc14505480a42a82a])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25))))) (A (A (A (s a26) (s a27)) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))))))
end Cp10u2d5
namespace Cp10u2d4
def R:=m9 B p10u2d4 p10u2d5 276 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d4 i n:=f4 Cp10u2d5.safe ok
theorem a0:Q 0 [0x145027,0x1451451451451621,0x40038a28a28b6cf1,0xa07628a28138a2e,0x1400f8a003f48859,0xb076a0ba0a28a2,0x8a03e28ef5885145,0x160a05145880038a,0x5922505900b0778,0x5d05145d45028ba8,0xa28a005c0a28a280,0x28a28a28a28a28a2,0x8a280b8a2ea28805,0x14514514500f1427,0x6e8001c514514524,0x50286c50d8bb0176]:=by decide +kernel
theorem a1:Q 8 [0x904062,0x421ba49223548020,0x62c20321ba410443,0x41018b0320884374,0x22c088685994088,0x90232408301a4142,0xa494db0b81390d86,0xc0e520b04421b844,0x28a28a28ba8b10a0,0x7628a28a28a28017]:=by decide +kernel
theorem a2:Q 16 [0x140c04140,0xd20a152922894452,0x5124b48a01ba88cb,0x1445451151602f59,0x4922322301980bc0,0x2ec241270241d856,0x32b81070141c3680,0x4162434105914364,0x88dd20b1210dd049,0x2446e90588437402,0x488dc08868caa808,0x8118204102c0690,0x40a041dcd8604959,0x14301a6d94366c95]:=by decide +kernel
theorem a3:Q 24 [0x1819050241a,0x482202e126640916,0x1b29240371249200,0xc8284aa880c8491,0x446a5a09304a8916,0x1b2900dc49223640,0x8a84a84a82c081,0x1f8488d9042d824,0x9a554c360402491,0xb693602f130d30db,0x2101f827124e1b0,0xcf6c05e36db27764,0x8407e01542410ad,0x4840210008205492]:=by decide +kernel
theorem a4:Q 32 [0x1000402,0x58000dc12a12b480,0x484154304ab3b601,0xb4a6c302493811d0,0xcaedb6d92b019811,0xc02ec249249241da,0xc3c6570208141c34,0x36c092301b21b6d,0x30b89270b86b4503,0x259465467588d254,0x4cc4544ced93bb48,0xcc8ce0419902a906,0x2041ca0348285481]:=by decide +kernel
theorem a5:Q 40 [0x23c1dc0,0x323158410e011582,0x8041fc1dd0240a4,0x837833a00be48211,0x24928120ae492492,0x894480da04205700,0xc2103013c2015fba,0x421588e80410282,0x8204104101c04104,0x1040608a08228041,0x410010410410410,0x413c124104114106,0x904580e24000dc12,0xa12b4804ba13a304,0xc8c08fb00da530d8,0x1250cae0b6d86c35]:=by decide +kernel
theorem a6:Q 48 [0x801800040274000,0x8008500000209080,0x6a08208502046b3,0x81029c235909708,0xd641bc206a124001,0xe94c14e06d850674,0x32b86195db6c3601,0xb0027c0012a02740,0x214000355097c,0x12a1b0017c20aa18,0x2646d8003a40006e,0x95095a402420aa1,0x82646d806d242b84,0x23c1fc0323040200]:=by decide +kernel
theorem a7:Q 56 [0x1400804,0x500234200042,0x9018843441a4824,0x3b000811a11b481,0x2084095084100ed,0x2d30af130c08fc08,0xaf091820e0283b05,0x7e195c0e1a60af04,0x654644a301010f94,0x8c1195599c083819,0x421724b001834081,0x1acc20092846d283,0x8dd41fc206a1240,0x2e94c2b076c283b,0xa195d86576186c35]:=by decide +kernel
theorem a8:Q 64 [0xd20b10868,0xd20900ef410d82c4,0x21a0690480770480,0xc421a06904807724,0x8081042643649209,0x181690480770480,0x8122c36d24816e24,0x9240540b700aaa02,0x82076181040a0c12,0x282c80583b42e905]:=by decide +kernel
theorem a9:Q 72 [0x33,0xc08802f8b221090c,0xf0c70bf06f160638,0x86c82852006790d9,0x22902fe210d82852,0x200bf2441403b000,0x2000043404684,0x40815c904104106,0x5041808208209e08,0x18110d5994088902,0x32c08301a4142a49,0x690588437082403b]:=by decide +kernel
theorem a10:Q 80 [0x20e931209,0x24c245070ba83008,0x8d92690514514516,0x202ea28a286c5880,0xa03145080a26a05a,0x70120b1086883490,0x48076000ac08dd40,0x8104204a84208076,0x90ae106d3c23c35c,0x6b8322ccac12808,0x43a52034a1544818,0x8424104107f160ae,0x48285203bc86c905]:=by decide +kernel
theorem a11:Q 88 [0x1825425510033c20,0x860956425c218600,0x4e901b1218f86d82,0x9d6db61241608349,0x480760010d08d08,0xd940810420413e10,0x8244520304aa2005,0xf8410c12ac84b843,0xc007d2c2416210d,0x1061241201de82c4,0x8437410592446e06,0x416210d83082403b]:=by decide +kernel
theorem a12:Q 96 [0x302a01bc19552,0x2881d8206080c136,0x19128c0d7546e0e9,0x760af581c0ca8549,0x2c0a806e22cca8a4,0x40ec90310aa28082,0x832820820d22ea8,0x1041a41041881041,0x941150208b0594e0,0x2c1dacca428a2a50,0xa9649088d1524b0,0x305884360c20900e,0xf0320b20c20900ef,0x482c80583b82e105]:=by decide +kernel
theorem a13:Q 104 [0x4,0x411a000ffc107b84,0x1cf06424421aa0d2,0x1b048330000f7880,0x81042241be10920c,0xcd49412210dc3490,0x4922e80a2d01077a,0x28b401410280002,0x77a88040080,0x39f441be00242,0xea1b20eed866ea5,0x8110d0b328111204,0x6481060348285492]:=by decide +kernel
theorem a14:Q 112 [0xd14505822d1492,0x87c8804a2468892,0x512534da122e246d,0xb6db6107d8249051,0x27425924969046a0,0x87a86a8a04d45115,0x9610751446434772,0xcc20e08341000,0x3825410280000220,0x8d010008083be000,0x3fc00044106f8430]:=by decide +kernel
theorem a15:Q 120 [0x4922,0x9e002480484e8040,0x51e606613f0528,0xc1c4e076c23050b9,0x6c04c26e00a35182,0x954124924128235,0x4bd640a49005412,0xf041a0800808d040,0xa004b48235049d44,0x545110988fa8a22b,0x2c22ea288a320002,0x4e84c47d0400891a,0x105904a8812b1200,0x4c22e01a00030400]:=by decide +kernel
theorem a16:Q 128 [0x14db0481,0x3a22b445088adb61,0x3fc059b4c92d22c8,0x9385db442ed34440,0x300541505fd0041a,0x8011a081400a056,0x1b6505fe69a6821,0x300b260760528c12,0x49c4e076c27fb08c,0x142ecb3bb13b4177,0xc23985be61679892,0x457e62455c914f27,0x6db08bece86f6137,0x10857c02104682,0x100000019855c034,0x1001c12a08140035]:=by decide +kernel
theorem a17:Q 136 [0x1,0x9001c8958069d453,0x2db4823924824f24,0x3568854a28a65b49,0x22164912d06de08d,0x43545067d45061d6,0x585bf45049e43477,0x2000455234010261,0x468490b38412221,0xa924b25046a0d7a8,0x925006144900069c,0x68867c209848844a,0x15f08209a223e104,0xc268609c4926465c,0x63e5ed418750d512,0x3026a2251229ea13,0x1190d52233659129,0x1889c32db6c22f22]:=by decide +kernel
theorem a18:Q 144 [0x48a2514466054,0x9244a6d368892712,0x4edb6d9ddb6c0150,0x43e02a505400ed11,0xa0a1624a28680948,0xa28a20a202a8948a,0x4454520560034905,0xfe01740602a50629,0x819b4823050b2286,0xc986ff6110197d96,0xc2dea2c054a44548,0x8a111530dfccd398,0x6dc4031f24177805]:=by decide +kernel
theorem a19:Q 152 [0x1c,0x5168005070145a0,0xa08c04c86241387,0x3f6436137db659d5,0x8514514762ea2883,0x9e05145143629248,0xd8a2ea28c38e2d1,0x40ba8d55c2cd9024,0x13871f21b6d96756,0x80c82030407600c8,0x25f228ec93448072,0x46545145a2922324,0x35492680c4a94a28,0x8c1364a492249691,0x44a28a2d1490d924]:=by decide +kernel
theorem a20:Q 160 [0x1881ef64,0x9201249249240209,0x2479c51751451ff1,0x6f6281f71ef028a2,0x86c50d8a091e7028,0x6c50d8a091d7168a,0x51470e8a4930182,0x611833412ddd460c,0x1df00c9149260760,0x48389181c01d84ff,0x659ddb4c0ec09049,0x246070076d3bf96d,0xb0e3e1dfbd928124,0x824924a049201491,0x248ebc076195249c,0x8607600ad94c0ec0,0x90712303803b65b6]:=by decide +kernel
theorem a21:Q 168 [0x26227c0e0,0xa3071078c0ec01d8,0x5bf65837f6d10389,0xc803b0caec2cf802,0xb3bb2000248041a0,0x8000049042040a00,0x8c0040a0903cc0ec,0x904924607600ec2,0xafb4efe59ddb61cf,0x77c0a00bd90fa0,0x28b40240e0214108,0x3ff877c00310fd,0xed0247df10bdec83,0xd024904924925024,0x914f2402922491ef]:=by decide +kernel
theorem a22:Q 176 [0x4910237,0x9ff22f042e063c42,0x2f884c0c9083d090,0x61e00524a1b2493f,0xe40f00027fc0ef81,0x190406080e80191,0x180a86c8a2120510,0xd223248a1aa44aa1,0x20324102a0c4ac02,0xd5183087c0320bfc,0x8a077c920304c230,0x662278232d460c21,0x700c82ef2281cf24]:=by decide +kernel
theorem a23:Q 184 [0x1311f8,0x14002e02d1410058,0x28200d0182030407,0x400c821f0150d916,0x760a3048dc60762,0x27c01d86ff02b07f,0xecb0384578245e30,0x3b113e00ec36f815,0x83df653606200e82,0x434100a86c8b4064,0x1018203a00641af8,0xa86c88491000021,0xf1811bc841e80cb8]:=by decide +kernel
theorem a24:Q 192 [0x6ca13a,0x2c0cc01d05060d68,0x2082083482082082,0x832804199444080,0x380040b01141024,0x4a25095e12f0ce08,0xe12fc4dc4a25093e,0x12f0ce08e123c198,0x2093b03312b83312,0x78322db492491192,0x22a4d0192615924b,0xc33c23c47f866969,0x1424751151445451,0x4588fd4d2483b911]:=by decide +kernel
theorem a25:Q 200 [0x13,0x1378145000a2d170,0x1455582081411410,0x1338a28a0514514,0xa2826714502855e,0x622722702283362,0x4f00e80d228306d7,0x4041d49381276c0e,0xc4ae01c083810752,0x4e0490703b12b807,0x20e05425f02880a,0x1d8004102c0411,0x4102605425f19550,0x14103b0c0820580d,0x20810760820ca082,0x820824820820820,0x822b008208349301]:=by decide +kernel
theorem a26:Q 208 [0x26,0x2c7028180a010283,0x8000a9e4c57f8139,0xcaec303803b6cb1,0x438405028145a050,0x56e80a0502815213,0x15781400282a7c00,0xa10146028a28a53e,0x28a014b814514514,0x29478a2a050e2d,0x170a054b29b6489d,0x16c4fe96d36c2627,0xf02800516e005041,0x282282002674b49,0x4a84eea22a288a8a,0x2462c4dea6920ee9]:=by decide +kernel
theorem a27:Q 216 [0xa6076489c0c5a,0x22b45b15fec283a0,0x3a6589d22c8ec2ed,0x264403b4c10140a0,0x5168150140a05028,0x150a05a05b00a142,0xe740516800516820,0x81411410014fa041,0x901db285cfa69304,0xe1324141936c0924,0x9c86576c57f86076,0xedb658a5c9da16,0xfe05cc5af304e624,0x9e993892cfc4963e,0xdb6d6bf8360bd8ab,0xc4c59e0500516e02,0x82080282282002b7]:=by decide +kernel
theorem a28:Q 224 [0x120652a44548,0x8a98c7c1d3187c9d,0x39216fc141990905,0x80c51180a9b020c9,0x24862f302859228a,0x65b4920064912d0c,0x3e52a22a29d35144,0x5ef162d7d3490774,0xc860e964a52a17fa,0x89242a5124969016,0xa17ba88a8a22a28b,0x163a9a483ba64441,0x8a49144661a49242,0xef828a282ef14516,0xd145145145028145]:=by decide +kernel
theorem a29:Q 232 [0xa28b31a38a,0x299f8a28a28b8514,0x6a28152d202d4337,0x51151445451148c5,0x8cbd4d2445188a22,0x632f0280051ae028,0x280a05040267ca19,0x3c02c40596ec0504,0x100c141025aa020a,0x529228944525050,0x528945222a445404,0x1901d242e7828334,0x824484366d040600,0x6492286cc63e0ed1,0x74f68b62d7530a0e]:=by decide +kernel
theorem a30:Q 240 [0x53692498d9c9,0x25e19e11e02fc335,0x3499964ccf1afe11,0xe15e65e8a48ca8a4,0x5067b69a4a64866f,0x1292494dfa291446,0xaea45067969a4337,0x921b24a6f4b488a8,0x6aea22a131434f51,0x15827a288a324098,0x4e2302732076889d,0x969a4d8cbe6db69a,0x6da128d3e13b1386,0x7b6db197edb3bb63,0x470a1a7814402802,0x8b4140502820033f]:=by decide +kernel
theorem a31:Q 248 [0x112,0x5423870b20951198,0x8246fe2b461099bb,0xa223e8ecc1041041,0x416133770411402,0x820820304500d20,0x820a0a820e0282a0,0x982ba4c2b2497867,0x8cbf08be19820ed8,0x104198140c042c30,0x20504504083b8944,0xa1b7c25e19c11c03,0x783304127606636f,0x648b6d249223244,0x4104194106504104,0x5041041041367049,0x241065041c0820cb,0xb597032e10908107,0x635f408145040c3b]:=by decide +kernel
theorem a32:Q 256 [0x132d1d7,0xa3bf8a342b4cbca6,0x3b78a1d7a276c6be,0xa6d36db020840500,0x516a028a05040267,0x5041a49a7bc925e1,0x9eb5fc74f86604c7,0x4e0018254000082a,0x9449439784bc338,0x73f0472c5e2081c3,0xa90e3e12f0ce19bc,0x127833041274c72e,0xad48331c78311bf,0xc8b6d2446448c911]:=by decide +kernel
theorem a33:Q 264 [0x2801203a,0x19a3ef8a3407e866,0x28140a051083ff07,0xee14685621008405,0x403f7412a280902,0xa8500104060820,0x827de08228041041,0x3bf1476010410500,0x4180556e3e73df07,0xafb6d8f3c56492c9,0x1993d324f1c91980,0x49278e0140204a09,0xd02a0a0982ba49a4,0xdc925e19e2cfc2af,0x866a0834824c2b26,0x678edf15fe13fccb]:=by decide +kernel
theorem a34:Q 272 [0x10501c1041041041,0x41045648209b383,0x104104104114125,0x5111c4510dc1f3a,0x4a227c15c6fcce16,0xfc1778cb5111c590,0xf7e492642fdd92f0,0xcf21fe11e19a886f,0x3d7926427dd92f,0xcf16be16fc33041,0x26615e250bc144d2,0xe2509f23cfc493b,0xcf6db04f6c907f6,0xc82e08080a080100,0x40150468a0542800,0xb04ae410ad0cd1,0xa79281e857d0cc10,0x4104140f04104504,0x101820a018208205]:=by decide +kernel
theorem a35:Q 280 [0x12291bd19e22fa8,0x8aea1aa281351444,0x264a24f1d12a2321,0xa3b9010410410410,0x4904104106504136,0x7061208a08208208,0x2080c10410183002,0x8209df82a220400,0x1c0020504504096e,0xcb48898b6d8edd03,0xa4d22464c8a0102a,0x1d7804002ad52402,0x1de8483b1afa0451,0x41c9206815089290,0xc15e39c2e782ff21]:=by decide +kernel
theorem a36:Q 288 [0x80a082084,0x7fe282102282051a,0xa4001d82100a820a,0x80c102808fdc01,0x5004105904164188,0x1041058209f7822a,0x4109820ec082c18,0x3b828295e7ae90e4,0xb198cfa68dfcb482,0x4af49f48f3e74a71,0x592c67d34674da49,0xf4a1efa511fe12c6,0x633892f117e26d24,0x7a0a1eba88ef0963,0x319ce9c45783380c,0xa0a438ae647f0503,0x4c991dc1d1444f3c,0x672392446446c911]:=by decide +kernel
theorem a37:Q 296 [0x309d327b820c0,0x65054896da492444,0x22a91baa340102,0x611a10490483e223,0x12212041274c9de0,0xad4833273a916153,0x7f69244644688050,0x840023878933d0cd,0x26be4bf434e93604,0x80470f1263a19a3,0x57c96e867d0cd249,0x33c10729482a2638,0x3120a1bfa09ddb24,0x82692098208297e0,0x820b0414b7074041,0x608208281e08b010,0x982cddc1c1309820,0xec13141041041065,0x414070620410410,0x58208a8104160830,0x105832833596020b]:=by decide +kernel
theorem a38:Q 304 [0x82921c92492,0x41c0924a13824924,0x9289909da4c9ff24,0x5b6924464924f3e4,0x99f0107130904927,0x6397d86576a7638f,0x402b2bb4d323fcd,0x34249d0942f84932,0x3da5ca0fb2b2edb3,0x3b277c041041d282,0xe049270a0820e16,0x6b81141d213a64ff,0x8b53148b6d2488c8,0x8d9119b404126120,0x93b6041db03303a5,0x41d3263cc8ef34d,0x99a1284e4924d9f,0xe38fdb4bb6cce965]:=by decide +kernel
theorem a39:Q 312 [0x1a2040701905,0x8935d48b2db4873f,0x24921b24445893f2,0x4447994df764bc33,0xc2bcd3d25f054a28,0xa0f09786714be08e,0xcf09333148b6db4,0x92297c92494de968,0x2b8807143d44758a,0x24ba8a28b21fada4,0x90772293e80a40c8,0x2a820213496ca48a,0x3e949240123e4886,0xf328beec978678c3,0xf0dbe19c1544a27f,0xc25e19c50f823833]:=by decide +kernel
theorem a40:Q 320 [0x936074d345145b44,0xa40838190591213,0x6c24424922868208,0x320a0a95040b20a1,0xa489286a041da120,0xe2492703b1b78281,0xda6db3394441c082,0x810491a0a0838020,0x8228394456d09589,0x249d8dbd4da6db60,0x418204af9221bcca,0x7f1bf33ccbc63f86,0xff26f12a7f895374,0x4e2545e6494f16d9,0x13f6d2646448c991]:=by decide +kernel
theorem a41:Q 328 [0x6,0x415151c0a202800,0x76001040a0822820,0x4b620145139e12f0,0xce193c10f833041d,0x81249c083b27be05,0x208a28381049d32,0x7b82b520cc9ce0a9,0x16da4911911b2444,0x140c04140d20a152,0x92289445282a82a5,0x1289ef097867151e,0x8e26f02a2a38599,0x40a8903b2c08301a,0x4149286c9b03a69a,0x2912cb030029250d]:=by decide +kernel
theorem a42:Q 336 [0x24c,0xa9e01380070d6807,0x170228216041041,0x4104904180820cf,0x7820822824a5b425,0x68a2db61410419b2,0x1891b21b1d3edb25,0xb4d90c48c86db64b,0x64b28998a2349514,0x4cc536d349359653,0x48a28a1b145c28a2,0x8a28aab145c05028,0xa282080c10410510,0x4114020820a22804,0x101820a008290aad]:=by decide +kernel
theorem a43:Q 344 [0x228a45a016456f92,0x405e8ace96891389,0x9b2db4d810410410,0x4104106204104060,0x820cb10208208b81,0x66ac82082abe082,0xd20920820820820,0x8ac024c254da4995,0x7c925e19e9dfc08f,0x866a6dac9c9bc7ca,0xafa77f587eb27d94,0x249caaf16676d300,0x76d836a4d24930ac,0x925e19e11e54fc33]:=by decide +kernel
theorem a44:Q 352 [0xb,0x2d098b33b69a6cb6,0x141d9241258f4828,0x9240833265818900,0x9db60b61b25b1315,0xde2cced36587ca6c,0xafe2820829451449,0x2090a0820a594654,0x4692a28998a63b7d,0xa69232cca6957788,0x9967509249249262,0x84c253a282082965,0x1331446928a88a8a,0x6caafa6926b2ca69]:=by decide +kernel
theorem a45:Q 360 [0x820,0x8208208348a0820c,0x9a04115820c0410,0x61a8c8885c75cf65,0xccd46b5e2b65ae38,0x5bf65ccd5dd96b4e,0x2b6580020132d4cd,0x2db92a342b4cb5af,0x5a72502414492492,0x4a25104928549130,0x1d81390288076db2,0x156c8000265a59f4,0xb1f9468569969209,0x2095582c92652597]:=by decide +kernel
theorem a46:Q 368 [0x514514514,0x5df028a28a28005,0x16d140168a050281,0x5241241040649265,0x2cb4262ccec2cd96,0xc283b24824803108,0x821410414b2eba89,0x981348d6573d4513,0x314db4d246598cb2,0xb8f249111e65d78d,0xf99e11e65e15e65a,0x888f058b7f249332,0xe37e67961f0af08f,0x32d2482482432492]:=by decide +kernel
theorem a47:Q 376 [0x55ef86a6db11,0xc22b857bc510d4db,0x708ac47082083482,0xd20c04104106981,0x3408326e0aaf8301,0x4181b05c8882082,0xd20820824820820,0x822b041848a092a4,0xd20b24c2b2497867,0x979f08f0ce4cbce0,0x138040e180380a08,0xa0858d0410410418,0x820830104505249,0x4905105b24925df]:=by decide +kernel
theorem a48:Q 384 [0xc7ec,0x3e10a084020169d2,0x63762f428a02d780,0x8562761f41120961,0x760f607401449249,0x249289641249e392,0x8544ba91210080a2,0xa852ffa51c04f4be,0xea14894112a04144,0x28202080240a0000,0xa09028205040a00,0x412a28090468a000,0x101502000090400b,0xee4a090b10429208]:=by decide +kernel
theorem a49:Q 392 [0x1a3c03d715,0x9dc963351b0382f8,0xcc168767f0533b92,0x86679e4848966f04,0x10410410410595c1,0x6670411582082082,0x2b041160a0b2f800,0x400c995d12d3279,0x2a340ae866000932,0x7a085a01a97fd206,0xa082081aa401b403,0x18a28a28a28a28b,0xac12c0cc32392a,0x3033413238081880,0x40a1150081411410,0x82d784a8a031fb13,0xa02821008202a140]:=by decide +kernel
theorem a50:Q 400 [0x2ae38a0515373b6b,0x814421b6210c7e11,0xe2b10b739efa5bf1,0x616dc2dbec6e10f0,0x80dae7be020d9e00,0x50a6da85b1c5698b,0xd4205160b0b5fb6d,0x46c4e0ff0ae383df,0x6b7258cc66c3e0ee,0x336bf6b705128022,0x809abc34fb479f38,0xad4ed0f3351b0b83,0x7b2da7c007be2b3f,0x92c66d2ec1e0ce33]:=by decide +kernel
theorem a51:Q 408 [0x933ba8a246,0x225448c09a761284,0xe493099206c17114,0x66006409db0cc0cb,0x609e1b20fe003a0d,0xce0e12a880cde104,0x304154ab35b0b20b,0xe090a28a08a2e141,0x145040a08b4c1411,0x5bfd99e69a04f4d0,0x278915924e271213,0xdb04c278261341ed,0xaebb4a1391f82833,0x2809208a05905725,0x6bc0637b82082082,0xb77820824820820,0xb041041158208a28,0x24a4cbea28a22544,0x8ca42723ea33aa84,0xcd792a56b9324451]:=by decide +kernel
theorem a52:Q 416 [0x1339782,0xed85697c814403b,0x6198d9dc8559dd90,0x11387a727433c,0xa3413e8669241241,0x2a90d924ea49c7c0,0x81a3c2081aa21bc8,0x932e2f1bf3322711,0xb212ecb2c1041045,0x820b2082082082,0x1060228292ca321,0x36875144cc530af6,0x953fa48cb3198cb3,0xf8209349289049a4,0x9249249a49801249,0x42f241008a0924b8,0x3820b87820820834,0x820c041808208a0a]:=by decide +kernel
theorem a53:Q 424 [0x904804,0x824364927524b292,0xa661a134d7ea2899,0x8a615ed0dd24d658,0x6c65adc1049a4924,0x1269249241245049,0x250bc90402282492,0xe7e0820820820820,0x8301041808208a0a,0x3a0dce7e105522,0x6af0821820aab5,0x9b870b609205240a,0x2525128c82504924,0xb39ba8c84dc5d235,0x96a75144cc53227e,0xd349196618cb21a7,0xe4824888f339bc6f,0xccf08f397e0a7ccb]:=by decide +kernel
theorem a54:Q 432 [0x29456f0,0x80015205019959d,0x289888240b20135,0x912888edce97be0b,0xed08a686a6e3ce,0xcf84782bf4333b38,0x20cc87f80a1b7c11,0x5e001d85632a0107,0x141c28216540891,0x1d04ebe9b5c206a0,0x8d891acc35339ba7,0x8ad911b30baf810d,0x4db708ac470a888f,0x58d9f24ccb8df99,0xe757c2bc23ccb99d,0x3c1990fc644a3011,0x5b63e52307615acc,0xe041c0cbb24b6747]:=by decide +kernel
theorem a55:Q 440 [0x41041a4104104,0x106020832820cc28,0x2083208816403a09,0x10aa1b2204104104,0x6082080c1801041,0x567c10410410410,0x45041041041a4188,0x106504180820cd65,0x9194000815163c02,0x556a402b7608966,0x3bba40ed961d0390,0x524b1b85275030a,0x1dbc50b657f14500,0x50288aee9ddddbc5]:=by decide +kernel
theorem a56:Q 448 [0x2482081401912492,0x35e5c92492575c92,0x4524953724924924,0x97978b9e2842bc7a,0xe3a4fbcb92c66337,0x8715c97a4f8016fe,0x16dbbbc22b77f5da,0x140102a2db8040a,0x85040568010af0eb,0x5ef1ef0e005a777f]:=by decide +kernel
theorem a57:Q 456 [0x20a06940a52,0x451288a505520912,0x13682442492286a5,0xa451e7d445451151,0x45365e75b4920ee4,0x45444610d0490011,0x4111444502000e14,0x3600205828208208,0x208a0820820c0414,0x9250242004505251,0x28ca892422141041]:=by decide +kernel
theorem a58:Q 464 [0x2888101001c00,0x2050450409682082,0x820820820820820,0xbd38330208208c0c,0x4a251ede12f0ce3d,0xfc11c4dc4944a3d7,0xc25e19c79f823833,0x41274cf6f30333d,0x78322db492446492,0x22144703a608988d,0x1524a251e9e12f0c,0xe08e05bc19a88850,0x2070c0814114192d]:=by decide +kernel
theorem a59:Q 472 [0x34599489274d,0x9ebf29b3e38a0820,0x93a699f1e2030d24,0x52230604140a2702,0xe80ed2820edb020,0x820d2082082ab041,0x419410661410410,0x4104104106904106,0x5070a08324056989,0x4488c1440410410,0x4104194106614106,0x29245114b49241dc]:=by decide +kernel
theorem a60:Q 480 [0x4104104,0x1641045008208208,0xc114020820a0083,0xa084080aa08009,0x7dc54085ef86b1e4,0xfe115b4e878151ef,0xc61014003b000820,0x5041141025b8151e,0xfd66502a240ecb02,0xc0690524a1b8107,0x52492083b3dbe076,0x141db0b84d050051,0x85140a05c083a944,0x9381d9edf03b0a0e]:=by decide +kernel
theorem a61:Q 488 [0x7,0xf74917d04c801329,0x46b29fbd3178411,0xa204848800189f08,0xf0f302b4d187e445,0xf82815f9d28c0e82,0x3789220fcefaef9e,0xc2e8ce1f7e3ebcc0,0x15a68c1e2445f828,0x8a3e7c59900ad346,0x742445788550d49,0x44102a2ff8042502]:=by decide +kernel
theorem a62:Q 496 [0xa13b44cef23d9,0x1df6992b14d19141,0x410599c560a8282,0x820828142b00820,0x8208208348208208,0x34831020820b2ba0,0x4114105249005441,0x2a3278049512492,0x3400c0100611a11a,0x88068200381323,0x8420907693c38410,0x40263f4ffefee857,0xff11288bfb02b32a,0x609dfd8de23454a2]:=by decide +kernel
theorem a63:Q 504 [0x347a578b03f,0x3365a8df9c33d370,0x3f02f00f1a9d29e0,0x4898fbe1a7d27e05,0xc963380f7d70c792,0xf901e0ca6417600b,0x4b8ce02031449034,0x7a478b00e4b19c57,0xbe785f8cd6041677,0x48708104140b438a,0xc0309d933fc8f034,0xec8ff90395330a0e]:=by decide +kernel
theorem a64:Q 512 [0xab55aad560355c,0x8fdaab55aae6be0f,0xd56aaac072ea839a,0xf0984d27d0adce2c,0x327f0c1bbff86bd0,0xe0de02a24b8141d2,0xa10d0456dbe01801,0x4504449f01209b5,0xc28549fa8609c569,0xfdd50d27c06cf85b,0x705f08adfbd7704e,0xa892f166503a549,0x491822b6c7523064,0x690544a1a082816,0xbf040309d9ade478,0x1a7647fc81070a0e]:=by decide +kernel
theorem a65:Q 520 [0xaab1556,0x2c238aab8134c8a2,0x8a281476076280c5,0x1537c0a076282c41,0x691dc3198c820820,0x820820820820d20c,0x408208a08a082082,0x820820822820820,0x834834833540822b,0x4180820c0d82e44,0x41041041041041a4,0x1881041141045041,0x410410690410410,0x5bbc104106904104,0x105820cc28208208,0x34820820aa0a0082,0xb04104140820ca0,0xd208b4060822e750,0x20b041d012490761,0x41060328060314b7,0x2ab055608208208,0x348a082ab05560aa,0xc1a604d2ac1066bc,0x106020830360b911]:=by decide +kernel
theorem a66:Q 528 [0xd166564493b52a69,0xb27fe5b0a0eda459,0x9272276174da13c0,0x3b6dae041d4ac092,0x4ed4c00ec9ef8100,0x8a0e8b42522499b4,0xb96ccad360419a6c,0x10980ca446090d00,0x82082080c1041881,0x4104105831020ca,0x822e04192cb8107,0x52b0248b08e4ed4e,0x801d93bf02011414,0xb28a28b28a22a276,0x64e7ca6926b2ca69]:=by decide +kernel
theorem a67:Q 536 [0x3,0x2164110ac85b0924,0x3620410590416418,0x8104104172704540,0x8213041981064141,0x4a01d451444a8a22,0x1371749d4612a2e4,0xa84c91146228e064,0xd102c8076121a0a1,0x543645144a427c25,0xe19c11c85f833cb0,0x2493b53303b42be0,0x76141db4d0af3124,0x93b53903b6db3381,0x410410410454082,0x820b87831020ca0,0x8301941066b2c065]:=by decide +kernel
theorem a68:Q 544 [0x1,0x2e4a24925cdc924,0x950124a9b9249249,0x24c15289485784bd,0x5ff21be08e5ebe52,0x4164521bd4da4924,0x1dcc0c93480b20ec,0x24350aa1b2204104,0x104104104105e041,0x619c1064341ca49,0x999018674b6521b2,0x43649010762603c1,0x7672fd8142ed810,0x4104104104504104,0x1628b85159045041]:=by decide +kernel
theorem a69:Q 552 [0x60641645221e6c2,0x4907734599c89270,0xb364ffcb6141db60,0x49241141da1ff03b,0xa0eda687fc49248,0x390336d99d810753,0x812490450764f7c0,0x8045076041d4e049,0x161dc90450764efc,0x8045045558aab16,0x1dc5558aab558a3b,0xaa64501aac51451,0x40a3b168a0314555,0x8145a2aac41556ab,0x86c65281f5145112,0xa28884dc5d236984,0xa9f92a1324451911]:=by decide +kernel
theorem a70:Q 560 [0x360896,0x6417a40ed9d5f6c0,0x1492c6e985636261,0x808ae09d51b83a5d,0xb3a7ada460838194,0x1492ca8b34989249,0x2492744b8a2e1751,0x645479369333b02a,0x29788b32a29103b2,0xc0c5243410410650,0x4101820d22ea8104,0x1a41041881041941,0x170208b2534e0545,0x271966502a240ec2,0xc47ac08325296041,0x9058816403b090d4,0x2a86c8a0a944a43f,0xc25e19c88782389b]:=by decide +kernel
theorem a71:R 568 6 (p [0x1902a4438c202800,0x76001040a0822820,0x4b702a443859940a,0x8903b2c08301a414,0x9286e40a8a5f0652,0x2881d8606080c141,0x92d0419857b1306e,0x8ac1db3b38c0820,0x1045046c082a293e,0x2880a001d8589f0,0x1040b01141003af,0xc358f27f08ada743])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35))))))) (A (A (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44))))) (A (A (A (s a45) (s a46)) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))))) (A (A (A (A (s a54) (s a55)) (A (s a56) (s a57))) (A (A (s a58) (s a59)) (A (s a60) (A (s a61) (s a62))))) (A (A (A (s a63) (s a64)) (A (s a65) (s a66))) (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71))))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=m9 B p10u2d3 p10u2d4 574 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d3 i n:=f4 Cp10u2d4.safe ok
theorem a0:Q 0 [0x2cc0,0x4f42a332c2c522cc,0x8a49289172c28bb0,0xad2d05145143628b,0x68a2a02854514514,0x50d8a28a008e0514,0x5145001714014514,0x51451451deb35407,0x628a3b14762e2281,0x1c51deb08a3b8aa4,0x42a28ec5145160a0,0x514588003c502c14,0x763b01f80df5a5bc,0xac05e8aa0271dc0c,0x77a8ef11daa3b818,0xec03fc90c00e3b57,0x5c751450d8a28a2c,0xc01f145145145545,0x1451451401451560,0x28a28a2805c50d9b,0x8b68a28000f2180,0x1c0a28a290c5b451,0x400290c50d90e116,0xd1454086886e8745,0x21a218bc81520410,0x410582082080e514,0x3681041041041062,0x410650419411503,0x2820822a041a6541,0x8bac56534820820c,0xa0820ca0820b0406,0xbad8b2a04104104,0x1058348203881041,0x5820305d6c50da0,0x65041a41058a8105,0x834ca831758eca69]:=by decide +kernel
theorem a1:Q 8 [0x1213b4c0a79813f,0xdd882f4d8cd39cc,0xc374d09043cc07f8,0xe93363aed8ed8ec7,0x62ca2c906604ba25,0x1981916654049272,0x501050c0ca0c069d,0x811e965565746703,0x8904392903cef41f,0x6138c4bd04924564,0xa089449041c4a181,0x94980d24822b2666,0x513b144baa220cc0,0x7fc9028cc0c91665,0x4049251208390c0c,0xa0c069d856965565,0x7464582e82eb20ba,0x8b041a8803936d34,0x9b193019c43621a0,0x80c5213b01de6037,0xcd886f019e1ba6c6,0x69a6661ba1205784,0xcc04f9cedb1976d8,0xe649045980ce8946,0x6162916645249532,0x14540517602fa5a6,0x171205742f3895e8,0xbe92bd88524915a2,0x5124942826b24924,0x1358a49248ad124c]:=by decide +kernel
theorem a2:Q 16 [0x2503303,0xfc12ec4b0304cb12,0x49336064bb017f21,0x9588d04102820800,0xc274c05f0080e694,0x19820e0c164da607,0xf886e9a4d8a9c84a,0x89161b29017e2491,0x1b2484ec0f786e07,0x7cc0e79b105e9958,0xd837e1bb19a6c672,0x4835e1ba120cf848,0xce73b1c416f95d8e,0x3b6c762ca2f63b14,0x92ca4a95441bf145,0x4d70a552ca46d0ae,0x31d485624930169,0xd8a3a95c0b80bcb3,0xb8371192c462bb20,0x7120d70090f25e83,0xe8f5024922b2412e,0x93b030164e159248,0x2bd0ca928d041028,0x20818940e2419e01,0x87280c75e83e923d,0x25124922b2498492,0x49057a24974980b2,0x49167249249326da,0x69602ff105be9950,0x5c311d36334b39d3,0x2b39d302c915920a,0xf84bb39d2e976cae,0xd74ba5cae54180e0,0x4180ca0c0650080e,0xb26da693025c436,0x6c64486820b2488d]:=by decide +kernel
theorem a3:Q 24 [0x249324a88a5510,0x9bc5119596954bd5,0x394438919ca2192a,0x2213867248ac9249,0x65a21c46231188e0,0x71212f252079de83,0xefa4849e22515e82,0x4922b44a24820924,0xa04820b260349248,0xad124845d12e9311,0xc9120e2423e0121e,0xf503e923d4890492,0x456097490602c142,0xb11d1510c104999f,0x924825d141241208,0x20832820820b0410,0x5820305d6c595020,0x82082082c1a41018,0x2eb710208a1b4082,0xc106904160b99f8a,0x850dc763a8a49324,0xa89186ea8b4ac452,0x5ea8a728871224a8,0x1b48c34267b4ec24,0x97510c908b931d76,0x3b11492289511511,0xd632954bd514e546,0x51a8a2c951109843,0xd276925128864813,0xc9c648cc66426609,0xc642610fd304c370,0xc67467d9b19ce813,0xd8ce7409e0d922b2,0x492519c924e0de09,0xc45115e4704f6098,0x20820ca0820d2080,0xc175b04116540820,0x82082c10182eb608,0x20b1502083482030,0x5d6c50da04114d68,0x860d2082d10c862c]:=by decide +kernel
theorem a4:Q 32 [0x6ddd7550d786,0x9c33e8865d546115,0xba430b790d121853,0xf921851c27e8843d,0xd097847c0ae43003,0xa288208208328348,0x20ca2ea0d2283282,0x832834ca2b1750d,0xc20d3a620ca08ac1,0x45e41a7d0419419,0x6228863c5d419760,0xc385fe2042efe85b,0xc03092a03e855fdf,0x47bec8fd8bd0b383,0xefa2b1e90fd041f4,0x57e8f486283017ea,0x15cf4437d44307d1,0xe820a208215f0410,0x690407cd6c104595,0x20f20855c1041e4,0x5c510c1041a4101f,0x35b98a041608ac10,0x45041a41e510c872,0x249324a80b4aa214,0xf8a3b2c2954bde54,0xe510e728864a80b4,0xea32878e84e14ec0,0x5932872424e492ea,0x21c05c463b11c4a0,0x7121470090f7b112,0x883e923d50124915,0x825d241049028329,0x2491592812e929d0,0x4904a4810827e012,0x1849021000c05828,0x623a2ab54042158,0x8e80410282820410,0x4194104105820305,0xd6c1064a81041041,0xa410182082e20411,0x4369d06904160822,0xa04160d29d74581b]:=by decide +kernel
theorem a5:Q 40 [0x1640cc1ef0,0xbb345990608b204,0x924120ed28cae064,0xbb0af2195cb50410,0x124b292a3590f3c5,0x1596146a594951b1,0x4551b9405a7622a3,0xa9d92e972caad64b,0x198ac65249925445,0x2b1146c4654bd511,0x4ac651a8a2e22527,0x47702689043a7490,0x3f938928871188c6,0x6329651946b22b8c,0x84e146a583bea4a8,0xd6439f026a2a1385,0x1a187502be857133,0x2152392e15ed9540,0x1792c662b19c4877,0xd207121c7247a43c,0x17f8894411592246,0x4a25104924560974,0x9041240a0ca49243,0xae4a04ba4a741241,0x29240c0582807108,0xe8aad4902106fc02,0xe8042001085622a0,0x1040a0a0800c3a00,0x60d545781600695a,0x6b6154a86c3a1d0e,0x83550e7e0e380dfa,0x442a954610a80177,0x82a860991b6000f,0x4924992544544658,0x52f54e510e246728,0x864a88a75109bc44,0x26334ece49067924,0x923344388c462311]:=by decide +kernel
theorem a6:Q 48 [0x104106504,0x1141041041041141,0x2410450410419410,0x45608228a8820d24,0xc041d845e2838198,0x44e0176240920b82,0x695bac0fbe8f7664,0x1c303b0af0cae041,0x3206610f805d981,0x822809248241040a,0xca76943e432b92a,0x82065a610be0618,0x96d342512492493b,0x6c20f5b2bb6db6c2,0xc0dcc261038b3219,0x5149821228b00164,0x46ec202002030080,0xc100101820101820,0x50003403408100b9,0x4684000800683,0x4081ff083ee17328,0xe41a040820b96516,0xd4c83494486827e,0x10924e52001a150e,0x8242742769068340,0xf4208121ef06a759,0xf38353a89213a88,0x4dc2742a482440d2]:=by decide +kernel
theorem a7:Q 56 [0x98c13f89df0,0x9be6661b84cf3620,0xbd21ace9a63844f3,0x33e897fd0b7cf66c,0x76c76399cae6762a,0xe6f6481084be0184,0x2490304ae0052359,0x940c05842b519421,0xc23560428167001,0x40a082002083282,0x820ca0820304194,0x1881041041041018,0x228208a01041042b,0xe0820820020820b0,0x41065041058208a6,0xbc082c104112b820,0x8215707dc0820b05,0x820b0450d820820b,0x58ac10450d92130,0x41c13c4904906612,0x3825d9a2cc830404,0x92412082050653b0,0x93f2195c95041001,0x80e04180ca21b019,0x4182c9b693091c43,0x749b19108681a412,0x1de5b02ee8b33a6,0x8912492493b6da33,0xb085f2d86792bb6d,0x213b4c23f86e11bc,0xd886f7b844f3330d,0x10fa2f4d09448648,0x51e124edb007f01f,0xf2b809f840eae6f6]:=by decide +kernel
theorem a8:Q 64 [0x3068018564,0xa0068da5060068dd,0x41a0d0a8560b1c1a,0x9906a359841a0408,0x210254210403b489,0x1a6245049949f7df,0x77a48204409206c0,0x6724915fc8482a55,0x4ae523836a58c86c,0x56ea94b28a328d8c,0xa35945e51151146c,0x653b96c52b80cfb1,0x8cc66331934d7551,0x579ac8a9cd66161b,0xa6e26b26b2688bf9,0x4431e6a26e2ae2ae,0x6d9640002a0dc13a,0x13b48355c104304e,0x84132394c835320d,0xc3081a5a2c2bd0c1,0x4f8a3c03230c3820,0x1000a7d606614382,0x5d8a02482e09a478,0x11585fc4d9907614,0xbe195c0e18104080,0xcb0115c065050328,0x86c065060b26147c,0xc2878b3221ba4d8c,0xa4402ef2441403b]:=by decide +kernel
theorem a9:Q 72 [0xd0,0x6ec41a9565160d4a,0xa308015745ff85ee,0x12a88b7c2551004e,0xe104304ab21af086,0x1800dd2909c2f786,0xab85af3621bd309b,0xe6661a2ef45e9a68,0x1ffc23f25d2434f0,0x99b603be017e04fe,0x57019f00bd5cdec0,0xd345ce0d0e8351ac,0xa2c1a8d65160010d,0x551a11b281020840,0x833e108244524924,0x72468ee321b4b28c,0xa36328d8b288a362,0x29d8b029d2b813e9,0x5c958cc66331934d,0x75516f8b5cd66115,0xbba6899cd64d64d1,0x1b87dd10cbba89a2,0xcf540dea809d9652,0x491ca32957190da5,0x9451946c59445465,0x3b165812e95c9591,0x98cc652491ca528d,0x651711b1509c292c,0xa528d8a2ca529d88,0xa8b4a807965ac669,0x41ca62bac5632482,0x9328b96249049f7,0xdf77a28a82245065,0x24915f920a251241,0xa49263228bb0b1d2]:=by decide +kernel
theorem a10:Q 80 [0x335061,0x506837620d4ab28b,0x6a551841a005407,0x5b181612b4d6c254,0x3600a3c208609564,0x39e10c30023a40c0,0x7020c065060b26c2,0x693632210d834824,0x3b909c2bd29c317,0x9b10de9850f3330d,0x187a2f4d34c24725,0xd2438f099b6cae04,0xbe57019f0c1d5cde,0xc0066a0c1a0d0687,0x41a9906a35945834,0x21b2846846ca04,0x821020df8420911,0x4894b625dd16674d,0x165892499b6077ec,0x33da33b03df2d867,0x92bb6c9248e51909,0xc29651946c51946e,0x5194ec454451b19c,0xe7cb0cd2b198cc6,0x6320d340811a11b2,0x806cc420990150aa,0x641a9906a641b020,0xdb84208076900157,0x45fe484e84ef2005,0x41a27f0820484e84,0x882447e394ea2197,0x6a641a482400fd2]:=by decide +kernel
theorem a11:Q 88 [0x492472,0x92a359153c4cc542,0x70a352ca4a8d8a2a,0x8dca02d3b1151d46,0xc97041f2caa564b1,0x98ac6495b12ee8b3,0x3a6996249266db68,0xcec0f7cb619e4aed,0xb0301c200e032830,0x5936c21b30b1c437,0x49b1910868834904,0x80760820820b0410,0x1ca0ca080e541820,0x8a1b80820ca08328,0x20395060822c0410,0x18328203041608b0,0x1045d76a0ca080c5,0xd76b28a080183400,0xc2b2500346ea0d06,0x8542b062e0d4c835,0x1acc20d020410812,0xa108201da4030180,0xc075b9407480d07a,0x8adcd0180e501d20,0x3d4d94074d6c061b,0x36501eaaeac80681,0x23423650204100a,0x855320d4c835320d,0x813a108201da4000,0xee0950950d801506,0xe0821827421848e3,0x94c835320dc30c52]:=by decide +kernel
theorem a12:Q 96 [0x3069a8b01d81046,0xb308003068102080,0x18764a0068da506,0x68dd604e84e882,0x1da489c48ac927d,0x870a7c90456293e4,0x824924877c120820,0x50492466e4825d24,0x1040254066187825,0xd981826409248808,0x2050653b0d1f2195,0xc95041009066163c,0x50909c066d30d1e4,0x49c4932020e0650,0x60b26d333b0c7e42,0x72ccad303df130c4,0xb69a12b1249336d8,0x67eb6576db6da4d8,0x66fa58683dd17a3b,0xa66457f0c9c3e9a5,0x86e14bcd33324648,0x2c9774243af09464,0x8f4ba5c32f9464f8,0x799d76cce673399,0x245243720930c1c5,0x990cac82cc21248a,0x2c0058a237618fe1,0x2129659906615782,0x5d9a2cc830459024,0x92203b4a32b8192e,0xc05fc86572d41040]:=by decide +kernel
theorem a13:Q 104 [0x1,0x41d38145a0014090,0x2e40000a08428000,0x2a006a7388e7d0,0x40012baa30035104,0xa80e801e250e5c20,0x95651600695d704a,0xe5520008826404a8,0xa2d000438f405168,0x1421af8141028000,0x24a91a01a0d1881,0xc7c65229906a3590,0x68102084486ae108,0x2726a469a3871bf8,0xddd1646de690cdc4,0xd64d64d1b3f3c8d3,0xcd64878ab88cd16c,0xb200986ce0501b00,0x640a00028205132,0x28fd8000035f012,0x1abf234f413a2de6,0x56000921cae45a04,0x5ca745bccae02c72,0x80879913ab900306,0x9a8b00d020411b2a,0xc00183400c2aa50,0x354801a34760408,0x2344095084100ed2]:=by decide +kernel
theorem a14:Q 112 [0x18,0x922380a800000324,0x209d016c10f1c200,0xc4838921f880a8f,0xf83e938460801929,0x504a5612488c1271,0x248fdc925a60a149,0x44a40e2486e8200a,0x6414104aa4092055,0x110080d444032a14,0x91b2492495000217,0x87400d6213907c82,0xe8200051903d4600,0x6bd4080e87fe03a0,0x64923f7410f1d11,0x1851ae606492b925,0x1487de000541f380,0x83410008f4087be,0x200211a0840000,0xa8354e711eba08,0x157479e0d5104a,0x80e83712878e104a,0xb382572a9484ec23,0x88e1dfcd8c1dbe9b,0x183bd3630dd308e7,0x248ebe6c60e9f13b,0x1daec711cfec733b,0x24b123af4104ea15,0x208244a082741141,0x6a20872e4820b492]:=by decide +kernel
theorem a15:Q 120 [0xc492dc,0xa02a00005000240,0xa13a02e4120b4012,0x1100001d0400f60b,0x1080003a0cc49f40,0x10682005410885e1,0x2a08140109d308c1,0x39895e225649b4,0xc230653363a680a9,0x418a6066d208c142,0xc8a1b12d208d511a,0x84a750d46ae52331,0x849f9ce29198ae66,0x2b98a62a29cacb10,0x9d453990d1dc9213,0xb08e53892f36334d,0x2c6d4729d8ce74d8,0xc244729d89243f24,0x83f34d8e223d2e67,0x5d8ec7338a2f63b7,0x28923c90e47f11a2,0x477237a38919c8bf,0x8f38915f9c79c489,0xfc911f921b905f9c,0x47cf88f5f1c5179b,0xc71001a25012c636,0x4574100a89408910,0x3c209d6479e0169d,0x45128274409d8ea4,0x2a005429ce244f4,0x100310e801a98a00,0x8637a87fe104ab28,0xb095003c12b95495]:=by decide +kernel
theorem a16:Q 128 [0x4924e2979223ca32,0x7149c9c4b2f531fd,0xf7d51fa6bf7d27d2,0x8ffa517f486488c9,0x519250f259649ac9,0x1fb922325464924f,0x24b2c965924e7c48,0x23124af411e93ea2,0x4104925074492812,0xe805460924924a27,0xfc03b0212492000a,0x8742c4f7468b5000,0x5ea218b5081ba4e,0xf0e844939d1a2d40,0x7de9d45220364f20,0x769d26480c82480c,0x1308e6c64c4df901,0x9c924828c907cf24,0x83a79200005400d4,0x26fa095168015003,0x5104a8b42a006894,0xe84e8b51ac0f7d32,0x154172354aa56427,0x626bcc4cf88e263c,0xd8c19e9a3736339d,0x3633926625fce492,0x5bcd8c933ec76c71,0x45ec763b1d880005,0x44aa46d04a81d801,0x506e89509503b0e8,0x751282746a910ea6,0x402f04e80da552a0,0x1312fc054003100,0x45095016c80a00]:=by decide +kernel
theorem a17:Q 136 [0x15003d,0xa5e951680157446,0x6a163d2212a2d5,0x671e1460068ace82,0xa8aae2d4c8217a64,0x2ab21af8d52a9504,0x898a5f83a0801e4e,0xec9d02d2492662c7,0xe24460e51e249d89,0x846a0fa8c1c54f18,0x1d803b109f6586af,0xb6f4927161c911e5,0x19257fc495df0cc9,0xf7d51fa6bf7d27d2,0xaffa547f486488c9,0x51924949c9199326,0x724d6492dc83e417,0x24464a8c9249e475,0xe34f246648cc927b,0xa481f504ea092518,0x392417281f504ea0,0xa409ac22b7c4820,0x972006d204959c46,0xfbe81efa0860801,0xaf7d4e816fa0fa6b,0xcbdf7d29f8f41f7d,0xfbefabdf7d0005,0x43a006b157d04e8b,0x40043003f7d44316,0x87400d1251f4e8b5,0x1ac101d3a8ccbc3a,0x895c80da753ae93b,0xc07402ab8bd8454f,0x2a3a08d168043043,0x35e94fd0218218,0x5e945d1a2d407feb,0x902d01af573ec28d,0x4432194dc6271209,0x2481e93efa093e82,0x43a0801929d02d24,0x911824a8f1249308,0x26a9e09249289249]:=by decide +kernel
theorem a18:Q 144 [0x3,0x120924813d07d048,0x541003252a05a483,0x1124941c90092482,0x892500005400d42c,0xfa09516801500351,0x4a8b42a006894e8,0x4a8b51ac2a990aac,0x951aa552a3024920,0x9747bea04820064a,0x54031124943c9048,0x5124a0000006a62,0x82545aa94c00a851,0x4a8b4001e253a12,0xa2dc15405a03412b,0xb14aa37120938984,0xaf4127684e3ea241,0x2491494092490dc9,0x24464820bc488f13,0x8924ed09e4924919,0xc25127624e2cbe24,0x1249c4af412713ea,0x2412491494092492,0x2324105924924a84,0x924b2e128924e044,0xd96044cb020944e4,0x32a01941d81c9519,0x2b00ec09b40000a8,0x50b2e8d16a0000a2,0x545a80ec2a1128d1,0x6a7420aa5594c8d7,0x320769509536568d]:=by decide +kernel
theorem a19:Q 152 [0x90260b4f02a,0x225424a886c90278,0xb9f35ee4da2cc886,0xcc0c854f424e6005,0x24a1b204cb8e5bfd,0x7b98b6f3330dd31d,0x1b94e98e9af737be,0x951e667d933ed8e2,0x44fd8e86d3b66733,0x99cce28b90278b5f,0xaf734c74d34c73b2,0x9d35ee6f7d29fcde,0xed8ec74369db2bb6,0xc74d369a69b1d094,0xb2490799b625fed,0xb6c76924cfb0d9f6,0xc269363a09a6809c,0x4c249982b82b92a3,0x2560b66676d368ce,0xc260a8200792a325,0x40b49c4b4c1c4e1a,0x83ea304b4e303b14,0xbf0076056ca62490,0x492449e83e82708c,0x194938b3f09d8883,0x324188924a4e4804,0x92487e4828921924,0xa24169e69fea027b,0x8fbe83efa151ea54,0x24a890fb17be945d,0xf7f7efa01492f5d]:=by decide +kernel
theorem a20:Q 160 [0x121,0x3b2329c5df9a6c66,0x9a6661ba738924ae,0xf3624bbb638919f6,0x86d3b667145ec763,0x999099308e62ebcd,0x194c99980c101d0,0x4908bf019076f222,0x70385cb03a658127,0x13903b6381d84781,0x976d333b4db19992,0x70226c56596044cb,0x2092721950080c1,0x195c0e4a8c958076,0x44aed2056680801,0xc8951269308e6c66,0x9018203a09273019,0x399100a801500353,0x141001512baa3003,0x515412a150a801ef,0x515bc20a50aa6400,0xd2bae09509090192,0x6980081412d7959,0xc00a80a8c5a70950,0x12a28b40004d3cb9,0xe80a2d0012d7808a,0xae0516842821002d]:=by decide +kernel
theorem a21:Q 168 [0x9c0ec34c0e1812,0x70d8460ce74d36c4,0x4abf83b63815b1d9,0x8ae936c4194edb6,0xc66d8886e0ee0e83,0x93b80b5460973c60,0x762c7e00ec49fc0a,0xc38fd913a001ec9d,0x9a69b1d34c493a6d,0xb1db6c4d7da43766,0x76d892f79209248d,0x1460971c12092492,0x9c230673a12495f,0xe13b1124ce092492,0x3c90512387249526,0xd88329db19b6221b,0x892f7e25a60e24bc,0xf8619a8c12df8c0e,0xc587c01d890f8158,0x6ffb226267688cd3,0x4d8e9a6249d36c4c,0xfdb6c4d7da43761b,0xbed89c0c172c0e9a,0x658126124e40ec47,0x7d8478197611e065,0xdb6999db0ce6676c,0x6666427179f08e53,0x8bbf0dd328e53a69,0x8b6f0dc238a3c492,0x57f270ce499f4b89,0x8e497237e11e976c,0xc8efc6df86786799]:=by decide +kernel
theorem a22:Q 176 [0x1262,0x4c06480480c00981,0x50400e25444a816c,0x6130032330150d9,0x11226c7480b93135,0xf609c13493404e90,0x9274c15c15c95192,0xb05b332b2bb49a33,0xa33b249232135e32,0x8d66b71464270a35,0x292328d8a328d84c,0x651b1151946c652b,0x1951946c6633198c,0x80005400d4e71412,0xa0012801a8825405,0x400f129d082942a9,0x90034aea82542420,0xd02a0801c4a816c9,0xb4c2306533693422,0x1b018203a0064253,0xc0543644000e8540,0xd42fba0aa545a00,0x5400d4412a2d0a80,0x1a253a13a2d52e25,0x7a6400d6cc8d52a8,0xd106c0801c4a8936,0xc0ca66d26c443620,0xe8243402a1b2200,0xe801a98a09516a,0xa53002a14412a2d0,0x6894e84a8b7055,0x1680d04aec52a8d]:=by decide +kernel
theorem a23:Q 184 [0x124a5,0xbdd12808249263f2,0x5404915026120148,0x95543512acd812b2,0x286c05d345b183f2,0x8692647f49648cc9,0x1192087246648ce6,0xc09c8602e0b644b2,0xfd999263f244648a,0xc96592cb90448437,0x491488e31be25923,0x3c23c07fc9bc3314,0x288c140a06145100,0xec583439c64c3847,0x8c5f857936969143,0x13a861f514454514,0x596307a91192230c,0x2e2bc4963319e223,0xc4c0f8a6c514598c,0x1e28a28a28a0e145,0x145146a2c1087188,0x408c17fc91588400,0x539c4c0e82545a,0x542882545a0625,0x17fc2545ba508234,0x6bb1946d654aa355]:=by decide +kernel
theorem a24:Q 192 [0x1,0x4924904107120e2,0x4cbe819603a44a13,0x92241c2a1a606500,0xa59550d595d00b12,0x1a09018a430fc50d,0xc66fc4b246784781,0x4f867867a4484374,0x12452189f199f12c,0x919e11e04fe4de19,0x820fa4920e24cde0,0xe24cce819748b427,0x2249d85db4d8c2fb,0x63b6c74676c41041,0x582082083283283,0x48a0820820826470,0x4131b834fbe82082,0xc105aac904105820,0xca082c162b25d059,0x2082c909820bd221,0xdd048a4313e32fe,0x259233c23c097c9b,0xc33c2886850c4f05,0x10a06c28a058076,0x2c02e8738c98708f,0x195f023f26c51451,0x7514508c4e051451,0x47628405145186a2,0x8140a0762ab0aa73,0x761544664f15aabb]:=by decide +kernel
theorem a25:Q 200 [0xe513a39cfce,0x6f8344e5e7274718,0x4e3f8f38f4f9c79c,0x7938b9c3f937b9b3,0xf9c4d2f8e38e6f07,0x8e2687000014e713,0x8ba0951680150a20,0x6251afc2545b959,0x42035970d8aa9546,0xaa53026387814003,0x10280d8000a0a146,0xc80a0e0e28200d46,0xc49bfc9027a812e9,0x39504a54129512d2,0x71249adc904c8c90,0x4024924928975624,0xdee820824104aa08,0xd240a8020a082540,0x248d80293a91a92a,0x91bbc000dce02c6d,0xf36b9b3d04e8b401,0xd30bd40d8e9d169a,0xfe5601249add3a2d,0x24166b0828c10cd6,0x492486c169d46af3,0x539a7c018934b814,0x51681a0468f00,0x9011a10a0900033b,0x80000a7389a1d04a,0x8b400a85104a8b55,0x298189467f095067,0x7d2ca101acb86d65]:=by decide +kernel
theorem a26:Q 208 [0x5318,0xd9e7d04a8d400344,0x7870951230e844a0,0x3554a7816c84006d,0xdc306c16954abb2c,0x700624f2e0500014,0x6c120254503608e,0xde05168285028200,0xd8031278f028078,0x70001448c0240a11,0xdbc04051c9211001,0xdfc0000539c4eee8,0x2540ec00a85104a8,0x1dab9b03128ede12,0xa037a5642035570d,0xaca9554a6001b058,0x8095145a0098eae8,0xa2d00516846e702,0x8b41045045040168,0x84e995131d9c44a8,0x96c9b69363a4d888,0x6c89086cda080c00,0xc92450d4b494caa1,0xd7d4e552b948cc61,0xd5e629198ae6738c,0x2b98a72a28b98b1b,0x7d4d241dd3273213,0xb08e63a7cd8c374d,0x8cd8ce74ccc37145,0xe9b124dfe49b5e6c,0x4991ec65d8ed9597,0x63b1d8e3b1cce28b]:=by decide +kernel
theorem a27:Q 216 [0x4b4881751,0xd5101ea28884cffe,0xa22a2ca2c7ef5220,0x1c57892c6633c4ee,0xf88f5f1d98a28a28,0xa284e84cffe05145,0x145880ec51751460,0x2c34502c15585585,0xd3fbaa3cf8d8ad5d,0x98a28b31fbc51476,0x28a28a2e140a2107,0x31083b781e3922b1,0x8a85828a80ec54a,0x48948928943f3c86,0x38f43047017f28ce,0x969143efa8a22a22,0xa28a6c7bf5223248,0x89f5cf9f892c6633,0xc447882df1a038b3,0xa89145c0762a1b1,0xedc987db5927c726,0x125a648ac9d98a28,0xa28ec51443df8145,0x1450d8a0902ea28a,0x31edc0a05d467612,0x19cdd85d1182bc56,0xec3213b1ebe23b19,0x8f4f363067a6c636,0x79f9cec669b19ce2,0x3324f2f39d093c7c,0xd89323d8e2777d8e,0xdb1c517b1d8e33bf]:=by decide +kernel
theorem a28:Q 224 [0xa28a28a0514,0x5140a0514516d028,0xa0014422a6210897,0xa342b108a28a122,0x3c51454281d8a28a,0x2814422107870887,0x40f82b108a28ec5,0x14514043f8145150,0xee28a820fc514002,0x8ec0a05495855850,0xde86755460c715ab,0x8a2924a17c5140a,0x28a48a036051086d,0x88474c215fd15884,0x51459909e28a3b14,0x5145c28d45140a28,0x841cc420d8e080e4,0xca1c43309908e120,0xfc13b0db1edc65b1,0x2cbf6664a0dc935b,0x923f724564b2c514,0x5028a3b145145021,0x73108417851a158,0x8451664138a28a2e,0x145d451a8a0420e6,0x210a3081f2667e21]:=by decide +kernel
theorem a29:Q 232 [0x28511144142c28,0xb00ec54b43ad64c3,0x91cf847857937312,0x2e1b1edc965fb332,0x519e4b2c911922b2,0x5364ac4a37c6511a,0xebd1092519e89049,0x2506f012493e3ad0,0xd149d49985275249,0x2402759969922748,0xb2381db4da4c8922,0xbf49648cc937b924,0x37279648cc5160a2,0xea28aa231c0a28ec,0x5145140ec5140a21,0x1083983738217e15,0x88540a8166d94463,0xcd34d01324c2bd0f,0xa73d0e36fe213e86,0x61b0487f04924ec3,0x6c847d8f7e32db12,0x8bff49648cc936b9,0x241f2419e48cc9da,0x22df22be6766453c,0xc49288f84a17c9c4,0xa13f6db1fbf6c827,0x44f8af764b198ccf,0x1e6cf25b905c6633]:=by decide +kernel
theorem a30:Q 240 [0x1,0x80c0603a59497d20,0x31daa0301c6d1df4,0xa19c063b55176901,0xa2e84c061374774a,0x45249d23f122ea1a,0xa243d45026a22542,0x4942fa88c9120e2b,0xc4963319e3d3c51f,0xf8a6c0002a14e714,0x7fa08001d00348c4,0x12a88218dea42b84,0x12aca2c2575c3321,0x29b258948c44e036,0x9363f7c2457e92c9,0x199279724664911c,0x9e5cc30049236d22,0xd11d8f7e3128f7f4,0x9648cc9199223241,0xae4f2e28a2914470,0xba4985789648cf1c,0x3f12ff0cf26d4d86,0x4813a22845a22b6d,0x908f8915fa4b251b,0xe48cc937f9243f26,0x4fe2802802da2803,0xb1420907e14291ae,0xa148ef91ff42b4bb]:=by decide +kernel
theorem a31:Q 248 [0x2,0x5a273e271d435451,0x2bea243d45945914,0xfa203e489974c3ee,0xc9633199e9ce4e4c,0x72378cc672592929,0xbfc2bc9b74d7a69e,0x4b994cfb0e4b932e,0x98f4c3c974c95799,0x20f34d8ce499a128,0x9f848cc991e403ec,0x33d8a5fe1db0cf62,0xca5df0cf6296f99b,0x8018540012650468,0xb400c2a1d0aa452a,0xa90034a8ec089225,0xc2345a8208d1ac11,0x903b46a34009671a,0x27424af848844a09,0x11e104d13ff8c13c,0x824957158cc671b3,0xcfc6d29f1b22bc6d,0x36082080c1541041,0x718da53c1045008,0xc15410410414438,0x22805da4fee080d3,0xa8a0c1a6904141d0,0x41240a0800454254,0x10254243f8d90d5,0x882702552294719,0x8cd1497c6d468837,0xd14d8a28145d4540,0x503b1451451421dc,0x50288424fc42126e,0x23fe856176000185,0x40491412a3500309,0x37022486f0951a87,0x43a9148aa400d041,0x3a037044406d2a95]:=by decide +kernel
theorem a32:Q 256 [0x20fa4e,0x2544e819712a1f07,0x12a17054456d3425,0x6249249d8faeb467,0x6c74db63b6d8edb1,0x4104166b4a38348,0x20b041058328208a,0x828f70650410416,0x8ac145f83efa082,0xc167cf0692426082,0xc105ca0824820b04,0x16082c90d82c9041,0x73283f0d10493eca,0x2d914eb129bfdd92,0xc919923324e8e492,0x3c9e5a5222843548,0x8a9941f327dc6993,0x9e123f2445bcca07,0xc2bdd92f0cf1cff1,0x21f26f216c1204b3,0xa8a65b69102f2436,0x4407cc9afc4b2467,0x8f5f93ff88ff9369,0x689f78ad89c75145,0x122ea2da2c8af522,0x313df244dba69f76,0x4b198cd3ce9df26b,0x88c669bd0542c504,0x5114a6d1293267f1,0x2c919e39be267e4e,0xbe4de8902a45165b,0x49249264c7e25923,0x3c72fc477d487c33]:=by decide +kernel
theorem a33:Q 264 [0x8441234252291,0x44a25148f218e3d0,0xc52fc11c4d8002a9,0x295d0b5001246841,0x6412a10468499859,0x39a30a93c56c88d9,0x5da8a1a025228a28,0x828a28fe430e7a18,0x75f84a790a8948a2,0x911520540b069223,0x1e6870ac939e871d,0x5f127f50c184e994,0x8e0ad283328fc193,0x69a69a29ca916da4,0x939911b24e708048,0xb09b4921f7c49265,0x13e719233ca37c23,0xc0f7c9b005812aa2,0x10d1289650fe719,0x233c23ca2fc0efc9,0xbd04095122c26d21,0xf7c452650be25923,0x3c74fc497c0e7c33]:=by decide +kernel
theorem a34:Q 272 [0x3704154002420,0x82b82db248b2f999,0xa2a9728388d115a2,0xcb49264951231435,0x2a97aa28919ca219,0x2a02d230d0994d3b,0x92498692a8f8682,0xe40d82e22880c060,0x301d2ce2e9018ed5,0x180e9e6954380c7,0x643a5dc5d203455a,0x4068b23ba4001501,0x2e5046d283168002,0x483a8874aa1c5a02,0x5ca3513d8b512eba,0x8274d6a4e4168d4e,0xe144342514ae2889,0xa16c28b00ec5412,0xd0e71930e53fe11e,0x2fe4de145514ef0,0x543b162145da01d8,0xa04d0e39930e3b3e,0x257e083e870b0090,0x69148a57826537e2,0x59233c33c23c0ffc,0x9b041249c4a9bd03,0x292082082e653392,0xc05445606084ac4,0x92493b1f9d6868bb,0x5d30bb5c08a0e1b5]:=by decide +kernel
theorem a35:Q 280 [0x26c0,0x9272b7d0caedb65b,0x2b1c9573fa4b2466,0x488c909792332466,0x28a28a3b145115be,0x5145143629248a2,0x8cad7028cec24339,0xbb0bb32f093ca1dd,0x866c09272b5d0cae,0xd962597eccc95679,0x22324564b2c965c1,0x44cac72451851951,0x85146c3558130fae,0x326124464aafc915,0x930c036246036436,0x413ec4aadfd25923,0x32554e4a8c908f92,0x33806c48c06436c4,0xb2fd9992aaf2553e,0x4a8c91592cb00054,0x3a16553a08d16800,0x2f507510c5a1d089,0x54fa345a8207d3a8,0x801b7512b901b4eb,0xa28a28a3b1450150,0x28a28a28005d4514,0x540a35142761219,0xcdd85d11a333f761]:=by decide +kernel
theorem a36:Q 288 [0x410000012e,0x1d32d4cd2c7f28d0,0xad32c000dc12a002,0x42082b82c847d924,0x56ffcb8d158b949c,0x46884dd165addd6d,0xe8124844924a04ad,0x9c925044b2d97ecc,0xfd587faa3f56bfe8,0xafd658001b820aa0,0x12e84e8c16cad7c,0x922cbe6668ac1ca3,0xe234650e8b2e0c31,0x286570db2d812cbf,0x6664acfc91192b57,0x24564b2c00005a78,0x64cb5334b474b3,0x7254685699692453,0x24a8918a22955cae,0x7d51448ce510c959,0xfa59bc2492632c95,0x97c91146188a28b4,0x51593ac7c26cac5c,0x26c84d995bac3f9c,0x7909f2b07c79c506,0xeacf557abfd5ee13,0x984e157784f0783]:=by decide +kernel
theorem a37:Q 296 [0x105132,0xf7c504e146542c28,0xb86a1644c3edac98,0x495eb922324564c2,0x100864bcf4,0x4b4bc74332546827,0xe86600068092f1d0,0x468b40340490351a,0x2d06aa125db8b4d4,0x1001b3544680da34,0xd5dfcc31286570b9,0x6c0965fb332575e4,0x88c965922b259600,0x28b40400aa14,0xdb4bb74ba7254685,0x6a149229925448c5,0xd4aa4573ea8a246,0x1a8864aebd2e9e02,0xc26914ea30924986,0x921b9206c1711451,0x6040045cb840d4c8,0x5bb8410354912657,0x3ecb2e45f3329788,0xd915b2cb9972e06c,0xb6f432bb0cae5b2e,0x3f0259722f9992b2,0x724464b2c91592cb]:=by decide +kernel
theorem a38:Q 304 [0x4051,0x68080a2d40000502,0xa85428e684702be9,0x81ea10012000c272,0x4014288503b02a85,0x42946983fe855d30,0x1d4228a28a48a28a,0x3b14514514514902,0x8140a2107310860b,0x82b7fa2b1080880c,0xf012e5046ca8b16,0x81c860384887ca1c,0xae71022e51b89ec5,0xa8209d0439273ca3,0x572280050bff0851,0x4000050a8554d36c,0xace2342b50affc51,0x400bf786a6db8447,0x8ae10003704a800,0x9742746082ab213f,0x2b7f248afbf925a2,0x332af88d10a7a233,0x986250cae0b6cb65,0xefe04af9fd259233,0x244648cc90a39233]:=by decide +kernel
theorem a39:Q 312 [0x534b1be996,0x99695f7b39e95f3a,0xf3e5a56ff8b37f99,0x517e2b573aadd9ae,0xccf965c6115e38b3,0x1c514516d5bb8a2b,0x2fc51594e05140a2,0x8000a211086d8518,0x623861c562114565,0xf8a2b27c5145028a,0x28ab6f145b532dd9,0x5e051086d8844218,0x7e17f1588455bb8a,0x281594ec9f40122b,0x25e16dc2a361b85d,0xe12591ec87418fe1,0x12492812c6724925,0xbe4a24315d12c77,0x637fa4bf467ea8fd,0x617fa16ff46628a2,0x8b68a280c67028a2,0x8a2da184e00b68b6,0x8a02d9c0a0508d84,0xd6d9ac5f21a8c2ce,0x2b36102814315c50,0x3b0020280b670051,0x4001429b6a14c4ff,0x546856a100062386,0x1f84c37617a08d16,0x80000cd4c1ff5021,0xa21f208617ab5f46,0xf27b16a08575c846,0x8ed7bef20768d443]:=by decide +kernel
theorem a40:Q 320 [0x14,0x5a00002080028022,0x6bfa6b3a6da8728d,0x6fd42b954ae5328,0xb5dc96b7a6b3c05c,0xa9198a452b4a4c97,0x51448c3510c95123,0xd099ed3b0915924,0xc3490dc90360b86c,0x4516af8000240001,0xa8208025347d38d3,0x55d0cfd11a0dba19,0x810011a8e11acb49,0xc323c2081aa22de4,0x4996a7b2d17917b8,0xcb0e236435ecb2e6,0x6a381b321d0cae18,0x6576cee5b22bf025,0xa1fbb25923324464,0xb4fc90d3923301a6,0xe000950000044d2f,0x4d0744b433ca3419,0xf433000355693e00,0x31fc2082b820aac8,0xa7d92459ffbb25a2,0x332bf88d10cba233,0x4d1f54ae5328b45c,0x9687a683c47167fa,0x45263ba8a2460cd1,0xc9512311098cd3b,0x944f924c1992cf7,0x92228c31188a2cef]:=by decide +kernel
theorem a41:Q 328 [0x90,0x99a04f04e33a68cf,0xb34c138ce813d312,0x498fe2249389c13c,0x13d2ece82f04f521,0x341e965492ca2662,0x86a352ca28a2a8dc,0xa4aa22a1a8d9b286,0xed61b2c9acb0d86b,0x228a28ba2e5c565f,0x8a28ba85ff817502,0x81751996d7b67c2a,0x28cec35339ba2376,0x10ef8add8666d78a,0x32a14c8afc2865ba,0x5fbe146556cb8f14,0x5c3508658986a6e3,0x26125b4e488c90eb,0x9308001aab67d445,0x7a16a0a809b2e995,0xe105566c7a082572,0x4aa30d4ce68c2d87,0x15a223461000341a,0xa849afe80b4d0004,0x90351a2d0125c3a3,0x45a8200366a88d01,0xb46a345a0d020468,0x3409a8469a530ca7,0x8206a88c7912661,0x65aef5371963c46c,0x873d98665cb8bb32,0x7d0caec32bb65b22,0xbf025adfbb259233,0x244648cc90e39233]:=by decide +kernel
theorem a42:Q 336 [0x12891bdf,0x622511112092492b,0xaf24902c24944938,0x8a0804ea92012001,0x80b4a228434556a2,0x410545d38040aad1,0x41015b1289288593,0x2bfd450d64c340b2,0x36fd286c9112636d,0xd22464bd1e929604,0x9255ef0184928926,0x1a492013a8a28a28,0xba86e116d145b44c,0x40a28a2ea2da2ea2,0x880517516d145b71,0x20362e545d42a2db,0x85d40a0504104104,0x1041041881041041,0x1820831020820b0,0x5820b05abbc146d2,0x820822920822820,0xb49225448cd54352,0xa97aa28a1a8d2540,0x5caa221354ba46d3,0x9254349d6481b05,0x8208208208328348,0x32834cac31410410,0x41941a557a370104,0x560991c1a4131b82,0xbc0832832832832,0xe219af620cb827b1]:=by decide +kernel
theorem a43:Q 344 [0x89448dec44a2222,0x502892567e492488,0x6930925124ea2820,0x13aa48049bbe8051,0x14a1a815166e0142,0xab52015a9244a891,0x8a1a954bd51450d4,0x692a02d951109aa5,0xd27518492a1a4eb2,0x40d82e22894c5c4a,0x840245f40f492752,0x40b6923514902024,0x9597a24904929123,0xd77371e225110940,0x82492b2780816124,0xb75c9421a492dcf1,0x41009d524a288434,0x556a48000105458f,0x8040aad141015a92,0x4512a22a32954bd5,0x145194692a332a88,0x84d62e91b4c251be,0x4a83327192228c66,0x328a2db8f17a256e,0xa7a27b8fb1020fbe,0xac3e03efa05f758a,0x210df510c5040f75]:=by decide +kernel
theorem a44:Q 352 [0x383dc0f,0xea03d5602bdf7df4,0x2a3d4a85ef205bec,0x5efab5f43df50a92,0x430249204f503c80,0x9203252a0925506,0x22495ab920942a24,0x94209108688348a4,0x460cdffc4b246784,0x79bef83df9360000,0xd46fba09516801,0x50a2095a662e2d00,0x6894e84a8b56550,0x468ed0ca8d52a8d1,0x4014016d140b4500,0x25a7a8537bd377d4,0x24c7fd0ad2ec2480,0x48275126848d015a,0x928b470a464a4826,0x9274002046802041,0x8104a851181265b,0xcec92d119967c46c,0x879d919849009040,0xd091a12340b512a2,0x8bb708949209a49d]:=by decide +kernel
theorem a45:Q 360 [0x125ca,0x25c6ea2466292a8a,0x4e2f51450d4692a2,0x8884d73e93a8c249,0x50d27592228c361a,0x894c5ce27db65cbe,0xc9f7c4b8df764b24,0x664b4c919922b264,0xfe264fbec284e1fd,0xdc864689b65c7e2,0x61a99cc96eb93092,0x2b25a64aec249041,0x2081a1234246816a,0x4a2e1d0252490348,0x348208208208208a,0x82dff06506995bc,0xe0d3314c820834ca,0xd32adfc18b90411,0x5820c041061bcc06,0x9145140ae275bbb8,0xbe16dc2a37078ad7,0x6e27145156de1c3f,0xb6db8f0c2e0715a,0xec5005168080b68a,0x5a28096cea14db4,0xe1750fb1ff42b4bb]:=by decide +kernel
theorem a46:Q 368 [0x126da68e7f73bb9b,0xf4cac374ce679a69,0x9586e24905924af5,0xe12a926e976d8dda,0xe976d65cae35cbe5,0x304149940ca96041,0x540402901128ca1,0xd155a9200102ab4,0x5040568000000093,0x93d12d34d0ce395d,0x7fd49fc00004023,0x40012723a25a71fa,0x19c51a0fba19820a,0x4ca06549672782a3,0x91c14908946528c8,0x46a4908a2e52e525,0xc832834820820820,0x8208a0832832832c,0xac3069813065071a,0x410415e7831020ca,0x8301941066b2c06,0x508240d091a12340,0xb524b252251908d4,0x1028032249246a49,0x669a8e3f51946a59,0x4514c51a484f9514,0x5e3a5267c76c76d8,0xe3246633198ce28b]:=by decide +kernel
theorem a47:Q 376 [0x3499d8e26d33af,0xc4901241208141d2,0xedb6541141036a14,0x35246a5228a28944,0xa0ae430e7a18e7f8,0x2389b820122c26d2,0x48e8f12499d6fad6,0x48cf39df08f085f2,0x6d2d23abd451d4ea,0x28a22a2da6cbdf52,0x2311923a7c57892c,0x6633c5cdf888f14d,0x8aa23861513201da,0xd0e6dfb0e733e74b,0xe15e4d8a94445505,0xcb0a2a5a1d6b261c,0xe87c23c2bd08a28a,0x28a284e8f028a28a,0x3b142028a28c3514,0xa0511585539bb0a,0xa231078ad58749b1,0xd34da124e249276d,0x9d0fb6db6676d2c7]:=by decide +kernel
theorem a48:Q 384 [0xd0,0x436210d034523a9e,0xceffc4b24678478,0x67846f866083e924,0x8389783acce25dfe,0xe8b33a244924eda,0x6ce9fcb467677bed,0x8eda66e0820bb7c1,0x65069767b0c1041,0x45041c69041057c,0xe0fbe8208ac10490,0x4194115badc56098,0xdc1a490992eef041,0x24360b241773c900,0xc21321b2446676fe,0x25fa33ced7c33c22,0x7c9b0000a851dae8,0x20000033523104aa,0x2bd4430a916ace97,0x4c843b16a1825048,0x168a4460cecfc4b2,0x467847867843f937,0x2292288a1a4930af,0x12c919e763e11e19,0xe4d8a14445110a16,0x14580762a5a1d6b2,0x61cebfc23d287c9b]:=by decide +kernel
theorem a49:Q 392 [0x7400aad1b411ac07,0x400f3727d4c07082,0xea4424406d12134,0x504880d92098d82d,0x2157fef2f8694f28,0xf85a708ae8613cbd,0xa10b2d491a10152,0x4bf75219538db861,0x82b82389bc2886a5,0x1d5e28890a16c28b,0xec5412d0e71930,0xe793e11e127e4d80,0x2a93abd0400491a,0x105904a8411a1266,0x164e68c2f1f15b22,0x36577a4421ba291d,0x5f0678be259233c2,0x3c33c247c9b04124,0x9241c4bc5d664107,0x120c074599112241,0x208166c2bc843767,0x878a081b5d2210d1,0xa291d5f06783e259,0x233c23c33c23fc9b]:=by decide +kernel
theorem a50:Q 400 [0xf8f5,0x1ede82445a000033,0x523104aa21509c0e,0x987e105997c3bdfd,0x3210ec5a860940ac,0xe0f815112a16640,0xb64cf7799edf26d1,0x66443415a68c3742,0x4e621543525318f6,0x77afe7abccf4f999,0x86e9a52ce8dcd363,0x1bced79bdf585f3d,0x4673b638a3ff63b3,0x3aed99c51799cce6,0x42002a800026138a,0xa14f4750aab3c12b,0xa79ba5da4915346e,0x246289548a27d8a3,0x7d44ac48c4ea302,0x6a221b25120b4ec5,0x114ec828a28a28a0,0x2a05145145400ec5,0x145000a0502a1558,0x5585d79faaa34456,0xaaec0540014c504a,0x8b40542ae8515412,0xa2d540dea60b84a8,0xb552101acb82346a,0x9546801502209501,0x3a28b4001208d140,0x20981e0502a040]:=by decide +kernel
theorem a51:Q 408 [0x8fdf8843,0x42d1063fc890f8a0,0x1da19f7f8963319e,0x51e7a7e133e19e04,0x160bf5df9f897e38,0x3019566712fbf054,0x274d8e898ee3391e,0xc907db6c664ac5a3,0x3a33b63b6c41041a,0x41609ac104114105,0x82edf0419417d382,0x82c6f05f6efaf04,0x10582c56082c1241,0x5832820b058ac19,0x41a450d921304124,0x360b241058000000,0x84342011a04098c,0xe4a7d3a25a7cfa19,0xfb1ff425f527f000,0x127cfa08d168018,0xd4f47482345a0d,0x18491acb17c0b40,0x68208d1a9a846440,0xd1a8d34a62da28a2,0x8a3b165a281d8a28,0xa2ea2c568145160a,0x18ae2c888160aa8a,0xd5258cc66abe5f15,0x1aa9b492ca23597c,0xbc51546a5a332509,0xa8a2a8d67286b518,0x9ea3ab9d4ecb1bb5,0x92c83ba62b0d0005,0x4670784a809d145a,0xf8f7bba028210,0x402623814202a140]:=by decide +kernel
theorem a52:Q 416 [0x206e2,0xc89448be0b32854e,0x1f65bc8076a25a1c,0xdb861d02fcf87c29,0x7c9b000813a49174,0xd4004ca41407d04,0xcaf0a23424cc2cb6,0xe18602e2b65efeca,0xec58841451594f85,0x8601f28f8546f771,0x47aee389e40b464f,0xc86c891793401f12,0xc6633c33cf6fc287,0xc9b0412601f89803,0x830195664107120c,0x54244d8e8992e24,0x60e970176b325621,0xdd19141036afff0,0x220c7f4938afd725,0x8cc66a37b389fd37,0x2211ffefef7efb23,0xd23e2bfddf9e4b19,0xa8debe2774dc7f78,0x86c0b40c8790d912,0x2f20b73f1f12c663,0x3cfe7cf57c26fc9b]:=by decide +kernel
theorem a53:Q 424 [0x82082c1a,0x4105820820822e06,0xbe0ca083282082c,0xcf07df419410582c,0x56082c1a4104160b,0x15820920b0d82092,0x1b0592082e426605,0xbb05794e05c674ce,0xc3499b18ce09ce76,0x3363392609e482f0,0x2c9059333a486f04,0xf4b8178179dce84c,0xf721334d34daca49,0x9a6c669ce09ca712,0x2b2662704c905ed9,0xd0de0984c57a5d69,0xa4174cb4cb486e97,0x73cb2d32c11e7bf0,0x3fa71e6505cbfc17,0x484c172ca133dcbf,0xe42669a69653a133,0x4d8cc1394e9ce241,0x64c24cbf01789c13,0xda5c13ce82f6a426,0x83d2ca9248e5254c,0xc54c37546a594514,0x351b9451150d4ecd,0x2e50ddac36593596,0x1b0d641a69041041,0x411410410410690,0x6206506506506906,0x50691754882082c1,0x6020830360b80d2,0x2b89c5140a2865f8,0xaa06f027021128f1,0x8843e3c53e2b143]:=by decide +kernel
theorem a54:Q 432 [0xef49c4c2bc940c,0xb898538316d09489,0x2499b25ff2d99d19,0xdb1db63213b0cddc,0xec37427e699986ec,0x669a123386e9ce24,0x967bcccec7187639,0x5db1c52efb6ca54c,0xae523816a58c84d8,0x71905c25d4a96515,0x514651b945115114,0xeec97fca33b19233,0x196658ea554ae523,0xa11ea58c84e10e96,0x51451946e5144758,0x3fa88a7664b7e519,0xd8c9196658e28a28,0xa1b160628a2ca436,0x28a28a2b39c5d06a,0x2c1dc5143628b850,0x1b141628b9d0d8a0,0xb0db0f0a1b1a8b28,0x6d8723ede69a69b5,0x94e2c3f669b18db3,0x7e4675de8afd9bdc,0x13f4178b0f6d8e3b,0x1c707b63827a5c58,0x6816a949f5ea28a2,0xf416a592a66732c1,0xbd53ea8b99ca8ceb,0x3d15faa4fbfd9273,0xcce67321334d34c1,0xb949334ccd79a4fb,0xf04e419c924564c2,0x4161bdb3a1bc1309,0x8af609e09e9426c3]:=by decide +kernel
theorem a55:Q 440 [0x1254aa5f,0xaea28a2f545cce54,0xc510fd783a964a99,0x9ce2cff54a21f33d,0x4dffaa7b24e79939,0x52aa4905a96232b0,0xd5311c527e7a8a28,0x895144426d175114,0x8c24564a83326488,0xa31188ede92b3389,0x85fed16674591249,0x3b33a33a6c9b7cb6,0xc76c76d3372712fc,0x7c4cba986bb0c9c4,0xe27139c9e4bc1fda,0x49f7d687ef7d9192,0x4a67d43ec3249242,0x64ba4ca4c33d44e9,0xa724cce4d24ba0b2,0x4924360b24984783,0x2cb0c70690690650,0x6595860d32509820,0x8208208208a81041,0x41683831020ca08,0x3250650419acb019,0x532995ca4742fd32,0x9651451946e51445,0x4453b3265f28ce84,0xfc9196618cb28b90,0x99a609c674b29d09,0x9a6c633b194e9ce2,0x531e499be224999e,0x2f13827827a5c13,0xce82f04f4a1361e9,0x65e597dfb2136426,0xc84d977fb91c27ce,0x2cffe71e6461350b,0xa61e16e884e14e13,0x984e184b84d86c3]:=by decide +kernel
theorem a56:Q 448 [0x4cdb128,0xed3449f0311f9312,0x49336676676d117d,0xb61bbeda427443f4,0xa65d0e79b10de99f,0xcf34d333107c5c37,0x472be24969fc2467,0x1dd93aea2f45ed99,0xd76ccc3fd1786786,0x7990008684680204,0x108104d371223024,0xcc31d987b8cc678a,0x8d9173b29b492cca,0x2a3291aca5945146,0x51aca2f28a34bd46,0x548f6c72d8b32465,0x945c6632ca2c0c00,0x7ef8410c104ab2d2,0x70b273f0491877ee,0xc9688ccbced3445b,0xe88cf09108688348,0x6852271e0d0bfc4b,0x2467847a1cf85af8,0x67a2421ba09018a4,0x86fe85be259233c2,0x3c2cfc33c3304164,0x1058208328208a1b,0x4683482883283283,0x2832832834a36904,0x104105a3e0c40832,0x820c041066b2c065]:=by decide +kernel
theorem a57:Q 456 [0x5145145d4362,0xda286c5b44c40a28,0xa2ea2da2ea288051,0x4362da28b682406c,0x5ca8ba8545b70ba8,0x140aa554a4523a2a,0xea592ca9981354a3,0x694b28a286a3728a,0x23ac53d4353b34b9,0x4376b24d65499a52,0xca32a320b499d1b5,0x1331464279451aae,0xa228d9b1ca329592,0x33198cc640c12a00,0x7ff8410c104ab2d2,0x70b283f04918a3c8,0xbe668b2cbde23445,0xfe8a6d248f314744,0xc4fd4471877a4aa2,0x93fdd4514651a4a8,0xa22136a7a4ea3095,0x392a324e3244518,0x633194516067f7e1,0xb66a3e1b27df1313,0xfdd92c91992d3262,0x1e48bdc993fe1241,0x690d5244de0d0d7,0xc4b2689f847a24f8,0x5df9379492291375,0x3690d926867e2592,0x33d12fc23d117c9b]:=by decide +kernel
theorem a58:Q 464 [0x1041041,0x410454683482883,0x2832832832832834,0xa369041041079062,0x419410602083359,0x6032a4a95492a28a,0x22545395110c978b,0xa964a9981354a751,0x8482c95099206c17,0x222a554920b52c05,0xca9188cac354c371,0x54a500f5145112a2,0x8884daeea1a91848,0xac950d26481b05c3,0x623b124ac09389d3,0x68b322644824102c,0xd948f96d88a081b5,0x2713007c4cba98b7,0xb0c9c4e27138978b,0xfb493efad6fdefb2,0x32490592492486c9,0x9498b3a89d34e499,0x7c9a497416492486,0xc164931570650690,0x6906506594194194,0x1a64a13069041041,0x410411502082082,0xd67062041941064a,0xca0833596032a95,0x52b948e857a96321,0x3843aa52ca28a328,0xdca288a88a766533,0xe519d8c9196618cc,0x659458389271315f,0x40d24a065041c483,0x18b084a4482603a,0x5c81d2e868a081b5]:=by decide +kernel
theorem a59:Q 472 [0x61621,0xd83452271e0d177,0xc4b2467847867862,0xf86785920d149187,0x8345bf12c919e11e,0x19e187e4de124523,0xf36924d167c4b24,0x67a2ff8478679369,0x2599754654651a6a,0x594514651b9451af,0xea32bf7b6396c599,0x233196517198cec4,0x924acce262beb320,0x9389d368b3222c89,0x4ed2886e9b291f2,0xdb5141036a994ca4,0x523a2ee999284d33,0x269946b29651450,0xd46e514454353b32,0x8ff286ed649acb19,0x64a7b7a493b13177,0xda2cce9912493b69,0xb26df2db1db1db4c,0xdc582e9b5c05b60d,0x45936986621b8436,0x6d10980ca4e6090d]:=by decide +kernel
theorem a60:Q 480 [0x2a,0x927bd0b50340891a,0x105904a851266164,0xe68c31a78cfb2236,0x619368dbe96297d3,0xce9dfd1dd3331af8,0x64e1f4d2c15e80bc,0xd333246482c915e8,0x4b61e1289323d2e9,0x7469e58cfe976cce,0x6733998cbcb1c000,0x2a14e71412a2d002,0xa14412a2d03129d0,0x9516a94203595046,0x8d52a8dc2c884360,0xd148a5783457f12c,0x919e11e19e163e4d,0x88300600e2544cac,0x9b6065336936221b,0x102c8076121a8550,0xd916024421a20d21,0xaa452bc1a15f8964,0x8cf08f463f0abf26,0xc001d00072a918f4,0x12a1b1680150a209,0x5a662e2d0006894e,0x84e8b56955411a3b,0x432b28d52a8d0005,0x600204108104a851,0x4ef024cc21d925a2,0x332fb88d9153b233]:=by decide +kernel
theorem a61:Q 488 [0xd82993efa06e9,0xe5e2ed56d9b5e2e1,0xaa09130cf3ce64c2,0x4c75c96992337268,0x78550fbe1289ef91,0x4885cb61628a6873,0x8c987477f08f0cbf,0x4228a28ba8a2847d,0xf028ec51451d8b10,0x1451461a8a201441,0xdab0aa7376154463,0x3f193ab093a651ba,0xd3279f12139a6d34,0x249c492493b6d1df,0xdb6db6cceda58f26,0xd1d7d25d2c52fa8d,0xd3bfa654370dd340,0xbe6960af4cac374c,0xb24564b69e12e92,0xee974bb6376ba5d2,0xed65cae3639e5303,0x44fba16a5400a38e,0xa04e104ce412acb6,0x7c209509230d05ce,0x68c31b715a2d3468,0x61471d0a1246848d,0x924d975219538db,0x86182b82389b1327,0xdf614280fa191a26,0xd9b1f8986a673263,0x7e4c248ac96992bb]:=by decide +kernel
theorem a62:R 496 6 (p [0x12a52ca4a998a,0x1a0b46a59495450d,0x46e514454351b34b,0x94356b241dd30d86,0xa492394953314342,0x68d4b28a286a3729,0x2a88a86a36697286,0xed649acb0d86b253,0xc288684a461c5112,0x142d851601d8a825,0xa1ce3261d1efc23c,0x347c9b2640668bf8,0x25d9b4d1ef060989,0x49241208205074b,0xb293f6d950411410,0x36a000aa518742d4,0x491a105904a841,0x1a1266164e68c31e,0x715b223657648334,0x5fe28484e03369a3,0xcf2024e24984820e,0x65064db618fc999])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (A (s a15) (s a16)) (A (s a17) (s a18))) (A (A (s a19) (s a20)) (A (s a21) (s a22)))) (A (A (A (s a23) (s a24)) (A (s a25) (s a26))) (A (A (s a27) (s a28)) (A (s a29) (s a30)))))) (A (A (A (A (A (s a31) (s a32)) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38)))) (A (A (A (s a39) (s a40)) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46))))) (A (A (A (A (s a47) (s a48)) (A (s a49) (s a50))) (A (A (s a51) (s a52)) (A (s a53) (s a54)))) (A (A (A (s a55) (s a56)) (A (s a57) (s a58))) (A (A (s a59) (s a60)) (A (s a61) (s a62)))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=m9 B p10u2d2 p10u2d3 502 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d2 i n:=f4 Cp10u2d3.safe ok
theorem a0:Q 0 [0x1c,0xf3ca21670af855f1,0x15a214f0a384ff14,0x718426f0a3077e5d,0x612f75a4c24eeb15,0xe2eb08fa4e175c8c,0x22e10fc420fc8ac1,0xfe2bc61067c3cc8d,0x260c704b8ac1ee0e,0xf023c2eb00be20e7,0xc4578c38837e493d,0x9b188e20d7d3621b,0x86238271192c7324,0xe3af4c938ebc138c,0xe263f668182e2739,0xd8c6c19f2732fcf4,0xfd15fb3de63afd0,0x1ffa5bd03d039cf2,0x2bdcee704f04e594,0x160b05ca0b61ca83,0x89c31c17286e96c8,0x2dfbe0b941713950,0x71386382e50db20b,0x3582d866b7fb9ac1,0x8f2c0d90582c3713,0x45660b6182d868ac,0xd661b05ec492482f,0xf324e2417816e5b0,0x57938974d70ec49c,0x4a312f053e6492de,0x24179264e25dc93f,0x413f9927125bf457,0xe825f7b0e49925b2,0xd823c94492d96d66,0x496c266324924b64,0x86c266324b6482c9,0x2d92eec4924e2417,0x810e5b03f938903b,0xe64944d70ec49c49,0x6f120bc932724c90,0x9e6494724c9c49af,0xd15fa06fc4819f73,0xef3926482c905925,0xb0d92892e925b05c,0x4c905921305b0c92,0xd82c564a24a25b59,0x92896d664a21331e,0xc4924e243780be5b,0x2b938946070ec49,0x27e649c496f121b,0xc9327128e499213c,0xc938981fa2bf408f,0xbde724c901fe4992,0x1b05c4c92d924925,0xb05c4c90d921b24b,0x65b15928928925b2,0x427aea1b01b86e14,0x5c3a94c37abaa80b,0xd660277750daa1b5,0x9ea530deaeaaeeb3,0xb87529807f54676e,0xb00bea8acd66eacc,0x372b45661b31ba1b,0x44372ca0b0582e50,0x5803e505c4e541c4,0xe18e1ba5b26b7ef8,0x2e505ca0b61ca830,0x9b20b359ac00e6b0,0x5c4cd6ff781b20b8,0x982c16c305c4c368,0x86ee6136184d86c3]:=by decide +kernel
theorem a1:Q 8 [0x92491,0x4c92a02d3bc887e2,0x8ecb0a7532892a02,0xd4ee28ea9d92a1ad,0x10e72a10d10e04d2,0x4e521361a21b30b8,0x134cc34267b44366,0x17016482c944ba83,0x70d72984386ec488,0x5c9107e242799241,0x7840e5b0ff938974,0xd70ec49d9909920b,0x897879f24c9c4bb9,0x265b91921b7c484e,0xc61f725fbf6315d8,0xc25fac73bc932416,0x482cb62b24b6492e,0x96d66486c90584e2,0x6496d11592132512,0x5d099ec92da2b324,0x16482c9749765971,0x60b0f782e505b0e5,0x4198e18e0b94374b,0x6416c98c161e7941,0x7286e12ecc2c1728,0x2d86eb7fba4c24f2,0xa4d905c4c162b058,0x2c360b05b0c16c36,0x6170b0982f624927,0x121dfcc920bc1d70,0xe7871c9c4ba1bf87,0x41dc9b1921b7c484,0xf321af31920bc2b2,0x712ee83bfb8bafd3,0x5fa2bf422fbd21fb,0x23241648ac924974,0x900f920b09b0c915,0x869c564819c94497,0x407f09219f456648,0x2c90592e92ea4994,0xca59495065d2618f,0x8a2a0b8572926994,0xb292a75c5154eb86,0xb0998d00d941c498,0x4cc69984309c2ad6,0x4a7ee2eb86b42b81,0xf50869d78d7a5db,0x10f6b0d7258438a9,0xad93582cd60b35c4,0xc168331c31cd60b0,0x9d2d935bf7dfbefd,0xf35b0dfbe833582c,0x26c9acd66b0839ae,0x71366166b619ae2,0x66b35c0d135c4cd6,0xc366170b819ad24c,0xa452f54e53bc861e,0x29ccb0a7532994ac,0x6a3ad4ee28eb53bf,0x42fe999c84c2ee99,0x9ce30faa721331ce,0x7107fa9ca21a2b38,0xebf457eaf6153b9c,0xce6733992409fb31,0xae23885bf6311c13,0x8cee4170c464b1cc,0x938ebd8c4704e338,0x98f24e3afd98d739,0xc45739d7731b8673,0x8d7e8afd037ce7d0,0x33fa5bf798ebd89a,0xc00fb197078266b8,0x9e09e22bdce30e67,0x145ee4270ec42663]:=by decide +kernel
theorem a2:Q 16 [0x994cae533250998,0xd00d941c09a662a1,0x3855ac94d24b328c,0x951ac8a9e28a82e1,0x46a594951b14551b,0x9405a15c0aba8eae,0x74ba5cb2bb592ca6,0x2b0d4ca657291c30,0x74cc64262ff4cc64,0x270a65329148e17b,0xa66321331c09a663,0x213851acc2d2ca32,0x8d8a328dca329d88,0xa88a3633816f9685,0x2b198cc66326a0cd,0x45baff754562ef17,0x39a83645bec316b9,0xa83661159a2cf351,0x6a8b1d515f8adc55,0xe68a9d912b9b0b66,0x1117c26c2dd3440e,0x6b26b26875c32e88,0x53cd44d043aa05f5,0x405ecb2cb3ca229f,0x642629764270d2e1,0xe592db21331b30b0,0x9b21331b30b0e7a4,0xc2663e430f8851d9,0xc466cc2c26632d82,0xbcb6896c668acc26,0x630998c26630998c,0x51e8b14389fc4ee2,0x6f133897d1622f84,0x5621f8587fe16638,0x598e161c70c785bc,0x27f0b06bc2c0feb3,0x2bacc04e6331c92,0x624cc0b8c84c4af1,0x9d7231b863321330,0x2e33a609c6723192,0x6635ce763304e73b,0x98ce05920b261207,0x788928c7704c1600,0xfd2e0982e2782613,0x127e4732133de442,0x70e0984cc7017259,0x8cc49123c05e0d82,0xe97190988bf46e4b,0x199587213306e33a,0x64633827190998c9,0x982739d8cd8c6704,0xe73836486c984a31,0xd2409e496f06f06e,0x32c88ff2391c13c1,0x396535ca0ba5cac3,0x5ca1b867cac381c,0xb4b0df82c174b945,0x60b09bca1b86561c,0x6d260ba59ac566b9,0x6070cb8311b9ac17,0x4b05d2c266311788,0x9c370cf05d2e360b]:=by decide +kernel
theorem a3:Q 24 [0x3a150,0xe85564996c82e827,0x46a00748640f0a87,0x42ab209d1a821854,0x101c2a4fa87fe13a,0x3f69d45661d4ea26,0x325d2d98d221d242,0x7492dba634ea7555,0x5d1fbba23550688f,0xbc7ce3df1eba2aa2,0xaba9375463cf51aa,0x8345268aa88f1d51,0xdf88d54196c76e3a,0xf1d3aa88e7d11cb9,0x8c46ed6d131dccb6,0xea2632d98d145249,0x229999265b1c7c51,0x14ac452a8acd248a,0xd668a229588a5508,0xd324fb070ea2286f,0xf1144324161b89a4,0x604d06d3a88ddc94,0x496c171388c46231,0x1555746deeaa8b23,0x67318d7d155131aa,0x5331f6dd65d55165,0x155131aa531abaa1,0x375a4c69eaa2b375,0xe4c271374c68baec,0x26309ba8acd13da6,0x594b292a359167c5,0x1505c28d4b292a36,0x28aa3522918134cc,0xa426c346b2347813,0x4cc34267b46b30bc,0xa1ad10e72a10d1b2,0x5d2e5955ac965315,0x86a491e495016954,0x458f14771852a924,0x5324a80b4ac51d4a,0x92a1ad10e72a10d1,0xc90efa49c0584e2,0x6956467f026998e8,0x4e14ab30b80b2416,0x4a25d41b80b94c76,0x1a994c925b4cc442,0x6634aa22b8884cc6,0x9988e30a55945a49,0x1e4919ba80b4aa22,0xbf98a8ee30a55210,0xba81ef42b8a42a46,0x4a80b4ec44261675,0x1d4ec05922b2512e,0xa01bc05ca63b0dd8,0x92466f9944905e15,0xb8bdc55e4e25d123,0xc3a0ee4e2441f890,0x9e6465e632417856,0x4e25dd2327121dff,0x7924d7e8afd0afef,0x487a46482c905924,0x92e921b241613619,0x232718f8c5c903b9,0x2892e813e12461e8,0xacc905920b25d25d]:=by decide +kernel
theorem a4:Q 32 [0x11598c98a,0x1f84729d127a649c,0x3710e24f24dd59ca,0x5541e462b9268ace,0x1aa94f4c9394a4fe,0x78268e99265b277c,0x3708e3af58ec645f,0x99273f7a5c93c93d,0x2ed99c93c93ccaaa,0xc35dd283bb7b5512,0x7f93dd15513daa53,0x75559bb1f755068a,0x4c9de8aaeded5759,0x31dd644f5513dcef,0xf68ba3c744c6eaa5,0x341a2ea2632dc289,0xed13dacfb60001d0,0xa8742ab139d04e8d,0x400e8543a157566b,0x209d1a8219aff75e,0xa218443a61635488,0x203a443a91249be9,0x10e8d55fda086ae0,0x369d4ea492e5224e,0x2dc452bcace29ca7,0x524eb5293a22958a,0x3ad4ed72b9f6365b,0x9ca9ca21c05925b8,0x882d869de5673140,0xb88909a21c453b39,0x4566886edce7339f,0x7df55249afe93eb4,0xc97dffa4933fd27d,0x8498a7d8d5b1a4fd,0xb1d8df7f637efd8e,0xc7e9363263d8e77e,0xb4dd11fafbf5507e,0x92fd125bfaafa4af,0x4494fec2ac3eb4fd,0x7dffb1b2dfa44724,0xb90ffdf61f7f7ebf,0x7fd1dbfad3f4d7ef,0xbebafd87d87de524,0x915caa61249f9ca7,0x622959ca3524eb54,0xcb1ce53b114af2b3,0x8eb46ae5533d24ba,0x218ee728d8fdf43a,0xf9ce223443a5fef1,0x1c4469de56739443,0x88fa48f8934439cf,0x30c67945ce5159ce,0x5124390c8643748f,0xe4311baa3e48ee46,0xfe5de617629e439d,0xced473b86f919c8b,0xfccec8aeeb227cee,0x1ce431190d47c911,0xc87fcc243fdf2231,0xff8e9f91190d47c9,0xdc70e34f21c3cc3,0xc90bc00a85400a80,0x1a8427412a2d0a85,0x400a801a882545a1,0x574478b6154aa241,0xf0a85400d585af51,0xc221d28b4c81cfa,0x642a821bf8d52a95]:=by decide +kernel
theorem a5:Q 40 [0x54,0x2a1d0aa442a910aa,0x551840002aebfdd4,0xc504a8b552980150,0x35104a8b42a0068,0x94e84a8b532154c8,0x1a0951aa551a924,0x9152e4996e288a55,0x248a96688a56288a,0x55229927d88a21ce,0x54452b016918882d,0x869d44b4f0268171,0x4453b114ec45131a,0x75db9c4623159892,0x43c4d7c237447295,0x5078b3e8965e2b8b,0x1e8961e1aa94e24e,0x638aff8aef84656f,0x11ca7151e4996f14,0xbe24f425b861a51f,0x8efe994729d34c4f,0xf86e11c51e24923b,0xcd0cfde9724c7de3,0xe7c23d2ed99498d9,0xf43a1cca4f12b395,0x7caae23c54654f2a,0x3e25b29f94dc665b,0x4996d4693f996d26,0x5b4996c9ee938593,0x9c46935196c99e49,0xf237a4cb633213c0,0x9cb7132d905c7be3,0xd72d88cb7132d96c,0xb6631c78d7cb6332,0xd8ccb663492e522a,0x998a5e951dc451a9,0x24553345114ac451,0xa9154cf672a22887,0x1146c05a4604d531,0x10988d3b4d6e22a2,0x24949e229d88c662,0x28ace3289ed24923,0xc88d33316e24aa27,0xb4922999a288a562,0x29548a667b395114,0xac4510e04d230269,0x14ab2838a229d889,0x25b88c4623110a85,0x43a150aba2348855,0x2215000742a006aa,0xd428fa09544f600,0x5400d4412a2d0a80,0x1a253a12a2d4c855,0x3200682546a9546a,0x48a49152cc5b88a5,0x5159c5114aa45b48,0xf2a352e09a314452,0xa898d229926c7114,0x4384675114ac05a4,0x6220b89a75128bc0,0x9a0592a229d88a76,0x22898d3aedce2311]:=by decide +kernel
theorem a6:Q 48 [0x5,0xbce82545a005428,0x80ed1a2d54a60225,0x3a104354a846e2ef,0xa30a273e61444606,0x715a2bb461145145,0x14517516d139c4ba,0xe05145175145d45b,0x44028a28a1b16dc4,0x82e78a2ea2ebb514,0xa35573628ef6328,0xaec2eb8e185d11ba,0x5c72d8add4d8003a,0x24ca16aa0011208,0x92542542c95082,0x83b1da46aa534614,0x4e7cc2888c2600f4,0x614610005404914a,0x84e8b5d958004483,0xa8d16809229d16bb,0x2b44a5423406d41d,0x8ed3a8d54a7cc2eb,0x39f30f223c400fcc,0x3cc2155400a801a8,0x93412a2d002a006a,0x2095168743a006ed,0x6c00d541a4624d22,0x1546a27b16aa530a,0x801af510c2545aa5,0xaa6400d04a8d52a,0x8d003a430e801ac5,0x7f413a2d003a150e,0x801ac82745a1d003,0x5ea2184e8b43ae88,0xc00d585a4716fd22,0x154ea2b316ab3374,0x887522006827406d,0x3a8d0a8543aeacc0,0xd541925bc4d74ea,0x2b30aa751845aa94,0xc00e90c3a4369801,0xac5775c84e8b5d8a,0x7801460068a1e822,0x838b43a006894ea2,0x47f09d16a440fdd2,0x2006821b780da751,0xa000430abaff758a,0xde82779846a00742,0xa1d0abab35904e8d,0x43a150e821af510c,0x2746a910ea443a91,0x24265b72d7a443a3,0x554a6827406d3a9d]:=by decide +kernel
theorem a7:Q 56 [0x3b1debaea3b5,0x4dce6df5477a8ef5,0xcd8ed5e551dea3b7,0x4daee9b3c76aeaae,0xaaeb0c2b339c30ac,0xc4608f15acf66000,0x1d0a80b24cb66c74,0x13a35003a4335f85,0x43a16413a3576460,0xd6e15009f51abc27,0x448d3a89a9c3a4ba,0x8a0036e98c90496d,0xd31a753aec21d555,0xd34fbaaa26973479,0xa1ccfe8aa8c2a94d,0xd49bbd355149a2aa,0x30aa5333bf6ccdea,0x96ccce65f32baa8a,0xccc9f232dc4e26ea,0x2ebab38996dd2ddc,0xe268acd13d991fb6,0x20c044a889502d93,0x6d26d2630b886c48,0x6824062939c63fd0,0xe71930e11e043e4d,0xe86427698c6f318b,0xe1ba6c669a739986,0xe98924bef3179e3b,0xb63b19763b33b1c4,0xbae62730f96c9633,0x1996c465b03f96d3,0x65b198003a028617,0x4000a8510468b552,0x980894e84a8b5041,0x2a11b8c1ea981d18,0x5139f30a22303b8a,0xd15da308c49204f7,0x200129504a540b62,0x2492f7920904944f,0xb0d8ed7e97ffd87d,0x69fa2bf577ec2000,0xa80b17dd04e8b400,0x430bd4076ee6d1a2,0xd01125ef4e8b6d41,0xd5d4a928d05cf4e,0xa35529f30bace7cc,0x3c88c0de2be61e61]:=by decide +kernel
theorem a8:Q 64 [0xa28a28ba8,0xa28a27389edc0a28,0xa286c5b43b00a2c0,0xc5145de83938a355,0x73628570170aec2e,0xb6e185de9ba7af2d,0x8add4d8a28a28b89,0x3d38a2ea28a28a28,0xb68a48a280d8a28b,0xb0a0dde28a0420e6,0x2106b71081dffa2b,0x143145145d45d45b,0x451463cf8145145b,0x45b45818a3d028a2,0x8ec1277701b145d4,0x5d43a49dfc06dd36,0x78b68140a0521c33,0xb3990e121c243118,0x27c5643a18a28a2c,0xc797145d45145145,0xc45145145146a28a,0x36028841cc420cde,0x80e2124561362e2,0x4624f1e2c08f0e3d,0x271dfc0b693b5149,0x1a8a49277704e249,0x38b9249b5c1289f6,0x1b1dafd3b7fb0fa6,0x67f476fe8afd4d80,0x3127670281405400,0x28146a01228213a2,0x8b427451a8405028,0xd4917650a39a8519,0x7d0ebfd15aa1a845,0x14514ebe286c5b45,0x1463ab9d3ce8e051,0x4514e7e7373978b6,0x8a727147a0538f8a,0x1b16d14524938b83,0x77ba6cf14e1e4bae,0x814e0e4930c35339,0xc309abccae3ff1d3,0x825c570c228a28a2,0xea28ec5144e7137f,0x8145145d4366f714,0x762ea28805143628,0xec517120dde2ed55,0x2e15d85d39c30ba,0x6a77472e5b15bbb3]:=by decide +kernel
theorem a9:Q 72 [0xa2,0x8a286c5175139447,0x8145145b45b45d45,0x100a2ea2da28b890,0x1b145d45d42b9944,0xfa1dc2a2da050281,0x5d85d3990e176174,0x460bf15babb1613a,0x644f816d9b516644,0xb8b26d3223c43749,0xb1d025448b09b486,0xe71149910fa1ce32,0x61c697c3efc0b7c9,0xb4b4887f550eea1b,0xaa886f4b948cc621,0x9e738a46629198ae,0x6298a9ca8b28b1d5,0xd4e64885f15a4e14,0x99ce1852668f498f,0x9d269b909d90af0d,0xc84f9908f34cac6c,0xfaf0dd8cd8ce7424,0xf3f0dd36249e3c93,0xa7cd8e26dfcaec59,0xdb63b141fa0dcb64,0xb198ccb66872d8f7,0xcb60af2da6f94505,0xe82740fa05d1407a,0x2d14039ffd1c79c4,0xfcfce27b7e71e4f4,0xfc9e5f93b39d1f9c,0x4dff8e389fdc57bb,0x258cc666c733f905,0xc7ae334d8a3b1751,0x4516d16d14501502,0x8a3b17514362ea1d,0x1a85451d8b68b68a,0x2a00e7e28ba8ba85,0x42a0d16d028150ae,0xc2ed4e185d3f7baa,0x34456eaec51451d8,0xba8a28a2858c6cfc,0xe051751751451458,0x81cdc501b54dee28,0xec50d8a0902c0d9a,0x58290e1861219af,0xc867df218f3e25e2,0xb21a6c763bd75d47,0x6aaa7d75477a9f3f,0x51dc6cf0ea9cbc76,0x1b0dbaeaa3b7436a,0xea8eb0c30c27c73d,0xf903d460a715c2bb]:=by decide +kernel
theorem a10:Q 80 [0xeba,0xeaa94f4a3a4fd155,0x26e8aa4321a4bc87,0xc90d121a49d23e91,0x7e4e2e8ef46ba28b,0x2d96fef99a43d20e,0x43f1183fc56cb658,0x2a02c8ff413a2d,0x10c2f5081ba8f7,0x468b5d958089477a,0x36ea74946928e7,0xe61759cf98791183,0xdc57cc3cc228a28b,0xa8b68b68a1b14646,0xf8145145818b68a2,0x8f40a1b16d16d143,0x628251ae1d14e1e0,0x538380dba0921c33,0xb6d90e121a33c86a,0x30778ac8708002a0,0x248a742745aecac0,0x2241d468b5d9580,0x922894e84680dba8,0xc783b1df30bace7c,0xc3c88f1073f30f30,0xa49324a83b4ac48c,0x497aa72887144892,0xa0ed3a8a2fe3a912,0x4368e1f0924983b1,0xde30a4dc78c24371,0x1e28b7c4578c2000,0xa809728d16bb2b40,0x124e8b5d95a0e8,0x9728d16bb2b25d7,0x50511a037cc2eb6d,0xf30f22349831f945,0x3f30aaabaebaaa2c,0x98d15513de0e53ea,0x94dd9dbaaa2ca2aa,0x2b388fa2bd529ba4,0x3e5d7ca29d5e516a,0x94d12d98cc68ba8a,0xce268ba1331c4d13,0xda27b1451450d8a2,0xda28bb0a31145145,0x143628b3219c0a28,0xec5145175145075f,0x146a28a042210731,0x834f81fb922b143]:=by decide +kernel
theorem a11:Q 88 [0x514515,0x3ee2a7bc514762da,0x13ce9df028a28b68,0xec26dfd02c0c5818,0xa28ec5b6069d71ea,0x4bc0a727043143be,0xa73c1a2c0c7b0c33,0xb6dcee19da8e769c,0x70978ae770808809,0xbf012e51a2de6568,0x1c84db8443e50e4,0x8b9468b7995a09d,0x9af424468e61852,0x67349c246711a4c2,0x4e934d3a4e116874,0x133e9970810d01,0x6821fb0316a3410c,0xf410d10f94087e8,0x4086bdf7d4a185d7,0x5375b6dd70917c46,0xeb15bae1b6db6d29,0x86ed7554c79b6db6,0xc0f276f2430ddaeb,0xa92774e3eea3dc36,0xea28b86167345c24,0x5711847e08e8b845,0x14517514514362da,0x3261c0a28a2c0c51,0x4762da1b958f40a1,0xb16d1d8252ce0502,0x86c1a4a5fc3a2da0,0x921c33b3990e1218,0x8c870845c5643845,0x145b45b4516d1450,0x12ee0516d16d145b,0x4514002da1d16d16,0xd1d8095f02814236,0x13609e6a5bcd8486,0xa30878acd8400150,0x22453a2d76568000,0x448d16a0e809d451,0x28d01b414753a077,0xcc2eb39f30f223c4,0x20fcc3cc200b42a1,0xd0a9210750168218,0x7410fd0820e921b1,0x692967095f4ea289,0x2494b985d76be52a,0xfcc244769f22be61]:=by decide +kernel
theorem a12:Q 96 [0x492649512311,0x4ac497aa288a5624,0x495114e80e12497b,0xd3a4931188c3662c,0xb49ccf153f925c47,0x88af1a1e2cb492ca,0xed1b13312594d51,0xb145941da762aa22,0xb6ab59b28c9a5383,0xb83b1dc09c21371e,0x30923c461353b84c,0x56135ddb6eb6b26a,0x53edb75537daa9aa,0x4f34f76a7ded4dfa,0x67cdb4a6a9d7d5d5,0x564f709ee1a99cc8,0xfe230b38acf708a2,0x8a2ea1b5378b68ec,0x65238143628a2a7b,0xc514762da1b9584c,0xb8143628a286c5b4,0x372b04a51c0a050d,0x8349454cea5f0e8b,0x6824870d4ce64384,0x862321c215f1590e,0x116d16d16d16d0e8,0xb68345b4514516d1,0x6d1d80a3f028a28a,0x28005b4514049f81,0x40a11aa5736135b6,0x6c2ea8c2ae2b3610,0x5404aa28000248,0xd16a0e811229d16b,0xb2b411a0368289d0,0x3be61499cf987911,0xe22be61e61168745,0xa0d5529f8362d4a9,0xb2b0a8743a1d06aa,0xa4fca470a3f4aa29,0x10a809e70820ae08,0x2ab1d5f649151ba3,0xd4dc68c247711a2,0x14f461517baeaaa2,0x750fa85d1507aae9,0xd3be43e486890d3,0x1e9874bba2ea4df9,0x3a79d1d1fe8df451,0x503a7ff764b198cc,0x8de230a384fc6633]:=by decide +kernel
theorem a13:Q 104 [0x1,0x685402420ea02d06,0x81e8410275169211,0xa6a75145f8449212,0xe6175daf9577f309,0x2fda7c8af986db6d,0xb75b553561e6db6d,0xbadaa9a6dbadaeba,0x6caed5755755593d,0xc27b39a2e125b88c,0x2ee2b3dc22e24122,0xcf7d4097451491a8,0xa09c4924a59d1248,0xf61b1dafd55ffb0f,0xad3f61f457eaec01,0x40005028b451684e,0x809d005b4502d141,0x210495f50a827a58,0x3a55ba87d7dfa15a,0x5d800010206a0001,0x208408d18274290,0x24cc2c9cd992bf30,0xc6da6cc2cd0d25ca,0x452f545cc5394ea7,0x5a75a56351451d6a,0x77eabfd2bde738ab,0xbd73ea8cb339c521,0xe910f959cf7d521f,0x55cf24e79867339e,0x610fcf3ca2adf56b,0xe28ab3f14713da30,0x77e5d6ac775a4dd7,0x8a2933dbae16abf5,0x5be325789f38a55d,0x4fe907e7985fcd26,0x76f2fff2aaf8554e,0xa9fc71c6154be27b,0xc4f6a8feda49324a,0x88a56228d4bd5144,0x52b1946a28b25448,0xa769849d9c92fba7,0x492f3938c4623198,0xce2a874992f11992,0x7c47885bf1e5e233]:=by decide +kernel
theorem a14:Q 112 [0x2d06ed,0x45a9534a62d003a3,0x2ddc20aa4400b570,0x821820956529e16c,0x12456fe8c35339a3,0x935c4688ad15d8b,0x895bb920122c5a7a,0x4ba28a48ba825d2,0x46a292202494a3a2,0x495b7923d86a673f,0x55bfec3eb4fd87d1,0x5fabb005168a2d01,0x40500014016d140,0xb4500249fa5b3a85,0x36d2b5d424befd0a,0xd2ec0068543a0909,0xd00d0681e8410256,0x5e0d4eb2b0f06921,0x1a6a75149b8449e3,0xc90972b5f75daf95,0x67f233267b4f90c3,0xf303f156aeb4f43d,0x17dd605efa2ea2a1,0x751ead1fd1a8bea1,0x7bea4bfdf504218,0x6c6dbb1ab1ec70d8,0xdf7f6359fd8c5763,0x5d8b81209167a812,0xe826d246a2824404,0x9291f251248f61b1,0xdafd57ffb0fad3f5,0x66fe8afd5d8a28a2,0x8a2da2ea2da22cbc,0xa28a2ea28ba8b6e,0xa53100a28b68ba8b,0x682406c51b502857,0x1dfc2a2da0576175,0xb64385d11bab270b,0xf8add5d8028002c7,0xc0a0274026d02d14,0x922ea156b4b174,0xaf750fafbf42b4bb]:=by decide +kernel
theorem a15:Q 120 [0x14514514,0x5175144613814514,0x516db43b00a28b6e,0xa3d103145175d4a6,0x301465ef854502bb,0xbadb9dc2eb07dd8,0x436e2b757628a28a,0x28a2ea2da2305c0a,0x28a2ea2880516d1d,0x82406c5028141b98,0xe1516d02bb0ba73,0x21c2e88dd8435f04,0x775762c820b20ba8,0xa851d8868164421b,0x1ea90687463f36,0xec70e11e870af26c,0x59a4cc0f166d3301,0xc5262848a2e1a8b2,0x667684c24dafd849,0x5ff922326124564a,0x6e4db6b0dd345fba,0xfbd7cfa69b586e5e,0xfcd3424364bb8925,0x12494bfcdaed72f5,0xd55e7eb733b6cce8,0x61a9dae18578ebbf,0x26f88c34e2b85362,0x802da05b45005b45,0x2d14000d00d0200,0x9001008d0004976e,0xa14e34b8f50c51a0,0xcba5d800d0681175,0xe12e9c0e41a04082,0x9906ae594583494,0x486824bb89399125,0xcfae5d264b49ae1c,0x663349a8d2618f49,0xc0fcd34d35d3515c,0x7ae1d93593d9a533,0x4d74d4526c9acacc,0xd2990e1af0b37958,0x3b296f34dfdacf97,0x5175db9acf97593d,0x90e164f6c9ed67db]:=by decide +kernel
theorem a16:Q 128 [0x1d002ab46d07500e,0x80194e4fa824db84,0x1d4036ea44224268,0xa01b7592e81210e6,0x1861e547cb27e25e,0x1e7e58ffcaec5175,0x14517516d1451310,0x28a2ea2ea1b64b8b,0x68ba86c5135028ba,0x8b68a2ef426bc50a,0x8ba8545b41a28170,0xaec2e9ce185d647b,0xa5172d8add5daaae,0x2dd643baaa2c98d1,0x5513dd2e154a6eb2,0x63758feaa2cc2cc6,0x8aa898e12eeaa137,0x5a4d34eaa4d16a94,0xd175175159bab309,0xba133198d13da27b,0x145a01a04011a023,0x40a0063b84281450,0x280024cfa8542aa6,0x9b6a128788d0ad50,0xc58c77020b20ba8a,0x851d8868164421b0,0x409975231be0d0ea,0x9e6dc30e11e870af,0x26c5145143628a23,0x15c0a28a2ea28a3b,0x16dd4a6201451412,0x3628140a0dccb19,0xd8be1516d02bb0ba,0x7321c2e88dd843be,0x2b75762c170a2c17,0x510d835164db4998,0xae21b369108681a2,0x917ef06627e871cc,0x98708f4383af9372,0x13b4cc4786e61fcd,0xee613cccc3582e8b,0xd342512192492987,0x9b1e5f6cce607afb,0xd7cf8bcf95d986ec,0x2fdd92c663327388,0xc66330e7871c669b]:=by decide +kernel
theorem a17:Q 136 [0x28a28ba8a2,0x8ba8a2db96ae28d4,0x51451456a38a2b4b,0xc0a2814514509f71,0x400051088436c421,0x46198e2171585d8a,0x28a2b51c516dd446,0x93814514516d1d87,0x60145d451450b4f0,0x9ef145175d4a6332,0xd3f69b8545180a05,0x76175b70c2ec2eb2,0xfc41e2b757705d60,0xab5782ea2a17510d,0x835164cd2f99a4f1,0x6644366d02d104f3,0xc9cc500ed0cd1fd0,0xe6dc30e51e65be10,0x3e4dcc6345da1f9a,0xf3330dccff9a435,0x9d1b9a6613cccfac,0xe7defa9df9b6389e,0xdf63b33b1559af99,0xcaeccf767796c963,0x31996d465b65796c,0x3fe5b4d8a28b68b6,0x8a28a280ce7028b6,0x8b68b68a28b68653,0x8028b6ea5316d0e8,0x5a38b4d298b68b6e,0xa2802d353ae28140,0xa053613609e6b37c,0xd8676fbf0fb8acd5,0xd8000d41b8203b55,0x9ae800357592e0dd,0x154aa21001b0b47c,0x12a1273c6d76a951,0x6e37609548c28b6e,0x185166796d4688ad,0x14daaabacc77597e,0xaa2cb7657a2aa27b,0x54a6eaaeaa833da2,0xc9f49a2aa2b388fb,0xac1f55d6b3f75a71,0xd575a2d57ffa2e9e,0xbd131ba89ef868ba,0x5b31bbc344f689ec,0xa81104a8a2d095,0x80a2d4000050,0x937e0502a85428e6,0xa142381ef4c874bb]:=by decide +kernel
theorem a18:Q 144 [0xd35c5e0d0e8351a,0xca2c1a0010d551a0,0x81042041285c488,0xc0932e2765bbec92,0xc6633c546c89bd94,0xda4923923694b28a,0x328d8ca3728a228d,0x88a766403e31ba57,0x18bd2b198cc66321,0x36e784c9788cca9e,0x2309899c27247098,0xccd35d55c3ee1735,0xd359fe6b26b26b0f,0xd74ecba8a83dd650,0x8e7ff707aacb2dd7,0x6e3eec963319951c,0x4629712f8cc66cb8,0x1d961f2dff45beed,0xef6f3b2ddf09b75d,0xb9edc76587cb2cf7,0x6426c84d9098cd98,0x5b0dd73e13e71503,0xb388cf99184d07e7,0xf7313a21319b6fdb,0x6e130984e16d7c21,0x31984cc6da787bb5,0x3d86cef61d2d874b,0x61b67d86c2f5cbd2,0xd6bea874ffb0db2e,0xd8fa5a0dc5661fc1,0xb61daff4ba5b5de1,0x15b5be96d6749247,0x28ca01a594514651,0xb945115194ecd8e5,0x8c2e958cc8cc6426,0xd5f0992f11994bc4,0x61312b84d361319a,0x4923941da35945c5,0x53311a9650768d8a,0x2ca0ed3b14456d55,0xb36b9464d29c1dc1,0xd8ee04e109b8f184,0xa4e2309b55c2624f,0x9a6c0002a0dc13a,0x1aae08218209d09,0x91ca641a9906ad8e,0x972d4f7592f919f,0x2332db4f910ff29b]:=by decide +kernel
theorem a19:Q 152 [0x5a69,0x4c1a0d068741a8d6,0x41a9906800437508,0xd0040821020947e2,0x4460499773b2e976,0x5b70c38a8d9153b2,0x9b000811a0002035,0x204108104a8539,0x8126651ecc2c9cd1,0x8526236616576994,0xcae5239dbe998c84,0xddae994ca652291c,0xecf4cc6427026994,0x6b30b4b28a28ca37,0x28a22a229d990bf9,0x4673b1e48cb30c66,0x32cc21d975fb2c34,0x5d6e8babdd4ee9f6,0x5d2e13947d2d9747,0x84dabecb0d945b0f,0x965a3ec84d909b21,0x33db30b627aedc27,0xce2a3767145f3230,0x9a21c5663f44267b,0x743b9fc261309c22,0xb099ec267b73bf6c,0x1a6810234006cc42,0x6a0150aa641a990,0x6a641b020945e14e,0x60499703b2e365cd,0xe3319a4c46c8a3d9,0x4d801575cce484e8,0x2a0d68b8410242,0xea7412c471ca641,0xa9d4541e0d44a0bc,0x90972dffdd92f919,0xf2332b388f9143f3,0xcb06837620d4ab28,0xb06801575ccf9cae,0x12a8b87c00d0f082,0x1820956544e16413,0xe0922e5f45befbb2,0x5a2332af88d113fa,0x29b909ce5786ab9c,0x2f34cd0799986b93,0xd17a69a2ebf311c9,0x77124a87e6c80f42,0x7a2f6cce723a15d0,0x2f8c5f95d9bdede7,0xdd92c66332ab88dc,0x7ee3714f89dc669b]:=by decide +kernel
theorem a20:Q 160 [0x14,0x51450d8a2dba8ba8,0xb6ea5311e2e05145,0x175145d45b752988,0x5145b45d45b4120,0x3628daea050ae651,0x3e8770a8b6815d85,0xd6d90e17446ebc3c,0x60e2e775762d068b,0x42b35168341a150a,0xc77f8351aca641a0,0x40821020950a21be,0x49976bb30b2e346,0x12cf88d916fb30db,0x6db6caf5b5535e0e,0x6da53b6dd6d54d36,0xdd6d75d36576aa89,0x756d5593dc27b39a,0x2e12cb88c5fe2d73,0xdc201a0408d00408,0x20150aa641a9906a,0x641b0209d0a73024,0xcbafd971b233e466,0x9311b22cf6536000,0xee095000541b8208,0x608274662b8e5320,0xd4c8356c7049175b,0xa24be46688ccafe2,0x34458e8a6c5a694c,0x2a0d06ec41a95642,0xa9565160d002b6ca,0xc60d84a9b2b0034b,0xc208608255952785,0x90cf8248c28babe3,0x1e734612bb88d115,0xfa343160b85160d4,0x5936126d2210d834,0x5221fe0cea7d0e71,0x930e11e870adf26e,0x4272ddf41de77fcd,0x3349e6661aef745e,0x9a6998ae4bb89254,0x8f36c76cce777a15,0xd02f8c2f95d9d9ee,0x9fdd92c66332b788,0xc663317b8abc669b]:=by decide +kernel
theorem a21:Q 168 [0x28a28a,0x1b16d1d88ef7028a,0x28ba8a20145145d4,0x5b41203628140a0d,0xccbe7df1e1516d02,0xbb0ba7321c2e88dd,0x8465e2b757648b33,0xc9e2933bbc59b4cf,0x9f90527130924517,0xd458a6676909849,0x71fb092f9724464c,0x248c9c94da492323,0xbbd1a6c494919519,0x46b2f8f8a1314653,0xb115146549198c84,0xe1099cf185f0e2b0,0x988c27084d7726cf,0x7fdac350ae8bd1dc,0xcc43fa15d02fa69b,0x586e69fcccc637e8,0x486c9774c892b6f2,0x54cf36bb5cf7755e,0xdfadcce576cce661,0x86a6e38617b3bd7c,0xb6e2318f8c5e14d9,0xa6aaabd5d943fa05,0xd93656c9aa9acbd3,0xd969b9ac9a8bd1d9,0x35152f9acaacbcfd,0x5659861a99ce185e,0x6e2b2d788e15d9a6,0x9a6ba7b599a8b2ee,0x764d34a67b34d74d,0x45964d64f6694dd3,0x795b3b2a573593d9,0xbfb45d44d7613da2,0xab27b76164f6c9ec,0x5145145d45b45d45,0x139c40a28a2ea2da,0x2ea2880517516d14,0x5c480d8a151750a8,0xb6854502815d85d6,0xd90e175e5ee969cb,0x62b75762c17096c1,0xa8b26d8436679388,0x6cda4421a20d21aa,0x443fc19dbfa1ce32,0x61c23cf1fc2efc9b]:=by decide +kernel
theorem a22:R 176 3 (p [0x16834d45806810,0x2341a80b41a2d0aa,0xd45a8d1681023421,0x20950a23024cc2c,0xbebd971a30a4c46c,0x8d1d94d802d069a8,0xb01d811a0d405a0d,0x20410168766a2d4,0x69a5316c08d09d0a,0x33024cc2cb8d97d3,0xf3096fc46c8cfd94,0xd8a28a28ec9cb770,0x1b1451456a38a28a,0x1b0c77028a28a1b1,0x412036ea9bc50281,0x4128bdfdeae1d140,0xa43864ce7321c243,0x6990e119b8ac8743])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp10u2d2
namespace Cp10u2d1
def R:=m9 B p10u2d1 p10u2d2 179 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d1 i n:=f4 Cp10u2d2.safe ok
theorem a0:Q 0 [0xd3,0x4d34f64337944d1d,0x9459b2b64f6694cd,0x36766a4dd6ca2cd9,0x5b27b34a68bed90c,0xde7933f372683e48,0x5f91c73727c8df90,0xee7c8d3ab9be5678,0x99b98e15ef3998e1,0x117118238acc7433,0x1c393c9e4e5665e6,0x4e63e62e61e60e8b,0x95e4db3cbfdb3cbd,0xcbbd16d9e5ce5be5,0xae59e58e57e52e41,0xe56e55e54e53f0c3,0x5339c3088788c0fc,0x570c2aaaebaeaa8b,0x26344f6a94d67db4,0x557676eaa8b28acd,0x529acfb68aae90f9,0x75a27b21e4f92975,0x4b66331a2ea2ea27,0xb77870c3ab6dc30e,0xac47a302fd5947ea,0xd77aea1b2870d93f,0xea530deae93b9379,0x3392fbba86d261b2,0x5724f247d4a61b23,0xfd5d49bba91b917e,0xa53227d4b643e42e,0x41faba40eb31ff0d,0xcacb66331ba1b2d8,0x6e186a6738611f71,0xef0ff0f702715c29,0xb55575d7554479c7,0x7d15511d754a6eaa,0xeacd545268aabce8,0x9ed529baaf239fc8,0xe3aa88dfab9345d7,0x6e75b4566ea27b74,0x6de1875673861d58,0x8c07c57ab5deae15,0x5575d75545931a23,0x5eaa2b354a6b3ed9,0xe76eaa136515513,0xdaa537487cf3c8d3,0x90d15990f26896d1,0x59ba89eddb984f86,0xc3861d59ce187562,0x3d1803eae39f5708,0xcfacc65c63c61c46,0x2fea317716f16715,0xf598abc229ee6ec8,0xec7ec8ea363f8971,0x4713fd5b1feac4dd,0x8fdbfc4bc46c7ea3,0x12711f11710f63fd,0x5c220ffbd588c3fc,0x3df562364789fd5b,0x23877873b23c3ab8,0x756cee1be630d70c,0xf0c70bfd18ac2dc2,0xbc29c27c25cc611f,0x843c26365f07f5e,0xf0775efd1837af78,0xaf46bdfa3857be46,0xce0bfa305704f15,0x82381faf781bc2bd,0xf23d18178138ac07,0xf5602f0eac03f460,0xfa373fd1c3a3677]:=by decide +kernel
theorem a1:Q 8 [0x2db6db,0x6d95da530ddaeba9,0xe6db694e561bb5d,0x9d9b686ed2190cdc,0x9da3be1dabce69ec,0x870b34f7694dd0db,0xb690c770b862dce7,0xb86170b23b4c1fc,0x570b5deba86d1fc3,0x68efa86f87a94dd4,0x6f4677750deba94f,0x86ea1fa4ddd4367f,0xfa86f86e1e8bf3b3,0x9f9d97feae86c8fd,0xd5986dd5996d15dd,0x3d86e56e86e18591,0xdb70c2c8ea364744,0xf07715b23aed5571,0x6ea23baaa2c98d13,0xdaa5331f6d155d64,0xc6ea1faacc2cc68a,0xaeaa1375a27b75e4,0xd265eeaa2ea2b375,0xdd17426ea27b778,0x70c3a339c308a388,0xf460dfa342fd1aec,0xd299a8b34d5509d0,0x7cd64d85b26cef26,0x6c2d277334a6c9ec,0xd29cecd499b0b661,0x66364d3ef75b33b7,0x59779aca4d26ab2c,0xc30af7d4d7bdb70c,0x227e235ef15af7a6,0xf5d4361b0dea1b41,0x7d4a6ea07a03bba8,0x6dc3c367ffa86f87,0xa94cfdfb6e9f7bba,0xc0f36d9e4336f219,0x6feae913ba1b74f6,0x7ce7bee8df86e56e,0x86e185ddce70c225,0xe2386106715c2bbb,0x6db4a7694edb75b5,0x53d73cf36db579ed,0x29db6eb6aaeb36d2,0x198ed299abce7bed,0xda5381e6db3c866c,0xe696bda43d55d487,0xac30b1fb1bb1f9e3,0xc30b1fa8c17c56c7,0xebb21b2437486e84,0xd931f2b374a663ed,0xf2e90e773b9d84d9,0xe4f73b29f2e90c87,0xc9af98f92cf21f25,0xbe4f643b9f243e48,0x7cacc87c3861d19c,0xe18449c47a3057d1,0xc3a3a190c864329b,0xa77e4374edcebf97,0x4e9f97676539dc2c,0x873b39f9dbae77cb,0xa72e71e70e53e4df,0xcf66ee43299b79b3,0xf26be63e4b1ccfca,0xfc86eb21f1cf21f3,0xcc30d4ed66ae69f0,0xc223ed304f15c2bb]:=by decide +kernel
theorem a2:Q 16 [0x2db6d95,0xe4c376baaa8f9b6d,0xb6db2bb4a61bb5d5,0x4db437690c866e4e,0xd0da0bdabceeacd5,0x58f34f7694dd0dbb,0x6ba3b45c28b39c2e,0x145c232e230d715a,0x2d77694ed2986ee7,0x694d131aa77e6cac,0xf7dbb4a76db6caf2,0x61b587b5d5545cd4,0x5db6da8ff6a23a13,0x9b686ed75d36567b,0x32fb5d28776d7476,0x8b85170d4ce68b84,0x63c4619e2b45d0f5,0xd4361b587d4a79b7,0x543d41ddd437a86d,0x1df50df0f529abff,0x6dd41f7750dea1b4,0x1781e4c8676e4332,0x7d5d0dba1b74f6ae,0xeadeaceabee8eb86,0xe56e86e186a67386,0x118711c308638ae1,0x5dda53b4a76e4ed2,0x9aa63b4a669eed29,0xdb6db6ea53cdaa6a,0x7f9b6db6eb6aa69b,0x6eb6ba75e698fdaa,0xeaadaa8ecf6aae7b,0x84f6db86117f5185,0xf8acf6bb55575d75,0x5653dcc68aaeaaea,0xa8b289ed529a2aba,0xa84f9456643c9f26,0x2eaa2ea27b7553d1,0x75175159bbc3861d,0x19ce1845dc47a315,0xe8e1d1aecd299a8b,0x7726a9dfaa3a9f9a,0x53654dcf6a5e694c,0xd5273516aa8faaa2,0xea1ea0e6a7fb29ee,0x636525cd85ba6a37,0x9ac9ac9a81e7aecb,0xa89879ac93b9378f,0x3aacb29de9cf0c35,0x371c308b788c2dc2,0xbe14da6fa2d35d33,0xd31d2fd2dd2bd169,0xf0b4678598e1663,0x85a039e798ce9cd1,0xcc1e166326725f1d,0xf5998cc694e93fbb,0x258cc662ce230a70,0x9f19a6cd34d3516e,0x9a8b292e694d0669,0xae9a8b2c9ac9ecd2,0x9ba6f3cb28b3593d,0x9b9345d44d4475cd,0x95a235eaa2b309a4,0x7e2e1c59ccc708af,0x88c25c578b5de2e1]:=by decide +kernel
theorem a3:R 24 1 (p [0x5a5329,0xdb6eb6aa6a939b6d,0xb6eb6aa69b6db2bb,0x6563be1da5334f66,0xacb9a7bb4a7ada43,0x219b93b55d55b551,0xd9ee13d9ccf70c2e,0x119f1186f8acf6bb])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R:=m9 B p10u2d0 p10u2d1 25 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j9 p10u2d0 i n:=f4 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x31fb62fc5b8af14,0xe27c4b88f10fdb0f,0xe8bc3ba2f0de19cd,0x3a2f0be15c278470,0x7e0dd1782f04e07d,0xeb8174ef0c35339c,0x3080f1180715c2bb])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬c2 full b4 (b7.s1 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.or,[3,5]⟩,⟨.and,[2,4]⟩,⟨.or,[1,6]⟩,⟨.not,[8]⟩,⟨.or,[1,9]⟩,⟨.and,[0,3]⟩,⟨.not,[7]⟩,⟨.and,[2,5]⟩,⟨.or,[4,9]⟩,⟨.and,[12,14]⟩,⟨.or,[10,13]⟩,⟨.or,[11,15]⟩,⟨.and,[16,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(12397468594547427379 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127676__k13
open PEqualNP.Outside.V_meta_127676__k13 in
theorem PEqualNP.Outside.V_meta_127676__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12397468594547427379 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12397468594547427379 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
