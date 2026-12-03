import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128108__k14
namespace jm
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
theorem gg (d a b:Nat) (conj:Bool):g5 d (b5 d conj a b):=by
 cases conj <;> simp [g5,b5,Nat.and_assoc,Nat.and_self]
theorem gr (d a:Nat):g5 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cb {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2;simp [e,b6]
 · intro e
   apply nc.1;simp [e,b6]
theorem gl (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem cp {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb;intro nc h
 rcases h with h | h | h | h | h
 · subst a
   cases cmp
   · exact Or.inr (by simpa [b5] using hb)
   · exact (nc.1 (by simp [b5])).elim
 · subst a
   cases cmp
   · exact (nc.2 (by simp [b5,gl])).elim
   · exact Or.inr (by rw [b5,if_pos rfl,Nat.and_comm d b,hb,hb])
 · subst b
   cases cmp
   · exact Or.inl (by simpa [b5] using ha)
   · exact (nc.1 (by simp [b5])).elim
 · subst b
   cases cmp
   · exact (nc.2 (by simp [b5,Nat.or_comm a d,gl])).elim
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
 | unary a=>exact gr _ _
 | binary conj a b=>exact gg _ _ _ _
theorem gk {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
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
    rename_i a;have nna:=cb useful;have ma:=r.old nna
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
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gk active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b;have va:=ra.valid all;have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases cp cmp va vb useful hs with eq | eq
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
      rw [restoreB,gk active an,Finset.insert_erase active];exact run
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
theorem cn (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d3 d w g):=by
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
theorem w8 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l5 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d3 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cn d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept;refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
theorem p4 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
 cases w <;> simp
theorem dt (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d3 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d3,op,h,GateOp.eval,hi]
   · simp [d3,op,h,GateOp.eval,p4]
   · simp [d3,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p4]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d3,op,h,GateOp.eval]
   · simp [d3,op,h,GateOp.eval,p4]
   · simp [d3,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p4]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d3,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d3,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p4]
theorem bw (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l5 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l5 d gs (w++[d3 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dt _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem y8 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q4:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q4 i) (b4:∀ i,C.eval (q4 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w8 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l5 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=bw d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l5 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p4]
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
theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t3 (a:Nat) (tail:Finset Nat):=insert a tail
def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j4,or_assoc]
theorem j7 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j4]
theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:l9 (j5 d out (x3 d a keep tail)) (x3 d a keep tail) k):l9 (j5 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l3 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x3]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l3 d a) _ _ _ hi hj edge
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
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,f1 sp.1,f1 sq.1] using diff
     · simpa [l3,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k7 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j4,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q2 d a b c ka kb tail,z≠h6 d a b c i →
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
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jx c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [g9]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h6,d1 c dr,d1 c dq,←eb] using change
   have fact:=v3 c _ _ _ g
   exact ⟨by simpa [h6,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [g9]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h6,d1 c dr,d1 c dq,←ea] using change
     have fact:=r7 c _ _ _ g
     exact ⟨by simpa [h6,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h6,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:l9 (j5 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):l9 (j5 d out (g9 a b tail)) (r6 a b ka kb tail) k:=by
 let K:=r6 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈g9 a b tail:=by
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [g9,eb]
  · simp [g9,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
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
   · simp [h6,inside,q2]
   · have ti:i∈tail:=by
      rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h7.mpr (by simp [h6,inside,ti])
 · intro i hi j hj edge
   apply r3 (K:=K) (h6 d a b c) _ _ _ hi hj edge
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
inductive l1 (d out:Nat):Nat->Finset Nat->Prop
 | done:l1 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l1 d out b (insert (b6 d a) (b3 tail keep a))) :
  l1 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l1 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l1 d out (n+1) (insert a (insert b tail))
theorem l1.oldRun {d out n S} (h:l1 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem l1.color {d out b S} (h:l1 d out b S):∃ k,l9 (j5 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e;have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t3,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [t3,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [g9,r6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore b
      simpa [g9,r6,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [g9,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) (h8 (n4 _ _ _) hcore b) a
      simpa [g9,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g7.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g7.f6
inductive h9 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:h9 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:h9 d out s u (insert (b6 d a) (b3 tail keep a))) :
  h9 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:h9 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  h9 d out (s+1) u (insert a (insert b tail))
theorem h9.binRun {d out b u:Nat} {S:Finset Nat} (r:h9 d out b u S):l1 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jj {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\h9 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,n8,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,n8,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gn {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x;simp only [List.mem_toFinset]
 refine ⟨sub x,fun xraw => ?_⟩
 by_contra missing
 obtain ⟨i,j,dom,diff,other⟩:=essential x xraw
 exact diff (r.agree i j dom (fun w hw=>other w (sub w hw) (fun eq=>missing (eq▸hw))))
def b2:List Nat->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>Nat.blt a b&&b2 (b :: rest)
theorem y2 {a b:Nat} (h:Nat.blt a b=true):a < b:=Nat.le_of_ble_eq_true h
theorem kf {a b:Nat} (h:Nat.ble a b=true):a<=b:=Nat.le_of_ble_eq_true h
theorem v0 {l:List Nat} (h:(!l.isEmpty)=true):l≠[]:=by
 cases l <;> simp at h ⊢
theorem d4 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h;have hab:a < b:=y2 h.1;intro x hx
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
def b4:Nat:=4554616783274785408
def h4:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q4 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jr {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q4 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\h9 full b4 b u h4.toFinset:=by
 have rawValid:∀ x∈h4,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h4.map (·.testBit i.val)=q4 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y8 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
 have ess:∀ x∈h4,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h4,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h4.toFinset:=gn run sub (fun x hx=>by
  obtain ⟨i,j,ne,other⟩:=ess x hx
  exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
 obtain ⟨b,u,c,r⟩:=jj run
 exact ⟨b,u,by omega,equal▸r⟩
end c3
namespace c3
open b0
def f4 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f4 w t
theorem cm {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f4]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f4,le]
  · simp [f4,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f4 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w7 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cm,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
theorem hy {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x;rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
theorem hn {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x;rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
theorem hg (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
theorem fl (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d8 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fw {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d8 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d8,h,nc.1,nc.2]
def g0:=[false,true]
def m1 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m1 w t
theorem cc (w:Nat) (l:List Nat):m1 w l=f4 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m1,f4]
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
theorem cj (a b:Nat) (ka kb:Bool) (l:List Nat):m3 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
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
def gh (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m1 w (m3 a b ka kb l)
theorem dc (l:List Nat) (w a b:Nat) (ka kb:Bool):gh l w a b ka kb=c9 l w a b ka kb:=by
 simp [gh,c9,cc,cj]
def n9 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>n9 z vs
theorem ch (z:Nat) (l:List Nat):n9 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [n9,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l0 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !n9 z l
theorem m4 (d:Nat) (l:List Nat) (z:Nat):l0 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l0,d8,h0,hd,ch]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bt {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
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
theorem r4 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f4 z l)=true:=by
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
    cases bt hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem x9 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply f0 _ (ih (f3 hl))
    intro x hx;exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem z8 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r4 (x9 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m6 {d z:Nat} {l:List Nat} (h:d8 d l z=true):z∉l:=by
 simp only [d8,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bd (b:Bool):b∈g0:=by cases b <;> decide
def p1 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d8 d l z then g0.map (fun k=>c9 l z a a k k) else []
def k9 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem jy {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p1 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bd k,rfl⟩
theorem fv {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈k9 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bd op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bd ka,List.mem_map.mpr ⟨kb,bd kb,rfl⟩⟩
theorem kg {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈k9 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fv (d:=d) hb ha lt op kb ka (by simpa only [fl d a b] using pass)
   rwa [fl d a b,hg] at h
 · exact fv ha hb lt op ka kb pass
theorem jc {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:h9 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p1 d l,h9 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈k9 d l,h9 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh);exact Or.inr (Or.inl ⟨_,rfl,_,jy ha k pass,(hy repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh);exact Or.inr (Or.inr ⟨_,rfl,_,kg ha hb ne op ka kb pass,(hn repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def c2 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\h9 d out b u s.words.toFinset
def y0 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n5 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p1 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (k9 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem dy {d out:Nat} {s:State} (fits:c2 d out s):y0 out s=true\/∃ t∈n5 d s,c2 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jc run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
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
def fx (s:Finset Nat) (r q:Nat):Prop :=
 ∀ w∈s,w.testBit r=true->w.testBit q=true
def w1 (d out:Nat) (s:Finset Nat) (nots:Nat):Prop :=
 ∃ h:Nat->Nat,(∀ r,h r < 2^nots) /\
  ∀ r q,d.testBit r=true->d.testBit q=true->fx s r q →
   h r<=h q/\(h r=h q->out.testBit r=true->out.testBit q=true)
theorem gq (d out:Nat):w1 d out {out} 0:=by
 refine ⟨fun _=>0,by simp,?_⟩
 intro r q dr dq sub
 exact ⟨le_rfl,fun _=>sub out (Finset.mem_singleton_self _)⟩
theorem gf {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fj {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w1 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w1 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev;refine ⟨h,rng,?_⟩;intro r q dr dq sub;apply prior r q dr dq;intro w hw
 rcases Finset.mem_insert.mp hw with rfl | mem
 · have A:=sub a (Finset.mem_insert_self _ _)
   have B:=sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
   cases op <;> simp [b5,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
 · rcases gf.mp mem with mem | ⟨_,rfl⟩
   · rcases gf.mp mem with base | ⟨_,rfl⟩
     · exact sub w (by simp [base])
     · exact sub _ (by simp)
   · exact sub _ (by simp)
theorem gd {d out a k:Nat} {ss:Finset Nat} {keep:Bool} (prev:w1 d out (insert (b6 d a) (b3 ss keep a)) k):w1 d out (insert a ss) (k+1):=by
 obtain ⟨h,rng,prior⟩:=prev
 let f (r:Nat):=(if a.testBit r then 2^k else 0)+h r
 refine ⟨f,?_,?_⟩
 · intro r
   have hr:=rng r;simp only [f,pow_succ]; split <;> omega
 · intro r q dr dq sub
   have mono:=sub a (Finset.mem_insert_self _ _)
   by_cases same:a.testBit r=a.testBit q
   · have c9:fx (insert (b6 d a) (b3 ss keep a)) r q:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | mem
      · simp [b6,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
      · rcases gf.mp mem with h | ⟨_,rfl⟩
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
def k6 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fx s r q/\k6 d s q rest
theorem w5 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k6 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k6]
theorem z5 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w1 d out s k) (chain:k6 d s r xs):d2 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d2 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d2] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain;have sum:=ih tail;obtain ⟨le,eq⟩:=stable r q dr (w5 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d2,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true];omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d2,zero,Bool.false_eq_true,if_false,zero_add];omega
end b7
namespace b7
def y9 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x2 (w r:Nat):y9 w r=w.testBit r:=by
 simp [y9,Nat.testBit]; rfl
def j1 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match y9 out r && !y9 out q with | true=>1 | false=>0) (j1 out q rest)
theorem s5 (out r:Nat) (xs:List Nat):j1 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j1,d2,x2,ih]
  cases out.testBit r && !out.testBit q <;> rfl
def bc:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!y9 w r||y9 w q)&&bc ws r q
def x1 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>y9 d r
 | q :: xs=>y9 d r&&bc ws r q&&x1 d ws q xs
def t9:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!w.testBit r||w.testBit q)&&t9 ws r q
theorem fz {ws:List Nat} {r q:Nat} (ok:t9 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [t9,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok;intro w hw hr
  cases List.mem_cons.mp hw with
  | inl eq =>
   subst eq
   cases ok.1 with
   | inl h=>rw [h] at hr; cases hr
   | inr h=>exact h
  | inr mem=>exact ih ok.2 w mem hr
def v4 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>d.testBit r
 | q :: xs=>d.testBit r&&t9 ws r q&&v4 d ws q xs
theorem dk {ws:List Nat} {r q:Nat} (ok:t9 ws r q=true):fx ws.toFinset r q:=by
 intro w hw hr;exact fz ok w (List.mem_toFinset.mp hw) hr
theorem gb (ws:List Nat) (r q:Nat):bc ws r q=t9 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bc,t9,x2,ih]
theorem gj (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x1 d ws r xs=v4 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x1,v4,x2]
 | cons q xs ih=>simp only [x1,v4,x2,gb,ih]
theorem fd {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v4 d ws r xs=true):k6 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v4,Bool.and_eq_true_iff] at ok;exact ⟨ok.1.1,dk ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t5 {d out b u:Nat} {s:Finset Nat} (run:h9 d out b u s):w1 d out s u:=by
 induction run with
 | done=>exact gq _ _
 | unary _ _ _ _ _ _ ih=>exact gd ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fj ih
theorem m9 {d out b u r:Nat} {ws xs:List Nat} (run:h9 d out b u ws.toFinset) (h:v4 d ws r xs=true):d2 out r xs < 2^u :=
 z5 (t5 run) (fd h)
end b7
namespace b7
def p0 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
theorem ck {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no;apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r0 {scope w:Nat} (ok:p0 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok;obtain ⟨r,hr⟩:=ck (bne_iff_ne.mp yes);rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no;apply (bne_iff_ne.mp ne);apply Nat.eq_of_testBit_eq;intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k0 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p0 shared a.1||p0 shared b.1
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
theorem dg (s:Nat) (f:Nat→Nat) (n w:Nat):tile s f n*w=tile s (fun x=>f x*w) n:=by
 induction n generalizing f with
 | zero=>simp [tile]
 | succ n ih =>
  simp only [tile,Nat.add_mul,Nat.mul_assoc];rw [ih]
def jt (s:Nat):=tile s (fun _=>1) 64
def clip (w:Nat):=w&&&full
def w3:Nat :=
 let a:=1|||(1<<<66)
 let b:=a|||(a<<<132)
 let c:=b|||(b<<<264)
 let d:=c|||(c<<<528)
 let e:=d|||(d<<<1056)
 e|||(e<<<2112)
def q6:Nat :=
 let a:=1|||(1<<<65)
 let b:=a|||(a<<<130)
 let c:=b|||(b<<<260)
 let d:=c|||(c<<<520)
 let e:=d|||(d<<<1040)
 e|||(e<<<2080)
theorem bj:w3=jt 66:=by decide +kernel
theorem z7:q6=jt 65:=by decide +kernel
def rows (w:Nat):=w3*clip w
def cg (w:Nat):=(q6*clip w)&&&w3
def cols (w:Nat):=cg w*full
theorem s1 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
theorem dz (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fn (w:Nat):cg w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq;intro j;let q:=j/66;let p:=j % 66
 have hp:p<66:=Nat.mod_lt _ (by decide)
 have pos:66*q+p=j:=by dsimp [q,p];omega
 simp only [cg,z7,bj,jt,dg,Nat.one_mul,Nat.testBit_and]
 rw [←pos,n7 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n7 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n7 65 (fun _=>clip w) (by intro; exact lt_trans (s1 w) (by decide)) 64 q q (by omega)]
     cases h:(clip w).testBit q <;> simp [hq,h]
   · have one:(1:Nat).testBit p=false:=Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
     cases h:(clip w).testBit q <;> simp [hq,h,one]
 · simp [hq]
theorem dj (w:Nat):rows w=tile 66 (fun _=>clip w) 64:=by simp [rows,bj,jt,dg]
theorem gm (w:Nat):cols w=tile 66 (fun q=> if (clip w).testBit q then full else 0) 64:=by
 rw [cols,fn,dg];congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def b9:Nat:=rows b4&&&cols (full^^^b4)
theorem z4:b9=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m2 mono (rows w) (cols w)|||bad mono ws
def kc (mono:Bool) (ws:List Nat):Bool:=(b9&&&bad mono ws) != b9
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dj,n7 66 (fun _=>clip w) (by intro;exact lt_trans (s1 _) (by decide)) 64 q p hp]
 simp [hq]
theorem km (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gm,n7 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),dz _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kc mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(b9&&&bad mono ws).testBit j≠b9.testBit j:=by
  by_contra! no;exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:b9.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:b9.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66;let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1;rw [←eq,z4,Nat.testBit_and,Bool.and_eq_true_iff] at hit;have raw:=hit.1
 rw [dj,n7 66 _ (by intro; exact lt_trans (s1 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s1 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2;rw [km _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [dz _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw;have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m2 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dl:=clear h.2 hw;rw [←eq] at dl
 cases mono <;> simp only [m2,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,km _ _ _ hq hp,dz _ _ hp] at dl ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem gx {s:State} (ok:kc (s.inv==0) s.words=true):¬ c2 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u;obtain ⟨rank,bound,stable⟩:=t5 run
   have le:fx s.words.toFinset p q:=by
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
def p8 (stride:Nat):Nat->Nat->Nat
 | 0,x=>x
 | n+1,x =>
  let a:=p8 stride n x
  a|||(a>>>(stride*2^n))
theorem y1 {stride n x j:Nat} (hit:(p8 stride n x).testBit j=true):∃ q < 2^n,x.testBit (stride*q+j)=true:=by
 induction n generalizing j with
 | zero=>exact ⟨0,by decide,by simpa [p8] using hit⟩
 | succ n ih =>
  simp only [p8,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with h|h
  · obtain ⟨q,hq,yes⟩:=ih h
    exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
  · obtain ⟨q,hq,yes⟩:=ih h
    refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def c5:Nat:=rows full&&&(rows b4^^^cols b4)
theorem br:c5=(rows full&&&(rows b4^^^cols b4)):=rfl
def c7:List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,rows w^^^cols w) :: c7 ws
theorem y7 (ws:List Nat):c7 ws=ws.map (fun w=>(w,rows w^^^cols w)):=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [c7,ih]
def d9 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d9 i ps else p.2|||d9 i ps
def f2 (ds:List (Nat×Nat)) (i:Nat) :=
 p8 66 6 (c5^^^(c5&&&d9 i ds))&&&full
theorem jf {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d9 i ds).testBit p=true:=by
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
theorem q3 {w r:Nat} {ws:List Nat} (hit:(f2 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f2,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y1 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dj,n7 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gm,n7 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d9 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d9 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1;simp only [br,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair;refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y7]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jf inside ne d;rw [good.2] at falseBit
   contradiction
theorem p5 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k0 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j5 full b4 ws.toFinset i j:=by
 let shared:=f2 (c7 ws) i&&&f2 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f7 full b4 ws.toFinset i r/\f7 full b4 ws.toFinset j r:=by
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
  exact ⟨q3 x,q3 y⟩
 change p0 shared i||p0 shared j=true at pass
 rcases Bool.or_eq_true_iff.mp pass with l | h
 · obtain ⟨r,q,hr,hq,diff⟩:=r0 l
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
 · obtain ⟨r,q,hr,hq,diff⟩:=r0 h
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def h3 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f2 ds w) :: h3 ds ws
def q7 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k0 a b&&q7 a bs
def q1:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q7 a rest&&q1 rest
theorem t8 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:q7 a bs=true):∀ b∈bs,k0 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [q7,Bool.and_eq_true] at h;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
theorem w6 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h3 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cy {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q1 (h3 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k0 (i,f2 ds i) (j,f2 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h3,q1,Bool.and_eq_true] at hp;have hlt:=d4 hord;intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact t8 hp.1 _ (w6 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f3 hord) hp.2 i mi j mj hij
def l6 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q1 (h3 (c7 ws) vs)
theorem s7 {s:State} {mask:Nat} (pass:l6 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l6,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y2 highb;have included:∀ i∈vs,i∈s.words:=g8;have covered:=cy nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (covered i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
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
def s0 (b u:Nat):State:=⟨h4,b,u⟩
end b7
namespace g7.f6
def y4 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z3
open b0
def q8x (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q8x R P S k) (a:Nat):q8x R P (insert a S) (k+1):=by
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
theorem m0 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q8x Q V B k):q8x R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t3 (a:Nat) (tail:Finset Nat):=insert a tail
def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j4,or_assoc]
theorem j7 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j4]
theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:q8x (j5 d out (x3 d a keep tail)) (y4 d out (x3 d a keep tail)) (x3 d a keep tail) k):q8x (j5 d out (t3 a tail)) (y4 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l3 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x3]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l3 d a) _ _ _ hi hj edge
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
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,f1 sp.1,f1 sq.1] using diff
     · simpa [l3,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n3 an (gone i hi) sp,n3 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l3,f1 sp.1,f1 sq.1] using diff
   · simpa [l3,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k7 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j4,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q2 d a b c ka kb tail,z≠h6 d a b c i →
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
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jx c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [g9]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h6,d1 c dr,d1 c dq,←eb] using change
   have fact:=v3 c _ _ _ g
   exact ⟨by simpa [h6,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [g9]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h6,d1 c dr,d1 c dq,←ea] using change
     have fact:=r7 c _ _ _ g
     exact ⟨by simpa [h6,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h6,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:q8x (j5 d out (q2 d a b c ka kb tail)) (y4 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):q8x (j5 d out (g9 a b tail)) (y4 d out (g9 a b tail)) (r6 a b ka kb tail) k:=by
 let K:=r6 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈g9 a b tail:=by
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [g9,eb]
  · simp [g9,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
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
   · simp [h6,inside,q2]
   · have ti:i∈tail:=by
      rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h7.mpr (by simp [h6,inside,ti])
 · intro i hi j hj edge
   apply r3 (K:=K) (h6 d a b c) _ _ _ hi hj edge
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
theorem dl {d out b S} (h:l1 d out b S):∃ k,q8x (j5 d out S) (y4 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi;obtain ⟨r,q,_,_,same,different⟩:=mark;exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t3,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [t3,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [g9,r6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore b
      simpa [g9,r6,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) hcore a
      simpa [g9,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n4 _ _ _) (h8 (n4 _ _ _) hcore b) a
      simpa [g9,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z3
theorem l1.markedColor {d out b S} (run:l1 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j5 d out S i j->c i≠c j)/\(∀ i∈S,y4 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z3.dl run;exact ⟨m,c,fit,apart,pos,cost⟩
end g7.f6
namespace b7.c4
open c3 g7.f6
def j2 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y5 {m i:Nat} {pos:Bool} (high:(j2 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j2,Nat.testBit_and,Nat.testBit_xor]
def p9 (w m:Nat) :=
 p0 (j2 m true) w||p0 (j2 m false) w
theorem z9 {ws:List Nat} {w:Nat} (hit:p9 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p0 (j2 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r0 pass;have a:=y5 hr;have b:=y5 hq;exact ⟨r,q,q3 a.1,q3 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>p9 a.1 a.2&&q7 a rest&&g4 rest
theorem t2 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h3 ds vs)=true):(∀ i∈vs,p9 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k0 (i,f2 ds i) (j,f2 ds j)=true):=by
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
     | inr mj=>exact t8 hp.1.2 _ (w6 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h3 (c7 ws) vs)
theorem t0 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j5 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v0 neB;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+1 < s.words.length+vs.length:=y2 highb;have included:∀ i∈vs,i∈s.words:=g8;obtain ⟨hboth,hcov⟩:=t2 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (z9 (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (hcov i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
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
theorem n0 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬c2 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor;exact t0 fit small apart pos total pass
def jv (w:Nat):Nat:=Nat.mul w3 (Nat.land w full)
def jw (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q6 (Nat.land w full)) w3) full
theorem kh (w:Nat):jv w=rows w:=rfl
theorem kl (w:Nat):jw w=cols w:=rfl
def r9 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
theorem bf (scope w:Nat):r9 scope w=p0 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl;have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl;simp only [r9,p0]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r1 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 r9 shared a.1||r9 shared b.1
theorem bh (a b:Nat×Nat):r1 a b=k0 a b:=by
 simp only [r1,k0,bf]; rfl
def p3 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
theorem x5 (m:Nat) (pos:Bool):p3 m pos=j2 m pos:=by
 cases pos <;> rfl
def v5 (w m:Nat):Bool :=
 r9 (p3 m true) w||r9 (p3 m false) w
theorem cw (w m:Nat):v5 w m=p9 w m:=by
 simp only [v5,p9,bf,x5]
def r8 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r1 a b&&r8 a bs
theorem z2 (a:Nat×Nat) (bs:List (Nat×Nat)):r8 a bs=q7 a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [r8,q7,bh,ih]
def s3:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r8 a rest&&s3 rest
theorem ff (xs:List (Nat×Nat)):s3 xs=q1 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s3,q1,z2,ih]
def j9:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v5 a.1 a.2&&r8 a rest&&j9 rest
theorem w0 (xs:List (Nat×Nat)):j9 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [j9,g4,cw,z2,ih]
def v2 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66);let b:=Nat.lor a (Nat.shiftRight a 132);let c:=Nat.lor b (Nat.shiftRight b 264);let d:=Nat.lor c (Nat.shiftRight c 528);let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
theorem cv (x:Nat):v2 x=p8 66 6 x:=rfl
theorem bz (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
theorem p6 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
theorem t6 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p6,bz a b,p6]
def m7:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m7 ps
theorem m5 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d9 i ds=m7 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d9,m7,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g6 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem cf (ws:List Nat):g6 (c7 ws):=by
 induction ws with
 | nil=>intro p hp; cases hp
 | cons w ws ih =>
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e=>subst e; rfl
  | inr m=>exact ih p m
def bg (w:Nat):List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: ps=>match Nat.blt p.1 w with | true=>bg w ps | false=>p :: ps
theorem dh (w:Nat) {ps:List (Nat×Nat)} (h:g6 ps):g6 (bg w ps):=by
 induction ps with
 | nil=>exact h
 | cons p ps ih =>
  simp only [bg]
  split
  · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
  · exact h
def b8:List (Nat×Nat)->List Nat->Nat->Nat×List (Nat×Nat)
 | _,[],_=>(0,[])
 | pds,w :: ws,m =>
  match bg w pds with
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
theorem s6 {pds:List (Nat×Nat)} (hp:g6 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g6 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
 let d:=rows w^^^cols w
 match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2):=by
 have hsv:=dh w hp
 cases hsk:bg w pds with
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
theorem bv (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
theorem m8 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m7 r.2=m7 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d9 i r.2=d9 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m7,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s6 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m7 r.2=m7 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d9 i r.2=d9 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m7,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t6,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i;simp only [d9,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y7] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m5 hni_r,m5 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false];rw [t6,ih_ex i mi]
  | false =>
   simp only [c7,m7]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bv ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m7 r'.2=d|||m7 (c7 ws)
     rw [bz r'.1 d,p6,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d9 i r'.2=d|||d9 i (c7 ws)
     rw [bz r'.1 d,p6,ih_ex i mi]
def k5 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k5 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v2 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t4 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k5 c5 out ins).1=m7 ins/\(k5 c5 out ins).2=h3 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d9 q.1 rest=d9 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d9,hbf,Bool.false_eq_true,ite_false] at h1;rw [p6,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m7 rest=d9 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d9,beq_self_eq_true,ite_true] at h0;rw [← m5 hni_r,h0]
  simp only [k5,m7,h3,List.map_cons]
  change (d|||(k5 c5 (out|||d) rest).1=d|||m7 rest) /\
   ((w,v2 (c5^^^(c5&&&(out|||(k5 c5 (out|||d) rest).1)))&&&full) :: (k5 c5 (out|||d) rest).2=(w,f2 ds w) :: h3 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cv];exact ⟨rfl,rfl⟩
def l7 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s3 (k5 pt out ins).2
def l8 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&j9 (k5 pt out ins).2
theorem x7 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=l6 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,l6,hnd,Bool.true_and,ff,hlen,hsens,hmap];rfl
theorem y3 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,g2,hnd,Bool.and_true,w0]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem s8 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s7 (x7 hp hnd mask s.bin▸pass)
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n0 (y3 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gc {b u:Nat} (run:h9 full b4 b u h4.toFinset):10<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s0 9 u).words 31 (s0 9 u).bin=true:=by
    change c4.g2 h4 31 9=true;decide +kernel
   exact c4.n0 cert ⟨b,u,by change b<=9; omega,by rfl,run⟩
 · have bound:=m9 (r:=32) (xs:=[33,41,47]) run (by decide +kernel)
   have two:d2 b4 32 [33,41,47]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kd {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\10<=b/\2<=u/\h9 full b4 b u h4.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q4 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jr fan rep;obtain ⟨binMin,notMin⟩:=gc run;exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.dd
open c3
open b0
def mask (mode:Bool) (w:Nat):=m2 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k8 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w4 (pred:Bool) (x:Nat):=if pred then x else 0
def n8 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dm {s:State} (pos:c2 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos;obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw;omega
theorem gp (mode:Bool) (ws:List Nat) (a b:Nat):(rest (bank mode ws) a b).map Prod.fst=ws.filter (fun w=>w != a&&w != b):=by
 induction ws with
 | nil=>simp [rest,bank]
 | cons w ws ih =>
  by_cases hit:w != a&&w != b
  · simpa [bank,rest,hit] using congrArg (List.cons w) ih
  · simpa [bank,rest,hit] using ih
theorem hh {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=n8 (rest (bank mode ws) a b).length a b ka kb:=by
 let tail:=ws.filter (fun v=>v != a&&v != b)
 let S:=tail.toFinset
 have lengthEq:(rest (bank mode ws) a b).length=tail.length:=by
  simpa [tail] using congrArg List.length (gp mode ws a b)
 rw [lengthEq];have seteq:(c9 ws z a b ka kb).toFinset =
  insert z (b0.b3 (b0.b3 S (kb&&a != b) b) (ka&&(a != b||kb)) a):=by
  ext i
  by_cases ea:i=a <;> by_cases eb:i=b <;> cases ka <;> cases kb <;>
   by_cases eq:a=b <;> simp_all [List.mem_toFinset,w7,b0.b3,S,tail]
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
theorem gv {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(k8 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [k8,Nat.testBit_or,high]
  · simp only [k8,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k2 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w4 ka amask|||w4 kb bmask
theorem gw {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k2 (k8 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k2,Nat.testBit_or,Bool.or_eq_true]
 rcases (w7.mp mem) with hz | ⟨hw,sa,sb⟩
 · exact Or.inl (Or.inl (Or.inr (hz▸high)))
 · by_cases ea:v=a
   · have k:=sa.resolve_left (not_not.mpr ea)
     exact Or.inl (Or.inr (by simpa [w4,k,←ea] using high))
   by_cases eb:v=b
   · have k:=sb.resolve_left (not_not.mpr eb)
     exact Or.inr (by simpa [w4,k,←eb] using high)
   have hm:(v,mask mode v)∈rest (bank mode ws) a b:=by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
   exact Or.inl (Or.inl (Or.inl (gv hm high)))
theorem jn {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.b9&&&maskAll) != c4.b9):c4.kc mode (c9 ws z a b ka kb)=true:=by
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
def s2:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r2:List (Bool×Bool):=g0.map (fun k=>(k,k))
def q9 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1;let base:=k8 tail;let zm:=mask (inv==0) z;let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (n8 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.b9&&&k2 base zm a.2 b.2 k.1 k.2) != c4.b9 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem kk {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:c2 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈q9 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr;refine ⟨(ka,kb),mem,?_⟩;simp only [q9]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dm pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [hh (d0 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y2 large;omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.gx (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jn (fun _ _ m h=>gw m h) cut) pos
  next=>rfl
def n5 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d8 full s.words z then q9 s.words s.bin u ds a a z r2 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d8 full s.words z then q9 s.words (s.bin-1) s.inv ds a b z s2 else []) else [])
theorem t7 {ws:List Nat} {z:Nat} (h:d8 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cl {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem jz {s t:State} (member:t∈c3.n5 full s) (pos:c2 full b4 t):t∈n5 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cl _ ha,?_⟩
   by_cases al:d8 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h;exact kk (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (t7 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨(a,mask (s.inv==0) a),cl _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cl _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨op,hop,?_⟩
     by_cases al:d8 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact kk (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t7 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jl {s:State} (pos:c2 full b4 s):y0 b4 s=true\/∃ t∈n5 s,c2 full b4 t:=by
 rcases dy pos with done|⟨t,h,p⟩
 · exact Or.inl done
 · exact Or.inr ⟨t,jz h p,p⟩
def r5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 match conj with | true=>Nat.land (Nat.land a b) d | false=>Nat.land (Nat.lor a b) d
theorem fm (d:Nat) (conj:Bool) (a b:Nat):r5 d conj a b=b5 d conj a b:=by
 cases conj <;> rfl
def p7 (d a:Nat):Nat:=Nat.xor d (Nat.land d a)
theorem dv (d a:Nat):p7 d a=b6 d a:=rfl
def w9 (mono:Bool) (pos neg:Nat):Nat :=
 match mono with | true=>Nat.xor pos (Nat.land pos neg) | false=>Nat.xor pos neg
theorem z6 (mono:Bool) (pos neg:Nat):w9 mono pos neg=m2 mono pos neg:=by
 cases mono <;> rfl
def jd (mode:Bool) (w:Nat):Nat:=w9 mode (c4.jv w) (c4.jw w)
theorem fk (mode:Bool) (w:Nat):jd mode w=mask mode w:=z6 mode _ _
def ft (mode:Bool):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,jd mode w) :: ft mode ws
theorem fs (mode:Bool) (ws:List Nat):ft mode ws=bank mode ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [ft,bank,fk,ih]
def k1 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k1 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k1 a b ps
   | false =>
    let (cnt,msk):=k1 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem bk (a b:Nat) (ds:List (Nat×Nat)):k1 a b ds=((rest ds a b).length,k8 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl;have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl;simp only [rest] at ih;simp only [k1,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,k8,List.foldr_cons];rw [ih];rfl
def bl (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fh (pred:Bool) (x:Nat):bl pred x=w4 pred x:=by cases pred <;> rfl
def jk (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem gy (n a b:Nat) (ka kb:Bool):jk n a b ka kb=n8 n a b ka kb:=rfl
def v1 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (bl ka amask)) (bl kb bmask)
theorem cr (base zmask amask bmask:Nat) (ka kb:Bool):v1 base zmask amask bmask ka kb=k2 base zmask amask bmask ka kb:=by
 simp only [v1,k2,fh]; rfl
def v6:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x6:List (Bool×Bool):=[(false,false),(true,true)]
theorem cx:v6=s2:=rfl
theorem dn:x6=r2:=rfl
def k3 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jk tlen a.1 b.1 k.1 k.2) with
  | true=>k3 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v1 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k3 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gh ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k3 st ws bin inv tlen base zm a b z nd ks
theorem dw (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k3 c4.b9 ws bin inv (rest ds a.1 b.1).length (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k3,q9,List.filterMap_cons,gy,cr,dc] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (n8 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.b9&&&k2 (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.b9) =
    !Nat.beq (Nat.land c4.b9 (k2 (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9:=rfl
   cases h2:Nat.beq (Nat.land c4.b9 (k2 (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true];exact ih
   | true =>
    simp only [h2,hne,Bool.not_true];exact congrArg _ ih
def x8 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k1 a.1 b.1 ds;let zm:=jd (Nat.beq inv 0) z
 k3 st ws bin inv tlen base zm a b z nd pairs
theorem db (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):x8 c4.b9 ws bin inv ds a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 simp only [x8,bk,fk];exact dw ws bin inv ds a b z pairs
theorem j6 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k3 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht;simp only [k3] at ht
  split at ht
  · exact ih t ht
  · split at ht
    · exact ih t ht
    · cases List.mem_cons.mp ht with
      | inl e=>subst e; simpa [dc] using z8 hord hz
      | inr m=>exact ih t m
def n1 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=p7 full a.1
  let cur:=match l0 full ws z with | true=>x8 st ws bin u ds a a z nd x6 | false=>[]
  cur++n1 st ws bin u nd ds rest
theorem df (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n1 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then q9 ws bin u ds a a z r2 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l0 full ws (p7 full a.1) with
   | true=>x8 c4.b9 ws bin u ds a a (p7 full a.1) (b2 ws) x6
   | false=>[])++n1 c4.b9 ws bin u (b2 ws) ds rest =
   (if d8 full ws (b6 full a.1) then q9 ws bin u ds a a (b6 full a.1) r2 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then q9 ws bin u ds a a z r2 else [])
  rw [dv,m4,dn,db,ih]
  cases d8 full ws (b6 full a.1) <;> rfl
theorem s4 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n1 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n1,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l0 full ws (p7 full a.1) with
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
   let z0:=r5 full false a.1 b.1
   let c0:=match l0 full ws z0 with | true=>x8 st ws b1 inv ds a b z0 nd v6 | false=>[]
   let z1:=r5 full true a.1 b.1
   let c1:=match l0 full ws z1 with | true=>x8 st ws b1 inv ds a b z1 nd v6 | false=>[]
   c0++c1++n6 st ws b1 inv nd ds a rest
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n6 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then q9 ws b1 inv ds a b z s2 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n6,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y2 hlt;dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fm,m4,cx,db]
   cases d8 full ws (b5 full false a.1 b.1) <;> cases d8 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem v9 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n6 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n6] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l0 full ws (r5 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m4] at hal;exact j6 hord (m6 hal) t h0
   · cases hal:l0 full ws (r5 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m4] at hal;exact j6 hord (m6 hal) t h1
   · exact ih t h2
def q0 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n6 st ws b1 inv nd ds a ds++q0 st ws b1 inv nd ds rest
theorem fq (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q0 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then q9 ws b1 inv ds a b z s2 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q0,List.flatMap_cons,fr,ih]
theorem v8 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q0 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [q0,List.mem_append] at ht
  cases ht with
  | inl h1=>exact v9 hord t h1
  | inr h2=>exact ih t h2
def k4 (s:State):List State :=
 let st:=c4.b9;let nd:=b2 s.words
 (match s.inv with
  | 0=>[]
  | u+1 =>
   let ds:=ft (Nat.beq u 0) s.words
   n1 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=ft (Nat.beq s.inv 0) s.words
   q0 st s.words b1 s.inv nd ds ds)
theorem fc (s:State):k4 s=n5 s:=by
 simp only [k4,n5];congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs];exact df s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs];exact fq s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hf {s:State} (pos:c2 full b4 s):y0 b4 s=true\/∃ t∈k4 s,c2 full b4 t:=by
 rw [fc];exact jl pos
theorem s9 {s:State} (hord:b2 s.words=true):∀ t∈k4 s,b2 t.words=true:=by
 intro t ht;simp only [k4,List.mem_append] at ht
 cases ht with
 | inl h1 =>
  cases hs:s.inv with
  | zero=>simp [hs] at h1
  | succ u=>simp only [hs] at h1; exact s4 hord t h1
 | inr h2 =>
  cases hs:s.bin with
  | zero=>simp [hs] at h2
  | succ b1=>simp only [hs] at h2; exact v8 hord t h2
end b7.dd
namespace g1
open c3 b7 g7.f6
def kj (acc:Nat):List Nat->Nat
 | []=>acc
 | w :: ws=>kj (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws:List Nat):Nat:=kj 0 ws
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
structure fy where
 lengths:List Nat
 symbols:T8
def y6:Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>Nat.land v 63 :: y6 k (Nat.shiftRight v 6)
def l4 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y6 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x1 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j1 b4 (rs.headD 0) rs.tail)
theorem j3 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l4 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l4 at pass;dsimp only at pass
 split at pass
 · exact c4.s8 hv hnd pass
 · split at pass
   · exact c4.t1 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gj,hp2] at chain;rw [s5,hp2] at high;have lo:=kf high;have hi:=m9 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n2:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n2 as bs
 | _,_=>false
theorem dx {xs ys:List Nat} (h:n2 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n2] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n2] at h
  | cons b bs =>
   simp only [n2,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q5 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n2 s.words t.words
theorem ct {o:Option State} {t:State} (h:q5 o t=true):o=some t:=by
 cases o with
 | none=>simp [q5] at h
 | some s =>
  simp only [q5,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dx h.2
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
      match q5 (next code) t with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l4 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cd {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j8 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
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
            | inl h=>subst h; exact later _ _ (ct hfound)
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact j3 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fg {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y0 b4 s=false) (ok:j8 c4.c5 pds syms next split ebits emask (dd.k4 s) code=some rest):¬c2 full b4 s:=by
 intro run
 rcases dd.hf run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cd hv (dd.s9 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jh (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jh dictionary k (Nat.shiftRight v 9)
def cz:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m1 w (cz ws acc)
def fp (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jh dict 6 (Nat.shiftRight code 9)
 ⟨cz xs [],Nat.sub total u,u⟩
def j0 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:j0 bank start a) (y:j0 bank (start+a) b):j0 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem jb (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬c2 full b4 _t:=by contradiction
end g1
namespace g1
open c3 b7
def jg (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def d5 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fp dict total (jg pages width i)) | false=>none
def x0 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y0 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match j8 pt (c4.c7 s.words) syms next split ebits emask (dd.k4 s) code with
     | none=>false
     | some rest=>x0 pt syms bank next split ebits emask (start+1) len rest
def l2 (book:fy) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x0 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fb {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x0 c4.c5 syms bank next split ebits emask start len code=true):j0 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x0] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass;dsimp only at pass
   cases hnd:y0 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass;dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass;dsimp only at pass
     cases he:j8 c4.c5 (c4.c7 t.words) syms next split ebits emask (dd.k4 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fg (c4.cf t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d7 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:l2 book bank next split ebits start len code=true):j0 bank start len :=
 fb later pass
theorem d6 {dict total n width pages} (safe:j0 (d5 dict total n width pages) 0 n):∀ i t,d5 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y2 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d5,h] at get
end g1
end jm
open jm jm.c3 jm.g1
namespace w2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:fy:=⟨[],(N (N (f8 0x83 0x193 0x147 0x241 0xad 0 0 0) (f8 0x103 0x1c9 0x127 0x3fe71c0 0x313 0 0 0) (f8 0x73 0x2e9861c 0x125 0x31c590 0x219e590 0 0 0) (f8 0xe3 0x59 0x824180 0x2fb6590 0 0 0 0) (f8 0xa3 0xeb 0x10f 0x259f698 0 0 0 0) (f8 0xc7 0x213 0x171c32c 0x195 0 0 0 0) (f8 0x67 0x12b 0x171ce30 0xf6d3c8 0 0 0 0) (f8 0x381 0x11b 0xf1c524 0x33cb690 0 0 0 0)) (N (f8 0xb 0xe30860 0x1d1 0x2c3 0xbf 0 0 0) (f8 0x63 0x2f 0x75 0xc5 0x343 0 0 0) (f8 0x113 0x3f 0x2d 0x51c32c 0x31c36d0 0 0 0) (f8 0xc3 0x69 0x2e24180 0xcd 0 0 0 0) (f8 0x3b 0xb1 0x117 0x6d 0 0 0 0) (f8 0xb3 0x223 0x99 0x19b 0 0 0 0) (f8 0x7b 0x11c3698 0x259e388 0x171c590 0 0 0 0) (f8 0xf3 0xf1c698 0xf1d754 0x3698e30 0 0 0 0)) (N (f8 0x13 0x163 0x5551c0 0x82411c 0xdf 0 0 0) (f8 0x1c1 0x37 0x14b 0x169 0x11c590 0 0 0) (f8 0x2f9e388 0xe7 0xa9 0xf34590 0x379e180 0 0 0) (f8 0x9b 0x5f 0x33cb698 0xfb 0 0 0 0) (f8 0xd3 0x283 0x191 0xd5 0 0 0 0) (f8 0x87 0x145451c 0x151 0x1c7 0 0 0 0) (f8 0x31d6590 0x15 0x36d1454 0x1754590 0 0 0 0) (f8 0xab 0x1f6d3c8 0x171cf24 0x379e590 0 0 0 0)) (N (f8 0x43 0x97 0x14d3698 0xa2c31c 0xef 0 0 0) (f8 0x7 0x243 0xe308a0 0x185 0xe1c080 0 0 0) (f8 0xe30824 0x89 0x1e68a24 0x11554d0 0x3fe73c8 0 0 0) (f8 0x4f 0x51 0x95 0x263 0 0 0 0) (f8 0x10b 0x25 0x51c698 0x13b 0 0 0 0) (f8 0x1e71454 0x1755124 0x1b3 0x291 0 0 0 0) (f8 0x1c3 0x187 0x379e388 0x1755460 0 0 0 0) (f8 0x133 0xc9 0x1e71460 0x37d6590 0 0 0 0)) (N (f8 0x37d71c0 0x49 0x39 0x1e60824 0xf7 0 0 0) (f8 0x1b 0x171c124 0x109 0x1a1 0xe1c698 0 0 0) (f8 0x47 0x153 0x161 0x13cb698 0 0 0 0) (f8 0x2b 0xdb 0x33cb6d0 0x323 0 0 0 0) (f8 0x53 0x77 0xd9 0x159 0 0 0 0) (f8 0x143 0x3fef3c8 0x383 0x2a3 0 0 0 0) (f8 0x5b 0x1e68a2c 0x45 0x1f54180 0 0 0 0) (f8 0x107 0x111 0x1e714d0 0x3ed3698 0 0 0 0)) (N (f8 0x4b 0x57 0x4d 0x1f24180 0x15b 0 0 0) (f8 0x8b 0x31c3698 0x141 0x1e1 0xf1c080 0 0 0) (f8 0x183 0x303 0x181 0x145571c 0 0 0 0) (f8 0x203 0xe30080 0x7f 0x11c698 0 0 0 0) (f8 0x6b 0xbb 0xf1 0x165 0 0 0 0) (f8 0xcb 0x9f 0x51c388 0x301 0 0 0 0) (f8 0x1a3 0x25d71c0 0xb5 0x1f651c0 0 0 0 0) (f8 0x31 0x18b 0x85 0x3fd6180 0 0 0 0)) (N (f8 0x23 0xcf 0x79 0x2e98630 0x189 0 0 0) (f8 0x2f9e590 0x6f 0x369861c 0x221 0x171c180 0 0 0) (f8 0x33 0x121 0x1c5 0x1755060 0 0 0 0) (f8 0xe1 0xa1 0xa5 0x14d171c 0 0 0 0) (f8 0x123 0x129 0x20b 0x16b 0 0 0 0) (f8 0x8f 0x65 0x11c171c 0x31c698 0 0 0 0) (f8 0x2fa6180 0xb7 0x131 0x259e180 0 0 0 0) (f8 0x71 0x55 0x115 0x3fef388 0 0 0 0)) (N (f8 0x93 0x91 0xaf 0x3fa6180 0x1cb 0 0 0) (f8 0x27 0xc1 0xd7 0x249 0x1f653c8 0 0 0) (f8 0xf 0xa7 0x1d3 0x239e590 0 0 0 0) (f8 0x17 0x1e3 0xb9 0x17554d0 0 0 0 0) (f8 0x31c1060 0x35 0x403 0x171 0 0 0 0) (f8 0x61 0xe9 0x171c388 0x51c180 0 0 0 0) (f8 0x1f 0xe5 0x173 0x2fef3c8 0 0 0 0) (f8 0x29 0xd1 0x149 0x1d 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xc0c0c0c0c0c0c0c0 0xffffffff2a2a2a2a 0xf5f5f5f5f0f0f0f0 0x3f3f30003f3f3000 0xd5d5d5d5d5d5c0c0 0 0 0) (f8 0xffaaffaaffaaffaa 0xcc00cc00cc00cc00 0xff15ff15ff15ff15 0xf0f0c000f0f0c000 0xf5f5f5d5f5f5f5d5 0 0 0) (f8 0x55005500550055 0xc0c0c0c080808080 0xccddccddccddccdd 0x1f1f1f1f1f1f1f1f 0xffaaff80ffaaff80 0 0 0) (f8 0x3f003f003f003f 0x2a002a002a002a 0xc000c000c000c000 0xd5d5c0c0d5d5c0c0 0xf555f000f555f 0 0 0) (f8 0xfff0ff00fff0ff00 0xf0f0f000f0a0f000 0xff00c000ff00c000 0xf333f000f333f 0x3f7f3f7f2a2a2a2a 0 0 0) (f8 0xfff0fff0fff0fff0 0xffffcc00ffffcc00 0xf0f0f5f0f0f0f5f 0xc0c0ccc0c0c0ccc 0xd5d5d5d5d5d58080 0 0 0) (f8 0xf0a0f0a0f0a0f0a0 0xf0f5f0f5f0f5f0f5 0xf0c0f000f0c0f000 0x3f303f303f303f30 0xfff0aaa0fff0aaa0 0 0 0) (f8 0x55555555 0xf5f5f0f0f5f5f0f0 0x3f00ff003f00ff 0xaa80aa80aa80aa80 0 0 0 0)) (N (f8 0xffffffffaaaaaaaa 0x3f3f3f3f2a2a2a2a 0x15001500150015 0x3f3f3f3f7f7f7f7f 0xddddddddcccccccc 0 0 0) (f8 0xffffc0c0ffffc0c0 0xcccccccc88888888 0xffc00000ffc00000 0xf0f0f000f0f0a000 0xfafafa2afafafa2a 0 0 0) (f8 0xffffaaaaffffaaaa 0xdddddddddddddddd 0xffffffff80808080 0x3f3f3f3f3f3f2a2a 0xfff0ff30fff0ff30 0 0 0) (f8 0xfffff0f0fffff0f0 0xf5f0f5f0f5f0f5f 0xc080c080c080c080 0xfa2afa2afa2afa2a 0x3f003f007f007f 0 0 0) (f8 0xffffccccffffcccc 0xff3fff3fff3fff3f 0xffc0ffc0ff80ff80 0x55005500ff00ff 0x55557f7f55557f7f 0 0 0) (f8 0xffffffffff00ff00 0xf0f3f3f0f0f3f3f 0x3f3f3f3f3f2a3f2a 0xf0f0aaa0f0f0aaa 0xf050f050f000f000 0 0 0) (f8 0xfff00000fff00000 0xff88ff88ff88ff88 0xfcccf000fcccf000 0x3f3f30303f3f3030 0 0 0 0) (f8 0xffffffffffaaaaaa 0xff33ff33ff33ff33 0x3f3f3f003f3f3f 0xaaaa8080aaaa8080 0 0 0 0)) (N (f8 0x3f3f3f3f3f3f3f3f 0xcccc0000cccc0000 0x3f2a2a2a3f2a2a2a 0x5555557755555577 0xf020f020f020f020 0 0 0) (f8 0x5555555500000000 0xffaaff00ffaaff00 0xffffffaaffffffaa 0xf0f0f0f0c0c0c0c0 0xff2a0000ff2a0000 0 0 0) (f8 0xffff0000ffff 0xfcfcfcfcfcfcfcfc 0xcccc0000cccc 0x3f3f3f7f3f3f3f7f 0xffff003fffff003f 0 0 0) (f8 0xeaeaeaeaeaeaeaea 0xffff5555ffff5555 0xc0c00000c0c00000 0xff555555ff000000 0x55007f0055007f 0 0 0) (f8 0xffffffffffff0000 0xff80ff80ff80ff80 0xffff00ccffff00cc 0x55007700550077 0x557f557f557f557f 0 0 0) (f8 0xc0d5c0d5c0d5c0d5 0xf3f0f3f0f3f0f3f 0x5555555555005500 0xf0f0fff0f0f5fff 0xf0a0a0a0f0a0a0a0 0 0 0) (f8 0xffff8888ffff8888 0xffa0ffa0ffa0ffa0 0xfcfcfc00fcfcfc00 0x3f7f3f7f3f7f3f7f 0 0 0 0) (f8 0x1515151515151515 0xffd5ffd5ffd5ffd5 0x77007700770077 0xc0c0c0f0c0c0c0f0 0 0 0 0)) (N (f8 0xffffff00ffffff00 0xffffffccffffffcc 0x3f3f3f003f3f3f00 0x5555777755557777 0xf030f030f030f030 0 0 0) (f8 0xf0f0fff0f0f0fff 0x7777777777777777 0xffffffffcccccccc 0xfcf0cc00fcf0cc00 0xff2a2a2aff2a2a2a 0 0 0) (f8 0xf000f000f000f000 0xf0f0f3f0f0f0f3f 0xcc00cc00cc00cc 0xaa88aa88aa88aa88 0xffffd500ffffd500 0 0 0) (f8 0xff000000ff 0xffffccccffff8888 0xcfcfcfffcfcfcfff 0xffaaff88ffaaff88 0x5f5f5f005f5f5f 0 0 0) (f8 0x3f3f3fff3f3f3fff 0xffc0c0c0ffc0c0c0 0xffffc0c0ffff8080 0x55555500000000 0x7f2a7f2a7f2a7f2a 0 0 0) (f8 0xff000000ff000000 0x5500550055005500 0x55555555ffffffff 0xf0f3fff0f0f3fff 0xf0f08080f0f08080 0 0 0) (f8 0x5f5f5f5f5f5f5f5f 0xffccff00ffccff00 0xff55ff5500000000 0x5555555555000000 0 0 0 0) (f8 0xaaaa0000aaaa0000 0xffff3333ffff3333 0xf5f0fff0f5f0fff 0xc0d0c0d0c0d0c0d0 0 0 0 0)) (N (f8 0x5555555555555555 0xfafafaaafafafaaa 0xaa00aa00aa00aa00 0xaaaaaa2aaaaaaa2a 0xf0d5f0d5f0d5f0d5 0 0 0) (f8 0xfffff000fffff000 0xff00ff00aa00aa00 0x7f7f7f7f7f7f7f7f 0xffff3030ffff3030 0xff30ff30ff30ff30 0 0 0) (f8 0x3333333333333333 0xffc0ff00ffc0ff00 0xd500d500d500d5 0xaaaaaa00aaaaaa00 0xfffff030fffff030 0 0 0) (f8 0x3f2a3f2a3f2a3f2a 0xf00ff000f00ff 0xd5d50000d5d50000 0xffaaffaaff00ff00 0xf0f7f7f0f0f7f7f 0 0 0) (f8 0x8888888888888888 0xffff0000ffaa0000 0xffffff3fffffff3f 0x7f007f007f007f 0x7f7f7f7f2a2a2a2a 0 0 0) (f8 0x3f003f003f003f00 0x5555000055550000 0xaaaa8888aaaa8888 0xf0f5f5f0f0f5f5f 0xf5f5f500f0f0f000 0 0 0) (f8 0xfff0f0f0fff0f0f0 0xffffffff88888888 0xffccf0c0ffccf0c0 0x5555557f5555557f 0 0 0 0) (f8 0xff55ff55ff00ff00 0xffff5555ffff0000 0x3030300030303000 0xc5c5c5d5c5c5c5d5 0 0 0 0)) (N (f8 0xf0f0f000f0f0f000 0xffff0000aaaa0000 0xaaaaaaaa00000000 0xc0d5d5d5c0d5d5d5 0xf0f0a0a0f0f0a0a0 0 0 0) (f8 0xd5d5d5d5d5d5d5d5 0xffffffffffaaffaa 0xaa2aaa2aaa2aaa2a 0xffffa0a0ffffa0a0 0xff3fff00ff3fff00 0 0 0) (f8 0xff00ff00ff00ff 0xfffff0c0fffff0c0 0x505055505050555 0xbfbfbfbfbfbfbfbf 0xffffffff0a0a0aaa 0 0 0) (f8 0x3030303030303030 0x55555500555555 0xf5f5f555f5f5f555 0xffff3f3fffff2a2a 0xf5f5f5f0f5f5f5f 0 0 0) (f8 0xa0a0a0a0a0a0a0a0 0xffff3f3fffff3f3f 0x555500005555 0x30f33ff030f33ff 0xbfbfaaaabfbfaaaa 0 0 0) (f8 0x3f3f00003f3f0000 0xaaaaaa88aaaaaa88 0xaaaaaaaaffffffff 0xf2a0f2a0f2a0f2a 0xf5f5f55500000000 0 0 0) (f8 0x8080808080808080 0xffffffffa0a0a0a0 0xffccffccff88ff88 0x555555ff555555ff 0 0 0 0) (f8 0xffeaffeaffeaffea 0xd0d0d0d0d0d0d0d0 0x3377337733773377 0xc8c8c888c8c8c888 0 0 0 0)) (N (f8 0xffc0ffc0ffc0ffc0 0xffffff00ffaaff00 0xbfaabfaabfaabfaa 0xe0e0e0e0e0e0e0e0 0xf0f0d000f0f0d000 0 0 0) (f8 0xf0f0f0f0f0f0f0f 0xffffffffffffaaaa 0xaaaa2a2aaaaa2a2a 0x5f005f005f005f 0xffaa3f2affaa3f2a 0 0 0) (f8 0xcccccc00cccccc00 0xffffffc0ffffffc0 0x3f3f3f3f3f3f0000 0xcccccc88cccccc88 0xffffffffffc0ffc0 0 0 0) (f8 0xffccffccffccffcc 0xa0a0aaa0a0a0aaa 0xfafafafafafafafa 0xffffffff3f3f3f3f 0x3737377737373777 0 0 0) (f8 0xf0f0f0c0f0f0f0c0 0xffff8080ffff8080 0xaaaa0000aaaa 0x50505d5050505d5 0xc0d5c0d580d580d5 0 0 0) (f8 0xff55ff55ff55ff55 0xccccc000ccccc000 0xc0c0c080c0c0c080 0xf3f0fff0f3f0fff 0xff3fff3fff2aff2a 0 0 0) (f8 0xf0c0f0c0f0c0f0c0 0xffffffffc0c0c0c0 0xfff0ccc0fff0ccc0 0x5577557755775577 0 0 0 0) (f8 0xffff2a2affff2a2a 0xeeeeeeeeeeeeeeee 0x3a3a3a2a3a3a3a2a 0xcacacaeacacacaea 0 0 0 0)) (N (f8 0x2a2a2a2a2a2a2a2a 0xffffffff 0xf5f55555f5f55555 0xf0f03030f0f03030 0xf555f555f000f000 0 0 0) (f8 0xf0f00000f0f00000 0x3f3f00003f3f 0xaaaaaa80aaaaaa80 0xf0f0fff0f5f0fff 0xffaaff2affaaff2a 0 0 0) (f8 0xc0c0c000c0c0c000 0xffffffffff000000 0x5555555555550000 0xd5c0d5c0d5c0d5c0 0xffffffffffffc0c0 0 0 0) (f8 0xff2aff2aff2aff2a 0xf0f05050f0f05050 0xfcfcfcccfcfcfccc 0xc0000000c0 0x3f2a3f2a7f2a7f2a 0 0 0) (f8 0xffaaaaaaffaaaaaa 0xffffc000ffffc000 0x5500ff005500ff 0xa0a0a2a0a0a0a2a 0xd5d5d5d5d5c0d5c0 0 0 0) (f8 0xcfcfcfcfcfcfcfcf 0xf0a0f000f0a0f000 0xd5d5d5d500000000 0x3020302030203020 0xffa0a0a0ffa0a0a0 0 0 0) (f8 0xf0f0c0c0f0f0c0c0 0xcc88cc88cc88cc88 0xffffff00aaaaaa00 0x80d580d580d580d5 0 0 0 0) (f8 0xffffff00ffffaa00 0xf0f0f0a0f0f0f0a0 0x3f3f2a2a3f3f2a2a 0xd500d500d500d500 0 0 0 0)))
def p10u3d0:=d5 E 13 1 9 (L 0x1fb)
def p10u3d1:=d5 E 12 17 16 (N (q [0x9fb25fb13fb03fb,0x3eb90fa27fa277a,0x2dfa2dba1ffa1fda,0x2bfa2bea0bfa0bf2]) (L 0x4fb) Z Z Z Z Z Z)
def p10u3d2:=d5 E 11 96 25 (N (q [0x5b,0xfd0902fc80817f40,0x40bea0a13fc850b7,0xe4283ff2141fd90a,0x15fc850afa4282de,0x4100bf2b605f9010,0x2fc80817c4000bf9]) (q [0x1215,0xfd003d7e80857d45,0x41ff9041575040af,0xa89057d5f02bea12,0x15f57a0afa8007bd,0x4541fe9040579000,0x5be82017f4480bf2]) (q [0x2c94,0xdd0207be8203ff44,0x81ffa120ffd0107f,0x68083f940061ea04,0xf6d0407f68903fb,0x4241fda600fe5020,0xabe82057f400f9fa]) (q [0x413,0x3d0909de8084ef40,0x4276a2693bd1353d,0xe81059f4102dba12,0x16dd010b7e8085bd,0x40129fa04165d120,0xb6e8085b74042daa]) (q [0x1201,0xf58101fa8000fd41,0x90fa24487d09243,0xe80921f40490ea00,0xae7d0209be8204ef,0x448277a0213fd010,0x9fa8024ff4014ffa]) (q [0x39,0x7d02023ec001bf60,0x39fa00a6fd0204b,0xcc0047f40802fb08,0x1fd8900fec000ff,0x40802eb0801f58a0,0xfac9007d61c03eb]) Z Z)
def p10u3d3:=d5 E 10 221 34 (N (N (q [0x50f7a,0x4201416f2000602f,0xc801800bf2080102,0xfc8081416e208010,0x2f8850040be2b601,0x2f8838040be21c0,0x102f8800080af100,0x5be400100bf90,0x102fe400040be9]) (q [0x12010b6e,0x8000c2df904010b3,0xa820042daa14010b,0x7a838042daa12010,0xb6a8080c2de90003,0xb7a4000928fa000,0x51fe810042cba04,0x10b2a850042daa2,0x4010b6a8105928ba]) Z Z Z Z Z Z) (N (q [0x3002fa,0x410141ed1000b07b,0x6420141fd9600507,0xf2410142af1000b0,0xabe420142bf9007c,0x2fe401e80bf9020,0x50afa410142ae100,0xb0aba420142be9f,0x8050afa7d0142be9]) (q [0x309fa,0x4000926fa000153f,0xa810242672040109,0x9e84804277a04010,0x99a83804276a1201,0x9da8104d267a021,0x353da810102cba00,0x60b6e810242cb20,0x4010b3e820042dba]) Z Z Z Z Z Z) (N (q [0x20509fe,0x4081427e9000549f,0xe410142cf1000b0b,0x3e408142df902050,0xb7a4001529f90000,0x8fe410141ef1000,0xb07be420141ff900,0x5b07fe448141ff10,0x20507f6408141fc9]) (q [0x2401243a,0x8380490ea1201243,0xa800115cfa000157,0x3a81010267a00060,0x9de8100426fa0801,0x9de8000c27f9040,0x109ba82004276a14,0x109da89004276a0,0xe0109fa8080c27e9]) Z Z Z Z Z Z) (N (q [0x80102fe,0x848040bf2000501f,0xe410040ae2000105,0xba820040bea14010,0x2fa890040be2005b,0xfa838040bea120,0x102f88003803ea02,0x501fa4001407e90,0x40509bc4002c26f9]) (q [0x80101fa,0x8002807ea000701f,0xa8480407ea000104,0x7a8000806ea00040,0x1fa8004807ea0009,0x1fa8000c11ea000,0x101fa4001890fa08,0x1243e8480490fa0,0x801243a8500490ea]) Z Z Z Z Z Z) (N (q [0x120f7a,0x800243dea041507b,0xa420541fe9241507,0xfa7e0541fe912150,0x7fa7d0541fe90003,0xafa4000007e9040,0x402bc8001016fa00,0x602fe8001439f90,0x307e810040af2]) (q [0x401fe,0x8002407fa00011cb,0xa8101002eb000600,0xf2c000439ea040a0,0xbac2028036b0001,0x287a800054dea040,0x700bac201c03ab00,0x10cfa8102402e30,0x108fa8100406ea]) Z Z Z Z Z Z) (N (q [0x23d3e,0x810042aea08010af,0xa848042bea041507,0xbe420541ff912150,0x7fe4000007f90404,0xaba800182bea047,0xc0aba810242ae200,0x1508fa411e82aea0,0x20f3a800103dea]) (q [0x1072fa000203,0x3ec000019fa00020,0xe3e8002472f20002,0x8bc8000472fa040,0x400bec001803db00,0x10e7e8102402f30,0x108fe8000806fa]) Z Z Z Z Z Z) (q [0x2183a,0x8001061ea0012187,0xa8002461ea040407,0xb6810241ed2000f0,0x8f6410c01eca0830,0x7f2890c01fca123,0x7f2810102afa00,0x60afe80008f8fa0,0x4090abc8005423f9]) (q [0xa30b6e,0x810101efa000607f,0x68003c39f9000f53,0x7e410241ef2000f0,0x8fe410041eda0801,0x7f6848041fda040,0x107b2820041fca14,0x107f2890041fca0,0xe0107f2848041fca]))
def p10u3d4:=d5 E 9 284 40 (N (N (q [0x30040bc2405004,0xb620300040bc240,0x38040ba24070040b,0xe20010100af10000,0x1016f90000180bf9,0x10040af1002004,0xbf90010040ae100,0x416e90020040b,0xe90050040be90038,0x40be900003803e9]) (q [0x2020c01eca2048c0,0x1ec201803c23c900,0x10182afa00005419,0xf900105422f12020,0x42aea0030042bca,0x2048042ae2000854,0x23e92020541ef900,0x30541fd92048541e,0xf100000806f90000,0x1007f900002407f9]) (q [0x102406f200000c,0x23f900200472ea00,0x101802cb00000419,0xca00100438ea0050,0x472ea202028026b,0x5004396a001004,0xa0ea002004a16a00,0x380472ea20201c02,0xab00380439aa0010,0x432ea00200433aa]) Z Z Z Z Z) (N (q [0x30142bf90011f0,0xaf10011e80af120,0x8142ae14008142b,0xe92020142ae10020,0x2c2ae90030142be9,0x23e0142ae123d014,0x2ae10010143ce100,0x2c3ce90020143d,0xe900301416f20030,0x40bd240081416e2]) (q [0x2048041ed200083c,0x23d92020041eca00,0x83c39c92050041e,0xca4050041f4a0008,0x3ca1c900083d4dc9,0x2038041eca403804,0x1f8a2048041ec200,0x83c23c900101060,0xea00102460e20000,0xc023e900103c22d1]) (q [0x1872,0xfa00000818fa0020,0x472fa00101802db,0x419da001004,0x38fa00480472f200,0x100422f200000c72,0xf900101006fa0000,0x1807da00000c39f9]) Z Z Z Z Z) (N (q [0x4008141fc9a00814,0x1fc902d8041fc970,0x8141fc99008141f,0xc10070041fc90010,0xc00ae10000c016e9,0x20c00be9202014,0x1ed100202c1ed921,0x80141ec101802c1e,0xc94180141fc92020,0x142af100202c2af9]) (q [0x90080c2da9000820,0x2de900000433e900,0x100c2ce900480c2d,0xa90018202de90000,0xc33e900000946fa,0x2050042caa00128c,0x2cba0010181eda00,0x103c38f900000019,0xf900103c22f12020,0x41eda00083c39d9]) Z Z Z Z Z Z) (N (q [0xa008142de9007004,0x2de900101528f100,0x28c0bf900000822,0xf100000423f90000,0x423e92020141ef1,0x202c1ef9003014,0x1fd90001801fd920,0x8141ed14008141f,0xd99008141fd12008,0x141ec100082c1ec9]) (q [0x2048042662001018,0x2cba2020042cba00,0x30042d9a2048042c,0xb200100c2cf90048,0xc2db92020042caa,0x30042d8a205004,0x2cea4050042d2a20,0x38042caa2048042c,0xa220080c2ce90050,0xc2de900380c2da9]) Z Z Z Z Z Z) (N (q [0x90081407e1000038,0x7e900101406e100,0x2c06e900201407,0xe900016c07e90048,0x1407e120081426f1,0x20081426e100082c,0x26e970081427e900,0x700427e900101526,0xf12008142cf12008,0x142ce100082c2ce9]) (q [0x205004266a203804,0x26ea403804272a00,0x86427e920080c26,0xe940080c27690050,0xc276900380c27e9,0x82027e900100c,0x26e900200c276900,0x182027e900000ca1,0xe900000d4fe92048,0x42672203804266a]) Z Z Z Z Z Z) (N (q [0x81439e9205004,0xae24050040b6a00,0x814a1e900018003,0xca2038040ae24038,0x40baa00081433e9,0x103802e2002038,0x3ea00483803e200,0x411e920081406,0xe140081407e90050,0x1407e900381407e9]) (q [0x1c07e9004804,0x7e900300490da00,0x300490ca40500490,0x6a40380490aa0000,0x195cfa0020055cea,0x1018267a000030,0x2779202004267a00,0x3004275a00100c26,0xf900200c27792020,0x4266a003004274a]) Z Z Z Z Z Z) (N (q [0x2407e900000c,0x11e90010180af200,0x1816fa00001419,0xf900101438f10000,0x2c38f92020040af2,0x30040bda000814,0x39f900101406f100,0x201407f900481407,0xf12020040ae20020,0x416ea0030040bca]) (q [0x480411e2000080,0x3ea00101006ea00,0x1807ca00000c39,0xe900000d4de90010,0x2406e200000c3bea,0xc23e900100c,0x10e200200c11ea00,0x480c11e200008007,0xea00100406e90020,0x407e900002807e9]) Z Z Z Z Z Z) (N (q [0x10182aea001054,0x22e10010103cea00,0x10243ce200007823,0xe92020541ee90030,0x541fc923e0541ee9,0x2048541ee123d054,0x1ee900100c2ae900,0x200c2be900480c2b,0xe900000806e90000,0x1007e900004807e9]) (q [0x480472e2001004,0x22e20000ac03ea00,0x80c72e920200406,0xea00300407ca0008,0xc39e900102806ea,0x2028076a00101c,0x6ea00201c07aa20,0x480406e20000043b,0xea00080c23e90010,0x410e200200411ea]) Z Z Z Z Z Z))
def p10u3d5:=d5 E 8 213 48 (N (N (q [0x2020143ce10000,0x202c3ce900607004,0xbc2000010180af1,0x1816f90020,0x20040af100003004,0xbd9002020040ae1,0x200416e90000,0x30040bc900205004,0xae1004050040b69,0x2038040ae10040,0x38040ba900001038,0x2e10000203803e9]) (q [0x1000c27e90000,0x100ca0e90000200c,0xa169002030042c9a,0x20480c2cb10020,0x30042c8a40405004,0x2c2a0020500c2ce9,0x20380c2ca94090,0x80c2ca100000874,0x2da9002008202ce1,0x100042da90000,0x100432e90020480c,0x2ca1000018742da9]) Z Z Z Z Z Z) (N (q [0x80a008141f494070,0x8141ec180700814,0x1f89002070041ec1,0x4070041fc90090,0x70041fc1002020c0,0xae1000020c016e9,0x404180141ec10041,0x802c1ec900203014,0x2af10000285419f8,0x404008142ae10060,0x8142bc900203014,0x2ae10000302c2ae9]) (q [0x20200c26790000,0x300c275900203004,0x264a000008302749,0x40403804262a0020,0x86426e94040080c,0x26690060080c2749,0x20500c26690020,0x380c26e90040380c,0x27290020082026e1,0x20200c26690000,0x300c274900201820,0x26e1004018202769]) Z Z Z Z Z Z) (N (q [0x18007c94070,0x81426e100207004,0x26e140a008142ce1,0x2070042ce10000,0x52be90000128c,0xaf10000100422f1,0x100422e10000,0xac03e900203014,0x1ed10000302c1ed9,0x404008141ed14040,0x8141ec10040082c,0x1ec940a008141ec1]) (q [0x20200c10e20000,0x300c11ca00001820,0x39e90000108006e2,0xd2be90020,0x200406e900003004,0x7c90000102806e9,0x202807690000,0x101c06e90000201c,0x7a90020480406e1,0x43be90000,0x1030267900203004,0x265a000008302759]) Z Z Z Z Z Z) (N (q [0x100410e10000,0x200411e900004804,0x11e14040081406e1,0x60081407c90010,0x280c39e800205014,0x6e1004050140769,0x20381406e10040,0x381407a900001038,0x6e10000203807e9,0x483807e10020,0x201406e10000202c,0x6e90000301407c9]) (q [0x500c39690000,0x380c72e90020201c,0x6aa0000380c39a9,0x10043ae20020,0x80c22e100202004,0x10e20000300411ca,0x82039e90000,0x108002e200001018,0x6ca0000000c19c9,0x100c38e90000,0x100c3ae2000000ac,0x7e90000100c22e1]) Z Z Z Z Z Z) (N (q [0x280c39f80020,0x30040ac200000814,0x19c90020081438e1,0x82c38e94040,0x50040a6200a00814,0x396900200814a0e1,0x400814a1694040,0x38040aa200700814,0x39a90020081432e1,0x40081433a90020,0x203802e200003038,0x3ca0000700439e9]) (q [0x100c38f90000,0x100c22f100003004,0x72ca0000100418ca,0x405004726a0020,0x5004386a00202004,0xa06a0040380472aa,0x20380438aa0020,0x200432aa000010ac,0x2e20040080c72e9,0x20300406ca0000,0x80c19c90020080c,0x38e900202028066a]) Z Z Z Z Z Z) (N (q [0x20480c2ae10000,0x101006e900000018,0x7c90000102406e1,0xc3be90000,0x100c10e10000200c,0x11e90000480c11e1,0x8007e90000,0x101418f10000002c,0x18f9002030040ad2,0x81419d90020,0x81438f100202014,0x6f10000301407d9]) (q [0x300472da,0x100418da0000,0x200c72f900001018,0x6da0000000c19d9]) Z Z Z Z Z Z) (q [0x20083c22c10001,0x58041fc9000010c0,0x22e10021803c22c1,0x105418f90020,0x30042aca00000854,0x19c90020085422e1,0x2030541ed90000,0x101006f900000018,0x7d90000102406f1,0x107822e10020,0x30541ec90020200c,0x2ae90000300c2bc9]) (q [0x2018202ce10090,0x18202da10001000c,0x2da90000100c32e9,0x818f90020,0x83c38d900000004,0x19d90020083c22d1,0x20083c38c90000,0x419c940405004,0x1e4a00a0083c3949,0x20083ca0c90040,0x83ca14940403804,0x1e8a0070083c3989]))
def p10u3d6:=d5 E 7 85 56 (N (q [0x303807c900,0x700c39e80000,0x20301406c1000000,0x10052ae100000010,0xac02e18080a00814,0x1e4180807008141e,0x8100404070041ec1,0x20285418f000,0x406008142ac10000,0x2030040ad1000020,0x30040ac100404050,0x40a610040403804,0xaa1000020203802,0xe1000000303803c9]) (q [0x40a00814386100,0x40400814a0610040,0x70081438a1004040,0x81432a100002030,0x3802c20000007004,0x19c9000020700438,0xe1000020200410e1,0x300411c900,0x4060081406c10040,0x10280c38e0004040,0x501406610000a028,0xc39680040403814,0x6a1000070280c39,0xa8000020203806e1]) (q [0x40a0083c384900,0x4040083ca0490040,0x70083c3889000021,0x58041ec100002008,0x5418c90000001018,0x6d9000020300c2a,0xc9000000101806c9,0x100c3ae100,0x20200c10e10000,0x300c11c9000000,0x108006e100002008,0x1418d10000203014,0x6d1000020280c38,0xf0000020081418c1]) (q [0x20300c265900,0x20083026490040,0x60080c2649004040,0x380c262900002030,0xc26490040401820,0x2661000060182027,0x49000021000c26e1,0x1a5427e800,0x20200ca0690000,0x2008742ca1000021,0x42ca100002018,0x742ca1000021000c,0x2ca1000000100418,0xd9000000100418c9]) (q [0x40380c72a900,0x20380c38a90000,0x20300410c2000000,0x82019c900002008,0x2038e1000000100c,0x18c900000010ac06,0xe1000020300c10c2,0x182019c900,0x20182038e10000,0x100d2ae1000020,0x300406c900002020,0x280669000020201c,0x6a900000010043a,0xe100002008302659]) (q [0x300c72d900000010,0xc18d9000060080c,0x72c9000020080c18,0xc9000020500c3869]) Z Z)
def p10u3d7:=d5 E 6 12 47 (q [0x40104031820,0x80608063060300c,0x10132080201a5426,0xe000406018218200,0x81c0106304010180,0x20860c0a0280c386,0x80e050187140008,0xc0e01b040103806,0x1c700020303802c1])
def p11u2d0:=d5 E 13 1 9 (L 0x1fa)
def p11u2d1:=d5 E 12 28 17 (N (q [0x3cfd,0x97e853f453fa49f,0xd0ffea17f413fa01,0xfd00fa94ff44dfa9,0xffd12fe9fff40bf9]) (q [0x23f,0xd157ea33f50dfa02,0xfd013e8b3f409fa1,0xfd0d7e90ff445fa]) Z Z Z Z Z Z)
def p11u2d2:=d5 E 11 194 26 (N (N (q [0x3c02fe44,0x80bf90536fe56c0b,0xf91402fe4a40bf94,0x902fe47c0bf90902,0xfe414d9f90017fe4,0x40bf90102fa54c0,0xbf92502fe5480bf9]) (q [0x100a7e80,0x1bfa0006de85087,0xfa0214be800657a2,0x214fe84853fa290a,0x6e80892fa1024fe8,0xd3fa020fbe8103,0xffa1a0ffe8483ffa]) Z Z Z Z Z Z) (N (q [0x63fe9f,0xc03ea2302fe4a80b,0xf90202fc4080af90,0x202bc40017f90505,0xbe40016f92c02fe4,0x100bf91002fe4680,0xbf94302fe4880bf9]) (q [0x3a7e80,0x844fa001c7e8015b,0xfa04117e80878fa0,0x25fe8009ffa0209,0x3e84a0dfa00837e8,0x1025fa04095e8482,0x17a121e5e80828fa]) Z Z Z Z Z Z) (N (q [0x1a7e41,0x13ffa224ffe8253f,0xf20212be800eafa0,0x412fe8404bfa0019,0xfe8a44bfa0912fe8,0xe5fa0112fa8009,0x9f9043ffe8a4fffa]) (q [0x4437e80,0x809fa02023e8100d,0xfa00037e8102ffa0,0xbfe91009fa006a,0xfea2c09fa02083e8,0x43fa020d3e8103,0x57a1a085e80886fa]) Z Z Z Z Z Z) (N (q [0x1fa40,0x8a6fa0429fe848a7,0xfa0929fe800ecfa2,0xc137e8104dfa1013,0x7e8684dfa00677e8,0x504dfa49137e800e,0x7fa01137e8044dea]) (q [0x6efe80,0x159f923013e8a804,0xfa02233e93c04fa0,0x226be93804fa0225,0x3e800b0fa02163e8,0x6bfa00147e8005,0x1f223025ea3009fa]) Z Z Z Z Z Z) (N (q [0x400fa84,0x3ea1a00fa80537,0xea0a00fa80479ea1,0x200fa85003ea2900,0xfa80533ea0700fa8,0x50bea0900fa8046,0xdea1b00fa80407e9]) (L 0x23153e80197fa) Z Z Z Z Z Z) (q [0x4900fa87,0xc03ea0700fe8000f,0xfa0142fe82403fa1,0xb00fe80407f90001,0xfe48c03ea2a00fa9,0xdc03ea01437a8080,0x3ea0200ba8b003ea]) (q [0x2a00fea3,0x3ea0200fe80802,0xfa2c00fe81003fa1,0xfe86803fa4300,0xfa88803ea0a00fe8,0x15fa011e7e8480,0x3fa1400fe8a403fa]) (q [0x1bfe80,0x1a9fa00277e80813,0xf20204be80812f20,0x404fe88813fa1204,0xfc82463fa0018fe8,0x24f1fa1f04fe8242,0x3f90008fe48c03fa]))
def p11u2d3:=d5 E 10 618 35 (N (N (q [0xe00817d2000,0xe00fa408a6057880,0x14c16f90429817f2,0x42502bc4004a0b7,0xc820940bf9001981,0x7f2007202fe4044a,0x5f4811480af1002,0x902df2085202fe40,0xfc05fca90040be9]) (q [0x4082df2010,0x205be400040b7880,0x1600af90216015e2,0x2c05be4006a05f,0xc800a00bf1020201,0x7e2040402be40808,0x5788001017f9040,0x282df2000405be41,0xc05fc800180bf9]) (q [0x100080fd2340,0x101fa4013603f485,0x407e9000500fd2,0x23c01fa4480203f,0x48080c5de9140080,0xfd2520101fa40132,0x3f48380407e9000,0x380fd2028501fa42,0x40203f48080c5be9]) (q [0x900ff2000,0x3177e4002803fc80,0xa407f9002480fd2,0x1f01fa4010a03f,0xc8002407f900018b,0x7f2000101fa40006,0x8fc8000011f9231,0x5005d4467700ba8a,0x8ee01750037403ea]) (q [0xf85fd4041,0xa0fbe80000b5fd00,0x86efa00020dff4,0x121bfe800006bf,0xc80001eff9020492,0x9e4040404bc80012,0x6fd000242ffa021,0x1025e400091c7e80,0x812317900024b5f9]) Z Z Z) (N (q [0x1000817d2340,0x102fa4053605f485,0x40be9011e017d2,0x240102fa4040a6df,0x4ad8040be9140081,0x7d2520102fa40532,0x5f4838040be9090,0x817d20205367a40,0x5e01f4808d80be9]) (q [0x263f2000,0x55fe48c04057895,0x80af1000002df2,0x44602bc53c04057,0x8811340af14e0101,0x5e2044a02bc40046,0xb7c800a816f9000,0xf7f2000202bc40,0xfa0b7c800f416f9]) (q [0xa37d2041,0xb00b88103601f505,0x6c03ea120d807c4,0x3e00fa81c3601f,0x50486c03e200008e,0xfd2460101fa4a802,0x3f4801dc07e9020,0x80fd2040101ba4b,0x203f48200407e9]) (q [0x380ff2120,0x101fe4003603fc80,0x411f9001180ff2,0x2a01fe4011803f,0x48000807f9000100,0xdf2002c01fe40008,0x3fc8004007f9000,0xd00ff2004301fa40,0x4403f4800f007f9]) (q [0x681af4000,0xd37de80828437d00,0x34877a00002cbf4,0x2191e80844297,0xd000016ffa00004c,0x7f404290a2e80820,0x497d0000199fa000,0x11a5f4000064fe80,0x8081f7d0007c0dfa]) Z Z Z) (N (q [0x3817f2120,0x102fe4040a6cfc80,0xbc03f90007007f2,0x77e48c0205f,0x4950040be9020081,0x7c2040102ba40802,0x5708000417e9010,0x282dd2000105ba4b,0x205f4820040be9]) (q [0x400897d4003,0x300fa8240225f500,0x1c803ea001280fd2,0x2263e400084cf,0xc8004099f9001493,0x3f20009267e40002,0x4cf480018fffa000,0x231ff4000068fe41,0xfe01f5001fc07e9]) (q [0x204805c4080,0x900fa8281201f509,0x2403e2091880794,0x3100f2824029af,0x50382403ea090084,0x7d2000108fa40802,0x36750024802ea040,0x8dbd4006700fa82,0x40236f50018c03ea]) (q [0x2204807d4240,0x900fc8246201ed00,0xc403da093c007d4,0x3e0900fa8240211f,0xc8000423f9020d80,0x5e4081b00fe8007c,0x1fd0486c03f2000,0x8eff2040101be41,0x203fc8002807f9]) (q [0x22b7f4000,0x225be8000070fd00,0x151f900093b7f2,0x76fe4002406f,0xd020480d7a000901,0xaf4001210de80820,0x147d0008429ba000,0x1035f40000037e80,0x1a10bd000081a7a]) Z Z Z) (N (q [0x82df2580,0x102fe4100205fc88,0x40bf91a00817f2,0x860102fa4880205f,0x4850040bf9000501,0x7f2240102fe4040a,0x6dfc8a0040bf9290,0x817f2920102fa47,0xc0205f4838040bf9]) (q [0x8d3d2009,0xf1c7680808257d00,0x1d408fa0003097f4,0x2112fe80004337,0xd0000259fa00020c,0xef4003212de80812,0x25790009423f9000,0x11c9f400005dfe40,0x8022575001d402ea]) (q [0x745007d4080,0x700fa8100e01d503,0x84003ea0a03807d4,0xe011e7a8480e01f,0x500005f3ea3e0380,0x7d40e1400ea81c02,0x19f48000433e90a0,0xa17d4004e00fa80,0x81201f10102402ea]) (q [0x34807d4041,0xf00ba8103e01f509,0x7c03ea0000b53d4,0x40700be8100e01d,0xd0000433f9000101,0xdf4000403ee8000e,0x1f50000033f9020,0x4807e4040900be80,0x81201790202403fa]) (q [0x235fd4008,0xb037e80004217d00,0xbbf90202068f4,0x41a081e80004747,0xd0000163fa00010e,0x1f40000357e40000,0xdcfd0000189f9020,0x2089f40022037e80,0x4417f50001071fa]) Z Z Z) (N (q [0x1b817f2040,0x902bc400120b7c81,0x14d8f100059b1f2,0x5a3e400042f7,0x8800105ff9001784,0x3f2001a17fe48c02,0x5fc950040bf9020,0x817e2040102be40,0x80205788081416f9]) (q [0x3b005d4080,0x1137a8680226e500,0x33803ea140089b94,0xe01137a800e601f,0x50089807e9001300,0xfd2002c1a7e40008,0x34fc8004069f9000,0xd0d3f200141a7e40,0x9234fc8000469f9]) (q [0x1208006d4240,0x11e5a80828017508,0x5003ca0006807d4,0xd00da8282801f,0x5010a402ea001900,0x6d404014cba800d0,0x1f5001a0036a230,0x3807d4011700fa80,0x80e01f50101c02ea]) (q [0x411007d4040,0xa00be8101401bd00,0x814fa000202af4,0xa00fa8009601f,0xd0104802fa040900,0x6f4041400be84028,0x1ed0003403fa000,0x6806f4042900be80,0x6401bd0112402ea]) (q [0x5001bf4004,0x5037e8000c0cfc80,0x19f9020205df4,0x60bfe80004177,0xd0111008fa000209,0xff4000413f680008,0x6efd001100dfa002,0x205fd400007b7e40,0x880fd0001101da]) Z Z Z) (N (q [0x100a017f2000,0xd02fe4001a05bc8a,0x10c0bf90214815e2,0x2905be4006405b,0xc910a40bf9022481,0x5e2004905be44092,0x5fc801a40bf9020,0xf815e2001f05be41,0x3e05fc8d07c0bf9]) (q [0x29847f2005,0x8133e8000130fd00,0x1d808fa000309bf4,0x6137680008ceb,0xd000344dfa000689,0xaf40069137e80008,0x73dd001cc29ba000,0x33ff22801137680,0xe601fd0009807f9]) (q [0x2a80754011,0x800fa8a81401f501,0x2803ea0205005d4,0x14a100fa80002faf,0x50202803ea040500,0x6d4141000da80802,0x3c750012c03ea002,0x7807d4041200ba81,0x2401f502048036a]) (q [0x8c02007d4040,0x400fe80808017d02,0x1803da0003007f4,0x600f68102e01f,0x52201003ea000206,0x3f4041000be80042,0x1fd0106802fa022,0x1805d4007400fa80,0x8440175000055bea]) (q [0x17bf2003,0xa143c800512bf900,0xa0bdf1000232ff4,0x4567e40004b87,0xd0101094fa020201,0x9f40004067e40046,0x6bd002300dfa000,0x321bf40002037e80,0x4067d0001831fa]) Z Z Z) (N (q [0x1c017f2082,0x202fe40878057880,0xf016f90025817f2,0x41202bc400240b7,0xc890f00b7102029b,0x5e2000b36be400f2,0x5fc8116c0af1002,0xd82df2006002fe40,0x82805788005016f9]) (q [0x1e00fd2001,0x201fa400062ef480,0x19807e9000a00fd2,0x2901fa4010a03f,0x48002407e900018b,0x7d2006201fa40006,0x1ef48000c11e9006,0xb00fd2040429be80,0xb3fd01024a6f2]) (q [0x400a1bd4040,0x400fa80808017502,0x1803ca0003007d4,0x600f28100218f,0x52b81003ea0000b5,0x7d5160400fa80820,0x1750008403ea020,0xd005d4341000d280,0x8029b750015403ea]) (q [0x48847f2462,0xa00be88c04017d15,0x802fa0223005f4,0x9e0200be8089a017,0xd2700802fa022500,0x5d4005800be80858,0x17d000d403da000,0x193f4002800fe80,0x5001f911810037a]) (q [0xe2f,0xc800088efa000110,0x1f40002201e80004,0x653d00008b8fa000,0x12d9f400021abe80,0x3a7d0000850f2]) Z Z Z) (N (q [0x40b817f2001,0x702fe5100805fc81,0x400af1000802df2,0x2102fe4000088f,0xc810680af1000d02,0xdf2081a02de46820,0x5bc8110c0af1002,0x182df2007402fe40,0x84405788008816f9]) (q [0x10187b92003,0x601fa46c0203f480,0x6c07e90101823d2,0x1047a4004603f,0x4800a807e9004300,0xfd2000201fa40004,0x3748037c07e9001,0x600fd2000401fa40,0x2003f48006807e9]) (q [0xab3d2460,0x200ba8a804017501,0x11802ea4f01005d4,0x44d00ba93804017,0x501004a2ea002c00,0x5d4042c00ba8006a,0x1e50019003ea001,0x4007d4002800f888,0xc0801b53b81003ea]) (q [0x20c7f4000,0x2d7e40812787900,0x257df9020f825e4,0x91bfe80812117,0x8800c423f9003c04,0x7f2000208fc40004,0x117c8000822f1000,0x2047f2002208fe40,0x3e11fc801c423f9]) Z Z Z Z))
def p11u2d4:=d5 E 9 1173 43 (N (N (N (q [0x419816f20,0x47202bc40000e4,0xb7c82008940ae10,0x80112817d2006601,0x2fa401c80205f48,0x2021480af1000429,0x2df2000c5202fe4,0x8fc057880001f,0x816f900043f017f2,0x8a40102b8401480,0x20b7484290040be9]) (q [0x97bf20,0x742800bc800a002,0x5ef8820212802ea0,0x40403005b4000801,0x676400080c017d0,0x419f9000203,0x7b400040600b68,0x4e06ed002281,0x803da000600833b2,0x10676410102,0xe0175000305c03ca]) Z Z Z Z Z Z) (N (q [0x2a0082dd20,0x3d00fa4000802,0x570803e80416e90,0x3d0082dd2010201,0x5b240008020b708,0x2c0040ae9042c00,0x815c200580105ba4,0xd40205e4803200,0x40be9002800817c2,0x8080102f8410100,0x2057482020040ae1]) (q [0x1d179e20,0x28723c4000808,0x5c3d000101018f90,0x6581bb4000006,0x567e400080c4a7d0,0x101830fa000003,0x93f20004a0033e8,0x88a0679000001,0x9fdea00000325bf2,0x406063e400003,0xcfc800028019f9]) Z Z Z Z Z Z) (q [0x682df20,0x602fe4003420,0x5bc80010340a710,0x682cf2001a06,0x2de40034de05bc8,0x20a10c0af1001421,0x82df2001a4302de4,0x16405fc80010c,0x80a7100001902cf2,0x8442902bc400885,0x20b7c80002dc0bf9]) (q [0x621300fd20,0x4c03047840000b0,0x347c800001869f90,0x30d3b200000d,0x1a7e400001a34bc8,0x1a469f9001400,0x8d3b20008011a7a4,0x680234e4800a00,0x469c90007008d3d2,0x9f3576400080,0xc257d00001d40cfa]) (q [0x22680dd20,0x9c0201ba4000806,0x4274800016006e90,0x21600dd2000035,0x1f2400005003f48,0xa007e1002302,0xed200088601fa4,0x80803f4800101,0x6e900df0200fd2,0x80601f2400000,0xc03f4800001807c9]) (q [0x2a80fd20,0x5501ea4102802,0x374840500407690,0x8c00fd200540a,0x1fa400081403f48,0x102806e9000a50,0x80fd20000fa01fa4,0x101403f4800202,0x80769000a0800ed2,0x960101fa410480,0x20374800000581e9]) (q [0x40403805d40,0xe0600f2918100e,0x195020201c03aa0,0x4040380554100e06,0xe28001c0c01d50,0x3818038a000403,0x86354080e1000ba8,0x840e01d5020501,0xc02ea080a0380654,0xe4b00ea820480,0xe0195000000647e9]) (q [0x2580ff20,0x41201be4001024,0x3bc800100c5cf90,0x4018baf2000414,0x1be400402803ec8,0x3407f9000006,0x80ef200042901be4,0x6403bc800112,0x406e900003480fd2,0x41f01ba400103,0xe03f4800907c07e9])) (N (N (q [0xa07007d20,0x240e00fa400501c,0x1f4801483803e90,0xe80007d200007b,0xfa4001c1c01f48,0x483803e9040429,0x815e200085305be4,0x16605fc820209,0x40af100041282df2,0xc2502fe400086,0x6057880000cc16f9]) (q [0x20f845e20,0x3708fe40008e2,0x1178800124422f10,0x7e047f2000071,0x48fe400088e017d0,0x1100027a000232,0x804f400045c00ba8,0x96c017500010d,0x402da000001191f4,0x5d7e400007,0x4017d00010a002f2]) Z Z Z Z Z Z) (N (q [0x1039e20,0x2c077e4000008,0xefc80000401df90,0xa03bf2000001,0x4c7a4000002abf4a,0x3010040ae1540200,0x815c200000105ba4,0x1118020570cf0100,0x40ae1044d00815c3,0x38040102b841004a,0x20570801180416e9]) (q [0x8c2fa000001329f4,0x440651e800000,0x45e7880000a23df1]) Z Z Z Z Z Z) (q [0x41102df20,0x440602fe400882e,0x5f480020e00bf90,0x225815e200004b,0x5be40000e005fc8,0x11e40af100003c,0x82df200046002bc4,0xc00b7c800000,0x210f904100a015e2,0x201405be400011,0x14fc80010340af1]) (q [0x3980ff20,0xec0400ba8001802,0x26e500068044dca0,0xd0089a941c2801,0x1362800044c19f48,0x59fe9280113,0xf92000e2601fa4,0x1cc0203f4800089,0x811e100003b00dd2,0x82601fa400019,0xc03f480001cc07e9]) (q [0x1200823c20,0x7e01047a4005002,0x8f4801480411e90,0x700823d2001201,0x47a400240208f08,0x1000411e9000001,0xa5fd200462a01ba4,0x1ba03f4800000,0xc85e900230100dd2,0x540201ba400088,0xc0374802780806e9]) (q [0x280080fd20,0x500101f85181002,0x3b4803b81007e90,0x4040080fd2080801,0x1ba420180203e48,0x300407e9000600,0x80f9200081801fa4,0x15c0803f4820800,0x406e900210080fd2,0x8340101ba4d0400,0x203a4800126c06e9]) (q [0x4100a005940,0x40d00ba800000c,0x1e50006840034a0,0x206804d4001a06,0xd2800340218b50,0x2b034036a040a0a,0x5d4001a0a00da8,0x864013500011a,0x2ea000234004d4,0x88c0700ba8101c9,0xa01550203a2802ea]) (q [0x8c0200fd20,0x40401fe4000808,0x37c800201807d90,0x300ff2000006,0x1f6400102e03f48,0x2201007e9000208,0xdf200002101fe4,0x834037c800110,0xc06e900003a00fd2,0x42201ba400015,0xa03f4800208807e9])) (N (N (q [0xe0082dd21,0x1c0102fa4003802,0x6df48007004d9e90,0x2307007d200540e,0xfa400396001748,0x2c002e9000207,0x7c200040e00ba4,0x81c0170801603,0x803e9000407007d2,0x200e00fa400681,0xc01f4800727403e9]) (q [0x2048e1e40,0x9357e4000812,0x5a78800001863da0,0x216bf2000409,0x5f3c400081237790,0x24d7f9000218,0x845e200047808bc4,0x8941178800101,0x22f1000003047f2,0x1708fe400084,0x4117880000e023f9]) Z Z Z Z Z Z) (q [0x1f0082dd21,0x3e0102fa4101c02,0x57884038040bb90,0x203815e2000007,0x5be400100e05dc8,0x38040be9040900,0x815e200120105be4,0x10040a6c78800082,0xcd8f9000217805e2,0x82f00fe400081,0xc0178800203803f9]) (q [0x437017e20,0x880602fe401102e,0x5f480010840af10,0x1082df2000002,0x443c410103405388,0x20681679041a08,0x14e2003410059e4,0x8e8057880001d,0x16f9000058817f2,0x43802bc400007,0xb7c82020880af1]) (q [0x316823d20,0x4003047a4000040,0x3f4800007811e90,0x46b00fd2000002,0x59be80008a611788,0x239f900003b,0x19f4000026067e4,0x10006ed000309,0x819d9000d0309ab4,0xd39ce800340,0x226ad00000059ff9]) (q [0x120101823c20,0x22d047a4008002,0x3f4800087811c90,0x2300823d2005401,0x47a400080208f08,0x100410e9000200,0x821c2008201043a4,0xb00208f4800200,0x411e9001000823d2,0x3401047a400280,0x208f4800900411e9]) (q [0x462a0080dd20,0x467701ba400a8ee,0x374800000485e94,0x6020080dd2a80401,0x1ba41118020374c,0xf0100406e9044d00,0x80dd338040101ba4,0x8a20374800100,0x484e900580080dd2,0x8580101ba400d40,0x203e4800019007e9]) (q [0xc8bd20,0x8080a00ba800280c,0x1e50202028036a0,0x40405004d4101406,0xd2800280c01b50,0x2028316a040a08,0x4d400142100da8,0x896017500001c,0x3ca000000aa3d2,0x240600f2820480,0xc01a50009018034a]) (q [0x400823f20,0x1201047c4008c54,0x37c801180806f90,0x2a0100df2000446,0x1be4013c04037c8,0x113406f9004e01,0xdf200044a01ba4,0xb0037c80010b,0x6f900001a80fb2,0x2801fe400005,0x3f880118100779])) (N (N (q [0x40900815c20,0x120105ba410040a,0x6c70800082cd8e90,0xd800817d20000b4,0xba400085e01708,0x20bc03e9000a17,0x807d2000e2f00fa4,0x10046c057084008d,0x80be9006700817d2,0xc60102fa400001,0xc01f482070040ae1]) (q [0x39bf20,0x264be8000000,0xecfc800107c0cfa0,0xf833f200041f,0xbba8000004b57d0,0x10106efa000003,0xdfb40000370bfa8,0x46b7c800001,0xd7f90000091aff2,0x409033c800001,0x20cfc80010242ef2]) Z Z Z Z Z Z) (q [0x41200815e20,0x240105be410040a,0x6d78800082cdaf90,0x7900817b2082801,0x2bc40050020b7c9,0xa0040bd9000d00,0x817f2001a0102de4,0x10a4020578801480,0x416f9003200816f2,0x8920102b8401a40,0x205f4820f8040ae1]) (q [0x203015f20,0x40602bc400000c,0xbfc800301416f90,0x302df2000c18,0x2fe402800c05fc8,0x2780df904040b,0x815e200081705be4,0x182e05fc800105,0xc0af1044402015e2,0x880405be400104,0xe05fc800209c0bd9]) (q [0x201821c20,0x8203043a4000082,0x374801600c11e90,0x401823d2002003,0x47a400680608f48,0x900c11e9001201,0x823c200062e047a4,0xfc0608f480000f,0xc07e9001401823d2,0x5203047a400240,0x608f4800480c11e1]) (q [0x70d80fd22,0x4360101f84000002,0x8f4800106c06e10,0x40d80fd200241b,0x1f8400007c03f48,0x486c07e1001b01,0x87b92000003047a4,0x1004060870802080,0x406e9080101823d2,0x1403047a400045,0xc08f4800380c11e9]) (q [0x60d807940,0x8141b00b88202836,0x1b500010f802e20,0xa0bd2080e1b,0xb88201c3601d50,0xd80433e9000200,0x8edc20008011dfa4,0x28023bf4800900,0x477e10007008efd2,0x12011df8400011,0x201f480000052fe9]) (q [0x5703007940,0x17b7a4001100,0x1e500000115fea0,0x8b0300794000421,0xba80000025df48,0x20d040024a00022a,0x805d40000015cfa4,0x8aa0155002a80,0x573a9040a23004d4,0x8144d00ba810294,0x20175000044403ea]) (q [0x4008eff20,0x12011dfc4000112,0x1fc820200406f90,0x60080fb200040a,0x1be400101403bc8,0x101c06f9000403,0x80f7208120101bc4,0x21dfc800106,0xc06f100040d80ff2,0x3e01fe400243,0x603f8800100410f1])) (N (N (q [0x3200816d20,0x8029902b8401a002,0x5f480340040b690,0x40700817c2080e01,0x2ba4101c0205708,0x70081416e9000700,0x82dd21d140102fa4,0x201c0205f4840380,0x40ba90e1000817d2,0x280e0102fa401ec0,0xe01f4870a0040ba9]) (q [0x1203032f20,0x12065e4000024,0x5dbc800108428ba0,0x1019f4000000,0x67e400081a103d0,0x10340c7a000006,0x832f200040d379e8,0x81a433d000000,0x964fa0000012ddf4,0x70fe400000,0x119fc800000998fa]) Z Z Z Z Z Z) (q [0x41000815e20,0x200105be4008402,0x5fc820d0040af10,0x1a0082df2088601,0x2b8401d00205f48,0x2110040ae1002200,0x82dd210440102fa4,0x1028020578840500,0x40b79000205015e2,0xa05be400101,0x405bc80050040be9]) (q [0x1a82df20,0x3a02bc4000050,0xb78800001016f90,0x25c015e208084a,0x2bc40000083ddc8,0x10100af100043e,0x82cf200083d05ae4,0x11020b7c800240,0x816f900020202de2,0x8080602bc400100,0xc0b7c80010180bf1]) (q [0x43100fd20,0xc41001fa4018878,0x3f4800041007e90,0x4700fd2001262,0x1fa40008061e748,0x200c3de9000066,0x80fd20052030f724,0x24061ef4800043,0x407e9002301823d2,0x5403047a400080,0x608f0800100c10e9]) (q [0x380fd20,0x28701fa4100406,0x1e64840080c3dc90,0x70187b92240203,0xf72400086c03748,0x24806e900041b,0xfd200006701fa4,0x246c03f4800018,0xc07e9041b0080dc2,0x10360101fa400283,0x603f4801f00407e9]) (q [0x2b00847d20,0x2b00fa4101002,0x3675004901002ea0,0x6008db94000467,0xba80010ce01b50,0x2048046ce200011b,0x47d200046300ba8,0x10c601d5000000,0x5cbe9000200a35d2,0x80146fa400240,0x28df4820206c02e2]) (q [0x400833920,0x40600ba8000002,0xcf4803b81803ca0,0x20300794000406,0xb28009c0c01e50,0x2281803ca000600,0x8339200000106724,0x1010021875000300,0x431ca000400893d2,0x8ae0400ba800104,0xe01e5000200521ea]) (q [0x7800847d20,0x40108fc4000802,0x117c800100422f10,0x400847f2004401,0x8fa4007c0211f48,0x3880423d9009100,0x847d200002b00fe4,0x2bfc820206,0xc02f200060d807b4,0x43e00bc800000,0x282fc800100476f1])) (N (N (q [0x24011e016c20,0x8020536b84000416,0x6d74803c8040bc90,0xd900817d208b601,0x2b84016c020b748,0x300040bc9041400,0x815c200280105ba4,0x80500205e4800680,0x40be9000d00816d2,0x28280102fa410a40,0x20570801480416e9]) (q [0x11a9f20,0x71fe4000844,0x67d000008819f90,0x21105dd4000404,0x1c3e800000c38ed0,0xe02fea000002,0x1abf200001756fa8,0x8c4fc800000,0x8e0fa0000002f3f2,0x2543e400002,0x40cfc80020481979]) Z Z Z Z Z Z) (q [0x42c00815e20,0x580105be400d402,0x5ec80001900bf90,0x2800817e2080801,0x2fc4101002057c8,0x2020040af1080102,0x82df200080105be4,0x20180205ec800300,0x40bf9000600817b2,0x102e0102fa620100,0x205f480020600bf9]) (q [0x43f80fd20,0x44702bc4000004,0x987880011000af10,0x220014e2000465,0x29c4000004ab788,0x11700af100025b,0x15e200007d1ebe4,0x2540b7c80000f,0x502f90000010f5e2,0x7a3e400000,0xdb7c80010d40af1]) (q [0x1900ed20,0x378fa400009c,0x3f4800102407e10,0x20480dd2000409,0x1b8400101203f48,0x902407e1006604,0x80fd20012030efa4,0x61df4800100,0xc5ae90004018b752,0x62e16fa400010,0xe03f4800118806e9]) (q [0x4090080fc20,0x8120101ba4102402,0x370840480407e90,0xa0480fd2481201,0x1f8448c40203e48,0x1880407c900094d,0xfd20012010efa4,0x4061df4800000,0x43be900070480fd2,0x8020316ba420040,0x62dd4800500c5be9]) (q [0x900bcfd20,0x80e0900b88201c12,0x1d500038c403ca0,0x900867d2081201,0x8b8400c40211e48,0xa6823e9000915,0x807d200040108f84,0x8021174800100,0x422e1000400847d2,0x140108fa4001c0,0x211f4803880423c9]) (q [0x232804d40,0x4a400ba8000944,0x175000100584e90,0x21a80594000464,0xba8000002baf48,0xe802ea000214,0x5c40000012f7a4,0xe8500171001400,0x4bde1000400ab3d2,0x4b800ba810100,0x25175020201802ca]) (q [0x203805d40,0x80700ea8000004,0x197c800000433e90,0x40925005c4080809,0xbc800240c01ed0,0x21102402e2040918,0x805a40012012d764,0x25aec82049e,0x2e2000900afbd2,0x83e0900b8810240,0x21178801880423d9])) (N (N (q [0x5500817d20,0xaa0102ea4102802,0x5f082050040ae90,0x40a00815c2280205,0x5ba40028020b748,0xa508040be9080a00,0x817d210140102da4,0x50400205b482008f,0xae100011e02dd2,0x960102fa410480,0x20570800900416e9]) (q [0x230ff20,0x444033e800000c,0x6efd000011019f90,0x22205dd4000027,0xbfa800004e17e50,0x5cddea000002,0x2a7f200088057f28,0x1100a9ec800001,0x9afea000045833f2,0x22ebe400000,0x4b17d0000001dff9]) Z Z Z Z Z Z) (q [0x2020bde20,0x2f037e400005e,0x17fc80010bc20f10,0x20d0bde2000001,0x4c7e4000002abfca,0x3010040af1540200,0x815e2088c0102bc6,0x7808020578822680,0x40af19c0200815e2,0x8940102b8400080,0x20578802c0040af9]) (q [0x21280dd20,0x7501ba400104a,0x3f480000cc07e90,0x91280fd2000072,0x1fa40008084c7c8,0x1899f9000010,0x933f2000032265e4,0x8024c74800200,0x499e9000900933d2,0x7f067e400000,0xcc7ed0000011a3f9]) (q [0x120800ed20,0x403173a4001006,0x2eb4800043807e90,0x9300fd2000466,0x1ba400019003f48,0x32007c9000047,0x80fd200086601fa4,0x8280374800805,0x7c900000680fd2,0xd01da401982,0x803f480010a406e9]) (q [0xa0380fd20,0x460701fa400022e,0x3f4800101c07e90,0x20380dd2000e8a,0x1fa400100e03f48,0x201c07a9000708,0xfd2000e3c01fa4,0x480e03f4800380,0xc5de900007c80fd2,0x7c0701fa4001c2,0x803d4800521407e9]) (q [0xa00867d20,0x23c0cfa4004802,0x19f4808980433e90,0x10c967d2000001,0x2cfa410240251710,0x20202402e2000903,0x79408140900b88,0x20281201b502048c,0x402c200090096b92,0x83100f2800000,0x25ae4820480534e2]) (q [0x90080fd20,0x403043c4000082,0x37c800200c11f90,0x901823e2000020,0x1fe400000408788,0xb011f9000002,0x23f2000010047e4,0x2808fc800002,0x411f1000000b8bd2,0x44700ba800088,0x1750001100026a]) (q [0x4100a005b40,0x40d00be800000c,0x1ed0001034027a0,0xd03006b4001a6f,0xda800001a18bd0,0x10c8027a000234,0x805d408081f00ba8,0x2f7f4820201,0xc02ba000200865f2,0x40403ae800000,0xe06dd000001c0d9a])) (N (N (q [0x40082fd21,0x20505ba4001002,0xb7484030040bc90,0x600817d2000c01,0x2f2420043005f4d,0x7020040be9041000,0x815c200200105ba4,0x840205f4800022,0x3e9041a00815c2,0x340105ba4d0400,0x205a48200a6c0ae1]) (q [0x22833f20,0x62ffe4000046,0xcbc800023019f90,0x43033f2000002,0x67e40000040c7c8,0x31d3f900004e,0x33f200000c2ffe4,0x80c177d000005,0xc19f900020209df4,0x42a7e400080,0x8276d000209ca9d9]) Z Z Z Z Z Z) (q [0x41024815e20,0x204905be4000198,0x5fc80011a40af10,0x64817f208081f,0x2bc400103e0b7c8,0xf8180bf9001f0b,0x817d208341f02bc4,0x683e0b7c80002d,0x40bf900021b815e2,0x3705be400106,0xe05fc800001168f9]) (q [0x12833f20,0x252efe4000001,0x1dfc8001010667a0,0x1981af4000425,0x8bc4000004bb7c8,0x2020044aea007502,0x5d4000c0112f28,0x866017500020c,0xc036a040900895c4,0x22508fa40008e,0x40175000000577e9]) (q [0x6a80fd20,0x1160401fa4001006,0x84f4805281007e90,0x20800dd2000021,0x1fa400083403748,0xde5e9001a08,0xe9200043c01ba4,0x9603f4800013,0xc07e900020900dd2,0x3607a400102,0x403f480020480769]) (q [0x8120080ed20,0x80203173a4200406,0x2eb4800002807e90,0x4140080dd2402801,0x1f2400340203f48,0x68040769000a0a,0xfd208520101ba4,0xc80203b4800126,0x406e900003400fd2,0x6801da4101c0,0x20374840380407a9]) (q [0x43e03805c41,0x7c0700ea8001c02,0x82f4820385002aa0,0xd0380754001a07,0xca8101c0219748,0x4500433e9080700,0x86752007c010cfa4,0x1c0259f4801180,0x433e9000200867d2,0x4010cba400100,0x219f4800800433e9]) (q [0x6a00fd20,0x40901fc4000812,0x37c800102406f10,0x40480ff2004409,0x1fa400481203f88,0x49e007e9000001,0x877f20000000efe4,0x7c1203f4800100,0xc5af90004018b772,0x8701fe400080,0x20374800200407e9]) (q [0x44402005d40,0x801377a8000808,0x187d000001049f90,0x210805f4000001,0x2efe40008e801750,0x37003ea000000,0xb13d208082200ba8,0x101014013d000101,0x147a00000501af4,0x40a00ba800101,0x401b5000000551f9])))
def p11u2d5:=d5 E 8 1145 48 (N (N (N (q [0x2cc16f90020,0x30940af1002020cc,0xa71000020cc1679,0x198180b794040,0x8940ae100219804,0xae1004198040b69,0x2390040ae10020,0x31480af100003148,0x16f9002021f80af1,0x21f816f90000,0x31f80bd940429004,0xae10042900416e9]) (q [0x101c0c9a0000,0x381819990000001c,0x19990020201c02aa,0x100432e90020,0x481802d200004804,0x19d900204804b4d1,0x2048057ce10021,0x880422d10023c004,0x22e10022500422e1,0x20200422f10000,0x300423d900211004,0x22e10020f80422e1]) Z Z Z Z Z Z) (q [0x404050040a6180a0,0x814166900405004,0x166980a030040b49,0xa030040b690040,0x50600b6940a08004,0xa6100a080041669,0xa108040b690022,0x58040ae100025804,0x16e9000380040bc9,0x23c8040ac10003,0xc80416c90026c804,0xae10006c80416e9]) (q [0x2328040a710022,0xe0040ae10025b004,0xae10000036c02f9,0x21a8040ad10001,0xa80416d900001190,0xaf10000019016f9,0x1d0040af14042,0x50040ae100202004,0xaf1404030040ad1,0x2030040af10020,0x30040bd100203004,0xad9002030040ad1]) (q [0x108007e10000,0x108006e900001080,0x6e10001042c07e9,0x208007e90001,0x4007e900009080,0x7e10001000c5de9,0xc3be90001,0xc5ba900001078,0x10e10000207811e9,0x487811e10000,0x335807c9000001d8,0x18f9000000195fca]) (q [0x300d7bc90000,0x220007c900045818,0x7c90020200d08e9,0x300d09c90025,0x281006e900002314,0x7e90005281807c9,0x108406e90000,0x100de4e90020d040,0x6490000112c06e9,0x100d80e90000,0x901807c900409018,0x749000090180749]) (q [0x4040080c5aa90020,0x500c5ae90040500c,0x5b290000101c06e9,0x201c07a90020,0xa1c06e14040080c,0x3cc90020380c3cc9,0x40380c3d894090,0x80c3cc100000874,0x3dc9002020d806e9,0x4901006e90000,0x30d807c90000119c,0x6e90000219c0769]) (q [0x4040386c02a20020,0xd80432e100202004,0x76e10000300477c9,0x20500476e10040,0x5004776900203804,0x76e10040380477a9,0x122402e10000,0x522403e900003a24,0x3a9000150052ee9,0x1180484e90001,0x500484e900223804,0x6e900001005a4e9]) (q [0x22b81802ca0000,0x300521ca0002b804,0x19c90000200553c9,0x11a7e90004,0x580419c900001004,0xbae90000100572e9,0x22a80572a90022,0x3828026a00000006,0x37e90020501802ca,0x500419c94040,0x5018024a00405004,0x194900205018026a])) (N (N (q [0x40503803690020,0x903802e10020a038,0x2e10100a03803c9,0x683803e90000,0x6838036900214838,0x2e1000190380369,0x20740002e10008,0xa03803e9000011ec,0x2e1000021ec03e9,0x20383802e10040,0x383803a900204838,0x2e1000012cc0af1]) (q [0x200587e90000,0x101048f900001004,0xbaf900000005c7e9,0x10280c7a0000,0x28197900202028,0x26a0000101802da,0x419d90020,0x6818025a00006804,0x1959002069bc026a,0x1034307a0000,0x3449790000101c,0xcba0000001c19b9]) Z Z Z Z Z Z) (q [0x57030040bc90021,0x8040ae100010804,0x16e90000122002e1,0x41a080040a4101a0,0x800416490022a804,0xae10022a8040aa1,0x40a230040a6140a2,0x68040ae100205004,0xae140a508040ae1,0x404050040ae100a0,0x30040bc940405004,0xb61404050040a69]) (q [0x13240af10020,0xf8180af10000f818,0x16f90020f85c0ae1,0x12d40af10000,0x2d416f9002020dc,0xaf1000020dc16f9,0x30dc0bd90001,0xb85c0be9000002d0,0xcf9000010bc0cf1,0x10bc2ef10022,0x38040af100001005,0x30f1002200040a71]) (q [0x36807e90021,0x480c10e10001900c,0x11690020480c10e1,0x410480c10e10002,0x82406e10040480c,0x11e10001f82407e1,0x2018b410e10040,0x18b411a9000170b4,0x11e90004380c11e1,0x21000c10e10002,0x88006e90001f880,0x7e90000480c11e1]) (q [0x14bc06e90000,0x10d406c9000000e8,0x6e9000010a006e1,0xd07e90001,0xd0a006e10001400d,0x7e10000200d2f69,0x12e006e90020,0x200c84e900202018,0x6c90000101806e9,0x101807c90000,0x101806c90006f818,0x7c90002281807c9]) (q [0x40502407694091,0x880406c100204a68,0x6e1002048043ae1,0x188043bc90020,0x80c3ae100001004,0x3be1000010043ae9,0x10043ae10000,0x20043be900009004,0x3be100000875e1c9,0x20382406e10040,0x382407a9000038c4,0x7c90000001c3be9]) (q [0x4901802ca0000,0x8d819c90020219c,0x26a002008d822e1,0x5f1e90020,0x218c02aa00001005,0xcae9000000064ae9,0x2020051ae90000,0x30051bc900000006,0x49e90020306c02c2,0xd80419c94040,0x506c026200001005,0x4e1000000ac03e9]) (q [0x1380419c90002,0x280419c900003004,0xbfc90003b80419c9,0x100419c90000,0x100418c900000831,0xc1c90004e00419c9,0x830bfc90020,0x300430ca00000860,0x19c90020200448e9,0x300449c90020,0x209c02ca00002004,0xa9c900002005ebe9])) (N (N (q [0x22c002e90020,0x203803e100202038,0x2e90020203802e1,0x40303803c90000,0x303803e900003038,0x3c90000203831e9,0x20803802e10001,0x83803e90020d038,0x2e101a080380349,0x20727402e10040,0x727403690003c838,0x3c90020503802e1]) (q [0x202170026a0020,0x200418d900001004,0x18f90000109c0cda,0x18a9d90022,0x281802d200003005,0x2dd90020300418d9,0x9c19d90002,0x280419d900003004,0xbfd90000100419d9,0x100418d90000,0x830bfd90020305c,0x2ca0000b80419c9]) Z Z Z Z Z Z) (q [0x40300416c90020,0x30040ae100003004,0x16e9002030040bc1,0x2030040ac90020,0x30040ac100600814,0x16c90000300416c9,0x27030040bc90004,0xf01803c940400860,0xae1006008600bc9,0x40081449e84570,0x20040ae100413804,0xbc900400a400be1]) (q [0x122028f10000,0x10180af100000018,0x16f9002068400a71,0x684016790020,0x68180a7100006818,0x1679002069bc0a71,0x69bc16790020,0x690c0a710000690c,0x1679000012c80af1,0x2c816f90000,0x12dc0af1000002dc,0x16f9000013300af1]) (q [0x20d00c10e101a0,0x800c11490020900c,0x10e10410900c10e1,0x40900c11610020,0x18b810e1004018b8,0x11690021f80c10e1,0x208fc06e90041,0xf80c1169000010fc,0x6e9000020fc0769,0x20a00c10e10100,0xa00c11c90000680c,0x11e90000680c1169]) (q [0x21000410e10008,0x180411c900004804,0x11e10001500d2ee9,0x1180c84e90001,0x500c84e90000111c,0x6e90000100da4e9,0x110006e90000,0x1100066900001194,0x6690000100d54e9,0x954e90002,0x780c84e90002700c,0x84e90000137806e9]) (q [0x1081c07a90000,0x392c07a90040901c,0x7290020380c5ce9,0x40380c5d290021,0xf01c06e10041f01c,0x7a90020385006a9,0x681c07a90000,0x681c072900004804,0x85e10020494406e1,0x20480484e14040,0x480406e100903004,0x7c90020502406e1]) (q [0x20094422e10020,0x200422e100003004,0x23c90020500422e1,0x40500423690020,0x380422e100403804,0x23a90023880422c1,0x21580422e10000,0x10ac03e1000010ac,0x2e9000010ac02e1,0x20ac03e90000,0x1c57e9000388ac,0x3c9002030046cca]) (q [0x1004bce10000,0x31803e90001d004,0xbce100014005c8e1,0x1431803e10020,0x2290026a00202288,0x2aa0020200584e9,0x20200418c90000,0x100418e900203004,0xa2ca0021381802ca,0x3004a9c90022,0x281802c200003005,0x2dc90020300418c9])) (N (N (q [0x40700416e90060,0x70040bc900207004,0xdae100207004d8e1,0x103802e10230,0x103802e102a01038,0x2e10022303802e1,0x4f0103802e10022,0x683802e104e01038,0x2e10002c03802e9,0x21603802e10001,0xa83803c900014038,0x3e1004072c002e9]) (q [0x102418f10000,0x1024d4f100000018,0xb5d900001024d6f1,0x1ddf90000,0x101822f10000105c,0x22f1000010e022f1,0x10dc22f10000,0x20bf9000013f0,0x22f1000011c522f1,0x118402da0000,0x974f900001004,0xbcf10001d004bcf1]) Z Z Z Z Z Z) (q [0x21a8040ac10001,0xa80416c900232004,0xae10003200416e9,0x1d0040ae10001,0x400416e100002004,0x16e90025c0040ae1,0x404009440ae10000,0x20f403a900202004,0xae10043e8041669,0x41e80416a90044,0x80416c900202004,0x16e1404030040ac1]) (q [0x2220180af10000,0x31b80bf10022205c,0xae10001385c0be9,0x1385c0bc90000,0xb9b80be1000012c4,0xaf1000002c416f9,0x2110180af10021,0x105c0ae1002020e0,0xaf1000020e016f9,0x30e00bd90001,0xc05c0be9000011c0,0xaf1000001c016f9]) (q [0x2c00c10e90021,0x600c10e10001a80c,0x11c90001400c11e1,0x43007e90020,0x200c11e10020200c,0x10e90020200c10e1,0x410200c10e90002,0x81006e90040300c,0x11c90000300c11e9,0x300c11c90000,0x221011e90020800c,0x10e10001080c11e9]) (q [0x40900411610021,0xf80410e10041f804,0x11690020a00410e1,0x100a00411c90000,0x680411e900006804,0x11690021480410e1,0x1900411690020,0x380410e100403804,0x11a90020480410e1,0x410480410e10040,0x480411e100918804,0x11c10001880411c1]) (q [0x11a006694040,0x380406a90020501c,0x6e90040501c0729,0x22301c06e90020,0x393406a900203a28,0x6e90020201c06e9,0x381807c90230,0x201c07290020201c,0x7a90020201c06a9,0x40381807890000,0x381807a900003818,0x7890020384006e9]) (q [0x20480584e10020,0x481802c200004804,0x19c9404050240262,0x204804b4c10000,0x2004b5c900204805,0xe6e14040382402a2,0x3804b5c90020,0x480432e100404804,0x33a90001880433c9,0x21880422c10020,0xa6822e1002048ac,0x2e1000188ac03c9]) (q [0x121c06f10020,0x200406e900204804,0x6e10020200c10f1,0x300c11d90002,0x82406f100001080,0x6f1000010b010f1,0x101010f10000,0x1811f900000018,0x11d90000104010f1,0x105010f10000,0x118402ca00001006,0x34e90000100574e9])) (N (N (q [0x6c00416e90000,0x22d002e9002020bc,0x2e10001781803c9,0x2050bc02e10040,0x50bc0369002038bc,0x2e1004038bc03a9,0x404008d80ae10060,0x8d80bc900233804,0xae1004338040b69,0x2318040ae10043,0x18040ba900002038,0x3e9404070040ae1]) (q [0x5d89e90000,0x978f900000019,0xd57900000031d579,0x818f90000,0x1034187900000009,0xc2f900000009ccf9,0x9d8f90000,0x107c18f900001018,0x6eda000000dc19d9,0x10dc2eea0000,0x1010d6f900000018,0xd7d90000005cd7e9]) Z Z Z Z Z Z) (q [0x10501cf10000,0x40403e9000004a0,0x3e9002238040ae1,0x100530e10022,0x40ae100220004,0xa61002328040a61,0x100556e10025,0x20040ae100251004,0xae10003e8f402e9,0x1ea0402c90000,0x10f402e100000005,0xe8e90000036c02e9]) (q [0xf40db90003,0xe81816790001e818,0x16b90004081816d9,0x101816f10020,0x30600af100003014,0x49f8002500180af1,0x4b80cf90000,0x12780cf10020305c,0xaf10020209c0af1,0x209c16f90020,0x209c0ad10000209c,0x16d9000021b816f1]) (q [0x4a3807e10020,0x200c3ce90000300c,0x3dc90000133406e9,0x233407690021,0x480c3cc90020480c,0x3ce1000000743de9,0x143406e90230,0x100c10e102a0100c,0x10e10022300c10e1,0x4f0100c10e10022,0x680c10e104e0100c,0x10e10000100c10e1]) (q [0x20200411e10020,0x200410e900202004,0x10e10410200410e9,0x40300411c90000,0x300411e900003004,0x11c90000206011e9,0x20800410e10001,0x80411e90020d004,0x10e101a080041149,0x20500410e10040,0x5004116900209004,0x10e10410900410e1]) (q [0x100580e94040,0x80c5c6900001028,0x6e9000020280769,0x4100a00406c90020,0x680406e900003004,0x7c900d080040749,0x206804066900d0,0x3004074900006860,0x7690002b0340769,0x20505006e90000,0x6828076900219004,0x669000011a006e9]) (q [0x41f00433a90020,0x3804b2e100403804,0xb3a90022300432e9,0x20200432e90000,0x300433c900208004,0x32e90001080433a9,0x20500432e90002,0x580433a900289804,0x32e900200864b2e1,0x1000433a90000,0x1004b2e100002004,0xb3e900009004b3e1]) (q [0x1807d90000,0x1034067900006818,0x759000069bc0769,0x10c806790000,0x11a406e90020207c,0x6e90020492806e1,0x20202406f10000,0x481807d900211024,0x6e1002049e006e1,0x100c3af10000,0x83af10020f824,0x6e10020200c5ab9])) (N (N (q [0x807030040b890070,0x30040ba900703004,0xb89004038600ba9,0x407080040ae10070,0x800416e902103804,0xba940a038040ae1,0x80a038040b290023,0xd81c02e10043d81c,0x3a94070a0040aa1,0x70a00416a900d0,0x38040ba900d03804,0xb290026c0040ae1]) (q [0x109c2eea0000,0x5ca9e90000109c,0x2eca0001385ca9c9,0x5d87e90000,0x2201a7c9000022bd,0x53c90000035c19e9,0x9def90000,0x108818f900001018,0x70da000000e019d9,0x10e02eea0000,0x1010d4f900000018,0xd5d90000005cd5e9]) Z Z Z Z Z Z) (q [0x4040f8040ae14040,0x38040ab10020201c,0xab10000201c16b9,0x38180bb90000,0x38180b9900403804,0xba9002020bc02f1,0x1781803d90020,0x203802f100003038,0x3d9000010b01cf1,0x10101cf10000,0x181df900000018,0x1dd9000010401cf1]) (q [0x20489406e10000,0x11c806e900001018,0x98f90020200498e9,0x300499c90000,0x31c19d900000019,0xa3d9000011840af1,0x13280af10022,0x3280a7100202170,0xa71000021f47a39,0x4b416f90000,0x20f502b900001010,0x7ab1002031280af1]) (q [0x100c3ae10000,0x200c3be90000900c,0x3be10020200c5aa9,0x2018b85ae90040,0x18b85b290000121c,0x6e10020218806e9,0x3101807c90023,0x104006e900001410,0x6e90000045407e9,0x123806e10000,0x223807e900204988,0x6e10000008007e9]) (q [0x43be90000,0x388007a900200878,0x10c10040087811c9,0x90087811c10230,0x100410e102a01004,0x10e10022300410e1,0x4f0100410e10022,0x680410e104e01004,0x10e10000100410e1,0x2c00410e90021,0x600410e10001a804,0x11c90001400411e1]) (q [0x115406e90000,0x115406a940405004,0x669002051180669,0x20513406e90020,0x528406e900000444,0x7e90020202806e9,0x501807c90020,0x2028076900202028,0x669004050180749,0x501807690020,0x5040066900005084,0x7690003800407c9]) (q [0x380419890020,0x201c30aa00003818,0x318a0000201c49a9,0x21081c02aa0000,0x3804bba94040501c,0x22a4041f01c02a2,0x20380504e10040,0x380505a90020681c,0x2aa0020681c022a,0xd03818030a0024,0x500432e940403804,0x32a90021f00432e1]) (q [0x20201806d90000,0x101806f900001018,0x7d90000101806d9,0x2281807d90020,0x205c06e90000305c,0x7c90022201006e9,0x21b807e90000,0x108406f9000011d0,0x6e90000037007e9,0x20208806e90020,0x200c5c7900208050,0x6d90000103406f9])) (N (N (q [0xa0a00416e900d0,0x50040b6900219004,0xa61000190041669,0x2340040ae10023,0x40040a6144603804,0xae1002038040ae1,0x407450040ae14040,0x38040ae100703004,0xbc9404038040ba1,0x404038040aa94040,0x38040aa180700814,0x16a90040380416a9]) (q [0x111418f10000,0x3f819e900001018,0xbef10000032c19d9,0x112818f90000,0x1031d2f900001270,0x18f9000003ec19d9,0x1030bef10000,0x45818f90000105c,0x18f900001010a8f9,0x20209ca8d90000,0x1987f900001110,0x18f9000001b819f9]) Z Z Z Z Z Z) (q [0x202816790000,0x50180b7900405004,0xb690023c8040ad1,0x4100a0040ad10100,0xa00416d900206804,0xaf1000030040bd9,0x2068040a710000,0x6804167900d03004,0xb5900d378040b69,0x68600b790021,0x90040a7100019004,0x1679002348040ae1]) (q [0x680469490070,0xa004698900001094,0x18f9000001d418f9,0x10cc0c7a0000,0xcc19790003a818,0x2ca0000089419c9,0x2020cc026a0020,0x89422e100001005,0x76e90020209406e9,0x3a81006e90000,0x309407c9000010cc,0x6e9000020cc0769]) (q [0x680d83690005,0x2834076900233050,0x6e9000069980769,0x10c806690000,0x100de2e90000480c,0x85e10020480c84e1,0x20202406e10000,0x481807c900233024,0x6e10000043c07e9,0x4a3c07e10020,0x480c3ae10000100c,0x3be10000100c3ae9]) (q [0x4040080c10e10060,0x80c11c90020500c,0x10e10002082806e9,0x40500c11690020,0x8b810e1004008b8,0x11690020380c10e1,0x2081c06e90040,0x380c11a904104804,0x6e1002008b410e1,0x4008b411a90000,0xa1c11e100210004,0x6e10000508007e9]) (q [0x20200484e94040,0x300406c900203004,0x6e90003b81807c9,0x20300407c90020,0x300406c900013818,0x7c90450300407c9,0x20206006e90000,0x306007c90022b810,0x6e90000209c07c9,0x224007e90002,0xb81807c900210804,0x6e941a080040649]) (q [0x680419490020,0x6804306a00006804,0x49690022b034026a,0x158316a0020,0x6828026a0022381c,0x2aa0022001c022a,0x20381802ca0000,0x380419c940403818,0x28a004038041989,0x20381802aa0000,0x380419a900203818,0x28a007030041989]) (q [0x306c07d90000,0x10f806f100202004,0x10f10000300411d9,0x111c06f90000,0x9a4f900001100,0x679000011940679,0x954f90000,0x117006e9000012d8,0x6e9000010d406d9,0xe806f90000,0x10a006f10001d0a0,0x6f10020212806e9])) (N (N (q [0x2300040ac10003,0x416c900000420,0x2e94100a0040ac1,0x100a00416c90004,0x405003c900206804,0xae10000680416e9,0x30040bc900d0,0x80040b4900206804,0xa61000068041669,0xd030040b4900d0,0x8600b6905606804,0xb6940a0a0040ae1]) (q [0x9a0f9,0x9d6f90000,0x1101d67900001170,0xc7a0000101848f9,0x1a3fe90000,0x10192cf100001060,0x18f90000128018f9]) Z Z Z Z Z Z) (q [0x60081416d90000,0x300416d900013818,0xbd90004f01803d9,0x4040b8040ae10060,0xb8040bc944402004,0xae1004009b80be1,0x2020600af10000,0x201449f800210804,0xaf10001080416f9,0x23a0040ae14041,0x10040ae140405004,0xa71002020280a71]) (q [0x1953d90000,0x20019d90003b018,0x2ca0000089819c9,0xd038044d0a00d0,0x89807490070a098,0x7890140089811c1,0x3980411e10003,0xb01006e900003098,0x7c90003980c11e1,0x681869590000,0x6804695900003004,0x69c90000680469c9]) (q [0x20200c5c690000,0x143806e900001320,0x6e90000044807e9,0x132006c90000,0x123c06e100000440,0x7e90020219806e9,0x3301807c90000,0x223c07e900208050,0x6c90000103406e9,0x1807c90000,0x6840074900001034,0x669000068180749]) (q [0x2048d806e10000,0x118c06e90000218c,0x7a94040d80406e1,0x60d80407c90020,0x506c06e10040506c,0x7690021f00406e1,0x20386c06e10040,0x386c07a900002004,0x11e90020206c06e1,0x306c07c90000,0x10f806e10020d80c,0x3cc10000200c11e9]) (q [0x22000406690023,0x2804066900001005,0x54e90000129006e9,0x128806e90002,0x780484e900027004,0x84e90021a80406c9,0x119006e90001,0xd00406e900214004,0x6e10000000507e9,0x3a1400406e10001,0x400507e100002005,0x2f690020214406e9]) (q [0x500419690020,0x2028306a00002028,0x496900205084026a,0x5004bb690000,0x11c002ca00000005,0x79c90000100550e9,0x900419c90040,0x9004194901203004,0x1949000090041949,0x101802ca0000,0x419c900206840,0x24a00206818024a]) (q [0x23880422d10024,0x880422e100038a44,0x3c9000010ac02f1,0x856f10020,0x306c02d20000d804,0x19d90000100504f1,0x20200476f10000,0x300477d900001224,0x2f10020300406d9,0x20202806790020,0x201c06b900001004,0x3af10020206c06f1])))
def p11u2d6:=d5 E 7 455 56 (N (N (q [0x20683802e100,0x303803c90000,0xd080380349000020,0x683802610000d030,0x3803490000006838,0x3169000021903802,0x61000028a03802e1,0x8383803c900,0x2021ec02e10000,0x3d81803c9004040,0x383802a100002198,0x180a710040419804,0xa6100002031f80a,0xd100000031f816d9]) (q [0x21000c5aa100,0x20207810e10000,0x307811c9000000,0x19a7c900000002,0xbc19c9000003b004,0x18c90000d0389807,0x90000d008981141,0x3b01806c900,0xd0380469090000,0x10cc1879000003,0xa80418c9000003a8,0x1806c900002020cc,0x669000022e0180a,0x71000003e8f40c39]) (q [0x4040386c06a100,0x20306c06c10040,0x60080c10c1004040,0x500c106100404008,0xb81061004040380c,0x10a100404008b410,0xa1000020508006e1,0x10043ae100,0x20388006a10040,0x40087810c1000022,0x380410e100002200,0x410610000232804,0x1061000021a80410,0xc1000001d00410e1]) (q [0x20094418c900,0x200831c0c90000,0x24e00418c9000020,0x830bec1000008b0,0x418c9000007f804,0x19c9000020086018,0xc9000020300448c9,0x202004a8c900,0x3005ebc90000,0x22b80418c9000000,0xa4019c900002050,0x418c90040405004,0x1849000020500418,0x6900002020284869]) Z Z Z Z) (N (q [0x20303802e100,0x6072c002c90000,0x20303803c1000020,0x303802c900002030,0x3802c10000084818,0x3c9000020203830,0xe1000000303831c9,0x203849e800,0x21083802e10041,0xa080380241004040,0x7274026100006072,0x740349000023c838,0x2c1004040503802,0x61004100a03802c1]) (q [0x136806e100,0x6d04007c90000,0x21900c1061000090,0x300c11c100404018,0xb410a100002170b4,0x10e1000000108006,0xe1000021f88006e1,0x22308006e100,0x21042c06e10000,0x20208006e1000001,0x1807c900002100,0x4006e10000010880,0x7a9000021000c5c,0xe1000000100c3ae1]) (q [0x11443ae100,0x2020043ae10000,0x30043bc9000020,0x875e0c100404038,0x2406a1000000101c,0x3ae1004040500c5a,0x29000020201c06a9,0x4040380c3c8900,0x2008743cc10000,0x2030d806c9000004,0x901806c900002021,0x9c0669000020218c,0x6a9004060d80406,0xc1004040506c0661]) (q [0x2069bc066900,0x20481806d10000,0x20300c10d1000000,0x101810f100000010,0x1810d10000001005,0xa0c9000000131802,0xe1000001d31802e1,0x20300584c900,0x203004a8c90000,0x3005d1c9000020,0x30052cc100000033,0xf403c90000213804,0x18c9000022280418,0xc10000203004bec1]) Z Z Z Z) (N (q [0x21781802c100,0x404050bc02610040,0x4038bc02a1004060,0x8d80ac100404338,0x40a610040431804,0xaa100406070040a,0xc1000060700416c9,0x22383802e100,0x14a402e10000,0x2200380261000023,0x28380261000021a8,0x3802c1000001d038,0x2e1000020203802,0xe1004040303802c1]) (q [0x20221010e100,0x321011c90000,0x21080c10e10041a0,0x800c104100404018,0xb81061004041f80c,0x10610003f0300c11,0x4900002020fc0669,0x1f818074900,0x4100a00c10c10000,0x20680c10e1000000,0x300c11c90000d080,0xc1149000020680c,0x10610000d0300c11,0x490000006b041169]) (q [0x4040501c062900,0x22381c06a90000,0x22001c0629000020,0x381806c900404038,0x1806890000203818,0x6a9000020381806,0x89000021081c06a9,0x4040380c5c2900,0x4041f01c06a10000,0x20681c06a9000020,0x681c06290000d038,0x1807090040903004,0x6c1004040502406,0x6100002188043ac1]) (q [0x1034487900,0x101c18b90000,0x2038181899000000,0x101c189900002048,0x418d10000203004,0x22d1000020d80418,0xd1000020300476d1,0x20306c06d100,0x20300410d10000,0x118406d9000020,0x2170066900002228,0x1806d1000020305c,0x6c9000000101806,0xd900002068180659]) Z Z Z Z) (N (q [0x404038040aa180,0x807030040a810040,0x7030040aa1004070,0x30040a8100007030,0x416890040403860,0xaa100007030600b,0x89000040381449a8,0x421038040aa100,0x210380416a98080,0xa038040a21004043,0xd81c02a10040d038,0x40aa10040d03804,0xa210000d0380416,0x2901a07030040b09]) (q [0x23280c106100,0x12a810e10000,0x21a80c10c1000001,0xd00c10e100000014,0x3006e1000020200c,0x10e1004040300c10,0xc1000020300c10e1,0x20300c11c100,0x20300c10c90000,0x20300c10c1000410,0x300c10c900000208,0x1806c9000450300c,0x11c100000032f411,0xc9000008501807c9]) (q [0x20306006c900,0x20209c06c90000,0x22b81806c9000000,0x324007c900002238,0x2806690000205018,0x6c9004040501806,0x4900002050180669,0x205084066900,0x20202806690000,0x20300406c90040d0,0x800406490040d030,0x406490000206860,0x669000022b03406,0x6900002068280669]) (q [0x10dc18d900,0x1018d6d90000,0x105cd6e9000000,0x9dcf100000000,0xa0af10000001005,0xa0d90000001018a8,0xd900002030052cd1,0x109c18d900,0x22280418d10000,0x203004bed1000020,0x830bed1000020b8,0x418c90000001028,0x1879000000100418,0xd900002068041859]) Z Z Z Z) (N (q [0x405014496800,0x40a108040a610000,0xa108041669000023,0x80040ac100000380,0x416c90000244050,0x2c100002030040a,0xc10040d080040a41,0x40d030040a4100,0x40d008600a610000,0xd008144968004560,0x68040a61000002b0,0x600b690040d05004,0xa6100447038040a,0xa100407030040ac1]) (q [0x206998066900,0x20481806c10000,0x143c06e1000000,0x11083ae100002020,0xc3ae1000000300c,0x3bc900404018b85a,0x29000023101806c9,0x145406e900,0x20223806e10000,0x323807c9000020,0x300c3cc900002023,0x3406690000001074,0x3ce1000022380c10,0xe1000022000c1061]) (q [0x10ac02e100,0x20300476c10040,0x4050047661004040,0x380476a100002052,0x2402e10000203a24,0x2a1000023080406,0xc9000000100506e1,0x1d00506e100,0x20229006690000,0x20228806a9000020,0x314406c900002030,0x484c90000213818,0x6c9004450300406,0xc100000030057fc9]) (q [0x117018790000,0x13ec18d9000000,0x105ca8e900002138,0x5ca8c900000010e0,0x18d90000001018d4,0xd9000000105cd4e9]) Z Z Z Z) (N (q [0x2020f402a100,0x406009440ac10042,0x7030040ac1000024,0xf01802c100406008,0x600ac10040400814,0x48e0000060081449,0xc800404138040ac1,0x457030040ac100,0x600a400bc10044,0x7050040a610040a0,0x30040ac100404050,0x40a618080a03004,0xa410040a030040a,0x6100404050600a61]) (q [0x300d7fc900,0x20300d7ac90000,0x20300d08c9000020,0x231406e100002528,0x1806c90000003314,0x7c9000000144806,0xe9000000144006e1,0x23301806c900,0x20223c06e10000,0x323c07c9000000,0x101806c900002068,0x4006490000206818,0x649000020680d82,0x6900002528340669]) (q [0x4040480432a100,0x2188ac02c10000,0x149c02e1000020,0x300422c100404050,0x422610040403804,0x22a100000010aca2,0xe100002020ac02e1,0x30ac03c900,0x101c56e10000,0x2388ac02c1000020,0x8d818c900000490,0x418c90000001005,0xf0e100002030051a,0xc9000020d80418c1]) Z Z Z Z Z) (N (q [0x40d030040a5100,0x40d378040a610000,0x2068600a71000000,0x6814497800002038,0x180ab10000203818,0xa91000021781802,0xd1000020303802d1,0x10181cf100,0x10181cd10000,0x2308040ac1000000,0x140402e100404520,0x40a610040451004,0xaa1000043e8f402,0x29000041ea040289]) (q [0x20680410e100,0x300411c90000,0xd080041149000020,0x680410610000d030,0x411490000006860,0x1169000021900410,0x61004040380410a1,0x90300411c100,0x28180410c10000,0x118406c9000000,0x100d06e1000001d0,0xd06e10000202378,0x669000020300c84,0xc9000022281806c1]) (q [0x3818498900,0x203804baa90040,0x40380504a10040d0,0x3818020a0000d038,0x41909004041f004,0x32a10040403804b2,0xa1000022380432a9,0x20300432c900,0x21080432a90000,0x21000432a1000020,0x2004b2e100000030,0x4b3c90000001006,0x40e1000020480418,0xc1000000480642e1]) Z Z Z Z Z) (N (q [0x20301448f000,0x21385c0ae10000,0x21385c0ac1000020,0x30e00ad1000021c0,0x5c0ae100002030dc,0xad100000030dc16,0xd9000021b85c0ae1,0x2308040ad100,0x4042e0040a610000,0x2138180ad1000024,0xf01802d1004060b8,0x40ac10000202014,0x48f000002050180a,0x7100002030040ad1]) (q [0x20200410e100,0x4040300410c10000,0x20300410e1000020,0x300411c100002030,0x410c90000203004,0x10c1000410300410,0xc9000450300411c1,0x20206010e100,0x306011c90000,0x21080410e10041a0,0x8004104100404050,0x41061004041f804,0x10610003f0300411,0x49004100a00410c1]) (q [0x205004ba6900,0x100578c90000,0x100418c9000020,0x6804184900002068,0x448690000001158,0x306a000000015849,0x69000020380418c9,0x40403804188900,0x20380418a90040,0x7030041889000020,0x380418890000003a,0x7019890000203818,0x308a000000386019,0x89000020201c48a9]) Z Z Z Z Z))
def p11u2d7:=d5 E 6 62 56 (N (q [0x4040381448a000,0x703014498881a0,0x7030040a01000023,0x83802c100002848,0x1802c10000203038,0x30c1000020203848,0xe0000000303849c8,0x40607274024100,0x20303802c10040,0xd0803802410040d0,0x3038024100002068,0x3830610000006838,0x4968000028383802,0xc1000023d81802c1]) (q [0x20321010c100,0x43f0300c10410000,0x21f8180649000020,0x300c10c10040d080,0xc10410040d0300c,0x10410000206b0410,0x61000021001806c1,0x20307810c100,0x20681448700040,0x60081448c0004040,0x501448600040d008,0x144860000022b060,0xa61000002b01449,0x6800407030600a81]) (q [0x20306010c100,0x43f0300410410000,0x20300410c10040d0,0x800410410040d030,0x410410000206860,0x1061000026f01806,0x49000020300d7ec1,0x20331406c100,0x20323c06c10000,0x20300c3ac1000020,0x323806c100002308,0xc10c100002032f4,0x10c1000028501806,0xc1000000300dcfc8]) (q [0x203005d0c1000020,0x33f402c1000027f8,0x418c10000001158,0x48690000203a7018,0x8900002038601889,0x203818488900,0x40d0380418090000,0x203004b2c1000020,0x30ac02c100002030,0x57ec10040d03818,0x60900002030043a,0xc1000023080410c1]) Z Z Z Z)
def p11u2d8:=d5 E 5 5 47 (q [0x20300dcec,0x45602890c101c,0xc0512200010181c,0x2460002068384860])
namespace Cp10u3d7
def R:=l2 B p10u3d7 (fun _=>none) 0 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d7 i n:=d7 jb ok
theorem a0:Q 0 [0x1b6db]:=by decide +kernel
theorem a1:R 8 4 0=true:=by decide +kernel
theorem safe:∀ i t,p10u3d7 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (s a0) (s a1))
end Cp10u3d7
namespace Cp10u3d6
def R:=l2 B p10u3d6 p10u3d7 12 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d6 i n:=d7 Cp10u3d7.safe ok
theorem a0:Q 0 [0xa6539,0x24922512523b9d00,0xe936d400edb401d2]:=by decide +kernel
theorem a1:Q 8 [0x1d02e900f2,0x9c75d8e929d4ea43,0x69b61929b46dc6de]:=by decide +kernel
theorem a2:Q 16 [0xbd206,0x493402e81381f01e,0x5329e809c13b6ca6,0x4c03e07db605f00f]:=by decide +kernel
theorem a3:Q 24 [0x13c6d8,0x1f27db5f0c1b82f0,0x2f01ba5b00f05edb]:=by decide +kernel
theorem a4:Q 32 [0xd899b6c0ff,0x3f4961b6d9d4e94,0xca72132129d40dd4]:=by decide +kernel
theorem a5:Q 40 [0x4c1ba34916d,0x9d8a48ec4ea7503f]:=by decide +kernel
theorem a6:Q 48 [0x23a592c,0x925b6596592db45b,0x6d96d9d52489d494]:=by decide +kernel
theorem a7:Q 56 [0x4c514909249,0x276c89b5c44c5129,0x2792827e09e9047]:=by decide +kernel
theorem a8:Q 64 [0x574a66d80,0xf1b4db6411e49347,0x417e84c1b13b6914]:=by decide +kernel
theorem a9:Q 72 [0x2240f8afb5a6c,0x2f83f00e17d25b24,0xa2502bcc32526d92,0x96e13d3615c17817]:=by decide +kernel
theorem a10:R 80 5 (p [0x9cee589c0215,0xe89749582fe6d827])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d6 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp10u3d6
namespace Cp10u3d5
def R:=l2 B p10u3d5 p10u3d6 85 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d5 i n:=d7 Cp10u3d6.safe ok
theorem a0:Q 0 [0x4859e19000,0x124adc95b9129140,0x2784967a9245215a,0x144c490892752007,0xc89270c10c03f868,0x480fd6c429801008,0xac02e00010600000,0x5eb709009c30c15f,0x46001fb6d8900041,0x800200f00758a690]:=by decide +kernel
theorem a1:Q 8 [0x12484bb84100022,0x7400002492512492,0x49912f7df577e3f1,0x803a492892490b10,0x4ea02f02745301d0,0x2c90486c92493065,0x9fa320001202f29e,0x29c92017e0c94488,0x9224949289013a29,0xe080003e005dd00f]:=by decide +kernel
theorem a2:Q 16 [0x124,0x84bb841002404e80,0x4924e24944c80,0xdd14c019b03f03f,0x2bf65903729c0db9,0x24037cda84808951,0x29098ebb24d1d019,0x304763ae8740a336,0x4924825db49749c4,0xbb9d75d00014b75d]:=by decide +kernel
theorem a3:Q 24 [0xae73e3b60,0x802330278010600,0x13ce7f004e1,0x82a2b186008fb624,0x12020c00000aab01,0x1d2edc084ca40000,0x9251226040081,0x2506000124d24912]:=by decide +kernel
theorem a4:Q 32 [0x480a82,0x80a824a12100000,0x18a00a002f843005,0xf40c400000a00924,0x2649200f64225db0,0x1055492604936e24,0x42492666c0004249,0x264c4f6f76f075d4,0xec9213dbc240ac00,0x15c004f408ea66c0,0x121524924e7c92,0x71cf9309909d0927,0xc30c0ae31309249]:=by decide +kernel
theorem a5:Q 40 [0x12082,0x1950924825520000,0x2a0a89ad64e03,0x6c3616b18618904e,0x186c3046cf9d2460,0x88c0d9f600000300,0x19c0180338590,0x2000001400229091,0x21048492a960208,0x2d20000000000083]:=by decide +kernel
theorem a6:Q 48 [0x180449,0xc12e000106000000,0x25e97890023c9c3,0xc15158c021f6db1,0x2000830000aaa051,0x5d08707f490401dd,0x68a00a8000000776,0x75d75d06fc306d80,0x275449d74ffc000,0x29a28a28ba9d4e9,0x29d74975d741bdd7,0x4ffdd25d489866b5,0x24ec752763a3c694]:=by decide +kernel
theorem a7:Q 56 [0x9c30c300c7,0xdb12090000226000,0x550c7417e53c0100,0xe801d005400005b9,0x4f06d853c0979021,0xd05785be6c953138,0x4ec07ff1c882bcb,0xfc27c23c1dd96762,0x49c30c30414f8130,0x92490a7a5824009f]:=by decide +kernel
theorem a8:Q 64 [0xf72e7ddb014f43be,0xd61ce09e12e08779,0x73a811e022107382,0x40000000000a039c,0xb9f001bedbf433ed,0x66ce08e18e10e837,0xd22f7b5f0c35c2fc,0x1ffd819ea0400077]:=by decide +kernel
theorem a9:Q 72 [0x21e5fecb294,0x4948ee7437e7b2d7,0x387041c2dc1be024,0x93091072754e124a,0x4486e6b527549148,0x1ae0944c9098a481,0xfe4a81de94820a19,0xe5300057924925ce,0x492092e726124920,0x93591200017fa4db,0xf43fc3dcd9c15c29,0xc10ff2e75027f601,0x7b8c09c48006580]:=by decide +kernel
theorem a10:Q 80 [0xb01274b0028,0x9213149090,0x9441411f1079114c,0x82803f249249242,0x4922139ba9e2726,0x44800057f24f6d7c,0x311f0371170447f3,0x6a3a94413a4920a6,0x92408788b94f092,0x210f117cda89444a]:=by decide +kernel
theorem a11:Q 88 [0x10,0x9108004180000000,0x50eeceba28f860d,0xb0004ea884dd2852,0x49d7451d250a4837,0x142a14947542a3b0,0x5425ea4003815820,0x9207498a0018027e,0xa2e027e02d9,0x2000000a0004e186,0x1809bed890480000,0x24e15540137425f8,0x4168007a00a8000]:=by decide +kernel
theorem a12:Q 96 [0x3cc00f342a,0xe2ae53c2491242ae,0x924a44a448091244,0x802044c4800020c0,0x1202a0820,0x2a092102000028a0,0x9249242a902502,0x2879c4853d0a38a,0x7881b6492a414f4a,0x499259241402a252]:=by decide +kernel
theorem a13:Q 104 [0x24,0x6c1040ac1312208,0x50181450059c,0x984301674b4000,0x1400901504101,0x5049481000014502,0x8a00090150410150,0x4908100001450001,0x5f8530014c0fe49c,0xf29b15f14f037060,0xafc52491290b7112,0x9211090041050120,0x130000020c0]:=by decide +kernel
theorem a14:Q 112 [0x2498,0x4922fe4e848b7c84,0xc89e600049230e94,0x29244c1878942928,0x620dc85241b92292,0x214951b748bf8bba,0x6de60ae0c17f9269,0x228a4924384177c3,0x1389036d30000bba,0x9201e41200a2804a,0x45be94dbcc13c182,0xdf2484a92292481b]:=by decide +kernel
theorem a15:Q 120 [0x18,0x609bd80000032e00,0xa8480a890006,0xb019753002,0x8000000000c9b048,0x5449149,0x204a20a0c78c3931,0x20454251e612031,0xe9218f4924924906,0xe2810b1002042648,0xa00000018]:=by decide +kernel
theorem a16:Q 128 [0x416c,0x500000000008,0x209d808000a00d78,0x2d8000c06bc24,0xa2015000000030c1,0x37b00000069c0000,0x15016034e960050,0x24d804000,0x2a1202a082,0x2a4928ea4050067,0xc01450296c003019,0xf012520002a00000]:=by decide +kernel
theorem a17:Q 136 [0x38ea65101,0xbfc30db8d89c481b,0x1801b7524320848,0x10903020a6d369be,0x18202082d2000054,0x924992,0x5010410494da6d36,0x4f0e03236c10414d,0xa6cd9c11864de749]:=by decide +kernel
theorem a18:Q 144 [0xcb2c1,0x4060493b6d82c3c,0xeb003ce9416409c8,0x148042409b6c2d63,0xc344c13825b0c96,0x4877d041b6128028,0x75c0dba49243bf1,0x450a49456485244a,0xb228473d456930ad,0xb603ae30c30e3827,0x6c361875d0e7a022]:=by decide +kernel
theorem a19:Q 152 [0xfff6f00712,0xa43fe920a440249,0x4916522254c92501,0x410491f71ef1df2,0x6d701924c48fbe9a,0x4324389d34309249,0x829321d34b704f42,0x41053748f3dac14d,0x8c3083dfdbc011e7,0x494edac1487be24,0xa409c00a92001c0a,0xa44a252b6d69480c]:=by decide +kernel
theorem a20:Q 160 [0x443e90a9429,0x25141813885c0,0xc00000022174,0xad4a14800224a002,0x84c500000601078,0x51810785b20,0x40000a00002d2282,0x22481c7dd6920201,0x2a8249c082702090,0x3f23ff6b06420752,0x250ad3082e8a0894]:=by decide +kernel
theorem a21:Q 168 [0x9,0x1f37f91b8eba6de6,0x18e10e48e926f71c,0xf4d91ff8c2fc1fc8,0xdd28014c2077c36d,0xb04cf1c741f045e0,0x65c3cc44f022f0b2,0x4000000050001bf2,0x2729e0090fc21791,0xd0c749113a4924a1,0x4a420a4a15017520,0x2a02831d0bf9b123,0xc30443f81309249]:=by decide +kernel
theorem a22:Q 176 [0x25f490002c3,0x4c3d89c4c03381a7,0xf3024f23b13a9d4,0x48e909d0efa4da25,0x7741bc89c14a1492,0x2578a250a48372d9,0x21494b64447ea225,0x5252c925325094a2,0x952370014c6c4cd,0xb6099f907c0cf879,0x820f049e16049e12,0x5000001400000901,0x5041015049424200,0x3140a13005028]:=by decide +kernel
theorem a23:Q 184 [0x8a1e2,0x4848895213249530,0x9f409fc208a94419,0x144228a28a28a24c,0x27f2771e74dbcc25,0xc184eea484a92450,0x992408f1b13b6902,0x67e41f035e1e604f,0xc02f808208984800,0x4c00093c0141,0x37b6cbdc97ed69b7,0x989b807937a4e97b,0xdad364ce25fe3007]:=by decide +kernel
theorem a24:Q 192 [0x105362de4ee,0x1de0928ce9b4da6d,0x361ce08c94d87bad,0x6386059c107824f2,0x976400509c927f04,0x945ef249a3a4de52,0xe3de9b28f0b78914,0x7c51490c84da9290,0xb709b51289105267,0x420b0a1c92770490,0x8a6097c14c2bf442,0x72871b74dbcc29c1]:=by decide +kernel
theorem a25:Q 200 [0x6c0a60,0x905310f010416900,0x1449,0x262504a404104125,0x7bca5d09c9f60324,0x89d494257bc91f72,0x53651e4ae4883c04,0x429820834a13fa08,0x20822fe50e1fe0c6,0xd820822ee36e1ee0,0xc2410519e927ff41]:=by decide +kernel
theorem a26:R 208 5 (p [0x24020af7f254f,0xe82ea5ef2074d8af,0x94f88f8254ec800e,0xc4c2a71ff4d94f8a,0x788b831229f89425,0x248949490415d105])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d5 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26))))))
end Cp10u3d5
namespace Cp10u3d4
def R:=l2 B p10u3d4 p10u3d5 213 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d4 i n:=d7 Cp10u3d5.safe ok
theorem a0:Q 0 [0x18,0x220002b028540a19,0x6402b80050a85704,0xc047232e31a26a26,0x8c63028a0034320d,0xcab882be0c13d90,0xc800025144ba93a4,0xa4490c5945145158,0xa6a2fd1411c514a6,0x5e6ab2ca680f9b2,0xe2cd14d6403cd03f,0x34d65b5c166b283d,0x7565cfc17ab3a82c,0xd64d39b26b2c9a0a,0x2c01140478481fa9,0xdc322065015035,0x64804f1495126a,0x178928927520070,0x31380bf06d706003,0x64902a028201027,0x18625038944ecb6c,0xb40884407d125b9f,0x88005d1080888651,0x92a00a38c6884514,0x5228a29145148e00,0x5659601000559,0xf000e001402300,0x4347220e31a288de,0x8040a1900d041a05]:=by decide +kernel
theorem a1:Q 8 [0x250a49451,0xb3d285241b8ec2a1,0x49474b693aeaa920,0x6f87d87d87d8577e,0x3a1f0370556d3a2b,0xaec2ebb53000757a,0xbd4bb5ea5daab702,0x7052082080ad2494,0x250a800000150005,0x45f45f7df455d8b4,0x3ec83ab69db5d74b,0x6eba00742f57abd5,0xea5daf180b8281bd,0x629a5efbefabbf1f,0x8c01d42854854922,0x5487d40ce8524a71,0x586a551a6a50c90d,0x4949106c15c11d45,0x980bf0dcc92ae56,0x1b958acd75935c4e,0x9ae8139313a6813c,0x181fcd34d3680c30,0x8a033c2417d4904,0x86c5215a15248928,0x9e06f37a9290b22,0x55015005015d49d]:=by decide +kernel
theorem a2:Q 16 [0x1027,0x15924d304d5d21b2,0xa7958ae562b269a6,0x34526690e9a609ed,0xa086856024126a4c,0x912d953909048261,0x2638692ac34984c9,0x4935526126a24936,0xda6da03555c446aa,0xa683fab6aaa8a133,0x1daa9b0354d55915,0x53183b8ac06caaca,0xacaac301b2ab2936,0x526c82d905ab8e2c,0xb2cb20026120fe4e,0x778e84154058154,0x1504924a2912b39b,0x944a9225144a4904,0x86e9249306d9f232,0x9f49f495d92b,0xb7ef75f2417c9f49,0x4b064ba942525092,0xdba83a154895eaf5,0x7a9769ebd5138278,0x32367864000492b6,0x4cadc84fa4fa4fa4,0xaedb9dd7c903f27d]:=by decide +kernel
theorem a3:Q 24 [0x57b,0xf7e5025d28c80000,0xdfe944a2414f0270,0x5924d34c13561b2a,0x79582e355c6c564d,0x31b15d0984cd21d5,0x39a6d04340b01209,0x49bec8654e42412,0x90498e1a49a6926,0xc349849b0d264a8b,0x8bc26124e088002a,0x150cb21902809f00,0x2b826006754d1c8d,0xa89a318c1a8b8b80,0x195710285432ae20,0x5641a1909f6e7097,0x6400002992a124a2,0x612a250b71590072,0x13092dda4c7423e2,0xa4ab15255953869a,0x4c2d936c50984c0d,0xa84c241fdd44ba10,0xe4ab99255cc92ae6,0x4929936db89b7136,0xe26d44e271389b51,0x389cee077749e4b7,0xb2c480ebae847bae,0x843ba4924825db52,0x24b735a89c4a763a,0xb5aa22436eba80ae,0x836035d0686ff894]:=by decide +kernel
theorem a4:Q 32 [0x1140cf98,0x31d41840aa02a06a,0xac93452558d5125,0x2449129130b71590,0x723b092ddaa3b4a,0xeeaa4ab1525585b8,0x69a4ba4db110e12e,0x93036a12e92e85fa,0x25d8e774078064ab,0x99255cc936936db9,0xdc4db89b50a4e771,0x389b512e939dce85,0xb93496d65adb4db4,0x6aab888d554d0bf,0x555555142663b553,0x606a9aab22aa630b,0x71580c16ab2acaab,0xc06caaca4c56930,0x582d905ab4e2cb2c,0xb200261217e4e0b7,0x8e84154058154150,0x4924e489366a5252,0x44a2894240261389,0x415e09c538150090,0xac26a64924933484,0xc9204fc25124c25f,0xbc60c9215000c192,0x714f6d89db1389d8,0x96e7274db6249db6]:=by decide +kernel
theorem a5:Q 40 [0x98488b93843e4f,0xb841540581541524,0x2a492487fa449b35,0x2b077a9229037e13,0x1480627083e0ffe4,0x9210150160550540,0xffc128b22612b4d,0xb4522155c52a9041,0x8a840d4a8152a0d,0x542a6d29549206a0,0x9c400108002a0554,0xc110887ba24b9ff,0x18077a1020ca38d8,0xd4718c608a46228,0xa46228a314904340,0xb0619502e12102c9,0x89c21d30b0dc69b8,0xd34d70d251c6c374,0xd835f4a6e3760003,0x416730a8002ac873,0x80037c0a15180098,0xc89b8c68a2306b84,0x42a68340a1506865,0x9015098a68a28aa8,0xa6e2231433c51555,0x4d56594d34d3606c,0xa2d1668a6aa68639,0xa68ad564d655d754,0x9aacaacea0b399cd,0x935935935964da71]:=by decide +kernel
theorem a6:Q 48 [0x49224e48,0x55fbc61813817090,0x9924924936924eca,0xc24927425e7c43c9,0xc4e249c4863c9b62,0x7004c244bc9c24f3,0x249b52c13815421,0x24a9249f7080b01b,0x1b033094a2249d2,0x153409a400140a00,0xc8010155a004284,0x81504d210202814,0x2a0500aa00040a05,0x182200ac2a006150,0xc82c0023e106150a,0xeb401913718d1b51,0x598c630885432150,0x2b28b0a865971815,0x90047de7e7dc4fb8,0xea8ea514523b,0x84180084189180b1,0x1b80b31a0602a849,0x2881b65a5db5ab00,0x984cd098ad557111,0xaaa9a22ea883aaaa,0xa133187baa6c0d53,0x556439d945e2aaa6,0x310f15bff82d5655,0x15aac39ff6556526,0x2b4982c16c82c167,0x311ab4e2cb2cb223]:=by decide +kernel
theorem a7:Q 56 [0x59db9c9084,0x8876709d8eed922,0x212f501115f01176,0x740008a291051456,0x68a28a28fa912882,0x62288ab840931144,0x22c8241230c332ce,0x298149270c30ca92,0x29f89d6936e24d24,0xdb51299389c53245,0xdb1b95009848a793,0x9b5e018604856015,0x160049d898a1314,0x6d931424944c229a,0x3314515514dc4516,0x114554266c329a69,0xa68ec7628e27e29a,0x29aa8000028e0003,0x1a6c48580000148,0x2032001400403,0x18100000000a689f,0x8340220030028160,0x321289269b24a680,0x28040a6d200a0102,0x6e01360124262904,0xbe0562dc0101aa43,0x2490d26126a91450,0x47c45e13213033e4]:=by decide +kernel
theorem a8:Q 64 [0x11070b7208,0x2041fa1070506cb5,0x83616c18f4eb8b60,0xe4245dc421926c2,0x18010605005bc14c,0xa0d0c936936b252,0x62dcc3100f9862dc,0x30632466e7c3139,0x2610789c498f18c9,0x35127228b249a014,0x1e05e31e6718c5dd,0xb9c0b5a51083088a,0x45200226ac05bc04,0x6d688089a8028846,0x41ad91c00000001,0x50000191b13861,0x82ac8570a09182b9,0x51b2aaedb0c13c6e,0x98298002a05001a,0x1544223047d4422e,0xcf06240451889a8a,0x2b3c8aa4a2634514,0x5672220945144a62,0x3391c634714d1c68,0x4451c410d05b8110,0x49be9268161b1d9e,0x2459c904a0c0b0d,0x8692634677c9b64a,0x68ec9849b0525115,0xf44a72524d344fc9,0x349b49abf249cdcf,0x89c4e31926929326,0xdcc325cafe01936e,0x19293c4e2527926,0x49a4b2712c96c93a,0x9209b8178c799c93]:=by decide +kernel
theorem a9:Q 72 [0x1860040862442701,0x560293ad030f1a52,0xa2881111b1bb619f,0x9a5d8000001b2a30,0xa80ab235e001a700,0xa15008632391971,0x8c619f4510281432,0x32c834d068a01a6,0xdb6aced01aa0371a,0x8c56a80c65c07680,0xd516a6b3b4076e2e,0x5717659671458a8b,0x656631eb30182c06,0xc80e529d0c060b01,0xb3433dd4c160b641,0x6a30588d960371b8,0xd96596400ebae8cb,0xbae8c7baeba30e10,0x65016001a0a829a2,0x8a2922b38896d24e,0xc7525112bc69442a,0xa3b4aa410432a109,0x52a15145fd0a1564,0xa854920aab52000,0x2d80005450a82413,0x68170c300c00d026,0xd02e770c0b689d68,0xae3265cc9bbc64ca,0x8939945948ecce36,0x552e00410220236b,0x44044dc006115705,0x5113627238000000,0xa600a00540540540]:=by decide +kernel
theorem a10:Q 80 [0x1386182a2b1,0x810bedb624001060,0x2bf45bed62bfc3,0x6439d91ff646bd10,0xb907ac534837b903,0xdadd9c37c7dc69fd,0x5a2802a00037bbdd,0xea3ee0d7c3df867f,0x5591ff068,0x59040fb80301681,0x7028e451187bc028,0xc4c3200a010c8640,0x2ce088000ac2a196,0x40ac0a079c0003c3,0x9e0041ea9a39129a,0x237e318d13517170,0x32ce2190cb235e0,0xd6516191e76e71df,0x640000298e3a848d,0xb924a760d3f8e443,0xae06270e7e153251,0x202a02c003415c,0x71c2516c8984a51,0x6d969822111bf449,0x737e301b74201906,0x51d6c06a38c61229,0x188845289145148c]:=by decide +kernel
theorem a11:Q 88 [0x493092672,0x712fc00924924f48,0x92dcd6a04917a924,0x252889049aa42076,0x408284688088c8eb,0xe449386086257c34,0x277b891f4eb8b3f0,0xf083e1cfc092bd6c,0x42980dee49e47eec,0xe1fe38e3024708c0,0x3e008fd108841603,0xc11000000000005,0xd0010054820820,0x954928484a800000,0x2a000a8208208208,0xb48a2fecfa1008ac,0x46e00010600011f4,0x5ded68913a33be88,0x7ba237e88246f5b8,0x480dee45f6b21f0e,0xf1b7442244e892e5,0x7c0043e8403228a2,0x9188a28a51009188,0xc4422c846844d119]:=by decide +kernel
theorem a12:Q 96 [0xa9f064a2,0x4449124b7bdaf865,0x3e12e50e52f9bca6,0x944c8526c00009f,0xf04400056150cb21,0x502828f0000c2a00,0x5704d1c894f18c63,0x1a26a2686432c801,0x5143219068a0d671,0xa947b73943b2000,0x12a6c9444c889ff,0xc00810c04980ab0,0x1495281818d23512,0x40936c32da298dc9,0x2512277453c10009,0x5c11bba42f3d84cf,0x2d71d9e08b8f38cb,0xc0646cf0c8000925,0x6e4adc89124be4da,0xc9abf2443db9c63c,0x9f49064509de12d9,0xea49148568513124,0x2249d4883c96f726,0xd64f0c926f1df187]:=by decide +kernel
theorem a13:Q 104 [0x4826d02e186,0x3b4b9d026d02e7,0x70c00689d68ae326,0x5c5be4ca8928b26a,0x476671b2e2c7d800,0xab25ae00142ac,0xb8c1678005a30171,0xd1c3163a2881512,0xbf0c80cb20d02814,0x549251249216209d,0x454e4ee8a603a059,0xecb5ce1c12f856e1,0x5e11f0192090d924,0x9260db3f46400024,0x4dac9e19224e4957,0xbf784393e920924c,0x24adc9c55f002492,0x5224b735a8204a92,0x8494f937ad6a889,0x8724a264025508d0,0x49a20a14f25b249a,0x609ab8270596db24,0x9e272b20b6c989d,0x2190da52e4cf34c1,0x382ed8a795c6e572,0xaae195186546571a,0xa8c30c32b9557364,0xbf86048549340003,0x219c084c2a150a85,0x4a9ca78a7249e94b,0xdadd9c47c27ca3c1]:=by decide +kernel
theorem a14:Q 112 [0x82942642940b84,0x340a824ad02c2642,0xa152a87292a854aa,0x188c354ba5b5e5d4,0xb0dc5ff2973a2110,0x485db74131145668,0xa942240b11351451,0x988a28a2b34492,0x49451717c1100054,0x2a190a830f0000ae,0x981754d1c317fa3,0x6a268651717002a6,0x864d458642ace215,0xc8640061f125218,0x38020354860354a9,0xc92426d49426d494,0x9242895160317fe0,0x8403444e02b9818e,0x437034992804c488,0xd34976c6edadb567,0x680d515aa032f701,0xdacda2d4d676b369,0x73cae2ecb2ce28b6,0x4b5d942a15201a49,0x3ae97ba48361b2ef,0x42c650b0d55352ca,0x94b12cd42928ea85,0x452184b3d2150a10,0x410d68425428150a,0xd4284b342ad6b29,0xc0005a13168]:=by decide +kernel
theorem a15:Q 120 [0x484c9268,0xe80e411d25d743a0,0x519b5cae526d18ba,0x9777423f906114d1,0x98a28aa8a6e228b0,0x8a2aa1336194d34d,0x34763b54c7c53453,0x55923b841000225c,0xab875ca4da797241,0xfc9a5202a02a0824,0x82902000000379e7,0x934c7cde1caf2e6d,0x280000028a63e001,0x40a10000a3015429,0x2155409468a00a05,0x280285450283500,0x928918ba02803b68,0xb116d2494a94962,0x494493af2e9128c3,0xd17ba50a48542a46,0x2f144a148550c23b,0x48872455428d50a5,0x2450a150a4ab1e6a,0x184952150930784b,0xbf0c4e83b7800c90,0x28180b304f12068e,0x924e9b6d6edb6d53]:=by decide +kernel
theorem a16:Q 128 [0x42442,0xa00000028037,0x3b9c68e8ca7e79e2,0xffc08001a38000c0,0x6091220470002a00,0x280050001403180,0x280299f88b703,0xb609473cd3b1130c,0xde00919fc50486a9,0x220a4522523ce034,0x80d51e6a12a4864,0x524865f861861860,0x84274c4e59688928,0x988e9b3cd6976b56,0x974976374376327c,0x11000158542a0106,0x6e000185400ae051,0xc894f18c63274414,0x4d0c8659002a2864,0x3201142ace201002,0x466e92465e1229a0,0x28080b1029249290,0xc494062492892266,0x180c64f021809301,0x560292a5c0c69028,0x92049b6196d16c6c]:=by decide +kernel
theorem a17:Q 136 [0x491dc,0x2080120254ac5f54,0xa4dbaf2e485fca52,0x2a02a0824829020,0x369a6934d9c,0xd79daf2f2d280000,0x28a6ce00140a100,0x4c602ab5242aa8,0x128d140a00a050a8,0xa8a050a83574530,0x66f9e53667e6be1,0x5f1235f880922922,0x845220a434f44c5,0x2188950929882c40,0x82c8530a7c09540,0x15028540a150090,0xa02615c131b6d2,0xe341a49a49aa8347,0x28540a00342a0d0,0xa9ab94e06dc9272f,0xbfca6de661e13e0a,0x3574924924942920,0x2a02a8929399cc4d,0xc34f860e12ef5e81]:=by decide +kernel
theorem a18:Q 144 [0x104c7,0x1e0014000000234d,0x34a2f345e68bcd10,0xf7441471e9429240,0x201d529870f2989b,0x8f30ef5da05202a0,0x2a08248290200502,0x800000314da69a4d,0x37f35e6f379ca0e0,0x4d537f002a0,0x5048c004c606e09e,0x472aae04926aa01a,0xd141a0ddc2a02aa,0x8342aae292489810,0x20494a65dbca626,0xe524f3033d202a02,0xa082482912000000,0x3019b4d349a6de,0x6f0e5a4de6000000,0x14d36f068144000,0x502cb64db1a2c8,0x69a0d340140a050a,0x8028541a6c229a33,0x14514d14dc451611,0x4556136196534d34,0x763b545367345355]:=by decide +kernel
theorem a19:Q 152 [0x825240000,0x280000000c0d4ea7,0x1e3a2f3cf3cf3c08,0x78e00010089c,0x9098000034034014,0x28000a02cc0000,0x1649dbc240ac00eb,0xc038f49426924efc,0x9a494dbcde6488bc,0x64b64931277fa63,0x60b2db64874fa5b9,0x5905b64387c4e921,0xb492643092f382e9,0x958ae3704c2676fa,0x1230831d78c4c249,0x27538e7f52f34de7,0x9e107c0a3af4854a,0x25d20004ea94c3a7,0x872f1371e61febb4,0xc820831cf880d94,0x8872e0066c10441c,0x21a0e418406c9400,0x2a0c0a0300320506,0x8360000015001a05,0x10c620555022b155,0x6418d101b0d00d02,0x8a0d028005541a0d]:=by decide +kernel
theorem a20:Q 160 [0x68e88208,0xe8753a9028140ba9,0xb7536ef0c1074244,0x1841364e4e4e0703,0x814da6f26f70c106,0x4924900732112ed8,0x80aa4909a49a494,0xd9351e67e62e4897,0xc0494b424124a44d,0xa4ecac04a5348492,0x7ae77e922610c126,0x8389bb78b71b0030,0x24927be942924913,0xf7e0a8150a4a185,0x288b705850294294,0x90150a84f3cedd4b,0x540618a029525540,0xc10d00d02800d028,0x34080510800d9089,0xd869381b0d929a0,0xd3c737f028341a0d,0xa9a6de00341bdbd,0xdbc1d752a4f5e94d,0xbcde623e0c9123d7,0x2491290c2449129,0xa84cca430979882,0xa4949088280243cf]:=by decide +kernel
theorem a21:Q 168 [0x88402286e48813a,0x905185b88c35232,0xa28a17c80841146d,0x45152a2914663c10,0x1105101142724220,0x808a6c440228a28a,0x28a331f110514507,0xd44884a245108b20,0x22ca301410410442,0xbc1402926d04a08,0x2a054a94b2a88a59,0xcb1415031140ca8b,0x281414a054111251,0x6a9526d04237fc14,0xd4aa552a96540f,0x86a29b49194d92a0,0x1a27fea0a6a2d00d,0x13e7453414a05410,0x16540f8105081504,0x58ea0a594768d45,0x1d1b0535215194d,0x8913f750542a2910,0x113ff81194045362,0x40114514513f7451,0x889a8a27de914494,0x884822c845108b28,0xc360820441f39209,0x140b226e02413091,0x610e1b09449361b2,0x5349849a6324d82a,0x311664b141021028,0x492a960820820820,0x8353ef32661c914f]:=by decide +kernel
theorem a22:Q 176 [0x4a1492,0x2622bc4942943104,0xe28521648a48ad25,0x2082084d369b4df,0xfd04118244fce92,0x820bcd11c59d227,0xa42a50a512e10003,0xb0180c0626e26dd9,0xfd408826c0000500,0x20820a29b45e,0x68a1fa33be082901,0x5041015249475202,0x8005028a00008208,0x26f0cd79a1ba0782,0xa21108844229b48,0x8e4820228a465451,0x43f451450dc14414,0x514da2898d108a2a,0x545129a29668a284,0xe0845908a282e882,0x812223c511b000e,0x24490935016489b,0x9242506a425d2642,0x62ca4821a0581108,0x7e482448400e0241,0x30902c361a494d19,0x4904d24d29930934,0xc649b1188c249341]:=by decide +kernel
theorem a23:Q 184 [0x15a94a92ca241b,0x5906e24a3a945902,0x96ed60834d303f0,0x3e08324924915922,0x33a2beddb0101508,0x820824a6c94da6d,0x364f0e028cfdbddb,0xc4a80820a6d369b7,0x6705248ce9249248,0x202c5149a030189b,0x89b89be1fa810104,0x1690000014000001,0x2815c345e68ca7a,0x28be082884460884,0x5368604045148ca8,0xa2b34514517f2209,0x2898d14b44422818,0x8a253099c898f045,0x908e31a381442011,0x45fc2040605185b8,0x8c3543722cc80848,0xa434450311591b70,0x1b49244579dbc204,0x113c009404104104,0x125369b4d92ecf01]:=by decide +kernel
theorem a24:Q 192 [0x6094e1004046d68,0x8442280a11350070,0x89a380000000000a,0x40150a8548208,0xaad12a49f12a144,0xa8506e77f48221c6,0xdc955a0015060500,0x3091e00a00611dc0,0xd0a854924927e28,0x806a18525d0aa542,0x936ca9c361492813,0x90d46a44c2138a54,0x875106c946f40609,0x1e101404521d108a,0x2a20226c083c11f,0xd1c0000000014000,0x3200b20820c8ee20,0x165a223783608007,0x1070868390626016,0x4a0041aa0d028019,0x2a400000a00142a,0x2b8c2080a85115a2,0xa4110e402ab40029,0xa05028a3b0280c83,0x70cb2d965a144c89,0x65a0045ac1045239,0x103f81d1d103b036,0x23a1d753a8176d60,0x82ed2ec0fbb6b041]:=by decide +kernel
theorem a25:Q 200 [0x69a6,0x104c09276c002010,0x411484bf13af8199,0x37d60014d70694b7,0x1774dfc90a910d20,0x800e880c0626e531,0x2bed7ea0644d70a0,0x9226e49098093540,0x628a424d40449440,0x4500300a0042008a,0x67a20232e097e880,0x8d380292df02db47,0xa8000140298003,0x129c00002052024,0x99f109131c48fff0,0xc9109354062522,0x57c24152427944a2,0x520ddad290190582,0x8820c97e20921803,0x6c1418e0a0d3414,0xca720c4c2610c01c,0xaa10600000299b22,0x496f0282c8039225,0x7c84c2604109020d,0x29609093542628a4]:=by decide +kernel
theorem a26:Q 208 [0x9229229,0x143d3bf65db01015,0x2101041049a49517,0xe7926d7019249312,0xa2f8d80e90c90c98,0x9c0c1743204d41d3,0x9e6166055cac8498,0x483052665603a5b8,0x260838d50fedeede,0x254041069e53fed6,0xa4a1e4a4910d241,0x1498a293680c062,0x83ce627bdafd4080,0x1080229fe8808cb8,0xd1011570056d89,0x4700000000002980,0xc80a800004054049,0x3fe21227b891ffe0,0x1922126a80c4a42,0x415244a444a90959,0x2901922913be76f0,0x8126fa0024010410,0x41049a533d27c9b5,0xc05249226277c50a,0x4910e490a4859228,0x648ad8ad04104109,0xa73a63a4bdafd041]:=by decide +kernel
theorem a27:Q 216 [0x20a502a082,0x214de056815252f4,0x20890aa586a36c04,0xd52a88c054b1494d,0x456180ca4f021891,0x1c05580a4eb7051,0xf481451022236376,0xd6ec3df124924124,0x886904058a2935f0,0x180caa79ccb7f6f7,0xf502a14942943104,0xe2a92488724490b2,0x45244492ffe08208,0x213aa77d7af76f7f,0x4105235285229a49,0x44e4f0180c065320,0x9dbdfd40a42a4434,0x9249472780c06433,0xca63ebb7bfa81920,0x90d264909935effe,0x4e64000020820934,0x9360fcf2482f93ec,0x8ffe190001247272,0x6393924820820820,0x934e0e49c903f27d]:=by decide +kernel
theorem a28:Q 224 [0x8,0x28ab0e00140,0xa10000a30155a921,0x61511568a00a0534,0xa05147621fc0945,0x28349c30c3057fd,0xb12090000159c2aa,0x802baff48f81f3ff,0x4db2f3647fd91af5,0x7f4aef8041493ab7,0xa43a6de7e31f71a7,0xd000f40150001b1b,0xf3dbe87f44fdf3cf,0xf7e19f0b05674b0,0x280000004609d1f,0xdedd155f44fbd179,0xa30fe8c4f0440005,0x61502b0085570000,0xf2a38029c0a39129,0xa2a6e3293a20a313,0x32ce2190cb2e30,0xcb23fe010024aae9,0x24a9e1229a028080,0xa0a05249253f4a42,0xa494bd405d5218e,0x8fbc42ab52492c4a,0xa3c4a542a150b194,0x2c945494fd0aa292,0xa21a5098a29c84f2]:=by decide +kernel
theorem a29:Q 232 [0x1a001e802a00036,0x33eb5e87f4663f3c,0xf163ef42c16dd3b8,0x14000008c4e2713,0x4455d141f45e6895,0xfa3ebbb3aead7e18,0x36c0013aa257f504,0xe967d24fa4da79ba,0x32eaae0a50a493ae,0xad7a4a14906e2854,0x2928ea854760a95d,0xd435ef0a4bc29b85,0x69c61e87d53c14a1,0x4924967e282a1543,0xa4a1483702710b0,0xa49409c56c291308,0x4e42858476adea0a,0x80649a494d000000,0x5000a050a506802c,0x2044a8a9052c8055,0x28005540a0502802,0x8a0506c800702b04,0x1240e93140030165,0xc00001459633c870,0x3f2ac3ca81f2bcd4,0x9c1c165c05b24000,0x140003eb87b745,0x1c3cc78c28f858f]:=by decide +kernel
theorem a30:Q 240 [0x1303a4,0x2a50a40009452413,0xc5ff88df1371e638,0xf56e81181397bc00,0xc00000022bee9,0x6f03e89f3a287e8b,0xcd11bf4414bde95a,0x942900044948faf1,0x79e257c4dc798dbf,0x8d02008213140000,0x180bbe0000017467,0xe81fcbae8a1be798,0xc177c2d912000050,0x63b87b7450bc,0x3cc16f8f18137000,0x5d7000180c124442,0x51c000a8005000a0,0xa02c7810fe0000d,0x5270c30c173f6c,0x482400005b7002aa,0x8adbdd29ed684e9b,0x65e6c96bb201eb9e,0x971ca783a1d6f75b,0xfb5a6de659fe3007]:=by decide +kernel
theorem a31:Q 248 [0x1049084c4a559,0x4b14a94462962981,0x75f41069a633e33,0xc105202a08202a09,0x2848400000628028,0xc5e6fa83b59bc33,0x4dfd75d61e504218,0x317a262000005000,0x86716b47860ddc28,0xf858f1ea2c4e8845,0x9104e8846900a209,0x6096c92d7dd1119e,0x4b04971344968a28,0xf20be51451651659,0x65a26a2ca2cb2dee,0x8828b2ca20a2cb0f,0x94f06db03c5ef91d,0x5cf62760f4cf4dbc,0xc79d24c3e9249285,0x290ba9285485d480,0xa80aec7571e47d78,0x98f137185c77fc71,0x260f880922917fe4,0x242684522f3c2414,0xa424270414950929,0x882adfa004064298,0xebec48c30c1303e0,0x4c24927413e477c9,0x7e88e9bcf3c39f81]:=by decide +kernel
theorem a32:Q 256 [0x995d,0x249244a49280c060,0x30e9e2ff927fa81c,0x13278c09c4800658,0x8041041cf8477,0x48f8164f4942944,0xb848009080c06030,0xe5e23791faed0303,0x238811928c884514,0x5145104125c33820,0xd3492d7dc97e820a,0x8c8ec7e9bec6e71e,0xbde46e98fd249649,0x249406031370e1e2,0xf3917fa810131b82,0x40000000002a1186,0x74d7b5a29b45e689,0xf3a244e88298dd22,0x1a4104004a433c4d,0xc4dc4dc4d90ffa81]:=by decide +kernel
theorem a33:Q 264 [0x81,0x1312000083000000,0xd19fa07f33ba2,0x8bf9e78bff02000c,0xee00000182584c4e,0x50000050,0x501500006802c8c,0xde1900092465f84b,0x23a5202082082093,0x4b13c1393ec05249,0x4773aec66f89df11,0x5e333b0fad7c2774,0xa149226333c4a149,0x43106e42920dc914,0x910a4a09d5384d39,0xc269b6175a726f5d,0xc20c8a48caf1463f,0x4a41054530002082,0x8209277ec1eb3e4,0x933c0600000197c6,0x189db00402082291,0x4e3dc0a4db65f65,0x764f44f3af607257]:=by decide +kernel
theorem a34:Q 272 [0x249a7d2492492,0x41b8a042c42553c5,0x789b869f1a1ca7d,0x7681249053089008,0x209ebbefb3f94b82,0x849b2cb1b913204a,0x698023d041148e44,0x67e0404105a40000,0x1063d16b47,0x860f1c1a38677c0a,0x2d2e8845902b4422,0xa805104b04b6430d,0x1119e4b049693449,0x68b28caca28a2c9a,0x8a28b28b28826a26,0xa2ca2cb223441459,0x65105165a3ca7849,0x234bb3fa7fa6de66,0x1e51e0a49a3d2494,0x89489012248996ff,0x13de26e343c30728,0x7a2740c499fe2024,0x8a484aa8452120a5,0x2252410525490929,0x882e40080c85327f]:=by decide +kernel
theorem a35:R 280 4 (p [0x24824366922,0x8d4ecdfa32020289,0x2020820934933dfc,0xf24fb01922924094,0x41469f6672622981,0x1504cf792a2e4a6c,0x9a8f35f97724ade0,0x2d4ec864124a0410,0x69e5a5fd0646a750,0xf46769f35768f2a7])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u3d4 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35)))))))
end Cp10u3d4
namespace Cp10u3d3
def R:=l2 B p10u3d3 p10u3d4 284 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d3 i n:=d7 Cp10u3d4.safe ok
theorem a0:Q 0 [0x4,0x2aa3b42a41041015,0xa02a542a2837a143,0x39549284c1450000,0xb6000a8be8abb17,0xdf7d15762ccb8ac1,0x4423281510884423,0x2ee1db42a8ba0cee,0x875d411651951a89,0x8d159a2880ca6914,0x8a47df7df7df7df4,0xf6bb3df8c03c1c00,0xacb2c0a00642a,0x17c002854601547,0x232e31a288c630c8,0x143200a2b3efbefb,0xe82d76cf8d9f1b20,0xe6b358ccd623c44,0x78e2ebf4660ae8b3,0x5e38e38ccc66ab55,0xe23391703f02f39e,0x233c446ab04f39e2,0x231188f111e31cf3,0xbb9dcc47888e77a3,0x278588d5623b1be,0xce6237de20bae1b0,0xd90d924d37b21098,0x2be09aa09f01808f,0xdcc92aeb55c6426,0xe3a156980aa0cd75,0x935c4eb643a8cf42,0xad3019313ad90e06,0x4206e03f37b21c0c,0x875b2dc0eb404422,0x11341a8aa0d45902,0xb640fd16647a300a,0x206e8844d02b4550,0xaa3e801a32804960,0x96c86192d525a4d1,0x58f510430d134d4,0x7d44168828d28b2c,0xfa8b26a8d1059051,0x659e51659f5164d1,0x1a20aa0a2cb223d4,0xd34d34d64d67d351,0x67302f64e70b0273,0x413407cd35901705,0xfa6aecc748ac1d75,0x6403c1673d7d3183,0xaccc17e9a3b05826,0xd2cfa6b2d9059007]:=by decide +kernel
theorem a1:Q 8 [0x2aa82d5,0x6556446ae2230af6,0x446fb0a757165531,0x84f8ac06c88d5997,0x15e2ae2caac301b2,0x235719c57caaab65,0x26ca8c163b05f20b,0x1db38b2236716447,0x25e1b99255cac57,0x2b159aeb26b89cac,0xd02726274d027830,0x879a69b6cafaafaa,0xfabb5dcf3ccbaa09,0xeafa9429248542c5,0x25d285250c28550,0x86c771d50a4a152a,0x863a93a1b08f07f4,0x942e94dd350a854e,0xc3ec3ec3ec2bb857,0x73cf32e08e0a4000,0x502800d01042815,0x420034240546cc10,0x14506f000a150681,0x40a01be9befbe9ab,0xb35772ccb9a08012,0x8b06eba11e1d64a6,0xe855d64a702a0228,0xa29d91d2da4ec8e9,0x6d24ea257abd5eaf,0x52ed4f3af181b826,0x8439a6b321e6315b,0x283d75665dcc7ab3,0xa82cd64d39b2cb2c,0xfbefbeaed7749f32,0xf0b027f7d42a1521,0x524a2810e906c360,0xfe8574a6eaa8d4aa,0x9654a58e83ba3525,0x1d06749240bf0fb0,0xfb0fb0fb0aefc732,0xe03e0922922924e2,0x71389d21e4bb292a,0xe649150a4ab9d077,0xc03275a0344ba4ba,0xea256585f455d8be,0xfbe8abb173bc05c1]:=by decide +kernel
theorem a2:Q 16 [0x6371bb0c30c,0x15c13543dc2accdf,0xe046a494c0af1a15,0x542ac88f5a6e2055,0x71c0aa082460ae54,0x2bad02e076d82b82,0x601c130530150030,0x8018542a010a924,0x92a926924e2713bd,0x24d49877e49eef25,0xc934954929924e27,0x13ad24ddc926e619,0x2ae05abad64464ea,0xafbb957127555578,0x9c0b255d693aee49,0xd4975ce4ef49d772,0x4ebadd6e21eb4044,0x2211642a8b2056c8,0x73a2cc8e93c328b2,0xd4437d108b21546,0x502a268151058299,0x2c12d925a4d10589,0xe74750c344164bae,0x746546544d465441,0x6c88d135165911a2,0xcb22344d67145964,0x4689a0b45935968b,0x2c9cd164de5164d6,0x5ecf177bc588f111,0xcb3fcc478dec35dc,0x7b371e2230bf8ffb,0xdb8d5722e230b711,0x9cc4615ea31188e3,0xfc33d46e351b8d46,0xe365db7d23d43a8d,0xc6a3a877debfa8e1,0x6a39df7d853cef88,0xf99677da8d96fb25,0x5255249b492713ad,0x24b7686beb40619e,0x4f2897431c9575ac,0x88c9855c75acf24c,0x2ae39924a64db6e2,0x6dd6930db7bd680f,0x926144e275a496f5,0xa496d13ad2437ad2,0x437827ddc13d6ae7,0x4f2b95d86182b82,0x6a85f8559b6fdc8c,0x2d24a60579502b22,0x3d0ab88559c742ae,0x209180ba10ae842a,0x2ec15c130ae09824,0xa050a8142a02a05,0xa85492495495492,0x71392649a930b7c9,0x3ddebf926e249549,0x29924e2710c93772,0x49b89cc3255c4364,0x464c2a8cf72cf24c,0x2a8cf138864ebb52,0x75ca8b9264ebb927,0x5c9325ed710f6bb5]:=by decide +kernel
theorem a3:Q 24 [0x1534d,0x34d359359119b888,0xc53d911bec51cda4,0xd13f34d15aac88cd,0x5d8ae9571d7549aa,0xc88d5c6715d2aaac,0x167339b27334760b,0xe4da59119a236696,0x79d9e2ef78b51e22,0x39675d88f1bd89bb,0x8dc6e371a2f671ff,0x1fee355c8bccef62,0x35188d4624e2311c,0x7f897a8d46a371a8,0xdc6cb71d23d23a8d,0xc6a3a87a97a879df,0x85a8e77df73be23e,0x23a659d96a365bec,0x954954926d249c4e,0xb492dda26fad0189,0x7934a25dc9f7407a,0xd01a8c90dab8ea59,0xa490daae3cc93693,0x6db9dd6921bb577a,0x901d2486d0a4e775,0xa496f52496d12e86,0xc90dea5d0de7445d,0x4f5aa9d6aaa82d5,0x6556446ae2231276,0x446fb11f56965531,0x88b8ac060b1daabb,0x15d2ab8e55586036,0x446ae2b8ae955562,0xb4982d460b1db348,0x2c76ce2c88d9a591,0x1aaaa4d56556446a,0xe2c88df6c88d5c4c,0x621e2b55971ab88a,0xd5671543dd869366,0x3fd5558ad555b223,0x49877b21ce0b39b2,0xb64460b65b22364,0x46ce2c88d8620e0b,0x1582d46c88c162b0,0x58ac1623666fe55f,0x7723a4715dcc162b,0x5eec16fbdde4bc8,0xe93d870b05b0c171,0xde0b7dc77d8c16fb,0x5a8c16a305bed9e,0x4460b7d82c460b11,0x82df606c4e27087e,0x20e4e81fe306490,0xaa02a02c0ca02e0c,0x938a7b6c4a588707,0x2b138944c27121be,0x4a5168b10d6b66b5,0x6e7421e56e9ce843]:=by decide +kernel
theorem a4:Q 32 [0x153,0x4d34d35535534d78,0x8efab89a09a1334d,0x55554d35ab4aa0eb,0xaaaaab8e2aea33c4,0x75c73cd54d19aa09,0xb48acd54115f2a83,0x8a0cdd4d34e66e20,0xb3416735d82f1371,0x3471cdc59bb3318a,0xcc62b31e28335eb7,0xbd6f6936198f5999,0x8d57a8cc16731a71,0x8f34e60b119a7305,0x82c16730588ce629,0xe0bc4178a4c6fd27,0x1fe6371b0c16c331,0xb0cc6c31198f198f,0xa8731d43eee55d86,0x6361cc7b0ee731f3,0xb8ef85ec38c3a4e1,0x6c351a4e16c351a4,0xe171de9361c77b0e,0x171defb858a382e9,0x39b0c46c311b0c46,0xc38580492493091c,0x7270dfcd09246dc9,0xaed78581680b352,0x80a4e05c24264924,0x924da913acd4ad95,0x8492a49a1233e2fe,0x4ad6a2619ad44c29,0x444e244ff487209e,0x90e813028a3302a4,0x142a0002b02804,0x1a05029a35e15169,0x128140a6814da402,0x28210155a00150a0,0x540a0da09a4210c0,0x28d028a2de050a80,0x180010a8b8854032,0x4d60a20d61a2031c,0x942b0d82c1440038,0x68c210c2b211a9a7,0x3968a3312c141ba8,0xd4d19c845f66b352,0x70361a35908d465c,0x57c6a1502eb48035,0xaeb8ce153691a80,0x884416154590aa20,0xb02b058d3a20b8ef,0xd870ca21119f44c6,0x56880c00d1940a8,0x9a054412d261864b,0x192e86882c0cba3,0x4861a24b46505aed,0x194167344d669465,0x5b2d16513416734,0x65058ed105da7344,0xd66944160b51a268,0x2d13519513513555,0x416ab2ab22357111,0x8c7b2237d8c3ab4b,0x2a98c5fc562ee0b4,0x5aabb15d2a8b78ad,0x5618b3b2235457c5,0x74aaab15a4c16bb0,0x59cd9a4162ae0b39,0x88d9c5911b34b223]:=by decide +kernel
theorem a5:Q 40 [0x4512400884491d12,0x5dab8443b6b25a24,0x92d261159825b211,0x15a77d08cb1da422,0x92064202582494a,0x245148ca89366052,0x32a28b28926a02a2,0xd801440ad10ca21,0x5464a8af5180a325,0x168b49048c37a106,0x6323fc636191b807,0x320d26d26d64a4c5,0xb986303f4ac3f40b,0x6aef1a03a4026304,0x9188bf10c7b81083,0xc93083d2926e0493,0x718c935194937028,0x913a2c926e059abb,0xc6397dc63041c0b3,0x690300000c855921,0xf0c82e93c021506e,0xc006432050283402,0x15640000a1500854,0x2a15459c25d28074,0xa19c68140a010286,0x4df42a2e2150410c,0x9bc84cdd5566e3a9,0xac335555faaaacd3,0x5eaab09ccfa0cd54,0xc6a84d5c4d81ea73,0xd556a88d271fea88,0xf519aae45c85c83f,0x55755557a8cd561b,0xc7bf511ab8aac77,0xd5c5571ab9ee6354,0x56c315aa2b545623,0x55566385ab7315be,0xf7748e2b51aae315,0xa8d5b9ecf903eec5,0x6a8ae63c57735677,0x2ae6315cabcabd27,0x98df6a82ab1588c5,0x6231588c57737512,0x491bd449642e4bb7,0xfd9f0510eccf9288,0xc9448a24b74925a4,0xc96ed0c12d9c4b61,0xa74f7ebbec74125b,0xb432494a225a2897,0xea27598144b3d92c,0x96ca24ea80a4b1ac,0x92c30c96192585,0x51f7d4550d1258eb,0xa30124926d26d249,0xc4ef49352641f927,0xbb207241cc926936,0x9333e49387ff7a49,0xb8264838c649a4a4,0xc9b730c9782f8860,0x39993adbee040609,0x3adb7bde930e0498,0x724c93497e93ae04,0x963ee4b649d702fd,0xf718c877bc63498e,0x7e05820edb0c3067,0x14d91ef0cc8e93f0,0x215c6ec30c05c430,0x83c08570f38c19cc,0x8177a01c93cab24b,0x670f71ec038f619c,0x68140a01028659f4,0x2a2e2150410cb223]:=by decide +kernel
theorem a6:Q 48 [0x10aa8ed0a90,0x410412a054a85452,0xdf428672a151524a,0x121542800005b000,0x5410410410410451,0x6f1495c57ec08844,0xb5d125cbb880b3d1,0x8088865192a06a3,0x8c68845145228a29,0x14514892e4bc8bed,0x64b2c725e0b92c59,0xc9650e82940a8210,0x4d400d5a0549084c,0x5b528a8b52e01a9,0x60a6a51182a16266,0x62afd7df7dd7dd7d,0xd457c9fc93f50700,0x2b2cb028002ac,0x95f82b7000a15180,0x21a3919718d14462,0xaf0c8143201a2834,0xacc97913dac7df8,0x60b15764a9d92776,0x7d01108845900345,0x902b64a7d1664749,0xe1945906a252e884,0x59051e8ca0544d02,0xa26305325825b24b,0x287441609fd1d430,0xc969325d73a32a32,0xa26a32a20b0588d1,0x65965a2cb2a344d6,0x4e68b2c93ba2cb3e,0x345964e68b2c9cd1,0x64d6580c060b01b2,0x365460371a8c9bd,0x951cef933b2e3640,0x6b325f5980c163b0,0x1ccbacf160325794,0xa7430182d460324f,0x59dec071fe7bae70,0x5a8c163b05a8c163,0xb0588d96cf8d951b,0x2cb64e6ae2ae2135,0x4d5456aab8faae2a,0x9acd5584ed669cd5,0xc5511aae35446ae2,0x8309aaaaaa9ad555,0xaa6b24723f355355,0xc4d81aa2b1590f9a,0x2357157155c6adac,0x170b5446cbec56a3,0x65f6a88d951aa233,0x1aa2b15b2ab2a8ae,0xe6ae36ae46e93655,0x6526c88d555b20b6,0x4160ba4f059cd507,0x16446c88d911b223]:=by decide +kernel
theorem a7:Q 56 [0x347c199,0xfb21900004a28975,0x274948992f337b5c,0xcf8cf86f993e0840,0x608483001ec006b,0x4b82ab1a02264012,0x134d8d1e8f47befa,0x65c4f3831f00808,0x84422c8651640ad9,0x32f45991d2786515,0x41a8993a211640ad,0x1940a89a054550a9,0x2c12d90c344160c7,0xd1d430c96a92d268,0xb2882d946546544d,0x46545995165965a2,0xcb2a344d64e68b2c,0xb2d165945964468a,0xace28aace28b2688,0xc862ca28a28ac535,0x167314c5c514a65e,0xe6ab2ca696b9b2e2,0xcd14d64afce7e91f,0xdac83f867318f29f,0x26f398269879a6b3,0x21e0b35941ebab32,0xee0bd59d4166b269,0xcd935964d45a2c8d,0xed640fc3858c3d27,0x933c2fd8582008a1,0x8bc24c3d4860e191,0x3280a81a82b242e,0xf8a4a8935167c494,0x493a915b9325e497,0xf936b2667c917f29,0x725f03138bdf090f,0x26003064902a0292,0x152ef18625138944,0xecb6cb092f05ce30,0x3c7ff8605dc147a1,0x50a1041040d40542,0x8150a00685028a14,0xa8550902a1400000,0x180010c55d8be8ab,0xb37862aec5997341]:=by decide +kernel
theorem a8:Q 64 [0xd50669a6,0x9ac8acebd9c4dc59,0x199a8b34e9cd3416,0x8329e2533582ce65,0x3a77d75059cfa4f9,0xd4660b19eb67e0b3,0x4178e20b39e2eb34,0x76c88cde59399aa3,0x69eac763b1d8ed46,0xe339719a2c7671e3,0xb1de2ce1e074eed3,0x69a8cdfc6767ea31,0xd9cf9759bba8d428,0x548549225484268d,0xbd0a494e2b0d4aa3,0x4d4a1921a929220d,0x9a398ba8a1213f42,0x66ae13b584e67c71,0xc4dc43c35c260c36,0x786e649572b0dcac,0x566bac9ae274d740,0x9c989d3409e0cc3e,0x69a69b486154d3d5,0xb5ab9ee37e25e20e,0x19eafaa83008a1b7,0xc24d9d490486c521,0x5a1524892867e60f,0x304d25216440aa02,0xa02a02ba93a4c979,0x36b278648db926be,0x1fe18fb2bb0c3057,0x4d53570a8acd3f0,0x215c6e555c32a301,0x704d55d854078e07,0x1aa8c30177a01c13,0xcaaa66e5ff82ba10,0xe842a49a0502804,0xa190c8555c42a2e,0x2150410aab8a4000,0x5028000a1042815,0x420042a40546cc10,0x1452df0050150681,0x40a00208208209a3,0x5e6d32f26fb82200,0x2b028540a19641a,0x380050a85704c047,0x232e31a26a268c63,0x28a0034320d0cab,0x8b3e923dac85f860,0xb1a76439d932f641]:=by decide +kernel
theorem a9:Q 72 [0x10a850820,0x84b4206a140a8506,0xa14259a156355480,0x21000005e45c871,0x7995362f2d599716,0x9821a05830c0534f,0x9d0908164c30854c,0x2c371b0d24924d35,0x4d19d8d17917914f,0x7cf7c31796ae33ab,0x48a29ec5947628ec,0x1629a2317194f5e5,0x1d8af394534f1cde,0x45d99eda62b4e514,0xeff53b73793ddee5,0x1dca3b05b2d4739f,0x2b2c1729a2397937,0x9059d7b2ce5d0a85,0x4a14942a148f5e29,0xa854309e7a845c5,0x4a85241728fe426f,0x2a18636a18542a18,0x46691ee490ebca85,0x42a14a490a8506d4,0x24c36f2d424a90ab,0x64249d3c271e0502,0xa000140a00a00144,0x22102814d3981451,0xd8058140a68cc422,0xe211ec0a68ec0a05,0x84402a84535a954a,0x14a201516c0a0502,0xabcb0280050a8142,0xc538782c1641000,0xe5a31e3881590836,0x51f8019b8b968b88,0x5c142a6e321419a,0xc4003968835342b2,0x185b8131841cc842,0xa006106aecc20c00,0xa8142a0a683a7749,0xa85080aa50a514e,0xfc202a350a85080a,0xa50a5180aad029ac,0xb568a3300b42814d,0x19ab45e506d06d0b,0x8258156a05028ac,0xb0280f9605000a68,0xcc2a05073e29bfc9,0x582c9358692d13b,0x72613ac360b28fe4,0x85b86930984eb219,0xaeb7b9a8a3324170,0x527537990ea339ac,0xd4925926ea4eb212,0x68735275b6f73526,0x13ace49d49d75b3f]:=by decide +kernel
theorem a10:Q 80 [0x42dc56401c84c263,0xa7ff152558a92aca,0x9c34d2616c986a84,0xc2606d426127dee9,0x24f3c90eebf9e486,0x9b3d779da1afc829,0x6d2490a8575d3ff,0x49429286142a8436,0x3b88b69250a95431,0xd4a5aa06d06e2ae9,0xb0d520f143cc3cc2,0x9b84f3e1bcf0c799,0x7e418138ac9269a4,0x3654f2b15cac564d,0x34c68a4cd21d34c1,0x3db2bcabcabcdd7a,0x6cf1de6a85faa0c2,0x2c23b165118a68a6,0x8b08b286ed84d86d,0x84d84d94d94d3e7b,0x79e79e4667ee33cc,0xf3bf79f208a2ca28,0xa28a29ad167ee68a,0x688c5e65218a28a2,0x9acd54dc45358a28,0xa23118baa4c86ab4,0x58b28cc567bf29b8,0xca3b158a2f28b371,0x15e304342b012091,0x2d95390904826126,0x38692ac34984c949,0x35526126a2493cf3,0xcf293bbf49a6cedd,0xe6930b7e79b6d36d,0x1aaaaa69f7ab6ab,0x68a1331daa9a7cea,0x9acb2aabcf3cf3b7,0xe9b65ce788c2bf9a,0x50a854a1492261f7,0xa4836858aa161aa1,0x469a94b12cd28529,0x128a2879877de1e6,0x14dc3cb09f997e69]:=by decide +kernel
theorem a11:Q 88 [0x410d02,0xc0482448654e4241,0x2090498e1a49a692,0xac349849b0d264a8,0xca7c26124f3cf3ca,0x4c149a6f35de7cf2,0x930efc11000542a1,0x902844f002b82600,0x6754d1c8da89a321,0xf835194f0032ae20,0x50a8655c40ac8641,0xacf3cf377e9b05bc,0xd93af6439d904009,0x227a49223848a680,0xa0202baaa6924942,0x93a92853aa42a129,0x2939934f3989b8f3,0x874e1bf3ce81c301,0x90fe0434109c0558,0xb31b80a94a4c022,0x236356d8d5b41c8e,0x421b92ee1c3cc1cf,0x89e700804b0882c0,0xd10581510583516,0x42a8a17a2b300346,0x502b442348dd7479,0xa92de62864b3d86,0x1a2107d1a4979ae8,0xf24b49a20b05bcd1,0x9416a34416882d10,0x582d4689a0ba5105,0xa32a2c9acb45905f,0x2882d1a516516516,0x69a51641682e0491,0x242f8a29109e0364,0xb5780d24424d5287,0xe126a8439249aa92,0x284eaa45228a479a,0x90932125b5212549,0xa9cc51490c881e0,0xc16083e20c00c30,0x18610dc3510d4050,0x49b00a0937015dcb,0x80960901e600a00,0x180030290001405,0x4000160054040714,0x596564564762a2d9,0x15a0b9b88a0ca81f,0x28ac8ec5459a29b4,0x8a09ec565a62ccf5,0x407d413dc4d965ca,0x3b1d9b29bc8ccd39,0xb2a334119b223641]:=by decide +kernel
theorem a12:Q 96 [0x10,0xa854a14922623fa4,0x836858aa161aa146,0x9a836a2351a92912,0x8a286987b1e1a614,0xd96f9622ebb86942,0xa14208212d081a85,0x2a141a8508d4b1a,0xa841300014000016,0x917b3c5a4c69b01f,0x2d55d8b4c10d02c1,0x86029a8ee84840b2,0x6180aa6161b8d869,0x249269aa6666370b,0x48b48a8de7b7980f,0x96ae2bd349201309,0x48ce09c538150090,0xac26a64924930990,0x992444f84a249266,0xe750bee726d0bde7,0x843d009233a49209,0x4a924ea4924ea488,0xea24836914d01404,0x57551bc4a4e6731,0x37109e22f87fcf3c,0x9c164934d21b2a7,0x9582e355cac164d3,0x1b15d0984cd21d53,0x9a6c082082082083,0xbaef3579543de086,0x8868c31a05c68160,0x930d68171b21d31b,0x21c6c849849b21c6,0xc9721fc971bad579,0x5795515d2770e83e,0xf3030000a0501515,0xa2b8541a1902ec00,0x142a02a150a8340a,0x142a193405724f,0x2a03450df4a318c0,0xad1341a8ca056050,0x69b881457c815854,0xa0306ab88345623]:=by decide +kernel
theorem a13:Q 104 [0x98a68a28aa8a2a4f,0x8a2aaaaa2cb29a69,0xa6a4bb28b459a2aa,0x2d34d34f5ba6e9a7,0x9e44629e8542a42a,0x4945124fa0da149b,0x62a9542a34d4a596,0xc4a54a449d0d86d2,0x4a1a61c878698537,0xd3cf227ebb42a14,0x2082082140a8502a,0x142a850a542a920a,0xa800010816d00016,0x91721c5a4d4d8b48,0xbc9abb411a054108,0x2014d49756815242,0x82142a372a8d4a4,0x829ba5962671a95a,0x55a5548fd7874d2a,0xf2ae33c2dc56401c,0x8ec51dc8f7552558,0xa92ac2dc34d25d26,0x1a8870974981b51d,0x84ba8fe89a6921e6,0x3d3490d36f379da2,0x6f48308b08ec5944,0x62da29a2c22ca1bb,0x4066c36c26c2696c,0xd94db51de9a69a46,0x690e3379bcde7482,0x28b28a28a28a6b45,0xa439a29a23169948,0x628a28a6b3453691,0x75628a288c462ea4,0x321aad172ca2b951,0xbcda651deaab145a,0x5166d22b11db69b6,0x80d5555351fd5555,0xb450998ed54d4775,0x4d64d555a69a6979,0xa6d4739e23127a69]:=by decide +kernel
theorem a14:Q 112 [0x4925,0xf4a9bd0152a6f40,0x50101524924836a2,0x4920dc5120dc894a,0x6283ca626e3ce3cc,0x67d7681c20c064ff,0x420c48c0588dc059,0x8dc05509251034cb,0x4bb49560291484f7,0x25bcc3cc3cc0cb80,0x4261334262b55554,0xd4ef5537d509aa13,0x31a5faa6a57aa6b2,0x6a2d945e2aab4d34,0xd2f34dbcde62318f,0xa4142a1528524898,0x9df12a6f42c550b2,0x137150a34d4935e2,0x361a924b79229106,0xe18a9a4269cf4d21,0x34dbcde62febb841,0x42a09a4925894df8,0x91a858ca161a8549,0x35d4a2c5110d284c,0x532b4871534a0d33,0xe9a5e69b41bcc5dd,0x7628285428410420,0x4c206a140a8506a1,0x42352c6aa104c000,0x5000145b680ad2aa,0x63ab498d368379aa,0xbb141411a0541044,0x25fc0a102a496e94,0x114351361aa542cb,0x118a588a59cb1534,0xd34eaf3d5e7abcc5,0x9d7748304340b061,0x80a6a57e12102c98,0x9c05d30b0dc69a6b,0x869289269ba692e9,0x4dc6e5695695529d,0x26f379bcd515fa41]:=by decide +kernel
theorem a15:Q 120 [0x854a,0xa492589537890a85,0x42a16328586a150a,0x90aa282a559ea28a,0x28b20410410414da,0x6d069be1fa083009,0x22914be056bbc010,0x1aa432490d909354,0x8a28a1e9df099098,0x93f213492a4e4d24,0xa6d0bcf5c91c74a1,0x490a854898a5f128,0x52154308ed288271,0x550a3542949142a9,0xbd0b1586a8618a42,0xa190aa69a6909a6c,0x279fe84e79e36ebb,0x84192d9243219312,0xa4f9580e360b2db6,0x4864369ae4d2dcaa,0xb8c061b6c8643262,0x7032182db026a0e9,0xcf21c2c09e09aa6b,0x8684e9266060a13c,0x8726d5e4b9580e36,0x538d041c1309a8f8,0x104340b06063c680,0x71a0591270d56660,0x5831aa8c6804d040,0xa6c842b061ae066b,0x8d1ac34d4c786e14,0x9971a688e1a6d249,0x381929b90f8d92e5,0x703a5371a0838d34,0xe682942642940b84,0x340a824ad02c1215,0xa9543949542a550,0xc261aa5d2a7fa57a,0x964b8d9525e9a69a,0x75517d6f1d07cefc,0x241328170c0d31a,0x8be541b816052492,0x6502e181b950ae34,0xa490c2b86b55195,0x275275b5131a7ba5,0x3932e14936519e34,0xd1192698e9449c63,0x44566348fc6a32e5,0x6d55e57536e355a7,0x1a6339e08802b0a8,0x185400a1e106150,0xaeb401913718d1b5,0x1598c9fe110c8342,0xa056516190c9a3b0,0x2b20534d34bcd360,0xb7982de60b1a7a41]:=by decide +kernel
theorem a16:Q 128 [0x21,0x861199b0384d3dca,0xacfa9ba8ccd1dc23,0x3853709a43942729,0xe13819a3b846708c,0xc869b3daafeaabd5,0x367b85263355ea33,0x8476aafaeacb85a6,0x9354f21dec9048c3,0xc5302924e186195,0x2551f13ad26dc49a,0x49b6a25327138a64,0x8bb6571a08208208,0x39aef366efd91ef4,0x9f30582c92130984,0xc54782c549b60a4d,0xb1542c1642d936c2,0x6d8a13098a3b2ff1,0x444820820820820e,0x83bcc877be3cfeba,0x1108acc00d101855,0x10e874b6006eaaed,0xa8841134d4514514,0x56689a8d0fa26a2c,0xa2b334768b28aaa5,0x44104105369b4da6,0xd369ba1f0c104b65,0xb3406b30198cb65b,0x2ddaa7f696c8683b,0x4d319ab3347743e6,0xcb03b4104105369b,0x4da6f87c304142a0,0xda4924ebaa7e9295,0xb0b68586a1506d2,0x9437128545147624,0x8104104104b69b2d,0xa6f87e820a150a10,0x41085b081a8512a1,0x41a8541349126daa,0xd400000a00840208,0x20820da9b2da6ede,0x1820e00000015854,0xb94dd1a1f,0xc30c19c6800d1432,0xa150410414da6c,0x169b05f0c105369b]:=by decide +kernel
theorem a17:Q 136 [0x111060115d,0xf420c484506d22a5,0x88dc85889a148118,0x8cc8c9760102815c,0x375e6edc3bab9eef,0xa08324d61b24861a,0x4b4575c9560249b2,0x59ac4dc921869309,0x560249b259acd643,0xa8ce6badec94992d,0x73c905260c21ea9b,0x9ac8612613aea4eb,0x25252735241d4965,0x276df2585964b61c,0x4960b87b275d666,0x4b2083043416e044,0x1268161b171e0256,0xdc904a0c0b0d8692,0x634569c9b64a6acf,0x9309360a8c95129c,0x94934d4592682082,0xa4de6b2eace9320,0xf42a1528524898b8,0xf128615bf42aa6f4,0x2cb50b0d8523525a,0xf88d86a3628a4883,0x64a04104104109a6,0xd369b99ff4104049,0x6dd1291a80a840a4,0xa481524b5e925057,0x524a3ab277680c06,0x31e7163c7ffd411,0xa05410442d3c0a10,0x2a0941000d4a8d86,0xa26c94d8a4aa2325,0x42a2810410754dea,0xf3d561f05fd04182,0x1a0580904814d59f,0x42420580974902a1,0xd37170d46586926,0xca4c14988c951849,0xa49a08208243e1da,0xf357f55fb7d04192,0x6b0d92430d25a2b2,0xe4eb0124d92cd626,0xe490c58f26121380,0x926c966b3590ea33,0x9aeab0e4a4c96afe,0x48293061ef54d930,0x9d526ab275929293,0x259ec965276df0f7,0xb4c96aef012582e,0x1ec9d7556f259041]:=by decide +kernel
theorem a18:Q 144 [0x100705104104,0xd96d7fc405b3717,0x512c2d8360b212e,0x926daa0028000a00,0x418041b6d60834d3,0x3df3df6fa0838000,0x5615000015000,0xa154687f0c30671a,0x345000a1504104,0x1a69e7905dac1041,0x50410425c21a053,0x716824820f086841,0xa5a4351a68ed2349,0x90d46e34d041041a,0x693dcf79ed760820,0x8302715915934d22,0xfbc5764792ae562b,0x8d1643713a1b8d86,0xaf7ae3cd34d34c13,0xc0820820829b4da6,0xd36accf820a50a48,0x542a44c5f7892861,0x42a861c528827142,0xa15e75bf5155154a,0x9bd4b1586c151b14,0x44a04104109a6c26,0x9b4da6f87e820c22,0x9a3b16516d14dc45,0x845b45b4b708b29b,0x69a6e38aefacf9a6,0x9a6394104104d7c3,0xbc779dc3e67820a2,0x111822115ef83120,0x228c44d45159e455,0x25131a28a2bbf222,0x1188a253119c8c95,0x1c53471a11640208,0x2092de64bbbf25ae,0xb92c85c00924bde9,0x2f384a9bd0152a6f,0x4058124924886924,0xa28a48eab6030180,0xc4dc4dc4dccffa81]:=by decide +kernel
theorem a19:Q 152 [0x51d8b03345345,0x94563734534662ea,0xcd19c2c5e68cc581,0xcb33167bcd55a0ea,0x3e1165142753098c,0xc5d5ca698f1c4d81,0x9a3b62734d617347,0x65361f9717b13861,0x82b85048c15ca8d9,0x5576d8609e3704c1,0x4c00150280150682,0x820820d34b3cb24,0x3e08290000003205,0x28a8b082080a854,0x28a924210c0a8860,0x140a28ec0140a05,0x410410413693585,0xc16bb04184d70c23,0x3845855855845855,0x85586d86d09c30b0,0x7aff8aa8aa8a0838,0xdac1069a79e4105d,0x884566006880c2a,0x88743a5b00375576,0xd44307a089a6a28a,0x28a2b344d4687d13,0x51651599a3b45945,0x548820820d34f3cd,0xe95e876b0410041,0x3060f0a5014b00a1,0xb02b04d89080000,0x14008146d6082,0x8d28f28cf7a3e804,0xb65b3406b30198cb,0x65b2ddac0f696d7f,0xc8683b4d319ab334,0x7743e6cb6820820d,0x34d2bd2bdaed6082,0x8541b49249d7581d,0x252a1616dd2dc350,0xa83694a1b8ea8545,0x1476248104b76b04,0x1a692dcf7dafd041]:=by decide +kernel
theorem a20:Q 160 [0x924d5e126a7095,0x37a02a54de80b024,0x9248869248c51491,0xd56a30180c065339,0x8d2f6bf5020d06c1,0x4340a8869f24d00,0x9268166b1a5e6a0d,0x86ea3308337164a4,0xc1a49a93a4026830,0x48420c904830864e,0xa0586c34d261269a,0x49b2524a70d24134,0x934a76df25347688,0xae0249b2524d0412,0x4d36988385b90410,0x20e0a0d8d1e0d85b,0x63ccfe0c70b7212,0xcee210c93610c008,0x302802829814320d,0x41041a6965f6373,0x191fa150a9249131,0xa3e215430b43a155,0x37a1604d0b0d8524,0x99be486a3628a592,0x20dc46820820820d,0x34b2bb17dafd0414,0x2a142082199fc250,0xa144a8506a140a6a,0x490d15a001400050,0x2800820820826d26,0xb27e07fa08285428,0x4104216c206a141a,0x8512a140a6a49081,0xb485000a00140028,0x14104104104da4d9,0xefb576082924cee8,0x242a42a499bd24a2,0x84405455a825257,0x5229d48c06333c06,0x53191c8bfd068360,0x821a054432f92680,0x49340b358caf3506,0xc375198419ac9e4a,0x4c1a49a93a402683,0x48632392090644c,0x9d40a4c24d31e249,0xb2524a68ca49a53b,0x6f929a3b458fe024,0x9b2524d04124d369]:=by decide +kernel
theorem a21:Q 168 [0x1a0506814320,0x5068142d41a02028,0x2c04921250800001,0x4000d04104104136,0x936d7cc6bb04142a,0x1526d74928a252a1,0x66a4bd66a8547b4a,0x56612e28a284b889,0x64bac7041987a9f0,0x41a69987a0f92ff4,0x1060b05104184944,0x1a9a73828666a0d9,0xac8492c937510014,0x5006a3504131d,0x4f820d34d07d2f98,0xfd0418d9f0dcc92a,0xe561b9586cd75935,0xc4e5669ac989cacd,0x2f9db1e1334d3404,0x1041041a69e79541,0x3d5f4d6c734d666d,0xcc6682cdd7566b1d,0x27a82f50588cd059,0xac9ac9a0820834d3,0xa3b5f85813c2fd81,0x38ac9269a0b1afe2,0xbb23c9572b15c68b,0x26274871b0d6af68,0xf9a690e9a6c68208,0x20820d34f3cab6b0,0x4149242a1522635f,0xc50a50a154294921,0x4a16a76875155155,0xaa6f52c361b0550,0x9b145104c1041069,0xa426d6fcf36bf410,0x401040116af44044,0xdc00611570551136,0x27238000000a600a,0x14054054004104,0x146947945a7d1247]:=by decide +kernel
theorem a22:Q 176 [0x4826d02e18600,0x3b5d3d026d02e770,0xc00689d68ae3265c,0xe8e4ca8928b26a47,0x6671b2e727c2d2f8,0xb3de2b9f9ed57c57,0x980c93dbdc1c0000,0x559737000a1565c,0x61cbc002d180b886,0x8e19c9d1440a8b8f,0x8640659068140a2b,0x341ec4f3deaae9b0,0x5bcd9f1b254ec93b,0x8a2cb2b22b23b151,0x6c8adc5cd198a0ca,0xe1f28ac8ec570734,0x53691413d8acb4cf,0x6dffab7bea09ee26,0x6ca6f273e4d39b2a,0x364a9d9054292861,0x42a86119a5104e2a,0x92850aa14a48942d,0xdedcea2aa24ca961,0xb0d86a16288925b3,0xc1041069a427a7fc,0xf325fe820a4dde12,0x6501526501608124,0x924886a249221a51,0x452457cf0180c065,0x339941f25fea0401,0x86014a0266014216,0x5609b1210000000,0x2800020a353e082,0x8d28f28d07a3e805,0x430b73a15328580b,0x42c350aa18528526,0xdf8b58134924daf2,0x45145244492d8e08,0x20820834d341f6bf,0x25fe820a850a2542,0x8350a0d4284dbe25,0x4056420924860800,0x9b704104104,0x13693683e4bfd041]:=by decide +kernel
theorem a23:Q 184 [0x127df4927d70914,0xd01404057554d249,0x27bf4a42ea49ebd4,0x85d5218ebc3c941f,0x1f3e32bc4dc7994b,0xf8d0aad4924b12f8,0xf12950a8542c650b,0x251527bf42a8a4a8,0x86942628a10c2792,0xe83d06c3e8364f5,0x8f4da0de651f9de2,0x8282940a820887b7,0x815a0549ebd08224,0x2a961a8db05354aa,0x230552c5253515ad,0x7b23cf7eaa9faac,0x3eaf3287f19ec1c3,0x19e9e0431221380,0xab0149d6e0f3e94a,0x8a204446c6edadd9,0xdfe0a0f13de1e5c9,0x6afe1e609ff00000,0x55978f06815945,0x878700602d02eb51,0xc8a233bf81517770,0xc802814321902b2c,0xc97b1fdad5dd360b,0x79b26eecf8d9007b,0x6d59da035456a80d,0xdbc076b368b5359d,0xacdae9f2ca7b2cb3,0x8a2d973765974bec,0x6f4aeace9b65bcd4,0x64dee2e0a150a900,0xd249d75dbd241b0d,0xbb3a16328586aa9a,0x9654a58966a14947,0x542a290c2e5ea1b5,0xf85d7e162f85370b,0xcc97e65dc3c142a1,0x420821ad084a8502,0xa141a850966855ad,0x652000018000b426,0x2d02daf8aeae2cf7,0xca9b15e603997141]:=by decide +kernel
theorem a24:Q 192 [0x4820821a0dc0a,0x850a0bc4a80b2a09,0x5a2a490c054b3000,0xa05000a28141a082,0x820826a679ac3e5,0xcebb04140000000d,0x28142341a020284,0xc254549212502a94,0x28140140a0060d,0x14104104104d4c73,0x5d5cc7e820841681,0xf00000300008c13b,0x3bb03a301e8ad3a2,0x97e8bdba25afa07d,0x3b6bae96dd7400e8,0x4daea05d337a8074,0x96e9ebcb3c19d041,0x411101f0502a500,0xe82504155aa54a59,0x54452ce58a0a8588,0xa96545946eb53ecc,0xf6bd537abcf554f2,0xc7f4f60c800702b0,0x41240e9314003000,0xc00257ff21affca,0xfef2acfca95ef4ee,0x9f00000000a6bfb8,0x340a20030028165b,0x21289269b24a6802,0x8140a68ec0140a1f,0xbc1a698ea7cc76b4,0x9f0cc694ef2ee7e6,0x3f75070440005615,0x2b0287df0000f3e,0x380107aa68e44a68,0xbdb8cf4e89a8ca78,0x196710c86597186,0x5978f06b2fcecbf4,0xaeb2e9b05bcd929f]:=by decide +kernel
theorem a25:Q 200 [0x1289749,0x288f0914d0140405,0x88b69249290c4948,0x62492892264a0f91,0xf1a5e26e3ce1d39,0x93f8d03860343fc0,0x86024c05580a4a97,0x31a46a248126d86,0x5b45b1b050789ef1,0xee4b5cf0f3073e0,0xc7c026c379a6b309,0xe0b34c683d756609,0xc17abff98f5059a0,0xb3593596cb2c9cce,0x60820834d2fcf4bf,0xbf4105249433a29,0xe080108e207dd764,0x37c8578d1f171e27,0x7befbb7c3174a149,0x28a286750a48371d,0x8528528e96d275d5,0x524a16e785a1e15b,0xf8617df5dd9cc1c1,0xfd28524922642bc1,0x50aa185250a507f1,0x16d0b0a4940bc8ad,0x86290a1611dc90a6,0x9982a34104104104,0x269cef9eebe5ffe8,0x20e448c10508f868,0x4e84fd06f99fd6dd,0x4ff26fe7c7c5eea1,0x1d3a2baec2ebb530,0x7536fa83f505e9,0x6bd26ba7bf2ef077]:=by decide +kernel
theorem a26:Q 208 [0x845346628a2,0xaa29b88a2c228aa8,0x4cd86534d34d1d8e,0xe29dfdc5345355c7,0xdc6d6abe1a8ba43a,0x2b9fb8cc14633d10,0x89a0568aa1544220,0x96096c86192d525a,0x4d1115e892d134d4,0x5145145944d45945,0x945945934468aa8b,0x28b2c820820d34f3,0xcc8e27e47e820c63,0x94f14e49233e2dda,0xbd7bd43d13e25cd1,0xc94a31c975284929,0x424b6ea0e855249b,0xbd353a5e7517e911,0xd44799f847a4928b,0x7012492488682492,0x443c924133128530,0x999142184c810180,0xc06283c9a7910e66,0xfea0401022624000,0xa000068afcc1fa,0x29d15dfc9ff90ff4,0x3f8000114e000301,0xa6c4858000000300,0x140640028028063,0x11a9f46d64be1a2,0x9ee8a1ba30ee8fa0,0x1c11000158542a05,0x112e000185400ae0,0x9a39129e318d0fe8,0x9a89a190cb200545,0xc8641a28559c41a,0xcc4fb4fd2baeba6c,0x16f364ebd932f641]:=by decide +kernel
theorem a27:R 216 5 (p [0x246fc37324ab9,0x586e5604e6bac9ae,0x274d72b24c4e90e9,0x19f0df34d34db04c,0x260820820834d3cf,0x2afa08292492490a,0x904ea8c786785301,0xd02c8df8d7f17de2,0x97c8d74673ff86de,0x942924913235e0a8,0x550a4a185288b705,0x850a9429490550a8,0x62fe17d4b548618a,0x14d2a4aa8d09e9f8,0x4dadc269b09e7fa2,0xfde79afaee1064b6,0x4934c1382cb6d920,0x4f13a5b05b64c4e9,0xc86d8b78579a609,0xc174c53cae571a08,0x2082082a4f98f42f,0x75ea9ab820c268b0,0x8b0aa6ab08b0ab0a,0xb08cc870ebaab08c,0xe2bdffc554555504,0x1c7d041a69e79041])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d3 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp10u3d3
namespace Cp10u3d2
def R:=l2 B p10u3d2 p10u3d3 221 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d2 i n:=d7 Cp10u3d3.safe ok
theorem a0:Q 0 [0x562b6,0x18ac16c82d46c88c,0x16fb6446fb0d705b,0xee6bc33d9e416236,0x716186382c560b51,0xb22305b2c568b05f,0x2c88c1623642fdd7,0xf772384f15dcc16f,0xb15bf782f915dcc1,0x6fbdd85bc8c2bd87,0xb05bed870b05f2c,0x38582df6def6305b,0x2df6e9e0b65a8fe6,0xb39a8e560be5f7c,0x82df67374f0588d9,0x72b0588f9e416fb3,0x9ba7b8dc70b71a8c,0x46a3f988ddbfe614,0xea3f9dcf84f88f96,0x588dc1c25d46e351,0xf4dc6f3ea3e44787,0xecb08f84f88f51fc,0xdc6fdea3e5c6ffef,0xb08751fce179351f,0x30bc9bec1fdf9df7,0x2b51fcd97cbee56a,0xb07739e2231188f1,0x11e2ddf3bb9dcc47,0x888e77a30578588d,0x5623b188df6237df,0xbefbeaed76fdef3e,0xe8e03fefb0e30e30,0xc303861b61b61098,0x3bc21b06f871b601,0xcb78c38c38c23319,0xdb0b4ed2dc26b86d,0x86d2dc3082f82786,0xc27084edf7df7df7,0xdf7d5daedfbde7c0,0x5c1571c5d6ae30c2,0x2c22aaaaaae2a8a3,0x35711419d5c5511a,0xb88b08b0aaaab8e3,0x69b69aa9b030181f,0x8aa8a2ab8fb8aef1,0xf7df576bb11bcfe2,0x80c060b59b20364,0x76ca2d9c4078b3a3,0x65660beb301b23b0,0x1b8d9c407b394074,0x301b2d301b83b2ab,0xa1decf6c3058ec77,0x282d939b2a367164,0x47efbefbefabb5de,0x8dfbf47e300f05a7,0xab1d8ec763b39a2c,0xe60ae8b1d8278ec7,0x78b0478181fb4da7,0x7b03719ccce63b39,0x817fbefbefbeaed7,0x7e379f007071c557,0x89cf111e223f7175,0xcac09c472b74701f,0xc415580b9cf11188,0xc47ee2bb11d3882d,0xdf3bb9dcc46bbc7d,0x11838bbb807803c2,0xc47eaad762305574,0xbefd39fcc460bef9]:=by decide +kernel
theorem a1:Q 8 [0x15c7175ab8c30,0x8b08aaaaaaaae228,0xcd5c4520f5715446,0xae2ae388b08b0aaa,0xab8c26bb4db4d54d,0x8d80c6fc55451450,0x4104104104111fc0,0xf11e1fe3ec26c233,0x34d629a29aa9aae2,0x68ee1359b88b08b0,0xaa6aa6c6c565c233,0x544708cd519e2438,0x75d5519c2331f71a,0xf1551546aab8fb8f,0xb8fbefa22f4cefde,0xfdf88202211089a0,0xd45506a2c815b240,0xe8b323d186511ff4,0x4226815a2a855105,0x801a3280192c12d9,0xc325aa4b49a20b0,0x3ee89ec30d134d44,0x16882d195105a2cb,0x2a345935468b2c9c,0xd165951a2cb22345,0x934468b2ae28b2c8,0x8e46e6e2ff6b157e,0x1b7b887c8c2be463,0xdfa9a69a69ac9ac9,0xccd459cc79d939c2,0xc77cd459a3ae69ac,0x8e782f1668e398e0,0x62b1bfd75646dc16,0x73d46bcc633d6660,0xb399a3b059ccd1db,0x2a33596c9cd91a78,0x5b9b8bbdac53f870,0xb10719f1975446a8,0x8d55416ab2ab3eab,0x888c63d911bec61d,0x505911ab8aae356d,0x60b85aa2365f62b5,0x1b3ebefd57111aed,0x9a5474aa088c131a,0xa2b15b2235716415,0x7115dcd5c45fc5dd,0x26cfaa8cd9055a59,0x11aaab67d059cd90,0x417c82c5bc167364,0x46235db223f7d644,0x6082c88e9a555557,0x1aa2331aa2b5457e,0xaaabb98b38aee74a,0xe2bea822b11ab8aa,0xe355e9cc6a8ad862,0xbf55558af1541158,0x8d55598e16adcc56,0xfbddc278ad16a3f9,0xabeb8fd1582a3055,0x9db8dffc55c53f76,0x2bf559d8ac156762,0xbb9ab3b75ff4c6dd,0xe2b05d7e27dd7c51,0xcc6fb1588fdf4562,0x345bff8ac477313f,0x1588c104c6634998,0xd270b0588d860b61,0xaec16738589bb0e1,0x792e25e0ba586230,0x5e29312749b8398d,0xc6c305b0e66635db,0xe90588fb0c4663c,0x5e5e23cc711fbb75,0xf61aecc622ec3a4c,0x6ddec3b9bcbcedbd,0xe1621e20e9385b0e,0x16a3f9a4c670b5db,0xe16a3f9a4e985d2,0xdeebb49d8d874b7b,0xc1bb0e16deefb858,0x7fb0c46ab5db0c47,0xb95b0c474d2c311,0xc2e56e371c2dc6a3,0x11a8d762376ff987,0xba8fe773e1de23a5,0x96237070e751a8d4,0x7d371aed474a8f03,0xd96e384f84f51aed,0xc74cea3a5c6fff13,0xf11efcebb85e4d47,0x4bf3e4df6fce1bec,0xb5da8fe6cba547f3]:=by decide +kernel
theorem a2:Q 16 [0x2d36d559a6bd4d,0x54d54d1ddeca9c53,0x6d359b8ea5b56d54,0xd1d8a1301a8ed19a,0xb8da33b6db4e6235,0x75b7551aa4ee0355,0x5e79e794594fbe7d,0x6b927bcdc6fdfc83,0x9b08ccdc6134866,0xa4cd297d4d84d70c,0x3fc3090e1099bac2,0x4399c2330988e119,0x90e1d75d4678a4f5,0xd4667bd487cf3cf3,0x3b9e79da6c91de61,0xf17fcf233358cc7,0x623c4478947e388c,0xca1c763bc49ff135,0xb4da623277c466a3,0x1de223e79e79bff4,0xdb97f2c1fde7f9a6,0x703198cc679319b,0xae0dd964deab39aa,0xdd633e4664ce3371,0xf19bce664beab257,0x55f303f5c07bce06,0xf6ef9e49f0b24755,0xf301ef6f06f9319b,0xce16e5ff3e58cde7,0xbb1aadcbe0df955,0xf30b23f72f237359,0xac666b11e223c717,0x5cac6645e8b35e38,0xe38ccc66ab55e233,0x71f2071e739e233c,0x4472bf463ed62cfc,0x31370f70d70a7958,0x2ab22739e2231188,0xf111e2ddf3bb9dcc,0x47888e77a31df858,0x8d5623b1bece6237,0xde2eb758c3dac57f,0x8625e1de19e13ee8,0xfeba3830d86c86c9,0x2698272109917e09,0xaa44f21843f0dcc9,0x2aeb55c6426e3a15,0x7190ab8cd75935c4,0xeb643a8cf42a9ae4,0x326275b21d0c847f,0xc75e609c8704e43a,0xd96e09eb55737548,0x5d5b5aaf4e24e1ce,0x18e12e2e229acd14,0x514514d14dc45146,0x62e22a8c51daa231,0x71346788b08cc545,0x8aada68ce135cb09,0xa69a68ec0638e29a,0x28aae2bbc7dc576a,0xbe1aed768b79fc41]:=by decide +kernel
theorem a3:Q 24 [0xdb2b851860ae34,0x635530f0ae370b85,0x48c15c68c685704,0xc4b850a8a23d68a3,0x30a9a23d08a33db5,0xbb5ca8a1527505ce,0x350350a8142a150a,0x8579e79e45660fbb,0x98f2cf798adfbf53,0x75199b8ea6da6da6,0xa4cd2ff2d9acb712,0xfa96ed2dda690cdb,0x5c1f519da735590c,0x47a8cedd6d39eaab,0x21eb439f7d527a90,0xede79e798982f9e9,0xbb0f79f3c85bfa28,0xb2cac8ac88c5c591,0x597b9a3315172977,0xca2b23b14d668a6b,0x2c58973d8acb4cf6,0x33d4b9cd199ee7dc,0xd94d65e2eb94766e,0x2c88e51d8ecd65b2,0x73e79e799e74dd8d,0xe76323f0af7efe41,0x34dd75d6c669cf51,0x99a736f70596fa4d,0x566d293399bcea5a,0xfadecd79ea3334e6,0x93352749b84e93e4,0xd45bc7bccd95778f,0x80f35bbdbdcb3d27,0x4bc7d87a4f978f7c,0xfd6c6f379ea33b1c,0x63a4df9f579a4ec7,0xb8c7d6979d29385,0xeb6349d8d56e5faf,0x363e52763d6949be,0xf5e527cd34a4ec76,0x32c7d9e2ef78b11e,0x223c6f657ee3d988,0xf16232af707bd88e,0xf654e23297119cc4,0x651ea31188f9e79e,0x66dd364def3f9853,0xf20c38c38c30c6e1,0x86d86d2d95fc3086,0xcade1c6d11c3884f,0x1861fe1198ced85a,0x76c37b861b61b4b7,0xc3686c2650e1b09,0xdbcf26b9d7e7935a,0x6c99de612ef3fc83,0xe309acd84d84585,0x5b7162c268ce1c45,0x51c23b571871361b,0xd8ae38553588c586,0xdb553476a9aa9aa9,0x3f8aa8b8f38bd7e3,0xcccd364bef371bcf,0xf20c38c38c308b08,0xb0aa132af5611467,0xc3f8a8b87157187,0x1161161561571c48,0x70aa1356154554d6,0x2aa2e3ce3ce3cceb,0xa6c95de611fe3e41]:=by decide +kernel
theorem a4:Q 32 [0x3678bbde2,0xd47888f1bd9afb8d,0xc6a3c5a2f66e0ee0,0xe23bd9abccef6a33,0x988d4668e2311d34,0xd34bcd36f379fcc3,0xde9061c61c618637,0xc3686ed2d9afc30,0x86ec5c363bb5461b,0xc4278c31b846633b,0x437686ef709ae1b4,0x37696e184b61b098,0x6ccfc276d349aec1,0xe9a4d69b79bcc39d,0x774836e368ecdb4d,0xb45b55b7162da68c,0xedc451ddb8ab8db8,0x9a1bbd8b6aaab518,0xb6eaedb553476a9a,0x335514cdc5569a5,0x1725f4d2f34dbcde,0x6e35dd20da6daab3,0x477a9aa9aa9a3bbd,0x9ab8a6da6b371d4b,0x6adaa9a3b16d018e,0xed55ab8daabb6db4,0xe62357501eaa80cc,0xbd519ab4d34d28b3,0x4f79bcde6f371d33,0xd208ccd6331d88f1,0x11e268f8e23333f1,0xd8ef1337c4d6d369,0x88ccbf1199cc7788,0x8e9a69a5e69b8c7e,0x586faee9a555526a,0xb2ab2235716446ae,0x26332715aacb8d5c,0x59559c5531761a4d,0x97075556caa61ec8,0x8d265fec97b82ce6,0xc82d91182d96c88d,0x911b223671e79e79,0x9c74d96fbcdf61ae,0x8542a44349256a87,0x1264f2150a31f42a,0x218af8ea11718ca1,0x610cd11a2d90e25d,0x10c86910d5aa1888,0x72145b495aa184c8,0x516d177a86284341,0xb81356c21ab79e50,0x6f5fcf2834d96bbc,0xc31dfbedc6dc6db4,0x61356d56d542662,0xe031996e25d571db,0x8aaabc4511db880c,0xb6adaaaaedc45b6d,0xb6db550980e25c06,0x280c554104104104,0x10709de7cf217ebb]:=by decide +kernel
theorem a5:Q 40 [0xd45,0x669a69a0b15a0382,0xcd05e26e269a69a0,0xb1598cd31e2833ff,0xd65bf505ea0bd416,0x73d4660b34d198cc,0x16682c66688c1041,0x5369b4da6f87e82,0xa6d368337534d39,0x9b882cd05e26e269,0xfb9b8b3766631582,0xcd31e28335eb7bd6,0xf6936182f53d731a,0xaf51982ce678e75e,0x69cc162334e60b34,0x16730588ce66fe0b,0xc4178d34d34deba6,0xcb7c9be1626e8542,0xa46a4a150a44c3f7,0x90a854309f7a845c,0x563fa1602d0b2134,0x66a18636a18542a1,0x8466945ac87519a8,0x542a14a490a85427,0x7e74ea196a86290a,0xb6137790a09d3484,0xcf9e9a4269b2d726,0x71275d8140a80005,0x168001a05028340a,0x534e62d14762502,0x814d198145c42d40,0xa6e2c5a101416055,0x8a6b46a35212506,0xa840a29cb8142a0d,0xa1514dbc1a0d3,0x6934f7cda5269b34,0x97cc6bb926b05106,0xb0d1049753d70ac3,0x60b051000e1a3092,0x856423534e72d146,0x625828d4d19c8451,0x9cd66a4e24dd46b2,0x11a9db9c38d42a05,0xd59600d42ba9b38d,0x4d198569a69a4c67,0x9ef2f39e59e49e63,0x11714596594662e3,0x288c5c4162b3c734,0x594efe5818a8b947,0x62eacd14d14f6331,0x6667b699eda7a9db,0x9a7b34e729ccdc65,0x1db2fa669cc16739,0x4763b365a69a6979,0xa6de6f379bcc43d7,0x748233358ce0623c,0x44789d7e388cce9d,0x1673f89cbe26b999,0xc788ce1f1199cce6,0xcbe9baf111d34d34,0xbcd36f379883aee9,0x557ab1d8ec47888,0xf111e26fe3b3771d,0x8edc7888cdbda6d3,0xbdaac466cea3e9f4,0xce63b1188e9a69a7,0x37d374d3cf21febb]:=by decide +kernel
theorem a6:Q 48 [0xb4d,0xb5566e3a9aa9aa9b,0x355a4b8a6da6b37,0x1019aadaa9b0314d,0xd6f768cc063bb556,0xae22347f44fb55b4,0x66aea03d587aab8a,0xb8820820a2f8739e,0xf398fad771fa0829,0x20da95250a350a8d,0x25a291f194b341b4,0x90e92854a854438a,0x4a9668f6836a13d8,0xcd1ec36d3429ec46,0x8867b99cd4968fea,0x186287b4b39aad63,0x3abe3a05c2a39a92,0xf58ceb3354315564,0xb05aa1820820bc7b,0xcde3e79de3d1dc55,0xfd84d84666c0e134,0x866a4cd46fd46668,0xee119c28cf09a434,0x5f099a13819a3b84,0x6708cc87333da2be,0xaabd513d270ea338,0x477aebabe3c2d349,0x9cc877b0410419db,0xcd11d0fc53fd2190,0xc8728b28b2b25343,0x76719712190c5945,0x95064367121a178a,0x4315a64369ea9321,0xaada6cbe390d867b,0x6666431db22b2231,0x71041041041b0f79,0xb77cf38a3fb13e76,0x789cf151e223c717,0xb371b8d478a2f142,0x741fbd88d562355a,0x8ce680e7311bac46,0x820829b4da6d37c,0x3e1820ab8ab89aa9,0xaa8aaaaae22aa6b4,0xd5c451dab8aa2357,0x101e2ed16d571c45,0x45aa1b40f3553553,0x40668ac517114104,0x104105369b4da6c4,0x7c30410d86c37286,0xc6728ec3623971a1,0xacd09e19437286e3,0x728ec363b0deacb6,0x1b8650d8cc665b0d,0xea1bd6f61b69eb2d,0xe1b19ea73a19cf53,0x99ec467b3d820820,0xa6d369b4da6d37c3,0xf4104671b198eda6,0x3b707c5a0f8ce071,0xb81ead05f6681e6b,0x81b838cd5633bdde,0xe5bc673399820820,0xa6d369b4df0fd041]:=by decide +kernel
theorem a7:Q 56 [0x1b,0x3c4e78a8f111e38b,0xd9b8dc623c539d17,0x8a6fa67dec46ab11,0xaad46734b73988c4,0x60820834d3cf36bb,0x5820ab8ab89aa9aa,0xaaaaaa9af14e7155,0x36f6ae2031dab8aa,0x2357101daaaaae38,0x8aaa6ba5f9aa9ad3,0x54d019a2b345c550,0x4111dac1069a79e4,0x47e82086c361b943,0x63394761b11cb8d0,0xd669bf0ca1b94371,0xb94761b1d86f565b,0x4d78650d8cc67a86,0xf50deb7b0db4f596,0xf0d8cf539d0ce7a9,0xccf623d4f6082083,0x4d3cf32aefef6bf4,0x104671b198eda63b,0x707c5a678ce071b8,0x1ead31f6697e6b81,0xb838cd5633bddee5,0xbc6695f33041041a,0x697f77f7b5fa083a,0x8acd34d34162b4b7,0x59a0bc4dc4d34d3,0x4162b319a63c4d45,0xeb2dfa82f505ea0b,0x39ea33059a68ece6,0xb34163334460820,0x834d3cf36bf41041,0x4516534d1591446,0xc9a6e22e22376f34,0x5345645c456a9b88,0xb8ea95e2b2ab2a9a,0x23d466cca0b34d19,0x9a3b644623041041,0xa69e797daec10410,0x4266eaab371d4d61,0x9aaaacd35eaab09a,0x53a0cd54c6a9aae2,0x6c0f539eaab54469,0x37075447a8cd5692,0xe91e8dfaabaaaabd,0x466c3d58686fa88d,0x5c556eb571041041,0xbd779ce3cdbdcc59,0xe1c61c6187116114,0x26a84d29d586149f,0x87116c5c863b5710,0x9e2a8cf1161198a4,0x35426ab546708cd2,0x1d19e1561561418a,0x8315514104104105,0x369b4da6de9fd041]:=by decide +kernel
theorem a8:Q 64 [0x2ad59ce7888c4,0x623c4478b77ceee7,0x73b9e223c63fd57e,0x170b5588d56fb39b,0xece60820834d3cf2,0xe8e03ee8feab8ab8,0x84d535515aaae2a9,0xacd5584d55cd39ab,0x8aa2355c6a88d5c5,0x61355555535aaab,0x54d6a8ea5e6aa6ab,0x89b03159a2b4f734,0x46ae2ae20820834d,0x3cf22318f8718718,0x611611426a84d55d,0x586070aa7c388b62,0xe431dab884f15467,0x88b08a435426a8ce,0x119a9fa93c2ac2ac,0x2d3418a831551556,0x820820834d3cf36,0xbf41045c45c4d54d,0x14515557114534d6,0x2e26b4c5c451d8b8,0x9b888c5098aaaaa9,0xac554d72a8b9aa9a,0x6e269a69a29b8ab8,0x820820820d34f3c8,0x8d760822512a0823,0x40a8502a2151e320,0x683694fd1ec4a8d,0x3d8cc0b28ed0a7b1,0x1816545cd44a8284,0xa85443821ec00d1,0xa6c5254b386a3632,0x6be3a059a3b86a26,0xc64d45a598b8c952,0xcc1041069a75e755,0x3717ff451d8b0336,0x134594531a0d4bcd,0x198bab34670a939a,0x3316072ccc551f35,0x562a8bc2290d43c2,0x683098cc5d59a69b,0x3347669a6be39a3,0xb353be5c5820820d,0x34a83a7f8bbfa28b,0x2aa28a28acaa9ee6,0xe22e3290c51451d8,0xa3b3451711d8a28a,0x28ad564662ecd97c,0x794d94d45ca3b345,0x34462e2082082083,0x4d3cf22dfe8208a2,0x9aa9a28a2aaae26e,0x22e38bacd099a28a,0x2ab88b88a6bc4509,0x8aaaaa9acdc5535c,0xa9de6aa69b89a3b3,0x4d3446288c104104,0x1069a79e446bb041]:=by decide +kernel
theorem a9:Q 72 [0x10528,0x15042080072b0bab,0x40a921098006a515,0x16a5c0352a511829,0xb13395baab7a0d2f,0xf560fd513f53875e,0x75bfd46bc5165959,0x1591d8a8b6456c0e,0x68cc545cabff28ac,0x8ec55f734536062c,0x4b9ec565a67b5efd,0x579f5199ee7dcd94,0xd659cdd669cd951b,0x2bbec9cec702ea0e,0xfee88e9bb1bcc67f,0xc6d3d58ec763b1da,0x8dc6bae33458ed73,0xc763bc5ae3c0e1fd,0xa6d351adf8ce51d4,0x63b39badd6b6ea37,0x2f9674ff7f743f4d,0xb97bcc65de7d6bc1,0x8569e1c45d190c46,0xae213c55c61c6135,0x9ac584d6290d509c,0xed5c611611486a84,0xd58567d63e156156,0x1418aa8aaaaace08,0x20820834d3cf2e6f,0xe8209a6b17136c62,0xe22b2c5c4d118b89,0xa139d9a73145155c,0x7134517515555519,0xaaacaafe6aa69a69,0xa69a2aaae2082082,0x834d3cf2235d820,0xab8ab89a13355555,0x55519aaa9b635711,0x5b2d5c5511ab8a0c,0x26aaaae38aaaacba,0xb79aa9b0354d159a,0xa9aae2ae2082238a,0x7041a69e7911fa08,0x27b59f3dca7b19ca,0xcb3d88e545eb2eac,0xcbfcb23d1cb13f23,0x45cbfbe7b7bacbbc,0x7ca7b198cf53dea7,0xbd6c67bb1eb0b3d8,0xcf539c8ce7a88cf6,0x2391c8e3fc104106,0x9a79e723e05dcdfd,0x4119ac78cc67335,0x8755abfaac6701f0,0x3d1abbc2d5be7703,0x858cd5633b1d8e16,0x3385c2d57c104106,0x9a605e59dcdfd041]:=by decide +kernel
theorem a10:Q 80 [0x944d,0x5eebad4e1d64a6e8,0x55d64a702a0228a2,0x9d91d2da29d91d2d,0xa4924967d34fa53f,0x490e8efd177a67f1,0xff05fc10806697c1,0x906003d800d6970,0x556351320090cb64,0x6859709ae1a3c968,0xfe0edc173867703e,0xe28b2cac8ac8ec54,0x5b22b68737117195,0x9fe51591d8a8b345,0x37117667b159698b,0x33d59df5199eef6c,0xb2e51d8ecd94d118,0xccd39b2a33466336,0x446ce3638175377f,0x74774dd8de76323f,0x1eff1e8c1218b28a,0x28a2b14566714529,0xb27b22cb29ac5e6c,0xac2e68ac8ae339b3,0x7a97a67a37a0f9cc,0xebd81d75ce63ce85,0x42a42a49451333a0,0xd86d97d0ae94dd55,0x328552ca94b1d647,0x4a54a3ac4e924942,0xb1f0b2bc2a4f0a33,0xc274ebfeb9e3ae09,0xe48a48a49389c4e2,0x712c9eeca4ab9924,0x542922e7591f00c9,0xd680d12e92eba895,0x961561c563f1547d,0x17d05c539f157dc7,0x3c11d0a850820820,0x8502a140a8500342,0x852a154260ac8000,0x3000b4557f158d,0xc55173503c539715,0x71cd1c7442328151,0x88442218bddb42a,0x8bac4ee875d41165,0x195328ca8acd1440,0x65348a45227b5775,0xf4c73db0f9ed15c,0xf671e7b5ef1b7037]:=by decide +kernel
theorem a11:Q 88 [0x2adb9c,0xe7888c4623c4478b,0x77ceee77311e2d8e,0x239db5bb37c2c46a,0xb11aadf67311bec4,0x72b95820820d34f3,0xcba3fa082a142a42,0xa4912936fa14929c,0x562a85469a943244,0x6a52441b6af66751,0x12826dce136cf09a,0xab84d29cfdcd7cc9,0xcafc2645e9429248,0x542c5136fa85250c,0x2855086c771d4a14,0xa152a863a93a1b6a,0x765f48269d29ba6a,0x150a942b4f0aa7c2,0x93f09f7c2dae63e5,0x6e43e0df0c26b861,0x1611426a84db3d5c,0x61c61359ae116135,0x8a435427b384766b,0x1611486a84e1359a,0xda7d95e156154d70,0x8ed062a0df1c511a,0xb88b88208208209f,0x3d83bd7ceb90bfa0,0x8228a69a68a28aa9,0xb89b88a6b3426ab3,0x4e628a2ab8e228b8,0xe22ea2aaaaa33371,0xd4672b1b9aa9a6e2,0x68ecd34dc4511ab8,0xe20820820827bf25,0xe737af11fa08308b,0x8ec5944629a29a2,0xc22ca1bb61845b61,0x3613653616976179,0x466d8e6b4e719b5f,0x8cd25cf5cd5cc3ca,0x9d534d34d3553553,0x4d78b5fab89a6b34,0x2669aaaaa9a6b571,0x54d7aeaaaaae38ab,0xa8cf168f60f35534,0x66ae268ec566ab88,0xac46ae3888e29c47,0x6bb9f0cf3cd3cc1c,0xa7c47ee20e088000,0xac0a150286af000a,0x150ae09808e465c6,0x344d44d19a5c0a28,0x1902854322e2cb5,0xbaa3a6fa47a1382c,0xf1d92f765a1d9207]:=by decide +kernel
theorem safe:∀ i t,p10u3d2 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u3d2
namespace Cp10u3d1
def R:=l2 B p10u3d1 p10u3d2 96 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d1 i n:=d7 Cp10u3d2.safe ok
theorem a0:Q 0 [0x1acd66bf5,0x8cdd70319a2d5773,0x558e7e2eb1999b9a,0xfd66b1c7818cd173,0x3c5578bac6666f03,0x347359c7a2cd9cf9,0xd27f195cec6fc6dc,0x6bd09ee73bc4e3cd,0x679e60e60e60e34f,0x3f9dce568b41704,0x104183779affaf78,0x2bfbebf5e4dd793e,0x9fcce1c67dd6eb33,0x7f5f4fa670e32eeb,0x758c78c39e7fccf3,0xe5671e9bf9317fc9,0x9b39b3820820a6d3,0x69b4df0fd04181c0,0xc663319e4c66eb85,0x9ce167317755bac6,0x6eb198b78cccdc67,0xeb99b2d562ceab75,0xc0fd684e79f033cf,0x3e74b7858afaace3,0xd09cf3d13cd1c55c,0x53c679385fcc669b,0xf63b1aacd1d13fe6,0x68e28eab95c2e574,0xd34d306e9b0e70a7,0x4f5dfafd793337c,0x9f4fe670e27eeb75,0x99b89bf4fa670e25,0xeebf5a4fa4ffcc49,0xce3cf3d37f272bc9,0x88fcafe74d34d2f3,0x4dbcde608ebba414,0x5a2e17336588d979,0x311badf62311739b,0xac46eb99887b2d16,0xcbe988dd673459cd,0xd68b1074b73e7d1a,0x4fa2ce3df61fe733,0x8f3e70f7d1877c2f,0x26fb859ccd9d13f2,0x67395b2fe6733676,0x5caf9e79e57fd361,0xcef303f407f5faf2,0x666f9375fcce1c37,0xdd6eb3370d7e9fac,0xe1c33dd618e93e79,0xff30bf9585bfcf27,0x2b0afc9cafe7cf3c,0xf2bde9b0a77981b9,0xdbf20e38aaf139e2,0x23c4472bc5d72b09,0xf11cacd7c25f175a,0xac23ce7888c46233,0x87c421c46ebc41fc,0xc1e7773b988e5788,0x3b88ce3f138f06f0,0x678588e56abc988e,0x56abc9befe673f98,0x8e56fbf99af9a782,0xfdac15f8609e08e0,0x7e06febf5e4ccdf2,0x6eb95bae5605eeb3,0x37027e9face1ce1d,0xd603e93e79e82e82,0xe71e71e02e01f939,0x5e4e57f3f7df7df7,0xd5daed01cedc01c1]:=by decide +kernel
theorem a1:Q 8 [0x871,0x87186181c30db0db,0x84e12f70d977c38,0xda83e5bc61c61c61,0x198ced85a7696e18,0x4676c3696e184afc,0xa7c3613848769ac9,0x9cd65ce6b22f358e,0x38b789b88786b847,0x8138b88a6b345145,0x145345345358a331,0x71154628ed5118b8,0x8b08cc5458aadaa8,0xcf196134d34d1d80,0xca3c5345145c497f,0x12dfc489d5632e2c,0xe25e8b0cfc421e13,0x61199a6b14d14d54,0xd54d1d8ccb5e1359,0xb88b08b0aa6aa68e,0xc565c233544708cc,0x870ebaea33c4adc9,0xfc5d4551aa2e24af,0x88fbe259f3b1bf15,0xf1270ff0bfc41dc0,0x60305acd901b23b6,0x516ce203c5915963,0xaccafd6603647603,0x71b3880f67280e86,0x365a60331f65574,0x3bd82cadc163b1dc,0xa0b6596ca8d911b2,0x23d192790f8f78db,0x8c7a278abe8c3bf4,0x655e0de02ed3d58e,0xc763b1d9cd167345,0x9538eca7c763bc59,0x4bc0ca3da6d3bd94,0x38cc9fce63b65b2c,0xd1c91c85c79c6bc6,0x1cd1c53c9dc9bc19,0xc03ce3c99cd1dd66,0xce6cf2b25f95bae2,0x3ddfde5de5d87c95,0xd87dd649e48ef5e6,0xbef5f2b38f51f89f,0x51f34735f35f23f0,0x41041a69e7934ff4,0x107175e2eb19e233,0xc447888f1237c5d7,0x8fac67eb359178cc,0xd1f17588cd9d17d3,0xc6578913c0cd68b4,0x5e38e271f8fac87c,0x85c662319e2eb199,0x9b9cce67320f19f4,0xc4640e2338704104,0x1a69e7905ff7d7eb,0xc9baf27d3f99c38f,0xfbadd666febe9f4f,0xe63eeeb758f78f39,0xe7fccf3e5671e9bf,0x931dfc98eb9b3820,0x820d34f3cdafd041]:=by decide +kernel
theorem a2:R 16 1 (p [0x1acd,0x6333588f111e2332,0xf7459af1c7135ccc,0x66ab55e2332d72c7,0x2a739e2331188e56,0x5fe46e3fe39e33e2,0xee27e22e1bf2b09f])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d1 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R:=l2 B p10u3d0 p10u3d1 17 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p10u3d0 i n:=d7 Cp10u3d1.safe ok
theorem a0:R 0 1 (p [0x3,0xd7ebc98bfc9bae56,0xeb95bac438bf0ffd,0x3f590f21eeb0ee89,0xcab99f33f2b0de19,0xc2fe4e57931dff39,0x7e15c2784707e0dc,0x1782703e05c07807])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d0 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp10u3d0
theorem close10u3:¬c2 full b4 (b7.s0 10 3):=Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d8
def R:=l2 B p11u2d8 (fun _=>none) 0 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d8 i n:=d7 jb ok
theorem a0:R 0 5 0=true:=by decide +kernel
theorem safe:∀ i t,p11u2d8 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp11u2d8
namespace Cp11u2d7
def R:=l2 B p11u2d7 p11u2d8 5 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d7 i n:=d7 Cp11u2d8.safe ok
theorem a0:Q 0 [0x1092403807]:=by decide +kernel
theorem a1:Q 8 [0x2e,0x5e9649203c0780f]:=by decide +kernel
theorem a2:Q 16 [0x2f4b01e07,0xdb601c0f81fcd817]:=by decide +kernel
theorem a3:Q 24 [0x24]:=by decide +kernel
theorem a4:Q 32 [0x44813827]:=by decide +kernel
theorem a5:Q 40 [0x24]:=by decide +kernel
theorem a6:Q 48 [0xb92a24a2]:=by decide +kernel
theorem a7:R 56 6 0x2524e81f=true:=by decide +kernel
theorem safe:∀ i t,p11u2d7 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp11u2d7
namespace Cp11u2d6
def R:=l2 B p11u2d6 p11u2d7 62 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d6 i n:=d7 Cp11u2d7.safe ok
theorem a0:Q 0 [0x403d200f83401d,0x22626da49b712904]:=by decide +kernel
theorem a1:Q 8 [0x6edb,0x5e81ba4817a5b60,0x9c0fedb204e9603,0xf10179849a601edb]:=by decide +kernel
theorem a2:Q 16 [0x4f08f8906f1b724,0xd3128907f903f256,0xc349346d920bc1be]:=by decide +kernel
theorem a3:Q 24 [0x1366da241,0xba8ea6f51d99bf60,0x2707f003c0be15f2,0xbeb05709e15d047]:=by decide +kernel
theorem a4:Q 32 [0xc19d,0xb7b6da4db61b6c24,0x8265b0d20376d857]:=by decide +kernel
theorem a5:Q 40 [0x9d75249d4,0xe807532c19294c0d,0xd26da8dbf5131037]:=by decide +kernel
theorem a6:Q 48 [0x4a9a138,0x9914db00dedbdb6c,0x1e0c00360df838b6]:=by decide +kernel
theorem a7:Q 56 [0x510879a42,0x606f84a10ea13832,0x49249adc821c3f88,0x7adba83b87fa5877]:=by decide +kernel
theorem a8:Q 64 [0x24a251,0x6f773aad04e84bb,0x6d01fc27c4fe6c47,0xf6c0be425c4be0dd,0x7447a4dbca65003a]:=by decide +kernel
theorem a9:Q 72 [0x14f4b4936c4,0x8534828a6db04000,0xaa584c138eeb7,0x2db64a24a4773a0d,0xd25128b3b9d5682f]:=by decide +kernel
theorem a10:Q 80 [0x156,0xd24dbc936d26d8a7]:=by decide +kernel
theorem a11:Q 88 [0xe939d743653,0xdbf7fb53037582fd,0x2f275d89d75db53b,0x905fc908754b0aee,0x8af15f4b14e1fc27,0x8afcd8776d84754b]:=by decide +kernel
theorem a12:Q 96 [0x901ba6dc,0x84c84a415e24a24a,0x28ee7433eda4c936,0xd46da4825094d001,0x73a5ce1229a01738]:=by decide +kernel
theorem a13:Q 104 [0x9,0x349144a0b716f9b9,0x2426426210e92524]:=by decide +kernel
theorem a14:Q 112 [0x9126dc4a,0x96b24a452969b724]:=by decide +kernel
theorem a15:Q 120 [0xb715e8,0xbd17c94b5213212a,0x96a44a4522489122]:=by decide +kernel
theorem a16:Q 128 [0x4ea,0x51289dc129a64a45,0x1249249d49249dd1,0x36d249241130c298]:=by decide +kernel
theorem a17:Q 136 [0x6c173ed,0x85fe17ea24ea4924,0x925124924a25124a,0x69229169b3bb6cb2]:=by decide +kernel
theorem a18:Q 144 [0x1863e18e925839,0x98a12b9c6c4cdb6]:=by decide +kernel
theorem a19:Q 152 [0xda4cb6,0xdb2894926db62492,0x6b75b5cf89c36db4]:=by decide +kernel
theorem a20:Q 160 [0x43bd24a131424,0x6f8e7839e0df1ce9,0x21be92586b8cfdb6,0xd86ba44a433c94ea]:=by decide +kernel
theorem a21:Q 168 [0x3fc7fa4b1,0x239e60e492684a24,0x9ade1ef87ba5877e]:=by decide +kernel
theorem a22:Q 176 [0x1483,0xbe41ae48f7246391,0x7c43c73a49d4a225,0x451422ea421ea107]:=by decide +kernel
theorem a23:Q 184 [0xdb6d,0xb6d269b6d36d24cb,0x69073e1ff30bfcdb]:=by decide +kernel
theorem a24:Q 192 [0x1d8e927c,0x49d249d49d17f9d8,0x16492c94c47f6db6]:=by decide +kernel
theorem a25:Q 200 [0x6ce,0xe4e849d59d25f128,0x269a4db0da25897e,0x7497a2525ab73127]:=by decide +kernel
theorem a26:Q 208 [0x10926e4df13749,0x48ec4ea750e78ec8,0x9d756750df8ec84b,0xaeacea1ae4a19eee]:=by decide +kernel
theorem a27:Q 216 [0x28e4a25,0x27511775243fc9fe,0x27e4fd259d986db6]:=by decide +kernel
theorem a28:Q 224 [0x20e9b6da3b1d8,0x9d753a88fedb4db6,0xd36d8a7a29e873a7,0x6251d4ea4e9470da]:=by decide +kernel
theorem a29:Q 232 [0xb7,0xb6cb396f4812ce90,0x2b15f2afb6db15f4,0x81455dd524db6c4c]:=by decide +kernel
theorem a30:Q 240 [0x17f2ff9624b7b,0x6c192484a064d1b7,0x8bb977051259cb7c]:=by decide +kernel
theorem a31:Q 248 [0x5bdb65fe66d8,0x2a405d90afc2ef22,0x65ff020ba5bd0312]:=by decide +kernel
theorem a32:Q 256 [0xd89db4,0x836db6d9b7b1876d,0xedb6db69369369b6]:=by decide +kernel
theorem a33:Q 264 [0x4c8eb,0xb1d89d4ea7473c26,0x13b3ba12db2612db]:=by decide +kernel
theorem a34:Q 272 [0x82c964b6d264ea4,0x924ee9a451645bf4]:=by decide +kernel
theorem a35:Q 280 [0x9ca431e8,0xbe18f4a2416c964b,0x6b49536934d9244c]:=by decide +kernel
theorem a36:Q 288 [0x2262,0x93632f4ed96db232,0xe9290a4a2893a63d,0x28b21b6276dadd24]:=by decide +kernel
theorem a37:Q 296 [0x31309,0x9b2db3b1d51d9373,0x219784a895309264]:=by decide +kernel
theorem a38:Q 304 [0x6264d2493474,0xb7c9a68e96784997,0x9a3a57f3b8abe9a6]:=by decide +kernel
theorem a39:Q 312 [0x1d7,0x5d74bfbb9d5a4764]:=by decide +kernel
theorem a40:Q 320 [0x6d349a13,0x2499d80ba5be6774,0x49274cfe467e0322]:=by decide +kernel
theorem a41:Q 328 [0xc94d9249291,0xdce8374936d46dc9,0xb49268e987db69a4]:=by decide +kernel
theorem a42:Q 336 [0x34e94db49b6586,0x514d1d8a24924869,0xb29216f492492766]:=by decide +kernel
theorem a43:Q 344 [0x84,0x8d929b6dad1a6c82,0x49251d59d45b34e9,0x22f51d816469d17c]:=by decide +kernel
theorem a44:Q 352 [0x9061af249d,0xb6db1af45e6bd204,0x6da241249290baa0]:=by decide +kernel
theorem a45:Q 360 [0x11,0xbf8928a28e877752,0x90105366dccb86f4,0x6dd2492d9684c84e]:=by decide +kernel
theorem a46:Q 368 [0x10e,0x3ba6dc938eed31d7,0x5d753ae9cf48e7a4,0xa240829b38e6fc43,0xa471d2523a8df87f]:=by decide +kernel
theorem a47:Q 376 [0x21212c925,0x24913a9292492236,0xe925210e1d76dc88,0x4f8208349d712e75,0xe25148a3a23e3a9d]:=by decide +kernel
theorem a48:Q 384 [0x4df126dc520a7]:=by decide +kernel
theorem a49:Q 392 [0x475251d,0x90e7c4925145123b,0xea2492491df4ea90,0xe3c4a437f29710af]:=by decide +kernel
theorem a50:Q 400 [0x12474b7e89b,0xf1ef3deb02924928,0xa3b9d479d06cf3a5,0x245324924927524a,0x64924434947702a9]:=by decide +kernel
theorem a51:Q 408 [0x12124c85,0xbdb6a49117f52132,0x44ea4945825361a4]:=by decide +kernel
theorem a52:Q 416 [0x124934924]:=by decide +kernel
theorem a53:Q 424 [0x12216ee,0xba49c77698ebaea7,0x5d39e93b24d1dd24]:=by decide +kernel
theorem a54:Q 432 [0x12,0x47729127628ea752]:=by decide +kernel
theorem a55:Q 440 [0x3b249249,0x168a24b45937e924]:=by decide +kernel
theorem a56:R 448 7 (p [0x247537e8,0xe929bdd89c9348ec])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d6 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (A (s a49) (s a50)) (A (s a51) (s a52))) (A (A (s a53) (s a54)) (A (s a55) (s a56)))))))
end Cp11u2d6
namespace Cp11u2d5
def R:=l2 B p11u2d5 p11u2d6 455 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d5 i n:=d7 Cp11u2d6.safe ok
theorem a0:Q 0 [0x101860,0xa8742007a8,0x814c684801e40c80,0x7a9db8a001e0fd9,0x28c007801c940084,0x9293a9629a903311]:=by decide +kernel
theorem a1:Q 8 [0x4124924830000912,0x1f8494c0114254,0x1403f09a9c000401,0x798dfd938a64804c,0x90926b64c801ffda,0x5098530214c600ba,0xc89270c1024600be,0xc212017ad8853180]:=by decide +kernel
theorem a2:Q 16 [0x111,0x8011c01400020238,0xfd629a424083346,0x1049000dc984c000,0x100dd6017e6d018,0x449c02700008300,0xeb7013e25d0060,0x31389802a0000001,0x24a2494092048012]:=by decide +kernel
theorem a3:Q 24 [0x1d6e08f04ba531b,0x6c061b0184266030,0x5422087007f00670,0x540c810e06f,0x480ee16407f03bac,0x53406f4028119560,0x6702fac05740000,0x281e8000d06270,0x13f400003002ac00,0x9f96c00000200000]:=by decide +kernel
theorem a4:Q 32 [0x213b600980af,0x1810e016e4ed82b8,0x205b8c901dd02985,0x81db6c061813015f,0x26c80aa605793872,0xa6ca45a4516c3605,0x382562466f0c097c,0x1029c13f00005580,0x25c044e000000036,0x249c30c3023f6274]:=by decide +kernel
theorem a5:Q 40 [0x4,0x9f8e006400924eb7,0x49d6e9d496d9d077,0xb6dd6e0e758a6320,0xed2f67bffa10707f,0x837f76f033ca753c,0x53823c06e0274,0x10740831d2481fe4,0x84815102982503dd,0xf8e81de0e706f920,0x5f409fa4125130a0,0x1793ea06b831c2ee,0x28819e0c705040bf]:=by decide +kernel
theorem a6:Q 48 [0xc3601371b13b0d,0xa4c022296025e000,0x20c00830312127d,0x82bb07cbe0aed86c,0x3600558045c040a0,0xc022e000,0x23e00418034a,0xa008fe0a20000000,0x3008b8d6c4268000,0x1ee83212210f]:=by decide +kernel
theorem a7:Q 56 [0x147819111087c0,0xa7851e139d480030,0x480000097000030,0x240001386182be8c,0x21fb6d890004180,0x6c30d85b86cb0d2,0x6c30d85b90cb61b1,0x24e1b12027fb6db4]:=by decide +kernel
theorem a8:Q 64 [0x59ca63057c2a,0xe10f0b3ccd932121,0x203be44938608123,0x57f61090afd6c42,0x98c0040223055c00,0x8300054055eb6,0x9298c0208781dd6,0x29a43d0a7ac53190]:=by decide +kernel
theorem a9:Q 72 [0x2224e,0x10000209409c3,0x6c40924f2f493a9e,0x5eeccebae88eba17,0xf99b800017701b85,0xbd2502749d417f4a,0x149244a0da5005e9,0x4483aec924104102,0xee48263cbc2ee166,0xc01822240b780106,0x79785bd0802]:=by decide +kernel
theorem a10:Q 80 [0x1afad8c4,0x801118481a70000f,0x2f0d3ba4c0000118,0x19f0197000000270,0x68863c988e44228a,0x20067f0648000006,0x19708863f061fb6,0x30c00000f4002900,0x100b0000000540]:=by decide +kernel
theorem a11:Q 88 [0x7deb,0x7039e4c51d41effd,0x92222628493090f3,0x9383bf090c3924c2,0x4b6b53098a073c98,0xa124a243af5b0e7b,0xa9d41c753204c0df,0x80481890db86fc36,0xfb084a590c090d7c]:=by decide +kernel
theorem a12:Q 96 [0x3099b016103,0xe6d001b85bc40f5b,0x84c4ea402f2628ee,0xcf7f52b70902979e,0xffeacd90c3ee1ef0,0xf3875ca6000d780d,0x3809c64510ffcad9,0x4eb7fb0efd6d988a,0x35b46b75bad82f7f]:=by decide +kernel
theorem a13:Q 104 [0x1,0x19a60f610be0c429,0x8000012082842029,0xa1250c2422d81500,0xc04c0004f1000,0x98c0090d04a22080,0x1a01a00001152494,0x92299210494a581,0x4b76969041040534,0x248a74b08002a600,0xc002a696107c080,0x4560ff8000418000]:=by decide +kernel
theorem a14:Q 112 [0x245049f097,0x2fa9245215a144c4,0x9089275203bc8a09,0x1e12e5f524521405,0x50449083d49015d4,0x80de9040541014d0,0x908fd08dc44e1002,0x80197000600a0019,0xe48e5f1fbc192099,0x21a4a218f26130d2,0x4c70986a30944022,0xc8a08fe12e5f5245,0x215a15030f12420f,0x5240575202f811bf,0xec43fdb8ebae815c,0x45e227c180868,0x21f75d24025085c9]:=by decide +kernel
theorem a15:Q 120 [0x904104,0x15f524a131540000,0x16c0540540544106,0x1151042511040056,0x2b0050002a841,0x140c02494b11080,0x940015041a004922,0x1a892123a8947521,0x27874095f47410f2,0x472fc9242648e5f4,0x49810150152482b8,0x95d2a5014000000,0x5a12492812424,0xf453242092123a82,0x1701067dd407f924,0x72f867002492397c,0x13832613260e1312]:=by decide +kernel
theorem a16:Q 128 [0x1,0x3b89bc44214f2482,0x22486004ce00190,0x2a24084825f84e,0x1008889000101338,0x244be804215a1400,0x42a0820,0x80a6842a1542422d,0x800000300004b886,0x8340c00921288820,0x1a000051404000,0x8984800002801501,0x1c3013000d000000]:=by decide +kernel
theorem a17:Q 136 [0xa5a7bffaa962,0x8a5c51f08a1ca753,0xd785dc11e4e6,0x61229f8db36b7fb0,0x9d6d929a324add6e,0xb75b05efe297adc2,0x52890a3ff7122528,0x53143d6dd750227f,0x4b609284213b9306,0xda40130209bc0036]:=by decide +kernel
theorem a18:Q 144 [0x44e,0x80abf6848269726,0x44938608614fe1a1,0x249229722c2a7a5a,0x2a7adba9024a51d,0x49efe936eb6214c0]:=by decide +kernel
theorem a19:Q 152 [0xafeb62b750,0x1492492890a90488,0x627709093c14c074,0x16d20dfc7602de43,0x609020c4de248e5f,0x8ce1049036e24891,0x248c15f46098d9dc,0x3d892da2402d812,0xb8002a0055285250,0xaca43ea85409a488,0x72441b9a2b66057c,0x9c1026204c441e2,0x4410000000080c29,0x24a24966d02980e8,0x1a53371d56e6d24,0x92ca10fd49284d4e,0x248a79b88b714d53]:=by decide +kernel
theorem a20:Q 160 [0xbb,0xff703a9d481aedb0,0x493f1d2750b9d2,0x54a485492423a083,0x5d2093a85bf4b143,0xa0eba067ba2d782d,0xfc1c75073e36dd06,0x3c490b3c5aee7716,0x7b6c4fe1c705f8b1,0xc57f4b163d6e36c6,0x19d4ab62b76d8d9d]:=by decide +kernel
theorem a21:Q 168 [0xc1d6c,0x984c9256e4adcadc,0x49249289250a4851,0x47c4820f7bb114c0,0x742a0ff92409890d,0xfdc9249fb84c2632,0x124942924ea51,0x250a4944a40bd24a,0x4773a0ef90972fc9,0x2290cd4a26288451,0x59d4073a50a490b,0xdd4817faa14908fe,0xa9e181349410387,0x9e20bf8b7c5deac4,0x2e7814f06fe27133,0x4c90acd8984cc09,0x84c1ec2428f2093e,0x4e48e5f26b61326,0x4c9813909ad877c,0x984c09e0ff62b261,0x30579b84e0e0302f]:=by decide +kernel
theorem a22:Q 176 [0xb,0xdca730c7c62e10f4,0x921524ea17fa02a5,0x94d001e5e1e5e92,0x512127a29e080029,0xf01ff7421f21b204,0xd910492b62b6a0c3,0xe3add290d9026c88,0x2495b8a0c3eb6a0c,0x1dd6e90bfe472f86,0x4000492b7256d418,0x3a4924a05e99c100,0x1efe9efeea17fa7b,0xfa49416f8afe2490,0xa5e07ddd163ba107]:=by decide +kernel
theorem a23:Q 184 [0x215041,0x405354282164080,0x60047e04c4,0x86e270d24d343494,0x74d34d8022808644,0x8130000140083004,0xc8a20444130d1061,0x8042a082080a6842,0xa154242000000600,0x117412950a21312,0x49650022a5118a29,0x6691cbe19000124a,0xdc95b91249289214,0x24a6080a58a5bb4b]:=by decide +kernel
theorem a24:Q 192 [0x1202a08202a,0x928484000000c00,0x1f2f912493860812,0x30c7f68484004561,0x8b8000a000830000,0x94a907978492187a,0x81e5e94482430742,0x3cbe052a88c02a95,0x43518a58114ee003,0xc007861860e8bfdd,0xc9ffe000f7700300,0x5021a0d03002484a,0x2208000680000454,0x9296542884c09250,0xc2600182944628b2]:=by decide +kernel
theorem a25:Q 200 [0x40a8d04083000,0xa00000ab01938,0x814000050800055,0x83e5d60000020924,0x94485490cbd14f04,0x1578020f7400c2,0x7e8541041015042a,0x154242000000600a,0xc9d24928125090,0x824252c0a5bb4b48,0x2142080a68494a58,0x40011cf000600012,0xf485082080a68494,0x2420000006000127]:=by decide +kernel
theorem a26:Q 208 [0x3adc69e,0x4c4a4034729e29c9,0x227e347749848054,0x804013000000000a,0x12484c19f8cde1,0x32135380025043e2,0x19f92120501de205,0x3089d0919b924e88,0x98a031d120831453,0x4c00820916d00b86]:=by decide +kernel
theorem a27:Q 216 [0x2ca96b125329c92,0x4254860d7c6af090,0x883ff09549fdb9,0x9c9d0924924926b7,0x20d7ff6222498a12,0x4c246ae4e733c249,0x26125b5a98493140,0xe793142494487feb,0x7090069f9b99b492]:=by decide +kernel
theorem a28:Q 224 [0x410446fe,0x377c36f8000020c0,0x20ff7fb1fb2,0x5188e25131a32228,0xa309474d801bffec,0x9448022489246eff,0xb2498800012481b7,0xfee3aebae8000d9d,0x410196930000000,0x83000c8cc492,0x249409,0x229e082a58a5bb4b]:=by decide +kernel
theorem a29:Q 232 [0x849a4fec9c5326,0x426124d6e41c7fed,0x284c298a7eb6214c,0x10002261200000,0x25070e049360f0,0x70e53c53890924,0x1c3e0c9448892249]:=by decide +kernel
theorem a30:Q 240 [0x152d2,0x83971cbb9ddb6141,0xc394c14c0d2004e0,0xd9cce04a4a243368,0x14c00b36ee6d654b,0x4092994e48a12a0b,0x71f09a98020429f]:=by decide +kernel
theorem a31:Q 248 [0xc3026133,0x61c3efdc84eda427,0x399f60e0fd854130,0x99b02e4f1d7fec3a,0xa131b6000eb71d3b,0xa202a02473f24507,0x3f83751248892249,0x163aa5aadc6d8d9d]:=by decide +kernel
theorem a32:Q 256 [0x4,0x1000226400000000,0x9a58a63b743872,0x9e29c920e7d49242,0x40e3c6be8a60a600,0xcfc9489252727c93,0x64e244511249291,0x2e4ff491bfa509c9,0x4246ae34f16fa03a,0xf0a8e9e21a392337]:=by decide +kernel
theorem a33:Q 264 [0x820,0x1690000000000279,0x1249386081230edf,0x6848400cb0000a00,0x228844c84a2640,0x113225964021b052,0x11848d26,0x848d360004328048,0xa0002802624,0x902122606e106180]:=by decide +kernel
theorem a34:Q 272 [0x3d7,0x1e79289004260f1f,0xf649309892492352,0x493a9249d6f0278d,0xb91275d7544924a2,0x745403a2a09d1a78,0x5ff3624912492010,0x59bcd803bf29e29c,0x90401040044c8000,0x26020822b,0x4800010600000083]:=by decide +kernel
theorem a35:Q 280 [0x49,0x2892490b027514c0,0x740a80f5d09152c4,0x2479f312236e4260,0xf1e054b010ca0100,0x1400009890261,0x30370830c00f5d41,0xe3c890f3e0fd924c]:=by decide +kernel
theorem a36:Q 288 [0x4cc4e9bf7,0xfb9b6d25d0126299,0x4940001a69a6925,0xd24494490b024902,0x4008486e92490601,0x14089043282c880,0x1400050040680,0x26130370830c0249,0x449281448120202a]:=by decide +kernel
theorem a37:Q 296 [0x40105604,0x5000005004ae024,0x92892490b104ea1c,0x3893d14c0740b241,0x21b24924c1b97f46,0x4000249251201448,0x48f008058009248e,0x5fc4e9a24924a24a,0x209d437f11fa1b78,0xe8164924924fdb9,0x7c99fb274d122622,0x7450283771b78240]:=by decide +kernel
theorem a38:Q 304 [0xf9d40a96a484c1ef,0xc90124aa58f9d41e,0xfc897ee0fd924c1f,0x3fec128010983dff,0xd924baa2260080a2,0x40580001500099c,0xa243541248ac,0x904bf80405080ac0]:=by decide +kernel
theorem a39:Q 312 [0xebe2a5a5fb0ec25,0xb600921307ee3ef9,0x212a963f7fd924ba,0x9b64c5098493091f,0x7939ccf092498496,0xd6a613146d931424,0x944924939cce4930,0x92de9236c9249912,0x48551242a41285d4,0x8a603a05121b2492,0x2b268c8080a10952]:=by decide +kernel
theorem a40:Q 320 [0x9241235249201d49,0xd6efc78eb7003aeb,0xaa275d75d89d15d4,0x127474e2e773b824,0x91cf88535075f141,0xfbc82c74bf620fd9,0x24d6e492123af909,0x1f7c10484a163afd,0x827399c000124924,0x924d6e4fd827399c,0x124924924d6e4]:=by decide +kernel
theorem a41:Q 328 [0x1,0x285209d508f49242,0xa41130c298920924,0x5080f304f46404a4,0x921b14203c9304f2,0x8f0f64049423e492,0x48a3c3e609e64049,0x249249215209d508,0xf4e4f817a640742a,0x86de90b7dceee777,0x47fe3ff7bf8d9c59,0xee8f74781d7a73b8]:=by decide +kernel
theorem a42:Q 336 [0x124,0xa249242c09d50074,0xa924a24a04ea803,0xa058a12a0a40f84d,0x4c0010edd430a509,0xa9101d1253910a8d,0x35250c910a94913a,0xdc61ea2254121b24,0x91483000091cbe92,0x492787c61c24a149,0x2493adc60e906d25,0x6a5144854ec23d42,0x9a42a880693a927b,0xf8bfd0207a24a700]:=by decide +kernel
theorem a43:Q 344 [0x20000,0xc060000030,0x212229801429,0x8d228a4292494852,0x48202a4924a24944,0x920943104204a248,0x5910882012492492,0x1544924858904a17,0x50efc65e8a603a05]:=by decide +kernel
theorem a44:Q 352 [0x126d820,0x820d241700b80090,0xa00010c0,0xe8c082e9,0x275220fa08200049,0x2763b1420fc92290,0xa894403a96c48c30,0xcb105f026444a20b,0xa42a50848001449d]:=by decide +kernel
theorem a45:Q 360 [0x2082110,0x60c68248410a0086,0xe00540a00a00a051,0x408010dc00000010,0xbc97400128924904,0x9049109e248009b6,0x820d242fe403e88,0x5e924128906e2490,0x4924a648140a0510,0x9d107e7b098a109e,0x49140da914884105]:=by decide +kernel
theorem a46:Q 368 [0x1a0c,0x200a800000249d48,0x87e8208001249d91,0xd8a10fe480326290,0xa114448880a1d4b4,0x1840150000005229,0x1449009241089200,0xa00002514,0x8524906a290a0940,0x5041049249052051,0x842400405002492]:=by decide +kernel
theorem a47:Q 376 [0x8289242a88248,0x4092494092482482,0x488bf124204924a6,0x89028140a22ba21f,0xcf6131422ba9098a,0x6d2914122048816,0x4965300602136089,0xe3d04371000a4110,0x89e000080000c0,0x280447000a00001,0x13c00000060a80e8,0x22380000a8113000]:=by decide +kernel
theorem a48:Q 384 [0x60487016c9000000,0x5000c08ff33adc01,0x40009c30c3023bec,0x904800011301501,0x523ba237e0104b20,0x2e8000001524ea49,0x6d24906d2415412,0x4a24928124124457,0x892022a124925324,0xa050288be88cf3d]:=by decide +kernel
theorem a49:Q 392 [0x36c3,0x4186186db6c3025b,0x630003002a000c00,0x97f8397f0,0x570c312df06095e4,0x9fc48fc188878048,0x700023f811388782,0x5ba4095e1129c208,0x93ea242b64971a00,0x16db6247c59075b8]:=by decide +kernel
theorem a50:Q 400 [0x189be4d704800023,0xf80000090e4df5a0,0xc1826be0e3adc0d9,0xb7200054000604b,0x6c131c0887800000,0x10c099e9600060,0x300000004c708,0x64a68007a00a8000]:=by decide +kernel
theorem a51:Q 408 [0x82b8,0x13fc227bc000000a,0xa80072c003427,0x13bf40106000001b,0x277842dd8120000,0x140181384015,0x1b0802a000,0x10410412404e8a,0x18000000a29389,0xce012ec02004e124]:=by decide +kernel
theorem a52:Q 416 [0x2409092182484,0x8a155d02a78009c4,0x86dec4857024a8f8,0x91a124924a2a3a42,0xa453f082a000090a,0x182a537052f0517,0x27fe29b,0xa28fa4527189ee52,0xf4527d8228f809d5,0x8145c2003287e283,0x8400000e58000a00]:=by decide +kernel
theorem a53:Q 424 [0x36d86,0xc0263026159e6db6,0x98ace96b49db08b4,0x3a29164b6c30c308,0xb6db60841b618676,0x42e80001862af827,0x626b8048fd8600ab,0xeb4c1804e2436f60,0x4955f624131c9249]:=by decide +kernel
theorem a54:Q 432 [0x5d72d,0x3e0104927522cfa1,0x8200044a48b9e9d2,0xbba4ea2e3a2444e9,0x1bd20076c92df96d,0xcb5e9169cb3e4943,0xdd261c9153ca7e4e,0x7c894e5972c78458,0x748afe577c9d4a13,0xb026159c629b82b7,0x927f6c091b14cade,0x86c8a4e00ade24ba]:=by decide +kernel
theorem a55:Q 440 [0x302f3842d032400,0x18179c0000,0x5ef00005df0202f,0x7840078448000000,0xc0bce2001e11400,0x10b602efa42,0x4000002a00000db6,0xc5bfc5b71806d82a,0x3d2f62e7971cb5f8,0xafe156d86d800abe,0x55726f92bc8ef10f]:=by decide +kernel
theorem a56:Q 448 [0xd,0x896de00060002d00,0x36186190db6,0x9b6d861b0b721b6d,0xb6246c48307ec090,0x492fc9246186c4e1,0xa6db014b0607002a,0x41800072f81892,0xffec15d817df6c30,0xdb138618605d7db1,0x2090000099e15540]:=by decide +kernel
theorem a57:Q 456 [0x5000d401500000c4,0xf836c36c1261f248,0xef02313a51282c25,0x2503611292002900,0xaa06c8de91389243,0x6c9d6e1a0b4930f9,0x3ad03484c44a30fa,0x42a41b0800804054,0x22414585d0000000,0x10422920800061,0x700000003030b841,0x2880000000000005]:=by decide +kernel
theorem a58:Q 464 [0x92323,0xa50a494085462f4a,0x21a3a1b780c33b81,0x8fc00000000000a8,0x918fc2483682405,0x4920d88a4489c30c,0x3031bec09c480013,0x3c0002aa85418dd1,0x8bd0402020983009,0x9e0005b000600016,0x4cf4b0028000000]:=by decide +kernel
theorem a59:Q 472 [0x9c007860667c1,0x5c0cbfb6b49c4800,0x16c0267830bc43c4,0x43c197ccae020ea4,0xb6d84244c9649244,0x36d8064f00984df4,0x64f409ae80327a24,0x956124e183001380,0xb860ae16e0eedb22,0x40000600b40b4504,0x8701b66470eba637]:=by decide +kernel
theorem a60:Q 480 [0x3b3,0x3a488eba6778306e,0x8013a65f0928ea75,0xd33ba81b51d2606d,0x41b74cae9dcea74,0x139e4920337c1838,0x496e02613205019b,0xd298001500000280,0x6a00a8000030021,0x3895007938000000,0x28db61861b0b721,0x899b6c00c3644800,0x500001502d]:=by decide +kernel
theorem a61:Q 488 [0x1a3c29,0x204d484a00984824,0x54507012343a41b0,0x928a45090e86d833,0xf92119fd21525001,0x5241b0108a13861a,0xd183bb5a35a89003,0xc000c002d168a09d,0xe10836d112000000,0x2801060000002,0x1c000004000180,0x1000667015000004]:=by decide +kernel
theorem a62:Q 496 [0x9235fa50,0xa4ad46af49212286,0xb746af4100897497,0x6d25d74d3e4a75d7,0x53ae9a9c3a1dd6a2,0x9bbb9dce875d74d4,0xf86cdb0ebae9a7f0,0x8cfeeba9d88a5e9,0x42924eba6a749429,0x20dc50a85251d50a,0x8ec15149d250a493,0xae9a7d250a8a182a,0x48371d42a803750a,0x8a3e9dc3001e183a,0xe9a5f0c68f343800,0x3000605000607228,0x28b84a149275d34b,0xa4a15143026920dc,0x7542a00dd82a287a]:=by decide +kernel
theorem a63:Q 504 [0x592,0x21b6d193c02602af,0x8189770003c00000,0x313b6271303a483,0x6793b64060a93824,0x6cf4854a241b0020,0x2a4a248925d27138,0x9cee271285273b89,0x2daa5ec852754f13,0x8618606b7d813890,0x36380005550a80,0xb0363a5800180000,0x25b66bfceba6b7]:=by decide +kernel
theorem a64:Q 512 [0x67,0x712e92edaee0eeb7,0x275d35380e80186d,0xbaebbad4ec456f00,0x418202a251200000,0x17001300496c9,0xad9a42dcd2dca8b9,0xdb740da9a5a89c56,0x7c3025dd800f2700,0x18000000030032,0x240000030002a124,0x9d4a149449241d48,0x949d493a906d2754,0x49284a4ea50a4913,0xb69286149430269,0x290368269d91130a]:=by decide +kernel
theorem a65:Q 520 [0x10237ba51282c,0x2525036112920142,0xc7a7524ea41b4ea0,0x8001249d493aa06d,0x24924e9bbf248aff,0xdde949264b42b25,0xa141402a2bba4e9b,0x9cdbf8dce8dae820,0x1248dbe6d7492914]:=by decide +kernel
theorem a66:Q 528 [0x19d2497,0x5d01875dc306d801,0x3aa2a58070f01b67,0x1745d775d75d74dd,0xe6df75d75d4ea751,0x73e3aebba3aec2de,0x75d01c4eba1d753a,0xeba6270e85436cb8,0xea28524a2763a5b7,0x5d75d75d4ec76275,0x3a8b7eeba5b75d75,0xd387bae96dd75d34,0xbbae96d10cd7eeba,0xeba677443323bae9,0xc1cdee29b7cb6e5a,0xf75285250a4854ea,0x4e8492494753ae9c,0x1e2521ce931275d7,0x53a6ff2da25d0597]:=by decide +kernel
theorem a67:Q 536 [0xc096d80,0x3c02a00b4000002,0xe082092d81d019,0x3140000a8a000c00,0x5ef04db861860e80,0xf00f6c8900001800,0xb4505e71007000e,0xc4104903a0326d,0x8a0003001c9c0000,0x145c0e4e10b40c90,0x1600e08,0x2092074064db1400,0x60038f8000028b8,0x1c7c4003c2280000,0x12413400010]:=by decide +kernel
theorem a68:Q 544 [0x3b9dc487,0x5dc326d875d002a5,0xbaa2a5bb86546183,0xaee1952c00006050,0xe45060704eb461,0x860eec3224000060,0x2d1417fc0030c8,0x9448000005005c01,0x7dc00a8275a2dc30,0xc1dd864480000c00,0x2a2e05f70000100,0x15804800,0xc0004e2490dbd89,0xae049c5f0d09249]:=by decide +kernel
theorem a69:Q 552 [0x604b6c471c039b80,0x3039b8405c,0x1d000000000d003a,0xa8000000080080,0x20000000000,0x10000403bb3aeba4,0xdaebae9cbf0c1b60,0x80754460f000c0,0x6448000028c000a8]:=by decide +kernel
theorem a70:Q 560 [0x36074f0803,0xb004000000020003,0x271d1c000020002,0x2601d1c1c48200c0,0x9c200a8000000d84,0x1500000038e7ee8,0x5d1840093a00000,0x61865461950e8d8,0x9048000000008055]:=by decide +kernel
theorem a71:Q 568 [0x3,0xcec84000004e243,0x6f6d8f2f8924471c,0x10493cb820f1e001,0x82a787077f076700,0x226063c3a3b,0x7a04eee344cefe8e,0xee53c013b7800bab,0x3b384013af9d5f0,0x400000447005000,0x34271d3f4000000]:=by decide +kernel
theorem a72:Q 576 [0x84ec0987a7d8f,0xe0f5f13d80d81d8,0xf5e86c09ddca6003,0xa26b6d8618130f4f,0x36db4c7a78b024ec,0x96074522db2db123,0xc31e7f138989824,0x9e7c10494c11b618,0x61845b6db0020c36]:=by decide +kernel
theorem a73:Q 584 [0x6db,0x63f3b6cfbe531802,0x17697b1fdcfde7d,0x7c7bf29d4f06d800,0xf3e7973a3c4c174f,0xfe7cf29e00804fee,0x8f6eea05d04fde89,0x10175229800927e7,0x3ef9f5e23e78249d,0x7c9749850278f049,0x39fa899edc1f1d02,0xeba9d3df9edf0232]:=by decide +kernel
theorem a74:Q 592 [0x30c3627,0x6d36d80a5840f801,0x50020c00044c0c4a,0x5f60aec15db0db6,0xc4e186181fff6c48,0x2400008980015704,0x384010320400000,0x3040380000101,0xe000238e04080f08,0x384500000000c10,0xe200708a0000000]:=by decide +kernel
theorem a75:Q 600 [0x3041f85b204000,0xa00006083750014,0x140009c30c30,0x417e241209000022,0x615542aa8082f583,0xc020b202e8000000,0x36186190db69b6d8,0x61b0c86db6d89189,0x24209f6d81313049]:=by decide +kernel
theorem a76:Q 608 [0x2092000,0x42bac4a004,0x1345000000000280,0x3213dd1e09000133,0xf000000083f427ad,0x83406401c08002a0,0xc366d08f13c1,0x80000c041f80020d,0xc099f80226847492]:=by decide +kernel
theorem a77:Q 616 [0x8,0x6f29e0db433a17d0,0xae84f417ba86f449,0x39138075d9b1230c,0x4e190cf892494239,0x24a4484104124145,0x10ce81286190be01,0x39b6044c62495804,0x2fad83400c09c857,0xc00020dc0]:=by decide +kernel
theorem a78:Q 624 [0xc002721fc00000c,0x87fc4a00,0xffe8eee53c0100bb,0xb3aebaea1df3b836,0xc0013aa274bae4ba,0x9d750ee4ba9130a2,0x6149d75275d0e949,0xdd92001c0ac10496,0xc0e9314003000648,0x7000028a90405415,0x4104942420050000,0xaaa0175d149f0082]:=by decide +kernel
theorem a79:Q 632 [0x20000000,0xc0644b8000018000,0x48974054a1090,0x44a3a88f29e00a,0x21d21fd23ffa23d1,0x3213003bbc5b1249,0x230c304887d81309,0x2492510e09400104,0xc4c500083f000005]:=by decide +kernel
theorem a80:Q 640 [0x88bf,0x5219240012240020,0x9490002808b70000,0x18c116e125100,0x1422bc60,0x89f44ba49d4914e8,0x208001249d88af8a,0x229e4914874521d1,0x5607525b1230c32,0xc89fc0984924a44f,0xa42a50848001451d]:=by decide +kernel
theorem a81:Q 648 [0xddb051,0x9f492918e84f0323,0x3c925233d4164864,0x2120424604e4638,0x1800000048c7,0x4ad4a14800224a01,0x8058980800000720,0x18083f1dbc1b61,0xe4e4a2fc94ea0bc2,0xb22fc0028000000]:=by decide +kernel
theorem a82:Q 656 [0x13800f0c11ff82b8,0x23df6d6938900046,0xb811308e700101a3,0xdd1dee8f00844a5b,0x6c261b690608e708,0x2d10000005a00100,0x911be00018000011,0xae00011bf8441224,0x2012400000000000,0xc11ae49380000000]:=by decide +kernel
theorem a83:Q 664 [0x487,0x8882000821314000,0xc048380000000c0,0x1400200181100000,0x3002138950048,0x380000c0000a0003,0x48385b204000016,0x8005000a000a8030,0xc313890000022dc0,0x3db61861b0c862,0x76d200161a020000,0x15000b40015001]:=by decide +kernel
theorem a84:Q 672 [0x249,0x7a4a148200540401,0x20a041043249c249,0x247d0529400a0004,0x5044f00541800002,0x400c000124034260,0xc047f8000900,0x6d040000a80009,0x2245f3700290f4ea,0x3dd1be9245d49027,0x51dea401d39fc924,0x9041024879224264]:=by decide +kernel
theorem a85:Q 680 [0x12494749,0x4886a256a50a496,0x4928124000280001,0x800209250840000,0x249fa1824fd28,0x2c81392120424002,0xd224dc008d70000,0x93744c4112008,0x92f0927000000000]:=by decide +kernel
theorem a86:Q 688 [0x92492ce906d25,0xa4a251d49291405,0x20904805824a1492,0x8962652f3b9bb52b,0xe9574a7d2db00049,0xfa4dc15ca2fd0ae9,0x24afa41b51290a49,0x28928924aba49429,0xaa2492894e524a1,0x49226253e250a492,0x3f1430269292030c,0x92944ad3604c4a38]:=by decide +kernel
theorem a87:Q 696 [0x1dc,0x30c3075dc336db60,0x3028007228a98,0xc494c14bfd33943f,0x9d1c604a5fe24bfa,0x42a4434a14800145,0x14249c9779a9612d,0xe02a000000061336,0x3b92ce1d0ea37c1]:=by decide +kernel
theorem a88:Q 704 [0xc12,0x67d32e98fa410004,0x938001000e400030,0xece12499f4924a1,0x4a520a49247d405d,0x480a101418e9d7e0,0x4854cba80a0906e3,0xb14100a0a3aba498,0xf0901504a24a1494,0x8a120124a61c9093,0xe90a9250a41002a,0x121029860b62740,0x40000007200b403a,0x78773b83aee1936c,0x3aee01b74b75454b]:=by decide +kernel
theorem a89:Q 712 [0x10048808000080b5,0x60151bb6db49fd24,0xa4dba17f62461860,0x936f8130924949b7,0x4854a14800128a64,0xd393244d781b474f,0xe9af2993814d3ba,0x98780a4be474efe9,0x24d7a4924a14a420,0xa4a150175202a028,0x31d3bbc49269d249,0x285202829202a00b,0xa9014202831d3b7c]:=by decide +kernel
theorem a90:Q 720 [0x4924eba49,0x4412494420aa2896,0xd2979da580d39e9c,0x72dd2db000c921e8,0xcfe5e4e86749273d,0x20da894852492514,0x49271d24a1490492,0x9128949a496c0094,0xdf9332c09c924dfa,0x42a095a824a1492d,0x1240201048204002,0x1001000140028000]:=by decide +kernel
theorem a91:Q 728 [0x1dce924bb9d4,0xe80e80186dba4e77,0x5ae8fcdc59b24974,0x9c4e273b89c4a149,0x749c496dd1edbdb5,0xa43d53c09298312f,0xe0f28873cfe1b049,0xdfc4c24924134b92,0x1248a5c8104800a8,0x77275c9746]:=by decide +kernel
theorem a92:Q 736 [0x3a9ff05d75d3dfa4,0x906d3fe924836a02,0x920dc760323a1b05,0x1edd3ee9efc924fb,0xa41b41202a092912,0x753ce82012493de9,0xe74a24948a0c9bf8,0x9af2980014a3e91d,0x3d7eda644ec39c4c,0x926d203b6b763d3c]:=by decide +kernel
theorem a93:Q 744 [0x287ca60105d3ffa7,0xfd3df4829cf895f8,0x9f78e9fdc909c789,0x579c94c000ba7ef4,0x942924ea49285275,0x24924924912ebb14,0x9268e9f9c9513baa,0x1f44a67dd4eb925b,0x266a41752ce4a53d,0x22f303134ffa85c2,0xaa0fa42a0a2bd11e,0xea1dcfbe86f3ebc4,0x904a1749285242a8,0x90523aa0080a941e,0xa4913aa07403a7c7]:=by decide +kernel
theorem a94:Q 752 [0xc49204c000006,0x18000000c1018,0x9808000039005a02,0x1c0004100262800,0x30148e00000170,0x5238401032040000,0x2041042628,0x30147e000001,0x7051f8801c228000,0x41241340049,0x513bb828dd45f1d]:=by decide +kernel
theorem a95:Q 760 [0x1827697,0x10025bc00080390,0xc040f80305898,0x8000039005a0205,0xc003058980800001,0x5400b560151b1386,0x1865946f89849248,0xc112728bc00000c0,0xc00000000100005a,0xb000002b00560801,0x16ac00102c09920,0x1c80000000c04078]:=by decide +kernel
theorem a96:Q 768 [0x77001e,0x1ad1860e875dc94b,0xe0008300052ba97c,0x60540a5706000800,0x82480000002,0x480000a000400,0x8240293ca78029df,0x897791d413818200,0x9808000405ab00a8]:=by decide +kernel
theorem a97:Q 776 [0x131b6,0x820a6e9533a1fc0,0x326c02000000005,0x4009249253ba29e0,0x800a6f0a677421ea,0x28a778a48a42b428,0x9490494407792644,0x9248c10ca6fc312a,0x5f24953788530404,0x594ce000106000,0x14ae0299e1253040]:=by decide +kernel
theorem a98:Q 784 [0x4a8f2,0x98d243ffa547a90a,0x49252105280ba820,0x2829247777708338,0x590200005000023a,0xec764763b9028140,0xa543a53ba23d0ef2,0x25150f1290c50369,0x47512a21346d8208,0x20d2a6f443a40541,0x405412509085000,0x31401429fc5086,0xa7f40c400000a00]:=by decide +kernel
theorem a99:Q 792 [0x92494c,0x9028140a54fa453c,0xf62a9e28a9f92450,0x36a4503710904152,0x6d820820d289f0af,0x800900000054be0a,0x970b204000014000,0x28db04105374a25c,0x2ae024d8c0000000,0x15010010002490,0xd067080000140001]:=by decide +kernel
theorem a100:Q 800 [0x80c898090000,0x1400aaf012c861,0x86c15c8653601040,0xc180000005000000,0x169380b860ae0acf,0xc158fb62710c9000,0x4180ab70155eac75,0x5face8f0412860ab,0x744e000200000086,0xaaf44cc00002981,0x41553a2bc2cea8f]:=by decide +kernel
theorem a101:Q 808 [0x80848000002,0xb3c00aef492492b9,0xd3a3f040056fa0ad,0x7752563c515cf149,0x1485280c2612a049,0x21a4abf93224924,0x60812adfc3424925,0x5be23a3c02e8402c,0xad70000830000005,0x5bab5e12e8f00ba4,0xa405410405412509,0x8b6000006280aaf]:=by decide +kernel
theorem a102:Q 816 [0x2112400000000000,0x8aff100002a00000,0x2bfc12e8f41001,0x2008000000000002,0x405410a101504142,0x4200000314014522,0x80af700202840900,0x14fe3010138,0x988057b800000300,0x29010c15ee8198,0x5005000005]:=by decide +kernel
theorem a103:Q 824 [0x8,0x6500002c5c00001,0x404e849d59d76288,0x140a573a052c3d22,0xe6779128b0f52152,0x296a5012134ec252,0x132c182082adf069,0x487a405405410352,0x4148100281426000,0x729291209015008,0x4124001960f0950,0x20fc0000a012a,0x2082aff56bd28df]:=by decide +kernel
theorem a104:Q 832 [0x24d,0x82484000010c0000,0x13600240c9b0480,0x165e000000f05,0x97ac00a0000004e1,0x86182c9f6c482400,0x44d50002aac9d2c,0x7dd1e0100ec20d96]:=by decide +kernel
theorem a105:Q 840 [0x5aba250430,0x272d3c0001000113,0x15a78389040041,0x5a3804959fba3c02,0x157fac9d24b3f49,0x221a4920502924a1,0x2ea410292c7e1389,0x59ba0364966e9248,0x86924910d2492494]:=by decide +kernel
theorem a106:Q 848 [0x402cb6f00008300,0xa57002add6df09,0x402e933020829ba,0x525e19fcb676dedb,0x410426c52124e0,0x32f16ceebb267724,0xa0526d2d7d247c3,0xfe801d1e0024ba3,0xc90405ab82b4f004,0xcb571000a8000000]:=by decide +kernel
theorem a107:Q 856 [0x24,0x1b49275d5d3a4836,0x920dc41b50a8ec51,0xd8973e92e5c10414,0xdd2b870ebbaeae5d,0xd75d752050293697,0x1e96fe1cff525c3c,0x492dfd28928a28e8,0x71c952020addd66f,0x4a51c37e925bba49,0x6d2c92892492c4c,0x4105374a5fc35f1,0x2082b6f5abd2937]:=by decide +kernel
theorem a108:Q 864 [0xa3a810567e0af1,0xd2ce2074924bc74a,0x14906d24a48928ea,0x4125cb820829b5df,0xa57c3ee925dfa50a,0x4971ea25124a3aa6,0x414dd2bb74ab87b,0xd24bb74920da4b24,0xa2512916cf225cba,0x80820824a6d75eba,0x72529e4879d24baf,0x512496be92948292,0x892e3d4753aa9241]:=by decide +kernel
theorem a109:Q 872 [0x9429244c5f3c4a14,0x943106e0b0a4b5f9,0x22a64885250692f5,0xdb6b020834a65d7b,0xe2375ef886a492f3,0xd449399c40545218,0xa0745022fc97ae08,0x20834a63c44eeaf5,0xdd75d49028140aa5,0x2f3c43fea4dbc082,0x834a61c42ea0208,0x2b47a52ee20fd802,0x8213629096f11cf]:=by decide +kernel
theorem a110:Q 880 [0x24944,0xa149449240949249,0x25128524894124a2,0x4924a24924836940,0x9a4924922624ec89,0x6d248985b4906e1,0x4943086920dc96a5,0x206e224949251dce,0xbb0180c062fbd35e,0x6a7824f4a1492262,0xfbe250a4a1883721,0x4906e48a48852524,0x9259dd1d76030180,0xca534e69f8247492,0x496ceee8ebb0180c,0x62f9d33e697823f]:=by decide +kernel
theorem a111:Q 888 [0x124c0f4,0x9285289226251204,0x1041a580e2874980,0xf124944a25228e89,0xfd24db8082bff069,0x4df89dd24bff4928,0x524927494924924a,0x6db00602010bf70f,0x2702674820845fb8,0x9a49212190a0036,0x980001416c00a,0x2010000000140000]:=by decide +kernel
theorem a112:Q 896 [0x248a4747c52,0x26dd1e4a81b89020,0xc8438936c1041069,0x4ef8abc040600000,0x50000082082c1f4e,0xb8a9d24983e94512,0x4144922520410416,0xba73c52e9260ba5,0xa4944a24a27526d,0x820834b03d38e28f]:=by decide +kernel
theorem a113:Q 904 [0x41041617a7bc5,0x7e902082c274f38a,0xdd86e92617b09d28,0xf34924b249448948,0xa8040249249d491,0x19d3a82000492492,0x89117d28aa4924a4,0x9149216d7ff02922,0xddd40da920881022,0xa248a474785212e8,0xf2540da902040828]:=by decide +kernel
theorem a114:Q 912 [0xa12c,0x6784a258be9124c9,0x1121b50490462b92,0x4a4b9754b7410416,0x27a7fd88e2df4928,0x589e924942a24b8f,0x494323b0990ba858,0xc47a58603c5c3c88,0x5ae988ea42924929,0xa496fea02927dfa,0x82c523a1b82cf54b,0x4104161fa7dc58e,0x9261fa502741202a,0x928924c376de180]:=by decide +kernel
theorem a115:Q 920 [0x4932,0x5c64928525324813,0x228825409128c8f8,0x940dc90251d4a222,0xfc84a1248a321e28,0xc9107244a020949,0x9144a94942912a2,0x4836829124925106,0xd24a29216e426424,0x99244ea4a485b918,0xff0990b70960f96c,0x985b2487095e3ae9,0xc98b0f262a9e2a1d,0x8eec6f1496339318,0xef149095218a06d4,0x84a498de124a1492,0x512492e7c2254500]:=by decide +kernel
theorem a116:Q 928 [0x248,0xc4f61793212ac8c1,0x784aefd252491492,0x16d81f02522edd04,0x4c84a0408a8533ae,0x82082c7f513b2fc5,0xeeb3b4bc0820b2dd,0x92ea17177a0996e9,0x2490a929082124ea,0x502700029d4caf89,0xd894753a93aee40a,0x502994e991ea0f3,0x83c5194f149248b4,0x2a129210951264fc,0x8649245248be7921,0x34a9175ea2627b25,0xc95191e81a64643c]:=by decide +kernel
theorem a117:Q 936 [0x8541041014d41,0xa85509080000018,0x333c01560ccf01,0x640000000042a082,0x80a6842a1542420,0x6000cc74129,0x50a2131249640115,0x288c514b360cc71a,0xd884d0000000049b,0x60820834a8dc63ea,0x36c10414dd2a2f18,0xbb2fca601923a7ff]:=by decide +kernel
theorem a118:Q 944 [0x24919,0xcecdf909a9c10011,0x1ffe339d12202777,0x24a6042612cdf249,0x2613090643dbbb09,0x251334026824db01,0x2038081582041800,0x898492494773,0xaec0603018cd7527,0x9cbe0cbc00936010,0x1500200,0x60080000a80000a8]:=by decide +kernel
theorem a119:Q 952 [0x6016d200,0x4184d,0x794f00536f118f23,0xa7ff0041098a0000,0xc041f8000005677,0x94f08492cef44e59,0xd4840b4480000000,0x182cde8800,0x20c00020c000000,0x802600000000840]:=by decide +kernel
theorem a120:Q 960 [0x33df37025133dd4,0x91324904104004c,0x9002011000000000,0x6106da0000000,0x2406c1016e05,0x609a6b6680002802,0x841f800014402400,0x280376c1a49]:=by decide +kernel
theorem a121:Q 968 [0x249a1e924a4,0x4a44809124481826,0x83b3ff5300000040,0x20c249a0,0xe925224a44801224,0x89099fea44148828,0x90022270c16db480,0x20c3,0xbb075dc306d8c1b6,0xea8a96ee743b00c8,0x980000b600000014]:=by decide +kernel
theorem a122:Q 976 [0x75d4100868d0f2,0x98026d23b8974274,0x1b64bae8f8b361,0x4800a8000000773,0xbb4ddb269273ad0f,0xd1a1e53da3ae8924]:=by decide +kernel
theorem a123:Q 984 [0x345dd90912,0x26bdd29802339d24,0x8975d84bae924b41,0xdd749d1d759efa27,0xfdd0d1f11d762259,0xdecdf68fa48925d6,0x8bc89268ba492912,0x9124a44a2253eeee]:=by decide +kernel
theorem a124:Q 992 [0x182da400000,0x10002c02a36270,0xc30cb349f1322246,0x189c00006000004c,0x990000000000003,0x406264000000000,0x9800081004c4,0x800004c000000000,0x81084c4800004c0,0x1d770693c]:=by decide +kernel
theorem a125:Q 1000 [0x1a7ea244c0,0x40b131200008300,0x34dca78a72,0x48d37049241243a9,0x121a5e53c24900c1,0x4c800000402c02,0xa00c13ba40000080,0x20c0182da,0x4000000000000098]:=by decide +kernel
theorem a126:Q 1008 [0x6a394,0xf14e491a8e4a2444,0x8918609dc9000014,0xa01389c0469f,0xb4dc125390198929,0xc264030836d00000,0x169f94f0894]:=by decide +kernel
theorem a127:Q 1016 [0x805a120000,0x7cb800201680,0x3e5c00860f,0x975a600000000602,0x6da0000000120360,0x80b702b04d35b340,0x1401429fc00106,0x2404105a9ed47e5a,0x7ed4f44ba9400208,0x2d20000000000083]:=by decide +kernel
theorem a128:Q 1024 [0x120800000000a00,0x402d000000001,0x4000001003400000,0x140002011200,0x280016daa,0xee8fce8f9246ab92,0x920244e5b0c10c2,0x6d82016000000005]:=by decide +kernel
theorem a129:Q 1032 [0x9248972e8104104,0x94db5bdace4f248d,0x5d24d6f512483694,0xa624944971ea3a9d,0x54920a41b49275d6,0xb3a4836928836a14,0x836a3b14512e7d25,0x10414dd28c70ff8,0x936010000000000,0xa848105aae0b57f9,0x67bb57d649074001,0xca4000000000e40]:=by decide +kernel
theorem a130:Q 1040 [0x926c7a4,0x9249248371408588,0x480820b61f96838d,0xfd24d87492482492,0xda8a042c4048810,0x41a663ecff1bba50,0x1041a796bf8dbdaf,0xe21a9289080a5148,0xa074503679010537,0x4b5df91afa49aee9,0x24944924836a2492]:=by decide +kernel
theorem a131:Q 1048 [0x1,0x46de18094b1221cb,0xc25d270210200080,0xc00000a000136c10,0x41a5b2fc8e3d365d,0x24928a250c49249b,0x60820834a6dc53f2,0x2082d8fe5a1e387]:=by decide +kernel
theorem a132:Q 1056 [0x26df88924,0xa442250c4904a80d,0xb74ea4906d782012,0x424ea492764753b2,0x3aec8ebaea91d75a,0xced5f261218de2ba,0xd4f41b4eda749411,0x29102082d9f7b7b4,0x5c73e926cfa49251,0x2483692162890b12]:=by decide +kernel
theorem a133:Q 1064 [0x24db041041a5a,0x4e3b76cfcc1d753a,0xd976bbc0420408a9,0x6810416e7b6ff91d,0x7a09b9e9242a9028,0x9409c011244a4082,0xb71db6fcb47db8e,0x89093a4b61f35bd8,0x9f1b7edb79482daf]:=by decide +kernel
theorem a134:Q 1072 [0x2114000000000a00,0xddf0140ddf8a200,0x40000414800,0x1400020c00,0x6c800004180000f,0x9780820b75f96978,0xefc0400c20000000,0x2a004100022640,0x9808200,0x44c800000000013]:=by decide +kernel
theorem a135:Q 1080 [0x4924924824,0x8421848249abeb0f,0x4810040a12100106,0x42449489,0x2892012480011290,0x379c0000000020,0x6f385a2800000000,0x4924924921524128,0x5d49aaeae74e8f01,0xd16924c44c889814,0x25d1ee8f04802042,0x2900000000140005]:=by decide +kernel
theorem a136:Q 1088 [0x48,0xa490248291020454,0x46ff821d80488104,0x16ffb7df91eba6ff,0xa4904906d2894310,0x95101041a5bdef6,0xf1e3b7ddbde2489b,0xee925224a4400891,0x2def522112890289]:=by decide +kernel
theorem a137:Q 1096 [0x1131204c91284a40,0x609a0120000005fb,0x80000a8512412413,0xd128942624128886,0xa48922648a490251,0x51b1ebef2620408,0xa89229240a20a361,0xd7ce4c408110602c,0x40000000000a891,0x49022505200408a8]:=by decide +kernel
theorem a138:Q 1104 [0x1212135095220,0x9426204082870bb6,0xd492448104170bb8,0x3f91f3a70bc4924a,0x2094314095120208,0x34b81dede3df707b,0x81c474449c1e9215,0x290440089129381d,0x241b4a4512491289]:=by decide +kernel
theorem a139:Q 1112 [0x494b0,0x41069713bdbc7ee9,0x2713a4906d48944a,0x4ea249d4a93248a,0x968104104105c3f2,0x3f25ede48fbd24e1,0xf512483694a624a2,0x502751d4ea899209,0x2493892613a48db4,0x4929249d49119d3a,0x820004927524a244,0xa405402012494092,0x482482488bf12420]:=by decide +kernel
theorem a140:Q 1120 [0x8,0xa29242544128da76,0x33c91b6128924904,0x9209262f9292003a,0xd9f00804b73f389c,0x47430fe373f387c4,0x74961fbb220a26d8,0x1b7fdb92444c000]:=by decide +kernel
theorem a141:Q 1128 [0x124924904,0x920925154db7647a,0x4084a04924824824,0x88bf124840924924,0x920d209d4daf643c,0x6d80502948924924,0x943120e378e80402,0x506dc717b1be009c,0x5e92492492864110]:=by decide +kernel
theorem a142:Q 1136 [0x91492049052204,0x8a8922924090522,0x409084db0410697,0x1bf240f8d7f9188f,0x1373bf6c21ffa09d,0x492490a920a25004,0x9249249242c413a9,0xb8eca75db0ea1549,0x189e0a0db6df8300]:=by decide +kernel
theorem a143:R 1144 1 (p [0x2484a9240948825,0x1baecd72620408a8])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d5 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35))))))) (A (A (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44))))) (A (A (A (s a45) (s a46)) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))))) (A (A (A (A (s a54) (s a55)) (A (s a56) (s a57))) (A (A (s a58) (s a59)) (A (s a60) (A (s a61) (s a62))))) (A (A (A (s a63) (s a64)) (A (s a65) (s a66))) (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71)))))))) (A (A (A (A (A (A (s a72) (s a73)) (A (s a74) (s a75))) (A (A (s a76) (s a77)) (A (s a78) (A (s a79) (s a80))))) (A (A (A (s a81) (s a82)) (A (s a83) (s a84))) (A (A (s a85) (s a86)) (A (s a87) (A (s a88) (s a89)))))) (A (A (A (A (s a90) (s a91)) (A (s a92) (s a93))) (A (A (s a94) (s a95)) (A (s a96) (A (s a97) (s a98))))) (A (A (A (s a99) (s a100)) (A (s a101) (s a102))) (A (A (s a103) (s a104)) (A (s a105) (A (s a106) (s a107))))))) (A (A (A (A (A (s a108) (s a109)) (A (s a110) (s a111))) (A (A (s a112) (s a113)) (A (s a114) (A (s a115) (s a116))))) (A (A (A (s a117) (s a118)) (A (s a119) (s a120))) (A (A (s a121) (s a122)) (A (s a123) (A (s a124) (s a125)))))) (A (A (A (A (s a126) (s a127)) (A (s a128) (s a129))) (A (A (s a130) (s a131)) (A (s a132) (A (s a133) (s a134))))) (A (A (A (s a135) (s a136)) (A (s a137) (s a138))) (A (A (s a139) (s a140)) (A (s a141) (A (s a142) (s a143)))))))))
end Cp11u2d5
namespace Cp11u2d4
def R:=l2 B p11u2d4 p11u2d5 1145 11
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d4 i n:=d7 Cp11u2d5.safe ok
theorem a0:Q 0 [0x178819242b,0x83200036d020c927,0x24f427003f0007db,0x4249801b805fa128,0x17989819000752c,0x1100d015028019f4,0x4e10600b826000,0x8e351971a8e18c61,0x90680c9a19651615,0x68655c41a11007d,0x131844d0aa2110bb,0x4412c24c97a84992,0xc221125a20b44168,0xb28a2882d105b273,0x45945944d4554416,0x8a26a288059009c0,0x1f005e0975c00094,0x5132129129608800,0xad9f400cb2000f0,0xa1518047232e31,0xa288c630c8140641,0xa194400744226815,0xa2110bb4412c12f5,0xc32592d10892d10,0x5a26a28a28b28b2c,0xa289a8a21966001e,0x3c81900088a752]:=by decide +kernel
theorem a1:Q 8 [0x26120379380679,0x31a02f938a648561,0x30024c84c86ac6c2,0x628023931424944c,0x10d02c3461863559,0x8564c30c30ae1b9,0x586e36426930921c,0xd253517803f9a6c6,0xe572a0918618600b,0xca8672a19ca8572b,0x89ccec2e04aa245f,0x1813704400,0x659002b8030370,0x9e02391441b803f,0x18c619029a006432,0xae20d0c8659015e4,0x80e4b2000022023c,0x513a0627009f847e,0xe08000d832481501,0x4100808e060c9281,0xc0e2513b2db2d061,0x803fc245f1060808,0x360c9325401275a8,0x86494886765b6589,0x9d69380370b10e,0x549c530012492b1,0xe652004e800f84c]:=by decide +kernel
theorem a2:Q 16 [0x80494480,0x8740540900249289,0x28929007f80d830c,0x30924924934d244a,0x114021e601fd412,0x45086842a4892830,0x8154054014059224,0x894892402700ee09,0xc53101b02a012493,0x212037e9200ae4a8,0x4924ca1e306460c8,0xc15242a06db62700,0xcfb13a407d32049d,0xad01de4a1f89017e,0x13b264000049d8ac,0x1604e49a69826ac1,0x62b85705cac571b1,0x59006fcaccacd0d2,0x6133487009f34d81,0xb9500bc68672a19c,0x68572a09019c0af0,0x670670caedb0c091,0x1fb8000015030213]:=by decide +kernel
theorem a3:Q 24 [0xc249f049c083,0xa200c29040303200,0xff18520e081249da,0x4530000a86007b80,0x14808840e00000,0x2d0116512cf,0x602207781ce00df4,0x40d740224a451441,0x48cb11f5220a2194,0x40440ae28b0080a0,0x6033f0031c040600,0xad2e0ce4494493b0,0x2a68a244b3d80022,0x5fa000b708c3512,0x510522112522023b,0xd26120995273300e,0x1861820cc6057934,0x807014f862705de0,0x4997320a24a28e47,0x6db044972d780881,0x3f8012ee80302014,0x718e037220a20a28,0xa28828c8a2382028,0xc3011f8218602bd8,0x232451196db6cad]:=by decide +kernel
theorem a4:Q 32 [0x4e14614,0xb82be837031e075,0xc0af039e19ca8545,0x6e3ca8672a0177db,0x6c480020c0030440,0x56cc9ce0005bc0,0x280460c803dd1c8,0x838c68a219c04780,0x40a190c86410c864,0x571838e0df836e0d,0x78ad515ccafe8ad5,0x67c16704fc12f04,0x7d529820e077819e,0x5f98c0af29813ec,0xb200069c23280019,0xf4512460b61b032e,0x3b18c61b031e00,0x2061c17f40b,0xb82de0b382be0ab8,0x29e14b2f48201051,0xd9298080a8a28a04,0x5e9040ff48aed014,0xe04bfa0a91443001,0x1956009f938024e1,0x1970405039c026eb,0x60010000080c8000,0x158000000ab004bd,0x1007280203211c01,0x2740a000000a07a0,0x1195018023e08b,0xa3800c139611efe0,0x8780001810c0]:=by decide +kernel
theorem a5:Q 40 [0x220f,0xfa211340ad10885d,0xa2096097a86192c9,0x688f5125a20b44d4,0x7d45145945965165,0x135144322b077e04,0xe0ff83ef0320011,0x145d482268001ef0,0x11c320b608800000,0x8780000010c22680,0x1e7000032456000,0x6de800002a0,0x8010146000a8600,0xeb80814000000060,0x2a008068080a0,0xa8600e7ac800,0x44187442328,0x15a2110885d92c12,0xcf6186892c964b44,0x7a882d195145947d,0x451659451440ad90,0x77d165136505fe51,0x5914d927cd14f62b,0x27b665af34566565,0x9b29ac9a2b8c1659]:=by decide +kernel
theorem a6:Q 48 [0x124,0xc8ce0c2425f254a0,0x8050c340a92084af,0x89d31389cb6c4a08,0x92e71f0884424f41,0x101238050289263c,0xb665028804147244,0x2391c8e0880000cb,0x2023f00606e08bc0,0x472288351087c631,0x800d0c8659077c23,0xf9203846ec800008,0x844f02174820f031,0x3822fc23f7040006,0xc19240a80a080422,0x703064940e071289,0xd96d9681108843e8,0x92e45f10042e8840,0x408a219464a8028e,0x31a28a2194522194,0x5148a28a47000002,0xb2cb008002ac83be,0x20f000a0118021a,0x3910718d1446f402,0x50c806820d02e08,0x8000ad9f4002b640,0x40e00142a3007bc2,0xa8e465c6345100f3,0xe318640a190c864d]:=by decide +kernel
theorem a7:Q 56 [0x414a055284,0x3092ea8860549084,0xc9402a51516a5c2b,0x52c04d4a23014b31,0x5c70154c07011f10,0x70d1041849441a9a,0x739a8666a1986c84,0x92c9d75135005035,0x50203283043400,0x37d06814400600,0x1b0872128c94d001,0xa05001e70680a1c9,0x2491861863184192,0x312f00c6b8931ef4,0x9c498f02c9351272,0x3994427f009a35d7,0x338c600002870884,0xfe0000088928e088,0x33a4a002032,0x1400410c86284e,0xe2ca83919d99453d,0x8a4319ea93665c58,0x27b21eb38fb24364,0x56452d80cdc5aed6,0x603b406630196cb7,0x684df680c8612fda,0x6ca6815eb32dca12,0x7801209dd27504de,0x94a802904ce23df0,0xa0a1295248257252,0xcd28053a4123a59d]:=by decide +kernel
theorem a8:Q 64 [0x15b41a22b25d6c3,0x70b5d1c1d6c9689,0x2eb64b0592f52582,0xc97a92d925c8be4b,0xa7c964b05b24b25,0x92c964b2592c9722,0xf92c964b25a20cc7,0xe8867f5b088d9226,0x3df451452219bd6e,0xcbe3df44211145,0x3a9014eefa82471e,0x864e18f862f5b0c3,0xc3070647be530bfc,0x2f70bbc2e765d750,0x311442bf75d45769,0x1a4177d4157baea7,0x5df1a025c2df0b5c,0x13101821890b3dd4,0x8a2910b1eb782288,0x43057f8944a24b9c,0x7c1202215bba0901,0x5780510b123328a2,0x8a28a2110a9d1258,0x53e090a5d10a3d10,0x8131145228ef5148,0x934845145228a291]:=by decide +kernel
theorem a9:Q 72 [0x800002600340a68,0x6de0d3186ce01100,0x98c3d0280410e1a,0x9441b2500c941a0,0x5347601541028f40,0xa010063c104089a0,0x9340a6a2c9359920,0x65b649b035f34357,0x244888aca64c9498,0x4a25324d928ae302,0x8a06bf098fbd490,0x33a0650150150064,0x8096dc27d525449a,0xa02db8928927526d,0xc10404824d029a1a,0xb926b33278064819,0x6d93e81493403212,0x894c9364a4832524,0xd92920c951f64a48,0x2894dd01131a0284,0x5661108808a20232,0xa02a21108808cc7e,0x160c9c00020c0006,0x8a24b917e00c7d1,0x881110ca3250402,0x8e31a21145105145,0x10514510510d3c22,0x6302a33af8442211,0x98ffd0cfc8615443,0x370c5c2df11ef858,0xe8845946544d442b,0x731815e8854e8a22,0xb29a28849e8a28a2,0x4f80187fa892d14,0x412d105fa3525e31,0x92c30f12c96892c9,0x7e92c97e92c964b2,0x5fa4b2592d144347]:=by decide +kernel
theorem a10:Q 80 [0x820a,0x50a502ca8b444975,0x4907ce10a83cf943,0xaf81c3c0a5862215,0x3c4b38a586a2cc35,0x2cc571c440ef9207,0xbf21b03c7d43a724,0x37f261326ba924b0,0xa7c984cd4949c266,0xa4b24b0592cc3d9a,0xcb25987bd43ef25c,0x2497019648838a07,0xcf090f7d4903b791,0x4b5085484c49481d,0xfa309f52503d7110,0x150053a901ce0411,0x40f3e121e3a9240e,0xfc33a06501501500,0x64903b70486ef09f,0x5495126a80c0a5e2,0x4a13ea4a52ea406f,0xc10404824d029a1d,0x7926a4c3a700c903,0x9f01cb871e4fa052,0x4d00c86928851e49,0xb252419292698fd9,0x2920c94da51f64a4,0x82881af83870dfd1,0x9910840dddd77659,0x528150405c24baa,0x218a1b7815240584,0xc10d52a96188c45b,0x86a980cf88334367,0x868821a30820d416,0x739a8666b35d4925,0x88201a81a8004065]:=by decide +kernel
theorem a11:Q 88 [0x90000003201,0x60208206ca92420a,0x10a1900000404586,0x8800001be8340a21,0xa0d034219b212889,0x28364a00340a6883,0xe003de0d0207924a,0x4c954619060dc0c6,0x48c4bc3138c64eb8,0x9c498f3249a63105,0xd127239944407069,0xa0d37338c7000000,0xd029a20f834c620,0xb8144341a061e814,0xb08721288364a0d,0x928340a05028f40a,0x500878000103c22,0x2038470c001a6186,0x1a00003200a00a,0x3200140142555f5,0x2082082be8152a15,0x143ff428672a9250,0x98433400002d80a8,0xa8340ac0acd0fdc,0x1a1902b1e82c4106,0x1ec344909444f441,0xe8005600a0005590,0xc85590ffc0a,0xc161fb80441060cc,0xb55358155c402212,0x88667a018430190c,0x81402050c8140219]:=by decide +kernel
theorem a12:Q 96 [0x127eb70092edbc4,0xa063a9028baea047,0xa247890e23fd6c47,0x711bc18db3446711,0x7c2622bb25375d40,0xa323aec951268215,0xfbbea095dd753aec,0xb3e80ff106022784,0x4447d20098c0518d,0xd043f186000a0020,0x92000002b,0xf4410601300c84a2,0xd821b88430c8140,0x686406402a92492,0x3008305e048c4bc3,0x2c910bf1389c0b2,0x4dc482d12732882f,0x220115804560c104,0x10de122178904405,0x449a24109e13a065,0x4950040062303292,0x2c49229228542a1,0x50410405340a8502,0xa140ad0a05342950,0xaa12054280000030,0x29000f7068341a0d,0xc834320d1350681,0x820c1621b2128892,0x880d001a00a00045]:=by decide +kernel
theorem a13:Q 104 [0x40,0x24504cf84c8bea41,0x23df892919460354,0x950054964263df80,0xb680a80280b124ea,0x51efc820820f610c,0xa6263829b3253c04,0x4106298f65a0580c,0x8cc7be0b73d00c21,0x8f40a01028f40a01,0x53c4aa8914926d2,0x5d27138927224544,0x8a49389c4e249d36,0xf923043091f86848,0x1b08fde003064902,0xe068201121c6189c,0xe2713b6db6c4aa4,0x8a4897e4896e4e27,0x13a6dff44a794957,0x3248b8d255c24f88,0xff844f2718ca7890,0xe1c96d858f89097f,0x6d81072422023ee0,0x68c63c057808ee88,0x446186180000006c,0x257d6f5c2b00bc68,0x5e3433a3f715b11,0xbc088f830d91860d,0xff60eb630ad80047,0xee001819b7f094f5,0xbce840a2db271289]:=by decide +kernel
theorem a14:Q 112 [0x90a904430,0x2a142029a2148862,0x89be3089e0d483e7,0x405427bc0b7c2b42,0xc0298641a006289,0xce0027f358106689,0xae48111c906920d8,0x1ef886c13bc90b5c,0x904c261a4c349651,0x5920b8692cc3518,0x4a201144124504f7,0x8489dea43609020c,0x43f880a8935481df,0xc6740ca92a00a843,0x902cf880a802a281,0xb44829d481374800,0x2cacb0080a8002a2,0x89ce10165a402110,0xc602a140288683d7,0x5110ad0282081402,0x190282050280ca15,0xa85410150405344,0xa8506a1429510c51,0x37e12100280000c0,0x14004be6a0d0c834,0x320d135083344d71,0x80124349444102a0,0x34000022c813104,0x107b210989be026a,0x89af0181383d9084,0xd7605579808883c4,0x8b6420190803d028,0x40a2d02804024f2,0x482080a70529a2c3,0x2c88263194c49198,0xf7c1b04cf29898e2,0x10c000a60d028ae3]:=by decide +kernel
theorem a15:Q 120 [0x86886c10d9,0x242612a0b1f247de,0x1900202a00c92b71,0x280d6d282dba5295,0x223a44922a789182,0x702e0349c0b80578,0x1249223b9309d49c,0x9384861e4c26124c,0x2613ec241ff905af,0x82bf8ade2a3c3706,0xcd6c56482e1a4b30,0x5735d64d49ad88de,0x4cd4982d3c84d6c3,0x72613059f261305,0x97901e1383808b1f,0x248a0b0f0915fd0a,0x4e27fc24b6a7a898,0x540648233c517689,0x8505ff124287c493,0xa902bf2402282bbc,0x2456f524813121a2,0x2fc5215a1524817b,0xc49427d503689054,0xa59103280a80280a,0xea40abc813924261,0x3ec159c55f155c98,0xfbc54f151e030272,0x40e7c9125c264fb1,0x76135d930ab4c064,0x2432f0bbc92dcf49,0x604ce2938a7ec93,0xec5d920c14dc237f,0x678c9041f7053e0a,0x5f83149db6eba811,0x15e3a82e78e828f1,0x2428f8a2f5b143c5,0x750113fdb630cea]:=by decide +kernel
theorem a16:Q 128 [0x428400a051,0x45df000029aa5944,0x206092888568154b,0x28bfe0dc2f78355b,0x2e2c00019f9aeb35,0x482412202496482,0x64346ba8bee4b205,0xe7241605d45d7259,0x2ea303930986a30,0x944022c104186340,0xa68bff8d545f700c,0x9890dc4eb40b8d8,0xc98d90e06424a38,0xd90e0643ad92e070,0x32f06185efc05e71,0x3228818206220986,0xe0c93254012718c6,0x2513b2db2c82940b,0x28bbe82104975175,0xc02ad02a52a14426,0xa8142a950aa5cca,0x96022a51180a2dc0,0x55301c0c7a41b485,0x490a924ea5121521,0x5242a4944a0b1e92,0x159d14f0400123c0,0x64ee82ef00848b9f,0x20abe19103280b01,0xa80324121e292c24,0xd418fc51451047ea,0x2de85c742a42a49,0xb7ea0b1fea161c5,0x77155d0a29794c51,0x7561a9552ca94b04,0x9f11fe1a92819b86,0x2f104df14081c167]:=by decide +kernel
theorem a17:Q 136 [0x9a834,0x1a0d0c834320d100,0x1801019094498018,0x29b48004c3e01,0x150954a7b998050a,0x7b084b04b000e518,0x5d4a01485b742497,0xf02054b014660780,0x8054aa1a8c52c48a,0x218b28a28a2b14d4,0x5fa28b5e28a5312b,0xcd56594d0d1cd971,0x668a6b20ef8360ac,0x1b0d0ce8fdc02e1a,0x20b4e0d819c21a10,0x6cc84d6c41062700,0x41800493f0121cd,0x60ae4167e426b64c,0x260c4f359a92c92e,0x45f24170d9ac2592,0x5933527564984c3d,0xea30f92e124b96be,0x4b28c2e68b2e69ac,0xc7ee0b35941ebab3,0x22f82f5675187c16,0x6b26b2c9b4a2c862,0xca28a2b228a2c78a,0x2b336f9a43965366,0x3f365185cd15166b,0x332bc000000340a6,0x8bbe0d318c1e0110,0xd068187a0502c064,0x25106c9403250681,0x402051e8140201a7]:=by decide +kernel
theorem a18:Q 144 [0x428a,0x3b428950a0542835,0xa053463f42a4281,0x65410a10a053424a,0x1210000003000073,0xcd173cd3598fdc16,0x6b283d756645f05e,0xacea0b35934e6c9a,0xcb26828b4290d24b,0x2843f50a92161225,0xfc352150cce8542c,0x2992ac352a940d3e,0x22dc53038e254281,0x50a05685029a32fa,0x148610a1042814d0,0x8542a8484000000c,0x1bf400b2a0889,0x2ea92150caf28c9e,0x8412de04a233afc3,0x52cd4aa596070d44,0xc70d4b3971714441,0xb74290c647428145,0x45a140a2b45a140a,0x68c7e90a05942142,0x140a684942420000,0x60000d7e088000,0xa2b0cb205bf00605,0x3c31b808e44d4513,0x5118bc631800d02b,0x6815b20ef8341a0,0xd068641a19068868,0x340c0016484a2209,0x28001a00124f8045]:=by decide +kernel
theorem a19:Q 152 [0x4c26684d5555,0xc7d5551a9c69f1a1,0xc26aaaaaa33f9a63,0x360653359359077d,0x95715400a8d28006,0xa7249c20520c0033,0x1a30982600000200,0xb10d42469f24,0x6971a3c2d4c00938,0xa6020292492b5311,0x30a9014107c24104,0x98a200002ac0687d,0x8002e405c095b000,0x8000008068000340,0x40000195405030c,0xff8138c68004a249,0x5231604906e0090,0x2bd81d14535001a0,0x68029a32f834c6,0x73008868340c00a0,0x580c84a220064a00,0x40a6d200040cee0,0x1160341a00340340,0x14d18fc1a6339804,0x4006000a01909449,0x928064a0d0010280,0x103378045428bea,0x140a8502a140ad0a,0x53465f42a16d410,0xa1042814d08542a8,0x484000000c0001d7]:=by decide +kernel
theorem a20:Q 160 [0x30d8618608498,0x602bd80ad6970556,0x37044c9910ca5b68,0xedce80ec68030d8,0x220b011660d422cc,0xaa226c484000000,0x281b020000220,0x30d36251000000,0x680c800c601a02a,0x480110481a044925,0x145145127228e651,0x44160008855102b0,0x45124126349a23,0xc63003c68149186,0xc7c35a107a1261c4,0xe31926e94934c703,0x449456649a89a8cb,0xadb64471b1d1035f,0xc7be23df011993b2,0x49822000cb205615,0xa8540d6e0000a61,0x50ae09a391c6344a,0x78c6894d13400cb2,0x190ccd9e35b8d5ee,0x8643203a4c241764]:=by decide +kernel
theorem a21:Q 168 [0x19078562b630c30c,0x17b500bda86730c,0x964b2582c9630258,0x30c00302631bfe,0xb7046de084453a93,0xb822882423ee037b,0xc7be098322194718,0xc238c68a2894d145,0x129a28a28a24a249,0xa37be0c66592514e,0xba9d24944c10d02c,0x341209049bec842b,0x20dde48241211661,0xa49aae30d24d929b,0x344c70934a70992,0xa21a3a24c2492552,0x552491b9f1389c4e,0x24960b275c936712,0x55cc92ae5494992d,0x864e05b24e27124b,0x917c9789c4bdb624,0x13413091bbc9c373,0xc84aa48dbe36b938,0x98a424926125b5a9,0x8493141b3c98a124,0xa26044221a3a24b9,0x17c40367a2101110,0xca3254014718d108,0xa28a45145228a291]:=by decide +kernel
theorem a22:Q 176 [0x3a7fec747,0x64338002447128a2,0x8125d75d49d25226,0xc11088e7e892c73,0x703978e4e071f251,0x82311c4a2634514,0x8c88a3ea29146945,0x1f5192a241451e51,0xd6a3255814718f01,0x86186038b8084983,0x2b4a3224a464256d,0x34d8d0070f186182,0x2cc1a844161104bd,0x96492000000001b,0xe2e111c3c,0x6000466249186,0x2800803d0050,0x103903d00500100,0xc682082940a8ca23,0x2ca482150e0ecb6e,0x4a22694e259c350,0xb2c50d44d67186a2,0x98ae38894c01141c,0x1e131f7a9206440c,0xa02a02a00c0db8a4,0xa893536e24a249d4,0x9b64824c60544618,0x631fa490c2b86ffc,0x31386649971a498d,0x1451351c49bb6c63]:=by decide +kernel
theorem a23:Q 184 [0x2080000005680a02,0xa80a022113200000,0x268844045,0x900d08b201a8825e,0x186084d89c000001,0x40000a0000000220,0x23861b09b1382200,0x7670003406400a,0x80680a92c1200811,0x240c892c92514514,0x6507449c8a399451,0x58002215440ac00,0x11440000ece11941,0xc2386000d30c3000,0xf40140140e40,0x2802845108b2884,0x423e8ebe074f4473,0xf42128929188a263,0x45246226a219889a,0x8864221988c470cf,0xe3aba3fb258e6f11,0x2712f42582592d86,0x4b90964b2496c92d,0x105825aa4b441689,0x2d165125a2c92e12,0x4b10900a2075f1d5,0xe618747d100224b6]:=by decide +kernel
theorem a24:Q 192 [0x47502b00b0,0x6805834320562b63,0x570c32391446088,0xac00002a8f2f5,0xb8236c6183a902ea,0x36274c110060c92,0x150078f1814c9c15,0x6d924c276db6c131,0xe3f068e6594512eb,0xa9d24944c560b027,0x24d34c13561b15cc,0xc1704d5c62b8d8ac,0x83c3e56609ab3426,0x133487095fb4d89d,0x72a0178d0ab38e54,0x338d0ae54123bf81,0x5e0ab3861b6d8604,0x88fdc00000060426,0x9848f0e4e1dfe42,0x4d247772714c98a1,0x32124c86ac6c2628,0x3b79314249448189,0xc257e11fb8300183,0x248150141008ede3,0xc4a071289d96d96]:=by decide +kernel
theorem a25:Q 200 [0x20020,0x8224e028c30570eb,0xe07af5a13800014c,0x6405406400c8000,0x1a1f0c6c00222bc8,0x8eae88f4f013a488,0x928b28a20b08aa8a,0x20b4514514612880,0x3d78f4e01210e,0x8ece670c3024049d,0x49d2522400020804,0x400ca02808e02a26,0x400000000000264b,0x11640351088258c,0x68c369b120000000,0x2490405428405,0x3420860994c2480a,0x879f663df0ad0530,0x28a00298559c41a0,0x500a7045079f84c8,0xbea411efc4948ce8,0xd52540152591efc,0x494493a947bf95c2,0x9248c30c15f44b95,0xce141b95c3cbe27,0x1a4ec000020c0015]:=by decide +kernel
theorem a26:Q 208 [0x7ff91891844223,0x12c97bd84800fa6c,0x417e0e58f1fdc60e,0x46cd6c0af0723649,0xaa21104b2592e56,0xf13831dfc978395b,0xc4e0c6e7c1c98390,0x1e1383d360679f20,0x9f063ebc0eba8125,0xd449312449240fcb,0x1f911ddc9436fc75,0xd4eb2190000ea4eb,0xa90d2fa4f4817203,0xc807c18ffe3fb838,0x72f909cebbad4050,0x64270daeefa86bf1,0x49e01fbc2aeaed0f,0xcee93ebb0368905d,0x9cbbadf1a1abf0d1,0xe3efe0c7d725d750,0x24ba8991244923e7,0xd6c50f1f1d40636c,0x619d507bfc1b6dd7,0x5031d51d762487b7]:=by decide +kernel
theorem a27:Q 216 [0x41f8,0x4514491845a4c,0x36217c017631806c,0xc4278d8c6000001a,0x9c964bd061062510,0x857889a030f22a8,0x423a2014d100867,0x91146128e9b01061,0x885fc0857011848c,0x103a4c4a26123128,0x9dadd25581dadd96,0x830c427e04238989,0x240c14848981bb05,0x643500663468a6d1,0x4d96c3107e841814,0xc608844c830c360c,0xad2e0aac68089901,0x290020232a203b04,0xdd01d44a002514f3,0xe40b94f14e493064,0x7b21900004a2892,0x2ba9c92a12db008,0x3744a9e7fd209c81,0xf201c0fbec94c7cf,0xa8f7ec94e054045,0x1450f2f20f1e3c3a,0x286ff906f71bbc6c,0x74a001f06b72469f]:=by decide +kernel
theorem a28:Q 224 [0x32,0x3000095014035014,0x9e3c00880820280,0xb48000000000131b,0x2cb0011326098044,0xb8080a4856056054,0x44c84a534d82688,0x15a02802b4050,0x88f180410140011,0x3200000000004c22,0x8824224b0db44887,0x42448c889a11451c,0x6348ca8e31c44d98,0xd08e31a511889268,0xc43f800560015a02,0x802b4050278f0110,0x1040501690000000,0x2782200005158,0x659041b8005c43b8,0xc023919710de89a8,0x8c6302b028a00158,0x559c41a1906815e0,0x88000ac0a1502865,0x9041780050a85704,0xc047232e31a26a26,0x8c63028a0034320d,0xcab880000083f08,0xca0e11c30c00d362,0x4618000003d00500,0x1039015005001015]:=by decide +kernel
theorem a29:Q 232 [0x106d0a,0x90a8361b4837144a,0x542ba453a16113e8,0x552a41b9620da4ea,0x4a2486c709bd2488,0xaf49075114e94292,0x49246e41b4942902,0x91b1d0924121afc2,0x67823df91d52924c,0x93e093042489f241,0x914049d09e660512,0x6852204c7bf1efa0,0x4c525b2db64d35b0,0x5d25b200e121bb54,0xd31b0db606a3b31b,0x36a6b62864a8542,0xa01a0030d8410425,0x42801ca3b428019a,0x3b4284106c90dda9,0x18000001,0xa0111e1164238618,0xd36246000148000,0x2032000080a80110,0xd0278f08b200,0x1809b13822000000,0x101900004054001,0x9000000a80a02a80,0xa0111e0601040500,0x44c800000000013]:=by decide +kernel
theorem a30:Q 240 [0x261247393a3,0xf784931422dc9d6c,0x509e413146d93142,0x49448002184237d0,0x16018d1829040000,0xd88d718d276093,0xc30d31380820c260,0x20c311bf811ae262,0x40c14984c0dd82b2,0x1a80331a345368b6,0xcb60880680a81400,0xcfa08cf083005c13,0x4513519513513,0x70c630c83403432c,0xa2c1a0d0c9a8b011,0x231d131844d0aa21,0x10882592d264bd49,0x69325a4c221125a2,0xb44168b28a2882d,0x105b27344168b289,0xa8aa882d14514402,0xc919e463917f0116,0xe0004a2892642528,0xa146a22bd1a4c93f,0xd8aa35285430a50,0xc9142942949106c1,0x4a48a44709dd444a]:=by decide +kernel
theorem a31:Q 248 [0x241228208109024a,0xc48c6a8483e50d0,0x85a301001b010983,0xacd33b8c300049,0x8a120f34ceea09,0x2284342152689283,0x815405401405912,0x44a44a850a90a924,0x4a90fa8d50a23fd0,0xa494e2b0d4aa3524,0x2925390d4949106d,0xb6383a8a13008a11,0xff0999dd490486c5,0x215a152449489264,0x40aa02a00a02ba93,0xb008a12a4302a47b,0x88491ce305219242,0x48cf52484a1bfe12,0x13272a477e2747ef,0x861a121324924924,0x9231e698924626b7,0x211ee477c26222fe,0x67527491098dbd14]:=by decide +kernel
theorem a32:Q 256 [0x60497e0,0x36104260c02b3123,0xe26344c63000a049,0x8698937c092f8345,0x34d149a1314d16d8,0xd925581925022849,0x3cc48fa121ba24a4,0x912506101a80a802,0x80b2248948984534,0x514554534d788b08,0xa2aa133618dca29a,0x69a68ec7170dbc53,0x45355342669aaaaa,0x9aaaba9a93555555,0xd470f0d9cd54d54d,0x159aa8acd04d6008,0x30848bc02a184120,0x4e44004c00001b12,0x1e21b30820d82a30,0xc15d82b8604e020c,0x3122f8121e203401,0xa2130981bb056435,0x663468a6d94d96]:=by decide +kernel
theorem a33:Q 264 [0x13581384b7c3,0x7324ab9586e562b3,0x581384afc37125e4,0xa4f2b35cac09c989,0xd3409fec3c784cd3,0x4da030c02284bbc2,0x496f524121b14856,0x8549224a0e8e1dfc,0xdea4a42c88154054,0x140575274411425,0x9e0257d411015015,0x491252076f125899,0xad50d58150dc9684,0x5345945318a6c0fd,0x361255c5251d066c,0x32ca69a69a3b1cfc,0x3af34d94d31ea132,0x53cd24fcc6a9aa84,0xf5d5549abaabaaac,0x7370e9f549eaaeac,0x3d55619a0c0e4114,0x255e124a7a924521,0x5a15248928397873,0xf09f525291c7c99a,0xd50d58150d752770,0xc4e251f024fc1266,0x25024e989448e4e3,0x8fc7494eed6e5b5b,0xb1ba4ab03a4b248a,0xc100909372509125,0x16101aa124e10162]:=by decide +kernel
theorem a34:Q 272 [0x93586eb88,0x361ba82412091350,0xac048241311359c6,0x1a4aa0d25586a26c,0xa0e20bc261a4c461,0x2881454900280281,0x40029a1042815420,0x34240546cc15a05,0x143ff003228541a0,0xd0c8a8b02400d068,0x54000d0200680980,0x889a687ef09560,0x8686702c2b0d0ac3,0x40000229b09b098e,0x1319ac9b0c2433de,0xbab3082c17a9ac9a,0x3b0590fbcd6416cb,0x2920921544904896,0x78924a707750ebe1,0xf3a0854897784c75,0x12ff007400e48242,0x57e49049463c83ab,0x87bfa006c84b7938,0x426138292850c692,0x44300214225fd214,0x48d4920a2410210,0xb094920f5d402017,0x2850aa142a4912a4,0x3ea3542897742925,0x38ac352a8d50a259,0xd0b093786c351a94,0x9106c74f0f3d4509]:=by decide +kernel
theorem a35:Q 280 [0x42,0x4264857f609d1fb8,0x2604c9269e698,0x9249249c4924d6e4,0x26fff64cfc0ea409,0x2ea84c6d800124c2,0x49b72747ef09265c,0x9dec509049276261,0x25b5a984c51b64c5,0x925124d7934e4cf,0xc04cb800124baa28,0x4a512468151a1024,0x437d50a850a92821,0xa0144c7a361b0d86,0x805548d92294545a,0x221ba8a131581386,0xc9313a426e909878,0xae649572b15cac56,0x409e272b340992c4,0x2f9a69a6d0134086,0xc1098f8098702436,0x290a0281248ac494,0x8213c496102a80a8,0x280b92c85080140,0xa00005342940b2e2,0x502c2060ad46a35,0x2982b40aae205068,0x140a3b3883e01a00]:=by decide +kernel
theorem a36:Q 288 [0x90a9,0x40541014d50a02a,0x6a4821640ad028a,0x26f8000000604098,0x6800d00d8043400,0x4c69a26bcd04184,0x10000022a4a142a4,0x912a43ea85428549,0x4912273d1a494e1b,0xd46a5092539106e,0x3df1e7d45098ac09,0xc364989d3409c271,0xe2b99255cac572b1,0x5902799274d02783,0x917e69a69b406102,0x1b14273e124e3a12,0x1b12524915892937,0xa9290b2203501500,0x5015d49dd91002a1,0x5028019f4135e304,0xc0b8261060044c79,0x1971a8e18c619068,0x540659458341a193,0x5160224d3a21544d,0xaa2630884412d86,0x96c84992c221125,0xa20b44168a20b451,0x5a20b64e6882d16,0x5135155105a28a28,0x8059922909521915,0x26fe4249b782450c,0x26bd492404928797]:=by decide +kernel
theorem a37:Q 296 [0x988,0x9849c50393ee09c4,0xeb88158151002492,0x4c8496f4920f8e4a,0x24926427fff63f79,0x3eea021d5098db00,0x2498493de4e8fde,0x124f393be4e275e1,0x3090492498496d6a,0x613146d931424944,0xa42a850a942912a4,0x3ea86135a850b0a4,0x85921a912ee8d24a,0x70d86a0d9b035383,0xa91071541b1ebc4f,0x7514262a13c604e1,0xbac90dc4e86e8138,0x4b7cd7324ab958ae,0x5604e518f31263d0,0xdd0263d389df34d3,0x4da030db6ca28a8b,0xf4d54d1450d8a3b1,0x40768a28b2c0c97f,0x94d959145159139c,0x5508405410244875,0x508b030a18413225,0x9a0985435252441,0xb4655142604cd55c,0x81309cc4e9a4d759,0xb59a6ba6b26274d3,0x525eb099a69b4061]:=by decide +kernel
theorem a38:Q 304 [0x4924931138a2f,0x26124f7e24924991,0x69141f7c7bf44c52,0xc7e2747ee30db627,0x4d89d360f0736d34,0x4928be58fd9d43e,0xbcc492ccc4a25d76,0x248924927138a64e,0x9922e659249c4e2,0x49b7ca930e271389,0x239f1a4c389227d9,0x2992c94e5d71713b,0x14f1b858a4909851,0x3942ea427fe4249e,0xf10484a1f3c9287c,0xa0f84e281e627f60,0x9d1fb80012492492,0x4d6e4289ca1f1fbc,0x404f3800124ba850,0xf2629094a0049309,0x285c9c507c1fbc13,0x89df048560550560,0x4924926125b5a98,0x4c5050f262849289]:=by decide +kernel
theorem a39:Q 312 [0x4,0x9042496f92090d8a,0x43352a49145080f1,0x57e609a8a42c8815,0x40580140501dd4e5,0x285250a44342950e,0xa14bfea85250c285,0x5092af0384dfc09a,0x4a152a8611ef1114,0xe40f8aee4038aaea,0x284a5729948e6c35,0x146e2a2e006f2409,0xc92086886930950a,0x5f92090d89406489,0x429fe60e3efc94a5,0x900200a02a752db0,0xc4aa4cc13242b09c,0x3130984923ff8a9e,0x485613304c991e24,0x2b31a48566346f61,0x2017c84bbc09c902,0x61386c09929eab27,0xf64c09930a779027,0x35813248ef26130a,0x6f963c56f1fdc547,0x84ab098533cb1ecc,0xb1e0b2558692ac36,0x50f84cb1f01297e1,0x4af2c78e3f1d5052,0x775d907dd5da907d,0xd76248a4f291e58f,0x25d43f7ba93b1d76,0x41f00049147e9075,0x146e92a524123524,0x924ea4a105d490fc,0xe29ba90c83e10156]:=by decide +kernel
theorem a40:Q 320 [0x204d5c,0x6429de6649d0dc13,0x564d75926b89d0d9,0x313a69084caa7c18,0xb4f34d34da030c09,0xeb8c8537ccc93a1b,0x826ac9aeb24d713a,0x6ba42132a9e4c4e9,0x83167e69a152fa6d,0x2184a8f90a9f80d9,0xa6712c782412249,0x26b249142a5e609c,0xd260c59793252c78,0x819242b83200036d,0x9da13b07307a4d8,0x9254285485492252,0x297d0a4b31586a55,0x1a6a50c914294910,0x6e12a3e79f163d45,0x94924944a128bc9,0xff8924a14943124e,0xa209c58743dfc8ea,0xdc813963ff64c26,0x49204e4813924926,0xc57fd3064e9a249,0x28524a1495a90aea,0x51250a49042a42c4,0xa14be9249216209d,0x440b8ace8a603a05]:=by decide +kernel
theorem a41:Q 328 [0x22a6e30d13506,0x9b061049acd46ace,0x3150ac542b3586c2,0x70820d485717dc00,0x406584d629a2,0x8a2aa29a6bc45860,0x62a2c554266c32c2,0x69a69a3b20fc5df1,0x4d14d56134584662,0xa2e15426ac22c22c,0x2ac2a9a09ac870eb,0xaab094c5d7155155,0x5612df0dcc92ae56,0x1b958acd75935c4e,0x9ae8139313a6813c,0x18b9f34d34da030a,0x42c2942912a42135,0xa86181a35428868,0x58138ac352a8d494,0x32435252441b6d8b,0x8ea2849202249c54,0x382714c4c1381500,0x92499092abf49210,0x6e4a90942c292161,0x81a85250c5106e12,0xa3d426d2914fe892,0x9c885469a9286488,0xd4a48a44716dd444,0xa50a152152489521,0xf512ee8524a71586,0xa551a6a50c90d494,0x9106c82f16bd4509]:=by decide +kernel
theorem a42:Q 336 [0x1043,0x40b0d18618d56421,0x5930c30c2b86e355,0xc61b8d8693093487,0x349710df34d94308,0xcd216149432446a8,0x6149430954e886a0,0x4e446a52440a21a8,0x1391432238c4ea22,0x54904342a4824122,0x4566b3524130988e,0xb095613017a92ca2,0xb25580b34664ab0,0x17a8cd184a201952,0x48a974a14a231284,0x163348f60b509710,0xaa13da47b53525c4,0x292cf6a234967b96,0xbc61f51424b41b16,0x51d8b28ec5345345,0x945943654796c070,0x8ab394d94dc5ca6c,0xe598fc61794d09a,0xacd399aaaaa9aaab,0xaeaaaaaaaaeb2838,0xc1e6aa6aa68acd54,0x566826b861161198,0xcc545c2a84d53458,0x4521abaaa68ec121,0xc3aebac24338c0e2,0xea2aa2a942340a82,0x184975508a6b02a5,0x2a145109891a8dd2,0xab8a361a8d42a84c,0x45bd290be2ffa8a6]:=by decide +kernel
theorem a43:Q 344 [0x127520d848368,0xa00492491492492,0x50950a15216150a4,0x89521f54309ad428,0xac74292538ac352a,0x8d35250c90d49432,0x441b347644b8ccea,0x284c26b14d145155,0x14dc45161818a8b1,0x55099b0cb09a69a6,0x8ec88f197c534535,0x550a1542854a1489,0x52109a35428abf42,0xc09c561a9546a851,0xd430270d86a3529,0x220db6c657514261,0x14d171945318a6c0,0xd566c255b8a13419,0xb0ca69a69a68ec88,0x7193cd34d34c708a,0x6b34514554534d78,0x8b08a2aa1336194d,0x34d34d1d90fe3238,0xa68a6ab08a69ac51,0x4554537114584515,0x5099b0ca69a69a68,0xee78f18fc5345355,0x8ac1604e49a69826,0xac362b85705cac57,0x1b1590aafcaccacd,0x984cd21c43bcd36]:=by decide +kernel
theorem a44:Q 352 [0x822548,0x5242a08052189244,0x343202c40a010062,0x4924924000000150,0x29b88042000000a0,0x141218028d028000,0xa01005140228145c,0x110000056cb2c15c,0xe00c00a4028e4511,0xa5f700e318019571,0x8028a011402196,0x400573a90a48adf0,0x914c0080a0805249,0x2908293aa7292492,0x580d2fbc1a840418,0xa86c05022236356,0xd12d925004925020,0x920922b5d250c494,0x8420524045424924,0x2a482480a0909d0d,0xa48140a0515ae8ac,0xf5ccf400a249159e,0x1001035205248d8a,0x1a9280a492491294]:=by decide +kernel
theorem a45:Q 360 [0x18,0x220000164e00019c,0x5878c8e18aff0ce2,0xbdd14400c86590a8,0xa190081402cdb6ca,0x28a2b2ab8cd1452c,0x7c5159b4521cb29b,0x69b2b229b8e2cb8c,0x500164f142c7e42c,0x5c0101a82b033249,0x228583931131489d,0x49242ab52492c496,0x1f12152a8542c655,0xb0542a4583a15435,0x44434a131453909e,0xb560315ff86b6018,0x9c05704011246db2,0xd96c82940a821815,0xef02942a92104485,0x52c349b61aa54a1a,0x4c51434dcb344804,0xe2195de09c530040,0xac00924924cd4c92,0x15ce4a4a22494015,0xdea4292412952908,0x2924ea456fc49029,0x14c0080a08052492]:=by decide +kernel
theorem a46:Q 368 [0x9249169,0xe9dc1001d0ea40a0,0x5028154a2c7e7aa2,0x48b4f49249429209,0x49d80c06030b478,0x58b93ec2b7f22460,0x8121167fb084e070,0x381041d4e2c3f009,0xe8b3f448a9d85d76,0xa6000e8752050281,0x40aa5160e023fa00,0x800000000b81c0e2,0xcdc107538affd2fb,0x8059b800d000c123,0x9d8000000500006,0x8000028406000000,0xc0181c0e2cbc107,0x538af7c01fa00000,0x59781402100100,0x500a494372b6500,0xa0100d008040a01]:=by decide +kernel
theorem a47:Q 376 [0x216df142d9c092,0x48a16ae109105216,0x8e4c24b6a24a0828,0x20220b268a04c09,0x248a10c08268a5aa,0x48a04a08a8020220,0xa90000000ac0a010,0x82540080a8141b49,0xc01468140028045,0x2050a80625052,0xd7e135300008b3f0,0x41041041041a6927,0x92406f45afa25675,0x48e930a75da9840a,0x502a945abae405f,0xf702550000150090,0x6e098db6d8dc6,0x926aa0b370150280,0x2a1557025500001,0x50082400000a8071,0x399d85c6926aa0b2,0xf000540202a01008,0x55500c298c59fa04,0x1041a4b27015cae7]:=by decide +kernel
theorem a48:Q 384 [0x21,0x5048c48b97412492,0x8a4101705423144,0xa526449001452149,0x171e100103500524,0x8d5143524a029451,0x2752482610410813,0xaa06a1026395790,0x8d4a410a00000500,0x502d028a82082a6e,0x28120d89309245c3,0x9a5bfa50434245bb,0x9322aa548592534d,0x71552c92c529269a,0x804543d841041015,0x88028ab522ddc24,0x8928a9122924000a,0x8003200415a05030,0x4836921ad080a050,0x2b2000285402d7e1,0x2530002083496dfc,0x80ee577a49249248,0x54824e969e9d0020,0x5028154a2d9d733d]:=by decide +kernel
theorem a49:Q 392 [0x80,0x23049641049cb819,0x901aa4b2204a4612,0x8c580002a02acb8c,0x190e8168168c32,0x3cbc3174e8a2110c,0xb200ac8028a032c8,0xed0000000340a6e2,0x108d06808002a05,0x248400a840a00145,0x8a00042a0d3524,0x4521492413091b1,0x485249280a48b8f5,0x14510080a8028029,0xd49209a4925a04e2,0xa904d245cfa5204e,0x2a81492d22aa14a4,0x84582a06280ad0c2,0x21148524904c200,0x202a00a4904a450d,0x48150149170e9248,0x949041040906c352,0x63300a48b9f08410,0xd00a491320263054,0xa8d2e5cb7f52426c,0x658a02ad24d3401,0x1485248200202a00,0xa0a286a492492252]:=by decide +kernel
theorem a50:Q 400 [0x4660,0x4641217af248a485,0xe7a9002a40ce0aa0,0x2c00a24945664a92,0xa28978ea43540118,0x24b041040cc1a035,0x494290bcf88448c2,0x5189008641041240,0xa02a4054a5190952,0x52482446539935b,0xb177f30000540015,0x65c60321d02d180b,0x4644bc7c8a23177e,0x1100164321900b20,0x2c836db28a28aca,0xae334514bb716d66,0xd14872cacda6cacb,0x26e38b2e314011d8,0xa176f2175e008194,0x512491668c5166a,0x4516693b0976242a,0x1420821ad080a850,0x2a1432ad06a14259,0xa15435240000002d,0x98b420a502a0800,0xf0b5056815259a00,0x3812568ae352e649,0xb61aa54b32da4592,0x52999b65bcbc5d3a]:=by decide +kernel
theorem a51:Q 408 [0x80432,0x82082880a901529,0x464254814920a248,0x65224b636249245f,0x7a770400743a9028,0x140a05528bb79ea5,0x1245f7a4906a24a1,0x92410480a9280c0,0x6030be785d793ec2,0xe3d0510512090010,0x84041280c0603019,0xcb27d85c38410422,0xc24184908214017,0xbe0002a0c0140141,0x4104104bd7e598f,0xd3196fe0000bdf00,0x406031370185e,0x7ef616ee11824a04,0x1005226e48944881,0x126250010510140,0x2600068140211,0xa004c2000a81469a,0x9226d8a534014d00,0x804d005008e40a01]:=by decide +kernel
theorem a52:Q 416 [0x1249249242a41,0x274bef4e80481502,0x8140aa5181eb99ec,0x9098a181e04925a4,0xc50b61092285b0a4,0x2f9e22628a004aa0,0x4042050492492152,0x93a603a74208140,0xa0517fe8bf75ccf6,0x484c8a49260f2549,0x955229149a125bca,0x17ef22c484d480a5,0x1289249040550180,0xc064c1f3927d85cf,0x841041042a493b82,0xa001400410,0x4135366d3cf26fa1,0x92000000000000,0xb0180c067325ff47,0xd85cb80000020004,0x324924b000000000,0x203200140040b40]:=by decide +kernel
theorem a53:Q 424 [0x2265fa2,0x408ca65b832bc69,0x1145146228986e8a,0x288c4a90044ca780,0x544187f8044c9f44,0x2264beed844c8f45,0x1e5e08e321c22114,0x5106a28a28a29221,0x1b40a8844220c7f3,0x1dcc6f4418cf6e6e,0x3ef44c5f315c220c,0x4f311f368f2e51da,0x32a2ca36a261fa32,0xa28a26a28986e8a2,0x8a313e5a28e00000,0x2ac985e00142ace2,0xc27000b4602e21a,0x386307c220546261,0x90c8340ac8028a0d,0x6ab88012752305c,0x202a0280124920da,0x4920da4906d24924,0x924824812004a030,0x180c93fe524f3008,0x7410a00a05000028,0x80a05000091a8d4,0xa4528a0d02814500,0x40000000d029b88,0x4234d06808002a0,0x5248400a340a0014,0x201000215029a01]:=by decide +kernel
theorem a54:Q 432 [0x36b4618,0x6186359c65400f0c,0x2874d5fc03d89c29,0x20000189e2db40c0,0xd57002029a9e8ec0,0x4083c657844188e0,0x300500d,0x9c6a3e58d3f1db,0x122d18d3700918,0x324c323f6d324854,0x2a49258934be252a,0x8fbd0a85ccab61a8,0x8691a4e855995106,0x9284998f16d08613,0xc80459089a3e822b,0x3345c1a1e89a0e12,0x44945148a28f2d14,0x6226a08815845015,0x144cff4b00319ee8,0x6b7033bc00960cec,0xc7032b4a8924a47,0x6da2d2a58618ce74,0x35b86089c0578644,0x2476db6d89048b70,0xc30c00666f99ae48,0x57199f862712663e,0xe580f964e2654494,0x5144547183fcbd99]:=by decide +kernel
theorem a55:Q 440 [0x71,0x39c3e70b9c1e2b54,0x56a9bee6e39b1e6b,0xf9aaf5364d47347c,0xcf732fe43764c9f3,0x1bd930be69f659c0,0x559381c006df,0x8001ace30171a7e8,0xe18cdf45102a264b,0x86406590c8640a2d,0xb68aed01aacaae31,0x5aa0336dc076b368,0xb5359dacda66bcb2,0x1bb2cb38a2d96400,0x6ff806fb800068a2,0x480b0446c6f78d8d,0xe7180176377c0000,0x375cdcf371d23,0x6fcdb736bcda7367,0xc0742a6cb864a680,0xabb71f7a28a2ea26,0xaf9a9e91a6e69399,0x9e65ba317dd309f9,0x712430181b1e1001,0x9381aef800d1080a,0x68b8361f0315c000,0x28005630028129,0x3800606bf842d440,0xc801500d4054703,0x5df2400005a00013,0x3035bc616800,0x88c12000000000]:=by decide +kernel
theorem a56:Q 448 [0x2150a924962,0x4e67890aaa6ad175,0x6858ca16426f2886,0x91cbead1756a32a4,0x2834943098a04d48,0x61ca0868160c0e57,0xc30164213358564c,0x34d21ccc371a6e24,0x936126cd34970406,0x393f042040625138,0xad4370391e43703,0x4992a24025148e09,0x9d8c1fdb06505281,0x50405441c7f02b55,0x4d240582252ca3b5,0x2c654b0d37952a96,0x5511829aa2961a6a,0x280006168000a80a,0x30c0e37010b40c90,0x180030b405,0x98005405000c0e2f,0x10b704000000013,0xad1ad003c30a0c78,0xe3702bc7178672a0,0x579502b39506ebed,0x89048000063f8555,0x30440000373c00c,0x835bc602e34bd1c1,0x9c673a28815131dc,0x32190cb2190c8659]:=by decide +kernel
theorem a57:Q 456 [0x91d8e94a954d2,0x3afc40a4a920da49,0x28906ce974a28924,0x81d6e90a9250a890,0x6d0152a984921129,0x118a046092c81485,0xb12035496204c509,0x890414a054281510,0x757c0920d8150a8e,0xa782252a954aa588,0xc34d5396a5929b0d,0x42c94dc54a8ac110,0xab274f8642acb,0x8c0074b80010c1b8,0x8632382273f83513,0xa1d1443201a050cb,0x200a1902a2090113,0xa3d027361144e872,0x54a8ae5a451a43d2,0x28acd144e7f24239,0x108a28e08802b028,0x158543215073b814,0x496e00574eae05c7,0x33a32e395c6393d1,0xe5189865138fc320,0x50cb261785432190,0x2473bc4948737c0,0xa8101aa44e0354a9,0xc8a4364279494397,0xd484f29225184ea2]:=by decide +kernel
theorem a58:Q 464 [0x4a849e5,0xe492793a02a39b27,0x5a4e3c7c22486a13,0x89443596589249c0,0x63c5f2180c89c397,0x89d2e88a476db4a4,0xedb190fb000000f0,0xf3c1ceff00300502,0x83bdc000eef003c0,0x5c434723914690f4,0x4d44e87001c8fcb0,0x6f2f1d280286400d,0x528411944145a91,0xdce82076fc83f055,0x6a95252a22b987d2,0x4793632ad44cbf50,0x540394ecf4921524,0x8ee78a250c26b491,0x32a691a94a49daf2,0x1a6a489e4271196e,0xa23b7e008924ed72,0x6122130930990934,0x9c4808caf8801050,0x49b80000018140b4,0x6767801d000a050,0x2d191c8cbad44dc9,0x10280dc7a50250a8,0xa0c3f028329c52c2,0x321b85510884452e,0xda5d4d13b1ceb708,0x86dd2d190dceaf92,0xdd190dd93a7d1b51,0x45144e8f445730fa,0x28a313987d190dd1]:=by decide +kernel
theorem a59:Q 472 [0x4b68a28a2c6c076,0x9ebe28a286c51636,0x3b4521ca3b14db4,0xd940628ecde4d667,0x78b00000a01eae0d,0x28140a200130073,0x8605843869b0624,0xd92926c940341a68,0x34dc64a0c6050c81,0x50b68ed0a0515168,0x5029a3b428568150,0x428d68150490c900,0x14516891500,0x32de302b6c11507a,0x7c05b8030032dc01,0x8b600c5b00625803,0x903a4c5000c03c3c,0x145241368b51,0xb46181368573b86b,0x400d13ad01b8c9b7,0x1e0e4da8928daca4,0x75badc6cb8ce7d69,0x6c065bc580d66230,0x1da033d1c065b01d,0xa79fda03219e5f6c,0x96e5b3c5ceff2dac,0xcb729d1e727f325b,0x801d4eba79fa4436,0x80aeba79b8c8da36,0x6d3a1b48a28928ac,0xd3ab968ef748e756,0x88ccf91510410410,0xcb6e382db608a8,0x15c86db012b3d6c5,0xc03bbc0000861]:=by decide +kernel
theorem a60:Q 480 [0xc0,0x5593f5c32156,0x5c6003edc0188619,0xc43191c31e3e0d44,0xfcf4510c80c81432,0xc8028640a9248fc7,0x4ad4aa691f7ea250,0x86920da48367dba4,0x921228e84422b308,0xacc2ab371a21175d,0x3ebc22cba7d3accf,0x8f4423dbd15996d1,0x4566a545159a28f3,0x2a2ca2b301b8d328,0xc86e89a3e8a56a49,0x25686f56eba7d7a4,0xad4906c367cbc56a,0x85241b0dc7542920,0xd86cf9f85b751aa3,0xb680f6685468ba42,0xab54a806924eba7d,0x3a4a541b41b0d9f3,0xe858cab620d54d4a,0x8368361b3e5d0b0b,0x6966a147b3a41b8e,0xa854e5a90c2687a9,0x40728b28ab3019f1,0xe68b286c367c38a5,0xb019efe7bbcb28ec,0xd599b039567cb94d,0xe606683ca0248867,0xb7a52a483690a954,0xd109247b3a8948a4,0x2704e2241368b511,0x800f026db4f5f0ae,0x77001e089cc936eb,0x4f57e515996f125b,0x48ed6eb4e57c67be]:=by decide +kernel
theorem a61:Q 488 [0x48508284210061,0x850508b1b06a56a,0x80625a90003028a,0x1901001842a48208,0xaad08fff12a0b18,0xe49f482219dbedb0,0x2a3fdc00aa0c0aad,0x6ab802801a49249,0x1fff1440350c26b4,0x9132a692449daf21,0xa6a489e42714a6a7,0xa896692940a82088,0x3fdd056a0da15251,0x24a59476058ca961,0xaa54a230d51434d4,0x5200000502800300,0x2598940145a05012,0x425528d6a4050280,0x5141a0500304d4c,0x954927364e27139b,0x59b6ea7aa67f79fb,0xfaa6c9fae4ab8fc7,0xc4e2718e49f3dbc9,0xc49e5f20fd2f6d3a,0xbc93faa792080aad,0x2a1463fbc2080a8,0x8605443080a6a41b,0x44302a3f9c68820c,0xa05143205029b8a,0x21816da2da2da03b,0x4fdf16d14362da03,0xb45c486286c076c3,0x2a780c51712194c5]:=by decide +kernel
theorem a62:Q 496 [0x10c31b16116,0xdb6d40bc58618dc3,0x6c31b09f3031437a,0xbb6d8610180c5219,0xaee2ec880000e8da,0xd646470d68651409,0xd220064321514320,0xa19494a05410442,0x4e82b506d0a928e,0x80c06920d86f96a5,0x8ca36a354a95b194,0x542a286c28a12a14,0xa8506a144a82142,0x1ad02a08542ac920,0x540000a28b4657,0x5a4db86186003ca8,0x1eb4203f950eacf,0xf6b594480000c0,0x2d1690c1ade2000,0x101f000a0510d0,0x68004540b08720c2,0xb24d80592800d541,0xa050050c81524907,0x52b52152405d0d6a,0x8920da4a24920e80,0xd22524ea080a8208,0x859a083768ec2403,0xcb680387406c8892,0xce5094b0d4944566,0xa548a339e5a26afa]:=by decide +kernel
theorem a63:Q 504 [0x2480001,0x9068559718020835,0xac8665ac8ec49023,0x683606d40032050a,0x8a00140a9249d490,0x774a06d24837a4e8,0xa10002493a04419d,0x29105f0028ac9212,0x9130a25226150984,0xc28d974924920ae9,0x6d04f49208ea251,0x5492914d806ee1ad,0x3ca8c0b6eeb406,0x8178c0312e74fafc,0x197503f1ad475b80,0x30a8a1900301b8c,0xbaa60d8f0900d4a,0x854ad4836eba81fa,0x4ad0d8ed06d0b2a4,0x8362eae201a8520d,0x86cf9f52c65db61a,0xaa68361b51d01a85,0x441b90c26c3acaeb,0x49b70c2dc3059e54,0x33ad16a06fc87567,0xad01a05fb2240018,0x3005a05b25b835,0xfc400000206e0d02,0x8140a21a05360600,0x2c2181610e43462,0x4d908364a1500d54,0x1aae2050a8141a05]:=by decide +kernel
theorem a64:Q 512 [0x15a1b1,0xda02ca8214214218,0xe94b2a080610c031,0xa41b0dc6d451000,0x140021140003aeb,0xaeca3e0080d41505,0x34514518910da8ea,0x889493a83790ab21,0x524a2ceab9d55dce,0x80dd75d75d753aeb,0xa84fe1836c0013aa,0x2375dd42fdd55d74,0x6ebaeba85bbaea1,0x5e853a12eeaaeb2e,0xaa833b282bd4dd59,0xacdd7566ebab347f,0xf9f8eebaeba79fa3,0xb9cec775d39df992,0xdcdcf371dd485485,0x4836920da4836ea4,0x93a924847a082000,0x49241b41b4836924,0xeba857a50b6906f8,0x82fa411d06c36906,0xe2403d42928ea854,0x76428daf4906d241,0xb41b42a15d750a74,0x942906d06e18da15,0x6c363b88b6a1483,0x6836a541b8ea8542,0xebd06e72737c65d0,0x1c3554cda741b0dc,0x6c361b0d86e51f42,0x7d0978508f0dc6c3,0x61b0d9f0e5b405d0,0x784d67df86c365b,0x3cde1359d7e5b421,0xd07fc5047367cc17]:=by decide +kernel
theorem a65:Q 520 [0x3a05ab,0x344221175165d44f,0xd6689bba110b368a,0x28a2b3b446a54515,0x9a2b3b7168b28ace,0xdc5a15190dd14513,0x6544e17449b6d44b,0xf2a2d01b8f5a2d44,0x9d11fca93ad16acc,0x6b4221f83bb0c890,0x18000b4507078,0xc111744221e01602,0xa2842dc000602e44,0x1d1c31e8e8ca8815,0x143fc002b158642a,0x5600619159c0e00,0x72da28a28a03b50e,0xf14514363b147628,0xed14872ca6da6ca,0x394de4d66ff8b80,0x6110191680d0ef00,0x7566b305b000c8e,0x1ad488675b6a1ee1,0x9d6da87381718c00,0x68a0df710c308b28,0xb680d0f734586362,0xca1b1dda03861961,0xb61379359a5b3653,0x7be5241368b6d43b,0xf0c35a0076a1ce81,0x368b73ab3c031950,0x344e949b70a4cb9,0xdf265449d6925b4,0x8e575b8d971bcf95,0xb6d2d80d0d755555,0x51550180d5b5c6a8,0xed51427696d5b50c,0xf0980ed1456af26b]:=by decide +kernel
theorem a66:Q 528 [0x8008b,0x38000a04a0516848,0x638340022a0556a4,0x11300aa5002aa814,0xa00140aad147684,0xa2a08508508b3a52,0xca820ad10a080680,0x6a24800000042280,0x4826d02a368c3001,0xda81328573b86089,0xc2932e649b54a4ca,0x89289a4a476c6cbb,0x408af808ab864002,0xb015140a1515b8c4,0x100b08720c7a7,0x930c02c94002b158,0x340a00a19003d6aa,0x3bd6801e5400f5a2,0xd675a05ca936db86,0xb4608afe0e80f00f,0x6c89000018000b45,0x71b8c2aa3bd68b7,0x2a007ad16b3ad12e,0x549c28b65c30a115,0x7c1dd864480000c0,0x5a2838bc136dae,0x9389c4e01bb89b71,0x36a149ccba8a7e01,0x92ae649550a4d4dd,0x27125b54bdb5a43c,0x713e0b3ca801eb42,0x28f9526db46b4608,0x8be0e80f00f6c890,0x18000b45070f8]:=by decide +kernel
theorem a67:Q 536 [0x6d68c30c3,0xc9038ca801e003c,0x1d47ff00f6270a48,0x11300036804e4,0x7df03811db000048,0xb51ef18138324a9d,0x9f2db6c022c8451e,0x7811051df08eba28,0xe7840a24a28a4514,0x4bc7489a9101102b,0x40145189a28a4700,0x3238f0607046fc00,0x81c19c832b028924,0xa4764b03b2d80451,0xb744220e08d78408,0xc886720083814514,0x5148a31345028a20,0xa386191a78303861,0x1c05786444476cb,0x6d6ac48245b86186,0xa33e09215c8cbe,0x189c483918f01a30,0xe4e01928928a2882,0x8ec0e06dc0228bfa,0x21189eed84676745,0x145df23823916f44,0x2288151451451451]:=by decide +kernel
theorem a68:Q 544 [0x4b1d2bf4add2af,0x15aa2b5529749bd2,0x3f48bca690fb28fb,0xa3ce8e394d1b7651,0x7f89b2cb20b8f000,0x5594a9c24ce0,0xc0240e0dc0a3914,0x46467c028c4c3203,0x2010c86402c80129,0xf0129700028a2481,0xb0446c9478c364a1,0xc00769d9c0000000,0x49fd27749be2499c,0x1497d257493c248e,0xc94c0742a81a0f6c,0x14514521775147fd,0x28f7828d7a32ea2,0x6ea4eba9d180c123,0xf08024e09138c006,0x30051df091be1130,0x800015802800,0x800018245e100510,0x3200150051c1227,0xc8100002d0390000,0x13921fc0e051006,0xc8405040290b8c0,0x940e049513cb6db0,0x30483c200800008,0x8c20200000000b40]:=by decide +kernel
theorem a69:Q 552 [0xc30,0x1932f189c4ec0078,0xc9c4e951451446,0xc96f8dad44229938,0x484414c7e597034,0x48a28a3114691744,0x6891451462202298,0xbc00a212ffc11011,0x4c3d10947be98388,0x9e6d152a454a8eb4,0x64425fe8a59a28a2,0x97b8451a45d14518,0x9a28a28e000002ac,0xa5de00542ace212e,0x7180b4606e21a288,0xc96f8441a8c4c321,0x90cb219640641a0d,0x616806a008c,0x6096b8401032040,0xc000056061,0x6806a008000c12cf,0x803802000000013,0xad1ad003c007818f,0x25ae05792cf0ce54,0x339502b395093fed,0x890480001130002a,0xe088000093b80306,0x4241e0dc0a391443,0x391a700a3130c864,0x32010c8659718059]:=by decide +kernel
theorem a70:Q 560 [0x800050280a8a,0x9c78000405028013,0x18246a94221a2884,0x19641a050c814017,0x1564e07000a,0x1565c61387000b46,0x2e21a386321d144,0xa89d0e19019641a,0x5028b8220002b0a,0x81585426fe0029e4,0xdbc26afaa6323912,0x9a29a3a2993a321b,0x84530f0cb2977801,0x965c680000158540,0x640ac02100006936,0x70052814914d267e,0x3265f015130032ce,0x2190c864029bfa4d,0xdd90014c24d7d14d,0x3d266e98fa5ceebb,0x2726df964d9d10,0x60c8c201501535f,0x4ed1621931307db,0x45b609ab8010a534,0xf451d8202f6f0444,0x4c00001b00000180,0x2802e0114d1d108a,0x67f8266e221910ce,0x451805475a8a28a3,0x11452f7451462451]:=by decide +kernel
theorem a71:Q 568 [0x6,0x8808a77f8276e80,0x190151d6c06e0914,0x8ca8a2114a228a28,0xa300c10031281c05,0x781b81a4e0602222,0x8a446dcec8b7e000,0xab295383402c,0x8213af00602d02e0,0x51c8a2322de01462,0x6190050086432016,0x6db567680d501b8d,0x515b8d501a74e03b,0x40768b5359dab3b5,0x397964376596794e,0x3d9719c0e00753ae,0xa74eeba9cf84e86d,0x14202829a28a292,0x32a456693aea4a12,0x9d4e1dd890a10410,0xc10428150b4063b4,0x2d4284b342ad680d,0x24000030001684c5,0xb69209b40b861800,0xed4e5d026db47605,0xcee1800d13ad1516,0x4cbad30fd1251252,0x3b6365d89048170c,0x30b50240b9dc3055,0x13ad15c64eb4063b,0x274a4ca8928b21b2,0x523b33ad21eb4c87]:=by decide +kernel
theorem a72:Q 576 [0x509e28a0fc8a,0xb80203505606649,0x245140726289f793,0x975248556a49258,0x9503e242a550a858,0xcab60a854940742a,0x86a8886942628a72,0x13d6ac064fff0d6c,0x31380ae0802288d,0xb6d9052815041109,0xfbc0a50aa49f7a10,0x448552c351b61aa5,0x52a86a314b1494d4,0x566b0440005600ac,0x2a0560109f380000,0x1e4f5c0b81472393,0xc744a68a77e8828c,0x4c00cb3c86594a9d,0x3e74f7d064000a4f,0x3e44ede44ebe2032,0x2727ae8801015016,0x64609e784054b64,0x49294db6d30c064f,0x1e0405189101c055,0x825fe8a311d8ddb4]:=by decide +kernel
theorem a73:Q 584 [0x82940a820,0x88519e0568152517,0xd082242a961a8db0,0x1354aa230152c525,0x3514000028ae00c0,0x19145600a200a80,0xa806ed680006025,0xfe0020262e304401,0x58140ac2a00513c0,0xba4b7002ba49f191,0x951511c650dd1e51,0x8984432191538f0c,0xb2e30cb297785400,0x24a27c524a3f02a,0x406a91380d92293,0x97213ca8a450fe13,0xca25281b4b9d410d,0x2c088511c904890,0x856450fc904c2612,0xca329269a49b0d25,0x124d86930d461330,0x40650df081123138,0x1ab4b8285f21b81b,0x1220128ec887b5bb,0x25bf860880000a13,0x800067281e323864,0xffc328a7ee8a2006,0x590c80402cdb6ca2,0x8a2b2ab8cd145507,0xc5159b4521cb29b6,0x9b2b229b8e2cb8c5]:=by decide +kernel
theorem a74:Q 592 [0x30c35a329df10c,0x48980a8240a28848,0x8db6d6a274c30ca7,0x3c186101c14dfc09,0xd6a394476c6ada54,0x4ec8b7c000535c00,0x603048a28a31101,0x42f00d406d680060,0x600533d4c75,0x2fc1a010a5b80007,0x8052bc0b8147228a,0x90e8e44146260015,0x4a7c702000f03686,0x402484404549f242,0xa4b848ca8936e27,0x22c92122948f48a2,0xa43a472211c8a28a,0x2884400a3fcb2ea3,0xbd208c8a46545145,0x1987d1479191454a,0x8a2a33a28a64e080,0x8a8ae1251fe29107,0x24a3f2280c9228df,0x2134a84c2792528a,0x2fa63e8051de288d,0x101221320a80b228,0xdf248a10e29098a6]:=by decide +kernel
theorem a75:Q 600 [0x12a,0x80041680a97c2402,0x46180d6c0031a580,0x1262800003014cf0,0xb86c30c3138,0x407015ec0564eb70,0x531d605147088edb,0x1bb27ffb5bb234f3,0x24824c611646195,0x27003ca8f8049195,0x17c35a4aa0fa9241,0xca7b9394ef24b69e,0x3a72f94e7535d4bf,0x24144945668a93e8,0x828c4f72a1bf2a8b,0xa0a87c7be060529f,0xfa24ea96e949791d,0x465c025425507449,0xd01511868152524,0xa7fe84924a21acb2,0xc4924810404aa001,0x2a00ae01868a000,0xc052bc000010e1,0xb0194f7810c4880e,0x293adc14df48145,0x1ca23b6b76c6adb5,0xbb231f10000140a1,0x5005605008400151,0xc002a0524b34a47,0xa3a02a2605028a8b,0x15029b8a040ac0a,0xc06e302b01a30e01]:=by decide +kernel
theorem a76:Q 608 [0x24920ac3a42a49,0x2854405480a94a30,0x49429255fc24a446,0x2811824b000c4084,0x1a035494291455dc,0x48a13100100a5405,0x4108124956f41000,0x18000000495678,0x141648aafc5020a1,0x300a20b248a4b098,0x22800000641a0535,0x160080000d843124,0x8b20d9293000681,0x4d1d83590c802815,0x104808aaae84a090,0xaa78454a9145487c,0x48459c91c8a28a08,0x2084a88551e04142,0x1254fe554de08928,0x6188c04d85e7a929,0xb1131c054a8a0345,0x870000406a84382,0x8a10e4ca28439a2]:=by decide +kernel
theorem a77:Q 616 [0x92bde94a80a94a,0x10814488692579d2,0x494254492814a80a,0x82088802085a0449,0x56dd0000000015a,0x8502a143285029a1,0x5a10435a10490490,0x1450100a5c,0x50a508408808db8,0x5a8844045104e56b,0xc00000c0000002bb,0xe11318b51575c221,0x10ae7da15455c756,0x9d587088559f368b,0x28da8b28aaaf6a72,0xe8832a2aa3a28a2a,0x4fa20a3293a28a3c,0xa88e8a68e8a48295,0x5cf4854a54225095,0x12533ba4a581115c,0x4925000924ae3a41,0xb405495bf10292a4,0x836929528947524a,0x292ea029449256dd,0x24a96ad7ab4f120d,0xccefab4959f565d5,0x8f514a554d4b2a4a,0x58956f8aafa4a2a9,0xf018629ca87e99ba]:=by decide +kernel
theorem a78:Q 624 [0x12443,0x587d04a5094a910e,0x49256a496174929,0x1484e09c580c30c1,0x60f0313011b0e512,0x5144988edb9db5bb,0x238f10000140a050,0x160f02804200502a,0x21800540a942954a,0x34052cc0140a6f20,0xd00308df805d0884,0x422530a94dc6894c,0x22eba1165d581ca6,0xaffa23b653451451,0x59a95115a28a3cca,0x8b2894c06e344572,0x1ba253450aad52a0,0x1a493aeac0e92950,0x6d06d0b1956c1554,0xd4a8368368585b4b,0x395352a7a51d50a8,0xa430b6d4a0394594,0x52980d5ff3459436,0x1b14b603a9d4e594,0xd599b03956729bcc,0xca72e08a211182b,0xef1efabdf4823047,0x278e0a20a28a2534,0x4145189a28f28a28,0xa77e8a28db821257,0xdd0290a910d229a4,0xa052492579d2948,0x2a02a7313b746bc1]:=by decide +kernel
theorem a79:Q 632 [0x208a080a910d,0x2010292494aa4a92,0x4ab7e501454e6445,0x668a28ffc010802c,0xee88465d8493fdb5,0x59f52db0880a8000,0x17659bc04d5c0092,0xcef10910724a3f22,0x913922abf09a5426,0x13ca2528b33a69e9,0x2155a924962566f8,0x94a8542a16328592,0x8a92cce855149510,0xd284c514e4279228,0x84594422165f0b2b,0xa2b1fbab0fc05125,0x1451551d188828a2,0x8a26a2894d10c844,0xae005146268a28a,0xcd1451e789215259,0x7d2492c8e92b5202,0x82924a1501752593,0xd252c50d05202e0a,0xa00bb1d477e00824,0xb2ba4924b27848a6,0x910c04050502924b,0x238483692c2f1290,0x828149254fd405d8,0xa431d475e20820a5,0x2a2163f8680524b,0x1b84b17a589e094a,0x52954aa59553788,0xc04d052ce17aea4a,0x6f30d45668a39e81]:=by decide +kernel
theorem a80:Q 640 [0x12,0x4435b5d221a10289,0x4a92953d251250cc,0x484e252400001906,0x81594580208310c3,0x308624830362d9e4,0xc0032050caa19005,0x2a4924b63a41b48,0x5496bf51294a4836,0x928824a54a210551,0x449201a4952d6b75,0xabe241b953c7692d,0x4eb4fc6d45295535,0x2ca92962960b0a51,0x4ff8a37a8a73cb4d,0x7d2428415a10cb4b,0x84a141422c6c2140,0xa6ab504b478d1002,0x8145000a88602082,0x282412010292d0e9,0x295294640d050292,0x4abb850145436228,0xc000c1000002bc2d,0x167f40144624080,0x8000007200b40483,0xc20000000b3f8140,0x214a250110c002a0,0x5252a1856014b300,0xa01000601143201]:=by decide +kernel
theorem a81:Q 648 [0x494a8542ab5275d5,0xbfd256a0da1506d2,0x8942906d4b0d76d8,0x6aa9a0dab600dd01,0xc90dd47df148618f,0x7d5b68b68b680ed5,0xbdc5b450d8b680ed,0x1606430dda03b643,0x7a980c541f26b298,0xa06c4e0510001852,0xb778c0a781c0b6d5,0xef24189edced93d7,0xd921fc125bbd0294,0xa910d229a40a0524,0x948524af3a80baa7,0x313cf485c112a140,0xa850ca145a2a415a,0x10d684100d0aa248,0x4228090a90,0xa92594492b524898,0x104104904a64ae42,0x92886924a2c4ab89,0xb492713892762461,0x86096b7c09849249,0x2a93692b7392b6f9,0x389c4adaeb3255cc,0x936e649b7522e5b1,0xd6afcb4b9389d493,0x21bac3e4e2550751,0xde97b6e64b7c9b7e]:=by decide +kernel
theorem a82:Q 656 [0x91,0xd24906d2ecf9b5d,0x7d75790a0510d24b,0x1ba0da5afc871b88,0x872141d2814906d2,0xb7e43563e2a1f014,0x182a2697374ba78a,0x8b8ba3ca4da50314,0x174f7d39f4ddd24f,0x40a49241b5cfd25c,0xdd450140a49241b5,0x14906e3aa48e86c,0x14923a4925cbd25c,0x9d2e3e9449717412,0x2a4929141801822,0x705c1c60b4b8089b,0x965f0b87baac3e91,0x30072000c06400c8,0xcec0800060247e0,0x20924b87a490a824,0x5492d1e14841496,0x4f4914d294640505,0x2924957f0a02ea5,0x218ea46f00006091,0x1ca382e0f8980,0x8000000e40168091,0x7848508202a8465c,0x1c0a81443410a053,0x7908556a84680a2d,0x8140a0015020262d,0x9138076770c0079,0x501b8c60e8c30970,0x2ee0cbab7f80d6f7,0x1ad965db6005450c,0x80180dc781a98298]:=by decide +kernel
theorem a83:Q 664 [0x6197b,0x7c30cbd7c0822312,0x40460b0149d6e0b,0xd3a40a288262206c,0x68caed6ec943c00e,0x485e7c0002a1502,0x804018560d015c13,0x2e0412305492de5,0xe5f023001e318040,0xac2aaf210a100800,0xc08bc7a080400604,0x85244349020056dc,0x4010800241b485,0x4900d249d4924854,0x80693a924bb3a082,0x49240249001d7,0x625d7ca7802b5bc5,0x6be47527f6d80bc3,0xbabbfa5ddd76f5d5,0xc2e7ec94d72f0a81,0x4864129828a28bab,0x63addeb57a31677a,0x41755c757dd5a754,0x5e28fe0c4f9513f9,0x509d3e7753a749dd,0x37f49be24925ddd2,0x4973749717894a41,0x40a4924b53a52105,0x24acfa80ba925c9d,0x48418ea4bf124024,0xbb7a492443094a92,0x5a7d290829249256,0x5d405d894e5229a0,0x28080a0a063a92bc]:=by decide +kernel
theorem a84:Q 672 [0x22884406da2bffb,0xab6fc051451575d1,0xccc4414514718d14,0x4a68e3184718e005,0x146268a26a28a2b3,0x4514ade0cbfb8005,0x60015e1680bf7a00,0x8088185a02f9eb13,0x1000007200b404a,0xbc60880032010bc3,0x8000797e70064722,0x53457df195274414,0x401c8ac320560371,0x805502b00e0beba2,0x17cf00b0190a85df,0xc01800ce051c894d,0x11951f00a3130032,0x10056037180550c,0x8ad2a700a0000050,0x280bdb8140214a25,0x5443000a81494a,0xa51a029660014de4,0x1a006129f008002f,0x6e0008a248c3228e,0x888d97c7019d97bf,0x1b2f5e003b18c034,0x3012970820829,0x40b82f8f0d00a142,0x52ab543048502945,0x2537952a9613014b,0x386eb7251e81414a,0x5410c17bf815a88,0x694b2a1441054a55,0x2a154328ee1a4db0,0x115284c054525372]:=by decide +kernel
theorem a85:Q 680 [0x2,0x8002168018274104,0x2d00428049020000,0x42000ad147682140,0xa82144a8552ca82b,0x420ad128a100d0aa,0x2480000004228085,0x147682140a82140a,0x854ad028a82142b4,0xa68490490000000,0x145010607c0605c3,0x203215005605008a,0xc108008002a05241,0xb432a5e014b3000a,0x100060154320100,0x50000000f0b40002,0xd0042030b40607d,0x189808000039005,0xa025ae0014600002,0xbc2d00006a008080,0xc2d0181758980800,0x39005a0259e06c,0x4e406272dce20a41,0xc0781800c90a810,0x320e05d577c9913d,0xb9db5bb258f11000,0x2bc2d0180740118,0xc2d017d74062602,0xe40168095f8]:=by decide +kernel
theorem a86:Q 688 [0x4316514,0x514568b14d458a2b,0xde28a53617cd21c,0xb29ac279b2b07e68,0xac83be8b0028c37c,0x5230ce1901015035,0x40648c2ba92a24d4,0xc23a4a251041f240,0x9cc2fe060030342,0x28201615c604a07,0x24a60df2db6db24,0x28410410410a0540,0x501a02a142950aa1,0x2054280000030010,0xc58022c27a220611,0xc2044441b10051c6,0x344228a45160bd14,0x8a28a28828a080a8,0x210400a02a484262,0x54a2a2d694d5015,0x2a51180a962677b2,0xa0a500a02a104003,0x9583f52a05242306,0xf000d02a580a2638,0xa05288b05f14b12,0x29001827000b4041,0x8140212f1e0d0110,0xc002a05248400a59,0x8005008001b41a01]:=by decide +kernel
theorem a87:Q 696 [0x927531,0x4e924a14942912ea,0x41d4a030180c627e,0x30ce9efa73f3c7b1,0x249230c3312fb0d3,0x381c0820ea730bf,0x93d7625c274a6010,0x41069615d3cf967e,0x400381582092d81d,0x2628006000010410,0x65623c1065a53c74,0xe5e000000014d623,0xc1a01100180140b0,0x1341909449925340,0x814da400c439a0,0x13460013987f0000,0x300000820828b0e,0xe0828d28b09e8a77,0xec3fa25d29800820,0xa6e9611d3b7f1a20,0x22c3b809b400c8a4,0x6545145145148900,0x22c840928a440241]:=by decide +kernel
theorem a88:Q 704 [0x18e7001a0018246,0x128e000028000003,0x1be10198d7000000,0xc000020820a2c67,0x820a34a29fba210f,0xe635d015d74b6ebb,0x53000743a9028140,0xa4daa527de10bfa8,0x2082088633e0a014,0x936825041402a54a,0x550d455b2c50540c,0x44d80a0516503822,0xad9631c317e,0xc00a4028e4511a,0x5f7441c630032ce2,0xa280450cb29538,0x18bf52149316e12,0x29801014100a4925,0x2105280baa729249,0xd7bb80d2fbc1a840,0x4180a86c18af0222,0x363768b645bddd9d,0x75d758a7cee29e00,0x625dd61fd028140,0xa0552986f4f9d3a7]:=by decide +kernel
theorem a89:Q 712 [0x327e,0xc00c4a28848800,0x1a000c8780050050,0x5030000028041a0,0x64dd92f649c323e,0x1702107809afd1,0xc882898d14591747,0x40ac87d2000402,0xac8394c663bd8d,0x7041041a542708fd,0x8bf492498ff4ee08,0xe875205028140a,0xa5283f3d4c83a498,0xff4924ea8527516d,0x4e855280c060318,0xf78a0b846fec62df,0x22460812131dfb08,0x4e070381041d4e50,0x3f045e98ef448aeb,0xb0baed4c001d0ea4,0xa05028154a501c2,0x27f40100030381cc,0x73820ea727ffa5f7]:=by decide +kernel
theorem a90:Q 720 [0x30420ccc7e0818,0x30661f60085a588a,0x3965a5db20729521,0x40a2a08508502a14,0x4a8502a140a8506a,0x140a6a2d0a125090,0x800000c500501937,0x821a00001a011001,0x820c0a0d80c84a24,0x9b6c964a68340a01,0x29b48639c0a010c,0x97804d218b2a8c51,0x4565fc5351628acb,0xb8a2a0d96734872c,0xa6b2af2e2c7668ac,0xa39ac9fb24e00519,0x778a465bc4b2e212,0x5b080a80324657d4,0x95280c653e12a24a,0x529323f2004e659f,0x30000902a028381,0x657c604a0722765b,0x5396da008b2ae888,0x194f081111445710,0x5144c6884514514,0x5148a34a29145917,0x518000000053594,0x706814400600502c,0x21c84a249a6c929a,0xa00a050c87834d]:=by decide +kernel
theorem a91:Q 728 [0x30c3339,0xf06a10c20c05409d,0x2e097fa214446c6e,0xd2c5b22df0402467,0x1c00030000000410,0x41459b7459570414,0x694549f671d099b7,0x43ae82082cd7b29f,0x4a92fe8402ce8000,0x2050299a740,0xa66fd291e8fa8808,0xb36f020cd7880a29,0x9a748a9514516520,0x5145108a288c9148,0xa300282940aa5086,0x12500a2181524213,0x2540a945667d4b99,0x9752a5114b395c70,0x154cb4c07331f000,0x1a00029accf8340,0x2200300281603212,0x89269b24a6806802,0x814da40140219870,0x9a000680ccb8006,0x3224a2122000290,0x5001000140621c0]:=by decide +kernel
theorem a92:Q 736 [0x9,0x27533ee9429244a0,0xd841b4ea5140ebb0,0x180c65be0319ef54,0x3cf379ec92490411,0x9e72413202082082,0x92cb382093492a8,0x3b3ce166dd0e8208,0x2caf834a9ffec800,0x7000e08031240e88,0xa000300000060820,0x832b33e0832b3bea,0x7bc96f043404e0c3,0x14d677f2a204c2b,0x26270170c2c371aa,0xd24a249a6e9a4bb4,0xb8dc924900da7704,0x74075448140a05,0x299d75cb9e9a133,0x4262aaaab8aa2354,0x5675c521aa135426,0x6366fcc66aa68acd,0x45aa2f2ae2280040,0x3244000030381cc,0xcb820ea729df99cf]:=by decide +kernel
theorem a93:Q 744 [0x68fd0294a108,0x1414100a49b49205,0x292752c0ad91824,0xa0408280c9228d1b,0xa910112800828408,0x24104049500524,0xda09020000000001,0xa0700345e814926d,0x411094a94519493,0xa96056c11689c044,0x232a6c0d1228a28a,0x28a2d0f811228a28,0xacd144dc00000015,0x65a1706805904341,0xe00c0340e05c0a39,0x144228c4d9000a01,0x2c81028000000,0xc0181c0e65fc1075,0x39527ccffbb33a48,0x8ebacfbccdc7400c,0xf3bae8671d028140,0xa65dd02a9545cf3f]:=by decide +kernel
theorem a94:Q 752 [0x126a3d0,0x294b7e9221a48140,0xa52a49205029469f,0xd020a05a6f051011,0x6a1e04250d3f880a,0x2a548a2ca28a28a3,0x92451801c022d3ba,0x21107069bc204644,0x328828828a28a28c,0x4d020a20a0820881,0x5401080020a904d,0xa4080000000100a5,0x82024a802884422,0x11011089a8029b00,0x80000000005434ce,0x114d844221115805,0x1697d36d278965da,0x3f44234b45e0a29b,0x45159a6d145166dd,0x189a6d1451651051,0x4587744159a2cb44,0xed0ba208012697d2,0x49a57094b7e20505,0x50294a9240a0524,0x9466bdd4924d07c4,0x90693c249221a432,0x5221a49a4749d48,0x40a511105081480]:=by decide +kernel
theorem a95:Q 760 [0x8348d6380000,0x820828b57e8b50e,0x828d28aaaed63ba,0xa3a1d04105ab769f,0xe9553fd8022d5fa2,0x206adc2051044451,0x3622898d108a28b0,0x5e91469451645c14,0x4011aaf0d5380000,0x20820a29b46904,0x145547442a719aaf,0x75d74b6eba30003c,0x1d00040a0502936a,0x94a9f852fe8c30c3,0xcd53bb9d6a7f3b2,0x4fba300030017be0,0x4104195372d32a,0xa6e147fa884510d4,0xb86a3d1051451451,0x6a1d145145146268,0x828828828a2d3b82,0x8295a974929528a0,0xa0a4a5bf494a9408,0x8ac140a49d4902b4]:=by decide +kernel
theorem a96:Q 768 [0x1d75d6bddd75d6b,0xbdd75d75d48140a0,0x526d529ae70b9fd5,0x3204c6b7c020b49e,0xd34ab0e16fe44b5,0xbeeba813ad77276d,0x75d2dbaeecb20502,0x9ad74d23aa52afe1,0x67fa3025acf80820,0xb47e0d2af7858f9a,0xcf75d01baedaeba5,0xb75d00040a050293,0x6a94af3857fe859d,0x14000b6020502,0x9a37547baa52aee8,0xfb83a9d85b740000,0x8140a0526d52956,0xf457680000003205,0xd466010800800280,0x524822cc055a0014,0xdc40200a01008659]:=by decide +kernel
theorem a97:Q 776 [0x166cff3683ac,0xe382082d2f834ab8,0xe19bc4a46cfd3a1b,0x7642dbaec89d49d7,0x73aa3a102814d2ba,0x5366e95bf0cbfd7,0x50db0db27616dd00,0x80502136290adb8f,0x5dd940410414dd2a,0xd7864f4bcb36436c,0xbdb1f6c3daf72980,0x1acf0d63b0fe0820,0x82082d47a6e9a55f,0x7569c31f0c5e475b,0x2f4e86e3aeb5df14,0x4ebaebaeba8140a0,0x526d364e959f0bff,0xd92363f0990b6eba,0x376131d51d75028,0x149b54a6c5d2b2e1,0x7bfb216e42613098,0xd87c2dc25d6a7c98,0x5b50b6ec51d6bbdd,0x5112082082434db6,0xed7f90d58f0bbfd]:=by decide +kernel
theorem a98:Q 784 [0x90094dab92082083,0x482b0f870e136ae9,0xd15d75d76175da98,0xc000d001d08140a0,0x502a94b0b86efea4,0x1050841250c242b4,0xa80000600a05a08,0x34d20826d2b079eb,0xe686de9241245324,0x209294b0296ebb01,0x80c0603296dac0f0,0x35f48208209229d2,0xc2000a9800300001,0x8208208209b494d5,0xff343574b369f010,0x41699c1a55df0d3d,0x52c368e02a000010,0x410514d820a34a2a,0xeba33af8c266c004,0x16a5e9069573c33f]:=by decide +kernel
theorem a99:Q 792 [0x24910d24,0xdc7a4947526e7c07,0x73aad76030180ca6,0x2b2f9f5f03e7492,0x4124dcfa29921049,0x371ea36ae026abdd,0x8ec06030180ca565,0x73e9e079e9429251,0x44dcfa85241b8ec2,0x9429474b693aeaa9,0x240820820830b72e,0xb279f3e1dffa9429,0x25144dc7a853aec2,0x942906e3a034a3a0,0x350a481041041061,0xa56473e5c3b7f520,0x80a8209370e9b776,0xd9c200501aa70006,0x1060001820820820,0x9b4ac7e7c79a1d7a,0x50a49451370ea14e,0xbb0a50a41b8eb53e,0x93ae80d429204104,0x104185b7f58dcf87,0xe7fd09d15b7775d,0x75b5f75d7649f09d,0xda42015028140aa,0x52c5e9b6f0e5fd49,0xb6719d003413aebb,0xbaeb6beeba90281,0x40a055296270e3fd]:=by decide +kernel
theorem a100:Q 800 [0x259250a4df39,0x286d80201041148a,0x42d2e044f44a6f9d,0xd42e095a93b0baed,0x4d677240a0537be8,0x154a5a3c43ff4209,0x2c006f5c00000180,0x80c06378f0194a,0x2813c10dd20820d8,0x4137ae9041b8e850,0x801b00b6000a805b,0x10410410616f3d,0x687e5884fea48208,0x121bc78280542924,0xa416182a052852a3,0xde5b1530c50142c3,0x4c90152920a05249,0x250a49d492510909,0x25205028140a6efd,0x202f176924906d3a,0x944924e92ea40a05,0x2814ddba403e2ed,0x28524a28a150c292,0x84950a5216d20dba,0xec4942082082082d,0xd7b74e43401c26bb]:=by decide +kernel
theorem a101:Q 808 [0x9,0x3205346601,0x82086b40a014921,0x802ad00020500500,0x814022ace13d2d00,0x410410695b1c49f4,0x92709d3a9d493a9d,0x1128e928140a0502,0x9c1f4b5f892feba9,0x24db0410410695ad,0xc48fa5a54b15c177,0x1e16fdca7530006,0xb3d9e7625c104104,0x1041069a56ef5abc,0x48711fd24e0ba743,0x69d7524ea753aeba,0x8140a05029c0f4b5,0x388cfea49c0744a5,0xbaea51d75275da9,0xa05028154a6ffd2d,0x3e22ffaebaeb7eee,0xbaebaea773a90281,0x40a05529bef115fd]:=by decide +kernel
theorem a102:Q 816 [0x124924b36814,0xc07400d299b8eab5,0xd80c06388f0194c7,0xbeb7fc133d250a85,0x24898e23c1502a15,0xa494b7f141502a1,0x50a21a96fe5b0b6a,0x986290a06480a049,0x350292496492509a,0x9c4914f37116e2ca,0xd04104170fd374d2,0x535bdca6263a4a15,0xa49131c3f82a054,0x2a149296fe282a05,0x42a149b52dfcb616,0xe290a06480a04941,0xa05049c37da1381c,0xe041075396e7c25,0xf826972404104106,0x95b7c4b724914b90,0x1041041a56d7129c,0x20b0015000002050,0x29c2f40aa52d9fbd]:=by decide +kernel
theorem a103:Q 824 [0x12,0x4e3fb8eea27529b2,0x5028140a71bd2e2,0xe27ffa9200000320,0x5058cc021041082b,0x2050980524841602,0xa900020500020500,0x8a924906d3ba2003,0xa1d49205028140a7,0x19d20ef3d4924918,0xe9dd1001d0ea40a,0x5028154a717e7a9,0x249d301d2494c902,0x8140a0538ae906f9,0xea4924854824436f,0x9d24dcf82980e801,0xa4d6fbaad4ec0603,0x1c4f80ca570f40fe,0x9ee942942942913,0x1c4f82a05430a4a1,0x8636937bf116e0a8,0x185430a49ad790b6,0xa986286028186480,0xaa49650294292856,0x4a15142910e48837,0x3456e56820820820,0xd34ae0e81784c4df]:=by decide +kernel
theorem a104:Q 832 [0x1285250a85226,0x3a0f2140a8528543,0xb6fe9431375f210,0x9d28150a8526c1e4,0x80aa5395e9cff813,0x8e7bc9015492e77a,0x6186370c243739e,0xa6e6fb9ae138618d,0xc243707e36136efd,0xba7099ae121b66ed,0x7f84d9ef09c2c7bb,0x13ee67b98f4b97e4,0x34e5bd2dbf74d7ba,0x7410410695cfdca7,0x14bdd89d0db96eeb,0xaebb13a1b75d75ae,0xf89d0dbaec8ce944,0x1b40a05029caf4b9,0xba727c527f524e53,0xa90a49c9f492953e,0x25054924df7a5214,0x935cea029486291d,0xdc147dc9771fe96,0x820820d2b978a2f,0xb3ae4ba74379d764,0x67c3075d75d75028,0x140a05391e972714,0x3fd4e3bb6f0c1d04,0x1041a571f141dc87]:=by decide +kernel
theorem a105:Q 840 [0x142a14a1,0x492263a7f1272bd3,0x8df0269c579084e9,0x50c29381f1376f02,0x6926c9e48a48a925,0x249249285242b80e,0x9209b1f7622980e8,0x55d80c0603298e9b,0xaede853c15dd2852,0x50a852263a6f0540,0xa85285430c6d26ff,0xe22dc16140a85429,0x362f2405530be750,0xc04272405324b281,0x49429251250a4224,0x9299028140a0539c,0xe97679ea4a149275,0x24a14928944928ee,0x75d80c0603018e6f,0xaebe84fc159d2852,0x49d2f4a149370f1c,0x278628528d9fb61f,0x133eee5bba4eac4e,0x8bb20e98a7041041,0x41741dcd75d5d09,0x7157c55775219d27,0x753aec39d7406eba,0x9d0eba93aec8ce02,0x502814e8fa73fd2,0xe9e29ffa92753a2e,0x9250a492494753a6,0x3a0a3b0180c063a,0x1f1cf75d1d0878bb]:=by decide +kernel
theorem a106:Q 848 [0x200e001c018820,0x92074064db140006,0x300004104195,0xd7f0419695ebd0e7,0x80000006814d75fc,0x1a63398044341a06,0x1e8140b01909441b,0x2500c941a0500814,0x7a0500875dc026c0,0x1c1041240e80c9b6,0x28000c0000600008,0x20832bade0832d2b,0xcfa1ae82940b2bad,0xe82104975759c02a,0xd02a52a144260a81,0x42a950aa5dea9528,0x8c0516e02a980e75,0x7c00a4245cf923ef,0xc801015006495b8,0x893556d249291249,0x21424a6080a58a5b,0xaec06030180ca5b6,0x85fc171dd2f29cce,0xabba9eeba0820834,0xaf0eea38b7e9272d,0xdc7f8924e0ba6cbd,0xd725dd76030180c0,0x63a7ebbba15f0587]:=by decide +kernel
theorem a107:Q 856 [0x90a1041,0x494242000000600,0x168208208209b4af,0xee8979a323e44923,0x40909d57da1381c,0xe041075397e7c31,0xb8402cea78000a00,0x300000820828bb,0x1e0828d28afbe88c,0x5f8220001515815b,0x21d4700600538147,0x225344667fd10518,0x9803915e200ac06e,0x3008a1915a54e014,0x2a08209428216488,0x6000c1041,0x4da41057c743dcd,0x17fc048902600002,0x8000600c0e073b0e,0x83a9cbdfe17bd00,0x761c0a010a5,0x944a00a8002a0525,0x2a1a029660014dc4,0x2000450c8050a82,0x8208542a84c4000,0xc002d04104104,0x13695edd0ef345df]:=by decide +kernel
theorem a108:Q 864 [0x212ed,0xfc44824bb6eed782,0x714c081540d84824,0x924c24b6a120c513,0xaf2522494890060e,0xd38401d860a8c01c,0x9c09000000001a0,0xa00200000ca8cec,0xfc181c09c6308104,0x92894514b004815a,0x924c4f64b4105b,0x6186009a0c0ac98,0x61a0380732b0984c,0x2419916fdb03b1b0,0x4340000029a0d008,0x800c001403212892,0x6c929a00040a0004,0x4a0100a492485493,0xb2e8a78200386e03,0x69e1d76030180c06,0x52c07a29f0667492,0x4125090824252c0a,0x5baec06030180ca5,0xb689fc195d208508,0x209294b08001b470,0x60000304104104,0x13695ffd1373464f]:=by decide +kernel
theorem a109:Q 872 [0x61,0x80cef7c086244070,0x1560293adc12ff48,0x1451022236376d6e,0xc8b7cc1100015854,0x2a150ef3800a6150,0xae098c8e44a78c68,0x98d13422ee786432,0xc86590032c864328,0x158540642a01,0x800030a801540a4,0x8a68c633baf01468,0x6432c80151432190,0x8a1500bbce9ddf6,0x4004848e59d4a0c3,0x19dd71869b001e0,0x3274c6a249306db,0x61b6d822022ee792,0x128f7c02622a548a,0x951528c4831c46a2,0x8825131c45145145,0x1451449242613342,0x6aaaaaaee3bb7eed,0x384d555509bb3e69,0x4cd54d89b2953b2a,0xb2aab8801501dc70,0x24938090418613,0x4c0066098000000]:=by decide +kernel
theorem a110:Q 880 [0xf0f80000,0x6091d9188800000,0x5400000ab4a00180,0x18010663785c,0x1a010480006002d8,0x1703b6c6ed8124d0,0x97f8000b81000601,0xc09a150092090097,0x83c908044ca89971,0x3b324844a21a98d5,0x90d1128a211003c0,0xf2cb8a4119148ca8,0xa28a263452d06450,0x304172263c898c10,0x1177fc24f03c5220,0xe4947e450192484d,0x2a13129095249900,0xeff8000006472,0xc3120000540000d5,0xa500000c600202a3,0x44000561502b008,0x77dc0003cb378029,0xc0a39129a2a338ce,0xf7a20a3130032ce2,0x190cb2e30cb29538,0x40093bee924b278,0x48a680a020282814,0x92496674a420a494,0x5f501754863a9d7c]:=by decide +kernel
theorem a111:Q 888 [0x10,0xc8340a6a2c0,0x100001b086248332,0xd92930006814d06,0x8a1900502804aa00,0x100351201230c06b,0x60018c6a00931200,0x83000000000c36,0x18618612602bd80a,0xc9d6e063581449c2,0x4db6d96c57fed6c5,0xb1b3024824c61164,0x619e47003c680491,0x9e3fc35a1e2fd092,0xe9f3c9cf13925bc,0x6bc3ef0b920a24a2,0xb325e0f441465cef,0x7eb6dc6cb8195e3f,0x41e378f7c0d16892,0x254800503c5e0921,0xa02a230c024a4015,0x40812a80,0x4002680c3448000,0x16c0000000030c06,0x789e2180980a8240,0xa248536c32d92274]:=by decide +kernel
theorem a112:Q 896 [0x1041,0x5281510f3bc3402,0x9279bc2799c0b04a,0x50294aa552c46026,0x828d52a96592ffa9,0x29b0d52c04d44c68,0x1c061860f2f81849,0x8324eb46c1544945,0x1264db6db68b6362,0x28140a03cbe0,0x5008400a05028005,0x40a942954a34051a,0x5028a00a05141a0,0x5008a0c601742211,0x894c2a894c22eba,0x1165d795d11db29a,0x28a28acd4a89a894,0xd164a68a28f32a2c,0xa25301b8d0a89b21,0xba253450a8548069,0x24ebaf2ba4a541b4,0x1b42c650b0555352,0xa48589672a6928ea,0x85452185b6890498,0xc2a88c3026d0ae79,0x3f0c3139926dcc93,0x6e059451c4bc1e88,0x28ed8d9718f00127,0x93d20da02a41b102,0x92a4836924a25124,0x94052002014a80a8,0x2102490400000000]:=by decide +kernel
theorem a113:Q 904 [0x104114120800a2,0x41b494a94a3206c4,0xa48280c49251244,0xc000c1000002bc15,0x154014462409000,0x4c041,0x141015221a402892,0x4949525940624928,0x8a44a25b8021007a,0x5d108cbb057b7b52,0x48440000000000a3,0x2a02a0049e978848,0x839251f91421c909,0xa542625222549264,0x914422ca2110f478,0x7a1d179ddd101449,0x45146220a28a28a3,0x922894d10c8440ae,0x5144d4518b22ec,0xfc490a93d1e920da,0x4802925224f3fa4a,0x2052182a24496010,0x49e8749249e7f091,0x4d01404058814920,0xd8483694b1290c40,0xa4940624a251244c]:=by decide +kernel
theorem a114:Q 912 [0x3003044e003180,0x44dcf4787adddda1,0x2000000030190032,0x2bb0200003b4e02,0x924f5ba490a8240,0x548290c49e7f4914,0xd294640588149202,0x8501892494491300,0x6091003382a000,0xaa3800f132000000,0x131b3b86,0x3ca8c1d18612e0,0x5dc1975eaf1ad965,0xdb60061901801514,0x3200605c0d4c14c2,0x4a542a493aebd5e9,0x2b506d0a92894290,0x6d4b0d56c3554d2b,0x63b24375148618f7,0xd6572a49230c3059,0xe5433950ce542a2e,0x7a7f1209c692000f,0x1780005450a89000,0x641a0565160082,0xc430cc218920c0d,0x8f5393000c8142a2,0x8640140a9249e9f4,0x83690a906d0480a9,0x2152510492420b12]:=by decide +kernel
theorem a115:Q 920 [0x241b4,0x8549249d49249d49,0x6d0410002492012,0x4800ebb13dde53c2,0x491b603e0ee929ef,0xf7bddee70f6bb253,0x7b1c2a0521985305,0x145175e9f463d2f4,0xc75e4f78fe3c0e0c,0x77ddd7494593bb11,0x2ef3bb7f12493dfe,0x93d9e906e2910292,0x4948948925224894,0x90093dee924910c2,0x52a4948414924940,0x5d4964f483712891,0x4d01404050503124,0xedbc488692483683,0x79b7bbdee78910d2,0x4f37a0da0dc44388,0x340a48368371e378,0x8345b4b9ba0d8b1e,0xdf82a06162e83701,0x85ddf76bd24927b5,0xd27b3d4522052492,0x9129124944a22524,0x93d8e92e4e9ebf4a,0x241b41202a092912]:=by decide +kernel
theorem a116:Q 928 [0x19f47000,0xac002bc1501f3f40,0x10110300635b4800,0x131822,0xc8043e0e0001e,0x7cdc0191c894f3e5,0xe33c8e8828815864,0x6005450c8018140,0x2a81580500000281,0x407c7c0a010a5128,0x2a21800540a4a55,0x28d0145b02814500,0xa28340a01142a01,0x7c7c001144918,0x4476906cf9380cec,0x631b3e2e00331a00,0x771c20820a,0x502e0f93c085094a,0xad50c10549295432,0xc505154aa184c054,0x355b01372c33e3f8,0x619f178104462409,0x60b014952e0aa40,0xa248264db0190ca8,0xcac5b04e0070243e,0x1e000150a8140200,0xc2b0680ae0981702,0x9182b8278278118,0xf04c02050a8555,0x68a011421420101,0x26820101214910d,0x2500001000000000]:=by decide +kernel
theorem a117:Q 936 [0x1,0xf6f05f6764320004,0x944125d489430c06,0x461a6c007800c9c,0x1588924c1b0db604,0x140010015410400,0x8500928000000000,0x50000000f054,0x2a80210180550,0x1899000000000000,0x260014600002bc1,0x500006a008080c01,0x8d6d200000000000,0x4c0d89c80c4881,0x581f5f0300192150,0x2056605d249936d9,0x6d16c1388800015e,0xa80faba008c0601,0x5406264000000000,0x9808a20901b6,0x8be9ee8911451ccc,0x44188a38c68a2534,0x718c238c70031135,0x145125228c44a26c]:=by decide +kernel
theorem a118:Q 944 [0x1,0x27e5d44854886914,0xd2881492494a624a,0x292522509070c30,0xc30c4e07627139f7,0x7c1f8f0512514414,0x76da5d8100001f8f,0x180c8ec8a4400,0x5c0000ec081b020,0x6088000ac0158540,0xac021f870000030a,0x817028e473eee894,0xf18d10513400c865,0x90a8a190c8659c40,0x22bf0efbfa0c8001,0x5244898b0c067dde,0x405180930156029,0x2a5c0c689326db2d,0xa2d00c1003053015,0xe06e0693a4044449,0x506db2db6352c110,0x158542a150fb78,0xa6150ae098c8e4,0x4a78c6894d134231,0x30cb200643201641]:=by decide +kernel
theorem a119:Q 952 [0x7efdfb7643200,0x49451313b090840,0x2126c00784ab035,0xc89906484db1b80,0x42008bf5f8142400,0xe40828eb6020cc68,0xc9191137248a253f,0x4ec864005f9fa5f9,0x70647e1df6f4924f,0xd3a052492443480a,0xa49221a00ba9048,0xa80a0c4a031f7f7,0xd9c1036274440183,0x248540c157e7c605,0x3274c0b6c92419b6,0xdb6db609e093f3ea,0x252a44348a69440a,0x4924a429280c4929,0x128483822882460f,0xcbc7be0983221947,0x18c239f770510514,0x5129a28831135145,0x1451451051251341]:=by decide +kernel
theorem a120:Q 960 [0x3,0xfee00000d3121600,0x7fbc00050050,0x3fce00c30,0x4703b22000290010,0x1900003000002806,0x80404198dfdf0480,0x5015c0805bdb637,0x249bb0621c0040a,0x4c60854014020,0x17f5ca78a7240410,0x41a5fbfe5f877f5c,0x984875204105fcf7,0xedf97dffc6008162,0x62400000030381cf,0xe3820ea7739f7700,0x1fc7000180c019,0x8925100002900004,0x64000c606088000,0xac0a056050c80fdf,0x80050a85704c6472,0x32e31a26a26845fa,0xf028a00343219671]:=by decide +kernel
theorem a121:Q 968 [0x1017800,0x34c48488000005,0x2003400190050010,0x410140c0000,0x150140350140642,0xd200000000000830,0x30034d890b,0x6000000a402cdc01,0x4004064054014004,0x31818220b000809,0xc0a0c6050c8100f8,0x5100785704c647,0x232e801d13513513,0x1acc0a280fff8343,0xfee0d0ff398dfdf8,0x7e017965c4b2e00,0x4a2092ea752240c,0x200f1a0000005c01,0xc480400000290001,0xd003e100408980,0xae20093ad1913b2d,0xa9cb63760000fff8,0x34c485800000,0xa03fde00a00a00]:=by decide +kernel
theorem a122:Q 976 [0x1013100000000,0xb81c0e80dc1074,0x8fb9d3e7e1061a0,0x4708418602c46898,0xdc0584a396996974,0x352c800050a81400,0x2b068080a1502a00,0x46a21a56a38202b,0x28540a2f202a681,0x40a0500080440000,0x2e0703a02f0,0x41d4e80ff3c4f861,0xa03f810c20c05426,0x3701605111b1ab63,0x625a080480000000,0x820824f24c00e082,0x4d24bc1f86c30c30,0x424c0e101bec202f,0x5a5c0c6b1a89911c,0xca5b6a74076e7407,0x634000080dc00001,0xa624244000034014,0x8000207200a00200]:=by decide +kernel
theorem a123:Q 984 [0x105a06700000300,0x820828c0be082,0x8d28a8ce8868fa06,0x74edaeba5b75d003,0xa1028140a4daa528,0xbe367fa4824c630c,0x32a012494de18619,0x524144564e31b24e,0x24d24d31a302fa38,0x9caa20ed81c098f2,0xa63c702820820888,0x17e0a01493682504,0x1502a54a5954452c,0xe58a0a8188a06545,0x9408081300000000,0x170381d013820,0xea7739e47815f373,0x369240820c03e0d3,0xcbc7f02b930244c0,0x8300b83027f2f1b,0xfb24820820900201,0x411007804521e2f]:=by decide +kernel
theorem a124:Q 992 [0x248248a7820a9629,0x6ebb0180c0603296,0xdbcaf07075952d02,0x83c834bc9e37fa0,0xc817519804,0x2002000a01492199,0xab40029b880401,0x40201028b892994e,0x404105374f2fcb8d,0xee8a23001372cb8c,0x48c8a28a6d145115,0x928a28a28808a211,0x4220e4718c14410,0x8b2245219047c0ff,0x90008a067041041,0x4125374d24f248d,0xdf24823e13247407,0x98ebae925b75475,0xd40a0526d52a0875,0xc8dbfec85b90984c,0x2640ff0b70985b26,0x285b76125b8a3ad7,0x7baa224104104869,0xb81de06fe791b5fd]:=by decide +kernel
theorem a125:Q 1000 [0x129,0x638981041a41e5e,0x8f1d7e0c729e29c4,0x8492020820d3cbd0,0xe3a7929418e4ba94,0x2494a125b750742a,0x9240a0502a0bf5ca,0x79fc747f4041416f,0x53e827e00000830,0x304104104,0x146947945e774473,0xf25282dc97542494,0x9474b6ea0e801849,0x20502815057ae53c,0xde397fa1414eec74,0xb6828e96dd093a48,0x14048140a0552a8e,0x74f338e4fe84e8b0,0x4fbaeba13a1b7521,0xa8140a0552b950,0x4b8e3fea082cb498,0xb40229,0x41148e43cbe0717]:=by decide +kernel
theorem a126:Q 1008 [0x120000006,0x40a68cc0210410d6,0x8140292430055a00,0x40a00a010280455,0x952d020820834bd3,0xe3cb824a65390104,0x1069e5f9f1e3e250,0x5906fc26a6008141,0x9e0820820820834d,0x24f248f0ea0df44a,0x75d7548e930a75da,0x9a05028154a835d7,0x23bbfb9123041419,0xf8684e070381041d,0x4e59bf095ea0cf4e,0x8aebb0baed4c001d,0x40a05028154a599c,0x76ff504110120904,0x249244399248296,0x2501099914042340]:=by decide +kernel
theorem a127:Q 1016 [0x1c9754b0410,0x410697b1c7cf51b7,0x860e820820d2f5f8,0xf8f07faa5a501041,0x69e60f71efd2507,0xba90a49252a7c4a0,0xa924948525014948,0xa476183db8520c72,0x982981a680830778,0x34f2f5b8f5e92492,0x83bc04928524910d,0x924906d2443772,0x4920a25010999140,0x42a4049219b40a60,0x59b75d80c06534f,0x194c7bef57c1e7c,0x20b0015000002050,0x2a0e740aa53d4fbd]:=by decide +kernel
theorem a128:Q 1024 [0x4a44929480820,0x83093f2f77902e4a,0x449305ba50925284,0xc0ff02bb96e842ce,0x15855e225fd70410,0x41041851e11fe797,0xe9dee7203c807744,0x859dd8ee8e80dd82,0x3ae86d3aec8ce004,0xa0502a15f509fae,0x47eff6157263a9d0,0x4820830a7c26fcbd,0xbebb49250a3a0524,0xa0af4924a0a0a492,0x503ba75272bd2852,0x509fc84de2501755,0x31405d84bc148369,0x28542966e127847e,0x241b4a150a41b0dc,0x41b90a50a8520d86,0xe06f9027c50b4750,0xc09a15cc7a616dfc,0xf90a161175087c91,0x20820d327fbdae3,0xefba9421eeba9475,0xd4a3a5b75275d2db,0xa4bb0a49028140a8,0x41d491e9ecf1f5fd]:=by decide +kernel
theorem a129:Q 1032 [0x863c22,0xc8470c30004d8918,0x6000000f40140040,0x6405401400405400,0x2042131200000500,0x30381d0c3820ea,0x7739f0fc3430e841,0x814c608844c830c3,0x61ead2e0aac6a264,0x4a400808ca880ec,0x134b14e17f501041,0x69e5f0720de10f5,0x2480820830bbf2f7,0xf904e924a1774a10,0x74a1490b1282a492,0x41b5124837144a98,0x91220df823d14c14,0xc0741041a616fe5e,0xf7207d249250b780,0x9241b492506ba082,0x4924a08719286252,0x2501099914042540]:=by decide +kernel
theorem a130:Q 1040 [0x825a4000,0xb402010411,0x48e43e8e087fc892,0x460812142ffb4270,0x381c0820ea73e6f8,0x8770805800050000,0x30381dc820ea73e5,0xf886f0160a400000,0x30381d4820ee73,0xe4f885f012804800,0xa00028030381d,0xcb820ea773884f4,0x2197028042,0x96512802a000a814,0x94a8680a340a0002,0x80400080450a8040,0x4100899000000000,0x2d0080410452390f,0x8f820fc002040131,0x2000005000030381,0xd0c7820ea7739f17]:=by decide +kernel
theorem a131:Q 1048 [0x821a0,0x5868c30c6890809c,0x9861a686fe1b8d86,0x930934870d37400f,0x36d8d00086fc0030,0x1b42490b00000052,0x1a0002800810db8,0x19010428028140a,0x28080a0502800,0x2b54a8d48d995a28,0x14c70302815fff65,0x1c014d021a7c0954,0x15028540540240,0x28098540db6371b,0xb1a49aa886bc0a1f,0xf700434e15340004,0x35e00180db121600,0xc0340001000,0x1400403180000001,0xd38000036d3600c,0x600a032000006007,0xfbc000433e53c539,0x24041041a797d7c8,0x970104b480001060,0x3041041041,0x46947945f4f44887]:=by decide +kernel
theorem a132:Q 1056 [0x20850050050,0x28a6b000a0202802,0x8140092354a8d992,0xcc502c06eccf8068,0xa418c0a29140c095,0x4001501502854024,0x28068098db6c6e,0x371a49aa880bc031,0x8140068542aae04a,0xa0002aa150090000,0xae098db6376371a4,0x9aa8809c03181400,0x1506855428548550,0xa4895214a1d74293,0xe7c09c35428d352,0x8648a14a19106e18,0x7d9775142600a43,0xaf1490486a90a501,0x9248ac254900bb2d,0xf92529965c640540,0x15054ec8013a1cfc,0x9221281c093a604,0xe965e59704a772da,0xdc1007457681382c,0x83582081580d8131,0xe3c141b0272698d,0x5440000280c401e0,0x438e061861,0xb4242c00010600a4,0x34000500100d000]:=by decide +kernel
theorem a133:Q 1064 [0x104,0xa240002800000063,0x381d0e3820ea743,0xefb9c00d0fbc0813,0xb4980a82c0c69028,0x8126c35b945b6362,0xa50a50a51843751,0x98050495a2090805,0x2865ca4a6a50c260,0x2a5d2c08ecefa809,0xb01c6a0924924924,0x80ae920944a05028,0x15307a87bd733d00,0x28a429287bc20484,0xd4014928a1a9251,0x24ceba8922529043,0x4434618d18d00c12,0x61ad18d00e9a426e,0x355261321c0c9740,0x7f31b01c09a00094,0x400028000000018c,0xe07437e083a9d0f,0x3ee701a1e7810c24,0xc05580ab0877d204,0x9440936c328b6c6c]:=by decide +kernel
theorem a134:Q 1072 [0x13117931d8493,0x1d8496e3a1574075,0xd0da40a0502a2275,0x107ae48bff621f91,0xd2dc81d89d890281,0x40aa5440ea48f22d,0xfdc110056000a804,0x442e00600002b814,0x5131a2b3c343ce88,0x289a190c86405450,0x201642ace20100,0x442e92510784a207,0x20cc40a4925218,0x9252251249130001,0x2000a00015401480,0xc05000000000001,0x684ee513a9289d15,0xd01d152089b5d815,0xd9f7cd840a0543ae,0x8154a87ff9e644a4,0x3ff0290a92281b88,0x45307a4a12834819,0x13129027b3de488,0x81d21b2489449401,0x59bcd8041041261,0xcf041a69279264ff]:=by decide +kernel
theorem a135:Q 1080 [0x12852492,0xd224782a05429285,0x288b70540a495b24,0x542a15140503140,0x50b9540a49249215,0x4ea2980e8160301,0x80ca6447fcf308ff,0x4a1492489911fc15,0x2a149430a5116e0,0xb0a0524a480a8542,0xa280c314050a4aa8,0x14222f42454b0083,0xc834c46fc91ee928,0x8dd04a14924904a2,0x2751280c46a41b09,0x4894312591bb4910,0xf92152c1041049e4,0x1069a4993fc9239c,0x4a0100000140000,0xc0e0749fe083a9dc,0xe237e22f5221f912,0x41041a6217e48cf]:=by decide +kernel
theorem a136:Q 1088 [0x94292491322,0x5786a0542928614a,0x22dc3614a14a480a,0xa543057b6fea4c1e,0xa030c50154926340,0x93145029053c13e0,0x9030381c0d34ee75,0x15f8947890494006,0x70381269dcea712,0x6e92485812481200,0x50180c0649ff2927,0x9849384a0b220000,0x5000140181c0e89,0x3c10753b9c48ba40,0x112781402104,0x5140405408aa549,0xc01468140001008,0x1028a1500a0000,0x68140211a0d01,0x54015026a34d490,0x908051a0d0000402,0x42a0500a49249,0x512048080aa0301,0x80c891e524f30907]:=by decide +kernel
theorem a137:Q 1096 [0x125124924,0x916d489bd2482493,0x75e4a80a44c4ec89,0x6d24922616d245b,0x8522da85282c4ce9,0x22da5206d21516c3,0x6dd3a26d90186488,0x9549482695a925a0,0x4d256c2928528135,0xa15256c90db1b42,0xda8b6b480a922cae,0x4904d20908a450c0,0x6031372980ee64e0,0xe92492490a904ea8,0x31db9f85301d02c0,0x6030194c897f9e61,0x2ee942924913225f,0x82a0542928614a22,0xdc16140a50a52405,0x42a182fdb9752d50,0x186280a549550292,0x4905126e3e0100b0,0x180c065329dcc259,0xd24924904ea82ddb,0x87904f80e8160301,0x80ca644afcf30957]:=by decide +kernel
theorem a138:Q 1104 [0x4a29749,0x28a3c25143801016,0x205248369286c4a2,0x49249131129204c4,0x5b89426030180ca6,0x491fbd913f808952,0x1482513f80103600,0x524092da86c51249,0x2480405080a00002,0xa006f5c0000b0180,0xc06532277dcc263d,0x241043089de0a13c,0x4029248490c14260,0x148585292021346a,0x8616f3d450186280,0xa572b6a064813106,0x18260196c930d058,0x71b01902789cac36,0x1b6a2de3cd30305d,0x30315c084f029250,0x24a14916d24a0a90,0x2924924484924124,0xddf9292d024a2094,0x2924902524924a04,0xd24924ddb9292264]:=by decide +kernel
theorem a139:Q 1112 [0xd91002a00540222,0x971ad00303037028,0xacf238687dc0289a,0x190c80c804500020,0x5642ace201480000,0x1502804208018d0,0x2a0524b0b91aa883,0x9c00010280010a80,0x403157a8152d0208,0x20d315bf24dfa4a2,0xb71124a2a7512913,0x8814924948844a18,0x92095024914f9320,0x262a582082082082,0xd349327f924dbc5,0x5ea453f224082083,0x4c52fc935e4c8abc,0x98e80e130911d0ab,0xa03ae86d20502815,0x153a8a3d724cffae,0xc8a7dd8e96e3a5b8,0xe931d91d89028140,0xaa5450ea48f265fd]:=by decide +kernel
theorem a140:Q 1120 [0x1289245ffa02a048,0x40548149246a50d4,0x924938cea24912b9,0x5124924603a77440,0x743a9028140a054,0x59ea2d79e8012892,0x45ffa02a04840548,0x149246a50d492494,0x59ea444ae6441249,0x24854824e980e9d0,0x8205028154a8b1d4,0x91f3d4940922fdd2,0x5163a50549209209,0x2715e24841204e4b,0x64d304e032d09c90,0xb789d0278d8084e2,0x6e626dd21b63721b,0x60ef713e698180e9,0x81cae54278e05248,0x5490a904a1754298,0xe816030180ca645,0x7fcf309cf4924922,0x6457f0509e281492,0x4a28284d029430a5,0x2406150a854b5486,0x18a028124d2de281]:=by decide +kernel
theorem a141:Q 1128 [0x4924ad0a8,0xc5c13a2df0205503,0x600492498496d636,0x4520ff4924942cf1,0x52d020820d3187f2,0x4ffa0ec4db000208,0x34c60fc93ef18ba4,0xa30f11284fd460e9,0x4941d24948844a18,0x92095024917fc5de,0x4c9152c104104104,0x1069a4993fc927bd,0xd922ff7498e96e3a,0x5b74991d764678a3,0xaea40a0502a9517b,0xa923c9e7f642dc84,0xc261322ef85b84c2,0xd93142d93098a3b2,0x33baa22410410410,0x62e797fc8724793b,0xfe924924924c2612,0x5b91b689270381c0,0xd34e923f13afa2df]:=by decide +kernel
theorem a142:Q 1136 [0x1251a780924a1,0x4908124864a34749,0xcc78a12a282804c2,0x633fc0944c66e492,0x49248c2224b6a092,0x1308bb97e4a21e92,0x42a76c444926924c,0x21e214d40410698c,0xbf993fca2f49465e,0x814906d249405249,0x129420e928625140,0x744a0392bb42cf14,0x8bfe4725d2041041,0xa6327e4a27012519,0x3a4942be80a945ee,0x40588149241b4a,0x1b12512723d44922,0x5132490b3c84c5df,0x41244e4ba041041,0x410418c7e7cf279,0x24a17012518fa894,0x2be80a945ce00405,0x88149241b4a53125,0x12723d47512a9241]:=by decide +kernel
theorem a143:Q 1144 [0x1225237f02,0x250b7248105220a2,0x2fdd451bba84ab21,0x3773de125b890220,0x80c8148dbe280c90,0x486391280c912521,0x2f73be609ac0aed8,0x8158a0293aa14942,0x9128370585250a49,0x130b705494294890,0xaa10dc6d4b540618,0xa225249251b3a252,0x8534814941054924,0x1241250c49000984,0x8049249311308409,0x904273753d165102,0x49a102a20da51,0x16d25204d206485b,0x92426424126a80c9,0x204a20a424ee6f93,0x1020454485b9216e,0x46bf0909c0616e48,0x5b2d9315b930b649,0xa4380c85b2623726,0x43fe4832185bdd37,0x847dcd784db09048,0x65b7c8d5c18d3d52,0x558cff124191abc5,0x149242545228a409,0x930984c29417b6a2]:=by decide +kernel
theorem a144:Q 1152 [0x49474ea429,0x2492825d25214924,0xa0292727e2913494,0x7df25d75058a4743,0x70a4f10b3a901c02,0x83cd31c3f2523a7,0x5d7524944e8aeba1,0x3aebb0abba2fdb08,0x140a05472ea951bf,0xf3ca092492485752,0x93a603a74209028,0x140aa546eea39f9e,0xc0148e5e292090d9,0x168549125214f743,0xe12134a432eb8849,0xa141527673249245,0x249244af2134a922,0x8a428ee839309063,0x8f8e1c95237f0699,0x236f89250c71e814,0x9249429405249429,0xd49caf8a45017613,0x21752bdb05251c38,0x92490812422509f,0xa894052862882340]:=by decide +kernel
theorem a145:Q 1160 [0x109ac53,0x4514554534d788b0,0xc0c5458aa84cd865,0x84d34d34770c3bad,0xe29a29aac268b08c,0xc545c2a84d584584,0x585584d04d643875,0xd5584a6eb38aa8aa,0xab1282c75f09a980,0x285fc1041041041,0x69a49e492abe492,0x29200e32f8c3c990,0x936490b72126a8a2,0x90bbba7e4c409324,0x310492492482153a,0x1b41028140aa546c,0xeb99ec0148492df2,0x4121b16854912983,0x8fbf24c801005015,0x290475e8929c0010,0x41a635fe792a1d41,0x3e9396f203f6dd04,0x10698e3f98e9ca57]:=by decide +kernel
theorem a146:R 1168 5 (p [0x49242a49242a48,0x250baa19f765e14c,0x740b0180c065323,0xc7e798563a492492,0x1504ea803a0580c0,0x6032991dff3cc2af,0xd249248275401d02,0xc06030194c8edf9e,0x6156f09ac5345145,0x545371c45161818a,0x8b155099b0cb09a6,0x9a68ee18f75fc534,0x535541084000002e,0xb880400a1028100a,0x814821550a0a6842,0x40a1500134020d])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d4 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35))))))) (A (A (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44))))) (A (A (A (s a45) (s a46)) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))))) (A (A (A (A (s a54) (s a55)) (A (s a56) (s a57))) (A (A (s a58) (s a59)) (A (s a60) (A (s a61) (s a62))))) (A (A (A (s a63) (s a64)) (A (s a65) (A (s a66) (s a67)))) (A (A (s a68) (s a69)) (A (s a70) (A (s a71) (s a72)))))))) (A (A (A (A (A (A (s a73) (s a74)) (A (s a75) (s a76))) (A (A (s a77) (s a78)) (A (s a79) (A (s a80) (s a81))))) (A (A (A (s a82) (s a83)) (A (s a84) (s a85))) (A (A (s a86) (s a87)) (A (s a88) (A (s a89) (s a90)))))) (A (A (A (A (s a91) (s a92)) (A (s a93) (s a94))) (A (A (s a95) (s a96)) (A (s a97) (A (s a98) (s a99))))) (A (A (A (s a100) (s a101)) (A (s a102) (A (s a103) (s a104)))) (A (A (s a105) (s a106)) (A (s a107) (A (s a108) (s a109))))))) (A (A (A (A (A (s a110) (s a111)) (A (s a112) (s a113))) (A (A (s a114) (s a115)) (A (s a116) (A (s a117) (s a118))))) (A (A (A (s a119) (s a120)) (A (s a121) (s a122))) (A (A (s a123) (s a124)) (A (s a125) (A (s a126) (s a127)))))) (A (A (A (A (s a128) (s a129)) (A (s a130) (s a131))) (A (A (s a132) (s a133)) (A (s a134) (A (s a135) (s a136))))) (A (A (A (s a137) (s a138)) (A (s a139) (A (s a140) (s a141)))) (A (A (s a142) (s a143)) (A (s a144) (A (s a145) (s a146)))))))))
end Cp11u2d4
namespace Cp11u2d3
def R:=l2 B p11u2d3 p11u2d4 1173 11
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d3 i n:=d7 Cp11u2d4.safe ok
theorem a0:Q 0 [0x18dc6ec30c30,0x5704d5023c2a2b02,0x1f020dca805e3433,0x950ab3eeb4d35815,0x5a702a820901fc0a,0xf0670559f75a05c0,0xaa0edb0577a01c13,0x2b80a801804521,0x50a8042bb6571a30,0xc30571aa80ee1515,0x80df81cae541230c,0x15c685702017950c,0xe542ac88f6aafa01,0x541daabce2733b5a,0x288f6a0127554e60,0x4f03d1a80452150,0xa8042a0221108845,0x902b6406745906b2,0x7345991cc2e01440,0x5f442211f400d164,0xae89a012582592,0xd1058f5164009e88,0x21868fa882d16513,0x5944146545945914,0x468b28b2ce288268,0x28b28b2cf2aaa935,0x5955911fbeb2ab22,0x3f4c60238ad515a2,0xd5c595456ab0d26c,0x399aaab65515aaab,0x5805e0b19b200b8,0x2d9059cd911e2c30,0xfc162b059cd9118,0x2d9058ad760b15ca,0x3fbb947e4af15dce,0x462b058ac17bb92d,0xc02761aae46007b0,0xc16c305c96e0bf5f,0x60bf416730582d9e,0x4460681073138047,0xc003f24037103248,0x5706460c92154052,0x42bb681064e2724d,0x14984e251200fc0,0x1f1289dadda5bb0,0x4c0442211341a884,0x7d02b05805e882e4,0xb7009c028803e898,0xc226855108fa1768,0xca012584992f5093,0x25844163d4410c34,0x416882d1f59f5105,0xa20a20b059cd105b,0x27345947d67d4416,0x68cd105505105b22,0x347d44166a8d1041,0x60a3c808844226c8,0xec60d4422c815b20,0xba2cc8c00f0ca20,0x3a211340ad108fa,0x1768ca0564b04bd4,0x30c964b44163d479,0xc3441689a8fa882,0xd195105a2cb3ea2c,0xa2c9a23459571459]:=by decide +kernel
theorem a1:Q 8 [0x442211364763,0x6a211640ad9061d,0x166460bf865105dd,0x1089a0568847d0bb,0x4416f02b25825ea1,0x864b25a20b1ea20b,0x3861a20b44d47d44,0x16882d105a2cb3ea,0x2ca2c9acb45964e6,0xc3057c160abb22b6,0x5960a7828ec82c8a,0xd915827e09b825e0,0x93823e08b821e083,0xd22b05903fc1607b,0xaec0ef039c0df058,0x606bb206782c0c7f,0x416082e905fa0b67,0xd059f59658a2ea29,0xa33171945058a69c,0xfd340bf36062e328,0xa69a68ba8cc5199e,0xc5d75345999b89a3,0x305b2d966ca682f5,0x2df5559b8ea6a4c,0x169335266ca9f3b3,0x71dd9bbb31a4cd49,0xca9e9311eaab4988,0xf585c96f63b1a4f5,0x49eac3d526c33413,0x981248a017f3016e,0xa402be0360c26350,0x15635006492450f6,0xb42a48929bd52158,0x1521922489489555,0x49aacaacaac88fd3,0x1814e2b559559c55,0x23c56ab0d26caac,0xe2a80ee2b5556c80,0xce0b64460b65b20b,0x67167967911b0c09,0xf058ad965915b223,0x15810ec8ae51fddc,0x8c56c8ad9118ac06,0xf05eee4730bb0d96,0x1b2fb61d8d992dc1,0x6fb6582c16c82230,0x5f2fbe40d89c053e,0x98278013e0812e30,0x6460c9215c15242b,0x832803b6c4eb7138,0x7f829589c4c2405,0xfc4e91656c80edad]:=by decide +kernel
theorem a2:Q 16 [0x49249,0xd86ea732613ac97,0x50afc9d65570ade0,0x3240abe436054fa8,0x53e4852e4fb25261,0x80cd75249610393a,0xcf49061ec9d527ec,0xd920ca75a496496,0xb27567d87b35964,0x820b061ecd6592fd,0x87b2412581df24d6,0x1a2086883592ea14,0x78d4c6143c0620cd,0x9fe1a20868c3d92,0x8860235059ce5baf,0xa01318329d699aea,0x492c6b3d00c218d4,0xbaaec02a82051e8,0x140200e724924924,0x9c4e64935939e649,0x35909df3323d1920,0x924924c8fb799242,0x6f64267d6926ea49,0x4924960b675a4eb,0x81275de93ae049a4,0x96c92ce0496ce659,0xf4964d65e0590496,0x4d6592d125ea89a4,0xb4496892d125fa88,0x4be12b849e4b94fc,0x24708fd10423741a,0x22b25845e113843e,0x8d01e10b92fd4576,0x4ba5104960b25ea4,0xb5d82d764bf75f49,0x6098c125841ec303,0x5c9610392c960b64,0x96bb25fa4b04960d,0xb92fd25aec96092e,0x925fa4bf192c1258,0x19f24d61a20820d6,0x4ba83fe353183ef0,0x1883868820c3d928,0xa6023534e7350ccd,0x4026306424964ea0,0xb398061ecd658d40,0xa01028f40a010063,0x80482461bd0698c1,0xefc636183ce01cc8,0x349249186f41ba90,0xe3184192312f10c,0x6bb1a93adb7bde9,0x26e0493702c9351f,0x493702882cf99441,0xdf1aebe90e521cce,0x58f075e504f728b2,0xeb2eb2e2e660e790,0xe921822838e2ca83,0x6fd072aec504874,0xea0a4c0d7d57609e,0xc87a836faaecf6cb,0xd4551b0cf7e30110,0x884422c815b20d7a,0x2c835939a2cc8e61,0x700a20d3a21108fa,0x68b2019f44d009,0x2c12c96882c7a8b2,0x4b065d10430d1f51,0x5a20a32a2cb2a34,0x413414594596418f]:=by decide +kernel
theorem a3:Q 24 [0x6c1020e1,0xa0d24126814d0efc,0x935261db8066b020,0xcd0e3c9019792681,0x4d5d926ab4806055,0xe21b03af2421f24d,0x29208149364a68e,0xc904c60c94965105,0x92682fd929abb241,0x641929a1d3a3ec94,0x9051045c1a0d8000,0x6814d0e7c1a63,0xe5c0335068359f4,0xa68ec0a63e40268,0x226a1066871e30f4,0xa0580c869288364,0xa01928355f40a010,0x29b48f40a0100878,0x4824619906b273c,0xc829b21c3e6587a3,0x92492030d9d680,0x1e94024891d01f99,0x2437f64377d68f70,0x2107bd24dc0926a2,0xc926e0516732cfa4,0x9a6b2f02c8249a6b,0x2f1b8dd861861ee0,0xdbc3670d7c49ae1a,0xb869f810d1f5c2b0,0xbc68f417eeb4d1d,0x814c74e0456080cf,0xc3370197e0c3647b,0xad02e04297ddb085,0xc2ef7a01c0df8f40,0xc02291e8f180401,0xfe01209186f40ac1,0x6193e641a0b39e05,0xb0c31f0092492300,0x830585ff8d41d201,0x24625eb47b816486,0x2f81083de926e059,0x26e049351f493732,0x882f02882c022b04,0x1a0d80000006814d,0xc3c1a630c1c020d,0x68341a1906834c7,0x489a8340c1060b0b,0xfc1b01341909441b,0x2500c941a0500814,0xc0a01007b80482,0x461bd0698c2f7c63,0x6185de0dcc834925,0x264aa30d2a0fd068,0x4198e0648c4bc431,0xaea46b8c64eba524,0xdc6926e64934c617,0x3a32926e35105bf3,0x2885be0d35760d64,0xe60d9000001e8545,0x616b81582c2cf008,0x340ac0acd0b1c1a1,0x902b1e82fd104187,0xb2d35761066381c8,0x4a20573d00c218f4,0xa01028f40a0102b]:=by decide +kernel
theorem a4:Q 32 [0x43f455dca,0xbb17d17d14762bf4,0x5459a8bf65998a26,0x38acb144bf15962a,0x2cd398a8b3516731,0x13c5458a20b8a294,0xc36f3559653425f3,0x65c59a29a2b04fd0,0x66ea69a6b26b2738,0x5896e6881e69ac86,0xce0b0c9cd0c3cc74,0x8ac1d7564257059c,0xf507fcc60eb33059,0xccd6582c1369641a,0xf3596c82c826e257,0x894e24f892ecb458,0x91e8b39889fe887e,0x203877e1cf870e1a,0xf85ee16b857e1478,0x4ee12783df33073c,0xe6cb39830e097eb2,0x579a2439b633447f,0x36c669cd9859a736,0x6166a2ce62279a1f,0xf9a6b326b82cd669,0x4183aeacca7e0bd5,0x907511dc166b209b,0x49ce964d641665c7,0x34145a4c3f74998d,0x861abb0fd31aed86,0x17782c2cf6198e55,0x731c8c24761aecc7,0xeb0c1e731c95ec39,0x55d87ea4d76c385a,0x4ec6c349c2e47ea4,0xec6c385c8c17f61c,0x8d9399cc46f10dc3,0xef0edc397d1869e1,0x8f860f0b119c2b70,0xa1f4611fc2c1f785,0x88bf0bb1c2ec622b,0xcc2f6385e8ce6088,0x9e0410d069a223c0,0x4824d029a21f926a,0x4c43700cd759a824,0x126814934030124b,0x24d029208161a35d,0x442f259021392682,0xfd02ea20f92098c1,0x2eb3324d92920c9,0x51f64a4828824f0d,0x86c86c921309f608,0x2e207880e487fe1f,0xb87df0181f387be1,0xebc343cf643c7159,0x25b05f8e7a6fa4c2,0xba6022b066bac9a,0x9219f866e4fb177a,0xaec985274c064242,0x2f089c92dcf49060,0x38e4fb0364832906,0x9fd9e324105dc11f]:=by decide +kernel
theorem a5:Q 40 [0x924954934927,0x1389de926a4c55fc,0x93dd8aae4824aa4a,0xa4922a7e2713ad24,0xb7a92412582c9d72,0x4d9c49575ac88c9d,0x55f702a824eaaaac,0x96c32702d9275a4e,0xb81275258a8e4bde,0x92bbc0934eb724f0,0x3b9004106029f844,0x537c00c30c304416,0x22cc1a845981508,0x8336249681609601,0x6000001e80280081,0xc81e802800809324,0x884452f4496293,0x8441200420441206,0x50f60968d0c92514,0xa45148fa8936605,0x23ca39945105a02a,0x20d8014430d10aa2,0x5607bb661eee937,0xc092d1181ef4a15c,0x68c63618a3fa9c08,0x145c602e31809e09,0x8cbb00ea41ec1072,0x4f9e46a083b561aa,0xc02c125e259ef24c,0x97a92f500b2582c0,0xa2800b0c307b0a86,0x190ef60221108b32,0x39afc028b2194590,0xaa2056c8a1e88a0e,0x8846900a2c815a2c,0x8551083258258218,0x64b6430c96c92d26,0x88f51051a5105b28,0xfa8a2c820a2cb3ca,0x2c828b2cfa8b28b2,0xce28b2aaa0b55955,0x911bee50f5416556,0x55c44627f89ee277,0x89cea8ae95416556,0x553589be936182aa,0xad955949fa0b0417,0x4b20c782d9f416c8,0x8c1059e59c416716,0x4460d068341a1906,0x8359f40a6aec1a63,0x135c026830dd4034,0xd06814d131c1a,0x63121c0221a0d030,0xf40a0580c84a20d9,0x28064a0d028040a3,0xd0280402bf350683,0x41a1906835939814,0xdf41a63133c02683,0x1b0d340340341a0,0x5344bf0698c47f00,0x8800c3d028340321,0x28926c9403250681,0x402051e814020157]:=by decide +kernel
theorem a6:Q 48 [0xc6e376186182b826,0xa8c3e15158c2f812,0x75ca805e342ace39,0x50ab3eeb4d1d8155,0xa702a8209183c0af,0x559c15d681703b6,0xc15de80704c0c0e0,0x2a00601148542a01,0xa800000017fc222,0xfb84422022c80684,0x5900d08ca4bc30c1,0x2c600cd89186000,0x180280081c80,0xa80280080a920044,0x222f7a24b179c220,0x96090029e808ca48,0x19081125924a5122,0x8a22efa465449b31,0xa91951cca2882d09,0x5106c06a20568855,0x102b0006882582e4,0x267a892c5d725ce8,0xe2e7822e3a22df92,0xc5b788939d45024b,0xd0960964b61bbea2,0x5c8e92fd753a4ba4,0x925b24b4416096a9,0x2d105ba8b24b4416,0x910496882dd25fae,0xc3da2417497cba3d,0x25c3da241258137c,0xc2083016bc222d3,0xe0059f1861861822,0xcc1a8441787a1107,0xa497a12c9246180,0xc00401e80280,0x81c81e802800809,0x3924921b0d2612cc,0x959165c96647a380,0xc924360b1f23ed93,0xec94986032124b05,0xb24eb3d24187b259,0x86b24eb036483292,0x5925b2ce24b2cfb1,0x93596482c8319359,0x64b66324824b676d,0xae3461861ee31b0c,0x5870c3947c57fc0e,0x41e15815dc6187b9,0x7605c0805ed42ec1,0x6bbd6ebe804160eb,0x587c92c964b0592c,0x2ef7a01c931e85d8,0x4523d0c30086180,0x4b4713ea24b15bc9,0x73a3d10e0802b3d0,0x1e8e25d45028825a,0x2c92c30dd4417e8f,0x522092c30c964b25,0xb24b2592d977d44b,0x2592dd753ae92fd7,0x4974344b05d25f2e,0xeb497926b024bc93]:=by decide +kernel
theorem a7:Q 56 [0x37b8d6e33b8cb,0xf23d182c63f9188e,0x5e7185e4b717de47,0x2f38b9e2d3c8f472,0x8f8aff23b9d10e2a,0xbc96e29bc8e88792,0xdec76392de4b791c,0x96fa391cc2f23b1c,0x8e1723d1c8df7233,0x9c8c47237db20d0e,0xe884470783044223,0x7fa24b1bdc12c97a,0xc11084189442088,0x377c44d01879154,0x1b9d147d006df48,0x82030e445148a28f,0xa8c95120a28f28eb,0x5192ac0a384f7011,0x934f46d71b3c6c7c,0x18d7e35b823578d4,0xe34f81a5e46c8d1e,0x56343c8d9242aea,0x20b747a91a410092,0xc964b831be246271,0x83dd7496bb44ba41,0x82bbe24567153ddf,0x50a2f23aea75d017,0xfd764d4e8905d001,0xf9775be384358114,0x1f09df8222001108,0x8cfe892c67718636,0x1115a232cd0a40,0xb8e88cdf01391084,0x88a32544828928b2,0x8a20b08aa8a20b45,0x1f51441691051441,0x68a3ea32544828a3,0xca23d444a8028813,0x9c0000000cce1119,0x7c12c045900d08b2,0xc23280092c634,0x61801b4d89186000,0xf4002903d0050010,0x3901500500101502,0x821a0d24126814d,0x195c93527a300c90,0x1215649340a49a01,0x821b064f91d01e49,0xa052410292cc34d2,0x4d92920c94965165,0x9c49359f6326b2c9,0x5906326b2d16632,0x4828b20d06ec0000,0xf42a2b191c0ac16,0x31f8051d40ac02c1,0xa3d05fa153476050,0x5d20115820637182,0xb87bad028051c8a2,0x57bd00e318f400c,0x2291e8158040ac0,0x186180c5e11979f1,0x2c22022ce02b08fb,0x800c232e008c4e88,0x459c116461bb7b12,0x30c000001e800300,0x1039015015001015]:=by decide +kernel
theorem a8:Q 64 [0x242a14545a05,0x2080a8d082b451d9,0xd0a2d28110a508a3,0x568abb00a140a08,0x2a114d601ca81414,0x80aa1980a8502800,0x6026350a8018abb,0x1a0d414309ac02,0x821040038475f50c,0x3c804d054308cc1b,0xa154660d8a854d1d,0xa8502942a1164800,0x68152c065b050529,0x20a85d2a8adc9108,0x8089a01a11540342,0x2c8003088eae0020,0x680074708cb,0xce11c30c00d36246,0x18000003d0050010,0x3901500500101501,0x10116403422c8068,0x45903d088e9e0020,0x2200001a001cfc23,0x40380060009b128e,0x88000007a00a002,0x7202a00a00202bb,0xd00345763d1e8018,0x15b3e81591d8559f,0x40a2bc40ad9cc303,0xa380581cfc320560,0x565960565160d671,0x28af102b6687702,0xb036b80050a85704,0xc047232e31a26a26,0x8c63028a00340ac1,0xa056ae2012c22116,0x41a8b20d45991e8d,0x11b3d1089a0568aa,0x15441605ff469009,0x2c12d90c325aa4b4,0x9a20b029fa20861a,0x269a882d105a20a3,0x4a2cb2033a2c9acb,0x4416414596794596,0x4468b2688d105505,0x1659118e6e3978e4,0xe38f82c56c8e2eca,0x2d9118af166877f4,0x6ff1b1c67f199d91,0x95c56323b388c5e3,0xf8bde2b175c5af6,0x4597618b0ecaac56,0xf157c52f618a3e0b,0x65b2c160b64e6c80,0x2ece2c8a1e2313fc,0x9635f92d125a4d10,0x592d944564bf515d,0x92c5e744164b4674,0x74674791a328fce8,0xe2b9d1f764b5da3e,0x92c5274651f25ce8,0xe4b49a4c97e92d76,0x4b92dc9725b92c97,0x2325fb23f4972349,0xd8c972361c2c9723,0x91801e4b6192e464,0xbf59f49723059cc9,0x72364464b9182df6,0x4b64960b4596470f]:=by decide +kernel
theorem a9:Q 72 [0x2211089a0d4,0x423e81582c79f441,0x725b8f2e014478f4,0x4c611342a8847d0b,0xb4650092c969325e,0xa4b4992d2611058f,0x510430d105a20b47,0xd67d44168828d20b,0xa5105b27344168fa,0xcfa882cd19a20aa0,0xa20b059cd1f5105a,0x20a3cc26c23334d7,0x8ccd14d54d54678,0xc26b37116116154d,0x569341159708cd51,0x1c233541c4870eba,0xaa0c2d319f4c53f0,0x7fc5541169541579,0x57157134266aaaaa,0xaaa3355536c6ae22,0xb7dab8aa23571418,0x4d5555c71542788a,0x6e0fb9aa9b0354d1,0x59aa8ad504660aa6,0xeb89a69a2b355c7d,0x57134d6684cd3555,0x55555c5535ebaaaa,0xea33c452f07bcd54,0xd5713466a8ad5c45,0x62355505aac8ad95,0x5955911ab898d515,0x8ac5673571655118,0xa4e0f3a4c57eaaca,0x4d911ab3b0582d90,0x5b22305bed507157,0x1c5911b223359ae0,0x63c3a2cd78aaf119,0xc0e5cf45cb1f8cef,0x119c9be0cb1f2e7c,0xee7789ae937075e4,0xafc6077345c6c763,0x3937d76d31daac76,0xab1db4e06d31dfc7,0x671d7cd703931c66,0x3319deda633198a3,0xe0e7ccd1a8d48d50,0xc23c3a0528528a20,0xdc23bfa861a50268,0x2877746923b7c360,0xaa9ad1aa186940a8,0x614a19220dc2bb40,0xa860339828294905,0x508a2e0e3a88064a]:=by decide +kernel
theorem a10:Q 80 [0x4cd,0xd4dd4d65566aaab3,0x715557eea131ffcd,0x64c6ae2131f9d509,0xebaa4ce73357519b,0x22cbeaaaaf565aba,0xaacab8b33311ca5e,0xaaa3fbab23618ac4,0x6acc7e2b5456a98f,0x77bb85e8c56a8ad5,0xb9c8f47bb15dce55,0x7b1eed515caaf233,0x18ae462b1198ce62,0xb1198ce6a82ab030,0x201ffc61fde0c04,0x1004c0560d808242,0x60820c02b30fde05,0xb36a003324c00003,0x40940040161b0d90,0xd924d37b21098fcf,0x826acc7f019ac09c,0x1f7e1b99255d6ab8,0xc84dc742ad301541,0x9ac90dcc93ad90ea,0x33d0ab4c064c4eb6,0x438190f6c58f9bd9,0xe0653ad96e075a1,0x3375559b8ea6a4cd,0x54d5557e84cd66e3,0xa8faea8f6ea9aa9a,0xc31e7f519ab8eaab,0x49ea9339ccd5d466,0xc3161f5575555571,0x5446631f3c563d78,0xad515aa2b5651f1e,0x5d5c456fb5711588,0xd5b9eee557ddc2f4,0x62b54572abca3e2b,0xf98c566315ca3e2b,0x158ac56a82abd899,0x9848fae4e1f3e42,0x4264e547c7c4e1ef,0xf121598d41598184,0x84c924924984eab5,0x3078f84eb6485606,0x13c923131415dc98,0xa124a276830c3dbe,0x3d78d87a718d276,0x93d82a31a80a303,0x313860a0985b2428,0x335a268a6d16d96]:=by decide +kernel
theorem a11:Q 88 [0x9,0x2010d8a113f09225,0xd49048437c508684,0x2a4124fcf12505c7,0xabe6f5252100d90,0x8772741ea87b4482,0xa111e4e80d525401,0x525752761b0d9ac3,0x64934dec8426443e,0x9aa43fc066b0270,0x87786e649575aae3,0x2134d7a156980aa0,0xcd604e10df0dc41b,0x9293d6abec87519e,0x855a60213064c4eb,0x64381908b7e153c2,0x7d90e0653ad96e07,0x5ba9ba9ba9aa9aaf,0xa6c0d56433aaabb9,0x90be683a84c85734,0x84f31abe9abb5690,0x983aeaaa4d555ebe,0xaa0ea3316dc29fd5,0x27eea33541d6961f,0xbaccd50587c80056,0x20808471883f8302,0xdf0104d8410484c,0x2628300acc41780a,0xcc6800cc680001a8,0x2800807b8618466,0x69ae134595266ea3,0x3f6135c0c8273711,0x6116509902fa9a93,0x1988dd708cf5c611,0x99ec673e7ebaeb0b,0x4c5af0a3c5d45d52,0x613c55640feb89a1,0x33755480f5755427,0xbb9dbee5613c559d,0x88e5613c551184e7,0x72a7cee92fddcaae,0xa84d5098b4e1439a,0xa9aa9bbb355ddea0,0x8cd534d34d355355,0xc4d35e2413ab888c,0x81f341342669aaaa,0xae269ad505535ea6,0xa4d55556afaa83a8,0xcc59f09fcd57d347,0x62b04da457e9ae31,0x5822be64c30c40be,0x4078d880710d984,0xc3d125429181c151,0x868860aec1598dc0,0x198d04e8a6d94d96]:=by decide +kernel
theorem a12:Q 96 [0x571,0x37534d34566ab8fa,0xae269acd09aacd39,0x9aaaaa9af1d75555,0x55519ab8ea3317bc,0x2f7355355c4d231d,0x515ab88ac46aab73,0x5c2d56456c9cd5c,0x5954466354562b65,0x56556446acec5e70,0xbbd26caaca4d911a,0x4c8bf6416c82d911,0x82df6ad38ab8e2c8,0x8d9118104341b012,0x9340a6918e49a93,0x22fc0b26b0dd7106,0xc37504824d029268,0x166a15809049a052,0x4d02a26b38c34935,0x5c40a68ec9355c64,0xa6d289a2ef85cf09,0x364a68cc9355c64a,0x8fb2524d479571c7,0xd861361155555571,0xc4519ab88a45bab8,0xaa23571161161555,0x54d7890cd099aa9b,0x31585ae2aa2a2d5,0x54d55ab89a457ab8,0xb2fb5446ae223342,0x66aaaaaae2ae2aaa,0x8309aaaaaafaa84c,0x161679aae26aa6b2,0x688d565507102000,0x1a0d001a05348b70,0x682c8af00c801a0d,0xa800d029abb06ab,0xc806006809800d02,0x8040a89a6858f093,0x55c64a01929a3b0c,0xe058355c64a68cc0,0x2a832534e63d1280,0x47243948729ec672,0x8b3397199bad872e,0xb33f48643227e514,0x4643221e66433908,0xe63d4867b19cf9fa,0xa4f521dec5d70afc,0xf7a9ef555a4ce7ae,0x243bd8cfa7ab0d06,0x83225f534e68321f,0xe4af217c83f6198f,0x531a0e54f9dd25e6,0x3dd98d066341c95e,0x2e7856fbb955e54f,0x955e54f31dcf770b,0x3188d072c7aae4ef,0x3188d072c7c2c8a7,0x947cd31ca3fa8333]:=by decide +kernel
theorem a13:Q 104 [0x442215,0x44d06a211f40ac16,0x48ba20b92dc90f00,0xa2473a21544d0aa2,0x6308fa0068ca0125,0xb0c12d9093258441,0x63d4410c34416882,0xd1f510582d768820,0xb051a5105b273441,0x68facfa882cd19a2,0xaa0a20b059cd1f5,0x105a20a3c812124c,0x249072711ff21213,0x242a47b82711de09,0xac0aa0ac0093026,0x491cf09dec90ad4c,0x241249249c4c24b6,0xb53098a0c6e4c509,0x2512aaa1354d5595,0x55c7d34266aaaaaa,0xe2a828309aaaab88,0x4c8df5553582c327,0x355c4d65aa6ab8b2,0x23559541c555416a,0xb2cab888d954c6a8,0xac56caac88d5235d,0x9564b70c7d26caac,0x88d555b2936416c8,0x8c16fb6416a838aa,0xe20c91586c9269b,0xd8684c8dfc13548d,0x780c5604e1b24c4e,0xb6426c0f42ad3018,0x467c57324abad571,0x90abee0550602a83,0x204f13ad57190e06,0x4269cc9618bcdec8,0x70321decb703ad17,0x114d709ac5345145,0x54534d788a331711,0x59629ad5118b89b4,0xe22c23315162aa13,0x36984d72c269a69a,0x3b17fc30f14d1693,0x5536766e26d8cdc4,0x56fb37154466e268,0x4e7669ccd5555711,0x1aaae3aeaaaaaaa3,0x357517dc307355c4,0xd54d159a8b545668,0x26b5553551551555,0x55c55c5535535515,0x5569c45845555b60,0x62aa6b0585fe6ab8,0x9aa9aab2a8aa826b]:=by decide +kernel
theorem a14:Q 112 [0x359d9b,0x88af17dcacdc5511,0x9b8aa2337134264a,0x39b8926e2b555355,0x575d551ebd5555d4,0x65f0e5cd319aa9a2,0xb355159a09ae490d,0x924d36b21d494fda,0xaa4a3c0604cd55c8,0x1309cc4e09c87430,0x19aeb36b36b21d46,0x7b557980c989d6c8,0x7032125eb09d6438,0x194eb610f03b900d,0x80000006814d24fc,0x1aa926e0181300d0,0xd029a3b06abc806,0x10d001a05008171,0xa6871f31b2100c84,0x606c840325168940,0x23955509aa6aacaa,0xae2ae2ae3e9a1335,0x555568b555211c26,0xcaaae21324bd554d,0x6c8cae6ab89acb15,0x9acb2ae2688d5541,0x62b15dcce6caacaa,0x2320fd5918ad911a,0xa493b2ab2ac8f469,0x3644693b1b293652,0x6c82d905b223059c,0xce7287b223059cd5,0x71922b0d924d37b,0x2109925f826a924f,0x18ac09c364989d6,0xc874301848fc5732,0x4abad57190abee05,0x50642a8ce409e649,0xd6c870321a03c64f,0x9bd81bc0c875b2dc,0xeb55c55c4261334,0x26aaaaaaae3e9a33,0x57115922eae2ae2a,0xe283241d509aaab4,0x5aaa98c817319aa9,0xb03158c8e6aa6aaa,0xa4e76a88c16487ab,0x8b2fb5716446a88c,0xc647f8ad515dcce6,0xcaacaac3203d86ab,0x2ab293058c7e0b64,0x16c82d9659655071]:=by decide +kernel
theorem a15:Q 120 [0xdb6989c,0x4dfe04db824d7e27,0x12df800c9d6a0283,0x81db13a6275a80a0,0x93a6251234b8d0f3,0x1289dadcb6b76b74,0xb56074b76d86182b,0x8d0ce29b24d38664,0x7a3c0ec30c477857,0x4c7bad02e046187,0xbf0ae09801ef4038,0x76f91b3a46cd2ee6,0x8672ec03a90cb3e8,0x6402196790cab886,0x4d1180550432688e,0x400926124cf93899,0x784931e4c3c2712f,0xf2424ea612092ee0,0x9c4b792158154158,0x12492498496d6a6,0x13141a3c98a124a2,0x4515164316514545,0x8b88ac53517ecb33,0x218a6b24fcd54d39,0x8a44f8a288c864b3,0x8ffea9a28ece33f8,0x77f29b29b898ce66,0xe32e2ce64ab9a2bd,0x64af419b8926e0b1,0x582cd3982cd39912,0xe69a734192be3fb8,0xacc6682d0633b876,0xfa98f505ea0b11b0,0xe160b11eaab0588f,0x55582f50582cd051,0x721b1586c8ac9a6f,0x64213259f04d5257,0xe031509e30270dd6,0x486e275b213577a1,0x56980c21de6b9925,0x5d6ab8c855f702a8,0x32154d727e798931,0xeb6426fb81541908,0xcde1d7cdec0de064,0x3bd96e075a28a68a,0x68cc672778a0ca29,0xa29a2a2ce64ab9b0,0x9b48ce914194534d,0x37114e668229ac88,0xf1527a9a2fb2826d,0x26826f26e2082c3a,0x734df4d05cb88b88,0xa6b84d62c228a2aa,0x29a6bc61198b8aa6,0xb11bac5c4dc45c45,0x8494f14d649faa13,0x361965347b73611d,0x7c6670e7c5345355]:=by decide +kernel
theorem a16:Q 128 [0x28618da161c,0x542858576a150af5,0x424daa190fa85871,0x42c38a850b0c0d42,0xa144350c09a86421,0x3287d428a0742925,0x38ac352a8d352864,0x86a4a4883636b882,0xea284c09c3643649,0x34c1354a6784ffc3,0x7324ab826ae32137,0x1d4ab4c055066bac,0x9ae2704e43a8cf52,0xad301931382721c0,0xc846cf103e609c87,0x321c053c21e0773,0x94bf0e30c303861,0x21c252bc213287fd,0x285c9f787126fc9a,0x7267f109e30e308c,0xc66438494f09920e,0x1355c24384263eb8,0x4e11dfc6c7101c0b,0xf09c213011e1a13c,0x61a13c604e1a1355,0xc09c09c41c09e560,0x4f2b2109943f09ef,0x86e649572b0dd0ab,0x4c055066bac9ae27,0x4d74301098326274,0xc0c8426527e0c3ff,0x9a60653a6075b018,0x49279f2a247990ab,0x223deab8855911e0,0x9ab88672b9554654,0x60ae09aabb0a8aee,0x782632a30c15de85,0x704c6546bf0fdf05,0x704c2b826091e841,0x854007e060984ca4,0x7283c9df09e24dbe,0x8c99711aa2309e2a,0x88c27884e773b418,0x4c947548ff54273b,0x542651fa0c26a8f9,0xea84d509946e35b8,0x7de05baa1354a2f0,0x27d06a944e1304a1,0xf924914285e12507,0xa90264d792ef092d,0xa9ea26150192409c,0x9027145da2615248,0x92835787cf37a929,0x8d0e4cd6a90ac0a,0x90ba93b204e4921b,0xd2613ec281c9ff2,0x7dc927bc9e7277e0,0x3027240984e1b026,0x42baac923dc9f62e,0xc26bb26156980c81,0x39ac09923e3925b9,0xe920c1ddc6a70f7c,0x69f0f5e13eabec0d,0x920ca427493aec93,0x9e0b27d5718bb346,0x6482a8309c734e60,0x4bfb26a724100df9]:=by decide +kernel
theorem a17:Q 136 [0xd4a2fd55,0x66e3a9a9305a4cd4,0x99b2a7cecd9dca9e,0x6caaf28fa4cd49ca,0x9e553c96f637dcaf,0x585a4c466e325bd8,0xf4622bea93d55693,0xb188e4b7d52725b9,0xb4b2d8651382c560,0xb39b22305b20b158,0x2c5728feee47a315,0xdce462b058ac17bb,0x91e8d870b91e8d86,0xb6182e4b705bed9,0xc4160b3982df6236,0x79119acd6333588f,0x111e233287d166bc,0x71c4d73319aad578,0x8cca9fa1dc44f39e,0x2cbc446a9a69a69a,0xa9aae269af129dd5,0xc44654b9a09a1355,0x9a73355555c4d35a,0xb4aa0ebaaaaaaab5,0x7d541d466383888e,0x6abe9a3354136915,0xfa6a2d50457c8a33,0x16114d198a6b1994,0xef28a6314d19fb08,0xcc672ccc5350668a,0x43175d4d15a7288c,0x52a1cdc75559b88a,0xd319c9be37f887e6,0x9b09a6309cee77ac,0x95e6aa6354d54d41,0x9aa98d535509ea73,0x34a7f544663b9aa2,0x33607894dea88cd8,0x1e25478dee21beaa,0xeaaeac3d55619a08,0xce48ac3441041ac9,0x752a1c6a6329fe03,0x153718689a834d83,0xf64a0580cd66a35,0x6718a8d55c65aa8c,0xc02a832956986c27,0xd67a018431a8dde,0x21781a81402051e8,0x14023984d87d34d6,0x3329dc5345355355,0x19e25379a0c3e9a6,0xb161198a8b85509a,0xb4c208a3387d17d8,0x466afb08cd507121,0xc3aeaa830b4c6df1,0x7c5541169541571]:=by decide +kernel
theorem a18:Q 144 [0x109acd,0x656b8b88a6b65bac,0x535aa6b11bac5c4d,0x35e2567c229acd35,0x8cc514d6a8a69af1,0x16114554266c329a,0x69a69a3b1c7c4971,0x4d14d5555526ab2a,0xab888d911fa63295,0xc56ab2ab38aa5638,0xad561a4d955aacaa,0xd52afc56aaad91c5,0xc16c88c16736416c,0xe2cb38b22335566e,0x269ccdc55119b8aa,0x233713426ab34e66,0xaaaaa6ab4abaeaaa,0xaaaaaea33979c487,0x35535534566aa2b3,0x4135ab89b89b6337,0x155f66e2a88cdc4d,0x99a6aaaaa6aaa83,0xaeaaaaaaaa83ad00,0xe23f9aa9aa9b48ac,0xd54566826b84d19c,0x233973e537341846,0x72e79a433467a9ba,0x9a3b19953f0d2683,0xc252790e1099a13,0x34f60c34ea0ebcea,0x9a090e670eaabd7,0x5846734788efaeb0,0xa4c866b358ccd623,0xc4478e2ebf466523,0xa2cd78e38e33319a,0xad5788ce4df1c3c4,0x6f39e233c4466aad,0x5c4d39ab8aa23544,0x6a88d5c4d09947e6,0x9cd55446aaaae2ae,0x2234184d55555550,0x9956f2f388ce6aa6,0xaa68acd5456a826b,0x9e213c4261328dd,0x7aaa93575542655,0xbca9e55784e76abe,0xe557b9aa23d7141c,0x95e1356e72abaa13,0xc559d88e887117e5,0x4f5426aca9e553ee,0xd06aeef5198cca9f]:=by decide +kernel
theorem a19:Q 152 [0x57134,0xd37134d54d54d35e,0x2577ab888e566826,0x84d5669ccd55554d,0x35ab4aa0ebaaaaaa,0xaaa0aa331d5c4d73,0x5535504da4566aa0,0x8af934135aa6e26a,0xacd34dc5535534d7,0x8959eae223959a09,0xa1334d55554d5695,0x41d75555555f5507,0x5198e9e2679aafa6,0xaa09b48acd54115f,0x2683e8bee3e8a6b1,0x4662e22a2c535ab8,0x8b89a6bc4aef1718,0x4d7e8a68be8a2aa2,0x9a6bc4586062a2c5,0x54266c32c269a69a,0x3b1d1c4c714d14d5,0x451de2bb14d668cc,0x5c45658a6b34462e,0x269af12b3c5c6114,0xd669ac6628a28ed5,0x14d35e22c228aa84,0xcd86534d34d34763,0x9f897e29a29aaaac,0xa6739e2231188f11,0x1e3257ceee77311e,0x2239de8c4b78588d,0x5623b1bece6237de,0x20bae1359ae18458,0x5585535e228ce116,0x135aa1357184519c,0x257b8a8b84d6ae21,0x3c55c61c487084c2,0x6ac31b1cdc4af155,0x15554d198b88acb1,0x4d6a88c5c4d35e25,0x77c26b359a29ac51,0x5514d35e22c30315,0x162aa1336196134d,0x34d1d8e5e2538a68,0xa6ab09a69ac66433,0x5266ea335dc30c23,0x384ae71995be4384,0x266ea690e1d75d71,0x85a643999ee67aaa,0xf555eb8c2d319c9b,0xe393893faeb0ea93]:=by decide +kernel
theorem a20:Q 160 [0x490a8508208,0x649814d35a050a29,0x66e8508208202a04,0xa288d0a1942814d,0xe502282a521a4340,0x55a05000140200a2,0x80451c80f6cae146,0x18618d566d70a8af,0x1c0e170a0918618d,0xae044b8502e542a,0x2be76db02c50093a,0x82c7c01a8540202a,0xa80450aaa28b2cac,0x8ac8ac8acb2f3467,0x6393bc50652c9e51,0x5914d14da4504f62,0xb27bd4b1fd411626,0x6ca6f223e6504d64,0xe623341c65059e54,0x68049248252a4924,0x924587a4e86d241b,0x405640c0d4902814,0xaa5162eb95cc9a9,0xc009249161e120da,0x2ba0049285250a4,0x9285249d0da49205,0x28140aa5160eb99,0xe8a29a69a2e328a0,0xb34e66e22826960e,0x68bab94534d36914,0x1d5a7a9ec505eba8,0x3a8ce5399a3334d3,0x99a088cd399a6832,0xf27305d328200492,0x41b0906d01590024,0x927524ea49028140,0xa0552b9457fc9a9c,0x51659591591d8a3b,0x6406a334594aff94,0x5947628ecd019a29,0xec067b698b330580,0xf53dcaa39476682c,0xde4666a8ce6c88d9]:=by decide +kernel
theorem a21:Q 168 [0x178e,0x922efd22edc24530,0x202ba1549249d45,0xd3a4ea4924ea8603,0x180c06530b6f017,0xfd8593922922924e,0x271389c4975f8525,0x5c03245c0326d429,0x22e74ba7c032700c,0x94292e92eba89596,0xb41041041041045a,0x452d9c057f7018b9,0xf834a8084e02a180,0x848ca6db63402010,0x5cb8208a416be3d0,0x58f9209940b86186,0x5c79328573b8625,0xc03265c0326d4c9,0x32a28a28a1495969,0x4104104f65c3820d,0x349ecb57013fdd50,0x669a69ac8acb7f64,0xe66a2ce65bbb269a,0x5b79a682d06c9cd0,0x65b394ca7aea0b2d,0x7d939ea5aba4f505,0x9ac9ccd1d9cc17c8,0x8d9519a0b2333415,0x1aaaa4d565565564,0x46fb943cc65a78ad,0x565565515d2a82c3,0x49b2ab2acdae2b05,0x555b259782d90582,0xf90582cb22311b20,0x88d9e4468542a443,0x4924b125a7c85066,0xb40a2d1d0a8862cb,0xe85cca16426d281,0x14144321a4434a22,0x1c85074a0524a130,0x145b4593a8a72819,0xadb60213dcda04a8,0x5028000ac0ba8,0xcc0288680b28004a,0x5d6900a005459f8,0x45aa54109502,0x55283702c0a6d28,0x194100d940268145]:=by decide +kernel
theorem a22:Q 176 [0x2490590984c26,0x17cf21b718e97bf0,0x92ddb32bc25590d3,0x6130d2628693098a,0x3a5d3c5112082082,0x820834d3cf203ff,0xa80000002a05028a,0x6b08000002ab5048,0x602a340a00028140,0xa28209b48209b49b,0xc8afd34b37821a21,0xa30c20930c31b21d,0x3434984c24d90e2e,0x7e6365a082082a97,0xae0834d2af2acdae,0x6000002a2b2f5c2,0xa0d15e21900ec000,0x2a150a834020001,0x9340542b9501a25c,0xbe18c61878d00a32,0x8158a010c8040639,0x15f304340b0d1861,0x210ac98618615c37,0x2b0dcac84d1d9309,0x21c25590e2e3e69b,0x1a082082a979e083,0x4d2af2a80eeaaa43,0x5455455456a979fa,0xe2a8243218b28aa8,0xad515d2a82290c54,0xdaba9cd521aad367,0xb2e1cc6c331ebc90,0xc1d457a822822be4,0x50704400002f1c01,0x8006e2ebd1c8a231,0x73e0dc5c78019029,0xa00a286432ae2082,0x820834d2c96fec8,0xcec965f68b28a28,0xa0314d15162977e2,0x8a03b4516594d599,0xb28a28a2a2c10410,0x41069a5965bb9cfd]:=by decide +kernel
theorem a23:Q 184 [0xa29a69a,0x2e328a0b34e668ce,0x172778a09a61b9a2,0x985f28a69a6d2283,0xa984faa4cc1f05ea,0x63045899a68ece66,0x822334d659a0cbc8,0x2e919c8000a80000,0xc8825a20018121b1,0x1c4c108619068640,0x14000820820832d3,0x2982f2f20b5d9201,0x81e09c5300406c0a,0x924924c8497cf242,0xf1c9496070381c0d,0x34ee7014f8b4f50a,0x15215248951428c0,0x742936c562a85469,0xa9432246a5224e97,0x7e92481041041041,0x69a79e427ea00c0,0xf49180e92094a93a,0x8bdf4927522ede28,0x434914c0080ae801,0xa50180c06530bff9,0xc812fec2d1c20894,0x94290a8201445b49,0x221a1901623500a0,0x2da49280c0617ef0,0x194ce77b0b3f8ac1,0x604e49a69058ae15,0xc172b15cac1642f9,0xf2b32b32b0984cd2,0x1c5d7cd360410410,0x41041a695795408f,0xd80000a050001582,0x46540bad00646dc0,0x5c6ec30018000615,0x68140a002082082,0xcb4ca5f7cbc82fd]:=by decide +kernel
theorem a24:Q 192 [0xc060b019,0xa037182c06a3059c,0xc068b51993f280cd,0x325cd01f2c160305,0xe2c06647ca83a1f2,0xc060b0182ce60332,0x1cf663f82c76a305,0xf3cb0598ee682ce6,0x6a8c0411a0534c6f,0x410c0d86aa3300ad,0x755a842086805043,0x808151a054a8161,0xa05d4d701341028a,0x3346a90d36026c50,0x156e34d42a352352,0x492d0272154d6814,0x13319cc5f46a650b,0x9542c855a502282b,0x5d52d5293590ab4a,0x524b480aa0a8518,0x6ea486180db14055,0xba1840350401a050,0x340ba8cc02b540,0x534000d02ab48050,0x4c03504c00002054,0x6a125360268554a0,0xd929b8804d040228,0x20004720d340a054,0xd029b8805,0x6a0d02b388141a0d,0x29bc85a814d0800,0x2a05248400a940a2,0x985e00145008a000,0x47205152496a91a8,0x5d4e69133582caaf,0x340a482691a8c57,0xd4c4f4a482a056ba,0xa44c80aa0a3dad4c,0x3f309d481bd60293,0x49352c361ecd65c0,0x4d051ec519c5015c,0x930c292410415428,0xc9302eed16814820,0x82a8c47180a81490,0x2e11802ad5aa0934,0x68275b602280011c,0x8341a013411a9a23,0x1490c0410151a054,0xa815100b8ceba300,0xa480a8d02a540b04,0x94028c3f0b502a49,0xa49a22020068d962,0x20b05c04d86a3602,0x682b997986a20b37,0x1809a0ae59e51965]:=by decide +kernel
theorem a25:Q 200 [0x2d165,0x145140629a2a2c53,0x3dc5140768a2cb29,0xab33651451454582,0x820820d34b2cc9f,0x39fa00512467ba46,0x7784004054054923,0x54494a924a551250,0x180c060329864b93,0xec30dd2098410420,0x4c209835081308d4,0xa490a00000500500,0x504104104104141f,0x2d5f5530bd0a8508,0x208208502a140a85,0x3428150a14a855,0x942a00000002d04,0x104104104116914c,0x8f37d41041537140,0x906c06a4919ce699,0xbe941210919ae4c8,0xa535216494d35c52,0x8a8b9258a5041041,0x4104132ff9693f5,0x26613a011412cd04,0x1040542202a2a548,0xcd709224a3123018,0xc333e0329865b92,0xfd860fa0a502a080,0xb0412ab40a94a80b,0x9414a2a2d4b806a,0x586a954b0a88c352,0x4cca95a082083a99,0x8e0834d2657990fa,0xfa04100ae1a00688,0x5926814d6592680,0x6481070d08324126,0x814934030cbf1287,0xcb744126832bc90,0x644d1941649a0be4,0x905a20b05a8c9341,0x673929aa344160b3,0x29e0249a6f301641]:=by decide +kernel
theorem a26:Q 208 [0x410410241,0xb0d029b03491a3e1,0x824205492264354,0xa69a2e8d343ccdf5,0x2136292a94104104,0x1069a79e527ea4cc,0x4f00449429208008,0xa80a82892852492,0x50180c0603299cef,0x6188e8202a084104,0x2a13710a1841322a,0x11b084a591285225,0x448ca92b52041041,0x41d5374d3cf3afa,0x8208210c10428209,0x4b29a2f0209424a8,0x8985246c450a8369,0x20820ea9ba69041,0xe79d7dd4d34d14d1,0x4d54d55ab89a09a1,0x34d8a68a4354d569,0x983aa6f51486ae3,0xaea334d9a0e6639a,0xa9ad3541341618aa,0x822f2ad2a8210a82,0x4524687a09249229,0x2080b82a8801c512,0x26228d80c0603019,0xcc9b7c97ec30ff00,0x841b0442126003d8,0xd6970556346449,0x48c816192511a010,0x8341d02291c833f,0xc7a04100ae1a1944,0x2c9340a6b2c9340,0x3240838681592093,0x40a49a01936f8943,0x8344126833fc906,0x24e1b0d351941649,0xa0b24170d24d059c,0xe4a6a8c906545905,0x88e0249a6f301641]:=by decide +kernel
theorem a27:Q 216 [0x20868360c3014d35,0x3f1a01921a0d830c,0x5c68066a15830c6,0x8a20a6e561b81541,0x869b4a269a4c3703,0x25d303adc09a8000,0x1a05028a6b08d,0x680800281524840,0x2a840a00a2800502,0x8208208209b49bca,0xbe9a637a08d02c26,0xb4108208542054a1,0x850a24410a8d42a9,0x72a8d42a0d9a3b4a,0x48b4a92b52041041,0x14d47041169179d7,0xd50a152152489514,0x28d3f42936c562a8,0x5469a9432246a524,0x4e99ee9248104104,0x1041069a79e427ea,0x48089234fd248261,0x23624a1492494291,0x9de9440202a02a02,0xa50180c06530d379,0xc93ec319d209a492,0x5a04e209a09a48d1,0xf4a409c5084d24b4,0x8a109a52422c4697,0x8b8c508681041041,0x4d279bbf9e55f55,0x317d040541082085,0x422e214308264542,0x84d09424a48d4a44,0x9195249020820820,0x820d34f3cebe8084,0x494292413080080a,0x80a9241291485285,0x252a4673a4940603,0x180ca6724fb0c57]:=by decide +kernel
theorem a28:Q 224 [0x10c309b09a7b94,0xea7d4dd46668ee18,0x4e9f84d21ca74bca,0x2fa8ce1d5c233848,0x67bd5973db9ee149,0xf2abd4670b4cd7fd,0x75199ece8f3dcc5e,0x7b69ca8b3dca7b96,0xa728b9d0facb317e,0xae62f98fcf673f9c,0xef29cdf317d4e62f,0x3dce0e733f2e6af3,0x97cf7333d9ef5395,0xf565cf6e63f9ef58,0x9cf6f3579ef5419a,0x69a33371058ace4f,0x5e26e20b199a8b3,0x4e4736066f2c1683,0x31e283a11c167341,0x9c7fa8cf538dc167,0x17a4f9d6260b19ea,0x71382f9669cc166b,0x39bc82ce66a8d867,0xf82ce176456c8ac,0xe0f381cdff6456cb,0x2c56e337dcdef379,0xcddf375cdcf059b8,0xe6df9b6e53058ccd,0xaf369cd9f365c166,0xc79b0e6bfcd5e0b1,0x99aee6b782cc7705,0x82cd67e582ce60b1,0xdb2a3518a2cb2b22,0xb23b1516c80d4668,0xb29abf28b28ec545,0x9a29a29ec53db4c5,0x99ea03d4f72a8d47,0xd336537939b2a351,0xa01248d574054090,0x249249289280c06,0x30194ca49e6017e,0x904d242a1528a235,0x5d5a90aa14ad9122,0x1a3542948920da14,0x9b61a8542ba1b0da,0x4920410410418656,0xf869e7902bfd414a,0x10a14a05c2041256,0x8160414aa1ca252a,0x861296b6d0410411,0x4d4f041169169d79]:=by decide +kernel
theorem a29:Q 232 [0x180cd019a030580c,0xfb7b4e6031de2fa7,0x280cd2d9a0301c98,0xf487ca832d80ed01,0xda732d9f5e4339bc,0x160bb71668ec178a,0x2c166ca33359768e,0xed3e9edb40768b68,0xed3e7c5b406d3b5,0x162a8ed1da0cf97b,0x516033e3cf8714f7,0xfb407263d21e290d,0x67680ed3b1e598bc,0x60341f3cb371cdb,0xf14514d14d16514f,0x7734534662eacd84,0xf6f34662ca2a0e67,0x32bc22ca29d2f533,0x46709ecf29a63c71,0x34e628ecdb734d19,0x9a7af90c76434590,0xc862c99e290ca753,0x3d5ca6439d5da753,0x98fc598fcf4f3d1c,0xa679f90d1629e6e2,0x90d064341cce6573,0xc3c8728b9d7f28bc,0xc5e831507423ccae,0x5314361b0dca1b94,0x363b9476d3e9d0d6,0x6797c3286c361b3c,0x9e50d8ec3678fb4c,0xf172dace13c3c36d,0x369eb4384667ba1f,0x2c37af233d4e7439,0x31d47297c2333dce,0xe6cf9eedb6d69ca,0x3b1651651d80ed3c,0x1c596dd58eceff94,0x76030d8b28ec0768,0xa4301a8ed69ebc9d,0xefc86da6d3d6d84f,0x60315a7af271b9b2,0xe2ea03d4dd4d0580,0xd4769ccd1da8fa60,0xb3752d96cdb40769,0xcc07ab51f4e5945f,0x5d686a35190f505e,0xb69cf51da8fa60be,0x5960bd6519eacbb6,0xdb64c7b4eef01da0,0x3b40769dce76f9da,0xe2db6eaed4580cec,0xf01da03b4ec714eb,0xf01f2d47cbb5a675,0xb9d5f6cce876d0d4,0x6a33d9cae0301a8c,0xe2fe7966c79b0e03]:=by decide +kernel
theorem a30:Q 240 [0x30182c06,0xc80c06e351b20359,0xa06eb30182c06c9c,0xc07ab94a7430182c,0x6c9cc068579eea6,0xb05b273058ec17c,0xb2d965965b2a3b75,0x769f4eb369da7778,0xd46a8ec56853aa8,0xbb64c7b509f01a8e,0xd425c06a355c6037,0x1a8c565aae301a05,0xe03b40768b5359da,0x3b4ee7965170180,0xc578a2c5670780d0,0x8f421d07f41dd46e,0x341bdc682fa04e7e,0xf9f9e7db9f3e7bb9,0xeae7979e0ea33b7c,0xed73a9ce8751a8ce,0x4fe6597381cdff51,0xdbab15172b4c5458,0xa8b51f4c06a31517,0x2da28a28a0355c66,0x88ce62a03e28a03b,0x4521cb29b69b280c,0x5371c45628a2cb2c,0xa3b14763b419e515,0x6603417cd1436d36,0x9cad314d019a286c,0x7a80e13dca3b15a,0x6d3415cd3980d468,0x27a08e68cc5999a1,0xb379199bcf286c76,0x1b1d86c3681f86c3,0x61b0da06e817a04f,0xa03e1b405d00f40,0x1c363b2d9ffe7fba,0x2cfef399fcf31f86,0xda6d30d86da65b3e,0x3cf8784f6f3cdc36,0x1b2d9d9f09d3e73f,0x992e1b391f9e59bb,0xe6af8a28ee501ca2,0xeae51d8a3b5980cf,0xdf34595a61b17563,0xb3efcd14f7f34662,0x86cf271651d86cfd,0x72d80e139dcd9476,0x6f3033716b3519a7,0x31663f375e514762,0x8ee5b45145140769,0xf9e28b2b4c51d80d,0x4628ecde4fc7e450,0xdb4c5d58ecfbf01d,0xa290e594766da6ca,0x3e58a6f3cb373c5]:=by decide +kernel
theorem a31:Q 248 [0x1aa0cd34d1,0x99b882c5693782f1,0x371059a6a4ce6c0d,0x7cb05a0cc78a0e9,0x1705a0f519ea92f8,0x2d25749f3ac4c17a,0x82c460b46fcd659c,0xfa60b459cde4166e,0xa8334d34d6456927,0xb273351673491d93,0x4d48fcd34168364e,0x68348dca653d7505,0xa45ec9cf5489d27a,0x82cd05f223654668,0x2682a30110884590,0x2b459003440ad948,0x7d134028a42e8846,0x502a2c8483d10834,0x4d0092c12cf61207,0x25b24b47fd108fb9,0x2c125c4d19519510,0x5a28f20be5165947,0xbd165939a2ca20b2,0x80c060b01b20365,0x460371b20371a8d1,0xe76406b3477d6603,0x598ec063b0580d1d,0x794a74301d0da603,0x473c1603471cf735,0x782d460b1d82d460,0xb05f28dfb2a346dd,0x951b273011088459,0x2b440ad946bd164,0xad1640ad9469d14,0x67d108b211974400,0xd1463c14d1340a4b,0x4b64968c3a2117f,0x25a2ee4b9abd1349,0x68b7a20b4510582d,0x16744d4654596546,0x8b28b2ca8d165939,0xb0d15f05a2aec8ad,0x915b22b453d14744,0xfd9398ac144dc144,0xbd127447d1176510,0xf05a20e87f82e943,0xdc143bd0e7650df0,0x5a1ae86782c1431e,0x260b329c160be416,0xb2a36546c82a314,0x7768ec51dda3b01a,0x8ed3e9c542fed45d,0xad3698b6a16e2da0,0x3b509f160768a1b4,0xfc51dda03b45218,0x6ed01db0cc5e0315,0x7c9ace1f165698a,0x3b947628ec06a314,0xeef34662a2e5b50b,0x794763b9451d80ed,0x425cd198b286c062,0x80ed164cf96536d3,0x6501ca6f303385e5]:=by decide +kernel
theorem a32:Q 256 [0x124924ca14,0xf6cb41b5292d14f7,0xe42814927ae93293,0xcf3da78e83693bf8,0xa428147b21a0da3d,0x9ed30f84b80ea0a8,0x9c32fd4e75e506d9,0x69a3dcacb8692d86,0xb11c04d0544cf71,0x39a92e864b43bd02,0x92150a10528154a3,0x276e0540a1454ebd,0xa105281510c202a,0x402d0a0537947b2,0x1a0da3d8d0151300,0x502ebc8d400c21ce,0x10d86c372b32b23,0xb9476d3e9b2534e9,0xd994361b0dcac8ec,0x369cfb4d3972dace,0x6072986c37ad0e11,0x99ed47430debc8cd,0x939b37b51f4cf6a3,0x9c1d965242a95249,0x1ed4a4b4538f87b4,0xa150a9270e9294f,0xd26ff14a502a542c,0xd496903c075051ed,0x23db32c3c25c0544,0xcf7138a73af33525,0xa3fe4b437d027b4d,0xdcf6d39536f3dca7,0xb967bf4d9d35fd65,0x4d5f572a2cf69a7a,0x68e99fca99ba65e9,0x93ceae7b659eda7a,0xa63e98ba39fa8233,0x3da61e7bd529fd41,0x3dce5e65b9ef5e52,0x5f461cf604904d41,0xa880592681756593,0xa80648216c260e48,0x24d02eacb26900c1,0x359a92c17a920c3d,0xa309364bab2c9d41,0x7c920b441649b69c,0xe4bab2d105c04904,0xd0602d951ed98785,0x186003d68c97fa5e,0xe9778d70385c284b,0x9c6003c96f8c96b8,0xa70212cf952c7c28,0x4afd965eb5207473,0xc256e957a54f8114,0x125e25d0c9694f92,0xc17a92c125c4c005,0x8e5257e4245e11f7,0x1a38e10d745fd0c,0xf00c9249218692d1,0x4a5c9d60249b2591,0x28f924ebf1287261,0x34c049360b35921d,0x4673524970f7ad41,0xe4c27549f249b052,0x5264b3dc3dea93f9,0x2d1778092692d277]:=by decide +kernel
theorem a33:Q 264 [0x2541,0x1532055281510a5,0x3c340288680b2a91,0xea502caa0fc12c37,0x5a40293d70994a4f,0xa0da4cfe080a89c5,0x2c94de54ac8ed4b2,0xb2e1a882e1a6d201,0x14186a2b34511f40,0x8140a80000140a02,0x92e0500a3d8141a0,0x5029bc847b02caa4,0x781510c002a05295,0x4aa51a0296610600,0xa6f20d003088b804,0x516501b22b23b147,0x63be9b203521cd16,0x50dca29a29a33141,0xd8ac8ec36a3f8ed,0x4772d80e75f935cd,0x94de60669cd9c5a8,0xfa628331fb2ca150,0xa904101510c651bc,0xa8147b428950a0d,0x42814da42519c4a8,0xaccb0e101502282,0x92935d26fe340544,0xc002a0f908309078,0x443c02431d90d45f,0x2190c5515c521d4d,0x44f511d064350fda,0x643458acb218ed06,0xa1b90c7683a6062a,0x85ea138aa0f90d06,0x4341d2439c1d3bf2,0x1a60e96fa50f317a,0xc541f3cb465c502,0x821a00688059268,0x14d659268064821a,0x1060505926806085,0xb899b920936282e4,0x832264c24d929268,0x2f12416882c936d3,0x9c94d65a20b80926,0x9b4c059040a05400,0xa2d0140f02804,0x1ec0a25028159658,0xb451d814d501c022,0x82127fe250054430,0x282c0a81492cd265,0xe325af01513000a8,0x3e420c20c068eb84,0x41c0687f80408208,0x6815109fb9268149,0x340b227df3510dd4,0x6610648029b48bc1,0x260789939209a644,0xc9361ec9849a63c4,0x9340a494d1940a83,0x4f9d1463e4a49b25]:=by decide +kernel
theorem a34:Q 272 [0x1a9a69a69ac9ac,0x9a8b39ab7ec9ccd0,0x4d56dcd35956bc16,0x6ab4e63a5060ebab,0x2acf82f5565cc60e,0xaac782ce6682c136,0x964e673359063ce6,0xc8273128144a0502,0xb2cb168aa2f8640a,0x535587008a0a145,0x157f000a2d15577,0x155f029b030084a,0x7789401510c002a0,0x5241b49bb8d01513,0xa83e420c00c22,0xbe01428144a0512b,0x2cb02ca9b78640a0,0xdd466011414157f5,0x2ca04a2502caab78,0xaab837519804200,0xd28ae008502929,0x54b34052cc0129bc,0x83400c22ae01b757,0x6a8bf2b4c54dbc55,0x18a3b01a8d5719a8,0xb19cb6aaee28aab7,0x8aa31406ab8cd458,0xa8b154e714501da2,0x90e594db4d940629,0xb8e22b170a0544f6,0x5128140ad965854,0x56e302b65567008a,0xe618557c02c2aae,0x1902b00365461515,0xb8c0ad906b273008,0xac10a6f80007944f,0x53814722534536,0x7192ff441462600e,0x457881581580dc60,0x562b453c02aa7aa8,0xea9faa6e0b15b2a9,0x78adc6caa4e2b055,0x17535d4a7525d952,0x1d46f511c16a07a7,0xef494c14f7d3b765,0x3a74e3d35f05a5ee,0x977a52e0cd5f1305,0x82c17ca4dfcb2927,0xb290fa8d1e765147,0x46bd13f641010528,0x165547d05281510a,0x8bc34028f67b4430,0xa502c10d00a08368,0xf7040544d3205155,0xf52b23b028aa83c,0x3402d4ff53de0268,0x20062c98f1494de6,0x1a8acd144bd02854,0x2a4a77a4920da539,0xe4e7537d4d790a05,0x299ea63a97e854a5,0xbb32c3a52bc545c0,0x5a16526d28129828,0xf67b48f6836942f5,0x19d427893ff90a7d,0xf4a05241b49a7a70,0xe9a3c4b9e0294782,0xa2714e5267e6247e,0x90ba3be8cfa24e81]:=by decide +kernel
theorem a35:Q 280 [0x14,0x59656456456456b0,0xf9a33b1c9de2832a,0xc2f28ac8a68a6d22,0x827b1593deab07ea,0x8b1336537939f26,0xb273519a09cd947b,0xd476dab3b406a80d,0xc6a8adc6a80d6070,0x1da03b4557dd676a,0xced579e5575d9641,0x41041069a596adf,0xa43e8f38012752c0,0xe92bfe120da02b20,0x202a49252abde92c,0xd2573dd49250180c,0x603298adba42e8e,0xfcf18189272bee80,0x183248160142bde3,0x19382749276930,0x4020104114856bc,0x241e3c690a10410c,0x10428150b4063b42,0xd1504b342ad680d2,0x4000030000410410,0x41041169155a741a,0x3ae82940a8210400,0x3955e7568a3b02a4,0x8426001a94545a95,0x288c5164082083aa,0xbbe0834d2903a39f,0xafa822022aeba0ae,0x7ba0048865152c02,0xa451456688451451,0x91104104125ab8e0,0x834d24b567c968ff,0x92fc648240b86185,0xa81205cee182a89d,0x68ae3275a031d93a,0x53494494590d9291,0xd990410411667f04,0x11691559747dd1c7]:=by decide +kernel
theorem a36:Q 288 [0x249ac344104125d,0x56d71ac0620e1a20,0x830928a60235356c,0xf9a85b1e6b2124b2,0x75d61ef565802804,0xbad200a010b5f80,0x7507534d34d34c66,0x98cd5add6af5a9cc,0x6733413569f34d31,0xad2e633679f31d28,0x3075d526b47a4ce6,0xabd7599decc66b4c,0xc609b4ad0f4ac7e6,0xccfe630567f59dcc,0x60def044000059bc,0x18006e595d1c8a2,0x32c8e0d45637000a,0x2820820820d34b29,0x27b20d7b2b0fda2c,0xa28a280c5345458a,0xb338a280ed145965,0x35666ca28a28a8b0,0x41041041a6965a48,0xe73f400b37a49667,0x4965f0914c0080ae,0x8552492752c9e93a,0x962f4a030180c065,0x3123f069fd8b0b92,0x2922924e271389c4,0xacaf85255c03245c,0x326d42922e7564f,0xc032700c94292e92,0xeba89596b4104104,0x1041045a4548dc19,0xff7019647834a808,0x4e02a180888d8020,0x10b1f8208a4245e3,0xd0b07a211940a884,0x422110b1ba328551,0x7562f743aea0880d,0x195101a2b34ca32a,0x2b345129a2854522,0x9194104104f6b138,0x20d349ed227065fd]:=by decide +kernel
theorem a37:Q 296 [0x5b0196f160359,0x88c07680d74f0196,0xc076ae8f680c86b9,0xbdab9396d7072dab,0xceb32dcab7b82082,0xadaeb53820d34a5,0xde76b8012752e8e9,0x6d01525cfc497e1,0x414241b4925cbc94,0xb3497174ea4b77a9,0x9d80c0603169f80c,0xa52e73b3e7a0124c,0x25737249b4902a18,0x68152495cbf13a13,0xad271396270381c0,0xe5a5c1075392dfde,0xc8a882082080065b,0x71c16db04544561b,0x6c04acf5b1400300,0xc0001041041065,0x9e7c1065a52d73b1,0xd052815042582001,0xcab93ab40a921098,0x7806a54a232537,0x2962b72b41041075,0x5b3c10755c7d2cfe,0x5ebeca28a28a2a2c,0xd14d15162ae2e28a,0x3b4516594d5b9cd,0x94062a2c515c628a,0xe304104104139ae1,0xe963f2ce7ee0a0d2,0x8cb83e0a123001e5,0xa5462210ca5d95a0,0x10085b1c1045212b,0xf0b7f8f50440456f,0x741d0b77845159a2,0xa5cb22ca4515b9d1,0x45131a2884723910,0x4104125adbe4b5a3,0xc1069a49694f92fd]:=by decide +kernel
theorem a38:Q 304 [0x4420115ffdd0b,0x3082fee1145668e4,0x11651c882082092d,0x7ef25af6e0834d24,0xb4c5c97ea2110884,0x42cd10885f9dd0e9,0x6c22eafbeb35f5dd,0x7504512dc291466b,0xa28aa53452263488,0x208209ed374d2082,0x7b4c3c207f5247b5,0x2a49244b457cf87b,0x40a5f1d4a92f7e92,0x514a5028f68f7352,0x5af6e8f691ecf709,0x6a267b89c53940c2,0x5a04f6092d7af409,0xed7a73dca7b94f72,0xcebebcfaf2fa8ce5,0x4f6bc7a6d787968,0x75dfd7775dbf5a5,0x76704f69b3d9eda6,0x9b3deab6f9ee269b,0x333cf7af27b07557,0x1cf60b4d75f5d5cf,0x6081912ad4000101,0x4956a082255b92ca,0xd58020100c045213,0x70bb00a16d1da14,0xa2a2d0a0501a2d0,0xa10a05410a10a10a,0x1250908000000014,0x1041041041045a45,0x3bbcdf645400cb78,0xc0adb04544b416e0,0xc00cb70062d8031,0x6c0189600e40e931,0x40030000c0001041,0x410655adc1065a5,0x2ff3b9d0528154a1,0xc110c0a92109843,0x3528a8b52e15a9,0x5288c94d92ab72c8,0xead041041d56af04,0x1a694bdcedfd41ff]:=by decide +kernel
theorem a39:Q 312 [0x24887566c4,0x3bbad75d59bae8c9,0x245d766e775d4566,0xea28222b75d75028,0x14be3aa502a949ab,0x846fe801275d61fd,0x3a1b742aebac3b87,0x5d9b9c209d0dbaea,0x2b345d45d493aee7,0x52dde8140a052f1e,0x8154a4d3c22ff5d7,0x5d7586f75d75d75d,0xadb0cec2fba1b9b9,0xf56ebac2bb09ec23,0xbaeb07e53753aeca,0xb375d7566ebac0fa,0x7580f75d4bfba752,0xb9e082082082bdfa,0x6e9a53874d1c227f,0x624ea218374e8ba3,0xaec2dbb1d0034e81,0x51d684eba5b45d75,0x82f0ebaea29140a0,0x52f0e8154aa5267e,0x10ffa0124b04e4a3,0x6921575159844204,0xbb692ebac0fbaebb,0x8944baeba8140a05,0x2efe8154a4dfc217,0xf504504b34050820,0x84405452cd04914c,0xba45230180c5dde,0x329899b92fd9480,0x1008acd015108844,0x225d4580f8100000,0x1800040a0502976f,0x40aa5265e8aed000,0x640a05651610,0x1000556a4904590,0x6a59800502b23b00,0x5028641041041069,0xa754c7c16bbd5807]:=by decide +kernel
theorem a40:Q 320 [0x25145145163668a,0x68ac578a1b1458d8,0xed145947629ab33,0x651451d8a2820d34,0x820d34a75e77f84f,0xfec104089a09340a,0x6a2e48196d926c62,0x9cd627c912222b29,0x932526232524d928,0xae3041041041a696,0x53a70416427742a1,0x54a854928a2629d4,0xa8368368574a6eda,0x8542a9506d06d0ae,0x94dd951d42a54a3b,0x2a3a492408208208,0x20830d326ba73e13,0x7fb28b28b28a68a6,0x8ac4fca1b0d8a539,0x51e116594d59ccae,0x6ca6cb2ca0820820,0x834d32c3a72e133f,0xa11b501510884422,0x22101400897430d,0xf0000008140a052f,0x4e8154a4ddd1f55a,0x8502a141a8508508,0x20821424a1210000,0x82082082082,0x6d32a6de6fae8089,0x8d01422b30884422,0x232a02a21108808,0xacc3380000180000,0x410410414579f041,0x469453674425f625,0xc226302a2c478442,0x2188721855161fd8,0x5f60dc497ec13a21,0x16519516515ffe55,0x79d15f9d14456534,0x515bdd1451455d70,0x410415f3d797041a,0x694e3d35f095c24f]:=by decide +kernel
theorem a41:Q 328 [0x2,0x428414210410a214,0x1422c6c2155a8216,0x40ad005003200141,0x4104104da4da653,0xdfcd5da4000000c8,0xc8410492420a10a,0x64000020820820,0xd3482e90f0585ff4,0xd2820a50a502ca8b,0x442498ff0854c7bc,0xac6fc62fe052c311,0x5f9e259c35435166,0x1a9662b8d14b3041,0x41041a690414f7c,0xf2fd42bf4ad4924a,0xd0deae2898ff56a4,0x8361b639e3b6a56a,0x41b0dc74b69241b0,0xdb1df1d59a854740,0x695a2ecd20410410,0x418690414f5cf270,0xabfd42a154a85492,0x8a263dd4a8368361,0xb63bd0ae94ddb50a,0x8552a0da0d86d8e7,0x42c2dbac5ba854a9,0x6e3abefa48ce749,0x20820820820c34a,0x79e78f854feca2ca,0x2ca29a29a2b1bf28,0x6c36c6b8ac67b18f,0x8b2ca3b3566beb9,0xb29a66fcb2ca0820,0x820834d29e39e2e1,0x4ffa0625db58bf41,0xd45661d5292eda83,0xaebb6e75d62dd175,0xd8ea7722704d0281,0x40a05528149df852,0xfea0a502a080b822,0x18ac57815240584c,0x10d52a96188c45b8,0xa5cad041041a6904,0x1a694edcf07d428f]:=by decide +kernel
theorem a42:Q 336 [0x3aeba,0xe8aebaebaebb5b65,0x9d95f74372a38edd,0x75957653e36ebaca,0x394e657753aeace5,0x75d7654ecaebaeba,0xc0fa5cbd3a95ef04,0x1041041041a69519,0xd4270cdfdd851868,0x4618664fdd870d08,0xb1b18576dc1d64dd,0xd7460050a80c0000,0x20820820cb4cb4ca,0xa0f865fec9000008,0x20d0566425110860,0xd8c9780190280283,0x4320820820834d20,0xb3edc16193d34a4a,0x502a08410325ead4,0x1b42a4a3a900c541,0xb0db24ea586a2b34,0xca9520dc458174ca,0x4920410418591f04,0x1869505cfaf0c5fd,0x12a140a850034289,0x50428410a10a10a8,0x5509880000540005,0x410410410411691,0x4fa735768542a150,0x410405428150a056,0x850a542a84c15900,0x605a05a08208,0x20820826d2a079f3,0xe6861e924824ad48,0x5499174e9220a929,0x524ea4928e882ba4,0xa40a05028140aa51,0xf1f1768202a08410,0x4a83628ec2643e16,0x41c3aec1590a5942,0x52a2a54a22c07a4b,0x3892598208208208,0x20d34a7fe7c3eabb]:=by decide +kernel
theorem a43:Q 344 [0x2db450d8b680,0xed2990d9af14362d,0xa03b665716d0dda5,0x39b9e1218a28a282,0x820b34e9ba69961,0xd4770ddfd12a140a,0x8506a15208508208,0x508542a84a400000,0x208208208208b,0x48aa2f9bea245448,0xa49389c4e2522452,0x49c49248c104ee19,0x28140a0502a94a2,0xbef712aa245249b4,0x9749c4e25122a245,0x249c4e27124e1820,0x9967c34270381c0e,0x410753944fc1b79,0x2a92292ccf92ccb9,0x389c4b31f292ae64,0x9173248b9977657f,0x327e4e3194f12c5f,0x92db609f12b9bedb,0x2bee082082082083,0x4d2a37a88e1b386b,0xe0625db598f25db5,0xd083aeacf3aeca8e,0xebaebaeba496dd25,0x624268140a050281,0x54a50fc347f52000,0x640a051516104,0x10d68155a9243015,0x330e00140a00a050,0xc8208208209b49aa,0x1b82fd3597f24949,0xd759774e86dd2557,0x5d65bc975d951c94,0x4ba836eba9245d59,0xbae8753aea050281,0x40a0552942f0cffd]:=by decide +kernel
theorem a44:Q 352 [0x4900000190,0x28159458410420ac,0x8155ac8ed2484141,0xa83600140a001432,0x820820834d20b3f,0xfc17e305b3ee9249,0x24cf7a4eb3ce9267,0x7d3b941400e87520,0x5028140a05528ff7,0x9ea42a4110c0a850,0x842910c5671c664f,0xc21531fe80a99d78,0xc1b8568028298643,0x20062b8c00182082,0x8209b49b4a94e7e,0xf9a1dfa42a950a90,0x6d20dc5133aead0d,0x8ed06d0b2a48362e,0xae3ac9ba42a0d86d,0x8ef52ba5376d4ca9,0x506c36a3ac17a42a,0x41b481041061673c,0x1061a549f3f5c3af,0xf50a8542a080a821,0x2a141a850a544315,0x9c784c400a000030,0x13005a0820820820,0x826d2a4b9f9e6873,0xf0c31b161161b610,0x9c2ce3c31b845863,0x6286f57696e18406,0x314514504104104,0x1a69523cfbf0e3fd,0x9241040538294d16,0x2098c653124664bf,0x6c66fca6cd78843,0x141a0515c6082,0x820834d2ca90ecd,0x2c870e92950a8541,0xb4a2899bf56a0da1,0x506d28ecdce920da,0x95d29bab346a9506,0xd5ae94dd9b9d4285,0x492041041859b704,0x186994fd47f0dffd]:=by decide +kernel
theorem a45:Q 360 [0x524933c320040540,0x59256e2525ada492,0x40820820820824d3,0x273a06e4fa4b53e9,0x6d215242a493a92,0x15215242a4944a24,0xd2fa29e0800cb386,0x19dd76030180c060,0x329537d02f820ba6,0xa5d0a90a924d47a4,0xd43b4eed2ba15a2f,0x29b42eac650aa595,0x29632eecafc52a51,0x87f617e25d1e259b,0xd2c0e08208208208,0x34d2a6ba04e20788,0xe836836906d24a2,0x89a8775a27759ff5,0xa677d06c36906e3,0xacaba4c87a51d615,0xd275d683d2481041,0x4104106169fd4cf,0x405c3e7f5285241b,0x41b42a16289a7750,0xa41b41b86368541b,0xd8ee3aca7a50a0d,0xa0da9506e3ac27a4,0x8cef41b74a6eb285,0x42a40820820830d3,0xb4dea63a01e1eff,0xa1b0dc6c361b0d86,0xcb6d33c99ed2fb4a,0xe1b8d86c361b635c,0xb6cb7c6e1645d907,0xd86cb6c3bb08f0a,0xe7ed13b49ee385a4,0x7597d5ff04104104,0x168fda3752fd0070,0xf5fd75d7627436d1,0x7baeb44eebaeca8e,0x9d75d75d7594789d,0xdbaebac1fc4e86d,0x288368140a0502a9,0x4a5ba687c3cff52d,0x9d685dd75a0f4d03,0xa75d67ff3aeca8e3,0x3aebaebaea050281,0x40a055294af0f1fd]:=by decide +kernel
theorem a46:Q 368 [0x4a2,0x8a28a29a29a2b58e,0x286c7628ec501da2,0x8b2ca6accd945145,0x141041041069a551,0xf419c447f50a1002,0x81456b1c0014b288,0x40c025110ad02a96,0x56b7c1b9ad706ab6,0x56afc00006082082,0x820826d2a8ba0be,0x6887f08b08b28a68,0xa68ad6fc31b1650d,0x8eed2dc22cb09b09,0xab3361965041041a,0x69041543d05710bf,0xd241328170c30c1a,0xd726d26dceacd678,0x632a4a08ca8acf3,0x2496e51da1499512,0x5101a28959604104,0x115acf0411691550,0x7109fd414a0595ac,0x7410824a0072b57e,0xad02a52a144260a0,0x68552a154b9952a,0x51182a2dc555b955,0x6820820ead5b820d,0x34a9fe827ea20fdb,0x696c06d57aaaaaa8,0xaa80c06adae35476,0xa8a13b4b6adaa96c,0x768a630410416a9,0xfd041a6953dd0474,0x286c7680b2a08508,0x508542ca82142085,0x8541b86369d7520,0x61bc0000041041,0x4104136953bd03f,0x37d483690a921524,0xa2490a90a9289269,0x9d3b82003a1d40a0,0x5028140aa529cf3d]:=by decide +kernel
theorem a47:Q 376 [0x1a9a69,0xa69ac9ac9a8b39b2,0x7385896e6b53e69a,0xcc9ae0b34c749a0e,0xbab329f82f53183a,0xccc16682c136964d,0x6413596c8273428a,0x3b428150a0542815,0xa140a6a150b6a085,0x82142150aa13100,0x3000b4104104,0x104104da555f427c,0xd131d0a28ed0a254,0x28150a0d42814d42,0xa428165410a10a12,0x509080000018005a,0x820820820826d2a,0xaba12e6897e8521a,0x496485490b09667e,0x2150a9b1742a1614,0xc95632854a312f11,0x6e2cad0410410410,0x41a69553d08f4189,0x5e25428150a05685,0x4290c21420850854,0x2a84c4000000c002,0xd041041041041369,0x551d087344a7400b,0x2a088490a9b0f95b,0x742332f02511623,0xe259ca2352a96581,0xc35131c352ce5c5c,0x48a5982082082082,0xd34aa7e83fea24f,0xa1486d7fa140a2a2,0xd0a0515a2d0a90a0,0x59421421424a1210,0x3000b410410,0x4104104da553741d,0xcd125f0440005158,0x6a3c01814f35ee02,0x39135144d45aef19,0x74f000158ae30c81,0x58ae3041041041a6,0x96552f65ae76448f]:=by decide +kernel
theorem a48:Q 384 [0x49249218692d,0x16e9c9d60249b259,0x1b9f924ebf0d2613,0x4c049360b35921d4,0x673524970f7acce6,0xb2184984eba926c1,0x4949cd4907524dd4,0x6705d6664b61c049,0x3496dcb8a2cb2b22,0xb23b1516c8adb8f3,0x4662832b70f28ac8,0xec54f9cd14da4504,0xf62b2d33da4ffab6,0xffa827b899b29bc9,0xcf934e6ca8d947bd,0x9040442211643288,0x15b2dbba2c855164,0xad96dbd16d9d108,0xb20568801a22b0aa,0x2681496096c861a2,0x1b5f25b0c969344d,0x25b6ae8b2882d944,0x168a2c82d1351951,0x65951a2ca2cb289a,0xc8cd165951a2cb38,0xaaa82d5655655655,0xc446da7b38aa088c,0x16d1db3f6cdd5655,0x655d9b34aa0b65e9,0x36556526d93b20a4,0xe26ca3de0b64460b,0x6790582c88d911b2,0xb2088d0a28ed014,0x5410a10a10a85950,0x410a10a10a855094,0x8000000004104104,0x104136955fd0b737,0xd428a3b410a05405,0x1a08542da821420,0x8508542a84a40000,0x208208208208,0xb48aabb9bea1451d,0xa08502a029a82152,0x140b2a0850850928,0x4840000000020820,0x8208209b4caab79b,0xea0a502a14210400,0x3954a0549084c085,0x52c354b0d52a5118,0x2a8b2041041d5b1f,0x41a6994fd0afd7d]:=by decide +kernel
theorem a49:Q 392 [0x140a80,0x145a038ee0500,0x83d8144a0502b2cb,0x168a3b029a8b008a,0x84e3789401510c0,0xa0b02a0524b34e03,0x8cde7c0516c0a051,0x40028a1060060114,0x2a03d98040820868,0x1510e33926814934,0xb238bf3510dd466,0x10648029a8b824c0,0xe1064826984324d8,0x7b86c34d261269a4,0x9a0524a70d24d349,0x34d19815068b4457,0x524d92a49249942,0x9ed96836a525a2e2,0xbc850292713d2653,0x88e7b70fd06d4b14,0x85028f64341b47b8,0x4b80ea0a89a3da0d,0x86e4dbea0b0a0db2,0xd347b95970d25b0c,0x1623809a0a899ee2,0x73547b80c24b6cbd,0x292150a10528154,0xa3386e0540a14570,0xbd0a10528154a101,0x502056596ad15a60,0x1685029bca3d90d0,0x6d1ec680ad40a051,0x40140ba8d400c022,0x849804361b0dcacc,0xac8ee51db253709d,0x994361b0dcac8ec3,0x6e0f96d6730394c3,0x61bd68708ccf6a36,0x5a61b1db4e861bd7,0x919b2736546c8ccf,0x6a39c1d964864321,0xb4e5458b28b2b0cc,0x6e0beb290f572a2c,0x5703c59506e03a0c,0x862b2c86d3d5bff2,0x1ccf504667b3dead,0xd7ea09ed067bd791,0x9b0c5024826a0d44,0x2c9340bab2c9540,0x32410b60564824d0,0x2eacb25500c1351a,0x92c17a920c21cd66,0xbaa309364bab2c96,0x65241701649b69ce,0x4bab2c9065459809,0x209a0c15911ed987,0x85186003d68cdfbb,0x7dedf38570385c28,0x6f7c6003cdeb8cde,0x78570226df966dfc,0x286f1d965eb45998,0x49b77eddbe045049,0x789743cdd792c17a,0x92c125ea1b7f0030,0x1800b0a8a0b5f003,0x8a126dafb64e01]:=by decide +kernel
theorem a50:Q 400 [0x755dd,0x4f751dd3f058ad97,0x4dd971b2231582e9,0x3b9dee5fb95ecb94,0xe2b725c16e3bb8cf,0x494c1715dc3765c2,0x761b82e0b6fbdbe7,0x6e9c19abe26cb71e,0xb51a8c160b05f2c,0xb64b7f6546c82cb6,0x446dbbb69ec82020,0xa502cae97a0a502a,0x21d27868051ecf68,0x8614a05821a01410,0x6c0b040516d32051,0x5d1f52b23b028b33,0x86805ba2ee87c04d,0x400c555a954b2c5,0x25361aa5809a8b68,0xe8142a152741d249,0x6d39ff273b9eee7,0x7c85029ce7737dcd,0x742a733d9961d398,0xe2a2e02d0b293694,0x94c147b3da47b41,0xb4e43c4e37c85c5f,0xa502920da703e37b,0xf016e7c145b4dc3a,0xd86e29cc30b6f45,0x7fc0616d9db3f408,0x12a080a9902a940a,0x8872fe0a01443405,0x9476a502c12c175a,0x4029c4f0994e5ba0,0xd816080ab54aa596,0x2960a6a9591da965,0x65c35105c14da402,0x2830d52c04d45b37,0x408140a80000140a,0x395e0500a3d8140,0xacb2c0a28ec1a050,0x29bc847b02ca3b02,0xa21800540a52a954,0xa340516c0a051420,0xc014d06814022854,0x228b280d91591d8,0xa3b6406e539a2ca1,0xb94534534662821b,0x1591d86dc9f2d80e,0x75f935d91dca3b1d,0x9b29bcc0cd39b2a3,0x346628331fb2c8a3,0xb1517290c5145145,0x6ab92e68b2b4c545,0x8acb14762b723c51,0xd9b49cc5721c5218,0xac8683a4872ca2b6,0xf5cd945629b8e22b,0x14082086865100b2,0x4d029acb24d00c90,0x4340ac0a0b24d00c,0x10b61064824d8e3f,0x920c21c361a69309,0x364a49b2920b8692,0x6da73929acb24195,0x1660249a6d301641]:=by decide +kernel
theorem a51:Q 408 [0x1242a952491ed4a,0x4b45dc784340a150,0xa93b7e9294fd4b14,0xa502a542a3db2cb4,0x7b16673525bb2f01,0xd4147b48f6ccb0e8,0xf7097015a9ee268f,0x68f67b8a73acd51e,0xe03a92d26810061b,0x76dc6006180c14a,0x2670142670765c2,0x2ed7e0092f12c961,0x24b0001a8000200,0x763c075dc0088442,0x2c815a2c865102b6,0x5da744d00a2ecfa2,0x11940a8b20568841,0xa26804960967b0ec,0xb92d90c3443b1e4b,0x496934654654594,0x416ca20b451e6545,0x965968b2ca8d1659,0x11a2cb2734594416,0x5165105904044221,0x164328b215440ad9,0x761d16402c828baf,0xe8845902b4590aa2,0x68ca0125825b21,0x864b649693443aee,0x8824b89a20b65105,0xa28ca8828b2ca8d1,0x6510590510590516,0x5911a2ca20b20894,0xa25028159658b45,0x458640a05371008a,0xa14501d6f000a2d,0x1d67029b8804274,0x1c4a00a886001502,0x920da218d0145b02,0x8145000a28418140,0x228540285028940a,0x2565960515161902,0x837519804505075b,0xd4b28128940a03ab,0xe0dd466010800030,0x2801540a4a552cd0,0x1468944b28015141,0xa25008a1500dbab1,0x5172b4c5458aa314,0x76ca8c51d9a8b19c,0xb68a28a2b2ab8cdc,0x4515cff14566d148,0x72ca6da6cac8a6e3,0x8b22e140a89ec0a2,0x502815b2cb0a8a3b,0xab223008a0e6187,0x59c02c3abe1902b0,0x365461565c6056c,0x8359c4022b0439ee,0x185400ae051c8,0x94f18c66fdd10513,0x40ac00c060054502,0xb003008a1515e201]:=by decide +kernel
theorem a52:Q 416 [0x304400,0x5600ac2a056150f,0x138000018540b826,0x8e473c2e894f18d1,0x9513400cb2190c82,0x820820d34b2f03b,0x3cb2ed3bc4ef0fba,0x190c808930975240,0x820834bbffcbb3fe,0x3c10806785f00184,0x241833b065695132,0x2596401008783c10,0x452390ecb8f40c10,0x3053015e06e0693,0x81b04449506db004,0x2267f04114877dc,0x721d8f01108844d0,0x6a2a835102b65e07,0x45900a2effa21134,0xad1642a8801a328,0x496096c86192d92,0x5a4d10efba2092dd,0xef44d35105a28828,0xd28b2c9cd1351059,0x51659e51659c513,0x5165911a20b2012c,0x221164328b20568b,0x20145de74422c815,0xa2c8775d108d2012,0x5825b21864b6496e,0xe3a21db725824b89,0xa20b651451e417ca,0x2ca2ca20b20a2ca2,0xcb2ed3a2cb2ec3a2,0x809249de740a4ee,0xf849940549940581,0x494140a492493b9e,0x94a414924edfa80b,0xa9290c4a031d9f75,0xfc142a15208202a2,0x18ceeb815028f685,0x12a140acb2d10c54,0x58350a0536909dcf,0x12a02b32c3a21840,0x5408a0a4a4d74431,0xa028b605028a0015,0x61060500a0c2a01]:=by decide +kernel
theorem a53:Q 424 [0x1a07b1c,0x136e02a18604e900,0x540000181c0e073c,0xae083a9cdebef408,0x10255000810140c3,0x4480000140000008,0x403a79f008a4721,0xbcfc321067aff042,0xc006b4a16351332,0xc92c6ecb23402010,0xf4382087adc7226d,0xf1ee000003028141,0xa00158740028542b,0x8047232eb5144d47,0x18145005671015,0x28140158a082082,0x832bd5f2f32cdbe,0xbf70420cf53e084,0x1800f058d44c0b24,0x36c6e591a0100879,0xfc104521e9f0de38,0xf5024025e9740900,0x925664a972d9944e,0xb4998d246589c0e0,0x7739e4f041d4e6eb,0xf7a008260f478c00,0xc361822f43808bcf,0xf06a1161c0acd890,0x8960160000520000,0x81c8005001012600,0x202211089a0d4550,0x6a21e7779bde6745,0x900a2f2fa211343c,0xae8aa15444f3e8ca,0x125825ea1e4f25a,0xa4b4992d9d412d87,0x4344d35146868828,0xd2f23d28972e89a8,0x8263051e5e3fe516,0x1a333f9a8b441541,0x45e3761bc5e88343]:=by decide +kernel
theorem a54:Q 432 [0x20868161a09,0x489085647c5c904,0x82422cc349355c61,0xa4ab253476898e12,0x694e132545eff449,0x8492082082937bbc,0x1069a79e5262afc9,0x216e42613098f8bc,0x84b66b8e96df0f7c,0x1e125bb6290d2dc2,0x616c98a16dd8496e,0x28ebdeeea8890410,0x4104121a6e9a79e4,0x54ff5108ca054422,0x110887bfddb42a8b,0xaf7bba1d75045946,0x54ca32a2b3451019,0x4d2291488208209e,0xdee7041a693da4fe,0x2a3fa432190e5165,0x1656198deefd7194,0x12190d362ca2ca83,0x21eb490c13da6c86,0x2b4d3643d5264389,0xa6cf6f739ed867bd,0x793d83a9ef504505,0xa6c3118a0804aa00,0x102029201230c06b,0x60018c6a02931200,0x5000030381c0e,0x79dc10753b9cdfbe,0x1b0c30424c3015ec,0x56b4b82ab1a8993,0x4b6d8b9fcadd8dc,0x8d008043cde08229,0x1c86fbc0a7e4824c,0x61164619edf003c6,0x814919ed7c35a1ec,0x7d0930e7afc9cf53,0x925bc6930bc2e3b4,0x4945664bd2e89a8c,0xbadb4104105e8f79,0x9c1069a79e5db76f,0x9ded7443d9f25f89,0x2fc076675d44a901,0x41797c1a796f7fd]:=by decide +kernel
theorem a55:Q 440 [0x10a854854928a,0x27cfd4a836836857,0x4a6eaa8542a95242,0xbaeca8e94a947654,0x7492481041041041,0x61a64d7707c58ff,0x490498c0a88c3024,0x8615cf9be189c332,0x4cb9926545144d47,0x12f4bedb18c10410,0x79e41069a586e0bb,0xc5870024f9ba743,0x6e8553a1b0ebb2a3,0x8413a1b751451751,0x7524ec75028140ae,0x502a94e078aefe80,0x1004acd015118608,0x946040000040a050,0x2b940aa5380f9768,0x320502b28b,0x8008002ab524866,0x41a96600140a6802,0x814320820820834d,0x3ab7fe0b5deaf97e,0x8a209183e4f25f8,0x260c88651c6308e7,0x85d145129a28a253,0x4514514494493410,0x410496f8f820d34f,0x3c92ddc7258ade1d,0x7498f93bae80dd76,0xd75929baeb25388a,0x28bae931d2da2eba,0xeba9d44a05028149,0xb54ae53b7e2b3fa9,0x24923da950aa525a,0x2f8fc6502926d254,0x3a950a887149502,0x8f691ecf69b47b47,0xb3da6d10e12d44cf,0x68f67b8a4a819aa3,0xdc07505027b066a4,0xb61a04f6092c1681]:=by decide +kernel
theorem a56:Q 448 [0x2,0x1022e865d26d75d7,0x6008a28a289489a9,0x19112de492511a81,0x40a0502a95ca71bc,0x96bb45108b288443,0xefe1f7745f674212,0x8929188a26345246,0x226a219889a88642,0x20568ac8a5982082,0x820d34820f3c92d,0xc57258baf93a2a4f,0xbfe75d0da44eceba,0x9426d75d7dbe24ea,0x36a883a00782a924,0xa0502a940ae5389,0xe2e3fa0221289f77,0x45d75d7dbc3ac94d,0xd0abac94e6b4045d,0x75d0d84e86dd4567,0x1db63a5b48ba9d91,0xd2da49249028140a,0x552b94e238b7fea,0x21108846502a2681,0x510fb3a2ebafaf87,0x5f5700375f4f74b6,0x8228acd195159a26,0xa26acf1691465951,0xa1e8a951954a8ca0,0x820820834d3cf27b,0x70fc5b7f70186183,0xe8e021260cad28c8,0x92919095b65b2b40,0x201148208a4721c3,0x702d7e000168140a,0xd0280fa38740b40,0xa2d0aeb404566119,0x75a89a89a3014500,0x5028140a05041969,0x4196997995c2f16,0x7fd410414a054650,0x920854f9fb2db812,0x889a5389670d42cb,0x14351359c61a8a62,0xb8d1453041041041,0xa6904165c2764597]:=by decide +kernel
theorem a57:Q 456 [0x6c93afdb,0xa7436ee553a1bceb,0xb2a3e19d40375d49,0x22eba1d75d40a050,0x28140aa5390e31bf,0xa06c4e8880306490,0xa80fd78c0a64e0ab,0x6c92613b6db60980,0x40201041148e43ba,0xe062f0eba4c7ebdd,0x74a6ebb6bac94dd7,0x5929c45145d75175,0xd263a5b75d4ea250,0x28140a0552b94ee7,0x8c4fec560b02724d,0x3486c573305c1357,0x18ae560b23f4f959,0x826acd0984cd21cf,0xcbed360410410410,0x41a695795461f924,0x1642613098fd3c84,0xb63b8e96df9f8496,0xed995e290b66c764,0x2496e28693098a3a,0xfc7baa2241041041,0x41069a79e460ff4,0x9149149271389c4e,0x25f97765255cc922,0xa149173afc7e0193,0xad01a25d25d7512b,0x2c0820820820822d,0x22a7ce303fb82102,0x39d0848024437923,0x2a3ad889b31a3648,0xc889a1249240a053,0xf0e8154ae538fe4b,0xf40010400000ad01,0x4055015108990000,0x168040201,0x41148e438ee05ff]:=by decide +kernel
theorem a58:Q 464 [0x1d75d89d85,0xfef75d65d765474e,0xbaebaec4ec2ebb13,0xb0ba9450a0502814,0xaa5729fe71a1fd0,0x80082270146182a1,0xf7f0fefad09c0000,0xa603202a03200640,0x2a0820820828d2,0x8d28f28b97e88cfe,0x30c9289fdfce80dd,0x8ba0069d91d2d87,0x5d7dbf3ac94ddd6b,0xac94e634675d4e80,0x1c8e96c249249028,0x14feba0552b94e5b,0x8cdfe80004122006,0x5014047015132000,0x168040201,0x41148e4395e0667,0x492080a850820860,0x994c2480a9fcf664,0xbf0ad053028a0029,0x8559c41a05000608,0x20820826d26d2cb9,0x4e68cae92950a925,0x144fe7ab506d0a92,0x8ecdce920da95d29,0xba6346a952b5d766,0xe7492481041061aa,0x9c1061a653f727c6,0x4ff72b8524918618,0x4b950ce143385cfd,0xbe271a482400007b,0x1c00150410410410,0x41a6915b92e2b191,0xd2000000640a0515,0x1610410d68155a92,0x430153f8e00140a0,0xa050c8208208209,0xb49ae4782fd35fbf]:=by decide +kernel
theorem a59:Q 472 [0x90,0x6d21524928924924,0x1b4ee0800e875028,0x140a0502a94e7fcf,0x5d01d44a00251407,0xe53c539240410410,0x69e5cf71b5db6040,0xce89502fc09f01b8,0x803d929bffe157fb,0xd929c0a808a28a7e,0xde47ebdfa7453e6f,0x23e4ef8bbdae9178,0xe89789d16c104104,0x1041069a79e5de77,0x3bc6cf1b1dd75d4a,0x5f75d801d3a1b76,0x3a034ebaeba9474b,0x6ea51d2dba93ae96,0xd248140a0502a057,0x5ca739c6aff4975d,0x128a04f25d749b4,0x3aeacd3b1d75f9f2,0x5d751753b1d75f0f,0x4e86d3aeb2537432,0xeb25374320249205,0x28154a811d729cd,0xf1a9fd75db5d75d7,0x5d0dba1b75dc1c07,0xf01bbb6baebafafb,0xa1b7436eba5bb53b,0x6baeba1b7436eba5,0xbb5f074f67bad13b,0xa1b15d7602f67150,0x13a2eddd0da21bc3,0xe08208208300fc02,0xfcf2eefb9ae34ffa,0xebaea5007baec00e,0xeb31d2da75d75d4a,0x3a5b7528e96dd49d,0x25d85248140a0502,0xa952b7a733c697f5,0x2d9d7ffdd75a0f4f,0xfba4e86f3aeca8f8,0x60ebaebaea050281,0x40a05529cc71a3fd]:=by decide +kernel
theorem a60:Q 480 [0x30440000a2b10,0x338005d05b8c0239,0x197415e89a88cf6f,0x8158145000ac2ace,0x21902802b1710410,0x41041a6967965d37,0x64717c00000a0506,0x8140823c3ab31680,0x2eb42bad011c8cba,0xd44d44b630145000,0xa050281410410410,0x65a65e6574bc707f,0x400208f000451246,0x116930da0a7005d8,0xc601b3413e36821c,0x68208208208,0x20a34a3ca2e93a23,0x7f9209186940b861,0x539368ceacf5a49,0x6f2a4a0893ad2619,0x5128ca496d135144,0xa974ab0208208b48,0x208bc8ae8f8ddfec,0x10d02c18618413f2,0x196c85b2de018cac,0x421b0dcc932eb55c,0x61a8586a30901c53,0x5b94581041045825,0xc1045a45e46e7f70,0xd047a1061a087c11,0x89900186c195a5c,0x1558d44c80948019,0x5095195c8d008044,0xfe082291c8745c0,0xdbf81220770000a8,0x540a050061583405,0x704c0ba1048c15c1,0x30a9308c00782605,0xc430aaa082083037,0xfa0834d3cf20b743,0xc3a0308808202808,0x8082028749b5d75d,0x80000b6000020502,0x8140aa5729d0747d]:=by decide +kernel
theorem a61:Q 488 [0x30001a,0xd0a801515c1ce19,0xaec00342a15002a,0x50a80150a80a864,0xd19501a306fe3517,0x8ff0c6302a306b81,0x58340340ad5c4720,0x3000600082028182,0x80a0044c8000000,0x40201408a4721,0xd6f1e80c80000054,0x5015405000c0208,0xa02264000000000,0xb40201008208a472,0x1d6703a380c8c000,0x2540500d40500008,0x808202ad20000000,0x5a010080410452,0x390eaf81cfc6cb20,0x1132609810678080,0xa4856056054044c8,0x4a596cad00804020,0x82291c8755c0e6e8,0x800015a02802b405,0x18041014044c8000,0x16804020104,0x1148e43a9e072f08,0xa20901b68c18e848,0x91911351cca28e31,0xa4654718e226cc68,0x4718d245128a3410,0x41041041069a79e4,0x96ea392c7271a0bf,0xac002b4050056,0x80a02202080ab480,0x168040201,0x41148e43a7e071f]:=by decide +kernel
theorem a62:Q 496 [0x18000d0150680a8,0xae1370c8076001a0,0x2a15015028040015,0xa8543268c9315a2,0xf3fe0c3c68c6300a,0x3480680550472056,0xd1c8af90080e114,0xd669ac6628a28ed5,0x14dc451d9a3314d6,0x28cc5358a8b14d66,0xe229acdc71758a6b,0x16114554266c329a,0x69a68ec76f3bad6e,0x29a29aaaa6eb89a6,0x9a2b355c4d04d099,0xa6aaaab89a6b5695,0x41d75555571c5519,0xea33c5e6f5abcd55,0x5668cd504da4565e,0xb9a8b54115f2a838,0x9acd6339a1cd7333,0x5c25e6bc5d66b19c,0x24e8b35e3087e26b,0x998cd5707f8ce4df,0x937de675a9cd4fc6,0xefc60e786c36436,0x4934d2109c24f827,0x1908fc37422e4ab,0xad57186e855a6021,0x3066bac9ae274875,0x19e860213064d713,0xad5648426f2fad3f,0x34870329d303adc0,0xda0d06ec00000013,0x5610f0a8049d42a2,0x107068158340aad2,0x1541048c15158c1,0x302e076db2a2e24d,0x543cae0041804520,0x42a01576cae346,0x18618d560ff0ae07,0x2b95048c30c68170,0x220f7ca8545623ca,0x8055075aaf389c0b,0x41e545c4eaa8793c,0x1a8045200042aaf,0x201540821a0d8682,0x41205360ef24d02c,0x90d06c3412090292,0x68166a3583524126,0xda20a6a26b0d570d,0x255929a3344d791d,0x68784c94d19926ab,0x8a309351835c934d]:=by decide +kernel
theorem a63:Q 504 [0x9,0x250a4a167095a80a,0xe881249250a49250,0xa7571748948950a0,0x5028140aa542beb9,0x9e8a29a69a3b1651,0x41669ccdc616eb14,0x13615f34762ca29a,0x69b48a0ebaaad262,0xa4f53183a8ce539b,0xd5eb879a69acb399,0xa088cd34d065e417,0x48ce5060868868c3,0x1a31a05824c35a31,0xa05d242693099092,0x6c873d4f31b25041,0x4156137041a6957,0x956157db2b851860,0xae18d561570ae070,0xb85048c15c31a15c,0x8970a05d6aa330a,0x8af9db6d72a28049,0xd43d3e00d42a0101,0x5008a1500a0a102a,0x342844102840a825,0x40a150930a7a849,0x52151414d25e9740,0x82083af3ac1fe083,0x4d3af38203429f84,0x506003d85ab1b800,0xf45201a61b4b3652,0x8040220f70411488,0x51c723d84d846669,0xae1199a29aa9aa8c,0xcd061359a6b16116,0x154d5698411613f8,0x466ac26f08cc870e,0xbac2d319f4de8f5b,0x5c55411695415790,0x2086886834dc4904,0x814d84fc93403243,0x44341a48240a49a0,0x18359a8d49049ba8,0x87b35135e875b3e1,0x3253466482a83254,0x5870d255929a3392,0x9b4a309051e4904d]:=by decide +kernel
theorem a64:Q 512 [0x1,0x434434600536093,0xc34321d31b31b21,0x26126c24d90e7b7e,0x6364a082082ac25e,0x834d2af2af28368,0x548541b4836a2894,0xa857619742c861d0,0xa83694b2c41b49d5,0x1441b49ed75d1d02,0x820820c3093820d,0x34f3ca49075432e9,0x6d249246e41b4a1,0x67495a91aea49242,0x889ecf5cfe092fe4,0x754b0180c847e032,0x990c7f3ccf492608,0x4c30e493693228e9,0x24eb4998d449b221,0xa4bf92fd0262c0e0,0x7422f81a69dce95b,0xf7a8542a40540541,0x421428950a217f4,0x2a49450d09800000,0x7b1c0208208209b,0x87820d349bce010,0x1a17fc22936003d8,0xd6346254034108,0x7b4b365280402210,0x704114885dc723d2,0x4136846d1a518d02,0xda3bc0919dd68c68,0x850261b7128932a2,0x6932a275af5fae4f,0xb1ba50410411613f,0x411691616fe7992,0x6b05106b04125d61,0x6f0a98f180c160a2,0x1c184942b0106c,0xb75558960a2931d3,0x26a4e275d403211a,0xbd6eb8f8005d5a60,0x11400085453ad201]:=by decide +kernel
theorem a65:Q 520 [0x92490984,0xc2643af216e42613,0x14761b7888709849,0xb147654775444820,0x820f3c820d3490e5,0x6f1effd00042439e,0x80b00c68c1482000,0x6070381dc820e,0xa77387b7821a0583,0xc30873e432d90b7,0x95546884361b9926,0x5d6ab8c350b0d251,0x240714d6e5160410,0x411656f041169179,0x1e9fdc1100d01502,0x8021c7083005c130,0x45135195135137,0xd0a78641a150196,0x5160d0a86451d800,0x820820834d20b86b,0xf9e4163cf8012871,0xdd761bf09d0dc0ab,0xaec36e0045188a8e,0x96d18ea8e96e3b13,0xae86e248140a0502,0xa950d3ae478ff400,0x8220001801540501,0x182d500000000005,0x14020100a0452,0x219f1c85d8a2cb2c,0xa2ca282c570d79b8,0x8a0cb0d3ca3b1651,0x4d867cda4504f67b,0x699eda62eb0a3ea0,0x9ee272b2e51d9aa3,0x59bc8ccd94d0650,0x5960b11ca0aaa82d,0x565515565511b38b,0xedd6a8243218ae51,0x5565515d2a8229ec,0x555957dd4155560b,0x7cbc16c82f5e4160,0xb2c88d9045059e7d]:=by decide +kernel
theorem a66:Q 528 [0x208d02a0841,0x42a11476054a142,0x8924210a8d42a972,0xa8d86a350b0a9128,0x74aa248104107588,0x3c1069a79e755da0,0x8208424842841296,0x80985444c2a288c,0x41b25020820d34d3,0x4820f3ceb3e7c824,0x5040a48125062463,0x54881f2868415008,0x4024d2291c8040f,0xfe906d242a1528a2,0x881d5a90aa14ad26,0x244346a85292d490,0x6d0a4db0d42a15d0,0xda49204104104186,0x1ff869e791fbfd50,0xa15215248948d50a,0x87dd0a494e2b1542,0xa352429253911a94,0x9106db6f9fa88940,0x820820820834d3cf,0x2131f9d2852490a8,0x58a287dd42928614,0x2a84363b75d4a149,0x4aa18ea4e86d24e9,0x4dd350a854810410,0x41061a6187bf9e47,0xdff6011290c0ac3c,0xe2130eb8c1486492,0x438e8952129f3704,0x1041041279041a69,0x279247d789610f3a,0x7436ec93474d8ebb,0xdfa7506e3a6a51d,0x2d931d01875d7436,0x9d765478a20502b9,0x40aa543beb91f1fd]:=by decide +kernel
theorem a67:Q 536 [0x942924a542c51,0x448ea14a185d7528,0x520da9506e3a93a1,0xb7d7d8d748d1f4eb,0xe9ee9aa146a40820,0x820830d30c47fcf2,0x42bfa49249389c4e,0x349171311b924ba4,0x925bb5139dc496f1,0xa486d12ebeae4baf,0xa7bb2a2510f2374a,0x820820834d22f22,0xd38e427fb248ac02,0x488bc94244945840,0x6a91138405880201,0x93480472290423,0xc9249a6360ba445f,0x2498915493138d81,0xb51d0dc26d92a8a2,0x364a0820820834d2,0x2f22d241bfa92485,0x42a5145113a48550,0x86c769496a48d50a,0x56931241b42936c3,0x50a8574369248104,0x104106195be1a79e,0x482ff6114d145155,0x14584515509aa2c6,0xe514d34d3476fa3b,0x15e29a2aa2820d34,0x820d34f3ce241380,0x20910fc02a186120,0x4e44004c0000181c,0xe0752083a9dce20,0x5e4868160c30c221,0xf90da3b0ac989cad,0xa1486c37324cbad5,0x7186a161a880e131,0x4d6e596041041162,0x17041169179201fd]:=by decide +kernel
theorem a68:Q 544 [0x942924,0x945142a185221a85,0xaa125250a42c890,0x6c986d641d409a75,0xd8aa481041041069,0xa627f89df9e426bb,0x485082842082150b,0x8ed0161410a1285,0x1322a80a80018003,0x1756050000082082,0x1389bc104da79e4d,0x5da4824854904a24,0xf4924a267753efec,0x7fc0854a25f84c75,0x2ce00e801c060301,0x94ca603cf3089f48,0x54924adb75714513,0x3ab5242a155b0948,0x54a1c4a4e86d2509,0x1a568a6b4810410,0x454dc348208bccfc,0xfea850aa142a4912,0x91aa1512fa14929c,0x562a8546a85449e8,0x59117c3604d1a949,0x106df7763dd444a0,0x41041041041a69e7,0x909910e942924854,0x2c5144bea149430a,0x15421b1dc7528528,0x54aa18ea4e86df6f,0x63bd209a74a6e9a8,0x542a40820820830d,0x30c4afcf243bfa90,0xa924a542c51449ea,0x1490b89485494a83,0x70949d0d86d8e749,0x4b4935428d481041,0x41061a45a45e486,0xff6114d16514c629,0xb0c48e2c46e83098,0xb2ca69a69a3b7d9d,0x8df34d34c7282082,0x820d34f3caac867]:=by decide +kernel
theorem a69:Q 552 [0x112928504a2b7,0x202c0aa48125b5,0x116d449244c06030,0x180ca673bd9157a4,0x8d02a34204850a85,0xa928221455153a3,0x61b0d8aa94d1da46,0xc91552a2c97a8894,0x82082138a5c1069,0xa79e42646fa48208,0x502db8c10454e924,0x8550da3b81285236,0x152a36dc6129221b,0xdb24e9286926a15,0x5a2e29020820820c,0x348b14f8bc919fec,0x30c308b08a135427,0x14bab8c20c26b845,0x84521aa13199ad5a,0x6104584d6290d5c4,0x270d26b7e1d91f85,0x5855061a5862a0c1,0x1695411410281500,0x340a0106814,0x1a2d171128140a6d,0x216a0d168405540a,0x8114146a4848402a,0x102800d008a00042,0xa0d008a29a69a2ca,0x2aa69ccdc4504d09,0x9a2e2a8a68a6d228,0x3ab4f53d8aaeaa82,0x28ce5399a69a3b34,0x1119a69a0cbcab4a,0xa0a4904928524434,0x90a90aea492490a9,0x1b1d510593ac8bc7,0x6408140a0502a951,0x47ae62ed24824836,0x9275d11249248d49,0x64eb21f1d9120502,0x8140aa5450eb98bb]:=by decide +kernel
theorem a70:Q 560 [0xd91002a150280,0x22d7182605c13083,0x32263c8cb8d470d,0xbf8641a03219651,0x60d0a86451d80082,0x820834d20b8bff9,0xe41648b8a2cb2ca2,0x8ee514162b8bfcdc,0x450658afe5175728,0xec53453691413db4,0xc53d8a0b85dcd04f,0x713959728ecd94c1,0x7341199b29a0cb48,0xec1623941921a058,0x30c30364215934c1,0x48700e1b9586e561,0xa4c2612accfe3c51,0x6041041562f7041a,0x6957957d14505aac,0x8ac8acaa233717db,0xac50658abe516514,0xd55766d2282c349b,0xd565515822aae57,0xefe534166832d26b,0x22334166964111c9,0x145219158bbe4262,0xdf82450c8b5d12a4,0x80989fb704104104,0x1041041a69279249,0x749d122ef4ebaec,0x59e9d41b8eaa93b1,0xdd1d35175d823ae8,0x6d3aeca8e0040a05,0x28154a8b9d7247b,0xfb2485b90984c264,0x5bf216dd8b1e28ad,0xe42dc2616c936d8a,0x16c984c51d951dd5,0x1120820820820834,0xd24395bc8eff4076,0x2516bbaec59e13a1,0xb81575d8b1c008bb,0x1d2da8e96e3a4a8e,0xc8eba1b892050281,0x40aa5457eb9239fd]:=by decide +kernel
theorem a71:Q 568 [0x10a854854928a2,0x85464e8526d8ac09,0xa151a6a50c891a94,0x893acf3a49204104,0x1041041a6921cade,0x13f5241248d2f49d,0x8c9d249242a41275,0x9df4e841028140a0,0x552a31f5ccf52154,0x2854a14894a184d6,0xa142c29216488551,0x2fa34929c362a836,0x68ed44cea441c41b,0x1756fefb3aea2250,0x2082084e317041a6,0x9e790992cf0c26b8,0x61358b08a4354271,0x8bab8c20c26b35c2,0x2c31b1486a84e26f,0x56984135c29b8452,0x1ead509ece1a4d6f,0xebb39f0ab0aa0c20,0x97ee2a0c11695711,0x4150840541024284,0x581850c20990284d,0x4c2a23529220da3,0x2a88940820820820,0x834d3cf3a929e90a,0x9040541285015042,0xa410b20568145671,0xc000000300104104,0x104da4da79e4d24f,0xd250a1524894a150,0xa1525244a30f4692,0x5386c351a942494e,0x441b92fdfcf51128,0x104104272ef820d3,0x4f3c84c92f492490,0xa850de3145187a49,0x215421b1dc7524a1,0x854aa10d9add7527,0x436904d3a5374d42,0xab45c52041041041,0x86986307e79247fd]:=by decide +kernel
theorem a72:Q 576 [0x7644a39f75d,0x80be0553a1b81575,0xd8d5c008ba4c74b6,0xa3a5b7498a3aeb41,0xf1475d0dc4902814,0xa0552a3975c931f,0xec562b216e426130,0x991c7bb017c5492d,0xdb1a7c552b158696,0xc985b26285b26131,0x475a0f8a22410410,0x41041063879b7f9e,0x4987f40249252261,0x8dbc13a347020550,0x5605492498496d42,0x4b7147fdd2489c0e,0x70381a69dce25ff,0x46fe93a246eeebb0,0x17a8dbd3b1dd1d01,0xbb0475d0da75d951,0xc008140a0502a951,0xb3ae4977f6490b72,0x130984c8d7dd2dc6,0xaf1a7c2634790b70,0x985b26285b261314,0x7654775444820820,0x820820d3490e56f2,0x5bfd555855355155,0x555c55c7175aa09b,0x8aa8aaaaa8cf156,0x9c5504584555509f,0xaa82ad20b67dcd54,0xd541369645641169,0x541c4009249234bd,0x1520da02ba20492,0x50a4a149249d67bd,0x249d679d248140a0,0x502a9519fae67a85,0x42a42a49451428d2,0xf42936c5604d0a8d,0x35286448d4a449d8,0xcdd2490208208208,0x20c65f377f3c84fd]:=by decide +kernel
theorem a73:Q 584 [0x3a90121b,0xba9d75d11d35d4eb,0xa4c75d80bd24eba1,0xb4ebb2ff808140a0,0x572a95203ae49cff,0x52403aa42f492852,0x91a9249275234bd,0x2764274a027691d4,0x866b70a0ba030180,0xc907e5323ffe798b,0xb4a149250a852264,0x82f2140a85250c2a,0x150c311fa5144ff2,0x109d2814a150a852,0x9202a950c03ed1fa,0x8693a8084c15207a,0x901e04e47ff14055,0x24c7ee818618fbe1,0x86184871f3c7bf1e,0xbc79e13c610618dc,0x30c31b8d90e2e709,0xc51f13b84e935c20,0xc30c6c870ef84e18,0xf09830d3023b4df0,0xbb46f09a6f377c2,0x1304d65ff962f1e3,0x831dfd31dbe24304,0x92492628ebc984c6,0xbf8924926444c8a4,0x1eff7a262c0e070,0x381a69dce977f137,0xeee2628ebdd25db7,0x12edaec4e9389762,0x75d801dd4e86d32e,0x925b75929a243689,0x49205028154a8e9d,0x72a56f26bfd24924,0x9c4e299382648a49,0x389c4c5bf95261c4,0xe27130ebe3498713,0xc3b25325929cd6e,0x2e2714f6370a0820,0x820834d2cf2ccbbe,0xc934f1492473f1c7,0xa2546ef2131af882,0x489fff0410410410,0x41041a692792499f]:=by decide +kernel
theorem a74:Q 592 [0x492492863a,0xf8dde249285250a4,0x93aa05f6a1e3fdf2,0x3a8370180c060329,0x9233f3cc285d42a1,0x4a14924899233c85,0x2a150c23b51d3a8,0xd9e04d463f2109d2,0xa18528618da51450,0xf2109d2814a14a48,0xa854302bb4fea5a,0xa030c50154921340,0xa85250a15431450a,0x50a48551450a50a4,0x2c89130db1b48269,0xd752481041041061,0xa618fbf9e427ea49,0x2522fa483690b120,0x90aa24924854824e,0x86d3a0040a050281,0x54a8f9d733d80292,0x4121b1290c912983,0x933f24c801015015,0x2041041041269263,0xdfe7927d26457494,0x29250a4ad4857524,0xa149208548589449,0x248548275407ed2f,0xc2980e816030180c,0x65323d7e798503a,0x50a4a1488685913d,0x285250c28550c48f,0x39177c50a50a954,0x321e78a197813da7,0x780dda575026a447,0x29c86e6c55485e28,0xecc0f40820820834,0xd320bc79fcf24ff9,0x3eeeb2ec4e86e447,0x75d75d75d7d3dd89,0xd0dbaebaebb13a1b,0x75d689d3aecbfea6,0xb74a20da05028154,0xa903d72a43f275fd]:=by decide +kernel
theorem a75:Q 600 [0x2a69a69a6aa,0x6ab89a6bc648f571,0x11cacd04d09aacd3,0x99aaaaae269ad5a5,0x5075d55555c55f55,0x7519c0fed5b9aae,0x268cd504da457e9a,0x8b54115f2a838c23,0xb16516d14d161165,0xd8eedd9c30c32c2,0x3bb6136134366c30,0x3bb55f28208208ce,0x47f041a69e79820b,0x40001a0554760002,0x16c3202a21124261,0x544101a05102a02a,0x504104117d04116,0x916487e7984d87d3,0x4d63391fc5345355,0x35519e323b9a0c3e,0x9a6b161198a8b855,0x9ab4c208a3387d1,0x7d8466afb08cc870,0xebaaa0c2d381bdaa,0x7155045a55055c40,0x92492917c241b40,0x564009249429250a,0x49d0da49028140a0,0x552a95ccf61b0d90,0xd924d348427826a9,0x4cf245786e649572,0xb0dd0ab4c04d066b,0xac9ae274d742ad30,0x19313a60643836a7,0xe698190e98196e04,0x2690b0a50a44a50a,0x86181a3542886858,0x138ac550a8d49432,0x446a52441b6db52e,0xa225020820820820,0xd34f3c84ca5f2404,0x4c89e09c531304e0,0x5402492642646f26,0x4920672522560703,0x81c0d34ee7738a57]:=by decide +kernel
theorem a76:Q 608 [0x2850aa142a50a4,0x4a46a85493e85813,0x8ac550a8d50a21a8,0x604e1b0268d4a488,0x36db6c3d444a0410,0x41041041a69e7909,0x95cf08a68b8ca298,0xc5361925c509a0c2,0x62ca69a69a68ee0c,0x76c1cd34d31ca082,0x820834d3cf2ab2b,0x7e114d668a28aa8a,0x2c228aa84d516534,0xd34d347705fb5fe2,0x9a2aa2820820820d,0x34f3ce256bc560b0,0x2724d3486c570ae0,0xb958ae560b248df9,0x59959a13099a43a0,0xb79a6c0820820820,0x834d2af2a958f043,0x40b0d1861210ac98,0x618615c371aae30d,0xcac349849a4384c8,0x7415f34d81041055,0xe41069a55e552afd,0x4a11a05410c14229,0xac0a94a851442604,0x6a374aae28d86a35,0xaa13116f4b053b5,0xbea2c81041069a41,0x69a79e752a1e135,0x8a68a28aa8a2c303,0x15162aa135459613,0x4d34d1dc11ed638a,0x68aa8a0820820834,0xd3cf3894ef08ec58,0x47628ee516d14d16,0x11650d8eedd9c30c,0x32c23bb613613436,0x6c3043b57f282082,0x8ce48f041a69e79]:=by decide +kernel
theorem a77:R 616 2 (p [0x54dd7134d3553553,0x4d78ab89a09a1334,0xd55554d569341d75,0x55557157519e3403,0xb63e6aa6aa09b48a,0xcd541d7954154150,0xa15216150a4894a1,0x84d6a15253a14929,0xc562a85469a92864,0x88d4a1921a837067,0xb62ea22502082082,0x820d34f3c84caf7])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d3 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (A (s a22) (s a23)))) (A (A (s a24) (s a25)) (A (s a26) (A (s a27) (s a28))))) (A (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))) (A (A (s a34) (s a35)) (A (s a36) (A (s a37) (s a38))))))) (A (A (A (A (A (s a39) (s a40)) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (A (s a46) (s a47))))) (A (A (A (s a48) (s a49)) (A (s a50) (A (s a51) (s a52)))) (A (A (s a53) (s a54)) (A (s a55) (A (s a56) (s a57)))))) (A (A (A (A (s a58) (s a59)) (A (s a60) (A (s a61) (s a62)))) (A (A (s a63) (s a64)) (A (s a65) (A (s a66) (s a67))))) (A (A (A (s a68) (s a69)) (A (s a70) (A (s a71) (s a72)))) (A (A (s a73) (s a74)) (A (s a75) (A (s a76) (s a77))))))))
end Cp11u2d3
namespace Cp11u2d2
def R:=l2 B p11u2d2 p11u2d3 618 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d2 i n:=d7 Cp11u2d3.safe ok
theorem a0:Q 0 [0x2aaa,0xb8ab89aa9aaaaaab,0x8aa33c44eeae2231,0x37aa0ab8ab89a133,0x555555715466ad2a,0x826d8d5c456fb571,0x54111828309aaaab,0x3b11cad50427477c,0x672e17704f9aafa6,0xc0d504da457e9a8b,0x54115f2aaaaaa0b5,0x59559f55c4462676,0x446fb12faa0b2235,0x7155505aac8ad9f5,0x5c59a5505911ab89,0x8d5158ac568b39ae,0xd5c559d88e8ce16f,0x4ba4c57eaaab641,0x5696446acec17e82,0xce6c820be591182d,0xf6ae38fa6b199ae7,0xbf7cf12b8cc1a3b8,0xcd16339d8cf119ce,0x1e7be24f35d26b06,0x8ee24711f88df155,0xe2335dd41c135d33,0xb0677ce2bb0686f4,0x779dcef15dd1de72,0xe167047cd5f1a3ba,0xeee7739e388be6be,0x2279182e476364e7,0x2311b38c8fd6443e,0x217107c8f462070f,0xfb2087dc3de1e70e,0xfc8c3ae0b0e7c8c4,0x61c70dfcd7fd0dba,0xec35f482c10d3867,0xe461979e3863e477,0x30c385fe6bebb0bb,0xfa16f0678e1679af,0xd8ec735ff66bebb9,0xaf8335fa647e80bf,0xd91d13ec754f9183,0xb0647c801f991fa,0xfbf647e339cede46,0x88c191857df6157,0x9ab853ec6147b19c,0xe167385fa7309f84,0xdc25f0b093847c22,0xe730421e10707f83,0xdc1de0e706ffa0d7,0x5d833e9063820bf0,0x5b82bc14f0b5d827,0xfd04b83357047c2f,0xdb1aee160d8e9043,0xfb63f1c2c103f81d,0xcd375375559b8ea6,0xa4cd49fa69ce1606,0xf49c2ef2e067341d,0x40bfaaacdc753526,0xb49fa6aed2749a0,0xcfde766e3bb37766,0x349aecdf52609b35,0x749fa23f755daad7,0x69304460eb4aae99,0xafd8ec693f755da4,0xc1d6961fbac2d260,0xb0f9158ad862b05b,0x20b659f5911bec0a,0xec88d9c5f72b65f7,0x617027b20b0c08e0,0xb15b2cb3e8ad76c8,0x8c5603f6696419e3,0xeee462b65762bf59,0x118ac06e0b045773,0x9180bd86cfac35db,0x2fb61d8c160b0e90,0x5bed97f305827304,0x17c82f97df22b15b,0xc560b641673b0bd,0x5bd9c416c82fd644,0x6fb01382df761700,0xfb3cb0c02e0b1582,0xce6c88c16c82fd15,0xaec17cb2239e3eee,0x78f35715dce462b0,0x5aec57e82f915dce,0x6be00f61aae46007,0x6182fd61aec17cb0,0xe160bf5f7e82fd05,0xa8ce7f305bec472b]:=by decide +kernel
theorem a1:Q 8 [0xaa,0xaaaa0b559559f55c,0x44636f6446ae2239,0x5b2237d8d9d50555,0x416ab2cab888c68e,0xcd273a5504c6a8ac,0x56c88d5c5911aa35,0xf6415719af837d26,0xcfaaaad911aaab64,0x156967d059cd9118,0x2df6c820be550710,0x4dc4dc5534d34d35,0x5355c4d35e235757,0x1118d3cd04d9d9b8,0x9b6337115becdc55,0xa44749a139d9a733,0x55555c4463475695,0x41c41d7555557154,0x66a82a8cc36e0d73,0x55c4d19aa09b48ad,0x766a2d50457caaaa,0xaa82d565567d5711,0x18cfd911bec66ead,0x2c88d5c5556e60b8,0x5aac8ad9f4e7eab8,0xab888dd66354562b,0x6446ae2cd2ae2c88,0xd59d86bc19e9367d,0x5556cf2ad2c88d26,0x32f67d059cd9a417,0xcb22305bed5c715d,0xab8e32b571555355,0x355555571571c464,0xeae22318faa09aab,0x5713462eae2cbed5,0x11ab888fd34266aa,0xaaaae2a9af15dab8,0x88dd68309aaaab8a,0xbeaa0aa6b05831cd,0x5713576a8269cd9f,0x4d11aa0b22341ea8,0x3d67efa9a73d719a,0xbcacc7a98fdd6673,0x5718798e6af81718,0x3ea0a0d062ffd4d3,0x9a0c5ef3571778b9,0xd8663f755d98e941,0x833f79dd9dcc7bb3,0x1aed07e98c141d0d,0xc34e0bfddcfffd9f,0xbaee7fe0cfde931d,0xcf770b31fa23f507,0x43755ce5cc6088c1,0x41d0dd573979e3fa,0x6d2dcc60cf1f909e,0xa13c75c4dd4dd55d,0x55f7519cec5beace,0xef1e2d7d4109e2ab,0x167eb89a13375545,0x8eafbaaed5a4260e,0xee76fb9584f15676,0x239584fdc7d54111,0x8213a71a67ef3bb3,0xbeee7feaaec27eaa,0x84e8ee19f05b9aa,0xfa68ecc609b4eefd,0x36a9e630777caaaa,0xaa98d515aa2b11ab,0x88afd55577315f8a,0xee76bf15baa0aaa8,0xabd591b0c5623545,0x4e2bf55558ae9541,0x31eef770b9ab8ad7,0x6afa2b0559dc8c32,0xfbb15dce7ff63ddf,0xaaaec560eee991fa,0x639ab8ac191f22bf,0x447e98e6ae739db8,0xac11182639ab9ce7,0x6eaaaae2ae263545,0x6a8ad515faaaaee6,0x29f15dced7e29754,0x15715446631478ac,0x50e2b5457eaabb15,0xd2a833c713fab88a,0xd76fb5dabee3e8ac,0x11182af373e7773f,0xfddc2e6ae2b5dabe,0x8ac156773c70c798,0xc57e98d762b04c74,0x8afd15b8c5608af9]:=by decide +kernel
theorem a2:Q 16 [0xb99,0x7e16237dbedf7e8,0x8d76fb19b88c63ef,0xb11e05ef1f6bfb5f,0xbed7623f5f625f11,0xd9bdf778f103847e,0xf2efbf6e6bb7dceb,0xee760f7dde5ec2fe,0xc2eadefb9d7d85c0,0x3efbb0b88e572b24,0xb915c82e3df1df8e,0x7c70e3671a7cebc9,0x1e30716b8adc52f3,0xaf137cebc90e1ff0,0x8b819e75f60f9d79,0x1fc09f56f9d791de,0x56091bcd37537555,0x9b8aac8cfa9aa9aa,0xfa68cd5645f55577,0x322b9a084e773bd6,0x6ae6aa6357d3466a,0xd26828335531aabb,0x37d541368efa9ccd,0x227aa2331dcd5f44,0x7e9b03c488ea8223,0x4d81e33df0fb843,0xf557dd466a83ad2c,0x3f7599aa0b0f909e,0x213c426135584c26,0x8309aa1357d0990f,0xc86e42f5484e41f2,0xb84c1207901c278,0x8ffc7ee3ef11abb3,0x11f8c27ee3eab488,0xe90983882139dced,0x6131dbaa37757d0,0x9aee76bb569b9d21,0x30506135451eaaec,0x27eaa084c48e1ef0,0x83817d5f426bb541,0x9d2047f50754f54,0x100bf269a73d4d34,0xd34e66e20b3417e9,0xa8b398f9c1673858,0xf7cd0759aba0cdc4,0x75e0b1582fd35167,0x35d82e985d26822f,0xf34d39a0c7ae2af1,0x598d766fa0b04d11,0xf879c1ffa98fdd57,0x60b075a4162361c2,0xc17e88fdd576ab5d,0x82c11183accd563c,0xf05fbaa8c16082f9,0x37137154d34d34d5,0x4d57134d788f1d5c,0x4463bf341d6766e2,0x2bc5f72b37157111,0xfa68ef15dab888f9,0x341c4134263b7371,0x1d78ad557134d6ad,0x2a83aeaa8a1d55da,0xbeaa0ea2370ef83d,0xcd31fa68ed504da4,0x57e9a8b54115f2aa,0xaaaa0b15b2cb2235,0x7167d571118e9d91,0x1bec73ea82aaa0b1,0x58aee67367d57166,0x9541173ab2315b22,0x35472ec88d5c5905,0x5c6461d749b22349,0xd8d9f526bb0582ad,0x2cfa0b5182c105f2,0xcfa23f4167339ced,0xd90446082ce6739d,0xbab8ab8aaa82d565,0x565567d571118e3d,0x911bec70ea82939d,0xaa23058dfd5c59f5,0xf7eab8e2bb66911d,0x2a822304c637715a,0xa2bb99cd9f555d8a,0xe9541618b1d86ab2,0x2357d1582aaac161,0xcf05b3e82d760b04,0x174b3eb223641679]:=by decide +kernel
theorem a3:Q 24 [0x14594,0x5945c65118b89a29,0xa2b2e528fca29ae5,0x1d8a3b340668a7b1,0x98a7b698a33d407a,0x8a0b51ca3b365198,0x2d46a3e9ca233719,0x4472a8e504104104,0x1a69b1945f9e6c7e,0x8a2ca2b22b23b147,0x668a68acb94a1f28,0xb28ec51d9a033453,0xd8a7b698b336687a,0x8b2a8e51d9b2b223,0x641041041069a79e,0x693e507b1d53cd55,0x9b89a7337154466e,0x2ae223f4d35e2bb5,0x711193fcd071055c,0x7134dc4d355355c4,0xd35e24ef5711192b,0xcd04d09aacd399aa,0xaaae269ad5a55075,0xd55555c55f550551,0x988bc29e6ab89a33,0x54136915fa6a2d50,0x457cab89b89b6337,0x155f66e2ae2235d9,0xbee3eab888c9ee68,0x3882a9b8eb8aacd3,0x7154d57134d78939,0xd5c4464a73413426,0x69aaaaae269ad5a5,0x5075d5555555abea,0xa0ea33113851cd57,0xd3466a826d22bf4d,0x45aa08af935fa6b5,0xd8cd766bf447ee2b,0xb11fb8baf175fa33,0x9ef9ac9de339cb9a,0xc9ce239dbe2ebc65,0x78baf175cac8df8b,0xac6643f459af1c71,0xc6663355aaf119ce,0x1c43e13f39e233c4,0x478e33bc4e78bef1,0x11cae75e4df5590d,0xce7888c46231b7e2,0x35711d38833579dd,0xcee62395e2277118,0x38cf7c42e1378588,0xe56ab9cb88c155d2,0xfb02b9ce76e2305f,0x7c935c99e4c725fc,0xeddd64b775cac8df,0xe917c85e3e71e38e,0x9c71e33f1938c3c5,0xbe2bf14f899e7be2,0x4f10784bc0df2b9c,0xbcac04f8d9bf1257,0xaaec1f8929ce756f,0xc656239d7e32b11c,0xebf175cac8deab21,0x39cf11188c47888e,0x9c419abceee77311,0xe223067649fd1849,0xe16235588c1b1d2f,0xb3988c17df3882eb]:=by decide +kernel
theorem a4:Q 32 [0x5b8da6bb6d0,0x184d5b55b5509973,0xc0633b7101971ed1,0xdaa23b71144769ac,0x65b2dfaae3b5571,0xda288edb6db426a8,0x4c06577018a03155,0x41041041041a69e,0x7901ffa92150a104,0x10c9302a34519a14,0x52dba142082080aa,0xd028a23428650a05,0x3446a11466a521a4,0x30156a05000140a0,0x514104104da4104d,0xa4de777e9a53fdb2,0xb851861863552d78,0x571aa8cf0b85048c,0x30c685704c4b8502,0xe576db02c5daed41,0x5bc01a8498142aa8,0x208208acb4e0834d,0x3cf22bf456537d4d,0xd46669af53553553,0x5534b3e13359b8ea,0x5b54b6a9aa9b6a8f,0x519aa23d556a88f5,0x19dbadb36fd48623,0xd686567d527aaaa8,0x20820d0dcb2e0834,0xd3cf2037f4516595,0x915915915963cd19,0x8a8b65961e52bfca,0x2b229a29a3314aee,0x7b1593dea56f3466,0x7b2b39b29acb9476,0x733593988cd65b2a,0x311bac1041041069,0xa6c655f017fb6329,0x7a2d170b99b2c46c,0xb11bec4655739bae,0xadf7871183332a79,0x51d16cb11bed1673,0xa4460d41ca7fa3b9,0xbeca6f357051713d,0x194be16fb85d8f98,0x582737dcafe67306,0x56fbe7e68542a52a,0x492b543144434527,0x42ab45d5a845c732,0x4aa8542ab6d4886a,0xd50c25221a4ad50c,0x252451f50ba50f49,0x6b6d041041041041,0xa6917917941d53d2,0x42a142080a8d0821,0x50a2b8d0a1040552,0x8c1016565a845198,0x15911a141a855290,0xd06d4309080a0502,0x8000a28208209b48,0x209b49bcf3c9b54f]:=by decide +kernel
theorem a5:Q 40 [0xc7155aace6731,0x188c478cac46eb9d,0x7de1f104c6e62f31,0x3987c462311e223a,0x7104c2f3b307dcc4,0x73bb9838c4cc0e5f,0xfb188ec6bb95c2c1,0xf9bedf6fb05f7c88,0xe95da150a91a9285,0x42945142a18636a1,0x17141b429370f803,0x46a15430a854308c,0xd28644a150a85291,0x201930db1b50ba1b,0x5218520410410410,0x41869869e7909aec,0xa05900068540000,0x15c8400c00cd3985,0x45c400c165f70280,0x5814400396880072,0x890d86a3898210c0,0xd5d983400c05450,0x1041041041065a6,0x5a65e416bbb65b65,0x1651651deb28b2db,0x28a031651d80ed14,0x862b4c76ebb406d3,0x51dbada0b1da8ed0,0x5db090f5518a0b51,0x8a08208303a93820,0xd34d34f3caaaa4d5,0x6556553197bc56ab,0x2ab2ab38aa5cf61a,0x4d955954b5ece2a9,0x67d92c782d905b22,0x305b2d91188c1041,0x41069a79e5f6057,0x7d955cd66b199ac4,0x7888f1c71758ccbc,0xe8b35e38e26b998c,0xd56abc466a32c39c,0xf11988c460820820,0x834d3cf32bf50a85,0x48869249624bdf21,0x5090cbce8bbe8544,0x31685e85cca16426,0xe28b62e288643488,0x69444390a2d90cb7,0xe9250990a2da2bfa,0x8a10d06f5b682082,0x820820d34f3c811,0xfd41953c0950000a,0x5000158140b2a2d,0x10d0165000940a15,0x95c68015175c0000,0xa1552a084aa502a9,0x41b8160537146394,0xe60d941041041069,0xa69a75e417eea547]:=by decide +kernel
theorem a6:Q 48 [0xd410068140,0xd02814d45ad501,0x4d000340a0535168,0x2601a8260000502a,0x35494d0aa941b253,0x71029b8814d51802,0x512820820820d34d,0x34ebc98fdd4c4e05,0x2a000000068140a,0x29ad6a0d02b38814,0x1a0d0b5029a10005,0x2a4908055281453,0x378028a00140a082,0x820820826d26f26,0x3f4d30f8b88a6b84,0x5145145345345358,0xa33171154628ed51,0x18b88b88a6b16136,0x78a8b155b45c4596,0x136d36101999c514,0x5145041041041041,0xa69e79c7d4925aa4,0x6a17539a44cd60aa,0x5d6669209a46a363,0xea6bf4a482a956ba,0xa44c82a3dea6a75a,0x9a5ccbea06f54935,0x2c361ecd65c14dc5,0x1ecd65c505403041,0x41041a69041e799,0xfffb3ff30ba49041,0x550a324c0a8d49a,0xad20820aa35b8c05,0x46a481708c0556ad,0x5049a349d6d000a3,0x5068340a6e235359,0x60820820834d3cf2,0x83bbf77660f8618,0x46669ac534596d37,0x5346709acdc4584d,0x5e2cb69a1384565c,0x233b44708cf5c611,0x99ecd4f0dbaeb8c2,0x68f3278ba8aa3498,0xa0820833b34f820d,0x34f3ccefd0104054,0x68152a054402e320,0x72a8d2405468152,0xa05824a0068d2e16,0xa05493493444641a,0x3d1b2a20b05c351b,0x1935968166a8e1a8,0x82cdc632688d02cd,0x51820820820d34eb,0xcea6879affba981c,0x514d34d171945059,0xa7334662a2ce667f,0x34cee68a66f94534,0xd36062999f532fea,0x9332b82f53467a99,0x3cd1d9ccd35966b2,0xcd51820820820d34,0x991cc7f0bf6165ff]:=by decide +kernel
theorem a7:Q 56 [0x53bcf9f933e,0x3e4fa67bf3db9ebe,0x72e7a73cf9e5cf1e,0x7873bf9ddcede767,0x3af9d5ce9e74739f,0x9cdcc7f93397f3cb,0x3939c7c517514d19,0x8b8ca282c534e2e6,0xc0c5c6514d34d175,0x198a333d8baea68a,0x70737134660b65b2,0xcd34172820820820,0xd34d34f3cc2c0de8,0x542a46a4a150a514,0x471741b0d9c3d422,0xe28368526d86a350,0xab5d542a14837224,0x7b50a85291241350,0xba1b0da490208208,0x20820c34c34f3c81,0x7fd028150000a050,0x5128140a68cc,0xa2e225028058142,0x3d814d8181442040,0x29a8d50a52056834,0xa05140001041041,0x4104da4da65e4d5,0xda48542840546841,0x528a70742a14202,0xa342102b40a69cd4,0x228cc4a8500b42a8,0x54294905342a0502,0x8a00a00208209a6f,0xf041369369e7937d,0x359ac666b11e223c,0x71c5d633373a2cd7,0x8e389ae663355aaf,0x119a8ccfe73c4662,0x311820820820d34f,0x3ccafd01046814d3,0x7ba08606c340a68c,0xd6baad42104340a8,0x2184340a8d02a540,0xb0d02ea6b869b881,0x45377a35434d8a4a,0xa5041041041041a6,0x9d7957d54c6e8546,0xa46a4925a04e42a1,0x99b9d04cdbe6d74,0x6a650b9542c84dc5,0x426e2b5d52d52935,0x90a875367a496921,0x50ea6af467752186,0x2843568208208208,0x20d34f3cabeaa62f]:=by decide +kernel
theorem a8:Q 64 [0x16cb6b4e,0x51d8b28b28ef5975,0x9548f6eac76a3f94,0x76286c5947603b61,0x97539dad30db4da7,0xad0e121ea2b4c514,0x1041069a41069a50,0x6e75705bfba9ba9a,0xc9ac9ac9ccd1ddef,0xa6c9aa37d4b65b35,0x9a13b2732da8bef6,0xa27219baeb4351d1,0xbc87aa4f56596466,0xc8cd97d304104104,0x1a69d1a0bc10415f,0xed0d43f4369acd42,0xf4359d0d674359cf,0x9d41ea074ffead66,0xe3a1a7dd3de9e759,0xd4dd3be9d74e7d0d,0x4743699ed38e9bf4,0x6bd0d36f43a1a8e8,0xde7b4a3995e867b4,0x67820820a6bd34e0,0x834d282740f829fd,0x84d84d34d059a0b3,0x4e7a8ccd1d8cfa66,0xc269a434cf82cdd4,0x670eac67d3861219,0xef5658cc166ea333,0x47633e9ebaea3305,0xa8c1041041069a50,0x2e74f85aec104872,0x90e672a65c594597,0x59759531e9874bf9,0xf572a2c54bb8b2a,0xd2de83952ce2a57,0xd9695721b4d29ea3,0x21a35cf643d528fa,0xb2c67a8aa34878a8,0xc704104149fa4dc1,0x69a501e74704ffa,0x28b2cac8ac8ac8ad,0x25e68cc545b2d24f,0x2a47e515914d14d1,0x98a9173d8ac9ef54,0x879a333da41cd959,0x39a8c1041041069a,0x6c67f7043fb6347f,0x8a2ca2b22b2cb151,0x668a68ae365a3de5,0x477ca2ca3b14766a,0x39cd151be7b14f6d,0x3151aeca33f51518,0xf2a8e51d9acb9593,0x9a8c1041041069a6,0xc68bf3f79f9ec7e3,0xa83a2de93e8afd1b,0x2f479365a29e97e8,0x9f44bd8e72ecb051,0x1e88743fa1df4686,0xf433a17d0ae84f42,0x3d342f0507e837d1,0xa0bd04e81f40ba03,0xd00e0dc1e26647a4,0xfd8f93fff3633fb9,0xfbcfce7df3ebe8c1]:=by decide +kernel
theorem a9:Q 72 [0xd8ec363b0d8,0x6d71e1b0d86c365b,0x5c3adfd6eeb6f0da,0xd9d6beb570d8ed69,0xf46f5a3b8e159fac,0xdd161b69b4c361b6,0x996d58eabf8551ea,0x870d86cb69f74f7c,0x297733b86d23e8ef,0x41041041041a694,0x439e5c20fe8a28ee,0x5165175728ec51d9,0xa29a2acbe56986c5,0xd58ed62e680d56e6,0x8aa7f0da99c59476,0x1b59396d3ce68a6c,0xa3b3716b3519b039,0x5972ca0820820834,0xd34d287f3c783ffd,0x147628ee51451451,0x4d14d1563f2b4c51,0xd8a731476286da62,0xeac76b1701da28b2,0xca3b35666ca299bc,0x5145041041041041,0xa6943b9e1c1efe80,0xc06696cd01b20364,0xe6031de2fa6c94d6,0x1e696cd0180e6df4,0x6f94065b01b35376,0x4e65b583e2d5fe43,0x41ca6b26b2333606,0xcbe9820820820d34,0xe8d0df4d20eff6d1,0xddaaf7b6d01abbc0,0x7680ed9bfab9d5be,0xad769dae301a8ed1,0xd8aacfb47603563a,0xafc06ab7b40736fa,0x378b6a93eda13a77,0xd33e96f14062a39c,0x1041041041069a50,0xce85f073fa28a6c2,0x68b28a0b15aabcd1,0x98a3b81f4cd84d16,0x515073353bc3090d,0x3ae0b419a338554e,0x69a6c0cd1d9a69a3,0x395460820820834d,0x28573bf837fda691,0x4762aa7e51451451,0x4d14d1552e2b4c54,0x58aa3147603518a3,0xb1551ea87154fe28,0xed41ccd4ef2ca6a,0x73cd952ce68a28a8,0xdf041041041041a6,0x94279ddc1aebb0dc,0xa1b9437286c7728e,0xda7d3d65d6553786,0xc361b533ca1b1d86,0xd4bed352b96d49f0,0xca1b69b4f5a1a6de,0x13dea65f0deb7ba1,0xa8e1199ee6decb9e,0xb9ecf60820820834,0xd208283f3af82ffd]:=by decide +kernel
theorem a10:Q 80 [0x150766fd27d9afa3,0x65e8f26cb667d2fd,0x98ecbfb1bad960b2,0xdd95eca764fe8d92,0xecb647b21d8fec77,0xa685e0b1bd8cfa36,0x2fd41d8aec4f623b,0xfc1b83c4f46c37a,0x4fe4f26687a4fd8f,0x99cbd8cabf49f283,0xd8c19cbb0bd84fa3,0x451d8a3b147628e,0xc06a3155ee69cc55,0x4fdad3698a2b07c5,0x14062b05cd157ee2,0x86d71e28ec501da2,0x8b2ca6a87cd94514,0x5141041041041069,0xa516e7cf0a7fb2b4,0xc51d8a3b14766a8c,0x550b9a731532f28a,0xc1f94763b1451d9a,0x2b03cd157de286c5,0x14b6aef845965356,0x66ca68b28a082082,0x820834d28af3e38,0x51fdb7562abde569,0x8aa17154628ecd39,0x8a8bb4560bca2b03,0xc5518a03119ccd15,0x162ae1c5140768a2,0xcb29ab3365145145,0x41041041041a696,0x5a29ce7eea69a69a,0x6b269a8b399ab7f3,0x4d666fe0b359199b,0xabd75667ce0bd591,0x9eac07059ac8ccd1,0xdb26b23335960820,0x820834d34bf3dfc2,0xfd85affc87ab1553,0xf2b4c54cb8aa3147,0x62b518a8b96662af,0xdc5658abef15962a,0x2cd398a8b3516731,0x56ee28a535738ac5,0x9653541e6ca98f34,0x5158ae3041041041,0x41a6944f9edce61,0x3f5f3af7d7aebcf6,0x5a2d78e8b5dbadbd,0x65eb1f587ab7d55e,0xa97537a91d46ea07,0x39a61d2fe7365a4b,0xd968f7041041041a,0x6944b9ebc26e12f1,0x45945947628ec76b,0xbf9453453455db86,0xda6d395a629a0334,0x50d8bad0cd1651d8,0xad369aebcd3980d7,0x4e68cc551ae7d72e,0x6cb2ca0820820820,0x834d288f3cf843fd]:=by decide +kernel
theorem a11:Q 88 [0xdc,0xa1b9599591dca3b6,0x6566570386c361b9,0x591d86dbfecd09e1,0x94361b6686a3a37c,0x27b66f61b1db4f50,0xdb37b66f6a375b23,0x36596cb208208208,0x34d2083a362f865f,0xdb6db5a76a2c06b3,0x1da03b586636fbd,0xbabb5c6036f780ed,0x1da2b79c06a3b5a,0x67b6efdb33a1d0e8,0x673a19edaae2b0c5,0x61820820f3c820d3,0x4d41d8ae18ff5d45,0xd01a2b3751751768,0x68acddb5134968b7,0x5dd01a20375d6e7b,0xa8bb5374566edae9,0x6d22e82dd01bb436,0x546ed0c0736f40b2,0x5b4bdda1baed0d9a,0x37bb437686ccdbd1,0x2dda1d0d3a8f6ed0,0xd10c9693041041af,0x3b71c1069a79e6bc,0xecff0c3fba96f519,0x9a6bd4db56769a93,0x35b7e5b359b896cb,0x6db7b4b7696c865b,0xa1a8f519db7b11ba,0xf55590c47a8ce873,0x6fd6d51cdbf521eb,0x436d7d0d274321a4,0xc10410686eda7041,0xa69e790bffa02482,0x841a8506a2017190,0x305a8d2411a0568,0x50ac12500305a8d0,0x5083da1510c960b0,0x5a34d4546502c16a,0x39aad633a8cd02c1,0x6a38ca3ac655c502,0xc551820820820d34,0xf3ccd7d89f35f5d8,0x20ed98780630c05d,0x28571a3367db2ed8,0xfc03c030d87180b9,0xafe15c1319aee1ad,0xe0b6b3e0186afb2a,0x3c4301ccc24d911e,0x85a5e3325e259ef3,0x55c97a92f52582c1,0x6051400582b78142,0x4c349c5bd820820b,0x53da8e0834d3cf2c,0xf762385dfd011088,0x45902b45902a2681,0x5102b65a7e8b4dd1,0x8acc00d1640ad13,0x42a884192c12e861,0xa5e4b6430c96c92d,0x2688693a20b44168,0xcaca20b45165951a,0x2cb2a345964e68b2,0x8b2ce20820820834,0xd32368ff3cc8d9df,0x23f1cb29ecf67b94,0xf7a365967bd1b2cb,0x91b2d17d746c827b,0x6879ee53de8e5659,0xef472b41f5975a59,0x6bcf2c8f472d41e,0x47a3af3b3fe6becf,0x79fb835e7899ee93,0xfa3d4f7af363e75b,0x19ee93fa8363075b,0x1c8d9df236739ec1]:=by decide +kernel
theorem a12:Q 96 [0x2,0x8b28ac8ac8ec51d9,0xa29a2ba7e50dca29,0xa03d9d1bcd14362b,0x23b0dba5d9a9b9a2,0x9b8b94763b365371,0x6cb8d46eb3466cb2,0xd9641041041069a6,0x9a746c970ebfaa8e,0xd545db680c060354,0x6a8ad5747acda6a,0xb8c06a354762ba1d,0x51d80dcfe03b406a,0xbb45b5676acd662b,0x6bf8a03145608208,0x20820834d2cb6478,0x73fdc03c03d86180,0xf5a15d68ce77768,0x7806017806006ca8,0xf5a037189700c3ae,0x6f0b3c006cd1bf5a,0x6cb8c6773b427d,0x6bb6ba5b1800c060,0x1400c0a15041041,0x4104196997995a0,0xe1c7f6dc6d35db68,0xc26adaadaa84dcc,0xe5b19db880d4768e,0xd5d988dd76e2288e,0xd1d80cb6e5f01b8e,0xd5766e3b45b6db6d,0xb550980dcae03140,0x62aa082082082083,0x4d3cf21bff404104,0x68150a054402e320,0x72a8d2411a05428,0x1400c1682840a854,0x43824a9c9e8d3629,0x2a05c351b1934668,0x172a8e1a89b19371,0x40b9546082082083,0x4d3af3ab21e6bfed,0x34801801e0000050,0x28340a0391c50c00,0xc02c00c00d951814,0x63b0ab2230280c7,0x61d71f859802eb42,0xbad00305a3919737,0x9d13512d8cd77028,0xa00140a0508314d6,0x820820820832d32,0xf32b1fc36ebb7517,0x5175175944074351,0xba1b46577546525a,0x2e3775d75c5e8bac,0xbae27a1b87dd0da2,0xb374b6eda9176876,0xba1b7686eeaed0e8,0x736f44b74361b469,0x775dd59bdbb4305a,0x8ddd5955bb4305a8,0xd324b6182c468f6e,0x9ed0a4b3d8208208,0x20d34820f3cd79d8,0xde1a7f76c03c0318,0x6b40ba516e94670b,0xe0180dc1f8061d1a,0xd02eb45bad1800d9,0x51eb406d300bc037,0x6876ba1b7686eeae,0xea301406000c0a05,0x28141041065a410,0x65a65e65633867fd]:=by decide +kernel
theorem a13:Q 104 [0x30,0xc00c02c00c4aca8,0xc0aca2c1aca8c0ab,0x33586400f07bba20,0xb0580b3128141a05,0x599ac07b38740028,0x185704c047232e5,0x9a26a26ac0514012,0x8142a05041041041,0x41a69e793db35c4,0x4fedbab15172b4c5,0x458aa3147669cc51,0xdda2ca28a280f114,0xd15162bbfc514076,0x8a2cb29ab3365145,0x145041041041041a,0x6965b33ce7ee0180,0x1a34300300b00302,0xb654605647615644,0x60515e39861ede01,0x61ece1902b02b2cb,0x2b28b06b3881457,0x8815b21dee00142a,0x15c13011c8cb8c68,0x9a89a3367c0a2800,0x56050a8158b88208,0x20820820d34b3cb2,0xcc76443ef5f7abbd,0x3de8e0b15b2f3f65,0x16c88c578bcbddde,0xeb7753b2e9f15ba3,0xd9c5ceee6705b91d,0xc6ee1765c0ec36fb,0xb2ab6ebb6fc16d97,0x6c782d96cb0582d9,0x2c7b2cb6446cb4fc,0x473d7041041041a6,0x9e7968bb2fc42e20,0xf0110882c00d66f3,0x7442328151340a88,0x797bb43a1a368465,0x344d00341d0e86,0xc00ddb5d2da08b20,0x603793a32b23b00,0x301cdbd1359c400c,0x6f1f52805bc5de1,0xe8cb2a454a8caa54,0x65041041041041a6,0x9e793db2dc3efeba,0x37406ebaf0775d7,0x5d7436ebbfddb5d8,0x706ef7777baee776,0xfbb5dd01baecf668,0xdeebb1c06e375d7e,0xcd1bdd2d80f140b7,0x406ed0e86ebb4374,0x36eb9fddb5d2db9b,0xdcbe9d71fbaeba1b,0x75bdeedae96db9ed,0xb74d8774361b4ea2,0xbfba50f44369b90c,0x1041041041069a79,0xe5a1ecaf0f7fa02c,0xd10881516400d194,0xa89a05443add1b5,0xd003b4768ca00689,0xa006b371a0b375c5,0xe1165d757ba1b003,0x74b6eda8232ca919,0x51359c5a2b305a8d,0x1359c515982d46a5,0x4416a546552a3282,0x820820d34d34f3c,0x9ed94e1e7f400c00,0xf0000028141a0501,0xd4e8d0c00c00d951,0x814063b0c8018768,0x600768ec0bad003d,0x6808eb51975a89a8,0x96c60280c0a00a05,0x281410410410410,0x65a65e6564f877fd]:=by decide +kernel
theorem a14:Q 112 [0x1451dc22c228,0xa29a29a2c23b69f4,0xc514763b16d14766,0x8b08cc7628a1b69d,0xbb386186d84d84d0,0xd9b0b5dd2cf68208,0x208208cec8e0834d,0x3cf292150a101501,0x51a28cc20ad1601e,0x85428405405508c1,0x5aa11466016854a1,0x44350cd05840ad6f,0x4af800062b4c24c0,0xa3500315a6002082,0x9afc70413693600,0xfcf26fa28b28b28c,0xc594462e2cb759a2,0x9a2b2e57ffcb0316,0x5118a6b340668a7b,0x14667b698a33d407,0xa8a0b65b59d2af29,0xb2a8c660b11ca733,0x7195463375cb2820,0x820820d34d8dfefc,0xf363f76cae546180,0xb82b8d18d55fdf95,0xca824602e0ae3463,0x402f2ba15467b6da,0xed76b9514357c049,0x8140d40142a05041,0x4115befc1069a79,0xe456fe715fb24861,0xb3586c9a69a43abf,0x7e430d96c364d34d,0x219aeb7b96c233cf,0xd790ed5539c8700e,0x5bb555572d261269,0xc9d55cd579a10f6,0x4104157955f1e08,0x34d2af2afaaaaae2,0xae26aa6aaaaaaaa3,0x3c5f9eae2a82ae2a,0xe2684cd555555546,0x6ad2a826bf1d5c45,0x6fbf5714184d5555,0xc7109d1df19cbb53,0xd27e6aa6c0d504da,0x4566aa08af9541c4,0x1c7155e273c44788,0x8f17dbbebdf4e239,0x5e20aadf3e73c446,0xf9711e364711d388,0x33579ddcdf1f7395,0xcaf19dcf7e8ced47,0x49b9bfee6aba9388,0xc17c3d25a73988c1,0x7bff223068ce1660,0x601600605654605,0x6516156710280cd6,0x19003c030180f770,0xa050a814066b01,0xede1d783859802eb,0x42bad011c8cbad44,0xd44b630145000a05,0x281410410410410,0x65a65e6566f88bfd]:=by decide +kernel
theorem a15:Q 120 [0xc060b5982c060b,0x1180f105b20b15c1,0x9d6705f59e2c06b3,0x1d80f66b301cb057,0xa1d0ef74369d0ef7,0x43bd80c16fd705a8,0xc167394460b05a8d,0x47d3059ce51182c6,0x7282c1041041069a,0x693f04fe7913ffaa,0xaa0b559545559544,0x6ce2ae2237590c86,0x2b945559559c55d9,0x8a7b15565539b38a,0xb7b05b77c16c82d9,0x1182c76cb2236446,0x288c1041041069a7,0x9e5f6bb7dc11e135,0x9afd62e229ad46eb,0x1476a9ac46eb1713,0x45358a3314514d66,0x8a68a6b16114556d,0x14594d34d34d01a6,0x5c51451450410410,0x41041a69e79c7d84,0x51dc23b69bac5947,0x63b14d147668b0b4,0xc51dc23b698a3b95,0xa628ecdbd8a3b346,0x628ee11650ddb0c2,0x2db09b09b29b0b67,0xd31f28208208208c,0xdf6e0834d3cf309b,0x8ccd35c23334535,0x5361359b88b08b0a,0xa6aa6b34762b2e11,0x9aa23846643875d7,0x519e2d974c38ba8c,0xc569aa5af16f6082,0x838bebc1069a79e,0x7113bc6c76d39c38,0xeda7931ddec7703f,0x1dc6c76d381bece3,0x66b80fc03da6fef6,0x9deda6337efb63d2,0xfe7070410417e7be,0x9c1069a79e51a8d4,0x8d50a8524a288370,0xc0dd430c6d426e2a,0x5e8d2604f0d8284,0xcd68d50c31b50a86,0x14a19220dc2d34ff,0xf50936a852864828,0x4db0e9775100c940,0x82082082137cf820,0xd34f3c84fd068364,0x868b60c30c053603,0xf0dd766153719083,0x7405c1b9506cb42b,0x269b55748700e1b9,0x5869309849aae6bf,0xcd087b020820820a,0xaf97041a6957957d]:=by decide +kernel
theorem a16:Q 128 [0x2186186186d85a76,0xc3ac30b784770c30,0x86c36d3b4b70c36b,0x4e1d61b5a70eb0eb,0x438619b790c86082,0x834d34d2083cf36,0x77f4266ea6ea6b2a,0xb355559b8ea13857,0x9ac98d5c42709f54,0xdd75499ce66aea33,0x65c0faaaabd59693,0xd59655c599988e7a,0xe0820820834d3cf2,0x837315fc8039040,0xcc34406c144857cb,0x64b6d181b2d10272,0x665bad144743709,0x2dc9440ceb41aae3,0x2db614e059a80051,0x2820820820d34cb4,0xcbc8208abfd87187,0x186181c30db0db08,0x4e184fc23386361b,0x84bc38db46f2de30,0xe30e308ce1b611dd,0xb7c72dc308ced0dd,0xa5b861a13b7fc366,0xb784876820820820,0x820d34f3c8a9fd09,0x9baaacdc7535266a,0xa684cd66e3ac23d5,0x83baa6aa6b0e0cfa,0x8cd511ea3349ea93,0x39ccd5d5fbec36fb,0xeaaeaaaa082083cf,0x20834d3cf37314fc,0x361b21b2190c84c2,0x613211f212dc6e16,0xcdc5d843c3492ddb,0x7f86a561b212dc6,0xe16e6ba930b64c53,0x5760bf2144390930,0xb6480ed51d6f7c51,0x12082082083cf208,0x34d3cf228ff41a0d,0x824205830c3083bc,0xb6d837814dc66a0d,0xd6db7b06a141b2d9,0x6c85bd6aba218064,0xcaa5909289203b54,0xd6e5160410410411,0x79041169179143fa,0xd06c10d02c18618,0x1b0dd6f6053719a8,0x3700c1b9506c865b,0x26b951a6355d0579,0xa561a4c24db5487,0x379e68b020820820,0xabc820d34abcaabb]:=by decide +kernel
theorem a17:Q 136 [0x906d2490,0x6d4a854286c77145,0x12f56a56da8541b0,0xdc43e3a910d430a1,0x506c371278ea4e86,0xdc5ea67482690a28,0x8d06c3711785b76d,0x42a3dc2dbb6a1500,0xe5c5204104104186,0x9869041e7917ffb0,0xe309ae119c303861,0xdc36c2138623f08,0xce18d86e22f08eed,0xa3796f187184d708,0xce18d86e21f08eed,0x87396ef709ae119d,0xa1bb4b70c2e2752f,0x86cd8f090ed04104,0x1041041a69e7917b,0xfa33818cc76d31da,0xae06ab81c41c671b,0x87f8ee1ef8b35c0d,0xa6d355dec663370f,0xa95da66bf19cce66,0x820820834d3cf22,0xeff6492406c5406e,0x3106b25121df2480,0xd9680e1cfad14496,0xda30d65a23a1b849,0x6e06d40ceb46aae3,0x2db61be05829b880,0x502820820820d34,0x820cbccb48b9fd86,0x1846669ae1345952,0x66c26b81c35cdc45,0x84594270cf09c293,0x1988dd708cf5c611,0x99ec670b7d75d616,0x9b85d48e2ea2a4c5,0x41041a69041a69e,0x799d8b7c666b198e,0xc763bc71789ae1ae,0x3b8d8ec778e2f135,0xb4c777bbd8cc66e0,0xf51f8ed563b2dbb8,0xc1069a41069a79e4,0x59fe8344b24345b0,0x618610cf96db0c70,0xa9b8c0d83700c4a9,0x262596db8b0ac989,0xd6daa6b55d9c372b,0xd44065b2629adcb,0x2c0820820822d208,0x22d22f22c7f41a21,0x411a054108208543,0xc2fc0a6e28506a1,0x44b80625508a6b02,0xa50a1449218742a9,0xad430d46a1619120,0xde95449020820820,0xd34820d34f3ceabb]:=by decide +kernel
theorem a18:Q 144 [0x17114d709ac5,0x34514554514662e2,0x2b2c535aa2317116,0x1198a8b15509aa6b,0xc6584d34d3476e47,0x54b8a68a3b545041,0x41041041a69e79c,0x46ae0502a0000050,0x28000a25028145c4,0x2c0a110c0a05028,0xa8b028c05354280a,0xa1982b40a00142a0,0x5068140041041041,0x41369362bf2f26a,0xec5165165145118b,0x89a29a2b2e5218a2,0xe228ec5359a03345,0x3dccc5144628cf50,0x19a282d4729b28cc,0x162394766e328ce5,0x941041041069a6c7,0x157e79b1fa8542a8,0x542a146a4945142a,0x184d6a1171514f42,0x936cb61aa8cd0aa1,0x8636a144350936a8,0x5430a21a865b0b70,0xd098cd29120dbaa8,0xf512408208208208,0x20834d3cf2135dc2,0x6c26c0e134866da6,0xea68ce18d9add66c,0x51e27f0da5b098cf,0x1361198ccd21c233,0xb61b61b75d6169b8,0xfd50e7bd612190c1,0x41041041069a79e,0x676bb14545c228a2,0x8a29a29a2a2e18d8,0xa28a3b158a431452,0x1c4dc26a9a2ecd66,0xa7f84d84d319b8c3,0x2ca0820820834d34,0xd3cf2735daaa9aa9,0xaa8aaaaae22ab89a,0xa9aa8aa8b08aa8aa,0x9ac586060b53b9aa,0x9aae268a2aa28208,0x20820d34f3c88c68,0xf4d243948729ec67,0x28b3397199bad872,0x90c8712f9451190e,0x23f33883c3bcc683,0x94f63385bea93d48,0x77b71ba9bcf7a9ef,0x555a4ce7ae243bd8,0xcfa6c31410410410,0x69a41079e66ae30f]:=by decide +kernel
theorem a19:Q 152 [0x430c233871861b4,0x37696c270c73e135,0xc31b84770da1bb4b,0x70c21b8e3c233b68,0xde5b55c38c233b61,0x8ddb7c72dc30d4dd,0xd2e1b0986c876820,0x8209ae82e0834d3c,0xf2397f55c55c4261,0x33426aaaaaa68cd5,0xc4571bf5715446ae,0x2838cfaa1355568b,0x54266386798cd54d,0x80f8add1e6aa2b55,0x5041041041041a69,0xe79118e3c060305a,0xcc1603c4162301e2,0xb64162b8dface30,0xeb301ecd663b01ec,0xd678b01ca03a1cdb,0xc07436980ef74301,0x82e02e0b5182ce72,0x82cbee0b51a8fa60,0xb39ca23058ce5058,0x20820820d34d27e3,0x6fcf237ff451416a,0xb22b22b2a88cdc45,0xc446eb962ff28b28,0xa6abb33711766c34,0x9b0d56553715635f,0x2ba1e53416688e51,0x99ac88cd11b22304,0x1041041a69e797df,0xafb8d3c562b2190c,0x85b90984c26467e4,0x25b8dc2dab8bb197,0x8a925bb631f154ac,0x5616e18dc2dbb187,0x90a8bfc866a5b261,0x6c936d50b64c2628,0xeb9fe28890410410,0x41041041a69e791b,0xbfaaaa1354d55954,0xd099aaaaaaa6bc50,0x61355555535ab884,0xe2ee0b5579aa9aae,0x26b2d9355c591182,0x820820d34f3c88c,0x6df4d30c308ccd1d,0xc26db0da684cd8bb,0xc26b863708ee1b61,0xb4d8611dc0ed8b7c,0x233b6f7aaae1c611,0x9db0c6edd61c6172,0x7aa9f509c293b410,0x4104d7167041a69e,0x791affa68cc5c455,0x18a3b54462e268cc,0x5145358a29a29a29,0xac586062a2c556d5,0x4596134d34d1d80d,0x53e29a28a2820820,0x820820d34f3ce2bb]:=by decide +kernel
theorem a20:Q 160 [0x1,0x556154d545555571,0x571571c5d66c22aa,0x2aaaaa33c55c5535,0xe2eb16115554266b,0x57186360b59f9aa9,0xaae268ed9155c451,0x1820820820d34f3c,0x88fc78c85d42a142,0xa1521524a28a150c,0x83e40ea1261b63fe,0xa151f742936c5642,0x13c51a6a50c911a9,0x4893ab3749240820,0x820820820834d3cf,0x213f451516431651,0x45458b88ac596664,0x314d71d735534545,0xc4bc51446438f7c2,0xbd5345d9badd65f2,0x9b29b898ce66e32e,0x2c67d315ca082082,0x834d34d3cf2731f,0x3c30c6e119c23b86,0x135da1bb4b613863,0xdf09ae37eb863708,0xeda70da1b1dda5b8,0x6189b86e22f08ced,0xa3796d570e308cc3,0x712786d2de2e1860,0x6eaf59386c261b2e,0xbda0820826b8f382,0xd34f3c8f5fd1711,0x4d709ac584514554,0x584662e2a9ac46eb,0x17137114d62c31df,0x14d71d75426a8b2c,0xa6c1dcd8636ea758,0xf8a68aa8a0820820,0x820834d3cf388f1e,0x186184770c21b86d,0x875863bf0c6c7738,0x784371b8dc3696e1,0x861698ce1b5a70eb,0x8ced0dda5b861a1,0xb4c37ac243218208,0x20820820d34f3c8e,0xdfd1451dc22c22ca,0x29a29a2c75e18d8b,0x68ec53451dda2cb6,0x8eed54516d1d8ed6,0x2f09b09b68b0cb28,0x20820820d34d34f3,0xc8ebfd55509aa6aa,0xcaaae2ae2684cd55,0x555a2d5561de1365,0x557109c73d554d6c,0xba7cd5713596a9ac,0x9aae2688c1041041,0x69a79e69a4463a7]:=by decide +kernel
theorem a21:Q 168 [0x21b0d90d924d24,0x213929f86e649572,0xb0dd0ab8c84dc66b,0xac9ae274d74321d4,0x6726274d0c8706b7,0xf9a68643a6865a08,0x20820820834d3cf2,0xafaacb5d430c6d0b,0xe2a142c30350a85,0x10d424daa142c38a,0x161c542858606a15,0xa21a8604d432109,0xa94ba14929c562a8,0x5469a9432446a524,0x41b77baddd444a04,0x1041041041041a69,0xe790990fe1967c38,0xc30c0e184870cb1e,0x195fca3e1c64bf24,0xf923e213c61c6119,0x8cc870c77c2719f0,0x9c23321c21384784,0xe181bbbbd6de7170,0x9c25ef2182082082,0x820d34f3c90dc85,0xe836836906d2495a,0xa18a295fa84371b7,0x64aeec89d42a3ee8,0x361b4a10dc6d5aa1,0xdc6e3a9451d2855,0xaa18ea4e86ddceb6,0x748269d75fba5b50,0xa852041041041041,0x8698656fcf240ff4,0x361b95786c361b0d,0x86c461bc4b72a794,0xfca5e51e1b8d86c3,0x61b8dc6c363b0dc6,0xe1ff3872dc65e18a,0x7c4fc361b8d86da6,0x1b8d96e10f0c0bdd,0xbeb5f76bad5c366d,0xf36b86e50f46f93f,0x9ce1c64ee332ef94,0x9c1041041069a64d,0xf267e79203fa4da4,0xda4936924e2713ad,0x261c4c97dd92b936,0x925bb643e8526d26,0xdb7136e24b7ad261,0x44db89c496f5a4c2,0x8975d9e4baebf743,0x689443ca1d682082,0x820820d348bc8b4,0x171fffb6db6dacda,0xcdace36e2c94e49f,0x6da03b59b631ece3,0x6c6c5b4076b36c1f,0xd955db1b1604ecd1,0xbed668df70f1db37,0xf1685ec8b8b2230,0x41041041a69e79d1,0xd05c7efec8643158,0xac85b90984c26491,0xdd2dc8fe46f21264,0x5f217644f1524b76,0xc87d2b158696c985,0xb26285b26131475d,0x8f14448208208208,0x20820d34f3c8fbfd]:=by decide +kernel
theorem a22:Q 176 [0x55549aacaaa,0xe22331cb1c56ab2a,0xb38ab32765561a4d,0x955aacaad598fb2a,0xc0fd979f82d91182,0xce6c82d96446c88d,0x911820820820d34f,0x3cf3cbec96e33358,0xcc763b1de26bc4d7,0x30f19c6e70e3be98,0xef1d9e26b69b4d57,0x7b198cde6ebbf1d9,0xbdc668b458208208,0x20d34f3c919fd146,0x62c229a3314d6339,0x87ca298c58466339,0x66629a83345218ba,0xea68ad394462cc5c,0xdc75559b88ad319c,0xc1de5ebb734d34c7,0x2820820820820d34,0xf3caac8bf6cb68ce,0x51d8b28b2eb2eb2c,0xc5ed358efd728ec5,0xdb4c51d8ee501da,0x2ca1b19da3301b4c,0x46ebb5562e368cc3,0x63bb75b612180da6,0xf275d78a28a28a08,0x20834d20834d3cf2,0x44ff61361199a6b1,0x9cc3c53453553551,0x99a3b19cc1e1359a,0x6b161198a8b85509,0xab89a3b146708cc5,0x65c233544708cc87,0xebaea3385a6f175,0xcf8ba9ac551ab88b,0x8820820e32ff041a,0x69e79c488e6b1db4,0xc772f71d8ef11de2,0x3b1d8ec77abe9e33,0xd735e26b1db4e5de,0xd3c4d673d58ccd6f,0xf5cba2c1041065c,0xfe820d34f3cc26b8,0xdbac534763316514,0x7768a68b03846633,0x14d160728b68a68b,0x30dcabc5b4b708b,0x2c269a69af075c79,0xa69a439410410410,0x41069a79e557ea86,0x18da161c542a150a,0x854b7d43026a14aa,0x15215248986d8a15,0x2a742936c552a854,0x69a9432246a5224e,0xbbfd249020820820,0x820820d34f3c84fd]:=by decide +kernel
theorem a23:Q 184 [0x4,0x26c233347708ccd1,0x4d54d54d1d8ce119,0x9b88b08b0aa6aa68,0xa3b8466a88e119ab,0x8c23321c3aebae30,0xd4dd80e2ea2aa282,0x820e334f041a69e,0x79c7dc7155e273c4,0x47888f175cac472b,0x9d7937d572d739e2,0x231188f111d38833,0x579ddcee623c4460,0xe33dfd1affe16235,0x588c155d2fb3988c,0x139f223065629af1,0x758a6b14662e22a2,0xc535ab88b89a6bc4,0x535c26b358a68a6b,0x145545161818a8b1,0x5509aa2cb09a69a6,0x8ededebf714d1551,0x41041041041069a7,0x9e712778a3bc5d62,0x9acd198b88acb14d,0x6688c5c4d35e229a,0xe114d669ac6628a2,0x8ed514584515509a,0xa2ca69a69a68edec,0xebef14d155141041,0x41041069a79e712,0x73c26b35c308b0ab,0x8a3384584d6a84d,0x584d628ce19a38a8,0xb84d6ae213c55c61,0xc487084c26ac31b7,0xafaf9c5545545041,0x41041041a69e79c,0x49ae68cc5c45658a,0x6b54462e309acd66,0x8a6b145545161818,0xa8b15509aa2cb09a,0x69a68edeaebdf14d,0x1551410410410410,0x69a79e71267c269a,0x6b1990cd499b0c30,0x8ce199f8ce66e438,0x426684cd21c3aeba,0xc2d319e4c87333dc,0xcf555eaabd7185a6,0x339c3bd3d7afaeb0,0xa4c8608208208208,0x34d3cf33b263c26b,0x35ccbc5c4535b2dd,0x629ad53588dd62e3,0x8a6b34d63314535,0xaa28b08a2aa13545,0x94d34d34d1dbd1d7,0x9e29a2aa28208208,0x20820d34f3ce24bf]:=by decide +kernel
theorem a24:R 192 2 (p [0x29ac77eb1,0x4d198cc51451daa2,0x9a29ae1198cc5145,0x545345358b0c0c54,0x58aa84d516584d34,0xd35eeec1f14d1551,0x41041041041069a7,0x9e71f4514162b22e,0x2c88c5c59398a68a,0xcb965bf28ac8ec53,0x59a033453d8acb4c,0x519b203d45654728,0xecd95951a8fa729c,0xcdc6519b2c820820,0x820d34d34f3cd8fd])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d2 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp11u2d2
namespace Cp11u2d1
def R:=l2 B p11u2d1 p11u2d2 194 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d1 i n:=d7 Cp11u2d2.safe ok
theorem a0:Q 0 [0x1dd,0xce1dc3cdfdc3d46e,0x1f93519bbb87cad4,0x6ebd19b79b39af9a,0xb9a79a3c1399fa8c,0xcde09da5ccbcc9cc,0x7cc5cc3cc1e09cbf,0xdddcbde09dc9cbbc,0xb9cb7cb5dc3f2793,0x18f70fd188fb8787,0xbe8d9dcb3d9dc104,0x1041069a79e4b1ca,0xfc09fd7af2b7c995,0x7e4fa6fde54e53e5,0x2e51e50e4fe4ee4d,0xe4ce4be4ae49e48e,0x47e46e45e44e43e3,0xf9321720f041041,0x41a692071ff01ff,0x4763b69b4da7931d,0xbada63b859ce1673,0x1f7698f7b4d91c76,0xeb698eef673198f3,0xc3bb6f8efd70ee3b,0x87fc5c2c77e172b6,0x9e4dc3f2793b1b4e,0x170b041041041a69,0xa69e79017f71c556,0xab399cc462311e32,0xb11baf175cac75c7,0x3c71c6fc6dc46231,0x1e22375e235e34f3,0xb19fb988e762375c,0xec65c63c61ec763c,0x9cadf6fb7db3bbef,0xe60820820834d3cf,0x2cdfeb378bf8ec66,0x33198cf263375b4c,0x66ab19aac66cae33,0x17719b238cfd6d31,0xddec5bd56338776d,0xf1dfae1dc773b617,0x9dc0c59e1793f9c2,0xf8cf26e1f9369d8f,0x272b85c2c1041041,0x69a69a79e633d76,0x8b45c2e66cb11b2c,0x46fb118af9cdd623,0x75b3b8abccc53c51,0xd16cb11bed167375,0xa2c4fdf1c4df4773,0x7d8979cdd6dee24f,0xa311f85bee167367,0x775fc9bee57f3041,0x41041a69e7900ff,0x60bc45d168b85a2d,0x462351e4c46eb398,0x8ce62367799887a8,0xd16a3e988dd6a311,0x9cd16eee20eeeef5,0xe8b72761771bed16,0xe1e1ff0bc9b8787b,0xc2df70b7dcafe608,0x20820834d3cf3cf3,0x5f01f25e1df19e1,0xcf05f2b66f95b37f,0xb2b0df0d70cf66f0,0xc70bf0b7958215e1,0x4e13e12e11e10e0f,0xfe83baec1be90670,0x417c15c13c11d9bd,0x7607fe81b8325e05,0xe04e03e02ecdfec6,0x7aed9bc18cfa403f,0xd82f80f66f0401f9]:=by decide +kernel
theorem a1:Q 8 [0x31c467,0x88cf111e223c535f,0x175e2eb75c2f8ccd,0x633c44623c5a7d23,0xe066b45a2f1c7175,0x9ad33cc7c95c6623,0x55e2eb19e4df673c,0x5d6cbf9820820820,0xd34f3c83ffb4d26b,0x759ad31c666b199a,0xd166bc4d789ad2fc,0x66dbe6b75a5ba579,0xafd6e3f99add6334,0xa749f45a4b9af1d9,0xe2d3e91f3344755a,0x3e2333bf31724f1,0xe7c4668b45820820,0x820820d34f3c83ba,0xef5733d5b4e1dda6,0x3bc9b4dd6f5f0bf8,0xb99b0bccd21f57ab,0x47f698ef27ab4777,0xaf46f46762f81cce,0x1df2687f8b7b781b,0x7b987923c3b8d3c3,0xbe2dc9deddfbe06e,0xb6f772765785f7c7,0x777041041041a690,0x41e7905ff6371b8d,0xfac67eb1d8cc76d3,0x9ddee763345f8dfa,0xd91d15c66eb8dc6c,0x76d3c5a279ad11de,0xddb7fe70bf1bf5ce,0xe571bf5c3be4d0fe,0x1fe1fe76e6e60e47,0xe3b9d8ec4dc41c10,0x41069a41069a79e4,0x15fd9daae76abc5a,0xadc6ab71cad56ebb,0x9aad0de77b342fbd,0xc13b17b8e57b3427,0x45aaf170fef6efde,0xf5e8b9dc1397fc3f,0xb8dc9e1ff2633f3b,0xd1b0ba2dd6c2ecee,0x820820834d3cf20,0x8209fecef673bf5a,0xadd78bbdb8d56e35,0x5dcd5683fb3f5aad,0xa5f1682ee340f71a,0xad1680eeee7ff3bf,0x5dccfde76e4ef6f0,0xfef6efdef5f7339f,0x7772f7c5dcd85ee6,0xe3041041e79041a6,0x9e79047f71c4d633,0x398cd162311e32bc,0x5d78bae570be6b35,0xc0c662311e38e2eb,0xc7d72b85f81ced17,0x739db4fcacb7c89e,0x16239de2ebb1e4df,0x6fbc5d6fbf982082,0x820d34f3cb37aec,0x104d63335b4f8ccf,0xbe0633458cf119e2,0x333e73df3d735fac,0x66eb819e7a2cd789,0xe3e2333bf3b73af3,0x5face9fe66b7276f,0x77379d9cfceda7e5,0x65ae43e3bf3b818b,0x3897a2c104104e5c,0xe3c1069a79e40ffd]:=by decide +kernel
theorem a2:Q 16 [0x35fa,0xcd698e336df359f7,0x88d9df17588fe78b,0xac66d3e6b5ef19b2,0xb9ad79c46cef8baf,0x195e2ebc5d72b19a,0xbba2cd78e389ae66,0x3355aaf1199f39b7,0x94b9cf11988c4608,0x20820820834d3cf3,0x2b0df5df5d75cf5c,0x767775adfbad6bd5,0xbd4bd47d41d3dd35,0xd2fd21d17d0dd07e,0x567be7ae6ce51e3e,0xf2b65715f6770410,0x41041a69e790d70c,0xf1d8cc663319e4c6,0x7eb6475b7698cd56,0x33558cd6be36dbed,0xbed37af1daaf1633,0x19eae373bc59ae06,0xd3c98ed69d572bc5,0xb938cdd703c9acfa,0xcb9af943b4c73c67,0x3399820820820820,0xd34f3c857fb1b75c,0x6dd71b8dac7c6e37,0xab8decd61d5fd5dd,0x5bd59d57e36eb557,0x54f54769735a9fa9,0xbbae36dbedbfab8d,0xa8becd37cd694e93,0xfab8decd05cd679e,0x6ae4fe3de38e2ee2,0x9e21e08208208208,0x34d3cf214fe8ec77,0xd369a2c763b1de4c,0x76eb39b8ce68b52f,0x69bd7eac77eb50f3,0x9b8c668b49747f1d,0x8ef27ab52742f71c,0xd1669e4eed31bf6,0x99cda5d8bdfbc66e,0xb99b2b8a3a8c1041,0x41069a69a79e427,0xfd1dbac77eb359ac,0x763b1d8ef135e26b,0x51f69b6f8edd6e3f,0x5fce17c76ebc6563,0xbf58ee36a2e3bf5a,0x87b8f6789ada6d3b,0xda078ccd668e4de3,0xb1b71da2d1608208,0x20820834d3cf212f,0xee38aaf139b8c46e,0x311caf17588f1507,0x55ecce6e371b93f4,0xc478a33e2e09dc62,0x395ecd3fc478c139,0x9fdec46d2f7bc988,0xef6cb5188dd67367,0x7041041041a69e79,0xa6908ff7175e2eb5,0x5ecce78b11e223c4,0x478a7bdedb7f1697,0x51a77e2eb11a73e2,0xebc5a6fb8f66e372,0x7e988f66c5e89ec5,0xeab119e3a8ccdce6,0x2316f1188c104104,0x1041069a79e421fd]:=by decide +kernel
theorem a3:R 24 4 (p [0x33647,0x35bac779335faf1f,0x99add78cacd698e6,0xbf5fac666b60f1d9,0xaf135e26b5ef19c6,0xd63c77d335e3b3c4,0xd7338daaf6788cce,0x1cadc7788cd168b0,0x41041041041a69e7,0x90eff467eb1dbada,0x7931dfad57f335ba,0xf1959acfbc666b60,0xf19e4f26d31db23a,0xacd789ad79c671b4,0x58ef1c5e26b698cd,0x577b198ccdfcabda,0x6ab19ccd16082082,0x820834d3cf21cfe,0x9afd78bac66dbf8b,0xad46c0f8baf195e2,0xeb359ac666b11e22,0x375caf1c5d633587,0x719adc78e26b99de,0xd56ab118cd466ee7,0x3118cc4623041041,0x41041a69e7995fb,0x8e2abc4e7888f1c5,0xd72b55abf9cf1118,0x8c47888dd78fad85,0xe7773b988f111baf,0x15ffd194fc2c46ab,0x11bad57937d9cc46,0xeb39fcc104104106,0x9a79e59bfd66f5f7])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d1 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R:=l2 B p11u2d0 p11u2d1 28 8
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j0 p11u2d0 i n:=d7 Cp11u2d1.safe ok
theorem a0:R 0 1 (p [0x193c6fe571af,0x97d97e6719e31c5f,0x8b715e29c4f89711,0xe21c3f8770de19c2,0xf85709e11c1f8370,0x5e09c0f81701e082,0x820834d3cf201fd])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d0 i=some t->¬c2 full b4 t:=by
 apply d6
 exact (s a0)
end Cp11u2d0
theorem close11u2:¬c2 full b4 (b7.s0 11 2):=Cp11u2d0.safe 0 _ (by decide +kernel)
end w2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14:Circuit:=⟨[⟨.or,[2,4]⟩,⟨.and,[2,4]⟩,⟨.and,[1,2]⟩,⟨.or,[3,7]⟩,⟨.and,[8,9]⟩,⟨.and,[3,6]⟩,⟨.or,[8,9]⟩,⟨.not,[0]⟩,⟨.or,[12,13]⟩,⟨.not,[10]⟩,⟨.and,[14,15]⟩,⟨.or,[0,11]⟩,⟨.or,[5,17]⟩,⟨.and,[16,18]⟩],19⟩
theorem upper14:HasCircuitSize 6 (fun x:Fin 6->Bool=>(4554616783274785408 : ℕ).testBit (tableIndex x)) 14 :=
 ⟨witness14,by simp [witness14,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_128108__k14
open PEqualNP.Outside.V_meta_128108__k14 in
theorem PEqualNP.Outside.V_meta_128108__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616783274785408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616783274785408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upper14, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := jm.b7.kd ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply w2.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply w2.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
