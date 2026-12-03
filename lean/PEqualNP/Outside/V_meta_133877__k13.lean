import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133877__k13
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
def j6 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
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
theorem d9 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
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
theorem j8 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j4]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j6 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j6 d out S i j):j6 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j8.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d9 dr,d9 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:l9 (j6 d out (x4 d a keep tail)) (x4 d a keep tail) k):l9 (j6 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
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
     exact j8.mpr (by simp [l3,hit,it])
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
       simpa [l3,d9 sp.1,d9 sq.1] using diff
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
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:l9 (j6 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):l9 (j6 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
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
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem l2.color {d out b S} (h:l2 d out b S):∃ k,l9 (j6 d out S) S k/\k+S.card<=b+2:=by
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
theorem d8 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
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
    · apply d8
      · intro x hx; exact d4 h x (g8 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=4933672496776323072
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
def d5 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fx {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d5 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d5,h,nc.1,nc.2]
def g0:=[false,true]
def m1 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m1 w t
theorem cd (w:Nat) (l:List Nat):m1 w l=f4 w l:=by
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
 m1 w (m4 a b ka kb l)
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
theorem m5 (d:Nat) (l:List Nat) (z:Nat):l1 d l z=d5 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l1,d5,h0,hd,cj]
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
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne;apply d8 _ hl;intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d4 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply d8 _ (ih (f3 hl) ht_ni);intro x hx
    cases bv hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem y0 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply d8 _ (ih (f3 hl))
    intro x hx;exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem z9 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r5 (y0 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m7 {d z:Nat} {l:List Nat} (h:d5 d l z=true):z∉l:=by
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
def f0 (ds:List (Nat×Nat)) (i:Nat) :=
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
theorem q4 {w r:Nat} {ws:List Nat} (hit:(f0 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f0,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y2 hit.1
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
theorem p6 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k1 (i,f0 (c7 ws) i) (j,f0 (c7 ws) j)=true):j6 full b4 ws.toFinset i j:=by
 let shared:=f0 (c7 ws) i&&&f0 (c7 ws) j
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
 | w :: ws=>(w,f0 ds w) :: h3 ds ws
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
theorem w7 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f0 ds w)∈h3 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cz {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q2 (h3 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k1 (i,f0 ds i) (j,f0 ds j)=true:=by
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
theorem d9 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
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
theorem j8 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j4]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j6 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j6 d out S i j):j6 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j8.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d9 dr,d9 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:q9 (j6 d out (x4 d a keep tail)) (y5 d out (x4 d a keep tail)) (x4 d a keep tail) k):q9 (j6 d out (t4 a tail)) (y5 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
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
     exact j8.mpr (by simp [l3,hit,it])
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
       simpa [l3,d9 sp.1,d9 sq.1] using diff
     · simpa [l3,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n4 an (gone i hi) sp,n4 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l3,d9 sp.1,d9 sq.1] using diff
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
def j2 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y6 {m i:Nat} {pos:Bool} (high:(j2 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j2,Nat.testBit_and,Nat.testBit_xor]
def q0 (w m:Nat) :=
 p1 (j2 m true) w||p1 (j2 m false) w
theorem bc {ws:List Nat} {w:Nat} (hit:q0 w (f0 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p1 (j2 (f0 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r1 pass;have a:=y6 hr;have b:=y6 hq;exact ⟨r,q,q4 a.1,q4 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q0 a.1 a.2&&q8x a rest&&g4 rest
theorem t3 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h3 ds vs)=true):(∀ i∈vs,q0 i (f0 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,f0 ds i) (j,f0 ds j)=true):=by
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
def m8:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m8 ps
theorem m6 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d6 i ds=m8 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d6,m8,hne,Bool.false_eq_true,ite_false]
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
 ∀ i∈c8 ws m,r.1|||d6 i r.2=d6 i (c7 ws):=by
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
   ∀ i∈c8 (w :: ws) m,r.1|||d6 i r.2=d6 i (c7 (w :: ws))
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
      subst i;simp only [d6,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y8] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m6 hni_r,m6 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d6,hbf,Bool.false_eq_true,ite_false];rw [t7,ih_ex i mi]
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
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d6,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d6 i r'.2=d|||d6 i (c7 ws)
     rw [cb r'.1 d,p7,ih_ex i mi]
def k6 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k6 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v3 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t5 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d6 p.1 ins=d6 p.1 ds),(k6 c5 out ins).1=m8 ins/\(k6 c5 out ins).2=h3 ds (ins.map Prod.fst):=by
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
  have hex_w:out|||m8 rest=d6 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d6,beq_self_eq_true,ite_true] at h0;rw [← m6 hni_r,h0]
  simp only [k6,m8,h3,List.map_cons]
  change (d|||(k6 c5 (out|||d) rest).1=d|||m8 rest) /\
   ((w,v3 (c5^^^(c5&&&(out|||(k6 c5 (out|||d) rest).1)))&&&full) :: (k6 c5 (out|||d) rest).2=(w,f0 ds w) :: h3 ds (rest.map Prod.fst))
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
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m9 nd hp mask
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
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m9 nd hp mask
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
   have cert:c4.g2 (s1 8 u).words 27 (s1 8 u).bin=true:=by
    change c4.g2 h4 27 8=true;decide +kernel
   exact c4.n1 cert ⟨b,u,by change b<=8; omega,by rfl,run⟩
 · have bound:=n0 (r:=32) (xs:=[40,42,59]) run (by decide +kernel)
   have two:d2 b4 32 [40,42,59]=2:=by decide +kernel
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
theorem dg (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n2 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l1 full ws (p8 full a.1) with
   | true=>x9 c4.b9 ws bin u ds a a (p8 full a.1) (b2 ws) x7
   | false=>[])++n2 c4.b9 ws bin u (b2 ws) ds rest =
   (if d5 full ws (b6 full a.1) then r0 ws bin u ds a a (b6 full a.1) r3 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else [])
  rw [dw,m5,dt,dc,ih]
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
    fn,m5,cy,dc]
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
      simp only [hal] at h0;rw [m5] at hal;exact j7 hord (m7 hal) t h0
   · cases hal:l1 full ws (r6 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m5] at hal;exact j7 hord (m7 hal) t h1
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
def j9 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l4 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l4 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l4 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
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
      match l4 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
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
 | w :: ws,acc=>m1 w (db ws acc)
def fq (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jj dict 5 (Nat.shiftRight code 9)
 ⟨db xs [],Nat.sub total u,u⟩
def j5 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:j5 bank start a) (y:j5 bank (start+a) b):j5 bank start (a+b):=by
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
def d7 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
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
def m3 (book:fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fc {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x1 c4.c5 syms bank next split ebits emask start len code=true):j5 bank start len:=by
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
theorem f2 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:m3 book bank next split ebits start len code=true):j5 bank start len :=
 fc later pass
theorem f1 {dict total n width pages} (safe:j5 (d7 dict total n width pages) 0 n):∀ i t,d7 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y3 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d7,h] at get
end g1
end jn
open jn jn.c3 jn.g1
namespace w3
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:fz:=⟨[],(N (N (f8 0x83 0xb3 0x14b 0 0 0 0 0) (f8 0x1b 0x109 0 0 0 0 0 0) (f8 0x1a49344 0x111 0 0 0 0 0 0) (f8 0x123 0x45 0 0 0 0 0 0) (f8 0x121 0x18b 0 0 0 0 0 0) (f8 0x1340080 0xcd 0 0 0 0 0 0) (f8 0x3ff9c34 0xbb 0 0 0 0 0 0) (f8 0xd3 0x1934c40 0 0 0 0 0 0)) (N (f8 0x23 0x37 0x20b 0 0 0 0 0) (f8 0xb 0x6b 0 0 0 0 0 0) (f8 0x53 0x181 0 0 0 0 0 0) (f8 0x4b 0x97 0 0 0 0 0 0) (f8 0x2f 0x1d34840 0 0 0 0 0 0) (f8 0x2b 0xcf 0 0 0 0 0 0) (f8 0x85 0xdb 0 0 0 0 0 0) (f8 0x17 0x1c51d34 0 0 0 0 0 0)) (N (f8 0x13 0x49 0x213 0 0 0 0 0) (f8 0x37d5d34 0xc1 0 0 0 0 0 0) (f8 0x33 0x35 0 0 0 0 0 0) (f8 0x203 0xe5 0 0 0 0 0 0) (f8 0x27 0x3baa880 0 0 0 0 0 0) (f8 0x3bacb3c 0x185 0 0 0 0 0 0) (f8 0x205 0xe9 0 0 0 0 0 0) (f8 0x3b 0x29b6c90 0 0 0 0 0 0)) (N (f8 0x43 0x11b 0x381 0 0 0 0 0) (f8 0xc3 0xe3 0 0 0 0 0 0) (f8 0x87 0xab 0 0 0 0 0 0) (f8 0x379c73c 0x29 0 0 0 0 0 0) (f8 0x113 0x59 0 0 0 0 0 0) (f8 0x3db68a8 0x1e59344 0 0 0 0 0 0) (f8 0x91 0x10d 0 0 0 0 0 0) (f8 0xe1 0x3be9a40 0 0 0 0 0 0)) (N (f8 0x3be9a48 0x6f 0x1a49354 0 0 0 0 0) (f8 0x7 0x3f 0 0 0 0 0 0) (f8 0x4f 0x133 0 0 0 0 0 0) (f8 0x10b 0x51 0 0 0 0 0 0) (f8 0x143 0x5f 0 0 0 0 0 0) (f8 0x8f 0x3bae984 0 0 0 0 0 0) (f8 0x3db6c90 0x147 0 0 0 0 0 0) (f8 0x39 0x9d 0 0 0 0 0 0)) (N (f8 0x103 0xa7 0x3be9840 0 0 0 0 0) (f8 0x63 0x25 0 0 0 0 0 0) (f8 0x47 0x2cb6984 0 0 0 0 0 0) (f8 0x141 0x71 0 0 0 0 0 0) (f8 0x5b 0x7b 0 0 0 0 0 0) (f8 0x2880040 0x15 0 0 0 0 0 0) (f8 0x1c1 0x161 0 0 0 0 0 0) (f8 0x38e9a48 0xaf 0 0 0 0 0 0)) (N (f8 0x3db6984 0x107 0 0 0 0 0 0) (f8 0xa3 0x209 0 0 0 0 0 0) (f8 0x8b 0x89 0 0 0 0 0 0) (f8 0x9b 0x145 0 0 0 0 0 0) (f8 0x183 0xa5 0 0 0 0 0 0) (f8 0x73 0x2d 0 0 0 0 0 0) (f8 0xa1 0x1a3 0 0 0 0 0 0) (f8 0x67 0xd7 0 0 0 0 0 0)) (N (f8 0xf 0xcb 0 0 0 0 0 0) (f8 0x93 0x57 0 0 0 0 0 0) (f8 0x1aeb8c0 0x3beb8c0 0 0 0 0 0 0) (f8 0x105 0x8d 0 0 0 0 0 0) (f8 0x281 0xc5 0 0 0 0 0 0) (f8 0xc7 0x95 0 0 0 0 0 0) (f8 0x1f 0x934c50 0 0 0 0 0 0) (f8 0x241 0x12b 0 0 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xff00ff00ff00ff 0xffffaaaaffffaaaa 0x57775fff57775fff 0xa8ffa8ffa8ffa8ff 0 0 0 0) (f8 0x5555ffff5555ffff 0x8888ffff8888ffff 0xf0f0f0f0f000f000 0xffffa000a000a000 0 0 0 0) (f8 0xff000000ff0000 0xaaff00ffaaff00ff 0x13ff13ff13ff13ff 0 0 0 0 0) (f8 0xaaaaaa00aaaaaa00 0x8888808088888080 0x8888800088888000 0 0 0 0 0) (f8 0x7777777777777777 0xffffff00ffffff 0xddddffffddddffff 0 0 0 0 0) (f8 0xff88ff88ff88ff88 0x3333ffff3333ffff 0xfccc0000fccc0000 0 0 0 0 0) (f8 0xffffffffa000a000 0x5500ff005500ff 0xffffffffaaaaaaaa 0 0 0 0 0) (f8 0xececececa0a0a0a0 0xf000a000f000a000 0x11ff11ff11ff11ff 0 0 0 0 0)) (N (f8 0xaaaa0000aaaa0000 0xffffccccffffcccc 0x5fff5fff5fff5fff 0xaaaa0a0aaaaa0a0a 0 0 0 0) (f8 0xffff0000ffff 0xec00ec00a000a000 0xf5fff5fff5fff5ff 0xffffa0a0ffffa000 0 0 0 0) (f8 0xaaaaa000aaaaa000 0xf0f0f000f0f0f000 0x5500550055005500 0 0 0 0 0) (f8 0xffffa000ffffa000 0xecececececececec 0x8888aaaa8888aaaa 0 0 0 0 0) (f8 0xaaaaa0a0aaaaa0a0 0x55555fff00000000 0xeccca000eccca000 0 0 0 0 0) (f8 0xffffffffaaaa0000 0x4444cccc4444cccc 0xfcccfcccf000f000 0 0 0 0 0) (f8 0xff000000ff 0xff0fff00ff0fff 0x55ff000055ff 0 0 0 0 0) (f8 0xff00ffffff00ffff 0xf0f00000f0f00000 0x44cc44cc44cc44cc 0 0 0 0 0)) (N (f8 0xa0a0a0a0a0a0a0a0 0xf0f0f0f0f0f0f0f 0xa080a000a080a000 0xaaaaa000a000a000 0 0 0 0) (f8 0xcccccccc00000000 0xeccceccca000a000 0xfa00f000fa00f000 0xffffaaaaffffaa00 0 0 0 0) (f8 0x3333333333333333 0xf0fff0fff0fff0ff 0x55555f5f55555fff 0 0 0 0 0) (f8 0xffffaa00ffffaa00 0xeeeecccceeeecccc 0xa0a00000a0a00000 0 0 0 0 0) (f8 0xffffffff 0x55ff5fff55ff5fff 0xee00ee00ee00ee00 0 0 0 0 0) (f8 0xff88ff00ff88ff00 0x557755ff557755ff 0xfcfcf0f0fcfcf0f0 0 0 0 0 0) (f8 0x5555ffff00000000 0x133313335fff5fff 0x5fff00005fff 0 0 0 0 0) (f8 0xffff5555ffff5555 0xfaaaf000faaaf000 0x5000f0005000f000 0 0 0 0 0)) (N (f8 0x8888888888888888 0x5500ff005500ff00 0xa0aaa0aaa0aaa0aa 0xccccc000ccccc000 0 0 0 0) (f8 0xffffffffffff0000 0xff00ff0000000000 0xffffa080ffffa080 0xfffff000f000f000 0 0 0 0) (f8 0xccffccffccffccff 0xff00f000ff00f000 0x5555777755557777 0 0 0 0 0) (f8 0xff00ff00ff0000 0xfafaf0f0fafaf0f0 0xa0a0a0a0a000a000 0 0 0 0 0) (f8 0x55555fff55555fff 0xaaaaaaaa00000000 0xeeccaa00eeccaa00 0 0 0 0 0) (f8 0xaa880000aa880000 0x5f5f5f5f5f5f5f5f 0xffa0ffa0ffa0ffa0 0 0 0 0 0) (f8 0xa888a888a888a888 0x13ff13ff5fff5fff 0xff55ff00ff55ff 0 0 0 0 0) (f8 0xffffffffffffff00 0xfcccf000fcccf000 0x5544ffcc5544ffcc 0 0 0 0 0)) (N (f8 0xffffff00ffffff00 0xaaaa8888aaaa8888 0xa0f0a0f0a0f0a0f0 0xff55ffffff55ffff 0 0 0 0) (f8 0xfffff000fffff000 0xa0a00000a0a0 0xffffaa88ffffaa88 0 0 0 0 0) (f8 0x5555555555555555 0xff00ffffffffff 0x55ff000055ff0000 0 0 0 0 0) (f8 0xccffccff00000000 0xffaaff00ffaaff00 0xa0ff0000a0ff0000 0 0 0 0 0) (f8 0x5577557755775577 0xeeeeeeeeeeeeeeee 0xf0a0f000f0a0f000 0 0 0 0 0) (f8 0xeccceccceccceccc 0x88ff88ff88ff88ff 0xffff0f0fffff0f0f 0 0 0 0 0) (f8 0xccffccff00ff0000 0x5050f0f05050f0f0 0xff5fff00ff5fff 0 0 0 0 0) (f8 0x55555f5f55555f5f 0xff00a000ff00a000 0x55555fff5fff5fff 0 0 0 0 0)) (N (f8 0xf000f000f000f000 0xffccff00ffccff00 0xaa000000aa000000 0xffaaffaaffaaffaa 0 0 0 0) (f8 0xcccc0000cccc0000 0xf0f00000f0f0 0xfffff0f0fffff000 0 0 0 0 0) (f8 0xcc00cc00cc00cc00 0x131313135f5f5f5f 0x55ffffff55ffffff 0 0 0 0 0) (f8 0xccffccff00ff00ff 0xffffa0a0ffffa0a0 0xa888a888a000a000 0 0 0 0 0) (f8 0x8888000088880000 0xf0f0a0a0f0f0a0a0 0xf0c0f000f0c0f000 0 0 0 0 0) (f8 0xffffffffff00ff00 0xa888a000a888a000 0xffff5577ffff5577 0 0 0 0 0) (f8 0x555555ff555555ff 0x55005f0055005f00 0x33303330fff0fff 0 0 0 0 0) (f8 0xaa00a000aa00a000 0xff00aa00ff00aa00 0x5577000055770000 0 0 0 0 0)) (N (f8 0xa000a000a000a000 0xffff000000000000 0xaaaaa0a0aaaaa000 0xffcca080ffcca080 0 0 0 0) (f8 0x55ff55ff55ff55ff 0xa0a0a000a0a0a000 0x5f005f005f005f 0 0 0 0 0) (f8 0xaa88aa88aa88aa88 0x5777577757775777 0x5700570057005700 0 0 0 0 0) (f8 0xffffffff00ff0000 0x8888880088888800 0xa8a8a0a0a8a8a0a0 0 0 0 0 0) (f8 0xfffff0f0fffff0f0 0xfcccfcccfcccfccc 0xf0f0a000f0f0a000 0 0 0 0 0) (f8 0x7700ff007700ff 0xeecceecceecceecc 0xffff5f5fffff5f5f 0 0 0 0 0) (f8 0xa080a080a080a080 0xaaffa0ffaaffa0ff 0x3ff0fff03ff0fff 0 0 0 0 0) (f8 0xcccccc00cccccc00 0xffff8888ffff8888 0x577757775fff5fff 0 0 0 0 0)) (N (f8 0xaa00aa00aa00aa00 0xcc00cc00cc00cc 0xeecccccceecccccc 0xffccaa88ffccaa88 0 0 0 0) (f8 0xa0ffa0ffa0ffa0ff 0xaa88aa00aa88aa00 0x5550fff05550fff 0 0 0 0 0) (f8 0xffccffccffccffcc 0x7777000077770000 0x5f005f005f005f00 0 0 0 0 0) (f8 0xaaaa0000aaaa 0xff000000ff000000 0xaaaaaaaaaa00aa00 0 0 0 0 0) (f8 0x77007700770077 0xfff0fff0fff0fff 0xfc00f000fc00f000 0 0 0 0 0) (f8 0x5577ffff5577ffff 0xffffffffaaaaa000 0xffffffffa0ff0000 0 0 0 0 0) (f8 0xaaffaaffaaffaaff 0xec00ec00ec00ec00 0x5ff0fff05ff0fff 0 0 0 0 0) (f8 0xffcc0000ffcc0000 0xfff00000fff 0xa0f5a0ffa0f5a0ff 0 0 0 0 0)))
def p9u3d0:=d7 E 12 1 9 (L 0x1fb)
def p9u3d1:=d7 E 11 17 16 (N (q [0x1dfb05fb0ddb11fb,0x7db09fb46fa15fa,0x157a03fa03ba87da,0x27fa27ea2bfa2bf2]) (L 0xbfb) Z Z Z Z Z Z)
def p9u3d2:=d7 E 10 95 24 (N (q [0x2027ea0c27ca142b,0xfa082bf20077fa18,0x2bda202bf20c2bd2,0x102bf25415f95403,0xf9142bf2382bf2ec,0x2bf2182bd25403f1]) (q [0x3887da0887da015b,0xda2087da1087da14,0x27fa3827ea0827fa,0x1827da2027fa0c27,0xda1027ea4c03f914,0x27ea0827ea1827ca]) (q [0x23fa18039a2003,0xba0c03da1003fa04,0x15f90415793803ba,0x803ba0423ba0c03,0x9a1003ba0415b904,0x15390003f91487da]) (q [0x2015fa0075fa0c15,0xda009dda1015fa00,0x41fa18155a20157a,0xe8157a0c155a289d,0x5a10157a28417a14,0x3ba3803fa0803fa]) (q [0x1409fb1809db2009,0xf30c09d30043fa14,0x46fa3846fa0846fa,0x1846da2046fa0c46,0xda1046fa14157a38,0x157a08157a1815da]) (q [0x65fa00d3,0xfa14057b0013fa00,0x1bdb181ddb1805db,0xd1da0811f30037,0xfb001ffa1407db08,0x7d3000fdb00d9da]) Z Z)
def p9u3d3:=d7 E 9 198 33 (N (N (q [0x182a,0xaec800004fe420a,0x807e200ec03f9182,0xa01cc901500ec430,0xa807a2205403f100,0xffc8a3b0adc80,0x6857a430382bd2e,0xc0c15e91c1500fc7,0xb0a807e230540391]) (q [0x806,0xaa900070576801d,0xfb42810157a0c0,0x80ae900042776800,0x127f4008415f900,0xa20bd0006107680,0x137b4001041f20,0xe0aad740305568,0x60202ab440101572]) Z Z Z Z Z Z) (N (q [0x1406,0x13e5040309f08003,0x84f94005465f9140,0x415b900051dde800,0x6857b430082bd200,0x7606ed001b0afc85,0x1857a4001c2bd21,0x40815f9003b027c8,0x602057a428541579]) (q [0x36,0x237d0a0311b68201,0x88da4001c46da140,0x8237d0c0411b6880,0x208de4181046d200,0x1a0aad0c0e055686,0x102ab4102015720,0x360abd000f057e4,0x1d00af4280c155a]) Z Z Z Z Z Z) (N (q [0x806,0x13e9000709f68502,0x4fd4301027ca200,0x813f1060409f0850,0x980772104c03f918,0x2601cc901300ee43,0x9807b22808276a0,0x1a13e50c0209f28,0x20404fc4006c27ea]) (q [0x8,0x32fd000434768002,0x3fe4280c09d3000,0xe04e980043674800,0x2887f40000b1fa00,0xc21ed000810fc80,0x1887a42808467a0,0x1a236d0c0e11b68,0x60108db4102046f2]) Z Z Z Z Z Z) (N (q [0x10,0x1dc800300f64002,0x7f22808875a000,0xc2ed040821f4800,0xd90fb4281087da01,0x5a04ed100421f485,0x104ef4002427f90,0x1a13ed0c0e09f28,0x784ff2280c27da]) (q [0x1a,0x2ad800604f68007,0x1a3b40008d1da001,0x9f90000597e800,0x103fe4000c65da00,0x609e9000203f4c0,0x6bb6000105da0,0xa6ced000236748,0x2bfb4000131da]) Z Z Z Z Z Z) (N (q [0xc08,0x1c91c01054e4200,0x82a72084415390c0,0x20acc80012766440,0x82b72000441b90c,0x20a8c820a274644,0x82a72082841390,0x414329c800e00fe4,0x1007f200180399]) (q [0x10caf40014137a0,0x12ed80000974c,0x203b40018d3da]) Z Z Z Z Z Z) (q [0xc02,0xaec8801057e4000,0x883f230041519200,0x20a9cf401054e430,0x82ab22004157904,0x1420bc806900ee40,0x4807721004233a0,0x7401dc840300e48,0x300847340040039a]) (q [0x1406,0x1cd040300f48001,0x847b4001c039a000,0x10ed0a0400ee860,0x200734401003b20c,0x801e9002100fe45,0x82a72700415790,0x8020abc8011055e4,0x60082b32400415b9]) (q [0xc08,0xaa9080a27568024,0x82af43028415a007,0x420bd000a26d6840,0x5082e401a403f914,0x4019d000900fe40,0x1046f40034039a1,0x81c01cd0c0200e68,0x20400764006c03ba]))
def p9u3d4:=d7 E 8 160 42 (N (N (q [0x1a0a,0xf4800205465f1000,0xa3b025c800685415,0x5900000504de4000,0x1813d918041500e,0x4401d8180399000e,0x1500e440000402bd,0x118081500e440000,0x81ff100000407fc,0x40068ec2b52181c1,0x500e47b030540391]) (q [0x2107,0xfc400280c43d2000,0x32c74800001c43,0xd200001211b68000,0x4846d2001a02119,0x6800101c46d20000,0x1a11b6850181046d,0x2000e0411b480000,0x48155a0000120554,0x800101c155200001,0xa0556801d0080752]) Z Z Z Z Z Z) (N (q [0x14041300,0xce400484c03f8001,0xa1300e6450184c03,0x9908061300f44003,0x84c039900001209f,0x2800004827c2001a,0x209d2800101c27c,0x200001a09f280010,0x5465710000120af4,0x800005501d9001a0,0x20ad48000034775a]) (q [0x919,0x5e400000049da000,0x121274800000049,0xd200000240568000,0x34135a000009347,0x6400001c13d20000,0x59f6800000905d,0x20000024c7480018,0x1065d20000044174,0x8002810d9d20000a,0xf0274800008465f9]) Z Z Z Z Z Z) (q [0xc020a19,0x4644008286539000,0x220194e400303803,0x99000c0200e64001,0x2003b100040300f,0x4400001c03990000,0x8764003010039,0x900100400ec40018,0x1003d1000a0909de,0x400182427d114060,0x409f0800381027c2]) (q [0x740300,0xe640010400392080,0x6010544430084415,0x1900200105664302,0x41591000801276,0x6400084441390000,0x126e6400200441b,0x1002001054643020,0x4151110020a2746,0x4024804153900020,0xa26c644008284131]) (q [0xc0110,0x66400200441f1000,0xe0105467a0180415,0x1900001005564602,0x41519200801054,0xc430200415510092,0x1055e4600828411,0x9007401104e44008,0x28417100120108ce,0x401d008033900060,0x900e442018042312]) (q [0x62100,0xf440068041519181,0xc010546460100415,0x19081001054c400d,0x8041539140601054,0x6420180415510006,0x1105564003804159,0x9000010057645020,0x415390c08010574,0x400012403f900420,0x1057e00028044139]) (q [0x1200,0xe480031a40399001,0xa0200c6800302403,0x9900100900ec4001,0x82403d100040308d,0x4800101c03920000,0x1a00e6800000821d,0x214060400e480038,0x100392000a2100ee,0x400016003f9000c2,0x100e6400408403b1]) (q [0x14060405,0x54800000c93d2000,0xa21055e400188415,0xd100002127764000,0x34415a000a04105,0xc80000109bd20000,0x21107c4003810155,0x2000649055480001,0x60157900080a26d4,0x8002824033900000,0x908de4000048039a]))
def p9u3d5:=d7 E 7 44 48 (N (q [0x304804231103a0,0x100c031100008024,0x391002080041511,0x20049b910032,0x4804151100400828,0x9b11604008286511,0x40088065310000,0x101c039100000008,0x21d1000038100391,0x50484c03380030,0x484c03d000000000,0x49d9000000341359]) (q [0x388403910000,0x9004151900009004,0x1511002038041511,0xd00415190000,0x10401551a0302004,0x15110000192403d1,0x51080415380031,0x80415d000006804,0x4119005020044131,0x1080441f00070,0x2004151100324804,0x15510002c0041578]) (q [0x4849d10000,0x188465d100501884,0x1551000028844171,0x849bd10000,0x1960155100006824,0x319000018242351,0x382403910000,0x4013d100501884,0x3910000196003d1]) Z Z Z Z Z)
def p9u3d6:=d7 E 6 3 48 (q [0xa031,0x804151000510804,0x41300032c0041550])
def p10u2d0:=d7 E 12 1 9 (L 0x1fa)
def p10u2d1:=d7 E 11 26 17 (N (q [0x27ed,0x77e90bf405fa41f,0xd037e81bb42dfa18,0xfd047eb1bf407fa0,0x3ed027e997f403f9]) (q [0x11ff419fa4c,0xfd177e82ff4c9fab,0x1fd307e817f4f5fa]) Z Z Z Z Z Z)
def p10u2d2:=d7 E 10 173 26 (N (N (q [0x108fe41,0x803d90600ee41803,0x991600fe46003f90,0x800fe42003b90300,0xfe40c03d95300f64,0x1003f96500fe4049,0x1f91400fe4e003f9]) (q [0xab077680,0x8bfa0c015e93005,0xfa2e017e82c05fa2,0xa013e98005fa0501,0x7e814057a2701768,0x3805fa02437e9740,0x5fa002efe97005da]) Z Z Z Z Z Z) (N (q [0x3027c80,0xc09da030274814cb,0xfa0632f680147fa4,0x700fe43003f90b00,0xfe59003f90500fe4,0x9c03d90e00fe5080,0x3f90200fe50403f9]) (q [0x51ffe81,0x47fea050cfe81433,0xf2000cfe80033f20,0x2a7680045da0011,0x748144fda2e077e8,0x2c1dea05077e89c1,0xdda46077e8008dfa]) Z Z Z Z Z Z) (N (q [0xb027a98,0x9fa05027e9e809,0xfa27027680809fa4,0x1027c8004dfa7f02,0x7e81809fa0602768,0x5809ea08027e8200,0x9f229027e80053fa]) (q [0x3098,0xfa002afe40113da0,0x507e83016fa2e05,0xbe83162fa0030fe4,0x79fa0505fe814c,0x9fa052976800a5da]) Z Z Z Z Z Z) (q [0x501f683,0x807da4201f680807,0xda0201f480d37da0,0x2f7685807da1801,0xf682007da0303f68,0xfdaac01f69680,0x7da0c027e8b809fa]) (q [0x18047e82,0xfda6f047e8201f,0xf90007fe41407fa7,0xa01f680807f20601,0xf68000ffa4701f68,0x3007da4c01f68b80,0x7da0b01f698007da]) (q [0xbfe80,0x2ff218037691c11,0xfa0c047e82c11fa0,0x5047e89c11da0e04,0x7e90811fa02047e8,0x811f21b047e8003,0x7fa06047685811fa]) (q [0xd037680,0x1bda0607769080d,0xda0601769040dda6,0x703768180fda050b,0x7e8382dea16017e8,0x182dda00207e8143,0x1fa18017e90431fa]) (q [0x2137e96,0xc05fa0204fe40013,0xf9003f7e800cdda0,0x520fe90405f20006,0xfe8181dfa06017e9,0x1c0dda0c03768181,0x7da0632768140dda]))
def p10u2d3:=d7 E 9 510 35 (N (N (q [0x300923b2001,0xd00be4501c01f48a,0x803f9000a047f2,0xc1400e64501001d,0xc8a00c03d9140200,0x7d2700200fc41870,0x1cc8002003b9004,0x2807b200531c764e,0x801f88005071f9]) (q [0x2e7f2000,0xe7e43016017c80,0x3df9000c807f2,0x1900fc400a801c,0xc8008803d9001100,0x7a2160e00fa49c1c,0x1eca303803b9002,0x300773560e00f640,0x8a01fc860080379]) (q [0x2e80fb4000,0x304f64300403a926,0x807d22e0100fa4,0x160201f48a804036,0x93000807d2050100,0xfa40a0201d483804,0x3e90121807d25d0,0x100fa40403137496,0xc0403e90008805d2]) (q [0x4bb4000,0x974818160ee500,0x341dda003e03bb4,0x3e768000c45e,0xd06018055a060580,0xbb4540601368140c,0x2ad0003405da0d0,0x300ab4000d015680,0xf602ed00000f7da]) Z Z Z Z) (N (q [0x602007720c0,0x400e64580801f484,0x1003f1080200772,0x100400ec40c0801f,0x88181003d9030200,0x7a2a60400f6400da,0x4fc831940399005,0x1807720401247e41,0x80248cc8400491b9]) (q [0x1480fb4180,0x302748b80604e905,0x80c09c26001813a4,0xa03027480d3604e,0x90017809d2000189,0xba4fe03027485806,0x4e10181c09d2000,0x3813a45203027496,0x80604e100034cbda]) (q [0xc0580db45c0,0xb01b68000039ed00,0xcc3d9001e00fb4,0xa0b01f68147e03e,0xd028fc07ca050c80,0xfa4001901f48000a,0x4fed000009fda050,0x700fb4004601f680,0x8a03e902808075a]) (q [0x4bf4000,0x97c8001a02bd00,0x1813f90000333b4,0x180605b680000aae,0xd0001833da000306,0x7a4000609768000c,0x12e90003417da000,0x6993b4000d627680,0x1a12ed0003425d2]) Z Z Z Z) (N (q [0x8007b2000,0x87654c1c01eca9,0x80803d9000300732,0xa60800e64010801e,0xc8601003f90b0200,0x7d20a0400fe49c08,0x1ec8101003f9001,0x3007f2fe0400fe41,0x211fc8301003d9]) (q [0x290301334520,0x8026c8000828fc80,0x1453ba001480bf4,0x2903668005208d,0xd0000051f9050181,0x3e4f403027481806,0x4e90001c09f2050,0x1813b40403027482,0x604e90001c09da]) (q [0x2103ff2000,0x207fe400040ff880,0x3d2bf9000303fb2,0x1607fe400300ff,0xc802281fd90007ae,0xbf2000d01f681804,0x3e9000080ff2000,0x6bf4184c01b680,0x655ec8000139da]) (q [0xcdf2006,0x4fe4000a09fc80,0x1413790013827b2,0xe04fe4001244f,0xc8031413f900049d,0x7b20009357e40142,0x9fc8000169f9000,0x6ff40005337680,0xfc02f90019805d2]) Z Z Z Z) (N (q [0xb01807b20a0,0x300f64380601eca1,0xc03d90201807b2,0x40300f4400bc01e,0xc8180423d9160180,0x7b2300300f642006,0x1cc8001c03d9030,0x380732000700e656,0x80601ec8004007d9]) (q [0x50b013d40c1,0x60272800080ffc86,0x2009f20b04013c4,0xa08027c89c1004e,0x90006c09f2000409,0xbe40c08027485810,0x4f10401c09d2000,0xb823e4100407fc40,0x80ff8828a409ba]) (q [0x1801023e4001,0xb0c7e8081007e900,0x6c0fda000d023b4,0x6f03f6808100ff,0x88006c1ff9000383,0xfb2006f07fe4008e,0xffc800301ff9000,0x583ff2000507fe40,0x4e0fec800381ff9]) (q [0x1580b740a5,0xb015e80054097c80,0x866f90501026f2,0x8604fe400ba09f,0xc8000889f9002e02,0x7b2002604fe400b6,0x9fc800301379002,0x6027f2002e04fe40,0x1609fc8002466f9]) Z Z Z Z) (N (q [0xb04007724e0,0x800e64381001dca1,0x2003b9020400772,0x40800ec46c1001d,0xc8400423b9080380,0x732de0800ee40806,0x1f88300c0399000,0x3807720000087e51,0xc0601ec8600c03d9]) (q [0x2a013b4002,0x202748144e04ed02,0x808097a0002027f2,0x7e027c800cc04e,0x90290409f2000289,0xbf41806027681816,0x4e50281809da000,0x6813b48206027480,0xc26ed0301c09d2]) (q [0xc80be4040,0x804fc4003208f90d,0x8081172000d82ff4,0x1b53f680000a7e,0xd0006c33f2001386,0xfb4001b017c80036,0x2bd0003411da060,0x1023a4001b037685,0x80408f90006c2dfa]) (q [0x51f80ad40a1,0x9015c800a802ed02,0x89c055a050700af4,0x46017e8011002f,0x5000092df9000280,0xaf400a5017680004,0x71fc80000e3f9052,0xe00ab4008b017681,0x40426bd000ac05fa]) Z Z Z Z) (N (q [0x1601007f20c1,0x600e64008001fc82,0x86003b91801007f2,0x1700fe4002e01f,0x88c0180399050400,0x772040800fc40036,0x1fc830200399160,0x400772300800ee51,0xc1001dc8602003b9]) (q [0x1681f95580,0x201f4800068fec82,0x96807da5a0100fa4,0x7801f6800b407e,0xd0602c08ea2e0581,0x1d4000430fe40078,0x4fd0282c09ea052,0x9013b40a3f027a81,0x43204f900014bffa]) (q [0x2001bb4000,0xd0c768600c02ed00,0x182fda000305fa4,0x180b043e800003ee,0xd0000149fa002282,0x3e4000804fe43004,0x8b90580811f22a0,0x1021e40a02045c89,0xc0408e92e00811d2]) (q [0x5403bb4000,0xe4ff48000094fc86,0x130047a0001157f2,0x8901768014002f,0x90602c047a2e0580,0x9f4000230fe400a4,0x2ed000f0057a050,0x580af45405011e81,0x4a402ad028fc057a]) Z Z Z Z) (N (q [0x601007b20c0,0xe00ee4180401dca3,0x81803990c0300732,0xc0b00e6418c801c,0xc868180399060700,0x732840600e641804,0x1cca08180399060,0x84732ce0600e641,0x80e01cc8705803e9]) (q [0x20181fa4001,0xa01f68008e07ed00,0x300fda000581fb4,0x3103b68000a07e,0xd000380fda002101,0xfb4000203f680004,0x7e9000680fda000,0x6bb4001603f680,0x3007ed000b40fda]) (q [0x60705b940c1,0x601768000a40bd02,0x860057a000c027f2,0x647e8000a17f,0xd000082ff200000b,0x3f4000012fe4000a,0x17f90005c59f2004,0x685fe400171bf480,0x2e25f8800004bf1]) (q [0xf7b2002,0x21f748004459e900,0x887bd10000037b4,0x270cf68004e19e,0x90001445da000288,0xba45c0b073a800a4,0xeed001501dda000,0x708ba400a6077680,0x50fd00000a1f2]) Z Z Z Z) (N (q [0xb01007f2540,0x200be4140401bc93,0x80803d90e01007f2,0xb80200f64084c01f,0xcad80803f9002880,0xbf2007e00ee400cc,0x1ec8007c02f9020,0x846f20a0600e640,0x1a01ec8303803d9]) (q [0x201827a2000,0x3ef68000a5eed00,0x17805d2050b00fb4,0x2c0201f48008003e,0xd0286007da180100,0xfa4005e0c768002e,0x3e90102007d2000,0xd80fb4000003f680,0x60fec800c406da]) (q [0x601027b2000,0x604f64000079ed00,0x3483da410300ba4,0xa903768001a67e,0xd0001869da00030d,0x3a4000d03f681804,0x7e9000680dda003,0x381fb40a16015e80,0x2c09fc800342dda]) (q [0x18557c80,0x11dda000032ff4,0x3c05be8147e5ff,0x5000146df9002906,0x7a40a1927f481432,0x5ff9028646df1000,0xdbf2001927f480,0x3236f880000e5d9]) Z Z Z Z))
def p10u2d4:=d7 E 8 584 43 (N (N (q [0x1402047d21,0x8280400e24a02008,0x1d0940181003c10,0xc380100722000408,0xec400090a01e88,0x1c039900531c,0xba200000008764,0x30e00801c8800401,0x3b1008502007a2,0x2838017c400182,0x838cc800a0e009e1]) (q [0xf00fb20,0x320300f44011806,0x1cc802280c03d11,0x80201806a22c0403,0xf4550080601688,0x50100c03511c0201,0x807a208062600f46,0xd8080601e8801100,0x803d100510100fa2,0x7d00e64007c0,0x6016c82018042351]) (q [0x180b0181184b,0x8160302308000c08,0x61e8801e00c09d20,0xa0b0181384147e03,0x270800149e04e90,0x280cbfd200003e,0x813a4000a5e02748,0x140626e9050b00,0xc09c2000c03813a4,0x16070270800c40,0xe0469000281c09d2]) (q [0xa3f0197f840,0x5001f48000006,0x71ec800000c66d90,0x501826b2309802,0x194800080655e88,0x939d2180b01,0xca4b8160201b48,0x7202e9000100,0xcc3d154050100ca4,0x8c0201f4802200,0x403e1000100d2dd1]) (q [0x51f826d20,0xa1904dc40000a8,0x9ec800289c13590,0x507026f2000046,0x4fe400000a09bc8,0x2824eb59000504,0x9aaf2000044357e4,0xea6aec8002a8,0x4137900004d027e2,0x127e400002,0x44fe9000004849f1]) Z Z Z) (N (q [0xe845f20,0x1f0a3e4005004,0x11bc800307402990,0xc140700712182802,0xe6400182811cc8,0xe82002b9280204,0x76200280808ee4,0x7406016c940100,0xc03d1001401847b2,0x280700e6400002,0x810ec800e81002e9]) (q [0x5101023620,0x320800ec4d80810,0x198800f82002b90,0x4080084662081007,0xe44006c0e01cc8,0xd0200399006f03,0x8073218040300e44,0x80e01d8800000,0x821f100000304332,0x30e764602c0,0x6016c80000e403d9]) (q [0x8020a3620,0xa29014e8000052,0x9fc8000034539a0,0x28a372000002,0x147e400000c28cc8,0x2051b90a0201,0x812a400060404f44,0xe04e9000181,0x1fd100051480f34,0x520201f4800005,0x207cd000000c51d9]) (q [0x270103fa20,0xb80207f4400081e,0x95b880000341fd90,0x60103fa2002c02,0x7fc40060040ff88,0x450081fd1000c01,0x955b200000065768,0x18396d00000b,0x872da00000012bb4,0x2b76400f01,0x6036d000001473da]) (q [0x45827b20,0xa2604de4000056,0x9fc80000ac13b90,0x13113f2000a5b,0x4de4003098093c8,0x22413d9000c05,0x824f2005c0b04be4,0xa409ec80000f,0x1379000505826f2,0xa09199e40014a,0x409ac80028fc1379]) Z Z Z) (N (q [0x60702007220,0xe0400e44004008,0x1e8800004009d10,0x602007334c1004,0xe4402100801e88,0x31b40999000836,0x8136200066d02744,0x30080248cc820400,0x491b1040300923a2,0xe012466400741,0xc0174800e80802f9]) (q [0xc0204007220,0x360600e64b00810,0x1d8980102003b10,0x1b0c00772000008,0xe6e4602c10015c8,0x7811b900001f,0x7320000a400ee4,0x1141001d88c0102,0x33116020400762,0xa8040800ac538081,0x1c8dc010200391]) (q [0x1b05813c40,0x36160278800002e,0x7e900000204bf10,0x70203fa2000017,0x7fc40030080ff88,0x58101fe1000502,0x3fe2004e0407f44,0x4c0ff8800301,0x1fd100160203fc2,0x1140407f4400140,0x828dc80030105199]) (q [0x204113620,0x1904fc4000036,0x9bc800680811520,0x1b0101ea4003402,0x4548006c040fb88,0x101c1fd100000d,0x3fb200180b07be4,0x320ff8800011,0x41ff1000c0103ee2,0x160207fc400a80,0x40f7880028081f71]) (q [0x72dfb20,0x18022a9e400011c,0x2ad001e02c047a0,0x5010dae2000002,0x39764000004b8ec8,0x85ff9000515,0x80a7400560217ee4,0x42fdc801501,0x41279000044027d2,0x5d19be400014,0xa09ec80029701359]) Z Z Z) (N (q [0x100400847622,0xe0400e44005c10,0x1d8860181003910,0x70200762080604,0xf44400c0801c88,0x38100399180302,0x7a22c060400f04,0x280c0801e8800189,0x803d1fe0302007a2,0xc080108f44b00c0,0x801e0800381003d1]) (q [0x520006721,0x4300200ce400142e,0x1dc800105c03f10,0x16007f2000a17,0xec4005c5801f88,0x4685c03f100171b,0x807a200800600e64,0x343001cc980300,0x8039900060b80732,0xc1700e4428081,0x19880068200399]) (q [0x780100fa40,0x348f6400f016,0x47500028106df10,0x21cbb2000004,0x1ef4400144404e90,0x28101379000533,0x13a4300c0b02328,0x341604e5000004,0x809d200003c813a4,0x1a1602728602c1,0x47100000f809d2]) (q [0x2897e20,0x255f7c400015c,0x25f8800009525f10,0xd0c00ab4003006,0x4f6400000c25ec8,0x342fd200060b,0x897a200000612f44,0x63ec800002,0x66f9180b01020e4,0x21b7c400a81,0x978800102066f1]) (q [0x1f167a40,0x223b7440000b2,0x3de8800009c6dd90,0xc84ba4004e19,0x1b74400003222e90,0x147bd9000011,0x4ba4000a222cf48,0x14443de8800003,0x8e5d90000001aff2,0x5041f480000a,0x6bf88000000d7f1]) Z Z Z) (N (q [0x1f02005f21,0x40c0400e64003408,0x1ec8c0301003990,0xc0b0200712000c26,0xe6430100211cc8,0x60381003910c1602,0x71214100400ec4,0x30200801c8960401,0x3a118080200762,0x2c100400e8538200,0x801c8800409803b1]) (q [0xc0b0100732a,0x80c0200a64681804,0x18c80001e403990,0x1f0300532180401,0x8c6402a40c01cc8,0x699c039900061a,0x732000c3400e44,0x340e01cc860101,0xc0391001a0300732,0xce0700e6430382,0xc01c4860b0080399]) (q [0xd02fb40,0x1a09748000000,0x12ed000000025d20,0xd00ba400001a,0x156800580407e90,0x682dda001801,0x1fa400001a0c768,0x622d6d00000c,0x45aca002d0101f84,0x1a16f2800b46,0x807e1000100d1fd1]) (q [0x2f3f20,0xa020bdc800002e,0x9f88000014597a0,0xc3f2000005,0x12fe400000425f88,0x285c597200000b,0x8c3e2000a171bf48,0x5837e9000023,0x2fd200050b897e2,0x2c12fc400011,0xa25f880000dc4bd1]) (q [0x21fb400000043f48,0x149e5fe9000297,0xc6df100000d067a4,0x3b76400003,0x422e90000088c7d1]) Z Z Z) (N (q [0x21043b20,0x208764000004,0x10e880000413bd90,0xc043b2000008,0x866400002007cc8,0x30380399000601,0x7334c040800e44,0x90801e8800001,0x39f9180b02005d2,0x1e027a401500,0x801cc801101003d1]) (q [0x60c807220,0x1200f64000024,0x1e8850300803190,0xd01006b2000006,0xe664601816014c8,0x2a80399000003,0x7b32000c1200e64,0x182401c8860583,0x80389007c0700732,0x7c00e6400188,0xa01cc8c030080319]) (q [0xc0581db40,0x25f68000032,0x7e9000000145da0,0x2281fa4000007,0x4f6400300407a90,0x58080fd2002a01,0x1da400620203b48,0x140407a9000004,0x805d2000203827a2,0x310d36800002,0x407e9000d0080f52]) (q [0x6048cdb20,0x619b6400140c,0x9ac800003413d90,0xd03026b200000d,0x4d64000012bbec8,0x1e405d2000003,0x15fb200000d1a748,0x186857e8800001,0x8afd1000d0101ea4,0xa1604de400182,0xc09ec80028601379]) Z Z Z Z) (N (q [0xe03807320,0x840700e6400080e,0x1cc800101c03910,0x1a0380732000e01,0x8e6400b40e01cc8,0x1681c0389b40201,0x807a200f00300e64,0x1680e01cc800104,0x7d1000208007a2,0x1008f6400001,0x810ec800001421d9]) (q [0xe11007a20,0x14c0e00e640000a0,0x1dc800014003b10,0xa80700732001c9f,0xf440000041cbc8,0xc05808027900000f,0xbf200a80200e64,0x1180401dc804580,0x80399002b0100772,0x51137e4007c0,0x4013c80030640399]) (q [0x2d7b20,0x5e0cf480000fa,0x2e9050b00807520,0x52000eb4143002,0x1d48000000c7ed0,0x285c07d2000016,0xfa400000312f44,0x407e9000000,0x35da00020183fa2,0x620201b4800002,0x403e9000000193da]) (q [0x9093a20,0x37768000000,0x6ee9000001929d91,0x80605808b400540d,0x116800342402a90,0x34055a000001,0x243b200000048764,0xa80c096c800300,0x866d9000d01026b2,0x7b04f6400300,0xc09ac800302c13d9]) Z Z Z Z) (N (q [0x2c0201807a20,0x800300f64286006,0x1cc980100c03d10,0x1701807a2081003,0xe4400140e01cc8,0x101c03d100000d,0x7b2002c0700e64,0x600e01cc820181,0xc039100470380732,0x180700e64002c0,0xe01cc801881c0299]) (q [0xd013a40,0x71374800580e,0x4e100000d00fd20,0xa290181324005207,0x2648000c0828e88,0x2c38f9000006,0x79f200324f00f44,0x77ec80110f,0x8039100222c807a2,0x771174400003,0xc0ef4802a0380399]) (q [0x113fa40,0x40338f44280806,0x26a9001580807d20,0x2b0100f2414b602,0x1d4800144402a90,0x87dd2000001,0xf7a200540304b44,0x8063368850100,0xc1351005d01827a2,0x40322744000c4,0xc09e8800008813d1]) (q [0x6826f20,0x61f68000000,0x9eed00000016dd90,0x30dbb2000c19,0x1b74400000c24ec8,0x304849d1000006,0x893b2001a1212744,0xe0126d000004,0x849d9000000093b2,0x700934800002,0x43ee9000004933d2]) Z Z Z Z))
def p10u2d5:=d7 E 7 293 49 (N (N (q [0x500410e880003a04,0x8ba40001f0a011d,0x20060e8100289003,0x500811c48074100,0x400a840280802047,0x4201d0181002c100,0xa00c0811e080500e,0x400e04000140801,0x3820000101c03910,0x410e880000,0xe0400e4400c141c0,0xb220060a0e00981]) (q [0x346801c880000cc1,0x1a64401a02038062,0x20050105c0331000,0x1458019c8000003,0xfe000a1716006,0x620000b8c003f000,0x285c6e01c8800058,0x3700f440008c0b80,0x7a200d0c00803190,0x342e01c880340,0x40800c440000b040,0x71720000607810b9]) (q [0xbdec80000000,0x5ff640000006989b,0x200006848c4d1000,0xe0246c8000001,0x2313640000012189,0xb200000048c7d100,0x1c0242468800000,0x7012344000121218,0x9a200000048c4d10,0x2476e880000,0x991274400000002,0x7b2000001b903d1]) Z Z Z Z Z) (N (q [0x30,0x741c014480183a02,0xa64000060e8453,0x20000f8182899003,0x5004118c8074040,0x800ac40001d04045,0x720000f85010b900,0xa008101198807404,0x300b440001d0184,0x5b20000f85006d90,0xa0080611a880003,0xa0700a6402802038,0x7220000a01c2399]) (q [0x1,0x410601c880001602,0xe1e40000c0f008f,0x2000000aca3b9000,0x487c01c88000007,0x7097440000605871,0x3200000278039900,0x300c1e4c80000c,0x1e07624000003700,0x732000001b803910,0x18041c8ce0181,0x60200864000060f0,0xb3201f030080219]) (q [0x4436e880000019,0x1ef440000011093a,0x2000000487bd1000,0x14b23de88000008,0x335f4400005010be,0x72000001445fb900,0x122ffc00000a,0x2b04ce40002b048b,0xf70000000ac89b90,0x11c09ac80007,0x80b049e4000053a9,0xaab200002a681371]) Z Z Z Z Z) (N (q [0xf8,0xc08016880140e04,0xe4402c07020070,0x200c038100391005,0x81c0801c080c40e0,0x400a440000713007,0x2200702004239100,0xd00e01c8800020,0x408f44000050801,0x3a2000039b409910,0x101c0248c880000,0x1abe40001d010,0x44f20000f8500479]) (q [0x1228fc0000000d,0x1466400a0302026a,0x2005148080712000,0xa40609e880000a0,0x31466400002018a3,0xa20000001c519901,0xe02c060461003016,0x7023080001a0581,0x3840000d05809c20,0xe57e880140,0x6041464400007020,0xa3220001f1640391]) (q [0x127d90,0x10e93e880000,0x5931f44000000c8,0x93a2000000486dd1]) Z Z Z Z Z) (N (q [0x82007c880001604,0xe3a40000c0f011d,0x2000030103999c03,0x2c08014480000c1,0xe0262403e0602005,0x320000401039b1c0,0x582008015080003c,0x8026840003e0200,0x72201f0401002b10,0x5c0e01c880000,0x6040e74701603020,0x5820000f00c09c1]) (q [0x80e336880000012,0x4f440000000093b,0x20000004849d1000,0x3409ac8000622,0xd0130800031168d1,0x840001681cafc100,0x80691e880000a,0x41ef44000000209,0x3a200000010c7d10,0xe25e880301,0x60407b8400005148,0x2672000028085139]) Z Z Z Z Z Z) (N (q [0x168,0xd00e01c081e00403,0xe44000000f841b,0x2000010402351000,0x3210e88000180,0x2085440002a01041,0xa200002808215100,0xee02e8800000,0xb008364000020827,0x6a20000010021d90,0x143010cc80003,0x208744000000b8,0x43a2000010202191]) (q [0x1,0x7406336880140626,0x4d440002b01827a,0x20001580c1391000,0xc4c44e880000a2,0x204d44000051600e,0xa40000000c61d100,0x140625e8800000,0xc25b6800000001c,0xfb20000001c66d90,0x602c04072900000,0x4b0174800000010,0x93a20001501c12d1]) Z Z Z Z Z Z) (N (q [0x9601cc8000001e,0x3e6400000510073,0x20002281c0391006,0x80e0188802c040,0x700e440540203805,0x220310101c029100,0x480e01c8806804,0x700c440001f0380,0x5320020380423110,0xc45a014c80006,0x22d00a2405a02038,0x7020000d0b40389]) (q [0xa56ec80000003,0x35f440180201954a,0x2000060e40452000,0xb87202690000004,0xa01748000000115b,0xa20000000981d100,0x8062fe8801456,0x201c4805602018b,0xf220000100c5f910,0x463e880000,0xa021ed4400000011,0xdba202a0280c1251]) Z Z Z Z Z Z) (N (q [0x230,0x80601c880ac0403,0xe44000021f0072,0x20002880c4dd100f,0x8080601288014800,0x300c654300201806,0x220050b80c039100,0xb00601e8800032,0x700e4400a020380,0x6220160101c03910,0xc0080e01c880003,0x41800e6400000038,0x733200c0581c0299]) (q [0x6e30e880000a2c,0x12dc4000051b897a,0x2000002304bd1000,0x155c25b880001a1,0x804d640000006897,0xa200003095259100,0x68040fa8803016,0x2079c40000d0103,0xea20000003094da0,0x74ec80000,0xc2b36400000171,0x59b2000000f072da]) Z Z Z Z Z Z) (N (q [0x8101c98e02c0408,0x8c40001e010236,0x201f01020023100d,0x8080e01888068040,0x800c440000601043,0x220000580c38d900,0x3072016c800000,0x4a00e640000c0f00,0xdb20002800c03910,0x8061ca8e02c0,0x4030094400039010,0x7a20000f00807d1]) (q [0x81e880001a02,0x125440002a06824b,0x2000001ec66d9006,0x1816092c80001a0,0x9199640000d09026,0xa200000034135900,0x186897c8800000,0xd2bf44000062ba5,0xf220000285c13710,0xa30bc80000,0xa0212dc4000050b8,0xc2e2000028b06f52]) Z Z Z Z Z Z))
def p10u2d6:=d7 E 6 90 49 (N (q [0x6a036c80740403,0x894403e140100ca,0x201d0101c0291000,0x740e114c80003e1,0x403a640280203846,0x22000000d408e900,0x3074081144807c0c,0x140222403a080204,0x54201f0a02008a10,0xe80c081160807c2,0x8030230403a07020,0x502014038102381]) (q [0x60,0x183c0444802c1004,0xe2840181e040114,0x200b0181038c1006,0x7806046080000e0,0x40e6470160702005,0x20000f01c098100,0xf81c080148800000,0x35011e400000030d,0x5320060e80822190,0xf81828020c80000,0x35042e403a02040,0x446201f0a0081031]) (q [0x3096014c8000181e,0x3a6400002038722,0x380b0101c0211000,0x12c0401c880003c0,0x203e4403e0203804,0x2203116808028101,0x88b468014080003e,0x208144000b00104,0xa20000290021190,0x286004108880000,0xa170864400000160,0x43a2006058103889]) (q [0x1460019c00142e30,0xcc000a2c1b8062,0x20001b8c003d0005,0x808101c1880303c0,0x2040c4000001c871,0xb200006128029900,0x5808061c28803072,0x2009440004a0100,0x72200c0f00806510,0xaca203c880145,0x80300c4400003180,0x7a00000581c3899]) (q [0x1,0x44062fc880000609,0x17f4000a2b018262,0x202b018245f90000,0xac0644c880000a0,0x31854400000061cd,0xb20000612c045200,0x473e8800062,0x2d2bb0400005048a,0x2700051480c13110,0x280806288880000,0x6091474000c0b010,0x703200c030780419]) (q [0x5048be,0x70000001105fb800,0x146e30a8800000,0xc3a364000001e15,0x9b20000612804520,0x474e880001,0x8022b1440002e011,0x59a20050100c5f11]) Z Z)
def p10u2d7:=d7 E 5 29 41 (N (q [0x6078,0x40708800a2c0844,0x4000080c3a0b0381,0x388160780e04408,0xc3501064035010,0x206201a808065100,0x6a074cf4040708,0x847e140101c22003,0xd4088900d410045,0x806a0302307a070,0x204503f0a01c0881]) (q [0x600,0x8e851280c122f880,0x64417e4000c011,0xcca2501824511028,0xdc60018800004a0e,0x26403901070a2c25,0x80211280c60018,0x800004b0e2656020,0x387022c258080211]) Z Z Z Z Z Z)
def p10u2d8:=d7 E 4 5 34 (q [0x25008381196,0x20e044284061106,0xa0203845a81c0881])
namespace Cp9u3d6
def R:=m3 B p9u3d6 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d6 i n:=f2 jc ok
theorem a0:R 0 3 0x17=true:=by decide +kernel
theorem safe:∀ i t,p9u3d6 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R:=m3 B p9u3d5 p9u3d6 3 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d5 i n:=f2 Cp9u3d6.safe ok
theorem a0:Q 0 [0x2c739b6d12492,0x5924b64a6cb2374d,0xa1bb2ab6db2a8d56,0x2b9592492134d54d,0x4945b24914928944,0x96cce9b6d9cee72d,0xc422532da4522924]:=by decide +kernel
theorem a1:Q 16 [0x6ceb75c5,0x36db68e2d0a516da,0x24b94928628a2db2,0x5b2876dccdb6d96e,0x52c2f4924b4c9248,0x1361342f0bad20b8,0x3c2e07d1a57340f0,0x7e8e185430c35584,0x5ea8bf603e8f4607]:=by decide +kernel
theorem a2:R 32 12 (p [0x450d,0x8056a2b019a6db64,0x968705c1e924b249,0x6db3894db603e4a2,0x4916c25cad124925,0xa2532ca245b4a249,0x4496d085e175a407])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d5
namespace Cp9u3d4
def R:=m3 B p9u3d4 p9u3d5 44 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d4 i n:=f2 Cp9u3d5.safe ok
theorem a0:Q 0 [0x19549555584cc,0x663192498082a803,0x44820b20824a8a2,0x599714408ca28097,0x10296292403c5248,0x14822c5490247490,0x7d0280458840802,0x4422452654c02452,0x4809005241222244,0x248cc89485b0820a,0x5082082644ab2025,0x1280022889590021,0x208210249112a00,0x1328128025001a04,0x6442d80000000001,0xa892440c12292000,0x8c30000000002b92,0xb0998cc632493010,0x22b0000560000012,0x4122220923302924]:=by decide +kernel
theorem a1:Q 16 [0x3960f8,0x3ef37982f249241a,0xc9242dc80b7148a4,0x1800b96bb5cb10c2,0x5b8611b01b605c60,0x10c5b2d8402ec000,0x25000032d0a866,0xd30241042ec12296,0x1c6e511b11a6c30,0xc5b4d3124820a2bb,0xa5d2c10618614492,0x82aaec9261a5820,0xc30c30c30c38dd09,0x2410555dc34b0410,0x41d0e35430c24920,0x82082aaec9241054,0x4144924a4482912b,0xd934c902532c320,0x9188054502ccb8a2,0x6251404b8810914,0x8203e45155512996,0x9924958a055552b1,0xf70980c063208309]:=by decide +kernel
theorem a2:Q 32 [0x308e0d,0x68000340001a008,0xe69a1f9a92a86183,0xfd36d31a04560000,0xac00000108914998,0xb2c1b80914804024,0xa2c960dd04110924,0x925124cc4b131987,0x2583743641149241,0x78410414a1058374,0x1339009c01280009,0x590840820840905e,0x9204012800ca2500,0x40119c20013800,0x111990004e0,0x1a00030183386,0xc0320009c0000008,0x4a05cc1fd90cae,0x7928065912f2d862,0x760b6c0905f24482,0xaec1241d9f7b6db,0x60482085d8041201]:=by decide +kernel
theorem a3:Q 48 [0x26500b0ef0200,0x4250b4292cb6594,0x7867847786fcca0b,0xd5c30ac61861daa6,0xaa158a8540159a6b,0x32680338d43219,0x3015c868000001a,0x3608dd80cf82c,0x68ca8196199d1563,0x355544269aaaa69,0xaa9a6ab214a81951,0x5f0215476c80165,0x56000000be000145,0x58904db648208209,0x55956a24c9a05f00,0x128004aaaaaaaac,0xc6aa20bea8815341,0xb8618618d371a6c8,0x42a0d00d001a3500,0x1a69a69a69b218a9,0xa69b0d361a69a6c2,0x69b04f36431515c4,0x75604948a213d010,0x455549554574a9a9,0x586c561aa9b95562,0x52083082413e2820,0x9a8006a0000b8ac5,0x109f12561b0d0fd5]:=by decide +kernel
theorem a4:Q 64 [0x422457a5a2,0xc90d28d180014e34,0x6a8c3004fc386181,0x630d092f8420b861,0x1080002c1a681580,0x36371a68d81bb057,0x6d30082082084381,0x6b026e4016000002,0x580442943092e,0xa63554a187c6a15c,0xad1c30c24bc2aa50,0xc269b0d5543a3361,0x844309a69b0c24b9,0xa6c2aaa80841c088,0x416a8848f0468d5d,0x1a847a0208087490,0x502c056bc6a4d964,0x925b28a8f1c5550a,0x88080b1cf01fc6d2,0x6db2892492096587,0x7492091ce159605a,0xca1591ccdcceb87f,0x5a1859855872ad1b,0xb0dfb658e796cb05,0x1aa3b03f86713877]:=by decide +kernel
theorem a5:Q 80 [0x180c10fc83ec002,0xc007f80000009400,0x2500b74a24924a2d,0xc9ee77a48d52cba3,0x4a28b62bf252c8a4,0x92b8745148525225,0xb9581ce96e560a19,0xb6536d96c0e7c21d,0xb95a6db6c9247351,0x2dca486cb68d21b6,0x34dd837fb005e000,0x33f6d80db0495546,0xc0e7c161de1036e4,0x69b0c6be5b020212,0xe430000000025006,0xd82876073e0b1be3,0x68f01869761a5d82,0x41241206ba090316,0x13009052a40884d8,0x4d46794e8bf54cf8,0x6100aba310ec0c70,0x416e5b84b60d31c6,0xc3020bf21fa7d32d,0xc9f49242059629c0]:=by decide +kernel
theorem a6:Q 96 [0x499248a5928a6d32,0x5aa8f93bf55db2ca,0x2081240100250000,0x124b28f325b5d,0xe6725e81435b124b,0xe2132c8f8d284804,0x900f3594426591fc,0x820920f349651251,0xbc422c93c861591f,0x590d904922e902e9,0x2e52892481399048,0x49c2cd02928b6492,0x29651e39cb6bbc8f,0xe6503122a28eb4a3,0x4ca37cb6bb4cc052,0x89449251a35d3397,0x691740ed946c99eb,0xb650f07675e9b6d8,0x28f464b85d8641fe,0x1004310f54bf2dc,0x25b0aa0e36d810e0,0x42de2dc00ff00000,0x563a6316cb,0x601fe000000001d3]:=by decide +kernel
theorem a7:Q 112 [0x1a1c1b04cf0,0x4153c15a2ca26925,0x8378131c7781c0e2,0x61108894f51cbfdb,0x414f182c73c137d,0x896145008327e30c,0x496e025920000000,0x13f02491341b4,0xa2bc10563010d82,0x53820a8e0a492c90,0xde040be0109fa07,0x651d60b12f0193f9,0x6189f86186190ab,0xb35437092e082083,0xb2c1076d9ccb2c0,0x36478ae010084df0,0x204f58f580404dc0,0x681009800087d95,0xdb00daa2780432f0,0x3815924841968df2,0x49007f41aa4b4002,0x4e000000924a6892,0xa3c7b85d8643201]:=by decide +kernel
theorem a8:Q 128 [0xc4bc0000000000,0x4ab2255753d0f256,0x60ad144d24b13937,0x41c7789cb3c0ecfb,0x89eda6c0925b2c1f,0xe090b300a9000000,0x306f28c527138360,0x1904514000000000,0x5f21bb5464921bc,0x490520b06f28c927,0x1383681516090452,0xc1bca3249d8e0da0,0x440888b968368369,0x464928980800361b,0x51921b241e580000,0x361b1546292286c,0x52402a2514312583,0x78f7041ccbccb40c,0x86c50d50d3545213,0x51a9221be4ef0416,0x5e20829490a48d49,0x2c1bc73820ec7028,0x1911b1489c883681,0x46f820ac60292494,0x89128943be056281]:=by decide +kernel
theorem a9:Q 144 [0x6892896c724905ac,0x422532da401b4cb0,0xc8a58c4031436015,0xa8ac5669b6d806d3,0x2c322978dcb282b4,0x69b945769b647147,0x145915d2d5f05249,0x2c1bcc820e65e65a,0x548a49106d32d25,0xe4ba5ac50286b628,0x84d100b009248222,0x4515914d32c56291,0xf25d2d62819128a2,0x7220da0532082b18,0xc8a2552d0c5506d,0x29904158a052912,0x2a20da05338158a0,0xbd241b05904155c1,0xc32d96d806c10432,0x10b300a4836082c,0x82b30564a241b40a,0x732814b34ab8020]:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp9u3d4
namespace Cp9u3d3
def R:=m3 B p9u3d3 p9u3d4 160 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d3 i n:=f2 Cp9u3d4.safe ok
theorem a0:Q 0 [0x12514512,0x49067852ccb8b158,0xe7102a28a2d8c512,0x2b53137102854b14,0x89481482bc9a8820,0x82046945c0440be2,0x722092ea09a60578,0x32c62460200c65c4,0x65041200240201,0xc524824444932941,0x898904f4cc2b1b12,0x2b329448a482d451,0x40902252b42409c0,0x924264b60464088a,0x2288904032466411,0x120c811e330a8a68,0xab71ed22480a3521,0x1d4847049914609e,0x35d4a08f861752e8,0x3f48ea5234a2d52c,0x8a0bd5ba9142628b,0xa9d4ea75292028c6,0x8470c1094518d4ce,0xa56196a5d07e8dca,0x9ca9c68a6ea45145,0x48a38967134e4932,0x191461867412a94c,0x8a30d752b1231159,0x17dd4ba0fd339954,0xe175228a48aea451,0xc4e76906f89d48a0,0x540015902c718028,0xa0bc5145645429a2,0x8a13145645505145,0x2ba850057451442,0x4556814503f24100,0xa104e80648351420,0x4e1120196c14550d,0x4512ca8a988186da,0x3140fc14980a051,0x55552aaa8002aaaa,0xac2663318ccc4926,0x269a69a69b09b0d,0x34d361361a69a69a,0x6c26c540bc30c364,0x24928e28e28b2492,0x4820687000000160,0x14957114078b88a,0x48a48a0eca8c15c6,0x8caaaa817c155613,0x3198c00f31249808,0xa054003550108451,0x4078a28a68a85345,0x142628aa0a88a281,0x5d005c50a2122c34,0xa04921325b02320,0x4451112a8c648cc0,0xa22559003c661524,0xd157369114514426,0x8d28d28a28b203d1,0xa403f28d213a5145,0xa20366909da13a69]:=by decide +kernel
theorem a1:Q 16 [0x50c2276a100b508,0x95010c3f38618492,0x410410555d924820,0x820a473d0e473cb2,0xd0fcf2e51cb4308b,0x7596c7394d7b4bb1,0x24820aec760ba582,0x8208846186058c2,0x1845be108af18000,0x581a92482084d7,0x6492082082a28224,0x9614f14408494522,0x5b18a24504e87788,0x1013a92211210294,0x2e49204609245554,0x4a14e994b324958a,0x55554aaaaaa0155,0x62b037c2603018cc,0x4106130d868804f,0x9b0d8688847ab158,0x21e1b0d31ab2144a,0x12e833a649260d0d,0x9208f4a810086c80,0x2aaa2532d04f4b32,0x4958a0765460ae34,0x6562aaaa21d5d0c7,0x980c0604780820c,0x251a0d540ad04a8c,0x1555555556133198,0xc666249301520954,0x1aa825802b24869a,0x8958ac532492b140,0x8820826a2082081f,0xc6b00000d46a01a6,0x924e38d20fc9269c,0x490400806f8490ef,0x43d9599248290112,0x4837c48c6b1381c0,0xb8d9c0e071206318,0x34c60000b0000000,0x2929b658a0bc5598,0xa48a48a084a2891c,0xc21690b32e0356a6,0x20564a2892d8c512,0x3a87c40a58a4905f]:=by decide +kernel
theorem a2:Q 32 [0x6cb6551,0xf2532c89790d2edb,0x97612ac09008df1,0xd822e011808312cc,0x620000041c0000d4,0x149041146b8a482,0x8010548792082bb,0x492411818f03400,0x560020e00000a48,0x208abb0411491490,0x4118c60000020e04,0xa0002920822aec10,0x45a58a4820843041,0x95021e172254102,0xe0012802502512c,0xa492082bb1d82092,0x48208924925a24b6,0x360b688ad80d8a4,0x83fe49241cea45dc,0x522920ff15e70c2f,0x3521846fc02c0041,0x40a00f7920968450,0x5684509077c5d845,0xe615a1142232d146,0xbc54c09ca6d15772,0xd54cb55a2d28556a,0xb45080a00a1e69e6,0x28145145146bcc85,0x1455d8a85360b68a,0x28b85a50b9522c34,0x5145145028140028,0xe7140df02800517d,0x145f45145146b8a2,0x8be8a2fa28abb145,0x140a48141170b482,0x30a0815d02820526,0x186186430c22187e,0x70924820aabb0412,0x49869608269a69a6,0x9b0d869a69b09a33,0xc639b0d34d36117f,0xc361362b2124904,0x1041457649208308,0xd09b0c308bfd2102,0x1845b8109a012482,0xaabb04124986960,0x830c30c30c30890c,0x308b7841a0924105,0x55d820c34b869608,0x28d06c2016a106a0,0x8430c30c30924820,0x820aabb041249041]:=by decide +kernel
theorem a3:Q 48 [0x4901461,0x9908e084a28c55c6,0xa5338659d5a974a3,0xa372a4525eb3229a,0x28ba9c4e25949321,0x91461860412a94c8,0xa314f186b89008ac,0x8bee7533a974a3a6,0x4524eb0a29228381,0xc4e073b493f140a8,0x2b200b0014526e,0x28a2b228a292f150,0xac8a284c51493a80,0x815d900141040a48,0x808a91492490492c,0x1bc0e641072cf61f,0x40a4204104264922,0x91a00d40440004a1,0xb041a5904195672d,0xc749450241045258,0x3781cb3041d8e59a,0x541028115023044,0xac31c41b40a05320,0x82b1808010543608,0x2c82b35982920124,0x945964806c03810c,0x8042cc2cc18c6000,0x94014360822ac,0xc1045598ab3041a8,0xe4823fc1248f8180,0xb68108fe1801044d,0x8c9b98600022e002,0x24004000004,0x247baa6aa6854d5,0x40ad5342a692d535,0x555584c6aab21301,0x80c1de4923055600,0x5600da13018bb,0x80c045241045000a,0xa13600a05145d0,0x414514514102baa0,0xa2d2c50292050641,0x50b68a014090800a,0xa390f848208e7241]:=by decide +kernel
theorem a4:Q 64 [0x42,0x178618618639805,0xc2ae035001604a00,0x2c009a8ceb9a7f47,0x6cb3e8ec93832436,0x4361aa28a490d869,0xa6b34d8a1ab986c5,0x1148c34d34d35733,0x9869a8d86a5b2b86,0x6e34566b1861d8c,0x56133df84b8d159,0xac6158b72b953553,0x62a1500563506894,0x6a0d343212482084,0xa9196661040f3a0a,0x512a365358754492,0xe51a1002506838e0,0x4a2512cb8dc2b570,0xc30c19c3b54dc681,0x584cf7e347b95669,0xac1e7c0b54ebe0ac,0x5432afa001586456,0xc8077c3ba9bf0c86,0x43a8a28a2ecaecae,0xa28a22b96595164d,0x673d1a5175175d74,0xdfbaeba3b3555521,0x6155534d34d55534,0xd54d352a8c85554e,0xba4a8b0e78a92a28,0xaaab0db8a90a9185,0x51db22a4ab495594,0x51146a4ab55655a3,0x61c7499372c2b592,0xae53a9bf46aa6dd4,0x5622a9bb6675269a,0x69a69be82d1159a6,0x9cd34d959a89be9b,0x69a03f4d35f698f3,0x4bffbccb6caecaec,0xaeca67f597977977,0x976da6da4c7daeba,0xebb5334d34d34d34,0xd34d36431534d34d,0x34d39a69a69b09a6,0xc33e69a69b0d361b,0x9a6c30e6ce61962,0x2a9972eeac920830,0x8ab08c34416c1351,0x4c1ad263e1b0c3c5,0x408c34006ea0b78,0x12805a4904104115,0xc840bfa0a50ea12a,0x3653597759041146,0xca6b0016f02506ca,0x6b12ca2815000d54,0x4011452ce28a29a,0x2a14d145098a2a82,0xa228205740141160,0x8483010424904888,0x926504313122be99,0x8562ae96a6245629,0xea24505a8a280822,0x42052b5145144268,0xd28d28a28b259d12,0xbfaf28d213a4a3a2,0x880d926f6da13a69]:=by decide +kernel
theorem a5:Q 80 [0x6db059,0x6c0bd967c3b058f8,0x2c73015fac0aaa8d,0x82b7d83ab1ff53e0,0x6170db538655fb53,0xb6070a5554f0c30a,0x141e9abd3505854f,0x81404ee1252e0851,0xe9211049287490d5,0xde04927f4aab92d4,0xc48e416ab5313b80,0x85412050b79e657c,0x82f9979979d6560b,0x4dfcf26b35cbabe5,0x2b9cce72b9657282,0xd1b82e5976870c0d,0xdc8c30c3dc017ea6,0xfc68c0b013d0a4fc,0xd84d861108941a0,0x2c1a6815894046a,0x26b48a5124924913,0x4d68d86c371a8d40,0xcb164ce92454a954,0xa28b445f902a9c6e,0x5c38618038e6342,0x6c268f71a017ea6f,0xc6809e4cf0a47c21,0x87d841108043a002,0xc023d05a5f02b001,0xb3618520618614,0xae6c269a6c30a4f3,0x51a6c8656aab0c29,0x1d204587d5521418,0x4104587d44e0a061,0x5ca47e08b36492d9,0x1bc9040a22fc056a,0x7232d48c0569138a,0xa9b4db039607639,0xc904f420ad06a100,0x2e434d842b4d5241,0x7d8a9f5a70d53d16,0x245152562fa2b285,0x56a65239a50acb32,0xb651b9247385640,0xb3733ae43eb2c730,0x5a0f5a905b4d1b91,0xce150b309aac3956,0xabd8e799d4e58e78,0x207db6d94d0d0a30,0xcaa3b0c843f89c85,0xe4869acc3643628a,0x434d90d36242f140,0x51869a03869a69a6,0xaf61a8165447fe28,0x6c322a9247385647,0x3cb2856473372075,0x82e1d0ab0ec7394,0xd7b6c7dc56a3159e,0xf1d8ec1683d964a7,0x821639e081d0ca80,0x6034a1460f3aa3b,0xc867138ff841041,0x4163eeb2e7200b0,0x250250ea8cef9,0xaff476cb2cb3493f]:=by decide +kernel
theorem a6:Q 96 [0x9212a42c,0xfa425432df38032f,0x594799cb3c73aef3,0x39940a492892f9c4,0xb34f90c392cd1d0d,0x9045249337ca3cb1,0xc6faef357cb30972,0x20d3d28300000a5,0x4857f99048242cd,0x21041052841668e,0x8267f9064e009400,0x4b2baa356e9bc6b,0xaedd07eeb3482108,0x1041081266e92440,0x1281aca25000943a,0xa355e97e965d5dba,0xddd0400232f8a36,0x553b2bb658f82042,0xde10064e00000000,0x44551f4d2b8ac8ab,0xb14178ac3c50462d,0x801938000068000a,0xa3e9a4f15662aec5,0x64560e282301832f,0xc3600160064e0000,0x94002500551a9f4,0x8e2aec5598abfc50,0x2a000ac7c062e001,0x4561e28a2fa28a2b,0x7150b48a29a28ab,0xfd4140aec8a002bb,0x20a0524581308951,0xe8d5ca5124924b9e,0x6d68d9c9a6b46ee6,0xffe4746ab6554cb1,0x659e92e54a953a51,0x45b287c9536c9228,0xac8bbe486c90d925,0x70c5229cc3059ea8,0xc05485456828192,0xb26c96e725b2e7c,0xaab82dfc81ab7216,0x42f82c74b7396a44,0x305076d4ed903a1b,0xb6c0e49081040846,0xd45a0b9126081b52,0x3288b2bf48146da0,0x352a152b602a2075,0x3abbe56dab95ca51,0x2492b522b95cf2bd,0xe2ef5ce5ce8e6a55,0xcc995ba48a2a995a,0x691e9a5173026b64,0xffa95caa764b2db0,0x2e1d82dfc81ab2d7,0x1860add6c1d5d353,0xab6da9db6a72e76]:=by decide +kernel
theorem a7:Q 112 [0x42,0x178618600bd0bb7,0xc2157000b0009439,0xf003af0986d239a7,0x41041f596082020,0xa88a800073e00103,0x6a99f04115962b2c,0x201027ac7ad601d,0x7812800000d000a1,0xb47e65c104104565,0x8ae9c03148a6d165,0x5cf5a352c1bc8df0,0x2083b140a0649204,0xb00d8aee91780402,0x3180841041043651,0x455a0e7c0004a04a,0xe86c5663c105dc41,0x41046f58ca801cf,0x8000068a1b44e61c,0x1041045658040304,0x4009005100646ef2,0x4f60b12a45868a95,0x3208ea4040455048,0x844a492432df349,0xca3cce647faef33,0x9cba0524b7204493,0x974128338f893675,0xc2b35f4b5311ab3,0x575a9882d4514049,0x5aa488488f7106a,0x901000d3c0000371,0x399cb3149c4e71e0,0x19245628a2b122e1,0xdbfc50d5626df144,0x4b722a972a3659e5,0x7b8ef5db2ca20811,0x580002b0000008a3,0x8bbe331771bb8a03,0xc505089149b7c596,0x68e0245201019479,0x73e65e6bbc13f367,0x40a4a2c9668e8208,0x849651e5bf966f35,0xde6bf9940c906b04,0x8118a488285b4a34,0xca5ae9979aed3301]:=by decide +kernel
theorem a8:Q 128 [0x10414a105c8c1682,0xeb280e0160000096,0x535896512895d0da,0xc73de082ee208208,0x292112852d05d68a,0x7884b4020b50b55,0x83795b820ec70215,0x28001280f0001094,0x448940a251ffc0a2,0x5030884455ffbcf0,0xd82a9c10687bef07,0x6c107fe3058e7802,0xf6258500433c7036,0x7ee036a7ceb80402,0x1f38096480000000,0x78e000d804539e01,0x143c3df00e090080,0x25e2585b3f719100,0xd2801b00a971d80,0x4022878240020c2b,0xef170058a05c0160,0x574f0029b09b585c,0x3e70007be000000,0x77e000402547c9,0x24120093cf41b40a,0x50e8104158c060d2,0x47af268020b504b0,0x106d0293fa041056,0x301484082084c972,0x923a8000d4078e00,0xd650d820d26fc106,0x5c4107679eb65897,0x80cf1c61a501b00a,0x7736e0100877f814,0xa1596473ca1872ca,0x176eb4273d0ec73c,0xabc2b0d82d378208,0x2f10410414a54304,0x84a90d92403615fe,0x4ce0118805030a90,0xc28d84d86176e8d5,0x64f5af5aa1b852b8,0x20820c2cb8596083,0xc309b0c30bb7544,0x841aafad50dc293c,0x104106165c2cb041]:=by decide +kernel
theorem a9:Q 144 [0x124,0x9680224420245152,0x741b41b4a341b249,0x44c050742d67c2d4,0x8c005aa7c50df06f,0x6f28c9271383681,0xaa78414a88750c1,0x688eb20e80000257,0x51604a03a1b51a8c,0x925dc5d0d920a428,0xd11c650ff0145cb2,0x1617ac2d385db6a4,0x361b41a8c9249243,0x61b241140a22b0dc,0x361b5186c9249069,0x38160a2a145098a2,0xc2f42c82a41b0d8c,0xd461b0d924924924,0x8a08a4e28a28a28a,0x2c2f105143a1b0d8,0xcd461b0d92486c36,0x49228221b8004a1d,0xc00770b0bf0145c0,0x3a03a03a0001b0da,0x8d464921b0d92492,0xc922b14521b1589,0x184f07e245155551,0x2309712a9ebae436,0x83caf70410cf882,0xaaa2a8d46aa6c31,0x28623606e2ef80c0,0x6030e2082a236252,0x2d05d446e909a925,0x837973e0410732f3,0x2d02a28a25a0be85,0x23524b06f2dfc082,0xec732d0324924ae,0x911b0281225c883,0x6814b5d02082b180,0xa42289248e70a599,0x686b620544229904,0x8ad4c4d808549256,0xa40a08c924824804,0x501e0241290b8040,0x2090cb490952d67d,0x2c7343201ffa4b06,0xf03967820ec70281]:=by decide +kernel
theorem a10:Q 160 [0x2,0xb29c00306c164104,0x3bc87040984c0000,0x56000000286c1045,0x641045598ab30411,0x8600000000014369,0xb658ac8ab316962c,0x7f1415943794effd,0x9790f92f1df67ded,0xb610bc96edc32704,0x1c49f119c2184a82,0x8497084a8291e25,0x940940443a1b0,0x4159b2082eacc104,0x1948ee4c877dec7,0xd664920e09008978,0x9621da37818d0824,0x90e9d8b8ec2cc12,0x900818c78978001,0x1004670000001494,0xdb2c561e2acc5245,0x2450463192c00008,0xce00000a4a6d962b,0x715662922c7f141,0x8612a08211dc20b,0x9d1bd09408ce0002,0x512ca01a492f9d96,0xbfc76492eacc9052,0x432416a9e960de51,0xe0d924e2706d0311,0x8ac48c5f8af1488c,0x56289f14555514a4,0xf12a9721be437ca8,0xc924924905508542,0xa145098a28b1281b,0x8a381b84c2492450,0x52513c2c945a23a8,0x9114549238379478,0x3649389c1b40a516,0x5125a238a922b06f,0x28f06c9276383681]:=by decide +kernel
theorem a11:Q 176 [0x248944,0xf537d36f258bf423,0xd4d78123a4935f40,0xa0114c7091004883,0x69969b3a99e9ba5a,0xc502048210000000,0xd1037018cc06022,0xe20828448a8b4402,0xc02410d706f03990,0x41cb3d33d03148ac,0xa2114c742058ac5,0x35f58a6e96b14083,0x448b4812021a4b00,0x8836814ca041056,0x3019244ac1229200,0xaa0da65a652cd374,0xb58a044016a9f224,0x94a7014a0294052e,0xde0732083b1c0a0,0x52e64c9252a93e79,0x2489aa5972531d24,0xb6972e61b2e32e2d,0x5d07917a5cb8ca0c,0x922b3490d511d417,0x4d1c962dd4c752df,0x2b0d4ac7dc87f25f,0xc81f19f98c57c0fe,0x208208298208a5bc,0x5156000259449f00,0x160228d21b041a59,0x41a710415209541,0x3b504b008a86ac92,0xf220da0502990415,0x8a052e64c92e5292,0x87929523928a57cd,0x2ed122919436082b,0x3641065c41052912,0x492c2b491491d52a,0x9245292291eb50d8,0x20820eac820eb884,0x204104204a57a091,0x4a04a000887436,0x834b2082ee2e93f]:=by decide +kernel
theorem a12:R 192 6 (p [0x2890896a9e920b54,0xb06f3381041c29f4,0xff40c524814822f9,0xa9106d4ff4e5d61f,0x23f4b58a062912b3,0x4d845f509c387033,0xc09f13df1b96511a,0x69b945769b6462ba,0x307d16fe2b18f3be,0x73c922b14521b158,0xa6fc869aaaaa2461,0x2e2552291e436083,0xcb208225f1041032,0xb808000022000213,0x18dde0301149041])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d3
namespace Cp9u3d2
def R:=m3 B p9u3d2 p9u3d3 198 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d2 i n:=f2 Cp9u3d3.safe ok
theorem a0:Q 0 [0xb08a0502815d068a,0x584500b8487815d,0x84838a05f4514d34,0x5145f4517df4778a,0x68a28a2fa2a22ba4,0x92082435d820924d,0x2e9608349cdd05bb,0x2bb2bb2fa3fc163d,0xe5f65b5bb2fb4fa3,0xbe976975da9bae92,0x4820aec764920820,0x8224361b25a20744,0x50b341b03a683409,0x10df562b06bc86c3,0x6215e6c361a27d59,0xa250e7421d32966,0x49326a20820761ba,0x80c4106f89c88298,0xab831e0c1d868d60,0x2d06ea031a8d43a,0x1d022ad564934b2c,0x37b34acc9269c490,0x51a8d495795cb28b,0x4d53704d2269af3,0xa8d8abd72a35f247,0x28ab52aa2fd6514d,0x39d84be249041041,0xcec820820924c90,0x4028568355a0d924,0x19e28431c0ad5b05,0xf8a2ab61aad86a15,0x5b48a786ab61b680,0xc511f3d568be9248,0x7f6588c2f88d6649,0x324100a13a0d4248,0x35142760b756c96c,0x14554c35456d229e,0x1aa5a9d15d568b0d,0x349271c44615f1c4,0x9271c49069e5dd5d,0x95d95d96d15eecb2,0xcb3375a7cbb4d229,0xe976d75d75a6eba0,0x301924e3884f6492,0x71c490760000e80e,0x8340027c09400ee3,0x4612e288fc1dc1d1,0x7d0e8a00741a1d0e,0x8743a1d749271fb2,0xc23b293599249249,0x208a45292028d484,0x75201d48251cd087,0x42312d353159629d,0x4a0d9631a71d482f,0x1601a4141fc0a362,0x11d4a0708c1396a5,0xdc5238148d28bd4b,0xbbdd122e3f56ea45,0x7122a4f534e389a,0x49c4820ea690ee92,0x653290cd611a4708,0xd23846894234ca54,0x8cd60deadc23419f,0x12ad4231185f4c8c,0xd9198ef08d0615d2,0x2cb3846cb2911194,0xf2c234184f48e11a,0x444653c4ab447231,0x9847443c231990c6,0x648cd27847c94f12,0x232713c938462307,0xe69a69a69a69a69b,0x9b0d34d340669b0,0x9ae80cd361ae80cd,0x34d34d34d361362a,0xdcd34d86186c361,0xa6c849251c51c516,0x51c492490760000e,0x80e834010812e34d,0x18504f83b83a2fa0,0x5003a0d740603a00,0x743a4938e205d9c7,0x124924924146a352,0x55e572ca2c1354dc,0x13489a6bcea372a0,0xdf247282b45503eb,0x28acd32ae2af124e,0x38e3880f671c4924,0x904d34d34d37d36d,0x34d34d341782736d,0x3fefb69b6fb69a0,0x3b7d249c7129807c,0x7124924145145945,0x945121a223479c51,0x2511da2ca28a2c0b,0xa22301fc928e2894,0xca601d16486c90c7,0x6236512988d111a2,0x53e49440653c188c,0x867b24878f2488f1]:=by decide +kernel
theorem a1:Q 16 [0x6c00740,0x742200015c8a200c,0x730ee0e8a1317074,0x50000e8743a1d440,0x61d1686c10566c82,0x820a4f10414a508,0x2083a91951610479,0xc252ca172363ae83,0xa9112a003a1d004a,0x250e8965b5ba1b04,0x159b2082eacddece,0x8269a69a69a0b37,0x534d019a0b3753be,0x89a69ccde510582f,0x534df82d161b0410,0x4145b2082b3c5240,0x5186742382428c75,0xc6751cfc3514548d,0x3a9429b759d15dcb,0x53b52ea2f52830d8,0x20a0d6608283c506,0xb3041d800e8003a1,0x1001c7000943b910,0xdf8770a6df07450,0x987450eba00743a1,0xd0ea4c36082b3641,0x526b349acc1042a,0xa9aa9aa8a130a874,0xd06aa284c2a1d341,0xa02aa9a6bd535555,0x556134d30f0d2dea,0xab2130180c29f012,0x49d80001a0d003a0,0x2a04a00a41a2997c,0xd14262e02bc0d06,0xba030e8003a1d069,0xa0124820aec76082,0x8249208206003a2,0x1afc300226c64d81,0x460002fe00740000,0x74074001d01d1490,0x4128e3b04114914d,0x38aa8a050284c1b0,0x409834554554cf8a,0x65c1a9b10260d142,0x6284c51604c5f453,0x45098a5dc5888be8,0xa59c5f604c5b4924,0x104f64fc10492450,0xa00a1362b62814,0x517414514514514b,0xb850514af8a05740,0xae8a85b504450e92,0x48208cc9b8209248,0xccc7ec00744a0001,0xd12830e1d1282fe0,0x943a250eea45c29,0x77c1dd4875d2ae1d,0xe8743a1d75a61d0,0xe92482092f1d9248,0x20ec00000741a1d0,0xb78128128771a00,0xa59f0a57f0745098,0x77075d2ae03a0d00,0x3a1d0eba492082bb,0x1d820924924820c9,0x772d921ee22a23d,0xc45030983b853e4b,0x62ee2251c547b88a,0x26030f67b27f0770,0xf67bcbf0f63b1d8c,0xc9bc1da3d88c7708,0x67b61c46223325f1,0x731140c099ee0633,0x5dc21a24464c04f6,0xa3d8cc468119928,0x13d82893d9269a69,0xa69a69a69b0d869a,0x69a0334d84d85f27,0x34d86ba0334d34d3,0x4d34d8493c30d34d,0x361362b08ff361b2,0x1249041041457608,0x2492083b02c4230c,0x1dc682c063084938,0xc73d29a34245f424,0x3f076134600b058f,0x702d0682c060001d,0xe924820aec76082,0x493ed2c104d34d34,0xd36d36d34d34d348,0xf91705da6fa6da13,0xf4779a884edf4924,0x104a6bb041249041]:=by decide +kernel
theorem a2:Q 32 [0x92410410230d44d6,0xd88888881d7c88c,0xaa90d4400dbc044,0x1a880c00e874221d,0x249b58bf2cdab324,0x924924145145109a,0x34a34a28a2e9dcfa,0x2e5f5e51a4274b67,0x4510180da7db684e,0x9a6c6a361eb9ec6c,0x93f5d85f00e53052,0x405186a42382128a,0x338f1a94e1f0cb3a,0xb52eb6746e548ad1,0xd6a453451753a9d4,0xd28351b075be8359,0x9375da0c2ba0d911,0x8292a44a28c30ce8,0xd5529bf8a3377186,0xb9b78d45f45f73aa,0x9d4bad9d522b3f58,0x515d15dd4e77539d,0xa5afa0d46bfd6792,0xf5da0c27a0d66281,0x500056ae00b00145,0x69e28a2fa28a2b47,0x150b48a284c5159f,0xa82815d90015d140,0xae88e8a9119a8d7b,0xac719acc66bb1984,0x719b375cae522b94,0xa24902915ca4523c,0xdad73cb2f5cae79b,0x5c64eb9cc7d1cd5b,0x2b1740f20ae7961e,0x9188c473075cae65,0xb1a45153f165fe90,0x291e516b996c6915,0xee95b015cc21a075,0x3977e11ae4105736,0x94f98df36be7995f,0x20be6507965cbcf3,0x6bb5ae7e4d72b8dc,0xae360b5bfc9ae5d5,0xf2b5f5e416b3f994,0x1e4a76bd6f2eaf95,0x8e7339b2e560cb2b,0x94105e2d5f82e506,0x5658a68a05340a68,0x36080d069a69b088,0xa8a28a68a69a0317,0xd160a68a2c14d17d,0x16d888a8c15151a2,0x9dd964763b95ab76,0x5942e0a4734a1596,0xb51a7301e491ce14,0x8166e54eb2c7305a,0x975a9469cc0791ce,0x150fb09aac3b1cf2,0x3a915a8c569bd964,0x763b65905aaf41e0,0xa49449249146a31b,0x4918b2a7491e62ca,0x3d248a451a880d54,0xa2461ab247532a8e,0x54cecb23b1db2cf2,0x4a2a7fd39fb2bb2b,0xb2bb2fa0b05a9795,0xd96d6a3e5f53fd2e,0xfa13f5d75d7543e6,0xd4697d1f8ec76cb2,0xcb27dc1161140be8,0x140b68345028058a,0x2100b17d84d540a2,0x8befa9fc516914d1,0x45f4534d145f4517,0xd15116921a8d27a2,0xf6591d8ed964763b,0x3de0a31b46668a28,0xa22be65e656511da,0x33346666be1a29dd,0x18d8ad37aacd72a6,0x7e6d68a22b4be8ca,0x8cce599b4d2ba2ca,0x4f4794656511dca2,0xbd5238ad99599476,0x6b35c6cd60335d4e,0xd6d39980cd60347e,0x6ba99af86d346e6b,0x45e6bb5c6da71ba9,0x80d1380d0fd4d145,0x16516514486888d1,0xe4144944768b28a2,0x8b42e8a0fb792510,0x512994d03a2c90d9,0x218ec467fd164468,0x88cfba3c82880ca7,0x33de433d9243079,0x4464c4623248ac5,0x1455175171148c2f,0x93c4522ea2e23114,0x5588f3c50d555512,0x30e3c5122b90d820,0x820f2c820acf1041]:=by decide +kernel
theorem a3:Q 48 [0x24228924,0x8e70a5a53a1ad8a4,0xfa894cb4770b5313,0x60215256a56a08e0,0xde60f81041d8e92e,0x9234d35a34d372ca,0x2c69b8d34dc8dca4,0x8f58d34068dceaa6,0x3a8d34d5a18a691b,0xf6c4920824928a9f,0x4104124952a9420,0x82083ab9073521c7,0xaa512bb1fd4a1d5c,0xcb6b1b2d1dd6a546,0xf117c001d0e8943b,0x2b4c4b2c2f0eba1b,0x5fe97c105dc41051,0x45144268ca8ca8a2,0x88ad197544d66b09,0x84e946945a315ed9,0x4272c2f95a61b041,0xb1a57041def88208,0x41858ce2e00b14,0xb802c0bec08a6c2,0x6c2a2e022f800457,0x4270022044f,0x1436bdd278208208,0xb8fc588f26a20820,0x81186890fc4e441a,0xcd64bac86f06515b,0xd004a05b2c2f068,0x84e0221da436082b,0xbd23820820d38820,0x9a69a69a69ccd451,0x34d399a8a269a738,0x3e6a33346079bc9a,0xf9ce7330ddad7382,0x820b2f104149285,0x65a946e48e6a1851,0xa6e59605ac7305c1,0xf46e15a8603ad4c2,0x6e87639e55eb4561,0xb05adf04104105e2,0xb65820c35101c46,0x4104104089a03868,0x371a3d86c4605544,0x8f20082e06a00003,0xdf1686ed62fcad70,0x4104165e2083e9cf,0xd95d95d95d97d058,0x2e505c1f058ae0bf,0xaffe977d77d75da9,0xbaf5ddcd86d67a3f,0x4165e20820828a2,0x8a2ecaecaea28a22,0xb965d6599a2fdd17,0x5175175d75ebbad3,0xdead1b820b2f104,0x1041161140be8140,0xb4834510c0f02fa2,0x180e05a61355028a,0x2fbebff145a45345,0x7ee28a69a28a2bcf,0x1454457de430dac7,0x45e082082cb65b2d,0x9608292028c30d72,0x20d4f9c0a30c1efe,0x558372ceacead4ba,0xf5d1a2bcf585c88a,0x6ea694186d5fa270,0x4104141e20820830,0xd88c922b1452228a,0x2e1aaa2680e1a91d,0xcfb5e1a914644558,0x9dfc48c4544dfe28,0x8b579154b951b2cf,0x2cbd964a7aed9651,0x4502a001aa80842,0x28ae7c5145345429,0xa28a131455054451,0x40ae80282c5823a2,0xc3451147193c59c5,0xdc78e3302e924122,0x2249dfa08675f127,0x2ea185671e96a624,0x566eea24505a8a28,0x82d42452b728f31,0xfcb328ebbc1bf3b7]:=by decide +kernel
theorem a4:Q 64 [0x286b3cdfaff19,0xdab9c72de27ea781,0x8c781a000016055f,0x166ba6e078ad3,0xc5aee296714478b4,0xfc631800002af800,0x4a2ccf4dc0715a38,0xa6dc52be2d6f169b,0x8430950410ace105,0xc8950940abe00025,0x257663c5f7fecfd,0x3fba55ddaaeed2fd,0x80003a000883454f,0x2500094547068b4,0xff0770b4df0a8ea4,0xebb4bc0441a03a,0xe875d0eba49311d9,0x6cdc769359924924,0x920c45129c455442,0x65388a4773ed788a,0xe623114644558a93,0xc52231555451453d,0xe2937e2552e437c8,0x6f951f21b2492492,0x41155143a1144510,0x2b45c0a1302d2a90,0xc662014516915109,0x94c5498b05145828,0x4c5498b6ca45a60a,0x1b0da8d461b0d924,0x924924920a549d09,0x4501da720c2a1e05,0x1a838d6a470cb52e,0xcef5a948d253c854,0x2a4c509e176d4ea6,0x94586c36a35186c3,0x64924921b0d920a2,0x8a28d1fa2e8d0fb7,0x944864311a3ca223,0x2188e73a3ca335c8,0x7c90f91186c36a35,0x186c364924924829,0x2548cd6a0eb5aa7f,0xe48468663348f396,0x5906b08d0739d239,0xce67ad48cc27867,0xb6e7521b0da8d461,0xb0d92492486c3648,0x2239ee9375d9deeb,0xaeb4dd75268341ca,0x839ce234188d2731,0xe97526ea4dd75d74,0x361b51a8c9249243,0x61b241166f8a1d14,0xa1d152611140ce6,0xb8152606733c0b48,0xcc8633028a2a4d27,0x31c5169151145142,0x613145498a28b48b,0x486c36a35186c364,0x924924924830d88c,0x922b1452226c6e1a,0xaa2680e1a91dcfb5,0xe1a9146231555448,0xc454521e2e646789,0x550fd721b041e597,0x820820887c410455,0x4502fa05341b040a,0xcb702fa053553611,0xa28a68a6fa0317,0xd165a28a2ca45345,0xf45b4534d1452186,0xd93a770410410416,0x5e208292028c3520,0xda40786aa5781469,0x4e35a8dc247e5a97,0x63fad4a36901e750,0xa85f45370ba9d4ea,0x694186d8fa6f0410,0x4141b2d06cb04186,0xc4649158a2461b0d,0x88c36228cbf565bc,0x354af92b55551230,0xd4aa8ef123ca2e1a,0x9b89157d50dd5bc8,0x6f961e0820821ff1]:=by decide +kernel
theorem a5:R 80 15 (p [0x124922b144,0x8c361a6c911562c5,0xf21a6c462aaa90d3,0x54571e2461a880eb,0xfc48aaea20348a75,0x101f21b041e59041,0x411cf8820ec0001,0xd000441a1502518d,0x3400ea22e07c1dc2,0xe88ea400e808ba8b,0x68011443a1d2490,0x4178eadc10410492,0x410649249045438a,0x93ac5e9dfa3ce6bc,0x93a1beb13c9a8820,0x82046945c344c4e2,0x722092ea1da65f78,0x32bbf1230d006b2d,0xbf01195160d003a1,0xd1aeb486e965bb75,0x5f4f6734f4ba71a4,0x134d34d34d84d869,0xa69b09b0dc3f85cd,0x34d361365ff56186,0x1a63551a3e8e0f46,0x5fa2e9ccf91f19e0,0xbc0d0e0000002c00,0x2d17565b8ae7c5bd,0xe299717038a09e0d,0xd925ffd20115b70,0x21a02a1ea57a72ea,0xf3a6c8ba18eafba2,0x8a2884d1a51a5145,0x1bde8de7d7944d61,0x309d28d28b45d77b,0x6d46945d3630d820,0xacd904159e208324,0x8ac8248adb880d54,0x1d4a74e3d1d74d90,0xf577d5cf46835502,0xb412a0d415562b0c,0x727fcbaf24fc70f0,0xe7d6c83c16f24100,0xa104e8364835142b,0x9e1220572d828aa1,0xa8a769515315b0db,0x4062d6f82bb0d48a,0x2230dc976588d911,0xaccc7d2c47888c15,0x2095413b506a808a,0x86acacea7bab8ea4,0x3a6fe61c7fa15eac,0xfa5cc9925ca5250f,0x2491372515b75a5c,0xb25cca6b9677cb1f,0xdbba972fe3de5b7f,0x2d97104104135104,0x56de096bc00055f0,0x6b4ce78ef07e96c,0xe5dc77d229e9b4f4,0xf2eeaecaecaecb6d,0x9f76596cbcaeeb63,0xdda69a5db0f6bb55,0xdd75d75168bdd86c,0x10566c820acf1041])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u3d2
namespace Cp9u3d1
def R:=m3 B p9u3d1 p9u3d2 95 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d1 i n:=f2 Cp9u3d2.safe ok
theorem a0:Q 0 [0x1b0000740741,0xa00840971a6802ac,0xfc1dc1d17d17001d,0x6ba030e8003a1d0,0x9a4f09a1731e51c2,0x63fc2633c26bbd26,0x7e4d4410410230d,0xd40622e7139124ba,0xc58f064ade0461a0,0xd6552e0220dd406,0x743b4a47a50798,0x727f48f718e23e90,0xcf4adf34d34d34df,0x4db4d34d34d5aeb3,0xcd58e2bf7db4db7d,0xb5479a9dfd29a3f4,0xe73ca65dca6afc5,0xf8870ae03e482014,0x209d06c906a284ad,0xc2462af96c14586a,0x2a2a62b6951f0d15,0x37c488ae88d1b9ff,0x38e232de231ce2dc,0x3f88c2788d53d3cb,0xbabb2bb2bb2daa7d,0xd96552f2cb2ccdda,0x69a6951f4ba99dd7,0x5ddda2f3de6dcb39,0x2f15e1df7611f76a,0x1f60000e800220d0,0x9fc09400250ee345,0x4ef83b854df8222f,0xa0075d4ce0220d0e,0xba9344e77cd395f2,0x4e931be9314e9307,0xe934bf7b4ae5329b,0x8749e8b48f23b1a2,0xef68fd16d7e2fa37,0xbdaffbdfeca703d1,0x794ec65344ed7ec6,0xd7d7fb5f0d86d46a,0x30d86c9249249051,0x1a28b45145109a3,0x4a34a2d135a31b45,0xfa253466603e184,0xd0ba203a507ebdb4,0x503a213159ff4792,0x9a27de94693de8d2,0x53699e7440677eda,0x516136dd275e991d,0x8c3655c8f8208208,0x37c5871b2980d860,0x3c5c6ca68b8d9cf0,0x1b0c0671e373337e,0x6b29e2cdb94e666b,0xca669d87636199fc,0x5bdf0d94f22e0820,0x82cbc4105145129a,0x28b45121a2234792,0x9a20344a68997451,0x4598f44c3dbc97f4,0x406894ca65dd1299,0xd86436188cb7a25,0x311a2232ce8f2534,0x40653c195f219ef3,0x6436df25311c8d7f,0xa8cab94f5feb313e,0xbb05e01d871b2980,0xd8603c5a2ca68b29,0x80f8651c064ffb64,0xdd166b29e2c9794e,0xc6536fe49d865361,0xd8f16f7d4647c8bb,0x2c8ec76cb243c199,0xccca68bcda2e468b,0x69a2ca641c7fccc7,0xbb4da68b1df9bfd8,0xe729b4dc394c6fc8,0xda65369b87ddc0c3,0x6082b36410567882,0x8ac56130984dd09,0xe6dd01daedb9b740,0x6131ae1377561319,0xee9ac63bb6e6dd35,0x90c5f8ac279b15fe,0xc5b90edcd8af1613,0x184c069315e13b4,0xa61301a4c5384db7,0x6e6d272324904113,0xe3b041249359ad86,0x30180db6039180d,0x8625c0603e188fa9,0xc8cd6c310e6b0fec,0x391fedb61dc06530,0x1c8db6492082bb1d,0x820924820eba9eed,0xb5d49bb4b6dd01d3,0x2374067b0df6bad3,0x49bb486777574c8f,0x50be7b0afaa4d062,0x309fab0e9919ed87,0x4db4c8f7611ed01d,0x323b40723c1a4c1f,0xdadba646936d9248,0x376582f6607acc92,0x4d66b6180c06036d,0x80e4603618270180,0xf8607cd72302ec30,0x1e6b6de2e46c36d8,0xe4603c1c8db6493,0x8e201d9c71249241]:=by decide +kernel
theorem a1:R 16 1 (p [0xd34d34d3,0x4d34d361361a69a6,0x80cd36135d019a6c,0x3616cbcd34d34d34,0xd361362e754d34d8,0x6186c3629f353faa,0x8a57457ba287d132,0xe89071ae25c37827])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=m3 B p9u3d0 p9u3d1 17 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p9u3d0 i n:=f2 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x359ad86030,0x180db6039180d864,0x380c07c31fcd63be,0xad86379adb78b19d,0x86db01c8c5f018ae,0xdb5dc4f11c3f0dc2,0xf5dc2707c1703c07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬c2 full b4 (b7.s1 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=m3 B p10u2d8 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d8 i n:=f2 jc ok
theorem a0:R 0 5 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=m3 B p10u2d7 p10u2d8 5 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d7 i n:=f2 Cp10u2d8.safe ok
theorem a0:Q 0 [0x3c2e170,0x381c1e0f0783c0ec,0x83c1e070381c0e07]:=by decide +kernel
theorem a1:R 16 13 (p [0x1713,0x89c4e170f87c1e1f])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R:=m3 B p10u2d6 p10u2d7 29 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d6 i n:=f2 Cp10u2d7.safe ok
theorem a0:Q 0 [0x8e1f,0x82e1b88e2385e1bb,0x3b06ec87e0787e17,0x80e1b85ec84e0f82,0xe0784e1380e0783e,0xf80e0782e81701d,0x9c07edb6d80f01d9]:=by decide +kernel
theorem a1:Q 16 [0x9,0xc5f19c1f07c5f346,0x705d905c5f19c671,0x7c5fc99492480715,0xc4f11d984576610f,0xe109c3715c570bc4,0xf0fc1f0dc4f13c2f]:=by decide +kernel
theorem a2:Q 32 [0x4b90e1f8fe2f91e9,0x249223c871fc871f,0xd2492417a4a4487a,0x43d24a2492890ee4,0x8ee8771dc6f19c27]:=by decide +kernel
theorem a3:Q 48 [0x4f97e3b97,0xe5fbac6f23c4f13c,0x7f2bcb72dca723ca,0xf11d92bca785229d,0x911e0fe9243b93e4,0xfbac6f23c6725c3f]:=by decide +kernel
theorem a4:Q 64 [0x446b9,0xbeeb35cdf37dd66b,0xa35c9f33c121ccf0,0x7133d129246398e6,0x398eeb23c5715c7f]:=by decide +kernel
theorem a5:R 80 10 (p [0xdf35,0xcbf39d2704a739c1,0xc4e749d44924f8df])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp10u2d6
namespace Cp10u2d5
def R:=m3 B p10u2d5 p10u2d6 90 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d5 i n:=f2 Cp10u2d6.safe ok
theorem a0:Q 0 [0x1998b03f05e07c04,0x7002383704e05d9c,0x1f8000780000003,0xf06e01f66402f000,0xf0000680002f04e,0x1d90ce007f0c000,0xf000000128007c0b,0x807d800fc99c01e6,0xdb24256564b64925,0x16c924524a25125b,0x33a6db66560cabb6]:=by decide +kernel
theorem a1:Q 16 [0x150a8,0x2500001914e19c0,0xaaa29d5542fc2ac,0x2a8af07f218457c2,0xcc227e4215c1b8a7,0x13e13cd11e19c011,0xe17c4b82f12e21c2,0xb82711e21c27b21d,0xe10ce30c1dc2f87f,0x3e007f0de15d017,0xee1bc2780cec85f,0x190000f0000ce82,0x7ad82f85709e01d9]:=by decide +kernel
theorem a2:Q 32 [0x1917e05d,0x6db33a6db6db61ae,0x33c67ec19db6d863,0xedb6676db655edb6,0xcccdb2af6c2fc03e,0x672cab75baf65b6d,0x9644ad99d36d2166,0x1845bc308af66112,0xf087f84238a711e1,0xdc5b816e27c4386f]:=by decide +kernel
theorem a3:Q 48 [0x24b2c91071ee,0x39c23b211c7f8ef3,0x46f9071af0838cf8,0x3fc7fe0cad3618fb,0x6c2fc1bc1ee35c7b,0x8cf1de68ef1933b6,0xc31f6db4376674db,0x6985f82737675baf,0x6db61ce86ba4c8e7,0x64678df437e2cca0,0xc6564b618f14cb6]:=by decide +kernel
theorem a4:Q 64 [0x32c4fdd6ebdb649,0x4c92489bc5124924,0x4dd2d12512ca2522,0x5325124a25125248,0x8923ea28944a2c92,0x4912f8a249244bd6,0x99224e887a58924e,0x47c8b91f21e9622e,0x43d6db65924a4492]:=by decide +kernel
theorem a5:Q 80 [0x17fcb,0x98afe536d8bb8d8,0xabb3b4db0c7ca2db,0x655cc9299249258b,0x79674924916758af,0x957c928b64922925,0x16ceb451d2452492,0x45299648a492c924,0x924b14f82fd0574b,0x6cb14fc13f6db6cc,0xe4964ebd957b6994,0x992493ad228e92c4,0xfe6c92511478b3ad,0x24529a2453ae28eb]:=by decide +kernel
theorem a6:Q 96 [0xb,0x28564b2852c67d24,0xa2d9248a49433ea2,0x4928c8ef258a7ac1,0xbd249226e65c9399,0x7447f6c65c8b997d,0xbad421e63d29924,0x924b2492d8975ed9,0xd6eb30e92c5be0d7,0x491872ce33cbf977]:=by decide +kernel
theorem a7:Q 112 [0xefa4962de92,0x48ef967875ceb957,0xd9249629e843a492,0x4b24924924945123,0x7e61c739cf0fec9c,0xf36e71e148e3e131,0xafca6db321fcd3c2,0xee90dfd0adb65a65,0x5a46fd24894b16f8,0x9249937f0b259f1b,0x734f8dbb399c6be1,0x48d3b39990aba4b6]:=by decide +kernel
theorem a8:Q 128 [0x555,0x4ae55a75e5555ceb,0x2e75573ad36cb24b,0x2492c65cff9ff2d9,0x6cc79efc7dcfb96c,0xb679f6c7bc8b9efd,0xbad621e79f650c7,0x5bac9caab9569d79,0x52524923be61c7b8,0x9712ec9d72ee3bcd]:=by decide +kernel
theorem a9:Q 144 [0x3,0x675baf6db655a0f3,0xbe6fc5bb22dd03c3,0xae69e6d0a33e9249,0x2294cb24524a2922,0x252d12db255541ea,0xaa61e15483c85515,0xe929924a186115f0,0xb30a0790977847fc,0x386666dcedb659d6,0xa6db4d96572ad44a,0xb8b275bae2bb2ae6,0x55cc7341e92c5bd4,0x4907967881d03e64,0xabec9258a7a484fa]:=by decide +kernel
theorem a10:Q 160 [0x45e5b2d,0xa17555cab4eb5555,0x513920a1f0513821,0x13a513d90bcc87d0,0xfe75e485f6ceb75e,0xdb6c082c92092082,0x33c9049241059249,0x241059249cb1cdf6,0x4ed34db6cb6ce3d3,0x6db6d99d26d8dda6]:=by decide +kernel
theorem a11:Q 176 [0x144,0x8048232492245456,0x4526da48844a65b4,0x91436015a8ac0669,0xb6d948a491555562,0xf0980c28e083314c,0x5d2c4820e27f81c8,0xdf2c8ddf64ed36ca,0x64928744325a6c73,0x5a6c32db2db6cfb2,0x76d3644e8bd0fa2f]:=by decide +kernel
theorem a12:Q 192 [0x4300250200226f8,0x889bd45134bf93b,0xa4b4a9bd25944d2f,0xa4894933a5f5018a,0x451492120997052b,0x82964ae965138524,0x918f592470412fe9,0x3c12527e58647e0e,0x5b6d140008123825,0x9c1271052392095f,0x47e0e32286a88199,0x6c0ab248a2b229a6]:=by decide +kernel
theorem a13:Q 208 [0xabd64c,0x3c1c96db64b24825,0xb24b96953c4b026d,0xd9ca5f03b1e5e241,0x6547838aa724135e,0xa7c1c5252ea3d30f,0x5244924a251250fa,0x175e49dc90543829,0xbc150fa185d6b19f,0x499e18742a2ba186,0x1871a9fe191440c8,0x9686032489150155,0x29103949245228a4]:=by decide +kernel
theorem a14:Q 224 [0x9657e92ca270a492,0x3cf965345248a273,0x438949f70baf3af4,0xdb732488192440aa,0x704138eadc1255be,0x194facb6da2af492,0xca5d4492afd947e1,0x2edb96082caaf049]:=by decide +kernel
theorem a15:Q 240 [0x34396,0x39ac2b50c3944df7,0x8e7b2af655e91489,0x40559148a4924000,0x8e2aa5924a45224,0x649148a491675baf,0x2db6256db430e84a,0x4fb85d6aaceb75e5,0x36dcadb44ae7ff65,0x7e7dc904f782afc1]:=by decide +kernel
theorem a16:Q 256 [0x845969108,0xe4b690402b91402,0x824501122822534,0xdb48a40000049148,0x248056a406,0x48b6c4e92402b8ac,0x669b6d8d372c6a8,0x6e269b945769b651,0x4000000121b208a0,0x82b00000002026c8,0xa280c072cb6db458,0xd18d074d8e6b6db6,0x422696d96db6db2c,0x73c056a26fb241db,0x639ecabdb639ec4e]:=by decide +kernel
theorem a17:Q 272 [0x49251,0x44a2492354d12894,0x484aa24a65364a44,0xa1b12560334c96c9,0x251030ecfb276db4,0xd943acf993fecb1d,0x6796cb6b1d3ba6f5,0x9eb3cb65b58e99d5,0x4bf92c752292638c]:=by decide +kernel
theorem a18:R 288 5 (p [0x8844a65b4914,0x36015a8ac0669b6d,0xb0cb6cb6594421aa,0x69b4922560326992])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18))))))
end Cp10u2d5
namespace Cp10u2d4
def R:=m3 B p10u2d4 p10u2d5 293 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d4 i n:=f2 Cp10u2d5.safe ok
theorem a0:Q 0 [0xee0de0be,0x9e07e0002833e67,0x5f000dc0000000,0xe001415f66402780,0x6e0000d000180a0,0x8e3067003fc03200,0x1b8000000bc04926,0x74cb013848a4003c,0x24a2c96027410442,0x4924944933162633,0xe4b013a1b249240,0x3e10410528416027,0x413390017004a000,0x2566481051442201,0xf100420410420480,0x7d2408025001944a,0x80ccc0001700,0x38033200017,0xd000180c19c,0x360190000b800000,0x1004a00001e3002e,0x6442a9a01e000000,0x88000000f80aeb39,0x5400007000000040]:=by decide +kernel
theorem a1:Q 16 [0x1aaaaa88,0x7aaa877aaa86782a,0xaa15e02ae8855117,0x7711d00330c222e,0xa1661ca11078610e,0x7c94218f3053cc0d,0xe21e20e1be17e13e,0x68aab22aa287f80f,0x7103bc0a2b228a13,0x1425c5169345160b,0x5f45067165a2c14,0xa1ff958a8128000,0x3dc32837c23c00,0x3c2aa877c2a873,0xab150df4a843c2a8,0x2f8800a1af190cf1,0x45145097145828a2,0x8a0af0514d160a28,0xa1ae82fc23c0019e,0x18e17e10e09ec8ac,0x8a16e02bc0a05145,0xf451451425c5140a,0x28a08e0574020102,0xba16eca09f66108f,0x3007f0af0a709f0,0x87407e001425d0c9,0x8f6421c0940000,0x1b8000180aea6620,0xfe80000004a0000,0xbc0159005077028,0xa0ce28a051415c51,0x45142628a2823820,0x5745028205744045]:=by decide +kernel
theorem a2:Q 32 [0xc306460c8,0x6a00d40025000a,0xc000b00016702bf8,0x61571861816d9029,0xe5b147c06a001b80,0x27e056c8024e3018,0x33809be0190000b8,0x5e004309504,0x1012f0b2044a84a0,0x22b000940023384,0x5c0000000088c,0xc80005c000034000,0x60060ce1b00c8000,0x5c00c80000400250,0x220467080093800,0x6640024e00180,0x4cec800c8024e000,0x8003223e2108,0x11f4042c85447e1,0xc3200211f6420000,0x16aaa0554114,0x50ff145028a284c5,0x145145040ae81451,0x1d0410c88787bc21,0xaf050b7140a28005]:=by decide +kernel
theorem a3:Q 48 [0xd38a3804,0xf11900600b65b000,0x33e00035000d,0x8b60b60019f00000,0x6019c000005c0,0x881281801,0x9900000000034001,0x90c805bc3bc00036,0x4060ce0000000170,0x58000d4003008,0xb799080000000004,0xa190065f3231e4b2,0x2ce90c78c1900507,0x670d8064002be00,0x61c0128000c,0x322ee08978c00d0,0xb3b020320014f000,0x2022009400ce4,0xc96d217f5615451d,0x903f026e06030670,0xd8016f0000002009,0x40180180bbb8c138,0x16f000000200940]:=by decide +kernel
theorem a4:Q 64 [0x1cf6469d2a2ff,0x81bf680082ef0040,0x325b4a824830083c,0xe3bf059e0ef88056,0x70000af800001100,0x75c000408b38014f,0xac0000088e78a,0x3b20be020860016c,0xb600000000005604,0xa0338002de000004,0x40000005dd505b2d,0x80005c0000005600,0x3320016f0000880,0x1a00000e38df8b3,0x9a37e00b9900015f,0x6dc03400360,0x35fb33a4db1bb4c0,0x664014f00002b000]:=by decide +kernel
theorem a5:Q 80 [0x90484,0xa82412512492096a,0x92096207402da009,0x28212a44af26491,0x27a52123e488bd03,0x885d4408ffe976c9,0x11fa0911ba08117a,0x5161300800b02274,0x43e42f0020f00120,0x10410410588,0x1d0510d400009409,0x40410410528587fd,0x6410158000940022,0xb000056000000844,0x8a4cc59602701229,0x804928b04b0138,0x4110924904a24998,0x9681c66118d4b013,0xa1b208a4354900f8,0xfbe1e71c71970008,0xc8fb8efb237ea8c7,0xe83dfb0f78c19028,0x219d8003ae00006d,0xc000d000c3800010,0x3384400d780b0000,0x200088c04183384d,0x80640035e0064015,0x8000200025001011]:=by decide +kernel
theorem a6:Q 96 [0x4102db20000,0x53c000bbc0012481,0x73a082414c92d905,0xa5ca2cc82da036c3,0x640d922df2d7591,0x67e458f916d64c95,0xbe2a745b14f2de2d,0x94788f847ecc95fb,0x3b61ff6525132120,0x57eb258add005b45,0xb450e96c162afc0a,0x9d2c28f821c0036d,0x99082c0a7cb6822d,0x96c013f0001a8000,0x20820b994a5c22,0xdac51e82287c813f,0x800012cac8277509,0x6d2c30c160813be0,0x4a00128000d4000,0x4a160ca40b6c8128,0xd400024924902,0x52496587fd0d9649,0x212a492892674589,0x9e323bc96027181f,0xd248244de92c4cf3,0x2d109b8080110952,0x12a4929924895e28,0x9252095404bea226,0x8891c121f51097c]:=by decide +kernel
theorem a7:Q 112 [0x3,0x284264e3618d5f00,0x67e0484b6889c200,0x1ab9a79a3a21f34f,0x24cfd684c7d02171,0x80c0d1ccff6c002c,0xcf8000008000,0x83f6cb2cca4068,0x760ce128db013eda,0x620749212a40cdd2,0xcb197c405dd24924,0x9449197c4b130c9c,0xc7f2089050452480,0x7e484c1ac81180c0,0x60d6450100b262ea,0x38c906408008c9d9,0x5bc00000000101,0x8b68c7cc5c90067c,0xdb2cb3392,0xcb32062de870ef61,0x2ec19db0ffec9050,0x20844c8400084a90,0x9504b187a48c1d24,0xb16fc16749183a00,0x50116bb200af8000,0xbfc005ee024104,0x1058b1d04ce4055c,0x53f294b8000959]:=by decide +kernel
theorem a8:Q 128 [0xebc60c8141,0x819901c3e0001a80,0x17b800900020012,0x8030e108928a0000,0x66e0000000025f0,0x86851bfec032003a,0x7004a00000004a10,0x8128a000005ce000,0x4a9265258e7e,0x24ca39749444b30e,0x4b16fad924922573,0x976432842ca2d718,0xe3d1c38c924a2499,0x89626330e4b167a1,0xb208a49224f49251,0x24b12c9a7e4b197a,0x2414924891d90ce3,0x7f2de03418264330,0x82de377c01b3ad93,0x2215096d6c324844,0x8a8926625898cc2b,0x1b7a1a5091036491,0x1fa00a1aa5124b13,0x228928b63674911f,0xa1a88208200608c8,0x89c71404012880b2,0x1c60004049251258,0xd7e28c8ef258abd0,0xbfe0a749244dfb6c,0x9635f547636054f9,0x66404fe1b6d899d6]:=by decide +kernel
theorem a9:Q 144 [0x24b24b2a90,0x8928003370000000,0x92c963df49249289,0x2c7cea658abe21a7,0x4a863a496cb1f3ec,0xa9f60bfdb6db33b,0x65b2c7beb1eb818b,0x7b6066f86a36db10,0x3a48240cdd64b1ef,0xc05b492886a84b12,0xc7ae84b016d16d24,0x8200b6916cb600cf,0x8000000092492662,0xda1c12c04e920822,0x91e7a4924a2d9659,0x4822948a488288f,0x3d44a29103040840,0x82084091e7a48012,0x8344a0d12800048f,0x1d04894b1cfc4b2c,0x61f10cb80000a564,0xf1ce5e164c1c63f1,0xdf9d7e3bf1832050,0x7066038fd803b700,0x58000128001200]:=by decide +kernel
theorem a10:Q 160 [0x24920bc582,0x4560278820884949,0x6b048118a488256,0x16d193800945b31f,0x2005b85b40f892c,0x7ff32c61e871d049,0x540f3f73071bf362,0x3a038a306703ef0,0xc80017b80000001b,0x7001a10410528416,0x36f4133901af004a,0x94095910636400,0x6a00000158000094,0xb9c00003400125,0x8ffcfdd24962df49,0x247ee916b887de12,0x5164b167a0822124,0x92c6dea2d9245249,0x251658dbd0411092]:=by decide +kernel
theorem a11:Q 176 [0x5555558a88aa,0x2f835755548ce8be,0x69e0018446745f34,0x744846705b340416,0x1801022f82dc25b0,0xcfc61b008af9555,0x502bca8372a05668,0x8aa278087eaaa484,0x4f05b84b6021b8c3,0x60111c1a0945b852,0x180c10fd0dd0bf60,0x16000067c000004,0x107aa22aaab30,0xf20540ac02d810b7,0xd564549540ae2a0,0x564e555987884e48,0x54b683f0984aa484,0x2724b65b063e0120,0xc216cb78b70019f,0x4a000000002400,0x15180af0c305507c,0x62d96e6000cf81a9,0xa0002b009492592c,0x65e9249443542589,0x641742580b695492]:=by decide +kernel
theorem a12:Q 192 [0x24b8652,0x2d7020091e924cc5,0x962cf01229008049,0x24b62dac8de86512,0x208208208c889c7,0x14004a022c871800,0x9245518a246488a,0xb1243c512a8abe43,0x4d1cf9150e74b659,0x21f02a7cb2cc86fe,0xdb4d115445555640,0xa815805b0016e1aa,0xab22aa815c01502b,0xcaab0b6152da3fc9,0x12b80c216cb78b70,0x27e00940000002,0x200004a151956057,0x86182a8fe316cb73,0x158027e06a6802b,0x56023ba4a24424,0xafd64b237a1016d,0x2a91492492491be2,0xd8b78288241148f3,0xe4920d644448118a,0x412208b6a2b0b610,0xc0565b45b2d8027e,0x56002500,0x880000ca327000]:=by decide +kernel
theorem a13:Q 208 [0x10410410444,0x45140019b806a200,0x4201125228001,0xa808812800000100,0x9004a20462220888,0x613118888a22602,0x1902b09be1100120,0x10084d74924b2c65,0xea24124a24946509,0xd6417434a8905244,0xa4359245533e28a2,0x3222ac493f144aa3,0xf90d4479e455255,0x50ac4cf555492eaa,0xa60e8d1df921552f,0xc410610491111450,0x98e0034d000004,0x297e302c7b861842,0xcc3825be48fc01ac,0x800b05ee002c0007,0x5c04208110945000,0xafc044094044000,0x102311104444,0x88c4445140c81582,0xbf08835100001510,0x4560004a00011012,0xdc0032b80130e000,0x54612e18655544,0x2a5bd15000ad2bd2,0x9c0068004a008a28,0x173800000009259,0x27d25d24962df492]:=by decide +kernel
theorem a14:Q 224 [0x6020c6ab0604034,0x6802b000001000,0x240040022b000056,0x3098b7a180,0x1d38025000000009,0x54602bc30c32a,0xc62d96e2a004ff00,0xac0005601204560,0xac00002000011,0x80831aac18100d00,0x1a00ac0000040009,0x10124f75112924,0xfac7fea258e7d208,0x329ee92f0b27ee72,0xe044ef09dec80c84,0x8f87de0438713001,0x8914933164b1b78,0x91480c821a84122,0xdc20dfc0d0a11229,0x331658dbc048a402,0x86a1048b7083771,0x86c139c05539c1b3,0x80124944921d323b,0x58f9d64b1afa416a,0x41d044842089450,0x337004a00000000]:=by decide +kernel
theorem a15:Q 240 [0xa5f9f69f6a4efb2,0x4904104171b20824,0x93b67dedb6398241,0x40a78040209d949,0xf6db0241040b7824,0x209cb1ce26fbdb6,0x981208204fc02147,0xc029644820a8b820,0x93b67dedb0241042,0x878040209c004a2f,0x864002c050f00000,0x400250155554f7,0xcaaa99eaaaaa0782,0xaaa78ea8fbc10aa2,0x2f19859861117863,0x30e853be1852fe64,0xa186a03c84ebe1c4,0xe1ef0808928a0000,0x66e000000097c21,0x208210242b40a23,0xf400065128340128,0x1282080820832919,0x59082c6de84a99c8,0x28380c83651d8025,0x1289591808306709,0xb00c80141c00c802,0xb000008025001011,0x840802890840912,0x2b250288fd000194,0x4a0d048044a21183,0x205044676012dc00,0x58000000102b0,0x2000ac2c00200001]:=by decide +kernel
theorem a16:Q 256 [0x14,0xfd28925374960702,0x31ece27038953fc9,0x6db6d81208219048,0x41202016c000000,0x400b253f04905,0x9041254fd644820b,0x24824e44820b2082,0x4ec4820b20824ac4,0x820b20824cc9f7b4,0xc090410e30e30082,0x5f69224104164125,0x6349041641049c89,0x41649049db29b82,0x4822ce0824a9bed9,0x4bf6db6d81208205,0x7c120104e7dedb6d,0x8e60904102ae0100,0x8276241045dc1049]:=by decide +kernel
theorem a17:Q 272 [0x31,0x6c00a1e000000ace,0x482b0e0824ac78b1,0x63e4d012c96157c0,0x57f87438e70c4e18,0x4924104105557704,0x1249555540ac0540,0xac65561c2aaaeaaa,0xa858705b2d854f10,0x4115fc2a3015e186,0xaabb8c5bd15002a,0x381a9a0002b00560,0x6c5b2d80151c0000,0x159c9059055bc12,0x76480752b7a99603,0x12d2af8186242430,0x2021b67dedb60482,0x8017008041206c3,0x6000000009000000,0x5b2b392082aae092,0xab3a4a27890553c,0x760aaf83b689bef6,0xd812082151c02090,0xe00255754fd9000,0xa8e00000000025]:=by decide +kernel
theorem a18:Q 288 [0x62410590,0x492712082c82493b,0x44df7b6c09041033,0xe010b3e010360632,0x4000059f00000003,0x18c1380000009000,0x1b12f60000000,0x2500000059759700,0x5c30000000000000,0x1861b6cb6cb45901,0x81000000000318c0,0x30c00000,0xd0001860250000,0x28bc0316f,0x54050f000000011]:=by decide +kernel
theorem a19:Q 304 [0x8a6c4824eeb7,0xe0e20e102dfe5000,0x3500000010a9f,0x820b209249200c04,0x2009b09800001580,0x430950951a1,0x5b7084a8d081128,0x128058940940444a,0xb25092082c82b6e4,0xc58f56f07244820b,0x20824c2a6e68208e,0xf824924e84d24105,0x924927689f796d36,0x39ed012082190085,0xaf04e7ded8120821,0xc601008271a4820b,0x24924a9ba0411bf0,0x495972767dedb6c0,0x9041035e010b4e09]:=by decide +kernel
theorem a20:Q 320 [0x572aa5,0xe4820b20924a355c,0x6e4958fb84c06031,0x904198c5225669b0,0x250219008242f7e3,0x72ca234d3728aed3,0x6c4920828b2082bc,0xf8ab957dc2603018,0xc820cc648912814c,0x820a252efcd8904c,0x9c12710729392082,0xc8249313c482098f,0x83883a67dbec9041,0x4c5c12744b289e9,0xb639ed8120820a7c,0x20104aaae594595,0x89a8baeb69b2e7e2,0x49041d4a5c104926,0x4562ebc5644e4351,0x281451e082b140ab,0xb2b0d513563ee130,0x180c28704184e597,0x3e26fbd81208209f,0xc02171c029249240,0x94b441641149201f]:=by decide +kernel
theorem a21:Q 336 [0x187d4dd8dc104c1c,0x1249058df6595cc2,0xfb6d360482082ff0,0xc5e0104c8ae80940,0x8337008c403155b4,0xdb1cf02410417780,0x40209915d2025020,0xb9c023100a510cc4,0xf128a25df1940097,0x100904089248c3f2,0x488144a2df04158a,0x587e4cc2f8904b5,0xc12710649159a486,0xa25028b3c105303a,0x648acd138baf21a,0x8940a2c704158a06,0x492444a05197820a,0xc5032450d8ac936c,0x8940a64105307a5f,0x74a26074b2ffc512,0xc4a8a12f14482925,0xf7481895c9586a56,0x3ee130180c641061,0x32286c8ae9a1a094,0x82bf008c4032492,0x225028adc1056281]:=by decide +kernel
theorem a22:Q 352 [0x1033041041,0x191138e280800b00,0x2c871800023286a,0x50980c06338198cc,0x9593604c0438c38c,0x231241641271059,0x3c90413570490593,0xe1208269e0e20a93,0x45ca809408040ec0,0x2095b3279208268e,0xb1f829264f4944d,0x2491b89c099f8ef0,0x3991f0210c254104,0x18fc20b9c4a1280b,0x3e0002504800d964,0x9159a486a2502809,0xc1056281cac352b1,0xf70980c063208309,0x494512c4c0925868,0x822845249229344e,0x43512814c820ac50,0x322514ca6911a094,0x864023100a555d1,0x284c94780c670309]:=by decide +kernel
theorem a23:Q 368 [0x1248ac9a435128,0x14c820ac50282512,0x896264292482c814,0x114924d8f1ade120,0xb20b3b824c6b74a2,0x89e2416bf377059b,0xc14926b749289a49,0x2e713816af6a7c0e,0x667c0920b2083883,0x248a244a05320829,0xa5d32bc922b24d24,0x35128146de082b14,0xd3e973264a546f31,0xb4a4697c94a81c94,0xb0d4d1f34ba5d902,0x8a5cc9b9492e6591,0xa1f2491e5132e498,0x1d24b6272e61214c,0xb8414a88528c133f,0xe5ff41074000012b,0xb3340f20251343ad,0x32f124b72a2519df,0x12414932ba40c8a0,0x4cfea4c64d229b95,0x162a25241024a251,0x28818744cbfb208c,0x8903364b7203a99d,0xd40312d337e66765,0xf1862725b9d811b2,0x5cc9924919666819,0x195f2491e5132e4b,0x149140ed89c0a071]:=by decide +kernel
theorem a24:Q 384 [0xc482,0xb20824e4b6d96c8,0x120820e9c021bdc0,0x2040a08000000002,0x4a10025004a1,0x3a3654e627410740,0x128094c94490c,0xa20adf12524c9400,0xa64377804620149b,0xbd2482490252586c,0x822925248ac9a435,0x12814c820ac50373,0xcb661fdb66e7c013,0x9764020918806e63,0x36fe241641271052,0x6e76df5cb4936bc4,0x96270271ece6cfc0,0xec524824902525b6,0x88229240a9245222,0x502990414d0e8189,0x4c48209bf8388294,0x494491a8940a1de0,0x5628149095249025,0x24b6d8988229240c]:=by decide +kernel
theorem a25:Q 400 [0x9,0x249103225a032488,0x182452000a890912,0x4a480881180c0444,0xe5f0100c9118c906,0x49248e5e8112210d,0x9000601097a49225,0x64e4488401549208,0x377a496d92cac355,0x8fb84c0603190418,0x4b83a592cdcee4f1,0x2c0e04efd9ce2f81,0xc4b83ecdbfb09760,0x482086438780412e,0x4fb2b9b5f69b0241,0x41db871f0082427,0x1719c3c20820dfe2,0x559b3d04081a8025,0x2594000117353f7,0x704164124905c1f,0x2dcb2410596ff049]:=by decide +kernel
theorem a26:Q 416 [0x4924b,0x48a49024748ac8a4,0x822c420401245248,0x14822c5492488940,0xa41704158a72f924,0x91128147be082b14,0xc92225028f5c105,0x629cfe4922922920,0x2925144e7eb13025,0x8226208a12480881,0x180c0444e7f0100c,0x9118c90640e6f965,0xf41a480800000034,0x49800000000a4,0x8a39bc52452405cd,0xe480192440c12292,0xc92444c914901]:=by decide +kernel
theorem a27:Q 432 [0x1430c2016a1,0x12a27138085d7e18,0x695e1c125897b087,0x6034a02490c22e42,0x75f8b18d258054af,0xb042501d1c000002,0x50044e264820a138,0x24bab8aeae4b8062,0x1863192f120800,0x59f000940000,0x87438e6a270c2492,0x82082aa0f82098d,0xd3c0c318c9663241,0x580480167c00,0x160002118600bc3,0x8442e9e312cc601,0x603a380000580208,0x2082982089a7e280,0x8001a25642d3800b,0x14421128b2cc4e,0x50008c3ea827ee0,0x824e2e6f0686c881,0x904021b2000ab245,0x22b228844c0e8409,0x44944965ff152464]:=by decide +kernel
theorem a28:Q 448 [0x102890520116210,0x2009042414670417,0xa7797d80753d3a58,0x25e821a26c46040,0x848d0327920a2f82,0x92f3fb008a79f4b,0x25e258846cc8e30,0x2061b22b80164f2e,0xb1f9bb05816f2e8,0x225e034034b301a5,0x93c3920a27820bb,0xbbc7ec03a9e3d2d8,0x12f12c4268d9dfc6,0x40c48d911d6cf0e,0x4820a1f82ede0a49,0xe1d24a26924b9c4e,0x50dc7781ceff819,0xa2e5291128140a17,0x8ed029d9c00b6777,0x6125dbe1d82c0b7,0x774112f01a5c0697,0x6034a92482425412,0xd1231a482184a820,0x83b78413b3e25094,0x59f000128240965]:=by decide +kernel
theorem a29:Q 464 [0x249,0xf5c2512516c56e60,0xa2a524888a105111,0x4551442a6278a0b2,0xa845240a08b1524,0x91220c897de2d642,0x5c4ac8a404906492,0x292050225c58c081,0x924926ce289f5e48,0x4b89f3e2d557b375,0x758c48c25c2592d0,0x38a5b98a21227c74,0x12c2496395d8130,0x10e3008046380c31,0x8c9789040004a000,0xa3e0000000010c3a,0x438e6a270c309248,0x20820aa8fe082637,0xb7c0618c64b31920,0x80002c07bf00051f,0x24000b0090211,0x8639805e1842217b,0x718966300b01ebc0,0x580016056249244,0x4a05237820ac5038,0x8bb39880047a7831]:=by decide +kernel
theorem a30:Q 480 [0x82083186c1,0xfc1b815c17c13c06,0x411307cc51301006,0x20d103e01102e310,0x480765a2695db4db,0x60482084af008244,0x7e872c73591ce18,0x7289bef1cf6c73d8,0xe64920822b4a7041,0x8077ff1a61800062,0x61f54149704,0x12497df92244a053,0x2082894fdf249122,0x502990414fee9f3e,0x48912814c820a253,0xe3a1122a2d120804,0x9204410410490451,0x4040088088000008,0x464891923f7e9140,0x22607081004892a4,0xf0925165ff513f38,0xa2c80a89fbd6a4f8,0x9655a5142592c905,0x20604fcfa48f8fa4,0x524112fbc4081249,0x248a3efc8919162a,0x47df176724c40540]:=by decide +kernel
theorem a31:Q 496 [0x49149240a4,0x8148b1810324522b,0xa604a04320104887,0xf522ba4d01281098,0xe010488771041841,0x411450100008a20,0x2061a4c30000,0x188001a00000c348,0xac040000c4000d00,0x106082784986000,0xc403400000001,0x6068413c2456020,0x188068008048,0x490d8a1bc11048,0x179cd86c5227f756,0x30186c04c6a920c,0x924361b143382209,0x113227f756030186,0xc04c70920c8a2566,0x9b604a0432010488,0x5f10410be342bc51,0x4500000000000044,0x10418c34427c9044,0xc1f0d50100620d12,0x80b5e0d000289a6e,0x58d469b945769b62,0x4904145904183f83,0x7914364564d34341,0x28109be01188847d,0xa2c6bef1bb4d8e7b,0x241043201102e09]:=by decide +kernel
theorem a32:Q 512 [0x4524,0x8a49162a48a48919,0x2458a922091ca48f,0x8fa04a04888b1091,0x49148f8f220848,0x995e282498822c90,0x9602b88114920520,0x8b15225b94908905,0x11e9258e311f8ab0,0x624b1889a288fc90,0x4b12581b6d8a0148,0x66310fb00ea8874b,0x4bd009b11811a4,0xa34020c13b849860,0x3100d00000,0x2450d9159b4c09,0x4086402310088303,0x4209e122b0100000,0x3100d001009000]:=by decide +kernel
theorem a33:Q 528 [0x8123a48f8fa,0x502444588408024,0x916ecef01045916f,0x212c025e25c53866,0xf022ff601d516e96,0x9789714e366671,0x810312368af1229d,0x97c020118c014820,0x31004091d2489fd,0x29008b108100491,0x2e00afbf80c40188,0x1580225d51710,0x4091d247c7d0290,0x8b1081004924914,0x89752458a9225e49,0x8aa920b2492d8adc,0xa51490290458a931]:=by decide +kernel
theorem a34:Q 544 [0x240080003,0x4000000840649601,0xbbc002488940a641,0x512a27ee60b2082,0x49312f2491132492,0x2aa4224528b4850,0x915804821aa1122,0xa2d1008d58048200,0x88cf05b84b6035f8,0x820117ed6e48319e,0x824c5b88cf05b84,0xb7086af186c139e2,0xbe184684d8745618,0x5a9c084d84084d86,0x1118f24524914822,0x6875240115128048,0x11a22c4204612480,0x92232076448c026,0x8a44cff0247491f1,0xf40a4022c4204012,0x45248148226578a4]:=by decide +kernel
theorem a35:Q 560 [0x1b3ef6d9,0x6cb9048208507008,0x9170484204109502,0x2049a3d025032820,0x941a2500900804d,0x8612a12a34211be,0x10951a1022502500,0xb12812804032c490,0x823fd4501892994d,0x9292290d5669b025,0x219008907121f14,0x420907514062b019,0xa6da6491aa689486,0xa04a04320111fe23,0xdd486c12a823dcd4,0x6c12c02269734190,0xd8b6e6c91250d892,0xb34db24094086402,0x239c477aca424820,0xb20c6f92a4360304,0xaa08e7351b04a0c0,0x4089a5d580c061b0,0x18df849040134008,0x340000008030d,0x897b600000001bdc,0xd00003689bef6,0xdb60482084ff0088,0xd7008186c4b31920,0x80000580480235c0,0x160002118600bc,0x34308c7318966300,0xb001600ac00002c0]:=by decide +kernel
theorem a36:R 576 8 (p [0x45225669b,0x25021900824493e,0x372ca2371b945769,0xb624904145904191,0xfc712082c8209200,0x61cac352b1f7098,0xc06320833108408,0x208409347a081940,0x128344a00008351b,0x8d49586a4ac7dc26,0x3018c820cc44104,0x104b4b4e022089a7,0xe226020006a22564,0x48b80482c9008051])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=m3 B p10u2d3 p10u2d4 584 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d3 i n:=f2 Cp10u2d4.safe ok
theorem a0:Q 0 [0x28140,0xc056423e00140a2b,0x228a28a2845c5145,0xf4514515d140b850,0x2bbb0b4aa3b55954,0x509aaaaa10f1420e,0x2c07f8a0aa432183,0x9d53553456556552,0x19a3b19831d56555,0x486aaa33057ab015,0x7d21b6d5560ce02a,0xe4c660875610cf73,0xcf541808cd262815,0x508780aaa02a08a2,0x837c514534514509,0x8a28a28205058a2c,0x7410450838aca077,0x835d98417f050538,0xa10a2800b8155555,0x7fc10aa0f735554,0x4541deaaa0cf1b2a,0xb70550013e02ae8,0x7f163a00a2aa28,0x1426430738445104,0xb1556554422283,0x7c035c4067816915,0x1145098a097145a4,0xd16916d140ee2c09,0xdb050078a3306388,0x40505fc6416f90,0xa28a0971451752a6,0x645468a281be0a29,0xa28b05145140a330,0x5780056501414e01,0x3e0515914517d145,0x14504b8a2ea56145,0x140ce28ae8228228,0xa08f140a33043802,0xb200a07f028a0771,0x451591450378a28a,0x284c5140ce0815d9,0x114500383011524,0x844932b018989017,0xd323b580afa24560,0x27a4100fc5001708,0x9492028d48470c12,0x6451957accc6b80b,0xe30c2ea5d023a473,0xa9154b22daad1405,0xe851401fa9a52405,0x186642382128a301,0x5c6a5338659d5a97,0x408e8dca91404eb3,0x229a28ba9c4e2594,0x932191461860412a,0x94c8a3013c61ae24,0x22b22fb9d4cea5d,0x23a64500fac28a4,0x8a0ea76071381ced,0x20379000000e8340,0x9009401a84c06250,0x3f109a40aada553,0xd003ae80dc1a1d7,0x5a603a1d0e8140a0,0xac88050051405e2,0x8a2b228a2809c514,0x5098a2807c502bb2,0x1450038848a00cd,0x260064002c2a9a00,0x2e28a00f1b0a08a2,0x8a00141028a91001,0x153a0515d028a007]:=by decide +kernel
theorem a1:Q 16 [0x28140a8,0xa05640b05145143,0xce2a16982a22a169,0x1451450ef8a85645,0x17d42c828b05488a,0x267140a25f02816d,0x88a0579b2287987,0x18a25779a224f028,0xa2891c38e177145a,0x45098b4b22db68a2,0x81dc51405e2da285,0x1e9458a050056401,0x4014511f8a28a227,0x145145f451431e08,0x15d9051510450410,0x29220228a05040a2,0x370e3149028a22f1,0x451444e28a28a131,0x450c38228b039050,0x45045142628a4830,0x1145140a300f302b,0x22a1450e78a28a1c,0x717214516d14516d,0x145145270ac8a2fa,0x28a28ba91443e281,0x442e05028140a041,0xe2815e6c8a207798,0x7fc0a28a1df0fb85,0xdc51451450ab8a29,0xb68a281bc5143dfe,0x80c525916d1427e2,0x8140a00ac8a00a00,0xa2879c5159145645,0x1450ef8a28a28a2c,0x14114102bb200282,0x8544102ba05140a2,0x8c001590eb802a00,0x51591451439e28ac,0x8a2871c5c2b228a3,0xb145140141045040,0xa4ec0815d02822ea,0x450df8ac86450db8,0x140a05041228ec35,0xec8a050e31434e19,0xf0cb92011431ecb2,0x2fa2861c2fe17715,0x9159147628b68a48,0xa0819c1145a45045,0x742de1671411426e,0x2815000564016002,0x8a15f1456451450a,0xb8a85645142628a1,0x4f92400574502ba2,0x3a2a440a020c8000,0xb051428e28ac8a28,0x4fc45111451426e0,0x2920028200a4c904,0xb422284109198884,0x45082111b5171142,0xbaa992935532d16d,0xb60a949043422284,0x1083586c44508211,0x1b5170d42aa62968,0xa68a6aa63301345b,0x6d9050522632284b,0xd5093a90847e0500,0x4058a4825a104152,0x119198025e105684,0x641422f2528c09da,0x316409da85568b4,0x8a860024e99140a2,0x8a11782e42d22a82,0x8a85155b8514517d]:=by decide +kernel
theorem a2:Q 32 [0x124c8645186,0x19d1aaa53228c31f,0x186b862e35159147,0x79d4cea5d0238a16,0xf428a2ba2823f53b,0x539da461eeeaecae,0xcaecb68c1dd17f8b,0xdc5df28b9e505d16,0xfd22d7a690459ee8,0x59dd75d74174502a,0x1aae0108451458,0xe28a68a853451426,0x28a2c15114014162,0xc11d161a28492091,0x1124ca410d03890a,0xfd985615ba5a9891,0x5855ea2445140410,0xfc2452b51451442,0x68d28d28a28b22c7,0x4457faf28d213a40,0x8e8a203642bf6da1,0x3a6949014619908e,0x84a28c2b71a94ce,0x2ad4bbab5a97408,0xe8d142aeb3229a28,0xba9d4ea594932191,0x46a461811aaa5322,0x8c2af186ba060115,0x917dd4bbab4cea5d,0x23a6450a7a14515,0xd141c0e76969e073,0xb480dc5645160a9c,0x3229f84899d910fa,0x5437fb6d053e2815,0x9028198205640140,0x14512f8a28ac8a28,0xa217145145098a28,0xa1b7040ae8a28a2a,0x2051452e08149101,0x14514516014113bb,0x22374a86be060920,0xc1808301451f80a2,0x871020086709b00c,0x80041e0064015800,0x40048008088aca,0x15e6cbcc5170ec3a,0xe28800a80a10a054,0x5440859000228a2,0x571451591451440e,0x2a159145098a2869,0xd4151040ae802820,0x814910115222b200,0x4f365e6950cfedb4,0x13fab0893d50ffa8,0xc865c0a07f140a14,0x428150040a277137,0x81612051447e28a2,0x88bc542d228a1314,0x50c3a14515d90504,0x5041145241808a91]:=by decide +kernel
theorem a3:Q 48 [0x2478a05640a0,0x660815917222b800,0x5145f4515942d228,0xa28a38f1451436e0,0x52465851490e3022,0x8a47f04020574249,0x442d21623b85a90b,0x12952b111e288164,0x7df92c3cf41af241,0x4924307140b8010b,0x2110fc0045159170,0xac8a291bc5145146,0xfe28a28028228a1a,0x7585568149050208,0x40ae80108152832,0x3119c60312802104,0xa2800000ddc00000,0xbff6d961a90b6c,0xca8a2ac025330e03,0xd7599c1d599c06df,0x83ae85140d81189d,0xb52303b538617ba4,0x45f4ca648aeb2227,0xe58144a1da6488ec,0x90fd64e347124072,0x5023ff647ce3bc3b,0x4ce1e38e9c6ce992,0x1b869c85f867e11f,0x2414e0ec427a5178,0x1c41fc0e1938c7c5,0xdf208198c8820061,0x235b482f19106b4a,0x2e02603a82358c88,0x9c6ab889808640ec,0x4a190e3009008041,0x3b6596207ec0bd81,0x1d2c73547636035,0x7cb32197009f145c,0x36db0c5f6d48a050,0xac8b90ffc0028b,0xe8a28a28edc51450,0xc78149072c282282,0x8040aea0281701f,0xb8147de3e7048145,0x1efa175285149145,0xf451451475e28a28,0xb8504114114516fe,0xc280032190001401,0xeb80ee6409401439,0xf8322fa051450e82,0x43ae811c32096407,0x5d16ba4a9128a30c,0x29c082552879e28c,0x3c7190eff1201147,0x6e28ebf3aa91430e,0xb0b48a48a0e0713a,0x9a406fb0a000e894,0x32197590050074e0,0x3a250ee640142ff8,0x3a28cbc322fae8ec,0x51400e875d167875,0x91cf8e5c71f2bb2b,0xb28e1dd946fe3771,0xb78d9e5746bec8d5,0xe50e385de97469e3,0x4708b825dd75d167,0xb228140005650146,0x7e0014519ba15914,0x517d1451451978a2,0xea50b89028228b68,0xb80a480402057520,0x2090e895200,0xc9c024022912817,0x3ab02eea5d167aa4,0x3a012010e8740209]:=by decide +kernel
theorem a4:Q 64 [0x54f02,0xc02b23302e451f8c,0xe42d228a28e3c514,0x51442f0514d17299,0x9155b8514a8f0514,0x54820820ca442084,0xaeb4d095d29fa342,0x942c50f4254ce404,0x1e0320d004a0904b,0x22e10009e719c85a,0x451451bf8a28b051,0x451440ea664514a6,0xe2a828a280220314,0xbc0d4c06e0824200,0x6ee00001a001b2c,0x35396532cc8c07ae,0xb2d4e036f59e6851,0x743b6276a76676d4,0xec9149d228fac8a2,0xf9649143de6b2649,0xdf89beb2c8a0f895,0xe4d71b3ac856ef31,0x3bcf3cc24e0bfd9,0x927bb3adc4ffc4b2,0x128952050b13dc60,0x96277ad4acb133e2,0x79a79a4925b2c4e7,0xd8137d0952c301ab,0xad96a43fea02dc51,0x56caddb6ccec2800,0x3a2501d005009ae0,0x3b899e3131c0143e,0xf83a292fc0ae8a28,0x741209743ae8b5d0,0x1600f301e71e685a,0x521451497e28a28a,0x1ef42a145b45d48b,0x514549248449329,0x43131225ba4cb30,0xe4b12bd65a25810b,0x514049109044a749,0x32191461a908e0a9,0x4c8a312dc6a46b86,0x645f73a916752e81,0x1d22cb2a96450f3a,0xd48a13145db539da,0x493e92a44a28c332,0x11a59c1522514625,0x78d4a670ceaa73aa,0x9ceaa450efacc8a6,0xd203145db52cc800,0x744a0000104c82d1,0x280094e0120196d2,0x49f9481553103487,0x43a1d0e805d041ae,0x80c3a01201008252,0x410490512640670c,0x301aac081a8a2e4b,0xe7d0bb2492a52a5,0x2650b485a9182c49,0x780149265123d251,0x1292c45f8a330e4b,0xe5d06ff6492430f]:=by decide +kernel
theorem a5:Q 80 [0x2b285303c256,0xf828ffc502842800,0x5155140a05098460,0x80555914c1e05a55,0x44c0e20145098b48,0xa88a3b7145a4d144,0x7e2cb4506522da28,0x21382ab01aaab893,0x5554bfea8d0904d8,0x6aa284e2b111452e,0xfcd090402aaa5b73,0x5534d35e6a8fdc1c,0xa9cf654107056454,0x954509c06aa284c2,0xa29a151426098aaa,0x5ff8a97dc915588c,0x54bde5d784c1f7aa,0x4aa48a5f725179cb,0xbf0169e12b3c147c,0xe2e171385140a284,0x14bde0bce0bbf0,0x1452cf8a28be8a2,0x8a1ef145350b48a2,0x84c5147be2a16980,0x815d145145140a08,0x301145241808a891,0x5514d02b140a1310,0x4041229aa975c502,0xb14173cb8f09008a,0x1309965c53450984,0xc0629a287bc5098a,0x28a5bf16022ba138,0x18a2c24504260c04,0x5245545442228142,0x62080954b6e11155,0x2d78a0b4e2120509,0x967cb2e2a309b451,0x451d78a2da68a2c2,0x4509c1490944a908,0x5a42c4f70b258b1e,0xb5312cb0f3e211ba,0x55249249449163d4,0x4b13122bfa2b7959,0xf448a5878ea2818a,0x4829229029224492,0x1325b22325a05112,0x22224100c96c9140,0x603215de3255f514,0x5640dc648322480a,0x30d4847048b0e28c,0x57f1a94577c30b9d,0x48ea5d023a455b48,0xa22f5a9142628ba9,0xc4e269144005c8ad,0xf19c851451db8a28,0xa2889e0a2fa28385,0x56ccc8aad045828a,0x2a02c01e60159e15,0x7c9155285143de85,0x1451451d78a28b05,0x145828a2a4804a20,0x25c30599019c32c3,0x9f88542a492085a4,0x2d485a989158aae1,0x22a7a512292c5275,0x32c3978843e8d492]:=by decide +kernel
theorem a6:Q 96 [0x124824544,0x91b9d236f84b130c,0xe5a758afe96a624,0x561e3a8918b51452,0x41491290295a2814,0xa82a0d54214542d,0x3054451621691454,0x29a28a13145428a2,0xc9124920914924c8,0x5b25896e96a62472,0x5ce856257a5a9891,0x4851525114601420,0x84888a1052221145,0x941308ab46aa908a,0x150e7e434d164152,0x88c45544268b88aa,0x62291e4daf1188a3,0x22a6cf8a22a23222,0xac46878a2550e5e4,0x34d133c8aa42aa6c,0xf1404c2213821ec0,0xaab229a9c0a13551,0x33f880514262d22a,0x2133638a38f145a4,0xd144be2cb45968b6,0xca45f4266bf82a48,0x4011a5049983056a,0x450933a9529154b2,0x2a56ab54d9532988,0xc46488c4558a28a8,0x4e229135b9abe22b,0x988c451562337c51,0x14caa647462f88c3,0x5179c8aa42aa2814,0xd4e0509846081555,0x955145e622a28a2d,0x2284cd3e697146fe,0x28b49a28b0506f8a,0x25716d968a8c1623,0x1110410410231106,0x8f888a622222aa28,0xa8a0006ee01a6800,0x91a1d233facb5a,0x9133ba2f2499337b,0x2f349c6abc65759e,0x78c4e36f1b3ad4a4,0x596572cbcd3cc4ae,0xf30984bc1afb017f,0x5ba988c444104104,0x1ada66788809c445,0x3351191138d56a00,0x250116438c000249,0x4492e52a523c997d,0x2662c657491e64c3,0x574914522cb224f4,0xa033d5b026b2b752,0x2aa2a211140ac509,0x882054c9e1115532,0x38a1e620142663f3,0x1b8a8cb454457426,0x2985c516d34515d8,0x284e0a92a44a28c3,0x5211a51782a518bc,0x518c4e3528c3f867,0x4530ba46956d2289,0x1d6a4509d28b145d,0xb534927c502806aa,0x20a011453078a28a,0x284c514514102ba2,0x8a88a21208228208]:=by decide +kernel
theorem a7:Q 112 [0x3a3b2282ca14cff,0xb28a3f054457140,0xa22141cfc0152484,0x4932821898919dd3,0x30ac5174b73122b1,0x13d448a0b5145010,0x44840a52b4925124,0x96252373a64beeb1,0x63d2d4a5888e9450,0x3241491292b52422,0x45448e6e96213a48,0x1493312c4c66158a,0x1e86942440d9244a,0xa1a8ac8af3671c,0xbde705443f140a20,0xb040214920911124,0xca08626247274cc2,0xb141d2d4c48ac427,0x416a28a020890814,0xad15322bcd979c22,0xe38f90dc542000e2,0xe10ac8af38542f38,0x290bc5004000a844,0x14ad243130250258,0x9fe923105aac41f5,0x15a01c5c54813243,0x42300a1040886c66,0xd4509c610065b69,0x99e1a8d14d54c640,0x2ca8a98a5a2b8e0a,0x28291324643300a1,0x408265b19835142,0x718448065b6999e3,0x22b22faa98ca8a98,0x818edbab15c70524,0x5050289922311915,0x46289184c3623222,0xac470f88986c4513,0x2fc3553551da273c,0x454440f88986a26b,0x13fc84aa0f748a27,0x6d92c70fd8caf951,0xde04dfc84b966702,0x3ecb40f0a0efdb1,0x3b6d0dd1188c4649,0x158a28aa21345c45,0x2270737fc4513cc8,0x8ab11b9e22622954,0x3cf90d444ef22a94,0x9244622ac5103098,0x8a28b88ab1226f73,0x77c44c0510622880,0xe22ac46df88980a2,0xaacaa5af4587888,0x9be4255050289140,0xa802155550890451,0x4c1e2a169145098a,0x2a145098a28ae8a0,0x8a08b05848301045]:=by decide +kernel
theorem a8:Q 128 [0x124100a,0x1040826483514208,0x900cb60a29aa1a81,0x450aa988186da031,0x6db6424505028992,0x23119153e3c51030,0x94499119115623a7,0xc44c062289b5e2aa,0xa2abc80a2a224bc4,0xc351018a9e42550,0x5028955555954556,0x1f1c135555547470,0xaaa9b3cd35534d5,0x4d3552a7aaa923c1,0xa82c53e21220855,0x3df820584f7e2b21,0x9f59140a0e4c1048,0xa0502fb0b22805c2,0x480453c7839f817d,0xf4d7e2b2282c8ac8,0xbeda0314a8e2b228,0x229be80c514523f8,0xa2fa492282282292,0x28a5c54104104820,0xa2891c1d0a2ac4f7,0x8915a9891588ef16,0xa628a062c160a0a4,0xa44a40a44c91108,0xc02841020988c460,0x4450a226031144df,0xf11159142689ef11,0x511ede2061a8c0c5,0x90914140a2514514,0x4268d28d20a28a2c,0x9e1d139bebca20d2,0x13a4a7e8a20b228f,0xb6d09834d2926432,0x28d48470c0825529,0x91462138470d7120,0x115917dd4bad348b,0x2cea5d29fa645143,0xa445145245070348,0x389a49c0e7693d7a,0x28a2ca2c84d1a51a,0x4144944768b277f4,0x484faf24a2084d90,0x980e93d3a2c9e7c2,0x7692130690693cba,0xa281590288083551,0x5008a29a9c51453,0x45145142628a28a2,0x8205745151028a78,0xf144241040c04180,0xa787c053bf840135,0x5830201a00340158,0x400090010050,0x28a01aa8080a29dd,0xc514534514599f8a,0x20a28a13145028a2,0x8848a05545342228,0x14262080954d5511,0x40ac554e5e212a8a,0x13451629a284cd64,0x5345099dbcece29b,0x94451452378b050,0x98a2c24509c14914,0xa8006aa02008a29,0xd7c5145345429a28,0xa131451453ab8a05,0x401411608483010,0x420800900a0091a3,0xd0a2ac52f4b53122,0xb119d4413b051404,0x11210213a9265258,0xe9f12651d1d24222,0x52343a66158a4eb2,0x588be905a8082242]:=by decide +kernel
theorem a9:Q 144 [0xb009227d12f8094,0x12802500000223c,0x1490411510e28ec,0x104524104219d095,0x484a92cb21fd289,0x207d2c0e27021bf6,0x70381c4a433e12ac,0x27682c3043be5b6d,0xb404824104320100,0x824243f8c8770829,0x4217c20b912a1289,0x4205c0004b281280,0x4920821b76492410,0x49242002c00000d4,0x1201147610de0,0x100825219d0be857,0x12a42789da423895,0x837417a09d00e7,0xdf5612482082086b,0xd904104124901095,0xc00000128004a09,0x8ac804020104a5,0x224b949641fa4972,0x920dd45cc5cc5892,0x4104105c6c820924,0x8430950414b905e1,0x65c89403fb802502,0x502594d64920821a,0x7641041049252410,0x41088231a589c0e0,0x433ece0703890861,0x2a0820827082e44a,0x81fbc01281281280,0x49208218f6492410,0x49240c309d8c0c60,0x2b004a00d40,0x128a48208a17f041,0x41041149081f182,0x5f0c80f18201c60,0x633ff83fb98c1fbc,0x7d7005601f9c92,0x410430e177041041,0x2490b0091f7f0025,0x4a009403eb8000,0xa48208a7cf147608,0x208229210c254104,0x15c8212a02b00560,0x924106d641041,0x49255342a0166aa,0xd06aa69b1535556,0x130180c660208309]:=by decide +kernel
theorem a10:Q 160 [0xc,0x63c210003eb8000a,0x48208a9070410411,0x491490318c0001f5,0xc0149041151fe082,0x8228ec5240a2801,0x21e00aa8c28a9071,0x45f45151fe28b48b,0x851453e7c14015d9,0x14100524515186,0x1844b08058108058,0x86147bc30c289f24,0x9041041551be0820,0x82492223de4d812c,0x96112e0120a35c76,0x824a3bc4230c017,0x8686110a39c625e0,0xb001600088f0012,0x482084d19e082082,0x49206c4b31800001,0x11e00a48208a8c70,0x4104114914762aa2,0x8158a05098144041,0x22aa8df140ac508d,0x7109541142613467,0x8a2ba68a284d18e2,0x8a09a28a2a21c580,0x8a684c0628b09141,0x9c04524261000d2,0x4105904104908218,0x4a00001201,0x1590080402091803,0x1e00000008af0000,0x3452410450f382,0x8208208a48c00c6,0x3000000000128a48,0x208a1df041041041,0x1490100917e89f24,0x1059049049d82d2a,0x48bf532d8025a44b,0x81b0c25c25425481,0x2010ebb20108b700,0x8240c0c780000000,0x115e00128149041,0x1439e0822a29c104,0x5240c0425e318800,0x223c0000a48208,0xa1c7041149041149]:=by decide +kernel
theorem a11:Q 176 [0x104e692082c82,0x492484cbe00000fd,0xe0000d1490411447,0xe08229229229228a,0x100026c0b0014514,0x5150a28ec0a28a8a,0x7154040ae8a2fa05,0x2402281411010026,0x3d03e8124110f820,0xa53c94c780325fc0,0x205c0004a29,0x20822885c1045245,0x4a38a480100f0920,0x8223704149f93860,0x987de3db65b2e412,0x1041020f00849b8,0x252fe0c62768c687,0x8cc6634bb98c9241,0x4105c6c82082092,0x4818c600001fdc00,0xb1490411440e082,0x822a4bc52418cc6,0x22bc00002c52,0x410451178208208a,0x927149192ee00001,0xfbc000d025149041,0x1444e0822922a47c,0x5240c018cc600000,0x4b78149041143,0xee0822a57c104524,0xd8960c6000004b7,0x8000a48208a1ef04,0x1041152ce2a55c51,0x40a00b5b149028a2,0x8a28a48a2a57c504,0x5160628a2fa2c241,0x145152ae08a0822a,0x53c50281528e0502,0x81527e2849b8a054,0x97d6d36011524e28,0xa91f14517d1d8a4b,0x228a28a2822a45c5,0xb45045098a080003,0xef9208290f041249]:=by decide +kernel
theorem a12:Q 192 [0x1,0x918f034000005809,0x870001490411451e,0x2a77c10452452421,0x84a8208a34273c2c,0xb912a344a0261c04,0x402c0944a2524904,0x1143b2082ea75c92,0x4c6b28939f092082,0xb20924c47ba2fc9,0x590412538e48020,0x1526138f80106a05,0x4d84d84778b8045b,0x8000200009000200,0x20020231e0000026,0x7c014904115c62b8,0xc104104524218212,0xa0826fc2e4212a09,0x9f02500000124820,0xb8d904104124931e,0x4926fc9041059041,0x24d004282f349041,0x64104924006a6dcd,0x8503e0920899c104,0x92536e0609afc000,0x2c00817000068a,0x48208a25f0411491,0x49149001b0a01c90,0x4113b820924a6be1,0xa0c6134e633412fc,0x6633532e639098d1,0xceaaa49208208226,0xf641049249270c13,0x3fbc7b6048041043,0x8c0201048181a63c,0x1601fdc000b1,0x49041144ae082082,0x2922923000c66300,0x58a48208,0xa247041041041149]:=by decide +kernel
theorem a13:Q 208 [0x1,0x41041157aa89c42,0x5c4a1f82285c0002,0x83c124820d234704,0x1249041492491b22,0xc9288206a2502940,0xe99c0ac502900000,0x412900140e009,0x4120102e756a5d48,0x1743a00048040209,0xeba03708012e715,0x241059041241d965,0x738b2c9ff4897973,0x86972c250480467e,0xc804023100898409,0xffc0000094003500,0xac0a48208a33715,0x3ee0822920822613,0xb9012cc600035000,0xac01490411465e08,0x20822920829efd90,0x5936fb263e1db21f,0xf6d8d0080453ec80,0x4120904a7bc0c360,0x2c008770052,0x4104564104524524,0x5240000000805140,0xa05045010de00008,0x10002022000,0x93df0a19c1241641,0x49253de0010a17c,0xd241059049249001,0xb0a13c9041641049,0x24008215cd241059,0x412490068509e69,0x2082c820a79c9004,0x2847241059041249]:=by decide +kernel
theorem a14:Q 224 [0x125144b174a,0x25150e20896b2e52,0x1aa4161f89c0e1d3,0x820ec70381522a20,0x502c3d41aaa91115,0xe0562a6386344a0,0x5029904144a06411,0x51041068b0701128,0x1525f439f04144a0,0x60d641ac83582491,0x5ff244acf5503f10,0x28940a1cb820a250,0x2aff100022b1d4fe,0x1a80817000015e,0xe29208228e3c1045,0x2452410641041041,0x12ade08a97000080,0xf0028bf551392482,0xd23870412490419,0x241ac815df208955,0xeaa01e225028143c,0xf04144a040820259,0x8c000007f7000573,0x8a48208a37f04104,0x1149041920902b7e,0x904574048050206,0xee01048052822d52,0x8a252ba8012e0082,0xa6fc4e070dbc107,0x1395af819159f22b,0x1e28abf5156f22ab,0xc971452faa1d49ea,0x3f50967f725a25a8,0x7d2553aa3d4ce492,0x823c71b3820aa7f,0x1041922b152e2090,0x2a3e08950f018e18,0xe285d128140a1af8,0x20a2502aaaaaaaaa,0xa7f562aa8ad531ab,0x14eea6f533aaacaa,0x98d58a5f52baaa47,0x51bc54c67ff54924,0x10410477ec820924,0x88008a4f5238001f,0xbc0000a48208a3b7,0x411491490411300,0x638147ea37012de0,0xa48208208a3a,0xf041149041104c14,0x5e4b8212cc600001,0xf9c002b000a48208,0xa34f041041149041]:=by decide +kernel
theorem a15:Q 240 [0x12942084ab9957,0x6e1095d5d7a0425d,0x38414b2825d24618,0xa5cfe54facb97408,0x5c78c40048044a25,0x9570e01941048546,0xb861860aa2155938,0xd16df80d40006a02,0xfc124820da417b5,0x6fe0824929555559,0x3a5523158b774aaa,0x8ab0d015883784c0,0x603018c820c25291,0x2492472dbd249549,0x459728924104105c,0x6c820cb88016ce82,0x7241059049241d96,0x5b3e4b72b24a4f1a,0x5596c25048047fec,0x804123100a092d7d,0x28000b2cfc081146,0x34b1381c08fdc778,0x1c4e042002d7d6ae,0xb4784820823ef049,0x5242a492d5e2596,0x7e92e524947e1243,0x5c4e07023e71de07,0x63818948169ea0d6,0xd648a2e64501201,0x408040ec02090861,0x2a0820b470b2cfd0,0x5c8940012de04a00,0x944a252490411ef8,0xec105d59b820a4a2,0x5150e20920b24276,0x82292cbd6270387a,0xe083b1cb1fc0a820,0x504ed41aa1150d58,0x6344a05029904144,0xa044104104d44112,0xcbe08b2700008af0,0x6a4920834811c10,0x4924105240518619,0xd00a428cb1f186b8,0x9008a2e56b3a94ce,0x2591514eb0a29281,0xc0d3814eda039041,0x41ac1044b17822a,0xc0006a04ec013b24,0x9041a59041249041]:=by decide +kernel
theorem a16:Q 256 [0x8,0x14115025004ec01a,0x800008940a637a64,0x10512814a508212a,0xe420ebac674084c5,0xf084ab1942e65b58,0x25d1b62b9cad75a9,0x40845b8c40048040,0x3280650413250f72,0x9236315e661fa4b9,0x4b9c944acf5b2c97,0x208249245f641065,0xc4106462bc924539,0x5264924203412014,0xc862780462015250,0xf2522623a9230de4,0x8a0b3486a2512814,0xc820ac503b30fd86,0xeb6b9e4b72b2d372,0xac71a5596cc2fc25,0x48048aec8041231,0xa5cc9b94948c1f,0xc92479c944abf5a5,0xcb25ccb1b2490412,0x27b20832aedc1064,0x5045244924923a03,0x4120143b0c27008c,0x402a4926e544bff4,0x25ce2564417c86a2,0x502814c820ac5032,0x50e4b9c5183ea5ce,0x87150e1ab675aba8,0x955f17debd757349,0x79e4920824476410,0x574f8820ec96b9a4,0xb64c17258d86962d,0x25c250480487ec80,0x4023100a492e5249,0x2cb2607a08a4b904,0x8070ec02310c0700,0xc5045250e4d26e54,0x4bff492820351281,0x4bf74c820a5cfa07,0x60b4a96e57dea6c0,0x9697cf97bfb6d84a,0x96e4120121bb2010,0xb8f008276597af16,0x5b244b5b6c250480,0x485ec804023100a5,0xcc99249146f31b91,0x79f92479c92f1d24,0x61bb6974a4920824,0x276410655dfcab87]:=by decide +kernel
theorem a17:Q 272 [0xc8fc365,0x830fd2d95ffb21fe,0x6ccaf0080491ec80,0x4120900b23e00186,0xf807400021dc0653,0x8a48208ac8208a48,0xa482084caf1994e1,0x410643e48895661,0x7a0c9f006a000250,0x2594124820921d97,0x592e082492920000,0x41214b280184e,0xd4120b02e5a958,0x17421bc000900804,0x1201a4104c12a835,0x506aa323e4543562,0x19d028940a641051,0x2816478100b9c42f,0xb21c904164124905,0x17342ba11c90416,0x410490548276a0d5,0x9150d58c7f44a05,0x29904144a064827,0x7209dc922a1ab108,0xf222502814c820ac,0x50220820824822e6,0x8b770000aef0250,0x9d8949241048ee,0xc820c2f10419241a,0xc8277208a86ac427,0xa2502814c820a250,0x220820826a20897f,0xf045938000d409d8,0x92410696410492,0x41040173417aa482,0xb2082482260a060,0xbe0250031dc01a80,0xa48208208a4,0x6f04114904108408,0x2084c97282440002,0xb7c0940004a49208,0x246764105dc41052,0x89289250245fc589,0xc0e641071398bf81]:=by decide +kernel
theorem a18:Q 288 [0x34,0x1004d27011280302,0x9300000003400480,0x12882b444a218989,0x44a24465963f1456,0xa0b54dc145012081,0x80191a3f248d178a,0x343d491a0f233fd3,0x7133be0319bf19ae,0xccf50d4512ca8a33,0xdd03198e9b497a6d,0x3712301114496677,0xc52b5108a64122a2,0xb53600b124911241,0xa10568064919ce,0x284cdf089008a2a8,0x6a289a50aa986a06,0x1b680c5493c14980,0xa051140005519ae0,0xa28a28a05505040,0xae8a2a47c0a48285,0x9e8448301045800b,0x856c0a199f80b2d8,0x28a957828a48a28a,0x28a28a28385a4517,0x22c904028413a0d,0x920d450998e12205,0x72db5a628aa1a8a7,0x59162b69458a9178,0x2bb0d48a22808009,0xb005028ba0885145,0x140aea82da28b68a,0x29a28a28a138a434,0x40a0587a835351a2,0x2a1c0ac34c72144a,0x5029904144a0649,0x249287a44b212259,0x7c101a8940a25ba0,0x4105628192492456,0x48a282406a250289,0x5e8104158a051aaa,0xa0d540ad54684a83,0x50542aac5558ac54,0xc70980c063301041,0x84c9240c57532580,0x2014c865f8041201,0x4997e03348000001,0x41a4006278025048,0x46cb52b12e87400,0x90080412010e882,0x8209a8822623c11,0x96e0003502760024,0x9041a59041249041]:=by decide +kernel
theorem a19:Q 304 [0x10,0x96a3f04820959c10,0x71667840031aa632,0x410412af82092928,0x9289abf1355c2089,0x6920aef411c4e071,0x35c107639a8f8192,0x8240aef8226afaa,0x6388940a05133c10,0x512818a881183554,0x44d5781156431c31,0xa25028144c704144,0xa69f88012e42598c,0x4b78000a4820,0x8a4bf04104114904,0x149451251353d626,0x2896252cd478a281,0x8a9364c4934bd206,0x901924b40a22697,0x88899226a7c06031,0x48945640eb648322,0x480a30c29d480521,0x466a38c9a7f89008,0xa2e56d3897454afa,0xc2d229281c0d2adb,0x40700a004d809b00,0x5828b8514582db20,0xa0815d1454abc145,0x24517d1420411648,0x480c100d5042224,0x629129a1a2ed24,0x96c820b688ad110a,0xc100c91a6f22d419,0x1347e0314894d0d4,0xa7ed234dc5028198,0x4c015468b8028a2c,0x16dc2815416d1410,0x2ba28a9470292140,0x89060208a24064b4,0x416d1134bc444c92,0x2683c06031489436,0x1a93f24192410410,0x412c045b041ad28b,0x80980ea0882267fc,0x44c04000d4412c84,0x9b8048040288a800,0x24d8045150b8502,0xa82da28205745005,0x1525f00a48301045]:=by decide +kernel
theorem a20:Q 320 [0x834364,0x5649044bff021a02,0x25029940820a6cba,0x6bba51363d66c3c4,0xa25894a295a8d7f8,0xa297faca9f58189b,0xc490524d77481834,0x915000015de00089,0x40a27ba04105629a,0x5f2492489abf1128,0x144ef40820ac5353,0xe1002a15552fe482,0xb2082493950a8ca,0x89de0aab1586384c,0x6031980820c242a,0x30c30c150aac9c69,0x3bc056000001a813,0xb04920836b208208,0x24938d06aa27786c,0xaab1586384c06031,0x980820cc51aaaab2,0x74aab0dc6a4ac352,0x5678e130180c0632,0x8309542a276aaaa,0xaaa98e130180c660,0x2083319249241150,0xe225029940820a25,0x35be1a20460d4d11,0x359e045590c72144,0xa05028b0e082894c,0xe79248d67560821b,0x12cbc406a25028af,0xe8104158a66fe341,0xaa8159a32a0dc155,0x6431c26030185778,0x820c26293c00482,0x56f04127166b800d,0x977241059041249]:=by decide +kernel
theorem a21:Q 336 [0x108d0c30,0xc331fc008402c025,0x884c6492082082a9,0x6dc104104924d361,0x86100b3611ac2017,0xc331f3706efc263,0x6e39b0c309248208,0x20820aa5af041249,0xddf2592c051f804,0x820969c10496eb81,0x863192f12d500000,0x2c04b7803500002,0x920822967c104104,0x52456e788461802f,0xc2110b71c62598c,0x2c000b0025bc004,0x92082132cb820820,0xb6fdb6f0b67d5fe9,0x8fca820953c10492,0x5a6e20820826a208,0x978f045938001a13,0xe00d4924106929f,0x820924d2daf186ca,0xe00000015800000b,0x524104529b8208,0x208208a4c8a80005,0x6f8000351281452f,0x40820ac5349d2822,0xcda70928844d6f59,0x44b5316c62cad70b,0x313700141492064,0x6492367e49244ac,0xf88144a293a04105,0x629a3ed9f922b1c2,0xa0904a3e0824e2d1,0x79245641244abf10,0x1a8940a28ba04105,0x363d343e4924912a,0xbe225028b1e81041,0x58a683c9225e3c56,0x49a435128140a287,0x820ac533fe491590,0x48978e2035128145,0x750304152ff4cf7]:=by decide +kernel
theorem a22:Q 352 [0x21340,0x6a00340a48208a,0x60f0410411491491,0xb38a4f0002413038,0x20924ba3e1861854,0x221733c30ad7c924,0x10410552ff820820,0x924c73bb99d6ae48,0x2097dc1049743e90,0x67b0158d1d0e86c3,0xd660e6f9839fd60,0x5baf8622c26adb1d,0x81db13b608250000,0x4a00025000189c0e,0x451de0703890020,0x9ceee678568f0904,0x12f782092e57d82c,0xb73ba589780d00d,0x2cdc81a5d01a0900,0x979c760100873787,0x27ec1635cce912f1,0x2c0d2ecb3f031a06,0x3412012ef8ec0201,0x4872fec0001d01d,0x12874021cae04a00,0x727894138115b9f8,0x5770a96716914914,0x1003aeacdc3a0106,0xba030e874120100b,0xaa186100b5089542,0x168085c8f0c30b8,0xdc92410410552eb8,0x20820b87dbffb058,0x16e474b12f12c0d2,0xece2f034a0694120,0x12e78ec02010e170,0xe3f490484a828b18,0xd2589c0e04b8e3bc,0xe07383c2184a820,0x838dc2ce2f41389c,0x4a00096f025004a4,0x920825bf1d820bae,0x7041d80003a03a2,0x50e804387c09400e,0x17ce0f04e0456dfe,0x15dc2a59c5f45245,0x400ebae070e8043,0xaec0c3a1d0480693,0x9ba0b76576a72bb2,0xfadfff65b582e56f,0xbb7bfd6dbd3ed4e9,0x6f3faebaebb5375d]:=by decide +kernel
theorem a23:Q 368 [0x4a279,0x7acf2789278f84b1,0x29451654fa89e2eb,0x31369b24148191e,0x1f248f078a245dfe,0xef780c8eef91dcee,0xdf76ba6e298cad12,0xab747b75d6312301,0x49b58ab5f1881767,0x83094dc4d929b050,0x388546186182a155,0x938d1d8f800001a8,0x99f04920836999c,0x104104924d355556,0x4e6e561aa9b09a15,0x9e384c0603018c82,0xc270c1d8eaec090,0xc0438c020118c23,0x430c30a021108058,0x4b04b24904154c9,0xe08208208249309a,0x6c22100b3408402c,0x4309a4b36186131b,0xadcd8492082082a9,0x91c1041049270186,0x3192f12d50000016,0x3f38035000001a,0x292082298fc10410,0x4524575f884618e6,0x178610885d6e312,0xcc60160005805807,0xe70002c924104266,0x37041041757ba9e4,0x86c344120547c113,0xa7e054c72186a250,0x281462f04144a064,0x924923a7d5889684,0x1203512814627408,0x20ac5038d55506aa,0x56a9a68ca837054,0x2aac8638a98e1301,0x80c30fc041061220,0xc0164b84b3180003,0xf3800014904114c2,0xe082082292082b67,0x24164104925d2e04,0x284c3a5f0106a00,0x15d1f8622e000c40,0x400002000480081,0x9a2186c20162186,0xece18532f1524904,0x1041559041249249]:=by decide +kernel
theorem a24:Q 384 [0x208200,0x5c3447d7c822553c,0x3545938011068d40,0x4d3834024904137b,0xb2082492fa77cf9a,0x69a682cd159af973,0x4d96b9aaa753b82c,0x16f8f35f0e0b2490,0x41377b2082f7fc61,0x3084d000006a003,0x40a48208a6a70411,0x49041149861a2112,0xd784d84970c84c6a,0x924820820aac8208,0x2092481a1c000009,0x6b8029208229a7c1,0x41041045244230c,0x35c3430c309a2125,0xe0681a800000b7bb,0xbdbc004920821334,0xb8208209248d3434,0x2b7c000225028,0xd1e8104144a7b3c9,0x248f5f9248959f10,0x289468740820a253,0xc3debe3672456380,0xa8048267f0412497,0x83c9247abe900895,0x7e0434044a0519dd,0x2082894f2f92490,0x44aaf88940a373a0,0x4105129ddf24361b,0x22553c84b8ac90d3,0x1c28940a05320828,0x94ee792492408971,0x3a7e0511281466f4,0x820a253b7e49367,0x1451eaf212e27a7c,0xd9b77d359e24612e,0x12c964920826df64,0x104925e3eed78343,0x648f47d248225538,0x8940a653cfc1051,0x29e2e0d18618634d,0x34d3468a834000d0,0x354dea67001248,0x20a2ca2f37041249]:=by decide +kernel
theorem a25:Q 400 [0x106181a24d1500,0x161e01a06a0,0x1a0008940a650208,0x2895017068c0dc68,0xc31a69a69b8d1a2a,0xd06800005834403,0xc1a0124820a2c820,0x820c01f192492492,0x40a454381444a053,0x28104144a7ffc904,0x891124123ffc48a2,0x901522c64408b090,0x22c44408a0914191,0x2c6e594469a6e354,0x51fee8d3728b69b6,0x249464be0828b208,0x24930c30c221863d,0x7e186186157fa6dd,0x504104154d9e0820,0x824924920d186186,0x69a69a34c0d0680,0x1fde002490414,0x4d8e8bf9c1049246,0x1a4d15000015de00,0xd4000225028e0e81,0x4144a7ef8346186,0x18d341a68d150000,0x2bbc0049208289b,0xfc104105faf88830,0xc0d1268a8000002a,0x3c0340d403400112,0x8146b740820a253f,0x3c1a30371a30c69a,0x69a69a68d1500000,0xb00b0a8f06804920,0x8289abc104105f8f,0x8c30c26c22186c26,0xc20162186ece184d,0x84d4d7c549241041,0x556410492492441,0x2e1a14361b1544,0xa05029980a25130c,0x34690805e3613497,0xc84c6a924820820,0xaac820820924c90d,0x86c34410d86c89e9,0xeac4f47561b0d31a,0xa6385128140a6410,0x5129f7e69a69a69a,0x69b09b0d34d34d36,0x1059a69a69b09b1e,0x9eac30c34c709248,0x20820a2c820bedf1]:=by decide +kernel
theorem a26:Q 416 [0x114514666137697,0x6945168bbdd1098a,0xdb4fada8d28d2c67,0x46945276da13a5d0,0x20488926014911b8,0x49c8c3455804e808,0x1880080009248910,0x64857c8359135de4,0x56c924833c17e256,0x4524062c62049241,0x924853c92427e28a,0x12f2423e421e0ff1,0x41de6aad55c777c7,0x4bba1d631231458b,0x17f18a08f138f207,0xf02740e2925cc992,0x491966681906f592,0xe655c3a5ccb2b792,0xcf9248f28997258,0xa48a074c4e050388,0x20142620bf80000,0xa9b020af8ab801a8,0x1880080090007402,0x400404b72044904a,0x8a09ea15b188d5b,0x15a98b3b3c40dc50,0x124b1924d6408312,0x4ae212083583418c,0x911b163103b69129,0x4208212bad340841,0x411c20a5944ae85c,0x8db15a940e767a00,0x40bc020006512cb8,0x80054981207f8002,0x89bd8c0df080620,0x40bc0000740c4000,0x5b600284c409f017,0xd000a9b98622e035,0x620020080f80e8,0x1246440284102099,0x1983514271844806,0x5b0517d51140b2a2,0xa62061b680c571c1,0x4980a05128d06aa0,0x5682541a82aac561,0x8e130180c6602083,0x94aaa0569512a54,0x4ed00aab1589bf84,0xc06031980820c240,0x4ae0000ec7004260,0x31c71c7010419884,0x3041052e5724420e,0xc700000012894124,0x820b8d9041041771]:=by decide +kernel
theorem a27:Q 432 [0x1b05a589fa58,0x9789786cbdf034a0,0x694120189bc4bc02,0x1048873af5c9059,0x4104986bc9a8820,0xd60835a5162449c4,0xe44125d4134c797c,0x19363e2460200d65,0x5db800ca08240048,0x403aa52af425140,0x769c294f27028cd8,0x71ad5117cb2d4bab,0xaf5a948d28bc8542,0xa4c5098a2e001d41,0x4a2893ad2af8920b,0x2ad25145974ea288,0x3ac0c87bc35c9052,0x408351ad0900324,0xb5300c401a800800,0x447c002406491445,0xc49209e241229221,0xf20d644d77912334,0x52b8080625cfc408,0xa283224122224821,0x102a159afeb53165,0xcba89158110df140,0x481920326a208208,0x11a517011220e272,0x2092ea09a643fe0c,0xa5ff12301006b2ae,0x1c00650400480403,0xa8020d40a9310f7c,0x153613621de21c,0xf0dfc02e3c01a800,0x8009000200204028,0x4c435f080002a6c4,0xd88b800310010000,0x4800020490a7106b,0x4d46b48867c1042,0xfe09a846945c8f0f,0x832c62800c65c409,0x400000710219f204,0x88820d6001493083,0x8023a0206200200,0x2490a79218f048b,0x19123a032485b848,0xe9340a0ce0116210,0x20090085fc2de002,0x84c427f0106a0015,0xe0f841ae22e006a0,0x6200200001000ac0,0x2400404a12e84a28,0xc1da7527bc294eff,0x28d88dc841e596a,0x5dc56a5d69a47215,0xa93142628ba9a70]:=by decide +kernel
theorem a28:Q 448 [0x9,0x249248a87112814c,0xa0410512a0ff2492,0x48a87112814ca041,0x5457d41de21a1aa,0x48f47d14011b12f1,0xc086808940a39ba8,0xab820a2541be491e,0x8f221225e7c08940,0xa053208289506797,0x334905904104982f,0x89212f00c1700904,0x1397820930578143,0x62524021b1303c08,0x6e00900a1d804020,0x9111f000446a6240,0xc4a4204560180e0,0x440040001200040,0x649249045438894,0xa650208289504f8,0x343648f47d240225,0xff810d0112814ca0,0x410512a21e904888,0x92086262856e56a6,0x44b2fdd448a0b514,0x5010282252b64820,0x14208104c364088a,0x1444c06230517d48,0xf32026a898df1030,0xd44062c448a0a20a,0x5128c9249208979,0xe8940a6540c10512,0xa20f0686c91e8fa4,0x11b12f1c0868089,0x40a393a8a7820a25,0x43fe44fd7df09059,0x41261ee48913f90,0x97812f12c05f3804,0x8314738f820930ef]:=by decide +kernel
theorem a29:Q 464 [0x34380000d400,0xb000a48208a75f1,0x62fe08208229210c,0x254254685a1469b9,0x9409402c0025128,0x94924104eaec8208,0x20bb3c7900000002,0x20110094012504c0,0x63d9e0cb18118080,0x1d77100104806824,0x20146090480315c,0x20532a2ee8104144,0xa86781177480088c,0x900313121160189e,0x44000000004076,0xd0d9245bf490089,0x88e0434044a05328,0x104144a863cd2456,0x4822623c021a8940,0xa65020828958c59c,0x3d7f00d9f0030fc0,0xac0209d1d9041,0x411491491617f16,0x702b0dc00482c820,0x924c2dc001111250,0xc4a4204560184e0,0x440040000008001,0x98343648f47d24,0x225ff810d011281,0x4ca0410512a15f24,0x922cf248a8710289,0x4ca0410512a14f16,0x7925cd5241641049,0x2613f2492482260f,0xc44a05328104144a,0x893c924904543889,0x40a650208289508f,0xb9920b2082093087]:=by decide +kernel
theorem a30:Q 480 [0x53cbbabb2bb8ca6b,0x765b638eecb2aefe,0x5c5de41769a71a40,0x6ec85ed753aeee2e,0xbae8388820820961,0xba9ac4112f1e0464,0x83c006a223fe0222,0x5d4d649208349e9c,0x1069c69903843095,0x4114688db859722,0x54689408ff808805,0x89652490413cfb20,0x82ec7bc9269e5dd5,0xd95dc6535bad3941,0xb635eecb2aefe5c5,0xd27905da69c6901b,0xb1f7b41763deee2e,0x92e8269a69a69b09,0xb0d34d361361aa6f,0x5339a69a6c26c7a3,0xab0c30d31aa49208,0x20828b2082493124,0x208e7a814dea24ac,0xd36c902402810c80,0x41223ce96372ca2c,0x6aca1b1df533a34d,0xca2bb4db12482082,0xa2c820c75f1521b,0x4aa08e79a8d814d,0xe808979e6a561b13,0x9e6a2502814c820a,0x25471cd34d34d34d,0x361361b09b2c6cd3,0x61b1bf5339a69a69,0xb09b179eac30c363,0x6f0924820820a2c8,0x20c6bf1846180000,0x580001490411590,0x4114904114903438,0xd000a48208,0xac8208208208a480,0x328700001a800160,0x14904114f0e2c69,0xc1041045242184a8,0x4a8d0b428d372128,0x128058004a251292,0x48209dfd90410417,0x7103438000000160,0x14904114eee0820,0x82082292061b12f6,0x540000025018ee00,0xd40000a48208a76f,0x410411491633e21,0x18600bc34308c731,0x8966300b00160005,0x80232e0024904109,0x9d9c10410631f187]:=by decide +kernel
theorem a31:R 496 14 (p [0x2444408c10236,0xc8222208bbc04c88,0xc19444f20065f800,0x4800934d34d34d,0x84d869a69b09b0d9,0x1fc8dcd34d84d916,0xf561861a63549241,0x41051641049251a,0xd540ad04a8352aa,0xc5618e130180c660,0x20830986110c30c5,0x9e1861861647a7bc,0x1041055641041049,0x249240858fe4820b,0x2082492243603242,0xc4161622859b0d88,0x9024515f56030190,0xd80c589b0d86a79d,0x580c80d18618634d,0x69a34541a000001,0x3b00124820a2c820,0x820c2f192413b924,0x5435648bd128140a,0x6410562810219179,0x2082c820c89c9121,0xb01921620b0b1112,0x48a2beac060321b,0x18b1361b0d913ab,0x19208050b106a74,0x32411e71426cbcc,0x513018fdf828ab18,0x6a2602a2c6178c35,0x30d8580c585cc51,0x2282814441041049,0xdc8225ffc1243e00,0x15de04ec0049208,0x27b764106178820c,0x9040285883504c03,0x2411d71426cbcc51,0x3018fd7828ab186a,0x2602a2c6178c3503,0xd85c0c585cc5122,0x828a28b2884d1a51,0xa514516634e8c55f,0x5e5104261301d28d,0x20b29dfb6db69069])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (s a31))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=m3 B p10u2d2 p10u2d3 510 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d2 i n:=f2 Cp10u2d3.safe ok
theorem a0:Q 0 [0x124ca6528925,0xca257291e474e91e,0x476994b98b0e7d24,0x798dae7918fa4623,0x77848e9948b2cc5,0x838e91291e606b94,0x8f253087a44c02fa,0x3dc21ae712b9c234,0x5144a68a2d144868,0x88d1e4144944a688,0xe5d14471e387446f,0xf6f24a2090c5ee43,0x16388c54e894c464,0x311869d145865381,0x841c867b24860f20,0x88c945144a68a2d1,0x6516486888d1e514,0x4a68a2d11da2c8dd,0xd11b7dbca223fda2,0x5311889d129f3634,0x4a6538188d9218ec,0x4621f45944a6c83f,0xc867b21f2231b38d,0x7ca68b1aba2c69e8,0xbb1a2ca63476467e,0x3371978c9c63e8bf,0xd8c5c61e1972994e,0x6c83dc14e08f02b,0xd8c05eaaaab22b2a,0x8aa8aa90c5460b01,0x14954d55954509aa,0x30715511aa88bfc5,0x848a0aa43218bdd5,0x3552190d863314fa,0xacaaaaa235511986,0xfd580abe90db6330,0x77ab093d92a83395,0x486a824306023325,0x555544545534509a,0xa2aa43160b011495,0x45de2a2a8ed5173a,0xa284d5145be2c245,0x5521a2535511990,0xc5ae2cf551849ec9,0x548643163aa6aa43,0x21b0c662975476aa,0xa330dbab01541643,0x818cd584aa090c18,0x8cc94908d5290cd,0x6584691c0a2508d0,0xafd2a466b0add6e5,0xabf1281423118a9,0xd08c6629f198a5d2,0x22329e5906b08d06,0x1a748e051ec47031,0x9839d6e466431992,0x330703c8389c488c,0x91478a1c47489fe9,0x41d2836696507488,0xe913b89bc4ce25f1,0x2bd2831d893d9123,0xd28311a0c35e2341,0x887c47e19711b283,0x11855c1be0d711a0,0xd911b8ec10e04f41,0xd8d064a0c96524ca,0x6508d5233596e523,0x8144a11a6508d523,0x35845eb72adc4a05,0x8c4622742365919,0xb2331de41a6708d0,0x621f48b2ce41a11a,0x4447814182ad11c0,0xc660cf5b91990c66,0x48cc1c0e2703c838,0x462310b883c40e23,0x669643ff4a0e941d,0x28306924463b0fbb,0x21ef0f3877c3af4a,0xe90e7871c9a410d,0xfb21b71da0c35e23,0x65061a70cf865c46,0xc831c17e2341863c,0xfe4811c14182832,0x5060a0c30e17f0bb,0xa28a2ca2ca2890d1,0x11a3c94d101a23b4,0x594514585bd10b3d,0xbcc0d101a2532985,0x7c86c90c76230aba,0x2c90d111853d105b,0x90cf70321b6f9298,0x8c02e330a38cd915,0x9198a3309f8a3314,0x67c8a88cc1149198,0xec26ec8cc50978cc,0x50938ae319847c22,0xe8843c914119841c,0x1fe0f719b233077b,0x2c8cc7633073837c,0x1ae336467cb2c8cc,0x863b1d8cc6633067,0x831c17e3319f2334,0x46608cd260b7818c,0xc86431992330407e,0x8cc1199200f2466,0x9ec11982bf929c9,0xd8cc90871156288,0x184c1dc664b62311,0x5455113018432182,0x9e1b0864304fc44d,0x6556553508e33112,0x194e22954238819e,0x90db6887c94e0243,0x4664321c2550502,0x89923319921ee288,0xf7095cc46231992d,0x9012e2a2604d1ee2,0x30f67b047c461ed1,0x660ec660878cc218,0xec7720cc0ff11302,0x67b81ae6227b298c,0xe4219ee25e8f6332,0x51ec662355554d15,0x9545548715f03b8a,0x8aa2c16022faa8ed,0x56551426aa22a2a8,0x1bc50338b00be282,0xa90c8605754d5486,0xcb2ab2a90cd1d8cc,0x9eab2a88d545554,0x660475602afa436d,0x8cc46a90c6603f56,0x10cf712f808cc00e,0x92653290cd611a47,0x2c2344a11a652a46,0x6b2af599ab700dd6,0x255a84623017a646,0x6c8cc7784683013e,0x41a459672c234180,0x7d23906b128f6230,0xb8ccf688633007a,0x199233003e11f253]:=by decide +kernel
theorem a1:Q 16 [0x6c00744a1d0,0xa7e0a6e25000,0x943b85297ea43b85,0x293e028743a1d06b,0xa03ae80eba032490,0x41067b2082082082,0x493b001d01d12801,0xd12828f800a2e250,0x250eee43b85287ea,0x45283e0e8a4ff0eb,0xa03a1d0e92482083,0x1d9041249041249a,0x49eee93bdd273cae,0xcaeca4df26bbb293,0x3e5263ba4bf25bba,0x4afa494e49fa5d24,0xbbae923dd75a6492,0x820bf6410410492,0x42aa9aa8be8545f4,0xd06aa1d0acf400a9,0xaa9a6c55534d54d3,0x62aac2603018cc06,0x208309155140a05,0xf41a288055455490,0xea9a0d14402fa29a,0x28b0514df40629b0,0x5a65a28befa49208,0x2430538208208209,0x248aa8a0502ba0d1,0x4402aa28058a6aa6,0x8a2017d14516d82a,0x229be80c5360b2d1,0x45745765a2ba2fbe,0x8a4920824304f820,0x90c8fe0824931146,0x1b119158a206130d,0x88c88ab1444c061a,0x8b31145988c45145,0xa21c45732d40f20c,0x35101c4511b3c355,0x355350a3e22a2107,0xc40c351358ce4255,0x5028988a23b88a2,0xcc4622aa24329c45,0x8e2291e48ef0144,0x188a30d45988c8a9,0x1be288a06128930d,0x88c88ab1101e2260,0x311446bf0d54d54d,0x428788a8840f1030,0xd44d614790954140,0xa255548dea9a2b24,0x365514544870580c,0x59c114954d559545,0x9aa43715521aa88,0xffc5848a0aa43218,0xd5d5355355219a3b,0x54866b2aa243298c,0xc4feab2aaaa88d54,0x486531987fd580ab,0xe90db63309fab093,0xd92a8339199ee03c,0x82ae4c86467808cc,0x94932994a248f281,0x44a11a652a62c972,0x9144a0508c4634f4,0xcc660ef20d32846c,0xb2916598b20d2e52,0x2815688e06334b94,0x4344c07038940f20,0xc24464c462324462,0x322b1440c2622894,0xe22aa24329c45224,0x5f22bc4513c93114,0x4a7222ac43ef8898,0xa20c4511cbc4556,0x55173a15fc45441f,0x788186a30309bc84,0xaa0a05128a28a28b,0x28b2134694690512,0x514594c89e8b2134,0x6945911c87e8d24a,0x20a2c144768b242f,0x447cfaf24a2084d9,0x980e913ba2c84be,0xdb490983483492aa,0xaa9a2b2a8aa90dc5,0x54862a305808a4aa,0x6aacaa290bd54511,0xef8b095415470e37,0x719faa6aa3073595,0x4d54466b2a90c84e,0x41f1989bd5655555,0x11aa8905ca6330f7,0xab0157d0b7c0c66a,0xc255040de08cc23e,0x333dc24f64aa0a20,0xc046648442324342,0x300a10408261a894,0xc1a8b31108a20784,0x513c920144186c46,0x45545151120188a,0x2337868a68a6a133,0xc65441e788186a26,0xb145848a0a051291,0x1d3299487feb2dc,0xa447ee53c0a250ed,0x323ef6521f38f7d2,0x71aaf1239f250286,0xfe36f197a645fec8,0xb7c77856e25f12ba,0x67723b1da459672c,0x22f0ef875d6e5223,0xd729e055a1678184,0x9d0f3c23e3c72182,0x5c90338381c480dc,0x9c0f20e1df88e03e,0x1108c9190cc02841,0x209969ec76e1945,0x9969ec75e1114861,0x156f25300da0cb63,0x306a2c4e355a2403,0x2db464f191591476,0xa98ca8a98818edb0,0x315c705245050289]:=by decide +kernel
theorem a2:Q 32 [0x1b1b1c,0x35f800006ba0d4e,0x4a30128770a62fc,0x1d15d14bbf80be80,0xe875d273800075d0,0x1d740649208213f6,0x4104924924924000,0xc28140a36a46,0x1b52023b520137c0,0x524104663b14d6,0xe0820822922920d5,0xe6a7869a7c585834,0xb8741a3c58583438,0x74dc68066f333991,0xcc7e6989cbfe5d79,0x961cace53f28f93,0x5e1aaaa492082082,0x1376410410492492,0x40000006140a0502,0x80537000003a0220,0x1a00a48208cd9041,0x410411491494821,0x84a8208a3419fd04,0x2574cee84a8d066f,0xb2e44a8d12805cf,0x1100b12ca492082,0x8212f6410492492,0x40003a2199f0020d,0x53613605055f00a2,0xe007400000e80e80,0xe8a4820849d90410,0x4114914cbe292904,0x3042541032ba12ba,0x64f414a0c8e17210,0x95030b8128000009,0x24104105c6c82082,0x924ec0001d00044,0x1ae80c18fc094602,0x514c1f83b852dfe0,0x88bebb53003ae92f,0xc0441ae80c024904,0x108fb20820824924,0x9236886000084a80,0x58235bd5b90ec4b7,0x9b60480402117640,0x201048245000b00a,0x56c0a68a85160a2,0xfa28a28a52f160a8,0x8a29a00a2949c408,0x8a1d145249041198,0x3fc1041041049249,0x24531b8a050298bc,0xa05441a2989c5ad,0x987c509b061714c1,0xf5b3452fb8a296dc,0x515117d2bf955c51,0x45303941c93e28a8,0x8be8befa49208210,0x707b820820924924,0xec0001d00000bfe0,0x4a30128770a5f7c2,0x96bf01697400eba4,0xaf0000eba03ae80c,0x9241041dec820924,0x9249248a2801009b,0x2b62c145145428a,0x54f1452878a28a50,0x70a0a2fa00aea088,0xa1d24904119837c1,0x4104924665ef249,0x14bce28140a5df02,0x8140a5d714173c50,0x2d6cb8e296feb629,0x6dc514b5e28a2fa5,0x7714514a4e5a724f,0x8a28a28aefa28a59,0xf76a64920820e706,0xb820820965cb1e49,0x3801451b161c0161,0x143b850ee143b851,0x4afe2874514aee28,0x4451492e28a28a49,0x2082332b78cc7608,0x20824924922c229a,0xd1402c502fa0510,0x9ce134584ace2805,0x8a0abe05f4d018a6,0x8beba0316917d76a,0x629a2fbe955c5169,0x74517d2a78a28a29,0x3fc5145249041219,0x51c863b041041249]:=by decide +kernel
theorem a3:Q 48 [0x92c4,0x6fc92235e28a233d,0x18eeb4e4a917f0b4,0x5bc9522be9453c96,0x6b6a27e241fa21d0,0x6f143f79f7cf8ea2,0x3a7c28f935e23739,0x2482082087dd9041,0x249041d800e80e89,0x4000227f4ae84178,0x250ee0e8a897170,0xa747c1d003a1d749,0x7e1d0e875dd59248,0x2087bd9041041249,0x4152a9421020821,0x6a944aea23d4a1d5,0x289a575728244000,0x1cfc094004920820,0x821e764104924105,0x2942084ab90ea965,0x69841221c25cca17,0x32dac6c7a75c8752,0x1ff1cdd028b8d43a,0x1d004a2575a64920,0x821df64104925d43,0xb820f3ca1bd0ce85,0xf42bf32f284f9794,0x23a0fd06e82fe65e,0x4fce6b3eb9efd04e,0x81f3bf9cbcdee817,0x25fa03e536fcb2a0,0x1da7c32490410ebb,0x20827ffc41052000,0xe89656984009,0x429651b2d4a0eab4,0x133c001d0e924820,0xa0d9041249041041,0x45145195572a32a2,0x2b3fba32a32ccda7,0xc344567ef951e4fc,0xf6b4653dbea8ca4c,0x79492410410439ec,0x820924ec0001d128,0x3ef874077720f,0xae00945a5d170a71,0x7c1d7495e000e874,0x3a1d2490410dfb20,0x8249249208292a44,0xb820f5230c11f3c4,0xa29f1f0c7bf181ed,0xf52e9ebd53a975a6,0xa91697451453878b,0xa9db524920820821,0xb71d820924820a48,0xa30ce8d7048518f,0x4e33a8f3f86a28aa,0xda752a914a1eb3a2,0xbb85d4d2797ce924,0x820a0c35e0824928,0x33c7820a480a30d4,0x8d73a35a4f0e90a3,0x1dfc6a46b9d47771,0x45c95b48a4a75a91,0x4d9f9d15da5a6492,0x82830cf82092482,0x8209dbcecf6ea75,0xfd69d69d4eaf69d3,0xce8e73f39b9cbf5a,0x4e4e71f38b9c3e9b,0x4a0e49fb693839bf,0xc92410434e197041,0x2490414952258304,0x10568964c11bdc21,0xae75529d54e15529,0x5b4ea62c49208223,0x37788d9041249041,0xd800e8940000941b,0x9c6a250e806df004,0xa29b5f523522e14d,0x9f83aeb4c3a1d749,0x1e03ae924820863d,0x904104124904114d,0x5e060e8030756376,0x181b1f458d416463,0x7c5e790ec4f79b60,0x824021476402010,0x48271abc0b0b003a,0xb0b002381a0502,0x9afc6d81a0000005,0x804ef00014914904,0x1159041041149149]:=by decide +kernel
theorem a4:Q 64 [0x800b856c0a13f,0xf93ee2cb60a2967e,0xa28a28a28a29c3f,0xa2e249041041198,0xa5c1041049246694,0xf4901461a91ae14a,0x428c9ef1a949e7c9,0x3be28aada452d3ad,0x48a9d7c2d2492082,0x8311f820924a0d37,0xe08300a004d809b1,0x5b160a2e160b6c82,0x8a2a75c0a2967e0a,0x2fa2a44924104662,0x3704104104124919,0xa6dd249219acb08d,0x5b84681492a466b2,0x73d611a4e3e25028,0x46866335af389419,0x39641ac2341a6fd1,0xef028f623818ccb2,0xeb08c669b7199281,0xc088c14d7a69cf76,0x9eed4cfda23b4472,0x3b413da65cf76a63,0xd30e97f4bba5bed4,0xb3936827b4af9ed2,0xae94f119ed86c88c,0x964467b119e3cf62,0x304f6034a3c0cbde,0x58f3da4fc93d8223,0x4a62490d92d8258,0x1d1142c4569a0d02,0x48a0df15921aa1b0,0xa7f2144a05029940,0x820a25032001d128,0x20035024b287,0x65a328ad81d0e894,0x1ae89404ddd5829b,0x80092410446c8208,0x20924820c9a88359,0xc8826a20906f1ace,0x441254624be72308,0x924f04a351283750,0xe8000d5d01924820,0x88bd9041041a7104,0x19208e8d45082441,0xb247624dc50925e1,0x2205628aa2b61b4a,0x74575530d755b49e,0x5e1ae80c5297c488,0xbe92482088c44e08,0x20824920832412d1,0xa8a1048836d01c92,0xd1a8a1249c246247,0xe5b2d14551532d54,0xcb45293c488aeda0,0x324904111887c104,0x10492410573cc182,0x84982e4208c746a,0x9d12a744a9d08cb3,0x3c92476f5a98b124,0x820cb00f107b2082,0x4920832d88dfdcba,0xd352ae5d69a953aa,0x55cf3122f323fd25,0xca5cc992e65437a4,0x91c924767589ef16,0x41249041103b208,0x24920832245c6b68,0x1207672004338,0x2519456c0eea43b,0x290eca43a0024904,0x111b223487820924,0x820ce6237c3b2514,0xc946b4a41e4a20d6,0xd08f78209a882242,0xfc1156020c01a804,0xef00124924820d2c,0x820924820ec8ff01,0x1ee2574000235c3a,0x3bb90857004a352,0x1d16d75a62e14ebf,0x83ae939c001d0e87,0x43aea3bc9241043f,0xec820924924820c9,0x744a00004d6d00,0x211c002b02a8ad81,0xdd4876521d813a51,0x609be00249041118,0xec468e7041249041]:=by decide +kernel
theorem a5:Q 80 [0x1b0000740,0x744a1d0685a78128,0x168e250b3fcab15,0x5cf85770a59f1691,0x6d17d003ae9ebc3a,0x1d75a60d0e8743a1,0xd24904116b8ec104,0x10492526b37a4e6e,0x82dd95da9caecbea,0xcbfd96d60b9564eb,0x1ff55bf4fb53a4b3,0xfebaebab1775d749,0x2410459e3b041041,0x587ac1c5845341a2,0x8058a05f40a2157f,0x8345f6116157b8a1,0x5de05f55ceadf14d,0x17df4517d14514e1,0xe28a292482082090,0xc58e082082493240,0x24560806a8211220,0xae28a23b7e16644,0xa05403d0a3d02082,0x8949af92d90416d1,0x15a2274d86c915af,0x21b0d912abe2b145,0x11d9f179e640a250,0x2850e8104144a4d3,0xab5c502802fa0551,0x54e14be28a2c16dc,0x2a82da28a29d7c0a,0x2977c015d5024458,0x132490411989fc10,0x41049249246699f1,0x21b25a20b68894de,0x24912a5e24558a28,0x8e9e6975e428940a,0x50afd0208289499,0x7904104104b0d16c,0x106b4a2e0d69567c,0x344112a3e04628fc,0x6a20b9e0222524,0x9041041a44ee0824,0x934a63c54000126c,0x56c5150b85505b45,0x1453a381401452df,0xc091145563924820,0x8cc4de0820820824,0x92334c380341004a,0xbf012281b0281500,0xe7e0000d44a05,0x284ce8104144a4b,0xfa51056889442251,0x7a89448ac7a78a2b,0x5639b84dc1450024,0x5285e270384bf810,0x41c4e55be4bbc8aa,0xf924553c5153ea48,0xa979151e9b8a28dd,0x4cf143f141e9ff50,0xd4545150e924e9ef,0x397c4d96fd369369,0x29fd4df027249041,0x15b895c1041054ef,0x8a73d2de2456492d,0x28894de24894cf1,0x231451279d5adcad,0xa250281424f40820,0xa25271d535535555,0x5555554beac55509,0xaa6aaa5709a93d53,0x6b6eaa6c523c2e04,0xeacaa84d555551fd,0x6d58a37517aaaa85,0xd5503a7de2b15879,0xf56b65c754924104,0x10455ec820820924,0xc904028415a0d924,0x5138a1287c246285,0xc5161a8a15530d56,0xd2797868a5b78911,0x7d249041118a9c10,0x41049244695f1400,0x55141e140e28a28,0xa2a828a29c5c0a29,0x6bc0a2ba859e8488,0xb3d249041198a7c1,0x410492492466957]:=by decide +kernel
theorem a6:Q 96 [0x1a69a69a69a69a,0x69a6c26c34d34d36,0x1f4d361acb76579a,0x69a69a69a6c26c60,0xfab0c30d92b8579f,0x176e69b5b5492410,0x410511a382082092,0x49a69a69a6b29cd6,0x4f9a680cd64b9ac8,0xf643b1fd8ee69a03,0x358ce6b09d82ebe7,0x5c3abdd44e6987c9,0xe49208208238f64,0x1049245845028158,0xde05f41a28861861,0x633c269a9b02adfc,0x516d17d14514516d,0x17d62fb15c53a38a,0x28a2983c50992482,0x8e1c67e08208208,0x24938dc683461861,0x81b8d06e34313f1a,0xd069b09a6c54000,0x73f00124820820,0xa233704104124991,0x88f248c3f8a2461a,0xc3701c8c2f9184ec,0x1f60ba6e45efcad6,0xeeaef4a1f89186a4,0xda5d79cdce5f1230,0xd607b01d3713660f,0x4dfa49208237f197,0x820820924affd7ef,0x8dc685461861804f,0x1a056135f7e347b8,0xd0a8557ce158bdf9,0x5800003500c2e092,0x4104106d19382082,0x9248b08a05341a2,0x8058be8140b0c2bd,0x7068b0af3c509b02,0x9a2fa2fa28a28bea,0xf1d77e29a2d3e8ab,0x9f14516924904121,0x8c5c104104104926,0x4825a3514209106d,0xa03925b176e284ba,0xf0918ba714551522,0xae7e1b68a6078911,0x7db4064920822318,0x7820820924820886,0x136117d10874422f,0xa05161861ab97861,0x861a7df2ffc54924,0x1041055641041049,0x249276000003a001,0x8128c6ba00ab7fc,0x5f5d1700e801d00,0x3ae80c3a00249041,0x183b208208249249,0x204003ab97c041a8,0xb77c141e050003e,0xb801d003a0001103,0xd14904117fb20820,0x822922922ae3c584,0x5028140be834502c,0x22c2b87156fe05b6,0x1356ee05f7d14514,0x5f45b4534538b8a2,0x97dc515117d24904,0x1218bdc104104924,0x925239a351ba1cb1,0xcd65a15b7e52bca5,0xcb1b0fb8d52b3407,0x9d54e59faa6157fa,0xc7355b5b63e7ed89,0x241041045de3b041,0x41249109a6c30c2,0x2fa6836117d108be,0x8845f4430adbcd1a,0x15b3c269a6c2b4f5,0x979b0c30c27c7249,0x41041041545ce08,0x2082493a419ec37b,0xa2d9d0d86b305a3c,0xc167ea1aaefc13ff,0x85d4ec7bfdb53b6a,0x41201008b7c76010,0x8242d7c00b0096a,0xe81a05a40d48c128,0x3012802500003138,0x1c0e0451de070389]:=by decide +kernel
theorem a7:Q 112 [0x1d106ae0fc026c2,0x6c0a1c0e1bfe0205,0xc00e803501d14904,0x11e7b20820822922,0xb6dc524080005b7d,0xf08004d899360500,0x407801d0000e8a4,0x8208f1d904104104,0x114915b5e0529202,0x8c35235a5bdfa941,0xb79c029377d09450,0x1da71283252ffc0a,0x329dc66eba6e7e6e,0x38072d4ba7ff5a95,0x6d2dbfc0ba0a2454,0x2b6dc56d78a48a0e,0x69075d5b4ed9f6c,0xbdbab63f5a75a516,0xd876bfea0b5ddade,0xd67b756afb55f5a7,0x5c7b7493fb673afd,0xf55c7ad7d56f8ead,0x4f29b51c1a6da714,0x3be36d20b4fc1b49,0x32fdad3725a5e0d2,0xe22aa2d205341a2,0x814402aa2b14d55a,0x3e28158a2343c0a1,0x3145169829a284c2,0x6bef14d8e8b4cb45,0xa60b2d14532b8a49,0x20827b1db9eda4e0,0x820824934aadd15b,0xb2bb2bb284da2e13,0x9666ecbab41e509a,0xfbe9769b6975d75a,0x6eba64f749241047,0x5ec820820924a54d,0x35555a3e6a35502b,0x4a8952b21fe95545,0x66aaab45cd84dd95,0x562b0c8f0980c060,0x31980820c2520860,0x820a50d0f42575a0,0xe82cae488417be00,0x251282490410,0x4171b2082082ee26,0x9a69a69a69a69a69,0xb09b0d34d34d34d3,0x40669a69ae174d36,0x1acff67b9a69a69a,0x69a69a6c26c677aa,0x69a69b0c30d92b34,0xd893734dadaa4920,0x820828b208208249,0x2280058210211054,0x2c145160b68a29a2,0x8a040e8a2fa28145,0x249041546ee08208,0x2082082493241208,0x6c9048cef1229055,0x22497c891161a044,0x92710222c3451512,0x81436f40a0410512,0x99ce69a68a050288,0xd34d34d144029a0,0xd14d069acdf9e836,0x2205628b0582c3b7,0x8a28a4920828c03d,0x11b38208209249a6,0x9a0334d34d34d84d,0xf40669b2d34d34d3,0x4d34d34d859ae6c3,0x4d34d34d36136311,0xd586186c861d9cd3,0x1baa08249208288d,0x7c1041049245859a,0xe28f451e837d140b,0x8b0b29c5637817d,0x84d61f8145f45f45,0x37d018a28a2fa2da,0x29beb33c53af8a29,0x8bc5151142649208,0x2431ab8208209249,0x24c90402806a3248,0xc9f142091868a2a8,0xad86a15531230d16,0x2467a492082231a7,0x8208209249249a69,0xa69a69a69a6c26c3,0x6137d019a6c3598e,0xcbf34d34d34d34d8,0x4d8c2f561861b218,0x74f34c4ea9248208,0x20a2397041041249]:=by decide +kernel
theorem a8:Q 128 [0xd8000,0x3a03a0d004204b8d,0x34015dff83b83a2f,0xa2e003aebbdc001d,0xe924820905d9041,0x410412499000000,0x220d1009401251a,0xc36313e0c957f023,0xd003aea23c0441a,0x1a1d0e924820903,0xd9041041249a5ddf,0x23a9c41ac1350ee7,0x820763c13508cd63,0x11e0c955f04006b2,0xa1bc01a800020924,0x901d9041041249a5,0xb4e03b9e4001b041,0xac0240288308023a,0x1a0219c006808940,0xa653b7d02082894d,0x9f923a9e476bc122,0x767c811d0d923afc,0x686c9a419c02242f,0x810d01128940a650,0x2082894d9701d8ee,0xbf8000eba7f0106a,0x30ff08355538140,0x1a80857003a00740,0x56022002c52410,0x47fec8208208a48a,0x48ad8f9351041ac1,0x474b89c8925d630,0xde0c953f0230d006,0xb2a13c0441ba9ac0,0xe8059248208fdd9,0x41041249a5bde04,0x1b24c240683449,0xc8c3455808e86808,0x47001a0225028769,0xd6e8104144a6bbc9,0x24361b23abe41ac8,0x94ff2492399dcbf1,0x592436241fc361a6,0x3f85128140a65020,0x82894d6f91d4f248,0xe9f8a28e978e8f8e,0x8773fc4e779ac617,0xc5cbad9d2a5e2462,0x8a0de88741bc51c3,0xe6678e0f6fb92482,0x8fbd90410412496,0xefb59d24b9932492,0x28de6371cdeb25cc,0xa80752399f248f39,0x2547a48c374d2e94,0x9241041047cec820,0x924cad5f004003ae,0x5fc0009b01cae9b0,0x280350105e007400,0xe801d01d00d14904,0x11efb20820820822,0x922b55c0011106a9,0x94088082700220,0xd4000393f1381c3,0xbc0820e27375f391,0xe49043648e3f1209,0x238de41ac894ff26,0x8918118903f05868,0xa2a25029c5e99408,0x20a25373c5345341,0xa28140a2034d34d3,0x4d345068a22a29a6,0x80c534535d018a6c,0x361702714d14d145,0x16986a22c1621fc5,0x14524904145c4e8b,0x208208249326a208,0x2081186ea6b11c3e,0x272249758e178325,0x43c08c3401aca807,0x743a4920823d7,0x66981820924d2dbf]:=by decide +kernel
theorem a9:Q 144 [0x2184d84,0xd845f41b09b08be8,0x2184d84d743c30c,0x30c30d86a33cd2ea,0x9a1d524904104155,0x904104104124934d,0x34d34d34d34d84d8,0x69a69a0334d86c2e,0x4e69a69a69a69b0,0x9b1cfea9a69b0c30,0xd86c4639afcf5492,0x4104105164104104,0x924486c36485882c,0x2c1b0d0244e77562,0x71fab21b0d8917e6,0xc48af34d1ea9a1d5,0x44a05029940820a2,0x53f1cd34d34d34d3,0x4d361361a69a6bef,0xcd36137d8139a69a,0x69a69a6c26c73baa,0x69a6c30c361b1f6e,0x6bebd52490410414,0x590410417d3e3241,0xa17a0d4e836481,0xeae284a7f90ff5ac,0x68fc663c1454a6f8,0x6ab61aa285c2d16f,0xd56c2d14f0d1617,0x3d15d8e924820917,0xd90410412498b7be,0x7cd34d34d37d3426,0x69a69a6bd3e08e6a,0x9fd48e6b2fcdf7d5,0x379be9b0b7cb9b0b,0xf49241048aec8208,0x20be3f134d340669,0xa6fa6da69a69acd3,0x5ebef2735cde2bf7,0xdedda6dbedaacf34,0xcffe92482094c89e,0x537c3820924d3cbb,0xabb2bad394d6ecb6,0xbd1dd965403ca6b9,0x6599bb4d28ba4074,0xab3e974ceee80dd7,0x492410488ec82092,0x4eedeff1b8d80cd7,0x538db4cd60379fbc,0x7e3680799d4fb6f7,0x701bdbea64920824,0x3f64105ecf89a69a,0x69a69a69a6c26c34,0xd34d7af9a6c26cb1,0xb34d86bd5de9e69a,0x69a69acd84d86bd1,0xde7e69a69b09b1cc,0xeac30c34cdea9248,0x20820820a2c82092,0x4e840b047003a007,0x7034500502bcdc6d,0x8000000b001a0014,0x9149041159041041,0x41149d81603cdc0,0xd740108128c6ba,0xac6fc1d15d02fa,0x2e01d01d0e801d74,0x6007412482090dd,0x904124904124910c,0x30d8457978843ba1,0x1608e0586184d85c,0xbf0c32186c26a27c,0xc7ea924820820aac,0x820820820924a410,0xc2542546841e4e82,0x12baf1f5a1469b90,0x9409402c0004a252,0x49041041217b2082,0x82493801451a100,0x414578be143b8516,0x8f85143a28740a2,0x8be8a28a49208208,0x2a909c1041041049,0x245845341a28058a,0x5f40a2139c26c2e,0xc228058b0b95c0be,0x9a0314d17d74062d,0x22faf0f7838a68be,0x8a2fae8a28ae8a28,0xa897145149241041,0x48641f041041249]:=by decide +kernel
theorem a10:R 160 13 (p [0xd34d181b86,0x34d06e18d183b9f1,0xa6e1a61802f0c680,0x122e000410414594,0x5fde0820824928a2,0xfef45164a68a2134,0x6d46d05fee8a28a2,0x8b09a2edf76d2510,0x5129a2431588d1e4,0x9b184d111a43d1b4,0x144069309da484c1,0xe41099269a69a69b,0xe9b69a69a69afe78,0x239aed7159a0337d,0xf6d36d36d4839b0b,0xf4924104a6c82082,0x924c90402840d4e,0x8364835142767848,0xc7efcb60a2a86ab6,0x1aa2a62b69483c34,0x585c48c749241044,0x6c820820924924c3,0xbf5c600bce8c211,0x8e601786b83b1f42,0xcd7c31cc02e105ab,0x5f00002c23fc0363,0x8005608208246f64,0x104104924926185f,0xae2fa0506ba28161,0x1402c579b816175f,0x817d14517df5b62f,0xa2fa28a28a28be8a,0x8f714535f8a28a49,0x2082436410410492,0x49251a680d1a6e58,0xd50d45234d469ab1,0xab1a0b35ac6e46e5,0x35469ab28a69ced8,0x1049241051641041,0x492514514514426,0x888d1b4144945145,0x94d145161345d6f6,0xda4dad129a213218,0x8d1e41b184d111a3,0x9d1b41b1828926b7,0x21da4a2088c10992,0x69a680cd36135d01,0x9a6c36d019a69a69,0xa69a69b0bf5cd869,0xa69a69b09b1d4ea9,0xa69b0c30d86c46f9,0xa6af541049241051,0x64104104924430bf,0x5e184d86117d1087,0x4421d36136117d00,0x430c35d3f0c309b0,0x9b0d84d46b9a9e2a,0x492082082ab20820,0x8249249220b24b44,0xe88bd103a6c3408,0xa1b21aa1b1544a05,0x29940c05128934d,0x34d34d34d34d84d8,0x6c26fa0334d86c2d,0xf7e69a69a69a69b0,0x9b1d1ea9a69b0c30,0xd86c4579a69f5492,0x4104105164104104,0x924d34d34d37d36d,0x34d34d35ebef2f35,0xd5e2b34066fbeda6,0xda6da8a73617e924,0x82094d9041041249])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=m3 B p10u2d1 p10u2d2 173 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d1 i n:=f2 Cp10u2d2.safe ok
theorem a0:Q 0 [0x6b35c6,0xe360335d4e36d335,0x80e679aea66b69f0,0xe63cbf3580e5bc97,0x8dc2f99d4fb6b1c0,0x657ea64920820822,0x9d90412490582fd9,0x5febbeca777d6dba,0x309bbec9ff5d92e,0xb3580e13baeddb7,0x82fd66e0bf5b723e,0x43abf41fbefadbf4,0x71ff06933efea4f,0xd4994749e6c92410,0x44fb208208208249,0x2680cd019a69a69a,0x6ba6ba69ac334066,0x80cd01bb1dcd019a,0x69a6c6c166b01eaa,0xb35b39bed2adfd74,0xd74f79aeba492082,0x8225d9041041249,0xd758df19e2fdbac5,0x7d69d6945ea0389f,0x8388f0fe1bdbac2f,0x84faeaf1fb6ebdaf,0xeacbd87aaf54fac1,0xf29c1781f4db4a47,0x3ce77eda4a7680e0,0x3e0cabdaffca3bf7,0x6d92482088f64104,0x104925f7be794072,0x80e955ba2b765765,0x76509bdf9406eeaf,0x36f5e501badb9406,0x1379e139666eaaf5,0x78fdb09b57a5d60f,0x6d2ebaeb4dd74a7b,0xa49208208221d904,0x104124934d34d358,0x6680cd019a03c99a,0x4334d34d619a0334,0x66bbf76e6baf099,0xac329e4f267b34f7,0x65cd619ed1f9ac33,0xdb6f26db3da37358,0x64dc864920837b0d,0xe082082082492e9d,0xcfb0c06c301b9701,0xb8f01b0dc3b0dbfb,0x776ded9dafb5764e,0xbbd47b0ecbb4f68e,0x69d864bc6f924820,0x8770ce0820824920,0xb05a4fdf5df5df5b,0x6e80c86efacffd76,0xa7eb37f7d6d82cd6,0xcbddc9b2705e4f16,0xc350e83f7df5b7e8,0xd2671fd49927498,0x4ca693cd92482085,0xf641041049249244,0x67311b0e90182fdc,0xde0ba4178ba45749,0xcd8fd203c9b1705d,0x3db05d2c3d8382f1,0x603c188cd683c5af,0xf5ee2335e4d7788f,0x278b61a7fc982c16,0x8337e0b4182c9241,0x41042b8ec104104,0x92573adf3dda7bb5,0x6bda23b44723b406,0x7b59e7bb563abf56,0xeabd53da2329a9f5,0x2e7b51e7b50e9fcf,0x6c3b2e233d88cdb9,0xec468dd3b9a73d80,0xc8f9173d88ca69bd,0xb649208213c23820,0x820924a674be69a6,0x9acd019a69a6a0cd,0xd4d34d6680cd34d3,0x40683f75a4d6180f,0x669ad06c36de0cd,0x359ac33507933db0,0xecbea6eb6335062b,0x249041249bdb2082,0x82493aea7bb6d91,0xbad349bb4bb494dd,0x19ed2bda93dd69a,0x4dda523bb494ddd5,0x9ed1feb6349a0c47,0xa88d1b9ed874eeed,0x91da0391a4c7fdb4,0x94d26db24904107e,0xc820820924820a2f,0x44e87d0ba0f69eed,0xa7bb69a073fe7dcf,0x79e73bed33aed339,0xe71cdf9b7b19af34,0xe67c7b8ef91eeccb,0x9248208376410492,0x41050663d2661d26,0xea4cbfba9375268b,0x74065dcb796774af,0xa4dd2aee94f49947,0x27e6b26e4bd06932,0x4e8323e45d069329,0x90f20e9349a4c7f8,0xf71de934994d2603,0x49b6db649208209d,0x9041041249249058,0x2fdf7d77d6dba03f,0x5db5d218e7f5da9f,0xa037407ebb6ba431,0xbe0b218d7059ad26,0xb3d8afd01b6f07e,0x80edf6d91fa936db,0x6c9241040fb20820,0x8208249233c63ded,0x929b37b298bf298b,0x729d6f04a64dec76,0x2bd9bd94c5389f12,0xe23c4387f24a60de,0xc3b86f0cf7b642fb,0x215c7613c23ded9d,0x8f7b07e0def75bc1,0xbdc0c17c0c1381f0,0x2e480f06b78201c9]:=by decide +kernel
theorem a1:R 16 10 (p [0x1a,0x6b359a69a682cdd4,0xd34d34d8d82cdd69,0x3406680cd019b1b0,0x1f0f56d9a6b45174,0xeacd74e682c46b9c,0xdd4dd5179a830592,0x4820a2ec38cf6410,0x4104924d619b49cd,0x19a03059adb7833,0x407ac8cd019a6b35,0x9b59cd34d05d4737,0x5369b9a69a6c6c16,0x6eb1bd566b9f3416,0x735be6ea6ea89cd3,0x1e0b04124904118e,0xc8208209249a6d67,0x3406c334df4d099a,0x69a680cd359a680f,0xd3633ba6b0cd4982,0xcf669a0334d7eb6c,0x178b09c8cd61fa69,0xed0f9a93f4924106,0xf6cdeeaf82082092,0x49a6b36939a0361d,0x573407eb6cd01db5,0x3cd019a69a03619a,0x6fb4fcdb4d34d34d,0x35caf362f8acd019,0xbefb9bed36d36d42,0xe6987f4924924104,0xa6c82082092482c1,0x751fdf69ffaeba03,0x6d84ddf68ffaed4f,0xd94eefadb059ae2b,0xbb9372e0bf4178bf,0x5b79361b6f06b5d0,0x7efbeb6fd01b6f06,0x9341fea4cbffa134,0x5a4f364920822fd9,0x41041249249d750,0x9db6ba1375d0194c,0xf745ed75a6137697,0x6945ea6b21b8fd48,0x62b11eb4c8c86c3a,0x6da7776d253b4069,0x3b6945dadb249041,0x16ec820820924924,0x9a6b34066b0cd019,0xa0301e0cd01ba036,0xde0cd019a6d3734d,0x34d74d74065334d3,0x4d35ba6eb29a0335,0xda6d35d35d699aeb,0xa492492082536410,0x4104924d34d34d01,0x9a0334df4d3d9a68,0xc0669a03f4d88e1,0x335866fb933d9a68,0xcd619aef7fadb05,0xe2d12990ff7e9a7b,0x40e697721924820d,0xec777ba5e0820824,0x92680cda4e69a69a,0x69b47cda2e69b43d,0x8741cd01cff9eedb,0xc19a039df39e6fcd,0x73406680c0669b2d,0xe4f9b0fe1bbcf35c,0x39acfd8bacf36566,0xa573fe696f1ce492,0x820822bd9041041,0x24934d34d34d3406,0x680fd36d34d34d01,0x80fd36d099ac334d,0x19ac3f4167b36d3,0x6d49e6dadb340689,0x4c279b2cfe924820,0xded9041041041249])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (s a1))
end Cp10u2d1
namespace Cp10u2d0
def R:=m3 B p10u2d0 p10u2d1 26 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):j5 p10u2d0 i n:=f2 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x19e63,0x97e5baff832bf065,0x393e4b91e43e0c7f,0x1dc6f19c5f15c4f8,0x7c470fc370be275f,0xc2707d7f05c0f249,0x4101d9041041249])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬c2 full b4 (b7.s1 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[0,4]⟩,⟨.and,[0,2]⟩,⟨.and,[1,5]⟩,⟨.or,[3,5]⟩,⟨.not,[6]⟩,⟨.or,[7,8]⟩,⟨.and,[10,11]⟩,⟨.and,[0,1]⟩,⟨.or,[4,9]⟩,⟨.or,[3,13]⟩,⟨.not,[15]⟩,⟨.or,[12,16]⟩,⟨.and,[14,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(4933672496776323072 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_133877__k13
open PEqualNP.Outside.V_meta_133877__k13 in
theorem PEqualNP.Outside.V_meta_133877__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933672496776323072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933672496776323072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
