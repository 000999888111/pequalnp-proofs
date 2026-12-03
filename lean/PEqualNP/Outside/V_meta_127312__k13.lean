import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127312__k13
namespace jr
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
theorem gk (d a b:Nat) (conj:Bool):g5 d (b5 d conj a b):=by
 cases conj <;> simp [g5,b5,Nat.and_assoc,Nat.and_self]
theorem gx (d a:Nat):g5 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cd {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2;simp [e,b6]
 · intro e
   apply nc.1;simp [e,b6]
theorem gp (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem ct {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb;intro nc h
 rcases h with h | h | h | h | h
 · subst a
   cases cmp
   · exact Or.inr (by simpa [b5] using hb)
   · exact (nc.1 (by simp [b5])).elim
 · subst a
   cases cmp
   · exact (nc.2 (by simp [b5,gp])).elim
   · exact Or.inr (by rw [b5,if_pos rfl,Nat.and_comm d b,hb,hb])
 · subst b
   cases cmp
   · exact Or.inl (by simpa [b5] using ha)
   · exact (nc.1 (by simp [b5])).elim
 · subst b
   cases cmp
   · exact (nc.2 (by simp [b5,Nat.or_comm a d,gp])).elim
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
 | unary a=>exact gx _ _
 | binary conj a b=>exact gk _ _ _ _
theorem gn {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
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
    rename_i a;have nna:=cd useful;have ma:=r.old nna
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
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gn active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b;have va:=ra.valid all;have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases ct cmp va vb useful hs with eq | eq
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
      rw [restoreB,gn active an,Finset.insert_erase active];exact run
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
inductive f5 (d:Nat) (h5:List Nat):Nat->List Nat->Prop
 | raw:f5 d h5 0 h5
 | step {p:Nat} {bank:List Nat} {z:Nat} :
  f5 d h5 p bank->Step d bank z->f5 d h5 (p+1) (z :: bank)
theorem f5.valid {d p:Nat} {h5 bank:List Nat} (h:f5 d h5 p bank) (raw:∀ z∈h5,g5 d z):∀ x∈bank,g5 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f5.reduce {d p s b4:Nat} {h5 bank:List Nat} {S:Finset Nat} (h:f5 d h5 p bank) (raw:∀ z∈h5,g5 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h5)/\Run d b4 q R:=by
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
def d6 (d:Nat) (w:List Nat) (g:Gate):Nat :=
 match g.op,g.inputs with
 | .and,[]=>d
 | .or,[]=>0
 | .not,l=>b6 d (w.getD (l.headD w.length) 0)
 | .and,[i]=>w.getD i 0
 | .or,[i]=>w.getD i 0
 | .and,i :: j :: _=>b5 d true (w.getD i 0) (w.getD j 0)
 | .or,i :: j :: _=>b5 d false (w.getD i 0) (w.getD j 0)
 | _,_=>0
theorem h6 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
 by_cases hi:i < w.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact .mem (inBank _ (List.getElem_mem _))
 · rw [List.getD_eq_default _ _ (by omega)]
   exact .zero
theorem cr (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d6 d w g):=by
 cases op:g.op
 all_goals try exact .existing .zero
 case and =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d6,op,h] using (Step.existing Read.full:Step d bank d)
  · simpa [d6,op,h] using Step.existing (h6 d inBank i)
  · simpa [d6,op,h] using Step.binary true (h6 d inBank i) (h6 d inBank j)
 case or =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d6,op,h] using (Step.existing Read.zero:Step d bank 0)
  · simpa [d6,op,h] using Step.existing (h6 d inBank i)
  · simpa [d6,op,h] using Step.binary false (h6 d inBank i) (h6 d inBank j)
 case not =>
  simpa [d6,op] using Step.unary (h6 d inBank (g.inputs.headD w.length))
 all_goals simpa [d6,op] using (Step.existing Read.zero:Step d bank 0)
def l7 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d6 d l g]) w
theorem x0 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l7 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d6 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cr d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept;refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
theorem p7 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
 cases w <;> simp
theorem dw (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d6 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval,hi]
   · simp [d6,op,h,GateOp.eval,p7]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p7]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval]
   · simp [d6,op,h,GateOp.eval,p7]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p7]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d6,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d6,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p7]
theorem cb (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l7 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l7 d gs (w++[d6 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dw _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem z2 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q7:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q7 i) (b4:∀ i,C.eval (q7 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=x0 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l7 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=cb d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l7 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p7]
    rw [bits] at output;exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l7 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l7 d C.gates raw).length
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
namespace g8.f6
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j7 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def m1 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem j1 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:m1 R S k) (a:Nat):m1 R (insert a S) (k+1):=by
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
theorem m2 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:m1 Q B k):m1 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
theorem jz {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d4 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v6 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem s1 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j6 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t6 (a:Nat) (tail:Finset Nat):=insert a tail
def x5 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q5 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j0 {d a b c ka kb tail v}:v∈q5 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q5,Finset.mem_insert,j6,or_assoc]
theorem j9 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j6]
theorem r7 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j7 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j7 d out S i j):j7 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l5 (d a i:Nat):=if i=a then b6 d a else i
theorem n5 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t6 a tail) i row):f7 d out (x5 d a keep tail) (l5 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j9.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l5,hit])).elim
   · have base:=same a (by simp [t6]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l5,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x6 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t6 a tail) (pal:m1 (j7 d out (x5 d a keep tail)) (x5 d a keep tail) k):m1 (j7 d out (t6 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j6.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t6 a tail:=by
  rcases j6.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m2 (l5 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l5,hit,x5]
   · have it:i∈tail:=(j6.mp hi).resolve_right (fun h=>hit h.2)
     exact j9.mpr (by simp [l5,hit,it])
 · intro i hi j hj edge
   apply r7 (K:=K) (l5 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l5,ua,va] using ne
   · intro u hu p sp
     exact n5 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l5,f1 sp.1,f1 sq.1] using diff
     · simpa [l5,hit] using diff
def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def s0 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem l0 {a b ka kb tail i}:i∈s0 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [s0,j6,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q5 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q5 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q5 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j0.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d4 c dr,d4 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h7,inside])
  · subst z
    apply same b (by simp [h3])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [h3])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jz c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d4 c dr,d4 c dq,←eb] using change
   have fact:=v6 c _ _ _ g
   exact ⟨by simpa [h7,d4 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d4 c dr,d4 c dq,←ea] using change
     have fact:=s1 c _ _ _ g
     exact ⟨by simpa [h7,d4 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem w0 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q5 d a b c ka kb tail)) (pal:m1 (j7 d out (q5 d a b c ka kb tail)) (q5 d a b c ka kb tail) k):m1 (j7 d out (h3 a b tail)) (s0 a b ka kb tail) k:=by
 let K:=s0 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (h3 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m2 (h7 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q5]
   · have ti:i∈tail:=by
      rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j0.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r7 (K:=K) (h7 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h7,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
inductive l4 (d out:Nat):Nat->Finset Nat->Prop
 | done:l4 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l4 d out b (insert (b6 d a) (b3 tail keep a))) :
  l4 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l4 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l4 d out (n+1) (insert a (insert b tail))
theorem l4.oldRun {d out n S} (h:l4 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n6 (d out:Nat) (S:Finset Nat):∀ i,¬j7 d out S i i :=
 fun _ h=>h.1 rfl
theorem l4.color {d out b S} (h:l4 d out b S):∃ k,m1 (j7 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e;have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x6 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [t6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=w0 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h3,s0,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore b
      simpa [h3,s0,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) (j1 (n6 _ _ _) hcore b) a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g8.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g8.f6
inductive j2 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j2 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j2 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j2 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j2 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j2 d out (s+1) u (insert a (insert b tail))
theorem j2.binRun {d out b u:Nat} {S:Finset Nat} (r:j2 d out b u S):l4 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jl {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j2 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,p0,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,p0,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gr {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x;simp only [List.mem_toFinset]
 refine ⟨sub x,fun xraw => ?_⟩
 by_contra missing
 obtain ⟨i,j,dom,diff,other⟩:=essential x xraw
 exact diff (r.agree i j dom (fun w hw=>other w (sub w hw) (fun eq=>missing (eq▸hw))))
def b2:List Nat->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>Nat.blt a b&&b2 (b :: rest)
theorem y4 {a b:Nat} (h:Nat.blt a b=true):a < b:=Nat.le_of_ble_eq_true h
theorem kh {a b:Nat} (h:Nat.ble a b=true):a<=b:=Nat.le_of_ble_eq_true h
theorem v3 {l:List Nat} (h:(!l.isEmpty)=true):l≠[]:=by
 cases l <;> simp at h ⊢
theorem d7 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h;have hab:a < b:=y4 h.1;intro x hx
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
   have hlt:=d7 h;simp only [b2,Bool.and_eq_true] at h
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
theorem g9 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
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
      · intro x hx; exact d7 h x (g9 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=45093168192749548
def h5:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q7 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jv {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q7 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j2 full b4 b u h5.toFinset:=by
 have rawValid:∀ x∈h5,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h5.map (·.testBit i.val)=q7 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=z2 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
 have ess:∀ x∈h5,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h5,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h5.toFinset:=gr run sub (fun x hx=>by
  obtain ⟨i,j,ne,other⟩:=ess x hx
  exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
 obtain ⟨b,u,c,r⟩:=jl run
 exact ⟨b,u,by omega,equal▸r⟩
end c3
namespace c3
open b0
def f4 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f4 w t
theorem cp {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f4]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f4,le]
  · simp [f4,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f4 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w9 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cp,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
theorem jd {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x;rw [List.mem_toFinset,w9,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
theorem jc {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x;rw [List.mem_toFinset,w9,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
theorem hy (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
theorem fn (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d8 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fy {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d8 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d8,h,nc.1,nc.2]
def g0:=[false,true]
def m3 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m3 w t
theorem cf (w:Nat) (l:List Nat):m3 w l=f4 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m3,f4]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb;simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m5 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m5 a b ka kb vs
  | false=>m5 a b ka kb vs
theorem cl (a b:Nat) (ka kb:Bool) (l:List Nat):m5 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m5,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gl (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m3 w (m5 a b ka kb l)
theorem df (l:List Nat) (w a b:Nat) (ka kb:Bool):gl l w a b ka kb=c9 l w a b ka kb:=by
 simp [gl,c9,cf,cl]
def p1 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>p1 z vs
theorem ck (z:Nat) (l:List Nat):p1 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [p1,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l3 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !p1 z l
theorem m6 (d:Nat) (l:List Nat) (z:Nat):l3 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l3,d8,h0,hd,ck]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bw {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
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
theorem r8 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f4 z l)=true:=by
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
    | inr m=>exact Nat.lt_trans hlt (d7 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply f0 _ (ih (f3 hl) ht_ni);intro x hx
    cases bw hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d7 hl x m
theorem y1 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply f0 _ (ih (f3 hl))
    intro x hx;exact d7 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem bc {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r8 (y1 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m8 {d z:Nat} {l:List Nat} (h:d8 d l z=true):z∉l:=by
 simp only [d8,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bg (b:Bool):b∈g0:=by cases b <;> decide
def p4 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d8 d l z then g0.map (fun k=>c9 l z a a k k) else []
def l2 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem kc {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p4 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bg k,rfl⟩
theorem fx {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l2 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bg op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bg ka,List.mem_map.mpr ⟨kb,bg kb,rfl⟩⟩
theorem kj {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l2 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fx (d:=d) hb ha lt op kb ka (by simpa only [fn d a b] using pass)
   rwa [fn d a b,hy] at h
 · exact fx ha hb lt op ka kb pass
theorem jf {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j2 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p4 d l,j2 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l2 d l,j2 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fy nc (repr▸fresh);exact Or.inr (Or.inl ⟨_,rfl,_,kc ha k pass,(jd repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fy nc (repr▸fresh);exact Or.inr (Or.inr ⟨_,rfl,_,kj ha hb ne op ka kb pass,(jc repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def b9 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\j2 d out b u s.words.toFinset
def y2 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n7 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p4 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l2 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem fb {d out:Nat} {s:State} (fits:b9 d out s):y2 out s=true\/∃ t∈n7 d s,b9 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jf run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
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
def fz (s:Finset Nat) (r q:Nat):Prop :=
 ∀ w∈s,w.testBit r=true->w.testBit q=true
def w4 (d out:Nat) (s:Finset Nat) (nots:Nat):Prop :=
 ∃ h:Nat->Nat,(∀ r,h r < 2^nots) /\
  ∀ r q,d.testBit r=true->d.testBit q=true->fz s r q →
   h r<=h q/\(h r=h q->out.testBit r=true->out.testBit q=true)
theorem gw (d out:Nat):w4 d out {out} 0:=by
 refine ⟨fun _=>0,by simp,?_⟩
 intro r q dr dq sub
 exact ⟨le_rfl,fun _=>sub out (Finset.mem_singleton_self _)⟩
theorem gj {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fl {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w4 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w4 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev;refine ⟨h,rng,?_⟩;intro r q dr dq sub;apply prior r q dr dq;intro w hw
 rcases Finset.mem_insert.mp hw with rfl | mem
 · have A:=sub a (Finset.mem_insert_self _ _)
   have B:=sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
   cases op <;> simp [b5,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
 · rcases gj.mp mem with mem | ⟨_,rfl⟩
   · rcases gj.mp mem with base | ⟨_,rfl⟩
     · exact sub w (by simp [base])
     · exact sub _ (by simp)
   · exact sub _ (by simp)
theorem gg {d out a k:Nat} {ss:Finset Nat} {keep:Bool} (prev:w4 d out (insert (b6 d a) (b3 ss keep a)) k):w4 d out (insert a ss) (k+1):=by
 obtain ⟨h,rng,prior⟩:=prev
 let f (r:Nat):=(if a.testBit r then 2^k else 0)+h r
 refine ⟨f,?_,?_⟩
 · intro r
   have hr:=rng r;simp only [f,pow_succ]; split <;> omega
 · intro r q dr dq sub
   have mono:=sub a (Finset.mem_insert_self _ _)
   by_cases same:a.testBit r=a.testBit q
   · have c9:fz (insert (b6 d a) (b3 ss keep a)) r q:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | mem
      · simp [b6,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
      · rcases gj.mp mem with h | ⟨_,rfl⟩
        · exact sub w (by simp [h])
        · exact mono
     obtain ⟨le,stable⟩:=prior r q dr dq c9;simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r;simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
     exact ⟨by omega,fun eq=>False.elim (by omega)⟩
def d5 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>(if out.testBit r && !out.testBit q then 1 else 0)+d5 out q rest
def k9 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fz s r q/\k9 d s q rest
theorem w7 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k9 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k9]
theorem z7 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w4 d out s k) (chain:k9 d s r xs):d5 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d5 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d5] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain;have sum:=ih tail;obtain ⟨le,eq⟩:=stable r q dr (w7 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d5,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true];omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d5,zero,Bool.false_eq_true,if_false,zero_add];omega
end b7
namespace b7
def z3 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x4 (w r:Nat):z3 w r=w.testBit r:=by
 simp [z3,Nat.testBit]; rfl
def j3 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match z3 out r && !z3 out q with | true=>1 | false=>0) (j3 out q rest)
theorem s8 (out r:Nat) (xs:List Nat):j3 out r xs=d5 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j3,d5,x4,ih]
  cases out.testBit r && !out.testBit q <;> rfl
def bf:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!z3 w r||z3 w q)&&bf ws r q
def x3 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>z3 d r
 | q :: xs=>z3 d r&&bf ws r q&&x3 d ws q xs
def v2:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!w.testBit r||w.testBit q)&&v2 ws r q
theorem gc {ws:List Nat} {r q:Nat} (ok:v2 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [v2,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok;intro w hw hr
  cases List.mem_cons.mp hw with
  | inl eq =>
   subst eq
   cases ok.1 with
   | inl h=>rw [h] at hr; cases hr
   | inr h=>exact h
  | inr mem=>exact ih ok.2 w mem hr
def v7 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>d.testBit r
 | q :: xs=>d.testBit r&&v2 ws r q&&v7 d ws q xs
theorem dm {ws:List Nat} {r q:Nat} (ok:v2 ws r q=true):fz ws.toFinset r q:=by
 intro w hw hr;exact gc ok w (List.mem_toFinset.mp hw) hr
theorem gd (ws:List Nat) (r q:Nat):bf ws r q=v2 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bf,v2,x4,ih]
theorem gm (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x3 d ws r xs=v7 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x3,v7,x4]
 | cons q xs ih=>simp only [x3,v7,x4,gd,ih]
theorem fg {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v7 d ws r xs=true):k9 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v7,Bool.and_eq_true_iff] at ok;exact ⟨ok.1.1,dm ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t8 {d out b u:Nat} {s:Finset Nat} (run:j2 d out b u s):w4 d out s u:=by
 induction run with
 | done=>exact gw _ _
 | unary _ _ _ _ _ _ ih=>exact gg ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fl ih
theorem n1 {d out b u r:Nat} {ws xs:List Nat} (run:j2 d out b u ws.toFinset) (h:v7 d ws r xs=true):d5 out r xs < 2^u :=
 z7 (t8 run) (fg h)
end b7
namespace b7
def p3 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
theorem cm {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no;apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r4 {scope w:Nat} (ok:p3 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok;obtain ⟨r,hr⟩:=cm (bne_iff_ne.mp yes);rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no;apply (bne_iff_ne.mp ne);apply Nat.eq_of_testBit_eq;intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k3 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p3 shared a.1||p3 shared b.1
end b7
namespace b7
def m4 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
end b7
namespace b7.c4
open c3
def tile (s:Nat) (f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>2^s*tile s (fun x=>f (x+1)) n+f 0
theorem n9 (s:Nat) (f:Nat→Nat) (bounded:∀ k,f k < 2^s) (n a p:Nat) (hp:p<s):(tile s f n).testBit (s*a+p)=(decide (a<n)&&(f a).testBit p):=by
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
theorem dj (s:Nat) (f:Nat→Nat) (n w:Nat):tile s f n*w=tile s (fun x=>f x*w) n:=by
 induction n generalizing f with
 | zero=>simp [tile]
 | succ n ih =>
  simp only [tile,Nat.add_mul,Nat.mul_assoc];rw [ih]
def jw (s:Nat):=tile s (fun _=>1) 64
def clip (w:Nat):=w&&&full
def w5:Nat :=
 let a:=1|||(1<<<66)
 let b:=a|||(a<<<132)
 let c:=b|||(b<<<264)
 let d:=c|||(c<<<528)
 let e:=d|||(d<<<1056)
 e|||(e<<<2112)
def q9:Nat :=
 let a:=1|||(1<<<65)
 let b:=a|||(a<<<130)
 let c:=b|||(b<<<260)
 let d:=c|||(c<<<520)
 let e:=d|||(d<<<1040)
 e|||(e<<<2080)
theorem bl:w5=jw 66:=by decide +kernel
theorem z9:q9=jw 65:=by decide +kernel
def rows (w:Nat):=w5*clip w
def cj (w:Nat):=(q9*clip w)&&&w5
def cols (w:Nat):=cj w*full
theorem s4 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
theorem fc (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fq (w:Nat):cj w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq;intro j;let q:=j/66;let p:=j % 66
 have hp:p<66:=Nat.mod_lt _ (by decide)
 have pos:66*q+p=j:=by dsimp [q,p];omega
 simp only [cj,z9,bl,jw,dj,Nat.one_mul,Nat.testBit_and]
 rw [←pos,n9 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n9 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n9 65 (fun _=>clip w) (by intro; exact lt_trans (s4 w) (by decide)) 64 q q (by omega)]
     cases h:(clip w).testBit q <;> simp [hq,h]
   · have one:(1:Nat).testBit p=false:=Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
     cases h:(clip w).testBit q <;> simp [hq,h,one]
 · simp [hq]
theorem dl (w:Nat):rows w=tile 66 (fun _=>clip w) 64:=by simp [rows,bl,jw,dj]
theorem gq (w:Nat):cols w=tile 66 (fun q=> if (clip w).testBit q then full else 0) 64:=by
 rw [cols,fq,dj];congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def c2:Nat:=rows b4&&&cols (full^^^b4)
theorem z6:c2=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m4 mono (rows w) (cols w)|||bad mono ws
def kf (mono:Bool) (ws:List Nat):Bool:=(c2&&&bad mono ws) != c2
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dl,n9 66 (fun _=>clip w) (by intro;exact lt_trans (s4 _) (by decide)) 64 q p hp]
 simp [hq]
theorem kp (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gq,n9 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),fc _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kf mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(c2&&&bad mono ws).testBit j≠c2.testBit j:=by
  by_contra! no;exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:c2.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:c2.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66;let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1;rw [←eq,z6,Nat.testBit_and,Bool.and_eq_true_iff] at hit;have raw:=hit.1
 rw [dl,n9 66 _ (by intro; exact lt_trans (s4 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s4 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2;rw [kp _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [fc _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw;have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m4 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dn:=clear h.2 hw;rw [←eq] at dn
 cases mono <;> simp only [m4,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,kp _ _ _ hq hp,fc _ _ hp] at dn ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem hg {s:State} (ok:kf (s.inv==0) s.words=true):¬ b9 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u;obtain ⟨rank,bound,stable⟩:=t8 run
   have le:fz s.words.toFinset p q:=by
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
open c3 g8.f6
def q1 (stride:Nat):Nat->Nat->Nat
 | 0,x=>x
 | n+1,x =>
  let a:=q1 stride n x
  a|||(a>>>(stride*2^n))
theorem y3 {stride n x j:Nat} (hit:(q1 stride n x).testBit j=true):∃ q < 2^n,x.testBit (stride*q+j)=true:=by
 induction n generalizing j with
 | zero=>exact ⟨0,by decide,by simpa [q1] using hit⟩
 | succ n ih =>
  simp only [q1,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with h|h
  · obtain ⟨q,hq,yes⟩:=ih h
    exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
  · obtain ⟨q,hq,yes⟩:=ih h
    refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def c5:Nat:=rows full&&&(rows b4^^^cols b4)
theorem bv:c5=(rows full&&&(rows b4^^^cols b4)):=rfl
def c7:List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,rows w^^^cols w) :: c7 ws
theorem y9 (ws:List Nat):c7 ws=ws.map (fun w=>(w,rows w^^^cols w)):=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [c7,ih]
def d9 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d9 i ps else p.2|||d9 i ps
def f2 (ds:List (Nat×Nat)) (i:Nat) :=
 q1 66 6 (c5^^^(c5&&&d9 i ds))&&&full
theorem jh {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d9 i ds).testBit p=true:=by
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
theorem q6 {w r:Nat} {ws:List Nat} (hit:(f2 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f2,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y3 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dl,n9 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gq,n9 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d9 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d9 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1;simp only [bv,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair;refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y9]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jh inside ne d;rw [good.2] at falseBit
   contradiction
theorem p8 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k3 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j7 full b4 ws.toFinset i j:=by
 let shared:=f2 (c7 ws) i&&&f2 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f7 full b4 ws.toFinset i r/\f7 full b4 ws.toFinset j r:=by
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
  exact ⟨q6 x,q6 y⟩
 change p3 shared i||p3 shared j=true at pass
 rcases Bool.or_eq_true_iff.mp pass with l | h
 · obtain ⟨r,q,hr,hq,diff⟩:=r4 l
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
 · obtain ⟨r,q,hr,hq,diff⟩:=r4 h
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def h4 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f2 ds w) :: h4 ds ws
def r0 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k3 a b&&r0 a bs
def q4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r0 a rest&&q4 rest
theorem v1 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:r0 a bs=true):∀ b∈bs,k3 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [r0,Bool.and_eq_true] at h;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
theorem w8 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h4 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem db {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q4 (h4 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k3 (i,f2 ds i) (j,f2 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h4,q4,Bool.and_eq_true] at hp;have hlt:=d7 hord;intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact v1 hp.1 _ (w8 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f3 hord) hp.2 i mi j mj hij
def l8 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q4 (h4 (c7 ws) vs)
theorem t0 {s:State} {mask:Nat} (pass:l8 s.words mask s.bin=true):¬b9 full b4 s:=by
 simp only [l8,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;have covered:=db nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p8 (Nat.ne_of_lt lt) (covered i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have p0:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at p0;rw [List.toFinset_card_of_nodup nd] at fit;omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def p6 (b u:Nat):State:=⟨h5,b,u⟩
end b7
namespace g8.f6
def y6 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z5
open b0
def r1 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem j1 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:r1 R P S k) (a:Nat):r1 R P (insert a S) (k+1):=by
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
theorem m2 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:r1 Q V B k):r1 R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
theorem jz {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d4 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v6 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem s1 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j6 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t6 (a:Nat) (tail:Finset Nat):=insert a tail
def x5 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q5 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j0 {d a b c ka kb tail v}:v∈q5 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q5,Finset.mem_insert,j6,or_assoc]
theorem j9 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j6]
theorem r7 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j7 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j7 d out S i j):j7 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l5 (d a i:Nat):=if i=a then b6 d a else i
theorem n5 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t6 a tail) i row):f7 d out (x5 d a keep tail) (l5 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j9.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l5,hit])).elim
   · have base:=same a (by simp [t6]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l5,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x6 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t6 a tail) (pal:r1 (j7 d out (x5 d a keep tail)) (y6 d out (x5 d a keep tail)) (x5 d a keep tail) k):r1 (j7 d out (t6 a tail)) (y6 d out (t6 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j6.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t6 a tail:=by
  rcases j6.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m2 (l5 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l5,hit,x5]
   · have it:i∈tail:=(j6.mp hi).resolve_right (fun h=>hit h.2)
     exact j9.mpr (by simp [l5,hit,it])
 · intro i hi j hj edge
   apply r7 (K:=K) (l5 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l5,ua,va] using ne
   · intro u hu p sp
     exact n5 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l5,f1 sp.1,f1 sq.1] using diff
     · simpa [l5,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n5 an (gone i hi) sp,n5 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l5,f1 sp.1,f1 sq.1] using diff
   · simpa [l5,hit] using diff
def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def s0 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem l0 {a b ka kb tail i}:i∈s0 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [s0,j6,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q5 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q5 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q5 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j0.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d4 c dr,d4 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h7,inside])
  · subst z
    apply same b (by simp [h3])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [h3])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jz c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d4 c dr,d4 c dq,←eb] using change
   have fact:=v6 c _ _ _ g
   exact ⟨by simpa [h7,d4 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d4 c dr,d4 c dq,←ea] using change
     have fact:=s1 c _ _ _ g
     exact ⟨by simpa [h7,d4 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem w0 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q5 d a b c ka kb tail)) (pal:r1 (j7 d out (q5 d a b c ka kb tail)) (y6 d out (q5 d a b c ka kb tail)) (q5 d a b c ka kb tail) k):r1 (j7 d out (h3 a b tail)) (y6 d out (h3 a b tail)) (s0 a b ka kb tail) k:=by
 let K:=s0 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (h3 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m2 (h7 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q5]
   · have ti:i∈tail:=by
      rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j0.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r7 (K:=K) (h7 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h7,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp;have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
theorem n6 (d out:Nat) (S:Finset Nat):∀ i,¬j7 d out S i i :=
 fun _ h=>h.1 rfl
theorem dn {d out b S} (h:l4 d out b S):∃ k,r1 (j7 d out S) (y6 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi;obtain ⟨r,q,_,_,same,different⟩:=mark;exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x6 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [t6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=w0 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h3,s0,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore b
      simpa [h3,s0,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) (j1 (n6 _ _ _) hcore b) a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z5
theorem l4.markedColor {d out b S} (run:l4 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j7 d out S i j->c i≠c j)/\(∀ i∈S,y6 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z5.dn run;exact ⟨m,c,fit,apart,pos,cost⟩
end g8.f6
namespace b7.c4
open c3 g8.f6
def j4 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y7 {m i:Nat} {pos:Bool} (high:(j4 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j4,Nat.testBit_and,Nat.testBit_xor]
def q2 (w m:Nat) :=
 p3 (j4 m true) w||p3 (j4 m false) w
theorem bd {ws:List Nat} {w:Nat} (hit:q2 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p3 (j4 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r4 pass;have a:=y7 hr;have b:=y7 hq;exact ⟨r,q,q6 a.1,q6 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q2 a.1 a.2&&r0 a rest&&g4 rest
theorem t5 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h4 ds vs)=true):(∀ i∈vs,q2 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k3 (i,f2 ds i) (j,f2 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h4,g4,Bool.and_eq_true] at hp;have hlt:=d7 hord;have hsub:=ih (f3 hord) hp.2;refine ⟨?_,?_⟩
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
     | inr mj=>exact v1 hp.1.2 _ (w8 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h4 (c7 ws) vs)
theorem t3 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j7 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v3 neB;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+1 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;obtain ⟨hboth,hcov⟩:=t5 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (bd (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p8 (Nat.ne_of_lt lt) (hcov i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property;have p:=used _ h;have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c v.val - 1=c w.val - 1 at eq;have hv:=List.mem_toFinset.mp v.property;have hw:=List.mem_toFinset.mp w.property;have pv:=used _ hv;have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have p0:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at p0;rw [List.toFinset_card_of_nodup nd] at fit;obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty;have positive:=small w (List.mem_toFinset.mpr (included _ hw));omega
theorem n2 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬b9 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor;exact t3 fit small apart pos total pass
def jx (w:Nat):Nat:=Nat.mul w5 (Nat.land w full)
def jy (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q9 (Nat.land w full)) w5) full
theorem kk (w:Nat):jx w=rows w:=rfl
theorem kn (w:Nat):jy w=cols w:=rfl
def s3 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
theorem bh (scope w:Nat):s3 scope w=p3 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl;have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl;simp only [s3,p3]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r5 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 s3 shared a.1||s3 shared b.1
theorem bk (a b:Nat×Nat):r5 a b=k3 a b:=by
 simp only [r5,k3,bh]; rfl
def p5 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
theorem x7 (m:Nat) (pos:Bool):p5 m pos=j4 m pos:=by
 cases pos <;> rfl
def v8 (w m:Nat):Bool :=
 s3 (p5 m true) w||s3 (p5 m false) w
theorem cy (w m:Nat):v8 w m=q2 w m:=by
 simp only [v8,q2,bh,x7]
def s2 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r5 a b&&s2 a bs
theorem z4 (a:Nat×Nat) (bs:List (Nat×Nat)):s2 a bs=r0 a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [s2,r0,bk,ih]
def s6:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>s2 a rest&&s6 rest
theorem fh (xs:List (Nat×Nat)):s6 xs=q4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s6,q4,z4,ih]
def k2:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v8 a.1 a.2&&s2 a rest&&k2 rest
theorem w3 (xs:List (Nat×Nat)):k2 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k2,g4,cy,z4,ih]
def v5 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66);let b:=Nat.lor a (Nat.shiftRight a 132);let c:=Nat.lor b (Nat.shiftRight b 264);let d:=Nat.lor c (Nat.shiftRight c 528);let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
theorem cx (x:Nat):v5 x=q1 66 6 x:=rfl
theorem cc (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
theorem p9 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
theorem t9 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p9,cc a b,p9]
def m9:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m9 ps
theorem m7 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d9 i ds=m9 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d9,m9,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g6 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem ch (ws:List Nat):g6 (c7 ws):=by
 induction ws with
 | nil=>intro p hp; cases hp
 | cons w ws ih =>
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e=>subst e; rfl
  | inr m=>exact ih p m
def bj (w:Nat):List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: ps=>match Nat.blt p.1 w with | true=>bj w ps | false=>p :: ps
theorem dk (w:Nat) {ps:List (Nat×Nat)} (h:g6 ps):g6 (bj w ps):=by
 induction ps with
 | nil=>exact h
 | cons p ps ih =>
  simp only [bj]
  split
  · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
  · exact h
def b8:List (Nat×Nat)->List Nat->Nat->Nat×List (Nat×Nat)
 | _,[],_=>(0,[])
 | pds,w :: ws,m =>
  match bj w pds with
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
theorem s9 {pds:List (Nat×Nat)} (hp:g6 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g6 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
 let d:=rows w^^^cols w
 match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2):=by
 have hsv:=dk w hp
 cases hsk:bj w pds with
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
theorem bz (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
theorem n0 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m9 r.2=m9 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d9 i r.2=d9 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m9,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s9 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m9 r.2=m9 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d9 i r.2=d9 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m9,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t9,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i;simp only [d9,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g9 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y9] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m7 hni_r,m7 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g9 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false];rw [t9,ih_ex i mi]
  | false =>
   simp only [c7,m9]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bz ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m9 r'.2=d|||m9 (c7 ws)
     rw [cc r'.1 d,p9,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g9 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d9 i r'.2=d|||d9 i (c7 ws)
     rw [cc r'.1 d,p9,ih_ex i mi]
def k8 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k8 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v5 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t7 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k8 c5 out ins).1=m9 ins/\(k8 c5 out ins).2=h4 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d9 q.1 rest=d9 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d9,hbf,Bool.false_eq_true,ite_false] at h1;rw [p9,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m9 rest=d9 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d9,beq_self_eq_true,ite_true] at h0;rw [← m7 hni_r,h0]
  simp only [k8,m9,h4,List.map_cons]
  change (d|||(k8 c5 (out|||d) rest).1=d|||m9 rest) /\
   ((w,v5 (c5^^^(c5&&&(out|||(k8 c5 (out|||d) rest).1)))&&&full) :: (k8 c5 (out|||d) rest).2=(w,f2 ds w) :: h4 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cx];exact ⟨rfl,rfl⟩
def l9 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s6 (k8 pt out ins).2
def m0 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&k2 (k8 pt out ins).2
theorem x9 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l9 c5 pds ws mask budget=l8 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=n0 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t7 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l9,l8,hnd,Bool.true_and,fh,hlen,hsens,hmap];rfl
theorem y5 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):m0 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=n0 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t7 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [m0,g2,hnd,Bool.and_true,w3]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l9 c5 pds s.words mask s.bin=true):¬b9 full b4 s :=
 t0 (x9 hp hnd mask s.bin▸pass)
theorem t4 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:m0 c5 pds s.words mask s.bin=true):¬b9 full b4 s :=
 n2 (y5 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gf {b u:Nat} (run:j2 full b4 b u h5.toFinset):8<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (p6 7 u).words 41 (p6 7 u).bin=true:=by
    change c4.g2 h5 41 7=true;decide +kernel
   exact c4.n2 cert ⟨b,u,by change b<=7; omega,by rfl,run⟩
 · have bound:=n1 (r:=32) (xs:=[48,53,61]) run (by decide +kernel)
   have two:d5 b4 32 [48,53,61]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kg {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\8<=b/\2<=u/\j2 full b4 b u h5.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q7 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jv fan rep;obtain ⟨binMin,notMin⟩:=gf run;exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.dg
open c3
open b0
def mask (mode:Bool) (w:Nat):=m4 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def l1 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w6 (pred:Bool) (x:Nat):=if pred then x else 0
def p0 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dt {s:State} (pos:b9 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos;obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw;omega
theorem gv (mode:Bool) (ws:List Nat) (a b:Nat):(rest (bank mode ws) a b).map Prod.fst=ws.filter (fun w=>w != a&&w != b):=by
 induction ws with
 | nil=>simp [rest,bank]
 | cons w ws ih =>
  by_cases hit:w != a&&w != b
  · simpa [bank,rest,hit] using congrArg (List.cons w) ih
  · simpa [bank,rest,hit] using ih
theorem jb {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=p0 (rest (bank mode ws) a b).length a b ka kb:=by
 let tail:=ws.filter (fun v=>v != a&&v != b)
 let S:=tail.toFinset
 have lengthEq:(rest (bank mode ws) a b).length=tail.length:=by
  simpa [tail] using congrArg List.length (gv mode ws a b)
 rw [lengthEq];have seteq:(c9 ws z a b ka kb).toFinset =
  insert z (b0.b3 (b0.b3 S (kb&&a != b) b) (ka&&(a != b||kb)) a):=by
  ext i
  by_cases ea:i=a <;> by_cases eb:i=b <;> cases ka <;> cases kb <;>
   by_cases eq:a=b <;> simp_all [List.mem_toFinset,w9,b0.b3,S,tail]
 rw [seteq]
 have na:a∉S:=by simp [S,tail]
 have nb:b∉S:=by simp [S,tail]
 have nz:z∉S:=by simp [S,tail,fresh]
 have nza:z≠a:=by rintro rfl;exact fresh ha
 have nzb:z≠b:=by rintro rfl;exact fresh hb
 have card:S.card=tail.length:=List.toFinset_card_of_nodup (nd.filter _)
 by_cases eq:a=b
 · subst b
   cases ka <;> cases kb <;> simp_all [b0.b3,p0,Finset.card_insert_of_notMem]
 · have neB:(a != b)=true:=bne_iff_ne.mpr eq
   simp only [p0,neB]
   cases ka <;> cases kb <;> simp_all [b0.b3,Finset.card_insert_of_notMem] <;> omega
theorem gy {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(l1 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [l1,Nat.testBit_or,high]
  · simp only [l1,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k5 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w6 ka amask|||w6 kb bmask
theorem hf {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k5 (l1 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k5,Nat.testBit_or,Bool.or_eq_true]
 rcases (w9.mp mem) with hz | ⟨hw,sa,sb⟩
 · exact Or.inl (Or.inl (Or.inr (hz▸high)))
 · by_cases ea:v=a
   · have k:=sa.resolve_left (not_not.mpr ea)
     exact Or.inl (Or.inr (by simpa [w6,k,←ea] using high))
   by_cases eb:v=b
   · have k:=sb.resolve_left (not_not.mpr eb)
     exact Or.inr (by simpa [w6,k,←eb] using high)
   have hm:(v,mask mode v)∈rest (bank mode ws) a b:=by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
   exact Or.inl (Or.inl (Or.inl (gy hm high)))
theorem jt {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.c2&&&maskAll) != c4.c2):c4.kf mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr;intro bad;apply bne_iff_ne.mp cut;apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 by_cases yes:c4.c2.testBit j=true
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
 · cases bx:c4.c2.testBit j <;> simp_all
def s5:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r6:List (Bool×Bool):=g0.map (fun k=>(k,k))
def r3 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1;let base:=l1 tail;let zm:=mask (inv==0) z;let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (p0 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.c2&&&k5 base zm a.2 b.2 k.1 k.2) != c4.c2 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem km {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:b9 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈r3 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr;refine ⟨(ka,kb),mem,?_⟩;simp only [r3]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dt pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [jb (d0 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y4 large;omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.hg (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jt (fun _ _ m h=>hf m h) cut) pos
  next=>rfl
def n7 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d8 full s.words z then r3 s.words s.bin u ds a a z r6 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d8 full s.words z then r3 s.words (s.bin-1) s.inv ds a b z s5 else []) else [])
theorem v0 {ws:List Nat} {z:Nat} (h:d8 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cn {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem kd {s t:State} (member:t∈c3.n7 full s) (pos:b9 full b4 t):t∈n7 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cn _ ha,?_⟩
   by_cases al:d8 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h;exact km (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (v0 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨(a,mask (s.inv==0) a),cn _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cn _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨op,hop,?_⟩
     by_cases al:d8 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact km (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (v0 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jn {s:State} (pos:b9 full b4 s):y2 b4 s=true\/∃ t∈n7 s,b9 full b4 t:=by
 rcases fb pos with done|⟨t,h,p⟩
 · exact Or.inl done
 · exact Or.inr ⟨t,kd h p,p⟩
def r9 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 match conj with | true=>Nat.land (Nat.land a b) d | false=>Nat.land (Nat.lor a b) d
theorem fp (d:Nat) (conj:Bool) (a b:Nat):r9 d conj a b=b5 d conj a b:=by
 cases conj <;> rfl
def q0 (d a:Nat):Nat:=Nat.xor d (Nat.land d a)
theorem dx (d a:Nat):q0 d a=b6 d a:=rfl
def x1 (mono:Bool) (pos neg:Nat):Nat :=
 match mono with | true=>Nat.xor pos (Nat.land pos neg) | false=>Nat.xor pos neg
theorem z8 (mono:Bool) (pos neg:Nat):x1 mono pos neg=m4 mono pos neg:=by
 cases mono <;> rfl
def jg (mode:Bool) (w:Nat):Nat:=x1 mode (c4.jx w) (c4.jy w)
theorem fm (mode:Bool) (w:Nat):jg mode w=mask mode w:=z8 mode _ _
def fw (mode:Bool):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,jg mode w) :: fw mode ws
theorem fv (mode:Bool) (ws:List Nat):fw mode ws=bank mode ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [fw,bank,fm,ih]
def k4 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k4 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k4 a b ps
   | false =>
    let (cnt,msk):=k4 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem br (a b:Nat) (ds:List (Nat×Nat)):k4 a b ds=((rest ds a b).length,l1 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl;have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl;simp only [rest] at ih;simp only [k4,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,l1,List.foldr_cons];rw [ih];rfl
def bt (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fk (pred:Bool) (x:Nat):bt pred x=w6 pred x:=by cases pred <;> rfl
def jm (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem hh (n a b:Nat) (ka kb:Bool):jm n a b ka kb=p0 n a b ka kb:=rfl
def v4 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (bt ka amask)) (bt kb bmask)
theorem cv (base zmask amask bmask:Nat) (ka kb:Bool):v4 base zmask amask bmask ka kb=k5 base zmask amask bmask ka kb:=by
 simp only [v4,k5,fk]; rfl
def v9:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x8:List (Bool×Bool):=[(false,false),(true,true)]
theorem cz:v9=s5:=rfl
theorem dv:x8=r6:=rfl
def k6 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jm tlen a.1 b.1 k.1 k.2) with
  | true=>k6 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v4 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k6 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gl ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k6 st ws bin inv tlen base zm a b z nd ks
theorem dy (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k6 c4.c2 ws bin inv (rest ds a.1 b.1).length (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=r3 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k6,r3,List.filterMap_cons,hh,cv,df] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (p0 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.c2&&&k5 (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.c2) =
    !Nat.beq (Nat.land c4.c2 (k5 (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.c2:=rfl
   cases h2:Nat.beq (Nat.land c4.c2 (k5 (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.c2 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true];exact ih
   | true =>
    simp only [h2,hne,Bool.not_true];exact congrArg _ ih
def y0 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k4 a.1 b.1 ds;let zm:=jg (Nat.beq inv 0) z
 k6 st ws bin inv tlen base zm a b z nd pairs
theorem dd (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):y0 c4.c2 ws bin inv ds a b z (b2 ws) pairs=r3 ws bin inv ds a b z pairs:=by
 simp only [y0,br,fm];exact dy ws bin inv ds a b z pairs
theorem j8 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k6 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht;simp only [k6] at ht
  split at ht
  · exact ih t ht
  · split at ht
    · exact ih t ht
    · cases List.mem_cons.mp ht with
      | inl e=>subst e; simpa [df] using bc hord hz
      | inr m=>exact ih t m
def n3 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=q0 full a.1
  let cur:=match l3 full ws z with | true=>y0 st ws bin u ds a a z nd x8 | false=>[]
  cur++n3 st ws bin u nd ds rest
theorem dh (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n3 c4.c2 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r3 ws bin u ds a a z r6 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l3 full ws (q0 full a.1) with
   | true=>y0 c4.c2 ws bin u ds a a (q0 full a.1) (b2 ws) x8
   | false=>[])++n3 c4.c2 ws bin u (b2 ws) ds rest =
   (if d8 full ws (b6 full a.1) then r3 ws bin u ds a a (b6 full a.1) r6 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r3 ws bin u ds a a z r6 else [])
  rw [dx,m6,dv,dd,ih]
  cases d8 full ws (b6 full a.1) <;> rfl
theorem s7 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n3 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n3,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l3 full ws (q0 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1;rw [m6] at hal;exact j8 hord (m8 hal) t h1
  | inr h2=>exact ih t h2
def n8 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n8 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r9 full false a.1 b.1
   let c0:=match l3 full ws z0 with | true=>y0 st ws b1 inv ds a b z0 nd v9 | false=>[]
   let z1:=r9 full true a.1 b.1
   let c1:=match l3 full ws z1 with | true=>y0 st ws b1 inv ds a b z1 nd v9 | false=>[]
   c0++c1++n8 st ws b1 inv nd ds a rest
theorem ft (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n8 c4.c2 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then r3 ws b1 inv ds a b z s5 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n8,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y4 hlt;dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fp,m6,cz,dd]
   cases d8 full ws (b5 full false a.1 b.1) <;> cases d8 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem w2 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n8 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n8] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l3 full ws (r9 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m6] at hal;exact j8 hord (m8 hal) t h0
   · cases hal:l3 full ws (r9 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m6] at hal;exact j8 hord (m8 hal) t h1
   · exact ih t h2
def q3 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n8 st ws b1 inv nd ds a ds++q3 st ws b1 inv nd ds rest
theorem fs (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q3 c4.c2 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then r3 ws b1 inv ds a b z s5 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q3,List.flatMap_cons,ft,ih]
theorem w1 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q3 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [q3,List.mem_append] at ht
  cases ht with
  | inl h1=>exact w2 hord t h1
  | inr h2=>exact ih t h2
def k7 (s:State):List State :=
 let st:=c4.c2;let nd:=b2 s.words
 (match s.inv with
  | 0=>[]
  | u+1 =>
   let ds:=fw (Nat.beq u 0) s.words
   n3 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=fw (Nat.beq s.inv 0) s.words
   q3 st s.words b1 s.inv nd ds ds)
theorem ff (s:State):k7 s=n7 s:=by
 simp only [k7,n7];congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fv];exact dh s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fv];exact fs s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hn {s:State} (pos:b9 full b4 s):y2 b4 s=true\/∃ t∈k7 s,b9 full b4 t:=by
 rw [ff];exact jn pos
theorem t2 {s:State} (hord:b2 s.words=true):∀ t∈k7 s,b2 t.words=true:=by
 intro t ht;simp only [k7,List.mem_append] at ht
 cases ht with
 | inl h1 =>
  cases hs:s.inv with
  | zero=>simp [hs] at h1
  | succ u=>simp only [hs] at h1; exact s7 hord t h1
 | inr h2 =>
  cases hs:s.bin with
  | zero=>simp [hs] at h2
  | succ b1=>simp only [hs] at h2; exact w1 hord t h2
end b7.dg
namespace g1
open c3 b7 g8.f6
def kl (acc:Nat):List Nat->Nat
 | []=>acc
 | w :: ws=>kl (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws:List Nat):Nat:=kl 0 ws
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
structure gb where
 lengths:List Nat
 symbols:T8
def y8:Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>Nat.land v 63 :: y8 k (Nat.shiftRight v 6)
def l6 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l9 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.m0 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y8 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x3 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j3 b4 (rs.headD 0) rs.tail)
theorem j5 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l6 c4.c5 pds s code=true):¬b9 full b4 s:=by
 unfold l6 at pass;dsimp only at pass
 split at pass
 · exact c4.t1 hv hnd pass
 · split at pass
   · exact c4.t4 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gm,hp2] at chain;rw [s8,hp2] at high;have lo:=kh high;have hi:=n1 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n4:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n4 as bs
 | _,_=>false
theorem dz {xs ys:List Nat} (h:n4 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n4] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n4] at h
  | cons b bs =>
   simp only [n4,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q8x (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n4 s.words t.words
theorem cw {o:Option State} {t:State} (h:q8x o t=true):o=some t:=by
 cases o with
 | none=>simp [q8x] at h
 | some s =>
  simp only [q8x,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dz h.2
  cases s; cases t; simp_all
def k0 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l6 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>k0 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l6 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>k0 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l6 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>k0 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q8x (next code) t with
      | true=>k0 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l6 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>k0 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cg {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬b9 full b4 t) (ok:k0 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬b9 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [k0] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j5 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j5 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j5 hv ht_ord hcut
          | inr tail=>exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact later _ _ (cw hfound)
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact j5 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fj {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬b9 full b4 t) (hnd:y2 b4 s=false) (ok:k0 c4.c5 pds syms next split ebits emask (dg.k7 s) code=some rest):¬b9 full b4 s:=by
 intro run
 rcases dg.hn run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cg hv (dg.t2 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jk (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jk dictionary k (Nat.shiftRight v 9)
def dc:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m3 w (dc ws acc)
def fr (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h5 (Nat.land (Nat.shiftRight code 3) 63)++jk dict 5 (Nat.shiftRight code 9)
 ⟨dc xs [],Nat.sub total u,u⟩
def g7 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬b9 full b4 t
theorem A {bank start a b} (x:g7 bank start a) (y:g7 bank (start+a) b):g7 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem gh (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬b9 full b4 _t:=by contradiction
end g1
namespace g1
open c3 b7
def jj (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def d3 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fr dict total (jj pages width i)) | false=>none
def x2 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y2 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match k0 pt (c4.c7 s.words) syms next split ebits emask (dg.k7 s) code with
     | none=>false
     | some rest=>x2 pt syms bank next split ebits emask (start+1) len rest
def k1 (book:gb) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x2 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fd {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:x2 c4.c5 syms bank next split ebits emask start len code=true):g7 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x2] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass;dsimp only at pass
   cases hnd:y2 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass;dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass;dsimp only at pass
     cases he:k0 c4.c5 (c4.c7 t.words) syms next split ebits emask (dg.k7 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fj (c4.ch t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d2 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:k1 book bank next split ebits start len code=true):g7 bank start len :=
 fd later pass
theorem d1 {dict total n width pages} (safe:g7 (d3 dict total n width pages) 0 n):∀ i t,d3 dict total n width pages i=some t->¬b9 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y4 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d3,h] at get
end g1
end jr
open jr jr.c3 jr.g1
namespace r2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:gb:=⟨[],(N (N (f8 0x13 0xd3 0x3b 0 0 0 0 0) (f8 0x4b 0x2a8b248 0x114490 0 0 0 0 0) (f8 0x8b 0xc3 0x25 0 0 0 0 0) (f8 0x10b 0x75 0x161 0 0 0 0 0) (f8 0x3dd7490 0x1a1 0x3c71d34 0 0 0 0 0) (f8 0x65 0x39 0x121 0 0 0 0 0) (f8 0xf 0x3fdf34c 0 0 0 0 0 0) (f8 0x3659454 0x45 0 0 0 0 0 0)) (N (f8 0xb 0x283 0x6d 0 0 0 0 0) (f8 0x181 0x3861d34 0x414184 0 0 0 0 0) (f8 0x17 0x12b 0x4d 0 0 0 0 0) (f8 0x203 0xa9 0x183 0 0 0 0 0) (f8 0xa7 0x1a3 0x3fd7080 0 0 0 0 0) (f8 0x163 0x4f 0x125 0 0 0 0 0) (f8 0x57 0x3fdf658 0 0 0 0 0 0) (f8 0x189 0x8f 0 0 0 0 0 0)) (N (f8 0x23 0x9b 0x95 0 0 0 0 0) (f8 0x328aaa0 0x328aa28 0x1d57080 0 0 0 0 0) (f8 0x2b 0x193 0x8d 0 0 0 0 0) (f8 0x153 0x207 0x330c114 0 0 0 0 0) (f8 0x103 0x1f3eaa0 0x3fdf30c 0 0 0 0 0) (f8 0xa3 0x1f3ef9c 0x253 0 0 0 0 0) (f8 0x107 0x37 0 0 0 0 0 0) (f8 0x51 0x141 0 0 0 0 0 0)) (N (f8 0x3dd7184 0x35 0x99 0 0 0 0 0) (f8 0x3fdf248 0x55 0x1f3efb4 0 0 0 0 0) (f8 0x47 0x3fdf288 0x91 0 0 0 0 0) (f8 0x3249060 0xe3 0x3490414 0 0 0 0 0) (f8 0xc1 0x1f 0x3fdf618 0 0 0 0 0) (f8 0x1d638a0 0x2aa3860 0x28b 0 0 0 0 0) (f8 0xab 0x85 0 0 0 0 0 0) (f8 0x3080020 0x145 0 0 0 0 0 0)) (N (f8 0x113 0x69 0x10f 0 0 0 0 0) (f8 0x123 0x67 0x31d7490 0 0 0 0 0) (f8 0x83 0x403 0xcd 0 0 0 0 0) (f8 0x33 0x2f 0x3965d14 0 0 0 0 0) (f8 0x38a2a28 0x149 0x59 0 0 0 0 0) (f8 0x243 0x2eb3c70 0x303 0 0 0 0 0) (f8 0x63 0xd1 0 0 0 0 0 0) (f8 0x31 0x185 0 0 0 0 0 0)) (N (f8 0x93 0xa5 0x119 0 0 0 0 0) (f8 0x223 0x147 0x34d7184 0 0 0 0 0) (f8 0x2fb7dd4 0x2d 0x105 0 0 0 0 0) (f8 0x53 0x6b 0x3965d34 0 0 0 0 0) (f8 0x97 0x191 0x71 0 0 0 0 0) (f8 0x3a69d14 0x3080008 0 0 0 0 0 0) (f8 0x61 0x117 0 0 0 0 0 0) (f8 0x20b 0x293 0 0 0 0 0 0)) (N (f8 0x7 0x369aa20 0x301 0 0 0 0 0) (f8 0x43 0x1d55048 0x3db6f9c 0 0 0 0 0) (f8 0x213 0xc5 0x10d 0 0 0 0 0) (f8 0x87 0xcb 0x3a69f1c 0 0 0 0 0) (f8 0x143 0x2a3 0x73 0 0 0 0 0) (f8 0x2f3df68 0x3249020 0 0 0 0 0 0) (f8 0xc9 0x18b 0 0 0 0 0 0) (f8 0x133 0x334d120 0 0 0 0 0 0)) (N (f8 0x27 0xa1 0x309 0 0 0 0 0) (f8 0x3184114 0x338ea20 0x3dd5d14 0 0 0 0 0) (f8 0xb3 0x29 0x115 0 0 0 0 0) (f8 0x1b 0xe5 0x3c71d14 0 0 0 0 0) (f8 0x127 0x3861d54 0xc7 0 0 0 0 0) (f8 0x1f3ef94 0x334d154 0 0 0 0 0 0) (f8 0x14b 0x311 0 0 0 0 0 0) (f8 0x5b 0x3659420 0 0 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xa0a0a0a0a0a0a0a0 0xccffccffcccccccc 0x55ff55ff55ff55ff 0xff00ff0fff0fff 0x5f7f5f7f5f7f5f7f 0 0 0) (f8 0xffccffccffccffcc 0x33333333ffffffff 0xeeeeeeee00000000 0x11ff11ff11ff11ff 0xa0f0a0f0a0f0a0f0 0 0 0) (f8 0xffffffffffff0000 0xcccc0000cccc0000 0xffccffccff00ff00 0xcccccccc00cc00cc 0xdfccdfccdfccdfcc 0 0 0) (f8 0xffffffffecececec 0xff00ff00ffccffcc 0xffffffffcccc0000 0xfc00fc00fc00fc00 0xffff0000ffa00000 0 0 0) (f8 0xffffcccc00000000 0xffff0000aaaa0000 0xff00ff00a00000 0xffaaffaaff00ff00 0 0 0 0) (f8 0x5f5f5f5f5f005f00 0xff00ff00ec00ec 0xe0e0e0e0e0e0e0e0 0xffff00ff00000000 0 0 0 0) (f8 0xcc00cc00cc00cc 0xccccccccffffffff 0xffffffff00a000a0 0xfffffffffff0fff0 0 0 0 0) (f8 0xf000f000f000f000 0xffffffffa000a000 0xee00ee00ee00ee 0xff00ffa0a0a0a0 0 0 0 0)) (N (f8 0xff00ff00ff00ff 0xffffffffaaaaaaaa 0x5f5f5f5fffffffff 0xff00ff33ff33ff 0x5fff5fff00000000 0 0 0) (f8 0xffff0000ffff 0x5f5fffff00000000 0xfcfcfcfc00000000 0x5050505050505050 0xa0ffa0ff00000000 0 0 0) (f8 0xcc00cc00cc00cc00 0xcccccccccc00cc00 0xffff0000ffff00ff 0xccdfccdf00000000 0xdfdfdfdfcccccccc 0 0 0) (f8 0xffffffffa0a00000 0xff00ffffff00ff00 0xffffffffececcccc 0xff00ff00cc00cc00 0xffff00a0ffff00a0 0 0 0) (f8 0xffffffffffa0ffa0 0xffff0000f0f00000 0x5f4c5f4c5f4c5f4c 0xffc0ffc0ffc0ffc0 0 0 0 0) (f8 0xa000a000a000a000 0xff00ff00ff0000 0xececccccececcccc 0xffffffff004c004c 0 0 0 0) (f8 0xf000f000f000f0 0xccffccff00000000 0xff000000ff 0xffffffffffffff00 0 0 0 0) (f8 0xffecffecffecffec 0xffff 0xfc00fc00fc00fc 0x13ff13ff13ff13ff 0 0 0 0)) (N (f8 0xffffffffff00ff00 0xfffffffff0f0f0f0 0x8080808080808080 0xff00ff55ff55ff 0x5fff5fff5f005f00 0 0 0) (f8 0xffffffffcccccccc 0x5fff5fff5fff5fff 0xff4cff4cff4cff4c 0x55ff55ff00000000 0xaaaa00aaaaaa00aa 0 0 0) (f8 0xffff0000ff000000 0xeeeeeeeeeeeeeeee 0xffff00ffffff0000 0xccdfccdfccdfccdf 0xec00ec00ec00ec00 0 0 0) (f8 0xffffccccffffcccc 0xff5f0000ff5f0000 0xfffffffff000f000 0xff00ff00ff5fff5f 0xffffffffffa0ff00 0 0 0) (f8 0xff000000ff0000 0xffff00ffffff00ff 0xa0a0ffffa0a0a0a0 0xfff0ff00fff0ff00 0 0 0 0) (f8 0xffffff0000000000 0xff33ff00ff33ff 0xf0a0f0a0f0a0f0a0 0xffffffff00ff0000 0 0 0 0) (f8 0xcccccccc80808080 0xf0a0f0a0a0a0a0a0 0xff00ff00ff 0xa0ffa0ff 0 0 0 0) (f8 0xffff000000000000 0xff000000ff00 0xff000000ff00ff 0x5f5f5f5f5f4c5f4c 0 0 0 0)) (N (f8 0xffffffffa0a0a0a0 0x5f5f5f5f 0xa0a0a0a0ffffffff 0xff00ffff00ff00 0xa080a080a080a080 0 0 0) (f8 0x3333333333333333 0x8888888888888888 0xff5fff00ff5fff00 0x5f5f5f5f4c4c4c4c 0xaaaaaaaaaaa0aaa0 0 0 0) (f8 0xff00ff 0xf0f00000f0f00000 0xffffccccffcccccc 0xecececec00000000 0xf0f000f0f0f000f0 0 0 0) (f8 0x5f5f5f5f00000000 0xff5fff5f00000000 0xfffffffff0f00000 0xff5fffffff00ff00 0 0 0 0) (f8 0xccffccffccffccff 0xffffaaaaffffaaaa 0xa0eca0eca0eca0ec 0xfff0fff000000000 0 0 0 0) (f8 0xcc80cc80cc80cc80 0x3333333300000000 0xf0f0a0a0f0f0a0a0 0xffffffff4c4c4c4c 0 0 0 0) (f8 0xff00ff00ffffffff 0xf5f5f5f5f5f5f5f5 0xffffffffff 0x5f005fffffffff 0 0 0 0) (f8 0xffff0000ffffffff 0xa000a0a0a0a0a0 0xff00cc00ff00cc 0x5f5f5f5f5f5f0000 0 0 0 0)) (N (f8 0x5f5f5f5f5f5f5f5f 0xcccccccc 0xa0ffa0ffa0a0a0a0 0xffffff00000000 0xa0a000a0a0a000a0 0 0 0) (f8 0xff00ff00000000 0xa0a0a0a000000000 0xffa0ff00ffa0ff00 0xa0a0a0a0a0ffa0ff 0xcc5fcc5fcc5fcc5f 0 0 0) (f8 0xf0f0f0f0f0f0f0f 0xf0f0f0f000000000 0xffffff00ff00ff00 0xee00ee00ee00ee00 0xf0f0f0f0f0a0f0a0 0 0 0) (f8 0xff00ff00a000a0 0xffa0ffa0a0a0a0a0 0xffffffffff000000 0xff80ff80ff80ff80 0 0 0 0) (f8 0xff000000ff000000 0xffffcccccccccccc 0xa8a8a8a8a8a8a8a8 0xfff0fff0ff00ff00 0 0 0 0) (f8 0xff5fff5fff5fff5f 0x4c4c4c4c4c4c4c4c 0xf0f0f0f0a0a0a0a0 0xffffffff80808080 0 0 0 0) (f8 0xffff00000000 0xffaaffaaaaaaaaaa 0xffff0000ff00 0x7f007f007f007f 0 0 0 0) (f8 0xff00ff00 0xaa00aaaaaaaaaa 0xff00ff00330033 0x5f5f5f5f5fff5fff 0 0 0 0)) (N (f8 0xffa0ffa0ffa0ffa0 0xffff00ffffff 0xb3b3b3b3b3b3b3b3 0x3ff03ff03ff03ff 0xa0a0a0a0a000a000 0 0 0) (f8 0x5f005f005f005f 0xaaaa0000aaaa0000 0xffa0ffa0ff00ff00 0xaaaaaaaaaa00aa00 0xccdfccdfcccccccc 0 0 0) (f8 0x5555555555555555 0xfafafafafafafafa 0xffffffffaa00aa00 0xf0f0f0f0f000f000 0xff5f0000ff000000 0 0 0) (f8 0xecececececececec 0xffaaffaaffaaffaa 0x33333333 0xff88ff88ff88ff88 0 0 0 0) (f8 0xff00ff00a000a000 0xfffff0f0fffff0f0 0xaaa0aaa0aaa0aaa0 0xffff0000ffaa0000 0 0 0 0) (f8 0xffffffff00ff00ff 0xa0ffa0ffa0ffa0ff 0xff00ff00aa00aa00 0xffffffff88888888 0 0 0 0) (f8 0xff00ff5fff5fff 0xfff0fff0f0f0f0f0 0x4c004c004c004c 0xa000a000ff00ff 0 0 0 0) (f8 0x5f005f005f005f00 0xf000f0f0f0f0f0 0xff00ff00aa00aa 0x5f5f5f5fff00ff00 0 0 0 0)) (N (f8 0xffffffff 0xffffffffffff 0xcc00cc00cccccccc 0xa0a0a0a0a0a0a0a 0xa0aaa0aaa0aaa0aa 0 0 0) (f8 0xff00ff0000000000 0xaaaaaaaa00000000 0xffccff00ffccff00 0xaaffaaff00000000 0xccecccecccecccec 0 0 0) (f8 0xffffff00ffffff00 0xfcfcfcfcfcfcfcfc 0xffffffffaaaa0000 0xf0fff0ff00000000 0xff5fff5fff4cff4c 0 0 0) (f8 0xa000a000a000a0 0xffccccccffcccccc 0x33003300330033 0xffaaff00ffaaff00 0 0 0 0) (f8 0xff5fff5fff00ff00 0xffffffff33333333 0xaaaaa0a0aaaaa0a0 0xffff0000ffcc0000 0 0 0 0) (f8 0xffffffffffccffcc 0xaaa0aaa0a0a0a0a0 0xff00ff00f000f000 0xffffffffc0c0c0c0 0 0 0 0) (f8 0xffffff00ffffff 0xffffffff00cc00cc 0x5f005f00ff00ff 0xb300b300b300b3 0 0 0 0) (f8 0x5f5f00005f5f0000 0xff00ff00ffffff 0xff00ff00cc00cc 0x5f5fffff5f00ff00 0 0 0 0)) (N (f8 0xcccccccc00000000 0x3300330033003300 0xccccccccffccffcc 0xfff0fff00000000 0xa0b3a0b3a0b3a0b3 0 0 0) (f8 0xffff0000a0a00000 0xc0c0c0c0c0c0c0c0 0xffccffcc00000000 0xaaffaaffaaffaaff 0xccffccffccecccec 0 0 0) (f8 0xff00ffffffffff 0xff00ff00ff000000 0xffffffffcc00cc00 0xf0fff0fff0fff0ff 0xffa0ffa000000000 0 0 0) (f8 0xa0a00000a0a00000 0xfff0fff0fff0fff0 0x5f005f00000000 0xffaaffaa00000000 0 0 0 0) (f8 0xff00cc00ff00cc00 0xec00ec00ec00ec 0xaaaaaaaaa0a0a0a0 0xffff0000fff00000 0 0 0 0) (f8 0xaa00aa00aa00aa 0xafafafafafafafaf 0xffffa0a0ffffa0a0 0xffffffffffaaffaa 0 0 0 0) (f8 0xaa00aa00aa00aa00 0xffffffff5f005f00 0x5f00ff005f00ff 0xff00ff00ec00cc 0 0 0 0) (f8 0x5f5fffff5f5fffff 0xfff0fff0fff0fff 0xff00ff00f000f0 0x5f5fffff5f4cffcc 0 0 0 0)))
def p8u4d0:=d3 E 12 1 9 (L 0x1fc)
def p8u4d1:=d3 E 11 10 14 (q [0x1ff,0x3d43fecefb55ec5,0xfb16eebdb67aedf3])
def p8u4d2:=d3 E 10 44 23 (N (q [0x83386c03fa9,0x8077530156a600bd,0x4c016a9815e50c2d,0xf3b01fe5603bcac0,0xab95805f2b00b656,0xaf4ac0cf10001fa]) (q [0x80ba6203fe8,0x4077d08157a080b2,0x6203ee84075d0815,0x3a000bf430af6ea0,0x7ed540edaa82ab55,0x176aa02cd0c19eb]) (q [0x53f,0x6300f50005e98c0e,0xfb081fa6103b4c00,0x7fd0c157b082aa6a,0x3de94073d0c05bb]) Z Z Z Z Z)
def p8u4d3:=d3 E 9 64 32 (N (q [0x83005c260080fe9,0x830058260080fa9,0x18302bca005829f2,0x18580ef218581572,0x185805b218582bd2,0xbd2b0540fd1,0x185819e2000007fa,0x3d2000005f9]) (q [0xc05ba000405d2,0x80ff9005429da,0x18540eda1854155a,0x1854059a003029ea,0x180419c3001419c2,0x18300eea08300fc2,0x8300ec21830156a,0x8301542183005aa]) (q [0x8080fd2000029fa,0x8080ed2001c28fa,0x1808153a08081552,0x10280f7910280e79,0x14059208080f92,0x829ba08080e92,0x101c28ba08081512,0x10280f3910280e39]) (q [0x429d3000c0bd3,0x18040ed300140fd2,0x140ed2000c0efa,0x40fd20028297a,0x1804155300141552,0x18280e7a08280f52,0x8280e5218040593,0x1405d218080eba]) Z Z Z Z)
def p8u4d4:=d3 E 8 33 38 (N (q [0x4040a03c,0x45010280e1181407,0xa0e401804059200,0x20203f440083029c,0x2006050670b00830,0xec2c020c0550b00,0x83005824180203f0,0x5060080f81000030,0x2f48000140fd1000,0x300f480000405d1]) (q [0x60503b,0x48018040ed20020a,0xa548018141552c0,0x20a0394801814059,0x2c020203a4802808,0xfd1000010a74800,0x81c28d2c02020544,0xb010280e394040a0,0x3d45010280e51002,0x20a6490101c2892]) (L 0x1429d2) Z Z Z Z Z)
def p8u4d5:=d3 E 7 2 47 (q [0x30080814,0x708a020501c2811])
def p9u3d0:=d3 E 12 1 9 (L 0x1fb)
def p9u3d1:=d3 E 11 22 14 (N (q [0x4fec3f30,0xf6c3d33fe8efa57e,0x957a17e85baafeab,0xda67e99eab7eadf2]) (q [0x8fedf,0xfb1fed1fb5feeffb]) Z Z Z Z Z Z)
def p9u3d2:=d3 E 10 140 25 (N (N (q [0x20c,0xf101067280833840,0xc2dfa0216e9003a7,0x68b00bf2442df21e,0x16f9030b7c8405be,0x42c2df22e16f9090,0xb7c8032be5d02dd2]) (q [0x7afd000c7,0xe8184ef60c29fa00,0x14fd0024fe8027bf,0x40165fa009ffd030,0xfcc0017e40c03db]) Z Z Z Z Z Z) (q [0x60c,0xfd08067a85833d40,0xd9fa0067fd09067,0xa80123f40419d218,0x2fc91067a87833d,0x40c19ea186cf5670,0x67a8b833d43091ea]) (q [0x202,0xc924016e8000bf20,0xc2bfa0215e900387,0xc8a80bf2442bda1e,0x15ed030af684057b,0x42c2bda2e15ed090,0xaf68031fb5c02bd2]) (q [0x63,0xfd09016e8080be40,0x405da0202e900127,0xe8101ff20815f922,0x2dd08016e8580b7,0x4081bba5c02dd630,0x16e8080b6404059a]) (q [0x160a,0xbd0a1ade8482af42,0x8f77a020ab901055,0x68082aa44405fa1e,0x2dd03017e8180b7,0x42005fa040dfd000,0x6fe800bbf45c05ba]) (q [0x207,0x790103b68081da41,0xc8afae2077d11055,0xe8182bf4006bfa2e,0xabd003dfe8082ba,0x4280ff914077c8f0,0x55e8182af420157a]) (q [0x1007,0x7d0b03be800f3f41,0xc7bfa003dfd001a7,0xe8081fe4040fda02,0x7e90022fe801c7f,0x45c0efa78077d090,0x3be838f5f4d00efa]) (q [0x5,0xed1100f4c7807a60,0xc03d31001e98b00f,0x4c2007a65c03d312,0x1e98600f4c0817a,0x4000bd222077d0f0,0x3be8181ff40c0efa]))
def p9u3d3:=d3 E 9 198 35 (N (N (q [0x30083384080,0x10670804186ce133,0x80419c2170083384,0xc0106708041848e,0x14300419c2030085,0xba400033a7680000,0x1e90085805d1003,0xa00bb206130b5c80,0x6caf9019d02dd2]) (q [0x1e007a40c0,0x103f48040e3de900,0x47bd2001a007a4,0x8400f48040a07e,0x8800140fd1000016,0x7f4000122f4800e2,0x1e9002200eea004,0x381dd42e0103b48f,0x20769048040ed2]) Z Z Z Z Z Z) (N (q [0xb0083384080,0x10674800026ce900,0x19c03d2090083384,0xc0106748000248e,0x90021803d2010283,0x3a20067017e40418,0x2e88184c196a030,0x833c40601067284,0x4020ce10780419c2]) (q [0x817a2061,0x3039e80006077d00,0x111ea000021fd4,0x60103bc8000a07f,0x8818040eda000281,0xfb2220103b483c02,0x769018040fd2030,0x81da4100103b482,0xc020769020040ed2]) Z Z Z Z Z Z) (N (q [0x180bf2000,0x8017e400040dfc80,0x1bf9000080be2,0x101764000202e,0x8818042bd200019c,0x3e402150174400e0,0x2f88184c2b5a000,0x1b1fb406700af480,0xc020ce90400419c2]) (q [0x2017a4000,0x10e748240205e900,0x180bd200008fba4,0x136f48002205e,0x90003c0bd2000181,0x7a4000802f480016,0x5e90001439d2000,0xb817a4000902f480,0xa3ee900014dbd2]) Z Z Z Z Z Z) (N (q [0x1053f2000,0xc7e40c040adc80,0x86bf9010102ba2,0x34016e4440202c,0x90400405920b0080,0xb240801016480404,0xdc9170040592630,0x80b24dc01016489,0x202c90004405f9]) (q [0x853b4000,0x302f6800027ae900,0x431d20309806a6,0x6010a748000214e,0x90000493d20000a7,0xba40001227480002,0xb2e9000053fd2000,0x201ba60001077480,0xc0205e9058040bd2]) Z Z Z Z Z Z) (N (q [0x837a4002,0xe00f485c0202c900,0x18c03d2090080b24,0xc010164800dc01e,0x90081405d1001200,0x7a41e0203ae40078,0x2fc800d005f9010,0x101fe2020203f640,0x40407e8800088bf9]) (q [0x6,0x46bd0004c297a000,0x1a4af400920a5e80,0x214f90000c0bf2]) Z Z Z Z Z Z) (q [0x60082aa4020,0xa3dd4800047afc81,0x84c053a002480bf2,0x3016e8000003f,0xd0180405b2030080,0xb342201017483c02,0x2c90180405d2030,0x80b241001017481,0x202e9008081bd2]) (q [0x10501fa2780,0xa039e40414076880,0x6015790001ad6f4,0x49055e400b40ab,0xd018041572030082,0xab41e01055480c02,0xaa90400415520b0,0x82aa40801055480,0x41435a9048041552]) (q [0x60081da4020,0x71eb48d002076942,0x40ed2002c81df4,0x20722b49c402076,0x90002829f9000016,0xbf42201055480c02,0xae9000046bd2170,0x82aa400013df480,0xc14077c800d40ef9]))
def p9u3d4:=d3 E 8 112 42 (N (q [0xc0101,0x64400201819d2000,0x20c0774400201419,0xd100020536744000,0x81491d10000005ef,0xe440083005d100ce,0x101744600830059,0x1010c01017443098,0x419420008060670,0x804300491c200000,0x300f4800000405d1]) (q [0x5901,0x6e40008088bd1000,0x2020a74400000431,0xd100005a016e4300,0x80815910002021af,0x440008083b920068,0x1016440008f8059,0x1002201017440018,0x405d10010010174,0x400200405d100020,0x206f440000041bd1]) (q [0x10e,0xf4800080889d1000,0x6010164800201805,0x9200080501744000,0x87005d100020506f,0x440009b405d10000,0x1077440120040bd,0x10000005dfe4f008,0x80e910078010174,0x46008080f9100680,0x10174404200405d1]) (q [0xb20103,0xb4800082829d1000,0x5a00f4800000147,0xd20c020a03b44000,0x8d40ed1f0020a039,0x4400086015510006,0x15ad48000924155,0x100b401055480002,0x8c15520008060554,0x8000808f5d10c260,0x10144800092405d1]) (q [0x8700,0xf0800000439d1000,0xc0503f4401a0040b,0xd100008402f44008,0x8140ed1001e0503b,0x440018140fd10010,0x503b440028f80fd,0x1000a071ef440000,0x1489d100005900f4,0x80388040bd101100,0x103b080438040ec2]) (q [0x8b00,0xf4800184c0b52000,0x514f4800009c0b,0xd200000551748000,0x1e00bd200008b02f,0x480018040bd10016,0x102f440000100bd,0x100120102f443098,0x40e5200080603b4,0x80008380fd100060,0x103b4800022003c2]) (q [0x60123,0x5480098042952000,0x69200d4804900429,0x520000cd00f48000,0x36c03d200010800f,0x4800001889d20000,0x40774800000453d,0x20002050a7440008,0x153dd100002700f4,0x800000545d200020,0x54ff440001e003d2]) Z)
def p9u3d5:=d3 E 7 20 39 (N (q [0x13807a20f,0x503b440180444c,0x88000101dd100000,0xaefa2000017b7441,0x640202c882d00405,0x910005180ba21b60,0x101644000021de88,0x201805910040603,0xba2000015ef46018,0x1802c8800005efd1]) (q [0x711,0x3a2000cd02f44000,0xaf3e880000453d1]) Z Z Z Z Z Z)
def p10u2d0:=d3 E 12 1 9 (L 0x1fa)
def p10u2d1:=d3 E 11 34 16 (N (q [0x73fac1fa25fa13fa,0x71fabdfaa1faaffa,0x3fa03f203da03d2,0xadfa99faa7fa05f9]) (q [0x1ffa07faabfa87fa,0x11fa17fa9ffa85fa,0x4bfa2ffaa9facdfa,0xa3fa37fa9dfac9fa]) (L 0x77fa23fa) Z Z Z Z Z)
def p10u2d2:=d3 E 10 221 26 (N (N (q [0x57017e40,0x405f901017c40405,0xd901017455805f90,0x2197e40065f9d801,0x7e53005f953017e4,0x863f924017e4086,0x1f900187e74005f9]) (q [0x537c80,0xc25fa0b097a80131,0xfa3b04fe84413fa0,0x487e8005ffa0304,0xfe82411ea1b04fa8,0x2425ea031c7e8012,0xdfa0040fe401c1fa]) Z Z Z Z Z Z) (N (q [0x54017e59,0x805f951017e46c05,0xf94e017e59005f90,0x211fe40047f96301,0x7e4e405f960017e4,0x4805f909017e4e00,0x5f95e017e54005f9]) (q [0x4cfe80,0x11ffa0010fe80c37,0xfa0b0dfa80051fa0,0x3277e8012ffa006f,0xfe80cc9fa0056768,0xc73fa004dfe8010,0x1f900727e80cc1fa]) Z Z Z Z Z Z) (N (q [0x5300f48e,0xc05f911017e43c05,0xf903017e55405f94,0x3017e42005f90b01,0x7e53c05f942017e4,0x81bf90006fe4b80,0x5f925017e45c05f9]) (q [0x3217e80,0xc4bfa004efe89411,0xfa0b12fe800bfea0,0x1bfe40057fa030b,0xfe85c4b7a032a7e8,0x139fa0071fe80cc,0xdfa0053fc80ca3fa]) Z Z Z Z Z Z) (N (q [0x900f480,0x455d20600f480507,0xd21e00f48040bd10,0x32b7e95803d20326,0x7e801ddfa006f7e8,0x499d20329fe8011,0x3fa006afe80153da]) (q [0x315e80,0x15ffa00547c80c87,0xfa03047ea4411fa0,0x48fe801b5fa0305,0xfe82c11ea0b043e8,0xc9ffa0070fe800c,0x37a00577e8015bda]) Z Z Z Z Z Z) (N (q [0x102f64e,0xc03d21100f483c03,0xd20300f482003d20,0xb00f48049bd20400,0xf489403d21700f49,0x4403d21b00f48044,0x1d2b000f484803d2]) (q [0x9debc,0x807fa036b7ebc407,0xfa03297e800a5fa2,0xf01fe80d9dfaf001,0xfe80c77fa1101fe8,0xc1ffa0307ee80c1,0xefa032afe801cbfa]) Z Z Z Z Z Z) (N (q [0x102fc44,0x403da0f00f680c03,0xda0800f682c03da4,0xf00f490803d20400,0xf685c03da4e00f49,0x9003d20900f68e00,0x3d25e00f481803da]) (q [0x12b,0xfa0032fa8008ff91,0x12c7e800b1fa7607,0xf6800edda7507fc8,0xebf20f0c7e4003,0x1f90309fe80c277a]) Z Z Z Z Z Z) (q [0xf00fc80,0xc03f25500f490c03,0xd20800fc82c03f20,0x400fc85c03f25400,0xf499803d23900f49,0x8003d20900fc8180,0x3f25000f495c03d2]) (q [0x32f7e80,0x157da03287e801df,0xfa00717e80caffa0,0x457e801b3fa0052,0xfc80c03fa0b00fe8,0x9fa0900fe8000,0xdfa0002fe44403f2]))
def p10u2d3:=d3 E 9 447 35 (N (N (q [0x530080ba2000,0x5cfe4200431f480,0x1dc05f901010c7a2,0x72017e400480df,0xc9200405d100068c,0x3f20202187440006,0x30fc8010861f1000,0x8c3a200cf017e40,0x21202ece800405d1]) (q [0x30780972006,0x2015e4015002f880,0x181f900002fff2,0x1608017a400c202b,0xc802b405d900002f,0xbf20093017e40006,0x2fca08081be9002,0x80bd2000f06be40,0x60dfc801041be9]) (q [0x302007a4080,0x800f481010016905,0x81003d20002137a4,0x62500f48013a01e,0x91282003d20b1280,0x7a4005f00f080002,0x37e8800ac03d2030,0xb807a4081700f485,0xc4a01a90194403d2]) (q [0x2d3f2000,0x315be80006a7f900,0xc42fa0005885d4,0x3146e800006bf,0xc8000d59da0001a0,0x3f20000647e40006,0xa6f9000248ff9000,0x9826f40009146a80,0x3fd0000d03f9]) Z Z Z Z) (N (q [0x1e0080ba2020,0x20ff4400021fe8b7,0x405d1560080ba2,0xd197e4040432e,0x88000c65f900218c,0xbb200011974401ae,0x2fc8041c05f1d80,0x80ba2024c017440,0x11202fc802a405d9]) (q [0x7a4065,0x300f48011201e900,0x35403d2004a80b72,0x65017a400226af,0xc80000d5f9003b00,0xbb20075017c40c26,0x2bc8004c0579002,0x900bf2000206fe40,0xdfc8183c05b9]) (q [0xb0400784160,0x800b480c024de900,0x23803d20000a0ba2,0x81000d48002001a,0x90209803d2001300,0x7a4440400f481066,0x1e9000cc03d2190,0x2007a4220400b481,0x1e01e90203c02d2]) (q [0x19d7e4000,0x30c7e40000c1fc80,0xcc57a0001abf74,0x3547c80000c2f,0xc8000187f9000198,0x6f40003576e80006,0xaded0000cbfea000,0x18dff200081bfe40,0x1637fc800018bf9]) Z Z Z Z) (N (q [0x2e0080ba24a0,0x1017445c0202e8a8,0x80405d11b0080ba2,0x22001746c00202e,0x88080847d1000088,0xfa2c601017444802,0x2e88480405d1011,0x500ba20c01017441,0x80202c880a0c05d1]) (q [0x1700817a2360,0x102f4400023fe889,0x40bd10900817a2,0xc0102f44040a3ee,0x8800b403d11e0081,0x7a2020536f440cac,0x1e90180499d2007,0x7007a400de00f480,0xc9fc8000d53da]) (q [0xf201807a4065,0x200f4800a401e917,0x80c03d20300c1ba4,0x440300f480c7601e,0x90880c03d2030780,0x7a4060f00e480c1e,0x1690182003d2910,0x4007a4009100f480,0x1b401e90182c03d2]) (q [0x1a53d4000,0x3237e40d2813b501,0x84c8d79000184ef4,0x3745e800070cf,0x90000dcf7a001784,0xef40003735e80007,0x15ed0000ccbea000,0x191ff200032c6e80,0x260fbd0000cedda]) Z Z Z Z) (N (q [0x837b29c0,0x101745900202e89c,0x405d15e0080ba2,0xc0101664ec0202e,0x88880405d10f0080,0xba20601017442002,0x2e88580405d1012,0x680ba20801017440,0x4040de8800041bd1]) (q [0xc807a43c0,0x800f08103c01e900,0x44c03d2001d007a4,0x3c1200f08183c01e,0x9088040bd10f0081,0x7a2060102f442002,0x5e8858040bd1040,0x817a2000402f440,0x40a1ce88000439d1]) (q [0xb00817b2000,0x402f6400021cec84,0x8040bd9004a807a4,0x6500f08000247e,0x88896003d2002c00,0x7a4005d07f480000,0x5de90780431d1000,0x863a2061300f480,0xc2601a90004c0352]) (q [0x59fe400227ffc80,0xfff900079bfa4,0x37f48001e73e,0x900000e7d2003b06,0x3b200750c7c4001e,0x7eec8003cfbf1000,0xc1fbb200003f7640,0x307df880000fbf1]) Z Z Z Z) (N (q [0x101037e2000,0x106fc5500202e8b3,0x405d1390080ba2,0xc00101744180202d,0x8a800405d1570080,0xba22201017640c02,0x2ec8400405d94f0,0x80ba28401017441,0x202ec808081bd9]) (q [0x3083a40c2,0xc00f48005801e91d,0x1803d20609007a4,0x120600f48000c2ae,0x9030041dd1000083,0xba2060141f4801da,0x1e90480507d2006,0xe807a41e1e00f480,0xc3c01e90035003d2]) (q [0x70807a4006,0x100d48015c01e901,0x90803d20327007a4,0x9700f4801be01e,0x90199003d2031c00,0x7a4009600f480002,0x81e88038003d2032,0xf007a40004037680,0x20eec818040bd9]) Z Z Z Z Z) (N (q [0x90900b52009,0x6017e400700dfc80,0x2ac05d9004500bf2,0xa5017c40000baf,0xc8001005f9000083,0x7f20006016e44402,0x2f88180405f1550,0x80ba28601017442,0x202f88200405f1]) (q [0x3008aba4160,0x11574800f201e909,0x455d209008aba4,0x125f44440c01e,0x90046003d2220300,0x7a4002200f480c0c,0x1e90302003d20b0,0x3007a4080600f480,0x806e90d81803d2]) (q [0x328007a400e,0xf00f4801c401e901,0x95c03d20045007a4,0xd900f480c0205f,0x8858040bf1000201,0x7e200010e7c42402,0x5f88000431d9030,0x9806b406ce00f4bc,0x601e90193c03d2]) Z Z Z Z Z) (N (q [0x688ff200e,0xb017e4000623fc80,0x2047f9000588ff2,0xe9017e4022802e,0xc8042c05f1004d80,0xbf2003906fe4014c,0x2f88184805b9004,0xc00bf20090017e42,0x41002f4800241bf9]) (q [0x309007a4161,0x200f08013001e902,0x4803d23b04807a4,0x220900f48012001e,0x9000bc03d2030480,0x7a4120800f082402,0x4de90202403d21b0,0x4807841201107482,0x40304e90484803c2]) (q [0x32a807a400e,0x500f4800c401a900,0x2bc03d20321807a4,0x65400f48013801e,0x90038c03d2033300,0x7a4063900f480136,0x1e90000501d1007,0x2007a4066000f480,0x806f9000041df1]) Z Z Z Z Z) (N (q [0x6880bd2002,0xe06fe4005c0d7c80,0x27405f90012837f2,0x5f017a4005602f,0xc8185c05b9004e00,0xbf200a7017c40132,0x2fc8023c05b9001,0x80bf200005e7e40,0x12e02fc802b005d9]) (q [0x4c807a4008,0xf00f48004201e901,0x86c03d20b0d80784,0x81b00f48005001e,0x90180441d20b0088,0x3a40004107480034,0x1e90006802d2004,0x6807a400aa00f080,0x240e881ac003d2]) (q [0x32ff2000,0x355f680000c6fc80,0xd4bf20002007a4,0x600f4800000ef,0xc8000c0bf9000581,0x7f200000e7e40012,0x5fc800040bd1000,0x863e2061300dc80,0xdac01e97880c03d2]) Z Z Z Z Z))
def p10u2d4:=d3 E 8 412 43 (N (N (q [0xae7a22,0x20218f04200404,0x31e8803b80405d10,0xc01010c722000231,0xff4402900202e88,0x3900405d1082400,0x80ba200480106f44,0x30900202c8801200,0x43fd10001068c3a2,0x6011874400000,0x202e8806780405d1]) (q [0x610080aa20,0x15f744000002,0x1dec804b80405d10,0x960080ba2007001,0x6f4400100c02cc8,0x4a8040591006500,0x80b8200220135744,0x26ae8800017,0x405d106130080aa2,0x26010154401480,0x202e880008081bd1]) (q [0x40d81ba40,0xc2800e48000044,0x20e9000581841d20,0xd01ba400001a,0x334800100c2ce90,0x20e80dd2000403,0x4ba400080903748,0x245801e100001e,0x40dd200220083ba2,0x8060774400180,0x2a0e880160041dd1]) (q [0x300817a20,0x160102f44002402,0x5e88001ba003520,0xb07a2000662,0xd48000c0280e88,0x591d1000002,0x3be200000163744,0x229f8800009,0xc03f1000373006a4,0x161f44000cc,0x201a9000180503d1]) Z Z Z Z) (N (q [0xb100809a20,0x2340101544001802,0x2c8808780405c10,0x30087fa2001601,0xff440000081fe88,0x90043fd1000900,0x87fa202140101744,0x1b8020de880031b,0x805910001068cba2,0x60119744035c0,0x202e8804480405d1]) (q [0x3780ba20,0x7301744000026,0xdbc80018ac04b90,0x4988ef2000000,0xefe400100202e88,0x310040551000000,0xb03a20000010efc4,0x2700202e8804d80,0x405d1003900837a2,0x806016c402280,0x202e8800000575d1]) (q [0xc0ba20,0x240125f44002402,0x4be88000005e9d11,0x6060400784000810,0x354800002006a90,0x20184d92000003,0x9b2400080619f48,0x640806e9000881,0xcd2000403023a4,0x80604348002c0,0x806e9001081803d2]) (q [0x37863a2000073,0xc7440000066fe90,0xce7d2000009,0x862f2000000627e4,0x67eec800000,0xcfbf100000201ba4,0x10774400000,0x29fc80000004ff9]) Z Z Z Z) (N (q [0xc0101037226,0xc0c0101644001840,0x2c8861600405917,0x4060080b2201da01,0x174403740202c88,0x6a00405d13c0800,0x80b82103c0101744,0x78020de8860f00,0x405910000009a3a2,0x8020ff4400041,0xa1fe8805880405d1]) (q [0x2e005a20,0x62d00f44002c5a,0x1e880000105bd10,0x2d806a2005a12,0xf4400245a01e88,0xc8040bd100040f,0x17a2003c010e744,0xe80205e8800201,0x4dbd100ec00817a2,0x1160102f4400000,0x601e9000000593d1]) (q [0x913007240,0x123300f08881012,0x169040482002c20,0x91400704005e01,0x1074800101220e90,0xd02403d2001a04,0x805a400120120744,0x240301e8840484,0x803c2007904807a4,0x24240115608000c0,0x24be8800580497d1]) Z Z Z Z Z) (N (q [0x790080ba20,0x22a06f44008802,0x2e8830300405910,0x40300ba2000c01,0x6f4400b00202e88,0x6090040591120600,0x80b22000c2a01644,0x88180202c8a20300,0x405910c080080b22,0x2c0c010164420180,0x202c880020180591]) (q [0x2f00817a22,0x4100102f04001012,0x5e8800480439d13,0x6090081782001201,0x1ff4400040aa2e88,0x9090040bc1002200,0x817a200080602f44,0x18021ce8800201,0x47dd100010e0fba2,0xf00102f4404440,0x205e8800017003d1]) (q [0xb0d005a40,0x2361a00b48026834,0x16900000111bd20,0xae3a20006aa,0xf08000c0240e88,0x580481d1000002,0x103a200000125744,0x24a68800804,0x8035200090091fa2,0x260900d4800240,0x282e880080240352]) Z Z Z Z Z) (N (q [0xaa0080b820,0x20d11f4403ac02,0x2e8800180447d10,0x80088fa2001601,0x11f4403a40202e88,0x41405d1061200,0x80b2201300101744,0x20480202e8804800,0x405d112080080b82,0x1012010174400240,0x20de889090040581]) (q [0x13807a20,0x40e74400ac02,0x5e8800205c0bd10,0x2100817a20c3601,0x2f44586c0205e08,0x206c0bd1002800,0x817a20006011ff44,0x2c023fe8800001,0x7fd1000046007a2,0x2c240102f0400102,0x405e891048040bd1]) (q [0x220ba20,0x65f00f08000c02,0x37e880040046fd10,0xb008dfa2000001,0x62f44000002b4e88,0x18ac02d2000415,0x805a400062100b48,0x2c420161000208,0x402d200031400724,0x82800f4800000,0x26be8800186802d2]) Z Z Z Z Z) (N (q [0x9d0080ba20,0x4a0106f44017c02,0x2e0801580405d10,0x6170080b22013201,0x1744023c0202c88,0x1080405d1081b00,0x80ba20000015e744,0x58044002e8800208,0x5d1001a0080ba2,0x34010134400044,0xde880468040591]) (q [0x1902017a20,0x220402b4400101e,0x5e8800203c0ad10,0x302017a2000808,0x2f4400101005688,0x58100bd1002700,0x817a202240102f44,0x805e8800880,0x438d1000f00871a2,0x6010e74400200,0x21c68801380439d1]) (q [0x2208006a40,0x442600e48006420,0x1a9000803c03520,0x400863a210200f,0x948000c2001a90,0x18980392001004,0x6a4004c0800f48,0x2040100129041302,0x2d232040400584,0x161000d4858101,0x16100000111dd2]) Z Z Z Z Z) (N (q [0x80800809a22,0xc08010174400109a,0x2e8804980405d10,0x30080ba3040202,0x6f0401040202e08,0x4280405d1000f00,0x835a200080106f44,0xc020de8802080,0x41bc1008500837a2,0x1a2010170400b80,0x20de880170041ad1]) (q [0xbeba20,0x8060f748007802,0xee88000005f9d10,0x61300816a2000601,0x14f4400040a29e88,0x453d1000102,0xb33a200000166744,0x58200205e0800000,0x439d1000408016a2,0x82602f4400880,0x805e880020cc0bd1]) (q [0x373806a40,0x5e1300d48000c02,0xfde88001c6403520,0x2209806a4000665,0xf08000c0247e88,0x19600392001307,0x806a40000032ef48,0xc0218e8800000,0x585d1000000adfa2,0x6014174400100,0x236e880000046dd1]) Z Z Z Z Z) (N (q [0x837a20,0xc1e0101644183c02,0x24880000057fd11,0x6080080b82011c01,0x164420400202a88,0x80040551083300,0x80ba200660101744,0xc8100202e8800200,0x43bd1000101077a2,0x10ef4488100,0x20268840400405d1]) (q [0x3a0083ba20,0x220107744000c02,0xee880040041dd10,0xb0083ba2000801,0x77440000080ee88,0x83941d1000000,0xa83a200360107744,0x48020ee8800480,0x41dd10001072dba2,0x1a6010774400000,0x2f5e8800f00431d1]) (q [0xb2fa20,0x407764000002,0x29ec800009c03d90,0xacfa2002201,0x3ff440000027fe88,0x17431d1000007,0x9f3a20000183e744,0x7ce88001a5,0x3c200030091ba2,0xd281300d08184c0,0x246a8800184c0352]) Z Z Z Z Z))
def p10u2d5:=d3 E 7 178 50 (N (N (q [0xc01,0x34644000000043bd,0x1000162010eb4400,0x20180591000008,0x120ff44000020243,0xfd1002424010fe04,0x43b80404d10010,0xc0218e440770300,0x40591000008310ff,0x4400003290059100,0x10e4010134400639,0x4059100100c240,0x1644000020903fd1]) (q [0x806,0x1464800003004d79,0x10000161a0334800,0x4d0680cd2000008,0x2c07744000020e81,0xdd1002c100107704,0x20401d510000,0x833077440000c81,0x1dd100002204073,0x44000020201dd100,0x8080734400005,0x8101dd100021c010,0x7704000002141dd1]) Z Z Z Z Z Z) (N (q [0x440806,0x124400403020059,0x100100c080124400,0xb020180591001882,0x101604000032140,0x59100840c0101644,0x40d8180591002c,0xc20016440000d01,0x8059100003406012,0x44004030b0059100,0x1074060164400403,0x780591000010013,0x470400002004d1d1]) (q [0x4,0x253440001780481d,0x1000008092074400,0x480494d1000000,0x181f44009090049,0x781000008061b644,0x186d910000,0x3210035480000801,0x8115200000c26046,0x4800408018105200,0x100c260424801902,0x1810c2000016100,0x354800b0201810c2]) Z Z Z Z Z Z) (N (q [0x88d,0x164400049804475,0x1202424010160400,0x4030480591001012,0x601644009160040,0x5810000f20601644,0x30a81b910000,0xc01356456060400,0x4058100000c010ee,0x4400408018051100,0x20060144400403,0xcc0591006408060,0x1644000020183b91]) (q [0x1,0x627440000000cf9d,0x1000000017f74400,0x80043151000000,0x17cf44000040046,0xdd1001010011b344,0x19080200242002c,0x2008009080000001,0x16fd10000080135f,0x440000001171d100,0x17ff4400001,0x80494d1000000dc0,0xf440006e00494d1]) Z Z Z Z Z Z) (N (q [0x20401001,0x11472040400404c,0x1001010010eb4400,0xb080040551581010,0x101304000022380,0x5910000200106d44,0x98041b51000c,0x5601012440041080,0x404d1000000200ef,0x440000000543d100,0x2c34010134409a0d,0x404d1000034015,0xb440000d0041ad1]) (q [0x40,0x7744000098043151]) Z Z Z Z Z Z) (q [0x65b,0xd4400000010b75,0x10000082d0974400,0x2d8480351000012,0x5c00b44000020245,0xbd10000125b00d44,0x91684803810000,0x8ec02b440000222,0xc0bd10000065d016,0x4400002004d3d100,0x6420010154400008,0x43b51000220010,0xef04010040040551]) (q [0x1,0x7df44011020240ad,0x10010120802b0400,0x90400438c1002450,0x102e04000178047,0xfd1000008091ff44,0x4a3003910010,0x121202f040000309,0xc03910000000114f,0x44000021e00ad100,0x4e5c00b4400000,0x9c03d10000065c0,0xb4400000010b8d1]) (q [0x10200f,0x29440000001053d,0x1001020080294400,0x4130200ad1006408,0x802b0400b020200,0xac100004f1600d44,0x104fd10000,0x82b02b440031080,0x40ad1002c420102b,0x4000020840ad100,0xc500102e4400002,0xa00bd10000068c0,0xe440000001119d1]) (q [0x4201,0x77440000206c1dd,0x1000008120774400,0x43403d1000008,0x907744000020396,0xdd10001d40107744,0x2901dd10001,0xa401077440000234,0xc1dd10000081e077,0x4400009804535100,0x11700f4400011,0x400b51000044260,0x2e440000c8400b51]))
def p10u2d6:=d3 E 6 37 50 (N (q [0x806,0x34e4401908018051,0x1000020060ec4401,0x3020051120400c,0x801047204030200,0x48100100c080ea44,0xb0801805115810,0xc080120400b0d01,0x8049102683406012,0x440000d019429100,0x8063464400404,0x8483f810010ee060,0x1244004031c80491]) (q [0x806,0x35e440000c8401d5,0x1001020080714401,0x9020201cc1002c08,0x807304000023a81,0xcd1000008d207344,0x19080200a410010,0x122d096040092d84,0x803010000200134d,0x4400404004d2c1c8,0x4010010110401004,0x43a51584010010,0x11040000d005f0d1]) (q [0x601d100,0xc081b64400403,0x206c91006420060,0x410800b080181042]) Z Z Z Z Z)
def p10u2d7:=d3 E 5 4 50 (q [0x6420080710401004,0x4d241c8400c080,0x1005610030200401])
namespace Cp8u4d5
def R:=k1 B p8u4d5 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d5 i n:=d2 gh ok
theorem a0:R 0 2 (p [0x412490,0x86225144030a4a75])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d5
namespace Cp8u4d4
def R:=k1 B p8u4d4 p8u4d5 2 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d4 i n:=d2 Cp8u4d5.safe ok
theorem a0:Q 0 [0x6a0,0x860504b90386c598,0xd409208281dc01c1,0x508c14b4c730770,0x514d34d34de48669,0x4cd17117d1407f56,0x66d3480e82880525,0x2281a84a00000c86,0x434c20e3230001a0,0x32048212c0c00000,0xa08280e30829220,0x3002808003500120,0xc1a610690630c86,0xa0900241060c71a3,0x169395a01a108000,0x61d30bb4638c321,0x1c80034c74c34d,0x68c3a30088420000,0x830bb0d35686460,0x3405d814c11760,0x6000000a508281a8,0x404920180146a390,0x882da45720960d01,0x2000a35480028d69,0x43946c41a1504442,0x40486ac36c02c32a,0xd181a390886da457,0x20960d012800a354,0xa0028d4016a3610d,0xa82221212430c1d,0xcac2d000a194801,0xc8c0502a50014658,0xa661a050864ec166]:=by decide +kernel
theorem a1:Q 16 [0x1a128000036c,0x2c320c7985a01a1,0x280000600b0c8d1b,0x630000010800e602,0xe34e34e9058c1d4a,0x39000058058918,0xd1c745a012042580,0x8080b807ce9d20b1,0x83a06a1280000321,0x912316c645a01a00,0x4000808cc03e2ed9,0x6460c8001a032048,0x212c0d4000002942,0xa038c20a4880d58,0x28080035011200c,0x16191a6ac600720,0x109017199956d8,0xc300800072008d38,0x7c69d3230e86401,0x9241445201ea08,0x6c807c84d3295988,0x6d30414c12959805,0xb820a69a449202e4,0x16486c349149f49f,0x61a9184326126cd4,0x98a13e93e924a849,0xa49b482c93692400,0x1a84246634e20d,0x56460c8139005295,0x203d2bb6599a3319]:=by decide +kernel
theorem a2:R 32 1 (p [0x10006a0224,0xdb00b0c841cc2d])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp8u4d4
namespace Cp8u4d3
def R:=k1 B p8u4d3 p8u4d4 33 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d3 i n:=d2 Cp8u4d4.safe ok
theorem a0:Q 0 [0xa0374a00430881,0x40a8000518ac5631,0x460500628a705828,0x5ebb05a623b4101c,0xd01760014c116,0x6060000000154202,0x1a005e000101248,0x6001c7535c66ebc,0xa388a28a28a2ea2e,0x2b334275dbeda683,0xb516ca0f04422310,0x68442291488141a0,0x90001068e7909c,0x20000402800011aa,0xa8228d8834080684,0x200000018c18c68c,0x5aad168c00000340,0x25001802c32356,0x34c3008801280000,0x1802c321b634c30,0x940022000002c02,0xc48c02c68e3a3002,0x80128000000c8644,0x8c32107191801425,0xf8d586d80,0x58645b2d185d4d07,0xcdd79471c4514514,0xd298a2f2682edb0d,0x82ed66db43781a11,0x286d81422b14681,0x41a0008401106809,0x400106a000442215,0x2592c170884602a1,0xd084000000c30d,0x18418b6658034210,0x20078c3074322,0xd586175340f37514,0xb78e228a28a694c5,0xc4537675d01d9d83,0x7680010c80900111,0x8020101280023004,0x2bd4cc340284061,0x1c00460064ec066]:=by decide +kernel
theorem a1:Q 16 [0xa,0x4a000008670c86,0x434c321071918002,0x819d200721102815,0x2800a3158ac61a05,0x8628a705828bebb,0x5a60a0e1b4000d0,0x19000904140c0000,0x2420201a00be0,0x10524406001000,0x1a004008003180,0x586518d6ac616806,0x801080000006300b,0xca31a6d8c2d0108,0x44000005805873,0xd68d02c3a2d00d00,0x21000000190c873d,0x5a990c8b40000068,0xae10800c1a610,0x60c6b0c321a88804,0x80ae04701f80dc91,0x3d01e2eb889e6ea4,0x3259b89a28a294c5,0x14514db7dbf0de8e,0xdb4d7adb40440084,0x8e30e985d8,0x31ac30c0d1c8d408,0xe915cc8183404001,0x88d52800a0b600c4,0x1b0870864be985e1,0x3a36fec8ea89a69a,0x8f28b8cd379219be,0xa28c0fd75f4d76bb,0x6ddbfdb601080044,0x7e1a63a61a63,0x46b461d1850fd1e5,0x464325a28e2a3145,0x145258a8acd1e9f4,0xda6d3d1e8dd75dc0,0x1a00420000003708,0x30bb0d316a418646]:=by decide +kernel
theorem a2:Q 32 [0x1a0,0x19e048212c0d4000,0x1410501c610524,0x4017e00b09f817d2,0x63800000d0022fc2,0x5001802c320c634c,0x30341a01221a3540,0x6a3525186a4416e0,0x9a871a049a49a842,0xde1a692e6aefdb1c,0x5f01c008800005b8,0x109017198639b61,0x8600040001100005,0x7c69c29e39f1a74c,0x8c3a190282bc0921,0x2c2300140b4a3167,0x8605820a3182959,0xd2b394c160a4f92f,0xb4d272304071059,0xa792424994c221b,0x4c00402094c20232,0x13f0410414ab4892,0x405c80c90d86c061,0xa48a48a4c30d48c1,0x6424d3497849b012,0x6284c24d9a931427,0xd27d249509349369,0x5926d248ba94dc6,0x6ea5b44dc4d14517,0x5145c5666b2c8ec7,0x76dacb36da0d1c82,0xd82da45720860d01,0x6235400188718,0xa4620d847a14863f,0xf213a2c8bf800000,0x6804780109198d38,0xcc41aac8c1947544,0xd34d479475375219,0x6f5f51448735d63b,0xaed76cb2bbccb204,0x46421c00024a91bd,0x96695db2ccd198ce,0x25b4792192c868a2,0x28a28a28be315121,0xa23f8eed3698ec76,0xd37476c8041a0102,0x8040b2186c840a00,0x218a3f8820808040,0x920808c608202118,0x29698860b0104515,0xd68b1dc534d34dc4,0x504134d341841341,0x3418418451bc184d]:=by decide +kernel
theorem a3:Q 48 [0x4001a8089001,0x6e0ef047815e20e0,0xf41110901208383,0xfc1ce0d7427803c0,0x3425000002dc1be0,0xcf023c3fc01e0d1c,0x8441fe915c825834,0x4a0028d52800a35,0x728d8434292c16,0x63b24bb7e07b5d4d,0x34d351e51719a6f3,0xcfa8a28c0cd7582e,0xc765d6dfb6f02f68,0x880128000023dc6,0xb0c8318d30c0d1,0xc8441ee915c83410,0xc04a0028d52800a3,0x508728d82a34960b,0x17d9da060b800000,0x1de0042000580b8d,0x380b8d3a41630752,0x800e4000ef06f82b,0xc07f0e70078a73a3,0xc92c864be51c5662,0x8a292c514515660b,0x5c8c7763d182dd0,0xdda0004810501000,0x1bf0170a780b9d3a,0x41630740a0df0282,0x5cf640e2cc1a0532,0x828e608212c2329,0xa5661184b84b27c7,0xf59f4c160b25e175,0xf4d34d4497e8a68b,0x88a6fa88ab3f4971,0xdcd7d30582dd7816,0xe81a84a000004783,0x3c15e03786b803c0,0x2835d2007211028,0x152800a3158ac62c,0xc0a00c514e0b0531,0xec706460db080e01,0xa0001000200cf023,0x30a78cc5daac8c19]:=by decide +kernel
theorem safe:∀ i t,p8u4d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d3
namespace Cp8u4d2
def R:=k1 B p8u4d2 p8u4d3 64 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d2 i n:=d2 Cp8u4d3.safe ok
theorem a0:Q 0 [0x5d7117e6ea,0x43259b89a28a29a5,0x314517914e27c362,0x3c3f86f358b77d80,0xf088440a05781422,0xb146c598f4001000,0x220d01280023948a,0x229c001108801108,0xc25c258bd30ee19c,0x531edb1a68a6e268,0xa68a8e28e269a6a2,0x4bc5d6eb13e28a28,0xa28a28a2acca66be,0x9aed766331edb6c0,0x897145c515992c54,0x41071461041071b1,0xd8c478208208208a,0xe30c3d3e9b4da7a,0x3d1e8f46ebaee000,0x2043809400960500,0x8040400008040201,0x42346c840281043f,0x80002110022a180c,0x43baee569cb6a0d,0x61300e69ba8a69a,0x69a88a083e820820,0x822345a2c3782082,0x820ea0fb09a19d7,0x71b69a0ed41a0e76,0xca0f1a68217d137d,0x341c410510410410,0x513610410414410d,0xa21b0513198c67a3,0xb6db6db6d19e00d0,0x840000000ae02780,0x8e01f806e80f802e,0x110883404f028456,0x291028d400128002,0xd01280020d42221,0x100844008af60281,0x1416f3d91413edb0,0xa68a69a69a68a88a,0x8e269a6a289a29ae,0xb15d628a28a2e289,0xa6b05baf64d6dbdb,0x6d8108e08b8a228a,0x28a0838c30820830,0x830d8c1b18208a08,0x2083082c17231d82,0xc17a3d182dd19e00,0x201f80900110280,0x4020250004020100,0xaf5430d00a101008,0x4220045430180bc,0xf75f2c8e5b426839,0x403826822fa69a2a,0x228209a69a08209a,0x9a6b04d60826820,0x88d135964763b659,0x9da0d96647813410,0x6e89b08a08a08289,0xb082082888e10410,0x6104104184361b05,0xe09db63305dacdb6,0xdb68cf1a68207d13,0x613497c820a20c20,0x820fa6c20820c21b,0x44360a20a3b0cf46,0x83418ceddb634d04,0xba26fa6822820a2,0x820820a26c20820,0x820826b0d80f0414,0x7675d00ec8ceddb6]:=by decide +kernel
theorem a1:Q 16 [0xa0cba400e422050,0x2a5001462b158c34,0xa10c514e0b052fe,0x5bc12ae087f84c78,0x1a018700090414,0x340000000484040,0x3402fe0001052440,0x177001853e3c781d,0xe979e0d068001221,0xa0d401a0d188d494,0x61a91088049ba96f,0x10d02a104147a812,0x6926a10b3c14d28e,0x6ba73577ebaf1de0,0x1c020af800490502,0xc00100804034a311,0x828040a4104ab880,0x806082020470530d,0x30ca6030129e51e5,0x58f2b4d872394038,0xba94dc66ea5b44dc,0x4d14514dc45c7159,0x93724efb22e8b0de,0x6b27e3dc07834220,0xd068c42291468141,0xa000800110680b94,0x49b8004201400088,0xf420883612f408a4,0x3d16710ce8b23bf1,0xa6a28a269a68a8a2,0x6a29fd3f92734d35,0x1351345d45c75445,0x448f9a8b20ecb2bb,0x5db2caef32cc22e2,0x8a288a28a8820a2f,0xbb99170410410510,0x4104104144144544,0x879071d8eda6d31d,0x8eda6e8ed9000207,0xf809001102804020,0x250004020100af54,0x30d00a101847b800,0x844008a8603011de,0xbb95a72da1341cb2,0x30050940000001ce,0x6f81ae06780bf01,0xb802e0d088140df0,0x2845628d02834001,0x80220d01280020d,0x4000884622910884,0x602a11416f1d9c4c,0x78827171a68a8e26,0x9a68a88bafa69a6a,0x28e228a28a29aebc,0x5d628a8e26b05ba7,0x64c6636db6cc78c7,0x68235c5471445258,0xa882088d1841041c,0x4114104186c78d8c,0x1c4184160b58e3bd,0x1e8c160b05ba33b4,0x819e02400440a,0x100808400100804,0x2bd46c340280001,0x2380a0442a180c0,0x5e3ba79563cb6db6,0xca01cd375d4d34d3,0x7914107d04d04104,0xd04d04104d35fa6b,0x7d4616591d8eedb,0x5965966db4034210,0x242fc0c702bc0,0x97021c05f807d017]:=by decide +kernel
theorem a2:R 32 12 (p [0x1a0047f,0xc2500059c1c704bc,0xe7031e057005d04,0x44242481ff07bc1b,0xf065d0bf07dc5d4d,0x3ee6ebca38e228a2,0x8a694c517934f39d,0xf0d9b731e4fdf62d,0xc3603c0440094000,0x11ef059c1af061c,0xdf02be04f005c1a,0x390883de915c8341,0xc04a0028d52800a,0x3508728d82a34966,0x9cbf937258a7819e,0x7d7534d34d47945c,0x66ebcf26a28a28a2,0xeb33e5bc93bac4ff,0xcef9cf01e110883,0x41d7028456291028,0x34001280020d0128,0x20d422289cf001,0x880115ec0502282,0xc77b2298f6d804a0,0x1100046fc1c706b,0xc15f035c097811c0,0x1714dfa3c92c864b,0xe51c56628a292d11,0x45156669ccf95722,0xf6311e8fcdb86c07,0x8041af0081402059,0xc364205000a6410,0x1088148a29a71041,0x4030410518c55584,0x43058294f21f082e,0x1e982c162e345075,0xf4d34d445041f4d6,0x8b33e09a0a20c209,0xa0c209bea20c3094,0x720e0b05a6fa60b0,0x59af02dd00500250,0x465c12f061c1,0x5f033c08780fc017])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp8u4d2
namespace Cp8u4d1
def R:=k1 B p8u4d1 p8u4d2 44 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d1 i n:=d2 Cp8u4d2.safe ok
theorem a0:R 0 10 (p [0xd084000081,0x57057c147049c107,0x2dd087011c5d4d2,0xae6ea296f1c45145,0x14d298b88a693f26,0xe1b23e3fc6fbec3f,0x86ca7844220d051c,0xa1158a440a0d000,0x4a00083404a00083,0x5088a24fc0042200,0x457b01408a45c7b8,0xd714578a1dd660fc,0x534534d34d345445,0x47134d35144d14d7,0x5f0c9b8a28a28a2e,0x389a6b21e3bc679a,0xc53a2c379ac1b92f,0xe0927045c51145,0x145041c618410418,0x4186c66dc8f82082,0x2820820c245c878e,0x718ff313ff30ce73,0xc178cc038001041c,0x480088140201012,0x800201008057aa18,0x6805080c23fc0042,0x200454301808f71d,0xf28e7944b84c2fca,0x9c134117d34d151,0x14104d34d04104d0,0x4d459ac6f8208268,0x2088e1346b8cf8d8,0xc74d88fe58574d81,0xf17e01c134116e89,0xb08a08a08289b082,0x82888e104106104,0x10410dc21b15e29c,0x6627c4b88f1984f5,0x58171980734d0443,0xa26fa292f9041441,0x841041f4d841041f,0x4d66b0fe08288288,0x770de330ce17c2b8,0xcc27aac07aac039a,0x68211d137d341c41,0x510410410513610,0x410410410da21b05,0x107e0dc660bc1381,0xf198175580f19807])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R:=k1 B p8u4d0 p8u4d1 10 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d0 i n:=d2 Cp8u4d1.safe ok
theorem a0:R 0 1 (p [0x34,0xd044f44df4d04504,0x144104104144d841,0x4104104d61b11c1,0x510fc371985e138,0x3e3305d56078cc07])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d0
theorem close8u4:¬b9 full b4 (b7.p6 8 4):=Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R:=k1 B p9u3d5 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d5 i n:=d2 gh ok
theorem a0:Q 0 [0x16a9224244084,0x8510002500400001,0x21000000008a48a4,0x884900c209008000,0x6402240010400032,0x22400960124bd5,0x68250000001280,0x400406a2001d4a0,0x448000400017a200,0x90000300104040e,0x8092292292480690,0x16da0301a4324024,0x484094300e00c069,0xc90097a03081286]:=by decide +kernel
theorem a1:R 16 4 (p [0x12020000000110,0x1200011200040000,0x2240082010448252])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (s a1))
end Cp9u3d5
namespace Cp9u3d4
def R:=k1 B p9u3d4 p9u3d5 20 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d4 i n:=d2 Cp9u3d5.safe ok
theorem a0:Q 0 [0x1432a9e,0xe009e0028161ce0a,0x205476ab305662aa,0xab058280c00c0603,0xd9d07c0f54f60faa,0x3091cd587309555,0x52555612950ae4ab,0xb15ca855d0ae92d4,0xaa8ad08b7041c856,0xc562ab3124105820,0x1106216248098a09,0x4aa548aaaae8a849,0x5e42b94900b1521c,0xecd8f6a1632a154,0x735212aaaae55257,0x10ae4aab00b15160,0xd151520100124484,0x902e108805550004,0x312a9cf128303f66,0x4c763b004054994a,0x24017032491cd649,0x2097a8901a253b30,0xa9ec0f54060239a,0xb0e6a8d5502ab055,0x414d54955558aaaa,0xaaaa492592482891,0x4d258a4532550024,0x4a75001f2cae8804,0xa0c3069841936ac4,0x93ea251249f49449,0x2034b2c9d483483d,0x92000c1d083195b5,0x3a82221212430c1d,0xcac2d000a194801,0xc8c0502a50014658,0xa661a050864ec166]:=by decide +kernel
theorem a1:Q 16 [0x9000201,0x2154082427a4a000,0x2a12000080031095,0x5404f0860d5c15,0x300280680060000,0x1130158038c20a,0x41000111520051c9,0xa025001464a01850,0x8646c14575ac0000,0x25000108e80c4,0xe40400039019000,0xa440008000040,0xe4520074001400,0x5004708290401f80,0xe80280004400821a,0xa5233077106ab202,0xf01b8005452000da,0x8140ed28004e329c,0xec330d1a8cc84149,0x22a7b562a2c6558a,0x9cd58a9b05562aaa,0xa2aacaaac145545c,0x5554d34014065080,0x898180000400094,0x890001425001c80,0x2843001250224049,0x25564925124ca588,0x4292aa4312021894,0xeab801400280ca40,0x5e86000a1510218,0x12cc40278e805,0xb001a00d40000015,0x8032104227208004,0x432900025001464a,0x19908646f2e8166]:=by decide +kernel
theorem a2:Q 32 [0x110,0x2080835002ec34c,0x321073563450d84c,0x2609844a410489a6,0x50837c6591037c7b,0xa421c504d20a06a,0x128000032190d308,0x38c8c92292292480,0x690006f08b869864,0xf41ac00a0014065,0x2000d5a0880050a8,0x10c400012cc4199,0xb0067000d404001,0xa800000130414064,0x2080900e40164400,0x8208208044808ac2,0x1c02c84383990500,0x410000080d412a8,0x82a0ca410c3d2570,0x1801400153dc033c,0xe46021ce0a20a32a,0xac14d005162aae55,0xd985a41ec985a744,0x5493992aaaaaaaaa,0xaaaac14916ab0524,0x1a492a94d2b87920,0x190010be1280,0x341a021000350ca,0x35226a3e31a112da,0x492010e1b900,0x200500769082,0x8005f0300c8800c9,0x408902410d119259,0xf24445e980480082,0x4640d55564905920,0x22021800000851,0x19281120240868,0x2032402090028,0x5a930044a02bc5a4]:=by decide +kernel
theorem a3:Q 48 [0x9246a8480912,0x100585d85d8c4b6d,0x6000000000a4080b,0x1d0000021040300,0x2849208424281761,0xd02f811d3a196025,0x8d0002188484a,0x72db75d0fc76eba4,0x365806800b009021,0x2c0c100052200000,0x4002cc014f8c0c0,0xb8882c014c982ee0,0x82608c1352a325b6,0xe908c34d06805814,0x12e925faeb00b981,0x6053261041041353,0x4846684b00514091,0x670968c005320a6c,0x1041423052b34746,0x1194c160a9400000,0xb00b0d30ec058c00,0x4325ca7c71dc600,0x2f6a9ce0a0582025,0xc05c0e055d08c560,0xb016004a00390800,0xb0d30d30ec05874,0x480012807202007,0x30160b698edd7416,0xb75d09149148240,0x30002c02c02c34dd,0x7560008000000000,0xa002811308290403,0x2a5000020c8643,0x4c20e3230002a104,0x41003764aa20a0,0xa04132895c00a06]:=by decide +kernel
theorem a4:Q 64 [0x2500080004242136,0x14162cef616d0390,0x8848a0681404a002,0x8c940301fc523234,0x614003501b6012db,0x886000490800a86a,0x4aaa0600000000,0x545020a06a26,0x508211200d1e82,0x51905f50c6812414,0x6b0124c146b01268,0x3509886351ca4473,0x1460d02a20250014,0x729400001421a002,0x20d4a0012806a0d4,0x8a341a3d351f06f2,0x53540721280014,0x31480082053448,0x9248d46928248cf,0x48ad492421ea08af,0x41a4eabd455f5492,0x12dba6024d107782,0x20095564905839,0xd401100db0000,0x50821838a400863,0x514fb21a0d089a04,0x908620a3521b2e9c,0xdc05b82865d229b6,0x9351249284249889,0x20064c8b205a05d0,0x9eb2b6aaaab098a4,0x94ca62a15555d158,0x2920dd3120d24954,0xd4ae2404a0012800,0x88248d059acec6b6,0xf60128004a000121,0x24682cd5dec6b6f6]:=by decide +kernel
theorem a5:Q 80 [0x26120,0x249889209266a03,0x5902d00e99595b61,0x202506ac36c02c32,0xad18208001204c6d,0xc05c655b610f0970,0xb549121220424080,0x36c02c6ac32ad03f,0x80c50c06000c0252,0x24f6db3982d5655b,0x55cada0250901040,0x8f03b805866db460,0x4c24004931124060,0x99aa4db40b56a655,0xaae0050a9ec41506,0x58843a1800820820,0x8204a4003dc8289a,0xa579034560404104,0x87bc245016c5b46a,0xad4cb868d40b6805,0xb58a8b300502a000,0x2d893301c7103daa,0x4ccd600e6a9273ca,0xc14954a795c48155,0x555572a492894a00,0x100300586468db19,0x271846a4e3401282,0x18c0161b6117d96,0x92425b6488db1492,0xc4d008220a009556,0x490590680500d094,0x300586468db1,0x9248924248121124,0x8409d8574567616d]:=by decide +kernel
theorem a6:Q 96 [0x940,0x720000b00b0d30d,0x380b1804121aa089,0x600b0c8d356324,0x8c242490c307432b,0x658080011200c01,0x6191a6ac60120004,0x9133405c676843c2,0x5d209209444004a1,0x802c05e0375832c0,0x6290180030006113,0xb3aeaacedb2b6a09,0x124a092090c01609,0xf037ecb248a48849,0xc209027c36c02c,0x320fa0d608201044,0x82528db80b8caa83,0x96cd220009041042,0x1c1008900aab00b2,0x12f06905a4950484,0xca552a0555574912,0x9556015546aa340,0x285aa48909102121,0x441760160570ca41,0x8b40628603000603,0x49289249d8e60b5,0x59d95b765542c3b2,0x1673551cd40a92aa,0xaaab094825558055,0x55b550ec54501284,0x8491230c1d0cec2d]:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp9u3d4
namespace Cp9u3d3
def R:=k1 B p9u3d3 p9u3d4 112 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d3 i n:=d2 Cp9u3d4.safe ok
theorem a0:Q 0 [0x2,0x4e2bad6a49aa138,0xc1e8969247104849,0x1282249082db675d,0x41a0d076ec3515d6,0x3524a64c2784304b,0x35853260a6c02c1,0x35084240fc2c29b6,0xceba83419a83d800,0x2404b340a4410505,0xb55580b705113839,0x82aa6eceba8341a0,0xeddb602845620970,0xd04b01200504b350,0x8004600c427016db,0x3aea0d0683b7605b,0x1a8090004340a050,0x2a34d800249002d8,0x174174141a0edd89,0x249d4984e4924920,0x7d50192292292492,0x53251cd515514929,0x9aaaa95d9d744683,0x11a0d0683d800242,0xe084f05109c05441,0x502aaa8145800bc,0x15529ecebb0a0d07,0x6ec0ba9248d44b10,0x729246a155410ab1,0x42aaa802e95145d9,0xd750683d9076ec00,0xa128001504400820,0x824061802c3234b5,0x600d0840000800f1,0x860e8643ab0c2ea6,0x80f37514b78e228a,0x28a694c5c4537675,0xd00ecec1bb400086,0x4092020584b18020,0x102910100c046008,0x6966430134d6010,0x598202019808e020,0xd30d3a60740410d8,0x10c80900111802,0x10128002300402b,0xd4cc34028406100e,0x1180193b0199080,0x10030c0161916a,0xc300684200001860,0xe8645ab0c01a1080,0x61802c322d586]:=by decide +kernel
theorem a1:Q 16 [0x28d562b060d,0x5b05b21809000b6,0x542001c70f63060,0x2db675d41a0d076e,0xd22cd2aa2e422dc1,0xc85ac562ab311582,0xb04024cc3bc2c48,0x26db3ae8479dd219,0xd249228b62249528,0xab54a26aaa314e5,0xc2e56a5b02aa43d9,0xd76078ef60bf6ec0,0x51a9388d66a6c146,0xa04266a054058204,0x609a93006a6db3ae,0x83f67659da92d560,0xd213311348542a4a,0xa08a6a9ab1188aaa,0xa315885b02e82e82,0x8341dbb24a9ec3ba,0xa0348939aa0e6aae,0x5558aa31550aaaaa,0xaaaaa4aa15d9d745,0x61bc560dc57ab492,0x4b062163157b4925,0x50150ab158aaa858,0xa29e205545d81741,0xd9ec15ed75d90924,0x936126cd54261305,0x24582ab093492458,0x2aaaa14542aa6ec8,0xba0be77b6c93b69a,0x406aaa935506aa34,0x8675496ae542faab,0x301d203f6984076d,0x3080d274e561a610,0x1a4c568301da2bd5,0x8af530aa15e98554,0x7db554526fb5724f,0x2a8faeab0821b552,0x68daaa4c17558760,0x100523404a040278,0x19249048209246a2,0x6240fd6513b20001,0x1b3113c20e047903,0xc03f84b180201008,0x456202047011802,0xa2c020a0c56f315,0x83780c3b30230677,0x46019a1c1d05d80,0x805e2b498af40417,0x6607210000248138,0xc30698418b665923,0x5246a48928249249,0x2086183a1060c64a,0xd648d491a9224a0,0x924924821860e841,0x8c4dab2c46b0d1a8,0x21844222a406a021,0x109002db675d41,0xa0cdb76492388853,0x9246a1494112484,0x584316b6054285b,0x2e828307a683b76]:=by decide +kernel
theorem a2:Q 32 [0x4009400,0x2200200c00002500,0x429c250049251249,0x44924ca5e840924a,0x909f590c4808625,0x3b4e00d001a00000,0x2a8064011e0001,0x425720800343202,0x4000025000460128,0x665088a221c0046,0x64ea2e80660002,0x1900815200223004,0x20100a500046008,0x2c804145a11a661a,0x15080402086c607,0x4327603324a14ca,0x4a1428811591aa14,0x94281a508564234c,0xa85965026a2e9664,0x2014084327442086,0xd687530d38115e08,0xec53b227e2708971,0x1e21c5c0b208ee11,0x1c20821b0708c762,0x36616410ff088c1c,0x237610dc38014250,0x2a088010410400,0x3183180586418e5a,0x3006842000040078,0xc3074322d5860002,0x190248081612c0a0,0x1008148808060201,0x806966430134d6,0x105982020180811,0xd30834c34c301043,0x7010436000432024,0x4460080404a000,0x8c0100af5330d00a,0x101840380460064e,0xc0664a0000400318,0x318058645b2d1801,0x4250000031831874,0x321d968c00a12800,0x18c18c02c322d9,0x68c97292e52c1aa9,0x8992b549244a409,0x491210246183a366,0xada92422cc7ab549,0x1a855504b1453555,0x8506aa6ad49611b,0xb3aec4f9dec93b76]:=by decide +kernel
theorem a3:Q 48 [0x340030000000,0x958002b003401de0,0x105208000c8202,0x4004450004a0008c,0x2500c0a10144738,0x821b180193b010,0x436b008808800200,0x88028000000148,0x8001ae0002000000,0x1c8148011000012,0x1006f8033c0000,0x2105208010110011,0x887e01035c09212,0xc0b067814020bec0,0x208ec0201a526018,0xc2d30082e804034,0xa32180c23b00828b,0x82021d8080698697,0x6034c30105d80821,0xb000228090006340,0x20d012800008051b,0xecec1b0d008cca11,0xc6e317e000029162,0x35868d4487088445,0x480d404a00020946,0x59659e477aa0cd64,0x57e4938ca6092984,0x9235624a082298c5,0x3491462b14ab2c8,0x8c77acef59db2c89,0xfc855a83538c16d2,0x2927194c12124e32,0x5041058347b65965,0x91d8ef541b2cc4f0,0xd45758d492992e38,0x31c12c0d49299335,0x350161335084254a,0x745b8cb2cb3c8ee7,0x68335912f8001208,0x9a02100c438d0006,0x21c65b9deaaa3146,0xb2c8ec77ca0d9644,0x78872d8bf0284523,0x8bac230d04b01200,0x5089a9400041482b,0x2cb228ec541b2c8b,0x838c2205090002c5,0x630535d6054a0140,0xa284148cb208ec11,0xd82836590748a9ee,0x93612d58ac54e749,0xb05562b15160aaaa,0xaaaa8b8b2c8ec773,0xb41a4c5bb2cc3924,0xe348a583129c242a,0xc525504a9a850b10,0x28aaaacb208ec1d9,0x833b65911ba00201,0xa0210012b0300000,0x250042bc2500]:=by decide +kernel
theorem a4:Q 64 [0x1,0x118a4000940051aa,0x50001f8840546f2e,0x9c0b0864b5d92da6,0x23d925a0ca7dbce4,0x2a452269289aeb48,0x8152292456249216,0x2902422490813b6c,0x2ba2b3b0b68718d4,0x480016205868140,0xa2a500140a105216,0xd7608ec11d828386,0xd070d42231094002,0x47186814622bac0a,0x91188006309084db,0x605d059d81b525aa,0xc1aade84a7090a85,0x4b15504a9ab1188a,0x10c562aaacb20b4c,0x164141b2c88f0005,0xe3d53dc059e0028,0x161ce0a2054a6ae3,0x5c62aaab0582917,0x5dc2d385906e8387,0x560e00054f70d08c,0x439c140b02aac1,0x45828c55c46315d9,0xd761676da1b6490c,0x6456ad30c2bf4957,0x82d253e0b0d90d22,0xba6180d30c069860,0x22b1d8ad9a616598,0xc3aba61498b7809,0xacd308ac462b28f0,0x115a4c564de98610,0xdd30c36d30c24fe9,0x8610d92492492692,0x8924a8d42c924934,0x914925524934d24d,0x24a6aaaa8a4e2892,0x9c4d76eba2365dce,0xba4ded0683400108,0x6834d7fe3108a,0x351a6bff18d02a20,0x237524e200100002,0x5010dc8000000004,0x34004242020025e,0x601902003009401,0x11f094000005000c,0x1022003009,0x40110f09400000d0,0x1900d00d02410503,0xc81c80a0,0x8080e30048181848,0x400420a4880c0020,0x1a80c8007a01b29,0x1054300004100022,0x72a910141c70041,0x90343090a10d3a9,0x4060110685d82d9a,0x49c32bb642ec4f79,0xec7ef096bb5d8c6e,0xc82d81489031a42,0x8f82d8669461178,0xb2c821e5b17f04c,0x22707b895d303a75,0x30820f077ed01258,0xe700009000040000,0x2212001407f803dc,0x2002113a70806001]:=by decide +kernel
theorem a5:Q 80 [0x50e3,0xc039c7f80cfc0734,0x4e78c140a7339c15,0x6704399cc48282c1,0x7082e169baec20b0,0x70004909620a3902,0x9805160820a1194a,0xce0b4acc579e0b05,0xc23b75d0582c1c0b,0xa000000000000024,0x204ac032e00010,0x5208060010128000,0x463c32190d30c8,0x41c6460000820020,0x800062c924404004,0x30e0042099454e0,0x103002801280000,0x22de190c86986420,0xe323006842000040,0x78c3074322d5860,0x5000a0229400000,0x800190c8698642,0xe323246a4923424,0x494820920004190c,0x8698418655656005,0x354200226022000,0x20004a044800cb8,0x5d887e1072d01200,0x5068440a054a0016,0x2b10283457584510,0x8290b649c11d82c8,0x28386d0700284a00,0x3900508620049408,0x9000ef0bb0d30839,0x6831e2bac6a8a6b0,0x70d0e3c625b01200,0x62054a00020a4659,0x6591aed3d9a0d964,0x53e4925512924a24,0xab7a5884292aa439,0x2404052514d5542e,0xc34c44f061c57680,0x2800501c7a4017f4,0x11000a1510218800,0x2653c40b3c85805,0xb10bbc7ef1a611d0,0x70af806803500000,0x56005bc20844e41,0x22ee34e20e9b410f]:=by decide +kernel
theorem a6:Q 96 [0x966f0c02,0xc960b0283be0504b,0x9ec81c25acceb8c6,0xe0b300b02825d3e3,0xb9082c161d25ba,0x5326043808e6098,0x23096119a981d2e8,0x463bb484961b0681,0x40a09ac0a0102aa2,0xfa6b02cd08005326,0x100148a29cf13082,0x82082aaa89a0a69,0xacd058a0bd5d7ee1,0xf3416882c9673c5d,0x7d34dc6aed125fa2,0x9b856de229bbd6da,0x22acf7adb0010400,0x2482a30000532026,0xc005208271c4061b,0x1806082021d81586,0x1b18762b01808094,0x46fc000b00b0d,0x300b0ec058c00001,0x2c58ac1618000146,0x3a60201800158a2,0x9b710500c1041567,0x2ae8862b0182800,0x4a001108008d780,0x586986980587602c,0x3a00a02294002200,0x40000b00b0d30,0xb0ec058c9248848,0xaa90452482000401,0x60161a61d00ba416,0xb04454801404a001,0x22b1028c45ad8140,0xa10020a0b047609c,0x705d84160e48a71f,0x1661c7837e4b9de3,0x9088a90002500010,0x202c160b05b4da6,0xeba0b05bb925ca22,0x9f184938f48a1553,0x9841221025aa2815,0xa151416d31d8ae8,0xa6dc160b4721538f,0x4b5c825a4525ca2,0x204b954c7f082043,0x42975d0582da63b7,0x5d0582ddc050e3e9,0x46730864b9de0860,0x514f8e421ace40c5,0x359e033f04a69121,0xc160b0582da63b7,0x5d0582ddc001240c,0x726814c84b10506b,0xe0820a1184ba60b4,0xc0c9669c160b698e,0xdd74160b75d75d5c,0xa71e9271e856708e,0x6b3588150ab144e6,0x7308202a0730582c,0x17416982e82c16ee]:=by decide +kernel
theorem a7:Q 112 [0x341a04266a102512,0x5c6b91c924cd4d42,0x12ac7a2dc34166ae,0xcd5dec6b6f600042,0x88d404823aa100,0x4438f941e010c228,0xd44168b3b22dbdb6,0x88e404a001728a0,0x71cc347294011d42,0xa22582c96bb5dae,0xf66db6f649206ae6,0x9411a9035734c043,0x43d4885422954511,0x416bb67615b6db6d,0xec0200248a800491,0x2123fe802c2ec2ec,0x18c6d96000e50802,0x20d0884a00883fe8,0x45101108af7105a,0xed9db16dedb248d5,0xca40341271ae52ae,0xe03b1e12a6a44244,0x228aa8505aed9db6,0x6db6f60000000000,0x29020a02200001f7,0x21040300080,0x25001103de17,0x61d04bc0df16dd3a,0x246051ca44731663,0x91c92c0480218e40,0xa940004008eba0b0,0x5c3f1dbae82c16ee,0x50394a00394110,0x804a0092001f7,0x77c0d70ec918347,0x2024010c12c25206,0x6bca500141ef086,0x28d02c21f279c967,0x5dd74678edd7606c,0xb770e47202400091,0x2c598140a2a5001,0x40a100202c160ba0,0x8ec1761058380a00,0x480028d40a054a01,0x4622a50043146816,0xa2baf605d0477b4,0x36ec00a00a000481,0x503040000522000,0xef80008008400,0x400aa4c0c2c16100,0x14c982ee0029145,0x3ae26028a6382098,0x6304155c2e544145]:=by decide +kernel
theorem a8:Q 128 [0x51,0x40a354a000b6b11a,0xc346a3515d6355c8,0x10c424213675d7,0x5d23ecec43658006,0xa060c0263fc414f8,0x2480150d440955,0x40c4405c52f08bed,0x1378006a0050051e,0xa1043071490,0x171999545e300050,0x2a400a0078a02500,0x1462940101514c55,0xf0582ec0ba0b3b4,0x36ec0234d46a29c0,0x2346a80004d4d4f,0xe35028d612109b72,0xbe44390f17fb267,0x658068f4128c42a2,0x91028122146b0124,0xa146b02e41aa9d91,0x5907676453bc0d2,0xfc3640e1b1b6a94e,0x96daa8fbc38436db,0x6d525b6db731ba4a,0x69a60739a60732b0,0xc2180e5bd30389be,0x9d086ac3133aa8aa,0x8aba22aa4d542eac,0x3030dab03452fab0,0x3d9584961be5b7ca,0x574527a476da28ff,0x96d92db6438ee4be,0x51e607c92ede5968,0xbaf46e4345f6f2cb,0x25a24bb5165c0d13,0xa368000012421a00,0x244849287d640b41,0x3d0ff56ad32492e5,0x7222cd6bca490aaa,0x2a157295540a90f,0x84055567b12c163d,0xd9d9276ed2124926,0xfa4fb35509848b35,0x26530929cd492776,0xaaaa8a49a8937645,0xd95b3b6c85d96000,0x9400009400213535,0x7802009234166b2,0x698f6db60004a000,0x4a0010889a81c00,0x490a0b3576298f,0x6db6488361a0d04b,0x1c81514a00128000,0x8248d5d9a0b3577b,0x1adbd86a3948ae67,0x26bc71c82584a40c,0x149694000414469,0x2ceb92ce7aed9d9b,0x6dbd91a8d4927192,0x8224d4e3121d729c,0x68924841055dd2d4,0x17aaef56766db6f6]:=by decide +kernel
theorem a9:Q 144 [0x4860ac7,0x49abf86d21ab781a,0x7717020c30c36828,0xb84360e49aaf86d0,0x5970e06e70da9335,0xa4f02e8094000002,0x54e300586418c698,0x60110025000004a3,0xc600b0c8318d30c0,0x94000080002500,0xc4550e02d8174,0x1641b76d80012800,0x100004a0002068a,0x9fc05b020b06760d,0xbb6c022004403528,0x1000600b0c,0x8318d1b630442231,0xdb088aeb1ca2db5,0x8a440a350022394a,0x83412c7294001,0x6a4423312c024b0,0xd84513580115ec25,0xa052352491a11a4a,0x4104120021802c32,0x30cab6d646a451a9,0xb6b148a471e1ae4d,0x6d8161a924915cd2,0x8228d4940d734c10,0xa3522910822bd551,0x25844961b50a36ab,0x3508d472911cc34,0x72054404a0028e52,0x80008288dd8960b5,0xdb3b40d2bec00441,0xa94002500d41a914,0x68347a6bff06f210,0x497a282cd24e2aef,0x63527ec072128001,0x4003148008205344,0x8030058646891c2a,0x7363b8e522b070d1,0x8302f20250009400,0x51884145b1df05ae,0xd9d9b6dbd92491a8,0xd250493af48ad492,0x4209108af41a4eab,0xd45244505aed9db6,0x29a3fd91ab948ac1,0x835723945248b74a,0x972a98fe104395c,0xd2b62582e7bb3b36,0xdb7b0219b1dc7235,0x183a519cc1510248,0x431016e9cdc0a7e0,0xa2534ace982c21ed,0x305bf76766db6f6]:=by decide +kernel
theorem a10:Q 160 [0x5b1,0x6b63558abdc346a0,0x5e402dac54598028,0x1500016c49980e38,0x88689c86db2182ca,0xfb219d0643c07211,0x9140d0280940051,0xaa5001431f148151,0xa0b6292db64b0595,0x764968381da8e07b,0x54999a0180735493,0x992ac14954a6aaac,0x5c902aaaaaaaaa92,0x4a265bb6c560b15b,0xf15b22b41a4b157,0xb4953d85ea150a90,0x398c52a6aa53188a,0xaaa3158aa937b6c1,0x583683abd5a0c1c,0xa9ee082860e04,0x39c10502aaac3463,0x1582aa5318e3b3ae,0xc22df686dd924972,0x8402ad5248555015,0xab94aaa054bfc1a,0xa9aa9a6ec4b05947,0x67649dbb2c46b0d1,0xa821844222a500e4,0x2000109012e647ca,0x57e4176b36da43c9,0x2f4d26045248d428,0x811248449b0502a2,0x18b5b49149e082c1,0xb41b51b41c97b8b5,0xb5a92692a30bbd22,0x92f4d24909204844,0x92125abd5a476dc8,0xc176b36dab1f4849,0x33535230984c2458,0x2d309277649a4e2a,0xc5c9285571451fa2,0xbb5946d46d49e02,0x8d61a4a8d7211021,0x33535082071c1352,0x4f614e6ebf2dbe41,0x76b36daaff01c844,0x245014d012800a35,0x4a00285ce00151a4,0xb6d92c176b36db03,0x4ee8a5f1a8d404a0,0x21a05028151a680,0x42424b96d832304,0x160db6da0e249275,0x25464924eec94032,0x45245249249299cc,0x9556f92292533555,0x512ebdb62305db6d,0xacdb6aafc000a9ee,0x8285ae0439c1050,0x2aaa814554415529,0xa376dc20b86db6d8,0x7436a492e508055a,0xa490b4a02a157295,0x8054b3d534d25b6c,0x960bb59b6d49e46d]:=by decide +kernel
theorem a11:Q 176 [0x9201208235008044,0xa02c42a830058646,0x195b9eb002824910,0x5411800082082015,0xcf4db40b4cab55b3,0x1450024010c2268,0x94035e52800a1cb,0x84314681610f675d,0x32eced0391ec0008,0x8a90028e4d012800,0xa054a0028a10c51b,0x515d68525aec138,0xe0b20f4e1b41d090,0x9281bb854e1bf831,0xe81385ee03770940,0x218841b7a053448,0x300586469ab0062,0x8848008ea0250014,0x6ad9dd3a500d5c61,0xe528c0b1afec7dc,0x163bd9d997eaf649,0x248b7c88b31cfa92,0x4aa02a152c0eaaa3,0x14285c8e486a8a85,0xd8966dcc3cef649d,0xbb2492e51422d4d4,0x922dd280ab55ca55,0x502ad4246f20546e,0xcebb03d9d993dd7d,0x80218d453ec869a0,0x2268124218828d48,0x6e9e9cdc0d1e0a1a,0xbca69e69361a6ed0,0x30597767681a27d8,0x12007235028a12,0x80622a500145080a,0x8d02c1496bb05d04,0x760bb0c8c1c924b0,0x6842c72af69258aa,0x80a8558e295550b8,0x848a78815569ffb5,0xd82e82c82eb0fb5d,0xc493ea251249f494,0x4920349a3a53e8cf,0xa67e8b387703e000,0xa9ee067f3908810e,0x70510502aaac14d0,0x5162aaf2a94e0a2,0xa975dc20b8590de8,0x386d07002854f620,0xa85ec466e8220041,0x4104102528cbe36,0xe02e32aa0c007b90,0x51354af202315810,0x104121ecf6245156,0x4f4b6e905aacaa83]:=by decide +kernel
theorem a12:R 192 6 (p [0x1280044009b,0xf800b00b0d300b0d,0x380b180000068013,0x7709400600b0c831,0x8d30c01a84000002,0xdbc6183a1906358,0x600000009b384a00,0x300586418c698600,0x400081a0208002a,0x6a2401802c320c6,0x34bce3246a48d491,0x249092492482005e,0x70db00b0c8b520c6])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d3
namespace Cp9u3d2
def R:=k1 B p9u3d2 p9u3d3 198 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d2 i n:=d2 Cp9u3d3.safe ok
theorem a0:Q 0 [0x34d442,0x7d1359aebf4d25f3,0xef289acd45fa6830,0xfa6b3517ebcc1841,0xda26b051d9d7506,0x831998d0683d8d35,0x109744d66bafd349,0x7cfbca26b3517e9a,0xc3e9acd45faf306,0x1043689ac147675d,0x41a0f641dbb22c23,0xc21c1fcd60ee0de0,0xce6b05f35a2c3773,0x3582b827dcc3608f,0xb3aea0d0683b7600,0x1002b04040144040,0x340000000000080f,0xc0400dc20a69a02e,0x332dd81e4103f479,0x8486086c5ad820a3,0xc20821b0516888e,0x10410d8373851043,0x609ac13586f61982,0xc09d9d9576ec69a0,0x81ba26fa6822820a,0x20820820a26c2082,0x820826b0d817828,0xeceba03ecbaeedb4,0x9258cc803a699603,0x4cb01a7c734364b2,0x534d32c969964b4c,0xb34361a031dd2cd3,0x2b2cc94d4dd32fa9,0xb929acd329942604,0xf25a658139407e99,0x66a65813a6581301,0xe01b0e996519d3a5,0xd4e97532ca330083,0x5220590834020502,0x8a02500002000094,0xd4685b6c882,0xe46ca36edb000105,0x2800000201400012,0x80048a34d0dc8402,0x11c821b0002810b,0x6941728ee591e36e,0xdb001735f60d4883,0x67a1460106800105,0x28000100004a0000,0x1e801c2db69182,0xe46cc8eddb692424,0x986faa484c26120c,0x5584924cc5930c1,0x1ab0984824a2afa4,0xfa8940aa8ed882e4,0x6ce36edb6c010680,0x428e220540814002,0x486fa80048835809,0x90d10410d24d536d,0x9105c8d946ddb606,0x8340012800488064,0x20100804020a0000,0x940000014085b232,0x3441728ed1b76d80,0x6851810998b0800,0x4020122011c04a20,0x180804926030c104,0x49054da505cb0df,0x2b323b76d8d34100,0xf44df4d071041441,0x4104144d8410410,0x41051d9d7646c8ce,0xddb634d0401d137d,0x341c410510410410,0x5136104104104147,0x61982e46c8ceddb6]:=by decide +kernel
theorem a1:Q 16 [0x124,0x524922144d54844c,0x2352410400410412,0x10f002006183a366,0x2dd92492100a8d49,0x248a0694124914f3,0xa6046a4522aa2888,0x3a087aac28de42d8,0x575bfe762dbb6db0,0x41a011134881442,0x51c92c001200722,0x1010800d528044c2,0xbcf21fe000b6d9d7,0x5068325dbb6c9249,0x2c5722249254a00a,0x3524a574c08a7774,0x954510ef40148848,0xde402a83b0aeba78,0xec5b76db60681402,0xd25106c37d80814,0x24868350009100,0xb01321a2081534d0,0xe70a6db22e85bb28,0xdbb6c003444c0480,0x12b0010080840008,0xd220190804020a50,0x4022b1188c37c0,0x16cebaebb2a0c27,0x6edb24924944c408,0xa51a49254a00a052,0x5ea069892a231186,0x7a00a44240820154,0x1d9d7427b309dbb6,0xcebb0f28887a220f,0xc87f92c3dc961dfc,0x87388f944d70dcd2,0x70821b85168bec46,0x1be930d70433e145,0x92cd68bec10da218,0xfb3ae857cec2fed0,0x6a366006ff08394,0xc74f016f051804c6,0xa00098940624a258,0x131804c6a027acec,0x4a134180e774fb02,0x72ecc4baa6c04c4a,0xc6e1309857892809,0xc098d10602734b83,0xa13764a2501b0c07,0xa3a1376609e00835,0x22059081412c0a05,0x1404800004200128,0x24d3423c0016db,0x22ea0d068dbb6c00,0x414800000080508,0x4a00122b934360,0x11c821b008049451,0x870005b0aeca831,0x7a62dbb6c029cd35,0x8357a0d9e81439b8,0xe400082900000840,0x25000484f84b83f,0x8002db675d41a0cc,0x76edb0000120e510,0xa441011c814c83,0x980895aa4b258378,0x8202118202ac3b3a,0xea0d0663b76db606,0x8140239488367a05,0x4801ca2021000,0x2a500c18579e419c,0x16db3aea0d064b,0xb76d8720d0004800,0x1220190804020100,0x828400250004f3c8,0x2f8002d9d75d7654,0x184eddb600002483,0x701183000a44101,0x814c0082a82082,0x788202118202ac3b,0x3aeca8396ddb675d]:=by decide +kernel
theorem a2:Q 32 [0x22c73c71c6f,0xcd636e35e34e6b75,0xf35a2df633e6b75f,0xb98c7bec65d96476,0x3b9da0d96453f249,0x2f50a928c2a12481,0x46a403412350290a,0xc462318f412a6a04,0x20082aaacb2131db,0x2c84f66139db2cb0,0xdd098c3ca3b17f64,0x2608bbcae5045bc5,0x9c1d2b328ec272cb,0x2cb2ca339704d909,0xe4d863b959959953,0x72cb28af8ab8a7cb,0x28cc27a50984f30d,0xd94672e001000200,0xa94000200a000100,0x12020a3808002,0x7e0c60c601619063,0x9230790451d1e612,0x1821b16b60828c30,0x82086c145a223841,0x4360dce14410d82,0x6b84361b3198c660,0xb13764666355da33,0xc69a089fa26fa682,0x2820a20820820a26,0xc20820820826b0d8,0x17828eceba25ec8c,0xeddb6004a1912804,0x924a01828041a25,0x128940a44944b250,0x8894d644a6a6c6a1,0x9a5986c94d4d8099,0xac8b44b4cac31371,0x2c965558165b6092,0x809c144ae4b4cb28,0x97d32d32c16519c9,0x65198041a9106c84,0xa01028141012000,0x128004a0000001b,0xd44c6898d105dac,0xdb6db6a380188290,0x100a5000940,0x2451a0106821b00,0x83410d8000060229,0x8c505cb68b68b6cb,0x6e38093821b06a45,0x28e4205008140188,0x2900000940025000,0x47e08b98cc66,0x331b8782ed66db6d,0xb4c792491a882424,0x9248a34941258b48,0xa049242082109208,0x5021125114c6282,0xed645b45b6db71c8,0x146a0528c428500a,0x152491a88812496a,0x4a091a8981041034,0x935131a26344176b,0x36db6da8e0683400,0x1200048806420100,0x804020a500094000,0x602898d170f4,0x4172db6db2da8e49,0x1a94692c5a048481,0x40a4908c941130a0,0x4028142344924208,0x20232446633184c1,0x76db6b36db6da63c,0x9a088fa26c22822,0x820a26c20820a223,0x8410418410413198,0xdd76d65d76db5dc0,0x9a088ba26c228228,0x20a26c20820a2238,0x410418410413198c,0x660bb59b6db6d19e]:=by decide +kernel
theorem a3:Q 48 [0x340a0d,0x25000010502886,0xc03210080410d804,0x201400012800001,0xa093380b6d917656,0x51b76d9246a51a4b,0x1684090281492069,0x412050349a810882,0x90ac462325f41041,0x150d34b2c84da6cb,0x2cb21341b2ccb800,0x82c700815200223,0x10080402014a0008,0x34020a2c020a2d08,0xd08e1a0150804020,0x86c2209ac208a79c,0x60243ebb95a7289,0xb84d072c8d250a2b,0xf49428510228546a,0x85250a06942140a1,0x1a11a87d35a04d45,0xd3ec84028108229e,0x6210436a184374c3,0x4c242ebb09b4c268,0x309813b0ed04adc1,0x2af2a729f29789c2,0x51e50e4fe293b828,0xb049be111c20821b,0x499c46ebe2325f8,0x4d6092bc22305f62,0x323f84370927907a,0xec77da615e83247b,0x64909249f60a4c51,0xa92130946024ca61,0x249309a49b01a612,0xc0498abcde647f1,0x504945132b5dbaeb,0xd995daee75d61c8,0xc1a17611348dc32b,0xb641a0d0bb109f3d,0x86c1576bb18dc190,0x88005222cc692822,0xf0c8e46219a5188c,0x95964113a23ae052,0x43e42e41e22cc692,0x809c13095c2070f9,0xf4ace9d4ca2583ff,0xb49451f71286ef08,0x81ef000920a0183c,0xe0112cbeb08ca3b1,0x289404c04e961896,0x4b2b4c232ba25128,0xc404e94623251476,0x2595cfc0a65098ef,0x8928164a02704143,0xb0260274cb4bb25a,0x65928aec96519804,0xabd06c340a1afc0,0xa050404800004a00,0x109a9a39e0000251,0x16516511d9acea83,0x359187c9248df412,0x12492351a4a09246,0xa04971b8c71d0410,0x4503490422846896,0x59c476cb3acef59d,0xb2c8bbe40a350285,0x6a14228549246fa,0x204925a928248971,0xb8c6fd04104a344a,0x2ca2ca23b659d506,0xcb32bc0000240534,0x1080220d0116cb,0x635e200880500022,0x3d460dd5411468ac,0x8a3b659c506cb22d,0xe2ce88eb8040a010,0x2a17d358161a0500,0x480029a02500084,0x1711a700001480b2,0xcb208ec164141b2c,0x8381a05008012000,0x826b00af51b013,0x4d60101280020a10,0x18467c00005222ca,0x23b4476cb3aa0d96,0x65c0ea0a2c575b8d,0xc66ea5b14145828b,0x344668208269ac14,0x582fb0516688c111,0xc30b2c8ec76cb33b,0x41b2c8afe34d71b8,0xfd359aebd4d2de3e,0x88fd359a8bf4d061,0x4d66a2f51182230,0x5f7e9ad149b2c8ec,0x773b41b2cb2c8abe]:=by decide +kernel
theorem a4:Q 64 [0x20528,0xd028502a140a8549,0x248e220492455302,0x48068a263e820812,0xd0a4574505b4c762,0x82c574160b470000,0x120445000a641440,0x41a78148a2987882,0x8808045b1c104046,0x3055602ac22d8e10,0x5b4c77082dd74160,0xb15d15d48a51a492,0x51a10240a0698502,0x140a4a1c6981242,0xb1188cc1d0410050,0xa4160b75d09b4c16,0xb75d0582ddc0000,0x4905101088005300,0x2081482097b88202,0x106c70410118c56,0x2ac20d8e105ca3b,0x8416eba0b058b857,0x4134706c62b3fe28,0x8a4b14506c6086f1,0x11c20820c2d0e0d8,0xc1b1836317104106,0x10582da63b0582dd,0x74160b774267f8a3,0x8b37a2cfe2c0c547,0x11188d9bd10da4e1,0x6106c70d8c5c418,0x41b1e2d0e0a4c160,0xb698edd74160b058,0x2ddc66e65e64e63e,0xcde62e61f18ed0e6,0xecde5fe5ee1b66f,0x687b1d8ec6cde0b0,0x5b4c76eba0b05bb8,0x40340420025600,0xa000000000940115,0xb84a000bbc2ec377,0x8b420e48c0012001,0xa010080404a00002,0x104d6bd46804020,0x9ac022a10184abc0,0x522246e88ee56,0x65b7541ca3b97000,0x8012800440040008,0x940115384a00,0x7fc2ec34c5a1072,0x460b9c1458340205,0x5ea51c340a214400,0x1200420101280042,0x16395f94f80000a4,0x6596591ef69b2cec,0xd06cb22ff9249449,0x25124962d2f42049,0x25048a5d12822480,0x8024a869542ec34c,0x5a1bfc16f80e4601,0xa003400000005500,0x5ae0143800041095,0xc8245dc69cb620e9,0x918227001a210120,0x1280020d01280,0x167c28445127f001,0x880015ea2d1e018,0x8abb15a62dec8b6,0x8a83f1c8d1c01028,0x4148a360b086c0a,0x102800100a50000,0x2000094000031149,0xdc05b6c0ba0b20db,0xb6c0d06800240000,0x100af4030d008041,0x128002014203093,0x780000a4457688ed,0x11dcb6ea8394772e]:=by decide +kernel
theorem a5:Q 80 [0xa8,0x8aeb459dcd44d445,0x44575a2cef8b8cdd,0x7944de18aeb159fc,0x5758b88b8e389ac1,0x6bb64c663d8d6dbd,0x8d371471e19acefe,0x9a2a38b8fde19ace,0xfe9a8a22bacd758b,0x88b88acff8f0d1c5,0x160b5db3b6cdb6de,0xceb417e1b3bf0d9d,0xd9fd03db7d01f867,0xfe7ee7dfc36df3d7,0x3cf67f3e736f05ae,0xd9d9b6dbd8000045,0x800a0d000a12800,0xa0f7c0428a7ae000,0x28150028a00151b0,0x82d76cc263db6db6,0x49246a452550492f,0x522942380e9091a8,0x548e78e279e8254d,0x4284051554082d76,0xc8263db6db600844,0x205588464205088,0xa000900110080940,0x211144edc000002,0xae8a0b6ef1d8a0b,0x15d0582d1c002022,0x250008806800000,0x94000475e12400,0x3c7071e07bc38787,0x648c221100048002,0x80284a2cc0351012,0x80020efd088a274e,0x211443600457a0,0x180a21b14e1c5747,0x9c762c338aeace46,0x8e08844001200000,0x8056201908040208,0x9400100a10144e7,0xc0000020a0b15d94,0x76282c576505a380,0x20001200020d0080,0x404a000820250210,0x144e5c00422086c0,0x8a8403010437b0a,0xeca3b16ddb6d810d,0xf276e09d7a3cc243,0x259d38b5b06c609c,0xfa2d0f0bee166f04,0x36888e104139706e,0x70a20bec135821b8,0x4366fe6de3be3b75,0xd55c8c0a29ac0a28,0x2c020e3c02050081,0x6430d82c270e30b8,0x4205008140205552,0x60582c20b088ae80,0x532604b8e8440a4,0x514dfc4c05828160,0x980b050ec155caba,0x2582ed0514666a6c,0x505829b1416082c5,0x45fbcb1416882c53,0x77345075f4d371ab,0xb445041f4d68b36f,0x4dc098d106104dc,0xa2e104d31fb9106,0x1d09ac4208090000,0x940000402086d62,0x910080410d804028,0x4061337000000808,0x2e51d826ce082c17,0x6505bb8020558a51,0xc840a0d7c5837028,0x8410120000128004,0x21a399f997800000,0x40582c160b69b4c1,0x60b75d0582ddc924,0x91c42a124928d628,0x101d2124a1408af1,0xc4c9d04104055410,0xa042a082da63b04,0x160ba09ab82c16ee]:=by decide +kernel
theorem a6:Q 96 [0x49,0x2491a8d2504924d6,0xeb15a9248492350a,0x4e38a4ba08202a29,0x81491514f148105a,0xed904c7b6db6c8d4,0x8a3544d0a8d02a34,0x222a4925cd282492,0x2a98124aa28a47a0,0x8208a4555b0a0b84,0xf64531edb6c0d341,0xa0d012800008351a,0x886c03210683410d,0x804221220004b094,0xd351fc05b22,0xea2e917b2898f6d8,0x1100009009de00,0x2023780004108,0x9c52405c6618e6d8,0x6000201012001678,0x2000940010080940,0x8406146700108800,0x150829cf0180eceb,0xb2b32dbb6db00011,0x40a014a000220d01,0x488361bea6f8,0x3402014a0000069a,0x8be02d9105a22ce4,0x4e3ae898f6d82211,0x1884d7088aeb1ca2,0xceeb14881412c008,0x8e5280020d04b1ca,0x500041a910880496,0x1b08a26b0822bd80,0xaf450590fb2298f6,0x59a67a35228d498e,0xb148a471e1ae4d67,0x702c81a49245734a,0x8a3525035cd3042,0x8d04b4884115e844,0x961b50a21b5615e8,0xa0b217676dbc697f,0xcb93f296e8a57a53,0xa4fa292fca4792f8,0x64348725f28f303e,0x4961be51fd165f81,0xa3ba37a33f28be4b,0x449686e8a17c0c36,0x8a2b9bf82c83d9d9,0x13d11d249248a444,0x46a29249434a00a0,0x5248aa600521fa4a,0xa28a1ba00a44200a,0xa0ec282c81d916dd,0xb6da4909249f4a64,0x94e1aa484c241869,0x32984924c30d2662,0xe9848301262befa8,0x5f150494513b3aeb,0xe7b3898f6db60283,0x5620d868340a1100,0x8a02500002500084,0x44d41700001242ae,0xc5059abb14c7b6db,0x34221115d60d58a,0x46226bac1a050050,0x94598008a0250008,0x445140f000014429,0xc38a6eebb64531ed,0xb6c8d46a4925a928,0x242a349351a1afd2,0x2923712604912e37,0x1a03a0820a11d2d4,0x17aaef567531edb6,0xc00002100141a000,0x90151017289fb800,0x6205420028f51427,0x228d44168b2898,0xf6db6d80a110004a,0xa1148e283e11,0x8683404a002a2844,0x513ef0000144282c,0x55daed76298f6db6]:=by decide +kernel
theorem a7:Q 112 [0x9a0afbfa6c,0x21b15d688a08309b,0x86c145c20faf384,0x360a2e10610d826b,0x44184361b4bf6daa,0xc176b36db6daabcb,0x11ac346a051a8445,0x4a000b6800042421,0x395efe52df93b72b,0x71cfe423c86a9e92,0xf4d26058a48d4288,0x11248449b0502a21,0x8b5b04a295e099b8,0x255e0af3a210e0aa,0x3a5df16b6b524d25,0x460557b497a69248,0x4902422490812bae,0xb9e94e93e75e65e5,0x4e53e21e0feb1ea7,0xf2124cd4d51664c2,0x6122c1558493bb24,0xd271555449a85571,0x4525d13272971c74,0x441d15c749a9b814,0x6b0d2546851a8109,0x9a9a841038e09a93,0xf6a72b7fca47f26,0x3f131bfe43fd61d4,0xbc16c5ad8d562af7,0xd1a805b58a8b300,0x51500016c49984b3,0xe210d6dc8690e433,0x1728f1b70f707721,0xabf8d46a0250010d,0x28140a8d3400212,0x109ca0b82b5e09cf,0x824dfc82f82a3e49,0x24ea4a8c9249dd92,0xa6648a48a4924925,0x354954524a6494cd,0x55544b2fa0388cc1,0xc46b4e2325f1186f,0xab7a8ba4b157b495,0x3d84b3e8542a40e6,0x314a9aa94d554622,0x8551dcffc12ff056,0x5c12570d70570559,0xc12182b1e9358784,0x364357f81abb8b5b,0x4186184360a2e10,0xd828b49ab7c21b05,0x59e155f06e7086d2,0x66b49aab826b44f6,0xdaac1648ec85fa0e,0xe6a9ea8ea7ea6ea5,0xea4f5b7da8f86d16,0x1b459ad45d43ee6a,0xe6b4476dc8c176b,0x36da9ff81a110283,0x5621186834022800,0x2500042202500084,0x4514b70000145b0a,0xb5db2298f6db600,0xa0d012800012802,0x205028451e1ac51a,0x51a9bc302a284c4,0xd4af0000124082cd,0x2370576098f6db60,0x11002500008001a0,0x24000000424a7014,0x600b0c8318d304,0xf745d6110284562a,0x270d0680510004a0,0x4a000885089ae,0x98e93e000028b638,0xf05aed93198f6db6]:=by decide +kernel
theorem a8:R 128 12 (p [0x10400024,0x3510004a006a20,0x2500043bba111457,0xbc0042200457a018,0xec2ba5dec8a63db,0x6d80021040480088,0xa000940010080940,0x105080a2bce0020,0x86c0200454301043,0x681157629b3cac8b,0x68bd396472e42000,0x482ef862709ee18,0xbc1738127414e005,0xc062700250000020,0x61f0010975c2500,0x1802c320c634c003,0x4d00240014d0004a,0x83585da3c04a0,0x69a8460f5ff5cf0,0x10880114c8e0180,0xec78e0b1ff64c663,0xdb6d924924b94440,0x88a9249528028149,0x265fa60851a92a8a,0x2b8e8029108224b5,0x4140ec29ab96fcec,0x5b76db649249238a,0x111a8a4925cd2802,0x8d4922a980146a4a,0xa28adfa00a4425ea,0x20140ec2bae9ec8a,0x63db6d8000048008,0x8340208012800208,0x9400105080a2b5e,0x2110002a100c04,0x55d8aeca3b15c3c5,0x76591a3924925134,0x204528d249206940,0x140a4a1f5531026a,0x4a88c46b4e802910,0x9430805507f6bb75,0xd09b213b5d75870d,0xeee48d491a922492,0x124924904183c26b,0x8347058e051d04f8,0x60734df581d17d9a,0xebf4d47144d44d66,0xa2c13413517d9a8b,0xf5e60c2086d13582,0x1b0da28a67b6c660,0xb91b233b6368319e,0x5049220a823000,0x10410497fd263a33,0xf457e825d01fc5f7])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp9u3d2
namespace Cp9u3d1
def R:=k1 B p9u3d1 p9u3d2 140 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d1 i n:=d2 Cp9u3d2.safe ok
theorem a0:Q 0 [0x1a1460426,0x62c2001008048804,0x7012880602012498,0xc30402b79bcddf8,0x5273b179537cb07e,0x53ef4b22f28d7940,0xb9a6fb05d17d9aeb,0xf4d07944d44d66a2,0xc13413517d9a8bf5,0xe6088c10da26b07d,0x69ebfc6697cf798f,0x1995f8d87f19c0f0,0x4d0603fa6c21b15d,0x6890c10613610d82,0x8b841f5e7086c145,0xc20a21b04d68fad1,0xd7baad2b9e730f1b,0xeeab0beab7ff737,0xeefbdf3bdf7ae1b7,0x9efb78e1b4586d16,0x6b77e1b76e1b35b3,0xf5deabd279df2fe3,0x1c37baf74e8bad17,0x3f8b9771ee1c545a,0x2ebc5bfa2ddc5359,0x2dd62a22a38a2b34,0x4519a2dbc54719ce,0xb325b676be8b57c4,0x559b4f68ecfc5146,0x62c6c514566f8b2f,0x598cf119aa7059cf,0x64c663db645b2745,0xbacd7c335badf6c7,0xd16ebb1ec5cd6eb6,0x1ec1cd66b35aff5e,0xebbcd6fb459ad16b,0x9d6fbecd6a7c16bb,0x64c663db6d9119a2,0xb5e559e2838a2282,0x2ac705f62fcd157e,0x2fcd119cb5dd155c,0xb33d1198a8e32cb2,0x8aade5f5ca2ca335,0x5aaf145198b1b145,0x15562aac519ca335,0x4ea7ce38eed7d3f7,0x5d9ef2352ea3fe76,0x350e9fe67d8d3bd8,0xfe633aee9be678cd,0x338cebbfce67a5f4,0xae93fe7f3f9ccff9,0xfcfe7f399e0b05b4,0xc760b05bae82c16e,0xe09a47951fa3745e,0x130513cae5050fa1,0x70507cb5be540e13,0x96596596519ca7fc,0x275bc2779d87cb94,0xfbca9b95372cb29e,0xf3ce77e59466138d,0xca1309aad8675e51,0x9ca3339ebb38ed32,0x9f68bf4184f91d6f,0x37f5bd166dcd7a6c,0xd669ccfde74da6d3,0x69b4dfaccba6d369,0xb31e61cbfa6fd779,0xd37cb8d977f5a6d9,0x64763b6599da0d96,0x4b7e451c4b38a330,0x4378a228228cc17d,0x8a88a3345372a32a,0x228cd14d8a3346a7,0x8d2e5098a3309fae,0x5558a339466ab2be,0x28cc5145198aab14,0x6728cc6655cc663b,0x5e0b29ec98cc73de,0x475328e4fc9b92f2,0x4eab0d8cc363323e,0xab4daad36334dc6c,0x8baad3633a9aac66,0x33198cc87aac8398,0xcc74fc176b36db6d,0xa63c8a328ffc51c4,0x7ba23bc58451ce88,0xdf951c51c5568d4d,0x8688a3345374b471,0x55ca35d87284c67a,0x29bc63728ced71b8,0xd8c794519e31b155,0x78aac519e233d9d7,0x45fcecc76ec9b16e,0x2bc53f2cd7cb0d89,0xf12fcb11f1b4daad,0x3633a9f2d37cb4d8,0x87a9f2c3f8770de3,0x319c6c66abd9d750,0x68331dbb6c1325ca,0x19c506d703946608,0x6e51982fb1651659,0x6594672a6e519ca9,0xb1426c396519cb53,0x94672fae516519aa,0xc2f8a3394662c6c6,0x615e5198aab94662,0xaaf69ee0b09eccf7,0xb76f584707e0de36,0x6b05e09c66fb8d81,0xf8da6c669b19a6e3,0x69b5581719fac663,0x31980f8d80719aaf,0x69182e46cc8eddb6]:=by decide +kernel
theorem a1:R 16 6 (p [0x106a440b,0x21068040a051404a,0x400012800001,0xa6bf7012317d173e,0x8ad748e6fd128e88,0xb72584700020a500,0x402800025000,0x91469a1b90804023,0x9043600f417de02c,0x5cbcaa5e547f2c57,0xc49fca2be507e227,0x9afb06a441b3d0a3,0x81400082940000,0x8000250000082f01,0xdf380a23c3f71ee1,0xd67a8f46e8bcb393,0x71fe29c338379242,0x4986faa484c26120,0xc06984924cc5930c,0x11d30984824a2afb,0xebdf88940aa8e2df,0xf150e89cdbe24bf1,0x1ef8c37b582f0083,0x4021471102a040a0,0x12437d4002441ac,0x4c86882054d35eb,0x851185e8b77453fc,0xacd7a249d11df030,0x4e0d068002500091,0xc8402010080414,0x12800001a0bc7,0x122c9d184e8abf9,0x503a247d111f281f])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=k1 B p9u3d0 p9u3d1 22 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d0 i n:=d2 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x7acaf29c9f8,0xd9ac9723c661b8d9,0xf1b4d8cd36334dc,0x6d36ab1fc6753198,0xcc663b8de338cc66,0xab17c5713c470fc3,0x70bc2707c1703c07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬b9 full b4 (b7.p6 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R:=k1 B p10u2d7 (fun _=>none) 0 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d7 i n:=d2 gh ok
theorem a0:R 0 4 0x143143=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R:=k1 B p10u2d6 p10u2d7 4 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d6 i n:=d2 Cp10u2d7.safe ok
theorem a0:Q 0 [0x50e6,0x6a8607a4a350201c,0xf51ccc0f5180e03,0xa99a41534d34d280]:=by decide +kernel
theorem a1:Q 16 [0x5281f07c03e,0x2da501431100a9a6,0x9249a69241714300,0x179986417240f743,0x2a38198480ee8998]:=by decide +kernel
theorem a2:R 32 5 (p [0x3,0x2c1f03f605da03e])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d6
namespace Cp10u2d5
def R:=k1 B p10u2d5 p10u2d6 37 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d5 i n:=d2 Cp10u2d6.safe ok
theorem a0:Q 0 [0x4030,0x7c060301a0806006,0x300104040e800,0x104040e8092292,0x2924806900030182,0xe0060060060305e1,0x60305c060301a018,0xc06806e80c00d20,0x11207800350b0181,0xe1085a03d00c00c2,0x50b4824094624031,0x2025901dd9100e82,0x80700724060301c]:=by decide +kernel
theorem a1:Q 16 [0x49,0x149101a49248019e,0x7e2f922b89e480c,0x60388060342380f,0xc040048200040011,0x108050b01a14a403,0x180192820dd2452,0x49248061b8402452,0x4030bc04e9200308,0x60308a2030180e0,0xc06820183e03890,0xd03e806124900f2,0x89180348001807c0]:=by decide +kernel
theorem a2:Q 32 [0x2492403480000000,0x6920182e0380301a,0x806924824034914,0x9240348008000040,0x200041fa01008000,0x248a018ee80de924,0x2fa500491486711c,0x24800e06100c0611,0x44060301c01a43f8,0xee057486f4909e82]:=by decide +kernel
theorem a3:Q 48 [0x649f25d9245f8e,0xc64a727c915dd04b,0xb227c903311247e2,0x447743308f243f74,0x2490400029002404,0xe800040208081d0,0x40000009227320,0x3000000c104040e8,0x180410103a000,0xcc4486ee801921d1,0x217ba000032804e8,0x81d000012020740]:=by decide +kernel
theorem a4:Q 64 [0x41110909225129c,0x68924248d27d2412,0xd02420180ed00301,0x97e4924801824924,0xb70180c200024480,0x392d56a0180c0603,0x2fc12492030000c9,0x24924b78580197e4,0x80cb701db807ad01,0xdb80440810422202,0x15a09b491006100,0x11084000500457a4,0x14e07f003257a24,0x9fc48eee80012e00,0x1852006501bd0103,0xa02200003a004100,0x1923e9649033c0ec]:=by decide +kernel
theorem a5:Q 80 [0x21743,0x1a8601ecf6092513,0x89b400c062674399,0x80d00c06030180d1,0x29018070b25475ad,0x2407ad2407ee01e2,0x6d01e01824024924,0xc00c9240609249,0xcb00c99693692032,0xfc0448492d100820,0x1044825209149201,0x4411212214242489,0x2505aa4890910212,0x14486a212122538d,0x1248490410242003]:=by decide +kernel
theorem a6:Q 96 [0x2880089802292,0x2424806102616218,0xf29024ce08a66201,0x4313d00c7110080a,0x189e816848041229,0x226121224944a04a,0x2510492c068971a0,0x200050040985930,0xb2542c20cb10b682,0x820832f20094196,0x10910014742164c2,0xc95693682628e120,0x9224a48944924928,0x9449240689441203]:=by decide +kernel
theorem a7:Q 112 [0x42c06a9430b6d,0xb4073b16da03a1c2,0xe2a181680e0b600f,0x12030ad56a01db6c,0x2c066b9221691ae8,0x285a4120c825240c,0xf010255b699e0301,0xa40301054a090448,0x25204eba120304a2,0x124cc48c4cd4f72,0x868250b5112a1682,0x44aa188208638402]:=by decide +kernel
theorem a8:Q 128 [0x29a7676767fe50,0xb3fd00c069188060,0x3003d9db437c493b,0x3b685fadb4060340,0x340346f92922ad3d,0xc0491de14095b680,0xd207b8ece7491491,0x18492012b6d37e1,0xde3b39e00e00c060,0x90180c5b69be8200,0x802240080004000]:=by decide +kernel
theorem a9:Q 144 [0xb612810000803,0xa404a4e122400c0,0x6028484900180804,0x102428580c060301,0xe0180c90180d2452,0x40385a0922e90492,0x47e16124006100c0,0x61144060344a1fb0,0x2cf71df20f81768c,0xfb676d47f643f02c,0xef17f6ce8ed17d90,0xfd9d39c57c83ec0b,0xb447c83ece9be1fe]:=by decide +kernel
theorem a10:Q 160 [0x4800,0x100004a001004874,0x411109092489480,0x4004004090801008,0x42480220000000,0x41081d0110c847d,0x8ca2f24a1a010f9,0xa02c9f6668638a18,0x41079a02c8f66696,0xa4100900d2406ccf,0xf090480612090084,0x3501020894484803,0x42500416a9224244,0x8485003404a0402]:=by decide +kernel
theorem a11:R 176 2 (p [0x1245244248061048,0x800100800a0088])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u2d5
namespace Cp10u2d4
def R:=k1 B p10u2d4 p10u2d5 178 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d4 i n:=d2 Cp10u2d5.safe ok
theorem a0:Q 0 [0x32,0x900051804a0028c9,0x3300a30a10c8d82c,0xc02a12000080142a,0xaa0c8431405572aa,0xaa00c0f695c08e80,0xfd9805e0202a4ca4,0x2a07b439c3249329,0x23a1ce492090ed1,0x206e894ecc02a07f,0xdc039aaac0a8c4,0x2aac0caa19555555,0x8aaa04ecaa05f204,0xae39ab004ae55555,0x5555ca84ae315556,0x6260ae24b2aa3d85,0x71249ce05558a923,0xb562a6a559555540,0x9c219555d5463a65,0x5559e49729201f44,0xa3520944b1099493,0x2480ba4a26021c92,0x9d48724d2eaaaa41,0x275501f7496403c4,0x749048244a492a,0x4a812253a954805c,0x1ec03d2073555547,0x6954caaac0aaaaaa,0xaab483d803a25574,0x7622a8955d555555,0x55555581544aae80,0xd400040000810c,0x2124005005005094,0xa860021804820,0x900002865200723,0x140a94005196299,0x868142193b059901,0xda880c92082491a1,0x324c0912221cc5a4]:=by decide +kernel
theorem a1:Q 16 [0x2865280037,0x8c0502a505005196,0x299868142193b059,0x8002865200723014,0xa9414014658a661,0xa050864ec166000a,0x1954f70033c00502,0xc39c1440a8ed5660,0xacc555560b05000a,0x194a01c8440a054a,0xa00a1d58a661a05,0x88629d82c140142a,0x7b105020a8601043,0x10c7b010048740,0x7b914144d15084c,0x22131ee4d148e82d,0x8b5b0b150005b58a,0x8b300505b4800282,0xd82f82bac5b10b67,0xb3daa017d457439a,0xaa2b955413d5572a,0xaa255760555741ed,0x55415d657007339a,0xab2b9582aaa6cae5,0x5504f555caa25575,0x1da880c92082400,0xa132cc0912221cc5,0xa491090411554080,0x4563b20002a7b811,0x800873828815560a,0xcb3056550aaa0003,0x5000100002043084,0x9001401401425000,0x2a18008601208024,0x39002180002005,0x194a04800394322,0x4000008000200500,0x54a0480005432240]:=by decide +kernel
theorem a2:Q 32 [0x21a008,0x49001158190198a,0xc0df92481ae19e12,0xcd863a54a680a738,0x2839c14e692aa9cd,0x1cd3311cce70e605,0x32a85fc016e285,0x7c000b0e702aab30,0x5662a2aaac82a47b,0x54053a50e6aaaae2,0xaaaaab04555541ed,0x54a84f80aa39aaaa,0xa0feaab8aaaaaaaa,0x280ca4001ca18,0x28402180012811,0x2000050ca4000050,0x2a50008769986814,0x6642a3282c000080,0x20050054a04800,0x543224049255649,0x25124ca43b44aa80,0x47e0894eab955504,0x96242b832484b843,0xa762412012502592,0x2e58044a355c4a0,0x7b5425c9401cd504,0x8aaa6552714aa555,0x7f002aaaa924ca0,0x8f4a8438156492c5,0x5c5015658a655541,0xfd66554323717551,0x55c00a00a0208800,0x50a84310000801db,0x2803381780385001,0x87200272ac82091,0x58430a7324218828,0x80ee000280ca5000,0xee8600014065200,0x21a180002502240]:=by decide +kernel
theorem a3:Q 48 [0xa001406,0x52800e50c00142b0,0x2180009662029f1d,0xb6240208151051,0xc40a2b1d924c00a1,0x2001dc0140430002,0x4a0448000a001406,0x553d882810014200,0x9080258a58a58a,0x59649258a5565924,0xb205b16715fce81a,0x801000049002a184,0x147402a1d0064920,0xb24928921574b108,0x555548624043129d,0x57247b540b3a50e6,0xaaa9558aaaaaaab0,0x2aaaaa83da4a8af8,0x91cd54054ab2ac1,0x55caaa855d2aae55,0x55400153dc029f05,0x1c010e705102aac1,0x598aaaacc280280c,0xaa04140827e00010,0xff002410000a153,0xd8825e00a8001210,0x484dd50f7543bd2,0x873552a99550ec21,0x554aab1518c55554,0x40547b661ed5090,0x9baa1ce966c2fcf6,0x876a23dc3d802800,0x501954f620978000,0xa151000112c84025,0xc02d8424f888fa43,0xbc476845c43c083a,0x4520ff43bc507b87,0x7873858a6500c708,0x29c27c16d903f00f]:=by decide +kernel
theorem a4:Q 64 [0xa194801c,0x8c0502a50014658a,0x661a058862b41660,0x1c800017710000,0x2043084100140898,0xa032800044d0c,0xca00728009281,0x12000284a0005430,0x284300900480952,0xa2c924b148449120,0x218946ac00412028,0x192412082513aa00,0x508218000501949,0x2df80072860004a0,0x4480050050ca400a,0x39180a054a0140a3,0x2c5330d028428c9d,0x82cc938d24b064a4,0x12092490240251ec,0x5019480039430,0x28410c000940890,0x15552416255c2de2,0xcf13a0be000c8007,0x2800000050054800,0x3219281120249559,0x24b243258a55544a,0x755ca84aa4b0555d,0x5bc57dd0570b949,0x20125a2436592572,0x44a756492c1ac501,0x6f0924b1550c52ab,0x11850aa7595413d5]:=by decide +kernel
theorem a5:Q 80 [0x140,0x280ca5001ca1800,0x500218009281120,0x2a410491,0x6e0430243a02492c,0x532202dac92350aa,0xa02acb14caa86595,0x35559aa2ab80006f,0xd003940002802a40,0x2a180d40032502,0x2400050190050940,0x37e0042000000,0x280ca4001ca180,0x804020128112000,0x7619480000a054b,0x1800a16299868146,0x1421941624932960,0xc6dd0e70496280a9,0x2c40405cb2482499,0x2433d218998e60e6,0x3b4961b7274ec001,0x90c7000019480028,0xc00a940051926601,0x46142191a059a465,0x54819f242fc949d,0x8b0000650035e800,0x50a8010c0004b31,0x17f11d005000a00,0x1406528001a74300,0x14065519f80418,0x74300012cc402de3,0xa016c01401432a8c,0xbc1063c6028161ce,0x828ca8ed5661a31,0x142be2aae55d828b,0x5b9a4800830e2402,0x1105398ec7649a0,0x164c0014329002fe,0x140a9400508769,0x9868140ac854282c]:=by decide +kernel
theorem a6:Q 96 [0x1ff1db23ee87bf12,0x49cd5a612aaacaa4,0x8ed5255543bd5cae,0x5665557555567820,0xc88879c7692c48ef,0xe2439dd000080080,0x12cc4075e3a00a,0x400a0329400,0x44c0c001d8005dc2,0x5022400050940072,0xa10c0049408900,0x1d8039000000560,0xc85208001d86520,0x721d0c81da50021,0x8750ed330d01be10,0xe53b0871d8077101,0xd241202558a9a2,0x32a881ae16560077,0x9348438000940025,0xd8a407a3738209,0x1130039e00480148,0x80048081d005000e,0x384a00310024a004,0x8740002219480012,0x80721d4a00eb210e,0x63b220209040040a,0x2b1d839000a19480,0x147230140a940051,0x96299868142a3276,0xb300005c8800031,0x54800024a04012,0x1d00018a2b510009,0x4002500c28417226]:=by decide +kernel
theorem a7:Q 112 [0x22,0x19480012800a3250,0xcc8432379740b30,0x13b0940000900062,0x86002482045e8224,0xe3094028c4d012,0x800a1200d1850829,0x124995ca1072b249,0x16e9405597299555,0x59908646f2e8155c,0x926521ce490efac9,0x24121da244dd129d,0x9800286520075c72,0xa054a0010ed330,0xd0281590a8505800,0xa032a90f8842e860,0xec0ff8810c0520,0x225988093c7402d8,0x503b0c9038f3c1,0x73c6028161cfc70,0x41465476ab30d188,0xa23f15572aec145a,0xdccaaa92c4ab9924,0x8bc0ec4920b2492,0x892652c421495521,0x89010c4a755c0324,0x4e887c7692c48fbe,0x2443dd0010b80032,0x90007bc400600328,0x83a0207402d800d,0xd400280000005,0x600c841089c92003,0x50ca500e4606fc02,0x506bc0146499804b,0xc6642191a41eec16,0x60050050a8800c00,0x100002598807fc7,0x402d82071da4b12c,0x8efd3992407bc0ec]:=by decide +kernel
theorem a8:Q 128 [0x1432,0x90039180a054a002,0x8cb14cc340a10c9d,0x82cc000ca400e460,0x12800a324cc028c8,0x8432360b324820b2,0x9048408044a3501,0x62d2002800501942,0x22606000010002,0x502240005000a032,0x94007286005010c0,0x94089012410414,0x8244a7648b2800a,0xa20a80002a2200,0x21194104016c01d8,0x640480088028ac81,0x50ed330d0281594a,0x281420a0b12496,0x2991482dac92c532,0x10c564cac5540559,0x5655f1aa2ab800ca,0x1000000004001000,0x65200723003b4a,0x28c933009f8cc8,0x432340b324923511,0x7d3010d649628510,0xab2c562ac18aca9,0xb05572aea500038e,0x38c218041250224,0x4ec32900071c6,0x28152f1c0051938,0xd330d028432760b3,0x2490592494493296,0x210a4aa90c480862,0x53aae00d006a0000,0xac019082113904]:=by decide +kernel
theorem a9:Q 144 [0x143,0x290039180a054a00,0x28cb14cc340a10c9,0xd82cc00143294008,0x630140a800051932,0xb186814018ad3414,0x400438e1080d,0x400000437e000,0x42ee0003000200,0x2077084068000a00,0x140652001dd0c001,0x42a2043000025988,0x33c7402d8000a19,0x4801c8c0502a5001,0x4658a661a050864e,0xc166000652007230,0x940051926601464,0x42191b0598000218,0x1008208002a181,0x20d0001400280ca1,0x11303000008001,0x2811200028005019,0x4a00394300280860,0x4a044800000048,0x20940860487404b1,0x48d4b14924924aa4,0x924ca40240b68000,0x2000080140152812,0x150c890000194,0x80028c0250014649,0x980518508646c166]:=by decide +kernel
theorem a10:Q 160 [0x11d51d4dd487a9a,0x53e6ebc96ca1cd25,0xf21f3cc0d0142452,0xe8687b40549147a4,0x89489fd24b6481ed,0x2000d40c8f6001a8,0x1101a8404c043d88,0x9c76da938ed26d24,0x249c6b171943a24a,0x648152c5c64ee812,0x1071a26f257175c4,0x9fcdd452d93be388,0xa28a29339278b88a,0xb3949b0f67b54137,0x927326780e6aabb1,0x2ae5552475555420,0x7b2612fe55525700,0x939927e399cd5cae,0x240aa8155576255c,0xaaa48eaab00a01ee,0x2bcc56080410487b,0xc2492459c5494ae2,0x26b15364a62a95e4,0x455672202299c124,0x14920946524fa4c0,0x2534c19ba694ae1a,0x4d2626936407b555,0x99e6f007354939ec,0xae555572aa938992,0xd4aa8ad9000289ac,0x562ab3900847e201,0x23748007b8a8b2,0x4144d52bc81a2b04,0x23f54f2041048cbc,0x24501ed554923758,0x87354939e555155,0x560aaaa53cae540a,0xaaab3555559795ca,0x92aa550444242486,0x183a19585a001834,0x801c8c025001464b,0x180518508646c166]:=by decide +kernel
theorem a11:Q 176 [0xf60,0x516c1493da8cf6a9,0x7fe1a164d0d6a1da,0x496be3dda7bc7b24,0x944c2c999aa5de89,0x2e7c7354939e5495,0x59795c4aaaab9525,0x54accedb490a8b43,0x25473356d26664da,0x49cd17b878f2dd0d,0x599aa5de733980b5,0xe59f0b057f095d05,0xca49173839809699,0xb43129d491289c73,0x99d0c95af582a29c,0xd52dfb4939e0ada4,0x9cf5a49cca78e789,0xb4e78e60b5ce659e,0xb0398a0e67339930,0x93994f4c4814e749,0xcf12732c72512737,0x712aab0b3de90b39,0xaa7339e815555cac,0x555572aaaaaaa533,0xdaa495faca9cd524,0xe79525529e5712aa,0xb6ab955491c9552a,0xa153d8855e0208,0x208208129258a085,0x4996962953da082c,0x525565805a4cd044,0xad71200d40262000,0x4b36064308430815,0xb8552c00a00142a7,0xb1041506580a8010,0x2a70020217124008,0x5b82024410b6cb8a,0x840002690abc0015,0x3d882a0cb10abd0c,0x2054e216d041041,0x65e40f6a930b580,0x39aa49cf0555555c,0xaab0525529e57120,0xd54954a795c48d46,0xa8d451f0d1a8e462,0x5b287028c80002c8,0xa5e60e8c31d09084]:=by decide +kernel
theorem a12:Q 192 [0x125a,0x94fb7bac8d451248,0x468e8534fadac96a,0x9089c4ba32c49a4,0x8456e1505b094001,0x2d2cd45984000288,0x7308d1c402000cfc,0x4e40002b04140144,0x140c00002084480b,0x40d40b425000019f,0x80a010005b010261,0x9b8865f0432754f2,0x4542a20b20a00aa,0xa0682099c65e124,0xd54d2094384c2c19,0xb98f8411280140a1,0x84196216d0065e10,0x47b0820820cbc801,0x40d40145a4c41961,0x64e04880317001,0x6c0816bd031f541e,0xc93175a08a9273ca,0xaa5beaaaab2f2b95,0x55582ab05540ba65,0x40a492a94d2b8900,0x51496bc419620a86,0x1042241030f2412,0x9000b5e09aa8281a,0x5210a452232e1314,0x8e800b635499706a,0x51a808ac5459802,0x8157200859e11838,0x892d5648c3c92423,0x742e35b59638a04,0x844e428cb1249638,0x58854f70451a5791,0x20404105a7bc7b91,0x492d8a92488a3849,0xa26b145551155989,0x857f09be08b501,0x5555255c0bdd0270]:=by decide +kernel
theorem a13:Q 208 [0xb6150c414038707b,0x244d4410435f0100,0x85a5bb42c4459808,0x84422284a004bb50,0x22217b80e3892b,0x5244c4124a9882cd,0x20898000e346fe92,0x36981668a490a20c,0x52aa845355670229,0x8ac7eaa42d499681,0x6c4a1a06ee12b525,0x6a24941250b49132,0x5b2d2491358a4a61,0x621abca567009338,0x840a1b7c36785ab0,0xd7cda5668d3158ac,0x16959c5552ef5566,0xaab055566aaaae20,0x5a06a02a1882802d,0x169225a021043570,0x1008021800208014,0x82555105419621,0x57a02aa1065885b4,0x15482a4394aa4c50,0x94ca60555555561,0x3059354af2483492,0x55352bc920b62da3,0x556a65c346a05b40,0x2dac545980281500,0x16c49980e3886a1,0x2221a004a00284a0,0x5210c4b0003528,0x4a0011452281a1,0xc601bcb7b8242196,0x6010c25000104104,0x949249234941245,0xce9144921027d09d,0x441a4fa13a8bb4e5,0x9803900228200860,0x4940801c8252347]:=by decide +kernel
theorem a14:Q 224 [0x60d2007230094,0x5192c601461554,0x32360b300c00c924,0x63674ebc25ddc0f,0x6a9d7ab8039aaac0,0xa8aaaaa9309caec3,0x18955dca8005320,0x2dce46024835828c,0xaab032e605b8a9b3,0x346d553d882a0cb,0x10e9d0c004152104,0x104094803a70a9ee,0x20cb01041208904a,0x5208208208208208,0xaaa22a032c01a83d,0xc2e03779c8c0485c,0x10519556065cc0a5,0xe2aa399574665d24,0xa82492954a815555,0x564552a155559354,0x925ca2841472b249,0x16e9405597295546,0x473e1534646cc2c2,0xe09aaa7912086aea,0x9e408209197848a0,0x1c8442450340a025,0x1464a01814b8a4,0x6468c2ab51cbcb41,0xc382dda016d1bfa8,0x6de016c0a901c82d,0x893301c71256a48e,0x3d53da0924b106ce,0x920a660980121c68,0x16c4a1a06ee91cba,0x48e3c92504a16922,0x64b62a489ac52954,0x4556624024ce2102]:=by decide +kernel
theorem a15:Q 240 [0xf6aa2bab8039,0xaaaecae555555571,0x2abb950050a81050,0x2720601042f08002,0x89000142a7b105,0x272860104300844,0x1120227aa84eaa0f,0xad0e6aa8aaa15261,0x2aa57131518a9895,0x5dca800f70f695e7,0xc89eaa0bad9bb50,0x3dda4825127b775a,0xa00142a7b13943,0xa8810c10022001,0xd7c740488f6da90e,0xedb521fa1b815229,0x217ac5213a0fa0b8,0x1562903f702a3ef3,0xdf4e364f5cede013,0x5804115104642b15,0x881f24880e004424,0xa025001464a005,0x2ec854646f2ecdc9,0xff8cd9fbac735676,0x2d828505073caab6,0xa073b49049cd1cf1,0x3ad3daa0fbd6561c,0xd55155555555554a,0xe2605553e7ca83da,0xa7beb0073556560a,0xaa57120555555555,0x544aaee5553d70a1,0xe79cd50a05555555,0x55559555e72aaaa7,0x8e77e0f676ea920e,0x6aaa4aa155555558,0x15555e5554001200,0x7230094005190ed4,0x340c285464ec1664,0x824aa0024a049041,0x678601128d54929e]:=by decide +kernel
theorem a16:Q 256 [0xc,0x60060348ffb3ae9,0xfb863e26168fe006,0x327d0180c00f675,0xd5676aa3becab2d0,0x252486183a195831,0x7a251bf676d0bfcc,0x5e493e92493e9249,0x24924920346f5964,0xeab505bec4fa4924,0x93e9203467249249,0x4030180c0603d9d7,0x71b710afd8060060,0x3d9d45f0a7d80648,0x19203d9d7515c27,0xf00c00c07b3a7de2,0xcfb00c90032407b3,0xae9ef8afe2492492,0x600d64ea750abaca,0xda493e92493e9249,0x2480d6593aad429f,0xb002854f62721043,0x8441120258a58a,0x4b1596496292ab2c,0x92c8be8ae4ad73a0,0x6a02000495430881,0x5b8543a063daa117,0xd68735545550aaaa,0xaaaa572b02aabb95]:=by decide +kernel
theorem a17:Q 272 [0x1c84424503400940,0x5192806182191a0,0x518f67b54290e673,0x8aaa9aeaab95552b,0x898a8c54c4835554,0x1ed555600e67339e,0x8ae572aaa6baaae5,0x512aaa0002a400a2,0x8e4d012800a32500,0xc050a8c8d9855894,0x871b3a89e26f9968,0x9449249f4901a5f9,0x2892529d459640b4,0x88e849f6249f4924,0x9252dd23c9249250,0xe06030180c07b62,0xbc6dc447f6249f4,0x924901c2c924949f,0x5964ea1da4cfd892,0x49249252be164924,0x92806030180c07b3,0xaee36e298fb00c00,0xc07b3a87e22fb128,0x94bf10b497db3a86,0xe21f8927d44a2493,0xe80c9251296593a9,0xbd07fec96e12bd2,0x1f67509c3df64a70,0x93e92e006030180c,0x7b3aeaa83ea877e,0xdb248f10b487db3a,0x82e1cf898580c2a4,0x9277edd3ff0cfccb]:=by decide +kernel
theorem a18:Q 288 [0x85ccc060301,0xc01ecebaabaab3b2,0xb692492493164ea7,0x532b2b680c00c063,0x675d6717bcce8733,0x180c060301eceba,0xabaab3b2a5de4924,0x937b2494b5e49249,0x20324064fa0301ec,0xebaebb8eccb7ed04,0x826864eceb3ad4f7,0x2400f675d6727780,0xc12032450c07b3ae,0xb3ad018a180c0600,0xc00c07007b3aeaa,0xeaacecada7309eea,0xa77a2539f0073255,0x3982e12a94f2b890,0x2aaaab89252b8948,0x1ed5580399cf4255,0x29e572aaabb12894,0x806480c901eceba2,0xdf8afc0609019200,0x7b3aeb3ad8580c06,0x30180c9d9d75577,0x656d5535c0142a7b,0x8044df002011ed01,0x1200007b912bc81a,0x2a8080f67b989524]:=by decide +kernel
theorem a19:Q 304 [0x1100,0x54300088237cd34,0x7467d99a5a822250,0xc2491230c1d0cec2,0xd0110a8600110467,0x9a68e8cbb334b494,0x49289240682cb275,0x293a17fd80012014,0x9c72301425001464,0xa1a00a285464ecd3,0x2088848491230c1d,0xca745a00a154f78,0x831788a3e8600211,0x45d202208944e404,0x2809ef04d553c81,0xa4542a7900494c62,0xfc229a240b635498,0xbe0d40bc8d422b15,0x16600a434ff08000,0xb60b89de0633540d,0x1c84428ba45720d0,0x290d3fc04a0028c9,0x403050f148c8d186,0x175d4d34d351e514,0xe7375e541cdf5145,0x121a7fc100000700,0x7045aed482d51ded,0xb2b6a41240214247,0x3422431205491286,0x2712092490492092,0x62c8169d4cacada1,0x239aa800968aa189,0x2a48944e2406287,0x330030180180e00f,0x63982d575567656d]:=by decide +kernel
theorem a20:Q 320 [0x16c25002d9aeb01,0x2800a43400028873,0x318804422402402,0x56593a9d4ccb4014,0x25001c8005080002,0x10c804952a24924,0x1208243120218906,0xab901404121c8192,0x482412090434901a,0x221200860250014,0x64a0186086468166,0x390176972030387,0x49611094030c9403,0x142191b32150252,0x490182ec3a06fd61,0x6808050040918303,0x8740ee6067e48249,0xbd924c2492565fb4,0xea656337b5204dec,0x271a4090820842f6,0x2dfedd7706c997da,0x12838c48800b5e0,0x3134fdc746dd99a1,0x93920926f6493092,0x495964ead9ac63f6,0x80c9018262d7a3f8,0x5b3b3b52fc62e925,0xb34b0614bc72b258,0xa4aa02ac9638ecd5,0x551dc6142c46151a,0xa8aae4114822250c,0x2491230c1d0cec2d]:=by decide +kernel
theorem a21:Q 336 [0x1286,0x942d4448c3005867,0x6072ea1691230c1d,0xcec0e3d50c41151,0xc2012fe69a02c87d,0x99a1c3a4a2401300,0x111802c0ec2b3ec,0x2d0159c00908abe0,0x29820800424801,0x6c28022600300581,0xd8747d81bfa08a94,0x309250b848c30058,0x67616a85a448c307,0x433b0b642c453f80,0x99c496f02da9059,0x3b3b6d4db26692b,0xc4033a3b557dad85,0x88a8e0499c4a7836,0xa4163fecedb526df,0x3349f1067476a9fb,0x1b38a180a8e80497,0x9a68e8fbb33435f0,0x150c010453f4123e,0x69a02c79d99a5a05,0xc0014fd0090f34d,0x1d1df66686ae4a25,0x4b2c9d4a6e875f6]:=by decide +kernel
theorem a22:Q 352 [0x411509092830c1,0xd0cac2d049309249,0x59640b4cac7bb401,0x42a7b8828c42af01,0x412089480411509,0x92830c01619585b,0x94a218600b0cac1,0x96898914213012b2,0xc9d4ea669b401425,0xe800628010009,0xc80409492486183,0xa19585a928920492,0xa01022300589d858,0x7585a02210002001,0x2b2c9d56a22f9805,0x87094002bf800240,0x494002240577,0x8a400e460128,0xa324cc030a10c8,0xd82ac001424029b8,0xe46012800a3250d0,0x5142a3276698014,0x25000ade02000412,0x4000280032a9ec40,0x77002a78800c0065,0x4cf12400b600019,0x5573dc1391808738,0x20a32aab30622a63,0xcccc555ca9b05166]:=by decide +kernel
theorem a23:Q 368 [0x88480012,0x800a32500c304323,0x40a3002802882a00,0x544400404400400,0x90042082010404a2,0x64140c0006800240,0xa00589105434048,0x402006212003a301,0x45094030c2a50d00,0x5142193a341400ca,0x1001130000000800,0xa0005003290028e4,0x60054a0028c93300,0xa30a10c8d82cc001,0x8a42e30021ea0200,0x1464a0188aeb906,0x16682a4bd3498162,0x92350a2044921126,0xc156c70271000645,0x2643794050248281,0x6024942b30126926,0xa245175355dcdd45,0x2dd6f1c4514514d2,0x98b88a53ada26246,0x84c1095964ea753,0x34da00a07294003a,0x1009400048640,0x2244260256593a9a,0x699a6d4a001d0000,0x804934e0090c8084,0x849418600b0cac2d]:=by decide +kernel
theorem a24:Q 384 [0x2854f620a832c42a,0xf430010410410409,0x48007b9051354af2,0x68ac08082090f78,0x48a03daa4ccd600e,0x6a9273cac14954a7,0x95c48155555572a4,0x9289411109092186,0xb0cac2d0006520,0x723009400519266,0x146142191b05990,0x4442424861802c32,0xb0b401425001c801,0x90012000088480,0x12800a32500c304,0x32340b3258a58a58,0xa492492a92492410,0x482000c1a400e460,0x12800a3258c028c2,0x8432360b30010400,0x4020a013218904a4,0x91a924894b14924b,0x25b121244a090444,0x2424861802c32b0b,0x400194801c8c0250,0x146499805185086,0x46c1664111090921,0x8600b0cac2d00509,0x4007200402400482]:=by decide +kernel
theorem a25:R 400 12 (p [0x4454801472680940,0x5192806142191b0,0x515d6b0000a2a58c,0x86680800051928,0x6140188aeb1a682,0xa088848490c30743,0x2b0b50d44412430c,0x1d0cab4600200001,0x12c38028500c40,0x24000000000,0x94000012bf802074,0x5094000002002,0xbb81884200000204,0x15dc927d44a2493e,0x9289240696593a96,0x3d033ec000a9ee05,0x8f9c8c0439c14414,0x6555829a00a2c555,0xcabb30a020800800,0x2157801080200d00,0x2406202100110297])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=k1 B p10u2d3 p10u2d4 412 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d3 i n:=d2 Cp10u2d4.safe ok
theorem a0:Q 0 [0x864043815200,0x223004020100a500,0x4600823b0082ca1,0x1a661a0100820fe3,0x382193b01980019,0x128002300025010,0x11804998011814a,0x3083f8008d48193,0xb019800900004000,0x85520c800ee1042,0x1401a70080293202,0x40a010440c924ca4,0x82212082491a8989,0x33aca2364000219,0xee2037c258d210,0xce01008008ac404,0x6808040208ec022b,0x64560be0460b3001,0x182fb1582b8af484,0x5609e92e524a2752,0x94492f426524c92,0x4a09023a25252b01,0x4494ea08934aa92,0x904a24925624120,0x3744c0894ea55242,0x34ca04742a513007,0xe00dd3a9942340a1,0x1a42b40469d42311,0x8ed08d08d96456c8,0xac0bc570a0421181,0x182fb158138add50,0x8d9000cc820900,0xfc104a612c29202,0x2022020004320490,0x7c0b21028040205,0x220201808040201a,0x5190804145c10102,0x380811d30d30d30d,0x3080080298202040,0x40c0000600054000,0x20170840282fb001,0x8545f6200004a00,0x28010000a1280614,0x18a101218202e93,0x89c24384362e0418,0x6184104360e1188e,0x104360e0dc223070,0x8dd84370e43d4101,0x9241049200109956,0x9003a012244411,0x8b48928532924204,0x5646a8524a942159,0x8d3299409a8ba59,0x908410c9da618403,0xd08410dad4c34e49,0x429949003a14408a,0xc8d50a4a140d2842,0xb211a6542cb34b32,0x100a042193b4c34e]:=by decide +kernel
theorem a1:Q 16 [0x921da,0x650a3a89a13f42b1,0x37025eb26508d028,0x148462b11a023590,0x2231da11b2ca1188,0xc769915b22b12702,0x30447d6070ac1046,0x4e88dd15a4c57a49,0xc6456ad3045e910,0xf82d30c107843fe3,0x321a4574c3298603,0x4c301843dc563b15,0xb34c28b32180c21d,0xf48ac560ae2b027a,0x611588e10e7a6184,0x36090c10df4986bc,0x2430cf843643c1bc,0x830c3086c184360,0xe0de0c70bf843608,0x6c1c1b85270e49ba,0x1b76490c6456ad21,0x6f05a65215f34664,0x348ae986034ca619,0x8563b15b34c2cb34,0xb3018429c560c069,0x158af0adda618436,0x4320102a40044,0x60080402014a0008,0xc0105900828b4234,0xcc3402a10080410d,0x8c0e0864ec066000,0x110000000001484,0xf80010812c212400,0x1001000219024813,0xe059081402010291,0x100c04020100d28,0xc84020a2e080811c,0x408e98698698698,0x400400084a000103,0x180000480812,0xe200050436002108,0x2c21b00009000500,0x2500142500c28014,0x1602430425d27138,0x487086c5c0830c30,0x82086c1c2311c208,0x6c1c1b84460e11bb,0x86e1c01a0003000,0x203202500090,0x22060823c25000,0x21901200223004,0x202500046008041,0x45a11a661a014203,0x807800821b18019,0x3b01980008640478,0x1520022300402010,0xa5000460082ca11,0xa661a01423008432,0x7603300010c81248,0x444e12c6008040a4,0x4040301180201a59,0x90c04d64020f6e00,0x660ec84434c34e98,0x1d0105d000080002,0x400528000821,0xc248000143224000,0x2190128040c6008,0x404a02002300402,0xbd4cc34029406100,0xf0011a02064ec066]:=by decide +kernel
theorem a2:Q 32 [0x2050282,0x3b4288cc5c0b2102,0x80050c82ca40020c,0x3cd307028152800a,0x32c5331902843276,0xb3004004320105f,0xe9000bdc60083b6e,0x94008041b18c8469,0x98680542846232ef,0x9080460704327603,0x302e711300020b7d,0x2007232118064201,0x821b0083b6e940,0x1181c8468472100,0x8432760332484699,0x49428b5c408ac8d5,0xa1188e94215908d,0x32a165940c259f4b,0x3210864e88502303,0x9020bb4c34e458ea,0x269211a652d0f057,0xe395908c473b4c82,0xc8ae1408118256eb,0x8f26508d08c462b,0x4215908d08d96456,0xc8ac5dc2118c0e4e,0x8ae115e90c90c645,0x655f4c2a7a61853f,0x94bd251f3436434,0x8ae030d30cc2b1d8,0xad9a5980c22df4c2,0xcb30184a1e91588e,0x9845623849fc5785,0x6ed30c21ba7530c2,0x1ba7438022260004,0x329003918020b201,0x476a10080410d8c,0xe0082c805280c20,0x1181c84699868042,0x193b019800086409,0x213b8164209bc020,0xb20102900105f601,0xd28c840208ee08,0x811c0408e986986,0x434c2090c126725f,0x2578487086c8781b,0x1823b8618411188e,0x1041c3b84460e11b,0xb086e1c093c0a010,0x10ca400e460082c,0xa11a11c061247008,0x40208ed28010082,0xfb4234cc640210c9,0xd80cc9211a23f4a2,0x684688dc11784564,0x2342349428462b40,0x46b21188c81c563b,0x158e38423181c9d0,0x8ac14e88dd15863,0x8af24889d44d08d3,0x2887d0217041eb20,0x5029942348462b40,0x46b0ae1423181c84,0x62320715b22b1bf0,0x864e88dd1585f8af,0x49218c8ad5a6520c,0x1ffa47de686c8691,0x5d32986034c330ac,0x762b660308dbd22b,0xa411588c57856ed3,0xc21ba753a1c0004,0xf78040f38ad5807,0x7e0eb8c010080403,0x5701101185639e2,0xb11c0610d8ac71c5,0x637f01846de0ac57,0x856ec066070235e0,0x8ec69d919f197846,0x3c61c5fc50590477,0x8bbc22de0c208b3,0x8ec57d98436cc224,0xe0be05f086e10a70,0x421902490815784,0xb181a2102912100c,0x8461a86696643013,0x5900c229e2b04198,0x3b4c34e9a1d1d05d]:=by decide +kernel
theorem a3:Q 48 [0x923532924,0x5722249245734a08,0xac924575cd316641,0x2d2210c9d45d0892,0xc36b238234e50a50,0xa65250a4671022b2,0x3542952a110ac846,0x9950b2ca061e37a5,0x99080508c2193b4c,0x2a110821b5a1d4c3,0x4e00814000865200,0x7230041640208ed4,0x20100821b181c010,0xa5000464234cc34,0x210c9d80cc92853,0x2928522f88115d64,0x6a85250a06942159,0x8d334b32100a118,0x4327698698568753,0xd38000814023b69,0x39180201008052,0x8002321180402086,0xd08d08e1a010864e,0xc066921b1915ab4c,0x305a6227d321b0da,0x4574c301a6194c15,0x8ec56cd30b2cc04d,0x45d30a34c301a456,0x2b15d30c21ba61a6,0x1a61028207619480,0x1c8c0105900a5210,0x1181c0105900828,0x8ea15e1e2343f108,0x403086c60721da6,0x61a010864ec06613,0xb06761989b284622,0x721113086fade85e,0x30b80a081d865200,0xe3c7230640ed2801,0xc643b4cc340d784,0x327610e6001fb827,0xde9000844d33f180,0x2010080528002321,0x1a11c84028468460,0x10230509c6170432,0x76033041f0505c44,0xd207a89c840f7832,0xf4073ff001fb827d,0xe9000cbc60706416,0xfa5002671911fa66,0x32079c2193b037e6,0x490ed328f7f97c1c,0x39bf84564ca1da4a,0x142315a04beb21da,0x21f6594231d8ed02,0xcb22b645633e109f,0x8c0ef93a21158234,0x393a2374569315e4,0xa89a1d823b4cc4d,0x910a898e75bcf9d6,0x17248769947bfcbe,0xddc72b2650ed2d0,0xf2af4095d65131d8,0xed32ab2a8cb84327,0x626eaa1aeae00421,0x9021b7c309630344,0x205224201908c350,0xcd2cc86026b20184,0xf5e0ae4204730769,0x869d21843634381e,0x78278e22607608ec,0x323dec9df9db9d7c,0x4e1d39cf9cb8c2e0,0xe3c0ec11d864e1c,0xdfcdde1b7c30cdc6,0x70640ee15fc2a71,0x8631178ec85d986,0x81df18f187826e0d,0xf80fdd8431170cf9,0x8003b34761902406,0x1e69838640ec0a44,0x2771cc841b381d86,0x69660bf835f65982,0x12c01bc844acd5cd,0x3e910fa42be4349a,0x3f3ca267e65eca3c,0x92ccdcbdf947928f,0xe4961be72241e3ee,0x3ae65f992589792f,0x22e993ba4b0d98fe]:=by decide +kernel
theorem a4:Q 64 [0x340,0x22000000032016,0xc06600c80204f808,0x890800841095c820,0x310c84472900004,0x472940011824f8e5,0x28066522110092c3,0x632382193a8ba019,0x802002190084af48,0x88c0100a500201,0x18020b201078fd08,0xd330d00a8508e420,0x100821b181c10c9d,0x80cc010280010ca4,0xe460082c80411d,0xa840201043630380,0x2014a0008c846998,0x68042193b0198000,0x86402129d20024f8,0xc010080402940011,0x908d330d00a8508e,0x4201181c10c9d80c,0xc00040a011934801,0xc8c0100804029400,0x11908c0201043684,0x68470d0084327603,0x300010c8040a2b56,0x497800201008060,0xae02200082c80414,0x58ac762b6602cc84,0x30184360182b158,0xae03014942994942,0xa262045646a85250,0xa0694215908d32a1,0x65940c393a599085,0x8c9d10a04607276,0x1769869c00043212,0x3c0a900111802010,0x80528002300411d,0x80416508d330d008,0x41487181c10c9d8,0xcc94291a9250842,0xd290958592490882,0x4820924685a93004,0x4a0438b48942924a,0x1085a5208a50a082,0xc920824932176d58,0x22500178b489249,0xad6492496493290,0x8d265265271922b0,0x92189021481110c4,0xa75049e58079250a,0x65212108ac8d50a4,0xa140d2842b21da65,0x42cb28187b74b321,0x10a11843274434c2,0x118436b43a9869c0,0x5051fc0a05047611,0x1594230281414771,0x85c0014329003918,0xa054a0028cb14cc,0x340a10c9d82cd242,0xa486265294c210b0,0x23789a490c15ca61,0x1298269209012cc2,0x4d13524444f833b2,0x10e4d210e01a8010,0x34000208001900b6,0xcd28330041095880,0x3e8222428434d229]:=by decide +kernel
theorem a5:Q 80 [0x2,0x4944d250a1024924,0x81a5085254a18148,0x562311903a023429,0x4eb34c3480080010,0x19012800440c0022,0x3000004c806a12,0x2f85201c89008206,0x421224578200a3b1,0xd924c00043205320,0x1640c60080409202,0x2023004034fb1980,0x9ac806480c201e20,0x23414ea5d80cc0e0,0x100101,0x2800480001030491,0xe128000010c80900,0x111802010084a000,0x8c0100a11a661a01,0x40880c201e002304,0x3276033000320240,0x46000212800230,0xa4cc0302840614,0x87001182193b0198,0x400080c8008484,0x4009ae860002001,0x58810c0001003525,0x98838c44cf1086b3,0xa072245100228208,0x2482011209181113,0x14563b00326801,0x9300010c8028ad58,0x3180020100882b80,0x880020b20115fa2b,0x66026b20180b3040,0x610ef10100c02b15,0xc060200203200200,0xa84004ad0c000000,0x800020190354a040,0x21a191200008001,0x54a00110010021,0x8000201903269408,0x12e86448000043,0x2900084460080402,0x14a0008c0105900,0x839343b4cc3402a1,0x4231080403086c60,0x704327603301414c,0x70281411d8445650,0x8c0a05052fc61700,0x50ca400e4602815,0x2800a32c5330d028,0x432760b3249242b5,0x9249259265271a49,0x9484610248ad24a1,0x814127964862404,0x3129d01e00100020,0x3200200a90096e86,0x200040ac40860,0x100c81a92cc41,0x25e0108686ce81c8]:=by decide +kernel
theorem a6:Q 96 [0x88,0x4df0000013b80,0x40961082000812,0xb000040340400025,0x6060006500880000,0x1280226f09400004,0x94000206001006,0x100113384200928,0xb24928521120912f,0xac89010c4a756002,0x4010324824104,0x912baca235400021,0x300002032020b5,0x9c00110300000940,0x112784a00010010c,0x8090011180201012,0x8002300402bd4cc3,0x4029406124700118,0x193b01980200219,0x120022300402025,0x46008057a9986,0x805080c248e00230,0x4327603300080010,0x19012800450c0020,0x4300100354a0112,0x9c021a4480000004,0x240449f092810c0,0x9088000043200a90,0x111802010084a00,0x8c0105900a11a66,0x1a01420308078008,0xc0e0864ec0664bd4,0x924a264a41209249,0x488fd0240252a00,0x80c80900022060,0x10801800004a008,0x8dc2500000340088,0x400404800,0x301804a00889c250,0x492090410c9250a,0x662443eb28819024,0x5248041002043059,0x24c849107aca2754]:=by decide +kernel
theorem a7:Q 112 [0x4320240044600804,0x4a0008c0100af53,0x30d00a10184c5c00,0x460064ec06600000,0x2444000068008090,0x25000118784,0x20740001a6808d10,0x2500002500c0a,0x11134c1c00004888,0x2000406404a001,0x1030000200180000,0x4a008bfc25000000,0x8400082e6003,0x45ee10811000000,0x2194801c8c000402,0x8400118020142018,0x64ca3632010188c4,0x65de042b40660004,0xe740220000100101,0x2000040c01a00180,0x4a008b9c25000010,0xd00100250000273,0x800042000008b7c0,0x1000201a021001,0x2b43000001001003,0x54a0112bc021a448,0x432024004460,0x804021280023004,0x2bd4cc340284061,0xf001180193b019,0x8000101901200044,0xc00400000012802,0x2d70940000686404,0x8000020101206000,0x8008057a99868046,0x5080c259e002001,0x940624932144d044,0x491a80202081010,0x42c920920992624,0x58eb21a48000c809,0x11800404a0008,0xc024cc0302840612,0xb7001180193a0198,0x40008068084006,0xa381800040000002,0x640350919c2900e4,0x10c8090011180,0x201012808008c010,0xaf5330d00a10184,0x3c00460064ec066]:=by decide +kernel
theorem a8:Q 128 [0xd0025,0x34d0004a000800,0x148004605080c27d,0xe000029000086404,0x80088c0100809400,0x1180201051684699,0x86805080c298e002,0x86c60064ec06600,0x219008480088c01,0x80425000460080,0x4145a11a661a0142,0x30807800821b182,0x193b019800190120,0x223000109400118,0x5266018542030a,0x5f8008c00c9d80cc,0x924ca49142045649,0x24b9a50056492291,0xa62cca4034513e74,0x1582193a8ba01a7,0x2499411092412082,0x491a89891efaca27,0x6400021902990481,0x8c01008124101180,0x201a7d8cc34020a2,0xe080c28fe2023414,0xea5d8082fb980008,0x640a64044818c010,0x812404404600806,0x9f6330d00828b920,0x308078808d053a97,0x6020bee60006404a,0x88c00094040046,0x1266004615080c2,0x8ee0023003276033,0x403404a0,0x25606001a026f80,0x1280236709400004,0x94002200200c00,0x250046be128000,0x8801100000001540,0x3201ab8000520800,0x343202400443a190,0x6809400960d0c8d5,0x7a9986835092b959,0xa7804b0880114ec2,0x5c7400004a00004a,0x18d011480d46472,0x13134cfc00005888,0x277801280034000,0x4a008cbc2103a00,0x310c80900000940,0x1106809401d65088,0xa264e0221100231d]:=by decide +kernel
theorem a9:Q 144 [0x175354,0x3cdd452de388a28a,0x29a5317114dd9d74,0x3d9d8376a46a48d,0x4912490924924946,0x86183a1919616a49,0x130d0b9491a85102,0x46ac4924224d24d0,0x2ac413b22e843b3b,0x6c4bb5249468d5a9,0x248492c50a090892,0x4a616249a49a0558,0x827605d04760a83e,0xc0da0d0c8002400c,0x4004164020100af5,0x330d008051012800,0x20142030a2380080,0x280c00000865200,0x723000100a000046,0x80508002326508,0xe32011588c4687e0,0x42b4066001a02100,0x20024370840,0x1901200223006,0x8094001180499806,0x35092b95a178008c,0xc9d00cc0000119,0x34801c8c00040294,0x118020142030a7,0xf8008cbd42386804,0x193b0198000023b,0x69400863000100a0,0x4600805020a7b,0x880023211a361a01,0x42b4d010128004,0xef00d00600000250,0x483e12800027619,0x12002778c010080,0x9787c0011802015e,0xa661a0142030a0b8,0x8c00c9d80cc924,0x14492512493297a1,0x249282481eb2189,0x10c4a769c01a003,0x400000005500c808,0xe00010425720800,0x3432024000025000,0x4601280665088a27,0xfe00230032751740,0x33013b0025000000,0x90001a060000064d,0x20076c008fdc2500]:=by decide +kernel
theorem a10:Q 160 [0x66f043000a6404,0x333ce46a5260180c,0x368d4145c0610d8c,0xe008324046b011a,0x915c0408e602380d,0x26d381b197e10e4a,0x595e98c9f49b191e,0x9e6615b1fc069861,0xb6020a2e98610dcc,0xea6530a4e986034,0xc33522b5dfa6115b,0x2c57a0349b49b0a2,0xe9d0ea4d04860b1b,0xa4d8be121b13c21b,0x21e06c60c30c3a3e,0xa2d26baf082cb87,0x2c3f0a4cd70e49b,0xa0e45d3480d501aa,0xc2e0349d24301db4,0xb0780d1570ae901d,0x20386984076d2680,0xd274e15ae3a4c576,0x8ad962bc2b55701d,0xa0349a4d9603c93c,0x374076c3680d260,0xb2c07a1c034982fb,0x15b03fc390d55ff1,0x5aa2b5f754576e6d,0x7bf85d79d5c2b045,0x608ac562b15aef8a,0xed15b2c56bae2bc2,0xbb61b456cb52f658,0xaf2e7e15ba0ba2b5,0xc7498aed15b2c578,0x56a9e2bb456cb15e,0x15ba00042df802b5,0x60216de2d78c0100,0x8105701023808c2b,0x498ad4be6870ac57,0x18437301182fb80,0x8ad962bc1d92415a,0xb4c3169e959f9a98,0x62cbc948ae986034,0xc33530c04562ba61,0xf6d80c04d45d308a,0xd962bd01a6115ac7,0xc04165825b2dac3f,0x23abf8b846aef0ab,0x7825b56706e77355,0xf07422304106d061,0xb9ec0ba0db955d53,0xc1b446fb061a6901,0xaaa92d55475526aa,0xa93a54fd55375700,0xe9018348203a6101,0xa4e9340693a70ac1,0x15a9780d262b01a4,0xc56cb15ea615724f,0x2a938436ae55d85d,0xa6901aaaa4d5551a,0x549d525ab9586951,0xf01d203a6101db4c,0x20349d38070d2080,0xd262b01da2b658af,0x53080e115a8baa8f,0xb6aa935527e9ad54,0x9a4cd691a9235244,0x9242492492086183,0xa191961680284a00,0x541460041040018,0x60e8646968c051aa,0x3528e1a35028d404,0xa1a004000212109b,0x6cebb1367621da92,0xc528d2249090a854,0x8121126925302ac4,0x93490813b02e83ea,0xe0f6f606d0008980,0x9001118001280023,0x94300230284061,0x5070011a90324603,0x3018842003100041,0x43c0c3074322d586]:=by decide +kernel
theorem a11:Q 176 [0xd45,0x758d49c495181099,0xa9a2082071cd4451,0x930f726db3aec4d9,0xd951d97212493353,0x558b326130982aa6,0xc249dd92692aaaa8,0xaaec8ba27eca2eec,0x9365c8b38a9295c4,0x4d62a6c8aa579115,0x59c550114ce3bbc1,0xb6ceba26ecbaeed4,0xa9fa4928d1ab5249,0x9258a1412112494,0xc2c49349340ab154,0x9d817411d82effb0,0x3692493a92a32492,0x7764ab3324524524,0x924929aa53249299,0x2aaaa93b3aebae88,0xd9d94bd972124931,0x4649b1584c261305,0x54a70924a6aaaa8a,0xaeceba231dbaeec9,0x365c251ed5777912,0x39aa95c5524a6aaa,0x69295c55555550d9,0xd7456ede2b12775d,0xd856cb00821d2930,0x4396c368d486cb84,0x381bb38c2e028205,0x321a0b6436f79cc0,0xda9c6024968d610c,0x6a581e5a197302dc,0x369369c0d0075f82,0x3a6021bbc16e788,0x9ad3e3000100ca60,0x20d808c0315c0408,0xe602301a4e986030,0xda0460dce6870118,0x3738080d9603c1d0,0xebe086c10d5499ed,0x7fe5b0da196b7ecb,0x8eaee9ee8e30b801,0xd7e09ee172d0dbf1,0xa5c60232bcb432e3,0x1b8caab2d0cb982b,0xbcb5565ab83b4d20,0x33dd2e5e9356da5b,0x5d26d9eaa25368f5,0x700e901d20386984,0x76d2680d274e018,0xad7dc0693158203b,0x456cb15ea6156d57,0xd49b2d5c93cabaad,0xb0daaa4c17daba1c,0xaba0bb018435413d,0xaffaa6c36cd551d9,0x6af2e7ee6f30ba4a,0x6174b97a4e936363,0xd3ccd4ca6327d36c,0xd6962f995617555b,0x5565aba2b7aa6aa6,0xab953410c10d8218,0x42dfd2938a8f087,0x372700860114a4e,0x421c21b843181c04,0x90860b70863539b8,0x430b6f302dc21d2a,0x7f4e0e96dc7edb4b,0x6cb717b5c3d96e0f,0x6b7fb2c86cef696c,0xb6deeddedcedbeda,0xed9ed8e436772ddc,0xf966721b2390d89c,0xb6c1ebdeb4e5b567,0x527e6481c362a53a,0x5547db610e10cddd,0x7929a69b6734c0e7,0x34c308603e17a6d8,0xcba567e10e98635f,0xaa8aacb5497096ac,0x2ab5bc2190dabf9e,0x5a9d169f69745a3f,0x925f0c86cee4be51,0xe607c92c37ce4579,0xe06b5e4bcd0ecfe4,0xb53725e45d21e677]:=by decide +kernel
theorem a12:Q 192 [0x2c5,0x250de92b0ce142fe,0x30ae90a9039aaa94,0xd5546282b8ec0ba0,0xda08b7ec0ebfc24f,0x6aa84f901cd55552,0x9aaaa555542d9d74,0x5700e2b167db615b,0x2e4249266a49b355,0x984c24582ab0926,0xbc9349c55552a6a,0x155c7645d1cf1ded,0xb24ed47b5495611d,0x254939aaaaa53555,0x57675d75d15bff8a,0xc57f615b2e127b55,0x41fc8a839aa4aa49,0x4d55555550b675d1,0x5bd78ac71f6d856c,0xb47b249560dd2249,0x39aa4ac4954a6a8c,0x5554982f25555557,0x675d75d15bd38ac6,0xff615b2d24962953,0xd8504e9240e6314a,0xaaaaa15d81741b41,0x1b7d81d58001103e,0xad58205e4078c0,0x1008105701101185,0x700e2b7ff158ae03,0x81182fb82b15e15,0xbb303817f705fbdf,0x9df7e17d77cf7c77,0xbf17020c2f6f0da0,0xc21b073d7bd3c36b,0x20837366176f79fc,0xf2eec3ad00509400,0xa85ec0082080186,0xe8646968c051aa3,0x55ee1a350282d81a,0xa354340142000109,0x84db675d1576762,0x1da124480913154b,0x9448430743a19185,0x768c92c55ed22490,0x90a8548121126925,0x302ac4934902a0ae,0xc0ba0bc78229fb03,0x6924a84aa4c4a128,0x925126c829249b14,0x8280b2750ed3c3a7,0x5601b2c98b388934,0x92546492b324954a,0x64924a2494892512,0xa3249016593a994e,0xacab2d24898685ca,0x48d4288123562492,0x11269268156289d9,0x17451d947f7b12ed]:=by decide +kernel
theorem a13:Q 208 [0x50a9ee0002011e,0xd004cd347633b4b6,0x487800f7228289ac,0x550101ecf714db67,0x5d559d95b5590705,0xb16b63558a50f868,0xd40a0b6016d62a2c,0xc01420001247c282,0x7136d9d747fd9d88,0x769ecf6a8521cd58,0xaab22eaaaaa25536,0x2a315052463b3ae8,0xac77b6c2bb4571ee,0xf6aaaa47c0399cd,0x5262aaab22eaaa89,0xd9d75d7456cec2bb,0x4571de090c190f49,0xc83c24381c7f8b81,0x618610610d83a3d,0xe3be107561b871ae,0x149a4f02ec21b0d8,0x5885aa58a55218a4,0x822545380a1280c3,0x743fb81afd832c0,0x4b1800c710281500,0x46ac61a05028e4,0x5adc24213605d063,0x9c11dec0da962953,0xda58a252449280c3,0x7440f81a7d832d5,0xec5adad4934951a4,0x8d44921240910de8,0x924204edb3ae8f7b,0x3b2dfb2d2c5258a5,0x7b54f686292c5244,0xa4892501860e87ef,0x3cfb065c2637d58,0x9f5625e407354954,0x9ddaa49a89c55552,0xaaaa15453d9d7456,0xfce2b19fdb615b2d,0x208524f6a347b07b,0x4c6fab11e066e19,0xcf73524f67b9b6ce,0xbaabefaa32fb2acb,0x4b1410a95ed2c52a,0x7b416292a8008993,0x3413bb8c30743eb8,0x18fd82db931ae538,0xcf2497194eb64931,0x8e538bf262de2bc9,0x2629c9c4a6492532,0x627e25e23c9c4924,0x950ff09f08f07f06,0xfb6cebb02ef9e3be,0x30fb443a04e6e1fc,0x2a28429cd5877473,0x18a01554e70e6494,0xce673873d9d75d74,0x56f6e2b177d856cb]:=by decide +kernel
theorem a14:Q 224 [0x261b09,0x24951aa4924924a2,0x4124927b2425964e,0xa23f59656d0212a3,0x414604266a102440,0xe380f67b536d9d76,0x263bd985ed028d51,0xa943e1a35028d404,0x6a86801000084842,0x6db3ae91bb3b10ed,0x9269e2a492228e12,0x689ac5551155988a,0x81249e41fc116bb6,0xceba45e3bdb6a583,0xc924124824504927,0x3048a49253249249,0x24a68e609262c9d5,0x33e9d4cac2bb413a,0x8275249299249253,0x2552492413a924cb,0x780482498b2c9d4e,0xa656607b40d52d60,0xd402d8140a800023,0x5630d028140b0908,0x4d9d779fd913b3b1,0xed25462bac9d4f6,0x292a324924926f64,0xaa1924924eee55c9,0x254649ecf689db67,0x5d89b3b2ffda4933,0x2e4a27124951924e,0xec954944ea493094,0x8904924acb2753a9,0x9595b4924926f649,0x2a672ce492492492,0x53549549dd925325,0x5552bb3aebae90fb,0x3b2fbda1239aa024,0x4c55014945349128,0x9183a1d0c8c2bb44,0xc7ccce730e48545a,0x192a399ab2fe4ccc,0x9977265bc76f96e8,0x6accd596739aa067,0xfca7899c93c837db,0x675d75d217676cda,0xf7939de4924924ee,0xc92567f93894eb64,0x925329caf9273249,0x44a649249cc93992,0x53399cf675d75d75,0xd11b2bbf69cc4aba,0xb29ea51d593f00e6,0x4ab0954a6ac14954,0xa6aaaaaa4928954a,0x7b3aebae8ad9d857,0x68ae4dc1ed553300,0xe6a924aa53555555,0x24944ecebaeba2b6,0x7615da2b92f24924,0x9519249253254939,0x24925324924a6a92,0xa92535645d54aece,0xbaeba23207d971ed]:=by decide +kernel
theorem a15:Q 240 [0x28d51a9470d1a814,0x6a0509434005b400,0xe40848426db3ae96,0xbb3b10ed496a9469,0x124848558ac5024a,0x61126925302ac493,0x4902a04ec0ba0ba0,0x967ec0da06b09a37,0x81c7ad17a144e050,0x2c349c61a1c62ec7,0xa140b04104273be4,0x43a9aedcfedd74b1,0xd9d997ed240a86a4,0x8144249ddc249268,0xdd1309249a1f4112,0x4924acb2753a9959,0x95ed4e3c763d271a,0x2813bb09c69c6e3a,0x2f49024225468208,0x219bdb675d75dd0f,0x6593ed0050350050,0x732620e30289c091,0x942e002d81067fc,0x3f89a68ec74afd99,0xa323924924d0f926,0x93a924a8d50b924e,0xa4e248a492a92492,0x5329cafaaac3b926,0x925316b6a8aa8a89,0x29eceba239d88e83,0xf663fb40142b2af1,0x86f10542f600410,0xa07410448244ebcd,0x347633b4b64e7c02,0x812af04d54144d64,0x542127fc09219e13,0x149aedb3ae957b3b,0x536d338e0b6354a1,0xbe0d46a1158a8b30,0x505b400929e14f3,0x885bdb675d2a7676,0x21cdf82d8b5b1aac,0x55ee1a350282d82d,0x8a0b6b1540f16627,0xfc0a0b6800049470,0xa17c4db675d29f67,0x621da2d6cb78cfba,0xce7bc52de388a28a,0x2ace4fc5c615c559,0xeceba52ecec1bb52,0x58abda449214f3a1,0x562b140908934929,0x8156249205415d81,0x7419df04a1f606d1,0x753675cdd452de38,0x8a28a294ca62e229,0xbb3ae93fb2eba1bb,0x410d90c19cf49ce3,0xc2439bf81cdbf0e6,0xbc5c0830c30828b0,0x5c21b05a4e4de107,0x5fe1c0dce1499ad2,0x78d781761c1b4054,0x3540510909249209,0x2030c1d0e86560cb]:=by decide +kernel
theorem a16:Q 256 [0x205b4af6816c,0x4a1a05b49567a4ab,0x1d124a4a16822461,0x860e86760dbf255f,0xcab7249135929858,0x951f15024ce289f8,0x16db3ae9c3b3b6d4,0xb6bcaaf954f0b565,0x4f9b4c562b055567,0x155659d559aaaab1,0x2eaaab354557675d,0x37f676d926d9e06a,0x6a02a1802802a5c,0x1ec9135020951e22,0x223e69a68e9bbb3,0x346c705b09400250,0x2000144398550e26,0xdb3ae9b7b3b434fe,0x9628924249629248,0x9109a77086183a19,0x14deb0b46a2d6c6a,0xb14a1f0d1a8146a1,0x11423540016d2000,0x848426db3ae97fb3,0xb10ed249909a6122,0x1249289935048b26,0xaac242593a9954ce,0xb2c03b62c5226234,0x4d44904244109802,0x8e05964ea6552fad,0x4da296dc6a3d69dc,0x52de388a28a294ca,0x62e22acf675d75d2,0xef64376821b21834,0xdf4cf4bf090e074a,0xe2e0411db4e18610,0x436086da62311c20,0x83877088c1c6bc0b,0xb086e1c06a9523c1,0xa8147e0502a35630,0xd028140a8d000109,0x84db9a4f75d2e71,0xdeccdf6a58a1aa58,0x884849523a489412,0x406183a1d05beb0b,0x40c40d40c4250014,0x7e028040016c0409,0x1860e8740ee60cce,0x8d49244c089411a4,0x92109a8409d81741,0xdb705a7b03680282,0x4910541470001124,0x8412cb27532b2d2d]:=by decide +kernel
theorem a17:Q 272 [0x1,0x9bda1a8d44250a8,0xf82071c1352646fa,0x9b6ceba7becece5f,0x6c8492a1a4c24d84,0xc56124924aaaa24d,0x4aec8bbcbecedb24,0xed00509400201040,0x91860e8646968b17,0x4962943d1a89242a,0x8742a152048449a4,0x94c0ab124902a0ae,0xc0ba0d8f827afb03,0x683c8362e8f3090e,0x9fc364b7276d820a,0x30c20c21b072331f,0x830e06e70a4c978,0x1761c1b58aaff8b3,0x15de016d56ba955e,0x16c5480e416c499,0x851ae26db10c1679,0xecec4371f14b75ba,0xe7acfabfa9714b78,0xe228ba5e28b34f30,0xe2e319e2acf60d82,0xcf1d9d8376a58a4a,0xbdd53da492c4553a,0x829992a31e00487,0x18c30740ec587ec1,0xc5d24ab1d1a8b756,0xe7b09258a141cc25,0x5597f08a78c5faa6,0xaa281514c5ad8576,0x5d04760d83ec0da,0x816c4a1a55fe92af,0x72494a1682246186,0xe86760e1f22ce2a,0x489aca551155988a,0x81267145bc0b6d9d,0x74efd9db6a5c1e42,0x49266a49b3550984,0xc24582ab09265dc9,0x349c55552a6a155c,0x7645d3b7676d9276,0x805b0a86057783d9,0x226a20953e22022b,0xe69a68e9d7b3346f,0xf05b2dd6c2c44598,0x88a022284a04000,0x8892de145389b6ce,0xba71ecec436f74ab,0x9d244c492a620822,0x600038c6183a0762,0xb7f60ddeab5d246d,0x3124851062955422,0x9aab38054530aec0,0xba08ec1e97d816e7]:=by decide +kernel
theorem a18:Q 288 [0x4a092461212,0x430c307432b0b498,0x6c24951aa4924924,0xa04924a2425964ea,0x656595b64249266a,0x49b3550984c24582,0xab09277649a4e2aa,0xa8959a14937645d4,0xf676d927692adfd,0x24926ddc9249519,0xec92612492b2cb27,0x532b1eed0050a9ed,0x518082090448266,0x9a3b19da5b2dbd2b,0x67449295afa24941,0x4692186183a19583,0x2d01442424923494,0x1204936ae10c3074,0x5a786561685a85aa,0x568e894121a88484,0x924861860e865616,0xa567e89242489812,0x491248449222b371,0x860e83f7165eb0b5,0x7a8924246a249092,0x48449210a09db67,0x5dc59dbafed46a26,0x46ac5242044c089,0x8110c13b02e827de,0xaef606d261b0924,0x9bdaa4924924930b,0x4924a2425964ea6,0x5658f76c24924956,0x40492493bb549249,0x2493490964eafda6,0x5658576a4b54a1e8,0xd449212150a90242,0x24d24a6055892692,0x1027605d07f60b3b,0x36a497a8d5a9302,0x491a851022493422,0x4d828150a09d8174,0x11d8364fb036a1a9,0x24a8c91a8266a4c2,0x52257a4824984924,0x92b2cb27532b42ed]:=by decide +kernel
theorem a19:Q 304 [0x248aaaac,0x320a4ab0c54d4aa3,0x26a55a6131494ca6,0x5315562aae8aaa49,0x2895557410c1b41a,0x10a3a6d86c21c21,0xb05b16d90a2010c0,0x22949c84384360b7,0x210081242182dc21,0x8a7370860b7016e1,0xc73488e90d2451a,0x9629238f0d720590,0xa49245734a08ac92,0x81ae69832be704b4,0x885464e84496eadc,0xe9a18a8ac56a939b,0x5a4158ac576922bc,0x2b56115c06d56124,0x56f3cae26022b018,0xac5768af0ac562b2,0x4944ba2b756a943d,0x25ea24909622d6d6,0x249a494c0ab1469a,0x8121124815027606,0xf7c1741447d81b5c,0x6e3479d6d5c5e51c,0x75298b88a5315117,0xc7b3aebaea1fb363,0xb41e4161b46d3d1e,0x612192dde1836305,0x1861d1f061c0b466,0x7e1061c0dce14497,0x8d781761c886c2d4,0x9412490410254000,0xc30744ec5ebac2d5,0x8a4ad1d1ab52490b,0x14b158a141211249,0x4c2c49349140a850,0x4ec0ba0cec1bcfd8,0x1b4000a70521c001,0x220a054092609210,0xc0bb3ae88ed118ec,0x4778fb625be5c643,0xb372196f1c451451,0x4a653171218bb3ae,0xdced4271dec00c41,0x4800422299f80010,0xa5000464a0181c9,0x15c80408c1bc7086,0x4ec041bbf5b9e41b,0x2f65768f30d6ff4b,0x92cffd760828f308,0x2086c1c888e1041c,0xcc2f0e0e45d84377,0x6f75e8e491848492,0x492409092049374e,0x10c30745cf865616,0x926936ee0556be92,0xf4d24909204dcb84,0x49210276dae3c168,0x3ececebf68bad9fd,0xc39ba8a5bc71145d,0x2f1453665c5c4559,0xec1b05a0bb3b06ed]:=by decide +kernel
theorem a20:Q 320 [0x4962943d1a89242,0x42a152048449a494,0xc0ab12490813b02e,0xec0f6f606d175370,0x3cdd452de388a28a,0x29a5317114dd8360,0xb47f6760dda924a3,0x46ad492424962850,0x484492530b124d24,0x502a1413b02e823b,0x705f606d4354114,0x11109092c0f4928d,0x1292186183a19585,0xa00a09244150d600,0x4020480b2c9d4c,0xacb71e5a3515d635,0x588d61a35028d422,0x284a000b68000424,0x2136d9d7519d9d88,0x7680311aa5000051,0x8a440004340a0502,0xc24213605d0771c1,0xe37d81b501504501,0x4424249248218618,0x3a19585a00a09260,0x2011201202cb27,0x532b2c07968d45ad,0x8d562943e1a35028,0xd4046a8004000212,0x109b6ceba8becec4,0x3b41218380e9389c,0x24381dff8b810618,0x610410d838462384,0x10d838d7088c1c0b,0xb086c1c0258c0062,0x502a00008d58c34,0xa0502c24213605d,0xd811dec0da80a12c,0x5046121258a49225,0xc307461db585a96,0x210a9628624a092a,0x812112816c940944,0x8c30745fb844fd86,0x92415ab4c305a65f,0xbd28cd2522ba6180,0xd30ca5198562ba61,0x65980d30b32026d3,0xc069158af0adda5,0xd85da743a9d0c90c,0x5558ac220b158445,0x1c56fbc4d2410210,0x410410410425091d]:=by decide +kernel
theorem a21:Q 336 [0xa092441,0x5051c00041040259,0x64ea6565a5a051aa,0x3528e1a35028d404,0xa1a004000212109b,0x6cebb1367621da92,0xc528d2249090a854,0x8121126925302ac4,0x93490813b02e83eb,0xe0e4f606d48d491a,0x922492124924928d,0xc3074321d5832d2,0x4898685ca48d4288,0x1235624921126926,0x8156209d917523d9,0x44c7b12ed49251a3,0x56a492124b142824,0x2249298589269268,0x156209d817411d83,0x86fb036800800100,0x555510141462617a,0x1800020800820020,0xa0130252002aa806,0x14980c54d4aa306,0xa652a9314a64a653,0x158aaaae8aab95c4,0x92895cc2fb46a11a,0x51ae517da2d9aeba,0x7d8688514b94234b,0x945f68b74a4e0854,0x292e516c41ca5ca2,0xdd39b0b50435c8c4,0x3a50088c40445758,0xe56280a210022394,0xa0008c096394a018,0x613a4422312f0dce,0xa8c9d1a10a8ad51,0x5939b580158ac562,0xb245785601158045,0x7012456f3cae241a,0x2b158ac062b15e15,0x8ac5785789251292,0x4ca292450a242111,0x52492281a5045649,0x4281a60c08050210,0xc9d08821b591d4c3,0x86d624910541180,0x890820965902d3,0x2b2d2d0050493000,0x104102405964ea65,0x65a5a960fa252088,0x848490c30c1d0cac,0x2d00504930000208,0x1202cb27532b2d2d]:=by decide +kernel
theorem a22:Q 352 [0x48d449,0x212492481210c307,0x4320c6b0b5258a50,0xf46a249090a85481,0x21126925302ac492,0x4204ec0ba098c1c9,0xec0da2ea6e2b9ba8,0xa5bc7114514534a6,0x2e229bb06c1698ec,0xec1bb5249468d5a9,0x248492c50a090892,0x4a616249a48a0542,0x827605d04760e2fe,0xc0da86a822822212,0x1258ae9251a25243,0xc307432b091a46a,0x48d4b52490924924,0x81210c307432373d,0x6168d45758d56235,0x868d40a35088a128,0x2da000109084db,0x675d4af67621da00,0xc46a940001462910,0x10d028140b0908,0x4d81741dcf078ff6,0x6d4054114051090,0x92492086183a1d0c,0xac19696289242492,0x491281210c307432,0x313d6168d45ad8d5,0x62943e1a35028d40,0x46a8004000212109,0xb6ceba94ecec43b4,0x1218389e9389c243,0x81e238b810618610,0x410d83846238410d,0x838d7088c1c0bb08,0x6e1c0258c0062050,0x2a00008d58c340a0,0x502c24213605d04c,0x608ef606d4050962,0x82309092c5249128,0x6183a0c6326b0659,0x2494c12292494c92,0x4a64920924924954,0x124933524984a256,0x593ab0fd24ba31ec,0x1028ad5830fe,0x223000100c15c044,0x460082c804562b8,0x9a0420c84033438,0x6074158af0add981]:=by decide +kernel
theorem a23:Q 368 [0x34009014,0x2500046012806,0x19088a37fe002300,0x3274023018842003,0x100201050f1860e8,0x645b30c001b30120,0x223000250004600,0x14a180605080c386,0xe002300324603300,0x6808510000008287,0x8c3074320c6b0918,0x2d8b5b1aac55ee1a,0x3500b6b1516600a2,0xa0002d89330b27c4,0xdb675d4cf67621b5,0x7a4b157b4953d859,0x3e8542a40e6314a9,0xaa94d55462285760,0x5d0725c10efd8165,0x8000028ad5831888,0xc0004415c0440460,0x820562b809a0420,0xc1018725c4c30300,0xaf0add80cc080080,0x100555510140d13,0x23c0c00010400400,0x1050098fe85a104,0x9000054900c02930,0x180d4aa2062652a9,0x314a64a652158aab,0x34249555c7724936,0x2249512011188028,0x856280a210004a00,0x8c02500c321d088,0xa2e4e061a10064e8,0x46842a4aa2b2555,0x80b49158ac9158b4,0x248045701241b95,0xc00368ac5603158a,0xf0ac924562bc6f24,0x9b6224951204860e,0x3fa4f1de1b486d5f,0x372717020c30c36,0x828b84360e49e37c,0x3682cb87037386d4,0x99ad278174001904,0x205480042228001,0xa5000460080528,0x605220100821b18,0x1c10c9d80826b592,0x3524492424924894,0x8218600b0c831ac2,0x4691a89242492492,0x48430c1d0c831ac,0x2d4b19d129044424,0x24861860e86560cb]:=by decide +kernel
theorem a24:Q 384 [0x1101760248,0x8011140a004a0186,0x1280606a1114693,0xc0c110064ec05600,0x2085238c1761d,0x9ce2d58600d0840,0x1050f1860e864,0x18d6123010518091,0x24d1bacbf69d4cab,0x5698049460000240,0x84004004d75a2f,0x5b73fb75d89b3cdb,0xb00828c04892687d,0x6593ab66ad5a6492,0xd9a4944c408ac91a,0x9254a00ac9240c3b,0x3a60c0a42b1188e8,0x3d00560860523483,0x4e03108400001050,0xf1860e8645ab0c00,0x2004a00110020000,0x801313c0480001a0,0xa12000012800230,0x94030c84451c470,0x1180193a0199235,0x246a2490924920a1,0xe30c1d0c831ac246,0x90490081090a5002,0x43000a482533e82,0x1a48000024001092,0x665d640b4ea655ab,0x4c924a3481212491,0x282250449212a532,0x9cafad81741741d9,0x88edd80342100002,0xa1e30c1d0c8b561,0x8004014c80425800,0x150040b01c2480]:=by decide +kernel
theorem a25:Q 400 [0x1,0x140100412496638,0xc307461db568c065,0xf8012800cb700001,0x20000000128000ac,0xbc0caf0a0194e000,0x1901200223000250,0x46001052660181,0x42030e2f80082300,0x3276033246a48924,0x249218ae30c01619,0x16ac320484828c61,0x83a1916ac3246a48,0xd4492124924143c6,0x183a190635860006,0x40480088c0009400,0x118049180605080a,0x364e002300327602,0xb0003205320888c0,0x124101180a63300,0x20cc8c1018705c40,0x46829d4bb0106603,0x1084000090c0f186,0xb0c8b661800120,0xa31860e8645b30c0,0x6210800140002414,0x3c6183a1916cc320,0x2a0a00124a4a7718,0x60e87432ad180040,0x940022000400004,0x54de1219009251,0x249048208254ceb2,0x189010c48469c802,0x200041103249048,0x20904a97d6434902,0x201a004800004a00,0x8c02500c3211146,0x95c00460064e8066]:=by decide +kernel
theorem a26:Q 416 [0x480aa00124912,0x4dd38c30743a1956,0x8c00200a02500088,0x94000015c,0xf848640050009244,0x9372e30c1d0d30ca,0xb460128007400000,0x4134e0002b8f09,0xc80420000485c38,0xc30058645ab0c01a,0x10800010c6718600,0xb0c8b56180340428,0x8000020a1e30c1d0,0xc831ac3006842000,0x485bf8c3074322d,0x58640000204936ee,0xb2c8169956ad3006,0x84200004307c6180,0x2c322d5860310840,0xa00082878c3074,0x322d586090144002,0x49124dab8c30743a,0x19568c002004a001,0xd0003500040000ad,0x3c0432000000085a,0x38c3074322d58600,0x2092160080a85,0x9f8c01627632fc5a,0xb0c80a0090009243,0x33c6183a2d193586]:=by decide +kernel
theorem a27:R 432 15 (p [0x680,0x1200223004100250,0xc30201094340341,0x42030def8182200c,0x9d00cc0034042002,0x56000000800af5c2,0x5000080190120022,0x3000809400118049,0x980605080c379e00,0x2300327603324bd3,0x49816292350a2044,0x921126c140a8862d,0x6c13b02e823b0737,0xf606d1753733cdd4,0x52de388a28a29a53,0x17114dd9d753fd9d,0x8376a491c4429849,0x2350a4a08924202c,0x218b5b02a142d817,0x411d839ae23b7617,0x5c731cdd4865b371,0x34514534a62e38e3,0xb3aea7bb2fbb7600,0x21052007268002,0x50004601080a39be,0x2086d280604019,0x1b010436b0000008,0x2940086680020000,0x4601020e6b880020,0x86d280604010821b,0x1a68080310520000,0x2014a001280048,0xa34020d043630380,0xa020ddfa00020a5,0x4028000250,0x91469a1b908046,0x7003d06efc08000,0x820493d45000024,0x404030004c409b04,0x8108a091443611a,0x6186edc0268395e8,0x9b08a88a08289b08,0x2082888e10410610,0x414610d86eebd100,0x64100993d450000,0x9202018002620598,0x2080a21b00c061bb,0x704c24c28934d072,0x9d137d3411410513,0x4104105136104104,0x14413586eebc1061])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=k1 B p10u2d2 p10u2d3 447 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d2 i n:=d2 Cp10u2d3.safe ok
theorem a0:Q 0 [0x130c816f804,0x480188c19068944,0xa25094005184b28e,0xc4a6b2191aa1da66,0x1a0d92ca2d712896,0x51678d2e52cb0272,0x88fc0098c10c9d82,0xcd2496332590b7fd,0xf1f4cb01a6582c7a,0x457f34364b2592d2,0xdffa65813a6592d3,0x2cd25359929a9b6f,0xf8edbfecd32b2cc0,0x99bdba6565981394,0x56f4b0e4b0272837,0xe99586ab9a5d4cb0,0x274cadff61b7ff37,0xfdda6594674e9753,0x2ca33a74b8262af0,0x98ec54ec84c53e08,0xa5c51f2b9450e27f,0x13b83826c84c7613,0x13784c4cf2d2e509,0xca3309e09897d964,0x26257c9e4e963ba5,0xb32b213127ca2470,0x988fe519833c16e1,0x3c09fd2d2c27a96e,0xca33974a23794762,0x2f6444f2b61887e1,0x10bb0c41e2070ffc,0x3a56651db0e96c30,0xfbca1ef61ca1355c,0xba963ba5b2c30f3b,0x2cca1df4df6d86cc,0xa1d709825e503fb0,0xe9613d4b7426ab01,0xb807d87800f986ab,0x61e0e7871c37e3b0,0xdbb21af0d3867c32,0xe18f0c385ff05dd9,0xb78ec2ce15f0ab8,0x53c28e13f09be097,0x8ec24ec847d908b8,0x43c20e0ff02fe023,0xba0f7077839f000d,0xc8098040480188c,0x19068944a0250014,0x612b2c894d4d8646,0xabd4cc341aa51281,0x65198d2e4204e506,0xf81460064ec16600,0x4a1900102480d700,0xc940219128940148,0x92809c944a256591,0x28098669464a0272,0xe4c0a6561833c009,0xca338204c52e4a18,0x74cb4cb4cb4ca132,0x584c18e2820bfb5c,0xae5065198385098a,0x3309cac3942728cc,0x27851984c674ba5c,0xa1309e19ca139466,0xab05b8b28b2ea5bb,0x28ce5c000986402b,0xc0202400c460c809,0x80989404a0028c02,0x6cb219013d726876,0x9986809a6189604e,0x505389508139413e,0x4e5198032760b3,0x250c80049250e5,0xf828c0d128005224,0xa25928c0d068d433,0x4b325929ac8965ed,0x814ca1304b892896,0x4a300c272cc1da65,0xa74d2e8ecae803d0,0xc80011e014a01e31,0x8323d0004c4a9409,0x8028c19013013098,0xec4acb2876998c8d,0x404e504389528139,0x40fe00a3009ca077,0x1827806139464ec0,0x9cc0044320003789,0x4c14692803386422,0x1280c4098d2512,0x86404c04f11d8640,0x6cd2889596406ff8,0x4c2605f102634940,0x4e00c309aac06c30,0x1e9280e5490ed329,0x202ba052958a4013,0xd3a9943b4904d4a9,0xd061a7532a9698,0x63b1da1da9596406,0xcd2c352a9526ffd2,0xe9604742969d01ca,0x826106184d560361,0x80dd924b1990074d,0x301a407f01a6580c,0x664b2534d32ca659,0x2d32c963325018ee,0x9669951664b25953,0x74ca650980de532c,0x1699604e98036180,0xd874ca0361d32ca3,0x30992e50178a0dad,0xcbf28202794660e1,0x6516596594672ca3,0x3970a1361cb28ce5,0x19cb86728b28cd56,0x1f165198ba509cb,0x986ec9258cc803a6,0x900bc06994f8e686,0xc964a69a6592d329,0x96686c94063ba59a,0x65659a59929a9ba6,0x532b0c01f25a6561,0x801e532cc0309c09,0xd3007806ed32ca33]:=by decide +kernel
theorem a1:Q 16 [0x26004c3200202607,0x7e90031183202625,0x9a5001460c809eb,0x9301365901309bd5,0xd0ed330d1aa12c09,0xca26f00594663295,0x4b25128165198c13,0xc00c9d82cc026010,0x1a1901200223066,0x5641b28ed4a2592c,0xa3b7128965198d2e,0xc8344a134a0128c,0x191aaf5330d06a10,0x272899c0098c00c9,0xd92cc92f532924a5,0x43af1062b2354a92,0x95874a12ac8d46a1,0xda654acb2a59474f,0x4b30d494aa5a6561,0x859d09560864e895,0x4c69727426ed32d,0x390e7d4ad246a652,0x49cfe2045652cb3b,0x46caca09a969954a,0x259472eb4b9328d4,0x94ac3a509564ca71,0xaf504d9669661a93,0x7fe974b0afa0c358,0x21a5c9da65a74964,0x9633200e9a6034cb,0x71f4f8e686c964a,0x6992cb4cb34361a0,0x31dd2cd2cc94d4dd,0x32b2cc9657a7d329,0x95861f794cb25a65,0x9a9813a6501b0c07,0x806ed32ca33a7532,0xca33a74b804c0200,0x3432024004460cca,0xc83651d894263871,0x2a944a25946634b8,0x320d01292ca25183,0x2355ea661a0d4204,0xe50f78013180193b,0x2598012864002483,0x7f00c940ddc332b2,0x25000a4096555864,0x4a02619a51928965,0x1d814ca130a38928,0x164a0270409861c9,0x430e9969964b4ca1,0x325ca36f1411b38d,0x7e50651992f0bf39,0x4762cb2cb2ca284d,0x872cb2cb87728b28,0xcd5613f165198ba5,0x165cc376519cb80d,0x5c0202601a190120,0x2230665644a131a,0x789530d4b259468e,0x250c83651d809402,0x59556190135ea663,0x20d4204e509b8013,0x180193b259800130,0xc80026067e900066,0xe306404c001312a5,0x14601309e4d0ed,0x330d1aa10272897c,0x165198ca552c944,0xa304f0032760b300,0x260101319300148,0x88c026251a8098,0x984a00131952c4b,0x2728cbc4a02728c,0xc04c27934e354b86,0x809a10272895c009,0x8c13c00c9d813992,0x5ea193a494ad30d0,0xc7c52315930d7a92,0x4a55280d061ac876,0x9c6a5618bfc063ba,0x7d494a826dffa5d2,0xc25e852d608609e4,0xe89406134eb0dd01,0xb0c0792431752b52,0xa652430f420183ac,0xa552a654a92413a5,0x95641352d32a946,0x9e4caa5a95862ff,0xa5992a4dffa5d2c2,0x4e852d60864ecaed,0x32d3a492c66401d3,0x4ca6582f7a45df34,0x364b2534d329964b,0x4cb34361a031dd2c,0xc9654dd32995861e,0x794cb0274cb35329,0x9406c301e01bb4cb,0x28ce9d4e97000260,0x1068ed814c801903,0x184a25128340924a,0x24a3094262e712d2,0xc312c965198d404e,0x9f64b2595370409c,0xa1df10263414ea5d,0x92cd2e494a994925,0x2a958831591aa549,0x252a969425591aa5,0x43b4ca9596504e5c,0x9d2cc354b2d32b0c,0x48e84ab0432744a8,0x2634b93b2bb4cb4e]:=by decide +kernel
theorem a2:Q 32 [0x6,0x9be93dd12779aebf,0x4d07944d44d66a2c,0x134134464e73517e,0xbcc11183eeceba07,0xf676d86768041068,0x640480088c1909b2,0xd013094940098c1,0x3c0d95901309937c,0x4c04d4aa17f2935,0xc4a2508ca331a5c1,0x91aaf5330d06a102,0x72873c0098c00c9d,0x813984ee59d83656,0xc80980530c4ae4a0,0x104cf78b931c6070,0x41068640480088c,0x1906809400963064,0x6abd4cc341a84157,0x88dc38e012c60064,0xec25cc00243ca47f,0x1200626905c6128,0x344a25012804a300,0x9809af54b2506809,0x80984c97e986a512,0x809ca4b7181c8409,0xca1bf00263003276,0x4b3025784c94e256,0x2601449f52b9280,0x4103c92e48f00121,0xe523f80900081e34,0xb832078e025001b7,0x8c1919343274cc64,0x76d082a711786dc0,0x638c00c9d802f98,0x1e864028a400c46,0xc8f4001312a5001,0x460c8d404d96404c,0x279343b4cc346a84,0x9ca29f005194aa5,0x128940b28cc69700,0x32760b3004264770,0x804263b0282caa5,0x80603291bc020194,0x8ce3038000864028,0xa400446008040212,0x80023004020a2d08,0xd330d00a1018452e,0x2082fc60064ec0,0x66497a9949115df0,0xe2918ac995ea4929,0x54a03406ceb26538,0xd0ed0c3d96530c76,0x3b41365901b34fa9,0x29504dbfe28f1138,0x6bd0b5ac10c06fc9,0xd1280c2634b93ac3,0x74076b01e52a95a3,0x651da6656ca09a04,0x4a8108bc5c8beb03,0x9246a65244577c38,0x81159328d49273fd,0x280d7d64ca71a95f,0xa3b4cd2cc3527c7c,0xae561a74256b0432,0x7656ed2e5fa70025,0xc8004051828c0d1,0x28005224a25928c0,0xd068d4334b30d929,0xac809cbdb0299586,0x21f125013928d249,0x430e60ed32d3a0b2,0x8cc6970065227804,0x328ec0a0b201099,0x11c034b0c0301948,0x7e30380008640a64,0x519031802010248,0x8808c0100d3ec66,0x1a0105170406110b,0x8808d053a9760208,0x9e6002268ec3200,0x1201fb9a3ef0c844,0x29106fe1192821,0xb86416c6219a5988,0x8217b2c81489fc40,0xe18f101ae3192809,0xc105004f9287cb90,0x9c83f480fe9f1c96,0x995147120b903d9c,0x51c5116063df4714,0x7147c688a33470cd,0xd1c460e2ef81903f,0x338e22bf13b87fc3,0xf88a33c70be3176,0x2e901dd1467e3c25,0x80651d80980502,0xc31ff8064a010002,0x19959012000fdcd1,0xf780402025000460,0x80508d331900a10,0x1842fe0023003276,0x330098128644a07,0xce024001ef8c2595,0xd9e02500165f98c1,0x91aa61a661a25013,0x1352a09ca3d7928,0x9469721027285dc0,0x1460064ec16603cf,0x12b001a078e02400,0x44601312a618964a,0x2512ca3312caecf0,0x12804a34b804c04d,0x7aa5928350813942,0xde004c60064ec966]:=by decide +kernel
theorem a3:Q 48 [0x75f3abbdbce9fb,0xb3a3bcce7f8b39be,0xece5e72779a2de68,0xb79bcde6f338f9c5,0xde670f0dbccbbef3,0x3839acdbe657313b,0xcf675d75d093b3b1,0x57ed048609bfd266,0xf78487086c866ef0,0x4186184184360a2c,0xdce6df04c9e1b852,0x7086d266bd9d7423,0xececabb5566d7119,0xb3c466c735f9adc4,0x66af3539a7c134b9,0xa3c477311a2c4623,0x4d0e099fc466773,0x37999cbbe65f32b8,0x264f0d825cfd9d74,0xc8e63f08b843f62a,0xbb2c1e4131ba3cc2,0x438437c98bc10518,0x610610d828b44c4f,0x83086c130fa4cd6,0x1bd9d7420ececabb,0x7634d30b983fd303,0x9a5fff4bee6a4cbd,0xe9337d359a8bf4d4,0x5a4cd66bccbcef32,0xefa4cbaef349973d,0x266b0deceba0ff65,0xd77629fb2ea65c72,0xdf96dcb5e5a755da,0x59f2cb963cb0e1bc,0x332bfaacaeeabb6a,0x6cb5595bea78ace5,0x5f55da55765953f5,0x4ca8eabb4a7ecb29,0xbe19ba0220044015,0x800000000010297,0x8c30743230b5618d,0x37d297a2fb35d7e9,0xa0f289a89acd4582,0x6826a2fb3517ebcc,0x111821b44d60fbb3,0xae837d9db619da00,0x2004a00010146000,0x1149c0006183a,0x19168d30c0106804,0x28d2205908340205,0x4a7a002004000,0x12800001a6947c09,0xb6c8bae5f651b76d,0x8006851809400004,0x20200009100c840,0x20100a5210010001,0x182517026cebb2c1,0xbe5ed84eddb60790,0x4a4e8f3090e10df2,0x51f0414618410436,0xa2d111c20821b04,0xa2f0a21b8436886f,0x675d04bb3b2aedd9,0x2452492210a4c404,0x69241049383c2050,0x70813dc01860e864,0x5a32c3249244cf42,0x3524922811024942,0x8464c0922910823e,0x93bd13e930805229,0x6c2ba08f645b76db,0x6492707a4a146930,0x249248a044092264,0x2102914884046093,0x9d130930805234ad,0x9d74263b09da1328,0x7edb1a68250744df,0x4d04504144104104,0x360a223841041041,0x4d61b27f82086c1,0xd9d7410ec8ceddb6]:=by decide +kernel
theorem a4:Q 64 [0x12,0xc0e5503dad3fec35,0x5c21b61db034fbf8,0xd3df0e96561b0d86,0xab96a6c3b654db0d,0x572eb5a79d86ab96,0xa6c3b6581fb0f4b5,0x361aae519b0edb5f,0x2ed7a57586eaaddd,0x5d6eb3529e6ea096,0xe17dea082086c134,0xd6234ef821b05c9e,0x8b4eb821b06e669d,0x7c111826ecebb534,0xe7873d9daa76a71d,0x37fab87cd35eae1f,0x2186f570feaeb759,0xa947375e4b6897e7,0x537521ea69d5c866,0xcfe4ddb675d0e3b3,0xb171ed34d49fa4dd,0x25fe9a0a23d10e23,0x37d359a8bf4d04df,0x5e6088fd359a8b04,0x36234dbdcd35e098,0x5f675d0df8ed34e9,0x9fd8b7f6a65d31f7,0x34c3a5fdc3e9774b,0x7a59ce8e95f0da55,0xcd6e94f4a3a4fd26,0xe92f493a41d1de87,0xf42ba07d00e7e73e,0x39e1cefe73f37f9a,0xbcc6e60fdb675d0d,0xbb3b16ded34df524,0xe6a3fd1ee8a1dd0d,0xe84737d37d0d9a8b,0x499bee2ce6fe9ad2,0x3e917499a9d1f4be,0xe886d26fbd9d7435,0xecedb16bedd517ab,0x87cd487a8ce8fc86,0xf52ffeba9a907351,0xfe8f7e50ce83fd4d,0xd4fbe7bfd4d3bbee,0xcdee69fe4ddb675d,0xd3b3b169ed07905,0x1de8f24342f86c10,0x518610610d828b44,0xe5f083086c1473c2,0x93843689af675d0c,0xfb3b2aed55a37cb6,0x8d7b9a33cb6e1f46,0x3a2fd16e6b7457a2,0x9d13e5ff2d96d12e,0x88f443a1fd0ee86f,0x43390d0be1be502e,0x433eb90cf6e5b3b3,0x9c9c8669734790cb,0xdfb6ceba1976762c,0xf965e17df22342ba,0x26be509e84741f83,0xc88dc9e80f061061,0x7dbcde6088c10dc2,0x1b45a0dc10dc3730,0x527b3ae85dd919a0,0xbf619dbaa09f570f,0xeba9a81f3750502e,0x69af545821bd5162,0x3727a03c1d41d4d7,0x9822304dd9d75d74,0x2de3bd8aff6826fa,0x807f4d843669ffd1,0x218209a8b35c20fa,0xf3843609fde1051f,0x510d826bd9d742ce,0xcedb2aedd4fdfab8,0x7c1d4d3f39ba9f7e,0x13ebbccf9e0a2e10,0xd828b87535166b84,0x135e671f84d0f09a,0x8bd9d75d742becec,0x577b410d90c13e3a,0x4cf7f090cf6f086c,0x867af0d9e9c10618,0x414586d267178413,0x3fc21b04f3f0a4cd,0x7086d266b0d9e5f6,0x75d0abb3b2aed559,0xe3c1b9eae1f07534,0xf0e6ea096e17d828,0xb04360a2e17dea08,0x20a2c366bcc11182,0x6ecebaeba14f676a,0x9b2cd37d3bffa69d,0xdfd359a76f44ecef,0x337d37d0d9a8b499,0xaf33839acdce65f4,0x5265d74436937dec,0xeba12f1dedb159ed]:=by decide +kernel
theorem a5:Q 80 [0x264b09ab3c5198,0x21bb5ab1e51992d5,0x7eb355b8385098a3,0x309d4e561ca3309a,0x6e51984f0a3309d4,0xed6aaf94661382bc,0xb827eb955628ce5c,0xabd28ced7cbb5e15,0xd008349f41b0d843,0x63515d7210681410,0x990d1aa04302486,0x8d602498431ac0b9,0x6a276d917446ece,0xdb40ed0014c12498,0x835004000806130,0x106c04930106c04f,0xa49b0184360d0516,0x910230436811ea27,0x675d94772aa9f6da,0x5b42a7c10d8349f4,0x951c54bc21b0a8f1,0x5d7210a30014c124,0x98a870a6740084c5,0x2f8523c0493147e1,0x43f02293827ba276,0xd9d7445ecedb281e,0xd24924924df49f49,0x3552932492492612,0x4d27d24d01924938,0xb27d241252649a03,0x15a449f513ea4510,0xd93e826b48aa0ece,0xba227676db6b5db0,0x18692092a324d843,0x73515d69186c8492,0x49be926cd5426133,0x524d9ad30934925c,0x1f355555c926a276,0xd917656cedb27fed,0x4d0550fe9a890c3,0x608309b086c145c2,0xfb8b84360a9fe10,0x510dfa6b47d44370,0x86f675d10fb3b6ca,0xbb4575a2d4ee8baf,0x1537a2eb34d68bac,0x5d4d5339ba8a5bc7,0x114514534a62e229,0xbb6ceba2176760dd,0xa086086c1a010a3a,0x7d86c21c21b05b15,0xd6010c022949c843,0x84360b7218409210,0xc16e10c539b84305,0xb8142f0863994edb,0x3ae883d9db681a7d,0xc1a0d00026404628,0x13e80603086c6a0a,0x2e4201008324046b,0x124c046b02041a8,0x9d917517651dedb4,0xb6821b34152ffa6c,0x21b354ae890c1061,0x3610437ebce10d82,0xa4f8414437e9ad1f,0x610dc21bd9d743ee,0xcecab76faaed06e6,0x2bac1d4d5239ba82,0x5b85f60a2c10d828,0xb87504104135e608,0x8c1376d9d743dece,0xd53b492493495192,0x4938b249c5925359,0xb241241249249799,0x2f325e62b24979c2,0x1b25e60a2c57092f,0x325e7e92f325e62b,0x15a1192f344eceba,0xebb4b676d93cf682,0x430547e93707c21b,0x21a8de121820c30c,0x21b0517082f379c2,0x86e10da4cd70a4e,0x10dc21bd9d743cec,0xecab517aaed075d5,0x44e2bacd50f9ba82,0x5b05160a2e1d4104,0x104d35828b35e608,0x8c137675dd83bfdb,0xdaa7680010a30056,0xac04630285c02010,0x20ae020470102bf4,0x56f380c21b023051,0x62b15c0610d811c0,0x6180811c15ecebb2,0xa83e50ebedb4b03f]:=by decide +kernel
theorem a6:Q 96 [0x9229fabd46,0x924842349228d5ea,0x34121211a3492425,0xea26b469a8b27d24,0xd00a49c21b00af41,0x3b3ae84c778ae7f1,0x31ec1391a5cb9afb,0x46a5c7a2fb4b8735,0xd64fa4a8c0294692,0x29fa96fe96be4921,0x2496ae967e09092c,0xdd2c5c92420aff4a,0xe704edb3ae8a9d93,0x198f6567c8cd37d5,0xbffa683cbed13517,0xd9a8b04d04d44d62,0x35bbfb8b0446086f,0xd35821b45f60fbb3,0xae8a7d91998f619d,0xa2bad16b6f45d78a,0xd9d1759a6b45d62e,0xa6ad7cdd452de388,0xa28a29a5317114dd,0xb675d14bb3b06e46,0x4924924fa49a49be,0xaa5264924fa49a49,0x248249a032494992,0x6924e2c9f491180c,0x564fa4fa483e86c9,0x47d35a27d40aa8ec,0xeba28f67131edb5a,0xe470d8693e92a324,0xd44d73535d68186c,0x849249b3524df542,0x6126cd499ad30970,0x7cd4934955524d24,0xd44edb22ecad944c,0x7b2b1e46b985f68d,0x4234a35ca2fb45b3,0x5d74fb0d4b94234b,0x945f68b74a4e0841,0x49728b620e52e516,0xe9cd84b0f0435c8a,0x76d9d7450ec92cc7,0xb12d57e8d46a4923,0x5624c091a89ad6a6,0xa2c9f51a0146a351,0x46ad440908d6a492,0x10051a09d9175174,0x263b44c7b04e466b,0xecdf56ae8becd5a7,0xfa683ca268268269,0xad17d9ab47f5e608,0x8c10dfa6b043689a,0xc1f7675d137b2337,0x73ec33b41b98aeb0,0x753567e6ea096e17,0xd828b04360a2e1d4,0x104104d79822304d,0xd9d75d744ceced53,0x65c3c88d66e89af9,0x597a4dc1e0f2888d,0x17dc28b06106179b,0xcc111bec10da4cd6,0x86d17d8293d9d74,0x4bec8cd64fb0ced0,0x75d563e2bacd58b9,0xba825b05160a2e1d,0x4104104d35828b35,0xe6088c137675d319,0x8c4af93daa6cb249,0x24d25464924e2c92,0x9938b2566c934934,0x92497992f3249798,0xac925e689ac9799a,0x8b15824bcc97992f,0x325e7e8ac564bcc9,0x79a27675d75da5b2,0x6331ecaaf91a48d4,0xa34908d622b54258,0x7a351a9211a11815,0x811a42345f68466a,0x2c57e8ade68468be,0xd08c562b02304028,0x46057b3ae84d60e1,0x312784cc7b04e0ae,0x9a0abffd3610d9a,0xaf7448608309b086,0xc145c20faf384360,0xabbe1051f436886c,0x135eceba247676d9,0x5769a6faae7455be,0x6bafd341e5135135,0x9a8b04d04d11ab5c,0xd45faf304460fbb3,0xae88fd975dd866cb]:=by decide +kernel
theorem a7:Q 112 [0x1080,0x4600a8400420011,0x80100025fb880041,0x43e30c1d1876c5b3,0xd0f20afdd1e5264,0x304575820a208208,0x21b05111c20821b0,0x410417d86c9fe082,0x8eceba2e764676ed,0xb00080098202028e,0x457f84b,0x2c9d4cab565a6068,0x34021469146cf41a,0x1028002354f4000,0x2000094000241a6a,0xbdc05b6c8bb2b651,0xb76d800685180940,0x34020200009146,0xcf4020100a454f40,0x9023055de02d9d,0x742707709e4c276e,0xdb00880110050811,0x1dfe005,0xf380105738c30743,0x21d06358600048d8,0x3d00008805000000,0x811a50009148cf40,0x20100c011f55be02,0xd85745bec8a6316d,0xdb600077f8047294,0x100a0000903,0x20245232100804,0x248023055ae02d9,0xd7651dcabef09dbb,0x6c69beaf9d137d34,0x1e410510d8208208,0x289b082082086c10,0x4d61b27f820c3b3a,0xe8b5d91998f619c8,0xc004000802aaa880,0xa0688080a3000082,0x20000828102978,0x424d3476330c7b4d,0x178e0054900c0293,0x180d5010a9a4ca5,0x526294c94ca42b15,0x562aa9249249a895,0x36d9d75f1ecaa63d,0xb65577eb985f68d4,0x234a35ca21b46d3e,0xc347209ad0a97284,0x69428aa5270420a4,0x972841ca48b74e6c,0x2d421c90d7be82db,0x675d163b24b31edb,0x54954564aab3600,0xac9158ac91581580,0x49008ae024834570,0x102b04562b1580c5,0x62b158ac924925e6,0x8953675d75d6ffb2,0x6331edb37fd75e92,0x3528d24b115aa114,0xd1a814908d015811,0xa42344368d15fa2b,0x408c135a0508d14,0x2b15811828202305,0x7ae82d9d7426bcf0,0x98adc2663db60992,0xc26bc716d04376b5,0xdfca3305f6b35db8,0x385098b684d372b0,0xe51984d3728cc278,0x5b42753b5aebe519,0x84fd72e09fae5b45,0x19ca3355ae9c58dd,0xb6cbad94662c6ed7,0x8576574668468d46,0xa26b5a9aeb27d468,0x51a8d35246ad498,0x17292356a204b95a,0x924840d468276d91,0x7455eca263d89723]:=by decide +kernel
theorem a8:Q 128 [0xd37d617a26ba,0xfd341e51351359a0,0x9a09a89acdf5e608,0x8c14413586c9fe88,0x3eeceba32f646663,0xd8672393d84c2447,0x7d3241040091150,0x8924efe12cb2750c,0x9d5ab2db000383e0,0x4000248684002441,0xac04c8212a9a69dd,0xc29b6c8bb2b1da36,0xedb0341a010c0f48,0x8367a0d008140008,0x4a7a000100004a00,0x69a76f016db22,0xe8c7d946ddb60000,0x1a012a006800810,0x98808d040010924e,0xbeb275309d3a9956,0xad30008068008240,0x80880000d0004800,0x21249d5d6593a9d4,0xcab5698034035280,0xd001a01010000008,0x11a451b3d0080402,0x9400000d34e9e02d,0x91751fd8c5d946dd,0xb60a304360d25102,0xc040a001098a3080,0x4882f70124c7078,0x8205546a33a38536,0xd9d7656c98eddb60,0x183e001180a32409,0x8b10006800009000,0x424939facb2753a9,0x956ad300028c084a,0x488047012202,0x4980882122bc5e2c,0xe6e14d9d75d7461e,0xc98eddb65bb49257,0xb48121204461b484,0x62360ba25048111a,0x4894112822490856,0xf3799c7d6cebaeba,0xeba1364c76ec000e,0xf02130108000104,0x880470122025e64c,0x8442456f3799c1c2,0x9b3aebaeca2ff31d,0xbb6c00200a640000,0x5401147e10934d,0x1d8ccb769a301c73,0xbec1a010c0f4883,0x67a0d0081400084a,0x80100004a0035,0x724351b80b6d9d,0x745eec92eddb6099,0x2e56038a0dadcbf2,0x82b35ff838594596,0x596596519cb8509b,0xe5965a98ce5c9b9,0x459466ab5178b28c,0xc5d284d878576519,0x8cc0004694000288,0x3402020000010234,0x8a367a01008d410d,0xa50000034151380b,0x645dd8263b46ddb6]:=by decide +kernel
theorem a9:Q 144 [0x20d00851a440b2,0x1068040a0500253d,0x801a80940000,0xd34ffe02db645d1,0xd7b28dbb6c003428,0xc04a000020100840,0x11809100c840201,0xa4548400400046,0x9fdc05b3aebaeca,0x3a709dbb6c01a031,0x9e4835358be80340,0x20102388c367a350,0x5168100804882026,0x41bb820a4d34fde1,0x4d91fda2e8e7d946,0xddb600d00d00d048,0x885ee0018ce00403,0x15c200088924fceb,0x2c9d4ea655ab4c35,0x51606a084af6000,0x35d58be004800144,0xc4002100100135d4,0xfbeb6d9d75d75cfe,0xcf36ec000c570083,0x613044d000100804,0x91040493008c160b,0xc04a249b21023043,0x70100c02b79bccf9,0xe14d9d7659dcac4f,0x31dbb6c00200a640,0x510100d00000000,0x8a5f010934d1d8c,0xcb769a3b7c72086c,0x1a0106a440b21068,0x40a051400963000,0x400800025001a803,0x9354ae02db675d1c,0x7b24bb76d8006834,0x4a0031008040210,0x4880642010080,0x528002000230549e,0x2d9d76576fcaf4f,0x9dbb6c01a00a042,0x1080000000262380,0x4148e30c307432,0x2d58634d0588e89b,0xe9a08a0828820820,0x86c144d841041041,0x4d61b27f820a3b3,0xae8e1d919dbb6c92,0x2922490924920912,0x82cdc0006183a191,0x6861fac32e4d7da3,0x508d303d228d27d8,0x68050a92f5245130,0x24921024b5249082,0x1c90d65e82db675d,0x19fb24bb76d8264b,0x9b0fc506d72b941,0x59b0dc1c284c509c,0xac3942728cc27850,0x9d4c674ba5ca1397,0x26e509ca3355ac9c,0x59466ab94509e15d,0x94672e00011a409b,0xd00808000004,0x8d22b534373d008,0x4029400040d0563,0xe02d917513184c76,0x8dbb6c91a8211846,0xa46a249082118490,0xa04185e124162e3,0xc1d063193063586]:=by decide +kernel
theorem a10:Q 160 [0x1c80281,0x884200050032fc00,0xcb70132bc4000012,0xa67186183a1916c,0xc300884200000080,0x44820ca701042b8,0xc307432193e2d586,0x69afb06804303d2,0x20d9e8340205028a,0x2128000100004a,0x69a84f016db,0x22e8f9d946ddb692,0x920020249244341,0x20886d3022494238,0x4b27532992ead596,0xd80040000201a800,0x100409910d6024,0x941facb27532991e,0xad5a6075d753594e,0x68b08a0830c26820,0x8223119a0820c208,0x20c21b0da0dcdd9d,0x75d747aec98edd82,0x63325cac9f14164b,0xb23e50566c87070b,0x28eda62cb2cb2cb2,0x8cda6284d872cb2c,0xb87728b28cd5682f,0x165198ba51427b97,0x8576519cb8034063,0xba501a0034020102,0x348a367a01008042,0x2100004a0000069a,0x827016c8b1fd1747,0x9e3b46ddb6004601,0xa01a10800018ee00,0x42000041040f8c30,0x743a078e2d586088,0x4a00108004a00,0x1200d000088280f0,0x16c2bb2bb3c5698b,0x6edb248a411a9221,0x1a49212492412402,0xb570001860e8645,0xa1dceb0c8d34d68d,0x42346a451a4fa8d0,0xa151a6a49228981,0x4292420496a49210,0x40d21ad3d05b6c8b,0xa3bf651b76d80068,0x3404b1800068041a,0x1200048a367a0100,0x8051aa00020682b4,0x7016c8ba8bb9c26f,0x5746ddb602100500,0xd0840000000000c6,0xf0120b3f1860e874,0x320c6b0c69beb1bd,0x137d341e410510d8,0x208208289b082082,0x8209ac364ff0414,0x7675d1dbb23331ec,0x3391800800982020,0x28e0000100004403,0x84b2c9d4cab565a6]:=by decide +kernel
theorem a11:Q 176 [0x1a6,0xface744df4d07144,0xd44d04d04d44d45f,0xaf306105104d61b5,0xb7a20a3b0cc16477,0x64676edb249337d0,0x2b94892424922814,0x8121242334925e61,0x24508cd0d9309208,0x502101182b67416,0xceba131d84d9de13,0xb76d8d37d66ba26b,0x37d341e51351359a,0x9a09a89a8bf5e60,0x88c14413586c9fe8,0x83eeceba46f64666,0x3db64b908d48d496,0x289242499ce1266f,0x881066b84924905a,0xf8c30c1d0c831ac3,0x49ec2612228d5924,0x1001004492927096,0x593a9956acb6d241,0x2400984898ba6122,0x1308449291f0964e,0xafda655ab2db000d,0xc0f0084a0001a01,0x10000488367a010,0x80529e800002305,0x22e02d9d7427fb09,0xb213b76d80001008,0x3528000002014000,0x1280101228d90804,0x201007a0a43c05b,0x3aeca3b9599f8dbb,0x6c01a028c0341204,0x3440000084000044,0x92520eb2cb27532,0xad5a600051c08034,0x122001220d60264,0x344109a4d351fe14,0xdb645d22bb28dbb6,0xd2484c5242613ec2,0x6530924984ca6130,0x9255f7d47bc44a57,0x675d7c3b38dbb6db,0x8012800000004,0x5438420c3074322d,0x1a61800686078042,0x5001888402020000,0x9106cf4020100a50,0x4000460a9fc05b,0x3aeec13ed84eddb6,0x8790597e8e293218,0x22820a20820820a3,0xc20820a2c10417d,0x86d4ee0828ec3305,0x913d919dbb6c000c,0xb7008e5280000020,0x140001280100460a,0x451b210080408c10,0xd800460a9bc05b3a,0xeca3b9598e13b76d,0xa1e41657a3ca4c86,0x86c504144104104,0x360a223841041458,0x2082fb0d93fc1051,0xd9d7488ec8ceddb6]:=by decide +kernel
theorem a12:Q 192 [0x1a6b43dabe,0x89be9a0e2888d134,0x136c60c289beb07c,0x18414417d86d30e8,0x828ec3305929d919,0xdbb6c8400006a100,0x2097f186183a19,0x16ac3248a0852490,0x92492090082e3c00,0x6183a1916831ac3,0xd571000d4f001a,0x2160000082e1c61,0x860e86418d61a4f6,0x130451ab24100020,0x9252ee12cb2753,0x2ad596da49092498,0x693ec35490984c24,0x180d30924998b261,0x823a613090622afb,0xea5be225024a3b3a,0xe927d9c6ddb6d806,0xa3840001a7e09022,0x8e00020492967596,0x593a9956ad300080,0x15800a000000008a,0x97010934d1d8ccb7,0x69a601a6e0269788,0xc4210002801054,0x78c30c1d0c8b5618,0x34210000000c080,0x9041a4e02094f18,0x60e868f8645ab0c0,0x1a01a0345c210000,0x1a108000004128e3,0xc3074322d58601a,0x1e10800012800000,0x4a00124d078020cf,0xf4127e30c1d04870,0xcf716ac301421000,0x109400008000250,0xc0042002994d26e0,0x2db675d85911dbb6,0xc3d0840000400800,0x2500091b001c803,0xd0525e02d9d76523,0xfcabbc6ddb649149,0x1302492410416fe0,0x30c1d0c8b418d6,0x180068607804258c,0x3402020000914,0x6cf4020100a45400,0x40460addc05b3ae,0x84cc613c984eddb6]:=by decide +kernel
theorem a13:R 208 13 (p [0x1a181e00,0x4250000466bec02,0x9106cf4020100845,0x1080002c54001000,0x11829df016c136fb,0xbae84c9be13b76db,0x5d41d4d6939a2c22,0x8209a23341041875,0x3410418410418516,0x8b4eb9bb3aebae93,0x5d931dbb22882c67,0x8b47c50714450457,0x4d62fcd117e68ca8,0xcae67445c0b151c5,0x84f284e5c8fae516,0x519aad39e28b8531,0x8a28bb9785765765,0xc01a840000000004,0xa00104e38c30744e,0xc37bc5ab0c010034,0x5c020d4a00000402,0x140001280101228,0xd9080402010008c1,0x4df80b675d96772b,0x79c276edb249284d,0x26049248d4088124,0x4a0682ddf4492112,0x6c0402a105f616c8,0xba8da131da2dbfdb,0x6075d4535a0e6ea0,0x8a0830c208208223,0x4d0414586dbae09,0xa9304104dd9d74c7,0x692fc77b6c924a1e,0x44092491a8125049,0x13ca2dcf41130200,0xc8417d8050216ceb,0xbb04c76136db98ed,0xd81d7517967f9a2c,0x2430413613410411,0x1826a2cd6dc70410,0x4d04186137675dd8,0x96e3b31dbb002194,0x4801882417004a1,0x1012804a30094034,0xb8621145b7eb1488,0x1404e56dba131953,0x4e0622b6bc60064e,0xc9656d3ac8a32b3d,0xd95de20e288a08a4,0x8f5dca8e28e28ca8,0x8a334704d1c65965,0x97332e32ae7d54e9,0x9f94519b67db2f2e,0x14262ec5d9466d8f,0x6c3cb80350800000,0x4000004020d7f,0x104cb8c307435dc,0x322d586488367a1a,0x7e01188005f52800,0x1001ade02500000,0x5cbaa7d31e02db66,0xb382c95ec98eddb6])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp10u2d2
namespace Cp10u2d1
def R:=k1 B p10u2d1 p10u2d2 221 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d1 i n:=d2 Cp10u2d2.safe ok
theorem a0:Q 0 [0x228d2d29f1,0x47155a293f6b82f1,0x51c6978a38c6d14d,0x8ac3151a5a6d36e3,0xee3e2a22d2c58d8c,0xccbf114676b198a3,0x3c4662e3b3ae85bb,0x263b60dd25f6d8d3,0x4d48f34d7ea43a26,0xa2fd351e4d4d9a9b,0x44d45366fa684cdf,0x7966a6c269b19a3f,0x9a9ba5a6d37eb8f8,0x4e97ea2134dd4cc9,0xd147dd9d74c6630a,0xfc998cc7b6defb2a,0x3b94fd29fa8de535,0x5fa8cf8c32ca5394,0xa7294c672a6d872b,0x8ffb2a13aad87294,0xe5298cca71bb5f2f,0x9640f2e2c3c466c3,0x55eceba14e3b31db,0xb6db22fa2bccba27,0xe2d11c2687f04ef3,0x827437c5c8782134,0xd84d361309b8f84e,0x509a17ca1371f8d8,0x4d3728cc269b71f7,0x1f9509d57284dc7c,0x2673e63e53e3fe13,0x965d9d75d7427d93,0x1dbb6c1325ca83e2,0x836b74f94194664b,0x4171651659659659,0x4672a6c509b0e596,0xa6339459466ab297,0x165198b1b942728c,0xd86abd9d7425d931,0xdbb6cefe81f2f3ca,0x3821b099ffa3cb0,0xc861305172d4e54d,0xa21346596596a72a,0x3538d9fbca9b9557,0x2a6d1a5ca1396a63,0x30984c27eb4d947a,0x32a3b3aeec11fdb3,0x1dbb6defa133ef17,0xd29fb28cfd3e7941,0x17d17d97d9467ea6,0xe5f45f4a6e3f28cc,0x267bf284ca63319c,0xa33559878b28b28c,0xc555eceba10ec98e,0xddb6d9144a67ae29,0xe7821bc5129fa283,0x8fa28cd14de23344,0x5f45442678e8a6e9,0x68ca13142628cc66,0x77e28cca633198b1,0xb199838a2cbb3ae8,0x3fb2eba6331edb04,0xc96133b71466086e,0xd675f28cc17dca33,0x259d38a131466134,0xdcac39466134dca3,0x309a6c51984ea76b,0x39f946613f5ca330,0x99cbcaab14662c6c,0x6638f28cc58dca33,0xb5aaf675d07764c6,0x63db677f38ff59c3,0x9bf9bbc6cdbcd66c,0xe6be6ae3334f8d9a,0x3c6ccfd3666e334d,0x8cd371b32f4d993f,0x2cc7c6662e3330f8,0xd9838cf97b3ae837,0xb26331ec5ff23a99,0x7b97797396f96baa,0xcb3c3658eab2bf19,0x95baad36ab2af4d9,0x53aad37cb29f5594,0xba6ca3d5650eab1a,0x7198bfaaf97b3ae8,0x33b3b6c4ff693b93,0x793392f92b927923,0x91f91b91791390f9,0xb9079038ff8fb8f,0x78f38efeceba0bec,0xec3af6a288a39e2c,0x6c10de2894fd141c,0x7d14668a6f1445f4,0x54718da29bc51942,0x62a228cc5198a28b,0x1b198e38b2eceba0,0xaecec63b76d91465,0x1bf141c511611466,0x88db8a88a8ca8ca8,0x8a3345362a38cb2c,0xa28ce51af9459466,0xab1a7145198a3361,0xaac67b3ae81bb263,0xb76db64519467f14,0x71197443653f4546,0x597147155a29b165,0x15568e3eb0c63d14,0xdb0e509a38c6c663,0xf28cc59458d8cc5,0xfe561aac67b3ae81,0x7b263b76db617716,0xf1671d8afb22ae29,0xe28e27e26e25e24e,0x23e22f843d91071d,0x87f87b87787386f8,0x6b86786385fe0b76,0x42bf2614e3b09f64,0x25d908fed84383f8,0x3b83783382f82b82,0x782381fe03702f02,0x7c03ee80b807803e]:=by decide +kernel
theorem a1:Q 16 [0x7beb13b0fb0,0xb94fd29fb88213f4,0x519fa9b29fb2fb2f,0xb4bf6509ca139557,0xeb5fa6dade555fa9,0xb9466136afa9b538,0x4ca61337f2ef2671,0x6597675d1671db4f,0xb4b98eddb668f687,0xf5b3fb3bba3b37c6,0xd99cd6cbecaec9e8,0x8ec8e3363f0db1bb,0x17b13b0fb0bb07af,0x3aefadfad3abfabb,0xa9fa97a8ba83a73a,0x67a5ba53a43a3ba1,0xfa0f9ff9f79eb9db,0x9bb97392f8e78df8,0xcfedb3ae8afb263b,0x76d9144a6c1e89ad,0xd653f45471f71471,0x8da29b17d151c51c,0x5574b60729c138a8,0x8b88b1b199b7e228,0xcca633146788cc5c,0x7675d15764c7698c,0xc7b6c69ad36bfe68,0x6c46bee69afde59a,0x1b04d6335ef34366,0x9beaf3a26b75fa68,0x3ca26a26b3413413,0x513517ebcc1e7d44,0x13586cd9d1051db6,0x75d14f646663db6f,0x7d29aef94fdf56dd,0x6bf149ab3fa53f4a,0x7e94c67ea6ed7eda,0xfd29c13a1b94d56b,0xaeb9f6b6194ca653,0x1994e376b35f2df2,0x5729e253c4676b55,0xeceba28ec98eddb6,0xd8d4d9ae8feae3a8,0xd11fd8d9a1b44666,0x86cd37d5bff4df56,0xdd6bd121aaf9be9b,0xe9a9bf03360bcdf5,0x1bf16e9e43f7d3af,0x3572d724ff51f76d,0x9d744fd931dbb6c8,0xa38ad38a0e2892c3,0x6331511519519511,0x4668a6c547190f94,0x2628cc26b3f28b28,0xcd5659e28a331636,0x28a28cf155eceba2,0x6ec98eddb6d810dd,0x4d65c50d82b1e286,0xd10dc6d61c50dc2a,0xb14370f20abfa3ca,0x4c864b0d8cc10510,0x410410d828f30820,0x828b04105f61b2c7,0x61476d9d744bd91,0x9dbb6c8c6d109abb,0xe233455bf14559d5,0x7c50426ffea6f8a2,0x284c5471465098a8,0xe31b453628cc26ab,0x4daab8a3346a62e2,0x2c6c6646f88b2ece,0xba21ecc1baa798ed,0xdb63551cd74734df,0x54ffd37d35107d8d,0x9a9b95566a6e5199,0xa9b09bffa9bfa6ca,0x6ca6d2cd9427284f,0xdf42668e56e45fea,0x32ecebaeba20e3b3,0x1dbb6c8c6d129a97,0xe289af18da2a4e53,0xf45471f514dc6c5f,0x4547145378c6fd51,0xf29b8f8a88b88cc5,0x8d8cccff11466531,0x98a33c4662e3b3ae,0x87fb263b669df5f6,0xd8df5821b34df545,0xd137d3510518d9a9,0xb94666a6e54d8cd4,0x3cd4da26a29b8dca,0x6ca6a26ca13965f5,0x109a6d3666e8a28e,0xcebaeba1eec98cc7,0xb6defb2a838a094f,0xd9467ea7fca08b28,0xb2ca9b55cb28be94,0xe594672a7bcb2ca2,0xca33146728cd5644,0xe2ca2ca331557b3a,0xe877b263b76db635,0x3bcd74734df539fd,0x37d3537d104269ae,0x6a6fd8d9a9b94666,0xa6c266fa6ca9b55c,0xa6b0cd942685f2cb,0xefac34da6c87fd46,0x5d9d75d7439d931d,0xbb6c131992e54cf1,0x41b5c0e5043728cc,0x9698e2ca2cb2cb2a,0x6c66284d872cb2d4,0xe519ca97f28b28cd,0x5655e2ca33146728,0xaab9466c355eceba,0x1bec98eddb677f7c,0xf37d6086cd37d4b7,0x44df4d44146366a6,0xd14dc6d2bcd4dca3,0x3353689a89b29b2a,0x6c6689b284e597d4,0x4269b4d953a28a3b,0x6ceba1aec98eddb6]:=by decide +kernel
theorem a2:R 32 2 (p [0x34361bf58dd137d3,0x518518d9a8c6cdf4,0xd098ccd44674b6e7,0x46366a6fd199bf34,0xdb6fa23396a689be,0xa2f84e5f5109faea,0x64ee8a28ecebb33e,0xdae2eec98eddb66c,0xf6c735d1d18d9a1b,0xf5566ba392c66686,0xcd0d86fd62f44df4,0xd47944d44df4d259,0xa89bea2b92f9f512,0x59c397b937a28a3b,0x6ceba2dec98eddb6])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R:=k1 B p10u2d0 p10u2d1 34 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d0 i n:=d2 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x21,0xe839fe7b9de739be,0x6b99e6397e5b95e5,0x393e4b91e438fe3b,0x8de338be2b89e238,0x7e1b85e1383e0b81,0xfb3ae80ec98eddb6])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬b9 full b4 (b7.p6 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[0,2]⟩,⟨.not,[6]⟩,⟨.and,[4,7]⟩,⟨.or,[5,6]⟩,⟨.or,[1,3]⟩,⟨.or,[9,10]⟩,⟨.and,[1,5]⟩,⟨.or,[4,12]⟩,⟨.or,[3,8]⟩,⟨.and,[9,13]⟩,⟨.and,[14,15]⟩,⟨.not,[16]⟩,⟨.and,[11,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(45093168192749548 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127312__k13
open PEqualNP.Outside.V_meta_127312__k13 in
theorem PEqualNP.Outside.V_meta_127312__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := jr.b7.kg ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply r2.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h9 : b ≤ 9
    · apply r2.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    ·
      apply r2.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
