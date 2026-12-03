import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127632__k13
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
def b4:Nat:=1152653947620395144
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
 · have bound:=n1 (r:=16) (xs:=[24,56,60]) run (by decide +kernel)
   have two:d5 b4 16 [24,56,60]=2:=by decide +kernel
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
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 1023) 1) :: jk dictionary k (Nat.shiftRight v 10)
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
def B:gb:=⟨[],(N (N (f8 0xb 0x131 0xab 0x289 0x269ee2c 0x2ee1840 0x3dc5150 0) (f8 0x47 0x3ce28a8 0x2c3 0x1a482a8 0x3f5d550 0x3ce9840 0x3f4d8c0 0) (f8 0x103 0x1e5861c 0x71 0x189 0xd1c594 0x3b 0 0) (f8 0x21c5140 0x3cc5140 0x3ee9a40 0x1a4d1c0 0x1e4820c 0x28e194 0 0) (f8 0x53 0x114da48 0x18411c4 0x3de492c 0xd3 0xe4820c 0 0) (f8 0xa3 0xa4820c 0x2f0c194 0xaaa8e0 0xa2c90c 0x1c50494 0 0) (f8 0x403 0x9b 0x194d140 0x3ce1848 0x19e1840 0x2c94550 0 0) (f8 0x121 0x3f4d840 0x249a6c 0x1143ce0 0x28c1140 0x2e1c594 0 0)) (N (f8 0x7 0x2ea8a0c 0x12b 0x92ca48 0x2ea8a40 0x2f3cd94 0x3dc5840 0) (f8 0x27 0x117 0x21964d0 0x269efac 0x3f7de58 0x3ce9a40 0x3f7dec0 0) (f8 0x3ce1840 0x228e1c4 0xa9 0x418e0 0xd3ef9c 0x5d 0 0) (f8 0x1a4820c 0x35 0x11c618c 0x1d6da48 0x218e2c8 0x49410c 0 0) (f8 0x4f 0x3cd2494 0x2ce1840 0x3de592c 0x181 0x1140094 0 0) (f8 0x243 0x2f2caa8 0x15d7ce0 0x1e5860c 0xe5861c 0x1d5d550 0 0) (f8 0x1d 0x28b 0x1ce1840 0x3dd5c40 0x19e51c0 0x2c9618c 0 0) (f8 0x183 0x218e2a8 0x15d3ce0 0x1553ce0 0x28e1c50 0x2e9e61c 0 0)) (N (f8 0x13 0x8d 0x141 0x2c9410c 0x3cd1550 0x2f5d550 0x3dd55c0 0) (f8 0x8b 0x3ee9a48 0x2d 0x28a8a0c 0xc1 0x3d4d1c0 0 0) (f8 0x20b 0x91 0xcb 0x1960c0 0x11c619c 0xad 0 0) (f8 0x213 0x1d7de58 0x19c5140 0x269ef2c 0x2194d3c 0xa8e194 0 0) (f8 0x119 0xb3 0x3ee9840 0x3f7dc40 0x1a3 0x11d3ce0 0 0) (f8 0x10f 0x153 0x1a4828c 0x21c1140 0x11d58e0 0x1e5d550 0 0) (f8 0x10d 0x5960c0 0x219451c 0x5b 0x1d3ce58 0x2ce0c40 0 0) (f8 0x127 0x29 0x2f1c594 0x184820c 0x29c5140 0x2ea820c 0 0)) (N (f8 0x23 0x11418e0 0x192ca48 0x2ca8a0c 0x3cd1c50 0x2f8e194 0x3e4d140 0) (f8 0x10b 0x67 0x31 0x2dd5550 0x151 0x3dd4140 0 0) (f8 0x87 0x4d 0x133 0x51c658 0x192da48 0xc9 0 0) (f8 0x123 0x59618c 0x2eaa20c 0x28a8a2c 0x228e1d4 0xd2ca48 0 0) (f8 0x143 0x3cd5550 0x45 0xb1 0x1c9 0x1550494 0 0) (f8 0x147 0x92caa8 0x2d9618c 0x22aa8e0 0x11d7ce0 0x20c1140 0 0) (f8 0x3dd5140 0x3dd5c50 0x2d961c4 0xa5 0x1dc5140 0x2d8e2a8 0 0) (f8 0x97 0x3d4d140 0x2f3cea8 0x196dac8 0x2ca8a40 0x2ea8a8c 0 0)) (N (f8 0x43 0x10c248 0x3de5140 0x2ea8840 0x3cd5c50 0x3cc2094 0x3e6da48 0) (f8 0x17 0x11b 0x89 0x2eaa28c 0x161 0x3dd58c0 0 0) (f8 0x1b 0x3f4d140 0x21d5550 0x5964d0 0x194d1c0 0xe3 0 0) (f8 0x2b 0xd 0x55 0x29e7dd4 0x269ef3c 0xd3ce48 0 0) (f8 0x207 0x231 0x6b 0xc5 0x1e1 0x18e28a8 0 0) (f8 0x211 0x228e194 0x3ce9a48 0x2c960c0 0x154da48 0x2194040 0 0) (f8 0x283 0x145 0x2eaa8c0 0x263 0x1dd5550 0x2d94040 0 0) (f8 0x99 0x39 0x2f8e2a8 0x1a4d1c4 0x2caa20c 0x3c5d550 0 0)) (N (f8 0xf 0x11c6194 0x18b 0x1c3 0x3ce0840 0x3cd1840 0x3e6dac0 0) (f8 0x93 0x2d9410c 0xaaa0c0 0x37 0x249 0x3ee9ac0 0 0) (f8 0x113 0xc7 0x193 0xaaa2c8 0x1a6d9e4 0x261 0 0) (f8 0x196da48 0x115 0x61 0x3cc5840 0x29aef3c 0xd3da48 0 0) (f8 0x223 0x105 0x85 0xe1 0x2a3 0x194da48 0 0) (f8 0x3dc5140 0x69 0x19 0x2c9610c 0x1553cc0 0x21c4540 0 0) (f8 0x28e1840 0xaaa28c 0x125 0x20c194 0x1e4821c 0x2d94c50 0 0) (f8 0x109 0x95 0x3ce18c0 0x1d7de48 0x2ce0840 0x3cd51c0 0 0)) (N (f8 0x83 0x219 0x20d 0x421 0x3dd5840 0x3cd5540 0x3ee1840 0) (f8 0x203 0x209 0x3dd51c0 0x65 0x441 0x3f7d840 0 0) (f8 0x63 0x61c594 0x18e3cd0 0xaaa8c0 0x1aebcd0 0x2c1 0 0) (f8 0x33 0x49 0x293 0x3cd5140 0x2d94540 0xd9410c 0 0) (f8 0x8f 0x149 0x411 0x245 0x28e1c4 0x19d5140 0 0) (f8 0xa7 0x22a8a2c 0x229 0x2d94550 0x155de58 0x21d5140 0 0) (f8 0x221 0x21c5840 0x4114c 0x5961c4 0x20c1840 0x2d95c50 0 0) (f8 0x163 0x241 0x3d5d550 0x21c5550 0x2d2caa8 0x3ce1c50 0 0)) (N (f8 0x4b 0x2ea8a2c 0x24b 0x19618c 0x3e6d840 0x3ce1850 0x3ee98c0 0) (f8 0x107 0x59 0x2f 0x187 0x92ca0c 0x3f7de40 0 0) (f8 0xc3 0x129 0xa1 0x1551ce0 0x1aebed8 0x1961c4 0 0) (f8 0x3dd5550 0x57 0x1f 0x3ce092c 0x2f0caa8 0xe3cd94 0 0) (f8 0x14b 0x2d960c0 0x1a4d140 0x285 0xa0c194 0x1a4d150 0 0) (f8 0x111 0x51 0xe1c594 0x2dc5140 0x184010c 0x28c1840 0 0) (f8 0x15 0x3dd5540 0x411c4 0xe3efac 0x2194450 0x2de1840 0 0) (f8 0x25 0x2eaa8e0 0x205 0x24961c4 0x2ea8a48 0x3d5dc50 0 0)))⟩
def E:T8:=(N (N (N (f8 0xffffffff 0xffffaaffffffaaff 0 0 0 0 0 0) (L 0xffff000000000000) (L 0xf0f5f0f555555555) (L 0xffffffffc0c0c0c0) (L 0xfcfccccccccccccc) (L 0x88888888) (L 0x33ff33ff) (L 0xa0ffa0ff00000000)) (f8 0xaaaaaaaa 0x55005555555555 0xff88ff88ff88ff88 0xf0f0f0f0fffafffa 0xffaaaaaaaaaaaaaa 0xee00ee00ee00ee 0xfafafafa 0xaaeeaaee00000000) (f8 0xfff0fff0fff0fff0 0xff00ff00ff000000 0xffff0000ffffaaaa 0xfffffffff000f000 0xfffafffafffafffa 0xff00ff55ff55ff 0x33003300ff00ff 0xafafafafffffffff) (f8 0x3333333333333333 0xffaaffaaff00ff00 0xfcf0fcf0fcf0fcf0 0xfaa0faaaaaaaaaa 0xffffcccc 0xc000c00cc00cc00 0x770077ffffffff 0xccff00ffccff00ff) (f8 0xffffffffff00ff00 0xfffff000fffff000 0xee00ee00ee00ee00 0xffffffff33333333 0xff00ffccffccff 0x55005500ffffffff 0xff00ccffffcccc 0xf0f00000ffffffff) (f8 0xaaffaaffaaffaaff 0xffff00ffffff00ff 0xffccff00ffccff00 0x55005500ff00ff 0xf055f05555555555 0xcccc00cccccc00cc 0x155015511551155 0xf0fcf0fcf0f0f0f0) (f8 0xeeeeeeeeeeeeeeee 0xf0f0f0f000f000f0 0xaa00aa0000000000 0xaaaaa0a0aaaa0000 0xff88ff8800000000 0xf3f3f3f333333333 0xe0a0e0aeeaaeeaa 0xfafffaffaaffaaff) (f8 0xfffff0f0fffff0f0 0xf0f00000f0f00000 0xff00aa00ff00aa00 0xf0f0000000000000 0xffccffccff00ff00 0xffff0c00ffffcc00 0x88888888ffffffff 0xfff0fff000f000f0)) (N (N (f8 0xff00ff00ff00ff 0xffffcc0000ff0000 0 0 0 0 0 0) (L 0xffffcccccccccccc) (L 0xf0fcf0fc00cc00cc) (L 0x77777777) (L 0xfcfdfcfdccddccdd) (L 0xeeeeeeee) (L 0x55ff55ff) (L 0xa0ffa0ffa0ffa0ff)) (f8 0xf0f0f0f0ffffffff 0xfffff0a0fffff0a0 0xffffff00ff00ff00 0xfcfcfcfcdddddddd 0xffc0ffc0ffc0ffc0 0xf000f000550055 0xfcfcfcfc 0xaaeeaaee00cc00cc) (f8 0xffffcc00ffffcc00 0xffccffccffccffcc 0xf000f000f000f 0xffffff00 0xffffa0a0ffff0000 0xff0fff00ff0fff 0x330033ffffffff 0xc0c0c0c0ffffffff) (f8 0xfff0fff000000000 0xff00ff 0xfcfcfcfc00000000 0xcc00cc00ff00ff00 0xfffff0f0 0xe0e0e0eeeeeeeee 0xaa00aa00000000 0xccffccffffffffff) (f8 0xf0f0f0f00000000 0xffffffaaaaaaaaaa 0xfa00fa00fa00fa00 0xfffffffff 0xff33ff00ff33ff 0x88cc88cc88cc88cc 0xff00ff00f000f0 0xf0f0f0f000a000a0) (f8 0xf000f00000000000 0xfffff0f000000000 0xfffff000ffff0000 0xff00f000ff00f0 0xf0f0f0f0fffff0f0 0xcccccccc00cc00cc 0x303030333333333 0xf0fcf0fcfcfcfcfc) (f8 0xcc00cc00cc00cc 0xf0f5f0f5f0f5f0f5 0xc0c0c0c000000000 0xcc00cc00ffffffff 0xffa0ffa000000000 0xfafffafffafffaff 0xf000f00aa00aa00 0xff000000ff00ff00) (f8 0xffffffffcccccccc 0xf0f0f0f0f000f000 0xff00f000ff00f000 0xf0f0f0f030303030 0xfff0ff0000000000 0xffffa0a0ffffaaaa 0x88aa88aaaaaaaaaa 0xfff0fff0ff55ff55)) (N (N (f8 0xf0f0f0f000000000 0xfffff0f500550055 0 0 0 0 0 0) (L 0xf0a0f0a000000000) (L 0xffaaff00ffaaff00) (L 0xf000f00ff00ff) (L 0xfcfdfcfddddddddd) (L 0xaaaaaaaaaa) (L 0x5f5f5f5f) (L 0xaa00aa00ff00ff00)) (f8 0xfcfcfcfccccccccc 0xffffffff88888888 0xff000000ff0000 0xfefefefeeeeeeeee 0xffcccccccccccccc 0xf000f0f0f0f0f0 0xffccffcc 0xaaff00ffaaff00ff) (f8 0xaaaaaaaa00000000 0xf0f0f0faaaaaaaa 0xf000f000f000f0 0xff000000ff00 0xfffff0f0ffff0000 0xff55ff00ff55ff 0x3300ffffffffff 0xc0ccc0cc00cc00cc) (f8 0xffff0000ffff 0xf0f0f0f0 0xffa0ffa0ffa0ffa0 0xccffccffccffccff 0xff00ff00ff 0xf000f0000000000 0xcc00cc00000000 0xce0ace0aeeaaeeaa) (f8 0xffffffff00550055 0xffffffff00cc00cc 0xfaaafaaaaaaaaaaa 0x55ffffffff 0xf0f0f0f0fff0fff 0x88ff88ff88ff88ff 0xff00ff33ff33ff 0xf0f0f0f000f00000) (f8 0xff00ff00ffaaffaa 0xffffffffffff0000 0xfffffc00fffffc00 0x3ff03ff33ff33ff 0xf0fff0f0f0fff0f0 0xccffccff00ff00ff 0x30f030f33ff33ff 0xf0ff00fff0ff00ff) (f8 0xffffa0a0ffffa0a0 0xf0fff0ff00ff00ff 0xccccccccffffffff 0xccc0ccc0cc00cc00 0xffa0ffa0a0a0a0a0 0xfcfcfcfcccdcccdc 0xf030f030f030f03 0xff000000ffffffff) (f8 0xaa00aa00aa00aa00 0xffff8888ffff8888 0xffa0ffa0ffaaffaa 0xf0f0f0f050505050 0xfffafffaf0f0f0f0 0xffffcc08ffffcc88 0x88ff88ff00000000 0xffff00ccffff00cc)) (N (N (f8 0xff00ff0000000000 0xfffff0ff00000000 0 0 0 0 0 0) (L 0xcccccccc) (L 0xffffcc0000000000) (L 0xfff0fffaaffaaff) (L 0xfeaafeaaeeaaeeaa) (L 0x33ff000033ff) (L 0xa0a0a0a0) (L 0xaa00aa00ffffffff)) (f8 0xf0f0f0f0f0f0f0f 0xeeaaeeaaeeaaeeaa 0x55555555ffffffff 0xff0aff0a00000000 0xffccffcc00000000 0xfc00fc00cc00cc 0xaaaaaaaaa 0xaaffaaff00550055) (f8 0xcc00cc00cc00cc00 0x55555555 0xf0f0f0f0a0a0a0a0 0xcc00ccffffffff 0xffffffffa0a0a0a0 0x3030303ffffffff 0x3f003fffffffff 0xc0ffc0ff00000000) (f8 0xff00ff00ffffffff 0xa0a0a0a0aaaaaaaa 0xffff0000ffffffff 0xf0a0f0a0ffffffff 0x50005ffffffff 0xf030f03ff33ff33 0xcc00cccccccccc 0xcecececeeeeeeeee) (f8 0xffffffff00ff00ff 0xf500f500550055 0xfc00fc00fc00fc00 0xff000000ff 0xfff00000fff0000 0xaaeeaaeeaaeeaaee 0xff00ffaaffaaff 0xf0f0f0f0f0fff0ff) (f8 0xff00ff00000000 0xf000f000f000f00 0xff00ff00ffffff 0x505050555555555 0xfc00fc0000000000 0xf055f055ffffffff 0x30f030fffffffff 0xf0fff0f000ff0000) (f8 0xa0a0a0aaaaaaaaa 0xfafafafafafafafa 0xeeeeeeee00000000 0xccc8ccc8ccc8ccc8 0xffaaff0000000000 0xff00ff00fff0fff0 0xf0f0f0fafafafaf 0xff00ff00f0f0f0f0) (f8 0xcccccccc88888888 0xffffaaaaaaaaaaaa 0xffaaffa0ffaaffa0 0xf0f0f0f0fcfcfcfc 0xffffcc00ffffff00 0xffffffff00aa00aa 0x8a8a8a8aaaaaaaaa 0xffff00ff00ff00ff)) (N (N (f8 0xffaaffaaffaaffaa 0xfffff0fffffff0ff 0 0 0 0 0 0) (L 0xf0f5f0f500550055) (L 0xffffcc00ffff0000) (L 0xaaaaaaaaffffffff) (L 0xff00000000000000) (L 0x5555ffffffff) (L 0xaa00aa00) (L 0xaa0aaa0aaaaaaaaa)) (f8 0xffaaffaa00000000 0xf0fff0ff00000000 0xf0f0f0f0fff0fff0 0xfffafffa00000000 0xffccffcccccccccc 0xff0000ffff0000 0xf0affaaffaa 0xaaffaaffffffffff) (f8 0xffffffffaaaaaaaa 0xffffffffff 0xf0f0f0f0c0c0c0c0 0xff00ff00ff0000 0xfffffffff0f00000 0x357035777777777 0x5500550f5f0f5f 0xc0ffc0ffc0ffc0ff) (f8 0xf0a0f0a0f0a0f0a0 0xf0f5f0f5ffffffff 0xffff0000 0xf0f0f0f000c000c0 0x5500ff005500ff 0xf0f0000ffff0000 0xf000f000000000 0xcfcfcfcfffffffff) (f8 0xf0fff0fff0fff0ff 0xf5f0f5f0f5f0f5f 0xfcccfccccccccccc 0xf0fffffffff 0x8888888800000000 0xaaffaaff00ff00ff 0xff00ffcccccccc 0xf0f0f0f0ff00ff00) (f8 0xff00ff00 0xf0a0f0aaaaaaaaa 0xf000f00ff00ff00 0xf000f00ffffffff 0xfcf0fcf000000000 0xf0f0f0f0aaaaaaaa 0x3ff03ffffffffff 0xf0fff0f0fffff0f0) (f8 0xaaaa0000aaaa0000 0xfff0fff0f0f0f0f0 0xf000f000ffffffff 0xcccccc88cccccc88 0xffaaffaaf0a0f0a0 0xff0fff0fffaaffaa 0xf0f0f0fff0fff0f 0xff0aff0aaaaaaaaa) (f8 0xaa00aaaaaaaaaa 0xaa00aa00aa00aa 0xffff000000ff0000 0xfa00fa00aa00aa00 0xffffff00ffffffff 0xffffffff00f000f0 0x8c8c8c8ccccccccc 0xffff00ffffff0000)) (N (N (f8 0xf0f0f0fffffffff 0xffffff0000ff0000 0 0 0 0 0 0) (L 0xff000000ff000000) (L 0xfffffc00ffffcc00) (L 0xcc08cc08cc88cc88) (L 0xff00ff0033003300) (L 0xa000aaaaaaaaa) (L 0xc0c0c0c0) (L 0xaaaa00aaaaaaaaaa)) (f8 0x55005500550055 0xf000fffffffff 0xf5f5f5f555555555 0xffff0000ffffff00 0xfff0ff00fff0ff00 0xff00ff00aa00aa 0x5000500550055 0xafaaafaaaaaaaaaa) (f8 0xffffff00ffffff00 0xcc00cc0000000000 0xf0f0f0f0f0f00000 0xffffff00ffffff 0xfff0fff0 0x3ff03ff03ff03ff 0x5500ffffffffff 0xcc0ccc0ccccccccc) (f8 0xffaaffaa 0xf0fcf0fcf0fcf0fc 0x33ff33ff33ff33ff 0xfff0fff0fffafffa 0x77007700770077 0xf0f0f0f5f5f5f5f 0xfa00fa00aa00aa 0xf055f05500550055) (f8 0xa0a0a0a0a0a0a0a0 0xfff0fff00550055 0xff00ff00aa00aa00 0x3333ffffffff 0xcc00cc00cccccccc 0xaaffaaffaaaaaaaa 0xff00ffff00ff00 0xf0f0f0f5ffffffff) (f8 0xf000f000ff00ff00 0x5500550055005500 0xf5f0f5f5f5f5f5f 0x33333333ffffffff 0xff00cc0000000000 0xf0fcf0fc00000000 0x5050f0f5555ffff 0xf0fff0fc00000000) (f8 0xfff0fff0ff00ff00 0xffffcccc00000000 0xf0f0f0f000500050 0xccddccddccddccdd 0xffaaffaaffffffff 0xff0fff0fffffffff 0xf0fffffffffffff 0xff0fff0fff00ff00) (f8 0xc0c0c0ccccccccc 0xfff0fff0fff0fff 0xffffaaaa00000000 0xfafaaaaaaaaaaaaa 0xffffffffaa00aa00 0xffffffff00ff0000 0xa0a0a0a0ffffffff 0xffff00ffffffffff)) (N (f8 0xffaaffaaaaaaaaaa 0xffffccccffffcccc 0xffffff00ffff0000 0xf000f00055005500 0xff00ff00cc00cc00 0x55005f0055005f 0xcc00cc00 0xaaaa0a0aaaaaaaaa) (f8 0xcc88cc88cc88cc88 0xf0a0f0a0a0a0a0a0 0xff33ff33ff33ff33 0xffffffaa00000000 0xfffafffaaaaaaaaa 0xff00ff00cc00cc 0x5000555555555 0xafaaafaaffaaffaa) (f8 0xf000f000f000f000 0xf0f0f0f055555555 0xf0f0f0f0fafafafa 0xf0a0f0a00000000 0xffffaaaa 0x5050505ffffffff 0x5f005f5f5f5f5f 0xcccc0c0ccccccccc) (f8 0x8888888888888888 0xffffaaaaffffaaaa 0xccc0ccc0ccc0ccc0 0xfffffff0fffffff0 0xff00aa00ff00aa 0xf5f00005f5f0000 0xfa00fa00fa00fa 0xf055f055f055f055) (f8 0xffffff0000000000 0xaaa0aaa0aaa0aaa0 0xff00ff00f000f000 0x33ffffffffff 0xee00ee0000000000 0xc0ccc0ccc0ccc0cc 0xff33ffffffffff 0xf0f5f0f500000000) (f8 0xfcfcfcfcfcfcfcfc 0xaaaaa0a0aaaaa0a0 0xf5f0f5fffffffff 0x88aa88aa88aa88aa 0xff00ff0055005500 0xf0fff0f000000000 0x5ff05ff55ff55ff 0xf0fff0fcf0fff0fc) (f8 0xa8a8a8a8a8a8a8a8 0xfff0fffffffffff 0xf0fff0ffffffffff 0xccffccff00000000 0xffc0ffc000000000 0xff55ff5555555555 0xfaa0faaffaaffaa 0xffaaffaa00aa00aa) (f8 0xf0a0f0affaaffaa 0xaaffaaff00000000 0xfffff0a0ffffa0a0 0xfafaf0f0aaaa0000 0xffffffffcc00cc00 0xffffff 0xa0aaa0aaa0aaa0aa 0xffff0f0fffffffff)) (N (f8 0xff00ffffffffff 0xfffffffff0f0f0f0 0xff00cc00ff00cc00 0xf0a0f0a0ffaaffaa 0xff00ff00ffccffcc 0x5f005f005f005f 0xf000f000 0xaaaaaaaa00aa00aa) (f8 0x5555555555555555 0xfafafafaaaaaaaaa 0xfff0fff0ffffffff 0xfffffff000000000 0xfffafffaffaaffaa 0xff00ff0fff0fff 0xf00ffffffffff 0xafafafaf00000000) (f8 0x550055ffffffff 0xfc00fc00cc00cc00 0xfca8fca888888888 0xf0a0f0a0f0a0f0a 0xffffcc00 0x5ff05ff05ff05ff 0x5f005fffffffff 0xccfcccfccccccccc) (f8 0xcccccccc00000000 0xffffcc88ffffcc88 0xcccccc00cccccc00 0xffffffff0f0f0f0f 0xff00cc00ff00cc 0xfff0000ffff0000 0xfc00fc00fc00fc 0xf0a0f0a0aaaaaaaa) (f8 0xa8a8a8a888888888 0xf000f000ffaaffaa 0xff33ff3300000000 0xffffffffffff 0xeeaaeeaa00000000 0xcc88cc88cccccccc 0xffffffffffffff 0xf0faf0fa00aa00aa) (f8 0xffffffff55555555 0xcccc0000cccc0000 0xa0a0a0a000000000 0xaaa0aaa0aa00aa00 0xff00ff00ffffff00 0xf0fff0fff0f0f0f0 0xc080c08cc88cc88 0xfafffaff00000000) (f8 0xcc88cc8888888888 0xc0c0c0c0c0c0c0c0 0xfafafafa00000000 0xececececcccccccc 0xffccff0000000000 0xffff00ff00000000 0x3377337733773377 0xfff0fff000500050) (f8 0xff0aff0affaaffaa 0xeeaaeeaaaaaaaaaa 0xffffffaaffffffaa 0xfcf0fcf0cc00cc00 0xffffffffff000000 0xfff0fff 0xa0aaa0aaaaaaaaaa 0xffffaaff00000000)))
def p8u4d0:=d3 E 12 1 9 (L 0x1fc)
def p8u4d1:=d3 E 11 10 14 (q [0x27f,0x7dc0fec2fbddec5,0xfb16ed9dbcfae1f3])
def p8u4d2:=d3 E 10 42 24 (N (q [0xc803eac802eac837,0x6ac805eac805aac8,0x19ca2021f31821d3,0x8003f28002f28037,0x728005f28005b280,0x19d28033e20001fa]) (q [0x1003fa1002fa1037,0x7a18059b1003ba10,0x2ba10373a0005fa,0x2019db6003da6002,0xda60375a6005da60,0x59a2033eb1833cb]) (q [0x11fb000ddb,0x2002fb1802db0003,0xfa20377b18375bd8,0x37ad8027a2005bb]) Z Z Z Z Z)
def p8u4d3:=d3 E 9 56 34 (N (q [0x202000bc,0x8608002d220200dd,0xc860803752202001,0x6ca001003f118200,0x1648808019d22020,0xcf88608033c2000,0x27e8000007da00,0xfe4000002f90,0x17e4000005b9]) (q [0x20180dd6,0x88060059a600400f,0x6580100399001801,0x76400c811ea00320,0x372880c802ea1832,0xb2880c8376a183,0x20dd2880c805aa18,0x320162880c819ca0,0x20047c800800dd2]) (q [0x1000be,0x88010373a000c016,0x686010029a001001,0x6e9001002ba00040,0xee46010371a0008,0x16e8001003f9000,0x400be4006011da20,0x1800b6800000dda0,0xc00b68006003d9]) (q [0x8,0xbe8001802da001,0xdde80030375a20,0x36009e860d8025a2,0x400ae8000011fa]) Z Z Z Z)
def p8u4d4:=d3 E 8 13 33 (q [0x4005b9400,0x8015c801000be400,0xc023b200300599c0,0x2002cca018016640,0x23f200000dd90,0x10017c800600b64,0x400b7200180599])
def p9u3d0:=d3 E 12 1 9 (L 0x1fb)
def p9u3d1:=d3 E 11 22 15 (N (q [0x5bf68fed4fd8,0xbfb07f40be9bfd37,0x7a0bf416e8cfd19d,0xa67f4cfa90fd21f2]) (q [0x4fdc3f,0xb0ff61f6e0fda7fb]) Z Z Z Z Z Z)
def p9u3d2:=d3 E 10 173 27 (N (N (q [0x10007f22000b,0xe44002fc88005b91,0x33f22006764101,0xf910821f203043e,0x406087488010f918,0x21f216043e42208,0x7c85010f9080ddf2]) (q [0x3007b40600b,0xe80c016d10002fa1,0x3005f42c00fe8440,0x1fd0a003fa05007f,0x40016fe87001fd00,0x39fa0016ff41400,0xf68000aed00089fa]) Z Z Z Z Z Z) (N (q [0x3067d4060cf,0x284c19f570833ea1,0x6067d4220cfa8141,0x9f547833ea04043f,0x406087e80c10ed09,0x821f2000c3f42208,0x7e81410f9000ddfa]) (q [0x9ff600727,0xe8001afd80125fa0,0x3053b600095ec009,0xefd0001bfb00035f,0x60a026ec1403ed80,0x1feb0003bf40800,0xfe810017d10802fa]) Z Z Z Z Z Z) (N (q [0xc1b3b41800f,0x643002ec86005990,0x4067f4060cf68801,0x9f5001c3fa14067d,0x40047fe86401fc8c,0x802f91900bf23201,0x6e41019f510833ea]) (q [0x3809f30,0x1fe608047e8000,0x8fd000b5fa0001bf,0x40801f6c2c03e581,0x80dda0001bb40077,0x7e810137d80119fa]) Z Z Z Z Z Z) (q [0x11033b40a067,0xe8006cfd06003f90,0xc005f218017e4300,0x2dc82019da21033b,0x440067684c0ced00,0x45dae0033b42c06,0x768500ced02819da]) (q [0x300b7406016,0x688002dd09805ba0,0x20b37448016e9a40,0x2dd12805ba020cb7,0x452016e80801dc81,0x37b90000bf20806,0x7e80c0ced001c1fa]) (q [0x2000bf426017,0xe8002cfd12005fa0,0x93f42c016e8006,0x9fd08805ba1400b7,0x40a016e80025fd00,0x65fa000a7f40400,0xfe408017c81037f9]) (q [0x1b007f23600b,0xe4101bbd108377a0,0x306ef4060dd68801,0xbbd098377a1106ef,0x4280dde8141bbd0d,0x9a77a0400bf40801,0x6e88402dd01805da]) (q [0x27f42c00b,0xe844017d0a002fa0,0x5005f40216be8700,0x17d008b6fa0a005b,0x402223e804097d00,0x3f90406ff4060d,0xf68581bbd001a7fa]))
def p9u3d3:=d3 E 9 425 37 (N (N (q [0x177f90011c087c81,0x3043a41601821c,0x28e00c10e90025e0,0x86c800fb043a4600,0x2020f20009c10f90,0x34087c8c011043,0xe4060a021d200048,0x10b902020376c80c,0x101bba40014821f1]) (q [0x1603,0x1ec8a01800f641,0x40c007b21836003d,0x91c03001ec800180,0x4f640006033b2000,0x3003d90000006ec8,0x201801764100c00b,0x3242060059920030,0x2ec898180176400,0x2200bb24806005d9]) (q [0x300,0x801ec8180400b648,0x2005f22601002f,0x9000b001fc800580,0xbe49002005f2001,0x2002f91600801dc8,0xd200fe44402007,0x722801003b905008,0x1dc8000416fe470,0x2007720012803f9]) (q [0x144bd000064f7680,0x63f40006830f,0xa00000187d0000a0,0x46e8000501bb4000,0x371ea000100edd0,0x60776800001cb,0xb40003803f207010,0x1790000e00bc810,0x8005f20801802da]) Z Z Z Z) (N (q [0x304,0x2cc80060016e49,0x41000b72000101db,0x9040400cfc818200,0x67640030033f2220,0x8019d9050400cf88,0x20367e41010033,0xb20018019d900040,0x22ec828200674440,0xc1b3b200bb809f2]) (q [0x23,0xcec80008117680,0x13089b400060b7d,0x90009c0ced000240,0x6568000d033b4000,0x6818da050100ccd0,0xa11768000f033,0x9400001b1da00030,0xeec8201800f6400,0x22007b20011002d9]) (q [0x3,0x4025d02806016680,0xf00b54000009bf,0xa0009402dc800061,0x9768000017bb4000,0x1065b90001029dd0,0x614f6800001ff,0xf40014805b904008,0x1dc8200400be410,0x2005724201002b9]) (q [0x1,0xc03e980006047680,0x36ab94000580dc,0xa0000c3ee5000061,0xa768000401bb4000,0x307dca0001834ed0,0x6037640013021,0xf40002118fa00000,0x55fd00000277e800,0x1401bb400090075b]) Z Z Z Z) (N (q [0x1104,0x1fc8282000fc40,0x6e007f20005021d,0x911040017c800dc0,0xbe42810005b2004,0x6002f90404002dc8,0x182001764003000b,0xf22208005b9001b8,0x2dc8004a087e400,0x3bf20608005b9]) (q [0xc00,0x4097c8000c00be41,0xc00b7222060059,0x90503002dc800d80,0x16e40c0c00b32007,0x5b92503002cc8,0x4496e41c04033,0xa40003819d204030,0x8ec800180476400,0xc16bb20809818da]) (q [0x1,0x802ec801dc017e41,0x13009740046005f,0x90000c2ced000041,0x66e4000400b74000,0x9fa0000071ed0,0x48016e4002700b,0x740034805b900068,0x2dd018280166800,0x1200a740006805ba]) (q [0x2093f20000049f90,0xe047c800040f7,0xe4000407bf200000,0x3df900008047e400,0xfbd40000069fa]) Z Z Z Z) (N (q [0xc,0x47d00034087e80,0x30047f40008125f,0x90003410f90001a0,0x83c81404043640a0,0x1821d2000c005f90,0x1e0878800041bb,0x7400018ddda04040,0x17c8182000be40c,0x10005b20018002f9]) (q [0x1,0x402dc80018047e40,0xfb4000d019d,0xa050100cdd000180,0x77e4100c005f2060,0x6002d900380017c8,0x881800f64140c007,0xf20036003f900030,0x9fc80000037e414,0xc005f20036002f9]) (q [0x701,0x1bb90000e0ddc81,0x306eb416018374,0xa0404c1b3d000340,0xdde80c1406eb4000,0x68377a000341b3d0,0x28080dce8140306e,0xb400078376a07010,0x2d90000e016c810,0x800b7208018059a]) Z Z Z Z Z) (N (q [0x3,0x41975028080cea81,0x403067940054033e,0xa002a01975478060,0xcf280010023f2000,0x11dfa0004006fc8,0x580608728008e00f,0xb4060800dd900040,0x6ec82026083c800,0x4bf7400001f7da]) (q [0x809dc800042d6e42,0x2007720004005b,0x9030081bcc800047,0x26e4000400bf2000,0x2005b90008402dc8,0x601764002000b,0xf20009805f900090,0x2fc8002c016e400,0x1100b72000a005b9]) (q [0xc016c8004000be40,0x13005f2000b003f,0x90004401fc800280,0xfe40005007f2000,0xe003f90002801ec8,0x100dfe4000606f,0xb200138377a0406c,0x17c8183600b6400,0xd3007f20069802f9]) Z Z Z Z Z) (N (q [0x1406,0x402d48011e016e40,0xc1900b320070805b,0x90027802dc838080,0xcf880007067c4000,0x2e3ea0400c19e50,0x2e201f281013065,0xd40083033ea003e8,0x19e50004e0cfa800,0x1a067d40006833ea]) (q [0x8d3dc8009a016e80,0xc020cb34002f0059,0xa030a402cd000fe0,0x16e80c0200732041,0x6003b96900801dc9,0x280400ee4000216f,0x7214010039900028,0x2cc8106400ee400,0x2113725201003b9]) (q [0x39,0x17c8012400be40,0x12004f4004f002f,0x90003c01750001c0,0xbe4140a005b4380,0x5002da11004097d0,0x280204bc8000a025,0xb40002003f900010,0x17c8004200be400,0x3007b20001802f9]) Z Z Z Z Z) (N (q [0x106fd000007d7680,0xc140679400090336,0xa00000a8fd000005,0x43e8008f00fb4080,0xc802f903064016c8,0x1c200be4008f007,0xf20047802f9003b8,0x17c82032016e40c,0x1900bb20070805f9]) (q [0xa,0x4017c8100204be40,0x1169f21001002f,0x900020017c820040,0xdee4000600b72160,0x18058a0301802cc8,0xc0166400ee00b,0x720046005b903008,0x2ccd00038016e400,0x7100b34000105bb9]) (q [0x1c00,0xc016d0003801f680,0x1c005f200008b6f,0x904028016d000060,0xb68001c02bb4000,0x2015da00028136d0,0xa05768000a005,0xb20000888f900010,0x97d0002204fe800,0x5027e40000812f9]) Z Z Z Z Z) (N (q [0x1603,0x2cc8a018016641,0x40c00b3218360059,0x92003002cc898180,0x1664002200b33c00,0x6005990c0082ccc9,0x201801665a40c00b,0x3218010659929030,0x2cc860044966400,0x19023f2000c80dd9]) (q [0xa00,0x801ec80014017640,0x32007f20001089f,0x9000a401fc800040,0x4fe4000016bf2000,0x4005f90002001fc8,0x47e40069005,0xf2040085af900094,0x17c8500400b6400,0x32005f20400888f9]) (q [0xb00,0xc01650180c00b640,0x27005f40072003f,0x900068017d001240,0xfe40c14005b4000,0x90037a0027801fc8,0x1a00be81404005,0x740a01802da0003c,0x1f50001c00fe400,0x10b5f20002002fa]) Z Z Z Z Z))
def p9u3d4:=d3 E 8 322 43 (N (N (q [0xc004031f20,0xd02006764030044,0xceca80808019b10,0xc005033e2000060,0x367e40300100c6c8,0x18044d9501010,0x332201800a06744,0x504022e8806006,0xd9d900c01a041e4,0x9006085480040a,0x410d8800614821d1]) (q [0x3005b20,0xd01800b65404030,0x15c8000001dbf90,0x100c025f2008818,0x4f6400503009f88,0x36013f90000ed,0x5f2a0600204bc4,0x6c004097c80001f,0x2e9000034005f2,0xd0180166400000,0xc02cc809a0600599]) (q [0x7007e20,0x380800bc400001c,0x178800801802d90,0x2c030059200004e,0xbe4000068017c8,0x60a002d9000012,0x6f200001a00be4,0x5010015c800a01,0x802d900000f007d2,0xe00600b6400402,0x8016c800e0183752]) Z Z Z Z Z) (N (q [0xa231b20,0x18008012e401a040,0x2dc806008805b90,0xc6e00b32000060,0x12fe40000100edc8,0x181dd900008e,0xb7360182001624,0x8e00c02cc80007d,0x8059900c02500b72,0x1804076640001c,0x802cc800047019d9]) (q [0x1c0400b620,0xe016c400400c,0x2cc800809804b90,0x400b7200004e,0x16e400006802dc8,0x60a00599000012,0xa7200001a016e4,0x34025c800a01,0x8059900000f00b52,0x182776400503,0x8dc80080601db9]) (q [0x700a005b20,0x3404be8000248,0x9fc800007013f10,0x4401025f2002802,0x4bc4000028096c8,0x2a802f900004e,0x5f20000e400b64,0x60017c800000,0x30f900280e005b2,0x4900204be400e00,0x40978800a05012d2]) Z Z Z Z Z) (N (q [0x141001ba20,0xdc046e40001b8,0x6ec800047002f9b,0xc1000592047006,0xb640004bc015c8,0x7d802d9006810,0x5f201802200be4,0x300140178800837,0x2b9000c6e005b2,0x600536400502,0x810e88000b0802f9]) (q [0x8200b340,0x3004196640006cc,0x2cc805203005990,0x16100b72000010,0x16e400a0082ccc8,0xbc0100399000002,0x35372000242016e4,0x2500809dc801404,0x599000c0800b32,0x40041eec400000,0x83dd8800014811b9]) (q [0x1c08005e20,0x207a00bc400700c,0x16900061f002c90,0xc34005b2000000,0x2afe40000004efc8,0x24018025a000c9e,0x5b200201c00ae4,0x3038016c800039,0x3d9000000063f2,0x1a0536800002,0x80eec800a05002d9]) Z Z Z Z Z) (N (q [0x30501900b120,0x150016e40002a0,0x25c811e01805990,0xfa00b3200193c,0x166400700c19e10,0x160800dc900008e,0x1bb2000000d26e4,0x1b4ec800018,0x10f900001013bf2,0x600d3e80000c,0x92fc800a08011b1]) (q [0x2802025b20,0x501000b640080f4,0x17880001e802f10,0x8025f200007c,0x16a40000d002dc8,0x160300589000c3e,0xb1200186801664,0x60f802c4800c1a,0x5990018020b332,0xe006016640006d,0x402cc800076805b9]) (q [0x4000f340,0xe03748000018,0x8ec80002000d9a0,0xb01b92000118,0x43e400004806ad0,0x1a895a00009e,0x1bb200001a2eb68,0x174186d000006,0x830f90000000ffb4,0x10076e400000,0x45ed00000301dd9]) Z Z Z Z Z) (N (q [0xd800b320,0x984401264022008,0x2ccc80fe06005990,0x487f200a032,0x372401200c19a50,0x1a9f90000a8,0x351f20000006a3e4,0x23c06ec800083,0x2f90000fa005b2,0x15000be408f00,0xc016c800083005b9]) (q [0x7f005f20,0x200404ae4011008,0x9dc800a01013b10,0x25027f2001810,0xb6400002808ec8,0x1811d9000013,0x21f200000a046e4,0x203df8800004,0x2f900005e005b2,0x1a800be400048,0x4017c804a00812f9]) (q [0x1,0xc08f8800001893d2]) Z Z Z Z Z) (N (q [0x1401bb20,0xa03764000018,0x3ee4800003069d97,0x100c00b22003818,0x1645013030024c8,0x81100599004c22,0x9b200201801664,0x2703002cc802406,0x51900340c00b32,0x68180126400508,0x802cc801e0600589]) (q [0x4802006720,0x680400ae5403008,0x14c801e01003a90,0x23f2002004,0xae4000134017ca,0x14010029900282c,0x5b200e01401664,0x402802cc800a05,0x599000c32005b2,0xbc00f640040a,0x4015c800614802d9]) Z Z Z Z Z Z) (N (q [0x1022005b20,0x3764027030,0x16c802406003590,0x340c005b2002844,0xb6400f03001e48,0x6c003d900000c,0x3b7b200e04400b64,0x88096c800a06,0x13d100306c027b2,0x181a76400007,0x6ec80000200dd9]) (q [0x4d00b720,0x41768000018,0x32ec800601065990,0x5e00b32000052,0x37640030a402cc8,0x3f805b9001c02,0x762e0200400ac5,0x3008014c800616,0x2d9000004005f2,0xe200b6402700,0x8015c803401002b9]) Z Z Z Z Z Z) (N (q [0x1c0c023a20,0x20181ef4400c020,0x3de880000607bd10,0x4c0c021b2000044,0x4764000230226c8,0x60abd900000c,0x63b200001a6bb68,0xd030186c800a06,0x119900000d089b4,0x20180766400008,0x80eec800e06003d1]) (q [0x1002127620,0x3810016c4004008,0x3dd8800e01805920,0x100600b32002118,0x12e40000182cec8,0x60105999000071,0xb320000042aee4,0x84edc802803,0x59900480300a34,0x40c6e400d00,0x8185c800a0300599]) Z Z Z Z Z Z))
def p9u3d5:=d3 E 7 41 42 (N (q [0x284404,0xb440000380dd1000,0x24035640000007f,0xd90000800366401a,0x6b80499006844012,0x64000002b9d90000,0x60273e406002814d,0x1018034012e40000,0x8bd90000063266,0x4000228059901803,0x40636406002844d1]) (q [0x900600,0x96400e0300591009,0xc0146401a2e804,0x9900007e01664000,0x4100599e0180400a,0x4401a05004990001,0x400b6403401012b,0x90002b80166400e0,0x1805910090060146,0x403406012d90001a,0xe0c36400011030d9]) (q [0x30c9990200,0x600a6400022802d,0x900281404b440002,0xe830d90000140c36,0x400027012f900501,0xc04b4400e01802d1]) Z Z Z Z Z)
def p10u2d0:=d3 E 12 1 9 (L 0x1fa)
def p10u2d1:=d3 E 11 35 16 (N (q [0x2ffa23fa29faa5fa,0x77fa0bfaf1fa5ffa,0x4dfae9fa3ffa63fa,0x3f902f905f905b9]) (q [0x43fa07fa07da91fa,0x41fa75fa27fa2bfa,0x8dfa2dfaf3fa73fa,0xe1fa8ffa6bfabffa]) (L 0x83fad7fa09fa) Z Z Z Z Z)
def p10u2d2:=d3 E 10 387 28 (N (N (q [0x1a805b92f805b901,0x117b934805b93c00,0x5b917805b913005b,0x93a005b901127b91,0x2805b90f805b9188,0x5b901065b96d805,0xb9010fbb914805b9]) (q [0x3c803f91c803f938,0x3f923803f91a80,0x3f92f803f90093bf,0x90013bf94e003f90,0xb803f908803f90a0,0x3f929003f91d803,0xf902803f90085bf9]) (q [0x173fa0202ffa01,0x82fda00055fa001a,0x3fa0a82ffa000c37,0xa000fdf908835fa0,0x35fa08809fa088,0x7da08841fa08827,0xfa0a823fa001bffa]) (q [0x115,0xfa00085ea000f9f2]) Z Z Z Z) (N (q [0x14805f920805b935,0x805b901805b90180,0x59924005b910005b,0x91d005b909805b90,0xa805b901059b9120,0x5b93c805b91c805,0xb938005b923805b9]) (q [0x1803f901803d901,0x802f901802d92400,0x3f924002f910003f,0x910002f91d003f91,0xd002f909803f9098,0x2f90a803f90a802,0xf923003f90b003f9]) (q [0xb0737a020e1fa01,0x8e1da00153fa000e,0xdfa23809fa23807d,0xa00111fa0b08f7a0,0x206bfa0186bfa018,0x6bda00107fa0017d,0xfa2f809fa2f807da]) Z Z Z Z Z) (N (q [0x29005b91d805f91d,0x805b902805f90280,0x5b93c005f917805f,0x913005f93a005f90,0x1127f912805f90f8,0x5f918805f901065,0xf96d805f9010fbf9]) (q [0xa03fea0283ff200,0x113fa02063fa0186,0x3fa01863da00169f,0xa00143fa20803f92,0x802f935803f9358,0x2f902003f902002,0xf910803f910802f9]) (q [0x4ffa0b0837a0b,0x9fa0b007da0b02,0x7fa00141fa0b08d7,0xa020f3fa018f3da0,0x22bfa0021dfa000,0xd5fa1c809fa1c807,0xda00175fa000dffa]) Z Z Z Z Z) (N (q [0x3c805f91c805f938,0x5f923805f91a80,0x5f92f805f901117f,0x900117f934805f90,0xb805f90b805b9088,0x5f908805b90a005,0xf90a005b929005f9]) (q [0x161fa00229fa00,0x677a0284dfa0013,0x7fa020e9fa00171f,0xa3a007da00145fa0,0x223fa0203ffa018,0x3fda1003fea0024b,0xfa00097fa000f77a]) (q [0x24026fa2c827fa00,0xb3fa0014dfa0012,0x9da00079ea0a809f,0xa0a807fa0a807da0,0xa9f90208dfa020,0x8dba00281fa23007,0xda001adf90b04ffa]) Z Z Z Z Z) (N (q [0x2005b910805f910,0x805b901805f90180,0x5d924005f910005f,0x91d005f909805f90,0xa805f901059f9120,0x5f923005f923005,0xb90b005f90b005b9]) (q [0x281df90001df902,0xf1fa018f1da0016,0x5fa00183fa00215f,0xa0205ffa00135fa1,0x7807da00149fa028,0x5ffa0006ffa0204d,0xfa1084dfa0184dda]) (q [0x180dd90000dd900,0x14ffa24009fa2400,0x7da02041fa01841d,0xa00273fa0020ffa0,0x12bda1d009fa1d0,0x8fa1d007da02027,0xfa02026fa01827da]) Z Z Z Z Z) (N (q [0x3c002f917802f913,0x2f93a002f9008b,0x6f905002f905002d,0x90f802f918802f90,0x888f959802f9008,0x12f962802f920805,0xf935805f902005f9]) (q [0x2400bfa02841fa02,0x827fa0a80bf20018,0x1fa1c80bfa0283bf,0xa0283bda0003bda0,0x281fea0001ffa000,0x1fea0282ffa0282f,0xba0880bfa02877f2]) (q [0x28007fa0180df900,0xdf920807da3580,0x7da02007da10807d,0xa019f3da89807da0,0x1855da1b007da019,0x65da05807da05807,0xca01961da28007da]) Z Z Z Z Z) (N (q [0x3c802f91c802f938,0x2f923802f91a80,0x2f92f802f90093af,0x94e002f90b802f90,0x8802f90a002f9290,0x2f91d802f902802,0xf90085af90e002f9]) (q [0x29009fa29007da29,0x29ea02077fa0187,0x7fa01877da00163f,0xa0027dfa0281bfa0,0x1bfa0281afa000,0x1afa02809fa02809,0xba02807fa02807da]) (q [0x3809f20000ffa00,0xff202011f90001,0x1f9108f5da000f5d,0xa10809fa10809ba1,0x808fa108b5f9000,0xb5f902007fa0006d,0xfa05807ea00017ea]) Z Z Z Z Z) (N (q [0xe003f93c003f917,0x803f913003f93a00,0x3f9008b7f905003f,0x905003d90f803f91,0x8803f900889f9598,0x3f900813f962803,0xf923002f90b002f9]) (q [0x886bfa0013ffa08,0x8cffa000cffa0202,0x9fa01829fa01829d,0xa000adfa0027ffa0,0xa027fa00025fa090,0x297a000257a00133,0xfa00099fa00219fa]) (q [0x1d1f9000a3fa00,0xa3ba0012dda2080,0x9fa35809fa0220bf,0xa43809fa0010ffa0,0x2055fa3a809fa000,0xebfa020adfa86809,0xfa02163fa03809fa]) Z Z Z Z Z))
def p10u2d3:=d3 E 9 1454 38 (N (N (N (q [0x18043ee,0xe406010fb990a804,0x3eec400be005b912,0x8043eee40614805b,0x9018520166440148,0x5b9148fe016e400,0x3f805b914826016e,0x44814805b9004020,0x16e400b9005b9148,0x4c016e400b1005b9]) (q [0xc007d,0xa80a0202fba0000a,0x3f7e40a0682fba02,0x81a0bae80a0182f9,0xa0000a156e82a028,0x2fb20282e07ea800,0x28fdb90003402fe,0x82202809ba0000a3,0x3fc80a01877d2000,0x1a077e4000681cf9]) Z Z Z Z Z Z) (N (q [0x1960016,0x64a0018059901804,0xcee64e6018059900,0x4d16e490018059,0x9018400166400b58,0x5b90012a0166400,0x129fb91d0060166,0x4060980599b28260,0x16e400b2805b9001,0x2801664001e005a9]) (q [0x63f7,0x64000a8fdf900000,0x925e4000889df900,0x21e0d7e8000d09df,0x900000277e400088,0x11f90003401f6800,0x880dd90003409be,0x8000a835fa0a8220,0x1f6800088a9f9000,0x687e800001a0fa]) Z Z Z Z Z Z) (N (q [0x27e016,0xe42809805b912028,0x16e40009005b909,0x28014e400090053,0x900132016e400260,0x5b900218017e4a4,0x2005b9290060176,0x4a40a005a9002180,0x16e4a40180599000,0x4196e4081d805b9]) (q [0xc56f,0x6400bb00dd90000c,0x1f764000307dc900,0x3ba037640003069d,0x9003a20376400002,0xa1f900090047e400,0x2400dd90000e107c,0x80010011f9000400,0x37640000323f9000,0xd1fe4000212bda]) Z Z Z Z Z Z) (N (q [0x35806017,0x640801805d902006,0x16644201805d910,0x8060166406150059,0x91b0060166416018,0x5d90580601724a0,0x1805d90014e016e,0x49002005b9020400,0x16e40610005d9002,0x72016e400b5805f9]) (q [0x24f,0xe40003809f20000e,0x27fc8000389fd200,0xe1c7880003893f,0x102010163e400828,0x11f90010e047e400,0x229bf90201016ee,0x40015011f9000ea0,0x47e4002b011f9002,0x1a047e40058811f9]) Z Z Z Z Z Z) (q [0x285e00b,0xe4001b802f900002,0xc53e400198027902,0x84c00be4004d802f,0x91300216be438130,0x2f90037c00be400,0x51002f90022200be,0x40000b12f90a0022,0xdbe40a008b6f90e0,0x22dbe40000b10f9]) (q [0x281400f,0xe4002e003f935814,0xb640805003d902,0x1400b644205002d,0x90000600f6414018,0x2d90000600b6414,0x10002d91d01400b6,0x41409802d90a8140,0xb642c05003d9050,0x5c00f652005003d9]) (q [0x26000f,0xe40095003d900008,0x4efe4000193bd94e,0x800be53801802d,0x90b13800de4080b8,0x2f90182e00b6400,0x15002f9001a200be,0x42a0b802f9000c20,0xde4000d003f9088,0x3400be4000d002f9]) (q [0x10e00f,0xe4003a803f903808,0xfc40003803f900,0xe00fc4000e003f,0x90220a00be50e020,0x2f90010e00be408,0x15002f93a80800be,0x4003a802f9020ac0,0xbe61a02002f9021,0x6200be40e02002f9])) (N (N (q [0x1804196,0x642601065b912004,0x196e40001337b931,0x804196e40031805b,0x931804192e400318,0x4b9003f6016e400,0x2f005b92f0041966,0x4002f00599002c80,0x16e4066d80599001,0xee016e40077805b1]) (q [0x2500a0ed,0x680a0e8cbd90000a,0x32f64000203bda00,0x21f6800000cbd,0x90001a07fa800068,0x1eea0280807ea80a,0x181fca0003a07f2,0x8000181fda000003,0x5e8000201fea000,0x607f280007827ea]) Z Z Z Z Z Z) (N (q [0xf8016,0xc400fe005b90012c,0x166400011abb900,0x6aee41601805a,0x900016016a4a0018,0x5b9000e6016e482,0x180599358060166,0x4067c80599898060,0x1664065900599058,0x601664160180589]) (q [0x8ef,0xe4000028bf90017c,0x23e8002f811f900,0xbe037640002173b,0xa00000a9fe4000b8,0x11f90002e0376400,0xeff9001a2023e,0x80000301f90002e2,0xa7e400308097a000,0xc201d6800020fdf9]) Z Z Z Z Z Z) (N (q [0x8840016,0xe42209805b90a822,0x16e44808805b900,0x1be016e4221a805b,0x90013e016e422338,0x5b9000ce016e408,0xa005b9018280176,0x4002b005f9000240,0x15e4060a005b9018,0x2801664002b005b9]) (q [0x5806037,0x24000580dd900016,0x3724005800dd928,0x603764002800dd,0x90180c1f72406030,0x69d9000820376400,0x3580dd9000080376,0x4001080dd90000c1,0x17640003044d9000,0xcaef6400ff80dd9]) Z Z Z Z Z Z) (N (q [0x2162016,0xe40e02005b903808,0x16c40003805b900,0xe016c40012005b,0x9000f40176442020,0x5b910808012e442,0x3d00599000f40166,0x40001059b9020060,0x16e4001b005b9000,0x16017a48201805d9]) (q [0x852f,0xa80002147f200008,0x3bfe400428097a00,0x8407c8000209fd,0xa000081c7a800038,0x55fa0000824fe40e,0x6808f20380827f4,0x80e02071e20000e1,0x57c800038adf2038,0x824fc40000071ea]) Z Z Z Z Z Z) (q [0xb00216b,0xe59c0085a790019c,0x9e42e0085af908,0x80216be4280085af,0x90280216be51a008,0x5ad90011a00b6400,0x9e802f90024c00be,0x40a0e002b90e0021,0x6be40085002f9003,0xa400be40052002f9]) (q [0x6600d,0xe40a13003f900136,0xfe4083a002f900,0x17000be4e801802d,0x90014400fe400888,0x3f9020022dbe406,0x8b6d9002e800fe,0x40805002f9000060,0xbe40017003f9001,0x2000fe42205003d9]) (q [0x2380800b,0xe48e01802d900110,0xfe40000233f90b,0x8e00de4081a802f,0x90186a00be4061a8,0x2d90010600fe400,0x5f002f92f80800be,0x4be01802d9001720,0xfe4000022ff9020,0x24ebe4060093ad9]) (q [0x650f,0x68000024ffa00114,0xfe40021003e900,0xf800fc40045002f,0x90008400ba4003e0,0x2f1000a200fe400,0x28803b90012c00f6,0x40028802f9000a20,0xae4004b002d9208,0x800be4d602002f9])) (N (N (q [0x2ce016,0xe44adf805b91784a,0x16644a130059912,0x80449e64060f8059,0x91003e016a400928,0x5b900096016e400,0x3d80539002c6016e,0x40618805b9018620,0x1664005a005b9000,0x4a4ee40601065b9]) (q [0xa80a026,0xc82a02807f20a80a,0x1f4800028a9f100,0x67fe8000019ef,0xa000007afa800350,0xbfa1c80a026e80a,0x203bba0009402de,0x800028cbf90001a0,0xef68000683ada028,0x80ee680002887da]) Z Z Z Z Z Z) (N (q [0xbc017,0x64086d805b9019b6,0x1764007b805f900,0x28016e40077805f,0x1020043eee406010,0xfbd9002f8017e422,0x10fbb90000a016e,0x40814805b9018520,0x1764003f805f9028,0x52016c40021005a9]) (q [0x8446,0xe8000025dfa00110,0x1f680000245f900,0x2c3b5e82c238075,0xa00000095e8001a8,0x11f90006a037e416,0x186bca001fe01f6,0x8061a80dd90006a0,0x37640000269fa001,0x6026e80041807da]) Z Z Z Z Z Z) (N (q [0x202e016,0xe40068805f9000c2,0x15e4060b8059900,0x54016e40068805b,0x90a82e016e4480b8,0x5b9000c2014e400,0x12805b900034017e,0x42202005b9000ce0,0x17e4220d005b9000,0x34016e4220180599]) (q [0x16157,0x281601851ca65816,0x1f2800890075a00,0x67c728007e807d,0xa058a001f2800019,0xd9d9020060376406,0x3044d9001f20376,0x4008980dd900006a,0xef64001500dd9000,0x6c03764005900dd9]) Z Z Z Z Z Z) (N (q [0xa2016,0xe4004b005d900000,0x6afe40e02005f100,0xe017c40012005f,0x920808016e4d6020,0x5b90220a016e50e,0x2005b90010e016e,0x40815005b93a8080,0x16e4003a805b9020,0xac016e61a02005b9]) (q [0x8dfe40000159f900,0xa2566e40000159b,0x900114026e800210,0x9ea000f8027c800,0x21d1f9000084b76,0x80085809ea002120,0x27c80002351f9000,0x13fe800550097a]) Z Z Z Z Z Z) (q [0x38800b,0xe40060002f91c80a,0xbe40a0e802f902,0x83a00b64000e802d,0x90281e00ba400078,0x2f90001e00ba40a,0x83cf90000a0f3e,0x4000083cf9000000,0xf3e40a0b802f9028,0x2e00ae42202802f9]) (q [0x20f000b,0xe4063c002d900164,0xbe40060802f900,0x21400fe40817802f,0x90013400be45e018,0x2d90014800fe40a,0x17803f90006e00fe,0x40813002f91084c0,0xbe40613002d9001,0x6000be4008a002f9]) (q [0x697,0xe4083c802f9018f2,0xb64008a802f900,0x21c00fe40035002f,0x91c80800be472018,0x2d90017400fe400,0x37803f9000008d7e,0x42c1c80379020e00,0xbe40638002d9001,0x5200fe4003b002f9]) (q [0x28060ff,0x480a1003fe200096,0x2fc8000f81df100,0x98fe80044809b,0xa0011201f6800000,0x1fea000008f7e400,0x18811f900062037e,0x46c01863da058061,0x8f28061880dd9000,0x62037640002168fa])) (N (N (q [0x3a006016,0x64000133fb901804,0x49e642a01127b912,0x449ee400be805b,0x91289a016e400268,0x5b912806016644a,0x10005b912826016e,0x42a12805b91204a0,0x16e40102805b91c8,0x4a016644a1a805b9]) (q [0x1a01b,0x680a020079a00220,0x1f680a018559a02,0x81601f680a05807c,0xa028a001f480a018,0xdd90000a0376400,0x26bfa0000a53ee,0x8002401afa0001a0,0x9be8000000ff2000,0xa1e788000a81bf2]) Z Z Z Z Z Z) (N (q [0x1003e017,0xa40025805f9000f6,0x15e4280f805a902,0x83e016c40044805b,0x902062016e406188,0x5f9018620176400,0x5a005f900142016e,0x40801065b9018041,0x97640031805f9000,0xc6013e42801065a9]) (q [0x72047,0xe4001c80dd900008,0x5d6e800002a5f900,0x837fe800018dfd,0xa000005e7e8000b0,0xd57a000e0047e400,0x3800dd9000009c7e,0x80054807da000007,0x37e40023811f9000,0xec01b68002380dd9]) Z Z Z Z Z Z) (N (q [0x206a016,0xe4061a805d900106,0x16e4005f005f92f,0x808016e4005c805b,0x9000008ffe408011,0x17b9002fc017e400,0xb005b9002560176,0x40002117f9000084,0x5ee40001917d9348,0x8016e42c3480539]) (q [0x20201f,0x28007f007d200006,0xdb76400019e3da00,0x15401d680052807c,0xa0014601f4800018,0xefd91b00801e6800,0x19e7da000067876,0x80001987d9000b00,0x1f680001851da020,0x1601f28162c007ca]) Z Z Z Z Z Z) (q [0x500204b,0xe40005012f905002,0x4b640005012d900,0x2c23e52e00812f,0x94b80204b64004b8,0x2d900002a0be422,0x62802f90038600be,0x4009b002f90518a0,0xb640045005b9000,0x84017a4003e005f1]) (q [0xc2009,0xe4005a802f9001be,0xbe4221a802f900,0x13e00be42233802f,0x9000ce00be42200a,0x2cf9000028b3e400,0x9002f909028009e,0x4000900279001320,0xbe40026002f9001,0xe400be40000b16f9]) (q [0x4200b,0xe40067003790011a,0xf640002003f900,0x800be43802002f,0x91083800ae438018,0x3d90e00600be438,0x1802d92403800be,0x43810002f90e0260,0xbe4009e803f9002,0x4c00fe40a0e003b9]) (q [0x204b,0xe40823002f90208c,0xae400a0002f923,0x600b640013803f,0x90b04e00be400138,0x2f90b08200de42c,0x20802790b00800be,0x42c01803d90b0060,0xb642c09802f9001,0x4000fe4000b1a5f9]) (q [0xe8037,0x640051007da00000,0xac7e4000019bfa00,0x66be800001e9e,0xa0003e047e4000f8,0xdd900096023e800,0x25806da00000617e,0x4003d8097a000f60,0x1d68060a03fca000,0x240fda80a0203fb2])) (N (N (q [0x18f0016,0x640059005b900182,0x16e400ea805b900,0x134016e45e018059,0x90006e016e400013,0x41b90184c0166400,0x58005b900228016e,0x44c01059b91204c0,0x16e4001980539003,0x84016e4005c005b9]) (q [0xe06b,0xc80006830f900000,0xc3e40006808fa00,0xa047e40a06808b,0xa02808156e8ea028,0x9ba0280e026c80a,0x2011b90000a046e,0x40a02007ba0000a0,0x5fa8000280df9000,0x1a01f680a06806da]) Z Z Z Z Z Z) (N (q [0x136016,0xe4083a005b900170,0x17e4e801805d900,0x144016e40088805b,0x90200449ee400be8,0x5f90280449ee400,0x8805b90204a016e,0x40026805f90884a0,0x16640a12805b9020,0x3e016e4060f805d9]) (q [0x317,0xc800138abf900000,0x2afe4000b0856a00,0x2c047e40013807d,0xa0004e01b682c208,0x75a0002c0376400,0x13826fa000065076,0x8003c811f9000f20,0x37640000275fa000,0x72fe40035008fa]) Z Z Z Z Z Z) (N (q [0x21c016,0xe40035005f91c808,0x16e4005d005b900,0xde017e400001d5f,0x90b072014e408380,0x5b9018e00176400,0x54805b9000ec017e,0x48e02005b9238060,0x17640044005b9000,0x907e42c2380539]) (q [0xc1a7,0xe40045007da00084,0x1f28003e007d200,0x6747640028807d,0xa000a201e6882020,0x6da0010e01f680e,0x2007d20000e01f6,0x80003807d2020060,0x47640001811d9108,0x801b6800018b5d9]) Z Z Z Z Z Z) (q [0x48802049,0xe40048802790b802,0x4be42200812f90a,0x204be40a00812f,0x90280204bc400168,0x12f90e00204be400,0xb0af91580204be,0x40015802f9158020,0x4ae40015802b9178,0x204be44c00812f9]) (q [0x3c200b,0xe4005d002f9000de,0xbe40000a34f90b,0x72009e40054802f,0x90011000be40000a,0x32f90b08e009e400,0x41802f90017200be,0x40000a2ef9002600,0xbe40095002d9003,0xe400be42c4e00279]) (q [0x18000f,0xe47202803f90283a,0xfe40a0e803d900,0x3a00f640a07803e,0x90001e00fe400078,0x3e90000a0f7e400,0x3df90282e00fe,0x40a0b803b90880a0,0xfe4080085af9020,0x216ae4060085ad9]) (q [0x12a00b,0x640000888f902026,0xbe40609802d900,0xb200fe4b209802f,0x9000b200be400530,0x3f90012800f6400,0x1e003e90a80800be,0x42a01802f90a8060,0xb640053002f9001,0x2800b64001e002e9]) (q [0x4c047,0xe400130b5f90004c,0x37640000307f900,0x66025e800198075,0xa02808136e800198,0xb7a0004c077e400,0x265fa00136026e,0x80000291f9000e80,0x47e40002170fa000,0x1f6800002aff9])) (N (N (q [0x4906,0xe4061a805b90186a,0x166400e5805b900,0x17c016e4be018059,0x9000048fee406011,0x17990005845ee400,0xbf005b9002560166,0x400bc005b9348060,0x1664d209805b9120,0xd2016e400b4805b9]) (q [0x58061df,0x28061d80dd900076,0x37640000305f900,0xa026e80002831f,0x900000027e800068,0x87da0000e06fc800,0x6831f9000000c7e,0x40a06886da0281a0,0xc3e40002830f9000,0x1a21b68009d81afa]) Z Z Z Z Z Z) (N (q [0x1e016,0xe40007805a9020f0,0x16e40060805f900,0x214016e40817805b,0x900134017e45e018,0x5d900148016e40a,0x17805b90006e017e,0x40813005b91084c0,0x16e4008a005f9000,0x66015e40a13005b9]) (q [0x2a037,0x6400020a9f900006,0x2a7e400018a9d900,0x8c047e40028809b,0xa03808236c808230,0x11b90008c046e400,0x2fff90008c0376,0x400021adf9000086,0xb6e400019add9000,0x2c2afe4003104ff2]) Z Z Z Z Z Z) (N (q [0x208c016,0xe400a0005b923006,0x16640034805b900,0x4e017e42c02005b,0x90b08c014e42c138,0x5b90004e016e42c,0x20805390b0060166,0x42c09805b91202c0,0x16e40050005b9020,0xf2016e4008a805f9]) (q [0x3c82d7,0x640003807fa0000e,0x1fc80001811f900,0xd7e8001b009b,0xa0000061fe400020,0x17ea0001601f2800,0x19d9f900016037a,0x4002800df9000080,0x37e4000180dd9000,0xc2df64000307de9]) Z Z Z Z Z Z) (q [0x2802223,0xe43800888f900002,0xc3be61000888f900,0x21000be45e00888e,0x905002223640000b,0xcf97e0022236400,0x7e002d9001b400be,0x41459802d9598022,0x23a42c00812f91c8,0x204be4be00812f1]) (q [0x880204f,0xe40a00813f100056,0xfe40015803b900,0x1404fe40005013d,0x90012e00f6408628,0x2f90198a00b6400,0x9802f90026c00fe,0x400f9802f9001400,0xbe42c009a4f9000,0x2693e40087002f9]) (q [0x27c00b,0xe40006803f90281a,0xbe40006802f902,0x80800ee40a02002f,0x90280800ae40a018,0x3f90280600f640a,0x1802f90280600b6,0x49002802f9028400,0xbe40a09802f90a8,0xa00fc42a02802f1]) (q [0x196000b,0x64a001802d900014,0xb640053803f924,0x800be49001802d,0x90014e00be400008,0xb6f90204000be406,0x10002d90027200be,0x40083803f90012a0,0xf647402002f91d0,0x600b640083802f9]) (q [0x5e047,0xe400002a9f90005e,0x37640000259fa00,0x14801f6800001577,0xa00000ab7e40a020,0x5fba0000a4d7e80a,0x17807da0005e077e,0x4000206ffa000061,0xbf68000286ff2000,0xe137c80000267fa])) (N (N (q [0x2d4016,0xe400e4005b912006,0x16647412004b912,0x4166e4063c8059,0x90022a016e400f58,0x5b9000d4016e472,0x180599000de016e,0x400011d5b9018e00,0x166400ec805b9000,0xec016e48e0180599]) (q [0x24425,0xe800090097a00024,0x1de800090075a00,0x2409de8000025bf,0xa0013201f6800018,0x99fa000062676800,0x251fa00000c97e,0x40029011f9000a40,0x3764a401829ca000,0x76047e4001d80df9]) Z Z Z Z Z Z) (N (q [0x1a016,0xe40a06804b90001a,0x12e40a01805b902,0x806016649002805b,0x902840016e40a098,0x5b90a80a016c448,0x2805b900180016e,0x47202805b90283a0,0x16e40a0e80599000,0x3a016640a07805a9]) (q [0x6b,0xe8002c809ba000b2,0x1f6800001d3f900,0xa8fe400002bdd,0x9000084a76800020,0x79ea0002a047e400,0xa817ea0002a037e,0x40053007da000061,0xe7282a1b007da0a8,0x1601f282a0180dd9]) Z Z Z Z Z Z) (N (q [0xa806017,0x640801059b902004,0x162e40601059d900,0x42016e4485e8057,0x90017a015e400020,0x5f900008016e448,0x38805d9000e20176,0x400b5005f9120080,0x16e44212004b9120,0x6017644809804f9]) (q [0x3b4047,0xe4000407bf900010,0x1efc400e6811f900,0x4291f640000247d,0x9000083d76800108,0x11f91080e026c842,0x2011b900042046e,0x4003d0b5d9000082,0xd7e400020b5b9000,0x482d3e4000e0b5b9]) Z Z Z Z Z Z) (q [0x2901400b,0x64141d802d902814,0xb64140085ad90e,0x1400b64142e002d,0x9000f6009e4280f8,0x2e90283e00bc400,0x44802f90037200be,0x40050802f9050620,0xb640000a84f9238,0x2223a42200888f9]) (q [0x16800b,0xe40050803f902002,0x223e40600888d910,0x2223a40084003f,0x9001f800f6408598,0x2f90196600b6400,0x10002f9001b400fe,0x40800812f9018020,0x4be40600812d9098,0x204bc4004880379]) (q [0xac00b,0xe4009f802f90a026,0xbe40009003f909,0x2800de400090037,0x90013200fe400260,0x3f9001e400fe400,0x86002f92900800be,0x4a401802d9020760,0xbe4061d802f9018,0x7600b640058802f9]) (q [0x200600b,0x644201802d91b006,0xf641601803c900,0x1400f64001b002f,0x90580600ba400058,0x2e92800600be406,0x7c802d98980600b6,0x40615002d91b0060,0xb640659002d9058,0x600b641601802c9]) (q [0x46077,0xe40000047f900046,0x73e40000046f900,0x72077e4000b81df,0x90002e076e400088,0x1df9000e4077e400,0x3901dd9001ec077a,0x4001481df1000f00,0x47e4003c00dd9001,0x82023e8000026ffa])) (N (N (q [0x4a76,0xe42a01805b90a806,0x16640601059b901,0x804166649001059b,0x910004166e426010,0x59b9003fa016e400,0xb8005b9002cc016e,0x4485e805390017a0,0x14e4483880599000,0xe2016e4003880599]) (q [0x341af,0xe8000193fda00006,0x33f68000a011f900,0x28037e41601829c,0xa0020001f68060a0,0xdd9000280376400,0x18adda0000042de,0x80000101f200000c,0xfe40000109fa000,0x2401f6824018295a]) Z Z Z Z Z Z) (N (q [0x1876017,0x64061d805b901876,0x16640058805b900,0x27c016e40014805b,0x90001a017e400068,0x4f902808016e40a,0x1805d90003a0176,0x40007805e90282e0,0x16e42202805b9028,0x76016c40a06805b9]) (q [0x7403f,0xc8001d011f91d00e,0x23c87402010f900,0x74043e47402006d,0xa000740376400098,0x11f9000ea09be808,0x9810f900026043e,0x40801826da000260,0x37640053826fa000,0x2674fe4000001bfa]) Z Z Z Z Z Z) (N (q [0x20e016,0xe4004a805d91d008,0x16e47402004b91d,0x6017640809805b,0x902026013e408098,0x4b90182601764b2,0x9805b9000b2016e,0x40053005b9001280,0x1764001e005e90a8,0x8016e42a01805f9]) (q [0x3808047,0xc40003811f90000e,0x47c4080407bf100,0x82047e40035811f,0x900008047e400040,0x59f900010163e400,0x429bf9003fc047e,0x4000405bf9000101,0x6ee40004297f9001,0x6e047e40004339f9]) Z Z Z Z Z Z) (q [0x2e800b,0xe40017002f900120,0xbe4140b802d908,0x81400b640a05002f,0x90e01400be4002e0,0x2f90504c00b642c,0x5002d90506a00b6,0x4be05002d94e0140,0xb641417002d9480,0x1400b64140a002d9]) (q [0x502800f,0x640a05003d90e014,0xf64142e003d902,0x3e00be4060f802d,0x91003e00ba400928,0x2f90009600be400,0x3d803790a03e00fa,0x40a0f803f1001120,0xfe40818802f9018,0x6200be40618802d9]) (q [0x880800b,0xe42201803d908806,0xb642210002f908,0x82600be42a08803f,0x90a82200be4006f8,0x3f90886a00fe400,0x4f803f9000ce00fe,0x4080a002f9018280,0xf64060a002f9018,0x2800b64002b003f9]) (q [0x380800b,0xc40003802f90000e,0xbc4000e002f900,0xf400f644202002f,0x91080800ae4423d0,0x2d9000f400b6400,0x85af90200600be,0x4001b003f9000160,0xfa48201802d9358,0x600b640801803d9]) (q [0x2808076,0xe40a0181dd900046,0x2fe4001180af900,0x3a077e4000e81dd,0x90001e077a40a0b8,0x1db900008077e400,0x201db900006077e,0x4000181dd9000900,0x77e4001001df9000,0x26077e4000a81df1])))
def p10u2d4:=d3 E 8 1442 47 (N (N (N (q [0xd6400b32,0x392016e40003,0x3bc02c885806010f,0xb895000c021f7220,0xf40060166400007,0x8802cc8001614805,0xa90b00c2900b1200,0xf88060166400031f,0xc02cc8000100005b,0x900001f000b7200b,0x90060166400330a4,0x29c80006b100599]) (q [0x1d061b2,0x283a046640000,0x14afeca500a0203,0xb1a050101d197320,0x2500a32d6400000,0x3465ec80000068ca,0xd900014041973200,0xca6c764000007,0x408ec800000015fd,0x90000004197b2000,0x1e0c7a4000d03c,0x18748000007830e9]) Z Z Z Z Z Z) (N (q [0x1ec0400a72,0x60a03e016240012,0x7c0294828060f80,0x591050801f00b420,0x2580a016c400004,0xc402dc8011201805,0x993600c3100b3216,0x18620172400042d,0x25c80006508059,0x9000012700b72000,0x10401764006300c,0x26c800c602004b9]) (q [0x6567b2,0xa00c1a7640000,0x15806ec800004280,0x75a0000003203a40,0x73fe400002,0x10036d000000900d,0xd9000481401ab200,0x2473de4000004,0x808bc800000900d7,0x9000488400cb4000,0x901601d28001200c,0x6ac800000900d59]) Z Z Z Z Z Z) (N (q [0x448372,0xb0ec014e45847,0xc028c800009a00,0x5b90020c0300b320,0x5f008012e400000,0x111fdc8000103005,0xb9000002700b7200,0x22560166400005b,0xc02ec8000e02117b,0x1003440400972003,0x808014e4006100c,0x28c800483080539]) (q [0x1bc01bb2,0x200c1a7640000,0x8834ec8000c1106,0x8d900000220d1b20,0x15a1a76400001,0x6ec8008003069,0x99000004001b3200,0x307c1a724000077,0x6ec80000e800cd,0x900001bd01b92000,0x12a04764003a01c,0x878800000434af9]) Z Z Z Z Z Z) (N (q [0xb801025f2,0x4800204be4440a,0x4096c828140081,0x2f1000700a025f20,0x1581400be4002b0,0x28015c8000017012,0xf9000440a025b200,0x281404bc4002b02,0x8097c8005605012b,0x9002440a004b2141,0x700204b66400a004,0x96c8281400812d1]) (q [0x109023e2,0x154045e40000,0x29408f4800005181,0x1f10000085022f20,0x100047c400001,0x3c08ec800001c011,0xe90001c0d021e200,0x389e0474400070e,0x8f0800000407bf,0x10001c080b762000,0x114046e40000108,0x8f4800003e011f1]) Z Z Z Z Z Z) (q [0x500c01025a2,0x800be4002b,0xc016c800560200,0x2b9000ac03005720,0x1580600a6400040,0x28097c8000017013,0xf9000440a027b200,0x281404fc4000402,0x8096c8001401812d,0x90002813025a2000,0x505c04f640090028,0x9ec8000a05013d1]) (q [0x3079f2,0x60f3641404,0x5c015c800000b83,0xdf90503417005720,0xa0182e00a6400050,0xa8015c8a80a0b802,0xb10505c0f0075200,0x282e0f6e4001a01,0x4017c8880a02002b,0x9000001107bf2000,0x380216bc41c04004,0x2d588019c0200279]) (q [0x1502c0300592,0x2880800ae41c04,0x1180158800003100,0x3f10018827005e20,0xc400bc400161,0x801b48002c21002,0x690009c03005b22c,0x2080600964000328,0x16c80000019a4d,0x9000013a005f2000,0x217400ae400041bc,0x17c8000637802d9]) (q [0x102f03b72,0x134077e4002f,0xc0eec800001b81,0x1f9000003701bb20,0x28081bec800050,0xc37e9000001b81d,0xf1000000065ff200,0x6603dc800000c,0xc08bc800001980d5,0x9000142602372001,0x980a024e80004098,0xedc800001981d79])) (N (N (q [0x208020cb32,0x104016640000,0x72802dc80000f480,0x59900374020cb32c,0x6018041926400003,0x7402cc800c601804,0x9963374020c93200,0x319ba01264016e00,0x832cc800c62f0059,0x90018c5e00932000,0x2dc01664005e04c,0x2cc800482f00599]) (q [0x150140b00f84,0x2a02806037440015,0x1406e88000a020a,0x9b10001403153e20,0x28062a74400000,0xe3fc80000679c6,0xf9000000038df200,0xa72fe4003901,0x408dc8000a0e811b,0x9001280501274000,0x280832ee40000074,0x18ec8001a0e830d9]) Z Z Z Z Z Z) (N (q [0xcc0400a72,0x1980a014e40000,0x4c802dc800085c00,0x4b9002880300b320,0x19a016e400003,0x34025c800007a005,0xa900001f900b7200,0x34016e4000413,0x4025c80034128059,0x9000444d00b32001,0x28ce01664004b010,0x25c8009601804d9]) (q [0x13139f2,0x2a277e40015,0x4406ec800000d0a,0x9f90004403153b20,0x717e400003,0x40e27c80000001c4,0xf9000003513bf200,0x13e03764000019,0xc06ec800060a051c,0xa00000036afb2000,0x5828037240000400,0x6ec800280307dc9]) Z Z Z Z Z Z) (N (q [0x9c0300b32,0x13806012645841,0xc028c8004e0980,0x4b90000ca000b320,0x274016e4006a0,0x10025c8000837805,0xb900000bc00b7200,0x8756e400161a,0x8029c800009c005b,0x9002a40300b32003,0xb0060136400004b8,0x2dc801100180599]) (q [0x8701bb2,0x3808037440000,0x1c06ec800000380,0xdd10001006089b20,0x3ec0376400007,0x5c06e480000e380d,0xd900010062b73200,0xcadf64000073,0xc06ec80000eb00dc,0x900001c501bb2000,0x200c1f7240006088,0x3e648000c1f2b3c9]) Z Z Z Z Z Z) (N (q [0x442d025f2,0x285a04bc40000,0x234096c828380081,0x2b10001401025e22,0x21580204ae400110,0xac015cef05600812,0xb9050ac010256200,0x6f05600ae400000a,0xc1e5c8285e00812f,0x1000dc01025e2001,0x9802049e41426004,0x9788013600812f9]) (q [0x4582f2,0x8577640000,0x1c77fc800001509,0x3f90001c04061e20,0x38085774400000,0x1c77f8800081c093,0xe10001c2a127e200,0x17e03dc8000001,0xcaef88017e0389f5,0x20001c4f2bba2000,0xe5774400000e0,0x49f08000085811e9]) Z Z Z Z Z Z) (q [0x13c006f2,0x3a80204be40007,0x409788006c0081,0x2f90002c01025d26,0xc0180204b642c030,0x40964802da01802,0xd90016401025e200,0x48808009e4009100,0xc012c8003400812f,0x91100c01025b2000,0x680204bc41404004,0x9588280600812f1]) (q [0x50100f00552,0xa0181e00b24001d,0x3c01e4800060780,0x2d90000060006f20,0x201e00ba400030,0x3c01e48000607802,0xc90003c13005d200,0x3001e00da4000003,0x41e7c8000a0203cb,0x90001403079b2000,0x1e0f7a40000010,0x1e7c800000203cb9]) (q [0xcb02c0300592,0x89006009640003,0x3e00164801fa0180,0x2d90b14003005920,0x384000bc400042,0x54016c8007403802,0xf100164040057200,0x2c80600b64000425,0x16c800081e002e,0x9000540b005d2005,0x300600b6400030f0,0x1648a86c01802d9]) (q [0x231cbb2,0x46393640072,0x5c0ecc800087b01,0xda90000cf603b920,0x2052076c400030,0xa40ee88000060810,0xf90000000653f200,0xd6fe4000029,0x6ec80000558075,0xa000000355bb2000,0x285e046e40000015,0x54fc8000a1780dd9])) (N (N (q [0x5e00b32,0x1286e01664004d,0x9802cc800661280,0x519001340224f320,0x2580601264007b0,0xc028c80006b1805,0x9900001bb00b7200,0x39862016e42c030c,0x402c4b9806188059,0x90000c0252732000,0x104016e42c03008,0x32c4801040180599]) (q [0x50ffb2,0xc1ff640000,0x3fec8000abb00,0xd9900014060fb920,0x280c1a74400000,0x195fc8000002aa1,0xb90000048061f200,0x260c3e4000005,0x418f88000a02079a,0x2000540502362000,0xa80a037c4000001c,0x3e90000a01879c2]) Z Z Z Z Z Z) (N (q [0xc0f00b12,0x7826016a40024,0x3c02d4800c00780,0x5290030404009720,0x26e016e400004,0xb002dc8014801805,0x9900000ab00a7200,0x2934016e4142f00,0xc02cc800081b805b,0x90000c3700bb2000,0x286e016c40007098,0x2d88000099805b9]) (q [0x447772,0x68ef640000,0x11457c800005f01,0xf900000b9023720,0x8a9ee400001,0x8408bc800003080d,0x590000004492f200,0x692564000006,0x98ffc800008789df,0x900000b713bb2000,0x9ca37e4000000c,0x4eec800000d00dd9]) Z Z Z Z Z Z) (N (q [0x109400b32,0x2078016a400a6,0xc02cc800061e00,0x5c9150d80300b322,0xa058060172410030,0x82c4c8000e02005,0xb1002f40400a7200,0x20e201664002401,0xc02d880008018059,0x9000101300972003,0x104e016c40000188,0x2d88002c2100529]) (q [0x60fb92,0x224035640000,0x3e006e4800162800,0xdc900000fd01bb20,0xc1a76400000,0x2c06e48000611068,0xd9001000301b3200,0x580c1a724000022,0x806ec800002100dc,0x9000007c01ba2000,0xa2037640000144,0x6cc800820200cd9]) Z Z Z Z Z Z) (N (q [0x4516025f2,0x9002049e40099,0x4097c800980081,0x2f10003c01025d20,0x6000204bc4e4050,0x40978c880a00812,0x710507401025e20a,0xe80204b44140f00,0x409708000a0f012f,0x10505c01025e20a0,0xb80204ac44405004,0x9788002e16812f9]) (q [0x11,0x1bdc80000000abf9]) Z Z Z Z Z Z) (q [0x50801f005c2,0x2580a00bc40000,0x4c4017c801120200,0x2b90022403005b20,0x1e00fa4d8030,0xc4016c8580618802,0xc90000ca1005b200,0x24e00be4000700,0x444788021001802d,0x900010fc005b2000,0x396600bc40004368,0x15c800066d002d9]) (q [0x1501403005e2,0x2a0280600b440005,0xf00170800006780,0x2f900000f5007d20,0x3500a00be4e4050,0x10015c828080e802,0xb90012805006f200,0x683a00b64140407,0x4014c8000a21802d,0x94a0141d006b2000,0x203a00b64000010c,0x16c8001a07802e9]) (q [0x1c03005a2,0x6c0200600a64100b,0xc0164802020180,0x2c9003f803005a20,0x19e200b6400aa0,0xc012c8014a01802,0xc90028c03005a200,0x19e600b6400033c,0x16c800b001802d,0x90000c28005b2162,0xc00600b24000b0a8,0x1648580614002c9]) (q [0x2305df2,0x182e076640000,0xa80edc8002a0b81,0xdb10008c1703b720,0x1182e072e400007,0x7c0edc800000d01d,0xf9000440403b7200,0x4608fe4000008,0xc117c800083901db,0x900000231cbf2000,0x46393e400041c8,0xecc80000f381dd9])) (N (N (q [0xcc0300a32,0x12066014e40000,0x70402dc800003880,0x599000000300b320,0x2680601664000b0,0x9402c48002a26805,0xb9150940300b3200,0x408016e4006a09,0x402cc80072268059,0x9000946f00b32000,0x1ace01664009a094,0x2cc8005e2680599]) (q [0x140b0ab14,0xa05806147080005,0xcece8828080180,0xd99000011001bb20,0x61ff6400050,0xa806cc8000a0580d,0xd9000140b01b9200,0x28a003744000003,0x406ec8000a0680cd,0x9000000d019b2000,0x2808036640005018,0x22ec8000a03044d9]) Z Z Z Z Z Z) (N (q [0xcf00972,0x1ea016a4006a,0x1402dc80000029d,0x5b9001280500a720,0x683a01664000d0,0x74024c8000a21805,0x994a0141d00a3200,0x8601664000d03,0xc02d48001a07804a,0x90500c0f00b12000,0xe81e01624000303c,0x2cc800003000539]) (q [0x76019b2,0x110046e40000,0x1a7fc800004400,0xdd9000000448b720,0x69176400000,0x58e6bc8002c3b006,0x5a000584701ab200,0x2401d68000000,0xdaeec800161a80dc,0x900000ff01bb2000,0xcb7e4000020c,0x8dc800004180dd9]) Z Z Z Z Z Z) (N (q [0xcf000b32,0x2c006016640003,0xa002ec820160180,0x5890b1600300b120,0x5854016242c030,0xa002e4e581601805,0xc9003f40300b3200,0x3840016c4000425,0x402cc8007403805b,0x13a01c0400962740,0x200601264100304c,0x24c800b20180599]) (q [0x10101b92,0x1fc037440000,0x3c406ec800005500,0xd5900000a501b920,0x1460374400360,0x1006cc800007980d,0xd900000f001bb200,0xb00376400000a,0x6ec800080580dc,0x90002c0608992000,0x58b003724000b0a0,0x6e4801960580dc9]) Z Z Z Z Z Z) (q [0x5e80a004b2,0x170b800b64140a,0x1700168801760500,0x2d91c0285c005b20,0x903e009a400000,0x3c01748000005284,0xd9050bc01111d200,0xe0142236400004f,0x13c8b072008127,0x90018401024f2000,0x16a04be400df004,0x97cc88220081279]) (q [0x150140a005a2,0x501e00f24140a,0xb801cc800080500,0x2d90007003005b20,0x8050b800b6400031,0x70016c8005c2e003,0xd9050285c007a200,0x5d81400f64007b01,0x13c800f6018025,0x9030501f00592000,0x903e00da4140407c,0x158828060f802d1]) (q [0x140b007d2,0x680600b641404,0xc014c828160180,0x3c9000140b005d20,0x8800600b6414030,0xa8014c8281601802,0xd90502c03005920a,0x2800600b44000502,0x8016c800009a802f,0x900014a700572000,0x287800f840015034,0x1788a80a02002b1]) (q [0x1c38005c2,0x20f400b648407,0x1001588000e0180,0x2f90001c03005e20,0x1b00800ae400040,0x2c01748011401802,0xd900108030059200,0x3e00600b44005100,0xc016c800a2018029,0x90001c03007a2004,0x380600b641c0400c,0x1688000e01802d9]) (q [0x540303ba2,0x8076e40000,0x2d80eec800460181,0xcd9000002300df20,0x4601b6400230,0x100e5c800465b01c,0xd90000023011f200,0x46022e4000008,0xcb67c800001196cd,0x9000006a03bf2001,0xc808076e4000405c,0xedc800001182ff9])) (N (N (q [0x2f40300a32,0x38804166640003,0x1bc02cc800ec0180,0x49900001ef00b321,0x60186a0162400ff0,0xc02cc80000f6005,0x9900001e300b3200,0x2de01664017800,0xc02cc80006b48059,0x900001d400b72001,0x78e60166400030dc,0x2cc802e01300599]) (q [0x14080f762,0x2806046e40005,0x100bd50000a0200,0xdb900000000fff20,0x60c76400050,0xc186c8000e06806,0xd20003403061b200,0x60c364000500,0xc08cc8000001b1dd,0x900014031df32000,0x280614748140402c,0x3c5028162c0078a]) Z Z Z Z Z Z) (N (q [0x50340300932,0x6806012640110,0xc02cc828160180,0x5990502c0300b120,0xa280060164400004,0xd402dc8009006804,0xb900034130097200,0xe016c400050f,0x2d08002a06805b,0x1150140300b622a0,0x2806016440024034,0x25c8000067805b9]) (q [0x13155f2,0x140037640000,0x190fc80000021c,0xaf9000006a021f20,0x174046e400000,0x1152dc8000037811,0xf9000006f01bb200,0x178026e8000000,0x147fc800000b1cb7,0x9000000064ff2000,0x152037640000001,0xa1fc80000019ccd9]) Z Z Z Z Z Z) (N (q [0x100b00b52,0x45006016640042,0xc02e4800a20180,0x5990001c0300ba28,0x2020060126400870,0xc02cc8380801805,0x910001c0300b3200,0x380601644840400,0xc024c80006010599,0x9002a80300a32005,0x28060162400a300c,0x2c8800067980599]) (q [0xd80302332,0x200661e640000,0x21803ad00000019d,0x7d90001c0b00f940,0x381601f08000b0,0xc08e48010c05807,0x4a004100b00f9400,0x580675f24000002,0xc77e4800b001851c,0xa00000036bfb2000,0x580676724000700c,0x6ec8000e0180dd1]) Z Z Z Z Z Z) (q [0x26c0a005b2,0x4181400b64589c,0x28012c800240500,0x259000284c005b20,0x51e400b6400c00,0x28016c8000a64002,0xd900000c8005b20a,0x501e00b24000a03,0xc01648000a0503cd,0x9000000a079b20a0,0x505c00a64013d028,0x16c828380500299]) (q [0xd80a005b2,0x581400b24000b,0xc0164800b20500,0x2d90009c0a005b20,0x80505c00a6400030,0xb8016c8003405002,0xd90024003005b200,0x182800b64000a15,0x8016c80024050035,0x9000340a005b20a0,0x201400a64140a00c,0x16c8000a01802d9]) (q [0x4803004b2,0x9026009e40000,0x4918bc800009680,0x2f90026403005b20,0x189800be400031,0x30016c8000094002,0xf90000cf2005b216,0x187600b24000d10,0xc016c8000e06802f,0x1050102a00572ea0,0x280800ae41407010,0x1588280801802b9]) (q [0x42404005e2,0x55008009e40004,0x2940174800085180,0x2f10021404004f20,0x210000bc400041,0x3c016c800081c002,0xe90001c2a005f20e,0x209e00b441c040e,0x1708000e15002f,0x10001c56005e2000,0x7000ba4000713c,0x1788000e27802d1]) (q [0x100303b72,0x16077a40000,0x45fc800080181,0xd990000c2a03b320,0x580607764000b0,0xc0ee4800a00181d,0xd1000004500fb200,0x8a07764000000,0x45ec800005381db,0x90000000733f2000,0x78077840015010,0xed88002a0181df1])) (N (N (q [0xdd800b12,0x1ba601664000b,0x1cc02cc800163980,0x5890000c0253f320,0xa816016a400151,0xcc02dc800061e005,0x890000c0253b322a,0x580601624547300,0xc02cc85806010598,0x9000004d00b72000,0x1acc0166400001fc,0x2dc8017a3880519]) (q [0x5d061f2,0xba0c3640000,0x60097c800000203,0xf9000000d021f20,0x28080c2e400050,0x1077dc8000a02071,0xa200014070ab6400,0x280824ec400050a,0x808dc800ea02811b,0x9000140702362000,0x281a042e40005021,0x4bdc8000a5b811b9]) Z Z Z Z Z Z) (N (q [0xb00c3b00b12,0x185201664000d,0x10025c800080e80,0x599000100f00b520,0xd00a016e400051,0x9c02d8828061d805,0x91000344300b3200,0x381a016c4140d10,0xc024c8001a218049,0x9004ec0d00972000,0x381a012c4000502c,0x2d48001a0180599]) (q [0x42b372,0xa2046e40007,0x11808d88008c0407,0xbb10001c0435b620,0xc42afc400001,0x5543f88000031007,0xd20000003157b200,0x3104e01b48002700,0xc556c80000018aad,0x9000584200e94000,0x4e03764000009c,0x66c8002c2080d59]) Z Z Z Z Z Z) (N (q [0x108000b62,0x209e016640004,0xe002d48000e1500,0x5b90703404009620,0xe0209e016441c040,0xe002d08000e15005,0xb10001c5600b6200,0x70016a4000713,0xc02d88000e278059,0x10001c3800b42000,0x20f401664000700c,0x2dc8000e01805b1]) (q [0x4001b72,0x68df640000,0xcacec800a20195,0x99900000032b3320,0x2100801b2800040,0xce86c8000001871,0xca0000003127b200,0x38061c708000700,0xc49e88000e01811d,0x10010403021b2000,0x1810163640003020,0x3de88000001ac159]) Z Z Z Z Z Z) (q [0x505c010b572,0x291a00b64001c,0x234016c800005580,0x2790001437005e20,0x1980a009e400330,0x42d3c800007a002,0xe9000480116cf200,0x285c00ae4140a05,0xc014c8283805002b,0x9000145c005e2000,0x17600be40033028,0x12c8005c13002d9]) (q [0x1c0116de2,0x3e800be40004,0xb8015c800000d00,0x2f9050100a005720,0x285c00ee400041,0x70017c8000a2e003,0xf100000bb007f200,0x381400f441c0402,0x801688000e05002d,0x90001c0a005a2000,0xe01400b640000794,0x16c8000801802d9]) (q [0xc9f005b2,0x18ce00b642c03,0x500164802000180,0x2d90000c56005b20,0x10a00de400002,0x1f88000042802,0x790000080005e200,0x10800be4001200,0xc016c890060a0025,0x90004884004f2000,0x9008009e4001200c,0x1ac800240180279]) (q [0x347bb2,0x186261f640036,0xc406ec800161880,0xdc9000c4062b7b20,0xcad76400002,0xd0087c800005080d,0xd900228040057200,0x2100800ba4007c01,0x178800084b002d,0x90000038007d2000,0x389e00f4400070e0,0x1f08021602002e9]) (q [0x4a03af2,0x203a076640000,0x10c0eec800940e81,0xd59000100f03b520,0x181e0772400000,0x8c0ff4800001181e,0xe9000341703b7200,0x682e072e4002301,0x417dc800460282eb,0x90005c0f03b52000,0x2054076e40075010,0xedc8000e0201db1])) (N (N (q [0x2c0300b12,0x2100601624007c,0xc02c880000019a,0xb99004040300b120,0x7f0060164400033,0xc402cc8000614005,0x990000c025333216,0x1850016272c0b00,0xc02c485806012998,0x9004480300a32000,0x19f0016240003009,0x9ecc858a00180589]) (q [0x18027e2,0x281a57b640005,0x10c186c800000c03,0xcf9000145d061b20,0x283004bc400000,0x34af6c8000e06886,0xd20003443061b200,0x860c36400004e,0xc187c8000e06830f,0x10000007061e2000,0x68ba0c364000d060,0x978800000c05af9]) Z Z Z Z Z Z) (N (q [0x8000b62,0x108016e40012,0xc02cc890060a00,0x519000488400a720,0x9006014e400120,0xc028c8002409805,0x39000901200a7200,0x25a016e4009900,0xc02cc8000626005b,0x90000c4c00b32000,0x250016e54803050,0x2c4800060106599]) (q [0x3547b2,0xa80661f640000,0xc53ec8002a1b00,0xdd9000540b01b920,0x14c0376400000,0xf006e480000030a7,0xd9000000014fb200,0xa80c56f64000002,0xc54f480000000aff,0x9000d803153b2000,0x58062a724000015c,0x3ec80000000afd9]) Z Z Z Z Z Z) (N (q [0xde25c01025b2,0xa4b80204b440000,0x28096c8000a00a8,0x2f10000168005d20,0x9b01400b6400420,0x1002d4800f802005,0xb1000109600b3200,0x86aee4010b01,0x2d48021202005b,0x1002a80400a72000,0x214a016a4000428c,0x2d88010a0200539]) (q [0xb70f7e2,0xfe043e40000,0x1123ec800003d01,0x1d90008407023620,0x10d36e400070,0x105ad88000001893,0xf90001c03127e200,0x277e400000d,0x808dc8000002187b,0x9000000702fc4000,0x16047a4000001c,0x6fc800000380df1]) Z Z Z Z Z Z) (q [0x14c9005b2,0x1e0f3a40005,0x3241e6c800006483,0xcd90005c01079f20,0x2e0f3e400052,0xd4017c8282e07802,0xa90505c010797200,0x282e0f2e400052d,0x4015c800220083cf,0x90000011079f2003,0x802169e40012004,0x2d3c8001e0085ae9]) (q [0x149a005f2,0xa1780600b640004,0xdc017c800061b80,0x2d90001437007e20,0x384c00bc400004,0xcc017c8006602002,0x79000cc03004b20a,0x204c00ae4003301,0x401bc8000099002f,0x90026c0400572005,0x100600b640000334,0x17c800007a003e9]) (q [0x20c03005b2,0x217200ae40000,0x11177c802600180,0x2d9000112a005b20,0x20064eb64589c0,0xc012c800c202002,0x790018403004b200,0x8783400be4001a00,0xc016c8002a0d002f,0x91504403005b2000,0x880204be40000340,0x17c800341a802f9]) (q [0x7b01ab2,0xa03e037240012,0xc1fa50000a0f81,0x1b1000141f01ba20,0x2580a022c8004b0,0x1403690000002985,0xf1000101f03b6200,0x183e07744002007,0xc0ef0800002581df,0x10000000667f2000,0x112046e40000224,0x6ec800000223db9]) (q [0x140d1fb72,0x281a3f2e40005,0xc7ecc8002a028f,0xdb1000140f1fb520,0xa277e400110,0x1408dc8001a2181c,0xd900034040397200,0x680607364000001,0x445ec8004602806d,0x90000023035f2001,0x180a022e40023014,0xb66c800080e81db9])) (N (N (q [0x18cdd009b2,0x60a004196240004,0x17802cc800087b80,0x4b90000c1400b320,0x24014e400043,0xbc02d880000fb805,0xb9000000400b7200,0xd0043eee4000003,0x402dc8000006804b,0x9000140300b32000,0x1e016a400041fc,0x25c828061480591]) (q [0x6b3f2,0x132037640000,0x13006fc800160189,0x9ca0000c4c01bb20,0x9803764000b0,0xec06e4800760307d,0xc900000050237200,0x1a0c3e4000000,0x8fc800000695fd,0x9000000710fa4000,0x860c764000001c,0x18f8800002e831d9]) Z Z Z Z Z Z) (N (q [0x43c1a00b72,0xd00601664001a,0x4c025c8002a0d00,0x5b9150440300b320,0x1a0016e400003,0x40025c800341a805,0xb90000c9f00b3200,0x18ce01664001201,0x29c80024018055,0x90b00c1400b12008,0x6016640003158,0x2cc800004280539]) (q [0xe8080f5e2,0x1d00604364003a,0x10066c800260407,0xaf10000c13021b20,0x20260336400000,0x18fc8000000030,0xf900000590237200,0xb203764000001,0xe9dc80000019d3d,0x9000000457bb2000,0x1280476400000f0,0x8f480000000a7f9]) Z Z Z Z Z Z) (N (q [0x700a025b2,0x1581400b64002b,0x28014c8002c0501,0x2d90017c0a025a20,0x4881404964000a0,0xb8096c8012005012,0xd90002814025b200,0x281404b64000502,0x809688005605012d,0x9000ac0a02532006,0xf00204be44497004,0x96c8292e00812f1]) (q [0x96023b2,0xe047c40000,0x7b408ec80000e301,0x1f100000ce022f20,0x11a0476400001,0x34087c8000017011,0xb900001c0023e200,0x3d40476400003d,0xc087c800006d011b,0x900001ba023e2000,0x16e1efe400080b0,0x3d78800101eb34f1]) Z Z Z Z Z Z) (q [0x1097005b2,0x600b640000,0x34017c80000b400,0x3e900000bc005f20,0x24009e400120,0x5183c800007a802,0xe90012805004f294,0x283a00964000537,0x16c800006e002d,0x9000740f00592000,0xc0009e4006003c,0x1348001e0083ce9]) (q [0x33803004b2,0x211a00b640000,0x1c01f88000e0200,0x2f10000007005e26,0xc0e00600a64700b0,0xc01648000013802,0xf90000d26005b200,0x280800ae4141c00,0xc014c800009b802f,0x9000012c005f2005,0x200600b6400002ac,0x1bc8280817802b9]) (q [0xbc007f2,0x88d3e40016,0x1a8013c800009c00,0x2f9002a403005b20,0x211000ae400004,0xb8017c8011001802,0xd90000003465b200,0xb0ec009e4584700,0xc012c80000090037,0x90b00c3500592007,0xf80600b6400004d0,0x17c8010602002b9]) (q [0x663f2,0x136046e40000,0x1148dc800005c01,0xf9000000001bb20,0x8abbe400002,0x8806ec8000001ab1,0xd90000000473f200,0x19a8e3e4000000,0x11c7c8000025810f,0x9000004b019b2000,0x8613e4000000c,0xc26c800003d81179]) (q [0x140f02352,0x281e037240000,0x3c65e4800000780,0xdd9000006000eb40,0x1e047a400000,0x3c06e4800c00181f,0x4a00014170237200,0x28083f6e4000505,0xc18dc8281a0b830b,0x9000141706172000,0x282e036640000014,0x77dc8000a0b8a9b1])))
def p10u2d5:=d3 E 7 410 56 (N (N (q [0x66038053100,0x90060f805090025,0x80a0180491000002,0x4018051900000e61,0x40059900058e6140,0x589006581639805,0x89000a8163980589,0xf70059900,0x1626805890000,0x9a1b80599000006,0x6268051900058e61,0x8805890000016410,0x589000000041005,0x9900000c64100499]) (q [0x60783cc900,0xe0203cb10000,0x583ce9000001,0x60183cc9000001a0,0xb83cb9000002e078,0x3da900000000d03c,0xf900001560180259,0x28081b802b100,0x28061b802d10000,0x660380271001980,0xa020023900001760,0x2002b9000000ef00,0x2d1000000e01802,0xd1000001617002c9]) (q [0x2007f9900,0x1fb61c90000,0x2000d99000000,0x1f87dc9000000a1,0x1069d1000000a1e0,0x11a10000000028a7,0xf1000000a018a7d1,0xa80a0580dc100,0x380dd10000,0xa1e00dc1000000,0xa030a7d100000000,0x28a7d10000000028,0xaff10002816018a9,0xc1000000a2b807d1]) (q [0xdbf900,0x38dbf10000,0x40807d9000000,0x103d900000061,0xc093c1000000e408,0x7d1000000003903,0xd1000008401810c9,0x4c007ca00,0x1601893c90000,0xe4c007c2000381,0x601893c100000160,0x1b53c9000010c018,0x514a0000006141d7,0xc90000000018dbd9]) Z Z Z Z) (N (q [0x9108018041900,0x901601805090000,0x10100539000580,0x62600589000000e2,0x180591000381a218,0x491000381a01804,0x9100028061400591,0xa05806140058100,0xe01805910002,0x8061e005812a0281,0x6018058100000c00,0x1805190030006078,0x509000015601805,0x1900028061b80591]) (q [0x28081c002a100,0x280e15002b10002,0x80805802a90a0201,0x6018028900028061,0x4002d10a058b0018,0x289000281615002,0x890a0580614002c1,0x28081e002a100,0x28061e002c12a02,0x81601802c1002500,0xa020023994028080,0xe8021900000c0018,0x259003000607802,0x4900000080783ca9]) (q [0x80187f9900,0x587fd90000,0xa1400dd1000280,0x80580d8900000000,0x587fc900028162c0,0xd8900028161400d,0xc1000000e0680cd1,0x2808030449900,0x687ed90000,0x80307f99000000,0x1107fd900000001,0x107ed90000000020,0x7f9900000001f9af,0xd900000001f9aed9]) (q [0x1b3,0xf9000000000253f9,0x39b3f100,0x1b3f10000,0x3a53f1000017,0xe0395d51000000e2,0x7abf51000000e572,0xbf51000000000103,0xf9000000003903f1]) Z Z Z Z) (N (q [0x38061c0058100,0x10c01805190003,0x8160180589000381,0x6018058100430160,0x1805090082016018,0x589002c00614005,0x89000000e3880591,0xc4018059100,0x3104e0180491000b,0x840180509000b0e,0xc018041900018281,0x400589000010a018,0x519000000640005,0x9100001080180499]) (q [0x381601802c900,0x381601802c10000,0x10c0180259004301,0x6018024900820160,0x1802c9002c006140,0x2c900000c401802,0xd1000b0840180249,0x17802002b900,0x182814002c90000,0x10a0180259000000,0x640002d100090160,0x180249000002401a,0x3059000580626002,0xc9000000e21802d1]) (q [0xe21830d100,0xe2e830d10000,0x1a2e812d1000000,0x46830d900000002,0xe812d90000000023,0x6fb9000000a038ef,0xb1000000a15093b1,0xa1c011a100,0xa5b87bb10000,0xa05811a9000000,0x207fb9000000e0,0x1830d10002816018,0x11890002816019d7,0x89000000a058ef89]) Z Z Z Z Z) (N (q [0x18005012d100,0x4880a05012510000,0xa64012d1000281,0x407812c100028141,0x7012910000014340,0x12d9001581417012,0x9900158143401299,0x48056050129900,0x285605012910000,0xa05012d1000017,0xe0380531005f80e2,0x780511000000e058,0x5a1002100801804,0x8900000061c00589]) (q [0x66028113900,0x660201d390000,0x240f80d49000009,0x602810b100000960,0x280cd1000000a021,0x84b1000000a01984,0xd100000960201cb1,0x960181cd100,0x56ab5d90000,0x17e0380271005f80,0xe2780251000000e6,0xe002d1000000e058,0x2e100000061c002,0xc900038061c002c1]) (q [0x4200cd900,0x24019ce590000,0x24018514a000002,0x40580d4900000244,0x200c590000024030,0x7d49000002403069,0x5900000162600dc9,0x3363d900,0x9803069d10000,0x395fd1000000,0x64830d900000006,0x4030d900000002e8,0x3cd9000000a2e812,0xd1000000e0695ed1]) Z Z Z Z Z) (N (q [0x34002f900,0x5634002b90000,0xa17012b1000000,0x34012f900088560,0x5012990000056340,0x12b9006f05605012,0x99000285605012b1,0xa0505c008129100,0x283805012910000,0x1434002d9001581,0x4170029900158143,0x4002990000024050,0x1259000001426012,0xd1000001407812c9]) (q [0x11ae6e900,0x46b996cc90000,0x407f9000000,0x11834f900000001,0x1bf0f90000000000,0x8bd90000046020e4,0x9900000001188ad9,0x229edc900,0x5580d590000,0x1787fd9000000,0x1788bd9000000a1,0xb811b1000000a1b8,0xdd100000081b81d,0xb100000061b81dd1]) (q [0x5e011b900,0x228fb90000,0x2c019cc59000002,0xc3b00c5900000000,0x900d5900000005ba,0x8dd90000000088a7,0xd90000000088afd9,0x71318f900,0x281400dc90000,0xbc80d59000008,0xa00d990000000e,0xd80dd90000000428,0xd5900000004000d,0xd10000000019ced9]) Z Z Z Z Z) (N (q [0x66170025900,0x19007802c90000,0x140783cc900002f,0x41700259005d8380,0x500299002500a008,0x1271940283a00812,0x51000000a6e012d1,0xe81e00812c100,0xa64812d10000,0xa5a812f1000282,0xe0f012b1000000a5,0xa812b1000000a468,0x12d1001980a00812,0x71000285c00812b1]) (q [0x20160181d8900,0x58b00181d890000,0x161501d89000580,0x61401dc100000082,0x2807990000000058,0x8bd900000000588b,0xc900000000208b99,0x8108bd900,0x8108bc90000,0x81e01da1000000,0x61e01dc1000a8160,0x181dc10000000118,0x16e9000004605806,0xc9000004603808b1]) (q [0x800307d8900,0x1b0a7d90000,0x58a7c9000000,0x29b65d90000000b,0xa8a7d90000000299,0x5bd900000001b0af,0xd90000000058afc9,0x2b98fd900,0xfd0afd90000,0x650afc900000c,0x4018aad100000062,0xaa86d10000000310,0xdd100000c41380c,0xd1000002c2100d49]) Z Z Z Z Z) (N (q [0x1605012c900,0xb205012d10002,0x141701299000000,0x617012d900000340,0x5012d9000001a050,0x12d1000281401812,0xd100028141701391,0x1b807802c900,0x1920783cc90000,0x3403cf9000b81,0xe0083ca9000002e0,0x783ca9000000a340,0x3cb9000000a34002,0xb9000296a07802a9]) (q [0x940201d3900,0x250080e81d190000,0x2281fc9000004,0x60181ec900000460,0x201ea900000465b0,0x1ec900000460682e,0xb900000460b81fa9,0x460b81ea900,0x23bdb90000,0x83b81db8000000,0x81c01da1000000e1,0x501db10000008058,0x1da900000000208b,0xb900000061401dd1]) (q [0xe700dd100,0xe0307dc10000,0x2f20307d49000000,0xe03069d10000000f,0xa80dd90000000ad8,0x69d900000800200d,0x990000000030c9d8,0x80110689900,0x806600d990000,0x806600c99000008,0x30449900000806,0x300d990000080630,0xd890000080030c9,0x9800000441f068c9]) Z Z Z Z Z) (N (q [0x24018025900,0x281605002c90002,0x8061700299000205,0xc2e0029900028062,0xe002d1005d808050,0x29900090060f802,0x4900002780180259,0x281600812e10a,0x580600812c10002,0xada01802d1001581,0x6018028900000081,0x7012b9000000a170,0x13b1000000e05012,0xd1000006c05012d9]) (q [0x28afd100,0xf31c6d90000,0x31bf9000009,0x4028113900000002,0xe830d90000000000,0x7fd9002500a0e811,0x19002500a020cb19,0x8329b19900,0xba07830c90000,0x787fc9000000,0x3000d5900000c00,0x780d49000000ab60,0x30b9000282e0c012,0xb100000000688ad9]) (q [0xe018dbd100,0x4300d590000,0xe0580dc9000000,0xe0580dc1000010c0,0x580d490000208058,0xdc900000b01400d,0xc9000001611068c9,0x800580d8900,0x840200cc90000,0x1c00dc9000000,0x30dbd900000000,0xdbd9000000e1c0,0xdc1000000e030db,0xd10000000038dbd1]) Z Z Z Z Z))
def p10u2d6:=d3 E 6 64 48 (N (q [0xd007802a90000,0x33002f800056330,0x2b80000033012f8,0x5633012b80000,0xa34012b100014330,0x2d8158143300298,0x19007812c10001,0x433012d815814330,0x1298028143401291,0x13001805890393,0x18058143006140,0x509090061400509]) (q [0xa058afc10000,0xa2b98f910000a650,0xafc10000ab6012b1,0xe3b81db00020,0x42c08b8900204228,0x51c10013001802c9,0x393001802c14300,0x6140024909006140,0x2490281605012c1,0x3303cf8000d,0x783ca90000a330,0x3cb80000a33002b8]) (q [0x38806600c91bd88,0x6300d0900198030,0xc99800198030c898,0x18c030c9980018,0xc030c9880000029a,0x95d8000002b989d8,0x6518fc90002,0x8030c99800024140,0xd4900000029b3b1,0x2a53b10000,0x1f8c9980000a058,0xa7c10000aba8a791]) (q [0x81903c90000,0xe4098f910000e819,0x3c10000001aabc9,0x5903c90000,0xe01aabc100130018,0x93c10000e05903c1,0x4c00dc90000,0x58dbc90000e4c0,0xdc10000e058dbc1,0x10c1400d490000,0x200db990000e200,0xdb9100008030c998]) Z Z Z Z)
def p10u2d7:=d3 E 5 15 48 (q [0xe40989900000e819,0x8f8100000368c998,0xe368c9900399,0x8030c890bd98c030,0xc9080000065189c8,0xa29a95900000,0xa2b989900000a651,0x8f81000006c81db0,0x1e3303ca80001,0xe33002a80000a330,0x12b0028143301290])
def p10u2d8:=d3 E 4 2 32 (L 0xe8198980a6518980)
namespace Cp8u4d4
def R:=k1 B p8u4d4 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d4 i n:=d2 gh ok
theorem a0:Q 0 [0x124910022085,0x320044800900ce4,0x924828020b001059,0x2a924924a2a03492,0x48049281204300a0,0x968820a450a41600,0x1100004d0006c,0xc211603002009120,0x10094d2a49249289,0x2492012152012880]:=by decide +kernel
theorem a1:R 8 5 (p [0x1069220001104,0x280940a2192a0050,0x64090324514890,0x20d40a4800104000,0x8255489249216189,0x249201250a892032])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (s a1))
end Cp8u4d4
namespace Cp8u4d3
def R:=k1 B p8u4d3 p8u4d4 13 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d3 i n:=d2 Cp8u4d4.safe ok
theorem a0:Q 0 [0x2400402080382,0x53c37f894f0573c,0x7896056001240001,0x8400490406057031,0x8bb98cdfce627e63,0x1584c9668ad24824,0xa2490119003e0460,0x3c01782d825e15a,0x4924224925924908,0x92a20c680b9a2339,0x8039a04e692c262b,0x281400f8141ac80,0xb814320592e54000,0x44342a00134345,0xa0410d089ad380c3,0x422084c2228a28a2,0x8a88a03145145161,0x56514516116514d7,0xa328a1b440001e0,0x5073004d1d0a8143,0xa00008868b40a1d0,0xe816238760410d16,0xc063a1104262d145,0x1401c5145855058a,0x28a28a88a0374516,0x11406ec2882c535d]:=by decide +kernel
theorem a1:Q 8 [0x4a44104a62,0x9a412870f01fe03f,0xc07f814e080f8158,0x88000268003,0x6122116030022538,0x7097677971728bb8,0x6c05cd1580068000,0x24c53821c3c38f9e,0xb8d4f0dfc1118158,0x4d00004d0006c2,0x6080c10194e1ec67,0x1f2a57ca6fe1b119,0xa2b0344804029142,0x9680ff0e3e20bc12,0xf894e0807815a520,0x3f850c812ea240c5,0x886890402418480,0x311d8208ec100201,0x121b20ad24928924,0x9201215201288140,0x3677019c7c225f08,0x9fa200e7315a4924,0x9249250c001fc353,0x812f1e35e345b02b]:=by decide +kernel
theorem a2:Q 16 [0x49,0x20334d24db4d36d0,0xd80384180cd9468e,0xe12e24ea36870d8b,0xbca02e6325c936d2,0x4d34ba699a5f60f6,0xf233826ff047097,0x26da6926da69b686,0xe80cc0eca3477b1e,0xd47830d9bfca233,0x192e6d82914534aa,0x4368f60f68f34f8,0x294f003e12d2492c,0x9249211248511210,0x62189390f06a8cba,0x227f08039cc96924,0x924925ea5a065f08,0xce1a7c04faf1a2dc,0x25a416010500082c,0xbd501fe7ae20bcf1,0xc158205e05692492,0x51501a4924024940,0x9021800dc59a95f6,0x312f445688139a2b]:=by decide +kernel
theorem a3:Q 24 [0x33a411,0x1be137c26f08ce1a,0x9e08c16c01120024,0x33924a62e137c03,0xf0d3e04be00782da,0x5262c28628a25645,0x886890410080890,0x623b041041b4d2c,0x721b20278140a006,0x5003028018a48e0,0x795003000024803,0x280061006050248,0x30282200c2a0304,0x7803c07e00037028,0x60588e8540a1d0,0x921a2d0e8140a1,0xdc3b908124742384,0x345b8178c694ca05,0x6820c95126d1ec1,0xed1e09f045700be1,0x2d24924b2a434924,0x84492d1205629a35,0xa1cdc1d8c65d115a,0x204e6325c4b61168,0xa15029a6697da3da,0x3ccbe0853c01f84b]:=by decide +kernel
theorem a4:Q 32 [0x1,0x224020129a549405,0xf82380cf00de68c1,0xcd8d529017c28640,0x97516514221a2410,0x9000640188ec104,0x76080100890d900b,0xd0aa149249428509,0xaa150a150a91c53,0x50a492850b942928,0x50b92450a4a003c0,0xae92000410002095,0x524c5c26f807e027,0xc78e01782d848441,0x8551240446f98b,0x98b0cbe01fe00f82,0xda49249454069249,0x9250240860146e,0x2cd217b1823a24b4,0x44bcdd4000092000,0xd200218e4048825,0x27f43fbdb2d0ece2,0xe50173409c0a0518,0xb028640a1902e355,0xc7068000124342a,0x1a4345a0490d08,0xe10d08c3718cd027]:=by decide +kernel
theorem a5:Q 40 [0x4819228a,0x448106a070e3ebde,0xc5ed1920ff007e01,0x7c9b012018151818,0x9871f0e3e26fd83,0x24e3e08e007a4924,0x858624924804942a,0x2480c8077b0190b8,0xa32e2897c200f630,0x2700002480001812,0x14503082482629a,0x2b90ef643127659d,0xc25c05c0600f0692,0x20001104281af787,0x1f01fed19282f003,0xe017a522d908006a,0x1320238e0dec1d1e,0x2b0f817f02be0670,0x281400c077b02801,0x81410c0b95003000,0x248030280049006,0x501a4c0c200c0b2,0x4340b007819c0030,0x8000181240061049,0x60534572190b90f,0x6c9c7d8c4603007]:=by decide +kernel
theorem a6:Q 48 [0x968820a45,0xa41682bf017e02b,0xcc5c0a7041fc6a00,0x2200009a000d9,0x8422c060044a46e1,0x2f7b9717289386c5,0xdcdd4083480c8208,0x1068930e3e1c7c4,0xdfb064fae08e0178,0x18d29c0001a40,0x431c8091061293f,0xb1790bb383652be5,0x119a04e0cc228b64,0xaa41400e1c7c38f9,0x1bf34b9270f007e0,0x8e49303a6924b81d,0x210e1c4e9a62499b,0x21fa2b8ec9fc768e,0xf2b3879405e511a5,0x28864a801400193,0xe3ebdec5ed1920f,0xf007e007a4140105,0x80082c955015e08e,0x33c04f84b045635]:=by decide +kernel
theorem safe:∀ i t,p8u4d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d3
namespace Cp8u4d2
def R:=k1 B p8u4d2 p8u4d3 56 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d2 i n:=d2 Cp8u4d3.safe ok
theorem a0:Q 0 [0x502807f02835,0x9077028640b11c13,0x110d0a8004d,0xd16810434226b4e,0x30d08821308cbeb,0x5756f94a1e51586,0xc07c514514515114,0x628a28a2c2aca28,0xa2c22ca29ae14651,0x4d66769be3aedbf3,0xb1d79d8ff8e780b8,0xac560de6b20ce6b2,0x6ca1394d65d74d05,0x84c166b2ccaccacc,0xa1b9599437eb4dff,0x5a739e7b039e7a6b,0xaa788d362b0002f8,0x141cc0134742a050,0xe8000221a2d02874,0x3a0580bca8104345,0xb018e84411d8b415,0xc75c67eb199438cd,0x7fd5601e28a28278,0xa28b0aa0b1451451,0x511406e8a2c2280d,0xd851058a7b455bdb,0x7f869cfab807d594,0xbaec01f362b55504,0x755155154c664eaa,0x36a2aa2a9a43b55b,0x550590d144d34d34,0xa1c75d36c0e50f00,0xebbf1aecb69b1590,0xc8607e43340dc866,0x32998c866ba690c2,0x6433190cd7416533,0x1ba6334c6684cd15,0x8ff93ba6baff94b9,0x3bf8ea64b4d8ad55,0x40bd54409d545534,0xa68da8aa8aa13551,0xb6d55d05a289a89a,0x1301f0174d88c03c,0x1d365b4d92ea62b]:=by decide +kernel
theorem a1:Q 8 [0x48643031e430,0xc7285fc8728f2b95,0x86392406698c7087,0x26da631c774d318e,0x1a6332706021386e,0x31e31a8f07a32ef5,0x18fb86c57280fc30,0xc30a30ab090e1861,0x55556151c2ac2ac2,0xa38487d18436890d,0x46d35cf27f27f69b,0xd78e78ffcec05c96,0x4b0b731ca15e6351,0x84d46635198e5058,0xec76a3058ecc6a39,0x5472a8e50dcaa30d,0xa8d47835cfc1e0e0,0xdd6fd53d35cf3c46,0x4ee4b92053c861ce,0x6da605c21c8602e4,0x6698c71d90c05e4,0x70ef2b017a698c71,0xd0602138ee31e05e,0x8c9fd178345a5baa,0xd7fc6601f0c3084f,0xc2aaaac23b861851,0x85584860b5615612,0x182d184d0590c765,0xde4fe65f8399c07a,0xeca5f5600fa325aa,0xa84baa8aa8aa1323,0x7551b5155154d29a,0x36a368eca68a2134,0x42688fbbd7a6d6fd,0x2de03d77e35d96c9,0xdc96925124124808,0x300fe01bc02f808,0xf008e00ff017a492,0x422492592490892a,0x118d0773419ce60,0x9e68439a06e13027]:=by decide +kernel
theorem a2:Q 16 [0x4924924924,0xbd8008f80ff01ee0,0x49d04ba047005e05,0x2811f028640a190,0x2e35521f06800012,0x4342a001a4345a04,0x90d08e10d08c3718,0xcd11794dbc3bc39d,0x91f764a1e501f145,0x145145861018a28a,0x28aac328a28b0c32,0x8aa8b28a4351887c,0xed71f177b49bd7a4,0xc75e7602e20e5b0f,0xf359359354704e6c,0xa6ba6b2e8ecc60b3,0x596659656546ccac,0xa8d936f5c73c73c7,0x34f5bf34f6073cf1,0x1a6cb6000f702800,0x60588e8540a1d000,0x921a2d0e8140a1dc,0x3b90812474238434,0x5b8178c61df8b199,0xe3f296fc9438cc03,0xc51451451559d8a0,0xb1451451618406e8,0xa2c3082c554501ba,0x3b5439ef7c33c759,0xc07ace01f5600e1b,0xe5b0048008041198,0x2063c0b7814f035e,0x4be03f005e00124,0x184004904902b,0x818c2fcc615e7309,0xf3186784c0dcd027]:=by decide +kernel
theorem a3:Q 24 [0x129063c28641e,0xf516514221a24100,0x9000640188ec1047,0x6080100890d9061f,0x18fe0efda32415d0,0xaa1492494285090a,0xa150a150a91c5350,0xa492850b94292850,0xb92450a4a003c2fe,0xab33ab8b549ffd1d,0x713700f82ef0072c,0x724c0e05c3748038,0xb80b803cc827bc3,0xb803934d2c774c4e,0x5c67424371dc4e0,0x5e94c7d99d1678e8,0xbc1c0fd63300f492,0x4a24924804854804,0xa200062ce0314784,0x5be109f4413ce604,0xe050280180c59c0a,0x60504302e5400c,0x9200c0a00124,0x181406930308030,0x2c90d02c01e15f29,0xb3f90c39c865deca,0xb789b80f8a28a28a,0x2c3080c514514586,0x1298a83e28aa8a53,0x16186514862aeb1e,0xb5e73f7b39f27f49,0xb6f89780b8a78038,0xc51c06030190cd1,0xd80ca6030180c860,0x32982ca60321b23b,0x194c07282ca6c8e,0xc86cfeb5e65e78e6,0x5f8334f4e71188f8,0x600e0013f0283980,0x268e8540a1d00004,0x4345a050e8740b11,0xc3b020868b6031d0,0x882131689b8978cc,0x46330df19e8d579b]:=by decide +kernel
theorem a4:Q 32 [0x4b44,0x105228520b419f83,0x1f05fe08fc0c7041,0xfc01780000088000,0x26800366108b0180,0x1128cb8f78b3ca21,0xf285f86c1dcd0270,0x28140df8141ac8db,0x814320592e540000,0x44342a00134345a,0x410d089ad380c34,0x22084c23292f89b8,0xa7ca20f292c362b0,0x9800049a5820cf,0xc177835f03fe05b8,0x20de00bc00268000,0x2680036682030406,0x5197b18a3ca34f28,0x5786c19cd027833f,0x219282c65e430172,0x1c3b051cac864930,0x3a6963b269a69633,0x29dbe274d2c67124,0x86e33a5d298fb3f8,0xecdbc778395fae50,0x1f8618615515611d,0xc30c2ac2ac23b867,0x6afaac23b855f657,0xe90d56675af99ae3,0xccd73d67d37e7602,0xe4be230244804025,0x34a92831f05de0af,0xc0f7814e082f802f]:=by decide +kernel
theorem a5:R 40 2 (p [0x2414,0x10580082c95505f,0xe0d7c15f824f035c,0x108f005e92492515,0x1a4924024940902,0x18051a21e68d3d8c,0x5bd10cf4421cd027])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp8u4d2
namespace Cp8u4d1
def R:=k1 B p8u4d1 p8u4d2 42 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d1 i n:=d2 Cp8u4d2.safe ok
theorem a0:Q 0 [0x140a04fc0a0d6,0x44dc0a1902c972a0,0x221a150009a1,0xa2d02086844d69c0,0x61a110426119445c,0x3fc37e50b7941fc3,0x607e28a28a28a88a,0x314514516156514,0x516116514d70a328,0xa1b467621e1ee1af,0x3b0af9d83b8af81b,0x8978038939ac88f9,0xac9b284e535975d3,0x4163b059acb32b32,0xb3286e56650d88b8,0x878778679af8539a,0xf837a6f817a6c01c,0x20e05073004d1d,0xa8143a00008868b,0x40a1d0e816238760,0x410d16c063a11042,0x62d0ff0f7198778c,0xc27c660ceab02714,0x51439c5145855058,0xa28a28a88a037451,0x611406ec2882c535,0xd0df0d7e1867eac2,0x5f560bebb01f0c70,0x75550bf55155154,0xc656eaa36a2aa2a9,0xa43b5546d0590d14,0x4d34c6885b857a6c,0x29c27c25d760aebb,0x174d80390c8611e,0x433421c86632998c,0x866ba690c2643319,0xcd74160b31ba633,0x4c6684cd07f07720,0x706f06705f207057,0xa9807a6c01d55413,0xd54411d545534a68,0xda8aa8aa13551b6d,0x55d29a289a89a130,0x3f0374d81781380f,0xa6c05d3601f53007]:=by decide +kernel
theorem a1:R 8 2 (p [0x24904944920,0x23204fc093810702,0x9e02fc047e04f492,0x4844924b24921125,0x4418d1373447ce61,0xce68a39a10e13047])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R:=k1 B p8u4d0 p8u4d1 10 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p8u4d0 i n:=d2 Cp8u4d1.safe ok
theorem a0:R 0 1 (p [0x155413,0xd54411d545534a68,0xda8aa8aa13551b6d,0x55d05a289a89a130,0x3f0374d81781380f,0xa6c05d3601f53007])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp8u4d0
theorem close8u4:¬b9 full b4 (b7.p6 8 4):=Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R:=k1 B p9u3d5 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d5 i n:=d2 gh ok
theorem a0:Q 0 [0x100000002,0x410629be697cd0d8,0x87fe723042492489]:=by decide +kernel
theorem a1:Q 8 [0x924800924120,0x904121f3037f81f9,0xfcf48c0110084410]:=by decide +kernel
theorem a2:Q 16 [0x1202452,0x4930101492012480]:=by decide +kernel
theorem a3:Q 24 [0x25000,0x201008200200208a,0x46005b6c0c582500]:=by decide +kernel
theorem a4:Q 32 [0x18d82082082,0xab71249289249249,0x24924b2494920214]:=by decide +kernel
theorem a5:R 40 1 0x2492523=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp9u3d5
namespace Cp9u3d4
def R:=k1 B p9u3d4 p9u3d5 41 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d4 i n:=d2 Cp9u3d5.safe ok
theorem a0:Q 0 [0x924,0x92492495052492b9,0xa490bba4b1007496,0x485692400e924ca4,0x9465258ac7192218,0xa04ffdf7c6df37e3,0x15ea94075e3d6336,0x83c0f7ed524b249,0x44b2492494492496]:=by decide +kernel
theorem a1:Q 8 [0x18e3880,0xf2425b108000fc4,0x104107158ed88026,0x312492492497b8a5,0x5255249545249284,0x6492007c7148020a]:=by decide +kernel
theorem a2:Q 16 [0x4924,0x924854924b1f524d,0xb092492492492457,0xe015fa4924924948,0xc07d249b61242a15,0x24a2492480485480,0x4a20316da18a5818,0x815402bfc836c101,0x75102aa410028600,0x9a00000440062232,0x20300202c0821342,0x2caea5b6d03a6092]:=by decide +kernel
theorem a3:Q 24 [0x9249241249250,0x249151149400a28e,0xdb4c084e6c66962d,0x8017a5a2c4218817,0xc5108808b6092c55,0x2d2936054c53c948,0xb2c9682629e4928a,0x47052f013a1b14d2]:=by decide +kernel
theorem a4:Q 32 [0x42,0x40927fe10406c649,0x23ae682492032630,0xde0184342836064,0x800d240141b490a7,0x214e025331e98a68,0xc9b69a00f1c74d00,0xdf020cd9415c9208,0x6f1404a6a2f6418,0xc922514894162052]:=by decide +kernel
theorem a5:Q 40 [0x976d2,0x4824950d24a4719e,0x920501124a043608,0x2492092412090896,0x9a8918f241a820,0x6040e04909824824,0x122b70124924904c,0x24924904cc3004d0,0x4918f04830104838,0x924260800000e800,0x2675c004101b018,0x10000002200009a,0xd9a084580c008]:=by decide +kernel
theorem a6:Q 48 [0x581242684595d4b6,0xda074c014a269215,0x2494492490092402,0x5102184924928a80,0xd249240249409021,0x8056cb2d30522c31,0xd801f82b00758581,0xf817807ecc578801,0x4cb28b05b69803b6]:=by decide +kernel
theorem a7:Q 56 [0x8,0x948b6ea040881032,0x76c0134080428,0x9608000004403b6,0x9a002082030020,0xeda402140080012,0x490a924a24924804,0x854804a20225a111,0xd3648010050dde6,0xe0ae2d3824b82de,0x34c092080406dcd2,0x3041041c0100c29f]:=by decide +kernel
theorem a8:Q 64 [0x904100eb414410,0x4110b24924920924,0x928924a215288149,0x76d2092492808e92,0x121a04148a10820,0x1100004d0006,0xc100b01801090410,0x6a0a24820822164,0x68001021a0009,0x4024020129a5482]:=by decide +kernel
theorem a9:Q 72 [0x6,0x9440001240049061,0x6d0a49249009249,0x4490a024281b48a0,0x22006c80c034804,0x86502082410c0041,0x64aa49049163a492,0x42281486ef30716d,0xe163e1ef1aa4100e,0xb41440041043d0b2]:=by decide +kernel
theorem a10:Q 80 [0x20104821a040,0x2014800890012019,0xc92400022012019c,0x820000069440001a,0x40191241841b0000,0x604f1020120191,0xa541000012400004,0x3c0ae20024830836,0x13d0010025434a,0x80000c40000d2880,0x640920024830836]:=by decide +kernel
theorem a11:Q 88 [0x9209206,0xf4904804bb692412,0x4a86948c19d240a0,0xdb0000310c270000,0x69001a400881024a,0x31201b7230db0417,0xc100a40088000200,0x10500010c000a8c4,0x13401900b2208,0xc00820000dc9051,0x1120024028f2494]:=by decide +kernel
theorem a12:Q 96 [0x2450c,0x21100a05245520,0x804a08201024924a,0xa41229240fe9406a,0x494091269a810b84,0x103fa48000800253,0x11048d02918900db,0x918c415180529015,0x524944924940a049,0x24a249449240ef00]:=by decide +kernel
theorem a13:Q 104 [0x24,0x2441009151042049,0x24928a80d2492012,0x4a04810c02920820,0x10aa2412420a1841,0x410508082010420,0x6f482082010a142,0x120820885d083b69,0x250a4a14a2292412,0x501fc04820820a10,0x208208414348208,0x20a1014082084143]:=by decide +kernel
theorem a14:Q 112 [0x12082010410e0008,0x2082420552083ec0,0x47805744b42b0fb4,0x82082010a1047808,0x20885d083b612400,0x800008430524820,0xfb010e013d12d0ac,0x18f80820a8412482,0x4000105424b14904,0x15090042a9041001,0x2202002082008077]:=by decide +kernel
theorem a15:Q 120 [0x20000100025,0x4408105248248249,0x21ea492412404482,0x492492a804924a24,0x9200869001249009,0x20a2000882100082,0x5548924924024925,0x249001146214635,0x2400010410412aa4]:=by decide +kernel
theorem a16:Q 128 [0x1129149,0xa28a0b1028925049,0x2040adc920334d24,0xdb4d34d0c7a18f02,0xcd8244c6e225102,0x208946200c934c63,0xca0484c824924944,0x92490090a9009440,0x4c03480090994824]:=by decide +kernel
theorem a17:Q 136 [0x11000,0x4d0006cc2116030,0x212810594402800,0x4bc8492480800100,0x8408059029209740,0xc42481050c460db]:=by decide +kernel
theorem a18:Q 144 [0x9f004d00000220,0x20824a0c008000e,0xd8024102010a0253,0x4a100000088076c0,0x1314e00208010600,0x40ddb532190bb0a1,0xac24701db0028600,0x9a00006411001041,0x1801092d1430010,0x1524541041052]:=by decide +kernel
theorem a19:Q 152 [0x4930924801d,0xa092429c0429e69a,0x49b69a032cd2cd30,0x2083b01224020129,0x829d209418086840,0x40048900804a6952,0x400a18910402534a,0x10000910085012c1,0x90013e10912052]:=by decide +kernel
theorem a20:Q 160 [0x2520bba8b252,0x8cc404904480,0x45021404000049,0x34d9000091042812,0x69b2004004410a02,0x49241249249242a4,0x9201249289248248,0x888612480404142]:=by decide +kernel
theorem a21:Q 168 [0xa5e,0xe08e057cd1839b1a,0xcd14140c80114140,0xd288000248009,0x20c20d82102014c8,0x2900912084400506,0x922000110428124c,0xa002011000a520bb,0xa8b2520823300224]:=by decide +kernel
theorem a22:Q 176 [0x12492,0xc9249211242c2224,0x2649249249291a40,0x82a4928514b2492,0x4844921015924854,0x92492482020b0150,0x1a2006c80410080,0x480012492490aa24,0x9248049289203282,0x45109809a240229f]:=by decide +kernel
theorem a23:Q 184 [0x24924924927f,0xf80a492413408212,0x80c904510041a810,0x480c40001020000,0x220000982700104,0x6c06004040a00c4,0xaa8140a4942924b,0x2492484482844484,0xc924924920948d20,0x415249250ab9249,0x24224a1872484ca1]:=by decide +kernel
theorem a24:Q 192 [0x925024905964a,0x60b6c01db14d2492,0x920324904819228,0xa448106a05249248,0x24924a24928854a2,0x524145145058a0b,0x1440a0504a03248a,0x448106a912050292]:=by decide +kernel
theorem a25:Q 200 [0x944224058a,0x2492041592b86408,0x2810410b70000b10,0xbe5944b6da03b6c5,0x2e963b2420901920,0x900900041a014001,0x4410c004164aa08,0x8220860004164aa]:=by decide +kernel
theorem a26:Q 208 [0x4a02049,0x1212206400011040,0x2012000400912010,0x94ca34821831d6c,0x264325460cac31c7,0x6d040048205f8501,0x923ad208075a0a20,0x82087a1640413241,0x808024980812820]:=by decide +kernel
theorem a27:Q 216 [0x45,0x25ed4592904119d0,0x2244a08006a2192,0xa805040c7801442e,0x2410100304182ee0,0x180c361e3e272041,0x41052905dd45929,0x2082330022448280,0x20b0010592a92814,0x4325400a000c8900,0x8000d41449088429,0x40a2192200900064]:=by decide +kernel
theorem a28:Q 224 [0x25962433d0396d36,0xd303947b6c96da62,0x502a68b6d8490480,0x60433c0120100064,0x1040409240241019,0x25a208291429058,0x44000134004,0x100b01801090510c,0x9540282400c4a400,0x35104805043405bc]:=by decide +kernel
theorem a29:Q 232 [0x120021404b402449,0x2017e046035c0238,0xd766c4082a104940,0x840ac5050201035d,0x80286009a0000,0x440041040600424,0x9049248242208201,0x110400482112060]:=by decide +kernel
theorem a30:Q 240 [0x490a,0x924a249248049201,0x2880520bbaca0400,0x1104289144b28008,0x488090211001de2,0x4484490125ee08e0,0x77c5b70736354a41,0x77516c9480002331,0x4244a0905dd45b2,0x55482073c00a2171,0x20065e808100171d,0x2bf0df400923001]:=by decide +kernel
theorem a31:Q 248 [0x24,0x964924925342b6db,0x69269b6c858083b2,0x490492492534aa49,0x26c19f8479abc10f,0x7cb4f05bc0034480,0x9001ef925148308,0x200a1204320864a,0x4148a0020022001]:=by decide +kernel
theorem a32:Q 256 [0x20800f,0xf414410410f60592,0x410401a829142904,0x1031f0b232f5b6c0,0x84c90645b6db0c0d,0xd83af6042609c0ea,0xdc8b648201d68288,0x41043d0b2000000,0x2061020121a20829,0x12282d24901cc1fb,0xd7846497bec1c16f]:=by decide +kernel
theorem a33:Q 264 [0x128a284,0x883ad20920820314,0x7244a49302564148,0x924924124a14a15a,0x14925925923b0000,0xd100049841d0082c,0x1220001a256e,0x249821211349090,0x4105228520900b24,0x200d4144904822b,0x50007f80004a4060]:=by decide +kernel
theorem a34:Q 272 [0x909128a282c4,0x89422e9249241215,0x2494492510a9440a,0x4828a28a0b1411f8,0xa20520510ba49249,0x20924928924a2127,0x4a20485d24924814,0x92152491490221e0,0x411f492117110334,0x52020a0443c10602,0x885c24925129fa10,0xf4ffe81fd273c037]:=by decide +kernel
theorem a35:Q 280 [0x1201200a18,0x418150b1170b7097,0x3773ffd70c400164,0xb44b0806db049031,0x2496db2256d9612f,0xd924924950914924,0x84bc1c1349248104,0x4a2514912041a81]:=by decide +kernel
theorem a36:Q 288 [0x134a209240169811,0x20206c3204100820,0x301041000c013c7,0xd236089be4202084,0xc0041063ad208075,0xa0a2080410f42c92,0x8075a0a44004104,0x3d0b249209031f02,0x3e031c3ec343e15e,0xd841314f2c528b1c,0xb7a86c5349249149,0xa9028a49649612f]:=by decide +kernel
theorem a37:Q 296 [0x192d,0xb606ec082895b2c0,0xd10004d0a016924,0x429983f1d7e0cf2,0x7178dde0b7c92033,0x4d24db4d368698e1,0xa63c083360082637,0x236489f920604928,0xc24031201d6a0082,0x820b25524128004,0x208040a0129079e,0x5ee62e1bb8275e35]:=by decide +kernel
theorem a38:Q 304 [0x4904914924800944,0x920907d812701ce1,0xf6097856924259d3,0x37a08f49ce995c3e,0xd208201d68291421,0x41f616465e921f3,0x316283c06fa25a8,0xcf6d813820206205,0x508140a0550a29be,0x784df527e0176d83,0x3ee5eb5802041509,0x2492810564690815]:=by decide +kernel
theorem a39:Q 312 [0x4ff8,0xc3f0227e0c2db603,0xe082f8235e0dad24,0x824062c17b820f01,0xee89608b78400184,0x410c04082554860f,0x81f9fcf026be0c2e,0x4628e08d78236e0e,0xa00004d086630000,0x440046dca1804184,0x32182124a0481494,0x82a41018b05ee03b,0xd163a20f1a8120f3,0xc11c2f798307d635]:=by decide +kernel
theorem a40:R 320 2 (p [0x1229209049225,0x660419128a4075e3,0xd69abd107a15c16f])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p9u3d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))))))
end Cp9u3d4
namespace Cp9u3d3
def R:=k1 B p9u3d3 p9u3d4 322 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d3 i n:=d2 Cp9u3d4.safe ok
theorem a0:Q 0 [0x92573512,0x4924808034144e05,0x62163363c6057b54,0x92401f492495490c,0x831dc7ac0ac66c78,0xc0af5d7149200fb7,0x5d63febf1e6fc62b,0xd5249005d2496183,0x1dc7ac66c2b5c3d1,0xc66c1d5249005d24,0x2249259249089043,0x4aab7513bbeb7736,0xec2fdd55b8ef5032,0x14482b144f3d705,0x73c70560ea001e02,0x944020a2c7e7ae3,0x91e2b5e0ac1d4001,0xd2400f4800e9242b,0x4a8c92492455a0e5,0x6a495b68c5355248,0xab4256a44020da3b]:=by decide +kernel
theorem a1:Q 8 [0x300c40001,0x2400063483682629,0xa89ca7eb29ea7357,0x384fc65315a80ed1,0x4595c0e052a90301,0x2b1f27d6c357392a,0x7f27c648ac9d524a,0x24904920200d063b,0x8f58cd815856b815,0xed52492192492052,0x49543020804d58f9,0xbeb517ab9cd159a2,0xbd75534516570390,0x20c04ac7c9f5b0d5,0xce4a9fc953f922b2,0x754924aa4844924b,0x4492100690431aa2,0x737d6736df9be334,0x5613d52492a95484,0x4924b24921125402,0x31ab1f37d6735739,0xaad7345613d64924,0x186386663e853ecd,0xe15cade46fa47fb5]:=by decide +kernel
theorem a2:Q 16 [0x12c8206761a02fd3,0x10a9d4d20d42da4,0x3a093298ec0ad249,0xee9249a6924f6a95,0x493a9d4c4c6300af,0x4ea69148072a4532,0x9a452e8829769a45,0x329041061a0d23b0,0x63a0d2134925e349,0x2027a4924924807e,0x916d2492295a95a9,0x2b4829251089555a,0x6954aa97cb69548a,0x552a882a98da6954,0x9013d24954a82a9e,0xc08e924928464920,0x1b809f2401052492,0x491f4569548a5510,0x23a492452a914a80,0x5248a017a05a569a,0x5229148a4412498d,0x220d24f692f1a3e3,0x4aa01fa49201bd20,0x2f49556a49242956,0xdaa7f4aab6da6d05,0xc47d2a92b5234d27,0xb56a148a663804f4,0xd2a994ca4294ea69,0x529d4d2153817063,0x5536ea702c675528,0x8000000da08a279e,0xb9accdc1593e382b]:=by decide +kernel
theorem a3:Q 24 [0x49242a554295,0x252492450a914280,0x5205ba152aa140af,0x11342a4542912503,0x497239209748a555,0x69a152a2829d0a85,0x4aa5610553db4d0a,0x92552a92552a0a55,0x2492846492009f48,0x140860c4d44c6301,0x3e81a69148255291,0xbb4927b085a452,0xe8829749a45329a4,0x5301062609704904,0x9054649ec124160a,0xa7b6993492092092,0x92682e934d20d36,0xd2480e974f608f26,0xd249249059289eda,0x64a24da4bb6803f8,0x19e1348a60348212,0x100018092486f20,0x490480412690c380,0xc4c144927b049a4a,0x4624492410f90261,0x20924c34108830d2,0x61a0827b00834104,0x1a82a0106030d815,0x3f828154104124f,0x716db0206f02f815,0xf20415810701dd0c,0x601be954d2290810,0x49ec2b62b40243a6,0x914ca69245329824]:=by decide +kernel
theorem a4:Q 32 [0x20827,0x37a6041ee4e40820,0x100aa49410b811dc,0x241792b901000602,0x82001e0820cf80a,0x1a60720410080728,0x9928247039b84837,0xf2556ce346192c30,0xc04104104260800,0x3820831c18137f3e,0xc3b181cd65703981,0xb4c08ee057607bad,0xb6d314d69a207382,0x94d9b041afb6c53c,0xef51318c073aa69,0x14825056805d849e,0xc214900404d22994,0xd22992406fc93038,0x1705c7b9248483a1,0x8ee9269a18ee7662,0x702e0ba023b1d926,0xdb3228b0f30d6201,0xafb534aa5124934a,0xa4520ea4109ad6d2,0x8ed646954da82a6,0xd548a76c0cfcc306,0x3e0703a505dc531d,0xaa1f606907038109,0xeb69b6907036a3b1,0x4d5069a7026d368e,0xd65e0da082e82131,0xdaa1c1b6d4924924,0x924924854854a148,0x5113495a90a92a94,0x2902fc44d248089a]:=by decide +kernel
theorem a5:Q 40 [0x13f55b0904,0xdc0801a696ebaa42,0x430af2576677ad1b,0x7aba0529825f8698,0x1a3053fed3021382,0xd276d302f53821fb,0x6d817929024ea408,0xfa8b28a110d82003,0x410770411d820d81,0x121b26bb6c484d46,0xe05164578a609b8,0xa61308bec0820e04,0x2795042795a69070,0x36e08782ee298249,0x27bc882132510510,0x42609a084d249249,0x2f52152452149492,0x49249249258fa112,0x492494285090a924,0x2a572452494285ca,0x1494285c92aa9280,0xf041d24925ea457,0xa91092490aa15ea1,0x413241497a855ea1,0x50abd50af49249f4,0x36b1f5e864966507,0xfc92484cd0c17492,0x4c0e51fc1706e49a,0x6960ba7b283fc927,0x4b05d090dfa4fb11]:=by decide +kernel
theorem a6:Q 48 [0x1731005ab80,0x34d604be42e5a,0xe66c0be0378dc749,0x2573490892497b92,0x4908904329fd8eee,0xbdbddcdbaa7f761d,0xe3bd408804a20ac9,0x24f04702ef0b739,0x608ac32c04125004,0x149023f04701bf02,0xdf39608ac32c1481,0x8181677c2424f8,0x9d8a250259c958a1,0xc084f20200403010,0x410598e01066a492,0x9623118d6f142370,0x927118b201661328,0xc592762a32715e8c,0x59c52b1438e2167c,0x86331c4630104924,0x90490d826921b04d,0x241c6b6482486c17,0xab9211f04264824e,0x215fc5905464cb88,0x55f151fa4b2486c9,0x9490d924921b2592,0x4364cb826aeef0b8,0x26eb0a7e54909b21,0x47c282ce54109ca0,0x84cdd81041c0e298,0x38909b8381c12f04,0x2781249c0927b098,0x45c1041041042613]:=by decide +kernel
theorem a7:Q 56 [0x4924,0x820131119dae85e0,0x7be0d381fc09fb67,0x856832f941827f0b,0xcf83bc0efcbc524,0x832fa84de1618f07,0x381bf662b898c606,0x3e9d48a403492853,0x29050105348a6520,0x924c34103b063a4c,0x3da4925fb490116a,0xe92492a920201588,0x58158cd8f1815ed5,0x24924b2497ed2422,0xd5d2484482d99858,0xad44ece6d9f1b22b,0x51eb248249200442,0x1cccefd0bd6bc187,0x3380ff371f6aa7e,0xe41144ac8ae72006,0x46daa7e67abe85eb,0x5ecdb0c2ff9b8fb5]:=by decide +kernel
theorem a8:Q 64 [0x4a4018,0x921024824020931,0x30c380c4c144824d,0x91891049a0804c2,0x4124264924a9fc10,0x882484c986bf9d61,0x8140a0536c604104,0x14080490af930b5b,0x382dc966b921c753,0x45165702a9f40e00,0xe84855c985b0c15e,0x4ea486fc9d9922b0,0xc049c4368124120,0x104989861c06260a,0x2490e3824d252312,0x24921bf04c241242,0x64924a9fc1088248,0x4c986bf9d249248a,0x5522952516524922,0x9548a5402924505f,0xd05bd2ab67052291,0x48a441a492a7f488,0x34931a4824911148,0x2163360563c60569,0x44e0ea9249549089,0x2496892425cd2086,0x3429e688ce61b734,0xb66ecc262b4924aa,0x552112492c924844,0x951063428e688ce6,0xa73435e692c262b]:=by decide +kernel
theorem a9:Q 72 [0xc,0x20007ec484380092,0x820da5c192d49f2,0xe8e5523a8c56ceb2,0x4c34901c26527e53,0xbee5e53ba9de1cf9,0xb8fb513f72082021,0xc98a6019809959fb,0x7b97b47d325e6e3,0xed40000fd8920000,0x8624823d3e60e1,0x2e68e291f0ac6a00,0x610003f6248009,0x20820c25c192d59f,0x2e8e5523a8c56cea,0x7ec00010c60028a,0xcf9839acd1c25e15,0x8d520502457a6043,0x4e08408040386043,0xf090bbe04010134,0x8060208208213045,0xa0823b061aa03b45,0x165702a9f052a903,0x8684859c985b0c17,0xe4ea4821c9d9922b]:=by decide +kernel
theorem a10:Q 80 [0x9000201040,0xe7c0a30fe60e68e1,0x2e12f0ac6a924900,0x92494492404401aa,0xcf3706a2f59f9ba9,0xa4b318ae6104021b,0x360f68f2b3f291c1,0x15e527cd40020022,0x208cc1149f30734,0x73471a0f85635000,0x431240001840049,0x4102b818d49e63c,0x19cd67e632584c56,0x6ea0017390000082,0x33008a4f84b9839a,0x38a47c2b1a800480,0x10c49008c3f98,0x384b9a38a47e58ac,0x6a00007ec4020000,0x86208cc11e9f30,0x7097347148f85635]:=by decide +kernel
theorem a11:Q 88 [0x2481ff914bf21c0e,0x9a492180b05b9fc9,0x9a692180bd34d32a,0x49ee3a0b8038493d,0xc2662982f0003ee6,0x87bc0a03ce009a00,0x2874000110074549,0x8743ae8288761a03,0x20820300a282125,0xa85250a1724942a,0x14942851142a1494,0x285112a91da350a4,0x50a2001e0eba150a,0x85143be85428a914,0x2c05a15242a42a15,0x2892485480485480,0x4a202481d7926070,0x2e0ba492133423b9,0xdc774934d0c774c3,0xb2702c7787705251,0x8e930002000000e8,0x2293e60e0ae39be1,0x2c9523c51b800860,0x439e200009a000,0x16446403a00412d4,0x9e0bc182c560b737,0x9ed48e0b51ba4924,0x9540249251249009,0x551046a93cdc1a8b,0xd67e6ea6a91cc62b]:=by decide +kernel
theorem a12:Q 96 [0x24,0x924b0c64cd2c3749,0x230fe18f03a5820f,0xd24b25c0e9633087,0xe51921bca392921,0xb8c9334ba5028140,0x89c0a0d6443e0506,0xb2086c0b0d018000,0x43044000134001b,0x406c06044d04240,0x85c21420041e828,0x8008034000810d42,0xd002085a1648542a,0x49249048514d6854,0x28a9142c16535a15,0x242a1528924a2152,0x881524921334305d,0x249303a582e9269a,0x582e92e5193a551e,0x51c1490dc1499248,0x63d34a3052482292,0x297e285604771422,0x3cc2920c0e808124,0x5241029241029207,0xfe285031422079e4,0x820c0cda88682011,0x21b26a0002074050,0xe6000408ea0a840,0x90012012c020b2]:=by decide +kernel
theorem a13:Q 104 [0x492,0x4925124808c81138,0x118103812f82d825,0xe15a492552422492,0x592490892a10c688,0x7cd119cc3be696cd,0x2584c56000049f10,0xa643461fcc1c0ff,0xc12bce582f471a80,0x1278920000c200,0x24820834a171ea4f,0x5e0c16e7f05c41c,0x76ab77754924bf69,0x211249255242010b,0x811812380fb82d82,0x5e15a492496492fd,0xa484492112086644,0x623f11bb21ef64b6,0xc92d462b4bf69249,0x5496492020f0231a,0x80f38117825e15c4,0xa4824060c22916bf,0x143b2562844fd852,0x413038434100c86c]:=by decide +kernel
theorem a14:Q 112 [0x24924044df,0x20a03924db00e601,0xc764db4c0b828334,0x7700e3a08208ec15,0x50a2a4d0a8542a15,0xa85567685492150,0xa90aa0a034924804,0x928920360e814000,0xc0b100740a050ee,0x1d88400248680c09,0x20c20da492404773,0x4c0b8282d27249b6,0x98071d9368280c19,0xa601c7410702c154,0x1693000026702818,0x1623a00028740920,0xe8140920c3b02e1,0x76ec0bdb607104,0x7781c08ef0bb5381,0xc0e04078160d20e0,0x7020bd083a9c090f,0x3a0aa434a48a1d14,0x22052410480c1049,0x418199f9e21a080,0x52224364553a4924,0x52a92452b9121a49,0x14aa4914a8884ae9,0x54922845fa245220,0xd86348a44958c691]:=by decide +kernel
theorem a15:Q 120 [0x5,0x5e050e8000c0b100,0x740a050ee1dc8632,0x301d0202e4643a0,0x4906106c0001e605,0x302c4000143ae8a,0x9c09200e89202c42,0x50ec05c84422e10,0x6c0014f9a2970280,0x3348a3c4740143a,0x129803ae8a1c0b,0x4ba3b13f8161a030,0xe894c148868769a4,0xf7b6c0e208ef023b,0xc283b6a7038160c3,0x9d0703483816082f,0xa0e047781869769,0xc08ec1541555490a,0x2a48551248542a49,0x8549448542a854,0x301685480c92490a,0x2a15513ba8854924,0x2a15201242a15289,0x2012a850030aa705,0xa28a28a277144de,0x28a28a2c3080c162,0x8b0c23b15514060b,0x1d8ed0a8542a150a,0x8580b42a49248586,0x2492480492892032]:=by decide +kernel
theorem a16:Q 128 [0x155460ea,0xa2aa2a98d6eef074,0x4e68aa8aa690c5fe,0xaa22f7b190d144d1,0x779a2e7440340021,0xa80002000d00003b,0xa20a841480006816,0x78c2c71250a8143a,0x124340798140a0,0x5bee8b5f0ee42151,0x40920c202dec8542,0xa150a8542a15549a,0x160a0b492490aa0a,0x8549248049289203,0x60800120004100f3,0x854320101208ea0,0x8852002cf400c2bf,0x822800104804280,0xe8280082c0435068,0xfec00163814002bf,0x1142e15028058004,0x90d0e8058140a051,0xf87701604901611c,0x21a1dc0bc0b01d00,0xadc0006058080a0,0x10d402090d020a4]:=by decide +kernel
theorem a17:Q 136 [0x6d,0xe10a10a820820a10,0x1a086a16802042,0xd082084073482080,0xb984284142000367,0x80080404821a85a,0x10805fe90035f085,0x31682010a10d5c0,0x10034f030d1c086,0xa16804842d010832,0x7422605ee965902b,0x25764a8c6c834834,0x9069a018fcdb58f4,0x37619fa4062c0428,0x410c337000080034,0x21a104201878031,0x60008814937d1978,0xa8a00002b018685,0x4d698000c9c63e0c,0x345a6b4c084c3422,0x488692633435f249,0x260718ca78c65378,0x3c56490998d843c6,0xc21c9a27ac7087ac,0x708789c684cb70dc,0x6c34918bc4718e22,0xd068c5834320d0c,0x8371aa3537800012,0x4342a001a4340c3c,0x86390d089221a11]:=by decide +kernel
theorem a18:Q 144 [0x4924924902862c2c,0x3c0e5c0e9d439d00,0xfd61faa439f49249,0x26528ca4b1480d5c,0x3ec0e3c0a3d12d00,0xbe97da4924946524,0x97a9009250240443,0x4fc5ba5b7450f6b4,0x1ed53fbbaa492494,0x6524924024940ca4,0x44347c5bab2f744,0xff6bd7ed88fbab2f,0xe5c0003348e3c,0x4742aeb4c000094c,0x345a00b4514d3685,0x4516894c7422eb4e,0x902db63b498dd698,0x1a00030dfc0002,0x21a80000e1f442d,0x82100c1c4211037,0xf068641a19088000,0x124342a001a43428,0x5c0921a11c21a11c,0x63346ef0c30c3ea2,0xac2434618551abab,0xca33757d5619595,0x7d9465fea8de0f8b]:=by decide +kernel
theorem a19:Q 152 [0x4,0x962d2492a2a461c8,0xca3cf492492452a2,0x249268fa57449229,0x1101a8e40dc63492,0x4920924947001bf8,0x973816381eba25a1,0x587da49249009249,0x409240442c48b30b,0x15f89dfd25fa2bf4,0x79ecaafc0000031a,0xa80ac20000490d0a,0x800690d168124342,0x38434238c668ddd2,0x4924924925ec080d,0xbc0f1c44bc0abd29,0x1d78c6a924925194,0x92494092502f5011,0xd9f16e96dd153db,0x107b617eeea92492,0x4941cfa4924925ea,0x8ca035f05b03bf02,0x9f4a475e31aa4924,0x90092492b076e924,0xa04808992d8ebf16,0xc8a5fd523fbe3675]:=by decide +kernel
theorem a20:Q 160 [0x921,0x1e0b26c702e6905,0x8ec94cd1dd23b05a,0x458ee058ef53a3ba,0x605ca6605e31c92c,0x724d8e981705924a,0x6698071d934d0c05,0xc7417a9d302e0b4c,0xc0387b4924924924,0x82316182e3c605b,0xe07fe948e4a8dd24,0xaa49205469249219,0x25ea07d490208047,0xf8b7551eef8dd16,0xbdaa473da8dc0000,0x868002021a00007f,0xfa0410fdd4800028,0xa00a07be30f5c474,0x605000124345a00,0x3a7d21a030248aa,0x708e10d1f78f9c5b,0x8178c60034d00018,0xd015340000921a15,0xd05a681243423,0x8434230dc6335a69,0x249248c4182e059e,0x7be948ebc6b1735]:=by decide +kernel
theorem a21:Q 168 [0x425124858c38b09c,0x86e42f271cb1f663,0x8ccb1f7695630938,0xe589290259c41203,0xd8cb246618e4c668,0x60ba49628fe4d5bc,0xa3f82e91992e51c6,0x74b2e960b29af63a,0x551909e0ba6241f8,0x2e3209a0c1412091,0x43202e244d27b981,0x610a109869040249,0x2105e0b26c702e69,0x580b9299a691d90,0xeb63b8163bc6321e,0xa74d34a66d0c3099,0x544c634ea5414834,0xd2a111da602d5381,0x790a4814d209a4f7,0x4920d34824934934,0x9ee4963926c702e0,0xba480b9299a18ee9,0x202f0ee474178063,0xb9a9c0b82e9a1a4f,0x74cd0c2924928555,0x37a17242a8524942,0x85110aa186769542,0xa145043963494285,0xc942851358d42854,0x2a145207a150aa14,0x2c05a15242a1524a,0x2492480492012880]:=by decide +kernel
theorem a22:Q 176 [0x140,0xa1d60506b247f0c8,0x164a058680c00000,0x4400013400410422,0xc0600425211dc216,0x28b28a1824026134,0x8688ec9040457124,0x39c446fada4b4120,0x24124d229227e61a,0x5148a3f516514221,0xb208048261208ec1,0x40488e243642339,0x17c90914895ee050,0x5020920934922b9,0x13c88e0ca493d824,0x9121a09341261248,0x301361268000342a,0x281018680c008821,0x8048868541a0e604,0x61c39854220d8630,0x8c34d84c34c7a844,0x9d4229249250a42a,0x50a4a148558fa92f,0x52492f5249449248,0x86e2b69250a49285,0xa1215429259250a,0x552161ca1494285c,0x94291217a003c43f]:=by decide +kernel
theorem a23:Q 184 [0x1b6,0x25b84c95f9561929,0xf0381d2823bd95ce,0x8348381c0ea4762a,0x4f3a08edd24fe541,0x99a0d34ea4f7482,0x3b04104109823b4a,0x5a081090412123e,0x804c263188ec104,0x4a4448ec86a4924,0x22492592490892a2,0xc691fcd119cc81e,0x68ddcd2584c56008,0x21a82084422108ef,0x1ecf092f082f148e,0x77f18d41048deb2,0x7243923d4ee06724,0x3c4c634e80d27b14,0x834922956d29534a,0xb41429a44868a5d4,0xd309a4f74821405,0xd949b12120908df0,0x6124b14316c57b14,0x221a10984900808b,0xf2490590c98cd2c3,0x7492c864d5bca3f8,0x6e91992c2a6fca3c,0x45869b0870ec74b1,0x9d34b19c6631cba5]:=by decide +kernel
theorem a24:Q 192 [0x42a150a2a,0x4d0a8542a452b050,0x5a48549250542a49,0x2402494094400009,0xde050269a8540a0e,0x600008868798141c,0xc131c0b11c4a7014,0x5f34343ce0335088,0x2130cb0800120004,0x80403cc215020050,0x28088ea0882a4273,0xa8308204d4820522,0x40c5088ec1041002,0x2434052f80e8009b,0xe01cc0008080a041,0xd4020025820b204,0xd702874039802680,0xa1d0e8141443b19,0x180e80e822321d0,0x2082030020004cf0,0x28398026300143a0,0x148803a05968761,0xa030208687653052,0x4c70007981603,0x143ae92fc91,0x50ec10405930,0x160590927b028a48]:=by decide +kernel
theorem a25:Q 200 [0x340a00140a4,0x8342a2800002c061,0xa0535260010a5f00,0x6053526012200c23,0xc64c349b19a1b70,0xc000601801814,0x600004900605000,0xd200c0a034981840,0x18164868476daf7b,0x6049c0aa08c03926,0x92698a4f869000e4,0x26680392147e4803,0xd7b0702ca78a7059,0x2426601c7700e49a,0x601c774c4e39c174,0x24d28b943e3a4c28,0x3801801800610060,0x50030030030030c8,0x1c29cb180030248,0x302818401816480,0x308eb188602e4b1c,0x9303a605c16405c8,0xb2668602e3a0b93,0x4d300e3b89d302e0,0xa4cc0324f601a041,0xd400010004c0012,0x605a0a8416400277,0x800d84e7d250a814,0x3a00008868028743,0xcc0b21c4ff1d93dc,0x2a281041018010cb]:=by decide +kernel
theorem a26:Q 208 [0x228421,0x529147ea2c941201,0x240188ec90411d80,0x1122525ec216451f,0xa8b2504904024803,0x11d9a6823b014bc4,0x800018140030028a,0x490060500090,0xc200c0b24018160,0xf58c0a0500301de,0xc00c00c10c0b9e6e,0x60000490060500,0xd00c200c0b24340,0xb0078a4e28a2903d,0x7de28b0ded52a78a,0x28a28a88a0374516,0xd1416ec2882c535d,0x4b6bdac814b64a8c,0x393493151f4c0b1,0x34849336d007b14f,0xc000300060503002,0x8a00003024803028,0x30248030280d26,0x61240184600f14d,0xd292f6a292f610b9,0x45ec12012411dc20,0x900623b012248507]:=by decide +kernel
theorem a27:Q 216 [0x492c724c0,0xe98170592426684a,0x723a0b934d300e3b,0x89d302e0a4cc0324,0xf7a1840480085012,0xd00925ee08e161e1,0x1e2cfe26ae71ac5,0x502010afe80075e,0xf08f15df68c9cdcd,0x6079c0143004d000,0x22002082030020,0xa8f7b0588c1656f0,0x5e8cf79b77508201,0x11052f716df0acf,0x34701be4b91c32c0,0x9042240c12f716d,0xf04cf3470abe4e6c,0x6a00600600600608,0x60dd7b0030000248,0x30280030240280d,0x2606100605921a05,0x803c51f4b6bdec81,0x434324d24d3153f0,0xd242499a00f6c557]:=by decide +kernel
theorem a28:Q 224 [0x924928,0x55537e48550a4928,0x50a2215430971d2a,0x850439634942a96f,0xd0b922dba144d635,0x8a28a28a2ab3b6e,0xf967c51451458610,0x1d8c51612d7c2577,0x14b4e280cacefd75,0x5250a4a115250c39,0x24924a14288924a1,0x428895400643c922,0x851000f297d250a1,0x5249515430e48a49,0x24a14288924a1428,0x892850b903451302,0xd42a0020022001d7,0xbcb6fc59fda32737,0x35859700137cd059,0x7004d02a28143a00,0x8868028743a050,0x510ec34060410406,0x40ed242a492892,0x4920124804a20007,0x7b0188e12c7c2b3f,0x455ce73d40003004,0x2191806a802c2000,0x490060501a4c003,0x48030280d2606100,0x6059200c238aae03]:=by decide +kernel
theorem a29:Q 232 [0x92492,0x150a904854928615,0xa56245250a15288,0x550a1528a4a85254,0x25120844c31a7f8c,0x8092cbf274a4ec53,0x44a38981d125ffc8,0x98492722490d9291,0x24925df049b8951f,0x8000004100605000,0x300c00c0a03000d,0x258030280cd60610,0x6052443423b25a6,0xdb024e04a608c03c,0xb4d968090bc744c2,0x6601c01c92426686,0xba49260597fa529,0xe29c164d34b05d0b,0xef89cb5f82e82921,0xb2f7979e0a4977e4,0x926c201007202e49,0x9934b0480604760,0x4c0b005820101921,0xa92850a2a492861c,0x90aa149250a14442,0xa852a8500301821c,0xb1a4a154bae85c91,0x73d0a2605a852492,0x892492012892017f,0xe000ef60311c2b3f,0x84b8e0b7573a8bf5]:=by decide +kernel
theorem a30:Q 240 [0x92080390,0xcaf24c0cd0882006,0x490062082193e080,0x1068040000a28323,0x8005863fd1d01814,0x221a2d00098c,0x6f0d018104345b01,0x8aa7088213317ea2,0xd428a8542a150a91,0x42801a150a854924,0x824924a24928854a,0x2054da05a1db484a,0xd0e9b2d0e8b22613,0x90c03db189d242a1,0x52152482428a8542,0xa49448542a450b25,0x42a42a85442a5118,0x1d2154292492850a,0x128542a150a55433,0xf14e3cdd24942854,0x94285d106d0a497f,0xd69717dd24924942,0x8509250a152428b9,0x2492850b0987f285,0x2c9429125001e019,0x85c46f36d029b484,0xedb14d68769b2d0e,0x8b1332d8601ec60f]:=by decide +kernel
theorem a31:Q 248 [0x1290d8e200e45,0x1fc994c6bf10d120,0x8248003200c435bc,0x10400804486c864f,0x1abc0a0e643022,0xaff450b8540a1d00,0x44345a1d0e8740,0xb11c6a702911d16c,0x63a1104262d4a29,0xd3ea2ca28443608,0x20020821a5e08ec1,0x104486c82478245,0x42482012000c80,0x311d90411d801101,0x90d904be90068f40,0x1a1d04019fc21620,0x2124c101dc010b6,0x84350b41408267,0x700a481c084f200a,0x702017419bc9030,0x26679007811d9265,0xf801741060208213,0x4104270139800d3,0x4034013054d00000,0x110d0a8004c2d340,0x821a1135a7018684,0x4109809c80070692,0x4018920824930330,0xe08208014a5f008]:=by decide +kernel
theorem a32:Q 256 [0x4870f0858a15228,0xfd45928240249200,0xc47649208ec11d80,0x112042842a4100eb,0x414400000204350b,0x40082085a1649487,0x70859147ea2c941,0x208049240188ec90,0x4760337891292f6a,0x291d61439282437f,0xc02411dd84009024,0x188e92244a026f7,0x8506b66ef44a272,0x5414882203810038,0xc373806030dd1d2,0x41a4135382082082,0x8266704104131bc,0xa18b45080848208,0xec900060823b0400,0x880c86df4a436bc9,0x7b91648414490090,0x92410d6f0004486,0xc48200d9e10a03ad,0x510002000080040,0x86a168810b4232fa]:=by decide +kernel
theorem a33:Q 264 [0x4921cbc4,0x1c98198e4e21a24,0x1009000640188597,0x9008ec100201121b,0x2191e00e28fe4909,0x9a58ebd200e28fe5,0xee00f3209bbf14e5,0xee462be074b1d708,0x70e271a7e33a121b,0x868726697195c44a,0x12091d684209922,0x826830ca28446422,0x448325a0d8027021,0xad0e8cecb41957f9,0x684c4328645e385b,0x631fa502864393c8,0xb21040081200c410,0x450bc104041121b7,0xd429249250a14249,0x249142c3a121a492,0x50a17435fa4a142e,0x4a14892b00cc4f14,0x2a436bc8a3f5112a,0x12092000c105824,0x100c86c068a6b0,0x2834e3e0d64e2e05,0xc81410d8161a030,0x1100004d02a2,0x810406c060441098]:=by decide +kernel
theorem a34:Q 272 [0x2490482101,0xa3c08c141c16c68c,0x6a0803d249200441,0x40d0e0460e9e0ea,0xe346350400e92490,0x41043033f88583a3,0x82d8258d4115800e,0x9e00074702c061ec,0x143a48300121,0xec11d10160584c0,0x49b6c921cbe4981c,0x21a2480480604e7e,0x8ec10d5f000448,0x6c91282493038436,0x28b64a8868504800,0x20190d90590c9213,0x34b3480390c75c17,0x10c139ba2cbf8680,0xe1b0c9a69a1b1f13,0xa68c930d1e499de6,0x965c8542a845637a,0x150a8542a1542ac8,0x4a69249241249250,0xd24a24a2180603]:=by decide +kernel
theorem a35:Q 280 [0x1100ed802629c,0x410020c0089446,0x78fbdca29797461b,0xcdb3a8ddb532190b,0xb0a1ac24701db026,0xef04460825e26787,0x7460e6f6a00a180,0x2680001904400410,0x4060041b9ef60b11,0x82c50e0bd19ef36e,0xea92492492552422,0xd9e2160efe08ce,0xb6096c315800efe,0x5073004c6002874,0x740a4401d02d288,0x7407602c43417298,0x290105420920103b,0xb8d0d3f0470ecf0e,0xdf35073635492573,0x4908924964924224,0x10c69730fba2374e,0xbee96dd7af8ee06f,0x243b3c9303a605c1,0x4169392426698071,0xd934d300e3a0b3af,0xe260a0326601927b]:=by decide +kernel
theorem a36:Q 288 [0x249255242249259,0x2490890431a71734,0x46733df9a5b34961,0x315a14549a150a29,0xefd0a8542a450a92,0x15242a4541406924,0x90092502510000a1,0x8910402534a10870,0xf87b78b6f82af9a3,0x736350e81400730,0x4d00143a1d02828,0x874000110d018104,0x101801000122010a,0x258210e0f0470f5,0xf082f3460efcd8d4,0x2401e7c212240a52,0xf70470f4f03ff03a,0xe4e6c6a003cf8026,0x8000011001041250,0x60041bfef60b1182,0xc54e0b73f9ef36ee,0xa001db0048204021,0x404a694286f78238,0x797829f9a3073635]:=by decide +kernel
theorem a37:Q 296 [0x7df02800,0x60594e1f3c2a0516,0x3000921a0e60f4e0,0x50283c3e7ebc8408,0xa2f90ede115b3886,0x83abeb1e31c52092,0x520814890314223,0xb041a680100890d9,0x154f06021a101061,0x1ebde167ed1939bc,0x7d79ac87d7506124,0x1026a4102912066b,0x1842c10410028112,0x3b21a12086480410,0xd0e4f2170f8f0f9f,0x9608ac6b243e3c9,0x3030501c9213300e,0x601c764d34c038ee,0x274c0b82930f7806,0x49ec0912010094d2,0xa4a1b5e08e155e0a,0xde68c1cd8d524824,0xa2490119071f0230,0x4df06df05b04bc2b]:=by decide +kernel
theorem a38:Q 304 [0xa18026,0x31c0001340041002,0xc101687bc9c1623,0x596c17833dc2d9d,0x76d819b624198158,0x382d0f0564eb2758,0x782a770617b51a87,0xb4c0dd850f4c4e06,0x47302bdf05a1e088,0xe26bbf07060c2f6a,0xa1802680002680,0x82080c1ec0555eb,0x70588c165b0588c,0xf6f6f77592612490,0x3b4131cdf08f1ff,0xf1fdc916fe737c51,0xbc90a7013f3cd349,0x36d340659a59a604,0x107639fb2fc76231,0xdbddcf62d71db9bc,0x16a37934d2e12412,0x493604fee20b0400,0xa3f780048900804a,0x63f3a412872f8238,0x51f87df9a3073635]:=by decide +kernel
theorem a39:Q 312 [0x9249248483a69,0x960fbd78478478b0,0x5f60e28de18e484a,0x1e69a484cb34b34,0x241d34c4933676ba,0xc1c77eb1d88e56a8,0xf1de0c16a3700403,0x93201e01155f,0x47047177f3060fa,0xc6a0010180006892,0x380926084c109957,0xbefcf11cb8394470,0xbf59ba82241808c8,0xc23ceb7cc17d8326,0x179e4f3500080000,0xd004d008aaf82382,0x38f6798385fac6a0,0x9018823155f0,0x47177f3070464fac,0x6a00143004820000,0x3401269608aaf8d0,0xf82385b983061635]:=by decide +kernel
theorem a40:Q 320 [0xa11080f068,0x35923f8641b25c88,0x88685400268,0x6850b804880c3422,0x84c232010692010,0x724909934a23a0c,0x9001608208010688,0xc8ec868341a0000,0x634a70d0a86458c3,0x20d0c8364b0c6001,0xa4b1854086390d08,0x9221a11c63088028,0x624000024d2c0234,0x5e345e2dbe44be60,0xc1858d6405c52152,0x192426680c10dc22,0x8b64ac5084285048,0x40419202e28fe02,0xe4b01725265725c3,0xb92c9260728fe1ba,0x492e074b19843871,0x3a58ce9a524364cd,0x2e9528a451fa8b28,0xa10851048208208e,0xc104041121b23a85,0x50a4924858424924,0xb249250a17285250,0xa17250a4494006a1]:=by decide +kernel
theorem a41:Q 328 [0xcb,0xad935934366ca6b2,0xeb4239a1b413ca81,0x765942fcaa3654de,0x6b94372b21b64000,0x28149100000b98,0x16030001902c1033,0x25264a0592928814,0x524492484cd0c174,0x924c0e960b83724d,0x34b05d3d9557e493,0xa582e84fb1188a20,0x215c2142150403ad,0x510000204350b40,0x2168410b42c920,0x109e10a100eb4144,0x404021a85a0041,0xb42d52410084741,0x173085880083f08,0x80085b0280886a,0x1682921906f92bb2,0xbd68da09d02818a,0x1c34c0d18207f604,0x2705a4e074c0bd4e,0x7dedb6d72401c7c0,0x4280817014400080,0x11843420a170b2]:=by decide +kernel
theorem a42:Q 336 [0x2062,0x492f7d12ed3f613b,0xfd63fa84dd6db22,0x56d96443ec0bb5c1,0x44782cbf21bc91c1,0x97fed704bd249249,0x50914924910e0e09,0xa4924083eb81cbff,0x7bf465feb6bfd58f,0x84c22e0006808670,0x4c000b086a00093,0x21fd0b420fb0b20c,0x8028140001100004,0xc82f928543205173,0x2c9721dd5437854,0x50208101f0181107,0x508542a14535a150,0xa8548a560b2a4924,0x90492494150a9250,0x1a9440a06834219c,0x1a1906c9704c0000,0x44342a00134346a,0x1b3044d69c061a1,0x104261100320d028,0x140c440190eb0c81,0x4091b80321992866,0x4a21654de190c8a6,0xb92e2a884598c188]:=by decide +kernel
theorem a43:Q 344 [0x10b0a4a1,0x4a1490b0850a4924,0x8517249250a17285,0x250a17250a449400,0x7918e924924a1428,0x4a1152492145c924,0x90b0e50a4a142e4a,0x148a25d001e45fa4,0x9249449249449251,0xaa15102a1583c37,0xb87170a93d1513a0,0xff549249250ab3b4,0x28492508a92861c9,0x2494285ca14aa50a,0xb92450a4a003cb5f,0x4924854824924a24,0x928854a20542b078,0x6f70e2e1527a2c77,0x40fea92492491428,0x4854921454951494,0x8a492850a8a2dc94,0x89f42a50a451dd92,0x90a29288f40d24d4,0x57a29d2491490a90,0x28a496496443a703,0xa44fa867a1aba6d7,0xa857e7da40240143,0x834703c35fc79bc,0x19bc6d782f1f0a17]:=by decide +kernel
theorem a44:Q 352 [0x92490412490,0x5024115114140caf,0x7d57f7b65f6cab3d,0x915ca0ff5122f248,0x8450129a8bd98cd8,0xcc907cfbc90fc6a7,0xa5f7897821e28a28,0xa28bea2034451451,0x61483ca8ff145f45,0x87d9590da33fd924,0x90c64cd300e0b249,0x81d34b05925d3497,0x4b0594d78982ca4c,0xd2928e59698a6a28,0x62d81858267704bb,0xe45fc582a4f0598f,0xb547ba0b148df85a,0x3bccde457d9b75f5,0x517ef14412920324,0x991afa1791cf8cce,0x44f193e25cb58209,0x24920920a248249a,0x8a1b35e28df2412,0x4146b921b0499415,0x437bb271c41271f4,0x368cf265c450d9ac,0x924924994944947d]:=by decide +kernel
theorem a45:Q 360 [0x40c2042,0x2f7e1c9e5ee62e2b,0x3c158f8d52492492,0x59288205c42c6a0b,0x2e061e0978568542,0xa152492412150a85,0x42a450a92492b050,0x1a49408ff4a20549,0x2484cd300e0b2498,0x1d34b059348280f1,0x3a6960a4cd2c4424,0x344105224505a381,0xe1b1e17de0dfe36b,0xc178f87d80000088,0x26800366108b0,0x180112af7d47f7b9,0x7172ab3c36b1f375,0x4924904924964a04,0x7f8557850b835b85,0xb825e15a4920925,0x124808a3080f0fb0,0x6af064f0fb04bc2b]:=by decide +kernel
theorem a46:Q 368 [0x2514893,0xf516514221b34a20,0x824820823ba68010,0x890d9154e904100,0x6a0a450a4104122e,0x164bf75155f115f0,0xdef06bf1e9e08ac6,0xbb6c084c90645b6d,0x81583829370597e4,0x6fc582a4f059dfb5,0xc303760ebd810982,0x703ab722d815ef82,0x92f04ddf5bc582ac,0xf05eafb548201d68,0x288041043d0b28aa,0xf86e7834f8ccf054,0xfe9020a4dd035b49,0x7a251392b1438109,0x8201c00c01c08ee0,0x524e0d20a43c404,0x109820800828e704,0x104260c48fc92484,0xcd300e0b29ae4930,0x30501c9a692e960b,0x29af13a0ba582921,0xb9a52510968820a4,0x50a4168b0786d786,0x2798b8a4f0544e35]:=by decide +kernel
theorem a47:Q 376 [0x1220001a,0x256e024982121134,0x912af7d8af7b9559,0xf2c09c2beb1f3759,0x2330c726334b0dd2,0x4b147f26ade51fc3,0x748cc965813e51e2,0xcc66535ec74aa34b,0x3c674c52bf19c624,0x104148a1482402d1,0x18f1a2f0e1f06df1,0x49e0a89c6b142a29,0x147ea2ca28443449,0x4823a0410411d82,0x8082243644aba40,0x200d414490482291,0xef155f117f0e0f08,0xef187e13f63b8d52,0x8a451fa8b28a110d,0x820800804823b041,0x23bc486c894f002,0x51c0002520304557,0xcbdcc5c61fc49f92,0xc771a84100947414,0x410410f60594557c,0x37fc1b3c5c782ab7]:=by decide +kernel
theorem a48:Q 384 [0x3,0x6054c53c948b2c90,0x293705a1e0a65c90,0xe39707960daf6ba0,0x98a7924a291c14bc,0x98f43629a40a4bc1,0x6878209789a61c1e,0x5836bdaa492b9a48,0x44924b24aa4844b1,0x43249d16eeacbdd0,0x47bab2f75ebe3b81,0xba5145094b7ad209,0x2082031472676be1,0x5e39f92387c4b894,0x92604ac82932c1f2,0x89f1cdf25ff1c5e5,0x27c51ba492490492,0x8528568524964964,0x8ecaac1d5513aacb,0xff716aa93d0fea37,0x92400cd2e1249b02,0x97f1058240010977,0x8000d10004992d,0xe804168aaf872f86,0x5798b8c3f058ee35]:=by decide +kernel
theorem a49:Q 392 [0x13,0x8e009a00009a0020,0x824a0c101557ac1c,0x16230596c17833df,0xaddd4210d4100028,0x265127f04703af13,0x7f3960e6c6a90403,0xad05220020821e85,0x9288af8d0f879783,0xbf84b04563548208,0x75a0a45084104db,0x8592fdd4687c3c7c,0x1d7c25822b492492,0x924928924a24d7a,0x5102adf403793c37,0xb87170a93d1513a6,0x9f5cb25305b600ed,0x8a60b2fc15938299,0x72478e9c153b8218,0x7daa5db492092543,0x4a4699f4902836c6,0x2c2efc261c1e1d12,0xd05fd87a8000b989,0x20000c24a0092082,0xc199ea4f0588c17,0xa305b41c770ef775]:=by decide +kernel
theorem a50:Q 400 [0x2,0x494624036e461b6,0xa79c100a44b09c9,0x85ad9cb4e492c953,0xf93a921bf0000203,0xd9592e004410c02,0x44342a0d0730230e,0x1cc2a11069a9df86,0x325184c34c7a8449,0xd4229250249059d6,0xfaf787bf959e48af,0x275e6a344a209651,0xe4f0faf13af31714,0x9e0a89e6a900eb50,0x410410592aa231e,0x345e1ede0f1e12c1,0x158d520940020104,0x205445fc11c3d7c,0x24bc25867c563549,0x49273d24120062c,0x2efc1e9d095d26fd,0x2b5c6a90094709c7,0x79f09cf024fc017]:=by decide +kernel
theorem a51:Q 408 [0x1a25be201e28,0x1e1f9c14fbc0e784,0x41104300020b255,0x432bc11c28fc4f7c,0x25822b1a8004d000,0x2200431153f040,0x42aa82098d59e63c,0x19cd67e6325b35c5,0x66ea00004d086630,0x440046dca1804,0x184321820c702731,0x88ec65c73192c38e,0x2b375000920000c2,0x248240a90e631a,0x59cc6233996fcc62,0xef098acd25a11640,0xd2c52c14ff829440,0x1252be4c2e265b72,0x45ce4ecc953f93aa,0x4925124a24924fbc,0x62c2efc1f7c27b,0xd12d2b5c6a000062,0x184e0000d2003480,0x11018f16635dfa8b,0xcb5e6ab5cc7a9a4b]:=by decide +kernel
theorem a52:Q 416 [0x924940e92125492,0x4b24921120bd1a51,0x5a89ddf5daf77b7c,0x768ac16a37914904,0x824912b3020c992f,0xf8478578fee48fff,0x12e28dd24824a249,0x8c84bb811a3f7a3,0x17a1fba25c15a492,0x41240649205ef023,0x451743ef44b5ae15,0xa492552422492592,0x49085348218d2f39,0xa2352f943d11f3a2,0x4b298ac002086800,0x2c21a00126507841,0x65aa000043124000,0x1840049041010e63,0x1909cc62339975cc,0x65b098acd2582908,0xb206963105469048,0x24907c985c4cb9e,0x48c5c9d992a7f275]:=by decide +kernel
theorem a53:R 424 1 (p [0x4928920,0x924200d40a271eb4,0x7ff42b5e342b8a37])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p9u3d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (A (s a34) (s a35))) (A (A (s a36) (s a37)) (A (s a38) (s a39))))) (A (A (A (s a40) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46)))) (A (A (s a47) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (s a53)))))))
end Cp9u3d3
namespace Cp9u3d2
def R:=k1 B p9u3d2 p9u3d3 425 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d2 i n:=d2 Cp9u3d3.safe ok
theorem a0:Q 0 [0x4924ac2,0x9005248a55229548,0x94914f348ab5200a,0x45220d48a45228b4,0xc1a481dc12cb95d9,0xf5e4dc3ecf8d915b,0x22bd75555037aa8a,0xa694d179a2aa2a84,0xd545e60275401e53,0x4510339a05f34262,0xb72bebebcdb87c56,0xe0f158af5d524922,0x92a28c92492452a0,0xa4924e4f4a8c9245,0x221004260d0426cb,0x57d9953e6dc3ecf8,0xd915b22b0deb0a65,0x36dfc5614de60578,0x5304a68813e2b918,0x5392011e0253853d,0x314c2726da680304,0x5fa6803c0e07609,0xc43c26e5709faf36,0xe1f15f8c262b09ea,0x807e9556a493cd24,0x22455aad4ae1da55,0x7b6a56a56e492422,0x410c2b6aff39be61,0x7ce6f9707f22b45e,0xa9201ba5524f3490,0x17a555a92495295,0xa9503b4aa5554852,0x9042915b57f9f5f3,0xe3e737cf8f915eba,0xa492013a49393d2a,0x3249249156da01f0,0x524ad1464922ad08,0x23b0e82136dbb57,0xf9f5f39be5c1fcc9,0xff9cdaaf500005c0,0x780268e8540000,0x74345a2d00629aa,0x410d16c063a1115,0xb57c67eb19c5fc66,0xe0f198ad57af2007]:=by decide +kernel
theorem a1:Q 8 [0xa20a20867c1,0x4710d865c31e0fa4,0xcac144966562b042,0x68eec997d6ab8213,0xd861c1049249049,0xd826921b04d2436,0x84f10bf920921b0,0x42ee485bc109921b,0x5164e38b20b24cb,0x8b2486f18186c2ce,0x4b2486c99490d921,0xb2436486c3710f24,0x36cd4c90d86ea648,0x6e5d5147df7d47d6,0xaba26bf5aae89ad9,0x46d0affa8fad5746,0x4fe855d1ddcad1f,0x6db5268a4fd9dda9,0x395da14ff527eb55,0xfd9dfad5795fb2b7,0x2bfad5765e7f2b0a,0x38208213f05186f8,0x4dc1241273608ec9,0x558212f2556084c1,0x4415592e32412556,0xf24aac1e490d828,0xb71a0dc612726060,0xa24f3eaec145aaf3,0x648ce0611f05168c,0xcc971b8f90792466,0xe3e5c70371845c9e,0x4955923325564aac,0x90d921b55d4c955f,0x20072556ab087921,0xb19d4d14420e0ff4,0x7d47d70fa2d3f576,0x883de068fa83f51f,0x5768acfd5da2b365,0x57ea0d06b34567ee,0xad06b3e41dfeacfd,0x5dfbabf57703f594,0xdc0e2ff03073fabb,0x24906f938835c947,0x12716493de32920c,0xfc606484f171e3e9,0x2abc49c60649b8c0,0xc93710d92abc606e,0x3063b8c9c797182f,0xdc6332556e305b92,0xabc7dc6078b3034d,0xe2cfabbc65f5778b,0x3034de2ce303c65c,0x607886f181e30395,0x37886d95de21b953,0x78c0e54da2882bd1,0xf51f7c68b4fd5da2,0xa781827d1f507ea,0x3eaed199fabb4666,0xcaad068fabb41825,0xd065b466608f55fa,0xbbf577eaefd5db30,0x381b7ffd5db29b81,0xb7fd24aaa80de925,0x44023a452455a925,0x9249000bc48ab539,0x3d2a1d80872981fd,0x208615b57f5f5e6f,0x362b158afc62b15e,0xbaa552a9545a6954,0x8a5404e14d24aaa9,0x5490892496492422,0x410c6e6cd72b9beb,0x75c3e6f8cd1584f5]:=by decide +kernel
theorem a2:Q 16 [0x1b6c81,0x10bc1307ff6d964a,0x60e780435f09a41c,0x8146605805d98a69,0x4b0c0867c185821,0x3f0449e0df05783c,0xbd90201041041251,0x28961934ae980412,0x5128ac8804d44a20,0x9249ed128938c601,0x3492448e8904e219,0x7c6170df083e20d7,0xc447f8f2f6d81c0a,0x38a609b8a7b02083,0x8109e54109e54961,0x838109e0e3821a7c,0x5304911b928e3182,0x69222f051042609a,0x84c3618f0dc2c26,0xe0ff113887c37cb4,0x9085d24522906714,0xd249248a54149249,0x1568c92452212452,0x20838a6536456cc2,0xf36e1f67c6c8afd1,0x586f585329b6fe2b,0xa6f3107c2982534,0x440f15c8c29e299b,0x240ffc04a70a7a62,0x9c29c9b69a00c10f,0x7e9a06ff020cd827,0xa84c30e138584bc1,0xee0cf05384f66131,0x587df30d6203dfa9,0xa5528105127b5ad0,0x8ed02a820aa4529,0x4a91485fc2bee38,0x5b8c3cee3093b8c1,0x8ee3e5c903be630e,0xbc29c0e7ce9871e6,0x9a06fe14e5b26a74,0xd2905a2d396e05da,0x1b7853c0b7693dd3,0xa605c31ea7538178,0x2ef02745c2d176b4,0x5e6c17e09745c3fd,0x17a80035e0069c01,0x34742a000003a1a2,0xd16802238160410d,0x16c063a11c0b0585,0xbc2ae33118cc23e3,0x32d8cf96ab15f2cb]:=by decide +kernel
theorem a3:Q 24 [0x2180e030,0xd043068219220,0x68798343b214f04,0x3183618c1b0c6498,0xe18c2268b1c912b8,0x1e5c1e4dcef2b5fe,0x525f2c56cea43218,0xafc86632998c866b,0xccd2184c8663219a,0xf30989bcc6257319,0x8cc668adc26692dc,0xe4bc1e8dcee4b25,0xf2c57aeb24157c86,0x386e2990f4924066,0x31c21e926d8c71dd,0x34c6386e80838c70,0xd51b81d4783d1e8d,0x46d7f0d8ad464b97,0x504304302a704304,0x33453e0878260860,0x8624843318006,0x104204904102b818,0xe00e636c398f07a3,0x73b98dafe13159ba,0x814b821874001e62,0x4801a1dc130ec318,0x7432e80ee1016009,0x20820c096d871992,0xc664b19e8c6703f4,0x58af9d40028f0430,0x3cc4c600430e800,0x522087b0ec318741,0xc872982082904b7,0xbb8cf06336bf8cf4,0x6336bff2c57ceb24,0x14398c4ff0a704ef,0x214e26f9a33a429c,0x764d4e9a520b35d5,0xf1dc0b09b6fe3b49,0xee9c0b09e94ca66c,0xb25b61d178345f2,0xd17a325b5fd170ff,0x45ea001339a25f04,0x300095c490021874,0x30803a6babc3b8,0x261d02484301c106,0x4b6c38cf0633d46,0x7a319b5fd162be75]:=by decide +kernel
theorem a4:Q 32 [0xdbc06ef821,0xcd00000343ae8d9c,0x1100134298b41a1d,0x82086304762d7411,0xd8803b61c6783198,0xbfc6703f19f2d572,0x7fe75490d7d11aba,0x552434f49089556a,0x492592b5169ab55b,0x6e09ab5256a54448,0x21865e327e447ceb,0xc8bdf92df24b458a,0xe4321834790c9416,0x33f90c94164b8638,0x5b4f8760a3a55677,0xd9466f249258632,0x66961ba586c9200f,0xc781d2c197e9673,0x2592e9a58ce96332,0xa6f28c90de954700,0x78cca9b243719243,0x719d2ca9bd2cbac3,0xc30c33b85b4fec2,0xacee13590e186185,0xb0f0b69d54559dc2,0x3271dc30cee19dab,0xab3b85263b8676a,0xb4fd6ab8edb0f0ce,0xfd6abc29395fa437,0x178ec63f2418bc86,0xc3e48d7c05e070c,0xe0c1f0ce1b218339,0x20ce0cc9986739d2,0xce6430670663317f,0xc19c3abde82abc33,0x575739198bde0ce0,0xcf4c339ce9673916,0x4aaf0cd17ac64669,0xb255739243739d28,0xcd3786633d618611,0x77c30c6be19daa8a,0xbab845ce8b861861,0xd5c3abf6157570ac,0xc863387570ead585,0x5d5c2b3218cd599f,0xabb45e8e1d5fabb8,0x566c8cc87c3458b7,0xc004321815f882af,0x90c601a01a1d0308,0x904ef00343b0c7,0x5ae0b167c3186b3,0xc10604b6c392f07a,0x3d192c964b6bff2c,0x57aea0860860866b,0xabc10e04e14e18c1,0xc00432182189200,0xc2002482083031,0xc01cc6e0731e0c16,0xe7731b5fc262b375]:=by decide +kernel
theorem a5:Q 40 [0x2,0x4924d8e05cc0b8ac,0x925334771b2d9353,0x1d8753a3b9d88e05,0xcc6d36919f168b2d,0xa2c7ce8b6bf823fc,0x633658ccb669acd3,0x5925f166bd7d9c59,0xa6b65ebe69ad4648,0xf69921cdc5b247f6,0x4d64d94c72a6cd99,0x91dcd648de46731c,0xa5b22fcbbd966596,0x52db2bb51b32915d,0x95dcadff51913c88,0xe43fe5d21b90bdd2,0x13907dd20bba8b20,0x7d8c672ef20396f9,0x59f23ffe79e79198,0xcc669be4b7c8fdf9,0x59f2b3e47de8b1f3,0x8cf57cf233198ccb,0x7caed17c8cd37c96,0xd165b45b7fd66931,0xefa4c7ae93998f3c,0x78e3bf1dbacd66b3,0x59eaf57c31d7acd6,0x7abd58e9d673359f,0xc73e39799800004,0x3821a80000406080,0x1bbe010e4c0b10d,0x420ae005365068f0,0x47062f071f0b608a,0xc0001a08734342a0,0xd043044342a00,0x1b7821cd0d034f06,0x83668684618c1098,0x21308ca33f944630,0xf177ca3870d8ac00,0x1a268530a800034,0x10c110001bbe0873,0x400d06c104318213,0xa90c109894972e0,0xe35f1af95aff292c,0x362b6754aa550dfd,0x2a95446ee954aa38,0x26954924aa4aa544,0x4924a1c924844950,0x863753466e688c60,0xe2e734b6692c262b]:=by decide +kernel
theorem a6:Q 48 [0x954aa4,0x52a914ac54c6d34a,0xa4955524a2a92492,0x124a048088d2879,0xaf5f34b6e909d16b,0xfa3e33754924ac29,0x4452492452a90092,0x727a55281228048a,0x441a0d899c5b25b2,0xf8f7fd6bffa5bf7,0xc6cea92283a492a2,0xe465277a49249229,0x51124922add1248a,0x444cb18d22cbd7d9,0xa3b905c7afeb5ffd,0xf1fa4ff97555527b,0xaa8aa893bd545d45,0x54553486eaa892dc,0x16ea289a698d1247,0x921dbfefb2078f3d,0xbfe4b04f8ad36fb4,0xaa55365d2a914aa4,0x52a9249251501a49,0x2402494090111a4e,0x73716696ec63c745,0xafe8f8cdd5137d2a,0xad492494752b52a9,0x156c05821af6d4ad,0x483a124a0480888f,0xf8be4b7c96f91ffa,0xe07e83707f3aa49,0x249c9e954a3a9249,0x22adb49ae900ad85,0x2815a8048ab43a0d,0x888ef8be4b7c8fdd,0x703f4196d06e0fe,0x7549133d1263a551,0x2fd2497b492dd255,0x5a92490a55b692bd,0x2b4da0b253a55256,0xa34d27b56a14d288,0xdf8be4b7c927f91f,0x7a0dafe8304b96f5]:=by decide +kernel
theorem a7:Q 56 [0x179c2a0,0x1318e80a8740029,0x100b410e1ec5b1d0,0x581298e836530405,0xb77af8cc46332d8c,0xcace336bf831fc7c,0xea096412efb0d634,0xc042a75348350b69,0xe834c76056924f7,0x4924d34927b54d28,0x9d4d38b5e58f7188,0xdc65d771957dc64b,0x7182fc0001cc0131,0x8e854001d02910d1,0x68143a04a407602c,0xb5d94c74230da47,0x65a72c38cc46332a,0xb8ccb6332582dc57,0xcb2e432185cf90c9,0x4165c786c2da780b,0x90e1d93ee9559dc3,0x652dfc9198639319,0xa586e961b2585b79,0x316bf169e1ba59cc,0x664b94719d2ca4e7,0x8cca9bd8e9633a58,0xce96338967e33a59,0x537a594b2f0c30a4,0xe16d3c30db0ab3b8,0x4d6438619dc2f5f8,0x6154b1ea961e1358,0xee185270ced569c2,0x931de2e19dab6ab3,0xb85263b8559dc293,0x2bfda437178ecaef,0x242b7c86373e02e4,0xd4e19c39e19c3643,0x673983391c730ce,0x73a59cc19c3ab833,0x19959e0ce43906e3,0x2afe19a2caaf3985,0x6739833c8b9ce951,0x6dff9c8ccb79c786,0x739c338ce19ce5c7,0x39ce198ccb7a519,0xa6e18612a7c33b86,0x156d57570951d170,0xc2b387570c283855,0xd5c2b3218ce159c3,0xab56670acc86eb71,0x994fd541abab8566,0x8b855d5c2b3e4668,0xb29babab492aaa4a,0xa283a84f74914915,0x6a49009244bf8139,0x3d2a91452fb4a4f0,0x160869011125f165,0xb7a790dc85e51f28,0xb96dafe0aff196f5]:=by decide +kernel
theorem a8:Q 64 [0x124377c930,0x3a605c1416939242,0x6698071d934d300e,0x3a0b373e260a0326,0x601927b34bded162,0x3458e9d17a381e6c,0x67a8cc5ee0036f80,0x1b5c0b0187b0000,0x50e920c004843b0,0x474405816130126d,0xa687bd8cdd4e331c,0xf8cf463308fc0e2f,0xfcb2c06fa701be9c,0x66cfbddec06fa70,0x1dec06fa721decd3,0x59b1ef60383b80c0,0x60301b203299afca,0x7c301acc06032180,0xca66b7299abc06b3,0x3539a7c86c9a5c06,0x5334780d6729a1e5,0x33f80d765333b99b,0xccce03e180dc5e03,0x32f80c0603219a8b,0x194f86034980f86,0x3e180f8603e1b2e,0xd701f0ca6f471988,0xc06032180ca63329,0xf0c06b321b28b019,0x4f860359ca3329f0,0xd95da2ccae43d5f2,0xe993cc8ee98ff266,0x3774c5ee989c7633,0xd4c3ecbe567c985f,0x9e79e557c8cd37ce,0xbcacf9307f2607e5,0x66335da2cbffcf23,0x3e4669be59633558,0xcf5e576aba9f2cb0,0x210200201005df0,0x8034074084d27b11,0xd41542208285cf82,0x3856f85f784b06f8,0xac000080c34c6fcf,0xa801104300910d0,0xa8343a0461c39854,0x220d35d5f0c64a21,0x556130d08c342329,0x71e594fb73ca9f29,0x13e56bf835fc6cea,0x954aa79a552a897b,0xd229506a552492a9,0x54844924b2492112,0x8637534b7e688ce,0x654734b6692c262b]:=by decide +kernel
theorem a9:Q 72 [0x248,0x51524a242a150a85,0x492010a8550a1400,0xc1cd0a851526a14a,0x801839a510003bd8,0xc470953e13a7c2e,0x77083b87f27a8a28,0xa2c2a9c7c5145145,0x445019cc514e8f0a,0xa0339c289bbc534d,0xbe6cfbd997c4673f,0x39b8bbdcee0ff70f,0x98df5490a90a2a51,0x2492150a90092150,0xa900a15128523016,0x8500077b0188e11e,0xfc31af84e5feb87c,0xc5faa4a142a49517,0x245249250a144492,0x50a144494285c840,0x38d6721dec87207,0x547aeae8fd70faa7,0x27313eb2438fc930,0x30501c9213300e60,0x1c764d34c038ee27,0x4c0b82930f780649,0xecd8f7b45ba9d163,0xbf45e8e079b19ea3,0x338ba14549a150a2,0x9c3d0a8542a450a9,0x215242a454140692,0x4900925025100033,0x8380e0ee0311c23b,0x785cee8b87cc3ecb,0xe8140073004d001,0x43a1d02828874000,0x110d018104101801,0x6bfbd8ccdfe3311,0x8cc75e3373baaf37,0xcea0037b8141cc01,0x31800a1d01d02910,0x740b4a21d01d80b,0x10d05ca60a41adef,0x633118ccaae3329f,0x8cdcee0ef70ff2cb]:=by decide +kernel
theorem a10:Q 80 [0x91700079816,0x300000143aea43c,0x91000050ec104059,0x30160590927b028a,0x48413dec6623198f,0xdc662ff198b7e079,0xbe75db241c268ffc,0xab0d1ef81c0e9411,0xdecae741a41c0e07,0x523b15279d0476ea,0x3bf2a084cd069a75,0x27ba411d82082084,0xc11da07dfeeab11a,0xac1ce55f1f7aaf46,0xabcda2f549248e74,0xaa79a486292455a9,0x5a9529228a455a90,0xa55a91a426ad4ad0,0xea14a01cf3fc88f9,0x46ff2cbe4b7cca5c,0x22f36f00008d7004,0xd1d0abad30000011,0xd16801d02cc1514,0x821a2d7519f0186,0x823b3f79e3c66231,0x9a31c665b19eaabc,0xdf3aa4917e922dd2,0x4915e9519249248a,0xb41cad49075d0ee0,0x5a40d56841d48804,0xfbe77fe447ca29f9,0x2df3a3e7555801e4,0x321889f44ba23e00,0xe1443c43fb5dd0ef,0x21886f90e433828e,0x42faa85786a13d08,0xf007107f2484cd2c,0x41be19ce600e20be,0x209e00f320a07f20,0x5ca67079ca03ce2f,0x269a58807cdcf9c9,0xffcfef89c7ef8ce3,0xf3ce490dc3ef927d,0x78abc3394f9f8f8e,0x7bf3dbc2fa786f70,0xc30c3ec2acee13d7,0x90e185f4f0c1de1b,0xdc2fa755268bfdcf,0x4f07786f70c2ac2a,0xcee13cfb85e13cba,0xbeaa78f852678787,0xd6abc277f3bbfa43,0x3b79d9cebf067017,0xeaf0071b9f24c0e,0x19c370ce3b00633e,0x1c198cdd4f067067,0x670664c0e0cf4a8,0xb7abce4662380383,0x3833803cc82abc33,0x459bfe720359c9a6,0x967386739c4e19c6,0x70ce72486e738664,0xaaf0cc67ae19ca9b]:=by decide +kernel
theorem a11:Q 88 [0x200048001201,0xf30854080140a0,0x223a8220a886f823,0x841f91af89772737,0x225bd41841026a41,0x291206284476082,0x801121a0365f219,0xf08f105f68c9cde4,0xb3800d0284af8026,0x28000044345a001,0x30ec2a28104345b0,0x18e8461a08ed0be8,0x5719c2c6695719cb,0xbc664b558af9d407,0x40094f00e6000404,0x502086a010012c1,0x59440bc427c11c2,0x3cd1839b4aaad34,0xaa5528e954527e95,0x48a5704d2a92552a,0x95492a02712492c9,0x248448218d659a84,0x7344661f49b9a5b3,0x79613b3f84978143,0xa01cc01340050e87,0x40a0a21d8c80c074,0x7411190e8104101,0x801083fbd8cccae3,0x37538cc7fe33d1aa,0xf37ceaad4aa49279,0xa4845ea29156ab52,0xb826ad5eab524b24,0x9211208641b9ebf9,0xd7911f2927e4b7c9,0x2d162b00247c0a0e,0x60098c0050e80052,0x200e8165a1d8680c,0x821a1d94c148417,0xc1dc66231994dc66,0x56719e8c24f9be75]:=by decide +kernel
theorem a12:Q 96 [0x13ae0d001cc0,0x131803a0d92b0ec0,0x58341a6812980082,0x94c1296f3b8fc66,0x231988c662319e0e,0x17ebe7500273c002,0x25e0d80c00074070,0x18000c87608202c9,0x824a49ee02c5acb5,0x5e12de771f8cc463,0x32d8cf063311c0fd,0x7ceb938ea34dfe09,0xe4dbe61a6bf0381d,0x283a91db2f3fce82,0x3b7534f826082f04,0xe995d20e04761b07,0x34d3a9c08ec1041,0x416f3b8fd570475,0x588c465b55e0d570,0xb45eb24b1c9303a6,0x5c36493030d864d,0x34d2c7713a605c67,0x13a524f6de771fa2,0xc468b2da2f0703f5,0x8cf51988c0340821,0xa80002000980024c,0xb415082ca225e08,0xe1f1e10de68c1cd8,0x130e003625bf494,0x2a050e8000221a00,0xa1d0f302c87267c7,0x69970a8a04104060,0x422fd13e88f3ab8,0x8d31e6672b790bc6,0x2fa309fe6cc9faa1,0x50a8515268542a15,0x22958282d242a492,0x82a1524920124a04,0xa2000667701a21c0,0x6238484f0b9dd170,0xfbba80130e050268,0x95f0a8141cc00011,0xd0f302839848b81,0x62391ee0359e6868,0x79c06235c22084c2,0x2dd0fe8776e788db,0x9e97f187e8c26f9b]:=by decide +kernel
theorem a13:Q 104 [0x92c33b92c,0x33b8a1f90c9416a1,0x790c05c870ec1474,0xaacee1b09ae02e41,0x3e02e4b017252657,0x25d28edeaf0d9537,0x24981ca0f86e9673,0x269a58ce96332a6f,0x13a58ce9633a5243,0x6486e33a59537a59,0x5370eae18afc3ab8,0x6770eae19dfb1278,0x6764375bc33b8618,0x615515540f09ac77,0xc30ab0ab3b85263,0xb8676afaacee1498,0xee15677eb55e57e9,0xdc5eacec1a684f7,0x800d89dfd00004c9,0xb780d0c87444bc1b,0x25c9ff1da7de02c1,0xa0410406080b79dc,0x7e231188c46237a7,0x88f070bf5eba8359,0x79f834320d81bc13,0x928341a683401340,0x13400410406080,0xcade795e2e0b11ca,0x5b97061bf59ba800,0xd21810980320e619,0xe81187006433250,0xcc9432190cb2f3f9,0x2e2a3928666304c4,0x16f176e788c1729f,0x588c178385fad9d,0x53de6b26ca1394d6,0x4e69cf34369afb19,0xacb29e795472b328,0x6e56650db79de2e2,0x31188ddee23c1c2f,0xd7aea00640340701,0x8000044bc1b01800,0xc8660824a4c1252,0x437250cc2416e3f1,0x188c165b05e0c162,0x395ca9d9d6277e49,0x63320213374924c0,0xe963ba49a69633a1,0x24e9633a6274b191,0xdbc5c472071dd1dc,0x778395c2c770b975]:=by decide +kernel
theorem a14:Q 112 [0x514514517d,0x440688a28a2c2acf,0x9558e28be8b0fb2b,0x21b557fb3b89f9e5,0xeb7f3b243cee1ce1,0x4f92ba8fdf724921,0x8c99a601c1649303,0xa6960b24ba692e96,0xb29af13059499a5,0x2511db8fcf0f7b1d,0xe2c76d8795bebe5d,0x6519b82092492092,0xa248249a08a1b35,0xe2abf24124155b92,0x1b0499415437bb27,0x1c41271f436aaf26,0x5c450d9ac9249249,0x94944947d95bc5ce,0xef7b2bfbd7e575cf,0x95b95c37a86c30e6,0x9acd35aa9d53e6aa,0x5d9547aa1d4fe69a,0xd953b9a6b954de13,0xddb2a6764d64d0d9,0xb2a6cd99b2a5f52b,0x9a1b527cacb523ea,0xcb32b32eacaed47e,0xfb94372eacaec37a,0xb353000020403200,0x6407400011820a80,0x4981623a82a1043,0x450fc3abc51bc2dc,0x2583a8341a001343,0x42a190730c834320,0xd04360d0009a1cc2,0xa01b343423018684,0x61a084e550bb73cc,0xbf2a8be52586f50a,0x2706800e6009a3a0,0x321d0e83410d8763,0xa0b0009a3a190208,0x2d80c16c0609f15f,0x19c2c66ea71996c6,0x64b55c2f9d40001c,0xc0134742a050e800,0x205ae8004c0410d,0x16c063a1186823b5,0x7a81c6623199bfc,0x665b1992d562be75]:=by decide +kernel
theorem a15:Q 120 [0xdb2c7,0xf1213c88381472b8,0xa6aec0820e072a08,0x4f2a136992b17070,0x3961e09b816136df,0x82493813494426d3,0x4104d04261b5838,0x6e167d733f967c8a,0xe1bd986e21e13d50,0xa8542a15228592a1,0x50a2a42a42a410a9,0x2494492510a9440a,0x855ff0c57e1bdc38,0xb85b0e8b57d4cfaa,0x150a92492412150a,0xbd42c950a851524a,0x24928854a255fa85,0xc7f0abde183bc2f5,0xf85eee15f6afa97f,0x5492490a85155de9,0x4921454a2490a85,0x4a21542a250a464a,0x852542e3f86f70e2,0xe16c3c2ae7f5abea,0x57d52a8549249209,0x2a29ad0a95155be9,0x50550deed0abd492,0x551052a9240a567a,0x55028155ba45c7e8,0xab5d17fb963f168b,0x61d1813a93f59249,0x99a601c16535c92,0x6060a03934d25d2c,0x16535e274174b052,0x43734a4a23b71f9e,0x9e0ee3bc58edb0f2,0xb6afcacb9508e854,0x2a152492412150a8,0x542a450a92492b05,0x1a4940ac74a2054,0x2e3f850af0dee1c5,0xc2d8745abea47d64,0x924266980705924c,0xe9a582c9a414078,0x9d34b0526696223b,0x78bb85ef63bc58ed,0xc0f2b72bcbaca5bf]:=by decide +kernel
theorem a16:Q 128 [0x4865dbe4a,0xecbaf5a36ba740a0,0x62870d303460b9fd,0x8109c169381d302f,0x53966fb6d961f816,0xf382b970503e5af2,0x37824b042ee00340,0xa0d000b03782a280,0x886854d69800,0x4c0410d089ad380c,0x34230d04272ae3e5,0x11a05ce0f296e525,0x86c566b2d20170e0,0x21405bf80a200040,0x8c21a105a7859,0x46f3c42fc407c22f,0xc25822b49251d54a,0xa552ddd2422455a9,0x1492592455aad4ae,0x9ab5248405a410c,0xa475b7f30be75e4e,0x2fccbbf925a2c560,0xd028130545000,0x110d0a8004d0d1,0x68104061a1186846,0x55b3ca236e79abe5,0x273ca4b0d8acdd40,0xa110b5f0683595ab,0x8641b25c88000008,0x8685400268685a78,0x4880c3422084c23,0x2b79cffe6a79491f,0x2c01c3710f5555a3,0xaa897bdb4e8aa6ac,0xfca68da8aa8aa135,0x6db6d55d59ba289e,0xd13426a3f597a6df,0x67f734fa6df69b25,0x859c560000d00d02,0xcc15140000218221,0xa150009a1a2d00d8,0x21a1135a70186821,0x39564f288cfce68f,0x94b72c01c362b375]:=by decide +kernel
theorem a17:Q 136 [0x341a180e0d0c8364,0xb82600000221a150,0x9a1a16ee01b304,0x4d69c061a1104261,0x195bce87f367ca44,0x794961b158019068,0x140a062200c87586,0x40a048dc0190cc94,0x332510b2da70c864,0x535c97154422cc60,0xc402de2ed77bd82c,0xb8e0b2bb82dc0e19,0x772bb3ab2eb64d64,0xd0d9b29acbad79e6,0x86d74f2adfd9657f,0xf2a8d96d39ae50dc,0xac86d950bbc5d0ef,0x7b5fbe2c67ee070c,0x7b95d51fa8000005,0x2922000017302c0,0x60003205820664a4,0xc940b25251028a48,0x5b8fd0df7b05e2c,0x164b058c7e56d5f6,0x759249099a182e92,0x4981d2c1706e49a6,0x960ba7b2acfc9274,0xb05d09f623114476,0xf17433dec76f5f1d,0xb81e562b1d851e5d,0x405f7842842a0807,0x5a0a200004086a16,0x800042d082168594,0x5f3c827c41fc23fc,0x25822b4805ef8428,0x403ad05100101008,0x6a16801042d0962e,0xa379e2f5e20be16d,0xe12c2fe2b4820179,0xe8202e610b100178,0xe10010010b605011,0xd42d0546f3c413c,0x23bc803c5df92db7]:=by decide +kernel
theorem a18:Q 144 [0x924925924bf692,0x108692422416cca6,0xfd8cec5f651fec93,0x1d913fa8c3af2498,0x4901c265d7e4dbe6,0x1fe62b977c97f84e,0xf839ea7ee41144ac,0x8ae70199b6265d3e,0x4d7e61be47bb0d89,0xf84df838e924ae69,0x2112492f72492112,0x865cfab7dd4d3ba,0x8ef7495eeb11c761,0xb7db30ff30d86f81,0xc0e9417714c76dbf,0xd81a41c0e0427ada,0x6da41c0da8ec5354,0x1a69c09b4da3b617,0x836820ba084c76db,0xf06db572ead755c1,0x1d560e72eb927d57,0xcb55dad17a8001a0,0x301c0130002c21a8,0x24cc2742d082d1,0xc2ca379e227e1efe,0x125e12c115864014,0xa000088000265d7,0xc942a19028b98164,0xb983eab05c2a2810,0x40b5f80c0882b1f0,0xa1f71fa25d11ec0f,0x3af973f163476c38,0x67dabeaa7d50a854,0x28a6b42a150a914a,0xc165492492092492,0x82a1524a03528814,0x33b7c2f178510f0,0xbd7e1703a2e57375]:=by decide +kernel
theorem a19:Q 152 [0x925734124924808,0xca0bef0c9f0a2709,0x2f04df0297c03f0e,0x8001cc0134742a05,0x7400e80e8205ae80,0x4c15140821a2d80,0xc74230d0476be757,0xf8ce163332b8ccb6,0x3325aaf37cea9248,0x24924aa484417be1,0x3ae192e123e0bce0,0x51e1f701b8000398,0x2631d0a80001488,0x68b41a2802521514,0x805aeca63a11868,0x1daf5d5ee33118cc,0xa6e332d8cdafe1e7,0xf1f3aa492643a492,0x305e784e7848b86,0x4781b7863b820274,0x924c874908924964,0x92422410672f1d5d,0xeeb1fdd487ba4d77,0x46ce3b00f800063b,0x80268e8540000044,0x3416f3f168003a2c,0xd0d018104345b016,0xc7416084c5abbf5,0x738cc463316f8ccb,0x633e5aaf37cea924,0x97ed240249249549,0x1190bb709c70c6f,0x90704cf0287c1df]:=by decide +kernel
theorem a20:Q 160 [0xd0a8a0406,0x1a03002208601221,0xa1506839811870e6,0x150883618c230d36,0x130d31b43c224b41,0xc23295de511b73ce,0x9f2913e52588fc56,0xcea924124a249011,0x9fe8301c27bc261c,0x33dc333c0aff01bd,0x2492192492052495,0x41b608201357fe6a,0x79dace747359de6b,0x39c46e0670000203,0xd95f9e004410c02,0x44342a0d0730230e,0x1cc2a11069ace786,0x325184c34c6cdf08,0x92cd708cabf79446,0xdcf39fca4b1138ad,0x55599eaa2aa2a98d,0xd5f23f44e68aa8aa,0x690d91eaa2c4fb19,0xd144d6639acbf44,0x88f8b517bbdd2fe7,0x371c392c43ee0f65,0xbea0000d0010c59a,0x1a0300000110d0a8,0x4d0d1681043423,0xc60c34c6084c232,0x8c7e511a5dce5f29,0x6e52586c56cea320,0xa2411513bf12df19,0x5f0a0f055e0885e3,0x29c00ca700d08813,0x14d5869a00000221,0xa150009a1cc2a041,0xd08820c3422084d,0x19428f2c2d2ce727,0x949ff292c362b975]:=by decide +kernel
theorem a21:R 168 5 (p [0x3a08c1f89f,0xf8d47899f8d3724a,0x5f05ae0021800167,0xf880002680005911,0x900e8202c2760b82,0xd3ee0b69f82d32e7,0xb29382c59e001043,0x4001610d0009334d,0xc20b2697a8c0f823,0x898f851f84b04560,0x28a19ee001632b,0xf474060500000886,0x8b4002662bc34060,0x410d16c06377c220,0x84da4ed1f169efce,0xbea37119f1ccce5f,0x728b8e3c9624f15b,0x45f5001a68068026,0xa9a00000221a150,0x985a6810434226,0xb4e030d088213013,0x94edf2b79c666779,0x4a1f2c01c379b375])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21))))))
end Cp9u3d2
namespace Cp9u3d1
def R:=k1 B p9u3d1 p9u3d2 173 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d1 i n:=d2 Cp9u3d2.safe ok
theorem a0:Q 0 [0xe5d31f317,0x74c3f2660ee97fba,0x5ee3b1997797396f,0xf2b3e4b5f9e79e55,0x7c8cd37c967f2b3e,0x4b1f92bfe566335d,0xa2cadf9e467c8cd3,0x7c9578cd56332a7e,0x576aba9f253e52e5,0x1e50e231d716f11f,0xd1837e6d669327f2,0x7749937a4c99da64,0xbe4aeb359acd66bb,0x59f0c93d66b3d5ac,0xf8648fab5d91facd,0x3646e45f7b227118,0xe78b388bb4b833b1,0xf90fea69a42e6b24,0x1e6b67b26ca7b953,0x66903b3cb2bb35b5,0xd936066ca9b3666c,0xa6f91ffe4d198fb8,0xcc7bcd99b2bb6537,0x2b0fb2bb96072a6d,0x95dca9b65763ce3b,0xef7e231d71cf7bf2,0x582f8ae66d31c71b,0xf1b7698d7b4d87c6,0x9c67d7632ebb99ae,0xe669b6d718f99aec,0x61c5fdb5d76bb4da,0x6d87d762ef8b2d96,0xc5bc59cb6b3e0afe,0x32dea69a2be6b22a,0xe6b229e6b67ca139,0x53668a3b3cb26b29,0xb35b5c366ca9b366,0x6cf3c89f9adae334,0x5ca9be44dd94db29,0xb9599536caee561f,0xdd4c3753657625e,0x24ef7e2311f1177b,0xf2db878adb5db3c4,0x3c41c3fc3ddb3c3b,0xd77d87c39d361be9,0xb6d7a9b6bb0fb6ba,0x6c35ea619ec3e18e,0xc3e9b61f4dd4d364,0xb5a725e0f46d2e4b,0x59fe58af5d426130,0xbf0985b85784c361,0x30d85384d77c3753,0x984fa8d161b5586,0xc261ba984e661ba9,0x84e67030975584c3,0x75345847aac21c26,0xece1b81c0d76a35d,0x86d37035d86d761b,0xa986d361ba983f83,0xbb87c2c1bc19c17c,0x15dc3f9733698278,0x2381f81bb4c0bda7,0x530275d80faee66b,0xb99d4e66bb01700f,0x99803bb3aed769b5,0xda6ea62b57fd7d79,0xb63f15f8c562bd75]:=by decide +kernel
theorem a1:Q 8 [0x24ff4aab5249e,0x6921122ad56a5704,0xd5abdb52b52b7249,0x21120864573f7e53,0xdf938fe4b5f9197e,0x437d1603e924ef4a,0xa49e69218a555a92,0x495295a9507b56a5,0x5548529042944f3e,0xfe4cff94e7e4b1f9,0x1ffe435c25c05d24,0x926fa49337a54649,0x24922adb535c1492,0xb4519248ab420e82,0xd047688e7cfc99b,0xf257fc8c7f227fca,0x67aac03e4898e634,0xbf853896f3a695f3,0x4d1985396c9a9d34,0xa4168b4e5b8176a5,0x3c29d27ba74c0b09,0xea69981790fcf7d1,0x665e8b49f4595b8f,0xb8c3a2c33d1611e6,0x9acd35a4ba479a90,0xeca3fa3ba379a6b6,0x519cd35ca8be13dd,0xb28aec9ac9a1b365,0x4d9b336513d11cd0,0xda1fca86e85e84ec,0xb32b32a0fb2bb417,0x40f94372a03b2bb0,0xd9ffb35337f60729,0x722f1e717712f258,0x3f8ad267ee9335a4,0xcd6aee6b64f35a4c,0xfbcf9cd6aee7be7a,0xe79e9349ced2678e,0x933bf9dabb9dba4c,0xebd5dcddd97ca3ef,0x63bf8b1275a70775,0x7f3a7d4d4d9aebe7,0x3e6b272e6b26ca13,0x95366b4d96f7e4e3,0xd96f73536cb7b9a9,0xb0dc7b9a9b679e4d,0x19a2c6670e6ccd96,0x656654db2bb94372,0xa6d95dca9b0dd4cd,0xfcddca1c89defcb6,0xf7e4b70fd4dbcd9c,0xd7cd5dd7cd3dd7cd,0x1f5bddddd7dbdccf,0xccdd371ee65e64e9,0xb6f76f77776f7777,0x6f77778f77776f77,0x778f760765f1188c,0x465b11e0e17ebd75]:=by decide +kernel
theorem a2:R 16 6 (p [0x9,0x25554a6e9254287c,0x48a48ab524b24921,0x12dd22ad4cde9506,0xc56705aafa410c92,0xe91e73e6de63e62e,0xaaea9e42e38e2be2,0x1e17e09e954aa551,0x69a5522950138534,0x92aaa55242249259,0x2490890431aa8e6a,0x439a6cee9879a37e,0x688384c11d2492b0,0xa40149229548a552,0x252453cd22ad4874,0xd229106a45229145,0xa60d24c609651dd9,0x35fc993fb241eca9,0xfb21fe16e07eaaaa,0x6eaa2a9a5345e68a,0xa8aa1355179a6faa,0x134af45152f34c66,0x84d1fd1bce5cd5cc,0x1c9dd49d47c55c3d,0xc2bc0dd2492292a2,0x8c92492452a0a492,0x4cde9519248a4420,0x6820d0426ca33b26,0x9e5fe4dec8dbb229,0xeca8b86c0bc00a1e,0x1a110314d500000,0x110d0a8004d0d168,0x10434220830d08ca,0x8bf29a397b933ca3,0x5f287786c29e5507])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R:=k1 B p9u3d0 p9u3d1 22 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p9u3d0 i n:=d2 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x99,0xb4c2bc29c27c25da,0x611ed30871275d83,0xfaee66bb99d4e66b,0xb07706f99d4c19d7,0x6bb4daed375305f0,0x5704f04703f03702,0xf02701f01700f007])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬b9 full b4 (b7.p6 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R:=k1 B p10u2d8 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d8 i n:=d2 gh ok
theorem a0:R 0 2 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=k1 B p10u2d7 p10u2d8 2 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d7 i n:=d2 Cp10u2d8.safe ok
theorem a0:Q 0 [0x7007]:=by decide +kernel
theorem a1:R 8 7 0xf00f25f007=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R:=k1 B p10u2d6 p10u2d7 15 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d6 i n:=d2 Cp10u2d7.safe ok
theorem a0:Q 0 [0x2494007007007]:=by decide +kernel
theorem a1:Q 8 [0x1700f00f00f]:=by decide +kernel
theorem a2:Q 16 [0x1,0x201f01f00f01700f]:=by decide +kernel
theorem a3:Q 24 [0x280,0x5e06e80bca5c09c0]:=by decide +kernel
theorem a4:Q 32 [0x2f0478d813,0x86794b91f94ba03f]:=by decide +kernel
theorem a5:Q 40 [0x2,0x5704fad82bd6c33,0xcb1e371b0cf29704,0xf23f2f703f037047]:=by decide +kernel
theorem a6:Q 48 [0x1240ce58e0bf5b]:=by decide +kernel
theorem a7:Q 56 [0x2,0x3783b963a06f494]:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp10u2d6
namespace Cp10u2d5
def R:=k1 B p10u2d5 p10u2d6 64 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d5 i n:=d2 Cp10u2d6.safe ok
theorem a0:Q 0 [0x410010000400082]:=by decide +kernel
theorem a1:Q 8 [0x6db627490292092,0x2d80800083f0123c]:=by decide +kernel
theorem a2:Q 16 [0x34924d2492,0x45b6c48004004004]:=by decide +kernel
theorem a3:Q 24 [0x8,0x410000700400412,0x4d3406406492480c]:=by decide +kernel
theorem a4:Q 32 [0x9248083240,0x6484810000000002,0x38024020020104]:=by decide +kernel
theorem a5:Q 40 [0x9248,0xb002001f581c02fb,0x3c0401e24924]:=by decide +kernel
theorem a6:Q 48 [0x124804f12494db6d,0x89db6c4ed89db000,0x8430200d2480022]:=by decide +kernel
theorem a7:Q 56 [0x2492,0x5124a249203f5124,0x901fa89249202758,0x9d01be53013c02f]:=by decide +kernel
theorem a8:Q 64 [0xc920316409fb604,0x7492c924b2492592]:=by decide +kernel
theorem a9:Q 72 [0x24903bac,0x81bd24924902b82b,0xa0674815f02fe057]:=by decide +kernel
theorem a10:Q 80 [0x24964b24,0x928902be04105704,0x1041052492481481]:=by decide +kernel
theorem a11:Q 88 [0x124920924,0x96492580fd259249,0x2482c90290292494]:=by decide +kernel
theorem a12:Q 96 [0x492492c924827d03,0xfa4924825c25c15c,0x23c1fc15c21c1fc1]:=by decide +kernel
theorem a13:Q 104 [0x102,0x829c028249289029,0x2cab6924128829d2]:=by decide +kernel
theorem a14:Q 112 [0x20429d0214e8140,0x820820a0524924a2]:=by decide +kernel
theorem a15:Q 120 [0x1280105053859,0x5802b69200a0094]:=by decide +kernel
theorem a16:Q 128 [0x410,0x4149249020e49250,0xa494920214492482]:=by decide +kernel
theorem a17:Q 136 [0xda3,0x7ab714911fc28924,0x9020ead820820a06,0x3648e64fb0280094]:=by decide +kernel
theorem a18:Q 144 [0x92021492480c0,0x4280824e04104100,0x25200949b123c8b6]:=by decide +kernel
theorem a19:Q 152 [0x248085223f82082,0x99e08299e083b020,0xd6eb608208208381]:=by decide +kernel
theorem a20:Q 160 [0x60af0025200a400,0x57a012801920214]:=by decide +kernel
theorem a21:Q 168 [0xc7089,0xe085f8289e082082,0x4a00005ba0005b,0xe124261214000092]:=by decide +kernel
theorem a22:Q 176 [0x128904a44,0x9249249249249249,0x20408128a4920214]:=by decide +kernel
theorem a23:Q 184 [0xd92,0x482424930922d924,0x8149602480880c82,0x480c041912890492]:=by decide +kernel
theorem a24:Q 192 [0x926f9,0x8482412114cb2ca6]:=by decide +kernel
theorem a25:Q 200 [0x1b68,0x4edb4f9e9a280832,0x324537ce4c24df3]:=by decide +kernel
theorem a26:Q 208 [0x2415bf986be819e,0x944128928825225b,0x684edb4f9e00041f]:=by decide +kernel
theorem a27:Q 216 [0xc84d10483e,0x925107d25b2c2611,0x40be6145f3124d80]:=by decide +kernel
theorem a28:Q 224 [0x93c748f2492,0x49260a586fa51211,0x883e806fe532ca6]:=by decide +kernel
theorem a29:Q 232 [0x32ca290f1fe7,0x243c7f9c82247892,0x1e3fcc12493c748f]:=by decide +kernel
theorem a30:Q 240 [0x2c924920,0xbe6124120920820e,0x70e78a025798b7c4]:=by decide +kernel
theorem a31:Q 248 [0x3dc3bd,0x2481586492487cc6]:=by decide +kernel
theorem a32:Q 256 [0x3610f2524824,0x124904b018049241,0x2420e26583ff40ff]:=by decide +kernel
theorem a33:Q 264 [0x11df,0xaa66f5bf9a47c8c4,0x5c0247091e0eff03,0xf3f9e918048e91e0,0x4a4904916410878]:=by decide +kernel
theorem a34:Q 272 [0x11b4920916fa,0x5bf1bc2378248cd,0xe36900924cf5f309,0x9e66ff30ab6091d0]:=by decide +kernel
theorem a35:Q 280 [0x164904a3690ada1f,0x34029944925d7480]:=by decide +kernel
theorem a36:Q 288 [0x249049,0x16cb49244085323b,0xf98107e7f35b6d23]:=by decide +kernel
theorem a37:Q 296 [0x3244085,0x128524924904a249,0x24964961270df11f]:=by decide +kernel
theorem a38:Q 304 [0x5824920124,0x124924924924b259,0x24924a20925d7480]:=by decide +kernel
theorem a39:Q 312 [0x2482410,0x814882bc4600e,0x25eedeede04004bc,0x4a2410030466e04]:=by decide +kernel
theorem a40:Q 320 [0x4,0x9212f09040cdc4df,0x2482092080020522]:=by decide +kernel
theorem a41:Q 328 [0x6800522482090412]:=by decide +kernel
theorem a42:Q 336 [0x903dc4fc0,0x147db6c2413f0efd,0x244a4244490c9249,0x480492080492414]:=by decide +kernel
theorem a43:Q 344 [0x15b,0xc09dbe48f48fa5ec,0xa00508784024841c,0x53d25b2c0241feb0]:=by decide +kernel
theorem a44:Q 352 [0xc66e99e66e0804b,0x7c95d1df99b8b7a3,0xbf477e0aa2fe4af5,0xbada278b3d6ccdeb,0x608276e0824ae66e,0x2be77e64f5b177f9,0xa47c8c55c5bd13c5,0x9c95e4723918af8a,0xbc8e466ee22f4b91,0xc8d224704edd2041]:=by decide +kernel
theorem a45:Q 360 [0x492082000200,0x3048efd64944a36,0x8efc61c61c95e472,0x3137919bbd2e4723]:=by decide +kernel
theorem a46:Q 368 [0x3bfc0fcf,0xe7b691a8924a2508,0x4904904300924904,0x865c24920920903b,0xf0124bae90490c78]:=by decide +kernel
theorem a47:Q 376 [0xa23bf1a7090,0x4801bf1b7c0ec08d,0x78d3e00080019f00,0x419f8824cf80a801]:=by decide +kernel
theorem a48:Q 384 [0x6388c07c79c,0x6ff5c3be17e231cf,0x171d71af477e39e,0x8efc71e05b88c03c,0x67e4fe4fd0c36e82]:=by decide +kernel
theorem a49:Q 392 [0x3,0x20922461df914930,0xc07fe25105048263,0xbf1c700167800010,0xfb8f78080890092]:=by decide +kernel
theorem a50:Q 400 [0x2,0x127482412424e800,0x47c0c16db604e5a,0x49b00124b4826009]:=by decide +kernel
theorem a51:R 408 2 0x24e82423ea0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d5 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44)))) (A (A (s a45) (A (s a46) (s a47))) (A (A (s a48) (s a49)) (A (s a50) (s a51)))))))
end Cp10u2d5
namespace Cp10u2d4
def R:=k1 B p10u2d4 p10u2d5 410 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d4 i n:=d2 Cp10u2d5.safe ok
theorem a0:Q 0 [0x821104,0x8208040041201,0x890300006482012,0xd00012010a025a00,0x1201000208040088,0x29141621108902a4]:=by decide +kernel
theorem a1:Q 8 [0x1201c8eb,0x450100009042240c,0x92494492490090a,0x9009440008201072,0x384239e100920124,0x9249009473d0490a,0x924a249248049201,0x2880010404410002]:=by decide +kernel
theorem a2:Q 16 [0x804003a0,0x14924a249248048,0x54804a202082c120,0x800f020200000f00,0x4d00000a009a0400,0x38026800001100,0x104101805040004d,0x22001d7f341,0x180110612082080,0x640173000200800]:=by decide +kernel
theorem a3:Q 24 [0x4904003c,0x1008080286000e04,0xd000002200002f34,0x1018050400101404,0x108903000286009a,0x44004104060,0x44914140804007a,0x10201000e80052,0x42a1524a24924804,0x854804a201249289,0x2492012152012880]:=by decide +kernel
theorem a4:Q 32 [0x102410890,0x3220504924854924,0x803ee4740a001f89,0xe470db4a200108,0xa00400085019010,0xab40041028a0a008,0x400b87238405400,0x10ab400000bcd02]:=by decide +kernel
theorem a5:Q 40 [0x143004d00000,0x2200208203002005,0xe4cc462ce33118c8,0x1080271241000027,0x4260000c446401,0x88c7183102412411,0x242a4a2492152012,0x1520128810c24925,0x1249240242a40251,0x114422022880a02]:=by decide +kernel
theorem a6:Q 48 [0x345d04480,0x648042809680000,0x12020280cc880812,0x28918884123820c,0x59c663884100100c,0xa40c000000a180cc,0x820080143017c004]:=by decide +kernel
theorem a7:Q 56 [0x249,0x251249250242a4a8,0x1434a2012a1a4854,0x9249248081208448,0x191242a492892492,0x124804a20124928,0x9249201215201288,0x48009680001bc80,0x6e2130000622,0xc8c71831188012]:=by decide +kernel
theorem a8:Q 64 [0x490a924a,0x2492480492012880,0x4924a21524920121,0x5201288003241009,0x6800010402090300,0x900804818000001,0x73918822492490a9,0x2523490124119104]:=by decide +kernel
theorem a9:Q 72 [0x924941,0x5249240242a50251,0x122000004400292,0x4921524a46920124,0x854854a249248500,0x3090a900a1510000,0x1f8026800001100,0x1888c880c0084924,0x924e470124924924,0x24db42a42a49282,0xa492480492812880]:=by decide +kernel
theorem a10:Q 80 [0x5100,0x1c8edb0d17880052,0x4854e4749249011c,0x345d06da023a8008,0x840181006e0391c0,0x480085012d009028,0x80723ad102000120,0x8448181242a49282,0xa492480492812880]:=by decide +kernel
theorem a11:Q 88 [0x249251,0x249240242a4050d2,0x880080a80080007a,0x40c00000000003c0,0xbe2002007e000000,0x371008f0060001c8,0xe2000170057027c2,0x9872387238522828,0x2001440029242a4,0x8558a4924890d174,0x629215242a51249,0x240242a402510218]:=by decide +kernel
theorem a12:Q 96 [0x28a0a808,0x201001e845050014,0x9242a49215249202,0xb811249c8e92027a,0x8a0a804042981002,0xe0391d2492892492,0x812152540a1a5100,0x92494492490090a9,0x1434a2002086082,0x124924920127238]:=by decide +kernel
theorem a13:Q 104 [0x92494492490094,0x4900ebf010a924a1,0x8854921528924850,0x309000249259249,0x24224aa422488272,0x42a4928924920121,0x520128804924a249,0x24804854a2480012,0x492c924954844921,0x1284039249248549,0x291a48049242a492,0x152480be92485404]:=by decide +kernel
theorem a14:Q 112 [0x4890,0x804a69525061800,0x76c012081008501,0x29a508000004403b,0x60098a7001040083,0x206eda990c85d8,0x50d612380ed80143,0x4d000032088008,0x2080c00800017048,0x48969b6c05c8180e]:=by decide +kernel
theorem a15:Q 120 [0x412012012,0xc020b29208430041,0x601220000049a541,0x2002142c90914412,0xce10912052000,0x19c0134000008800,0x8209283002009120,0x10094ca3490c6ad8,0x1810c850129a50b2]:=by decide +kernel
theorem a16:Q 128 [0x9041c1f23,0x4800855b24245104,0x804004814a240201,0x960654a2000080,0x80008626010421c,0x8209009009601059,0x1224020129a5492]:=by decide +kernel
theorem a17:Q 136 [0x48,0x900804a695252480,0x77906044a184a492,0x1de03b4d2407692,0xe98cd3407d9b6d30,0x1bf4db2c810415b6,0x934db2c810769549,0x34b248081be69049,0x16c048820129a508,0x20820050d2c00006]:=by decide +kernel
theorem a18:Q 144 [0x10,0x122010a024020001,0x22010a0258200002,0x804a4048848801fb,0x1200051201fb4001,0x441048040a000188,0x414482410090012,0x12980de020b229a]:=by decide +kernel
theorem a19:Q 152 [0x122400428,0x903881fd208026a,0x6d938a18e2851886,0x50201c7104100091,0x85012074a10001,0xa264809104924924,0x920924001db00410,0x2010a02582000001,0x100ed80268008208,0xc0080050c013400,0x880082080c008]:=by decide +kernel
theorem a20:Q 160 [0x47802680000110d,0x41049418010024,0x3633104048021db6,0x858ac40408741b6,0x800a043cc56388c,0x50201c703810419b,0x207f04620e041c1,0x804280903a50a0]:=by decide +kernel
theorem a21:Q 168 [0x13400000970440,0x3afe6820300220c,0x24820820019005cc,0x80200000012e0,0x366800044004104,0x9418010048105120,0x8091040258201201,0x9080085534a94412,0x40023c2012c90512]:=by decide +kernel
theorem a22:Q 176 [0x9a9b64e2,0x86388650201c7104,0x14924a2485492012,0x1528404a200003b6,0x93400002860093,0x4b000000682201db,0x4c538008200418,0x1046ede9b0d850f,0x606471b7b60050c0,0x1318e00190190440,0x4d0020c00820040,0x20013e0210408108,0x9f001b3400064,0x220020824a0c008]:=by decide +kernel
theorem a23:Q 184 [0x143004c63800,0x11001040083002,0x143004d0000320,0x880082080c00804a,0xdb180840026b6c90,0x462310c8201c4104,0x1009a9b64e28638e,0x285188650201c710,0x41000ed802410200,0x21404a6942000340,0x4403b60098a7001,0x34008300206eda99,0x6de1435848e03b6]:=by decide +kernel
theorem a24:Q 192 [0x8,0x20c1410412429c04,0x16f34d24db4d0196,0x6966981041da4853,0x8082be69a5926da6,0x80cb34b314fdc082,0xa307692290020e27,0x480b79815f249249,0x2400a7c01a00fd80,0x1012800c0014300,0x49a04021404a6942]:=by decide +kernel
theorem a25:Q 200 [0x61876f61,0xdbd81da678fc6d7e,0xd8000004403b63b6,0x4c0cf8006cfccf1,0x7801060040ddb590,0xc286b09182024103,0x1db60878fb67d029,0xe46848c3afd48d0b,0x230402fe47230646,0x8323c5e49143148,0x3492304035002201,0xa02582000820094]:=by decide +kernel
theorem a26:Q 208 [0x2410,0x200253037c212492,0x120cf9a692490106,0xfcd34c1b5f876f60,0x6678fc6d7ed8003b,0x60022002606bc003,0x67e66cfc00830020,0x20800124936d34,0x4a7314e684835e6,0x9a6041076009aa46,0x4e28621958a14023,0x1c71071041000904,0x80428094c0b7084]:=by decide +kernel
theorem a27:Q 216 [0x2492,0x4944000820101104,0x24880024c5341,0x122400402534a92,0x404880000024d2a0,0x90246d0140106023,0x10503b69b64083b6]:=by decide +kernel
theorem a28:Q 224 [0x3bc017300020,0x800800080428010,0xab04040900900801,0x105b1c02c82c0e7c,0x8a1a0b038003008,0x2012c0ca10204102,0x514140804007a001]:=by decide +kernel
theorem a29:Q 232 [0x49021f36d3,0x49019a69a69a6941,0x66c000107122019,0x40042a9a50848004,0x1d00804804000088,0x400002450140000,0x1fe2410000332696,0x8000000208000cc,0xd0400ff004d00000,0x220001ef34100ee0,0xc008906120801820]:=by decide +kernel
theorem a30:Q 240 [0x24021220,0x4249249289200091,0x3326950880,0x10010004c028164,0x12001ee11f880081,0xce90480085582004,0x8020022e108b0210,0xf4800117004d0000,0x220020824a0c008]:=by decide +kernel
theorem a31:Q 248 [0x81810,0x2440258202400810,0xd4208020800050c0,0x109810085012c100,0x50c010980003110,0x1040ccc60c444b1]:=by decide +kernel
theorem a32:Q 256 [0xa,0x18910402534a1000,0x8624480402534a90,0x4010d04214024025,0x8041652482480c90,0x224024414480912,0x10094d2a4924928,0x9249281215201288,0x4a8692152492490]:=by decide +kernel
theorem a33:Q 264 [0x44,0x24a24100024e048,0x64400049c00,0x670000001001db1,0x22010094d284376d,0x64326d84b6123070,0xc89220009924009,0x22000026950c1002,0x10a10096010000]:=by decide +kernel
theorem a34:Q 272 [0x26a6de286285012,0xc080710410244000,0x1c5468040000800,0xc8004880402,0x534a104800804b00,0x400480093810d4,0x804b00a059012201,0x9880085534a94082,0xcf12012c90116]:=by decide +kernel
theorem a35:Q 280 [0x4d020804a609f,0x8400000a181304de,0x860022320075f,0xcd04060040430000,0x4be0030119424,0x1020100067084881,0x809100804a69420,0x190010e4400021a0,0x7151a4140b158a]:=by decide +kernel
theorem a36:Q 288 [0x410d4804004a,0x651a410590122402,0x129828e925228e4,0x9010a3cd24904930,0x1224020129816e90,0x4a0c043420209262,0x1379a4909074d243,0x1c90909fcd349099,0x66966989d34c4924,0xec000025e2480003,0x661a03024820830]:=by decide +kernel
theorem a37:Q 296 [0x912010,0x94d2a4901224020,0x129a549240211201,0x94c0b748248040,0x24024025302bc041,0x64534106d8424690,0x29dc1fa498410580,0x12498492400ed04]:=by decide +kernel
theorem a38:Q 304 [0x49249249428,0x2492da6d36d303b0,0x48900804a69520,0xa492032cd2404a73,0x4126930920070808,0x60004c53482524c,0x89db0a6000800ed,0xa802010a02580106]:=by decide +kernel
theorem a39:Q 312 [0x49249289200248,0xbb840042ac9052,0x240208f831d06580,0x4100091200208508,0x10b7859d24054124,0x57c053e2085082,0xae920e0f49249409,0x242a50251250885d,0x7e0573c00a7a05fa,0xb2c10025234e0f]:=by decide +kernel
theorem a40:Q 320 [0x186edad8188699,0xbb00c3a082de0cd,0xb68539019f3429e9,0x26da680837e60bfc,0xd302167041d80820,0x1120940040044002,0x92494492494090a9,0x94402492512492,0x40242a5124000924,0x964924908a149089,0x4201c82402122042]:=by decide +kernel
theorem a41:Q 328 [0x912002085,0x81c432e90080a1a,0x104025800000006,0x3d4084210090012f,0x210d20a05100824,0x240259201059492,0x4824824920076808,0x20c800021a050c00,0x18f92202629a4120,0x2868040240040002,0x498492400ed04041]:=by decide +kernel
theorem a42:Q 336 [0x6db4d2e,0xd81d8001870003a0,0x641d001888203,0x2c00fa01060326d8,0x10d3c98e04107020,0x832429c041bf34d2,0x4d833fa69a59a604,0x10769214e0217f9a,0x6926da4ba632cdec,0xc0820ec001224020,0x129a5492082c0198,0x83213203b6c0c060,0x381041c082197041]:=by decide +kernel
theorem a43:Q 344 [0x134c,0x249269a5d0480091,0x20020129a54a2400,0x3100000049a54224,0x864019a032490498,0x13b412498480c801,0x741019261249100,0x76824241076d0194,0x1041c083818a3041]:=by decide +kernel
theorem a44:Q 352 [0x48,0x900804a695240012,0x24020129a5490122,0x4032210c241092a4,0xa49829149285b208,0x912010094d2a480,0x9120024108a34949,0x305229255b20a002,0x44000000cc9a5422]:=by decide +kernel
theorem a45:Q 360 [0x40a4b6d912,0xb6cb06bf2492492a,0x122924906bc1c134,0x92481066db13b627,0x6c92492412492512,0x49442a5102924914,0x90a924800031f220,0x900c810868212549,0x4930524a14889c82]:=by decide +kernel
theorem a46:Q 368 [0x9210ba49240a,0x492420f041492492,0x292103a496492483,0xfe9249041f741ef4,0x83ce9077d25a06dd,0x2d92da60eba58188,0x35e1cf0df8381983,0x6f81db0208381c53,0x704c38e1bf07038,0x36e0924e04104260,0xa052481062489252]:=by decide +kernel
theorem a47:Q 376 [0x4b2c4a5814819846,0xe304b6117a581581,0x44089da4e0e07607,0x6db0208381c0e10f,0xb49c1c0e04278124,0x9c082084c104260a,0x492483fe0a492492,0xc907fd2492495495,0x95492d0a696c924,0x924aa49241f70704,0xd249204149248a49,0x2483be1cf4924922,0x875d249249241bf]:=by decide +kernel
theorem a48:Q 384 [0x492,0x49149248149212fa,0x492492426f49091d,0x2084ce9240897c48,0xe0820922570449e2,0x4740924e24124949,0x249288a4924a0492,0x4a005140a11f8222,0x7c093045e9a4e92d,0xb64847ea611becb6]:=by decide +kernel
theorem a49:Q 392 [0x2850e81,0x4b024c13fa492041,0x51349c50e4928948,0x913fa49244b49d20,0x4113ba25a4e4a490,0x2493890492524924,0x92137a4914924267]:=by decide +kernel
theorem a50:Q 400 [0x1b6db13b0,0x91f06df64924902a,0xa49349d249248255,0x249249204909a40a,0x52c4e44a2510492,0x8944a28945129244,0x8a89448a48a3c988,0x9452251889449892,0x147a252481c0c492]:=by decide +kernel
theorem a51:Q 408 [0x24924924852,0xeb2492492a122924,0x90a5c1caa4902914,0x81076db124e11bec,0xb6d912b6cb06bf64,0x820a12fa4921524,0x9205249a4e81127a]:=by decide +kernel
theorem a52:Q 416 [0xb5d124a4,0x859fb215fe44adb2,0xc2c7d96d90aff225,0x6d960f3edb6d854e,0xb6cb0adf6c90abc1,0x2492491539289249,0x2453e492b2052492]:=by decide +kernel
theorem a53:Q 424 [0x4,0x9248105022e06205,0x540885e204506249,0x289240e58140883c,0x1056050408b81881,0x5520440f10228312,0x4924924b241ff590,0x296d912b6cb07df6]:=by decide +kernel
theorem a54:Q 432 [0x484c24900004600,0x2492494492494492,0x510aa15102814924,0x902811703102aa05,0x1881162481448285,0x5e48a7c128944924,0x129004149240c492]:=by decide +kernel
theorem a55:Q 440 [0x92492,0x511485ce924a0492,0x4a0251492485ce92,0x75a4924912524924,0x9248549275a44a58,0x35e9248a49240a29,0x242df48128148916,0xfe49249287249285,0x2c924b28415b2492,0x42a4124925124944,0x2a51029249248249,0x2481c9249020828a]:=by decide +kernel
theorem a56:Q 448 [0x9248a4904924903,0x9549205148a55020,0x828a49242f748117,0x7a4964960f3a4924,0x2a41215249409215,0x2500220749249149,0xbbd24b24b06bd24,0x924824524920704d,0x2492041051492492,0x152493ad225211f8,0x77d2492496d82789,0x576049c093b6c237]:=by decide +kernel
theorem a57:Q 456 [0x9248a492512482,0x49249240a4b24854,0x944924924924a242,0xa4928124942a0044,0x2e9249249242a40a,0x29240883d2080090,0x80140a48a4854a0a,0x9249241ff49242f7,0x4814524b2492c1ef]:=by decide +kernel
theorem a58:Q 464 [0x12,0x2890d14492492152,0x492491290a1c4de9,0x249248a25224944a,0x44a49242a4922924,0x9649215249205549,0x249249249445217f,0xa492812492809452,0x490bfd2492491892]:=by decide +kernel
theorem a59:Q 472 [0x289249,0x245242a40a292492,0x4b0a5d249200a480,0x642a4924a24924,0xa249288550a88149,0x2492251491492592,0x490a921522514922,0x924851f2282c4245,0x1151131249249049,0x2494492510a9440a]:=by decide +kernel
theorem a60:Q 480 [0x10c,0x9d22461e2a725249,0x24863e92431742a7,0x491878c1c944924,0x82492892492453e8,0x151249249240a492,0x8a0a848a0aa20628,0xa0b109141728818a,0x5058848a0aa2062]:=by decide +kernel
theorem a61:Q 488 [0x12491490a9028a49,0x64925856e92492a9,0x4aa18fa492052a9,0x240a19ba40a05249,0x24524337492c92c2,0xb749249209149248,0x1c13492481041450,0x292409304fe92495,0x492492492408cbc0,0x9fd02524855e9249,0x21938c7d24860e89]:=by decide +kernel
theorem a62:Q 496 [0x249242a4854894,0x5248a49216ba4921,0x522514922924859e,0x9248a4867e9028a4,0x96496163a4924904,0x9249409249400a29,0x24854854824924a2,0x4928867e94408afd,0x2492152512492512,0x49442a854eda0524,0x9251249251249442,0xa854eda050290408,0xa3270503102a8281,0x177c408a0a88140a]:=by decide +kernel
theorem a63:Q 504 [0x96,0x8820a448a402c000,0x2200009a000d98,0x422c060042410401,0xa829142904107538,0x593add24100eb414,0x410410f42c924854,0x9248155249249249,0x251249251249442a,0x85440a514524505c,0xa2041492490a9049,0x2494492510a9440a]:=by decide +kernel
theorem a64:Q 512 [0xd7d2582ada1a7a1,0xcb8392586deb4cf7,0x70502818871f3649,0x644a23670470e34f,0xe072665f812491b,0xf92a204a492492a0,0xa4524921bb8c1349,0x24810414511b78d9,0xc1cb21a3b35e066b,0x8d7d2ada4a0d5d45,0x20d3d40949068f24]:=by decide +kernel
theorem a65:Q 520 [0xb6d912b6c3b7,0x1a7e0d78ebf43825,0xa20829142905b0d8,0x46c60760426098d8,0x381d81d5b703ec96,0x9b021384b49c140c,0x50c59ebf9eefb6c0,0x829131b25120924e,0x492665e09291251,0x24ec0820e0703898,0xd8381c084f0248e9,0xc9c4ccbc26082082,0x8239f7af8290e7c,0x6ceb21cbe3940cd7]:=by decide +kernel
theorem a66:Q 528 [0x924b,0x24b243774021a208,0x2914290580000044,0x134001b304518,0xc00800a6938d7c0,0x608da4924925342,0x96490d5d25b6c4cd,0x343b62491a78efd2]:=by decide +kernel
theorem a67:Q 536 [0x82007,0x8e828820821ec0b2,0x51349d24905a1db2,0x5965a1cb0e3f2c8e,0xdb2041890e1d2089,0x1491df931128924c,0x449237f88945200c,0x8dc6c70e91209349,0x1db932b648e9c984,0x9248dfc925125021,0x2c2364a1d7920927,0x304209291254581]:=by decide +kernel
theorem a68:Q 544 [0x8,0x120203040902100,0xa650a5140b6d9644,0xecb43b0000026800,0xd02412d104148a14,0x82c96cb64b25b6c0,0x82172422062040,0x3c7000012024060]:=by decide +kernel
theorem a69:Q 552 [0x5b6989d9,0x6ca10b49148a1984,0x9019019244820829,0x142920b01a202448,0x2c00003ac4d00020,0x924100eb4144020,0x821e8590c4824020,0x9349249009249248]:=by decide +kernel
theorem a70:Q 560 [0x247be827cf830,0x21ebc6f64df70168,0x820a450a41600000,0x1100004d0006cc21,0x1603002241e7cc24,0x1604475c914520f,0x3d02b49048208ced,0x24db6274889db00f,0x69b6989db124c5b6]:=by decide +kernel
theorem a71:Q 568 [0x92,0x29250a48ac1af492,0x4a24000eb0220100,0x805901f792827cf8,0x2347090d10414891,0x4160000002061020,0x7ce48f5c9516008,0x24d247bf2360924a,0x84a57290904020c3,0x47ce4881f3f8e050]:=by decide +kernel
theorem a72:Q 576 [0x900048,0x3ff00009480c09,0x1420a2994280210,0xffc08820140b2,0x4820003501224520,0x100b21abad8909ec,0x84c9064c4edb120,0x204a1f792e071ef8,0xfdd0d3f0c0dd83af,0x6042609c0eadc8b6]:=by decide +kernel
theorem a73:Q 584 [0x1240d48442,0x2400038700000910,0x80e20fde1a022,0x9261a09048dfc00,0x4880006895b80,0x926084844d242400,0x4d2110884000c86e,0xe90410522f520825,0x9000208504a45003,0xe7d121b784003420,0x7de8008d0880f12,0x26882a86ce90400,0x6a0224800821afa]:=by decide +kernel
theorem a74:Q 592 [0x883f,0x1b19638a51490920,0x7e90490030491292,0x4270256424492492,0x55242a40a2924924,0xb0e3d24924904922,0xba48ac38f491496,0x896c90090050c20c,0x92492512492500a9,0x2500a940084d0000,0xd100049881e80416]:=by decide +kernel
theorem a75:Q 600 [0x20b6d96486c9249,0x2092494492000410,0xa0948a4041a2439f,0x480401a828920904,0x56a492492481f792,0x82c411cb82483e4a,0x886048f7d040838c]:=by decide +kernel
theorem a76:Q 608 [0x1,0x2200680246e000d8,0x484c228924c04821,0x3924821109e36800,0x5038e35ef480401a,0x8284a852090edad4,0xd0084a410200c00,0x13400249041006a0,0xa248208221649040,0x3ad051041043d0b2]:=by decide +kernel
theorem a77:Q 616 [0x10,0x4e2725890002712,0x4372410fc12a2d49,0x80934921bc049306,0x44c04c061a887e43,0x740838e312442f49,0x24924b2492485492,0x4a189248040109e2,0xd4142510bd20b5]:=by decide +kernel
theorem a78:Q 624 [0x4a080c1b6c08,0x4c90645b6db6c13d,0xb6049c0d6e381f6c,0x90410512482c1202,0xe810085914290880,0x88e06800134012,0x81040111d0510082,0x87b02c89c490fc9]:=by decide +kernel
theorem a79:Q 632 [0x443400,0x4d0006cc2116030,0x202434410522450,0xb2514509207ad20,0x9208203147244a49,0x3025641489249241,0x24a14a15a1492592,0x5923b000dc200100,0x1a090056c441,0x20820a450a412016]:=by decide +kernel
theorem a80:Q 640 [0xa371b4457c5bee,0x917e371b40915c1,0x6fb8216c80227924,0xa0d17227a68b8282,0xc505a1db6c894365,0x91d96db684c1343b,0x60168820a450a416]:=by decide +kernel
theorem a81:Q 648 [0x41489,0x8d82d17448249381,0x44c209288de4a8b6,0x41070381c138dc6,0xc1c0e0704c1248ce,0x4e24c68820820820,0xe68b929401da2f1b,0x68bec81419ae45f2,0x4940d9de23e89241,0x8dc6c944a4492720,0x4125c2e4920924c6,0xe364924920924924,0x929249144a492481]:=by decide +kernel
theorem a82:Q 656 [0x894522,0x51aff12490410048,0xf402162082087b04,0x75fac92cb23b04d6,0x24268140c50c445f,0x40898c6167de1b67,0x5bedb62427b02487,0xd1b0645b6db6d890,0x9ec091ff46f03ab7,0x22d92d890eb46c8f,0xe8140a8b65bd22b8,0x9a50b7a36db259a2,0xed1707038198a6d1,0x740a062862db6c08,0x20e0703826d1768b,0x8381c477c5354124,0x9c09213041041041]:=by decide +kernel
theorem a83:Q 664 [0x36d81243c6,0xc1916db6c360ebd8,0x123f88de0756e45b,0x24100eb4148a1002,0x820fb0b2d500002,0x4b80000025041018,0x208024ba010b100,0x82087b0475fac824,0x68820a450a41600,0x26010410f42c80,0x24782200009a0,0x1d0f3084580c008]:=by decide +kernel
theorem a84:Q 672 [0x894f1b40028,0x1c7179fa40208035,0x5228520820ea70b,0x2d5624fec084c906,0x45b6db08de0ebd81,0x982703ab722d822,0x4fc6d005038e2f3f,0x901a20829142905,0x8000d001100004d0,0x6cc6308a208300,0x212010403ad05228,0x520820ea70b275ba]:=by decide +kernel
theorem a85:Q 680 [0x49208214,0x840f92625bcd2492,0x3095e1449249209,0x42942b4292292ca1,0x4b247648200d4148,0xa14820820fb0b28a,0x7a48201d68288041,0x43d0b20b6480008,0x3883b020929c9249]:=by decide +kernel
theorem a86:Q 688 [0x456c3a1c,0x1ad836b75b248ce0,0x9af5b2499e4935b2,0x63d6dd1e3f71dbc9,0xc70192484cdab61,0x2492292152051492,0xc92c1af492485492,0x4a2492853a492051,0x4924b251484bf509,0x25bad209200608cc,0x628e449275ba482,0xa49897f349010a4]:=by decide +kernel
theorem a87:Q 696 [0x113beb68005038b8,0x3f50020003401262,0x7a010883a9c2c9d,0x6eb6db6042648326,0x273ca4bedb600939,0xc95e002816db83f5,0x49215242a4491bd2,0x49149243f71dfe18,0x3af6042601d5b881,0x24906371b2492679,0x2492492092492e17,0x249180049c4937c9]:=by decide +kernel
theorem a88:Q 704 [0x100200428212,0x4c10092000200093,0x141d008441d4e165,0xaa4a092275b88a12,0x5075a050406587e4,0xcd1727bc900768bc,0x92623bc989ff313d,0xc29312493497277c]:=by decide +kernel
theorem a89:Q 712 [0x4428b8,0x9a000a3f30845,0x83cf060044522912,0x8ea7062492090051,0x75120821ec0b2480,0x400350085892082b,0x100000208004a018,0x2480206c3143f640,0x8758208c08290080,0x483a9c2994290292]:=by decide +kernel
theorem a90:Q 720 [0x2492490492496,0x4925942a140ad904,0x2841008591429011,0x2022c00000204340,0x88025000004,0xa4060022082010b2,0x28524045805a2080,0x42c8a14845800009,0x820821ec0b200200,0x40411084042c494]:=by decide +kernel
theorem a91:Q 728 [0x1290182084c10180,0x282400147c029b80,0x10850f800000001b,0x34002100052f0004,0x22981293a0104014,0xbd051041043d8164,0x9452149d65a41041,0x1998489249251249,0x251249442a85440a]:=by decide +kernel
theorem a92:Q 736 [0x2200009,0xa000d98422c06004,0x1ae408000026402,0x822b5035c080103,0x1249208035051241,0x821e85aa052249]:=by decide +kernel
theorem a93:Q 744 [0xc308d8c0ec0,0x84c120eadc48042a,0x1125a20b04344845,0xa41600000004086,0x81840904868820a4,0x48a402c00d101318,0xd0082c01a0080001,0x20168820a450a416]:=by decide +kernel
theorem a94:Q 752 [0x44000134001,0xb3045180c0080104,0x10a920245801ff80,0x94810400ff,0xd051041043d81642,0x132b64c26124924c,0xc01c046c90493810,0x4931241041052285,0x2402d960490645b6]:=by decide +kernel
theorem a95:Q 760 [0x114fe3632,0xc710b448450a4160,0x1042a40208849,0x820a450a482c00,0x134002480010a,0x2912d108b0480a8,0x2010b22852116000,0x3ff0200009a0094]:=by decide +kernel
theorem a96:Q 768 [0x9,0x3153d00020820164,0x82800151e20024,0x100001ff80000948,0xc00000022034002,0x680036608a301801,0x900820a450a482c,0x80010a8450a5a20b,0x29f92a2c2020934,0x991b24984e52120c]:=by decide +kernel
theorem a97:Q 776 [0x20020834104,0x9c0824af04104104,0x10168820a450a416,0x5249228490b09224,0xa298953d69241041,0x981b92489458ac8,0x28049124942942b4,0x2924920924b24b2f,0x760820802a3a8804,0x10410f6249248589,0x24928924a24a2172]:=by decide +kernel
theorem a98:Q 784 [0x30824482c800,0xd004c2010011041,0x21a2082914290582,0x42625fc410522852,0xb249248a4854894,0x9240a40002680012,0x6207c01258000007,0x4340004c4b780036,0x6108b01811041180]:=by decide +kernel
theorem a99:Q 792 [0x4800924,0x8249249000009100,0x34012370006c2426,0x1144926024000004,0x8801a0091b800361,0x2113492602400260,0x9318e001224415,0xb26b609249189249,0xc96d96cb2db6c121,0xa20829142904164a,0x24a2854c24901924]:=by decide +kernel
theorem a100:Q 800 [0x1249b6,0x9a480ed3404c734d,0x3631824357600000,0x4a4060821304060,0x12090000ade00d00,0x1b340128093012,0x69253726fc049301,0x24924c049a493098,0x6800159c0009af0a,0xae01a2157e040000,0x34910012b64cf80,0x92608498c2269201,0x26024d2ab924c780,0x924926024926130d]:=by decide +kernel
theorem a101:Q 808 [0x924,0xc0e98c72424a0f31,0x61e675bc241d34c4,0x95dc9351d8c60688,0x50082c0000139e,0x200034424afe5774,0x121487d40000c200,0x92000d920900a2,0xe1249b04f4d24076,0x9a0334d363182435,0x76101049a4c8d924,0xc272909060000008,0x800026800366108b,0x180100000610000,0x490006c904805170]:=by decide +kernel
theorem a102:Q 816 [0x872421800a8e06,0x438009210c48051,0x705649019a6926c1,0x3d34071d34c0a8c1,0x21abb00000009a00,0x9a009000000886,0x80009a000d98422c,0x600449249a41241,0x20c51c801a0000,0x1020000002524924,0x80e0483a08493261,0xa61b0376058fd811,0xa15fc9916db675be]:=by decide +kernel
theorem a103:Q 824 [0x2492494212,0x50a8568524964964,0x8ec1203441052285,0x2416924d20214002,0x4c892943e05284c,0x2513287241256270,0x24dc4a2cb84481a0,0xa4024013be2080,0x35425165d2090a43,0xea00004c20000012]:=by decide +kernel
theorem a104:Q 832 [0x89009ee4a,0x4a67f1226484e04a,0xc8292252427fc930,0x2564148482913093,0xdc92667e09249389,0x489249296876d96d,0xb249242a41249250,0xc492510a94300292,0x4916bd2492492c92,0xc924922d3a4124a1,0x5a149259259167f6]:=by decide +kernel
theorem a105:Q 840 [0x2252290,0xcc015905200b4410,0x5228520b04a44105,0x24524244a612284,0x1590524802d10402,0x16450a422d12d845,0xa28720a4d0240688,0x20a450a502c12026,0x27fc410522852116]:=by decide +kernel
theorem a106:Q 848 [0x344224024,0x24050a441409548,0x92290c89600ac82,0x9004344105228520,0xb2410058f4002805,0x2087b02d928a284,0x941d680c12082032,0x24f225145092c3ad,0x241241040628e401,0x20284a4414095484]:=by decide +kernel
theorem a107:Q 856 [0x82,0x402480410c9b6821,0x8124103383c02430,0x41070c0ea0b6e102,0x4a31200b6e360600,0x4860a05209201281,0x4492482492492010]:=by decide +kernel
theorem a108:Q 864 [0x249,0x22e3e49251258649,0x22dfe4925125a601,0x8c925924a2492f66,0x18c924bd89171d2,0x2dfa512092882800,0x4104164920900860,0xca149209254349,0x4092000910414492]:=by decide +kernel
theorem a109:Q 872 [0x4924928a80d249,0x20124a04810c0292,0x4122f7a4924950c0,0x5079f04700ef0,0xbdfa47f397b65317,0x9f09b6c810564924,0x5df4124924080004,0x6d0baf0470b8f0b,0xce0b53e467c0080d,0xa173e08e16fe01bc,0x12efc8cfc90baf09,0x2e7cc20920320324]:=by decide +kernel
theorem a110:Q 880 [0x90403ad051001,0x410f42c9208201d,0x6828820822164924,0x9241249251249442,0xa51029201211098b,0xce00032852492a92,0x8a98d24a14804922,0xefc0902180501317,0x5e20244004300000,0x4307400013173e00,0xd98226c06034105,0x20a0082c004164aa]:=by decide +kernel
theorem a111:Q 888 [0x48,0x2500080410081490,0x4804300002950220,0x920524924800a041,0x249249251501a492,0x402494090218050d,0x1288249649049249,0x20020821820020b2]:=by decide +kernel
theorem a112:Q 896 [0x410090402096db62,0x70242f044788ac10,0x3f831a70496120a0,0x205ff002132708,0x14aa000026843340,0x110011b7286010,0x614c02a82ff820e2,0x13b79cbee5ffaf3b,0x4ded6097dd205f76,0xd92362a3c4158af5,0x2c82c7dc4038a8d2]:=by decide +kernel
theorem a113:Q 904 [0x839183d0396c6005,0x2041c8c0e1189d02,0xc3e310411a24080,0x50048661742460a0,0x821621f88cc1e61,0xf6e7ce5ed7886e23,0x303821cc2f0ffb59,0x83cc0eb62a3c41c5,0x7a964b1f5038a8d2]:=by decide +kernel
theorem a114:Q 912 [0x20a001041059,0x2080421ab0014116,0x4aa49209246374a2,0x4900a24802238118,0x47831b8a87e6bba,0x9086a0b00028164,0x8c3fa820800140e2,0xd2c040c5e8c2e0c]:=by decide +kernel
theorem a115:Q 920 [0x124aa29296657,0x4a0524864f929653,0x9a69a4b2193e52cc,0x8f34d24d8e9a62a3,0xc74d3638cd9b6db2,0x46c5478e20a481c7,0x1401c54696c0a98a,0x792916db69a629e8,0xb28a47352f18ff6c,0x92592512592c9289,0x2cb20908b0000ca1]:=by decide +kernel
theorem a116:Q 928 [0xd5fc5246678,0xd5fd8997e357e973,0x1d819b357d36f1a5,0xa49abe0ca5cd8b57,0xe97297263b1c71d8,0xe2a3c7020cd8e336,0x54c64fcdb064cb2,0x5a098a7936d03348,0xe0a5e32ba1b3bdd2]:=by decide +kernel
theorem a117:Q 936 [0x18b,0x57e96d5f98e3a632,0xed8e38e3a68926da,0x4925ea40b6dd7eb3,0x6d24926da4936d25,0x9b6924925ea48949,0x130958a49b6db276,0x2db6d938e38e38e3,0x8a8d638e38e38e2d,0xb6d938e38ac71c76,0x2b1c52333ed0655b]:=by decide +kernel
theorem a118:Q 944 [0x49241248d5,0xf6afe9a357f1d308,0xcc29c04a734d24db,0x4d1abed5fd34343e,0x419b020c9b6d4ba,0x5b57f1c083302099,0xfc190a7214e69a49,0xb69a52e97a698133,0xb8336049cb63019b,0xc14b039605357f2d,0x8ac528d5fa5b57e4]:=by decide +kernel
theorem a119:Q 952 [0x2511a9e28a4810,0x469f936054c53c94,0x8b2c96da098a7924,0xa291c14bc6574362,0x9a5b4d1b7945239a,0x978c8fb6c53d8104,0x18b6da979abf8e04,0x198104d2e0c85390,0xa734d24db4d2974b,0xd34c09a3c19b6d81,0x9a36d48b357f193f,0x6d8a7b6d346de514,0x8e6a5e323edb14f6]:=by decide +kernel
theorem a120:Q 960 [0x36fa9,0x4b29c5a9681d4b05,0xd7f4b523068fe169,0x19b5cd9edb9b69a6,0x323e8dbc0cd239b6,0xc63fda486c794bb9,0xc323e9a49a97a694,0xb75fd2f4d31afcd6,0xedb9b6c14c53c944,0xb42b25b04f05314d,0x6404902182491abd,0x2353a4b4952492d1,0x7a928038520bd1a5,0x491abd2510492489]:=by decide +kernel
theorem a121:Q 968 [0x291c5d1c3ce,0x2f23246c4d2e0ac7,0x15ea596388071518,0x58fa91c3d4a594e9,0x7345a9681d4b05d7,0xf4ba5a5696bd5230,0x54616313b6e6c0a9,0x8a792911bfd1b7f1,0xb1d64936d248dde9,0x2db75fa4b36d248,0x1c8e0e0136ba009b,0xfcd3e348cd1e0a37,0xbc8d1bbd2c8dce01,0x91d1fe4624723367,0xa4a48124128a4724]:=by decide +kernel
theorem a122:Q 976 [0x1f3f9a3a7,0xa58a04927e7f304e,0x9f8924a251049249,0x252c41071d3e974b,0x24e8f89d3c1a5d2c,0x9c71c71d8e273fc7,0x1d8b6db68e8f89cf,0xf1c71c71c563e838,0xe28249abf8e3f21c,0xdce5ed5f8a410d0f,0x24472708e3e200e4]:=by decide +kernel
theorem a123:Q 984 [0xefedb246c547,0x8e20ac57a964163e,0xe201c54696c0a98a,0x6777c949a37fb64b,0x41314db7924a291c,0xa5e32be1b14d23bb,0xb6c91b151e20ac57,0xa9658e3ee201c546,0x96c0a98ebfb36c19,0x365b25a098ecfb26,0xda06691c14bc76f5,0xb14d29255148ae69,0x40a490ebf252cecf,0x34d21d1e4b21d7e5,0x2ceaf34d24d8e92e,0x989cff1d34d8e336]:=by decide +kernel
theorem a124:Q 992 [0x6d819314fe,0x60c98a7b64b2db49,0x8a7f340cceef81d2,0xf8f0f86cef74a43c,0x3c9209252d598edf,0x297336c4927ee092,0x253931d9e52e66d,0x89218d4522fda500,0x52485390129cd308,0xc9d3e69249309202,0x53931d7e52f0924f,0xdc12404a7263abca,0x5ccdb1013bfa51bf]:=by decide +kernel
theorem a125:Q 1000 [0x1b5f9bee,0xe2df72712080412,0x5b5f9bee0820820e,0x6d7e04167fe241cd,0xb6da041518208208,0x3b1d8151edb40762,0x56d8125b79bef8e3,0x8e388c71c71c7107,0x140d2c02d5ff9,0xe5a4c53f9a066777,0xc74be3c3e1b3bdd2]:=by decide +kernel
theorem a126:Q 1008 [0x60416fbec6371,0xb58b7dc122fc6e36,0x816fbc47d2492507,0x74923cba3c7b6bc1,0x58100e6db6d387d0,0x2082082082daf070,0x24e2416db6d02082,0x820e04a71304107,0x381041041041041]:=by decide +kernel
theorem a127:Q 1016 [0x1b64a,0x61b6c0b6f6ce1f4b,0xb6924124a467af49,0x36d06da49249231f,0x6924bd4832124a04,0x80c5249209248f4e,0x9249009009240125,0xc08c027c1e9c393f,0x34fc20a000043081,0x595cd2492494640,0x692479f480492812,0xe1f1234920091e0,0x46012e0f3e35cd3f]:=by decide +kernel
theorem a128:Q 1024 [0x249,0x248247bf48147bf2,0x628963e801298a98,0xe2a303100c40a482,0x802010c004164aa4,0x924928a9a9249034,0x2494090218055492,0x4924104925ec0904,0x3ad052200041043,0xd0b249008201d682,0x91421041f6164eb7,0x492490a904924944,0x92511edd28816cfa]:=by decide +kernel
theorem a129:Q 1032 [0x9242a,0x490492494492511f,0x7d28817c3acb2530,0x47cfd81076ce1f4b,0xb6924120950d2919,0xf5d20506de24fb79,0xceee7cf3e3b4dde7,0xe7c7d1bf041009b8,0xf8e4e386248c433b,0x1c59041c41c52492,0x4928fb490492497a,0xa329249248321249,0x2563ed249409004a]:=by decide +kernel
theorem a130:Q 1040 [0x92492,0x41249251249447f7,0x4a205b3e8028007e,0xf408335481c7e704,0x107129dbce77f3f3,0xd77da6ef3fc08290,0x403ad05220004104,0x3d0b249008201d68,0x291421041f6165aa]:=by decide +kernel
theorem a131:Q 1048 [0xd89880f25788cd3e,0xa725a0fc10508f3,0x641f84906e92482f,0x482740fa49241258,0x4904920225ce4808,0x38a05e29208a4881,0x9101e80787ff9120,0x8075a0a440041043,0xd0b2490403ad0522,0x8420820fb0b28a7a]:=by decide +kernel
theorem a132:Q 1056 [0x49,0x24925124928a44a3,0x5fe2492922f54880,0x80003425fc11c357,0xc42b82d4f9047926,0x42bcce1f92412458,0x10509fb00001a103,0xe08e0ae02dc141bc,0x2580001b425bc11c,0x353c0578282f9047]:=by decide +kernel
theorem a133:Q 1064 [0x4916e9241248f5e9,0x26da0db457a29da4,0xe89f8f4f01a4db02,0x46db51b72343786a,0xfa19db61abee1f06,0x468149244ba49244,0x7b28874924906da4,0x948db687f4821ddb,0x7234daf04957024b,0x6f21bdb6db408208,0x208203c5c001a2e0,0x6afa19c08e1f000,0x2297136bde2e0a17,0xdc0eeb49b6db4810,0xdba5800408041043,0xd082cb29961b0076]:=by decide +kernel
theorem a134:Q 1072 [0x36bfb791ce83f707,0xd6f06d8a1e6dc8d1,0xbe11ae082db0519f,0x36d2fda48249549,0x240a4db092492494,0x7da49249241ba8ca,0x924bb693bbd16e9,0x24126d7a0daf4924,0x92012492463c7d80,0xd249409078b8777b,0xc5d24924917e9245,0x7a25d205006045f8,0x88a75102db085f40,0x309a4e89f0200,0xc00480d174e07758]:=by decide +kernel
theorem a135:Q 1080 [0x1d1f37cf6,0x499e0c2e466ef05,0xa6e0a41c1827e989,0x8e2337382fdf2e8c,0xf827a9fb81452206,0x46db57e4933a47f8,0x20a39d4052eda482,0x4950d2919f5c108f,0xf15b21c4dbc9b69c,0x3edb14b6deaa468f,0x746fc8d441abf730,0x41cdafc0920e6db6,0xd387c14082082082,0x8202191ee91de0c]:=by decide +kernel
theorem a136:Q 1088 [0x4000eb0049923e,0x108107d8593add00,0x880002680074,0x3cceb8213ef820c0,0xb67c2c929815b6c,0x122f01db14f098a7,0x928a474bc6571b14,0xd26d7e04967fe241,0xcdb6da0414838208,0x20820e04a713189b,0xe23383831d1dfb3b,0x5e273b79cdfe9176,0x9ba39e09f3135e16,0x6f77cba43d1af04f]:=by decide +kernel
theorem a137:Q 1096 [0xc36c08336,0x9b680a4df6d81497,0xc041c4ef6f39c5d2,0x5ed37b17c13d24e0,0x8301493b6d20226d,0xe4db4e1f6d8c5b6a,0x3462f91a0120d5fb,0x9820e00002402041,0x810f42c96183af6,0xebd8109c6f03ab7,0x22d8000000c11c15,0xc48fc067928c784b]:=by decide +kernel
theorem a138:Q 1104 [0x189e,0xede738fa51e4ae94,0xf69bc9209248128e,0x210e498190107592,0x4920924d0c9927f3,0x14e23fb6c0ab9298,0x36bf6ccff052c937]:=by decide +kernel
theorem a139:Q 1112 [0x12492,0x15249242a4924124,0x924920941dd24940,0x927c3a4a0052bf53,0xf40a081156062055,0x490295f881541041,0x4904b44105228520,0xb20104148061020b,0x2fdadb604271b064,0x5b6d9bef92ae94f9,0xe5e0003427fc11c,0x393c49f82d4f9047]:=by decide +kernel
theorem a140:Q 1120 [0x4001264bf8422,0xfb0b2d50003ac00,0x44000134003a1e67,0x4387439f7c106005,0xf0e124924944924a,0x92275bc5094bfad,0x2080c893c8924924,0x124a14a15a16cfa4,0x964964977d920800,0x1d604892ee020164,0x96f49249249f0e92,0x9a14b2492de920a0,0xb0212289675102a2]:=by decide +kernel
theorem a141:Q 1128 [0x24924d9f4925124b,0x24904bb693bbd16e,0x920936bd06d7e11b,0xc1d7b02138de0756,0xe45b241022c1dd00,0x5088154140a65e20,0x534e082a20414082,0xd9f492499f48f6e9,0x29974964964c7e5,0xb27c3ac9b3fb0278,0xf5b65931fb249249,0x8a784924930f1f6,0xcff4928120f170ee,0xf78ba00800c11c15,0xc4bfc06b9298784b]:=by decide +kernel
theorem a142:Q 1136 [0x1964,0xa60b6c01db14d208,0x201d68291421041f,0x6164eb7490500416,0x20b25524924925,0x1f6904924926bd46,0x420061a141e08e0a,0xe037c14d7c258000,0x120100410887a164,0x9291450948fad208,0x248a080c51c89000,0x3ac0910010080592]:=by decide +kernel
theorem a143:Q 1144 [0x41,0x2002012094110282,0x10402110104b984,0x355b5450f85839c9,0x69c7d6d60849c743,0x55b5492092492a1a,0x4dfa4826de09a004,0x1904100001000920]:=by decide +kernel
theorem a144:Q 1152 [0x9241241200240,0x27dd40001020a08e,0xbf59473d04140005,0x840a08ebf596a804,0x800020024220208e,0xbf5aa4924101a84f,0xb807f84ef8727e6b,0xba493de0a3e04601,0xee1c9e13cf4376bb,0x81086004004804f3,0xc504a1bad524efa4,0x924a32034924a049,0x28117bd04eb84e7a]:=by decide +kernel
theorem a145:Q 1160 [0x18208,0x28bc080249cf5138,0x4db850fa4a24942e,0x824941e024014bc0,0x8c045c285c12f0ac,0x242149e08e043e28,0x3f0ae12c240281d4,0x1104141164aa4,0x904920140e350107,0x9ff04bc2b493fe9,0x2412492812492010]:=by decide +kernel
theorem a146:Q 1168 [0x5924824924,0x1202281005088641,0x27bd14dc4611f51b,0xebaea10400482504,0x40a00400279c051b,0x81138e200c042208,0x8021c40412e600,0xc004eba0041220a8]:=by decide +kernel
theorem a147:Q 1176 [0xa2894490,0x4036c20a4fd752d5,0x6c2523d6d208075a,0xa20020104020524,0x100eb4144100821e,0x85aa492492090a92,0x4a24928854a251fa]:=by decide +kernel
theorem a148:Q 1184 [0x20d00024c1b,0x800004d00004d000,0x6cd010e0300216b9,0x655b080062403ad4,0x1008252ba0d2752,0xb840082040208040,0xa00410d410422104]:=by decide +kernel
theorem a149:Q 1192 [0x1b03164a,0x44b098a6b24a2918,0xa58c105a24220964,0x9290249008249050,0x490482404880026,0x892414000580082c,0x9549249250860349,0x24a049281205300a]:=by decide +kernel
theorem a150:Q 1200 [0x49299d2,0x9297d2494412007,0xfe04600ce14be1c9,0xf9aee22432046041,0x880214c092246dc8,0xc180e00808108419,0x36db681056008290,0xeb500410410592a,0x964b05b600ec534b,0xb692092492918408]:=by decide +kernel
theorem a151:Q 1208 [0x9,0x2494294018494ce9,0x24a8092502550218,0x524120108b04245,0x92a8280011001411,0x64aa492092494be9,0x492810024410892,0x5024804008924000,0xa05924029bc28000,0x14892490125f0a6f,0x1270a67103fcd77]:=by decide +kernel
theorem a152:Q 1216 [0x11020440121a6dc8,0xe204104229fc2d4e,0xea7f6e7b4dc56a77,0x6d89894f2c52c82c,0x5004200208000009,0x4482802082082c95,0x4920924925020828,0x1041043d0b2014de,0x83600009a000,0xd9a08618c1863008]:=by decide +kernel
theorem a153:Q 1224 [0x24a44,0x9209241249297d24,0x824020a00820820b,0x255008200188204a,0x442516a900858120,0x4410087a1248280,0x2112090480910420,0x134b12814ff8820a]:=by decide +kernel
theorem a154:Q 1232 [0x9844020804164aa,0x200260ae2a9e4,0xfde04df1547c2580,0x49954e004100,0x82cb54050010c004,0x4000134003a1e682,0x180c00aa7c248240,0xa8e20ae207e025e1,0x50f1aee924924a24,0x9249254bc0804924,0x92547c0185ea4921,0x14f09250241c3e24,0x6924920a24950e80]:=by decide +kernel
theorem a155:Q 1240 [0x48900804,0xa695249050041600,0x20b25548a4830924,0x580292490482c949,0x308a69003844a62a,0xa7904912b2080926,0x449254fa48209059,0x248000020c2a7c15,0xc8c3c09f92a9784b]:=by decide +kernel
theorem a156:Q 1248 [0x12a9,0x24954aa28154d492,0x49423249207d5cea,0xdf4810c10548ad78,0x90286050281c4620,0x82010546102aa501,0x914041836c802a47,0x58a05d02aa055c08,0x31020a8c215ba5ab,0x3e96082a60502814,0x786d8201068ee08,0x2ac74818083865b4,0x55b0559e80740834,0x770b020ab1c190a7,0x24055853d0a78a61,0x3926da680355faad,0xf4d0fff815578336]:=by decide +kernel
theorem a157:Q 1256 [0x420482,0x1300020b240349d0,0x20a80921c59640ab,0xdd08e29681055de0,0xa880243041c100af,0x7c06c087b02aefdb,0x4c0c41fb83f40924,0x920924a249241bc0,0x12a924954a2a0349,0x2480492417c09021,0x805020ac0926c240,0x690c0209d5afa36c,0x24304024304140a]:=by decide +kernel
theorem a158:Q 1264 [0x2094010c00c,0xa14bb6924a24924a,0x387d201011201289,0x40408049242042e,0x6164924924a2492f,0x604828020860020b,0x25524040104a642b,0x80105914d2052054,0x22cb20549e84f18,0xa04140240121820e]:=by decide +kernel
theorem a159:Q 1272 [0x9240a4064900,0x888240041249289,0x289254049000a410,0x8a24141300108124,0x96492ede41048201,0xd682910010410f42,0xc924924904924944,0x92511f7d28816cfa]:=by decide +kernel
theorem a160:Q 1280 [0x1b2cdd65f,0x81c0e05beeb2705b,0x60e0703963eb17c0,0xb6e4687fc0820abf,0xc1041587a049583e,0x8192974b8d5f055,0xfe903010812505a8,0x9e0a044092492402,0x4925024903425110,0x1a25145249249654,0x86924908925a240a,0x43c920140105800,0x10592aa29341248a,0x6041920064502481]:=by decide +kernel
theorem a161:Q 1288 [0x4,0x4092106da6dc8e20,0x420627038042d3d6,0xceb570b5f49c0e09,0x20a25150248042fa,0xd5c335c16fb80508,0x82aa4a0703b6bc1,0xd5b2564e492b0727,0x1291309492495482,0x49275a44b81d67e9,0x2449210a093425ab,0xc4136e4744f4a472,0x33eb86d78a969f99,0xaf5b4016db6d50f0,0x29b7233eb8513e05,0xb6db91e6afc4d68e,0xf1f0412567e0ec0e,0x91b6e46082080e27]:=by decide +kernel
theorem a162:Q 1296 [0x49a6510052515c,0x82006900430096ae,0x145bfa49c2e92092,0x4a2543482919f5d2,0x91a4924945406924,0x9009250240860142,0x20490836c14db050,0xdf23408281000030,0xc005bbe906c4e,0x70381c0b45c1c53,0x70389583e049049,0x4180c1045b78520]:=by decide +kernel
theorem a163:Q 1304 [0x950d24824,0xaa49281240249244,0xa49240a4082125db,0x492482492492ebd2,0x5d3ae7d24905b3a4,0xaa48c74924a82a33,0x524921924b974b8f,0x5c3a481042ddc180,0x45fe0a418906c12,0x282e09c0e0215040,0x20108845406d8912,0x4924a2a034924a04,0x9281204300a11020,0x20db4db91a041408]:=by decide +kernel
theorem a164:Q 1312 [0x1b5e092df70,0x703816db6db78104,0x15df820820ea0820,0xc4d024af1e64086d,0xc8e36c15df820830,0x1092a1a4904924a0,0x40050a492edd250c,0x8406924942984950,0xe942025064924925,0xa121a49259249021,0xc489800792492092,0x492502494012a924,0x928a80d24920124a,0x4810c0292490492,0xa1a4bb7482892540]:=by decide +kernel
theorem a165:Q 1320 [0x62184e0000d20034,0x801100000134219a,0x88008db94300,0x830a601540000134,0x2198c000110011b7,0x286010610c020680,0x920801b6db918041,0xc010418920924924,0x92a004812518900d,0xb9186d8286f04029,0x1342198c0001,0x10011b7286010610,0xc8608490209703be,0x7e46c96fb92492bc,0x744a281072849309]:=by decide +kernel
theorem a166:Q 1328 [0x229900508864,0x124904925fba4a24,0x95480501d102a824,0xe0500486a37477a0,0xcb04140121820840,0x1047078011ce20a,0x4057debe711c1e0,0x9242669a49ab79c,0x2f34249c6309e84a,0xf1e6240020002f7c,0x46b88e0f5e78917,0xae200c03a0048609,0x38180121af3d19f0,0x32c1041041806049,0x40ce0f041d41060]:=by decide +kernel
theorem a167:Q 1336 [0x4924928a80d24920,0x124a04a10c029249,0x24b2a43492481b12,0x4b44814087a20408,0x802434db91c40820,0x8492492508603492,0x4a049281205300a4,0x924928a80d249201,0x24a04a10c0292492,0x4b2a43492484492d,0x1205540879249089,0x980892092490480]:=by decide +kernel
theorem a168:Q 1344 [0x122afc2c2aec1f,0x25af5e09e82421a8,0x20121e0303c40842,0xa00002684331800,0x2218c011b690794,0x38410610ca60aa18,0x2f1155c4614f607a,0xf3f5d42084c10010,0x5924320502db1810,0xa0410521820c074,0xbef054d602482092,0x635a60502bff00e0,0x414082be780b3dc1]:=by decide +kernel
theorem a169:Q 1352 [0x492422c,0x2001012209028041,0x24802b781180bb85,0xfb8727e6bba09086,0xa01600050459261f,0xa2bf88d86e16f25a,0xfbf5c0e617ec095d,0xc111b09c560859c1,0x2582be7080822080,0x48b801041c1e0a55,0x249305c159c08c05,0x7c393c2f7de7ed77]:=by decide +kernel
theorem a170:Q 1360 [0x1b20609b2,0xc941186ea0637e63,0x3ac3629a40000685,0x878238c5f817f057,0x2f208f1415c90470,0xbc502910ae44c5f9,0x309e315e313e492,0x6f924934824912ba,0x6041064400890003,0x11e4892002094901,0x9848005124920924,0x649240013400013,0x4001b3404380c008]:=by decide +kernel
theorem a171:Q 1368 [0x36bc,0x1c08248381c0b81d,0xb6dbc08208208208,0x3a82083130020804,0x9201059008240240,0x2580010590082402,0x4025804164854925,0x1249240242a40251,0x924920908412c6,0xa031e188e176f056,0x834404c6388,0x28b2d52410058f02,0x301870baf1cbcd3f]:=by decide +kernel
theorem a172:Q 1376 [0x9e3e928a038c6,0x43bc7d2094002010,0x4020520021840104,0x120504b6276c0965,0xc111e22b0432e092,0xc1b0ba4901004104,0x97800208383c14aa,0x1063fa054d62241,0x481042d3028163b8,0x7020a06080b3dc1]:=by decide +kernel
theorem a173:Q 1384 [0x124904924924d,0xd24124804a049249,0x2512482492f60490,0xa0082180082c955,0x249a190491692441,0x88208540c124801,0x1007120b150323c1]:=by decide +kernel
theorem a174:Q 1392 [0x905004160020b255,0x404000584082cb5,0x4824804a05224124,0x8040488109241401,0x580082c954926f9,0x2080481480901402]:=by decide +kernel
theorem a175:Q 1400 [0x24140105,0x80082c9552292090,0x4922566041912008,0x6a0082180082c954,0x905000160020b255,0x2414010580082c95,0x480104410c004164,0xaa4120800a042448,0x24a0010404890412]:=by decide +kernel
theorem a176:Q 1408 [0x904922fdc524,0x13120c92292080c1,0x244a833020c92292,0x9209127f22d64c0,0x8322492412406492,0xdb6936db6101c800,0xb00024920188f000,0x900210d40028a151,0x28a0912a14106264]:=by decide +kernel
theorem a177:Q 1416 [0x1128a,0x504895106064482,0x8000b0010592a924,0x200828004144aa4a,0x4502824122546d20,0x4140005840a08ebf,0x596aa29a4120d341,0x3254489050040218,0x810592a82001000,0x84c93f1028165aa]:=by decide +kernel
theorem a178:Q 1424 [0x528789474810432b,0xe4dfb6db13812d78,0x223c4560869c1adb,0x824b0414085a121b,0xc0a588281c082818,0x203b6c4e04b4e088,0xf1158219f0594e09,0x2c10502160594f09,0x64fec7152820820a,0x602925524903127,0x49249064be497ab1,0xf59481040292498b,0xe92d254924bdd124,0x84652cbdccca9210,0x40421a0a001450a]:=by decide +kernel
theorem a179:Q 1432 [0x4d00,0x24c1b8024924905,0x12497b021810199e,0x94f0649928e94519,0x8e0c4a491604ac82,0x9124924824902902,0x9381041241d090d,0x84a7820b2fd32df0,0x20820830167bc492,0x89248049211a7e84]:=by decide +kernel
theorem a180:R 1440 2 (p [0x241449240,0x3ad40104104164aa])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (A (s a34) (s a35))) (A (s a36) (A (s a37) (s a38)))) (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44))))))) (A (A (A (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))) (A (A (s a50) (A (s a51) (s a52))) (A (s a53) (A (s a54) (s a55))))) (A (A (A (s a56) (s a57)) (A (s a58) (A (s a59) (s a60)))) (A (A (s a61) (A (s a62) (s a63))) (A (s a64) (A (s a65) (s a66)))))) (A (A (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71)))) (A (A (s a72) (A (s a73) (s a74))) (A (s a75) (A (s a76) (s a77))))) (A (A (A (s a78) (A (s a79) (s a80))) (A (s a81) (A (s a82) (s a83)))) (A (A (s a84) (A (s a85) (s a86))) (A (s a87) (A (s a88) (s a89)))))))) (A (A (A (A (A (A (s a90) (s a91)) (A (s a92) (A (s a93) (s a94)))) (A (A (s a95) (A (s a96) (s a97))) (A (s a98) (A (s a99) (s a100))))) (A (A (A (s a101) (s a102)) (A (s a103) (A (s a104) (s a105)))) (A (A (s a106) (A (s a107) (s a108))) (A (s a109) (A (s a110) (s a111)))))) (A (A (A (A (s a112) (s a113)) (A (s a114) (A (s a115) (s a116)))) (A (A (s a117) (A (s a118) (s a119))) (A (s a120) (A (s a121) (s a122))))) (A (A (A (s a123) (A (s a124) (s a125))) (A (s a126) (A (s a127) (s a128)))) (A (A (s a129) (A (s a130) (s a131))) (A (s a132) (A (s a133) (s a134))))))) (A (A (A (A (A (s a135) (s a136)) (A (s a137) (A (s a138) (s a139)))) (A (A (s a140) (A (s a141) (s a142))) (A (s a143) (A (s a144) (s a145))))) (A (A (A (s a146) (A (s a147) (s a148))) (A (s a149) (A (s a150) (s a151)))) (A (A (s a152) (A (s a153) (s a154))) (A (s a155) (A (s a156) (s a157)))))) (A (A (A (A (s a158) (s a159)) (A (s a160) (A (s a161) (s a162)))) (A (A (s a163) (A (s a164) (s a165))) (A (s a166) (A (s a167) (s a168))))) (A (A (A (s a169) (A (s a170) (s a171))) (A (s a172) (A (s a173) (s a174)))) (A (A (s a175) (A (s a176) (s a177))) (A (s a178) (A (s a179) (s a180)))))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=k1 B p10u2d3 p10u2d4 1442 11
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d3 i n:=d2 Cp10u2d4.safe ok
theorem a0:Q 0 [0xb000008201041,0x910f60200005e00,0x604040700a000050,0xe922002421d82096,0xaf81613048493dc0,0x58b4bc9104405044,0x8a40a413282290d0,0x3a00b4bc0005a5e,0x80a09140000aa008,0x202208004e05001c,0xc01340050e8740a0,0x880082080c008,0x3e05000b8026,0x800a1d00004401d0,0x2811d11d10180112,0x2822904003d40e81,0x26504523b248003c,0x96afcc0eb57e0ba4,0x9202c907431dd240,0x5e9a18ee9893de90,0xe8493d936cc0bc0b]:=by decide +kernel
theorem a1:Q 8 [0x2000080,0x244c401a02801d0,0x3b226200d079a08,0x20000086488030a8,0x4830d0280033,0x8002fc89c018015c,0x1a0910061124d340,0x4300876dcee011e,0x8008600044218000,0x741081318011025,0x50a951404f42a152,0xa914a827b42a4954,0x92aa1409a9249219,0x2485aae902803131,0x13c65aae01a69a41,0x20034d24d3290585,0x2908008000200290,0x8000bc0260ae0000,0x23a9080ec0440588,0x820000017816032e,0x9700000507324180,0xfe42003780cc1,0x5c4001c0b0980934,0xd00040040040496a,0xfa925abe80b09802]:=by decide +kernel
theorem a2:Q 16 [0x1d02800,0xe6009a0028743a05,0x510ec0587400430,0x87600c010410180,0x1000398141cc3204,0xc60028743a1d0291,0x740b210ec05874,0x3a1d80b0ec058765,0x3052248057c9303a,0x605c029c1604fc92,0x1334c0b8ec9a6989,0x8030193302c93dba,0xc9cc09765e6c811e,0xa305810eebaeba7b,0x7416ebae82dd05ba,0xb3d82dd3dba0831,0x301fc12412407705,0x5241241269241251,0x5d241749049a698,0x41769069a4905928,0x920b2492493d92e9,0x269292150a925124,0x8542a49008542a42,0xa40215101bd0a915,0x501808548542a42,0xa510a92150a92402,0x150a92402150aa14,0x8c05a1522a200514,0x501bc5145855058a,0x28a28a88a0374516,0x11406ea2882c535d]:=by decide +kernel
theorem a3:Q 24 [0x249303,0xa6b1c140d7031e49,0x99a601c39c8087e,0x74c03808381fe07,0xbe260a0326601920,0x3fe80cd964741341,0x3011fa2009d0601c,0x8077c80b921ce484,0xc934914140804021,0xd000c92c724c0e92,0x484cd300e3b269a6,0x1c7416073e27426,0x601927b924037e49,0x81d24900d7926074,0x980600100a740028,0x542a145033d0a854,0x2a852b0168542a15,0xa2818e8542a1522,0x9580342a49240249,0x94404900bf9260,0x7492426698071d93,0x4d300e3a0b027f13,0x50193300c93d8a2,0x8a05b8a28a8aa0b1,0x451451515406e8a2,0xda2baec2882c535d]:=by decide +kernel
theorem a4:Q 32 [0x2150a8515,0x2685428a9342a452,0xb01685490a282ae9,0xa2a50a885492152,0x121520128810c0a,0x28a0a78a28b0aa0b,0x54514515114d7451,0x611406ec2882d135,0xd92028f24c0e04fe,0xb8f72490907431d,0xd24d3431dcecc4e0,0x5c1702e128ba938e,0x926db12492492485,0x48549216aba42a4a,0xa4ad48026f134924,0x854aa49129248a15,0x24802854aa4097a4,0x1272411f42a8612,0x50250a90a8548548,0x5885490a85492010,0xa85492010a8550a4,0x602d0aa151000831,0x3047c12412412412,0x4160aa4d24824824,0xa2092682e934d20d,0x34d203a5d26d2492,0x5124164a24927b24,0xd24f724505924024,0xd34180621ce480bc,0xe8300c4045d0113]:=by decide +kernel
theorem a5:Q 40 [0xcb8003,0xcc0b01800000a1d2,0x44003ae8143ae82f,0xf0410980590927b8,0xb0e92226a278cc5,0x34d209429169a44,0xa41609a64a453000,0xc7800c3801998c0,0x3a00148803ae82f,0xe2905dc4741603ae,0x8a4405d30522480b,0x7c9363ac734924a6,0x68e82c167d24a63b,0x4d3a3ba53302f490,0x15f926c74c0b9249,0x4cd34764a66a74d1,0xda6605c49429250a,0x161055f249285250,0xa161053c44a14942,0x8511430e48836001,0xe051d250a492161c,0x924a14928444a149,0x2112861485852792,0x20d8324a14925924,0x924a142c29311249,0x4285112c84003d63]:=by decide +kernel
theorem a6:Q 48 [0x75c0a0406,0xfe00283980e81131,0x65c0b1344002e,0x5b4ee839f2c6c38,0xb12d57822602002,0x8079842a0000,0xec124a60880b0622,0x29208948a111d9a6,0xb189a082918d2f34,0x5c43a310ee34807,0x1d037f885b1c4158,0xa57638838e203a00,0x39a0280730044c00,0x2a02088009010400,0xdb8140073004d007,0x40a0a21d00004401,0x802082030020035e,0xd3802630015d,0x49801da419f11d05,0x802ba00a43b01600,0xa44a60a444d44e62,0x81a4425206948805,0xda69829749a65348]:=by decide +kernel
theorem a7:Q 56 [0x1242a1524a,0x242a152492010a85,0x163000ba42a15009,0x440002c600034803,0x280001a40181400,0x2421c018140c200c,0xb21b0d0880001a4,0x181406000069006,0x500060486d8e00c,0xa03079c0c200c0b,0x260af00611000018,0x16298200d01400,0x10081c4290290162,0x1c004934d10084,0x810090a85428a0f3,0xa150a8550a1602d0,0xa92145490aa15016,0x924920124804a200,0x14000000089800e,0x60094c020800075c,0x10c080e3c028143a,0x34e044c4001d71,0x41df0e87981642c3,0x1dc05839800c3c05,0xbc4057c4b55e0898]:=by decide +kernel
theorem a8:Q 64 [0x1249250a161c9249,0x250a16107fc44a14,0x911542858526258d,0x250a1721000f58d2,0x50a1524b24924942,0x85852622490a258d,0x250a16149e42001e,0xb1a150a851526854,0x2a15429580b42a48,0x5152485512492402,0x490094406d10d302,0xc092613040fa6505,0x3b6058c03d81695a,0x9285249250a42a49,0x241240fba5121051,0x4507fc514587d058,0x3ee28a28b68a0b74,0x51611406e82cf6da,0xb15d003e4963926,0x703df05c0b92484,0xcd0c774934d0c770,0xe62702e0ba128c7,0x4901c490a8549216,0x2150a85492480428,0xa0efa150a8550a54,0xc1cd242a012880]:=by decide +kernel
theorem a9:Q 72 [0x12490a8515,0x2892490a85480485,0x150a851526900944,0xa1488018b4bc0490,0xa924a249242a1520,0x1215201289429100,0x31697808542a1454,0x9a150a8550a5602d,0xa921454854a1510,0xa92490090a900944,0x2d2f000087c0b,0x1800000a1d24400,0x3a050ec100603a05,0x84c2182510e9210a,0x90a85485152890a8,0x5492480428a0efa1,0x50a851526a14ac05,0xa150a920018f50a8,0x80490a854854a242,0xa15249201041e859,0x6342a150a90010ba,0x8544024820f4925e,0xa850b4a49256a50a,0x16d498a5248550a1,0x4520bba56a850b4a,0xed2007482e49639,0x26c741702e0b2494,0xcd0cc038ec9a68e8,0x2f00e3a0b05ff53a,0xb81705a63b8071d]:=by decide +kernel
theorem a10:Q 80 [0x30,0x60002016100060,0xc090d018006900,0xc0c20c4c08cc0b0,0x1a4d0a2a4d0a8514,0x23f42a150a9142c1,0x4169342a14548549,0xa9150501a492480,0x4928128801451423,0x7145161541628a28,0xa2a2280dd145b450,0x5bb0a20b14d74034,0x45e000c4d00a050,0xe8143a1d02c870ee,0x2c3a000088680c0,0x1041018010022f02,0x8004d00141cc044e,0x505107300004434,0x605a5f341018011,0x1418452252284476,0x82082001d40501d,0x3cc00080054040,0x1009000000227000,0x740b0180000d0287,0x491000050ec10426,0x164249ee02c3a48]:=by decide +kernel
theorem a11:Q 88 [0x9258e49,0x81c0b98170592426,0x686e01c764d300e6,0x1c741612fe27417,0x2e0a49b09361ed2,0x4924924924a14851,0x13495a9250a56861,0xa4024924a14a9292,0x490b08052095d250,0xa093c44d250a4494,0x90693697802d2f0,0x740b018e800002,0x87490600c01210ec,0x11d10160584c04a2,0x1d25d090a8542a15,0x250ab12a8542a150,0xa8542a8542acec00,0xc1cd24920124804a,0x2010a8542a492862,0x42a150a859630734,0x8548542c20242a50,0x809440180b92c724,0xc0a8f02e601c1640,0x5c80b2668ee01c16,0x4d347700e0a49381,0x7300e0a4927b24d2,0x510030001806200c,0xa000c001810d018,0x30348030280c24,0x7030803029321a11]:=by decide +kernel
theorem a12:Q 96 [0x48542,0xa150a92f62150a85,0x428a0efa150a8515,0x26a14a801839a152,0x490a0061248006bd,0x288042a152492890,0xa854137a1658c1cd,0xa92485003090a90,0x734a20124137a49,0x250a569492490b0a,0x450b6a4c529242a8,0x50a29067d42942ad,0xa50a43b4bb24b1c9,0x363817300e0b2494,0xcd1dc0382c9a68e8,0x2f00e0a0b49ea702,0xe601c1698ed2ec45,0x2490a854a2490a2a,0x40242a150a900944,0xa148801839800039,0x80e814080c000143,0xa012210c0143a041,0x740a4a21d84c01,0x824242a145099d24,0x28aa1501690a8542,0xa150a851526a14ac,0x5a1524921400c24,0x900a151008514267,0x42a490a9448542a4,0x50b2c685490a2a42,0x801848548050a880]:=by decide +kernel
theorem a13:Q 104 [0x1,0x242a485150a85152,0x69449248542a4024,0x8542a40285442a85,0x230168501248a492,0x5542952524924914,0x2805249428511350,0xa50a449409141a4d,0xa5e851427f42a150,0xa9142a15242a4541,0x6e574924804854a0,0x4a2010a2a4d24854,0x9150501a42a42a42,0x8a92492152012152,0x81288090172409de,0x484c024b95e00000,0x4104510001490a8,0x51524a2485152480,0x42a14549a42a4021,0x50aa142801839a51,0x8542a14549a150,0xa8550a1602d0a854,0x8515248551249240,0x249009440001d028,0x398026800a1d01d0,0x110d0050e8740a0,0xa21d02086880c008]:=by decide +kernel
theorem a14:Q 112 [0xe8143a01cc013400,0x50e8740a0a21d8e8,0x2d261d0000443406,0x82080c00800053,0xe05073004c600287,0x40740a4401d02c84,0x3b0161d01d810388,0xb1298290083130a,0x5c12412428f05524,0x1609209349209288,0x2e920ba4824d34c2,0xbb4834d2482c944,0x92492493d92e9269,0x2851428742a150a9,0x142a485490a91505,0x1a4924024940944,0xa28a13f8a28a8a,0xa0bba5c514514545,0x501ba28b6aa0b751,0x441629aea1450a1d,0xa8542a450a92152,0x42a4541406924900,0x92502510092150a8,0x542a49448542a150,0xa92402150aa14a80,0x1839a150aa14a801,0x839a510028a283be,0x28a2c2a84ee28a28,0xa2a2280de628b0aa,0x339c289cc536d2f]:=by decide +kernel
theorem a15:Q 120 [0x4,0x189857e092092092,0xaa482c1549a4904,0x904934124d05d269,0xa41a69a4074ba492,0x492482c944925d24,0xd24f69242a42a42a,0x89a4924924924900,0x6fd2416ba402cf09,0x542a5450b1d2a085,0x7e854aa4954aa20a,0x4924a11920add201,0x57a40a0430645249,0x1269a0c0310e72,0x405e0708e8c03102,0x9f88089c926060b7,0x2bc9213300e601c3,0x9c8153e074b45f00,0xe03af89d358e0a4c,0xba5f00c90a5e4934,0xd2499400011000c9,0x244240048068a0b8,0x9ca0b302d4140276,0x621a0134134ca02,0x702f48e8c039028f]:=by decide +kernel
theorem a16:Q 128 [0x28a283be28a2,0xc2a82c5145145445,0x1ba28a9385501bb,0xa20b14d3dc902df,0x9260741407817050,0x5a4e49099807300e,0x3b269a601c7713a0,0xb81705261ef00c93,0xda150a914ac0b7d0,0xa921454958854921,0x5201215201288049,0x24aa392292492850,0xa2250a4aa850a224,0xa142e42001cb4be4,0x8a220c9148148265,0x29a401802d2f000,0xa3c0b018e800002,0x87491001210ec100,0x625abe0584c04a21,0xd240605145077c51,0x458553d8a28a28a8,0x8a037451615406ec,0x2882c535d145142c,0x714515154f628a28,0xa2a2a80dd145b450,0x5bb0a20b14db9ddd]:=by decide +kernel
theorem a17:Q 136 [0x24925924924,0xa142c218f8894291,0x144b1a4a142c218b,0xe42001eb1a4854aa,0x49540a4aa1524928,0x4642a54061f80374,0x8307488a18690280,0xbe080001a00001a,0x401814001810db18,0x184018140617fc98,0x2bc01844000eb814,0x8157cb45c0141cc,0x3981131000bdc0b,0x1344006e05b4e177,0x85cf2c6c386d8e02,0x4f044c492c724c0e,0x82e05c1649099807,0x300e3b269a10f00e,0x3b89d302e0a4c770,0xe3a8542a150aa14,0x2cb1a15249289249,0x201215201288042a,0x428a9449248542a4,0x242a150a900a151,0x285232c68501242a,0x42a15215282a490a,0x85492010a8549281,0xa8548a1522a0a80]:=by decide +kernel
theorem a18:Q 144 [0x29f0283980,0x2059f1d0050e8073,0x18620073141e70e,0x8798162688740085,0xe58c436c62026f04,0x4c214542a4958854,0x854921400c2150a8,0x5428a1bba8542a86,0xde0060e690a90094,0x402150a9142c16c6,0x1b3a150a2a494492,0x490090a900944024,0x9251214549201215,0x2010a851435f50a5,0x550d5c00c1cd2880,0x42a150a924a242a1,0x5069e85963073428,0xa924280184854803,0x9a51009249449248,0x542a4021454804a2,0x50a4400c5a5e0248,0x542a150a9448542a,0x48542a4020d1d2b0,0x33f42a1454800bbd,0x42812f8087a14014,0x5145842b70a9c514,0x5145095c501da5e1,0x9b865e1938b0860e,0x3b69c2e7019c03f]:=by decide +kernel
theorem a19:Q 152 [0x86,0x1861f436f8558477,0xc30fb0ab08ec16a,0xa2ac24305abeb32b,0x1daa1d02800e6009,0xa3a03a2a4c3a050e,0x8740a0a21d000044,0x3406008232203002,0x5145077c5145855,0x58a28a28a88a037,0x451611406ec2882c,0x534f7017258e4981,0xc0b82e05c1649099,0x8071dc038ec9a601,0xc7700e3b89c0b82e,0x5c149361ec9363a,0x2a4c514367145161,0x541628a28a2a2280,0xdd14584501bb0a20,0xb14d3da4921454a2,0x490a8542a152010a,0x854a250a1400c5b4,0xea1568018b69c014,0x51451437f1610b5c,0x1628a28a2da280dd,0x15262db682c58450,0x1ba0e7ba023a4924,0x9249242a42a40249,0x22830d256a488618]:=by decide +kernel
theorem a20:Q 160 [0x30c,0x3bf595c0e606076,0x47702b965769810,0x9c5b456ab829606f,0x8fdb60edc44f196a,0xb8a69a4121074126,0x480300ba4d3052ea,0x9485b60ebc261d3e,0x55861cfe0703a504,0x77b2b9d069070381,0xd48ec549e7411dba,0x1cbe541099a0d34e,0xa4f74823b0410410,0x9823b0000e3c4103,0x6800020009210059,0x811da10050041000,0x40001000488cc08,0x70e200a008141300,0x38f0000822000100,0x490802c0600a00a,0x223a85abe0adb04,0xf121c3e0703a5047,0x7b6041070381c48e,0xf023bc08edd49821,0x3b41249c49ec9047,0x608208a28a28a1bb,0x8b0c20b145145161,0x841628a2aa2a4c07,0x6fbbb08a0374863b]:=by decide +kernel
theorem a21:Q 168 [0x1,0xf78641cc01347432,0xc3a1d000044745a1,0xd0e8743b01787604,0x11d16c063a2d0476,0x2d0007ce04890002,0x3cc214042ac08e,0xd200021e78802080,0x900024000f7c042,0xa04001004e620868,0x28001f3a00041140,0x9001e610a12040,0x808088ea08c0814,0xf7c001e60580c,0x50eba1eb922,0xa1d82080b260,0x2c0b2124f6051490,0xf3c0a0e6009a3,0xa1502874000110d1,0x68143a1d02c470ec,0x821a2d80c742208,0x4c5a0824e274265c,0x1041029240c08ef,0xc0878f02808408c,0xe981041c0811324,0x20683810e7ee67c4,0xb0e30d020c041413]:=by decide +kernel
theorem a22:Q 176 [0x14303902080721,0xfc12213e4a92902,0x3086e4b2c1075042,0x3202082080042f40,0x10450002400107,0xc214240801010111,0xd411810280021380,0x20f814080c000143,0xa012210c0143a041,0x740b1124f62116,0x18c9815245b26c20,0x8203c920924d811d,0x8820b040fbc01019,0x2082081f24104920,0x7ef30220b2082082,0xe21a0880800077e8,0xa01cc01308ea0a8,0x80e80a0081e00,0x9843505500900960,0x82c80020381407fe,0x9a3a1502874000,0x110d168b43a1d02c,0x470ec0823a2d80c7,0x422084c5b240fde4,0x981d3405c9202c99,0xa69269a680bc4c01,0x80e3a0b4993302c9]:=by decide +kernel
theorem a23:Q 184 [0x228240a,0x4902925abe960445,0xf5241208ec10260a,0x9890001d40501d0,0x3a01c23a82a0091,0xe80121c081055001,0x2012984570105914,0xd00047f0a8398026,0x8e8298543a000088,0xe8b40a1d0e856238,0x760410d16c063a2d,0x4262d9208ef25ab,0xf09074d2490160b1,0x1bc907405e9202e9,0x9a69891d9ef47416,0x1cbc75126d981781,0x7b609e24467c088b,0xf81c22b823bdb020,0x838160e1d83a91de,0x477a1042768249e,0xc12493d92082a820,0x8ec00227814088e0,0x9a3a00a1d000044,0x50e875d0e5c0b1,0x1c3b8680c0821a20,0x31d0e82130082442,0xfc0924e408201548,0x2441fc95252c08ef,0x20011202ad575484,0x137cf8d492cb61a]:=by decide +kernel
theorem a24:Q 192 [0x10997189,0xe34b2e9d4ca69069,0xa400e530160994c0,0x1e8ed34934920d24,0xd249ee90491d8004,0xb702839802630014,0x3a00148803a05968,0x761a030208687653,0x520012bc0122000,0x1401400e8109a,0x4f68000810440095,0xe000822000020050,0x500093e04618073,0x4c23a83cc41354,0x130d0004a70049f0,0x4c6001d000a4401,0xd752603b049711d0,0x5814894c14804b38,0xb0f30f1a691b534d,0x36d21d148769a690,0x703a9a69a49a4992,0x1304123f05241047,0xf8a496afa5811dc5,0x88e8520922124b4,0x5e2904121e052410,0xe7029208ee960446,0x78a1104479041241,0x260a09890d92d17]:=by decide +kernel
theorem a25:Q 200 [0x4ef0283980,0x2631d0050e800522,0xe8a930e8740b2d,0xa4770d0181298687,0x69a60a4f600139c0,0x122400010a03a804,0xa605a404002004e7,0x4000822800104280,0xea012c01cc013086,0xa0f3010590400480,0x10426f807340258,0x10e6832c0082c92,0x42a1509be924a042,0xa152492810a8542a,0x15229516ba92b501,0x6a510168004d7344,0xcf028398026800a1,0xd00004401d744c70,0x2c75d02911d10180,0x1126c201241000e4,0x9a4f620825f890,0x800003bf40500e6,0x80475054202802,0x8ea4024025820b2]:=by decide +kernel
theorem a26:Q 208 [0xa9e0502a380,0x2681502875d14fc0,0x110d0050e8740b,0x11c3b0a8a04105b0,0x160c08822d04b285,0x37c297e38d286a69,0xee42d2851487512,0x29a4517d4d3aea41,0x2692693d9248a4e8,0x51fc60a4154d3052,0xe934d2ada694a9a4,0x51789114ba20269a,0x5974c14924d27ba4,0x986d31d934182904,0x13fe450c891348a1,0xf14220a0e1012012,0x465a494292492852,0x1564924926528908,0xea0280e802611,0xd415080012012012,0xc10590004ff0c839,0x802631d18f78743a,0x1488e8b43a2a4c,0x3a1d02cb6913dc08,0x21a2d77367a698e8,0x4693d8c7be132a89,0xe313d4a80d3489ef,0x4a869a602d122904,0xd348349249349ec1]:=by decide +kernel
theorem a27:Q 216 [0x58f01e6190,0xf302c060003a1d02,0x875d161c9100743a,0x50ec1040592ec05,0x8764249ee00c0a48,0x759398afecbcd915,0xdd460b15bdd75d74,0x5673dba0b75d7416,0xe82dd059ec16e9ed,0xd00002afc8900020,0x104280eac08ed202,0x302000750140740,0x1308ea0a802afa00,0x4082a804804b0082,0xc8002ab8141cc013,0x40050e8000220028,0x743a0588e1dc3406,0x410d1018e804000,0x364480000153c21,0x4214008544d27b48,0x5271000220100004,0x8001002a78428428,0x90a6e01cc001d98,0x4750440419702250,0x4000900020054708,0x508501214bc51f02,0x1cd04400832e044a]:=by decide +kernel
theorem a28:Q 224 [0x924a0b18de632cd2,0x8ec62f9a592c9062,0x729c187c6179a696,0x492ec74d31966966,0x2990f638e2bf8edb,0xef6c1e3e61d8f03,0x819a51860f5b0330,0x43254602b7ac197b,0x60303b22ff8143a0,0x1cc0134b00745498,0x743ae8bee058e82c,0x740741100104008,0x300208bdf8026a61,0xe34aa6d19d069a75,0x348bcf90a5dc69a6,0x9a50a290ea040348,0x2082096530f30f63,0x4a1a9069a45dfd48,0xb48751201a69c4d2,0x7ba41a69c4d27ba6,0x9249db0bae13173f,0x2ac3171f0381d282,0x3bd95ce8348b7e0e,0x703811dba2cbe54,0x11dba0d34ea4f748,0x23b0410411d823b1,0x45145b7145161541,0x6a8a2a4c515114d7,0x451615406ea2882c,0x574f7b616bc262d3,0xe51b0c59fc0e074a,0x8ef61de741a41c3,0xb0703a91dba2cbe7,0x411d9ec1a69d4eb4,0x823b0410411d823b]:=by decide +kernel
theorem a29:Q 232 [0x1a0d0,0x343d0c67703238c6,0x5c1b063fc31384e4,0xa060f02874000110,0x1afc516dc3a1e60,0x590e1adc7631bc01,0x8140820041801194,0x78dd81041c0e0712,0x13645cfc68213645,0xa7c1304261bf98d5,0xf81c0e298213c092,0x4e27524109820820,0x84c109b26b26b268,0x6cd94da18d4e34fe,0x32e68c7e131a5e51,0x83d966551cac86c3,0x72b21b0d8f9d0d6c,0x30fb0d005860d2c3,0x42e07361a1730c76,0xc30734480452f89e,0x2627ab0c1b99e91a,0x3e27d3c0b2693db0,0xc9249db0d0e33f8c,0xef9507038617075d,0x95c7305860e07039,0x862e38a2dbe19bc1,0x167c58f15ff2a084,0xcd04667197e27865,0x789eac3044670410,0x4109821c3ec30c9e,0xb0a0e07604778619,0x1d6c264321460cac,0x1db00719740e981,0x401c0a14021e6810,0xf3c9504034920822,0x2f820823b0410418,0x8c7e8118020a80e,0x5430182bba0444f,0x12082082082084c1]:=by decide +kernel
theorem a30:Q 240 [0x186,0xefdb0330213986da,0x603738c06dfd8161,0xd20e06605cdab2f6,0xdb6658d43db4d30d,0xb4c0e7b039ec084d,0x86c3076046c789c6,0x1f4f6db6658006e7,0xa83980268e82985,0x43a03a00223a2d02,0x8743a0596e1d8134,0x345a0831d08823b0,0x3b000dbe19073004,0xd1d0cb0e874001d0,0x44745a1d0e8743b0,0x178760411d16c063,0xa2d04762d04b38b0,0xd87b1a59748a41d4,0x8ee9a69428a43a89,0x14d24d27ba41c0ea,0x69269249a493d8da,0xf8026e2c3c69d4d2,0x52e8ce8348348d9,0xfa9a4f748b4521da,0x69a69a41a41db04f,0x12363e0703a5076c,0x820e0703891de04,0x778109da09209249,0x208ec104104763bd,0xb6377cc67fc0e066,0x29e0427b0db0175c,0x602d7ec0e618b8f8,0x1c0cc0bc084f6bb6]:=by decide +kernel
theorem a31:Q 248 [0x1,0x141049040a45811b,0x1e41041002826006,0x5a49249249249429,0xa224ad492852144,0x49001249250a1724,0x92494285d121bfd2,0x50a144494285c81b,0xc70c637ba4a1492,0x5924924a142e8924,0xa1428892850b9086,0x3803b4bd0a85428a,0x9342a150a914ac05,0xa15242a4942a2152,0x4920124804a20430,0x1bdc00028f02c0,0x61ec0000143a4830,0x1210ec11d101605,0x84c049b68000dde0,0x1a050c0120119419,0x60001001df80e807,0x3004981621a82a00,0x130416400641a000,0x88c8440dde0d143,0x4c638c8658641a,0x1906c0de09810464,0x7a083191e82a30a3]:=by decide +kernel
theorem a32:Q 256 [0x4050208ca,0x100800efd014002,0x611d4154025820b2,0x1a048804001308,0x804a605a40200208,0x4020261354001c3,0xd6010415c80000e1,0xe009a000001d0440,0x405e8e82c082080,0x8145042485490aa1,0x52548542a4924021,0x50a8542a852b0168,0x5492012880490a85,0x492890a854924804,0x2a152295828e0e90,0xa90094150a049070,0x7926074c0b8282d2,0x72484cd300e3b269,0xa601c74160bfe260,0xa0326601927b9341,0x27829045225811d,0xc5088e85040800cb]:=by decide +kernel
theorem a33:Q 264 [0x10a,0x85428a9342a150a9,0x14ac05a15242a42a,0x4a21524920124804,0xa202088111483a3c,0xa404c1822628447,0x428007400f3003cc,0xf3405240010160,0x801cfd012240a40,0x7770287432076f00,0x4d00143a1d028288,0x7600c0a1d0e8743a,0x9ec3b0161d02082,0x2c18010001d9c00,0x1e61980c00004880,0xe87608202c980b,0x16c05927b16ba481,0xd7d91d5c74f65e6c,0x8e8ea3058e7eebae,0xba7b7416ebae82dd,0x5ba0b11bcf60b74,0xf6e8007370281cbc,0x131800a1d000a44,0x1d02cb43b006050,0xe88207602e982900,0x823938e3e09238b8,0x2a920920a8c9049a,0x4944174904904906,0x9141749a69069a49,0x3dba1cb928926922,0x923b3d924924923b]:=by decide +kernel
theorem a34:Q 272 [0x1243dba49250,0xa172492494285112,0x48550a144125d250,0xa1720ec0038e8000,0x364400007af00001,0xd01e603b3023b400,0x9140504000100001,0xe9c20001c3e02000,0xa09aa80a08828000,0x20000e8400101002,0x814c082d04414001,0xebc3207a7004d1d0,0xcb0e874000111d16,0x8743a1d0ec05e1d8,0x104745b0160c745a,0x8ec5a004000801d,0x5c04050072f82000,0x3a80a03b01824487,0x27480000f1e0580c,0x503b78ece3a,0x792200079f0281e5,0xe030411dc981fb81,0x64248e3e05149000,0x1e3c000380c00000,0x50ebcc7872440001,0x43b0412d5f260909,0x380f9ec77f028a48]:=by decide +kernel
theorem a35:Q 280 [0x2002000403cc21,0x50000024a60907ef,0x5062229044a45088,0xec104904148c43a8,0xb8874621dc6903f,0x3a1f7f10b1c414b0,0x201c7101d00097e0,0x1cc0113010104402,0x404000faec8f9e05,0x1cc0131803a05a,0x6d0ec74160014880,0x820765305207c75,0x1398aa4425206284,0x52e922026994d200,0x3df8003cc0b0180,0xa1d244003a05,0xec1040593016242,0x49ee00c0a488a40a,0x4110a5d8041240a0]:=by decide +kernel
theorem a36:Q 288 [0x5145,0x203c514587d05900,0xe28a28b68a0b7451,0x611406edb682c575,0xd00053e05073004c,0x60028740740a4401,0xd02d2887407602c4,0x3417298290000680,0x208ca0000800efc0,0x74039802610d4150,0x50041b5c20cb0b5,0x4001220000040200,0x28020348ed001452,0x8148208ad912269,0x1b3e244474410465,0xc10128f624340b40,0x680240000201003,0x9802530000d007f7,0x6806c1fbc7e7928,0x28740007c71001f,0xdc5077c3a1e60590,0x8ffe3b8030281040,0x253cb55e00edc000,0x7f7028107df800a0,0xe6001131001efc0b,0x7b70738680c0b4b,0xe30e039cb55e0898]:=by decide +kernel
theorem a37:Q 296 [0x40f8912000040b8,0x400a10a03a122693,0xda024404c8200075,0x1407401308ea0a8,0x40fa004082a8048,0x4b0416400205c32,0xe6009a3a31ef0e8,0x74000111d168143a,0x1d02cb70ec0821a2,0xd80c742208ec5a92,0x150a2a494090a854,0x28a407a494085428,0xa934851526a14006,0x1142a154295089cd,0x2880c15d242a4928,0x12150a8515269250,0x242a85001842a145,0x49a8522acec22734,0xa202d5f42a150a2a,0x4d0a8542a852b016,0x85490a2a42a50a88,0x5492480492012880,0x49215242a4aa4eaa,0x42492492f5240149,0x2508388003a82140,0x42a02a480080a208,0x120403a122492402]:=by decide +kernel
theorem a38:Q 304 [0x74,0x1dfa0280730002,0x4750540080a0410,0xd4804004b0416408,0x3f02874039802680,0xa1d0e8141443b19,0x180e80e822321d0,0x20820300200041b8,0x14105e009a3a1502,0x874000110d168743,0xa1d02c470ec0a447,0x45b018e8441098b4,0x40806400c8000,0x26400024c0b4196,0x106585b034034006,0xc0de8150c8640340,0x34100013104e196c,0x810406c060041098,0x340340134342a190,0xc80680682000260f,0x364036686844d65c,0x61a110426084c03,0x4012200500500004,0x1d10d0009302d0,0x400740398026803a,0xea4c00011190180e,0x80e820082080c008]:=by decide +kernel
theorem a39:Q 312 [0x824cc4e,0x40880aa494b023b8,0xa1c08ef282020820,0x86582a6072044072,0x899290314381217e,0xe678c32587010410,0x4104109822d5fdb1,0xcf956190bf81c0e,0x477b2b9d0690703,0x8109ea45a5d05dca,0x828e1d8213341a69,0xd49ee90410410426,0x800857400982053,0x10140740024c0b1,0xd41e6804804b041,0x64010ae00124480a,0x3a0002109e10004,0x804a605a5800281,0x41cc0134740140a0,0x882d028140a05,0x88e545ae810416c0,0x63a01168740213c0,0x398026961a1501d0,0x1d01d044342a03a1,0xd00e1d8b5d020868,0x441061a110426084,0xe49a69440200e482,0x1b241b023b004211,0xe082106f04008041]:=by decide +kernel
theorem a40:Q 320 [0x200240009008214,0x227d02000828088,0x6a0f3050008a7028,0x227c01340050e800,0xc110d0050e8740,0xb11c3b8680c08208,0xc74020040500897,0x208ea000223d014,0x3b308ea0aa008,0x77021a900960a059,0x21c880223d01,0x40040843f8403a00,0x10d40042a9816944,0x112e020100443a0,0x2800810e682a8021,0xbc0021a900960140,0xb200111e05044380,0x268e802875d0f5c0,0x110162d028743a,0x590e1d854502086,0x880b060441098001,0xfe01cc0134742a0,0x3a00008868b40a00,0x162382a28104345a,0xeb2e031d08821303,0xb0010ee010de0066,0x6803ae87ae000c90,0xc021d8c80c074111,0x90e810410160c008]:=by decide +kernel
theorem a41:Q 328 [0x11ae0507300,0x4d00143a03a00221,0xa00a1d0e816221d8,0x680c0821a2030020,0x467a0062105404,0x501d00e6000ecc2,0x1a83cd004578021a,0x82140485ef0832c2,0x5004678024480a0,0x3a0118e0422dc201,0xd000868428090348,0xed2080028141cc01,0x34740140aea4c000,0x110162d028140a05,0x88e545ae810416c0,0x63a0116918ea2735,0x20aa440452e934d2,0xada694a9891a6922,0xfc404d34b2e4a692,0x49a49a4f748b4004,0x5b8073004c61a150,0x1d000a44342a1d0e,0x8744a45e716ba041,0xd08bad394c34234,0x9ec5a0022bc03980,0x263007454980e8a0,0xa43b190180ed223,0xa1d02081d94c1480,0x6c89000201042,0x80eac08ed2020302]:=by decide +kernel
theorem a42:Q 336 [0x1,0xa08ff3991ee00661,0x1cfa02c0143a050e,0x8798164389171d92,0x1f00605000044640,0x104101801000a08e,0xf004d0000021d8c8,0xc074075d241e605,0xc0e8104101801008,0xffa191ee05047780,0x26800a0e608df028,0x28839c640601cc02,0x1bc111907302d2f9,0xa080c008908e7520,0xc22912914223b049,0x4904100042380e8,0x1e6000404008020,0x120000000011be00,0xf302c0600003486,0x50eba1eb9220000,0xa1d82080b2602c48,0x493dc01814900012,0x24000804280e84b0,0x27b4808204000ea0,0x280e802011d41501,0x24024025820b2]:=by decide +kernel
theorem a43:Q 344 [0x681,0x465201d119410a0,0x3a0052605a400132,0x10592150a851526,0x8542a1522958282d,0xa8548549250542a,0x4924024940944024,0x8542a49415249240,0x63d42a150a8550a,0x547a734854a04a20,0x40740a0039802680,0xa1d0e8141443a00,0x88680c082080c0,0x8000640398823a8,0x3bf01d0009302,0xc435054008002608,0x2c80004880001021,0xa03a00000024c0b4,0x1001d01e6009a000,0x44640603a03b30,0xb5d0208203002003,0x400286240000408c,0x80e80009302e0000]:=by decide +kernel
theorem a44:Q 352 [0x124e,0x36123fa4a15028,0x74000110d0050e87,0x98164389471d8c6e,0x1514082080c00865,0x807300126e002020,0x2810435008009608,0x2c80049b8141cc01,0x34d42a050f300004,0x4343cc0a0e61e605,0x88eb18104343ce03,0x2da708821316af84,0x3a120004800f,0x3403cc2150200502,0x8c0447504414012,0x7e0024dc00080208,0x6a0100129892f082,0xc90a2a4d242a4854,0x8a8280d0a90a9249,0x24920124a04a2000,0x3980092700100202,0x88276d0080096010,0x5949091f80290491,0x20508ec020044868]:=by decide +kernel
theorem a45:Q 360 [0x18604b7acae04b3e,0xc0eb02bb2da68b4d,0x112be0a530c2e4ab,0x82cbdb629e924253,0xe498110d9241249b,0x23b105820101924,0x9099a59a49260427,0xd01c0efc1693934,0xd34c4e9a324c0de9,0x499094f8276e4820,0x924c0882c8208200,0x44050a85428a9342,0xa150a914ac141692,0x152494150a924900,0x9250251000127e01,0xcc0008080a0410d4,0x20025820b200127,0xe05073004d1d0a81,0x43a0000e868b43a1,0xd0e816238760411d,0x16c063a1104262d0,0xd02086a00008002,0x60009302d05420b2]:=by decide +kernel
theorem a46:Q 368 [0x12131eb4,0x8204d482052240c5,0x884c3cd04104008,0x90d02d5f9063f526,0x12290450c8903041,0x20064340003af343,0xa7028261c0134b1d,0xe8143a00008803a,0x2a4c3a1d02c470ee,0x1a03020868041801,0x9800077e0504b78,0x21ba0540a1d0000,0x74340143a1d02c47,0x2c7631b85450208,0x20300368b4004bf8,0x141cc01341d8540a,0x1d000044345a050e,0x8740b11c3b026868,0xb6031d0882131680,0x977028259c000e8,0x3b0a8143a0000e86,0x8b43a1d0e8162381,0x63b18bc0823a2d80,0xc7422084edb61c5b,0x8604bf8c0977c0c0,0xaeda031699620a53,0x4b16c10018690fbe,0xb1187c165e20b2c1]:=by decide +kernel
theorem a47:Q 376 [0x1df,0x8141cc01340a8143,0xa00008868028743a,0x588e1d854502082,0x302208b4004d781,0x41cc0134742a050e,0x8000221a2d028743,0xa0588e1d80ecd0d1,0x6c063a1104260760,0x4d7807400004cb,0x8026882a800804a6,0x269d20800680437a,0x4a00000218221a00,0x313133e1514036,0x820300202600073,0x4050709aa0a804cb,0xa0304154004804b0,0x82ca49098f92698,0x409a9045225811dc,0x50881d785040200c,0xb920924c0e10d180,0x8c881380400890d1,0x24921334c1b92625,0xf2604266e83778c7,0xe1d3c09a3269a684,0x93a33a13037a581b]:=by decide +kernel
theorem a48:Q 384 [0x4f3814084a,0xbcd42a0516978005,0xcce21a2d5f04ef81,0x45a5e293ae2d2f83,0x7fc4c65f273c9c79,0xa8465ccf0d180fda,0x5f727dccfa8b93f2,0x1b68b6134089bfd8,0x66f4c3052986571b,0x3ac0cbb99c104f4,0xf6db5c000efc0a0e,0x6009827e81502874,0x110d0050e8740,0xb21c3b0a8a04105b,0x180116800410002,0x44804025328d2400,0x9120004004280f30,0x8558126dd2024062,0x8a0100120004804,0xf1e10a81000502,0x8088734110524854,0x2a152494152150a9,0x249008542a150a91,0x4ac1416925025054,0x4000120004000f,0x309020040022040a]:=by decide +kernel
theorem a49:Q 392 [0x299d01,0x4004087341500209,0x9009601059000a,0x2f104d5000040013,0x498a5f4150105,0x90295c004cbc263f,0x4253c2a050527800,0x221a00a07f703c7,0x816438a4728fca37,0xa8a013cf340cb80,0xc008658004c26a01,0x45e1055008009601,0x592150a8542a452,0xb05289d249282a15,0x2492012152812880,0x4924a048542a1452,0x87d24a0485149d75,0xa00308a150a2942,0xea148aa507844e69,0x44060ae001fdc0a0,0x4257e6a00a0e6001,0x13100281c0b09ff6,0x18cdf0d0181697c6,0x1c341ce087f044c0,0x40001200001004fb,0x84284280079f0854,0x33393df84d504400,0x832e086e26a8224a]:=by decide +kernel
theorem a50:Q 400 [0x6,0x800d81bd0d940000,0x440001314c2a281,0x410180108542a15,0xa914ac141692152,0x494150a924900925,0x2510028a283be28,0xa2c2a82c51451454,0x4501ba28b0aa0376,0x1441629a7b92144f,0x24c0c14072484cc0,0x398071d934d300e3,0xb89d302e0a4c3de0,0x1927b00091200000,0x2140398428025b84,0x892a3ca874808200,0x14ff34419680025,0xb8141cc01318e802,0x8740029100745498,0x743a0596d23b8680,0xc0821a1d94c14800,0x14fe05005a5e2631,0xd0a8143a00148868,0xb43a050e8a930ecb,0x691a3c3a29a63a11,0x821a2d76e4fa4f62,0xe4f000295d0c1055,0x4778021a901402,0x9dc00014df26c3dc,0x435079a012c020b2]:=by decide +kernel
theorem a51:Q 408 [0x49b0520,0x8a45811d85040006,0x58c377edb021380c,0xc36d36057b8c0aef,0xc0c0a95cf483b023,0xb9899b6d997242b7,0xe12523cd099fc139,0x69bc90f701781d31,0x4f092b5e62b3e69,0x69b92563823bc55f,0xc1dcb4dc92fc4924,0xedb60ebc261d3e54,0xa8f28ff03811d9ba,0x5076573a0d20e047,0x78160ea4762a4f3a,0x8edd2adf2a09b85,0x69a450fc0ba6904,0x7608ec10411d823b,0x1dca35b8d2f2950e,0x51ba8c9b7269c764,0x9782c167b1d8ec16,0x3b05955e55382c76,0x54f82c7728ecf67b,0x3d8ec76851526854,0x28a0f3a150a8548a,0x15242a48548a8280,0xd24920124a04a200,0x54b8141cc01347,0x42a050e8000221a2,0xd028743a0588e1d8,0x134345b018e84410,0x981d800152e00984,0x28bc013086a0a,0xa0100129a54820b2]:=by decide +kernel
theorem a52:Q 416 [0x12201d11,0x9402531ed2000059,0x7c98b27419680004,0x880001021a007400,0x24c0b41020fc0,0xa1d00a4f004d0014,0x3a1d028288763203,0x280e80e822321d0,0x2082030020091200,0x58f80050912573,0x958e80900058bc07,0x161e832d00048800,0x104000a040691d,0xa010004b70283980,0x2625f8c0050e8005,0x2200e816421d8030,0x281040eca60a4012,0x2000058380007660,0x4abf400930257fa0,0x8a001a0091008000,0x4d02003aa61da402]:=by decide +kernel
theorem a53:Q 424 [0x1df81414ce009a3a,0x1502874000110d16,0x8143a1d02c470ec2,0xa28104345b018e84,0x41098b40059f8141,0xcc0134742a050e80,0x221a2d028743a0,0x588e1d8104345b01,0x8e84410981d87402,0xcdc0a0e6009a3a15,0x2874000110d1681,0x43a1d02c470ec2a2,0x8104345b018e8441,0x98b648539262989,0x24824920241d0907,0x412d372499248639,0x947929252fcd302,0xe5a6f2405c05e074,0xc0b8ec05c05920b9,0x817302e3249ec11d,0xe1dc05e2493d927b,0xc0bc0b01d00077e0,0x1cc0008080a0410d,0x4020025820b20002,0x95c48900e810d405,0x83f00005a7c98b,0x478832d0094c3b49,0x59f800102166e0,0x24480402534a92]:=by decide +kernel
theorem a54:Q 432 [0x2492431920e9,0x8070594d7249812d,0x9f4d2c16535c92e9,0xa4ba582ca6bc4e92,0x924a492497a90a94,0x4924924924924925,0xa142492491ca149,0x250a17285250a174,0x50a4494569522854,0x2a49249048514d68,0x5428a5afa1524928,0x924a22d5d2881b77,0xd24924a148a41249,0x28516ae94092f50a,0xbd4a15ea5013efa0,0x83f02800a77004d1,0xd0050e8143a1d02c,0x470ee32030000446,0x4010464406004000,0x2d3c0a0a6f12474,0x4200740a0491d108,0x143ae920e060ec21,0x82ee77168143b158,0xb8210c5b8a60172,0x490b4790e387bcd3,0x2e00e480b80bc66,0x98171d90c05e274c,0x538ee3ee32bc3b90,0xec7151e32bc0bc53]:=by decide +kernel
theorem a55:Q 440 [0x124924a482c7d31f,0xcc77c4c6f319f131,0x7e18af8989e4e388,0x24e3883893ec2406,0xb1171c66292492f5,0x22924885ea311d20,0xda30fd248c37c4c2,0xf309d24955eaf57a,0xbdc7d657a9638820,0x924920920a24fa0a,0x24b20a21b307cc17,0x303c904904c07243,0x6097fe4ca097ee1b,0x2fbc9c710492490d,0x921b26524364fbef,0xa5f3fa8fa8fa897b,0xeca25eb979e5e397,0x7e130d976e5d786c,0xba72e7fdf7df7df4,0x361b9249099a601c,0x16535c926074d2c1,0x6535c981d3d01e27,0x4d2c149849249282,0xc7dc4b97c4b8f2e1,0xf18b1f49c7104958,0xfa4e38824ac7dc49,0x1c4902092492092,0xa248249a0aa1bdd,0xe25bf92092096ee4,0x86c12650550deec9,0xc71049c7d0d96de4,0x924924ca4a24fbe8,0xa28a28a2a2a80d51,0x45145855955145f4,0x594535c28ca886fd]:=by decide +kernel
theorem a56:Q 448 [0x20828204,0x5c4c7724125036ef,0xe04ce706440aa62f,0x825ffc40ab125249,0x2120e98070594d72,0x4981b95f4934d25d,0x2c16535e274d2c14,0x9808208382055c4b,0x97241270266f8248,0x6c1c4cd724127026,0x5f824a208249a617,0x825d382815414814,0xaa152a9549248242,0xa150a9548a541543,0x7bb42af5199e914a,0xa452a0aa6a552481,0x315cbf748140a041,0x2492412410992092,0x682a86f778998e48,0x248265f921b049c7,0x1049c4c270d973e4,0x86f1f437bb249249,0x24364a24a21b5554,0x51455455355f4cb7,0x4554550d995eafbe,0xfaa86cc4f2fbd144,0x36886d1049416228,0x24e2653e3163ee38,0x993e0938c265588b,0x892b1f62c45c7198,0xca9244938992e163,0xe264792643e3963,0xee3163ee58fb8938,0xe4912b1f7132ac7d]:=by decide +kernel
theorem a57:Q 456 [0x4,0x1249241241449071,0x361c904904d47243,0x6093282a86f764e3,0x8824e3e86cbd7265,0xc7d0deec92492499,0x4944947d14514514,0x5445945145145455,0x94514585597d307d,0x1465143689248389,0xb3e82c45249347f1,0x345cd078b1f71c56,0x21b8b1149049c415,0x1938e26cbc26558f,0xb12409b1e82361c5,0x249c4135fc90d98e,0xf0995172e29249a1,0xe67fc466b999e8c6,0xf30fe22e3c589224,0x124d774112283812,0x6225124d6f44977f,0x1122931124926b39,0x24c26544a2902083,0x820550710d820926,0xaf820921b0710490,0x410502a991f9025d,0xb8281541041481d8,0xd57d81353c1c0e07,0x1a8e69f9a6f8134b,0xf02693eb77cd1f34,0x5cd0f070267be339,0xc1b95f197e0994e0,0x98ce61b980e5d782,0x5c396ee082096ce0,0x82092492092084c9,0x4364821b341ccff,0x24124133dc905544,0x9c71049c7d0d99de,0x4e21b24924924944,0x92510d92486c37bb]:=by decide +kernel
theorem a58:Q 464 [0x92490c64cd30,0xe0b24981d34b059,0x25d349713199499a,0x5251145145145455,0x1aa28a28b0ab2aa,0x28be8b28a6b85195,0x90da292492150a29,0xb5e90485490a9442,0xa48542a510a8542a,0x8544a148c950a4a0,0x2844024400014,0x1a040632032050c8,0xc4121b1ec9498cca,0x486c49248632669a,0x4926074d24974d25,0xd25261334a4e26c7,0x9209281355c12436,0x82486d0228209b4,0xe0a042045c0c40aa,0x812f9e204589204d,0x8f249c412492490d,0xa245369c9c512884,0x48a49a9e4c44a289,0x46224589248d5749,0x2491492452452441,0x452292482681c134,0x924512f7c2452041]:=by decide +kernel
theorem a59:Q 472 [0x6608192c,0x650c10490dc074a,0x8157104904140aa6,0xdf820a0550502082,0x96cea491052484c,0x648a086dbc51552,0x29249099a601c165,0x35c926074934d25d,0x2c16535e2741499a,0x52519240a49303a4,0x74c0392282a9121,0x50a8549249048542,0xa150aa14ac950a92,0x1524ac01a4928854,0xa20549218e4c669a,0x492598dbfd34c669,0x2e9a4ba592e334b8,0xc924863266980705,0x924c0e86dbe960b2,0x4b8cc4c665243734,0xa4fb24921334c038,0x2c926074d2c16497,0x4d00789d099a5251]:=by decide +kernel
theorem a60:Q 480 [0x124924a1495092a9,0x2aa10554bd495495,0x40a552f52057a0a5,0x412d9c142a152492,0x48242a150a29b9e8,0x550a564a8542a428,0xa942a21524a21528,0x81524921334305d2,0x49303a182e0dc934,0xd0c1718e4b89d0c1,0x74b094622486e215,0x248542a49049242a,0x48c48542a49442a1,0x50aa148c950aa151,0x1292497a91492092,0x42a452489057a854,0x9227d0d9b8ebd50c,0x24924fa810492490,0x4904944124d045c7,0xe6482482486c1265,0x55271c41271f436,0x6e3932e2286cd649,0x24928932928924a2,0x486c946490c60cd0,0xc7276e40618f4c03,0x926da69a6863d0c6,0xcc630648149a693,0x4aa0b24524505522]:=by decide +kernel
theorem a61:Q 488 [0x42,0xa15249248242a154,0x291928352428a940,0x924940084d249249,0x2850a12492f437a2,0x492850a92850ba12,0x1b5a5d2a451c9e92,0x492412391fd38fd0,0xa8e3714e2f488271,0x386ce1f45aba385d,0x24bd0d838e07491b,0xde97a810412edcc0,0x72ebd492484cd300,0xe0b29ae493032fb7,0x964c66274674b052,0x43734a4fa0507078,0x6400002200c8140a,0xd04360b57185b80,0x26381e5f6f2806ef,0x880c36dc025ff849,0x2492457a91f4dff0,0x91bee9248def50a3,0x79f1377d242faa14,0xa15ee38e3eaf71f4,0x365b7af451451451,0x5116514514516154,0x3628a2c22ca29ae1,0x46514368a49250c2,0x6eba494212492a90,0xb0e494292594292a,0x8a42c26e7e4892b6]:=by decide +kernel
theorem a62:Q 496 [0x24924928523,0xe9d1e123a1d24928,0x51cffa2490a92857,0xba63eade80d7a854,0x2a150abd4727c951,0xc1e8515215215208,0xe6f42a4928124928,0x12f9d2492491f42,0x49249428e7724149,0x25ea15250af49249,0xf50657a854727af5,0xa8548c46535a452,0x49149148fa122924,0x9409245250028a25,0xefa42a383d7a8542,0xa457a9148e6f5ea4,0x924622034924a049,0x24a0051490a90a85,0x428a6b492090a2a1,0x52470bc185ba42a3,0x7dd2150aa15ec943,0x294060b979e90a85,0x492492090a855ea1,0x50a2a49409249406,0x7978e9249242a14,0x5399d2090a90a2a5,0x248542a4a150285,0x1cbf25072b925dfa]:=by decide +kernel
theorem a63:Q 504 [0x4,0x2a150a92492090a8,0x542a15228592a150,0xa92495803492500a,0x9440a48548542a14,0x535a490490a2a152,0x475bc02a150a29ad,0x2151d0ea2150a855,0xa564a194a031fcc,0x4748542a49249048,0x542af50a85492512,0x49442a5118ee9248,0x542a14535a490490,0xa924757c090abd48,0x542a857b006194a0,0xc43690a854924920,0x90a29ad0a8542af5,0xb05950a85152494,0x924940637987e92,0x4924bd4854bd4854,0x854b1f52475ba48e,0xaf491d4e92474fa4,0x92412319cc374824,0xca42802842a18,0xa005401d4e224901,0x80c5f492492152,0x285f4d612f52491d,0x3ea1474be292485f,0x54285f4d78af5429,0x42bdc56285c436bd]:=by decide +kernel
theorem a64:Q 512 [0x49249250,0xa14252a49250a174,0x492f54285f4d7bd5,0xea4a142e8bd48e3e,0xa490a85492482485,0x49256242a150a855,0xa564a95490aa215,0x288148542a492490,0x48514ec742c16535,0xa150a924a2492885,0x4a205492484cd300,0xe0b24981d2cd2c16,0x4c6682ca6bd2c165,0x35e274d2c1498292,0x1b88c90ebf0a48a4,0x434589d269541620,0x6040c96032e57041,0x243701d2a82e2092,0x82815500414082a,0x48149213019a2122,0x8a49242669807059,0x4d724981d24d3401,0xe274d2c1499a5251]:=by decide +kernel
theorem a65:Q 520 [0x92490a90a90a,0x92152c7d492a92f5,0x2491dbe814924bd3,0x6fcca7492497a942,0x85f4d612f52491db,0xea142e29248550a1,0x715ea5ea850b8ac4,0xc9f58cabd9249099,0xa1980705924c0e9a,0x582c9a682cba582c,0xa6bc4e82e960a4cd,0x2c44514514517d16,0x5145358a28be9dae,0x7678a28b0fb2fa74,0x7fbeca2992fea492,0x3b5d285250a58fa9,0x2f52491492492323,0xc148542a49249048,0x514d68542a157a95,0x92a150a2a4942a21,0x524a239fd288c875,0xa63b3c2d0ed10936,0x5bdd1658e5b6d2ad,0xea49242a50a4924a,0x148549242a0944a4]:=by decide +kernel
theorem a66:Q 528 [0xa28a28,0xa2fa880d11451458,0x4ef794eef145f459,0x4535c3ecac86ccef,0xf50a8542a1522854,0x2a4924824924a249,0x288e0f4a20524924,0x2a150a9049242a15,0xa94490a8542a510,0xaa1510aa148c950a,0x4a4aa492492092aa,0xeed25525502a9a97,0xa924aa2924813a9c,0xe074aa0502673a90,0x48282c921324000,0x825f6f043bbe2881,0x512150a924924121,0x50a8542a852b2542,0xa15215251249442a,0x5102800000281491,0x140b018c801,0x902815935c10d0c8,0x140b098c827d0892,0x1b085485428a773a,0x49241242a42a4ac9,0x52150a8542a852b2,0x542a49442a85440a]:=by decide +kernel
theorem a67:Q 536 [0x492133492481,0x416212282a8818a4,0x9242669249818280,0xe4d34974b0594d78,0x9d05d2c1490dcd29,0x288a28a28a2a22ca,0x28a28a2c2aca28a2,0xc22ca29ae1465143,0x68c9243c5c282c90,0xeff526914164c0e1,0x199a5505511a0f14,0x814164d349149141,0x54467fc5243c3c28,0x2c910924505ca282,0xe27282cd2a829310,0x3020550606e030f0,0x704124370eff0494,0x1050277b8281408,0x267b820dcaea4924,0x26698070594d7249,0x818680e4d349713a,0x33a582921b9a527d]:=by decide +kernel
theorem a68:Q 544 [0xa28a28a2,0x9f1e88a031451451,0x6154f0714516116e,0x5714e2f851a18a6a,0xfa20829040aa0e21,0xb04124f870502a9e,0x7e0920a0550502a8,0x281389c1409efe08,0x2814082693a04133,0x7d2552a92492412a,0x95f776954aa27bba,0x551e6e924aa20a55,0x248147b7a5502813,0x49d0209249209209,0x2882a92682286cd6,0x7af9e4e482482486,0xc154d2650550deec,0x9c710490de3e86ce,0x1f265c450d9ac924,0x90d928932928921b,0x25124364a2aaa8a2,0x8aa8aa6abbb3d5cf,0x1f4554550daa657a,0x3efaa86fd3d9d144,0x36886d1492492552,0x15242a47af9eae92,0x4923bfd24924813d,0x3d1a3e9248a5ea49,0x4bd42a3d1d1e7e7,0x9ba4bd5eac51d5e9,0x2456389e5ebd58ac,0x4d17492490a90a92,0x589ba05242a48548,0xf273c7d249248d0f]:=by decide +kernel
theorem a69:Q 552 [0x1249249428,0x5c92492454285c8a,0x49250a17495250a1,0x7448a44945214535,0xa150a29f8e8582ca,0x6b42a490a90a9042,0xa4925124944727a5,0x1026aba491485495,0x49240a490a92490a,0x9215225149229248,0xd4f492491f7e90a9,0xa963ea4bd497a92,0x49240a49205234fd,0x2a854923edd24824,0xa8a7cfa5415437bb,0x42af524954414aa4,0x9028faf4aa050269,0xba145145358a2a22,0x80c51451454550d8,0xa28b0ab2fa7d3a28,0xca286d14aa152492,0x552092a29f3e8505,0x53e1cf7742a3d1d2,0x4954414aa49028e3,0x74aa0502697a4924,0x2a150a8514f97482,0x490a8542a152890a,0x8542a15288550a16,0x50d0aa148c950a4a]:=by decide +kernel
theorem a70:Q 560 [0x492484cd0cc0382c,0x926074174b05934d,0x5974b0594d789d0,0x5d2c1490dcd2c450,0xa8542a150a8548a1,0x64a8542a150a8542,0xa15228500342a492,0x51249442a85440a4,0x92492892428a9449,0x2150a9442a8544a1,0x48ca1a149428a28a,0x28a88a7e78a28a28,0xb0aa7878a28b08a7,0x5f8a733c26eba343,0x14d7745242a15249,0x2090a8542a492890,0xa855ea164a8542a4,0xa21542a235bd2492,0x450a924124854aa4,0x9544a42a15248947,0x2fa445373d22486d,0xa95451289359d24,0x9248542a41249215,0xa9415248542a501,0xcae8542a45415245,0xa489249099a601c,0x1649303a0ba582c9,0xa692e960b29af13a,0xba582921b9a5251]:=by decide +kernel
theorem a71:Q 568 [0x51451451,0x5116514514516154,0xf1714516116514d7,0xa328a6cfa200068,0x140a0622000d0281,0x4087a79e5f190050,0x2b26b01992886864,0xa05c7d0acc63231,0x365c2150abd42c16,0x535a15249248242a,0x4928924a215288d8,0xf492492494290a4a,0x4924924124924854,0x2a412490a8542a51,0x242a150a9442a854,0x4a148c950a4a4924,0x9217249249249449,0x24924a14284bd492,0x589ba850b92490aa,0x142e5ea4a142e58a,0xd2af644149a282c8,0xa25058a0aa235fe2]:=by decide +kernel
theorem a72:Q 576 [0x10a29fae924,0x28a92162428a9215,0x28854924a2492885,0x50a9db40a4aa152a,0x92492090a8542a55,0x22950436855ea492,0x2814aa49028e7748,0x140a48542a152492,0x92150a92562150a,0x8542a15429592a15,0x24a2152881524921,0x334165c0382ca6b9,0x24c0e966960b269a,0xb29af4b0594d789,0xd2cd2c14982921b8,0x8a150a8549249042,0xa150a8542a450b25,0x42a4924ac01a4928,0x854a2050a28a28a2,0xa2a80d1145145855,0x945145f4594535c2,0x8ca286fd485150a8,0x514d692494492494,0x42a150a8542a852b,0x2542a49442a51029,0xa29ad249242c165,0x48515242a42a4924,0x94492511cde9440a]:=by decide +kernel
theorem a73:Q 584 [0x9248a150a,0x9253d492150a9250,0x2150be9ad24a7abd,0x42a157a954a027d4,0x90a2a150a29ad249,0x2092150a92562150,0xa8542a15429592a1,0x524a215288149249,0x242c29142fa6b097,0xa9249428fdfc5249,0xaa142e2bd50a50a,0xf7158ac436bd9249,0x99a0b80705924c0,0xe966960b269a0a03,0xd2c16535e274b34b,0x52622486e228514,0xd690a2a492162428,0xa9215288542a4928,0x924a215288da7485,0x42a152490a904854,0x2a150aa14ac950a9,0x215251249442a510,0x29214542a1453f5d,0x2492090a921542a2,0x150a8542a1542959,0x2a1524a21542a205,0x492484cd05c0382c,0x926074174b05934d,0x2c974b0594d789d0,0x5d2c1490dc243711]:=by decide +kernel
theorem a74:Q 592 [0x125,0x692232000206c3a,0xe03000cc94330151,0x8f7d928649260f49,0xdfb24921334305d,0x249303a582e0dc93,0x4d2c174f65b6fc92,0x74b05d09f6231145,0x200fef08075a0a45,0x801006800fe7010,0x41f616563490a854,0x2a49250548542a49,0x250548542a150a91,0x42a4940ca5102924,0x9214542a1453f5d2,0x9248542a1528924,0x2a15288550a89429,0x192a14952484c505,0x9245050a0aa29228,0x2a88105492484cd0,0x59700e0b29ae4930,0x3a0ba582c9a6964b,0xa582ca6bc4e82e96,0xa486e121b88a150,0xa85490a92412150a,0x8542a850b2542a15,0x2494492510a9440a]:=by decide +kernel
theorem a75:Q 600 [0x214e0a13e90075,0x82d6740fc2d96425,0xf6c847ec843a0ff8,0x1d342b4db68ac64e,0x9b5db206f9007db6,0x48641df2576419f2,0x5746d06fc0a0561b,0x6800c0ec084e0b49,0xb59c1c0ec084e605,0xeb45f5a2fb6d95ca,0xe419f2a484d05f41,0x5f04c10de5410de5,0x7604107038109e29,0x936b38381c084f02,0xc1249c084c9b8dc2,0x771b820821304260,0x84c109a4827924e2,0x4e2813e48e24ac7d,0x40a04104144a2514,0x11f52503f40dc5a2,0xe4dc6e0924e04927,0x4d44a209c8e472,0x5f826484d027043,0x78260a21b407f238,0xa68ec0820e072a08,0x4f2a13d33d017403,0xc1c0e401c1375a2e,0x13b8dc1249c08209,0xa084c0a1507ff854,0x1ac9fee050c8564b,0x9100000110d0a800,0x4d0d00b00910d089,0xad380c3422084c22,0x128240d806208292,0x5085992a9402040a]:=by decide +kernel
theorem a76:Q 608 [0x320d00910,0x11070681018c80,0xc864066023d6490d,0x8664a4c665247a00,0x140a48800005c,0xc0b018000c816081,0x992932502c949440,0xa292120110f40220,0xe8202e610b10010f,0xf080085a0042d020,0x50110d42d0502082,0x81c08050b7c0a11e,0x921bd302833e287,0xb920938143bf0381,0x541413c140be004f,0xff04180828924925,0x6231671427f1439d,0x87c646f1417c9c7,0x1049c71409e1328c,0x59271c50dfc41c71,0xf71c7d98e2810492,0x4904905124124360,0x9a1b42bf1435c904,0x90507f2436093282,0x83786d057271433f,0x1071409c365b7e28,0x6386f764924924ca,0x486c90dfa9249248,0xa44af5249242fd06,0xd0043692497bea03,0xe17a924492bdf499,0x4366b06814216e05,0x6b2857844320592,0xe540000044342a00,0x134345a0410d089b,0xa67c061a11042611]:=by decide +kernel
theorem a77:Q 616 [0x140a012210c001,0x1370281018c80c81,0x40820f59bb9c3205,0x92928884524c64c0,0xa923d4820113f402,0x26e10a1440008021,0x10b4080886a16c,0x815249003841249,0xb028978820b24111,0x1f10180c92486326,0x6966961b24981d34,0xb1127925c0c6658c,0xcbbbc4c665266949,0xdc9248632669a49,0x26074d24974d25d2,0x5c4c6658cca6b266,0x94948041dc214042,0x80893a0a20004001,0x3086a168c21a8216,0x8590142a111f0a83,0x593fdc0a1906c972,0xa00000221a150009,0xa1a0160410d089ad,0x380c3422084c2212,0x20110f0088ca00,0xb98428085981445,0xd200217db822080a]:=by decide +kernel
theorem a78:Q 624 [0xa0,0x5028141a29ac0a0d,0x14d605051cac3650,0x860e80002645,0xde1a003608683603,0xd068213041a0508,0xd78141aca34e050c,0x8164b9500000110d,0xa8004d0262d0208,0x6844d69c061a1104,0x26114a29119f525c,0xbe895a488cbc8309,0x4823b8111157820,0xec10644b2d918f5b,0x1461d60517f40cc8,0xbbcda6d34276d302,0xc9c4e3ded817b5a6,0xf920116f08501167,0x4022be8288008001,0x15713086a1680204,0x2d085a1640a40818,0x1276281289be4a92,0x89c95c8004107512,0x20924a588c6ed7c,0x502462c8059271c4,0x12762a318b38a549,0xc57b8acb11202092,0x4921b04d24124124,0x1c514f2513f04264,0x824824838b20a8c9,0xc5147c41c547e921,0xb25924c663249249]:=by decide +kernel
theorem a79:Q 632 [0x2400091b80024,0x5e01b10012270800,0x1010280886a168b8,0x2921921fc91d9217,0xd920f481c1c0c48f,0xfe1a624263047df6,0x42703ed1efc0e9a,0xe3746ff6db200f80,0x11e7001a023be04,0xc000800010308685,0x9248eb924e28e7e2,0x48c5953197244020,0x9349051c746fe236,0xe4da2e0484924924,0x844904264c362520,0x88d7cc0a31f04459,0xf08a4b97d6c959a5,0x850a412410060c9,0x304792490c6483a5,0x86ca8d3e924467e6,0x5187d2c457f4925,0xc41d2c6610e124c6,0x63d25249d2e965be,0x5e49248490749749,0x25cbf3028bfe9a49,0xe334d25c498d1d1,0x984d719449274ba5,0x9249099a182ca6bd,0x249303a582e9269a,0x582e92e274266965]:=by decide +kernel
theorem a80:Q 640 [0xcbad93,0x5934366ca6b2eb48,0xdcd0da40f2a3becb,0x2937caa366d6f35c,0xa1b9590db2000001,0x40a4880000245e05,0x80c17db8640640b8,0x89293251ec949f47,0xac921b005088141a,0xd6776086f230d94,0x2182200009a1,0xa003491018683410,0x989249099a188e66,0x2324981d2c499f06,0xe5b7f262ccd2c149,0x274b19d2c6490dfa,0x80fcf67bea450a85,0x48a47ddda44535a4,0x4144365b7a492492,0xa1249248ff839249,0x2041051488092f84,0x8842a00075811000,0x2043507d800041f,0x6020b2480495c009,0x2780c80681100003,0x420023de10b45c23,0x8e04c21a8221202e,0x920124700048fc08,0x800802400104807a]:=by decide +kernel
theorem a81:Q 648 [0x92,0xdf8da41e9120004a,0x4b5c9b8dd2c7c81b,0xa4967a271473d628,0x62ca98cb92a01049,0xa4824a58f12bf269,0x2024d24924f7212,0x4924921124109930,0xd488a6b48a47d35a,0x1522bd42c4406924,0x9251148a49250249,0x250028a0003404a1,0xc0980010c21a8002,0x4c95ba168b859064,0x140a000088024ae,0x99217928bedc32,0x509178164b92af4,0xa9d29f17dba52e02,0x3ae20305f6e0a05e,0xa1106b29478141,0xb0379186ca000002,0x200009a1a0d00910,0x1868042601a0d094,0x3834320d92e09800,0x8868540026868,0xd40366089ad380c3,0x422084c2200641a0,0x5088188843088493,0xc247e19093f81120,0xf8c8b6fc3219c51c,0xf0c86432ca4ef25c,0x7d98c647b8a04e3d]:=by decide +kernel
theorem a82:Q 656 [0x1249003841249b,0x297f88225ee2080,0x18249242669a586c,0x926074d2c75c92e0,0x610c071994d789d3,0x4b19266963290083,0xb842808501d60288,0x10004021a85a30,0x86a085a164120000,0x12ef0025bf100c84,0x280c84285315ea00,0x259e008044827801,0x9068140a062200c8,0x758640a048dc0190,0xcc94332510b36b78,0x643229ae4b8aa211,0x66306212012ef002,0x49e8064014088000,0x1a10012d7085a003,0x44085a04c21a8221,0x208e92012e708048,0xfd05100100480104,0x2d0b549009238428,0x3ac08800803401,0x86a168010481fa]:=by decide +kernel
theorem a83:Q 664 [0xd0284d1c0a,0xd6533f088640b25,0x5100000910d0a83,0x401132f98f78b408,0x21a1137367249868,0x449d4231266f5b55,0xb4997c848241a69d,0x7529009938428098,0xfa01d68288008034,0x13086a168102168,0x41f616a824001a20,0x1908508291429002,0x6a000b0005028000,0x2200c81400268c80,0xcb27fb814320592e,0x542a281191022cda,0xdf018011e8019068,0x220098b875800,0x4d006433250c80cc,0x67084580c0084820,0x1909501317414400,0x43040013086a0880,0x85a1649009878428,0x403ad05100100983,0x810d42d01042d0b2]:=by decide +kernel
theorem a84:Q 672 [0x2,0x4021404e7c21404e,0x5d051000271e1018,0x4350004c21a85a10,0xb6059049c3a6fe93,0x77480009589a535f,0xd4d24ebaa49b7a27,0x14d9d62b10523319,0x424498093490494d,0x7e026910124927b2,0x60249249d49261a4,0xc3625044d1e266f0,0x44c7f0925516c526,0xaf34a1269e101201,0xac89250a4924a148,0x559242a4924a2524,0x92498cd2c3654cff,0x492c9356f4b1d7a4,0x92ec4362e963309a,0xe33ee38e9633a633,0x4ba596dbf9249319,0xa182ca6bd24b24d5,0xbd2c174934674f65,0xb6ff1c74b0594d7a,0x6337bea150a8542a,0x44535a150a8548a5,0x6232a49249049249,0x409251148a50028a]:=by decide +kernel
theorem a85:Q 680 [0x900,0x3104100c842cc9,0x54800a0310c11c10,0x320d24400001,0x90eb80c003228643,0x229ae02151613049,0x490dc9422ceec900,0x140a48800003,0x20580c0033040cc2,0x60929288f5924014,0xa05028345358140,0xa0588e561b280000,0x880002686800d82,0x1a0d80c340213090,0x9d38428403ad051,0x10004c21a85a00,0x410b42c824000138,0x78804e7c21406500,0x8598af524dbc4000,0x916a00140a001888,0x6809cf814320089b,0xfc01964ff7028643,0x229ae4b8aa151432,0x20811677725c64a1,0x1c40019068006220,0x9cb834320089bbc,0x18a6ce1992864321,0x998884592e325188]:=by decide +kernel
theorem a86:Q 688 [0x900c8091f80ca0,0x2818800202c6c402,0x885b7e021624032,0x1d61900000880321,0x23f09df83410d875,0x809eb813275f3b72,0x809e7cc2dbf4a5e0,0x300212012f709248,0x44804802b0800c00,0x480005cc01734052,0x40405040090bede4,0x5125244a49012cc9,0xa550506282c11096,0xdfc49240278e9040,0x3ad0510000200410,0x41f61649040277e8,0xb9a02e610b10002,0x400085b0216c0,0x44350b41496c95d9,0x3b7d1b4ebf02818a,0x1da6c13db021384e,0x75c6fae37db6dae]:=by decide +kernel
theorem a87:Q 696 [0x2150a8,0x514d68542a152295,0x82ca924924124925,0x542a49406a51028,0x1a050a038141aca7,0xfe050c8164b95000,0x110d0a8004d0d1,0x6810434226b4e030,0xd088213088142213,0xf70683593fdc0a19,0x6c972200000221a,0x150009a1a2e97020,0x86844d69c061a110,0x426110003404a1c0,0x130002c21a80024c,0x9f7a16841f616419,0x50280002200009,0x93b7928543205173,0x2c9727ceaa7be15,0x140820479e030220,0xea00090400008c21,0xa0052284217db859,0x215214535a152492,0xb0501a4924904924,0x9249406a51028001,0x287001a04c000800,0x103086842d170b2]:=by decide +kernel
theorem a88:Q 704 [0x12d94afc95d94a75,0xa36a4fa050314316,0xda605e2427b02a4b,0xe50df03a605ea73e,0xf6db6bb2b95c1352,0x3d487ca921351fd4,0x77c8821bca821bca,0xe29abb0208381c08,0x4f2a1369a8cea0f8,0x381c09b81613b61c,0x1249c09a4a213698,0x2082682130426084,0xc251bd46e3796014,0x674cba69d68bea92,0x8be89c545744e2a2,0x7938ac414a238249,0x2092143f50de9249,0x249272a7049249b8,0xdc9249249c57c950,0xbd04a13c6d004ea4,0x507d534eb249045,0x1e4930221b249b0,0x2a0b882c8227ee20,0x60324921334d2c9,0x649302a07c340710,0x7794d7269a4ba4b8,0x9d19d090dcc486e4,0x924266966961b2a7,0xff249819db964970,0x31996332a51f89d1,0x9d2c6490dcd2921b]:=by decide +kernel
theorem a89:Q 712 [0xab3842842a080,0x75a0a45080680155,0xf021a85a0042d082,0xfb0b2d52aae8255,0x3e36811b52000503,0x4d3a84aa3c6d46d2,0x54fc025124d3a9d4,0xea90ca9be4aeca97,0xad1b549d02818a1c,0x151fd3053bf60427,0x5a4e074c0bd4e7d,0xedb6d70140a15170,0x28359543c221902c,0x972a000680088685,0x4002681316813434,0x226bec1061a11042,0x611486541f257653,0xfd68da9ee8140c50,0xe1b4c14ef181525e,0xb543fc0e9817a9c,0xfbdb6dae482014e7,0x405cc2140b9842c4,0x14df080002000,0x85b0096d3a16c04,0x4350b41405028535,0xc0a14cf75a98e051,0x7302c52ff2a00002,0x96e088e8b400268c,0xb168104398b51f77,0xdc065b4e2d07503b]:=by decide +kernel
theorem a90:Q 720 [0xd8,0x657df609ecaf7e07,0x332aef86981bb05,0x33f6042703cc9c0e,0x9b5579e3ef3ef6db,0x6b8900c6d28d8670,0x75c6c32a36ac6c3a,0xc98de2a3f88de2a2,0xbc6e378a89eb1c63,0x60a6ef5bc0c483ed,0xbf06f8f4aefd6ed5,0x750c58a10f8279d7,0xb031b070381d1b54,0x9d9543f2bae0a9ee,0xa73a98f8260a93e1,0xb51df3ae36ae7c6c,0x1c0e26e1b07275e0,0xab8eadfd6f2b6e90,0x7db7ead7828c3820,0x820a0fe0a492b4e9,0xa92b3e924902924,0x8a4854814524b249,0x6bffc1090219008b,0x98208b9a0550490d,0x8c41409208281041,0x45fc100829508106,0x240c960314bf0412,0x437310490490da04,0x1ada40db7e082814,0x9489f7c926565e6d,0x529158f522b0ea2a,0xfeabbad241241190,0x608ccc662cf224a1,0x853df4a185285285,0x555bd684cdf4a149,0x248250a50ad0a852,0x88e92ca14b247ff6]:=by decide +kernel
theorem a91:Q 728 [0x10a8542a152a29a,0xd0a8542a452b1595,0x24924a24924a18aa,0x49280d4a00554000,0x2bee00932b1e004,0x68024c9f7a168,0x4107d8596ab04b4c,0x1537182a0fb02a57,0xc08ec9dbad1b549d,0x2818a18945fc0e9,0x8c789d773edb6d70,0x140a000002232110,0x83b8142c5ecaa1e0,0x517302c972c4eaa7,0xbe111400268cb1e8,0x104a18bb9d21fbb9,0xc106633e3d075425,0xf50a3db6c13cb03a,0xbdf81c0ccac3ed36,0xc084e120c9817b2a,0x7d953edb6c57f61b,0x2582a2e30535f605,0x48f0a37a84e0ec08,0x3314e368140c50c5,0xb6db64fc13db02aa,0x78381c0e551d52fc,0xa9ff81529c36a43,0xe587d44f585c1c08,0x6f2c1f8a6a829c3a,0x66f814b7d2170518,0xf0410426084d08f0,0x412b03e55fc01812,0x8927a79f6affca75]:=by decide +kernel
theorem a92:Q 736 [0x90402c7e0202e7,0x1002002002168b8,0x102040280a050000,0x110041dc0a19028,0x640b25ca85450009,0xa0f4082036030220,0x84c0012026882a06,0x8820a450a4160683,0x4000004401906c0d,0xe09c941a00cc5c07,0x34001b3084580c00,0x8894181c228b64ac,0xd284285048003240,0x9c89412458e32693,0x4a2338421c8bdca6,0x942f428249249090,0x74b0dd24901c4dc3,0x7a48b1be074b1984,0x38713a58ce84cd2e,0x964924266860ba49,0x260437a49a6960ba,0x4b89d2c174266451]:=by decide +kernel
theorem a93:Q 744 [0x2816e6b639220000,0x80c000640b040917,0xcb97c98059293907,0xa2b5f8145242150a,0x8542a14535a150a8,0x548a560b2a492490,0x49249415249406a5,0x5408922cee94914,0x92252ee7262c4cd2,0xa82e892402d6e10a,0x10a10a100b57a0a2,0x1021a85a000,0x204750b42085b0,0x2c820805a9d0405c,0xc2162080080085b0,0x280896d3a168282d,0x3e050b4b8142d1eb,0x43acfe0517302c59,0xdf2a00000222cde2,0xd0009a32c5a04135,0x16a44efb88cb832d,0xa71683a81da4100b,0x3384280b2fa0a200,0x2000404021a85a02,0x16c0b5490281595d,0x64f409591f254944,0xe4a8201c3607000d,0x20bec108ab820821,0x3045b81041041d41]:=by decide +kernel
theorem a94:Q 752 [0x5,0xc1d56d2801a69a42,0x4100b7fa080b9842,0xc400400080010b60,0x50110d42d0525148,0xb7ba8b29a5095820,0x84c10082087b8202,0x4486c8684800b4b8,0xc41008502e610b,0x3255200450188220,0x8000002dbe01b010,0x2d1e10010010b60,0x50110d42f8705009,0x16870020000190,0x165f8220a8085019,0x858929165780000,0xc85abd6a759fc9,0x1000331701c06001,0x6ef0c85b9e021516,0x233e4c1252564f92,0x858fc9000002dbe0,0x808016d70820020,0xfb814c0ad9e85a0a]:=by decide +kernel
theorem a95:Q 760 [0x9010,0x400284f1006a0a12,0x91482d400172f00d,0x8b8f801010086,0xa1a80821685aa068,0x75800015b1005bfc,0x1b16f70eb92848fc,0x1a0091b800bb1e46,0xc422cbb5e0427c00,0x90005cd016080008,0x21228929129349a5,0x5059a592452252db,0xf8924800355c9d2e,0x3eb638e29242a42a,0x490a921525c5d249,0x240a4924805c3c21,0x5208075a0a200902,0x1a85a100821685aa]:=by decide +kernel
theorem a96:Q 768 [0xa1906,0xb2b9f818880014d0,0x246d45780321914d,0x603229ae4b885450,0xc8664b8a8e4a1166,0xdbf98c188000340a,0x564d60622000d02,0x46d44f800664a206,0x4321914d725c436a,0xdade3d666306200a,0x5028141a29ac0a0,0x502c472b0d940000,0x440001343401043,0x41b0186804261249,0x215242a4aa42a58a,0x492a924944749249,0x2841252068142e8e,0x506b2b9f8143205,0x92e540000044342a,0x134c7bc5a0410d,0x89ad380c34220de,0xfe110000172f0045,0xc9c008000d004c85,0xa02083ec2d500900,0x208822100eb41449,0x90456a05028000,0xb8388c8083b8142,0xe5ec9fee0517302c,0x9573754222834011,0x42f83d02083d491e,0xee7976bc1ea14fa8]:=by decide +kernel
theorem a97:Q 776 [0x854020ee10a0,0x21405d9d05100021,0x68000204350b7086,0xa085a164050885d7,0xc0a0d64ff7028640,0xb25c880000088685,0x40026868b4024434,0x226b4e030d088213,0x880000bab888003,0x86a000931ed0b42,0xfb0b2068342eae0,0x322609854d000001,0x134346a01b304,0x4d69c061a1104261,0x1019000a80a00008,0x20281344105228,0x520b0643ac320d0c,0x83410d83405d3c03,0x40041b0d94002680,0x36608a301801002,0x1401420174f41440,0x1a043500004107d8,0x590480017470146f,0x8804280c84285315,0xea42002688608eb5]:=by decide +kernel
theorem a98:Q 784 [0x12,0x1978fc95d97875a3,0x6bbfa0502b0da003,0x3b021382d241d30,0x2f539f7b6c050286,0x40a19028640b25c5,0x3570df0a8a000002,0x2054002681300410,0x226db7e0830d00a2,0x1101777003280a00,0x22ede0240083441,0x5228520b2d43ac3,0xac320d0c8364a0d0,0x34034134c701a0,0xe800366318451,0x41801442402eee8,0x64214075a0a2000,0x406085a0013086a0,0x8842d0b2068142ed,0xe01a050c89950a8a,0x221a1535a60,0x134345a0410d089,0xad380c3422084c23,0x4101c26944106c1,0x9004164822ebe200,0x41124921321b2c92,0x6074b34b1767925c,0xc2180e3329af13a,0x59a58c9319243719]:=by decide +kernel
theorem a99:Q 792 [0xbeb8017cf4050,0x11000901401a208,0x42c8a14848b05f1,0xc1a1906821b06c36,0x55efc1a02f5e0034,0x86083600009a000d,0x98422c31830c6010,0x900beba017cf0850,0x17c7414400017a70,0x80810b4002610d42,0xd085b02c80140141,0xacaf7e00164b82a2,0x8000008868540026,0x868b40821a1135a7,0x186844109844201,0x7b74100bd7a010b1,0xbd3800200042d0,0x8216c12d2f590290,0x80cc0af0e4ec5128,0x9c958a1c95ca0060,0x20820c249484c6b7,0x8a91b271c4184ca3,0x1649d8a8c9c57b8a,0x8a1c57b94c718082,0x49248209a63241c6,0xb64824824ca0aefe,0x4824e2bcfe20932e,0x2bcbe2a3f4924994,0x90d924924921b265]:=by decide +kernel
theorem a100:Q 800 [0x48060,0x5d00c84280eb4144,0xd080c10b4002,0x610d411085a16493,0x1e89c580758ac54,0xc65c95101049a482,0x4c5ffc9a44049249,0xee42492492490426,0x4c340142fee01a05,0xc89950a8a000002,0x21a150009a1a2d02,0x86844d69c061a11,0x426110805fbd040,0x3ad0510068002000,0x42d01042d0af7f41,0x2000062082085085,0x992a900140620882,0xd2192200000c,0x85f7e03000c86433,0x10a8b09824a486e,0x4a19242402fce10a,0x100befa0a2000080,0x2610d42d01042d0,0xb2028142f9e050c8,0x14320862dddf25ca,0x8545017b7000041b,0x2a0013416810434,0x1b0c60c318441098]:=by decide +kernel
theorem a101:Q 808 [0x1a0500506b2c1380,0x592e0a8a0000022,0x1a1535a600134345,0xa0410d089ad380c3,0x422084c221200006,0x2082142142997a90,0x2081020002b2012,0x2000321d6040600c,0x86453580cc042a28,0x6433250cc9422cee,0xe1301210a8542a15,0x2229ad0a8542a450,0xb1101a4924944524,0x9250249445229400,0xa2920181f0850807,0x5a0a200008002010,0xd42d01042d0b2028,0x14320506b27fb814,0x320862dddf250550,0xa8a02fde0d00120d,0x815068022aaf0d00,0x410226b4e130d048,0x440605c00ca0280c,0x78117f700240500,0x553e200d4142522,0x905a8758758641a4,0xb00e0d9283407581,0x400483600680246e,0xd84884584c048]:=by decide +kernel
theorem a102:Q 816 [0x10a100c1b,0xa0a2021a800184f8,0x85a1042d0b249248,0x592a42a485485158,0x474a1088a9249449,0x2510a9440a000044,0x202a0068820a45,0xa4160183f00d018,0x3700013000020435,0x7980004329f0821,0x68590643ac305e0d,0x4361d71d72b04e1,0xd61d7580eb017af0,0x440ba78004d00176,0x3cc2116030022490,0x9934aa0b34b24912,0x914894b6fe249248,0x20182f4101730858,0x80002f4e10002002,0x16c0a0221a85a0a0,0x10a1201d6a240000,0x8000085a1042d0b2]:=by decide +kernel
theorem a103:Q 824 [0x41249241,0x2414490493411436,0x6bc5717241241337,0xc90d824ca0aa1bdd,0x938e20938fa1b2db,0xc997114366b24924,0x9265251251f40480,0xa001344110850850,0x82914290004d1044,0x2c00a68000220018,0x7714d6001330de11,0x14002609c947a041,0x330183d054610a8,0x5428a6b42a14535a,0x150a8548a560a034,0x9249282a4924a0a8,0x549280d4a205075d,0x6000088000268190,0xc834320d92e09c94,0x320333084580c008,0x183f004c0000,0x126619d0b404104,0x1f616400008887a1,0xa82082914290002,0x1ea0160281420ee0,0x50c8145cc0b25cc2,0xfaac2b8f450e8000,0x44168004d05a041,0xe6125f80c1683a8]:=by decide +kernel
theorem a104:Q 832 [0x50,0x2862bc2a0d64ff70,0x88642b25ca800000,0x8868540026868058,0x13434226b4e030d0,0x88213088442a18a7,0xa8359623c0a1906,0x821bca800000e868,0x540026565e1a0160,0x410d089ad380c342,0x2084c109e03609e0,0xc578c18a7d81d725,0x26561c184a050314,0x316db12012486703,0x490c924e20829038,0x95c7c94abf824938,0x18498c125313e4a8,0x89249c13c6e625f0,0x4c109b2c47e09821,0x30dec0820e0714c1,0x9e2588707039577,0x7024b0fe4e24c68,0x82082084c1098213,0x42a42a1524920924,0x9285592a42a150a8,0x550a8554f7e4a854,0x928854a0055428a2,0x8a28a88a03145145,0x161565545161565f,0x4d70a32a21b44514,0x5145151559545145,0x1615556f955145f4,0x594535c28cac86d1]:=by decide +kernel
theorem a105:Q 840 [0x28a28a28a88a0,0x3145145151565145,0x14d70ab2b26b4519,0x450da3249218c99a,0x601c1649303a6960,0xb24ba692e960b29a,0xf13059499a525192,0x410030462fe60d89,0x24d815669443fbc4,0x8209773c1002b500,0x492484cd2c374924,0xc0e96316f8372497,0x2a3d2c66332db7e,0x493a58ce84fb198c,0xb29007f784280c5f,0xa018b70148a10020,0xd004c21a85a2042,0xd083ec2cb5522524,0xb24c0cc1b934c639,0x2212dbf892490a85,0x492492090a29ad0a,0x8542a452b05950a8,0x5492454150a92502,0x4ce9440a17e92012,0xa020ee12a0312e80,0x880014c21a80024c,0x9f7886a16842d0b2]:=by decide +kernel
theorem a106:Q 848 [0x341880,0xa05cc0366058d,0x740012280a088200,0x641a488c80000,0xb6f83603000c8643,0x3011eb325264a3d9,0x2921b1eb24842a15,0x249248242a150a85,0x50a564a85490a928,0x854928854a205240,0x214041dc214075a0,0xa200043086a00098,0x4350b42168590140,0xa18cf0283593fdc1,0xa1902c972a000002,0x21a150009a1a2d00,0xd9a1a1135a701868,0x441098440000633c,0x3840900b086a002,0x93318e90083ec20a,0xe40d0687583410de,0x9c3650000086088,0x2686800d98226,0xc061a0d042285485,0x42a492412490a92b,0x2548542a150aa14a,0xc950a92510a9440a]:=by decide +kernel
theorem a107:Q 856 [0x9249319a586cac,0x7be925926ade963a,0xf4925c436cc665b6,0xff1c74b19958efd3,0x19a596dbfdb28f1a,0x920e0718c1d98e7,0xcaebe31b070395b7,0x702ce51821bcc83,0x8b1bf886d9c65f41,0x41041054628a28a,0x28bea20344514516,0x156be54a5c517d16,0x1f6564365b7fa900,0x50107700d01d680,0x880010c21a800261,0xd42d085a1640000,0x40204b4410522450,0x16068343ac1a190,0x6c941b0d94000004,0x4000134001b30845,0x80c00842a42a1524,0x920921524959f928,0x42a150a8550a564a,0x54928854a006fff,0x524921334c0382c9,0x26074d2c164d20a0,0x3c4e9a5829334b11]:=by decide +kernel
theorem a108:Q 864 [0x3,0x100929022378c6f1,0x56abe219c1918e20,0x1c49c4378198ca0e,0x2bd27146224006b2,0x122000321d60406,0x198085450c8659,0x659e4a0a8d46caf8,0xf59ddc2602407587,0x58641a4b2ae0d928,0x34075835900906c0,0x6834012370006c24,0x228c260240001a19,0x6b2ca78188801a6,0x81236ae7c0032cb2,0x1f25c47ac86432cb,0x28f25c436a364fc7,0xacdb7f3183100d0e,0xb00002b6200c9b83,0x6325f1b575e4a123,0xf069a048dc09eb81,0x763c8d8bb1d27f88,0xa7c086b800000320,0xd2440000190eb80c,0x1966023d6613049,0x490d8f59dd92000c,0x83400c8371100649,0xc1a19016ef06c571,0xe0c591fc547250c8,0x659988f5992e28a3,0xc94338866ec764d6,0x4d5e7cd94d645cd6,0x590fbb1d63756fe5,0x4f3d90763fe56656,0x37d9d19d277433d9]:=by decide +kernel
theorem a109:Q 872 [0xc8,0xc8665c000111757,0x32ee04caf7c946,0xbe190b9785b7c1b,0x25ccc7b30ecbf8c1,0x7d1df0196f985dce,0x8f3c060dabc1d403,0x41a1906c0de09c36,0x5000001100004d0d,0x6806cc113603002,0x172f00d019770,0x4621c0080984350,0xd40086a107d85aa0,0x683432de0d0c8364,0xa0b0fe00001221a1,0x5001a22bcf0d1a92,0x4c342309089b7279,0x3a8440a1108f3834,0x1ac9fee1906c9722,0x221a150009a,0x1a2d170091018684,0x41098450a8549249,0x2090a29ad0a8542a,0xf52b2542a1454925,0x10a925024fe94487,0x3a0000c8340a05c4,0x4000645d8e1902cb,0xe3e00c8671c60928,0x664a3d6746792e3e,0x8f59c40a28a28a2f,0xa280c514514d62fa,0xaefca28a6b17df65,0x161f6565277437d9]:=by decide +kernel
theorem a110:Q 880 [0x5,0x145145151140628a,0x28a2a2aca28a2c2a,0xcac9ad146514368c,0x92484cd300e0b29a,0xe493030501c9a692,0xe960b29af13a0ba5,0x82921b9a52510000,0xcebac0f100,0xc80eb019012e7026,0x2cf3b3be8010442e,0xe700339f320b5480,0x4b9c2140675d00eb,0x14400401a009843,0x50b40085a107d85a,0xa02814339e050c81,0x41aca4de0d9282c4,0xf800004886854006,0x88affc345a0d0493,0xd08c10d089b7279,0x3a844060dc034004,0x1b250a864338e190,0x686410cd66fe4b8a,0x61366dc2a68004d0,0xd001b3084580c340,0x21106b35ecd38343,0x20d04360d86ca000,0x221a0d0009a000,0xd98228c060040001,0xa04c0008610d4001,0x26667d0d420fb0b2]:=by decide +kernel
theorem a111:Q 888 [0x92,0x30df27b21c4e9a48,0xb07e2d1bccd17cda,0xcc49d3281f0078b4,0x4e4a39a1f88c01c3,0xb1d8a55fb6c6e954,0x2a4924955084854a,0xa54535a152a2b42e,0x950550da152492aa,0x105249357508292a,0x74aa541041550efc,0xfdd2b0c30c3ea2ac,0x2cc30c2d07b40f0a,0xacffc2877e7ef0fa,0x8ab0a82f0abea5ff,0xea53e897a22e8542,0xa152492412150a85,0x42a450a92492b050,0x1a494094ba510280,0xa050cfb8141ac9fe,0xe0d0c8164b950000,0x110d0a8004d0d16,0x813434226b4e030d,0x882130880033ee0,0x98401208002610d,0x415002914290435a,0x70b206806802609c,0x365000001100004c,0xcf7854502080d80c,0x842a150a8548a5,0x60b2a49249049249,0x4150a92501a9440a]:=by decide +kernel
theorem a112:Q 896 [0x10a29ad0,0xa8542a150a9142c0,0x1a150a2a4854854a,0x21524928924a2152,0x88140000069dc2c3,0xf1006813168fda27,0x40400069be039a67,0x430475a801200082,0xb0bc401a142522,0x805aa150a9249241,0x2150a8542a850b25,0x42a152494092510a,0x94087bdffe800006,0x97c1880005981687,0xd00045302d2ba088,0x200480004d105468,0x82005912290080ba,0x4900384926055120,0x90006409e192d06c,0x9dbe0d278c1a47d8,0x1d469960f06347e8,0x1581562c66db6dae]:=by decide +kernel
theorem a113:Q 904 [0x278e10,0xa00a820199741440,0x1a00001021a85a00,0x10b42085a164900,0x9738428003ad0110,0x10004021a85a020,0x85a16aa492467be6,0x2cc7cd249049209a,0xd370483a08ec2662,0xcf22431fdf92b966,0x79d98740ec0ab143,0x869a0d81a306a7f6,0x42705ba684cd4e7,0xdedb6daec0b88c86,0x2c4f2189f3c84966,0x7d9df65fe2398d78,0xc63c926074c7b8ec,0x84b52f3351f36b1d,0x241d35a6f1dc4eb4,0xdc93da56f8b3eb4d,0xf6d1e90083b80850,0x11df014400080001,0x184342168b859000,0xba2082917a90000,0x6a1e4cd3fa088580,0x61dc000022000d00,0x50068820a450a416]:=by decide +kernel
theorem a114:Q 912 [0x201877085010770,0x85019af414400010,0x4c21a85a001308,0x6a16842d0b206814,0x30ee0506b2cd3814,0x320592e540000044,0x342a00134345a041,0xd089ad380c34220,0x84c220d0286a9c0a,0xd64ff7088640b25,0xca80000088685400,0x26868b40821a1135,0xa701868441098450,0xa8542a152492890a,0x8542a15429592a15,0xa8542a154295803,0x42a49442a5102851,0x4514515116514514,0x5161565145161165,0x14d70a328a1b4451,0x4514515116514514,0x5151565145161565,0xf4d68a328a1b4404,0xa2200357e80a02,0x78e0001ab793355e,0x868820a448a402c0,0x30ee006a9c000810,0x4068820a450a416]:=by decide +kernel
theorem a115:Q 920 [0x92496,0x492430089f811810,0x9c358e3504b04569,0x24b2490999011370,0x23020f82d8d412c1,0x15809e3842a40357,0xe80671d051000013,0x86a16808042d085,0xa164086050281435,0x6e05043359bf02c3,0x1c5400009210c420,0x309e060438431081,0x24218b608430a90e,0x778a61585390c864,0x31aaf9082533db36,0xf15c1390c920334c,0x53803936d314e00c,0x1c74c538ee0714c1,0x5194f377c53c5342,0xa150a8542a152295,0x92a150a92492090a,0x924a21524a215288,0x1428a28a28aac263,0x14515847145545bb,0xbc0628a2ab098c54,0x45318b77784d1861,0x86146156109c30c2,0xaaaac24386db5584,0x270aa884d16984d5]:=by decide +kernel
theorem a116:Q 928 [0x6,0xc1c06bfc0134742a,0x221a2d0280e,0xba24382a28104345,0xb018e845d04262d4,0x8104b59f91208408,0x70c08200269041d,0x4108c80820821304,0x9480248409201049,0xb59c02cb04126848,0xa249408249d4108c,0x809213249054453c,0x46d7b887ed77ea4b,0x15ac0a05640aa082,0xac0928a3930b10d,0xc12f24964b5ce4ec,0xc9158049c4368124,0x2092d7780596082,0x4d25228925ae7251,0x24ea084640490992,0x482924914aa49128,0xb292452a924014d6,0x3a55249adf0496b5,0xd22a1841a492924b,0x24955220008c085e,0x1acf05b1a825822b]:=by decide +kernel
theorem a117:Q 936 [0x12411b4f12400c,0x80839187c23cd9be,0x119c96d7f6cf5ae4,0x8009200603233917,0xfc23cd97e117c9b6,0x3f5a6fb087000119,0x36ae016d3c4406,0xd1b4788bbc11c6c9,0xe08ae0db1f31df49,0x367e9366e9365e92,0x6c9c1c3b4924ad4a,0xd072b52b52b5629a,0xa95a902ad0082c77,0xa7b82e8ed2412492,0x4808c845bc08c363,0xe044f05b04bc2b49,0x209448008b381186,0xc1c362e0b6359fd6,0xb492492573422482,0x8af81186bfc088e,0x1b0f04bd6b492573,0x490892497b924908,0x904322ae6e7ba237,0x439774b6ef2c776b]:=by decide +kernel
theorem a118:Q 944 [0x124,0x964846d5d20106e5,0xc08c091e1ba705b1,0xb3d7a7a492556892,0x4943a24908da7a4a,0x8831adc79a23121c,0x15735b9f376613bd,0x3c00dcb806b2dc78,0x6b20197054d0000,0x860e8685400266d,0x1e1a2d00d821a113,0x5a70186844d04260,0xa2924125124808c8,0x46bc08c08fe1b870,0x5b1987eb5fd24921,0x12492c9248449510,0x6351a7344673053c,0xd6dfcdcc3c276bf8,0x36de22014c85ce,0x233f04704778dbbc,0xd41b5fe72c00036d,0xe348000348190246,0x60c4408cb9bae0b1,0x182c46f0596c7793,0xf82f97240236ae24,0x80c00e463f08f367,0xf9b6726d8fdb3d6b]:=by decide +kernel
theorem a119:Q 952 [0x49248a5524a220,0x349229549201379e,0x8e69250245231131,0xa40d04a292494492,0x112098b8118137c3,0x78e1bcf04bc2b000,0xde3802686854000,0x44342a03a04c3b,0x8eda047443423018,0x68441098452492fd,0xa482492495490813,0xf0230ddf8135c16,0xc12f0ad24924b249,0x7ed2422490890433,0x2236eddbaf644cf6,0x4b6c92d462b49257,0x3490892496492422,0x410c9839d8ee88dd,0x131dd2dbb6a38ef1,0xbf4a444c11ba7814,0x82370f04c0b6cf04,0x6c5e090412411d05,0x4c486c8ea492452,0x4914aa2dcfe44869,0x24aa4914aa2dbf88,0x9b774936be914d87,0xe8a1841b0940dc63]:=by decide +kernel
theorem a120:Q 960 [0x703e278c4f4,0x693d834d2e03922,0x956a40a469055225,0x34dc5f4834c2693d,0x854d2ea492092492,0xa9200c6504c9c08c,0x37fe04ef05b04bd4,0x56920944802131f0,0x230df786fdc5c1e0,0x97a8ac00df780730,0x4c63a1500002910,0xd1687450048690a8,0xa04a61a2d769a63a,0x11a4d16a4037ce02,0x80200203000086a1,0x6801059229251245,0x890404604e70df3,0x86f5c16c12f0ad24,0x92112492c9248449,0x510634ff73446730,0x77cd6f7cd2584c56,0x6f5c0340a04c2c,0x340600000221a150,0x9a1cc2a0434434,0x226c061a11042611]:=by decide +kernel
theorem a121:Q 968 [0x4a2d040a08e17c11,0xc1f8237ef0010465,0xc101291121b23b24,0x804823b048040208,0x7b82024486c8ec92,0x4981c638aa38c6cc,0x921332308663709f,0x49344f230e7ac709,0x27230dc1384a311c,0x6c45100006b2008c,0xe0a9a00000221a15,0x9a1a2d0268684,0x4d69c061a1104d08,0xa4920924e0ba4aa4,0x8038b86e13470230,0x27f870bc63ce097a,0x8ad2492192492052,0x552429692a012982,0x9a99f9baef9cc1f,0xf35c273755fd456e,0xb839337b89dc0f7,0x7ee0fb5ded7aa05,0x1ce0bd2c9cb1c52a,0xb15eec4151820e29,0x979daf488e9701e9,0x13de9c79e925d36b]:=by decide +kernel
theorem a122:Q 976 [0x251280cc,0x4029bf88dc7714dd,0xc8f2d92ed6924a02,0xe27829bb88dc6f14,0xbcb6e43e27f6b71f,0xdc77ce37e3880693,0xdea495a91dd34ab5,0x205534b88f802eaa,0x51a410a9b5536826,0x93da49c5740e2314,0xdbc46293b8ce5bd9,0xebae0b02102a82e2,0x7840821021129b39,0x223147c20f25c5f2,0x7664ea4ea0e715dc,0x4f1b1c563b105470,0x189af9dbf488e971,0x1e9145e92dd3b3a6,0xd60820898170dc15,0x8830180929ab9223,0xa45648a1e496c925,0x9369ba4924924aa4,0x8031940269e0461c,0x3f028382d825d22b]:=by decide +kernel
theorem a123:Q 984 [0x240008580200200,0x392e038ce04d5044,0x85b04b69d12914,0x5000340a010c580,0xc340600001221a15,0x6802391f0d16844,0x410d08a30c64c34c,0x611275088000342a,0x10e030d01801104,0x300910072bc10c08,0xe43c65825c5f08c3,0x4d863261a63d41c1,0x2124925ec4924a81,0x190139f02302a787,0x2dc16c12f0ad2492,0x4e53a51248440272,0xe04605470e4f872b,0xc627f8569249ca74,0x908bd49259249089,0x419c9c79dcee88d,0xd14fddc33ddba3c7,0x76db8000a1c9f004,0xd1d0a8140000221a,0xbbc1c5a010c0166,0x1dc34060410d16c0,0x5831d08821316e80,0xb8ae0a70f713b8fe,0xe4bdc1f707e7af6b]:=by decide +kernel
theorem a124:Q 992 [0xe93b0f30f62,0x1d1fa5d17d4834d2,0xa9a6da69a5cefa55,0x34d20d34e069a752,0xba8534dc2e96d9d,0xfcc3741f0381d28,0x2ee73fc76e7bec0d,0x20e07023bd6d2e77,0xd20e06d3dec0b1d8,0x34d381b4105d0476,0x3bd3bc1b6ddb39cf,0x986e6fe0703a5047,0x78a63bb61f606907,0x38109e05d36d20e,0x4768ec53541a69c,0x84e9b85c77a7782,0x3b0411d8ed24e6ba,0x4e67a492f461da49,0x2490395a9256db8a,0x6aa49056ab500476,0x90400731e0080080,0x400020a0221a85a,0xa4524924914a8a9,0x44406924914aa502,0x4914734a0481a114,0x8a441a113494920a,0x24021b5f8118157c,0x398e0b6097856920,0x924924204e9c08c3,0x97e055705b04bc2b]:=by decide +kernel
theorem a125:Q 1000 [0x3,0x61ded9df7d986ef7,0xe070337bb6cee7ec,0xc3779f03819a5c08,0x4f4757f28b3a3f9c,0xffdb629ed0a653b6,0x1e2b0a7ac2982534,0x758ae4614f1b1585,0x385385376fddb785,0x304a6eefbbaf0a78,0x270a78270a726da6,0x8ec3ba6fa6981066,0xd877b3b9f986ee3e,0x703a5d81a41c0e0,0x4278174baaf48381,0x1da3b14d5069a702,0x13a5d171db9ee08e,0xc10476084c776c38,0x23b1d94ed8729bb7,0xeedb94ddaf769ca6,0x132984ca6630584c,0x76132984ca6ebfba,0x5e3b2984c16133d9,0xecc61309bb3f9d97,0x61e23523ba70ee90,0x69a702084d536d38,0xd348349ed52ad4b2,0xa9b500691da4ec7,0xe2c361ec43b0f4ba,0xff4d3483a91dd2a9,0xa6949520aa690a9b,0x41c0ea69c61d0269,0x3da49275dd275bd2,0x493acf4babeeaba5,0x6a56a49534a56ab5,0xa6d73bda6924552,0x3b753d5aa956d36d,0xaea3e74fd878874d,0xe974bf534a06954d,0xaf004d54ab4d2a9a,0x690a9b50a69c07d2]:=by decide +kernel
theorem a126:Q 1008 [0x6db,0x304cedfedb64ec7,0xba7e0e40e9987483,0x819817314c2d717a,0x1b5e6e96cf3fbccf,0x81c1304379e0f071,0x4ddcf76df605d970,0x7038109e7a5dd6f7,0xa3c1c0a39e87c535,0x4171fdc0fc0ba4ee,0x8782d9f82082e738,0x2cb735de7fd9e070,0xb0dddf05860d24a,0x61a75dd86c34eb7d,0x29028171be278026,0xa61dc5e0dccf4bce,0xf13e9e05804de9b0,0xde6f40961de6e96d,0x9e67c0e073bfe09c,0xf14dde7775f60586,0xe070213cf361bcb,0xec307036b47629aa,0xbcaef27c4f3c8e0,0x9ac378fde3778bc1,0x6cdc104e6084dcdf,0xbcdc165b99fb6cf1,0x3e0703802eacaed8,0x41314f2494416f50,0xd8a69020e9860426,0xe05207259034840,0xdc5e816cbc02084c,0x10411d805d04109a,0x40821b0461302130,0x7021240a476513d0,0x371782083010426,0x1020bc3f2496d98c,0xb34b6bc2f34b3d92,0x3c1f1e0777fe69a5,0x92c9b1d34671759f,0x1d200e1d8ec65da5]:=by decide +kernel
theorem a127:Q 1016 [0x367,0xcff6c0cd33e2fb69,0x9f077bdf605edfcc,0x3064c63d8ffec7ff,0x6daf37d997b3e6fb,0x4d33e4fb69986f77,0xec0bdaf9878198c7,0x139ba79f2fdb6bcd,0xf665c80b926b26b2,0x74f59a61199247c7,0xe429c8f8bc9d37c9,0xe69846648094e4cf,0x67c7abe6901723e3,0xe63d63e2f3a6f87c,0xd346614e02e4d4e9,0xa520b3ddb0f01781,0x63b7b1e14e97a9e9,0xd302c27a9a6605e7,0xc1d87987b100d27b,0xd4834d2f7f92a956,0xd34ab6948140d34e,0x9b4d3717834d3a,0x9a6da41349ed2db3,0xdef986f77e0703a5,0x5dc531ddb0fb034,0xbdce0e070213d6d3,0x6d20e04776ec0bb4,0x1a69d4dc5e3bb8bc,0x11d820ba084c776c,0x3823b1ded9edfcc3,0x7b5f0381d282ee7b,0x3c76f63ec0d20e1d,0x83811deb697a7e90,0x70369ef6058ec1a6,0x9c0bb4da3bb8bc1b,0x4104763bb61c1b6d,0x7afc97adf161b0f1,0xa5eafa5ea7a69a69,0xa69a55b4d34bd3ea,0x9a49a69b8bc1a69c,0x61e9a49a4f74d27b]:=by decide +kernel
theorem a128:Q 1024 [0x126974bd8e38,0xe38ac71c0a87e7a3,0xd30ba5e9fa4b74be,0xbf4f2e9b5820befe,0xfbbe24bede092092,0xbece4dc6e0d3492,0x8ec904904995824,0x9ee921d2faf834e3,0xf69249ec93d9249,0xecf649ec92492426,0x4a52409285e237d5,0xdd471b5cb64bb5a5,0x9c47707ba7efa7d,0xc1e4bb5820805620,0xc84e26e4df5f4dac,0x91b3c9d6bc9cbbc9,0xbebe0901066c4df5,0xf5fad786c726fafd,0x977ebebf6d9f3fd9,0xb6f9be0703318c02,0xcccf8fed96cefbec,0xc37bbf0381981731,0x4debf40cc16b8bf0,0xdaf374b6d81241c0,0xe054791cf9fe6dbe,0x8f81c0e31e7c7c77,0x6c3e2f5b920e0546,0x1bda551838e38167,0x1f54771782a30416,0x4151a8ef370546a3]:=by decide +kernel
theorem a129:Q 1032 [0x9249fc74,0x9222249649242241,0x67296e7c7ba2374,0x56774b6eea3bb5fe,0x33151bee27763df,0xbf2dbf6f6bbdac12,0xce2fdbe2c3c6d179,0x48a69a7523b94834,0x521d069a7187269a,0x69049269a69a69a4,0x9db6b59ed67c0838,0xa8bf0b7afdfaf2db,0xeff6bbdac9c08281,0xb59ed67c08381261,0x64bd6efd3bf3e496,0xc97ddc9b5dc9b5da,0xce0ed810752c1041,0x546083812545726,0x16c375dc97e5c97d,0xbc9b5dc9b5dace0e,0xc0834b0410702092,0xa27930b61bade4dc,0x1e4bf1e4daee4daf,0x1db02a3db4db605f,0x870544706e27c5d6,0x706d8f05f6706d77]:=by decide +kernel
theorem a130:Q 1040 [0x92,0x4c2494bc2653ff5c,0x4f9edfcfffdc1f70,0x7ee5eb5a9fb90452,0x2b9ca5ccdb1329ef,0x8479ed7c2cfb0dff,0x7dcbd6b492573490,0x86a497a97b924968,0x909b29de7cfba237,0x459775fef77963bb,0x5a4924927f7d2492,0x4821829ce046058f,0xff38c7dc6a0dafe,0x9249fdf492222492,0xf564924224106729,0xbe7cbba237458774,0xb6edd1e3bb5fd248,0x24928924046429ae,0x4606df0feb82d8e,0x5eb5a4924224924f,0xe3e492422572f883,0x299ea639cc467315,0xfce6fe7ebcbd6d60,0x288041041452fe42,0xe0aef0b73506d735]:=by decide +kernel
theorem a131:Q 1048 [0x2051,0xd033d2c9cb1c57bb,0x105460838aa3e7db,0xd223a5ee7a45bfa6,0x57a4974defe0964,0x1817d86b1a602153,0x4c0afa91dd348741,0xa69b8be924f74924,0xd34927b54d2a9d4d,0x3925027a3023a554,0x7e924bda5f692aa,0xd492483b4ab6d7fb,0xd2b4db01bdc5e92b,0x6da693dab50a6949,0x2412494492023215,0x170230373880bc40,0x3e09785692490892,0x4aa592490892a210,0xf63550f34467316d,0xcd809cd2584c56aa,0xb00faa8aa8aa637d,0xaa8da8aa8aa6de0e,0x43b55b6d0590d144,0xd34f68a4925fb490,0x1124925734901190,0xa838118805c0b5e0,0xb6397ad69249248e,0x492fda48421a4968,0x905b3223803e0076,0x45a764b6cf2d476b]:=by decide +kernel
theorem a132:Q 1056 [0x6,0xd32a9faeaecbc15f,0x707daef6b827c105,0x547b89df07829ee0,0xf825ed77b5a051d0,0x4fd2c9cb1c714aac,0x57bb105460838aa7,0xe7dfd223a5effa45,0xdfa71e7a4974defe,0x9641825d86b1a60,0x2153a91dd3483552,0xad21d069a5da493d,0xd24934d249ed534a,0xc29d4d392492fda4,0x8049249255240464,0x2a6e046208f02eb8,0x813c12f0ad249245,0x2c925fb490843492,0x1121366447043c0f,0xec8b9ecc08ec92d4,0x62b924c240cf01c2,0x654bf5c4f9ef7d03,0xbc0bf01feb5df5ad,0x4fdc822a5c57380c,0xcdb132a4f8479eef,0xc2e3b0e06fc4bd6b]:=by decide +kernel
theorem a133:Q 1064 [0x2424e00,0x34839e2b0f2e278,0xf07c847c1ca5e5ae,0xe083b1306faafe23,0x781c61fb63e11725,0x81087802420e0000,0x1a0ff906bc55de0,0x8e3bff061783de0e,0xf84b920acc7241cf,0x20df835e692d60b9,0x1726a74d2905cc0,0xb98170174bf0f4e9,0x817017a9d482f02f,0x2d2492b9a480892,0x492a920232156710,0x678118181c16c12f,0xad2495cd2421a92,0x496492422416d063,0xc17ee88dd17fdd2d,0xba4b1d8ad2495cd2,0x4224925ee4924224,0x10caaf9f8ee88dd1,0x7ddd2dba4b1ddad6,0x254931092caabc16,0xfabb3e2f796c976b]:=by decide +kernel
theorem a134:Q 1072 [0x1250d7c34f0cfa,0x55432e924a0ef863,0xdf70c3a551cd2492,0xc34ffbbfcefe7a5,0x6270bfc2ef0b7a55,0x257d7a31361c2ce9,0xb5f4215f61c4e157,0x4922924124925524,0x20569c08c429e064,0xf05b04bc2b924424,0x501d32b3fae27cf1,0x3e851e92deb5df5a,0xd2492092406d0e04,0x6213f032382d825e,0x15840288208290b9,0x9bc18fe16e12c11,0x5cd4004300030878,0x8000268000591190,0xe82029f7a7be0b1,0x182c560b18dcf76c,0x782c960021810938,0x6107100004d002c,0x88c80547a080ab2e,0xab782c460b785c16,0x3179eed8f05e10e0,0x82b8ac7cd73e,0x425f0627c763f84b]:=by decide +kernel
theorem a135:Q 1080 [0x492,0x492c925fb5fb4848,0x91d24844af5713f7,0xb50c4711fc46f431,0x9de870cfea4bd457,0x2498492038441e26,0x57bf5c4f9e67d117,0xc3cf0cbeb5df5ad4,0xfdc91457399b795d,0x7c23d113e19bd870,0xefe25eb5dacfb020,0xea5820c3fe0820e0,0x41255cf2616c3797,0xc9873c9887c9b5dc,0x9b5a512d01885c15,0x71c46f2b8ccfb387,0x1f676b56f7deafa2,0xf83ff26dab97f36,0xd2adb881db60c3fe,0x830fbb6d5e756fe,0x262389bc9f13197e,0xfd725c4e1bf89e11,0xe07ec00010c60003,0x1b715b78238f23c1,0x95e43dfd386de12c,0x7ce860c3cf07bbee,0xb6fb04261ee9b0c1,0xa9870efb0c1cc161,0xc4e1d781561930e7,0xb0c92587d3275513,0x871e1bf89f4d436e,0x4ec1bf5e9b0d87ae]:=by decide +kernel
theorem a136:Q 1088 [0x2458f15fc58,0x3e5c4f1e87915bc8,0xa7f297ca5e5aefb6,0xc0cc084f6da6d810,0x9c55f15383819a29,0xfd767fdb6daedb45,0x2f9589de22fc0e54,0x147423e08ecdcae0,0x60af070381d053c0,0xef817fff02133417,0x25dc1fd147eb1438,0x2db382082084e27f,0xd4180831378581ee,0x2779fe277b83e267,0xb5ded6814744dedb,0x272c57bb14aac710,0x5460838e2affabbf,0x488e979de91a3e92,0x5d3833d38478f9d0,0xc1899d869422f480,0x4261ea5860d40e6c,0x3073058713897e05,0x5864bf2ec324961d,0x249ed390f135813b,0x6fd6961b0f5c924,0x9009249255240484,0x3d00afb8118895c0,0xd0e21af04bc2b8a2,0xfdc8bf72482d679a,0xdef1308f3e6fa24f,0xc33ffce1a7c4bd6b]:=by decide +kernel
theorem a137:Q 1096 [0x134000243,0x108600263471003a,0x8098c466315c64f,0x18f98c697b63ed8f,0x3192c0a050000011,0x190888b9c0a233f7,0x5c66e232f18cb816,0x426fa3275631f000,0x9a32c7a0412861f7,0x18bbec106633e3d0,0x758c3f50a3145145,0x145445018a28a28a,0x8ab1838a28b0ab72,0xbc5ff17ba28ea1e2,0xc5dfac7a29249202,0x2490108604622e70,0x37788b7c16c12f0a,0xc68b7f6cb2066186,0xda610178c1fd7d81,0x9bf7efa783b0381,0x61d3b6d8e7a49261,0x6b3e135c4f9f3fd1,0x6be8a5ee0fb83f5a,0xefad722bf0161fb8,0x9de978abee0f8b3e,0xd77b5ac2f713dc1e,0xf47c54f707daef6b]:=by decide +kernel
theorem a138:Q 1104 [0x4c48e20,0x31cf8822c4,0xf047057238f835b9,0x36c7c258000111f8,0x2402320040011cb,0x8024d1c784107d85,0x96a80a0511738144,0x4aeeb88dc427e319,0x702c84df425eac74,0x600000221a2d000,0x9a1a15020868b638,0x77d820cb69c22084,0xe37f16c56b3c5fb9,0x5acf35bde2611e7,0xd1f46df86aff9c6e,0xf897ad7825a61043,0x8c200fd8152bf68b,0x5d68dc6de8140c50,0xbf4f81d318f139f7,0xb6db5c9542a49249,0x4951607f42a5458,0x1d2a0ab1b3eed3f,0x3e924aa20a552481,0x51afa5502818d5d2,0x4925fb4b24921234,0x7492112bd5c4bd5f,0x6a188e33f8cde863,0x53d0e34fd497a8ad,0x24920924008c16c4,0x65e069f05b04bc2b]:=by decide +kernel
theorem a139:Q 1112 [0x41004,0x10828b1bc11c1bfe,0x5faf23cf24573582,0x631a90412124c0a4,0x8f3f289110d826d4,0x1224340452492492,0x295c890d249248a5,0x44495f5e8e892452,0x223c784a06c34001,0x300d00437054d000,0x1d0d0a8004c0b8,0x68b40821a1135a70,0x1868441098464930,0x920384c9dbeb89f3,0xbefa3bfb83ee0fd6,0xbbeb5a43476f90bb,0x45aeb46e24f40a06,0x2870c34c208f1840,0x2fb02137ebf03a63,0x1ea73ef6db6b9248,0x24a2490119083b81,0x180efc475e0b6097,0x8569249009249240,0x48e7d00b1781188e,0x5c0d7e23a704bc2b]:=by decide +kernel
theorem a140:Q 1120 [0x1,0x49929148f9e6573d,0x302b27830b0471f8,0xf7e3d707504960ea,0x924a249249213338,0x2c8e216071705b1a,0x825822b000141a00,0x164ba1a030000011,0xd0a8004d0d16810,0x4342301868441098,0x44042a4140004101,0x308cb030010592a9,0x24aa5524928a80d2,0xa9549248048a5618,0xc10d5fef0a50240a,0x6014904331717fb8,0xc7dc0e1e2ff717fb,0xecedd28b40958241,0x60608208200504c,0x486816c4a0814820,0x90926053289110d8,0x209ad5f04890d011]:=by decide +kernel
theorem a141:Q 1128 [0x2492907d04924,0x925e81190169f1a8,0x90dc0ebe0b62e8fd,0x6dba4904944925e8,0x1190169702303d78,0x90bc16c5d1fadb74,0x924924924124bd10,0x5a1c08c0eae0b62,0x4271747eb6dba907,0xd249089249649242,0x2520b881b6fcb47a,0xcffa88c7a71d3e40,0xf901f46fba3f5b6d,0xc00a20820b051677,0x90b83a3c2dcba3c1,0xb6de6a9249249255,0x24951100b3381181,0xcdc47fe0b6097a8a,0xd24924904900b2f8,0x1181cbc16c47ee31,0x3fd4569298c4b2bc,0x2c7272dc7dfa92f5]:=by decide +kernel
theorem a142:Q 1136 [0x24924a46f4aa51d0,0x1a49245488f21fc8,0xe900aff78528136,0xee8490e122a3d712,0x3f8364774924a467,0x4901348be16df023,0x3c7891bc12c6a08,0xad24948ce9211249,0x2c924844820ce5b5,0xd6c77446e8f0ee96,0xdd258ec56000245f,0x1240001840049041,0x4672d9eb5f82c46,0xb1dfc165b1d8ac1,0x64b001a01a000c4c,0x15340000044342a0,0x134345a0410d089,0xad380c3422084c04,0xd249489e824bd492,0x494204652016b712,0x2b8d40eee0b60978,0x569489e924924b24,0x924b2402d5e351a8,0x1dbc488e09785692,0x4924060b5381181d,0x9c487e3963506db7]:=by decide +kernel
theorem a143:Q 1144 [0xc315,0xc1e1725f8f8e5b25,0x8af5492492480c16,0xff02303df892dc72,0xc6a08ac2080210c1,0x516f782383dbc92,0xbe6cc915cd420804,0x2c0000242f080044,0x2825b4ea0221a8,0x220ad50480010004,0x84e1000048048811,0xfbc40412da7523ef,0x12da7411d5249290,0x5d2929d2423e70b7,0x781181e7c6cc492e,0x35d4569249249254,0x44805b9c08c0f2e2,0x49f12478d9ea2b00,0x435000481e100004,0x80925c2440923e28,0x26aa47be26a823aa]:=by decide +kernel
theorem a144:Q 1152 [0x2,0x4824924224172f02,0x3128781fdc4a0e09,0x7a8ac01283854002,0x49df1d018541cc00,0x22620125b821c92b,0xc1ce1cec60461c39,0x896b3cb57c44c001,0x2904424a08e49ff,0x7ef85b84bd45735,0x4a49ceb9388e4f71,0xf9cb64bbd3d2526f,0xae3e23d2bc7df93b,0xc977a7c9cfa4df43,0x5a752a940824e009,0xaa9b4106914854da,0x29a701f492492b9a,0x481292492a921105,0xc3c49ae21607d705,0xb04bd456924ae692,0x4a49258a4aa4862,0x90431933e4c77616,0xe8f9ee96dd25ea2b]:=by decide +kernel
theorem a145:Q 1160 [0x1018698ed170,0xa80010c024436594,0xdc2a010c860461be,0xdf0e708069b73bc3,0x1930d31856130d08,0x9213088206208340,0x21d041274e781504,0x100cdb12139b620b,0xecf8a041041db025,0x3d29f9acca6e6b26,0xca1394d65d74d058,0xee575966576536e7,0x794372b21b650085,0x4128000101008680,0x1042d09869029405,0x73711ca5f2938ffe,0x5b25dafe000208c8,0x10004a1e0092938,0x820cb0b5405000a,0x250f02802c93fe4f,0x78e80c000092fc43,0x45a0d0047d5e1a15,0x20868b651f976bc,0xb69c2328bea07600,0x4140000101008680,0xfa78810b4261a79a]:=by decide +kernel
theorem a146:Q 1168 [0xd0a8a0,0x4061a0300220866c,0xa8e012205408c37e,0x5e421508846224a3,0xd0a90e130c61127,0x500000d004061b28,0x10c0244365bc1c,0x2a010c08c37e3e1c,0xe100d86310d31c26,0x1a63d422484d1d42,0x2920900347f02304,0xf8d03c682e09785,0x600d1fc035901912,0x5c15340000044342,0xa00134345a0410d0,0x89ad380c3422084c,0x2249390049041c48,0xed128106925f8714,0x924844da0e049c63,0x9a493a7382493d,0xa4924125124808c8,0x5d1c08c102e254f1,0x867825e15a492422,0x492592490892a20c,0x6ae7e688ce64079b,0x2a39baabec0fabb8,0x412d17400024a7,0xe807edc40010c084,0xd27b11d4151040b2]:=by decide +kernel
theorem a147:Q 1176 [0xdb4,0xaff9872bbe070381,0x7714f2b81a41c0e0,0x427ada6da41c0a3b,0x14d5069a7526d368,0x2082e821304d06d0,0x512b78068443226,0x29ab0d0180000088,0x685400268730a810,0x434220830d088213,0x4422925ea0128908,0x256f023042b8959c,0x16c12f0ac0959c04,0x829000255f000021,0xa85a80102c004164,0xaa4aa552a9249286,0x2a6a39a39a452b0c,0x695492552b083424,0x9409021805549241,0x2495484817770231,0x2af8955c16c12f0a,0xc012ab8073004d0d,0xa80e8000221a150,0x1d0e898771d05810,0x4342301868441098,0x442000d03d400000,0x4a9e100fdf882086,0xa02610d42d08948a]:=by decide +kernel
theorem a148:Q 1184 [0x1,0x2940490811010498,0x9c61b0c14492a244,0x1268221209213249,0x412426484464010,0xdb0402012579f261,0x773384ae4dfae4cb,0x4e48ac9d548b44a9,0x60a04180824af2e4,0xc2d86127932d7932,0xcf924b2457012710,0xda04404126271871,0x305124cb4e4a8912,0x49967e1209213249,0x412426484524924,0x92295251652492b0,0x80524922a587b99c,0x149229106924a069,0x26a497ed04924924,0x4642f1e21625970,0x43382d825e15c934,0x901c32f0fa17a57f,0xd2c7dc1f707eb5df,0xad4fdc91454b534,0x736f2effa17a577,0xc42fb0e587c4bc2b]:=by decide +kernel
theorem a149:Q 1192 [0x49209249,0x2a920200beb81189,0x7dc4bbe0b6097856,0x920925ea4928408c,0x80be78118223c4bd,0xe0b6097856924925,0x2dba412484402f8e,0x46088712eb8979c,0x12f0ac012ef812eb,0x80268e854075d000,0x4434162d0280058,0x8e8680c0821a2d80,0xb063a1104262d492,0x971d2092497a02f6,0xe329f12e7821dc16,0xc60ffadb7494b8e9,0x296dd2492402f5e3,0x510b0437896fc5d1,0xfadb749252dba484,0x4924b24921120833,0x97a73f5dd11ba1eb,0xba5b76e8f1ddb6e9,0x289981084070330,0x32c7822026980820,0x82084c104109822d]:=by decide +kernel
theorem a150:Q 1200 [0x1208042c010,0x100080004140443,0x50b4148a49249229,0x54a2203492a8a402,0x491530ba50240d09,0x1488341a4a490492,0x492404642fce0462,0x61f045382d825e15,0xa492492422417df0,0x231b3044f8985c12,0xf0ac0140141accc0,0xe00218b25d0d0181,0x2e7800020d868540,0x26868b40821a118,0x63061a6308821308,0x809008580012fb80,0x1024c1e82a80004,0x356002825a5eb255,0x24924aa508894b8e,0x92592a924224a880,0x878d981cdd489709,0x9cd97fcd2584c569,0x5565ff4aa49250a5,0x1501a979d2a914ac,0x31821a52dfa55149,0x50124a04aa04300a]:=by decide +kernel
theorem a151:Q 1208 [0x132f8482800132b,0x802647021a85a800,0x435082bc0085a10,0x2954086150000268,0x430183983984410c,0x198fc2b086680730,0x104384300461c39,0x880c298042490492,0x495484660605c08c,0x4cae264f05b04bc2,0xb004c9e01cc01343,0x42a03ae8000221a0,0xb0a80430e898771d,0x581043423018684,0x4109844298dc1c46,0x2c07c2c8c7991cb6,0x4b15ea221902a822,0x9608201001258072,0x6171309bc998fc9d,0x9922b27540a32637,0xa5c58a552c0cc410,0x415ffcfdfa6174cc,0x5f4917f496e925d2,0x2b49240a492497a8,0x2fde345f1313822b,0xc619e307fd17edb7]:=by decide +kernel
theorem a152:Q 1216 [0x53,0x4bd0e68f4aa9a1d2,0x49251d01a99dd2a9,0x14739630435e9cd2,0x96fd216309250242,0xd5f113414487a120,0xa4cff21708e785b8,0x4b045735492494b6,0xe9249018305e0460,0x8df133b8e58d4115,0xa400500400400200,0x404021a85a102914,0x924914a8a9251101,0xa4924190aa451cd2,0x4a048a4522910685,0x4869431825248249,0x24920232181f0231,0x3378235c16c12f0a,0xc0144cce01a050c8,0x80a30d0181313844,0x48361a15068024,0x16f0e61502086845,0x184c34c7a8449d42,0x2925ea4a1092492c,0x92071518999c6a08,0xcf132f82d825ea2b]:=by decide +kernel
theorem a153:Q 1224 [0x68000266,0xc71000012c88c802,0x130124c109619d85,0x7058ac178e382c90,0xf95e50e0b258004d,0x5e208e80000049a6,0xd7010410596a8014,0x144d7eeb9a9c002,0xc99ff47406050000,0x8868b4002686854,0x821a2d80cb69c22,0x84e6cfd45a92492,0x9a7d0092517a9240,0x24004c27b08eee12,0xeee0fee920eee90e,0xbb6dc0010500000,0x4086800042dc204,0x164f349249089249,0x24049b1d24183f13,0x5f885823fc4d2e09,0x785692495cd2126b,0x75ea4a14b2492112,0xb97c41a6af9a9ce7,0xb3991ee739a3f52,0x5ea2b492892494d3,0xe1060dc612e30970,0x47789a1c60ffadb7]:=by decide +kernel
theorem a154:Q 1232 [0x92,0x428a85490a915050,0x1a49240063d49249,0x50031ea49409440c,0xdce00a01a6806802,0x60a8a00000221a15,0x9a1a2d340821a,0x1135a70186844109,0x809a4914914aa494,0x4406bd39a4900925,0x2452a914a83410d,0x206304a000821a80,0x7440009840009,0x302c47505420b200,0x1a003606f4942a03,0x228000221b28004d,0x36fc842a04104060,0x42200340134342a,0x327300004436500,0x9a1ce100d9a1a11,0x80c3422084c22021,0x42403ad400000102,0x1a00010b42082c9e,0x6800319adc000004,0x83008c2fc15c9b5e,0x686f0917c728784b]:=by decide +kernel
theorem a155:Q 1240 [0x2552aa7574a,0xa5519d3d2a0ab3a3,0xce7e954924aa5510,0x5535249284649283,0xbe737c9021820adb,0x6526d76cb29a0e70,0x9b09a41c0cc0b98,0xe616b8bc6d7c3a5b,0x625404904104144a,0x264df269837c74c1,0x249c013512882493,0x3979389267270493,0x7c3a5827b60704c1,0x4437b14c27b02083,0x81ca8213ca9338f8,0x381d06b826ed4126,0x717271338784e707,0x4104d042613be1c,0x14510900850a0000,0x8ca0029800009843,0x50b420b279a49209,0x28924046430ee046,0x26ff137b82d825e1,0x5800000000320c61,0xbe08e0ae4ddf26df,0x26d8f84b00082328,0x344352026f70029,0x34ddf843504165aa]:=by decide +kernel
theorem a156:Q 1248 [0x60165709e5c613c7,0xec0d8d2db4c14d26,0x847f0071db629ec9,0x6c95d92ab65313b0,0x339782c4f8223c42,0xd704960e0ce0e8ae,0x800820d415041a0,0x824cf0e814810602,0x16db03277c22ecbc,0x8105618129820e49,0x241248449202421e,0x8312e046096f13bf,0x89d5c12f0ad2a924,0x95d12492d1248484,0x1d254418d623cd11,0x92ce1639b3a79bcb,0x9de9ea2538fb10e,0x239ddc95f9d9c977,0xa7e4b64aedb09a0f,0xfc0ce2e0b0fe088c,0x9570adc125833af8,0x3a2b820020834104,0x99dbc10418092135,0xb6c0cecf07bb2f20,0x419d7c158129820e]:=by decide +kernel
theorem a157:Q 1256 [0x249249649,0x2fda48421a490890,0x5b32238ede7c7643,0xa764b6c92d462b49,0x20128800c5f81189,0xebc4f7e0b6097856,0x97ed241249549088,0x2018b702313d3826,0x1c4f6e097856009e,0xbcd027a7004d2c74,0x2ae8000008868b40,0xa0090e0a8a0410d1,0x6bafb0418e844109,0x8b4000513bf8021b,0xa3a1502800007434,0x5a001302c770d018,0x104345b018e84410,0x9da2d5559e7d5455,0x45531dceeaa36a2a,0xa2a9a43b5546d059,0xd144d34f68a4904,0x9289240464315e04,0x6097f13cb89e7c12,0xf0ad24824909093a,0x4901190c53811825,0xdc4f1e0b6397af4f]:=by decide +kernel
theorem a158:Q 1264 [0x49217ff8c13c62,0x5e0b60960572fff9,0x240089306e493605,0x5c245bf008015a89,0xd11192484cd3492,0x4c0a3a0a8e0db326,0x9a696df924e82e84,0xcfcf11c038880320,0x2643f6225047098f,0x93efc9f5e12c115c,0xd5253eba492a8e45,0x46fb492492295112,0x4922a7b7d1248a44,0x1b0945631a452492,0x2fff18278c13c16,0xc12c0ae5fff206e4,0xc208138204a28405,0x411f70400802d5f,0x4924bf6920124924,0xaa4808c83fbc08c4,0xf9e03af05b04bc2b]:=by decide +kernel
theorem a159:Q 1272 [0xb20000,0x90c44069b4bc631e,0x8e0ae134e0db1f3,0x1df0000281700e13,0x5482404fee009804,0x2c00082c9540008,0xc066d3f047057,0x99f9407936c7cc7,0x7c0044d42402c21a,0x526a03c04165aa,0x492150a922a0b403,0xa152490a90492492,0xb0501a42a5025054,0xcffe12c92890843,0x434df02304cb89fd,0xc4fde367856954aa,0x39a5522958a98df6,0x929fbd25514958a9,0x8d24a14804928120,0x4300a922924fbf24,0xd2650400c127bf82,0x82080148890d02d]:=by decide +kernel
theorem a160:Q 1280 [0x4021cd00041105,0x80082c954954aa39,0xa55229548a562a63,0x69a4924945406924,0x9009250240860152,0x904904101cc6be1,0x1e15e26dc9b63f12,0xf5a6e80020880080,0x42820001412da750,0x111d411052292292,0x4aa29446549248a5,0x520125237a552812,0x281a122910683494,0x340340134342a0,0x221a150000c4,0xc2d340821a1180c3,0x422084c5a0002839,0x80268e8540a00001,0x10d168000b30ee1a,0x3020868b6031d08,0x821316a492412512,0x4808ca0c67811826,0xbc502e32bf04bc2b]:=by decide +kernel
theorem a161:Q 1288 [0x124a2fe49a737cf,0xbb77f516f15924b9,0x9e6873c6c39c9a27,0xe70e6b7f603f0e7,0xa47f88dccf42bcc6,0xdccf4578008643d3,0xfc00268433185410,0xc000110021a34538,0x218344f85408c385,0x9e1ce180c2980400,0x3410c0c6a8e1a1,0x5001a0860690d0a8,0x921c14c0d248fe08,0x60d06c34d2443422,0x4321d12e43348613,0x7dd11e632198ed5f,0x3486132998c871e3,0xc2bf80f94e88729d,0x6e698cd00006b26,0xb02030d940088218,0x48801cc10c08c38,0x7304d0fe1184c34d,0x24020d0ee0920928,0x824d0df433d0be49,0x8c154989920920aa,0x48249a090e477049,0x89c2af733d0ae092,0x6c4e84fa11e83f24,0x926837249349a0bc,0x94514924923ed04e,0x9445949248a55201,0x25697a55281228d0,0x3e91481a09451000,0x141cc01304fd1d0a,0x8140000221a2d008,0x604d0a3c34060410,0xd16c063a1104262d]:=by decide +kernel
theorem a162:Q 1296 [0x4aaaa907491492,0xb1501a5343a492a0,0xd0915497a4542ad2,0x4e9150ab48f83410,0xd24a04810c0292b4,0x8bd21e9548a55229,0x58a98da695552492,0x8a9a924900925024,0x86014a907495bd1,0xd29fbd4faea3ee8d,0xf48a48aa3fd24804,0x92865e517e148de9,0x548aa3de8efa39e5,0x16e08690a25c50ee,0x92a9548a5522958a,0x98df69256f474928,0xa98d24920124a048,0x10c02a00e1b28df8,0x6392c31e51826c92,0x1331b0878d843934,0x31f9f7087a8b7946,0xbe271a137dc371b0,0xd2686f88e3192880,0xc060301b2694cd29,0x80c060321c30f6ef,0x98ca60321b2a3a23,0xe52980e867a17d92,0x9b20d00000634a70,0xd0a81630003610cd,0xd21a0e60609c8,0x6844910d0882190e,0xeef000026843341c,0xc10c10d1a33c10c1,0xa31c2a0000884334,0x8c3873101853008]:=by decide +kernel
theorem a163:Q 1304 [0x40,0x61b2dc9e0000d043,0x244342a00341ce44,0xe5a5e152498698f5,0x8632696727508800,0x342a0d04380c365,0x220860d0432440,0x29b7043124b821c8,0x71e32c134d7928c3,0x4d86325ae78698f5,0x69208643a69c866,0x90cc73af98ee4fa6,0x7cd399a43969c866,0x321d32e438f3e1bf,0xb1dc9e43a63e9873,0x1eb4bfd26e6c9249,0x81c6351bee490999,0x184331d2efa49a27,0x91873d6384939186,0x98e96fc1384a3118,0x8a201049c5464840,0xec086192c3e9b0c1,0x4924ea892696704,0x909e24c64938131a,0x492452a9245128b2,0x92452a924a80552b,0xea1df49286de260a,0x45224a34aba40d24,0x9452324981c6351b,0xef49218e14c998c7,0x87a431cb57f60df,0xad5f843d304c9361,0xa63a53c9d61b8944,0xe34a3c0490512092,0x989b0e260c61934,0x9f9249349ba25124,0x9251249d49849291]:=by decide +kernel
theorem a164:Q 1312 [0x1047d801008014e,0x7c3ce232d0068128,0x38109a83ea071196,0x82a80a69e21355aa,0x9200e1b263318e1b,0xa4965a7f26adeb95,0xe1ba4964b2d33f94,0x78b30d31b7bfb1d2,0xa8df719d31a51e33,0xb14924928880d249,0x20c855228e692502,0x45228d3fe9148a34,0xfb85486943182502,0x185410c0004d0866,0x83983984410c1a7b,0xc2b0866807300104,0x38430430230e1cc4,0x614c0201a000268,0x685403986410c004,0x1a00134343cc0366,0xa90e030d0882130,0x8800010186ca0044,0x10cda79c02440a81,0x1870e7c842a1106a,0x34efc44909a34eb8,0x5487098630893a80,0x4a0e1514e78024e,0xcf1f769f8541cc00,0x2262014e3821ca6f,0xd870efc39d8c08c3,0x87306c6bbe5abe22,0x6124924a232a4924,0x52a94092451cd281,0x2068452291089a4a]:=by decide +kernel
theorem a165:Q 1320 [0x24924324924a829,0x20db87fc10402433,0x590f344769793ae6,0x92cda8bf51583820,0x55c0840ab513830f,0xb840820844b20e48,0x8c9cf0cdc9bf5c9a,0x63c9d49d56052c08,0x2092c7f930b271c3,0x2f26fd724964d30e,0x48ad249219249205,0x2552429692a01298,0x209ac7b9a2339863,0xe6d2ee692f515a49,0x243249240a4aa485,0x2d254020826b1de6,0x88ce618b9b4b79a4,0xbd45692484492021,0xd20c73811826fc5,0x43e295f04bc2b5a0,0x2826d82db4083012,0x58df2617733860e4,0x92c9a85c9a59c9d7,0x6d81c0a3813714f6,0x410703950427952,0x5860e0743de0b2f6,0xa09350b9289b89d4,0x2608209a084c1451]:=by decide +kernel
theorem a166:Q 1328 [0x12482896419770,0x23153b8a9fc539e0,0x97a4f8ad24924920,0x3064dc08c140e29c,0x71cb1a822b082008,0x43041464be08e13f,0xf29bf9b324573500,0x54ee0093bbcd42a0,0x44c4343cc1a28,0x230c2a281697c61,0x8799ce35ef3508c4,0xf50cb4924954de92,0x8924951100c93811,0x827dc54ce29b71b3,0xc2b07040ab810815,0x41929e2170810420,0x41081549647c9119,0x3de1a3934d793b32,0x752754920924a20f,0x49255006a5fa95c3,0x2de04609e7152782,0x58a69f515a4924aa,0x47492881ea274954,0x2a3f0c8b8118277c,0x5fae2a3714cbea2b]:=by decide +kernel
theorem a167:Q 1336 [0x92490092,0x4944924024a8001a,0xcb39a23b4bc35f34,0x966d3fe631580001,0x4853800d20c2,0x908663657cc623b,0x4bc357318ac274fb,0x98c9600004d0d96f,0x97000219a00221b2,0x8004d0e61500d9a1,0xa8c061a63d422084,0xd1d422221902a822,0x9608201001259572,0x617130d3c9a7bc9d,0x9922b27549248449,0x24b249211254418d,0x653cd119cca1f369,0xe734977bf8ad2492,0x124928924804950,0x35947344769794,0x2e692cda77cc62b0,0x2000092003483,0x10c41210cc6c9f98,0xc47697941e631584,0xe9d73192c000080c,0x365b45c000860122,0x1b2d50e150086430,0x230e21f87384034d,0xa8be18c98698e130,0xd31ea1124268ea11]:=by decide +kernel
theorem a168:Q 1344 [0x4ae692495492592,0x4920ccb8d442c149,0xe28ff04bc2b00000,0x607400c663e08,0xe0ae148f2aa7268f,0x784b8a7ee4984502,0x912b22ab1e4152f8,0x224ccc3e11eaaff1,0x47f507d1df897b50,0x4302247004043000,0x9a00018e7c4aadc0,0x3a080d4aeccfb2ff,0x69b88eaaf1594be5,0x1bd40f473da6e4b0,0x826a0008610d00,0x93554e020b2d50a,0xa7c002de8e04fef2,0x7dfd35aa5c0a0000,0x110d1a8153f81344,0x5f0d0181527cd0d0,0xcb80cd422084ea8f,0xd432d20920860be2,0xf4705178bd1c5e8e,0x97856003705f004,0xc15340000044342a,0x130d4d00d98226,0xbee030d088213013]:=by decide +kernel
theorem a169:Q 1352 [0x904944e3,0xec04905120920989,0xb0e260c619357f92,0x4a25124926126825,0x1249d498492914ae,0x6924924844920ce3,0x8abdc42c14ee292f,0x4bc2b50a4955ae8,0x1a492508094d3e,0x9450a40004366fc8,0x64b21ea53786ee43,0xa49ca62b00002000,0xc2002429c189826,0x3194d9b7298aca78,0xe3e1ee1b7a8e91f2,0x992c034d156780c8,0x98270d940c25c034,0x41b0d940026873,0xa806cd0d08c061a,0x63d422084d1d4229,0x2492492484492110,0x66bc08c14ce2aef1,0x48b825e15a552490,0x8924964924224a88,0x31acd39a23ab9ead,0xf3690f34961315a4,0x924925734955ae02,0x8908434351567829,0x5c553e290704bc2b]:=by decide +kernel
theorem a170:Q 1360 [0x2492432,0x49240a492a836c10,0x4026a4de688ed2f0,0xdfcd259b4a7ea2bd,0x9004104105128961,0x934f4c0209289470,0x4d44a209249ed12,0x8e249d4129000000,0xd04336030d940001,0xa086488685400683,0x9c89cb4bc2a0d069,0x24c34c7ac318361a,0x6327508804948124,0x12103b021864b0fa,0x6c304906a0882492,0x754482484d618931,0x924e04c600080820,0x10080899c465a00,0xd00e60426b0fac1c,0x47505508801355aa,0x2030d96f9700,0x2208601221a15068,0x39811870e6150883,0x4da53e18c946130d,0x31ea112750880000,0x634a61534000092,0x1a15000d21a0e604,0x31c86844910d08c9,0x2431c2198f038c6a,0x3d2486385326631c,0x21e90c72d5fd837e,0xb57e10f4c1386e31,0x98f18e18c9d61b89]:=by decide +kernel
theorem a171:Q 1368 [0x34d00,0xd004c15340000044,0x342a00130b4d0091,0x186844109809a49,0x4408c410cf388eb4,0x72a3cb758792f504,0x800cd30201008381,0xd01808358f92cef9,0x223acfc564950e4d,0xb1e4d60e492c2000,0x82200008000565f1,0x3b8004021a832c01,0x58bcc21a85a11291,0x4924824924aa4844,0x12e7023159b812dc,0x16c12f515a4944b0,0x675c08c564e2b2f1,0x947825e93e2b0056,0x4e01cc01318e8540,0xa44345a0d1401,0x290a8a0410d16bb2,0x98e84693d81da492,0x4124a26f49255007,0x1ac7d0673c08c14f,0xe2b1704b1833ea2b]:=by decide +kernel
theorem a172:Q 1376 [0x34ad3e33df3427,0x82b95af83947c258,0x184ba5c086a01001,0x29ab5f082c8a690a,0x90a9249582d6ae93,0x490a924a0a034924,0x804928128810c000,0xd34034013054d000,0x110d0a8004c2d3,0x4098226b4e030d08,0x82130130000305f0,0x4c8000040013200,0x12605a174b841f6,0x1640034013054d00,0x110d00013569e,0x2e9735a604101b01,0x801013068069a0d0,0x20000004400013,0x54502080d80c088,0x21300034d0680260,0xa8a00000221a0000,0x1004101b01801013]:=by decide +kernel
theorem a173:Q 1384 [0x9002baf500,0x40040574e0800040,0x1ae7c410d0522802,0x82899f9f024c240,0x7810503810b0313f,0x8326063bf489ae5e,0x40820c04148a491,0xef475547a4a7ff5,0xad71e2b87ca6e749,0x24915a82924804cc,0x6344fe924556fe12,0xd5220108002b7780,0x2911044802802,0x522954aa452a914,0xac54c6d3492aaa49,0x4552492402494090,0xa555adbd545545,0x531dceeaa36a2aa2,0xa9a43b5546d0590d,0x144d34f68a492412,0x4a24901190cfb811,0x82a5c56ce2b6f04b,0xc2b000ad9c013097,0x4ba40017a380a201,0x800960020b229a]:=by decide +kernel
theorem a174:Q 1392 [0x3000004100000,0x6e84a6050180069,0x18402935c78803,0x1008349008039043,0x4192401882095f7c,0x1002910080050828,0x2800006be7000,0x86e1020b2d541007,0x269a11051208257b,0xf2400182095ebc10,0x202620200018000,0x6191806530280c00,0x9200c00c003480,0x60610431c811924,0xd3412082451f3402,0x3b0404a44400015e,0x78104000080af1c4,0x50e20001aefc0823,0xa1572eab7f524934,0xd0416482080cd048,0x2095db88682b5101]:=by decide +kernel
theorem a175:Q 1400 [0x24924c53,0x9241248b59ad3724,0x1d092641a2dfd96d,0x81566186d341b477,0xf8589e30b11f6042,0x7a68a7f024cd69db,0x6db5d81724b0fe49,0x5afc24d54f34a03f,0x2c87249bbe6074c,0x7b8ec914f9361bcd,0x617cdad84fa920e9,0xad37b07f124da6e4,0x9ef5a6f8f692496a,0x12490013c925357e,0xe9240240553ea008,0x10d400b05c00058,0x1f26b01c4350b700,0x10592a809bdc015f,0xf8001023a0241401,0x580082c95400104,0x34001610d0009357,0xee10596a809000e4,0xaa5e418482006601,0x882c1041002b5101]:=by decide +kernel
theorem a176:Q 1408 [0x82,0x800137b800004086,0x8068010b70810596,0xa800040803406401,0x8435000498f685a1,0x6585949a6944120,0x92480606c1f123af,0x8240080980400208,0x2c7708455e208,0x21a801637c0758ce,0x85a1129140000410,0x10004021a22a71,0x21685aad5000410,0x2c5f0811000a09,0x6d3a981b15d04415,0xaa010a900a000201,0x4c25b4e300020,0x82b92a94934d2080,0x182082080148802d]:=by decide +kernel
theorem a177:Q 1416 [0x6db568f55,0xfe07023b374a0bb8,0xa63bd81a41c08ef0,0x2c109eb69a41c0db,0x81609b8a60d348af,0x5a09b4da3bb8bc1b,0x411d82e82131ddb0,0xe0db68000000001d,0x44f9e08e0ae128f,0x2bf726d8f84b0410,0x81a606cb7031070,0x20c06024b41e488e,0x91592557936c7936,0x57924b0010c000c7,0x3e200009aca78008,0xc80418202d4bb40e,0xb1182c560b2a9ec,0x9fb25c164b0010c0,0xd56e200009a064,0x6716403a080b51e,0xcff82c460bb23c16,0x54f9eed8f05e10f2,0x41598c572592b3fa,0xabe698173505eb01,0x701726a74c0b8ecb,0x602e9058ac572dc0,0xbb6c8f80ba69d302,0xe3ba9c0ba4f60bd2,0x9f02f02c17957c02,0x66944920d810c4,0x8ebe08002b51120a,0x808cac00000b21,0xe4d63fa16841648a]:=by decide +kernel
theorem a178:Q 1424 [0xdb64,0x84e09b5db65929a,0x2b7009b2ce7a41c8,0x1b6605cc53482d71,0x7ac36be1d2000000,0x9d0411c15cb37e,0x15bf2c3fc6d8f84b,0x400410608,0xd1bc11c15c2b5e58,0x6e4d9af096000000,0x8b1c007411a2f8,0x239663c2b3e585e4,0xdb1f30872702083a,0x598afc10703010,0xa325a27244765f8a,0xc92b1c9b63c9b33c,0x925c9208cc901cd0,0xfe11e15e2afc9b63,0xf12f5a6ea0ae4924,0x1358a4902922b788,0x56a2b31e4d69b8b2,0xfe9d04d61334a792,0x655e924aac749689,0x2497ba24908ca58a,0x1996a7da177446e9,0x56ee96dde58eed7f]:=by decide +kernel
theorem a179:Q 1432 [0x2,0x4904904920828c34,0xde0460b171637825,0x8c19e0ac00000000,0x19d2011a67823858,0x7cb19e0af5b1f096,0x104b45c0004b3f,0xd08b3c4658008604,0x26cefb33c4744104,0xd565aa4920928924,0xbd0232034be0460b,0x7162f82d825e158,0x200040208cc0234,0xaf0470aff962bc2d,0xe15c25a490492512,0x4808c80d2781182b,0xdc589e2cf704bc2b,0x492c924848b1d248,0x8c80d2381182bbc,0x588e0b6397ad7f50,0x14a2bf0440d1f88e,0xce72b9cb767792f5]:=by decide +kernel
theorem a180:Q 1440 [0x190,0x62608d57c15cc71,0xe168f2c07c728784,0xb00002acf1040000,0xe81308cb4001263d,0x88ea0a8426ab2d52,0x4920928924046435,0x4e0460b3f15ff82d,0x825e15a4904925ea,0x412084a1a8702304,0xb05978b21c60cf05,0x6000000000ced046,0x9fe08e0ae164f2c7,0xf26d8f84b000821a,0x1d1308cb00093,0x1ec4742135596a92,0x4ae6824924901194,0x13c71683885820fc,0x16c12f0ad24824a2,0x4901190d3b81182c,0x7c58ee30cf04bc2b]:=by decide +kernel
theorem a181:R 1448 6 (p [0xb43c0abdc01347,0x42a05000008868b4,0xa00982a28104345,0xb018e8441098b401,0x37f81455de009a3a,0x1502874000110d16,0x8143a1d02c470ee1,0xa03020868b6031d0,0x88213168026ff028,0xab9c0134742a050e,0x8000221a2d028743,0xa0588e1d8104345b,0x18e8441098b4514,0x5ab7c5145855058a,0x28a28a88a0374516,0x11406ec2882c535d,0x4944806afc5a1e35,0xef160b8ca3c12f0a,0xd2492ab5c24924bd,0x412084a1ab704b1a,0x82d3c581e306782b])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (A (s a34) (s a35))) (A (s a36) (A (s a37) (s a38)))) (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44))))))) (A (A (A (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))) (A (A (s a50) (A (s a51) (s a52))) (A (s a53) (A (s a54) (s a55))))) (A (A (A (s a56) (A (s a57) (s a58))) (A (s a59) (A (s a60) (s a61)))) (A (A (s a62) (A (s a63) (s a64))) (A (s a65) (A (s a66) (s a67)))))) (A (A (A (A (s a68) (s a69)) (A (s a70) (A (s a71) (s a72)))) (A (A (s a73) (A (s a74) (s a75))) (A (s a76) (A (s a77) (s a78))))) (A (A (A (s a79) (A (s a80) (s a81))) (A (s a82) (A (s a83) (s a84)))) (A (A (s a85) (A (s a86) (s a87))) (A (s a88) (A (s a89) (s a90)))))))) (A (A (A (A (A (A (s a91) (s a92)) (A (s a93) (A (s a94) (s a95)))) (A (A (s a96) (A (s a97) (s a98))) (A (s a99) (A (s a100) (s a101))))) (A (A (A (s a102) (s a103)) (A (s a104) (A (s a105) (s a106)))) (A (A (s a107) (A (s a108) (s a109))) (A (s a110) (A (s a111) (s a112)))))) (A (A (A (A (s a113) (s a114)) (A (s a115) (A (s a116) (s a117)))) (A (A (s a118) (A (s a119) (s a120))) (A (s a121) (A (s a122) (s a123))))) (A (A (A (s a124) (A (s a125) (s a126))) (A (s a127) (A (s a128) (s a129)))) (A (A (s a130) (A (s a131) (s a132))) (A (s a133) (A (s a134) (s a135))))))) (A (A (A (A (A (s a136) (s a137)) (A (s a138) (A (s a139) (s a140)))) (A (A (s a141) (A (s a142) (s a143))) (A (s a144) (A (s a145) (s a146))))) (A (A (A (s a147) (A (s a148) (s a149))) (A (s a150) (A (s a151) (s a152)))) (A (A (s a153) (A (s a154) (s a155))) (A (s a156) (A (s a157) (s a158)))))) (A (A (A (A (s a159) (s a160)) (A (s a161) (A (s a162) (s a163)))) (A (A (s a164) (A (s a165) (s a166))) (A (s a167) (A (s a168) (s a169))))) (A (A (A (s a170) (A (s a171) (s a172))) (A (s a173) (A (s a174) (s a175)))) (A (A (s a176) (A (s a177) (s a178))) (A (s a179) (A (s a180) (s a181)))))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=k1 B p10u2d2 p10u2d3 1454 11
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d2 i n:=d2 Cp10u2d3.safe ok
theorem a0:Q 0 [0x603018,0x3de030180c860f3a,0x2c1df29f0c060eb8,0xc060301f203458c,0xca7c301acc060321,0xf2334d82bfcf28b0,0x194f8603598cc678,0x5b94f87caef9741c,0xf071dd49e4c1bf74,0x1b7741af069c660c,0xff2b3e4197e79063,0xf9e4187e467cf20b,0xff2b305dd77c802f,0xcf20b78cc167e466,0x9b057c677838cf90,0x17f9861841578610,0x53e1f51541478413,0xf81a30c30c3abf51,0x57570acf5609bb23,0x3861d5a0e157570a,0xcf919fb6e7db9e8b,0xf576ca6c6643e1a2,0xc12f451049c11f47,0xd045d169fa8fa8c0,0xd1f507eaed159fa8,0xfa8b2ab41acd159f,0xa8341a3cde0f0304,0x3fd59fb6e7db9f03,0xf59818cc1608381f,0xe0bc982c0f73da2c,0xef4581ce06f81ae,0x67818e33198cc67,0x319a2c668be18cc,0xbf198cd1633458c,0xd17c319816e05781,0x4e8b818cd67c3818,0xcd17c381813e28a2,0x812e28a0478a9314,0x5f51198a28a2acc5,0x598a2fa880f91566,0x2acc51611407cfab,0x35d810e2acfd5dfa,0x3359f0d9e4d3407f,0x1dcd64d64d01be0,0x66cbc334067e7964,0xd64d81aae54d9ab3,0xe79e791980be33e1,0xf2b36536cc0d9978,0x6caee069b4daacf6,0x2b809ee808e7b00,0xfc03775260179ee0,0x777b804fcf3cf3ca,0xcf9007e06ab19f3c,0xf233d5f200b801fc,0x8cf0b7e466003f2b,0x319c0c67cc0d369b]:=by decide +kernel
theorem a1:Q 8 [0x8a217b85de8fa8,0xfa8fbab45a70347d,0x41fa8a2b3b73d955,0xfa8341a3eead06b3,0xe4187f7df757eaee,0x7eb3036537030b9,0xc50b7c5498b33145,0xb5c51458559d8cd,0x515662acc5598ab3,0x19859fc803e28ab3,0x14559a2b3b73cde4,0x51611407ca288cd1,0x355603e180c06163,0x80c060364d45857e,0x329f0c0615b80c0,0x7c30180f86c9a334,0xdf0c0603e4d458cc,0xa7c301acf86157b2,0xca2c0653e180d670,0x319ca9b6577c854e,0xea4f9772614fbb78,0x3ba14b8ec66147f2,0xb3e4197e4287e566,0xab5df200ff3cf3ca,0xaf919a6f87cf233e,0x467c8cd5633e557c,0x8a28a13f8a28a284,0xee284df0a2331451,0x45145598ab3f4501,0xf22acd6708a03e61,0xf4662c3abf57603e,0x1f2133f3c8a28a12,0xf8a9314257145152,0x70da33145598ab31,0x45145418a03e5061,0x278ab319848e2acc,0x559ace11407c82df,0xead0633179e6186,0x108fe186156d5423,0x78422f089c21f861,0x86141c2aeae159ea,0xc217e4670c28359a,0xcc8633059d068357,0x570acd170f200790,0xf868b083c5145081,0xc5498a0ff8a28b0a,0xaab545598ab31451,0x4544537915662acf,0x907df9005c51506b,0x359f3cc288cc5e79]:=by decide +kernel
theorem a2:Q 16 [0x10c30884f0e31,0xf0c28b4cd61e3a39,0x4fc30c30fb0abab8,0x566c852f0c2ac2a8,0x46f0acc860d7fbea,0xa0a3c2b303dfd640,0x2f21f0c41f105d59,0x9aa93b5a6b3103d5,0x49a2d359880eab4c,0xf61ffaa935550fdc,0x3ef551551699acf6,0xaa36a2aa2acecd1d,0xa36daa83ce0d3a28,0x9ed13406f3d8cc16,0x1f387be1eb879e0b,0xf1cf61afddef94f,0x8cc663319c0c668b,0xafc668be18cc3bf,0x198cc22755a2c668,0xbe18cc3b781c0d16,0x334581ce3359c0e0,0x777ba2f87030ebc5,0xe9d661cf8a93143,0x970e3c3871526286,0xfe2a4d10ddc5498a,0x28a1b78a28a1b3a3,0x94faa1afddef94f8,0xa28a2a2a80c28f14,0x5087d5077c19f451,0x3bc534027145143,0x57145598a1a78a2c,0x288cc51566b3145f,0x4501f228b08a03e4,0x5598ab387562ccc0,0x7c3e434787d198bc,0xf22867e2a4c51450,0xcdc514586d198a2a,0xcc559a0c32f15663,0x30c9f9065c559acc,0x515062acc07c3e45,0x1611407c831f0a0c,0x662f3c8a28a18f8a,0x28a2acc549c288cc,0x514514d77a7fa280,0xf914515662ace114,0x7cc3e8cc58757ea,0xec07c3e431767914,0x30f152628a2860e2,0x8a2a4e1546628ab3,0x15668aec5598cc2f,0xf156628a29aef4f4,0x455980f87c8a2c22,0x80f9875688cc5379]:=by decide +kernel
theorem a3:Q 24 [0x5,0x2707b028f8000a2e,0x1d80c558658e4720,0x391c920ce420c7,0x2391c8e60cc66bb8,0x330516ab143c0833,0x1cc1390838331cc2,0x6721064aad075315,0x266b144b71451615,0x46628a28a2a22ccc,0x7c3e45598ab3156,0x62acd66283c3ab57,0x573313fc07c3e44f,0x714584501f30a233,0x14d558a935989de2,0xa4c5598a9345762a,0x4c1693139c4df152,0x62a4cd62895e28a2,0xc2a82c5145145445,0x1ba28b08a037614,0x41629a7b14514457,0xbd3c51610fdc3e71,0x450d5c50cdc5598a,0xb31450bdc501e4c5,0x9fc5095e108fc50,0x7fc060f7e4c1bf14,0x277144d759899f08,0x46e263ccc07c3c98,0x97f0824e0838a03f,0x80ae25b895e22788,0x5e21387de1ef86de,0x253893e18f860e17,0x785ae163853e24b8,0x91e24388fe23b88d,0xe23382ae08f81fe0,0x4b80ee0278ab3152,0x62acc549c2bb1526,0xb117c5498a28a22,0xbde9e28b0e31ea87,0xae28a28a2a2280dd,0x14584501bb0a20b1,0x4d745145113c5152,0x77e7c28879e28a28,0xa28ab31567e8a03b,0xc1c514509dc559c2,0x280c1b78414ff726,0x2c20a3fabbc981ce,0x2888ec808e2acc54,0x98a9359887e2a4d1,0x5daad305886e2a4c,0x514510bc515277e7,0xc2a82c50d9c51451,0x52688a0374515270,0x8a03761441629a7b]:=by decide +kernel
theorem a4:Q 32 [0x33b8540cd,0xe1d0333802688b06,0x30a8e47239000044,0xe420c7283197c73c,0x8cae106391c81620,0xf22c72399c8cf508,0x3e596038f9e67210,0x7019c8f4145841c9,0x64f80b96fbc9353,0x8671978670647833,0x83392471cc339ce1,0x9ce60cc07c383383,0x3803dcb8c63f9c8c,0xc6379349c8cd979c,0x786719c339cb8e07,0x39c339c80062f0e8,0x189c3a3260094ce4,0x32c72391c8e40e40,0x7189c8418e79598e,0x473c8c3e391cc19b,0x8c6171c8e5c6ab1c,0x81cc1989c8cd971c,0x73908371e3ce1072,0x4183e230607905ff,0x8483adf782fbe55c,0x9c460ce49066483,0x86739198bdf86739,0x883833833198bcf1,0x1de828b558bbf866,0xaeae7233175e419b,0x8e619ce70ce72498,0xcc78673919d4c90d,0xa0ea739d28cd3786,0x633b5dc1041173c1,0x445c716fc1245b70,0x4764824824aac109,0x82882ab25c64aac1,0xe490490490d828b7,0x1a0dc778393cc0c5,0xaf05168ccc981828,0x93e82ab71f20f24b,0x8dc60b8e06e3c83c,0x955aaf52437caec9,0x3198c955921b2436,0x4aae482d3c05c167,0xe4981c338cbc3382,0xcb8cc58f83383392,0x426619ce70ce7306,0x706706633161e0cf,0x22c155ce466b3934,0xc339ce19ce4662bf,0xe2672334d92ab9ce,0x1992ab000aee0502,0xb7802b3874080ce4,0x22051c80391c8048,0x8c8418147239e455,0xf1c8e4559cf41558,0xe472041190832795,0x58aae39833267233,0x4d921b0830410454,0xf04dc41c54704904,0x904764aac1099233,0x453f05560aac971,0x92092092ab05164a,0xac1e5c7cb8c53726,0x609a4a0d94d82ab,0x516ab14bc971b8c,0x171c0dc78f3b8c66,0xe3e4941924aac90d,0x923325564aad0753]:=by decide +kernel
theorem a5:Q 40 [0x28a2903e2a4c5,0x205c5145455198a2,0xacc5598a28a2a2a8,0xf915662acd15dab,0x3319acc80f145845,0x1f28a233598ab33,0x7992100f1183ffc9,0x303adf783bcab813,0x833833924241c339,0xce19ce620e0ce0ce,0x220a2d563c7c9a61,0x9ce70ce7389c339c,0xe19ce490da0ea739,0x9cf2cb4511fdc7ef,0x47d47d47d1f9d11f,0x7e068a0d07ea3ea3,0xeead159a2c668341,0xa0d07eead06b3e46,0x7efbeeafd59a2fd6,0x53633b89c677138f,0xafb61f3d463e3e1d,0xe1eff0ef0071edf0,0x381c0b0517997917,0xb9c8bc8b05c60e07,0x28bc3371a2f91eb,0xf720a2f91e9f22c1,0x45aaea6e31e7dc63,0xcb82abc8b0516ab1,0xe3c171b8f38f571b,0x2c145820a2c14582,0x8b05168b65a2c763,0xc38efe3bb8ede3b6,0x98ece3af8eae3a78,0xec7471d8e7eabd47,0x3745ccd16397aac7,0x2755a2d568b55a2c,0x71f1c5d66387a2c6,0x57558e0e37f8dee8,0xb99aaea69b558d6e,0x343a2c63fd461755,0x8bbeab55aad57535,0x58a1e001bbc0a304,0x7000c11c0dcf019c,0x8440a390001c8e49,0x119083028e472051,0xc8ab31cf236fc418,0x2ab1cf3046420e13,0x391ec1992ab8c8cd,0x36107cdaee4aac20,0xc0036b8140d9e1d0,0x363801d94ce42205,0x1c8e472000e31190,0x831cf235f8e45598,0xe45598e472058837,0x18d6ee31abc73391,0x9ea3de57639e608c,0x841f2cb83371ce47,0xae381841c906a783,0x4fcb7de49a9d6fbc,0x1a5f6b1971070672,0x48e3986739198d1f,0x8673983387570670,0x6721c83718d0f866,0xaeae723319fe471f,0x3ce96723365b8dc7,0x86739c338cb8e071,0x97a519a6f0cc66cb]:=by decide +kernel
theorem a6:Q 48 [0xe,0x43a00263c3a32600,0x9a7219639e566391,0xc8e4720aac72391c,0xf24c380002272334,0xd8e472391cc19e45,0x8104e420e0339083,0x5161060025fc3a3,0x26064c12ee04a672,0x196391c81c8e473c,0x92de038c4e420c73,0xcacc7205883718f3,0xe073066232334d84,0x18e473066e345841,0xf2cb8e39c8f5c703,0x831451496714525,0x7c5255c5161253c6,0x64a38a2acc5598ab,0x359927e28a831467,0xc8a2ace1d5a0c07c,0x3e5762acc559c3ab,0x41ccf95d926e8341,0x8cc5e79c2dc00497,0x874124e1d193004a,0x672196391c8e4720,0xe31390831c8e61,0x23e399c8cd3639e5,0x66391cc19b8c7970,0x209c841f2cb8e39c,0x841b8f5083e5d245,0xc90f752793241dd2,0x3fdd23dc8ef1991c,0xfcacf9237f9e79e4,0x8d7e467cf2467f2b,0x3231c8bfe465719a,0x6f87cf233e4669be,0x461f19de0e33e453,0x7e40045b874115e0,0x45387603390cb1,0xc8e40007239e489f,0x244e420c72391cf2,0x413c1982ab007239,0x82721070664ce467,0xa841c1992ab083e5,0x764aac20f9748972,0x23ddbc1ddbc1c887,0x7487f21dcf63321b,0xf9e79e7959f24339,0xbe42bc0f919f3cf,0x3cacf9213c67c8cf,0x9198bcf03198b0fc,0xacc67ab81908fcac,0xd6703e40041f8741,0x6e05041780269c8,0x547239028e400011,0xd0831c8e60cf22e,0x7233d40a391cf241,0x3c4722c0821a1070,0x19c8479998213083]:=by decide +kernel
theorem a7:Q 56 [0xa8f028c,0x981c82a1c080ce42,0x2051c8e790091190,0x83028e4722acc73c,0x94fe3902c4182ab0,0x208c8418e4730661,0x171919a6c20f965c,0x26723d25561060a7,0x70e800a6f028c980,0x253390a8e79299c7,0x3c91be391cb8ca5f,0x1cce46652b841f3a,0x81473c949e39e407,0x18e61a334d8418e4,0x5598e47205883718,0xe4e0410d083e5971,0xc73908b8d5610600,0x291c0a0a3f000e43,0xb019c8440a390032,0x432446420c0a391c,0x814722acc73c946f,0x3d055600e4730464,0x20e13391ec1992ab,0x8c8cd36107cdf2e4,0x86c20c145e1d0014,0x4e05050f801d9a72,0x151cf250b8179598,0xe4720aac73391994,0x1e15e666051cf250,0x38019218239868cd,0x36106051c8e40b11,0xc8b02086841c1983,0x3908821308304104,0x9ff051c41c9f7049,0x4904919823b2556,0x84c14415592e324,0x107931921b0516e3,0x41b8c8d726060a24,0xfa0aac919fbab051,0x6ab27bc971b8c124,0x66e3e5c70371b2c9,0x2491992ab2556486,0xc90d92ab2436aba9,0x92abe59609e70e84,0x5804ef85464c0130,0x2e720a639e49d71c,0xf23978e472391cce,0x4664e7841f3a8547,0x20720720f2639c84,0x181472390a828e45,0x81043420c1067210,0x6084c145c19c84e3,0xc01cb7de4981c338,0x6e19c26fe00c67c3,0x833906720cc99391,0x9a6e0ce0ce0ce00f,0x22c155ce4664dbc9,0xa619ce70ce723326,0xbf1386719c339c92,0xab9c92ab25566a6c,0xd269c99f359265cd,0x64d0d84e54d9acb6,0x6effe6eff64d4db2,0x6a6c37cf3cf268cd,0x17ceb77fb2c8cf99,0x536caed36cb1986e,0x54db2bb0dd4c3753]:=by decide +kernel
theorem a8:Q 64 [0x2485eb979e,0x5e3c46177f30af90,0x11d9bb58132c1d97,0x118553c921330ce7,0x38373590c23de10e,0xf11de823a3eb7dd5,0x1f9e725db975f269,0xadf79ce9632c9275,0xbef39dac0d921b8c,0xbd28cd37197823b2,0xf22f3b877c974f95,0x1db4e91df25cfe74,0x11df25cbe1d823b5,0x5eb8a6eb4f6c5c7e,0x54b872dff03811d9,0xa08ef14f2b8760d2,0xe0702c109e05d24,0xa7d2477827bca828,0xe058ec73f069a753,0xad2cb0410476084c,0x1098ef50477242dd,0xe52dbe02e16cf24c,0xcbbdc6777bc19c1,0x9c921330ce738673,0x9833833833833d03,0x5571d0596bf2698,0x6739c339ce270ce7,0x3867392557157866,0x4aac16afc969e1d0,0x58f968e59f82cdf2,0x6597874164e1d075,0x7f0e800b1f02ba58,0xb82c3c00ec2c1f4b,0xbdc6777b814153e0,0x8868658251c11,0xce086f02c470e6e0,0x41196197018cb088,0x2130cb0015fe051c,0x87464c0134e42239,0xe4acf00004464677,0x7f8418e4723902c1,0x9e458e472391cc19,0xe45841f3a8104e42,0xe03391e828b0831,0x451566295ee295de,0x28a2a2a8cf514514,0x51515407c3e714f1,0x5662acc5598ab387,0x56accf9c53cae714,0x541aa33e5144662a,0xaf9056f87472015a,0xe1d193004d390cb1,0xc8e472390556399c,0x8cd3639e4acf0390,0x39044e420f9d4723,0x91c8e60cf22c0827,0x2107019c841828b0,0x832b1cabf7527c95,0x6eee4caaf76f0774,0xaa71d8cca9fe567c,0x91bfc952fcacd56b,0xbe472f19ddffc3e7,0x9293f9e4a0755f23,0x3bbff9261f9e467c,0x8cf919aac67caaf9]:=by decide +kernel
theorem a9:Q 72 [0x1,0xa9e6a3993e637984,0xe60f97de5f397ae5,0xe3971e5bb96de58f,0xb2cd3f599a6e6979,0x51e537948e51393f,0xe4ef938e4cf931e6,0x9392be68f9a2e687,0x910e683acccff1f9,0xccf733bcce7337cb,0x1f6599ae3778dae3,0x538cee3278c5e307,0x8b9e2d38aee2a78a,0x4ecb1c8743bc999e,0x1d1c8762af0ee3a3,0x3d4006639a65f831,0x9c0134742aeb2c0a,0x1d000044345a1d0e,0x8740b11c3b0208e8,0xb6031d08821303b1,0x5662a4c532dd6665,0x78a9315662a4d15d,0xaad305ea6538a28a,0x62f8a28a8aa0bd45,0x2c5c51451515406e,0x8a28d3ea82dd4510,0x58a69ec0064f8141,0xcc86042e1e6a1102,0x8c98c98c98e47206,0x20e2322f07193149,0x67193c9920e32629,0x2be39c9992e08970,0x2c1fdf0071d9c608,0xe06c796fb8199e33,0x6fbea2f07c9b2c60,0x8e333fe4c8f96fbe,0xe8b8c8cd362f07,0xc9b2e0b8f351ee20,0xfa865990e63f98ee,0x63798ce62f982e5e,0xf977e5bf96cfa961,0xecbc995df932abf2,0x79328fca1f27df27,0x6fb932f93d72662b,0xe4cc4f22bc88f20b,0xc8171ffc7ef1edc7,0x5fc11cc4730fedf7,0x30dedf7d726cb181,0xc5bf167f515bef97,0x151f5147d96390e8,0x77930bc0aea4c721,0xd8ab0ec7467a855d,0x69800c270283990c,0x9857e9a8540a1d0,0x44345a050e874,0xb11c3ab8104345b,0x18e8441098b4006,0xf814182e03a0380,0xcd4220517838000e,0x472488c8c81c0a08,0xff1783814114f783,0x910e3914c0f9e823,0xa78030471cc1190c,0xb82ff9330d71ecb7,0xdc955cc35c67a8f4,0xc07b5dc90d8658e4,0x3a1de4bff02ba930,0xef25fb874155e1dc,0x7467a855d69800be,0xf34be70282f7c074,0x734742aeb2c0a1d,0x74110d168143a,0x1d02c470ec076086,0x8b6031d08821303b]:=by decide +kernel
theorem a10:Q 80 [0x1147df7,0xdb5fd135fa8fa8b2,0x8db73f4f274777ea,0x3ea32b46d49a293f,0x6db5195da78fcacf,0x17f527edb9f6e7ca,0xfd95fa0ba182e505,0xca787cae51dca3bb,0x95e53582cf0739cb,0x2b3bfc7677b8ecee,0xf3b9cedf0582ced7,0x1d82c760b3b3c767,0x6382d2675f9d6e3b,0x9582d2674fcac163,0xb36fe576bf8a28a2,0x8a9314d628be8a03,0x1451453abc5358a2,0xfa882f0a7145498a,0x93145b6d05ba753f,0xb6bf8a93f6d7ff41,0x6933a7e56e9ece97,0x959d1f2b0dcac367,0x43cac372bbd9c366,0xb39fce7739bce673,0x97c372b395ce4f95,0x9c8e71fcace3738b,0xce27387ce17959c1,0xe7039ee566ff9bee,0x6f79bcf2b377cdd7,0x499b9e6e3cae572b,0x95cacdbf95daff2b,0xb5ff3ef451b7df51,0xf67689afd45d45d3,0x6dfd47d36bd1369f,0xd46568fb6db3b452,0x76a20bb4d9ff677e,0xa4fdf416ecaed7fc,0xfbc3ac8353c0a0c8,0x7004d390a81473c9,0x56e0000845c34669,0xb08302f2b31cf26c,0xb8e472391cf26c7c,0x19e19a2cd87868cd,0x36107cb2c0a391c8,0x16239160410d0838,0xce422084c22c3bc,0x9afe0575261de4d7,0x70e8e43a0aac3b1d,0x199ade1575a61d64,0x1a8e05063f80268e,0x8540a1d000044345,0xa050e8740b11c3b0,0x20868b6031d08821,0x303b00198e6997e0,0xc77001b0bcfd3597,0x50cb057f82b5c723,0x9000044269c6a097,0xf0493822dc106f08,0x7c3df8c98e4114e,0x3996fbe359d166af,0x8659aaecb0209a86,0x5c066a2f970750cb]:=by decide +kernel
theorem a11:Q 88 [0x514,0x5145145498a6bf45,0x18a28a28a2a4c54,0x25e1441628a9349c,0x2282c549c3e82c58,0x677edafe0b3b1dd4,0x23e57e8a28a9314d,0x628a28b68a031454,0x21c5358a93145161,0x41fc162da83b8a93,0x5a0de2a4c549a4e,0x114162a4e19dda0b,0x3b5c5383ed861861,0x861b61567709ae76,0x833bb0c33b86186d,0x417d59dc282ba09e,0x823c30da93498eed,0x3efedb559dc2931d,0xda703da3b377ed40,0xfc5145498a6b1451,0x4545501aa2a06e2a,0x5e28a28b0aa7b54,0x5498a9305a04e2a4,0xc516d49a4c162a4e,0x1441769ed105dd6e,0xb94172cae51dca3,0xbb95e53582eeb740,0x7e595a02e3b403c7,0x6803dd6e7ff82c16,0x3b0582d2772b8ee5,0x63b058ecec705a4e,0x560b1d9bbe0bb5fc,0x5145498a6b152629,0xac516df407e8a7fb,0x8a7f78a7f38a7ef8,0xa2c27eb82cfcf152,0x62a4ed3f1c5498a9,0x3152769f7e2a4c16,0x93b95e1b416e9bfe,0x6fbda933edd266b4,0x99acfaf3e9ee573e,0x7cf973e3cf873dfc,0xf773dbcf673d7d26,0x933d5d273b3c7cec,0xf3a9cdef379cd9f8,0x61861861b73fd455,0x9dc26b9d9e9eca30,0xc309e8f0aa89e7ea,0xcee13cde568c30ce,0xed8559dc2931dc33,0xbf6dcfb73c77edaf,0xf2bf4766df8ecf2f]:=by decide +kernel
theorem a12:Q 96 [0x145145358a93,0x14d69347fc516d14,0x628a6b358a2c288,0xba21e8738a28a938,0x676282c53f9c5498,0xa9386776b4c16803,0xba8fbc3682c539bd,0xd14d62a3de28a28a,0x28a8f38a03145477,0xc535a3ae8e78a817,0xa38e8df8a7f78a6b,0x358a2c2883a1be28,0xa2c22dd6e29fbf0d,0xccf0714e6736dc51,0x45145145498a8dba,0x35e8d3fa280c5145,0x17357bf3e1450d71,0x45145498a8cfc22a,0x3e29f0f09e8fe9c,0xc58677ea32e733bb,0xc5463ce5ff45358a,0x6b14514514544501,0x8a2a4c535c36bfab,0xbb9518714d628a2e,0x6af7e7c2aca28a2c,0x22ca29eff0a328a1,0xb46186186187d455,0x9dc26b6518618614,0x704fb5fe568c30db,0xab3b85272b84f77,0x57d56770a4e57eca,0xfd959c6fea2feaee,0xd545dd555145bd15,0x5154d55167457d26,0x8abaa817a28a7a28,0xe89fabbb44dd12f4,0x49d11f54da7445d1,0xf441d1551c13ed7,0xf433d5429d141fd0,0x5f550173f5cf6f44,0xf3f44eff44e57393,0xd105a1fe0b94172c,0xac363b947772bca6,0xb43dd0ef439d0df4,0x35e595a19e84fe8b,0xfa1f82c168279ec7,0x60b3d9c7680382d2,0x6863a17f2b958ec1,0x78538eceef05a4e5,0x6723cac7671bcaed,0x7f15262a16e2e22e,0x28a28a2a2280c515,0x2629fde2a15e29ad,0x1b5fc5369c514515,0x1550a7427f45fd0f,0xc5150475500f3f3c,0xf5f4513bdc538fd1]:=by decide +kernel
theorem a13:Q 104 [0x514535a4,0xc517d140628a28a9,0x315287145851058a,0x28b08a0b15262a4c,0x549c33b45a603b95,0xed49fe1f4162caed,0x15277151ef152629,0xafd49bc535ca9338,0xa6b145497c535a4c,0x517d14d603145358,0xa28b0a2df28a28b0,0x8b28a6b87d9453a3,0xfd14514514d77a7f,0xa280c51451451526,0x2a4af0a20b145145,0x498a93845058a938,0x7d058b0cefdb5fc0,0x772b8a9395fa2a49,0xe29ac5498a6b46d7,0xf14d72a48e29ac51,0x523f14514d77a7a2,0x29ac0628a28a2c2a,0xca28a2c22ca29ae1,0xb73d194f0f14368a,0x28fbefa8a26bb73d,0x946d479fd47d47d9,0xda291bcad1f6db51,0xf6776a4e5769f5fe,0xfbecefdb5fe57eca,0xfd66f67f6d7f1522,0xf15177152629ac54,0x98a6b9522714d628,0xa28a6b14535a26bb,0x73cd14d628a28a8a,0xa1b145161565f4fa,0x74519450d9d0e880,0xc06030180c06c9b2,0x9aee570180c06036,0x4d1d80ca772b80d2,0x1f0180dd018ec077,0x2b94ee5701a4ee57,0x485d964760329dca,0xe0349cadd96f6766,0xd7f1520f150b7152,0x629ac5498a6b46d7,0xf14d628a9038a28a,0x2a229ae535dcae28,0xa28a8ab28a28b0ab,0x2fa7cfa28ca286d1]:=by decide +kernel
theorem a14:Q 112 [0x11188c4f7e,0x232505a7af219282,0xd3cf88932b051d28,0xed3c786ca9dfc924,0x863241d2c3654edf,0x4b0d92275f3029d3,0xe96273f83711724b,0x8cd2c674b1995364,0x98cc7a58ccb53243,0x6486f4b2eba596d7,0x705105105397051c,0x4369c7a70e0fa4b3,0x2b4dfc109a3bb265,0x60a24cac14410492,0x490d826920920921,0xb04278de6e4a6ee0,0x84c90490490d828b,0xc59059271c412437,0x8c0c36fb24361bd4,0x90db2bb24c663243,0x6486c90d921b92c9,0x626df259282d3679,0x2c94169afc970ec1,0xdc36535c9248632,0x66961ba586c92607,0x4b35d2c4d5e4974d,0x2c6657de96332a69,0xf898ccb7f3921b8c,0xe9490d8140a13470,0x2865d4cfc3219753,0x370e834535c05821,0xb0000c8340244642,0x2004cbc1a0406321,0x6190c8104647acd,0xaee486c332526332,0xdfce486c7a086c10,0xd82993821bc43698,0xfa62e086c995821b,0x27d95a61e086c109,0x86f7608249248248,0x28921b0426486c13,0x436983e297f92092,0xa5ee486c1d49941,0x4bbc36973938e209,0x21bc52df0da5ae4c,0xb8b21b4b3c92490d,0x921b2652436486fd,0xcfdc7a1109638443,0x2ea57e3d0e8664a0,0xb4ade02c109a3bb0,0x24a0d24464220,0x103612af80c0d84,0x581250cc1191eb2f,0xb92864926323d243,0x7ee7ee2acf187145,0x145445018a28a28b,0xaa0b17117152629,0xac5498a6b8676aee,0xc0772b8a9538a2c2,0x282c549c2882c53d,0xa22a4c547bc54a7c,0x535a36bf8a8bba52,0xe9478a85b8ab3c61,0xc51525f14548fd11,0x4062a40e28a28b0a,0xa87f8a28b08b75b8,0xa7dbc28d0c53a5d1]:=by decide +kernel
theorem a15:Q 120 [0xa050af3aba,0xeaef8575c1a2ab9e,0x15c756fd5b70ad78,0x569c0b159fca8642,0xb2e190000089c841,0x864291e158f06821,0xb09578004cac3cbb,0xde5bbdc0826a2d77,0x4fbed7780cd420c1,0xd422c0a050abf814,0x32eaaee050e81432,0xeaade0d6556780b0,0x5100000320d24464,0x22000190aafc0632,0x106196608c8f595d,0xc26323d92921b8cc,0xba8f59b5dc90d8f4,0xa050aab81432eaa,0x9e0d14d619755470,0x28741a29ae02c9f4,0xc8340031119088,0x54fc1a1900454de3,0x21078aa5e198ccba,0x8f595d865982323d,0x657725c6332ea3dc,0x751ecf64315278a8,0xfc9416a8bcf602e7,0xb8764fba51daa1f0,0xdf55079249319a58,0x6caa7fe961b25926,0x53df4b14efccb9ac,0x98b2ce96332bef1c,0x74b19d2c671d633a,0x5975d2cafb028542,0x9ce150cbaa6f8345,0x35865d535c0a1d1e,0xc05e5400c8340001,0x119088533c298e00,0x1345181986433199,0x751eb2bb0316598c,0x8f595dc06323d054,0x63d92c96297f2592,0x82d4b792c05c970e,0xc10dc36535c92484,0xcd2c374b0d924c0e,0x966ba58a57c9a466,0x54de274b19d2c649,0xdc674b19028f429,0x4e190cbaa4f865d5,0x11c1a29ac3a1980b,0x27d00320d0c8340c,0x44642214970a4786,0x4290e0451fe322d7,0x70c867151dc32190,0xcc9433199537318c,0x8f714b7c7a69acd5,0x1bd467517cd515d9,0x513d44750fd950dc,0xd50be5509c26a0fb,0x2a0bb26b2686cd95,0x366bed40f501d3ff,0x34369fbcafb4fbed,0x776594f9d994372b,0xed9b5dc3696bb2fb]:=by decide +kernel
theorem a16:Q 128 [0xd34d60d068,0xa6b0c2f8141acb0a,0xe110c8164b950c85,0x65c320d0c83410d8,0x340613c000106c36,0x54d8004d0d083020,0x86844d7dc061a110,0x4261102814308e05,0xcbac1f81432eb06,0xe0d6582f0e81602c,0x9609c000d0c83596,0x7c0c4464220d340,0x8b17ac4f19610603,0x3251191eb2fb0c86,0x64b8a8e332ea3d66,0xd7798c647b8ea3d0,0x2814302ec07b00e0,0xd14d617ff0285fdd,0xd6bf78142fce058b,0xefafaebe78342f8e,0x2f7e27210617,0xb706c5ebc298f197,0x2b2c20d48fd41a68,0x1161f8cb08302099,0x3083521df72f379a,0x841a5ffa8658140a,0x17a70285e7d7975e,0x3c0a1e6050bc3bcd,0x77f068abbbc5dbc1,0x4400000c85d9d75f,0x5d5c91390830060a,0xe0380c6584180190,0xba7c1350834ffdf7,0x13af2661ae107252,0x5747986bcba841ae,0x7f7f393a8558140a,0xd35737068a6b0b9,0x78141acae4e050c8,0x1606f2a0d0680000,0x886854320d81bc1,0x386cacb0a9b33006,0xae039a1a1060410,0xd089afb80c342208,0x4c04e23118b8fc46,0x6d7175c3e432571,0x1d2b051d2cad7078,0x6a2b7fc9248483a5,0x86e0dc09c9203807,0x86f06e22e4d34b19,0xc1b9c86df789d2c6,0x706e06c90dc0de0d,0xcbae0dcb77be572b,0x96f75bbd6e7c1357,0x7796df5b5d6cfcaa,0xd8eb5fad6eb57e5a,0x9c15a7f2a0ad2f96,0x8f55687c13cb3fec,0xacee0e07028bc33,0x59bd6676565fca63,0x82b2bac9eb23e098,0x2b1f86d637c334ab,0xf558bd627587c1c0,0xe01e1b0597866ac3,0xea0aa6ea7be07551,0xfdf69fbbec14e9c1,0x7505160ea97bea0,0xa2e4b2592ac2eb07,0xc964a0b581e4b017,0x25d2b04370d955ff,0x9249099a586e961b,0x2abef24981977bcb,0x77bc9a696332bef4,0xb19955efc4e9633a,0x58c921b81bd2921b]:=by decide +kernel
theorem a17:Q 136 [0x281432ee050cbacb,0x7814322a4c1beb2c,0xe1d02c0583e800d6,0x402446422006432b,0xe040632106041191,0xeb2bb0c8664a198c,0xca9b1eb2fb84c647,0xa486c7a0d3595706,0x8a6b02814329e050,0x6b2ca38143205928,0x28864fc2f8e19069,0x2c9b8361b2b25e15,0x36660324e0d64024,0x1b0d0a8340116778,0x6841810434226cce,0x130d0893a8440a05,0xc8f81432eb22e05,0xe814322a4c1a29a,0xe02c1440001a4324,0x46422000190c87c0,0x6321060064330464,0x7acaee13191ec949,0xdc6654d8f595d92,0x1b1e834d641c1a29,0xac0a050c7f8141ac,0xb1ee050c8218b7a7,0xc972a18ef068641a,0x86c1b0d958e70a9,0xb33018df001a4304,0x1b0d0a8004d0d083,0x2086844d99c3183,0xd31ea1104261105,0x1051058d7051c436,0xc67b18e0fa4cac14,0x4995828932fb3b04,0x268eec1049249041,0x34c6486c109e2bdf,0x92092093282c5f92,0x1b05164e38824cb8,0xb2486f18186df649,0x24ca486c90d921b2,0x436486c90d86ea64,0x86e5a9834d62dc1a,0x29ac1aaeec0a18af,0x28359629c221902,0xc9714d5c4fc313e1,0x67f0c834320d86ca,0xc4b854d998001a01,0xa09a6386854d9980,0x3a04c20c0821a1,0x135f60830d088213,0x47508c940772bc96,0x311f0072505b10f0,0x70170078760b30d,0x94d724921321b2a6,0xe49303a59ce9630f,0xf269a58cca9bd2c6,0x6561df13a58ce963,0x2486e32486e326a6,0xcd35b0de6b2c339a,0xc9b284cd699ad9e5,0x935934366b3cf268,0x6d172a6f9d596656,0x654db2bb4dbee50d,0xca9b65761ba9b353]:=by decide +kernel
theorem a18:Q 144 [0x341a1aa706,0x83596a7c1a086f04,0xe1b2ea050286a5c0,0xa0d65a8f06835935,0xc9704c0000218221,0xa150009a1a2d00d8,0x21a1135f70186844,0xd698213088a6b14d,0x62b50e29ac535a4d,0xa7f14d68dafeaeee,0x535b4ee28a28a28b,0x7a7a2280c5145145,0x455959628a29afdf,0x656542f45194d629,0xac36cc964b1a6f81,0xb9282da6792c05c9,0x410986f772492133,0x4b0dd2c3649303a5,0x8d2fe0dcd64d34b1,0x9d2c6657d924e963,0x3a58c921bf758cc6,0x59a99ed99705ca0b,0x965728ee7729ac77,0x282d7df5dbc372b5,0xa5c76b83b4aed27c,0xad96acf82c163b05,0x8ed50f05a4c760bb,0x87d427b87e572b1d,0xa78e0b498ec172b4,0xc3c176bf82ed7fb5,0xff04f1b9a47c1324,0x26cb47f8d0426cb4,0x6f826084c37ae472,0xb9a2fca9213689da,0x1fc8821bc1304261,0xbddec0820e0714c1,0x9e2992beb8381cb,0x478213c0b0492702,0x1324f6137d820821,0x30426084c10984ed,0xe75776a9ad5685d5,0xddfbbb49b41ea9ad,0x1dda4da0757761bd,0xdb3feaabea28aa8a,0xb89fb2ab04ebe7a2,0xaa2aad0e1b551f7d,0x5437ea83e8a21b0d,0x86f768eec0a050cb,0x3eecf7814322a4c1,0xa2b3ce19759df028,0x740b0f7950ee0ee0,0x88c84400268c8,0x41b3a8641a1906c9,0x704e332a6c7acea0,0x41191eb2bb80c647,0xa0a8c28c33aece7b,0x38e0d14d619bf159,0xb702866bc0a19a77,0x5b33e0517302c665,0xf2a190be38663c1a,0x86c2cff19879597,0xf083565f50ee0ee0,0x324e031be089c841,0xb09f97f8004d1961,0x6041326106a0bbe,0xe03333f08307508b]:=by decide +kernel
theorem a19:Q 152 [0x190,0xc86ebc320d65ad70,0xe86602c9689c00c8,0x34320d0311190886,0x42fee190dd38116c,0x78c8d43219928663,0x32ea3d65f6190cb2,0xdcfc971518f595dc,0xc6323dc751e9adcb,0x9adc7b70edbf9adb,0xbb2d5b9ad47cad33,0x84da1f659a764d64,0xd0d9b2b0ce6eacb6,0xdebcf9a1b5afe565,0xab8fab2cb6cf2a8d,0x97db6befb94372ea,0xcdfce1bd5965baeb,0x7596f659477526c9,0xadd658cf6416cbac,0x1fbad7ef7583775b,0x6aebcbb2b8bad6e0,0xb56fdd55ddd551c1,0x6a8bbaa6b82d4b77,0x676a23dc3eeaadee,0xb69e936d1c16a87b,0x67ed376769305a71,0xe0b7531f759df667,0xdb376cbd91763dd8,0xc7629d887615db27,0x6c7d78f5c9d70f5a,0xbd60756ddb176c3d,0xb076bfdaf7511ee1,0xf6bbd3d74e1d3674,0xcfd3174afc1a0d0d,0x73834320d928361b,0x2ea050886b7c1a0d,0x65ad70c8364b9100,0x110d0a8004d0d,0x1a810434226b4e03,0xd088213088a6b14,0xd62b59e29ac5498a,0x6bf6d7f14d729ada,0xc7145145145f5101,0xa228a28b0ad4f2ab,0x5e28be8b29ac535c,0x3ecac86f05ff4321,0x90d5f86432eb56e1,0x906b26b80b043600,0x641a488c84400,0x2f0e0d80c646a00,0x643304647acbee4a,0x4c665d47b2524363,0xd6576486c7aedcdd,0x65d65d49b26b95b2,0xb65d5f9de6cbcd7,0x7f65aaf95ad3e0b5,0x69dd75d55bdd4982,0xdd05baa1b82d3cf9,0x582d35f75260b4f1,0xe576bfba9349cadd]:=by decide +kernel
theorem a20:Q 160 [0x34d358723c0a0d,0x65b97028640b25c8,0x80cdf800020d86ca,0x9b0a86439de19068,0x6410cd739e4b8a61,0x3737c2a6ccc00268,0x6841810434226cce,0x30d088213088a2b,0x36e28a28a8abbb01,0xdcae6eec5498ae6b,0x8a9314d62a4c5bd3,0xcd6e67c33b5713fd,0xdb98e6eecd628a28,0xa8ab28a28be8b28a,0x6b4519450dfa0d72,0xfdcb706835972bc1,0xa1906821b06c3654,0xd834d358721c0a0d,0x65b8f088640b25ca,0x800000886854d698,0x4d0d1681043422,0x6bee030d08821308,0x8a6b729dc9f14d62,0x9ad26e4b8a6b1526,0x29ad1b5fc535ca6b,0xb95c514514515116,0x5358a6b145145455,0x94514585597d51bd,0x1465143688723c39,0xe0d6f5dbcf0dc3b,0x75edbf86b7c357e1,0xa978d37e68bc3203,0x21c7f00004461bc6,0xa00132dbf1972b2c,0x6a190e3b85e1c1b2,0x5ce37b8cee2f8d5c,0x57d40826a1f6a33b,0xee033517f383a865,0xb3eecf7b35ee27a4,0xdc4770fd977653d9,0x1f63fd8d762bd88f,0x617d8475ffd7a75c,0xbd71f5b5d6cf585d,0x60f575f0bf70dd83,0x770bdc27707d77f7,0x5cd6e07ae0ee03b,0x7fedfbb7deaebe17,0xedf3aafeaabaa4ea,0x73a97ea53a8be9ef,0xa72e9b7a68f853a6,0x4faa58e0d0683596,0xf7c1a1906c0de09c,0x365658140a0d6f5d,0xbcf06b2dbb834320,0x581bca8000008868,0x540026868b4dd408,0x21a1135f70186844,0x1098098a6b14d62b,0x78e936efc5358a93,0x14d68dafeaeee5be,0x9dbb714514514544,0x5018a28a28a8ab2d,0xf4e2ab9e28aa8fab,0x2b2a2ba28ca286d1]:=by decide +kernel
theorem a21:Q 168 [0xe,0xcb81703807400000,0x3aebb1e0e81d0260,0x5c16ba03b4882020,0xb1dc16baea3a75e7,0xa38cc4633179c665,0xb19eaabb77c67cb9,0x218e4761e12ebfcc,0xebbcd1d6f924c0e8,0xee80ba417302e00c,0x93d83817302e624f,0x7894e9cf3f4588d1,0x6eb3a2c5df81dbde,0x8bd9a2ed692757d2,0xa9d5749d4f490895,0x56a492592455aadb,0x5d474a87602d2295,0xb6a04389043273e7,0x9bf223e5d3fe45d7,0xe4b7c92d176bdb20,0x5d07981db64a6269,0x40b9ef314c1c0cc0,0xb48005397044608b,0x9e0ba6e5b2d83a82,0x4b0457b204104104,0x944dfde4d28144a2,0xb220924e44a24e31,0x824927b27018a71f,0x8c2c5c7049f12de2,0xe97e3ae24bc457b6,0xc0a38a60e076c082,0x84f2a0e0712e938,0x2e7fe298381c4a38,0xc6092e8f93812190,0xc369c386e162df82,0x3ee8bba1e1bd4364,0xb0d8ad4293a0e922,0x9148519149248a55,0x205249cf74aa4324,0x5229049148834109,0x82430594dfd9858b,0x6e08bb25b6756496,0x1b15a49273fd273d,0xd2a90ca1492455a9,0x2924a118769156a,0x412b5221d0476086,0xa6ee793f223e45a,0xfe4b7cebc92d562b]:=by decide +kernel
theorem a22:Q 176 [0x49248a553bee92,0x11248a5524b24ad4,0x8405a45229148876,0x18d216a194cf40df,0x911f232ff2ef7f25,0xbe4968b15a49de74,0x5ddf4aa49e692112,0xaad4924b256daeeb,0xa552a92112a50ca6,0x3a05fc88f92df232,0xbf25be4968bc87c0,0x21076fc00020e,0xd3899d87083aae00,0x170389302c4350b4,0x4044f7e08e0c1f1,0xdcf85b9b306ddf9a,0x80003403a1a1535d,0xb700000860e86854,0xd767c00ecb899d7f,0x868753c0349d0d08,0x824321ca9ebca231,0x81c15795dc797661,0xbb77e5d40001a01d,0x2a6800004307406,0x802e07133aef0006,0x92208090c870226b,0x4e54f3e5118bfe0a,0x7ca5b9750ddbbf2f,0x2c0001a009800000,0x44342a6b4c002686,0x8b40821a1180ca9e,0x3ca23b7dc14794b7,0x292c362b9754aa55,0x5a954aa2d34aa551,0x69a5704e14d24edf,0xa4aa2edba4aa2b1b,0x1249287449211d6f,0x49508635daf353bf,0x34462fb827e696cd,0xd984efaf555769fd,0x45d9f55154d29db6,0xa2aa2a84d546db6d,0x74168a26a2684d3b,0x73d3d362317bc137,0x4d96d379b7d4eddf]:=by decide +kernel
theorem a23:Q 184 [0x342204040000244,0x342a6b4c1a008c38,0x68b4081124986844,0xd69caa87ca23b7dc,0x23794b7292f515cb,0xaa552aad4aa55169,0xa55229506c29a492,0x5514904624925924,0x90890831af339aa8,0x39a231a5c22f34b6,0x692c262b555797fd,0x45e5755154d51db6,0xa2aa2a9ed545a76d,0xaa9ede474513513d,0x9ed4ff419d36231a,0x3c2174de48e9b25e,0xa2b04b20bc9ec3c5,0x87011a9a5e47a41b,0x4d21d06924f64938,0x909d34aa752a7ba0,0xbee311b8de3f718d,0xee32db8c96e3b5b,0x8f5493c6e954f17a,0x4f3490c52aad4924,0xa94ad45a6ad56a54,0x1ee905ab51490369,0x48534d2a77a0afc8,0x8f9789f919ff92df,0x24bd456924f0ba48,0x24924a248a56a490,0x11d4920a73811819,0xdc3c3e0b60b6097b,0x21f493c2e922a148,0x455248a5524b248a,0xb5248448a2f07a45,0x229106c31a411433,0x2a6fb30b19bc2076,0x5e0764b6c92d462b,0x49248a55211248a5,0x524b24efba79a490,0x89148a488460cca9,0xaecc2c66707fd9db,0x5d977fd925a8f21f]:=by decide +kernel
theorem a24:Q 192 [0x12a9248a55254500,0xa4914aa491293dce,0x9548a483d7e9145e,0xf48a45228b4c1a4,0x98d22820692caa9e,0xc88c6cf097d97bdd,0x92db24bd45692491,0x4aa4a805248a5524,0x8949edf4aa45241e,0xb725e9f48a452209,0x692caa8ec88c6c7,0x95d92db2f77b38c,0xfea2b492553dce95,0x4f6fa4844aa48ab6,0xd7b5d24b24a14951,0x169156ab5221d80,0xb4820ee54fd087e4,0x47c8d7fcbd9fc96f,0x9d9a2c5689f417b1,0xdebf8f5be3882a53,0x4ab6256948aa55a0,0xca4174d249ec9269,0xa5e9794e2693daa6,0xe83fb8c46e37abdc,0x635bb8cb6e32db8f,0x66e3b5820bd4e092,0xf4f82482482a324d,0x5526924124124f6,0x92682a9eda649ee,0x9a412697a5c9769b,0x4924925124d25124,0x93d926928aa5e83b,0xc0c46357849f032d,0xc0f6703d607a8004,0x80010797c3c9e10,0x78bc0340109a5e8f,0x10d41e874828a93c,0x11c1a9e3cff0b709,0x7a8ae6a000680202,0x21a82a000821e809,0x20a3cef151f82383,0x4fc2dc25922b9a80,0x10186854d00000,0x910d0a9af2b83401,0x1870d0f300d8484d,0x186844d69924c342,0x32aa2f288edf708f,0xe579be525ea2b975]:=by decide +kernel
theorem a25:Q 200 [0x36d007a,0x8e007c3bcfffec01,0xdff7c0e0702c145e,0x7fbd16ff3e45e45e,0xc0b8c1c0e0517866,0xe345bfbefebe4582,0x8b55bf9f916e37f1,0xdc60e0516abc3345,0xdc4e0b8dc78145b8,0xee8f45dd1e0a2c10,0x5160a2d177cb828b,0x45b2d163b7efdfb7,0x1dbf5efd3bf3efcb,0x8edf8f1dbf0eabd5,0xf7f7dddf6f7d9d16,0x8b55bebeab45aad1,0x6aba9a2f57d5df4f,0x7d1d568b55dad768,0xb45dedf3355bd5ef,0x1fa2d569b7cfee8f,0x7cdee8f55baceab5,0x5eaaba9be5f7cbaa,0xd96f93a49249f0f0,0x92492c92492295a2,0x605a43055fc08c0d,0xde1f1f05b04b1a82,0x2b49249229554649,0x2492295052492453,0xcc649145229145a6,0x30041a084d955dd9,0x11e08e13fb2f8bb2,0x4b6750d8ad249229,0x219249248a541492,0x491568c92210041a,0x84d955bd911e08e,0x13bb25b6496cea1b,0x15a552aad4aa5516,0x9a55229506c29a49,0xf0f4954524503624,0x92592490892a10c6,0xe63e6aace688c6e7,0x9bcd2d9a4b098ad,0x24f83a5524f34908,0x9556a492592455aa,0xd4a87602d2a95a84,0x4821955f425f911f,0x398ff236ff25be49,0x68b15a4924950924,0x924f63a4f73a4aa4,0x8a492a09a4f6f53a,0x480555c08c0dae1e,0xff05b05b18cfea2b]:=by decide +kernel
theorem a26:Q 208 [0xaab073fa8c1be,0xaa2a9a53b6d45569,0xa2a84d546db551d8,0x2d144d3184c26b2f,0xa2ae9b118f5e387a,0x6e0d74d92ea62b92,0x419e63831e4b20bf,0x9d382de69a330172,0xd9353a02f4a4176c,0x15f2da603fa74c0b,0x1dea699817965745,0x3d162345bf9e8b1c,0x1cb65b45f2d176b4,0x925053a573baf55c,0xee95192495aad48a,0xb6d827c1492b55aa,0xd568cad56a455a10,0x741b41a08ed64f45,0x1f911f237ff25be7,0x257e7555dbbf6fb0,0x4bfaf3823fdb9dfd,0x821e5b6db6db6d81,0xfc776db6db6ba0bb,0x6d76d7476b23a27f,0xa88c7a71bdcb65bd,0x797adad13ee303be,0x3d3e9cc6954d34e9,0x482e948aa55a0d34,0xd20924d34e9a12b1,0x7a22ee311b8df577,0x18f3ee32db8e06f7,0x192dc76b041819e0,0x5fc49815c12604f0,0x4904906047a69241,0x1d9209ec90490493,0xdd2ad301f824927b,0x24f6492492132493,0xd92b13a21f0385bf,0x8efa7c0cb70380de,0x76ebc0ed7017c40,0xa38c04fd3c6534a5,0x4daa5ba9069807e5,0x2ad54ab69a690690,0x561f441dc6237196,0xdc6fa3b8c7977196,0xdc64b71dae486392,0x1300bcd346649303,0xa68482e605c241d3,0x1389c0bd807e09e8,0xbc03d176b458f1f0,0x3d89d179a7a2f00f]:=by decide +kernel
theorem a27:Q 216 [0x48,0xa436ea2b2435f34d,0x14869e49108a2554,0x5ec06698b796a7c2,0x3cfcfe1d5e92de25,0xeb5ad8ffeda09969,0x922b2b9df6573bcc,0x53274c0ea7675df6,0xc0b0569f04460bf2,0xe08e9e5b2d824b07,0x50751a19fdb04f28,0xb0d303461043e270,0x38109c61cdb02b4b,0x830b05f8f047472d,0x96c125836b075003,0x2ec32e032e8c5911,0x905c31e0010c390c,0x85fc42ef0b78800,0x64098c18b2232318,0x11f182620b859d68,0xf5a1c162305bf0e0,0xb1cfedefb7bc164b,0x50affb0aba555a92,0x4f34908cab5169ab,0x55b6c29e95492b52,0xb72492d120b659fd,0x177e75e447c8e5fc,0x96f925a2ed70a3c4,0xa3a13fe9e3a91da,0x96d30174ea699953,0x6d38d34d29554ab7,0x5208ec104159dd16,0xf71eae3d5c6fafb8,0xc7277196dc64b71d,0xad13e8309bf4e74e,0x620a94ea6984be52,0xad2ad06924f74d24,0x9ee9249d4d33534c,0xa566f459dc62371b,0xfbee31c7dc65b71c,0x24ee325b8ed72484,0x7cc708bc29c843e7,0x4e1079a68cc29cb6,0x4d4c1ffa698176c1,0x5f0a749ee9d302c7,0x7a9a6605e599d15f,0x4588d16feba2c717,0x83de0ef4592d176b]:=by decide +kernel
theorem a28:Q 224 [0x924464895e4bcde,0x2079a61087149142,0x3ea2833e4916fc9d,0x3841e6984760679a,0x65bbf08f401fa2d7,0xc3c396cb7897ad69,0x148a899d22a20fb9,0xc3fea1a758ffa444,0x33f218731a555a92,0x4964a2cf56a8b1d1,0x837d5aae774a8364,0x57e0b865d2484482,0xd96f75b9f511c56f,0x1578f9e3bf96cb7a,0x92f515c962324981,0xd3424c7ec22f11c6,0x3f60c7863912bcbc,0xde2a79a68432605f,0x74c6309e24998c7,0x9462351c00f14fc5,0x2ea31ddcb65b5192,0xd476bf51f51f51f5,0x151a3133a3738a3e,0x287c7fd1867cc713,0xffa8fa8a8cc7efac,0xcaa351ea2389de26,0xf1f1c76f2d96f525,0xea2b522679249845,0x249141cea2825e40,0xef013e9374e9d308,0xeccb6be11e7eff0f,0x7fa25f2d96f12f5a,0xe4912bc29c44f0fb,0xcd0a7827217f8539,0x2684ff4d2137843e,0x682fe449f027c48f,0xa609c88ff3d8ef27,0xccec3e5b7d6cfd6e,0x877ffdfb788de22f,0xb9bee6fd6dd7d6d6,0xaf37b983113c90bb,0x82b74f53d348c4f3,0xe9a4674c17d34f30,0x7a64c0afd3e99302,0x7d24939eb761cd13,0xa621f61e19f1d256,0xc75adf00711e00ef,0xd7e00e3b3e00e5bc,0x1e217d497803dae,0x49107c40f0ffc29c,0x87de69a42df0a71e,0x726e9e9a74e10746,0xdf90f7e82de0a78,0x23e14fa70f3f4f4d,0xb84f43bf0ebb0e,0x439f9d7fcb5fad5f,0xa88dff77e9c7b71d,0x7e1c786ff525eb6b]:=by decide +kernel
theorem a29:Q 232 [0x925524824,0x924844a249011d0b,0x978118d9820dc464,0xe0b609785692552a,0x92422552a9249649,0x14a809c29a4a3171,0x4449510635727344,0x66ecc82f205cd8c7,0xcd2584c56924928c,0x5d2422492495b924,0x1d8908904360af9a,0xbf382bf392bf2413,0xf3b0ff382ba2f417,0x8102980029800,0x24c0b10d42d0828b,0x8fc11c201e461f0b,0x709608ae6a004000,0x1000124810086a08,0x800f73086a088517,0x1782383fbc2dc8c1,0xe12f115cd400009a,0x1a15000001d0d0a8,0x6805c26045ff34,0x3423018684436b87,0x86c463ff8fdf17bc,0x5de1bd986c561bd4,0x1a00980000044,0x342a001304c0821a,0x1180c34232ae0f28,0x8edf71f9e52dca4b,0xd8ae5d52a9556a5,0x52a8b4d2a914a809,0xc29a48a692a920ac,0x4924b44921194821,0x8d8b9cd5bfcd118e,0xc7df34b6692c262b]:=by decide +kernel
theorem a30:Q 240 [0x954aab52a95,0x45a69548a5404e14,0xd24aa4aa42a11249,0x2c9248448218d8e7,0xcd5ddcd11ba43f9a,0x5b376613158080c8,0x11af84004004085,0x110d42d8bb7c85c,0x21de16e64af35245,0x73551cba555abd49,0x471e92115aad48ab,0x55a95c1356ab55aa,0xd56ab55b876ad492,0x112083b976746df9,0xd79d79219f92df24,0xb458ad249470e925,0x73baf46492481492,0xb6d19256ab420e82,0x1d0476bafa35fc88,0xf9217f92df3cbe75,0x55dc2f1bffb1bbfb,0x1b7c6cfedcefec6b,0xf2db6db6db68eedb,0x6db6d74176daedae,0xbb1e3b5d5d1a7d44,0x644f90ae5b2de99f,0x777eb70ba4928d5d,0x2aa34f490c5248ab,0x524a94ad56a45242,0x956a441ed5aad410,0x7695d3d19fe447c9,0x9fc96f92df3b3d4,0x57b6d1a3c67f818c,0xdf14c1c0e9760690,0x427ad0703a9a41b7,0x2c1c082f528eb41,0xa69c08eed751c109,0x820b1d82ba3a32ea,0xb85aac8472d96d57,0xaaac96abd524954a,0xa49506c4aa552492,0xc9459e9548a55229,0x506c29a490890431,0xab9b9a233632f20f,0xc81f34b6692c262b]:=by decide +kernel
theorem a31:Q 248 [0x47ff98631d4,0xa00824e009aa9b41,0x45210a57bf479dc,0x70b7196dc646bb8c,0xb6e3d9b8c56e3d52,0x4947ee92573ba546,0x4924922ad052495a,0xad568c95a9156841,0xd041a08ed7b7477f,0x911f2467f25be797,0xceaab15800200201,0x53680084820a23af,0x470b708c785b9b3,0x718ae6a00023ef00,0x4061a15000009061,0xa1507b004a601f8e,0x8b4084a30d08924c,0x3422bd7a39f03119,0x23e45fc0cb703d9c,0xc5703d524924a84,0x924a3774b2492b52,0xb9dd2b44c0b480c1,0x7a7023045b88f9c1,0x6c72c6a08ad24924,0x9251b7a49249248a,0x51a78492b52452b4,0x6023470bcb811822,0x5c16c47be39635d4,0x56924928edd2a324,0x9249151c7c70f1b3,0x8292518b8a3251eb,0xa45479e30765c106,0x8319faf3ebc7ea23,0x22bc88f8f1e3bfd7,0x97aeba8ad249476e,0x921464924922adb9,0xde3af052490c9245,0x5a10b81c10683997,0x8ee3a75e1d77fc35,0xc46453910f86b96f,0xd725e1afaeb0e2b]:=by decide +kernel
theorem a32:Q 256 [0x2491,0x4920924904924f34,0x90a520c0781182d8,0x919c122e0b6097a8,0xad229245487e9149,0x11217c84e9556a49,0x251ffa5167ab5487,0xe8bc1ead573ba541,0xb22f82d2a921017a,0x410bfbd817601f51,0x1c8af227925e4879,0x6cb7a92f515a4924,0x124924125013a4aa,0x480348ec2ffe0460,0xb60927122382d825,0xea2b49487e954921,0x20fa553cd249261a,0x51fba5447de9e695,0x490e9a56df8e98bf,0xbd7f75fbf2623c9e,0xa1f93241f2721bea,0x4bd456924924924a,0xe774950924920290,0xbf381182d823fc16,0xc12c6ba8ac090bc0,0xb1400404021a85a,0x410517df82385b,0x847bc2dc25ea2b9a,0xd2b156c4aac7156a,0xc55b8c84f241fc54,0xc71d819b634c82eb,0xebaf9f488e92dd24,0x77d25ba4974df5ea,0x40ff64074aa49279,0xa4862ad4ad27b56a,0x49254a4aa4852904,0x295f1d1efe75e617,0xc91bfc96f925ea2b]:=by decide +kernel
theorem a33:Q 264 [0x12526ba48a553c,0xd242256a452a9259,0x256ab5080b48a552,0x2950ec29a410cc4f,0xa45fc88f9275f993,0x3f92df24b458ad24,0x9292bd049249492e,0x940ee92552452b52,0x4d27b41210308e0,0x46097f126382d892,0x1c12f515a492452a,0xaa40149255229546,0x48f489492aaa43a7,0x2ba45228b4d2451,0x69834948a441a498,0xc12cb07ec88f264b,0x3b325fb323fb24bd,0x4569249149005249,0x548a55169a44a495,0x4874e04f49106a48,0xa4516983490998ee,0xd704b2c1bb223c99,0x2bec96d992dd925e,0xa2b4aa555a954aa2,0xd34aa452a0d85349,0x495e92a8a48a06c4,0x924b249211208636,0x4a73582f34464bb9,0x2ae696cd2584c560,0xa58829140a460253,0x55a0820c056d019,0x76d883023820e981,0x8432649f25827244,0x74929e496c991dc9,0x25937d7aaac92fea,0x3247aa8aa6cb6da8,0xaa8aa3b551b6d55d,0x5a289a8ba3b607d,0x1ff4d88c96f24fd3,0x7897a6c977ef8acd,0x3648775991fcd64d,0x9647796d77375e79,0x64dbb7d936066ca9,0xbbdfe46f3666cf37,0x6fddbfc9a3381be0,0x3719b2f56cb29b96,0xe27e654ddc4e3381,0xca9b657703a9b2bb]:=by decide +kernel
theorem a34:Q 272 [0x24,0xa55f492955d25e88,0xadb654f492f61595,0xabdb5256e4924224,0x107731be91ff3af3,0xbe4a07e4b7cddde,0x8bb85f6d81136c86,0x134a1e4d20e06605,0x804d981610c0b1ae,0xc2c127fc1951cb6,0x5b049608ac1d7600,0x820820a04b0c9a47,0x4c1249c013512882,0x4927b27004d2493d,0x8271633f185e20e1,0x7be25bc653fc4978,0x8af1d76d81c0e04d,0xc53d81041d952192,0xc3070381374a0e09,0x329b938134994bc1,0x413410986d8c70d,0xc2c9f70bbe527947,0xc37b30d8ac37ac92,0x5178539287ce9ca0,0xf34d214e5b0c7353,0xa694a34dbad853c1,0x380ba4f74e982735,0x34cd98bf48dd170b,0x45c9fe8b27bcb65b,0x4592d162b4955277,0xa4aa5522840194d2,0xa9548ab5229548a5,0x41b00653b95d2492,0xc92484482d8d62dc,0xd93dcd1193ce16f9,0xa5b34961315a5277,0xa492402526ba4914,0xad49249248449202,0x3a18af1a8118277c,0x49ce0b6097b54aa5,0x52a9248401a79a79,0xa452a914aa492a92,0xb9521a496892a210,0xf6358a7375344793,0xb5cd937cd2584f5]:=by decide +kernel
theorem a35:Q 280 [0x494b8e9,0x24f3490c55aab4d2,0xb514952ad56da92b,0x694ad490a520852c,0x93a4bfcdfbfcc2f9,0x293f9c4bf925dfbe,0x2b492492a1249259,0x2492452b44c0b486,0xc8f8118291c4b7e,0xb63963504569249,0x2452a32492561052,0x492454b4e3248a45,0x2230041a084d9645,0xd911947e18fb32db,0xb3cb6750d8ad252d,0x7a55252d3a4844aa,0xb52292485c922ad5,0x6a543b01692b5089,0x43321e92bf223e7,0x67c946fc96f925a2,0xc5692a92a954658f,0x4942a8362552aa57,0x74aa452a9150ab3b,0x6c29a52afa4964a,0xa49089040878d641,0xcd967cdd4a2f0c3c,0xd2d9a4b098ad2492,0x5084a57f494aee92,0xa964924ad4944925,0x811d018ff1a8d41,0x44e259705b04bc2b,0x4aab2c7a55249284,0x452b7a552295c134,0xaa52aba495872552,0x4844951010f1ac7b,0x9ba9ba943e1839b2,0xc39a4b098ad252bf,0xa52bba554ade9211,0x2b6d48ab6d953d24,0xb248a4950ec48ab5,0x5a9506c05a410773,0x1de927f223e4a17e,0x6567e4b7c92d162b]:=by decide +kernel
theorem a36:Q 288 [0x924914a,0xaa90c924aa290292,0x48a79a43245228b4,0xd244648a441a9100,0xb2cb7b223c986aec,0xcc3ec96d92586c56,0x954aab52a9545a69,0x548a541a954aa492,0xa8a482312492c924,0x8448218d2d9acb39,0xa232a1c34f34b669,0x2c262b494c2e9549,0x3cd2422555a91495,0xa9649156ab52a1d5,0x6a452422410ccafa,0x50fc88f92df253ff,0x25be4968b15a4aa9,0x81d2552a914328d2,0xa9548ab52a8bc1e9,0x548a8559d83714d2,0x971d2a92052a9549,0x851d208026b2ae6,0xcc1e6ea53b867e69,0x6cd25ea2b4a60749,0x241297bd248a56a5,0x2efa49256a49427e,0x92a9200d23b0ca78,0xd46a0a6f12ff82d8,0x25ea2b4aa5524921,0x93cd3cd2295065d7,0x4aa4f34aa4814aa5,0x5243a692a01009ac,0xa39ba9bae4c33736,0x5f73497a8ad252f7,0xa48a553cd242256d,0xa914adad3492c928,0x55a8405a452a914a,0x87614d208664fd27,0x7e447c94cfccbcfc,0x96f925a2c560832e,0xf824cbae09209209,0x2682532692412412,0x4154d24260aa7b69,0x927ba69049a49769,0x973c924925124d25,0x124d2493493db26e,0x937c0e1652f865f0,0x32dc0f670315c0f5]:=by decide +kernel
theorem a37:Q 296 [0x9,0x2297aa65779cc9e9,0x2f44c6f12aad5167,0xab522ad573ba541b,0x268705ccfebd4925,0x924908904333aece,0x3ccef337eb0b2b7c,0xabf2d96f525ea2b4,0x95494c8e921124b2,0xb55a92b52b6d999c,0x4752484482199bf6,0x6df9c3df9c3df92a,0xdf9d39f9c37d1770,0xba49248249649256,0xa4a249011d0cd78d,0x442c15ae265f05b0,0x4bc2b532bdce64f4,0xaa991d24908914f3,0x5317a5704d3cd7af,0x349e694aaf924908,0x95b7e20ccd3b33f9,0x3d7270bc9955f939,0x8ff525ea2b026370,0x510000204350b4,0x20820a332f359,0xb8553c2dc25822b,0x9aa49298bd24ae77,0x4a8c9249230a455b,0x6ca9e0a492b55aad,0x19248ab420e820d0,0x476cc7a53fc88f92,0xa5f92df3cbe75558,0xad2495a93cd24224,0x9649242256a56889,0x4360ef8c3f223e4,0xacfe74a7e712fe70,0xdf45dc2e92490492,0x496492452b52131e,0xd20832ee0460a8f1,0x31382d82d825822b]:=by decide +kernel
theorem a38:Q 304 [0x8538a,0xc9c9e14f14d19c7e,0x14e14e49a14f14c2,0x726da680306717d3,0x485bf03387833609,0xcdce13687c26232d,0xfc3ef9c1e6ff0992,0xc277d784c2737b84,0xe6ef9b9c261b0986,0xea77b384c27ad4d4,0x68b0daac36130d84,0xef6f0dd4c2733927,0xe4175584c368b859,0xc369b45ea1b81c0d,0x461b4dc0d7753ba3,0xc361b0da6c3753a9,0xdfce1ba9d4d2492a,0x9049256a49089229,0x5a924047524840cf,0xb81182bfc4dbe26a,0x705b04bc2b492551,0x48a4910a3897aaa4,0x96494dae8b4d2484,0x9b3d248429a410cc,0xb3dec88e6c79afd9,0x9a7d92db24b518ad,0x2a954adad34aa551,0x69a5522950138534,0xaa4aaa92a9211249,0x2c9248448218d9ad,0xcd679cd11ba57b9a,0x5b34961315a49149,0x14aa422f5e692592,0x4908914aa452a0d8,0x53491106659df644,0x7932bbd99a5d99ab,0xd925a8c5669b353c,0xd3e6b334b9ac9a1b,0x9cba9ad3679bbff,0x4a764d64d0df32a6,0xef7fe79e4d19a2c6,0x7aead96467cca9b6,0x576330dca9b65761,0xba9b2bb491492573,0x4124b24ad4924901,0x1d4920ce78d44d1e,0x2160ac705b04bc2b]:=by decide +kernel
theorem a39:Q 312 [0x494f2e9249,0x5492482092482812,0xa2282819c2bd9c1,0x7f0afc63d92db24b,0x64572e0be0433e00,0x981100100680261,0x4218414695e42e4,0xf1f0bb785b84b045,0x735494f0e8cefe95,0x53bbaa94ede92119,0x4aab52492c95a8b4,0xd5aad4a809c05a45,0x24087120b6697da4,0xfe447ccecfc975fc,0x96f925a2c56924aa,0x8b3d2aa727490562,0x452455a925a24908,0xe82d22ad56a543b1,0xd05c32e9043348ed,0xbf223e4ba7e675f,0xe4b7c92d162b5559,0xd3d545e0f55154d2,0x9a36a2aa2a84d546,0xdb5574168a2698cd,0x9b47ed07a6c465c,0xf881e9b9d5d364ba,0x98ad5567475519c7,0xd54550994d1b5155,0x1542653b6db55741,0x70c7a289ed13426d,0x1bb40e9b11972e20,0x3a6cb69be5d4efaf,0x8948538a74f514e8,0xf249209201217f07,0x1d308ce9bdf345f8,0x478b8fd39f96cb78,0x97afaf05204148c4,0xa8291064808236db,0x320f838c2ef8106,0x60419cdc184cdde4,0xb44e488cb870fdc9,0x2d93397924b26faf]:=by decide +kernel
theorem a40:Q 320 [0x2492aa,0x2cf4aa79a48448a4,0x8ab524b249254405,0xa455aad4a87602d2,0x866a9da87e447c9,0x7ffcd01fc96f9d9a,0x2c56aab403aa8bc1,0xeaa2a9a5346d4554,0x5509aa8db6aa1305,0xa28b4cd319a136a7,0xda7f4d88cbf710fd,0x3798fa6c975315a4,0x925403ad124929f5,0xd2422494492024ff,0xe86cc352e0460bef,0x13fb82d8d9e15a49,0x2a95582712292492,0x87249210a6921509,0x3f7a4a8431ba9f9a,0x2334be79f9e7df34,0xb66ecc262b4aa553,0xcd2b8270a6929f5d,0x256110a692494392,0x490892a20c6eccd6,0xa3cd1197be2179b3,0xe79bb3098ac00009,0xe9c0100002c109dd,0xc0024c0b10d42787,0x828d37c11c2f5e4,0xf8f0b709608ae6a1,0x4600000044000130,0x4e0542604f7e04c5,0x3560899e19f9dfc0,0x820041811d4465e7,0x978f3dbcf5e5b2de,0xa4bd457aea009e9c,0x18a61300000110d,0xa8004d0d13b7806,0xcc63868441061a11,0x95a6796165df884f,0x2cf3f292c362b975]:=by decide +kernel
theorem a41:Q 328 [0xd3693f35,0x93659c1e57dd26ef,0xb6726cd25e6d24ec,0x9b2939b2d23e6eac,0xd22f93a43e3c7362,0xf7871edf7659bab3,0x483b347fd1ef477c,0xb473d1bf46bcae8b,0xcbad19fab3b83d18,0xfab2cba2fe8b7a2b,0xe8a7a07e7cf9e7e6,0xffa27df744bcd5f3,0x1fcb6f2c3ca3f26f,0xd11f443c77f18fc5,0xdf0dfd0ff43bbb8e,0xe87d0df433d0bf42,0xbd09e924aa8b3d2a,0x9e69213cbc48a48a,0xb524b24a148486bd,0x22ad56a541b01690,0x4335ced67f223e4c,0x2fe6847e4b7c92f5,0x15a4924124920928,0x924045182d86b7c0,0x8c184e283f05b04b,0xc2b4aa553cd2a914,0xa8352a9249089249,0x64924224a8831bb6,0x39ad6b9a233988ae,0x6d06e692c262b492,0x412492495c924954,0xae7749513505e901,0x8357e0460c1f1413,0x82d8258d4115a452,0x4958464924922950,0x524928edd2a3248a,0x4522303410682136,0x5ab7644660b889ec,0xd03ec92d9d4362b4,0x92a954aa4aa4844a,0xa552492c9229548a,0x543b0a6921508904,0x31ad579a2336817e,0x4c0f34b6692c262b]:=by decide +kernel
theorem a42:Q 336 [0x954aa55,0x2490c9e69e6914a8,0x34f3a55279a55148,0x14aa55243a692a01,0x9ad979ba9bae4c,0x49f369273497a8ad,0x249200a492a914aa,0x34efa44a4aaa90e9,0xc3ce9228d2fe0d25,0x2291469d70692133,0x1d39e0965b276447,0x93315d9a45d9a71d,0x925ea2b49487e955,0x4dfa484e2e954f34,0x9249869536e9514d,0x7f4e1ef4aaa90e9a,0x56df8e98749db6f6,0xc7f2623c9d34f933,0x13f27487ea4bd456,0x92490c92492452a0,0xa49248a798c91446,0x834109b2d8bb22,0x3c11c49766907649,0x6cea1b15a492452a,0x914a805248a55248,0xa5494a99f4aa4528,0xf5d2a21df2699724,0xc69144120d25d1f6,0x5b0f6446623891ec,0xecd9a3dd9d9ea2b5,0x55a63d54553670f4,0x6dbf45545594dd5a,0x61d54697fb6fe2ff,0x875e977a5bcda53d,0xb676c1f511987e24,0x3e06e4ba3fe8efd4,0x5600004040000244,0x342a6d2ce0d00461,0xc343cc034909a249,0x30d089b4afcad7fc,0xa23b7dc47f968e79,0x497a8ae5d6492230,0xa7a631c9218e2b81,0xd3421ca55e43de4f,0x4f4d21cfc8c31e26,0x94f24268eca36bdd,0x470b30dc47751d28,0xf46fd1aea325a8f5]:=by decide +kernel
theorem a43:Q 344 [0x819012,0x560703974c9e9934,0xe19e4a4624513890,0x4909cc4927b04909,0xe2d9fe30bc01c4c7,0xc6ab7c4b78d54f89,0x2f1d40001ac81098,0xc82eed700320d0c8,0x340c446422191930,0xc8c9813007993088,0x6433250cc665d432,0x1966aaf92e3553cc,0x6332ea3dc751e9a6,0xd53e6b354b9b41b9,0xad93659cbe54ddca,0xece4d9987cd97dd9,0x3653f3654d9b3366,0x4bfc9c86f1ef9b18,0x3c42f6fbb2cd99b2,0xf8bb2f77caf37b2e,0xffcbad51f2ba5f2e,0xb543eacaeea7fd59,0x5da5555523a48a10,0xa694c8e92a964aa4,0x554ee914aa4542ad,0x4de0d80329d4ce92,0x4224a8831adcb9ba,0x9b52f990e25b9b45,0xf9a4b098ad2b52bd,0x49e9548a5704d2a9,0x55524844924b2492,0x11254418dd4d6e3c,0xd1198fe2579b45b9,0xa4b098ad548e92b5,0x7a53eb89e9e2452,0x45547e9259254dfa,0x4243ee91521fa8ed,0xd2a0d951bd45f513,0xa54c7883370edbfe,0xa2331dcc6fa87ea1,0x7a4fe8afd497a8ad,0x2a9548a5404e14d2,0x4ad41e9089249649,0x24224a8831b5039a,0xdbb9a23319cc5f36,0x8a734961315a4924,0x324954520524914f,0x3486491192291469,0xff06e3198e9f700b,0x2d9bb223c9894ecd,0x25ecd3dec92c362b]:=by decide +kernel
theorem a44:Q 352 [0x95495490853492,0xa92112492c92484a,0xcfd208636b1735bc,0xf37487acdeb2f372,0xef34961315a49549,0x2a027124924b2492,0x11248401a410c6e1,0x7e6df4e6997f7d3d,0xf4e6e8ee6eb8e13d,0x73c1a0d06b359383,0x4320d81bc13001a6,0x834013054d658000,0x8868540026169b,0xa810434226bee030,0xd08821301334dac7,0xeb17c2fcd66a0735,0x93436133597587b3,0xcb26b2686f995366,0xccf9e7934368be75,0xac1d965e7751ca9b,0x657757fbec361b95,0x36caec37530dd4d2,0x492092492492556b,0xc44e92293cd2452a,0xb7d204d5ef577a41,0x24aac710375e0460,0xc9f157382d8aa7c1,0x2f515a4aadf4aaab,0x5d279a48629556a4,0x9254a56a2d356ab5,0x2a0f7482d2aaa485,0x2904296e9db57e44,0x7cd59fc992fc96f9,0x25ea2b492492a880,0x5249229548a54949,0x2455b7e9156889a4,0x5224920d4883493d,0xb2da7b223ccfc4d7,0x6496ce18ecd55fa8,0xad556ac7551551aa,0xfd53673746d45545,0x53dab6aa8b4ed3dc,0x43e8b4d13d9ecd45,0xb9f6d1d3623323c4,0xcf4d92d37863ea2b]:=by decide +kernel
theorem a45:Q 360 [0x2cb702b3f019351b,0x8827ef004d9e01ec,0x3b0180088fc9b2bc,0x4b29c120c04d93e0,0x8ee592e0770971bd,0xbffb65c476478acd,0x6733bebffafbedef,0xb7bed9725c927873,0x1ceff0a7255ef517,0xcd302d58cc29cb64,0xd4e98171d96c05d2,0xb45a72dc0bb6c87,0x853a69d302e3ba9a,0x5e8f8ee05e05b8ce,0xdfba2c468bb1fd16,0x67396cb68b25a2f5,0x1db315fc4fecd8ee,0xcd5df513a8e82f9f,0xfdd75d74f63b05ba,0xebb637d8cee82ec5,0xf74f63b05ba0b3db,0x8bedf7db2e23b15c,0x566af99bf6f7dbdf,0x6cb92c0159bdf4e2,0xa1f004fcf27b7d35,0xb13f51363816238b,0xfc000112c371a80,0x4d11bc65d85ecb1,0x6138b07c582e2c0f,0x9603eaffebf7afbc,0x826a197019a8bf9,0xc1d6be7d432ebdfa,0xf5ebcfad1eb2fbe9,0xeae7a85e83fa09e7,0xf79f7e7c79ebe73f,0xaf1f5aefe6df9afe,0x65f989e5ff96fe59,0x7951e4e7aedd375d,0x7eb263c88f1f3c64,0xf187c4bf117d74ec,0xbae7df1f7bfde7f7,0x87eb97d6b8f65bb9,0xee9bd70fad6febba,0xddf5adbf5ad9d969,0x54aa452a0270a692,0x5554aa4844924b24,0x9211210636b2735b,0xc73446e996e6d6be,0x692c262b555ad3d5,0x45e0f55154d29a36,0xa2aa2a84d546db55,0x982d144d319a136,0xf7dbbf4d88cccf32,0xbd375aba6c975315,0xa49569e921124aa0,0xf490892492422490,0x119158f86f5c08c1,0x98e2b4705b04bc2b]:=by decide +kernel
theorem a46:Q 368 [0x5687a555a9255,0x1fa48456dad356a4,0x55aad4ae09ab57b6,0xa4ad4adc92484482,0x19c7f70ff9d7985f,0x2697f25be4968b15,0xa490492495a0ea24,0xf4954813663d93e8,0x24acff1a59ee1c37,0x2306938b09c16c5,0x9de097a8ad249209,0x24924825123a4aa4,0x1a4761c2f02305b,0x68f8b07c16c12f5,0x15a4aadf4aa49e69,0x213dfe29556a4925,0x4a56ab55a9506ab5,0x2a9214a410a5c777,0x9f911f25be4d17e,0x4b7c92f515a49049,0x24ace7c925689ac9,0x74809acdf0e0f811,0x8343c582e0b60963,0x5045692552490492,0x4924845124ad020e,0xd0705c08c6cc1a0e,0x2c0f05b1b3c2b000,0x8000b0004c0b0828,0xe07c11c33fe580f0,0xb709608ae6aa44cf,0x249262988a490292,0x2df8acd751599f20,0x911fd98f4e9302c9,0x126701f08f597f8c,0xf7d5fb96cb7897b5]:=by decide +kernel
theorem a47:Q 376 [0x1a6de,0xce6bb4dcd66a5f35,0x936509ca9b9db3ce,0x1eec9ac9a1b36a72,0xa6ef7f679e4d0da2,0xc66cb3666cb32b32,0xa6d95dca1b953771,0x3eacaec37535deac,0xaed2536ba55459e9,0x5552ba48448ab522,0xad492c922ad56a54,0x3b0169156ab52a1d,0x80b48219cbf729f9,0x11f26bff36b3f25b,0xe4968b15aaacdaea,0xa3527aa8aa694d1b,0x515515426aa36daa,0xba0b4513513426e5,0xbb93e9b11dabf6ab,0xa6cb69b25d4c56aa,0xb697aa8bc1eaa2a9,0xa5346d45545509aa,0x8db6aa1305a289a8,0x9a1372bdc974d88c,0xd7713bd365b4d92e,0xa62b4924aa474124,0x95a9256a7a48a568,0x7a492b51c0969fc4,0x92020ec391e35169,0xb8353c57be0b6097,0x85694dae92b4bd25,0x924924125124808c,0x8d4390e0460d4715,0xeb82d825e15a4904,0x92b6249010f6924a,0xd27025a3e1c4f023,0x69f8b11c5a2e0b6,0x9785692492094da,0xe924b24954ad4a24,0x9011d0e238d442c1,0xa6e2c3f05b04bc2b]:=by decide +kernel
theorem a48:R 384 3 (p [0x2b43d2a92b53,0xd2a9dd2422555a91,0x56ab52a027016bd4,0x92592f52422410ce,0x77b9afcdadfcc2f9,0x365f92df24b458ae,0x186186d47855a9be,0x12180e186d855848,0x60356d999d584a70,0xced5b4a6e90d5739,0xdccfbb7c9776fea6,0xc78a0f76fe18f7b7,0x8ac06030180ed3f0,0x1a8ea670194c0603,0x1baea8c06530190,0xdd2998ca60351cac,0x160329a8dcdf731e,0xf6f15dedf9139b0e,0x27fe7cf973dede4b])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d2 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23)))))) (A (A (A (A (s a24) (A (s a25) (s a26))) (A (s a27) (A (s a28) (s a29)))) (A (A (s a30) (A (s a31) (s a32))) (A (s a33) (A (s a34) (s a35))))) (A (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))) (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))))))
end Cp10u2d2
namespace Cp10u2d1
def R:=k1 B p10u2d1 p10u2d2 387 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d1 i n:=d2 Cp10u2d2.safe ok
theorem a0:Q 0 [0x69a61,0x7307b26073593653,0xdca5ff34befcf2c9,0xac9b033654d9b334,0xd97bd94df3c9b032,0xf3ca9be4bbecb303,0x5daee07039536cae,0xc7ce2ef73788c28e,0x4f73796dcde4bd4,0x56e6fd5144bae63f,0x4b9e8b4fd2e3a3ea,0x2c98d0683f5768cc,0xfd47d45468a0cb7e,0x832dba0d06834791,0x9fabbf577efb035d,0xaed9518f7c5ced07,0x8584fc08ed072db4,0x1cb6d0725ca9e18e,0x69a5af09b25a7359,0x2cf9a1b09ca59734,0xb1fcf2c9ac9ad870,0xd84e54d9b334d961,0xf9e792bff2334595,0xde54df256f6594dc,0xd99536caec36e9f,0x74f8efc58ee6f118,0x49c05ee6f2db9bf6,0x6dbf643b9bf50984,0xcace132af955c261,0xb2a784d91e1b0986,0xc26a34586d561ba9,0x84e661b0986c2703,0x857aaca8e1370baa,0xc261b45c0d76a35d,0x86e07035186dd3ee,0x9f1db8afdb7f0b08,0xf809cb65b6dfeadb,0xf25b6fc5653f29b9,0x4bca4e51f28b943c,0xa0e4ff27b93bc9ce,0x4df26b933c98e4bf,0x25b92bc94e49f24b,0x923c90e47f23b91b,0xc8ce45f22b913c88,0xe43fd486e42f2139,0x7c82e40f203b2c7,0xffa8fdc7de3e71ef,0x8f5f51e7bec78efb,0x1df8edc75fa8e9dd,0x1e39fd472ecb1c78,0xe1c6fe3771b78d9c,0x6be3571a78d1c67e,0x3371978c9c63e317,0x1878c1c5fe2f7177,0x8b9c5be2d71678b1,0xc57e2b71578a9c53,0xe2971478a1c4fe27,0x7137899c4be25712,0x7891c47e237117ea,0x22765887c42e20f1,0x387fc3ee1ef0f38,0x77c3ae1cf0e386ff,0x50db86bc34e19f0c,0xb863c30e17f0bb85,0xbc2ce15f0ab853c2,0x8e13f09bea12f658,0x49c23e117d421ee3,0xf083ea0ff6583dc1,0xde0e706f835c19e0,0xc705f82dc15e0a70,0x4f825c11e08703f8,0x1dc0de06702f815c,0x9e04701f80dc05e,0x2700f805c01e007]:=by decide +kernel
theorem a1:Q 8 [0x8a2877b7d437a3e,0xa19d142ffa8b2857,0x41a0fd4667eaed19,0x9aed09fea3034507,0x3399a0d1e4d3e697,0xf7d5db29b41fabbf,0x576ca6e06ccfe606,0x43719fb41c461b70,0xd7b41cb6d07423b4,0x1c97a8ad076a0fd0,0x6f6b4d05f6b6bd04,0xf6a07ed40ba03d07,0x3341a01d068341a0,0xd06833ffa0d067f7,0x41cccfde7e74196d,0xd073399a0d07c9a3,0xd0683e507cc2bc85,0xe337d4465b2d869c,0x33e5b2dea4bd4568,0x3b4fbf69f5cf9f6c,0x2ded85b9f1ed3df9,0xedc768341a0d0683,0x41a0d76833d79e9c,0xf3eab41a0d06833b,0x7acf945a0d06835d,0xa0cf2fca0f92bfaa,0xf94daacf1e427197,0xea230cb863cb65bd,0x797aeba8ad55553c,0x3aad33bfaa89ddd5,0x4550994d599ab334,0x5068aa8aa1341a2b,0xb5667cd4ca6e1745,0x6833b7acf919a28,0x9a8f21320f8c9db6,0xe236dbecc30e17f6,0xdb96db6e4b88f8ac,0x26133b384cebe757,0x7436130d84c3674f,0x99d1f9e79e79e43,0x61319a6f999f3cf3,0xca2cd0f53e7981f2,0x334df2bb1986c669,0xbe57641718fb6fc4,0x61770b796cb6dbfd,0x9b6fc56dbfd4660b,0x39f9cdce5e72705b,0x23ce3e717059c3ce,0xe6ff37b82cdde0b,0x3738cdc2e3336f8c,0xc668b36ba2c668b1,0x99b3cd8ebb35f8cc,0xb6e8b35b9abcd4e3,0x370b9a7cd2e68f45,0x8cd16687a9a2cc4e,0x5e719a2caee8b207,0x8c5f51199fccee16,0x70af96cb7a92f5b5,0xa2899bd1f4cce8fa,0x8fa65f44caec84fd,0x41fa8fa8fabb4666,0x1b47d41a0d1f5768,0x3327f28bf576bb67,0xd6436ca6c37531fb,0x8bfda0e230ab817d,0xa0e5b68392da0fab,0x6fc568a264747d31,0xfa2d3f4c6e8fa8b4,0xd93dfa83f5768ccf,0xd47d46068a0cc5e8,0xccfd5da0d068f262,0x781987fd5dfabb5d,0xb3eb29b818fbc5ee,0xd0711853c0aed072,0xdb41cb6d07d9ea2b]:=by decide +kernel
theorem a2:Q 16 [0x4514d7a6,0x9d1f5768a67fd4cb,0xa3ea2a331a0dfee9,0x4ff51f5151a0d068,0x341a3c8cfd5da333,0xf5768ccd94d98dc2,0xfefbca0f951923c7,0x1ed0711887c42ed0,0x74c7b41cb6d0725c,0xa9c569874bfdad34,0x1a5ded4b7dadaf4b,0x3db0afb52be0b41a,0xed0680741a55d073,0x345d4d066df41bfd,0xd29e8341a3fd0683,0x45fa2d068341a0d0,0x7c8cd0683e507ca2,0xc90e387d75d61620,0xf10396cb7a92f515,0xa28a51d1f527e8fa,0xbb4526fea2c84fd4,0x1a3335dfa886d1f5,0x7eaed0692f41a3c,0xa2fdf59f7d5dfabb,0x6537eb33d90d91fc,0x6fed071187fc13ed,0x72db41cb6d0725b,0x6fc56aa49d569aaa,0xa47d54522eaa2a9a,0x3b41a43d06807457,0x6accd5690756668a,0xd1fe8ccd768aaab,0x56668ccd06835793,0x6ba289a89aab23b8,0xdddb6fab6df50fb8,0x25db6e5b6db92f51,0x5a28a3dd1f51de8f,0xa8fabb45a6c84fd4,0x1fa8a3bb63b86d1f,0x5068347d5da0d1cf,0xca2fdf7d5dfabb67,0xd6436ca6c3753237,0x8dbda0e230f7823d,0xa0e5b683f2da0fab,0x6fc56aa37d569aaa,0xa35d54519eaa2ace,0xcd29a0d18eaccd15,0xdab3309d4d599a28,0x345fa2aa3bb63b84,0xd599a28341abc8cd,0x144d44d6c384c8ce,0x3676dbeadb7d43ce,0x876db96db6e4b88,0xf8ac261345b84d15,0xe8a70986c261b098,0x6d3613647a8d161b,0x5586c261399ba7e0,0x67ff5584c368b0da,0x6d1689f0dc0e06a3,0xda6e06bb0d86c36,0x9b0dd4c8be35f6df,0xc2c3be07f2d96db7,0xfb36df8adb7faaa8,0x9755a6ab85d5447d,0xa8a21d545534a6cf,0xf41a1fd066df4576,0xaccd15dab3341a0d,0x156668ab3309ccdd,0x3e8a0d0683098cd1,0x44d44261322b8d5d,0xb6fab6dc461d703b,0xb6dcb6db725c47f5]:=by decide +kernel
theorem a3:Q 24 [0xaccd569a2b57,0x5dad3d569a2bb55a,0x613a994d91eaaab4,0x759facdd1567aa8a,0xa1329a36a2aa2a84,0xedb6db550982d144,0xc1e630984d65eb27,0x287941f51189dc4d,0xe5b2dea4bd4568a2,0xb1f45152fb1dfd45,0x94e3fadaff527e8a,0x45fd5da333f51457,0xa3ea1bdb5e827f50,0xcedaf58b9f5d13af,0x9c3fd333fa63764c,0xfe971fd32ffab0f,0x5dac1d92ffabfd99,0xec957c9fe4efd446,0x26707396cb6af757,0x7ea4bd456ae756fa,0xb5d59ea4f50fa81d,0x37e9974b3ab1d57e,0x8ef467a29d10eab7,0x5579f3ceee757383,0xaa9d53ea97547aa1,0xcb4e55727b939f51,0x1897c1bea7f53bea,0x4bd456accd569daa,0x6f55a68aed5699b5,0x355a6aaaa6755152,0xfb1dd154d4ff94d1,0xb515515426aa36da,0xaba6ff4513513426,0x9b2d937c9ae9b118,0x95c1ae9b2da6c97a,0x8ad1454ae8faa4f4,0x51699ad909fb0aff,0x51f51f5768ccc368,0xfa81f85ba30b73e3,0xa2a470d9bdfdf7d3,0x2ffabb67d64b3e1b,0x64b2e1ba9933c98f,0xa88c49e0cf2d96f5,0x25ebaea2b5666ab4,0xed51faad345a6bb5,0x1baad309d4ca6c8f,0x555517a89d54543e,0xaa2d3359a5346d45,0x54559d84d546db55,0x982d145a66a2684,0xd37b325f92dd3623,0x123831d365b4dece,0xa62b34d50ba83c26,0xca81cd4ffb2684d9,0x1fbb51a57d935934,0x366ca9b3666ca05c,0xf6e130d9bbe53a7a,0x7dd3decb32b3297f,0xd95d86c372965d95,0xd92bc94fac2c47e0,0xbf2d96f525ea2bd7,0x529b85ca6d305a79,0xca6c8f3db23d769d,0xf29b4c26c8f5da75,0xca6c8f2994d39e53,0x4e3a6fca6132984d,0x91fbb3182c263b09,0x94c265367fa15d01,0xe3b2984c166e7099,0xecf6630984ea69b7,0x24f925ea62311b82,0xdcb65ba992ea6e57]:=by decide +kernel
theorem a4:R 32 3 (p [0x2ad3ddaf7d5455,0xceaa2a9a53450697,0x745545509aae1745,0x768360ba2bb56668,0xaed5d5ccd81e6a6c,0xa7c370bb01d141a0,0xd5098cd144d44d09,0x94fca6edb7d5b6eb,0xff14b83ddb6e5b6d,0xb92e23e2bb5a6bf7,0x5f7aad345a6bb5f3,0xaad34576ab4c2753,0x55a6ab4f76bd7551,0x56faa8aa694d1b51,0x5515426aa36daa84,0xc168a26a2684d37a,0x94bca4e9b118a3c1,0xde9b2da6c975315a,0xf7d7aeb4759facdd,0x63ead7533a95d45e,0xa2750ba83d39e9af,0x4d3a5bd79ebb5e3a,0xefd28e91f47ba35d,0x16e88f43ba0bcfbe,0x77f3b39c7ce2ebb7,0x433aebd74eb9f3e3,0xae5e66b8f3a7ae1d,0x6feb775b799bcc8e,0x6172eb96bcace51f,0x28bea2314389fd6c,0xeb5f2d96f525ea2b])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R:=k1 B p10u2d0 p10u2d1 35 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g7 p10u2d0 i n:=d2 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x8b887883,0x87f87b87787386f8,0x6b86786385f85b85,0x785384f84b847843,0x83f83b83783382f8,0x2b82782381f81b81,0x781380f80bea2300,0xf0072d96f525ea2b])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬b9 full b4 t:=by
 apply d1
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬b9 full b4 (b7.p6 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[2,5]⟩,⟨.or,[0,3]⟩,⟨.or,[1,2]⟩,⟨.and,[0,1]⟩,⟨.and,[3,6]⟩,⟨.and,[7,8]⟩,⟨.or,[4,11]⟩,⟨.not,[7]⟩,⟨.or,[5,9]⟩,⟨.not,[10]⟩,⟨.or,[13,14]⟩,⟨.and,[12,15]⟩,⟨.and,[16,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(1152653947620395144 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127632__k13
open PEqualNP.Outside.V_meta_127632__k13 in
theorem PEqualNP.Outside.V_meta_127632__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152653947620395144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152653947620395144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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
